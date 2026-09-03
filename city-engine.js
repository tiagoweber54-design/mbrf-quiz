'use strict';
// city-engine.js — Lógica de simulação do CidadeViva
// Depende de: THREE (global), window.CityRender (já carregado)

(function () {

const GRID_SIZE = 128;
const CHUNK_SIZE = 10;

const ZoneType = { NONE:0, RES_LOW:1, RES_MED:2, RES_HIGH:3, COMMERCIAL:4, INDUSTRIAL:5, OFFICE:6, PARK:7, ROAD:8, WATER:9 };
const VehicleType = { CAR:0, BUS:1, TRUCK:2, AMBULANCE:3, FIRE_TRUCK:4, POLICE_CAR:5 };
const ServiceType = { POWER_PLANT:0, WATER_PUMP:1, FIRE_STATION:2, POLICE_STATION:3, HOSPITAL:4, SCHOOL:5, SEWAGE:6 };

const MONTH_NAMES = ['Janeiro','Fevereiro','Março','Abril','Maio','Junho','Julho','Agosto','Setembro','Outubro','Novembro','Dezembro'];
const INDUSTRIAL_NAMES = ['Fábrica Pequena','Fábrica Média','Complexo Industrial','Refinaria','Usina Química','Porto de Carga','Mineradora','Reciclagem'];
const SERVICE_NAMES = ['Usina Elétrica','Estação de Água','Quartel de Bombeiros','Delegacia','Hospital','Escola','Estação de Esgoto'];
const SERVICE_COSTS = [5000,3000,4000,4000,8000,5000,3000];
const SERVICE_MONTHLY = [2000,1500,2000,2000,4000,2500,1500];
const SERVICE_RADIUS = [30,25,20,18,20,15,20];

const COMPLAINT_TEXTS = [
  'Sem energia há 3 dias! #Prefeitura 😤',
  'Falta de água de novo! 😠 #Reclamo',
  'Minha casa pegou fogo e bombeiros demoraram! 🔥',
  'Doença se espalhando no bairro 😷 #Saúde',
  'Desemprego aqui está alto demais 😰',
  'Bairro perigoso! Precisa de polícia 🚔',
  'Poluição industrial destruindo o bairro 🏭💨',
  'Trânsito uma bagunça total! 🚗🚗🚗',
  'Nenhum parque por aqui! 🌳',
  'Rua esburacada há meses! 🕳️',
];

// ─── estado global ─────────────────────────────────────────────────
let grid = [];
let buildings = new Map();
let roads = new Map();
let roadNodes = new Map();
let vehicles = new Map();
let pedestrians = new Map();
let trees = new Map();
let services = new Map();
let loans = [];
let nextId = 1;
let heightmap = new Float32Array(GRID_SIZE * GRID_SIZE);

let budget = {
  funds: 100000,
  income: { residential:0, commercial:0, industrial:0, office:0 },
  expenses: { roads:0, power:0, water:0, fire:0, police:0, health:0, school:0, loans:0 },
  taxRates: { residential:0.08, commercial:0.12, industrial:0.15, office:0.10 },
  monthlyBalance: 0
};

let clock = { year:1, month:0, day:0, hour:0, tickCount:0, speed:1, paused:false, gameTime:0.4 };
let cityName = 'Nova Esperança';
let gameMode = 'normal'; // normal|hard|sandbox

// ferramenta ativa
let activeTool = 'pointer';
let activeZone = null;
let activeRoadType = 'PAVED';
let activeServiceType = null;
let terrainAction = 'raise';
let terrainRadius = 4;
let terrainStrength = 3;
let isPainting = false;
let roadStart = null;
let selectedBuildingId = null;

// timers de tick
let _simTimer = 0, _trafficTimer = 0, _eventTimer = 0, _econTimer = 0, _minimapTimer = 0;
let _lastTime = 0;

// ─── helpers ──────────────────────────────────────────────────────
function uid() { return nextId++; }
function clamp(v, lo, hi) { return Math.max(lo, Math.min(hi, v)); }
function rnd(seed) {
  let s = (seed ^ 0xdeadbeef) >>> 0;
  s = (s ^ (s >> 17)) >>> 0;
  s = (s ^ (s << 5)) >>> 0;
  return (s >>> 0) / 0xffffffff;
}
function perlin(x, z, seed) {
  const ix = Math.floor(x), iz = Math.floor(z);
  const fx = x - ix, fz = z - iz;
  const fade = t => t * t * t * (t * (t * 6 - 15) + 10);
  const ux = fade(fx), uz = fade(fz);
  const h = (a, b) => rnd(a * 31337 + b * 7919 + seed) * 2 - 1;
  const dot = (gx, gz, px, pz) => gx * px + gz * pz;
  const g00 = h(ix, iz), g10 = h(ix+1, iz), g01 = h(ix, iz+1), g11 = h(ix+1, iz+1);
  return (1 + (
    (1-ux)*(1-uz)*dot(g00,h(ix,iz+1),fx,fz) +
    ux*(1-uz)*dot(g10,h(ix+1,iz+1),fx-1,fz) +
    (1-ux)*uz*dot(g01,g01,fx,fz-1) +
    ux*uz*dot(g11,g11,fx-1,fz-1)
  )) / 2;
}
function fmt(n) {
  if (n >= 1e6) return '$' + (n/1e6).toFixed(1) + 'M';
  if (n >= 1e3) return '$' + (n/1e3).toFixed(0) + 'k';
  return '$' + Math.round(n);
}
function getCell(cx, cz) {
  if (cx < 0 || cx >= GRID_SIZE || cz < 0 || cz >= GRID_SIZE) return null;
  return grid[cz * GRID_SIZE + cx];
}
function cellToWorld(cx, cz) {
  const c = getCell(cx, cz);
  const elev = c ? c.elevation : 0;
  return { x: cx - GRID_SIZE/2 + 0.5, y: elev*8, z: cz - GRID_SIZE/2 + 0.5 };
}
function worldToCell(wx, wz) {
  return { x: Math.floor(wx + GRID_SIZE/2), z: Math.floor(wz + GRID_SIZE/2) };
}
function chunkKey(cx, cz) {
  return Math.floor(cx/CHUNK_SIZE) + '_' + Math.floor(cz/CHUNK_SIZE);
}
function notif(text, type) {
  if (window.UI) window.UI.showNotif(text, type || 'info');
}
function getChunkCells(ckx, ckz) {
  const cells = [];
  const x0 = ckx * CHUNK_SIZE, z0 = ckz * CHUNK_SIZE;
  for (let dz = 0; dz < CHUNK_SIZE; dz++)
    for (let dx = 0; dx < CHUNK_SIZE; dx++) {
      const c = getCell(x0+dx, z0+dz);
      if (c) cells.push(c);
    }
  return cells;
}
function markChunkDirty(cx, cz) {
  const ckx = Math.floor(cx/CHUNK_SIZE), ckz = Math.floor(cz/CHUNK_SIZE);
  const cells = getChunkCells(ckx, ckz);
  if (window.CityRender) CityRender.rebuildChunk(ckx, ckz, cells, buildings);
}

// ─── geração de mapa ─────────────────────────────────────────────
function generateHeightmap(seed) {
  for (let z = 0; z < GRID_SIZE; z++) {
    for (let x = 0; x < GRID_SIZE; x++) {
      let v = 0;
      v += perlin(x/40, z/40, seed) * 0.5;
      v += perlin(x/20, z/20, seed+1) * 0.3;
      v += perlin(x/10, z/10, seed+2) * 0.15;
      v += perlin(x/5,  z/5,  seed+3) * 0.05;
      heightmap[z * GRID_SIZE + x] = clamp(v, 0, 1);
    }
  }
}

function initGrid() {
  grid = [];
  for (let z = 0; z < GRID_SIZE; z++) {
    for (let x = 0; x < GRID_SIZE; x++) {
      const elev = heightmap[z * GRID_SIZE + x];
      grid.push({
        x, z, elevation: elev,
        zoneType: elev < 0.15 ? ZoneType.WATER : ZoneType.NONE,
        buildingId: null, roadId: null,
        isService: false, serviceId: null,
        hasPower: false, hasWater: false, hasSewer: false,
        pollution: 0, noise: 0, landValue: 0.3,
        fireRisk: 0, diseaseRisk: 0, crimeRisk: 0, treeIdx: -1
      });
    }
  }
}

// ─── init ─────────────────────────────────────────────────────────
function init() {
  const canvas = document.getElementById('gameCanvas');

  // nova cidade ou carregar save
  const saved = loadGame();
  if (saved) {
    cityName = saved.cityName || 'Nova Esperança';
    gameMode = saved.gameMode || 'normal';
    budget.funds = saved.funds !== undefined ? saved.funds : 100000;
    budget.taxRates = saved.taxRates || budget.taxRates;
    clock = Object.assign(clock, saved.clock || {});
    heightmap = new Float32Array(saved.heightmap || GRID_SIZE*GRID_SIZE);
  }

  // exibe UI de novo jogo se sem save
  if (!saved) {
    setupNewGameModal(canvas);
    document.getElementById('loading').style.display = 'none';
    return;
  }

  startGame(canvas, cityName, gameMode, clock.seed || 42);
}

function startGame(canvas, name, mode, seed) {
  cityName = name;
  gameMode = mode;
  clock.seed = seed;
  if (mode === 'normal') budget.funds = 100000;
  else if (mode === 'hard') budget.funds = 30000;
  else budget.funds = Infinity;

  generateHeightmap(seed);
  initGrid();

  // render init
  CityRender.init(canvas);
  CityRender.buildTerrain(Array.from(heightmap), GRID_SIZE);
  CityRender.buildWater(GRID_SIZE);
  CityRender.initVehicles();
  CityRender.initPedestrians();

  // plantar algumas árvores iniciais
  _plantInitialTrees(seed);

  // UI
  if (window.UI) UI.setup();
  document.getElementById('city-name').textContent = '🏙️ ' + cityName;
  document.getElementById('newgame-modal').style.display = 'none';
  document.getElementById('loading').style.display = 'none';

  // game loop
  _lastTime = performance.now();
  requestAnimationFrame(_loop);

  notif('🏙️ Bem-vindo a ' + cityName + '! Comece construindo uma estrada.', 'good');
}

function _plantInitialTrees(seed) {
  let treeCount = 0;
  for (let z = 0; z < GRID_SIZE; z += 3) {
    for (let x = 0; x < GRID_SIZE; x += 3) {
      const cell = getCell(x, z);
      if (!cell || cell.zoneType !== ZoneType.NONE) continue;
      if (cell.elevation < 0.18 || cell.elevation > 0.9) continue;
      if (rnd(x * 997 + z * 31 + seed) > 0.35) continue;
      const idx = treeCount++;
      cell.treeIdx = idx;
      trees.set(idx, { cx: x, cz: z, idx });
      CityRender.setTree(idx, x, z, cell.elevation, 0.7 + rnd(idx) * 0.6);
    }
  }
}

// ─── game loop ───────────────────────────────────────────────────
function _loop(ts) {
  requestAnimationFrame(_loop);
  let dt = Math.min((ts - _lastTime) / 1000, 0.1);
  _lastTime = ts;
  if (clock.paused) dt = 0;

  const speedDt = dt * clock.speed;

  // clock avance
  if (!clock.paused) {
    clock.gameTime += speedDt / 120; // 1 dia = 2 min reais
    if (clock.gameTime >= 1) {
      clock.gameTime -= 1;
      clock.day++;
      if (clock.day >= 30) { clock.day = 0; clock.month = (clock.month+1)%12; if(clock.month===0) clock.year++; }
    }
    clock.hour = Math.floor(clock.gameTime * 24);
  }

  // ticks
  _simTimer += speedDt;
  _trafficTimer += dt;
  _eventTimer += speedDt;
  _econTimer += speedDt;
  _minimapTimer += dt;

  if (_simTimer >= 2) { _simTimer = 0; _simTick(); }
  if (_trafficTimer >= 0.5) { _trafficTimer = 0; _trafficTick(0.5); }
  if (_eventTimer >= 10) { _eventTimer = 0; _eventTick(); }
  if (_econTimer >= 30) { _econTimer = 0; _econTick(); }
  if (_minimapTimer >= 0.5) { _minimapTimer = 0; CityRender.renderMinimap(grid, GRID_SIZE); }

  CityRender.render(dt);
  if (window.UI) UI.update();
}

// ─── sim tick ─────────────────────────────────────────────────────
function _simTick() {
  _utilitySystem();
  _buildingEvolution();
  _citizenSystem();
  _pollutionSystem();
  clock.tickCount++;
}

function _utilitySystem() {
  // reset
  for (let i = 0; i < grid.length; i++) {
    grid[i].hasPower = false;
    grid[i].hasWater = false;
  }
  // BFS por cada serviço
  services.forEach(function(svc) {
    const radius = SERVICE_RADIUS[svc.serviceType];
    const isPower = svc.serviceType === ServiceType.POWER_PLANT;
    const isWater = svc.serviceType === ServiceType.WATER_PUMP || svc.serviceType === ServiceType.SEWAGE;
    if (!isPower && !isWater) return;
    for (let dz = -radius; dz <= radius; dz++) {
      for (let dx = -radius; dx <= radius; dx++) {
        if (dx*dx + dz*dz > radius*radius) continue;
        const c = getCell(svc.cx + dx, svc.cz + dz);
        if (!c) continue;
        if (isPower) c.hasPower = true;
        if (isWater) { c.hasWater = true; c.hasSewer = true; }
      }
    }
  });
  // atualizar edifícios
  buildings.forEach(function(b) {
    const c = getCell(b.cx, b.cz);
    if (!c) return;
    b.hasPower = c.hasPower;
    b.hasWater = c.hasWater;
    b.hasSewer = c.hasSewer;
  });
  // cobertura de serviços de emergência
  buildings.forEach(function(b) {
    b.fireCoverage = 0; b.policeCoverage = 0; b.healthCoverage = 0;
  });
  services.forEach(function(svc) {
    const radius = SERVICE_RADIUS[svc.serviceType];
    buildings.forEach(function(b) {
      const dx = b.cx - svc.cx, dz = b.cz - svc.cz;
      if (dx*dx + dz*dz <= radius*radius) {
        if (svc.serviceType === ServiceType.FIRE_STATION) b.fireCoverage = 1;
        if (svc.serviceType === ServiceType.POLICE_STATION) b.policeCoverage = 1;
        if (svc.serviceType === ServiceType.HOSPITAL) b.healthCoverage = 1;
      }
    });
  });
}

function _buildingEvolution() {
  // spawn novos edifícios em células zonadas adjacentes a estradas
  for (let z = 0; z < GRID_SIZE; z++) {
    for (let x = 0; x < GRID_SIZE; x++) {
      const cell = getCell(x, z);
      if (!cell || cell.zoneType === ZoneType.NONE || cell.zoneType === ZoneType.ROAD || cell.zoneType === ZoneType.WATER) continue;
      if (cell.buildingId || cell.isService) continue;
      if (!_hasAdjacentRoad(x, z)) continue;

      const id = uid();
      const zt = cell.zoneType;
      const itype = zt === ZoneType.INDUSTRIAL ? (id % 8) : 0;
      const b = {
        id, cx: x, cz: z, zoneType: zt, level: 1,
        residents: 0, workers: 0,
        maxResidents: zt <= ZoneType.RES_HIGH ? (zt * 5) : 0,
        maxWorkers: zt >= ZoneType.COMMERCIAL ? (10 + itype*5) : 0,
        happiness: 0.7, health: 1, onFire: false, fireProgress: 0,
        diseased: false, age: 0, demandTicks: 0,
        hasPower: false, hasWater: false, hasSewer: false,
        fireCoverage: 0, policeCoverage: 0, healthCoverage: 0,
        complaintText: null, complaintTimer: 0,
        industrialType: itype
      };
      if (zt === ZoneType.RES_LOW) { b.residents = 4; b.maxResidents = 8; }
      else if (zt === ZoneType.RES_MED) { b.residents = 12; b.maxResidents = 24; }
      else if (zt === ZoneType.RES_HIGH) { b.residents = 30; b.maxResidents = 60; }
      else if (zt === ZoneType.COMMERCIAL) { b.workers = 8; b.maxWorkers = 16; }
      else if (zt === ZoneType.INDUSTRIAL) { b.workers = 15; b.maxWorkers = 30; }
      else if (zt === ZoneType.OFFICE) { b.workers = 20; b.maxWorkers = 40; }

      buildings.set(id, b);
      cell.buildingId = id;
      markChunkDirty(x, z);
    }
  }

  // evolução de nível
  buildings.forEach(function(b) {
    if (b.onFire || b.diseased) return;
    b.age++;
    if (b.level >= 5) return;
    if (!b.hasPower || !b.hasWater) return;
    b.demandTicks++;
    const threshold = b.level * 10;
    if (b.demandTicks >= threshold) {
      b.demandTicks = 0;
      b.level++;
      b.maxResidents = Math.round(b.maxResidents * 1.5);
      b.maxWorkers = Math.round(b.maxWorkers * 1.5);
      b.residents = Math.min(b.residents + Math.round(b.maxResidents * 0.3), b.maxResidents);
      b.workers = Math.min(b.workers + Math.round(b.maxWorkers * 0.3), b.maxWorkers);
      markChunkDirty(b.cx, b.cz);
    }
  });
}

function _hasAdjacentRoad(cx, cz) {
  const dirs = [[-1,0],[1,0],[0,-1],[0,1]];
  for (const [dx,dz] of dirs) {
    const c = getCell(cx+dx, cz+dz);
    if (c && c.zoneType === ZoneType.ROAD) return true;
  }
  return false;
}

function _citizenSystem() {
  let totalPop = 0, totalHappy = 0, totalPowerCovered = 0, totalWaterCovered = 0;
  let buildingCount = 0;
  buildings.forEach(function(b) {
    // felicidade
    let h = 0.7;
    if (!b.hasPower) h -= 0.2;
    if (!b.hasWater) h -= 0.15;
    if (b.onFire) h = 0;
    if (b.diseased) h -= 0.3;
    if (b.fireCoverage > 0) h += 0.05;
    if (b.policeCoverage > 0) h += 0.05;
    if (b.healthCoverage > 0) h += 0.05;
    b.happiness = clamp(h, 0, 1);

    const c = getCell(b.cx, b.cz);
    if (c) {
      if (c.pollution > 0.4) b.happiness -= c.pollution * 0.2;
    }

    totalPop += b.residents;
    totalHappy += b.happiness;
    if (b.hasPower) totalPowerCovered++;
    if (b.hasWater) totalWaterCovered++;
    buildingCount++;

    // reclamações
    if (b.happiness < 0.4 && Math.random() < 0.1) {
      const complaints = [];
      if (!b.hasPower) complaints.push(0);
      if (!b.hasWater) complaints.push(1);
      if (b.onFire) complaints.push(2);
      if (b.diseased) complaints.push(3);
      if (complaints.length === 0) complaints.push(7);
      b.complaintText = COMPLAINT_TEXTS[complaints[Math.floor(Math.random()*complaints.length)]];
      b.complaintTimer = 8;
      if (window.UI) UI.addFeedItem(b);
    }
    if (b.complaintTimer > 0) b.complaintTimer -= 2;
    else b.complaintText = null;
  });

  if (window.UI) {
    const avgHappy = buildingCount > 0 ? totalHappy / buildingCount : 0;
    const powerPct = buildingCount > 0 ? (totalPowerCovered / buildingCount) : 0;
    const waterPct = buildingCount > 0 ? (totalWaterCovered / buildingCount) : 0;
    UI.setStats({ pop: totalPop, money: budget.funds, happy: avgHappy, power: powerPct, water: waterPct });
  }
}

function _pollutionSystem() {
  // industrial → vizinhos
  buildings.forEach(function(b) {
    if (b.zoneType !== ZoneType.INDUSTRIAL) return;
    const cell = getCell(b.cx, b.cz);
    if (!cell) return;
    const r = 5;
    for (let dz = -r; dz <= r; dz++) {
      for (let dx = -r; dx <= r; dx++) {
        const dist = Math.sqrt(dx*dx + dz*dz);
        if (dist > r) continue;
        const c = getCell(b.cx+dx, b.cz+dz);
        if (c) c.pollution = clamp(c.pollution + 0.005 * (1 - dist/r), 0, 1);
      }
    }
  });
  // decaimento
  for (let i = 0; i < grid.length; i++) {
    grid[i].pollution = clamp(grid[i].pollution * 0.99, 0, 1);
  }
}

// ─── traffic tick ────────────────────────────────────────────────
function _trafficTick(dt) {
  // spawn de veículos
  if (vehicles.size < 80 && roads.size > 0) {
    buildings.forEach(function(b) {
      if (Math.random() > 0.005) return;
      if (b.zoneType <= ZoneType.RES_HIGH && b.residents > 0) _spawnVehicle(b, VehicleType.CAR);
      else if (b.zoneType === ZoneType.INDUSTRIAL && Math.random() < 0.3) _spawnVehicle(b, VehicleType.TRUCK);
    });
    services.forEach(function(svc) {
      if (svc.serviceType === ServiceType.FIRE_STATION) {
        let hasFire = false;
        buildings.forEach(function(b) { if (b.onFire) hasFire = true; });
        if (hasFire && Math.random() < 0.1) _spawnServiceVehicle(svc, VehicleType.FIRE_TRUCK);
      }
      if (svc.serviceType === ServiceType.HOSPITAL && Math.random() < 0.05) {
        _spawnServiceVehicle(svc, VehicleType.AMBULANCE);
      }
      if (svc.serviceType === ServiceType.POLICE_STATION && Math.random() < 0.05) {
        _spawnServiceVehicle(svc, VehicleType.POLICE_CAR);
      }
    });
  }

  // mover veículos
  const toRemove = [];
  vehicles.forEach(function(v) {
    v.progress += (v.speed * dt) / Math.max(0.1, v.segLen || 1);
    if (v.progress >= 1) {
      v.progress = 0;
      v.pathIdx++;
      if (v.pathIdx >= v.path.length - 1) { toRemove.push(v.id); return; }
      _setVehicleSegment(v);
    }
    // posição interpolada
    const sx = v.x1 + (v.x2 - v.x1) * v.progress;
    const sz = v.z1 + (v.z2 - v.z1) * v.progress;
    v.wx = sx; v.wz = sz;
    v.angle = Math.atan2(v.x2 - v.x1, v.z2 - v.z1);
    CityRender.updateVehicle(v);
  });
  toRemove.forEach(function(id) {
    CityRender.removeVehicle(id);
    vehicles.delete(id);
  });

  // mover pedestres
  pedestrians.forEach(function(p) {
    const dx = p.targetWx - p.wx;
    const dz = p.targetWz - p.wz;
    const dist = Math.sqrt(dx*dx+dz*dz);
    if (dist < 0.1) {
      // novo alvo
      p.targetWx = p.wx + (Math.random()-0.5)*10;
      p.targetWz = p.wz + (Math.random()-0.5)*10;
    } else {
      p.wx += (dx/dist)*p.speed*dt;
      p.wz += (dz/dist)*p.speed*dt;
    }
    const cx = Math.floor(p.wx + GRID_SIZE/2);
    const cz = Math.floor(p.wz + GRID_SIZE/2);
    const cell = getCell(cx, cz);
    p.elev = cell ? cell.elevation : 0;
    CityRender.updatePedestrian(p);
  });

  // spawn pedestres
  if (pedestrians.size < 50 && buildings.size > 0) {
    const bArr = Array.from(buildings.values());
    const b = bArr[Math.floor(Math.random()*bArr.length)];
    if (b && b.residents > 0 && Math.random() < 0.1) {
      const wp = cellToWorld(b.cx, b.cz);
      const pid = uid();
      pedestrians.set(pid, {
        id: pid, homeId: b.id,
        wx: wp.x + (Math.random()-0.5)*0.8,
        wz: wp.z + (Math.random()-0.5)*0.8,
        targetWx: wp.x + (Math.random()-0.5)*8,
        targetWz: wp.z + (Math.random()-0.5)*8,
        elev: 0, speed: 0.2 + Math.random()*0.2, color: Math.floor(Math.random()*8)
      });
    }
  }
  // remover pedestres excedentes
  if (pedestrians.size > 80) {
    const first = pedestrians.keys().next().value;
    CityRender.removePedestrian(first);
    pedestrians.delete(first);
  }
}

function _spawnVehicle(b, type) {
  if (roads.size === 0) return;
  const rArr = Array.from(roads.values());
  const seg = rArr[Math.floor(Math.random()*rArr.length)];
  if (!seg) return;
  const id = uid();
  const v = {
    id, type, pathIdx: 0,
    x1: seg.x1, z1: seg.z1, x2: seg.x2, z2: seg.z2,
    segLen: Math.sqrt((seg.x2-seg.x1)**2 + (seg.z2-seg.z1)**2),
    progress: Math.random(),
    wx: seg.x1, wz: seg.z1, angle: 0,
    speed: 4 + Math.random()*3,
    color: Math.floor(Math.random()*9),
    path: [seg.x1+'_'+seg.z1, seg.x2+'_'+seg.z2],
    elev: 0
  };
  const c = getCell(Math.floor(seg.x1), Math.floor(seg.z1));
  v.elev = c ? c.elevation : 0;
  vehicles.set(id, v);
}

function _spawnServiceVehicle(svc, type) {
  if (roads.size === 0) return;
  const rArr = Array.from(roads.values());
  const seg = rArr[Math.floor(Math.random()*rArr.length)];
  if (!seg) return;
  const id = uid();
  vehicles.set(id, {
    id, type, pathIdx: 0,
    x1: svc.cx, z1: svc.cz, x2: seg.x2, z2: seg.z2,
    segLen: 5, progress: 0,
    wx: svc.cx, wz: svc.cz, angle: 0, speed: 6,
    color: 0, path: [], elev: 0
  });
}

function _setVehicleSegment(v) {
  const rArr = Array.from(roads.values());
  if (rArr.length === 0) return;
  const seg = rArr[Math.floor(Math.random()*rArr.length)];
  v.x1 = v.x2; v.z1 = v.z2;
  v.x2 = seg.x2; v.z2 = seg.z2;
  v.segLen = Math.max(0.1, Math.sqrt((v.x2-v.x1)**2 + (v.z2-v.z1)**2));
}

// ─── event tick ──────────────────────────────────────────────────
function _eventTick() {
  // fogo
  buildings.forEach(function(b) {
    if (b.onFire) {
      b.fireProgress += 0.12;
      if (b.fireProgress >= 1) {
        _demolishBuilding(b.cx, b.cz);
        notif('🔥 Edifício destruído pelo fogo em ' + b.cx + ',' + b.cz + '!', 'fire');
        return;
      }
      // propagação
      const dirs = [[-1,0],[1,0],[0,-1],[0,1]];
      for (const [dx,dz] of dirs) {
        const nc = getCell(b.cx+dx, b.cz+dz);
        if (!nc || !nc.buildingId) continue;
        const nb = buildings.get(nc.buildingId);
        if (nb && !nb.onFire && Math.random() < 0.15) {
          nb.onFire = true;
          const wp = cellToWorld(nb.cx, nb.cz);
          CityRender.setFireParticles(nb.id, wp.x, wp.z, true);
          notif('🔥 Fogo se espalhando!', 'fire');
        }
      }
    } else {
      // risco de fogo
      const risk = b.fireRisk || 0.02;
      const covered = b.fireCoverage || 0;
      if (Math.random() < risk * 0.002 * (1 - covered)) {
        b.onFire = true;
        const wp = cellToWorld(b.cx, b.cz);
        CityRender.setFireParticles(b.id, wp.x, wp.z, true);
        notif('🔥 Incêndio declarado!', 'fire');
        if (window.CityRender) CityRender.flyTo(b.cx, b.cz);
      }
    }
  });

  // doença
  let diseaseCount = 0;
  buildings.forEach(function(b) { if (b.diseased) diseaseCount++; });
  if (diseaseCount === 0) {
    // novo surto?
    buildings.forEach(function(b) {
      const cell = getCell(b.cx, b.cz);
      if (!cell) return;
      if (b.healthCoverage < 0.3 && cell.pollution > 0.4 && Math.random() < 0.001) {
        b.diseased = true;
        notif('🦠 Surto de doença detectado!', 'disease');
        if (window.CityRender) CityRender.flyTo(b.cx, b.cz);
      }
    });
  } else {
    // propagação
    buildings.forEach(function(b) {
      if (!b.diseased) return;
      if (b.healthCoverage > 0) { b.diseased = Math.random() > 0.3; return; }
      const dirs = [[-1,0],[1,0],[0,-1],[0,1],[-1,-1],[1,1],[-1,1],[1,-1]];
      for (const [dx,dz] of dirs) {
        const nc = getCell(b.cx+dx, b.cz+dz);
        if (!nc || !nc.buildingId) continue;
        const nb = buildings.get(nc.buildingId);
        if (nb && !nb.diseased && Math.random() < 0.05) nb.diseased = true;
      }
    });
  }

  // desastres aleatórios (modo normal/hard)
  if (gameMode !== 'sandbox' && Math.random() < 0.003) {
    const disasters = ['TORNADO', 'EARTHQUAKE', 'FLOOD'];
    const d = disasters[Math.floor(Math.random()*disasters.length)];
    _triggerDisaster(d);
  }

  // fireRisk nas células
  buildings.forEach(function(b) {
    const cell = getCell(b.cx, b.cz);
    if (!cell) return;
    b.fireRisk = 0.02 + cell.pollution * 0.05 + (b.level > 3 ? 0.02 : 0);
    b.diseaseRisk = cell.pollution * 0.1 + (b.hasWater ? 0 : 0.05);
  });
}

// ─── economy tick ────────────────────────────────────────────────
function _econTick() {
  if (gameMode === 'sandbox') { if (window.UI) UI.update(); return; }

  let income = { residential:0, commercial:0, industrial:0, office:0 };
  buildings.forEach(function(b) {
    const occ = b.residents + b.workers;
    const rate = b.zoneType <= ZoneType.RES_HIGH ? budget.taxRates.residential
               : b.zoneType === ZoneType.COMMERCIAL ? budget.taxRates.commercial
               : b.zoneType === ZoneType.INDUSTRIAL ? budget.taxRates.industrial
               : budget.taxRates.office;
    const tax = occ * rate * b.level * 10;
    if (b.zoneType <= ZoneType.RES_HIGH) income.residential += tax;
    else if (b.zoneType === ZoneType.COMMERCIAL) income.commercial += tax;
    else if (b.zoneType === ZoneType.INDUSTRIAL) income.industrial += tax;
    else income.office += tax;
  });
  budget.income = income;

  let expenses = { roads: roads.size * 5, power:0, water:0, fire:0, police:0, health:0, school:0, loans:0 };
  services.forEach(function(svc) {
    const cost = SERVICE_MONTHLY[svc.serviceType];
    if (svc.serviceType === ServiceType.POWER_PLANT) expenses.power += cost;
    else if (svc.serviceType === ServiceType.WATER_PUMP || svc.serviceType === ServiceType.SEWAGE) expenses.water += cost;
    else if (svc.serviceType === ServiceType.FIRE_STATION) expenses.fire += cost;
    else if (svc.serviceType === ServiceType.POLICE_STATION) expenses.police += cost;
    else if (svc.serviceType === ServiceType.HOSPITAL) expenses.health += cost;
    else if (svc.serviceType === ServiceType.SCHOOL) expenses.school += cost;
  });

  // empréstimos
  let loanPayments = 0;
  loans = loans.filter(function(loan) {
    if (loan.remainingMonths <= 0) return false;
    loanPayments += loan.monthlyPayment;
    loan.remainingMonths--;
    loan.totalOwed -= loan.monthlyPayment;
    return true;
  });
  expenses.loans = loanPayments;
  budget.expenses = expenses;

  const totalIncome = Object.values(income).reduce((a,b)=>a+b,0);
  const totalExpenses = Object.values(expenses).reduce((a,b)=>a+b,0);
  budget.monthlyBalance = totalIncome - totalExpenses;
  budget.funds += budget.monthlyBalance;

  if (budget.funds < 0 && gameMode !== 'sandbox') {
    notif('⚠️ Saldo negativo! Considere solicitar empréstimo.', 'bad');
  }

  if (window.UI) UI.updateBudget();
}

// ─── desastres ────────────────────────────────────────────────────
function _triggerDisaster(type) {
  const bar = document.getElementById('disaster-bar');
  const txt = document.getElementById('disaster-text');

  if (type === 'TORNADO') {
    txt.textContent = '🌪️ TORNADO SE APROXIMANDO!';
    bar.style.display = 'block';
    notif('🌪️ Alerta: Tornado em 30 segundos!', 'disaster');
    setTimeout(function() {
      bar.style.display = 'none';
      const sx = Math.floor(Math.random() * GRID_SIZE);
      const sz = Math.floor(Math.random() * GRID_SIZE);
      for (let i = 0; i < 15; i++) {
        const cx = clamp(sx + Math.round(Math.random()*2-1)*i, 0, GRID_SIZE-1);
        const cz = clamp(sz + i, 0, GRID_SIZE-1);
        const cell = getCell(cx, cz);
        if (cell && cell.buildingId) _demolishBuilding(cx, cz);
      }
      notif('🌪️ Tornado passou! Verifique os danos.', 'disaster');
    }, 5000);

  } else if (type === 'EARTHQUAKE') {
    txt.textContent = '🏔️ TERREMOTO!';
    bar.style.display = 'block';
    notif('🏔️ Terremoto! Vistorie os edifícios.', 'disaster');
    buildings.forEach(function(b) {
      if (Math.random() < 0.3) {
        b.onFire = true;
        const wp = cellToWorld(b.cx, b.cz);
        CityRender.setFireParticles(b.id, wp.x, wp.z, true);
      }
    });
    setTimeout(function() { bar.style.display = 'none'; }, 4000);

  } else if (type === 'FLOOD') {
    txt.textContent = '🌊 INUNDAÇÃO!';
    bar.style.display = 'block';
    notif('🌊 Inundação! Áreas baixas em risco.', 'disaster');
    grid.forEach(function(cell) {
      if (cell.elevation < 0.25) {
        cell.zoneType = ZoneType.WATER;
        if (cell.buildingId) _demolishBuilding(cell.x, cell.z);
      }
    });
    setTimeout(function() {
      bar.style.display = 'none';
      // restaurar
      grid.forEach(function(cell) {
        if (cell.elevation >= 0.15 && cell.zoneType === ZoneType.WATER) cell.zoneType = ZoneType.NONE;
      });
    }, 8000);
  }
}

function _demolishBuilding(cx, cz) {
  const cell = getCell(cx, cz);
  if (!cell || !cell.buildingId) return;
  const b = buildings.get(cell.buildingId);
  if (b) {
    CityRender.setFireParticles(b.id, 0, 0, false);
  }
  buildings.delete(cell.buildingId);
  cell.buildingId = null;
  cell.zoneType = ZoneType.NONE;
  markChunkDirty(cx, cz);
}

// ─── ferramentas ─────────────────────────────────────────────────
function setZone(cx, cz, zt) {
  const cell = getCell(cx, cz);
  if (!cell || cell.zoneType === ZoneType.ROAD || cell.zoneType === ZoneType.WATER) return;
  if (cell.elevation < 0.15) return;
  cell.zoneType = zt;
  cell.buildingId = null;
  markChunkDirty(cx, cz);
}

function startRoad(cx, cz) { roadStart = { cx, cz }; }

function continueRoad(cx, cz) {
  if (!roadStart) return;
  // preview (não faz nada por ora)
}

function finishRoad(cx, cz) {
  if (!roadStart) return;
  const x0 = roadStart.cx, z0 = roadStart.cz;
  const x1 = cx, z1 = cz;
  roadStart = null;

  if (gameMode !== 'sandbox') {
    const len = Math.abs(x1-x0) + Math.abs(z1-z0);
    const cost = len * 200;
    if (budget.funds < cost) { notif('💸 Sem dinheiro para construir esta estrada!', 'bad'); return; }
    budget.funds -= cost;
  }

  // colocar células de estrada
  const dx = x1 > x0 ? 1 : x1 < x0 ? -1 : 0;
  const dz = z1 > z0 ? 1 : z1 < z0 ? -1 : 0;
  let cx2 = x0, cz2 = z0;
  while (cx2 !== x1 || cz2 !== z1) {
    const c = getCell(cx2, cz2);
    if (c && c.zoneType !== ZoneType.WATER) {
      if (c.buildingId) { buildings.delete(c.buildingId); c.buildingId = null; }
      c.zoneType = ZoneType.ROAD;
      c.roadId = null;
    }
    if (cx2 !== x1) cx2 += dx;
    else cz2 += dz;
  }
  const ce = getCell(x1, z1);
  if (ce && ce.zoneType !== ZoneType.WATER) ce.zoneType = ZoneType.ROAD;

  // criar segmento de estrada
  const seg = {
    id: uid(),
    x1: x0, z1: z0, x2: x1, z2: z1,
    roadType: activeRoadType,
    congestion: 0
  };
  roads.set(seg.id, seg);
  CityRender.addRoadSegment(seg);

  // semáforo em cruzamento
  if (Math.random() < 0.3) {
    const nodeId = uid();
    const mid = { id: nodeId, x: (x0+x1)/2, z: (z0+z1)/2 };
    CityRender.addTrafficLight(mid);
    roadNodes.set(nodeId, mid);
    // ciclo do semáforo
    let phase = 0;
    const phases = ['green','green','green','yellow','red','red','red','yellow'];
    setInterval(function() {
      phase = (phase+1) % phases.length;
      CityRender.updateTrafficLight(nodeId, phases[phase]);
    }, 3000);
  }

  // placa
  CityRender.addRoadSign(x0, z0, Math.random() < 0.3 ? 'STOP' : 'SPEED', 0);

  // reconstruir chunks afetados
  const minX = Math.min(x0,x1), maxX = Math.max(x0,x1);
  const minZ = Math.min(z0,z1), maxZ = Math.max(z0,z1);
  const chunks = new Set();
  for (let zz = minZ; zz <= maxZ; zz++) for (let xx = minX; xx <= maxX; xx++)
    chunks.add(Math.floor(xx/CHUNK_SIZE)+'_'+Math.floor(zz/CHUNK_SIZE));
  chunks.forEach(function(k) {
    const [ckx,ckz] = k.split('_').map(Number);
    CityRender.rebuildChunk(ckx, ckz, getChunkCells(ckx,ckz), buildings);
  });
}

function placeService(cx, cz, serviceType) {
  const cell = getCell(cx, cz);
  if (!cell || cell.zoneType === ZoneType.WATER) return;
  if (cell.buildingId || cell.isService) { notif('Célula já ocupada!','bad'); return; }

  const cost = SERVICE_COSTS[serviceType];
  if (gameMode !== 'sandbox' && budget.funds < cost) {
    notif('💸 Sem fundos para ' + SERVICE_NAMES[serviceType] + '! Custo: ' + fmt(cost), 'bad');
    return;
  }
  if (gameMode !== 'sandbox') budget.funds -= cost;

  const id = uid();
  const svc = { id, cx, cz, serviceType, level: 1 };
  services.set(id, svc);
  cell.isService = true;
  cell.serviceId = id;
  cell.zoneType = ZoneType.ROAD; // marca como ocupada

  // edifício visual de serviço
  const b = {
    id, cx, cz, zoneType: ZoneType.COMMERCIAL, level: 2,
    residents:0, workers:5, maxResidents:0, maxWorkers:10,
    happiness:1, health:1, onFire:false, fireProgress:0, diseased:false,
    age:0, demandTicks:0, hasPower:true, hasWater:true, hasSewer:true,
    fireCoverage:1, policeCoverage:1, healthCoverage:1,
    complaintText:null, complaintTimer:0, industrialType:0
  };
  buildings.set(id, b);
  markChunkDirty(cx, cz);
  notif('✅ ' + SERVICE_NAMES[serviceType] + ' construído!', 'good');
}

function demolish(cx, cz) {
  const cell = getCell(cx, cz);
  if (!cell) return;
  if (cell.buildingId) {
    const b = buildings.get(cell.buildingId);
    if (b) CityRender.setFireParticles(b.id, 0, 0, false);
    buildings.delete(cell.buildingId);
    cell.buildingId = null;
  }
  if (cell.roadId) {
    CityRender.removeRoadSegment(cell.roadId);
    roads.delete(cell.roadId);
    cell.roadId = null;
  }
  if (cell.isService) {
    services.delete(cell.serviceId);
    cell.isService = false; cell.serviceId = null;
  }
  cell.zoneType = ZoneType.NONE;
  markChunkDirty(cx, cz);
}

function plantTree(cx, cz) {
  const cell = getCell(cx, cz);
  if (!cell || cell.buildingId || cell.zoneType === ZoneType.ROAD || cell.zoneType === ZoneType.WATER) return;
  if (cell.treeIdx >= 0) return;
  const idx = trees.size;
  cell.treeIdx = idx;
  trees.set(idx, { cx, cz, idx });
  CityRender.setTree(idx, cx, cz, cell.elevation, 0.7 + Math.random()*0.6);
  // boost landValue vizinhos
  const dirs = [[-1,0],[1,0],[0,-1],[0,1]];
  for (const [dx,dz] of dirs) {
    const nc = getCell(cx+dx, cz+dz);
    if (nc) nc.landValue = clamp(nc.landValue + 0.05, 0, 1);
  }
}

// ─── terrain editing ──────────────────────────────────────────────
function editTerrain(cx, cz) {
  const radius = terrainRadius;
  const strength = terrainStrength * 0.015;
  for (let dz = -radius; dz <= radius; dz++) {
    for (let dx = -radius; dx <= radius; dx++) {
      const dist = Math.sqrt(dx*dx + dz*dz);
      if (dist > radius) continue;
      const factor = 1 - dist/radius;
      const c = getCell(cx+dx, cz+dz);
      if (!c) continue;
      if (terrainAction === 'raise') c.elevation = clamp(c.elevation + strength*factor, 0, 1);
      else if (terrainAction === 'lower') c.elevation = clamp(c.elevation - strength*factor, 0, 1);
      else if (terrainAction === 'smooth') {
        let sum = 0, cnt = 0;
        for (let dd = -1; dd <= 1; dd++) for (let ee = -1; ee <= 1; ee++) {
          const nc = getCell(cx+dx+dd, cz+dz+ee);
          if (nc) { sum += nc.elevation; cnt++; }
        }
        c.elevation = clamp(c.elevation * 0.7 + (sum/cnt) * 0.3, 0, 1);
      } else if (terrainAction === 'flatten') {
        const base = getCell(cx, cz);
        if (base) c.elevation = clamp(base.elevation, 0, 1);
      }
      heightmap[c.z * GRID_SIZE + c.x] = c.elevation;
      if (c.elevation < 0.15) c.zoneType = ZoneType.WATER;
      else if (c.zoneType === ZoneType.WATER) c.zoneType = ZoneType.NONE;
      CityRender.updateTerrainVertex(cx+dx, cz+dz, c.elevation, GRID_SIZE);
    }
  }
}

// ─── input handlers ──────────────────────────────────────────────
function onCellClick(cx, cz) {
  isPainting = true;
  _applyTool(cx, cz, true);
}

function onCellDrag(cx, cz) {
  if (!isPainting) return;
  _applyTool(cx, cz, false);
}

function onCellRelease() {
  if (activeTool === 'road' && roadStart) finishRoad(roadStart.cx, roadStart.cz);
  isPainting = false;
}

function _applyTool(cx, cz, isClick) {
  if (activeTool === 'pointer') {
    if (!isClick) return;
    const cell = getCell(cx, cz);
    if (cell && cell.buildingId) {
      selectedBuildingId = cell.buildingId;
      if (window.UI) UI.showInfoPanel(buildings.get(cell.buildingId));
    } else {
      selectedBuildingId = null;
      if (window.UI) UI.hideInfoPanel();
    }
  } else if (activeTool === 'zone' && activeZone !== null) {
    setZone(cx, cz, activeZone);
  } else if (activeTool === 'road') {
    if (isClick) startRoad(cx, cz);
    else continueRoad(cx, cz);
  } else if (activeTool === 'service' && activeServiceType !== null) {
    if (isClick) placeService(cx, cz, activeServiceType);
  } else if (activeTool === 'tree') {
    plantTree(cx, cz);
  } else if (activeTool === 'terrain') {
    editTerrain(cx, cz);
  } else if (activeTool === 'demolish') {
    demolish(cx, cz);
  }
}

// ─── save / load ─────────────────────────────────────────────────
function saveGame() {
  try {
    const data = {
      cityName, gameMode, funds: budget.funds,
      taxRates: budget.taxRates,
      clock: { year: clock.year, month: clock.month, day: clock.day, speed: clock.speed, seed: clock.seed },
      heightmap: Array.from(heightmap),
      grid: grid.map(function(c) { return { x:c.x, z:c.z, zoneType:c.zoneType, elevation:c.elevation, treeIdx:c.treeIdx }; }),
      buildings: Array.from(buildings.entries()).map(function([k,v]) { return v; }),
      roads: Array.from(roads.entries()).map(function([k,v]) { return v; }),
      services: Array.from(services.entries()).map(function([k,v]) { return v; }),
      loans, nextId
    };
    localStorage.setItem('cityviva_save', JSON.stringify(data));
    notif('💾 Cidade salva!', 'good');
  } catch(e) { notif('Erro ao salvar: ' + e.message, 'bad'); }
}

function loadGame() {
  try {
    const raw = localStorage.getItem('cityviva_save');
    if (!raw) return null;
    return JSON.parse(raw);
  } catch(e) { return null; }
}

function takeLoan(amount) {
  if (loans.length >= 3) { notif('Máximo de 3 empréstimos simultâneos!', 'bad'); return; }
  const rate = gameMode === 'hard' ? 0.025 : 0.015;
  const months = 24;
  const monthly = Math.round(amount * (1 + rate * months) / months);
  loans.push({ id: uid(), amount, totalOwed: amount*(1+rate*months), monthlyPayment: monthly, remainingMonths: months });
  budget.funds += amount;
  notif('🏦 Empréstimo de ' + fmt(amount) + ' aprovado! Parcela: ' + fmt(monthly) + '/mês', 'good');
}

// ─── UI ───────────────────────────────────────────────────────────
window.UI = {
  _stats: { pop:0, money:0, happy:0, power:0, water:0 },
  _feedItems: [],

  setup: function() {
    this._bindToolbar();
    this._bindTime();
    this._bindBudget();
    this._bindInfoPanel();
    this._bindFeed();
    this._bindSave();
  },

  setStats: function(s) { this._stats = s; },

  update: function() {
    const s = this._stats;
    const el = function(id) { return document.getElementById(id); };
    if (el('stat-pop')) el('stat-pop').textContent = s.pop ? s.pop.toLocaleString('pt-BR') : '0';
    if (el('stat-money')) el('stat-money').textContent = fmt(s.money !== undefined ? s.money : budget.funds);
    if (el('stat-happy')) el('stat-happy').textContent = s.happy !== undefined ? Math.round(s.happy*100)+'%' : '--';
    if (el('stat-power')) el('stat-power').textContent = s.power !== undefined ? Math.round(s.power*100)+'%' : '--';
    if (el('stat-water')) el('stat-water').textContent = s.water !== undefined ? Math.round(s.water*100)+'%' : '--';
    if (el('time-display')) {
      el('time-display').textContent = 'Ano ' + clock.year + ', ' + MONTH_NAMES[clock.month] + ' • ' + String(clock.hour).padStart(2,'0') + 'h';
    }
  },

  showNotif: function(text, type) {
    const stack = document.getElementById('notif-stack');
    if (!stack) return;
    const div = document.createElement('div');
    div.className = 'notif ' + (type||'');
    div.innerHTML = '<span>' + text + '</span>';
    div.addEventListener('click', function() { div.remove(); });
    stack.prepend(div);
    while (stack.children.length > 4) stack.lastChild.remove();
    setTimeout(function() { if (div.parentNode) div.remove(); }, 5000);
  },

  showInfoPanel: function(b) {
    if (!b) return;
    document.getElementById('info-panel').style.display = 'block';
    document.getElementById('info-title').textContent = b.zoneType === ZoneType.INDUSTRIAL ? INDUSTRIAL_NAMES[b.industrialType] : ['','Casa','Residência Média','Residencial Alto','Comércio','Indústria','Escritório','Parque'][b.zoneType] || 'Edifício';
    document.getElementById('info-type').textContent = ['','Residencial Baixo','Residencial Médio','Residencial Alto','Comercial','Industrial','Escritório','Parque'][b.zoneType] || '-';
    document.getElementById('info-level').textContent = 'Nível ' + b.level;
    const occ = Math.max(b.residents, b.workers);
    const maxOcc = Math.max(b.maxResidents, b.maxWorkers);
    document.getElementById('info-occ').textContent = occ + ' / ' + maxOcc;
    this._setBar('bar-happy', b.happiness);
    this._setBar('bar-power', b.hasPower ? 1 : 0);
    this._setBar('bar-water', b.hasWater ? 1 : 0);
    this._setBar('bar-health', b.healthCoverage);
    this._setBar('bar-safety', b.policeCoverage);
  },

  hideInfoPanel: function() {
    document.getElementById('info-panel').style.display = 'none';
  },

  _setBar: function(id, val) {
    const el = document.getElementById(id);
    if (el) el.style.width = Math.round((val||0)*100) + '%';
  },

  updateBudget: function() {
    const el = function(id, txt) { const e = document.getElementById(id); if(e) e.textContent = txt; };
    el('inc-res', '+' + fmt(budget.income.residential||0));
    el('inc-com', '+' + fmt(budget.income.commercial||0));
    el('inc-ind', '+' + fmt(budget.income.industrial||0));
    el('inc-off', '+' + fmt(budget.income.office||0));
    el('exp-road', '-' + fmt(budget.expenses.roads||0));
    el('exp-power', '-' + fmt(budget.expenses.power||0));
    el('exp-water', '-' + fmt(budget.expenses.water||0));
    el('exp-fire', '-' + fmt(budget.expenses.fire||0));
    el('exp-police', '-' + fmt(budget.expenses.police||0));
    el('exp-health', '-' + fmt(budget.expenses.health||0));
    el('exp-school', '-' + fmt(budget.expenses.school||0));
    el('exp-loan', '-' + fmt(budget.expenses.loans||0));
    const bal = budget.monthlyBalance;
    const balEl = document.getElementById('budget-balance');
    if (balEl) { balEl.textContent = (bal>=0?'+':'')+fmt(bal); balEl.style.color = bal>=0?'#22c55e':'#ef4444'; }
    // sliders
    ['res','com','ind','off'].forEach(function(k) {
      const el2 = document.getElementById('tax-'+k+'-val');
      const sl = document.getElementById('tax-'+k);
      if (el2 && sl) el2.textContent = sl.value + '%';
    });
  },

  addFeedItem: function(b) {
    if (!b.complaintText) return;
    const list = document.getElementById('feed-list');
    if (!list) return;
    const emojis = ['👨','👩','🧑','👴','👵','🧔'];
    const names = ['Carlos Silva','Maria Souza','João Lima','Ana Costa','Pedro Alves','Lucia Melo'];
    const idx = b.id % 6;
    const div = document.createElement('div');
    div.className = 'feed-item';
    div.innerHTML = '<div class="feed-avatar" style="background:#'+(Math.floor(Math.random()*16777215)).toString(16).padStart(6,'0')+'20">' + emojis[idx] + '</div>' +
      '<div class="feed-text"><div class="feed-name">' + names[idx] + '</div><div>' + b.complaintText + '</div><div class="feed-time">agora</div></div>';
    list.prepend(div);
    while (list.children.length > 20) list.lastChild.remove();
  },

  _bindToolbar: function() {
    // tool buttons
    document.querySelectorAll('.tool-btn[data-tool]').forEach(function(btn) {
      btn.addEventListener('click', function() {
        document.querySelectorAll('.tool-btn').forEach(function(b) { b.classList.remove('active'); });
        btn.classList.add('active');
        activeTool = btn.dataset.tool;
        if (btn.dataset.zone) activeZone = parseInt(btn.dataset.zone) || ZoneType[btn.dataset.zone];
        if (btn.dataset.road) activeRoadType = btn.dataset.road;
        document.getElementById('submenu').classList.remove('open');
        document.getElementById('terrain-submenu').classList.remove('open');
      });
    });

    // pointer
    document.getElementById('tool-pointer').addEventListener('click', function() {
      document.querySelectorAll('.tool-btn').forEach(function(b) { b.classList.remove('active'); });
      this.classList.add('active');
      activeTool = 'pointer';
    });

    // service submenu
    const toolService = document.getElementById('tool-service');
    if (toolService) {
      toolService.addEventListener('click', function() {
        const sm = document.getElementById('submenu');
        sm.innerHTML = '';
        const snames = ['⚡ Usina','💧 Água','🔥 Bombeiros','👮 Polícia','🏥 Hospital','🏫 Escola','🚽 Esgoto'];
        snames.forEach(function(name, i) {
          const btn = document.createElement('button');
          btn.className = 'sub-btn';
          btn.innerHTML = '<span class="icon">' + name.split(' ')[0] + '</span>' + name.split(' ').slice(1).join(' ') + '<br><span style="font-size:9px;color:#888">' + fmt(SERVICE_COSTS[i]) + '</span>';
          btn.addEventListener('click', function() {
            activeTool = 'service'; activeServiceType = i;
            sm.classList.remove('open');
            notif('Clique no mapa para construir: ' + SERVICE_NAMES[i], 'info');
          });
          sm.appendChild(btn);
        });
        sm.classList.toggle('open');
        document.getElementById('terrain-submenu').classList.remove('open');
      });
    }

    // terrain submenu
    const toolTerrain = document.getElementById('tool-terrain');
    if (toolTerrain) {
      toolTerrain.addEventListener('click', function() {
        activeTool = 'terrain';
        document.querySelectorAll('.tool-btn').forEach(function(b) { b.classList.remove('active'); });
        toolTerrain.classList.add('active');
        const ts = document.getElementById('terrain-submenu');
        ts.classList.toggle('open');
        document.getElementById('submenu').classList.remove('open');
      });
    }

    // terrain actions
    document.querySelectorAll('[data-taction]').forEach(function(btn) {
      btn.addEventListener('click', function() {
        document.querySelectorAll('[data-taction]').forEach(function(b) { b.classList.remove('active'); });
        btn.classList.add('active');
        terrainAction = btn.dataset.taction;
      });
    });
    const trSlider = document.getElementById('terrain-radius');
    if (trSlider) trSlider.addEventListener('input', function() {
      terrainRadius = parseInt(this.value);
      document.getElementById('terrain-radius-val').textContent = this.value;
    });
    const tsSlider = document.getElementById('terrain-strength');
    if (tsSlider) tsSlider.addEventListener('input', function() {
      terrainStrength = parseInt(this.value);
      document.getElementById('terrain-strength-val').textContent = this.value;
    });

    // budget
    document.getElementById('btn-budget-open').addEventListener('click', function() {
      document.getElementById('budget-modal').style.display = 'block';
      document.getElementById('overlay').style.display = 'block';
      UI.updateBudget();
    });
  },

  _bindTime: function() {
    const btns = { 'tbtn-pause': 0, 'tbtn-1x': 1, 'tbtn-3x': 3, 'tbtn-10x': 10, 'tbtn-30x': 30 };
    Object.entries(btns).forEach(function([id, speed]) {
      const btn = document.getElementById(id);
      if (!btn) return;
      btn.addEventListener('click', function() {
        document.querySelectorAll('.time-btn').forEach(function(b) { b.classList.remove('active'); });
        btn.classList.add('active');
        if (speed === 0) { clock.paused = true; }
        else { clock.paused = false; clock.speed = speed; }
      });
    });
    document.addEventListener('keydown', function(e) {
      if (e.target.tagName === 'INPUT') return;
      if (e.code === 'Space') { clock.paused = !clock.paused; e.preventDefault(); }
      if (e.key === '1') { clock.paused = false; clock.speed = 1; }
      if (e.key === '2') { clock.paused = false; clock.speed = 3; }
      if (e.key === '3') { clock.paused = false; clock.speed = 10; }
      if (e.key === '4') { clock.paused = false; clock.speed = 30; }
    });
  },

  _bindBudget: function() {
    const close = document.getElementById('close-budget');
    if (close) close.addEventListener('click', function() {
      document.getElementById('budget-modal').style.display = 'none';
      document.getElementById('overlay').style.display = 'none';
    });
    document.getElementById('overlay').addEventListener('click', function() {
      document.getElementById('budget-modal').style.display = 'none';
      document.getElementById('loan-modal').style.display = 'none';
      this.style.display = 'none';
    });
    const loanBtn = document.getElementById('btn-loan');
    if (loanBtn) loanBtn.addEventListener('click', function() {
      document.getElementById('loan-modal').style.display = 'block';
      document.getElementById('budget-modal').style.display = 'none';
    });
    const closeLoan = document.getElementById('close-loan');
    if (closeLoan) closeLoan.addEventListener('click', function() {
      document.getElementById('loan-modal').style.display = 'none';
      document.getElementById('overlay').style.display = 'none';
    });
    document.querySelectorAll('.loan-opt').forEach(function(opt) {
      opt.addEventListener('click', function() {
        takeLoan(parseInt(opt.dataset.val));
        document.getElementById('loan-modal').style.display = 'none';
        document.getElementById('overlay').style.display = 'none';
      });
    });
    const sbToggle = document.getElementById('btn-sandbox-toggle');
    if (sbToggle) sbToggle.addEventListener('click', function() {
      gameMode = gameMode === 'sandbox' ? 'normal' : 'sandbox';
      this.textContent = gameMode === 'sandbox' ? '🎮 Sandbox ON' : '🎮 Sandbox';
      notif(gameMode === 'sandbox' ? '🎮 Modo Sandbox ativado!' : '🏙️ Modo Normal ativado!', 'good');
    });
    // tax sliders
    ['res','com','ind','off'].forEach(function(k) {
      const sl = document.getElementById('tax-'+k);
      if (!sl) return;
      sl.addEventListener('input', function() {
        const val = parseInt(this.value)/100;
        if (k==='res') budget.taxRates.residential = val;
        else if (k==='com') budget.taxRates.commercial = val;
        else if (k==='ind') budget.taxRates.industrial = val;
        else budget.taxRates.office = val;
        document.getElementById('tax-'+k+'-val').textContent = this.value+'%';
      });
    });
  },

  _bindInfoPanel: function() {
    document.getElementById('btn-close-info').addEventListener('click', function() {
      document.getElementById('info-panel').style.display = 'none';
    });
    document.getElementById('btn-demolish').addEventListener('click', function() {
      if (selectedBuildingId) {
        const b = buildings.get(selectedBuildingId);
        if (b) { demolish(b.cx, b.cz); document.getElementById('info-panel').style.display = 'none'; }
      }
    });
    document.getElementById('btn-upgrade').addEventListener('click', function() {
      if (selectedBuildingId) {
        const b = buildings.get(selectedBuildingId);
        if (!b) return;
        const cost = b.level * 5000;
        if (budget.funds < cost && gameMode !== 'sandbox') { notif('💸 Sem fundos para melhorar!','bad'); return; }
        if (gameMode !== 'sandbox') budget.funds -= cost;
        if (b.level < 5) { b.level++; markChunkDirty(b.cx, b.cz); notif('⬆️ Edifício melhorado para nível '+b.level+'!','good'); }
      }
    });
  },

  _bindFeed: function() {
    const btn = document.getElementById('btn-toggle-feed');
    const feed = document.getElementById('social-feed');
    if (btn && feed) {
      btn.addEventListener('click', function() {
        feed.style.display = feed.style.display === 'block' ? 'none' : 'block';
      });
    }
  },

  _bindSave: function() {
    const btn = document.getElementById('btn-save');
    if (btn) btn.addEventListener('click', saveGame);
  }
};

// ─── new game modal ───────────────────────────────────────────────
function setupNewGameModal(canvas) {
  const modal = document.getElementById('newgame-modal');
  modal.style.display = 'flex';

  // mode buttons
  document.querySelectorAll('.mode-btn').forEach(function(btn) {
    btn.addEventListener('click', function() {
      document.querySelectorAll('.mode-btn').forEach(function(b) { b.classList.remove('sel'); });
      btn.classList.add('sel');
    });
  });

  // seed slider + minimap preview
  const seedSlider = document.getElementById('seed-slider');
  const seedVal = document.getElementById('seed-val');
  const preview = document.getElementById('minimap-preview');
  if (seedSlider) {
    seedSlider.addEventListener('input', function() {
      seedVal.textContent = this.value;
      _drawPreview(preview, parseInt(this.value));
    });
    _drawPreview(preview, 42);
  }

  // start
  const btnStart = document.getElementById('btn-start-game');
  if (btnStart) {
    btnStart.addEventListener('click', function() {
      const name = document.getElementById('input-city-name').value.trim() || 'Nova Esperança';
      const seed = parseInt(document.getElementById('seed-slider').value) || 42;
      const modeEl = document.querySelector('.mode-btn.sel');
      const mode = modeEl ? modeEl.dataset.mode : 'normal';
      modal.style.display = 'none';
      document.getElementById('loading').style.display = 'flex';
      document.getElementById('progress-fill').style.width = '50%';
      setTimeout(function() {
        document.getElementById('progress-fill').style.width = '100%';
        setTimeout(function() {
          document.getElementById('loading').style.display = 'none';
          startGame(canvas, name, mode, seed);
        }, 300);
      }, 200);
    });
  }
}

function _drawPreview(canvas, seed) {
  if (!canvas) return;
  const ctx = canvas.getContext('2d');
  const W = canvas.width || 300, H = canvas.height || 80;
  ctx.clearRect(0, 0, W, H);
  const gs = 64;
  const pw = W / gs, ph = H / gs;
  for (let z = 0; z < gs; z++) {
    for (let x = 0; x < gs; x++) {
      let v = 0;
      v += perlin(x/20, z/20, seed) * 0.6;
      v += perlin(x/10, z/10, seed+1) * 0.3;
      v += perlin(x/5, z/5, seed+2) * 0.1;
      v = clamp(v, 0, 1);
      if (v < 0.15) ctx.fillStyle = '#1565c0';
      else if (v < 0.45) ctx.fillStyle = '#4caf50';
      else if (v < 0.7) ctx.fillStyle = '#2e7d32';
      else ctx.fillStyle = '#7a6652';
      ctx.fillRect(x*pw, z*ph, Math.ceil(pw), Math.ceil(ph));
    }
  }
}

// ─── exportar API pública ─────────────────────────────────────────
window.CityEngine = {
  GRID_SIZE,
  init, getGameTime: function() { return clock.gameTime; },
  onCellClick, onCellDrag, onCellRelease,
  setActiveTool: function(t) { activeTool = t; },
  setActiveZone: function(z) { activeZone = z; },
  setActiveRoadType: function(r) { activeRoadType = r; },
  setTerrainAction: function(a) { terrainAction = a; },
  setTerrainRadius: function(r) { terrainRadius = r; },
  setTerrainStrength: function(s) { terrainStrength = s; },
  getBudget: function() { return budget; },
  takeLoan, saveGame,
};

})();

console.log('CityEngine carregado ✓');
