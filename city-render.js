'use strict';
// city-render.js — Pipeline Three.js para CidadeViva
// Requer THREE (r128) carregado globalmente via CDN

window.CityRender = (function () {
  // ─── estado privado ───────────────────────────────────────────────
  let _renderer, _scene, _camera, _canvas;
  let _terrainMesh, _waterMesh, _sunMesh;
  let _dirLight, _ambLight;
  let _waterMat;
  let _elapsedTime = 0;
  let _minimapTimer = 0;

  // chunks de edifícios: chave "cx_cz" → THREE.Mesh
  const _chunkMeshes = new Map();

  // estradas: id → THREE.Mesh
  const _roadMeshes = new Map();

  // semáforos: nodeId → {mesh, phase}
  const _trafficLights = new Map();

  // partículas de fogo: buildingId → {points, geo, positions, velocities}
  const _fireParticles = new Map();

  // veículos instanciados por tipo
  const _vehicleInstanced = {};
  const _vehicleActive = {};   // tipo → Set de ids ativos
  const _vehicleSlot = {};     // id → {type, slot}
  const MAX_VEHICLES_PER_TYPE = 200;

  // pedestres instanciados
  let _pedInstanced = null;
  const _pedActive = new Set();
  const _pedSlot = new Map(); // pedId → slot
  const MAX_PEDS = 200;

  // árvores instanciadas
  let _treeInstanced = null;
  const MAX_TREES = 5000;

  // câmera: target + orbit
  let _camTarget = new THREE.Vector3(0, 0, 0);
  let _camDist = 80;
  let _camTheta = 0.4;   // horizontal angle
  let _camPhi = 1.0;     // vertical angle (rad from up)
  let _camFlyTarget = null;
  let _camFlyTime = 0;

  // input
  let _mouse = { x: 0, y: 0, down: false, button: -1 };
  let _touch = { active: false, dist: 0, cx: 0, cz: 0 };

  // GRID_SIZE (definido pela engine)
  let _gridSize = 128;

  // ─── cores por zona ───────────────────────────────────────────────
  const ZONE_COLORS = {
    0: '#2d4a22', 1: '#a5d6a7', 2: '#66bb6a', 3: '#2e7d32',
    4: '#90caf9', 5: '#ff8a65', 6: '#ce93d8', 7: '#1b5e20',
    8: '#455a64', 9: '#1565c0'
  };
  const ZONE_COLORS_HEX = {
    0: 0x2d4a22, 1: 0xa5d6a7, 2: 0x66bb6a, 3: 0x2e7d32,
    4: 0x90caf9, 5: 0xff8a65, 6: 0xce93d8, 7: 0x1b5e20,
    8: 0x455a64, 9: 0x1565c0
  };

  // cores de veículos
  const CAR_COLORS = [0xe53935, 0x1e88e5, 0xffffff, 0x212121, 0xb0bec5, 0x43a047, 0xfdd835, 0xff7043, 0x7e57c2];

  // ─── materiais reutilizáveis ──────────────────────────────────────
  const _matCache = new Map();
  function getMat(color, opts) {
    const key = color + '|' + (opts && opts.transparent ? 't' : '');
    if (!_matCache.has(key)) {
      _matCache.set(key, new THREE.MeshLambertMaterial(Object.assign({ color }, opts || {})));
    }
    return _matCache.get(key);
  }
  function getToonMat(color) {
    const key = 'toon_' + color;
    if (!_matCache.has(key)) {
      _matCache.set(key, new THREE.MeshToonMaterial({ color }));
    }
    return _matCache.get(key);
  }

  // ─── helper: celula → mundo ───────────────────────────────────────
  function c2w(cx, cz, elev) {
    return new THREE.Vector3(cx - _gridSize / 2 + 0.5, (elev || 0) * 8, cz - _gridSize / 2 + 0.5);
  }

  // ─── init ─────────────────────────────────────────────────────────
  function init(canvas) {
    _canvas = canvas;
    _gridSize = (window.CityEngine && window.CityEngine.GRID_SIZE) || 128;

    // renderer
    _renderer = new THREE.WebGLRenderer({ canvas, antialias: true });
    _renderer.setPixelRatio(Math.min(window.devicePixelRatio, 2));
    _renderer.setSize(canvas.clientWidth, canvas.clientHeight);
    _renderer.shadowMap.enabled = true;
    _renderer.shadowMap.type = THREE.PCFSoftShadowMap;
    _renderer.setClearColor(0x87ceeb);

    // scene
    _scene = new THREE.Scene();
    _scene.fog = new THREE.Fog(0x87ceeb, 200, 600);

    // camera
    _camera = new THREE.PerspectiveCamera(55, canvas.clientWidth / canvas.clientHeight, 0.5, 2000);
    _updateCamera();

    // lights
    _dirLight = new THREE.DirectionalLight(0xffffff, 1.0);
    _dirLight.position.set(80, 150, 60);
    _dirLight.castShadow = true;
    _dirLight.shadow.mapSize.set(1024, 1024);
    _dirLight.shadow.camera.near = 1;
    _dirLight.shadow.camera.far = 600;
    _dirLight.shadow.camera.left = -200;
    _dirLight.shadow.camera.right = 200;
    _dirLight.shadow.camera.top = 200;
    _dirLight.shadow.camera.bottom = -200;
    _scene.add(_dirLight);

    _ambLight = new THREE.AmbientLight(0x87ceeb, 0.5);
    _scene.add(_ambLight);

    // sol
    const sunGeo = new THREE.SphereGeometry(4, 8, 8);
    _sunMesh = new THREE.Mesh(sunGeo, new THREE.MeshBasicMaterial({ color: 0xffee44 }));
    _scene.add(_sunMesh);

    // input
    _setupInput();

    // resize
    window.addEventListener('resize', _onResize);

    console.log('CityRender: cena inicializada');
  }

  // ─── terreno ──────────────────────────────────────────────────────
  function buildTerrain(heightmap, gridSize) {
    _gridSize = gridSize;
    if (_terrainMesh) { _scene.remove(_terrainMesh); _terrainMesh.geometry.dispose(); }

    const geo = new THREE.PlaneGeometry(gridSize, gridSize, gridSize - 1, gridSize - 1);
    geo.rotateX(-Math.PI / 2);

    const pos = geo.attributes.position;
    const colors = [];

    for (let i = 0; i < pos.count; i++) {
      const ix = i % gridSize;
      const iz = Math.floor(i / gridSize);
      const elev = heightmap[iz * gridSize + ix] || 0;
      pos.setY(i, elev * 8);

      // cor por elevação
      let r, g, b;
      if (elev < 0.15) { r = 0.76; g = 0.70; b = 0.50; }       // areia
      else if (elev < 0.45) { r = 0.29; g = 0.49; b = 0.25; }  // grama
      else if (elev < 0.70) { r = 0.18; g = 0.35; b = 0.11; }  // grama escura
      else { r = 0.48; g = 0.40; b = 0.40; }                    // rocha
      colors.push(r, g, b);
    }

    geo.setAttribute('color', new THREE.Float32BufferAttribute(colors, 3));
    pos.needsUpdate = true;
    geo.computeVertexNormals();

    const mat = new THREE.MeshLambertMaterial({ vertexColors: true });
    _terrainMesh = new THREE.Mesh(geo, mat);
    _terrainMesh.receiveShadow = true;
    _terrainMesh.name = 'terrain';
    _scene.add(_terrainMesh);
  }

  // ─── água ─────────────────────────────────────────────────────────
  function buildWater(gridSize) {
    if (_waterMesh) { _scene.remove(_waterMesh); }

    const waterVert = `
      varying vec2 vUv;
      void main() { vUv = uv; gl_Position = projectionMatrix * modelViewMatrix * vec4(position, 1.0); }
    `;
    const waterFrag = `
      uniform float uTime;
      varying vec2 vUv;
      void main() {
        float wave = sin(vUv.x * 30.0 + uTime * 1.5) * 0.04 + cos(vUv.y * 25.0 + uTime * 1.2) * 0.03;
        vec3 col = vec3(0.08 + wave, 0.35 + wave * 0.5, 0.72 + wave * 0.3);
        gl_FragColor = vec4(col, 0.78);
      }
    `;
    _waterMat = new THREE.ShaderMaterial({
      vertexShader: waterVert,
      fragmentShader: waterFrag,
      uniforms: { uTime: { value: 0 } },
      transparent: true,
      side: THREE.DoubleSide
    });

    const geo = new THREE.PlaneGeometry(gridSize, gridSize, 1, 1);
    geo.rotateX(-Math.PI / 2);
    _waterMesh = new THREE.Mesh(geo, _waterMat);
    _waterMesh.position.y = 0.9;
    _waterMesh.renderOrder = 1;
    _scene.add(_waterMesh);
  }

  // ─── céu / dia-noite ──────────────────────────────────────────────
  function updateSky(gameTime) {
    // gameTime 0..1 (posição no dia)
    const t = gameTime;
    const sunAngle = t * Math.PI * 2 - Math.PI / 2;
    const sunHeight = Math.sin(sunAngle);
    const sunX = Math.cos(sunAngle);

    _dirLight.position.set(sunX * 150, sunHeight * 150, 60);
    _dirLight.intensity = Math.max(0, sunHeight) * 1.0 + 0.1;
    _sunMesh.position.copy(_dirLight.position.clone().normalize().multiplyScalar(200));

    // cores de fundo
    const nightColor = new THREE.Color(0x050510);
    const dawnColor = new THREE.Color(0xff7043);
    const dayColor = new THREE.Color(0x87ceeb);

    let skyColor;
    if (t < 0.2) skyColor = nightColor.clone().lerp(dawnColor, t / 0.2);
    else if (t < 0.35) skyColor = dawnColor.clone().lerp(dayColor, (t - 0.2) / 0.15);
    else if (t < 0.7) skyColor = dayColor.clone();
    else if (t < 0.8) skyColor = dayColor.clone().lerp(dawnColor, (t - 0.7) / 0.1);
    else skyColor = dawnColor.clone().lerp(nightColor, (t - 0.8) / 0.2);

    _renderer.setClearColor(skyColor);
    _scene.fog.color.copy(skyColor);

    const ambIntensity = Math.max(0.05, sunHeight * 0.5 + 0.2);
    _ambLight.color.copy(skyColor);
    _ambLight.intensity = ambIntensity;
  }

  // ─── edifícios por chunk ──────────────────────────────────────────
  function rebuildChunk(chunkX, chunkZ, cells, buildings) {
    const key = chunkX + '_' + chunkZ;
    const old = _chunkMeshes.get(key);
    if (old) { _scene.remove(old); old.geometry.dispose(); }

    const geoms = [];
    cells.forEach(function(cell) {
      if (!cell.buildingId) return;
      const b = buildings.get(cell.buildingId);
      if (!b) return;

      const cx = cell.x;
      const cz = cell.z;
      const elev = cell.elevation;
      const worldPos = c2w(cx, cz, elev);

      let h = 0.5 + (b.level - 1) * 0.8;
      const w = 0.75;

      const geo = new THREE.BoxGeometry(w, h, w);
      geo.translate(worldPos.x, worldPos.y + h / 2, worldPos.z);

      const color = ZONE_COLORS_HEX[cell.zoneType] || 0xaaaaaa;
      // topo levemente diferente para nível alto
      geoms.push({ geo, color });
    });

    if (geoms.length === 0) { _chunkMeshes.delete(key); return; }

    // merge manual
    const merged = _mergeGeos(geoms);
    const mat = new THREE.MeshToonMaterial({ vertexColors: true });
    const mesh = new THREE.Mesh(merged, mat);
    mesh.castShadow = true;
    mesh.receiveShadow = true;
    _scene.add(mesh);
    _chunkMeshes.set(key, mesh);
  }

  function _mergeGeos(items) {
    let totalVerts = 0;
    items.forEach(function(it) { totalVerts += it.geo.attributes.position.count; });

    const positions = new Float32Array(totalVerts * 3);
    const normals = new Float32Array(totalVerts * 3);
    const colors = new Float32Array(totalVerts * 3);
    let offset = 0;

    items.forEach(function(it) {
      const p = it.geo.attributes.position.array;
      const n = it.geo.attributes.normal ? it.geo.attributes.normal.array : new Float32Array(p.length);
      const col = new THREE.Color(it.color);
      const cnt = it.geo.attributes.position.count;
      for (let i = 0; i < cnt; i++) {
        positions[(offset + i) * 3] = p[i * 3];
        positions[(offset + i) * 3 + 1] = p[i * 3 + 1];
        positions[(offset + i) * 3 + 2] = p[i * 3 + 2];
        normals[(offset + i) * 3] = n[i * 3];
        normals[(offset + i) * 3 + 1] = n[i * 3 + 1];
        normals[(offset + i) * 3 + 2] = n[i * 3 + 2];
        colors[(offset + i) * 3] = col.r;
        colors[(offset + i) * 3 + 1] = col.g;
        colors[(offset + i) * 3 + 2] = col.b;
      }
      offset += cnt;
    });

    const geo = new THREE.BufferGeometry();
    geo.setAttribute('position', new THREE.BufferAttribute(positions, 3));
    geo.setAttribute('normal', new THREE.BufferAttribute(normals, 3));
    geo.setAttribute('color', new THREE.BufferAttribute(colors, 3));

    // índices (boxgeometry é indexed)
    let idxArr = [];
    let vOffset = 0;
    items.forEach(function(it) {
      if (it.geo.index) {
        const idx = it.geo.index.array;
        for (let i = 0; i < idx.length; i++) idxArr.push(idx[i] + vOffset);
      }
      vOffset += it.geo.attributes.position.count;
    });
    if (idxArr.length > 0) geo.setIndex(idxArr);
    geo.computeVertexNormals();
    return geo;
  }

  // ─── partículas de fogo ───────────────────────────────────────────
  function setFireParticles(buildingId, wx, wz, on) {
    if (!on) {
      const fp = _fireParticles.get(buildingId);
      if (fp) { _scene.remove(fp.points); fp.geo.dispose(); _fireParticles.delete(buildingId); }
      return;
    }
    if (_fireParticles.has(buildingId)) return;

    const count = 40;
    const positions = new Float32Array(count * 3);
    const velocities = [];
    for (let i = 0; i < count; i++) {
      positions[i * 3] = wx + (Math.random() - 0.5) * 0.6;
      positions[i * 3 + 1] = 0.5 + Math.random() * 1.5;
      positions[i * 3 + 2] = wz + (Math.random() - 0.5) * 0.6;
      velocities.push({ vx: (Math.random() - 0.5) * 0.02, vy: 0.03 + Math.random() * 0.04, vz: (Math.random() - 0.5) * 0.02 });
    }
    const geo = new THREE.BufferGeometry();
    geo.setAttribute('position', new THREE.BufferAttribute(positions, 3));
    const mat = new THREE.PointsMaterial({ color: 0xff5500, size: 0.25, transparent: true, opacity: 0.85 });
    const pts = new THREE.Points(geo, mat);
    _scene.add(pts);
    _fireParticles.set(buildingId, { points: pts, geo, positions, velocities, baseX: wx, baseZ: wz });
  }

  function _updateFire(dt) {
    _fireParticles.forEach(function(fp) {
      const pos = fp.positions;
      const cnt = pos.length / 3;
      for (let i = 0; i < cnt; i++) {
        fp.velocities[i].vy += 0.001;
        pos[i * 3] += fp.velocities[i].vx;
        pos[i * 3 + 1] += fp.velocities[i].vy;
        pos[i * 3 + 2] += fp.velocities[i].vz;
        // reset quando sobe demais
        if (pos[i * 3 + 1] > fp.baseY + 4 || Math.random() < 0.01) {
          pos[i * 3] = fp.baseX + (Math.random() - 0.5) * 0.6;
          pos[i * 3 + 1] = 0.5;
          pos[i * 3 + 2] = fp.baseZ + (Math.random() - 0.5) * 0.6;
          fp.velocities[i].vy = 0.03 + Math.random() * 0.04;
        }
      }
      fp.geo.attributes.position.needsUpdate = true;
    });
  }

  // ─── estradas ─────────────────────────────────────────────────────
  const ROAD_WIDTH = { DIRT: 0.6, PAVED: 0.8, AVENUE: 1.2, HIGHWAY: 1.8 };
  const ROAD_COLOR = { DIRT: 0x8d6e63, PAVED: 0x546e7a, AVENUE: 0x37474f, HIGHWAY: 0x212121 };

  function addRoadSegment(seg) {
    const rtype = seg.roadType || 'PAVED';
    const w = ROAD_WIDTH[rtype] || 0.8;
    const color = ROAD_COLOR[rtype] || 0x546e7a;

    const x1 = seg.x1 - _gridSize / 2 + 0.5;
    const z1 = seg.z1 - _gridSize / 2 + 0.5;
    const x2 = seg.x2 - _gridSize / 2 + 0.5;
    const z2 = seg.z2 - _gridSize / 2 + 0.5;

    const len = Math.sqrt((x2 - x1) ** 2 + (z2 - z1) ** 2);
    if (len < 0.01) return;

    const mid = new THREE.Vector3((x1 + x2) / 2, seg.y || 0.1, (z1 + z2) / 2);
    const angle = Math.atan2(z2 - z1, x2 - x1);

    const geo = new THREE.PlaneGeometry(len, w);
    geo.rotateX(-Math.PI / 2);
    geo.rotateY(-angle);
    geo.translate(mid.x, mid.y, mid.z);

    const mat = getMat(color);
    const mesh = new THREE.Mesh(geo, mat);
    mesh.receiveShadow = true;
    _scene.add(mesh);
    _roadMeshes.set(seg.id, mesh);
  }

  function removeRoadSegment(id) {
    const m = _roadMeshes.get(id);
    if (m) { _scene.remove(m); m.geometry.dispose(); _roadMeshes.delete(id); }
  }

  // ─── semáforos ────────────────────────────────────────────────────
  function addTrafficLight(node) {
    const wx = node.x - _gridSize / 2;
    const wz = node.z - _gridSize / 2;

    const pole = new THREE.Mesh(
      new THREE.CylinderGeometry(0.03, 0.03, 0.8, 5),
      getMat(0x333333)
    );
    const head = new THREE.Mesh(
      new THREE.BoxGeometry(0.12, 0.22, 0.1),
      getMat(0x111111)
    );
    const light = new THREE.Mesh(
      new THREE.SphereGeometry(0.045, 6, 6),
      new THREE.MeshBasicMaterial({ color: 0x00cc00 })
    );
    pole.position.set(wx + 0.5, 0.4, wz + 0.5);
    head.position.set(wx + 0.5, 0.9, wz + 0.5);
    light.position.set(wx + 0.5, 0.98, wz + 0.5);
    _scene.add(pole); _scene.add(head); _scene.add(light);

    _trafficLights.set(node.id, { pole, head, light, phase: 'green' });
  }

  function updateTrafficLight(nodeId, phase) {
    const tl = _trafficLights.get(nodeId);
    if (!tl) return;
    const colors = { green: 0x00cc00, yellow: 0xffcc00, red: 0xcc0000 };
    tl.light.material.color.setHex(colors[phase] || 0x00cc00);
    tl.phase = phase;
  }

  // ─── placas de trânsito ───────────────────────────────────────────
  function addRoadSign(wx, wz, type, rotation) {
    const canvas2d = document.createElement('canvas');
    canvas2d.width = 64; canvas2d.height = 64;
    const ctx = canvas2d.getContext('2d');

    if (type === 'STOP') {
      ctx.fillStyle = '#cc0000';
      ctx.beginPath();
      for (let i = 0; i < 8; i++) {
        const a = (i / 8) * Math.PI * 2 + Math.PI / 8;
        const r = 28;
        i === 0 ? ctx.moveTo(32 + r * Math.cos(a), 32 + r * Math.sin(a))
                : ctx.lineTo(32 + r * Math.cos(a), 32 + r * Math.sin(a));
      }
      ctx.closePath(); ctx.fill();
      ctx.fillStyle = '#fff';
      ctx.font = 'bold 14px sans-serif';
      ctx.textAlign = 'center'; ctx.textBaseline = 'middle';
      ctx.fillText('PARE', 32, 32);
    } else {
      ctx.fillStyle = '#fff';
      ctx.strokeStyle = '#333';
      ctx.lineWidth = 3;
      ctx.beginPath();
      ctx.arc(32, 32, 28, 0, Math.PI * 2);
      ctx.fill(); ctx.stroke();
      ctx.fillStyle = '#000';
      ctx.font = 'bold 16px sans-serif';
      ctx.textAlign = 'center'; ctx.textBaseline = 'middle';
      ctx.fillText('40', 32, 32);
    }

    const tex = new THREE.CanvasTexture(canvas2d);
    const mat = new THREE.SpriteMaterial({ map: tex });
    const sprite = new THREE.Sprite(mat);
    sprite.scale.set(0.4, 0.4, 1);
    sprite.position.set(wx - _gridSize / 2, 1.0, wz - _gridSize / 2);
    _scene.add(sprite);
  }

  // ─── veículos instanciados ────────────────────────────────────────
  function initVehicles() {
    const types = [
      { key: 'CAR', color: 0xe53935, w: 0.4, h: 0.15, d: 0.25 },
      { key: 'TRUCK', color: 0x607d8b, w: 0.55, h: 0.22, d: 0.28 },
      { key: 'BUS', color: 0xf57f17, w: 0.65, h: 0.28, d: 0.25 },
      { key: 'AMBULANCE', color: 0xffffff, w: 0.45, h: 0.22, d: 0.28 },
      { key: 'FIRE_TRUCK', color: 0xc62828, w: 0.55, h: 0.25, d: 0.3 },
      { key: 'POLICE_CAR', color: 0x1a237e, w: 0.42, h: 0.18, d: 0.26 }
    ];

    types.forEach(function(t) {
      const geo = new THREE.BoxGeometry(t.w, t.h, t.d);
      const mat = new THREE.MeshToonMaterial({ color: t.color });
      const im = new THREE.InstancedMesh(geo, mat, MAX_VEHICLES_PER_TYPE);
      im.instanceMatrix.setUsage(THREE.DynamicDrawUsage);
      im.count = 0;
      _scene.add(im);
      _vehicleInstanced[t.key] = im;
      _vehicleActive[t.key] = new Map(); // id → slot
    });
  }

  function updateVehicle(v) {
    const typeKey = ['CAR', 'TRUCK', 'BUS', 'AMBULANCE', 'FIRE_TRUCK', 'POLICE_CAR'][v.type] || 'CAR';
    const im = _vehicleInstanced[typeKey];
    if (!im) return;

    let slot;
    if (_vehicleSlot[v.id] !== undefined) {
      slot = _vehicleSlot[v.id].slot;
    } else {
      slot = im.count;
      if (slot >= MAX_VEHICLES_PER_TYPE) return;
      im.count++;
      _vehicleSlot[v.id] = { type: typeKey, slot };
    }

    const dummy = new THREE.Object3D();
    dummy.position.set(v.wx - _gridSize / 2, (v.elev || 0) * 8 + 0.12, v.wz - _gridSize / 2);
    if (v.angle !== undefined) dummy.rotation.y = v.angle;
    dummy.updateMatrix();
    im.setMatrixAt(slot, dummy.matrix);
    if (v.color !== undefined && im.instanceColor) {
      im.setColorAt(slot, new THREE.Color(CAR_COLORS[v.color % CAR_COLORS.length]));
    }
    im.instanceMatrix.needsUpdate = true;
    if (im.instanceColor) im.instanceColor.needsUpdate = true;
  }

  function removeVehicle(id) {
    const info = _vehicleSlot[id];
    if (!info) return;
    const im = _vehicleInstanced[info.type];
    if (!im) return;
    // swap com último
    const last = im.count - 1;
    if (info.slot !== last) {
      const m = new THREE.Matrix4();
      im.getMatrixAt(last, m);
      im.setMatrixAt(info.slot, m);
      // atualiza mapeamento
      for (const [vid, vinfo] of Object.entries(_vehicleSlot)) {
        if (vinfo.type === info.type && vinfo.slot === last) {
          _vehicleSlot[vid] = { type: info.type, slot: info.slot };
          break;
        }
      }
    }
    im.count--;
    im.instanceMatrix.needsUpdate = true;
    delete _vehicleSlot[id];
  }

  // ─── pedestres instanciados ───────────────────────────────────────
  function initPedestrians() {
    const geo = new THREE.BoxGeometry(0.1, 0.25, 0.1);
    const mat = new THREE.MeshToonMaterial({ color: 0xffcc80 });
    _pedInstanced = new THREE.InstancedMesh(geo, mat, MAX_PEDS);
    _pedInstanced.instanceMatrix.setUsage(THREE.DynamicDrawUsage);
    _pedInstanced.count = 0;
    _scene.add(_pedInstanced);
  }

  function updatePedestrian(p) {
    if (!_pedInstanced) return;
    let slot;
    if (_pedSlot.has(p.id)) {
      slot = _pedSlot.get(p.id);
    } else {
      slot = _pedInstanced.count;
      if (slot >= MAX_PEDS) return;
      _pedInstanced.count++;
      _pedSlot.set(p.id, slot);
    }
    const bob = Math.sin(_elapsedTime * 4 + p.id * 0.5) * 0.02;
    const dummy = new THREE.Object3D();
    dummy.position.set(p.wx - _gridSize / 2, (p.elev || 0) * 8 + 0.13 + bob, p.wz - _gridSize / 2);
    dummy.updateMatrix();
    _pedInstanced.setMatrixAt(slot, dummy.matrix);
    _pedInstanced.instanceMatrix.needsUpdate = true;
  }

  function removePedestrian(id) {
    if (!_pedInstanced || !_pedSlot.has(id)) return;
    const slot = _pedSlot.get(id);
    const last = _pedInstanced.count - 1;
    if (slot !== last) {
      const m = new THREE.Matrix4();
      _pedInstanced.getMatrixAt(last, m);
      _pedInstanced.setMatrixAt(slot, m);
      _pedSlot.forEach(function(s, vid) { if (s === last) _pedSlot.set(vid, slot); });
    }
    _pedInstanced.count--;
    _pedInstanced.instanceMatrix.needsUpdate = true;
    _pedSlot.delete(id);
  }

  // ─── árvores instanciadas ─────────────────────────────────────────
  function _initTrees() {
    // tronco + copa merged
    const trunk = new THREE.CylinderGeometry(0.04, 0.06, 0.45, 5);
    trunk.translate(0, 0.225, 0);
    const canopy = new THREE.ConeGeometry(0.3, 0.7, 6);
    canopy.translate(0, 0.8, 0);

    const trunkArr = trunk.attributes.position.array;
    const canopyArr = canopy.attributes.position.array;
    const merged = new Float32Array(trunkArr.length + canopyArr.length);
    merged.set(trunkArr, 0);
    merged.set(canopyArr, trunkArr.length);

    const geo = new THREE.BufferGeometry();
    geo.setAttribute('position', new THREE.BufferAttribute(merged, 3));
    geo.computeVertexNormals();

    const mat = new THREE.MeshToonMaterial({ color: 0x2e7d32 });
    _treeInstanced = new THREE.InstancedMesh(geo, mat, MAX_TREES);
    _treeInstanced.instanceMatrix.setUsage(THREE.DynamicDrawUsage);
    _treeInstanced.count = 0;
    _scene.add(_treeInstanced);
  }

  function setTree(idx, cx, cz, elevation, scale) {
    if (!_treeInstanced) _initTrees();
    const wx = cx - _gridSize / 2 + 0.5;
    const wz = cz - _gridSize / 2 + 0.5;
    const dummy = new THREE.Object3D();
    dummy.position.set(wx, elevation * 8, wz);
    dummy.scale.setScalar(scale || (0.8 + Math.random() * 0.4));
    dummy.rotation.y = Math.random() * Math.PI * 2;
    dummy.updateMatrix();
    _treeInstanced.setMatrixAt(idx, dummy.matrix);
    if (idx >= _treeInstanced.count) _treeInstanced.count = idx + 1;
    _treeInstanced.instanceMatrix.needsUpdate = true;
  }

  function removeTree(idx) {
    if (!_treeInstanced) return;
    const dummy = new THREE.Object3D();
    dummy.scale.setScalar(0);
    dummy.updateMatrix();
    _treeInstanced.setMatrixAt(idx, dummy.matrix);
    _treeInstanced.instanceMatrix.needsUpdate = true;
  }

  // ─── minimap ──────────────────────────────────────────────────────
  function renderMinimap(grid, gridSize) {
    const canvas2d = document.getElementById('minimap-canvas');
    if (!canvas2d) return;
    const ctx = canvas2d.getContext('2d');
    const W = canvas2d.width;
    const H = canvas2d.height;
    const scale = W / gridSize;

    ctx.clearRect(0, 0, W, H);

    for (let z = 0; z < gridSize; z++) {
      for (let x = 0; x < gridSize; x++) {
        const cell = grid[z * gridSize + x];
        if (!cell) continue;
        ctx.fillStyle = ZONE_COLORS[cell.zoneType] || '#2d4a22';
        ctx.fillRect(x * scale, z * scale, Math.ceil(scale), Math.ceil(scale));
      }
    }

    // câmera frustum
    const hw = gridSize / 2;
    const tx = (_camTarget.x + hw) * scale;
    const tz = (_camTarget.z + hw) * scale;
    const fr = _camDist * 0.15 * scale;
    ctx.strokeStyle = 'rgba(255,255,255,0.7)';
    ctx.lineWidth = 1.5;
    ctx.strokeRect(tx - fr, tz - fr, fr * 2, fr * 2);
  }

  // ─── raycasting ───────────────────────────────────────────────────
  function getGridCell(mx, my) {
    if (!_terrainMesh) return null;
    const rect = _canvas.getBoundingClientRect();
    const nx = ((mx - rect.left) / rect.width) * 2 - 1;
    const ny = -((my - rect.top) / rect.height) * 2 + 1;

    const raycaster = new THREE.Raycaster();
    raycaster.setFromCamera({ x: nx, y: ny }, _camera);

    const plane = new THREE.Plane(new THREE.Vector3(0, 1, 0), 0);
    const pt = new THREE.Vector3();
    raycaster.ray.intersectPlane(plane, pt);
    if (!pt) return null;

    const cx = Math.floor(pt.x + _gridSize / 2);
    const cz = Math.floor(pt.z + _gridSize / 2);
    if (cx < 0 || cx >= _gridSize || cz < 0 || cz >= _gridSize) return null;
    return { x: cx, z: cz };
  }

  // ─── câmera ───────────────────────────────────────────────────────
  function _updateCamera() {
    const x = _camTarget.x + _camDist * Math.sin(_camPhi) * Math.cos(_camTheta);
    const y = _camTarget.y + _camDist * Math.cos(_camPhi);
    const z = _camTarget.z + _camDist * Math.sin(_camPhi) * Math.sin(_camTheta);
    _camera.position.set(x, y, z);
    _camera.lookAt(_camTarget);
  }

  function flyTo(wx, wz) {
    _camFlyTarget = new THREE.Vector3(wx - _gridSize / 2, 0, wz - _gridSize / 2);
    _camFlyTime = 0;
  }

  // ─── terrain edit ─────────────────────────────────────────────────
  function updateTerrainVertex(cx, cz, newHeight, gridSize) {
    if (!_terrainMesh) return;
    const idx = cz * gridSize + cx;
    const pos = _terrainMesh.geometry.attributes.position;
    pos.setY(idx, newHeight * 8);
    pos.needsUpdate = true;
    _terrainMesh.geometry.computeVertexNormals();
  }

  // ─── input ────────────────────────────────────────────────────────
  function _setupInput() {
    let lastX = 0, lastY = 0;
    let isDragging = false;

    _canvas.addEventListener('mousedown', function(e) {
      _mouse.down = true; _mouse.button = e.button;
      lastX = e.clientX; lastY = e.clientY;
      isDragging = false;
      if (e.button === 0) {
        const cell = getGridCell(e.clientX, e.clientY);
        if (cell && window.CityEngine) window.CityEngine.onCellClick(cell.x, cell.z);
      }
    });

    _canvas.addEventListener('mousemove', function(e) {
      _mouse.x = e.clientX; _mouse.y = e.clientY;
      const dx = e.clientX - lastX;
      const dy = e.clientY - lastY;
      if (_mouse.down) {
        isDragging = Math.abs(dx) + Math.abs(dy) > 3;
        if (_mouse.button === 2 || _mouse.button === 1) {
          // pan / orbit
          _camTheta -= dx * 0.005;
          _camPhi = Math.max(0.26, Math.min(1.4, _camPhi + dy * 0.005));
          _updateCamera();
        } else if (_mouse.button === 0 && isDragging) {
          const cell = getGridCell(e.clientX, e.clientY);
          if (cell && window.CityEngine) window.CityEngine.onCellDrag(cell.x, cell.z);
        }
        lastX = e.clientX; lastY = e.clientY;
      }
    });

    _canvas.addEventListener('mouseup', function(e) {
      if (_mouse.button === 0 && window.CityEngine) window.CityEngine.onCellRelease();
      _mouse.down = false;
    });

    _canvas.addEventListener('wheel', function(e) {
      _camDist = Math.max(10, Math.min(300, _camDist + e.deltaY * 0.15));
      _updateCamera();
    });

    _canvas.addEventListener('contextmenu', function(e) { e.preventDefault(); });

    // touch
    _canvas.addEventListener('touchstart', function(e) {
      e.preventDefault();
      if (e.touches.length === 1) {
        const t = e.touches[0];
        lastX = t.clientX; lastY = t.clientY;
        const cell = getGridCell(t.clientX, t.clientY);
        if (cell && window.CityEngine) window.CityEngine.onCellClick(cell.x, cell.z);
      } else if (e.touches.length === 2) {
        const dx = e.touches[0].clientX - e.touches[1].clientX;
        const dz = e.touches[0].clientY - e.touches[1].clientY;
        _touch.dist = Math.sqrt(dx * dx + dz * dz);
      }
    }, { passive: false });

    _canvas.addEventListener('touchmove', function(e) {
      e.preventDefault();
      if (e.touches.length === 1) {
        const t = e.touches[0];
        const dx = t.clientX - lastX;
        const dy = t.clientY - lastY;
        // pan
        const right = new THREE.Vector3(Math.cos(_camTheta), 0, Math.sin(_camTheta));
        const fwd = new THREE.Vector3(-Math.sin(_camTheta), 0, Math.cos(_camTheta));
        const panSpeed = _camDist * 0.003;
        _camTarget.addScaledVector(right, -dx * panSpeed);
        _camTarget.addScaledVector(fwd, dy * panSpeed);
        lastX = t.clientX; lastY = t.clientY;
        _updateCamera();
        const cell = getGridCell(t.clientX, t.clientY);
        if (cell && window.CityEngine) window.CityEngine.onCellDrag(cell.x, cell.z);
      } else if (e.touches.length === 2) {
        const dx = e.touches[0].clientX - e.touches[1].clientX;
        const dz = e.touches[0].clientY - e.touches[1].clientY;
        const dist = Math.sqrt(dx * dx + dz * dz);
        _camDist = Math.max(10, Math.min(300, _camDist * (_touch.dist / dist)));
        _touch.dist = dist;
        _updateCamera();
      }
    }, { passive: false });

    _canvas.addEventListener('touchend', function(e) {
      if (window.CityEngine) window.CityEngine.onCellRelease();
    });

    // minimap click
    const mm = document.getElementById('minimap');
    if (mm) {
      mm.addEventListener('click', function(e) {
        const rect = mm.getBoundingClientRect();
        const px = (e.clientX - rect.left) / rect.width;
        const pz = (e.clientY - rect.top) / rect.height;
        const gs = (window.CityEngine && window.CityEngine.GRID_SIZE) || 128;
        flyTo(px * gs, pz * gs);
      });
    }
  }

  function _onResize() {
    const w = window.innerWidth, h = window.innerHeight;
    _renderer.setSize(w, h);
    _camera.aspect = w / h;
    _camera.updateProjectionMatrix();
  }

  // ─── render frame ─────────────────────────────────────────────────
  function render(dt) {
    _elapsedTime += dt;

    // água
    if (_waterMat) _waterMat.uniforms.uTime.value = _elapsedTime;

    // fogo
    _updateFire(dt);

    // câmera fly
    if (_camFlyTarget) {
      _camFlyTime += dt;
      const alpha = Math.min(1, _camFlyTime / 0.8);
      _camTarget.lerp(_camFlyTarget, alpha * 0.1);
      _updateCamera();
      if (_camFlyTime >= 0.8) _camFlyTarget = null;
    }

    // sky
    if (window.CityEngine) {
      updateSky(window.CityEngine.getGameTime());
    }

    _renderer.render(_scene, _camera);
  }

  // ─── API pública ──────────────────────────────────────────────────
  return {
    init, buildTerrain, buildWater, updateSky,
    rebuildChunk, setFireParticles,
    addRoadSegment, removeRoadSegment,
    addTrafficLight, updateTrafficLight, addRoadSign,
    initVehicles, updateVehicle, removeVehicle,
    initPedestrians, updatePedestrian, removePedestrian,
    setTree, removeTree,
    renderMinimap,
    getGridCell, flyTo,
    updateTerrainVertex,
    render,
    get scene() { return _scene; },
    get camera() { return _camera; }
  };
})();

console.log('CityRender carregado ✓');
