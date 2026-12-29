--[[
  AutoMiner agent - thin client for the AutoMiner server.

  The server makes every decision (mapping, planning, mining, swarm traffic).
  This program only connects over a websocket, runs the turtle commands it is
  sent, and keeps track of its own position (saved before every move so a
  crash or chunk unload never loses it).

  Install on a turtle:   wget run http://127.0.0.1:8765/install.lua
  Press Q on the turtle to send it home.
]]

local URL = "__URL__"
local VERSION = 5
local T = turtle
if not T then error("AutoMiner agent must run on a turtle", 0) end

local DIR = "/.agent"
local POSF = DIR .. "/pos"
local DX = { [0] = 0, 1, 0, -1, 0, 0 }
local DY = { [0] = 0, 0, 0, 0, 1, -1 }
local DZ = { [0] = -1, 0, 1, 0, 0, 0 }
local OPP = { [0] = 2, 3, 0, 1, 5, 4 }
local NAMES = { [0] = "N", "E", "S", "W" }
local MOVE = { [0] = T.forward, T.forward, T.forward, T.forward, T.up, T.down }
local DIG = { [0] = T.dig, T.dig, T.dig, T.dig, T.digUp, T.digDown }
local INS = { [0] = T.inspect, T.inspect, T.inspect, T.inspect, T.inspectUp, T.inspectDown }
local ATK = { [0] = T.attack, T.attack, T.attack, T.attack, T.attackUp, T.attackDown }
local PLACE = { [0] = T.place, T.place, T.place, T.place, T.placeUp, T.placeDown }
local DROP = { [0] = T.drop, T.drop, T.drop, T.drop, T.dropUp, T.dropDown }
local SUCK = { [0] = T.suck, T.suck, T.suck, T.suck, T.suckUp, T.suckDown }

local pos = nil -- { x, y, z, f }
local ws = nil
local online = false
local cut = 0 -- told to stop: drop what's left of the messages up to this number
local note = "starting"
local inbox = {}
local invDirty = true
local tagsSent = {}
local rebootAfter = false

---------------------------------------------------------------- position
local function fuelNum()
  local f = T.getFuelLevel()
  if f == "unlimited" then return -1 end
  return f
end

-- "x y z f fuel pending": pending = direction of a move in progress (-1 none).
-- On boot, a fuel level lower than saved means that move happened.
local function savePos(pending)
  if not pos then return end
  local h = fs.open(POSF, "w")
  h.write(pos.x .. " " .. pos.y .. " " .. pos.z .. " " .. pos.f .. " " .. fuelNum() .. " " .. (pending or -1))
  h.close()
end

local function readPos(file)
  if not fs.exists(file) then return nil end
  local h = fs.open(file, "r")
  local s = h.readAll()
  h.close()
  local t = {}
  for w in s:gmatch("%S+") do t[#t + 1] = tonumber(w) end
  if #t < 6 then return nil end
  local p = { x = t[1], y = t[2], z = t[3], f = t[4] }
  local d, fuel, now = t[6], t[5], fuelNum()
  if d >= 0 and d <= 5 and fuel >= 0 and now >= 0 and now < fuel then
    p.x, p.y, p.z = p.x + DX[d], p.y + DY[d], p.z + DZ[d]
  end
  return p
end

---------------------------------------------------------------- screen
local function draw()
  term.clear()
  term.setCursorPos(1, 1)
  print("AutoMiner agent #" .. os.getComputerID() .. (os.getComputerLabel() and (" " .. os.getComputerLabel()) or ""))
  print(online and "Server: connected" or "Server: offline (retrying)")
  print(pos and ("Pos %d %d %d %s"):format(pos.x, pos.y, pos.z, NAMES[pos.f]) or "Pos: unknown (set it in the web viewer)")
  print("Fuel " .. tostring(T.getFuelLevel()))
  print("")
  print(note)
  term.setCursorPos(1, 12)
  print("[Q] go home and stop")
end

---------------------------------------------------------------- turtle ops
local function face(d)
  if d >= 4 or not pos then return end
  local t = (d - pos.f) % 4
  if t == 1 then T.turnRight()
  elseif t == 3 then T.turnLeft()
  elseif t == 2 then T.turnRight() T.turnRight() end
  pos.f = d
  if t ~= 0 then savePos(-1) end
end

local function inventory()
  local t = {}
  for s = 1, 16 do
    local d = T.getItemDetail(s)
    t[s] = d and { d.name, d.count } or false
  end
  return t
end

local function tool(fn)
  if not fn then return false end
  local ok, it = pcall(fn)
  return ok and type(it) == "table" and it.name or false
end

local OPS = {}
OPS.m = function(d) -- move (faces first for horizontal moves)
  if not pos then return false, "position unknown" end
  face(d)
  savePos(d)
  local ok, err = MOVE[d]()
  if ok then
    pos.x, pos.y, pos.z = pos.x + DX[d], pos.y + DY[d], pos.z + DZ[d]
    savePos(-1)
    return true
  end
  return false, err
end
OPS.b = function() -- step backwards without turning
  if not pos then return false, "position unknown" end
  local d = OPP[pos.f]
  savePos(d)
  local ok, err = T.back()
  if ok then
    pos.x, pos.y, pos.z = pos.x + DX[d], pos.y + DY[d], pos.z + DZ[d]
    savePos(-1)
    return true
  end
  return false, err
end
OPS.f = function(d) face(d) return true end
OPS.i = function(d)
  face(d)
  local ok, data = INS[d]()
  if not ok then return false end
  local r = { n = data.name, s = data.state }
  if not tagsSent[data.name] then
    tagsSent[data.name] = true
    local tags = {}
    for k in pairs(data.tags or {}) do tags[#tags + 1] = k end
    r.t = tags
  end
  return true, r
end
-- Dig, but only if the block really there is `want`, the one the server decided may be broken.
-- Anything else is left alone and reported back, so an outdated map can't break the wrong block.
OPS.d = function(d, want)
  if type(want) ~= "string" then return false, "no block name given" end
  face(d)
  local ok, data = INS[d]()
  if not ok then return true, "air" end
  if data.name ~= want then
    local _, r = OPS.i(d)
    return false, r or nil
  end
  return DIG[d]()
end
OPS.a = function(d) face(d) return ATK[d]() end
OPS.p = function(d) face(d) return PLACE[d]() end
OPS.dr = function(d, n) face(d) return DROP[d](n) end
OPS.su = function(d, n) face(d) return SUCK[d](n) end
OPS.s = function(slot) return T.select(slot) end
OPS.r = function(n) return T.refuel(n) end
OPS.tr = function(slot, n) return T.transferTo(slot, n) end
OPS.eq = function(side) if side == "left" then return T.equipLeft() end return T.equipRight() end
OPS.gps = function()
  if not gps then return false end
  local x, y, z = gps.locate(2)
  if not x then return false end
  return true, { math.floor(x + 0.5), math.floor(y + 0.5), math.floor(z + 0.5) }
end
OPS.lua = function(code)
  local fn, err = load("return " .. code, "remote", "t", _ENV)
  if not fn then fn, err = load(code, "remote", "t", _ENV) end
  if not fn then return false, err end
  local res = table.pack(pcall(fn))
  if not res[1] then return false, tostring(res[2]) end
  local out = {}
  for i = 2, res.n do
    local v = res[i]
    out[#out + 1] = type(v) == "table" and textutils.serialize(v) or tostring(v)
  end
  return true, table.concat(out, "\n")
end
-- Download a new agent, check it compiles, install it, reboot once the reply is sent.
OPS.update = function(url)
  local r, err = http.get(url)
  if not r then return false, "download failed: " .. tostring(err) end
  local code = r.readAll()
  r.close()
  local ok, cerr = load(code, "agent.lua", "t", {})
  if not ok then return false, "new agent doesn't compile: " .. tostring(cerr) end
  local h = fs.open("/agent.lua.new", "w")
  h.write(code)
  h.close()
  if fs.exists("/agent.lua") then fs.delete("/agent.lua") end
  fs.move("/agent.lua.new", "/agent.lua")
  rebootAfter = true
  return true, "updated, rebooting"
end
local CHANGES_INV = { d = true, dr = true, su = true, r = true, p = true, tr = true, eq = true, a = true, m = true }

---------------------------------------------------------------- protocol
local function send(t)
  if ws then pcall(ws.send, textutils.serializeJSON(t)) end
end

local function status(extra)
  local t = extra or {}
  t.pos = pos and { pos.x, pos.y, pos.z, pos.f } or false
  t.fuel = T.getFuelLevel()
  t.sel = T.getSelectedSlot()
  if invDirty then
    t.inv = inventory()
    invDirty = false
  end
  return t
end

local function runBatch(msg)
  local res = {}
  for i, op in ipairs(msg.ops or {}) do
    local name = op[1]
    local stop = name:sub(-1) == "!"
    if stop then name = name:sub(1, -2) end
    local fn = OPS[name]
    local r
    if not fn then
      r = { false, "unknown op " .. tostring(name) }
    else
      local ok, a, b = pcall(fn, op[2], op[3])
      if not ok then r = { false, tostring(a) } else r = { a and true or false, a ~= nil and a ~= true and a or b } end
      if CHANGES_INV[name] then invDirty = true end
    end
    res[i] = r
    if stop and not r[1] then break end
    if not online or cut >= (tonumber(msg.n) or math.huge) then break end
  end
  return res
end

local function handle(msg)
  if msg.t == "do" then
    local res = runBatch(msg)
    send(status({ t = "res", n = msg.n, r = res }))
    if rebootAfter then
      note = "Updated - rebooting"
      draw()
      sleep(0.5)
      os.reboot()
    end
  elseif msg.t == "setpos" then
    pos = { x = msg.x, y = msg.y, z = msg.z, f = msg.f }
    savePos(-1)
    send(status({ t = "res", n = msg.n, r = { { true } } }))
    draw()
  elseif msg.t == "note" then
    note = tostring(msg.text or "")
    draw()
  elseif msg.t == "label" then
    os.setComputerLabel(msg.text)
  end
end

local function hello()
  local lim = T.getFuelLimit()
  send(status({
    t = "hello", id = os.getComputerID(), label = os.getComputerLabel() or false, ver = VERSION,
    fuelLimit = lim, tools = { left = tool(T.getEquippedLeft), right = tool(T.getEquippedRight) },
    inv = inventory(),
  }))
end

---------------------------------------------------------------- loops
local function receiver()
  while true do
    local ev, url, data = os.pullEvent()
    if ev == "websocket_message" and url == URL then
      local ok, msg = pcall(textutils.unserializeJSON, data)
      if ok and type(msg) == "table" and msg.t == "stop" then
        cut = tonumber(msg.n) or 0
      elseif ok and type(msg) == "table" then
        inbox[#inbox + 1] = msg
        os.queueEvent("agent_msg")
      end
    elseif ev == "websocket_closed" and url == URL then
      online = false
      os.queueEvent("agent_msg")
    elseif ev == "turtle_inventory" then
      invDirty = true
    elseif ev == "char" and (url == "q" or url == "Q") then
      send({ t = "key", k = "q" })
      note = "Recall sent to server"
      draw()
    end
  end
end

local function worker()
  while true do
    note = "connecting to " .. URL
    draw()
    local sock, err = http.websocket(URL)
    if sock then
      ws, online, tagsSent, invDirty = sock, true, {}, true
      note = "connected, waiting for orders"
      hello()
      draw()
      while online do
        if #inbox == 0 then
          os.pullEvent("agent_msg")
        else
          local msg = table.remove(inbox, 1)
          local ok, e = pcall(handle, msg)
          if not ok then send({ t = "err", e = tostring(e) }) end
        end
      end
      pcall(sock.close)
      ws, inbox = nil, {}
      note = "lost connection"
      draw()
    else
      note = "offline: " .. tostring(err)
      draw()
    end
    sleep(3)
  end
end

if not fs.exists(DIR) then fs.makeDir(DIR) end
pos = readPos(POSF) or readPos("/.miner/pos") -- (migrates the old standalone miner's position)
if pos then savePos(-1) end
parallel.waitForAny(receiver, worker)
