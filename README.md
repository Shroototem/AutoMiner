# AutoMiner

Controls a swarm of CC:Tweaked mining turtles from a 3D map in your browser.

1. Copy `config.example.jsonc` to `config/global.jsonc` and set `modpack` and `chest`.
2. Run `npm start` (Node 18+) and open http://localhost:8765.
3. Run the install command shown there on each turtle.

If the Minecraft server is on another machine, forward port 8765 and put your address in `local.json`: `{ "public": "my.domain" }`.
