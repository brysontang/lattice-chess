// Checks too slow for `npm test` (the game's own suite): run them with `npm run test:slow`, or
// everything with `npm run test:all`. They check hardness gadgets on large composed boards
// (docs/PSPACE-PLAN.md, "A tiny instance").
import test from 'node:test';
import assert from 'node:assert/strict';

import { check as checkRegion } from '../scripts/gadgets/region.mjs';

test('PSPACE plan: a crossing region for two clauses, their altars and one coup-de-grace channel: three queens on a clause\'s islands mate in 6 moves', () => {
  // the crossings on the other files are buildGrid's through-crossings (the grid test in engine.test.mjs);
  // `node scripts/gadgets/region.mjs` checks them all
  assert.ok(checkRegion({ quiet: true, all: false }));
});
