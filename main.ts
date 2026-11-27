// twin-scan's driver: the harness runs `node /bot/main.ts`. It reads every case from /input/cases.json, answers each
// with run() from solve.js, and writes /output/answers.json (one answer per case, in order). Outside a container
// MAKEFUN_INPUT_DIR and MAKEFUN_OUTPUT_DIR stand in for /input and /output.

import { readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { setFlagsFromString } from 'node:v8';

// Incremental marking off (as the house baseline), and the collector and the optimizing compiler kept on this thread:
// every thread's CPU counts, and on a one-CPU run the helper threads only add their own overhead.
setFlagsFromString('--no-incremental-marking');
setFlagsFromString('--single-threaded-gc');
setFlagsFromString('--no-concurrent-recompilation');

const { run } = (await import(new URL('./solve.js', import.meta.url).href)) as { run: (input: unknown) => string };

const INPUT_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

const cases = JSON.parse(readFileSync(join(INPUT_DIR, 'cases.json'), 'utf8')) as { id: string; input: unknown }[];
const answers: string[] = [];
for (const c of cases) answers.push(run(c.input));
writeFileSync(join(OUTPUT_DIR, 'answers.json'), JSON.stringify(answers));
