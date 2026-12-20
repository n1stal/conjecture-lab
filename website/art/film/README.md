# Where does a proof begin?

The opening film is an original 36-second composition. Its 1,080 frames are rendered at 1920 × 1080 and 30 frames per second. The score is [First Light](../audio/README.md). The [photographic plates](../imagery.md) are original generated illustrations. The film contains no footage, music or artwork from the reference films.

## Rebuilding the film

The web build copies the finished film as a static file. It does not need a video encoder, Python or a GPU. To regenerate the film, start in `website/` with the tools listed in the [score notes](../audio/README.md) and FFmpeg with x264, VP9, Opus and AAC support.

```sh
npm ci
npm run build
npx playwright install chromium
./art/audio/render.sh
node art/film/plates.mjs
node art/film/render.mjs
./art/film/webm.sh
npm run build
npm test
npm run test:e2e -- e2e/media.spec.mjs
```

`plates.mjs` renders 80 transparent frames of the research models with the same WebGL code as the live site. By default they are stored under `art/film/.cache/`. Choose a fresh `FILM_CACHE` directory when changing the models or their camera paths. Use the same variable when running `render.mjs`. On Linux the reference build used Playwright Chromium with software WebGL. The render works offline once its dependencies are installed.

For sample frames run `node art/film/render.mjs --frames 263,473,562,650,1020`. The image sequence stays local. Only the finished MP4, alternate WebM and English WebVTT track are published as media. Both video formats and the captions load on demand when a reader opens the film. Update [the transcript](../../lib/film.mjs) and [the captions](../../public/film.vtt) together when changing the edit.

## Scientific checks

The [diagrams](studies.mjs) reuse the [figure models](../../figures/models.mjs). The graph uses exactly four sources, 24 vertices and 31 edges. The three nonempty rounds have 12, 24 and 26 directed messages. The next round is empty. The displayed inequality compares 4 × 3 with radius 10 plus 4 minus 1.

The Bell board occupies the same 42 cells as the manuscript. The classical witness fails on the first row and second column. The quantum witness wins that test, giving 42 in total. The petals in the analysis sequence are traced with `petalPoint` for increasing integer degrees and a sequence of positive levels below one. This is a geometric illustration. The asymptotic area theorem is stated in the paper.

The graph and Bell game are drawn over solid backgrounds so a reader can pause on the diagrams. The camera inserts, light paths and typography are animated separately from the photographs. The cinema edit and the optional ambient score are independent. The page suspends its score while the film is open.
