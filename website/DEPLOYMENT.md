# Publishing Conjecture Lab

[conjectures.nist.al](https://conjectures.nist.al/) serves the contents of
`website/dist/`. To reproduce the release checks, use Node.js 22.19 or newer
and run these commands from the repository root.

```sh
python3 scripts/build_citable_catalogue.py --check
cd website
npm ci
npm run build
npm test
```

[Conjecture Lab website](../.github/workflows/site.yml) builds and tests
changes to the site and its source material. Pull requests run the checks.
Only `main` in `n1stal/conjecture-lab` can publish to the `github-pages`
environment. To redeploy, run the workflow manually on `main`.

The [index refresh](../.github/workflows/refresh-index.yml) calls the same
workflow with the exact commit it pushed when the published catalogue changes.
An unchanged refresh skips deployment. Keep generated files in sync with
`scripts/build_citable_catalogue.py` and follow the
[research release standard](../docs/research-release-standard.md) for new work.

## Serving the site

GitHub Pages serves the normal release. In the repository’s
[Pages settings](https://github.com/n1stal/conjecture-lab/settings/pages),
the source is **GitHub Actions** and the domain is `conjectures.nist.al`.
The proxied Cloudflare CNAME points to `n1stal.github.io`. Cloudflare
terminates HTTPS for visitors. The `conjectures-preview` Worker has a
single route, `conjectures.nist.al/*`. It upgrades HTTP, fetches the Pages
response first and passes through range requests for papers and the film.

[The Worker](edge/worker.mjs) also serves a static fallback. Only a
network failure, an upstream 5xx, or a missing file under `/assets/`
uses that fallback on the main hostname. The Worker’s preview hostname
always uses it and asks crawlers to skip indexing. A successful Pages
deployment therefore takes effect on the main hostname even if the
preview has not been refreshed yet.

To refresh the fallback after a release, build and test at the exact
source commit. Publish the contents of `website/dist/` as the root of
a new commit on `site-build`, retaining the previous build as its parent.
Replace `BUILD_REV` in the Worker template with the full **build**
commit ID and deploy that module to the existing Worker. Keep the route
and preview hostname unchanged. Check the revision printed in the
footer against the **source** commit. Check a result, its PDF, an unknown
path and the search index on both origins. To roll back the fallback,
redeploy the template with the previous build ID.

A redirect at `nist.al` handles the old project page, its slashless
variant and its `index.html` form, including the `www` hostname. It
preserves the query string. Browsers carry over fragments such as
`#frankl-bound-385` and the migration code opens the appropriate result
on the new site.
Leave project media and other personal-site paths untouched.
