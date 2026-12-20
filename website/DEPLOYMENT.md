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

## Domain setup

1. Select **GitHub Actions** in the repository’s [Pages settings](https://github.com/n1stal/conjecture-lab/settings/pages)
   and set the custom domain to `conjectures.nist.al`. GitHub manages the
   [custom domain](https://docs.github.com/en/pages/configuring-a-custom-domain-for-your-github-pages-site/managing-a-custom-domain-for-your-github-pages-site)
   in settings even when the artifact includes a `CNAME` file.
2. In Cloudflare, point the DNS-only `conjectures` CNAME at `n1stal.github.io`.
   Enable **Enforce HTTPS** in Pages after certificate provisioning.
3. Check the home page and a [result permalink](https://conjectures.nist.al/results/frankl-bound-385/)
   over HTTPS. Redirect the old `nist.al/projects/conjecture-lab/` page and
   its slashless variant to the new root, preserving queries and allowing
   browsers to carry over fragments such as `#frankl-bound-385`.
   Leave project media and other personal-site paths untouched.
