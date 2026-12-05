# Release archive integrity

- Main sealed archive SHA256: `a7b225e00831fd864422be0288fe9b82c242711d5dc8295195ed6bf0119112fc`.
- Exact archived manifest: 43 members (42 hashed), 32 successful module receipts, 4 terminal standard-three axiom lists.
- Main archived PDF SHA256: `2c610cf76b81567a72522230316543cdf680d2746287468be0e03418f1c5180f`; TeX SHA256: `3d8effd8f6f1b2ccb5a0b382f39bd6e936707989b419f62d597bd5dbb767cfee`.

The source, build ledger, standard-axiom summaries, paired PDF/TeX and pinned replay instructions are copied exactly from the durable previously checked release archives. A read-only release-time integrity check verified every archived manifest member and project source hash against the original fresh build ledger; no new Lean run was performed for this packaging step. The old raw per-module log streams and independent audit notes were not included in these portable archives and are not reconstructed or claimed here. The recorded terminal checks and exact sources permit a new independent strict replay. Historical literature is cited, not redistributed. This is not human peer review or a priority certificate.
