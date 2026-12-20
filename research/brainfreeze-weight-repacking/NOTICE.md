# Storage experiment and attribution

Jaime Nistal directed this experiment with OpenAI Codex. The source and
analysis here extend Riley Leff’s
[Brainfreeze](https://github.com/RileyLeff/cmix-neif-brainfreeze/tree/d793f0b97684193c74e43c39b58636a5fb874191).
All credit for the compressor, its training and preprocessing, the release
checkpoint, the NP2 permutation machinery and the published compression
result remains with the upstream authors. See the [upstream notices](UPSTREAM-NOTICE.md)
for contributors and the licences on their work.

The experiment changes the storage and loading of the fixed weights. The
generator adapts the upstream descriptor reader and integer coder. The
reconstruction path also adapts the original repacker. The new code and
modifications were written in December 2026 with OpenAI Codex. The source
for these components is distributed under [GPL version 3](LICENSE).
Keep these notices and the upstream notices with any resulting distribution.

This package contains source code, two small data tables used for encoding,
and measurement records. It contains no pretrained checkpoint, Wikipedia
data, downloaded executable, submitted archive or rebuilt program. The
script checks out the required sources from a repository you provide.
The [earlier study](https://github.com/n1stal/brainfreeze-compression-study/tree/777d8d5181e3e06701e17c97fccd930e4a53c015)
is separate.
