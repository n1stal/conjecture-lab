# Reproduction
Pinned lean-toolchain and lake-manifest.json identify all dependency versions.
Run ./verify.sh to build Solution and strictly replay each of six mathematical
modules. Challenge is standalone, compiled separately with the expected sorry
declaration warning, and the reference-to-target comparator checks the selected
theorem. REPLAY.log records fresh strict replay; REPLAY-CHALLENGE.log records
standalone reference compilation. RawChallengeAudit and RawSolutionAudit
output identical raw expression dumps (SHA256
2ed35a8958a61e8fe3ca4290a06fc919d3325f07038ad66effa6b756207aa5ae),
including QRank's constructor and fields. This is a local exact-source replay,
not a hosted registry acceptance or editorial judgement.
