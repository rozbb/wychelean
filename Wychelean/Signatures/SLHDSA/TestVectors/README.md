# SLH-DSA Test Vectors

Unmodified [NIST ACVP SLH-DSA-sigGen-FIPS205](https://github.com/usnistgov/ACVP-Server/tree/c719d09ba78c58c8a2083f0967c23fafb2e088bc/gen-val/json-files/SLH-DSA-sigGen-FIPS205)
sample files (vsId 53), with SHA-256 checksums.

* [`prompt.json`](https://github.com/usnistgov/ACVP-Server/blob/c719d09ba78c58c8a2083f0967c23fafb2e088bc/gen-val/json-files/SLH-DSA-sigGen-FIPS205/prompt.json "sha256sum: b261941fdb250fa3f8613a1109b344d40fc96907afc327b0517780b387d4ed8a")
* [`expectedResults.json`](https://github.com/usnistgov/ACVP-Server/blob/c719d09ba78c58c8a2083f0967c23fafb2e088bc/gen-val/json-files/SLH-DSA-sigGen-FIPS205/expectedResults.json "sha256sum: 4e0954ddcb751fd081ac46dcf96333cffb628ac6d1fcf1302804cd685b5cdeaf")

The 72 groups cover all 12 parameter sets and both signing modes.
There are 168 internal, 168 pure and 288 pre-hash cases.

* `lake test -- --only SLH-DSA` checks the randomizer, all FORS secrets and the first
  two authentication nodes in the first FORS tree for each signature. For case 4 it also
  verifies the signature and checks that changing R causes rejection.
* `lake test -- --full --only SLH-DSA` also verifies all 624 signatures and regenerates
  the public root and complete signature for case 4 (SLH-DSA-SHA2-128f).

## Regression values

`regression.json` contains separate FIPS 205 §11 calculations for 27 internal cases keyed by `tcId`.
`digest` is `H_msg(R, PK.seed, PK.root, message)` and `emptyR` is `PRF_msg(SK.prf, opt_rand, ε)`.
The address tests use `PK.seed`, layer 1 and tree `0x8102030405060708`.
In each multi-block input to T, block i consists of n copies of byte i, starting at zero.

| Field | Type | Last three words | Input |
| --- | --- | --- | --- |
| `prf` | WOTS_PRF | 2, 3, 0 | `SK.prf` |
| `f` | WOTS_HASH | 2, 3, 4 | `R` |
| `h` | TREE | 0, 1, 2 | `R ‖ PK.root` |
| `t` | WOTS_PK | 2, 0, 0 | `len` blocks |
| `roots` | FORS_ROOTS | 2, 0, 0 | `k` blocks |
