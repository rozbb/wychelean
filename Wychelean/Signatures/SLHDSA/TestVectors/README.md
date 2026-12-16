# SLH-DSA Test Vectors

The NIST ACVP [SLH-DSA-sigGen-FIPS205 samples](https://github.com/usnistgov/ACVP-Server/tree/c719d09ba78c58c8a2083f0967c23fafb2e088bc/gen-val/json-files/SLH-DSA-sigGen-FIPS205)
(vsId 53) supply the shortest message in each internal signing group, taking the first on ties.
This covers deterministic and randomized signing for all 12 parameter sets.
Cases 143, 429 and 435 add multi-block messages for SHAKE256, SHA-256 and SHA-512.

## ACVP fields in `messages.json`

Match each prompt to its signature by `tcId`. Split the secret key into `skSeed`, `skPrf`,
`pkSeed` and `pkRoot`. For deterministic signing `optRand` is `pkSeed`, otherwise it is
`additionalRandomness`.

`sigBytes` is the signature length. Number the signature's n-byte blocks from zero
(FIPS 205, Algorithms 16 and 19).

* `R` is block 0.
* `secrets` concatenates blocks `1 + i(a + 1)` for `0 ≤ i < k`.
* `auth0` and `auth1` are blocks 2 and 3 of the signature.

## Regression values

The remaining fields were computed separately using FIPS 205 §11.
`digest` is `H_msg(R, pkSeed, pkRoot, message)` and `emptyR` is `PRF_msg(skPrf, optRand, ε)`.
The address tests use `pkSeed`, layer 1 and tree `0x8102030405060708`.
In each multi-block input to T, block i consists of n copies of byte i, starting at zero.

| Field | Type | Last three words | Input |
| --- | --- | --- | --- |
| `prf` | WOTS_PRF | 2, 3, 0 | `skPrf` |
| `f` | WOTS_HASH | 2, 3, 4 | `R` |
| `h` | TREE | 0, 1, 2 | `R ‖ pkRoot` |
| `t` | WOTS_PK | 2, 0, 0 | `len` blocks |
| `roots` | FORS_ROOTS | 2, 0, 0 | `k` blocks |

## SHA-256 checksums of the ACVP files

```
b261941fdb250fa3f8613a1109b344d40fc96907afc327b0517780b387d4ed8a  prompt.json
4e0954ddcb751fd081ac46dcf96333cffb628ac6d1fcf1302804cd685b5cdeaf  expectedResults.json
```
