# SLH-DSA Test Vectors

The inputs come from the NIST ACVP [SLH-DSA-sigGen-FIPS205 sample set](https://github.com/usnistgov/ACVP-Server/tree/master/gen-val/json-files/SLH-DSA-sigGen-FIPS205)
(vsId 53). `messages.json` uses the shortest message in each internal signing group (first in file order on ties).
This gives one deterministic and one randomized case for each of the 12 parameter sets.

* `skSeed`, `skPrf`, `pkSeed` and `pkRoot` are the four successive parts of the sample secret key.
  `optRand` is the public seed for deterministic signing or the supplied additional randomness.
* `sigBytes`, `R` and `firstSecret` come directly from the expected signature length and its first
  two n-byte strings (FIPS 205, Algorithms 16 and 19).
* The remaining fields are regression values computed separately from the ACVP signatures.
  `digest` is `H_msg(R, pkSeed, pkRoot, message)`. The address-based hashes use
  FIPS 205 §11 with `pkSeed`, layer 1 and tree 0x01020304050607.
  The table gives the address type, its last three words and the input to each function.

  | Field | Type | Words | Input |
  | --- | --- | --- | --- |
  | `prf` | WOTS_PRF | 2, 3, 0 | `skPrf` |
  | `f` | WOTS_HASH | 2, 3, 4 | `R` |
  | `h` | TREE | 0, 1, 2 | `R ‖ pkRoot` |
  | `t` | WOTS_PK | 2, 0, 0 | `R` repeated `2n + 3` times |

## SHA-256 checksums of the ACVP files

```
b261941fdb250fa3f8613a1109b344d40fc96907afc327b0517780b387d4ed8a  prompt.json
4e0954ddcb751fd081ac46dcf96333cffb628ac6d1fcf1302804cd685b5cdeaf  expectedResults.json
```
