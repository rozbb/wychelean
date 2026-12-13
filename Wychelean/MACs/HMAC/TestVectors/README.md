# HMAC known-answer tests

The six JSON files are unmodified copies from Project Wycheproof's
[testvectors_v1 directory](https://github.com/C2SP/wycheproof/tree/c0cfeee0654850a5f407628a00381e6e685227cd/testvectors_v1)
at commit `c0cfeee0654850a5f407628a00381e6e685227cd` (see LICENSE.Wycheproof).
Each group specifies its tag length in bits. Invalid cases contain modified tags.

Tests.lean includes [RFC 4231 §4](https://www.rfc-editor.org/rfc/rfc4231#section-4)
for SHA-256 and SHA-512 and NIST worked examples (first sample for SHA-2, all four for SHA-3) for
[SHA-256](https://csrc.nist.gov/CSRC/media/Projects/Cryptographic-Standards-and-Guidelines/documents/examples/HMAC_SHA256.pdf),
[SHA-512](https://csrc.nist.gov/CSRC/media/Projects/Cryptographic-Standards-and-Guidelines/documents/examples/HMAC_SHA512.pdf),
[SHA3-224](https://csrc.nist.gov/csrc/media/projects/cryptographic-standards-and-guidelines/documents/examples/hmac_sha3-224.pdf),
[SHA3-256](https://csrc.nist.gov/csrc/media/projects/cryptographic-standards-and-guidelines/documents/examples/hmac_sha3-256.pdf),
[SHA3-384](https://csrc.nist.gov/csrc/media/projects/cryptographic-standards-and-guidelines/documents/examples/hmac_sha3-384.pdf)
and [SHA3-512](https://csrc.nist.gov/csrc/media/projects/cryptographic-standards-and-guidelines/documents/examples/hmac_sha3-512.pdf).
