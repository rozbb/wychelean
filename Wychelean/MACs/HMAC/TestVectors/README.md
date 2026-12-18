# HMAC known-answer tests

The JSON files come unchanged from [Project Wycheproof](https://github.com/C2SP/wycheproof)
at commit `c0cfeee0654850a5f407628a00381e6e685227cd` (Apache 2.0, see [LICENSE.Wycheproof](LICENSE.Wycheproof)).

- [`hmac_sha256_test.json`](https://github.com/C2SP/wycheproof/blob/c0cfeee0654850a5f407628a00381e6e685227cd/testvectors_v1/hmac_sha256_test.json "sha256sum: 2d201cfa61d1bf95e6f5d07d96634b4a348b31e8eaa277ad7c8d09677b7a743f")
- [`hmac_sha3_224_test.json`](https://github.com/C2SP/wycheproof/blob/c0cfeee0654850a5f407628a00381e6e685227cd/testvectors_v1/hmac_sha3_224_test.json "sha256sum: b795ca6ed71afb662b3b2f8258aa6bbab6056103235301391bba8c25bf4b64ca")
- [`hmac_sha3_256_test.json`](https://github.com/C2SP/wycheproof/blob/c0cfeee0654850a5f407628a00381e6e685227cd/testvectors_v1/hmac_sha3_256_test.json "sha256sum: 8f1bad7c725c0f6325ea975ddd661f51663862823cd07084b230efe0f6a0ed6b")
- [`hmac_sha3_384_test.json`](https://github.com/C2SP/wycheproof/blob/c0cfeee0654850a5f407628a00381e6e685227cd/testvectors_v1/hmac_sha3_384_test.json "sha256sum: 66423781ae4aa991b8b457b7736659604fffd46688001ca749f444da18f06728")
- [`hmac_sha3_512_test.json`](https://github.com/C2SP/wycheproof/blob/c0cfeee0654850a5f407628a00381e6e685227cd/testvectors_v1/hmac_sha3_512_test.json "sha256sum: 60cd4c3be286a9c6ce49d93ce6901762e3cd0ebbfc4f08ccfd5f2b595c641860")
- [`hmac_sha512_test.json`](https://github.com/C2SP/wycheproof/blob/c0cfeee0654850a5f407628a00381e6e685227cd/testvectors_v1/hmac_sha512_test.json "sha256sum: b6c90477bdb4a6fc8ee3d1f7b2c0b69a8dfffab34718abaa6cabd71cc2ba1207")

Tests.lean includes [RFC 4231 §4](https://www.rfc-editor.org/rfc/rfc4231#section-4)
for SHA-256 and SHA-512 and NIST worked examples (first sample for SHA-2, all four for SHA-3) for
[SHA-256](https://csrc.nist.gov/CSRC/media/Projects/Cryptographic-Standards-and-Guidelines/documents/examples/HMAC_SHA256.pdf),
[SHA-512](https://csrc.nist.gov/CSRC/media/Projects/Cryptographic-Standards-and-Guidelines/documents/examples/HMAC_SHA512.pdf),
[SHA3-224](https://csrc.nist.gov/csrc/media/projects/cryptographic-standards-and-guidelines/documents/examples/hmac_sha3-224.pdf),
[SHA3-256](https://csrc.nist.gov/csrc/media/projects/cryptographic-standards-and-guidelines/documents/examples/hmac_sha3-256.pdf),
[SHA3-384](https://csrc.nist.gov/csrc/media/projects/cryptographic-standards-and-guidelines/documents/examples/hmac_sha3-384.pdf)
and [SHA3-512](https://csrc.nist.gov/csrc/media/projects/cryptographic-standards-and-guidelines/documents/examples/hmac_sha3-512.pdf).
