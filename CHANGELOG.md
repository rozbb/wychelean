# Changelog

All notable changes to this project are documented in this file. The format is based on
[Keep a Changelog](https://keepachangelog.com/en/1.1.0/).

## 2026-12-24

### Fixed

* **Breaking:** Negated `X25519.BasePointV`, and therefore `X25519.BasePoint`, to match
  [erratum 4730](https://www.rfc-editor.org/errata/eid4730) of RFC 7748. The basepoint now corresponds
  to the edwards25519 base point rather than its negative. `x25519` and `basepointMul` are unaffected,
  since they only depend on the u-coordinate.
