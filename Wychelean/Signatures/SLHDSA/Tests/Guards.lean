module

public import Wychelean.Signatures.SLHDSA
meta import Wychelean.Signatures.SLHDSA

/-! SLH-DSA parameter, conversion and address checks. -/

namespace Wychelean.Signatures.SLHDSA.Tests

private abbrev boundary (valid : Nat → Prop) (limit : Nat) :=
  valid (limit - 1) ∧ ¬ valid limit

private abbrev bounds (p : ParameterSet) (limit block : Nat) :=
  boundary p.ValidPRFInput (limit - block - n p) ∧
  boundary p.ValidDigestInput (limit - 3 * n p)

example : bounds ⟨.sha2, .s128⟩ (2 ^ 61) 64 := by decide
example : bounds ⟨.sha2, .s192⟩ (2 ^ 125) 128 := by decide
example : bounds ⟨.sha2, .s256⟩ (2 ^ 125) 128 := by decide

#guard (base_2b #v[0xab, 0xcd] 5 3 (by decide)).map Fin.val = #v[21, 15, 6]
#guard (base_2b #v[] 4 0 (by decide)).size = 0

private def adrs : Address :=
  ⟨0x81, 0x0203040506070809, .wotsHash 0x10111213 0x14151617 0x18191a1b⟩

#guard adrs.toBytes = #v[0, 0, 0, 0x81, 0, 0, 0, 0, 2, 3, 4, 5, 6, 7, 8, 9,
  0, 0, 0, 0, 0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17, 0x18, 0x19, 0x1a, 0x1b]
#guard adrs.compress = #v[0x81, 2, 3, 4, 5, 6, 7, 8, 9, 0,
  0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17, 0x18, 0x19, 0x1a, 0x1b]

end Wychelean.Signatures.SLHDSA.Tests
