import Mathlib

namespace OAI.Ostmann.CharacterInstances

noncomputable scoped instance finiteCharacters {p : ℕ} [Fact p.Prime] :
    Fintype (MulChar (ZMod p) ℂ) := Fintype.ofFinite _

noncomputable scoped instance decidableCharacterEquality {p : ℕ} :
    DecidableEq (MulChar (ZMod p) ℂ) := Classical.decEq _

end OAI.Ostmann.CharacterInstances
