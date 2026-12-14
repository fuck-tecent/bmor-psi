import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxStarFiveLinear

/- BrickAuxStarFiveCheck -/
section

/-! Endpoint tests for five terms. Adapted from logtrusoul's
Goldbach-Proofs WeakChenLi2026S2SieveLower.QuadSafe (Apache-2.0). -/
namespace EXBrick.Star.Five

theorem safe_sound {lo : ℕ → ℕ} {i j k l y e f g h z : ℕ} {a b c d t : ℝ}
    (ha : mem lo i a) (hb : mem lo j b) (hc : mem lo k c) (hd : mem lo l d)
    (htd : t ≤ d) (ht : (y:ℝ)/800*t ≤ 0.5949-a-b-c-d-3*t)
    (he : e ≤ 1) (hf : f ≤ 1) (hg : g ≤ 1) (hh : h ≤ 1)
    (hs : safe lo i j k l y e f g h z = true) :
    z ≤ 2 ∧ Room a b c d t e f g h z := by
  simp only [safe, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, and_assoc] at hs
  obtain ⟨hz, hbase, hea, hfb, hgc, hhd, hzt⟩ := hs
  have hz' : z ≤ 3 := by omega
  have test {r s u v p B : ℕ} (hp : p ≤ 3) (hlin : lin lo i j k l y r s u v p B = true) :=
    lin_sound ha hb hc hd htd ht hp hlin
  refine ⟨hz, test hz' hbase |>.trans_eq (by norm_num), ?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    obtain ⟨h₁,h₂⟩ := hea.resolve_left (not_not.mpr h0)
    constructor
    · convert test (by decide) h₁ using 1 <;> norm_num
    · convert test hz' h₂ using 1; norm_num
  · intro h0
    obtain ⟨h₁,h₂⟩ := hfb.resolve_left (not_not.mpr h0)
    constructor
    · convert test (by decide) h₁ using 1 <;> norm_num [Nat.cast_sub he]
    · convert test hz' h₂ using 1 <;> norm_num
  · intro h0
    obtain ⟨h₁,h₂⟩ := hgc.resolve_left (not_not.mpr h0)
    constructor
    · convert test (by decide) h₁ using 1 <;> norm_num [Nat.cast_sub he, Nat.cast_sub hf]
    · convert test hz' h₂ using 1 <;> norm_num
  · intro h0
    obtain ⟨h₁,h₂⟩ := hhd.resolve_left (not_not.mpr h0)
    constructor
    · convert test (by decide) h₁ using 1 <;>
        norm_num [Nat.cast_sub he, Nat.cast_sub hf, Nat.cast_sub hg]
    · convert test hz' h₂ using 1 <;> norm_num
  · intro hz2
    have h₁ := hzt.resolve_left (not_le.mpr hz2)
    convert test (Nat.sub_le 3 z) h₁ using 1 <;>
      norm_num [Nat.cast_sub he, Nat.cast_sub hf, Nat.cast_sub hg, Nat.cast_sub hh, Nat.cast_sub hz']

end EXBrick.Star.Five

end
