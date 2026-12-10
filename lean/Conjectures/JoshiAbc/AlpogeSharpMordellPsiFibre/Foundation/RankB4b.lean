import Mathlib
import Conjectures.JoshiAbc.AlpogeSharpMordellPsiFibre.Foundation.RankDefs
import Conjectures.JoshiAbc.AlpogeSharpMordellPsiFibre.Foundation.RankFFDefs
import Conjectures.JoshiAbc.AlpogeSharpMordellPsiFibre.Foundation.RankFFc
import Conjectures.JoshiAbc.AlpogeSharpMordellPsiFibre.Foundation.RankFFa
import Conjectures.JoshiAbc.AlpogeSharpMordellPsiFibre.Foundation.RankFFconst
import Conjectures.JoshiAbc.AlpogeSharpMordellPsiFibre.Foundation.RankFF0
import Conjectures.JoshiAbc.AlpogeSharpMordellPsiFibre.Foundation.RankFFb
import Conjectures.JoshiAbc.AlpogeSharpMordellPsiFibre.Foundation.RankFFd

/- Adapted from Conjectures.JoshiAbc.AlpogeParshinPluriformRank.B4b at 47fa4090b. -/

open Polynomial

namespace PsiFibrePluriRank

noncomputable section


section FFMain

variable {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra (RatFunc k) K]
  [IsScalarTower k (RatFunc k) K]

/-! FF-e : assembly in the setting -/
theorem FFe (hS : FFSetting k K) (hg : 2 ≤ Module.finrank k (ffPluri k K 1)) (m : ℕ) (hm : 2 ≤ m) :
    Module.finrank k (ffPluri k K m) = (2 * m - 1) * (Module.finrank k (ffPluri k K 1) - 1) := by
  have := hS.charZero
  have := hS.fin
  have : CharZero (RatFunc k) := RatFunc.instCharZero
  have hsep : Algebra.IsSeparable (RatFunc k) K := Algebra.IsSeparable.of_integral _ _
  have hB : (Algebra.traceForm (RatFunc k) K).Nondegenerate := traceForm_nondegenerate _ _
  -- h0 and h1 as functions of the index
  set h0 : ℤ → ℕ := fun j => Module.finrank k ↥(Mm k K j ⊓ Nm k K j) with h0_def
  set h1 : ℤ → ℕ := fun j => Module.finrank k (K ⧸ (Mm k K j ⊔ Nm k K j)) with h1_def
  have hchi : ∀ j, chi k K (Mm k K j) (Nm k K j) = (h0 j : ℤ) - h1 j := fun j => rfl
  have hdual : ∀ j, h1 j = h0 (1 - j) := by
    intro j
    obtain ⟨hM, hN, _⟩ := FFlat hS j
    obtain ⟨_, h⟩ := FFc_duality (Algebra.traceForm (RatFunc k) K) hB _ _ hM hN
    obtain ⟨d1, d2⟩ := FFd hS j
    simp only [h1_def, h0_def]
    rw [h, d1, d2]
  have hg1 : Module.finrank k (ffPluri k K 1) = h0 1 := FFa hS 1 one_pos
  have hgm : Module.finrank k (ffPluri k K m) = h0 m := by
    have := FFa hS m (by omega)
    simpa using this
  have hc0 : h0 0 = 1 := FFconst hS
  set g : ℕ := h0 1
  have chi0 : chi k K (Mm k K 0) (Nm k K 0) = 1 - g := by
    rw [hchi, hdual, hc0]; norm_num; rfl
  have chi1 : chi k K (Mm k K 1) (Nm k K 1) = g - 1 := by
    rw [hchi, hdual]; norm_num [hc0]; rfl
  have haff : ∀ j : ℤ, chi k K (Mm k K j) (Nm k K j) = (1 - g) + j * (2 * g - 2) := by
    intro j
    induction j using Int.induction_on with
    | zero => simpa using chi0
    | succ i ih =>
      have := FFb_affine hS (i : ℤ)
      rw [chi1, chi0, ih] at this
      linarith
    | pred i ih =>
      have := FFb_affine hS (-(i : ℤ) - 1)
      rw [chi1, chi0, show -(i : ℤ) - 1 + 1 = -i by ring, ih] at this
      linarith
  rw [hg1] at hg ⊢
  rw [hgm]
  -- vanishing of h1(m)
  have hvan : h1 m = 0 := by
    rw [hdual]
    by_contra hne
    have hpos : 0 < Module.finrank k ↥(Mm k K (1 - m) ⊓ Nm k K (1 - m)) := Nat.pos_of_ne_zero hne
    have hne' : (Mm k K (1 - m) ⊓ Nm k K (1 - m)) ≠ ⊥ := by
      intro h
      rw [h, finrank_bot] at hpos
      omega
    obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne'
    have hle := FFmul hS (1 - m) f hf hf0
    rw [haff 0, haff (1 - m)] at hle
    have hgz : (2 : ℤ) ≤ g := by exact_mod_cast hg
    have hmz : (2 : ℤ) ≤ m := by exact_mod_cast hm
    nlinarith
  have := haff m
  rw [hchi, hvan] at this
  have hgz : (2 : ℤ) ≤ g := by exact_mod_cast hg
  zify [show 1 ≤ 2 * m by omega, show 1 ≤ g by omega]
  push_cast at this
  linarith

end FFMain

section Top

variable {k K : Type} [Field k] [Field K] [Algebra k K]

/-! B4b from FF0 and FFe -/
theorem B4b_RR (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (hK : FFHyp k K)
    (hg : 2 ≤ Module.finrank k (ffPluri k K 1)) (m : ℕ) (hm : 2 ≤ m) :
    Module.finrank k (ffPluri k K m) = (2 * m - 1) * (Module.finrank k (ffPluri k K 1) - 1) := by
  obtain ⟨_, _, hS⟩ := FF0 (k := k) (K := K) hK
  exact FFe hS hg m hm

end Top

end

end PsiFibrePluriRank
