import Mathlib
import Conjectures.Goldbach.GaussianChenRepresentation.GaussianCharacters
import Conjectures.Goldbach.Ogp05DiskAll.Factors
import Conjectures.Goldbach.Ogp00ElliottAll.Trace11

namespace GaussTrace
open GaussianChen Finset DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations
open scoped Classical
noncomputable section

theorem exists_common_integer_residue {ι : Type*} [Finite ι] (p : ι → G)
    (hcop : Pairwise (fun i j => IsCoprime (p i) (p j))) (r : ∀ i, GMod (p i)) :
    ∃ z : G, ∀ i, gModMk (p i) z = r i := by
  exact Ideal.pi_quotient_surjective (I := fun i => Ideal.span ({p i} : Set G))
    (fun i j hij => (Ideal.isCoprime_span_singleton_iff _ _).mpr (hcop hij)) r

theorem residue_offset_divisibility {p : G} (r : GMod p) (n a : G)
    (hn : gModMk p n = r) : p ∣ n+a ↔ r = -gModMk p a := by
  rw [← gModMk_eq_zero_iff, map_add, hn, eq_neg_iff_add_eq_zero]

def enumRes {p : G} (hp : p ≠ 0) : GMod p ≃ Fin (gnorm p) :=
  letI := fintypeGMod hp
  Fintype.equivFinOfCardEq (card_gMod hp)

def resDigit (p : G) (x : ℕ) : GMod p :=
  if hp : p ≠ 0 then
    (enumRes hp).symm ⟨Nat.mod x (gnorm p), Nat.mod_lt _ ((gnorm_pos_iff _).mpr hp)⟩
  else 0

def resIndex {p : G} (r : GMod p) : ℕ :=
  if hp : p ≠ 0 then (enumRes hp r).val else 0

theorem resIndex_lt {p : G} (hp : p ≠ 0) (r : GMod p) : resIndex r < gnorm p := by
  rw [resIndex, dif_pos hp]
  exact Fin.isLt _

theorem digit_index {p : G} (hp : p ≠ 0) (r : GMod p) :
    resDigit p (resIndex r) = r := by
  rw [resDigit, dif_pos hp, resIndex, dif_pos hp, Equiv.symm_apply_eq]
  exact Fin.ext (Nat.mod_eq_of_lt (Fin.isLt _))

theorem index_digit {p : G} {x : ℕ} (hx : x < gnorm p) :
    resIndex (resDigit p x) = x := by
  have hp := (gnorm_pos_iff p).mp (Nat.zero_le x |>.trans_lt hx)
  rw [resDigit, dif_pos hp, resIndex, dif_pos hp, Equiv.apply_symm_apply]
  exact Nat.mod_eq_of_lt hx

theorem uniformResidueLaw_mod_eq (B : ℕ) (p : G) (hp : 0 < gnorm p)
    (hpB : gnorm p ≤ B) (r : GMod p) :
    (uniformResidueLaw B (gnorm p) hp hpB).probability
      (fun x => resDigit p x.val = r) = (gnorm p : ℝ)⁻¹ := by
  have hn := (gnorm_pos_iff p).mp hp
  let a : Fin B := ⟨resIndex r, (resIndex_lt hn r).trans_le hpB⟩
  have ha : a.val < gnorm p := resIndex_lt hn r
  have har : resDigit p a.val = r := digit_index hn r
  have hterm (x : Fin B) :
      (uniformResidueLaw B (gnorm p) hp hpB).weight x *
        (if resDigit p x.val = r then (1 : ℝ) else 0) =
      if x = a then (gnorm p : ℝ)⁻¹ else 0 := by
    by_cases hx : x = a
    · subst x
      simp only [uniformResidueLaw_weight B (gnorm p) hp hpB a ha, har, ite_true, mul_one]
    · by_cases hxp : x.val < gnorm p
      · have hxr : resDigit p x.val ≠ r := by
          intro he
          have hv := congrArg resIndex he
          rw [index_digit hxp] at hv
          exact hx (Fin.ext hv)
        simp only [ite_eq_right hxr, mul_zero, ite_eq_right hx]
      · simp only [uniformResidueLaw, ite_eq_right hxp, zero_mul, ite_eq_right hx]
  unfold FiniteLaw.probability FiniteLaw.average
  dsimp only
  calc
    _ = ∑ x : Fin B, if x = a then (gnorm p : ℝ)⁻¹ else 0 :=
      Finset.sum_congr rfl (fun x _ => hterm x)
    _ = _ := by simp
