import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

theorem Conjectures.Goldbach.PortNonprincipalWeightedApDiscrepancy : (by
  classical
  exact
    ∀ (s : Finset ℕ) (α : ℕ → ℝ) (j h : ℕ) [NeZero j],
      h.Coprime j → ∀ (k : ℕ) (M : ℝ), 0 ≤ M →
      (∀ χ : DirichletCharacter ℂ j, χ ≠ 1 →
        ‖∑ n ∈ s, ((if n.Coprime k then α n else 0 : ℝ) : ℂ) * χ (n : ZMod j)‖ ≤ M) →
        |(∑ n ∈ s.filter (fun n => n ≡ h [MOD j] ∧ n.Coprime k), α n) -
          (∑ n ∈ s.filter (fun n => n.Coprime (k*j)), α n) / (Nat.totient j : ℝ)| ≤ M) := by
  classical
  intro s α j h hj hcop k M hM hb
  have hroot : HasEnoughRootsOfUnity ℂ (Monoid.exponent (ZMod j)ˣ) :=
    ⟨⟨_, Complex.isPrimitiveRoot_exp _ Monoid.exponent_ne_zero_of_finite⟩, inferInstance⟩
  have hu : IsUnit (h : ZMod j) := (ZMod.isUnit_iff_coprime h j).mpr hcop
  have hi : IsUnit ((h : ZMod j)⁻¹) := by
    rw [← hu.unit_spec, ZMod.inv_coe_unit]
    exact Units.isUnit _
  let T := fun χ : DirichletCharacter ℂ j =>
    χ (h : ZMod j)⁻¹ * ∑ n ∈ s, ((if n.Coprime k then α n else 0 : ℝ) : ℂ) * χ (n : ZMod j)
  let A := ∑ n ∈ s.filter (fun n => n ≡ h [MOD j] ∧ n.Coprime k), α n
  let B := ∑ n ∈ s.filter (fun n => n.Coprime (k*j)), α n
  have main : (∑ χ, T χ) = (j.totient : ℂ) * (A : ℂ) := by
    unfold T A
    simp only [Finset.mul_sum, Finset.sum_filter, Complex.ofReal_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro n _
    simp only [mul_left_comm (b := ((if n.Coprime k then α n else 0 : ℝ) : ℂ)),
      ← Finset.mul_sum, DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu]
    have hn : (h : ZMod j) = n ↔ n ≡ h [MOD j] :=
      eq_comm.trans (ZMod.natCast_eq_natCast_iff n h j)
    by_cases hc : n.Coprime k <;> by_cases hm : n ≡ h [MOD j] <;>
      simp [hc, hn, hm, mul_comm]
  have principal : T 1 = (B : ℂ) := by
    unfold T B
    rw [MulChar.one_apply hi, one_mul, Finset.sum_filter, Complex.ofReal_sum]
    refine Finset.sum_congr rfl ?_
    intro n _
    simp only [Nat.coprime_mul_iff_right]
    by_cases hn : n.Coprime j
    · rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime n j).mpr hn)]
      by_cases hk : n.Coprime k
      · rw [ite_eq_left hk, ite_eq_left (And.intro hk hn), mul_one]
      · rw [ite_eq_right hk, ite_eq_right (show ¬ (n.Coprime k ∧ n.Coprime j) from fun hc => hk hc.1), mul_one]
    · rw [MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime n j).mp hn)]
      simp [hn]
  let U := (Finset.univ : Finset (DirichletCharacter ℂ j)).erase 1
  have he : (∑ χ ∈ U, T χ) = (j.totient : ℂ) * (A : ℂ) - (B : ℂ) := by
    rw [← main, ← principal]
    exact eq_sub_of_add_eq (Finset.sum_erase_add _ _ (Finset.mem_univ _))
  have hcard : U.card ≤ j.totient := by
    apply (Finset.card_le_card (Finset.erase_subset _ _)).trans
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  have hbound : ‖(j.totient : ℂ) * (A : ℂ) - (B : ℂ)‖ ≤ (j.totient : ℝ) * M := by
    rw [← he]
    calc
      _ ≤ ∑ χ ∈ U, ‖T χ‖ := norm_sum_le _ _
      _ ≤ ∑ _χ ∈ U, M := by
        refine Finset.sum_le_sum ?_
        intro χ hχ
        have hn : ‖χ (h : ZMod j)⁻¹‖ = 1 := by
          apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) (Nat.card_pos (α := (ZMod j)ˣ)).ne').mp
          rw [← norm_pow, ← map_pow, ← hi.unit_spec, ← Units.val_pow_eq_pow_val,
            pow_card_eq_one', Units.val_one, map_one, norm_one]
        unfold T
        rw [norm_mul, hn, one_mul]
        exact hb χ (Finset.mem_erase.mp hχ).1
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hM
  have hp : 0 < (j.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (NeZero.pos j)
  have hreal : |(j.totient : ℝ) * A - B| ≤ (j.totient : ℝ) * M := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real]
    simpa only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_natCast] using hbound
  change |A - B / (j.totient : ℝ)| ≤ M
  apply le_of_mul_le_mul_left _ hp
  rw [← abs_of_pos hp, ← abs_mul, abs_of_pos hp, mul_sub, mul_div_cancel₀ _ hp.ne']
  exact hreal
