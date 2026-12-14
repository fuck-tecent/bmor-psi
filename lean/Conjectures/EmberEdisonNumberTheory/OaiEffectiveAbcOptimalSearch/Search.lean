import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcCutoff.SearchArithmetic
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcOptimalSearch.OptimalMultiplier

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Search.lean
Changes: adjusted module headers, reused verified libraries, and exported a Goldbach entry.
-/

namespace OAI.NumberTheory.ABC.Effective
variable {p q : ℕ} {t : RawTriple}

private lemma mem_winners_cut (hp : 0 < p) (hq : 0 < q) :
    t ∈ winners p q ↔
      t ∈ cut ((p : ℝ) / q) ∧ ratio ((p : ℝ) / q) t = optimum ((p : ℝ) / q) := by
  simp only [winners, threshold_eq hp hq, List.mem_filter, List.all_eq_true,
    mem_candidates_cutoff, compareLE_iff _ hq]
  constructor
  · rintro ⟨ht, h⟩
    obtain ⟨u, hu, e⟩ := (isGreatest_optimum ((p : ℝ) / q)).1
    refine ⟨ht, (ratio_le_optimum ht).antisymm ?_⟩
    rw [← e]
    exact h u hu
  · rintro ⟨ht, e⟩
    exact ⟨ht, fun _ hu => (ratio_le_optimum hu).trans_eq e.symm⟩

lemma winners_ne_nil (hp : 0 < p) (hq : 0 < q) : winners p q ≠ [] := by
  obtain ⟨t, ht, e⟩ := (isGreatest_optimum ((p : ℝ) / q)).1
  exact List.ne_nil_of_mem ((mem_winners_cut hp hq).mpr ⟨ht, e⟩)

 
theorem mem_winners_global (hB : LogRadicalBound) (hp : 0 < p) (hq : 0 < q) :
    t ∈ winners p q ↔
      Admissible t ∧ ratio ((p : ℝ) / q) t = optimum ((p : ℝ) / q) := by
  rw [mem_winners_cut hp hq]
  constructor
  · exact fun h => ⟨h.1.1, h.2⟩
  · rintro ⟨ht, e⟩
    refine ⟨⟨ht, lt_of_not_ge ?_⟩, e⟩
    exact fun h => (ratio_lt_optimum hB (by positivity) ht h).ne e

 

 
theorem dyadic_eq (hq : 0 < q) (v : ℕ × ℕ) (hv : 0 < v.2)
    {x : ℝ} (hx : 0 ≤ x) (e : x ^ q = (v.1 : ℝ) / v.2) (n : ℕ) :
    dyadic q v n = ⌊x * 2 ^ n⌋₊ := by
  refine eq_of_forall_le_iff fun k => ?_
  have h : 0 ≤ x * 2 ^ n := by positivity
  rw [dyadic, Nat.le_nthRoot_iff hq.ne', Nat.le_div_iff_mul_le hv, Nat.le_floor_iff h,
    ← pow_le_pow_iff_left₀ (Nat.cast_nonneg _) h hq.ne', mul_pow, e,
    div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  norm_cast

 
theorem maximumPower_spec (hp : 0 < p) (hq : 0 < q) :
    let δ := (p : ℝ) / q
    let v := maximumPower p q
    0 < v.2 ∧
    optimum δ ^ q = (v.1 : ℝ) / v.2 ∧
    optimum δ = ((v.1 : ℝ) / v.2) ^ ((q : ℝ)⁻¹) ∧
    ∀ n : ℕ, dyadic q v n = ⌊optimum δ * 2 ^ n⌋₊ := by
  intro δ v
  let t := (winners p q).headD (1, 1, 2)
  have ht : t ∈ winners p q := by
    dsimp only [t]
    rw [List.headD_eq_head?_getD, List.head?_eq_some_head (winners_ne_nil hp hq)]
    exact List.head_mem _
  have hv : 0 < v.2 := den_pos p q t
  have e : optimum δ ^ q = (v.1 : ℝ) / v.2 := by
    rw [← ((mem_winners_cut hp hq).mp ht).2]
    exact pow_ratio p hq t
  refine ⟨hv, e, ?_, dyadic_eq hq v hv (optimum_pos _).le e⟩
  rw [← e, Real.pow_rpow_inv_natCast (optimum_pos _).le hq.ne']

end OAI.NumberTheory.ABC.Effective
