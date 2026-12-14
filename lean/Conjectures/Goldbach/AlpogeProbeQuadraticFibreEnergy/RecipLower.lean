import Conjectures.Goldbach.AlpogeProbeQuadraticFibreEnergy.Defs

/-!
A finite Euler product contains all terms of the harmonic sum up to the cutoff.
The error from replacing its logarithm by the reciprocal sum telescopes.
-/
noncomputable section
open Finset
namespace ProbeSieve

private lemma harmonic_product (n : ℕ) :
    (harmonic n : ℝ) ≤ ∏ p ∈ Nat.primesLE n, (1 - (p : ℝ)⁻¹)⁻¹ := by
  let f : ℕ →* ℝ := ⟨⟨fun m => (m:ℝ)⁻¹, by simp⟩, by intros; simp [mul_comm]⟩
  have hp : ∀ {p : ℕ}, Nat.Prime p → ‖f p‖ < 1 := by
    intro p hp
    change ‖(p:ℝ)⁻¹‖ < 1
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  have h := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    (f := f) hp (n + 1)).2
  let i : ↥(Icc 1 n) ↪ (n + 1).smoothNumbers :=
    ⟨fun m => ⟨m.val,Nat.mem_smoothNumbers_of_lt (mem_Icc.mp m.property).1
      (Nat.lt_succ_of_le (mem_Icc.mp m.property).2)⟩,
      fun _ _ e => Subtype.ext (congrArg (fun t : (n + 1).smoothNumbers => t.val) e)⟩
  rw [harmonic_eq_sum_Icc, Rat.cast_sum]
  simp only [Rat.cast_inv, Rat.cast_natCast]
  calc
    _ = ∑ m ∈ (Icc 1 n).attach.map i, f m.val := by
      rw [sum_map, ← sum_attach (Icc 1 n) (fun m => (m:ℝ)⁻¹)]
      rfl
    _ ≤ ∑' m : (n + 1).smoothNumbers, f m.val :=
      h.summable.sum_le_tsum _ (fun m _ => show 0 ≤ (m.val:ℝ)⁻¹ by positivity)
    _ = _ := h.tsum_eq

private lemma log_product (n : ℕ) (hn : 2 ≤ n) :
    Real.log (∏ p ∈ Nat.primesLE n, (1 - (p : ℝ)⁻¹)⁻¹) ≤
      (∑ p ∈ Nat.primesLE n, 1 / (p:ℝ)) + 1 := by
  have hsub : Nat.primesLE n ⊆ Icc 2 n := fun p hp =>
    mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hp).2.two_le, (Nat.mem_primesLE.mp hp).1⟩
  have hpos (p : ℕ) (hp : p ∈ Icc 2 n) : 1 < (p:ℝ) := by
    exact_mod_cast (show 1 < p from (mem_Icc.mp hp).1)
  have hfac (p : ℕ) (hp : p ∈ Nat.primesLE n) : 0 < (1 - (p:ℝ)⁻¹)⁻¹ :=
    inv_pos.mpr (sub_pos.mpr (inv_lt_one_of_one_lt₀ (hpos p (hsub hp))))
  let g (k : ℕ) := -(1 / ((k:ℝ)-1))
  have hx (p : ℕ) : g (p+1) - g p = 1 / ((p:ℝ)-1) - 1 / (p:ℝ) := by
    simp [g, sub_eq_add_neg, add_comm]
  rw [Real.log_prod (fun p hp => (hfac p hp).ne'), ← sub_le_iff_le_add', ← sum_sub_distrib]
  calc
    _ ≤ ∑ p ∈ Nat.primesLE n, (g (p+1) - g p) := by
      refine sum_le_sum fun p hp => ?_
      rw [hx]
      apply sub_le_sub_right
      refine (Real.log_le_sub_one_of_pos (hfac p hp)).trans_eq ?_
      have hh := hpos p (hsub hp)
      have hh' : 0 < 1 - (p:ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hh)
      field_simp
      ring
    _ ≤ ∑ p ∈ Icc 2 n, (g (p+1) - g p) := by
      refine sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => ?_
      rw [hx, sub_nonneg]
      exact one_div_le_one_div_of_le (sub_pos.mpr (hpos p hp)) (by linarith)
    _ = g (n+1) - g 2 := sum_Icc_sub hn g
    _ ≤ 1 := by
      simp [g]
      norm_num

theorem recip_lower_real (x : ℝ) (hx : 2 ≤ x) :
    Real.log (Real.log x) ≤ (∑ p ∈ Nat.primesLE ⌊x⌋₊, 1 / (p:ℝ)) + 10 := by
  have hn : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num; exact hx)
  have hl := (log_le_harmonic_floor x (by linarith)).trans (harmonic_product ⌊x⌋₊)
  exact (Real.log_le_log (Real.log_pos (by linarith)) hl).trans
    ((log_product _ hn).trans (by linarith))

theorem recip_lower (x : ℕ) (hx : 2 ≤ x) :
    Real.log (Real.log (x : ℝ)) ≤ (∑ p ∈ Nat.primesLE x, 1 / (p:ℝ)) + 10 := by
  simpa using recip_lower_real x (by exact_mod_cast hx)

end ProbeSieve
