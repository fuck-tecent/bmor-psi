import Mathlib
import Conjectures.Goldbach.Ms06SaitoKurokawaSpinThreeHalvesAsymptotic.Divisors
import Conjectures.Goldbach.Ms06SaitoKurokawaSpinThreeHalvesAsymptotic.Scale

theorem Conjectures.Goldbach.Ms06SaitoKurokawaSpinThreeHalvesAsymptotic : (letI := Classical.propDecidable;
∀ (c : ℕ → ℝ),
  Summable (fun m : ℕ => if 1 ≤ m then |c m| / ((m : ℝ) ^ (3 / 2 : ℝ)) else 0) →
  let b_S : ℕ → ℝ := fun n =>
    (Nat.divisors n).sum (fun m => c m * Real.sqrt (((n / m : ℕ) : ℝ)))
  Filter.Tendsto
    (fun X : ℕ => ((X : ℝ) ^ (- (3 / 2 : ℝ))) * ((Finset.Icc (1 : ℕ) X).sum b_S))
    Filter.atTop
    (nhds ((2 / 3 : ℝ) *
      (∑' m : ℕ, if 1 ≤ m then c m / ((m : ℝ) ^ (3 / 2 : ℝ)) else 0)))) := by
  classical
  intro c h b
  let u := fun X m : ℕ => c m * ((X:ℝ)^(-(3/2:ℝ)) * Sesame7.Spin.S (X/m))
  let g := fun m : ℕ => 2/3 * (if 1 ≤ m then c m / (m:ℝ)^(3/2:ℝ) else 0)
  have eq (X : ℕ) : (X:ℝ)^(-(3/2:ℝ)) * (∑ n ∈ Finset.Icc 1 X, b n) =
      ∑' m : ℕ, u X m := by
    rw [tsum_eq_sum (s:=Finset.Icc 1 X)]
    · unfold b
      rw [Sesame7.Spin.hyp X (fun m k => c m * Real.sqrt (k:ℝ)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      unfold u Sesame7.Spin.S
      rw [← Finset.mul_sum]
      ring
    · intro m hm
      have he : X/m = 0 := by
        by_cases z : m = 0
        · simp [z]
        exact Nat.div_eq_of_lt (lt_of_not_ge fun h' =>
          hm (Finset.mem_Icc.mpr ⟨by omega,h'⟩))
      simp [u,he,Sesame7.Spin.S]
  have point (m : ℕ) : Filter.Tendsto (fun X => u X m) Filter.atTop (nhds (g m)) := by
    have hlim := (Sesame7.Spin.mass_limit m).const_mul (c m)
    unfold g
    by_cases hm : 1 ≤ m
    · rw [ite_eq_left hm, show (2:ℝ)/3 * (c m / (m:ℝ)^(3/2:ℝ)) =
          c m * (2/3 * (1/(m:ℝ))^(3/2:ℝ)) by
            rw [Real.div_rpow (by norm_num) (by positivity),Real.one_rpow]; ring]
      exact hlim
    · have : m = 0 := by omega
      subst m
      simp [u,Sesame7.Spin.S,tendsto_const_nhds]
  have maj : ∀ᶠ X : ℕ in Filter.atTop, ∀ m : ℕ,
      ‖u X m‖ ≤ if 1 ≤ m then |c m| / (m:ℝ)^(3/2:ℝ) else 0 := by
    filter_upwards [Filter.eventually_ge_atTop 1] with X hX
    intro m
    by_cases hm : 1 ≤ m
    · have xp : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
      have hp : 0 ≤ Sesame7.Spin.S (X/m) :=
        Finset.sum_nonneg (fun _ _ => Real.sqrt_nonneg _)
      have hx : ((X/m:ℕ):ℝ) ≤ X / (m:ℝ) := by
        rw [← Nat.floor_div_eq_div (K:=ℝ)]
        exact Nat.floor_le (by positivity)
      have spec := (Sesame7.Spin.crude (X/m)).trans
        (Real.rpow_le_rpow (by positivity) hx (by norm_num))
      rw [Real.div_rpow (by positivity) (by positivity)] at spec
      unfold u
      rw [ite_eq_left hm,Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity :
        0 ≤ (X:ℝ)^(-(3/2:ℝ)) * Sesame7.Spin.S (X/m)), Real.rpow_neg xp.le]
      exact le_trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left spec (by positivity : 0 ≤ ((X:ℝ)^(3/2:ℝ))⁻¹))
        (abs_nonneg (c m))) (le_of_eq (by rw [← mul_div_assoc,inv_mul_cancel₀ (by positivity)]; ring))
    · have : m = 0 := by omega
      subst m
      simp [u,Sesame7.Spin.S]
  simp_rw [eq]
  rw [← tsum_mul_left]
  have hs : Summable (fun m : ℕ => if 1 ≤ m then |c m| / (m:ℝ)^(3/2:ℝ) else 0) := by
    convert h using 1
    funext m
    congr 1
  convert tendsto_tsum_of_dominated_convergence (f:=u) (g:=g) hs point maj using 1
  congr 2
  funext m
  unfold g
  congr 2
