import Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrincipalEndpoint.Totient

theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtFiniteConductorLift : (∀ (η : ℝ) (Q X : ℕ) (a : ℕ → ℝ), 0 ≤ η → η ≤ 1/16 → 2 ≤ X →
      (∀ q, 0 ≤ a q) → ∀ N : ℕ, X ≤ N →
        (N : ℝ)^(2*η)/(N.totient : ℝ) *
          (∑ q ∈ N.divisors.filter (fun q => 3 ≤ q ∧ q ≤ Q), a q) ≤
        64*(X : ℝ)^(2*η-15/16) * (∑ q ∈ Finset.Icc 3 Q, a q)) := by
  intro η Q X a hη hη' hX ha N hN
  have hX' : (2:ℝ) ≤ X := by exact_mod_cast hX
  have hNX : (X:ℝ) ≤ N := by exact_mod_cast hN
  have hpos : (0:ℝ) < N := by linarith
  have hp : (0:ℝ) < N.totient := by exact_mod_cast Nat.totient_pos.mpr (show 0<N by omega)
  have hT := SqrtPrincipalEndpoint.totient_bound (n:=N) (by omega)
  have hratio : (N:ℝ)/N.totient ≤ 64*(N:ℝ)^(1/16:ℝ) := by
    apply hT.trans
    gcongr
    · norm_num
    · linarith
    · norm_num
  have hcoeff : (N:ℝ)^(2*η)/(N.totient:ℝ) ≤ 64*(X:ℝ)^(2*η-15/16) := by
    calc _ = ((N:ℝ)/N.totient)*(N:ℝ)^(2*η-1) := by
               rw [Real.rpow_sub hpos, Real.rpow_one]; field_simp
         _ ≤ (64*(N:ℝ)^(1/16:ℝ))*(N:ℝ)^(2*η-1) :=
             mul_le_mul_of_nonneg_right hratio (by positivity)
         _ = 64*(N:ℝ)^(2*η-15/16) := by rw [mul_assoc,← Real.rpow_add hpos]; ring_nf
         _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by linarith) hNX (by linarith)) (by norm_num)
  have hs : N.divisors.filter (fun q => 3 ≤ q ∧ q ≤ Q) ⊆ Finset.Icc 3 Q := by
    intro q hq
    exact Finset.mem_Icc.mpr (Finset.mem_filter.mp hq).2
  exact mul_le_mul hcoeff (Finset.sum_le_sum_of_subset_of_nonneg hs (fun q _ _ => ha q))
    (Finset.sum_nonneg (fun q _ => ha q)) (by positivity)
