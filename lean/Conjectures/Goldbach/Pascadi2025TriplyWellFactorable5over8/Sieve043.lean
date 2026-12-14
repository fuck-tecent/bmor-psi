import Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Sieve034

-- Fixed-residue adaptation of BDWeighted.
noncomputable section
namespace DistributionSieve.BD

open Finset Filter
open Goldbach.Dyadic2k.HighModulus
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

private theorem norm_weighted_sq {ι : Type} (T : Finset ι) (w f : ι → ℂ) :
    ‖∑ t ∈ T, w t*f t‖^2 ≤
      (∑ t ∈ T, ‖w t‖)*(∑ t ∈ T, ‖w t‖*‖f t‖^2) := by
  let e (t : ι) := Real.sqrt ‖w t‖
  have he (t : ι) : e t ^ 2 = ‖w t‖ := Real.sq_sqrt (norm_nonneg _)
  have hs := sum_mul_sq_le_sq_mul_sq T e (fun t => e t * ‖f t‖)
  have ht (t : ι) : e t * (e t * ‖f t‖) = ‖w t‖ * ‖f t‖ := by
    rw [← mul_assoc, ← pow_two, he]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_mul]
  simpa only [ht, mul_pow, he] using hs

theorem variance_sum_le {ι : Type} (T : Finset ι) (I : Finset ℕ) (m : ℕ)
    (w : ι → ℂ) (a : ι → ℕ → ℂ) :
    hbClassVar m I (fun n => ∑ t ∈ T, w t*a t n) ≤
      (∑ t ∈ T, ‖w t‖) * ∑ t ∈ T, ‖w t‖ * hbClassVar m I (a t) := by
  classical
  by_cases hm : 0 < m
  · let : NeZero m := ⟨hm.ne'⟩
    simp only [hbClassVar,dite_eq_left hm]
    let V (t : ι) (u : (ZMod m)ˣ) := ablUnitClassMass I (a t) u
    let U := ablUnitClassMass (s := m) I (fun n => ∑ t ∈ T, w t*a t n)
    have hU (u : (ZMod m)ˣ) : U u = ∑ t ∈ T, w t*V t u := by
      unfold U V ablUnitClassMass
      simp only [← sum_filter,mul_sum]
      rw [sum_comm]
    have hmU : ablClassMean U = ∑ t ∈ T, w t*ablClassMean (V t) := by
      unfold ablClassMean
      simp only [hU, sum_div, ← mul_div_assoc, mul_sum]
      exact sum_comm
    have hdiff (u : (ZMod m)ˣ) :
        U u-ablClassMean U = ∑ t ∈ T, w t*(V t u-ablClassMean (V t)) := by
      simp only [hU,hmU,mul_sub,sum_sub_distrib]
    unfold ablClassVariance
    change (∑ u : (ZMod m)ˣ, ‖U u-ablClassMean U‖^2) ≤ _
    simp_rw [hdiff]
    refine (sum_le_sum (fun u _ => norm_weighted_sq T w (fun t => V t u-ablClassMean (V t)))).trans_eq ?_
    rw [← mul_sum, Finset.sum_comm (s := (Finset.univ : Finset (ZMod m)ˣ)) (t := T)]
    congr 1
    exact sum_congr rfl fun t _ => (mul_sum _ _ _).symm
  · simp [hbClassVar,hm]

set_option maxHeartbeats 1000000 in

 
theorem sum_weighted_aux_variance {H N E Q A : ℕ} {η : ℝ} {a : ℕ → ℂ}
    (hE : 0 < E) (hQ : 0 < Q) (S : Finset ℕ)
    (hS : ∀ q ∈ S, Q ≤ 2*q ∧ q ≤ 3*Q)
    (hgeom : (Q:ℝ)*E*(H:ℝ)^η ≤ N)
    (hBDH : R4BDHAt H N 12 1 A η a)
    (T : Finset ℕ) (hT : T ⊆ Ioc 0 H) (w : ℕ → ℂ) :
    (∑ e ∈ auxModuli E, ∑ q ∈ S.filter (fun q => q.Coprime e),
      hbClassVar (q*e) (Ioc N (2*N))
        (fun n => ∑ t ∈ T.filter (fun t => t.Coprime e), w t * hbMasked t a n)) ≤
        (∑ t ∈ T, ‖w t‖)^2 * ((N:ℝ)^2/Real.log H^A) := by
  let B := ∑ t ∈ T, ‖w t‖
  have hB : 0 ≤ B := sum_nonneg fun _ _ => norm_nonneg _
  let R (e : ℕ) := S.filter (fun q => q.Coprime e)
  let V (e q t : ℕ) := hbClassVar (q*e) (Ioc N (2*N)) (hbMasked t a)
  have hV (e q t : ℕ) : 0 ≤ V e q t := hbClassVar_nonneg _ _ _
  have hrow (e q : ℕ) :
      hbClassVar (q*e) (Ioc N (2*N))
        (fun n => ∑ t ∈ T.filter (fun t => t.Coprime e), w t*hbMasked t a n) ≤
      B * ∑ t ∈ T, ‖w t‖*V e q t := by
    have hw := variance_sum_le (T.filter (fun t => t.Coprime e)) (Ioc N (2*N)) (q*e)
      w (fun t => hbMasked t a)
    change _ ≤ (∑ t ∈ T.filter (fun t => t.Coprime e), ‖w t‖) *
      ∑ t ∈ T.filter (fun t => t.Coprime e), ‖w t‖*V e q t at hw
    refine hw.trans ?_
    apply mul_le_mul
    · exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => norm_nonneg _)
    · exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun t _ _ =>
        mul_nonneg (norm_nonneg _) (hV e q t))
    · exact sum_nonneg fun t _ => mul_nonneg (norm_nonneg _) (hV e q t)
    · exact hB
  refine (sum_le_sum (fun e _ => sum_le_sum fun q _ => hrow e q)).trans ?_
  have heq :
      (∑ e ∈ auxModuli E, ∑ q ∈ R e, B * ∑ t ∈ T, ‖w t‖ * V e q t) =
        B * ∑ t ∈ T, ‖w t‖ * ∑ e ∈ auxModuli E, ∑ q ∈ R e, V e q t := by
    simp only [← mul_sum]
    congr 1
    have hflip (e : ℕ) :
        (∑ q ∈ R e, ∑ t ∈ T, ‖w t‖ * V e q t) =
        ∑ t ∈ T, ∑ q ∈ R e, ‖w t‖ * V e q t := sum_comm
    simp_rw [hflip]
    rw [sum_comm (s := auxModuli E) (t := T)]
    simp only [← mul_sum]
  rw [heq]
  calc
    _ ≤ B * ∑ t ∈ T, ‖w t‖*((N:ℝ)^2/Real.log H^A) := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun t ht => ?_) hB
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact sum_aux_variance hE hQ S hS hgeom hBDH (mem_Ioc.mp (hT ht)).1 (mem_Ioc.mp (hT ht)).2
    _ = _ := by
      rw [← sum_mul]
      dsimp [B]
      ring

theorem divisor_reciprocal_budget {H J : ℕ} (hH : 0 < H)
    (T : Finset ℕ) (hT : T ⊆ Ioc 0 H) (β : ℕ → ℂ)
    (hβ : ∀ t ∈ T, ‖β t‖ ≤ (t.divisors.card:ℝ)^J) :
    (∑ t ∈ T, ‖β t/(t:ℂ)‖) ≤ (1+Real.log H)^(2^J) := by
  have hH' : (1:ℝ) ≤ H := by exact_mod_cast hH
  calc
    _ ≤ ∑ t ∈ T, (fouvryTau (2^J) t : ℝ)/(t:ℝ) := by
      apply sum_le_sum
      intro t ht
      rw [norm_div, Complex.norm_natCast]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact (hβ t ht).trans (by
        rw [← fouvryTau_two]
        exact_mod_cast fouvryTau_pow_le 2 J (mem_Ioc.mp (hT ht)).1.ne')
    _ ≤ _ := (sum_le_sum_of_subset_of_nonneg hT (fun _ _ _ => by positivity)).trans (by
      simpa only [Nat.floor_natCast] using sum_fouvryTau_div_le_real (2^J) hH')

 
theorem sum_divisor_aux_variance {H N E Q A J : ℕ} {η : ℝ} {a : ℕ → ℂ}
    (hH : 0 < H) (hE : 0 < E) (hQ : 0 < Q) (S : Finset ℕ)
    (hS : ∀ q ∈ S, Q ≤ 2*q ∧ q ≤ 3*Q) (hgeom : (Q:ℝ)*E*(H:ℝ)^η ≤ N)
    (hBDH : R4BDHAt H N 12 1 (A+2*2^J+1) η a)
    (hlog : (2:ℝ)^(2*2^J : ℕ) ≤ Real.log H)
    (T : Finset ℕ) (hT : T ⊆ Ioc 0 H) (β : ℕ → ℂ)
    (hβ : ∀ t ∈ T, ‖β t‖ ≤ (t.divisors.card:ℝ)^J) :
    (∑ e ∈ auxModuli E, ∑ q ∈ S.filter (fun q => q.Coprime e),
      hbClassVar (q*e) (Ioc N (2*N))
        (fun n => ∑ t ∈ T.filter (fun t => t.Coprime e), β t/(t:ℂ) * hbMasked t a n)) ≤
      (N:ℝ)^2 / Real.log H^A := by
  have hl : 1 ≤ Real.log H := (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans hlog
  have hbase := divisor_reciprocal_budget hH T hT β hβ
  have hp := pow_le_pow_left₀ (by positivity : 0 ≤ 1+Real.log H)
    (by linarith : 1+Real.log H ≤ 2*Real.log H) (2^J)
  have hL₁ : 0 ≤ ∑ t ∈ T, ‖β t/(t:ℂ)‖ := sum_nonneg fun _ _ => norm_nonneg _
  have hsq := pow_le_pow_left₀ hL₁ (hbase.trans hp) 2
  rw [← pow_mul, Nat.mul_comm (2^J) 2, mul_pow] at hsq
  have hsq' := hsq.trans (mul_le_mul_of_nonneg_right hlog (by positivity : 0 ≤ Real.log H^(2*2^J : ℕ)))
  refine (sum_weighted_aux_variance hE hQ S hS hgeom hBDH T hT (fun t => β t/(t:ℂ))).trans ?_
  refine (mul_le_mul_of_nonneg_right hsq' (by positivity)).trans_eq ?_
  simp only [pow_add, pow_one]
  field_simp [show Real.log H ≠ 0 by linarith]

end DistributionSieve.BD
end
