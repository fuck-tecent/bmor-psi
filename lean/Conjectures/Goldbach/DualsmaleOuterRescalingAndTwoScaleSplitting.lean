import Mathlib
import Conjectures.Goldbach.DualsmaleGwsCoincidenceAndAlldCore
import Conjectures.Goldbach.DualsmaleRoucheRescalingAndMonodromy

open Polynomial

private theorem thirdTwoCriticalRoots (F : Polynomial ℂ) (hF : F ≠ 0) (z : ℂ)
    (hz : z ≠ 0) (hzero : F.IsRoot 0) (hroot : F.IsRoot z)
    (hcommon : ∀ x : ℂ, F.derivative.IsRoot x → F.IsRoot x) : False := by
  classical
  have step (x : ℂ) (hx : F.IsRoot x) :
      F.derivative.roots.count x + 1 = F.roots.count x := by
    simp only [Polynomial.count_roots, Polynomial.derivative_rootMultiplicity_of_root hx]
    have := (Polynomial.rootMultiplicity_pos hF).mpr hx
    omega
  have hle : F.derivative.roots + {0} + {z} ≤ F.roots := by
    apply Multiset.le_iff_count.mpr
    intro x
    simp only [Multiset.count_add, Multiset.count_singleton]
    by_cases hx0 : x = 0
    · subst x
      simpa [Ne.symm hz] using (step 0 hzero).le
    by_cases hxz : x = z
    · subst x
      simpa [hz] using (step z hroot).le
    simp only [ite_eq_right hx0, ite_eq_right hxz, add_zero]
    by_cases hx : x ∈ F.derivative.roots
    · have := step x (hcommon x (Polynomial.isRoot_of_mem_roots hx))
      omega
    · simp [Multiset.count_eq_zero_of_notMem hx]
  have hcard := Multiset.card_le_card hle
  simp only [Multiset.card_add, Multiset.card_singleton, IsAlgClosed.card_roots_eq_natDegree,
    Polynomial.natDegree_derivative] at hcard
  omega

/- The coefficientwise primitive and the straight-segment integral below adapt
   `DSRM.PP_derivative` and `DSRM.poly_eval_sub_eval_zero_eq_integral` from
   `Conjectures.Goldbach.DualsmaleRoucheRescalingAndMonodromy`. -/
private theorem thirdPrimitive (D : Polynomial ℂ) :
    ∃ F : Polynomial ℂ, F.derivative = D ∧ F.eval 0 = 0 := by
  classical
  let F : Polynomial ℂ := ∑ m ∈ Finset.range (D.natDegree + 1),
    C (D.coeff m / ((m + 1 : ℕ) : ℂ)) * X ^ (m + 1)
  refine ⟨F, ?_, by simp [F, Polynomial.eval_finsetSum]⟩
  conv_rhs => rw [Polynomial.as_sum_range' D (D.natDegree + 1) (Nat.lt_succ_self _)]
  unfold F
  rw [Polynomial.derivative_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [Polynomial.derivative_C_mul_X_pow, ← Polynomial.C_mul_X_pow_eq_monomial]
  have hm : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  congr 1
  congr 1
  field_simp

private theorem thirdPathIntegral (F : Polynomial ℂ) (z : ℂ) :
    F.eval z - F.eval 0 = ∫ t : ℝ in (0 : ℝ)..1, z * F.derivative.eval ((t : ℂ) * z) := by
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ => F.eval ((t : ℂ) * z))
      (z * F.derivative.eval ((t : ℂ) * z)) t := by
    have h₁ : HasDerivAt (fun t : ℝ => (t : ℂ) * z) (1 * z) t := by
      simpa using (hasDerivAt_id t).ofReal_comp.mul_const z
    have h₂ := (Polynomial.hasDerivAt F ((t : ℂ) * z)).comp t h₁
    rw [one_mul, mul_comm] at h₂
    exact h₂
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)]
  · simp
  · apply Continuous.intervalIntegrable
    fun_prop

theorem thirdOuterNonzero (r s : ℕ) (η : Fin s → ℂ) (hs : 0 < s) (hη : ∀ j, η j ≠ 0) :
    ∃ j, (∫ t : ℝ in (0 : ℝ)..1, (t : ℂ)^r *
      (∏ l : Fin s, ((1 : ℂ) - (t : ℂ) * (η j / η l)))) ≠ 0 := by
  classical
  by_contra! hall
  let B : Polynomial ℂ := ∏ l : Fin s, (1 - X * C (η l)⁻¹)
  let D : Polynomial ℂ := X ^ r * B
  obtain ⟨F, hFD, hF0⟩ := thirdPrimitive D
  have hB0 : B.eval 0 = 1 := by simp [B, Polynomial.eval_prod]
  have hB : B ≠ 0 := by
    intro e
    simp [e] at hB0
  have hF : F ≠ 0 := by
    intro e
    exact (mul_ne_zero (pow_ne_zero r Polynomial.X_ne_zero) hB) (by simpa [e, D] using hFD.symm)
  have hFη (j : Fin s) : F.IsRoot (η j) := by
    let z := η j
    have he := thirdPathIntegral F z
    rw [hF0, sub_zero, hFD] at he
    have hsplit (t : ℝ) : z * D.eval ((t : ℂ) * z) =
        z ^ (r + 1) * ((t : ℂ)^r * ∏ l : Fin s, (1 - (t : ℂ) * (z / η l))) := by
      simp only [D, B, Polynomial.eval_prod, eval_mul, eval_pow, eval_X, eval_sub, eval_one, eval_C,
        mul_pow, div_eq_mul_inv, mul_assoc, pow_succ]
      ring
    simp_rw [hsplit] at he
    rw [intervalIntegral.integral_const_mul, hall j, mul_zero] at he
    exact he
  let j₀ : Fin s := ⟨0, hs⟩
  apply thirdTwoCriticalRoots F hF (η j₀) (hη j₀) hF0 (hFη j₀)
  intro x hx
  change F.derivative.eval x = 0 at hx
  rw [hFD] at hx
  simp only [D, B, eval_mul, eval_pow, eval_X, Polynomial.eval_prod, eval_sub, eval_one, eval_C] at hx
  rcases mul_eq_zero.mp hx with h | h
  · have hx0 : x = 0 := by
      by_contra hne
      exact (pow_ne_zero r hne) h
    simpa [hx0] using hF0
  · obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp h
    have hdiv : x / η j = 1 := by simpa [div_eq_mul_inv] using (sub_eq_zero.mp hj).symm
    rw [(div_eq_one_iff_eq (hη j)).mp hdiv]
    exact hFη j

open Filter Topology
open scoped BigOperators

namespace GoldbachTwoScale

private noncomputable def innerValue {r s : ℕ} (d : ℂ) (ξ : Fin r → ℂ)
    (η : Fin s → ℂ) (i : Fin r) (e : ℝ) : ℂ :=
  d * ∫ t : ℝ in (0 : ℝ)..1,
    (∏ k, ((1 : ℂ) - (t : ℂ) * (ξ i / ξ k))) *
    (∏ j, ((1 : ℂ) - (t : ℂ) * ((e : ℂ) * ξ i / η j)))

private noncomputable def outerValue {r s : ℕ} (d : ℂ) (ξ : Fin r → ℂ)
    (η : Fin s → ℂ) (j : Fin s) (e : ℝ) : ℂ :=
  d * ∫ t : ℝ in (0 : ℝ)..1,
    (∏ i, ((1 : ℂ) - (t : ℂ) * (η j / ((e : ℂ) * ξ i)))) *
    (∏ l, ((1 : ℂ) - (t : ℂ) * (η j / η l)))

private noncomputable def regularValue {r s : ℕ} (d : ℂ) (ξ : Fin r → ℂ)
    (η : Fin s → ℂ) (j : Fin s) (e : ℝ) : ℂ :=
  d * ∫ t : ℝ in (0 : ℝ)..1,
    (∏ i, ((e : ℂ) - (t : ℂ) * (η j / ξ i))) *
    (∏ l, ((1 : ℂ) - (t : ℂ) * (η j / η l)))

private theorem continuousInner {r s : ℕ} (d : ℂ) (ξ : Fin r → ℂ) (η : Fin s → ℂ)
    (i : Fin r) : Continuous (innerValue d ξ η i) := by
  unfold innerValue
  apply Continuous.const_mul
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  unfold Function.uncurry
  have ht : Continuous (fun p : ℝ × ℝ => (p.2 : ℂ)) :=
    Complex.continuous_ofReal.comp continuous_snd
  have he : Continuous (fun p : ℝ × ℝ => (p.1 : ℂ)) :=
    Complex.continuous_ofReal.comp continuous_fst
  exact (continuous_finsetProd _ fun k _ =>
    continuous_const.sub (ht.mul_const (ξ i / ξ k))).mul
    (continuous_finsetProd _ fun j _ =>
      continuous_const.sub (ht.mul ((he.mul_const (ξ i)).div_const (η j))))

private theorem continuousRegular {r s : ℕ} (d : ℂ) (ξ : Fin r → ℂ) (η : Fin s → ℂ)
    (j : Fin s) : Continuous (regularValue d ξ η j) := by
  unfold regularValue
  apply Continuous.const_mul
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  unfold Function.uncurry
  have ht : Continuous (fun p : ℝ × ℝ => (p.2 : ℂ)) :=
    Complex.continuous_ofReal.comp continuous_snd
  have he : Continuous (fun p : ℝ × ℝ => (p.1 : ℂ)) :=
    Complex.continuous_ofReal.comp continuous_fst
  exact (continuous_finsetProd _ fun i _ => he.sub (ht.mul_const (η j / ξ i))).mul
    (continuous_finsetProd _ fun l _ => continuous_const.sub (ht.mul_const (η j / η l)))

private theorem regular_eq_scaled {r s : ℕ} (d : ℂ) (ξ : Fin r → ℂ) (η : Fin s → ℂ)
    (hξ : ∀ i, ξ i ≠ 0) (j : Fin s) {e : ℝ} (he : e ≠ 0) :
    regularValue d ξ η j e = (e : ℂ)^r * outerValue d ξ η j e := by
  have he' : (e : ℂ) ≠ 0 := by exact_mod_cast he
  unfold regularValue outerValue
  rw [mul_left_comm ((e : ℂ)^r) d]
  apply congrArg (fun z : ℂ => d * z)
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [← mul_assoc]
  congr 1
  calc
    _ = ∏ i : Fin r, ((e : ℂ) * (1 - (t : ℂ) * (η j / ((e : ℂ) * ξ i)))) := by
      apply Finset.prod_congr rfl
      intro i _
      field_simp [he', hξ i]
    _ = _ := by simp [Finset.prod_mul_distrib]

private theorem regular_zero {r s : ℕ} (d : ℂ) (ξ : Fin r → ℂ) (η : Fin s → ℂ)
    (j : Fin s) :
    regularValue d ξ η j 0 =
      d * ((∏ i, -(η j / ξ i)) * ∫ t : ℝ in (0 : ℝ)..1,
        (t : ℂ)^r * (∏ l, ((1 : ℂ) - (t : ℂ) * (η j / η l)))) := by
  unfold regularValue
  apply congrArg (fun z : ℂ => d * z)
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [← mul_assoc]
  congr 1
  calc
    _ = ∏ i : Fin r, ((-(η j / ξ i)) * (t : ℂ)) := by
      apply Finset.prod_congr rfl
      intro i _
      push_cast
      ring
    _ = _ := by rw [Finset.prod_mul_distrib]; simp

theorem splitWith (nonzeroMoment : ∀ (r s : ℕ) (η : Fin s → ℂ), 0 < s →
    (∀ j, η j ≠ 0) → ∃ j, (∫ t : ℝ in (0 : ℝ)..1,
      (t : ℂ)^r * (∏ l, ((1 : ℂ) - (t : ℂ) * (η j / η l)))) ≠ 0)
    (n r : ℕ) (ξ : Fin r → ℂ) (η : Fin (n-r) → ℂ)
    (hr : 1 ≤ r) (hrn : r < n) (hξ : ∀ i, ξ i ≠ 0) (hη : ∀ j, η j ≠ 0) :
    (∀ i, Tendsto (innerValue ((n+1 : ℕ) : ℂ) ξ η i) (𝓝[>] (0 : ℝ))
      (𝓝 (((n+1 : ℕ) : ℂ) / ((r+1 : ℕ) : ℂ) *
        (((r+1 : ℕ) : ℂ) * ∫ t : ℝ in (0 : ℝ)..1,
          ∏ k, ((1 : ℂ) - (t : ℂ) * (ξ i / ξ k)))))) ∧
    (∃ j, Tendsto (fun e : ℝ => ‖outerValue ((n+1 : ℕ) : ℂ) ξ η j e‖)
      (𝓝[>] (0 : ℝ)) atTop) := by
  let d : ℂ := ((n+1 : ℕ) : ℂ)
  have hd : d ≠ 0 := by dsimp [d]; exact_mod_cast Nat.succ_ne_zero n
  constructor
  · intro i
    have hr' : ((r+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r
    have h := (continuousInner d ξ η i).continuousAt.continuousWithinAt
      (s := Set.Ioi (0 : ℝ)) (x := (0 : ℝ))
    have cancel (z : ℂ) : d / ((r+1 : ℕ) : ℂ) * (((r+1 : ℕ) : ℂ) * z) = d*z := by
      field_simp [hr']
    change Tendsto (innerValue d ξ η i) _ (𝓝 (d / ((r+1 : ℕ) : ℂ) * _))
    rw [cancel]
    simpa [innerValue] using h.tendsto
  · obtain ⟨j, hj⟩ := nonzeroMoment r (n-r) η (Nat.sub_pos_of_lt hrn) hη
    have hreg : regularValue d ξ η j 0 ≠ 0 := by
      rw [regular_zero]
      exact mul_ne_zero hd (mul_ne_zero
        (Finset.prod_ne_zero_iff.mpr fun i _ => neg_ne_zero.mpr (div_ne_zero (hη j) (hξ i))) hj)
    have hreglim : Tendsto (fun e : ℝ => ‖regularValue d ξ η j e‖)
        (𝓝[>] (0 : ℝ)) (𝓝 ‖regularValue d ξ η j 0‖) :=
      (continuousRegular d ξ η j).norm.continuousAt.continuousWithinAt
    have hinv : Tendsto (fun e : ℝ => e⁻¹ ^ r) (𝓝[>] (0 : ℝ)) atTop :=
      (tendsto_pow_atTop (α := ℝ) (Nat.ne_of_gt hr)).comp tendsto_inv_nhdsGT_zero
    refine ⟨j, (hinv.atTop_mul_pos (norm_pos_iff.mpr hreg) hreglim).congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with e (he : 0 < e)
    rw [regular_eq_scaled d ξ η hξ j he.ne', norm_mul, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos he]
    simp [he.ne', d]

end GoldbachTwoScale

open Polynomial
open scoped BigOperators

private theorem thirdPrimitiveDerivative (p : Polynomial ℂ) (s : ℕ) (hp : p.natDegree < s) :
    derivative (∑ m ∈ Finset.range s,
      C (p.coeff m / ((m + 1 : ℕ) : ℂ)) * X ^ (m + 1)) = p := by
  conv_rhs => rw [as_sum_range' p s hp]
  rw [derivative_sum]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [derivative_C_mul_X_pow, ← C_mul_X_pow_eq_monomial]
  have hm : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  congr 1
  congr 1
  field_simp

private theorem thirdPrimitivePower (b w : ℂ) (m : ℕ) (hb : b ≠ 0) :
    let Q : Polynomial ℂ := 1 - C b⁻¹ * X
    derivative (C (b * w / ((m + 1 : ℕ) : ℂ)) * (1 - Q ^ (m + 1))) = C w * Q ^ m := by
  intro Q
  have hd : derivative Q = -C b⁻¹ := by
    simp only [Q, derivative_sub, derivative_one, derivative_C_mul_X, zero_sub]
  have hc : b * w / ((m + 1 : ℕ) : ℂ) * ((m : ℂ) + 1) * b⁻¹ = w := by
    have hm : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    push_cast
    field_simp [hb, hm]
  rw [derivative_C_mul, derivative_sub, derivative_one, derivative_pow_succ, hd]
  calc
    _ = C (b * w / ((m + 1 : ℕ) : ℂ) * ((m : ℂ) + 1) * b⁻¹) * Q ^ m := by
      simp only [map_mul]
      ring
    _ = _ := by rw [hc]

theorem thirdClusters :
    ∀ (n : ℕ) (ζ₁ ζ₂ : ℂ), 2 ≤ n → ζ₁ ≠ 0 → ζ₂ ≠ 0 →
    let P' : Polynomial ℂ := ((1 : Polynomial ℂ) - C ζ₁⁻¹ * X) *
      ((1 : Polynomial ℂ) - C ζ₂⁻¹ * X) ^ (n - 1)
    let P : Polynomial ℂ := Finset.sum (Finset.range (n + 1))
      (fun m => C (P'.coeff m / ((m + 1 : ℕ) : ℂ)) * X ^ (m + 1))
    let v₁ : ℂ := ((n + 1 : ℕ) : ℂ) * P.eval ζ₁ / ζ₁
    let v₂ : ℂ := ((n + 1 : ℕ) : ℂ) * P.eval ζ₂ / ζ₂
    1 ≤ max v₁.re v₂.re := by
  classical
  intro n a b hn ha hb
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  intro P' P v₁ v₂
  let r : ℂ := b / a
  by_cases hplane : 1 ≤ r.re
  · let z : Fin (m + 1) → ℂ := Fin.cons a (fun _ => b)
    have hz₀ : z 0 = a := rfl
    have hz : ∀ j, z j ≠ 0 := Fin.cases ha (fun _ => hb)
    have hratio : ∀ j, 1 ≤ (z j / z 0).re := by
      refine Fin.cases (by simp [hz₀, ha]) (fun j => ?_)
      simpa only [z, Fin.cons_zero, Fin.cons_succ] using hplane
    have hprod : (∏ j : Fin (m + 1), ((1 : Polynomial ℂ) - C (z j)⁻¹ * X)) = P' := by
      rw [Fin.prod_univ_succ]
      simp [z, P']
    have hhalf :=
      ((Conjectures.Goldbach.DualsmaleGwsCoincidenceAndAlldCore.2.1
        (m + 1) z (by omega) hz).1 0 hratio)
    rw [hprod] at hhalf
    exact le_max_of_le_left hhalf
  · let Q : Polynomial ℂ := 1 - C b⁻¹ * X
    let F : Polynomial ℂ :=
      C (b * (1 - r) / ((m + 1 : ℕ) : ℂ)) * (1 - Q ^ (m + 1)) +
      C (b * r / ((m + 1 + 1 : ℕ) : ℂ)) * (1 - Q ^ (m + 1 + 1))
    have hr : r * b⁻¹ = a⁻¹ := by
      dsimp only [r]
      field_simp
    have hfactor : C (1 - r) + C r * Q = 1 - C a⁻¹ * X := by
      calc
        _ = 1 - C (r * b⁻¹) * X := by simp only [Q, map_sub, map_mul, map_one]; ring
        _ = _ := by rw [hr]
    have hF : derivative F = P' := by
      change derivative (_ + _) = (1 - C a⁻¹ * X) * Q ^ m
      rw [derivative_add, thirdPrimitivePower b (1 - r) m hb, thirdPrimitivePower b r (m + 1) hb]
      change C (1 - r) * Q ^ m + C r * Q ^ (m + 1) = (1 - C a⁻¹ * X) * Q ^ m
      rw [← hfactor, pow_succ]
      ring
    have hdeg (u : ℂ) : (1 - C u⁻¹ * X : Polynomial ℂ).natDegree ≤ 1 := by
      refine (natDegree_sub_le _ _).trans ?_
      exact max_le (by simp) ((natDegree_C_mul_le _ _).trans natDegree_X_le)
    have hdegree : P'.natDegree < m + 1 + 1 := by
      have hpow : ((1 - C b⁻¹ * X : Polynomial ℂ) ^ m).natDegree ≤ m := by
        simpa only [Nat.mul_one] using natDegree_pow_le_of_le m (hdeg b)
      have hmul := (natDegree_mul_le (p := (1 - C a⁻¹ * X : Polynomial ℂ))
        (q := (1 - C b⁻¹ * X : Polynomial ℂ) ^ m)).trans (Nat.add_le_add (hdeg a) hpow)
      change ((1 - C a⁻¹ * X : Polynomial ℂ) * (1 - C b⁻¹ * X) ^ m).natDegree < _
      omega
    have hP : derivative P = P' := thirdPrimitiveDerivative P' (m + 1 + 1) hdegree
    have hsame : P = F := by
      have hder : derivative (P - F) = 0 := by rw [derivative_sub, hP, hF, sub_self]
      have h₀ : (P - F).coeff 0 = 0 := by
        simp [coeff_zero_eq_eval_zero, P, F, Q]
      exact sub_eq_zero.mp (by simpa only [h₀, map_zero] using eq_C_of_derivative_eq_zero hder)
    have hQ : Q.eval b = 0 := by simp [Q, hb]
    have hv₂ : v₂ = 1 + (1 - r) / ((m + 1 : ℕ) : ℂ) := by
      change ((m + 1 + 1 : ℕ) : ℂ) * P.eval b / b = _
      rw [hsame]
      simp only [F, eval_add, eval_mul, eval_sub, eval_one, eval_pow, hQ, eval_C,
        zero_pow (Nat.succ_ne_zero _), sub_zero, mul_one]
      have hm : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
      have hm' : (m : ℂ) + 1 + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (m + 1)
      push_cast
      field_simp [hb, hm, hm']
      ring
    apply le_max_of_le_right
    rw [hv₂, Complex.add_re, Complex.div_natCast_re, Complex.sub_re, Complex.one_re]
    have hnon : 0 ≤ 1 - r.re := by linarith only [lt_of_not_ge hplane]
    exact le_add_of_nonneg_right (div_nonneg hnon (Nat.cast_nonneg _))

namespace ThirdSmale

private theorem annulus_critical_value (p : Polynomial ℂ) (hd : 2 ≤ p.natDegree)
    {b R : ℝ} (hb : 0 < b) (hbR : b < R) (g : ℂ → ℂ)
    (hg : ContinuousOn g (Metric.ball 0 R))
    (hinv : ∀ y ∈ Metric.ball (0 : ℂ) R, p.eval (g y) = y) :
    ∃ c : ℂ, p.derivative.eval c = 0 ∧ b < ‖p.eval c‖ := by
  have hbC : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have hnorm : ‖(b : ℂ)‖ = b := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb]
  have hmap : Set.MapsTo (fun y : ℂ => (b : ℂ) * y)
      (Metric.ball 0 (R / b)) (Metric.ball 0 R) := by
    intro y hy
    rw [mem_ball_zero_iff, norm_mul, hnorm, mul_comm]
    exact (lt_div_iff₀ hb).mp (mem_ball_zero_iff.mp hy)
  let scaled := Polynomial.C (b : ℂ)⁻¹ * p
  have hdeg : 2 ≤ scaled.natDegree := by
    simpa only [scaled, Polynomial.natDegree_C_mul (inv_ne_zero hbC)] using hd
  have hscaled : ∀ y ∈ Metric.ball (0 : ℂ) (R / b), scaled.eval (g ((b : ℂ) * y)) = y := by
    intro y hy
    change (Polynomial.C (b : ℂ)⁻¹ * p).eval _ = y
    rw [Polynomial.eval_mul, Polynomial.eval_C, hinv _ (hmap hy), ← mul_assoc,
      inv_mul_cancel₀ hbC, one_mul]
  obtain ⟨c, hc, hval⟩ := DSRM.exists_critical_value_gt scaled hdeg ((one_lt_div hb).2 hbR)
    (fun y => g ((b : ℂ) * y)) (hg.comp (continuous_const.mul continuous_id).continuousOn hmap) hscaled
  change (Polynomial.derivative (Polynomial.C (b : ℂ)⁻¹ * p)).eval c = 0 at hc
  rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
    Polynomial.eval_mul, Polynomial.eval_C] at hc
  refine ⟨c, (mul_eq_zero.mp hc).resolve_left (inv_ne_zero hbC), ?_⟩
  change 1 < ‖(Polynomial.C (b : ℂ)⁻¹ * p).eval c‖ at hval
  rw [Polynomial.eval_mul, Polynomial.eval_C, norm_mul, norm_inv, hnorm] at hval
  have hdiv : 1 < ‖p.eval c‖ / b := by simpa only [div_eq_inv_mul] using hval
  simpa only [one_mul] using (lt_div_iff₀ hb).mp hdiv

open DSRM in
theorem thirdAnnulus (r_a δ η : ℝ) (d₀ : ℕ) (h1 : 0 < r_a) (h2 : r_a < 1)
    (h3 : 0 < δ) (h4 : r_a * (1 + δ) < 1) (_hη : 0 < η) (hηδ : η < δ)
    (h5 : 3 ≤ d₀) (hW : Wmax r_a δ < (d₀ : ℝ))
    (hI : Wmax r_a δ * Iint r_a δ d₀ ≤ η) (n : ℕ) (z : Fin n → ℂ) (hd : d₀ ≤ n + 1)
    (hz : ∀ j, 1 ≤ ‖z j‖ ∧ ‖z j‖ ≤ 1 + δ - η) (ha : ‖alpha n z‖ ≤ r_a) :
    ∃ k : Fin n, 1 ≤ ((n + 1 : ℕ) : ℝ) * ‖(PP n z).eval (z k) / z k‖ := by
  classical
  let R : ℝ := 1 + δ - η
  have hR : 0 < R := by dsimp only [R]; linarith
  have hzlo (j : Fin n) : 1 ≤ ‖z j‖ := (hz j).1
  have hz0 (j : Fin n) : z j ≠ 0 := by
    intro h
    have hj := hzlo j
    norm_num [h] at hj
  have hmodel (y : ℂ) (hy : ‖y‖ ≤ 1 + δ) : ‖alpha n z * y‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_mul ha hy (norm_nonneg _) h1.le).trans_lt h4
  have hboundary (y : ℂ) (hy : ‖y‖ = 1 + δ) : R ≤ ‖(Qp n z).eval (g0 (alpha n z) y)‖ := by
    have herror := main_perturbation r_a δ d₀ h1 h2 h3 h4 h5 hW n z hd hzlo ha y hy.le
    have htriangle := norm_sub_norm_le y ((Qp n z).eval (g0 (alpha n z) y))
    rw [norm_sub_rev] at htriangle
    dsimp only [R]
    linarith
  obtain ⟨G, hGan, _, hG⟩ := inverse_branch
    (F := fun y => (Qp n z).eval (g0 (alpha n z) y)) (R := 1 + δ) (r1 := R) (by linarith)
    (fun y hy => F_analyticAt n z (hmodel y (mem_closedBall_zero_iff.mp hy)))
    (fun y hy => F_deriv_ne_zero r_a δ d₀ h1 h3 h4 h5 hW n z hd hzlo ha y
      (mem_closedBall_zero_iff.mp hy)) (by simp [g0_zero, Qp_eval, PP_eval_zero]) hR hboundary
  let g : ℂ → ℂ := fun y => g0 (alpha n z) (G y)
  have hg : ContinuousOn g (Metric.ball 0 R) := fun y hy =>
    ((g0_analyticAt (hmodel _ (hG y hy).1.le)).comp (hGan y hy)).continuousAt.continuousWithinAt
  have hinv (y : ℂ) (hy : y ∈ Metric.ball (0 : ℂ) R) : (Qp n z).eval (g y) = y := (hG y hy).2
  let A : Fin n → ℝ := fun j => ((n + 1 : ℕ) : ℝ) * ‖(PP n z).eval (z j)‖
  obtain ⟨j, _, hmax⟩ := Finset.exists_max_image Finset.univ A
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  refine ⟨j, ?_⟩
  rw [norm_div, ← mul_div_assoc, le_div_iff₀ (norm_pos_iff.mpr (hz0 j)), one_mul]
  change ‖z j‖ ≤ A j
  by_contra! hsmall
  obtain ⟨b, hab, hbR⟩ := exists_between (hsmall.trans_le (hz j).2)
  have hA : 0 ≤ A j := by dsimp only [A]; positivity
  have hdeg : 2 ≤ (Qp n z).natDegree := by rw [Qp_natDegree n z hz0]; omega
  obtain ⟨c, hc, hval⟩ := annulus_critical_value (Qp n z) hdeg (hA.trans_lt hab) hbR g hg hinv
  obtain ⟨k, rfl⟩ := Qp_crit n z hz0 c hc
  have hd0 : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [Qp_eval, mul_div_cancel_left₀ _ hd0, norm_mul, Complex.norm_natCast] at hval
  exact (not_lt_of_ge (hmax k (Finset.mem_univ k))) (hab.trans hval)

end ThirdSmale

theorem Conjectures.Goldbach.DualsmaleOuterRescalingAndTwoScaleSplitting : ((∀ (n r : ℕ) (ξ : Fin r → ℂ) (η : Fin (n - r) → ℂ), 1 ≤ r → r < n → (∀ i : Fin r, ξ i ≠ 0) → (∀ j : Fin (n - r), η j ≠ 0) → let v_inner : ℝ → Fin r → ℂ := fun ε i => ((n + 1 : ℕ) : ℂ) * intervalIntegral (fun t : ℝ => (Finset.prod Finset.univ (fun i' : Fin r => (1 : ℂ) - (t : ℂ) * (ξ i / ξ i'))) * (Finset.prod Finset.univ (fun j : Fin (n - r) => (1 : ℂ) - (t : ℂ) * ((ε : ℂ) * ξ i / η j)))) 0 1 MeasureTheory.volume; let v_sub : Fin r → ℂ := fun i => ((r + 1 : ℕ) : ℂ) * intervalIntegral (fun t : ℝ => Finset.prod Finset.univ (fun i' : Fin r => (1 : ℂ) - (t : ℂ) * (ξ i / ξ i'))) 0 1 MeasureTheory.volume; let v_outer : ℝ → Fin (n - r) → ℂ := fun ε j => ((n + 1 : ℕ) : ℂ) * intervalIntegral (fun t : ℝ => (Finset.prod Finset.univ (fun i : Fin r => (1 : ℂ) - (t : ℂ) * (η j / ((ε : ℂ) * ξ i)))) * (Finset.prod Finset.univ (fun j' : Fin (n - r) => (1 : ℂ) - (t : ℂ) * (η j / η j')))) 0 1 MeasureTheory.volume; (∀ i : Fin r, Filter.Tendsto (fun ε : ℝ => v_inner ε i) (nhdsWithin 0 (Set.Ioi 0)) (nhds (((n + 1 : ℕ) : ℂ) / ((r + 1 : ℕ) : ℂ) * v_sub i))) ∧ (∃ j₀ : Fin (n - r), Filter.Tendsto (fun ε : ℝ => ‖v_outer ε j₀‖) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop)) ∧ (∀ (n : ℕ) (ζ₁ ζ₂ : ℂ), 2 ≤ n → ζ₁ ≠ 0 → ζ₂ ≠ 0 → let P' : Polynomial ℂ := ((1 : Polynomial ℂ) - Polynomial.C ζ₁⁻¹ * Polynomial.X) * ((1 : Polynomial ℂ) - Polynomial.C ζ₂⁻¹ * Polynomial.X) ^ (n - 1); let P : Polynomial ℂ := Finset.sum (Finset.range (n + 1)) (fun m => Polynomial.C (P'.coeff m / ((m + 1 : ℕ) : ℂ)) * Polynomial.X ^ (m + 1)); let v₁ : ℂ := ((n + 1 : ℕ) : ℂ) * P.eval ζ₁ / ζ₁; let v₂ : ℂ := ((n + 1 : ℕ) : ℂ) * P.eval ζ₂ / ζ₂; 1 ≤ max v₁.re v₂.re) ∧ (∀ (r_a δ η : ℝ) (d₀ : ℕ), 0 < r_a → r_a < 1 → 0 < δ → r_a * (1 + δ) < 1 → 0 < η → η < δ → 3 ≤ d₀ → let ρ : ℝ := r_a * (1 + δ); let W_max : ℝ := (1 + δ) * (-Real.log (1 - ρ)) / ρ; let ε_d₀ : ℝ → ℝ := fun x => ((d₀ - 1 : ℕ) : ℝ) * (-Real.log (1 - x / (d₀ : ℝ)) - x / (d₀ : ℝ)); W_max < (d₀ : ℝ) → W_max * intervalIntegral (fun t : ℝ => (1 + ρ) ^ t * (Real.exp (ε_d₀ (t * W_max)) - 1)) 0 1 MeasureTheory.volume ≤ η → ∀ (n : ℕ) (ζ : Fin n → ℂ), d₀ ≤ n + 1 → (∀ j : Fin n, 1 ≤ ‖ζ j‖ ∧ ‖ζ j‖ ≤ 1 + δ - η) → ‖((n + 1 : ℕ) : ℂ)⁻¹ * Finset.sum Finset.univ (fun j : Fin n => (ζ j)⁻¹)‖ ≤ r_a → let P' : Polynomial ℂ := Finset.prod Finset.univ (fun j : Fin n => (1 : Polynomial ℂ) - Polynomial.C (ζ j)⁻¹ * Polynomial.X); let P : Polynomial ℂ := Finset.sum (Finset.range (n + 1)) (fun m => Polynomial.C (P'.coeff m / ((m + 1 : ℕ) : ℂ)) * Polynomial.X ^ (m + 1)); ∃ k : Fin n, 1 ≤ ((n + 1 : ℕ) : ℝ) * ‖P.eval (ζ k) / ζ k‖)) := by
  exact ⟨GoldbachTwoScale.splitWith thirdOuterNonzero, thirdClusters, ThirdSmale.thirdAnnulus⟩
