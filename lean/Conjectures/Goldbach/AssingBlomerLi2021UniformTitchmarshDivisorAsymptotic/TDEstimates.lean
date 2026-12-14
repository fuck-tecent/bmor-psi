import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.TDSums
import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APGrowth
import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APEndLimit
import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APMeshJoin
import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APLowPrefix

section
noncomputable section
open Finset Filter
open scoped Classical
namespace TDiv

private theorem finite_approx (K W : ℝ) (hK : 0 < K)
    (hi : ∀ T d : ℕ, 1 ≤ T → 1 ≤ d →
      |inner T d - approx T d| ≤ K * (T : ℝ) ^ (0.9 : ℝ) * Real.sqrt d)
    (hw : ∀ m P : ℕ, 1 ≤ m →
      ∑ S ∈ (primes P).powerset, |wt m S| * Real.sqrt (key S) ≤ W * (m.divisors.card : ℝ))
    (T m P : ℕ) (hm : 1 ≤ m) (ht : m ≤ T) (hp : T ≤ P) :
    |main T m - mp (cf P) (bf P) m T| ≤
      K * (T : ℝ) ^ (0.9 : ℝ) * (W * m.divisors.card) := by
  rw [swap wt_coeff T m P hm ((Nat.sqrt_le_self T).trans hp),
    ← expand_approx T m P hm (ht.trans hp), ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hw m P hm) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun S hS => ?_
  have hd : 0 < key S := prod_pos fun x hx =>
    (mem_filter.mp (mem_powerset.mp hS hx)).2.pos
  rw [← mul_sub, abs_mul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hi T (key S) (hm.trans ht) hd) (abs_nonneg _)

theorem main_est (C β : ℝ) (hc : Tendsto cf atTop (nhds C))
    (hb : Tendsto bf atTop (nhds β)) :
    PBound (fun _ T m => main T m - mp C β m T) := by
  obtain ⟨K, hK, hi⟩ := inner_est
  obtain ⟨W, hW, hw⟩ := abs_moment
  have hg : Tendsto (fun T : ℕ => (T : ℝ) ^ (0.0499999999 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.0499999999)).comp tendsto_natCast_atTop_atTop
  filter_upwards [TDAP.tau_at 1, hg.eventually (eventually_ge_atTop (K*W))] with T hdiv hlarge
  intro b m hv
  have hT : (0 : ℝ) < T := by exact_mod_cast (show 0 < T from hv.1.trans hv.2.1)
  have hlim : Tendsto (fun P => mp (cf P) (bf P) m T) atTop (nhds (mp C β m T)) := by
    unfold mp coeff eta
    exact (hc.mul tendsto_const_nhds).mul
      (tendsto_const_nhds.add ((hb.add tendsto_const_nhds).mul tendsto_const_nhds))
  refine le_trans (b := K * (T : ℝ) ^ (0.9 : ℝ) * (W * m.divisors.card)) (le_of_tendsto ((tendsto_const_nhds (x := main T m)).sub hlim).abs ?_) ?_
  · filter_upwards [eventually_ge_atTop T] with P hp
    exact finite_approx K W hK hi hw T m P hv.1 hv.2.1 hp
  · have hd := hdiv m (by simpa using hv.2.1)
    change K * W ≤ (T : ℝ) ^ (0.0499999999 : ℝ) at hlarge
    calc
      _ ≤ K * (T : ℝ) ^ (0.9 : ℝ) * (W * TDAP.L T) := by gcongr
      _ = (K * W) * ((T : ℝ) ^ (0.9 : ℝ) * TDAP.L T) := by ring
      _ ≤ (T : ℝ) ^ (0.0499999999 : ℝ) * ((T : ℝ) ^ (0.9 : ℝ) * TDAP.L T) :=
        mul_le_mul_of_nonneg_right hlarge (by unfold TDAP.L; positivity)
      _ = (T : ℝ) ^ (0.95 : ℝ) := by
        unfold TDAP.L
        rw [← Real.rpow_add hT, ← Real.rpow_add hT]
        norm_num

end TDiv
end
end

section
/-! Subtract two intervals sharing the same large right endpoint, so the moving
residue and all moduli are in range for both applications of the TDAP estimate. -/

noncomputable section
open Finset Filter
open scoped Classical
namespace TDiv

private theorem delta_split {l r U : ℕ} (hl : l ≤ r) (hr : r ≤ U) (m q : ℕ) :
    delta m q l r = delta m q l U - delta m q r U := by
  simp only [delta, prog, mass, sum_filter]
  rw [← sum_Ioc_consecutive _ hl hr, ← sum_Ioc_consecutive _ hl hr]
  ring

private theorem rect_cost {C A : ℝ} (hC : 0 < C) (hA : 0 < A) {T U : ℕ}
    (hT : 4 ≤ T) (hTU : T ≤ U) (hU : U ≤ 2*T) :
    C * U / (Real.log U)^A ≤ 2 * C * cost T A := by
  have ht : 1 < (T:ℝ) := by exact_mod_cast (show 1 < T by omega)
  have ht' : 0 < Real.log T := Real.log_pos ht
  have hl : Real.log T ≤ Real.log U :=
    Real.log_le_log (zero_lt_one.trans ht) (by exact_mod_cast hTU)
  rw [cost, ← mul_div_assoc, mul_comm 2 C, mul_assoc]
  exact div_le_div₀ (by positivity)
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hU) hC.le)
    (by positivity) (Real.rpow_le_rpow ht'.le hl hA.le)

theorem rect_bound : RectBound := by
  intro A hA
  obtain ⟨δ,hδ,_,habl⟩ :=
    TDAP.settle TDAP.Mesh.projected_bound
  obtain ⟨C,hC,h⟩ := habl A hA
  refine ⟨4*C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 4] with T hT
  intro b m hm u v l r hu huv hv hl hr
  let U := topN b T m
  have hm₁ := hm.1
  have hm₂ := hm.2.1
  have hupp : T ≤ U ∧ U ≤ 2*T := by
    cases b
    · simp only [U, topN, Bool.false_eq_true, ↓reduceIte]
      omega
    · simp only [U, topN, ↓reduceIte]
      have := hm.2.2 rfl
      omega
  have hU : 4 ≤ (U:ℝ) := by exact_mod_cast hT.trans hupp.1
  have hone : 1 ≤ (U:ℝ) := by linarith
  have hmod : (v:ℝ) ≤ (U:ℝ)^((1:ℝ)/2 + δ) := by
    calc
      _ ≤ (T.sqrt:ℝ) := by exact_mod_cast hv
      _ ≤ Real.sqrt T := Real.nat_sqrt_le_real_sqrt
      _ ≤ Real.sqrt U := Real.sqrt_le_sqrt (by exact_mod_cast hupp.1)
      _ ≤ _ := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le hone (le_add_of_nonneg_right hδ.le)
  have hres : ((m:ℤ).natAbs:ℝ) ≤ (U:ℝ)^(1+δ) := by
    rw [Int.natAbs_natCast]
    apply le_trans (b := (U:ℝ)) (by exact_mod_cast hm₂.trans hupp.1)
    exact Real.self_le_rpow_of_one_le hone (le_add_of_nonneg_right hδ.le)
  have ht (y : ℕ) (hy : y ≤ U) :
      |∑ q ∈ (Icc u v).filter (fun q => q.Coprime m), delta m q y U| ≤
        2 * C * cost T A := by
    apply le_trans _ (rect_cost hC hA hT hupp.1 hupp.2)
    rcases hy.eq_or_lt with rfl | hy'
    · simp only [delta, prog, mass, Ioc_self, filter_empty, sum_empty, mul_zero,
        sub_self, sum_const_zero, abs_zero]
      have hlog : 0 < Real.log U := Real.log_pos (by linarith)
      positivity
    have hh := h U y u v m 1 1 hU (by positivity) (by exact_mod_cast hy')
      (by exact_mod_cast hu) (by exact_mod_cast huv) hmod (by omega) hres le_rfl
      (by simpa using Real.one_le_rpow hone hδ.le) (by decide)
    have hf : (Icc u v).filter (fun q => 1 ≤ q ∧ q.Coprime m) =
        (Icc u v).filter (fun q => q.Coprime m) := by
      refine filter_congr fun q hq => ?_
      exact and_iff_right (hu.trans (mem_Icc.mp hq).1)
    have same (x y : ℤ) (z : ℝ) :
        @ite ℝ (x ∣ y) (Classical.propDecidable _) z 0 = (if x ∣ y then z else 0) :=
      congrArg (fun d => @ite ℝ (x ∣ y) d z 0) (Subsingleton.elim _ _)
    have same' (x y : ℕ) (z : ℝ) :
        @ite ℝ (x.Coprime y) (Classical.propDecidable _) z 0 =
          (if x.Coprime y then z else 0) :=
      congrArg (fun d => @ite ℝ (x.Coprime y) d z 0) (Subsingleton.elim _ _)
    simpa only [Nat.floor_natCast, Nat.mod_one, Int.natAbs_natCast, and_true, hf,
      delta, prog, mass, sum_filter, same, same'] using hh
  simp_rw [delta_split hl (show r ≤ U from hr) m]
  rw [sum_sub_distrib]
  exact (abs_sub ..).trans ((add_le_add (ht l (hl.trans hr)) (ht r hr)).trans (by ring_nf; exact le_rfl))

end TDiv
end
end

section
/-!
The divisor-one specialization of TDAP.Low.prefix_bound includes the coprimality
condition at q. Both the main term and the error have a factor 1 / φ(q),
so cancellation gives a uniform bound for the unnormalised mass.
-/

namespace TDiv

open Finset Filter ArithmeticFunction
open scoped Classical

private theorem initial :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x q u : ℕ, 4 ≤ x → u ≤ x → 1 ≤ q → q ≤ x →
      |(∑ t ∈ range (u + 1) with t.Coprime q, vonMangoldt t) - (u : ℝ)| ≤
        C * Real.sqrt x * (Real.log x)^2 := by
  obtain ⟨C, hC, h⟩ := TDAP.Low.prefix_bound
  refine ⟨C, hC, ?_⟩
  intro x q u hx hu hq hqx
  have he : (∑ t ∈ range (u + 1), vonMangoldt t * TDAP.atom 1 q 1 t) =
      (∑ t ∈ range (u + 1) with t.Coprime q, vonMangoldt t) / (q.totient : ℝ) := by
    rw [sum_filter, sum_div]
    refine sum_congr rfl fun t _ => ?_
    by_cases ht : t.Coprime q <;> simp [TDAP.atom, TDAP.hit, ht, div_eq_mul_inv]
  have ht : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hh := h (a := 1) (v := 1) hx hu hq hqx le_rfl (one_dvd _) (by simp)
  rw [he, ← sub_div, abs_div, abs_of_pos ht, Nat.totient_one, Nat.cast_one,
    one_div, ← div_eq_inv_mul] at hh
  exact (div_le_div_iff_of_pos_right ht).mp hh

private theorem mass_diff (q l u : ℕ) (h : l ≤ u) :
    mass q l u = (∑ t ∈ range (u + 1) with t.Coprime q, vonMangoldt t) -
      ∑ t ∈ range (l + 1) with t.Coprime q, vonMangoldt t := by
  have hs : range (l+1) ⊆ range (u+1) := range_mono (by omega)
  have he : Ioc l u = range (u+1) \ range (l+1) := by
    ext t
    simp only [mem_Ioc, Finset.mem_sdiff, mem_range]
    omega
  rw [mass, he, sum_filter, sum_filter, sum_filter, sum_sdiff_eq_sub hs]

private theorem price (C : ℝ) (hC : 1 ≤ C) :
    ∀ᶠ T : ℕ in atTop, 2 * (C * Real.sqrt (↑(2*T:ℕ)) * (Real.log (↑(2*T:ℕ)))^2) ≤
      (T : ℝ)^(0.9 : ℝ) := by
  have hc : 0 < 16*C := by linarith
  have hlo := (isLittleO_log_rpow_rpow_atTop (2:ℝ) (by norm_num : (0:ℝ) < 0.4)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hlo.bound (show 0 < (16*C)⁻¹ from inv_pos.mpr hc),
    eventually_ge_atTop 2] with T hb ht
  have hT : (2:ℝ) ≤ T := by exact_mod_cast ht
  have hp : 0 < (T:ℝ) := by linarith
  have hp' : 0 < C := by linarith
  have hs : Real.sqrt (2*T) ≤ 2 * Real.sqrt T := by
    rw [Real.sqrt_mul (by norm_num)]
    exact mul_le_mul_of_nonneg_right (by norm_num : Real.sqrt 2 ≤ 2) (by positivity)
  have hl : Real.log (2*T) ≤ 2 * Real.log T := by
    rw [Real.log_mul (by norm_num) hp.ne']
    linarith [Real.log_le_log (by norm_num : (0:ℝ) < 2) hT]
  have hl' : 0 ≤ Real.log (2*T) := Real.log_nonneg (by linarith)
  simp only [Function.comp_apply, Real.norm_eq_abs, Real.rpow_two, abs_of_nonneg (sq_nonneg (Real.log T)),
    abs_of_nonneg (Real.rpow_nonneg hp.le _)] at hb
  push_cast
  calc
    _ ≤ 2 * (C * (2 * Real.sqrt T) * (2 * Real.log T)^2) := by gcongr
    _ = Real.sqrt T * (16 * C * (Real.log T)^2) := by ring
    _ ≤ Real.sqrt T * (T : ℝ) ^ (0.4:ℝ) :=
      mul_le_mul_of_nonneg_left ((le_inv_mul_iff₀ hc).mp hb) (by positivity)
    _ = _ := by rw [Real.sqrt_eq_rpow, ← Real.rpow_add hp]; norm_num

theorem mass_est : ∀ᶠ T : ℕ in atTop, ∀ q l u : ℕ,
    1 ≤ q → q ≤ T → l ≤ u → u ≤ 2*T →
    |mass q l u - ((u : ℝ) - l)| ≤ (T : ℝ)^(0.9 : ℝ) := by
  obtain ⟨C, hC, h⟩ := initial
  filter_upwards [price C hC, eventually_ge_atTop 2] with T hp ht
  intro q l u hq hqT hlu hu
  have hu' := h (2*T) q u (by omega) hu hq (by omega)
  have hl' := h (2*T) q l (by omega) (hlu.trans hu) hq (by omega)
  rw [mass_diff q l u hlu, sub_sub_sub_comm]
  rw [two_mul] at hp
  exact (abs_sub _ _).trans ((add_le_add hu' hl').trans hp)

end TDiv
end
