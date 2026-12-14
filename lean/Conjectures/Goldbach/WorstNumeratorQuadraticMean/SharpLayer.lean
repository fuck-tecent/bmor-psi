import Conjectures.Goldbach.WorstNumeratorQuadraticMean.SharpGrid
import Conjectures.Goldbach.WorstNumeratorQuadraticMean.Target
import Conjectures.Goldbach.WorstNumeratorQuadraticMean.Orbit

/-! The actual prime-denominator high set satisfies the folded grid bounds.
The denominator being tested by the grid need not be prime or reduced. -/

namespace Worst23.Target

open Finset AddCircle ArithmeticFunction GoldbachDensity GoldbachDensityCircle WnqmKcDeviation
open WnqmGoldbach19 WnqmGoldbach19.Sample Filter

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {q r N : ℕ} {x y : (AddCircle (1:ℝ))} {Q : Finset ℕ} {θ : ℕ → (AddCircle (1:ℝ))} {V : ℝ}

theorem order_gap (hq : 0 < q) (hr : 0 < r) (hx : addOrderOf x = q)
    (hy : addOrderOf y = r) (hne : x ≠ y) : 1 ≤ (q:ℝ)*r*‖x-y‖ := by
  have h : addOrderOf (x-y) ∣ q*r := by
    rw [addOrderOf_dvd_iff_nsmul_eq_zero,smul_sub,sub_eq_zero]
    have hh : q • x = 0 := hx ▸ addOrderOf_nsmul_eq_zero x
    have hh' : r • y = 0 := hy ▸ addOrderOf_nsmul_eq_zero y
    rw [mul_smul,mul_smul,hh',smul_zero,smul_comm,hh,smul_zero]
  have hp := Nat.mul_pos hq hr
  have ht := AddCircle.le_add_order_smul_norm_of_isOfFinAddOrder
    (addOrderOf_pos_iff.mp (Nat.pos_of_dvd_of_pos h hp)) (sub_ne_zero.mpr hne)
  rw [nsmul_eq_mul] at ht
  rw [← Nat.cast_mul]
  exact ht.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_dvd hp h)) (norm_nonneg _))

theorem Layer.band (h : Layer N Q θ V) {i : ℕ} (hi : i ∈ Q) :
    0 < i ∧ Real.sqrt N / 2 ≤ (i:ℝ) ∧ (i:ℝ) ≤ Real.sqrt N := by
  obtain ⟨hm, hp, he⟩ := mem_filter.mp (h.subset hi)
  refine ⟨hp.pos, ?_, (Nat.cast_le.mpr (mem_Icc.mp hm).2).trans Real.nat_sqrt_le_real_sqrt⟩
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2), Real.sqrt_le_iff]
  exact ⟨by positivity, (show (N:ℝ) ≤ 4*(i:ℝ)^2 by exact_mod_cast he).trans_eq (by ring)⟩

theorem Layer.separated (h : Layer N Q θ V) (hn : 0 < N) :
    ∀ i ∈ Q, ∀ j ∈ Q, i ≠ j → 1/(N:ℝ) ≤ dist (θ i) (θ j) := by
  intro i hi j hj hij
  obtain ⟨hip,_,hib⟩ := h.band hi
  obtain ⟨hjp,_,hjb⟩ := h.band hj
  have hne : θ i ≠ θ j := fun he => hij ((h.order hi).symm.trans
    ((congrArg addOrderOf he).trans (h.order hj)))
  rw [dist_eq_norm,div_le_iff₀' (by positivity)]
  apply (order_gap hip hjp (h.order hi) (h.order hj) hne).trans
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul hib hjb (by positivity) (by positivity)).trans_eq
      (Real.mul_self_sqrt (by positivity))) (norm_nonneg _)

noncomputable def unitSum (N : ℕ) (v : (AddCircle (1:ℝ))) := ∑ n ∈ Ico 1 N, fourier (n:ℤ) v

theorem geometric (v : (AddCircle (1:ℝ))) (N : ℕ) (hn : 0 < N) :
    ‖unitSum N v‖ ≤ N ∧ ‖unitSum N v‖ * ‖v‖ ≤ 1 := by
  have he (n : ℕ) : fourier (n:ℤ) v = (fourier 1 v)^n := by
    rw [fourier_apply,fourier_one,natCast_zsmul,toCircle_nsmul,Circle.coe_pow]
  have hf : ‖fourier 1 v‖ = 1 := by rw [fourier_one,Circle.norm_coe]
  unfold unitSum
  simp_rw [he]
  constructor
  · apply (norm_sum_le _ _).trans
    simp only [norm_pow,hf,one_pow,sum_const,nsmul_eq_mul,mul_one,Nat.card_Ico]
    exact_mod_cast Nat.sub_le N 1
  · have hg : 4*‖v‖ ≤ ‖fourier 1 v - 1‖ := by
      have hh : |Additive.offset v| ≤ 1/2 := ArcChoice.coordinate_half _ _
      simpa only [Additive.offset_norm,Additive.offset_coe] using ExtendedModel.chord hh
    have ha : ‖∑ n ∈ Ico 1 N, (fourier 1 v)^n‖ * ‖fourier 1 v - 1‖ ≤ 2 := by
      rw [← norm_mul,geom_sum_Ico_mul _ hn]
      apply (norm_sub_le _ _).trans
      norm_num [norm_pow]
    linarith only [ha,mul_le_mul_of_nonneg_left hg
      (norm_nonneg (∑ n ∈ Ico 1 N, (fourier 1 v)^n))]

theorem hard_split (hn : 0 < N) (q a : ℕ) [NeZero q] (x : (AddCircle (1:ℝ))) :
    let v := x - (((a:ℝ)/q:ℝ) : (AddCircle (1:ℝ)))
    Sharp.sharp q a v (N-1) = S N x - ramanujanCoeff q a * unitSum N v := by
  intro v
  have hx : v + (((a:ℝ)/q:ℝ) : (AddCircle (1:ℝ))) = x := sub_add_cancel ..
  have hr : range N = insert 0 (Ico 1 N) := by
    ext k
    simp only [mem_range,mem_insert,mem_Ico]
    omega
  simp only [Sharp.sharp,Nat.sub_add_cancel hn,hx,S,hr,sum_insert (show 0 ∉ Ico 1 N by simp),
    ite_true,ArithmeticFunction.map_zero,Complex.ofReal_zero,zero_mul,zero_add,unitSum]
  rw [mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun j hj => ite_eq_right (Nat.ne_of_gt (mem_Ico.mp hj).1)

theorem Layer.unit_bound (h : Layer N Q θ V) (hn : 0 < N) {i : ℕ} (hi : i ∈ Q)
    (hr : 0 < r) (hy : addOrderOf y = r) :
    ‖unitSum N (θ i - y)‖ ≤ 2 * Real.sqrt N * r := by
  obtain ⟨hip,hlo,hhi⟩ := h.band hi
  obtain ⟨hu,hv⟩ := geometric (θ i - y) N hn
  by_cases he : θ i = y
  · have hir := (h.order hi).symm.trans ((congrArg addOrderOf he).trans hy)
    rw [← hir]
    apply hu.trans
    nlinarith only [Real.sq_sqrt (Nat.cast_nonneg N),
      mul_le_mul_of_nonneg_left hlo (Real.sqrt_nonneg (N:ℝ))]
  · have hg := order_gap hip hr (h.order hi) hy he
    apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr (sub_ne_zero.mpr he))
    apply hv.trans
    apply hg.trans
    gcongr
    linarith only [hhi,Real.sqrt_nonneg N]

theorem Layer.main_bound (h : Layer N Q θ V) (hn : 0 < N) {i : ℕ} (hi : i ∈ Q)
    (q a : ℕ) [NeZero q] (ha : a < q) {D : ℝ}
    (hrat : ∀ r : ℕ, 0 < r → r ≤ q → (r:ℝ)/r.totient ≤ D) :
    ‖ramanujanCoeff q a * unitSum N (θ i - (((a:ℝ)/q:ℝ) : (AddCircle (1:ℝ))))‖ ≤ 2 * Real.sqrt N * D := by
  obtain ⟨r,b,hr,hrq,_,hc,he,hg⟩ := Additive.reduce_phase q a ha
  have ht : addOrderOf ((((b:ℝ)/r:ℝ) : (AddCircle (1:ℝ)))) = r := by
    simpa only [mul_one] using AddCircle.addOrderOf_div_of_gcd_eq_one (p:=(1:ℝ)) hr hc.gcd_eq_one
  have hf : 0 < (r.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hr
  rw [norm_mul, ramanujanCoeff,hg,norm_div,Complex.norm_natCast,he]
  calc
    _ ≤ (1 / (r.totient:ℝ)) * (2 * Real.sqrt N * r) := mul_le_mul
        (div_le_div_of_nonneg_right (norm_moebius_le _) hf.le) (h.unit_bound hn hi hr ht)
        (norm_nonneg _) (by positivity)
    _ = 2 * Real.sqrt N * ((r:ℝ)/r.totient) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hrat _ hr hrq) (by positivity)


theorem threshold : ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∀ (Q : Finset ℕ) (θ : ℕ → (AddCircle (1:ℝ))) (V : ℝ), Layer N Q θ V →
    ∀ (q : ℕ) [NeZero q], (q:ℝ) ≤ 4*N → ∀ a < q, ∀ i ∈ Q,
      V/2 ≤ ‖Sharp.sharp q a (θ i - (((a:ℝ)/q:ℝ) : (AddCircle (1:ℝ)))) (N-1)‖ := by
  obtain ⟨C,hC,hc⟩ := totient_ratio_bound (show (0:ℝ) < 1/8 by norm_num)
  have ht := (tendsto_rpow_atTop (show (0:ℝ) < 1/12 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨N₀,hN⟩ := eventually_atTop.mp (ht.eventually
    (eventually_ge_atTop (4*C*(4:ℝ)^(1/8:ℝ))))
  refine ⟨max 1 N₀,?_⟩
  intro N hn Q θ V h q hq hq' a ha i hi
  have hn' : 0 < (N:ℝ) := Nat.cast_pos.mpr (by omega)
  have hr (r : ℕ) (hr : 0 < r) (hrq : r ≤ q) : (r:ℝ)/r.totient ≤ C*(4*N:ℝ)^(1/8:ℝ) := by
    exact (hc r hr).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) ((Nat.cast_le.mpr hrq).trans hq') (by norm_num)) hC.le)
  have hm : 2 * (2 * Real.sqrt N * (C*(4*N:ℝ)^(1/8:ℝ))) ≤ V := by
    have hh : 4*C*(4:ℝ)^(1/8:ℝ) ≤ (N:ℝ)^(1/12:ℝ) := hN N (by omega)
    apply le_trans _ h.threshold
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) hn'.le, Real.sqrt_eq_rpow,
      show (17/24:ℝ) = (1/12+1/2)+1/8 by norm_num,Real.rpow_add hn', Real.rpow_add hn']
    apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh
      (by positivity : 0 ≤ (N:ℝ)^(1/2:ℝ))) (by positivity))
    exact le_of_eq (by ring)
  rw [hard_split (by omega : 0 < N)]
  have hu := h.main_bound (by omega) hi q a ha hr
  have hl := norm_sub_norm_le (S N (θ i)) (ramanujanCoeff q a *
    unitSum N (θ i - (((a:ℝ)/q:ℝ) : (AddCircle (1:ℝ)))))
  linarith only [hm,hu,hl,h.lower i hi]

/-- The exact additive grid input at the high levels of the platform problem. -/
theorem folded_layers (hg : DirichletGRH) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∀ (Q : Finset ℕ) (θ : ℕ → (AddCircle (1:ℝ))) (V : ℝ), Layer N Q θ V →
    Orbit.Folded Q θ (Real.sqrt N) (C * Real.sqrt N ^ 3 * Real.log (12*N)^5 / V^2) := by
  obtain ⟨A,hA,ha⟩ := Sharp.folded hg
  obtain ⟨N₀,hN⟩ := threshold
  refine ⟨128*A,by positivity,max 1 N₀,?_⟩
  intro N hn Q θ V h q T hq hqN hT
  have hn0 : 0 < N := by omega
  have hn' : 1 ≤ (N:ℝ) := by exact_mod_cast hn0
  have hv : 0 < V := lt_of_lt_of_le (by positivity) h.threshold
  have hs := Real.sq_sqrt (Nat.cast_nonneg N)
  rw [hs] at hqN
  let _ : NeZero q := ⟨hq.ne'⟩
  have hu := ha q (4*N) T (V/2) (by linarith) hqN hT (by positivity) Q θ (fun _ => N-1)
    (fun j _ => (Nat.cast_le.mpr (Nat.sub_le N 1)).trans (by linarith))
    (fun i hi j hj he => (one_div_le_one_div_of_le (by positivity : 0 < (N:ℝ))
      (by linarith : (N:ℝ) ≤ 4*N)).trans (h.separated hn0 i hi j hj he))
    (hN N (by omega) Q θ V h q hqN)
  rw [show (3:ℝ)*(4*N) = 12*N by ring] at hu
  have hlog : 0 ≤ Real.log (12*N) := Real.log_nonneg (by linarith)
  rw [hs, div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  rw [show Real.sqrt N ^ 3 = (N:ℝ) * Real.sqrt N by rw [pow_succ,hs]]
  have he : 128*A*((N:ℝ)*Real.sqrt N)*Real.log (12*N)^5 * Real.sqrt N * (T+q/(N:ℝ)) =
      128*A*N*Real.log (12*N)^5 * (N*T+q) := by
    have hp : (N:ℝ) ≠ 0 := by positivity
    rw [show T+q/(N:ℝ) = (N*T+q)/N by field_simp]
    field_simp
    ring_nf
    rw [hs]
  rw [he]
  linarith only [hu,show 0 ≤ A * N * q * Real.log (12*N)^5 by positivity]

theorem platform_folded :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∀ (Q : Finset ℕ) (θ : ℕ → (AddCircle (1:ℝ))) (V : ℝ), Layer N Q θ V →
    Orbit.Folded Q θ (Real.sqrt N) (C * Real.sqrt N ^ 3 * Real.log (12*N)^5 / V^2) :=
  folded_layers LFunction_eq_zero_re_of_isPrimitive


end Worst23.Target
