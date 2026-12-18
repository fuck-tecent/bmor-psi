import Mathlib

-- Signed patch and mixed-term budget, centered.triangle.log.saving v1 (K09-1).
-- Work with absolutely continuous primitives throughout; the step at 2 is harmless.
open Set MeasureTheory intervalIntegral
namespace SignedPatch
noncomputable section

def cut (t : ℝ) : ℝ := if t < 2 then 1 else 0
def f (g : ℝ → ℝ) (t : ℝ) := -g t - cut t
def R (g : ℝ → ℝ) (y : ℝ) := ∫ t in (1:ℝ)..y, g t

theorem cut_integrable {y : ℝ} (hy : 1 ≤ y) : IntervalIntegrable cut volume 1 y := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hy]
  change IntegrableOn ((Iio (2:ℝ)).indicator (fun _ => (1:ℝ))) (Icc 1 y) volume
  exact (continuousOn_const.integrableOn_Icc).indicator measurableSet_Iio

theorem cut_primitive {y : ℝ} (hy : 1 ≤ y) : R cut y = min (y-1) 1 := by
  unfold R
  rw [integral_of_le hy]
  change (∫ t in Ioc 1 y, (Iio (2:ℝ)).indicator (fun _ => (1:ℝ)) t) = _
  rw [setIntegral_indicator measurableSet_Iio, setIntegral_const, smul_eq_mul, mul_one]
  by_cases ht : y < 2
  · have hi : Ioc 1 y ⊆ Iio (2:ℝ) := fun _ hx => lt_of_le_of_lt hx.2 ht
    rw [inter_eq_self_of_subset_left hi, Real.volume_real_Ioc, max_eq_left (by linarith),
      min_eq_left (by linarith)]
  · have hi : Ioc 1 y ∩ Iio (2:ℝ) = Ioo 1 2 := by
      ext x
      exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,h.2.le.trans (le_of_not_gt ht)⟩,h.2⟩⟩
    rw [hi, Real.volume_real_Ioo, min_eq_right (by linarith)]
    norm_num

theorem f_primitive {g : ℝ → ℝ} {y : ℝ} (hy : 1 ≤ y) (hg : IntervalIntegrable g volume 1 y) :
    R (f g) y = -min (y-1) 1 - R g y := by
  unfold R f
  rw [intervalIntegral.integral_sub (f := fun t => -g t) hg.neg (cut_integrable hy), intervalIntegral.integral_neg]
  change -(R g y) - R cut y = _
  rw [cut_primitive hy]
  unfold R
  ring

theorem primitive_ibp {a K : ℝ} {p q H : ℝ → ℝ}
    (hp : IntervalIntegrable p volume 1 a) (hq : IntervalIntegrable q volume 1 a)
    (hH : ∀ t ∈ uIcc 1 a, H t = K - R q t) :
    (∫ x in (1:ℝ)..a, p x * H x) = R p a * H a + ∫ x in (1:ℝ)..a, R p x * q x := by
  have ap : AbsolutelyContinuousOnInterval (R p) 1 a :=
    hp.absolutelyContinuousOnInterval_intervalIntegral (c := 1) left_mem_uIcc
  have aq : AbsolutelyContinuousOnInterval (R q) 1 a :=
    hq.absolutelyContinuousOnInterval_intervalIntegral (c := 1) left_mem_uIcc
  have h1 : (∫ x in (1:ℝ)..a, R p x * deriv (R q) x) = ∫ x in (1:ℝ)..a, R p x * q x := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hq.ae_hasDerivAt_integral] with x hx hix
    exact congrArg (fun t => R p x * t)
      (hx (uIoc_subset_uIcc hix) 1 left_mem_uIcc).deriv
  have h2 : (∫ x in (1:ℝ)..a, deriv (R p) x * R q x) = ∫ x in (1:ℝ)..a, p x * R q x := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hp.ae_hasDerivAt_integral] with x hx hix
    exact congrArg (fun t => t * R q x)
      (hx (uIoc_subset_uIcc hix) 1 left_mem_uIcc).deriv
  have h3 := ap.integral_mul_deriv_eq_deriv_mul aq
  rw [h1, h2, show R p 1 = 0 by simp [R], zero_mul, sub_zero] at h3
  have he : (∫ x in (1:ℝ)..a, p x * H x) = ∫ x in (1:ℝ)..a, p x * K - p x * R q x := by
    apply intervalIntegral.integral_congr
    intro x hx
    change p x * H x = p x * K - p x * R q x
    rw [hH x hx, mul_sub]
  rw [he, intervalIntegral.integral_sub (hp.mul_const K) (hp.mul_continuousOn aq.continuousOn),
    intervalIntegral.integral_mul_const, h3, hH a right_mem_uIcc]
  unfold R
  ring

theorem subinterval {N : ℝ} {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 1 N))
    {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N) :
    IntervalIntegrable g volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  exact hg.mono (Icc_subset_Icc ha hb)

theorem reflected_ibp {a N : ℝ} {g : ℝ → ℝ} (ha : 2 ≤ a) (hn : 2*a ≤ N)
    (hg : ContinuousOn g (Icc 1 N)) :
    (∫ x in (1:ℝ)..a, f g x * R g (N-x)) =
      R (f g) a * R g (N-a) + ∫ x in (1:ℝ)..a, R (f g) x * g (N-x) := by
  have ha' : 1 ≤ a := by linarith
  have hf : IntervalIntegrable (f g) volume 1 a :=
    (subinterval hg le_rfl ha' (by linarith)).neg.sub (cut_integrable ha')
  have hq : IntervalIntegrable (fun t => g (N-t)) volume 1 a := by
    apply ContinuousOn.intervalIntegrable
    apply hg.comp' (continuousOn_const.sub (continuousOn_id' _))
    rw [uIcc_of_le ha']
    intro x hx
    obtain ⟨hl,hu⟩ := hx
    change 1 ≤ N-x ∧ N-x ≤ N
    exact ⟨by linarith, by linarith⟩
  refine primitive_ibp (H := fun x => R g (N-x)) (K := R g (N-1)) hf hq ?_
  intro x hx
  rw [uIcc_of_le ha'] at hx
  obtain ⟨hl,hu⟩ := hx
  unfold R
  rw [intervalIntegral.integral_comp_sub_left]
  exact eq_sub_of_add_eq (intervalIntegral.integral_add_adjacent_intervals
    (subinterval hg le_rfl (by linarith) (by linarith))
    (subinterval hg (by linarith) (by linarith) (by linarith)))

theorem near_budget {A C N a : ℝ} {g : ℝ → ℝ}
    (hA : 0 ≤ A) (hC : 0 < C) (hN : 16 ≤ N) (hL : 1 ≤ Real.log N)
    (hsize : a ≤ C * Real.sqrt N * Real.log N)
    (hG : ∀ y ∈ Icc 1 a, R (f g) y = -min (y-1) 1 - R g y)
    (hR : ∀ y ∈ Icc 1 N, |R g y| ≤ A * Real.sqrt (y*Real.log N))
    {y : ℝ} (hy : y ∈ Icc 1 a) (hyN : y ≤ N) :
    |R (f g) y| ≤ (1+A*Real.sqrt C) * Real.sqrt (Real.sqrt N) * Real.log N := by
  have hl : 0 ≤ Real.log N := zero_le_one.trans hL
  have hn : 0 ≤ N := by linarith
  have hs : 1 ≤ Real.sqrt (Real.sqrt N) := by
    rw [Real.one_le_sqrt, Real.one_le_sqrt]
    linarith
  have hsqrt : Real.sqrt (y*Real.log N) ≤ Real.sqrt C * Real.sqrt (Real.sqrt N) * Real.log N := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, mul_pow,
      Real.sq_sqrt hC.le, Real.sq_sqrt (Real.sqrt_nonneg _)]
    exact (mul_le_mul_of_nonneg_right (hy.2.trans hsize) hl).trans_eq (by ring)
  rw [hG y hy]
  calc
    _ ≤ |-min (y-1) 1| + |R g y| := abs_sub _ _
    _ ≤ 1 + A * (Real.sqrt C * Real.sqrt (Real.sqrt N) * Real.log N) := by
      apply add_le_add
      · rw [abs_neg, abs_of_nonneg (le_min (by linarith [hy.1]) zero_le_one)]
        exact min_le_right _ _
      · exact (hR y ⟨hy.1,hyN⟩).trans (mul_le_mul_of_nonneg_left hsqrt hA)
    _ ≤ _ := by linarith only [one_le_mul_of_one_le_of_one_le hs hL]

theorem far_budget {A N a : ℝ} {g : ℝ → ℝ}
    (hA : 0 ≤ A) (ha : 2 ≤ a) (hn : 2*a ≤ N) (hL : 1 ≤ Real.log N)
    (hR : ∀ y ∈ Icc 1 N, |R g y| ≤ A * Real.sqrt (y*Real.log N)) :
    |R g (N-a)| ≤ A * Real.sqrt N * Real.log N := by
  have hl : 0 ≤ Real.log N := zero_le_one.trans hL
  have hN : 0 ≤ N := by linarith
  rw [mul_assoc]
  refine (hR (N-a) ⟨by linarith, by linarith⟩).trans (mul_le_mul_of_nonneg_left ?_ hA)
  rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt hN]
  exact mul_le_mul (by linarith) (by nlinarith) hl hN

theorem three_quarters {N : ℝ} (hN : 0 < N) :
    Real.sqrt (Real.sqrt N) * Real.sqrt N = N ^ (3/4:ℝ) := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hN.le,
    ← Real.rpow_add hN]
  congr 1
  norm_num

theorem mixed_budget {A B C H N a : ℝ} {g : ℝ → ℝ}
    (hB : 0 ≤ B) (hH : 0 < H)
    (hN : 16 ≤ N) (hL : 1 ≤ Real.log N) (ha : 2 ≤ a)
    (hsize : a ≤ C * Real.sqrt N * Real.log N)
    (hne : ∀ x ∈ Icc 1 a, |R (f g) x| ≤ H * Real.sqrt (Real.sqrt N) * Real.log N)
    (hfa : |R g (N-a)| ≤ A * Real.sqrt N * Real.log N)
    (hb : ∀ y ∈ Icc (N-a) N, |g y| ≤ B) :
    |R (f g) a * R g (N-a) + (∫ x in (1:ℝ)..a, R (f g) x * g (N-x))| ≤
      (H^2 + H*(A+B*C)) * N ^ (3/4:ℝ) * Real.log N^2 := by
  have hpos : 0 < N := by linarith
  have hl : 0 ≤ Real.log N := zero_le_one.trans hL
  have ha' : 1 ≤ a := by linarith
  have hi : |∫ x in (1:ℝ)..a, R (f g) x * g (N-x)| ≤
      H * Real.sqrt (Real.sqrt N) * Real.log N * B * (C * Real.sqrt N * Real.log N) := by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := H * Real.sqrt (Real.sqrt N) * Real.log N * B)
      ?_).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    · rw [uIoc_of_le ha']
      intro x hx
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hne x ⟨hx.1.le,hx.2⟩)
        (hb (N-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩) (abs_nonneg _) (by positivity)
    · rw [abs_of_nonneg (by linarith)]
      linarith
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, ← three_quarters hpos]
  have ht := mul_le_mul (hne a ⟨ha',le_rfl⟩) hfa (abs_nonneg _) (by positivity)
  refine (add_le_add ht hi).trans ?_
  have hn : 0 ≤ H^2 * (Real.sqrt (Real.sqrt N) * Real.sqrt N) * Real.log N^2 := by
    positivity
  linarith only [hn]

end
end SignedPatch


open SignedPatch Set

theorem Conjectures.TriangleLogSaving.K091V2 : (
∀ A B C : ℝ, 0 ≤ A → 0 ≤ B → 0 < C → ∃ D : ℝ, 0 < D ∧
∀ (N a : ℝ) (g : ℝ → ℝ), 16 ≤ N → 2 ≤ a → 2*a ≤ N →
 a ≤ C*Real.sqrt N*Real.log N → ContinuousOn g (Set.Icc 1 N) →
 let R : ℝ → ℝ := fun y => ∫ t in (1:ℝ)..y, g t
 let f : ℝ → ℝ := fun t => -g t - (if t < 2 then 1 else 0)
 let G : ℝ → ℝ := fun y => ∫ t in (1:ℝ)..y, f t
 (∀ y ∈ Set.Icc 1 N, |R y| ≤ A*Real.sqrt (y*Real.log N)) →
 (∀ y ∈ Set.Icc (N-a) N, |g y| ≤ B) →
 let M := ∫ x in (1:ℝ)..a, f x*R (N-x)
 (∀ y ∈ Set.Icc 1 a, G y = -min (y-1) 1 - R y) ∧
 G a ^ 2 ≤ D*Real.sqrt N*Real.log N^2 ∧
 M = G a*R (N-a)+(∫ x in (1:ℝ)..a, G x*g (N-x)) ∧
 |M| ≤ D*N^(3/4:ℝ)*Real.log N^2
) := by
  intro A B C hA hB hC
  let H := 1+A*Real.sqrt C
  have hH : 0 < H := by unfold H; positivity
  refine ⟨H^2 + H*(A+B*C), by positivity, ?_⟩
  intro N a g hN ha hn hsize hg
  dsimp only
  intro hR hb
  have hl : 1 ≤ Real.log N :=
    (Real.le_log_iff_exp_le (by linarith : 0 < N)).mpr (by linarith [Real.exp_one_lt_three])
  have hG : ∀ y ∈ Icc 1 a, R (f g) y = -min (y-1) 1 - R g y := by
    intro y hy
    exact f_primitive hy.1 (subinterval hg le_rfl hy.1 (by linarith [hy.2]))
  have hne : ∀ y ∈ Icc 1 a, |R (f g) y| ≤ H * Real.sqrt (Real.sqrt N) * Real.log N :=
    fun y hy => near_budget hA hC hN hl hsize hG hR hy (by linarith [hy.2])
  have he := reflected_ibp ha hn hg
  refine ⟨hG, ?_, he, ?_⟩
  · change R (f g) a ^ 2 ≤ _
    have ht := pow_le_pow_left₀ (abs_nonneg _) (hne a ⟨by linarith, le_rfl⟩) 2
    rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _)] at ht
    exact ht.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) (Real.sqrt_nonneg _)) (sq_nonneg _))
  · change |∫ x in (1:ℝ)..a, f g x * R g (N-x)| ≤ _
    rw [he]
    exact mixed_budget hB hH hN hl ha hsize hne (far_budget hA ha hn hl hR) hb

