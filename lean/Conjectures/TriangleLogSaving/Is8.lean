import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic
noncomputable section
namespace Eighth
open MeasureTheory Set
def d : (ℕ → Bool) → ℕ → ℕ := fun P n =>
  if n = 0 then 0 else
   ((Finset.univ : Finset (Fin (n-1) → Fin (n+1))).filter (fun f =>
     (∏ i : Fin (n-1), (i.val+2)^(f i).val) = n ∧
     ∀ i, (f i).val ≠ 0 → P (i.val+2))).card
def A : (ℕ → Bool) → ℝ → ℝ := fun P x => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (d P n : ℝ)
def L : (ℕ → Bool) → ℕ → ℝ := fun P n =>
  ∑ p ∈ Finset.Icc 2 n, if P p ∧ ((Finset.Icc 1 n).filter (fun k : ℕ => p^k = n)).card > 0 then Real.log p else 0
def S : (ℕ → ℝ) → ℕ → ℝ := fun f N =>
  ∑ a ∈ Finset.Icc 1 N, (f a-1) * ∑ b ∈ Finset.Icc 1 (N-a), (f b-1)
def R : (ℕ → Bool) → ℕ → ℝ := fun P N =>
  |S (L P) N - S (fun n => ArithmeticFunction.vonMangoldt n) N| / ((N:ℝ)*Real.log N^2)
def f : (ℕ → Bool) → ℂ → ℝ → ℂ := fun P s x => ((A P x - x : ℝ):ℂ)*(x:ℂ)^(-s-1)
def F : (ℕ → Bool) → ℕ → ℂ → ℂ := fun P M s => s+s*(s-1)*
  ∫ x in Set.Ici (1:ℝ), if M = 0 ∨ x ≤ (M:ℝ) then f P s x else 0
def wind : (ℝ → ℂ) → ℤ → Prop := fun h k =>
  ∃ u : ℝ → ℂ, ContinuousOn u (Set.Icc 0 1) ∧
    (∀ t ∈ Set.Icc (0:ℝ) 1, Complex.exp (u t) = h t) ∧
    u 1 - u 0 = 2*(Real.pi:ℂ)*Complex.I*(k:ℂ)
def Z : ℂ → ℂ := fun s => if s = 1 then 1 else (s-1)*riemannZeta s
def rect (σ T t : ℝ) : ℂ :=
    let x := σ+(2-σ)*max 0 (min 1 (min (4*t) (3-4*t)))
    let y := -T+2*T*max 0 (min 1 (min (4*t-1) (4-4*t)))
    (x:ℂ)+(y:ℂ)*Complex.I
def test : (ℕ → Bool) → ℕ → ℝ → ℕ → ℕ → ℝ → ℝ → ℝ → Prop := fun P M θ D j T r b =>
  let σ := θ+(1/2-θ)/((j:ℝ)+1)
  let p : ℝ → ℂ := fun t =>
    let x := σ+(2-σ)*max 0 (min 1 (min (4*t) (3-4*t)))
    let y := -T+2*T*max 0 (min 1 (min (4*t-1) (4-4*t)))
    (x:ℂ)+(y:ℂ)*Complex.I
  let J := Set.Icc (0:ℝ) 1
  (∀ s : ℂ, σ ≤ s.re → s.re ≤ 2 → |s.im| ≤ T →
    (1/(j:ℝ) ≤ |s.re-1/2| ∨ s ∈ p '' J) → b*r ≤ ‖F P M s‖) ∧
  ∃ k h : ℤ, wind (F P M ∘ p) k ∧ wind (Z ∘ p) h ∧
    |(k:ℝ)-(h:ℝ)| ≤ (D:ℝ)*Real.log (2+(j:ℝ))
def tail : ℕ → ℝ → ℕ → ℕ → ℝ → ℝ := fun M θ C j T =>
  let u := (1/2-θ)/((j:ℝ)+1)
  (C:ℝ)*(2+T)^2*(M:ℝ)^(-u)/u
def valid : ℚ → ℕ → ℕ → (ℕ → ℚ) → (ℕ → ℚ) → Prop := fun θ C D T r =>
  0 < θ ∧ θ < 1/4 ∧ 1 ≤ C ∧ 1 ≤ D ∧
  ∀ j : ℕ, 1 ≤ j → (j:ℚ) < T j ∧ T j < (j:ℚ)+1 ∧ 0 < r j
def full := fun (P : ℕ → Bool) (θ : ℚ) (C D : ℕ) (T r : ℕ → ℚ) =>
 valid θ C D T r ∧
 (∀ x : ℝ, 1 ≤ x → |A P x-x| ≤ (C:ℝ)*x^(θ:ℝ)) ∧
 ∀ i : ℕ, 1 ≤ i → test P 0 θ D i (T i) (r i) 2
end Eighth
end

noncomputable section
namespace Eighth
open Set

theorem wind_move (g h : ℝ → ℂ) (k : ℤ)
    (cg : ContinuousOn g (Set.Icc 0 1)) (ch : ContinuousOn h (Set.Icc 0 1))
    (eg : g 0 = g 1) (eh : h 0 = h 1)
    (near : ∀ t ∈ Set.Icc (0:ℝ) 1, ‖h t - g t‖ < ‖g t‖)
    (hw : wind g k) : wind h k := by
  have ng : ∀ t ∈ Set.Icc (0:ℝ) 1, g t ≠ 0 :=
    fun t ht => norm_pos_iff.mp ((norm_nonneg _).trans_lt (near t ht))
  have hs : ∀ t ∈ Set.Icc (0:ℝ) 1, h t / g t ∈ Complex.slitPlane := by
    intro t ht
    apply Complex.ball_one_subset_slitPlane
    rw [Metric.mem_ball, dist_eq_norm, div_sub_one (ng t ht), norm_div]
    exact (div_lt_one (norm_pos_iff.mpr (ng t ht))).mpr (near t ht)
  obtain ⟨u, cu, hu, hk⟩ := hw
  refine ⟨fun t => u t + Complex.log (h t / g t), cu.add ((ch.div cg ng).clog hs), ?_, ?_⟩
  · intro t ht
    rw [Complex.exp_add, hu t ht, Complex.exp_log (Complex.slitPlane_ne_zero (hs t ht)),
      mul_div_cancel₀ _ (ng t ht)]
  · dsimp only
    rw [eh, eg, add_sub_add_right_eq_sub, hk]

theorem rect_ok (σ T : ℝ) (hs : σ ≤ 2) (ht : 0 ≤ T) :
    Continuous (rect σ T) ∧ rect σ T 0 = rect σ T 1 ∧
    ∀ t : ℝ, σ ≤ (rect σ T t).re ∧ (rect σ T t).re ≤ 2 ∧ |(rect σ T t).im| ≤ T := by
  refine ⟨?_, ?_, ?_⟩
  · unfold rect
    fun_prop
  · norm_num [rect, min_def, max_def]
  · intro t
    have clamp (z : ℝ) : 0 ≤ max 0 (min 1 z) ∧ max 0 (min 1 z) ≤ 1 :=
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    obtain ⟨hx, hx'⟩ := clamp (min (4*t) (3-4*t))
    obtain ⟨hy, hy'⟩ := clamp (min (4*t-1) (4-4*t))
    simp only [rect, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero,
      zero_add, add_zero, abs_le]
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hs) hx)
    · linarith [mul_le_mul_of_nonneg_left hx' (sub_nonneg.mpr hs)]
    · exact le_add_of_nonneg_right (mul_nonneg (by positivity) hy)
    · linarith [mul_le_mul_of_nonneg_left hy' (show 0 ≤ 2*T by positivity)]

end Eighth
end

noncomputable section
namespace Eighth
open MeasureTheory Set

theorem f_meas (P : ℕ → Bool) (s : ℂ) : Measurable (f P s) := by
  have hA : Measurable (A P) :=
    (measurable_of_countable (fun m : ℕ => ∑ n ∈ Finset.Icc 1 m, (d P n : ℝ))).comp
      (show Monotone (Nat.floor : ℝ → ℕ) from Nat.floor_mono).measurable
  unfold f
  exact (Complex.continuous_ofReal.measurable.comp (hA.sub measurable_id)).mul
    (Complex.continuous_ofReal.measurable.pow_const (-s-1))

theorem f_dom (P : ℕ → Bool) (θ : ℝ) (C : ℕ)
    (ha : ∀ x : ℝ, 1 ≤ x → |A P x-x| ≤ (C:ℝ)*x^θ)
    (u : ℝ) (s : ℂ) (hs : θ + u ≤ s.re) (x : ℝ) (hx : 1 ≤ x) :
    ‖f P s x‖ ≤ (C:ℝ) * x ^ (-u-1) := by
  have hx0 := zero_lt_one.trans_le hx
  unfold f
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_cpow_eq_rpow_re_of_pos hx0,
      Complex.sub_re, Complex.neg_re, Complex.one_re]
  refine (mul_le_mul_of_nonneg_right (ha x hx) (Real.rpow_nonneg hx0.le _)).trans ?_
  rw [mul_assoc, ← Real.rpow_add hx0]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx (by linarith)) (by positivity)

theorem pow_dom_int (C : ℕ) (u : ℝ) (hu : 0 < u) :
    Integrable (fun x : ℝ => (C:ℝ)*x^(-u-1)) (volume.restrict (Ici 1)) := by
  have hi : IntegrableOn (fun x : ℝ => x^(-u-1)) (Ici 1) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  exact Integrable.const_mul hi (C:ℝ)

theorem cont_F (P : ℕ → Bool) (M : ℕ) (θ : ℝ) (C : ℕ)
    (ha : ∀ x : ℝ, 1 ≤ x → |A P x-x| ≤ (C:ℝ)*x^θ) (u : ℝ) (hu : 0 < u) :
    ContinuousOn (F P M) {s : ℂ | θ + u ≤ s.re} := by
  unfold F
  refine continuousOn_id.add ((continuousOn_id.mul (continuousOn_id.sub continuousOn_const)).mul ?_)
  apply continuousOn_of_dominated (bound := fun x : ℝ => (C:ℝ)*x^(-u-1))
  · intro s _
    by_cases hM : M = 0
    · simpa [hM] using (f_meas P s).aestronglyMeasurable (μ := volume.restrict (Ici 1))
    · simp only [hM, false_or]
      exact ((f_meas P s).indicator (measurableSet_Iic (a := (M:ℝ)))).aestronglyMeasurable
  · intro s hs
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
    have hb := f_dom P θ C ha u s hs x hx
    split
    · exact hb
    · simpa only [norm_zero] using (norm_nonneg _).trans hb
  · exact pow_dom_int C u hu
  · filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
    have hx0 : 0 < x := zero_lt_one.trans_le hx
    by_cases hm : M = 0 ∨ x ≤ (M:ℝ)
    · simp only [hm, ite_true, f]
      exact continuousOn_const.mul ((continuousOn_id.neg.sub continuousOn_const).const_cpow
        (Or.inl (Complex.ofReal_ne_zero.mpr hx0.ne')))
    · simp only [hm, ite_false]
      exact continuousOn_const

theorem delta_F (P : ℕ → Bool) (M : ℕ) (hM : 1 ≤ M) (θ : ℝ) (C : ℕ)
    (ha : ∀ x : ℝ, 1 ≤ x → |A P x-x| ≤ (C:ℝ)*x^θ)
    (u : ℝ) (hu : 0 < u) (s : ℂ) (hs : θ + u ≤ s.re) :
    ‖F P M s - F P 0 s‖ ≤ ‖s‖ * ‖s-1‖ * ((C:ℝ)*(M:ℝ)^(-u)/u) := by
  have hM0 : M ≠ 0 := Nat.ne_of_gt hM
  have hM1 : 1 ≤ (M:ℝ) := by exact_mod_cast hM
  have hMpos : 0 < (M:ℝ) := zero_lt_one.trans_le hM1
  have hexp : -u-1 < -1 := by linarith
  have hi : Integrable (f P s) (volume.restrict (Ici 1)) := by
    apply (pow_dom_int C u hu).mono' (f_meas P s).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
    exact f_dom P θ C ha u s hs x hx
  have hind : (fun x : ℝ => if M = 0 ∨ x ≤ (M:ℝ) then f P s x else 0) =
      (Iic (M:ℝ)).indicator (f P s) := by
    funext x
    simp [hM0, Set.indicator]
  rw [norm_sub_rev, F, F, hind, integral_indicator measurableSet_Iic]
  simp only [true_or, ite_true, add_sub_add_left_eq_sub, ← mul_sub, norm_mul]
  rw [← setIntegral_compl measurableSet_Iic hi, compl_Iic,
    Measure.restrict_restrict_of_subset (Ioi_subset_Ici hM1)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have ht : Integrable (fun x : ℝ => (C:ℝ)*x^(-u-1)) (volume.restrict (Ioi (M:ℝ))) :=
    Integrable.const_mul (integrableOn_Ioi_rpow_of_lt hexp hMpos) (C:ℝ)
  refine (norm_integral_le_of_norm_le ht ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact f_dom P θ C ha u s hs x (hM1.trans (mem_Ioi.mp hx).le)
  · rw [integral_const_mul, integral_Ioi_rpow_of_lt hexp hMpos, sub_add_cancel,
      neg_div_neg_eq, mul_div_assoc]


end Eighth
end

namespace Eighth

open Filter
open scoped Topology

private theorem choose_increasing (H : ℕ → ℕ → Prop)
    (h : ∀ j t : ℕ, ∃ n : ℕ, t < n ∧ H j n) :
    ∃ a : ℕ → ℕ, StrictMono a ∧ ∀ j : ℕ, 1 ≤ j → H j (a j) := by
  choose next hnext using h
  let a : ℕ → ℕ := Nat.rec 0 (fun j t => next (j+1) t)
  refine ⟨a, strictMono_nat_of_lt_succ fun j => (hnext (j+1) (a j)).1, ?_⟩
  rintro (_ | j) hj
  · omega
  · exact (hnext (j+1) (a j)).2

theorem pick_seq (P : ℕ → Bool) (θ : ℚ) (C D : ℕ) (T r : ℕ → ℚ)
    (hv : valid θ C D T r)
    (hr : ∀ j : ℕ, ∃ m : ℕ, j+2 ≤ m ∧ (j:ℝ) < R P (2^m)) :
    ∃ m q : ℕ → ℕ, StrictMono m ∧ StrictMono q ∧ ∀ j : ℕ, 1 ≤ j →
      2 ≤ m j ∧ m j < q j ∧ (j:ℝ) < R P (2^m j) ∧
      ∀ i ∈ Finset.Icc 1 j, tail (2^q j) θ C i (T i) ≤ (r i:ℝ)/2 := by
  have hm0 : ∀ j t : ℕ, ∃ n : ℕ, t < n ∧ 2 ≤ n ∧ (j:ℝ) < R P (2^n) := by
    intro j t
    obtain ⟨n, hn, hR⟩ := hr (j+t)
    exact ⟨n, by omega, by omega, lt_of_le_of_lt (by exact_mod_cast Nat.le_add_right j t) hR⟩
  obtain ⟨m, hm, hm'⟩ := choose_increasing (fun j n => 2 ≤ n ∧ (j:ℝ) < R P (2^n)) hm0
  have hθ : (θ:ℝ) < 1/4 := by simpa using (Rat.cast_lt (K := ℝ)).mpr hv.2.1
  have ht (i : ℕ) (hi : 1 ≤ i) :
      ∀ᶠ n : ℕ in atTop, tail (2^n) θ C i (T i) ≤ (r i:ℝ)/2 := by
    let u : ℝ := (1/2-(θ:ℝ))/((i:ℝ)+1)
    have hu : 0 < u := div_pos (by linarith) (by positivity)
    have hp : Tendsto (fun n : ℕ => ((2^n : ℕ) : ℝ)) atTop atTop := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))
    have hlim : Tendsto (fun n : ℕ => tail (2^n) θ C i (T i)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero, zero_div, tail, u] using
        ((((tendsto_rpow_neg_atTop hu).comp hp).const_mul
          ((C:ℝ)*(2+(T i:ℝ))^2)).div_const u)
    have hri : 0 < (r i:ℝ) := by exact_mod_cast (hv.2.2.2.2 i hi).2.2
    exact (hlim.eventually (gt_mem_nhds (by positivity : 0 < (r i:ℝ)/2))).mono
      fun _ hx => le_of_lt hx
  let H := fun j n : ℕ => m j < n ∧
    ∀ i ∈ Finset.Icc 1 j, tail (2^n) θ C i (T i) ≤ (r i:ℝ)/2
  have hq0 : ∀ j t : ℕ, ∃ n : ℕ, t < n ∧ H j n := by
    intro j t
    have hall : ∀ᶠ n : ℕ in atTop, ∀ i ∈ Finset.Icc 1 j,
        tail (2^n) θ C i (T i) ≤ (r i:ℝ)/2 :=
      (eventually_all_finset _).mpr fun i hi => ht i (Finset.mem_Icc.mp hi).1
    exact ((eventually_gt_atTop t).and ((eventually_gt_atTop (m j)).and hall)).exists
  obtain ⟨q, hq, hq'⟩ := choose_increasing H hq0
  exact ⟨m, q, hm, hq, fun j hj =>
    ⟨(hm' j hj).1, (hq' j hj).1, (hm' j hj).2, (hq' j hj).2⟩⟩

end Eighth

noncomputable section
namespace Eighth
open Set

theorem compare_tests (P : ℕ → Bool) (M N : ℕ) (θ : ℝ) (D i : ℕ) (T r b v c : ℝ)
    (ht : 0 ≤ T) (hθ : θ ≤ 1/4)
    (hp : 0 < c*v)
    (cm : ContinuousOn (F P M) {s : ℂ | θ+(1/2-θ)/((i:ℝ)+1) ≤ s.re})
    (cn : ContinuousOn (F P N) {s : ℂ | θ+(1/2-θ)/((i:ℝ)+1) ≤ s.re})
    (close : ∀ s : ℂ, θ+(1/2-θ)/((i:ℝ)+1) ≤ s.re → s.re ≤ 2 → |s.im| ≤ T →
      ‖F P N s - F P M s‖ ≤ b*r-c*v)
    (h : test P M θ D i T r b) : test P N θ D i T v c := by
  let σ := θ+(1/2-θ)/((i:ℝ)+1)
  have hs : σ ≤ 2 := by
    have haux : (1/2-θ)/((i:ℝ)+1) ≤ 1/2-θ :=
      div_le_self (by linarith) (by simp)
    unfold σ
    linarith
  obtain ⟨cp, ex, box⟩ := rect_ok σ T hs ht
  obtain ⟨lower,k,l,hk,hl,hkl⟩ := h
  constructor
  · intro s h1 h2 h3 h4
    have tri := norm_sub_norm_le (F P M s) (F P N s)
    rw [norm_sub_rev] at tri
    linarith only [tri, close s h1 h2 h3, lower s h1 h2 h3 h4]
  · refine ⟨k,l,?_,hl,hkl⟩
    apply wind_move (F P M ∘ rect σ T) (F P N ∘ rect σ T) k
    · exact cm.comp cp.continuousOn (fun t _ => (box t).1)
    · exact cn.comp cp.continuousOn (fun t _ => (box t).1)
    · simp only [Function.comp_apply,ex]
    · simp only [Function.comp_apply,ex]
    · intro t hmem
      obtain ⟨h1,h2,h3⟩ := box t
      exact (close _ h1 h2 h3).trans_lt ((sub_lt_self _ hp).trans_le
        (lower _ h1 h2 h3 (Or.inr ⟨t,hmem,rfl⟩)))
    · exact hk

theorem tail_aux (M C : ℕ) (θ T : ℝ) (i : ℕ) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1/4)
    (s : ℂ) (h1 : θ+(1/2-θ)/((i:ℝ)+1) ≤ s.re) (h2 : s.re ≤ 2) (h3 : |s.im| ≤ T) :
    let u := (1/2-θ)/((i:ℝ)+1)
    ‖s‖ * ‖s-1‖ * ((C:ℝ)*(M:ℝ)^(-u)/u) ≤ tail M θ C i T := by
  let u := (1/2-θ)/((i:ℝ)+1)
  have hu : 0 < u := div_pos (by linarith) (by positivity)
  have h0 : 0 ≤ s.re := le_trans (add_nonneg hθ hu.le) h1
  have b1 : ‖s‖ ≤ 2+T := (Complex.norm_le_abs_re_add_abs_im s).trans
    (add_le_add (abs_le.mpr ⟨by linarith,h2⟩) h3)
  have b2 : ‖s-1‖ ≤ 2+T := by
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    simp only [Complex.sub_re,Complex.one_re, Complex.sub_im,Complex.one_im,sub_zero]
    exact add_le_add (abs_le.mpr ⟨by linarith,by linarith⟩) h3
  have bm : ‖s‖ * ‖s-1‖ ≤ (2+T)^2 := by
    rw [sq]
    exact mul_le_mul b1 b2 (norm_nonneg _) ((norm_nonneg _).trans b1)
  apply (mul_le_mul_of_nonneg_right bm
    (show 0 ≤ (C:ℝ)*(M:ℝ)^(-u)/u by positivity)).trans
  unfold tail
  dsimp only [u]
  exact le_of_eq (by ring)
end Eighth
end

namespace Eighth

theorem both_tests {P : ℕ → Bool} {θ : ℚ} {C D : ℕ} {T r : ℕ → ℚ}
    (hv : valid θ C D T r)
    (ha : ∀ x : ℝ, 1 ≤ x → |A P x-x| ≤ (C:ℝ)*x^(θ:ℝ))
    (i : ℕ) (hi : 1 ≤ i) (M : ℕ) (hm : 1 ≤ M) :
    (tail M θ C i (T i) ≤ (r i:ℝ) → test P M θ D i (T i) (r i) 3 →
        test P 0 θ D i (T i) (r i) 2) ∧
    (tail M θ C i (T i) ≤ (r i:ℝ)/2 → test P 0 θ D i (T i) (r i) 2 →
        test P M θ D i (T i) ((r i / 2 : ℚ):ℝ) 3) := by
  obtain ⟨h0,h1,_,_,h⟩ := hv
  obtain ⟨ht,_,hr⟩ := h i hi
  have pos : (0:ℝ) < (θ:ℝ) := by exact_mod_cast h0
  have lt : (θ:ℝ) < 1/4 := by
    have hq : (θ:ℝ) < ((1/4 : ℚ) : ℝ) := Rat.cast_lt.mpr h1
    push_cast at hq
    exact hq
  have hp : 0 < (r i : ℝ) := by exact_mod_cast hr
  have ht' : 0 ≤ (T i : ℝ) := by exact_mod_cast (le_trans (Nat.cast_nonneg i) ht.le)
  let u : ℝ := (1/2-(θ:ℝ))/((i:ℝ)+1)
  have hu : 0 < u := div_pos (by linarith) (by positivity)
  have est (s : ℂ) (hs : (θ:ℝ)+u ≤ s.re) (h2 : s.re ≤ 2) (h3 : |s.im| ≤ (T i:ℝ)) :
      ‖F P M s - F P 0 s‖ ≤ tail M θ C i (T i) :=
    (delta_F P M hm θ C ha u hu s hs).trans
      (tail_aux M C θ (T i) i pos.le lt.le s hs h2 h3)
  have c0 := cont_F P 0 θ C ha u hu
  have cm := cont_F P M θ C ha u hu
  constructor
  · intro htail
    apply compare_tests P M 0 θ D i (T i) (r i) 3 (r i) 2 ht' lt.le (by positivity) cm c0
    intro s hs h2 h3
    rw [norm_sub_rev]
    linarith only [est s hs h2 h3, htail]
  · intro htail
    push_cast
    apply compare_tests P 0 M θ D i (T i) (r i) 2 ((r i:ℝ)/2) 3 ht' lt.le (by positivity) c0 cm
    intro s hs h2 h3
    linarith only [est s hs h2 h3, htail]

theorem equivalence :
(
  ∃ (θ : ℚ) (C D : ℕ) (T r : ℕ → ℚ) (P : ℕ → Bool) (m q : ℕ → ℕ), valid θ C D T r ∧
    (∀ x : ℝ, 1 ≤ x → |A P x-x| ≤ (C:ℝ)*x^(θ:ℝ)) ∧ StrictMono m ∧ StrictMono q ∧
    ∀ j : ℕ, 1 ≤ j → 2 ≤ m j ∧ m j < q j ∧ (j:ℝ) < R P (2^m j) ∧
      ∀ i ∈ Finset.Icc 1 j, tail (2^q j) θ C i (T i) ≤ (r i:ℝ) ∧
        test P (2^q j) θ D i (T i) (r i) 3
) ↔
(∃ (P : ℕ → Bool) (θ : ℚ) (C D : ℕ) (T r : ℕ → ℚ),
 full P θ C D T r ∧ ∀ j : ℕ, ∃ m : ℕ, j+2 ≤ m ∧ (j:ℝ) < R P (2^m)) := by
  constructor
  · rintro ⟨θ,C,D,T,r,P,m,q,hv,ha,hm,_,h⟩
    refine ⟨P,θ,C,D,T,r,⟨hv,ha,?_⟩,?_⟩
    · intro i hi
      obtain ⟨ht,hs⟩ := (h i hi).2.2.2 i (Finset.mem_Icc.mpr ⟨hi,le_rfl⟩)
      exact (both_tests hv ha i hi (2^q i) (Nat.one_le_pow _ _ (by decide))).1 ht hs
    · intro j
      refine ⟨m (j+2), hm.id_le _, ?_⟩
      exact lt_trans (by exact_mod_cast (show j < j+2 by omega)) (h (j+2) (by omega)).2.2.1
  · rintro ⟨P,θ,C,D,T,r,⟨hv,ha,ht⟩,hr⟩
    obtain ⟨m,q,hm,hq,h⟩ := pick_seq P θ C D T r hv hr
    refine ⟨θ,C,D,T,fun i => r i / 2,P,m,q,?_,ha,hm,hq,?_⟩
    · refine ⟨hv.1,hv.2.1,hv.2.2.1,hv.2.2.2.1,?_⟩
      intro i hi
      obtain ⟨h1,h2,h3⟩ := hv.2.2.2.2 i hi
      exact ⟨h1,h2,half_pos h3⟩
    · intro j hj
      obtain ⟨h1,h2,h3,h4⟩ := h j hj
      refine ⟨h1,h2,h3,?_⟩
      intro i hi
      have ip := (Finset.mem_Icc.mp hi).1
      exact ⟨by push_cast; exact h4 i hi,
        (both_tests hv ha i ip (2^q j) (Nat.one_le_pow _ _ (by decide))).2 (h4 i hi) (ht i ip)⟩

end Eighth

theorem Conjectures.TriangleLogSaving.Is8 : (
RiemannHypothesis →
let d : (ℕ → Bool) → ℕ → ℕ := fun P n =>
  if n = 0 then 0 else
   ((Finset.univ : Finset (Fin (n-1) → Fin (n+1))).filter (fun f =>
     (∏ i : Fin (n-1), (i.val+2)^(f i).val) = n ∧
     ∀ i, (f i).val ≠ 0 → P (i.val+2))).card
let A : (ℕ → Bool) → ℝ → ℝ := fun P x => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (d P n : ℝ)
let L : (ℕ → Bool) → ℕ → ℝ := fun P n =>
  ∑ p ∈ Finset.Icc 2 n, if P p ∧ ((Finset.Icc 1 n).filter (fun k : ℕ => p^k = n)).card > 0 then Real.log p else 0
let S : (ℕ → ℝ) → ℕ → ℝ := fun f N =>
  ∑ a ∈ Finset.Icc 1 N, (f a-1) * ∑ b ∈ Finset.Icc 1 (N-a), (f b-1)
let R : (ℕ → Bool) → ℕ → ℝ := fun P N =>
  |S (L P) N - S (fun n => ArithmeticFunction.vonMangoldt n) N| / ((N:ℝ)*Real.log N^2)
let f : (ℕ → Bool) → ℂ → ℝ → ℂ := fun P s x => ((A P x - x : ℝ):ℂ)*(x:ℂ)^(-s-1)
let F : (ℕ → Bool) → ℕ → ℂ → ℂ := fun P M s => s+s*(s-1)*
  ∫ x in Set.Ici (1:ℝ), if M = 0 ∨ x ≤ (M:ℝ) then f P s x else 0
let wind : (ℝ → ℂ) → ℤ → Prop := fun h k =>
  ∃ u : ℝ → ℂ, ContinuousOn u (Set.Icc 0 1) ∧
    (∀ t ∈ Set.Icc (0:ℝ) 1, Complex.exp (u t) = h t) ∧
    u 1 - u 0 = 2*(Real.pi:ℂ)*Complex.I*(k:ℂ)
let Z : ℂ → ℂ := fun s => if s = 1 then 1 else (s-1)*riemannZeta s
let test : (ℕ → Bool) → ℕ → ℝ → ℕ → ℕ → ℝ → ℝ → ℝ → Prop := fun P M θ D j T r b =>
  let σ := θ+(1/2-θ)/((j:ℝ)+1)
  let p : ℝ → ℂ := fun t =>
    let x := σ+(2-σ)*max 0 (min 1 (min (4*t) (3-4*t)))
    let y := -T+2*T*max 0 (min 1 (min (4*t-1) (4-4*t)))
    (x:ℂ)+(y:ℂ)*Complex.I
  let J := Set.Icc (0:ℝ) 1
  (∀ s : ℂ, σ ≤ s.re → s.re ≤ 2 → |s.im| ≤ T →
    (1/(j:ℝ) ≤ |s.re-1/2| ∨ s ∈ p '' J) → b*r ≤ ‖F P M s‖) ∧
  ∃ k h : ℤ, wind (F P M ∘ p) k ∧ wind (Z ∘ p) h ∧
    |(k:ℝ)-(h:ℝ)| ≤ (D:ℝ)*Real.log (2+(j:ℝ))
let tail : ℕ → ℝ → ℕ → ℕ → ℝ → ℝ := fun M θ C j T =>
  let u := (1/2-θ)/((j:ℝ)+1)
  (C:ℝ)*(2+T)^2*(M:ℝ)^(-u)/u
let valid : ℚ → ℕ → ℕ → (ℕ → ℚ) → (ℕ → ℚ) → Prop := fun θ C D T r =>
  0 < θ ∧ θ < 1/4 ∧ 1 ≤ C ∧ 1 ≤ D ∧
  ∀ j : ℕ, 1 ≤ j → (j:ℚ) < T j ∧ T j < (j:ℚ)+1 ∧ 0 < r j
let full := fun (P : ℕ → Bool) (θ : ℚ) (C D : ℕ) (T r : ℕ → ℚ) =>
 valid θ C D T r ∧
 (∀ x : ℝ, 1 ≤ x → |A P x-x| ≤ (C:ℝ)*x^(θ:ℝ)) ∧
 ∀ i : ℕ, 1 ≤ i → test P 0 θ D i (T i) (r i) 2
(
  ∃ (θ : ℚ) (C D : ℕ) (T r : ℕ → ℚ) (P : ℕ → Bool) (m q : ℕ → ℕ), valid θ C D T r ∧
    (∀ x : ℝ, 1 ≤ x → |A P x-x| ≤ (C:ℝ)*x^(θ:ℝ)) ∧ StrictMono m ∧ StrictMono q ∧
    ∀ j : ℕ, 1 ≤ j → 2 ≤ m j ∧ m j < q j ∧ (j:ℝ) < R P (2^m j) ∧
      ∀ i ∈ Finset.Icc 1 j, tail (2^q j) θ C i (T i) ≤ (r i:ℝ) ∧
        test P (2^q j) θ D i (T i) (r i) 3
) ↔
(∃ (P : ℕ → Bool) (θ : ℚ) (C D : ℕ) (T r : ℕ → ℚ),
 full P θ C D T r ∧ ∀ j : ℕ, ∃ m : ℕ, j+2 ≤ m ∧ (j:ℝ) < R P (2^m))) := by
  intro _
  exact Eighth.equivalence
