import Conjectures.Goldbach.ZwsSharp.IsometryMarks
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Adapted from Zhe Wei (nabla), Higgsinos/goldbach 8e970333, Apache-2.0.
   SpectralChen sources: Differences, IsometryCore. Grouped and scoped for this proof. -/
/- Differences.lean -/
section
namespace SpectralChen
namespace Wave

def diff (φ : ℝ → ℝ) : List ℝ → ℝ → ℝ
  | [], t => φ t
  | x :: l, t => diff φ l t - diff φ l (t - x)

def ramp (t : ℝ) : ℝ := max t 0
def X (l : List ℝ) (t : ℝ) : ℝ := diff ramp l t
def Y (l : List ℝ) (t : ℝ) : ℝ := diff (fun u => ramp u ^ 2) l t

lemma ramp_nonneg (t : ℝ) : 0 ≤ ramp t := le_max_right _ _
lemma ramp_pos {t : ℝ} (h : 0 ≤ t) : ramp t = t := max_eq_left h
lemma ramp_neg {t : ℝ} (h : t ≤ 0) : ramp t = 0 := max_eq_right h

theorem diff_perm (φ : ℝ → ℝ) {l l' : List ℝ} (h : l.Perm l') (t : ℝ) :
    diff φ l t = diff φ l' t := by
  induction h generalizing t with
  | nil => rfl
  | cons a _ ih => simp only [diff, ih]
  | swap a b l =>
    simp only [diff]
    rw [show t - b - a = t - a - b by ring]
    ring
  | trans _ _ h₁ h₂ => exact (h₁ t).trans (h₂ t)

theorem diff_add (φ ψ : ℝ → ℝ) (l : List ℝ) (t : ℝ) :
    diff (fun s => φ s + ψ s) l t = diff φ l t + diff ψ l t := by
  induction l generalizing t with
  | nil => rfl
  | cons a l ih => simp only [diff, ih]; ring

theorem diff_smul (r : ℝ) (φ : ℝ → ℝ) (l : List ℝ) (t : ℝ) :
    diff (fun s => r * φ s) l t = r * diff φ l t := by
  induction l generalizing t with
  | nil => rfl
  | cons a l ih => simp only [diff, ih]; ring

theorem diff_shift (φ : ℝ → ℝ) (l : List ℝ) (u t : ℝ) :
    diff (fun s => φ (s + u)) l t = diff φ l (t + u) := by
  induction l generalizing t with
  | nil => rfl
  | cons a l ih =>
    simp only [diff, ih]
    rw [show t - a + u = t + u - a by ring]

theorem diff_of_nonpos (φ : ℝ → ℝ) (hφ : ∀ t ≤ 0, φ t = 0)
    {l : List ℝ} (hl : ∀ u ∈ l, 0 ≤ u) {t : ℝ} (ht : t ≤ 0) : diff φ l t = 0 := by
  induction l generalizing t with
  | nil => exact hφ t ht
  | cons a l ih =>
    have ha := hl a List.mem_cons_self
    have hb : ∀ u ∈ l, 0 ≤ u := fun u hu => hl u (List.mem_cons_of_mem _ hu)
    rw [diff, ih hb ht, ih hb (show t - a ≤ 0 by linarith), sub_zero]

lemma X_inert {l : List ℝ} (hl : ∀ u ∈ l, 0 ≤ u) {x t : ℝ} (h : t ≤ x) :
    X (x :: l) t = X l t := by
  unfold X
  rw [diff, diff_of_nonpos ramp (fun _ h => ramp_neg h) hl (sub_nonpos.mpr h), sub_zero]

lemma Y_inert {l : List ℝ} (hl : ∀ u ∈ l, 0 ≤ u) {x t : ℝ} (h : t ≤ x) :
    Y (x :: l) t = Y l t := by
  unfold Y
  rw [diff, diff_of_nonpos (fun u => ramp u ^ 2)
    (by intro v hv; simp [ramp_neg hv]) hl (sub_nonpos.mpr h), sub_zero]

lemma X_one {t x : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) :
    0 ≤ X [x] t ∧ X [x] t ≤ t ∧ X [x] t ≤ x := by
  simp only [X, diff, ramp_pos ht]
  unfold ramp
  constructor
  · exact sub_nonneg.mpr (max_le (by linarith) ht)
  exact ⟨sub_le_self _ (le_max_right _ _), by linarith [le_max_left (t-x) (0:ℝ)]⟩

lemma X_two {t x y : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ X [x,y] t ∧ X [x,y] t ≤ x ∧ X [x,y] t ≤ y ∧ X [x,y] t ≤ t := by
  simp only [X, diff, ramp]
  simp only [max_def]
  split_ifs <;> constructor <;> first | linarith | exact ⟨by linarith, by linarith, by linarith⟩

lemma pair_done {t x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x + y ≤ t) :
    X [x,y] t = 0 ∧ Y [x,y] t = 2*x*y := by
  simp only [X, Y, diff, ramp_pos (show 0 ≤ t by linarith),
    ramp_pos (show 0 ≤ t - x by linarith), ramp_pos (show 0 ≤ t - y by linarith),
    ramp_pos (show 0 ≤ t - x - y by linarith)]
  constructor <;> ring

def Low (l : List ℝ) (c e : ℝ) : Prop :=
  0 ≤ X l c ∧ 0 ≤ X l e ∧ c * X l c ≤ Y l e

lemma low_perm {l l' : List ℝ} (h : l.Perm l') {c e : ℝ} (h' : Low l' c e) :
    Low l c e := by
  unfold Low X Y
  rw [diff_perm _ h, diff_perm _ h, diff_perm _ h]
  exact h'

lemma low_pair {x y z c e : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hc : 0 ≤ c) (hce : c ≤ e) (hp : x + y ≤ e) (hz : e ≤ z) :
    Low [z,x,y] c e := by
  have hxy : ∀ u ∈ [x,y], 0 ≤ u := by simp [hx, hy]
  have hr := X_two hc hx hy
  unfold Low
  rw [X_inert hxy (hce.trans hz), X_inert hxy hz, Y_inert hxy hz,
    (pair_done hx hy hp).1, (pair_done hx hy hp).2]
  refine ⟨hr.1, le_rfl, ?_⟩
  rcases le_total (x+y) c with h | h
  · rw [(pair_done hx hy h).1, mul_zero]
    exact mul_nonneg (by linarith) hy
  calc
    c * X [x,y] c ≤ (x+y) * X [x,y] c := mul_le_mul_of_nonneg_right h hr.1
    _ ≤ 2*x*y := by nlinarith [mul_le_mul_of_nonneg_left hr.2.1 hy,
                              mul_le_mul_of_nonneg_left hr.2.2.1 hx]

lemma no_pair {x y z t : ℝ} (ht : 0 ≤ t) (hxy : t ≤ x+y) (hxz : t ≤ x+z)
    (hyz : t ≤ y+z) (_hs : 2*t ≤ x+y+z) :
    X [x,y,z] t = t - ramp (t-x) - ramp (t-y) - ramp (t-z) ∧
    Y [x,y,z] t = t^2 - ramp (t-x)^2 - ramp (t-y)^2 - ramp (t-z)^2 := by
  simp only [X, Y, diff, ramp_pos ht,
    ramp_neg (show t - x - y ≤ 0 by linarith),
    ramp_neg (show t - x - z ≤ 0 by linarith),
    ramp_neg (show t - y - z ≤ 0 by linarith),
    ramp_neg (show t - x - y - z ≤ 0 by linarith)]
  constructor <;> ring

lemma ramp_sq {x c e : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) (hce : c ≤ e) :
    ramp (e-x)^2 ≤ (e-c) * ramp (e-x) + e * ramp (c-x) := by
  have h₁ : ramp (e-x) ≤ e-c + ramp (c-x) := by
    exact max_le (by linarith [show c-x ≤ ramp (c-x) from le_max_left _ _])
      (by linarith [ramp_nonneg (c-x)])
  have h₂ : ramp (e-x) ≤ e := max_le (by linarith) (hc.trans hce)
  nlinarith [mul_le_mul_of_nonneg_right h₁ (ramp_nonneg (e-x)),
    mul_le_mul_of_nonneg_right h₂ (ramp_nonneg (c-x))]

lemma X_nonneg_open {x y z t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (ht : 0 ≤ t) (hxy : t ≤ x+y) (hxz : t ≤ x+z) (hyz : t ≤ y+z)
    (hs : 2*t ≤ x+y+z) : 0 ≤ X [x,y,z] t := by
  rw [(no_pair ht hxy hxz hyz hs).1]
  simp only [ramp, max_def]
  split_ifs <;> linarith

theorem low_three {x y z c e : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hc : 0 ≤ c) (hce : c ≤ e) (hs : 2*e ≤ x+y+z) :
    Low [x,y,z] c e := by
  by_cases hyz : y+z ≤ e
  · exact low_pair hy hz hc hce hyz (by linarith)
  by_cases hxz : x+z ≤ e
  · exact low_perm (List.Perm.swap y x [z]) (low_pair hx hz hc hce hxz (by linarith))
  by_cases hxy : x+y ≤ e
  · have hperm : [x,y,z].Perm [z,x,y] :=
      (List.Perm.cons x (List.Perm.swap z y [])).trans (List.Perm.swap z x [y])
    exact low_perm hperm (low_pair hx hy hc hce hxy (by linarith))
  have h₁ := X_nonneg_open hx hy hz hc (by linarith) (by linarith) (by linarith) (by linarith)
  have h₂ := X_nonneg_open hx hy hz (hc.trans hce) (by linarith) (by linarith) (by linarith) hs
  refine ⟨h₁, h₂, ?_⟩
  have hc' := (no_pair (x:=x) (y:=y) (z:=z) hc (by linarith)
    (by linarith) (by linarith) (by linarith)).1
  have he' := no_pair (x:=x) (y:=y) (z:=z) (hc.trans hce)
    (by linarith) (by linarith) (by linarith) hs
  have h₃ := mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hce)
  have h₄ := mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hce)
  rw [hc'] at h₄ ⊢
  rw [he'.1] at h₃
  rw [he'.2]
  nlinarith [ramp_sq hx hc hce, ramp_sq hy hc hce, ramp_sq hz hc hce]

theorem low_two {x y c e : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : 0 ≤ c) (hce : c ≤ e) :
    Low [x,y] c e := by
  have hh : ∀ u ∈ [x,y], 0 ≤ u := by simp [hx, hy]
  have he := hc.trans hce
  have h := low_three (show 0 ≤ 2*e by linarith) hx hy hc hce (by linarith)
  unfold Low at h
  rw [X_inert hh (show c ≤ 2*e by linarith), X_inert hh (show e ≤ 2*e by linarith),
    Y_inert hh (show e ≤ 2*e by linarith)] at h
  exact h

theorem low_one {x c e : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) (hce : c ≤ e) :
    Low [x] c e := by
  have hh : ∀ u ∈ [x], 0 ≤ u := by simp [hx]
  have h := low_two (hc.trans hce) hx hc hce
  unfold Low at h
  rw [X_inert hh hce, X_inert hh (le_refl e), Y_inert hh (le_refl e)] at h
  exact h

end Wave
end SpectralChen
end


/- IsometryCore.lean -/
section
noncomputable section
open MeasureTheory Set Filter Topology Polynomial
open scoped RealInnerProductSpace ENNReal
namespace SpectralChen.Shape

def prepend (u : ℝ) (w : Sample) : Sample := (w.1+1, push (u,w.2))

theorem restart {F : Sample → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ w, F w ∂law) = F (0,0) + ∫⁻ u, ∫⁻ w, F (prepend u w) ∂law ∂seg 1 := by
  have hmap (n : ℕ) : Measurable (Prod.mk n : Stream → Sample) :=
    measurable_const.prodMk measurable_id
  have hm (n : ℕ) : Measurable (fun p : ℝ × Stream => F (n+1, push p)) :=
    hf.comp (measurable_const.prodMk measurable_push)
  have hrec (n : ℕ) : (∫⁻ w, F w ∂(cube (n+1)).map (Prod.mk (n+1))) =
      ∫⁻ u, ∫⁻ r, F (n+1, push (u,r)) ∂cube n ∂seg 1 := by
    have hF : Measurable (fun r => F (n+1,r)) := hf.comp (hmap _)
    rw [lintegral_map hf (hmap _), cube, lintegral_map hF measurable_push]
    exact lintegral_prod _ (hm n).aemeasurable
  have htail (u : ℝ) : (∫⁻ w, F (prepend u w) ∂law) =
      ∑' n, ∫⁻ r, F (n+1, push (u,r)) ∂cube n := by
    have hp : Measurable (prepend u) := by
      unfold prepend
      exact (measurable_fst.add_const 1).prodMk
        (measurable_push.comp (measurable_const.prodMk measurable_snd))
    rw [law, lintegral_sum_measure]
    exact tsum_congr fun n => lintegral_map (hf.comp hp) (hmap n)
  simp_rw [htail]
  rw [law, lintegral_sum_measure, tsum_eq_zero_add' CompleteLattice.summable,
    lintegral_map hf (hmap _), cube, lintegral_dirac]
  apply congrArg (F (0,0) + ·)
  simp_rw [hrec]
  exact (lintegral_tsum (f := fun n u => ∫⁻ r, F (n+1, push (u,r)) ∂cube n)
    fun n => (Measurable.lintegral_prod_right (f := fun u r => F (n+1, push (u,r)))
      (hm n)).aemeasurable).symm

theorem stopped_congr (n : ℕ) (r : Stream) {s : ℝ} (hs : 0 ≤ s)
    {A B : ℝ → ℝ} {c : ℝ} (h : ∀ t ∈ Icc 0 s, A t = B t + c) :
    stopped n r s A = stopped n r s B := by
  induction n generalizing r s A B c with
  | zero =>
    rw [stopped, stopped, h s ⟨hs, le_rfl⟩, h 0 ⟨le_rfl,hs⟩, add_sub_add_right_eq_sub]
  | succ n ih =>
    let x := s * clip (r 0)
    have hx : 0 ≤ x := mul_nonneg hs (le_min (le_max_right _ _) zero_le_one)
    have hx' : x ≤ s := mul_le_of_le_one_right hs (min_le_right _ _)
    apply ih _ (sub_nonneg.mpr hx') (c := 0)
    intro t ht
    change A t - A (t+x) = B t - B (t+x) + 0
    rw [h t ⟨ht.1, ht.2.trans (sub_le_self s hx)⟩,
      h (t+x) ⟨add_nonneg ht.1 hx, (le_sub_iff_add_le.mp ht.2)⟩]
    ring

theorem observe_mark {z u : ℝ} (hz : 0 < z) (hu : u ∈ Ioo (0:ℝ) 1)
    (w : Sample) (p : ℝ[X]) :
    observe z (prepend u w) (poly z p) =
    observe (z-z*u) w (poly (z-z*u) (p - taylor (z*u) p)) := by
  have hx := mul_pos hz hu.1
  have hx' := mul_lt_of_lt_one_right hz hu.2
  have he : clip u = u := min_eq_left (by rw [max_eq_left hu.1.le]; exact hu.2.le) |>.trans
    (max_eq_left hu.1.le)
  simp only [observe_apply, poly, step_inner, prepend, stopped, push, he]
  apply stopped_congr w.1 w.2 (sub_nonneg.mpr hx'.le)
    (c := -(∫ v in (0:ℝ)..z*u, p.eval v))
  intro t ht
  have ht' := le_sub_iff_add_le.mp ht.2
  rw [min_eq_right (ht.2.trans (sub_le_self _ hx.le)), min_eq_right ht',
      min_eq_right ht.2]
  simp only [seg, ← intervalIntegral.integral_of_le ht.1,
    ← intervalIntegral.integral_of_le (add_nonneg ht.1 hx.le), eval_sub, taylor_eval]
  have h := p.continuous
  rw [intervalIntegral.integral_sub (h.intervalIntegrable _ _)
      ((show Continuous (fun v => p.eval (v+z*u)) from
        h.comp (continuous_id.add continuous_const)).intervalIntegrable _ _),
    intervalIntegral.integral_comp_add_right (fun v => p.eval v) (z*u), zero_add]
  linarith only [intervalIntegral.integral_add_adjacent_intervals
    (h.intervalIntegrable 0 (z*u) (μ := volume)) (h.intervalIntegrable _ (t+z*u))]

theorem observe_single {z : ℝ} (hz : 0 < z) (p : ℝ[X]) :
    (observe z (0,0) (poly z p))^2 = (∫ t, p.eval t ∂seg z)^2 / z := by
  simp only [observe_apply, poly, step_inner, min_self, min_eq_right hz.le, stopped,
    seg, Ioc_self, Measure.restrict_empty, integral_zero_measure, sub_zero,
    smul_eq_mul, mul_pow, inv_pow, Real.sq_sqrt hz.le, div_eq_mul_inv, mul_comm]

theorem energy_poly (p : ℝ[X]) {z : ℝ} (hz : 0 < z) :
    (∫⁻ w, ENNReal.ofReal (observe z w (poly z p) ^ 2) ∂law) =
      ENNReal.ofReal (∫ t, p.eval t ^ 2 ∂seg z) := by
  induction p using Polynomial.degree_lt_wf.induction generalizing z with
  | h p ih =>
    by_cases hp : p = 0
    · have h0 : poly z 0 = 0 := by
        apply Lp.ext
        filter_upwards with t
        simp [poly]
      simp [hp, h0]
    let G := fun x => ∫ t, (p.eval t - p.eval (t+x)) ^ 2 ∂seg (z-x)
    have hn : 0 ≤ G := fun _ => integral_nonneg (fun _ => sq_nonneg _)
    have hg : Integrable (fun u => G (z*u)) (seg 1) := by
      have hi : IntervalIntegrable G volume 0 z :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hz.le).mpr
          (variance_integrable p.continuous)
      apply (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      simpa only [zero_div, div_self hz.ne'] using hi.comp_mul_left (c := z)
    have hscale : z * (∫ u, G (z*u) ∂seg 1) = ∫ x, G x ∂seg z := by
      simpa only [mul_zero, mul_one, smul_eq_mul, intervalIntegral.integral_of_le hz.le,
        intervalIntegral.integral_of_le zero_le_one] using
        intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) G z
    have e : (∫ t, p.eval t ^ 2 ∂seg z) =
        (∫ t, p.eval t ∂seg z)^2 / z + ∫ u, G (z*u) ∂seg 1 := by
      apply mul_left_cancel₀ hz.ne'
      rw [variance hz.le p.continuous, mul_add, mul_div_cancel₀ _ hz.ne', hscale]
    rw [restart ((measurable_poly z p).pow_const 2).ennreal_ofReal, observe_single hz,
      e, ENNReal.ofReal_add (by positivity) (integral_nonneg fun u => hn (z*u)),
      ofReal_integral_eq_lintegral_ofReal hg (Eventually.of_forall fun u => hn (z*u))]
    congr 1
    apply lintegral_congr_ae
    have hu : ∀ᵐ u ∂seg 1, u ∈ Ioo (0:ℝ) 1 := by
      rw [seg, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact ae_restrict_mem measurableSet_Ioo
    filter_upwards [hu] with u hu
    simp only [observe_mark hz hu]
    rw [ih (p - taylor (z*u) p)
      (degree_sub_lt_left (degree_taylor _ _).symm hp (leadingCoeff_taylor _ _).symm)
      (sub_pos.mpr (mul_lt_of_lt_one_right hz hu.2))]
    simp only [G, eval_sub, taylor_eval]

private theorem polynomial_square {z : ℝ} (hz : 0 < z) (p : ℝ[X]) :
    Integrable (fun w => (observe z w (poly z p))^2) law := by
  refine ⟨((measurable_poly z p).pow_const 2).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _)).mpr ?_⟩
  rw [energy_poly p hz]
  exact ENNReal.ofReal_lt_top

private theorem polynomial_domain {z : ℝ} (hz : 0 < z) (p : ℝ[X]) :
    MemLp (fun w => observe z w (poly z p)) 2 law :=
  (memLp_two_iff_integrable_sq (measurable_poly z p).aestronglyMeasurable).mpr
    (polynomial_square hz p)

private theorem polynomial_isometry {z : ℝ} (hz : 0 < z) (p : ℝ[X]) :
    (∫ w, (observe z w (poly z p))^2 ∂law) = ∫ t, (p.eval t)^2 ∂seg z := by
  have h := energy_poly p hz
  rw [← ofReal_integral_eq_lintegral_ofReal (polynomial_square hz p)
      (Eventually.of_forall fun _ => sq_nonneg _)] at h
  simpa only [ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)] using
    congrArg ENNReal.toReal h

variable {z : ℝ}

theorem observation_mem (hz : 0 < z) (f : Profile z) :
    MemLp (fun w => observe z w f) 2 law :=
  (extend_norm (observe z) (polynomial_domain hz) (polynomial_isometry hz) f).choose

theorem isometry (hz : 0 < z) (f g : Profile z) :
    (∫ w, observe z w f * observe z w g ∂law) = ⟪f,g⟫ :=
  extend_inner (observe z) (polynomial_domain hz) (polynomial_isometry hz) f g

theorem gram (hz : 0 < z) {f g : ℝ → ℝ} (hf : MemLp f 2 (seg z)) (hg : MemLp g 2 (seg z)) :
    (∫ w, observe z w (hf.toLp _) * observe z w (hg.toLp _) ∂law) =
      ∫ t, f t * g t ∂seg z :=
  (isometry hz _ _).trans (inner_integral hf hg)

theorem step_gram (hz : 0 < z) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∫ w, observe z w (stepClass z a) * observe z w (stepClass z b) ∂law) =
      min (min z a) b := by
  rw [isometry hz]
  unfold stepClass
  rw [← stepClass, step_inner]
  unfold step seg
  rw [setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic, setIntegral_const,
    Real.volume_real_Ioc, sub_zero, smul_eq_mul, mul_one]
  exact max_eq_left (le_min (le_min hz.le ha) hb)

theorem projection_le (hz : 0 < z) (f : Profile z) (S : Set Sample) :
    (∫ w in S, (observe z w f)^2 ∂law) ≤ ‖f‖^2 := by
  have h := observation_mem hz f
  refine (setIntegral_le_integral
    ((memLp_two_iff_integrable_sq h.aestronglyMeasurable).mp h)
    (Eventually.of_forall fun _ => sq_nonneg _)).trans_eq ?_
  simp_rw [sq]
  exact (isometry hz f f).trans (by rw [real_inner_self_eq_norm_sq, sq])

theorem truncations (hz : 0 < z) (f g : Profile z) :
    Tendsto (fun n : ℕ => ∫ w in {w : Sample | w.1 < n},
      observe z w f * observe z w g ∂law) atTop (𝓝 ⟪f,g⟫) := by
  let S := fun n : ℕ => {w : Sample | w.1 < n}
  have hs (n : ℕ) : MeasurableSet (S n) := measurableSet_lt measurable_fst measurable_const
  have hm : Monotone S := fun _ _ h _ hw => lt_of_lt_of_le hw h
  have hu : ⋃ n, S n = univ := eq_univ_of_forall fun w =>
    mem_iUnion.mpr ⟨w.1+1, Nat.lt_succ_self _⟩
  have hi : Integrable (fun w => observe z w f * observe z w g) law :=
    (observation_mem hz f).integrable_mul (observation_mem hz g)
  have he := tendsto_setIntegral_of_monotone hs hm (hi.integrableOn (s := ⋃ n, S n))
  rw [hu, setIntegral_univ, isometry hz] at he
  exact he

def lengths : ℕ → Stream → ℝ → List ℝ
  | 0, _, z => [z]
  | n+1, r, z =>
    let x := z * clip (r 0)
    x :: lengths n (fun i => r (i+1)) (z-x)

def residual : ℕ → Stream → ℝ → ℝ
  | 0, _, z => z
  | n+1, r, z => residual n (fun i => r (i+1)) (z - z * clip (r 0))

theorem lengths_sum (n : ℕ) (r : Stream) (z : ℝ) :
    (lengths n r z).sum = z := by
  induction n generalizing r z with
  | zero => simp [lengths]
  | succ n ih => simp only [lengths, List.sum_cons, ih]; ring

private theorem first_difference (x : ℝ) (φ : ℝ → ℝ) (l : List ℝ) (t : ℝ) :
    Wave.diff (fun v => φ v - φ (v-x)) l t = Wave.diff φ (x :: l) t := by
  induction l generalizing t with
  | nil => simp only [Wave.diff]
  | cons y l ih =>
    rw [Wave.diff, ih, ih, ← Wave.diff, Wave.diff_perm _ (List.Perm.swap x y l)]

theorem stopped_difference (n : ℕ) (r : Stream) (z a : ℝ) (φ : ℝ → ℝ) :
    stopped n r z (fun t => -φ (a-t)) =
      Wave.diff φ (lengths n r z) a / Real.sqrt (residual n r z) := by
  induction n generalizing r z φ with
  | zero =>
    simp only [stopped, lengths, residual, Wave.diff, smul_eq_mul, sub_zero, div_eq_mul_inv]
    ring
  | succ n ih =>
    let x := z * clip (r 0)
    have h : (fun t => -φ (a-t) - -φ (a-(t+x))) =
        (fun t => -(φ (a-t) - φ (a-t-x))) := by
      ext t
      rw [← sub_sub]
      ring
    rw [stopped, h, ih _ _ (fun v => φ v - φ (v-x)), first_difference]
    rfl

theorem step_observation (hz : 0 < z) {a : ℝ} (ha : 0 ≤ a) (w : Sample) :
    observe z w (stepClass z a) =
      Wave.X (lengths w.1 w.2 z) a / Real.sqrt (residual w.1 w.2 z) := by
  unfold Wave.X
  rw [observe_apply, ← stopped_difference _ _ _ _ Wave.ramp]
  apply stopped_congr _ _ hz.le (c := a)
  intro t ht
  rw [← isometry hz, step_gram hz ht.1 ha, min_eq_right ht.2]
  unfold Wave.ramp
  simp only [min_def, max_def]
  split_ifs <;> linarith

theorem ramp_gram (hz : 0 < z) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∫ w : Sample, Wave.X (lengths w.1 w.2 z) a * Wave.X (lengths w.1 w.2 z) b /
      residual w.1 w.2 z ∂law) = min (min z a) b := by
  rw [← step_gram hz ha hb]
  apply integral_congr_ae
  filter_upwards with w
  have hn (n : ℕ) (r : Stream) (s : ℝ) (hs : 0 ≤ s) : 0 ≤ residual n r s := by
    induction n generalizing r s with
    | zero => exact hs
    | succ n ih =>
      exact ih _ _ (sub_nonneg.mpr (mul_le_of_le_one_right hs (min_le_right _ _)))
  rw [step_observation hz ha, step_observation hz hb, div_mul_div_comm, ← sq,
    Real.sq_sqrt (hn _ _ _ hz.le)]

theorem singleton_mass : law.restrict {w : Sample | w.1 = 0} = Measure.dirac (0,0) := by
  have hm : MeasurableSet {w : Sample | w.1 = 0} :=
    measurable_fst (measurableSet_singleton 0)
  have hmap (n : ℕ) : Measurable (Prod.mk n : Stream → Sample) :=
    measurable_const.prodMk measurable_id
  ext s hs
  rw [Measure.restrict_apply hs, law, Measure.sum_apply _ (hs.inter hm), tsum_eq_single 0]
  · rw [Measure.map_apply (hmap _) (hs.inter hm), cube, Measure.dirac_apply, Measure.dirac_apply]
    by_cases h : (0, (0 : Stream)) ∈ s
    · rw [indicator_of_mem (show (0 : Stream) ∈ Prod.mk 0 ⁻¹' (s ∩ {w | w.1 = 0}) from ⟨h,rfl⟩),
        indicator_of_mem h]; rfl
    · rw [indicator_of_notMem (show (0 : Stream) ∉ Prod.mk 0 ⁻¹' (s ∩ {w | w.1 = 0}) from
        fun h' => h h'.1), indicator_of_notMem h]
  · intro i hi
    rw [Measure.map_apply (hmap _) (hs.inter hm)]
    have he : Prod.mk i ⁻¹' (s ∩ {w : Sample | w.1 = 0}) = ∅ := by
      ext r
      simp [hi]
    rw [he, measure_empty]

theorem observe_terminal (hz : 0 < z) {f : ℝ → ℝ} (hf : MemLp f 2 (seg z)) :
    observe z (0,0) (hf.toLp _) = (∫ t, f t ∂seg z) / Real.sqrt z := by
  simp only [observe_apply, step_inner, min_self, min_eq_right hz.le, stopped,
    seg, Ioc_self, Measure.restrict_empty, integral_zero_measure, sub_zero,
    smul_eq_mul, div_eq_mul_inv, mul_comm]

theorem covariance (hz : 0 < z) {f g : ℝ → ℝ}
    (hf : MemLp f 2 (seg z)) (hg : MemLp g 2 (seg z)) :
    (∫ w in {w : Sample | w.1 ≠ 0}, observe z w (hf.toLp _) * observe z w (hg.toLp _) ∂law) =
    (∫ t, f t * g t ∂seg z) - (∫ t, f t ∂seg z) * (∫ t, g t ∂seg z) / z := by
  have hm : MeasurableSet {w : Sample | w.1 = 0} :=
    measurable_fst (measurableSet_singleton 0)
  have hi : Integrable (fun w => observe z w (hf.toLp _) * observe z w (hg.toLp _)) law :=
    (observation_mem hz _).integrable_mul (observation_mem hz _)
  have h := integral_add_compl hm hi
  rw [singleton_mass, integral_dirac, observe_terminal hz, observe_terminal hz,
    div_mul_div_comm, ← sq, Real.sq_sqrt hz.le, gram hz hf hg] at h
  exact eq_sub_of_add_eq' h

end SpectralChen.Shape
end
end
