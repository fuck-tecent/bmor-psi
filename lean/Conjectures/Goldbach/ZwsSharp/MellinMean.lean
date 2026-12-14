import Conjectures.Goldbach.ZwsSharp.Budget
import Conjectures.Goldbach.ZwsSharp.MellinLimit
import Conjectures.Goldbach.ZwsSharp.MellinPair
import Conjectures.Goldbach.ZwsSharp.ProofLink
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Topology.MetricSpace.Bounded

/- Adapted from Zhe Wei (nabla), Higgsinos/goldbach 8e970333, Apache-2.0.
   SpectralChen sources: MellinGram, DivisorMoments, MellinProfiles, MellinMean. Grouped and scoped for this proof. -/
/- MellinGram.lean -/
section
noncomputable section
namespace SpectralChen.Mellin
open MeasureTheory Set

lemma contour_add {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) :
    contour (fun s => f s + g s) = contour f + contour g := by
  rw [contour,contour,contour,integral_add hf hg,add_div]

namespace Pair
variable {f g h : ℝ → ℂ} {x y : ℂ}

theorem add_left (hf : Pair f h x) (hg : Pair g h y) :
    Pair (fun s => f s + g s) h (x+y) where
  inner := hf.inner
  outer := by simp only [add_mul]; exact hf.outer.add hg.outer
  value := by simp only [add_mul]; rw [contour_add hf.outer hg.outer,hf.value,hg.value]

theorem add_right (hf : Pair h f x) (hg : Pair h g y) :
    Pair h (fun s => f s + g s) (x+y) where
  inner s := by simp only [add_mul]; exact (hf.inner s).add (hg.inner s)
  outer := by
    simp_rw [add_mul,contour_add (hf.inner _) (hg.inner _),mul_add]
    exact hf.outer.add hg.outer
  value := by
    simp_rw [add_mul,contour_add (hf.inner _) (hg.inner _),mul_add]
    rw [contour_add hf.outer hg.outer,hf.value,hg.value]

theorem scale_left (hf : Pair f g x) (c : ℂ) :
    Pair (fun s => c * f s) g (c*x) where
  inner := hf.inner
  outer := by simp only [mul_assoc]; exact hf.outer.const_mul _
  value := by simp only [mul_assoc]; rw [contour_mul,hf.value]

theorem scale_right (hf : Pair f g x) (c : ℂ) :
    Pair f (fun s => c * g s) (c*x) where
  inner s := by simp only [mul_assoc]; exact (hf.inner s).const_mul _
  outer := by simp_rw [mul_assoc c,contour_mul c,mul_left_comm _ c]; exact hf.outer.const_mul _
  value := by simp_rw [mul_assoc c,contour_mul c,mul_left_comm _ c]; rw [contour_mul,hf.value]

theorem eval (hf : Pair f g x) :
    contour (fun s => contour (fun t => f s*g t*form s t)) = x := by
  simp_rw [mul_assoc,contour_mul]
  exact hf.value

end Pair

theorem rr {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≤ b) :
    Pair (ramp a) (ramp b) a := by
  have h := pair_ramp (ramp_integrable a) hb
  rw [inverse,inverse,ramp_inverse,ramp_inverse,sub_zero,max_eq_left ha,
    max_eq_right (sub_nonpos.mpr hab),Complex.ofReal_zero,sub_zero] at h
  exact h

theorem cr {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : b ≤ a) :
    Pair (curve a) (ramp b) ((a*b-b^2/2 : ℝ):ℂ) := by
  have h := pair_ramp (curve_integrable a) hb
  rw [inverse,inverse,curve_inverse ha le_rfl,curve_inverse ha hb,sub_zero,
    max_eq_left ha,max_eq_left (sub_nonneg.mpr hab),← Complex.ofReal_sub] at h
  rwa [show a*b-b^2/2 = a^2/2-(a-b)^2/2 by ring]

lemma integral_max_sub {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫ x in Ioc 0 b, max (a-x) 0) = a^2/2 := by
  have hh : Continuous (fun x : ℝ => max (a-x) 0) := by fun_prop
  rw [← intervalIntegral.integral_of_le (ha.trans hab),
    ← intervalIntegral.integral_add_adjacent_intervals (hh.intervalIntegrable 0 a)
      (hh.intervalIntegrable a b)]
  have h0 : (∫ x in (0:ℝ)..a, max (a-x) 0) = ∫ x in (0:ℝ)..a, a-x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le ha] at hx
    exact max_eq_left (sub_nonneg.mpr hx.2)
  have h1 : (∫ x in a..b, max (a-x) 0) = ∫ _x in a..b, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hab] at hx
    exact max_eq_right (sub_nonpos.mpr hx.1)
  rw [h0,h1,intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
    ((show Continuous (fun x : ℝ => x) from continuous_id).intervalIntegrable _ _),
    integral_id,intervalIntegral.integral_const,intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  ring

theorem rc {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Pair (ramp a) (curve b) ((a*b-a^2/2 : ℝ):ℂ) := by
  have h := pair_curve (ramp_integrable a) b
  have hi : Integrable (fun x : ℝ => max (a-x) 0) (volume.restrict (Ioc 0 b)) :=
    (show Continuous (fun x : ℝ => max (a-x) 0) by fun_prop).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  simp only [inverse,ramp_inverse,sub_zero,max_eq_left ha,← Complex.ofReal_sub] at h
  rw [integral_complex_ofReal,integral_sub (integrable_const _) hi,integral_max_sub ha hab,
    setIntegral_const,Measure.real,Real.volume_Ioc,ENNReal.toReal_ofReal
      (by linarith : 0 ≤ b-0),smul_eq_mul,sub_zero,mul_comm b] at h
  exact h

theorem cc {a : ℝ} (ha : 0 ≤ a) : Pair (curve a) (curve a) ((a^3/3 : ℝ):ℂ) := by
  have h := pair_curve (curve_integrable a) a
  have he : (∫ x in Ioc 0 a, inverse (curve a) 0 - inverse (curve a) x) =
      ∫ x in Ioc 0 a, ((a*x-x^2/2:ℝ):ℂ) := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro x hx
    change inverse (curve a) 0 - inverse (curve a) x = ((a*x-x^2/2:ℝ):ℂ)
    rw [inverse,inverse,curve_inverse ha le_rfl,curve_inverse ha hx.1.le,sub_zero,
      max_eq_left ha,max_eq_left (sub_nonneg.mpr hx.2),← Complex.ofReal_sub]
    congr 1
    ring
  rw [he,integral_complex_ofReal,← intervalIntegral.integral_of_le ha,
    intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_div,integral_id,integral_pow] at h
  convert h using 2
  norm_num
  ring

end SpectralChen.Mellin
end
end


/- DivisorMoments.lean -/
section
noncomputable section

namespace SpectralChen.Wave
open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

structure Cut where
  phi : ℝ → ℝ
  stop : ℝ
  pos : 0 ≤ stop
  cont : Continuous phi
  vanish : ∀ x, stop ≤ x → phi x = 0

namespace Cut

def term (f : Cut) (N d : ℕ) : ℝ := (μ d : ℝ) * f.phi (len N d)
def read (f : Cut) (N m : ℕ) : ℝ := ∑ d ∈ m.divisors, f.term N d

def coeff (f g : Cut) (N q : ℕ) : ℝ :=
  ∑ d ∈ q.divisors, ∑ e ∈ q.divisors,
    if Nat.lcm d e = q then f.term N d * g.term N e else 0

def linear (t h : ℝ) (ht : 0 ≤ t) : Cut where
  phi x := max (t-x) 0 / h
  stop := t
  pos := ht
  cont := by fun_prop
  vanish x hx := by simp [max_eq_right (sub_nonpos.mpr hx)]

def pA : Cut := linear a (Real.sqrt a) a_pos.le
def pB : Cut := linear b (Real.sqrt a) b_pos.le
def pU : Cut := linear c (Real.sqrt c) c_pos.le
def pV : Cut where
  phi x := ((alpha-beta*e) * max (e-x) 0 + beta/2 * max (e-x) 0 ^ 2 -
    j * max (c-x) 0) / Real.sqrt c
  stop := e
  pos := c_pos.le.trans c_le_e
  cont := by fun_prop
  vanish x hx := by
    simp [max_eq_right (sub_nonpos.mpr hx),max_eq_right (sub_nonpos.mpr (c_le_e.trans hx))]

lemma linear_read (N : ℕ) {m : ℕ} (hm : m ≠ 0) (t h : ℝ) (ht : 0 ≤ t) :
    (linear t h ht).read N m = X (lengths N m) t / h := by
  simp only [read,term,linear,X_divisors N hm,div_eq_mul_inv,Finset.sum_mul,mul_assoc]

theorem readA (N : ℕ) {m : ℕ} (hm : m ≠ 0) :
    pA.read N m = A (lengths N m) := linear_read N hm _ _ _

theorem readB (N : ℕ) {m : ℕ} (hm : m ≠ 0) :
    pB.read N m = B (lengths N m) := linear_read N hm _ _ _

theorem readU (N : ℕ) {m : ℕ} (hm : m ≠ 0) :
    pU.read N m = U (lengths N m) := linear_read N hm _ _ _

theorem readV (N : ℕ) {m : ℕ} (hm : m ≠ 0) :
    pV.read N m = V (lengths N m) := by
  simp only [V,rawV,X_divisors N hm,Y_divisors N hm,read,term,pV,Finset.mul_sum,
    ← Finset.sum_add_distrib,← Finset.sum_sub_distrib,div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d _
  ring

lemma term_nonzero {f : Cut} {N d : ℕ} (h : f.term N d ≠ 0) :
    Squarefree d ∧ len N d < f.stop := by
  constructor
  · by_contra hn
    apply h
    simp [term,moebius_eq_zero_of_not_squarefree hn]
  · by_contra! hn
    apply h
    simp [term,f.vanish _ hn]

lemma lcm_squarefree {d e : ℕ} (hd : Squarefree d) (he : Squarefree e) :
    Squarefree (Nat.lcm d e) := by
  rw [Nat.squarefree_iff_factorization_le_one (Nat.lcm_ne_zero hd.ne_zero he.ne_zero)]
  intro p
  rw [Nat.factorization_lcm hd.ne_zero he.ne_zero,Finsupp.sup_apply]
  exact sup_le (hd.natFactorization_le_one _) (he.natFactorization_le_one _)

lemma len_lcm (N : ℕ) {d e : ℕ} (hd : d ≠ 0) (he : e ≠ 0) :
    len N (Nat.lcm d e) ≤ len N d + len N e := by
  rw [← len_mul N hd he]
  apply div_le_div_of_nonneg_right _ (Real.log_natCast_nonneg _)
  apply Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero (Nat.lcm_ne_zero hd he))
  exact_mod_cast Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_ne_zero hd)
    (Nat.pos_of_ne_zero he)) (Nat.lcm_dvd_mul _ _)

theorem coeff_support {f g : Cut} {N q : ℕ} (h : f.coeff g N q ≠ 0) :
    Squarefree q ∧ len N q < f.stop + g.stop := by
  unfold coeff at h
  obtain ⟨d,_,hd⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨u,_,hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  split at hu
  · subst q
    obtain ⟨hs,hx⟩ := term_nonzero (left_ne_zero_of_mul hu)
    obtain ⟨ht,hy⟩ := term_nonzero (right_ne_zero_of_mul hu)
    exact ⟨lcm_squarefree hs ht,
      lt_of_le_of_lt (len_lcm N hs.ne_zero ht.ne_zero) (add_lt_add hx hy)⟩
  · contradiction

lemma term_bound (f : Cut) : ∃ B : ℝ, 0 ≤ B ∧ ∀ N d : ℕ, |f.term N d| ≤ B := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := 0) (b := f.stop)).exists_bound_of_continuousOn
      f.cont.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun N d => ?_⟩
  have hm : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n := d))
  rw [term,abs_mul]
  apply le_trans (mul_le_of_le_one_left (abs_nonneg _) hm)
  rcases le_total (len N d) f.stop with hx|hx
  · rw [← Real.norm_eq_abs]
    exact (hC _ ⟨len_nonneg N d,hx⟩).trans (le_max_left _ _)
  · rw [f.vanish _ hx,abs_zero]
    exact le_max_right _ _

theorem coeff_bound (f g : Cut) : ∃ C : ℝ, 0 ≤ C ∧ ∀ N q : ℕ,
    |f.coeff g N q| ≤ C * (q.divisors.card : ℝ)^2 := by
  obtain ⟨B,hB,hf⟩ := f.term_bound
  obtain ⟨D,hD,hg⟩ := g.term_bound
  refine ⟨B*D,mul_nonneg hB hD,fun N q => ?_⟩
  unfold coeff
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  calc
    _ ≤ ∑ _d ∈ q.divisors, ∑ _u ∈ q.divisors, B * D := by
      refine Finset.sum_le_sum fun d _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
      apply Finset.sum_le_sum
      intro u _
      split
      · rw [abs_mul]
        exact mul_le_mul (hf N d) (hg N u) (abs_nonneg _) hB
      · rw [abs_zero]
        exact mul_nonneg hB hD
    _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul]; ring

lemma collect_aux (f g : Cut) (N : ℕ) {q m : ℕ} (hq : q ∈ m.divisors) :
    f.coeff g N q = ∑ d ∈ m.divisors, ∑ u ∈ m.divisors,
      if Nat.lcm d u = q then f.term N d * g.term N u else 0 := by
  have hn := Nat.pos_of_mem_divisors hq
  have hsub : q.divisors ⊆ m.divisors := fun d hd =>
    Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors hd).trans (Nat.dvd_of_mem_divisors hq),
      (Nat.mem_divisors.mp hq).2⟩
  unfold coeff
  trans ∑ d ∈ q.divisors, ∑ u ∈ m.divisors,
    if Nat.lcm d u = q then f.term N d * g.term N u else 0
  · refine Finset.sum_congr rfl fun d _ => Finset.sum_subset hsub ?_
    intro u _ hu
    rw [ite_eq_right]
    intro h
    exact hu (Nat.mem_divisors.mpr ⟨h ▸ Nat.dvd_lcm_right d u,hn.ne'⟩)
  · apply Finset.sum_subset hsub
    intro d _ hd
    refine Finset.sum_eq_zero fun u _ => ite_eq_right ?_
    intro h
    exact hd (Nat.mem_divisors.mpr ⟨h ▸ Nat.dvd_lcm_left d u,hn.ne'⟩)

theorem read_mul (f g : Cut) (N m : ℕ) :
    f.read N m * g.read N m = ∑ q ∈ m.divisors, f.coeff g N q := by
  rw [Finset.sum_congr rfl (fun q (hq : q ∈ m.divisors) => collect_aux f g N hq),
    Finset.sum_comm (s := m.divisors) (t := m.divisors)]
  unfold read
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [Finset.mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hmem : Nat.lcm d u ∈ m.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.lcm_dvd (Nat.dvd_of_mem_divisors hd)
      (Nat.dvd_of_mem_divisors hu), (Nat.mem_divisors.mp hd).2⟩
  simp [hmem]

end Cut
end SpectralChen.Wave
end
end


/- MellinProfiles.lean -/
section
noncomputable section
namespace SpectralChen.Mellin
open MeasureTheory Wave

def hatA (s : ℝ) := (Real.sqrt a : ℂ)⁻¹ * ramp a s
def hatB (s : ℝ) := (Real.sqrt a : ℂ)⁻¹ * ramp b s
def hatU (s : ℝ) := (Real.sqrt c : ℂ)⁻¹ * ramp c s
def hatV (s : ℝ) := (Real.sqrt c : ℂ)⁻¹ *
  ((((alpha-beta*e:ℝ):ℂ) * ramp e s + (beta:ℂ) * curve e s) + (-(j:ℂ)) * ramp c s)

theorem hatA_integrable : Integrable hatA := (ramp_integrable a).const_mul _
theorem hatB_integrable : Integrable hatB := (ramp_integrable b).const_mul _
theorem hatU_integrable : Integrable hatU := (ramp_integrable c).const_mul _
theorem hatV_integrable : Integrable hatV :=
  ((((ramp_integrable e).const_mul ((alpha-beta*e:ℝ):ℂ)).add
    ((curve_integrable e).const_mul (beta:ℂ))).add
    ((ramp_integrable c).const_mul (-(j:ℂ)))).const_mul _

lemma inverse_sum {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (x : ℝ) :
    inverse (fun s => f s+g s) x = inverse f x + inverse g x := by
  unfold inverse
  simp only [add_mul]
  rw [contour_add (inverse_integrable hf x) (inverse_integrable hg x)]

lemma inverse_scale (u : ℂ) (f : ℝ → ℂ) (x : ℝ) :
    inverse (fun s => u*f s) x = u*inverse f x := by
  unfold inverse
  simp only [mul_assoc]
  rw [contour_mul]

theorem hatA_inverse {x : ℝ} (_hx : 0 ≤ x) : inverse hatA x = (Cut.pA.phi x : ℂ) := by
  unfold hatA
  rw [inverse_scale,inverse,ramp_inverse]
  simp [Cut.pA,Cut.linear,div_eq_mul_inv,mul_comm]

theorem hatB_inverse {x : ℝ} (_hx : 0 ≤ x) : inverse hatB x = (Cut.pB.phi x : ℂ) := by
  unfold hatB
  rw [inverse_scale,inverse,ramp_inverse]
  simp [Cut.pB,Cut.linear,div_eq_mul_inv,mul_comm]

theorem hatU_inverse {x : ℝ} (_hx : 0 ≤ x) : inverse hatU x = (Cut.pU.phi x : ℂ) := by
  unfold hatU
  rw [inverse_scale,inverse,ramp_inverse]
  simp [Cut.pU,Cut.linear,div_eq_mul_inv,mul_comm]

theorem hatV_inverse {x : ℝ} (hx : 0 ≤ x) : inverse hatV x = (Cut.pV.phi x : ℂ) := by
  unfold hatV
  have h₁ := (ramp_integrable e).const_mul ((alpha-beta*e:ℝ):ℂ)
  have h₂ := (curve_integrable e).const_mul (beta:ℂ)
  have h₃ := (ramp_integrable c).const_mul (-(j:ℂ))
  have h12 : Integrable (fun s => ((alpha-beta*e:ℝ):ℂ)*ramp e s + (beta:ℂ)*curve e s) :=
    h₁.add h₂
  rw [inverse_scale,inverse_sum h12 h₃,inverse_sum h₁ h₂,
    inverse_scale,inverse_scale,inverse_scale]
  unfold inverse
  rw [ramp_inverse,curve_inverse (c_pos.le.trans c_le_e) hx,ramp_inverse]
  simp only [Cut.pV]
  push_cast
  ring

lemma sqrt_sq {r : ℝ} (hr : 0 < r) (x : ℂ) :
    (Real.sqrt r : ℂ)⁻¹*((Real.sqrt r : ℂ)⁻¹*x) = x/(r:ℂ) := by
  rw [← mul_assoc,← mul_inv,← Complex.ofReal_mul,Real.mul_self_sqrt hr.le,
    mul_comm,div_eq_mul_inv]

theorem pairAA : Pair hatA hatA 1 := by
  have h := ((rr a_pos.le a_pos.le le_rfl).scale_left (Real.sqrt a : ℂ)⁻¹).scale_right
    (Real.sqrt a : ℂ)⁻¹
  rw [sqrt_sq a_pos,div_self (by exact_mod_cast a_pos.ne')] at h
  exact h

theorem pairAB : Pair hatA hatB 1 := by
  have h := ((rr a_pos.le b_pos.le (by norm_num [a,b,gap])).scale_left
    (Real.sqrt a : ℂ)⁻¹).scale_right (Real.sqrt a : ℂ)⁻¹
  rw [sqrt_sq a_pos,div_self (by exact_mod_cast a_pos.ne')] at h
  exact h

theorem pairUU : Pair hatU hatU 1 := by
  have h := ((rr c_pos.le c_pos.le le_rfl).scale_left (Real.sqrt c : ℂ)⁻¹).scale_right
    (Real.sqrt c : ℂ)⁻¹
  rw [sqrt_sq c_pos,div_self (by exact_mod_cast c_pos.ne')] at h
  exact h

theorem pairBB : Pair hatB hatB ((b/a:ℝ):ℂ) := by
  have h := ((rr b_pos.le b_pos.le le_rfl).scale_left (Real.sqrt a : ℂ)⁻¹).scale_right
    (Real.sqrt a : ℂ)⁻¹
  rw [sqrt_sq a_pos] at h
  rw [Complex.ofReal_div]
  exact h

lemma rr_rev {x y : ℝ} (hy : 0 ≤ y) (h : y ≤ x) :
    Pair (ramp x) (ramp y) y := by
  have hh := pair_ramp (ramp_integrable x) hy
  rw [inverse,inverse,ramp_inverse,ramp_inverse,sub_zero,max_eq_left (hy.trans h),
    max_eq_left (sub_nonneg.mpr h),← Complex.ofReal_sub,sub_sub_cancel] at hh
  exact hh

def rawHat (s : ℝ) :=
  (((alpha-beta*e:ℝ):ℂ) * ramp e s + (beta:ℂ) * curve e s) + (-(j:ℂ)) * ramp c s

def combine (x y z : ℂ) := ((alpha-beta*e:ℝ):ℂ)*x + (beta:ℂ)*y + (-(j:ℂ))*z

lemma right_comb {f : ℝ → ℂ} {x y z : ℂ} (h : Pair f (ramp e) x)
    (h' : Pair f (curve e) y) (h'' : Pair f (ramp c) z) :
    Pair f rawHat (combine x y z) :=
  ((h.scale_right _).add_right (h'.scale_right _)).add_right (h''.scale_right _)

lemma left_comb {f : ℝ → ℂ} {x y z : ℂ} (h : Pair (ramp e) f x)
    (h' : Pair (curve e) f y) (h'' : Pair (ramp c) f z) :
    Pair rawHat f (combine x y z) :=
  ((h.scale_left _).add_left (h'.scale_left _)).add_left (h''.scale_left _)

theorem pairUV : Pair hatU hatV 1 := by
  have he := c_pos.le.trans c_le_e
  have h := ((right_comb (rr c_pos.le he c_le_e) (rc c_pos.le c_le_e)
    (rr c_pos.le c_pos.le le_rfl)).scale_left (Real.sqrt c : ℂ)⁻¹).scale_right (Real.sqrt c : ℂ)⁻¹
  rw [sqrt_sq c_pos] at h
  convert h using 1 <;> try rfl
  unfold combine alpha
  push_cast
  have hc : (c:ℂ) ≠ 0 := by exact_mod_cast c_pos.ne'
  field_simp
  ring

theorem pairVV : Pair hatV hatV (Shape.K:ℂ) := by
  have he := c_pos.le.trans c_le_e
  have h₁ := right_comb (rr he he le_rfl) (rc he le_rfl) (rr_rev c_pos.le c_le_e)
  have h₂ := right_comb (cr he he le_rfl) (cc he) (cr he c_pos.le c_le_e)
  have h₃ := right_comb (rr c_pos.le he c_le_e) (rc c_pos.le c_le_e)
    (rr c_pos.le c_pos.le le_rfl)
  have h := ((left_comb h₁ h₂ h₃).scale_left
    (Real.sqrt c : ℂ)⁻¹).scale_right (Real.sqrt c : ℂ)⁻¹
  rw [sqrt_sq c_pos] at h
  convert h using 1 <;> try rfl
  unfold combine Shape.K Shape.normAt
  push_cast
  ring

end SpectralChen.Mellin
end
end


/- MellinMean.lean -/
section
noncomputable section
namespace SpectralChen.Mellin
open Filter
open scoped Topology

def R₀ (t : ℝ) (x y : ℂ) := (1+(t:ℂ)*B x y)/Zp t x y

lemma Local.R₀_delta {t : ℝ} {x y : ℂ} (h : Local t x y) :
    ‖R₀ t x y - 1‖ ≤ 4*t^2*‖S x y‖ := by
  have hid : R₀ t x y-1 = -(t:ℂ)^2*S x y*(x*y)/D t x y := by
    rw [R₀,Zp,div_div_eq_mul_div,div_sub_one h.D_ne]
    unfold D S B
    ring
  rw [hid,norm_div,norm_mul,norm_mul,norm_neg,norm_pow,Complex.norm_real,
    Real.norm_of_nonneg h.nonneg]
  apply (div_le_iff₀ (by linarith [h.D_lower] : 0 < ‖D t x y‖)).mpr
  have hxy : ‖x*y‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) h.left).trans h.right
  calc
    _ ≤ t^2*‖S x y‖ := mul_le_of_le_one_right (by positivity) hxy
    _ = 4*t^2*‖S x y‖*(1/4) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h.D_lower (by positivity)

def meanTerm (N : ℕ) (u v : ℂ) (p : Nat.Primes) : ℂ :=
  if p.val ∣ N then 1 else R₀ (1/p.val) (phase p u) (phase p v)
def meanTail (N : ℕ) (u v : ℂ) := ∏' p, meanTerm N u v p
def meanResidue (N : ℕ) (u v : ℂ) := (Kernel.single u v).part N * meanTail N u v
def raw₀ (N : ℕ) (u v : ℂ) (p : Nat.Primes) : ℂ :=
  if p.val ∣ N then 1 else 1 + Bp p u v / p
def K₀ (N : ℕ) (u v : ℂ) := (N.totient:ℂ) / N * ∏' p, raw₀ N u v p

variable {N : ℕ} {u v : ℂ}

lemma mean_bound (N : ℕ) (hu : 0 ≤ u.re) (hv : 0 ≤ v.re) (p : Nat.Primes) :
    ‖meanTerm N u v p-1‖ ≤ Kernel.major p := by
  have h := phase_local p.prop.two_le hu hv
  unfold meanTerm Kernel.major
  split
  · simp only [sub_self,norm_zero]; positivity
  apply h.R₀_delta.trans
  apply le_trans (mul_le_mul_of_nonneg_left h.S_bound (by positivity))
  rw [div_pow,one_pow]
  linarith only [show 0 ≤ 1/(p:ℝ)^2 by positivity]

lemma mean_multipliable (N : ℕ) (hu : 0 ≤ u.re) (hv : 0 ≤ v.re) :
    Multipliable (meanTerm N u v) := by
  have hs := Kernel.major_summable.of_nonneg_of_le (fun _ => norm_nonneg _) (mean_bound N hu hv)
  simpa using multipliable_one_add_of_summable hs

theorem mean_vertical : ∀ᶠ N : ℕ in atTop, ∀ u v : ℂ, 0 ≤ u.re → 0 ≤ v.re →
    ‖meanResidue N u v‖ ≤ Kernel.lineBound N * Kernel.tailConstant := by
  filter_upwards [Kernel.part_vertical] with N hN
  intro u v hu hv
  rw [meanResidue,norm_mul]
  have h := hN (.single u v) ⟨hu,hv⟩
  apply mul_le_mul h _ (norm_nonneg _) ((norm_nonneg _).trans h)
  apply le_of_tendsto (Tendsto.norm (mean_multipliable N hu hv).hasProd)
  filter_upwards with s
  apply (Kernel.prod_norm s _).trans
  exact Real.exp_le_exp.mpr ((Finset.sum_le_sum fun p _ => mean_bound N hu hv p).trans
    (Kernel.major_summable.sum_le_tsum s (by intros; unfold Kernel.major; positivity)))

theorem mean_product (hN : N ≠ 0) (hu : 0 < u.re) (hv : 0 < v.re) :
    HasProd (fun p => raw₀ N u v p * tot N p) (meanResidue N u v * Z u v) := by
  have ha := primes_of_modulus hN (fun p => A (1/p) (phase p u) (phase p v))
  have hb := (mean_multipliable N hu.le hv.le).hasProd
  apply ((ha.mul hb).mul (Z_product hu hv)).congr_fun
  intro p
  have h := phase_local p.prop.two_le hu.le hv.le
  by_cases hp : p.val ∣ N
  · simp only [raw₀,tot,meanTerm,hp,ite_true,one_mul,mul_one,h.A_cancel]
    simp
  · simp only [raw₀,tot,meanTerm,hp,ite_false,one_mul,mul_one,R₀,div_mul_cancel₀ _ h.Zp_ne,Bp]
    simp [div_eq_mul_inv,mul_comm]

theorem K₀_eq (hN : N ≠ 0) (hu : 0 < u.re) (hv : 0 < v.re) :
    K₀ N u v = meanResidue N u v * Z u v := by
  have h : (N.totient:ℂ)/N ≠ 0 := div_ne_zero
    (by exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hN)).ne')
    (by exact_mod_cast hN)
  have hc := (mean_product hN hu hv).div₀ (tot_product hN) h
  have heq := hc.congr_fun (g := raw₀ N u v)
    (fun p => (mul_div_cancel_right₀ _ (tot_ne N p)).symm)
  rw [K₀,heq.tprod_eq,mul_div_cancel₀ _ h]

variable {ι : Type*} {l : Filter ι} {n : ι → ℕ}

theorem mean_limit {a b : ι → ℂ} (h : Tendsto n l atTop)
    (ha : ∀ᶠ i in l, Central (Real.log (n i)) (a i))
    (hb : ∀ᶠ i in l, Central (Real.log (n i)) (b i)) :
    Tendsto (fun i => meanResidue (n i) (a i) (b i)) l (𝓝 1) := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp h)
  have hc (p : Nat.Primes) : Tendsto (fun i => meanTerm (n i) (a i) (b i) p-1) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (g := fun i => 4*(1/(p:ℝ))^2*16*Real.log p^2/Real.log (n i))
      (Eventually.of_forall fun _ => norm_nonneg _)
    · filter_upwards [ha,hb,hl.eventually (eventually_gt_atTop 0)] with i hi hj ht
      change 0 < Real.log (n i) at ht
      unfold meanTerm
      split
      · rw [sub_self,norm_zero]; positivity
      apply (phase_local p.prop.two_le hi.1 hj.1).R₀_delta.trans
      apply le_trans (mul_le_mul_of_nonneg_left (center_S p ht hi hj) (by positivity))
      exact le_of_eq (by ring)
    · exact tendsto_const_nhds.div_atTop hl
  have hd := tendsto_tprod_one_add_of_dominated_convergence
    (f := fun i p => meanTerm (n i) (a i) (b i) p - 1) (g := fun _ => 0)
    Kernel.major_summable hc ((ha.and hb).mono fun i hi => mean_bound (n i) hi.1.1 hi.2.1)
  have he := Kernel.part_limit (K := fun i => .single (a i) (b i)) h (ha.and hb)
  simpa [meanResidue,meanTail] using he.mul hd

theorem K₀_limit (h : Tendsto n l atTop) (s t : ℝ) :
    Tendsto (fun i => (Real.log (n i) : ℂ)*K₀ (n i) (shift (n i) s) (shift (n i) t))
      l (𝓝 (form s t)) := by
  have ht := (mean_limit h (shift_small h s) (shift_small h t)).mul (shift_Z h s t)
  rw [one_mul] at ht
  apply ht.congr'
  filter_upwards [h.eventually (eventually_gt_atTop 1)] with i hn
  rw [K₀_eq (by omega) (shift_pos hn s) (shift_pos hn t)]
  ring

end SpectralChen.Mellin
end
end
