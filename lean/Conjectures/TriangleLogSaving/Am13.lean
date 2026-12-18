import Mathlib
namespace AM
open Finset

private theorem row_one {m : ℕ} (d : Fin m → ℝ) {δ : ℝ} (hd : 0 < δ)
    (hs : ∀ i j, i ≠ j → δ ≤ |d i - d j|) (s : Finset (Fin m)) (z : ℝ)
    (hz : δ ≤ z) (hl : ∀ j ∈ s, z ≤ d j) :
    (∑ j ∈ s, 1 / d j ^ 2) ≤ 2 / (δ * z) := by
  induction s using Finset.strongInductionOn generalizing z with
  | _ s ih =>
    have hz0 : 0 < z := hd.trans_le hz
    by_cases hne : s.Nonempty
    swap
    · rw [not_nonempty_iff_eq_empty.mp hne, sum_empty]
      positivity
    obtain ⟨i, hi, hmin⟩ := exists_min_image s d hne
    have hiz := hl i hi
    have he : ∀ j ∈ s.erase i, z + δ ≤ d j := by
      intro j hj
      obtain ⟨hji, hj'⟩ := mem_erase.mp hj
      have hs' := hs j i hji
      rw [abs_of_nonneg (sub_nonneg.mpr (hmin j hj'))] at hs'
      linarith
    rw [← add_sum_erase s _ hi]
    have hrec := ih _ (erase_ssubset hi) (z + δ) (by linarith) he
    have hi' : 1 / d i ^ 2 ≤ 1 / z ^ 2 := by gcongr
    refine (add_le_add hi' hrec).trans ?_
    field_simp
    nlinarith

theorem row {m : ℕ} (γ : Fin m → ℝ) {δ : ℝ} (hd : 0 < δ)
    (hs : ∀ i j, i ≠ j → δ ≤ |γ i - γ j|) (i : Fin m) :
    (∑ j : Fin m, 1 / (γ i - γ j)^2) ≤ 4 / δ^2 := by
  let L := univ.filter (fun j => γ j < γ i)
  let R := univ.filter (fun j => γ i < γ j)
  have hl : ∀ j ∈ L, δ ≤ γ i - γ j := by
    intro j hj
    have h := (mem_filter.mp hj).2
    simpa only [abs_of_pos (sub_pos.mpr h)] using hs i j (fun e => h.ne (congrArg γ e.symm))
  have hr : ∀ j ∈ R, δ ≤ γ j - γ i := by
    intro j hj
    have h := (mem_filter.mp hj).2
    simpa only [abs_of_pos (sub_pos.mpr h)] using hs j i (fun e => h.ne (congrArg γ e.symm))
  have ha := row_one (fun j => γ i - γ j) hd
    (fun j k h => by simpa only [sub_sub_sub_cancel_left] using hs k j h.symm) L δ le_rfl hl
  have hb := row_one (fun j => γ j - γ i) hd
    (fun j k h => by simpa only [sub_sub_sub_cancel_right] using hs j k h) R δ le_rfl hr
  have hsum : (∑ j : Fin m, 1 / (γ i - γ j)^2) =
      (∑ j ∈ L, 1 / (γ i - γ j)^2) + (∑ j ∈ R, 1 / (γ j - γ i)^2) := by
    unfold L R
    rw [sum_filter, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl ?_
    intro j _
    rcases lt_trichotomy (γ i) (γ j) with h | h | h
    · simp [h, not_lt.mpr h.le, sub_sq_comm (γ i) (γ j)]
    · simp [h]
    · simp [h, not_lt.mpr h.le]
  rw [hsum]
  refine (add_le_add ha hb).trans_eq ?_
  ring

theorem offquad {m : ℕ} (γ : Fin m → ℝ) (x : Fin m → ℂ) {δ : ℝ} (hd : 0 < δ)
    (hs : ∀ i j, i ≠ j → δ ≤ |γ i - γ j|) :
    (∑ i : Fin m, ∑ j : Fin m, ‖x i‖ * ‖x j‖ * (4 / (γ i - γ j)^2)) ≤
      (16 / δ^2) * ∑ i : Fin m, ‖x i‖^2 := by
  let F := fun i j => (2 * ‖x i‖ ^ 2) * (1 / (γ i - γ j)^2)
  have hf : (∑ i : Fin m, ∑ j : Fin m, F i j) ≤ (8 / δ^2) * ∑ i : Fin m, ‖x i‖^2 := by
    rw [mul_sum]
    refine sum_le_sum ?_
    intro i _
    unfold F
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (row γ hd hs i) (by positivity : 0 ≤ 2 * ‖x i‖ ^ 2)).trans_eq ?_
    ring
  calc
    _ ≤ ∑ i : Fin m, ∑ j : Fin m, (F i j + F j i) := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      unfold F
      rw [sub_sq_comm (γ j) (γ i)]
      have h : 4 * (‖x i‖ * ‖x j‖) ≤ 2 * ‖x i‖ ^ 2 + 2 * ‖x j‖ ^ 2 := by
        nlinarith [sq_nonneg (‖x i‖ - ‖x j‖)]
      convert mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 1 / (γ i - γ j)^2) using 1 <;> ring
    _ = (∑ i : Fin m, ∑ j : Fin m, F i j) + (∑ j : Fin m, ∑ i : Fin m, F i j) := by
      simp only [sum_add_distrib]
    _ ≤ _ := by
      rw [sum_comm (f := fun j i => F i j)]
      exact (add_le_add hf hf).trans_eq (by ring)

end AM

namespace AM

lemma log_window {r : ℝ} (hr : 0 < r) :
    (r+1)⁻¹ ≤ Real.log (r+1)-Real.log r ∧ Real.log (r+1)-Real.log r ≤ r⁻¹ := by
  have hp : 0 < r+1 := by linarith
  have ha := Real.log_le_sub_one_of_pos (div_pos hr hp)
  have hb := Real.log_le_sub_one_of_pos (div_pos hp hr)
  rw [Real.log_div hr.ne' hp.ne',show r/(r+1)-1 = -(r+1)⁻¹ by field_simp;ring] at ha
  rw [Real.log_div hp.ne' hr.ne',show (r+1)/r-1 = r⁻¹ by field_simp;ring] at hb
  exact ⟨by linarith,hb⟩

theorem log_le_sum {K : ℕ} (hK : 1 ≤ K) :
    Real.log ((K:ℝ)+1) ≤ ∑ n ∈ Finset.Icc 1 K, (n : ℝ)⁻¹ := by
  induction K, hK using Nat.le_induction with
  | base =>
    simpa using (log_window (show (0:ℝ)<1 by norm_num)).2
  | succ n _ ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Nat.cast_succ]
    linarith [(log_window (show (0:ℝ) < n+1 by positivity)).2]

lemma lip_interval (f : ℝ → ℝ) (L : ℝ) (hc : Continuous f)
    (hl : ∀ a b, |f a - f b| ≤ L * |a-b|) (a b : ℝ) (hab : a ≤ b) :
    (b-a)*f a - L*(b-a)^2/2 ≤ ∫ t in a..b, f t := by
  have g (t : ℝ) (ht : t ∈ Set.Icc a b) : (f a+L*a)-L*t ≤ f t := by
    have h := hl a t
    rw [abs_of_nonpos (sub_nonpos.mpr ht.1)] at h
    linarith [(le_abs_self (f a-f t)).trans h]
  have gc : Continuous (fun t : ℝ => (f a+L*a)-L*t) := by fun_prop
  apply le_trans _ (intervalIntegral.integral_mono_on hab (gc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _) g)
  have gl : Continuous (fun t : ℝ => L*t) := by fun_prop
  rw [intervalIntegral.integral_sub intervalIntegrable_const (gl.intervalIntegrable _ _),
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,integral_id,smul_eq_mul]
  exact le_of_eq (by ring)

lemma disc_step (f : ℝ → ℝ) (L M : ℝ) (hc : Continuous f) (h0 : ∀ t, 0 ≤ f t) (hM : ∀ t, f t ≤ M)
    (hL : 0 ≤ L) (hl : ∀ a b, |f a - f b| ≤ L * |a-b|) {r : ℝ} (hr : 0 < r) :
    (r+1)⁻¹ * f (Real.log (r+1)) ≤ (∫ t in Real.log (r+1)..Real.log (r+1+1), f t) +
      M*((r+1)⁻¹-(r+1+1)⁻¹) + L/2*(r⁻¹-(r+1)⁻¹) := by
  have hp : 0 < r+1 := by linarith
  have hh := log_window hp
  let a := Real.log (r+1)
  let b := Real.log (r+1+1)
  have hd : 0 ≤ b-a := (show 0 ≤ (r+1+1)⁻¹ by positivity).trans hh.1
  have hs : (b-a)^2 ≤ r⁻¹ - (r+1)⁻¹ := by
    apply (pow_le_pow_left₀ hd hh.2 2).trans
    rw [inv_sub_inv hr.ne' hp.ne',show r+1-r = 1 by ring,inv_pow,← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have h₁ := mul_le_mul (show (r+1)⁻¹-(b-a) ≤ (r+1)⁻¹-(r+1+1)⁻¹ from sub_le_sub_left hh.1 _)
    (hM a) (h0 a) (by linarith [hh.1,hh.2] : 0 ≤ (r+1)⁻¹-(r+1+1)⁻¹)
  have h₂ := mul_le_mul_of_nonneg_left hs hL
  have h₃ := lip_interval f L hc hl a b (sub_nonneg.mp hd)
  dsimp [a,b] at *
  linarith

theorem disc {K : ℕ} (f : ℝ → ℝ) (L M : ℝ) (hK : 1 ≤ K) (hc : Continuous f)
    (h0 : ∀ t, 0 ≤ f t) (hM : ∀ t, f t ≤ M) (hL : 0 ≤ L)
    (hl : ∀ a b, |f a - f b| ≤ L * |a-b|) :
    (∑ n ∈ Finset.Icc 1 K, (n : ℝ)⁻¹ * f (Real.log n)) ≤
    (∫ t in (0:ℝ)..Real.log ((K:ℝ)+1), f t) + 2*M + L/2 := by
  have hm := (h0 0).trans (hM 0)
  have h : (∑ n ∈ Finset.Icc 1 K, (n : ℝ)⁻¹ * f (Real.log n)) ≤
      (∫ t in (0:ℝ)..Real.log ((K:ℝ)+1), f t) + 2*M + L/2 -
      M*((K:ℝ)+1)⁻¹ - L/2*(K:ℝ)⁻¹ := by
    induction K, hK using Nat.le_induction with
    | base =>
      have hi := intervalIntegral.integral_nonneg (μ:=MeasureTheory.volume)
        (Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num)) (f:=f) (fun u _ => h0 u)
      norm_num
      linarith [hM 0]
    | succ n hn ih =>
      rw [Finset.sum_Icc_succ_top (by omega),Nat.cast_succ]
      have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn
      have hi := disc_step f L M hc h0 hM hL hl hn0
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable 0 (Real.log (n+1:ℝ))) (hc.intervalIntegrable _ _)]
      linarith
  exact h.trans (by have h₁ : 0 ≤ M*((K:ℝ)+1)⁻¹ := by positivity
                    have h₂ : 0 ≤ L/2*(K:ℝ)⁻¹ := by positivity
                    linarith)

end AM



/- A short averaged extension of the interval gives a product of two
   oscillatory integrals. Its off-diagonal decay is quadratic. -/
namespace AM
noncomputable section
open Finset MeasureTheory
open scoped ComplexConjugate

def ph (d t : ℝ) : ℂ := Complex.exp (-(d : ℂ) * Complex.I * (t : ℂ))

theorem cph (d : ℝ) : Continuous (ph d) := by unfold ph; fun_prop

theorem nph (d t : ℝ) : ‖ph d t‖ = 1 := by
  unfold ph
  rw [show -(d : ℂ) * Complex.I * t = ((-(d * t) : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem chph (d a b : ℝ) :
    (∫ t in a..b, ph d t) * (-(d : ℂ) * Complex.I) = ph d b - ph d a := by
  rw [← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := ph d) (fun t _ => ?_)
    (((cph d).mul continuous_const).intervalIntegrable _ _)
  simpa only [Complex.ofReal_one, mul_one] using! (((hasDerivAt_id' t).ofReal_comp.const_mul (-(d:ℂ)*Complex.I)).cexp)

theorem phL (d a b : ℝ) : ‖ph d a - ph d b‖ ≤ |d| * |a-b| := by
  rw [← chph, norm_mul, norm_mul, norm_neg, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs, mul_comm]
  have h : ‖∫ t in b..a, ph d t‖ ≤ 1 * |a-b| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (fun t _ => le_of_eq (nph _ _))
  rw [one_mul] at h
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

def osc (d T : ℝ) : ℂ := ∫ t in 0..T, ph d t

theorem nosc {d : ℝ} (hd : d ≠ 0) (T : ℝ) : ‖osc d T‖ ≤ 2 / |d| := by
  apply (le_div_iff₀ (abs_pos.mpr hd)).2
  have h := norm_sub_le (ph d T) (ph d 0)
  rw [← chph, norm_mul, norm_mul, norm_neg, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs, nph, nph] at h
  simpa [osc, one_add_one_eq_two] using h

variable {m : ℕ} (γ : Fin m → ℝ) (x : Fin m → ℂ)

def wave (t : ℝ) : ℝ := ‖∑ i : Fin m, x i * ph (γ i) t‖ ^ 2

theorem cw : Continuous (wave γ x) := by unfold wave ph; fun_prop

theorem wnn (t : ℝ) : 0 ≤ wave γ x t := sq_nonneg _

theorem exw (t : ℝ) : (wave γ x t : ℂ) =
    ∑ i : Fin m, ∑ j : Fin m, x i * conj (x j) * ph (γ i - γ j) t := by
  unfold wave
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, sum_mul]
  refine sum_congr rfl (fun i _ => ?_)
  rw [mul_sum]
  refine sum_congr rfl (fun j _ => ?_)
  unfold ph
  rw [map_mul, ← Complex.exp_conj, mul_mul_mul_comm, ← Complex.exp_add]
  simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_sub]
  congr 2
  ring

theorem absMass : (∑ i : Fin m, ‖x i‖) * (∑ i : Fin m, ‖x i‖) ≤
    (m : ℝ) * ∑ i : Fin m, ‖x i‖ ^ 2 := by
  simpa [sq, mul_comm] using
    (Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
      (fun _ => (1 : ℝ)) (fun i => ‖x i‖))

theorem wle (t : ℝ) :
    wave γ x t ≤ (m : ℝ) * ∑ i : Fin m, ‖x i‖ ^ 2 := by
  apply le_trans _ (absMass x)
  have h := norm_sum_le univ (fun i => x i * ph (γ i) t)
  simp only [norm_mul, nph, mul_one] at h
  unfold wave
  rw [sq]
  exact mul_self_le_mul_self (norm_nonneg _) h

theorem wLip {lam : ℝ} (hl : 0 ≤ lam)
    (hw : ∀ i j : Fin m, |γ i - γ j| ≤ lam) (a b : ℝ) :
    |wave γ x a - wave γ x b| ≤
      (lam * ((m : ℝ) * ∑ i : Fin m, ‖x i‖ ^ 2)) * |a-b| := by
  let y := fun i j => x i * conj (x j)
  have ha : |wave γ x a - wave γ x b| =
      ‖∑ i : Fin m, ∑ j : Fin m, y i j * (ph (γ i-γ j) a - ph (γ i-γ j) b)‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, exw, exw]
    simp only [y, mul_sub, sum_sub_distrib]
  rw [ha]
  calc
    _ ≤ ∑ i : Fin m, ∑ j : Fin m, ‖x i‖ * ‖x j‖ * (lam * |a-b|) := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun i _ =>
        (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_))
      simp only [y, norm_mul, Complex.norm_conj]
      exact mul_le_mul_of_nonneg_left ((phL _ _ _).trans
        (mul_le_mul_of_nonneg_right (hw i j) (abs_nonneg _))) (by positivity)
    _ = (∑ i : Fin m, ‖x i‖) * (∑ j : Fin m, ‖x j‖) * (lam * |a-b|) := by
      simp only [← sum_mul, ← mul_sum]
    _ ≤ ((m : ℝ) * ∑ i : Fin m, ‖x i‖ ^ 2) * (lam * |a-b|) :=
      mul_le_mul_of_nonneg_right (absMass x) (by positivity)
    _ = _ := by ring

theorem pushInt (a b : ℝ) (f : Fin m → Fin m → ℝ → ℂ)
    (hf : ∀ i j, Continuous (f i j)) :
    (∫ t in a..b, ∑ i : Fin m, ∑ j : Fin m, f i j t) =
      ∑ i : Fin m, ∑ j : Fin m, ∫ t in a..b, f i j t := by
  rw [intervalIntegral.integral_finsetSum (f := fun i t => ∑ j, f i j t)
    (fun i _ => (continuous_finsetSum _ (fun j _ => hf i j)).intervalIntegrable _ _)]
  exact sum_congr rfl fun i _ => intervalIntegral.integral_finsetSum
    (fun j _ => (hf i j).intervalIntegrable _ _)

def avg (A s : ℝ) : ℝ := ∫ t in 0..A, wave γ x (t-s)

theorem avgExp (A s : ℝ) : (avg γ x A s : ℂ) = ∑ i : Fin m, ∑ j : Fin m,
    x i * conj (x j) * osc (γ i-γ j) A * ph (-(γ i-γ j)) s := by
  have hi : Continuous (fun t => wave γ x (t-s)) :=
    (cw γ x).comp (continuous_id'.sub continuous_const)
  let f (i j : Fin m) (t : ℝ) :=
    x i * conj (x j) * ph (γ i-γ j) t * ph (-(γ i-γ j)) s
  have he : ∀ t, Complex.ofRealCLM (wave γ x (t-s)) = ∑ i, ∑ j, f i j t := by
    intro t
    change (wave γ x (t-s) : ℂ) = _
    rw [exw]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    unfold f ph
    rw [mul_assoc (x i * conj (x j)), ← Complex.exp_add]
    rw [Complex.ofReal_neg, Complex.ofReal_sub t]
    congr 2
    ring
  unfold avg
  change Complex.ofRealCLM (∫ t in 0..A, wave γ x (t-s)) = _
  rw [← Complex.ofRealCLM.intervalIntegral_comp_comm (hi.intervalIntegrable _ _)]
  simp only [he]
  rw [pushInt _ _ f (fun i j => (continuous_const.mul (cph _)).mul continuous_const)]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  unfold f osc
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]

theorem cavg (A : ℝ) : Continuous (avg γ x A) := by
  have hc : Continuous (fun s => (avg γ x A s : ℂ)) := by
    simp only [avgExp]
    exact continuous_finsetSum _ (fun i _ =>
      continuous_finsetSum _ (fun j _ => continuous_const.mul (cph _)))
  exact Complex.continuous_re.comp hc

theorem doubleExp (A h : ℝ) :
    Complex.ofReal (∫ s in 0..h, avg γ x A s) = ∑ i : Fin m, ∑ j : Fin m,
      x i * conj (x j) * osc (γ i-γ j) A * osc (-(γ i-γ j)) h := by
  change Complex.ofRealCLM (∫ s in 0..h, avg γ x A s) = _
  rw [← Complex.ofRealCLM.intervalIntegral_comp_comm ((cavg γ x A).intervalIntegrable _ _)]
  change (∫ s in 0..h, (avg γ x A s : ℂ)) = _
  simp only [avgExp]
  let f (i j : Fin m) (s : ℝ) :=
    x i * conj (x j) * osc (γ i-γ j) A * ph (-(γ i-γ j)) s
  rw [pushInt _ _ f (fun i j => continuous_const.mul (cph _))]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  unfold f
  rw [intervalIntegral.integral_const_mul]
  rfl

theorem nosc0 {T : ℝ} (ht : 0 ≤ T) : ‖osc 0 T‖ = T := by
  simp [osc, ph, intervalIntegral.integral_const, abs_of_nonneg ht]

theorem kernel {A h d : ℝ} (ha : 0 ≤ A) (hh : 0 ≤ h) (p q : ℂ) :
    ‖p * conj q * osc d A * osc (-d) h‖ ≤
      (if d = 0 then ‖p‖ * ‖q‖ * A * h else 0) +
      ‖p‖ * ‖q‖ * (4 / d ^ 2) := by
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj]
  by_cases hd : d = 0
  · subst d; simp [nosc0 ha, nosc0 hh]
  rw [ite_eq_right hd, zero_add, mul_assoc (‖p‖ * ‖q‖)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  apply (mul_le_mul (nosc hd A) (nosc (neg_ne_zero.mpr hd) h)
    (norm_nonneg _) (by positivity)).trans
  rw [abs_neg, div_mul_div_comm, ← sq |d|, sq_abs]
  norm_num

theorem doubleBound {A h δ : ℝ} (ha : 0 ≤ A) (hh : 0 ≤ h) (hd : 0 < δ)
    (hs : ∀ i j, i ≠ j → δ ≤ |γ i - γ j|) :
    (∫ s in 0..h, avg γ x A s) ≤
      (A * h + 16 / δ ^ 2) * ∑ i : Fin m, ‖x i‖ ^ 2 := by
  have he : ∀ i j, γ i - γ j = 0 ↔ i = j := by
    refine fun i j => ⟨fun hz => ?_, fun hij => by rw [hij, sub_self]⟩
    by_contra hn
    have hc := hs i j hn
    rw [hz, abs_zero] at hc
    exact hd.not_ge hc
  apply (le_abs_self _).trans
  rw [← Real.norm_eq_abs, ← Complex.norm_real, doubleExp]
  calc
    _ ≤ ∑ i : Fin m, ∑ j : Fin m,
        ((if γ i - γ j = 0 then ‖x i‖ * ‖x j‖ * A * h else 0)
        + ‖x i‖ * ‖x j‖ * (4 / (γ i - γ j)^2)) := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun i _ =>
        (norm_sum_le _ _).trans (sum_le_sum fun j _ => kernel ha hh _ _))
    _ ≤ _ := by
      simp only [sum_add_distrib, he, sum_ite_eq, mem_univ, ite_true]
      rw [add_mul]
      exact add_le_add (by rw [mul_sum]; exact le_of_eq (sum_congr rfl (fun i _ => by ring)))
        (offquad γ x hd hs)

theorem continuous_est {T δ : ℝ} (ht : 0 ≤ T) (hd : 0 < δ)
    (hs : ∀ i j, i ≠ j → δ ≤ |γ i - γ j|) :
    (∫ t in 0..T, wave γ x t) ≤ (T + 3 * Real.pi / δ) * ∑ i : Fin m, ‖x i‖ ^ 2 := by
  let h := 4 / δ
  have hh : 0 < h := by unfold h; positivity
  have hg : ∀ s ∈ Set.Icc 0 h, (∫ t in 0..T, wave γ x t) ≤ avg γ x (T+h) s := by
    intro s hs'
    unfold avg
    rw [intervalIntegral.integral_comp_sub_right]
    refine intervalIntegral.integral_mono_interval (sub_le_self _ hs'.1) ht
      (by linarith [hs'.2]) ?_ ((cw γ x).intervalIntegrable _ _)
    exact Filter.Eventually.of_forall (wnn γ x)
  have hb := intervalIntegral.integral_mono_on (μ := volume) hh.le intervalIntegrable_const
    ((cavg γ x (T+h)).intervalIntegrable _ _) hg
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hb
  apply le_of_mul_le_mul_left _ hh
  refine (hb.trans (doubleBound γ x (add_nonneg ht hh.le) hh.le hd hs)).trans ?_
  rw [← mul_assoc h]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  calc
    _ = h * (T + 8 / δ) := by unfold h; field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add_right
      (div_le_div_of_nonneg_right (by linarith [Real.pi_gt_three]) hd.le) _) hh.le

end
end AM

open AM in
theorem Conjectures.TriangleLogSaving.a13_am01 : (
∀ (K m : ℕ) (δ lam : ℝ) (γ : Fin m → ℝ) (x : Fin m → ℂ),
  1 ≤ K → 0 < δ →
  (∀ i j : Fin m, i ≠ j → δ ≤ |γ i - γ j|) →
  (∀ i j : Fin m, |γ i - γ j| ≤ lam) →
  (∑ n ∈ Finset.Icc 1 K,
    (n : ℝ)⁻¹ *
      ‖∑ k : Fin m,
        x k * Complex.exp (-(γ k : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ))‖ ^ 2) ≤
  ((∑ n ∈ Finset.Icc 1 K, (n : ℝ)⁻¹) + 3 * Real.pi / δ +
      (2 + lam / 2) * (m : ℝ)) * ∑ k : Fin m, ‖x k‖ ^ 2
) := by
  intro K m δ lam γ x hK hd hs hw
  by_cases hm : m = 0
  · subst m
    simp
  have hl : 0 ≤ lam := (abs_nonneg _).trans (hw ⟨0,Nat.pos_of_ne_zero hm⟩ ⟨0,Nat.pos_of_ne_zero hm⟩)
  have ht : 0 ≤ Real.log ((K:ℝ)+1) := Real.log_nonneg (by simp)
  have hb := disc (wave γ x) _ _ hK (cw γ x) (wnn γ x) (wle γ x)
    (show 0 ≤ lam * ((m : ℝ) * ∑ i : Fin m, ‖x i‖ ^ 2) by positivity) (wLip γ x hl hw)
  refine hb.trans ?_
  have hi := continuous_est γ x ht hd hs
  have hu := hi.trans (mul_le_mul_of_nonneg_right (add_le_add_left (log_le_sum hK) _)
      (by positivity : 0 ≤ ∑ i : Fin m, ‖x i‖ ^ 2))
  linarith only [hu]


open scoped BigOperators
open Finset
theorem Conjectures.TriangleLogSaving.Am13 : (
open MeasureTheory in
open scoped Classical in
let E := fun r : ℝ => Complex.exp (Complex.I * r)

∀ (K m : ℕ) (δ B D : ℝ) (γ θ s : Fin m → ℝ)
  (φ : ℕ → ℝ) (w : Fin m → ℂ),
0 < K → 0 < δ → 0 ≤ D →
(∀ i j, i ≠ j → δ ≤ |γ i - γ j|) →
(∀ i j, |γ i - γ j| ≤ D) →
(∀ i, s i ≠ 0 ∧ ‖w i‖ ≤ B) →
let I := Finset.Icc 1 K
let T := fun n : ℕ => ∑ i, (w i / (s i : ℂ)) *
  (E (φ n + θ i - γ i * Real.log n) - E (-φ n - θ i + γ i * Real.log n))
(∑ n ∈ I, ‖T n‖^2 / (n:ℝ)) ≤
  4 * ((∑ n ∈ I, (n:ℝ)⁻¹) + 3*Real.pi/δ + (2+D/2)*m) *
    ∑ i, (B / |s i|)^2
) := by
  dsimp only
  intro K m d B D g t s phi w hK hd _hD hs hW hw
  let P (n : ℕ) := ∑ i : Fin m, (w i / (s i : ℂ) * Complex.exp (Complex.I * (t i : ℂ))) *
    Complex.exp (-(g i : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ))
  let Q (n : ℕ) := ∑ i : Fin m, (w i / (s i : ℂ) * Complex.exp (Complex.I * (-(t i) : ℝ))) *
    Complex.exp (-((-(g i) : ℝ) : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ))
  let A := (∑ n ∈ Icc 1 K, (n:ℝ)⁻¹) + 3*Real.pi/d + (2+D/2)*m
  let S := ∑ i : Fin m, (B / |s i|)^2
  have hA : 0 ≤ A := by unfold A; positivity
  have hp := Conjectures.TriangleLogSaving.a13_am01 K m d D g
    (fun i => w i / (s i : ℂ) * Complex.exp (Complex.I * (t i : ℂ))) hK hd hs hW
  have hsn : ∀ i j : Fin m, i ≠ j → d ≤ |(-g i) - (-g j)| := by
    intro i j hij
    rw [show -g i - -g j = -(g i - g j) by ring, abs_neg]
    exact hs i j hij
  have hwn : ∀ i j : Fin m, |(-g i) - (-g j)| ≤ D := by
    intro i j
    rw [show -g i - -g j = -(g i - g j) by ring, abs_neg]
    exact hW i j
  have hq := Conjectures.TriangleLogSaving.a13_am01 K m d D (fun i => -g i)
    (fun i => w i / (s i : ℂ) * Complex.exp (Complex.I * (-(t i) : ℝ))) hK hd hsn hwn
  have he (x : ℝ) : ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hS (a : Fin m → ℝ) :
      (∑ i : Fin m, ‖w i / (s i : ℂ) * Complex.exp (Complex.I * (a i : ℂ))‖ ^ 2) ≤ S := by
    apply sum_le_sum
    intro i hi
    rw [norm_mul, he, mul_one, norm_div, Complex.norm_real, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (hw i).2 (abs_nonneg _)) _
  have hP : (∑ n ∈ Icc 1 K, (n:ℝ)⁻¹ * ‖P n‖^2) ≤ A*S :=
    hp.trans (mul_le_mul_of_nonneg_left (hS t) hA)
  have hQ : (∑ n ∈ Icc 1 K, (n:ℝ)⁻¹ * ‖Q n‖^2) ≤ A*S :=
    hq.trans (mul_le_mul_of_nonneg_left (hS (fun i => -t i)) hA)
  have hpoint (n : ℕ) :
      (∑ i : Fin m, (w i / (s i : ℂ)) *
        (Complex.exp (Complex.I * ((phi n + t i - g i * Real.log n : ℝ) : ℂ)) -
         Complex.exp (Complex.I * ((-phi n - t i + g i * Real.log n : ℝ) : ℂ)))) =
        Complex.exp (Complex.I * (phi n : ℂ)) * P n -
        Complex.exp (Complex.I * (-(phi n) : ℝ)) * Q n := by
    unfold P Q
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i hi
    push_cast
    rw [mul_sub]
    congr 1
    · rw [← mul_assoc, mul_comm (Complex.exp (Complex.I * (phi n : ℂ))), mul_assoc,
        ← Complex.exp_add, mul_assoc, ← Complex.exp_add]
      congr 2
      ring
    · rw [← mul_assoc, mul_comm (Complex.exp (Complex.I * (-(phi n : ℂ)))), mul_assoc,
        ← Complex.exp_add, mul_assoc, ← Complex.exp_add]
      congr 2
      ring
  calc
    _ ≤ ∑ n ∈ Icc 1 K, 2 * ((n:ℝ)⁻¹ * ‖P n‖^2 + (n:ℝ)⁻¹ * ‖Q n‖^2) := by
      apply sum_le_sum
      intro n hn
      rw [hpoint]
      have hh := norm_sub_le (Complex.exp (Complex.I * (phi n : ℂ)) * P n)
        (Complex.exp (Complex.I * (-(phi n) : ℝ)) * Q n)
      rw [norm_mul, norm_mul, he, he, one_mul, one_mul] at hh
      have hh2 := pow_le_pow_left₀ (norm_nonneg _) hh 2
      have hsq := sq_nonneg (‖P n‖ - ‖Q n‖)
      have hineq : ‖Complex.exp (Complex.I * (phi n : ℂ)) * P n -
          Complex.exp (Complex.I * (-(phi n) : ℝ)) * Q n‖ ^ 2 ≤ 2*(‖P n‖^2 + ‖Q n‖^2) := by
        nlinarith only [hh2, hsq]
      calc
        _ ≤ (2*(‖P n‖^2 + ‖Q n‖^2)) / (n:ℝ) :=
          div_le_div_of_nonneg_right hineq (by positivity)
        _ = _ := by rw [div_eq_mul_inv]; ring
    _ = 2*((∑ n ∈ Icc 1 K, (n:ℝ)⁻¹ * ‖P n‖^2) +
        (∑ n ∈ Icc 1 K, (n:ℝ)⁻¹ * ‖Q n‖^2)) := by rw [← mul_sum, sum_add_distrib]
    _ ≤ 4 * A * S := by nlinarith only [hP,hQ]
