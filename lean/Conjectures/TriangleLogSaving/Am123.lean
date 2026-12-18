import Mathlib
import Conjectures.TriangleLogSaving.D02aV2

/-!
The separated-frequency estimate is obtained by averaging over a slightly
extended interval. The resulting off-diagonal kernel has quadratic decay.
Sampling at the zeros uses the unit interval count and a derivative bound
for the sum after removal of the common frequency log N.
-/

section
namespace Wave123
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

end Wave123

/- A short averaged extension of the interval gives a product of two
   oscillatory integrals. Its off-diagonal decay is quadratic. -/
namespace Wave123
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
end Wave123
end

section
noncomputable section
namespace Wave123
open Finset MeasureTheory

def e (u : ℝ) := Complex.exp (Complex.I*u)
def P (N : ℕ) (y : ℝ) := ∑ n ∈ Finset.Icc 1 (N/2),
 ((ArithmeticFunction.vonMangoldt n - 1:ℝ):ℂ) * (Real.sqrt (N-n:ℕ):ℂ) *
 e (y*Real.log (N-n:ℕ))

def m (y : ℝ) := analyticOrderNatAt riemannZeta ((1/2:ℂ)+Complex.I*y)
def full (Γ : Finset ℝ) (U : ℝ) := ∀ y, y ∈ Γ ↔ y ∈ Set.Ioc U (2*U) ∧ 0 < m y

def g (N : ℕ) (i : Fin (N/2)) := Real.log N - Real.log (N-(i.val+1):ℕ)
def a (N : ℕ) (i : Fin (N/2)) : ℂ :=
  ((ArithmeticFunction.vonMangoldt (i.val+1) - 1:ℝ):ℂ) * (Real.sqrt (N-(i.val+1):ℕ):ℂ)
def weight (N : ℕ) (n : ℕ) : ℝ := (ArithmeticFunction.vonMangoldt n - 1)^2 * (N-n:ℕ)

end Wave123
end
end

section
noncomputable section
namespace Wave123
open Finset MeasureTheory
open scoped Classical

lemma m_eq (y : ℝ) : m y = ZUpper.mult y := by
  unfold m ZUpper.mult ZUpper.rho
  rw [mul_comm Complex.I]

lemma m_wt (y : ℝ) : (m y:ℝ) = TriSD3Local.wt y := by
  rw [m_eq]; rfl

lemma exist_full (U : ℝ) (hu : 2 ≤ U) : ∃ Γ : Finset ℝ, full Γ U := by
  obtain ⟨S,hS⟩ := ZUpper.full_exists (2*U)
  refine ⟨S.filter (fun y => U < y), fun y => ?_⟩
  rw [mem_filter,hS,m_eq]
  simp only [Set.mem_Ioc]
  constructor
  · rintro ⟨⟨⟨_,h⟩,hm⟩,hl⟩; exact ⟨⟨hl,h⟩,hm⟩
  · rintro ⟨⟨hl,h⟩,hm⟩; exact ⟨⟨⟨by linarith,h⟩,hm⟩,hl⟩

lemma overlap {Γ : Finset ℝ} {U : ℝ} (hu : 2 ≤ U) (h : full Γ U) (x : ℝ) :
    (∑ y ∈ Γ.filter (fun y => x ∈ Set.Ioc y (y+1)), (m y:ℝ)) ≤ 3900*Real.log U := by
  let S := Γ.filter (fun y => x ∈ Set.Ioc y (y+1))
  have hz : TriSD3Local.zeros S := by
    intro y hy
    obtain ⟨hγ,_⟩ := mem_filter.mp hy
    obtain ⟨⟨hl,_⟩,hm⟩ := (h y).mp hγ
    rw [m_eq] at hm
    exact ⟨by linarith, TriSD3Local.zero_of_mult hm⟩
  have hl (y : ℝ) (hy : y ∈ S) : y < (⌊2*U⌋₊:ℝ)+1 :=
    (((h y).mp (mem_filter.mp hy).1).1.2).trans_lt (Nat.lt_floor_add_one _)
  have ht (y : ℝ) (hy : y ∈ S) : x-1 ≤ y ∧ y ≤ x-1+1 := by
    have ha : x ∈ Set.Ioc y (y+1) := (mem_filter.mp hy).2
    constructor <;> linarith [ha.1,ha.2]
  have hb : (⌊2*U⌋₊:ℝ)+2 ≤ U^3 := by
    have ha : 2*U ≤ U^2 := by nlinarith
    have hq := mul_le_mul_of_nonneg_left ha (by linarith : 0 ≤ U)
    nlinarith [Nat.floor_le (by linarith : 0 ≤ 2*U)]
  have he := Real.log_le_log (by positivity) hb
  rw [Real.log_pow] at he
  simp only [m_wt]
  apply (TriSD3Local.interval_count hz _ hl _ ht).trans
  norm_num at he
  linarith

end Wave123
end
end

section
noncomputable section
namespace Wave123
open Finset MeasureTheory
open scoped Classical

lemma transfer {Γ : Finset ℝ} {U : ℝ} (hu : 2 ≤ U) (h : full Γ U)
    (F : ℝ → ℝ) (hc : Continuous F) (hf : ∀ t, 0 ≤ F t) :
    (∑ y ∈ Γ, (m y:ℝ)*(∫ t in y..y+1, F t)) ≤ 3900*Real.log U*(∫ t in 0..3*U, F t) := by
  let S := Set.Ioc 0 (3*U)
  let J := fun y : ℝ => Set.Ioc y (y+1)
  let G := fun y : ℝ => (J y).indicator (fun t => (m y:ℝ)*F t)
  have hi : IntegrableOn F S := hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hg (y : ℝ) (_ : y ∈ Γ) : IntegrableOn (G y) S :=
    (hi.const_mul (m y:ℝ)).indicator measurableSet_Ioc
  have hr (y : ℝ) (hy : y ∈ Γ) :
      (m y:ℝ)*(∫ t in y..y+1, F t) = ∫ t in S, G y t := by
    obtain ⟨⟨hl,hh⟩,_⟩ := (h y).mp hy
    have hs : J y ⊆ S := Set.Ioc_subset_Ioc (by linarith) (by linarith)
    dsimp only [G,J]
    rw [intervalIntegral.integral_of_le (by linarith),← integral_const_mul,
      setIntegral_indicator measurableSet_Ioc,Set.inter_eq_self_of_subset_right hs]
  rw [sum_congr rfl hr,← integral_finsetSum Γ hg,
    intervalIntegral.integral_of_le (by linarith : 0 ≤ 3*U),← integral_const_mul]
  refine setIntegral_mono_on (integrable_finsetSum Γ hg)
    (hi.const_mul _) measurableSet_Ioc ?_
  intro x _
  have hb := mul_le_mul_of_nonneg_right (overlap hu h x) (hf x)
  rw [sum_filter,sum_mul] at hb
  apply le_trans _ hb
  apply sum_le_sum
  intro y _
  by_cases hx : x ∈ Set.Ioc y (y+1) <;> simp [G,J,hx]

end Wave123
end
end

section
noncomputable section
namespace Wave123
open Finset MeasureTheory
open scoped Classical

variable {r : ℕ} (γ : Fin r → ℝ) (c : Fin r → ℂ)

def diff (i : Fin r) := c i * (-(γ i:ℂ)*Complex.I)
def X (x : ℝ) := ∑ i : Fin r, c i * ph (γ i) x
def Y (x : ℝ) := 2 * inner ℝ (X γ c x) (X γ (diff γ c) x)
def E (t : ℝ) := 2*wave γ c t + wave γ (diff γ c) t

lemma deriv_wave (t : ℝ) : HasDerivAt (wave γ c) (Y γ c t) t := by
  have h : HasDerivAt (X γ c) (X γ (diff γ c) t) t := by
    unfold X
    refine HasDerivAt.fun_sum (fun i _ => ?_)
    have h := ((hasDerivAt_id' t).ofReal_comp.const_mul (-(γ i:ℂ)*Complex.I)).cexp
    simpa only [diff,ph,Complex.ofReal_one,mul_one,mul_assoc,mul_left_comm,mul_comm]
      using! h.const_mul (c i)
  exact h.norm_sq

lemma cont_Y : Continuous (Y γ c) := by
  unfold Y X ph
  fun_prop

lemma cont_E : Continuous (E γ c) :=
  (continuous_const.mul (cw γ c)).add (cw γ (diff γ c))

lemma nonneg_E (x : ℝ) : 0 ≤ E γ c x := by
  exact add_nonneg (mul_nonneg (by norm_num) (wnn γ c x)) (wnn γ (diff γ c) x)

lemma deriv_est (t : ℝ) : -Y γ c t ≤ wave γ c t + wave γ (diff γ c) t := by
  change -(2*inner ℝ (X γ c t) (X γ (diff γ c) t)) ≤ ‖X γ c t‖^2 + ‖X γ (diff γ c) t‖^2
  nlinarith [(abs_le.mp (abs_real_inner_le_norm (X γ c t) (X γ (diff γ c) t))).1,
      sq_nonneg (‖X γ c t‖-‖X γ (diff γ c) t‖)]

lemma sample (y : ℝ) : wave γ c y ≤ ∫ t in y..y+1, E γ c t := by
  let G := fun t => wave γ c t + wave γ (diff γ c) t
  have hg : Continuous G := (cw _ _).add (cw _ _)
  have hy : y ≤ y+1 := by linarith
  have h (u : ℝ) (hu : u ∈ Set.Icc y (y+1)) :
      wave γ c y ≤ wave γ c u + (∫ t in y..y+1, G t) := by
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f:=wave γ c) (f':=Y γ c) (fun t _ => deriv_wave γ c t) ((cont_Y γ c).intervalIntegrable y u)
    have hi := intervalIntegral.integral_mono_on (μ:=volume) hu.1
      ((cont_Y γ c).neg.intervalIntegrable y u) (hg.intervalIntegrable y u)
      (fun t _ => deriv_est γ c t)
    simp only [Pi.neg_apply] at hi
    rw [intervalIntegral.integral_neg,he] at hi
    have hm := intervalIntegral.integral_mono_interval (μ:=volume) le_rfl hu.1 hu.2
      (f:=G) (Filter.Eventually.of_forall fun t => add_nonneg (wnn _ _ t) (wnn _ _ t))
      (hg.intervalIntegrable y (y+1))
    linarith
  have he := intervalIntegral.integral_mono_on (μ:=volume) hy intervalIntegrable_const
    (((cw γ c).add continuous_const).intervalIntegrable _ _) h
  simp only [Pi.add_apply] at he
  rw [intervalIntegral.integral_add ((cw γ c).intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const,intervalIntegral.integral_const,add_sub_cancel_left,
    one_smul,one_smul] at he
  unfold G at he
  rw [intervalIntegral.integral_add ((cw γ c).intervalIntegrable _ _)
      ((cw γ (diff γ c)).intervalIntegrable _ _)] at he
  unfold E
  have hc : Continuous (fun t => 2*wave γ c t) := continuous_const.mul (cw γ c)
  rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _)
      ((cw γ (diff γ c)).intervalIntegrable _ _),intervalIntegral.integral_const_mul]
  linarith

end Wave123
end
end

section
noncomputable section
namespace Wave123
open Finset MeasureTheory
open scoped Classical

lemma energy {r : ℕ} (γ : Fin r → ℝ) (c : Fin r → ℂ) {T δ : ℝ} (ht : 0 ≤ T)
    (hd : 0 < δ) (hs : ∀ i j, i ≠ j → δ ≤ |γ i - γ j|) (hg : ∀ i, |γ i| ≤ 1) :
    (∫ t in 0..T, E γ c t) ≤ 3*((T+3*Real.pi/δ) * ∑ i, ‖c i‖^2) := by
  have hy := continuous_est γ c ht hd hs
  have hz := continuous_est γ (diff γ c) ht hd hs
  have hb : (∑ i, ‖diff γ c i‖^2) ≤ ∑ i, ‖c i‖^2 := by
    apply sum_le_sum
    intro i _
    apply pow_le_pow_left₀ (norm_nonneg _)
    rw [diff,norm_mul,norm_mul,norm_neg,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_of_le_one_right (norm_nonneg _) (hg i)
  have hw := hz.trans (mul_le_mul_of_nonneg_left hb (by positivity))
  have hc : Continuous (fun t => 2*wave γ c t) := continuous_const.mul (cw γ c)
  unfold E
  rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _)
    ((cw γ (diff γ c)).intervalIntegrable _ _),intervalIntegral.integral_const_mul]
  linarith

lemma sampling {U : ℝ} {Γ : Finset ℝ} (hu : 2 ≤ U) (h : full Γ U)
    {r : ℕ} (γ : Fin r → ℝ) (c : Fin r → ℂ)
    {δ : ℝ} (hd : 0 < δ) (hs : ∀ i j, i ≠ j → δ ≤ |γ i - γ j|) (hg : ∀ i, |γ i| ≤ 1) :
    (∑ y ∈ Γ, (m y:ℝ)*wave γ c y) ≤
      3900*Real.log U*(3*((3*U+3*Real.pi/δ)*∑ i, ‖c i‖^2)) := by
  have hl := Real.log_nonneg (by linarith : 1 ≤ U)
  apply le_trans _ ((transfer hu h (E γ c) (cont_E γ c) (nonneg_E γ c)).trans
    (mul_le_mul_of_nonneg_left (energy γ c (by linarith : 0 ≤ 3*U) hd hs hg) (by positivity)))
  exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (sample γ c y) (by positivity)

end Wave123
end
end

section
namespace Wave123
open Finset Real ArithmeticFunction

lemma sum_rebase {α : Type} [AddCommMonoid α] (M : ℕ) (f : ℕ → α) :
    ∑ i : Fin M, f (i.val+1) = ∑ n ∈ Icc 1 M, f n := by
  rw [Fin.sum_univ_eq_sum_range (fun i => f (i+1)),Finset.range_eq_Ico,
    Finset.sum_Ico_add' f 0 M 1]
  have eq : Ico (0+1) (M+1) = Icc 1 M := by
    ext k
    simp only [mem_Ico,mem_Icc]
    omega
  rw [eq]

lemma coeff : ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 3 ≤ N →
    (∑ i : Fin (N/2), ‖a N i‖^2) ≤ C*(N:ℝ)^2*Real.log N := by
  refine ⟨8,by norm_num,?_⟩
  intro N hN
  have hp : (3:ℝ) ≤ N := by exact_mod_cast hN
  have hl : 1 ≤ Real.log N := by
    linarith [Real.log_three_gt_d9, Real.log_le_log (by norm_num : (0:ℝ)<3) hp]
  have hs : (∑ n ∈ Icc 1 (N/2), vonMangoldt n) ≤ 7*(N:ℝ) := by
    have h := Chebyshev.psi_le_const_mul_self (x:=N) (by positivity)
    rw [Chebyshev.psi_eq_sum_Icc,Nat.floor_natCast] at h
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
      (show Icc 1 (N/2) ⊆ Icc 0 N from fun i hi => by
        obtain ⟨_,h₁⟩ := mem_Icc.mp hi
        exact mem_Icc.mpr ⟨Nat.zero_le _,by omega⟩)
      (fun _ _ _ => vonMangoldt_nonneg)) ?_
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]) (by positivity))
  have hval (i : Fin (N/2)) : ‖a N i‖^2 = weight N (i.val+1) := by
    rw [a, weight, norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
      Real.norm_eq_abs, mul_pow,sq_abs,sq_abs, Real.sq_sqrt (by positivity)]
  simp_rw [hval]
  rw [sum_rebase _ (weight N)]
  calc
    _ ≤ ∑ n ∈ Icc 1 (N/2), ((vonMangoldt n)+1) * (Real.log N * N) := by
      apply sum_le_sum
      intro n hn
      obtain ⟨hn₁, hn₂⟩ := mem_Icc.mp hn
      have hnm : (n:ℝ) ≤ N := by exact_mod_cast (show n ≤ N by omega)
      have hln : vonMangoldt n ≤ Real.log N :=
        vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast (show 0 < n by omega)) hnm)
      have hnn : 0 ≤ vonMangoldt n := vonMangoldt_nonneg
      rw [weight,← mul_assoc]
      exact mul_le_mul (by nlinarith) (by exact_mod_cast Nat.sub_le N n) (by positivity)
        (by have : 0 < Real.log N := by linarith
            positivity)
    _ ≤ 8*(N:ℝ)^2*Real.log N := by
      rw [← sum_mul, sum_add_distrib,sum_const,Nat.card_Icc,nsmul_eq_mul,mul_one]
      have hd : ((N/2+1-1:ℕ):ℝ) ≤ N := by exact_mod_cast (show N/2+1-1 ≤ N by omega)
      have hq := add_le_add hs hd
      have : 0 < Real.log N := by linarith
      exact (mul_le_mul_of_nonneg_right hq (by positivity : 0 ≤ Real.log N * N)).trans_eq (by ring)

lemma g_bound (N : ℕ) (hn : 3 ≤ N) (i : Fin (N/2)) : |g N i| ≤ 1 := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hq : 0 < ((N-(i.val+1):ℕ):ℝ) := by exact_mod_cast (show 0 < N-(i.val+1) by omega)
  have hr : (N:ℝ) ≤ 2*((N-(i.val+1):ℕ):ℝ) := by
    exact_mod_cast (show N ≤ 2*(N-(i.val+1)) by omega)
  have h := Real.log_le_log hq (show ((N-(i.val+1):ℕ):ℝ) ≤ N by exact_mod_cast Nat.sub_le _ _)
  rw [g,abs_of_nonneg (sub_nonneg.mpr h),← Real.log_div hp.ne' hq.ne']
  refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
  linarith [(div_le_iff₀ hq).mpr hr]

lemma g_gap (N : ℕ) (hn : 3 ≤ N) (i j : Fin (N/2)) (hij : i ≠ j) :
    1/(N:ℝ) ≤ |g N i - g N j| := by
  suffices aux : ∀ i j : Fin (N/2), i < j → 1/(N:ℝ) ≤ g N j - g N i by
    rcases lt_or_gt_of_ne hij with h|h
    · exact (aux i j h).trans ((le_abs_self _).trans_eq (abs_sub_comm _ _))
    · exact (aux j i h).trans (le_abs_self _)
  intro i j h
  have hp : 0 < ((N-(i.val+1):ℕ):ℝ) := by exact_mod_cast (show 0 < N-(i.val+1) by omega)
  have hq : 0 < ((N-(j.val+1):ℕ):ℝ) := by exact_mod_cast (show 0 < N-(j.val+1) by omega)
  have hr : ((N-(j.val+1):ℕ):ℝ)+1 ≤ ((N-(i.val+1):ℕ):ℝ) := by
    exact_mod_cast (show N-(j.val+1)+1 ≤ N-(i.val+1) by omega)
  have hx := Real.log_le_sub_one_of_pos (div_pos hq hp)
  rw [Real.log_div hq.ne' hp.ne'] at hx
  have hy : ((N-(j.val+1):ℕ):ℝ)/((N-(i.val+1):ℕ):ℝ) + 1/((N-(i.val+1):ℕ):ℝ) ≤ 1 := by
    rw [← add_div,div_le_iff₀ hp,one_mul]
    exact hr
  refine le_trans (one_div_le_one_div_of_le hp
    (show ((N-(i.val+1):ℕ):ℝ) ≤ N by exact_mod_cast Nat.sub_le _ _)) ?_
  unfold g
  linarith

lemma wave_P (N : ℕ) (y : ℝ) : wave (g N) (a N) y = ‖P N y‖ ^ 2 := by
  have hp : (∑ i, a N i * ph (g N i) y) = ph (Real.log N) y * P N y := by
    rw [P, ← sum_rebase, mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold a ph g e
    rw [mul_left_comm (Complex.exp _),← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [wave,hp,norm_mul,nph,one_mul]

end Wave123
end

section
noncomputable section
namespace Wave123
open Finset MeasureTheory
open scoped Classical

lemma main :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (U : ℝ), 3 ≤ N → 2 ≤ U →
    ∃ Γ : Finset ℝ, full Γ U ∧
      (∑ y ∈ Γ, (m y:ℝ)*‖P N y‖^2) ≤ C*(U+N)*(N:ℝ)^2*Real.log N*Real.log U := by
  obtain ⟨C,hC,hb⟩ := coeff
  refine ⟨140400*C,by positivity,?_⟩
  intro N U hn hu
  obtain ⟨Γ,hΓ⟩ := exist_full _ hu
  refine ⟨Γ,hΓ,?_⟩
  have hn' : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hu' : 0 < U := by linarith
  have hlu := Real.log_pos (by linarith : 1 < U)
  have hln := Real.log_pos (show 1 < (N:ℝ) by exact_mod_cast (by omega : 1 < N))
  have he := sampling hu hΓ (g N) (a N) (by positivity : 0 < 1/(N:ℝ)) (g_gap N hn) (g_bound N hn)
  simp_rw [wave_P] at he
  apply he.trans
  have hg : 3*U+3*Real.pi/(1/(N:ℝ)) ≤ 12*(U+N) := by
    rw [div_div_eq_mul_div,div_one]
    nlinarith [mul_lt_mul_of_pos_right Real.pi_lt_four hn']
  calc
    _ ≤ 3900*Real.log U*(3*((12*(U+N))*(C*(N:ℝ)^2*Real.log N))) := by
      gcongr
      exact hb N hn
    _ = _ := by ring

end Wave123
end

theorem Conjectures.TriangleLogSaving.Am123 :
open MeasureTheory in
open scoped Classical in
RiemannHypothesis →
let ρ := fun y : ℝ => (1/2:ℂ)+Complex.I*y
let m := fun y => analyticOrderNatAt riemannZeta (ρ y)
let full := fun (Γ : Finset ℝ) (I : Set ℝ) => ∀ y, y ∈ Γ ↔ y ∈ I ∧ 0 < m y
let e := fun u : ℝ => Complex.exp (Complex.I*u)

let P := fun (N : ℕ) (y : ℝ) => ∑ n ∈ Finset.Icc 1 (N/2),
 ((ArithmeticFunction.vonMangoldt n - 1:ℝ):ℂ) * (Real.sqrt (N-n:ℕ):ℂ) *
 e (y*Real.log (N-n:ℕ))

∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (U : ℝ), 3 ≤ N → 2 ≤ U →
 ∃ Γ : Finset ℝ, full Γ (Set.Ioc U (2*U)) ∧
 (∑ y ∈ Γ, (m y:ℝ)*‖P N y‖^2) ≤
 C*(U+N)*(N:ℝ)^2*Real.log N*Real.log U := by
  intro _
  exact Wave123.main
end
