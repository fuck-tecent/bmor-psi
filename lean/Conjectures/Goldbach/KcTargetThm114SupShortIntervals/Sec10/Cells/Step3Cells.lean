import Mathlib
import Conjectures.Goldbach.KcTargetThm26BilinearV2.Defs
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Defs
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Weighted.Defs
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.MajW.Defs
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Bilinear.PerronW
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Cells.Step3Core

/-! Proposition 10.17, Step 3: the cells as open intervals with half-integer endpoints, the
Perron errors, the twisted coefficients, and `Q^maj_{Y,T}` as a sum over six-tuples.
Block (e), owner KTe. -/

namespace KcSec10.Cells

open Complex Finset
open Classical

/-! ## Half-integer endpoints -/

/-- Left endpoint: `max(⌈P⌉ - 1/2, 1/2)`. -/
noncomputable def cLo (T : ℕ → ℝ × ℝ) (a : ℕ) : ℝ := max ((⌈(T a).1⌉ : ℝ) - 1 / 2) (1 / 2)

/-- Right endpoint: `max(⌊P'⌋ + 1/2, cLo)`. -/
noncomputable def cHi (T : ℕ → ℝ × ℝ) (a : ℕ) : ℝ := max ((⌊(T a).2⌋ : ℝ) + 1 / 2) (cLo T a)

lemma cLo_ge (T : ℕ → ℝ × ℝ) (a : ℕ) : 1 / 2 ≤ cLo T a := le_max_right _ _

lemma cLo_pos (T : ℕ → ℝ × ℝ) (a : ℕ) : 0 < cLo T a := lt_of_lt_of_le (by norm_num) (cLo_ge T a)

lemma cLo_le_cHi (T : ℕ → ℝ × ℝ) (a : ℕ) : cLo T a ≤ cHi T a := le_max_right _ _

lemma half_dist (v : ℕ) (z : ℤ) : 1 / 2 ≤ |(v : ℝ) - ((z : ℝ) + 1 / 2)| := by
  rcases le_or_gt (z + 1) (v : ℤ) with h | h
  · have : ((z : ℝ) + 1) ≤ v := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith)]; linarith
  · have : (v : ℝ) ≤ z := by exact_mod_cast (show (v : ℤ) ≤ z by omega)
    rw [abs_of_nonpos (by linarith)]; linarith

lemma dist_cLo (T : ℕ → ℝ × ℝ) (a v : ℕ) : 1 / 2 ≤ |(v : ℝ) - cLo T a| := by
  unfold cLo
  rcases max_choice ((⌈(T a).1⌉ : ℝ) - 1 / 2) (1 / 2) with h | h <;> rw [h]
  · have := half_dist v (⌈(T a).1⌉ - 1); push_cast at this
    have e : (⌈(T a).1⌉ : ℝ) - 1 + 1 / 2 = (⌈(T a).1⌉ : ℝ) - 1 / 2 := by ring
    rwa [e] at this
  · have := half_dist v 0; simpa using this

lemma dist_cHi (T : ℕ → ℝ × ℝ) (a v : ℕ) : 1 / 2 ≤ |(v : ℝ) - cHi T a| := by
  unfold cHi
  rcases max_choice ((⌊(T a).2⌋ : ℝ) + 1 / 2) (cLo T a) with h | h <;> rw [h]
  · exact half_dist v _
  · exact dist_cLo T a v

lemma ne_of_dist {x y : ℝ} (h : 1 / 2 ≤ |x - y|) : x ≠ y := by
  intro e; rw [e, sub_self, abs_zero] at h; norm_num at h

/-- The closed cell and the open interval with half-integer endpoints contain the same
positive integers. -/
lemma cell_iff (T : ℕ → ℝ × ℝ) (a v : ℕ) (hv : 1 ≤ v) :
    ((T a).1 ≤ (v : ℝ) ∧ (v : ℝ) ≤ (T a).2) ↔ (cLo T a < v ∧ (v : ℝ) < cHi T a) := by
  have hv1 : (1 : ℝ) ≤ v := by exact_mod_cast hv
  constructor
  · rintro ⟨h1, h2⟩
    have hc : (⌈(T a).1⌉ : ℝ) ≤ v := by exact_mod_cast Int.ceil_le.mpr (by exact_mod_cast h1)
    have hf : (v : ℝ) ≤ ⌊(T a).2⌋ := by exact_mod_cast Int.le_floor.mpr (by exact_mod_cast h2)
    have hlo : cLo T a < v := max_lt (by linarith) (by linarith)
    exact ⟨hlo, lt_of_lt_of_le (by linarith) (le_max_left _ _)⟩
  · rintro ⟨h1, h2⟩
    constructor
    · have : (⌈(T a).1⌉ : ℝ) - 1 / 2 < v := lt_of_le_of_lt (le_max_left _ _) h1
      have : ⌈(T a).1⌉ ≤ (v : ℤ) := by
        have : (⌈(T a).1⌉ : ℝ) < (v : ℝ) + 1 := by linarith
        have : ⌈(T a).1⌉ < (v : ℤ) + 1 := by exact_mod_cast this
        omega
      exact Int.ceil_le.mp (by exact_mod_cast this)
    · unfold cHi at h2
      rcases max_choice ((⌊(T a).2⌋ : ℝ) + 1 / 2) (cLo T a) with h | h
      · rw [h] at h2
        have : (v : ℤ) ≤ ⌊(T a).2⌋ := by
          have : (v : ℝ) < (⌊(T a).2⌋ : ℝ) + 1 := by linarith
          have : (v : ℤ) < ⌊(T a).2⌋ + 1 := by exact_mod_cast this
          omega
        exact (Int.le_floor.mp (by exact_mod_cast this))
      · rw [h] at h2; linarith

lemma cHi_le (T : ℕ → ℝ × ℝ) (N : ℝ) (a : ℕ) (h1 : (T a).1 ≤ (T a).2) (h2 : (T a).2 ≤ N)
    (h0 : 0 ≤ (T a).1) : cHi T a ≤ N + 1 / 2 ∧ cLo T a ≤ N + 1 / 2 := by
  have hlo : cLo T a ≤ N + 1 / 2 := by
    unfold cLo
    apply max_le
    · have := Int.ceil_lt_add_one (T a).1; linarith
    · linarith
  refine ⟨?_, hlo⟩
  unfold cHi
  exact max_le (by have := Int.floor_le (T a).2; linarith) hlo

lemma log_cHi_sub_le (T : ℕ → ℝ × ℝ) (N : ℝ) (hT : ∀ a, 0 ≤ (T a).1 ∧ (T a).1 ≤ (T a).2 ∧
    (T a).2 ≤ N) (a : ℕ) : Real.log (cHi T a) - Real.log (cLo T a) ≤ Real.log (2 * N + 1) := by
  obtain ⟨h0, h1, h2⟩ := hT a
  have hhi := (cHi_le T N a h1 h2 h0).1
  have hlo := cLo_ge T a
  have hpos := cLo_pos T a
  have hhipos : 0 < cHi T a := lt_of_lt_of_le hpos (cLo_le_cHi T a)
  rw [← Real.log_div hhipos.ne' hpos.ne']
  apply Real.log_le_log (div_pos hhipos hpos)
  rw [div_le_iff₀ hpos]
  nlinarith

/-! ## The Perron errors -/

lemma abs_log_ratio_ge (v x V : ℝ) (hv : 0 < v) (hx : 0 < x) (hvV : v ≤ V) (hxV : x ≤ V)
    (hd : 1 / 2 ≤ |v - x|) : 1 / (2 * V) ≤ |Real.log (v / x)| := by
  have hV : 0 < V := lt_of_lt_of_le hv hvV
  rcases le_or_gt x v with h | h
  · have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hv hx)
    rw [inv_div] at h1
    have h2 : 1 - x / v = (v - x) / v := by field_simp
    rw [abs_of_nonneg (by linarith)] at hd
    have h3 : 1 / (2 * V) ≤ (v - x) / v := by
      rw [div_le_div_iff₀ (by positivity) hv]; nlinarith
    have hq : 0 < 1 / (2 * V) := by positivity
    rw [abs_of_nonneg (by linarith)]; linarith
  · have h1 := Real.log_le_sub_one_of_pos (div_pos hv hx)
    have h2 : v / x - 1 = -((x - v) / x) := by field_simp; ring
    rw [abs_of_neg (by linarith)] at hd
    have h3 : 1 / (2 * V) ≤ (x - v) / x := by
      rw [div_le_div_iff₀ (by positivity) hx]; nlinarith
    have hq : 0 < 1 / (2 * V) := by positivity
    rw [abs_of_neg (by linarith)]; linarith

lemma perrErr_le (lo hi ℓ T V : ℝ) (v : ℕ) (hT : 0 < T) (hv : 1 ≤ v) (hvV : (v : ℝ) ≤ V)
    (hlo : 0 < lo) (hloV : lo ≤ V) (hhi : 0 < hi) (hhiV : hi ≤ V)
    (hdl : 1 / 2 ≤ |(v : ℝ) - lo|) (hdh : 1 / 2 ≤ |(v : ℝ) - hi|) :
    perrErr lo hi ℓ T v ≤ 2 * V / T := by
  have hvp : (0 : ℝ) < v := by exact_mod_cast hv
  have hV : 0 < V := lt_of_lt_of_le hvp hvV
  have hpi := Real.pi_gt_three
  have l1 := abs_log_ratio_ge v lo V hvp hlo hvV hloV hdl
  have l2 := abs_log_ratio_ge v hi V hvp hhi hvV hhiV hdh
  have b1 : 1 / (Real.pi * T * |Real.log (v / lo)|) ≤ V / T := by
    have hp : 0 < |Real.log (v / lo)| := lt_of_lt_of_le (by positivity) l1
    rw [div_le_div_iff₀ (by positivity) hT]
    have : 1 ≤ Real.pi * |Real.log (v / lo)| * V := by
      have := mul_le_mul_of_nonneg_left l1 (show (0 : ℝ) ≤ 2 * V by positivity)
      rw [show 2 * V * (1 / (2 * V)) = 1 by field_simp] at this
      nlinarith
    nlinarith
  have b2 : 1 / (Real.pi * T * |Real.log (v / hi)|) ≤ V / T := by
    have hp : 0 < |Real.log (v / hi)| := lt_of_lt_of_le (by positivity) l2
    rw [div_le_div_iff₀ (by positivity) hT]
    have : 1 ≤ Real.pi * |Real.log (v / hi)| * V := by
      have := mul_le_mul_of_nonneg_left l2 (show (0 : ℝ) ≤ 2 * V by positivity)
      rw [show 2 * V * (1 / (2 * V)) = 1 by field_simp] at this
      nlinarith
    nlinarith
  unfold perrErr
  refine (min_le_right _ _).trans ?_
  have : 2 * V / T = V / T + V / T := by ring
  linarith

/-! ## Twisted coefficients -/

/-- `α_m m^(it)`. -/
noncomputable def tw (α : ℕ → ℂ) (t : ℝ) : ℕ → ℂ := fun m => α m * (m : ℂ) ^ (I * (t : ℂ))

lemma norm_natCpow_le_one (m : ℕ) (t : ℝ) : ‖(m : ℂ) ^ (I * (t : ℂ))‖ ≤ 1 := by
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h
    by_cases ht : I * (t : ℂ) = 0
    · rw [ht]; simp
    · rw [Nat.cast_zero, Complex.zero_cpow ht]; simp
  · rw [KcSec10.Bil.norm_natCpow_It m h]

lemma norm_tw_le (α : ℕ → ℂ) (t : ℝ) (m : ℕ) : ‖tw α t m‖ ≤ ‖α m‖ := by
  unfold tw
  rw [norm_mul]
  calc ‖α m‖ * ‖(m : ℂ) ^ (I * (t : ℂ))‖ ≤ ‖α m‖ * 1 :=
        mul_le_mul_of_nonneg_left (norm_natCpow_le_one m t) (norm_nonneg _)
    _ = ‖α m‖ := mul_one _

lemma coeffs_tw (N : ℕ) (C ζ : ℝ) (x₁ x₂ y₁ y₂ : ℕ) (α β : ℕ → ℂ)
    (h : KcThm26.Coeffs N C ζ x₁ x₂ y₁ y₂ α β) (t t' : ℝ) :
    KcThm26.Coeffs N C ζ x₁ x₂ y₁ y₂ (tw α t) (tw β t') := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun m => (norm_tw_le α t m).trans (h1 m), fun n => (norm_tw_le β t' n).trans (h2 n),
    fun m hm => ?_, fun n hn => ?_⟩
  · simp only [tw, h3 m hm, zero_mul]
  · simp only [tw, h4 n hn, zero_mul]

lemma conj_natCpow (r : ℕ) (z : ℂ) :
    (starRingEnd ℂ) ((r : ℂ) ^ z) = (r : ℂ) ^ ((starRingEnd ℂ) z) := by
  have h := Complex.cpow_conj (r : ℂ) ((starRingEnd ℂ) z) (by rw [Complex.natCast_arg]; exact
    Real.pi_ne_zero.symm)
  rw [Complex.conj_conj, Complex.conj_natCast] at h
  rw [h, Complex.conj_conj]

lemma MPlus_const_mul (N : ℕ) (A₀ A₁ : ℝ) (M₁ : ℕ) (β : ℕ → ℂ) (c : ℂ) (hc : ‖c‖ = 1)
    (h : KcThm114.MPlus N A₀ A₁ M₁ β) : KcThm114.MPlus N A₀ A₁ M₁ (fun m => c * β m) := by
  intro κ hκ1 hκ inst χ t ht u v hu hv
  have := h κ hκ1 hκ χ t ht u v hu hv
  have e : ∑ m ∈ Finset.Ioc u v, c * β m * χ (m : ZMod (N * κ)) * ((m : ℂ) ^ (I * (t : ℂ))) =
      c * ∑ m ∈ Finset.Ioc u v, β m * χ (m : ZMod (N * κ)) * ((m : ℂ) ^ (I * (t : ℂ))) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => ?_; ring
  rw [e, norm_mul, hc, one_mul]; exact this

lemma mplus_tw (N : ℕ) (A₀ A₁ : ℝ) (M₁ : ℕ) (hM₁ : 0 < M₁) (α : ℕ → ℂ)
    (h : KcThm114.MPlusTw N A₀ A₁ M₁ α) (t : ℝ) (ht : |t| ≤ (N : ℝ) ^ (10 : ℝ)) :
    KcThm114.MPlus N A₀ A₁ M₁ (tw α t) := by
  have hs := h (-(I * (t : ℂ))) (by simp) (by
    simp only [Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im]
    norm_num
    exact Real.log_natCast_nonneg N) (by simpa using ht)
  have hM : (M₁ : ℂ) ≠ 0 := by exact_mod_cast hM₁.ne'
  have e : tw α t = fun m => ((M₁ : ℂ) ^ (I * (t : ℂ))) *
      (α m * (((m : ℂ) / (M₁ : ℂ)) ^ (-(-(I * (t : ℂ)))))) := by
    funext m
    simp only [tw, neg_neg]
    have hd : ((m : ℂ) / (M₁ : ℂ)) ^ (I * (t : ℂ)) =
        (m : ℂ) ^ (I * (t : ℂ)) / (M₁ : ℂ) ^ (I * (t : ℂ)) := by
      have := Complex.div_cpow_ofReal_nonneg (Nat.cast_nonneg (α := ℝ) m)
        (Nat.cast_nonneg (α := ℝ) M₁) (I * (t : ℂ))
      simpa using this
    rw [hd]
    have hne : (M₁ : ℂ) ^ (I * (t : ℂ)) ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]; tauto
    field_simp
  rw [e]
  exact MPlus_const_mul N A₀ A₁ M₁ _ _ (KcSec10.Bil.norm_natCpow_It M₁ hM₁ t) hs

end KcSec10.Cells
