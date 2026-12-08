import Conjectures.Erdos.P408.Unit10
import Conjectures.Erdos.P408.Unit12
import Conjectures.Erdos.P408.Unit13
import Conjectures.Erdos.P408.Unit15
import Conjectures.Erdos.P408.Unit16
import Conjectures.Erdos.P408.Unit17
import Conjectures.Erdos.P408.Unit18
import Conjectures.Erdos.P408.Unit19
import Conjectures.Erdos.P408.Unit2
import Conjectures.Erdos.P408.Unit20
import Conjectures.Erdos.P408.Unit21
import Conjectures.Erdos.P408.Unit22
import Conjectures.Erdos.P408.Unit28
import Conjectures.Erdos.P408.Unit29
import Conjectures.Erdos.P408.Unit3
import Conjectures.Erdos.P408.Unit31
import Conjectures.Erdos.P408.Unit32
import Conjectures.Erdos.P408.Unit33
import Conjectures.Erdos.P408.Unit34
import Conjectures.Erdos.P408.Unit35
import Conjectures.Erdos.P408.Unit37
import Conjectures.Erdos.P408.Unit38
import Conjectures.Erdos.P408.Unit39
import Conjectures.Erdos.P408.Unit4
import Conjectures.Erdos.P408.Unit40
import Conjectures.Erdos.P408.Unit5
import Conjectures.Erdos.P408.Unit6
import Conjectures.Erdos.P408.Unit8
import Conjectures.Erdos.P408.Unit9
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.NumberTheory.Harmonic.Bounds

section
noncomputable section
namespace Erdos408.OneSided
open Finset Real
theorem ephase_zero: ephase 0 = 1 := by simp [ephase]
theorem star_ephase (t: ℝ): star (ephase t) = ephase (-t) := by
  rw [ephase, ephase, Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  push_cast
  ring
theorem ephase_natCast_mul (n: ℕ) (t: ℝ): ephase (n * t) = ephase t ^ n := by
  induction n with
  | zero => simp [ephase_zero]
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, ephase_add, ih, pow_succ]
theorem four_mul_circleDist_le (t: ℝ): 4 * circleDist t ≤ ‖ephase t - 1‖ := by
  set y := t - round t with hy
  have hyt : ephase t = ephase y := by
    rw [hy, sub_eq_add_neg, ephase_add, ← Int.cast_neg, ephase_intCast, mul_one]
  have hy2 : |y| ≤ 1 / 2 := abs_sub_round t
  have e : ephase y = Complex.exp (Complex.I * ((2 * π * y : ℝ) : ℂ)) := by
    rw [ephase]
    congr 1
    push_cast
    ring
  rw [hyt, e, Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_eq_abs,
    Real.norm_eq_abs, show 2 * π * y / 2 = π * y by ring, abs_two]
  have hpos : 0 ≤ π * |y| := by positivity
  have hle : π * |y| ≤ π / 2 := by nlinarith [Real.pi_pos]
  have hs := Real.mul_le_sin hpos hle
  have habs : |Real.sin (π * y)| = Real.sin (π * |y|) := by
    have hyb := abs_le.1 hy2
    rcases le_total 0 y with h | h
    · rw [abs_of_nonneg h]
      exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
        (by nlinarith [Real.pi_pos]))
    · rw [abs_of_nonpos h, mul_neg, Real.sin_neg]
      have := Real.sin_nonneg_of_nonneg_of_le_pi (x := π * -y) (by nlinarith [Real.pi_pos])
        (by nlinarith [Real.pi_pos])
      rw [mul_neg, Real.sin_neg] at this
      exact abs_of_nonpos (by linarith)
  rw [habs]
  unfold circleDist
  rw [← hy]
  have : 2 / π * (π * |y|) = 2 * |y| := by field_simp
  linarith
def dirBound (n t: ℝ): ℝ := if circleDist t = 0 then n else min n (1 / (2 * circleDist t))
theorem dirBound_le (n t: ℝ): dirBound n t ≤ n := by
  unfold dirBound
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _
theorem dirBound_nonneg {n: ℝ} (hn: 0 ≤ n) (t: ℝ): 0 ≤ dirBound n t := by
  unfold dirBound
  split_ifs
  · exact hn
  · exact le_min hn (by have := circleDist_nonneg t; positivity)
theorem dirBound_le_inv {n t: ℝ} (ht: circleDist t ≠ 0) :
    dirBound n t ≤ 1 / (2 * circleDist t) := by
  simp only [dirBound, ht, ↓reduceIte]
  exact min_le_right _ _
theorem norm_sum_ephase_le (A: ℕ) (t: ℝ) :
    ‖∑ h ∈ Icc (-(A : ℤ)) A, ephase (h * t)‖ ≤ dirBound (2 * A + 1) t := by
  have e : ∑ h ∈ Icc (-(A : ℤ)) A, ephase (h * t) =
      ephase (-(A * t)) * ∑ j ∈ range (2 * A + 1), ephase t ^ j := by
    rw [mul_sum]
    refine sum_nbij' (fun h => (h + A).toNat) (fun j => (j : ℤ) - A) ?_ ?_ ?_ ?_ ?_
    · intro h hh
      simp only [mem_Icc, mem_range] at hh ⊢
      omega
    · intro j hj
      simp only [mem_Icc, mem_range] at hj ⊢
      omega
    · intro h hh
      simp only [mem_Icc] at hh ⊢
      omega
    · intro j _
      simp
    · intro h hh
      simp only [mem_Icc] at hh
      rw [← ephase_natCast_mul, ← ephase_add]
      congr 1
      have : (((h + A).toNat : ℕ) : ℝ) = h + A := by
        exact_mod_cast Int.toNat_of_nonneg (by omega)
      rw [this]
      ring
  have htriv : ‖∑ h ∈ Icc (-(A : ℤ)) A, ephase (h * t)‖ ≤ 2 * A + 1 := by
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_ephase, sum_const, Int.card_Icc, nsmul_eq_mul, mul_one]
    have : (((A : ℤ) + 1 - -(A : ℤ)).toNat : ℝ) = 2 * A + 1 := by
      rw [show (A : ℤ) + 1 - -(A : ℤ) = ((2 * A + 1 : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
      push_cast
      ring
    rw [this]
  unfold dirBound
  split_ifs with h0
  · exact htriv
  · refine le_min htriv ?_
    have hpos : 0 < circleDist t := lt_of_le_of_ne (circleDist_nonneg t) (Ne.symm h0)
    have h4 := four_mul_circleDist_le t
    have hne : ephase t - 1 ≠ 0 := by
      intro h
      rw [h, norm_zero] at h4
      linarith
    have hne' : ephase t ≠ 1 := sub_ne_zero.1 hne
    rw [e, geom_sum_eq hne', norm_mul, norm_ephase, one_mul, norm_div]
    have hnum : ‖ephase t ^ (2 * A + 1) - 1‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_pow, norm_ephase, one_pow, norm_one]
      norm_num
    have hden : 0 < ‖ephase t - 1‖ := norm_pos_iff.2 hne
    calc ‖ephase t ^ (2 * A + 1) - 1‖ / ‖ephase t - 1‖ ≤ 2 / ‖ephase t - 1‖ :=
          div_le_div_of_nonneg_right hnum hden.le
      _ ≤ 2 / (4 * circleDist t) := div_le_div_of_nonneg_left (by norm_num) (by positivity) h4
      _ = 1 / (2 * circleDist t) := by field_simp; norm_num
theorem kerLe_phaseBox (ϑ: ℝ) (A B: ℕ) :
    KerLe (Icc (-(A : ℤ)) A) (Icc (-(B : ℤ)) B) (fun h k => ephase (ϑ * h * k))
      (Real.sqrt (∑ m ∈ Icc (-(2 * B : ℤ)) (2 * B), dirBound (2 * A + 1) (m * ϑ))) := by
  intro f
  set Γ := ∑ m ∈ Icc (-(2 * B : ℤ)) (2 * B), dirBound (2 * A + 1) (m * ϑ) with hΓ
  have hΓ0 : 0 ≤ Γ := sum_nonneg fun m _ => dirBound_nonneg (by positivity) _
  rw [Real.sq_sqrt hΓ0]
  set IA := Icc (-(A : ℤ)) A
  set IB := Icc (-(B : ℤ)) B
  set G : ℤ → ℤ → ℂ := fun k k' => ∑ h ∈ IA, ephase (h * ((k - k' : ℤ) * ϑ)) with hG
  have hGle : ∀ k k', ‖G k k'‖ ≤ dirBound (2 * A + 1) ((k - k' : ℤ) * ϑ) := fun k k' =>
    norm_sum_ephase_le A _
  have hGsymm : ∀ k k', ‖G k' k‖ = ‖G k k'‖ := by
    intro k k'
    have : G k' k = star (G k k') := by
      rw [hG]
      simp only [star_sum, star_ephase]
      refine sum_congr rfl fun h _ => ?_
      congr 1
      push_cast
      ring
    rw [this, norm_star]
  have hexp : ((∑ h ∈ IA, ‖∑ k ∈ IB, ephase (ϑ * h * k) * f k‖ ^ 2 : ℝ) : ℂ) =
      ∑ k ∈ IB, ∑ k' ∈ IB, f k * star (f k') * G k k' := by
    push_cast
    have : ∀ h, ((‖∑ k ∈ IB, ephase (ϑ * h * k) * f k‖ : ℝ) : ℂ) ^ 2 =
        ∑ k ∈ IB, ∑ k' ∈ IB, f k * star (f k') * ephase (h * ((k - k' : ℤ) * ϑ)) := by
      intro h
      rw [← Complex.mul_conj', ← Complex.star_def, star_sum, sum_mul_sum]
      refine sum_congr rfl fun k _ => sum_congr rfl fun k' _ => ?_
      rw [star_mul', star_ephase]
      have : ephase (ϑ * h * k) * ephase (-(ϑ * h * k')) = ephase (h * ((k - k' : ℤ) * ϑ)) := by
        rw [← ephase_add]
        congr 1
        push_cast
        ring
      rw [← this]
      ring
    simp_rw [this]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun k' _ => ?_
    rw [hG, mul_sum]
  have hreal : ∑ h ∈ IA, ‖∑ k ∈ IB, ephase (ϑ * h * k) * f k‖ ^ 2 ≤
      ∑ k ∈ IB, ∑ k' ∈ IB, ‖f k‖ * ‖f k'‖ * ‖G k k'‖ := by
    have h0 : 0 ≤ ∑ h ∈ IA, ‖∑ k ∈ IB, ephase (ϑ * h * k) * f k‖ ^ 2 :=
      sum_nonneg fun _ _ => sq_nonneg _
    calc _ = ‖((∑ h ∈ IA, ‖∑ k ∈ IB, ephase (ϑ * h * k) * f k‖ ^ 2 : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg h0]
      _ ≤ _ := by
          rw [hexp]
          refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => (norm_sum_le _ _).trans
            (sum_le_sum fun k' _ => le_of_eq ?_))
          rw [norm_mul, norm_mul, norm_star]
  have hamgm : ∑ k ∈ IB, ∑ k' ∈ IB, ‖f k‖ * ‖f k'‖ * ‖G k k'‖ ≤
      ∑ k ∈ IB, ‖f k‖ ^ 2 * ∑ k' ∈ IB, ‖G k k'‖ := by
    have h1 : ∑ k ∈ IB, ∑ k' ∈ IB, ‖f k‖ * ‖f k'‖ * ‖G k k'‖ ≤
        ∑ k ∈ IB, ∑ k' ∈ IB, (‖f k‖ ^ 2 / 2 * ‖G k k'‖ + ‖f k'‖ ^ 2 / 2 * ‖G k k'‖) :=
      sum_le_sum fun k _ => sum_le_sum fun k' _ => by
        have := two_mul_le_add_sq ‖f k‖ ‖f k'‖
        nlinarith [norm_nonneg (G k k')]
    have h2 : ∑ k ∈ IB, ∑ k' ∈ IB, ‖f k'‖ ^ 2 / 2 * ‖G k k'‖ =
        ∑ k ∈ IB, ∑ k' ∈ IB, ‖f k‖ ^ 2 / 2 * ‖G k k'‖ := by
      rw [sum_comm]
      exact sum_congr rfl fun k _ => sum_congr rfl fun k' _ => by rw [hGsymm]
    rw [sum_congr rfl fun k _ => sum_add_distrib, sum_add_distrib, h2] at h1
    refine h1.trans (le_of_eq ?_)
    rw [← two_mul, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_sum, mul_sum]
    exact sum_congr rfl fun k' _ => by ring
  have hrow : ∀ k ∈ IB, ∑ k' ∈ IB, ‖G k k'‖ ≤ Γ := by
    intro k hk
    calc ∑ k' ∈ IB, ‖G k k'‖ ≤ ∑ k' ∈ IB, dirBound (2 * A + 1) ((k - k' : ℤ) * ϑ) :=
          sum_le_sum fun k' _ => hGle k k'
      _ = ∑ m ∈ IB.image (fun k' => k - k'), dirBound (2 * A + 1) (m * ϑ) := by
          rw [sum_image fun a _ b _ h => by simpa using h]
      _ ≤ Γ := by
          refine sum_le_sum_of_subset_of_nonneg (fun m hm => ?_)
            fun m _ _ => dirBound_nonneg (by positivity) _
          obtain ⟨k', hk', rfl⟩ := mem_image.1 hm
          rw [mem_Icc] at hk hk' ⊢
          constructor <;> omega
  calc _ ≤ _ := hreal
    _ ≤ _ := hamgm
    _ ≤ ∑ k ∈ IB, ‖f k‖ ^ 2 * Γ :=
        sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hrow k hk) (sq_nonneg _)
    _ = Γ * ∑ k ∈ IB, ‖f k‖ ^ 2 := by rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
theorem circleDist_mul_ge {ϑ: ℝ} {c: ℤ} {d Q: ℕ} (hd: 0 < d) (hdQ: d ≤ Q)
    (hcop : Int.gcd c d = 1) (happ : |ϑ - c / d| ≤ 1 / (d * Q)) {j : ℤ} (hj : j ≠ 0)
    (hjd : 2 * |j| ≤ d) : 1 / (2 * d) ≤ circleDist (j * ϑ) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hQ' : (d : ℝ) ≤ Q := by exact_mod_cast hdQ
  have hndvd : ¬ (d : ℤ) ∣ j * c := by
    intro h
    have h1 : (d : ℤ) ∣ j := by
      have hc : IsCoprime (d : ℤ) c := by
        rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]
        exact hcop
      exact hc.dvd_of_dvd_mul_right h
    have h2 := Int.le_of_dvd (abs_pos.2 hj) ((dvd_abs _ _).2 h1)
    have : (1 : ℤ) ≤ |j| := Int.one_le_abs hj
    omega
  have h1 := one_div_le_circleDist_div hd hndvd
  have hjr : (2 : ℝ) * |(j : ℝ)| ≤ d := by exact_mod_cast hjd
  have herr : |(j : ℝ)| * |ϑ - c / d| ≤ 1 / (2 * d) := by
    calc |(j : ℝ)| * |ϑ - c / d| ≤ (d / 2) * (1 / (d * Q)) :=
          mul_le_mul (by linarith) happ (abs_nonneg _) (by positivity)
      _ = 1 / (2 * Q) := by field_simp
      _ ≤ 1 / (2 * d) := one_div_le_one_div_of_le (by positivity) (by linarith)
  have h2 := circleDist_add_le ((j : ℝ) * ϑ) (((j * c : ℤ) : ℝ) / d - j * ϑ)
  rw [add_sub_cancel] at h2
  have e : |((j * c : ℤ) : ℝ) / d - j * ϑ| = |(j : ℝ)| * |ϑ - c / d| := by
    rw [← abs_mul, abs_sub_comm]
    congr 1
    push_cast
    ring
  rw [e] at h2
  have : 1 / (d : ℝ) = 1 / (2 * d) + 1 / (2 * d) := by field_simp; norm_num
  linarith
private theorem card_bucket_le_two {ϑ: ℝ} {d: ℕ} (hd: 0 < d) (T: Finset ℤ)
    (hsep : ∀ m ∈ T, ∀ m' ∈ T, m ≠ m' → 1 / (2 * d) ≤ circleDist ((m - m' : ℤ) * ϑ)) (j : ℕ)
    (hT : ∀ m ∈ T, ⌊4 * d * circleDist (m * ϑ)⌋₊ = j) : T.card ≤ 2 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  set sgn : ℤ → Bool := fun m => decide (0 ≤ (m : ℝ) * ϑ - round ((m : ℝ) * ϑ))
  have hfib : ∀ b ∈ T.image sgn, (T.filter fun m => sgn m = b).card ≤ 1 := by
    intro b _
    refine card_le_one.2 fun m hm m' hm' => ?_
    by_contra hne
    rw [mem_filter] at hm hm'
    have hs := hsep m hm.1 m' hm'.1 hne
    have hj := hT m hm.1
    have hj' := hT m' hm'.1
    set y := (m : ℝ) * ϑ - round ((m : ℝ) * ϑ)
    set y' := (m' : ℝ) * ϑ - round ((m' : ℝ) * ϑ)
    have hb : (0 ≤ y ↔ 0 ≤ y') := by
      have h := hm.2.trans hm'.2.symm
      simp only [sgn, decide_eq_decide] at h
      exact h
    have hy0 : 0 ≤ 4 * d * |y| := by positivity
    have hy0' : 0 ≤ 4 * d * |y'| := by positivity
    have hyl := Nat.floor_le hy0
    have hyu := Nat.lt_floor_add_one (4 * d * |y|)
    have hyl' := Nat.floor_le hy0'
    have hyu' := Nat.lt_floor_add_one (4 * d * |y'|)
    simp only [circleDist] at hj hj'
    rw [hj] at hyl hyu
    rw [hj'] at hyl' hyu'
    have key : |4 * d * y - 4 * d * y'| < 1 := by
      by_cases h : 0 ≤ y
      · have h' := hb.1 h
        rw [abs_of_nonneg h] at hyl hyu
        rw [abs_of_nonneg h'] at hyl' hyu'
        exact abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩
      · have h' : ¬ 0 ≤ y' := fun h' => h (hb.2 h')
        push Not at h h'
        rw [abs_of_neg h] at hyl hyu
        rw [abs_of_neg h'] at hyl' hyu'
        exact abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩
    have hclose : |y - y'| < 1 / (4 * d) := by
      have e : |4 * d * y - 4 * d * y'| = 4 * d * |y - y'| := by
        rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]
      rw [lt_div_iff₀ (by positivity)]
      linarith
    have hdist : circleDist ((m - m' : ℤ) * ϑ) ≤ |y - y'| := by
      calc circleDist ((m - m' : ℤ) * ϑ)
          ≤ |((m - m' : ℤ) : ℝ) * ϑ - ((round ((m : ℝ) * ϑ) - round ((m' : ℝ) * ϑ) : ℤ) : ℝ)| :=
            circleDist_le_abs_sub _ _
        _ = |y - y'| := by congr 1; push_cast; ring
    have : 1 / (4 * (d : ℝ)) < 1 / (2 * d) := one_div_lt_one_div_of_lt (by positivity)
      (by linarith)
    linarith
  calc T.card ≤ 1 * (T.image sgn).card := card_le_mul_card_image T 1 hfib
    _ ≤ 1 * (univ : Finset Bool).card := by gcongr; exact subset_univ _
    _ = 2 := by simp
private theorem sum_inv_le_one_add_log (n: ℕ) :
    ∑ j ∈ Icc 1 n, (1 : ℝ) / j ≤ 1 + Real.log n := by
  have h := harmonic_le_one_add_log n
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  simpa [one_div] using h
private theorem sum_block_le {ϑ: ℝ} {d: ℕ} (hd: 0 < d) {n: ℝ} (hn: 0 ≤ n) (T: Finset ℤ)
    (hsep : ∀ m ∈ T, ∀ m' ∈ T, m ≠ m' → 1 / (2 * d) ≤ circleDist ((m - m' : ℤ) * ϑ)) :
    ∑ m ∈ T, dirBound n (m * ϑ) ≤ 2 * n + 4 * d * (1 + Real.log (2 * d)) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  set bucket : ℤ → ℕ := fun m => ⌊4 * d * circleDist (m * ϑ)⌋₊
  have hmaps : ∀ m ∈ T, bucket m ∈ range (2 * d + 1) := by
    intro m _
    rw [mem_range, Nat.lt_succ_iff]
    refine Nat.floor_le_of_le ?_
    have := circleDist_le_half (m * ϑ)
    push_cast
    nlinarith
  rw [← sum_fiberwise_of_maps_to hmaps]
  set bnd : ℕ → ℝ := fun j => if j = 0 then n else 2 * d / j with hbnd
  have hb : ∀ j ∈ range (2 * d + 1), ∑ m ∈ T with bucket m = j, dirBound n (m * ϑ) ≤ 2 * bnd j := by
    intro j _
    have hcard := card_bucket_le_two hd (T.filter fun m => bucket m = j)
      (fun m hm m' hm' hne => hsep m (mem_filter.1 hm).1 m' (mem_filter.1 hm').1 hne) j
      (fun m hm => (mem_filter.1 hm).2)
    have hpt : ∀ m ∈ T.filter (fun m => bucket m = j), dirBound n (m * ϑ) ≤ bnd j := by
      intro m hm
      have hj := (mem_filter.1 hm).2
      rw [hbnd]
      dsimp only
      split_ifs with h0
      · exact dirBound_le _ _
      ·
        have hjpos : (0 : ℝ) < j := by exact_mod_cast Nat.pos_of_ne_zero h0
        have hfl : (j : ℝ) ≤ 4 * d * circleDist (m * ϑ) := by
          rw [← hj]
          exact Nat.floor_le (by have := circleDist_nonneg (m * ϑ); positivity)
        have hc : 0 < circleDist (m * ϑ) := by
          by_contra hc
          have : circleDist (m * ϑ) = 0 := le_antisymm (not_lt.1 hc) (circleDist_nonneg _)
          rw [this] at hfl
          linarith
        calc dirBound n (m * ϑ) ≤ 1 / (2 * circleDist (m * ϑ)) := dirBound_le_inv hc.ne'
          _ ≤ 2 * d / j := by
              rw [div_le_div_iff₀ (by positivity) hjpos]
              nlinarith
    have hbj : 0 ≤ bnd j := by
      rw [hbnd]
      dsimp only
      split_ifs
      · exact hn
      · positivity
    calc ∑ m ∈ T with bucket m = j, dirBound n (m * ϑ) ≤ ∑ m ∈ T with bucket m = j, bnd j :=
          sum_le_sum hpt
      _ = (T.filter fun m => bucket m = j).card * bnd j := by rw [sum_const, nsmul_eq_mul]
      _ ≤ 2 * bnd j := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hbj
  refine (sum_le_sum hb).trans ?_
  rw [← mul_sum, range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega)]
  have htail : ∑ j ∈ Ico (0 + 1) (2 * d + 1), bnd j = 2 * d * ∑ j ∈ Icc 1 (2 * d), (1 : ℝ) / j := by
    rw [mul_sum]
    refine sum_congr (by ext j; simp) fun j hj => ?_
    have hj0 : j ≠ 0 := by simp at hj; omega
    simp only [hbnd, hj0, ↓reduceIte]
    ring
  rw [htail]
  have hlog := sum_inv_le_one_add_log (2 * d)
  have : bnd 0 = n := by simp [hbnd]
  rw [this]
  push_cast at hlog ⊢
  nlinarith
theorem sum_dirBound_le {ϑ: ℝ} {c: ℤ} {d Q: ℕ} (hd: 0 < d) (hdQ: d ≤ Q)
    (hcop : Int.gcd c d = 1) (happ : |ϑ - c / d| ≤ 1 / (d * Q)) (M : ℕ) {n : ℝ} (hn : 0 ≤ n) :
    ∑ m ∈ Icc (-(M : ℤ)) M, dirBound n (m * ϑ) ≤
      (4 * M / d + 1) * (2 * n + 4 * d * (1 + Real.log (2 * d))) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  set ℓ := d / 2 + 1 with hℓ
  have hℓ0 : 0 < ℓ := by omega
  set blk : ℤ → ℕ := fun m => (m + M).toNat / ℓ
  have hmaps : ∀ m ∈ Icc (-(M : ℤ)) M, blk m ∈ range (2 * M / ℓ + 1) := by
    intro m hm
    rw [mem_Icc] at hm
    rw [mem_range, Nat.lt_succ_iff]
    exact Nat.div_le_div_right (by omega)
  rw [← sum_fiberwise_of_maps_to hmaps]
  have hW : 0 ≤ 2 * n + 4 * d * (1 + Real.log (2 * d)) := by
    have : 0 ≤ Real.log (2 * d) := Real.log_nonneg (by
      have : (1 : ℝ) ≤ d := by exact_mod_cast hd
      linarith)
    positivity
  have hblock : ∀ q ∈ range (2 * M / ℓ + 1),
      ∑ m ∈ Icc (-(M : ℤ)) M with blk m = q, dirBound n (m * ϑ) ≤
        2 * n + 4 * d * (1 + Real.log (2 * d)) := by
    intro q _
    refine sum_block_le hd hn _ fun m hm m' hm' hne => ?_
    rw [mem_filter, mem_Icc] at hm hm'
    refine circleDist_mul_ge hd hdQ hcop happ (sub_ne_zero.2 hne) ?_
    have h1 := hm.2
    have h2 := hm'.2
    simp only [blk] at h1 h2
    have hq1 := Nat.div_add_mod (m + M).toNat ℓ
    have hq2 := Nat.div_add_mod (m' + M).toNat ℓ
    have hr1 := Nat.mod_lt (m + M).toNat hℓ0
    have hr2 := Nat.mod_lt (m' + M).toNat hℓ0
    rw [h1] at hq1
    rw [h2] at hq2
    have e1 : (((m + M).toNat : ℕ) : ℤ) = m + M := Int.toNat_of_nonneg (by omega)
    have e2 : (((m' + M).toNat : ℕ) : ℤ) = m' + M := Int.toNat_of_nonneg (by omega)
    have : |m - m'| < ℓ := by
      rw [abs_lt]
      constructor <;> zify at hq1 hq2 hr1 hr2 <;> omega
    omega
  calc _ ≤ ∑ q ∈ range (2 * M / ℓ + 1), (2 * n + 4 * d * (1 + Real.log (2 * d))) :=
        sum_le_sum hblock
    _ = ((2 * M / ℓ : ℕ) + 1 : ℝ) * (2 * n + 4 * d * (1 + Real.log (2 * d))) := by
        rw [sum_const, card_range, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ (4 * M / d + 1) * (2 * n + 4 * d * (1 + Real.log (2 * d))) := by
        refine mul_le_mul_of_nonneg_right ?_ hW
        have h1 : ((2 * M / ℓ : ℕ) : ℝ) ≤ (2 * M : ℕ) / (ℓ : ℝ) := Nat.cast_div_le
        have h2 : (d : ℝ) ≤ 2 * ℓ := by
          have : d ≤ 2 * ℓ := by omega
          exact_mod_cast this
        have h3 : ((2 * M : ℕ) : ℝ) / ℓ ≤ 4 * M / d := by
          rw [div_le_div_iff₀ (by exact_mod_cast hℓ0) hd']
          push_cast
          nlinarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
        linarith
theorem kerLe_detPhase (ϑ: ℝ) (A B: ℕ) {Γ₁ Γ₂: ℝ}
    (h₁ : KerLe (Icc (-(B : ℤ)) B) (Icc (-(A : ℤ)) A) (fun l h => ephase (-ϑ * l * h)) Γ₁)
    (h₂ : KerLe (Icc (-(A : ℤ)) A) (Icc (-(B : ℤ)) B) (fun h l => ephase (ϑ * h * l)) Γ₂) :
    KerLe (Icc (-(A : ℤ)) A ×ˢ Icc (-(B : ℤ)) B) (Icc (-(A : ℤ)) A ×ˢ Icc (-(B : ℤ)) B)
      (fun p p' => ephase (ϑ * (p.1 * p'.2 - p.2 * p'.1))) (Γ₁ * Γ₂) := by
  intro f
  set IA := Icc (-(A : ℤ)) A
  set IB := Icc (-(B : ℤ)) B
  set g : ℤ → ℤ → ℂ := fun l₁ l₂ => ∑ h₂ ∈ IA, ephase (-ϑ * l₁ * h₂) * f (h₂, l₂) with hg
  have hE : ∀ p : ℤ × ℤ, ∑ p' ∈ IA ×ˢ IB, ephase (ϑ * (p.1 * p'.2 - p.2 * p'.1)) * f p' =
      ∑ l₂ ∈ IB, ephase (ϑ * p.1 * l₂) * g p.2 l₂ := by
    intro p
    rw [sum_product, sum_comm]
    refine sum_congr rfl fun l₂ _ => ?_
    rw [hg, mul_sum]
    refine sum_congr rfl fun h₂ _ => ?_
    rw [← mul_assoc, ← ephase_add]
    congr 2
    ring
  calc ∑ p ∈ IA ×ˢ IB, ‖∑ p' ∈ IA ×ˢ IB, ephase (ϑ * (p.1 * p'.2 - p.2 * p'.1)) * f p'‖ ^ 2
      = ∑ l₁ ∈ IB, ∑ h₁ ∈ IA, ‖∑ l₂ ∈ IB, ephase (ϑ * h₁ * l₂) * g l₁ l₂‖ ^ 2 := by
        rw [sum_product, sum_comm]
        exact sum_congr rfl fun l₁ _ => sum_congr rfl fun h₁ _ => by rw [hE]
    _ ≤ ∑ l₁ ∈ IB, Γ₂ ^ 2 * ∑ l₂ ∈ IB, ‖g l₁ l₂‖ ^ 2 := sum_le_sum fun l₁ _ => h₂ (g l₁)
    _ = Γ₂ ^ 2 * ∑ l₂ ∈ IB, ∑ l₁ ∈ IB, ‖∑ h₂ ∈ IA, ephase (-ϑ * l₁ * h₂) * f (h₂, l₂)‖ ^ 2 := by
        rw [← mul_sum, sum_comm]
    _ ≤ Γ₂ ^ 2 * ∑ l₂ ∈ IB, Γ₁ ^ 2 * ∑ h₂ ∈ IA, ‖f (h₂, l₂)‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun l₂ _ => h₁ fun h₂ => f (h₂, l₂))
          (sq_nonneg _)
    _ = (Γ₁ * Γ₂) ^ 2 * ∑ p ∈ IA ×ˢ IB, ‖f p‖ ^ 2 := by
        rw [sum_product, sum_comm, ← mul_sum]
        ring
end Erdos408.OneSided
end
end

section
noncomputable section
namespace Erdos408.OneSided
open Finset Real
private def latQ (α Y: ℝ) (h l: ℤ): ℝ := (h + l * α) ^ 2 + (l / Y) ^ 2
private theorem latQ_pos {α Y: ℝ} (hY: 0 < Y) {h l: ℤ} (hne: (h, l) ≠ (0, 0)) :
    0 < latQ α Y h l := by
  unfold latQ
  by_cases hl : l = 0
  · have hh : h ≠ 0 := fun hh => hne (by rw [hh, hl])
    subst hl
    have : (h : ℝ) ≠ 0 := by exact_mod_cast hh
    simp only [Int.cast_zero, zero_mul, add_zero, zero_div, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    positivity
  · have : (l : ℝ) / Y ≠ 0 := div_ne_zero (by exact_mod_cast hl) hY.ne'
    positivity
private theorem exists_latQ_min (α: ℝ) {Y: ℝ} (hY: 0 < Y) :
    ∃ v : ℤ × ℤ, v ≠ (0, 0) ∧ ∀ w : ℤ × ℤ, w ≠ (0, 0) → latQ α Y v.1 v.2 ≤ latQ α Y w.1 w.2 := by
  set H : ℕ := ⌈1 + Y * |α|⌉₊
  set Lb : ℕ := ⌈Y⌉₊
  set S := ((Icc (-(H : ℤ)) H) ×ˢ (Icc (-(Lb : ℤ)) Lb)).erase (0, 0)
  have h10 : ((1 : ℤ), (0 : ℤ)) ∈ S := by
    refine mem_erase.2 ⟨by decide, mem_product.2 ⟨mem_Icc.2 ⟨by omega, ?_⟩, mem_Icc.2 ⟨by omega,
      by omega⟩⟩⟩
    have : (1 : ℕ) ≤ H := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by positivity)).ne'
    show (1 : ℤ) ≤ H
    exact_mod_cast this
  obtain ⟨v, hv, hmin⟩ := S.exists_min_image (fun w => latQ α Y w.1 w.2) ⟨_, h10⟩
  refine ⟨v, (mem_erase.1 hv).1, fun w hw => ?_⟩
  by_cases hwS : w ∈ S
  · exact hmin w hwS
  ·
    have h1 : latQ α Y 1 0 = 1 := by simp [latQ]
    refine (hmin _ h10).trans (h1.symm ▸ ?_)
    by_contra hlt
    push Not at hlt
    apply hwS
    refine mem_erase.2 ⟨hw, mem_product.2 ⟨?_, ?_⟩⟩
    · have hx : (w.1 + w.2 * α) ^ 2 ≤ 1 := by
        have := sq_nonneg ((w.2 : ℝ) / Y)
        unfold latQ at hlt
        linarith
      have hy : ((w.2 : ℝ) / Y) ^ 2 ≤ 1 := by
        have := sq_nonneg ((w.1 : ℝ) + w.2 * α)
        unfold latQ at hlt
        linarith
      have hx' := sq_le_one_iff_abs_le_one _ |>.1 hx
      have hy' : |(w.2 : ℝ)| ≤ Y := by
        have := sq_le_one_iff_abs_le_one _ |>.1 hy
        rw [abs_le] at this ⊢
        constructor
        · have := (le_div_iff₀ hY).1 this.1
          linarith
        · exact (div_le_iff₀ hY).1 this.2 |>.trans (by linarith)
      have hw1 : |(w.1 : ℝ)| ≤ 1 + Y * |α| := by
        calc |(w.1 : ℝ)| = |(w.1 + w.2 * α) - w.2 * α| := by ring_nf
          _ ≤ |(w.1 : ℝ) + w.2 * α| + |(w.2 : ℝ) * α| := abs_sub _ _
          _ ≤ 1 + Y * |α| := by
              rw [abs_mul]
              have := mul_le_mul_of_nonneg_right hy' (abs_nonneg α)
              linarith
      have hH := Nat.le_ceil (1 + Y * |α|)
      have : |(w.1 : ℝ)| ≤ H := hw1.trans hH
      rw [abs_le] at this
      rw [mem_Icc]
      constructor <;> [exact_mod_cast (by linarith : -(H : ℝ) ≤ w.1);
        exact_mod_cast (by linarith : (w.1 : ℝ) ≤ H)]
    · have hy : ((w.2 : ℝ) / Y) ^ 2 ≤ 1 := by
        have := sq_nonneg ((w.1 : ℝ) + w.2 * α)
        unfold latQ at hlt
        linarith
      have hy' : |(w.2 : ℝ)| ≤ Y := by
        have := sq_le_one_iff_abs_le_one _ |>.1 hy
        rw [abs_le] at this ⊢
        constructor
        · have := (le_div_iff₀ hY).1 this.1
          linarith
        · exact (div_le_iff₀ hY).1 this.2 |>.trans (by linarith)
      have : |(w.2 : ℝ)| ≤ Lb := hy'.trans (Nat.le_ceil Y)
      rw [abs_le] at this
      rw [mem_Icc]
      constructor <;> [exact_mod_cast (by linarith : -(Lb : ℝ) ≤ w.2);
        exact_mod_cast (by linarith : (w.2 : ℝ) ≤ Lb)]
private theorem int_abs_le_floor {m: ℤ} {r: ℝ} (h: |(m: ℝ)| ≤ r): |m| ≤ (⌊r⌋₊ : ℤ) := by
  have h1 : ((m.natAbs : ℕ) : ℝ) ≤ r := by rwa [Nat.cast_natAbs, Int.cast_abs]
  have h2 : m.natAbs ≤ ⌊r⌋₊ := Nat.le_floor h1
  rw [Int.abs_eq_natAbs]
  exact_mod_cast h2
private theorem sq_det_le (a b c d: ℝ): (a * d - b * c) ^ 2 ≤ (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a * c + b * d)]
theorem exists_lattice_box {α Y c: ℝ} (hY: 1 ≤ Y) (hc: 0 < c)
    (hYc : 8 * c ≤ Y ^ (1 / 10 : ℝ))
    (hgood : ∀ l : ℕ, 1 ≤ l → (l : ℝ) ≤ Y ^ (1 / 5 : ℝ) →
      Y ^ (-(7 / 10 : ℝ)) < circleDist (l * α)) :
    ∃ h₁ l₁ h₂ l₂ : ℤ, h₁ * l₂ - l₁ * h₂ = 1 ∧ ∃ A' B' : ℕ,
      (A' : ℝ) * B' ≤ 6 * c ^ 2 * Y ∧ (A' : ℝ) ≤ Y ^ (9 / 10 : ℝ) ∧ (B' : ℝ) ≤ Y ^ (9 / 10 : ℝ) ∧
      ∀ h l : ℤ, |(l : ℝ)| ≤ c * Y → |h + l * α| ≤ c →
        |h * l₂ - l * h₂| ≤ A' ∧ |h₁ * l - l₁ * h| ≤ B' := by
  have hY0 : 0 < Y := by linarith
  set t := Y ^ (1 / 10 : ℝ) with ht
  have ht1 : 1 ≤ t := Real.one_le_rpow hY (by norm_num)
  have hpow : ∀ n : ℕ, Y ^ ((n : ℝ) / 10) = t ^ n := by
    intro n
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hY0.le]
    ring_nf
  have hYt : Y = t ^ 10 := by
    rw [← hpow 10]
    norm_num
  have ht2 : Y ^ (1 / 5 : ℝ) = t ^ 2 := by rw [← hpow 2]; norm_num
  have ht9 : Y ^ (9 / 10 : ℝ) = t ^ 9 := by rw [← hpow 9]; norm_num
  have ht7 : Y ^ (-(7 / 10 : ℝ)) = (t ^ 7)⁻¹ := by
    rw [Real.rpow_neg hY0.le, ← hpow 7]
    norm_num
  rw [ht2, ht7] at hgood
  rw [ht9]
  obtain ⟨v, hv0, hmin⟩ := exists_latQ_min α hY0
  set h₁ := v.1
  set l₁ := v.2
  set Λ := latQ α Y h₁ l₁ with hΛ
  have hΛ0 : 0 < Λ := latQ_pos hY0 hv0
  have hΛup : Y * Λ ≤ 5 := by
    set n := ⌈Real.sqrt Y⌉₊
    have hn : 0 < n := Nat.ceil_pos.2 (Real.sqrt_pos.2 hY0)
    obtain ⟨j, k, hk0, hkn, hjk⟩ := Real.exists_int_int_abs_mul_sub_le α hn
    have hne : ((-j : ℤ), k) ≠ (0, 0) := fun h => by
      simp only [Prod.mk.injEq] at h
      omega
    have hle := hmin _ hne
    have hsY : Real.sqrt Y ≤ n := Nat.le_ceil _
    have hn1 : (n : ℝ) ≤ Real.sqrt Y + 1 := (Nat.ceil_lt_add_one (Real.sqrt_nonneg _)).le
    have hsq : Real.sqrt Y ^ 2 = Y := Real.sq_sqrt hY0.le
    have hs1 : 1 ≤ Real.sqrt Y := by rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hY
    have hk : (k : ℝ) ≤ n := by exact_mod_cast hkn
    have hk0' : (0 : ℝ) < k := by exact_mod_cast hk0
    have h1 : ((-j : ℤ) + k * α) ^ 2 ≤ 1 / Y := by
      have e : ((-j : ℤ) : ℝ) + k * α = k * α - j := by push_cast; ring
      rw [e, ← sq_abs]
      have hb : 1 / ((n : ℝ) + 1) ≤ 1 / Real.sqrt Y :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      calc |(k : ℝ) * α - j| ^ 2 ≤ (1 / Real.sqrt Y) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) (hjk.trans hb) 2
        _ = 1 / Y := by rw [div_pow, hsq, one_pow]
    have h2 : ((k : ℝ) / Y) ^ 2 ≤ 4 / Y := by
      rw [div_pow, div_le_div_iff₀ (by positivity) hY0]
      have : (k : ℝ) ^ 2 ≤ 4 * Y := by
        calc (k : ℝ) ^ 2 ≤ (2 * Real.sqrt Y) ^ 2 := pow_le_pow_left₀ hk0'.le (by linarith) 2
          _ = 4 * Y := by rw [mul_pow, hsq]; norm_num
      have := mul_le_mul_of_nonneg_right this hY0.le
      linarith
    have : Λ ≤ 5 / Y := by
      refine hle.trans ?_
      unfold latQ
      have : (5 : ℝ) / Y = 1 / Y + 4 / Y := by ring
      rw [this]
      exact add_le_add h1 h2
    rwa [le_div_iff₀ hY0, mul_comm] at this
  have hΛlow : 1 ≤ t ^ 16 * Λ := by
    by_contra hlt
    push Not at hlt
    set x₁ := (h₁ : ℝ) + l₁ * α
    have hΛt : Λ < (t ^ 8)⁻¹ ^ 2 := by
      have e : (t ^ 8)⁻¹ ^ 2 = 1 / t ^ 16 := by rw [inv_pow, ← pow_mul, one_div]
      rw [e, lt_div_iff₀ (by positivity)]
      linarith [mul_comm Λ (t ^ 16)]
    have hx : x₁ ^ 2 < (t ^ 8)⁻¹ ^ 2 := by
      refine lt_of_le_of_lt ?_ hΛt
      have := sq_nonneg ((l₁ : ℝ) / Y)
      simp only [hΛ, latQ, x₁]
      linarith
    have hy : ((l₁ : ℝ) / Y) ^ 2 < (t ^ 8)⁻¹ ^ 2 := by
      refine lt_of_le_of_lt ?_ hΛt
      have := sq_nonneg x₁
      simp only [hΛ, latQ, x₁] at this ⊢
      linarith
    have hx' : |x₁| < (t ^ 8)⁻¹ := abs_lt_of_sq_lt_sq hx (by positivity)
    have hy' : |(l₁ : ℝ) / Y| < (t ^ 8)⁻¹ := abs_lt_of_sq_lt_sq hy (by positivity)
    have hl₁ : |(l₁ : ℝ)| < t ^ 2 := by
      rw [abs_div, abs_of_pos hY0, div_lt_iff₀ hY0, hYt] at hy'
      have : (t ^ 8)⁻¹ * t ^ 10 = t ^ 2 := by
        field_simp
      linarith
    have ht8 : (t ^ 8)⁻¹ ≤ (t ^ 7)⁻¹ := inv_anti₀ (by positivity)
      (pow_le_pow_right₀ ht1 (by norm_num))
    by_cases hl0 : l₁ = 0
    ·
      have hh : |(h₁ : ℝ)| < 1 := by
        have : x₁ = h₁ := by simp [x₁, hl0]
        rw [← this]
        exact hx'.trans_le (inv_le_one_of_one_le₀ (one_le_pow₀ ht1))
      have : h₁ = 0 := by
        have : |h₁| < 1 := by exact_mod_cast hh
        exact Int.abs_lt_one_iff.1 this
      exact hv0 (Prod.ext this hl0)
    ·
      have hl : 1 ≤ l₁.natAbs := Int.natAbs_pos.2 hl0
      have hlr : ((l₁.natAbs : ℕ) : ℝ) = |(l₁ : ℝ)| := by
        rw [Nat.cast_natAbs, Int.cast_abs]
      have hg := hgood l₁.natAbs hl (by rw [hlr]; exact hl₁.le)
      have hcd : circleDist ((l₁.natAbs : ℝ) * α) ≤ |x₁| := by
        rcases le_or_gt 0 l₁ with hpos | hneg
        · have : ((l₁.natAbs : ℕ) : ℝ) = l₁ := by
            rw [hlr, abs_of_nonneg (by exact_mod_cast hpos)]
          rw [this]
          calc circleDist (l₁ * α) ≤ |l₁ * α - ((-h₁ : ℤ) : ℝ)| := circleDist_le_abs_sub _ _
            _ = |x₁| := by congr 1; push_cast; simp only [x₁]; ring
        · have : ((l₁.natAbs : ℕ) : ℝ) = -l₁ := by
            rw [hlr, abs_of_neg (by exact_mod_cast hneg)]
          rw [this]
          calc circleDist (-l₁ * α) ≤ |-l₁ * α - ((h₁ : ℤ) : ℝ)| := circleDist_le_abs_sub _ _
            _ = |x₁| := by rw [← abs_neg]; congr 1; simp only [x₁]; ring
      linarith
  have hprim : Int.gcd h₁ l₁ = 1 := by
    set g := Int.gcd h₁ l₁
    obtain ⟨a, ha⟩ := Int.gcd_dvd_left (a := h₁) (b := l₁)
    obtain ⟨b, hb⟩ := Int.gcd_dvd_right (a := h₁) (b := l₁)
    have hg0 : g ≠ 0 := fun h => hv0 (by
      rw [Int.gcd_eq_zero_iff] at h
      exact Prod.ext h.1 h.2)
    by_contra hg1
    have hg2 : 2 ≤ g := by omega
    have hab : (a, b) ≠ (0, 0) := fun h => by
      simp only [Prod.mk.injEq] at h
      exact hv0 (Prod.ext (by change h₁ = 0; rw [ha, h.1, mul_zero])
        (by change l₁ = 0; rw [hb, h.2, mul_zero]))
    have hle := hmin _ hab
    have hscale : Λ = (g : ℝ) ^ 2 * latQ α Y a b := by
      simp only [hΛ, latQ]
      rw [show (h₁ : ℝ) = g * a by exact_mod_cast ha, show (l₁ : ℝ) = g * b by exact_mod_cast hb]
      ring
    have hpos := latQ_pos hY0 hab (α := α)
    have : (4 : ℝ) ≤ (g : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ g := by exact_mod_cast hg2
      nlinarith
    simp only at hle
    nlinarith
  set h₂' := -Int.gcdB h₁ l₁
  set l₂' := Int.gcdA h₁ l₁
  have hdet' : h₁ * l₂' - l₁ * h₂' = 1 := by
    have := Int.gcd_eq_gcd_ab h₁ l₁
    rw [hprim] at this
    simp only [h₂', l₂']
    push_cast at this
    linarith
  set x₁ := (h₁ : ℝ) + l₁ * α with hx₁
  set y₁ := (l₁ : ℝ) / Y with hy₁
  have hΛxy : Λ = x₁ ^ 2 + y₁ ^ 2 := by simp only [hΛ, latQ, x₁, y₁]
  set ip := x₁ * ((h₂' : ℝ) + l₂' * α) + y₁ * ((l₂' : ℝ) / Y) with hip
  set k := round (ip / Λ)
  set h₂ := h₂' - k * h₁
  set l₂ := l₂' - k * l₁
  have hdet : h₁ * l₂ - l₁ * h₂ = 1 := by
    simp only [h₂, l₂]
    linear_combination hdet'
  set x₂ := (h₂ : ℝ) + l₂ * α with hx₂
  set y₂ := (l₂ : ℝ) / Y with hy₂
  have hip2 : |x₁ * x₂ + y₁ * y₂| ≤ Λ / 2 := by
    have e : x₁ * x₂ + y₁ * y₂ = Λ * (ip / Λ - k) := by
      rw [mul_sub, mul_div_cancel₀ _ hΛ0.ne', hip, hΛxy]
      simp only [x₂, y₂, h₂, l₂]
      push_cast
      ring
    rw [e, abs_mul, abs_of_pos hΛ0]
    have := mul_le_mul_of_nonneg_left (abs_sub_round (ip / Λ)) hΛ0.le
    linarith
  have hdetR : x₁ * y₂ - y₁ * x₂ = 1 / Y := by
    have hd : ((h₁ * l₂ - l₁ * h₂ : ℤ) : ℝ) = 1 := by exact_mod_cast hdet
    push_cast at hd
    simp only [x₁, y₁, x₂, y₂]
    field_simp
    linear_combination hd
  have hv2 : Λ * (x₂ ^ 2 + y₂ ^ 2) ≤ Λ ^ 2 / 4 + 1 / Y ^ 2 := by
    have hL : Λ * (x₂ ^ 2 + y₂ ^ 2) = (x₁ * x₂ + y₁ * y₂) ^ 2 + (x₁ * y₂ - y₁ * x₂) ^ 2 := by
      rw [hΛxy]
      ring
    rw [hL, hdetR, div_pow, one_pow]
    have := sq_abs (x₁ * x₂ + y₁ * y₂)
    have h2 : |x₁ * x₂ + y₁ * y₂| ^ 2 ≤ (Λ / 2) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hip2 2
    linarith
  set lam := Real.sqrt Λ with hlam
  have hlam0 : 0 < lam := Real.sqrt_pos.2 hΛ0
  have hlam2 : lam ^ 2 = Λ := Real.sq_sqrt hΛ0.le
  refine ⟨h₁, l₁, h₂, l₂, hdet, ⌊4 * c / lam⌋₊, ⌊3 / 2 * c * Y * lam⌋₊, ?_, ?_, ?_, ?_⟩
  ·
    calc (⌊4 * c / lam⌋₊ : ℝ) * ⌊3 / 2 * c * Y * lam⌋₊ ≤ (4 * c / lam) * (3 / 2 * c * Y * lam) :=
          mul_le_mul (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity))
            (Nat.cast_nonneg _) (by positivity)
      _ = 6 * c ^ 2 * Y := by field_simp; ring
  ·
    have hA : (4 * c / lam) ^ 2 ≤ (t ^ 9) ^ 2 := by
      rw [div_pow, hlam2, div_le_iff₀ hΛ0]
      have h1 : (4 * c) ^ 2 ≤ t ^ 2 / 4 := by
        have := pow_le_pow_left₀ (by positivity) hYc 2
        linarith
      have h2 : t ^ 2 * 1 ≤ t ^ 2 * (t ^ 16 * Λ) :=
        mul_le_mul_of_nonneg_left hΛlow (by positivity)
      have e : (t ^ 9) ^ 2 * Λ = t ^ 2 * (t ^ 16 * Λ) := by ring
      rw [e]
      have : 0 ≤ t ^ 2 := by positivity
      linarith
    exact (Nat.floor_le (by positivity)).trans
      ((pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 hA)
  ·
    have hB : (3 / 2 * c * Y * lam) ^ 2 ≤ (t ^ 9) ^ 2 := by
      have e : (3 / 2 * c * Y * lam) ^ 2 = 9 / 4 * c ^ 2 * Y * (Y * Λ) := by
        rw [← hlam2]
        ring
      rw [e]
      have h1 : c ^ 2 ≤ t ^ 2 / 64 := by
        have := pow_le_pow_left₀ (by positivity) hYc 2
        linarith
      have h2 : 9 / 4 * c ^ 2 * Y * (Y * Λ) ≤ 9 / 4 * c ^ 2 * Y * 5 :=
        mul_le_mul_of_nonneg_left hΛup (by positivity)
      have h3 : 9 / 4 * c ^ 2 * Y * 5 ≤ 9 / 4 * (t ^ 2 / 64) * Y * 5 := by
        have : 0 ≤ Y := hY0.le
        gcongr
      have h4 : t ^ 12 ≤ t ^ 18 := pow_le_pow_right₀ ht1 (by norm_num)
      have e2 : 9 / 4 * (t ^ 2 / 64) * Y * 5 = 45 / 256 * t ^ 12 := by rw [hYt]; ring
      have e3 : (t ^ 9) ^ 2 = t ^ 18 := by ring
      have h5 : 0 ≤ t ^ 12 := by positivity
      rw [e3]
      linarith
    exact (Nat.floor_le (by positivity)).trans
      ((pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 hB)
  ·
    intro h l hl hhl
    set X := (h : ℝ) + l * α
    set Yc := (l : ℝ) / Y
    have hP : X ^ 2 + Yc ^ 2 ≤ 2 * c ^ 2 := by
      have h1 : X ^ 2 ≤ c ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hhl 2
      have h2 : Yc ^ 2 ≤ c ^ 2 := by
        rw [← sq_abs, show |Yc| = |(l : ℝ)| / Y by rw [abs_div, abs_of_pos hY0]]
        exact pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hY0).2 (by linarith)) 2
      linarith
    have hm₁ : ((h * l₂ - l * h₂ : ℤ) : ℝ) = Y * (X * y₂ - Yc * x₂) := by
      push_cast
      simp only [X, Yc, x₂, y₂]
      field_simp
      ring
    have hm₂ : ((h₁ * l - l₁ * h : ℤ) : ℝ) = Y * (x₁ * Yc - y₁ * X) := by
      push_cast
      simp only [X, Yc, x₁, y₁]
      field_simp
      ring
    constructor
    · refine int_abs_le_floor ?_
      rw [hm₁, ← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs, div_pow, hlam2,
        le_div_iff₀ hΛ0]
      have hcs := sq_det_le X Yc x₂ y₂
      have hxy : 0 ≤ x₂ ^ 2 + y₂ ^ 2 := by positivity
      calc (Y * (X * y₂ - Yc * x₂)) ^ 2 * Λ = Y ^ 2 * (X * y₂ - Yc * x₂) ^ 2 * Λ := by ring
        _ ≤ Y ^ 2 * ((X ^ 2 + Yc ^ 2) * (x₂ ^ 2 + y₂ ^ 2)) * Λ := by gcongr
        _ ≤ Y ^ 2 * (2 * c ^ 2 * (x₂ ^ 2 + y₂ ^ 2)) * Λ := by gcongr
        _ = 2 * c ^ 2 * Y ^ 2 * (Λ * (x₂ ^ 2 + y₂ ^ 2)) := by ring
        _ ≤ 2 * c ^ 2 * Y ^ 2 * (Λ ^ 2 / 4 + 1 / Y ^ 2) := by gcongr
        _ = 2 * c ^ 2 * ((Y * Λ) ^ 2 / 4 + 1) := by field_simp
        _ ≤ 2 * c ^ 2 * (5 ^ 2 / 4 + 1) := by gcongr
        _ ≤ (4 * c) ^ 2 := by linarith [sq_nonneg c]
    · refine int_abs_le_floor ?_
      rw [hm₂, ← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs]
      have hcs := sq_det_le x₁ y₁ X Yc
      calc (Y * (x₁ * Yc - y₁ * X)) ^ 2 = Y ^ 2 * (x₁ * Yc - y₁ * X) ^ 2 := by ring
        _ ≤ Y ^ 2 * ((x₁ ^ 2 + y₁ ^ 2) * (X ^ 2 + Yc ^ 2)) := by gcongr
        _ ≤ Y ^ 2 * (Λ * (2 * c ^ 2)) := by rw [← hΛxy]; gcongr
        _ ≤ (3 / 2 * c * Y * lam) ^ 2 := by
            rw [show (3 / 2 * c * Y * lam) ^ 2 = 9 / 4 * c ^ 2 * Y ^ 2 * lam ^ 2 by ring, hlam2]
            have h0 : 0 ≤ c ^ 2 * Y ^ 2 * Λ := by positivity
            linarith
end Erdos408.OneSided
end
end

section
noncomputable section
namespace Erdos408.OneSided
open Finset Real
def zdet (z z' : ℤ × ℤ): ℤ := z.1 * z'.2 - z.2 * z'.1
def posRatio (r: ℝ) (z: ℤ × ℤ): ℝ := tau r (complement z) / tau r z
def GoodPad (Y: ℝ) (D: ℕ) (ρ: ℝ): Prop :=
  ∀ l : ℕ, 1 ≤ l → (l : ℝ) ≤ Y ^ (1 / 5 : ℝ) → Y ^ (-(7 / 10 : ℝ)) < circleDist (l * D * ρ)
def rootCell (H r: ℝ) (z: ℤ × ℤ): ℤ := ⌊(z.2 / tau r z) / H⌋
def lineKey (D: ℕ) (z: ℤ × ℤ): ℕ → ℕ := fun p => if p ∈ D.primeFactors then lineOf p z else 0
def intBox (A B: ℕ): Finset (ℤ × ℤ) := Icc (-(A: ℤ)) A ×ˢ Icc (-(B: ℤ)) B
theorem tau_mem_of_mem_rootPositions {U V u v r: ℝ} (hU: 0 < U) (hUu: U ≤ u)
    (hu : u ≤ 16 * U) {z : ℤ × ℤ} (hz : z ∈ rootPositions U V u v r) :
    1 / 16 ≤ tau r z ∧ tau r z ≤ 16 := by
  unfold rootPositions at hz
  rw [mem_filter] at hz
  obtain ⟨-, -, h1, h2, -⟩ := hz
  have hu0 : 0 < u := hU.trans_le hUu
  constructor
  · by_contra h
    push Not at h
    have : u * tau r z < u * (1 / 16) := mul_lt_mul_of_pos_left h hu0
    linarith
  · by_contra h
    push Not at h
    have : u * 16 < u * tau r z := mul_lt_mul_of_pos_left h hu0
    nlinarith
theorem gcd_eq_one_of_mem_rootPositions {U V u v r: ℝ} {z: ℤ × ℤ}
    (hz : z ∈ rootPositions U V u v r) : Int.gcd z.1 z.2 = 1 := by
  unfold rootPositions at hz
  exact (mem_filter.1 hz).2.1
theorem zdet_complement {z: ℤ × ℤ} (hz: Int.gcd z.1 z.2 = 1): zdet z (complement z) = 1 := by
  have h := Int.gcd_eq_gcd_ab z.1 z.2
  rw [hz] at h
  simp only [zdet, complement]
  push_cast at h
  linarith
theorem div_tau_sub_div_tau (r: ℝ) {z z' : ℤ × ℤ} (hz: tau r z ≠ 0) (hz' : tau r z' ≠ 0) :
    (z'.2 : ℝ) / tau r z' - z.2 / tau r z = zdet z z' / (tau r z * tau r z') := by
  rw [div_sub_div _ _ hz' hz, mul_comm (tau r z') (tau r z)]
  congr 1
  unfold zdet tau
  push_cast
  ring
theorem eq_zdet_smul_add {z₀ w: ℤ × ℤ} (h: zdet z₀ w = 1) (v: ℤ × ℤ) :
    v = (zdet v w * z₀.1 + zdet z₀ v * w.1, zdet v w * z₀.2 + zdet z₀ v * w.2) := by
  unfold zdet at *
  ext
  · linear_combination (-v.1) * h
  · linear_combination (-v.2) * h
theorem lineOf_eq_iff {p: ℕ} (hp: p.Prime) {z z' : ℤ × ℤ} (hz: Int.gcd z.1 z.2 = 1)
    (hz' : Int.gcd z'.1 z'.2 = 1) : lineOf p z = lineOf p z' ↔ (p : ℤ) ∣ zdet z z' := by
  have hfact : Fact p.Prime := ⟨hp⟩
  have hprim : ∀ w : ℤ × ℤ, Int.gcd w.1 w.2 = 1 → (w.1 : ZMod p) = 0 → (w.2 : ZMod p) ≠ 0 := by
    intro w hw h1 h2
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h1 h2
    have := Int.dvd_gcd h1 h2
    rw [hw] at this
    have hp1 := hp.one_lt
    have : (p : ℤ) ≤ 1 := Int.le_of_dvd one_pos (by exact_mod_cast this)
    omega
  have hlt : ∀ w : ℤ × ℤ, (w.1 : ZMod p) ≠ 0 → lineOf p w < p := fun w hw => by
    simp only [lineOf, hw, ↓reduceIte]
    exact ZMod.val_lt _
  have heq : ∀ w : ℤ × ℤ, (w.1 : ZMod p) = 0 → lineOf p w = p := fun w hw => by
    simp only [lineOf, hw, ↓reduceIte]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [zdet, Int.cast_sub, Int.cast_mul]
  by_cases h1 : (z.1 : ZMod p) = 0 <;> by_cases h1' : (z'.1 : ZMod p) = 0
  · rw [heq z h1, heq z' h1', h1, h1']
    simp
  · rw [heq z h1, h1]
    have := hlt z' h1'
    constructor
    · intro h
      omega
    · intro h
      have h2 := hprim z hz h1
      simp only [zero_mul, zero_sub, neg_eq_zero] at h
      rcases mul_eq_zero.1 h with h | h
      · exact absurd h h2
      · exact absurd h h1'
  · rw [heq z' h1', h1']
    have := hlt z h1
    constructor
    · intro h
      omega
    · intro h
      have h2 := hprim z' hz' h1'
      simp only [mul_zero, sub_zero] at h
      rcases mul_eq_zero.1 h with h | h
      · exact absurd h h1
      · exact absurd h h2
  · simp only [lineOf, h1, h1', ↓reduceIte]
    constructor
    · intro h
      have h' := ZMod.val_injective p h
      field_simp [h1, h1'] at h'
      linear_combination -h'
    · intro h
      congr 1
      field_simp [h1, h1']
      linear_combination -h
theorem lineKey_eq_iff {D: ℕ} (hD: Squarefree D) {z z' : ℤ × ℤ} (hz: Int.gcd z.1 z.2 = 1)
    (hz' : Int.gcd z'.1 z'.2 = 1) : lineKey D z = lineKey D z' ↔ (D : ℤ) ∣ zdet z z' := by
  constructor
  · intro h
    have hp : ∀ p ∈ D.primeFactors, p ∣ (zdet z z').natAbs := by
      intro p hpD
      have hl := congrFun h p
      simp only [lineKey, hpD, ↓reduceIte] at hl
      exact Int.ofNat_dvd_left.1 ((lineOf_eq_iff (Nat.prime_of_mem_primeFactors hpD) hz hz').1 hl)
    have := Finset.prod_primes_dvd (zdet z z').natAbs
      (fun p hpD => (Nat.prime_of_mem_primeFactors hpD).prime) hp
    rw [Nat.prod_primeFactors_of_squarefree hD] at this
    exact Int.ofNat_dvd_left.2 this
  · intro h
    funext p
    unfold lineKey
    split_ifs with hpD
    · exact (lineOf_eq_iff (Nat.prime_of_mem_primeFactors hpD) hz hz').2
        ((Int.natCast_dvd_natCast.2 (Nat.dvd_of_mem_primeFactors hpD)).trans h)
    · rfl
def latConst: ℝ := 655616
theorem zdet_eq_of_zdet_eq_one {z₀ w: ℤ × ℤ} (h: zdet z₀ w = 1) (z z' : ℤ × ℤ) :
    zdet z z' = zdet z w * zdet z₀ z' - zdet z₀ z * zdet z' w := by
  unfold zdet at *
  linear_combination (-(z.1 * z'.2 - z.2 * z'.1)) * h
theorem eq_of_zdet_eq {z₀ w: ℤ × ℤ} (h: zdet z₀ w = 1) {v v' : ℤ × ℤ}
    (h₁ : zdet v w = zdet v' w) (h₂ : zdet z₀ v = zdet z₀ v') : v = v' := by
  calc v = (zdet v w * z₀.1 + zdet z₀ v * w.1, zdet v w * z₀.2 + zdet z₀ v * w.2) :=
        eq_zdet_smul_add h v
    _ = (zdet v' w * z₀.1 + zdet z₀ v' * w.1, zdet v' w * z₀.2 + zdet z₀ v' * w.2) := by
        rw [h₁, h₂]
    _ = v' := (eq_zdet_smul_add h v').symm
open scoped Classical in
def blockSet (U V u v r H: ℝ) (D: ℕ) (δ: ℤ) (z₀: ℤ × ℤ): Finset (ℤ × ℤ) :=
  (rootPositions U V u v r).filter fun y => lineKey D y = lineKey D z₀ ∧
    (rootCell H r y = rootCell H r z₀ ∨ rootCell H r y = rootCell H r z₀ + δ)
open scoped Classical in
theorem mem_blockSet {U V u v r H: ℝ} {D: ℕ} {δ: ℤ} {z₀ y: ℤ × ℤ} :
    y ∈ blockSet U V u v r H D δ z₀ ↔ y ∈ rootPositions U V u v r ∧ lineKey D y = lineKey D z₀ ∧
      (rootCell H r y = rootCell H r z₀ ∨ rootCell H r y = rootCell H r z₀ + δ) := by
  unfold blockSet
  exact mem_filter
private theorem abs_sub_lt_of_floor {a b: ℝ} {n: ℤ} (h: |⌊a⌋ - ⌊b⌋| ≤ n) :
    |a - b| < n + 1 := by
  have h1 := Int.floor_le a
  have h2 := Int.lt_floor_add_one a
  have h3 := Int.floor_le b
  have h4 := Int.lt_floor_add_one b
  have h' : |((⌊a⌋ - ⌊b⌋ : ℤ) : ℝ)| ≤ n := by exact_mod_cast h
  rw [abs_le] at h'
  push_cast at h'
  rw [abs_lt]
  constructor <;> linarith [h'.1, h'.2]
theorem exists_block_embedding {Y d₀ U V u v r: ℝ} {D: ℕ} {δ: ℤ} (hδ: |δ| ≤ 2560)
    (hY : 1 ≤ Y) (hYc : 8 * latConst ≤ Y ^ (1 / 10 : ℝ)) (hd₀ : 0 < d₀) (hD : d₀ ≤ D)
    (hDsq : Squarefree D) (hU : 0 < U) (hUu : U ≤ u) (hu : u ≤ 16 * U) {z₀ : ℤ × ℤ}
    (hz₀ : z₀ ∈ rootPositions U V u v r) (hgood : GoodPad Y D (posRatio r z₀)) :
    ∃ (A' B' : ℕ) (emb : ℤ × ℤ → ℤ × ℤ), (A' : ℝ) * B' ≤ 6 * latConst ^ 2 * Y ∧
      (A' : ℝ) ≤ Y ^ (9 / 10 : ℝ) ∧ (B' : ℝ) ≤ Y ^ (9 / 10 : ℝ) ∧
      Set.InjOn emb (blockSet U V u v r (d₀ * Y) D δ z₀) ∧
      (∀ y ∈ blockSet U V u v r (d₀ * Y) D δ z₀, emb y ∈ intBox A' B') ∧
      ∀ z ∈ blockSet U V u v r (d₀ * Y) D δ z₀, ∀ z' ∈ blockSet U V u v r (d₀ * Y) D δ z₀,
        zdet z z' = D * ((emb z).1 * (emb z').2 - (emb z).2 * (emb z').1) := by
  set H := d₀ * Y with hH
  have hH0 : 0 < H := by positivity
  have hD0 : (0 : ℝ) < D := hd₀.trans_le hD
  have hD0' : (D : ℤ) ≠ 0 := by exact_mod_cast hD0.ne'
  set w₀ := complement z₀ with hw₀
  have hdet1 : zdet z₀ w₀ = 1 := zdet_complement (gcd_eq_one_of_mem_rootPositions hz₀)
  obtain ⟨hτ₀1, hτ₀2⟩ := tau_mem_of_mem_rootPositions hU hUu hu hz₀
  set τ₀ := tau r z₀ with hτ₀
  have hτ₀pos : 0 < τ₀ := by linarith
  set α := (D : ℝ) * posRatio r z₀ with hα
  have hgood' : ∀ l : ℕ, 1 ≤ l → (l : ℝ) ≤ Y ^ (1 / 5 : ℝ) →
      Y ^ (-(7 / 10 : ℝ)) < circleDist (l * α) := fun l hl hlY => by
    rw [hα, ← mul_assoc]
    exact hgood l hl hlY
  obtain ⟨h₁, l₁, h₂, l₂, hdetL, A', B', hAB, hA, hB, hreg⟩ :=
    exists_lattice_box (c := latConst) hY (by norm_num [latConst]) hYc hgood'
  set hc : ℤ × ℤ → ℤ := fun v => zdet v w₀ with hhc
  set lc : ℤ × ℤ → ℤ := fun v => zdet z₀ v / D with hlc
  refine ⟨A', B', fun v => (hc v * l₂ - lc v * h₂, h₁ * lc v - l₁ * hc v), hAB, hA, hB, ?_⟩
  set T := blockSet U V u v r (d₀ * Y) D δ z₀ with hT
  have hTdvd : ∀ v ∈ T, zdet z₀ v = D * lc v := by
    intro v hv
    rw [hT, mem_blockSet] at hv
    have hdv := (lineKey_eq_iff hDsq (gcd_eq_one_of_mem_rootPositions hz₀)
      (gcd_eq_one_of_mem_rootPositions hv.1)).1 hv.2.1.symm
    exact (Int.mul_ediv_cancel' hdv).symm
  have hTτ : ∀ v ∈ T, (hc v : ℝ) + lc v * α = tau r v / τ₀ := by
    intro v hv
    have hv' := eq_zdet_smul_add hdet1 v
    rw [hTdvd v hv] at hv'
    have h1 : (v.1 : ℝ) = hc v * z₀.1 + (D * lc v) * w₀.1 := by
      have := congrArg Prod.fst hv'
      exact_mod_cast this
    have h2 : (v.2 : ℝ) = hc v * z₀.2 + (D * lc v) * w₀.2 := by
      have := congrArg Prod.snd hv'
      exact_mod_cast this
    have htv : tau r v = hc v * τ₀ + D * lc v * tau r w₀ := by
      simp only [tau, hτ₀]
      rw [h1, h2]
      ring
    rw [htv, hα, posRatio, ← hτ₀, ← hw₀]
    field_simp
  have hTh : ∀ v ∈ T, |(hc v : ℝ) + lc v * α| ≤ latConst := by
    intro v hv
    rw [hTτ v hv]
    obtain ⟨hτ1, hτ2⟩ := tau_mem_of_mem_rootPositions hU hUu hu (mem_blockSet.1 hv).1
    rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < tau r v), abs_of_pos hτ₀pos,
      div_le_iff₀ hτ₀pos]
    unfold latConst
    nlinarith
  have hTl : ∀ v ∈ T, |(lc v : ℝ)| ≤ latConst * Y := by
    intro v hv
    have hv' := mem_blockSet.1 hv
    obtain ⟨hτ1, hτ2⟩ := tau_mem_of_mem_rootPositions hU hUu hu hv'.1
    have hτv : 0 < tau r v := by linarith
    have hcell : |rootCell H r v - rootCell H r z₀| ≤ (2560 : ℤ) := by
      rcases hv'.2.2 with h | h
      · rw [h, sub_self, abs_zero]
        norm_num
      · rw [h, add_sub_cancel_left]
        exact hδ
    have hab := abs_sub_lt_of_floor hcell
    rw [← sub_div, abs_div, abs_of_pos hH0, div_lt_iff₀ hH0] at hab
    rw [div_tau_sub_div_tau r hτ₀pos.ne' hτv.ne', abs_div,
      abs_of_pos (mul_pos hτ₀pos hτv), div_lt_iff₀ (mul_pos hτ₀pos hτv)] at hab
    have hz : (zdet z₀ v : ℝ) = D * lc v := by exact_mod_cast hTdvd v hv
    rw [hz, abs_mul, abs_of_pos hD0] at hab
    have hττ : τ₀ * tau r v ≤ 256 := by nlinarith
    have : (D : ℝ) * |(lc v : ℝ)| ≤ D * (latConst * Y) := by
      have h1 : (D : ℝ) * |(lc v : ℝ)| < ((2560 : ℤ) + 1) * H * 256 := by
        have : ((2560 : ℤ) + 1 : ℝ) * H * (τ₀ * tau r v) ≤ ((2560 : ℤ) + 1) * H * 256 :=
          mul_le_mul_of_nonneg_left hττ (by positivity)
        linarith
      have h2 : ((2560 : ℤ) + 1 : ℝ) * H * 256 ≤ D * (latConst * Y) := by
        rw [hH]
        unfold latConst
        push_cast
        nlinarith
      linarith
    exact le_of_mul_le_mul_left this hD0
  refine ⟨fun v hv v' hv' he => ?_, fun v hv => ?_, fun z hz z' hz' => ?_⟩
  ·
    simp only [Prod.mk.injEq] at he
    have e1 : hc v = hc v' := by
      have : hc v = (hc v * l₂ - lc v * h₂) * h₁ + (h₁ * lc v - l₁ * hc v) * h₂ := by
        linear_combination (-(hc v)) * hdetL
      have h' : hc v' = (hc v' * l₂ - lc v' * h₂) * h₁ + (h₁ * lc v' - l₁ * hc v') * h₂ := by
        linear_combination (-(hc v')) * hdetL
      rw [this, h', he.1, he.2]
    have e2 : lc v = lc v' := by
      have : lc v = (hc v * l₂ - lc v * h₂) * l₁ + (h₁ * lc v - l₁ * hc v) * l₂ := by
        linear_combination (-(lc v)) * hdetL
      have h' : lc v' = (hc v' * l₂ - lc v' * h₂) * l₁ + (h₁ * lc v' - l₁ * hc v') * l₂ := by
        linear_combination (-(lc v')) * hdetL
      rw [this, h', he.1, he.2]
    refine eq_of_zdet_eq hdet1 e1 ?_
    rw [hTdvd v hv, hTdvd v' hv', e2]
  ·
    obtain ⟨h1, h2⟩ := hreg (hc v) (lc v) (hTl v hv) (hTh v hv)
    exact mem_product.2 ⟨mem_Icc.2 (abs_le.1 h1), mem_Icc.2 (abs_le.1 h2)⟩
  ·
    rw [zdet_eq_of_zdet_eq_one hdet1 z z', hTdvd z hz, hTdvd z' hz']
    simp only [hhc]
    linear_combination (-(D : ℤ) * (zdet z w₀ * lc z' - lc z * zdet z' w₀)) * hdetL
open scoped Classical in
theorem kerLe_shiftKernel_of_box {Y d₀ U V u v r ϑ n: ℝ} {D: ℕ} {δ: ℤ} (hδ: |δ| ≤ 2560)
    (hY : 1 ≤ Y) (hYc : 8 * latConst ≤ Y ^ (1 / 10 : ℝ)) (hd₀ : 0 < d₀) (hD : d₀ ≤ D)
    (hDsq : Squarefree D) (hU : 0 < U) (hUu : U ≤ u) (hu : u ≤ 16 * U) (hn : 0 ≤ n)
    (hbox : ∀ A' B' : ℕ, (A' : ℝ) * B' ≤ 6 * latConst ^ 2 * Y → (A' : ℝ) ≤ Y ^ (9 / 10 : ℝ) →
      (B' : ℝ) ≤ Y ^ (9 / 10 : ℝ) →
      KerLe (intBox A' B') (intBox A' B') (fun m m' => ephase (ϑ * (m.1 * m'.2 - m.2 * m'.1))) n) :
    KerLe (rootPositions U V u v r) (rootPositions U V u v r)
      (fun z z' => if GoodPad Y D (posRatio r z) ∧ (D : ℤ) ∣ zdet z z' ∧
          rootCell (d₀ * Y) r z' = rootCell (d₀ * Y) r z + δ then
        ephase (ϑ * (zdet z z' / D : ℤ)) else 0) n := by
  set H := d₀ * Y with hH
  have hD0 : (0 : ℝ) < D := hd₀.trans_le hD
  have hD0' : (D : ℤ) ≠ 0 := by exact_mod_cast hD0.ne'
  refine KerLe.block (fun z => (lineKey D z, rootCell H r z))
    (fun z' => (lineKey D z', rootCell H r z' - δ)) ?_ ?_
  ·
    intro z hz z' hz' hne
    have hc : GoodPad Y D (posRatio r z) ∧ (D : ℤ) ∣ zdet z z' ∧
        rootCell H r z' = rootCell H r z + δ := by
      by_contra h
      exact hne (ite_eq_right_iff.2 fun h' => (h h').elim)
    simp only [Prod.mk.injEq]
    exact ⟨(lineKey_eq_iff hDsq (gcd_eq_one_of_mem_rootPositions hz)
      (gcd_eq_one_of_mem_rootPositions hz')).2 hc.2.1, by rw [hc.2.2]; ring⟩
  · rintro ⟨kk, c⟩
    by_cases hex : ∃ z₀ ∈ (rootPositions U V u v r).filter
        (fun z => (lineKey D z, rootCell H r z) = (kk, c)), GoodPad Y D (posRatio r z₀)
    · obtain ⟨z₀, hz₀, hg₀⟩ := hex
      rw [mem_filter, Prod.mk.injEq] at hz₀
      obtain ⟨A', B', emb, hAB, hA, hB, hinj, hmap, hdet⟩ :=
        exists_block_embedding hδ hY hYc hd₀ hD hDsq hU hUu hu hz₀.1 hg₀
      have hsrc : (rootPositions U V u v r).filter
          (fun z => (lineKey D z, rootCell H r z) = (kk, c)) ⊆
          blockSet U V u v r (d₀ * Y) D δ z₀ := by
        intro z hz
        rw [mem_filter, Prod.mk.injEq] at hz
        exact mem_blockSet.2 ⟨hz.1, hz.2.1.trans hz₀.2.1.symm, Or.inl (hz.2.2.trans hz₀.2.2.symm)⟩
      have htgt : (rootPositions U V u v r).filter
          (fun z' => (lineKey D z', rootCell H r z' - δ) = (kk, c)) ⊆
          blockSet U V u v r (d₀ * Y) D δ z₀ := by
        intro z' hz'
        rw [mem_filter, Prod.mk.injEq] at hz'
        refine mem_blockSet.2 ⟨hz'.1, hz'.2.1.trans hz₀.2.1.symm, Or.inr ?_⟩
        have := hz'.2.2
        rw [hz₀.2.2]
        linarith
      have hE := (hbox A' B' hAB hA hB).comp_embed (hinj.mono hsrc) (hinj.mono htgt)
        (fun z hz => hmap z (hsrc hz)) (fun z hz => hmap z (htgt hz))
      have hE' := hE.mul_diag (φ := fun z => if GoodPad Y D (posRatio r z) then (1 : ℂ) else 0)
        (φ' := fun _ => (1 : ℂ)) (fun z _ => by split_ifs <;> simp) (fun _ _ => by simp)
      refine hE'.congr fun z hz z' hz' => ?_
      have hzb := hsrc hz
      have hzb' := htgt hz'
      rw [mem_filter, Prod.mk.injEq] at hz hz'
      have hdvd : (D : ℤ) ∣ zdet z z' :=
        (lineKey_eq_iff hDsq (gcd_eq_one_of_mem_rootPositions hz.1)
          (gcd_eq_one_of_mem_rootPositions hz'.1)).1 (hz.2.1.trans hz'.2.1.symm)
      have hcell : rootCell H r z' = rootCell H r z + δ := by
        have := hz'.2.2
        rw [hz.2.2]
        linarith
      have hq : zdet z z' / D = (emb z).1 * (emb z').2 - (emb z).2 * (emb z').1 := by
        rw [hdet z hzb z' hzb']
        exact Int.mul_ediv_cancel_left _ hD0'
      simp only [hdvd, hcell, and_true, mul_one]
      split_ifs with hg
      · rw [one_mul, hq]
        push_cast
        ring_nf
      · rw [zero_mul]
    ·
      push Not at hex
      refine ((kerLe_zero _ _).mono le_rfl hn).congr fun z hz z' _ => ?_
      exact (ite_eq_right_iff.2 fun h => (hex z hz h.1).elim).symm
end Erdos408.OneSided
end
end

section
noncomputable section
namespace Erdos408.OneSided
open MeasureTheory Finset Real
open scoped ContDiff
theorem integral_ephase_period (a: ℝ) (n: ℤ) :
    ∫ θ in a..a + 1, ephase (θ * n) = if n = 0 then 1 else 0 := by
  split_ifs with hn
  · simp [hn, ephase_zero]
  · have hc : (2 * π * Complex.I * n : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero))
        Complex.I_ne_zero) (Int.cast_ne_zero.2 hn)
    have e : ∀ θ : ℝ, ephase (θ * n) = Complex.exp ((2 * π * Complex.I * n) * θ) := by
      intro θ
      rw [ephase]
      congr 1
      push_cast
      ring
    simp_rw [e]
    rw [integral_exp_mul_complex hc]
    have h1 : Complex.exp (2 * π * Complex.I * n * ((a + 1 : ℝ) : ℂ)) =
        Complex.exp (2 * π * Complex.I * n * a) := by
      have := ephase_add (a * n) n
      rw [ephase_intCast, mul_one] at this
      rw [← e, ← e, show (a + 1) * (n : ℝ) = a * n + n by ring]
      exact this
    rw [h1, sub_self, zero_div]
section Arcs
variable (A₀ x Y: ℝ)
def arcRadius: ℝ := 2 * Real.log x ^ A₀ / Y
def minorWeight (θ: ℝ): ℝ :=
  1 - ∑ k ∈ Icc 1 ⌊Real.log x ^ A₀⌋₊, ∑ h ∈ (range k).filter (fun h => Nat.Coprime h k),
    (Set.Icc ((h : ℝ) / k - arcRadius A₀ x Y) ((h : ℝ) / k + arcRadius A₀ x Y)).indicator 1 θ
end Arcs
variable {A₀ x Y: ℝ}
theorem measurable_minorWeight: Measurable (minorWeight A₀ x Y) :=
  (Finset.measurable_sum _ fun _ _ => Finset.measurable_sum _ fun _ _ =>
    measurable_const.indicator measurableSet_Icc).const_sub 1
private theorem one_div_sq_le_abs_sub {Q₀ k k' h h' : ℕ} (hk: k ∈ Icc 1 Q₀) (hk' : k' ∈ Icc 1 Q₀)
    (hh : Nat.Coprime h k) (hh' : Nat.Coprime h' k') (hne : (k, h) ≠ (k', h')) :
    1 / (Q₀ : ℝ) ^ 2 ≤ |(h : ℝ) / k - h' / k'| := by
  rw [mem_Icc] at hk hk'
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk.1
  have hk0' : (0 : ℝ) < k' := by exact_mod_cast hk'.1
  have hcross : (h * k' : ℤ) - h' * k ≠ 0 := by
    intro he
    have he' : h * k' = h' * k := by exact_mod_cast (sub_eq_zero.1 he)
    have h1 : k ∣ k' := (Nat.Coprime.symm hh).dvd_of_dvd_mul_left ⟨h', by linarith [he']⟩
    have h2 : k' ∣ k := (Nat.Coprime.symm hh').dvd_of_dvd_mul_left ⟨h, by linarith [he']⟩
    have hkk : k = k' := Nat.dvd_antisymm h1 h2
    subst hkk
    have : h = h' := by
      have := Nat.eq_of_mul_eq_mul_right hk.1 he'
      exact this
    exact hne (by rw [this])
  have h1 : (1 : ℝ) ≤ |((h * k' - h' * k : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hcross
  have e : (h : ℝ) / k - h' / k' = ((h * k' - h' * k : ℤ) : ℝ) / (k * k') := by
    push_cast
    field_simp
  rw [e, abs_div, abs_of_pos (mul_pos hk0 hk0')]
  have hQ : (k : ℝ) * k' ≤ (Q₀ : ℝ) ^ 2 := by
    have : (k : ℝ) ≤ Q₀ := by exact_mod_cast hk.2
    have : (k' : ℝ) ≤ Q₀ := by exact_mod_cast hk'.2
    nlinarith
  calc 1 / (Q₀ : ℝ) ^ 2 ≤ 1 / (k * k') := one_div_le_one_div_of_le (by positivity) hQ
    _ ≤ _ := div_le_div_of_nonneg_right h1 (by positivity)
theorem minorWeight_spec (hP: 1 ≤ Real.log x ^ A₀) (hY: 8 * (Real.log x ^ A₀) ^ 3 ≤ Y)
    (θ : ℝ) :
    |minorWeight A₀ x Y θ| ≤ 1 ∧
      (θ ∈ Set.Ioc (-(2 * arcRadius A₀ x Y)) (-(2 * arcRadius A₀ x Y) + 1) →
        minorWeight A₀ x Y θ ≠ 0 → ∀ (c : ℤ) (d : ℕ), 1 ≤ d → d ≤ ⌊Real.log x ^ A₀⌋₊ →
        Int.gcd c d = 1 → arcRadius A₀ x Y < |θ - c / d|) := by
  set P := Real.log x ^ A₀ with hPdef
  set δ := arcRadius A₀ x Y with hδ
  set Q₀ := ⌊P⌋₊ with hQ₀
  have hP3 : 1 ≤ P ^ 3 := one_le_pow₀ hP
  have hY0 : 0 < Y := by linarith
  have hδ0 : 0 < δ := by rw [hδ, arcRadius]; positivity
  have hQP : (Q₀ : ℝ) ≤ P := Nat.floor_le (by linarith)
  have hQ1 : 1 ≤ Q₀ := Nat.le_floor (by exact_mod_cast hP)
  have hQ1' : (1 : ℝ) ≤ Q₀ := by exact_mod_cast hQ1
  have hδQ : 4 * δ * (Q₀ : ℝ) ^ 2 ≤ 1 := by
    have hq2 : (Q₀ : ℝ) ^ 2 ≤ P ^ 2 := pow_le_pow_left₀ (by positivity) hQP 2
    have e : 4 * δ * (Q₀ : ℝ) ^ 2 = 8 * P * Q₀ ^ 2 / Y := by rw [hδ, arcRadius]; ring
    rw [e, div_le_one hY0]
    have : 8 * P * (Q₀ : ℝ) ^ 2 ≤ 8 * P * P ^ 2 := by gcongr
    have e2 : 8 * P * P ^ 2 = 8 * P ^ 3 := by ring
    linarith
  have hsep : 2 * δ < 1 / (Q₀ : ℝ) ^ 2 := by
    rw [lt_div_iff₀ (by positivity)]
    have : 0 < δ * (Q₀ : ℝ) ^ 2 := by positivity
    linarith
  set ind : ℕ → ℕ → ℝ := fun k h =>
    (Set.Icc ((h : ℝ) / k - δ) ((h : ℝ) / k + δ)).indicator 1 θ with hind
  have hind01 : ∀ k h, ind k h = 0 ∨ ind k h = 1 := by
    intro k h
    simp only [hind, Set.indicator]
    split_ifs <;> simp
  have hpair : ∀ k ∈ Icc 1 Q₀, ∀ h ∈ (range k).filter (fun h => Nat.Coprime h k),
      ∀ k' ∈ Icc 1 Q₀, ∀ h' ∈ (range k').filter (fun h => Nat.Coprime h k'),
      ind k h = 1 → ind k' h' = 1 → (k, h) = (k', h') := by
    intro k hk h hh k' hk' h' hh' h1 h2
    by_contra hne
    simp only [hind, Set.indicator] at h1 h2
    split_ifs at h1 h2 with m1 m2
    · rw [Set.mem_Icc] at m1 m2
      have := one_div_sq_le_abs_sub hk hk' (mem_filter.1 hh).2 (mem_filter.1 hh').2 hne
      have : |(h : ℝ) / k - h' / k'| ≤ 2 * δ := by
        rw [abs_le]
        constructor <;> linarith
      linarith
    all_goals simp_all
  set N := ∑ k ∈ Icc 1 Q₀, ∑ h ∈ (range k).filter (fun h => Nat.Coprime h k), ind k h with hN
  have hN01 : N = 0 ∨ N = 1 := by
    by_cases hex : ∃ k ∈ Icc 1 Q₀, ∃ h ∈ (range k).filter (fun h => Nat.Coprime h k),
        ind k h = 1
    · obtain ⟨k, hk, h, hh, h1⟩ := hex
      right
      rw [hN, ← add_sum_erase _ _ hk, ← add_sum_erase _ _ hh, h1]
      have hz1 : ∑ h' ∈ ((range k).filter fun h => Nat.Coprime h k).erase h, ind k h' = 0 :=
        sum_eq_zero fun h' hh' => by
          rcases hind01 k h' with h0 | h0
          · exact h0
          · have := hpair k hk h hh k hk h' (mem_of_mem_erase hh') h1 h0
            simp only [Prod.mk.injEq] at this
            exact ((ne_of_mem_erase hh') this.2.symm).elim
      have hz2 : ∑ k' ∈ (Icc 1 Q₀).erase k,
          ∑ h' ∈ (range k').filter (fun h => Nat.Coprime h k'), ind k' h' = 0 :=
        sum_eq_zero fun k' hk' => sum_eq_zero fun h' hh' => by
          rcases hind01 k' h' with h0 | h0
          · exact h0
          · have := hpair k hk h hh k' (mem_of_mem_erase hk') h' hh' h1 h0
            simp only [Prod.mk.injEq] at this
            exact ((ne_of_mem_erase hk') this.1.symm).elim
      rw [hz1, hz2]
      ring
    · left
      push Not at hex
      refine sum_eq_zero fun k hk => sum_eq_zero fun h hh => ?_
      rcases hind01 k h with h0 | h0
      · exact h0
      · exact (hex k hk h hh h0).elim
  have hw : minorWeight A₀ x Y θ = 1 - N := rfl
  refine ⟨?_, fun hθ hne c d hd1 hdQ hcop => ?_⟩
  · rw [hw]
    rcases hN01 with h | h <;> rw [h] <;> norm_num
  ·
    have hN0 : N = 0 := by
      rcases hN01 with h | h
      · exact h
      · exact (hne (by rw [hw, h]; ring)).elim
    by_contra hclose
    push Not at hclose
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
    have hdQ' : (d : ℝ) ≤ Q₀ := by exact_mod_cast hdQ
    rw [Set.mem_Ioc] at hθ
    rw [abs_le] at hclose
    have h3δ : 3 * δ < 1 / (d : ℝ) := by
      rw [lt_div_iff₀ hd0]
      have h1 : (d : ℝ) ≤ (Q₀ : ℝ) ^ 2 := by nlinarith
      have : 3 * δ * d ≤ 3 * δ * (Q₀ : ℝ) ^ 2 := by gcongr
      linarith
    have hc0 : 0 ≤ c := by
      have : (c : ℝ) / d > -(1 / d) := by linarith
      have : (c : ℝ) > -1 := by
        rw [gt_iff_lt, lt_div_iff₀ hd0] at this
        field_simp at this
        linarith
      have : (-1 : ℤ) < c := by exact_mod_cast this
      omega
    have hcd : c < d := by
      have : (c : ℝ) / d < 1 := by linarith
      rw [div_lt_one hd0] at this
      exact_mod_cast this
    have hmem : ind d c.toNat = 1 := by
      simp only [hind]
      rw [Set.indicator_of_mem]
      · rfl
      rw [Set.mem_Icc]
      have : ((c.toNat : ℕ) : ℝ) = c := by exact_mod_cast Int.toNat_of_nonneg hc0
      rw [this]
      constructor <;> linarith
    have hmemf : c.toNat ∈ (range d).filter (fun h => Nat.Coprime h d) := by
      refine mem_filter.2 ⟨mem_range.2 (by omega), ?_⟩
      have : Int.gcd c d = Nat.gcd c.toNat d := by
        rw [Int.gcd, show c.natAbs = c.toNat by omega, Int.natAbs_natCast]
      rw [Nat.Coprime, ← this, hcop]
    have hnn : ∀ k h, 0 ≤ ind k h := fun k h => by
      rcases hind01 k h with h0 | h0 <;> norm_num [h0]
    have hle1 : ind d c.toNat ≤ ∑ h ∈ (range d).filter (fun h => Nat.Coprime h d), ind d h :=
      single_le_sum (f := fun h => ind d h) (fun h _ => hnn d h) hmemf
    have hle2 : ∑ h ∈ (range d).filter (fun h => Nat.Coprime h d), ind d h ≤ N :=
      single_le_sum (f := fun k => ∑ h ∈ (range k).filter (fun h => Nat.Coprime h k), ind k h)
        (fun k _ => sum_nonneg fun h _ => hnn k h) (mem_Icc.2 ⟨hd1, hdQ⟩)
    linarith
theorem sub_arcIntegral_eq (hP: 1 ≤ Real.log x ^ A₀) (hY: 8 * (Real.log x ^ A₀) ^ 3 ≤ Y)
    (n : ℤ) :
    (if n = 0 then 1 else 0) - arcIntegral A₀ x Y n =
      ∫ θ in -(2 * arcRadius A₀ x Y)..-(2 * arcRadius A₀ x Y) + 1,
        (minorWeight A₀ x Y θ : ℂ) * ephase (θ * n) := by
  set P := Real.log x ^ A₀ with hPdef
  set δ := arcRadius A₀ x Y with hδ
  set Q₀ := ⌊P⌋₊ with hQ₀
  set lo := -(2 * δ) with hlo
  have hP3 : 1 ≤ P ^ 3 := one_le_pow₀ hP
  have hY0 : 0 < Y := by linarith
  have hδ0 : 0 < δ := by rw [hδ, arcRadius]; positivity
  have hQP : (Q₀ : ℝ) ≤ P := Nat.floor_le (by linarith)
  have hδQ : 4 * δ * (Q₀ : ℝ) ^ 2 ≤ 1 := by
    have hq2 : (Q₀ : ℝ) ^ 2 ≤ P ^ 2 := pow_le_pow_left₀ (by positivity) hQP 2
    have e : 4 * δ * (Q₀ : ℝ) ^ 2 = 8 * P * Q₀ ^ 2 / Y := by rw [hδ, arcRadius]; ring
    rw [e, div_le_one hY0]
    have : 8 * P * (Q₀ : ℝ) ^ 2 ≤ 8 * P * P ^ 2 := by gcongr
    have e2 : 8 * P * P ^ 2 = 8 * P ^ 3 := by ring
    linarith
  have hsub : ∀ k ∈ Icc 1 Q₀, ∀ h ∈ (range k).filter (fun h => Nat.Coprime h k),
      Set.Icc ((h : ℝ) / k - δ) ((h : ℝ) / k + δ) ⊆ Set.Ioc lo (lo + 1) := by
    intro k hk h hh
    rw [mem_Icc] at hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk.1
    have hkQ : (k : ℝ) ≤ Q₀ := by exact_mod_cast hk.2
    have hhk : (h : ℝ) + 1 ≤ k := by exact_mod_cast mem_range.1 (mem_filter.1 hh).1
    have h1 : 0 ≤ (h : ℝ) / k := by positivity
    have h2 : (h : ℝ) / k ≤ 1 - 1 / k := by
      rw [div_le_iff₀ hk0, sub_mul, one_div_mul_cancel hk0.ne']
      linarith
    have h3 : 3 * δ < 1 / (k : ℝ) := by
      rw [lt_div_iff₀ hk0]
      have : (k : ℝ) ≤ (Q₀ : ℝ) ^ 2 := by nlinarith
      have : 3 * δ * k ≤ 3 * δ * (Q₀ : ℝ) ^ 2 := by gcongr
      linarith
    intro θ hθ
    rw [Set.mem_Icc] at hθ
    rw [Set.mem_Ioc]
    constructor <;> linarith
  have harc : ∀ k ∈ Icc 1 Q₀, ∀ h ∈ (range k).filter (fun h => Nat.Coprime h k),
      ∫ θ in lo..lo + 1, (((Set.Icc ((h : ℝ) / k - δ) ((h : ℝ) / k + δ)).indicator 1 θ : ℝ) : ℂ) *
        ephase (θ * n) =
      ∫ θ in (-(2 * Real.log x ^ A₀ / Y))..(2 * Real.log x ^ A₀ / Y),
        Complex.exp (2 * π * Complex.I * ((((h : ℝ) / k + θ) * n : ℝ) : ℂ)) := by
    intro k hk h hh
    have e1 : ∀ θ, (((Set.Icc ((h : ℝ) / k - δ) ((h : ℝ) / k + δ)).indicator 1 θ : ℝ) : ℂ) *
        ephase (θ * n) = (Set.Icc ((h : ℝ) / k - δ) ((h : ℝ) / k + δ)).indicator
          (fun θ => ephase (θ * n)) θ := by
      intro θ
      simp only [Set.indicator]
      split_ifs <;> simp
    simp_rw [e1]
    rw [intervalIntegral.integral_of_le (by linarith), setIntegral_indicator measurableSet_Icc,
      Set.inter_eq_right.2 (hsub k hk h hh), integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith)]
    have e2 := intervalIntegral.integral_comp_add_left (a := -δ) (b := δ)
      (fun θ => ephase (θ * n)) ((h : ℝ) / k)
    rw [show (h : ℝ) / k + -δ = (h : ℝ) / k - δ by ring] at e2
    rw [← e2]
    rfl
  have hcont : Continuous fun θ : ℝ => ephase (θ * n) := by
    unfold ephase
    fun_prop
  have hint : ∀ k h, IntervalIntegrable (fun θ =>
      (((Set.Icc ((h : ℝ) / k - δ) ((h : ℝ) / k + δ)).indicator 1 θ : ℝ) : ℂ) *
        ephase (θ * n)) volume lo (lo + 1) := by
    intro k h
    have e1 : (fun θ => (((Set.Icc ((h : ℝ) / k - δ) ((h : ℝ) / k + δ)).indicator 1 θ : ℝ) : ℂ) *
        ephase (θ * n)) = (Set.Icc ((h : ℝ) / k - δ) ((h : ℝ) / k + δ)).indicator
          (fun θ => ephase (θ * n)) := by
      funext θ
      simp only [Set.indicator]
      split_ifs <;> simp
    rw [e1]
    exact ⟨(hcont.intervalIntegrable lo (lo + 1)).1.indicator measurableSet_Icc,
      (hcont.intervalIntegrable lo (lo + 1)).2.indicator measurableSet_Icc⟩
  set term : ℕ → ℕ → ℝ → ℂ := fun k h θ =>
    (((Set.Icc ((h : ℝ) / k - δ) ((h : ℝ) / k + δ)).indicator 1 θ : ℝ) : ℂ) * ephase (θ * n)
    with hterm
  set G : ℝ → ℂ := fun θ => ∑ k ∈ Icc 1 Q₀, ∑ h ∈ (range k).filter (fun h => Nat.Coprime h k),
    term k h θ with hG
  have hexp : (fun θ => (minorWeight A₀ x Y θ : ℂ) * ephase (θ * n)) =
      fun θ => ephase (θ * n) - G θ := by
    funext θ
    rw [minorWeight]
    push_cast
    rw [sub_mul, one_mul, hG, sum_mul]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [sum_mul]
  have hki : ∀ k, IntervalIntegrable (fun θ => ∑ h ∈ (range k).filter (fun h => Nat.Coprime h k),
      term k h θ) volume lo (lo + 1) := by
    intro k
    have h := IntervalIntegrable.sum ((range k).filter (fun h => Nat.Coprime h k))
      fun h _ => hint k h
    convert h using 1
    funext θ
    simp only [Finset.sum_apply, hterm]
  have hGi : IntervalIntegrable G volume lo (lo + 1) := by
    have h := IntervalIntegrable.sum (Icc 1 Q₀) fun k _ => hki k
    convert h using 1
    funext θ
    simp only [hG, Finset.sum_apply]
  rw [hexp, intervalIntegral.integral_sub (hcont.intervalIntegrable _ _) hGi]
  rw [intervalIntegral.integral_finsetSum fun k _ => hki k]
  rw [integral_ephase_period, arcIntegral]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  rw [intervalIntegral.integral_finsetSum (f := fun h θ => term k h θ) fun h _ => hint k h]
  exact sum_congr rfl fun h hh => (harc k hk h hh).symm
theorem exists_dirichlet_minor {P Y θ u: ℝ} (hP: 0 < P) (hY: 0 < Y)
    (hθ : ∀ (c : ℤ) (d : ℕ), 1 ≤ d → d ≤ ⌊P⌋₊ → Int.gcd c d = 1 → 2 * P / Y < |θ - c / d|)
    (hu : |u| ≤ P / 2) :
    ∃ (c : ℤ) (d : ℕ), Int.gcd c d = 1 ∧ P < d ∧ d ≤ ⌈Y / P⌉₊ ∧
      |θ + u / Y - c / d| ≤ 1 / (d * ⌈Y / P⌉₊) := by
  set Q := ⌈Y / P⌉₊ with hQ
  have hQ0 : 0 < Q := Nat.ceil_pos.2 (by positivity)
  have hQr : Y / P ≤ Q := Nat.le_ceil _
  obtain ⟨j, k, hk0, hkQ, hjk⟩ := Real.exists_int_int_abs_mul_sub_le (θ + u / Y) hQ0
  set g := Int.gcd j k with hg
  have hg0 : 0 < g := Int.gcd_pos_of_ne_zero_right _ hk0.ne'
  obtain ⟨c, hc⟩ := Int.gcd_dvd_left (a := j) (b := k)
  obtain ⟨d', hd'⟩ := Int.gcd_dvd_right (a := j) (b := k)
  rw [← hg] at hc hd'
  have hd'0 : 0 < d' := by
    rcases lt_trichotomy d' 0 with h | h | h
    · have : (g : ℤ) * d' < 0 := mul_neg_of_pos_of_neg (by exact_mod_cast hg0) h
      omega
    · rw [h, mul_zero] at hd'
      omega
    · exact h
  set d := d'.toNat with hd
  have hdd : (d : ℤ) = d' := Int.toNat_of_nonneg hd'0.le
  have hcop : Int.gcd c d = 1 := by
    have := Int.gcd_div_gcd_div_gcd (i := j) (j := k) hg0
    rw [hdd]
    have e1 : j / (g : ℤ) = c := by rw [hc]; exact Int.mul_ediv_cancel_left _ (by exact_mod_cast hg0.ne')
    have e2 : k / (g : ℤ) = d' := by rw [hd']; exact Int.mul_ediv_cancel_left _ (by exact_mod_cast hg0.ne')
    rw [← e1, ← e2]
    exact this
  have hd0 : 0 < d := by omega
  have hdk : (d : ℤ) ≤ k := by
    rw [hdd, hd']
    have : (1 : ℤ) ≤ g := by exact_mod_cast hg0
    nlinarith
  have hdQ : d ≤ Q := by
    have : (d : ℤ) ≤ Q := hdk.trans (by exact_mod_cast hkQ)
    exact_mod_cast this
  have hd0' : (0 : ℝ) < d := by exact_mod_cast hd0
  have hk0' : (0 : ℝ) < k := by exact_mod_cast hk0
  have happ : |θ + u / Y - c / d| ≤ 1 / (d * Q) := by
    have e : θ + u / Y - c / d = (k * (θ + u / Y) - j) / k := by
      have hjr : (j : ℝ) = g * c := by exact_mod_cast hc
      have hkr : (k : ℝ) = g * d := by
        have : (k : ℤ) = g * (d : ℤ) := by rw [hdd]; exact hd'
        exact_mod_cast this
      rw [hjr, hkr]
      have : (g : ℝ) ≠ 0 := by exact_mod_cast hg0.ne'
      field_simp
    rw [e, abs_div, abs_of_pos hk0']
    have hdk' : (d : ℝ) ≤ k := by exact_mod_cast hdk
    calc |(k : ℝ) * (θ + u / Y) - j| / k ≤ (1 / ((Q : ℝ) + 1)) / k :=
          div_le_div_of_nonneg_right hjk hk0'.le
      _ ≤ 1 / (d * Q) := by
          rw [div_div, one_div_le_one_div (by positivity) (by positivity)]
          have : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
          nlinarith
  refine ⟨c, d, hcop, ?_, hdQ, happ⟩
  by_contra hdP
  push Not at hdP
  have hdQ₀ : d ≤ ⌊P⌋₊ := Nat.le_floor hdP
  have h1 := hθ c d hd0 hdQ₀ hcop
  have h2 : |θ - c / d| ≤ |θ + u / Y - c / d| + |u / Y| := by
    calc |θ - c / d| = |(θ + u / Y - c / d) - u / Y| := by ring_nf
      _ ≤ _ := abs_sub _ _
  have h3 : 1 / ((d : ℝ) * Q) ≤ P / Y := by
    rw [div_le_div_iff₀ (by positivity) hY]
    have h1d : (1 : ℝ) ≤ d := by exact_mod_cast hd0
    have : Y ≤ P * Q := by rwa [div_le_iff₀ hP, mul_comm] at hQr
    nlinarith
  have h4 : |u / Y| ≤ P / 2 / Y := by
    rw [abs_div, abs_of_pos hY]
    exact div_le_div_of_nonneg_right hu hY.le
  have : 2 * P / Y = P / Y + P / Y := by ring
  have : P / 2 / Y < P / Y := by
    rw [div_lt_div_iff_of_pos_right hY]
    linarith
  linarith
def fourierDecay (ξ: ℝ): ℝ := (1 + (2 * π * ξ) ^ 2)⁻¹
theorem integrable_fourierDecay :
    Integrable fourierDecay ∧ ∫ ξ, fourierDecay ξ = 1 / 2 := by
  have hpi : 2 * π ≠ 0 := by positivity
  refine ⟨integrable_inv_one_add_sq.comp_mul_left' hpi, ?_⟩
  unfold fourierDecay
  rw [Measure.integral_comp_mul_left (fun y => (1 + y ^ 2)⁻¹), integral_univ_inv_one_add_sq,
    smul_eq_mul, abs_of_pos (by positivity)]
  field_simp
theorem exists_plateau_fourier :
    ∃ C : ℝ, 0 ≤ C ∧ Continuous (ft fun t => (plateau t : ℂ)) ∧
      (∀ ξ, ‖ft (fun t => (plateau t : ℂ)) ξ‖ ≤ C * fourierDecay ξ) ∧
      (∀ U ξ, 1 ≤ U → U < |ξ| → ‖ft (fun t => (plateau t : ℂ)) ξ‖ ≤ C / U * fourierDecay ξ) ∧
      ∀ s : ℝ, ∫ ξ : ℝ, Complex.exp (2 * π * Complex.I * (s : ℂ) * (ξ : ℂ)) *
        ft (fun t => (plateau t : ℂ)) ξ = (plateau s : ℂ) := by
  set f : ℝ → ℂ := fun t => (plateau t : ℂ) with hfdef
  have hf : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp Mellin.contDiff_plateau
  have hsupp : ∀ t, 5 < |t| → f t = 0 := fun t ht => by
    simp only [hfdef, Mellin.plateau_eq_zero ht.le, Complex.ofReal_zero]
  have hbd : ∀ k : ℕ, ∃ M, 0 ≤ M ∧ ∀ t, ‖iteratedDeriv k f t‖ ≤ M := by
    intro k
    obtain ⟨M, hM⟩ := (hf.continuous_iteratedDeriv k (by exact_mod_cast le_top)).bounded_above_of_compact_support
      (hasCompactSupport_of_lt_abs (iteratedDeriv_eq_zero_of_lt_abs hsupp k))
    exact ⟨M, (norm_nonneg _).trans (hM 0), hM⟩
  obtain ⟨M₀, hM₀0, hM₀⟩ := hbd 0
  obtain ⟨M₂, hM₂0, hM₂⟩ := hbd 2
  obtain ⟨M₄, hM₄0, hM₄⟩ := hbd 4
  have h0 : ∀ ξ, ‖ft f ξ‖ ≤ 10 * M₀ := fun ξ => by
    have := norm_ft_mul_le (k := 0)
      (hf.of_le (by simp)) (by norm_num) hsupp
      (fun t => by simpa using hM₀ t) ξ
    simpa using this.trans (le_of_eq (by ring))
  have h2 : ∀ ξ, (2 * π * ξ) ^ 2 * ‖ft f ξ‖ ≤ 10 * M₂ := fun ξ => by
    have := norm_ft_mul_le (k := 2) (hf.of_le (by simp)) (by norm_num) hsupp
      hM₂ ξ
    rw [mul_pow, sq_abs, ← mul_pow] at this
    linarith
  have h4 : ∀ ξ, ((2 * π * ξ) ^ 2) ^ 2 * ‖ft f ξ‖ ≤ 10 * M₄ := fun ξ => by
    have := norm_ft_mul_le (k := 4)
      (hf.of_le (by simp)) (by norm_num) hsupp
      hM₄ ξ
    have e : (2 * π * |ξ|) ^ 2 = (2 * π * ξ) ^ 2 := by rw [mul_pow, sq_abs, ← mul_pow]
    rw [show (2 * π * |ξ|) ^ 4 = ((2 * π * |ξ|) ^ 2) ^ 2 by ring, e] at this
    linarith
  refine ⟨10 * (M₀ + M₂) + 20 * M₄, by positivity, ?_, fun ξ => ?_, fun U ξ hU hUξ => ?_, ?_⟩
  · have hfi : Integrable f :=
      hf.continuous.integrable_of_hasCompactSupport (hasCompactSupport_of_lt_abs hsupp)
    exact ft_eq_fourier f ▸
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (innerSL ℝ).continuous₂ hfi
  ·
    have hpos : 0 < 1 + (2 * π * ξ) ^ 2 := by positivity
    rw [fourierDecay, ← div_eq_mul_inv, le_div_iff₀ hpos]
    have := h0 ξ
    have := h2 ξ
    nlinarith [norm_nonneg (ft f ξ)]
  ·
    set s := (2 * π * ξ) ^ 2 with hs
    have hξ : 1 < |ξ| := lt_of_le_of_lt hU hUξ
    have hpi : 1 < 2 * π := by linarith [Real.two_le_pi]
    have hsU : U ≤ s := by
      rw [hs, mul_pow, ← sq_abs ξ]
      have h1 : 1 ≤ (2 * π) ^ 2 := one_le_pow₀ hpi.le
      have : U ≤ |ξ| ^ 2 := by nlinarith
      calc U ≤ |ξ| ^ 2 := this
        _ = 1 * |ξ| ^ 2 := (one_mul _).symm
        _ ≤ (2 * π) ^ 2 * |ξ| ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    have hs1 : 1 ≤ s := hU.trans hsU
    have hU0 : 0 < U := by linarith
    have hspos : 0 < s := by linarith
    rw [fourierDecay, ← hs, ← div_eq_mul_inv, le_div_iff₀ (by linarith)]
    have h4' := h4 ξ
    rw [← hs] at h4'
    have hn := norm_nonneg (ft f ξ)
    have e1 : ‖ft f ξ‖ * (1 + s) ≤ 2 * (s * ‖ft f ξ‖) := by nlinarith
    have e2 : s * ‖ft f ξ‖ ≤ 10 * M₄ / s := by
      rw [le_div_iff₀ hspos]
      nlinarith
    have e3 : 10 * M₄ / s ≤ 10 * M₄ / U := div_le_div_of_nonneg_left (by positivity) hU0 hsU
    have hM02 : 0 ≤ 10 * (M₀ + M₂) := by positivity
    have e4 : 20 * M₄ / U ≤ (10 * (M₀ + M₂) + 20 * M₄) / U :=
      div_le_div_of_nonneg_right (by linarith) hU0.le
    have : 2 * (10 * M₄ / U) = 20 * M₄ / U := by ring
    linarith
  · exact fun s => ft_inversion (hf.of_le (by simp)) hsupp s
end Erdos408.OneSided
end
end

section
noncomputable section
namespace Erdos408.OneSided
open MeasureTheory Finset Real
private theorem intervalIntegrable_of_norm_le {F: ℝ → ℂ} (hF: AEStronglyMeasurable F volume)
    {M : ℝ} (hb : ∀ θ, ‖F θ‖ ≤ M) (a b : ℝ) : IntervalIntegrable F volume a b :=
  (intervalIntegrable_const (c := M)).mono_fun' hF.restrict (ae_of_all _ hb)
theorem continuous_ephase_mul (t: ℝ): Continuous fun θ: ℝ => ephase (θ * t) := by
  unfold ephase
  fun_prop
theorem integral_norm_sq_sum_ephase {κ: Type*} (X: Finset κ) {β: κ → ℤ} (hβ: Set.InjOn β X)
    (c : κ → ℂ) (lo : ℝ) :
    ∫ θ in lo..lo + 1, ‖∑ x ∈ X, ephase (θ * β x) * c x‖ ^ 2 = ∑ x ∈ X, ‖c x‖ ^ 2 := by
  classical
  have hcont : ∀ x x' : κ, Continuous fun θ : ℝ =>
      ephase (θ * β x) * c x * star (ephase (θ * β x') * c x') := fun x x' => by
    have h1 := continuous_ephase_mul (β x)
    have h2 := continuous_ephase_mul (β x')
    exact (h1.mul continuous_const).mul ((h2.mul continuous_const).star)
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  have e1 : ∀ θ : ℝ, ((‖∑ x ∈ X, ephase (θ * β x) * c x‖ ^ 2 : ℝ) : ℂ) =
      ∑ x ∈ X, ∑ x' ∈ X, ephase (θ * β x) * c x * star (ephase (θ * β x') * c x') := by
    intro θ
    rw [Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def, star_sum, sum_mul_sum]
  simp_rw [e1]
  rw [intervalIntegral.integral_finsetSum fun x _ =>
    (continuous_finsetSum _ fun x' _ => hcont x x').intervalIntegrable _ _]
  refine (sum_congr rfl fun x _ => intervalIntegral.integral_finsetSum fun x' _ =>
    (hcont x x').intervalIntegrable _ _).trans ?_
  have e2 : ∀ x x' : κ, ∫ θ in lo..lo + 1, ephase (θ * β x) * c x * star (ephase (θ * β x') * c x') =
      c x * star (c x') * (if β x - β x' = 0 then 1 else 0) := by
    intro x x'
    rw [← integral_ephase_period lo (β x - β x'), ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [star_mul', star_ephase]
    rw [show ephase (θ * ((β x - β x' : ℤ) : ℝ)) = ephase (θ * β x) * ephase (-(θ * β x')) by
      rw [← ephase_add]; congr 1; push_cast; ring]
    ring
  simp_rw [e2]
  push_cast
  refine sum_congr rfl fun x hx => ?_
  rw [sum_eq_single_of_mem x hx fun x' hx' hne => by
    have : β x - β x' ≠ 0 := fun h => hne (hβ hx' hx (by linarith))
    simp only [this, ↓reduceIte, mul_zero]]
  simp only [sub_self, ↓reduceIte, mul_one]
  rw [← Complex.mul_conj', Complex.star_def]
private theorem le_sqrt_mul_sqrt_of_amgm {m A B: ℝ} (hA: 0 ≤ A) (hB: 0 ≤ B)
    (h : ∀ t : ℝ, 0 < t → m ≤ (t * A + B / t) / 2) : m ≤ Real.sqrt A * Real.sqrt B := by
  rcases hA.eq_or_lt with hA0 | hApos
  ·
    rw [← hA0, Real.sqrt_zero, zero_mul]
    by_contra hm
    push Not at hm
    have h1 := h (B / m + 1) (by positivity)
    rw [← hA0, mul_zero, zero_add] at h1
    have : B / (B / m + 1) / 2 < m := by
      rw [div_div, div_lt_iff₀ (by positivity)]
      field_simp
      nlinarith
    linarith
  rcases hB.eq_or_lt with hB0 | hBpos
  ·
    rw [← hB0, Real.sqrt_zero, mul_zero]
    by_contra hm
    push Not at hm
    have h1 := h (m / A) (by positivity)
    rw [← hB0, zero_div, add_zero] at h1
    have : m / A * A / 2 < m := by
      rw [div_mul_cancel₀ _ hApos.ne']
      linarith
    linarith
  ·
    have hsA := Real.sqrt_pos.2 hApos
    have hsB := Real.sqrt_pos.2 hBpos
    have h1 := h (Real.sqrt B / Real.sqrt A) (by positivity)
    have e : (Real.sqrt B / Real.sqrt A * A + B / (Real.sqrt B / Real.sqrt A)) / 2 =
        Real.sqrt A * Real.sqrt B := by
      have hA' : A = Real.sqrt A ^ 2 := (Real.sq_sqrt hA).symm
      have hB' : B = Real.sqrt B ^ 2 := (Real.sq_sqrt hB).symm
      rw [hA', hB']
      field_simp
      rw [Real.sqrt_sq hsA.le, Real.sqrt_sq hsB.le]
      ring
    linarith
theorem kerLe_parseval {γ κ: Type*} (P: Finset γ) (X: Finset κ) {β: κ → ℤ}
    (hβ : Set.InjOn β X) (G : γ → γ → ℂ) (T : γ → γ → ℤ) {w : ℝ → ℝ} (hwm : Measurable w)
    (hw : ∀ θ, |w θ| ≤ 1) (lo : ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hfib : ∀ θ ∈ Set.Ioc lo (lo + 1), w θ ≠ 0 →
      KerLe P P (fun p p' => G p p' * ephase (θ * T p p')) ε) :
    KerLe (P ×ˢ X) (P ×ˢ X) (fun q q' => G q.1 q'.1 *
      ∫ θ in lo..lo + 1, (w θ : ℂ) * ephase (θ * ((T q.1 q'.1 - β q.2 + β q'.2 : ℤ) : ℝ))) ε := by
  classical
  refine kerLe_of_bilinear hε fun f g => ?_
  set gT : ℝ → γ → ℂ := fun θ p => ∑ x ∈ X, ephase (θ * β x) * g (p, x) with hgT
  set fT : ℝ → γ → ℂ := fun θ p => ∑ x ∈ X, ephase (θ * β x) * f (p, x) with hfT
  set Φ : ℝ → ℂ := fun θ =>
    ∑ p ∈ P, star (gT θ p) * ∑ p' ∈ P, G p p' * ephase (θ * T p p') * fT θ p' with hΦ
  have hgTc : ∀ p, Continuous fun θ => gT θ p := fun p =>
    continuous_finsetSum _ fun x _ => (continuous_ephase_mul _).mul continuous_const
  have hfTc : ∀ p, Continuous fun θ => fT θ p := fun p =>
    continuous_finsetSum _ fun x _ => (continuous_ephase_mul _).mul continuous_const
  have hwc : Measurable fun θ => (w θ : ℂ) := Complex.measurable_ofReal.comp hwm
  set I : (γ × κ) → (γ × κ) → ℝ → ℂ := fun q q' θ => star (g q) * (G q.1 q'.1 *
    ((w θ : ℂ) * ephase (θ * ((T q.1 q'.1 - β q.2 + β q'.2 : ℤ) : ℝ))) * f q') with hI
  have hIi : ∀ q q', IntervalIntegrable (I q q') volume lo (lo + 1) := by
    intro q q'
    refine intervalIntegrable_of_norm_le ?_ (M := ‖g q‖ * ‖G q.1 q'.1‖ * ‖f q'‖) (fun θ => ?_) _ _
    · exact (measurable_const.mul ((measurable_const.mul (hwc.mul
        (continuous_ephase_mul _).measurable)).mul measurable_const)).aestronglyMeasurable
    · simp only [hI, norm_mul, norm_star, norm_ephase, mul_one, Complex.norm_real,
        Real.norm_eq_abs]
      have := hw θ
      have h0 : 0 ≤ ‖g q‖ * ‖G q.1 q'.1‖ * ‖f q'‖ := by positivity
      nlinarith [norm_nonneg (g q), norm_nonneg (G q.1 q'.1), norm_nonneg (f q'), abs_nonneg (w θ),
        mul_nonneg (mul_nonneg (norm_nonneg (g q)) (norm_nonneg (G q.1 q'.1))) (norm_nonneg (f q'))]
  have hsum : ∀ θ, ∑ q ∈ P ×ˢ X, ∑ q' ∈ P ×ˢ X, I q q' θ = (w θ : ℂ) * Φ θ := by
    intro θ
    have he : ∀ a b c : ℤ, ephase (θ * ((a - b + c : ℤ) : ℝ)) =
        ephase (θ * a) * ephase (-(θ * b)) * ephase (θ * c) := by
      intro a b c
      rw [← ephase_add, ← ephase_add]
      congr 1
      push_cast
      ring
    simp only [hI, hΦ, hgT, hfT, he, sum_product, star_sum, star_mul', star_ephase, mul_sum, sum_mul]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun p' _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun x' _ => sum_congr rfl fun x _ => ?_
    ring
  have hbil : ∑ q ∈ P ×ˢ X, star (g q) * ∑ q' ∈ P ×ˢ X, G q.1 q'.1 *
      (∫ θ in lo..lo + 1, (w θ : ℂ) * ephase (θ * ((T q.1 q'.1 - β q.2 + β q'.2 : ℤ) : ℝ))) * f q' =
      ∫ θ in lo..lo + 1, (w θ : ℂ) * Φ θ := by
    have e1 : ∀ q q', star (g q) * (G q.1 q'.1 *
        (∫ θ in lo..lo + 1, (w θ : ℂ) * ephase (θ * ((T q.1 q'.1 - β q.2 + β q'.2 : ℤ) : ℝ))) *
          f q') = ∫ θ in lo..lo + 1, I q q' θ := by
      intro q q'
      simp only [hI]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const,
        intervalIntegral.integral_const_mul]
    simp_rw [mul_sum, e1]
    have hsumi : ∀ q, IntervalIntegrable (fun θ => ∑ q' ∈ P ×ˢ X, I q q' θ) volume lo (lo + 1) :=
      fun q => by
        have := IntervalIntegrable.sum (P ×ˢ X) fun q' _ => hIi q q'
        rwa [Finset.sum_fn] at this
    simp_rw [← intervalIntegral.integral_finsetSum fun q' _ => hIi _ q']
    rw [← intervalIntegral.integral_finsetSum fun q _ => hsumi q]
    exact intervalIntegral.integral_congr fun θ _ => hsum θ
  rw [hbil]
  set a : ℝ → ℝ := fun θ => Real.sqrt (∑ p ∈ P, ‖gT θ p‖ ^ 2) with ha
  set b : ℝ → ℝ := fun θ => Real.sqrt (∑ p ∈ P, ‖fT θ p‖ ^ 2) with hb
  have hac : Continuous a := (continuous_finsetSum _ fun p _ => (hgTc p).norm.pow 2).sqrt
  have hbc : Continuous b := (continuous_finsetSum _ fun p _ => (hfTc p).norm.pow 2).sqrt
  have hfibθ : ∀ θ ∈ Set.Ioc lo (lo + 1), ‖(w θ : ℂ) * Φ θ‖ ≤ ε * (a θ * b θ) := by
    intro θ hθ
    by_cases hw0 : w θ = 0
    · rw [hw0, Complex.ofReal_zero, zero_mul, norm_zero]
      exact mul_nonneg hε (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    · have h := (hfib θ hθ hw0).bilinear hε (fT θ) (gT θ)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h1 : ‖Φ θ‖ ≤ ε * a θ * b θ := h
      calc |w θ| * ‖Φ θ‖ ≤ 1 * (ε * a θ * b θ) :=
            mul_le_mul (hw θ) h1 (norm_nonneg _) zero_le_one
        _ = ε * (a θ * b θ) := by ring
  refine (intervalIntegral.norm_integral_le_of_norm_le (by linarith) (ae_of_all _ hfibθ)
    ((hac.mul hbc).const_smul ε |>.intervalIntegrable _ _)).trans ?_
  rw [intervalIntegral.integral_const_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hε
  have hparse : ∀ (F : γ × κ → ℂ) (Fh : ℝ → γ → ℂ),
      (∀ θ p, Fh θ p = ∑ x ∈ X, ephase (θ * β x) * F (p, x)) →
      ∫ θ in lo..lo + 1, Real.sqrt (∑ p ∈ P, ‖Fh θ p‖ ^ 2) ^ 2 = ∑ q ∈ P ×ˢ X, ‖F q‖ ^ 2 := by
    intro F Fh hFh
    have hc : ∀ p, Continuous fun θ => ‖Fh θ p‖ ^ 2 := fun p => by
      simp_rw [hFh]
      exact ((continuous_finsetSum _ fun x _ =>
        (continuous_ephase_mul _).mul continuous_const).norm.pow 2)
    simp_rw [Real.sq_sqrt (sum_nonneg fun p _ => sq_nonneg ‖Fh _ p‖)]
    rw [intervalIntegral.integral_finsetSum fun p _ => (hc p).intervalIntegrable _ _, sum_product]
    refine sum_congr rfl fun p _ => ?_
    simp_rw [hFh]
    exact integral_norm_sq_sum_ephase X hβ (fun x => F (p, x)) lo
  have hA := hparse g gT fun θ p => rfl
  have hB := hparse f fT fun θ p => rfl
  set A := ∑ q ∈ P ×ˢ X, ‖g q‖ ^ 2
  set B := ∑ q ∈ P ×ˢ X, ‖f q‖ ^ 2
  have hA0 : 0 ≤ A := sum_nonneg fun q _ => sq_nonneg _
  have hB0 : 0 ≤ B := sum_nonneg fun q _ => sq_nonneg _
  have hamgm : ∀ t : ℝ, 0 < t → ∫ θ in lo..lo + 1, a θ * b θ ≤ (t * A + B / t) / 2 := by
    intro t ht
    have hle : ∀ θ ∈ Set.Icc lo (lo + 1), a θ * b θ ≤ (t * a θ ^ 2 + b θ ^ 2 / t) / 2 := by
      intro θ _
      have : 0 ≤ (t * a θ - b θ) ^ 2 / t := div_nonneg (sq_nonneg _) ht.le
      have e : (t * a θ - b θ) ^ 2 / t = t * a θ ^ 2 + b θ ^ 2 / t - 2 * (a θ * b θ) := by
        field_simp
        ring
      linarith
    have hc1 : Continuous fun θ => t * a θ ^ 2 := continuous_const.mul (hac.pow 2)
    have hc2 : Continuous fun θ => b θ ^ 2 / t := (hbc.pow 2).div_const t
    have hc3 : Continuous fun θ => (t * a θ ^ 2 + b θ ^ 2 / t) / 2 := (hc1.add hc2).div_const 2
    refine (intervalIntegral.integral_mono_on (by linarith) ((hac.mul hbc).intervalIntegrable _ _)
      (hc3.intervalIntegrable _ _) hle).trans (le_of_eq ?_)
    rw [intervalIntegral.integral_div, intervalIntegral.integral_add
      (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _), intervalIntegral.integral_div,
      intervalIntegral.integral_const_mul]
    simp only [ha, hb]
    rw [hA, hB]
  exact le_sqrt_mul_sqrt_of_amgm hA0 hB0 hamgm
set_option maxHeartbeats 800000 in
theorem exists_kerLe_cutoff: ∃ C: ℝ, 0 ≤ C ∧ ∀ {γ: Type*} (P: Finset γ) (H: γ → γ → ℂ)
    (T : γ → γ → ℤ) (θ Y U nmin ntriv : ℝ), 0 < Y → 1 ≤ U → 0 ≤ nmin → 0 ≤ ntriv →
    (∀ ξ, |ξ| ≤ U → KerLe P P (fun p p' => H p p' * ephase ((θ + ξ / Y) * T p p')) nmin) →
    (∀ ξ, KerLe P P (fun p p' => H p p' * ephase ((θ + ξ / Y) * T p p')) ntriv) →
    KerLe P P (fun p p' => H p p' * ((plateau (T p p' / Y) : ℂ) * ephase (θ * T p p')))
      (C / 2 * (nmin + ntriv / U)) := by
  obtain ⟨C, hC0, hcont, hdec, htail, hinv⟩ := exists_plateau_fourier
  refine ⟨C, hC0, fun P H T θ Y U nmin ntriv hY hU hmin0 htriv0 hmin htriv => ?_⟩
  have hU0 : 0 < U := by linarith
  refine kerLe_of_bilinear (by positivity) fun f g => ?_
  set ψh := ft fun t => (plateau t : ℂ) with hψh
  have hdecI := integrable_fourierDecay
  have hint : ∀ {F : ℝ → ℂ}, Continuous F → ∀ M, (∀ ξ, ‖F ξ‖ ≤ M * fourierDecay ξ) →
      Integrable F := fun hF M hb =>
    (hdecI.1.const_mul M).mono' hF.aestronglyMeasurable (ae_of_all _ hb)
  set Bf : ℝ → ℂ := fun ξ =>
    ∑ p ∈ P, star (g p) * ∑ p' ∈ P, H p p' * ephase ((θ + ξ / Y) * T p p') * f p' with hBf
  set E : ℤ → ℝ → ℂ := fun t ξ =>
    Complex.exp (2 * π * Complex.I * ((t / Y : ℝ) : ℂ) * (ξ : ℂ)) with hE
  have hphase : ∀ (t : ℤ) (ξ : ℝ), ephase ((θ + ξ / Y) * t) = ephase (θ * t) * E t ξ := by
    intro t ξ
    rw [show (θ + ξ / Y) * t = θ * t + ξ * t / Y by ring, ephase_add]
    congr 1
    rw [ephase, hE]
    congr 1
    push_cast
    ring
  have hterm : ∀ p p', star (g p) * (H p p' * ((plateau (T p p' / Y) : ℂ) * ephase (θ * T p p')) *
      f p') = ∫ ξ, ψh ξ * (star (g p) * (H p p' * ephase ((θ + ξ / Y) * T p p') * f p')) := by
    intro p p'
    have h1 : (plateau (T p p' / Y) : ℂ) = ∫ ξ, E (T p p') ξ * ψh ξ := (hinv _).symm
    calc star (g p) * (H p p' * ((plateau (T p p' / Y) : ℂ) * ephase (θ * T p p')) * f p')
        = (∫ ξ, E (T p p') ξ * ψh ξ) * (star (g p) * H p p' * ephase (θ * T p p') * f p') := by
          rw [h1]
          ring
      _ = ∫ ξ, E (T p p') ξ * ψh ξ * (star (g p) * H p p' * ephase (θ * T p p') * f p') :=
          (integral_mul_const _ _).symm
      _ = _ := integral_congr_ae (ae_of_all _ fun ξ => by
          simp only
          rw [hphase]
          ring)
  have hcontξ : ∀ t : ℤ, Continuous fun ξ : ℝ => ephase ((θ + ξ / Y) * t) := fun t => by
    unfold ephase
    fun_prop
  have htermi : ∀ p p', Integrable fun ξ =>
      ψh ξ * (star (g p) * (H p p' * ephase ((θ + ξ / Y) * T p p') * f p')) := by
    intro p p'
    refine hint (hcont.mul (continuous_const.mul ((continuous_const.mul (hcontξ _)).mul
      continuous_const))) (C * (‖g p‖ * ‖H p p'‖ * ‖f p'‖)) fun ξ => ?_
    have h0 : 0 ≤ ‖g p‖ * ‖H p p'‖ * ‖f p'‖ := by positivity
    refine le_trans (b := C * fourierDecay ξ * (‖g p‖ * ‖H p p'‖ * ‖f p'‖)) ?_ (le_of_eq (by ring))
    rw [norm_mul]
    refine mul_le_mul (hdec ξ) (le_of_eq ?_) (norm_nonneg _)
      (mul_nonneg hC0 (by unfold fourierDecay; positivity))
    rw [norm_mul, norm_mul, norm_mul, norm_star, norm_ephase, mul_one, mul_assoc]
  have hbil : ∑ p ∈ P, star (g p) * ∑ p' ∈ P,
      H p p' * ((plateau (T p p' / Y) : ℂ) * ephase (θ * T p p')) * f p' =
      ∫ ξ, ψh ξ * Bf ξ := by
    simp_rw [mul_sum, hterm]
    refine (sum_congr rfl fun p _ => (integral_finsetSum P fun p' _ => htermi p p').symm).trans ?_
    rw [← integral_finsetSum P fun p _ => integrable_finsetSum P fun p' _ => htermi p p']
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    simp only [hBf, mul_sum]
  rw [hbil]
  set NG := Real.sqrt (∑ p ∈ P, ‖g p‖ ^ 2)
  set NF := Real.sqrt (∑ p ∈ P, ‖f p‖ ^ 2)
  have hdec0 : ∀ ξ, 0 ≤ fourierDecay ξ := fun ξ => by unfold fourierDecay; positivity
  have hpt : ∀ ξ, ‖ψh ξ * Bf ξ‖ ≤ C * (nmin + ntriv / U) * NG * NF * fourierDecay ξ := by
    intro ξ
    rw [norm_mul]
    have hN : 0 ≤ NG * NF := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    by_cases hξ : |ξ| ≤ U
    · have hB : ‖Bf ξ‖ ≤ nmin * NG * NF := (hmin ξ hξ).bilinear hmin0 f g
      calc ‖ψh ξ‖ * ‖Bf ξ‖ ≤ (C * fourierDecay ξ) * (nmin * NG * NF) :=
            mul_le_mul (hdec ξ) hB (norm_nonneg _) (mul_nonneg hC0 (hdec0 ξ))
        _ ≤ (C * fourierDecay ξ) * ((nmin + ntriv / U) * NG * NF) := by
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC0 (hdec0 ξ))
            rw [mul_assoc, mul_assoc]
            exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hN
        _ = _ := by ring
    · push Not at hξ
      have hB : ‖Bf ξ‖ ≤ ntriv * NG * NF := (htriv ξ).bilinear htriv0 f g
      calc ‖ψh ξ‖ * ‖Bf ξ‖ ≤ (C / U * fourierDecay ξ) * (ntriv * NG * NF) :=
            mul_le_mul (htail U ξ hU hξ) hB (norm_nonneg _)
              (mul_nonneg (div_nonneg hC0 hU0.le) (hdec0 ξ))
        _ = (C * fourierDecay ξ) * ((ntriv / U) * NG * NF) := by ring
        _ ≤ (C * fourierDecay ξ) * ((nmin + ntriv / U) * NG * NF) := by
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC0 (hdec0 ξ))
            rw [mul_assoc, mul_assoc]
            exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hmin0) hN
        _ = _ := by ring
  refine (norm_integral_le_of_norm_le (hdecI.1.const_mul _) (ae_of_all _ hpt)).trans
    (le_of_eq ?_)
  rw [integral_const_mul, hdecI.2]
  ring
end Erdos408.OneSided
end
end

section
noncomputable section
namespace Erdos408.OneSided
open Finset Real
theorem card_intBox (A B: ℕ): ((intBox A B).card: ℝ) = (2 * A + 1) * (2 * B + 1) := by
  rw [intBox, card_product, Int.card_Icc, Int.card_Icc]
  rw [show (A : ℤ) + 1 - -(A : ℤ) = ((2 * A + 1 : ℕ) : ℤ) by push_cast; ring,
    show (B : ℤ) + 1 - -(B : ℤ) = ((2 * B + 1 : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast,
    Int.toNat_natCast]
  push_cast
  ring
private theorem rpow_nine_tenths_le {Y: ℝ} (hY: 1 ≤ Y): Y ^ (9 / 10: ℝ) ≤ Y := by
  calc Y ^ (9 / 10 : ℝ) ≤ Y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY (by norm_num)
    _ = Y := Real.rpow_one Y
theorem kerLe_detBox_triv {ϑ Y c: ℝ} {A' B' : ℕ} (hY: 1 ≤ Y) (hAB: (A' : ℝ) * B' ≤ 6 * c ^ 2 * Y)
    (hA : (A' : ℝ) ≤ Y ^ (9 / 10 : ℝ)) (hB : (B' : ℝ) ≤ Y ^ (9 / 10 : ℝ)) :
    KerLe (intBox A' B') (intBox A' B') (fun m m' => ephase (ϑ * (m.1 * m'.2 - m.2 * m'.1)))
      ((24 * c ^ 2 + 5) * Y) := by
  have h := kerLe_of_norm_le (k := fun m m' : ℤ × ℤ => ephase (ϑ * (m.1 * m'.2 - m.2 * m'.1)))
    (S := intBox A' B') (S' := intBox A' B') zero_le_one fun m _ m' _ => (norm_ephase _).le
  refine h.mono (by positivity) ?_
  rw [one_mul, Real.sqrt_mul_self (Nat.cast_nonneg _), card_intBox]
  have h9 := rpow_nine_tenths_le hY
  nlinarith
private theorem gram_numeric {A B d Y P c Λ: ℝ} (hA0: 0 ≤ A) (_hB0: 0 ≤ B)
    (hAB : A * B ≤ 6 * c ^ 2 * Y) (hA : A ≤ Y ^ (9 / 10 : ℝ)) (hB : B ≤ Y ^ (9 / 10 : ℝ))
    (hP : 1 ≤ P) (hPd : P < d) (hdY : d ≤ 2 * Y / P) (hl : 1 + Real.log (2 * d) ≤ Λ)
    (hY : 1 ≤ Y) :
    (4 * (2 * A) / d + 1) * (2 * (2 * B + 1) + 4 * d * (1 + Real.log (2 * d))) ≤
      Y * Λ * ((192 * c ^ 2 + 8) / P + 54 * Y ^ (-(1 / 10 : ℝ))) := by
  have hd0 : 0 < d := by linarith
  have hY0 : 0 < Y := by linarith
  have hP0 : 0 < P := by linarith
  set l := 1 + Real.log (2 * d) with hldef
  have hl1 : 1 ≤ l := by
    have : 0 ≤ Real.log (2 * d) := Real.log_nonneg (by linarith)
    linarith
  have hΛ1 : 1 ≤ Λ := hl1.trans hl
  set Yt := Y ^ (9 / 10 : ℝ) with hYt
  have hYt1 : 1 ≤ Yt := Real.one_le_rpow hY (by norm_num)
  have hYt : Y * Y ^ (-(1 / 10 : ℝ)) = Yt := by
    rw [hYt, ← Real.rpow_one_add' hY0.le (by norm_num)]
    norm_num
  have e : (4 * (2 * A) / d + 1) * (2 * (2 * B + 1) + 4 * d * l) =
      32 * (A * B / d) + 16 * (A / d) + 32 * A * l + 4 * B + 2 + 4 * d * l := by
    field_simp
    ring
  have t1 : A * B / d ≤ 6 * c ^ 2 * Y / P := by
    calc A * B / d ≤ 6 * c ^ 2 * Y / d := div_le_div_of_nonneg_right hAB hd0.le
      _ ≤ 6 * c ^ 2 * Y / P := div_le_div_of_nonneg_left (by positivity) hP0 hPd.le
  have t2 : A / d ≤ A := div_le_self hA0 (by linarith)
  have t3 : 4 * d * l ≤ 8 * Y * Λ / P := by
    have : d * l ≤ (2 * Y / P) * Λ := mul_le_mul hdY hl (by linarith) (by positivity)
    rw [show 8 * Y * Λ / P = 4 * ((2 * Y / P) * Λ) by ring]
    linarith
  have t4 : A * l ≤ Yt * Λ := mul_le_mul hA hl (by linarith) (by linarith)
  rw [e]
  have hR : Y * Λ * ((192 * c ^ 2 + 8) / P + 54 * Y ^ (-(1 / 10 : ℝ))) =
      192 * (c ^ 2 * Y * Λ / P) + 8 * Y * Λ / P + 54 * (Yt * Λ) := by
    rw [← hYt]
    field_simp
  rw [hR]
  have h1 : 32 * (A * B / d) ≤ 192 * (c ^ 2 * Y * Λ / P) := by
    have : 6 * c ^ 2 * Y / P ≤ 6 * (c ^ 2 * Y * Λ / P) := by
      rw [show 6 * (c ^ 2 * Y * Λ / P) = 6 * c ^ 2 * Y / P * Λ by ring]
      exact le_mul_of_one_le_right (by positivity) hΛ1
    linarith
  have h2 : A ≤ Yt * Λ := hA.trans (le_mul_of_one_le_right (by linarith) hΛ1)
  have h3 : B ≤ Yt * Λ := hB.trans (le_mul_of_one_le_right (by linarith) hΛ1)
  have h4 : (1 : ℝ) ≤ Yt * Λ := by nlinarith
  nlinarith
theorem kerLe_detBox_minor {ϑ Y P c: ℝ} {A' B' : ℕ} {cc: ℤ} {d Q: ℕ} (hY: 1 ≤ Y)
    (hAB : (A' : ℝ) * B' ≤ 6 * c ^ 2 * Y) (hA : (A' : ℝ) ≤ Y ^ (9 / 10 : ℝ))
    (hB : (B' : ℝ) ≤ Y ^ (9 / 10 : ℝ)) (hP : 1 ≤ P) (hd : P < d) (hdQ : d ≤ Q)
    (hQ : (Q : ℝ) ≤ 2 * Y / P) (hcop : Int.gcd cc d = 1) (happ : |ϑ - cc / d| ≤ 1 / (d * Q)) :
    KerLe (intBox A' B') (intBox A' B') (fun m m' => ephase (ϑ * (m.1 * m'.2 - m.2 * m'.1)))
      (Y * (1 + Real.log (4 * Y)) * ((192 * c ^ 2 + 8) / P + 54 * Y ^ (-(1 / 10 : ℝ)))) := by
  have hd0 : 0 < d := by
    have : (0 : ℝ) < d := by linarith
    exact_mod_cast this
  have hdr : (d : ℝ) ≤ 2 * Y / P := (Nat.cast_le.2 hdQ).trans hQ
  have hY0 : 0 < Y := by linarith
  have hP0 : 0 < P := by linarith
  have hlog : 1 + Real.log (2 * d) ≤ 1 + Real.log (4 * Y) := by
    have h2d : 2 * (d : ℝ) ≤ 4 * Y := by
      have : 2 * Y / P ≤ 2 * Y := div_le_self (by positivity) hP
      linarith
    have : Real.log (2 * d) ≤ Real.log (4 * Y) :=
      Real.log_le_log (by have h0 : (0 : ℝ) < d := (by exact_mod_cast hd0); positivity) h2d
    linarith
  have happ' : |-ϑ - (-cc : ℤ) / d| ≤ 1 / (d * Q) := by
    rw [show -ϑ - ((-cc : ℤ) : ℝ) / d = -(ϑ - cc / d) by push_cast; ring, abs_neg]
    exact happ
  have hcop' : Int.gcd (-cc) d = 1 := by rw [Int.neg_gcd]; exact hcop
  have hS₁ := sum_dirBound_le hd0 hdQ hcop' happ' (2 * A') (n := 2 * B' + 1) (by positivity)
  have hS₂ := sum_dirBound_le hd0 hdQ hcop happ (2 * B') (n := 2 * A' + 1) (by positivity)
  have hG₁ := kerLe_phaseBox (-ϑ) B' A'
  have hG₂ := kerLe_phaseBox ϑ A' B'
  set Γ₁sq := ∑ m ∈ Icc (-(2 * A' : ℤ)) (2 * A'), dirBound (2 * B' + 1) (m * -ϑ) with hΓ₁
  set Γ₂sq := ∑ m ∈ Icc (-(2 * B' : ℤ)) (2 * B'), dirBound (2 * A' + 1) (m * ϑ) with hΓ₂
  have hΓ₁0 : 0 ≤ Γ₁sq := sum_nonneg fun m _ => dirBound_nonneg (by positivity) _
  have hΓ₂0 : 0 ≤ Γ₂sq := sum_nonneg fun m _ => dirBound_nonneg (by positivity) _
  have hE := kerLe_detPhase ϑ A' B' hG₁ hG₂
  refine hE.mono (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) ?_
  have hcast1 : ((2 * A' : ℕ) : ℤ) = 2 * (A' : ℤ) := by push_cast; ring
  have hcast2 : ((2 * B' : ℕ) : ℤ) = 2 * (B' : ℤ) := by push_cast; ring
  rw [hcast1] at hS₁
  rw [hcast2] at hS₂
  push_cast at hS₁ hS₂
  have hb1 : Γ₁sq ≤ Y * (1 + Real.log (4 * Y)) * ((192 * c ^ 2 + 8) / P + 54 * Y ^ (-(1 / 10 : ℝ))) :=
    hS₁.trans (gram_numeric (Nat.cast_nonneg _) (Nat.cast_nonneg _) hAB hA hB hP hd hdr hlog hY)
  have hb2 : Γ₂sq ≤ Y * (1 + Real.log (4 * Y)) * ((192 * c ^ 2 + 8) / P + 54 * Y ^ (-(1 / 10 : ℝ))) :=
    hS₂.trans (gram_numeric (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by linarith) hB hA hP hd hdr
      hlog hY)
  have hsq : Real.sqrt Γ₁sq * Real.sqrt Γ₂sq ≤ (Γ₁sq + Γ₂sq) / 2 := by
    have := two_mul_le_add_sq (Real.sqrt Γ₁sq) (Real.sqrt Γ₂sq)
    rw [Real.sq_sqrt hΓ₁0, Real.sq_sqrt hΓ₂0] at this
    linarith
  linarith
private theorem abs_lt_five_of_plateau_ne_zero {t: ℝ} (h: plateau t ≠ 0): |t| < 5 := by
  by_contra ht
  exact h (smoothTransition.zero_of_nonpos (by linarith))
theorem abs_rootCell_sub_le {Y d₀ U V u v r: ℝ} {D: ℕ} (hY: 0 < Y) (hd₀: 0 < d₀)
    (hD0 : 0 < D) (hD2 : (D : ℝ) < 2 * d₀) (hU : 0 < U) (hUu : U ≤ u) (hu : u ≤ 16 * U)
    {z z' : ℤ × ℤ} (hz : z ∈ rootPositions U V u v r) (hz' : z' ∈ rootPositions U V u v r)
    (hdvd : (D : ℤ) ∣ zdet z z') (hψ : plateau (((zdet z z' / D : ℤ) : ℝ) / Y) ≠ 0) :
    |rootCell (d₀ * Y) r z' - rootCell (d₀ * Y) r z| ≤ 2560 := by
  obtain ⟨hτ1, hτ2⟩ := tau_mem_of_mem_rootPositions hU hUu hu hz
  obtain ⟨hτ1', hτ2'⟩ := tau_mem_of_mem_rootPositions hU hUu hu hz'
  have hτ : 0 < tau r z := by linarith
  have hτ' : 0 < tau r z' := by linarith
  have hD0' : (0 : ℝ) < D := by exact_mod_cast hD0
  have hH : 0 < d₀ * Y := by positivity
  have h5 := abs_lt_five_of_plateau_ne_zero hψ
  rw [abs_div, abs_of_pos hY, div_lt_iff₀ hY] at h5
  have hdet : (zdet z z' : ℝ) = D * ((zdet z z' / D : ℤ) : ℝ) := by
    exact_mod_cast (Int.mul_ediv_cancel' hdvd).symm
  have hdet' : |(zdet z z' : ℝ)| < 10 * (d₀ * Y) := by
    rw [hdet, abs_mul, abs_of_pos hD0']
    have : (D : ℝ) * |((zdet z z' / D : ℤ) : ℝ)| ≤ D * (5 * Y) :=
      mul_le_mul_of_nonneg_left h5.le hD0'.le
    nlinarith
  have hdiff : |(z'.2 : ℝ) / tau r z' - z.2 / tau r z| < 2560 * (d₀ * Y) := by
    rw [div_tau_sub_div_tau r hτ.ne' hτ'.ne', abs_div, abs_of_pos (mul_pos hτ hτ'),
      div_lt_iff₀ (mul_pos hτ hτ')]
    have : 1 / 256 ≤ tau r z * tau r z' := by nlinarith
    nlinarith
  unfold rootCell
  set a := ((z'.2 : ℝ) / tau r z') / (d₀ * Y)
  set b := ((z.2 : ℝ) / tau r z) / (d₀ * Y)
  have hab : |a - b| < 2560 := by
    rw [← sub_div, abs_div, abs_of_pos hH, div_lt_iff₀ hH]
    exact hdiff
  have h1 := Int.floor_le a
  have h2 := Int.lt_floor_add_one a
  have h3 := Int.floor_le b
  have h4 := Int.lt_floor_add_one b
  rw [abs_lt] at hab
  have hlt : ((⌊a⌋ - ⌊b⌋ : ℤ) : ℝ) < 2561 := by push_cast; linarith
  have hgt : (-2561 : ℝ) < ((⌊a⌋ - ⌊b⌋ : ℤ) : ℝ) := by push_cast; linarith
  have hlt' : ⌊a⌋ - ⌊b⌋ < 2561 := by exact_mod_cast hlt
  have hgt' : -2561 < ⌊a⌋ - ⌊b⌋ := by exact_mod_cast hgt
  rw [abs_le]
  constructor <;> omega
private theorem sum_shift_eq (c₁ c₂: Prop) [Decidable c₁] [Decidable c₂] (a b: ℤ) (g: ℂ)
    (h : c₁ → c₂ → g ≠ 0 → |b - a| ≤ 2560) :
    (if c₁ ∧ c₂ then g else 0) =
      ∑ δ ∈ Icc (-2560 : ℤ) 2560, (if c₁ ∧ c₂ ∧ b = a + δ then (1 : ℂ) else 0) * g := by
  by_cases hc : c₁ ∧ c₂
  · by_cases hg : g = 0
    · simp [hg]
    · have hab := h hc.1 hc.2 hg
      simp only [hc.1, hc.2, true_and, ↓reduceIte]
      rw [sum_eq_single_of_mem (b - a) (mem_Icc.2 (abs_le.1 hab)) fun δ _ hne => by
        have : ¬ b = a + δ := fun h' => hne (by rw [h']; ring)
        simp only [this, ↓reduceIte, zero_mul]]
      simp
  · have hc' : ∀ δ : ℤ, ¬ (c₁ ∧ c₂ ∧ b = a + δ) := fun δ h' => hc ⟨h'.1, h'.2.1⟩
    simp only [hc, hc', ↓reduceIte, zero_mul, sum_const_zero]
private theorem core_numeric {Cψ K₁ Kt Y P Λ ε: ℝ} (hCψ: 0 ≤ Cψ) (hK₁: 0 ≤ K₁) (hKt: 0 ≤ Kt)
    (hY : 0 < Y) (hP : 0 < P) (hΛ : 1 ≤ Λ) (hε : 0 ≤ ε) :
    5121 * (Cψ / 2 * (Y * Λ * (K₁ / P + 54 * ε) + Kt * Y / (P / 2))) ≤
      (5121 * (Cψ / 2) * (K₁ + 54 + 2 * Kt) + 1) * Y * Λ * (P⁻¹ + ε) := by
  set S := Y * Λ * (P⁻¹ + ε) with hS
  have hS0 : 0 ≤ S := mul_nonneg (mul_nonneg hY.le (by linarith)) (add_nonneg (inv_nonneg.2 hP.le) hε)
  have hP' : 0 ≤ P⁻¹ := inv_nonneg.2 hP.le
  have hYΛ : 0 ≤ Y * Λ := mul_nonneg hY.le (by linarith)
  have h1 : Y * Λ * (K₁ / P + 54 * ε) ≤ (K₁ + 54) * S := by
    rw [hS, div_eq_mul_inv]
    have : K₁ * P⁻¹ + 54 * ε ≤ (K₁ + 54) * (P⁻¹ + ε) := by nlinarith
    calc Y * Λ * (K₁ * P⁻¹ + 54 * ε) ≤ Y * Λ * ((K₁ + 54) * (P⁻¹ + ε)) :=
          mul_le_mul_of_nonneg_left this hYΛ
      _ = (K₁ + 54) * (Y * Λ * (P⁻¹ + ε)) := by ring
  have h2 : Kt * Y / (P / 2) ≤ 2 * Kt * S := by
    rw [hS, div_div_eq_mul_div, div_eq_mul_inv]
    have : Y ≤ Y * Λ := le_mul_of_one_le_right hY.le hΛ
    have h3 : Y * P⁻¹ ≤ Y * Λ * (P⁻¹ + ε) := by
      calc Y * P⁻¹ ≤ Y * Λ * P⁻¹ := mul_le_mul_of_nonneg_right this hP'
        _ ≤ Y * Λ * (P⁻¹ + ε) := mul_le_mul_of_nonneg_left (by linarith) hYΛ
    calc Kt * Y * 2 * P⁻¹ = 2 * Kt * (Y * P⁻¹) := by ring
      _ ≤ 2 * Kt * (Y * Λ * (P⁻¹ + ε)) := mul_le_mul_of_nonneg_left h3 (by linarith)
  have hC : 0 ≤ Cψ / 2 := div_nonneg hCψ zero_le_two
  calc 5121 * (Cψ / 2 * (Y * Λ * (K₁ / P + 54 * ε) + Kt * Y / (P / 2)))
      ≤ 5121 * (Cψ / 2 * ((K₁ + 54) * S + 2 * Kt * S)) := by
        have := add_le_add h1 h2
        have := mul_le_mul_of_nonneg_left this hC
        linarith
    _ = 5121 * (Cψ / 2) * (K₁ + 54 + 2 * Kt) * S := by ring
    _ ≤ (5121 * (Cψ / 2) * (K₁ + 54 + 2 * Kt) + 1) * S := by linarith
    _ = (5121 * (Cψ / 2) * (K₁ + 54 + 2 * Kt) + 1) * Y * Λ * (P⁻¹ + ε) := by rw [hS]; ring
open scoped Classical in
theorem exists_coreKer_bound: ∃ C₀: ℝ, 0 < C₀ ∧ ∀ {κ: Type} (X: Finset κ) (β: κ → ℤ),
    Set.InjOn β X → ∀ (A₀ x Y d₀ U V u v r : ℝ) (D : ℕ),
    2 ≤ Real.log x ^ A₀ → 8 * (Real.log x ^ A₀) ^ 3 ≤ Y → 8 * latConst ≤ Y ^ (1 / 10 : ℝ) →
    0 < d₀ → d₀ ≤ D → (D : ℝ) < 2 * d₀ → Squarefree D → 0 < U → U ≤ u → u ≤ 16 * U →
    KerLe (rootPositions U V u v r ×ˢ X) (rootPositions U V u v r ×ˢ X)
      (fun q q' => if GoodPad Y D (posRatio r q.1) ∧ (D : ℤ) ∣ zdet q.1 q'.1 then
        (plateau ((zdet q.1 q'.1 / D : ℤ) / Y) : ℂ) *
          ((if zdet q.1 q'.1 / D - β q.2 + β q'.2 = 0 then 1 else 0) -
            arcIntegral A₀ x Y (zdet q.1 q'.1 / D - β q.2 + β q'.2))
        else 0)
      (C₀ * Y * (1 + Real.log (4 * Y)) * ((Real.log x ^ A₀)⁻¹ + Y ^ (-(1 / 10 : ℝ)))) := by
  obtain ⟨Cψ, hCψ, hcut⟩ := exists_kerLe_cutoff
  set K₁ : ℝ := 192 * latConst ^ 2 + 8 with hK₁
  set Kt : ℝ := 24 * latConst ^ 2 + 5 with hKt
  have hK₁0 : 0 ≤ K₁ := by positivity
  have hKt0 : 0 ≤ Kt := by positivity
  refine ⟨5121 * (Cψ / 2) * (K₁ + 54 + 2 * Kt) + 1, by positivity, ?_⟩
  intro κ X β hβ A₀ x Y d₀ U V u v r D hP hY8 hYc hd₀ hD hD2 hDsq hU hUu hu
  set P := Real.log x ^ A₀ with hPdef
  have hP1 : 1 ≤ P := by linarith
  have hP0 : 0 < P := by linarith
  have hP3 : P ≤ P ^ 3 := le_self_pow₀ hP1 (by norm_num)
  have hY1 : 1 ≤ Y := by linarith
  have hY0 : 0 < Y := by linarith
  have hYP : P ≤ Y := by linarith
  have hD0 : 0 < D := by
    have : (0 : ℝ) < D := hd₀.trans_le hD
    exact_mod_cast this
  set Λ := 1 + Real.log (4 * Y) with hΛ
  have hΛ1 : 1 ≤ Λ := by
    have : 0 ≤ Real.log (4 * Y) := Real.log_nonneg (by linarith)
    linarith
  set nmin := Y * Λ * (K₁ / P + 54 * Y ^ (-(1 / 10 : ℝ))) with hnmin
  set ntriv := Kt * Y with hntriv
  have hnmin0 : 0 ≤ nmin := mul_nonneg (mul_nonneg hY0.le (by linarith))
    (add_nonneg (div_nonneg hK₁0 hP0.le) (mul_nonneg (by norm_num) (Real.rpow_nonneg hY0.le _)))
  have hntriv0 : 0 ≤ ntriv := mul_nonneg hKt0 hY0.le
  have hterm0 : 0 ≤ Cψ / 2 * (nmin + ntriv / (P / 2)) :=
    mul_nonneg (div_nonneg hCψ zero_le_two) (add_nonneg hnmin0 (div_nonneg hntriv0 (by linarith)))
  set ε₁ := ∑ _δ ∈ Icc (-2560 : ℤ) 2560, Cψ / 2 * (nmin + ntriv / (P / 2)) with hε₁
  have hε₁0 : 0 ≤ ε₁ := sum_nonneg fun _ _ => hterm0
  set Z := rootPositions U V u v r with hZ
  set T : ℤ × ℤ → ℤ × ℤ → ℤ := fun z z' => zdet z z' / D with hT
  set G : ℤ × ℤ → ℤ × ℤ → ℂ := fun z z' =>
    if GoodPad Y D (posRatio r z) ∧ (D : ℤ) ∣ zdet z z' then (plateau ((T z z' : ℝ) / Y) : ℂ)
    else 0 with hG
  set Q := ⌈Y / P⌉₊ with hQ
  have hQ2 : (Q : ℝ) ≤ 2 * Y / P := by
    have h1 : (Q : ℝ) < Y / P + 1 := Nat.ceil_lt_add_one (div_nonneg hY0.le hP0.le)
    have h2 : 1 ≤ Y / P := by rw [le_div_iff₀ hP0]; linarith
    have : Y / P + 1 ≤ 2 * Y / P := by
      rw [show 2 * Y / P = Y / P + Y / P by ring]
      linarith
    linarith
  have hfib : ∀ θ ∈ Set.Ioc (-(2 * arcRadius A₀ x Y)) (-(2 * arcRadius A₀ x Y) + 1),
      minorWeight A₀ x Y θ ≠ 0 → KerLe Z Z (fun z z' => G z z' * ephase (θ * T z z')) ε₁ := by
    intro θ hθ hw
    have hminor := (minorWeight_spec hP1 hY8 θ).2 hθ hw
    set Hδ : ℤ → ℤ × ℤ → ℤ × ℤ → ℂ := fun δ z z' =>
      if GoodPad Y D (posRatio r z) ∧ (D : ℤ) ∣ zdet z z' ∧
          rootCell (d₀ * Y) r z' = rootCell (d₀ * Y) r z + δ then 1 else 0 with hHδ
    have hshift : ∀ δ ∈ Icc (-2560 : ℤ) 2560, KerLe Z Z
        (fun z z' => Hδ δ z z' * ((plateau (T z z' / Y) : ℂ) * ephase (θ * T z z')))
        (Cψ / 2 * (nmin + ntriv / (P / 2))) := by
      intro δ hδ
      have hδ' : |δ| ≤ 2560 := abs_le.2 (mem_Icc.1 hδ)
      have htw : ∀ (ϑ n : ℝ), 0 ≤ n → (∀ A' B' : ℕ, (A' : ℝ) * B' ≤ 6 * latConst ^ 2 * Y →
          (A' : ℝ) ≤ Y ^ (9 / 10 : ℝ) → (B' : ℝ) ≤ Y ^ (9 / 10 : ℝ) →
          KerLe (intBox A' B') (intBox A' B')
            (fun m m' => ephase (ϑ * (m.1 * m'.2 - m.2 * m'.1))) n) →
          KerLe Z Z (fun z z' => Hδ δ z z' * ephase (ϑ * T z z')) n := by
        intro ϑ n hn hbox
        refine (kerLe_shiftKernel_of_box hδ' hY1 hYc hd₀ hD hDsq hU hUu hu hn hbox).congr
          fun z _ z' _ => ?_
        simp only [hHδ, hT]
        split_ifs <;> simp
      refine hcut Z (Hδ δ) T θ Y (P / 2) nmin ntriv hY0 (by linarith) hnmin0 hntriv0
        (fun ξ hξ => ?_) (fun ξ => ?_)
      · obtain ⟨c, d, hcop, hPd, hdQ, happ⟩ := exists_dirichlet_minor hP0 hY0 hminor hξ
        exact htw _ _ hnmin0 fun A' B' hAB hA hB =>
          kerLe_detBox_minor hY1 hAB hA hB hP1 hPd hdQ hQ2 hcop happ
      · exact htw _ _ hntriv0 fun A' B' hAB hA hB => kerLe_detBox_triv hY1 hAB hA hB
    refine (KerLe.sum _ hshift fun _ _ => hterm0).congr fun z hz z' hz' => ?_
    simp only [hG, hHδ]
    rw [ite_mul, zero_mul]
    refine (sum_shift_eq _ _ _ _ _ fun hc₁ hc₂ hne => ?_).symm
    have hψ : plateau ((T z z' : ℝ) / Y) ≠ 0 := fun h => hne (by rw [h]; simp)
    exact abs_rootCell_sub_le hY0 hd₀ hD0 hD2 hU hUu hu hz hz' hc₂ hψ
  have hpar := kerLe_parseval Z X hβ G T (measurable_minorWeight)
    (fun θ => (minorWeight_spec hP1 hY8 θ).1) (-(2 * arcRadius A₀ x Y)) hε₁0 hfib
  refine (hpar.congr fun q _ q' _ => ?_).mono hε₁0 ?_
  · rw [← sub_arcIntegral_eq hP1 hY8]
    simp only [hG, hT]
    split_ifs <;> simp
  ·
    rw [hε₁, sum_const, Int.card_Icc, nsmul_eq_mul]
    have hcard : (((2560 : ℤ) + 1 - -2560).toNat : ℝ) = 5121 := by norm_num
    rw [hcard]
    exact core_numeric hCψ hK₁0 hKt0 hY0 hP0 hΛ1 (Real.rpow_nonneg hY0.le _)
end Erdos408.OneSided
end
end

section
namespace Erdos408.OneSided
open Finset
theorem card_filter_det_le {U V u v r: ℝ} (hU: 0 < U) {w: ℤ × ℤ}
    (hw : w ∈ rootPositions U V u v r) (n : ℤ) :
    ((rootPositions U V u v r).filter fun z => w.1 * z.2 - w.2 * z.1 = n).card ≤ 16 := by
  unfold rootPositions at hw
  rw [mem_filter] at hw
  obtain ⟨-, hgcd, hwU, -⟩ := hw
  obtain ⟨α, β, hαβ⟩ := Int.isCoprime_iff_gcd_eq_one.2 hgcd
  have hbox : ∀ z ∈ (rootPositions U V u v r).filter fun z => w.1 * z.2 - w.2 * z.1 = n,
      U ≤ u * tau r z ∧ u * tau r z ≤ 16 * U ∧ w.1 * z.2 - w.2 * z.1 = n := by
    intro z hz
    unfold rootPositions at hz
    simp only [mem_filter] at hz
    exact ⟨hz.1.2.2.1, hz.1.2.2.2.1, hz.2⟩
  calc _ ≤ (Icc (1 : ℤ) 16).card := by
        refine card_le_card_of_injOn (fun z => ⌊u * tau r z / U⌋) (fun z hz => ?_)
          (fun z hz z' hz' h => ?_)
        ·
          obtain ⟨h₁, h₂, -⟩ := hbox z hz
          have h₁' : (1 : ℝ) ≤ u * tau r z / U := (one_le_div hU).2 h₁
          have h₂' : u * tau r z / U ≤ 16 := (div_le_iff₀ hU).2 h₂
          refine mem_coe.2 (mem_Icc.2 ⟨Int.le_floor.2 (by exact_mod_cast h₁'), ?_⟩)
          have := Int.floor_le (u * tau r z / U)
          exact_mod_cast this.trans h₂'
        ·
          obtain ⟨-, -, hzn⟩ := hbox z hz
          obtain ⟨-, -, hzn'⟩ := hbox z' hz'
          have hlt := Int.abs_sub_lt_one_of_floor_eq_floor h
          set m := α * (z.1 - z'.1) + β * (z.2 - z'.2) with hm
          have hm₁ : z.1 - z'.1 = m * w.1 := by
            linear_combination (-(z.1 - z'.1)) * hαβ + β * (hzn' - hzn)
          have hm₂ : z.2 - z'.2 = m * w.2 := by
            linear_combination (-(z.2 - z'.2)) * hαβ + α * (hzn - hzn')
          have htau : u * tau r z - u * tau r z' = m * (u * tau r w) := by
            have h₁ : (z.1 : ℝ) - z'.1 = m * w.1 := by exact_mod_cast hm₁
            have h₂ : (z.2 : ℝ) - z'.2 = m * w.2 := by exact_mod_cast hm₂
            unfold tau
            linear_combination u * h₁ + u * r * h₂
          have hm0 : m = 0 := by
            by_contra hm0
            have h1m : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
            rw [← sub_div, abs_div, abs_of_pos hU, div_lt_one hU, htau, abs_mul,
              abs_of_pos (hU.trans_le hwU)] at hlt
            nlinarith
          rw [hm0, zero_mul, sub_eq_zero] at hm₁ hm₂
          exact Prod.ext hm₁ hm₂
    _ = 16 := by simp
theorem card_filter_det_le' {U V u v r: ℝ} (hU: 0 < U) {w: ℤ × ℤ}
    (hw : w ∈ rootPositions U V u v r) (n : ℤ) :
    ((rootPositions U V u v r).filter fun z => z.1 * w.2 - z.2 * w.1 = n).card ≤ 16 := by
  calc _ = ((rootPositions U V u v r).filter fun z => w.1 * z.2 - w.2 * z.1 = -n).card := by
        congr 1
        refine filter_congr fun z _ => ?_
        constructor <;> intro h <;> linear_combination -h
    _ ≤ 16 := card_filter_det_le hU hw (-n)
theorem sum_dvd_le_of_card_le {α: Type*} {T: Finset α} {e: α → ℤ}
    (he : ∀ n, (T.filter fun z => e z = n).card ≤ 16) {D : ℕ} (hD : 0 < D) {M : ℕ}
    {g : ℤ → ℝ} (hg : ∀ t, 0 ≤ g t) (hgM : ∀ t, g t ≠ 0 → t ∈ Icc (-(M : ℤ)) M) :
    ∑ z ∈ T, (if (D : ℤ) ∣ e z then g (e z / D) else 0) ≤
      16 * ∑ t ∈ Icc (-(M : ℤ)) M, g t := by
  have hD' : (D : ℤ) ≠ 0 := by exact_mod_cast hD.ne'
  have hpt : ∀ z, (if (D : ℤ) ∣ e z then g (e z / D) else 0) ≤
      ∑ t ∈ Icc (-(M : ℤ)) M, if e z = D * t then g t else 0 := by
    intro z
    have hnn : 0 ≤ ∑ t ∈ Icc (-(M : ℤ)) M, if e z = D * t then g t else 0 :=
      sum_nonneg fun t _ => by split_ifs; exacts [hg t, le_rfl]
    split_ifs with hdvd
    · obtain ⟨t₀, ht₀⟩ := hdvd
      rw [show e z / D = t₀ by rw [ht₀, Int.mul_ediv_cancel_left _ hD']]
      by_cases hg₀ : g t₀ = 0
      · rw [hg₀]
        exact hnn
      · calc g t₀ = if e z = D * t₀ then g t₀ else 0 := (ite_eq_left ht₀).symm
          _ ≤ ∑ t ∈ Icc (-(M : ℤ)) M, if e z = D * t then g t else 0 :=
            single_le_sum (f := fun t => if e z = D * t then g t else 0)
              (fun t _ => by split_ifs; exacts [hg t, le_rfl]) (hgM t₀ hg₀)
    · exact hnn
  calc ∑ z ∈ T, (if (D : ℤ) ∣ e z then g (e z / D) else 0)
      ≤ ∑ z ∈ T, ∑ t ∈ Icc (-(M : ℤ)) M, if e z = D * t then g t else 0 :=
        sum_le_sum fun z _ => hpt z
    _ = ∑ t ∈ Icc (-(M : ℤ)) M, ((T.filter fun z => e z = D * t).card : ℝ) * g t := by
        rw [sum_comm]
        refine sum_congr rfl fun t _ => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ ∑ t ∈ Icc (-(M : ℤ)) M, 16 * g t :=
        sum_le_sum fun t _ => mul_le_mul_of_nonneg_right (by exact_mod_cast he _) (hg t)
    _ = 16 * ∑ t ∈ Icc (-(M : ℤ)) M, g t := (mul_sum _ _ _).symm
end Erdos408.OneSided
end

section
noncomputable section
open scoped BigOperators
open Filter
open scoped Classical
namespace Erdos821.P3Rare
open Erdos821.Blueprint.Graph
open Erdos821.S2Core
variable {F: FixedData} {P: PrimeGroups} {J m: ℕ}
theorem promotionWitness_bad_card_le {F: FixedData} {P: PrimeGroups}
    {J m : ℕ} (A : Model F P J m) (ν : Pattern P J F.ell m)
    (forward : Bool) (u : P.Aux J) (s : P.MemoryState (J + F.ell))
    (πBig : P.BigPermutations (J + F.ell))
    (hk : ∀ idx : OldMemoryIndex s,
      ¬ ((Erdos821.S2Core.memoryEntry (s.2.2 idx.1) idx.2).1.val : ℤ) ∣ A.k)
    (hprod : ∀ (idx : OldMemoryIndex s) (O : OmissionChoices P (J + F.ell) F.ell),
      omittedChoiceProduct s.2.1 O < (Erdos821.S2Core.memoryEntry (s.2.2 idx.1) idx.2).1.val) :
    (Finset.univ.filter (fun O : OmissionChoices P (J + F.ell) F.ell =>
      ∃ idx : OldMemoryIndex s, PromotionWitness A ν forward u s πBig idx O)).card ≤
      P.memorySize s := by
  classical
  calc
    _ ≤ Fintype.card (OldMemoryIndex s) := finite_bad_omission_card_le
      (fun idx O => PromotionWitness A ν forward u s πBig idx O)
      (fun idx O O' h h' =>
        promotionWitness_omission_unique A ν forward u s πBig hk hprod h h')
    _ = P.memorySize s := oldMemoryIndex_card s
theorem promotionWitness_bad_card_le_from_bounds {F: FixedData} {P: PrimeGroups}
    {J m : ℕ} {x C₂ : ℝ} (A : Model F P J m)
    (hk : 0 < |A.k|)
    (hK : (|A.k| : ℝ) ≤ (L x) ^ C₂)
    (hbig : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, (L x) ^ C₂ < (p.val : ℝ))
    (ν : Pattern P J F.ell m) (forward : Bool) (u : P.Aux J)
    (s : P.MemoryState (J + F.ell)) (πBig : P.BigPermutations (J + F.ell))
    (hsmall : ∀ (O : OmissionChoices P (J + F.ell) F.ell)
      (g : P.BigGroup) (p : P.Prime g.val),
        omittedChoiceProduct s.2.1 O < p.val) :
    (Finset.univ.filter (fun O : OmissionChoices P (J + F.ell) F.ell =>
      ∃ idx : OldMemoryIndex s, PromotionWitness A ν forward u s πBig idx O)).card ≤
      P.memorySize s := by
  apply promotionWitness_bad_card_le A ν forward u s πBig
  · intro idx
    exact bigPrime_not_dvd_k_of_bound P idx.1
      (Erdos821.S2Core.memoryEntry (s.2.2 idx.1) idx.2).1 A.k hk hK (hbig idx.1 _)
  · intro idx O
    exact hsmall O idx.1 (Erdos821.S2Core.memoryEntry (s.2.2 idx.1) idx.2).1
theorem promotionWitness_bad_card_le_cutoff {F: FixedData} {P: PrimeGroups}
    {J m : ℕ} {x C₂ : ℝ} (A : Model F P J m)
    (hk : 0 < |A.k|)
    (hK : (|A.k| : ℝ) ≤ (L x) ^ C₂)
    (hbig : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, (L x) ^ C₂ < (p.val : ℝ))
    (ν : Pattern P J F.ell m) (forward : Bool) (u : P.Aux J)
    (s : P.MemoryState (J + F.ell)) (πBig : P.BigPermutations (J + F.ell))
    (hsmall : ∀ (O : OmissionChoices P (J + F.ell) F.ell)
      (g : P.BigGroup) (p : P.Prime g.val), omittedChoiceProduct s.2.1 O < p.val)
    (hs : P.memorySize s ≤ memoryCutoff x) :
    (Finset.univ.filter (fun O : OmissionChoices P (J + F.ell) F.ell =>
      ∃ idx : OldMemoryIndex s, PromotionWitness A ν forward u s πBig idx O)).card ≤
      memoryCutoff x := by
  exact (promotionWitness_bad_card_le_from_bounds A hk hK hbig ν forward u s πBig
    hsmall).trans hs
theorem promotionWitness_bad_card_le_eventually (F: FixedData) (C₂: ℝ)
    (J m : ℕ) :
    ∃ x₀ : ℝ, ∀ x ≥ x₀, ∀ P : PrimeGroups, P.Admissible F x →
      ∀ A : Model F P J m, 0 < |A.k| → (|A.k| : ℝ) ≤ (L x) ^ C₂ →
      ∀ (ν : Pattern P J F.ell m) (forward : Bool) (u : P.Aux J)
        (s : P.MemoryState (J + F.ell)) (πBig : P.BigPermutations (J + F.ell)),
        P.memorySize s ≤ memoryCutoff x →
        (Finset.univ.filter (fun O : OmissionChoices P (J + F.ell) F.ell =>
          ∃ idx : OldMemoryIndex s, PromotionWitness A ν forward u s πBig idx O)).card ≤
          memoryCutoff x := by
  obtain ⟨xBig, hBig⟩ := bigPrime_gt_logpow_eventually F C₂
  obtain ⟨xSmall, hSmall⟩ := omittedChoiceProduct_lt_bigPrime_eventually F
  refine ⟨max xBig xSmall, ?_⟩
  intro x hx P hAdm A hk hK ν forward u s πBig hs
  have hxBig : xBig ≤ x := (le_max_left _ _).trans hx
  have hxSmall : xSmall ≤ x := (le_max_right _ _).trans hx
  exact promotionWitness_bad_card_le_cutoff A hk hK
    (fun g p => hBig x hxBig P hAdm g p) ν forward u s πBig
    (fun O g p => hSmall x hxSmall P hAdm J s.2.1 O g p) hs
theorem promotionWitness_of_validPromotion {F: FixedData} {P: PrimeGroups}
    {J m n : ℕ} (A : Model F P J m) (i : Fin n)
    (s t : P.MemoryState (J + F.ell)) (c : Erdos821.S2Core.EdgeChoice A s)
    (hvalid : Erdos821.S2Core.edgeChoiceValid A .dirty i s t c)
    (hprom : ∃ g : P.BigGroup, c.2.2.2.2.2.1 g ≠ ∅) :
    ∃ idx : OldMemoryIndex s,
      PromotionWitness A (A.pattern c.2.2.1) (Erdos821.S2Core.edgeForward i) c.2.2.2.1 s
        (fun g => c.1 g.val) idx (omissionOfPerm P J F.ell c.1) := by
  classical
  obtain ⟨g, hne⟩ := hprom
  obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  let j' : {j : Fin (J + F.ell) // j ∈ c.2.2.2.2.2.1 g} := ⟨j, hj⟩
  let idx : OldMemoryIndex s := ⟨g, c.2.2.2.2.2.2 g j'⟩
  refine ⟨idx, c.1, Erdos821.S2Core.permuteActive c.2.1 t, c.2.2.2.2, ?_, ?_, ?_⟩
  · intro h
    rfl
  · simpa [Erdos821.S2Core.edgeChoiceValid] using hvalid.1
  · refine ⟨j', ?_, rfl⟩
    rfl
theorem promotionWitness_of_validStoreChoice {F: FixedData} {P: PrimeGroups}
    {J m n : ℕ} (A : Model F P J m) (i : Fin n)
    (s t : P.MemoryState (J + F.ell)) (c : Erdos821.S2Core.EdgeChoice A s)
    (hvalid : Erdos821.S2Core.edgeChoiceValid A .dirty i s t c)
    (hstore : ∃ g : P.BigGroup, c.2.2.2.2.1 g ≠ ∅) :
    ∃ idx : OldMemoryIndex t,
      PromotionWitness A (A.pattern c.2.2.1) (!(Erdos821.S2Core.edgeForward i)) c.2.2.2.1 t
        (fun g => c.2.1 g.val) idx (omissionOfPerm P J F.ell c.2.1) := by
  classical
  obtain ⟨g, hne⟩ := hstore
  obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  let tr : Erdos821.S2Core.TransferChoice s := c.2.2.2.2
  have hraw : Erdos821.S2Core.rawEdgeValid A (A.pattern c.2.2.1) (Erdos821.S2Core.edgeForward i) c.2.2.2.1
      (Erdos821.S2Core.permuteActive c.1 s) (Erdos821.S2Core.permuteActive c.2.1 t) tr := by
    simpa [Erdos821.S2Core.edgeChoiceValid] using hvalid.1
  obtain ⟨trRev, hstores, hprom, hrev⟩ :=
    rawEdgeValid_reverse A (A.pattern c.2.2.1) (Erdos821.S2Core.edgeForward i) c.2.2.2.1
      (Erdos821.S2Core.permuteActive c.1 s) (Erdos821.S2Core.permuteActive c.2.1 t) tr hraw
  have hj' : j ∈ trRev.2.1 g := by
    rw [hprom g]
    exact hj
  let j' : {j : Fin (J + F.ell) // j ∈ trRev.2.1 g} := ⟨j, hj'⟩
  let idx : OldMemoryIndex t := ⟨g, trRev.2.2 g j'⟩
  refine ⟨idx, c.2.1, Erdos821.S2Core.permuteActive c.1 s, trRev, ?_, ?_, ?_⟩
  · intro hgroup
    rfl
  · exact hrev
  · exact ⟨j', rfl, rfl⟩
def EdgeStoreOmissionWitness {F: FixedData} {P: PrimeGroups} {J m n: ℕ}
    (A : Model F P J m) (i : Fin n) (ν : Pattern P J F.ell m)
    (u : P.Aux J) (t : P.MemoryState (J + F.ell))
    (πBig : P.BigPermutations (J + F.ell))
    (O : OmissionChoices P (J + F.ell) F.ell) : Prop :=
  ∃ (s : P.MemoryState (J + F.ell)) (c : Erdos821.S2Core.EdgeChoice A s),
    A.pattern c.2.2.1 = ν ∧ c.2.2.2.1 = u ∧
    (∀ g : P.BigGroup, c.2.1 g.val = πBig g) ∧
    Erdos821.S2Core.edgeChoiceValid A .dirty i s t c ∧
    (∃ g : P.BigGroup, c.2.2.2.2.1 g ≠ ∅) ∧
    O = omissionOfPerm P J F.ell c.2.1
theorem promotionWitness_of_edgeStoreOmissionWitness {F: FixedData}
    {P : PrimeGroups} {J m n : ℕ} (A : Model F P J m) (i : Fin n)
    (ν : Pattern P J F.ell m) (u : P.Aux J) (t : P.MemoryState (J + F.ell))
    (πBig : P.BigPermutations (J + F.ell))
    {O : OmissionChoices P (J + F.ell) F.ell}
    (h : EdgeStoreOmissionWitness A i ν u t πBig O) :
    ∃ idx : OldMemoryIndex t,
      PromotionWitness A ν (!(Erdos821.S2Core.edgeForward i)) u t πBig idx O := by
  rcases h with ⟨s, c, hν, hu, hbig, hvalid, hstore, hO⟩
  obtain ⟨idx, hwitness⟩ := promotionWitness_of_validStoreChoice A i s t c hvalid hstore
  exact ⟨idx, by simpa [hν, hu, hbig, hO] using hwitness⟩
theorem edgeStoreBadOmission_card_le_eventually (F: FixedData) (C₂: ℝ)
    (J m : ℕ) :
    ∃ x₀ : ℝ, ∀ x ≥ x₀, ∀ P : PrimeGroups, P.Admissible F x →
      ∀ A : Model F P J m, 0 < |A.k| → (|A.k| : ℝ) ≤ (L x) ^ C₂ →
      ∀ n : ℕ, ∀ i : Fin n, ∀ (ν : Pattern P J F.ell m) (u : P.Aux J)
        (t : P.MemoryState (J + F.ell)) (πBig : P.BigPermutations (J + F.ell)),
        P.memorySize t ≤ memoryCutoff x →
        (Finset.univ.filter (fun O : OmissionChoices P (J + F.ell) F.ell =>
          EdgeStoreOmissionWitness A i ν u t πBig O)).card ≤ memoryCutoff x := by
  obtain ⟨x₀, hbound⟩ := promotionWitness_bad_card_le_eventually F C₂ J m
  refine ⟨x₀, ?_⟩
  intro x hx P hAdm A hk hK n i ν u t πBig ht
  calc
    _ ≤ (Finset.univ.filter (fun O : OmissionChoices P (J + F.ell) F.ell =>
        ∃ idx : OldMemoryIndex t,
          PromotionWitness A ν (!(Erdos821.S2Core.edgeForward i)) u t πBig idx O)).card := by
      apply Finset.card_le_card
      intro O hO
      obtain ⟨_, hstore⟩ := Finset.mem_filter.mp hO
      obtain ⟨idx, hidx⟩ := promotionWitness_of_edgeStoreOmissionWitness A i ν u t πBig hstore
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨idx, hidx⟩⟩
    _ ≤ memoryCutoff x := hbound x hx P hAdm A hk hK ν (!(Erdos821.S2Core.edgeForward i)) u t πBig ht
def omissionRestrictedAbsoluteKernel {F: FixedData} {P: PrimeGroups} {J m: ℕ}
    (A : Model F P J m) (n : ℕ) (rho theta : ℝ) (i : Fin n) (mode : Erdos821.S2Core.TransferMode)
    (source : Bool) (O : OmissionChoices P (J + F.ell) F.ell)
    (extra : (s t : P.MemoryState (J + F.ell)) → Erdos821.S2Core.EdgeChoice A s → Prop)
    (s t : P.MemoryState (J + F.ell)) : ℝ :=
  (Fintype.card (OmissionChoices P (J + F.ell) F.ell) : ℝ) *
    Erdos821.S2Core.edgeSymmetryFactor P (J + F.ell) *
      ∑ c : Erdos821.S2Core.EdgeChoice A s,
        if Erdos821.S2Core.edgeChoiceValid A mode i s t c ∧ extra s t c ∧
          omissionOfPerm P J F.ell (if source then c.1 else c.2.1) = O then
          ‖Erdos821.S2Core.edgeChoiceCoefficient A n rho theta i s t c‖ else 0
theorem omissionRestrictedAbsoluteKernel_nonneg {F: FixedData} {P: PrimeGroups}
    {J m n : ℕ} (A : Model F P J m) (rho theta : ℝ) (i : Fin n)
    (mode : Erdos821.S2Core.TransferMode) (source : Bool)
    (O : OmissionChoices P (J + F.ell) F.ell)
    (extra : (s t : P.MemoryState (J + F.ell)) → Erdos821.S2Core.EdgeChoice A s → Prop)
    (s t : P.MemoryState (J + F.ell)) :
    0 ≤ omissionRestrictedAbsoluteKernel A n rho theta i mode source O extra s t := by
  classical
  unfold omissionRestrictedAbsoluteKernel
  have hsum : 0 ≤ ∑ c : Erdos821.S2Core.EdgeChoice A s,
      if Erdos821.S2Core.edgeChoiceValid A mode i s t c ∧ extra s t c ∧
        omissionOfPerm P J F.ell (if source then c.1 else c.2.1) = O then
        ‖Erdos821.S2Core.edgeChoiceCoefficient A n rho theta i s t c‖ else 0 := by
    apply Finset.sum_nonneg
    intro c hc
    split_ifs <;> positivity
  rw [mul_assoc]
  exact mul_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (edgeSymmetryFactor_nonneg P (J + F.ell)) hsum)
end Erdos821.P3Rare
end
end

-- Adapted for Erdős problem 408 from Plasma AI and the authors credited in P408.lean. Distributed under the Apache License, Version 2.0.
