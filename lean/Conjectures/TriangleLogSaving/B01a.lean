import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open Finset Real

namespace TriangleB01a

private lemma chord {L y : ℝ} (hl : 0 < L) (h1 : 1 ≤ y) (h2 : y ≤ L - 1) :
    4 / L ≤ ‖Complex.exp (Complex.I * ((2 * π / L * y : ℝ) : ℂ)) - 1‖ := by
  let θ := 2 * π / L * y / 2
  have hp := Real.pi_pos
  have lo : π / L ≤ θ := by
    dsimp [θ]
    field_simp
    linarith
  have hi : π / L ≤ π - θ := by
    dsimp [θ]
    field_simp
    linarith
  have aux (t : ℝ) (ht : π / L ≤ t) (hu : t ≤ π / 2) : 4 / L ≤ 2 * sin t := by
    calc
      _ = 2 * (2 / π * (π / L)) := by field_simp; norm_num
      _ ≤ 2 * (2 / π * t) := by gcongr
      _ ≤ 2 * sin t := by
        apply mul_le_mul_of_nonneg_left (mul_le_sin (le_trans (by positivity) ht) hu) (by norm_num)
  rw [Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs]
  apply le_trans _ (le_abs_self _)
  change 4 / L ≤ 2 * sin θ
  by_cases h : θ ≤ π / 2
  · exact aux θ lo h
  · rw [← Real.sin_pi_sub θ]
    exact aux _ hi (by linarith)

private lemma geometric (M : ℕ) (z : ℂ) (hz : ‖z‖ = 1) {L : ℝ} (hl : 0 < L)
    (hd : 4 / L ≤ ‖z - 1‖) : 2 * ‖∑ k ∈ range M, z ^ k‖ ≤ L := by
  have b : ‖∑ k ∈ range M, z ^ k‖ * (4 / L) ≤ 2 := by
    calc
      _ ≤ ‖∑ k ∈ range M, z ^ k‖ * ‖z - 1‖ := by gcongr
      _ = ‖z ^ M - 1‖ := by rw [← norm_mul, geom_sum_mul]
      _ ≤ ‖z ^ M‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, hz, one_pow, norm_one]; norm_num
  rw [← mul_div_assoc, div_le_iff₀ hl] at b
  linarith

private lemma count (s : Finset ℕ) (γ : ℕ → ℝ) (L t : ℝ)
    (hl : 9 ≤ L) (low : ∀ k ∈ s, L / 4 ≤ log (|t| + 2))
    (span : ∀ i ∈ s, ∀ j ∈ s, γ j - γ i ≤ 1)
    (step : ∀ i j : ℕ, γ j - γ i = 2 * π / L * (j - i : ℝ)) :
    (s.card : ℝ) ≤ 2 * log (|t| + 2) := by
  rcases s.eq_empty_or_nonempty with he | he
  · rw [he, card_empty, Nat.cast_zero]
    exact mul_nonneg (by norm_num) (Real.log_nonneg (by linarith [abs_nonneg t]))
  let i := s.min' he
  let j := s.max' he
  have hi : i ∈ s := s.min'_mem he
  have hj : j ∈ s := s.max'_mem he
  have hij : i ≤ j := s.min'_le _ hj
  have hcard : (s.card : ℝ) ≤ (j : ℝ) + 1 - i := by
    have sub : s ⊆ Icc i j := fun k hk => mem_Icc.mpr ⟨s.min'_le k hk, s.le_max' k hk⟩
    have h := card_le_card sub
    rw [Nat.card_Icc] at h
    have : (s.card : ℝ) ≤ ((j + 1 - i : ℕ) : ℝ) := by exact_mod_cast h
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one] at this
    exact this
  have a := span i hi j hj
  rw [step, div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < L)] at a
  have hj' : (i : ℝ) ≤ j := by exact_mod_cast hij
  nlinarith [low i hi, mul_nonneg (sub_nonneg.mpr Real.pi_gt_three.le) (sub_nonneg.mpr hj')]

end TriangleB01a

open TriangleB01a

set_option maxHeartbeats 800000 in
theorem Conjectures.TriangleLogSaving.B01a : (∀ N : ℝ, 2 * Real.exp 9 ≤ N →
  let L : ℝ := Real.log (N / 2)
  let δ : ℝ := 2 * Real.pi / L
  let c : ℝ := 1 / 8
  let Ta : ℝ := Real.rpow N (1 / 4 : ℝ)
  let M : ℕ := ⌊Real.sqrt (N / 2) / (2 * Real.sqrt (Real.exp 1))⌋₊
  let k0 : ℤ := ⌈Ta / δ - c⌉
  let γ : ℕ → ℝ := fun k => δ * ((k0 + (k : ℤ) : ℝ) + c)
  (∀ t : ℝ,
    (((Finset.range M).filter (fun k => t ≤ γ k ∧ γ k ≤ t + 1)).card : ℝ)
      ≤ 2 * Real.log (|t| + 2)) ∧
  (∀ x : ℝ, L ^ 2 ≤ x →
    2 * Real.rpow x (-1 / 2 : ℝ) *
      ‖∑ k ∈ Finset.range M,
        Complex.exp (Complex.I * (γ k : ℂ) * (Real.log x : ℂ))‖ ≤ 1)) := by
  intro N hN L δ c Ta M k0 γ
  have hn : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hl : 9 ≤ L := (Real.le_log_iff_exp_le (by positivity : 0 < N / 2)).2 (by linarith)
  have hL : 0 < L := by linarith
  have hd : 0 < δ := by dsimp [δ]; positivity
  have lin (k : ℕ) : γ k = δ * ((k0 : ℝ) + (k : ℝ) + c) := by
    simp [γ]
  constructor
  · intro t
    apply TriangleB01a.count _ γ L t hl
    · intro k hk
      have ge : Ta ≤ γ k := by
        have hb : Ta / δ - c ≤ (k0 : ℝ) := Int.le_ceil _
        rw [lin, mul_comm, ← div_le_iff₀ hd]
        linarith [Nat.cast_nonneg (α := ℝ) k]
      have le := (mem_filter.mp hk).2.2
      have ht : Ta ≤ |t| + 2 := by linarith [le_abs_self t]
      have hh := Real.log_le_log (Real.rpow_pos_of_pos hn (1 / 4 : ℝ)) ht
      rw [Real.log_rpow hn] at hh
      have hln : L ≤ Real.log N := Real.log_le_log (by positivity) (by linarith)
      linarith
    · intro i hi j hj
      linarith [(mem_filter.mp hi).2.1, (mem_filter.mp hj).2.2]
    · intro i j
      rw [lin, lin]
      dsimp only [δ]
      ring
  intro x hx
  have xpos : 0 < x := lt_of_lt_of_le (by positivity) hx
  have xs : 0 < √x := by positivity
  let z := Complex.exp (Complex.I * ((δ * log x : ℝ) : ℂ))
  have hz : ‖z‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  let A := Complex.exp (Complex.I * ((γ 0 * log x : ℝ) : ℂ))
  have ha : ‖A‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  have term (k : ℕ) :
      Complex.exp (Complex.I * (γ k : ℂ) * (Real.log x : ℂ)) = A * z ^ k := by
    dsimp only [A, z]
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    rw [lin, lin]
    push_cast
    ring
  simp_rw [term]
  rw [← mul_sum, norm_mul, ha, one_mul, neg_div,
    show Real.rpow x (-(1 / 2)) = x ^ (-(1 / 2 : ℝ)) by rfl, Real.rpow_neg xpos.le, ← Real.sqrt_eq_rpow,
    mul_comm (2 : ℝ) (√x)⁻¹, mul_assoc, inv_mul_le_iff₀ xs, mul_one]
  by_cases hlog : Real.log x ≤ L - 1
  · have hlow : 1 ≤ Real.log x := by
      rw [Real.le_log_iff_exp_le xpos]
      nlinarith [Real.exp_one_lt_three]
    exact (geometric M z hz hL (chord hL hlow hlog)).trans (Real.le_sqrt_of_sq_le hx)
  · have hlarge : N / 2 / Real.exp 1 ≤ x := by
      have b := (Real.le_log_iff_exp_le xpos).mp (le_of_not_ge hlog)
      rw [Real.exp_sub, show Real.exp L = N / 2 from Real.exp_log (by positivity)] at b
      exact b
    have hm : (M : ℝ) ≤ √(N / 2) / (2 * √(Real.exp 1)) := Nat.floor_le (by positivity)
    have hsum : ‖∑ k ∈ range M, z ^ k‖ ≤ (M : ℝ) := by
      refine (norm_sum_le _ _).trans ?_
      simp [norm_pow, hz]
    calc
      _ ≤ 2 * (√(N / 2) / (2 * √(Real.exp 1))) :=
        mul_le_mul_of_nonneg_left (hsum.trans hm) (by norm_num)
      _ = √(N / 2 / Real.exp 1) := by rw [Real.sqrt_div (by positivity : 0 ≤ N / 2) (Real.exp 1)]; ring
      _ ≤ √x := Real.sqrt_le_sqrt hlarge
