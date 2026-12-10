import Mathlib
import Conjectures.Goldbach.KcTargetThm26BilinearV2.Defs
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Defs
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Cells.G3
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Cells.G3Switch

/-! Lemma A.13 (from the third test to arcs).  Block (e), owner KTe.

If `|∑_{a ∈ C} ϖ(a) e(l θ_a)| ≤ 2 L^(-2K₀)` for `1 ≤ l ≤ L^(2K₀)`, then the `ϖ`-mass of the
`a` with `θ_a` in an arc `V` of length `λ` is at most `λ ϖ(C) + O(L^(-K₀))`.

The proof uses finite trigonometric sums only: the Fejér kernel
`F(y) = M⁻¹ |∑_{j<M} e(j y)|²` and the minorant-free majorant
`g(x) = M⁻¹ ∑_{i ∈ J} F(x - i/M)` for a cyclic block `J` of the grid `i/M` covering the arc
enlarged by `τ`; the grid sums of `F` add up to `1`, the off-grid part is controlled by
`F(y) ≤ (4 M ‖y‖²)⁻¹`, and the Fourier coefficients of `g` are geometric sums. -/

namespace KcSec10.Cells

open Finset
open Classical

/-- Distance to the nearest integer. -/
noncomputable def dZ (y : ℝ) : ℝ := |y - round y|

lemma dZ_le_half (y : ℝ) : dZ y ≤ 1 / 2 := abs_sub_round y

lemma dZ_nonneg (y : ℝ) : 0 ≤ dZ y := abs_nonneg _

lemma dZ_eq_min (y : ℝ) : dZ y = min (Int.fract y) (1 - Int.fract y) := abs_sub_round_eq_min y

/-- `|e(y) - 1| ≥ 4 ‖y‖`. -/
lemma norm_eC_sub_one_ge (y : ℝ) : 4 * dZ y ≤ ‖eC y - 1‖ := by
  have h1 : eC y = Complex.exp (Complex.I * ((2 * Real.pi * y : ℝ) : ℂ)) := by
    unfold eC; congr 1; push_cast; ring
  rw [h1, Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_two]
  set e := y - (round y : ℝ)
  have he : |e| ≤ 1 / 2 := abs_sub_round y
  have hsin : Real.sin (2 * Real.pi * y / 2) = (-1) ^ (round y) * Real.sin (Real.pi * e) := by
    rw [← Real.sin_add_int_mul_pi]
    congr 1; simp only [e]; ring
  rw [hsin, abs_mul, abs_neg_one_zpow, one_mul]
  have hpi := Real.pi_pos
  have key : 2 * |e| ≤ |Real.sin (Real.pi * e)| := by
    have hx0 : 0 ≤ Real.pi * |e| := by positivity
    have hx1 : Real.pi * |e| ≤ Real.pi / 2 := by nlinarith
    have hj := Real.mul_le_sin hx0 hx1
    have hval : 2 / Real.pi * (Real.pi * |e|) = 2 * |e| := by field_simp
    rw [hval] at hj
    rcases le_total 0 e with h0 | h0
    · rw [abs_of_nonneg h0] at hj ⊢
      exact hj.trans (le_abs_self _)
    · rw [abs_of_nonpos h0] at hj ⊢
      have : Real.sin (Real.pi * e) = -Real.sin (Real.pi * -e) := by
        rw [mul_neg, Real.sin_neg, neg_neg]
      rw [this, abs_neg]
      exact hj.trans (le_abs_self _)
  unfold dZ
  linarith

/-- Geometric sums: `|∑_{r<n} e(r y)| ≤ (2 ‖y‖)⁻¹` when `y ∉ ℤ`. -/
lemma geom_bound (n : ℕ) (y : ℝ) (hy : 0 < dZ y) :
    ‖∑ r ∈ Finset.range n, eC ((r : ℝ) * y)‖ ≤ 1 / (2 * dZ y) := by
  have hne : eC y - 1 ≠ 0 := by
    intro h
    have := norm_eC_sub_one_ge y
    rw [h, norm_zero] at this
    linarith
  have hgeom : (∑ r ∈ Finset.range n, eC ((r : ℝ) * y)) * (eC y - 1) = eC ((n : ℝ) * y) - 1 := by
    have : ∀ r : ℕ, eC ((r : ℝ) * y) = eC y ^ r := fun r => eC_nat_mul r y
    simp only [this]
    rw [geom_sum_mul]
  have hpos : 0 < ‖eC y - 1‖ := norm_pos_iff.mpr hne
  have hnum : ‖eC ((n : ℝ) * y) - 1‖ ≤ 2 := by
    calc _ ≤ ‖eC ((n : ℝ) * y)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_eC, norm_one]; norm_num
  have hS : ‖∑ r ∈ Finset.range n, eC ((r : ℝ) * y)‖ = ‖eC ((n : ℝ) * y) - 1‖ / ‖eC y - 1‖ := by
    rw [← hgeom, norm_mul, mul_div_assoc, div_self hpos.ne', mul_one]
  rw [hS, div_le_div_iff₀ hpos (by positivity)]
  have := norm_eC_sub_one_ge y
  nlinarith

/-- Telescoping: `∑_{j<n} (T+j)⁻² ≤ T⁻² + T⁻¹`. -/
lemma sum_inv_sq_le (T : ℝ) (hT : 0 < T) (n : ℕ) :
    ∑ j ∈ Finset.range n, 1 / (T + j) ^ 2 ≤ 1 / T ^ 2 + 1 / T := by
  have key : ∀ n : ℕ, ∑ j ∈ Finset.range (n + 1), 1 / (T + j) ^ 2 ≤
      1 / T ^ 2 + 1 / T - 1 / (T + n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have h1 : 1 / (T + ((n + 1 : ℕ) : ℝ)) ^ 2 ≤ 1 / (T + n) - 1 / (T + ((n + 1 : ℕ) : ℝ)) := by
        push_cast
        have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
          (by positivity)]
        nlinarith
      push_cast at h1 ⊢
      linarith
  rcases n with _ | n
  · simp; positivity
  · have := key n
    have : 0 ≤ 1 / (T + n) := by positivity
    linarith

/-- The tail sum over a shifted block of integers: for `φ ≥ 0`,
`∑_{k < M, k + φ ≥ T} (k+φ)⁻² ≤ T⁻² + T⁻¹`. -/
lemma tail_sum_le (T φ : ℝ) (hT : 0 < T) (hφ : 0 ≤ φ) (M : ℕ) :
    ∑ k ∈ (Finset.range M).filter (fun k : ℕ => T ≤ (k : ℝ) + φ), 1 / ((k : ℝ) + φ) ^ 2 ≤
      1 / T ^ 2 + 1 / T := by
  set k0 : ℕ := ⌈T - φ⌉₊
  have hk0 : T ≤ (k0 : ℝ) + φ := by
    have := Nat.le_ceil (T - φ); linarith
  have hfil : ∀ k ∈ (Finset.range M).filter (fun k : ℕ => T ≤ (k : ℝ) + φ), k0 ≤ k := by
    intro k hk
    have hk := (Finset.mem_filter.mp hk).2
    exact Nat.ceil_le.mpr (by linarith)
  calc ∑ k ∈ (Finset.range M).filter (fun k : ℕ => T ≤ (k : ℝ) + φ), 1 / ((k : ℝ) + φ) ^ 2
      ≤ ∑ k ∈ (Finset.range M).filter (fun k : ℕ => T ≤ (k : ℝ) + φ),
          1 / (T + ((k - k0 : ℕ) : ℝ)) ^ 2 := by
        refine Finset.sum_le_sum fun k hk => ?_
        have h1 := hfil k hk
        have hcast : ((k - k0 : ℕ) : ℝ) = (k : ℝ) - k0 := by rw [Nat.cast_sub h1]
        rw [hcast]
        have hk0k : (k0 : ℝ) ≤ k := by exact_mod_cast h1
        have hkφ := (Finset.mem_filter.mp hk).2
        have hpos : 0 < T + ((k : ℝ) - k0) := by linarith
        apply one_div_le_one_div_of_le (by positivity)
        apply pow_le_pow_left₀ hpos.le
        linarith
    _ ≤ ∑ j ∈ Finset.range M, 1 / (T + (j : ℝ)) ^ 2 := by
        rw [← Finset.sum_image (g := fun k => k - k0) (f := fun j : ℕ => 1 / (T + (j : ℝ)) ^ 2)]
        · apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro j hj
            obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
            have := (Finset.mem_filter.mp hk).1
            simp only [Finset.mem_range] at this ⊢
            omega
          · intro _ _ _; positivity
        · intro a ha b hb hab
          have h1 := hfil a ha
          have h2 := hfil b hb
          simp only at hab
          omega
    _ ≤ _ := sum_inv_sq_le T hT M

/-! ## The Fejér kernel on a grid -/

/-- `∑_{j<M} e(j y)`. -/
noncomputable def fejS (M : ℕ) (y : ℝ) : ℂ := ∑ j ∈ Finset.range M, eC ((j : ℝ) * y)

/-- The Fejér kernel `F_M(y) = M⁻¹ |∑_{j<M} e(j y)|²`. -/
noncomputable def fej (M : ℕ) (y : ℝ) : ℝ := ‖fejS M y‖ ^ 2 / M

lemma fej_nonneg (M : ℕ) (y : ℝ) : 0 ≤ fej M y := by unfold fej; positivity

lemma fej_le (M : ℕ) (hM : 0 < M) (y : ℝ) (hy : 0 < dZ y) :
    fej M y ≤ 1 / (4 * M * dZ y ^ 2) := by
  unfold fej
  have hg := geom_bound M y hy
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have h0 := norm_nonneg (fejS M y)
  have hsq : ‖fejS M y‖ ^ 2 ≤ (1 / (2 * dZ y)) ^ 2 := pow_le_pow_left₀ h0 hg 2
  rw [div_le_div_iff₀ hMr (by positivity)]
  have h1 : (1 / (2 * dZ y)) ^ 2 * (4 * M * dZ y ^ 2) = M := by field_simp; ring
  have h2 := mul_le_mul_of_nonneg_right hsq (by positivity : (0 : ℝ) ≤ 4 * M * dZ y ^ 2)
  linarith

lemma fejS_sq (M : ℕ) (y : ℝ) : ((‖fejS M y‖ ^ 2 : ℝ) : ℂ) =
    ∑ j ∈ Finset.range M, ∑ j' ∈ Finset.range M, eC ((((j : ℤ) - j' : ℤ) : ℝ) * y) := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj', fejS, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j' _ => ?_
  rw [conj_eC, ← eC_add]
  congr 1; push_cast; ring

lemma dZ_pos_of_ratio (M : ℕ) (d : ℤ) (hd : d ≠ 0) (hdM : |d| < M) :
    0 < dZ ((d : ℝ) / M) := by
  have hM : (0 : ℝ) < M := by
    have : (0 : ℤ) < M := lt_of_le_of_lt (abs_nonneg d) hdM
    exact_mod_cast this
  rw [dZ_eq_min]
  apply lt_min
  · rcases (Int.fract_nonneg ((d : ℝ) / M)).lt_or_eq with h | h
    · exact h
    · exfalso
      have h2 : (d : ℝ) / M = (⌊(d : ℝ) / M⌋ : ℝ) := by
        have := Int.self_sub_floor ((d : ℝ) / M)
        linarith [this.symm.trans h.symm]
      set n := ⌊(d : ℝ) / M⌋
      have h3 : (d : ℝ) = n * M := by
        field_simp at h2; linarith
      have h4 : d = n * (M : ℤ) := by exact_mod_cast h3
      have hn : n ≠ 0 := by intro hn0; rw [hn0] at h4; simp at h4; exact hd h4
      have : (M : ℤ) ≤ |d| := by
        rw [h4, abs_mul]
        have : 1 ≤ |n| := Int.one_le_abs hn
        have hM0 : (0 : ℤ) ≤ M := by positivity
        rw [abs_of_nonneg hM0]; nlinarith
      linarith
  · linarith [Int.fract_lt_one ((d : ℝ) / M)]

lemma root_sum_zero (M : ℕ) (d : ℤ) (hd : d ≠ 0) (hdM : |d| < M) :
    ∑ i ∈ Finset.range M, eC ((i : ℝ) * ((d : ℝ) / M)) = 0 := by
  have hpos := dZ_pos_of_ratio M d hd hdM
  have hne : eC ((d : ℝ) / M) - 1 ≠ 0 := by
    intro h
    have := norm_eC_sub_one_ge ((d : ℝ) / M)
    rw [h, norm_zero] at this; linarith
  have hM : (M : ℝ) ≠ 0 := by
    have : (0 : ℤ) < M := lt_of_le_of_lt (abs_nonneg d) hdM
    have : (0 : ℝ) < M := by exact_mod_cast this
    exact this.ne'
  have hgeom : (∑ i ∈ Finset.range M, eC ((i : ℝ) * ((d : ℝ) / M))) * (eC ((d : ℝ) / M) - 1) =
      0 := by
    have : ∀ i : ℕ, eC ((i : ℝ) * ((d : ℝ) / M)) = eC ((d : ℝ) / M) ^ i := fun i => eC_nat_mul i _
    simp only [this]
    rw [geom_sum_mul, ← eC_nat_mul]
    have : (M : ℝ) * ((d : ℝ) / M) = (d : ℝ) := by field_simp
    rw [this, eC_int, sub_self]
  exact (mul_eq_zero.mp hgeom).resolve_right hne

/-- The grid sums of the Fejér kernel add up to `M`. -/
lemma fej_total (M : ℕ) (hM : 0 < M) (x : ℝ) :
    ∑ i ∈ Finset.range M, fej M (x - (i : ℝ) / M) = M := by
  have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have key : ((∑ i ∈ Finset.range M, ‖fejS M (x - (i : ℝ) / M)‖ ^ 2 : ℝ) : ℂ) = (M : ℂ) * M := by
    push_cast
    simp only [← Complex.ofReal_pow, fejS_sq]
    rw [Finset.sum_comm]
    have inner : ∀ j ∈ Finset.range M, ∑ i ∈ Finset.range M, ∑ j' ∈ Finset.range M,
        eC ((((j : ℤ) - j' : ℤ) : ℝ) * (x - (i : ℝ) / M)) = M := by
      intro j hj
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single j]
      · simp [eC_zero]
      · intro j' hj' hne
        have e1 : ∀ i : ℕ, eC ((((j : ℤ) - j' : ℤ) : ℝ) * (x - (i : ℝ) / M)) =
            eC ((((j : ℤ) - j' : ℤ) : ℝ) * x) *
              eC ((i : ℝ) * ((((j' : ℤ) - j : ℤ) : ℝ) / M)) := by
          intro i; rw [← eC_add]; congr 1; push_cast; ring
        simp only [e1]
        rw [← Finset.mul_sum, root_sum_zero, mul_zero]
        · intro h; apply hne; omega
        · have h1 := Finset.mem_range.mp hj
          have h2 := Finset.mem_range.mp hj'
          rw [abs_lt]; constructor <;> omega
      · intro h; exact absurd (Finset.mem_range.mp (by simpa using hj)) (by simpa using h)
    rw [Finset.sum_congr rfl inner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hreal : (∑ i ∈ Finset.range M, ‖fejS M (x - (i : ℝ) / M)‖ ^ 2 : ℝ) = (M : ℝ) * M := by
    exact_mod_cast key
  unfold fej
  rw [← Finset.sum_div, hreal]
  field_simp

/-! ## Grid points modulo one -/

/-- The residue `(⌊z⌋ - r) mod M` as a natural number. -/
noncomputable def gres (M : ℕ) (z : ℝ) (r : ℕ) : ℕ := Int.toNat ((⌊z⌋ - (r : ℤ)) % (M : ℤ))

lemma gres_lt (M : ℕ) (hM : 0 < M) (z : ℝ) (r : ℕ) : gres M z r < M := by
  unfold gres
  have h1 := Int.emod_nonneg (⌊z⌋ - (r : ℤ)) (show (M : ℤ) ≠ 0 by exact_mod_cast hM.ne')
  have h2 := Int.emod_lt_of_pos (⌊z⌋ - (r : ℤ)) (show (0 : ℤ) < M by exact_mod_cast hM)
  omega

lemma fract_grid (M : ℕ) (hM : 0 < M) (z : ℝ) (r : ℕ) :
    Int.fract ((z - r) / M) = ((gres M z r : ℝ) + Int.fract z) / M := by
  have hMz : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  set a : ℤ := ⌊z⌋ - (r : ℤ)
  have h1 := Int.emod_nonneg a hMz
  have h2 := Int.emod_lt_of_pos a (show (0 : ℤ) < M by exact_mod_cast hM)
  have hdec := Int.emod_add_ediv_mul a (M : ℤ)
  have hg : ((gres M z r : ℕ) : ℤ) = (a % (M : ℤ)) := by
    unfold gres; exact Int.toNat_of_nonneg h1
  have hgR : ((gres M z r : ℕ) : ℝ) = (((a % (M : ℤ)) : ℤ) : ℝ) := by exact_mod_cast hg
  have hφ0 := Int.fract_nonneg z
  have hφ1 := Int.fract_lt_one z
  have hgM : (((a % (M : ℤ)) : ℤ) : ℝ) ≤ (M : ℝ) - 1 := by
    have : (a % (M : ℤ)) ≤ (M : ℤ) - 1 := by omega
    exact_mod_cast this
  have hge : (0 : ℝ) ≤ (((a % (M : ℤ)) : ℤ) : ℝ) := by exact_mod_cast h1
  rw [Int.fract_eq_iff]
  refine ⟨by rw [hgR]; positivity, ?_, ?_⟩
  · rw [hgR, div_lt_one hMr]; linarith
  · refine ⟨a / (M : ℤ), ?_⟩
    rw [hgR]
    have hz : z = (⌊z⌋ : ℝ) + Int.fract z := (Int.floor_add_fract z).symm
    have hdecR : (((a % (M : ℤ)) : ℤ) : ℝ) + ((a / (M : ℤ) : ℤ) : ℝ) * (M : ℝ) = (a : ℝ) := by
      exact_mod_cast hdec
    have haR : (a : ℝ) = (⌊z⌋ : ℝ) - r := by simp [a]
    field_simp
    nlinarith [hz, hdecR, haR]

lemma gres_injOn (M : ℕ) (hM : 0 < M) (z : ℝ) :
    Set.InjOn (gres M z) (Finset.range M : Set ℕ) := by
  intro r hr r' hr' h
  simp only [Finset.coe_range, Set.mem_Iio] at hr hr'
  have hMz : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
  unfold gres at h
  have e1 : 0 ≤ (⌊z⌋ - (r : ℤ)) % (M : ℤ) := Int.emod_nonneg _ hMz
  have e2 : 0 ≤ (⌊z⌋ - (r' : ℤ)) % (M : ℤ) := Int.emod_nonneg _ hMz
  have heq : (⌊z⌋ - (r : ℤ)) % (M : ℤ) = (⌊z⌋ - (r' : ℤ)) % (M : ℤ) := by
    have := congrArg (fun t : ℕ => (t : ℤ)) h
    rwa [Int.toNat_of_nonneg e1, Int.toNat_of_nonneg e2] at this
  have d1 := Int.emod_add_ediv_mul (⌊z⌋ - (r : ℤ)) (M : ℤ)
  have d2 := Int.emod_add_ediv_mul (⌊z⌋ - (r' : ℤ)) (M : ℤ)
  have hdvd : (M : ℤ) ∣ ((r' : ℤ) - r) :=
    ⟨(⌊z⌋ - (r : ℤ)) / (M : ℤ) - (⌊z⌋ - (r' : ℤ)) / (M : ℤ), by
      rw [mul_sub]; linarith [mul_comm ((⌊z⌋ - (r : ℤ)) / (M : ℤ)) (M : ℤ),
        mul_comm ((⌊z⌋ - (r' : ℤ)) / (M : ℤ)) (M : ℤ)]⟩
  have habs : |((r' : ℤ) - r)| < M := by rw [abs_lt]; constructor <;> omega
  have := Int.eq_zero_of_abs_lt_dvd hdvd habs
  omega

/-- Reindexing a nonnegative sum along an injection of `range M` into `range M`. -/
lemma sum_reindex_le (M : ℕ) (σ : ℕ → ℕ) (hσ : ∀ r < M, σ r < M)
    (hinj : Set.InjOn σ (Finset.range M : Set ℕ)) (g : ℕ → ℝ) (hg : ∀ k, 0 ≤ g k) :
    ∑ r ∈ Finset.range M, g (σ r) ≤ ∑ k ∈ Finset.range M, g k := by
  rw [← Finset.sum_image (f := g) hinj]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro k hk
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_range.mpr (hσ r (Finset.mem_range.mp hr))
  · intro k _ _; exact hg k

lemma tail_ite_le (M : ℕ) (σ : ℕ → ℕ) (hσ : ∀ r < M, σ r < M)
    (hinj : Set.InjOn σ (Finset.range M : Set ℕ)) (T ψ : ℝ) (hT : 0 < T) (hψ : 0 ≤ ψ) :
    ∑ r ∈ Finset.range M, (if T ≤ (σ r : ℝ) + ψ then 1 / ((σ r : ℝ) + ψ) ^ 2 else 0) ≤
      1 / T ^ 2 + 1 / T := by
  refine (sum_reindex_le M σ hσ hinj (fun k => if T ≤ (k : ℝ) + ψ then 1 / ((k : ℝ) + ψ) ^ 2
    else 0) (fun k => by split_ifs <;> positivity)).trans ?_
  rw [← Finset.sum_filter]
  exact tail_sum_le T ψ hT hψ M

/-- The off-grid tail: `∑_{r<M, ‖(z-r)/M‖ ≥ τ} ‖(z-r)/M‖⁻² ≤ 2 M² ((τM)⁻² + (τM)⁻¹)`. -/
lemma tail_grid (M : ℕ) (hM : 0 < M) (z τ : ℝ) (hτ : 0 < τ) :
    ∑ r ∈ (Finset.range M).filter (fun r : ℕ => τ ≤ dZ ((z - r) / M)), 1 / dZ ((z - r) / M) ^ 2 ≤
      2 * (M : ℝ) ^ 2 * (1 / (τ * M) ^ 2 + 1 / (τ * M)) := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  set φ := Int.fract z
  have hφ0 := Int.fract_nonneg z
  have hφ1 := Int.fract_lt_one z
  set T := τ * M
  have hT : 0 < T := by positivity
  set σ1 : ℕ → ℕ := gres M z
  set σ2 : ℕ → ℕ := fun r => M - 1 - gres M z r
  have hσ1 : ∀ r < M, σ1 r < M := fun r _ => gres_lt M hM z r
  have hσ2 : ∀ r < M, σ2 r < M := fun r _ => by simp only [σ2]; omega
  have hinj1 : Set.InjOn σ1 (Finset.range M : Set ℕ) := gres_injOn M hM z
  have hinj2 : Set.InjOn σ2 (Finset.range M : Set ℕ) := by
    intro r hr r' hr' h
    simp only [σ2] at h
    have a1 := gres_lt M hM z r
    have a2 := gres_lt M hM z r'
    exact hinj1 hr hr' (by simp only [σ1]; omega)
  -- pointwise
  have hpt : ∀ r ∈ Finset.range M, (if τ ≤ dZ ((z - r) / M) then 1 / dZ ((z - r) / M) ^ 2 else 0) ≤
      (M : ℝ) ^ 2 * (if T ≤ (σ1 r : ℝ) + φ then 1 / ((σ1 r : ℝ) + φ) ^ 2 else 0) +
      (M : ℝ) ^ 2 * (if T ≤ (σ2 r : ℝ) + (1 - φ) then 1 / ((σ2 r : ℝ) + (1 - φ)) ^ 2 else 0) := by
    intro r _
    have hf := fract_grid M hM z r
    have hg := gres_lt M hM z r
    have hσ2c : ((σ2 r : ℕ) : ℝ) = (M : ℝ) - 1 - (gres M z r : ℝ) := by
      simp only [σ2]; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
    have h1f : 1 - Int.fract ((z - r) / M) = ((σ2 r : ℝ) + (1 - φ)) / M := by
      rw [hf, hσ2c]; field_simp; ring
    have n1 : 0 ≤ (if T ≤ (σ1 r : ℝ) + φ then 1 / ((σ1 r : ℝ) + φ) ^ 2 else 0) := by
      split_ifs <;> positivity
    have n2 : 0 ≤ (if T ≤ (σ2 r : ℝ) + (1 - φ) then 1 / ((σ2 r : ℝ) + (1 - φ)) ^ 2 else 0) := by
      split_ifs <;> positivity
    have hM2 : (0 : ℝ) ≤ (M : ℝ) ^ 2 := by positivity
    by_cases hd : τ ≤ dZ ((z - r) / M)
    · rw [if_pos hd]
      rw [dZ_eq_min] at hd
      have hA : τ ≤ Int.fract ((z - r) / M) := le_trans hd (min_le_left _ _)
      have hB : τ ≤ 1 - Int.fract ((z - r) / M) := le_trans hd (min_le_right _ _)
      have hfpos : 0 < Int.fract ((z - r) / M) := lt_of_lt_of_le hτ hA
      have hgpos : 0 < 1 - Int.fract ((z - r) / M) := lt_of_lt_of_le hτ hB
      have hA' : T ≤ (σ1 r : ℝ) + φ := by
        have h := hA; rw [hf, le_div_iff₀ hMr] at h; simp only [T, σ1, φ]; linarith
      have hB' : T ≤ (σ2 r : ℝ) + (1 - φ) := by
        have h := hB; rw [h1f, le_div_iff₀ hMr] at h; simp only [T]; linarith
      rw [if_pos hA', if_pos hB', dZ_eq_min]
      have key : 1 / min (Int.fract ((z - r) / M)) (1 - Int.fract ((z - r) / M)) ^ 2 ≤
          1 / Int.fract ((z - r) / M) ^ 2 + 1 / (1 - Int.fract ((z - r) / M)) ^ 2 := by
        rcases min_cases (Int.fract ((z - r) / M)) (1 - Int.fract ((z - r) / M)) with
          ⟨hm, _⟩ | ⟨hm, _⟩
        · rw [hm]; have : 0 ≤ 1 / (1 - Int.fract ((z - r) / M)) ^ 2 := by positivity
          linarith
        · rw [hm]; have : 0 ≤ 1 / Int.fract ((z - r) / M) ^ 2 := by positivity
          linarith
      refine key.trans (le_of_eq ?_)
      have hp1 : 0 < (σ1 r : ℝ) + φ := lt_of_lt_of_le hT hA'
      have hp2 : 0 < (σ2 r : ℝ) + (1 - φ) := lt_of_lt_of_le hT hB'
      rw [h1f, hf]
      simp only [σ1, φ] at hp1 ⊢
      field_simp
    · rw [if_neg hd]
      nlinarith [mul_nonneg hM2 n1, mul_nonneg hM2 n2]
  rw [Finset.sum_filter]
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have t1 := tail_ite_le M σ1 hσ1 hinj1 T φ hT hφ0
  have t2 := tail_ite_le M σ2 hσ2 hinj2 T (1 - φ) hT (by linarith)
  have hM2 : (0 : ℝ) ≤ (M : ℝ) ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left t1 hM2, mul_le_mul_of_nonneg_left t2 hM2]

/-! ## The off-diagonal terms -/

lemma dZ_neg (y : ℝ) : dZ (-y) = dZ y := by
  rw [dZ_eq_min, dZ_eq_min]
  by_cases h : Int.fract y = 0
  · rw [Int.fract_neg_eq_zero.mpr h, h]
  · rw [Int.fract_neg h, min_comm]; ring_nf

/-- Distinct values in `[1, M]` have reciprocal sum at most `1 + log M`. -/
lemma inj_harm (s : Finset ℕ) (f : ℕ → ℕ) (M : ℕ) (hf : ∀ x ∈ s, 1 ≤ f x ∧ f x ≤ M)
    (hinj : Set.InjOn f (s : Set ℕ)) : ∑ x ∈ s, 1 / (f x : ℝ) ≤ 1 + Real.log M := by
  have hH := harmonic_le_one_add_log M
  simp_rw [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at hH
  refine le_trans ?_ hH
  rw [← Finset.sum_image (f := fun v : ℕ => 1 / (v : ℝ)) hinj]
  simp only [one_div]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro v hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_Icc.mpr (hf x hx)
  · intro _ _ _; positivity

lemma gres_nat (M j j' : ℕ) : gres M (j : ℝ) j' = Int.toNat (((j : ℤ) - j') % (M : ℤ)) := by
  unfold gres; rw [Int.floor_natCast]

/-- One row of the off-diagonal terms. -/
lemma offdiag_row (M : ℕ) (hM : 0 < M) (j : ℕ) (hj : j < M) :
    ∑ j' ∈ (Finset.range M).erase j, 1 / (2 * dZ (((j : ℝ) - j') / M)) ≤
      (M : ℝ) * (1 + Real.log M) := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  set ρ : ℕ → ℕ := gres M (j : ℝ)
  have hρlt : ∀ j', ρ j' < M := fun j' => gres_lt M hM _ j'
  have hρ0 : ∀ j' ∈ (Finset.range M).erase j, 1 ≤ ρ j' := by
    intro j' hj'
    obtain ⟨hne, hj'M⟩ := Finset.mem_erase.mp hj'
    by_contra h0
    have h0' : ρ j' = 0 := by omega
    have hjj : ρ j = 0 := by
      simp only [ρ, gres_nat, sub_self, Int.zero_emod, Int.toNat_zero]
    exact hne (gres_injOn M hM (j : ℝ) (Finset.mem_coe.mpr hj'M)
      (Finset.mem_coe.mpr (Finset.mem_range.mpr hj)) (by simp only [ρ] at h0' hjj; omega))
  have hfr : ∀ j' : ℕ, Int.fract (((j : ℝ) - j') / M) = (ρ j' : ℝ) / M := by
    intro j'
    rw [fract_grid M hM (j : ℝ) j', Int.fract_natCast, add_zero]
  have hpt : ∀ j' ∈ (Finset.range M).erase j, 1 / (2 * dZ (((j : ℝ) - j') / M)) ≤
      (M : ℝ) / 2 * (1 / (ρ j' : ℝ) + 1 / ((M - ρ j' : ℕ) : ℝ)) := by
    intro j' hj'
    have h1 := hρ0 j' hj'
    have h2 := hρlt j'
    have hp : (0 : ℝ) < ρ j' := by exact_mod_cast h1
    have hq : ((M - ρ j' : ℕ) : ℝ) = (M : ℝ) - ρ j' := by rw [Nat.cast_sub h2.le]
    have hq0 : (0 : ℝ) < (M : ℝ) - ρ j' := by
      have : (ρ j' : ℝ) < M := by exact_mod_cast h2
      linarith
    rw [hq, dZ_eq_min, hfr]
    have hA : 0 < (ρ j' : ℝ) / M := by positivity
    have hB : 0 < 1 - (ρ j' : ℝ) / M := by rw [sub_pos, div_lt_one hMr]; exact_mod_cast h2
    have key : 1 / min ((ρ j' : ℝ) / M) (1 - (ρ j' : ℝ) / M) ≤
        1 / ((ρ j' : ℝ) / M) + 1 / (1 - (ρ j' : ℝ) / M) := by
      rcases min_cases ((ρ j' : ℝ) / M) (1 - (ρ j' : ℝ) / M) with ⟨hm, _⟩ | ⟨hm, _⟩
      · rw [hm]; have : 0 ≤ 1 / (1 - (ρ j' : ℝ) / M) := by positivity
        linarith
      · rw [hm]; have : 0 ≤ 1 / ((ρ j' : ℝ) / M) := by positivity
        linarith
    have e1 : 1 / ((ρ j' : ℝ) / M) = (M : ℝ) / ρ j' := by field_simp
    have e2 : 1 / (1 - (ρ j' : ℝ) / M) = (M : ℝ) / ((M : ℝ) - ρ j') := by
      field_simp
    have hmpos : 0 < min ((ρ j' : ℝ) / M) (1 - (ρ j' : ℝ) / M) := lt_min hA hB
    calc 1 / (2 * min ((ρ j' : ℝ) / M) (1 - (ρ j' : ℝ) / M))
        = 1 / 2 * (1 / min ((ρ j' : ℝ) / M) (1 - (ρ j' : ℝ) / M)) :=
          (one_div_mul_one_div 2 _).symm
      _ ≤ 1 / 2 * ((M : ℝ) / ρ j' + (M : ℝ) / ((M : ℝ) - ρ j')) := by
          have k2 := key; rw [e1, e2] at k2; linarith
      _ = _ := by ring
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  have hinj1 : Set.InjOn ρ (((Finset.range M).erase j : Finset ℕ) : Set ℕ) := fun a ha b hb h =>
    gres_injOn M hM (j : ℝ) (Finset.mem_coe.mpr (Finset.mem_of_mem_erase ha))
      (Finset.mem_coe.mpr (Finset.mem_of_mem_erase hb)) h
  have hs1 := inj_harm ((Finset.range M).erase j) ρ M
    (fun x hx => ⟨hρ0 x hx, (hρlt x).le⟩) hinj1
  have hs2 := inj_harm ((Finset.range M).erase j) (fun x => M - ρ x) M
    (fun x hx => ⟨by have := hρlt x; omega, by omega⟩)
    (fun a ha b hb h => by
      have h1 := hρlt a; have h2 := hρlt b
      exact hinj1 ha hb (by simp only at h; omega))
  have hlog : 0 ≤ Real.log M := Real.log_natCast_nonneg M
  have : (M : ℝ) / 2 * (∑ x ∈ (Finset.range M).erase j, 1 / (ρ x : ℝ) +
      ∑ x ∈ (Finset.range M).erase j, 1 / ((M - ρ x : ℕ) : ℝ)) ≤
      (M : ℝ) / 2 * (2 * (1 + Real.log M)) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith
  linarith

/-! ## The majorant and the arc bound -/

/-- `S(d) = ∑_{a ∈ C} ϖ(a) e(d θ_a)`. -/
noncomputable def Ssum (C : Finset ℕ) (ϖ θ : ℕ → ℝ) (d : ℤ) : ℂ :=
  ∑ a ∈ C, (ϖ a : ℂ) * eC ((d : ℝ) * θ a)

lemma reorder4 (f : ℕ → ℕ → ℕ → ℕ → ℂ) (A R J : Finset ℕ) :
    ∑ a ∈ A, ∑ r ∈ R, ∑ j ∈ J, ∑ j' ∈ J, f a r j j' =
      ∑ j ∈ J, ∑ j' ∈ J, ∑ r ∈ R, ∑ a ∈ A, f a r j j' := by
  calc _ = ∑ r ∈ R, ∑ a ∈ A, ∑ j ∈ J, ∑ j' ∈ J, f a r j j' := Finset.sum_comm
    _ = ∑ r ∈ R, ∑ j ∈ J, ∑ j' ∈ J, ∑ a ∈ A, f a r j j' := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ j ∈ J, ∑ r ∈ R, ∑ j' ∈ J, ∑ a ∈ A, f a r j j' := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun j _ => Finset.sum_comm

lemma gsum_expand (C : Finset ℕ) (ϖ θ : ℕ → ℝ) (M n : ℕ) (σ : ℝ) :
    ((∑ a ∈ C, ϖ a * ∑ r ∈ Finset.range n, ‖fejS M (θ a - σ - (r : ℝ) / M)‖ ^ 2 : ℝ) : ℂ) =
      ∑ j ∈ Finset.range M, ∑ j' ∈ Finset.range M,
        (∑ r ∈ Finset.range n, eC ((((j : ℤ) - j' : ℤ) : ℝ) * (-(σ + (r : ℝ) / M)))) *
          Ssum C ϖ θ ((j : ℤ) - j') := by
  rw [Complex.ofReal_sum]
  simp only [Complex.ofReal_mul, Complex.ofReal_sum, fejS_sq, Finset.mul_sum]
  rw [reorder4]
  unfold Ssum
  simp only [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun r _ => ?_
  rw [mul_left_comm (eC _), ← eC_add]
  congr 2; ring

/-- **The arc bound (general form of Lemma A.13).** -/
theorem arc_mass (C : Finset ℕ) (ϖ θ : ℕ → ℝ) (hϖ : ∀ a ∈ C, 0 ≤ ϖ a) (M : ℕ) (hM : 0 < M)
    (δS : ℝ) (hδS : 0 ≤ δS)
    (hS : ∀ d : ℤ, d ≠ 0 → |d| < M → ‖Ssum C ϖ θ d‖ ≤ δS)
    (c lam τ : ℝ) (hlam : 0 ≤ lam) (hτ : 0 < τ) :
    ∑ a ∈ C.filter (fun a => Int.fract (θ a - c) ≤ lam), ϖ a ≤
      (lam + 2 * τ + 1 / M) * ∑ a ∈ C, ϖ a +
        1 / 2 * (1 / (τ * M) ^ 2 + 1 / (τ * M)) * ∑ a ∈ C, ϖ a + (1 + Real.log M) * δS := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  set W := ∑ a ∈ C, ϖ a
  have hW : 0 ≤ W := Finset.sum_nonneg hϖ
  set ε := 1 / 2 * (1 / (τ * M) ^ 2 + 1 / (τ * M))
  have hε : 0 ≤ ε := by positivity
  have hlog : 0 ≤ (1 + Real.log M) * δS := mul_nonneg (by linarith [Real.log_natCast_nonneg M]) hδS
  have hfilt : ∑ a ∈ C.filter (fun a => Int.fract (θ a - c) ≤ lam), ϖ a ≤ W :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun a ha _ => hϖ a ha
  set n := ⌈(M : ℝ) * (lam + 2 * τ)⌉₊
  by_cases hnM : M < n
  · -- the arc is essentially the whole circle
    have h1 : (M : ℝ) < (M : ℝ) * (lam + 2 * τ) := Nat.lt_ceil.mp hnM
    have h2 : 1 < lam + 2 * τ := by
      by_contra h; push Not at h; nlinarith
    have h3 : W ≤ (lam + 2 * τ + 1 / M) * W := by
      have : (0 : ℝ) ≤ 1 / M := by positivity
      nlinarith
    nlinarith [mul_nonneg hε hW]
  push Not at hnM
  set σ := c - τ
  set G : ℝ → ℝ := fun x => 1 / M * ∑ r ∈ Finset.range n, fej M (x - σ - (r : ℝ) / M)
  have hG0 : ∀ x, 0 ≤ G x := fun x =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun r _ => fej_nonneg M _)
  -- (ii) `G ≥ 1 - ε` on the arc
  have hGlow : ∀ a ∈ C.filter (fun a => Int.fract (θ a - c) ≤ lam), 1 - ε ≤ G (θ a) := by
    intro a ha
    set x := θ a
    have hu := (Finset.mem_filter.mp ha).2
    have hu0 := Int.fract_nonneg (x - c)
    have htot := fej_total M hM (x - σ)
    rw [← Finset.sum_range_add_sum_Ico _ hnM] at htot
    have hC : ∀ r ∈ Finset.Ico n M, τ ≤ dZ (x - σ - (r : ℝ) / M) := by
      intro r hr
      obtain ⟨hnr, hrM⟩ := Finset.mem_Ico.mp hr
      have hr1 : (lam + 2 * τ) ≤ (r : ℝ) / M := by
        rw [le_div_iff₀ hMr]
        have := Nat.le_ceil ((M : ℝ) * (lam + 2 * τ))
        have : (n : ℝ) ≤ r := by exact_mod_cast hnr
        nlinarith
      have hr2 : (r : ℝ) / M < 1 := by
        rw [div_lt_one hMr]; exact_mod_cast hrM
      set u := Int.fract (x - c)
      set w := u + τ - (r : ℝ) / M
      have hfr : Int.fract (x - σ - (r : ℝ) / M) = w + 1 := by
        rw [Int.fract_eq_iff]
        refine ⟨by simp only [w]; linarith, by simp only [w]; linarith, ⌊x - c⌋ - 1, ?_⟩
        have := Int.floor_add_fract (x - c)
        simp only [w, u, σ]; push_cast; linarith
      rw [dZ_eq_min, hfr]
      apply le_min
      · simp only [w]; linarith
      · simp only [w]; linarith
    have htail : ∑ r ∈ Finset.Ico n M, fej M (x - σ - (r : ℝ) / M) ≤ (M : ℝ) / 2 *
        (1 / (τ * M) ^ 2 + 1 / (τ * M)) := by
      set z := (M : ℝ) * (x - σ)
      have hy : ∀ r : ℕ, x - σ - (r : ℝ) / M = (z - r) / M := by
        intro r; simp only [z]; field_simp
      calc ∑ r ∈ Finset.Ico n M, fej M (x - σ - (r : ℝ) / M)
          ≤ ∑ r ∈ Finset.Ico n M, 1 / (4 * M * dZ ((z - r) / M) ^ 2) := by
            refine Finset.sum_le_sum fun r hr => ?_
            have := hC r hr
            rw [hy] at this ⊢
            exact fej_le M hM _ (lt_of_lt_of_le hτ this)
        _ ≤ ∑ r ∈ (Finset.range M).filter (fun r : ℕ => τ ≤ dZ ((z - r) / M)),
              1 / (4 * M * dZ ((z - r) / M) ^ 2) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro r hr
              refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Finset.mem_Ico.mp hr).2, ?_⟩
              have := hC r hr; rwa [hy] at this
            · intro _ _ _; positivity
        _ = 1 / (4 * M) * ∑ r ∈ (Finset.range M).filter (fun r : ℕ => τ ≤ dZ ((z - r) / M)),
              1 / dZ ((z - r) / M) ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [one_div_mul_one_div, mul_assoc]
        _ ≤ 1 / (4 * M) * (2 * (M : ℝ) ^ 2 * (1 / (τ * M) ^ 2 + 1 / (τ * M))) :=
            mul_le_mul_of_nonneg_left (tail_grid M hM z τ hτ) (by positivity)
        _ = _ := by field_simp; ring
    simp only [G, x]
    rw [show ∑ r ∈ Finset.range n, fej M (θ a - σ - (r : ℝ) / M) =
      (M : ℝ) - ∑ r ∈ Finset.Ico n M, fej M (θ a - σ - (r : ℝ) / M) by linarith]
    rw [mul_sub, one_div_mul_cancel hMr.ne']
    have : 1 / (M : ℝ) * ∑ r ∈ Finset.Ico n M, fej M (θ a - σ - (r : ℝ) / M) ≤ ε := by
      calc _ ≤ 1 / (M : ℝ) * ((M : ℝ) / 2 * (1 / (τ * M) ^ 2 + 1 / (τ * M))) :=
            mul_le_mul_of_nonneg_left htail (by positivity)
        _ = ε := by simp only [ε]; field_simp
    linarith
  -- (iii) the Fourier side
  have hGsum : ∑ a ∈ C, ϖ a * G (θ a) ≤ (n : ℝ) / M * W + (1 + Real.log M) * δS := by
    set v : ℝ := ∑ a ∈ C, ϖ a * ∑ r ∈ Finset.range n, ‖fejS M (θ a - σ - (r : ℝ) / M)‖ ^ 2
    have hv : ∑ a ∈ C, ϖ a * G (θ a) = v / (M : ℝ) ^ 2 := by
      simp only [G, v, fej, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun r _ => ?_
      field_simp
    have hZ := gsum_expand C ϖ θ M n σ
    have hvZ : v ≤ ‖((v : ℝ) : ℂ)‖ := by rw [Complex.norm_real]; exact le_abs_self v
    rw [show ((v : ℝ) : ℂ) = _ from hZ] at hvZ
    have hrow : ∀ j ∈ Finset.range M, ∑ j' ∈ Finset.range M,
        ‖(∑ r ∈ Finset.range n, eC ((((j : ℤ) - j' : ℤ) : ℝ) * (-(σ + (r : ℝ) / M)))) *
          Ssum C ϖ θ ((j : ℤ) - j')‖ ≤ n * W + δS * ((M : ℝ) * (1 + Real.log M)) := by
      intro j hj
      rw [← Finset.add_sum_erase _ _ hj]
      have hdiag : ‖(∑ r ∈ Finset.range n, eC ((((j : ℤ) - j : ℤ) : ℝ) * (-(σ + (r : ℝ) / M)))) *
          Ssum C ϖ θ ((j : ℤ) - j)‖ = n * W := by
        simp only [sub_self, Int.cast_zero, zero_mul, eC_zero, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul, mul_one, Ssum]
        rw [norm_mul, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hW]
        simp
      rw [hdiag]
      have hoff : ∀ j' ∈ (Finset.range M).erase j,
          ‖(∑ r ∈ Finset.range n, eC ((((j : ℤ) - j' : ℤ) : ℝ) * (-(σ + (r : ℝ) / M)))) *
            Ssum C ϖ θ ((j : ℤ) - j')‖ ≤ δS * (1 / (2 * dZ (((j : ℝ) - j') / M))) := by
        intro j' hj'
        obtain ⟨hne, hj'M⟩ := Finset.mem_erase.mp hj'
        have hjM := Finset.mem_range.mp hj
        have hj'M' := Finset.mem_range.mp hj'M
        have hd0 : ((j : ℤ) - j') ≠ 0 := by omega
        have hdM : |((j : ℤ) - j')| < M := by rw [abs_lt]; constructor <;> omega
        have hpos := dZ_pos_of_ratio M _ hd0 hdM
        have hcast : (((j : ℤ) - j' : ℤ) : ℝ) / M = ((j : ℝ) - j') / M := by push_cast; ring
        rw [hcast] at hpos
        have hX : ‖∑ r ∈ Finset.range n, eC ((((j : ℤ) - j' : ℤ) : ℝ) * (-(σ + (r : ℝ) / M)))‖ ≤
            1 / (2 * dZ (((j : ℝ) - j') / M)) := by
          have e1 : ∀ r : ℕ, eC ((((j : ℤ) - j' : ℤ) : ℝ) * (-(σ + (r : ℝ) / M))) =
              eC (-((((j : ℤ) - j' : ℤ) : ℝ) * σ)) * eC ((r : ℝ) * (-(((j : ℝ) - j') / M))) := by
            intro r; rw [← eC_add]; congr 1; push_cast; ring
          simp only [e1]
          rw [← Finset.mul_sum, norm_mul, norm_eC, one_mul]
          have := geom_bound n (-(((j : ℝ) - j') / M)) (by rw [dZ_neg]; exact hpos)
          rwa [dZ_neg] at this
        rw [norm_mul]
        calc _ ≤ 1 / (2 * dZ (((j : ℝ) - j') / M)) * δS :=
              mul_le_mul hX (hS _ hd0 hdM) (norm_nonneg _) (by positivity)
          _ = _ := mul_comm _ _
      have hsum := Finset.sum_le_sum hoff
      rw [← Finset.mul_sum] at hsum
      have hr := offdiag_row M hM j (Finset.mem_range.mp hj)
      have : δS * ∑ j' ∈ (Finset.range M).erase j, 1 / (2 * dZ (((j : ℝ) - j') / M)) ≤
          δS * ((M : ℝ) * (1 + Real.log M)) := mul_le_mul_of_nonneg_left hr hδS
      linarith
    have hZb : ‖∑ j ∈ Finset.range M, ∑ j' ∈ Finset.range M,
        (∑ r ∈ Finset.range n, eC ((((j : ℤ) - j' : ℤ) : ℝ) * (-(σ + (r : ℝ) / M)))) *
          Ssum C ϖ θ ((j : ℤ) - j')‖ ≤ M * (n * W + δS * ((M : ℝ) * (1 + Real.log M))) := by
      refine (norm_sum_le _ _).trans ?_
      calc _ ≤ ∑ j ∈ Finset.range M, (n * W + δS * ((M : ℝ) * (1 + Real.log M))) :=
            Finset.sum_le_sum fun j hj => (norm_sum_le _ _).trans (hrow j hj)
        _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hvb : v ≤ M * (n * W + δS * ((M : ℝ) * (1 + Real.log M))) := hvZ.trans hZb
    rw [hv, div_le_iff₀ (by positivity)]
    calc v ≤ M * (n * W + δS * ((M : ℝ) * (1 + Real.log M))) := hvb
      _ = ((n : ℝ) / M * W + (1 + Real.log M) * δS) * (M : ℝ) ^ 2 := by field_simp
  -- conclusion
  have hn1 : (n : ℝ) / M ≤ lam + 2 * τ + 1 / M := by
    rw [div_le_iff₀ hMr]
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (M : ℝ) * (lam + 2 * τ) by positivity)
    have : (lam + 2 * τ + 1 / M) * M = (M : ℝ) * (lam + 2 * τ) + 1 := by field_simp
    linarith
  calc ∑ a ∈ C.filter (fun a => Int.fract (θ a - c) ≤ lam), ϖ a
      ≤ ∑ a ∈ C.filter (fun a => Int.fract (θ a - c) ≤ lam), ϖ a * (G (θ a) + ε) := by
        refine Finset.sum_le_sum fun a ha => ?_
        have h1 := hGlow a ha
        have h2 := hϖ a (Finset.mem_filter.mp ha).1
        nlinarith
    _ ≤ ∑ a ∈ C, ϖ a * (G (θ a) + ε) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro a ha _
        exact mul_nonneg (hϖ a ha) (add_nonneg (hG0 _) hε)
    _ = ∑ a ∈ C, ϖ a * G (θ a) + ε * W := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        ring
    _ ≤ (n : ℝ) / M * W + (1 + Real.log M) * δS + ε * W := by linarith
    _ ≤ (lam + 2 * τ + 1 / M) * W + ε * W + (1 + Real.log M) * δS := by
        nlinarith [mul_le_mul_of_nonneg_right hn1 hW]

lemma norm_Ssum_neg (C : Finset ℕ) (ϖ θ : ℕ → ℝ) (d : ℤ) :
    ‖Ssum C ϖ θ (-d)‖ = ‖Ssum C ϖ θ d‖ := by
  have : Ssum C ϖ θ (-d) = (starRingEnd ℂ) (Ssum C ϖ θ d) := by
    unfold Ssum
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul, Complex.conj_ofReal, conj_eC]
    congr 2; push_cast; ring
  rw [this, Complex.norm_conj]

/-- **Lemma A.13 (from the third test to arcs).**  Let `ϖ ≥ 0` on a finite set `C` with
`ϖ(C) ≤ 1`, and suppose `|∑_{a ∈ C} ϖ(a) e(l θ_a)| ≤ 2 L^(-2K₀)` for all integers
`1 ≤ l ≤ L^(2K₀)`.  If `L^(K₀) ≥ 100` and `20 (1 + log L^(2K₀)) ≤ L^(K₀)` (which hold for all
large `N`), then for every arc `V = c + [0, λ]` (mod 1) with `0 ≤ λ`,
`∑_{θ_a ∈ V} ϖ(a) ≤ λ ϖ(C) + 3 L^(-K₀)`. -/
theorem lemmaA13 (C : Finset ℕ) (ϖ θ : ℕ → ℝ) (hϖ : ∀ a ∈ C, 0 ≤ ϖ a)
    (hW1 : ∑ a ∈ C, ϖ a ≤ 1) (L K₀ : ℝ) (hL : 0 < L) (hK₀ : 0 < K₀)
    (hX : 100 ≤ L ^ K₀) (hlog : 20 * (1 + Real.log (L ^ (2 * K₀))) ≤ L ^ K₀)
    (htest : ∀ l : ℕ, 1 ≤ l → (l : ℝ) ≤ L ^ (2 * K₀) →
      ‖∑ a ∈ C, (ϖ a : ℂ) * eC ((l : ℝ) * θ a)‖ ≤ 2 * L ^ (-(2 * K₀)))
    (c lam : ℝ) (hlam : 0 ≤ lam) :
    ∑ a ∈ C.filter (fun a => Int.fract (θ a - c) ≤ lam), ϖ a ≤
      lam * ∑ a ∈ C, ϖ a + 3 * L ^ (-K₀) := by
  set X := L ^ K₀
  have hXpos : 0 < X := by linarith
  have hX2 : L ^ (2 * K₀) = X ^ 2 := by
    rw [mul_comm, Real.rpow_mul hL.le, Real.rpow_two]
  have hXneg : L ^ (-K₀) = 1 / X := by rw [Real.rpow_neg hL.le, one_div]
  have hX2neg : L ^ (-(2 * K₀)) = 1 / X ^ 2 := by
    rw [Real.rpow_neg hL.le, hX2, one_div]
  set M := ⌊X ^ 2⌋₊
  have hMlo : X ^ 2 - 1 ≤ (M : ℝ) := by
    have := Nat.lt_floor_add_one (X ^ 2); linarith
  have hMhi : (M : ℝ) ≤ X ^ 2 := Nat.floor_le (by positivity)
  have hMposR : 0 < (M : ℝ) := by nlinarith
  have hM : 0 < M := by exact_mod_cast hMposR
  set W := ∑ a ∈ C, ϖ a
  have hW : 0 ≤ W := Finset.sum_nonneg hϖ
  set τ := 1 / X
  have hτ : 0 < τ := by positivity
  set δS := 2 * (1 / X ^ 2)
  have hδS : 0 ≤ δS := by positivity
  have hS : ∀ d : ℤ, d ≠ 0 → |d| < M → ‖Ssum C ϖ θ d‖ ≤ δS := by
    intro d hd hdM
    have key : ∀ l : ℕ, 1 ≤ l → l < M → ‖Ssum C ϖ θ l‖ ≤ δS := by
      intro l hl hlM
      have hlR : (l : ℝ) ≤ L ^ (2 * K₀) := by
        rw [hX2]; have : (l : ℝ) < M := by exact_mod_cast hlM
        linarith
      have := htest l hl hlR
      rw [hX2neg] at this
      unfold Ssum; push_cast; exact this
    rcases lt_or_gt_of_ne hd with hneg | hpos
    · have h1 : (-d).toNat = -d := Int.toNat_of_nonneg (by omega)
      have := key (-d).toNat (by omega) (by rw [abs_of_neg hneg] at hdM; omega)
      rw [← norm_Ssum_neg]
      rwa [h1] at this
    · have h1 : (d.toNat : ℤ) = d := Int.toNat_of_nonneg hpos.le
      have := key d.toNat (by omega) (by rw [abs_of_pos hpos] at hdM; omega)
      rwa [h1] at this
  have hmain := arc_mass C ϖ θ hϖ M hM δS hδS hS c lam τ hlam hτ
  refine hmain.trans ?_
  rw [hXneg]
  -- numerical bounds
  have hτM : 99 / 100 * X ≤ τ * M := by
    have : τ * M = M / X := by simp only [τ]; field_simp
    rw [this, le_div_iff₀ hXpos]
    nlinarith
  have hτMpos : 0 < τ * M := by nlinarith
  have hinv : 1 / (τ * M) ≤ 1 / (99 / 100 * X) := one_div_le_one_div_of_le (by positivity) hτM
  have hinv' : 1 / (99 / 100 * X) ≤ 1 / 99 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hinv2 : 1 / (τ * M) ^ 2 ≤ 1 / (99 / 100 * X) * (1 / 99) := by
    rw [show 1 / (τ * M) ^ 2 = 1 / (τ * M) * (1 / (τ * M)) by ring]
    have h0 : 0 ≤ 1 / (τ * M) := by positivity
    calc 1 / (τ * M) * (1 / (τ * M)) ≤ 1 / (99 / 100 * X) * (1 / (99 / 100 * X)) :=
          mul_le_mul hinv hinv h0 (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hinv' (by positivity)
  have hε : 1 / 2 * (1 / (τ * M) ^ 2 + 1 / (τ * M)) ≤ 52 / 100 * (1 / X) := by
    have e : 1 / (99 / 100 * X) = 100 / 99 * (1 / X) := by field_simp
    rw [e] at hinv hinv2
    have h1X : 0 < 1 / X := by positivity
    nlinarith
  have h1M : 1 / (M : ℝ) ≤ 2 / 100 * (1 / X) := by
    rw [div_le_iff₀ hMposR]
    have : 2 / 100 * (1 / X) * (M : ℝ) ≥ 2 / 100 * (1 / X) * (X ^ 2 - 1) :=
      mul_le_mul_of_nonneg_left hMlo (by positivity)
    have e : 2 / 100 * (1 / X) * (X ^ 2 - 1) = 2 / 100 * X - 2 / 100 * (1 / X) := by
      field_simp
    have h1X : 1 / X ≤ 1 / 100 := by
      rw [div_le_div_iff₀ hXpos (by norm_num)]; linarith
    nlinarith
  have hlogM : (1 + Real.log M) * δS ≤ 1 / 10 * (1 / X) := by
    have hl : Real.log M ≤ Real.log (L ^ (2 * K₀)) := by
      rw [hX2]; exact Real.log_le_log hMposR hMhi
    have hl0 : 0 ≤ 1 + Real.log M := by linarith [Real.log_natCast_nonneg M]
    have h1 : (1 + Real.log M) * δS ≤ (1 + Real.log (L ^ (2 * K₀))) * δS :=
      mul_le_mul_of_nonneg_right (by linarith) hδS
    have h2 : (1 + Real.log (L ^ (2 * K₀))) ≤ X / 20 := by linarith
    have h3 : (1 + Real.log (L ^ (2 * K₀))) * δS ≤ X / 20 * δS :=
      mul_le_mul_of_nonneg_right h2 hδS
    have h4 : X / 20 * δS = 1 / 10 * (1 / X) := by simp only [δS]; field_simp; ring
    linarith
  have hsum : 2 * τ + 1 / M + 1 / 2 * (1 / (τ * M) ^ 2 + 1 / (τ * M)) ≤ 26 / 10 * (1 / X) := by
    simp only [τ] at *
    linarith
  have hcoef : 0 ≤ 2 * τ + 1 / (M : ℝ) + 1 / 2 * (1 / (τ * M) ^ 2 + 1 / (τ * M)) := by positivity
  have hX1 : 0 < 1 / X := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hW1 hcoef]

end KcSec10.Cells
