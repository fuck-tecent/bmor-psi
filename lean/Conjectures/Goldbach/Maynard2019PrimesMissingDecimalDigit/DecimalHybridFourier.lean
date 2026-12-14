import Conjectures.Goldbach.Maynard2019PrimesMissingDecimalDigit.DecimalMarkovCert4
import Conjectures.Goldbach.Maynard2019PrimesMissingDecimalDigit.DecimalTypeI

/-!
# Hybrid Fourier Estimates and Type I Level `50/77` (Maynard 2019, Section 8 & Lemmas 10.5-10.6)

Upgrades the well-spaced and Farey Fourier sums of `F10 a₀ k` using the certified
Markov L1 bound `l1_bound_F10_grid` (exponent `27/77`), establishing:
- `sum_F10_well_spaced_sharp`: `1 / 10^k`-separated points bound `≤ 2 * (4 + 3k) * (10^k)^(27/77)`.
- `sum_F10_well_spaced_any_sep`: arbitrary `δ`-separated points bound via 4-class binning.
- `lemma_10_5_single_q` and `lemma_10_5_farey`: Maynard Lemmas 8.1 and 10.5.
- `typeI_unweighted_error_50_over_77`: Maynard Proposition 7.1 (unweighted Type I up to
  `Q ≤ (10^k)^(50/77) / (k + 1)^(2*A + 6)`).
-/

namespace Maynard2019PrimesMissingDecimalDigit

open scoped BigOperators

section SharpWellSpaced

/-- Sharp well-spaced L1 bound for `F10 a₀ k` on any set of points separated by at least
`1 / 10^k` mod 1, using the certified Markov L1 bound `l1_bound_F10_grid` (exponent `27/77`). -/
theorem sum_F10_well_spaced_sharp {ι : Type*} [DecidableEq ι] {a₀ : ℕ} (ha₀ : a₀ < 10) (k : ℕ)
    (S : Finset ι) (x : ι → ℝ)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 / (10 : ℝ) ^ k ≤ distInt (x i - x j)) :
    ∑ i ∈ S, F10 a₀ k (x i) ≤
      2 * (4 + 3 * (k : ℝ)) * ((10 ^ k : ℕ) : ℝ) ^ ((27 : ℝ) / 77) := by
  have hNpos : (0 : ℝ) < (10 : ℝ) ^ k := by positivity
  have h9pos : (0 : ℝ) < (9 : ℝ) ^ k := by positivity
  have hpt : ∀ i ∈ S,
      F10 a₀ k (x i) ≤
        (1 / (10 : ℝ) ^ k) * ∑ h ∈ Finset.range (10 ^ k),
          ‖∑ m ∈ Finset.range (10 ^ k), e ((m : ℝ) * (x i - (h : ℝ) / (10 : ℝ) ^ k))‖ *
            F10 a₀ k ((h : ℝ) / (10 : ℝ) ^ k) := by
    intro i _
    unfold F10
    rw [digitSum10_interp a₀ k (x i), norm_mul, one_div, norm_inv, Complex.norm_natCast,
        Nat.cast_pow, Nat.cast_ofNat]
    have hnorm_sum : ‖∑ h ∈ Finset.range (10 ^ k),
          (∑ m ∈ Finset.range (10 ^ k), e ((m : ℝ) * (x i - (h : ℝ) / (10 : ℝ) ^ k))) *
            digitSum10 a₀ k ((h : ℝ) / (10 : ℝ) ^ k)‖ ≤
        ∑ h ∈ Finset.range (10 ^ k),
          ‖∑ m ∈ Finset.range (10 ^ k), e ((m : ℝ) * (x i - (h : ℝ) / (10 : ℝ) ^ k))‖ *
            ‖digitSum10 a₀ k ((h : ℝ) / (10 : ℝ) ^ k)‖ := by
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun h _ => ?_)
      rw [norm_mul]
    have hdiv9 : ((10 : ℝ) ^ k)⁻¹ *
          (∑ h ∈ Finset.range (10 ^ k),
            ‖∑ m ∈ Finset.range (10 ^ k), e ((m : ℝ) * (x i - (h : ℝ) / (10 : ℝ) ^ k))‖ *
              ‖digitSum10 a₀ k ((h : ℝ) / (10 : ℝ) ^ k)‖) / (9 : ℝ) ^ k =
        (1 / (10 : ℝ) ^ k) * ∑ h ∈ Finset.range (10 ^ k),
          ‖∑ m ∈ Finset.range (10 ^ k), e ((m : ℝ) * (x i - (h : ℝ) / (10 : ℝ) ^ k))‖ *
            (‖digitSum10 a₀ k ((h : ℝ) / (10 : ℝ) ^ k)‖ / (9 : ℝ) ^ k) := by
      rw [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun h _ => by ring)
    rw [← hdiv9]
    refine div_le_div_of_nonneg_right ?_ h9pos.le
    exact mul_le_mul_of_nonneg_left hnorm_sum (by positivity)
  calc ∑ i ∈ S, F10 a₀ k (x i)
      ≤ ∑ i ∈ S, (1 / (10 : ℝ) ^ k) * ∑ h ∈ Finset.range (10 ^ k),
          ‖∑ m ∈ Finset.range (10 ^ k), e ((m : ℝ) * (x i - (h : ℝ) / (10 : ℝ) ^ k))‖ *
            F10 a₀ k ((h : ℝ) / (10 : ℝ) ^ k) := Finset.sum_le_sum hpt
    _ = (1 / (10 : ℝ) ^ k) * ∑ h ∈ Finset.range (10 ^ k),
          (∑ i ∈ S, ‖∑ m ∈ Finset.range (10 ^ k),
              e ((m : ℝ) * (x i - (h : ℝ) / (10 : ℝ) ^ k))‖) *
            F10 a₀ k ((h : ℝ) / (10 : ℝ) ^ k) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl (fun h _ => ?_)
        rw [Finset.sum_mul]
    _ ≤ (1 / (10 : ℝ) ^ k) * ∑ h ∈ Finset.range (10 ^ k),
          ((4 + 3 * (k : ℝ)) * (10 : ℝ) ^ k) * F10 a₀ k ((h : ℝ) / (10 : ℝ) ^ k) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h _ => ?_) (by positivity)
        exact mul_le_mul_of_nonneg_right
          (sum_geomSum_e_well_spaced_le k S x ((h : ℝ) / (10 : ℝ) ^ k) hsep)
          (F10_nonneg a₀ k _)
    _ = (4 + 3 * (k : ℝ)) * ∑ h ∈ Finset.range (10 ^ k),
          F10 a₀ k (0 + (h : ℝ) / ((10 ^ k : ℕ) : ℝ)) := by
        rw [← Finset.mul_sum]
        simp only [zero_add, Nat.cast_pow, Nat.cast_ofNat]
        field_simp [hNpos.ne']
    _ ≤ (4 + 3 * (k : ℝ)) * (2 * ((10 ^ k : ℕ) : ℝ) ^ ((27 : ℝ) / 77)) :=
        mul_le_mul_of_nonneg_left (l1_bound_F10_grid a₀ ha₀ k 0) (by positivity)
    _ = 2 * (4 + 3 * (k : ℝ)) * ((10 ^ k : ℕ) : ℝ) ^ ((27 : ℝ) / 77) := by ring

/-- Helper: `distInt (u - v) = distInt (Int.fract u - Int.fract v)`. -/
private lemma distInt_sub_eq_distInt_fract (u v : ℝ) :
    distInt (u - v) = distInt (Int.fract u - Int.fract v) := by
  have hdiff : (u - v) - (Int.fract u - Int.fract v) = ((⌊u⌋ - ⌊v⌋ : ℤ) : ℝ) := by
    simp only [Int.fract, Int.cast_sub]
    ring
  have hrew : u - v = (Int.fract u - Int.fract v) + ((⌊u⌋ - ⌊v⌋ : ℤ) : ℝ) := by linarith
  rw [hrew, distInt_add_int]

/-- Helper: if `0 ≤ a < 1`, `0 ≤ b < 1`, and `|a - b| ≤ 1/2`, then `distInt (a - b) = |a - b|`. -/
private lemma distInt_sub_eq_abs_of_le_half {a b : ℝ} (hab : |a - b| ≤ 1 / 2) :
    distInt (a - b) = |a - b| := by
  let m : ℤ := round (a - b)
  have hm : distInt (a - b) = |(a - b) - (m : ℝ)| := rfl
  have hle_half : |(a - b) - (m : ℝ)| ≤ 1 / 2 := abs_sub_round (a - b)
  rw [hm]
  by_cases hm0 : m = 0
  · simp [hm0]
  · have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by
      have : 1 ≤ |m| := Int.one_le_abs hm0
      exact_mod_cast this
    have htri : |(m : ℝ)| - |a - b| ≤ |(a - b) - (m : ℝ)| := by
      have h := abs_add_le ((m : ℝ) - (a - b)) (a - b)
      rw [sub_add_cancel, abs_sub_comm] at h
      linarith
    have h1 : |a - b| = 1 / 2 := by linarith
    have h2 : |(a - b) - (m : ℝ)| = 1 / 2 := by linarith
    rw [h1, h2]

/-- Helper: if `0 ≤ a, b < 1` and `δ ≤ a - b ≤ 1 - δ` (with `0 ≤ δ`), then `δ ≤ distInt (a - b)`. -/
private lemma le_distInt_of_mem_Icc {x δ : ℝ} (hlo : δ ≤ x) (hhi : x ≤ 1 - δ) :
    δ ≤ distInt x := by
  let m : ℤ := round x
  have hm : distInt x = |x - (m : ℝ)| := rfl
  rw [hm]
  by_cases hm0 : m ≤ 0
  · have hmR : (m : ℝ) ≤ 0 := by exact_mod_cast hm0
    have : δ ≤ x - (m : ℝ) := by linarith
    exact this.trans (le_abs_self _)
  · have hm1 : 1 ≤ m := by omega
    have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    have : δ ≤ (m : ℝ) - x := by linarith
    calc δ ≤ (m : ℝ) - x := this
      _ ≤ |(m : ℝ) - x| := le_abs_self _
      _ = |x - (m : ℝ)| := abs_sub_comm _ _

/-- Helper: in any interval `[lo, lo + L)`, a set of points pairwise separated by `≥ δ > 0`
has cardinality at most `⌊L / δ⌋₊ + 1`. -/
private lemma card_separated_in_interval {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (y : ι → ℝ) {lo L δ : ℝ} (hδ : 0 < δ) (hL : 0 ≤ L)
    (hmem : ∀ i ∈ S, lo ≤ y i ∧ y i < lo + L)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → δ ≤ |y i - y j|) :
    S.card ≤ Nat.floor (L / δ) + 1 := by
  by_cases hS : S = ∅
  · simp [hS]
  · set M : ℕ := Nat.floor (L / δ) + 1
    let bin : ι → ℕ := fun i => Nat.floor ((y i - lo) / δ)
    have hmaps : ∀ i ∈ S, bin i ∈ Finset.range M := by
      intro i hi
      rw [Finset.mem_range]
      have hy := hmem i hi
      have hdiv : (y i - lo) / δ < L / δ := div_lt_div_of_pos_right (by linarith) hδ
      have hfl : Nat.floor ((y i - lo) / δ) ≤ Nat.floor (L / δ) :=
        Nat.floor_mono hdiv.le
      dsimp [bin, M]
      omega
    have hinj : Set.InjOn bin S := by
      intro i hi j hj hbeq
      by_contra hne
      have hd := hsep i hi j hj hne
      have hyi := hmem i hi
      have hyj := hmem j hj
      have hi_nn : 0 ≤ (y i - lo) / δ := div_nonneg (by linarith) hδ.le
      have hj_nn : 0 ≤ (y j - lo) / δ := div_nonneg (by linarith) hδ.le
      have hbi_lo : (bin i : ℝ) ≤ (y i - lo) / δ := Nat.floor_le hi_nn
      have hbi_hi : (y i - lo) / δ < (bin i : ℝ) + 1 := Nat.lt_floor_add_one _
      have hbj_lo : (bin j : ℝ) ≤ (y j - lo) / δ := Nat.floor_le hj_nn
      have hbj_hi : (y j - lo) / δ < (bin j : ℝ) + 1 := Nat.lt_floor_add_one _
      rw [hbeq] at hbi_lo hbi_hi
      have habs : |(y i - lo) / δ - (y j - lo) / δ| < 1 := by
        rw [abs_lt]; constructor <;> linarith
      have hsub : (y i - lo) / δ - (y j - lo) / δ = (y i - y j) / δ := by ring
      rw [hsub, abs_div, abs_of_pos hδ, div_lt_one hδ] at habs
      linarith
    have hcard := Finset.card_le_card_of_injOn bin hmaps hinj
    simpa [Finset.card_range] using hcard

/-- 4-class binning lemma: for any `k ≥ 1`, any `δ > 0`, and any `δ`-separated set `S`,
`∑_{i ∈ S} F10 a₀ k (x i) ≤ 8 * (4 + 3*k) * (1 / (δ * 10^k) + 1) * (10^k)^(27/77)`. -/
theorem sum_F10_well_spaced_binned {ι : Type*} [DecidableEq ι] {a₀ : ℕ} (ha₀ : a₀ < 10)
    {k : ℕ} (hk : 1 ≤ k) {δ : ℝ} (hδ : 0 < δ)
    (S : Finset ι) (x : ι → ℝ)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → δ ≤ distInt (x i - x j)) :
    ∑ i ∈ S, F10 a₀ k (x i) ≤
      8 * (4 + 3 * (k : ℝ)) * (1 / (δ * (10 : ℝ) ^ k) + 1) *
        ((10 ^ k : ℕ) : ℝ) ^ ((27 : ℝ) / 77) := by
  classical
  set N : ℕ := 10 ^ k
  have hN10 : 10 ≤ N := le_trans (by norm_num : 10 ≤ 10 ^ 1) (Nat.pow_le_pow_right (by norm_num) hk)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hNcast : (N : ℝ) = (10 : ℝ) ^ k := by simp [N]
  let bin : ι → ℕ := fun i => Nat.floor (Int.fract (x i) * (N : ℝ))
  have hbin_lt : ∀ i, bin i < N := fun i => by
    have hlt : Int.fract (x i) * (N : ℝ) < (N : ℝ) := by
      have hf := Int.fract_lt_one (x i)
      nlinarith
    exact (Nat.floor_lt (mul_nonneg (Int.fract_nonneg _) hNpos.le)).mpr hlt
  have hbin_mem : ∀ i, (bin i : ℝ) / (N : ℝ) ≤ Int.fract (x i) ∧
      Int.fract (x i) < ((bin i : ℝ) + 1) / (N : ℝ) := fun i => by
    have hnn : 0 ≤ Int.fract (x i) * (N : ℝ) := mul_nonneg (Int.fract_nonneg _) hNpos.le
    constructor
    · rw [div_le_iff₀ hNpos]
      exact Nat.floor_le hnn
    · rw [lt_div_iff₀ hNpos]
      exact Nat.lt_floor_add_one _
  set M_bin : ℕ := Nat.floor ((1 / (N : ℝ)) / δ) + 1
  have hbin_card : ∀ b ∈ Finset.range N, (S.filter (fun i => bin i = b)).card ≤ M_bin := by
    intro b _
    refine card_separated_in_interval (lo := (b : ℝ) / (N : ℝ))
      (S.filter (fun i => bin i = b)) (fun i => Int.fract (x i))
      hδ (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ)) ?_ ?_
    · intro i hi
      rcases Finset.mem_filter.mp hi with ⟨_, hbi⟩
      have hm := hbin_mem i
      rw [hbi] at hm
      exact ⟨hm.1, by rw [add_div] at hm; exact hm.2⟩
    · intro i hi j hj hne
      rcases Finset.mem_filter.mp hi with ⟨hiS, hbi⟩
      rcases Finset.mem_filter.mp hj with ⟨hjS, hbj⟩
      have hmi := hbin_mem i; rw [hbi] at hmi
      have hmj := hbin_mem j; rw [hbj] at hmj
      have habs_le : |Int.fract (x i) - Int.fract (x j)| ≤ 1 / 2 := by
        have h1N : 1 / (N : ℝ) ≤ 1 / 2 := by
          have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 2 ≤ N by omega)
          exact one_div_le_one_div_of_le (by norm_num) this
        rw [abs_le]
        constructor <;> linarith [show ((b : ℝ) + 1) / (N : ℝ) = (b : ℝ) / (N : ℝ) + 1 / (N : ℝ) by ring]
      have hd := hsep i hiS j hjS hne
      rw [distInt_sub_eq_distInt_fract, distInt_sub_eq_abs_of_le_half habs_le] at hd
      exact hd
  -- Choose a maximizer in each nonempty bin
  set B : Finset ℕ := (Finset.range N).filter (fun b => (S.filter (fun i => bin i = b)).Nonempty)
  have hrep : ∀ b ∈ B, ∃ i ∈ S.filter (fun j => bin j = b),
      ∀ j ∈ S.filter (fun j => bin j = b), F10 a₀ k (x j) ≤ F10 a₀ k (x i) := by
    intro b hb
    have hne : (S.filter (fun j => bin j = b)).Nonempty := (Finset.mem_filter.mp hb).2
    exact Finset.exists_max_image _ (fun j => F10 a₀ k (x j)) hne
  choose rep hrep_mem hrep_max using hrep
  have hsum_le_B : ∑ i ∈ S, F10 a₀ k (x i) ≤
      (M_bin : ℝ) * ∑ b ∈ B, (if hb : b ∈ B then F10 a₀ k (x (rep b hb)) else 0) := by
    have hfib : ∑ i ∈ S, F10 a₀ k (x i) =
        ∑ b ∈ Finset.range N, ∑ i ∈ S.filter (fun i => bin i = b), F10 a₀ k (x i) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := bin)]
      intro i _
      exact Finset.mem_range.mpr (hbin_lt i)
    rw [hfib]
    have hfilt : ∑ b ∈ Finset.range N, ∑ i ∈ S.filter (fun i => bin i = b), F10 a₀ k (x i) =
        ∑ b ∈ B, ∑ i ∈ S.filter (fun i => bin i = b), F10 a₀ k (x i) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) (fun b hb hnot => ?_)
      have hemp : S.filter (fun i => bin i = b) = ∅ := by
        rw [← Finset.not_nonempty_iff_eq_empty]
        intro hne
        exact hnot (Finset.mem_filter.mpr ⟨hb, hne⟩)
      simp [hemp]
    rw [hfilt, Finset.mul_sum]
    refine Finset.sum_le_sum (fun b hb => ?_)
    simp only [hb, ↓reduceDIte]
    calc ∑ i ∈ S.filter (fun i => bin i = b), F10 a₀ k (x i)
        ≤ ∑ _i ∈ S.filter (fun i => bin i = b), F10 a₀ k (x (rep b hb)) :=
          Finset.sum_le_sum (fun i hi => hrep_max b hb i hi)
      _ = ((S.filter (fun i => bin i = b)).card : ℝ) * F10 a₀ k (x (rep b hb)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (M_bin : ℝ) * F10 a₀ k (x (rep b hb)) :=
          mul_le_mul_of_nonneg_right
            (Nat.cast_le.mpr (hbin_card b (Finset.mem_filter.mp hb).1)) (F10_nonneg a₀ k _)
  -- Split B into 4 separated classes: {b < N-1 | b % 3 = 0}, {b < N-1 | b % 3 = 1},
  -- {b < N-1 | b % 3 = 2}, and {b = N-1}.
  let B0 := B.filter (fun b => b < N - 1 ∧ b % 3 = 0)
  let B1 := B.filter (fun b => b < N - 1 ∧ b % 3 = 1)
  let B2 := B.filter (fun b => b < N - 1 ∧ b % 3 = 2)
  let B3 := B.filter (fun b => b = N - 1)
  let val : ℕ → ℝ := fun b => if hb : b ∈ B then F10 a₀ k (x (rep b hb)) else 0
  have hBsplit : ∑ b ∈ B, val b =
      ∑ b ∈ B0, val b + ∑ b ∈ B1, val b + ∑ b ∈ B2, val b + ∑ b ∈ B3, val b := by
    have hunion : B = B0 ∪ (B1 ∪ (B2 ∪ B3)) := by
      ext b
      simp only [B0, B1, B2, B3, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hb
        have hblt : b < N := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
        by_cases hlast : b = N - 1
        · exact Or.inr (Or.inr (Or.inr ⟨hb, hlast⟩))
        · have hlt : b < N - 1 := by omega
          have hmod : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
          rcases hmod with h0 | h1 | h2
          · exact Or.inl ⟨hb, hlt, h0⟩
          · exact Or.inr (Or.inl ⟨hb, hlt, h1⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨hb, hlt, h2⟩))
      · rintro (⟨hb, _⟩ | ⟨hb, _⟩ | ⟨hb, _⟩ | ⟨hb, _⟩) <;> exact hb
    have hd23 : Disjoint B2 B3 := by
      rw [Finset.disjoint_left]; intro b h1 h2
      simp only [B2, B3, Finset.mem_filter] at h1 h2; omega
    have hd1_23 : Disjoint B1 (B2 ∪ B3) := by
      rw [Finset.disjoint_left]; intro b h1 h2
      simp only [B1, B2, B3, Finset.mem_union, Finset.mem_filter] at h1 h2
      rcases h2 with h2 | h2 <;> omega
    have hd0_123 : Disjoint B0 (B1 ∪ (B2 ∪ B3)) := by
      rw [Finset.disjoint_left]; intro b h1 h2
      simp only [B0, B1, B2, B3, Finset.mem_union, Finset.mem_filter] at h1 h2
      rcases h2 with h2 | h2 | h2 <;> omega
    conv_lhs => rw [hunion]
    rw [Finset.sum_union hd0_123, Finset.sum_union hd1_23, Finset.sum_union hd23]
    ring
  -- Helper: any subset C ⊆ B where distinct b₁, b₂ satisfy |b₁ - b₂| ≥ 2 and N - |b₁ - b₂| ≥ 2
  -- has ∑_{b ∈ C} val b ≤ 2 * (4 + 3*k) * (10^k)^(27/77).
  have hclass_bound : ∀ C : Finset ℕ, C ⊆ B →
      (∀ b₁ ∈ C, ∀ b₂ ∈ C, b₁ ≠ b₂ → (b₁ + 2 ≤ b₂ ∨ b₂ + 2 ≤ b₁) ∧ b₁ + 2 ≤ b₂ + N ∧ b₂ + 2 ≤ b₁ + N) →
      ∑ b ∈ C, val b ≤ 2 * (4 + 3 * (k : ℝ)) * ((10 ^ k : ℕ) : ℝ) ^ ((27 : ℝ) / 77) := by
    intro C hCB hCsep
    let y : ℕ → ℝ := fun b => if hb : b ∈ B then x (rep b hb) else 0
    have hval_eq : ∑ b ∈ C, val b = ∑ b ∈ C, F10 a₀ k (y b) := by
      refine Finset.sum_congr rfl (fun b hb => ?_)
      have hbB : b ∈ B := hCB hb
      simp only [val, y, hbB, ↓reduceDIte]
    rw [hval_eq]
    refine sum_F10_well_spaced_sharp ha₀ k C y (fun b₁ hb₁ b₂ hb₂ hne => ?_)
    have hb₁B : b₁ ∈ B := hCB hb₁
    have hb₂B : b₂ ∈ B := hCB hb₂
    simp only [y, hb₁B, hb₂B, ↓reduceDIte]
    rw [distInt_sub_eq_distInt_fract]
    have hbin1 : bin (rep b₁ hb₁B) = b₁ := (Finset.mem_filter.mp (hrep_mem b₁ hb₁B)).2
    have hbin2 : bin (rep b₂ hb₂B) = b₂ := (Finset.mem_filter.mp (hrep_mem b₂ hb₂B)).2
    have hm1 := hbin_mem (rep b₁ hb₁B); rw [hbin1] at hm1
    have hm2 := hbin_mem (rep b₂ hb₂B); rw [hbin2] at hm2
    have hgap := hCsep b₁ hb₁ b₂ hb₂ hne
    have h1lt : b₁ < N := Finset.mem_range.mp (Finset.mem_filter.mp hb₁B).1
    have h2lt : b₂ < N := Finset.mem_range.mp (Finset.mem_filter.mp hb₂B).1
    rw [← hNcast]
    rcases hgap.1 with h12 | h21
    · -- b₁ + 2 ≤ b₂, so fract2 - fract1 ∈ [1/N, 1 - 1/N]
      rw [← distInt_neg, neg_sub]
      refine le_distInt_of_mem_Icc ?_ ?_
      · have hle : (b₁ : ℝ) + 2 ≤ (b₂ : ℝ) := by exact_mod_cast h12
        have : ((b₁ : ℝ) + 1) / (N : ℝ) + 1 / (N : ℝ) ≤ (b₂ : ℝ) / (N : ℝ) := by
          rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) hNpos.le
        linarith
      · have hle : (b₂ : ℝ) + 1 ≤ (b₁ : ℝ) + (N : ℝ) - 1 := by
          have : b₂ + 2 ≤ b₁ + N := hgap.2.2
          have : (b₂ : ℝ) + 2 ≤ (b₁ : ℝ) + (N : ℝ) := by exact_mod_cast this
          linarith
        have : ((b₂ : ℝ) + 1) / (N : ℝ) - (b₁ : ℝ) / (N : ℝ) ≤ 1 - 1 / (N : ℝ) := by
          rw [← sub_div, show 1 - 1 / (N : ℝ) = ((N : ℝ) - 1) / (N : ℝ) by field_simp [hNpos.ne']]
          exact div_le_div_of_nonneg_right (by linarith) hNpos.le
        linarith
    · -- b₂ + 2 ≤ b₁, so fract1 - fract2 ∈ [1/N, 1 - 1/N]
      refine le_distInt_of_mem_Icc ?_ ?_
      · have hle : (b₂ : ℝ) + 2 ≤ (b₁ : ℝ) := by exact_mod_cast h21
        have : ((b₂ : ℝ) + 1) / (N : ℝ) + 1 / (N : ℝ) ≤ (b₁ : ℝ) / (N : ℝ) := by
          rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) hNpos.le
        linarith
      · have hle : (b₁ : ℝ) + 1 ≤ (b₂ : ℝ) + (N : ℝ) - 1 := by
          have : b₁ + 2 ≤ b₂ + N := hgap.2.1
          have : (b₁ : ℝ) + 2 ≤ (b₂ : ℝ) + (N : ℝ) := by exact_mod_cast this
          linarith
        have : ((b₁ : ℝ) + 1) / (N : ℝ) - (b₂ : ℝ) / (N : ℝ) ≤ 1 - 1 / (N : ℝ) := by
          rw [← sub_div, show 1 - 1 / (N : ℝ) = ((N : ℝ) - 1) / (N : ℝ) by field_simp [hNpos.ne']]
          exact div_le_div_of_nonneg_right (by linarith) hNpos.le
        linarith
  have hB0 : ∑ b ∈ B0, val b ≤ 2 * (4 + 3 * (k : ℝ)) * ((10 ^ k : ℕ) : ℝ) ^ ((27 : ℝ) / 77) :=
    hclass_bound B0 (Finset.filter_subset _ _) (fun b₁ h1 b₂ h2 hne => by
      simp only [B0, Finset.mem_filter] at h1 h2; omega)
  have hB1 : ∑ b ∈ B1, val b ≤ 2 * (4 + 3 * (k : ℝ)) * ((10 ^ k : ℕ) : ℝ) ^ ((27 : ℝ) / 77) :=
    hclass_bound B1 (Finset.filter_subset _ _) (fun b₁ h1 b₂ h2 hne => by
      simp only [B1, Finset.mem_filter] at h1 h2; omega)
  have hB2 : ∑ b ∈ B2, val b ≤ 2 * (4 + 3 * (k : ℝ)) * ((10 ^ k : ℕ) : ℝ) ^ ((27 : ℝ) / 77) :=
    hclass_bound B2 (Finset.filter_subset _ _) (fun b₁ h1 b₂ h2 hne => by
      simp only [B2, Finset.mem_filter] at h1 h2; omega)
  have hB3 : ∑ b ∈ B3, val b ≤ 2 * (4 + 3 * (k : ℝ)) * ((10 ^ k : ℕ) : ℝ) ^ ((27 : ℝ) / 77) :=
    hclass_bound B3 (Finset.filter_subset _ _) (fun b₁ h1 b₂ h2 hne => by
      simp only [B3, Finset.mem_filter] at h1 h2; omega)
  have hM_le : (M_bin : ℝ) ≤ 1 / (δ * (10 : ℝ) ^ k) + 1 := by
    have hfl : (Nat.floor ((1 / (N : ℝ)) / δ) : ℝ) ≤ (1 / (N : ℝ)) / δ :=
      Nat.floor_le (by positivity)
    have heq : (1 / (N : ℝ)) / δ = 1 / (δ * (10 : ℝ) ^ k) := by
      rw [hNcast]; field_simp [hδ.ne']
    push_cast [M_bin]
    linarith
  calc ∑ i ∈ S, F10 a₀ k (x i)
      ≤ (M_bin : ℝ) * ∑ b ∈ B, val b := hsum_le_B
    _ ≤ (M_bin : ℝ) * (4 * (2 * (4 + 3 * (k : ℝ)) * ((10 ^ k : ℕ) : ℝ) ^ ((27 : ℝ) / 77))) := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        linarith [hBsplit, hB0, hB1, hB2, hB3]
    _ ≤ (1 / (δ * (10 : ℝ) ^ k) + 1) *
          (4 * (2 * (4 + 3 * (k : ℝ)) * ((10 ^ k : ℕ) : ℝ) ^ ((27 : ℝ) / 77))) :=
        mul_le_mul_of_nonneg_right hM_le (by positivity)
    _ = 8 * (4 + 3 * (k : ℝ)) * (1 / (δ * (10 : ℝ) ^ k) + 1) *
          ((10 ^ k : ℕ) : ℝ) ^ ((27 : ℝ) / 77) := by ring

/-- Unified large-sieve bound for `F10 a₀ k` on any `δ`-separated set `S` (`0 < δ ≤ 1`, `k ≥ 1`):
`∑_{i ∈ S} F10 a₀ k (x i) ≤ 64 * (4 + 3*k) * ((1 / δ)^(27/77) + (1 / δ) / (10^k)^(50/77))`. -/
theorem sum_F10_well_spaced_any_sep {ι : Type*} [DecidableEq ι] {a₀ : ℕ} (ha₀ : a₀ < 10)
    {k : ℕ} (hk : 1 ≤ k) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (S : Finset ι) (x : ι → ℝ)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → δ ≤ distInt (x i - x j)) :
    ∑ i ∈ S, F10 a₀ k (x i) ≤
      64 * (4 + 3 * (k : ℝ)) *
        ((1 / δ) ^ ((27 : ℝ) / 77) + (1 / δ) / ((10 ^ k : ℕ) : ℝ) ^ ((50 : ℝ) / 77)) := by
  have h10k_pos : (0 : ℝ) < (10 : ℝ) ^ k := by positivity
  by_cases hbig : 1 / δ ≤ (10 : ℝ) ^ k
  · -- Pick k₁ ≤ k with 10^(k₁ - 1) ≤ 1/δ ≤ 10^k₁ (or k₁ = 1 if 1/δ ≤ 10)
    have hex : ∃ k₁ : ℕ, 1 ≤ k₁ ∧ k₁ ≤ k ∧ 1 / δ ≤ (10 : ℝ) ^ k₁ ∧
        (10 : ℝ) ^ k₁ ≤ 10 * (1 / δ) := by
      have hnonempty : ((Finset.Icc 1 k).filter (fun m => 1 / δ ≤ (10 : ℝ) ^ m)).Nonempty :=
        ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk, le_rfl⟩, hbig⟩⟩
      let k₁ := ((Finset.Icc 1 k).filter (fun m => 1 / δ ≤ (10 : ℝ) ^ m)).min' hnonempty
      have hk₁_mem := Finset.min'_mem _ hnonempty
      rcases Finset.mem_filter.mp hk₁_mem with ⟨hk₁_Icc, hk₁_ge⟩
      rcases Finset.mem_Icc.mp hk₁_Icc with ⟨hk₁_1, hk₁_k⟩
      refine ⟨k₁, hk₁_1, hk₁_k, hk₁_ge, ?_⟩
      by_cases h1 : k₁ = 1
      · rw [h1, pow_one]
        have : 1 ≤ 1 / δ := (one_le_div hδ).mpr hδ1
        linarith
      · have hprev_not : k₁ - 1 ∉ (Finset.Icc 1 k).filter (fun m => 1 / δ ≤ (10 : ℝ) ^ m) := by
          intro hm
          have hle := Finset.min'_le _ _ hm
          omega
        have hprev_lt : (10 : ℝ) ^ (k₁ - 1) < 1 / δ := by
          by_contra hge
          push Not at hge
          exact hprev_not (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hge⟩)
        have hpow : (10 : ℝ) ^ k₁ = 10 * (10 : ℝ) ^ (k₁ - 1) := by
          conv_lhs => rw [show k₁ = (k₁ - 1) + 1 by omega, pow_succ']
        linarith
    obtain ⟨k₁, hk₁_1, hk₁_k, hk₁_ge, hk₁_le⟩ := hex
    have hsep1 : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 / (10 : ℝ) ^ k₁ ≤ distInt (x i - x j) := by
      intro i hi j hj hne
      have h1 : 1 / (10 : ℝ) ^ k₁ ≤ δ := by
        rw [div_le_iff₀ (by positivity)]
        have := (div_le_iff₀ hδ).mp hk₁_ge
        linarith
      exact h1.trans (hsep i hi j hj hne)
    have hpref : ∑ i ∈ S, F10 a₀ k (x i) ≤ ∑ i ∈ S, F10 a₀ k₁ (x i) :=
      Finset.sum_le_sum (fun i _ => F10_le_prefix ha₀ hk₁_k (x i))
    have hsharp := sum_F10_well_spaced_sharp ha₀ k₁ S x hsep1
    have hk₁R : (k₁ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk₁_k
    have h10_27 : (10 : ℝ) ^ ((27 : ℝ) / 77) ≤ 3 := by
      have hpow : ((10 : ℝ) ^ ((27 : ℝ) / 77)) ^ (77 : ℕ) ≤ (3 : ℝ) ^ (77 : ℕ) := by
        rw [← Real.rpow_natCast ((10 : ℝ) ^ ((27 : ℝ) / 77)) 77,
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10)]
        have hdiv : (27 : ℝ) / 77 * (77 : ℕ) = (27 : ℝ) := by norm_num
        rw [hdiv, show (10 : ℝ) ^ (27 : ℝ) = (10 : ℝ) ^ (27 : ℕ) by norm_cast]
        exact_mod_cast (by decide : 10 ^ 27 ≤ 3 ^ 77)
      exact le_of_pow_le_pow_left₀ (by norm_num : 77 ≠ 0) (by norm_num) hpow
    have hrpow : ((10 ^ k₁ : ℕ) : ℝ) ^ ((27 : ℝ) / 77) ≤ 3 * (1 / δ) ^ ((27 : ℝ) / 77) := by
      calc ((10 ^ k₁ : ℕ) : ℝ) ^ ((27 : ℝ) / 77)
          = ((10 : ℝ) ^ k₁) ^ ((27 : ℝ) / 77) := by push_cast; rfl
        _ ≤ (10 * (1 / δ)) ^ ((27 : ℝ) / 77) :=
            Real.rpow_le_rpow (by positivity) hk₁_le (by norm_num)
        _ = (10 : ℝ) ^ ((27 : ℝ) / 77) * (1 / δ) ^ ((27 : ℝ) / 77) :=
            Real.mul_rpow (by norm_num) (by positivity)
        _ ≤ 3 * (1 / δ) ^ ((27 : ℝ) / 77) :=
            mul_le_mul_of_nonneg_right h10_27 (by positivity)
    calc ∑ i ∈ S, F10 a₀ k (x i)
        ≤ 2 * (4 + 3 * (k₁ : ℝ)) * ((10 ^ k₁ : ℕ) : ℝ) ^ ((27 : ℝ) / 77) := hpref.trans hsharp
      _ ≤ 2 * (4 + 3 * (k : ℝ)) * (3 * (1 / δ) ^ ((27 : ℝ) / 77)) :=
          mul_le_mul (by linarith) hrpow (by positivity) (by positivity)
      _ = 6 * (4 + 3 * (k : ℝ)) * (1 / δ) ^ ((27 : ℝ) / 77) := by ring
      _ ≤ 64 * (4 + 3 * (k : ℝ)) *
            ((1 / δ) ^ ((27 : ℝ) / 77) + (1 / δ) / ((10 ^ k : ℕ) : ℝ) ^ ((50 : ℝ) / 77)) := by
          have hnn1 : 0 ≤ (1 / δ) ^ ((27 : ℝ) / 77) := by positivity
          have hnn2 : 0 ≤ (1 / δ) / ((10 ^ k : ℕ) : ℝ) ^ ((50 : ℝ) / 77) := by positivity
          have hfk : 0 ≤ 4 + 3 * (k : ℝ) := by positivity
          nlinarith
  · -- Case 2: 1/δ > 10^k, so 1 / (δ * 10^k) > 1
    push Not at hbig
    have hbin := sum_F10_well_spaced_binned ha₀ hk hδ S x hsep
    have hgt1 : 1 ≤ 1 / (δ * (10 : ℝ) ^ k) := by
      rw [le_div_iff₀ (by positivity), one_mul]
      have := (lt_div_iff₀ hδ).mp hbig
      linarith
    have hfactor : 1 / (δ * (10 : ℝ) ^ k) + 1 ≤ 2 * (1 / (δ * (10 : ℝ) ^ k)) := by linarith
    have hexp_split :
        (1 / (δ * (10 : ℝ) ^ k)) * ((10 ^ k : ℕ) : ℝ) ^ ((27 : ℝ) / 77) =
        (1 / δ) / ((10 ^ k : ℕ) : ℝ) ^ ((50 : ℝ) / 77) := by
      have hcast : ((10 ^ k : ℕ) : ℝ) = (10 : ℝ) ^ k := by push_cast; rfl
      have hsum : ((10 ^ k : ℕ) : ℝ) ^ ((27 : ℝ) / 77) * ((10 ^ k : ℕ) : ℝ) ^ ((50 : ℝ) / 77) =
          (10 : ℝ) ^ k := by
        rw [← Real.rpow_add (by positivity)]
        norm_num [hcast]
      have h50pos : (0 : ℝ) < ((10 ^ k : ℕ) : ℝ) ^ ((50 : ℝ) / 77) := by positivity
      rw [one_div, inv_mul_eq_div, div_eq_div_iff (by positivity) h50pos.ne']
      calc ((10 ^ k : ℕ) : ℝ) ^ ((27 : ℝ) / 77) * ((10 ^ k : ℕ) : ℝ) ^ ((50 : ℝ) / 77)
          = (10 : ℝ) ^ k := hsum
        _ = (1 / δ) * (δ * (10 : ℝ) ^ k) := by field_simp [hδ.ne']
    calc ∑ i ∈ S, F10 a₀ k (x i)
        ≤ 8 * (4 + 3 * (k : ℝ)) * (1 / (δ * (10 : ℝ) ^ k) + 1) *
            ((10 ^ k : ℕ) : ℝ) ^ ((27 : ℝ) / 77) := hbin
      _ ≤ 8 * (4 + 3 * (k : ℝ)) * (2 * (1 / (δ * (10 : ℝ) ^ k))) *
            ((10 ^ k : ℕ) : ℝ) ^ ((27 : ℝ) / 77) := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hfactor (by positivity)) (by positivity)
      _ = 16 * (4 + 3 * (k : ℝ)) *
            ((1 / (δ * (10 : ℝ) ^ k)) * ((10 ^ k : ℕ) : ℝ) ^ ((27 : ℝ) / 77)) := by ring
      _ = 16 * (4 + 3 * (k : ℝ)) * ((1 / δ) / ((10 ^ k : ℕ) : ℝ) ^ ((50 : ℝ) / 77)) := by
          rw [hexp_split]
      _ ≤ 64 * (4 + 3 * (k : ℝ)) *
            ((1 / δ) ^ ((27 : ℝ) / 77) + (1 / δ) / ((10 ^ k : ℕ) : ℝ) ^ ((50 : ℝ) / 77)) := by
          have hnn1 : 0 ≤ (1 / δ) ^ ((27 : ℝ) / 77) := by positivity
          have hnn2 : 0 ≤ (1 / δ) / ((10 ^ k : ℕ) : ℝ) ^ ((50 : ℝ) / 77) := by positivity
          have hfk : 0 ≤ 4 + 3 * (k : ℝ) := by positivity
          nlinarith

end SharpWellSpaced

section LargeSieveAndTypeI

/-- Maynard Lemma 10.5 (single modulus `q ≥ 1`, any shift `β`):
`∑_{a < q} F10 a₀ k (β + a / q) ≤ 64 * (4 + 3*k) * (q^(27/77) + q / (10^k)^(50/77))`. -/
theorem lemma_10_5_single_q {a₀ : ℕ} (ha₀ : a₀ < 10) {k q : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q)
    (β : ℝ) :
    ∑ a ∈ Finset.range q, F10 a₀ k (β + (a : ℝ) / (q : ℝ)) ≤
      64 * (4 + 3 * (k : ℝ)) *
        ((q : ℝ) ^ ((27 : ℝ) / 77) + (q : ℝ) / ((10 ^ k : ℕ) : ℝ) ^ ((50 : ℝ) / 77)) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have h1q : 1 / (1 / (q : ℝ)) = (q : ℝ) := one_div_one_div _
  have h := sum_F10_well_spaced_any_sep ha₀ hk (δ := 1 / (q : ℝ)) (by positivity)
    (div_le_one_of_le₀ (by exact_mod_cast hq) hqpos.le)
    (Finset.range q) (fun a => β + (a : ℝ) / (q : ℝ)) (fun a₁ ha₁ a₂ ha₂ hne => ?_)
  · simpa [h1q] using h
  · have h1 : a₁ < q := Finset.mem_range.mp ha₁
    have h2 : a₂ < q := Finset.mem_range.mp ha₂
    have hdiff : (β + (a₁ : ℝ) / (q : ℝ)) - (β + (a₂ : ℝ) / (q : ℝ)) =
        ((a₁ : ℝ) - (a₂ : ℝ)) / (q : ℝ) := by ring
    rw [hdiff]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [← distInt_neg]
      have hneg : -(((a₁ : ℝ) - (a₂ : ℝ)) / (q : ℝ)) = ((a₂ : ℝ) - (a₁ : ℝ)) / (q : ℝ) := by ring
      rw [hneg]
      refine le_distInt_of_mem_Icc ?_ ?_
      · have : (1 : ℝ) ≤ (a₂ : ℝ) - (a₁ : ℝ) := by
          have : a₁ + 1 ≤ a₂ := by omega
          exact_mod_cast (show (1 : ℤ) ≤ (a₂ : ℤ) - (a₁ : ℤ) by omega)
        exact div_le_div_of_nonneg_right this hqpos.le
      · have : (a₂ : ℝ) - (a₁ : ℝ) ≤ (q : ℝ) - 1 := by
          have : (a₂ : ℤ) - (a₁ : ℤ) ≤ (q : ℤ) - 1 := by omega
          exact_mod_cast this
        rw [show 1 - 1 / (q : ℝ) = ((q : ℝ) - 1) / (q : ℝ) by field_simp [hqpos.ne']]
        exact div_le_div_of_nonneg_right this hqpos.le
    · refine le_distInt_of_mem_Icc ?_ ?_
      · have : (1 : ℝ) ≤ (a₁ : ℝ) - (a₂ : ℝ) := by
          have : (1 : ℤ) ≤ (a₁ : ℤ) - (a₂ : ℤ) := by omega
          exact_mod_cast this
        exact div_le_div_of_nonneg_right this hqpos.le
      · have : (a₁ : ℝ) - (a₂ : ℝ) ≤ (q : ℝ) - 1 := by
          have : (a₁ : ℤ) - (a₂ : ℤ) ≤ (q : ℤ) - 1 := by omega
          exact_mod_cast this
        rw [show 1 - 1 / (q : ℝ) = ((q : ℝ) - 1) / (q : ℝ) by field_simp [hqpos.ne']]
        exact div_le_div_of_nonneg_right this hqpos.le

/-- Maynard Lemma 8.1 / Lemma 10.5 (Farey fractions `q ≤ Q`, `(a, q) = 1`, any shift `β`):
`∑_{1 < q ≤ Q} ∑_{0 < a < q, (a,q)=1} F10 a₀ k (β + a/q) ≤ 64 * (4 + 3*k) * (Q^(54/77) + Q^2 / (10^k)^(50/77))`. -/
theorem lemma_10_5_farey {a₀ : ℕ} (ha₀ : a₀ < 10) {k Q : ℕ} (hk : 1 ≤ k) (hQ : 1 ≤ Q) (β : ℝ) :
    ∑ q ∈ Finset.Ioc 1 Q,
      ∑ a ∈ (Finset.Ioo 0 q).filter (fun a => Nat.Coprime a q),
        F10 a₀ k (β + (a : ℝ) / (q : ℝ)) ≤
      64 * (4 + 3 * (k : ℝ)) *
        ((Q : ℝ) ^ ((54 : ℝ) / 77) + (Q : ℝ) ^ 2 / ((10 ^ k : ℕ) : ℝ) ^ ((50 : ℝ) / 77)) := by
  let S : Finset (ℕ × ℕ) :=
    (Finset.Ioc 1 Q).biUnion (fun q =>
      ((Finset.Ioo 0 q).filter (fun a => Nat.Coprime a q)).image (fun a => (q, a)))
  have hsum_eq :
      ∑ q ∈ Finset.Ioc 1 Q,
        ∑ a ∈ (Finset.Ioo 0 q).filter (fun a => Nat.Coprime a q),
          F10 a₀ k (β + (a : ℝ) / (q : ℝ)) =
      ∑ p ∈ S, F10 a₀ k (β + (p.2 : ℝ) / (p.1 : ℝ)) := by
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl (fun q _ => ?_)
      rw [Finset.sum_image]
      intro a₁ _ a₂ _ h; exact (Prod.mk.inj h).2
    · intro q₁ _ q₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      rcases Finset.mem_image.mp hp₁ with ⟨a₁, _, rfl⟩
      rcases Finset.mem_image.mp hp₂ with ⟨a₂, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
  rw [hsum_eq]
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hQ2_ge1 : (1 : ℝ) ≤ (Q : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
    nlinarith
  have hsep : ∀ p₁ ∈ S, ∀ p₂ ∈ S, p₁ ≠ p₂ →
      1 / (Q : ℝ) ^ 2 ≤ distInt ((β + (p₁.2 : ℝ) / (p₁.1 : ℝ)) - (β + (p₂.2 : ℝ) / (p₂.1 : ℝ))) := by
    intro p₁ hp₁ p₂ hp₂ hne
    rcases Finset.mem_biUnion.mp hp₁ with ⟨q₁, hq₁, hp₁'⟩
    rcases Finset.mem_image.mp hp₁' with ⟨a₁, ha₁, rfl⟩
    rcases Finset.mem_biUnion.mp hp₂ with ⟨q₂, hq₂, hp₂'⟩
    rcases Finset.mem_image.mp hp₂' with ⟨a₂, ha₂, rfl⟩
    rcases Finset.mem_Ioc.mp hq₁ with ⟨hq₁_1, hq₁_Q⟩
    rcases Finset.mem_Ioc.mp hq₂ with ⟨hq₂_1, hq₂_Q⟩
    rcases Finset.mem_filter.mp ha₁ with ⟨ha₁_Ioo, hcop₁⟩
    rcases Finset.mem_filter.mp ha₂ with ⟨ha₂_Ioo, hcop₂⟩
    rcases Finset.mem_Ioo.mp ha₁_Ioo with ⟨ha₁_0, ha₁_q⟩
    rcases Finset.mem_Ioo.mp ha₂_Ioo with ⟨ha₂_0, ha₂_q⟩
    have hdiff : (β + (a₁ : ℝ) / (q₁ : ℝ)) - (β + (a₂ : ℝ) / (q₂ : ℝ)) =
        (a₁ : ℝ) / (q₁ : ℝ) - (a₂ : ℝ) / (q₂ : ℝ) := by ring
    rw [hdiff]
    have hne_frac : (a₁ : ℤ) * (q₂ : ℤ) ≠ (a₂ : ℤ) * (q₁ : ℤ) := by
      intro heq
      have hnat : a₁ * q₂ = a₂ * q₁ := by exact_mod_cast heq
      have hd1 : q₁ ∣ q₂ := hcop₁.symm.dvd_of_dvd_mul_left ⟨a₂, by linarith⟩
      have hd2 : q₂ ∣ q₁ := hcop₂.symm.dvd_of_dvd_mul_left ⟨a₁, by linarith⟩
      have hqeq : q₁ = q₂ := Nat.dvd_antisymm hd1 hd2
      subst hqeq
      have haeq : a₁ = a₂ := Nat.eq_of_mul_eq_mul_right (by omega) hnat
      exact hne (Prod.ext rfl haeq)
    let m : ℤ := round ((a₁ : ℝ) / (q₁ : ℝ) - (a₂ : ℝ) / (q₂ : ℝ))
    have hm : distInt ((a₁ : ℝ) / (q₁ : ℝ) - (a₂ : ℝ) / (q₂ : ℝ)) =
        |((a₁ : ℝ) / (q₁ : ℝ) - (a₂ : ℝ) / (q₂ : ℝ)) - (m : ℝ)| := rfl
    rw [hm]
    have hq₁pos : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast (show 0 < q₁ by omega)
    have hq₂pos : (0 : ℝ) < (q₂ : ℝ) := by exact_mod_cast (show 0 < q₂ by omega)
    have hnum_ne : (a₁ : ℤ) * (q₂ : ℤ) - (a₂ : ℤ) * (q₁ : ℤ) - m * (q₁ : ℤ) * (q₂ : ℤ) ≠ 0 := by
      intro hzero
      have hdiv : (a₁ : ℝ) / (q₁ : ℝ) - (a₂ : ℝ) / (q₂ : ℝ) = (m : ℝ) := by
        have hR : ((a₁ : ℝ) * (q₂ : ℝ) - (a₂ : ℝ) * (q₁ : ℝ)) = (m : ℝ) * ((q₁ : ℝ) * (q₂ : ℝ)) := by
          have : (a₁ : ℤ) * (q₂ : ℤ) - (a₂ : ℤ) * (q₁ : ℤ) = m * ((q₁ : ℤ) * (q₂ : ℤ)) := by linarith
          exact_mod_cast this
        field_simp [hq₁pos.ne', hq₂pos.ne']
        linarith
      have hlt1 : |(a₁ : ℝ) / (q₁ : ℝ) - (a₂ : ℝ) / (q₂ : ℝ)| < 1 := by
        have h1lo : (0 : ℝ) < (a₁ : ℝ) / (q₁ : ℝ) := by positivity
        have h1hi : (a₁ : ℝ) / (q₁ : ℝ) < 1 := (div_lt_one hq₁pos).mpr (by exact_mod_cast ha₁_q)
        have h2lo : (0 : ℝ) < (a₂ : ℝ) / (q₂ : ℝ) := by positivity
        have h2hi : (a₂ : ℝ) / (q₂ : ℝ) < 1 := (div_lt_one hq₂pos).mpr (by exact_mod_cast ha₂_q)
        rw [abs_lt]; constructor <;> linarith
      rw [hdiv] at hlt1
      have hm0 : m = 0 := by
        by_contra hnz
        have : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hnz
        linarith
      rw [hm0] at hzero
      exact hne_frac (by linarith)
    have hnum_ge1 : (1 : ℝ) ≤ |((a₁ : ℤ) * (q₂ : ℤ) - (a₂ : ℤ) * (q₁ : ℤ) - m * (q₁ : ℤ) * (q₂ : ℤ) : ℝ)| := by
      have : (1 : ℤ) ≤ |(a₁ : ℤ) * (q₂ : ℤ) - (a₂ : ℤ) * (q₁ : ℤ) - m * (q₁ : ℤ) * (q₂ : ℤ)| :=
        Int.one_le_abs hnum_ne
      exact_mod_cast this
    have hrew : (a₁ : ℝ) / (q₁ : ℝ) - (a₂ : ℝ) / (q₂ : ℝ) - (m : ℝ) =
        ((a₁ : ℝ) * (q₂ : ℝ) - (a₂ : ℝ) * (q₁ : ℝ) - (m : ℝ) * (q₁ : ℝ) * (q₂ : ℝ)) /
          ((q₁ : ℝ) * (q₂ : ℝ)) := by
      field_simp [hq₁pos.ne', hq₂pos.ne']
    rw [hrew, abs_div, abs_of_pos (mul_pos hq₁pos hq₂pos)]
    have hqmul : (q₁ : ℝ) * (q₂ : ℝ) ≤ (Q : ℝ) ^ 2 := by
      have h1 : (q₁ : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hq₁_Q
      have h2 : (q₂ : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hq₂_Q
      nlinarith
    calc 1 / (Q : ℝ) ^ 2 ≤ 1 / ((q₁ : ℝ) * (q₂ : ℝ)) :=
          one_div_le_one_div_of_le (mul_pos hq₁pos hq₂pos) hqmul
      _ ≤ |((a₁ : ℝ) * (q₂ : ℝ) - (a₂ : ℝ) * (q₁ : ℝ) - (m : ℝ) * (q₁ : ℝ) * (q₂ : ℝ))| /
            ((q₁ : ℝ) * (q₂ : ℝ)) := by
          refine div_le_div_of_nonneg_right ?_ (mul_pos hq₁pos hq₂pos).le
          simpa using hnum_ge1
  have hbound := sum_F10_well_spaced_any_sep ha₀ hk (δ := 1 / (Q : ℝ) ^ 2) (by positivity)
    (div_le_one_of_le₀ hQ2_ge1 (by positivity)) S (fun p => β + (p.2 : ℝ) / (p.1 : ℝ)) hsep
  have h1Q2 : 1 / (1 / (Q : ℝ) ^ 2) = (Q : ℝ) ^ 2 := one_div_one_div _
  have h54 : ((Q : ℝ) ^ 2) ^ ((27 : ℝ) / 77) = (Q : ℝ) ^ ((54 : ℝ) / 77) := by
    rw [← Real.rpow_natCast (Q : ℝ) 2, ← Real.rpow_mul hQpos.le]
    norm_num
  simpa [h1Q2, h54] using hbound

/-- Dyadic Farey decay with exponent `50/77`: for `1 ≤ Q₀ ≤ D`,
`∑_{Q₀ < q ≤ D} (1 / q) * ∑_{(a,q)=1} F10 a₀ k (a/q) ≤ 640 * (4 + 3*k) * (Nat.log 2 D + 1) * (Q₀^(-23/77) + D / (10^k)^(50/77))`. -/
lemma sum_farey_tail_50_over_77 {a₀ : ℕ} (ha₀ : a₀ < 10) {k Q₀ D : ℕ}
    (hk : 1 ≤ k) (hQ₀ : 1 ≤ Q₀) (hD : Q₀ ≤ D) :
    ∑ q ∈ Finset.Ioc Q₀ D,
      (1 / (q : ℝ)) *
        ∑ a ∈ (Finset.Ioo 0 q).filter (fun a => Nat.Coprime a q),
          F10 a₀ k ((a : ℝ) / (q : ℝ)) ≤
      128 * (4 + 3 * (k : ℝ)) * ((Nat.log 2 D + 1 : ℕ) : ℝ) *
        (1 / (Q₀ : ℝ) ^ ((23 : ℝ) / 77) + (D : ℝ) / ((10 ^ k : ℕ) : ℝ) ^ ((50 : ℝ) / 77)) := by
  let g : ℕ → ℝ := fun q =>
    (1 / (q : ℝ)) *
      ∑ a ∈ (Finset.Ioo 0 q).filter (fun a => Nat.Coprime a q),
        F10 a₀ k ((a : ℝ) / (q : ℝ))
  have hg_nn : ∀ q, 0 ≤ g q := fun q =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun a _ => F10_nonneg a₀ k _)
  set J : ℕ := Nat.log 2 D + 1
  have hcover' : Finset.Ioc Q₀ D ⊆
      (Finset.range J).biUnion (fun j => Finset.Ioc (2 ^ j * Q₀) (min D (2 ^ (j + 1) * Q₀))) := by
    intro q hq
    rcases Finset.mem_Ioc.mp hq with ⟨hqlo, hqhi⟩
    have hq1_ge : 1 ≤ (q - 1) / Q₀ := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    let j := Nat.log 2 ((q - 1) / Q₀)
    have hj_lt : j < J := by
      have h1 : (q - 1) / Q₀ ≤ D := le_trans (Nat.div_le_self (q - 1) Q₀) (by omega)
      have h2 : Nat.log 2 ((q - 1) / Q₀) ≤ Nat.log 2 D := Nat.log_mono_right h1
      omega
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj_lt, Finset.mem_Ioc.mpr ⟨?_, ?_⟩⟩
    · have hpow : 2 ^ j ≤ (q - 1) / Q₀ := Nat.pow_log_le_self 2 (by omega)
      have hmul : 2 ^ j * Q₀ ≤ ((q - 1) / Q₀) * Q₀ := Nat.mul_le_mul_right Q₀ hpow
      have hdiv : ((q - 1) / Q₀) * Q₀ ≤ q - 1 := Nat.div_mul_le_self (q - 1) Q₀
      omega
    · refine le_min hqhi ?_
      have hlt : (q - 1) / Q₀ < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) ((q - 1) / Q₀)
      have h1 : q - 1 < ((q - 1) / Q₀ + 1) * Q₀ := by
        have := Nat.div_add_mod (q - 1) Q₀
        have := Nat.mod_lt (q - 1) (show 0 < Q₀ by omega)
        nlinarith
      have h2 : (q - 1) / Q₀ + 1 ≤ 2 ^ (j + 1) := by omega
      have h3 : ((q - 1) / Q₀ + 1) * Q₀ ≤ 2 ^ (j + 1) * Q₀ := Nat.mul_le_mul_right Q₀ h2
      omega
  have hdyadic : ∀ j ∈ Finset.range J,
      ∑ q ∈ Finset.Ioc (2 ^ j * Q₀) (min D (2 ^ (j + 1) * Q₀)), g q ≤
        128 * (4 + 3 * (k : ℝ)) *
          (1 / (Q₀ : ℝ) ^ ((23 : ℝ) / 77) + (D : ℝ) / ((10 ^ k : ℕ) : ℝ) ^ ((50 : ℝ) / 77)) := by
    intro j _
    set L : ℕ := 2 ^ j * Q₀
    set R : ℕ := min D (2 ^ (j + 1) * Q₀)
    by_cases hLR : R ≤ L
    · have hemp : Finset.Ioc L R = ∅ := Finset.Ioc_eq_empty (by omega)
      rw [hemp, Finset.sum_empty]; positivity
    · push Not at hLR
      have hL_ge1 : 1 ≤ L := Nat.mul_pos (Nat.one_le_pow j 2 (by norm_num)) hQ₀
      have hR_ge1 : 1 ≤ R := by omega
      have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_ge1
      have hR_le_2L : (R : ℝ) ≤ 2 * (L : ℝ) := by
        have : R ≤ 2 ^ (j + 1) * Q₀ := min_le_right _ _
        have h2 : 2 ^ (j + 1) * Q₀ = 2 * L := by dsimp [L]; ring
        exact_mod_cast (h2 ▸ this)
      have hR_le_D : (R : ℝ) ≤ (D : ℝ) := by exact_mod_cast (min_le_left D (2 ^ (j + 1) * Q₀))
      have hQ₀_le_L : (Q₀ : ℝ) ≤ (L : ℝ) := by
        have : 1 * Q₀ ≤ 2 ^ j * Q₀ := Nat.mul_le_mul_right Q₀ (Nat.one_le_pow j 2 (by norm_num))
        exact_mod_cast (by simpa using this)
      have hinv : ∑ q ∈ Finset.Ioc L R, g q ≤
          (1 / (L : ℝ)) * ∑ q ∈ Finset.Ioc 1 R,
            ∑ a ∈ (Finset.Ioo 0 q).filter (fun a => Nat.Coprime a q),
              F10 a₀ k ((a : ℝ) / (q : ℝ)) := by
        calc ∑ q ∈ Finset.Ioc L R, g q
            ≤ ∑ q ∈ Finset.Ioc L R, (1 / (L : ℝ)) *
                ∑ a ∈ (Finset.Ioo 0 q).filter (fun a => Nat.Coprime a q),
                  F10 a₀ k ((a : ℝ) / (q : ℝ)) := by
              refine Finset.sum_le_sum (fun q hq => ?_)
              have hqL : (L : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hq).1.le
              exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hLpos hqL)
                (Finset.sum_nonneg fun a _ => F10_nonneg a₀ k _)
          _ = (1 / (L : ℝ)) * ∑ q ∈ Finset.Ioc L R,
                ∑ a ∈ (Finset.Ioo 0 q).filter (fun a => Nat.Coprime a q),
                  F10 a₀ k ((a : ℝ) / (q : ℝ)) := by rw [← Finset.mul_sum]
          _ ≤ (1 / (L : ℝ)) * ∑ q ∈ Finset.Ioc 1 R,
                ∑ a ∈ (Finset.Ioo 0 q).filter (fun a => Nat.Coprime a q),
                  F10 a₀ k ((a : ℝ) / (q : ℝ)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              refine Finset.sum_le_sum_of_subset_of_nonneg (fun q hq => ?_) (fun q _ _ =>
                Finset.sum_nonneg fun a _ => F10_nonneg a₀ k _)
              rcases Finset.mem_Ioc.mp hq with ⟨h1, h2⟩
              exact Finset.mem_Ioc.mpr ⟨by omega, h2⟩
      have hf := lemma_10_5_farey ha₀ hk hR_ge1 0
      simp only [zero_add] at hf
      have hterm1 : (1 / (L : ℝ)) * (R : ℝ) ^ ((54 : ℝ) / 77) ≤
          2 * (1 / (Q₀ : ℝ) ^ ((23 : ℝ) / 77)) := by
        have h2p : (2 : ℝ) ^ ((54 : ℝ) / 77) ≤ 2 := by
          calc (2 : ℝ) ^ ((54 : ℝ) / 77) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 2 := Real.rpow_one 2
        have hR54 : (R : ℝ) ^ ((54 : ℝ) / 77) ≤ 2 * (L : ℝ) ^ ((54 : ℝ) / 77) := by
          calc (R : ℝ) ^ ((54 : ℝ) / 77)
              ≤ (2 * (L : ℝ)) ^ ((54 : ℝ) / 77) :=
                Real.rpow_le_rpow (by positivity) hR_le_2L (by norm_num)
            _ = (2 : ℝ) ^ ((54 : ℝ) / 77) * (L : ℝ) ^ ((54 : ℝ) / 77) :=
                Real.mul_rpow (by norm_num) hLpos.le
            _ ≤ 2 * (L : ℝ) ^ ((54 : ℝ) / 77) :=
                mul_le_mul_of_nonneg_right h2p (by positivity)
        have hdivL : (1 / (L : ℝ)) * (L : ℝ) ^ ((54 : ℝ) / 77) =
            1 / (L : ℝ) ^ ((23 : ℝ) / 77) := by
          have hL23 : (0 : ℝ) < (L : ℝ) ^ ((23 : ℝ) / 77) := by positivity
          have hmul : (L : ℝ) ^ ((54 : ℝ) / 77) * (L : ℝ) ^ ((23 : ℝ) / 77) = (L : ℝ) := by
            rw [← Real.rpow_add hLpos]; norm_num
          field_simp [hLpos.ne', hL23.ne']
          linarith
        have hQ23 : 1 / (L : ℝ) ^ ((23 : ℝ) / 77) ≤ 1 / (Q₀ : ℝ) ^ ((23 : ℝ) / 77) :=
          one_div_le_one_div_of_le (by positivity)
            (Real.rpow_le_rpow (by positivity) hQ₀_le_L (by norm_num))
        calc (1 / (L : ℝ)) * (R : ℝ) ^ ((54 : ℝ) / 77)
            ≤ (1 / (L : ℝ)) * (2 * (L : ℝ) ^ ((54 : ℝ) / 77)) :=
              mul_le_mul_of_nonneg_left hR54 (by positivity)
          _ = 2 * ((1 / (L : ℝ)) * (L : ℝ) ^ ((54 : ℝ) / 77)) := by ring
          _ = 2 * (1 / (L : ℝ) ^ ((23 : ℝ) / 77)) := by rw [hdivL]
          _ ≤ 2 * (1 / (Q₀ : ℝ) ^ ((23 : ℝ) / 77)) := mul_le_mul_of_nonneg_left hQ23 (by norm_num)
      have hterm2 : (1 / (L : ℝ)) * ((R : ℝ) ^ 2 / ((10 ^ k : ℕ) : ℝ) ^ ((50 : ℝ) / 77)) ≤
          2 * ((D : ℝ) / ((10 ^ k : ℕ) : ℝ) ^ ((50 : ℝ) / 77)) := by
        have hR2 : (R : ℝ) ^ 2 / (L : ℝ) ≤ 2 * (D : ℝ) := by
          rw [div_le_iff₀ hLpos]
          nlinarith
        calc (1 / (L : ℝ)) * ((R : ℝ) ^ 2 / ((10 ^ k : ℕ) : ℝ) ^ ((50 : ℝ) / 77))
            = ((R : ℝ) ^ 2 / (L : ℝ)) / ((10 ^ k : ℕ) : ℝ) ^ ((50 : ℝ) / 77) := by ring
          _ ≤ (2 * (D : ℝ)) / ((10 ^ k : ℕ) : ℝ) ^ ((50 : ℝ) / 77) :=
              div_le_div_of_nonneg_right hR2 (by positivity)
          _ = 2 * ((D : ℝ) / ((10 ^ k : ℕ) : ℝ) ^ ((50 : ℝ) / 77)) := by ring
      calc ∑ q ∈ Finset.Ioc L R, g q
          ≤ (1 / (L : ℝ)) * (64 * (4 + 3 * (k : ℝ)) *
              ((R : ℝ) ^ ((54 : ℝ) / 77) + (R : ℝ) ^ 2 / ((10 ^ k : ℕ) : ℝ) ^ ((50 : ℝ) / 77))) :=
            hinv.trans (mul_le_mul_of_nonneg_left hf (by positivity))
        _ = 64 * (4 + 3 * (k : ℝ)) *
              ((1 / (L : ℝ)) * (R : ℝ) ^ ((54 : ℝ) / 77) +
               (1 / (L : ℝ)) * ((R : ℝ) ^ 2 / ((10 ^ k : ℕ) : ℝ) ^ ((50 : ℝ) / 77))) := by ring
        _ ≤ 64 * (4 + 3 * (k : ℝ)) *
              (2 * (1 / (Q₀ : ℝ) ^ ((23 : ℝ) / 77)) +
               2 * ((D : ℝ) / ((10 ^ k : ℕ) : ℝ) ^ ((50 : ℝ) / 77))) :=
            mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) (by positivity)
        _ = 128 * (4 + 3 * (k : ℝ)) *
              (1 / (Q₀ : ℝ) ^ ((23 : ℝ) / 77) + (D : ℝ) / ((10 ^ k : ℕ) : ℝ) ^ ((50 : ℝ) / 77)) := by
            ring
  calc ∑ q ∈ Finset.Ioc Q₀ D, g q
      ≤ ∑ q ∈ (Finset.range J).biUnion (fun j => Finset.Ioc (2 ^ j * Q₀) (min D (2 ^ (j + 1) * Q₀))),
          g q := Finset.sum_le_sum_of_subset_of_nonneg hcover' (fun q _ _ => hg_nn q)
    _ ≤ ∑ j ∈ Finset.range J, ∑ q ∈ Finset.Ioc (2 ^ j * Q₀) (min D (2 ^ (j + 1) * Q₀)), g q :=
        sum_biUnion_le_of_nonneg _ _ hg_nn
    _ ≤ ∑ _j ∈ Finset.range J,
          128 * (4 + 3 * (k : ℝ)) *
            (1 / (Q₀ : ℝ) ^ ((23 : ℝ) / 77) + (D : ℝ) / ((10 ^ k : ℕ) : ℝ) ^ ((50 : ℝ) / 77)) :=
        Finset.sum_le_sum hdyadic
    _ = 128 * (4 + 3 * (k : ℝ)) * ((J : ℕ) : ℝ) *
          (1 / (Q₀ : ℝ) ^ ((23 : ℝ) / 77) + (D : ℝ) / ((10 ^ k : ℕ) : ℝ) ^ ((50 : ℝ) / 77)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- Maynard Proposition 7.1 (Unweighted Type I level of distribution `50/77`):
For every `a₀ < 10` and `A : ℕ`, there exists `k₀ ≥ 1` such that for all `k ≥ k₀` and all `D ≥ 1`
with `(D : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) ^ (50/77) / (k : ℝ) ^ (A + 6)` and arbitrary residues `b : ℕ → ℤ`,
`∑_{1 ≤ d ≤ D, (d, 10) = 1} typeIDisc a₀ k d (b d) ≤ 9^k / k^A`. -/
theorem typeI_unweighted_error_50_over_77 {a₀ : ℕ} (ha₀ : a₀ < 10) (A : ℕ) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k D : ℕ, k₀ ≤ k → 1 ≤ D →
      (D : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) ^ ((50 : ℝ) / 77) / (k : ℝ) ^ (A + 6) →
      ∀ b : ℕ → ℤ,
        ∑ d ∈ (Finset.Icc 1 D).filter (fun d => Nat.Coprime d 10),
          typeIDisc a₀ k d (b d) ≤ (9 : ℝ) ^ k / (k : ℝ) ^ A := by
  -- Choose Q₀ = ⌊k^(4*A + 20)⌋ (or just split at Q₀ = k^(4*A + 20))
  -- For q ≤ Q₀, use sum_farey_coprime10_decay (already proved for 4*Q₀^2 ≤ 10^k!)
  -- For Q₀ < q ≤ D, use sum_farey_tail_50_over_77!
  obtain ⟨k_dec, hk_dec1, hdecay⟩ :=
    sum_farey_coprime10_decay ha₀ (A + 2) (C_pref := 16) (by norm_num)
  -- Pick k₁ large enough that 4 * (k^(4*A+20))^2 ≤ 10^k and log-factors are absorbed
  obtain ⟨k_exp, _, hk_exp⟩ := exp_neg_linear_le_inv_pow (c := 1) (by norm_num) (8 * A + 44)
  set k₀ : ℕ := max (max k_dec k_exp) 10000
  refine ⟨k₀, by omega, fun k D hk hD1 hD_le b => ?_⟩
  have hk_ge_dec : k_dec ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk
  have hk_ge_exp : k_exp ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hk
  have hk_ge_10000 : 10000 ≤ k := le_trans (le_max_right _ _) hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  set Q₀ : ℕ := k ^ (4 * A + 21)
  have hQ₀_ge1 : 1 ≤ Q₀ := Nat.one_le_pow _ k (by omega)
  -- Verify 4 * Q₀^2 ≤ 10^k via exp(-k) ≤ 1/k^(8A+44)
  have hQ₀_sq : 4 * Q₀ ^ 2 ≤ 10 ^ k := by
    have h1 : Real.exp (-(k : ℝ)) ≤ 1 / (k : ℝ) ^ (8 * A + 44) := by
      simpa using hk_exp k hk_ge_exp
    have h2 : (k : ℝ) ^ (8 * A + 44) ≤ Real.exp (k : ℝ) := by
      have hpos : 0 < Real.exp (k : ℝ) := Real.exp_pos _
      rw [Real.exp_neg, one_div] at h1
      have hinv := inv_le_inv₀ hpos (by positivity : (0 : ℝ) < (k : ℝ) ^ (8 * A + 44))
      exact hinv.mp (by simpa using h1)
    have h3 : Real.exp (k : ℝ) ≤ (10 : ℝ) ^ k := by
      have he : Real.exp 1 ≤ (10 : ℝ) := by
        have hhalf : (1 : ℝ) / 2 ≤ Real.exp (-(1 / 2 : ℝ)) := by
          have := Real.add_one_le_exp (-(1 / 2 : ℝ))
          linarith
        have heh : Real.exp ((1 : ℝ) / 2) ≤ 2 := by
          rw [Real.exp_neg] at hhalf
          have hmul := mul_le_mul_of_nonneg_left hhalf (Real.exp_pos ((1 : ℝ) / 2)).le
          rw [mul_inv_cancel₀ (Real.exp_pos _).ne'] at hmul
          linarith
        have he1 : Real.exp 1 = Real.exp ((1 : ℝ) / 2) * Real.exp ((1 : ℝ) / 2) := by
          rw [← Real.exp_add]; norm_num
        rw [he1]; nlinarith [Real.exp_pos ((1 : ℝ) / 2)]
      calc Real.exp (k : ℝ) = (Real.exp 1) ^ k := by rw [← Real.exp_nat_mul]; simp
        _ ≤ (10 : ℝ) ^ k := pow_le_pow_left₀ (Real.exp_pos 1).le he k
    have h4 : (4 : ℝ) * (Q₀ : ℝ) ^ 2 ≤ (k : ℝ) ^ (8 * A + 44) := by
      have hQ2 : (Q₀ : ℝ) ^ 2 = (k : ℝ) ^ (8 * A + 42) := by
        dsimp [Q₀]; push_cast; rw [← pow_mul]; congr 1; ring
      rw [hQ2]
      have hk2 : (4 : ℝ) ≤ (k : ℝ) ^ 2 := by
        have : (10000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge_10000
        nlinarith
      calc (4 : ℝ) * (k : ℝ) ^ (8 * A + 42)
          ≤ (k : ℝ) ^ 2 * (k : ℝ) ^ (8 * A + 42) := mul_le_mul_of_nonneg_right hk2 (by positivity)
        _ = (k : ℝ) ^ (8 * A + 44) := by rw [← pow_add]; congr 1; ring
    have hR : ((4 * Q₀ ^ 2 : ℕ) : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast hR
  -- Standard rearrangement from DecimalTypeI: sum_{d ≤ D, (d,10)=1} typeIDisc ≤ 9^k * (log D + 1) * sum_{1 < q ≤ D, (q,10)=1} (1/q) * g q
  let g : ℕ → ℝ := fun q =>
    ∑ a ∈ (Finset.Ioo 0 q).filter (fun a => Nat.Coprime a q),
      F10 a₀ k ((a : ℝ) / (q : ℝ))
  have hg_nonneg : ∀ q, 0 ≤ g q := fun q =>
    Finset.sum_nonneg (fun a _ => F10_nonneg a₀ k _)
  have hrearr :
      ∑ d ∈ (Finset.Icc 1 D).filter (fun d => Nat.Coprime d 10), typeIDisc a₀ k d (b d) ≤
      (9 : ℝ) ^ k * ((Real.log (D : ℝ) + 1) *
        ∑ q ∈ (Finset.Ioc 1 D).filter (fun q => Nat.Coprime q 10), (1 / (q : ℝ)) * g q) := by
    have h1 :
        ∑ d ∈ (Finset.Icc 1 D).filter (fun d => Nat.Coprime d 10), typeIDisc a₀ k d (b d) ≤
        (9 : ℝ) ^ k *
          ∑ d ∈ (Finset.Icc 1 D).filter (fun d => Nat.Coprime d 10),
            (1 / (d : ℝ)) * ∑ q ∈ d.divisors.filter (fun q => 1 < q), g q := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun d hd => ?_)
      have hd_pos : 0 < d := by
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1; omega
      have htd := typeIDisc_le_sum_F10 (k := k) ha₀ hd_pos (b d)
      rw [sum_Ioo_div_eq_sum_divisors_coprime hd_pos] at htd
      calc typeIDisc a₀ k d (b d)
          ≤ ((9 : ℝ) ^ k / (d : ℝ)) * ∑ q ∈ d.divisors.filter (fun q => 1 < q), g q := htd
        _ = (9 : ℝ) ^ k * ((1 / (d : ℝ)) * ∑ q ∈ d.divisors.filter (fun q => 1 < q), g q) := by ring
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hrew :
        ∑ d ∈ (Finset.Icc 1 D).filter (fun d => Nat.Coprime d 10),
          (1 / (d : ℝ)) * ∑ q ∈ d.divisors.filter (fun q => 1 < q), g q =
        ∑ q ∈ (Finset.Ioc 1 D).filter (fun q => Nat.Coprime q 10),
          (∑ d ∈ ((Finset.Icc 1 D).filter (fun d => Nat.Coprime d 10)).filter (fun d => q ∣ d),
            (1 / (d : ℝ))) * g q := by
      simp_rw [Finset.mul_sum]
      trans ∑ d ∈ (Finset.Icc 1 D).filter (fun d => Nat.Coprime d 10),
          ∑ q ∈ (Finset.Ioc 1 D).filter (fun q => Nat.Coprime q 10),
            if q ∣ d then (1 / (d : ℝ)) * g q else 0
      · refine Finset.sum_congr rfl (fun d hd => ?_)
        simp only [Finset.mem_filter, Finset.mem_Icc] at hd
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext q
        simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Ioc]
        constructor
        · rintro ⟨⟨hdvd, _⟩, hq1⟩
          refine ⟨⟨⟨hq1, le_trans (Nat.le_of_dvd (by omega) hdvd) hd.1.2⟩, ?_⟩, hdvd⟩
          exact hd.2.coprime_dvd_left hdvd
        · rintro ⟨⟨⟨hq1, _⟩, _⟩, hdvd⟩
          exact ⟨⟨hdvd, by omega⟩, hq1⟩
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun q _ => ?_)
        rw [← Finset.sum_filter, Finset.sum_mul]
    rw [hrew, Finset.mul_sum]
    refine Finset.sum_le_sum (fun q hq => ?_)
    have hq_pos : 0 < q := by
      have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1
      omega
    have hmult :
        ∑ d ∈ ((Finset.Icc 1 D).filter (fun d => Nat.Coprime d 10)).filter (fun d => q ∣ d),
          (1 / (d : ℝ)) ≤ (Real.log (D : ℝ) + 1) * (1 / (q : ℝ)) := by
      have hsub :
          ((Finset.Icc 1 D).filter (fun d => Nat.Coprime d 10)).filter (fun d => q ∣ d) ⊆
          (Finset.Icc 1 D).image (fun m => q * m) := by
        intro d hd
        simp only [Finset.mem_filter, Finset.mem_Icc] at hd
        rcases hd.2 with ⟨m, rfl⟩
        have hm1 : 1 ≤ m := by nlinarith
        have hmD : m ≤ D := by nlinarith
        exact Finset.mem_image.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm1, hmD⟩, rfl⟩
      calc ∑ d ∈ ((Finset.Icc 1 D).filter (fun d => Nat.Coprime d 10)).filter (fun d => q ∣ d),
            (1 / (d : ℝ))
          ≤ ∑ d ∈ (Finset.Icc 1 D).image (fun m => q * m), (1 / (d : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ = ∑ m ∈ Finset.Icc 1 D, (1 / ((q * m : ℕ) : ℝ)) := by
            rw [Finset.sum_image]
            intro m₁ _ m₂ _ heq
            exact Nat.eq_of_mul_eq_mul_left hq_pos heq
        _ = (∑ m ∈ Finset.Icc 1 D, (1 / (m : ℝ))) * (1 / (q : ℝ)) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl (fun m _ => ?_)
            push_cast; ring
        _ ≤ (Real.log (D : ℝ) + 1) * (1 / (q : ℝ)) :=
            mul_le_mul_of_nonneg_right (harmonic_sum_le_log_add_one hD1) (by positivity)
    calc (∑ d ∈ ((Finset.Icc 1 D).filter (fun d => Nat.Coprime d 10)).filter (fun d => q ∣ d),
            (1 / (d : ℝ))) * g q
        ≤ ((Real.log (D : ℝ) + 1) * (1 / (q : ℝ))) * g q :=
          mul_le_mul_of_nonneg_right hmult (hg_nonneg q)
      _ = (Real.log (D : ℝ) + 1) * ((1 / (q : ℝ)) * g q) := by ring
  -- Split ∑_{1 < q ≤ D, (q,10)=1} (1/q)*g q at Q₀
  have hD_le_10k : (D : ℝ) ≤ (10 : ℝ) ^ k := by
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
    have h1 : (1 : ℝ) ≤ (k : ℝ) ^ (A + 6) := one_le_pow₀ hk_ge1
    have h2 : ((10 ^ k : ℕ) : ℝ) ^ ((50 : ℝ) / 77) ≤ ((10 ^ k : ℕ) : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.one_le_pow k 10 (by omega)) (by norm_num)
    rw [Real.rpow_one] at h2
    calc (D : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) ^ ((50 : ℝ) / 77) / (k : ℝ) ^ (A + 6) := hD_le
      _ ≤ ((10 ^ k : ℕ) : ℝ) ^ ((50 : ℝ) / 77) / 1 := div_le_div_of_nonneg_left (by positivity) (by norm_num) h1
      _ = ((10 ^ k : ℕ) : ℝ) ^ ((50 : ℝ) / 77) := div_one _
      _ ≤ ((10 ^ k : ℕ) : ℝ) := h2
      _ = (10 : ℝ) ^ k := by push_cast; rfl
  have hlogD : Real.log (D : ℝ) + 1 ≤ 4 * (k : ℝ) := by
    have h1 : Real.log (D : ℝ) ≤ Real.log ((10 : ℝ) ^ k) :=
      Real.log_le_log (by exact_mod_cast hD1) hD_le_10k
    rw [Real.log_pow] at h1
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
    nlinarith [log_ten_le_three]
  have hfarey_total :
      ∑ q ∈ (Finset.Ioc 1 D).filter (fun q => Nat.Coprime q 10), (1 / (q : ℝ)) * g q ≤
        1 / (4 * (k : ℝ) ^ (A + 1)) := by
    by_cases hDQ : D ≤ Q₀
    · have hD_sq : 4 * D ^ 2 ≤ 10 ^ k := by
        have : D ^ 2 ≤ Q₀ ^ 2 := Nat.pow_le_pow_left hDQ 2
        omega
      have hd := hdecay k D hk_ge_dec hD_sq
      refine hd.trans ?_
      refine one_div_le_one_div_of_le (by positivity) ?_
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
      calc 4 * (k : ℝ) ^ (A + 1) ≤ 16 * (k : ℝ) ^ (A + 1) * (k : ℝ) := by
            have : (k : ℝ) ^ (A + 1) ≤ (k : ℝ) ^ (A + 1) * (k : ℝ) := le_mul_of_one_le_right (by positivity) hk1
            nlinarith [show (0 : ℝ) ≤ (k : ℝ) ^ (A + 1) by positivity]
        _ = 16 * (k : ℝ) ^ (A + 2) := by rw [pow_succ]; ring
    · push Not at hDQ
      have hsub : (Finset.Ioc 1 D).filter (fun q => Nat.Coprime q 10) ⊆
          (Finset.Ioc 1 Q₀).filter (fun q => Nat.Coprime q 10) ∪ Finset.Ioc Q₀ D := by
        intro q hq
        rcases Finset.mem_filter.mp hq with ⟨hqI, hcop⟩
        rcases Finset.mem_Ioc.mp hqI with ⟨h1, h2⟩
        by_cases hle : q ≤ Q₀
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨h1, hle⟩, hcop⟩)
        · exact Finset.mem_union_right _ (Finset.mem_Ioc.mpr ⟨by omega, h2⟩)
      have hsplit :
          ∑ q ∈ (Finset.Ioc 1 D).filter (fun q => Nat.Coprime q 10), (1 / (q : ℝ)) * g q ≤
            (∑ q ∈ (Finset.Ioc 1 Q₀).filter (fun q => Nat.Coprime q 10), (1 / (q : ℝ)) * g q) +
            (∑ q ∈ Finset.Ioc Q₀ D, (1 / (q : ℝ)) * g q) :=
        le_trans
          (Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun q _ _ => mul_nonneg (by positivity) (hg_nonneg q)))
          (sum_union_le_of_nonneg _ _ (fun q => mul_nonneg (by positivity) (hg_nonneg q)))
      have hsmall : ∑ q ∈ (Finset.Ioc 1 Q₀).filter (fun q => Nat.Coprime q 10), (1 / (q : ℝ)) * g q ≤
          1 / (16 * (k : ℝ) ^ (A + 2)) := hdecay k Q₀ hk_ge_dec hQ₀_sq
      have htail := sum_farey_tail_50_over_77 ha₀ (by omega : 1 ≤ k) hQ₀_ge1 hDQ.le
      -- Bound log_2 D + 1 ≤ 4 * k
      have hlog2D : ((Nat.log 2 D + 1 : ℕ) : ℝ) ≤ 4 * (k : ℝ) := by
        have hDnat : D ≤ 10 ^ k := by exact_mod_cast hD_le_10k
        have h10_16 : 10 ^ k ≤ 2 ^ (4 * k) := by
          calc 10 ^ k ≤ 16 ^ k := Nat.pow_le_pow_left (by norm_num) k
            _ = (2 ^ 4) ^ k := by norm_num
            _ = 2 ^ (4 * k) := by rw [← pow_mul]
        have hlog_le : Nat.log 2 D ≤ 4 * k := by
          calc Nat.log 2 D ≤ Nat.log 2 (2 ^ (4 * k)) := Nat.log_mono_right (le_trans hDnat h10_16)
            _ = 4 * k := Nat.log_pow (by norm_num) (4 * k)
        have hR : ((Nat.log 2 D + 1 : ℕ) : ℝ) ≤ 4 * (k : ℝ) + 1 := by
          push_cast; exact_mod_cast (show Nat.log 2 D + 1 ≤ 4 * k + 1 by omega)
        -- Actually use 5 * k instead? Wait: Nat.log 2 (10^k) < 4*k for k ≥ 1 since 10 < 16!
        have hlt : D < 2 ^ (4 * k) := by
          have h10_16' : 10 ^ k < 16 ^ k := Nat.pow_lt_pow_left (by norm_num) (by omega)
          have h16 : 16 ^ k = 2 ^ (4 * k) := by rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul]
          omega
        have hlog_lt : Nat.log 2 D < 4 * k := Nat.log_lt_of_lt_pow (by omega) hlt
        exact_mod_cast (show Nat.log 2 D + 1 ≤ 4 * k by omega)
      -- Bound 1 / Q₀^(23/77) ≤ 1 / k^(A + 6) since (4A+20)*(23/77) = (92A+460)/77 ≥ A + 6
      have hQ₀_rpow : (k : ℝ) ^ (A + 6) ≤ (Q₀ : ℝ) ^ ((23 : ℝ) / 77) := by
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
        have hQrew : (Q₀ : ℝ) ^ ((23 : ℝ) / 77) = (k : ℝ) ^ (((4 * A + 21 : ℕ) : ℝ) * ((23 : ℝ) / 77)) := by
          dsimp [Q₀]
          rw [Nat.cast_pow, ← Real.rpow_natCast (k : ℝ) (4 * A + 21), ← Real.rpow_mul hkpos.le]
        rw [hQrew, ← Real.rpow_natCast (k : ℝ) (A + 6)]
        refine Real.rpow_le_rpow_of_exponent_le hk1 ?_
        push_cast; linarith
      have htail_small :
          128 * (4 + 3 * (k : ℝ)) * ((Nat.log 2 D + 1 : ℕ) : ℝ) *
            (1 / (Q₀ : ℝ) ^ ((23 : ℝ) / 77) + (D : ℝ) / ((10 ^ k : ℕ) : ℝ) ^ ((50 : ℝ) / 77)) ≤
          1 / (8 * (k : ℝ) ^ (A + 1)) := by
        have h1 : 1 / (Q₀ : ℝ) ^ ((23 : ℝ) / 77) ≤ 1 / (k : ℝ) ^ (A + 6) :=
          one_div_le_one_div_of_le (by positivity) hQ₀_rpow
        have h2 : (D : ℝ) / ((10 ^ k : ℕ) : ℝ) ^ ((50 : ℝ) / 77) ≤ 1 / (k : ℝ) ^ (A + 6) := by
          rw [div_le_iff₀ (by positivity)]
          calc (D : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) ^ ((50 : ℝ) / 77) / (k : ℝ) ^ (A + 6) := hD_le
            _ = 1 / (k : ℝ) ^ (A + 6) * ((10 ^ k : ℕ) : ℝ) ^ ((50 : ℝ) / 77) := by ring
        have hsum2 : 1 / (Q₀ : ℝ) ^ ((23 : ℝ) / 77) + (D : ℝ) / ((10 ^ k : ℕ) : ℝ) ^ ((50 : ℝ) / 77) ≤
            2 / (k : ℝ) ^ (A + 6) := by
          calc 1 / (Q₀ : ℝ) ^ ((23 : ℝ) / 77) + (D : ℝ) / ((10 ^ k : ℕ) : ℝ) ^ ((50 : ℝ) / 77)
              ≤ 1 / (k : ℝ) ^ (A + 6) + 1 / (k : ℝ) ^ (A + 6) := add_le_add h1 h2
            _ = 2 / (k : ℝ) ^ (A + 6) := by ring
        have hk10k : (10000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge_10000
        have hpref : 128 * (4 + 3 * (k : ℝ)) * ((Nat.log 2 D + 1 : ℕ) : ℝ) ≤ 2560 * (k : ℝ) ^ 2 := by
          have h43 : 4 + 3 * (k : ℝ) ≤ 5 * (k : ℝ) := by linarith
          calc 128 * (4 + 3 * (k : ℝ)) * ((Nat.log 2 D + 1 : ℕ) : ℝ)
              ≤ 128 * (5 * (k : ℝ)) * (4 * (k : ℝ)) :=
                mul_le_mul (mul_le_mul_of_nonneg_left h43 (by norm_num)) hlog2D (by positivity) (by positivity)
            _ = 2560 * (k : ℝ) ^ 2 := by ring
        calc 128 * (4 + 3 * (k : ℝ)) * ((Nat.log 2 D + 1 : ℕ) : ℝ) *
              (1 / (Q₀ : ℝ) ^ ((23 : ℝ) / 77) + (D : ℝ) / ((10 ^ k : ℕ) : ℝ) ^ ((50 : ℝ) / 77))
            ≤ (2560 * (k : ℝ) ^ 2) * (2 / (k : ℝ) ^ (A + 6)) :=
              mul_le_mul hpref hsum2 (by positivity) (by positivity)
          _ = 5120 / (k : ℝ) ^ (A + 4) := by
              have : (k : ℝ) ^ (A + 6) = (k : ℝ) ^ 2 * (k : ℝ) ^ (A + 4) := by
                rw [← pow_add]; congr 1; omega
              rw [this]; field_simp [hkpos.ne']; ring
          _ ≤ 1 / (8 * (k : ℝ) ^ (A + 1)) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              have hk3 : (40960 : ℝ) ≤ (k : ℝ) ^ 3 := by nlinarith
              have : (k : ℝ) ^ (A + 4) = (k : ℝ) ^ (A + 1) * (k : ℝ) ^ 3 := by
                rw [← pow_add]
              rw [this]
              nlinarith [show (0 : ℝ) < (k : ℝ) ^ (A + 1) by positivity]
      have hsmall' : 1 / (16 * (k : ℝ) ^ (A + 2)) ≤ 1 / (8 * (k : ℝ) ^ (A + 1)) := by
        refine one_div_le_one_div_of_le (by positivity) ?_
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
        calc 8 * (k : ℝ) ^ (A + 1) ≤ 16 * (k : ℝ) ^ (A + 1) * (k : ℝ) := by
              have : (k : ℝ) ^ (A + 1) ≤ (k : ℝ) ^ (A + 1) * (k : ℝ) := le_mul_of_one_le_right (by positivity) hk1
              nlinarith [show (0 : ℝ) ≤ (k : ℝ) ^ (A + 1) by positivity]
          _ = 16 * (k : ℝ) ^ (A + 2) := by rw [pow_succ]; ring
      calc ∑ q ∈ (Finset.Ioc 1 D).filter (fun q => Nat.Coprime q 10), (1 / (q : ℝ)) * g q
          ≤ (∑ q ∈ (Finset.Ioc 1 Q₀).filter (fun q => Nat.Coprime q 10), (1 / (q : ℝ)) * g q) +
            (∑ q ∈ Finset.Ioc Q₀ D, (1 / (q : ℝ)) * g q) := hsplit
        _ ≤ 1 / (8 * (k : ℝ) ^ (A + 1)) + 1 / (8 * (k : ℝ) ^ (A + 1)) := by
            exact add_le_add (hsmall.trans hsmall') (htail.trans htail_small)
        _ = 1 / (4 * (k : ℝ) ^ (A + 1)) := by ring
  calc ∑ d ∈ (Finset.Icc 1 D).filter (fun d => Nat.Coprime d 10), typeIDisc a₀ k d (b d)
      ≤ (9 : ℝ) ^ k * ((Real.log (D : ℝ) + 1) *
          ∑ q ∈ (Finset.Ioc 1 D).filter (fun q => Nat.Coprime q 10), (1 / (q : ℝ)) * g q) := hrearr
    _ ≤ (9 : ℝ) ^ k * ((4 * (k : ℝ)) * (1 / (4 * (k : ℝ) ^ (A + 1)))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul hlogD hfarey_total
          (Finset.sum_nonneg fun q _ => mul_nonneg (by positivity) (hg_nonneg q)) (by positivity)
    _ = (9 : ℝ) ^ k / (k : ℝ) ^ A := by
        rw [pow_succ]; field_simp [hkpos.ne']

end LargeSieveAndTypeI

end Maynard2019PrimesMissingDecimalDigit
