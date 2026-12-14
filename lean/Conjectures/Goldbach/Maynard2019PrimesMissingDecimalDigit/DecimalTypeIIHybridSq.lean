import Conjectures.Goldbach.Maynard2019PrimesMissingDecimalDigit.DecimalTypeIIBounds1
import Conjectures.Goldbach.Maynard2019PrimesMissingDecimalDigit.DecimalMajorAndGenericMinor

/-!
# L² Hybrid Well-Spaced Bound for Decimal Digital Fourier Transform

Proves the `L²` companion to `hybrid_well_spaced_le` (`DecimalTypeIIBounds1.lean`):
1. `sum_F10_sq_grid_eq`: exact discrete Parseval identity
   `∑ a ∈ range (10^k), F10 a₀ k (a / 10^k)^2 = (10 / 9)^k`.
2. `sum_F10_sq_well_spaced_any_sep`: for any `δ ∈ (0, 1]` and `δ`-separated family `(S, x)`,
   `∑ i ∈ S, F10 a₀ k (x i)^2 ≤ 64 * (4 + 3*k)^2 * ((1 / δ)^(1/21) + (1 / δ) / (10^k)^(20/21))`.
3. `hybrid_sq_well_spaced_le`: for any `δ`-separated family `(S, θ)` and arc half-width `E ≥ 1`,
   `∑ i ∈ S, ∑ b ∈ arcGridPts (10^k) E (θ i), F10 a₀ k (b / 10^k)^2 ≤
     80000 * (4 + 3*k)^2 * ((E / δ)^(1/21) + (E / δ) / (10^k)^(20/21))`.
-/

namespace Maynard2019PrimesMissingDecimalDigit

open scoped BigOperators

section L2WellSpaced

/-- Elementary rational exponent bound: `10 / 9 ≤ 10 ^ (1 / 21)` (since `10^20 ≤ 9^21`). -/
lemma ten_div_nine_le_ten_rpow : (10 : ℝ) / 9 ≤ (10 : ℝ) ^ ((1 : ℝ) / 21) := by
  have hpow : ((10 : ℝ) / 9) ^ (21 : ℕ) ≤ ((10 : ℝ) ^ ((1 : ℝ) / 21)) ^ (21 : ℕ) := by
    rw [← Real.rpow_natCast ((10 : ℝ) ^ ((1 : ℝ) / 21)) 21,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10)]
    have h1 : (1 : ℝ) / 21 * (21 : ℕ) = (1 : ℝ) := by norm_num
    rw [h1, Real.rpow_one, div_pow, div_le_iff₀ (by positivity : (0 : ℝ) < (9 : ℝ) ^ 21)]
    have hnat : (10 : ℕ) ^ 20 ≤ 9 ^ 21 := by decide
    have hR : ((10 : ℝ) ^ 20) ≤ (9 : ℝ) ^ 21 := by exact_mod_cast hnat
    have h21 : (10 : ℝ) ^ 21 = 10 * (10 : ℝ) ^ 20 := by ring
    linarith
  exact le_of_pow_le_pow_left₀ (by norm_num : 21 ≠ 0) (by positivity) hpow

/-- `(10 / 9)^k ≤ (10^k)^(1/21)` for every `k : ℕ`. -/
lemma ten_div_nine_pow_le_rpow (k : ℕ) :
    ((10 : ℝ) / 9) ^ k ≤ ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 21) := by
  have h10k : ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 21) = ((10 : ℝ) ^ ((1 : ℝ) / 21)) ^ k := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (10 : ℝ) k,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10),
      mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10), Real.rpow_natCast]
  rw [h10k]
  exact pow_le_pow_left₀ (by norm_num) ten_div_nine_le_ten_rpow k

/-- Exact `L²` grid identity for `F10 a₀ k` via discrete Parseval:
`∑ a ∈ Finset.range (10 ^ k), F10 a₀ k (a / 10^k)^2 = (10 / 9)^k`. -/
theorem sum_F10_sq_grid_eq {a₀ : ℕ} (ha₀ : a₀ < 10) (k : ℕ) :
    ∑ a ∈ Finset.range (10 ^ k), (F10 a₀ k ((a : ℝ) / ((10 ^ k : ℕ) : ℝ))) ^ 2 =
      ((10 : ℝ) / 9) ^ k := by
  set N : ℕ := 10 ^ k
  have hNpos : 0 < N := pow_pos (by norm_num) k
  let c : ℕ → ℂ := fun n => if n ∈ digitSet10 a₀ k then 1 else 0
  have hparseval := discrete_parseval hNpos c
  have hnorm_eq : ∀ a ∈ Finset.range N,
      ‖∑ n ∈ Finset.range N, c n * e (-(((a * n : ℕ) : ℝ) / (N : ℝ)))‖ =
        ‖digitSum10 a₀ k ((a : ℝ) / (N : ℝ))‖ := by
    intro a _
    have hconj_eq :
        starRingEnd ℂ (∑ n ∈ Finset.range N, c n * e (-(((a * n : ℕ) : ℝ) / (N : ℝ)))) =
          digitSum10 a₀ k ((a : ℝ) / (N : ℝ)) := by
      rw [map_sum]
      have hterm : ∀ n ∈ Finset.range N,
          starRingEnd ℂ (c n * e (-(((a * n : ℕ) : ℝ) / (N : ℝ)))) =
            if n ∈ digitSet10 a₀ k then e ((n : ℝ) * ((a : ℝ) / (N : ℝ))) else 0 := by
        intro n _
        dsimp only [c]
        split_ifs with hn
        · rw [one_mul]
          unfold e
          rw [← Complex.exp_conj]
          refine congrArg Complex.exp ?_
          simp [Complex.conj_I, map_ofNat]
          ring
        · simp
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
      unfold digitSum10
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext n
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨fun h => h.2, fun h => ⟨(mem_digitSet10_iff.mp h).1, h⟩⟩
    rw [← hconj_eq, Complex.norm_conj]
  have hsum_c : ∑ n ∈ Finset.range N, ‖c n‖ ^ 2 = (9 : ℝ) ^ k := by
    have hterm : ∀ n ∈ Finset.range N, ‖c n‖ ^ 2 = if n ∈ digitSet10 a₀ k then (1 : ℝ) else 0 := by
      intro n _; dsimp only [c]; split_ifs <;> simp
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hfilt : (Finset.range N).filter (fun n => n ∈ digitSet10 a₀ k) = digitSet10 a₀ k := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨fun h => h.2, fun h => ⟨(mem_digitSet10_iff.mp h).1, h⟩⟩
    rw [hfilt, card_digitSet10 ha₀ k]
    push_cast; rfl
  have hsum_ds :
      ∑ a ∈ Finset.range N, ‖digitSum10 a₀ k ((a : ℝ) / (N : ℝ))‖ ^ 2 =
        (N : ℝ) * (9 : ℝ) ^ k := by
    rw [← hsum_c, ← hparseval]
    refine Finset.sum_congr rfl (fun a ha => by rw [hnorm_eq a ha])
  have hF_sq : ∀ a ∈ Finset.range N,
      (F10 a₀ k ((a : ℝ) / (N : ℝ))) ^ 2 =
        ‖digitSum10 a₀ k ((a : ℝ) / (N : ℝ))‖ ^ 2 / ((9 : ℝ) ^ k) ^ 2 := by
    intro a _; unfold F10; rw [div_pow]
  rw [Finset.sum_congr rfl hF_sq, ← Finset.sum_div, hsum_ds]
  have h9ne : (9 : ℝ) ^ k ≠ 0 := by positivity
  dsimp [N]
  push_cast
  rw [div_pow]
  field_simp [h9ne]

/-- Binned `L²` well-spaced bound for `F10 a₀ k` on any `δ`-separated family `(S, x)` (`k ≥ 1`, `δ > 0`). -/
lemma sum_F10_sq_well_spaced_binned {ι : Type*} [DecidableEq ι] {a₀ : ℕ} (ha₀ : a₀ < 10)
    {k : ℕ} (hk : 1 ≤ k) {δ : ℝ} (hδ : 0 < δ)
    (S : Finset ι) (x : ι → ℝ)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → δ ≤ distInt (x i - x j)) :
    ∑ i ∈ S, (F10 a₀ k (x i)) ^ 2 ≤
      4 * (4 + 3 * (k : ℝ)) ^ 2 * (1 / (δ * (10 : ℝ) ^ k) + 1) *
        ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 21) := by
  classical
  set N : ℕ := 10 ^ k
  have hNpos : (0 : ℝ) < (N : ℝ) := by dsimp [N]; positivity
  have hNcast : (N : ℝ) = (10 : ℝ) ^ k := by dsimp [N]; push_cast; rfl
  have hNge4 : 4 ≤ N := by
    have : 10 ≤ 10 ^ k := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hk)
    dsimp [N]; omega
  let bin : ι → ℕ := fun i => Nat.floor ((N : ℝ) * Int.fract (x i))
  have hbin_lt : ∀ i, bin i < N := by
    intro i
    have hlt : (N : ℝ) * Int.fract (x i) < (N : ℝ) := by
      have hf := Int.fract_lt_one (x i)
      nlinarith
    exact (Nat.floor_lt (mul_nonneg hNpos.le (Int.fract_nonneg (x i)))).mpr hlt
  have hbin_mem : ∀ i,
      (bin i : ℝ) / (N : ℝ) ≤ Int.fract (x i) ∧ Int.fract (x i) < ((bin i : ℝ) + 1) / (N : ℝ) := by
    intro i
    have hnn : 0 ≤ (N : ℝ) * Int.fract (x i) := mul_nonneg hNpos.le (Int.fract_nonneg (x i))
    constructor
    · rw [div_le_iff₀ hNpos, mul_comm]
      exact Nat.floor_le hnn
    · rw [lt_div_iff₀ hNpos, mul_comm]
      exact Nat.lt_floor_add_one _
  let M_bin : ℕ := Nat.floor ((1 / (N : ℝ)) / δ) + 1
  have hbin_card : ∀ b ∈ Finset.range N, (S.filter (fun i => bin i = b)).card ≤ M_bin := by
    intro b _
    set T := S.filter (fun i => bin i = b)
    have hsub : ∀ i ∈ T,
        Int.fract (x i) ∈ Set.Ico ((b : ℝ) / (N : ℝ)) (((b : ℝ) + 1) / (N : ℝ)) := by
      intro i hi
      have hbi : bin i = b := (Finset.mem_filter.mp hi).2
      have hm := hbin_mem i
      rw [hbi] at hm
      exact hm
    have hTsep : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → δ ≤ |Int.fract (x i) - Int.fract (x j)| := by
      intro i hi j hj hne
      have h1 := hsep i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 hne
      have h2 : distInt (x i - x j) = distInt (Int.fract (x i) - Int.fract (x j)) := by
        have hfl : x i - x j = (Int.fract (x i) - Int.fract (x j)) +
            (((⌊x i⌋ : ℤ) - (⌊x j⌋ : ℤ) : ℤ) : ℝ) := by
          simp only [Int.fract, Int.cast_sub]; ring
        rw [hfl, distInt_add_int]
      rw [h2] at h1
      exact h1.trans (by simpa using distInt_le_abs_sub_int (Int.fract (x i) - Int.fract (x j)) 0)
    -- Map each i ∈ T to floor((fract(x i) - b/N) / δ) ∈ range M_bin
    let slot : ι → ℕ := fun i => Nat.floor ((Int.fract (x i) - (b : ℝ) / (N : ℝ)) / δ)
    have hslot_lt : ∀ i ∈ T, slot i < M_bin := by
      intro i hi
      have hbi := hsub i hi
      have hlt : (Int.fract (x i) - (b : ℝ) / (N : ℝ)) / δ < (1 / (N : ℝ)) / δ := by
        refine div_lt_div_of_pos_right ?_ hδ
        have hdiff : ((b : ℝ) + 1) / (N : ℝ) - (b : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by ring
        linarith [hbi.2]
      have hle : slot i ≤ Nat.floor ((1 / (N : ℝ)) / δ) := Nat.floor_mono hlt.le
      dsimp [M_bin]; omega
    have hslot_inj : Set.InjOn slot T := by
      intro i hi j hj hseq
      by_contra hne
      have hbi := hsub i hi
      have hbj := hsub j hj
      have hi_nn : 0 ≤ (Int.fract (x i) - (b : ℝ) / (N : ℝ)) / δ :=
        div_nonneg (by linarith [hbi.1]) hδ.le
      have hj_nn : 0 ≤ (Int.fract (x j) - (b : ℝ) / (N : ℝ)) / δ :=
        div_nonneg (by linarith [hbj.1]) hδ.le
      have h1i : (slot i : ℝ) ≤ (Int.fract (x i) - (b : ℝ) / (N : ℝ)) / δ := Nat.floor_le hi_nn
      have h2i : (Int.fract (x i) - (b : ℝ) / (N : ℝ)) / δ < (slot i : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have h1j : (slot j : ℝ) ≤ (Int.fract (x j) - (b : ℝ) / (N : ℝ)) / δ := Nat.floor_le hj_nn
      have h2j : (Int.fract (x j) - (b : ℝ) / (N : ℝ)) / δ < (slot j : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      rw [hseq] at h1i h2i
      have hdiff_lt : |Int.fract (x i) - Int.fract (x j)| < δ := by
        have hlt1 : (Int.fract (x i) - Int.fract (x j)) / δ < 1 := by
          have : (Int.fract (x i) - Int.fract (x j)) / δ =
              (Int.fract (x i) - (b : ℝ) / (N : ℝ)) / δ -
                (Int.fract (x j) - (b : ℝ) / (N : ℝ)) / δ := by ring
          linarith
        have hlt2 : -1 < (Int.fract (x i) - Int.fract (x j)) / δ := by
          have : (Int.fract (x i) - Int.fract (x j)) / δ =
              (Int.fract (x i) - (b : ℝ) / (N : ℝ)) / δ -
                (Int.fract (x j) - (b : ℝ) / (N : ℝ)) / δ := by ring
          linarith
        rw [abs_lt]
        constructor
        · have := (lt_div_iff₀ hδ).mp hlt2; linarith
        · have := (div_lt_iff₀ hδ).mp hlt1; linarith
      linarith [hTsep i hi j hj hne]
    calc T.card = (T.image slot).card := (Finset.card_image_of_injOn hslot_inj).symm
      _ ≤ (Finset.range M_bin).card := Finset.card_le_card (fun s hs => by
          rcases Finset.mem_image.mp hs with ⟨i, hi, rfl⟩
          exact Finset.mem_range.mpr (hslot_lt i hi))
      _ = M_bin := Finset.card_range M_bin
  -- Pick maximizing representative in each nonempty bin
  let B : Finset ℕ := (Finset.range N).filter (fun b => (S.filter (fun i => bin i = b)).Nonempty)
  let rep : ∀ b ∈ B, ι := fun b hb =>
    Classical.choose (Finset.exists_max_image (S.filter (fun i => bin i = b))
      (fun i => (F10 a₀ k (x i)) ^ 2) (Finset.mem_filter.mp hb).2)
  have hrep_spec : ∀ b (hb : b ∈ B),
      rep b hb ∈ S.filter (fun i => bin i = b) ∧
      ∀ i ∈ S.filter (fun i => bin i = b), (F10 a₀ k (x i)) ^ 2 ≤ (F10 a₀ k (x (rep b hb))) ^ 2 :=
    fun b hb => Classical.choose_spec (Finset.exists_max_image (S.filter (fun i => bin i = b))
      (fun i => (F10 a₀ k (x i)) ^ 2) (Finset.mem_filter.mp hb).2)
  let val : ℕ → ℝ := fun b => if hb : b ∈ B then (F10 a₀ k (x (rep b hb))) ^ 2 else 0
  have hsum_le_B : ∑ i ∈ S, (F10 a₀ k (x i)) ^ 2 ≤ (M_bin : ℝ) * ∑ b ∈ B, val b := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := bin) (t := Finset.range N)
      (fun i _ => Finset.mem_range.mpr (hbin_lt i))]
    have hsplitB :
        ∑ b ∈ Finset.range N, ∑ i ∈ S.filter (fun i => bin i = b), (F10 a₀ k (x i)) ^ 2 =
          ∑ b ∈ B, ∑ i ∈ S.filter (fun i => bin i = b), (F10 a₀ k (x i)) ^ 2 := by
      dsimp [B]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      split_ifs with hne
      · rfl
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    rw [hsplitB, Finset.mul_sum]
    refine Finset.sum_le_sum (fun b hb => ?_)
    have hmax := (hrep_spec b hb).2
    have hcard : ((S.filter (fun i => bin i = b)).card : ℝ) ≤ (M_bin : ℝ) := by
      exact_mod_cast hbin_card b (Finset.mem_filter.mp hb).1
    have hval_eq : val b = (F10 a₀ k (x (rep b hb))) ^ 2 := by dsimp [val]; simp only [hb, ↓reduceDIte]
    rw [hval_eq]
    calc ∑ i ∈ S.filter (fun i => bin i = b), (F10 a₀ k (x i)) ^ 2
        ≤ ∑ _i ∈ S.filter (fun i => bin i = b), (F10 a₀ k (x (rep b hb))) ^ 2 :=
          Finset.sum_le_sum hmax
      _ = ((S.filter (fun i => bin i = b)).card : ℝ) * (F10 a₀ k (x (rep b hb))) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (M_bin : ℝ) * (F10 a₀ k (x (rep b hb))) ^ 2 :=
          mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
  -- Split B into 4 classes of circularly 2-separated bins
  let B0 := B.filter (fun b => b % 2 = 0 ∧ b < N - 2)
  let B1 := B.filter (fun b => b % 2 = 1 ∧ b < N - 2)
  let B2 := B.filter (fun b => b = N - 2)
  let B3 := B.filter (fun b => b = N - 1)
  have hBsplit : ∑ b ∈ B, val b ≤
      ∑ b ∈ B0, val b + ∑ b ∈ B1, val b + ∑ b ∈ B2, val b + ∑ b ∈ B3, val b := by
    have hval_nn : ∀ b, 0 ≤ val b := fun b => by dsimp [val]; split_ifs <;> positivity
    have hsub : B ⊆ ((B0 ∪ B1) ∪ B2) ∪ B3 := by
      intro b hb
      have hblt : b < N := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
      simp only [B0, B1, B2, B3, Finset.mem_union, Finset.mem_filter]
      by_cases h1 : b = N - 1
      · exact Or.inr ⟨hb, h1⟩
      · by_cases h2 : b = N - 2
        · exact Or.inl (Or.inr ⟨hb, h2⟩)
        · by_cases hp : b % 2 = 0
          · exact Or.inl (Or.inl (Or.inl ⟨hb, hp, by omega⟩))
          · exact Or.inl (Or.inl (Or.inr ⟨hb, by omega, by omega⟩))
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun b _ _ => hval_nn b)
    have hu1 := Finset.sum_union_inter (s₁ := (B0 ∪ B1) ∪ B2) (s₂ := B3) (f := val)
    have hu2 := Finset.sum_union_inter (s₁ := B0 ∪ B1) (s₂ := B2) (f := val)
    have hu3 := Finset.sum_union_inter (s₁ := B0) (s₂ := B1) (f := val)
    have hi1 : 0 ≤ ∑ b ∈ ((B0 ∪ B1) ∪ B2) ∩ B3, val b := Finset.sum_nonneg fun b _ => hval_nn b
    have hi2 : 0 ≤ ∑ b ∈ (B0 ∪ B1) ∩ B2, val b := Finset.sum_nonneg fun b _ => hval_nn b
    have hi3 : 0 ≤ ∑ b ∈ B0 ∩ B1, val b := Finset.sum_nonneg fun b _ => hval_nn b
    linarith
  let y : ℕ → ℝ := fun b => if hb : b ∈ B then x (rep b hb) else 0
  have hclass_bound : ∀ C : Finset ℕ, C ⊆ B →
      (∀ b₁ ∈ C, ∀ b₂ ∈ C, b₁ ≠ b₂ →
        (b₁ + 2 ≤ b₂ ∨ b₂ + 2 ≤ b₁) ∧ b₁ + 2 ≤ b₂ + N ∧ b₂ + 2 ≤ b₁ + N) →
      ∑ b ∈ C, val b ≤ (4 + 3 * (k : ℝ)) ^ 2 * ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 21) := by
    intro C hCB hCsep
    have hval_y : ∑ b ∈ C, val b = ∑ b ∈ C, (F10 a₀ k (y b)) ^ 2 := by
      refine Finset.sum_congr rfl (fun b hb => ?_)
      have hbB := hCB hb
      dsimp [val, y]
      simp only [hbB, ↓reduceDIte]
    rw [hval_y]
    have hsepC : ∀ b₁ ∈ C, ∀ b₂ ∈ C, b₁ ≠ b₂ → 1 / (10 : ℝ) ^ k ≤ distInt (y b₁ - y b₂) := by
      intro b₁ hb₁ b₂ hb₂ hne
      have hb₁B := hCB hb₁
      have hb₂B := hCB hb₂
      simp only [y, hb₁B, hb₂B, ↓reduceDIte]
      have hfl : x (rep b₁ hb₁B) - x (rep b₂ hb₂B) =
          (Int.fract (x (rep b₁ hb₁B)) - Int.fract (x (rep b₂ hb₂B))) +
            (((⌊x (rep b₁ hb₁B)⌋ : ℤ) - (⌊x (rep b₂ hb₂B)⌋ : ℤ) : ℤ) : ℝ) := by
        simp only [Int.fract, Int.cast_sub]; ring
      rw [hfl, distInt_add_int]
      have hbin1 : bin (rep b₁ hb₁B) = b₁ := (Finset.mem_filter.mp (hrep_spec b₁ hb₁B).1).2
      have hbin2 : bin (rep b₂ hb₂B) = b₂ := (Finset.mem_filter.mp (hrep_spec b₂ hb₂B).1).2
      have hm1 := hbin_mem (rep b₁ hb₁B); rw [hbin1] at hm1
      have hm2 := hbin_mem (rep b₂ hb₂B); rw [hbin2] at hm2
      have hgap := hCsep b₁ hb₁ b₂ hb₂ hne
      rw [← hNcast]
      have le_dist_Icc : ∀ t : ℝ, 1 / (N : ℝ) ≤ t → t ≤ 1 - 1 / (N : ℝ) →
          1 / (N : ℝ) ≤ distInt t := by
        intro t ht1 ht2
        unfold distInt
        have h0 : round t = 0 ∨ round t = 1 := by
          have hr1 : (round t : ℝ) ≤ t + 1 / 2 := by
            have := abs_sub_round t; rw [abs_le] at this; linarith
          have hr2 : t - 1 / 2 ≤ (round t : ℝ) := by
            have := abs_sub_round t; rw [abs_le] at this; linarith
          have hlo : (-1 : ℝ) < (round t : ℝ) := by
            have : (0 : ℝ) < 1 / (N : ℝ) := by positivity
            linarith
          have hhi : (round t : ℝ) < 2 := by
            have : (0 : ℝ) < 1 / (N : ℝ) := by positivity
            linarith
          have hloZ : (-1 : ℤ) < round t := by exact_mod_cast hlo
          have hhiZ : round t < 2 := by exact_mod_cast hhi
          omega
        rcases h0 with h0 | h1
        · rw [h0, Int.cast_zero, sub_zero, abs_of_nonneg (le_trans (by positivity) ht1)]
          exact ht1
        · rw [h1, Int.cast_one, abs_of_nonpos (by linarith [show (0 : ℝ) < 1 / (N : ℝ) by positivity])]
          linarith
      rcases hgap.1 with h12 | h21
      · rw [← distInt_neg, neg_sub]
        refine le_dist_Icc _ ?_ ?_
        · have hle : (b₁ : ℝ) + 2 ≤ (b₂ : ℝ) := by exact_mod_cast h12
          have : ((b₁ : ℝ) + 1) / (N : ℝ) + 1 / (N : ℝ) ≤ (b₂ : ℝ) / (N : ℝ) := by
            rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) hNpos.le
          linarith [hm1.2, hm2.1]
        · have hle : (b₂ : ℝ) + 2 ≤ (b₁ : ℝ) + (N : ℝ) := by exact_mod_cast hgap.2.2
          have : ((b₂ : ℝ) + 1) / (N : ℝ) - (b₁ : ℝ) / (N : ℝ) ≤ 1 - 1 / (N : ℝ) := by
            rw [← sub_div, show 1 - 1 / (N : ℝ) = ((N : ℝ) - 1) / (N : ℝ) by field_simp [hNpos.ne']]
            exact div_le_div_of_nonneg_right (by linarith) hNpos.le
          linarith [hm1.1, hm2.2]
      · refine le_dist_Icc _ ?_ ?_
        · have hle : (b₂ : ℝ) + 2 ≤ (b₁ : ℝ) := by exact_mod_cast h21
          have : ((b₂ : ℝ) + 1) / (N : ℝ) + 1 / (N : ℝ) ≤ (b₁ : ℝ) / (N : ℝ) := by
            rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) hNpos.le
          linarith [hm2.2, hm1.1]
        · have hle : (b₁ : ℝ) + 2 ≤ (b₂ : ℝ) + (N : ℝ) := by exact_mod_cast hgap.2.1
          have : ((b₁ : ℝ) + 1) / (N : ℝ) - (b₂ : ℝ) / (N : ℝ) ≤ 1 - 1 / (N : ℝ) := by
            rw [← sub_div, show 1 - 1 / (N : ℝ) = ((N : ℝ) - 1) / (N : ℝ) by field_simp [hNpos.ne']]
            exact div_le_div_of_nonneg_right (by linarith) hNpos.le
          linarith [hm2.1, hm1.2]
    refine (sum_F10_sq_well_spaced_sharp ha₀ k C y hsepC).trans ?_
    exact mul_le_mul_of_nonneg_left (ten_div_nine_pow_le_rpow k) (by positivity)
  have hB0 := hclass_bound B0 (Finset.filter_subset _ _) (fun b₁ h1 b₂ h2 hne => by
    simp only [B0, Finset.mem_filter] at h1 h2; omega)
  have hB1 := hclass_bound B1 (Finset.filter_subset _ _) (fun b₁ h1 b₂ h2 hne => by
    simp only [B1, Finset.mem_filter] at h1 h2; omega)
  have hB2 := hclass_bound B2 (Finset.filter_subset _ _) (fun b₁ h1 b₂ h2 hne => by
    simp only [B2, Finset.mem_filter] at h1 h2; omega)
  have hB3 := hclass_bound B3 (Finset.filter_subset _ _) (fun b₁ h1 b₂ h2 hne => by
    simp only [B3, Finset.mem_filter] at h1 h2; omega)
  have hM_le : (M_bin : ℝ) ≤ 1 / (δ * (10 : ℝ) ^ k) + 1 := by
    have hfl : (Nat.floor ((1 / (N : ℝ)) / δ) : ℝ) ≤ (1 / (N : ℝ)) / δ :=
      Nat.floor_le (by positivity)
    have heq : (1 / (N : ℝ)) / δ = 1 / (δ * (10 : ℝ) ^ k) := by
      rw [hNcast]; field_simp [hδ.ne']
    push_cast [M_bin]
    linarith
  calc ∑ i ∈ S, (F10 a₀ k (x i)) ^ 2
      ≤ (M_bin : ℝ) * ∑ b ∈ B, val b := hsum_le_B
    _ ≤ (M_bin : ℝ) * (4 * ((4 + 3 * (k : ℝ)) ^ 2 * ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 21))) := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        linarith [hBsplit, hB0, hB1, hB2, hB3]
    _ ≤ (1 / (δ * (10 : ℝ) ^ k) + 1) *
          (4 * ((4 + 3 * (k : ℝ)) ^ 2 * ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 21))) :=
        mul_le_mul_of_nonneg_right hM_le (by positivity)
    _ = 4 * (4 + 3 * (k : ℝ)) ^ 2 * (1 / (δ * (10 : ℝ) ^ k) + 1) *
          ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 21) := by ring

/-- Unified `L²` large-sieve bound for `F10 a₀ k` on any `δ`-separated set `(S, x)` (`0 < δ ≤ 1`, `k ≥ 1`). -/
theorem sum_F10_sq_well_spaced_any_sep {ι : Type*} [DecidableEq ι] {a₀ : ℕ} (ha₀ : a₀ < 10)
    {k : ℕ} (hk : 1 ≤ k) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (S : Finset ι) (x : ι → ℝ)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → δ ≤ distInt (x i - x j)) :
    ∑ i ∈ S, (F10 a₀ k (x i)) ^ 2 ≤
      64 * (4 + 3 * (k : ℝ)) ^ 2 *
        ((1 / δ) ^ ((1 : ℝ) / 21) + (1 / δ) / ((10 ^ k : ℕ) : ℝ) ^ ((20 : ℝ) / 21)) := by
  by_cases hbig : 1 / δ ≤ (10 : ℝ) ^ k
  · have hex : ∃ k₁ : ℕ, 1 ≤ k₁ ∧ k₁ ≤ k ∧ 1 / δ ≤ (10 : ℝ) ^ k₁ ∧
        (10 : ℝ) ^ k₁ ≤ 10 * (1 / δ) := by
      have hne : ((Finset.Icc 1 k).filter (fun m => 1 / δ ≤ (10 : ℝ) ^ m)).Nonempty :=
        ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk, le_rfl⟩, hbig⟩⟩
      let k₁ := ((Finset.Icc 1 k).filter (fun m => 1 / δ ≤ (10 : ℝ) ^ m)).min' hne
      have hk₁_mem := Finset.min'_mem _ hne
      rcases Finset.mem_filter.mp hk₁_mem with ⟨hk₁_Icc, hk₁_ge⟩
      rcases Finset.mem_Icc.mp hk₁_Icc with ⟨hk₁_1, hk₁_k⟩
      refine ⟨k₁, hk₁_1, hk₁_k, hk₁_ge, ?_⟩
      by_cases h1 : k₁ = 1
      · rw [h1, pow_one]
        have : 1 ≤ 1 / δ := (one_le_div hδ).mpr hδ1
        linarith
      · have hprev_not : k₁ - 1 ∉ (Finset.Icc 1 k).filter (fun m => 1 / δ ≤ (10 : ℝ) ^ m) := by
          intro hm; have := Finset.min'_le _ _ hm; omega
        have hprev_lt : (10 : ℝ) ^ (k₁ - 1) < 1 / δ := by
          by_contra hge; push Not at hge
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
    have hpref : ∑ i ∈ S, (F10 a₀ k (x i)) ^ 2 ≤ ∑ i ∈ S, (F10 a₀ k₁ (x i)) ^ 2 :=
      Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ (F10_nonneg a₀ k _) (F10_le_prefix ha₀ hk₁_k (x i)) 2)
    have hsharp := (sum_F10_sq_well_spaced_sharp ha₀ k₁ S x hsep1).trans
      (mul_le_mul_of_nonneg_left (ten_div_nine_pow_le_rpow k₁) (by positivity))
    have hk₁R : (k₁ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk₁_k
    have h10_21 : (10 : ℝ) ^ ((1 : ℝ) / 21) ≤ 2 := by
      have hpow : ((10 : ℝ) ^ ((1 : ℝ) / 21)) ^ (21 : ℕ) ≤ (2 : ℝ) ^ (21 : ℕ) := by
        rw [← Real.rpow_natCast ((10 : ℝ) ^ ((1 : ℝ) / 21)) 21,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10)]
        have h1 : (1 : ℝ) / 21 * (21 : ℕ) = 1 := by norm_num
        rw [h1, Real.rpow_one]
        norm_num
      exact le_of_pow_le_pow_left₀ (by norm_num : 21 ≠ 0) (by norm_num) hpow
    have hrpow : ((10 ^ k₁ : ℕ) : ℝ) ^ ((1 : ℝ) / 21) ≤ 2 * (1 / δ) ^ ((1 : ℝ) / 21) := by
      calc ((10 ^ k₁ : ℕ) : ℝ) ^ ((1 : ℝ) / 21)
          = ((10 : ℝ) ^ k₁) ^ ((1 : ℝ) / 21) := by push_cast; rfl
        _ ≤ (10 * (1 / δ)) ^ ((1 : ℝ) / 21) := Real.rpow_le_rpow (by positivity) hk₁_le (by norm_num)
        _ = (10 : ℝ) ^ ((1 : ℝ) / 21) * (1 / δ) ^ ((1 : ℝ) / 21) := Real.mul_rpow (by norm_num) (by positivity)
        _ ≤ 2 * (1 / δ) ^ ((1 : ℝ) / 21) := mul_le_mul_of_nonneg_right h10_21 (by positivity)
    have hfk : (4 + 3 * (k₁ : ℝ)) ^ 2 ≤ (4 + 3 * (k : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    calc ∑ i ∈ S, (F10 a₀ k (x i)) ^ 2
        ≤ (4 + 3 * (k₁ : ℝ)) ^ 2 * ((10 ^ k₁ : ℕ) : ℝ) ^ ((1 : ℝ) / 21) := hpref.trans hsharp
      _ ≤ (4 + 3 * (k : ℝ)) ^ 2 * (2 * (1 / δ) ^ ((1 : ℝ) / 21)) :=
          mul_le_mul hfk hrpow (by positivity) (by positivity)
      _ = 2 * (4 + 3 * (k : ℝ)) ^ 2 * (1 / δ) ^ ((1 : ℝ) / 21) := by ring
      _ ≤ 64 * (4 + 3 * (k : ℝ)) ^ 2 *
            ((1 / δ) ^ ((1 : ℝ) / 21) + (1 / δ) / ((10 ^ k : ℕ) : ℝ) ^ ((20 : ℝ) / 21)) := by
          have hnn1 : 0 ≤ (1 / δ) ^ ((1 : ℝ) / 21) := by positivity
          have hnn2 : 0 ≤ (1 / δ) / ((10 ^ k : ℕ) : ℝ) ^ ((20 : ℝ) / 21) := by positivity
          have hsq : 0 ≤ (4 + 3 * (k : ℝ)) ^ 2 := by positivity
          nlinarith
  · push Not at hbig
    have hbin := sum_F10_sq_well_spaced_binned ha₀ hk hδ S x hsep
    have hgt1 : 1 ≤ 1 / (δ * (10 : ℝ) ^ k) := by
      rw [le_div_iff₀ (by positivity), one_mul]
      have := (lt_div_iff₀ hδ).mp hbig
      linarith
    have hfactor : 1 / (δ * (10 : ℝ) ^ k) + 1 ≤ 2 * (1 / (δ * (10 : ℝ) ^ k)) := by linarith
    have hexp_split :
        (1 / (δ * (10 : ℝ) ^ k)) * ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 21) =
        (1 / δ) / ((10 ^ k : ℕ) : ℝ) ^ ((20 : ℝ) / 21) := by
      have hcast : ((10 ^ k : ℕ) : ℝ) = (10 : ℝ) ^ k := by push_cast; rfl
      have hsum : ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 21) * ((10 ^ k : ℕ) : ℝ) ^ ((20 : ℝ) / 21) =
          (10 : ℝ) ^ k := by
        rw [← Real.rpow_add (by positivity)]
        norm_num [hcast]
      have h20pos : (0 : ℝ) < ((10 ^ k : ℕ) : ℝ) ^ ((20 : ℝ) / 21) := by positivity
      rw [one_div, inv_mul_eq_div, div_eq_div_iff (by positivity) h20pos.ne']
      calc ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 21) * ((10 ^ k : ℕ) : ℝ) ^ ((20 : ℝ) / 21)
          = (10 : ℝ) ^ k := hsum
        _ = (1 / δ) * (δ * (10 : ℝ) ^ k) := by field_simp [hδ.ne']
    calc ∑ i ∈ S, (F10 a₀ k (x i)) ^ 2
        ≤ 4 * (4 + 3 * (k : ℝ)) ^ 2 * (1 / (δ * (10 : ℝ) ^ k) + 1) *
            ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 21) := hbin
      _ ≤ 4 * (4 + 3 * (k : ℝ)) ^ 2 * (2 * (1 / (δ * (10 : ℝ) ^ k))) *
            ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 21) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfactor (by positivity)) (by positivity)
      _ = 8 * (4 + 3 * (k : ℝ)) ^ 2 * ((1 / δ) / ((10 ^ k : ℕ) : ℝ) ^ ((20 : ℝ) / 21)) := by
          have : 4 * (4 + 3 * (k : ℝ)) ^ 2 * (2 * (1 / (δ * (10 : ℝ) ^ k))) *
              ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 21) =
            8 * (4 + 3 * (k : ℝ)) ^ 2 *
              ((1 / (δ * (10 : ℝ) ^ k)) * ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 21)) := by ring
          rw [this, hexp_split]
      _ ≤ 64 * (4 + 3 * (k : ℝ)) ^ 2 *
            ((1 / δ) ^ ((1 : ℝ) / 21) + (1 / δ) / ((10 ^ k : ℕ) : ℝ) ^ ((20 : ℝ) / 21)) := by
          have hnn1 : 0 ≤ (1 / δ) ^ ((1 : ℝ) / 21) := by positivity
          have hnn2 : 0 ≤ (1 / δ) / ((10 ^ k : ℕ) : ℝ) ^ ((20 : ℝ) / 21) := by positivity
          have hsq : 0 ≤ (4 + 3 * (k : ℝ)) ^ 2 := by positivity
          nlinarith

/-- On a `10^k`-grid (`e₁ ≤ k`, `E < 10^e₁`), summing `F10 a₀ e₁ (b / 10^e₁)^2` over
`b ∈ arcGridPts (10^k) E θ` gives at most `3 * (10^e₁)^(1/21)`. -/
lemma sum_arcGridPts_F10_sq_mod_pow10_le {a₀ k e₁ E : ℕ} (ha₀ : a₀ < 10)
    (he_le : e₁ ≤ k) (hE_lt : E < 10 ^ e₁) (θ : ℝ) :
    ∑ b ∈ arcGridPts (10 ^ k) E θ, (F10 a₀ e₁ ((b : ℝ) / ((10 ^ e₁ : ℕ) : ℝ))) ^ 2 ≤
      3 * ((10 ^ e₁ : ℕ) : ℝ) ^ ((1 : ℝ) / 21) := by
  classical
  set Y : ℕ := 10 ^ k
  set R : ℕ := 10 ^ e₁
  have hYpos : (0 : ℝ) < (Y : ℝ) := by dsimp [Y]; positivity
  have hRpos : 0 < R := pow_pos (by norm_num) e₁
  have hR_dvd_Y : R ∣ Y := pow_dvd_pow 10 he_le
  have hfiber : ∀ h ∈ Finset.range R,
      (((arcGridPts Y E θ).filter (fun b => b % R = h)).card : ℝ) ≤ 3 := by
    intro h _
    set S_h := (arcGridPts Y E θ).filter (fun b => b % R = h)
    let kMap : ℕ → ℤ := fun b =>
      ((b : ℤ) - (Y : ℤ) * round ((b : ℝ) / (Y : ℝ) - θ) - (h : ℤ)) / (R : ℤ)
    have hk_eq : ∀ b ∈ S_h,
        (b : ℤ) - (Y : ℤ) * round ((b : ℝ) / (Y : ℝ) - θ) = (R : ℤ) * kMap b + (h : ℤ) := by
      intro b hb
      rcases Finset.mem_filter.mp hb with ⟨_, hmod⟩
      rcases hR_dvd_Y with ⟨qY, hqY⟩
      have hdvd1 : (R : ℤ) ∣ (b : ℤ) - (h : ℤ) := by
        rw [← hmod]
        exact ⟨(b / R : ℕ), by have := Nat.div_add_mod b R; omega⟩
      have hdvd2 : (R : ℤ) ∣ (Y : ℤ) * round ((b : ℝ) / (Y : ℝ) - θ) := by
        refine ⟨(qY : ℤ) * round ((b : ℝ) / (Y : ℝ) - θ), ?_⟩
        push_cast [hqY]; ring
      have hdvd : (R : ℤ) ∣ (b : ℤ) - (Y : ℤ) * round ((b : ℝ) / (Y : ℝ) - θ) - (h : ℤ) := by
        have hrew : (b : ℤ) - (Y : ℤ) * round ((b : ℝ) / (Y : ℝ) - θ) - (h : ℤ) =
            ((b : ℤ) - (h : ℤ)) - (Y : ℤ) * round ((b : ℝ) / (Y : ℝ) - θ) := by ring
        rw [hrew]; exact dvd_sub hdvd1 hdvd2
      dsimp [kMap]; linarith [Int.mul_ediv_cancel' hdvd]
    have hk_close : ∀ b ∈ S_h, |((R : ℤ) * kMap b + (h : ℤ) : ℝ) - (Y : ℝ) * θ| ≤ (E : ℝ) := by
      intro b hb
      rcases Finset.mem_filter.mp hb with ⟨harc, _⟩
      have hdist : |((b : ℝ) / (Y : ℝ) - θ) - (round ((b : ℝ) / (Y : ℝ) - θ) : ℝ)| ≤
          (E : ℝ) / (Y : ℝ) := (Finset.mem_filter.mp harc).2
      have hmul := mul_le_mul_of_nonneg_left hdist hYpos.le
      have hrew1 : (Y : ℝ) * |((b : ℝ) / (Y : ℝ) - θ) - (round ((b : ℝ) / (Y : ℝ) - θ) : ℝ)| =
          |((b : ℝ) - (Y : ℝ) * (round ((b : ℝ) / (Y : ℝ) - θ) : ℝ)) - (Y : ℝ) * θ| := by
        calc (Y : ℝ) * |((b : ℝ) / (Y : ℝ) - θ) - (round ((b : ℝ) / (Y : ℝ) - θ) : ℝ)|
            = |(Y : ℝ)| * |((b : ℝ) / (Y : ℝ) - θ) - (round ((b : ℝ) / (Y : ℝ) - θ) : ℝ)| := by
              rw [abs_of_pos hYpos]
          _ = |(Y : ℝ) * (((b : ℝ) / (Y : ℝ) - θ) - (round ((b : ℝ) / (Y : ℝ) - θ) : ℝ))| :=
              (abs_mul _ _).symm
          _ = |((b : ℝ) - (Y : ℝ) * (round ((b : ℝ) / (Y : ℝ) - θ) : ℝ)) - (Y : ℝ) * θ| := by
              congr 1; field_simp [hYpos.ne']; ring
      rw [hrew1, mul_div_cancel₀ _ hYpos.ne'] at hmul
      have heqR : (b : ℝ) - (Y : ℝ) * (round ((b : ℝ) / (Y : ℝ) - θ) : ℝ) =
          ((R : ℤ) * kMap b + (h : ℤ) : ℝ) := by exact_mod_cast hk_eq b hb
      rwa [heqR] at hmul
    have hk_inj : Set.InjOn kMap S_h := by
      intro b₁ hb₁ b₂ hb₂ hkeq
      have h1 := hk_eq b₁ hb₁
      have h2 := hk_eq b₂ hb₂
      rw [hkeq] at h1
      have hdiff : (b₁ : ℤ) - (b₂ : ℤ) =
          (Y : ℤ) * (round ((b₁ : ℝ) / (Y : ℝ) - θ) - round ((b₂ : ℝ) / (Y : ℝ) - θ)) := by linarith
      have hb1_lt : b₁ < Y := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hb₁).1).1
      have hb2_lt : b₂ < Y := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hb₂).1).1
      set m_diff : ℤ := round ((b₁ : ℝ) / (Y : ℝ) - θ) - round ((b₂ : ℝ) / (Y : ℝ) - θ)
      have hm0 : m_diff = 0 := by
        by_contra hnz
        have h1ge : (1 : ℤ) ≤ |m_diff| := Int.one_le_abs hnz
        have hYle : (Y : ℤ) ≤ |(Y : ℤ) * m_diff| := by
          rw [abs_mul, abs_of_pos (by exact_mod_cast (show 0 < Y by dsimp [Y]; positivity))]; nlinarith
        rw [← hdiff] at hYle
        have hltY : |(b₁ : ℤ) - (b₂ : ℤ)| < (Y : ℤ) := by rw [abs_lt]; constructor <;> omega
        omega
      change m_diff = 0 at hm0
      rw [hm0, mul_zero] at hdiff; omega
    by_cases hemp : S_h = ∅
    · simp [hemp]
    · obtain ⟨b₀, hb₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      have hsub_Icc : S_h.image kMap ⊆ Finset.Icc (kMap b₀ - 1) (kMap b₀ + 1) := by
        intro km hkm
        rcases Finset.mem_image.mp hkm with ⟨b, hb, rfl⟩
        have hc1 := hk_close b hb
        have hc0 := hk_close b₀ hb₀
        have htri : |((R : ℤ) : ℝ) * ((kMap b - kMap b₀ : ℤ) : ℝ)| ≤ 2 * (E : ℝ) := by
          have heq : ((R : ℤ) : ℝ) * ((kMap b - kMap b₀ : ℤ) : ℝ) =
              (((R : ℤ) * kMap b + (h : ℤ) : ℝ) - (Y : ℝ) * θ) -
                (((R : ℤ) * kMap b₀ + (h : ℤ) : ℝ) - (Y : ℝ) * θ) := by push_cast; ring
          rw [heq]; exact (abs_sub _ _).trans (by linarith)
        have hlt2R : |((R : ℤ) : ℝ) * ((kMap b - kMap b₀ : ℤ) : ℝ)| < 2 * (R : ℝ) := by
          have hER : (E : ℝ) < (R : ℝ) := by exact_mod_cast hE_lt
          linarith
        rw [abs_mul, Int.cast_natCast, abs_of_pos (by exact_mod_cast hRpos)] at hlt2R
        have habs_lt2 : |((kMap b - kMap b₀ : ℤ) : ℝ)| < 2 := by
          nlinarith [show (0 : ℝ) < (R : ℝ) by exact_mod_cast hRpos]
        have habsZ : |kMap b - kMap b₀| < 2 := by exact_mod_cast habs_lt2
        rw [Finset.mem_Icc]; rw [abs_lt] at habsZ; omega
      have hcard_nat : S_h.card ≤ 3 := by
        calc S_h.card = (S_h.image kMap).card := (Finset.card_image_of_injOn hk_inj).symm
          _ ≤ (Finset.Icc (kMap b₀ - 1) (kMap b₀ + 1)).card := Finset.card_le_card hsub_Icc
          _ = 3 := by rw [Int.card_Icc]; omega
      exact_mod_cast hcard_nat
  have hpart :
      ∑ b ∈ arcGridPts Y E θ, (F10 a₀ e₁ ((b : ℝ) / (R : ℝ))) ^ 2 =
        ∑ h ∈ Finset.range R,
          (((arcGridPts Y E θ).filter (fun b => b % R = h)).card : ℝ) *
            (F10 a₀ e₁ ((h : ℝ) / (R : ℝ))) ^ 2 := by
    have hpt_per : ∀ b : ℕ,
        F10 a₀ e₁ ((b : ℝ) / (R : ℝ)) = F10 a₀ e₁ (((b % R : ℕ) : ℝ) / (R : ℝ)) := by
      intro b
      set q0 : ℕ := b / R
      set r0 : ℕ := b % R
      have hdiv : (b : ℝ) / (R : ℝ) = (r0 : ℝ) / (R : ℝ) + ((q0 : ℤ) : ℝ) := by
        have hd : b = R * q0 + r0 := (Nat.div_add_mod b R).symm
        have hdR : (b : ℝ) = (R : ℝ) * (q0 : ℝ) + (r0 : ℝ) := by exact_mod_cast hd
        have hRne : (R : ℝ) ≠ 0 := by exact_mod_cast hRpos.ne'
        rw [hdR, Int.cast_natCast]; field_simp [hRne]; ring
      rw [hdiv, F10_periodic]
    have hsum_per :
        ∑ b ∈ arcGridPts Y E θ, (F10 a₀ e₁ ((b : ℝ) / (R : ℝ))) ^ 2 =
          ∑ b ∈ arcGridPts Y E θ, (F10 a₀ e₁ (((b % R : ℕ) : ℝ) / (R : ℝ))) ^ 2 :=
      Finset.sum_congr rfl (fun b _ => by rw [hpt_per b])
    rw [hsum_per]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun b => b % R) (t := Finset.range R)
      (fun b _ => Finset.mem_range.mpr (Nat.mod_lt b hRpos))]
    refine Finset.sum_congr rfl (fun h _ => ?_)
    have hcongr :
        ∑ b ∈ (arcGridPts Y E θ).filter (fun b => b % R = h),
            (F10 a₀ e₁ (((b % R : ℕ) : ℝ) / (R : ℝ))) ^ 2 =
          ∑ _b ∈ (arcGridPts Y E θ).filter (fun b => b % R = h),
            (F10 a₀ e₁ ((h : ℝ) / (R : ℝ))) ^ 2 :=
      Finset.sum_congr rfl (fun b hb => by rw [(Finset.mem_filter.mp hb).2])
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  rw [hpart]
  calc ∑ h ∈ Finset.range R,
        (((arcGridPts Y E θ).filter (fun b => b % R = h)).card : ℝ) *
          (F10 a₀ e₁ ((h : ℝ) / (R : ℝ))) ^ 2
      ≤ ∑ h ∈ Finset.range R, 3 * (F10 a₀ e₁ ((h : ℝ) / (R : ℝ))) ^ 2 :=
        Finset.sum_le_sum (fun h hh => mul_le_mul_of_nonneg_right (hfiber h hh) (sq_nonneg _))
    _ = 3 * ∑ h ∈ Finset.range R, (F10 a₀ e₁ ((h : ℝ) / (R : ℝ))) ^ 2 := by rw [← Finset.mul_sum]
    _ = 3 * ((10 : ℝ) / 9) ^ e₁ := by rw [sum_F10_sq_grid_eq ha₀ e₁]
    _ ≤ 3 * ((10 ^ e₁ : ℕ) : ℝ) ^ ((1 : ℝ) / 21) :=
        mul_le_mul_of_nonneg_left (ten_div_nine_pow_le_rpow e₁) (by norm_num)

/-- **Unified `L²` Hybrid Well-Spaced Bound**:
For any `a₀ < 10`, `1 ≤ k`, `1 ≤ E`, `0 < δ ≤ 1`, and any `δ`-separated family `(S, θ)`,
`∑ i ∈ S, ∑ b ∈ arcGridPts (10^k) E (θ i), F10 a₀ k (b / 10^k)^2 ≤
  80000 * (4 + 3*k)^2 * ((E / δ)^(1/21) + (E / δ) / (10^k)^(20/21))`. -/
theorem hybrid_sq_well_spaced_le {ι : Type*} [DecidableEq ι] {a₀ : ℕ} (ha₀ : a₀ < 10)
    {k E : ℕ} (hk : 1 ≤ k) (hE : 1 ≤ E) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (S : Finset ι) (θ : ι → ℝ)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → δ ≤ distInt (θ i - θ j)) :
    ∑ i ∈ S, ∑ b ∈ arcGridPts (10 ^ k) E (θ i),
        (F10 a₀ k ((b : ℝ) / ((10 ^ k : ℕ) : ℝ))) ^ 2 ≤
      80000 * (4 + 3 * (k : ℝ)) ^ 2 *
        (((E : ℝ) / δ) ^ ((1 : ℝ) / 21) +
          ((E : ℝ) / δ) / ((10 ^ k : ℕ) : ℝ) ^ ((20 : ℝ) / 21)) := by
  classical
  set Y : ℕ := 10 ^ k
  have hY1 : 1 ≤ Y := Nat.one_le_pow k 10 (by norm_num)
  have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY1
  by_cases hlarge : (Y : ℝ) / 10 ≤ (E : ℝ) / δ
  · have hswap :
        ∑ i ∈ S, ∑ b ∈ arcGridPts Y E (θ i), (F10 a₀ k ((b : ℝ) / (Y : ℝ))) ^ 2 =
          ∑ b ∈ Finset.range Y,
            (((S.filter (fun i => distInt ((b : ℝ) / (Y : ℝ) - θ i) ≤ (E : ℝ) / (Y : ℝ))).card : ℝ)) *
              (F10 a₀ k ((b : ℝ) / (Y : ℝ))) ^ 2 := by
      have h1 : ∀ i ∈ S,
          ∑ b ∈ arcGridPts Y E (θ i), (F10 a₀ k ((b : ℝ) / (Y : ℝ))) ^ 2 =
            ∑ b ∈ Finset.range Y,
              if distInt ((b : ℝ) / (Y : ℝ) - θ i) ≤ (E : ℝ) / (Y : ℝ) then
                (F10 a₀ k ((b : ℝ) / (Y : ℝ))) ^ 2
              else 0 := fun i _ => by unfold arcGridPts; rw [Finset.sum_filter]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hswap]
    have hmult_le : ∀ b ∈ Finset.range Y,
        (((S.filter (fun i => distInt ((b : ℝ) / (Y : ℝ) - θ i) ≤ (E : ℝ) / (Y : ℝ))).card : ℝ)) ≤
          96 * ((E : ℝ) / (δ * (Y : ℝ))) := by
      intro b _
      have hc := card_centers_near_point_le (E := E) hY1 hδ S θ hsep ((b : ℝ) / (Y : ℝ))
      have h10 : (1 : ℝ) ≤ 10 * ((E : ℝ) / (δ * (Y : ℝ))) := by
        have hdiv : (1 : ℝ) / 10 ≤ ((E : ℝ) / δ) / (Y : ℝ) := by rw [le_div_iff₀ hYpos]; linarith
        have heq : ((E : ℝ) / δ) / (Y : ℝ) = (E : ℝ) / (δ * (Y : ℝ)) := by ring
        rw [heq] at hdiv; linarith
      have h4 : 4 * (4 * (E : ℝ) / (δ * (Y : ℝ)) + 2) = 16 * ((E : ℝ) / (δ * (Y : ℝ))) + 8 := by ring
      linarith
    have hexp_id :
        ((E : ℝ) / (δ * (Y : ℝ))) * (Y : ℝ) ^ ((1 : ℝ) / 21) =
          ((E : ℝ) / δ) / (Y : ℝ) ^ ((20 : ℝ) / 21) := by
      have hpow_sum : (Y : ℝ) ^ ((1 : ℝ) / 21) * (Y : ℝ) ^ ((20 : ℝ) / 21) = (Y : ℝ) := by
        rw [← Real.rpow_add hYpos]; norm_num
      have h20pos : (0 : ℝ) < (Y : ℝ) ^ ((20 : ℝ) / 21) := by positivity
      rw [div_mul_eq_mul_div, div_eq_div_iff (mul_ne_zero hδ.ne' hYpos.ne') h20pos.ne']
      calc (E : ℝ) * (Y : ℝ) ^ ((1 : ℝ) / 21) * (Y : ℝ) ^ ((20 : ℝ) / 21)
          = (E : ℝ) * ((Y : ℝ) ^ ((1 : ℝ) / 21) * (Y : ℝ) ^ ((20 : ℝ) / 21)) := by ring
        _ = (E : ℝ) * (Y : ℝ) := by rw [hpow_sum]
        _ = (E : ℝ) / δ * (δ * (Y : ℝ)) := by field_simp [hδ.ne']
    calc ∑ b ∈ Finset.range Y,
          (((S.filter (fun i => distInt ((b : ℝ) / (Y : ℝ) - θ i) ≤ (E : ℝ) / (Y : ℝ))).card : ℝ)) *
            (F10 a₀ k ((b : ℝ) / (Y : ℝ))) ^ 2
        ≤ ∑ b ∈ Finset.range Y,
            (96 * ((E : ℝ) / (δ * (Y : ℝ)))) * (F10 a₀ k ((b : ℝ) / (Y : ℝ))) ^ 2 :=
          Finset.sum_le_sum (fun b hb => mul_le_mul_of_nonneg_right (hmult_le b hb) (sq_nonneg _))
      _ = (96 * ((E : ℝ) / (δ * (Y : ℝ)))) *
            ∑ b ∈ Finset.range Y, (F10 a₀ k ((b : ℝ) / (Y : ℝ))) ^ 2 := by rw [← Finset.mul_sum]
      _ = (96 * ((E : ℝ) / (δ * (Y : ℝ)))) * ((10 : ℝ) / 9) ^ k := by rw [sum_F10_sq_grid_eq ha₀ k]
      _ ≤ (96 * ((E : ℝ) / (δ * (Y : ℝ)))) * (Y : ℝ) ^ ((1 : ℝ) / 21) :=
          mul_le_mul_of_nonneg_left (ten_div_nine_pow_le_rpow k) (by positivity)
      _ = 96 * (((E : ℝ) / δ) / (Y : ℝ) ^ ((20 : ℝ) / 21)) := by rw [mul_assoc, hexp_id]
      _ ≤ 80000 * (4 + 3 * (k : ℝ)) ^ 2 *
            (((E : ℝ) / δ) ^ ((1 : ℝ) / 21) + ((E : ℝ) / δ) / (Y : ℝ) ^ ((20 : ℝ) / 21)) := by
          have hk_nn : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
          have h1 : 0 ≤ ((E : ℝ) / δ) ^ ((1 : ℝ) / 21) := by positivity
          have h2 : 0 ≤ ((E : ℝ) / δ) / (Y : ℝ) ^ ((20 : ℝ) / 21) := by positivity
          have hsq : (16 : ℝ) ≤ (4 + 3 * (k : ℝ)) ^ 2 := by nlinarith
          nlinarith
  · push Not at hlarge
    have hE_lt_Y10 : (E : ℝ) < (Y : ℝ) / 10 := by
      have h1 : (E : ℝ) ≤ (E : ℝ) / δ := le_div_self (by positivity) hδ hδ1
      linarith
    have hE_lt_10k1 : E < 10 ^ (k - 1) := by
      have hYeq : (Y : ℝ) = 10 * ((10 ^ (k - 1) : ℕ) : ℝ) := by
        dsimp [Y]; conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
        push_cast; rfl
      have hlt : (E : ℝ) < ((10 ^ (k - 1) : ℕ) : ℝ) := by linarith
      exact_mod_cast hlt
    have hk2 : 2 ≤ k := by
      by_contra hlt2
      have hk1 : k = 1 := by omega
      subst hk1
      simp at hE_lt_10k1
      omega
    have hex_e : ∃ e₁ : ℕ, 1 ≤ e₁ ∧ e₁ < k ∧ E < 10 ^ e₁ ∧ 10 ^ e₁ ≤ 10 * E := by
      have hne : ((Finset.Icc 1 (k - 1)).filter (fun m => E < 10 ^ m)).Nonempty :=
        ⟨k - 1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, hE_lt_10k1⟩⟩
      let e₁ := ((Finset.Icc 1 (k - 1)).filter (fun m => E < 10 ^ m)).min' hne
      have he₁_mem := Finset.min'_mem _ hne
      rcases Finset.mem_filter.mp he₁_mem with ⟨he₁_Icc, he₁_gt⟩
      rcases Finset.mem_Icc.mp he₁_Icc with ⟨he₁_1, he₁_le⟩
      refine ⟨e₁, he₁_1, by omega, he₁_gt, ?_⟩
      by_cases h1 : e₁ = 1
      · rw [h1, pow_one]; omega
      · have hprev_not : e₁ - 1 ∉ (Finset.Icc 1 (k - 1)).filter (fun m => E < 10 ^ m) := by
          intro hm; have := Finset.min'_le _ _ hm; omega
        have hprev_le : 10 ^ (e₁ - 1) ≤ E := by
          by_contra hlt; push Not at hlt
          exact hprev_not (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hlt⟩)
        have hpow : 10 ^ e₁ = 10 * 10 ^ (e₁ - 1) := by
          conv_lhs => rw [show e₁ = (e₁ - 1) + 1 by omega, pow_succ']
        omega
    obtain ⟨e₁, he₁_ge1, he₁_lt_k, hE_lt_10e, h10e_le_10E⟩ := hex_e
    let u₁ : ℕ := k - e₁
    have hu₁_ge1 : 1 ≤ u₁ := by dsimp [u₁]; omega
    have hu₁_add : u₁ + e₁ = k := Nat.sub_add_cancel he₁_lt_k.le
    set S' := S.filter (fun i => (arcGridPts Y E (θ i)).Nonempty)
    have hsum_S' :
        ∑ i ∈ S, ∑ b ∈ arcGridPts Y E (θ i), (F10 a₀ k ((b : ℝ) / (Y : ℝ))) ^ 2 =
          ∑ i ∈ S', ∑ b ∈ arcGridPts Y E (θ i), (F10 a₀ k ((b : ℝ) / (Y : ℝ))) ^ 2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      split_ifs with hne
      · rfl
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    rw [hsum_S']
    let pickB : ∀ i ∈ S', { b : ℕ // b ∈ arcGridPts Y E (θ i) ∧
        ∀ b' ∈ arcGridPts Y E (θ i),
          (F10 a₀ u₁ ((b' : ℝ) / (Y : ℝ))) ^ 2 ≤ (F10 a₀ u₁ ((b : ℝ) / (Y : ℝ))) ^ 2 } := by
      intro i hi
      have hne : (arcGridPts Y E (θ i)).Nonempty := (Finset.mem_filter.mp hi).2
      have hex := Finset.exists_max_image (arcGridPts Y E (θ i))
        (fun b => (F10 a₀ u₁ ((b : ℝ) / (Y : ℝ))) ^ 2) hne
      exact ⟨Classical.choose hex, Classical.choose_spec hex⟩
    let y : ι → ℝ := fun i => if hi : i ∈ S' then ((pickB i hi).1 : ℝ) / (Y : ℝ) else 0
    have hy_max : ∀ i (hi : i ∈ S'), ∀ b ∈ arcGridPts Y E (θ i),
        (F10 a₀ u₁ ((b : ℝ) / (Y : ℝ))) ^ 2 ≤ (F10 a₀ u₁ (y i)) ^ 2 := by
      intro i hi b hb; dsimp [y]; simp only [hi, ↓reduceDIte]; exact (pickB i hi).2.2 b hb
    have hy_arc : ∀ i (hi : i ∈ S'), distInt (y i - θ i) ≤ (E : ℝ) / (Y : ℝ) := by
      intro i hi; dsimp [y]; simp only [hi, ↓reduceDIte]; exact (Finset.mem_filter.mp (pickB i hi).2.1).2
    have hpt_fac : ∀ i (hi : i ∈ S'),
        ∑ b ∈ arcGridPts Y E (θ i), (F10 a₀ k ((b : ℝ) / (Y : ℝ))) ^ 2 ≤
          (F10 a₀ u₁ (y i)) ^ 2 * (3 * ((10 ^ e₁ : ℕ) : ℝ) ^ ((1 : ℝ) / 21)) := by
      intro i hi
      have h1 : ∀ b ∈ arcGridPts Y E (θ i),
          (F10 a₀ k ((b : ℝ) / (Y : ℝ))) ^ 2 ≤
            (F10 a₀ u₁ (y i)) ^ 2 * (F10 a₀ e₁ ((b : ℝ) / ((10 ^ e₁ : ℕ) : ℝ))) ^ 2 := by
        intro b hb
        conv_lhs => rw [← hu₁_add, F10_add, mul_pow]
        have harg : (10 : ℝ) ^ u₁ * ((b : ℝ) / (Y : ℝ)) = (b : ℝ) / ((10 ^ e₁ : ℕ) : ℝ) := by
          dsimp [Y]; rw [← hu₁_add, pow_add]; push_cast
          have h10u_ne : (10 : ℝ) ^ u₁ ≠ 0 := by positivity
          field_simp [h10u_ne]
        rw [harg]
        exact mul_le_mul_of_nonneg_right (hy_max i hi b hb) (sq_nonneg _)
      calc ∑ b ∈ arcGridPts Y E (θ i), (F10 a₀ k ((b : ℝ) / (Y : ℝ))) ^ 2
          ≤ ∑ b ∈ arcGridPts Y E (θ i),
              (F10 a₀ u₁ (y i)) ^ 2 * (F10 a₀ e₁ ((b : ℝ) / ((10 ^ e₁ : ℕ) : ℝ))) ^ 2 :=
            Finset.sum_le_sum h1
        _ = (F10 a₀ u₁ (y i)) ^ 2 *
              ∑ b ∈ arcGridPts Y E (θ i), (F10 a₀ e₁ ((b : ℝ) / ((10 ^ e₁ : ℕ) : ℝ))) ^ 2 := by
            rw [← Finset.mul_sum]
        _ ≤ (F10 a₀ u₁ (y i)) ^ 2 * (3 * ((10 ^ e₁ : ℕ) : ℝ) ^ ((1 : ℝ) / 21)) :=
            mul_le_mul_of_nonneg_left
              (sum_arcGridPts_F10_sq_mod_pow10_le ha₀ he₁_lt_k.le hE_lt_10e (θ i)) (sq_nonneg _)
    have hy_sep : ∀ i ∈ S', ∀ j ∈ S', i ≠ j → δ / 2 ≤ distInt (y i - y j) := by
      intro i hi j hj hne
      have hsep_ij := hsep i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 hne
      have hdi := hy_arc i hi
      have hdj := hy_arc j hj
      have htri : distInt (θ i - θ j) ≤
          distInt (y i - θ i) + distInt (y i - y j) + distInt (y j - θ j) := by
        have hrew : θ i - θ j = -(y i - θ i) + ((y i - y j) + (y j - θ j)) := by ring
        rw [hrew]
        have h1 := distInt_triangle (-(y i - θ i)) ((y i - y j) + (y j - θ j))
        rw [distInt_neg] at h1
        have h2 := distInt_triangle (y i - y j) (y j - θ j)
        linarith
      have h2EY : 2 * ((E : ℝ) / (Y : ℝ)) ≤ δ / 2 := by
        have h2 : (E : ℝ) < δ * (Y : ℝ) / 10 := by
          have := (div_lt_iff₀ hδ).mp hlarge; linarith
        have h3 : (E : ℝ) / (Y : ℝ) < δ / 10 := by rw [div_lt_iff₀ hYpos]; linarith
        linarith
      linarith
    have hsum_u₁ := sum_F10_sq_well_spaced_any_sep ha₀ hu₁_ge1 (δ := δ / 2)
      (by positivity) (by linarith) S' y hy_sep
    have h10e_rpow : ((10 ^ e₁ : ℕ) : ℝ) ^ ((1 : ℝ) / 21) ≤ 10 * (E : ℝ) ^ ((1 : ℝ) / 21) := by
      have hle : ((10 ^ e₁ : ℕ) : ℝ) ≤ 10 * (E : ℝ) := by exact_mod_cast h10e_le_10E
      calc ((10 ^ e₁ : ℕ) : ℝ) ^ ((1 : ℝ) / 21)
          ≤ (10 * (E : ℝ)) ^ ((1 : ℝ) / 21) := Real.rpow_le_rpow (by positivity) hle (by norm_num)
        _ = (10 : ℝ) ^ ((1 : ℝ) / 21) * (E : ℝ) ^ ((1 : ℝ) / 21) := Real.mul_rpow (by norm_num) (by positivity)
        _ ≤ 10 * (E : ℝ) ^ ((1 : ℝ) / 21) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            calc (10 : ℝ) ^ ((1 : ℝ) / 21) ≤ (10 : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 10 := Real.rpow_one 10
    have h2_21 : (1 / (δ / 2)) ^ ((1 : ℝ) / 21) ≤ 2 * (1 / δ) ^ ((1 : ℝ) / 21) := by
      rw [show 1 / (δ / 2) = 2 * (1 / δ) by ring, Real.mul_rpow (by norm_num) (by positivity)]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      calc (2 : ℝ) ^ ((1 : ℝ) / 21) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    have hprod1 :
        (E : ℝ) ^ ((1 : ℝ) / 21) * (1 / (δ / 2)) ^ ((1 : ℝ) / 21) ≤
          2 * ((E : ℝ) / δ) ^ ((1 : ℝ) / 21) := by
      calc (E : ℝ) ^ ((1 : ℝ) / 21) * (1 / (δ / 2)) ^ ((1 : ℝ) / 21)
          ≤ (E : ℝ) ^ ((1 : ℝ) / 21) * (2 * (1 / δ) ^ ((1 : ℝ) / 21)) :=
            mul_le_mul_of_nonneg_left h2_21 (by positivity)
        _ = 2 * ((E : ℝ) ^ ((1 : ℝ) / 21) * (1 / δ) ^ ((1 : ℝ) / 21)) := by ring
        _ = 2 * ((E : ℝ) / δ) ^ ((1 : ℝ) / 21) := by
            rw [← Real.mul_rpow (by positivity) (by positivity)]; ring_nf
    have hprod2 :
        (E : ℝ) ^ ((1 : ℝ) / 21) * ((1 / (δ / 2)) / ((10 ^ u₁ : ℕ) : ℝ) ^ ((20 : ℝ) / 21)) ≤
          20 * (((E : ℝ) / δ) / (Y : ℝ) ^ ((20 : ℝ) / 21)) := by
      have hYu : (Y : ℝ) ≤ (10 * (E : ℝ)) * ((10 ^ u₁ : ℕ) : ℝ) := by
        have hnat : Y ≤ (10 * E) * 10 ^ u₁ := by
          dsimp [Y]; rw [← hu₁_add, pow_add, mul_comm (10 ^ u₁) (10 ^ e₁)]
          exact Nat.mul_le_mul_right (10 ^ u₁) h10e_le_10E
        exact_mod_cast hnat
      have hYu_pow : (Y : ℝ) ^ ((20 : ℝ) / 21) ≤
          10 * (E : ℝ) ^ ((20 : ℝ) / 21) * ((10 ^ u₁ : ℕ) : ℝ) ^ ((20 : ℝ) / 21) := by
        calc (Y : ℝ) ^ ((20 : ℝ) / 21)
            ≤ ((10 * (E : ℝ)) * ((10 ^ u₁ : ℕ) : ℝ)) ^ ((20 : ℝ) / 21) :=
              Real.rpow_le_rpow (by positivity) hYu (by norm_num)
          _ = (10 : ℝ) ^ ((20 : ℝ) / 21) * (E : ℝ) ^ ((20 : ℝ) / 21) *
                ((10 ^ u₁ : ℕ) : ℝ) ^ ((20 : ℝ) / 21) := by
              rw [Real.mul_rpow (by positivity) (by positivity),
                Real.mul_rpow (by norm_num) (by positivity)]
          _ ≤ 10 * (E : ℝ) ^ ((20 : ℝ) / 21) * ((10 ^ u₁ : ℕ) : ℝ) ^ ((20 : ℝ) / 21) := by
              refine mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)
              calc (10 : ℝ) ^ ((20 : ℝ) / 21) ≤ (10 : ℝ) ^ (1 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                _ = 10 := Real.rpow_one 10
      have hEpos : (0 : ℝ) < (E : ℝ) := by exact_mod_cast hE
      have hEsum : (E : ℝ) ^ ((1 : ℝ) / 21) * (E : ℝ) ^ ((20 : ℝ) / 21) = (E : ℝ) := by
        rw [← Real.rpow_add hEpos]; norm_num
      have h10u_pos : (0 : ℝ) < ((10 ^ u₁ : ℕ) : ℝ) ^ ((20 : ℝ) / 21) := by positivity
      have hY20_pos : (0 : ℝ) < (Y : ℝ) ^ ((20 : ℝ) / 21) := by positivity
      rw [show 1 / (δ / 2) = 2 * ((1 : ℝ) / δ) by ring, mul_div_assoc', div_le_iff₀ h10u_pos]
      calc (E : ℝ) ^ ((1 : ℝ) / 21) * (2 * (1 / δ))
          = (2 / (δ * (Y : ℝ) ^ ((20 : ℝ) / 21))) *
              ((E : ℝ) ^ ((1 : ℝ) / 21) * (Y : ℝ) ^ ((20 : ℝ) / 21)) := by
            field_simp [hδ.ne', hY20_pos.ne']
        _ ≤ (2 / (δ * (Y : ℝ) ^ ((20 : ℝ) / 21))) *
              ((E : ℝ) ^ ((1 : ℝ) / 21) *
                (10 * (E : ℝ) ^ ((20 : ℝ) / 21) * ((10 ^ u₁ : ℕ) : ℝ) ^ ((20 : ℝ) / 21))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hYu_pow (by positivity)) (by positivity)
        _ = (20 / (δ * (Y : ℝ) ^ ((20 : ℝ) / 21))) *
              ((E : ℝ) ^ ((1 : ℝ) / 21) * (E : ℝ) ^ ((20 : ℝ) / 21)) *
              ((10 ^ u₁ : ℕ) : ℝ) ^ ((20 : ℝ) / 21) := by ring
        _ = 20 * (((E : ℝ) / δ) / (Y : ℝ) ^ ((20 : ℝ) / 21)) *
              ((10 ^ u₁ : ℕ) : ℝ) ^ ((20 : ℝ) / 21) := by rw [hEsum]; ring
    have hu₁_le_k : (u₁ : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show u₁ ≤ k by dsimp [u₁]; omega)
    have hfk : (4 + 3 * (u₁ : ℝ)) ^ 2 ≤ (4 + 3 * (k : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    calc ∑ i ∈ S', ∑ b ∈ arcGridPts Y E (θ i), (F10 a₀ k ((b : ℝ) / (Y : ℝ))) ^ 2
        ≤ ∑ i ∈ S', (F10 a₀ u₁ (y i)) ^ 2 * (3 * ((10 ^ e₁ : ℕ) : ℝ) ^ ((1 : ℝ) / 21)) :=
          Finset.sum_le_sum (fun i hi => hpt_fac i hi)
      _ = (3 * ((10 ^ e₁ : ℕ) : ℝ) ^ ((1 : ℝ) / 21)) * ∑ i ∈ S', (F10 a₀ u₁ (y i)) ^ 2 := by
          rw [← Finset.sum_mul, mul_comm]
      _ ≤ (3 * (10 * (E : ℝ) ^ ((1 : ℝ) / 21))) *
            (64 * (4 + 3 * (u₁ : ℝ)) ^ 2 *
              ((1 / (δ / 2)) ^ ((1 : ℝ) / 21) +
                (1 / (δ / 2)) / ((10 ^ u₁ : ℕ) : ℝ) ^ ((20 : ℝ) / 21))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h10e_rpow (by norm_num)) hsum_u₁
            (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ ≤ (30 * (E : ℝ) ^ ((1 : ℝ) / 21)) *
            (64 * (4 + 3 * (k : ℝ)) ^ 2 *
              ((1 / (δ / 2)) ^ ((1 : ℝ) / 21) +
                (1 / (δ / 2)) / ((10 ^ u₁ : ℕ) : ℝ) ^ ((20 : ℝ) / 21))) := by
          refine mul_le_mul (by linarith) ?_ (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfk (by norm_num)) (by positivity)
      _ = 1920 * (4 + 3 * (k : ℝ)) ^ 2 *
            ((E : ℝ) ^ ((1 : ℝ) / 21) * (1 / (δ / 2)) ^ ((1 : ℝ) / 21) +
              (E : ℝ) ^ ((1 : ℝ) / 21) *
                ((1 / (δ / 2)) / ((10 ^ u₁ : ℕ) : ℝ) ^ ((20 : ℝ) / 21))) := by ring
      _ ≤ 1920 * (4 + 3 * (k : ℝ)) ^ 2 *
            (2 * ((E : ℝ) / δ) ^ ((1 : ℝ) / 21) +
              20 * (((E : ℝ) / δ) / (Y : ℝ) ^ ((20 : ℝ) / 21))) :=
          mul_le_mul_of_nonneg_left (add_le_add hprod1 hprod2) (by positivity)
      _ ≤ 80000 * (4 + 3 * (k : ℝ)) ^ 2 *
            (((E : ℝ) / δ) ^ ((1 : ℝ) / 21) + ((E : ℝ) / δ) / (Y : ℝ) ^ ((20 : ℝ) / 21)) := by
          have hsq : 0 ≤ (4 + 3 * (k : ℝ)) ^ 2 := by positivity
          have h1 : 0 ≤ ((E : ℝ) / δ) ^ ((1 : ℝ) / 21) := by positivity
          have h2 : 0 ≤ ((E : ℝ) / δ) / (Y : ℝ) ^ ((20 : ℝ) / 21) := by positivity
          nlinarith

end L2WellSpaced

end Maynard2019PrimesMissingDecimalDigit
