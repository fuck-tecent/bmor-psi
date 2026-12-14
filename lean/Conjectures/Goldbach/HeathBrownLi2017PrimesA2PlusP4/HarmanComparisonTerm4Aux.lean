import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.HarmanComparisonTerm2
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFIPositivityMertens
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.TypeIExtendedAssembly

/-!
# Harman Comparison Term 4A: Semiprime Range `p * q <= floor(X^(1/2 - δ))`

This module bounds Part 4A of Term 4 in the 2-step Buchstab-Harman identity:
`sum_{p in [z₁, z₂ - 1]} sum_{q in [z'(p), p - 1], p * q <= z_strip} sum_{m in roughSet ((X/p)/q) q} (f_A(p*(q*m)) - f_B(p*(q*m)))`
where `z₁ = floor(X^(1/100))`, `z₂ = floor(X^(2505/10000))`, `z'(p) = max 2 (min p (z₂ / p))`,
and `z_strip = floor(X^(1/2 - δ))`.

1. **Even-prime vanishing (`q = 2`)**: when `q = 2`, `p * (2 * m)` is even so `harmanDiff = 0`.
   For odd primes `q >= 3`, `q < p` and `p * q <= z_strip` imply `3 <= q <= Nat.sqrt z_strip`
   and `floor(X^(2504/10000)) <= p * q <= z_strip`.
2. **Explicit 2-coordinate `q`-binning (`qBin B_step k t`)**:
   At dyadic scale `k` (`2^k <= q < 2^(k+1)`) with step `B_step = floor(log X * sqrt(log X))`,
   subdivide `[2^k, 2^(k+1))` into uniform sub-bins of width `L_k = max 1 (2^k / B_step)` with
   left endpoint `qBinLeft B_step k t = 2^k + t * L_k`.
   - Replacing `roughSet (X / (p * q)) q` by `roughSet (X / (p * q)) (qBinLeft B_step k t)`
     decouples `m` from `(p, q)` inside each bin, allowing `(N_dyad)^2 * (2 * B_step + 2) = O((log X)^(3.5))`
     applications of `harman_typeII_dyadic_bound` (`<= O(X^(3/4) / (log X)^(2.5))`).
   - The boundary difference `roughSet _ (qBinLeft B_step k t) \ roughSet _ q` produces
     multiples `n = p * (q * m)` of `q * r` for primes `qBinLeft B_step k t <= r < q` in the
     same bin. Since `n <= X < z₁^101`, each `n` has at most 100 prime factors `p >= z₁`,
     reducing the boundary error to `100` times one global Type I remainder sum at `D = z_strip`
     plus `200 * boxMainTerm X * sum_{k, t} (sum_{q in qBin k t, Prime q} rho q / q)^2`,
     which vanishes to `o(boxMainTerm X / log X)` via a 3-zone estimate using
     `RoughFIPositivityMertens.sum_rho_div_p_asymptotic`.
-/

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

open scoped BigOperators Classical

section QBinPartition

/-- Step width inside dyadic scale `2^k`: `max 1 (2^k / B_step)`. -/
def qBinWidth (B_step k : ℕ) : ℕ :=
  max 1 (2 ^ k / B_step)

/-- Left endpoint of sub-bin `(k, t)` inside `[2^k, 2^(k+1))`. -/
def qBinLeft (B_step k t : ℕ) : ℕ :=
  2 ^ k + t * qBinWidth B_step k

/-- Right endpoint (exclusive) of sub-bin `(k, t)` inside `[2^k, 2^(k+1))`, clipped to `upper + 1`. -/
def qBinRight (B_step upper k t : ℕ) : ℕ :=
  min (upper + 1) (min (2 ^ (k + 1)) (2 ^ k + (t + 1) * qBinWidth B_step k))

/-- Odd primes in sub-bin `(k, t)` clipped to `[3, upper]`. -/
noncomputable def qBinPrimes (B_step upper k t : ℕ) : Finset ℕ :=
  (Finset.Ico (max 3 (qBinLeft B_step k t)) (qBinRight B_step upper k t)).filter Nat.Prime

lemma qBinWidth_pos (B_step k : ℕ) : 1 ≤ qBinWidth B_step k :=
  le_max_left 1 _

lemma mem_qBinPrimes_iff {B_step upper k t q : ℕ} :
    q ∈ qBinPrimes B_step upper k t ↔
      3 ≤ q ∧ qBinLeft B_step k t ≤ q ∧ q < qBinRight B_step upper k t ∧ Nat.Prime q := by
  unfold qBinPrimes
  simp only [Finset.mem_filter, Finset.mem_Ico, max_le_iff]
  tauto

/-- For `1 <= B_step`, `(2 * B_step + 2) * qBinWidth B_step k > 2^k`. -/
lemma qBin_steps_cover {B_step k : ℕ} (hB : 1 ≤ B_step) :
    2 ^ k < (2 * B_step + 2) * qBinWidth B_step k := by
  unfold qBinWidth
  by_cases hlt : 2 ^ k < B_step
  · have hmax : max 1 (2 ^ k / B_step) = 1 := by
      rw [Nat.div_eq_of_lt hlt]; simp
    rw [hmax]; omega
  · have hdiv_pos : 1 ≤ 2 ^ k / B_step := (Nat.le_div_iff_mul_le hB).mpr (by omega)
    have hmax : max 1 (2 ^ k / B_step) = 2 ^ k / B_step := max_eq_right hdiv_pos
    rw [hmax]
    have hmod := Nat.div_add_mod (2 ^ k) B_step
    have hrem : 2 ^ k % B_step < B_step := Nat.mod_lt _ hB
    nlinarith

/-- Pairwise disjointness of `qBinPrimes B_step upper k t` over `(k, t)`. -/
lemma qBinPrimes_pairwiseDisjoint (B_step upper : ℕ) :
    Set.PairwiseDisjoint
      (↑(Finset.range (Nat.log 2 upper + 1) ×ˢ Finset.range (2 * B_step + 2)) : Set (ℕ × ℕ))
      (fun kt => qBinPrimes B_step upper kt.1 kt.2) := by
  intro kt₁ _ kt₂ _ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro q h1 h2
  rw [mem_qBinPrimes_iff] at h1 h2
  by_cases hk : kt₁.1 = kt₂.1
  · have ht_ne : kt₁.2 ≠ kt₂.2 := fun ht => hne (Prod.ext hk ht)
    have hL : 1 ≤ qBinWidth B_step kt₁.1 := qBinWidth_pos B_step kt₁.1
    rcases lt_or_gt_of_ne ht_ne with hlt | hgt
    · have hhi1 : q < 2 ^ kt₁.1 + (kt₁.2 + 1) * qBinWidth B_step kt₁.1 :=
        lt_of_lt_of_le h1.2.2.1 (le_trans (min_le_right _ _) (min_le_right _ _))
      have hlo2 : 2 ^ kt₁.1 + kt₂.2 * qBinWidth B_step kt₁.1 ≤ q := by
        have := h2.2.1; unfold qBinLeft at this; rwa [← hk] at this
      have hmul : (kt₁.2 + 1) * qBinWidth B_step kt₁.1 ≤ kt₂.2 * qBinWidth B_step kt₁.1 :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    · have hhi2 : q < 2 ^ kt₁.1 + (kt₂.2 + 1) * qBinWidth B_step kt₁.1 := by
        have := lt_of_lt_of_le h2.2.2.1 (le_trans (min_le_right _ _) (min_le_right _ _))
        rwa [← hk] at this
      have hlo1 : 2 ^ kt₁.1 + kt₁.2 * qBinWidth B_step kt₁.1 ≤ q := h1.2.1
      have hmul : (kt₂.2 + 1) * qBinWidth B_step kt₁.1 ≤ kt₁.2 * qBinWidth B_step kt₁.1 :=
        Nat.mul_le_mul_right _ (by omega)
      omega
  · rcases lt_or_gt_of_ne hk with hlt | hgt
    · have hhi1 : q < 2 ^ (kt₁.1 + 1) :=
        lt_of_lt_of_le h1.2.2.1 (le_trans (min_le_right _ _) (min_le_left _ _))
      have hlo2 : 2 ^ kt₂.1 ≤ q := le_trans (Nat.le_add_right _ _) h2.2.1
      have hpow : 2 ^ (kt₁.1 + 1) ≤ 2 ^ kt₂.1 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    · have hhi2 : q < 2 ^ (kt₂.1 + 1) :=
        lt_of_lt_of_le h2.2.2.1 (le_trans (min_le_right _ _) (min_le_left _ _))
      have hlo1 : 2 ^ kt₁.1 ≤ q := le_trans (Nat.le_add_right _ _) h1.2.1
      have hpow : 2 ^ (kt₂.1 + 1) ≤ 2 ^ kt₁.1 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega

/-- Disjoint union of `qBinPrimes B_step upper kt.1 kt.2` equals all odd primes in `[3, upper]`. -/
lemma biUnion_qBinPrimes_eq {B_step upper : ℕ} (hB : 1 ≤ B_step) :
    (Finset.range (Nat.log 2 upper + 1) ×ˢ Finset.range (2 * B_step + 2)).biUnion
      (fun kt => qBinPrimes B_step upper kt.1 kt.2) =
    (Finset.Icc 3 upper).filter Nat.Prime := by
  ext q
  simp only [Finset.mem_biUnion, Finset.mem_product, Finset.mem_range, Prod.exists,
    mem_qBinPrimes_iff, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨k, t, ⟨_, _⟩, hq3, _, hq_lt, hqp⟩
    have hq_up : q < upper + 1 := lt_of_lt_of_le hq_lt (min_le_left _ _)
    exact ⟨⟨hq3, by omega⟩, hqp⟩
  · rintro ⟨⟨hq3, hq_up⟩, hqp⟩
    set k := Nat.log 2 q
    have hk_lt : k < Nat.log 2 upper + 1 :=
      Nat.lt_succ_of_le (Nat.log_mono_right hq_up)
    have h2k_le : 2 ^ k ≤ q := Nat.pow_log_le_self 2 (by omega)
    have hq_lt_2k1 : q < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) q
    set L := qBinWidth B_step k
    have hL_pos : 0 < L := qBinWidth_pos B_step k
    set t := (q - 2 ^ k) / L
    have ht_lt : t < 2 * B_step + 2 := by
      rw [Nat.div_lt_iff_lt_mul hL_pos]
      have hsub : q - 2 ^ k < 2 ^ k := by
        have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
        omega
      have hcov : 2 ^ k < (2 * B_step + 2) * L := qBin_steps_cover (k := k) hB
      nlinarith
    have hlo : qBinLeft B_step k t ≤ q := by
      unfold qBinLeft
      have hdiv_le : t * L ≤ q - 2 ^ k := Nat.div_mul_le_self (q - 2 ^ k) L
      change 2 ^ k + t * L ≤ q
      omega
    have hhi : q < qBinRight B_step upper k t := by
      unfold qBinRight
      refine lt_min (by omega) (lt_min hq_lt_2k1 ?_)
      have hdiv_lt : q - 2 ^ k < (t + 1) * L := by
        have := Nat.lt_div_mul_add hL_pos (a := q - 2 ^ k)
        change q - 2 ^ k < t * L + L at this
        linarith
      change q < 2 ^ k + (t + 1) * L
      omega
    exact ⟨k, t, ⟨hk_lt, ht_lt⟩, hq3, hlo, hhi, hqp⟩

end QBinPartition

section ThreeZonePrimeDensitySum

/-- Elementary sum bound `sum_{k=1}^N 1 / (k : ℝ)^2 <= 2`. -/
lemma sum_inv_sq_Icc_le_two (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 2 := by
  by_cases hN0 : N = 0
  · subst hN0; simp
  · suffices hstrong : ∀ m : ℕ, 1 ≤ m →
        ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 2 - 1 / (m : ℝ) by
      have h1 := hstrong N (by omega)
      have hpos : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
      linarith
    intro m hm
    induction m with
    | zero => omega
    | succ j ihj =>
      by_cases hj0 : j = 0
      · subst hj0; norm_num
      · have hj1 : 1 ≤ j := by omega
        have hprev := ihj hj1
        have hIcc : Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : (j + 1) ∉ Finset.Icc 1 j := by simp [Finset.mem_Icc]
        rw [hIcc, Finset.sum_insert hnot]
        have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj1
        have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
        have hstep : 1 / (((j + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ) := by
          have hlt : (j : ℝ) * ((j + 1 : ℕ) : ℝ) ≤ (((j + 1 : ℕ) : ℝ) ^ 2) := by
            push_cast; nlinarith
          rw [div_sub_div _ _ hj_pos.ne' hj1_pos.ne']
          have hnum : 1 * ((j + 1 : ℕ) : ℝ) - (j : ℝ) * 1 = 1 := by push_cast; ring
          rw [hnum]
          exact one_div_le_one_div_of_le (mul_pos hj_pos hj1_pos) hlt
        linarith

/-- Per-bin squared prime density bound in Zone 1 (singleton bins `2^k < B_step`):
    there are no distinct pairs `r < q` in `qBinPrimes B_step upper k t`. -/
lemma qBin_zone1_pairs_empty {B_step upper k t : ℕ} (hlt : 2 ^ k < B_step) :
    ((qBinPrimes B_step upper k t ×ˢ qBinPrimes B_step upper k t).filter
      (fun rq => rq.1 < rq.2)) = ∅ := by
  rw [Finset.filter_eq_empty_iff]
  intro rq hrq hlt_rq
  rcases Finset.mem_product.mp hrq with ⟨hr, hq⟩
  rw [mem_qBinPrimes_iff] at hr hq
  have hL1 : qBinWidth B_step k = 1 := by
    unfold qBinWidth; rw [Nat.div_eq_of_lt hlt]; simp
  have hr_lo : 2 ^ k + t * 1 ≤ rq.1 := by
    have := hr.2.1; unfold qBinLeft at this; rwa [hL1] at this
  have hq_hi : rq.2 < 2 ^ k + (t + 1) * 1 := by
    have := lt_of_lt_of_le hq.2.2.1 (le_trans (min_le_right _ _) (min_le_right _ _))
    rwa [hL1] at this
  omega

/-- Per-bin prime density sum in Zone 2 (`B_step <= 2^k`):
    `sum_{q in qBinPrimes B_step upper k t} rho q / q <= 2 / B_step`. -/
lemma qBin_zone2_sum_le {B_step upper k t : ℕ} (hB : 1 ≤ B_step) (hge : B_step ≤ 2 ^ k) :
    ∑ q ∈ qBinPrimes B_step upper k t, (rho q : ℝ) / (q : ℝ) ≤ 2 / (B_step : ℝ) := by
  have hdiv_pos : 1 ≤ 2 ^ k / B_step := (Nat.le_div_iff_mul_le hB).mpr (by omega)
  have hL_eq : qBinWidth B_step k = 2 ^ k / B_step := max_eq_right hdiv_pos
  have hcard : (qBinPrimes B_step upper k t).card ≤ qBinWidth B_step k := by
    set a := max 3 (qBinLeft B_step k t)
    set b := qBinRight B_step upper k t
    have hsub : qBinPrimes B_step upper k t ⊆ Finset.Ico a b := Finset.filter_subset _ _
    have hb_le : b ≤ qBinLeft B_step k t + qBinWidth B_step k := by
      have h1 : b ≤ 2 ^ k + (t + 1) * qBinWidth B_step k :=
        le_trans (min_le_right _ _) (min_le_right _ _)
      unfold qBinLeft; linarith
    have ha_ge : qBinLeft B_step k t ≤ a := le_max_right _ _
    calc (qBinPrimes B_step upper k t).card ≤ (Finset.Ico a b).card := Finset.card_le_card hsub
      _ = b - a := Nat.card_Ico a b
      _ ≤ qBinWidth B_step k := by omega
  have hterm : ∀ q ∈ qBinPrimes B_step upper k t,
      (rho q : ℝ) / (q : ℝ) ≤ 2 / ((2 ^ k : ℕ) : ℝ) := by
    intro q hq
    rcases mem_qBinPrimes_iff.mp hq with ⟨_, hlo, _, hqp⟩
    have h2k_le : 2 ^ k ≤ q := le_trans (Nat.le_add_right _ _) hlo
    have hrho2 : (rho q : ℝ) ≤ 2 := by exact_mod_cast rho_prime_le_two hqp
    have hpos_2k : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
    have hpos_q : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqp.pos
    calc (rho q : ℝ) / (q : ℝ) ≤ 2 / (q : ℝ) := div_le_div_of_nonneg_right hrho2 hpos_q.le
      _ ≤ 2 / ((2 ^ k : ℕ) : ℝ) :=
          div_le_div_of_nonneg_left (by norm_num) hpos_2k (by exact_mod_cast h2k_le)
  calc ∑ q ∈ qBinPrimes B_step upper k t, (rho q : ℝ) / (q : ℝ)
      ≤ ∑ _q ∈ qBinPrimes B_step upper k t, (2 / ((2 ^ k : ℕ) : ℝ)) := Finset.sum_le_sum hterm
    _ = ((qBinPrimes B_step upper k t).card : ℝ) * (2 / ((2 ^ k : ℕ) : ℝ)) := by simp
    _ ≤ ((qBinWidth B_step k : ℕ) : ℝ) * (2 / ((2 ^ k : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ ≤ (((2 ^ k : ℕ) : ℝ) / (B_step : ℝ)) * (2 / ((2 ^ k : ℕ) : ℝ)) := by
        rw [hL_eq]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hB_pos : (0 : ℝ) < (B_step : ℝ) := by exact_mod_cast hB
        rw [le_div_iff₀ hB_pos]
        exact_mod_cast Nat.div_mul_le_self (2 ^ k) B_step
    _ = 2 / (B_step : ℝ) := by
        have hne : ((2 ^ k : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hne]

/-- Per-bin prime density sum in Zone 3 (`B_step <= 2^k` and `2^k >= 5`, `k >= 1`) using
    `RoughFIPositivityMertens.sum_rho_div_p_asymptotic`:
    `sum_{q in qBinPrimes B_step upper k t} rho q / q <= 2 / (k * B_step) + C_m * (2^k)^(-7/32)`. -/
lemma qBin_zone3_sum_le {C_m : ℝ} {B_step upper k t : ℕ}
    (hB : 1 ≤ B_step) (hk1 : 1 ≤ k) (hge : B_step ≤ 2 ^ k) (h2k5 : 5 ≤ 2 ^ k)
    (hCm_nn : 0 ≤ C_m)
    (hmert : ∀ y z : ℕ, 5 ≤ y → y ≤ z →
      |(∑ p ∈ (Finset.Icc y (z - 1)).filter Nat.Prime, (rho p : ℝ) / (p : ℝ)) -
        Real.log (Real.log (z : ℝ) / Real.log (y : ℝ))| ≤
        C_m * (y : ℝ) ^ (-(7 : ℝ) / 32)) :
    ∑ q ∈ qBinPrimes B_step upper k t, (rho q : ℝ) / (q : ℝ) ≤
      2 / ((k : ℝ) * (B_step : ℝ)) + C_m * ((2 ^ k : ℕ) : ℝ) ^ (-(7 : ℝ) / 32) := by
  rcases (qBinPrimes B_step upper k t).eq_empty_or_nonempty with hempty | ⟨q₀, hq₀⟩
  · rw [hempty, Finset.sum_empty]; positivity
  set y := max 3 (qBinLeft B_step k t)
  set z := qBinRight B_step upper k t
  have hy_ge_2k : 2 ^ k ≤ y := le_trans (Nat.le_add_right _ _) (le_max_right 3 _)
  have hy5 : 5 ≤ y := le_trans h2k5 hy_ge_2k
  have hy_lt_z : y < z := by
    rcases mem_qBinPrimes_iff.mp hq₀ with ⟨hq3, hq_lo, hq_hi, _⟩
    have : y ≤ q₀ := max_le hq3 hq_lo
    omega
  have hset_eq : qBinPrimes B_step upper k t = (Finset.Icc y (z - 1)).filter Nat.Prime := by
    unfold qBinPrimes
    congr 1
    ext q
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    omega
  rw [hset_eq]
  have hm := (abs_le.mp (hmert y z hy5 (by omega))).2
  -- Bound log(log z / log y) <= 2 / (k * B_step)
  have hdiv_pos : 1 ≤ 2 ^ k / B_step := (Nat.le_div_iff_mul_le hB).mpr (by omega)
  have hL_eq : qBinWidth B_step k = 2 ^ k / B_step := max_eq_right hdiv_pos
  have hz_le_yL : z ≤ y + (2 ^ k / B_step) := by
    have h1 : z ≤ 2 ^ k + (t + 1) * qBinWidth B_step k :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    have h2 : qBinLeft B_step k t ≤ y := le_max_right 3 _
    unfold qBinLeft at h2
    rw [hL_eq] at h1 h2
    nlinarith
  have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (by omega : 0 < y)
  have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
  have hlogy_pos : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < y))
  have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
  have hlog_zy_le : Real.log (z : ℝ) - Real.log (y : ℝ) ≤ 1 / (B_step : ℝ) := by
    rw [← Real.log_div hz_pos.ne' hy_pos.ne']
    have h1 : Real.log ((z : ℝ) / (y : ℝ)) ≤ (z : ℝ) / (y : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hz_pos hy_pos)
    have h2 : (z : ℝ) / (y : ℝ) - 1 ≤ 1 / (B_step : ℝ) := by
      have hB_pos : (0 : ℝ) < (B_step : ℝ) := by exact_mod_cast hB
      have hdiff : (z : ℝ) - (y : ℝ) ≤ ((2 ^ k / B_step : ℕ) : ℝ) := by
        have hz_r : (z : ℝ) ≤ (y : ℝ) + ((2 ^ k / B_step : ℕ) : ℝ) := by exact_mod_cast hz_le_yL
        linarith
      have hdiv_r : ((2 ^ k / B_step : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) / (B_step : ℝ) := by
        rw [le_div_iff₀ hB_pos]
        exact_mod_cast Nat.div_mul_le_self (2 ^ k) B_step
      have hy_2k_r : ((2 ^ k : ℕ) : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy_ge_2k
      have h3 : (z : ℝ) / (y : ℝ) - 1 = ((z : ℝ) - (y : ℝ)) / (y : ℝ) := by
        field_simp [hy_pos.ne']
      rw [h3, div_le_div_iff₀ hy_pos hB_pos]
      have h4 : ((z : ℝ) - (y : ℝ)) * (B_step : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by
        have hm1 := mul_le_mul_of_nonneg_right (le_trans hdiff hdiv_r) hB_pos.le
        rwa [div_mul_cancel₀ _ hB_pos.ne'] at hm1
      linarith
    linarith
  have hlogy_ge : ((k : ℝ) / 2) ≤ Real.log (y : ℝ) := by
    have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
      have h2_ge : Real.exp (1 / 2) ≤ (2 : ℝ) := by
        have hsq : (Real.exp (1 / 2)) ^ 2 ≤ (2 : ℝ) ^ 2 := by
          rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_d9]
        nlinarith [Real.exp_pos (1 / 2)]
      have := Real.log_le_log (Real.exp_pos _) h2_ge
      rwa [Real.log_exp] at this
    calc (k : ℝ) / 2 = (k : ℝ) * ((1 : ℝ) / 2) := by ring
      _ ≤ (k : ℝ) * Real.log 2 := mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg k)
      _ = Real.log ((2 : ℝ) ^ k) := (Real.log_pow 2 k).symm
      _ ≤ Real.log (y : ℝ) := Real.log_le_log (by positivity) (by exact_mod_cast hy_ge_2k)
  have hlog_log_le :
      Real.log (Real.log (z : ℝ) / Real.log (y : ℝ)) ≤ 2 / ((k : ℝ) * (B_step : ℝ)) := by
    have h1 : Real.log (Real.log (z : ℝ) / Real.log (y : ℝ)) ≤
        Real.log (z : ℝ) / Real.log (y : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hlogz_pos hlogy_pos)
    have h2 : Real.log (z : ℝ) / Real.log (y : ℝ) - 1 =
        (Real.log (z : ℝ) - Real.log (y : ℝ)) / Real.log (y : ℝ) := by
      field_simp [hlogy_pos.ne']
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    have hB_pos : (0 : ℝ) < (B_step : ℝ) := by exact_mod_cast hB
    have h3 : (Real.log (z : ℝ) - Real.log (y : ℝ)) / Real.log (y : ℝ) ≤
        (1 / (B_step : ℝ)) / ((k : ℝ) / 2) := by
      have hnn : 0 ≤ Real.log (z : ℝ) - Real.log (y : ℝ) :=
        sub_nonneg.mpr (Real.log_le_log hy_pos (by exact_mod_cast hy_lt_z.le))
      calc (Real.log (z : ℝ) - Real.log (y : ℝ)) / Real.log (y : ℝ)
          ≤ (1 / (B_step : ℝ)) / Real.log (y : ℝ) :=
            div_le_div_of_nonneg_right hlog_zy_le hlogy_pos.le
        _ ≤ (1 / (B_step : ℝ)) / ((k : ℝ) / 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hlogy_ge
    have h4 : (1 / (B_step : ℝ)) / ((k : ℝ) / 2) = 2 / ((k : ℝ) * (B_step : ℝ)) := by
      field_simp [hk_pos.ne', hB_pos.ne']
    linarith
  have hy_rpow_le : (y : ℝ) ^ (-(7 : ℝ) / 32) ≤ ((2 ^ k : ℕ) : ℝ) ^ (-(7 : ℝ) / 32) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast hy_ge_2k) (by norm_num)
  have herr_le : C_m * (y : ℝ) ^ (-(7 : ℝ) / 32) ≤ C_m * ((2 ^ k : ℕ) : ℝ) ^ (-(7 : ℝ) / 32) :=
    mul_le_mul_of_nonneg_left hy_rpow_le hCm_nn
  linarith

/-- Total 3-zone sum over all `(k, t)` bins of `sum_{r < q in qBinPrimes k t} rho(q*r) / (q*r)`:
    bounded by `(16 * K_mid + 32) / B_step + 2 * C_m^2 * N_dyad * (2 * B_step + 2) * (B_big)^(-7/16)`
    when Zone 2 has `<= K_mid` scales and Zone 3 has `2^k >= B_big >= 5`. -/
lemma total_qBin_pair_density_bound {C_m B_big : ℝ} {B_step upper : ℕ}
    (hB : 1 ≤ B_step) (_hupper : 3 ≤ upper) (hBbig5 : 5 ≤ B_big) (hCm_nn : 0 ≤ C_m)
    (hmert : ∀ y z : ℕ, 5 ≤ y → y ≤ z →
      |(∑ p ∈ (Finset.Icc y (z - 1)).filter Nat.Prime, (rho p : ℝ) / (p : ℝ)) -
        Real.log (Real.log (z : ℝ) / Real.log (y : ℝ))| ≤
        C_m * (y : ℝ) ^ (-(7 : ℝ) / 32)) :
    let K_set := Finset.range (Nat.log 2 upper + 1)
    let T_set := Finset.range (2 * B_step + 2)
    let K_mid := K_set.filter (fun k => B_step ≤ 2 ^ k ∧ ((2 ^ k : ℕ) : ℝ) < B_big)
    (∑ kt ∈ K_set ×ˢ T_set,
      ∑ rq ∈ (qBinPrimes B_step upper kt.1 kt.2 ×ˢ qBinPrimes B_step upper kt.1 kt.2).filter
          (fun rq => rq.1 < rq.2),
        (rho (rq.2 * rq.1) : ℝ) / ((rq.2 * rq.1 : ℕ) : ℝ)) ≤
    ((16 * (K_mid.card : ℝ) + 64) / (B_step : ℝ)) +
      2 * C_m ^ 2 * ((Nat.log 2 upper + 1 : ℕ) : ℝ) * ((2 * B_step + 2 : ℕ) : ℝ) *
        B_big ^ (-(7 : ℝ) / 16) := by
  dsimp only
  set K_set := Finset.range (Nat.log 2 upper + 1)
  set T_set := Finset.range (2 * B_step + 2)
  set K_mid := K_set.filter (fun k => B_step ≤ 2 ^ k ∧ ((2 ^ k : ℕ) : ℝ) < B_big)
  have hB_pos : (0 : ℝ) < (B_step : ℝ) := by exact_mod_cast hB
  have hB_ge1_r : (1 : ℝ) ≤ (B_step : ℝ) := by exact_mod_cast hB
  have hT_card_le : ((2 * B_step + 2 : ℕ) : ℝ) ≤ 4 * (B_step : ℝ) := by
    push_cast; linarith
  -- Pointwise pair density <= square of single-prime density in any bin
  have hpair_le_sq : ∀ k t : ℕ,
      (∑ rq ∈ (qBinPrimes B_step upper k t ×ˢ qBinPrimes B_step upper k t).filter
          (fun rq => rq.1 < rq.2),
        (rho (rq.2 * rq.1) : ℝ) / ((rq.2 * rq.1 : ℕ) : ℝ)) ≤
      (∑ q ∈ qBinPrimes B_step upper k t, (rho q : ℝ) / (q : ℝ)) ^ 2 := by
    intro k t
    set S := qBinPrimes B_step upper k t
    have hmul_eq : ∀ rq ∈ (S ×ˢ S).filter (fun rq => rq.1 < rq.2),
        (rho (rq.2 * rq.1) : ℝ) / ((rq.2 * rq.1 : ℕ) : ℝ) =
        ((rho rq.1 : ℝ) / (rq.1 : ℝ)) * ((rho rq.2 : ℝ) / (rq.2 : ℝ)) := by
      intro ⟨r, q⟩ hrq
      rcases Finset.mem_filter.mp hrq with ⟨hprod, hlt⟩
      rcases Finset.mem_product.mp hprod with ⟨hrS, hqS⟩
      have hrp := (mem_qBinPrimes_iff.mp hrS).2.2.2
      have hqp := (mem_qBinPrimes_iff.mp hqS).2.2.2
      have hcop : Nat.Coprime q r :=
        (hqp.coprime_iff_not_dvd).mpr (fun hd => by have := Nat.le_of_dvd hrp.pos hd; omega)
      rw [rho_mul_of_coprime hcop]
      push_cast; ring
    rw [Finset.sum_congr rfl hmul_eq, sq, Finset.sum_mul_sum, ← Finset.sum_product']
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => by positivity)
  rw [Finset.sum_product]
  -- Bound per scale k in K_set
  set term_k : ℕ → ℝ := fun k =>
    if 2 ^ k < B_step then 0
    else if ((2 ^ k : ℕ) : ℝ) < B_big then 16 / (B_step : ℝ)
    else (32 / (B_step : ℝ)) * (1 / ((k : ℝ) ^ 2)) +
      2 * C_m ^ 2 * ((2 * B_step + 2 : ℕ) : ℝ) * B_big ^ (-(7 : ℝ) / 16)
  have hper_k : ∀ k ∈ K_set,
      (∑ t ∈ T_set,
        ∑ rq ∈ (qBinPrimes B_step upper k t ×ˢ qBinPrimes B_step upper k t).filter
            (fun rq => rq.1 < rq.2),
          (rho (rq.2 * rq.1) : ℝ) / ((rq.2 * rq.1 : ℕ) : ℝ)) ≤ term_k k := by
    intro k _
    dsimp only [term_k]
    by_cases h1 : 2 ^ k < B_step
    · simp only [h1, ↓reduceIte]
      apply Finset.sum_nonpos
      intro t _
      rw [qBin_zone1_pairs_empty h1, Finset.sum_empty]
    · simp only [h1, ↓reduceIte]
      have hge : B_step ≤ 2 ^ k := by omega
      by_cases h2 : ((2 ^ k : ℕ) : ℝ) < B_big
      · simp only [h2, ↓reduceIte]
        calc ∑ t ∈ T_set, _
            ≤ ∑ t ∈ T_set, (∑ q ∈ qBinPrimes B_step upper k t, (rho q : ℝ) / (q : ℝ)) ^ 2 :=
              Finset.sum_le_sum (fun t _ => hpair_le_sq k t)
          _ ≤ ∑ _t ∈ T_set, (2 / (B_step : ℝ)) ^ 2 :=
              Finset.sum_le_sum (fun t _ =>
                pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => by positivity))
                  (qBin_zone2_sum_le hB hge) 2)
          _ = ((2 * B_step + 2 : ℕ) : ℝ) * (4 / ((B_step : ℝ) ^ 2)) := by
              simp only [T_set, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
          _ ≤ (4 * (B_step : ℝ)) * (4 / ((B_step : ℝ) ^ 2)) :=
              mul_le_mul_of_nonneg_right hT_card_le (by positivity)
          _ = 16 / (B_step : ℝ) := by field_simp [hB_pos.ne']; ring
      · simp only [h2, ↓reduceIte]
        have h2k_ge_big : B_big ≤ ((2 ^ k : ℕ) : ℝ) := le_of_not_gt h2
        have h2k5_r : (5 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := le_trans hBbig5 h2k_ge_big
        have h2k5 : 5 ≤ 2 ^ k := by exact_mod_cast h2k5_r
        have hk1 : 1 ≤ k := by
          by_contra hk0
          have hk_eq0 : k = 0 := by omega
          subst hk_eq0; norm_num at h2k5
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
        have hpow_le : ((2 ^ k : ℕ) : ℝ) ^ (-(7 : ℝ) / 32) ≤ B_big ^ (-(7 : ℝ) / 32) :=
          Real.rpow_le_rpow_of_nonpos (by linarith) h2k_ge_big (by norm_num)
        have hsq_pow : (B_big ^ (-(7 : ℝ) / 32)) ^ 2 = B_big ^ (-(7 : ℝ) / 16) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
        calc ∑ t ∈ T_set, _
            ≤ ∑ t ∈ T_set, (∑ q ∈ qBinPrimes B_step upper k t, (rho q : ℝ) / (q : ℝ)) ^ 2 :=
              Finset.sum_le_sum (fun t _ => hpair_le_sq k t)
          _ ≤ ∑ _t ∈ T_set,
                (2 / ((k : ℝ) * (B_step : ℝ)) + C_m * B_big ^ (-(7 : ℝ) / 32)) ^ 2 := by
              apply Finset.sum_le_sum
              intro t _
              have hz3 := qBin_zone3_sum_le hB hk1 hge h2k5 hCm_nn hmert (upper := upper) (t := t)
              have hm1 := mul_le_mul_of_nonneg_left hpow_le hCm_nn
              exact pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => by positivity))
                (by linarith) 2
          _ ≤ ∑ _t ∈ T_set,
                (8 / (((k : ℝ) ^ 2) * ((B_step : ℝ) ^ 2)) +
                  2 * C_m ^ 2 * B_big ^ (-(7 : ℝ) / 16)) := by
              apply Finset.sum_le_sum
              intro _ _
              set u := 2 / ((k : ℝ) * (B_step : ℝ))
              set v := C_m * B_big ^ (-(7 : ℝ) / 32)
              have huv : (u + v) ^ 2 ≤ 2 * u ^ 2 + 2 * v ^ 2 := by
                nlinarith [sq_nonneg (u - v)]
              have hu2 : 2 * u ^ 2 = 8 / (((k : ℝ) ^ 2) * ((B_step : ℝ) ^ 2)) := by
                dsimp [u]; field_simp [hk_pos.ne', hB_pos.ne']; ring
              have hv2 : 2 * v ^ 2 = 2 * C_m ^ 2 * B_big ^ (-(7 : ℝ) / 16) := by
                dsimp [v]; rw [mul_pow, hsq_pow]; ring
              linarith
          _ = ((2 * B_step + 2 : ℕ) : ℝ) * (8 / (((k : ℝ) ^ 2) * ((B_step : ℝ) ^ 2))) +
                2 * C_m ^ 2 * ((2 * B_step + 2 : ℕ) : ℝ) * B_big ^ (-(7 : ℝ) / 16) := by
              simp only [T_set, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
          _ ≤ (4 * (B_step : ℝ)) * (8 / (((k : ℝ) ^ 2) * ((B_step : ℝ) ^ 2))) +
                2 * C_m ^ 2 * ((2 * B_step + 2 : ℕ) : ℝ) * B_big ^ (-(7 : ℝ) / 16) := by
              have hm1 := mul_le_mul_of_nonneg_right hT_card_le
                (by positivity : 0 ≤ 8 / (((k : ℝ) ^ 2) * ((B_step : ℝ) ^ 2)))
              linarith
          _ = (32 / (B_step : ℝ)) * (1 / ((k : ℝ) ^ 2)) +
                2 * C_m ^ 2 * ((2 * B_step + 2 : ℕ) : ℝ) * B_big ^ (-(7 : ℝ) / 16) := by
              congr 1; field_simp [hk_pos.ne', hB_pos.ne']; ring
  -- Sum term_k over k in K_set
  have hsum_term :
      ∑ k ∈ K_set, term_k k ≤
      ((16 * (K_mid.card : ℝ) + 64) / (B_step : ℝ)) +
        2 * C_m ^ 2 * ((Nat.log 2 upper + 1 : ℕ) : ℝ) * ((2 * B_step + 2 : ℕ) : ℝ) *
          B_big ^ (-(7 : ℝ) / 16) := by
    have hpt : ∀ k ∈ K_set,
        term_k k ≤
          (if k ∈ K_mid then 16 / (B_step : ℝ) else 0) +
          (if 1 ≤ k then (32 / (B_step : ℝ)) * (1 / ((k : ℝ) ^ 2)) else 0) +
          2 * C_m ^ 2 * ((2 * B_step + 2 : ℕ) : ℝ) * B_big ^ (-(7 : ℝ) / 16) := by
      intro k hk
      dsimp only [term_k]
      have hc_nn : 0 ≤ 2 * C_m ^ 2 * ((2 * B_step + 2 : ℕ) : ℝ) * B_big ^ (-(7 : ℝ) / 16) := by
        positivity
      have hsq_nn : 0 ≤ (if 1 ≤ k then (32 / (B_step : ℝ)) * (1 / ((k : ℝ) ^ 2)) else 0) := by
        split_ifs <;> positivity
      have hmid_nn : 0 ≤ (if k ∈ K_mid then 16 / (B_step : ℝ) else 0) := by
        split_ifs <;> positivity
      by_cases h1 : 2 ^ k < B_step
      · simp only [h1, ↓reduceIte]; linarith
      · simp only [h1, ↓reduceIte]
        have hge : B_step ≤ 2 ^ k := by omega
        by_cases h2 : ((2 ^ k : ℕ) : ℝ) < B_big
        · simp only [h2, ↓reduceIte]
          have hmem : k ∈ K_mid := Finset.mem_filter.mpr ⟨hk, hge, h2⟩
          simp only [hmem, ↓reduceIte]; linarith
        · simp only [h2, ↓reduceIte]
          have h2k_ge : (5 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := le_trans hBbig5 (le_of_not_gt h2)
          have h2k5 : 5 ≤ 2 ^ k := by exact_mod_cast h2k_ge
          have hk1 : 1 ≤ k := by
            by_contra hk0
            have hk_eq0 : k = 0 := by omega
            subst hk_eq0; norm_num at h2k5
          simp only [hk1, ↓reduceIte]; linarith
    calc ∑ k ∈ K_set, term_k k
        ≤ ∑ k ∈ K_set,
            ((if k ∈ K_mid then 16 / (B_step : ℝ) else 0) +
             (if 1 ≤ k then (32 / (B_step : ℝ)) * (1 / ((k : ℝ) ^ 2)) else 0) +
             2 * C_m ^ 2 * ((2 * B_step + 2 : ℕ) : ℝ) * B_big ^ (-(7 : ℝ) / 16)) :=
          Finset.sum_le_sum hpt
      _ = (∑ k ∈ K_set, if k ∈ K_mid then 16 / (B_step : ℝ) else 0) +
          (∑ k ∈ K_set, if 1 ≤ k then (32 / (B_step : ℝ)) * (1 / ((k : ℝ) ^ 2)) else 0) +
          (∑ _k ∈ K_set, 2 * C_m ^ 2 * ((2 * B_step + 2 : ℕ) : ℝ) * B_big ^ (-(7 : ℝ) / 16)) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ ≤ (16 * (K_mid.card : ℝ) / (B_step : ℝ)) + (64 / (B_step : ℝ)) +
          2 * C_m ^ 2 * ((Nat.log 2 upper + 1 : ℕ) : ℝ) * ((2 * B_step + 2 : ℕ) : ℝ) *
            B_big ^ (-(7 : ℝ) / 16) := by
          have hs1 : (∑ k ∈ K_set, if k ∈ K_mid then 16 / (B_step : ℝ) else 0) =
              16 * (K_mid.card : ℝ) / (B_step : ℝ) := by
            have hKfilt : K_set.filter (fun k => k ∈ K_mid) = K_mid := by
              ext x; simp only [K_mid, Finset.mem_filter]; tauto
            rw [← Finset.sum_filter, hKfilt]
            simp only [Finset.sum_const, nsmul_eq_mul]; ring
          have hs2 : (∑ k ∈ K_set, if 1 ≤ k then (32 / (B_step : ℝ)) * (1 / ((k : ℝ) ^ 2)) else 0) ≤
              64 / (B_step : ℝ) := by
            rw [← Finset.sum_filter, ← Finset.mul_sum]
            have hfilt : K_set.filter (fun k => 1 ≤ k) = Finset.Icc 1 (Nat.log 2 upper) := by
              ext k; simp only [K_set, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
            rw [hfilt]
            have hinv := sum_inv_sq_Icc_le_two (Nat.log 2 upper)
            calc (32 / (B_step : ℝ)) * ∑ k ∈ Finset.Icc 1 (Nat.log 2 upper), (1 : ℝ) / ((k : ℝ) ^ 2)
                ≤ (32 / (B_step : ℝ)) * 2 := mul_le_mul_of_nonneg_left hinv (by positivity)
              _ = 64 / (B_step : ℝ) := by ring
          have hs3 : (∑ _k ∈ K_set,
              2 * C_m ^ 2 * ((2 * B_step + 2 : ℕ) : ℝ) * B_big ^ (-(7 : ℝ) / 16)) =
              2 * C_m ^ 2 * ((Nat.log 2 upper + 1 : ℕ) : ℝ) * ((2 * B_step + 2 : ℕ) : ℝ) *
                B_big ^ (-(7 : ℝ) / 16) := by
            simp only [K_set, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
          linarith
      _ = ((16 * (K_mid.card : ℝ) + 64) / (B_step : ℝ)) +
          2 * C_m ^ 2 * ((Nat.log 2 upper + 1 : ℕ) : ℝ) * ((2 * B_step + 2 : ℕ) : ℝ) *
            B_big ^ (-(7 : ℝ) / 16) := by
          have : 16 * (K_mid.card : ℝ) / (B_step : ℝ) + 64 / (B_step : ℝ) =
              (16 * (K_mid.card : ℝ) + 64) / (B_step : ℝ) := by ring
          linarith
  exact le_trans (Finset.sum_le_sum hper_k) hsum_term

end ThreeZonePrimeDensitySum

section Term4ABoundaryAndBilinear

/-- At most 100 primes `p >= z₁` divide any `1 <= n <= X` whenever `2 <= z₁` and `X < z₁^101`. -/
lemma card_large_prime_divisors_le_100 {X z₁ n : ℕ}
    (hz₁ : 2 ≤ z₁) (hpow101 : X < z₁ ^ 101) (hn1 : 1 ≤ n) (hnX : n ≤ X) :
    (n.primeFactors.filter (fun p => z₁ ≤ p)).card ≤ 100 := by
  set S := n.primeFactors.filter (fun p => z₁ ≤ p)
  have hzpow : z₁ ^ S.card ≤ ∏ p ∈ S, p := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun p hp => (Finset.mem_filter.mp hp).2)
  have hS_le_all : ∏ p ∈ S, p ≤ ∏ p ∈ n.primeFactors, p :=
    Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ _)
      (fun p hp _ => (Nat.prime_of_mem_primeFactors hp).pos)
  have hall_le_n : ∏ p ∈ n.primeFactors, p ≤ n :=
    Nat.le_of_dvd hn1 (Nat.prod_primeFactors_dvd n)
  have hlt : z₁ ^ S.card < z₁ ^ 101 :=
    lt_of_le_of_lt (le_trans hzpow (le_trans hS_le_all (le_trans hall_le_n hnX))) hpow101
  have hcard_lt : S.card < 101 := (Nat.pow_lt_pow_iff_right (by omega : 1 < z₁)).mp hlt
  omega

/-- Semiprime Type II adapter for a single dyadic semiprime block `i` and `q`-bin `(k, t)`:
    for any set `Pairs ⊆ {(p, q) : Prime p, Prime q, q < p, s_min * 2^i <= p * q <= 2 * (s_min * 2^i)}`
    and any roughness threshold `Q_lo`, bounds the bilinear sum over `(p, q) in Pairs` and
    `m in roughSet (X / (p * q)) Q_lo` by `E`. -/
lemma dyadic_semiprime_block_typeII_le {X z₀ H M Q_lo : ℕ} {E : ℝ}
    (hX : 100000 ≤ X) (hM_pos : 1 ≤ M) (hM_lt_pow4 : 2 * M < (boxP1 X) ^ 4)
    (hdyad : ∀ (α β : ℕ → ℝ),
      (∀ m, |α m| ≤ 1) → (∀ r, |β r| ≤ 1) →
      (∀ n ∈ Finset.Icc 2 X,
        ((Finset.Icc M (2 * M)).filter (fun m => α m ≠ 0 ∧ m ∣ n)).card ≤
          100 * (Nat.log 2 X + 1) ^ 2) →
      (∀ n ∈ Finset.Icc 2 X,
        ((primaryPrimitiveSet M).filter (fun w => α w.norm.natAbs ≠ 0 ∧ w.norm.natAbs ∣ n)).card ≤
          400 * (Nat.log 2 X + 1) ^ 2) →
      |∑ m ∈ Finset.Icc M (2 * M), ∑ r ∈ Finset.Icc 1 (X / M),
        if 2 ≤ m * r ∧ m * r ≤ X then α m * β r * harmanDiff X z₀ H (m * r) else 0| ≤ E)
    (Pairs : Finset (ℕ × ℕ))
    (hPairs : ∀ pq ∈ Pairs, Nat.Prime pq.1 ∧ Nat.Prime pq.2 ∧ pq.2 < pq.1 ∧
      M ≤ pq.1 * pq.2 ∧ pq.1 * pq.2 ≤ 2 * M) :
    |∑ pq ∈ Pairs, ∑ m ∈ roughSet (X / (pq.1 * pq.2)) Q_lo,
      harmanDiff X z₀ H (pq.1 * (pq.2 * m))| ≤ E := by
  set S_img := Pairs.image (fun pq => pq.1 * pq.2)
  set R_set := (roughSet X Q_lo).erase 1
  have hinj : Set.InjOn (fun pq : ℕ × ℕ => pq.1 * pq.2) (Pairs : Set (ℕ × ℕ)) := by
    intro x hx y hy hxy
    rcases hPairs x hx with ⟨hx1, hx2, hxlt, _, _⟩
    rcases hPairs y hy with ⟨hy1, hy2, hylt, _, _⟩
    have h := ordered_prime_mul_inj hx2 hx1 hxlt.le hy2 hy1 hylt.le
      (by linarith : x.2 * x.1 = y.2 * y.1)
    exact Prod.ext h.2 h.1
  have hS_sub : S_img ⊆ Finset.Icc M (2 * M) := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨pq, hpq, rfl⟩
    rcases hPairs pq hpq with ⟨_, _, _, hlo, hhi⟩
    exact Finset.mem_Icc.mpr ⟨hlo, hhi⟩
  set α : ℕ → ℝ := fun s => if s ∈ S_img then 1 else 0
  set β : ℕ → ℝ := fun r => if r ∈ R_set then 1 else 0
  have hα_le : ∀ s, |α s| ≤ 1 := by intro s; simp only [α]; split_ifs <;> norm_num
  have hβ_le : ∀ r, |β r| ≤ 1 := by intro r; simp only [β]; split_ifs <;> norm_num
  have hα_semi : ∀ s, α s ≠ 0 → ∃ p q, Nat.Prime p ∧ Nat.Prime q ∧ s = p * q := by
    intro s hs
    simp only [α, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, Decidable.not_not] at hs
    rcases Finset.mem_image.mp hs with ⟨pq, hpq, rfl⟩
    rcases hPairs pq hpq with ⟨hp, hq, _, _, _⟩
    exact ⟨pq.1, pq.2, hp, hq, rfl⟩
  have hbound := hdyad α β hα_le hβ_le
    (semiprime_support_div_mult_bound hα_semi)
    (semiprime_support_gauss_mult_bound hα_semi)
  suffices heq :
      (∑ pq ∈ Pairs, ∑ m ∈ roughSet (X / (pq.1 * pq.2)) Q_lo,
        harmanDiff X z₀ H (pq.1 * (pq.2 * m))) =
      (∑ s ∈ Finset.Icc M (2 * M), ∑ r ∈ Finset.Icc 1 (X / M),
        if 2 ≤ s * r ∧ s * r ≤ X then α s * β r * harmanDiff X z₀ H (s * r) else 0) by
    rwa [heq]
  have h1 : (∑ pq ∈ Pairs, ∑ m ∈ roughSet (X / (pq.1 * pq.2)) Q_lo,
        harmanDiff X z₀ H (pq.1 * (pq.2 * m))) =
      ∑ s ∈ S_img, ∑ m ∈ roughSet (X / s) Q_lo, harmanDiff X z₀ H (s * m) := by
    have hmul_assoc : ∀ pq ∈ Pairs,
        (∑ m ∈ roughSet (X / (pq.1 * pq.2)) Q_lo, harmanDiff X z₀ H (pq.1 * (pq.2 * m))) =
        (∑ m ∈ roughSet (X / (pq.1 * pq.2)) Q_lo, harmanDiff X z₀ H ((pq.1 * pq.2) * m)) := by
      intro pq _; apply Finset.sum_congr rfl; intro m _; rw [mul_assoc]
    rw [Finset.sum_congr rfl hmul_assoc]
    exact (Finset.sum_image
      (f := fun s => ∑ m ∈ roughSet (X / s) Q_lo, harmanDiff X z₀ H (s * m)) hinj).symm
  rw [h1]
  have h2 : (∑ s ∈ Finset.Icc M (2 * M), ∑ r ∈ Finset.Icc 1 (X / M),
        if 2 ≤ s * r ∧ s * r ≤ X then α s * β r * harmanDiff X z₀ H (s * r) else 0) =
      ∑ s ∈ S_img, ∑ r ∈ Finset.Icc 1 (X / M),
        if 2 ≤ s * r ∧ s * r ≤ X then β r * harmanDiff X z₀ H (s * r) else 0 := by
    rw [← Finset.sum_subset hS_sub]
    · apply Finset.sum_congr rfl; intro s hs
      apply Finset.sum_congr rfl; intro r _; simp [α, hs]
    · intro s _ hs_not; apply Finset.sum_eq_zero; intro r _; simp [α, hs_not]
  rw [h2]
  apply Finset.sum_congr rfl
  intro s hs
  rcases Finset.mem_Icc.mp (hS_sub hs) with ⟨hs_lo, hs_hi⟩
  have hs_pos : 0 < s := by omega
  -- Erase m = 1 from roughSet (X / s) Q_lo (harmanDiff(s * 1) = 0 since s <= 2*M < (boxP1 X)^4)
  have hs_zero : harmanDiff X z₀ H (s * 1) = 0 := by
    rw [mul_one]
    exact harmanDiff_eq_zero_of_lt_boxP1_pow4 hX (lt_of_le_of_lt hs_hi hM_lt_pow4)
  have herase :
      (∑ m ∈ roughSet (X / s) Q_lo, harmanDiff X z₀ H (s * m)) =
      ∑ m ∈ (roughSet (X / s) Q_lo).erase 1, harmanDiff X z₀ H (s * m) := by
    by_cases h1_in : 1 ∈ roughSet (X / s) Q_lo
    · rw [← Finset.add_sum_erase _ _ h1_in, hs_zero, zero_add]
    · rw [Finset.erase_eq_of_notMem h1_in]
  rw [herase]
  set R_s := (roughSet (X / s) Q_lo).erase 1
  have hRs_sub : R_s ⊆ Finset.Icc 1 (X / M) := by
    intro m hm
    rcases Finset.mem_erase.mp hm with ⟨hm_ne1, hm_r⟩
    rcases Finset.mem_Icc.mp (mem_roughSet_iff.mp hm_r).1 with ⟨hm1, hm_Xs⟩
    have hsm_le : s * m ≤ X := by
      have := Nat.mul_le_of_le_div s m X hm_Xs; linarith
    have hMm_le : M * m ≤ X := le_trans (Nat.mul_le_mul_right m hs_lo) hsm_le
    exact Finset.mem_Icc.mpr ⟨hm1, (Nat.le_div_iff_mul_le hM_pos).mpr (by linarith)⟩
  rw [← Finset.sum_subset hRs_sub]
  · apply Finset.sum_congr rfl
    intro m hm
    rcases Finset.mem_erase.mp hm with ⟨hm_ne1, hm_r⟩
    rcases mem_roughSet_iff.mp hm_r with ⟨hmIcc, hrough⟩
    rcases Finset.mem_Icc.mp hmIcc with ⟨hm1, hm_Xs⟩
    have hm2 : 2 ≤ m := by omega
    have hsm_le : s * m ≤ X := by
      have := Nat.mul_le_of_le_div s m X hm_Xs; linarith
    have h2sm : 2 ≤ s * m := by nlinarith
    have hm_Rset : m ∈ R_set := Finset.mem_erase.mpr ⟨hm_ne1,
      mem_roughSet_iff.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, le_trans hm_Xs (Nat.div_le_self X s)⟩, hrough⟩⟩
    simp [β, hm_Rset, h2sm, hsm_le]
  · intro r _ hr_not
    by_cases hr_Rset : r ∈ R_set
    · rcases Finset.mem_erase.mp hr_Rset with ⟨hr_ne1, hr_r⟩
      rcases mem_roughSet_iff.mp hr_r with ⟨hrIcc, hrough⟩
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hrIcc).1
      have hnot_Xs : ¬ r ≤ X / s := fun h =>
        hr_not (Finset.mem_erase.mpr ⟨hr_ne1, mem_roughSet_iff.mpr ⟨Finset.mem_Icc.mpr ⟨hr1, h⟩, hrough⟩⟩)
      have hnot_sm : ¬ s * r ≤ X := by
        intro hsm
        apply hnot_Xs
        exact (Nat.le_div_iff_mul_le hs_pos).mpr (by linarith)
      simp [hnot_sm]
    · simp [β, hr_Rset]

/-- Fiber counting over large prime factors `p >= z₁`: for fixed `1 <= q` and `r`,
    summing any nonnegative `g (p * (q * m))` over primes `p in P_set` (with `z₁ <= p`)
    and `m in Icc 1 ((X / p) / q)` divisible by `r` is at most `100` times
    `sum_{n in (Icc 2 X).filter (q * r | ·)} g n` whenever `2 <= z₁` and `X < z₁ ^ 101`. -/
lemma sum_prime_mul_divisible_le_100 {X z₁ q r : ℕ} {P_set : Finset ℕ} {g : ℕ → ℝ}
    (hz₁ : 2 ≤ z₁) (hpow101 : X < z₁ ^ 101) (hq1 : 1 ≤ q)
    (hP : ∀ p ∈ P_set, Nat.Prime p ∧ z₁ ≤ p) (hgnn : ∀ n, 0 ≤ g n) :
    (∑ p ∈ P_set, ∑ m ∈ (Finset.Icc 1 ((X / p) / q)).filter (fun m => r ∣ m),
      g (p * (q * m))) ≤
    100 * ∑ n ∈ (Finset.Icc 2 X).filter (fun n => (q * r) ∣ n), g n := by
  set N_qr := (Finset.Icc 2 X).filter (fun n => (q * r) ∣ n)
  have hper_p : ∀ p ∈ P_set,
      (∑ m ∈ (Finset.Icc 1 ((X / p) / q)).filter (fun m => r ∣ m), g (p * (q * m))) ≤
      ∑ n ∈ N_qr, if p ∣ n then g n else 0 := by
    intro p hp
    rcases hP p hp with ⟨hpp, hpz₁⟩
    set M_p := (Finset.Icc 1 ((X / p) / q)).filter (fun m => r ∣ m)
    have hpq_pos : 0 < p * q := Nat.mul_pos (by omega) hq1
    have hinj : Set.InjOn (fun m : ℕ => p * (q * m)) (M_p : Set ℕ) := by
      intro m₁ _ m₂ _ heq
      have hmul : (p * q) * m₁ = (p * q) * m₂ := by linarith
      exact Nat.eq_of_mul_eq_mul_left hpq_pos hmul
    have hsub : M_p.image (fun m => p * (q * m)) ⊆ N_qr.filter (fun n => p ∣ n) := by
      intro n hn
      rcases Finset.mem_image.mp hn with ⟨m, hm, rfl⟩
      rcases Finset.mem_filter.mp hm with ⟨hmIcc, hrd⟩
      rcases Finset.mem_Icc.mp hmIcc with ⟨hm1, hm_div⟩
      rw [Nat.div_div_eq_div_mul] at hm_div
      have hn_le : p * (q * m) ≤ X := by
        have := Nat.mul_le_of_le_div (p * q) m X hm_div
        linarith
      have hqm_pos : 1 ≤ q * m := Nat.mul_pos hq1 hm1
      have hn_ge2 : 2 ≤ p * (q * m) := by nlinarith
      have hqr_dvd : (q * r) ∣ p * (q * m) :=
        dvd_trans (mul_dvd_mul_left q hrd) (dvd_mul_left (q * m) p)
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn_ge2, hn_le⟩, hqr_dvd⟩,
         dvd_mul_right p (q * m)⟩
    rw [← Finset.sum_filter, ← Finset.sum_image hinj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hgnn _)
  calc (∑ p ∈ P_set, ∑ m ∈ (Finset.Icc 1 ((X / p) / q)).filter (fun m => r ∣ m),
          g (p * (q * m)))
      ≤ ∑ p ∈ P_set, ∑ n ∈ N_qr, if p ∣ n then g n else 0 := Finset.sum_le_sum hper_p
    _ = ∑ n ∈ N_qr, ∑ p ∈ P_set, if p ∣ n then g n else 0 := Finset.sum_comm
    _ ≤ ∑ n ∈ N_qr, 100 * g n := by
        apply Finset.sum_le_sum
        intro n hn
        rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1 with ⟨hn2, hnX⟩
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (hgnn n)
        have hsub_pf : P_set.filter (fun p => p ∣ n) ⊆ n.primeFactors.filter (fun p => z₁ ≤ p) := by
          intro p hp
          rcases Finset.mem_filter.mp hp with ⟨hpP, hpn⟩
          rcases hP p hpP with ⟨hpp, hpz₁⟩
          exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpp, hpn, by omega⟩, hpz₁⟩
        have hcard := le_trans (Finset.card_le_card hsub_pf)
          (card_large_prime_divisors_le_100 hz₁ hpow101 (by omega) hnX)
        exact_mod_cast hcard
    _ = 100 * ∑ n ∈ N_qr, g n := (Finset.mul_sum _ _ _).symm

/-- Boundary error across all `(k, t)` bins when replacing `roughSet ((X / p) / q) q` by
    `roughSet ((X / p) / q) (max 3 (qBinLeft B_step k t))` for `q in qBinPrimes B_step (Nat.sqrt z_strip) k t`:
    bounded by `200 * boxMainTerm X * (pair density sum) + 100 * (Type I error for f_A + Type I error for f_B)`
    at level `D = z_strip`. -/
lemma term4A_boundary_diff_bound {X z₀ H z₁ z₂ z_strip B_step : ℕ}
    (hz₁ : 2 ≤ z₁) (hpow101 : X < z₁ ^ 101) :
    let K_set := Finset.range (Nat.log 2 (Nat.sqrt z_strip) + 1)
    let T_set := Finset.range (2 * B_step + 2)
    let P_set := (Finset.Icc z₁ (z₂ - 1)).filter Nat.Prime
    (∑ kt ∈ K_set ×ˢ T_set,
      ∑ p ∈ P_set,
        ∑ q ∈ (qBinPrimes B_step (Nat.sqrt z_strip) kt.1 kt.2).filter
            (fun q => max 2 (min p (z₂ / p)) ≤ q ∧ q ≤ p - 1 ∧ p * q ≤ z_strip),
          |∑ m ∈ roughSet ((X / p) / q) q, harmanDiff X z₀ H (p * (q * m)) -
           ∑ m ∈ roughSet ((X / p) / q) (max 3 (qBinLeft B_step kt.1 kt.2)),
             harmanDiff X z₀ H (p * (q * m))|) ≤
    200 * boxMainTerm X *
      (∑ kt ∈ K_set ×ˢ T_set,
        ∑ rq ∈ (qBinPrimes B_step (Nat.sqrt z_strip) kt.1 kt.2 ×ˢ
            qBinPrimes B_step (Nat.sqrt z_strip) kt.1 kt.2).filter (fun rq => rq.1 < rq.2),
          (rho (rq.2 * rq.1) : ℝ) / ((rq.2 * rq.1 : ℕ) : ℝ)) +
    100 *
      (∑ d ∈ oddSqfModuli z_strip,
        |((∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), boxPrimeCount X n : ℕ) : ℝ) -
          ((rho d : ℝ) / (d : ℝ)) * boxMainTerm X|) +
    100 *
      (∑ d ∈ oddSqfModuli z_strip,
        |(∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), boxRoughSeqPiecewise X z₀ H n) -
          ((rho d : ℝ) / (d : ℝ)) * boxMainTerm X|) := by
  dsimp only
  set upper := Nat.sqrt z_strip
  set K_set := Finset.range (Nat.log 2 upper + 1)
  set T_set := Finset.range (2 * B_step + 2)
  set P_set := (Finset.Icc z₁ (z₂ - 1)).filter Nat.Prime
  set boxSum : ℕ → ℝ := fun n => (boxPrimeCount X n : ℝ) + boxRoughSeqPiecewise X z₀ H n
  set errA : ℕ → ℝ := fun d =>
    |((∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), boxPrimeCount X n : ℕ) : ℝ) -
      ((rho d : ℝ) / (d : ℝ)) * boxMainTerm X|
  set errB : ℕ → ℝ := fun d =>
    |(∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), boxRoughSeqPiecewise X z₀ H n) -
      ((rho d : ℝ) / (d : ℝ)) * boxMainTerm X|
  have hbox_nn : ∀ n, 0 ≤ boxSum n := fun n => by
    dsimp [boxSum]; have := boxRoughSeqPiecewise_nonneg X z₀ H n; positivity
  have hbiU_le : ∀ (p q : ℕ) (A : Finset ℕ) (F : ℕ → Finset ℕ),
      ∑ x ∈ A.biUnion F, boxSum (p * (q * x)) ≤
      ∑ r ∈ A, ∑ x ∈ F r, boxSum (p * (q * x)) := by
    intro p q A F
    induction A using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      have hu : ∑ x ∈ F a ∪ s.biUnion F, boxSum (p * (q * x)) ≤
          (∑ x ∈ F a, boxSum (p * (q * x))) + ∑ x ∈ s.biUnion F, boxSum (p * (q * x)) := by
        rw [← Finset.sum_union_inter]
        have hnn : 0 ≤ ∑ x ∈ F a ∩ s.biUnion F, boxSum (p * (q * x)) :=
          Finset.sum_nonneg (fun _ _ => hbox_nn _)
        linarith
      linarith
  -- Step 1: Pointwise bound for fixed (k, t, p, q)
  have hper_ktpq : ∀ k t p q : ℕ,
      q ∈ qBinPrimes B_step upper k t →
      |∑ m ∈ roughSet ((X / p) / q) q, harmanDiff X z₀ H (p * (q * m)) -
       ∑ m ∈ roughSet ((X / p) / q) (max 3 (qBinLeft B_step k t)),
         harmanDiff X z₀ H (p * (q * m))| ≤
      ∑ r ∈ (qBinPrimes B_step upper k t).filter (fun r => r < q),
        ∑ m ∈ (Finset.Icc 1 ((X / p) / q)).filter (fun m => r ∣ m), boxSum (p * (q * m)) := by
    intro k t p q hq_bin
    rcases mem_qBinPrimes_iff.mp hq_bin with ⟨hq3, hq_lo, hq_hi, _⟩
    set Q_lo := max 3 (qBinLeft B_step k t)
    have hQ_le_q : Q_lo ≤ q := max_le hq3 hq_lo
    have hQ_ge3 : 3 ≤ Q_lo := le_max_left 3 _
    have hsub_rough : roughSet ((X / p) / q) q ⊆ roughSet ((X / p) / q) Q_lo := by
      intro m hm
      rcases mem_roughSet_iff.mp hm with ⟨hm1, hno⟩
      exact mem_roughSet_iff.mpr ⟨hm1, fun r hr hrQ => hno r hr (lt_of_lt_of_le hrQ hQ_le_q)⟩
    have habs_eq :
        |∑ m ∈ roughSet ((X / p) / q) q, harmanDiff X z₀ H (p * (q * m)) -
         ∑ m ∈ roughSet ((X / p) / q) Q_lo, harmanDiff X z₀ H (p * (q * m))| =
        |∑ m ∈ roughSet ((X / p) / q) Q_lo \ roughSet ((X / p) / q) q,
          harmanDiff X z₀ H (p * (q * m))| := by
      rw [abs_sub_comm, ← Finset.sum_sdiff_eq_sub hsub_rough]
    rw [habs_eq]
    have hsdiff_sub :
        roughSet ((X / p) / q) Q_lo \ roughSet ((X / p) / q) q ⊆
        ((qBinPrimes B_step upper k t).filter (fun r => r < q)).biUnion
          (fun r => (Finset.Icc 1 ((X / p) / q)).filter (fun m => r ∣ m)) := by
      intro m hm
      rcases Finset.mem_sdiff.mp hm with ⟨hm_lo, hm_not_q⟩
      rcases mem_roughSet_iff.mp hm_lo with ⟨hmIcc, hno_lo⟩
      have hex_r : ∃ r : ℕ, Nat.Prime r ∧ r < q ∧ r ∣ m := by
        by_contra hall
        apply hm_not_q
        exact mem_roughSet_iff.mpr ⟨hmIcc, fun r hr hrq hrd => hall ⟨r, hr, hrq, hrd⟩⟩
      rcases hex_r with ⟨r, hrp, hrq, hrd⟩
      have hr_ge_Q : Q_lo ≤ r := by
        by_contra hlt; exact hno_lo r hrp (by omega) hrd
      rw [Finset.mem_biUnion]
      exact ⟨r, Finset.mem_filter.mpr
        ⟨mem_qBinPrimes_iff.mpr ⟨le_trans hQ_ge3 hr_ge_Q,
          le_trans (le_max_right 3 _) hr_ge_Q, lt_trans hrq hq_hi, hrp⟩, hrq⟩,
        Finset.mem_filter.mpr ⟨hmIcc, hrd⟩⟩
    calc |∑ m ∈ roughSet ((X / p) / q) Q_lo \ roughSet ((X / p) / q) q,
            harmanDiff X z₀ H (p * (q * m))|
        ≤ ∑ m ∈ roughSet ((X / p) / q) Q_lo \ roughSet ((X / p) / q) q,
            |harmanDiff X z₀ H (p * (q * m))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ roughSet ((X / p) / q) Q_lo \ roughSet ((X / p) / q) q,
            boxSum (p * (q * m)) :=
          Finset.sum_le_sum (fun m _ => abs_harmanDiff_le_add X z₀ H (p * (q * m)))
      _ ≤ ∑ m ∈ ((qBinPrimes B_step upper k t).filter (fun r => r < q)).biUnion
              (fun r => (Finset.Icc 1 ((X / p) / q)).filter (fun m => r ∣ m)),
            boxSum (p * (q * m)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsdiff_sub (fun _ _ _ => hbox_nn _)
      _ ≤ ∑ r ∈ (qBinPrimes B_step upper k t).filter (fun r => r < q),
            ∑ m ∈ (Finset.Icc 1 ((X / p) / q)).filter (fun m => r ∣ m), boxSum (p * (q * m)) :=
          hbiU_le p q _ _
  -- Step 2: Bound each bin (k, t) by summing over pairs rq in RQ_bin k t
  set RQ_bin : ℕ → ℕ → Finset (ℕ × ℕ) := fun k t =>
    (qBinPrimes B_step upper k t ×ˢ qBinPrimes B_step upper k t).filter (fun rq => rq.1 < rq.2)
  have hP_prop : ∀ p ∈ P_set, Nat.Prime p ∧ z₁ ≤ p := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hIcc, hpp⟩
    exact ⟨hpp, (Finset.mem_Icc.mp hIcc).1⟩
  have hper_kt : ∀ kt ∈ K_set ×ˢ T_set,
      (∑ p ∈ P_set,
        ∑ q ∈ (qBinPrimes B_step upper kt.1 kt.2).filter
            (fun q => max 2 (min p (z₂ / p)) ≤ q ∧ q ≤ p - 1 ∧ p * q ≤ z_strip),
          |∑ m ∈ roughSet ((X / p) / q) q, harmanDiff X z₀ H (p * (q * m)) -
           ∑ m ∈ roughSet ((X / p) / q) (max 3 (qBinLeft B_step kt.1 kt.2)),
             harmanDiff X z₀ H (p * (q * m))|) ≤
      ∑ rq ∈ RQ_bin kt.1 kt.2,
        (200 * boxMainTerm X * ((rho (rq.2 * rq.1) : ℝ) / ((rq.2 * rq.1 : ℕ) : ℝ)) +
         100 * errA (rq.2 * rq.1) + 100 * errB (rq.2 * rq.1)) := by
    intro ⟨k, t⟩ _
    dsimp only
    set Q_bin := qBinPrimes B_step upper k t
    have hdrop_filt :
        (∑ p ∈ P_set,
          ∑ q ∈ Q_bin.filter (fun q => max 2 (min p (z₂ / p)) ≤ q ∧ q ≤ p - 1 ∧ p * q ≤ z_strip),
            |∑ m ∈ roughSet ((X / p) / q) q, harmanDiff X z₀ H (p * (q * m)) -
             ∑ m ∈ roughSet ((X / p) / q) (max 3 (qBinLeft B_step k t)),
               harmanDiff X z₀ H (p * (q * m))|) ≤
        ∑ p ∈ P_set, ∑ q ∈ Q_bin,
          ∑ r ∈ Q_bin.filter (fun r => r < q),
            ∑ m ∈ (Finset.Icc 1 ((X / p) / q)).filter (fun m => r ∣ m), boxSum (p * (q * m)) := by
      apply Finset.sum_le_sum
      intro p _
      calc ∑ q ∈ Q_bin.filter _, |_|
          ≤ ∑ q ∈ Q_bin, |∑ m ∈ roughSet ((X / p) / q) q, harmanDiff X z₀ H (p * (q * m)) -
             ∑ m ∈ roughSet ((X / p) / q) (max 3 (qBinLeft B_step k t)),
               harmanDiff X z₀ H (p * (q * m))| :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => abs_nonneg _)
        _ ≤ ∑ q ∈ Q_bin, ∑ r ∈ Q_bin.filter (fun r => r < q),
              ∑ m ∈ (Finset.Icc 1 ((X / p) / q)).filter (fun m => r ∣ m), boxSum (p * (q * m)) :=
            Finset.sum_le_sum (fun q hq => hper_ktpq k t p q hq)
    have hrewrite_rq :
        (∑ p ∈ P_set, ∑ q ∈ Q_bin,
          ∑ r ∈ Q_bin.filter (fun r => r < q),
            ∑ m ∈ (Finset.Icc 1 ((X / p) / q)).filter (fun m => r ∣ m), boxSum (p * (q * m))) =
        ∑ rq ∈ RQ_bin k t,
          ∑ p ∈ P_set,
            ∑ m ∈ (Finset.Icc 1 ((X / p) / rq.2)).filter (fun m => rq.1 ∣ m),
              boxSum (p * (rq.2 * m)) := by
      have h1 : ∀ p ∈ P_set,
          (∑ q ∈ Q_bin, ∑ r ∈ Q_bin.filter (fun r => r < q),
            ∑ m ∈ (Finset.Icc 1 ((X / p) / q)).filter (fun m => r ∣ m), boxSum (p * (q * m))) =
          ∑ rq ∈ RQ_bin k t,
            ∑ m ∈ (Finset.Icc 1 ((X / p) / rq.2)).filter (fun m => rq.1 ∣ m),
              boxSum (p * (rq.2 * m)) := by
        intro p _
        dsimp only [RQ_bin]
        rw [Finset.sum_filter, Finset.sum_product_right]
        apply Finset.sum_congr rfl
        intro q _
        rw [Finset.sum_filter]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    rw [hrewrite_rq] at hdrop_filt
    refine le_trans hdrop_filt (Finset.sum_le_sum (fun rq hrq => ?_))
    rcases Finset.mem_filter.mp hrq with ⟨hprod, _⟩
    rcases Finset.mem_product.mp hprod with ⟨_, hq_bin⟩
    have hq3 := (mem_qBinPrimes_iff.mp hq_bin).1
    have h100 := sum_prime_mul_divisible_le_100 hz₁ hpow101 (r := rq.1)
      (by omega : 1 ≤ rq.2) hP_prop hbox_nn
    set d := rq.2 * rq.1
    have hd_split :
        (∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), boxSum n) ≤
        2 * (((rho d : ℝ) / (d : ℝ)) * boxMainTerm X) + errA d + errB d := by
      dsimp only [boxSum]
      rw [Finset.sum_add_distrib]
      have hA : (∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), (boxPrimeCount X n : ℝ)) ≤
          ((rho d : ℝ) / (d : ℝ)) * boxMainTerm X + errA d := by
        dsimp only [errA]
        rw [Nat.cast_sum]
        have habs := le_abs_self
          ((∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), (boxPrimeCount X n : ℝ)) -
            ((rho d : ℝ) / (d : ℝ)) * boxMainTerm X)
        linarith
      have hB : (∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), boxRoughSeqPiecewise X z₀ H n) ≤
          ((rho d : ℝ) / (d : ℝ)) * boxMainTerm X + errB d := by
        dsimp only [errB]
        have habs := le_abs_self
          ((∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), boxRoughSeqPiecewise X z₀ H n) -
            ((rho d : ℝ) / (d : ℝ)) * boxMainTerm X)
        linarith
      linarith
    linarith
  -- Step 3: Sum over kt in K_set ×ˢ T_set and inject (r, q) ↦ q * r into oddSqfModuli z_strip
  have hdisj_RQ :
      Set.PairwiseDisjoint (↑(K_set ×ˢ T_set) : Set (ℕ × ℕ))
        (fun kt => RQ_bin kt.1 kt.2) := by
    intro kt₁ h1 kt₂ h2 hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro rq hr1 hr2
    have hq1 : rq.2 ∈ qBinPrimes B_step upper kt₁.1 kt₁.2 :=
      (Finset.mem_product.mp (Finset.mem_filter.mp hr1).1).2
    have hq2 : rq.2 ∈ qBinPrimes B_step upper kt₂.1 kt₂.2 :=
      (Finset.mem_product.mp (Finset.mem_filter.mp hr2).1).2
    exact Finset.disjoint_left.mp (qBinPrimes_pairwiseDisjoint B_step upper h1 h2 hne) hq1 hq2
  set AllRQ := (K_set ×ˢ T_set).biUnion (fun kt => RQ_bin kt.1 kt.2)
  have hAll_prop : ∀ rq ∈ AllRQ,
      3 ≤ rq.1 ∧ 3 ≤ rq.2 ∧ rq.1 < rq.2 ∧ rq.2 ≤ upper ∧ Nat.Prime rq.1 ∧ Nat.Prime rq.2 := by
    intro rq hrq
    rcases Finset.mem_biUnion.mp hrq with ⟨kt, _, hmem⟩
    rcases Finset.mem_filter.mp hmem with ⟨hprod, hlt⟩
    rcases Finset.mem_product.mp hprod with ⟨hr_b, hq_b⟩
    rcases mem_qBinPrimes_iff.mp hr_b with ⟨hr3, _, _, hrp⟩
    rcases mem_qBinPrimes_iff.mp hq_b with ⟨hq3, _, hq_hi, hqp⟩
    have hq_up : rq.2 < upper + 1 := lt_of_lt_of_le hq_hi (min_le_left _ _)
    exact ⟨hr3, hq3, hlt, by omega, hrp, hqp⟩
  have hinj_mul : Set.InjOn (fun rq : ℕ × ℕ => rq.2 * rq.1) (AllRQ : Set (ℕ × ℕ)) := by
    intro x hx y hy hxy
    rcases hAll_prop x hx with ⟨_, _, hxlt, _, hxp1, hxp2⟩
    rcases hAll_prop y hy with ⟨_, _, hylt, _, hyp1, hyp2⟩
    have h := ordered_prime_mul_inj hxp1 hxp2 hxlt.le hyp1 hyp2 hylt.le
      (by linarith : x.1 * x.2 = y.1 * y.2)
    exact Prod.ext h.1 h.2
  have himg_sub : AllRQ.image (fun rq => rq.2 * rq.1) ⊆ oddSqfModuli z_strip := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨rq, hrq, rfl⟩
    rcases hAll_prop rq hrq with ⟨hr3, hq3, hlt, hq_up, hrp, hqp⟩
    unfold oddSqfModuli
    simp only [Finset.mem_filter, Finset.mem_Icc]
    have h1 : 1 ≤ rq.2 * rq.1 := by nlinarith
    have hle : rq.2 * rq.1 ≤ z_strip := by
      calc rq.2 * rq.1 ≤ upper * upper := Nat.mul_le_mul hq_up (le_trans hlt.le hq_up)
        _ ≤ z_strip := Nat.sqrt_le z_strip
    have hodd : Odd (rq.2 * rq.1) :=
      Odd.mul (hqp.odd_of_ne_two (by omega)) (hrp.odd_of_ne_two (by omega))
    have hcop : Nat.Coprime rq.2 rq.1 :=
      (hqp.coprime_iff_not_dvd).mpr (fun hdvd => by have := Nat.le_of_dvd hrp.pos hdvd; omega)
    have hsqf : Squarefree (rq.2 * rq.1) :=
      (Nat.squarefree_mul hcop).mpr ⟨hqp.squarefree, hrp.squarefree⟩
    exact ⟨⟨h1, hle⟩, hodd, hsqf⟩
  have herr_le : ∀ (err : ℕ → ℝ), (∀ d, 0 ≤ err d) →
      (∑ kt ∈ K_set ×ˢ T_set, ∑ rq ∈ RQ_bin kt.1 kt.2, err (rq.2 * rq.1)) ≤
      ∑ d ∈ oddSqfModuli z_strip, err d := by
    intro err herr_nn
    rw [← Finset.sum_biUnion hdisj_RQ, ← Finset.sum_image hinj_mul]
    exact Finset.sum_le_sum_of_subset_of_nonneg himg_sub (fun _ _ _ => herr_nn _)
  have hsum_kt := Finset.sum_le_sum hper_kt
  have hsplit_rhs :
      (∑ kt ∈ K_set ×ˢ T_set, ∑ rq ∈ RQ_bin kt.1 kt.2,
        (200 * boxMainTerm X * ((rho (rq.2 * rq.1) : ℝ) / ((rq.2 * rq.1 : ℕ) : ℝ)) +
         100 * errA (rq.2 * rq.1) + 100 * errB (rq.2 * rq.1))) =
      200 * boxMainTerm X *
        (∑ kt ∈ K_set ×ˢ T_set, ∑ rq ∈ RQ_bin kt.1 kt.2,
          (rho (rq.2 * rq.1) : ℝ) / ((rq.2 * rq.1 : ℕ) : ℝ)) +
      100 * (∑ kt ∈ K_set ×ˢ T_set, ∑ rq ∈ RQ_bin kt.1 kt.2, errA (rq.2 * rq.1)) +
      100 * (∑ kt ∈ K_set ×ˢ T_set, ∑ rq ∈ RQ_bin kt.1 kt.2, errB (rq.2 * rq.1)) := by
    have hinner : ∀ kt ∈ K_set ×ˢ T_set,
        (∑ rq ∈ RQ_bin kt.1 kt.2,
          (200 * boxMainTerm X * ((rho (rq.2 * rq.1) : ℝ) / ((rq.2 * rq.1 : ℕ) : ℝ)) +
           100 * errA (rq.2 * rq.1) + 100 * errB (rq.2 * rq.1))) =
        200 * boxMainTerm X *
          (∑ rq ∈ RQ_bin kt.1 kt.2, (rho (rq.2 * rq.1) : ℝ) / ((rq.2 * rq.1 : ℕ) : ℝ)) +
        100 * (∑ rq ∈ RQ_bin kt.1 kt.2, errA (rq.2 * rq.1)) +
        100 * (∑ rq ∈ RQ_bin kt.1 kt.2, errB (rq.2 * rq.1)) := by
      intro kt _
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hsplit_rhs] at hsum_kt
  have hA_bound := herr_le errA (fun _ => abs_nonneg _)
  have hB_bound := herr_le errB (fun _ => abs_nonneg _)
  linarith


/-- Reusable Type I remainder bound for `boxRoughSeqPiecewise X ⌊(log X)^30⌋₊ ⌊X^(δ/100)⌋₊`
    at any sub-half level `1 <= D <= ⌊X^(1/2 - η)⌋₊` (`0 < η <= 1/4`): eventually bounded by
    `ε * sieveProd (Nat.sqrt X + 1) * boxMainTerm X` for any `ε > 0`. -/
theorem boxRoughSeqPiecewise_typeI_subhalf_bound
    (η δ ε : ℝ) (hη : 0 < η) (hη_le : η ≤ (1 : ℝ) / 4) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ X₀ : ℕ, 100000 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      let z₀ := Nat.floor ((Real.log (X : ℝ)) ^ 30)
      let H := Nat.floor ((X : ℝ) ^ (δ / 100))
      ∀ D : ℕ, 1 ≤ D → D ≤ Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 2 - η)) →
        (∑ d ∈ oddSqfModuli D,
          |(∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), boxRoughSeqPiecewise X z₀ H n) -
            ((rho d : ℝ) / (d : ℝ)) * boxMainTerm X|) ≤
        ε * sieveProd (Nat.sqrt X + 1) * boxMainTerm X := by
  rcases sieveProd_global_bounds with ⟨c₁, _c₂, hc₁_pos, _, hsieve⟩
  rcases boxMainTerm_lower with ⟨X₁, hX₁, hbox_lo⟩
  rcases eventually_mul_log_add_one_pow_le_rpow 8 30 (by norm_num : (0 : ℝ) < (1 : ℝ) / 4) with
    ⟨X₂, hX₂, hz₀_ev⟩
  rcases eventually_mul_log_add_one_pow_le_rpow (512 / (ε * c₁)) 3 hη with
    ⟨X₃, hX₃, hη_ev⟩
  set L_req : ℝ := max 10000 (9216000 / (ε * c₁))
  have hlog_ev : ∀ᶠ x : ℝ in Filter.atTop, L_req ≤ Real.log x :=
    Real.tendsto_log_atTop.eventually_ge_atTop L_req
  rcases Filter.eventually_atTop.mp hlog_ev with ⟨R₄, hR₄⟩
  set X₄ := max 100000 (Nat.ceil R₄)
  refine ⟨max X₁ (max X₂ (max X₃ X₄)), le_trans hX₁ (le_max_left _ _), fun X hX => ?_⟩
  have hX_ge1 : X₁ ≤ X := le_trans (le_max_left _ _) hX
  have hX_ge2 : X₂ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX
  have hX_ge3 : X₃ ≤ X :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hX
  have hX_ge4 : X₄ ≤ X :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hX
  have hX100 : 100000 ≤ X := le_trans hX₁ hX_ge1
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX_ge1_r : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hL_ge : L_req ≤ Real.log (X : ℝ) := by
    apply hR₄ (X : ℝ)
    calc R₄ ≤ (Nat.ceil R₄ : ℝ) := Nat.le_ceil R₄
      _ ≤ (X₄ : ℝ) := by exact_mod_cast le_max_right 100000 (Nat.ceil R₄)
      _ ≤ (X : ℝ) := by exact_mod_cast hX_ge4
  have hlog_ge : 10000 ≤ Real.log (X : ℝ) := le_trans (le_max_left _ _) hL_ge
  have hlog_pos : 0 < Real.log (X : ℝ) := by linarith
  dsimp only
  set z₀ := Nat.floor ((Real.log (X : ℝ)) ^ 30)
  set H := Nat.floor ((X : ℝ) ^ (δ / 100))
  intro D hD hD_le
  have hz₀_ge3 : 3 ≤ z₀ := by
    apply Nat.le_floor
    have h1 : (10000 : ℝ) ^ 30 ≤ (Real.log (X : ℝ)) ^ 30 :=
      pow_le_pow_left₀ (by norm_num) hlog_ge 30
    have h2 : ((3 : ℕ) : ℝ) ≤ (10000 : ℝ) ^ 30 := by norm_num
    linarith only [h1, h2]
  have hz₀_le_P1 : z₀ ≤ boxP1 X := by
    have h1 : (z₀ : ℝ) ≤ (Real.log (X : ℝ) + 1) ^ 30 :=
      le_trans (Nat.floor_le (by positivity))
        (pow_le_pow_left₀ hlog_pos.le (by linarith only [hlog_pos]) 30)
    have h2 := hz₀_ev X hX_ge2
    have h3 := boxP1_ge_rpow_quarter_div_8 hX100
    have hle_r : (z₀ : ℝ) ≤ (boxP1 X : ℝ) := by linarith only [h1, h2, h3]
    exact_mod_cast hle_r
  have hH_ge1 : 1 ≤ H := Nat.le_floor (Real.one_le_rpow hX_ge1_r (by positivity))
  have hraw := boxRoughSeqPiecewise_typeI_error_sum_bound (X := X) (z₀ := z₀) (H := H) (D := D)
    hX100 hz₀_ge3 hz₀_le_P1 hH_ge1 hD
  -- Target lower bound
  have hsqrt_ge5 : 5 ≤ Nat.sqrt X + 1 := by
    have : 100 ≤ Nat.sqrt X := Nat.le_sqrt.mpr (by omega)
    omega
  have hsieve_lo : c₁ / Real.log (X : ℝ) ≤ sieveProd (Nat.sqrt X + 1) := by
    have h1 := (hsieve (Nat.sqrt X + 1) hsqrt_ge5).1
    have hsqrt_le_X : Nat.sqrt X + 1 ≤ X := by
      have hsq : Nat.sqrt X * Nat.sqrt X ≤ X := Nat.sqrt_le X
      have hge10 : 10 ≤ Nat.sqrt X := Nat.le_sqrt.mpr (by omega)
      nlinarith
    have hlog_le : Real.log ((Nat.sqrt X + 1 : ℕ) : ℝ) ≤ Real.log (X : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hsqrt_le_X)
    exact le_trans (div_le_div_of_nonneg_left hc₁_pos.le
      (Real.log_pos (by exact_mod_cast (by omega : 1 < Nat.sqrt X + 1))) hlog_le) h1
  set Target := sieveProd (Nat.sqrt X + 1) * boxMainTerm X
  have hTarget_ge :
      (c₁ / 128) * ((X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 2) ≤ Target := by
    have hlo := hbox_lo X hX_ge1
    have hbox_pos : 0 < boxMainTerm X := lt_of_lt_of_le (by positivity) hlo
    have hm1 := mul_le_mul_of_nonneg_right hsieve_lo hbox_pos.le
    have hm2 := mul_le_mul_of_nonneg_left hlo (by positivity : 0 ≤ c₁ / Real.log (X : ℝ))
    have hrew : (c₁ / Real.log (X : ℝ)) * ((X : ℝ) ^ ((3 : ℝ) / 4) / (128 * Real.log (X : ℝ))) =
        (c₁ / 128) * ((X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 2) := by
      field_simp [hlog_pos.ne']
    linarith only [hm1, hm2, hrew]
  -- Upper bounds on D, log D + 1, card(boxRoughs X z₀), log z₀ + 3, and lower bound on z₀
  have hD_rpow : (D : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2 - η) :=
    le_trans (by exact_mod_cast hD_le) (Nat.floor_le (by positivity))
  have hD_half : (D : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) :=
    le_trans hD_rpow (Real.rpow_le_rpow_of_exponent_le hX_ge1_r (by linarith only [hη]))
  have hD_le_X : D ≤ X := by
    have h1 : (D : ℝ) ≤ (X : ℝ) :=
      le_trans hD_half (le_trans (Real.rpow_le_rpow_of_exponent_le hX_ge1_r (by norm_num : (1 : ℝ) / 2 ≤ 1))
        (by rw [Real.rpow_one]))
    exact_mod_cast h1
  have hlogD_le : Real.log (D : ℝ) + 1 ≤ 2 * Real.log (X : ℝ) := by
    have h1 := log_natCast_add_one_le (by omega : 1 ≤ X) hD_le_X
    linarith only [h1, hlog_ge]
  have hcard_roughs : ((boxRoughs X z₀).card : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := by
    have hsub : boxRoughs X z₀ ⊆ Finset.Icc 1 (boxP2 X) := by
      intro b hb
      rcases Finset.mem_Icc.mp (mem_boxRoughs_iff.mp hb).1 with ⟨hb1, hb2⟩
      have hP1_pos := (box_params_ge hX100).1
      exact Finset.mem_Icc.mpr ⟨by omega, hb2⟩
    have hc : (boxRoughs X z₀).card ≤ boxP2 X := by
      simpa using Finset.card_le_card hsub
    exact le_trans (by exact_mod_cast hc) (boxP2_le_rpow_quarter hX100)
  -- First summand <= (ε / 2) * Target
  have hpart1 :
      (D : ℝ) * (Real.log (D : ℝ) + 1) * ((boxRoughs X z₀).card : ℝ) ≤
      (ε / 2) * Target := by
    have h1 : (D : ℝ) * (Real.log (D : ℝ) + 1) * ((boxRoughs X z₀).card : ℝ) ≤
        2 * Real.log (X : ℝ) * (X : ℝ) ^ ((3 : ℝ) / 4 - η) := by
      have hm1 := mul_le_mul hD_rpow hlogD_le (log_natCast_add_one_nonneg D) (by positivity)
      have hm2 := mul_le_mul hm1 hcard_roughs (Nat.cast_nonneg _) (by positivity)
      have hr : (X : ℝ) ^ ((1 : ℝ) / 2 - η) * (2 * Real.log (X : ℝ)) * (X : ℝ) ^ ((1 : ℝ) / 4) =
          2 * Real.log (X : ℝ) * ((X : ℝ) ^ ((1 : ℝ) / 2 - η) * (X : ℝ) ^ ((1 : ℝ) / 4)) := by ring
      have hr2 : (X : ℝ) ^ ((1 : ℝ) / 2 - η) * (X : ℝ) ^ ((1 : ℝ) / 4) = (X : ℝ) ^ ((3 : ℝ) / 4 - η) := by
        rw [← Real.rpow_add hX_pos]; congr 1; ring
      rw [hr, hr2] at hm2
      exact hm2
    have hlog3_rpow : (512 / (ε * c₁)) * (Real.log (X : ℝ)) ^ 3 ≤ (X : ℝ) ^ η := by
      have hev := hη_ev X hX_ge3
      have hle : (Real.log (X : ℝ)) ^ 3 ≤ (Real.log (X : ℝ) + 1) ^ 3 :=
        pow_le_pow_left₀ hlog_pos.le (by linarith only [hlog_pos]) 3
      have hm := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 512 / (ε * c₁))
      linarith only [hev, hm]
    have h2 : 2 * Real.log (X : ℝ) * (X : ℝ) ^ ((3 : ℝ) / 4 - η) ≤
        (ε / 2) * ((c₁ / 128) * ((X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 2)) := by
      have hrew_rhs :
          (ε / 2) * ((c₁ / 128) * ((X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 2)) =
          ((ε / 2) * (c₁ / 128) * (X : ℝ) ^ ((3 : ℝ) / 4)) / (Real.log (X : ℝ)) ^ 2 := by ring
      rw [hrew_rhs, le_div_iff₀ (by positivity : 0 < (Real.log (X : ℝ)) ^ 2)]
      have hsplit : (X : ℝ) ^ ((3 : ℝ) / 4) = (X : ℝ) ^ ((3 : ℝ) / 4 - η) * (X : ℝ) ^ η := by
        rw [← Real.rpow_add hX_pos]; congr 1; ring
      rw [hsplit]
      have hm := mul_le_mul_of_nonneg_left hlog3_rpow
        (by positivity : 0 ≤ (ε / 2) * (c₁ / 128) * (X : ℝ) ^ ((3 : ℝ) / 4 - η))
      have hsimp : (ε / 2) * (c₁ / 128) * ((X : ℝ) ^ ((3 : ℝ) / 4 - η) *
          ((512 / (ε * c₁)) * (Real.log (X : ℝ)) ^ 3)) =
          2 * Real.log (X : ℝ) * (X : ℝ) ^ ((3 : ℝ) / 4 - η) * (Real.log (X : ℝ)) ^ 2 := by
        field_simp [hε.ne', hc₁_pos.ne']; ring
      have hm' : (ε / 2) * (c₁ / 128) * ((X : ℝ) ^ ((3 : ℝ) / 4 - η) *
          ((512 / (ε * c₁)) * (Real.log (X : ℝ)) ^ 3)) ≤
          (ε / 2) * (c₁ / 128) * ((X : ℝ) ^ ((3 : ℝ) / 4 - η) * (X : ℝ) ^ η) := by
        linarith only [hm]
      linarith only [hm', hsimp]
    exact le_trans h1 (le_trans h2 (mul_le_mul_of_nonneg_left hTarget_ge (by positivity)))
  -- Second summand <= (ε / 2) * Target
  have hpart2 :
      (4 * (boxP2 X : ℝ) * (D : ℝ) * (Real.log (D : ℝ) + 1) +
        132 * (boxP2 X : ℝ) * (boxK X : ℝ) * (Real.log (D : ℝ) + 1) ^ 2 *
          (Real.log (z₀ : ℝ) + 3)) / (z₀ : ℝ) ≤
      (ε / 2) * Target := by
    have hz₀_ge : ((1 : ℝ) / 2) * (Real.log (X : ℝ)) ^ 6 ≤ (z₀ : ℝ) := by
      have hfl : (Real.log (X : ℝ)) ^ 30 - 1 < (z₀ : ℝ) := Nat.sub_one_lt_floor _
      have hpow6_le : (Real.log (X : ℝ)) ^ 6 ≤ (Real.log (X : ℝ)) ^ 30 :=
        pow_le_pow_right₀ (by linarith only [hlog_ge]) (by norm_num)
      have h2_le : (2 : ℝ) ≤ (Real.log (X : ℝ)) ^ 6 := by
        have h1 : (10000 : ℝ) ^ 6 ≤ (Real.log (X : ℝ)) ^ 6 :=
          pow_le_pow_left₀ (by norm_num) hlog_ge 6
        have h2 : (2 : ℝ) ≤ (10000 : ℝ) ^ 6 := by norm_num
        linarith only [h1, h2]
      linarith only [hfl, hpow6_le, h2_le]
    have hlogz₀_le : Real.log (z₀ : ℝ) + 3 ≤ 31 * Real.log (X : ℝ) := by
      have hz_le : (z₀ : ℝ) ≤ (Real.log (X : ℝ)) ^ 30 := Nat.floor_le (by positivity)
      have h1 : Real.log (z₀ : ℝ) ≤ Real.log ((Real.log (X : ℝ)) ^ 30) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < z₀)) hz_le
      rw [Real.log_pow] at h1
      push_cast at h1
      have h2 : Real.log (Real.log (X : ℝ)) ≤ Real.log (X : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos hlog_pos
      linarith only [h1, h2, hlog_ge]
    have hP2 := boxP2_le_rpow_quarter hX100
    have hK := boxK_le_rpow_half hX100
    have hr34 : (X : ℝ) ^ ((1 : ℝ) / 4) * (X : ℝ) ^ ((1 : ℝ) / 2) = (X : ℝ) ^ ((3 : ℝ) / 4) := by
      rw [← Real.rpow_add hX_pos]; norm_num
    have hnum1 : 4 * (boxP2 X : ℝ) * (D : ℝ) * (Real.log (D : ℝ) + 1) ≤
        8 * (X : ℝ) ^ ((3 : ℝ) / 4) * (Real.log (X : ℝ)) ^ 3 := by
      have hm1 := mul_le_mul hP2 hD_half (Nat.cast_nonneg _) (by positivity)
      rw [hr34] at hm1
      have hm2 := mul_le_mul hm1 hlogD_le (log_natCast_add_one_nonneg D) (by positivity)
      have hlog1_le3 : Real.log (X : ℝ) ≤ (Real.log (X : ℝ)) ^ 3 := by
        have hsq1 : 1 ≤ (Real.log (X : ℝ)) ^ 2 := by nlinarith only [hlog_ge]
        have hm := mul_le_mul_of_nonneg_left hsq1 hlog_pos.le
        linarith only [hm]
      have hm3 := mul_le_mul_of_nonneg_left hlog1_le3
        (by positivity : 0 ≤ 2 * (X : ℝ) ^ ((3 : ℝ) / 4))
      linarith only [hm2, hm3]
    have hnum2 :
        132 * (boxP2 X : ℝ) * (boxK X : ℝ) * (Real.log (D : ℝ) + 1) ^ 2 * (Real.log (z₀ : ℝ) + 3) ≤
        16992 * (X : ℝ) ^ ((3 : ℝ) / 4) * (Real.log (X : ℝ)) ^ 3 := by
      have hm1 := mul_le_mul hP2 hK (Nat.cast_nonneg _) (by positivity)
      rw [hr34] at hm1
      have hsqD : (Real.log (D : ℝ) + 1) ^ 2 ≤ 4 * (Real.log (X : ℝ)) ^ 2 := by
        have hp := pow_le_pow_left₀ (log_natCast_add_one_nonneg D) hlogD_le 2
        have heq : (2 * Real.log (X : ℝ)) ^ 2 = 4 * (Real.log (X : ℝ)) ^ 2 := by ring
        linarith only [hp, heq]
      have hm2 := mul_le_mul hm1 hsqD (by positivity) (by positivity)
      have hlogz_nn : 0 ≤ Real.log (z₀ : ℝ) + 3 := by
        have hnn : 0 ≤ Real.log (z₀ : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ z₀))
        linarith only [hnn]
      have hm3 := mul_le_mul hm2 hlogz₀_le hlogz_nn (by positivity)
      have heq1 : 132 * ((X : ℝ) ^ ((3 : ℝ) / 4) * (4 * (Real.log (X : ℝ)) ^ 2) * (31 * Real.log (X : ℝ))) =
          16368 * (X : ℝ) ^ ((3 : ℝ) / 4) * (Real.log (X : ℝ)) ^ 3 := by ring
      have hnn3 : 0 ≤ (X : ℝ) ^ ((3 : ℝ) / 4) * (Real.log (X : ℝ)) ^ 3 := by positivity
      linarith only [hm3, heq1, hnn3]
    have hcoeff_log : 36000 / Real.log (X : ℝ) ≤ (ε / 2) * (c₁ / 128) := by
      have hL2 : 9216000 / (ε * c₁) ≤ Real.log (X : ℝ) := le_trans (le_max_right _ _) hL_ge
      rw [div_le_iff₀ hlog_pos]
      have hm3 := mul_le_mul_of_nonneg_left hL2 (by positivity : 0 ≤ (ε / 2) * (c₁ / 128))
      have hsimp : (ε / 2) * (c₁ / 128) * (9216000 / (ε * c₁)) = 36000 := by
        field_simp [hε.ne', hc₁_pos.ne']; ring
      linarith only [hm3, hsimp]
    have hnum_sum :
        4 * (boxP2 X : ℝ) * (D : ℝ) * (Real.log (D : ℝ) + 1) +
          132 * (boxP2 X : ℝ) * (boxK X : ℝ) * (Real.log (D : ℝ) + 1) ^ 2 * (Real.log (z₀ : ℝ) + 3) ≤
        18000 * (X : ℝ) ^ ((3 : ℝ) / 4) * (Real.log (X : ℝ)) ^ 3 := by
      have hnn3 : 0 ≤ (X : ℝ) ^ ((3 : ℝ) / 4) * (Real.log (X : ℝ)) ^ 3 := by positivity
      linarith only [hnum1, hnum2, hnn3]
    calc (4 * (boxP2 X : ℝ) * (D : ℝ) * (Real.log (D : ℝ) + 1) +
            132 * (boxP2 X : ℝ) * (boxK X : ℝ) * (Real.log (D : ℝ) + 1) ^ 2 *
              (Real.log (z₀ : ℝ) + 3)) / (z₀ : ℝ)
        ≤ (18000 * (X : ℝ) ^ ((3 : ℝ) / 4) * (Real.log (X : ℝ)) ^ 3) /
            (((1 : ℝ) / 2) * (Real.log (X : ℝ)) ^ 6) :=
          div_le_div₀ (by positivity) hnum_sum (by positivity) hz₀_ge
      _ = (36000 / Real.log (X : ℝ)) * ((X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 2) := by
          field_simp [hlog_pos.ne']; ring
      _ ≤ ((ε / 2) * (c₁ / 128)) * ((X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_right hcoeff_log (by positivity)
      _ = (ε / 2) * ((c₁ / 128) * ((X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 2)) := by ring
      _ ≤ (ε / 2) * Target := mul_le_mul_of_nonneg_left hTarget_ge (by positivity)
  have hsum_eps : (ε / 2) * Target + (ε / 2) * Target = ε * sieveProd (Nat.sqrt X + 1) * boxMainTerm X := by
    dsimp [Target]; ring
  linarith only [hraw, hpart1, hpart2, hsum_eps]


end Term4ABoundaryAndBilinear

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
