import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicIdealComparisonBridgeFundLemma

/-!
# Multi-Interval Brun-Hooley Fundamental Lemma & Thin-Strip Bounds

Instantiates `multi_brun_weight_abs_sub_le` on the closed-form dyadic log-interval
partition `multiBrunCut Y z₁ z₀` of `(Y, z₀)`, yielding:
1. `exists_multi_brun_fundamental_lemma`: universal-constant multi-interval Fundamental
   Lemma for `idealDiffWeight N Y` with `z₀ = floor((3 * N^3)^alpha)` and `d <= 2 * N`,
   whose Brun tail decays super-exponentially as `(25000 * alpha)^(floor(1 / (100 * alpha)))`.
2. `exists_multi_brun_thin_strip_upper`: universal-constant upper bound for
   `idealDiffWeight N Y` on thin strips `d <= N^(7/4)` (covering both `X^(1/3 +- tau)`
   and `X^(1/2 +- tau)` for `tau < 1/12`).
-/

namespace HeathBrown2001

open scoped BigOperators
open Filter Topology

noncomputable section

/-! ## Section 1: Closed-Form Dyadic Log-Interval Partition -/

/-- Closed-form endpoints of the multi-interval Brun partition of `[Y + 1, z₀)`:
    index `0` is `Y + 1`, and index `j + 1` is `min z₀ (z₁ ^ (2 ^ j))`. -/
def multiBrunCut (Y z₁ z₀ : ℕ) : ℕ → ℕ
  | 0 => Y + 1
  | j + 1 => min z₀ (z₁ ^ (2 ^ j))

lemma multiBrunCut_mono {Y z₁ z₀ : ℕ} (hYz₁ : Y + 1 ≤ z₁) (hYz₀ : Y + 1 ≤ z₀)
    (hz₁ : 1 ≤ z₁) : Monotone (multiBrunCut Y z₁ z₀) := by
  refine monotone_nat_of_le_succ fun j => ?_
  cases j with
  | zero =>
    simp only [multiBrunCut, pow_zero, pow_one, le_min_iff]
    exact ⟨hYz₀, hYz₁⟩
  | succ k =>
    simp only [multiBrunCut]
    refine min_le_min_left z₀ ?_
    exact Nat.pow_le_pow_right hz₁ (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k))

/-- Prime interval `j` of the multi-interval Brun partition. -/
def multiBrunSet (Y z₁ z₀ : ℕ) (j : ℕ) : Finset ℕ :=
  (Finset.Ico (multiBrunCut Y z₁ z₀ j) (multiBrunCut Y z₁ z₀ (j + 1))).filter Nat.Prime

lemma multiBrunSet_pairwise_disjoint {Y z₁ z₀ : ℕ} (hYz₁ : Y + 1 ≤ z₁) (hYz₀ : Y + 1 ≤ z₀)
    (hz₁ : 1 ≤ z₁) (J : ℕ) :
    Pairwise fun (i j : Fin J) => Disjoint (multiBrunSet Y z₁ z₀ i.1) (multiBrunSet Y z₁ z₀ j.1) := by
  have hmono := multiBrunCut_mono hYz₁ hYz₀ hz₁
  intro i j hij
  rw [Finset.disjoint_left]
  intro p hpi hpj
  have hi := Finset.mem_Ico.mp (Finset.mem_filter.mp hpi).1
  have hj := Finset.mem_Ico.mp (Finset.mem_filter.mp hpj).1
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · have hcut := hmono (show i.1 + 1 ≤ j.1 by omega)
    omega
  · have hcut := hmono (show j.1 + 1 ≤ i.1 by omega)
    omega

lemma multiBrunSet_biUnion_eq {Y z₁ z₀ J : ℕ} (hJ : 1 ≤ J)
    (hYz₁ : Y + 1 ≤ z₁) (hYz₀ : Y + 1 ≤ z₀) (hz₁ : 1 ≤ z₁)
    (hcov : z₀ ≤ z₁ ^ (2 ^ (J - 1))) :
    (Finset.univ.biUnion (fun j : Fin J => multiBrunSet Y z₁ z₀ j.1)) =
      (Finset.Ico (Y + 1) z₀).filter Nat.Prime := by
  have hmono := multiBrunCut_mono hYz₁ hYz₀ hz₁
  have htop : multiBrunCut Y z₁ z₀ J = z₀ := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show J ≠ 0 by omega)
    simp only [multiBrunCut] at hcov ⊢
    exact min_eq_left hcov
  ext p
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, multiBrunSet,
    Finset.mem_filter, Finset.mem_Ico]
  constructor
  · rintro ⟨j, ⟨hlo, hhi⟩, hpr⟩
    have h0 : Y + 1 ≤ multiBrunCut Y z₁ z₀ j.1 := hmono (Nat.zero_le j.1)
    have h1 : multiBrunCut Y z₁ z₀ (j.1 + 1) ≤ z₀ :=
      le_trans (hmono (show j.1 + 1 ≤ J by omega)) htop.le
    exact ⟨⟨le_trans h0 hlo, lt_of_lt_of_le hhi h1⟩, hpr⟩
  · rintro ⟨⟨hlo, hhi⟩, hpr⟩
    have hex : ∃ k : ℕ, p < multiBrunCut Y z₁ z₀ k := ⟨J, by rwa [htop]⟩
    classical
    set k := Nat.find hex
    have hk_lt : p < multiBrunCut Y z₁ z₀ k := Nat.find_spec hex
    have hk_pos : 0 < k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      rw [hk0, multiBrunCut] at hk_lt
      omega
    have hk_le : k ≤ J := Nat.find_min' hex (by rwa [htop])
    have hprev : ¬ p < multiBrunCut Y z₁ z₀ (k - 1) := Nat.find_min hex (by omega)
    refine ⟨⟨k - 1, by omega⟩, ⟨⟨?_, ?_⟩, hpr⟩⟩
    · exact le_of_not_gt hprev
    · simpa [show k - 1 + 1 = k by omega] using hk_lt

/-- Local copy of elementary Stirling-free bound `S^m / m! <= (3 * S / m)^m`. -/
lemma mb_pow_div_factorial_le {S : ℝ} (hS : 0 ≤ S) {m : ℕ} (hm : 1 ≤ m) :
    S ^ m / ((m.factorial : ℕ) : ℝ) ≤ (3 * S / (m : ℝ)) ^ m := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hfac_pos : (0 : ℝ) < ((m.factorial : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hexp_ge : (m : ℝ) ^ m / ((m.factorial : ℕ) : ℝ) ≤ Real.exp (m : ℝ) :=
    Real.pow_div_factorial_le_exp (m : ℝ) hm_pos.le m
  have h3 : Real.exp (m : ℝ) ≤ (3 : ℝ) ^ m := by
    have he3 : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
    calc Real.exp (m : ℝ) = Real.exp ((m : ℕ) * (1 : ℝ)) := by simp
      _ = (Real.exp 1) ^ m := by rw [Real.exp_nat_mul]
      _ ≤ (3 : ℝ) ^ m := pow_le_pow_left₀ (Real.exp_pos 1).le he3 m
  have hfac_ge : (m : ℝ) ^ m / (3 : ℝ) ^ m ≤ ((m.factorial : ℕ) : ℝ) := by
    have hle := le_trans hexp_ge h3
    rw [div_le_iff₀ hfac_pos] at hle
    rw [div_le_iff₀ (by positivity)]
    linarith
  rw [div_pow, mul_pow, div_le_div_iff₀ hfac_pos (by positivity)]
  have hmul : (m : ℝ) ^ m ≤ (3 : ℝ) ^ m * ((m.factorial : ℕ) : ℝ) := by
    rw [div_le_iff₀ (by positivity)] at hfac_ge
    linarith
  calc S ^ m * (m : ℝ) ^ m
      ≤ S ^ m * ((3 : ℝ) ^ m * ((m.factorial : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hmul (pow_nonneg hS m)
    _ = (3 : ℝ) ^ m * S ^ m * ((m.factorial : ℕ) : ℝ) := by ring

/-- Local copy of `exp(-2 * sum g) <= prod (1 - g)`. -/
lemma mb_prod_one_sub_ge_exp_neg_two_sum {P : Finset ℕ} {g : ℕ → ℝ}
    (hg0 : ∀ p ∈ P, 0 ≤ g p) (hg1 : ∀ p ∈ P, g p ≤ 1 / 2) :
    Real.exp (-2 * ∑ p ∈ P, g p) ≤ ∏ p ∈ P, (1 - g p) := by
  have hsum : -2 * ∑ p ∈ P, g p = ∑ p ∈ P, (-2 * g p) := by rw [Finset.mul_sum]
  rw [hsum, Real.exp_sum]
  gcongr with p hp
  have h0 := hg0 p hp
  have h1 := hg1 p hp
  have hexp : 1 + 2 * g p ≤ Real.exp (2 * g p) := by linarith [Real.add_one_le_exp (2 * g p)]
  have hmul : 1 ≤ (1 - g p) * (1 + 2 * g p) := by nlinarith
  have hpos : 0 < Real.exp (2 * g p) := Real.exp_pos _
  rw [show (-2 * g p : ℝ) = -(2 * g p) by ring, Real.exp_neg]
  have hle : 1 ≤ (1 - g p) * Real.exp (2 * g p) :=
    le_trans hmul (mul_le_mul_of_nonneg_left hexp (by linarith))
  have := mul_le_mul_of_nonneg_right hle (inv_nonneg.mpr hpos.le)
  rw [one_mul, mul_assoc, mul_inv_cancel₀ hpos.ne', mul_one] at this
  exact this

/-- Elementary geometric sum `sum_{k in range M} (1 / 2 : R) ^ k <= 2`. -/
lemma sum_inv_two_pow_le_two (M : ℕ) :
    ∑ k ∈ Finset.range M, ((1 : ℝ) / 2) ^ k ≤ 2 := by
  have h := geom_sum_eq (show (1 : ℝ) / 2 ≠ 1 by norm_num) M
  rw [h]
  have hnn : 0 ≤ ((1 : ℝ) / 2) ^ M := by positivity
  have heq : (((1 : ℝ) / 2) ^ M - 1) / ((1 : ℝ) / 2 - 1) = 2 - 2 * ((1 : ℝ) / 2) ^ M := by ring
  linarith

/-- Elementary weighted geometric sum `sum_{k in range M} (k : R) * (1 / 2 : R) ^ k <= 2`. -/
lemma sum_nat_mul_inv_two_pow_le_two (M : ℕ) :
    ∑ k ∈ Finset.range M, (k : ℝ) * ((1 : ℝ) / 2) ^ k ≤ 2 := by
  have hkey : ∀ n : ℕ,
      ∑ k ∈ Finset.range (n + 1), (k : ℝ) * ((1 : ℝ) / 2) ^ k =
        2 - ((n : ℝ) + 2) * ((1 : ℝ) / 2) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      push_cast
      ring
  cases M with
  | zero => simp
  | succ n =>
    rw [hkey n]
    have hnn : 0 ≤ ((n : ℝ) + 2) * ((1 : ℝ) / 2) ^ n := by positivity
    linarith

/-- Elementary geometric sum `sum_{k in range M} (1 / 8 : R) ^ k <= 2`. -/
lemma sum_inv_eight_pow_le_two (M : ℕ) :
    ∑ k ∈ Finset.range M, ((1 : ℝ) / 8) ^ k ≤ 2 := by
  have h := geom_sum_eq (show (1 : ℝ) / 8 ≠ 1 by norm_num) M
  rw [h]
  have hnn : 0 ≤ ((1 : ℝ) / 8) ^ M := by positivity
  have heq : (((1 : ℝ) / 8) ^ M - 1) / ((1 : ℝ) / 8 - 1) = (8 / 7) * (1 - ((1 : ℝ) / 8) ^ M) := by ring
  linarith

/-- For `j >= 1` (`j = m + 1`) and `z₁ >= exp 4`, any density `g` with `0 <= g p <= 4 / p`
    satisfies `sum_{p in multiBrunSet Y z₁ z₀ (m + 1)} g p <= 40`. -/
lemma sum_density_multiBrunSet_succ_le {Y z₁ z₀ m : ℕ}
    (hz₁ : Real.exp 4 ≤ (z₁ : ℝ))
    {g : ℕ → ℝ} (hg0 : ∀ p, p.Prime → Y < p → 0 ≤ g p)
    (hg4 : ∀ p, p.Prime → Y < p → g p ≤ 4 / (p : ℝ))
    (hYz₁ : Y + 1 ≤ z₁) :
    ∑ p ∈ multiBrunSet Y z₁ z₀ (m + 1), g p ≤ 40 := by
  set U₁ := multiBrunCut Y z₁ z₀ (m + 1)
  set U₂ := multiBrunCut Y z₁ z₀ (m + 2)
  by_cases hempty : multiBrunSet Y z₁ z₀ (m + 1) = ∅
  · rw [hempty, Finset.sum_empty]; norm_num
  obtain ⟨p0, hp0⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
  have hp0_Ico := Finset.mem_Ico.mp (Finset.mem_filter.mp hp0).1
  have hlt : U₁ < U₂ := lt_of_le_of_lt hp0_Ico.1 hp0_Ico.2
  have hU₁_eq : U₁ = z₁ ^ (2 ^ m) := by
    dsimp only [U₁, U₂, multiBrunCut] at hlt ⊢
    by_cases h : z₀ ≤ z₁ ^ (2 ^ m)
    · rw [min_eq_left h] at hlt
      have : min z₀ (z₁ ^ (2 ^ (m + 1))) ≤ z₀ := min_le_left _ _
      omega
    · exact min_eq_right (le_of_not_ge h)
  have hU₂_le : U₂ ≤ U₁ ^ 2 := by
    dsimp only [U₂, multiBrunCut]
    calc min z₀ (z₁ ^ (2 ^ (m + 1)))
        ≤ z₁ ^ (2 ^ (m + 1)) := min_le_right _ _
      _ = (z₁ ^ (2 ^ m)) ^ 2 := by rw [← pow_mul, pow_succ]
      _ = U₁ ^ 2 := by rw [← hU₁_eq]
  have hz₁_gt1 : 1 < z₁ := by
    have h1 : (2 : ℝ) ≤ (z₁ : ℝ) := le_trans (by
      have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have : Real.exp 1 ≤ Real.exp 4 := Real.exp_le_exp.mpr (by norm_num)
      linarith) hz₁
    have h2 : 2 ≤ z₁ := by exact_mod_cast h1
    omega
  have hU₁_ge_z₁ : z₁ ≤ U₁ := by
    rw [hU₁_eq]
    exact Nat.le_self_pow (pow_ne_zero m (by norm_num)) z₁
  have hU₁_ge3 : 3 ≤ U₁ := by
    have h1 : (3 : ℝ) ≤ (z₁ : ℝ) := le_trans (by
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      have hpow : (2 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) h2 4
      linarith [show (3 : ℝ) ≤ (2 : ℝ) ^ 4 by norm_num]) hz₁
    have h2 : 3 ≤ z₁ := by exact_mod_cast h1
    omega
  have hlog_U₁_ge4 : 4 ≤ Real.log (U₁ : ℝ) := by
    have h1 : Real.exp 4 ≤ (U₁ : ℝ) := le_trans hz₁ (by exact_mod_cast hU₁_ge_z₁)
    have h2 := Real.log_le_log (Real.exp_pos 4) h1
    rwa [Real.log_exp] at h2
  have hsub : multiBrunSet Y z₁ z₀ (m + 1) ⊆ (Finset.Icc U₁ U₂).filter Nat.Prime := by
    intro p hp
    have ⟨hIco, hpr⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hIco).1, (Finset.mem_Ico.mp hIco).2.le⟩, hpr⟩
  have hsum_inv : ∑ p ∈ multiBrunSet Y z₁ z₀ (m + 1), (1 : ℝ) / (p : ℝ) ≤ 10 := by
    calc ∑ p ∈ multiBrunSet Y z₁ z₀ (m + 1), (1 : ℝ) / (p : ℝ)
        ≤ ∑ p ∈ (Finset.Icc U₁ U₂).filter Nat.Prime, (1 : ℝ) / (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ 8 * (Real.log (Real.log (U₂ : ℝ) / Real.log (U₁ : ℝ)) + 1 / Real.log (U₁ : ℝ)) :=
          sum_inv_prime_Icc_le (by omega) hlt.le
      _ ≤ 8 * (Real.log 2 + 1 / 4) := by
          have hlog_pos : 0 < Real.log (U₁ : ℝ) := by linarith
          have hU₂_pos : (0 : ℝ) < (U₂ : ℝ) := by exact_mod_cast (show 0 < U₂ by omega)
          have hlog2 : Real.log (U₂ : ℝ) ≤ 2 * Real.log (U₁ : ℝ) := by
            calc Real.log (U₂ : ℝ) ≤ Real.log ((U₁ ^ 2 : ℕ) : ℝ) :=
                  Real.log_le_log hU₂_pos (by exact_mod_cast hU₂_le)
              _ = Real.log ((U₁ : ℝ) ^ 2) := by push_cast; rfl
              _ = 2 * Real.log (U₁ : ℝ) := by rw [Real.log_pow]; ring
          have hdiv_le2 : Real.log (U₂ : ℝ) / Real.log (U₁ : ℝ) ≤ 2 := by
            rw [div_le_iff₀ hlog_pos]; linarith
          have hdiv_pos : 0 < Real.log (U₂ : ℝ) / Real.log (U₁ : ℝ) := by
            have hU₂_ge3 : (3 : ℝ) ≤ (U₂ : ℝ) := by exact_mod_cast (show 3 ≤ U₂ by omega)
            have : 0 < Real.log (U₂ : ℝ) := Real.log_pos (by linarith)
            positivity
          have hlog_div : Real.log (Real.log (U₂ : ℝ) / Real.log (U₁ : ℝ)) ≤ Real.log 2 :=
            Real.log_le_log hdiv_pos hdiv_le2
          have hinv_le : 1 / Real.log (U₁ : ℝ) ≤ 1 / 4 :=
            one_div_le_one_div_of_le (by norm_num) hlog_U₁_ge4
          linarith
      _ ≤ 10 := by
          have hln2 : Real.log 2 ≤ 1 := by
            have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
            linarith
          linarith
  calc ∑ p ∈ multiBrunSet Y z₁ z₀ (m + 1), g p
      ≤ ∑ p ∈ multiBrunSet Y z₁ z₀ (m + 1), 4 / (p : ℝ) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have ⟨hIco, hpr⟩ := Finset.mem_filter.mp hp
        have hp_gt : Y < p := by
          have := (Finset.mem_Ico.mp hIco).1
          omega
        exact hg4 p hpr hp_gt
    _ = 4 * ∑ p ∈ multiBrunSet Y z₁ z₀ (m + 1), (1 : ℝ) / (p : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
    _ ≤ 4 * 10 := mul_le_mul_of_nonneg_left hsum_inv (by norm_num)
    _ = 40 := by norm_num

/-- For the bottom interval `j = 0`, `sum_{p in multiBrunSet Y z₁ z₀ 0} g p <= 32 * log(log N)`. -/
lemma sum_density_multiBrunSet_zero_le {Y z₁ z₀ N : ℕ}
    (hY : 24 ≤ Y) (hz₁_le : (z₁ : ℝ) ≤ (N : ℝ)) (hN : Real.exp (Real.exp 2) ≤ (N : ℝ))
    {g : ℕ → ℝ} (hg4 : ∀ p, p.Prime → Y < p → g p ≤ 4 / (p : ℝ)) :
    ∑ p ∈ multiBrunSet Y z₁ z₀ 0, g p ≤ 32 * Real.log (Real.log (N : ℝ)) := by
  by_cases hempty : multiBrunSet Y z₁ z₀ 0 = ∅
  · rw [hempty, Finset.sum_empty]
    have hlogN : Real.exp 2 ≤ Real.log (N : ℝ) := by
      have := Real.log_le_log (Real.exp_pos _) hN; rwa [Real.log_exp] at this
    have hllN : 2 ≤ Real.log (Real.log (N : ℝ)) := by
      have := Real.log_le_log (Real.exp_pos _) hlogN; rwa [Real.log_exp] at this
    linarith
  obtain ⟨p0, hp0⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
  have hp0_Ico := Finset.mem_Ico.mp (Finset.mem_filter.mp hp0).1
  set U₂ := multiBrunCut Y z₁ z₀ 1
  have hU₁_le : Y + 1 ≤ U₂ := le_trans hp0_Ico.1 hp0_Ico.2.le
  have hU₂_leN : (U₂ : ℝ) ≤ (N : ℝ) := by
    have : U₂ ≤ z₁ := by
      dsimp only [U₂, multiBrunCut]
      simpa using min_le_right z₀ z₁
    exact le_trans (by exact_mod_cast this) hz₁_le
  have hlogY : (3 : ℝ) ≤ Real.log ((Y + 1 : ℕ) : ℝ) := by
    have h1 : Real.exp 3 ≤ ((Y + 1 : ℕ) : ℝ) := by
      have he3 : Real.exp 1 ≤ 2.72 := le_trans Real.exp_one_lt_d9.le (by norm_num)
      have hpow : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      have hcub : (Real.exp 1) ^ 3 ≤ (2.72 : ℝ) ^ 3 := pow_le_pow_left₀ (Real.exp_pos 1).le he3 3
      have hY25 : (25 : ℝ) ≤ ((Y + 1 : ℕ) : ℝ) := by exact_mod_cast (show 25 ≤ Y + 1 by omega)
      linarith [show (2.72 : ℝ) ^ 3 ≤ 25 by norm_num]
    have h2 := Real.log_le_log (Real.exp_pos 3) h1
    rwa [Real.log_exp] at h2
  have hlogN_ge : Real.exp 2 ≤ Real.log (N : ℝ) := by
    have := Real.log_le_log (Real.exp_pos _) hN; rwa [Real.log_exp] at this
  have hllN_ge2 : 2 ≤ Real.log (Real.log (N : ℝ)) := by
    have := Real.log_le_log (Real.exp_pos _) hlogN_ge; rwa [Real.log_exp] at this
  have hsub : multiBrunSet Y z₁ z₀ 0 ⊆ (Finset.Icc (Y + 1) U₂).filter Nat.Prime := by
    intro p hp
    have ⟨hIco, hpr⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hIco).1, (Finset.mem_Ico.mp hIco).2.le⟩, hpr⟩
  have hsum_inv : ∑ p ∈ multiBrunSet Y z₁ z₀ 0, (1 : ℝ) / (p : ℝ) ≤ 8 * Real.log (Real.log (N : ℝ)) := by
    calc ∑ p ∈ multiBrunSet Y z₁ z₀ 0, (1 : ℝ) / (p : ℝ)
        ≤ ∑ p ∈ (Finset.Icc (Y + 1) U₂).filter Nat.Prime, (1 : ℝ) / (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ 8 * (Real.log (Real.log (U₂ : ℝ) / Real.log ((Y + 1 : ℕ) : ℝ)) +
            1 / Real.log ((Y + 1 : ℕ) : ℝ)) :=
          sum_inv_prime_Icc_le (by omega) hU₁_le
      _ ≤ 8 * Real.log (Real.log (N : ℝ)) := by
          have hU₂_pos : (0 : ℝ) < (U₂ : ℝ) := by exact_mod_cast (show 0 < U₂ by omega)
          have hlogU₂_le : Real.log (U₂ : ℝ) ≤ Real.log (N : ℝ) := Real.log_le_log hU₂_pos hU₂_leN
          have hlogU₂_pos : 0 < Real.log (U₂ : ℝ) := by
            have hY1_pos : (0 : ℝ) < ((Y + 1 : ℕ) : ℝ) := by positivity
            have hle_log := Real.log_le_log hY1_pos (show ((Y + 1 : ℕ) : ℝ) ≤ (U₂ : ℝ) by exact_mod_cast hU₁_le)
            linarith
          have hdiv_le : Real.log (U₂ : ℝ) / Real.log ((Y + 1 : ℕ) : ℝ) ≤ Real.log (N : ℝ) / 3 := by
            calc Real.log (U₂ : ℝ) / Real.log ((Y + 1 : ℕ) : ℝ)
                ≤ Real.log (N : ℝ) / Real.log ((Y + 1 : ℕ) : ℝ) :=
                  div_le_div_of_nonneg_right hlogU₂_le (by linarith)
              _ ≤ Real.log (N : ℝ) / 3 :=
                  div_le_div_of_nonneg_left (by linarith [Real.exp_pos 2]) (by norm_num) hlogY
          have hlog_div : Real.log (Real.log (U₂ : ℝ) / Real.log ((Y + 1 : ℕ) : ℝ)) ≤
              Real.log (Real.log (N : ℝ)) - Real.log 3 := by
            have h1 := Real.log_le_log (div_pos hlogU₂_pos (by linarith)) hdiv_le
            have hlogN_ne : Real.log (N : ℝ) ≠ 0 := by linarith [Real.exp_pos 2]
            have hdiv_eq : Real.log (Real.log (N : ℝ) / 3) = Real.log (Real.log (N : ℝ)) - Real.log 3 :=
              Real.log_div hlogN_ne (by norm_num)
            linarith
          have hlog3 : 1 ≤ Real.log 3 := by
            have h1 : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
            have h2 := Real.log_le_log (Real.exp_pos 1) h1
            rwa [Real.log_exp] at h2
          have hinv_le : 1 / Real.log ((Y + 1 : ℕ) : ℝ) ≤ 1 / 3 :=
            one_div_le_one_div_of_le (by norm_num) hlogY
          linarith
  calc ∑ p ∈ multiBrunSet Y z₁ z₀ 0, g p
      ≤ ∑ p ∈ multiBrunSet Y z₁ z₀ 0, 4 / (p : ℝ) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have ⟨hIco, hpr⟩ := Finset.mem_filter.mp hp
        have hp_ge : Y + 1 ≤ p := (Finset.mem_Ico.mp hIco).1
        exact hg4 p hpr (by omega)
    _ = 4 * ∑ p ∈ multiBrunSet Y z₁ z₀ 0, (1 : ℝ) / (p : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
    _ ≤ 4 * (8 * Real.log (Real.log (N : ℝ))) := mul_le_mul_of_nonneg_left hsum_inv (by norm_num)
    _ = 32 * Real.log (Real.log (N : ℝ)) := by ring


end

end HeathBrown2001
