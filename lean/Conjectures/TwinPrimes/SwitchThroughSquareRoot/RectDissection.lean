import Mathlib
import Conjectures.TwinPrimes.SwitchThroughSquareRoot.Common

open Finset BigOperators

namespace SwitchSqrt

/-- Uniform subdivision grid points on (a, b] into m subintervals. -/
def subdivGrid (a b m i : ℕ) : ℕ :=
  a + ((b - a) * i) / m

lemma subdivGrid_zero (a b m : ℕ) : subdivGrid a b m 0 = a := by
  simp [subdivGrid]

lemma subdivGrid_self {a b m : ℕ} (hm : 1 ≤ m) (hab : a ≤ b) :
    subdivGrid a b m m = b := by
  unfold subdivGrid
  rw [Nat.mul_div_cancel _ (by omega)]
  omega

lemma subdivGrid_mono (a b m : ℕ) : Monotone (subdivGrid a b m) := by
  intro i j hij
  unfold subdivGrid
  exact Nat.add_le_add_left (Nat.div_le_div_right (Nat.mul_le_mul_left _ hij)) a

lemma subdivGrid_step_ge {a b m : ℕ} (hm : 1 ≤ m) (i : ℕ) :
    (b - a) / m ≤ subdivGrid a b m (i + 1) - subdivGrid a b m i := by
  unfold subdivGrid
  set w := b - a
  have hmul : w * (i + 1) = w * i + w := by ring
  have h1 := Nat.div_add_mod (w * i) m
  have h2 := Nat.div_add_mod w m
  have h3 : m * (w * i / m + w / m) ≤ w * (i + 1) := by
    rw [hmul, mul_add]; omega
  have h4 : w * i / m + w / m ≤ w * (i + 1) / m :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact h3)
  omega

lemma subdivGrid_step_le {a b m : ℕ} (hm : 1 ≤ m) (i : ℕ) :
    subdivGrid a b m (i + 1) - subdivGrid a b m i ≤ (b - a) / m + 1 := by
  unfold subdivGrid
  set w := b - a
  have hmul : w * (i + 1) = w * i + w := by ring
  have h1 := Nat.div_add_mod (w * i) m
  have h2 := Nat.div_add_mod w m
  have hm1 := Nat.mod_lt (w * i) (by omega : 0 < m)
  have hm2 := Nat.mod_lt w (by omega : 0 < m)
  have h3 : w * (i + 1) < (w * i / m + w / m + 2) * m := by
    have hexp : (w * i / m + w / m + 2) * m = m * (w * i / m) + m * (w / m) + m + m := by ring
    rw [hmul, hexp]; omega
  have h4 : w * (i + 1) / m ≤ w / m + 1 + w * i / m := by
    have hlt : w * (i + 1) / m < w * i / m + w / m + 2 :=
      (Nat.div_lt_iff_lt_mul (by omega)).mpr h3
    have hle : w * (i + 1) / m ≤ w * i / m + w / m + 1 := Nat.le_of_lt_succ hlt
    exact hle.trans_eq (by ring)
  rw [Nat.add_sub_add_left]
  exact Nat.sub_le_of_le_add h4

lemma Ioc_eq_biUnion_subdivGrid {a b m : ℕ} (hm : 1 ≤ m) (hab : a ≤ b) :
    Finset.Ioc a b =
      (Finset.range m).biUnion (fun i => Finset.Ioc (subdivGrid a b m i) (subdivGrid a b m (i + 1))) := by
  ext x
  simp only [Finset.mem_Ioc, Finset.mem_biUnion, Finset.mem_range]
  constructor
  · rintro ⟨hlo, hhi⟩
    have hex : ∃ i < m, x ≤ subdivGrid a b m (i + 1) :=
      ⟨m - 1, by omega, by rwa [show m - 1 + 1 = m by omega, subdivGrid_self hm hab]⟩
    classical
    refine ⟨Nat.find hex, (Nat.find_spec hex).1, ?_, (Nat.find_spec hex).2⟩
    cases hfind : Nat.find hex with
    | zero => simpa [subdivGrid_zero] using hlo
    | succ k =>
      have hmin := Nat.find_min hex (show k < Nat.find hex by omega)
      push Not at hmin
      exact hmin (by have := (Nat.find_spec hex).1; omega)
  · rintro ⟨i, hi, h1, h2⟩
    have hge : a ≤ subdivGrid a b m i :=
      (subdivGrid_zero a b m).symm.trans_le (subdivGrid_mono a b m (Nat.zero_le i))
    have hle : subdivGrid a b m (i + 1) ≤ b :=
      (subdivGrid_mono a b m (by omega)).trans_eq (subdivGrid_self hm hab)
    exact ⟨lt_of_le_of_lt hge h1, le_trans h2 hle⟩

lemma pairwiseDisjoint_subdivGrid (a b m : ℕ) :
    ((Finset.range m : Set ℕ)).PairwiseDisjoint
      (fun i => Finset.Ioc (subdivGrid a b m i) (subdivGrid a b m (i + 1))) := by
  intro i _ j _ hne
  change Disjoint (Finset.Ioc (subdivGrid a b m i) (subdivGrid a b m (i + 1)))
    (Finset.Ioc (subdivGrid a b m j) (subdivGrid a b m (j + 1)))
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  have h1 := Finset.mem_Ioc.mp hx1
  have h2 := Finset.mem_Ioc.mp hx2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := subdivGrid_mono a b m (show i + 1 ≤ j by omega)
    omega
  · have := subdivGrid_mono a b m (show j + 1 ≤ i by omega)
    omega

/-- Exact lower endpoint of v.1 in Bset X: ceil(X^(47/100)). -/
noncomputable def rMin (X : ℕ) : ℕ :=
  Nat.ceil ((X : ℝ) ^ (47 / 100 : ℝ))

/-- Exact upper endpoint of v.1 in Bset X: floor(X^(49/100)). -/
noncomputable def rMax (X : ℕ) : ℕ :=
  Nat.floor ((X : ℝ) ^ (49 / 100 : ℝ))

lemma rMin_le_iff (X r : ℕ) : rMin X ≤ r ↔ X ^ 47 ≤ r ^ 100 := by
  unfold rMin
  rw [Nat.ceil_le]
  have hpow : ((X : ℝ) ^ (47 / 100 : ℝ)) ^ (100 : ℕ) = (X : ℝ) ^ (47 : ℕ) := by
    rw [← Real.rpow_natCast ((X : ℝ) ^ (47 / 100 : ℝ)) 100,
      ← Real.rpow_mul (Nat.cast_nonneg X)]
    norm_num
  have hiff : (X : ℝ) ^ (47 / 100 : ℝ) ≤ (r : ℝ) ↔
      ((X : ℝ) ^ (47 / 100 : ℝ)) ^ (100 : ℕ) ≤ (r : ℝ) ^ (100 : ℕ) :=
    (pow_le_pow_iff_left₀ (by positivity) (Nat.cast_nonneg r) (by norm_num)).symm
  rw [hiff, hpow]
  exact_mod_cast Iff.rfl

lemma le_rMax_iff (X r : ℕ) : r ≤ rMax X ↔ r ^ 100 ≤ X ^ 49 := by
  unfold rMax
  rw [Nat.le_floor_iff (by positivity)]
  have hpow : ((X : ℝ) ^ (49 / 100 : ℝ)) ^ (100 : ℕ) = (X : ℝ) ^ (49 : ℕ) := by
    rw [← Real.rpow_natCast ((X : ℝ) ^ (49 / 100 : ℝ)) 100,
      ← Real.rpow_mul (Nat.cast_nonneg X)]
    norm_num
  have hiff : (r : ℝ) ≤ (X : ℝ) ^ (49 / 100 : ℝ) ↔
      (r : ℝ) ^ (100 : ℕ) ≤ ((X : ℝ) ^ (49 / 100 : ℝ)) ^ (100 : ℕ) :=
    (pow_le_pow_iff_left₀ (Nat.cast_nonneg r) (by positivity) (by norm_num)).symm
  rw [hiff, hpow]
  exact_mod_cast Iff.rfl

/-- Elementary natural-number inequality (a / k) * b <= (a * b) / k. -/
private lemma div_mul_le_mul_div (a b k : ℕ) (hk : 1 ≤ k) :
    (a / k) * b ≤ (a * b) / k := by
  refine (Nat.le_div_iff_mul_le (by omega)).mpr ?_
  calc (a / k) * b * k = ((a / k) * k) * b := by ring
    _ ≤ a * b := Nat.mul_le_mul_right b (Nat.div_mul_le_self a k)

/-- Exact disjoint partition of Ioc (rMin X - 1) (rMax X) into at most 10 * K * (log_2 X + 1)
intervals (R1, R2] with R1 / (12 * K) <= R2 - R1 <= 2 * R1 / K. -/
lemma dyadic_R_partition (R_min R_max K : ℕ)
    (hK : 8 ≤ K) (hRmin_ge : 8 * K ≤ R_min) (hRmax_ge : 4 * R_min ≤ R_max) :
    ∃ Rints : Finset (ℕ × ℕ),
      Rints.card ≤ 10 * K * (Nat.log 2 R_max + 1) ∧
      (Finset.Ioc (R_min - 1) R_max = Rints.biUnion (fun p => Finset.Ioc p.1 p.2)) ∧
      ((Rints : Set (ℕ × ℕ)).PairwiseDisjoint (fun p => Finset.Ioc p.1 p.2)) ∧
      (∀ p ∈ Rints, R_min - 1 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ R_max ∧
        p.1 / (12 * K) ≤ p.2 - p.1 ∧ p.2 - p.1 ≤ 2 * p.1 / K ∧ 2 * (p.2 - p.1) ≤ p.1) := by
  classical
  set a₀ := R_min - 1
  have ha0_ge : 4 * K ≤ a₀ := by dsimp only [a₀]; omega
  have ha0_pos : 1 ≤ a₀ := by omega
  set J := Nat.log 2 (R_max / a₀)
  have hq_ge4 : 4 ≤ R_max / a₀ :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by dsimp only [a₀]; omega)
  have hJ_ge2 : 2 ≤ J := by
    have h4 : 2 ^ 2 ≤ R_max / a₀ := by omega
    exact (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr h4
  have hJ_le : J ≤ Nat.log 2 R_max := Nat.log_mono_right (Nat.div_le_self R_max a₀)
  let lo (j : ℕ) : ℕ := 2 ^ j * a₀
  let hi (j : ℕ) : ℕ := if j + 1 = J then R_max else 2 ^ (j + 1) * a₀
  have hpowJ_le : 2 ^ J * a₀ ≤ R_max := by
    have h1 : 2 ^ J ≤ R_max / a₀ := Nat.pow_log_le_self 2 (by omega)
    exact (Nat.le_div_iff_mul_le (by omega)).mp h1
  have hRmax_lt : R_max < 2 ^ (J + 1) * a₀ := by
    have h1 : R_max / a₀ < 2 ^ (J + 1) := Nat.lt_pow_succ_log_self (by norm_num) (R_max / a₀)
    exact (Nat.div_lt_iff_lt_mul (by omega)).mp h1
  have hblock_bounds : ∀ j < J, a₀ ≤ lo j ∧ lo j ≤ hi j - lo j ∧ hi j - lo j ≤ 3 * lo j ∧ hi j ≤ R_max := by
    intro j hj
    have h2j : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by norm_num)
    have hlo_ge : a₀ ≤ lo j := Nat.le_mul_of_pos_left a₀ h2j
    dsimp only [hi]
    split_ifs with hlast
    · have h2J : 2 ^ J = 2 * 2 ^ j := by rw [← hlast, pow_succ, mul_comm]
      have h4J : 2 ^ (J + 1) = 4 * 2 ^ j := by rw [pow_succ, h2J]; ring
      have hlo2 : 2 * lo j ≤ R_max := by dsimp only [lo]; rw [← mul_assoc, ← h2J]; exact hpowJ_le
      have hlo4 : R_max < 4 * lo j := by dsimp only [lo]; rw [← mul_assoc, ← h4J]; exact hRmax_lt
      exact ⟨hlo_ge, by omega, by omega, le_rfl⟩
    · have hpow_succ : 2 ^ (j + 1) * a₀ = 2 * lo j := by dsimp only [lo]; rw [pow_succ]; ring
      have hj1 : j + 1 ≤ J := by omega
      have hle_R : 2 ^ (j + 1) * a₀ ≤ R_max :=
        (Nat.mul_le_mul_right a₀ (Nat.pow_le_pow_right (by norm_num) hj1)).trans hpowJ_le
      rw [hpow_succ] at hle_R
      rw [hpow_succ]
      exact ⟨hlo_ge, by omega, by omega, hle_R⟩
  -- Macro dyadic cover and disjointness.
  have hmacro_cov : Finset.Ioc a₀ R_max = (Finset.range J).biUnion (fun j => Finset.Ioc (lo j) (hi j)) := by
    ext r
    simp only [Finset.mem_Ioc, Finset.mem_biUnion, Finset.mem_range]
    constructor
    · rintro ⟨hlo_r, hhi_r⟩
      have hex : ∃ j < J, r ≤ hi j := ⟨J - 1, by omega, by
        dsimp only [hi]; rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))]; exact hhi_r⟩
      refine ⟨Nat.find hex, (Nat.find_spec hex).1, ?_, (Nat.find_spec hex).2⟩
      cases hfind : Nat.find hex with
      | zero => simpa [lo] using hlo_r
      | succ k =>
        have hmin := Nat.find_min hex (show k < Nat.find hex by omega)
        push Not at hmin
        have hnot : hi k < r := hmin (by have := (Nat.find_spec hex).1; omega)
        have hne : k + 1 ≠ J := by have := (Nat.find_spec hex).1; omega
        dsimp only [hi] at hnot
        rw [ite_eq_right_of_eq_false _ _ (eq_false hne)] at hnot
        exact hnot
    · rintro ⟨j, hj, h1, h2⟩
      have hb := hblock_bounds j hj
      exact ⟨lt_of_le_of_lt hb.1 h1, le_trans h2 hb.2.2.2⟩
  have hmacro_pd : ((Finset.range J : Set ℕ)).PairwiseDisjoint (fun j => Finset.Ioc (lo j) (hi j)) := by
    intro j₁ hj₁ j₂ hj₂ hne
    change Disjoint (Finset.Ioc (lo j₁) (hi j₁)) (Finset.Ioc (lo j₂) (hi j₂))
    rw [Finset.disjoint_left]; intro r hr1 hr2
    have h1 := Finset.mem_Ioc.mp hr1
    have h2 := Finset.mem_Ioc.mp hr2
    have hj1lt : j₁ < J := Finset.mem_range.mp hj₁
    have hj2lt : j₂ < J := Finset.mem_range.mp hj₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hne1 : j₁ + 1 ≠ J := by omega
      have hhi1 : hi j₁ = 2 ^ (j₁ + 1) * a₀ := by dsimp only [hi]; rw [ite_eq_right_of_eq_false _ _ (eq_false hne1)]
      have hle : 2 ^ (j₁ + 1) * a₀ ≤ lo j₂ :=
        Nat.mul_le_mul_right a₀ (Nat.pow_le_pow_right (by norm_num) (by omega))
      rw [hhi1] at h1; omega
    · have hne2 : j₂ + 1 ≠ J := by omega
      have hhi2 : hi j₂ = 2 ^ (j₂ + 1) * a₀ := by dsimp only [hi]; rw [ite_eq_right_of_eq_false _ _ (eq_false hne2)]
      have hle : 2 ^ (j₂ + 1) * a₀ ≤ lo j₁ :=
        Nat.mul_le_mul_right a₀ (Nat.pow_le_pow_right (by norm_num) (by omega))
      rw [hhi2] at h2; omega
  -- Subdivide each dyadic block j into m j subintervals.
  let s (j : ℕ) : ℕ := lo j / (2 * K)
  let m (j : ℕ) : ℕ := (hi j - lo j) / s j
  have hs_props : ∀ j < J, 2 ≤ s j ∧ lo j ≤ 3 * K * s j ∧ 2 * K * s j ≤ lo j := by
    intro j hj
    have hlo4 : 4 * K ≤ lo j := le_trans ha0_ge (hblock_bounds j hj).1
    have hs2 : 2 ≤ s j := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have hmul_le : 2 * K * s j ≤ lo j := Nat.mul_div_le (lo j) (2 * K)
    have hdm : 2 * K * s j + lo j % (2 * K) = lo j := Nat.div_add_mod (lo j) (2 * K)
    have hmod := Nat.mod_lt (lo j) (by omega : 0 < 2 * K)
    have hlo3 : lo j ≤ 3 * K * s j := by
      have hks : 2 * K ≤ K * s j := by nlinarith
      have hexp : 3 * K * s j = 2 * K * s j + K * s j := by ring
      omega
    exact ⟨hs2, hlo3, hmul_le⟩
  have hm_props : ∀ j < J, 1 ≤ m j ∧ m j ≤ 9 * K ∧
      s j ≤ (hi j - lo j) / m j ∧ (hi j - lo j) / m j ≤ 2 * s j := by
    intro j hj
    obtain ⟨_, hge_lo, hle_3lo, _⟩ := hblock_bounds j hj
    obtain ⟨hs2, hlo3, hmul_le⟩ := hs_props j hj
    have hs_le : s j ≤ hi j - lo j := le_trans (Nat.div_le_self _ _) hge_lo
    have hm1 : 1 ≤ m j := Nat.div_pos hs_le (by omega)
    have hm9 : m j ≤ 9 * K := by
      have h3 : hi j - lo j ≤ 9 * K * s j := by
        calc hi j - lo j ≤ 3 * lo j := hle_3lo
          _ ≤ 3 * (3 * K * s j) := Nat.mul_le_mul_left 3 hlo3
          _ = 9 * K * s j := by ring
      have h4 : m j * s j ≤ 9 * K * s j := (Nat.div_mul_le_self _ _).trans h3
      exact Nat.le_of_mul_le_mul_right h4 (by omega)
    have hdm : s j * m j + (hi j - lo j) % s j = hi j - lo j := Nat.div_add_mod (hi j - lo j) (s j)
    have hmod := Nat.mod_lt (hi j - lo j) (by omega : 0 < s j)
    have hq_ge : s j ≤ (hi j - lo j) / m j := by
      refine (Nat.le_div_iff_mul_le (by omega)).mpr ?_
      exact Nat.mul_div_le (hi j - lo j) (s j)
    have hq_le : (hi j - lo j) / m j ≤ 2 * s j := by
      have hlt : hi j - lo j < (2 * s j + 1) * m j := by
        have h1 : hi j - lo j < s j * m j + s j := by omega
        have h2 : s j ≤ s j * m j := Nat.le_mul_of_pos_right _ (by omega)
        have hexp : (2 * s j + 1) * m j = s j * m j + s j * m j + m j := by ring
        omega
      have hdiv_lt : (hi j - lo j) / m j < 2 * s j + 1 :=
        (Nat.div_lt_iff_lt_mul (by omega)).mpr hlt
      omega
    exact ⟨hm1, hm9, hq_ge, hq_le⟩
  let subPair (j i : ℕ) : ℕ × ℕ := (subdivGrid (lo j) (hi j) (m j) i, subdivGrid (lo j) (hi j) (m j) (i + 1))
  let Rints : Finset (ℕ × ℕ) :=
    (Finset.range J).biUnion (fun j => (Finset.range (m j)).image (fun i => subPair j i))
  refine ⟨Rints, ?_, ?_, ?_, ?_⟩
  · -- Card bound <= 10 * K * (log_2 R_max + 1)
    calc Rints.card
        ≤ ∑ j ∈ Finset.range J, ((Finset.range (m j)).image (fun i => subPair j i)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ j ∈ Finset.range J, (9 * K) := by
          apply Finset.sum_le_sum; intro j hj
          have hjlt : j < J := Finset.mem_range.mp hj
          exact Finset.card_image_le.trans (by rw [Finset.card_range]; exact (hm_props j hjlt).2.1)
      _ = J * (9 * K) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ ≤ (Nat.log 2 R_max + 1) * (10 * K) := Nat.mul_le_mul (by omega) (by omega)
      _ = 10 * K * (Nat.log 2 R_max + 1) := by ring
  · -- Exact cover
    rw [hmacro_cov]
    ext r
    simp only [Rints, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨j, hj, hr⟩
      have hm1 := (hm_props j hj).1
      have hle : lo j ≤ hi j := by have := (hblock_bounds j hj).2.1; omega
      rw [Ioc_eq_biUnion_subdivGrid hm1 hle, Finset.mem_biUnion] at hr
      obtain ⟨i, hi_mem, hri⟩ := hr
      exact ⟨subPair j i, ⟨j, hj, i, Finset.mem_range.mp hi_mem, rfl⟩, hri⟩
    · rintro ⟨p, ⟨j, hj, i, hi_lt, rfl⟩, hrp⟩
      have hm1 := (hm_props j hj).1
      have hle : lo j ≤ hi j := by have := (hblock_bounds j hj).2.1; omega
      refine ⟨j, hj, ?_⟩
      rw [Ioc_eq_biUnion_subdivGrid hm1 hle, Finset.mem_biUnion]
      exact ⟨i, Finset.mem_range.mpr hi_lt, hrp⟩
  · -- Pairwise disjointness
    intro p₁ hp₁ p₂ hp₂ hne
    change Disjoint (Finset.Ioc p₁.1 p₁.2) (Finset.Ioc p₂.1 p₂.2)
    obtain ⟨j₁, hj₁, hp1'⟩ := Finset.mem_biUnion.mp hp₁
    obtain ⟨i₁, hi₁, rfl⟩ := Finset.mem_image.mp hp1'
    obtain ⟨j₂, hj₂, hp2'⟩ := Finset.mem_biUnion.mp hp₂
    obtain ⟨i₂, hi₂, rfl⟩ := Finset.mem_image.mp hp2'
    by_cases hj : j₁ = j₂
    · subst hj
      have hi_ne : i₁ ≠ i₂ := fun h => hne (by subst h; rfl)
      exact pairwiseDisjoint_subdivGrid (lo j₁) (hi j₁) (m j₁) hi₁ hi₂ hi_ne
    · have hsub1 : Finset.Ioc (subPair j₁ i₁).1 (subPair j₁ i₁).2 ⊆ Finset.Ioc (lo j₁) (hi j₁) := by
        intro r hr
        have hjlt := Finset.mem_range.mp hj₁
        rw [Ioc_eq_biUnion_subdivGrid (hm_props j₁ hjlt).1 (by have := (hblock_bounds j₁ hjlt).2.1; omega)]
        exact Finset.mem_biUnion.mpr ⟨i₁, hi₁, hr⟩
      have hsub2 : Finset.Ioc (subPair j₂ i₂).1 (subPair j₂ i₂).2 ⊆ Finset.Ioc (lo j₂) (hi j₂) := by
        intro r hr
        have hjlt := Finset.mem_range.mp hj₂
        rw [Ioc_eq_biUnion_subdivGrid (hm_props j₂ hjlt).1 (by have := (hblock_bounds j₂ hjlt).2.1; omega)]
        exact Finset.mem_biUnion.mpr ⟨i₂, hi₂, hr⟩
      exact (hmacro_pd hj₁ hj₂ hj).mono hsub1 hsub2
  · -- Interval properties
    intro p hp
    obtain ⟨j, hj_mem, hp'⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨i, hi_mem, rfl⟩ := Finset.mem_image.mp hp'
    have hj : j < J := Finset.mem_range.mp hj_mem
    have hi_lt : i < m j := Finset.mem_range.mp hi_mem
    obtain ⟨hlo_a0, hge_lo, hle_3lo, hhi_R⟩ := hblock_bounds j hj
    obtain ⟨hs2, hlo3, hmul_le⟩ := hs_props j hj
    obtain ⟨hm1, _, hq_ge, hq_le⟩ := hm_props j hj
    have hle_lh : lo j ≤ hi j := by omega
    have hp1_ge : lo j ≤ (subPair j i).1 :=
      (subdivGrid_zero (lo j) (hi j) (m j)).symm.trans_le (subdivGrid_mono _ _ _ (Nat.zero_le i))
    have hp2_le : (subPair j i).2 ≤ hi j :=
      (subdivGrid_mono _ _ _ (by omega)).trans_eq (subdivGrid_self hm1 hle_lh)
    have hstep_ge : s j ≤ (subPair j i).2 - (subPair j i).1 :=
      hq_ge.trans (subdivGrid_step_ge hm1 i)
    have hstep_le : (subPair j i).2 - (subPair j i).1 ≤ 2 * s j + 1 :=
      (subdivGrid_step_le hm1 i).trans (by omega)
    have hp1_le_4lo : (subPair j i).1 ≤ 4 * lo j := by
      have : (subPair j i).1 ≤ (subPair j i).2 := subdivGrid_mono _ _ _ (by omega)
      omega
    have hdiv12 : (subPair j i).1 / (12 * K) ≤ s j := by
      have h12 : (subPair j i).1 ≤ 12 * K * s j := by
        calc (subPair j i).1 ≤ 4 * lo j := hp1_le_4lo
          _ ≤ 4 * (3 * K * s j) := Nat.mul_le_mul_left 4 hlo3
          _ = 12 * K * s j := by ring
      have h12' : (subPair j i).1 / (12 * K) * (12 * K) ≤ s j * (12 * K) :=
        (Nat.div_mul_le_self _ _).trans (by rw [mul_comm]; exact h12)
      exact Nat.le_of_mul_le_mul_right h12' (by omega)
    have hdiv2K : 2 * s j + 1 ≤ 2 * (subPair j i).1 / K := by
      have h1 : (2 * s j + 1) * K ≤ 2 * (subPair j i).1 := by
        have hK_le_lo : K ≤ lo j := by omega
        calc (2 * s j + 1) * K = 2 * K * s j + K := by ring
          _ ≤ lo j + lo j := add_le_add hmul_le hK_le_lo
          _ = 2 * lo j := by ring
          _ ≤ 2 * (subPair j i).1 := Nat.mul_le_mul_left 2 hp1_ge
      exact (Nat.le_div_iff_mul_le (by omega)).mpr h1
    have h2step : 2 * ((subPair j i).2 - (subPair j i).1) ≤ (subPair j i).1 := by
      have h21 : 2 * (2 * (subPair j i).1 / K) ≤ (subPair j i).1 := by
        have hK8 : 4 * (2 * (subPair j i).1 / K) ≤ (2 * (subPair j i).1 / K) * K :=
          calc 4 * (2 * (subPair j i).1 / K) ≤ (2 * (subPair j i).1 / K) * 8 := by omega
            _ ≤ (2 * (subPair j i).1 / K) * K := Nat.mul_le_mul_left _ hK
        have hK_mul : (2 * (subPair j i).1 / K) * K ≤ 2 * (subPair j i).1 :=
          Nat.div_mul_le_self _ _
        omega
      omega
    exact ⟨le_trans hlo_a0 hp1_ge, by omega, le_trans hp2_le hhi_R,
      le_trans hdiv12 hstep_ge, le_trans hstep_le hdiv2K, h2step⟩

/-- Full geometric rectangle + boundary-strip dissection of Bset X. -/
theorem bset_dyadic_rect_dissection (X K : ℕ)
    (hX : 64 ≤ X) (hK : 8 ≤ K)
    (hRmin_ge : 8 * K ≤ rMin X) (hRmax_ge : 4 * rMin X ≤ rMax X)
    (hRmax_sq : 4 * rMax X * rMax X < X)
    (h64Rmax : 64 * rMax X ≤ X)
    (hstrip_gap : X / 2 + 4 * X / K < X - 4 * X / K)
    (hX_div_lo : 4 ≤ X / 2) :
    ∃ Rects : Finset ((ℕ × ℕ) × (ℕ × ℕ)),
      Rects.card ≤ 40 * K * (Nat.log 2 X + 1) ∧
      (∀ rect ∈ Rects,
        rMin X - 1 ≤ rect.1.1 ∧ rect.1.1 < rect.1.2 ∧ rect.1.2 ≤ rMax X ∧
        rect.1.1 / (12 * K) ≤ rect.1.2 - rect.1.1 ∧
        rect.1.2 - rect.1.1 ≤ 2 * rect.1.1 / K ∧
        2 * (rect.1.2 - rect.1.1) ≤ rect.1.1 ∧
        X / (2 * rect.1.1) ≤ rect.2.1 ∧ rect.2.1 < rect.2.2 ∧ rect.2.2 ≤ X / rect.1.2 ∧
        rect.2.2 < 2 * rect.2.1) ∧
      ∑ d ∈ (Finset.Icc 1 X).filter (fun d => Odd d ∧ Squarefree d ∧ d ^ 2 ≤ X), |disc (Bset X) d| ≤
        (∑ rect ∈ Rects,
          ∑ d ∈ (Finset.Icc 1 X).filter (fun d => Odd d ∧ Squarefree d ∧ d ^ 2 ≤ X),
            |disc (primeRect (Finset.Ioc rect.1.1 rect.1.2) (Finset.Ioc rect.2.1 rect.2.2)) d|) +
        200 * ((X : ℝ) / (K : ℝ) + 1) * (Real.log (X : ℝ) + 1) ^ 2 + 4 * Real.sqrt (X : ℝ) := by
  classical
  obtain ⟨Rints, hRcard, hRcov, hRpd, hRprops⟩ := dyadic_R_partition (rMin X) (rMax X) K hK hRmin_ge hRmax_ge
  have hRmax_le_X : rMax X ≤ X := by
    have : 1 ≤ rMax X := by omega
    nlinarith
  let qLo (p : ℕ × ℕ) : ℕ := X / (2 * p.1)
  let qHi (p : ℕ × ℕ) : ℕ := X / p.2
  let qSub (p : ℕ × ℕ) (l : ℕ) : ℕ × ℕ :=
    (subdivGrid (qLo p) (qHi p) 4 l, subdivGrid (qLo p) (qHi p) 4 (l + 1))
  let Rects : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
    Rints.biUnion (fun p => (Finset.range 4).image (fun l => (p, qSub p l)))
  have hq_bounds : ∀ p ∈ Rints, 8 ≤ qHi p - qLo p ∧ qHi p < 3 * qLo p ∧ rMax X < qLo p := by
    intro p hp
    obtain ⟨hlo, hlt, hhi, _, hlen_le, h2len⟩ := hRprops p hp
    have hp1_pos : 1 ≤ p.1 := by omega
    have hp2_pos : 1 ≤ p.2 := by omega
    have h4p2 : 4 * p.2 ≤ 5 * p.1 := by
      have : 2 * p.1 / K ≤ p.1 / 4 := by
        have h1 : (2 * p.1 / K) * K ≤ 2 * p.1 := Nat.div_mul_le_self _ _
        have h2 : 8 * (2 * p.1 / K) ≤ 2 * p.1 := by
          calc 8 * (2 * p.1 / K) = (2 * p.1 / K) * 8 := by ring
            _ ≤ (2 * p.1 / K) * K := Nat.mul_le_mul_left _ hK
            _ ≤ 2 * p.1 := h1
        exact (Nat.le_div_iff_mul_le (by norm_num)).mpr (by omega)
      omega
    have hqlo_gt : rMax X < qLo p := by
      dsimp only [qLo]
      have h1 : (rMax X + 1) * (2 * p.1) ≤ X := by
        have h2 : (rMax X + 1) * (2 * p.1) ≤ 4 * rMax X * rMax X := by
          have ha : rMax X + 1 ≤ 2 * rMax X := by omega
          have hb : 2 * p.1 ≤ 2 * rMax X := by omega
          calc (rMax X + 1) * (2 * p.1) ≤ (2 * rMax X) * (2 * rMax X) := Nat.mul_le_mul ha hb
            _ = 4 * rMax X * rMax X := by ring
        omega
      have hdiv : rMax X + 1 ≤ X / (2 * p.1) := (Nat.le_div_iff_mul_le (by omega)).mpr h1
      omega
    have hgap : 8 ≤ qHi p - qLo p := by
      have h1 : 4 * X ≤ 5 * p.1 * (qHi p + 1) := by
        have hlt_x : X < p.2 * (qHi p + 1) := Nat.lt_mul_div_succ X (by omega)
        calc 4 * X ≤ 4 * (p.2 * (qHi p + 1)) := Nat.mul_le_mul_left 4 hlt_x.le
          _ = (4 * p.2) * (qHi p + 1) := by ring
          _ ≤ (5 * p.1) * (qHi p + 1) := Nat.mul_le_mul_right _ h4p2
      have h2 : 2 * p.1 * qLo p ≤ X := Nat.mul_div_le X (2 * p.1)
      have h3 : 5 * p.1 * (qLo p + 9) ≤ 4 * X := by
        have h4 : 5 * p.1 * qLo p ≤ 5 * (X / 2) := by
          have hhalf : p.1 * qLo p ≤ X / 2 := by
            have : 2 * (p.1 * qLo p) ≤ X := by rw [← mul_assoc]; exact h2
            omega
          calc 5 * p.1 * qLo p = 5 * (p.1 * qLo p) := by ring
            _ ≤ 5 * (X / 2) := Nat.mul_le_mul_left 5 hhalf
        have h5 : 45 * p.1 ≤ 45 * rMax X := Nat.mul_le_mul_left 45 (by omega)
        have h6 : 45 * rMax X ≤ X := by omega
        have hexp : 5 * p.1 * (qLo p + 9) = 5 * p.1 * qLo p + 45 * p.1 := by ring
        omega
      have h4 : 5 * p.1 * (qLo p + 9) ≤ 5 * p.1 * (qHi p + 1) := le_trans h3 h1
      have h5 : qLo p + 9 ≤ qHi p + 1 := Nat.le_of_mul_le_mul_left h4 (by omega)
      omega
    have hqhi_lt : qHi p < 3 * qLo p := by
      have h1 : p.1 * qHi p ≤ X := (Nat.mul_le_mul_right _ hlt.le).trans (Nat.mul_div_le X p.2)
      have h2 : X < 2 * p.1 * (qLo p + 1) := Nat.lt_mul_div_succ X (by omega)
      have h3 : p.1 * qHi p < p.1 * (2 * qLo p + 2) := by
        calc p.1 * qHi p ≤ X := h1
          _ < 2 * p.1 * (qLo p + 1) := h2
          _ = p.1 * (2 * qLo p + 2) := by ring
      have h4 : qHi p < 2 * qLo p + 2 := Nat.lt_of_mul_lt_mul_left h3
      have h5 : 2 < qLo p := by omega
      omega
    exact ⟨hgap, hqhi_lt, hqlo_gt⟩
  -- Rectangle properties.
  have hRect_props : ∀ rect ∈ Rects,
      rMin X - 1 ≤ rect.1.1 ∧ rect.1.1 < rect.1.2 ∧ rect.1.2 ≤ rMax X ∧
      rect.1.1 / (12 * K) ≤ rect.1.2 - rect.1.1 ∧
      rect.1.2 - rect.1.1 ≤ 2 * rect.1.1 / K ∧
      2 * (rect.1.2 - rect.1.1) ≤ rect.1.1 ∧
      X / (2 * rect.1.1) ≤ rect.2.1 ∧ rect.2.1 < rect.2.2 ∧ rect.2.2 ≤ X / rect.1.2 ∧
      rect.2.2 < 2 * rect.2.1 := by
    intro rect hrect
    obtain ⟨p, hp, hr'⟩ := Finset.mem_biUnion.mp hrect
    obtain ⟨l, hl_mem, rfl⟩ := Finset.mem_image.mp hr'
    have hl : l < 4 := Finset.mem_range.mp hl_mem
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hRprops p hp
    obtain ⟨hgap, hqhi_lt, hqlo_gt⟩ := hq_bounds p hp
    have hqle : qLo p ≤ qHi p := by omega
    have hq1_ge : qLo p ≤ (qSub p l).1 :=
      (subdivGrid_zero (qLo p) (qHi p) 4).symm.trans_le (subdivGrid_mono _ _ _ (Nat.zero_le l))
    have hq2_le : (qSub p l).2 ≤ qHi p :=
      (subdivGrid_mono _ _ _ (by omega)).trans_eq (subdivGrid_self (by norm_num) hqle)
    have hstep_ge : 2 ≤ (qSub p l).2 - (qSub p l).1 :=
      (show 2 ≤ (qHi p - qLo p) / 4 by omega).trans (subdivGrid_step_ge (by norm_num) l)
    have hstep_le : (qSub p l).2 - (qSub p l).1 ≤ (qHi p - qLo p) / 4 + 1 :=
      subdivGrid_step_le (by norm_num) l
    have hq1_le_q2 : (qSub p l).1 ≤ (qSub p l).2 := subdivGrid_mono _ _ _ (by omega)
    have hq1_lt_q2 : (qSub p l).1 < (qSub p l).2 := by omega
    have hq2_lt2q1 : (qSub p l).2 < 2 * (qSub p l).1 := by omega
    exact ⟨h1, h2, h3, h4, h5, h6, hq1_ge, hq1_lt_q2, hq2_le, hq2_lt2q1⟩
  -- Define the disjoint prime-rectangle union inside Bset X.
  let Prect (rect : (ℕ × ℕ) × (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
    primeRect (Finset.Ioc rect.1.1 rect.1.2) (Finset.Ioc rect.2.1 rect.2.2)
  have hPrect_sub : ∀ rect ∈ Rects, Prect rect ⊆ Bset X := by
    intro rect hrect v hv
    obtain ⟨h1, h2, h3, _, _, _, hq1, _, hq2, _⟩ := hRect_props rect hrect
    obtain ⟨p, hp, hr'⟩ := Finset.mem_biUnion.mp hrect
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hr'
    dsimp only at h1 h2 h3 hq1 hq2
    obtain ⟨_, _, hqlo_gt⟩ := hq_bounds p hp
    unfold Prect primeRect at hv
    have hv1 := Finset.mem_filter.mp (Finset.mem_product.mp hv).1
    have hv2 := Finset.mem_filter.mp (Finset.mem_product.mp hv).2
    have hI1 := Finset.mem_Ioc.mp hv1.1
    have hI2 := Finset.mem_Ioc.mp hv2.1
    dsimp only at hI1 hI2
    have hv1_ge : rMin X ≤ v.1 := by omega
    have hv1_le : v.1 ≤ rMax X := le_trans hI1.2 h3
    have hv1_lt_v2 : v.1 < v.2 := lt_of_le_of_lt hv1_le (lt_of_lt_of_le hqlo_gt (le_trans hq1 hI2.1.le))
    have hmul_le : v.1 * v.2 ≤ X := by
      calc v.1 * v.2 ≤ p.2 * (X / p.2) := Nat.mul_le_mul hI1.2 (le_trans hI2.2 hq2)
        _ ≤ X := Nat.mul_div_le X p.2
    have hmul_gt : X < 2 * (v.1 * v.2) := by
      have hp1_pos : 0 < 2 * p.1 := by omega
      have hlt_x : X < (2 * p.1) * (X / (2 * p.1) + 1) := Nat.lt_mul_div_succ X hp1_pos
      have hv2_ge : X / (2 * p.1) + 1 ≤ v.2 := by omega
      calc X < (2 * p.1) * (X / (2 * p.1) + 1) := hlt_x
        _ ≤ (2 * v.1) * v.2 := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hI1.1.le) hv2_ge
        _ = 2 * (v.1 * v.2) := by ring
    unfold Bset
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      Finset.mem_Icc.mpr ⟨by omega, by
        have : v.2 ≤ v.1 * v.2 := Nat.le_mul_of_pos_left v.2 (by omega)
        omega⟩⟩,
      hv1.2, hv2.2, hv1_lt_v2, hmul_gt, hmul_le, (rMin_le_iff X v.1).mp hv1_ge, (le_rMax_iff X v.1).mp hv1_le⟩
  have hPrect_pd : ((Rects : Set ((ℕ × ℕ) × (ℕ × ℕ)))).PairwiseDisjoint Prect := by
    intro r₁ hr₁ r₂ hr₂ hne
    change Disjoint (Prect r₁) (Prect r₂)
    obtain ⟨p₁, hp₁, hr1'⟩ := Finset.mem_biUnion.mp hr₁
    obtain ⟨l₁, hl₁, rfl⟩ := Finset.mem_image.mp hr1'
    obtain ⟨p₂, hp₂, hr2'⟩ := Finset.mem_biUnion.mp hr₂
    obtain ⟨l₂, hl₂, rfl⟩ := Finset.mem_image.mp hr2'
    rw [Finset.disjoint_left]; intro v hv1 hv2
    unfold Prect primeRect at hv1 hv2
    have h1x := (Finset.mem_filter.mp (Finset.mem_product.mp hv1).1).1
    have h2x := (Finset.mem_filter.mp (Finset.mem_product.mp hv2).1).1
    have h1y := (Finset.mem_filter.mp (Finset.mem_product.mp hv1).2).1
    have h2y := (Finset.mem_filter.mp (Finset.mem_product.mp hv2).2).1
    by_cases hp : p₁ = p₂
    · subst hp
      have hl_ne : l₁ ≠ l₂ := fun h => hne (by subst h; rfl)
      exact Finset.disjoint_left.mp (pairwiseDisjoint_subdivGrid (qLo p₁) (qHi p₁) 4 hl₁ hl₂ hl_ne) h1y h2y
    · exact Finset.disjoint_left.mp (hRpd hp₁ hp₂ hp) h1x h2x
  -- Split Bset X = R_union \cup E_lo \cup E_hi (disjoint).
  let R_union : Finset (ℕ × ℕ) := Rects.biUnion Prect
  have hRunion_sub : R_union ⊆ Bset X := Finset.biUnion_subset.mpr hPrect_sub
  let E_rem : Finset (ℕ × ℕ) := Bset X \ R_union
  let E_lo : Finset (ℕ × ℕ) := E_rem.filter (fun v => v.1 * v.2 ≤ X / 2 + 4 * X / K)
  let E_hi : Finset (ℕ × ℕ) := E_rem.filter (fun v => X / 2 + 4 * X / K < v.1 * v.2)
  have hE_lo_prod : ∀ v ∈ E_lo, v.1 * v.2 ∈ Finset.Icc (X / 2) (X / 2 + 4 * X / K) := by
    intro v hv
    have hB := Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).1
    have hgt : X < 2 * (v.1 * v.2) := hB.2.2.2.2.1
    exact Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_filter.mp hv).2⟩
  have hE_hi_prod : ∀ v ∈ E_hi, v.1 * v.2 ∈ Finset.Icc (X - 4 * X / K) X := by
    intro v hv
    have hrem := (Finset.mem_filter.mp hv).1
    have hB_mem := (Finset.mem_sdiff.mp hrem).1
    have hnotR := (Finset.mem_sdiff.mp hrem).2
    have hgt_cut := (Finset.mem_filter.mp hv).2
    have hB := Finset.mem_filter.mp hB_mem
    have hv1_pr : v.1.Prime := hB.2.1
    have hv2_pr : v.2.Prime := hB.2.2.1
    have hmul_le : v.1 * v.2 ≤ X := hB.2.2.2.2.2.1
    have hv1_min : rMin X ≤ v.1 := (rMin_le_iff X v.1).mpr hB.2.2.2.2.2.2.1
    have hv1_max : v.1 ≤ rMax X := (le_rMax_iff X v.1).mpr hB.2.2.2.2.2.2.2
    have hv1_Ioc : v.1 ∈ Finset.Ioc (rMin X - 1) (rMax X) := Finset.mem_Ioc.mpr ⟨by omega, hv1_max⟩
    rw [hRcov, Finset.mem_biUnion] at hv1_Ioc
    obtain ⟨p, hp, hv1_p⟩ := hv1_Ioc
    obtain ⟨_, hp_lt, _, _, hlen_le, _⟩ := hRprops p hp
    have hp1_pos : 1 ≤ p.1 := by omega
    have hp2_pos : 1 ≤ p.2 := by omega
    have hv1_b := Finset.mem_Ioc.mp hv1_p
    -- v.2 cannot lie in Ioc (qLo p) (qHi p), otherwise v in R_union!
    have hv2_not : v.2 ∉ Finset.Ioc (qLo p) (qHi p) := by
      intro hv2_in
      have hqle : qLo p ≤ qHi p := by have := (hq_bounds p hp).1; omega
      rw [Ioc_eq_biUnion_subdivGrid (by norm_num : 1 ≤ 4) hqle, Finset.mem_biUnion] at hv2_in
      obtain ⟨l, hl, hv2_l⟩ := hv2_in
      apply hnotR
      refine Finset.mem_biUnion.mpr ⟨(p, qSub p l),
        Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_image.mpr ⟨l, hl, rfl⟩⟩, ?_⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hv1_p, hv1_pr⟩,
        Finset.mem_filter.mpr ⟨hv2_l, hv2_pr⟩⟩
    have hv2_gt_hi : qHi p < v.2 := by
      by_contra hle
      push Not at hle
      have hv2_le_lo : v.2 ≤ qLo p := by
        by_contra hgt; push Not at hgt
        exact hv2_not (Finset.mem_Ioc.mpr ⟨hgt, hle⟩)
      -- Then v.1 * v.2 <= X / 2 + 4 * X / K, contradicting hgt_cut!
      have h1 : p.1 * qLo p ≤ X / 2 := by
        have : 2 * (p.1 * qLo p) ≤ X := by rw [← mul_assoc]; exact Nat.mul_div_le X (2 * p.1)
        omega
      have h2 : (p.2 - p.1) * qLo p ≤ X / K := by
        calc (p.2 - p.1) * qLo p ≤ (2 * p.1 / K) * qLo p := Nat.mul_le_mul_right _ hlen_le
          _ ≤ ((2 * p.1) * qLo p) / K := div_mul_le_mul_div (2 * p.1) (qLo p) K (by omega)
          _ ≤ X / K := Nat.div_le_div_right (Nat.mul_div_le X (2 * p.1))
      have h3 : v.1 * v.2 ≤ p.2 * qLo p := Nat.mul_le_mul hv1_b.2 hv2_le_lo
      have h4 : p.2 * qLo p = p.1 * qLo p + (p.2 - p.1) * qLo p := by
        rw [← add_mul, Nat.add_sub_cancel' hp_lt.le]
      have h5 : X / K ≤ 4 * X / K := Nat.div_le_div_right (by omega)
      omega
    -- Since qHi p < v.2, p.2 * v.2 > X and (p.2 - p.1) * v.2 <= 2 * X / K <= 4 * X / K.
    have hgt_X : X < p.2 * v.2 := by
      dsimp only [qHi] at hv2_gt_hi
      exact lt_of_lt_of_le (Nat.lt_mul_div_succ X hp2_pos) (Nat.mul_le_mul_left p.2 (by omega))
    have hv2_le_div : v.2 ≤ X / p.1 :=
      (Nat.le_div_iff_mul_le hp1_pos).mpr (by rw [mul_comm]; exact (Nat.mul_le_mul_right v.2 hv1_b.1.le).trans hmul_le)
    have hdiff_le : (p.2 - p.1) * v.2 ≤ 4 * X / K := by
      calc (p.2 - p.1) * v.2 ≤ (2 * p.1 / K) * (X / p.1) := Nat.mul_le_mul hlen_le hv2_le_div
        _ ≤ ((2 * p.1) * (X / p.1)) / K := div_mul_le_mul_div (2 * p.1) (X / p.1) K (by omega)
        _ ≤ (2 * X) / K := Nat.div_le_div_right (by
            calc 2 * p.1 * (X / p.1) = 2 * (p.1 * (X / p.1)) := by ring
              _ ≤ 2 * X := Nat.mul_le_mul_left 2 (Nat.mul_div_le X p.1))
        _ ≤ 4 * X / K := Nat.div_le_div_right (by omega)
    have hsplit_p2 : p.2 * v.2 = p.1 * v.2 + (p.2 - p.1) * v.2 := by
      rw [← add_mul, Nat.add_sub_cancel' hp_lt.le]
    have hp1_le_v1 : p.1 * v.2 ≤ v.1 * v.2 := Nat.mul_le_mul_right v.2 hv1_b.1.le
    exact Finset.mem_Icc.mpr ⟨by omega, hmul_le⟩
  -- Combine discrepancies over Dall.
  let Dall := (Finset.Icc 1 X).filter (fun d => Odd d ∧ Squarefree d ∧ d ^ 2 ≤ X)
  have hBset_eq : Bset X = R_union ∪ (E_lo ∪ E_hi) := by
    ext v
    simp only [Finset.mem_union, E_lo, E_hi, E_rem, Finset.mem_filter, Finset.mem_sdiff]
    by_cases hR : v ∈ R_union
    · exact ⟨fun _ => Or.inl hR, fun _ => hRunion_sub hR⟩
    · constructor
      · intro hv
        by_cases hcut : v.1 * v.2 ≤ X / 2 + 4 * X / K
        · exact Or.inr (Or.inl ⟨⟨hv, hR⟩, hcut⟩)
        · exact Or.inr (Or.inr ⟨⟨hv, hR⟩, by omega⟩)
      · rintro (h | ⟨⟨hv, _⟩, _⟩ | ⟨⟨hv, _⟩, _⟩)
        · exact (hR h).elim
        · exact hv
        · exact hv
  have hdisj1 : Disjoint R_union (E_lo ∪ E_hi) := by
    rw [Finset.disjoint_left]; intro v hvR hvE
    simp only [Finset.mem_union, E_lo, E_hi, E_rem, Finset.mem_filter, Finset.mem_sdiff] at hvE
    rcases hvE with ⟨⟨_, hnot⟩, _⟩ | ⟨⟨_, hnot⟩, _⟩ <;> exact hnot hvR
  have hdisj2 : Disjoint E_lo E_hi := by
    rw [Finset.disjoint_left]; intro v h1 h2
    have a1 := (Finset.mem_filter.mp h1).2
    have a2 := (Finset.mem_filter.mp h2).2
    omega
  have hdisc_pt : ∀ d ∈ Dall, |disc (Bset X) d| ≤
      (∑ rect ∈ Rects, |disc (Prect rect) d|) + |disc E_lo d| + |disc E_hi d| := by
    intro d _
    rw [hBset_eq, disc_union_disjoint hdisj1, disc_union_disjoint hdisj2]
    have hRunion_disc : disc R_union d = ∑ rect ∈ Rects, disc (Prect rect) d :=
      disc_biUnion_disjoint Rects Prect hPrect_pd d
    rw [hRunion_disc]
    have h1 := abs_add_le (∑ rect ∈ Rects, disc (Prect rect) d) (disc E_lo d + disc E_hi d)
    have h2 := abs_add_le (disc E_lo d) (disc E_hi d)
    have h3 : |∑ rect ∈ Rects, disc (Prect rect) d| ≤ ∑ rect ∈ Rects, |disc (Prect rect) d| :=
      Finset.abs_sum_le_sum_abs _ _
    linarith
  -- Strip bounds via Common.strip_disc_sum_le.
  have hElo_sub : E_lo ⊆ Bset X := fun v hv => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).1
  have hEhi_sub : E_hi ⊆ Bset X := fun v hv => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).1
  set W : ℕ := 4 * X / K
  have hW_le_X : W ≤ X := by
    have h1 : W * 8 ≤ 4 * X := (Nat.mul_le_mul_left W hK).trans (Nat.div_mul_le_self (4 * X) K)
    omega
  have hlo_le_X : X / 2 + W ≤ X := le_trans hstrip_gap.le (Nat.sub_le X W)
  have h4_le_sub : 4 ≤ X - W := le_trans hX_div_lo (le_trans (Nat.le_add_right (X / 2) W) hstrip_gap.le)
  have hstrip_lo := strip_disc_sum_le X (X / 2) (X / 2 + W) (by omega) hX_div_lo (Nat.le_add_right _ _) hlo_le_X
    E_lo hElo_sub hE_lo_prod
  have hstrip_hi := strip_disc_sum_le X (X - W) X (by omega) h4_le_sub (Nat.sub_le X W) le_rfl
    E_hi hEhi_sub hE_hi_prod
  have hlen_lo : (X / 2 + W) - (X / 2) + 1 = W + 1 := by rw [Nat.add_sub_cancel_left]
  have hlen_hi : X - (X - W) + 1 = W + 1 := by rw [Nat.sub_sub_self hW_le_X]
  rw [hlen_lo] at hstrip_lo
  rw [hlen_hi] at hstrip_hi
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))
  have hdiv_leR : ((W + 1 : ℕ) : ℝ) ≤ 4 * ((X : ℝ) / (K : ℝ) + 1) := by
    have h1 : (W : ℝ) ≤ 4 * ((X : ℝ) / (K : ℝ)) := by
      dsimp only [W]
      rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self (4 * X) K
    push_cast; linarith
  have hstrip_each : 2 * ((W + 1 : ℕ) : ℝ) * (Real.log (X : ℝ) + 1) +
        ((W + 1 : ℕ) : ℝ) * (2 * Real.log (X : ℝ) + 1) * (Real.log (X : ℝ) + 1) ≤
      100 * ((X : ℝ) / (K : ℝ) + 1) * (Real.log (X : ℝ) + 1) ^ 2 := by
    have hlog1 : (1 : ℝ) ≤ Real.log (X : ℝ) + 1 := by linarith
    have h1 : 2 * (Real.log (X : ℝ) + 1) + (2 * Real.log (X : ℝ) + 1) * (Real.log (X : ℝ) + 1) ≤
        25 * (Real.log (X : ℝ) + 1) ^ 2 := by nlinarith
    calc 2 * ((W + 1 : ℕ) : ℝ) * (Real.log (X : ℝ) + 1) +
          ((W + 1 : ℕ) : ℝ) * (2 * Real.log (X : ℝ) + 1) * (Real.log (X : ℝ) + 1)
        = ((W + 1 : ℕ) : ℝ) *
            (2 * (Real.log (X : ℝ) + 1) + (2 * Real.log (X : ℝ) + 1) * (Real.log (X : ℝ) + 1)) := by ring
      _ ≤ (4 * ((X : ℝ) / (K : ℝ) + 1)) * (25 * (Real.log (X : ℝ) + 1) ^ 2) :=
          mul_le_mul hdiv_leR h1 (by positivity) (by positivity)
      _ = 100 * ((X : ℝ) / (K : ℝ) + 1) * (Real.log (X : ℝ) + 1) ^ 2 := by ring
  refine ⟨Rects, ?_, hRect_props, ?_⟩
  · -- Rects.card <= 40 * K * (log_2 X + 1)
    calc Rects.card ≤ ∑ p ∈ Rints, ((Finset.range 4).image (fun l => (p, qSub p l))).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ Rints, 4 := Finset.sum_le_sum fun _ _ => Finset.card_image_le.trans (by rw [Finset.card_range])
      _ = Rints.card * 4 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (10 * K * (Nat.log 2 (rMax X) + 1)) * 4 := Nat.mul_le_mul_right 4 hRcard
      _ ≤ (10 * K * (Nat.log 2 X + 1)) * 4 :=
          Nat.mul_le_mul_right 4 (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.log_mono_right hRmax_le_X) 1))
      _ = 40 * K * (Nat.log 2 X + 1) := by ring
  · -- Total discrepancy bound
    have hsum1 : ∑ d ∈ Dall, |disc (Bset X) d| ≤
        (∑ rect ∈ Rects, ∑ d ∈ Dall, |disc (Prect rect) d|) +
        (∑ d ∈ Dall, |disc E_lo d|) + (∑ d ∈ Dall, |disc E_hi d|) := by
      calc ∑ d ∈ Dall, |disc (Bset X) d|
          ≤ ∑ d ∈ Dall, ((∑ rect ∈ Rects, |disc (Prect rect) d|) + |disc E_lo d| + |disc E_hi d|) :=
            Finset.sum_le_sum hdisc_pt
        _ = (∑ d ∈ Dall, ∑ rect ∈ Rects, |disc (Prect rect) d|) +
              (∑ d ∈ Dall, |disc E_lo d|) + (∑ d ∈ Dall, |disc E_hi d|) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        _ = (∑ rect ∈ Rects, ∑ d ∈ Dall, |disc (Prect rect) d|) +
              (∑ d ∈ Dall, |disc E_lo d|) + (∑ d ∈ Dall, |disc E_hi d|) := by
            rw [Finset.sum_comm]
    linarith [hsum1, hstrip_lo, hstrip_hi, hstrip_each]

/-- Split the discrepancy sum over odd squarefree d <= sqrt(X) into Range 1 (d <= D0)
and dyadic Range 2 blocks [D, 2*D] with D = 2^j * D0 <= sqrt(X). -/
lemma disc_sum_Dall_split (S : Finset (ℕ × ℕ)) (X D₀ : ℕ) (hD₀ : 1 ≤ D₀) :
    ∑ d ∈ (Finset.Icc 1 X).filter (fun d => Odd d ∧ Squarefree d ∧ d ^ 2 ≤ X), |disc S d| ≤
      (∑ d ∈ (Finset.Icc 1 D₀).filter Odd, |disc S d|) +
      ∑ j ∈ (Finset.range (Nat.log 2 (Nat.sqrt X) + 1)).filter (fun j => 2 ^ j * D₀ ≤ Nat.sqrt X),
        ∑ d ∈ (Finset.Icc (2 ^ j * D₀) (2 * (2 ^ j * D₀))).filter (fun d => Odd d ∧ Squarefree d), |disc S d| := by
  classical
  let Dall := (Finset.Icc 1 X).filter (fun d => Odd d ∧ Squarefree d ∧ d ^ 2 ≤ X)
  let D1 := Dall.filter (fun d => d ≤ D₀)
  let D2 := Dall.filter (fun d => D₀ < d)
  have hsplit : ∑ d ∈ Dall, |disc S d| = (∑ d ∈ D1, |disc S d|) + (∑ d ∈ D2, |disc S d|) := by
    have hu : Dall = D1 ∪ D2 := by
      ext d; simp only [D1, D2, Finset.mem_union, Finset.mem_filter]; constructor
      · intro hd; by_cases h : d ≤ D₀ <;> [exact Or.inl ⟨hd, h⟩; exact Or.inr ⟨hd, by omega⟩]
      · rintro (⟨hd, _⟩ | ⟨hd, _⟩) <;> exact hd
    have hdisj : Disjoint D1 D2 := by
      rw [Finset.disjoint_left]; intro d h1 h2
      have a1 := (Finset.mem_filter.mp h1).2
      have a2 := (Finset.mem_filter.mp h2).2
      omega
    conv_lhs => rw [hu]
    exact Finset.sum_union hdisj
  have h1 : ∑ d ∈ D1, |disc S d| ≤ ∑ d ∈ (Finset.Icc 1 D₀).filter Odd, |disc S d| := by
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => abs_nonneg _)
    intro d hd
    obtain ⟨hd_all, hd_le⟩ := Finset.mem_filter.mp hd
    obtain ⟨hd_Icc, hd_odd, _, _⟩ := Finset.mem_filter.mp hd_all
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hd_Icc).1, hd_le⟩, hd_odd⟩
  let Jset := (Finset.range (Nat.log 2 (Nat.sqrt X) + 1)).filter (fun j => 2 ^ j * D₀ ≤ Nat.sqrt X)
  let blk (j : ℕ) : Finset ℕ := (Finset.Icc (2 ^ j * D₀) (2 * (2 ^ j * D₀))).filter (fun d => Odd d ∧ Squarefree d)
  have h2_cov : D2 ⊆ Jset.biUnion blk := by
    intro d hd
    obtain ⟨hd_all, hd_gt⟩ := Finset.mem_filter.mp hd
    obtain ⟨_, hd_odd, hd_sqf, hd_sq⟩ := Finset.mem_filter.mp hd_all
    have hd_le_sqrt : d ≤ Nat.sqrt X := Nat.le_sqrt.mpr (by rw [← sq]; exact hd_sq)
    have hq_pos : 1 ≤ d / D₀ := Nat.div_pos hd_gt.le hD₀
    set j := Nat.log 2 (d / D₀)
    have hj_pow : 2 ^ j ≤ d / D₀ := Nat.pow_log_le_self 2 (by omega)
    have hj_lt : d / D₀ < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) (d / D₀)
    have hlo : 2 ^ j * D₀ ≤ d := (Nat.le_div_iff_mul_le hD₀).mp hj_pow
    have hhi : d ≤ 2 * (2 ^ j * D₀) := by
      have h1 : d < 2 ^ (j + 1) * D₀ := (Nat.div_lt_iff_lt_mul hD₀).mp hj_lt
      have h2 : 2 ^ (j + 1) * D₀ = 2 * (2 ^ j * D₀) := by rw [pow_succ]; ring
      omega
    have hj_le : j ≤ Nat.log 2 (Nat.sqrt X) :=
      Nat.log_mono_right ((Nat.div_le_self d D₀).trans hd_le_sqrt)
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), le_trans hlo hd_le_sqrt⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hlo, hhi⟩, hd_odd, hd_sqf⟩⟩
  have h2 : ∑ d ∈ D2, |disc S d| ≤ ∑ j ∈ Jset, ∑ d ∈ blk j, |disc S d| := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg h2_cov (fun _ _ _ => abs_nonneg _)).trans ?_
    induction Jset using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      have hunion : ∑ d ∈ blk a ∪ s.biUnion blk, |disc S d| ≤
          (∑ d ∈ blk a, |disc S d|) + ∑ d ∈ s.biUnion blk, |disc S d| := by
        have h := Finset.sum_union_inter (s₁ := blk a) (s₂ := s.biUnion blk) (f := fun d => |disc S d|)
        have hnn : 0 ≤ ∑ d ∈ blk a ∩ s.biUnion blk, |disc S d| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
        linarith
      linarith
  linarith

end SwitchSqrt
