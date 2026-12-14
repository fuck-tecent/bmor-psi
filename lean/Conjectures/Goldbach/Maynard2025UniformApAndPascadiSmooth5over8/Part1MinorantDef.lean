import Mathlib
import Conjectures.Goldbach.Maynard2025UniformApAndPascadiSmooth5over8.Part1MinorantAp

/-!
`Part1MinorantDef`: Geometric `(1 + η)` grid helpers, smooth dyadic bump cover `smoothCover`,
`apDisc` linearity and exact algebraic bridges to `bilApDiscType2` and `type1SmoothDisc`,
plus the Harman minorant `harmanMinorant` with its pointwise prime upper bound, coprime-sum
shortcut, and `q`-free main-term lower bound `≥ (12 / 100) * x / Real.log x`.
-/

namespace MaynardPascadi.Part1MinorantDef

open Finset Filter Set Real Complex
open scoped BigOperators Classical
open MaynardPascadi
open MaynardPascadi.Smooth
open MaynardPascadi.Part1Fund
open MaynardPascadi.Part1Type1
open MaynardPascadi.Part1Type2S1Core
open MaynardPascadi.Part1Harman
open MaynardPascadi.Part1ModClean
open MaynardPascadi.Part1MinorantChar
open MaynardPascadi.Part1MinorantAp

noncomputable section

/-! ### 1. Geometric `(1 + η)` grid and narrow harmonic sum -/

/-- `j`-th geometric grid point `B * (1 + η) ^ j`. -/
def gPt (B η : ℝ) (j : ℕ) : ℝ := B * (1 + η) ^ j

/-- Lower integer endpoint `⌊B * (1 + η) ^ j⌋₊`. -/
def gLo (B η : ℝ) (j : ℕ) : ℕ := ⌊gPt B η j⌋₊

/-- Upper integer endpoint `⌊B * (1 + η) ^ (j + 1)⌋₊`. -/
def gHi (B η : ℝ) (j : ℕ) : ℕ := ⌊gPt B η (j + 1)⌋₊

lemma gPt_pos {B η : ℝ} (hB : 0 < B) (hη : 0 ≤ η) (j : ℕ) : 0 < gPt B η j := by
  unfold gPt; positivity

lemma gPt_mono {B η : ℝ} (hB : 0 ≤ B) (hη : 0 ≤ η) {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) :
    gPt B η j₁ ≤ gPt B η j₂ := by
  unfold gPt
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) h) hB

lemma gLo_mono {B η : ℝ} (hB : 0 ≤ B) (hη : 0 ≤ η) {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) :
    gLo B η j₁ ≤ gLo B η j₂ :=
  Nat.floor_mono (gPt_mono hB hη h)

lemma gGrid_pairwiseDisjoint {B η : ℝ} (hB : 0 ≤ B) (hη : 0 ≤ η) (J : ℕ) :
    Set.PairwiseDisjoint (↑(Finset.range J) : Set ℕ)
      (fun j => Finset.Icc (gLo B η j + 1) (gHi B η j)) := by
  intro j₁ _ j₂ _ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro m hm1 hm2
  obtain ⟨h1l, h1u⟩ := Finset.mem_Icc.mp hm1
  obtain ⟨h2l, h2u⟩ := Finset.mem_Icc.mp hm2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : gHi B η j₁ ≤ gLo B η j₂ := gLo_mono hB hη hlt
    omega
  · have hle : gHi B η j₂ ≤ gLo B η j₁ := gLo_mono hB hη hgt
    omega

lemma gGrid_biUnion_eq {B η : ℝ} (hB : 0 ≤ B) (hη : 0 ≤ η) (J : ℕ) :
    (Finset.range J).biUnion (fun j => Finset.Icc (gLo B η j + 1) (gHi B η j)) =
      Finset.Icc (⌊B⌋₊ + 1) (⌊gPt B η J⌋₊) := by
  induction J with
  | zero =>
    simp only [Finset.range_zero, Finset.biUnion_empty, gPt, pow_zero, mul_one]
    ext m; simp only [Finset.notMem_empty, Finset.mem_Icc, false_iff]; omega
  | succ k ih =>
    rw [Finset.range_add_one, Finset.biUnion_insert, ih]
    ext m
    simp only [Finset.mem_union, Finset.mem_Icc]
    have h0 : ⌊B⌋₊ ≤ gLo B η k := by
      have : ⌊B⌋₊ = gLo B η 0 := by unfold gLo gPt; simp
      rw [this]; exact gLo_mono hB hη (Nat.zero_le k)
    have h1 : gLo B η k ≤ gHi B η k := gLo_mono hB hη (Nat.le_succ k)
    change (gLo B η k + 1 ≤ m ∧ m ≤ gHi B η k) ∨ (⌊B⌋₊ + 1 ≤ m ∧ m ≤ gLo B η k) ↔
      ⌊B⌋₊ + 1 ≤ m ∧ m ≤ gHi B η k
    omega

lemma gGrid_cover_steps {B η : ℝ} (hB : 1 ≤ B) (hη : 0 < η) (M : ℕ) (hM : 1 ≤ M) :
    M ≤ ⌊gPt B η (⌈1 / η⌉₊ * (Nat.log 2 (2 * M) + 2))⌋₊ := by
  set K := ⌈1 / η⌉₊
  have hpowK : (2 : ℝ) ≤ (1 + η) ^ K := by
    have hbern : (1 : ℝ) + (K : ℝ) * η ≤ (1 + η) ^ K := by
      simpa using one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ η) K
    have hKη : (1 : ℝ) ≤ (K : ℝ) * η := by
      have h1 : 1 / η ≤ (K : ℝ) := Nat.le_ceil (1 / η)
      have := mul_le_mul_of_nonneg_right h1 hη.le
      rw [one_div_mul_cancel hη.ne'] at this
      exact this
    linarith only [hbern, hKη]
  have h2pow : (M : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 (2 * M) + 2) := by
    have hlt : 2 * M < 2 ^ (Nat.log 2 (2 * M) + 1) := Nat.lt_pow_succ_log_self (by norm_num) (2 * M)
    have hle : M ≤ 2 ^ (Nat.log 2 (2 * M) + 2) := by
      calc M ≤ 2 * M := by omega
        _ ≤ 2 ^ (Nat.log 2 (2 * M) + 1) := hlt.le
        _ ≤ 2 ^ (Nat.log 2 (2 * M) + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast hle
  refine Nat.le_floor ?_
  unfold gPt
  rw [pow_mul]
  calc (M : ℝ) = 1 * (M : ℝ) := (one_mul _).symm
    _ ≤ B * (2 : ℝ) ^ (Nat.log 2 (2 * M) + 2) := mul_le_mul hB h2pow (Nat.cast_nonneg M) (by linarith)
    _ ≤ B * ((1 + η) ^ K) ^ (Nat.log 2 (2 * M) + 2) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hpowK _) (by linarith)

lemma sum_inv_narrow_Icc_le (P₁ P₂ : ℕ) (hP1 : 1 ≤ P₁) :
    (∑ q ∈ Finset.Icc (P₁ + 1) P₂, (1 / (q : ℝ))) ≤ ((P₂ - P₁ : ℕ) : ℝ) / (P₁ : ℝ) := by
  have hP1pos : (0 : ℝ) < (P₁ : ℝ) := Nat.cast_pos.mpr hP1
  calc ∑ q ∈ Finset.Icc (P₁ + 1) P₂, (1 / (q : ℝ))
      ≤ ∑ _q ∈ Finset.Icc (P₁ + 1) P₂, (1 / (P₁ : ℝ)) := by
        refine Finset.sum_le_sum fun q hq => ?_
        have hqge : P₁ ≤ q := by have := (Finset.mem_Icc.mp hq).1; omega
        exact one_div_le_one_div_of_le hP1pos (by exact_mod_cast hqge)
    _ = ((Finset.Icc (P₁ + 1) P₂).card : ℝ) * (1 / (P₁ : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = ((P₂ - P₁ : ℕ) : ℝ) / (P₁ : ℝ) := by
        have hcard : (Finset.Icc (P₁ + 1) P₂).card = P₂ - P₁ := by rw [Nat.card_Icc]; omega
        rw [hcard]; ring

/-! ### 2. Smooth dyadic bump cover `smoothCover` -/

/-- Smooth dyadic bump cover `∑_{j ∈ J} dispPhi (m / 2^j)` of `m`. -/
def smoothCover (J : Finset ℕ) (m : ℕ) : ℝ :=
  ∑ j ∈ J, dispPhi ((m : ℝ) / (2 : ℝ) ^ j)

lemma smoothCover_nonneg (J : Finset ℕ) (m : ℕ) : 0 ≤ smoothCover J m :=
  Finset.sum_nonneg fun _ _ => dispPhi_nonneg _

lemma one_le_smoothCover {J : Finset ℕ} {m : ℕ} (hm : 1 ≤ m) (hlog : Nat.log 2 m ∈ J) :
    1 ≤ smoothCover J m := by
  unfold smoothCover
  have h1 : dispPhi ((m : ℝ) / (2 : ℝ) ^ (Nat.log 2 m)) = 1 := by
    apply dispPhi_eq_one
    have hpow_le : (2 : ℝ) ^ (Nat.log 2 m) ≤ (m : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : m ≠ 0)
    have hpow_lt : (m : ℝ) < (2 : ℝ) ^ (Nat.log 2 m + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) m
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (Nat.log 2 m) := by positivity
    refine ⟨(one_le_div hpos).mpr hpow_le, (div_le_iff₀ hpos).mpr ?_⟩
    rw [pow_succ] at hpow_lt; linarith only [hpow_lt]
  calc (1 : ℝ) = dispPhi ((m : ℝ) / (2 : ℝ) ^ (Nat.log 2 m)) := h1.symm
    _ ≤ ∑ j ∈ J, dispPhi ((m : ℝ) / (2 : ℝ) ^ j) :=
        Finset.single_le_sum (fun j _ => dispPhi_nonneg _) hlog

lemma smoothCover_le_three (J : Finset ℕ) {m : ℕ} (hm : 1 ≤ m) :
    smoothCover J m ≤ 3 := by
  set k := Nat.log 2 m
  set S3 : Finset ℕ := {k - 1, k, k + 1}
  have hpow_le : (2 : ℝ) ^ k ≤ (m : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega : m ≠ 0)
  have hpow_lt : (m : ℝ) < (2 : ℝ) ^ (k + 1) := by exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) m
  have hzero : ∀ j ∈ J, j ∉ S3 → dispPhi ((m : ℝ) / (2 : ℝ) ^ j) = 0 := by
    intro j _ hj
    apply dispPhi_eq_zero_of_not_mem
    have hne : j ≠ k - 1 ∧ j ≠ k ∧ j ≠ k + 1 := by
      simpa [S3, Finset.mem_insert, Finset.mem_singleton] using hj
    intro hmem
    obtain ⟨hlo, hhi⟩ := hmem
    have hpos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    by_cases hgt : k + 2 ≤ j
    · have h2j : (2 : ℝ) ^ (k + 2) ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) hgt
      have h1 : (2 : ℝ) ^ j ≤ 2 * (m : ℝ) := by
        have := (le_div_iff₀ hpos).mp (show (1 / 2 : ℝ) ≤ (m : ℝ) / (2 : ℝ) ^ j from hlo)
        linarith only [this]
      have h2 : (2 : ℝ) ^ (k + 2) = 2 * (2 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
      linarith only [h2j, h1, h2, hpow_lt]
    · have hlt : j + 2 ≤ k := by omega
      have h2j : (2 : ℝ) ^ (j + 2) ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hlt
      have h1 : (m : ℝ) ≤ (5 / 2 : ℝ) * (2 : ℝ) ^ j := (div_le_iff₀ hpos).mp hhi
      have h2 : (2 : ℝ) ^ (j + 2) = 4 * (2 : ℝ) ^ j := by rw [pow_succ, pow_succ]; ring
      linarith only [h2j, h1, h2, hpow_le, hpos]
  unfold smoothCover
  calc ∑ j ∈ J, dispPhi ((m : ℝ) / (2 : ℝ) ^ j)
      = ∑ j ∈ J.filter (· ∈ S3), dispPhi ((m : ℝ) / (2 : ℝ) ^ j) := by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun j hj => by
          by_cases h : j ∈ S3
          · rw [ite_eq_left h]
          · rw [ite_eq_right h, hzero j hj h]
    _ ≤ ∑ _j ∈ J.filter (· ∈ S3), (1 : ℝ) := Finset.sum_le_sum fun j _ => dispPhi_le_one _
    _ = ((J.filter (· ∈ S3)).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ (S3.card : ℝ) := by exact_mod_cast Finset.card_le_card (fun j hj => (Finset.mem_filter.mp hj).2)
    _ ≤ 3 := by
        have hc : S3.card ≤ 3 := by
          calc S3.card ≤ ({k, k + 1} : Finset ℕ).card + 1 := Finset.card_insert_le _ _
            _ ≤ (({k + 1} : Finset ℕ).card + 1) + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
            _ = 3 := by simp
        exact_mod_cast hc

lemma smoothCover_eq_zero_of_gt {J : Finset ℕ} {j_hi m : ℕ}
    (hJ : ∀ j ∈ J, j ≤ j_hi) (hm : (5 / 2 : ℝ) * (2 : ℝ) ^ j_hi < (m : ℝ)) :
    smoothCover J m = 0 := by
  unfold smoothCover
  refine Finset.sum_eq_zero fun j hj => dispPhi_eq_zero_of_not_mem fun hmem => ?_
  have hpos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  have h1 : (m : ℝ) ≤ (5 / 2 : ℝ) * (2 : ℝ) ^ j := (div_le_iff₀ hpos).mp hmem.2
  have h2 : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ j_hi := pow_le_pow_right₀ (by norm_num) (hJ j hj)
  linarith only [hm, h1, h2]

/-! ### 3. `apDisc` linearity and exact bridges to `bilApDiscType2` and `type1SmoothDisc` -/

/-- Real AP discrepancy of an arithmetic weight `f : ℕ → ℝ` on `Finset.Icc 1 N_max`. -/
def apDisc (N_max : ℕ) (f : ℕ → ℝ) (q : ℕ) (a : ℤ) : ℝ :=
  (∑ n ∈ (Finset.Icc 1 N_max).filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a)), f n) -
    (1 / (Nat.totient q : ℝ)) *
      (∑ n ∈ (Finset.Icc 1 N_max).filter (fun n : ℕ => n.Coprime q), f n)

lemma apDisc_add (N_max : ℕ) (f g : ℕ → ℝ) (q : ℕ) (a : ℤ) :
    apDisc N_max (fun n => f n + g n) q a = apDisc N_max f q a + apDisc N_max g q a := by
  unfold apDisc; rw [Finset.sum_add_distrib, Finset.sum_add_distrib]; ring

lemma apDisc_sub (N_max : ℕ) (f g : ℕ → ℝ) (q : ℕ) (a : ℤ) :
    apDisc N_max (fun n => f n - g n) q a = apDisc N_max f q a - apDisc N_max g q a := by
  unfold apDisc; rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]; ring

lemma apDisc_const_mul (N_max : ℕ) (c : ℝ) (f : ℕ → ℝ) (q : ℕ) (a : ℤ) :
    apDisc N_max (fun n => c * f n) q a = c * apDisc N_max f q a := by
  unfold apDisc; rw [← Finset.mul_sum, ← Finset.mul_sum]; ring

lemma apDisc_sum {ι : Type*} (s : Finset ι) (N_max : ℕ) (F : ι → ℕ → ℝ) (q : ℕ) (a : ℤ) :
    apDisc N_max (fun n => ∑ i ∈ s, F i n) q a = ∑ i ∈ s, apDisc N_max (F i) q a := by
  unfold apDisc
  rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.Icc 1 N_max).filter (fun n : ℕ => n.Coprime q)),
    Finset.mul_sum, ← Finset.sum_sub_distrib]

lemma bilApDiscType2_one_eq_ofReal (M_set N_set : Finset ℕ) (q : ℕ) (a : ℤ) :
    bilApDiscType2 M_set N_set (fun _ => 1) (fun _ => 1) q a =
      (((∑ m ∈ M_set, ∑ n ∈ N_set, if (q : ℤ) ∣ (((m * n : ℕ) : ℤ) - a) then (1 : ℝ) else 0) -
        (1 / (Nat.totient q : ℝ)) *
          (∑ m ∈ M_set, ∑ n ∈ N_set, if Nat.Coprime (m * n) q then (1 : ℝ) else 0) : ℝ) : ℂ) := by
  unfold bilApDiscType2
  simp only [mul_one, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_sum]
  congr 1
  · refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    split_ifs <;> simp
  · congr 1
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    split_ifs <;> simp

lemma apDisc_bil_eq {N_max : ℕ} {M_set N_set : Finset ℕ}
    (hMN : ∀ m ∈ M_set, ∀ n ∈ N_set, 1 ≤ m * n ∧ m * n ≤ N_max) (q : ℕ) (a : ℤ) :
    ((apDisc N_max (fun k => ∑ m ∈ M_set, ∑ n ∈ N_set, if m * n = k then (1 : ℝ) else 0) q a : ℝ) : ℂ) =
      bilApDiscType2 M_set N_set (fun _ => 1) (fun _ => 1) q a := by
  rw [bilApDiscType2_one_eq_ofReal]; congr 1
  unfold apDisc
  have hS : ∀ P : ℕ → Prop, [DecidablePred P] →
      (∑ k ∈ (Finset.Icc 1 N_max).filter P, ∑ m ∈ M_set, ∑ n ∈ N_set, if m * n = k then (1 : ℝ) else 0) =
      ∑ m ∈ M_set, ∑ n ∈ N_set, if P (m * n) then (1 : ℝ) else 0 := fun P _ => by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hmem : m * n ∈ Finset.Icc 1 N_max := Finset.mem_Icc.mpr (hMN m hm n hn)
    by_cases hP : P (m * n)
    · rw [ite_eq_left hP, Finset.sum_eq_single (m * n)]
      · simp
      · intro k _ hne; exact ite_eq_right (Ne.symm hne)
      · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨hmem, hP⟩) hnot
    · rw [ite_eq_right hP]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hne : m * n ≠ k := fun h => hP (h ▸ (Finset.mem_filter.mp hk).2)
      exact ite_eq_right hne
  rw [hS (fun k => (q : ℤ) ∣ ((k : ℤ) - a)), hS (fun k => k.Coprime q)]

private lemma selbergWeight_eq_sum_lcm (R m : ℕ) :
    selbergWeight R m =
      ∑ d₁ ∈ Finset.Icc 1 R, ∑ d₂ ∈ Finset.Icc 1 R,
        if Nat.lcm d₁ d₂ ∣ m then selbergLambda R d₁ * selbergLambda R d₂ else 0 := by
  unfold selbergWeight
  rw [sq, Finset.sum_mul]
  simp_rw [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun d₁ _ => ?_
  by_cases h1 : d₁ ∣ m
  · rw [ite_eq_left h1]
    refine Finset.sum_congr rfl fun d₂ _ => ?_
    by_cases h2 : d₂ ∣ m
    · rw [ite_eq_left h2, ite_eq_left (Nat.lcm_dvd h1 h2)]
    · rw [ite_eq_right h2, ite_eq_right (fun h => h2 ((Nat.dvd_lcm_right d₁ d₂).trans h))]
  · rw [ite_eq_right h1]
    exact (Finset.sum_eq_zero fun d₂ _ =>
      ite_eq_right (fun h => h1 ((Nat.dvd_lcm_left d₁ d₂).trans h))).symm

/-- Exact bridge from smoothed Selberg Gap-1B AP discrepancy to `type1SmoothDisc`! -/
lemma apDisc_smooth_selberg_eq {N_max R_sel K_cap q : ℕ} {P_set J_m : Finset ℕ} {a : ℤ}
    (hR : 1 ≤ R_sel)
    (hP_pos : ∀ p ∈ P_set, 1 ≤ p)
    (hKcap : ∀ j ∈ J_m, ∀ d₁ ∈ Finset.Icc 1 R_sel, ∀ d₂ ∈ Finset.Icc 1 R_sel,
      ⌈3 * ((2 : ℝ) ^ j / (Nat.lcm d₁ d₂ : ℝ))⌉₊ ≤ K_cap)
    (hsupp : ∀ p ∈ P_set, ∀ j ∈ J_m, ∀ m : ℕ, dispPhi ((m : ℝ) / (2 : ℝ) ^ j) ≠ 0 →
      1 ≤ p * m ∧ p * m ≤ N_max) :
    apDisc N_max (fun n => ∑ p ∈ P_set,
        if p ∣ n then selbergWeight R_sel (n / p) * smoothCover J_m (n / p) else 0) q a =
      ∑ j ∈ J_m, ∑ d₁ ∈ Finset.Icc 1 R_sel, ∑ d₂ ∈ Finset.Icc 1 R_sel,
        selbergLambda R_sel d₁ * selbergLambda R_sel d₂ *
          type1SmoothDisc P_set (Nat.lcm d₁ d₂) K_cap q ((2 : ℝ) ^ j / (Nat.lcm d₁ d₂ : ℝ)) a := by
  have hS : ∀ P : ℕ → Prop, [DecidablePred P] →
      (∑ n ∈ (Finset.Icc 1 N_max).filter P, ∑ p ∈ P_set,
        if p ∣ n then selbergWeight R_sel (n / p) * smoothCover J_m (n / p) else 0) =
      ∑ j ∈ J_m, ∑ d₁ ∈ Finset.Icc 1 R_sel, ∑ d₂ ∈ Finset.Icc 1 R_sel,
        selbergLambda R_sel d₁ * selbergLambda R_sel d₂ *
          ∑ p ∈ P_set, ∑ k ∈ (Finset.Icc 1 K_cap).filter (fun k : ℕ => P (p * Nat.lcm d₁ d₂ * k)),
            dispPhi ((k : ℝ) / ((2 : ℝ) ^ j / (Nat.lcm d₁ d₂ : ℝ))) := fun P _ => by
    rw [Finset.sum_comm]
    have hper_p : ∀ p ∈ P_set,
        (∑ n ∈ (Finset.Icc 1 N_max).filter P,
          if p ∣ n then selbergWeight R_sel (n / p) * smoothCover J_m (n / p) else 0) =
        ∑ d₁ ∈ Finset.Icc 1 R_sel, ∑ d₂ ∈ Finset.Icc 1 R_sel, ∑ j ∈ J_m,
          selbergLambda R_sel d₁ * selbergLambda R_sel d₂ *
            ∑ k ∈ (Finset.Icc 1 K_cap).filter (fun k : ℕ => P (p * Nat.lcm d₁ d₂ * k)),
              dispPhi ((k : ℝ) / ((2 : ℝ) ^ j / (Nat.lcm d₁ d₂ : ℝ))) := fun p hp => by
      have hp_pos : 1 ≤ p := hP_pos p hp
      -- Rewrite `n = p * m` (`m ∈ Icc 1 N_max`)!
      have hbm : (∑ n ∈ (Finset.Icc 1 N_max).filter P,
            if p ∣ n then selbergWeight R_sel (n / p) * smoothCover J_m (n / p) else 0) =
          ∑ m ∈ (Finset.Icc 1 N_max).filter (fun m => p * m ≤ N_max ∧ P (p * m)),
            selbergWeight R_sel m * smoothCover J_m m := by
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun n _ => n / p) ?_ ?_ ?_ ?_
        · intro n hn
          obtain ⟨hnP, hpn⟩ := Finset.mem_filter.mp hn
          obtain ⟨hnI, hP⟩ := Finset.mem_filter.mp hnP
          obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hnI
          have hpm : p * (n / p) = n := Nat.mul_div_cancel' hpn
          refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn1 hpn) hp_pos,
            (Nat.div_le_self n p).trans hnN⟩, hpm.le.trans hnN, hpm.symm ▸ hP⟩
        · intro n₁ h1 n₂ h2 heq
          have hd1 := (Finset.mem_filter.mp h1).2
          have hd2 := (Finset.mem_filter.mp h2).2
          rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, heq]
        · intro m hm
          obtain ⟨hmI, hpmN, hPm⟩ := Finset.mem_filter.mp hm
          have hm1 := (Finset.mem_Icc.mp hmI).1
          refine ⟨p * m, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hp_pos hm1, hpmN⟩, hPm⟩, dvd_mul_right p m⟩,
            Nat.mul_div_cancel_left m hp_pos⟩
        · intro _ _; rfl
      rw [hbm]
      have hexp : ∀ m : ℕ, selbergWeight R_sel m * smoothCover J_m m =
          ∑ d₁ ∈ Finset.Icc 1 R_sel, ∑ d₂ ∈ Finset.Icc 1 R_sel, ∑ j ∈ J_m,
            (if Nat.lcm d₁ d₂ ∣ m then selbergLambda R_sel d₁ * selbergLambda R_sel d₂ else 0) *
              dispPhi ((m : ℝ) / (2 : ℝ) ^ j) := fun m => by
        rw [selbergWeight_eq_sum_lcm, smoothCover, Finset.sum_mul]
        refine Finset.sum_congr rfl fun d₁ _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun d₂ _ => ?_
        rw [Finset.mul_sum]
      simp_rw [hexp]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d₁ hd1 => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d₂ hd2 => ?_
      rw [Finset.sum_comm]
      have hper_j : ∀ j ∈ J_m,
          (∑ m ∈ (Finset.Icc 1 N_max).filter (fun m => p * m ≤ N_max ∧ P (p * m)),
            (if Nat.lcm d₁ d₂ ∣ m then selbergLambda R_sel d₁ * selbergLambda R_sel d₂ else 0) *
              dispPhi ((m : ℝ) / (2 : ℝ) ^ j)) =
          selbergLambda R_sel d₁ * selbergLambda R_sel d₂ *
            ∑ k ∈ (Finset.Icc 1 K_cap).filter (fun k : ℕ => P (p * Nat.lcm d₁ d₂ * k)),
              dispPhi ((k : ℝ) / ((2 : ℝ) ^ j / (Nat.lcm d₁ d₂ : ℝ))) := fun j hj => by
        set L := Nat.lcm d₁ d₂
        have hd1_pos : 1 ≤ d₁ := (Finset.mem_Icc.mp hd1).1
        have hd2_pos : 1 ≤ d₂ := (Finset.mem_Icc.mp hd2).1
        have hL_pos : 1 ≤ L := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
        have hLposR : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
        -- Drop zero `dispPhi` terms on both sides and biject `m = L * k`!
        have hL_eq : (∑ m ∈ (Finset.Icc 1 N_max).filter (fun m => p * m ≤ N_max ∧ P (p * m)),
              (if L ∣ m then selbergLambda R_sel d₁ * selbergLambda R_sel d₂ else 0) *
                dispPhi ((m : ℝ) / (2 : ℝ) ^ j)) =
            selbergLambda R_sel d₁ * selbergLambda R_sel d₂ *
              ∑ m ∈ ((Finset.Icc 1 N_max).filter (fun m => p * m ≤ N_max ∧ P (p * m))).filter
                  (fun m => L ∣ m ∧ dispPhi ((m : ℝ) / (2 : ℝ) ^ j) ≠ 0),
                dispPhi ((m : ℝ) / (2 : ℝ) ^ j) := by
          rw [Finset.mul_sum,
            Finset.sum_filter (s := (Finset.Icc 1 N_max).filter (fun m => p * m ≤ N_max ∧ P (p * m)))]
          refine Finset.sum_congr rfl fun m _ => ?_
          by_cases h1 : L ∣ m <;> by_cases h2 : dispPhi ((m : ℝ) / (2 : ℝ) ^ j) ≠ 0
          · rw [ite_eq_left h1, ite_eq_left ⟨h1, h2⟩]
          · push Not at h2; rw [h2, mul_zero, ite_eq_right (fun h => h.2 rfl)]
          · rw [ite_eq_right h1, zero_mul, ite_eq_right (fun h => h1 h.1)]
          · rw [ite_eq_right h1, zero_mul, ite_eq_right (fun h => h1 h.1)]
        have hR_eq : (∑ k ∈ (Finset.Icc 1 K_cap).filter (fun k : ℕ => P (p * L * k)),
              dispPhi ((k : ℝ) / ((2 : ℝ) ^ j / (L : ℝ)))) =
            ∑ k ∈ ((Finset.Icc 1 K_cap).filter (fun k : ℕ => P (p * L * k))).filter
                (fun k : ℕ => dispPhi ((k : ℝ) / ((2 : ℝ) ^ j / (L : ℝ))) ≠ 0),
              dispPhi ((k : ℝ) / ((2 : ℝ) ^ j / (L : ℝ))) := by
          rw [Finset.sum_filter (s := (Finset.Icc 1 K_cap).filter (fun k : ℕ => P (p * L * k)))]
          exact Finset.sum_congr rfl fun k _ => by
            by_cases h : dispPhi ((k : ℝ) / ((2 : ℝ) ^ j / (L : ℝ))) ≠ 0
            · rw [ite_eq_left h]
            · push Not at h; rw [ite_eq_right (by simp [h]), h]
        rw [hL_eq, hR_eq]; congr 1
        have harg : ∀ k : ℕ, ((L * k : ℕ) : ℝ) / (2 : ℝ) ^ j = (k : ℝ) / ((2 : ℝ) ^ j / (L : ℝ)) := fun k => by
          rw [Nat.cast_mul, div_div_eq_mul_div]; ring
        refine Finset.sum_bij (fun m _ => m / L) ?_ ?_ ?_ ?_
        · intro m hm
          obtain ⟨hm1, hLm, hne⟩ := Finset.mem_filter.mp hm
          obtain ⟨hmI, _, hPm⟩ := Finset.mem_filter.mp hm1
          have hLmk : L * (m / L) = m := Nat.mul_div_cancel' hLm
          have hk1 : 1 ≤ m / L := Nat.div_pos (Nat.le_of_dvd (Finset.mem_Icc.mp hmI).1 hLm) hL_pos
          have hk_le : m / L ≤ K_cap := by
            have hmem : (m : ℝ) / (2 : ℝ) ^ j ∈ Set.Icc (1 / 2 : ℝ) (5 / 2) := by
              by_contra hnot; exact hne (dispPhi_eq_zero_of_not_mem hnot)
            have h1 : (m : ℝ) ≤ (5 / 2 : ℝ) * (2 : ℝ) ^ j := (div_le_iff₀ (by positivity)).mp hmem.2
            have h2 : ((m / L : ℕ) : ℝ) ≤ 3 * ((2 : ℝ) ^ j / (L : ℝ)) := by
              have hcast : (L : ℝ) * ((m / L : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast hLmk
              rw [mul_div_assoc', le_div_iff₀ hLposR, mul_comm]
              linarith only [h1, hcast, (by positivity : (0 : ℝ) < (2 : ℝ) ^ j)]
            exact (Nat.cast_le.mp (h2.trans (Nat.le_ceil _))).trans (hKcap j hj d₁ hd1 d₂ hd2)
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, hk_le⟩, ?_⟩, ?_⟩
          · rwa [mul_assoc, hLmk]
          · rwa [← harg, hLmk]
        · intro m₁ h1 m₂ h2 heq
          have hd1' := (Finset.mem_filter.mp h1).2.1
          have hd2' := (Finset.mem_filter.mp h2).2.1
          rw [← Nat.mul_div_cancel' hd1', ← Nat.mul_div_cancel' hd2', heq]
        · intro k hk
          obtain ⟨hk1, hne⟩ := Finset.mem_filter.mp hk
          obtain ⟨hkI, hPk⟩ := Finset.mem_filter.mp hk1
          have hne' : dispPhi (((L * k : ℕ) : ℝ) / (2 : ℝ) ^ j) ≠ 0 := by rwa [harg]
          have hpm := hsupp p hp j hj (L * k) hne'
          refine ⟨L * k, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
            ⟨Nat.mul_pos hL_pos (Finset.mem_Icc.mp hkI).1, (Nat.le_mul_of_pos_left _ hp_pos).trans hpm.2⟩,
            hpm.2, by rwa [← mul_assoc]⟩, dvd_mul_right L k, hne'⟩, Nat.mul_div_cancel_left k hL_pos⟩
        · intro m hm
          have hLm := (Finset.mem_filter.mp hm).2.1
          rw [← harg, Nat.mul_div_cancel' hLm]
      exact Finset.sum_congr rfl hper_j
    calc (∑ p ∈ P_set, ∑ n ∈ (Finset.Icc 1 N_max).filter P,
            if p ∣ n then selbergWeight R_sel (n / p) * smoothCover J_m (n / p) else 0)
        = ∑ p ∈ P_set, ∑ d₁ ∈ Finset.Icc 1 R_sel, ∑ d₂ ∈ Finset.Icc 1 R_sel, ∑ j ∈ J_m,
            selbergLambda R_sel d₁ * selbergLambda R_sel d₂ *
              ∑ k ∈ (Finset.Icc 1 K_cap).filter (fun k : ℕ => P (p * Nat.lcm d₁ d₂ * k)),
                dispPhi ((k : ℝ) / ((2 : ℝ) ^ j / (Nat.lcm d₁ d₂ : ℝ))) :=
          Finset.sum_congr rfl hper_p
      _ = ∑ j ∈ J_m, ∑ d₁ ∈ Finset.Icc 1 R_sel, ∑ d₂ ∈ Finset.Icc 1 R_sel,
            selbergLambda R_sel d₁ * selbergLambda R_sel d₂ *
              ∑ p ∈ P_set, ∑ k ∈ (Finset.Icc 1 K_cap).filter (fun k : ℕ => P (p * Nat.lcm d₁ d₂ * k)),
                dispPhi ((k : ℝ) / ((2 : ℝ) ^ j / (Nat.lcm d₁ d₂ : ℝ))) := by
          rw [Finset.sum_comm]
          calc ∑ d₁ ∈ Finset.Icc 1 R_sel, ∑ p ∈ P_set, ∑ d₂ ∈ Finset.Icc 1 R_sel, ∑ j ∈ J_m, _
              = ∑ d₁ ∈ Finset.Icc 1 R_sel, ∑ d₂ ∈ Finset.Icc 1 R_sel, ∑ p ∈ P_set, ∑ j ∈ J_m, _ :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ d₁ ∈ Finset.Icc 1 R_sel, ∑ d₂ ∈ Finset.Icc 1 R_sel, ∑ j ∈ J_m, ∑ p ∈ P_set, _ :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ d₁ ∈ Finset.Icc 1 R_sel, ∑ j ∈ J_m, ∑ d₂ ∈ Finset.Icc 1 R_sel, ∑ p ∈ P_set, _ :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ j ∈ J_m, ∑ d₁ ∈ Finset.Icc 1 R_sel, ∑ d₂ ∈ Finset.Icc 1 R_sel, ∑ p ∈ P_set, _ :=
                Finset.sum_comm
            _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
  unfold apDisc type1SmoothDisc
  rw [hS (fun n => (q : ℤ) ∣ ((n : ℤ) - a)), hS (fun n => n.Coprime q)]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d₁ _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d₂ _ => by ring

/-- Exact disjoint dyadic decomposition of any `Finset ℕ` contained in `Finset.Icc 1 U`. -/
lemma dyadic_biUnion_eq {S : Finset ℕ} {U : ℕ} (hS : ∀ m ∈ S, 1 ≤ m ∧ m ≤ U) :
    (Finset.range (Nat.log 2 U + 1)).biUnion (fun k => S.filter (fun m => 2 ^ k ≤ m ∧ m < 2 ^ (k + 1))) = S := by
  ext m
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
  constructor
  · rintro ⟨_, _, hm, _⟩; exact hm
  · intro hm
    obtain ⟨hm1, hmU⟩ := hS m hm
    refine ⟨Nat.log 2 m, Nat.lt_succ_of_le (Nat.log_mono_right hmU), hm,
      Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by norm_num) m⟩

lemma dyadic_pairwiseDisjoint (S : Finset ℕ) (K : ℕ) :
    Set.PairwiseDisjoint (↑(Finset.range K) : Set ℕ)
      (fun k => S.filter (fun m => 2 ^ k ≤ m ∧ m < 2 ^ (k + 1))) := by
  intro k₁ _ k₂ _ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro m h1 h2
  obtain ⟨_, h1l, h1u⟩ := Finset.mem_filter.mp h1
  obtain ⟨_, h2l, h2u⟩ := Finset.mem_filter.mp h2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : 2 ^ (k₁ + 1) ≤ 2 ^ k₂ := Nat.pow_le_pow_right (by norm_num) hlt; omega
  · have : 2 ^ (k₂ + 1) ≤ 2 ^ k₁ := Nat.pow_le_pow_right (by norm_num) hgt; omega

end
end MaynardPascadi.Part1MinorantDef
