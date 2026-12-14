import Conjectures.Goldbach.OaildGoldRough.FI.APDefs
import Conjectures.Goldbach.OaildGoldRough.FI.SmallModuli

/- Adapted from Goldbach-Proofs FouvryIwaniec1983GoldbachUpperBound34over9/APClosure.lean, Apache-2.0. -/

/-!
# Closure of the progression estimate in a moving dyadic block

Adapted from logtrusoul's Dyadic2kLitHighModulusGhClosure, Parts 005 and
006, revision ff8607e35d06ec684a7780f05b7d294d93a72f90 (Apache-2.0).

The principal term and the progression both refer to the actual target L.
The Heath-Brown truncation and the estimates for weighted sums use a single
upper endpoint H throughout the dyadic block.
-/

noncomputable section
namespace FIGold
open Finset Filter ArithmeticFunction Goldbach.Dyadic2k.HighModulus

private lemma mass_saving (hg : DirichletGRH) (J : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, Even L → 2 ≤ L → L ≤ 2 ^ k →
    ∀ (S : Finset ℕ) (c : ℕ → ℝ), S ⊆ Ioc 0 L →
      (∀ r ∈ S, |c r| ≤ (J + 1 : ℝ) * (r.divisors.card : ℝ) ^ J) →
      |weightedError S c (hbMass L)| ≤ ε * scale k := by
  obtain ⟨C, hC, hstep⟩ := hbNumer_bound hg
  filter_upwards [dyadic_divisor_bounded_conductor_component_saving J hC
    (η := 1/2) (by norm_num) he] with k hk L hL h₂ hLH S c hs hc
  let H : ℝ := (2 ^ k : ℕ)
  have h₁ : 1 ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
  have hLH' : (L : ℝ) ≤ H := by dsimp [H]; exact_mod_cast hLH
  let w := fun r => if r ∈ S then c r else 0
  have hw (r : ℕ) (_hr : r ∈ Ioc 0 L) : |w r| ≤ (J + 1 : ℝ) * (r.divisors.card : ℝ) ^ J := by
    unfold w
    split
    · exact hc _ (by assumption)
    · rw [abs_zero]; positivity
  have ht (r : ℕ) (hr : r ∈ Ioc 0 L) :
      |hbNumer L r| ≤ C * Real.sqrt H * Real.log H ^ 2 * conductorMass 1 r := by
    obtain ⟨hp, hu⟩ := mem_Ioc.mp hr
    have hm : conductorMass 1 r = 1 := by
      have hh : r.divisors.filter (fun d => d ≤ 1) = {1} := by
        ext d
        rw [mem_filter, mem_singleton]
        constructor
        · rintro ⟨hd, hd'⟩
          exact le_antisymm hd' (Nat.pos_of_mem_divisors hd)
        · rintro rfl
          exact ⟨Nat.mem_divisors.mpr ⟨one_dvd _, hp.ne'⟩, le_rfl⟩
      simp [conductorMass, hh]
    rw [hm, mul_one]
    apply (hstep h₂ hL hp hu).trans
    have hlog := Real.log_nonneg h₁
    gcongr
  have hv := hk L 1 w (hbNumer L) (by omega) (by norm_num) hw ht
  have hf : (Ioc 0 L).filter (fun r => r ∈ S) = S := by
    rw [filter_mem_eq_inter, inter_eq_right.mpr hs]
  simp only [w, ite_mul, zero_mul, ite_div, zero_div, ← sum_filter, hf] at hv
  simpa only [weightedError, hbMass, hbNumer, mul_div_assoc] using hv

private lemma progression_eq_tuples {H L r : ℕ} (hLH : L ≤ H) (hr : Nat.Coprime L r) :
    progressionError L r = 2 * apPair H L r - apQuad H L r + hbMass L r := by
  have he : progressionError L r = apCentered L r vonMangoldt + hbMass L r := by
    unfold progressionError apCentered apKernel hbKernel hbMass
    simp only [ite_eq_left hr, mul_sub, sum_sub_distrib, mul_ite, mul_one, mul_zero,
      ← sum_filter, filter_filter, ← sum_mul, div_eq_mul_inv]
    ring
  rw [he]
  congr 1
  unfold apPair apQuad apCentered
  dsimp only
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun n hn => ?_
  have hnH := (mem_Ico.mp (mem_filter.mp hn).1).2.le.trans hLH
  rw [vonMangoldt_eq_hbTwo_sqrt hnH]
  simp only [hbTwo, sub_apply, add_apply]
  ring

private lemma center_zero {L r : ℕ} {F : ArithmeticFunction ℝ} (hr : ¬ Nat.Coprime L r) :
    apCentered L r F = 0 := by
  unfold apCentered
  refine sum_eq_zero fun n _ => ?_
  rw [apKernel, ite_eq_right hr, mul_zero]

private lemma weighted_eq_tuples {H L : ℕ} (hLH : L ≤ H) (T : Finset ℕ) (c : ℕ → ℝ) :
    weightedError (T.filter (fun r => Nat.Coprime L r)) c (progressionError L) =
      2 * weightedError T c (apPair H L) - weightedError T c (apQuad H L) +
        weightedError (T.filter (fun r => Nat.Coprime L r)) c (hbMass L) := by
  unfold weightedError
  rw [sum_filter, sum_filter, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun r _ => ?_
  by_cases h : Nat.Coprime L r
  · rw [ite_eq_left h, ite_eq_left h, progression_eq_tuples hLH h]
    ring
  · have hp : apPair H L r = 0 := center_zero h
    have hq : apQuad H L r = 0 := center_zero h
    rw [ite_eq_right h, ite_eq_right h, hp, hq]
    ring

private lemma block_large {k : ℕ} (hk : 4 ≤ k) : 16 ≤ (2 : ℕ)^k :=
  Nat.pow_le_pow_right (by decide : 0 < 2) hk

private lemma hbD_le_target {k L : ℕ} (hk : 4 ≤ k) (hl : 2 ^ k ≤ 2 * L) : hbD k ≤ L := by
  let H : ℝ := (2 ^ k : ℕ)
  have h₁₆ : 16 ≤ H := by dsimp [H]; exact_mod_cast block_large hk
  have h₁ : 1 ≤ H := by linarith
  have hH := zero_lt_one.trans_le h₁
  have hroot : 2 ≤ H ^ (1/4 : ℝ) := by
    rw [one_div, Real.le_rpow_inv_iff_of_pos (by norm_num) hH.le (by norm_num)]
    norm_num
    exact h₁₆
  have hd : (hbD k : ℝ) ≤ H ^ (3/4 : ℝ) :=
    (Nat.floor_le (Real.rpow_nonneg hH.le (14/25))).trans
      (Real.rpow_le_rpow_of_exponent_le h₁ (by norm_num))
  have hprod : 2 * (hbD k : ℝ) ≤ H := by
    calc
      _ ≤ H ^ (1/4 : ℝ) * H ^ (3/4 : ℝ) := mul_le_mul hroot hd (by positivity) (by positivity)
      _ = H := by rw [← Real.rpow_add hH, show (1/4 : ℝ) + 3/4 = 1 by norm_num, Real.rpow_one]
  have hprod' : 2 * hbD k ≤ 2 ^ k := by dsimp [H] at hprod; exact_mod_cast hprod
  omega

private lemma above_eq (k L : ℕ) :
    (largeMods k L).filter (fun r => hbT k < r) =
      (highModuliAbove (49999/100000) k).filter (fun r => Nat.Coprime L r) := by
  ext r
  constructor
  · intro h
    obtain ⟨hr, ht⟩ := mem_filter.mp h
    obtain ⟨hh, hc⟩ := mem_filter.mp hr
    obtain ⟨hI, ho⟩ := mem_filter.mp hh
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨ht, (mem_Ioc.mp hI).2⟩, ho⟩, hc⟩
  · intro h
    obtain ⟨hr, hc⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨(hb_modulus_ranges k).2.2 hr, hc⟩,
      (mem_Ioc.mp (mem_filter.mp hr).1).1⟩

/-- The short interval left by the internal cutoff is treated by
the estimate for moduli below the square root. -/
theorem high_of_tuples (hp : APSaving apPair) (hq : APSaving apQuad) : HighStatement := by
  intro hg J ε hε
  have he : 0 < ε / 5 := by positivity
  filter_upwards [hp hg J _ he, hq hg J _ he, mass_saving hg J he, small_error hg J _ he,
    eventually_ge_atTop 4] with k h₂ h₄ hm hlo hk
  intro L hL hl hu c hc
  let H : ℕ := 2 ^ k
  let T := highModuliAbove (49999 / 100000) k
  let S := T.filter (fun r => Nat.Coprime L r)
  let R := (largeMods k L).filter (fun r => ¬ hbT k < r)
  have hs : S ⊆ Ioc 0 L := by
    intro r hr
    have hI := mem_Ioc.mp (mem_filter.mp (mem_filter.mp hr).1).1
    exact mem_Ioc.mpr ⟨Nat.zero_lt_of_lt hI.1, hI.2.trans (hbD_le_target hk hl)⟩
  have hpair : |weightedError T c (apPair H L)| ≤ ε / 5 * scale k := h₂ L hL hl hu c hc
  have hquad : |weightedError T c (apQuad H L)| ≤ ε / 5 * scale k := h₄ L hL hl hu c hc
  have hmass : |weightedError S c (hbMass L)| ≤ ε / 5 * scale k := by
    have hL₂ : 2 ≤ L := by have := block_large hk; omega
    exact hm L hL hL₂ hu S c hs
      (fun r hr => hc.1 r ((hb_modulus_ranges k).2.2 (mem_filter.mp hr).1))
  have hlow : |weightedError R c (progressionError L)| ≤ ε / 5 * scale k := by
    refine hlo L hL hl hu R c ?_ ?_
    · intro r hr
      obtain ⟨hlarge, ht⟩ := mem_filter.mp hr
      obtain ⟨hhigh, hcop⟩ := mem_filter.mp hlarge
      obtain ⟨hI, ho⟩ := mem_filter.mp hhigh
      exact ⟨Nat.zero_lt_of_lt (mem_Ioc.mp hI).1, ho, hcop, le_of_not_gt ht⟩
    · exact fun r hr => hc.1 r (mem_filter.mp (mem_filter.mp hr).1).1
  have hdecomp : weightedError (largeMods k L) c (progressionError L) =
      weightedError S c (progressionError L) + weightedError R c (progressionError L) := by
    have h := sum_filter_add_sum_filter_not (largeMods k L) (fun r => hbT k < r)
      (fun r => c r * progressionError L r)
    rw [above_eq] at h
    exact h.symm
  dsimp only [S] at hdecomp
  rw [weighted_eq_tuples hu T c] at hdecomp
  rw [hdecomp, abs_le]
  rw [abs_le] at hpair hquad hmass hlow
  dsimp only [S, H] at hpair hquad hmass
  constructor <;> linarith only [hpair.1, hpair.2, hquad.1, hquad.2, hmass.1, hmass.2,
    hlow.1, hlow.2]

end FIGold
