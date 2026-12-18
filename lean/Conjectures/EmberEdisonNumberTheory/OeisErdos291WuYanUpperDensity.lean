import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisErdos291SteinerbergerCriterion.Defs
import Conjectures.EmberEdisonNumberTheory.OeisErdos291FinitePrimeProduct
import Conjectures.EmberEdisonNumberTheory.OeisErdos291PrimeLogRatios
import Conjectures.EmberEdisonNumberTheory.OeisErdos291PrimePowerAlignment
import Conjectures.EmberEdisonNumberTheory.OeisErdos291PrimePowerCounting

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://doi.org/10.5802/crmath.282
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisErdos291WuYanUpperDensity : (Filter.limsup (fun N : ℕ =>
  (((((Finset.Icc 1 N).filter (fun n =>
    1 < Nat.gcd (EmberEdison.WuYan.a n) (EmberEdison.WuYan.L n))).card : ℝ) /
    (N : ℝ) : ℝ) : EReal)) Filter.atTop = 1) := by
  let good (n : ℕ) : Prop := 1 < Nat.gcd (EmberEdison.WuYan.a n) (EmberEdison.WuYan.L n)
  let s (N : ℕ) := (Finset.Icc 1 N).filter good
  let d (N : ℕ) : ℝ := ((s N).card : ℝ) / (N : ℝ)
  let u (N : ℕ) : EReal := (d N : EReal)
  have hd (N : ℕ) : 0 ≤ d N ∧ d N ≤ 1 := by
    constructor
    · dsimp [d]
      positivity
    · by_cases hN : N = 0
      · simp [d, hN]
      · have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
        have hcard : (s N).card ≤ N := by
          have h := Finset.card_le_card (Finset.filter_subset good (Finset.Icc 1 N))
          simpa [s] using h
        have hcast : ((s N).card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hcard
        exact (div_le_iff₀ hNpos).mpr (by simpa using hcast)
  have frequent_near_one (ε : ℝ) (hε : 0 < ε) (N : ℕ) :
      ∃ X : ℕ, N ≤ X ∧ 1 - ε ≤ d X := by
    let δ := ε / 4
    have hδ : 0 < δ := by dsimp [δ]; positivity
    obtain ⟨m, p, hpInj, hp, hprod⟩ := Conjectures.EmberEdisonNumberTheory.OeisErdos291FinitePrimeProduct δ hδ
    let P (i : ℕ) : ℕ := if h : i < m then p ⟨i, h⟩ else 2
    have hP (i : ℕ) : 2 ≤ P i := by
      unfold P
      split
      · exact le_trans (by decide : 2 ≤ 3) (hp _).2
      · exact le_rfl
    let r (i : ℕ) : ℝ := 1 - 1 / (P i : ℝ)
    have hrpos (i : ℕ) : 0 < r i := by
      have hi : (2 : ℝ) ≤ (P i : ℝ) := by exact_mod_cast hP i
      have hpos : (0 : ℝ) < (P i : ℝ) := by linarith
      have hdiv : (1 : ℝ) / (P i : ℝ) < 1 :=
        (div_lt_iff₀ hpos).mpr (by linarith)
      exact sub_pos.mpr hdiv
    have hrle (i : ℕ) : r i ≤ 1 := by
      dsimp [r]
      exact sub_le_self _ (by positivity)
    let R (i : ℕ) : ℝ := ∏ j ∈ Finset.Ico i m, r j
    have hRpos (i : ℕ) : 0 < R i := Finset.prod_pos fun j _ => hrpos j
    have hRle (i : ℕ) : R i ≤ 1 :=
      Finset.prod_le_one₀ (fun j _ => (hrpos j).le) (fun j _ => hrle j)
    have hRend (i : ℕ) (hi : m ≤ i) : R i = 1 := by
      simp only [R, Finset.Ico_eq_empty_of_le hi, Finset.prod_empty]
    have hRstep (i : ℕ) (hi : i < m) : R i = r i * R (i + 1) :=
      Finset.prod_eq_prod_Ico_succ_bot hi r
    have hRmono : Monotone R := by
      apply monotone_nat_of_le_succ
      intro i
      by_cases hi : i < m
      · rw [hRstep i hi]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (hrle i) (hRpos (i + 1)).le
      · rw [hRend i (by omega), hRend (i + 1) (by omega)]
    have hR0 : R 0 < δ := by
      have hs : Finset.Ico (0 : ℕ) m = Finset.range m := by
        ext i
        simp
      unfold R
      rw [hs, Finset.prod_range]
      simpa only [r, P, dif_pos, Fin.is_lt] using hprod
    let c (i : Fin m) := R (i.val + 1)
    have hp2 (i : Fin m) : p i ≠ 2 := by have := (hp i).2; omega
    have hpmin (i : Fin m) : 2 ≤ p i := le_trans (by decide : 2 ≤ 3) (hp i).2
    have hind := Conjectures.EmberEdisonNumberTheory.OeisErdos291PrimeLogRatios p hpInj (fun i => (hp i).1) hp2
    let η := ε / (8 * ((m : ℝ) + 1))
    have hη : 0 < η := by dsimp [η]; positivity
    obtain ⟨B, hB⟩ := exists_nat_gt (((m : ℝ) + 1) / δ)
    obtain ⟨q, e, hq, he⟩ :=
      Conjectures.EmberEdisonNumberTheory.OeisErdos291PrimePowerAlignment p c hpmin (fun i => hRpos _) hind η hη (max N B)
    let X : ℕ := 2 ^ q
    have hqX : q < X := Nat.lt_two_pow_self
    have hNX : N ≤ X := by omega
    have hBX : (B : ℝ) < (X : ℝ) := by
      exact_mod_cast (show B < X by omega)
    have hXpos : (0 : ℝ) < (X : ℝ) := by
      exact_mod_cast (show 0 < X by omega)
    have hpowcast : (X : ℝ) = (2 : ℝ) ^ q := by simp [X]
    let x (i : ℕ) := R i * (X : ℝ)
    let E (i : ℕ) : ℕ := if h : i < m then e ⟨i, h⟩ else 0
    have hxpos (i : ℕ) : 0 < x i := mul_pos (hRpos i) hXpos
    have hxmono : Monotone x := fun _ _ hij =>
      mul_le_mul_of_nonneg_right (hRmono hij) hXpos.le
    have hxend : x m = (X : ℝ) := by simp [x, hRend m le_rfl]
    have hxrec (i : ℕ) (hi : i < m) : x i = r i * x (i + 1) := by
      dsimp only [x]
      rw [hRstep i hi, mul_assoc]
    have hblock (i : ℕ) (hi : i < m) : (P i).Prime ∧ Odd (P i) ∧ 0 < E i := by
      let j : Fin m := ⟨i, hi⟩
      have hprime := (hp j).1
      simpa only [P, E, dif_pos hi] using
        And.intro hprime ⟨hprime.odd_of_ne_two (hp2 j), (he j).1⟩
    have herr (i : ℕ) (hi : i < m) :
        |(P i : ℝ) ^ (E i + 1) - x (i + 1)| ≤ η * (X : ℝ) := by
      let j : Fin m := ⟨i, hi⟩
      have hj := (he j).2
      have hrx : R (i + 1) * (X : ℝ) ≤ (X : ℝ) := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (hRle (i + 1)) hXpos.le
      calc
        |(P i : ℝ) ^ (E i + 1) - x (i + 1)| ≤ η * x (i + 1) := by
          simpa only [P, E, dif_pos hi, x, c, j, hpowcast] using hj.le
        _ ≤ η * (X : ℝ) := mul_le_mul_of_nonneg_left hrx hη.le
    have hcount := Conjectures.EmberEdisonNumberTheory.OeisErdos291PrimePowerCounting m X x P E (η * (X : ℝ))
      (hxmono.monotoneOn (Set.Iic m)) (hxpos 0).le hxend hblock hxrec herr
    change (X : ℝ) - x 0 ≤
      (((Finset.Ico ⌈x 0⌉₊ X).filter good).card : ℝ) +
      2 * (m : ℝ) * (η * (X : ℝ)) + (m : ℝ) + 1 at hcount
    have hsub : ((Finset.Ico ⌈x 0⌉₊ X).filter good) ⊆ s X := by
      intro n hn
      obtain ⟨hn, hnGood⟩ := Finset.mem_filter.mp hn
      obtain ⟨hnLeft, hnRight⟩ := Finset.mem_Ico.mp hn
      have hceil : 1 ≤ ⌈x 0⌉₊ := Nat.ceil_pos.mpr (hxpos 0)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hceil.trans hnLeft, hnRight.le⟩, hnGood⟩
    have hcard : (((Finset.Ico ⌈x 0⌉₊ X).filter good).card : ℝ) ≤ ((s X).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have hxsmall : x 0 < δ * (X : ℝ) := mul_lt_mul_of_pos_right hR0 hXpos
    have hconstant : (m : ℝ) + 1 < δ * (X : ℝ) := by
      have h := (div_lt_iff₀ hδ).mp (hB.trans hBX)
      simpa only [mul_comm] using h
    have hηsmall : 2 * (m : ℝ) * η ≤ δ := by
      dsimp only [η, δ]
      rw [← mul_div_assoc]
      apply (div_le_iff₀ (show 0 < 8 * ((m : ℝ) + 1) by positivity)).mpr
      nlinarith only [hε]
    have herror : 2 * (m : ℝ) * (η * (X : ℝ)) ≤ δ * (X : ℝ) := calc
      _ = (2 * (m : ℝ) * η) * (X : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hηsmall hXpos.le
    refine ⟨X, hNX, (le_div_iff₀ hXpos).mpr ?_⟩
    dsimp only [δ] at hxsmall hconstant herror
    nlinarith only [hcount, hcard, hxsmall, hconstant, herror, mul_pos hε hXpos]
  change Filter.limsup u Filter.atTop = (1 : EReal)
  have hzero (N : ℕ) : (0 : EReal) ≤ u N :=
    EReal.coe_le_coe_iff.mpr (hd N).1
  have hone (N : ℕ) : u N ≤ (1 : EReal) :=
    EReal.coe_le_coe_iff.mpr (hd N).2
  apply le_antisymm
  · exact Filter.limsup_le_of_le (Filter.isCoboundedUnder_le_of_le Filter.atTop hzero)
      (Filter.Eventually.of_forall hone)
  · apply Filter.le_limsup_of_le (Filter.isBoundedUnder_of ⟨1, hone⟩)
    intro b hb
    induction b using EReal.rec with
    | bot =>
      obtain ⟨n, hn⟩ := hb.exists
      exact False.elim ((EReal.bot_lt_coe (d n)).not_ge hn)
    | coe b =>
      change ((1 : ℝ) : EReal) ≤ (b : EReal)
      apply EReal.coe_le_coe_iff.mpr
      by_contra! h
      have hf : Filter.Frequently (fun n => 1 - (1 - b) / 2 ≤ d n) Filter.atTop :=
        Filter.frequently_atTop.mpr (frequent_near_one ((1 - b) / 2) (by linarith))
      obtain ⟨n, hn, hnb⟩ := (hf.and_eventually hb).exists
      have hdn : d n ≤ b := EReal.coe_le_coe_iff.mp hnb
      linarith
    | top => exact le_top
