import Conjectures.Goldbach.Anon03Single.AsDefs

/-!
SPDX-License-Identifier: Apache-2.0

Adapted from Goldbach-Proofs contributors, ChowlaReflectedExceptionalPairs,
in particular the count of small subsets. A single integer is sieved here.
We reserve a small logarithmic power for the number of possible sets of hits.
-/
noncomputable section
namespace ASingle.Atypical
open Finset Filter ChowlaPoolTypeI
open scoped Classical

def options (ε : ℝ) (H k : ℕ) : Finset (Finset ℕ) :=
  (range (poolB ε H)).powerset.filter fun S => S.card < 3*k

def remaining (ε : ℝ) (H : ℕ) (S : Finset ℕ) : Finset ℕ :=
  ((range (poolB ε H)) \ S).biUnion (poolH ε H)

private lemma card_subsets_lt (B m : ℕ) :
    ((Finset.range B).powerset.filter (fun S => S.card < m)).card ≤ m * (B + 1) ^ m := by
  have hsub : (Finset.range B).powerset.filter (fun S => S.card < m) ⊆
      (Finset.range m).biUnion (fun j => (Finset.range B).powersetCard j) := by
    intro S hS
    rcases Finset.mem_filter.mp hS with ⟨hpow, hlt⟩
    exact Finset.mem_biUnion.mpr ⟨S.card, Finset.mem_range.mpr hlt,
      Finset.mem_powersetCard.mpr ⟨Finset.mem_powerset.mp hpow, rfl⟩⟩
  calc
    ((Finset.range B).powerset.filter (fun S => S.card < m)).card
        ≤ ((Finset.range m).biUnion (fun j => (Finset.range B).powersetCard j)).card :=
          Finset.card_le_card hsub
    _ ≤ ∑ j ∈ Finset.range m, ((Finset.range B).powersetCard j).card := Finset.card_biUnion_le
    _ = ∑ j ∈ Finset.range m, B.choose j := by
          apply Finset.sum_congr rfl
          intro j _; rw [Finset.card_powersetCard, Finset.card_range]
    _ ≤ ∑ _j ∈ Finset.range m, (B + 1) ^ m := by
          apply Finset.sum_le_sum
          intro j hj
          have hjlt : j < m := Finset.mem_range.mp hj
          calc
            B.choose j ≤ B ^ j := Nat.choose_le_pow B j
            _ ≤ (B + 1) ^ j := Nat.pow_le_pow_left (Nat.le_succ B) j
            _ ≤ (B + 1) ^ m := Nat.pow_le_pow_right (Nat.succ_pos B) hjlt.le
    _ = m * (B + 1) ^ m := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

private theorem options_bound {ε : ℝ} (he : 0 < ε) (k : ℕ) :
    ∀ᶠ H : ℕ in atTop, (poolB ε H:ℝ) ≤ Real.log (Real.log H) →
      3 * ((options ε H k).card:ℝ) ≤ Real.log H ^ (ε/8) := by
  let m := 3*k
  obtain ⟨y, hy, hpoly⟩ := exp_rpow_beats_poly
    (C := 3 * (m:ℝ) * 2^m) (α := m) (c := ε/8) (β := 1)
    (by positivity) (by positivity) (by norm_num)
  have ht : Tendsto (fun H : ℕ => Real.log H) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_gt_atTop 0,
    (Real.tendsto_log_atTop.comp ht).eventually_ge_atTop y] with H hL hll hb
  let L := Real.log H
  change 0 < L at hL
  change y ≤ Real.log L at hll
  have hopt : ((options ε H k).card:ℝ) ≤ (m:ℝ) * ((poolB ε H:ℝ)+1)^m := by
    exact_mod_cast card_subsets_lt (poolB ε H) m
  have hr : (poolB ε H:ℝ) + 1 ≤ 2 * Real.log L := by
    change (poolB ε H:ℝ) ≤ Real.log L at hb
    linarith only [hb, hll, hy]
  have hmain := hpoly (Real.log L) hll
  rw [Real.rpow_one, Real.rpow_natCast, mul_comm (ε/8), ← Real.rpow_def_of_pos hL] at hmain
  calc
    _ ≤ 3 * ((m:ℝ) * (2 * Real.log L)^m) :=
      mul_le_mul_of_nonneg_left (hopt.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hr m) (by positivity))) (by norm_num)
    _ = 3 * (m:ℝ) * 2^m * (Real.log L)^m := by rw [mul_pow]; ring
    _ ≤ _ := hmain

private theorem pool_count {ε : ℝ} {H : ℕ} (he : 0 < ε) (he1 : ε < 1)
    (hl : 1 ≤ Real.log H) :
    (poolB ε H:ℝ) ≤ Real.log (Real.log H) ∧
    (1/2 - ε/4) * Real.log (Real.log H) - 1 ≤ (poolB ε H:ℝ) * Real.log 2 := by
  have ht := Real.log_nonneg hl
  have hlog2 : (1:ℝ)/2 ≤ Real.log 2 := by
    linarith only [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
  have hlog2' : Real.log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hpos : 0 < Real.log 2 := by linarith
  let A := (1/2 - ε/4) * Real.log (Real.log H)
  have hlo : A / Real.log 2 < (poolB ε H:ℝ) + 1 := Nat.lt_floor_add_one _
  have hhi : (poolB ε H:ℝ) ≤ A / Real.log 2 :=
    Nat.floor_le (div_nonneg (mul_nonneg (by linarith) ht) hpos.le)
  constructor
  · refine hhi.trans ((div_le_iff₀ hpos).mpr ?_)
    rw [mul_comm (Real.log (Real.log H))]
    exact mul_le_mul_of_nonneg_right (by linarith only [hlog2, he]) ht
  · have h := (div_lt_iff₀ hpos).mp hlo
    change A - 1 ≤ _
    linarith only [h, hlog2']

private theorem weight_bounds {ε : ℝ} {H k : ℕ} {S : Finset ℕ}
    (he : 0 < ε) (hH : 16 ≤ H)
    (hll : 3 * (k:ℝ) + 1 ≤ ε / 16 * Real.log (Real.log H))
    (hb : (poolB ε H:ℝ) ≤ Real.log (Real.log H))
    (hb' : (1/2 - ε/4) * Real.log (Real.log H) - 1 ≤ (poolB ε H:ℝ) * Real.log 2)
    (hm : ∀ j : ℕ, Real.log 2 - ε/16 ≤ ∑ p ∈ poolH ε H j, (1:ℝ)/p)
    (hm' : ∀ j : ℕ, (∑ p ∈ poolH ε H j, (1:ℝ)/p) ≤ 3)
    (hS : S ∈ options ε H k) :
    (1/2 - 3*ε/8) * Real.log (Real.log H) ≤ ∑ p ∈ remaining ε H S, (1:ℝ)/p ∧
    (∑ p ∈ remaining ε H S, (1:ℝ)/p) ≤ 3 * Real.log (Real.log H) := by
  let I := range (poolB ε H) \ S
  have hd : (I : Set ℕ).PairwiseDisjoint (poolH ε H) :=
    fun _ _ _ _ h => poolH_disjoint (by omega) h
  have hI : (I.card:ℝ) ≤ poolB ε H := by
    exact_mod_cast (card_le_card (show I ⊆ range (poolB ε H) from sdiff_subset)).trans_eq
      (card_range _)
  have hlo : (poolB ε H:ℝ) - 3 * (k:ℝ) ≤ I.card := by
    obtain ⟨hs, hsk⟩ := mem_filter.mp hS
    have hsub := mem_powerset.mp hs
    have hcard := card_le_card hsub
    unfold I
    rw [card_sdiff_of_subset hsub, Nat.cast_sub hcard, card_range]
    exact sub_le_sub_left (by exact_mod_cast hsk.le) _
  have hu : (I.card:ℝ) ≤ Real.log (Real.log H) := hI.trans hb
  unfold remaining
  rw [sum_biUnion hd]
  constructor
  · refine le_trans ?_ (sum_le_sum (s := I) (fun j _ => hm j))
    rw [sum_const, nsmul_eq_mul]
    have hlog := Real.log_pos (by norm_num : (1:ℝ) < 2)
    have hlog' : Real.log 2 ≤ 1 := by
      linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    have h₁ := mul_le_mul_of_nonneg_right hlo hlog.le
    have h₂ := mul_le_mul_of_nonneg_left hlog' (Nat.cast_nonneg (α := ℝ) k)
    have h₃ := mul_le_mul_of_nonneg_left hu (show 0 ≤ ε/16 by positivity)
    linarith only [h₁, h₂, h₃, hll, hb']
  · refine (sum_le_sum (s := I) fun j _ => hm' j).trans ?_
    rw [sum_const, nsmul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left hu (by norm_num)

private lemma remaining_bounds {ε : ℝ} {H q : ℕ}
    (he : 0 < ε) (he1 : ε < 1) (hH : 16 ≤ H) (hq : 1 ≤ q)
    (hq' : (q:ℝ) ≤ Real.exp ((Real.log H)^(ε/8))) (S : Finset ℕ) :
    (∀ p ∈ remaining ε H S, p.Prime ∧ q.Coprime p) ∧
    ((remaining ε H S).card:ℝ) ≤ Real.exp ((Real.log H)^((1:ℝ)/2-ε/8)) := by
  have facts (p : ℕ) (hp : p ∈ remaining ε H S) : p.Prime ∧
      (q:ℝ) < p ∧ (p:ℝ) ≤ Real.exp ((Real.log H)^((1:ℝ)/2-ε/8)) := by
    obtain ⟨j, hj, hpj⟩ := mem_biUnion.mp hp
    obtain ⟨hprime, _, hlo, hhi⟩ := poolH_mem_bounds he he1 hH
      (mem_range.mp (mem_sdiff.mp hj).1) hpj
    exact ⟨hprime, hq'.trans_lt hlo, hhi⟩
  constructor
  · intro p hp
    obtain ⟨hprime, hlt, _⟩ := facts p hp
    refine ⟨hprime, (hprime.coprime_iff_not_dvd.mpr ?_).symm⟩
    exact fun h => hlt.not_ge (Nat.cast_le.mpr (Nat.le_of_dvd hq h))
  · let z := Real.exp ((Real.log H)^((1:ℝ)/2-ε/8))
    have hs : remaining ε H S ⊆ Icc 1 ⌊z⌋₊ := by
      intro p hp
      obtain ⟨hprime, _, hle⟩ := facts p hp
      exact mem_Icc.mpr ⟨hprime.pos, Nat.le_floor hle⟩
    have hc : (remaining ε H S).card ≤ ⌊z⌋₊ :=
      (card_le_card hs).trans_eq (by simp)
    exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (Real.exp_nonneg _))

theorem pool_bounds {ε B : ℝ} (he : 0 < ε) (he1 : ε < 1) (k : ℕ)
    (hm : ∀ᶠ H : ℕ in atTop, ∀ j : ℕ, Real.log 2 - ε/16 ≤ ∑ p ∈ poolH ε H j, (1:ℝ)/p) :
    ∀ᶠ H : ℕ in atTop, 1 ≤ Real.log H ∧
      3 * ((options ε H k).card:ℝ) ≤ Real.log H ^ (ε/8) ∧
      ∀ q : ℕ, 1 ≤ q → (q:ℝ) ≤ (Real.log H)^B → ∀ S ∈ options ε H k,
        let P := remaining ε H S
        (∀ p ∈ P, p.Prime ∧ q.Coprime p) ∧
        (P.card:ℝ) ≤ Real.exp ((Real.log H)^((1:ℝ)/2-ε/8)) ∧
        (1/2 - 3*ε/8) * Real.log (Real.log H) ≤ ∑ p ∈ P, (1:ℝ)/p ∧
        (∑ p ∈ P, (1:ℝ)/p) ≤ 3 * Real.log (Real.log H) := by
  have hGRH : GoldbachQuasiRh.q7f (1 / 2 : ℝ) := fun Q _ χ z _ hpos hlt hzero =>
    (New.zeros_on_line New.grh Q χ z hpos hlt hzero).le
  obtain ⟨H₀, h₀, hm'⟩ := poolH_mertens hGRH he
  obtain ⟨L₀, hL₀, hpoly⟩ := exp_rpow_beats_poly
    (C := 1) (α := B) (c := 1) (β := ε/8) zero_le_one zero_lt_one (by positivity)
  have ht : Tendsto (fun H : ℕ => Real.log H) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht' : Tendsto (fun H : ℕ => ε/16 * Real.log (Real.log H)) atTop atTop :=
    (Real.tendsto_log_atTop.comp ht).const_mul_atTop (by positivity)
  filter_upwards [hm, eventually_ge_atTop H₀, ht.eventually_ge_atTop L₀,
    ht'.eventually_ge_atTop (3 * (k:ℝ) + 1), options_bound he k] with H hM hH hL hll hopt
  have hl : 1 ≤ Real.log H := by linarith only [hL, hL₀]
  obtain ⟨hb,hb'⟩ := pool_count he he1 hl
  refine ⟨hl, hopt hb, ?_⟩
  intro q hq hq' S hS
  have hq'' : (q:ℝ) ≤ Real.exp ((Real.log H)^(ε/8)) :=
    hq'.trans (by simpa only [one_mul] using hpoly (Real.log H) hL)
  have h16 := h₀.trans hH
  obtain ⟨hP, hc⟩ := remaining_bounds he he1 h16 hq hq'' S
  exact ⟨hP, hc, weight_bounds he h16 hll hb hb' hM (fun j => (hm' H hH j).2) hS⟩

end ASingle.Atypical
end
