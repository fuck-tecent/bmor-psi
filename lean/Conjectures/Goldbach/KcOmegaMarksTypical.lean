import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Conjectures.Goldbach.KcOmegaMarksTypicalAux

def InBand (lam : ℝ) (i p : ℕ) : Prop :=
  Real.exp (((2 : ℕ)^(i-1) : ℝ) * lam) < (p : ℝ) ∧
    (p : ℝ) ≤ Real.exp (((2 : ℕ)^i : ℝ) * lam)

private theorem pow_band_mono {i j : ℕ} (h : i ≤ j) :
    ((2 : ℕ)^i : ℝ) ≤ ((2 : ℕ)^j : ℝ) := by
  exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) h

private theorem band_not_lt {lam : ℝ} {i j p : ℕ} (hlam : 1 ≤ lam)
    (hp : InBand lam i p) (hp' : InBand lam j p) (hlt : i < j) : False := by
  have hpow := pow_band_mono (by omega : i ≤ j - 1)
  have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hpow (by linarith : 0 ≤ lam))
  exact (hp.2.trans hexp).not_gt hp'.1

theorem band_unique {lam : ℝ} {i j p : ℕ} (hlam : 1 ≤ lam) (_hi : 1 ≤ i) (_hj : 1 ≤ j)
    (hp : InBand lam i p) (hp' : InBand lam j p) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact (band_not_lt hlam hp hp' h).elim
  · exact h
  · exact (band_not_lt hlam hp' hp h).elim

theorem band_gap {lam : ℝ} {i j p p' : ℕ} (hlam : 1 ≤ lam) (hi : 1 ≤ i) (_hj : 1 ≤ j)
    (hpp : p < p') (hp : InBand lam i p) (hp' : InBand lam j p')
    (hlog : 8 * Real.log (p : ℝ) ≤ Real.log (p' : ℝ)) : i + 3 ≤ j := by
  by_contra! h
  have hp0 : 0 < (p : ℝ) := (Real.exp_pos _).trans hp.1
  have hp'0 : 0 < (p' : ℝ) := hp0.trans (by exact_mod_cast hpp)
  have hlo := (Real.lt_log_iff_exp_lt hp0).2 hp.1
  have hhi := (Real.log_le_iff_le_exp hp'0).2 hp'.2
  have hpow := pow_band_mono (by omega : j ≤ (i - 1) + 3)
  rw [pow_add] at hpow
  norm_num at hpow
  have hbound := mul_le_mul_of_nonneg_right hpow (by linarith : 0 ≤ lam)
  norm_num at hlo hhi
  linarith only [hlo, hhi, hlog, hbound]

noncomputable def greedy (H : Finset ℕ) (t : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) (sInf {h : ℕ | h ∈ H})
    (fun _ gt => sInf {h : ℕ | h ∈ H ∧ gt + 3 ≤ h}) t

theorem hit_of_card {H : Finset ℕ} {k : ℕ} (hcard : k ≤ H.card)
    (hsep : ∀ i ∈ H, ∀ j ∈ H, i < j → i + 3 ≤ j) :
    ∀ t ∈ Finset.range k, greedy H t ∈ H := by
  let e := H.orderEmbOfFin rfl
  have hemem (i : Fin H.card) : e i ∈ H := H.orderEmbOfFin_mem rfl i
  have go (t : ℕ) (ht : t < H.card) : greedy H t ∈ H ∧ greedy H t ≤ e ⟨t, ht⟩ := by
    induction t with
    | zero =>
      have h := hemem ⟨0, ht⟩
      exact ⟨Nat.sInf_mem (s := {h : ℕ | h ∈ H}) ⟨_, h⟩, Nat.sInf_le (s := {h : ℕ | h ∈ H}) h⟩
    | succ t ih =>
      have ht' : t < H.card := by omega
      obtain ⟨hm,hle⟩ := ih ht'
      let j : Fin H.card := ⟨t + 1, ht⟩
      have hj : e ⟨t, ht'⟩ < e j := e.strictMono (show (⟨t, ht'⟩ : Fin H.card) < j from Nat.lt_succ_self t)
      let S : Set ℕ := {h | h ∈ H ∧ greedy H t + 3 ≤ h}
      have hS : e j ∈ S := ⟨hemem j, hsep _ hm _ (hemem j) (hle.trans_lt hj)⟩
      have hf : sInf S ∈ S := Nat.sInf_mem ⟨_, hS⟩
      exact ⟨hf.1, Nat.sInf_le hS⟩
  intro t ht
  exact (go t ((Finset.mem_range.mp ht).trans_le hcard)).1

theorem card_of_hit {H : Finset ℕ} {k : ℕ} (hz : 0 ∉ H)
    (hhit : ∀ t ∈ Finset.range k, greedy H t ∈ H) : k ≤ H.card := by
  cases k with
  | zero => exact Nat.zero_le _
  | succ k =>
    let f (i : Fin (k+1)) : H := ⟨greedy H i, hhit _ (Finset.mem_range.mpr i.isLt)⟩
    have hf : StrictMono f := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      let S : Set ℕ := {h | h ∈ H ∧ greedy H i + 3 ≤ h}
      have hmem : sInf S ∈ H := hhit (i + 1 : ℕ) (Finset.mem_range.mpr (by have := i.isLt; omega))
      have hne : S.Nonempty := by
        by_contra he
        rw [Set.not_nonempty_iff_eq_empty.mp he, Nat.sInf_empty] at hmem
        exact hz hmem
      have hs : sInf S ∈ S := Nat.sInf_mem hne
      change greedy H i < sInf S
      exact (by have := hs.2; omega)
    simpa only [Fintype.card_fin, Fintype.card_coe] using Fintype.card_le_of_injective f hf.injective

theorem blocks_le_union (H U : Finset ℕ) (A : ℕ → Finset ℕ)
    (hne : ∀ i ∈ H, (A i).Nonempty) (hsub : ∀ i ∈ H, A i ⊆ U)
    (hdis : ∀ i ∈ H, ∀ j ∈ H, i ≠ j → Disjoint (A i) (A j)) :
    H.card ≤ U.card := by
  have hp : (H : Set ℕ).PairwiseDisjoint A := fun i hi j hj hij => hdis i hi j hj hij
  calc
    H.card = ∑ _i ∈ H, 1 := by simp
    _ ≤ ∑ i ∈ H, (A i).card :=
      Finset.sum_le_sum fun i hi => Finset.one_le_card.mpr (hne i hi)
    _ = (H.biUnion A).card := (Finset.card_biUnion hp).symm
    _ ≤ U.card := Finset.card_le_card (by
      intro a ha
      obtain ⟨i, hi, hai⟩ := Finset.mem_biUnion.mp ha
      exact hsub i hi hai)

theorem cover_le_blocks (H S : Finset ℕ) (A : ℕ → Finset ℕ)
    (hcover : ∀ a ∈ S, ∃ i ∈ H, a ∈ A i) (hsmall : ∀ i ∈ H, (A i).card ≤ 1) :
    S.card ≤ H.card := by
  calc
    S.card ≤ (H.biUnion A).card :=
      Finset.card_le_card (fun a ha => Finset.mem_biUnion.mpr (hcover a ha))
    _ ≤ ∑ i ∈ H, (A i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ H, 1 := Finset.sum_le_sum hsmall
    _ = H.card := by simp

end Conjectures.Goldbach.KcOmegaMarksTypicalAux

theorem Conjectures.Goldbach.KcOmegaMarksTypical : (by
  classical
  exact
    ∀ (b : ℤ) (lam : ℝ) (B k : ℕ) (W Wp : Finset ℕ), b ≠ 0 → 1 ≤ lam → 1 ≤ k → k ≤ B →
      let P : ℕ → Finset ℕ := fun i => (Finset.range (Nat.floor (Real.exp (((2:ℕ)^i : ℝ) * lam)) + 1)).filter (fun p => Nat.Prime p ∧ Real.exp (((2:ℕ)^(i-1) : ℝ) * lam) < (p:ℝ) ∧ (p:ℝ) ≤ Real.exp (((2:ℕ)^i : ℝ) * lam) ∧ ¬ ((p:ℤ) ∣ b))
      let omega : ℕ → ℕ → ℕ := fun i n => ((Finset.range (n+1)).filter (fun p => Nat.Prime p ∧ Real.exp (((2:ℕ)^(i-1) : ℝ) * lam) < (p:ℝ) ∧ (p:ℝ) ≤ Real.exp (((2:ℕ)^i : ℝ) * lam) ∧ ¬ ((p:ℤ) ∣ b) ∧ p ∣ n)).card
      let Hn : ℕ → Finset ℕ := fun n => (Finset.Icc 1 B).filter (fun i => 1 ≤ omega i n)
      let gr : ℕ → ℕ → ℕ := fun n t => Nat.rec (motive := fun _ => ℕ) (sInf {h : ℕ | h ∈ Hn n}) (fun t' gt => sInf {h : ℕ | h ∈ Hn n ∧ gt + 3 ≤ h}) t
      (∀ p ∈ W, ∃ i, 1 ≤ i ∧ i ≤ B ∧ p ∈ P i) →
      (∀ p : ℕ, (∃ i, 1 ≤ i ∧ i ≤ B ∧ p ∈ P i) → p ∈ Wp) →
      (∀ d : ℕ, 1 ≤ d → Squarefree d → (d.primeFactors.filter (fun p => p ∈ W)).card ≥ k → (∀ p ∈ d.primeFactors, ∀ p' ∈ d.primeFactors, p ∈ Wp → p' ∈ Wp → p < p' → 8 * Real.log (p:ℝ) ≤ Real.log (p':ℝ)) → (∀ i ∈ Finset.range k, gr d i ∈ Hn d) ∧ (∀ i ∈ Finset.Icc 1 B, omega i d ≤ 1)) ∧
      (∀ d : ℕ, 1 ≤ d → (∀ i ∈ Finset.range k, gr d i ∈ Hn d) → (d.primeFactors.filter (fun p => p ∈ Wp)).card ≥ k)) := by
  classical
  intro b lam B k W Wp _ hlam _ _ P omega Hn gr hW hWp
  let A (d i : ℕ) := (Finset.range (d + 1)).filter (fun p : ℕ =>
    p.Prime ∧ Real.exp (((2 : ℕ) ^ (i - 1) : ℝ) * lam) < (p : ℝ) ∧
    (p : ℝ) ≤ Real.exp (((2 : ℕ) ^ i : ℝ) * lam) ∧ ¬ ((p : ℤ) ∣ b) ∧ p ∣ d)
  have memA {d i p : ℕ} (hd : 1 ≤ d) :
      p ∈ A d i ↔ p ∈ d.primeFactors ∧ p ∈ P i := by
    simp only [A, P, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨_, hp, hlo, hhi, hcop, hdiv⟩
      exact ⟨Nat.mem_primeFactors.mpr ⟨hp, hdiv, by omega⟩,
        Nat.lt_succ_of_le (Nat.le_floor hhi), hp, hlo, hhi, hcop⟩
    · rintro ⟨hpd, _, hp, hlo, hhi, hcop⟩
      exact ⟨Nat.lt_succ_of_le (Nat.le_of_mem_primeFactors hpd), hp, hlo, hhi,
        hcop, Nat.dvd_of_mem_primeFactors hpd⟩
  have band {i p : ℕ} (hp : p ∈ P i) : Conjectures.Goldbach.KcOmegaMarksTypicalAux.InBand lam i p := by
    have h := (Finset.mem_filter.mp hp).2
    exact ⟨h.2.1, h.2.2.1⟩
  have memH {d i : ℕ} : i ∈ Hn d ↔ i ∈ Finset.Icc 1 B ∧ (A d i).Nonempty := by
    change i ∈ (Finset.Icc 1 B).filter (fun j => 1 ≤ (A d j).card) ↔ _
    rw [Finset.mem_filter, ← Finset.card_pos]
    exact and_congr_right (fun _ => by omega)
  have belongs {d i p : ℕ} (hd : 1 ≤ d) (hi : i ∈ Finset.Icc 1 B) (hp : p ∈ A d i) :
      p ∈ d.primeFactors.filter (fun q => q ∈ Wp) := by
    obtain ⟨hprime, hmarked⟩ := (memA hd).mp hp
    obtain ⟨hil, hih⟩ := Finset.mem_Icc.mp hi
    exact Finset.mem_filter.mpr ⟨hprime, hWp p ⟨i, hil, hih, hmarked⟩⟩
  constructor
  · intro d hd _ hcard hsep
    have gap {i j p q : ℕ} (hi : i ∈ Finset.Icc 1 B) (hj : j ∈ Finset.Icc 1 B)
        (hp : p ∈ A d i) (hq : q ∈ A d j) (hpq : p < q) : i + 3 ≤ j := by
      obtain ⟨hpd, hpW⟩ := Finset.mem_filter.mp (belongs hd hi hp)
      obtain ⟨hqd, hqW⟩ := Finset.mem_filter.mp (belongs hd hj hq)
      exact Conjectures.Goldbach.KcOmegaMarksTypicalAux.band_gap hlam (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hj).1 hpq
        (band ((memA hd).mp hp).2) (band ((memA hd).mp hq).2) (hsep p hpd q hqd hpW hqW hpq)
    have small {i : ℕ} (hi : i ∈ Finset.Icc 1 B) : (A d i).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro p hp q hq
      rcases lt_trichotomy p q with h | h | h
      · have := gap hi hi hp hq h
        omega
      · exact h
      · have := gap hi hi hq hp h
        omega
    have cover : ∀ p ∈ d.primeFactors.filter (fun q => q ∈ W), ∃ i ∈ Hn d, p ∈ A d i := by
      intro p hp
      obtain ⟨hpd, hpW⟩ := Finset.mem_filter.mp hp
      obtain ⟨i, hil, hih, hmarked⟩ := hW p hpW
      have hpi := (memA hd).mpr ⟨hpd, hmarked⟩
      exact ⟨i, memH.mpr ⟨Finset.mem_Icc.mpr ⟨hil, hih⟩, p, hpi⟩, hpi⟩
    have sepH : ∀ i ∈ Hn d, ∀ j ∈ Hn d, i < j → i + 3 ≤ j := by
      intro i hi j hj hij
      obtain ⟨hi', p, hp⟩ := memH.mp hi
      obtain ⟨hj', q, hq⟩ := memH.mp hj
      rcases lt_trichotomy p q with h | rfl | h
      · exact gap hi' hj' hp hq h
      · have := Conjectures.Goldbach.KcOmegaMarksTypicalAux.band_unique hlam (Finset.mem_Icc.mp hi').1 (Finset.mem_Icc.mp hj').1
          (band ((memA hd).mp hp).2) (band ((memA hd).mp hq).2)
        omega
      · have := gap hj' hi' hq hp h
        omega
    have hcount := Conjectures.Goldbach.KcOmegaMarksTypicalAux.cover_le_blocks (Hn d) _ (A d) cover (fun _ hi => small (memH.mp hi).1)
    exact ⟨Conjectures.Goldbach.KcOmegaMarksTypicalAux.hit_of_card (hcard.trans hcount) sepH, fun _ hi => small hi⟩
  · intro d hd hhit
    have hz : 0 ∉ Hn d := fun h => by
      have := (Finset.mem_Icc.mp (memH.mp h).1).1
      omega
    have disj : ∀ i ∈ Hn d, ∀ j ∈ Hn d, i ≠ j → Disjoint (A d i) (A d j) := by
      intro i hi j hj hne
      apply Finset.disjoint_left.mpr
      intro p hp hq
      exact hne (Conjectures.Goldbach.KcOmegaMarksTypicalAux.band_unique hlam (Finset.mem_Icc.mp (memH.mp hi).1).1
        (Finset.mem_Icc.mp (memH.mp hj).1).1 (band ((memA hd).mp hp).2) (band ((memA hd).mp hq).2))
    have hcount := Conjectures.Goldbach.KcOmegaMarksTypicalAux.blocks_le_union (Hn d) (d.primeFactors.filter (fun q => q ∈ Wp)) (A d)
      (fun _ hi => (memH.mp hi).2) (fun _ hi _ hp => belongs hd (memH.mp hi).1 hp) disj
    exact (Conjectures.Goldbach.KcOmegaMarksTypicalAux.card_of_hit (k := k) hz hhit).trans hcount
