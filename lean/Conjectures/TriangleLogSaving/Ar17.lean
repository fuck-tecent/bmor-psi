import Mathlib

namespace BinarySwitch

open Finset

private def ker (R I : Finset ℕ) (a : ℕ → ℕ → ℕ) :=
  I.powerset.filter fun V => ∀ q ∈ R, (∑ j ∈ V, a q j) % 2 = 0

private theorem charSum (R : Finset ℕ) (f : ℕ → ℕ) :
    (∑ U ∈ R.powerset, (-1 : ℤ) ^ (∑ q ∈ U, f q)) =
      if ∀ q ∈ R, f q % 2 = 0 then (2:ℤ) ^ R.card else 0 := by
  simp only [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_one_add]
  split
  · rename_i h
    rw [← Finset.prod_const]
    refine Finset.prod_congr rfl fun q hq => ?_
    rw [(Nat.even_iff.mpr (h q hq)).neg_one_pow]
    norm_num
  · rename_i h
    push Not at h
    obtain ⟨q, hq, ho⟩ := h
    apply Finset.prod_eq_zero hq
    rw [(Nat.odd_iff.mpr (show f q % 2 = 1 by omega)).neg_one_pow]
    simp

private theorem doubleSum (R I : Finset ℕ) (a : ℕ → ℕ → ℕ) :
    (∑ V ∈ I.powerset, ∑ U ∈ R.powerset, (-1 : ℤ) ^ (∑ q ∈ U, ∑ j ∈ V, a q j)) =
      ((ker R I a).card : ℤ) * 2 ^ R.card := by
  unfold ker
  simp_rw [charSum]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

private theorem duality (R I : Finset ℕ) (a : ℕ → ℕ → ℕ) :
    (ker R I a).card * 2 ^ R.card = (ker I R (fun j q => a q j)).card * 2 ^ I.card := by
  have he : ((ker R I a).card : ℤ) * 2 ^ R.card =
      ((ker I R (fun j q => a q j)).card : ℤ) * 2 ^ I.card := by
    rw [← doubleSum, ← doubleSum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun U _ => Finset.sum_congr rfl fun V _ => ?_
    rw [Finset.sum_comm]
  exact_mod_cast he

private theorem trivial (R I : Finset ℕ) (a : ℕ → ℕ → ℕ) :
    (ker R I a).card = 1 ↔ ∀ V ∈ ker R I a, V = ∅ := by
  have h : ∅ ∈ ker R I a := by simp [ker]
  constructor
  · intro hc V hv
    obtain ⟨W, hw⟩ := Finset.card_eq_one.mp hc
    rw [hw, Finset.mem_singleton] at hv h
    exact hv.trans h.symm
  · intro he
    rw [show ker R I a = {∅} from by
      ext V
      rw [Finset.mem_singleton]
      exact ⟨he V, fun eq => eq.symm ▸ h⟩]
    exact Finset.card_singleton _

private theorem dual_trivial (R I : Finset ℕ) (a : ℕ → ℕ → ℕ) (hRI : R.card = I.card)
    (h : ∀ V ∈ ker R I a, V = ∅) : ∀ U ∈ ker I R (fun j q => a q j), U = ∅ := by
  have hd := duality R I a
  rw [hRI, (trivial R I a).mpr h] at hd
  exact (trivial _ _ _).mp (mul_right_cancel₀ (by positivity) hd.symm)

private theorem restricted (R I F : Finset ℕ) (a : ℕ → ℕ → ℕ)
    (hRI : R.card = I.card) (hF : F ⊆ R)
    (h : ∀ U ∈ ker I R (fun j q => a q j), Disjoint U F → U = ∅) :
    (ker (R \ F) I a).card = 2 ^ F.card := by
  have ht : (ker I (R \ F) (fun j q => a q j)).card = 1 := by
    apply (trivial _ _ _).mpr
    intro U hU
    obtain ⟨hs, hw⟩ := Finset.mem_filter.mp hU
    obtain ⟨hh, hd⟩ := Finset.subset_sdiff.mp (Finset.mem_powerset.mp hs)
    exact h U (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hh, hw⟩) hd
  have he := duality (R \ F) I a
  rw [ht, one_mul, ← hRI, ← Finset.card_sdiff_add_card_eq_card hF, pow_add, mul_comm] at he
  exact mul_left_cancel₀ (by positivity) he

private theorem main (R I F : Finset ℕ) (a : ℕ → ℕ → ℕ) (b : ℕ → ℕ)
    (hRI : R.card = I.card) (hF : F ⊆ R) (hK : (ker R I a).card = 2 ^ F.card) :
    (∀ V ∈ I.powerset, (∀ q ∈ R, (∑ j ∈ V, a (if q ∈ F then b q else q) j) % 2 = 0) → V = ∅) ↔
      ((∀ U ∈ ker I R (fun j q => a q j), Disjoint U F → U = ∅) ∧
       (∀ V ∈ ker R I a, (∀ q ∈ F, (∑ j ∈ V, a (b q) j) % 2 = 0) → V = ∅)) := by
  constructor
  · intro hs
    constructor
    · intro U hU hd
      let d : ℕ → ℕ → ℕ := fun q j => a (if q ∈ F then b q else q) j
      have hf : ∀ V ∈ ker R I d, V = ∅ := by
        intro V hV
        obtain ⟨hv, hw⟩ := Finset.mem_filter.mp hV
        exact hs V hv hw
      apply dual_trivial R I d hRI hf U
      obtain ⟨hu, hw⟩ := Finset.mem_filter.mp hU
      refine Finset.mem_filter.mpr ⟨hu, ?_⟩
      intro j hj
      have he : (∑ q ∈ U, d q j) = ∑ q ∈ U, a q j := by
        refine Finset.sum_congr rfl fun q hq => ?_
        simp only [d, ite_eq_right (Finset.disjoint_left.mp hd hq)]
      rw [he]
      exact hw j hj
    · intro V hv hw
      obtain ⟨hsV, ha⟩ := Finset.mem_filter.mp hv
      apply hs V hsV
      intro q hq
      by_cases h : q ∈ F
      · simp only [ite_eq_left h]
        exact hw q h
      · simp only [ite_eq_right h]
        exact ha q hq
  · rintro ⟨hl, hr⟩ V hv hw
    have hsub : ker R I a ⊆ ker (R \ F) I a := by
      intro W hW
      obtain ⟨hs, he⟩ := Finset.mem_filter.mp hW
      exact Finset.mem_filter.mpr ⟨hs, fun q hq => he q (Finset.mem_sdiff.mp hq).1⟩
    have heq := Finset.eq_of_subset_of_card_le hsub
      (le_of_eq ((restricted R I F a hRI hF hl).trans hK.symm))
    apply hr V
    · rw [heq]
      refine Finset.mem_filter.mpr ⟨hv, ?_⟩
      intro q hq
      obtain ⟨hqR, hqF⟩ := Finset.mem_sdiff.mp hq
      simpa only [ite_eq_right hqF] using hw q hqR
    · intro q hq
      simpa only [ite_eq_left hq] using hw q (hF hq)

end BinarySwitch


theorem Conjectures.TriangleLogSaving.Ar17 : (open scoped Classical in
let rows := fun n : ℕ => (Finset.range n).filter fun q =>
  n < 2*q ∧ Nat.Prime q ∧ Odd q ∧ Nat.Prime (n-q) ∧ Odd (n-q)
let sample := fun X : ℕ => (Finset.Icc 2 X).filter fun n => Even n ∧ (rows n).Nonempty
let bit := fun q j : ℕ =>
  if ∃ x : ℕ, x < q ∧ (x*x) % q = (Nat.nth Nat.Prime j) % q then (0:ℕ) else 1
let m := fun n => (rows n).card
let p := Nat.nth Nat.Prime
let I := fun n => Finset.range (m n)
let K := fun n => (I n).powerset.filter fun V => ∀ q ∈ rows n, (∑ j ∈ V, bit q j) % 2 = 0
let L := fun n => (rows n).powerset.filter fun U => ∀ j ∈ I n, (∑ q ∈ U, bit q j) % 2 = 0
let R := fun n => (rows n).filter fun q => p (m n-1) < n-q
let pos := fun (n : ℕ) (F : Finset ℕ) q => if q ∈ F then n-q else q
let full := fun n F => ∀ V ∈ (I n).powerset,
 (∀ q ∈ rows n, (∑ j ∈ V, bit (pos n F q) j) % 2 = 0) → V = ∅
∀ n : ℕ, n ∈ sample n → ∀ F ∈ (R n).powerset,
 (K n).card = 2^F.card → (full n F ↔
 ((∀ U ∈ L n, Disjoint U F → U = ∅) ∧
  (∀ V ∈ K n, (∀ q ∈ F, (∑ j ∈ V, bit (n-q) j) % 2 = 0) → V = ∅)))) := by
  intro rows sample bit m p I K L R pos full n _ F hF hK
  have hf : F ⊆ rows n := (Finset.mem_powerset.mp hF).trans (Finset.filter_subset _ _)
  have hi : (rows n).card = (I n).card := (Finset.card_range _).symm
  exact BinarySwitch.main (rows n) (I n) F bit (fun q => n-q) hi hf hK
