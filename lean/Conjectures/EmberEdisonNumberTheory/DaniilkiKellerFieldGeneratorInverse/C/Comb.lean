import Mathlib.Tactic
import Mathlib.Data.Finset.Lattice.Fold

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Daniil Kiselev. Adapted module paths and instance declarations for Goldbach.
https://github.com/DaniilKi/keller-field-generator/blob/427932688b3a53c6de1d30b88ca4b795963d5dff/lean/RationalFibre/C/Comb.lean
-/

namespace RationalFibre.C2

 
def Dq (ν : ℤ → ℤ) (i j l : ℤ) : ℤ := (j - i) * (ν l - ν j) + (l - j) * (ν i - ν j)

 
noncomputable def lamq (ν : ℤ → ℤ) (i j : ℤ) : ℚ := ((ν i : ℚ) - ν j) / ((j : ℚ) - i)

lemma Dq_cast (ν : ℤ → ℤ) {i j : ℤ} (hij : i < j) (l : ℤ) :
    (Dq ν i j l : ℚ) = ((j : ℚ) - i) *
      (((ν l : ℚ) + l * lamq ν i j) - ((ν j : ℚ) + j * lamq ν i j)) := by
  have hq : (j : ℚ) - i ≠ 0 := by
    have : (i : ℚ) < j := by exact_mod_cast hij
    linarith
  unfold Dq lamq
  push_cast
  field_simp
  ring



 
theorem comb_right (S : Finset ℤ) (n : ℤ) (ν : ℤ → ℤ)
    (hleft : ∃ i ∈ S, i < n) (hmin : ∀ j ∈ S, ν n ≤ ν j) (hstrict : ∀ i ∈ S, i < n → ν n < ν i)
    (hright : ∃ j ∈ S, n < j ∧ ν j = ν n) :
    ∃ i j, i ∈ S ∧ j ∈ S ∧ i < n ∧ n < j ∧ (∀ l ∈ S, l ≠ n → 0 ≤ Dq ν i j l) ∧ Dq ν i j n < 0 := by
  classical
  set Nn := S.filter (· < n) with hNndef
  set P := S.filter (n < ·) with hPdef
  have hNn : Nn.Nonempty := by
    obtain ⟨i, hi, hin⟩ := hleft; exact ⟨i, Finset.mem_filter.2 ⟨hi, hin⟩⟩
  have hP : P.Nonempty := by
    obtain ⟨j, hj, hnj, -⟩ := hright; exact ⟨j, Finset.mem_filter.2 ⟨hj, hnj⟩⟩
  let lam : ℤ → ℤ → ℚ := fun i j => lamq ν i j
  let m : ℤ → ℚ := fun j => Nn.inf' hNn (fun i => lam i j)
  obtain ⟨js, hjsP, hjsmax⟩ := P.exists_max_image m hP
  obtain ⟨is, hisN, hismin⟩ := Nn.exists_min_image (fun i => lam i js) hNn
  have hjsS : js ∈ S := (Finset.mem_filter.1 hjsP).1
  have hnjs : n < js := (Finset.mem_filter.1 hjsP).2
  have hisS : is ∈ S := (Finset.mem_filter.1 hisN).1
  have hisn : is < n := (Finset.mem_filter.1 hisN).2
  set l1 := lam is js with hl1
  have hm : m js = l1 :=
    le_antisymm (Finset.inf'_le _ hisN) (Finset.le_inf' _ _ (fun i hi => hismin i hi))
  
  have hTleft : ∀ l ∈ Nn, (ν js : ℚ) + js * l1 ≤ ν l + l * l1 := by
    intro l hl
    have hl' : l < n := (Finset.mem_filter.1 hl).2
    have hpos : (0 : ℚ) < (js : ℚ) - l := by
      have : (l : ℚ) < js := by exact_mod_cast (by omega : l < js)
      linarith
    have h1 : l1 ≤ lam l js := hismin l hl
    simp only [lam, lamq] at h1
    rw [le_div_iff₀ hpos] at h1
    nlinarith
  have hT : ∀ l ∈ S, l ≠ n → (ν js : ℚ) + js * l1 ≤ ν l + l * l1 := by
    intro l hl hln
    rcases lt_or_gt_of_ne hln with hlt | hgt
    · exact hTleft l (Finset.mem_filter.2 ⟨hl, hlt⟩)
    · have hlP : l ∈ P := Finset.mem_filter.2 ⟨hl, hgt⟩
      obtain ⟨il, hilN, hil⟩ := Finset.exists_mem_eq_inf' hNn (fun i => lam i l)
      have hil' : il < n := (Finset.mem_filter.1 hilN).2
      have h1 : lam il l ≤ l1 := by
        have := hjsmax l hlP
        simp only [m] at this hm
        rw [← hil, ← hm]; exact this
      have hpos : (0 : ℚ) < (l : ℚ) - il := by
        have : (il : ℚ) < l := by exact_mod_cast (by omega : il < l)
        linarith
      simp only [lam, lamq] at h1
      rw [div_le_iff₀ hpos] at h1
      have := hTleft il hilN
      nlinarith
  
  have hl1pos : 0 < l1 := by
    obtain ⟨j0, hj0S, hnj0, hj0⟩ := hright
    have hj0P : j0 ∈ P := Finset.mem_filter.2 ⟨hj0S, hnj0⟩
    obtain ⟨i0, hi0N, hi0⟩ := Finset.exists_mem_eq_inf' hNn (fun i => lam i j0)
    have hi0S : i0 ∈ S := (Finset.mem_filter.1 hi0N).1
    have hi0n : i0 < n := (Finset.mem_filter.1 hi0N).2
    have hpos : 0 < lam i0 j0 := by
      simp only [lam, lamq]
      apply div_pos
      · have := hstrict i0 hi0S hi0n
        have : (ν j0 : ℚ) < ν i0 := by exact_mod_cast (by omega : ν j0 < ν i0)
        linarith
      · have : (i0 : ℚ) < j0 := by exact_mod_cast (by omega : i0 < j0)
        linarith
    have := hjsmax j0 hj0P
    simp only [m] at this hm
    rw [hi0, hm] at this
    exact lt_of_lt_of_le hpos this
  have hq : is < js := by omega
  refine ⟨is, js, hisS, hjsS, hisn, hnjs, ?_, ?_⟩
  · intro l hl hln
    have h := hT l hl hln
    have hc := Dq_cast ν hq l
    have hqpos : (0 : ℚ) < (js : ℚ) - is := by
      have : (is : ℚ) < js := by exact_mod_cast hq
      linarith
    have : (0 : ℚ) ≤ (Dq ν is js l : ℚ) := by
      rw [hc]; apply mul_nonneg hqpos.le
      have e : lamq ν is js = l1 := rfl
      rw [e]
      linarith
    exact_mod_cast this
  · have hc := Dq_cast ν hq n
    have hqpos : (0 : ℚ) < (js : ℚ) - is := by
      have : (is : ℚ) < js := by exact_mod_cast hq
      linarith
    have hlt : (ν n : ℚ) + n * l1 < ν js + js * l1 := by
      have h1 : (ν n : ℚ) ≤ ν js := by exact_mod_cast hmin js hjsS
      have h2 : (n : ℚ) * l1 < js * l1 := by
        apply mul_lt_mul_of_pos_right _ hl1pos; exact_mod_cast hnjs
      linarith
    have : (Dq ν is js n : ℚ) < 0 := by
      rw [hc]; apply mul_neg_of_pos_of_neg hqpos
      have e : lamq ν is js = l1 := rfl
      rw [e]
      linarith
    exact_mod_cast this

lemma Dq_neg (ν : ℤ → ℤ) (i j l : ℤ) :
    Dq (fun x => ν (-x)) i j (-l) = Dq ν (-j) (-i) l := by
  unfold Dq; simp only [neg_neg]; ring

 
theorem comb_left (S : Finset ℤ) (n : ℤ) (ν : ℤ → ℤ)
    (hright : ∃ j ∈ S, n < j) (hmin : ∀ j ∈ S, ν n ≤ ν j) (hstrict : ∀ j ∈ S, n < j → ν n < ν j)
    (hleft : ∃ i ∈ S, i < n ∧ ν i = ν n) :
    ∃ i j, i ∈ S ∧ j ∈ S ∧ i < n ∧ n < j ∧ (∀ l ∈ S, l ≠ n → 0 ≤ Dq ν i j l) ∧ Dq ν i j n < 0 := by
  classical
  set S' := S.image (fun x => -x) with hS'
  have hmem : ∀ x, x ∈ S' ↔ -x ∈ S := by
    intro x; rw [hS', Finset.mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩; simpa using hy
    · intro h; exact ⟨-x, h, neg_neg x⟩
  obtain ⟨i', j', hi', hj', hi'n, hnj', hD, hDn⟩ := comb_right S' (-n) (fun x => ν (-x))
    (by obtain ⟨j, hj, hnj⟩ := hright; exact ⟨-j, (hmem _).2 (by simpa using hj), by omega⟩)
    (by intro j hj; simp only [neg_neg]; exact hmin _ ((hmem j).1 hj))
    (by intro i hi hin; simp only [neg_neg]; exact hstrict _ ((hmem i).1 hi) (by omega))
    (by obtain ⟨i, hi, hin, hν⟩ := hleft
        exact ⟨-i, (hmem _).2 (by simpa using hi), by omega, by simp only [neg_neg]; exact hν⟩)
  refine ⟨-j', -i', (hmem j').1 hj', (hmem i').1 hi', by omega, by omega, ?_, ?_⟩
  · intro l hl hln
    have := hD (-l) ((hmem _).2 (by simpa using hl)) (by omega)
    rwa [Dq_neg] at this
  · have := hDn
    rwa [show -n = -n from rfl, Dq_neg] at this

end RationalFibre.C2
