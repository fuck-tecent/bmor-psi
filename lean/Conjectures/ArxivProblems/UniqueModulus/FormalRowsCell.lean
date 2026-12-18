import Conjectures.ArxivProblems.UniqueModulus.FormalRowsPairBounds

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Robert Renneson, Fonollosa's minimum-modulus conjecture
for unique multiset sums, github.com/sidequestbob/fonollosa-minimum-modulus
at e6ccf3cfecc7f4f59521d5d495be477a24771944.
Ported to 4.36.0 with explicit parameters, local resource limits,
and regrouped dependencies for this proof.
-/

section
-- FormalRows.Cell
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {α ι : Type*}

def marksA (s : Finset ι) (P Q : ι → Finset α) (n : ι → ℕ) :=
  (small22 s P Q).filter (fun i => n i = 3)

def marksB (s : Finset ι) (P Q : ι → Finset α) :=
  s.filter (fun i => (P i).card + (Q i).card = 3)

def HasC (s : Finset ι) (P Q : ι → Finset α) : Prop :=
  ∃ i ∈ s, (P i).card = 1 ∧ (Q i).card = 1

def score (s : Finset ι) (P Q : ι → Finset α) : ℚ := 64 * total s P Q - 20

section
variable {s : Finset ι} {P Q : ι → Finset α} {n : ι → ℕ} {i : ι}

theorem mem_A : i ∈ marksA s P Q n ↔
    i ∈ s ∧ (P i).card = 2 ∧ (Q i).card = 2 ∧ n i = 3 := by
  simp only [marksA,small22,mem_filter,and_assoc]

theorem mem_B : i ∈ marksB s P Q ↔ i ∈ s ∧ (P i).card + (Q i).card = 3 :=
  mem_filter

theorem marksA_symm (s : Finset ι) (P Q : ι → Finset α) (n : ι → ℕ) :
    marksA s Q P n = marksA s P Q n := by ext; simp only [mem_A]; tauto

theorem marksB_symm (s : Finset ι) (P Q : ι → Finset α) :
    marksB s Q P = marksB s P Q := by ext; simp only [mem_B,add_comm]

theorem hasC_symm (s : Finset ι) (P Q : ι → Finset α) :
    HasC s Q P ↔ HasC s P Q := by simp only [HasC,and_comm]

theorem score_symm (s : Finset ι) (P Q : ι → Finset α) :
    score s Q P = score s P Q := by rw [score,total_symm,score]

end

variable {N : ℕ} {A : Finset (ZMod N)} {s t : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {n : ι → ℕ} {i j : ι} {z : ZMod N}

structure Cell (A : Finset (ZMod N)) (s : Finset ι) (P Q : ι → Finset (ZMod N))
    (n : ι → ℕ) : Prop extends Rows A s P Q where
  board : Board A
  cross : Crossing s P Q
  rank : ∀ i ∈ s, 3 ≤ n i
  lp : ∀ i ∈ s, (P i).card + 1 ≤ n i
  lq : ∀ i ∈ s, (Q i).card + 1 ≤ n i
  lower : ∀ i ∈ s, 2*n i ≤ (P i).card + (Q i).card + 4
  full : ∃ z, ∀ i ∈ s, 2*n i = (P i).card + (Q i).card + 4 → disp (P i) (Q i) = z

theorem Cell.symm (h : Cell A s P Q n) : Cell A s Q P n where
  pos := h.neg
  neg := h.pos
  disj i hi := (h.disj i hi).symm
  inj i hi j hj p q := h.inj i hi j hj q p
  board := h.board
  cross := h.cross.symm
  rank := h.rank
  lp := h.lq
  lq := h.lp
  lower i hi := by rw [add_comm (Q i).card]; exact h.lower i hi
  full := by
    obtain ⟨z,f⟩ := h.full
    refine ⟨-z,?_⟩
    intro i hi eq
    rw [add_comm (Q i).card] at eq
    rw [← f _ hi eq]
    exact (neg_sub _ _).symm

theorem Cell.B_size (h : Cell A s P Q n) (hi : i ∈ marksB s P Q) :
    n i = 3 ∧ (((P i).card = 2 ∧ (Q i).card = 1) ∨ ((P i).card = 1 ∧ (Q i).card = 2)) := by
  obtain ⟨si,e⟩ := mem_B.mp hi
  have := h.rank i si
  have := h.lower i si
  have := h.lp i si
  have := h.lq i si
  omega

theorem Cell.support (h : Cell A s P Q n) (hi : i ∈ s) :
    2 ≤ (P i).card + (Q i).card := by
  have := h.rank i hi
  have := h.lower i hi
  omega

theorem Cell.unique_C (h : Cell A s P Q n) (hi : i ∈ s) (hj : j ∈ s)
    (pi : (P i).card = 1) (qi : (Q i).card = 1)
    (pj : (P j).card = 1) (qj : (Q j).card = 1) : i = j := by
  obtain ⟨z,f⟩ := h.full
  have := h.rank i hi
  have := h.lower i hi
  have := h.rank j hj
  have := h.lower j hj
  exact h.toRows.unique_small h.board hi hj pi qi pj qj
    ((f _ hi (by omega)).trans (f _ hj (by omega)).symm)

theorem Cell.basic [NeZero N] (h : Cell A s P Q n) : SignedRows.score s P Q ≤ 4 := by
  have bound := h.cross.support_two h.disj (fun _ hi => h.support hi)
    (no_opposite_of_unique (fun _ hi _ hj => h.unique_C hi hj))
  unfold SignedRows.score
  linarith

theorem Cell.A_count (h : Cell A s P Q n) (fixed : Fixed A (marksA s P Q n) P Q z) :
    (marksA s P Q n).card ≤ 3 :=
  (show Pairs A (marksA s P Q n) P Q z from
    ⟨fixed,h.board,fun _ hi => (mem_A.mp hi).2.1,fun _ hi => (mem_A.mp hi).2.2.1⟩).count

theorem Cell.A_cost [NeZero N] (h : Cell A s P Q n) : (marksA s P Q n).card ≤ 6 := by
  have sub : marksA s P Q n ⊆ s := fun _ hi => (mem_A.mp hi).1
  have bound := bollobas (fun i hi => h.disj i (sub hi)) (h.cross.mono sub)
  have eq (i : ι) (hi : i ∈ marksA s P Q n) : cost (P i).card (Q i).card = 1/6 := by
    obtain ⟨_,p,q,_⟩ := mem_A.mp hi
    norm_num [p,q,cost,Nat.choose]
  rw [sum_congr rfl eq,sum_const,nsmul_eq_mul] at bound
  have : ((marksA s P Q n).card : ℚ) ≤ 6 := by linarith
  exact_mod_cast this

theorem Cell.score_marked [NeZero N] (h : Cell A s P Q n)
    (big : ∀ i ∈ s, 4 ≤ (P i).card + (Q i).card)
    (fixed : Fixed A t P Q z) (sub : t ⊆ small22 s P Q) :
    SignedRows.score s P Q ≤ ((small22 s P Q).card : ℚ) - t.card := by
  have bound := mass_s4 h.toRows h.board h.cross big fixed sub
  unfold SignedRows.score total
  linarith

theorem Cell.score_large [NeZero N] (h : Cell A s P Q n)
    (big : ∀ i ∈ s, 4 ≤ (P i).card + (Q i).card) :
    SignedRows.score s P Q ≤ (marksA s P Q n).card := by
  obtain ⟨z,f⟩ := h.full
  let t := (small22 s P Q).filter (fun i => n i ≠ 3)
  have sub : t ⊆ small22 s P Q := filter_subset _ _
  have sub' : t ⊆ s := sub.trans (filter_subset _ _)
  have fixed : Fixed A t P Q z := by
    refine ⟨h.toRows.mono sub',?_⟩
    intro i hi
    obtain ⟨mem,ne⟩ := mem_filter.mp hi
    obtain ⟨si,p,q⟩ := mem_filter.mp mem
    have := h.rank i si
    have := h.lower i si
    exact f _ si (by omega)
  have card : (marksA s P Q n).card + t.card = (small22 s P Q).card :=
    card_filter_add_card_filter_not (fun i => n i = 3)
  have cast : ((marksA s P Q n).card : ℚ) + t.card = (small22 s P Q).card := by exact_mod_cast card
  linarith [h.score_marked big fixed sub]

end
end Research.Modulus.SignedRows
end

section
-- FormalRows.CellC
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {N : ℕ} {ι : Type*}
variable {A X Y : Finset (ZMod N)} {s t : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {n : ι → ℕ} {i j : ι} {z : ZMod N}

theorem Crossing.closed {α : Type*} {L R : ι → Finset α} (h : Crossing s L R)
    (hd : ∀ i ∈ s, Disjoint (L i) (R i)) (hi : i ∈ s) (hj : j ∈ s) (ne : i ≠ j)
    (qi : (R i).card = 1) (pj : (L j).card = 1) :
    ∀ k ∈ s, k = i ∨ k = j := by
  have eq := eq_of_subset_of_card_le (h.forced hj hi ne.symm qi) (le_of_eq (pj.trans qi.symm))
  intro k hk
  by_contra! no
  have a := h.forced hk hi no.1 qi
  have b := h.symm.forced hk hj no.2 pj
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (R i).card by omega)
  exact disjoint_left.mp (hd k hk) (a hx) (b (eq ▸ hx))

theorem Rows.pin (h : Rows A s P Q) (hx : ∀ i ∈ s, X ⊆ P i) (hy : ∀ i ∈ s, Y ⊆ Q i) :
    Rows A s (fun i => P i \ X) (fun i => Q i \ Y) where
  pos i hi := sdiff_subset.trans (h.pos i hi)
  neg i hi := sdiff_subset.trans (h.neg i hi)
  disj i hi := (h.disj i hi).mono sdiff_subset sdiff_subset
  inj i hi j hj p q := h.inj i hi j hj
    (by rw [← sdiff_union_of_subset (hx i hi),← sdiff_union_of_subset (hx j hj),p])
    (by rw [← sdiff_union_of_subset (hy i hi),← sdiff_union_of_subset (hy j hj),q])

theorem Cell.pin_two [NeZero N] (h : Cell A s P Q n)
    (sub : t ⊆ s) (hx : ∀ i ∈ t, X ⊆ P i) (hy : ∀ i ∈ t, Y ⊆ Q i)
    (two : X.card + Y.card = 2)
    (big : ∀ i ∈ t, 4 ≤ (P i).card + (Q i).card)
    (rank : ∀ i ∈ t, (P i \ X).card = 1 → (Q i \ Y).card = 1 → 4 ≤ n i) :
    total t P Q ≤ 3/32 := by
  have pinned := (h.toRows.mono sub).pin hx hy
  have cross := (h.cross.mono sub).pin (fun i hi => h.disj i (sub hi)) hx hy
  obtain ⟨z,f⟩ := h.full
  have disp' (i : ι) (hi : i ∈ t) (p : (P i \ X).card = 1) (q : (Q i \ Y).card = 1) :
      disp (P i \ X) (Q i \ Y) = z - disp X Y := by
    have := rank i hi p q
    have := h.lower i (sub hi)
    rw [card_sdiff_of_subset (hx i hi)] at p
    rw [card_sdiff_of_subset (hy i hi)] at q
    rw [disp_strip (hx i hi) (hy i hi),f _ (sub hi) (by omega)]
  have bound := cross.support_two pinned.disj (by
    intro i hi
    have := big i hi
    rw [card_sdiff_of_subset (hx i hi),card_sdiff_of_subset (hy i hi)]
    omega) (no_opposite_of_unique (by
      intro i hi j hj p q r u
      exact pinned.unique_small h.board hi hj p q r u
        ((disp' i hi p q).trans (disp' j hj r u).symm)))
  unfold total at *
  rw [sum_mass_strip hx hy,show mass X.card Y.card = 1/4 by norm_num [mass,two]]
  linarith

theorem Cell.C_A (h : Cell A s P Q n) (c : HasC s P Q)
    (fixed : Fixed A (marksA s P Q n) P Q z) : (marksA s P Q n).card ≤ 1 := by
  obtain ⟨i,hi,p,q⟩ := c
  have ne (j : ι) (hj : j ∈ marksA s P Q n) : j ≠ i := by
    rintro rfl
    have := (mem_A.mp hj).2.1
    omega
  have x (j : ι) (hj : j ∈ marksA s P Q n) :=
    h.cross.forced (mem_A.mp hj).1 hi (ne j hj) q
  have y (j : ι) (hj : j ∈ marksA s P Q n) :=
    h.cross.symm.forced (mem_A.mp hj).1 hi (ne j hj) p
  apply (fixed.strip x y).singleton_bound h.board
  · intro j hj
    rw [card_sdiff_of_subset (x j hj),(mem_A.mp hj).2.1,q]
  · intro j hj
    rw [card_sdiff_of_subset (y j hj),(mem_A.mp hj).2.2.1,p]

theorem Cell.C_B (h : Cell A s P Q n) (c : HasC s P Q)
    (b : (marksB s P Q).Nonempty) : (marksB s P Q).card = 1 ∧ (marksA s P Q n).card = 0 := by
  obtain ⟨i,hi,p,q⟩ := c
  obtain ⟨j,hj⟩ := b
  obtain ⟨sj,e⟩ := mem_B.mp hj
  have ne : i ≠ j := by rintro rfl; omega
  have only2 : ∀ k ∈ s, k = i ∨ k = j := by
    rcases (h.B_size hj).2 with ⟨_,u⟩ | ⟨u,_⟩
    · exact h.cross.symm.closed (fun k hk => (h.disj k hk).symm) hi sj ne p u
    · exact h.cross.closed h.disj hi sj ne q u
  constructor
  · apply card_eq_one.mpr
    refine ⟨j,eq_singleton_iff_unique_mem.mpr ⟨hj,?_⟩⟩
    intro k hk
    obtain ⟨sk,bk⟩ := mem_B.mp hk
    rcases only2 k sk with rfl | rfl <;> first | rfl | omega
  · apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro k hk
    obtain ⟨sk,pk,qk,_⟩ := mem_A.mp hk
    rcases only2 k sk with rfl | rfl <;> omega

theorem Cell.C_only [NeZero N] (h : Cell A s P Q n) (c : HasC s P Q)
    (a : (marksA s P Q n).card = 0) (b : (marksB s P Q).card = 0) : score s P Q ≤ 2 := by
  classical
  obtain ⟨i,hi,p,q⟩ := c
  have sub := erase_subset i s
  have x (j : ι) (hj : j ∈ s.erase i) := h.cross.forced (sub hj) hi (mem_erase.mp hj).1 q
  have y (j : ι) (hj : j ∈ s.erase i) := h.cross.symm.forced (sub hj) hi (mem_erase.mp hj).1 p
  have four (j : ι) (hj : j ∈ s.erase i) : 4 ≤ n j := by
    have sj := sub hj
    have := h.rank j sj
    have := h.lp j sj
    have := h.lq j sj
    have := card_le_card (x j hj)
    have := card_le_card (y j hj)
    have na : j ∉ marksA s P Q n := by simp [card_eq_zero.mp a]
    have nb : j ∉ marksB s P Q := by simp [card_eq_zero.mp b]
    rw [mem_A] at na
    rw [mem_B] at nb
    simp only [sj,true_and] at na nb
    have nc : ¬ ((P j).card = 1 ∧ (Q j).card = 1) :=
      fun r => (mem_erase.mp hj).1 (h.unique_C sj hi r.1 r.2 p q)
    omega
  have bound := h.pin_two sub x y (by omega)
    (by intro j hj; have := h.lower j (sub hj); have := four j hj; omega)
    (fun j hj _ _ => four j hj)
  unfold score total at *
  rw [← add_sum_erase s _ hi,p,q,show mass 1 1 = 1/4 by norm_num [mass]]
  linarith

end
end Research.Modulus.SignedRows
end

section
-- FormalRows.Weights
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {N : ℕ} {ι : Type*} [DecidableEq ι]
variable {A X Y : Finset (ZMod N)} {s t C : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {z z' : ZMod N}

def coeff (C : Finset ι) (i : ι) : ℚ := if i ∈ C then 2 else 1

def weighted (s C : Finset ι) (P Q : ι → Finset (ZMod N)) : ℚ :=
  ∑ i ∈ s, coeff C i * mass (P i).card (Q i).card

theorem weighted_bound [NeZero N] (hd : ∀ i ∈ s, Disjoint (P i) (Q i))
    (cross : Crossing s P Q) {c : ℚ} (nonneg : 0 ≤ c)
    (bound : ∀ i ∈ s, coeff C i * ratio (P i).card (Q i).card ≤ c) :
    weighted s C P Q ≤ c := by
  calc
    _ ≤ ∑ i ∈ s, c * cost (P i).card (Q i).card := by
      apply sum_le_sum
      intro i hi
      rw [← ratio_mul_cost,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (bound i hi) (cost_pos _ _).le
    _ ≤ c := by rw [← mul_sum]; exact mul_le_of_le_one_right nonneg (bollobas hd cross)

theorem weighted_strip (C : Finset ι) (hx : ∀ i ∈ s, X ⊆ P i) (hy : ∀ i ∈ s, Y ⊆ Q i) :
    weighted s C P Q =
      mass X.card Y.card * weighted s C (fun i => P i \ X) (fun i => Q i \ Y) := by
  unfold weighted
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [mul_left_comm,← mass_remove,card_sdiff_of_subset (hx i hi),card_sdiff_of_subset (hy i hi),
    Nat.sub_add_cancel (card_le_card (hx i hi)), Nat.sub_add_cancel (card_le_card (hy i hi))]

theorem weighted_one [NeZero N] (hd : ∀ i ∈ s, Disjoint (P i) (Q i))
    (cross : Crossing s P Q) (positive : ∀ i ∈ s, i ∈ C → 1 ≤ (P i).card + (Q i).card) :
    weighted s C P Q ≤ 1 := by
  apply weighted_bound hd cross (by norm_num)
  intro i hi
  rw [coeff]
  by_cases ci : i ∈ C
  · rw [ite_eq_left ci]
    linarith [ratio_one (positive i hi ci)]
  rw [ite_eq_right ci,one_mul]
  exact ratio_from (k:=0) (by norm_num) (by norm_num) (Nat.zero_le _)

structure Mixed (A : Finset (ZMod N)) (s C : Finset ι) (P Q : ι → Finset (ZMod N))
    (z z' : ZMod N) : Prop extends Rows A s P Q where
  board : Board A
  cross : Crossing s P Q
  small : ∀ i ∈ s, i ∈ C →
    1 ≤ (P i).card ∧ (Q i).card = (P i).card + 1 ∧ disp (P i) (Q i) = z
  other : ∀ i ∈ s, i ∉ C →
    ((Q i).card = (P i).card + 1 ∧ disp (P i) (Q i) = z') ∨ (Q i).card = (P i).card + 2

omit [DecidableEq ι] in
theorem Mixed.mono (h : Mixed A s C P Q z z') (sub : t ⊆ s) : Mixed A t C P Q z z' :=
  ⟨h.toRows.mono sub,h.board,h.cross.mono sub,fun i hi => h.small i (sub hi),
    fun i hi => h.other i (sub hi)⟩

theorem Mixed.gain (h : Mixed A s C P Q z z') (i : ι) (hi : i ∈ s) :
    (P i).card + 1 ≤ (Q i).card := by
  by_cases ci : i ∈ C
  · exact (h.small i hi ci).2.1.ge
  rcases h.other i hi ci with ⟨e,_⟩ | e <;> omega

omit [DecidableEq ι] in
theorem Mixed.strip_one (h : Mixed A s C P Q z z') (hx : ∀ i ∈ s, X ⊆ P i)
    (hy : ∀ i ∈ s, Y ⊆ Q i) (a : X.card = 1) (b : Y.card = 1)
    (large : ∀ i ∈ s, i ∈ C → 2 ≤ (P i).card) :
    Mixed A s C (fun i => P i \ X) (fun i => Q i \ Y) (z - disp X Y) (z' - disp X Y) := by
  refine ⟨h.toRows.pin hx hy,h.board,h.cross.pin h.disj hx hy,?_,?_⟩
  · intro i hi ci
    obtain ⟨_,g,d⟩ := h.small i hi ci
    rw [card_sdiff_of_subset (hx i hi),card_sdiff_of_subset (hy i hi),a,b,
      disp_strip (hx i hi) (hy i hi),d]
    have := large i hi ci
    exact ⟨by omega,by omega,rfl⟩
  · intro i hi ci
    rw [card_sdiff_of_subset (hx i hi),card_sdiff_of_subset (hy i hi),a,b,
      disp_strip (hx i hi) (hy i hi)]
    have := card_le_card (hx i hi)
    rcases h.other i hi ci with ⟨g,d⟩ | g
    · exact Or.inl ⟨by omega,by rw [d]⟩
    · exact Or.inr (by omega)

theorem Mixed.pinned [NeZero N] (h : Mixed A s C P Q z z')
    (pin : ∃ a, ∀ i ∈ s, a ∈ Q i)
    (positive : ∀ i ∈ s, (Q i).card = (P i).card + 1 → 1 ≤ (P i).card) :
    weighted s C P Q ≤ 1/2 := by
  obtain ⟨x,p⟩ := pin
  have hx (i : ι) (_ : i ∈ s) : (∅ : Finset _) ⊆ P i := empty_subset _
  have hy (i : ι) (hi : i ∈ s) : ({x} : Finset _) ⊆ Q i := singleton_subset_iff.mpr (p i hi)
  have bound := weighted_one (C:=C) (h.toRows.pin hx hy).disj (h.cross.pin h.disj hx hy) (by
    intro i hi ci
    rw [sdiff_empty]
    exact (positive i hi (h.small i hi ci).2.1).trans (Nat.le_add_right _ _))
  rw [weighted_strip C hx hy,card_empty,card_singleton,
    show mass 0 1 = 1/2 by norm_num [mass]]
  linarith

end
end Research.Modulus.SignedRows
end

section
-- FormalRows.WeightedLarge
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {N : ℕ} [NeZero N] {ι : Type*} [DecidableEq ι]
variable {A : Finset (ZMod N)} {s t C : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {z z' : ZMod N}

theorem Mixed.large (h : Mixed A s C P Q z z') (big : ∀ i ∈ s, 2 ≤ (P i).card) :
    weighted s C P Q ≤ 135/232 := by
  let T := s.filter (fun i => i ∈ C ∧ (P i).card = 2)
  have sub : T ⊆ s := filter_subset _ _
  have tp (i : ι) (hi : i ∈ T) := (mem_filter.mp hi).2.2
  have tc (i : ι) (hi : i ∈ T) := (mem_filter.mp hi).2.1
  have tq (i : ι) (hi : i ∈ T) : (Q i).card = 3 := by
    rw [(h.small i (sub hi) (tc i hi)).2.1,tp i hi]
  have marked : Fixed A T P Q z :=
    ⟨h.toRows.mono sub,fun i hi => (h.small i (sub hi) (tc i hi)).2.2⟩
  have size (i : ι) (hi : i ∈ s) : 3 ≤ (Q i).card := by
    have := big i hi
    have := h.gain i hi
    omega
  have charge := charge23 h.toRows h.board h.cross big size marked sub tp tq (z':=z') (by
    intro i hi p q
    by_cases ci : i ∈ C
    · exact Or.inl (h.small i hi ci).2.2
    rcases h.other i hi ci with ⟨_,e⟩ | e
    · exact Or.inr e
    · omega)
  have slack_bound : (T.card : ℚ) * (1/135) ≤ slack s P Q := by
    apply le_trans _ charge
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    split <;> norm_num
  have bound : weighted s C P Q ≤ 135/232 * (1 - slack s P Q + T.card * (1/135)) := by
    unfold slack T weighted
    rw [sub_sub_cancel,← sum_ind_eq,sum_mul,← sum_add_distrib,mul_sum]
    apply sum_le_sum
    intro i hi
    have := big i hi
    have := h.gain i hi
    by_cases mark : i ∈ C ∧ (P i).card = 2
    · rw [ind_true mark,coeff,ite_eq_left mark.1,(h.small i hi mark.1).2.1,mark.2]
      norm_num [mass,cost,Nat.choose]
    rw [ind_false mark,zero_mul,add_zero,← ratio_mul_cost,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (cost_pos _ _).le
    rw [coeff]
    by_cases ci : i ∈ C
    · rw [ite_eq_left ci]
      have ne : (P i).card ≠ 2 := fun e => mark ⟨ci,e⟩
      linarith [ratio_seven (show 7 ≤ (P i).card + (Q i).card by omega)]
    · rw [ite_eq_right ci,one_mul]
      exact (ratio_one (by omega)).trans (by norm_num)
  linarith only [slack_bound,bound]

end
end Research.Modulus.SignedRows
end

section
-- FormalRows.WeightedSmall
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {N : ℕ} [NeZero N] {ι : Type*} [DecidableEq ι]
variable {A : Finset (ZMod N)} {s t C : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {z z' : ZMod N} {i j : ι}

omit [NeZero N] [DecidableEq ι] in
theorem Mixed.small_positions (h : Mixed A s C P Q z z')
    (hi : i ∈ s) (ci : i ∈ C) (one : (P i).card = 1)
    (hj : j ∈ s) (cj : j ∈ C) (two : (P j).card = 1) (ne : i ≠ j) :
    ∃ X Y : Finset (ZMod N), X.card = 2 ∧ Y.card = 2 ∧
      ∀ k ∈ s, k ≠ i → k ≠ j → X ⊆ P k ∧ Y ⊆ Q k := by
  obtain ⟨_,gi,ei⟩ := h.small i hi ci
  obtain ⟨_,gj,ej⟩ := h.small j hj cj
  obtain ⟨x,hx⟩ := card_eq_one.mp one
  obtain ⟨y,hy⟩ := card_eq_one.mp two
  have iy := h.cross.symm.singleton hi hj ne hy
  have jx := h.cross.symm.singleton hj hi ne.symm hx
  have xi : x ∈ P i := by simp [hx]
  have yj : y ∈ P j := by simp [hy]
  have xy : x ≠ y := fun e => disjoint_left.mp (h.disj i hi) xi (e.symm ▸ iy)
  obtain ⟨u,yu,ui⟩ := pair_of_member (show (Q i).card = 2 by omega) iy
  obtain ⟨v,xv,vj⟩ := pair_of_member (show (Q j).card = 2 by omega) jx
  have uv : u ≠ v := by
    intro same
    rw [hx,ui] at ei
    rw [hy,vj] at ej
    simp [disp,yu,xv] at ei ej
    rw [same] at ei
    apply xy
    exact h.board.double _ (h.pos _ hi xi) _ (h.pos _ hj yj) (by linear_combination ei - ej)
  refine ⟨{u,v},{x,y},card_pair uv,card_pair xy,?_⟩
  intro k hk ki kj
  have kx := h.cross.symm.singleton hk hi ki hx
  have ky := h.cross.symm.singleton hk hj kj hy
  have ku : u ∈ P k := by
    obtain ⟨a,ak,ai⟩ := h.cross k hk i hi ki
    rw [ui,mem_insert,mem_singleton] at ai
    rcases ai with rfl | rfl
    · exact False.elim (disjoint_left.mp (h.disj k hk) ak ky)
    · exact ak
  have kv : v ∈ P k := by
    obtain ⟨a,ak,aj⟩ := h.cross k hk j hj kj
    rw [vj,mem_insert,mem_singleton] at aj
    rcases aj with rfl | rfl
    · exact False.elim (disjoint_left.mp (h.disj k hk) ak kx)
    · exact ak
  exact ⟨insert_subset ku (singleton_subset_iff.mpr kv),insert_subset kx (singleton_subset_iff.mpr ky)⟩

theorem Mixed.two_small (h : Mixed A s C P Q z z')
    (hi : i ∈ s) (ci : i ∈ C) (one : (P i).card = 1)
    (hj : j ∈ s) (cj : j ∈ C) (two : (P j).card = 1) (ne : i ≠ j) :
    weighted s C P Q ≤ 9/16 := by
  obtain ⟨X,Y,x,y,pin⟩ := h.small_positions hi ci one hj cj two ne
  let t := s \ {i,j}
  have sub : t ⊆ s := sdiff_subset
  have fixed (k : ι) (hk : k ∈ t) : X ⊆ P k ∧ Y ⊆ Q k := by
    have no := (mem_sdiff.mp hk).2
    simp only [mem_insert,mem_singleton,not_or] at no
    exact pin k (sub hk) no.1 no.2
  have hx (k : ι) (hk : k ∈ t) := (fixed k hk).1
  have hy (k : ι) (hk : k ∈ t) := (fixed k hk).2
  have g := h.mono sub
  have rest := weighted_one (C:=C) (g.toRows.pin hx hy).disj (g.cross.pin g.disj hx hy) (by
    intro k hk ck
    have := (g.small k hk ck).2.1
    have := card_le_card (hx k hk)
    rw [card_sdiff_of_subset (hx k hk),card_sdiff_of_subset (hy k hk),x,y]
    omega)
  have bound : weighted t C P Q ≤ 1/16 := by
    rw [weighted_strip C hx hy,x,y,show mass 2 2 = 1/16 by norm_num [mass]]
    linarith
  have split : weighted s C P Q = weighted t C P Q + weighted {i,j} C P Q :=
    (sum_sdiff (show ({i,j} : Finset _) ⊆ s from insert_subset hi (singleton_subset_iff.mpr hj))).symm
  have part : weighted {i,j} C P Q = 1/2 := by
    unfold weighted
    rw [sum_pair ne,(h.small i hi ci).2.1,(h.small j hj cj).2.1,one,two]
    norm_num [coeff,ci,cj,mass]
  rw [split,part]
  linarith

theorem Mixed.after_one (h : Mixed A s C P Q z z')
    (hi : i ∈ s) (one : (P i).card = 1)
    (large : ∀ j ∈ s, j ∈ C → j ≠ i → 2 ≤ (P j).card) :
    weighted (s.erase i) C P Q ≤ 3/8 := by
  have sub := erase_subset i s
  have pin (k : ι) (hk : k ∈ s.erase i) :=
    h.cross.symm.forced (sub hk) hi (mem_erase.mp hk).1 one
  have empty (k : ι) (_ : k ∈ s.erase i) : (∅ : Finset _) ⊆ P k := empty_subset _
  have g := h.mono sub
  have bound : weighted (s.erase i) C (fun k => P k \ ∅) (fun k => Q k \ P i) ≤ 3/4 := by
    apply weighted_bound (g.toRows.pin empty pin).disj (g.cross.pin g.disj empty pin) (by norm_num)
    intro k hk
    have ne := (mem_erase.mp hk).1
    rw [coeff,sdiff_empty,card_sdiff_of_subset (pin k hk),one]
    have gain := g.gain k hk
    by_cases ck : k ∈ C
    · rw [ite_eq_left ck]
      have := large k (sub hk) ck ne
      linarith [ratio_three (show 3 ≤ (P k).card + ((Q k).card - 1) by omega)]
    · rw [ite_eq_right ck,one_mul]
      obtain ⟨x,hx,_⟩ := h.cross k (sub hk) i hi ne
      have := card_pos.mpr (show (P k).Nonempty from ⟨x,hx⟩)
      exact (ratio_one (by omega)).trans (by norm_num)
  rw [weighted_strip C empty pin,card_empty,one,show mass 0 1 = 1/2 by norm_num [mass]]
  linarith

theorem Mixed.coarse (h : Mixed A s C P Q z z') : weighted s C P Q ≤ 5/8 := by
  by_cases small : ∃ i ∈ s, i ∈ C ∧ (P i).card = 1
  · obtain ⟨i,hi,ci,one⟩ := small
    by_cases extra : ∃ j ∈ s, j ∈ C ∧ (P j).card = 1 ∧ j ≠ i
    · obtain ⟨j,hj,cj,two,ne⟩ := extra
      exact (h.two_small hi ci one hj cj two ne.symm).trans (by norm_num)
    have rest := h.after_one hi one (by
      intro j hj cj ne
      have := (h.small j hj cj).1
      by_contra! no
      exact extra ⟨j,hj,cj,by omega,ne⟩)
    have split : weighted s C P Q = 1/4 + weighted (s.erase i) C P Q := by
      unfold weighted
      rw [← add_sum_erase s _ hi,(h.small i hi ci).2.1,one]
      norm_num [coeff,ci,mass]
    linarith
  apply weighted_bound h.disj h.cross (by norm_num)
  intro i hi
  have := h.gain i hi
  rw [coeff]
  by_cases ci : i ∈ C
  · rw [ite_eq_left ci]
    have := (h.small i hi ci).1
    have ne : (P i).card ≠ 1 := fun e => small ⟨i,hi,ci,e⟩
    linarith [ratio_five (show 5 ≤ (P i).card + (Q i).card by omega)]
  · rw [ite_eq_right ci,one_mul]
    exact (ratio_one (by omega)).trans (by norm_num)

end
end Research.Modulus.SignedRows
end

section
-- FormalRows.Weighted
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {N : ℕ} [NeZero N] {ι : Type*} [DecidableEq ι]
variable {A : Finset (ZMod N)} {s t C : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {z z' : ZMod N} {i : ι}

theorem Mixed.one_small (h : Mixed A s C P Q z z')
    (hi : i ∈ s) (ci : i ∈ C) (one : (P i).card = 1)
    (large : ∀ j ∈ s, j ∈ C → j ≠ i → 2 ≤ (P j).card) : weighted s C P Q ≤ 9/16 := by
  obtain ⟨x,hx⟩ := card_eq_one.mp one
  obtain ⟨u,v,_,pair⟩ := card_eq_two.mp (show (Q i).card = 2 by rw [(h.small i hi ci).2.1,one])
  let L := (s.erase i).filter (fun k => u ∈ P k)
  let R := (s.erase i).filter (fun k => u ∉ P k)
  have part (t : Finset ι) (sub : t ⊆ s.erase i) (a : ZMod N) (fix : ∀ k ∈ t, a ∈ P k) :
      weighted t C P Q ≤ 5/32 := by
    have incl := sub.trans (erase_subset i s)
    have pin (k : ι) (hk : k ∈ t) : ({a} : Finset _) ⊆ P k := singleton_subset_iff.mpr (fix k hk)
    have neg (k : ι) (hk : k ∈ t) : ({x} : Finset _) ⊆ Q k :=
      singleton_subset_iff.mpr (h.cross.symm.singleton (incl hk) hi (mem_erase.mp (sub hk)).1 hx)
    have residual := (h.mono incl).strip_one pin neg (card_singleton _) (card_singleton _)
      (fun k hk ck => large k (incl hk) ck (mem_erase.mp (sub hk)).1)
    rw [weighted_strip C pin neg,card_singleton,card_singleton,
      show mass 1 1 = 1/4 by norm_num [mass]]
    linarith only [residual.coarse]
  have left := part L (filter_subset _ _) u (fun _ hk => (mem_filter.mp hk).2)
  have right := part R (filter_subset _ _) v (by
    intro k hk
    obtain ⟨mem,notu⟩ := mem_filter.mp hk
    obtain ⟨ne,sk⟩ := mem_erase.mp mem
    obtain ⟨y,yk,yi⟩ := h.cross k sk i hi ne
    rw [pair,mem_insert,mem_singleton] at yi
    rcases yi with rfl | rfl
    · exact False.elim (notu yk)
    · exact yk)
  have split : weighted s C P Q = 1/4 + (weighted L C P Q + weighted R C P Q) := by
    unfold weighted L R
    rw [sum_filter_add_sum_filter_not,← add_sum_erase s _ hi,(h.small i hi ci).2.1,one]
    norm_num [coeff,ci,mass]
  linarith only [split,left,right]

theorem Mixed.none_small (h : Mixed A s C P Q z z')
    (large : ∀ i ∈ s, i ∈ C → 2 ≤ (P i).card) : weighted s C P Q ≤ 135/232 := by
  by_cases big : ∀ i ∈ s, 2 ≤ (P i).card
  · exact h.large big
  push Not at big
  obtain ⟨i,hi,tiny⟩ := big
  have ci : i ∉ C := fun c => (not_le.mpr tiny) (large i hi c)
  rcases show (P i).card = 0 ∨ (P i).card = 1 by omega with zero | one
  · have eq := h.cross.alone hi (card_eq_zero.mp zero)
    unfold weighted
    rw [eq,sum_singleton,coeff,ite_eq_right ci]
    rcases h.other i hi ci with ⟨g,_⟩ | g <;> norm_num [mass,g,zero]
  · have rest := h.after_one hi one (fun j hj cj _ => large j hj cj)
    have size : mass (P i).card (Q i).card ≤ 1/8 := by
      rcases h.other i hi ci with ⟨g,_⟩ | g <;> norm_num [mass,g,one]
    have split : weighted s C P Q = mass (P i).card (Q i).card + weighted (s.erase i) C P Q := by
      unfold weighted
      rw [← add_sum_erase s _ hi,coeff,ite_eq_right ci,one_mul]
    linarith only [rest,size,split]

theorem Mixed.high (h : Mixed A s C P Q z z') : weighted s C P Q ≤ 135/232 := by
  by_cases large : ∀ i ∈ s, i ∈ C → 2 ≤ (P i).card
  · exact h.none_small large
  push Not at large
  obtain ⟨i,hi,ci,sm⟩ := large
  have one : (P i).card = 1 := by have := (h.small i hi ci).1; omega
  by_cases rest : ∀ j ∈ s, j ∈ C → j ≠ i → 2 ≤ (P j).card
  · exact (h.one_small hi ci one rest).trans (by norm_num)
  push Not at rest
  obtain ⟨j,hj,cj,ne,low⟩ := rest
  have two : (P j).card = 1 := by have := (h.small j hj cj).1; omega
  exact (h.two_small hi ci one hj cj two ne.symm).trans (by norm_num)

theorem weighted_high (h : Rows A s P Q) (board : Board A) (cross : Crossing s P Q)
    (small : ∀ i ∈ s, i ∈ C →
      1 ≤ (P i).card ∧ (Q i).card = (P i).card + 1 ∧ disp (P i) (Q i) = z)
    (other : ∀ i ∈ s, i ∉ C →
      ((Q i).card = (P i).card + 1 ∧ disp (P i) (Q i) = z') ∨ (Q i).card = (P i).card + 2) :
    (∑ i ∈ s, (if i ∈ C then 2 else 1) * mass (P i).card (Q i).card) ≤ 135/232 :=
  (show Mixed A s C P Q z z' from ⟨h,board,cross,small,other⟩).high

theorem weighted_pinned (h : Rows A s P Q) (board : Board A) (cross : Crossing s P Q)
    (small : ∀ i ∈ s, i ∈ C →
      1 ≤ (P i).card ∧ (Q i).card = (P i).card + 1 ∧ disp (P i) (Q i) = z)
    (other : ∀ i ∈ s, i ∉ C →
      ((Q i).card = (P i).card + 1 ∧ disp (P i) (Q i) = z') ∨ (Q i).card = (P i).card + 2)
    (pin : ∃ a, ∀ i ∈ s, a ∈ Q i)
    (positive : ∀ i ∈ s, (Q i).card = (P i).card + 1 → 1 ≤ (P i).card) :
    (∑ i ∈ s, (if i ∈ C then 2 else 1) * mass (P i).card (Q i).card) ≤ 1/2 :=
  (show Mixed A s C P Q z z' from ⟨h,board,cross,small,other⟩).pinned pin positive

end
end Research.Modulus.SignedRows
end

section
-- FormalRows.Orientation
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {N : ℕ} {ι : Type*}
variable {A : Finset (ZMod N)} {s : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {n : ι → ℕ} {i j : ι}

structure Oriented (A : Finset (ZMod N)) (s : Finset ι) (P Q : ι → Finset (ZMod N))
    (n : ι → ℕ) : Prop extends Cell A s P Q n where
  one : ∀ i ∈ marksB s P Q, (Q i).card = 1

def labelsB (s : Finset ι) (P Q : ι → Finset (ZMod N)) : Finset (ZMod N) :=
  (marksB s P Q).biUnion Q

theorem Oriented.two (h : Oriented A s P Q n) (hi : i ∈ marksB s P Q) : (P i).card = 2 := by
  have := h.one i hi
  have := (mem_B.mp hi).2
  omega

theorem Oriented.separate (h : Oriented A s P Q n)
    (hi : i ∈ marksB s P Q) (hj : j ∈ marksB s P Q) (ne : i ≠ j) : Disjoint (Q i) (Q j) :=
  (h.disj j (mem_B.mp hj).1).mono_left (h.cross.forced (mem_B.mp hj).1
    (mem_B.mp hi).1 ne.symm (h.one i hi))

theorem Oriented.card (h : Oriented A s P Q n) : (labelsB s P Q).card = (marksB s P Q).card := by
  have d : ((marksB s P Q) : Set ι).PairwiseDisjoint Q :=
    fun _ hi _ hj ne => h.separate hi hj ne
  rw [labelsB,card_biUnion d,sum_congr rfl h.one]
  simp

theorem Oriented.join (h : Oriented A s P Q n) (hi : i ∈ s) :
    labelsB s P Q ⊆ P i ∪ Q i := by
  intro x hx
  obtain ⟨j,hj,hx⟩ := mem_biUnion.mp hx
  by_cases eq : i = j
  · subst j; exact mem_union_right _ hx
  · exact mem_union_left _ (h.cross.forced hi (mem_B.mp hj).1 eq (h.one j hj) hx)

theorem Oriented.pin (h : Oriented A s P Q n) (hi : i ∈ s) (no : i ∉ marksB s P Q) :
    labelsB s P Q ⊆ P i := by
  intro x hx
  obtain ⟨j,hj,hx⟩ := mem_biUnion.mp hx
  exact h.cross.forced hi (mem_B.mp hj).1 (fun e => no (e.symm ▸ hj)) (h.one j hj) hx

theorem Oriented.count (h : Oriented A s P Q n) : (marksB s P Q).card ≤ 3 := by
  by_cases empty : marksB s P Q = ∅
  · simp [empty]
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr empty
  have a := (mem_B.mp hi).1
  have bound := card_le_card (h.join a)
  rwa [h.card,card_union_of_disjoint (h.disj _ a),(mem_B.mp hi).2] at bound

theorem Oriented.full_three (h : Oriented A s P Q n) (three : (marksB s P Q).card = 3)
    (hi : i ∈ marksB s P Q) : labelsB s P Q = P i ∪ Q i := by
  apply eq_of_subset_of_card_le (h.join (mem_B.mp hi).1)
  rw [card_union_of_disjoint (h.disj _ (mem_B.mp hi).1),h.card,three,(mem_B.mp hi).2]

theorem Oriented.no_common (h : Oriented A s P Q n) (three : (marksB s P Q).card = 3)
    {x : ZMod N} (common : ∀ i ∈ marksB s P Q, x ∈ P i) : False := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (marksB s P Q).card by omega)
  have xw : x ∈ labelsB s P Q := by
    rw [h.full_three three hi]
    exact mem_union_left _ (common i hi)
  obtain ⟨j,hj,xj⟩ := mem_biUnion.mp xw
  exact disjoint_left.mp (h.disj j (mem_B.mp hj).1) (common j hj) xj

theorem Oriented.different (h : Oriented A s P Q n) (three : (marksB s P Q).card = 3)
    (hi : i ∈ marksB s P Q) (hj : j ∈ marksB s P Q) (ne : i ≠ j) :
    disp (P i) (Q i) ≠ disp (P j) (Q j) := by
  intro eq
  have whole : (∑ x ∈ P i, x) + (∑ x ∈ Q i, x) = (∑ x ∈ P j, x) + ∑ x ∈ Q j, x := by
    rw [← sum_union (h.disj _ (mem_B.mp hi).1),← sum_union (h.disj _ (mem_B.mp hj).1),
      ← h.full_three three hi,← h.full_three three hj]
  obtain ⟨x,hx⟩ := card_eq_one.mp (h.one _ hi)
  obtain ⟨y,hy⟩ := card_eq_one.mp (h.one _ hj)
  have xi : x ∈ Q i := by simp [hx]
  have yj : y ∈ Q j := by simp [hy]
  simp only [disp,val_sum_id,hx,hy,sum_singleton] at eq whole
  have xy := h.board.double _ (h.neg i (mem_B.mp hi).1 xi) _ (h.neg j (mem_B.mp hj).1 yj)
    (by linear_combination whole - eq)
  exact disjoint_left.mp (h.separate hi hj ne) xi (xy.symm ▸ yj)

theorem Oriented.A_fixed (h : Oriented A s P Q n) (hi : i ∈ marksA s P Q n) :
    labelsB s P Q ⊆ P i := by
  obtain ⟨si,p,q,_⟩ := mem_A.mp hi
  exact h.pin si (by simp [mem_B,p,q])

theorem Oriented.no_A (h : Oriented A s P Q n) (three : (marksB s P Q).card = 3) :
    (marksA s P Q n).card = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro i hi
  have le := card_le_card (h.A_fixed hi)
  rw [h.card,three,(mem_A.mp hi).2.1] at le
  omega

theorem Oriented.A_le (h : Oriented A s P Q n) (two : (marksB s P Q).card = 2) :
    (marksA s P Q n).card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  by_contra no
  have eq (k : ι) (hk : k ∈ marksA s P Q n) : labelsB s P Q = P k :=
    eq_of_subset_of_card_le (h.A_fixed hk) (by rw [h.card,two,(mem_A.mp hk).2.1])
  have si := (mem_A.mp hi).1
  have sj := (mem_A.mp hj).1
  obtain ⟨x,hx,hy⟩ := h.cross i si j sj no
  rw [← eq i hi,eq j hj] at hx
  exact disjoint_left.mp (h.disj _ sj) hx hy

end
end Research.Modulus.SignedRows
end

section
-- FormalRows.CellB
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {N : ℕ} {ι : Type*}
variable {A : Finset (ZMod N)} {s : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {n : ι → ℕ} {i j : ι}

theorem mass_B (hi : i ∈ marksB s P Q) : mass (P i).card (Q i).card = 1/8 := by
  norm_num [mass,(mem_B.mp hi).2]

theorem total_B (s : Finset ι) (P Q : ι → Finset (ZMod N)) :
    total (marksB s P Q) P Q = (marksB s P Q).card / 8 := by
  unfold total
  rw [sum_congr rfl (fun _ hi => mass_B hi),sum_const,nsmul_eq_mul]
  ring

theorem Cell.orientation (h : Cell A s P Q n) :
    Oriented A s P Q n ∨ Oriented A s Q P n ∨
      ((marksB s P Q).card = 2 ∧ (marksA s P Q n).card = 0 ∧ score s P Q = -4) := by
  classical
  by_cases a : ∀ i ∈ marksB s P Q, (Q i).card = 1
  · exact Or.inl ⟨h,a⟩
  by_cases b : ∀ i ∈ marksB s P Q, (P i).card = 1
  · exact Or.inr (Or.inl ⟨h.symm,by rw [marksB_symm]; exact b⟩)
  push Not at a b
  obtain ⟨j,hj,bigj⟩ := a
  obtain ⟨i,hi,bigi⟩ := b
  have pi := (h.B_size hi).2
  have pj := (h.B_size hj).2
  have qi : (Q i).card = 1 := by omega
  have qj : (P j).card = 1 := by omega
  have ne : i ≠ j := by rintro rfl; omega
  have si := (mem_B.mp hi).1
  have sj := (mem_B.mp hj).1
  have all := h.cross.closed h.disj si sj ne qi qj
  have pair : s = {i,j} := by
    apply Subset.antisymm
    · intro k hk
      simpa only [mem_insert,mem_singleton] using all k hk
    · exact insert_subset si (singleton_subset_iff.mpr sj)
  have every : marksB s P Q = s := by
    apply Subset.antisymm (filter_subset _ _)
    intro k hk
    rcases all k hk with rfl | rfl <;> assumption
  have count : (marksB s P Q).card = 2 := by rw [every,pair,card_pair ne]
  refine Or.inr (Or.inr ⟨count,?_,?_⟩)
  · apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro k hk
    obtain ⟨sk,p,q,_⟩ := mem_A.mp hk
    have := (mem_B.mp (show k ∈ marksB s P Q by rw [every]; exact sk)).2
    omega
  · have eq := total_B s P Q
    rw [count,every] at eq
    norm_num [score,eq]

theorem Cell.B_count (h : Cell A s P Q n) : (marksB s P Q).card ≤ 3 := by
  rcases h.orientation with oriented | oriented | ⟨c,_,_⟩
  · exact oriented.count
  · rw [← marksB_symm]; exact oriented.count
  · omega

theorem Oriented.score_B [NeZero N] (h : Oriented A s P Q n) (no : ¬ HasC s P Q)
    (someB : (marksB s P Q).Nonempty) : score s P Q ≤ 2*((marksB s P Q).card : ℚ) - 2 := by
  classical
  let t := s \ marksB s P Q
  have sub : t ⊆ s := sdiff_subset
  have split : total s P Q = total t P Q + (marksB s P Q).card / 8 := by
    rw [← total_B]
    exact (sum_sdiff (show marksB s P Q ⊆ s from filter_subset _ _)).symm
  have pin (k : ι) (hk : k ∈ t) := h.pin (sub hk) (mem_sdiff.mp hk).2
  have big (k : ι) (hk : k ∈ t) : 4 ≤ (P k).card + (Q k).card := by
    obtain ⟨j,hj⟩ := someB
    have sk := sub hk
    have sj := (mem_B.mp hj).1
    have ne : k ≠ j := fun eq => (mem_sdiff.mp hk).2 (eq.symm ▸ hj)
    obtain ⟨x,hx,_⟩ := h.cross k sk j sj ne
    obtain ⟨y,hy,_⟩ := h.cross.symm k sk j sj ne
    have := card_pos.mpr (show (P k).Nonempty from ⟨x,hx⟩)
    have := card_pos.mpr (show (Q k).Nonempty from ⟨y,hy⟩)
    have nb : (P k).card + (Q k).card ≠ 3 := fun e => (mem_sdiff.mp hk).2 (mem_B.mpr ⟨sk,e⟩)
    have nc : ¬ ((P k).card = 1 ∧ (Q k).card = 1) := fun e => no ⟨k,sk,e⟩
    omega
  have c := h.count
  have pos := card_pos.mpr someB
  rcases show (marksB s P Q).card = 1 ∨ (marksB s P Q).card = 2 ∨
      (marksB s P Q).card = 3 by omega with one | two | three
  · have rows := h.toRows.mono sub
    have cross := (h.cross.mono sub).pin_pos rows.disj pin
    have b := cross.support_three (fun k hk => (rows.disj k hk).mono_left sdiff_subset) (by
      intro k hk
      have := big k hk
      rw [card_sdiff_of_subset (pin k hk),h.card,one]
      omega)
    have bt : total t P Q ≤ 3/16 := by
      unfold total at *
      rw [sum_mass_strip pin (Y:=∅) (fun _ _ => empty_subset _),h.card,one]
      simp only [card_empty,sdiff_empty]
      rw [show mass 1 0 = 1/2 by norm_num [mass]]
      linarith
    rw [score,split,one]
    push_cast
    linarith
  · have bt := h.pin_two sub pin (Y:=∅) (fun _ _ => empty_subset _)
      (by rw [h.card,two,card_empty]) big (by
        intro k hk p _
        rw [card_sdiff_of_subset (pin k hk),h.card,two] at p
        have := h.lp k (sub hk)
        omega)
    rw [score,split,two]
    push_cast
    linarith
  · rw [three]
    push_cast
    linarith [h.basic]

theorem Cell.with_B [NeZero N] (h : Cell A s P Q n) (no : ¬ HasC s P Q)
    (someB : (marksB s P Q).Nonempty) :
    score s P Q ≤ 2*((marksB s P Q).card : ℚ) - 2 ∧
    ((marksB s P Q).card = 2 → (marksA s P Q n).card ≤ 1) := by
  rcases h.orientation with a | b | ⟨two,zero,neg⟩
  · exact ⟨a.score_B no someB,a.A_le⟩
  · rw [← score_symm,← marksB_symm,← marksA_symm]
    rw [← marksB_symm] at someB
    exact ⟨b.score_B (by rw [hasC_symm]; exact no) someB,b.A_le⟩
  · norm_num [two,zero,neg]

end
end Research.Modulus.SignedRows
end
