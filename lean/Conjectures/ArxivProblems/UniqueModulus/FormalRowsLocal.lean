import Conjectures.ArxivProblems.UniqueModulus.FormalRowsCell
import Conjectures.ArxivProblems.UniqueModulus.FormalRowsSmall

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Robert Renneson, Fonollosa's minimum-modulus conjecture
for unique multiset sums, github.com/sidequestbob/fonollosa-minimum-modulus
at e6ccf3cfecc7f4f59521d5d495be477a24771944.
Ported to 4.36.0 with explicit parameters, local resource limits,
and regrouped dependencies for this proof.
-/

section
-- FormalRows.Local
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

structure Corner (w : ℚ) (a t : ℕ) (c : Prop) : Prop where
  count : a ≤ 3
  basic : w + a + t ≤ 5 + ind (a = 3)
  spare : a = 0 → (¬c ∨ t ≠ 1) → w + a + t ≤ 4

structure Center (w : ℚ) (a t : ℕ) (c : Prop) : Prop where
  count : a ≤ 6
  basic : w + t ≤ 4 + ind (c ∧ t = 1)
  zero : c → t = 1 → a = 0

structure Edge (w : ℚ) (u a b : ℕ) (c d c₀ : Prop) : Prop where
  count : u ≤ 3
  basic : w ≤ (min a b : ℕ) + (u : ℚ) + ind (u = 3) - ind (u = 1)
  forced : u = 3 → a = 0 ∧ b = 0 ∧ ¬c ∧ ¬d ∧ ¬c₀

theorem Edge.symm {w : ℚ} {u a b : ℕ} {c d c₀ : Prop} (h : Edge w u a b c d c₀) :
    Edge w u b a d c c₀ where
  count := h.count
  basic := by rw [min_comm]; exact h.basic
  forced hu := by obtain ⟨r,t,f,g,k⟩ := h.forced hu; exact ⟨t,r,g,f,k⟩

variable {N : ℕ} {ι : Type*}
variable {A : Finset (ZMod N)} {s t : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {n : ι → ℕ} {i j : ι} {z : ZMod N}

structure Balanced (A : Finset (ZMod N)) (s : Finset ι) (P Q : ι → Finset (ZMod N))
    (n : ι → ℕ) : Prop extends Cell A s P Q n where
  positive : ∀ i ∈ s, 1 ≤ (P i).card
  negative : ∀ i ∈ s, 1 ≤ (Q i).card
  top : (marksB s P Q).card ≤ 2

theorem Balanced.large (h : Balanced A s P Q n) (no : ¬ HasC s P Q)
    (b : (marksB s P Q).card = 0) : ∀ i ∈ s, 4 ≤ (P i).card + (Q i).card := by
  intro i hi
  have := h.positive i hi
  have := h.negative i hi
  have nc : ¬ ((P i).card = 1 ∧ (Q i).card = 1) := fun c => no ⟨i,hi,c⟩
  have nb : (P i).card + (Q i).card ≠ 3 := by
    intro eq
    have := card_pos.mpr (show (marksB s P Q).Nonempty from ⟨i,mem_B.mpr ⟨hi,eq⟩⟩)
    omega
  omega

theorem Balanced.corner [NeZero N] (h : Balanced A s P Q n)
    (fixed : Fixed A (marksA s P Q n) P Q z) :
    Corner (score s P Q) (marksA s P Q n).card (marksB s P Q).card (HasC s P Q) := by
  have a := h.A_count fixed
  have b := h.top
  have w := h.basic
  have extra := ind_nonneg ((marksA s P Q n).card = 3)
  refine ⟨a,?basic,?spare⟩
  case basic =>
    by_cases c : HasC s P Q
    · by_cases pos : (marksB s P Q).Nonempty
      · obtain ⟨one,zero⟩ := h.C_B c pos
        rw [one,zero]
        norm_num [ind]
        linarith
      · have zero := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp pos)
        have few : ((marksA s P Q n).card : ℚ) ≤ 1 := by exact_mod_cast h.C_A c fixed
        rw [zero,Nat.cast_zero]
        linarith
    by_cases pos : (marksB s P Q).Nonempty
    · obtain ⟨wb,few⟩ := h.with_B c pos
      have := card_pos.mpr pos
      rcases show (marksB s P Q).card = 1 ∨ (marksB s P Q).card = 2 by omega with one | two
      · rw [one,Nat.cast_one] at wb ⊢
        have : ((marksA s P Q n).card : ℚ) ≤ 3 := by exact_mod_cast a
        linarith
      · rw [two,Nat.cast_ofNat] at wb ⊢
        have : ((marksA s P Q n).card : ℚ) ≤ 1 := by exact_mod_cast few two
        linarith
    have zero := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp pos)
    have wb := h.score_large (h.large c zero)
    rw [zero,Nat.cast_zero]
    by_cases three : (marksA s P Q n).card = 3
    · rw [ind_true three,three,Nat.cast_ofNat]
      rw [three,Nat.cast_ofNat] at wb
      linarith
    · have : ((marksA s P Q n).card : ℚ) ≤ 2 := by exact_mod_cast (show (marksA s P Q n).card ≤ 2 by omega)
      linarith
  case spare =>
    intro zero guard
    rw [zero,Nat.cast_zero,add_zero]
    by_cases c : HasC s P Q
    · have none : ¬ (marksB s P Q).Nonempty := fun pos =>
        guard.resolve_left (not_not.mpr c) (h.C_B c pos).1
      have b0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp none)
      rw [b0,Nat.cast_zero]
      linarith [h.C_only c zero b0]
    by_cases pos : (marksB s P Q).Nonempty
    · have limit : ((marksB s P Q).card : ℚ) ≤ 2 := by exact_mod_cast b
      linarith [(h.with_B c pos).1]
    have b0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp pos)
    have wb := h.score_large (h.large c b0)
    rw [zero,Nat.cast_zero] at wb
    rw [b0,Nat.cast_zero]
    linarith

theorem Balanced.center [NeZero N] (h : Balanced A s P Q n) :
    Center (score s P Q) (marksA s P Q n).card (marksB s P Q).card (HasC s P Q) := by
  refine ⟨h.A_cost,?_,?_⟩
  · have w := h.basic
    by_cases pos : (marksB s P Q).Nonempty
    · by_cases c : HasC s P Q
      · have one := (h.C_B c pos).1
        rw [ind_true ⟨c,one⟩,one,Nat.cast_one]
        linarith
      · have limit : ((marksB s P Q).card : ℚ) ≤ 2 := by exact_mod_cast h.top
        rw [ind_false (fun p => c p.1)]
        linarith [(h.with_B c pos).1]
    · have zero := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp pos)
      rw [zero,Nat.cast_zero]
      linarith [ind_nonneg (HasC s P Q ∧ (0:ℕ) = 1)]
  · intro c one
    exact (h.C_B c (card_pos.mp (by omega))).2

theorem Cell.edge_marked [NeZero N] (h : Cell A s P Q n)
    (pos : ∀ i ∈ s, 2 ≤ (P i).card) (none : (marksB s P Q).card = 0)
    (fixed : Fixed A t P Q z) (sub : t ⊆ small22 s P Q) :
    score s P Q ≤ ((small22 s P Q).card : ℚ) - t.card := by
  by_cases big : ∀ i ∈ s, 4 ≤ (P i).card + (Q i).card
  · exact h.score_marked big fixed sub
  push Not at big
  obtain ⟨i,hi,lt⟩ := big
  have nb : (P i).card + (Q i).card ≠ 3 := fun e => by
    have := card_pos.mpr (show (marksB s P Q).Nonempty from ⟨i,mem_B.mpr ⟨hi,e⟩⟩)
    omega
  have := pos i hi
  have p : (P i).card = 2 := by omega
  have q : (Q i).card = 0 := by omega
  have w : score s P Q = -4 := by
    have eq := h.cross.symm.alone hi (card_eq_zero.mp q)
    rw [score,eq]
    norm_num [total,p,q,mass]
  have count : (t.card : ℚ) ≤ (small22 s P Q).card := by exact_mod_cast card_le_card sub
  linarith

theorem Cell.edge_bound [NeZero N] (h : Cell A s P Q n)
    (no : ¬ HasC s P Q) {a b : ℕ}
    (empty : (marksB s P Q).card = 0 → score s P Q ≤ a ∧ score s P Q ≤ b) :
    score s P Q ≤ (min a b : ℕ) + ((marksB s P Q).card : ℚ) +
      ind ((marksB s P Q).card = 3) - ind ((marksB s P Q).card = 1) := by
  by_cases pos : (marksB s P Q).Nonempty
  · have w := (h.with_B no pos).1
    have := card_pos.mpr pos
    have := h.B_count
    have nn : (0:ℚ) ≤ (min a b : ℕ) := by positivity
    rcases show (marksB s P Q).card = 1 ∨ (marksB s P Q).card = 2 ∨
        (marksB s P Q).card = 3 by omega with e | e | e
    · rw [e,Nat.cast_one] at w ⊢
      rw [ind_false (by decide : (1:ℕ) ≠ 3),ind_true rfl]
      linarith
    · rw [e,Nat.cast_ofNat] at w ⊢
      rw [ind_false (by decide : (2:ℕ) ≠ 3),ind_false (by decide : (2:ℕ) ≠ 1)]
      linarith
    · rw [e,Nat.cast_ofNat] at w ⊢
      rw [ind_true rfl,ind_false (by decide : (3:ℕ) ≠ 1)]
      linarith
  · have zero := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp pos)
    have pair := empty zero
    rw [zero]
    simpa [ind] using le_min pair.1 pair.2

end
end Research.Modulus.SignedRows
end

section
-- FormalRows.Nine
namespace Research.Modulus.SignedRows
noncomputable section

private theorem nat_ind (p : Prop) [Decidable p] :
    ind p = ((if p then 1 else 0 : ℕ) : ℚ) := by
  by_cases hp : p <;> simp [hp]

set_option maxHeartbeats 1000000 in
theorem cycle_min {a b c d : ℕ} (a3 : a ≤ 3) (b3 : b ≤ 3) (c3 : c ≤ 3) (d3 : d ≤ 3)
    (six : a + b + c + d ≤ 6) :
    ((min a b : ℕ) : ℚ) + (min b c : ℕ) + (min c d : ℕ) + (min d a : ℕ) +
      ind (a = 3) + ind (b = 3) + ind (c = 3) + ind (d = 3) ≤ (a:ℚ) + b + c + d := by
  have raw : min a b + min b c + min c d + min d a + (if a = 3 then 1 else 0) +
      (if b = 3 then 1 else 0) + (if c = 3 then 1 else 0) + (if d = 3 then 1 else 0) ≤ a+b+c+d := by
    split_ifs <;> omega
  rw [nat_ind,nat_ind,nat_ind,nat_ind]
  exact_mod_cast raw

theorem Corner.charge {w : ℚ} {u a t : ℕ} {c : Prop} (h : Corner w a t c)
    (forced : u = 3 → a = 0 ∧ ¬c) :
    w + a + t + ind (u = 3) ≤ 5 + ind (a = 3) := by
  by_cases e : u = 3
  · obtain ⟨zero,no⟩ := forced e
    rw [ind_true e]
    linarith [h.spare zero (Or.inl no),ind_nonneg (a = 3)]
  · rw [ind_false e,add_zero]
    exact h.basic

theorem Corner.at_zero {w : ℚ} {a t : ℕ} {c : Prop} (h : Corner w a t c) (zero : a = 0) :
    w + t + ind (t ≠ 1) ≤ 5 := by
  by_cases e : t = 1
  · have b := h.basic
    rw [zero,Nat.cast_zero,ind_false (by decide : (0:ℕ) ≠ 3)] at b
    rw [ind_false (not_not.mpr e)]
    linarith
  · have b := h.spare zero (Or.inr e)
    rw [zero,Nat.cast_zero] at b
    rw [ind_true e]
    linarith

theorem Edge.at_zero {w : ℚ} {u a b : ℕ} {c d c₀ : Prop} (h : Edge w u a b c d c₀)
    (zero : a = 0) (center : c₀) :
    u ≤ 2 ∧ w + ind (u = 1) ≤ u := by
  have ne : u ≠ 3 := fun e => (h.forced e).2.2.2.2 center
  have := h.count
  have bnd := h.basic
  rw [zero,Nat.zero_min,Nat.cast_zero,ind_false ne] at bnd
  exact ⟨by omega,by linarith⟩

private theorem parity {t₁ t₂ t₃ t₄ u₁ u₂ u₃ u₄ : ℕ}
    (balance : u₁+u₂+u₃+u₄ = t₁+t₂+t₃+t₄+1)
    (a : u₁ ≤ 2) (b : u₂ ≤ 2) (c : u₃ ≤ 2) (d : u₄ ≤ 2) :
    1 ≤ ind (t₁ ≠ 1) + ind (t₂ ≠ 1) + ind (t₃ ≠ 1) + ind (t₄ ≠ 1) +
        ind (u₁ = 1) + ind (u₂ = 1) + ind (u₃ = 1) + ind (u₄ = 1) := by
  have raw : t₁ ≠ 1 ∨ t₂ ≠ 1 ∨ t₃ ≠ 1 ∨ t₄ ≠ 1 ∨ u₁ = 1 ∨ u₂ = 1 ∨ u₃ = 1 ∨ u₄ = 1 := by omega
  have a1 := ind_nonneg (t₁ ≠ 1)
  have a2 := ind_nonneg (t₂ ≠ 1)
  have a3 := ind_nonneg (t₃ ≠ 1)
  have a4 := ind_nonneg (t₄ ≠ 1)
  have b1 := ind_nonneg (u₁ = 1)
  have b2 := ind_nonneg (u₂ = 1)
  have b3 := ind_nonneg (u₃ = 1)
  have b4 := ind_nonneg (u₄ = 1)
  rcases raw with e|e|e|e|e|e|e|e <;> linarith [ind_true e]

set_option maxHeartbeats 1200000 in
theorem nine_scores {a b c d t₀ t₁ t₂ t₃ t₄ u₁ u₂ u₃ u₄ : ℕ}
    {w₀ w₁ w₂ w₃ w₄ v₁ v₂ v₃ v₄ : ℚ} {c₀ c₁ c₂ c₃ c₄ : Prop}
    (h₁ : Corner w₁ a t₁ c₁) (h₂ : Corner w₂ b t₂ c₂)
    (h₃ : Corner w₃ c t₃ c₃) (h₄ : Corner w₄ d t₄ c₄)
    (h₀ : Center w₀ (a+b+c+d) t₀ c₀)
    (e₁ : Edge v₁ u₁ a b c₁ c₂ c₀) (e₂ : Edge v₂ u₂ b c c₂ c₃ c₀)
    (e₃ : Edge v₃ u₃ c d c₃ c₄ c₀) (e₄ : Edge v₄ u₄ d a c₄ c₁ c₀)
    (balance : u₁+u₂+u₃+u₄ = t₁+t₂+t₃+t₄+t₀) :
    w₀+w₁+w₂+w₃+w₄+v₁+v₂+v₃+v₄ ≤ 24 := by
  have eq : (u₁:ℚ)+u₂+u₃+u₄ = (t₁:ℚ)+t₂+t₃+t₄+t₀ := by exact_mod_cast balance
  have core := h₀.basic
  by_cases ex : c₀ ∧ t₀ = 1
  · have sum := h₀.zero ex.1 ex.2
    have za : a = 0 := by omega
    have zb : b = 0 := by omega
    have zc : c = 0 := by omega
    have zd : d = 0 := by omega
    obtain ⟨A,E⟩ := e₁.at_zero za ex.1
    obtain ⟨B,F⟩ := e₂.at_zero zb ex.1
    obtain ⟨C,G⟩ := e₃.at_zero zc ex.1
    obtain ⟨D,H⟩ := e₄.at_zero zd ex.1
    rw [ex.2] at balance
    rw [ind_true ex] at core
    linarith only [eq,core,E,F,G,H,parity balance A B C D,
      h₁.at_zero za,h₂.at_zero zb,h₃.at_zero zc,h₄.at_zero zd]
  · have W := h₁.charge (u:=u₁) (fun u => ⟨(e₁.forced u).1,(e₁.forced u).2.2.1⟩)
    have X := h₂.charge (u:=u₂) (fun u => ⟨(e₂.forced u).1,(e₂.forced u).2.2.1⟩)
    have Y := h₃.charge (u:=u₃) (fun u => ⟨(e₃.forced u).1,(e₃.forced u).2.2.1⟩)
    have Z := h₄.charge (u:=u₄) (fun u => ⟨(e₄.forced u).1,(e₄.forced u).2.2.1⟩)
    have cost := cycle_min h₁.count h₂.count h₃.count h₄.count h₀.count
    rw [ind_false ex] at core
    linarith only [eq,core,cost,W,X,Y,Z,e₁.basic,e₂.basic,e₃.basic,e₄.basic,
      ind_nonneg (u₁ = 1),ind_nonneg (u₂ = 1),ind_nonneg (u₃ = 1),ind_nonneg (u₄ = 1)]

end
end Research.Modulus.SignedRows
end

section
-- FormalRows.Face
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {N : ℕ} {ι : Type*}
variable {A C T U : Finset (ZMod N)} {s : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {n : ι → ℕ} {i j : ι} {z a b c d : ZMod N}

def aSet (s : Finset ι) (P Q : ι → Finset (ZMod N)) (n : ι → ℕ) (C T : Finset (ZMod N)) :=
  marksA (chosen s P Q C T) (trim C P) (trim C Q) n

def bSet (s : Finset ι) (P Q : ι → Finset (ZMod N)) (C T : Finset (ZMod N)) :=
  marksB (chosen s P Q C T) (trim C P) (trim C Q)

def siteC (s : Finset ι) (P Q : ι → Finset (ZMod N)) (C T : Finset (ZMod N)) : Prop :=
  HasC (chosen s P Q C T) (trim C P) (trim C Q)

def siteW (s : Finset ι) (P Q : ι → Finset (ZMod N)) (C T : Finset (ZMod N)) : ℚ :=
  score (chosen s P Q C T) (trim C P) (trim C Q)

theorem aSet_rev (s : Finset ι) (P Q : ι → Finset (ZMod N)) (n : ι → ℕ)
    (sub : T ⊆ C) : aSet s Q P n C (C \ T) = aSet s P Q n C T := by
  rw [aSet,aSet,chosen_symm _ _ _ sub,marksA_symm]

theorem bSet_rev (s : Finset ι) (P Q : ι → Finset (ZMod N))
    (sub : T ⊆ C) : bSet s Q P C (C \ T) = bSet s P Q C T := by
  rw [bSet,bSet,chosen_symm _ _ _ sub,marksB_symm]

theorem siteC_rev (s : Finset ι) (P Q : ι → Finset (ZMod N))
    (sub : T ⊆ C) : siteC s Q P C (C \ T) ↔ siteC s P Q C T := by
  rw [siteC,siteC,chosen_symm _ _ _ sub,hasC_symm]

theorem siteW_rev (s : Finset ι) (P Q : ι → Finset (ZMod N))
    (sub : T ⊆ C) : siteW s Q P C (C \ T) = siteW s P Q C T := by
  rw [siteW,siteW,chosen_symm _ _ _ sub,score_symm]

structure Face (A : Finset (ZMod N)) (s : Finset ι) (P Q : ι → Finset (ZMod N))
    (z : ZMod N) (n : ι → ℕ) (C : Finset (ZMod N)) (a b c d : ZMod N) :
    Prop extends High A s P Q z where
  letters : Four a b c d
  core : C = {a,b,c,d}
  meets : Meets s P Q {a,b} {c,d}
  original : ∀ i ∈ s, n i = (P i).card

theorem Face.size (h : Face A s P Q z n C a b c d) : C.card = 4 := by
  obtain ⟨ab,ac,ad,bc,bd,cd⟩ := h.letters
  simp [h.core,ab,ac,ad,bc,bd,cd]

theorem Face.rev (h : Face A s P Q z n C a b c d) : Face A s Q P (-z) n C c d a b := by
  refine ⟨h.toHigh.symm,?_,?_,h.meets.symm,fun i hi => (h.original i hi).trans (h.bal i hi)⟩
  · have := h.letters
    unfold Four at *
    grind only
  · rw [h.core]
    ext x
    simp only [mem_insert,mem_singleton]
    tauto

theorem Face.swapP (h : Face A s P Q z n C a b c d) : Face A s P Q z n C b a c d := by
  refine ⟨h.toHigh,?_,?_,?_,h.original⟩
  · have := h.letters
    unfold Four at *
    grind only
  · rw [h.core,insert_comm]
  · rw [pair_comm]; exact h.meets

theorem Face.swapQ (h : Face A s P Q z n C a b c d) : Face A s P Q z n C a b d c := by
  refine ⟨h.toHigh,?_,?_,?_,h.original⟩
  · have := h.letters
    unfold Four at *
    grind only
  · rw [h.core,pair_comm c d]
  · rw [pair_comm d c]; exact h.meets

theorem Face.member (h : Face A s P Q z n C a b c d) (hi : i ∈ s) :
    c ∈ P i ∩ C ∨ d ∈ P i ∩ C := by
  obtain ⟨x,hx,xp⟩ := not_disjoint_iff.mp (h.meets i hi).2
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with rfl | rfl <;> simp [h.core,xp]

theorem Face.use (h : Face A s P Q z n C a b c d) (hi : i ∈ s) :
    1 ≤ (P i ∩ C).card := card_pos.mpr (by
  rcases h.member hi with e | e <;> exact ⟨_,e⟩)

theorem Face.split (h : Face A s P Q z n C a b c d) (hi : i ∈ s) :
    (trim C P i).card + (P i ∩ C).card = n i := by
  rw [h.original i hi,trim_card]

theorem Face.capacity (h : Face A s P Q z n C a b c d)
    (hi : i ∈ chosen s P Q C T) :
    n i ≤ (trim C P i).card + T.card := by
  have := h.split (chosen_subset hi)
  have := card_le_card (mem_chosen.mp hi).2.1
  omega

theorem Face.cell (h : Face A s P Q z n C a b c d) (sub : T ⊆ C) :
    Cell A (chosen s P Q C T) (trim C P) (trim C Q) n where
  toRows := h.rows C T
  board := h.board
  cross := h.cross.chosen C T
  rank i hi := by rw [h.original i (chosen_subset hi)]; exact h.big _ (chosen_subset hi)
  lp i hi := by
    have := h.split (chosen_subset hi)
    have := h.use (chosen_subset hi)
    omega
  lq i hi := by
    have := h.rev.split (chosen_subset hi)
    have := h.rev.use (chosen_subset hi)
    omega
  lower i hi := by
    have := h.split (chosen_subset hi)
    have := h.rev.split (chosen_subset hi)
    have := (mem_chosen.mp hi).2.size sub
    have := h.size
    omega
  full := by
    refine ⟨z - disp T (C \ T),?_⟩
    intro i hi eq
    obtain ⟨p,q⟩ := h.fill sub hi (by
      have := h.size
      have := h.original i (chosen_subset hi)
      have := h.bal i (chosen_subset hi)
      omega)
    rw [h.residual C (chosen_subset hi),p,q]

end
end Research.Modulus.SignedRows
end

section
-- FormalRows.BalancedFace
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {N : ℕ} {ι : Type*}
variable {A C T U : Finset (ZMod N)} {s : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {n : ι → ℕ} {i j : ι} {z a b c d : ZMod N}

theorem Face.oriented_count (h : Face A s P Q z n C a b c d)
    (sub : T ⊆ C) (size : T.card = 2)
    (o : Oriented A (chosen s P Q C T) (trim C P) (trim C Q) n) :
    (bSet s P Q C T).card ≤ 2 := by
  by_contra! no
  have bound : (bSet s P Q C T).card ≤ 3 := o.count
  have three : (bSet s P Q C T).card = 3 := by omega
  have shape (k : ι) (hk : k ∈ bSet s P Q C T) :
      P k ∩ C ∈ T.powersetCard 1 ∧ Q k ∩ C = C \ T := by
    have ck := (mem_B.mp hk).1
    have sk := chosen_subset ck
    have m := (mem_chosen.mp ck).2
    have := h.split sk
    have := h.rev.split sk
    have := o.one _ hk
    have := o.two hk
    have := (o.B_size hk).1
    have := card_sdiff_of_subset sub
    have := h.size
    exact ⟨mem_powersetCard.mpr ⟨m.1,by omega⟩,eq_of_subset_of_card_le m.negative (by omega)⟩
  have small : (bSet s P Q C T).card ≤ (T.powersetCard 1).card := by
    apply card_le_card_of_injOn (fun i => P i ∩ C)
    · exact fun _ hi => (shape _ hi).1
    · intro i hi j hj eq
      by_contra ne
      apply o.different three hi hj ne
      exact h.same_residual (chosen_subset (mem_B.mp hi).1) (chosen_subset (mem_B.mp hj).1)
        eq ((shape _ hi).2.trans (shape _ hj).2.symm)
  simp [size] at small
  omega

theorem Face.balanced (h : Face A s P Q z n C a b c d)
    (sub : T ⊆ C) (size : T.card = 2) :
    Balanced A (chosen s P Q C T) (trim C P) (trim C Q) n where
  toCell := h.cell sub
  positive i hi := by
    have := h.capacity hi
    have := (h.cell sub).rank i hi
    omega
  negative i hi := by
    have := h.rev.capacity (T:=C \ T) (i:=i) (by rw [chosen_symm _ _ _ sub]; exact hi)
    have := (h.cell sub).rank i hi
    have := card_sdiff_of_subset sub
    have := h.size
    omega
  top := by
    rcases (h.cell sub).orientation with f | f | ⟨e,_,_⟩
    · exact h.oriented_count sub size f
    · change (bSet s P Q C T).card ≤ 2
      rw [← bSet_rev s P Q sub]
      apply h.rev.oriented_count sdiff_subset (by rw [card_sdiff_of_subset sub,h.size,size])
      rw [chosen_symm _ _ _ sub]
      exact f
    · exact e.le

theorem Face.center [NeZero N] (h : Face A s P Q z n C a b c d) :
    Center (siteW s P Q C {c,d}) (aSet s P Q n C {c,d}).card (bSet s P Q C {c,d}).card
      (siteC s P Q C {c,d}) :=
  (h.balanced (T:={c,d}) (by simp [h.core,insert_subset_iff,singleton_subset_iff])
    (card_pair h.letters.2.2.2.2.2)).center

end
end Research.Modulus.SignedRows
end

section
-- FormalRows.IncidenceA
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {N : ℕ} {ι : Type*}
variable {A C T U : Finset (ZMod N)} {s : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {n : ι → ℕ} {i j : ι} {z a b c d : ZMod N}

theorem mem_aSet : i ∈ aSet s P Q n C T ↔
    i ∈ marksA s (trim C P) (trim C Q) n ∧ Matches C T (P i) (Q i) := by
  simp only [aSet,mem_A,mem_chosen]
  tauto

theorem mem_bSet : i ∈ bSet s P Q C T ↔
    i ∈ marksB s (trim C P) (trim C Q) ∧ Matches C T (P i) (Q i) := by
  simp only [bSet,mem_B,mem_chosen]
  tauto

theorem matches_core {L R : Finset (ZMod N)} (sub : T ⊆ C) :
    Matches C T L R ↔ L ∩ C ⊆ T ∧ R ∩ C ⊆ C \ T := by
  refine ⟨fun h => ⟨h.1,h.negative⟩,fun h => ⟨h.1,disjoint_left.mpr ?_⟩⟩
  intro x hx xt
  exact (mem_sdiff.mp (h.2 (mem_inter.mpr ⟨hx,sub xt⟩))).2 xt

theorem Face.singleton_core (h : Face A s P Q z n C a b c d) (hi : i ∈ s)
    (p : (trim C P i).card = 2) (rank : n i = 3) :
    ∃ x, (x = c ∨ x = d) ∧ P i ∩ C = {x} := by
  have := h.split hi
  obtain ⟨x,hx⟩ := card_eq_one.mp (show (P i ∩ C).card = 1 by omega)
  have := h.member hi
  rw [hx,mem_singleton,mem_singleton] at this
  exact ⟨x,by grind only,hx⟩

theorem Face.a_pattern (h : Face A s P Q z n C a b c d)
    (hi : i ∈ marksA s (trim C P) (trim C Q) n) :
    ∃ x y, (x = c ∨ x = d) ∧ (y = a ∨ y = b) ∧ P i ∩ C = {x} ∧ Q i ∩ C = {y} ∧
      ∀ T ⊆ C, i ∈ aSet s P Q n C T ↔ x ∈ T ∧ y ∉ T := by
  obtain ⟨si,p,q,r⟩ := mem_A.mp hi
  obtain ⟨x,hx,px⟩ := h.singleton_core si p r
  obtain ⟨y,hy,qy⟩ := h.rev.singleton_core si q r
  refine ⟨x,y,hx,hy,px,qy,?_⟩
  intro T sub
  have yc : y ∈ C := (mem_inter.mp (show y ∈ Q i ∩ C by rw [qy]; simp)).2
  simp only [mem_aSet,hi,true_and,matches_core sub,px,qy,singleton_subset_iff,mem_sdiff,yc]

theorem Face.fixed_A (h : Face A s P Q z n C a b c d) :
    Fixed A (aSet s P Q n C {a,c}) (trim C P) (trim C Q) (z - disp {c} {b}) := by
  have sub : aSet s P Q n C {a,c} ⊆ s := fun _ hi => (mem_A.mp (mem_aSet.mp hi).1).1
  have both (k : ι) (hk : k ∈ aSet s P Q n C {a,c}) : P k ∩ C = {c} ∧ Q k ∩ C = {b} := by
    obtain ⟨x,y,xs,ys,px,qy,pattern⟩ := h.a_pattern (mem_aSet.mp hk).1
    have mem := (pattern {a,c} (by simp [h.core,insert_subset_iff,singleton_subset_iff])).mp hk
    have diff := h.letters
    simp only [Four,mem_insert,mem_singleton] at diff mem
    grind only
  exact (h.toFixed.mono sub).trim_of_common (fun k hk => (both k hk).1) (fun k hk => (both k hk).2)

theorem Face.corner [NeZero N] (h : Face A s P Q z n C a b c d) :
    Corner (siteW s P Q C {a,c}) (aSet s P Q n C {a,c}).card (bSet s P Q C {a,c}).card
      (siteC s P Q C {a,c}) :=
  (h.balanced (T:={a,c}) (by simp [h.core,insert_subset_iff,singleton_subset_iff])
    (card_pair h.letters.2.1)).corner h.fixed_A

theorem Face.edge_A [DecidableEq ι] (h : Face A s P Q z n C a b c d) :
    aSet s P Q n C {c} = aSet s P Q n C {a,c} ∪ aSet s P Q n C {b,c} ∧
    Disjoint (aSet s P Q n C {a,c}) (aSet s P Q n C {b,c}) := by
  have sa : ({a,c} : Finset _) ⊆ C := by simp [h.core,insert_subset_iff,singleton_subset_iff]
  have sb : ({b,c} : Finset _) ⊆ C := by simp [h.core,insert_subset_iff,singleton_subset_iff]
  have sc : ({c} : Finset _) ⊆ C := by simp [h.core]
  have diff := h.letters
  unfold Four at diff
  constructor
  · ext i
    by_cases hi : i ∈ marksA s (trim C P) (trim C Q) n
    · obtain ⟨x,y,xs,ys,_,_,pattern⟩ := h.a_pattern hi
      simp only [mem_union,pattern _ sa,pattern _ sb,pattern _ sc,mem_insert,mem_singleton]
      grind only
    · simp [mem_aSet,hi]
  · apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨x,y,_,ys,_,_,pattern⟩ := h.a_pattern (mem_aSet.mp hi).1
    rw [pattern _ sa] at hi
    rw [pattern _ sb] at hj
    simp only [mem_insert,mem_singleton] at hi hj
    grind only

theorem Face.center_A [DecidableEq ι] (h : Face A s P Q z n C a b c d) :
    aSet s P Q n C {c,d} = aSet s P Q n C {c} ∪ aSet s P Q n C {d} ∧
    Disjoint (aSet s P Q n C {c}) (aSet s P Q n C {d}) := by
  have sc : ({c} : Finset _) ⊆ C := by simp [h.core]
  have sd : ({d} : Finset _) ⊆ C := by simp [h.core]
  have ss : ({c,d} : Finset _) ⊆ C := by simp [h.core,insert_subset_iff,singleton_subset_iff]
  have diff := h.letters
  unfold Four at diff
  constructor
  · ext i
    by_cases hi : i ∈ marksA s (trim C P) (trim C Q) n
    · obtain ⟨x,y,xs,ys,_,_,pattern⟩ := h.a_pattern hi
      simp only [mem_union,pattern _ sc,pattern _ sd,pattern _ ss,mem_insert,mem_singleton]
      grind only
    · simp [mem_aSet,hi]
  · apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨x,y,_,_,_,_,pattern⟩ := h.a_pattern (mem_aSet.mp hi).1
    rw [pattern _ sc] at hi
    rw [pattern _ sd] at hj
    simp only [mem_singleton] at hi hj
    grind only

theorem Face.sum_A (h : Face A s P Q z n C a b c d) :
    (aSet s P Q n C {c,d}).card =
      (aSet s P Q n C {a,c}).card + (aSet s P Q n C {b,c}).card +
      (aSet s P Q n C {b,d}).card + (aSet s P Q n C {a,d}).card := by
  classical
  rw [h.center_A.1,card_union_of_disjoint h.center_A.2,
    h.edge_A.1,card_union_of_disjoint h.edge_A.2,
    h.swapQ.swapP.edge_A.1,card_union_of_disjoint h.swapQ.swapP.edge_A.2]
  omega

end
end Research.Modulus.SignedRows
end

section
-- FormalRows.IncidenceB
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {N : ℕ} {ι : Type*}
variable {A C T U : Finset (ZMod N)} {s : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {n : ι → ℕ} {i j : ι} {z a b c d : ZMod N}

def Bpart (a b c d : ZMod N) (L R : Finset (ZMod N)) : Prop :=
  (L = {c} ∧ (R = {a,b} ∨ R = {a,d} ∨ R = {b,d})) ∨
  (L = {d} ∧ (R = {a,b} ∨ R = {a,c} ∨ R = {b,c}))

def matchValue (L R T : Finset (ZMod N)) : ℚ := ind (L ⊆ T ∧ Disjoint R T)

theorem Face.Bpart (h : Face A s P Q z n C a b c d) (hi : i ∈ s) (rank : n i = 3)
    (p : (trim C P i).card = 2) (q : (trim C Q i).card = 1) :
    SignedRows.Bpart a b c d (P i ∩ C) (Q i ∩ C) := by
  obtain ⟨x,hx,px⟩ := h.singleton_core hi p rank
  have := h.rev.split hi
  obtain ⟨y,w,yw,qy⟩ := card_eq_two.mp (show (Q i ∩ C).card = 2 by omega)
  have ys : ({y,w} : Finset _) ⊆ C := by rw [← qy]; exact inter_subset_right
  have dj : Disjoint (P i ∩ C) (Q i ∩ C) := (h.disj i hi).mono inter_subset_left inter_subset_left
  rw [px,qy] at dj ⊢
  rw [h.core] at ys
  simp only [insert_subset_iff,singleton_subset_iff,disjoint_singleton_left,mem_insert,
    mem_singleton,SignedRows.Bpart,pair_eq_or,singleton_inj] at ys dj ⊢
  grind (splits := 24) only

theorem Face.pattern_B (h : Face A s P Q z n C a b c d)
    (hi : i ∈ marksB s (trim C P) (trim C Q)) :
    SignedRows.Bpart a b c d (P i ∩ C) (Q i ∩ C) ∨
    SignedRows.Bpart c d a b (Q i ∩ C) (P i ∩ C) := by
  have si := (mem_B.mp hi).1
  have m : i ∈ bSet s P Q C (P i ∩ C) :=
    mem_bSet.mpr ⟨hi,Subset.refl _,(h.disj i si).symm.mono_right inter_subset_left⟩
  have size := (h.cell (T:=P i ∩ C) inter_subset_right).B_size m
  rcases size with ⟨rank,⟨p,q⟩|⟨p,q⟩⟩
  · exact Or.inl (h.Bpart si rank p q)
  · exact Or.inr (h.rev.Bpart si rank q p)

set_option maxHeartbeats 800000 in
theorem matchValue_flow {L R : Finset (ZMod N)} (diff : Four a b c d)
    (shape : Bpart a b c d L R ∨ Bpart c d a b R L) :
    matchValue L R {c} + matchValue L R {b,c,d} + matchValue L R {d} + matchValue L R {a,c,d} =
      matchValue L R {a,c} + matchValue L R {b,c} + matchValue L R {b,d} + matchValue L R {a,d} +
        matchValue L R {c,d} := by
  obtain ⟨ab,ac,ad,bc,bd,cd⟩ := diff
  have ba := ab.symm
  have ca := ac.symm
  have da := ad.symm
  have cb := bc.symm
  have db := bd.symm
  have dc := cd.symm
  unfold Bpart at shape
  rcases shape with
    (⟨rfl,rfl|rfl|rfl⟩|⟨rfl,rfl|rfl|rfl⟩) | (⟨rfl,rfl|rfl|rfl⟩|⟨rfl,rfl|rfl|rfl⟩)
  all_goals
    simp only [matchValue,ind,insert_subset_iff,singleton_subset_iff,
      disjoint_insert_left,disjoint_singleton_left,mem_insert,mem_singleton]
    simp [*]

theorem bSet_sum (s : Finset ι) (P Q : ι → Finset (ZMod N)) (sub : T ⊆ C) :
    ((bSet s P Q C T).card : ℚ) = ∑ i ∈ marksB s (trim C P) (trim C Q),
      matchValue (P i ∩ C) (Q i ∩ C) T := by
  unfold matchValue
  rw [sum_ind_eq]
  congr 2
  ext i
  simp only [mem_bSet,mem_filter,Matches]
  have iff0 : Disjoint (Q i) T ↔ Disjoint (Q i ∩ C) T := by
    refine ⟨fun h => h.mono_left inter_subset_left,fun h => disjoint_left.mpr ?_⟩
    intro x hx xt
    exact disjoint_left.mp h (mem_inter.mpr ⟨hx,sub xt⟩) xt
  rw [iff0]

set_option maxHeartbeats 800000 in
theorem Face.sum_B (h : Face A s P Q z n C a b c d) :
    (bSet s P Q C {c}).card + (bSet s P Q C {b,c,d}).card +
      (bSet s P Q C {d}).card + (bSet s P Q C {a,c,d}).card =
    (bSet s P Q C {a,c}).card + (bSet s P Q C {b,c}).card +
      (bSet s P Q C {b,d}).card + (bSet s P Q C {a,d}).card +
      (bSet s P Q C {c,d}).card := by
  apply Nat.cast_injective (R:=ℚ)
  simp only [Nat.cast_add]
  have flow := sum_congr (show marksB s (trim C P) (trim C Q) = _ from rfl)
    (fun _ hi => matchValue_flow h.letters (h.pattern_B hi))
  simp only [sum_add_distrib] at flow
  rw [bSet_sum _ _ _ (by simp [h.core]),bSet_sum _ _ _ (by simp [h.core]),
    bSet_sum _ _ _ (by simp [h.core]),bSet_sum _ _ _ (by simp [h.core,insert_subset_iff,singleton_subset_iff]),
    bSet_sum _ _ _ (by simp [h.core,insert_subset_iff,singleton_subset_iff]),
    bSet_sum _ _ _ (by simp [h.core,insert_subset_iff,singleton_subset_iff]),
    bSet_sum _ _ _ (by simp [h.core,insert_subset_iff,singleton_subset_iff]),
    bSet_sum _ _ _ (by simp [h.core,insert_subset_iff,singleton_subset_iff]),
    bSet_sum _ _ _ (by simp [h.core,insert_subset_iff,singleton_subset_iff])]
  exact flow

end
end Research.Modulus.SignedRows
end

section
-- FormalRows.Edges
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {N : ℕ} {ι : Type*}
variable {A C T U : Finset (ZMod N)} {s : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {n : ι → ℕ} {i j : ι} {z a b c d : ZMod N}

theorem Face.positive_edge (h : Face A s P Q z n C a b c d)
    (hi : i ∈ chosen s P Q C {c}) : 2 ≤ (trim C P i).card := by
  have cap := h.capacity hi
  rw [card_singleton] at cap
  have := h.big i (chosen_subset hi)
  have := h.original i (chosen_subset hi)
  omega

theorem Face.edge_oriented (h : Face A s P Q z n C a b c d) :
    Oriented A (chosen s P Q C {c}) (trim C P) (trim C Q) n := by
  have cell := h.cell (T:={c}) (by simp [h.core])
  refine ⟨cell,?_⟩
  intro i hi
  have := (cell.B_size hi).2
  have := h.positive_edge (mem_B.mp hi).1
  omega

theorem Face.edge_22 (h : Face A s P Q z n C a b c d) :
    small22 (chosen s P Q C {c}) (trim C P) (trim C Q) = aSet s P Q n C {c} := by
  ext i
  simp only [aSet,marksA,small22,mem_filter]
  constructor
  · intro hi
    have cap := h.capacity hi.1
    rw [card_singleton] at cap
    have := h.big i (chosen_subset hi.1)
    have := h.original i (chosen_subset hi.1)
    exact ⟨hi,by omega⟩
  · exact And.left

theorem Face.edge_not_C (h : Face A s P Q z n C a b c d)
    (three : (bSet s P Q C {c}).card = 3) (mem : c ∈ T) : ¬ siteC s P Q C T := by
  rintro ⟨j,hj,p,q⟩
  obtain ⟨x,hx⟩ := card_eq_one.mp q
  apply h.edge_oriented.no_common three (x:=x)
  intro i hi
  have ci := (mem_B.mp hi).1
  have ne : i ≠ j := by
    rintro rfl
    have := h.positive_edge ci
    omega
  obtain ⟨y,hy,yj⟩ := h.cross.comparable (singleton_subset_iff.mpr mem) ci hj ne
  exact (show y = x by simpa [hx] using yj) ▸ hy

theorem Face.edge [NeZero N] (h : Face A s P Q z n C a b c d) :
    Edge (siteW s P Q C {c}) (bSet s P Q C {c}).card
      (aSet s P Q n C {a,c}).card (aSet s P Q n C {b,c}).card
      (siteC s P Q C {a,c}) (siteC s P Q C {b,c}) (siteC s P Q C {c,d}) := by
  classical
  have o := h.edge_oriented
  have no : ¬ siteC s P Q C {c} := by
    rintro ⟨i,hi,p,_⟩
    have := h.positive_edge hi
    omega
  have eq := h.edge_A.1
  have dj := h.edge_A.2
  have count : (aSet s P Q n C {c}).card =
      (aSet s P Q n C {a,c}).card + (aSet s P Q n C {b,c}).card := by
    rw [eq,card_union_of_disjoint dj]
  refine ⟨o.count,o.edge_bound no ?_,?_⟩
  · intro zero
    have lhs := o.edge_marked (fun _ hi => h.positive_edge hi) zero h.fixed_A
      (by rw [h.edge_22,eq]; exact subset_union_left)
    have rhs := o.edge_marked (fun _ hi => h.positive_edge hi) zero h.swapP.fixed_A
      (by rw [h.edge_22,eq]; exact subset_union_right)
    rw [h.edge_22,count,Nat.cast_add] at lhs rhs
    exact ⟨by linarith,by linarith⟩
  · intro three
    have zero : (aSet s P Q n C {c}).card = 0 := o.no_A three
    refine ⟨by omega,by omega,h.edge_not_C three (by simp),
      h.edge_not_C three (by simp),h.edge_not_C three (by simp)⟩

theorem Face.upper_edge [NeZero N] (h : Face A s P Q z n C a b c d) :
    Edge (siteW s P Q C {b,c,d}) (bSet s P Q C {b,c,d}).card
      (aSet s P Q n C {b,c}).card (aSet s P Q n C {b,d}).card
      (siteC s P Q C {b,c}) (siteC s P Q C {b,d}) (siteC s P Q C {c,d}) := by
  have edge := h.rev.edge.symm
  have e : ({b,c,d} : Finset _) ⊆ C := by simp [h.core]
  have x : ({b,c} : Finset _) ⊆ C := by simp [h.core,insert_subset_iff,singleton_subset_iff]
  have y : ({b,d} : Finset _) ⊆ C := by simp [h.core,insert_subset_iff,singleton_subset_iff]
  have r : ({c,d} : Finset _) ⊆ C := by simp [h.core,insert_subset_iff,singleton_subset_iff]
  have diff := h.letters
  unfold Four at diff
  have ee : C \ {b,c,d} = {a} := by
    rw [h.core]; ext t; simp only [mem_sdiff,mem_insert,mem_singleton]; grind only
  have xx : C \ {b,c} = {d,a} := by
    rw [h.core]; ext t; simp only [mem_sdiff,mem_insert,mem_singleton]; grind only
  have yy : C \ {b,d} = {c,a} := by
    rw [h.core]; ext t; simp only [mem_sdiff,mem_insert,mem_singleton]; grind only
  have rr : C \ {c,d} = {a,b} := by
    rw [h.core]; ext t; simp only [mem_sdiff,mem_insert,mem_singleton]; grind only
  rw [← siteW_rev _ _ _ e,← bSet_rev _ _ _ e,← aSet_rev _ _ _ _ x,← aSet_rev _ _ _ _ y,
    ← siteC_rev _ _ _ x,← siteC_rev _ _ _ y,← siteC_rev _ _ _ r,ee,xx,yy,rr]
  exact edge

end
end Research.Modulus.SignedRows
end

section
-- FormalRows.Single
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {N : ℕ} [NeZero N] {ι : Type*}
variable {A C : Finset (ZMod N)} {s : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {n : ι → ℕ} {z a b c d : ZMod N}

theorem Face.scores (h : Face A s P Q z n C a b c d) :
    siteW s P Q C {c,d} + siteW s P Q C {a,c} + siteW s P Q C {b,c} +
      siteW s P Q C {b,d} + siteW s P Q C {a,d} + siteW s P Q C {c} +
      siteW s P Q C {b,c,d} + siteW s P Q C {d} + siteW s P Q C {a,c,d} ≤ 24 := by
  have center := h.center
  rw [h.sum_A] at center
  have third := h.swapQ.edge.symm
  rw [pair_comm d c] at third
  exact nine_scores h.corner h.swapP.corner h.swapP.swapQ.corner h.swapQ.corner center
    h.edge h.upper_edge third h.swapP.upper_edge.symm h.sum_B

theorem Face.bound (h : Face A s P Q z n C a b c d) : total s P Q ≤ 51/256 := by
  have cov := cover_one h.letters h.meets
  rw [← h.core] at cov
  have bound : 2^C.card * total s P Q ≤
      localMass s P Q C {c} + localMass s P Q C {d} + localMass s P Q C {a,c} +
      localMass s P Q C {a,d} + localMass s P Q C {b,c} + localMass s P Q C {b,d} +
      localMass s P Q C {c,d} + localMass s P Q C {a,c,d} + localMass s P Q C {b,c,d} := by
    apply le_trans (cov.sum h.disj)
    simp only [add_assoc]
    repeat' apply sum_cons_le _ _ (localMass_nonneg s P Q C)
    exact le_of_eq (sum_singleton _ _)
  have w := h.scores
  rw [h.size] at bound
  unfold siteW score at w
  unfold localMass at bound
  linarith only [w,bound]

theorem Fixed.balanced_single (h : Fixed A s P Q z) (board : Board A)
    (bal : ∀ i ∈ s, (P i).card = (Q i).card) (big : ∀ i ∈ s, 2 ≤ (P i).card)
    (single : (rankRows s P 2).card = 1) :
    ∑ i ∈ s, mass (P i).card (Q i).card ≤ 67/256 := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (rankRows s P 2).card by omega)
  have pairs := h.pairs board bal
  have p := pairs.left i hi
  have q := pairs.right i hi
  obtain ⟨a,b,_,pi⟩ := card_eq_two.mp p
  obtain ⟨c,d,_,qi⟩ := card_eq_two.mp q
  have letters := pair_disj p q (pairs.disj i hi) pi qi
  have meet := h.meets board bal i hi
  rw [pi,qi] at meet
  have face : Face A (SignedRows.higher s P) P Q z (fun k => (P k).card) {a,b,c,d} a b c d :=
    ⟨h.higher board bal big,letters,rfl,meet,fun _ _ => rfl⟩
  change total s P Q ≤ 67/256
  rw [total_higher bal,single,Nat.cast_one]
  linarith only [face.bound]

end
end Research.Modulus.SignedRows
end

section
-- FormalRows.Main
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {N : ℕ} [NeZero N] {ι : Type*}
variable {A : Finset (ZMod N)} {s : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {z : ZMod N}

theorem Fixed.balanced_small (h : Fixed A s P Q z) (board : Board A)
    (bal : ∀ i ∈ s, (P i).card = (Q i).card) (big : ∀ i ∈ s, 2 ≤ (P i).card) :
    ∑ i ∈ s, mass (P i).card (Q i).card ≤ 67/256 := by
  by_cases none : (rankRows s P 2).card = 0
  · have large (i : ι) (hi : i ∈ s) : 3 ≤ (P i).card := by
      have ne : (P i).card ≠ 2 := by
        intro eq
        have := card_pos.mpr (show (rankRows s P 2).Nonempty from ⟨i,mem_filter.mpr ⟨hi,eq⟩⟩)
        omega
      have := big i hi
      omega
    exact (h.balanced_large board bal large).trans (by norm_num)
  by_cases one : (rankRows s P 2).card = 1
  · exact h.balanced_single board bal big one
  exact (h.balanced_multiple board bal big (by omega)).trans (by norm_num)

theorem Fixed.balanced_slope (h : Fixed A s P Q z) (board : Board A)
    (bal : ∀ i ∈ s, (P i).card = (Q i).card) (big : ∀ i ∈ s, 2 ≤ (P i).card) :
    ∑ i ∈ s, mass (P i).card (Q i).card ≤
      67/256 + 3/512 - (3/512) * (rankRows s P 2).card := by
  by_cases multiple : 2 ≤ (rankRows s P 2).card
  · have count : ((rankRows s P 2).card : ℚ) ≤ 3 := by exact_mod_cast h.rank_two_count board bal
    linarith only [count,h.balanced_multiple board bal big multiple]
  · have count : ((rankRows s P 2).card : ℚ) ≤ 1 := by
      exact_mod_cast (show (rankRows s P 2).card ≤ 1 by omega)
    linarith only [count,h.balanced_small board bal big]

end
end Research.Modulus.SignedRows
end
