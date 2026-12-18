import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Logic.Relation

open Finset Relation

namespace TwoHole

def Jump (d : ℕ) (A B : Finset ℕ) : Prop :=
  ∃ i ∈ range d, ∃ s ∈ ({1,d-1} : Finset ℕ),
    let j := (i+s) % d
    let z := (j+s) % d
    i ∈ A ∧ j ∈ A ∧ z ∉ A ∧ B = insert z ((A.erase i).erase j)

abbrev Path (d : ℕ) := ReflTransGen (Jump d)

def start (d h : ℕ) := range d \ ({0,h} : Finset ℕ)

variable {d : ℕ} {A B : Finset ℕ}

lemma nextSite {i j : ℕ} (hj : j < d) (h : i+1 = j ∨ i+1 = d+j) :
    (i+1) % d = j := by
  rcases h with h|h
  · rw [h, Nat.mod_eq_of_lt hj]
  · rw [h, Nat.add_mod_left, Nat.mod_eq_of_lt hj]

lemma prevSite {i j : ℕ} (hj : j < d) (h : j+1 = i ∨ j+1 = d+i) :
    (i+(d-1)) % d = j := by
  rcases h with h|h
  · rw [show i+(d-1) = d+j by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hj]
  · rw [show i+(d-1) = j by omega, Nat.mod_eq_of_lt hj]

lemma forward (i j z : ℕ)
    (h : i < d ∧ j < d ∧ z < d ∧ (i+1 = j ∨ i+1 = d+j) ∧ (j+1 = z ∨ j+1 = d+z))
    (p : i ∈ A ∧ j ∈ A ∧ z ∉ A)
    (q : ∀ x, x ∈ B ↔ x = z ∨ x ≠ j ∧ x ≠ i ∧ x ∈ A) : Jump d A B := by
  obtain ⟨hi,hj,hz,hij,hjz⟩ := h
  refine ⟨i, mem_range.mpr hi, 1, by simp, ?_⟩
  dsimp only
  rw [nextSite hj hij, nextSite hz hjz]
  refine ⟨p.1,p.2.1,p.2.2,Finset.ext fun x => ?_⟩
  simpa only [mem_insert, mem_erase] using q x

lemma backward (i j z : ℕ)
    (h : i < d ∧ j < d ∧ z < d ∧ (j+1 = i ∨ j+1 = d+i) ∧ (z+1 = j ∨ z+1 = d+j))
    (p : i ∈ A ∧ j ∈ A ∧ z ∉ A)
    (q : ∀ x, x ∈ B ↔ x = z ∨ x ≠ j ∧ x ≠ i ∧ x ∈ A) : Jump d A B := by
  obtain ⟨hi,hj,hz,hij,hjz⟩ := h
  refine ⟨i, mem_range.mpr hi, d-1, by simp, ?_⟩
  dsimp only
  rw [prevSite hj hij, prevSite hz hjz]
  refine ⟨p.1,p.2.1,p.2.2,Finset.ext fun x => ?_⟩
  simpa only [mem_insert, mem_erase] using q x

def block (t k d : ℕ) := range t ∪ insert k (Ico (k+2) d)

lemma leftSweep (l n : ℕ) (hd : l+2*n+3 < d) :
    Path d (insert (l+2*n+3) (Ico l (l+2*n+2))) {l+2,l+3} := by
  induction n with
  | zero =>
    apply ReflTransGen.single
    exact forward (l) (l+1) (l+2) (by omega)
      (by simp)
      (by intro x; simp; omega)
  | succ n ih =>
    have a : Jump d (insert (l+2*(n+1)+3) (Ico l (l+2*(n+1)+2)))
        (insert (l+2*n+5) (insert (l+2*n+4) (Ico l (l+2*n+2)))) := by
      exact forward (l+2*n+2) (l+2*n+3) (l+2*n+4) (by omega)
        (by simp; omega)
        (by intro x; simp; omega)
    refine ReflTransGen.head a (ReflTransGen.head ?_ (ih (by omega)))
    exact backward (l+2*n+5) (l+2*n+4) (l+2*n+3) (by omega)
      (by simp)
      (by intro x; simp; omega)

lemma firstPair (l : ℕ) (hl : 3 ≤ l) (hd : l+6 ≤ d) (hp : d % 2 = l % 2) :
    Path d (insert 1 (Ico l d)) {l+2,l+3} := by
  have a : Jump d (insert 1 (Ico l d)) (insert 0 (insert 1 (Ico l (d-2)))) := by
    exact forward (d-2) (d-1) (0) (by omega)
      (by simp; omega)
      (by intro x; simp; omega)
  have b : Jump d (insert 0 (insert 1 (Ico l (d-2)))) (insert (d-1) (Ico l (d-2))) := by
    exact backward (1) (0) (d-1) (by omega)
      (by simp; omega)
      (by intro x; simp; omega)
  refine ReflTransGen.head a (ReflTransGen.head b ?_)
  obtain ⟨n, hn⟩ : ∃ n : ℕ, d = l+2*n+4 := ⟨(d-l-4)/2, by omega⟩
  rw [show d-1 = l+2*n+3 by omega, show d-2 = l+2*n+2 by omega]
  exact leftSweep l n (by omega)

lemma twoEnds (l : ℕ) (hl : 3 ≤ l) (hd : l+6 ≤ d) (hp : d % 2 = l % 2)
    (ha : Path d A (insert 1 (Ico l d))) :
    Path d A {l+1} ∧ Path d A {l+4} := by
  have p := ha.trans (firstPair l hl hd hp)
  constructor
  · apply p.tail
    exact backward (l+3) (l+2) (l+1) (by omega)
      (by simp)
      (by intro x; simp; omega)
  · apply p.tail
    exact forward (l+2) (l+3) (l+4) (by omega)
      (by simp)
      (by intro x; simp; omega)


lemma rightSweep (n k t : ℕ) (ht : t ≤ k) (hd : k+2*n+2 ≤ d) :
    Path d (block t k d) (block t (k+2*n) d) := by
  induction n generalizing k with
  | zero =>
    rw [Nat.mul_zero, Nat.add_zero]
  | succ n ih =>
    have a : Jump d (block t k d) (range t ∪ insert k (insert (k+1) (Ico (k+4) d))) := by
      exact backward (k+3) (k+2) (k+1) (by omega)
        (by simp [block]; omega)
        (by intro x; simp [block]; omega)
    rw [show k+2*(n+1) = k+2+2*n by omega]
    refine ReflTransGen.head a (ReflTransGen.head ?_ (ih (k+2) (by omega) (by omega)))
    exact forward (k) (k+1) (k+2) (by omega)
      (by simp; omega)
      (by intro x; simp [block]; omega)

lemma oddEnd (hd : 11 ≤ d) (hp : d % 2 = 1) : Path d (start d 2) {d-2} := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, d = 1+2*n+4 := ⟨(d-5)/2, by omega⟩
  have a := rightSweep (d := d) n 1 0 (by omega) (by omega)
  rw [show start d 2 = block 0 1 d by
    ext x
    simp only [start, block, mem_sdiff, mem_range, mem_insert, mem_singleton, mem_union, mem_Ico]
    omega]
  refine a.trans (ReflTransGen.head (b := ({d-4,d-3} : Finset ℕ)) ?_ (ReflTransGen.single ?_))
  ·
    exact backward (d-1) (d-2) (d-3) (by omega)
      (by simp [block]; omega)
      (by intro x; simp [block]; omega)
  ·
    exact forward (d-4) (d-3) (d-2) (by omega)
      (by simp; omega)
      (by intro x; simp; omega)

lemma evenEnd (hd : 10 ≤ d) (hp : d % 2 = 0) : Path d (start d 4) {d-1} := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, d = 3+2*n+5 := ⟨(d-8)/2, by omega⟩
  have a : Jump d (start d 4) (block 1 3 d) := by
    exact backward (2) (1) (0) (by omega)
      (by simp [start]; omega)
      (by intro x; simp [start, block]; omega)
  have b := rightSweep (d := d) n 3 1 (by omega) (by omega)
  have c : Jump d (block 1 (3+2*n) d) {0,d-5,d-4,d-1} := by
    exact backward (d-2) (d-3) (d-4) (by omega)
      (by simp [block]; omega)
      (by intro x; simp [block]; omega)
  have e : Jump d {0,d-5,d-4,d-1} {d-5,d-4,d-2} := by
    exact backward (0) (d-1) (d-2) (by omega)
      (by simp; omega)
      (by intro x; simp; omega)
  have f : Jump d {d-5,d-4,d-2} {d-3,d-2} := by
    exact forward (d-5) (d-4) (d-3) (by omega)
      (by simp; omega)
      (by intro x; simp; omega)
  refine (ReflTransGen.head a b |>.tail c |>.tail e |>.tail f).tail ?_
  exact forward (d-3) (d-2) (d-1) (by omega)
    (by simp; omega)
    (by intro x; simp; omega)

lemma evenPair (hd : 10 ≤ d) (hp : d % 2 = 0) :
    Path d (start d 4) {5} ∧ Path d (start d 4) {8} := by
  refine twoEnds 4 (by omega) (by omega) (by omega) (ReflTransGen.single ?_)
  exact forward (2) (3) (4) (by omega)
    (by simp [start]; omega)
    (by intro x; simp [start]; omega)

lemma oddPair (hd : 11 ≤ d) (hp : d % 2 = 1) :
    Path d (start d 2) {4} ∧ Path d (start d 2) {7} := by
  refine twoEnds 3 (by omega) (by omega) (by omega) ?_
  rw [show start d 2 = insert 1 (Ico 3 d) by
    ext x
    simp only [start, mem_sdiff, mem_range, mem_insert, mem_singleton, mem_Ico]
    omega]

lemma nineMove (i s : ℕ)
    (h : i < 9 ∧ s ∈ ({1,8} : Finset ℕ) ∧
      let j := (i+s) % 9
      let z := (j+s) % 9
      i ∈ A ∧ j ∈ A ∧ z ∉ A ∧ B = insert z ((A.erase i).erase j)) : Jump 9 A B :=
  ⟨i, mem_range.mpr h.1, s, h.2.1, h.2.2⟩

lemma nineTo2 : Path 9 (start 9 4) {2} := by
  have h0 : Jump 9 (start 9 4) {1,2,3,4,7,8} := nineMove 6 8 (by decide)
  have h1 : Jump 9 {1,2,3,4,7,8} {1,2,5,7,8} := nineMove 3 1 (by decide)
  have h2 : Jump 9 {1,2,5,7,8} {3,5,7,8} := nineMove 1 1 (by decide)
  have h3 : Jump 9 {3,5,7,8} {3,5,6} := nineMove 8 8 (by decide)
  have h4 : Jump 9 {3,5,6} {3,4} := nineMove 6 8 (by decide)
  have h5 : Jump 9 {3,4} {2} := nineMove 4 8 (by decide)
  exact ReflTransGen.single h0 |>.tail h1 |>.tail h2 |>.tail h3 |>.tail h4 |>.tail h5

lemma nineTo5 : Path 9 (start 9 4) {5} := by
  have h0 : Jump 9 (start 9 4) {1,2,3,4,7,8} := nineMove 6 8 (by decide)
  have h1 : Jump 9 {1,2,3,4,7,8} {1,2,5,7,8} := nineMove 3 1 (by decide)
  have h2 : Jump 9 {1,2,5,7,8} {3,5,7,8} := nineMove 1 1 (by decide)
  have h3 : Jump 9 {3,5,7,8} {3,5,6} := nineMove 8 8 (by decide)
  have h4 : Jump 9 {3,5,6} {3,4} := nineMove 6 8 (by decide)
  have h5 : Jump 9 {3,4} {5} := nineMove 3 1 (by decide)
  exact ReflTransGen.single h0 |>.tail h1 |>.tail h2 |>.tail h3 |>.tail h4 |>.tail h5

lemma nineTo8 : Path 9 (start 9 4) {8} := by
  have h0 : Jump 9 (start 9 4) {0,1,2,3,5,6} := nineMove 7 1 (by decide)
  have h1 : Jump 9 {0,1,2,3,5,6} {2,3,5,6,8} := nineMove 1 8 (by decide)
  have h2 : Jump 9 {2,3,5,6,8} {1,5,6,8} := nineMove 3 8 (by decide)
  have h3 : Jump 9 {1,5,6,8} {1,7,8} := nineMove 5 1 (by decide)
  have h4 : Jump 9 {1,7,8} {0,1} := nineMove 7 1 (by decide)
  have h5 : Jump 9 {0,1} {8} := nineMove 1 8 (by decide)
  exact ReflTransGen.single h0 |>.tail h1 |>.tail h2 |>.tail h3 |>.tail h4 |>.tail h5

open scoped Classical in
def enough (d : ℕ) (A : Finset ℕ) : Prop := 3 ≤ ((range d).filter fun i => Path d A {i}).card

open scoped Classical in
lemma three (x y z : ℕ) (h : x < y ∧ y < z ∧ z < d)
    (a : Path d A {x}) (b : Path d A {y}) (c : Path d A {z}) :
    3 ≤ ((range d).filter fun i => Path d A {i}).card := by
  have sub : ({x,y,z} : Finset ℕ) ⊆ (range d).filter fun i => Path d A {i} := by
    intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl|rfl|rfl
    · exact mem_filter.mpr ⟨mem_range.mpr (by omega), a⟩
    · exact mem_filter.mpr ⟨mem_range.mpr (by omega), b⟩
    · exact mem_filter.mpr ⟨mem_range.mpr (by omega), c⟩
  have card : ({x,y,z} : Finset ℕ).card = 3 := by
    rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; omega),
      card_pair_eq_two_iff.mpr (by omega)]
  exact card ▸ card_le_card sub

end TwoHole

open TwoHole

theorem Conjectures.Goldbach.Gs03TwoHoleOrbit : (by
  classical
  exact
    ∀ d : ℕ, 3 ≤ d →
      let I := Finset.range d
      let J := fun A B : Finset ℕ => ∃ i ∈ I, ∃ s ∈ ({1,d-1} : Finset ℕ),
        let j := (i+s) % d
        let z := (j+s) % d
        i ∈ A ∧ j ∈ A ∧ z ∉ A ∧ B = insert z ((A.erase i).erase j)
      let F := fun A : Finset ℕ => I.filter (fun i => Relation.ReflTransGen J A ({i} : Finset ℕ))
      9 ≤ d →
      let h := if d=9 ∨ Even d then 4 else 2
      3 ≤ (F (I \ {0,h})).card) := by
  classical
  intro d _ I J F hd h
  change enough d (start d h)
  dsimp only [h]
  by_cases h9 : d = 9
  · subst d
    rw [ite_eq_left (Or.inl rfl)]
    exact three 2 5 8 (by omega) nineTo2 nineTo5 nineTo8
  by_cases he : Even d
  · rw [ite_eq_left (Or.inr he)]
    have hp := Nat.even_iff.mp he
    obtain ⟨a,b⟩ := evenPair (d := d) (by omega) hp
    exact three 5 8 (d-1) (by omega) a b (evenEnd (by omega) hp)
  · rw [ite_eq_right (not_or.mpr ⟨h9, he⟩)]
    have hp := Nat.not_even_iff.mp he
    obtain ⟨a,b⟩ := oddPair (d := d) (by omega) hp
    exact three 4 7 (d-2) (by omega) a b (oddEnd (by omega) hp)
