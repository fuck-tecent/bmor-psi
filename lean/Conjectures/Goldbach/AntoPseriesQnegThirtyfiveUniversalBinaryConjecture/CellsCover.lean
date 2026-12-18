import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.WordDecoder

/-! Canonical cells are increasing bin words. A two-letter seed is a
complete pair. A three-letter seed fixes the largest three entries,
then smaller entries are prepended with repetition allowed. -/
namespace Disc35.Cover
open Grid
abbrev Word := List ℕ
abbrev Block := List Word

def starts : Block :=
  (List.range 14).flatMap fun i =>
    (List.range (i+1)).flatMap fun j =>
      [[j,i]] ++ (List.range (j+1)).map fun k => [k,j,i]

def seeds := starts.filter (fun p => Nat.blt (bottom p) 64)

def extend : ℕ → ℕ → ℕ → ℕ → Word → Block :=
  Nat.rec (motive:=fun _ => ℕ → ℕ → ℕ → Word → Block)
    (fun _ _ h p => bif Nat.blt 64 h then [p] else [])
    (fun _ go m l h p =>
      let more := (List.range (m+1)).flatMap fun i =>
        let a := Nat.add l (left i)
        bif Nat.blt a 64 then go i a (Nat.add h (right i)) (i::p) else []
      bif Nat.blt 64 h then p::more else more)

def branch (p : Word) : Block :=
  bif Nat.beq p.length 2 then
    bif Nat.blt 64 (top p) then [p] else []
  else extend 18 (p.headD 0) (bottom p) (top p) p

def enumerate (s : Block) : Block := s.flatMap branch
def cells := enumerate seeds

def key (p : Word) := encodeWord (p.map (·+1))
def sorted (s : Block) := s.insertionSort (fun a b => key a ≤ key b)

/-- A positive-volume stratum of the nonsingleton slice. -/
def Active (x : Word) : Prop :=
  2 ≤ x.length ∧ x.length ≤ 21 ∧ (∀ i ∈ x, i < 14) ∧
  x.Pairwise (· ≤ ·) ∧ bottom x < 64 ∧ 64 < top x

def descendants (k m : ℕ) (p : Word) :=
  extend k m (bottom p) (top p) p

def child (k : ℕ) (p : Word) (i : ℕ) : Block :=
  if bottom (i::p) < 64 then descendants k i (i::p) else []

theorem desc_zero (m : ℕ) (p : Word) :
    descendants 0 m p = if 64 < top p then [p] else [] := by
  change (bif Nat.blt 64 (top p) then [p] else []) = _
  simp only [Bool.cond_eq_ite,Nat.blt_eq]

theorem desc_step (k m : ℕ) (p : Word) :
    descendants (k+1) m p = (if 64 < top p then [p] else []) ++
      (List.range (m+1)).flatMap (child k p) := by
  have aux (i : ℕ) :
      (bif Nat.blt (Nat.add (bottom p) (left i)) 64 then
        extend k i (Nat.add (bottom p) (left i)) (Nat.add (top p) (right i)) (i::p)
       else []) = child k p i := by
    have hb : bottom (i::p) = bottom p + left i := by simp [bottom,add_comm]
    have ht : top (i::p) = top p + right i := by simp [top,add_comm]
    simp only [child,descendants,hb,ht,Bool.cond_eq_ite,Nat.blt_eq]
    rfl
  let more := (List.range (m+1)).flatMap (fun i =>
    bif Nat.blt (Nat.add (bottom p) (left i)) 64 then
      extend k i (Nat.add (bottom p) (left i)) (Nat.add (top p) (right i)) (i::p)
    else [])
  have he : more = (List.range (m+1)).flatMap (child k p) := by
    exact congrArg (fun f => (List.range (m+1)).flatMap f) (funext aux)
  change (bif Nat.blt 64 (top p) then p::more else more) = _
  rw [he]
  simp only [Bool.cond_eq_ite,Nat.blt_eq]
  split <;> rfl

theorem mem_desc (k m : ℕ) (p x : Word) :
    x ∈ descendants (k+1) m p ↔ (x = p ∧ 64 < top p) ∨
    ∃ i, i ≤ m ∧ bottom (i::p) < 64 ∧ x ∈ descendants k i (i::p) := by
  rw [desc_step,List.mem_append,List.mem_flatMap]
  apply or_congr
  · split <;> simp_all
  apply exists_congr
  intro i
  simp only [child,List.mem_range,Nat.lt_succ_iff]
  split <;> simp_all

theorem bottom_app (p q : Word) : bottom (p++q) = bottom p + bottom q := by
  simp [bottom,List.sum_append]

theorem enter (k m : ℕ) (x p : Word) (hk : x.length ≤ k)
    (hs : x.Pairwise (fun a b => b ≤ a)) (hm : ∀ i ∈ x, i ≤ m)
    (hb : bottom (x.reverse ++ p) < 64) (ht : 64 < top (x.reverse ++ p)) :
    x.reverse ++ p ∈ descendants k m p := by
  induction k generalizing m x p with
  | zero =>
    have he : x = [] := by simpa using hk
    subst x
    simp only [List.reverse_nil,List.nil_append] at ht ⊢
    rw [desc_zero,ite_eq_left ht]
    simp
  | succ k ih =>
    rw [mem_desc]
    cases x with
    | nil => exact Or.inl ⟨rfl,ht⟩
    | cons a x =>
      rw [List.pairwise_cons] at hs
      simp only [List.reverse_cons,List.append_assoc,List.singleton_append] at hb ht ⊢
      rw [List.length_cons] at hk
      refine Or.inr ⟨a,hm _ List.mem_cons_self,?_,
        ih a x (a::p) (by omega) hs.2 hs.1 hb ht⟩
      rw [bottom_app] at hb
      omega

theorem in_starts (x : Word) :
    x ∈ starts ↔ ∃ i j, i < 14 ∧ j ≤ i ∧
      (x = [j,i] ∨ ∃ k, k ≤ j ∧ x = [k,j,i]) := by
  simp only [starts,List.mem_flatMap,List.mem_range,Nat.lt_succ_iff,List.mem_append,
    List.mem_singleton,List.mem_map]
  grind

theorem positive_cells_complete {p : Word} (h : Active p) : p ∈ cells := by
  obtain ⟨hp,hk,hi,hs,hb,ht⟩ := h
  have hh : p.reverse.Pairwise (fun a b => b ≤ a) := List.pairwise_reverse.mpr hs
  have hlen : p.reverse.length = p.length := List.length_reverse
  have hm (i) (hi' : i ∈ p.reverse) : i < 14 := hi _ (List.mem_reverse.mp hi')
  cases he : p.reverse with
  | nil => rw [he] at hlen; simp at hlen; omega
  | cons i l =>
    cases l with
    | nil => rw [he] at hlen; simp at hlen; omega
    | cons j l =>
      rw [he,List.pairwise_cons] at hh
      rw [he] at hm hlen
      have hii := hm i List.mem_cons_self
      have hj := hh.1 j List.mem_cons_self
      have hs' := List.pairwise_cons.mp hh.2
      have ep := List.reverse_eq_iff.mp he
      unfold cells enumerate
      rw [List.mem_flatMap]
      cases l with
      | nil =>
        change p = [j,i] at ep
        subst p
        refine ⟨[j,i],List.mem_filter.mpr ⟨(in_starts _).mpr
          ⟨i,j,hii,hj,Or.inl rfl⟩,Nat.blt_eq.mpr hb⟩,?_⟩
        change [j,i] ∈ (bif Nat.blt 64 (top [j,i]) then [[j,i]] else [])
        rw [Nat.blt_eq.mpr ht,Bool.cond_true]; simp
      | cons a x =>
        have ha := hs'.1 _ List.mem_cons_self
        have hx := List.pairwise_cons.mp hs'.2
        simp only [List.reverse_cons,List.append_assoc,List.singleton_append] at ep
        subst p
        have hbo := hb
        rw [bottom_app] at hbo
        change bottom x.reverse + bottom [a,j,i] < 64 at hbo
        refine ⟨[a,j,i],List.mem_filter.mpr ⟨(in_starts _).mpr
          ⟨i,j,hii,hj,Or.inr ⟨a,ha,rfl⟩⟩,Nat.blt_eq.mpr (by omega)⟩,?_⟩
        exact enter 18 a x [a,j,i] (by simp at hlen hk; omega) hx.2 hx.1 hb ht

theorem desc_suffix {k m : ℕ} {p x : Word} (h : x ∈ descendants k m p) :
    ∃ q : Word, x = q ++ p := by
  induction k generalizing m p with
  | zero =>
    rw [desc_zero] at h
    split at h
    · exact ⟨[],List.mem_singleton.mp h⟩
    simp at h
  | succ k ih =>
    rcases (mem_desc _ _ _ _).mp h with ⟨rfl,_⟩ | ⟨i,_,_,h'⟩
    · exact ⟨[],rfl⟩
    obtain ⟨q,rfl⟩ := ih h'
    exact ⟨q++[i],by simp⟩

theorem child_suffix {k i : ℕ} {p x : Word} (h : x ∈ child k p i) :
    ∃ q : Word, x = q ++ i::p := by
  unfold child at h
  split at h
  · exact desc_suffix h
  simp at h

theorem suffix_unique {s t a b x : Word} (ha : x = a ++ s) (hb : x = b ++ t)
    (he : s.length = t.length) : s = t := by
  have h := congrArg List.length (ha.symm.trans hb)
  rw [List.length_append,List.length_append] at h
  exact List.append_inj_right (ha.symm.trans hb) (by omega)

theorem desc_nodup (k m : ℕ) (p : Word) : (descendants k m p).Nodup := by
  induction k generalizing m p with
  | zero => rw [desc_zero];split <;> simp
  | succ k ih =>
    have hh : ((List.range (m+1)).flatMap (child k p)).Nodup := by
      rw [List.nodup_flatMap]
      constructor
      · intro i _
        unfold child
        split
        · exact ih _ _
        simp
      apply List.Pairwise.imp _ List.pairwise_lt_range
      intro i j h
      apply List.disjoint_left.mpr
      intro x h1 h2
      obtain ⟨a,ha⟩ := child_suffix h1
      obtain ⟨b,hb⟩ := child_suffix h2
      have := suffix_unique ha hb rfl
      exact h.ne (List.cons.inj this).1
    rw [desc_step]
    split
    · rw [List.singleton_append,List.nodup_cons]
      refine ⟨?_,hh⟩
      intro h
      obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp h
      obtain ⟨a,ha⟩ := child_suffix hi
      have e := congrArg List.length ha
      simp only [List.length_append,List.length_cons] at e
      omega
    exact hh

theorem desc_sound {k m : ℕ} {p x : Word} (h : x ∈ descendants k m p)
    (hs : p.Pairwise (· ≤ ·)) (hl : 2 ≤ p.length) (hk : p.length+k ≤ 21)
    (hb : bottom p < 64) (hm : m < 14) (hp : ∀ i ∈ p, m ≤ i ∧ i < 14) : Active x := by
  induction k generalizing m p with
  | zero =>
    rw [desc_zero] at h
    split at h
    · next ht =>
      have := List.mem_singleton.mp h
      subst x
      exact ⟨hl,hk,fun i hi => (hp i hi).2,hs,hb,ht⟩
    simp at h
  | succ k ih =>
    rcases (mem_desc _ _ _ _).mp h with ⟨rfl,ht⟩ | ⟨i,him,hi,h'⟩
    · exact ⟨hl,by omega,fun i hi => (hp i hi).2,hs,hb,ht⟩
    apply ih h' (List.pairwise_cons.mpr ⟨fun a ha => him.trans (hp a ha).1,hs⟩)
      (by simp;omega) (by simp;omega) hi (him.trans_lt hm)
    intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · exact ⟨le_rfl,him.trans_lt hm⟩
    exact ⟨him.trans (hp a ha).1,(hp a ha).2⟩

theorem positive_cells_sound {x : Word} (h : x ∈ cells) : Active x := by
  obtain ⟨p,hp,hx⟩ := List.mem_flatMap.mp h
  obtain ⟨hr,hb⟩ := List.mem_filter.mp hp
  rw [Nat.blt_eq] at hb
  obtain ⟨i,j,hi,hj,rfl|⟨a,ha,rfl⟩⟩ := (in_starts _).mp hr
  · change x ∈ (bif Nat.blt 64 (top [j,i]) then [[j,i]] else []) at hx
    rw [Bool.cond_eq_ite] at hx
    split at hx
    · next ht =>
      rw [List.mem_singleton] at hx
      subst x
      exact ⟨by simp,by simp,by simp;omega,by simp [hj],hb,Nat.blt_eq.mp ht⟩
    simp at hx
  exact desc_sound (p:=[a,j,i]) (k:=18) (m:=a) hx
    (by simp;omega) (by simp) (by simp) hb (by omega) (by simp;omega)

theorem cells_iff (p : Word) : p ∈ cells ↔ Active p :=
  ⟨positive_cells_sound,positive_cells_complete⟩

theorem seed_length {p : Word} (h : p ∈ seeds) : p.length = 2 ∨ p.length = 3 := by
  obtain ⟨i,j,_,_,rfl|⟨a,_,rfl⟩⟩ := (in_starts _).mp (List.mem_filter.mp h).1 <;> simp

theorem branch_suffix {p x : Word} (hp : p ∈ seeds) (h : x ∈ branch p) :
    (∃ q : Word, x = q ++ p) ∧ p.length = min 3 x.length := by
  unfold branch at h
  rcases seed_length hp with h2|h3
  · rw [Nat.beq_eq.mpr h2,Bool.cond_true,Bool.cond_eq_ite] at h
    split at h
    · rw [List.mem_singleton] at h
      subst x
      exact ⟨⟨[],rfl⟩,by omega⟩
    simp at h
  rw [h3,show Nat.beq 3 2 = false by rfl,Bool.cond_false] at h
  obtain ⟨q,rfl⟩ := desc_suffix h
  exact ⟨⟨q,rfl⟩,by rw [List.length_append]; omega⟩

theorem seed_nodup : seeds.Nodup := by
  apply List.Nodup.filter
  unfold starts
  rw [List.nodup_flatMap]
  constructor
  · intro i _
    rw [List.nodup_flatMap]
    constructor
    · intro j _
      rw [List.singleton_append,List.nodup_cons]
      refine ⟨by simp, List.Nodup.map ?_ List.nodup_range⟩
      intro a b he
      exact (List.cons.inj he).1
    apply List.Pairwise.imp _ List.pairwise_lt_range
    intro j k hjk
    apply List.disjoint_left.mpr
    intro x hx hy
    simp only [List.mem_append,List.mem_singleton,List.mem_map] at hx hy
    grind
  apply List.Pairwise.imp _ List.pairwise_lt_range
  intro i j hij
  apply List.disjoint_left.mpr
  intro x hx hy
  simp only [List.mem_flatMap,List.mem_append,List.mem_singleton,List.mem_map] at hx hy
  grind

theorem cells_nodup : cells.Nodup := by
  rw [cells,enumerate,List.nodup_flatMap]
  constructor
  · intro p _
    unfold branch
    simp only [Bool.cond_eq_ite]
    split_ifs <;> first | exact desc_nodup _ _ _ | simp
  apply List.Pairwise.imp_of_mem _ seed_nodup
  intro p q hp hq hne
  apply List.disjoint_left.mpr
  intro x hx hy
  obtain ⟨⟨_,h⟩,he⟩ := branch_suffix hp hx
  obtain ⟨⟨_,h'⟩,he'⟩ := branch_suffix hq hy
  exact hne (suffix_unique h h' (he.trans he'.symm))

end Disc35.Cover
