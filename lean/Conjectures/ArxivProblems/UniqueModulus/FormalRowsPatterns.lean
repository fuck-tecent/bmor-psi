import Conjectures.ArxivProblems.UniqueModulus.FormalRowsNested

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Robert Renneson, Fonollosa's minimum-modulus conjecture
for unique multiset sums, github.com/sidequestbob/fonollosa-minimum-modulus
at e6ccf3cfecc7f4f59521d5d495be477a24771944.
Ported to 4.36.0 with explicit parameters, local resource limits,
and regrouped dependencies for this proof.
-/

section
-- FormalRows.Patterns
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {α ι : Type*} [DecidableEq α]

def Four (a b c d : α) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d

def Five (a b c d e : α) : Prop :=
  Four a b c d ∧ a ≠ e ∧ b ≠ e ∧ c ≠ e ∧ d ≠ e

def Six (a b c d e f : α) : Prop :=
  Five a b c d e ∧ a ≠ f ∧ b ≠ f ∧ c ≠ f ∧ d ≠ f ∧ e ≠ f

def Clash (L R S T : Finset α) : Prop :=
  (¬ Disjoint L T) ∧ (¬ Disjoint S R) ∧ (Disjoint L S ∨ Disjoint R T)

theorem pair_of_member {L : Finset α} {x : α} (size : L.card = 2) (hx : x ∈ L) :
    ∃ y, x ≠ y ∧ L = {x,y} := by
  obtain ⟨y,e⟩ := card_eq_one.mp (show (L.erase x).card = 1 by rw [card_erase_of_mem hx,size])
  exact ⟨y,fun eq => notMem_erase x L (by rw [e,eq]; simp),by rw [← e,insert_erase hx]⟩

theorem pair_of_two {L : Finset α} {x y : α} (size : L.card = 2)
    (hx : x ∈ L) (hy : y ∈ L) (ne : x ≠ y) : L = {x,y} :=
  (eq_of_subset_of_card_le (insert_subset hx (singleton_subset_iff.mpr hy)) (by
    rw [size,card_pair ne])).symm

theorem pair_disj {L R : Finset α} {a b c d : α}
    (hl : L.card = 2) (hr : R.card = 2) (disj : Disjoint L R)
    (el : L = {a,b}) (er : R = {c,d}) : Four a b c d := by
  subst L R
  have ab : a ≠ b := by rintro rfl; simp at hl
  have cd : c ≠ d := by rintro rfl; simp at hr
  simp only [disjoint_insert_left,disjoint_singleton_left,mem_insert,mem_singleton] at disj
  unfold Four
  grind only

theorem pair_eq_or {x y u v : α} :
    ({x,y} : Finset α) = {u,v} ↔ (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  constructor
  · intro h
    have := h.le
    have := h.ge
    simp only [insert_subset_iff,singleton_subset_iff,mem_insert,mem_singleton] at *
    grind only
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · rfl
    · exact pair_comm _ _

section
variable {N : ℕ} {A : Finset (ZMod N)}
variable {s : Finset ι} {P Q : ι → Finset (ZMod N)} {z : ZMod N}

structure Pairs (A : Finset (ZMod N)) (s : Finset ι)
    (P Q : ι → Finset (ZMod N)) (z : ZMod N) : Prop extends Fixed A s P Q z where
  board : Board A
  left : ∀ i ∈ s, (P i).card = 2
  right : ∀ i ∈ s, (Q i).card = 2

theorem Pairs.symm (h : Pairs A s P Q z) : Pairs A s Q P (-z) :=
  ⟨h.toFixed.symm,h.board,h.right,h.left⟩

theorem Pairs.cross (h : Pairs A s P Q z) : Crossing s P Q :=
  h.crossing_of_balanced h.board.valid (fun i hi => (h.left i hi).trans (h.right i hi).symm)

theorem Pairs.clash (h : Pairs A s P Q z) {i j : ι} (hi : i ∈ s) (hj : j ∈ s)
    (ne : i ≠ j) : Clash (P i) (Q i) (P j) (Q j) := by
  refine ⟨not_disjoint_iff.mpr (h.cross i hi j hj ne),
    not_disjoint_iff.mpr (h.cross j hj i hi ne.symm),?_⟩
  by_contra! no
  obtain ⟨x,xi,xj⟩ := not_disjoint_iff.mp no.1
  obtain ⟨y,yi,yj⟩ := not_disjoint_iff.mp no.2
  classical
  have sub : ({i,j} : Finset ι) ⊆ s := insert_subset hi (singleton_subset_iff.mpr hj)
  have pin := (h.toFixed.mono sub).strip (X:={x}) (Y:={y})
    (by simpa using And.intro xi xj)
    (by simpa using And.intro yi yj)
  have size := pin.singleton_bound h.board
    (by
      intro k hk
      rw [sdiff_singleton_eq_erase, card_erase_of_mem (by simp at hk; rcases hk with rfl|rfl <;> assumption),
        h.left k (sub hk)])
    (by
      intro k hk
      rw [sdiff_singleton_eq_erase, card_erase_of_mem (by simp at hk; rcases hk with rfl|rfl <;> assumption),
        h.right k (sub hk)])
  rw [card_pair ne] at size
  omega

theorem Pairs.label (h : Pairs A s P Q z) {i j : ι}
    (hi : i ∈ s) (hj : j ∈ s) (ne : i ≠ j) :
    ∃ a b c d e f, Four a b c d ∧ Four c e a f ∧
      P i = {a,b} ∧ Q i = {c,d} ∧ P j = {c,e} ∧ Q j = {a,f} := by
  obtain ⟨a,ai,aj⟩ := h.cross i hi j hj ne
  obtain ⟨c,cj,ci⟩ := h.cross j hj i hi ne.symm
  obtain ⟨b,_,b'⟩ := pair_of_member (h.left i hi) ai
  obtain ⟨d,_,d'⟩ := pair_of_member (h.right i hi) ci
  obtain ⟨e,_,e'⟩ := pair_of_member (h.left j hj) cj
  obtain ⟨f,_,f'⟩ := pair_of_member (h.right j hj) aj
  exact ⟨a,b,c,d,e,f,pair_disj (h.left i hi) (h.right i hi) (h.disj i hi) b' d',
    pair_disj (h.left j hj) (h.right j hj) (h.disj j hj) e' f',b',d',e',f'⟩

theorem Pairs.shared (h : Pairs A s P Q z) {i j : ι}
    (hi : i ∈ s) (hj : j ∈ s) (ne : i ≠ j) (share : ¬ Disjoint (Q i) (Q j)) :
    ∃ a b c d e, Five a b c d e ∧
      P i = {a,b} ∧ Q i = {c,d} ∧ P j = {c,e} ∧ Q j = {a,d} := by
  obtain ⟨a,b,c,d,e,f,one,two,pi,qi,pj,qj⟩ := h.label hi hj ne
  have sep := (h.clash hi hj ne).2.2.resolve_right share
  rw [pi,pj] at sep
  rw [qi,qj] at share
  have df : d = f := by
    simp only [disjoint_insert_left,disjoint_singleton_left,mem_insert,mem_singleton] at share
    unfold Four at *
    grind only
  subst f
  refine ⟨a,b,c,d,e,?_,pi,qi,pj,qj⟩
  simp only [disjoint_insert_left,disjoint_singleton_left,mem_insert,mem_singleton] at sep
  unfold Five Four at *
  grind only

end
end
end Research.Modulus.SignedRows
end

section
-- FormalRows.Third
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α] {a b c d e f : α} {L R S T : Finset α}

def TripleChoices (a b c d e : α) (L R : Finset α) : Prop :=
  (L = {a,c} ∧ R = {b,e}) ∨ (L = {a,d} ∧ R = {b,e}) ∨
  (L = {b,d} ∧ R = {a,e}) ∨ (L = {c,d} ∧ R = {b,e}) ∨
  (L = {d,e} ∧ R = {b,c}) ∨ (d ∈ L ∧ Disjoint L {a,b,c,e} ∧
    (R = {a,c} ∨ R = {a,e} ∨ R = {b,c} ∨ R = {b,e}))

set_option maxHeartbeats 1500000 in
theorem third_shared (h : Five a b c d e) (l : L.card = 2) (r : R.card = 2)
    (dj : Disjoint L R) (i : Clash {a,b} {c,d} L R) (j : Clash {c,e} {a,d} L R) :
    TripleChoices a b c d e L R := by
  obtain ⟨x,y,xy,rfl⟩ := card_eq_two.mp l
  obtain ⟨u,v,uv,rfl⟩ := card_eq_two.mp r
  simp only [Five,Four,TripleChoices,Clash,pair_eq_or,disjoint_insert_left,
    disjoint_singleton_left,mem_insert,mem_singleton] at *
  grind (splits := 36) only

theorem third_inside (h : TripleChoices a b c d e L R) : R ⊆ {a,b,c,e} := by
  unfold TripleChoices at h
  rcases h with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,_,rfl|rfl|rfl|rfl⟩ <;>
    simp [insert_subset_iff,singleton_subset_iff]

def AtPair (L R : Finset α) (a b c d : α) : Prop := L = {a,b} ∧ R = {c,d}

theorem fourth_shared (_h : Five a b c d e) (k : TripleChoices a b c d e L R)
    (m : TripleChoices a b c d e S T) (cros : Clash L R S T) :
    ((AtPair L R a c b e ∧ AtPair S T b d a e) ∨
     (AtPair S T a c b e ∧ AtPair L R b d a e)) ∨
    ((AtPair L R a c b e ∧ AtPair S T d e b c) ∨
     (AtPair S T a c b e ∧ AtPair L R d e b c)) ∨
    ((AtPair L R b d a e ∧ AtPair S T d e b c) ∨
     (AtPair S T b d a e ∧ AtPair L R d e b c)) := by
  have ki : ¬ Disjoint L {a,b,c,e} := fun no => cros.1 (no.mono_right (third_inside m))
  have mi : ¬ Disjoint S {a,b,c,e} := fun no => cros.2.1 (no.mono_right (third_inside k))
  unfold TripleChoices at k m
  unfold AtPair
  rcases k with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨_,bad,_⟩
  all_goals try exact False.elim (ki bad)
  all_goals rcases m with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨_,bad,_⟩
  all_goals try exact False.elim (mi bad)
  all_goals simp only [Five,Four,Clash,pair_eq_or,disjoint_insert_left,
    disjoint_singleton_left,mem_insert,mem_singleton] at *
  all_goals grind only

end
end Research.Modulus.SignedRows
end

section
-- FormalRows.RankTwo
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {N : ℕ} {ι : Type*}
variable {A : Finset (ZMod N)} {s t : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {z : ZMod N}

theorem Board.no_four (h : Board A) {x a b c d : ZMod N} (hx : x ∈ A)
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (four : Four a b c d) (ne : x ≠ a) : 4*x ≠ a+b+c+d := by
  intro eq
  obtain ⟨ab,ac,ad,bc,bd,cd⟩ := four
  have sub : ({a,b,c,d} : Finset _) ⊆ A := by
    simp [insert_subset_iff,singleton_subset_iff,ha,hb,hc,hd]
  have equal : Multiset.replicate 4 x = ({a,b,c,d} : Finset _).val := by
    apply subword_eq_of_valid h.valid (val_le_iff.mpr sub)
    · intro y hy
      exact (Multiset.mem_replicate.mp hy).2.symm ▸ hx
    · simp [ab,ac,ad,bc,bd,cd]
    · rw [Multiset.sum_replicate,val_sum_id]
      simp [ab,ac,ad,bc,bd,cd,nsmul_eq_mul,eq,add_assoc]
  have mem : a ∈ Multiset.replicate 4 x := by rw [equal]; simp
  exact ne (Multiset.mem_replicate.mp mem).2.symm

theorem disp_pair {a b c d : ZMod N} (ab : a ≠ b) (cd : c ≠ d) :
    disp {a,b} {c,d} = a+b-(c+d) := by simp [disp,ab,cd]

theorem Pairs.no_four (h : Pairs A s P Q z) {i j k l : ι}
    (hi : i ∈ s) (hj : j ∈ s) (hk : k ∈ s) (hl : l ∈ s)
    (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l)
    (share : ¬ Disjoint (Q i) (Q j)) : False := by
  obtain ⟨a,b,c,d,e,five,pi,qi,pj,qj⟩ := h.shared hi hj ij share
  have labels := And.intro (h.pos i hi) (And.intro (h.neg i hi) (h.pos j hj))
  simp only [pi,qi,pj,insert_subset_iff,singleton_subset_iff] at labels
  obtain ⟨⟨ha,hb⟩,⟨hc,hd⟩,_,he⟩ := labels
  have each (r : ι) (hr : r ∈ s) (ir : i ≠ r) (jr : j ≠ r) :
      TripleChoices a b c d e (P r) (Q r) :=
    third_shared five (h.left r hr) (h.right r hr) (h.disj r hr)
      (by rw [← pi,← qi]; exact h.clash hi hr ir)
      (by rw [← pj,← qj]; exact h.clash hj hr jr)
  have choices := fourth_shared five (each k hk ik jk) (each l hl il jl) (h.clash hk hl kl)
  obtain ⟨⟨ab,ac,ad,bc,bd,cd⟩,ae,be,ce,de⟩ := five
  have i' := h.shift i hi
  have j' := h.shift j hj
  rw [pi,qi,disp_pair ab cd] at i'
  rw [pj,qj,disp_pair ce ad] at j'
  have combine {u v w x u' v' w' x' : ZMod N}
      (row : (AtPair (P k) (Q k) u v w x ∧ AtPair (P l) (Q l) u' v' w' x') ∨
        (AtPair (P l) (Q l) u v w x ∧ AtPair (P k) (Q k) u' v' w' x'))
      (uv : u ≠ v) (wx : w ≠ x) (uv' : u' ≠ v') (wx' : w' ≠ x') :
      u+v-(w+x) = z ∧ u'+v'-(w'+x') = z := by
    have e1 := h.shift k hk
    have e2 := h.shift l hl
    rcases row with ⟨⟨p,q⟩,⟨r,t⟩⟩|⟨⟨p,q⟩,⟨r,t⟩⟩
    · rw [p,q,disp_pair uv wx] at e1
      rw [r,t,disp_pair uv' wx'] at e2
      exact ⟨e1,e2⟩
    · rw [p,q,disp_pair uv wx] at e2
      rw [r,t,disp_pair uv' wx'] at e1
      exact ⟨e2,e1⟩
  rcases choices with row | row | row
  · obtain ⟨k',l'⟩ := combine row ac be bd ae
    apply h.board.no_four ha hb hc hd he ⟨bc,bd,be,cd,ce,de⟩ ab
    linear_combination i' - j' + k' - l'
  · obtain ⟨k',l'⟩ := combine row ac be de bc
    apply h.board.no_four hc ha hb hd he ⟨ab,ad,ae,bd,be,de⟩ ac.symm
    linear_combination -i' + j' + k' - l'
  · obtain ⟨k',l'⟩ := combine row bd ae de bc
    apply h.board.no_four hd ha hb hc he ⟨ab,ac,ae,bc,be,ce⟩ ad.symm
    linear_combination -i' - j' + k' + l'

theorem Pairs.count (h : Pairs A s P Q z) : s.card ≤ 3 := by
  by_contra! no
  obtain ⟨i,hi,j,hj,k,hk,l,hl,ij,ik,il,jk,jl,kl⟩ := three_lt_card.mp no
  obtain ⟨x,xi,xj⟩ := h.cross i hi j hj ij
  obtain ⟨y,yi,yk⟩ := h.cross i hi k hk ik
  obtain ⟨w,wi,wl⟩ := h.cross i hi l hl il
  have cases : x = y ∨ x = w ∨ y = w := by
    obtain ⟨u,v,_,pair⟩ := card_eq_two.mp (h.left i hi)
    simp only [pair,mem_insert,mem_singleton] at xi yi wi
    grind only
  rcases cases with rfl | rfl | rfl
  · exact h.no_four hj hk hi hl jk ij.symm jl ik.symm kl il (not_disjoint_iff.mpr ⟨_,xj,yk⟩)
  · exact h.no_four hj hl hi hk jl ij.symm jk il.symm kl.symm ik (not_disjoint_iff.mpr ⟨_,xj,wl⟩)
  · exact h.no_four hk hl hi hj kl ik.symm jk.symm il.symm jl.symm ij (not_disjoint_iff.mpr ⟨_,yk,wl⟩)

theorem Fixed.pairs (h : Fixed A s P Q z) (board : Board A)
    (bal : ∀ i ∈ s, (P i).card = (Q i).card) : Pairs A (rankRows s P 2) P Q z where
  toFixed := h.mono (filter_subset _ _)
  board := board
  left _ hi := (mem_filter.mp hi).2
  right i hi := (bal i (mem_filter.mp hi).1).symm.trans (mem_filter.mp hi).2

theorem Fixed.rank_two_count (h : Fixed A s P Q z) (board : Board A)
    (bal : ∀ i ∈ s, (P i).card = (Q i).card) : (rankRows s P 2).card ≤ 3 :=
  (h.pairs board bal).count

end
end Research.Modulus.SignedRows
end

section
-- FormalRows.High
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

section
variable {α ι : Type*} [DecidableEq α] {C T U L R : Finset α}
variable {s : Finset ι} {P Q : ι → Finset α}

theorem Matches.size (h : Matches C T L R) (sub : T ⊆ C) :
    (L ∩ C).card + (R ∩ C).card ≤ C.card := by
  have := card_le_card h.1
  have := card_le_card h.negative
  have := card_le_card sub
  have := card_sdiff_of_subset sub
  omega

theorem Matches.full (h : Matches C T L R) (sub : T ⊆ C)
    (size : C.card ≤ (L ∩ C).card + (R ∩ C).card) :
    L ∩ C = T ∧ R ∩ C = C \ T := by
  have := card_le_card h.1
  have := card_le_card h.negative
  have := card_le_card sub
  have := card_sdiff_of_subset sub
  exact ⟨eq_of_subset_of_card_le h.1 (by omega),eq_of_subset_of_card_le h.negative (by omega)⟩

theorem trim_card (C : Finset α) (P : ι → Finset α) (i : ι) :
    (trim C P i).card + (P i ∩ C).card = (P i).card :=
  card_sdiff_add_card_inter _ _

theorem Crossing.comparable (h : Crossing s P Q) (sub : T ⊆ U)
    {i j : ι} (hi : i ∈ SignedRows.chosen s P Q C T) (hj : j ∈ SignedRows.chosen s P Q C U) (ne : i ≠ j) :
    ∃ x ∈ trim C P i, x ∈ trim C Q j := by
  obtain ⟨si,pi,_⟩ := mem_chosen.mp hi
  obtain ⟨sj,_,qj⟩ := mem_chosen.mp hj
  obtain ⟨x,hx,hy⟩ := h i si j sj ne
  have outside : x ∉ C := fun a => disjoint_left.mp qj hy (sub (pi (mem_inter.mpr ⟨hx,a⟩)))
  exact ⟨x,mem_sdiff.mpr ⟨hx,outside⟩,mem_sdiff.mpr ⟨hy,outside⟩⟩

theorem Crossing.compare_one (h : Crossing s P Q) (sub : T ⊆ U)
    {i j : ι} (hi : i ∈ SignedRows.chosen s P Q C T) (hj : j ∈ SignedRows.chosen s P Q C U) (ne : i ≠ j)
    (one : (trim C P i).card = 1) : trim C P i ⊆ trim C Q j := by
  obtain ⟨x,hx⟩ := card_eq_one.mp one
  obtain ⟨y,hy,hy'⟩ := h.comparable sub hi hj ne
  rw [hx,singleton_subset_iff]
  exact (show y = x by simpa [hx] using hy) ▸ hy'

end

variable {N : ℕ} {ι : Type*}
variable {A C T U : Finset (ZMod N)} {s t : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {z : ZMod N} {i j : ι}

structure High (A : Finset (ZMod N)) (s : Finset ι) (P Q : ι → Finset (ZMod N))
    (z : ZMod N) : Prop extends Fixed A s P Q z where
  board : Board A
  bal : ∀ i ∈ s, (P i).card = (Q i).card
  big : ∀ i ∈ s, 3 ≤ (P i).card

theorem High.symm (h : High A s P Q z) : High A s Q P (-z) :=
  ⟨h.toFixed.symm,h.board,fun i hi => (h.bal i hi).symm,fun i hi => h.bal i hi ▸ h.big i hi⟩

theorem High.mono (h : High A s P Q z) (sub : t ⊆ s) : High A t P Q z :=
  ⟨h.toFixed.mono sub,h.board,fun i hi => h.bal i (sub hi),fun i hi => h.big i (sub hi)⟩

theorem High.cross (h : High A s P Q z) : Crossing s P Q :=
  h.crossing_of_balanced h.board.valid h.bal

theorem High.rows (h : High A s P Q z) (C T : Finset (ZMod N)) :
    Rows A (chosen s P Q C T) (trim C P) (trim C Q) :=
  (h.toRows.mono chosen_subset).trim_of_crossing (h.cross.chosen C T)

theorem High.lower (h : High A s P Q z) (sub : T ⊆ C) (hi : i ∈ SignedRows.chosen s P Q C T) :
    6 ≤ C.card + (trim C P i).card + (trim C Q i).card := by
  obtain ⟨si,m⟩ := mem_chosen.mp hi
  have := h.big i si
  have := h.bal i si
  have := m.size sub
  have := trim_card C P i
  have := trim_card C Q i
  omega

theorem High.fill (_h : High A s P Q z) (sub : T ⊆ C) (hi : i ∈ SignedRows.chosen s P Q C T)
    (small : C.card + (trim C P i).card + (trim C Q i).card ≤ (P i).card + (Q i).card) :
    P i ∩ C = T ∧ Q i ∩ C = C \ T := by
  apply (mem_chosen.mp hi).2.full sub
  have := trim_card C P i
  have := trim_card C Q i
  omega

theorem Fixed.residual (h : Fixed A s P Q z) (C : Finset (ZMod N)) (hi : i ∈ s) :
    disp (trim C P i) (trim C Q i) = z - disp (P i ∩ C) (Q i ∩ C) := by
  rw [← h.shift i hi,← disp_strip inter_subset_left inter_subset_left,
    sdiff_inter_self_left,sdiff_inter_self_left]
  rfl

theorem Fixed.same_residual (h : Fixed A s P Q z) (hi : i ∈ s) (hj : j ∈ s)
    (p : P i ∩ C = P j ∩ C) (q : Q i ∩ C = Q j ∩ C) :
    disp (trim C P i) (trim C Q i) = disp (trim C P j) (trim C Q j) := by
  rw [h.residual C hi,h.residual C hj,p,q]

theorem Rows.unique_small (h : Rows A s P Q) (board : Board A)
    (hi : i ∈ s) (hj : j ∈ s)
    (pi : (P i).card = 1) (qi : (Q i).card = 1)
    (pj : (P j).card = 1) (qj : (Q j).card = 1)
    (same : disp (P i) (Q i) = disp (P j) (Q j)) : i = j := by
  have eq := board.singleton_unique (h.pos i hi) (h.neg i hi) (h.pos j hj) (h.neg j hj)
    (h.disj i hi) (h.disj j hj) pi qi pj qj same
  exact h.inj i hi j hj eq.1 eq.2

theorem High.half [NeZero N] (h : High A s P Q z) (sub : T ⊆ C) (size : C.card ≤ 5) :
    localMass s P Q C T ≤ 1/2 :=
  (h.cross.chosen C T).support_one (h.rows C T).disj (by
    intro i hi
    have := h.lower sub hi
    omega)

end
end Research.Modulus.SignedRows
end

section
-- FormalRows.Adjacent
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

section
variable {α : Type*} [DecidableEq α] {T U C : Finset α}

structure Adjacent (C T U : Finset α) : Prop where
  step : T ⊆ U
  sub : U ⊆ C
  size : U.card = T.card + 1

omit [DecidableEq α] in
theorem Adjacent.lower (a : Adjacent C T U) : T ⊆ C := a.step.trans a.sub

theorem Adjacent.rev (a : Adjacent C T U) : Adjacent C (C \ U) (C \ T) where
  step := sdiff_subset_sdiff (Subset.refl _) a.step
  sub := sdiff_subset
  size := by
    have := card_le_card a.sub
    rw [card_sdiff_of_subset a.lower,card_sdiff_of_subset a.sub]
    have := a.size
    omega

theorem Adjacent.flip (a : Adjacent C T U) :
    ∃ x ∈ C, x ∉ T ∧ x ∈ U ∧ U = insert x T ∧ C \ T = insert x (C \ U) := by
  obtain ⟨x,hx⟩ := card_eq_one.mp (show (U \ T).card = 1 by
    rw [card_sdiff_of_subset a.step,a.size]; omega)
  have both := mem_sdiff.mp (show x ∈ U \ T by simp [hx])
  have u : U = insert x T := by rw [← singleton_union,← hx,sdiff_union_of_subset a.step]
  refine ⟨x,a.sub both.1,both.2,both.1,u,?_⟩
  have xc := a.sub both.1
  ext y
  simp only [u,mem_insert,mem_sdiff]
  grind only

end

variable {N : ℕ} {ι : Type*}
variable {A C T U : Finset (ZMod N)} {s t : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {z : ZMod N} {i j : ι}

theorem High.one_full (h : High A s P Q z) (size : C.card = 5)
    (sub : T ⊆ C) (hi : i ∈ chosen s P Q C T)
    (one : (trim C P i).card + (trim C Q i).card ≤ 1) :
    P i ∩ C = T ∧ Q i ∩ C = C \ T := by
  apply h.fill sub hi
  have := h.big i (chosen_subset hi)
  have := h.bal i (chosen_subset hi)
  omega

theorem High.exterior (h : High A s P Q z) (size : C.card = 5) (a : Adjacent C T U)
    (hi : i ∈ chosen s P Q C T) (one : (trim C P i).card + (trim C Q i).card ≤ 1)
    (hj : j ∈ chosen s P Q C U) :
    trim C P i ⊆ trim C Q j ∧ (trim C P i).card = 1 ∧
      2 ≤ (trim C P j).card + (trim C Q j).card := by
  obtain ⟨x,xc,xt,xu,e1,e2⟩ := a.flip
  obtain ⟨pi,qi⟩ := h.one_full size a.lower hi one
  have xq : x ∈ Q i := (mem_inter.mp (show x ∈ Q i ∩ C by rw [qi]; exact mem_sdiff.mpr ⟨xc,xt⟩)).1
  have ne : i ≠ j := by
    rintro rfl
    exact disjoint_left.mp (mem_chosen.mp hj).2.2 xq xu
  obtain ⟨y,yi,yj⟩ := h.cross.comparable a.step hi hj ne
  have pos := card_pos.mpr (show (trim C P i).Nonempty from ⟨_,yi⟩)
  have p := show (trim C P i).card = 1 by omega
  have sub := h.cross.compare_one a.step hi hj ne p
  refine ⟨sub,p,?_⟩
  by_contra! no
  obtain ⟨pj,qj⟩ := h.one_full size a.sub hj (by omega)
  have pos' := card_pos.mpr (show (trim C Q j).Nonempty from ⟨_,yj⟩)
  have iy : trim C P i = {y} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr yi) (by rw [p,card_singleton])).symm
  have jy : trim C Q j = {y} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr yj) (by rw [card_singleton]; omega)).symm
  have eqi := h.residual C (chosen_subset hi)
  have eqj := h.residual C (chosen_subset hj)
  rw [pi,qi,e2,iy,card_eq_zero.mp (show (trim C Q i).card = 0 by omega)] at eqi
  rw [pj,e1,qj,jy,card_eq_zero.mp (show (trim C P j).card = 0 by omega)] at eqj
  have xu' : x ∉ C \ U := fun k => (mem_sdiff.mp k).2 xu
  simp only [disp,val_sum_id,sum_singleton,sum_empty,sum_insert xt,sum_insert xu'] at eqi eqj
  have xy : x ≠ y := by
    rintro rfl
    exact (mem_sdiff.mp yi).2 xc
  exact xy (h.board.double _ (h.neg i (chosen_subset hi) xq)
    _ (h.pos i (chosen_subset hi) (mem_sdiff.mp yi).1) (by linear_combination -eqi + eqj))

theorem High.singleton_neighbor [NeZero N] (h : High A s P Q z)
    (size : C.card = 5) (a : Adjacent C T U)
    (hi : i ∈ chosen s P Q C T) (one : (trim C P i).card + (trim C Q i).card ≤ 1) :
    localMass s P Q C U ≤ 1/4 := by
  by_cases empty : chosen s P Q C U = ∅
  · simp [localMass,empty,total]
  obtain ⟨j,hj⟩ := nonempty_iff_ne_empty.mpr empty
  have p := (h.exterior size a hi one hj).2.1
  have sub (k : ι) (hk : k ∈ chosen s P Q C U) := (h.exterior size a hi one hk).1
  have rows := h.rows C U
  have cross := (h.cross.chosen C U).symm.pin_pos (fun k hk => (rows.disj k hk).symm) sub
  have b := cross.support_one (fun k hk => (rows.disj k hk).symm.mono_left sdiff_subset) (by
    intro k hk
    have := (h.exterior size a hi one hk).2.2
    rw [card_sdiff_of_subset (sub k hk),p]
    omega)
  rw [localMass,← total_symm]
  unfold total at *
  rw [sum_mass_strip sub (Y:=∅) (fun _ _ => empty_subset _),p]
  simp only [card_empty,sdiff_empty]
  rw [show mass 1 0 = 1/2 by norm_num [mass]]
  linarith

end
end Research.Modulus.SignedRows
end

section
-- FormalRows.Opposite
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {N : ℕ} {ι : Type*}
variable {A C T U : Finset (ZMod N)} {s t : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {z : ZMod N} {i j : ι}

theorem High.both (h : High A s P Q z) (size : C.card = 5) (a : Adjacent C T U)
    (hi : i ∈ chosen s P Q C T) (hi' : i ∈ chosen s P Q C U)
    (p : (trim C P i).card = 1) (q : (trim C Q i).card = 1) :
    P i ∩ C = T ∧ Q i ∩ C = C \ U := by
  have pos := (mem_chosen.mp hi).2.1
  have neg := (mem_chosen.mp hi').2.negative
  have := card_le_card pos
  have := card_le_card neg
  have := card_sdiff_of_subset a.sub
  have := card_le_card a.sub
  have := a.size
  have := h.big i (chosen_subset hi)
  have := h.bal i (chosen_subset hi)
  have := trim_card C P i
  have := trim_card C Q i
  exact ⟨eq_of_subset_of_card_le pos (by omega),eq_of_subset_of_card_le neg (by omega)⟩

theorem High.survivor (h : High A s P Q z) (size : C.card = 5) (a : Adjacent C T U)
    (hi : i ∈ chosen s P Q C T) (hj : j ∈ chosen s P Q C T) (ne : i ≠ j)
    (p : (trim C P i).card = 1) (q : (trim C Q i).card = 1)
    (r : trim C P j = trim C Q i) (t : trim C Q j = trim C P i)
    (hi' : i ∈ chosen s P Q C U) : localMass s P Q C U ≤ 1/4 := by
  have pj : (trim C P j).card = 1 := by rw [r,q]
  have qj : (trim C Q j).card = 1 := by rw [t,p]
  have stop : j ∉ chosen s P Q C U := by
    intro hj'
    obtain ⟨u,v⟩ := h.both size a hi hi' p q
    obtain ⟨w,x⟩ := h.both size a hj hj' pj qj
    exact ne ((h.rows C T).unique_small h.board hi hj p q pj qj
      (h.same_residual (chosen_subset hi) (chosen_subset hj) (u.trans w.symm) (v.trans x.symm)))
  have unique : chosen s P Q C U = {i} := by
    refine eq_singleton_iff_unique_mem.mpr ⟨hi',?_⟩
    intro k hk
    by_contra no
    have jk : j ≠ k := fun eq => stop (eq.symm ▸ hk)
    have sub := h.cross.compare_one a.step hj hk jk pj
    rw [r] at sub
    obtain ⟨x,hx,hy⟩ := h.cross.chosen C U k hk i hi' no
    exact disjoint_left.mp ((h.rows C U).disj k hk) hx (sub hy)
  norm_num [localMass,unique,total,p,q,mass]

theorem High.opposite_neighbor [NeZero N] (h : High A s P Q z)
    (size : C.card = 5) (a : Adjacent C T U)
    (pair : Opposite (chosen s P Q C T) (trim C P) (trim C Q)) :
    localMass s P Q C U ≤ 1/4 := by
  obtain ⟨i,hi,j,hj,ne,p,q,r,t⟩ := pair
  have pj : (trim C P j).card = 1 := by rw [r,q]
  have qj : (trim C Q j).card = 1 := by rw [t,p]
  by_cases si : i ∈ chosen s P Q C U
  · exact h.survivor size a hi hj ne p q r t si
  by_cases sj : j ∈ chosen s P Q C U
  · exact h.survivor size a hj hi ne.symm pj qj t.symm r.symm sj
  let X := trim C P i ∪ trim C P j
  have two : X.card = 2 := by
    unfold X
    rw [r,card_union_of_disjoint ((h.rows C T).disj i hi),p,q]
  have pin (k : ι) (hk : k ∈ chosen s P Q C U) : X ⊆ trim C Q k :=
    union_subset (h.cross.compare_one a.step hi hk (fun eq => si (eq.symm ▸ hk)) p)
      (h.cross.compare_one a.step hj hk (fun eq => sj (eq.symm ▸ hk)) pj)
  have rows := h.rows C U
  have cross := (h.cross.chosen C U).symm.pin_pos (fun k hk => (rows.disj k hk).symm) pin
  have b := cross.le_default (fun k hk => (rows.disj k hk).symm.mono_left sdiff_subset)
  rw [localMass,← total_symm]
  unfold total at *
  rw [sum_mass_strip pin (Y:=∅) (fun _ _ => empty_subset _),two]
  simp only [card_empty,sdiff_empty]
  rw [show mass 2 0 = 1/4 by norm_num [mass]]
  linarith

theorem High.heavy_neighbor [NeZero N] (h : High A s P Q z)
    (size : C.card = 5) (a : Adjacent C T U)
    (heavy : 3/8 < localMass s P Q C T) : localMass s P Q C U ≤ 1/4 := by
  by_cases pair : Opposite (chosen s P Q C T) (trim C P) (trim C Q)
  · exact h.opposite_neighbor size a pair
  by_cases small : ∃ i ∈ chosen s P Q C T, (trim C P i).card + (trim C Q i).card ≤ 1
  · obtain ⟨i,hi,one⟩ := small
    exact h.singleton_neighbor size a hi one
  exact False.elim ((not_le.mpr heavy) ((h.cross.chosen C T).support_two (h.rows C T).disj
    (by intro i hi; by_contra! no; exact small ⟨i,hi,by omega⟩) pair))

theorem High.adjacent [NeZero N] (h : High A s P Q z)
    (size : C.card = 5) (a : Adjacent C T U) :
    localMass s P Q C T + localMass s P Q C U ≤ 3/4 := by
  by_cases lo : 3/8 < localMass s P Q C T
  · linarith [h.heavy_neighbor size a lo,h.half a.lower size.le]
  by_cases hi : 3/8 < localMass s P Q C U
  · rw [← localMass_symm _ _ _ a.sub] at hi
    have other := h.symm.heavy_neighbor size a.rev hi
    rw [localMass_symm _ _ _ a.lower] at other
    linarith [h.half a.sub size.le]
  linarith

end
end Research.Modulus.SignedRows
end

section
-- FormalRows.Six
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {N : ℕ} {ι : Type*}
variable {A C T U D : Finset (ZMod N)} {s t : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {z : ZMod N} {i j : ι}

theorem High.internal [NeZero N] (h : High A s P Q z) (size : C.card = 6)
    (sub : T ⊆ C) (heavy : 1/2 < localMass s P Q C T) :
    T.card = 3 ∧ ∃ i ∈ s, P i = T ∧ Q i = C \ T := by
  have small : ∃ i ∈ chosen s P Q C T, (trim C P i).card + (trim C Q i).card < 1 := by
    by_contra! no
    exact (not_le.mpr heavy) ((h.cross.chosen C T).support_one (h.rows C T).disj no)
  obtain ⟨i,hi,tiny⟩ := small
  have si := chosen_subset hi
  have := h.big i si
  have := h.bal i si
  have := (mem_chosen.mp hi).2.size sub
  have := trim_card C P i
  have := trim_card C Q i
  obtain ⟨p,q⟩ := h.fill sub hi (by omega)
  have pi : P i = T := (eq_of_subset_of_card_le inter_subset_left
    (show (P i).card ≤ (P i ∩ C).card by omega)).symm.trans p
  have qi : Q i = C \ T := (eq_of_subset_of_card_le inter_subset_left
    (show (Q i).card ≤ (Q i ∩ C).card by omega)).symm.trans q
  exact ⟨by rw [← pi]; omega,i,si,pi,qi⟩

theorem High.forbidden [NeZero N] (h : High A s P Q z) (size : C.card = 6)
    (sub : T ⊆ C) (heavy : 1/2 < localMass s P Q C T)
    (small : D.card = 2) (below : D ⊆ T) : localMass s P Q C D = 0 := by
  obtain ⟨three,i,hi,pi,qi⟩ := h.internal size sub heavy
  apply localMass_zero
  intro j hj agree
  by_cases ne : j = i
  · subst j
    have := card_le_card agree.1
    rw [pi,inter_eq_left.mpr sub] at this
    omega
  obtain ⟨x,hx,hy⟩ := h.cross j hj i hi ne
  rw [qi] at hy
  exact (mem_sdiff.mp hy).2 (below (agree.1 (mem_inter.mpr ⟨hx,(mem_sdiff.mp hy).1⟩)))

theorem disp_full (sub : T ⊆ C) :
    disp T (C \ T) = (∑ x ∈ T, x) + (∑ x ∈ T, x) - ∑ x ∈ C, x := by
  simp only [disp,val_sum_id]
  rw [← sum_sdiff (f:=fun x => x) sub]
  abel

theorem High.unique_forbidden [NeZero N] (h : High A s P Q z) (size : C.card = 6)
    (st : T ⊆ C) (su : U ⊆ C)
    (ht : 1/2 < localMass s P Q C T) (hu : 1/2 < localMass s P Q C U)
    (small : D.card = 2) (dt : D ⊆ T) (du : D ⊆ U) : T = U := by
  obtain ⟨t,i,hi,pi,qi⟩ := h.internal size st ht
  obtain ⟨u,j,hj,pj,qj⟩ := h.internal size su hu
  obtain ⟨x,hx⟩ := card_eq_one.mp (show (T \ D).card = 1 by rw [card_sdiff_of_subset dt,t,small])
  obtain ⟨y,hy⟩ := card_eq_one.mp (show (U \ D).card = 1 by rw [card_sdiff_of_subset du,u,small])
  have tx : x ∈ T := (mem_sdiff.mp (show x ∈ T \ D by simp [hx])).1
  have uy : y ∈ U := (mem_sdiff.mp (show y ∈ U \ D by simp [hy])).1
  have eq := (h.shift i hi).trans (h.shift j hj).symm
  rw [pi,qi,pj,qj,disp_full st,disp_full su,← sum_sdiff (f:=fun x => x) dt,
    ← sum_sdiff (f:=fun x => x) du,hx,hy,sum_singleton,sum_singleton] at eq
  have xy := h.board.double x (h.pos i hi (by rw [pi]; exact tx))
    y (h.pos j hj (by rw [pj]; exact uy)) (by linear_combination eq)
  rw [← sdiff_union_of_subset dt,← sdiff_union_of_subset du,hx,hy,xy]

theorem sum_half_of_compensation {β : Type*} (V : Finset β) (f : β → ℚ)
    (bound : ∀ T ∈ V, f T ≤ 1) (count : (V.filter (fun T => 1/2 < f T)).card ≤
      (V.filter (fun T => f T = 0)).card) : ∑ T ∈ V, f T ≤ V.card / 2 := by
  have le : ∑ T ∈ V, f T ≤ ∑ T ∈ V, (1 + ind (1/2 < f T) - ind (f T = 0))/2 := by
    apply sum_le_sum
    intro T ht
    by_cases zero : f T = 0
    · norm_num [zero,ind]
    by_cases big : 1/2 < f T
    · rw [ind_true big,ind_false zero]
      linarith [bound T ht]
    · rw [ind_false big,ind_false zero]
      linarith
  rw [← sum_div,sum_sub_distrib,sum_add_distrib,sum_ind_eq,sum_ind_eq,sum_const,nsmul_eq_mul] at le
  have cast : ((V.filter (fun T => 1/2 < f T)).card : ℚ) ≤
      (V.filter (fun T => f T = 0)).card := by exact_mod_cast count
  linarith

theorem High.six [NeZero N] (h : High A s P Q z) (size : C.card = 6)
    {V : Finset (Finset (ZMod N))} (sub : ∀ T ∈ V, T ⊆ C)
    (pair : ∀ T ∈ V, T.card = 3 → ∃ D ∈ V, D.card = 2 ∧ D ⊆ T) :
    ∑ T ∈ V, localMass s P Q C T ≤ V.card / 2 := by
  apply sum_half_of_compensation
  · exact fun T _ => (h.cross.chosen C T).le_default (h.rows C T).disj
  let W := V.filter (fun T => 1/2 < localMass s P Q C T)
  have exists_good (T : Finset (ZMod N)) (ht : T ∈ W) :
      ∃ D ∈ V, D.card = 2 ∧ D ⊆ T := by
    obtain ⟨tv,big⟩ := mem_filter.mp ht
    exact pair T tv (h.internal size (sub T tv) big).1
  choose! g good using exists_good
  apply card_le_card_of_injOn g
  · intro T ht
    obtain ⟨tv,big⟩ := mem_filter.mp ht
    obtain ⟨dv,two,below⟩ := good T ht
    exact mem_filter.mpr ⟨dv,h.forbidden size (sub T tv) big two below⟩
  · intro T ht U hu same
    obtain ⟨tv,bt⟩ := mem_filter.mp ht
    obtain ⟨uv,bu⟩ := mem_filter.mp hu
    obtain ⟨_,two,dt⟩ := good T ht
    exact h.unique_forbidden size (sub T tv) (sub U uv) bt bu two dt
      (by rw [same]; exact (good U hu).2.2)

end
end Research.Modulus.SignedRows
end

section
-- FormalRows.Sites
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {α ι : Type*}

def Meets (s : Finset ι) (P Q : ι → Finset α) (X Y : Finset α) : Prop :=
  ∀ i ∈ s, (¬ Disjoint X (Q i)) ∧ (¬ Disjoint Y (P i))

def Test (T X Y : Finset α) : Prop := ¬ X ⊆ T ∧ ¬ Disjoint Y T

variable [DecidableEq α] {s : Finset ι} {P Q : ι → Finset α} {C T X Y : Finset α}
variable {V : Finset (Finset α)} {i : ι}

def Cover (s : Finset ι) (P Q : ι → Finset α) (C : Finset α)
    (V : Finset (Finset α)) : Prop :=
  ∀ T ⊆ C, ∀ i ∈ s, Matches C T (P i) (Q i) → T ∈ V

omit [DecidableEq α] in
theorem Meets.symm (h : Meets s P Q X Y) : Meets s Q P Y X :=
  fun i hi => (h i hi).symm

theorem Meets.test (h : Meets s P Q X Y) (sub : Y ⊆ C)
    (hi : i ∈ s) (mat : Matches C T (P i) (Q i)) : Test T X Y := by
  obtain ⟨x,hx,xq⟩ := not_disjoint_iff.mp (h i hi).1
  obtain ⟨y,hy,yp⟩ := not_disjoint_iff.mp (h i hi).2
  exact ⟨fun no => disjoint_left.mp mat.2 xq (no hx),
    not_disjoint_iff.mpr ⟨y,hy,mat.1 (mem_inter.mpr ⟨yp,sub hy⟩)⟩⟩

theorem Cover.sum (h : Cover s P Q C V) (hd : ∀ i ∈ s, Disjoint (P i) (Q i)) :
    2^C.card * total s P Q ≤ ∑ T ∈ V, localMass s P Q C T := by
  rw [← cube_split hd C]
  let W := C.powerset ∪ V
  have one : ∑ T ∈ C.powerset, localMass s P Q C T ≤ ∑ T ∈ W, localMass s P Q C T :=
    sum_le_sum_of_subset_of_nonneg subset_union_left (fun _ _ _ => localMass_nonneg _ _ _ _ _)
  apply le_trans one
  apply le_of_eq
  symm
  apply sum_subset subset_union_right
  intro T ht no
  apply localMass_zero
  intro i hi mat
  exact no (h T (mem_powerset.mp ((mem_union.mp ht).resolve_right no)) i hi mat)

theorem sum_cons_le {β : Type*} [DecidableEq β] (y : β) (Y : Finset β)
    {f : β → ℚ} (nonneg : ∀ x, 0 ≤ f x) {b : ℚ} (h : ∑ x ∈ Y, f x ≤ b) :
    ∑ x ∈ insert y Y, f x ≤ f y + b := by
  by_cases mem : y ∈ Y
  · rw [insert_eq_of_mem mem]
    exact h.trans (le_add_of_nonneg_left (nonneg y))
  · rw [sum_insert mem]
    exact add_le_add_right h _

theorem card_cons_le {β : Type*} [DecidableEq β] (y : β) (Y : Finset β)
    {n : ℕ} (h : Y.card ≤ n) : (insert y Y).card ≤ n+1 :=
  (card_insert_le _ _).trans (Nat.add_le_add_right h _)

theorem eq4 {a b c d : α} {T : Finset α} (sub : T ⊆ {a,b,c,d}) (S : Finset α) :
    T = S ↔ S ⊆ {a,b,c,d} ∧
      (a ∈ T ↔ a ∈ S) ∧ (b ∈ T ↔ b ∈ S) ∧ (c ∈ T ↔ c ∈ S) ∧ (d ∈ T ↔ d ∈ S) := by
  constructor
  · rintro rfl
    simp [sub]
  · rintro ⟨ss,ha,hb,hc,hd⟩
    ext x
    have := @sub x
    have := @ss x
    simp only [mem_insert, mem_singleton] at *
    grind only

theorem eq5 {a b c d e : α} {T : Finset α} (sub : T ⊆ {a,b,c,d,e}) (S : Finset α) :
    T = S ↔ S ⊆ {a,b,c,d,e} ∧
      (a ∈ T ↔ a ∈ S) ∧ (b ∈ T ↔ b ∈ S) ∧ (c ∈ T ↔ c ∈ S) ∧ (d ∈ T ↔ d ∈ S) ∧ (e ∈ T ↔ e ∈ S) := by
  constructor
  · rintro rfl
    simp [sub]
  · rintro ⟨ss,ha,hb,hc,hd,he⟩
    ext x
    have := @sub x
    have := @ss x
    simp only [mem_insert, mem_singleton] at *
    grind only

theorem eq6 {a b c d e f : α} {T : Finset α} (sub : T ⊆ {a,b,c,d,e,f}) (S : Finset α) :
    T = S ↔ S ⊆ {a,b,c,d,e,f} ∧
      (a ∈ T ↔ a ∈ S) ∧ (b ∈ T ↔ b ∈ S) ∧ (c ∈ T ↔ c ∈ S) ∧ (d ∈ T ↔ d ∈ S) ∧ (e ∈ T ↔ e ∈ S) ∧ (f ∈ T ↔ f ∈ S) := by
  constructor
  · rintro rfl
    simp [sub]
  · rintro ⟨ss,ha,hb,hc,hd,he,hf⟩
    ext x
    have := @sub x
    have := @ss x
    simp only [mem_insert, mem_singleton] at *
    grind only

end
end Research.Modulus.SignedRows
end

section
-- FormalRows.Lists
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {N : ℕ} {ι : Type*} {s : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {z : ZMod N} {A : Finset (ZMod N)}

set_option maxHeartbeats 1500000 in
theorem cover_one {a b c d : ZMod N} (letters : Four a b c d)
    (r0 : Meets s P Q {a,b} {c,d}) :
    Cover s P Q {a,b,c,d}
      {{c},{d},{a,c},{a,d},{b,c},{b,d},{c,d},{a,c,d},{b,c,d}} := by
  intro T sub i hi mat
  have t0 := r0.test (C:={a,b,c,d}) (by simp [insert_subset_iff,singleton_subset_iff]) hi mat
  rcases letters with ⟨ab,ac,ad,bc,bd,cd⟩
  simp only [Test,insert_subset_iff,singleton_subset_iff,disjoint_insert_left,
    disjoint_singleton_left,mem_insert,mem_singleton,eq4 sub] at t0 ⊢
  simp [ab,ac,ad,bc,bd,cd,ab.symm,ac.symm,ad.symm,bc.symm,bd.symm,cd.symm]
  grind (splits := 24) only

set_option maxHeartbeats 1500000 in
theorem cover_cdab {a b c d : ZMod N} (letters : Four a b c d)
    (r0 : Meets s P Q {a,b} {c,d})
    (r1 : Meets s P Q {c,d} {a,b}) :
    Cover s P Q {a,b,c,d}
      {{a,c},{a,d},{b,c},{b,d}} := by
  intro T sub i hi mat
  have t0 := r0.test (C:={a,b,c,d}) (by simp [insert_subset_iff,singleton_subset_iff]) hi mat
  have t1 := r1.test (C:={a,b,c,d}) (by simp [insert_subset_iff,singleton_subset_iff]) hi mat
  rcases letters with ⟨ab,ac,ad,bc,bd,cd⟩
  simp only [Test,insert_subset_iff,singleton_subset_iff,disjoint_insert_left,
    disjoint_singleton_left,mem_insert,mem_singleton,eq4 sub] at t0 t1 ⊢
  simp [ab,ac,ad,bc,bd,cd,ab.symm,ac.symm,ad.symm,bc.symm,bd.symm,cd.symm]
  grind (splits := 24) only

set_option maxHeartbeats 1500000 in
theorem cover_cead {a b c d e : ZMod N} (letters : Five a b c d e)
    (r0 : Meets s P Q {a,b} {c,d})
    (r1 : Meets s P Q {c,e} {a,d}) :
    Cover s P Q {a,b,c,d,e}
      {{d},{a,c},{a,d},{b,d},{c,d},{d,e},{a,c,d},{a,d,e},{b,c,d},{b,d,e}} := by
  intro T sub i hi mat
  have t0 := r0.test (C:={a,b,c,d,e}) (by simp [insert_subset_iff,singleton_subset_iff]) hi mat
  have t1 := r1.test (C:={a,b,c,d,e}) (by simp [insert_subset_iff,singleton_subset_iff]) hi mat
  rcases letters with ⟨⟨ab,ac,ad,bc,bd,cd⟩,ae,be,ce,de⟩
  simp only [Test,insert_subset_iff,singleton_subset_iff,disjoint_insert_left,
    disjoint_singleton_left,mem_insert,mem_singleton,eq5 sub] at t0 t1 ⊢
  simp [ab,ac,ad,ae,bc,bd,be,cd,ce,de,ab.symm,ac.symm,ad.symm,ae.symm,bc.symm,bd.symm,be.symm,cd.symm,ce.symm,de.symm]
  grind (splits := 24) only

set_option maxHeartbeats 1500000 in
theorem cover_cdae {a b c d e : ZMod N} (letters : Five a b c d e)
    (r0 : Meets s P Q {a,b} {c,d})
    (r1 : Meets s P Q {c,d} {a,e}) :
    Cover s P Q {a,b,c,d,e}
      {{a,c},{a,d},{c,e},{d,e},{a,c,e},{a,d,e},{b,c,e},{b,d,e}} := by
  intro T sub i hi mat
  have t0 := r0.test (C:={a,b,c,d,e}) (by simp [insert_subset_iff,singleton_subset_iff]) hi mat
  have t1 := r1.test (C:={a,b,c,d,e}) (by simp [insert_subset_iff,singleton_subset_iff]) hi mat
  rcases letters with ⟨⟨ab,ac,ad,bc,bd,cd⟩,ae,be,ce,de⟩
  simp only [Test,insert_subset_iff,singleton_subset_iff,disjoint_insert_left,
    disjoint_singleton_left,mem_insert,mem_singleton,eq5 sub] at t0 t1 ⊢
  simp [ab,ac,ad,ae,bc,bd,be,cd,ce,de,ab.symm,ac.symm,ad.symm,ae.symm,bc.symm,bd.symm,be.symm,cd.symm,ce.symm,de.symm]
  grind (splits := 24) only

set_option maxHeartbeats 1500000 in
theorem cover_ceaf {a b c d e f : ZMod N} (letters : Six a b c d e f)
    (r0 : Meets s P Q {a,b} {c,d})
    (r1 : Meets s P Q {c,e} {a,f}) :
    Cover s P Q {a,b,c,d,e,f}
      {{a,c},{a,d},{c,f},{d,f},{a,c,d},{a,c,f},{a,d,e},{a,d,f},{b,c,f},{b,d,f},{c,d,f},{d,e,f},{a,c,d,f},{a,d,e,f},{b,c,d,f},{b,d,e,f}} := by
  intro T sub i hi mat
  have t0 := r0.test (C:={a,b,c,d,e,f}) (by simp [insert_subset_iff,singleton_subset_iff]) hi mat
  have t1 := r1.test (C:={a,b,c,d,e,f}) (by simp [insert_subset_iff,singleton_subset_iff]) hi mat
  rcases letters with ⟨⟨⟨ab,ac,ad,bc,bd,cd⟩,ae,be,ce,de⟩,af,bf,cf,df,ef⟩
  simp only [Test,insert_subset_iff,singleton_subset_iff,disjoint_insert_left,
    disjoint_singleton_left,mem_insert,mem_singleton,eq6 sub] at t0 t1 ⊢
  simp [ab,ac,ad,ae,af,bc,bd,be,bf,cd,ce,cf,de,df,ef,ab.symm,ac.symm,ad.symm,ae.symm,af.symm,bc.symm,bd.symm,be.symm,bf.symm,cd.symm,ce.symm,cf.symm,de.symm,df.symm,ef.symm]
  grind (splits := 24) only

end
end Research.Modulus.SignedRows
end
