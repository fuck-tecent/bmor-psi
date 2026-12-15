import Mathlib

namespace MarkLift
open Finset
abbrev I := Fin 31
abbrev X := Fin 32
abbrev V := X × Bool
def edge (s : X → X) (x y : X) := s x = y ∨ s y = x
instance (s : X → X) (x y : X) : Decidable (edge s x y) := by unfold edge; infer_instance
def tour (s : X → X) := Function.Bijective s ∧
  ∀ c : X → Bool, (∀ x, c (s x) = c x) → ∀ x y, c x = c y
variable {s : X → X}

lemma tour.noTwo (h : tour s) (x : X) : s (s x) ≠ x := by
  intro e
  let c := fun y => decide (y=x ∨ y=s x)
  have inv (y) : c (s y) = c y := by
    have a := h.1.1.eq_iff (a:=y) (b:=x)
    have b := h.1.1.eq_iff (a:=y) (b:=s x)
    rw [e] at b
    simp only [c,a,b,or_comm]
  have all (y : X) : y=x ∨ y=s x := of_decide_eq_true ((h.2 c inv y x).trans (by simp [c]))
  have sub : (univ : Finset X) ⊆ {x,s x} := by intro y _;simpa using all y
  have bd := (card_le_card sub).trans card_le_two
  simp [X] at bd

lemma tour.nofix (h : tour s) (x : X) : s x ≠ x := fun e => h.noTwo x (by rw [e,e])

lemma tour.close (h : tour s) (P : X → Prop) (step : ∀ x, P x → P (s x))
    {a : X} (ha : P a) (y : X) : P y := by
  classical
  have eq : ∀ x, P (s x) ↔ P x := by
    let t := univ.filter P
    have sub : t.image s ⊆ t := by
      intro i hi
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
      exact mem_filter.mpr ⟨mem_univ _,step x (mem_filter.mp hx).2⟩
    have e := eq_of_subset_of_card_le sub (card_image_of_injective t h.1.1).ge
    intro x
    refine ⟨fun g => ?_,step x⟩
    obtain ⟨z,hz,d⟩ := mem_image.mp (show s x ∈ t.image s by rw [e];exact mem_filter.mpr ⟨mem_univ _,g⟩)
    exact h.1.1 d ▸ (mem_filter.mp hz).2
  simpa [ha] using h.2 (fun x => decide (P x)) (fun x => by simp [eq x]) y a

lemma pick {Y : Type} [DecidableEq Y] (t : I → Finset Y) (two : ∀ i, (t i).card = 2)
    (twice : ∀ y ∈ univ.biUnion t, (univ.filter (fun i => y ∈ t i)).card = 2) :
    ∃ f : I → Y, (∀ i, f i ∈ t i) ∧ ∀ i j, i ≠ j → ∀ y ∈ t i, y ∈ t j →
      (f i = y ↔ f j ≠ y) := by
  have count (S : Finset I) :
      S.card * 2 = ∑ y ∈ S.biUnion t, (S.filter fun i => y ∈ t i).card := by
    simp_rw [card_filter]
    rw [sum_comm]
    have aux (i : I) (hi : i ∈ S) :
        (∑ y ∈ S.biUnion t, if y ∈ t i then 1 else 0 : ℕ) = 2 := by
      rw [← card_filter,show (S.biUnion t).filter (fun y => y ∈ t i) = t i by
        ext y; simp only [mem_filter];exact and_iff_right_of_imp (fun h => mem_biUnion.mpr ⟨i,hi,h⟩),two]
    rw [sum_congr rfl aux,sum_const,smul_eq_mul]
  have hall (S : Finset I) : S.card ≤ (S.biUnion t).card := by
    have b : S.card*2 ≤ ∑ _y ∈ S.biUnion t, 2 := by
      rw [count]
      refine sum_le_sum fun y hy => ?_
      rw [← twice y (biUnion_subset_biUnion_of_subset_left t (subset_univ S) hy)]
      exact card_le_card (filter_subset_filter _ (subset_univ _))
    simp only [sum_const,smul_eq_mul] at b
    omega
  obtain ⟨f,inj,mem⟩ := (all_card_le_biUnion_card_iff_exists_injective t).mp hall
  have c := count univ
  rw [sum_congr rfl twice,sum_const,smul_eq_mul] at c
  have sub : univ.image f ⊆ univ.biUnion t := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact mem_biUnion.mpr ⟨i,hi,mem i⟩
  have eq := eq_of_subset_of_card_le sub (by rw [card_image_of_injective _ inj];omega)
  refine ⟨f,mem,?_⟩
  intro i j ne y hi hj
  have hy := mem_biUnion.mpr (show ∃ a ∈ univ, y ∈ t a from ⟨i,mem_univ _,hi⟩)
  obtain ⟨k,_,rfl⟩ := mem_image.mp (eq.symm ▸ hy : y ∈ univ.image f)
  have all := twice _ hy
  obtain ⟨u,v,_,e⟩ := card_eq_two.mp all
  have q (a) (h : f k ∈ t a) : a=u ∨ a=v := by
    have hm : a ∈ univ.filter (fun i => f k ∈ t i) := mem_filter.mpr ⟨mem_univ a,h⟩
    rw [e] at hm
    simpa using hm
  have := q i hi
  have := q j hj
  have := q k (mem k)
  simp only [inj.eq_iff]; grind

noncomputable def prev (s : X → X) := Function.invFun s
lemma tour.next (h : tour s) (x) : s (prev s x) = x :=
  Function.rightInverse_invFun h.1.2 x
lemma tour.pre (h : tour s) (x) : prev s (s x) = x :=
  Function.leftInverse_invFun h.1.1 x

def tip (s : X → X) (w : X → Bool) (x y : X) : Bool :=
  if s x = y then w x else !(w x)

lemma tip_rev (h : tour s) (w : X → Bool) (x) : tip s w (s x) x = !(w (s x)) := by
  simp [tip,h.noTwo]
lemma tip_go (s : X → X) (w : X → Bool) (x) : tip s w x (s x) = w x := by simp [tip]

noncomputable def mate (s : X → X) (w : X → Bool) (z : V) : V :=
  if z.2 = w z.1 then (s z.1, !(w (s z.1))) else (prev s z.1, w (prev s z.1))

def link (s : X → X) (w : X → Bool) (m : V → V) :=
  ∀ x, m (x,w x) = (s x, !(w (s x)))
def validM (m : V → V) := ∀ z, m (m z) = z ∧ (m z).1 ≠ z.1
def joined (f g : V → V) := ∀ c : V → Bool,
  (∀ x, c (f x) = c x ∧ c (g x) = c x) → ∀ x y, c x = c y
def anchor (z : V) : V := (z.1,!z.2)

lemma mate_link (s : X → X) (w) : link s w (mate s w) := by intro x; simp [mate]

lemma mate_ok (h : tour s) (w) : validM (mate s w) := by
  rintro ⟨x,b⟩
  by_cases g : b = w x
  · simp [mate,g,h.pre,h.nofix]
  · have a : b = !(w x) := by cases b <;> cases e : w x <;> simp_all
    have ne : prev s x ≠ x := fun e => h.nofix x (by have r := h.next x; rw [e] at r; exact r)
    simp [mate,h.next,ne,a]

lemma along {m : V → V} {w} (h : tour s) (l : link s w m) (v : validM m)
    {x y} (e : edge s x y) : m (x,tip s w x y) = (y,tip s w y x) := by
  rcases e with rfl|rfl
  · rw [tip_go,tip_rev h,l]
  · rw [tip_go,tip_rev h,← l]
    exact (v _).1

lemma mate_tips (h : tour s) (w : X → Bool) (z : V) :
    let y := (mate s w z).1
    edge s z.1 y ∧ tip s w z.1 y = z.2 ∧ tip s w y z.1 = (mate s w z).2 := by
  obtain ⟨x,b⟩ := z
  by_cases e : b = w x
  · simp [mate,e,edge,tip,h.noTwo]
  · have g : s x ≠ prev s x := fun a => h.noTwo x (by rw [a,h.next])
    have a : b = !(w x) := by cases b <;> cases hh : w x <;> simp_all
    simp [mate,a,edge,tip,h.next,g]

lemma flipval (a b : Bool) (h : a ≠ b) : b = !a := by cases a <;> cases b <;> simp_all

lemma anchor_connected (h : tour s) (w) : joined anchor (mate s w) := by
  intro c hc
  have same (x : X) (b : Bool) : c (x,b) = c (x,false) := by
    cases b
    · rfl
    · exact (hc (x,false)).1
  have eq := h.2 (fun x => c (x,false)) (fun x => by
    have l := (hc (x,w x)).2
    rw [mate_link, same, same x] at l
    exact l)
  rintro ⟨x,a⟩ ⟨y,b⟩
  exact (same x a).trans ((eq x y).trans (same y b).symm)

lemma connected (h : tour s) (a : X) (w v : X → Bool)
    (hw : ∀ x, w x = v x ↔ x=a) : joined (mate s w) (mate s v) := by
  intro c hc
  let base := c (a,w a)
  have step (x : X) (g : c (x,w x) = base) (k : c (x,v x) = base) :
      c (s x, !(w (s x))) = base ∧ c (s x, !(v (s x))) = base := by
    have l := (hc (x,w x)).1
    have r := (hc (x,v x)).2
    rw [mate_link] at l r
    exact ⟨l.trans g,r.trans k⟩
  have all (x : X) : c (x, !(w x)) = base ∧ c (x, !(v x)) = base := by
    apply h.close (fun j => c (j, !(w j)) = base ∧ c (j, !(v j)) = base)
      _ (step a rfl (by rw [← (hw a).mpr rfl])) x
    intro j hj
    by_cases e : j=a
    · exact e.symm ▸ step a rfl (by rw [← (hw a).mpr rfl])
    · have d := flipval _ _ (mt (hw j).mp e)
      rw [d,Bool.not_not] at hj
      exact step j hj.2 (by rw [d];exact hj.1)
  have flat (x : X) (b : Bool) : c (x,b) = base := by
    by_cases e : b = !(w x)
    · exact e.symm ▸ (all x).1
    have b1 : b = w x := by cases b <;> cases hw' : w x <;> simp_all
    rw [b1]
    by_cases g : x=a
    · subst x; rfl
    · have d := (all x).2
      rw [flipval _ _ (mt (hw x).mp g),Bool.not_not] at d
      exact d
  rintro ⟨x,i⟩ ⟨y,j⟩
  exact (flat x i).trans (flat y j).symm

lemma extend (h : tour s) (a : X) (b : Bool) (P : X → X → Prop) :
    ∃ w : X → Bool, w a = b ∧ ∀ x, s x ≠ a →
      (w x = !(w (s x)) ↔ P x (s x)) := by
  classical
  have reach (x : X) : ∃ n : ℕ, s^[n] a = x := by
    apply h.close (fun y => ∃ n : ℕ, s^[n] a = y) _ (show ∃ n : ℕ, s^[n] a = a from ⟨0,rfl⟩)
    rintro y ⟨n,rfl⟩
    exact ⟨n+1,Function.iterate_succ_apply' ..⟩
  let d (x) := Nat.find (reach x)
  have hd (x) : s^[d x] a = x := Nat.find_spec (reach x)
  have nextD (x) (e : s x ≠ a) : d (s x) = d x + 1 := by
    apply le_antisymm
    · apply Nat.find_min'
      rw [Function.iterate_succ_apply',hd]
    · have t := hd (s x)
      cases m : d (s x) with
      | zero => rw [m] at t; exact (e t.symm).elim
      | succ k =>
        rw [m, Function.iterate_succ_apply'] at t
        exact Nat.succ_le_succ (Nat.find_min' (reach x) (h.1.1 t))
  let f : ℕ → Bool := Nat.rec b fun n z => if P (s^[n] a) (s (s^[n] a)) then !z else z
  refine ⟨fun x => f (d x),?_,?_⟩
  · have da : d a = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' (reach a) rfl)
    dsimp only; rw [da];rfl
  intro x hx
  dsimp only
  rw [nextD x hx]
  change f (d x) = !(if P (s^[d x] a) (s (s^[d x] a)) then !f (d x) else f (d x)) ↔ _
  rw [hd]
  split <;> simp_all

variable (S : I → X → X) (M : I → X)
def compatible := ∀ i j x y, edge (S i) x y → edge (S j) x y →
    (M i = x ↔ M j = x) ∧ (M i = y ↔ M j = y)
def twiceE := ∀ x y : X, x ≠ y → (univ.filter (fun i => edge (S i) x y)).card = 2
def tag (i : I) (x y : X) := ∀ j, edge (S j) x y → i ≤ j

lemma tagSym (i x y) : tag S i x y ↔ tag S i y x := by
  simp only [tag,edge,or_comm]

lemma markBits (hs : ∀ i, tour (S i)) (ht : twiceE S) (hc : compatible S M) :
    ∃ b : I → Bool, ∀ i j, i ≠ j → ∀ x y, edge (S i) x y → edge (S j) x y →
    M i = x → (if S i x = y then b i else !b i) ≠ (if S j x = y then b j else !b j) := by
  let t (i : I) : Finset (X × X) := {(M i,S i (M i)),(M i,prev (S i) (M i))}
  have distinct (i) : S i (M i) ≠ prev (S i) (M i) := by
    intro e
    exact (hs i).noTwo _ (by rw [e,(hs i).next])
  have ty (i x y) : (x,y) ∈ t i ↔ M i = x ∧ edge (S i) x y := by
    have rev : y = prev (S i) (M i) ↔ S i y = M i := by
      rw [← (hs i).1.1.eq_iff,(hs i).next]
    simp only [t,mem_insert,mem_singleton,Prod.mk.injEq,rev,edge]
    grind
  have two (i) : (t i).card = 2 := by simp [t,distinct]
  have double : ∀ z ∈ univ.biUnion t, (univ.filter (fun i => z ∈ t i)).card = 2 := by
    rintro ⟨x,y⟩ hz
    obtain ⟨i,_,g⟩ := mem_biUnion.mp hz
    obtain ⟨mi,ei⟩ := (ty i x y).mp g
    have ne : x ≠ y := by rintro rfl;exact (hs i).nofix x (ei.elim id id)
    rw [← ht x y ne]
    congr 1
    ext j
    simp only [mem_filter,mem_univ,true_and,ty]
    exact and_iff_right_of_imp (fun ej => (hc i j x y ei ej).1.mp mi)
  obtain ⟨f,hf,H⟩ := pick t two double
  let b i := decide (f i = (M i,S i (M i)))
  have code (i x y) (hi : M i = x) (e : edge (S i) x y) :
      (if S i x = y then b i else !b i) = decide (f i = (x,y)) := by
    subst x
    have f0 := hf i
    simp only [t,mem_insert,mem_singleton] at f0
    by_cases d : S i (M i) = y
    · simp [d,b]
    have a : y = prev (S i) (M i) := (hs i).1.1 ((e.resolve_left d).trans ((hs i).next _).symm)
    rw [ite_eq_right d,a]
    rcases f0 with g|g <;> simp [b,g,distinct,(distinct i).symm]
  refine ⟨b,?_⟩
  intro i j ne x y ei ej mi
  have mj := (hc i j x y ei ej).1.mp mi
  rw [code i x y mi ei,code j x y mj ej]
  have := H i j ne (x,y) ((ty i x y).mpr ⟨mi,ei⟩) ((ty j x y).mpr ⟨mj,ej⟩)
  grind

def pattern (w : I → Bool → X → Bool) := ∀ i x, w i false x = w i true x ↔ x = M i

lemma labels (hs : ∀ i, tour (S i)) (ht : twiceE S) (hc : compatible S M) :
    ∃ w : I → Bool → X → Bool, pattern M w ∧
      (∀ i j, i ≠ j → ∀ x y, edge (S i) x y → edge (S j) x y → M i = x →
        ∀ t u, tip (S i) (w i t) x y ≠ tip (S j) (w j u) x y) ∧
      (∀ i x y, edge (S i) x y → M i ≠ x → M i ≠ y →
        ∀ t, (tip (S i) (w i t) x y = tip (S i) (w i t) y x ↔ tag S i x y)) := by
  obtain ⟨b,B⟩ := markBits S M hs ht hc
  choose a ha pa using fun i => extend (hs i) (M i) (b i) (tag S i)
  let w (i : I) (t : Bool) (x : X) := if x = M i then b i else if t then !(a i x) else a i x
  refine ⟨w,?_,?_,?_⟩
  · intro i x
    by_cases e : x = M i <;> simp [w,e]
  · intro i j d x y ei ej mi t u
    have mj := (hc i j x y ei ej).1.mp mi
    simpa only [tip,w,mi,mj,↓reduceIte] using B i j d x y ei ej mi
  · have go (i x) (hx : M i ≠ x) (hy : M i ≠ S i x) (t : Bool) :
        tip (S i) (w i t) x (S i x) = tip (S i) (w i t) (S i x) x ↔ tag S i x (S i x) := by
      rw [tip_go,tip_rev (hs i),← pa i x hy.symm]
      cases t <;> simp [w,hx.symm,hy.symm]
    intro i x y e hx hy t
    rcases e with rfl|rfl
    · exact go i x hx hy t
    · rw [tagSym,eq_comm]; exact go i y hy hx t

lemma tip_same (s : X → X) (w v) (x y) : tip s w x y = tip s v x y ↔ w x = v x := by
  unfold tip; split <;> simp

lemma tag_unique (ht : twiceE S) (x y) (ne : x ≠ y) (i j) (ei : edge (S i) x y)
    (ej : edge (S j) x y) (e : tag S i x y ↔ tag S j x y) : i=j := by
  obtain ⟨a,b,d,H⟩ := card_eq_two.mp (ht x y ne)
  have mem (k : I) : edge (S k) x y ↔ k=a ∨ k=b := by
    have r : k ∈ univ.filter (fun l => edge (S l) x y) ↔ k=a ∨ k=b := by rw [H];simp
    simpa using r
  have ti (k) : tag S k x y ↔ k ≤ a ∧ k ≤ b := by
    simp only [tag,mem]
    grind
  rw [ti,ti] at e
  rw [mem] at ei ej
  grind

def cover (m : I → Bool → V → V) := ∀ x y : V, x.1 ≠ y.1 → ∃! u : I × Bool, m u.1 u.2 x = y

lemma full (m : I → Bool → V → V) (v : ∀ i t, validM (m i t))
    (inj : ∀ z, Function.Injective (fun u : I × Bool => m u.1 u.2 z)) : cover m := by
  intro z y ne
  let f := fun u : I × Bool => m u.1 u.2 z
  have sub : univ.image f ⊆ univ.filter (fun y : V => y.1 ≠ z.1) := by
    intro a ha
    obtain ⟨u,_,rfl⟩ := mem_image.mp ha
    exact mem_filter.mpr ⟨mem_univ _,(v u.1 u.2 z).2⟩
  have small : univ.filter (fun a : V => ¬ a.1 ≠ z.1) = {(z.1,true),(z.1,false)} := by
    ext ⟨x,b⟩
    cases b <;> simp
  have count := card_filter_add_card_filter_not (s := univ) (fun a : V => a.1 ≠ z.1)
  rw [small] at count
  have eq := eq_of_subset_of_card_le sub (by
    rw [card_image_of_injective _ (inj z)]
    simp [V,X,I] at count ⊢
    omega)
  have hy : y ∈ univ.image f := by rw [eq];exact mem_filter.mpr ⟨mem_univ _,ne.symm⟩
  obtain ⟨u,_,hu⟩ := mem_image.mp hy
  exact ⟨u,hu,fun a ha => inj z (ha.trans hu.symm)⟩

lemma construct (hs : ∀ i, tour (S i)) (ht : twiceE S) (hc : compatible S M) :
    ∃ w, pattern M w ∧ cover (fun i t => mate (S i) (w i t)) := by
  obtain ⟨w,hw,marks,parity⟩ := labels S M hs ht hc
  refine ⟨w,hw,full _ (fun i t => mate_ok (hs i) (w i t)) ?_⟩
  intro z
  rintro ⟨i,t⟩ ⟨j,u⟩ he
  change mate (S i) (w i t) z = mate (S j) (w j u) z at he
  have aa := mate_tips (hs i) (w i t) z
  have bb := mate_tips (hs j) (w j u) z
  dsimp only at aa bb
  rw [← he] at bb
  let x := z.1
  let y := (mate (S i) (w i t) z).1
  have ne : x ≠ y := (mate_ok (hs i) (w i t) z).2.symm
  have ex := aa.2.1.trans bb.2.1.symm
  have ey := aa.2.2.trans bb.2.2.symm
  have ij : i=j := by
    by_contra d
    have nx : M i ≠ x := fun e => marks i j d x y aa.1 bb.1 e t u ex
    have ny : M i ≠ y := fun e => marks i j d y x (Or.symm aa.1) (Or.symm bb.1) e t u ey
    obtain ⟨cx,cy⟩ := hc i j x y aa.1 bb.1
    apply d
    apply tag_unique S ht x y ne i j aa.1 bb.1
    rw [← parity i x y aa.1 nx ny t,← parity j x y bb.1 (mt cx.mpr nx) (mt cy.mpr ny) u]
    exact iff_of_eq (congrArg₂ Eq ex ey)
  subst j
  have ax : w i t x = w i u x := (tip_same _ _ _ _ _).mp ex
  have ay : w i t y = w i u y := (tip_same _ _ _ _ _).mp ey
  cases t <;> cases u
  · rfl
  · exact (ne (((hw i x).mp ax).trans ((hw i y).mp ay).symm)).elim
  · exact (ne (((hw i x).mp ax.symm).trans ((hw i y).mp ay.symm).symm)).elim
  · rfl

lemma hitsBool (f : Bool → Bool) (ne : f false ≠ f true) (b : Bool) : ∃ t, f t = b := by
  cases b <;> cases h : f false <;> cases k : f true <;> simp_all

lemma necessary (hs : ∀ i, tour (S i)) (w m) (hw : pattern M w)
    (l : ∀ i t, link (S i) (w i t) (m i t)) (v : ∀ i t, validM (m i t))
    (co : cover m) : compatible S M := by
  have agree (i j x y) (ei : edge (S i) x y) (ej : edge (S j) x y) (mi : M i = x) :
      M j = x := by
    by_contra mj
    have ne : x ≠ y := by
      rintro rfl
      exact (hs i).nofix x (ei.elim id id)
    have diff (k a b) (d : M k ≠ a) :
        tip (S k) (w k false) a b ≠ tip (S k) (w k true) a b :=
      fun e => d ((hw k a).mp ((tip_same _ _ _ _ _).mp e)).symm
    obtain ⟨u,hu⟩ := hitsBool (fun t => tip (S j) (w j t) x y) (diff j x y mj)
      (tip (S i) (w i false) x y)
    obtain ⟨t,ht⟩ := hitsBool (fun t => tip (S i) (w i t) y x) (diff i y x (mi ▸ ne : M i ≠ y))
      (tip (S j) (w j u) y x)
    have hx : tip (S i) (w i t) x y = tip (S i) (w i false) x y := by
      cases t
      · rfl
      · exact (tip_same _ _ _ _ _).mpr ((hw i x).mpr mi.symm).symm
    have ai := along (hs i) (l i t) (v i t) ei
    have aj := along (hs j) (l j u) (v j u) ej
    rw [hx,ht] at ai
    rw [hu] at aj
    obtain ⟨a,_,uniq⟩ := co (x,tip (S i) (w i false) x y) (y,tip (S j) (w j u) y x) ne
    have e : (i,t) = (j,u) := (uniq (i,t) ai).trans (uniq (j,u) aj).symm
    have ij : i=j := congrArg Prod.fst e
    exact mj (ij ▸ mi)
  intro i j x y ei ej
  exact ⟨⟨agree i j x y ei ej,agree j i x y ej ei⟩,
    ⟨agree i j y x (Or.symm ei) (Or.symm ej),agree j i y x (Or.symm ej) (Or.symm ei)⟩⟩

end MarkLift
open MarkLift


theorem Conjectures.PerfectFactorsSixtyFour.MarkedCycleLiftCriterion : (by
    classical
    exact ∀ (s : Fin 31 → Fin 32 → Fin 32) (mark : Fin 31 → Fin 32),
      (let V := Fin 32 × Bool
       let a : V → V := fun x => (x.1, Bool.not x.2)
       let joined := fun (f g : V → V) =>
         ∀ c : V → Bool,
           (∀ x, c (f x) = c x ∧ c (g x) = c x) → ∀ x y, c x = c y
       let edge := fun (i : Fin 31) (x y : Fin 32) => s i x = y ∨ s i y = x
       (∀ i, Function.Bijective (s i) ∧
         (∀ c : Fin 32 → Bool, (∀ x, c (s i x) = c x) → ∀ x y, c x = c y)) →
       (∀ i j, i ≠ j → ∃ x y, edge i x y ∧ ¬ edge j x y) →
       (∀ x y, x ≠ y → (Finset.univ.filter (fun i : Fin 31 => edge i x y)).card = 2) →
       ((∀ i j x y, edge i x y → edge j x y →
           (mark i = x ↔ mark j = x) ∧ (mark i = y ↔ mark j = y)) ↔
        (∃ (w : Fin 31 → Bool → Fin 32 → Bool) (m : Fin 31 → Bool → V → V),
          (∀ i x, (w i false x = w i true x ↔ x = mark i)) ∧
          (∀ i t x, m i t (x, w i t x) = (s i x, Bool.not (w i t (s i x)))) ∧
          (∀ i t z, m i t (m i t z) = z ∧ (m i t z).1 ≠ z.1) ∧
          (∀ x y : V, x.1 ≠ y.1 → ∃! u : Fin 31 × Bool, m u.1 u.2 x = y) ∧
          (∀ i t, joined a (m i t)) ∧
          (∀ i, joined (m i false) (m i true)))))) := by
  intro S M
  dsimp only
  intro hs _ ht
  change ∀ i, tour (S i) at hs
  change twiceE S at ht
  constructor
  · intro hc
    obtain ⟨w,hw,co⟩ := construct S M hs ht hc
    exact ⟨w,fun i t => mate (S i) (w i t),hw,fun i t => mate_link _ _,
      fun i t => mate_ok (hs i) _,co,fun i t => anchor_connected (hs i) _,
      fun i => connected (hs i) (M i) _ _ (hw i)⟩
  · rintro ⟨w,m,hw,l,v,co,_⟩
    exact necessary S M hs w m hw l v co
