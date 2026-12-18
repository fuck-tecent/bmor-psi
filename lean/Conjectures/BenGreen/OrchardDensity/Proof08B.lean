import Conjectures.BenGreen.OrchardDensity.Proof08A

noncomputable section
section
open Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.Complete
open OrchardRoots.Motion (P Line Marks Marked Curve value)
open OrchardRoots.Sections (Loaded Contains role role_sub role_count)
open OrchardRoots.Cascade (trace)
open Chart (Proj wt pt)
variable {A B : Finset P} {T U W : Finset Line} {p : Marks} {f : Proj}
    {n m C k M D K H N : ℕ} {l j : Line} {x y z : P} {q : Curve}
namespace Bin
variable {g : P → ℤ} {η : ℝ} {d : ℤ} {v : Fin 3 → ℤ} {i j' : Fin 3}

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma tagged (o : Marked A T p) (hl : l ∈ part T p g v) (i : Fin 3) :
    p l i ∈ compartment A g (v i) := by
  obtain ⟨hl,he⟩ := mem_filter.mp hl
  exact mem_filter.mpr ⟨role_mem o hl i,congrFun he i⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma in_part (o : Marked A T p) (v : Index) (g : P → ℤ) :
    Marked (piece A g v) (part T p g v) p := by
  intro l hl
  have hm := o l (mem_filter.mp hl).1
  exact ⟨hm.1,fun i => ⟨in_piece i (tagged o hl i),(hm.2.1 i).2⟩,hm.2.2⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma cost (o : Marked A T p) {i j : Fin 3} (h : i ≠ j) :
    (part T p g v).card ≤ (compartment A g (v i)).card * (compartment A g (v j)).card :=
  mark_cost (in_part o v g) h (fun _ h' => tagged o h' i) (fun _ h' => tagged o h' j)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Law.eq (h : Law p g T d) (hv : v ∈ T.image (tag p g)) : v 0 = v 1+v 2+d := by
  obtain ⟨l,hl,rfl⟩ := mem_image.mp hv
  exact h l hl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma eq_of_two {a b : Index} (ha : a 0 = a 1+a 2+d) (hb : b 0 = b 1+b 2+d)
    {r s : Fin 3} (rs : r ≠ s) (e : a r = b r) (u : a s = b s) : a = b := by
  fin_cases r <;> fin_cases s <;> simp at rs e u <;> funext i <;> fin_cases i <;> simp <;> omega
end Bin
end OrchardTriple.Complete
end
end
section
open Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.Complete
open OrchardRoots.Motion (P Line Marks Marked Curve value)
open OrchardRoots.Sections (Loaded Contains role role_sub role_count)
open OrchardRoots.Cascade (trace)
open Chart (Proj wt pt)
variable {A B : Finset P} {T U W : Finset Line} {p : Marks} {f : Proj}
    {n m C k M D K H N : ℕ} {l j : Line} {x y z : P} {q : Curve}
namespace Bin
variable {g : P → ℤ} {η : ℝ} {d : ℤ} {v : Fin 3 → ℤ} {i j' : Fin 3}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def pair (A : Finset P) (g : P → ℤ) (i j : Fin 3) (v : Index) :=
  compartment A g (v i) ×ˢ compartment A g (v j)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma disjoint (h : Law p g T d) (A : Finset P) {i j : Fin 3} (ij : i ≠ j) :
    (↑(T.image (tag p g)) : Set Index).PairwiseDisjoint (pair A g i j) := by
  intro a ha b hb ne
  apply Finset.disjoint_left.mpr
  intro u hu hv
  obtain ⟨h₁,h₂⟩ := mem_product.mp hu
  obtain ⟨h₃,h₄⟩ := mem_product.mp hv
  exact ne (eq_of_two (h.eq ha) (h.eq hb) ij
    ((mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₃).2)
    ((mem_filter.mp h₂).2.symm.trans (mem_filter.mp h₄).2))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem charge (h : Law p g T d) (A : Finset P) {i j : Fin 3} (ij : i ≠ j) :
    (∑ v ∈ T.image (tag p g),
      (compartment A g (v i)).card*(compartment A g (v j)).card) ≤ A.card^2 := by
  have b : (T.image (tag p g)).biUnion (pair A g i j) ⊆ A ×ˢ A := by
    intro u hu
    obtain ⟨v,_,hv⟩ := mem_biUnion.mp hu
    obtain ⟨s,t⟩ := mem_product.mp hv
    exact mem_product.mpr ⟨(mem_filter.mp s).1,(mem_filter.mp t).1⟩
  have q := card_le_card b
  rw [card_biUnion (disjoint h A ij),card_product,←sq] at q
  simp only [pair,card_product] at q
  exact q
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def price (a b c : ℕ) := a*b+a*c+b*c
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def weight (A : Finset P) (g : P → ℤ) (v : Index) :=
  price (compartment A g (v 0)).card (compartment A g (v 1)).card (compartment A g (v 2)).card
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem weight_sum (h : Law p g T d) (A : Finset P) :
    (∑ v ∈ T.image (tag p g), weight A g v) ≤ 3*A.card^2 := by
  unfold weight price
  rw [sum_add_distrib,sum_add_distrib]
  have a := charge h A (by decide : (0 : Fin 3) ≠ 1)
  have b := charge h A (by decide : (0 : Fin 3) ≠ 2)
  have c := charge h A (by decide : (1 : Fin 3) ≠ 2)
  omega
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma price_bound {a b c t u : ℕ} (small : t ≤ a+b+c)
    (ab : u ≤ a*b) (ac : u ≤ a*c) (bc : u ≤ b*c) :
    t^2*u ≤ (3*price a b c)^2 := by
  let w := price a b c
  have ab' : a*b ≤ w := by unfold w price;omega
  have ac' : a*c ≤ w := by unfold w price;omega
  have bc' : b*c ≤ w := by unfold w price;omega
  have one : a^2*u ≤ w^2 :=
    (Nat.mul_le_mul_left _ bc).trans
      ((by ring : a^2*(b*c) = (a*b)*(a*c)).le.trans (by rw [sq];exact Nat.mul_le_mul ab' ac'))
  have two : b^2*u ≤ w^2 :=
    (Nat.mul_le_mul_left _ ac).trans
      ((by ring : b^2*(a*c) = (a*b)*(b*c)).le.trans (by rw [sq];exact Nat.mul_le_mul ab' bc'))
  have three : c^2*u ≤ w^2 :=
    (Nat.mul_le_mul_left _ ab).trans
      ((by ring : c^2*(a*b) = (a*c)*(b*c)).le.trans (by rw [sq];exact Nat.mul_le_mul ac' bc'))
  have e : t ≤ 3*a ∨ t ≤ 3*b ∨ t ≤ 3*c := by omega
  rcases e with ha|hb|hc
  · exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ha 2)).trans
      (by rw [mul_pow,mul_pow,mul_assoc];exact Nat.mul_le_mul_left _ one)
  · exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hb 2)).trans
      (by rw [mul_pow,mul_pow,mul_assoc];exact Nat.mul_le_mul_left _ two)
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hc 2)).trans
    (by rw [mul_pow,mul_pow,mul_assoc];exact Nat.mul_le_mul_left _ three)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma bill (o : Marked A T p) (g : P → ℤ) (v : Index) :
    (piece A g v).card^2*(part T p g v).card ≤ (3*weight A g v)^2 :=
  price_bound piece_size (cost o (by decide : (0 : Fin 3) ≠ 1))
    (cost o (by decide : (0 : Fin 3) ≠ 2)) (cost o (by decide : (1 : Fin 3) ≠ 2))
end Bin
end OrchardTriple.Complete
end
end
section
open Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.Complete
open OrchardRoots.Motion (P Line Marks Marked Curve value)
open OrchardRoots.Sections (Loaded Contains role role_sub role_count)
open OrchardRoots.Cascade (trace)
open Chart (Proj wt pt)
variable {A B : Finset P} {T U W : Finset Line} {p : Marks} {f : Proj}
    {n m C k M D K H N : ℕ} {l j : Line} {x y z : P} {q : Curve}
namespace Bin
variable {g : P → ℤ} {η : ℝ} {d : ℤ} {v : Fin 3 → ℤ} {i j' : Fin 3}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def plenty (A : Finset P) (T : Finset Line) (p : Marks) (g : P → ℤ) (D : ℕ) (v : Index) :=
  (piece A g v).card^2 ≤ D^2*(part T p g v).card
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem cheap (o : Marked A T p) {S : Finset Index} (h : Law p g T d)
    (hs : S ⊆ T.image (tag p g)) (no : ∀ v ∈ S, ¬plenty A T p g D v) :
    D*(∑ v ∈ S, (part T p g v).card) ≤ 9*A.card^2 := by
  have per (v : Index) (hv : v ∈ S) : D*(part T p g v).card ≤ 3*weight A g v := by
    have low := Nat.le_of_not_ge (no _ hv)
    have hh := (Nat.mul_le_mul_right (part T p g v).card low).trans (bill o g v)
    rw [mul_assoc,←sq,←mul_pow] at hh
    exact le_of_not_gt fun gt => (Nat.pow_lt_pow_left gt (by decide : 2 ≠ 0)).not_ge hh
  rw [mul_sum]
  refine (sum_le_sum per).trans ?_
  rw [←mul_sum]
  exact (Nat.mul_le_mul_left 3 ((sum_le_sum_of_subset hs).trans (weight_sum h A))).trans_eq
    (by ring)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma good (o : Marked A T p) (h : Law p g T d) (mass : A.card^2 ≤ C*T.card) :
    ∃ S ⊆ T.image (tag p g), (∀ v ∈ S, plenty A T p g (18*C) v) ∧
      A.card^2 ≤ 2*C*(∑ v ∈ S, (part T p g v).card) := by
  let J := T.image (tag p g)
  let ok := plenty A T p g (18*C)
  let num (v : Index) := (part T p g v).card
  have z := cheap o h (S := J.filter (fun v => ¬ok v)) (D := 18*C)
    (filter_subset ..) (fun _ hi => (mem_filter.mp hi).2)
  have e : T.card = ∑ v ∈ J, num v :=
    card_eq_sum_card_fiberwise (show Set.MapsTo (tag p g) ↑T ↑J from
      fun l hl => mem_image_of_mem _ hl)
  rw [←sum_filter_add_sum_filter_not J ok num] at e
  refine ⟨J.filter ok,filter_subset ..,fun _ hi => (mem_filter.mp hi).2,?_⟩
  rw [e,mul_add] at mass
  change 18*C*(∑ v ∈ J with ¬ok v, num v) ≤ _ at z
  change _ ≤ 2*C*(∑ v ∈ J with ok v, num v)
  rw [mul_assoc 18] at z
  rw [mul_assoc 2]
  omega
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem sizes (o : Marked A T p) (h : Law p g T d) (mass : A.card^2 ≤ C*T.card) (N : ℕ) :
    (∃ U ⊆ T, A.card^2 ≤ 4*C*U.card ∧
      ∀ l ∈ U, ∀ i : Fin 3, (compartment A g (g (p l i))).card ≤ N) ∨
    (∃ S ⊆ T.image (tag p g), A.card^2 ≤ 4*C*(∑ v ∈ S, (part T p g v).card) ∧
      ∀ v ∈ S, N ≤ (piece A g v).card ∧ plenty A T p g (18*C) v) := by
  obtain ⟨S,sub,good,high⟩ := good o h mass
  let big := fun v => N ≤ (piece A g v).card
  let num (v : Index) := (part T p g v).card
  have e := sum_filter_add_sum_filter_not S big num
  have choice := half high e.symm.le
  rw [←mul_assoc,show 2*2 = (4:ℕ) by decide] at choice
  rcases choice with b|s
  · exact .inr ⟨S.filter big,(filter_subset ..).trans sub,b,
      fun v hv => ⟨(mem_filter.mp hv).2,good v (mem_filter.mp hv).1⟩⟩
  left
  let V := S.filter (fun v => ¬big v)
  refine ⟨T.filter (fun l => tag p g l ∈ V),filter_subset ..,?_,?_⟩
  · rw [←sum_card_fiberwise_eq_card_filter]
    exact s
  intro l hl i
  have hh := (mem_filter.mp (mem_filter.mp hl).2).2
  exact (card_le_card (in_piece (A := A) (g := g) (v := tag p g l) i)).trans
    (Nat.le_of_not_ge hh)
end Bin
end OrchardTriple.Complete
end
end
section
open Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.Complete
open OrchardRoots.Motion (P Line Marks Marked Curve value)
open OrchardRoots.Sections (Loaded Contains role role_sub role_count)
open OrchardRoots.Cascade (trace)
open Chart (Proj wt pt)
variable {A B : Finset P} {T U W : Finset Line} {p : Marks} {f : Proj}
    {n m C k M D K H N : ℕ} {l j : Line} {x y z : P} {q : Curve}
namespace Bin
variable {g : P → ℤ} {η : ℝ} {d : ℤ} {v : Fin 3 → ℤ} {i j' : Fin 3}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def relation (d : ℤ) (x y z : ℝ) := x = y+z+d
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma relation_bound (d : ℤ) : RC.Net.Bound (relation d) 1 := by
  intro x y z a b c hx ha
  unfold relation at hx ha
  simp only [Real.dist_eq,Nat.cast_one,one_mul]
  refine ⟨?_,?_,?_⟩
  · rw [show x-a = (y-b)+(z-c) by linarith]
    exact abs_add_le _ _
  · rw [show y-b = -(z-c)+(x-a) by linarith]
    exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
  rw [show z-c = (x-a) + -(y-b) by linarith]
  exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def short (A : Finset P) (g : P → ℤ) (M : ℕ) :=
  A.filter fun x => (compartment A g (g x)).card ≤ M
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma short_small (A : Finset P) (g : P → ℤ) (M : ℕ) :
    OrchardRoots.Net.small (short A g M) (fun x => (g x:ℝ)) M := by
  intro b
  let S := (short A g M).filter fun x => (g x:ℝ) = b
  change S.card ≤ M
  rcases S.eq_empty_or_nonempty with e|⟨x,hx⟩
  · simp [e]
  obtain ⟨hx,he⟩ := mem_filter.mp hx
  refine le_trans (card_le_card ?_) (mem_filter.mp hx).2
  intro y hy
  obtain ⟨hy,hb⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨(mem_filter.mp hy).1,Int.cast_injective (hb.trans he.symm)⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem short_win (k C M : ℕ) (kp : 0 < k) (cp : 0 < C) :
    ∃ D N : ℕ, 0 < D ∧ ∀ {A : Finset P} {T : Finset Line} {p : Marks} {g : P → ℤ} {d : ℤ},
      N ≤ A.card → Green69.AtMostOnLine k A → Marked A T p →
      A.card^2 ≤ C*T.card → Law p g T d →
      (∀ l ∈ T, ∀ i, (compartment A g (g (p l i))).card ≤ M) → Wins A D := by
  obtain ⟨L,N,_,go⟩ := OrchardRoots.Net.secants ℝ k C M 1 kp cp
  refine ⟨L+1,N+1,by positivity,?_⟩
  intro A T p g d big cap o mass h small
  have u : short A g M ⊆ A := filter_subset ..
  have om : Marked (short A g M) T p := fun l hl =>
    ⟨(o l hl).1,fun i => ⟨mem_filter.mpr ⟨role_mem o hl i,small l hl i⟩,((o l hl).2.1 i).2⟩,
      (o l hl).2.2⟩
  have hh (l) (hl : l ∈ T) : relation d (g (p l 0)) (g (p l 1)) (g (p l 2)) := by
    unfold relation
    exact_mod_cast h l hl
  obtain ⟨Q,i,dq,U,v,m,w⟩ := go (by omega) (card_le_card u) (subset_cap cap u) om mass
    (short_small A g M) (relation_bound d) hh
  have sub : role U p 0 ⊆ trace A Q := by
    intro x hx
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hx
    obtain ⟨a,b⟩ := (om _ (v hl)).2.1 0
    exact mem_filter.mpr ⟨u a,w _ hl _ a b⟩
  have ap : 0 < A.card := by omega
  have bound : A.card ≤ L*(trace A Q).card := by
    apply Nat.le_of_mul_le_mul_right _ ap
    rw [←sq,mul_assoc]
    exact m.trans (Nat.mul_le_mul_left L ((role_count o v 0).trans
      (Nat.mul_le_mul_right _ (card_le_card sub))))
  have t := Nat.pos_of_mul_pos_left (ap.trans_le bound)
  exact ⟨Q,i,dq,bound.trans_lt (by rw [add_mul,one_mul];omega)⟩
end Bin
end OrchardTriple.Complete
end
end
section
open Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.Complete
open OrchardRoots.Motion (P Line Marks Marked Curve value)
open OrchardRoots.Sections (Loaded Contains role role_sub role_count)
open OrchardRoots.Cascade (trace)
open Chart (Proj wt pt)
variable {A B : Finset P} {T U W : Finset Line} {p : Marks} {f : Proj}
    {n m C k M D K H N : ℕ} {l j : Line} {x y z : P} {q : Curve}
namespace Bin
variable {g : P → ℤ} {η : ℝ} {d : ℤ} {v : Fin 3 → ℤ} {i j' : Fin 3}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def tinted (A : Finset P) (p : Marks) (g : P → ℤ) (R : ℕ) (l : Line) :=
  let B := compartment A g (g (p l 0))
  9*(2*R)^2 ≤ B.card ∧ ∃ Q : Curve, Irreducible Q ∧ Q.totalDegree = 3 ∧
    B.card < R*(B ∩ trace A Q).card ∧ p l 1 ∈ trace A Q
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma colors {R : ℕ} (rp : 0 < R)
    (large : 9*(2*R)^2 ≤ B.card) {V : Finset (Finset P)}
    (quality : ∀ X ∈ V, ∃ Q : Curve, X = trace A Q ∧ Irreducible Q ∧
      Q.totalDegree = 3 ∧ B.card < R*(B ∩ X).card) : V.card < 2*R := by
  refine OrchardRoots.Cascade.rich_list (X := id) (A := B) (B := 9) ?_ large rp ?_
  · intro X hX Y hY ne
    obtain ⟨Q,rfl,hq,dq,_⟩ := quality _ hX
    obtain ⟨F,rfl,hf,df,_⟩ := quality _ hY
    exact FiniteRank.GraphPatch.recast (OrchardRoots.Cascade.trace_bound hq hf dq df ne)
  intro X hX
  obtain ⟨Q,_,_,_,s⟩ := quality _ hX
  by_contra! lo
  exact s.not_ge (le_trans (Nat.mul_le_mul_left _ (FiniteRank.GraphPatch.recast
    (le_refl _))) lo)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma popular {α : Type} {U : Finset α} (j : α → P) (m : A.card^2 ≤ C*U.card)
    (np : 0 < A.card) (h : ∀ i ∈ U, j i ∈ A) :
    ∃ W ⊆ U, A.card ≤ C*W.card ∧ ∃ x : P, ∀ i ∈ W, j i = x := by
  obtain ⟨W,w,b,e⟩ := pigeon j (density_ne np m) h
  refine ⟨W,w,?_,e⟩
  apply Nat.le_of_mul_le_mul_left _ np
  rw [←sq,mul_left_comm]
  exact m.trans (Nat.mul_le_mul_left _ b)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem tinted_win {R : ℕ} (rp : 0 < R) (ap : 0 < A.card) (o : Marked A T p)
    (m : A.card^2 ≤ C*T.card) (h : ∀ l ∈ T, tinted A p g R l) :
    Wins A (C*(2*R)+1) := by
  obtain ⟨W,w,hW,x,hx⟩ := popular (fun l => p l 0) m ap (fun _ hl => role_mem o hl _)
  have nw := card_pos.mp (Nat.pos_of_mul_pos_left (ap.trans_le hW))
  let B := compartment A g (g x)
  have tick (l) (hl : l ∈ W) : 9*(2*R)^2 ≤ B.card ∧
      ∃ Q : Curve, Irreducible Q ∧ Q.totalDegree = 3 ∧
        B.card < R*(B ∩ trace A Q).card ∧ p l 1 ∈ trace A Q := by
    have he := h l (w hl)
    unfold tinted at he
    rw [hx l hl] at he
    exact he
  have big := (tick nw.choose nw.choose_spec).1
  choose! Q qq using fun l hl => (tick l hl).2
  let col (l : Line) := trace A (Q l)
  have few : (W.image col).card < 2*R := by
    refine colors (A := A) rp big ?_
    intro X hX
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hX
    exact ⟨Q l,rfl,(qq l hl).1,(qq l hl).2.1,(qq l hl).2.2.1⟩
  obtain ⟨U,u,sz,Z,hz⟩ := pigeon col nw (V := W.image col) fun _ hl => mem_image_of_mem _ hl
  have hi : U.card ≤ Z.card := by
    refine card_le_card_of_injOn (fun l => p l 1) ?_ ?_
    · intro l hl
      rw [←hz l hl]
      exact (qq _ (u hl)).2.2.2
    exact fun _ a _ b e => role_pair o (by decide : (0 : Fin 3) ≠ 1) (w (u a)) (w (u b))
      ((hx _ (u a)).trans (hx _ (u b)).symm) e
  have tot : A.card ≤ C*(2*R)*Z.card := by
    rw [mul_assoc C]
    exact hW.trans (Nat.mul_le_mul_left _ (sz.trans (Nat.mul_le_mul few.le hi)))
  obtain ⟨l,hl⟩ := card_pos.mp (Nat.pos_of_mul_pos_left ((card_pos.mpr nw).trans_le sz))
  refine ⟨Q l,(qq _ (u hl)).1,(qq _ (u hl)).2.1,?_⟩
  change _ < _*(col l).card
  rw [hz l hl,add_mul,one_mul]
  have hp := Nat.pos_of_mul_pos_left (ap.trans_le tot)
  omega
end Bin
end OrchardTriple.Complete
end
end
section
open Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.Complete
open OrchardRoots.Motion (P Line Marks Marked Curve value)
open OrchardRoots.Sections (Loaded Contains role role_sub role_count)
open OrchardRoots.Cascade (trace)
open Chart (Proj wt pt)
variable {A B : Finset P} {T U W : Finset Line} {p : Marks} {f : Proj}
    {n m C k M D K H N : ℕ} {l j : Line} {x y z : P} {q : Curve}
namespace Bin
variable {g : P → ℤ} {η : ℝ} {d : ℤ} {v : Fin 3 → ℤ} {i j' : Fin 3}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def threshold (M : ℕ) := M*(9*(2*(M+1))^2)+1
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma paint (o : Marked A T p) (large : threshold M ≤ (piece A g v).card)
    (hq : Irreducible q) (dq : q.totalDegree = 3) (u : U ⊆ part T p g v)
    (m : (piece A g v).card^2 ≤ M*U.card)
    (cov : ∀ l ∈ U, Contains (piece A g v) q l) :
    ∀ l ∈ U, tinted A p g (M+1) l := by
  let B := compartment A g (v 0)
  let X := piece A g v
  have om := in_part o v g
  have count : X.card ≤ M*(role U p 0).card := by
    have xp : 0 < X.card := lt_of_lt_of_le (Nat.succ_pos _) large
    apply Nat.le_of_mul_le_mul_right _ xp
    rw [←sq,mul_assoc]
    exact m.trans (Nat.mul_le_mul_left M (role_count om u 0))
  have used (l) (hl : l ∈ U) (i : Fin 3) :
      p l i ∈ compartment A g (v i) ∩ trace A q := by
    have a := tagged o (u hl) i
    obtain ⟨h₁,h₂⟩ := (om _ (u hl)).2.1 i
    exact mem_inter.mpr ⟨a,mem_filter.mpr ⟨piece_in h₁,cov _ hl _ h₁ h₂⟩⟩
  have sub : role U p 0 ⊆ B ∩ trace A q := by
    intro x hx
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hx
    exact used l hl 0
  have high : X.card ≤ M*(B ∩ trace A q).card :=
    count.trans (Nat.mul_le_mul_left _ (card_le_card sub))
  have size : B.card ≤ X.card := card_le_card (in_piece _)
  have a : (B ∩ trace A q).card ≤ B.card := card_le_card inter_subset_left
  have large' : M*(9*(2*(M+1))^2) < M*(B ∩ trace A q).card :=
    lt_of_lt_of_le large high
  have hi := Nat.lt_of_mul_lt_mul_left large'
  intro l hl
  have eq : g (p l 0) = v 0 := (mem_filter.mp (tagged o (u hl) 0)).2
  unfold tinted
  rw [eq]
  refine ⟨hi.le.trans a,q,hq,dq,?_,(mem_inter.mp (used l hl 1)).2⟩
  change B.card < (M+1)*(B ∩ trace A q).card
  rw [add_mul,one_mul]
  omega
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma gain (o : Marked A T p) (big : threshold M ≤ (piece A g v).card)
    (h : Loaded (piece A g v) (part T p g v) M) :
    ∃ U ⊆ part T p g v, (part T p g v).card ≤ M*U.card ∧
      ∀ l ∈ U, tinted A p g (M+1) l := by
  obtain ⟨Q,i,d,U,u,sz,h⟩ := h
  exact ⟨U,u,(total_cap (in_part o v g)).trans sz,paint o big i d u sz h⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma color_union (o : Marked A T p) {S : Finset Index}
    (good : ∀ v ∈ S, threshold M ≤ (piece A g v).card ∧
      Loaded (piece A g v) (part T p g v) M) :
    ∃ U ⊆ T, (∑ v ∈ S, (part T p g v).card) ≤ M*U.card ∧
      ∀ l ∈ U, tinted A p g (M+1) l := by
  choose! F u cost hits using fun v hv => gain o (good v hv).1 (good v hv).2
  refine ⟨S.biUnion F,?_,?_,?_⟩
  · intro l hl
    obtain ⟨v,hv,hm⟩ := mem_biUnion.mp hl
    exact (mem_filter.mp (u _ hv hm)).1
  · have dis : (S : Set Index).PairwiseDisjoint F := by
      intro v hv w hw ne
      apply Finset.disjoint_left.mpr
      intro l hl hj
      exact ne ((mem_filter.mp (u _ hv hl)).2.symm.trans (mem_filter.mp (u _ hw hj)).2)
    rw [card_biUnion dis,mul_sum]
    exact sum_le_sum cost
  intro l hl
  obtain ⟨v,hv,hm⟩ := mem_biUnion.mp hl
  exact hits _ hv l hm
end Bin
end OrchardTriple.Complete
end
end
section
open Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.Complete
open OrchardRoots.Motion (P Line Marks Marked Curve value)
open OrchardRoots.Sections (Loaded Contains role role_sub role_count)
open OrchardRoots.Cascade (trace)
open Chart (Proj wt pt)
variable {A B : Finset P} {T U W : Finset Line} {p : Marks} {f : Proj}
    {n m C k M D K H N : ℕ} {l j : Line} {x y z : P} {q : Curve}
namespace Bin
variable {g : P → ℤ} {η : ℝ} {d : ℤ} {v : Fin 3 → ℤ} {i j' : Fin 3}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem coded (kp : 0 < k) (hp : 0 < η) : Uniform (Coded η) k := by
  intro C cp
  obtain ⟨M,N,mp,fill⟩ := wide_loaded k ((18*C)^2) kp (by positivity) hp
  let size := max (threshold M) N
  obtain ⟨D,Z,dp,small⟩ := short_win k (4*C) size kp (by positivity)
  let E := 4*C*M*(2*(M+1))+1
  refine ⟨max D E,Z+1,dp.trans_le (le_max_left ..),?_⟩
  intro A T p big cap o mass h
  obtain ⟨g,d,law,ch⟩ := h
  rcases sizes o law mass size with ⟨U,u,a,b⟩|⟨S,_,s,w⟩
  · have hu : Law p g U d := fun l h => law l (u h)
    exact (small (by omega) cap (subset_marked o u) a hu b).enlarge (le_max_left ..)
  have load (v) (hv : v ∈ S) : threshold M ≤ (piece A g v).card ∧
      Loaded (piece A g v) (part T p g v) M := by
    obtain ⟨hx,high⟩ := w v hv
    exact ⟨(le_max_left ..).trans hx,
      fill ((le_max_right ..).trans hx) (subset_cap cap piece_in) (in_part o v g) high (ch v)⟩
  obtain ⟨U,u,num,paint⟩ := color_union o load
  have card : A.card^2 ≤ 4*C*M*U.card := by
    rw [mul_assoc (4*C)]
    exact s.trans (Nat.mul_le_mul_left _ num)
  exact (tinted_win (Nat.succ_pos _) (by omega) (subset_marked o u) card paint).enlarge
    (le_max_right ..)
end Bin
end OrchardTriple.Complete
end
end
section
open Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.Complete
open OrchardRoots.Motion (P Line Marks Marked Curve value)
open OrchardRoots.Sections (Loaded Contains role role_sub role_count)
open OrchardRoots.Cascade (trace)
open Chart (Proj wt pt)
variable {A B : Finset P} {T U W : Finset Line} {p : Marks} {f : Proj}
    {n m C k M D K H N : ℕ} {l j : Line} {x y z : P} {q : Curve}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure Axis where
  a : ℝ
  b : ℝ
  c : ℝ
  nz : a ≠ 0
namespace Axis
variable {X : Axis} {a b c s r u v w : ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def atPt (X : Axis) (x : P) := X.a*x.1+X.b*x.2+X.c
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma point (hx : X.atPt x = X.atPt y) (hy : x.2 = y.2) : x = y := by
  unfold atPt at hx
  rw [hy] at hx
  exact Prod.ext (mul_left_cancel₀ X.nz (add_right_cancel (add_right_cancel hx))) hy
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def shift (X : Axis) (t : ℝ) : Axis := ⟨X.a,X.b,X.c-t,X.nz⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def reflect (X : Axis) : Axis := ⟨-X.a,-X.b,-X.c,neg_ne_zero.mpr X.nz⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma shift_at (X : Axis) (x : P) (t : ℝ) : (X.shift t).atPt x = X.atPt x-t := by
  unfold atPt shift
  dsimp
  ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma reflect_at (X : Axis) (x : P) : X.reflect.atPt x = - X.atPt x := by
  simp only [atPt,reflect]
  ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem generic (A : Finset P) : ∃ X : Axis, Set.InjOn X.atPt ↑A := by
  obtain ⟨t,ht⟩ := Plane.generic (A.image xy.symm)
  refine ⟨⟨1,t,0,one_ne_zero⟩,?_⟩
  intro x hx y hy he
  apply xy.symm.injective
  apply ht (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
  simp only [atPt,one_mul,add_zero] at he
  exact he
open Chart (Three)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def form (X : Axis) (v : Three) := X.a*v.2.1+X.b*v.2.2+X.c*v.1
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def zoom (X : Axis) (hs : 0 < s) : Proj where
  toFun v := (s*v.1+X.form v,X.form v,v.2.2)
  invFun w := ((w.1-w.2.1)/s,(w.2.1-X.b*w.2.2-X.c*((w.1-w.2.1)/s))/X.a,w.2.2)
  left_inv v := by
    have eq : (s*v.1+X.form v-X.form v)/s = v.1 := by
      rw [add_sub_cancel_right,mul_div_cancel_left₀ _ hs.ne']
    refine Prod.ext eq (Prod.ext ?_ rfl)
    change (X.form v-X.b*v.2.2-X.c*((s*v.1+X.form v-X.form v)/s))/X.a = v.2.1
    rw [eq,div_eq_iff X.nz,form]
    ring
  right_inv w := by
    have eq : X.a*((w.2.1-X.b*w.2.2-X.c*((w.1-w.2.1)/s))/X.a)+
        X.b*w.2.2+X.c*((w.1-w.2.1)/s) = w.2.1 := by
      rw [mul_div_cancel₀ _ X.nz]
      ring
    refine Prod.ext ?_ (Prod.ext eq rfl)
    simp only [form,eq,mul_div_cancel₀ _ hs.ne',sub_add_cancel]
  map_add' v w := by
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    all_goals simp only [form,Prod.fst_add,Prod.snd_add]; ring
  map_smul' t v := by
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · change s*(t*v.1)+(X.a*(t*v.2.1)+X.b*(t*v.2.2)+X.c*(t*v.1)) = t*(s*v.1+X.form v)
      rw [form]
      ring
    change X.a*(t*v.2.1)+X.b*(t*v.2.2)+X.c*(t*v.1) = t*X.form v
    rw [form]
    ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma wt_zoom (X : Axis) (hs : 0 < s) (x : P) :
    wt (X.zoom hs) x = s+X.atPt x := by
  change s*1+(X.a*x.1+X.b*x.2+X.c*1) = s+X.atPt x
  simp [atPt]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma coord_zoom (X : Axis) (hs : 0 < s) (x : P) :
    coord (X.zoom hs) x = X.atPt x/(s+X.atPt x) := by
  change (wt (X.zoom hs) x)⁻¹*(X.a*x.1+X.b*x.2+X.c*1) = _
  rw [wt_zoom,mul_one,div_eq_inv_mul]
  rfl
end Axis
end OrchardTriple.Complete
end
end
section
open Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.Complete
open OrchardRoots.Motion (P Line Marks Marked Curve value)
open OrchardRoots.Sections (Loaded Contains role role_sub role_count)
open OrchardRoots.Cascade (trace)
open Chart (Proj wt pt)
variable {A B : Finset P} {T U W : Finset Line} {p : Marks} {f : Proj}
    {n m C k M D K H N : ℕ} {l j : Line} {x y z : P} {q : Curve}
variable {η : ℝ} {X : Axis} {s : ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma slot_gap (u : Fin 3 → ℝ) (e : η ≤ u 1-u 0) (f : η ≤ u 2-u 1) (h : 0 ≤ η) :
    ∀ i j : Fin 3, i ≠ j → η ≤ |u i-u j| := by
  have w : η ≤ u 2-u 0 := by linarith only [h,e,f]
  have a := e.trans (le_abs_self _)
  have b := f.trans (le_abs_self _)
  have c := w.trans (le_abs_self _)
  intro i j ne
  fin_cases i <;> fin_cases j <;> first
    | exact (ne rfl).elim
    | exact a
    | exact b
    | exact c
    | exact a.trans_eq (abs_sub_comm _ _)
    | exact b.trans_eq (abs_sub_comm _ _)
    | exact c.trans_eq (abs_sub_comm _ _)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma one_lens (hs : 0 < s) (he : 0 ≤ η) (X : Axis)
    (h : ∀ l ∈ T, let x := X.atPt (p l 0); let y := X.atPt (p l 1); let z := X.atPt (p l 2)
      (s+x ≠ 0 ∧ |x/(s+x)| ≤ 2) ∧ (s+y ≠ 0 ∧ |y/(s+y)| ≤ 2) ∧
      (s+z ≠ 0 ∧ |z/(s+z)| ≤ 2) ∧
      η ≤ y/(s+y)-x/(s+x) ∧ η ≤ z/(s+z)-y/(s+y)) :
    Wide η T p := by
  refine ⟨X.zoom hs,fun l hl => ?_⟩
  obtain ⟨a,b,c,e,g⟩ := h l hl
  simp only [regular,Axis.wt_zoom,Axis.coord_zoom]
  constructor
  · intro i
    fin_cases i
    · exact a
    · exact b
    · exact c
  exact slot_gap (fun i => X.atPt (p l i)/(s+X.atPt (p l i))) e g he
end OrchardTriple.Complete
end
end
section
open Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.Complete
open OrchardRoots.Motion (P Line Marks Marked Curve value)
open OrchardRoots.Sections (Loaded Contains role role_sub role_count)
open OrchardRoots.Cascade (trace)
open Chart (Proj wt pt)
variable {A B : Finset P} {T U W : Finset Line} {p : Marks} {f : Proj}
    {n m C k M D K H N : ℕ} {l j : Line} {x y z : P} {q : Curve}
namespace Axis
variable {X : Axis} {a b c s r u v w : ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def grad (X : Axis) (p : Marks) (l : Line) :=
  ((p l 0).2 - (p l 1).2)/(X.atPt (p l 0)-X.atPt (p l 1))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma interpolate (X : Axis) (x y : P) (t : ℝ) :
    X.atPt (x + t • (y-x)) = X.atPt x + t*(X.atPt y-X.atPt x) := by
  change X.a*(x.1+t*(y.1-x.1))+X.b*(x.2+t*(y.2-x.2))+X.c = _
  unfold atPt
  ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma on_line (hx : X.atPt x ≠ X.atPt y)
    (e : x.2 = y.2 + (X.atPt x-X.atPt y)*s) :
    z ∈ line[ℝ,y,x] ↔ z.2 = y.2+(X.atPt z-X.atPt y)*s := by
  constructor
  · intro h
    obtain ⟨t,rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp h
    rw [AffineMap.lineMap_apply,vsub_eq_sub,vadd_eq_add,add_comm _ y,interpolate]
    change y.2+t*(x.2-y.2) = _
    linear_combination t*e
  intro h
  let t := (X.atPt z-X.atPt y)/(X.atPt x-X.atPt y)
  have ht : t*(X.atPt x-X.atPt y) = X.atPt z-X.atPt y :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr hx)
  have eq : y + t • (x-y) = z := by
    apply point (X := X)
    · rw [interpolate,ht];ring
    change y.2+t*(x.2-y.2) = z.2
    linear_combination t*e - h + s*ht
  exact eq ▸ OrchardRoots.Motion.affine_mem y x t
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma grad_line (o : Marked A T p) (hl : l ∈ T)
    (e : X.atPt (p l 0) ≠ X.atPt (p l 1)) (x : P) :
    x ∈ l ↔ x.2 = (p l 1).2+(X.atPt x-X.atPt (p l 1))*X.grad p l := by
  have g : (p l 0).2 = (p l 1).2+(X.atPt (p l 0)-X.atPt (p l 1))*X.grad p l := by
    rw [grad,mul_div_cancel₀ _ (sub_ne_zero.mpr e)]
    ring
  have h := o.through hl ((o _ hl).2.1 1).2 ((o _ hl).2.1 0).2
    ((o _ hl).1.ne (by decide))
  exact (iff_of_eq (congrArg (fun R : Line => x ∈ R) h.symm)).trans (on_line e g)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma heights (o : Marked A T p) (hl : l ∈ T)
    (e : X.atPt (p l 0) ≠ X.atPt (p l 1)) (i : Fin 3) :
    (p l i).2 = (p l 1).2+(X.atPt (p l i)-X.atPt (p l 1))*X.grad p l :=
  (grad_line o hl e _).mp ((o _ hl).2.1 i).2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma grad_unique (o : Marked A T p) (hl : l ∈ T) (hj : j ∈ T)
    (e : X.atPt (p l 0) ≠ X.atPt (p l 1)) (e' : X.atPt (p j 0) ≠ X.atPt (p j 1))
    (hub : p l 1 = p j 1) (hg : X.grad p l = X.grad p j) : l = j := by
  ext x
  rw [grad_line o hl e,grad_line o hj e',hub,hg]
end Axis
end OrchardTriple.Complete
end
end
section
open Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.Complete
open OrchardRoots.Motion (P Line Marks Marked Curve value)
open OrchardRoots.Sections (Loaded Contains role role_sub role_count)
open OrchardRoots.Cascade (trace)
open Chart (Proj wt pt)
variable {A B : Finset P} {T U W : Finset Line} {p : Marks} {f : Proj}
    {n m C k M D K H N : ℕ} {l j : Line} {x y z : P} {q : Curve}
namespace Anchor
variable {x₁ y₁ z₁ x₀ z₀ y₀ a b c d d₀ d₁ β u u₀ h v w w₀ D E : ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure Chain (x y z : ℝ) : Prop where
  pos : 0 < y
  left : 64*|x| ≤ y
  right : 64*y ≤ |z|
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Chain.left_ne (h : Chain x₁ y₁ z₁) : x₁ ≠ y₁ := by
  have : x₁ < y₁ := by linarith only [h.pos,h.left,le_abs_self x₁]
  exact this.ne
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Chain.right_ne (h : Chain x₁ y₁ z₁) : z₁ ≠ 0 :=
  abs_pos.mp (lt_of_lt_of_le (by linarith only [h.pos]) h.right)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Chain.far (h : Chain x₁ y₁ z₁) : 32*y₁ ≤ |z₁-x₁| := by
  linarith only [h.pos,h.left,h.right,abs_sub_abs_le_abs_sub z₁ x₁]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure Extreme (d d₀ d₁ : ℝ) : Prop where
  left : d ≠ d₀
  right : d ≠ d₁
  near_left : |d₀-d₁| ≤ |d-d₀|
  near_right : |d₀-d₁| ≤ |d-d₁|
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Extreme.low (e : Extreme d d₀ d₁) : |d-d₀| ≤ 2*|d-d₁| := by
  linarith only [abs_sub_le d d₁ d₀,e.near_right,abs_sub_comm d₁ d₀]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Extreme.high (e : Extreme d d₀ d₁) : |d-d₁| ≤ 2*|d-d₀| := by
  linarith only [abs_sub_le d d₀ d₁,e.near_left]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma baseline (s : Chain x₀ y₁ z₀) (e : Extreme d d₀ d₁)
    (r : (z₀-x₀)*β = (z₀-y₁)*d₁-(x₀-y₁)*d₀) :
    16*|d₁-β| ≤ |d-d₁| := by
  have mag : |x₀-y₁| ≤ 2*y₁ := by
    have hy := abs_of_pos s.pos
    linarith only [abs_sub x₀ y₁,hy,s.pos,s.left]
  have eq : |z₀-x₀| * |d₁-β| = |x₀-y₁| * |d₀-d₁| := by
    rw [←abs_mul,←abs_mul]
    congr 1
    linear_combination -r
  have h := mul_le_mul mag e.near_right (abs_nonneg _) (by linarith only [s.pos])
  have lo := mul_le_mul_of_nonneg_right s.far (abs_nonneg (d₁-β))
  apply le_of_mul_le_mul_left _ s.pos
  linarith only [eq,h,lo]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma slope_control (e : Extreme d d₀ d₁) (s : 16*|d₁-β| ≤ |d-d₁|) :
    |d₀-β| ≤ 2*|d-d₀| ∧ |d-β| ≤ 3*|d-d₀| ∧ |d-d₀| ≤ 4*|d-β| := by
  have a : |d₀-β| ≤ 2*|d-d₀| := by
    linarith only [abs_sub_le d₀ d₁ β,e.near_left,e.high,s,abs_nonneg (d-d₀)]
  refine ⟨a,?_,?_⟩
  · linarith only [a,abs_sub_le d d₀ β]
  linarith only [e.low,s,abs_sub_le d β d₁,abs_sub_comm β d₁,abs_nonneg (d₁-β)]
end Anchor
end OrchardTriple.Complete
end
end
section
open Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.Complete
open OrchardRoots.Motion (P Line Marks Marked Curve value)
open OrchardRoots.Sections (Loaded Contains role role_sub role_count)
open OrchardRoots.Cascade (trace)
open Chart (Proj wt pt)
variable {A B : Finset P} {T U W : Finset Line} {p : Marks} {f : Proj}
    {n m C k M D K H N : ℕ} {l j : Line} {x y z : P} {q : Curve}
namespace Anchor
variable {x₁ y₁ z₁ x₀ z₀ y₀ a b c d d₀ d₁ β u u₀ h v w w₀ D E : ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma far_choice (l₀ : |d₀-d₁| ≤ |d-d₀|) (l₁ : |d₀-d₁| ≤ |d-d₁|) :
    d = d₀ ∧ d = d₁ ∨ Extreme d d₀ d₁ := by
  by_cases h : d = d₀
  · rw [h,sub_self,abs_zero] at l₀
    exact .inl ⟨h,h.trans (sub_eq_zero.mp (abs_nonpos_iff.mp l₀))⟩
  by_cases h' : d = d₁
  · rw [h',sub_self,abs_zero] at l₁
    exact .inl ⟨h'.trans (sub_eq_zero.mp (abs_nonpos_iff.mp l₁)).symm,h'⟩
  exact .inr ⟨h,h',l₀,l₁⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma cyclic (d d₀ d₁ : ℝ) :
    d = d₀ ∧ d = d₁ ∨ Extreme d d₀ d₁ ∨ Extreme d₀ d₁ d ∨ Extreme d₁ d d₀ := by
  have F : |d₀-d₁| ≤ |d-d₀| ∧ |d₀-d₁| ≤ |d-d₁| ∨
      |d₁-d| ≤ |d₀-d₁| ∧ |d₁-d| ≤ |d₀-d| ∨
      |d-d₀| ≤ |d₁-d| ∧ |d-d₀| ≤ |d₁-d₀| := by
    rw [abs_sub_comm d₁ d,abs_sub_comm d₀ d,abs_sub_comm d₁ d₀]
    rcases le_total |d-d₀| |d-d₁| with h|h
    · rcases le_total |d-d₀| |d₀-d₁| with u|u
      · exact .inr (.inr ⟨h,u⟩)
      exact .inl ⟨u,u.trans h⟩
    rcases le_total |d-d₁| |d₀-d₁| with u|u
    · exact .inr (.inl ⟨u,h⟩)
    exact .inl ⟨u.trans h,u⟩
  rcases F with ⟨e,f⟩|⟨e,f⟩|⟨e,f⟩
  · exact (far_choice e f).imp_right Or.inl
  · rcases far_choice e f with ⟨h,g⟩|r
    · exact .inl ⟨g.symm,g.symm.trans h⟩
    exact .inr (.inr (.inl r))
  rcases far_choice e f with ⟨h,g⟩|r
  · exact .inl ⟨h.symm.trans g,h.symm⟩
  exact .inr (.inr (.inr r))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev Trio := Line × Line × Line
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def turn (t : Trio) : Trio := (t.2.1,t.2.2,t.1)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def choices (S : Finset Line) (g : Line → ℝ) : Finset Trio :=
  (S ×ˢ S ×ˢ S).filter fun t => Extreme (g t.1) (g t.2.1) (g t.2.2)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem star_choices (S : Finset Line) (g : Line → ℝ) (inj : Set.InjOn g ↑S) :
    S.card^3 ≤ S.card + 3*(choices S g).card := by
  let R := choices S g
  let diag := fun j : Line => (j,j,j)
  have sub : S ×ˢ S ×ˢ S ⊆ S.image diag ∪ R ∪ R.image turn ∪ R.image (turn ∘ turn) := by
    rintro ⟨i,j,k⟩ h
    simp only [mem_product] at h
    rw [mem_union,mem_union,mem_union]
    rcases cyclic (g i) (g j) (g k) with ⟨a,b⟩|a|a|a
    · have e : i = j := inj h.1 h.2.1 a
      have f : i = k := inj h.1 h.2.2 b
      exact .inl (.inl (.inl (mem_image.mpr ⟨i,h.1,Prod.ext rfl (Prod.ext e f)⟩)))
    · exact .inl (.inl (.inr (mem_filter.mpr ⟨mem_product.mpr ⟨h.1,mem_product.mpr h.2⟩,a⟩)))
    · exact .inr (mem_image.mpr ⟨(j,k,i),mem_filter.mpr
        ⟨mem_product.mpr ⟨h.2.1,mem_product.mpr ⟨h.2.2,h.1⟩⟩,a⟩,rfl⟩)
    exact .inl (.inr (mem_image.mpr ⟨(k,i,j),mem_filter.mpr
      ⟨mem_product.mpr ⟨h.2.2,mem_product.mpr ⟨h.1,h.2.1⟩⟩,a⟩,rfl⟩))
  have h := (card_le_card sub).trans (card_union_le _ _)
  rw [card_product,card_product] at h
  have h' := card_union_le (S.image diag ∪ R) (R.image turn)
  have h'' := card_union_le (S.image diag) R
  have e : S.card^3 = S.card*(S.card*S.card) := by ring
  change S.card^3 ≤ S.card + 3*R.card
  have r : (R.image turn).card ≤ R.card := card_image_le
  have r' : (R.image (turn ∘ turn)).card ≤ R.card := card_image_le
  have r'' : (S.image diag).card ≤ S.card := card_image_le
  omega
end Anchor
end OrchardTriple.Complete
end
end
section
open Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.Complete
open OrchardRoots.Motion (P Line Marks Marked Curve value)
open OrchardRoots.Sections (Loaded Contains role role_sub role_count)
open OrchardRoots.Cascade (trace)
open Chart (Proj wt pt)
variable {A B : Finset P} {T U W : Finset Line} {p : Marks} {f : Proj}
    {n m C k M D K H N : ℕ} {l j : Line} {x y z : P} {q : Curve}
namespace Anchor
variable {x₁ y₁ z₁ x₀ z₀ y₀ a b c d d₀ d₁ β u u₀ h v w w₀ D E : ℝ}
variable {X : Axis}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Runs (X : Axis) (T : Finset Line) (p : Marks) : Prop :=
  ∀ l ∈ T, Chain (X.atPt (p l 0)) (X.atPt (p l 1)) (X.atPt (p l 2))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Picks (X : Axis) (T : Finset Line) (p : Marks) (a : P × P) (l : Line) : Prop :=
  ∃ i ∈ T, ∃ j ∈ T, p i 1 = p l 1 ∧ p j 1 = p l 1 ∧ p i 0 = a.1 ∧ p j 2 = a.2 ∧
    Extreme (X.grad p l) (X.grad p i) (X.grad p j)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def target (X : Axis) (T : Finset Line) (p : Marks) (a : P × P) :=
  T.filter (Picks X T p a)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def hub (T : Finset Line) (p : Marks) (x : P) := T.filter fun l => p l 1 = x
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma hub_sum (o : Marked A T p) : ∑ x ∈ A, (hub T p x).card = T.card :=
  (card_eq_sum_card_fiberwise
    (show Set.MapsTo (fun l => p l 1) ↑T ↑A from fun _ h => role_mem o h _)).symm
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma star_grad (o : Marked A T p) (s : Runs X T p) (x : P) :
    Set.InjOn (X.grad p) ↑(hub T p x) := by
  intro i hi j hj hg
  obtain ⟨hi,e⟩ := mem_filter.mp hi
  obtain ⟨hj,f⟩ := mem_filter.mp hj
  exact Axis.grad_unique o hi hj (s _ hi).left_ne (s _ hj).left_ne (e.trans f.symm) hg
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma star_inject (o : Marked A T p) (x : P) :
    Set.InjOn (fun t : Trio => ((p t.2.1 0,p t.2.2 2),t.1))
      ↑(choices (hub T p x) (X.grad p)) := by
  rintro ⟨l,i,j⟩ h ⟨l',i',j'⟩ h' e
  simp only [choices,hub,mem_coe,mem_filter,mem_product,Prod.mk.injEq] at h h' e
  have a := h.1.2
  have b := h'.1.2
  exact Prod.ext e.2 (Prod.ext
    (role_pair o (by decide : (0 : Fin 3) ≠ 1) a.1.1 b.1.1 e.1.1 (a.1.2.trans b.1.2.symm))
    (role_pair o (by decide : (2 : Fin 3) ≠ 1) a.2.1 b.2.1 e.1.2 (a.2.2.trans b.2.2.symm)))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem star_mass (o : Marked A T p) (s : Runs X T p) (x : P) :
    (hub T p x).card^3 ≤ (hub T p x).card +
      3*(∑ a ∈ A ×ˢ A, (hub (target X T p a) p x).card) := by
  refine (star_choices _ _ (star_grad o s x)).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left 3 ?_) _)
  rw [←card_sigma]
  apply card_le_card_of_injOn
    (fun t : Trio => (⟨(p t.2.1 0,p t.2.2 2),t.1⟩ : (_ : P × P) × Line))
  · rintro ⟨l,i,j⟩ h
    simp only [choices,hub,mem_coe,mem_filter,mem_product] at h
    obtain ⟨⟨⟨hl,e⟩,⟨hi,f⟩,hj,g⟩,ex⟩ := h
    exact mem_sigma.mpr ⟨mem_product.mpr ⟨role_mem o hi _,role_mem o hj _⟩,
      mem_filter.mpr ⟨mem_filter.mpr ⟨hl,i,hi,j,hj,f.trans e.symm,g.trans e.symm,rfl,rfl,ex⟩,e⟩⟩
  exact fun t ht r hr eq => star_inject (X := X) o x ht hr
    (congrArg (fun a : (_ : P × P) × Line => (a.1,a.2)) eq)
end Anchor
end OrchardTriple.Complete
end
end
section
open Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.Complete
open OrchardRoots.Motion (P Line Marks Marked Curve value)
open OrchardRoots.Sections (Loaded Contains role role_sub role_count)
open OrchardRoots.Cascade (trace)
open Chart (Proj wt pt)
variable {A B : Finset P} {T U W : Finset Line} {p : Marks} {f : Proj}
    {n m C k M D K H N : ℕ} {l j : Line} {x y z : P} {q : Curve}
namespace Anchor
variable {x₁ y₁ z₁ x₀ z₀ y₀ a b c d d₀ d₁ β u u₀ h v w w₀ D E : ℝ}
variable {X : Axis}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma at_scale (n C m : ℕ) :
    2*C*n^2*m ≤ 8*C^3*m^3+n^3 := by
  have a : 2*C*n^2*m = (2*C*m)*n^2 := by ring
  rw [a]
  rcases le_total (2*C*m) n with h|h
  · exact le_add_left ((Nat.mul_le_mul_right _ h).trans_eq (by ring))
  exact le_add_right ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2)).trans_eq (by ring))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma moments (o : Marked A T p) (h : A.card^2 ≤ C*T.card) :
    A.card^4 ≤ 8*C^3*∑ x ∈ A, (hub T p x).card^3 := by
  have u := sum_le_sum (s := A) fun x _ => at_scale A.card C (hub T p x).card
  rw [←mul_sum,hub_sum o,sum_add_distrib,←mul_sum,sum_const,smul_eq_mul] at u
  have l := Nat.mul_le_mul_left (2*A.card^2) h
  rw [show 2*A.card^2*A.card^2 = 2*A.card^4 by ring,
    show 2*A.card^2*(C*T.card) = 2*C*A.card^2*T.card by ring] at l
  rw [show A.card*A.card^3 = A.card^4 by ring] at u
  omega
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma over_stars (o : Marked A T p) (s : Runs X T p) :
    ∑ x ∈ A, (hub T p x).card^3 ≤ T.card + 3*∑ a ∈ A ×ˢ A, (target X T p a).card := by
  refine (sum_le_sum (s := A) fun x _ => star_mass o s x).trans_eq ?_
  rw [sum_add_distrib,hub_sum o,←mul_sum,sum_comm]
  exact congrArg (fun b : ℕ => T.card + 3*b) (sum_congr rfl fun a _ =>
    hub_sum (subset_marked o (show target X T p a ⊆ T from filter_subset ..)))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma size_arith (big : 16*C^3 + 1 ≤ n) (h : n^4 ≤ 8*C^3*(n^2 + 3*(n^2*m))) :
    n^2 ≤ 48*C^3*m := by
  have pos : 0 < n := by omega
  have b : 16*C^3 ≤ n^2 := by
    exact (show 16*C^3 ≤ n by omega).trans ((sq n).symm ▸ Nat.le_mul_of_pos_left n pos)
  have t : n^2 ≤ 8*C^3+24*C^3*m := by
    apply Nat.le_of_mul_le_mul_left _ (sq_pos_of_pos pos)
    rw [show n^2*n^2=n^4 by ring]
    exact h.trans_eq (by ring)
  rw [show 48*C^3*m=2*(24*C^3*m) by ring]
  omega
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem fix (o : Marked A T p) (s : Runs X T p) (h : A.card^2 ≤ C*T.card)
    (big : 16*C^3+1 ≤ A.card) :
    ∃ a ∈ A ×ˢ A, A.card^2 ≤ 48*C^3*(target X T p a).card := by
  have hn := card_pos.mp (show 0 < A.card by omega)
  obtain ⟨a,ha,peak⟩ := exists_max_image (A ×ˢ A) (fun a => (target X T p a).card)
    (hn.product hn)
  have u := sum_le_sum (s := A ×ˢ A) fun b hb => peak b hb
  rw [sum_const,smul_eq_mul,card_product,←sq] at u
  exact ⟨a,ha,size_arith big ((moments o h).trans (Nat.mul_le_mul_left _
    ((over_stars o s).trans (Nat.add_le_add (total_cap o) (Nat.mul_le_mul_left 3 u)))))⟩
end Anchor
end OrchardTriple.Complete
end
end
section
open Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.Complete
open OrchardRoots.Motion (P Line Marks Marked Curve value)
open OrchardRoots.Sections (Loaded Contains role role_sub role_count)
open OrchardRoots.Cascade (trace)
open Chart (Proj wt pt)
variable {A B : Finset P} {T U W : Finset Line} {p : Marks} {f : Proj}
    {n m C k M D K H N : ℕ} {l j : Line} {x y z : P} {q : Curve}
namespace Anchor
variable {x₁ y₁ z₁ x₀ z₀ y₀ a b c d d₀ d₁ β u u₀ h v w w₀ D E : ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma first_size (s : Chain x₁ y₁ z₁) (t : Chain x₀ y₁ z₀)
    (h₀ : |d₀-β| ≤ 2*|d-d₀|) (h₁ : |d-β| ≤ 3*|d-d₀|)
    (ha : a = x₁*(d-β)-x₀*(d₀-β)-y₁*(d-d₀)) :
    y₁*|d-d₀| ≤ 2*|a| ∧ |a| ≤ 2*y₁*|d-d₀| := by
  have u := mul_le_mul s.left h₁ (abs_nonneg _) s.pos.le
  have v := mul_le_mul t.left h₀ (abs_nonneg _) s.pos.le
  have nz := mul_nonneg s.pos.le (abs_nonneg (d-d₀))
  let err := x₁*(d-β)-x₀*(d₀-β)
  have small : 2*|err| ≤ y₁*|d-d₀| := by
    have e : |err| ≤ |x₁| * |d-β| + |x₀| * |d₀-β| := by
      rw [←abs_mul,←abs_mul]
      exact abs_sub _ _
    linarith only [e,u,v,nz]
  have eq : |y₁*(d-d₀)| = y₁*|d-d₀| := by rw [abs_mul,abs_of_pos s.pos]
  change a = err - y₁*(d-d₀) at ha
  rw [ha]
  constructor
  · linarith only [eq,small,abs_sub_abs_le_abs_sub (y₁*(d-d₀)) err,
      abs_sub_comm (y₁*(d-d₀)) err]
  linarith only [eq,small,nz,abs_sub err (y₁*(d-d₀))]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma last_size (s : Chain x₁ y₁ z₁)
    (h₁ : |d-β| ≤ 3*|d-d₀|) (h₂ : |d-d₀| ≤ 4*|d-β|)
    (ha : |a| ≤ 2*y₁*|d-d₀|) (hc : z₁*c = z₁*(d-β)+(a-x₁*(d-β))) :
    |d-d₀| ≤ 8*|c| ∧ |c| ≤ 4*|d-d₀| := by
  have u := mul_le_mul s.left h₁ (abs_nonneg _) s.pos.le
  have v := mul_le_mul_of_nonneg_right s.right (abs_nonneg (d-d₀))
  have nz := mul_nonneg s.pos.le (abs_nonneg (d-d₀))
  let err := a-x₁*(d-β)
  have small : 8*|err| ≤ |z₁| * |d-d₀| := by
    have e : |err| ≤ |a| + |x₁| * |d-β| := by rw [←abs_mul];exact abs_sub _ _
    linarith only [e,u,v,nz,ha]
  have hh : |z₁| * |c| ≤ |z₁| * |d-β|+|err| := by
    rw [←abs_mul,←abs_mul,hc]
    exact abs_add_le _ _
  have lo : |z₁| * |d-β| ≤ |z₁| * |c| + |err| := by
    rw [←abs_mul,←abs_mul,show z₁*(d-β) = z₁*c - err by unfold err;linear_combination -hc]
    exact abs_sub _ _
  have pos := abs_pos.mpr s.right_ne
  constructor <;> apply le_of_mul_le_mul_left _ pos
  · linarith only [lo,small,mul_le_mul_of_nonneg_left h₂ pos.le]
  linarith only [hh,small,mul_le_mul_of_nonneg_left h₁ pos.le,abs_nonneg err]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Product (a b c : ℝ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c ∧ a ≤ 16*(b*c) ∧ b*c ≤ 16*a
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem product (s : Chain x₁ y₁ z₁) (t : Chain x₀ y₁ z₀)
    (e : Extreme d d₀ d₁)
    (r : (z₀-x₀)*β = (z₀-y₁)*d₁-(x₀-y₁)*d₀)
    (ha : a = (x₁-y₁)*d - (x₀-y₁)*d₀ - (x₁-x₀)*β)
    (hc : z₁*c = a+(z₁-x₁)*(d-β)) :
    Product |a| y₁ |c| := by
  obtain ⟨p,q,o⟩ := slope_control e (baseline t e r)
  obtain ⟨a₁,a₂⟩ := first_size (a := a) s t p q (by rw [ha]; ring)
  obtain ⟨c₁,c₂⟩ := last_size (c := c) s q o a₂ (by rw [hc]; ring)
  have dpos := abs_pos.mpr (sub_ne_zero.mpr e.left)
  have h := mul_pos s.pos dpos
  refine ⟨by linarith only [a₁,h],s.pos,by linarith only [c₁,dpos],?_,?_⟩
  · linarith only [a₂,mul_le_mul_of_nonneg_left c₁ s.pos.le]
  linarith only [a₁,h,mul_le_mul_of_nonneg_left c₂ s.pos.le]
end Anchor
end OrchardTriple.Complete
end
end
section
open Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.Complete
open OrchardRoots.Motion (P Line Marks Marked Curve value)
open OrchardRoots.Sections (Loaded Contains role role_sub role_count)
open OrchardRoots.Cascade (trace)
open Chart (Proj wt pt)
variable {A B : Finset P} {T U W : Finset Line} {p : Marks} {f : Proj}
    {n m C k M D K H N : ℕ} {l j : Line} {x y z : P} {q : Curve}
namespace Anchor
variable {x₁ y₁ z₁ x₀ z₀ y₀ a b c d d₀ d₁ β u u₀ h v w w₀ D E : ℝ}
variable {X : Axis} {r : P × P}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def base (X : Axis) (r : P × P) : ℝ :=
  (r.2.2-r.1.2)/(X.atPt r.2-X.atPt r.1)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def offset (X : Axis) (r : P × P) (x : P) : ℝ :=
  x.2-r.1.2-(X.atPt x-X.atPt r.1)*base X r
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def divoffset (X : Axis) (r : P × P) (x : P) : ℝ :=
  offset X r x/X.atPt x
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma receives (o : Marked A T p) (s : Runs X T p) (hl : l ∈ target X T p r) :
    Product |offset X r (p l 0)| (X.atPt (p l 1)) |divoffset X r (p l 2)| := by
  obtain ⟨hl,i,hi,j,hj,e,f,h₀,h₁,ex⟩ := mem_filter.mp hl
  have a := Axis.heights o hl (s _ hl).left_ne 0
  have b := Axis.heights o hl (s _ hl).left_ne 2
  have m := Axis.heights o hi (s _ hi).left_ne 0
  have n := Axis.heights o hj (s _ hj).left_ne 2
  have ai := (s _ hi).left
  have cj := (s _ hj).right
  rw [e,h₀] at m ai
  rw [f,h₁] at n cj
  have ref : Chain (X.atPt r.1) (X.atPt (p l 1)) (X.atPt r.2) :=
    ⟨(s _ hl).pos,ai,cj⟩
  have sep := abs_pos.mp ((show 0 < 32*X.atPt (p l 1) by
    linarith only [ref.pos]).trans_le ref.far)
  apply product (β := base X r) (s _ hl) ref ex
  · rw [base,mul_div_cancel₀ _ sep]
    linear_combination n-m
  · rw [offset]
    linear_combination a-m
  rw [divoffset,mul_div_cancel₀ _ (s _ hl).right_ne,offset,offset]
  linear_combination b-a
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Separate (T : Finset Line) (p : Marks) : Prop :=
  ∀ l ∈ T, ∀ j ∈ T, ∀ a b : Fin 3, a ≠ b → p l a ≠ p j b
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Separate.sub (h : Separate T p) (e : U ⊆ T) : Separate U p :=
  fun _ hi _ hj => h _ (e hi) _ (e hj)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Separate.outside (h : Separate T p) (hl : l ∈ T) {i j : Fin 3} (ij : i ≠ j) :
    p l i ∉ role T p j := by
  intro hx
  obtain ⟨u,hu,eu⟩ := mem_image.mp hx
  exact h _ hl _ hu i j ij eu.symm
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def label (X : Axis) (T : Finset Line) (p : Marks) (r : P × P) (x : P) : ℝ :=
  if x ∈ role T p 0 then |offset X r x| else
  if x ∈ role T p 1 then X.atPt x else |divoffset X r x|
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma labels (o : Marked A T p) (s : Runs X T p) (dis : Separate T p)
    (hl : l ∈ target X T p r) :
    Product (label X T p r (p l 0)) (label X T p r (p l 1)) (label X T p r (p l 2)) ∧
      label X T p r (p l 1) = X.atPt (p l 1) := by
  have a := (mem_filter.mp hl).1
  have e (i : Fin 3) : p l i ∈ role T p i := mem_image_of_mem _ a
  simp only [label,if_pos (e 0),if_neg (dis.outside a (by decide : (1 : Fin 3) ≠ 0)),
    if_pos (e 1),if_neg (dis.outside a (by decide : (2 : Fin 3) ≠ 0)),
    if_neg (dis.outside a (by decide : (2 : Fin 3) ≠ 1))]
  exact ⟨receives o s hl,trivial⟩
end Anchor
end OrchardTriple.Complete
end
end
section
open Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.Complete
open OrchardRoots.Motion (P Line Marks Marked Curve value)
open OrchardRoots.Sections (Loaded Contains role role_sub role_count)
open OrchardRoots.Cascade (trace)
open Chart (Proj wt pt)
variable {A B : Finset P} {T U W : Finset Line} {p : Marks} {f : Proj}
    {n m C k M D K H N : ℕ} {l j : Line} {x y z : P} {q : Curve}
namespace Anchor
variable {x₁ y₁ z₁ x₀ z₀ y₀ a b c d d₀ d₁ β u u₀ h v w w₀ D E : ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def code (v : ℝ) : ℤ := ⌊Real.log v / Real.log 2⌋
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def scale (i : ℤ) := Real.exp (i * Real.log 2)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma floor_bounds (v : ℝ) :
    code v * Real.log 2 ≤ Real.log v ∧ Real.log v < (code v + 1) * Real.log 2 := by
  have t := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  exact ⟨(le_div_iff₀ t).mp (Int.floor_le _),(div_lt_iff₀ t).mp (Int.lt_floor_add_one _)⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma bin_range (hv : 0 < v) : scale (code v) ≤ v ∧ v < 2*scale (code v) := by
  obtain ⟨l,u⟩ := floor_bounds v
  have a := Real.exp_le_exp.mpr l
  have b := Real.exp_lt_exp.mpr u
  rw [Real.exp_log hv] at a
  rw [Real.exp_log hv,add_mul,one_mul,Real.exp_add,Real.exp_log (by norm_num : (0 : ℝ) < 2),
    mul_comm] at b
  exact ⟨a,b⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma log16 : Real.log 16 = 4*Real.log 2 := by
  rw [show (16 : ℝ) = (2 : ℝ)^4 by norm_num,Real.log_pow]
  norm_num
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem carry (h : Product a b c) : code a-code b-code c ∈ Icc (-6 : ℤ) 6 := by
  obtain ⟨ha,hb,hc,ab,bc⟩ := h
  have l₂ := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  have l := Real.log_le_log ha ab
  have r := Real.log_le_log (mul_pos hb hc) bc
  rw [Real.log_mul (by norm_num : (16 : ℝ) ≠ 0) (mul_pos hb hc).ne',
    Real.log_mul hb.ne' hc.ne',log16] at l
  rw [Real.log_mul hb.ne' hc.ne',Real.log_mul (by norm_num : (16 : ℝ) ≠ 0) ha.ne',log16] at r
  obtain ⟨al,au⟩ := floor_bounds a
  obtain ⟨bl,bu⟩ := floor_bounds b
  obtain ⟨cl,cu⟩ := floor_bounds c
  have dn : (-6 : ℝ) ≤ (code a : ℝ)-code b-code c := by
    apply le_of_mul_le_mul_right _ l₂
    linarith only [r,au,bl,cl,l₂]
  have up : (code a : ℝ)-code b-code c ≤ 6 := by
    apply le_of_mul_le_mul_right _ l₂
    linarith only [l,al,bu,cu]
  exact mem_Icc.mpr ⟨by exact_mod_cast dn,by exact_mod_cast up⟩
end Anchor
end OrchardTriple.Complete
end
end
section
open Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.Complete
open OrchardRoots.Motion (P Line Marks Marked Curve value)
open OrchardRoots.Sections (Loaded Contains role role_sub role_count)
open OrchardRoots.Cascade (trace)
open Chart (Proj wt pt)
variable {A B : Finset P} {T U W : Finset Line} {p : Marks} {f : Proj}
    {n m C k M D K H N : ℕ} {l j : Line} {x y z : P} {q : Curve}
namespace Anchor
variable {x₁ y₁ z₁ x₀ z₀ y₀ a b c d d₀ d₁ β u u₀ h v w w₀ D E : ℝ}
variable {s : ℝ} {X : Axis}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma near_zero (hs : 0 < s) (e : 32*|u| ≤ s) :
    s+u ≠ 0 ∧ |u/(s+u)| ≤ 1/8 := by
  have l : 0 < s+u := by linarith only [neg_le_abs u,hs,e]
  rw [abs_div,abs_of_pos l]
  refine ⟨l.ne',(div_le_iff₀ l).mpr ?_⟩
  linarith only [e,neg_le_abs u,abs_nonneg u]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma center (hs : 0 < s) (lo : s ≤ v) (hi : v < 2*s) :
    s+v ≠ 0 ∧ 1/2 ≤ v/(s+v) ∧ v/(s+v) ≤ 2/3 := by
  have l : 0 < s+v := by linarith only [hs,lo]
  rw [le_div_iff₀ l,div_le_iff₀ l]
  exact ⟨l.ne',by linarith only [lo],by linarith only [hi]⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma near_one (hs : 0 < s) (e : 64*s ≤ |w|) :
    s+w ≠ 0 ∧ |w/(s+w)-1| ≤ 1/8 := by
  have l : 63*s ≤ |s+w| := by
    have u := abs_sub_abs_le_abs_sub w (-s)
    rw [abs_neg,abs_of_pos hs,sub_neg_eq_add,add_comm w] at u
    linarith only [e,u]
  have a := (show 0 < 63*s by positivity).trans_le l
  have b := abs_pos.mp a
  refine ⟨b,?_⟩
  rw [div_sub_one b,show w-(s+w) = -s by ring,abs_div,abs_neg,abs_of_pos hs,
    div_le_iff₀ a]
  linarith only [l,hs]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem in_bin (hs : 0 < s) (run : Runs X T p)
    (band : ∀ l ∈ T, s ≤ X.atPt (p l 1) ∧ X.atPt (p l 1) < 2*s) :
    Wide (1/16) T p := by
  apply one_lens hs (by norm_num) X
  intro l hl
  dsimp only
  have r := run _ hl
  obtain ⟨lo,hi⟩ := band _ hl
  obtain ⟨x,a⟩ := near_zero (u := X.atPt (p l 0)) hs (by linarith only [hi,r.left])
  obtain ⟨y,b,c⟩ := center hs lo hi
  obtain ⟨z,d⟩ := near_one (w := X.atPt (p l 2)) hs (by linarith only [lo,r.right])
  obtain ⟨d₀,d₁⟩ := abs_le.mp d
  exact ⟨⟨x,a.trans (by norm_num)⟩,⟨y,abs_le.mpr ⟨by linarith only [b],by linarith only [c]⟩⟩,
    ⟨z,abs_le.mpr ⟨by linarith only [d₀],by linarith only [d₁]⟩⟩,
    by linarith only [(abs_le.mp a).2,b],by linarith only [c,d₀]⟩
end Anchor
end OrchardTriple.Complete
end
end
section
open Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.Complete
open OrchardRoots.Motion (P Line Marks Marked Curve value)
open OrchardRoots.Sections (Loaded Contains role role_sub role_count)
open OrchardRoots.Cascade (trace)
open Chart (Proj wt pt)
variable {A B : Finset P} {T U W : Finset Line} {p : Marks} {f : Proj}
    {n m C k M D K H N : ℕ} {l j : Line} {x y z : P} {q : Curve}
namespace Anchor
variable {x₁ y₁ z₁ x₀ z₀ y₀ a b c d d₀ d₁ β u u₀ h v w w₀ D E : ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Chains (T : Finset Line) (p : Marks) : Prop := Separate T p ∧ ∃ X, Runs X T p
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem encode {X : Axis} {r : P × P} (o : Marked A T p) (s : Runs X T p)
    (dis : Separate T p) (hn : (target X T p r).Nonempty) :
    ∃ U ⊆ target X T p r, (target X T p r).card ≤ 13*U.card ∧ Bin.Coded (1/16) U p := by
  let g : P → ℤ := code ∘ label X T p r
  let f := fun j : Line => g (p j 0)-g (p j 1)-g (p j 2)
  have ht : ∀ j ∈ target X T p r, f j ∈ Icc (-6 : ℤ) 6 :=
    fun _ hj => carry (labels o s dis hj).1
  obtain ⟨U,sub,num,d,eq⟩ := pigeon f hn ht
  rw [show (Icc (-6 : ℤ) 6).card = 13 by decide] at num
  refine ⟨U,sub,num,g,d,?_,?_⟩
  · intro l hl
    have e : g (p l 0)-g (p l 1)-g (p l 2)=d := eq _ hl
    omega
  intro v
  apply in_bin (X := X) (s := scale (v 1)) (Real.exp_pos _)
  · intro l h
    exact s _ (mem_filter.mp (sub (mem_filter.mp h).1)).1
  intro l h
  obtain ⟨hl,e⟩ := mem_filter.mp h
  obtain ⟨a,b⟩ := labels o s dis (sub hl)
  have id : code (label X T p r (p l 1)) = v 1 := congrFun e 1
  have bounds := bin_range a.2.1
  rw [id,b] at bounds
  exact bounds
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem chains (kp : 0 < k) : Uniform Chains k := by
  apply restrict_rows (Bin.coded kp (by norm_num : (0 : ℝ) < 1/16))
  intro C cp
  refine ⟨48*C^3*13,16*C^3+1,by positivity,?_⟩
  intro A T p big _ o h hc
  obtain ⟨dis,X,s⟩ := hc
  obtain ⟨r,_,mass⟩ := fix o s h big
  obtain ⟨U,us,num,hU⟩ := encode o s dis (density_ne (by omega) mass)
  exact ⟨U,p,subset_marked o (us.trans (filter_subset ..)),propagate mass num,hU⟩
end Anchor
end OrchardTriple.Complete
end
end
section
open Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.Complete
open OrchardRoots.Motion (P Line Marks Marked Curve value)
open OrchardRoots.Sections (Loaded Contains role role_sub role_count)
open OrchardRoots.Cascade (trace)
open Chart (Proj wt pt)
variable {A B : Finset P} {T U W : Finset Line} {p : Marks} {f : Proj}
    {n m C k M D K H N : ℕ} {l j : Line} {x y z : P} {q : Curve}
namespace Cut
open Anchor (Separate Chain Chains)
variable {X : Axis} {s a b c r t u v w : ℝ} {i j' : Fin 3}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def star (T : Finset Line) (p : Marks) (i : Fin 3) (x : P) :=
  T.filter fun l => p l i = x
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def mates (T : Finset Line) (p : Marks) (i : Fin 3) : Finset ((_ : Line) × Line) :=
  T.sigma (fun l => star T p i (p l i))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma mate_count (o : Marked A T p) (i : Fin 3) :
    T.card^2 ≤ A.card*(mates T p i).card := by
  have into : Set.MapsTo (fun l => p l i) ↑T ↑A := fun _ h => role_mem o h _
  have e : (mates T p i).card = ∑ x ∈ A, (star T p i x).card^2 := by
    rw [mates,card_sigma,←sum_fiberwise_of_maps_to into]
    apply sum_congr rfl
    intro x _
    change ∑ l ∈ star T p i x, (star T p i (p l i)).card = _
    rw [sum_congr (s₂ := star T p i x) (g := fun _ => (star T p i x).card) rfl
      (fun _ hl => by rw [(mem_filter.mp hl).2]),sum_const,smul_eq_mul,sq]
  rw [e,card_eq_sum_card_fiberwise into]
  simpa [star] using sum_mul_sq_le_sq_mul_sq (R := ℕ) A 1 (fun x => (star T p i x).card)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma mate_mass (o : Marked A T p) (h : A.card^2 ≤ C*T.card) (i : Fin 3)
    (big : 0 < A.card) : A.card^2*A.card ≤ C^2*(mates T p i).card := by
  apply Nat.le_of_mul_le_mul_left _ big
  rw [show A.card*(A.card^2*A.card) = (A.card^2)^2 by ring]
  have t := Nat.pow_le_pow_left h 2
  rw [mul_pow] at t
  exact t.trans ((Nat.mul_le_mul_left _ (mate_count o i)).trans_eq (by ring))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem common (o : Marked A T p) (h : A.card^2 ≤ C*T.card) (big : 0 < A.card)
    (ij : i ≠ j') :
    ∃ U ⊆ T, A.card^2 ≤ C^2*U.card ∧ ∃ y : P,
      ∀ l ∈ U, ∃ j ∈ T, p j i = p l i ∧ p j j' = y := by
  have h0 := mate_mass o h i big
  have ne := card_pos.mp (Nat.pos_of_mul_pos_left
    ((mul_pos (sq_pos_of_pos big) big).trans_le h0))
  have into : ∀ t ∈ mates T p i, p t.2 j' ∈ A :=
    fun _ ht => role_mem o (mem_filter.mp (mem_sigma.mp ht).2).1 _
  obtain ⟨R,sub,size,y,hy⟩ := pigeon (fun t => p t.2 j') ne into
  have cut (t) (h : t ∈ R) : t.1 ∈ T ∧ t.2 ∈ T ∧ p t.2 i = p t.1 i := by
    obtain ⟨e,f⟩ := mem_sigma.mp (sub h)
    exact ⟨e,mem_filter.mp f⟩
  have inj : Set.InjOn (fun t : (_ : Line) × Line => t.1) ↑R := by
    intro t ht r hr eq
    have a := cut _ ht
    have b := cut _ hr
    have e : t.2 = r.2 := role_pair o ij a.2.1 b.2.1
      (a.2.2.trans ((congrArg (fun j => p j i) eq).trans b.2.2.symm)) ((hy t ht).trans (hy r hr).symm)
    exact Sigma.ext eq (heq_of_eq e)
  refine ⟨R.image Sigma.fst,image_subset_iff.mpr (fun _ ht => (cut _ ht).1),?_,y,?_⟩
  · rw [card_image_of_injOn inj]
    apply Nat.le_of_mul_le_mul_right _ big
    exact h0.trans ((Nat.mul_le_mul_left _ size).trans_eq (by ring))
  intro l hl
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hl
  exact ⟨t.2,(cut _ ht).2.1,(cut _ ht).2.2,hy t ht⟩
end Cut
end OrchardTriple.Complete
end
end
section
open Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.Complete
open OrchardRoots.Motion (P Line Marks Marked Curve value)
open OrchardRoots.Sections (Loaded Contains role role_sub role_count)
open OrchardRoots.Cascade (trace)
open Chart (Proj wt pt)
variable {A B : Finset P} {T U W : Finset Line} {p : Marks} {f : Proj}
    {n m C k M D K H N : ℕ} {l j : Line} {x y z : P} {q : Curve}
namespace Cut
open Anchor (Separate Chain Chains)
variable {X : Axis} {s a b c r t u v w : ℝ} {i j' : Fin 3}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure Short (a b c : ℝ) : Prop where
  left : a ≤ 0
  pos : 0 < b
  next : b-a ≤ c-b
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Short.gap (h : Short a b c) : 0 < b-a := sub_pos.mpr (h.left.trans_lt h.pos)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def epsilon : ℝ := 1/(16*(2^40))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma eps_pos : 0 < epsilon := by unfold epsilon; positivity
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma bound (hs : 0 < s) (l : -s ≤ t) : 4*s+t ≠ 0 ∧ |t/(4*s+t)| ≤ 2 := by
  have e : 0 < 4*s+t := by linarith only [hs,l]
  rw [abs_div,abs_of_pos e,div_le_iff₀ e,abs_le]
  exact ⟨e.ne',by linarith only [hs,l],by linarith only [hs,l]⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma increase (hs : 0 < s) (l : -s ≤ a) (u : a ≤ b) :
    a/(4*s+a) ≤ b/(4*s+b) := by
  rw [div_le_div_iff₀ (by linarith only [hs,l] : 0 < 4*s+a)
    (by linarith only [hs,l,u] : 0 < 4*s+b)]
  linarith only [mul_le_mul_of_nonneg_left u hs.le]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma span (hs : 0 < s) (l : -s ≤ a) (u : b ≤ 2*s) (h : s ≤ 2^40*(b-a)) :
    epsilon ≤ b/(4*s+b)-a/(4*s+a) := by
  have o : a ≤ b := by linarith only [hs,h]
  have a₀ : 0 < 4*s+a := by linarith only [l,hs]
  have b₀ : 0 < 4*s+b := by linarith only [a₀,o]
  have m := mul_le_mul (show 4*s+b ≤ 6*s by linarith only [u])
    (show 4*s+a ≤ 6*s by linarith only [u,o]) a₀.le (show 0 ≤ 6*s by positivity)
  rw [epsilon,div_sub_div _ _ b₀.ne' a₀.ne',div_le_div_iff₀ (by positivity) (mul_pos b₀ a₀)]
  linarith only [m,mul_le_mul_of_nonneg_left h hs.le,sq_nonneg s]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem bounded (h : ∀ l ∈ T, Short (X.atPt (p l 0)) (X.atPt (p l 1)) (X.atPt (p l 2)))
    (hs : 0 < s)
    (e : ∀ l ∈ T, X.atPt (p l 1)-X.atPt (p l 0) ≤ s ∧
      s ≤ 2^40*(X.atPt (p l 1)-X.atPt (p l 0))) :
    Wide epsilon T p := by
  apply one_lens (show 0 < 4*s by positivity) eps_pos.le X
  intro l hl
  dsimp only
  generalize hx : X.atPt (p l 0) = a
  generalize hy : X.atPt (p l 1) = b
  generalize hz : X.atPt (p l 2) = c
  have w := h l hl
  have t := e l hl
  rw [hx,hy,hz] at w
  rw [hx,hy] at t
  obtain ⟨small,large⟩ := t
  have lo : -s ≤ a := by linarith only [w.pos,small]
  have mid : -s ≤ b := by linarith only [hs,w.pos]
  have hi : b ≤ s := by linarith only [w.left,small]
  refine ⟨bound hs lo,bound hs mid,bound hs (by linarith only [w.next,w.gap,mid]),
    span hs lo (by linarith only [hi,hs]) large,?_⟩
  have h₀ := span (b := b+(b-a)) hs mid (by linarith only [small,hi])
    (by linarith only [large])
  exact h₀.trans (sub_le_sub (increase hs (by linarith only [w.gap,mid] :
    -s ≤ b+(b-a)) (by linarith only [w.next] : b+(b-a) ≤ c)) le_rfl)
end Cut
end OrchardTriple.Complete
end
end
section
open Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.Complete
open OrchardRoots.Motion (P Line Marks Marked Curve value)
open OrchardRoots.Sections (Loaded Contains role role_sub role_count)
open OrchardRoots.Cascade (trace)
open Chart (Proj wt pt)
variable {A B : Finset P} {T U W : Finset Line} {p : Marks} {f : Proj}
    {n m C k M D K H N : ℕ} {l j : Line} {x y z : P} {q : Curve}
namespace Cut
open Anchor (Separate Chain Chains)
variable {X : Axis} {s a b c r t u v w : ℝ} {i j' : Fin 3}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def gap (X : Axis) (p : Marks) (l : Line) := X.atPt (p l 1)-X.atPt (p l 0)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Near (s t : ℝ) := s ≤ 128*|t| ∧ |t| ≤ 64*s
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev Pair := Fin 3 × Fin 3
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Witness (X : Axis) (p : Marks) (l : Line) (r : Pair) : Prop :=
  r.1 ≠ r.2 ∧ Near (gap X p l) (X.atPt (p l r.1)) ∧ Near (gap X p l) (X.atPt (p l r.2))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Aligned (X : Axis) (p : Marks) (l : Line) :=
  Short (X.atPt (p l 0)) (X.atPt (p l 1)) (X.atPt (p l 2))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Local (T : Finset Line) (p : Marks) : Prop :=
  ∃ X, ∀ l ∈ T, Aligned X p l ∧ ∃ r, Witness X p l r
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma exchange (h : Near a u) (e : Near b u) (f : Near b v) :
    a ≤ 2^20*|v| ∧ 2^20*|v| ≤ 2^40*a := by
  exact ⟨by linarith only [h.1,e.2,f.1],by linarith only [h.2,e.1,f.2,abs_nonneg u]⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma shared {r : Pair} (o : Marked A T p) (h : A.card^2 ≤ C*T.card) (big : 0 < A.card)
    (cut : ∀ l ∈ T, Aligned X p l) (test : ∀ l ∈ T, Witness X p l r) :
    ∃ U ⊆ T, A.card^2 ≤ C^2*U.card ∧ Wide epsilon U p := by
  obtain ⟨m,hm⟩ := density_ne big h
  obtain ⟨U,sub,count,y,hy⟩ := common o h big (test m hm).1
  have b : ∀ l ∈ U, gap X p l ≤ 2^20*|X.atPt y| ∧ 2^20*|X.atPt y| ≤ 2^40*gap X p l := by
    intro l hl
    obtain ⟨j,hj,eq,ey⟩ := hy _ hl
    obtain ⟨_,e,f⟩ := test j hj
    rw [eq] at e
    rw [ey] at f
    exact exchange (test _ (sub hl)).2.1 e f
  obtain ⟨l,hl⟩ := density_ne big count
  have pos := (Short.gap (cut _ (sub hl))).trans_le (b _ hl).1
  exact ⟨U,sub,count,bounded (fun _ u => cut _ (sub u)) pos b⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem local_case (kp : 0 < k) : Uniform Local k := by
  apply restrict_rows (wide kp eps_pos)
  intro C cp
  refine ⟨(C*9)^2,1,by positivity,?_⟩
  intro A T p big _ o h val
  obtain ⟨X,u⟩ := val
  choose! g hg using (fun l hl => (u l hl).2)
  obtain ⟨V,sub,num,r,e⟩ := pigeon g (density_ne big h) (V := univ) (fun _ _ => mem_univ _)
  rw [show (univ : Finset Pair).card = 9 by decide] at num
  have w : ∀ l ∈ V, Witness X p l r := fun l hl => (e l hl) ▸ hg l (sub hl)
  obtain ⟨U,v,size,ok⟩ := shared (subset_marked o sub) (propagate h num) big
    (fun _ a => (u _ (sub a)).1) w
  exact ⟨U,p,subset_marked o (v.trans sub),size,ok⟩
end Cut
end OrchardTriple.Complete
end
end
section
open Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.Complete
open OrchardRoots.Motion (P Line Marks Marked Curve value)
open OrchardRoots.Sections (Loaded Contains role role_sub role_count)
open OrchardRoots.Cascade (trace)
open Chart (Proj wt pt)
variable {A B : Finset P} {T U W : Finset Line} {p : Marks} {f : Proj}
    {n m C k M D K H N : ℕ} {l j : Line} {x y z : P} {q : Curve}
namespace Cut
open Anchor (Separate Chain Chains)
variable {X : Axis} {s a b c r t u v w : ℝ} {i j' : Fin 3}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma split_short (h : Short a b c) :
    Chain a b c ∨ Chain (-b) (-a) (-c) ∨
      (Near (b-a) a ∧ Near (b-a) b) ∨
      (Near (b-a) a ∧ Near (b-a) c) ∨
      (Near (b-a) b ∧ Near (b-a) c) := by
  have z : 0 < c := by linarith only [h.pos,h.next,h.gap]
  have low := h.left
  have mid := h.pos
  have top := h.next
  have e := abs_of_nonpos low
  have f := abs_of_pos mid
  have g := abs_of_pos z
  rcases le_total (-a) b with u|u
  · have n : Near (b-a) b := by
      rw [Near,f]
      constructor <;> linarith only [u,mid,low]
    by_cases j : 64*(-a) ≤ b
    · by_cases t : 64*b ≤ c
      · exact .inl ⟨mid,by rw [e];exact j,by rw [g];exact t⟩
      refine .inr (.inr (.inr (.inr ⟨n,?_⟩)))
      rw [Near,g]
      constructor <;> linarith only [low,top,t,mid]
    refine .inr (.inr (.inl ⟨?_,n⟩))
    rw [Near,e]
    constructor <;> linarith only [low,j,mid]
  have n : Near (b-a) a := by
    rw [Near,e]
    constructor <;> linarith only [u,mid,low]
  by_cases j : 64*b ≤ -a
  · by_cases t : 64*(-a) ≤ c
    · exact .inr (.inl ⟨mid.trans_le u,by rw [abs_neg,f];exact j,by rw [abs_neg,g];exact t⟩)
    refine .inr (.inr (.inr (.inl ⟨n,?_⟩)))
    rw [Near,g]
    constructor <;> linarith only [low,top,t,mid]
  refine .inr (.inr (.inl ⟨n,?_⟩))
  rw [Near,f]
  constructor <;> linarith only [low,j,mid]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Direct (X : Axis) (p : Marks) (l : Line) :=
  Chain (X.atPt (p l 0)) (X.atPt (p l 1)) (X.atPt (p l 2))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Reverse (X : Axis) (p : Marks) (l : Line) :=
  Chain (-X.atPt (p l 1)) (-X.atPt (p l 0)) (-X.atPt (p l 2))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma cases_of_aligned (h : Aligned X p l) :
    (Direct X p l ∨ Reverse X p l) ∨ ∃ r, Witness X p l r := by
  rcases split_short h with a|a|a|a|a
  · exact .inl (.inl a)
  · exact .inl (.inr a)
  · exact .inr ⟨(0,1),by decide,a⟩
  · exact .inr ⟨(0,2),by decide,a⟩
  exact .inr ⟨(1,2),by decide,a⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma permute (d : Separate T p) (e : Fin 3 ≃ Fin 3) :
    Separate T (fun l => p l ∘ e) :=
  fun _ a _ b _ _ ne => d _ a _ b _ _ (e.injective.ne ne)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Split (T : Finset Line) (p : Marks) : Prop :=
  Separate T p ∧ ∃ X, ∀ l ∈ T, Aligned X p l
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem split_case (kp : 0 < k) : Uniform Split k := by
  apply restrict_rows (combine (Anchor.chains kp) (local_case kp))
  intro C cp
  refine ⟨2*(2*C),0,by positivity,?_⟩
  intro A T p _ _ o mass val
  obtain ⟨dis,X,h⟩ := val
  rcases two (P := fun l => Direct X p l ∨ Reverse X p l) (Q := fun l => ∃ r, Witness X p l r)
    mass (fun l e => cases_of_aligned (h _ e)) with ⟨V,v,num,q⟩|⟨V,v,num,q⟩
  · rcases two (P := Direct X p) (Q := Reverse X p) num q with ⟨U,u,size,test⟩|⟨U,u,size,test⟩
    · exact ⟨U,p,subset_marked o (u.trans v),size,.inl ⟨dis.sub (u.trans v),X,test⟩⟩
    let e := Equiv.swap (0 : Fin 3) 1
    refine ⟨U,_,change_order p e (subset_marked o (u.trans v)),size,
      .inl ⟨permute (dis.sub (u.trans v)) e,X.reflect,?_⟩⟩
    intro l hl
    simp only [Function.comp_apply,Axis.reflect_at,show e 0 = 1 by decide,
      show e 1 = 0 by decide,show e 2 = 2 by decide]
    exact test _ hl
  exact ⟨V,p,subset_marked o v,num.trans (Nat.mul_le_mul_right _ (by omega)),
    .inr ⟨X,fun l e => ⟨h _ (v e),q l e⟩⟩⟩
end Cut
end OrchardTriple.Complete
end
end
section
open Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.Complete
open OrchardRoots.Motion (P Line Marks Marked Curve value)
open OrchardRoots.Sections (Loaded Contains role role_sub role_count)
open OrchardRoots.Cascade (trace)
open Chart (Proj wt pt)
variable {A B : Finset P} {T U W : Finset Line} {p : Marks} {f : Proj}
    {n m C k M D K H N : ℕ} {l j : Line} {x y z : P} {q : Curve}
namespace Cut
open Anchor (Separate Chain Chains)
variable {X : Axis} {s a b c r t u v w : ℝ} {i j' : Fin 3}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Ordered (X : Axis) (T : Finset Line) (p : Marks) : Prop :=
  ∀ l ∈ T, ∀ j ∈ T, ∀ i r : Fin 3, i < r → X.atPt (p l i) < X.atPt (p j r)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Ordered.sub (h : Ordered X T p) (s : U ⊆ T) : Ordered X U p :=
  fun _ a _ b => h _ (s a) _ (s b)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Ordered.sep (h : Ordered X T p) : Separate T p := by
  intro l hl j hj i r ne eq
  rcases lt_or_gt_of_ne ne with e|e
  · exact (h _ hl _ hj _ _ e).ne (congrArg X.atPt eq)
  exact (h _ hj _ hl _ _ e).ne (congrArg X.atPt eq.symm)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Smaller (X : Axis) (p : Marks) (l : Line) :=
  X.atPt (p l 1)-X.atPt (p l 0) ≤ X.atPt (p l 2)-X.atPt (p l 1)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def rev : Equiv.Perm (Fin 3) := Equiv.swap 0 2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma reflect (h : Ordered X T p) : Ordered X.reflect T (fun l => p l ∘ rev) := by
  intro l hl j hj i r u
  have flip : ∀ i r : Fin 3, i < r → rev r < rev i := by decide
  rw [Axis.reflect_at,Axis.reflect_at]
  exact neg_lt_neg (h _ hj _ hl _ _ (flip i r u))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma orient (X : Axis) (p : Marks) (l : Line) :
    Smaller X p l ∨ Smaller X.reflect (fun l => p l ∘ rev) l := by
  simp only [Smaller,Function.comp_apply,Axis.reflect_at,show rev 0 = 2 by decide,
    show rev 1 = 1 by decide,show rev 2 = 0 by decide]
  exact or_iff_not_imp_left.mpr fun e => by linarith only [e]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma make_cut (h : Ordered X T p) (hn : T.Nonempty) (w : ∀ l ∈ T, Smaller X p l) :
    Split T p := by
  obtain ⟨j,hj,e⟩ := exists_max_image T (fun l => X.atPt (p l 0)) hn
  refine ⟨h.sep,X.shift (X.atPt (p j 0)),?_⟩
  intro l hl
  have u := w _ hl
  unfold Smaller at u
  rw [Aligned,Axis.shift_at,Axis.shift_at,Axis.shift_at]
  exact ⟨sub_nonpos.mpr (e l hl),sub_pos.mpr (h _ hj _ hl _ _ (by decide)),
    by linarith only [u]⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem ordered_case (kp : 0 < k) :
    Uniform (fun T p => ∃ X, Ordered X T p) k := by
  apply restrict_rows (split_case kp)
  intro C cp
  refine ⟨2*C,1,by positivity,?_⟩
  intro A T p big _ o h val
  obtain ⟨X,ord⟩ := val
  rcases two (P := Smaller X p) (Q := Smaller X.reflect (fun l => p l ∘ rev)) h
    (fun l _ => orient X p l) with ⟨U,u,size,w⟩|⟨U,u,size,w⟩
  · exact ⟨U,p,subset_marked o u,size,make_cut (ord.sub u) (density_ne big size) w⟩
  exact ⟨U,_,change_order p rev (subset_marked o u),size,
    make_cut (reflect (ord.sub u)) (density_ne big size) w⟩
end Cut
end OrchardTriple.Complete
end
end
section
open Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.Complete
open OrchardRoots.Motion (P Line Marks Marked Curve value)
open OrchardRoots.Sections (Loaded Contains role role_sub role_count)
open OrchardRoots.Cascade (trace)
open Chart (Proj wt pt)
variable {A B : Finset P} {T U W : Finset Line} {p : Marks} {f : Proj}
    {n m C k M D K H N : ℕ} {l j : Line} {x y z : P} {q : Curve}
namespace Cut
open Anchor (Separate Chain Chains)
variable {X : Axis} {s a b c r t u v w : ℝ} {i j' : Fin 3}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def rank (X : Axis) (A : Finset P) (x : P) :=
  (A.filter fun y => X.atPt y < X.atPt x).card
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma le_rank (X : Axis) (A : Finset P) (x : P) : rank X A x ≤ A.card :=
  card_filter_le ..
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma rank_mono (e : X.atPt x ≤ X.atPt y) : rank X A x ≤ rank X A y :=
  card_le_card (fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.trans_le e⟩)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma rank_strict (hx : x ∈ A) (e : X.atPt x < X.atPt y) : rank X A x < rank X A y := by
  apply card_lt_card
  refine ⟨fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.trans e⟩,?_⟩
  intro h
  exact lt_irrefl _ (mem_filter.mp (h (mem_filter.mpr ⟨hx,e⟩))).2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma rank_inj (h : Set.InjOn X.atPt ↑A) : Set.InjOn (rank X A) ↑A := by
  intro x hx y hy eq
  rcases lt_trichotomy (X.atPt x) (X.atPt y) with e|e|e
  · exact ((rank_strict hx e).ne eq).elim
  · exact h hx hy e
  exact ((rank_strict hy e).ne eq.symm).elim
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def bin (X : Axis) (A : Finset P) (m : ℕ) (x : P) := rank X A x / m
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma bin_lt (h : bin X A m x < bin X A m y) : X.atPt x < X.atPt y :=
  lt_of_not_ge fun u => h.not_ge (Nat.div_le_div_right (rank_mono u))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma bin_size (h : Set.InjOn X.atPt ↑A) (hm : 0 < m) (j : ℕ) :
    (A.filter fun y => bin X A m y = j).card ≤ m := by
  have e : (Ico (j*m) ((j+1)*m)).card = m := by
    rw [Nat.card_Ico,add_mul,one_mul]
    omega
  refine le_trans ?_ e.le
  apply card_le_card_of_injOn (rank X A)
  · intro x hx
    obtain ⟨_,eq⟩ := mem_filter.mp hx
    rw [←eq,mem_coe,mem_Ico]
    exact ⟨Nat.div_mul_le_self _ _,(Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self _)⟩
  exact fun _ a _ b => rank_inj h (mem_filter.mp a).1 (mem_filter.mp b).1
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma block_scale (cp : 0 < C) (big : 12*C ≤ n) :
    0 < n/(12*C) ∧ 12*C*(n/(12*C)) ≤ n ∧ n < (24*C)*(n/(12*C)) := by
  have p := Nat.div_pos big (by positivity)
  have u := (Nat.div_lt_iff_lt_mul (show 0 < 12*C by positivity)).mp (Nat.lt_succ_self (n/(12*C)))
  refine ⟨p,Nat.mul_div_le _ _,u.trans_le ?_⟩
  have z := Nat.mul_le_mul_right (12*C) (show n/(12*C)+1 ≤ 2*(n/(12*C)) by omega)
  exact z.trans_eq (by ring)
end Cut
end OrchardTriple.Complete
end
end
section
open Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.Complete
open OrchardRoots.Motion (P Line Marks Marked Curve value)
open OrchardRoots.Sections (Loaded Contains role role_sub role_count)
open OrchardRoots.Cascade (trace)
open Chart (Proj wt pt)
variable {A B : Finset P} {T U W : Finset Line} {p : Marks} {f : Proj}
    {n m C k M D K H N : ℕ} {l j : Line} {x y z : P} {q : Curve}
namespace Cut
open Anchor (Separate Chain Chains)
variable {X : Axis} {s a b c r t u v w : ℝ} {i j' : Fin 3}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def row (X : Axis) (A : Finset P) (m : ℕ) (p : Marks) (l : Line) :=
  (bin X A m) ∘ (p l)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def bad (X : Axis) (A : Finset P) (T : Finset Line) (p : Marks) (m : ℕ) (i j : Fin 3) :=
  T.filter fun l => row X A m p l i = row X A m p l j
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma bad_bound (o : Marked A T p) (hi : Set.InjOn X.atPt ↑A) (hm : 0 < m)
    {i j : Fin 3} (ij : i ≠ j) : (bad X A T p m i j).card ≤ A.card*m := by
  let B := bad X A T p m i j
  have into : Set.MapsTo (fun l => p l i) ↑B ↑A := fun _ h => role_mem o (mem_filter.mp h).1 _
  have per (x : P) (_ : x ∈ A) : (B.filter fun l => p l i = x).card ≤ m := by
    refine le_trans ?_ (bin_size hi hm (bin X A m x))
    apply card_le_card_of_injOn fun l => p l j
    · intro l h
      obtain ⟨h,e⟩ := mem_filter.mp h
      obtain ⟨h,b⟩ := mem_filter.mp h
      rw [←e]
      exact mem_filter.mpr ⟨role_mem o h _,b.symm⟩
    intro l hl t ht e
    obtain ⟨hl,a⟩ := mem_filter.mp hl
    obtain ⟨ht,b⟩ := mem_filter.mp ht
    exact role_pair o ij (mem_filter.mp hl).1 (mem_filter.mp ht).1 (a.trans b.symm) e
  rw [card_eq_sum_card_fiberwise into]
  exact (sum_le_sum per).trans_eq (by rw [sum_const,smul_eq_mul])
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma inj_three {f : Fin 3 → ℕ} (a : f 0 ≠ f 1) (b : f 0 ≠ f 2) (c : f 1 ≠ f 2) :
    Function.Injective f := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | exact (a h).elim
    | exact (b h).elim
    | exact (c h).elim
    | exact (a h.symm).elim
    | exact (b h.symm).elim
    | exact (c h.symm).elim
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma discard_price {r u : ℕ} (cap : 12*C*m ≤ n) (loss : r ≤ u+(n*m+n*m+n*m))
    (mass : n^2 ≤ C*r) : n^2 ≤ 2*C*u := by
  have h := mass.trans (Nat.mul_le_mul_left _ loss)
  have b := Nat.mul_le_mul_left n cap
  nlinarith only [h,b,Nat.zero_le (C*u)]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem discard (o : Marked A T p) (hi : Set.InjOn X.atPt ↑A) (hm : 0 < m)
    (cap : 12*C*m ≤ A.card) (mass : A.card^2 ≤ C*T.card) :
    ∃ U ⊆ T, A.card^2 ≤ 2*C*U.card ∧ ∀ l ∈ U, Function.Injective (row X A m p l) := by
  let B := bad X A T p m
  let R := B 0 1 ∪ B 0 2 ∪ B 1 2
  have cost : R.card ≤ A.card*m + A.card*m + A.card*m := by
    exact (card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add (bad_bound o hi hm (by decide))
        (bad_bound o hi hm (by decide)))) (bad_bound o hi hm (by decide)))
  have lost : T.card ≤ (T \ R).card + R.card := by
    have sub : R ⊆ T := union_subset (union_subset (filter_subset ..) (filter_subset ..))
      (filter_subset ..)
    exact (card_sdiff_add_card_eq_card sub).ge
  refine ⟨T \ R,sdiff_subset,discard_price cap (lost.trans (Nat.add_le_add_left cost _)) mass,?_⟩
  intro l hl
  obtain ⟨e,f⟩ := mem_sdiff.mp hl
  exact inj_three (fun t => f (mem_union.mpr (.inl (mem_union.mpr (.inl (mem_filter.mpr ⟨e,t⟩))))))
    (fun t => f (mem_union.mpr (.inl (mem_union.mpr (.inr (mem_filter.mpr ⟨e,t⟩))))))
    (fun t => f (mem_union.mpr (.inr (mem_filter.mpr ⟨e,t⟩))))
end Cut
end OrchardTriple.Complete
end
end
section
open Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.Complete
open OrchardRoots.Motion (P Line Marks Marked Curve value)
open OrchardRoots.Sections (Loaded Contains role role_sub role_count)
open OrchardRoots.Cascade (trace)
open Chart (Proj wt pt)
variable {A B : Finset P} {T U W : Finset Line} {p : Marks} {f : Proj}
    {n m C k M D K H N : ℕ} {l j : Line} {x y z : P} {q : Curve}
namespace Cut
open Anchor (Separate Chain Chains)
variable {X : Axis} {s a b c r t u v w : ℝ} {i j' : Fin 3}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def boxes (C : ℕ) := Fintype.piFinset (fun _ : Fin 3 => range (24*C))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma box_size (C : ℕ) : (boxes C).card = (24*C)^3 := by
  simp [boxes,Fintype.card_piFinset]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma make_order {v : Fin 3 → ℕ}
    (tag : ∀ l ∈ T, row X A m p l = v) (inj : Function.Injective v) :
    Ordered X T (fun l => p l ∘ Tuple.sort v) := by
  intro l hl j hj a b ab
  have e : v (Tuple.sort v a) < v (Tuple.sort v b) :=
    lt_of_le_of_ne (Tuple.monotone_sort v ab.le) (inj.ne ((Tuple.sort v).injective.ne ab.ne))
  apply bin_lt (A := A) (m := m)
  change row X A m p l (Tuple.sort v a) < row X A m p j (Tuple.sort v b)
  rw [tag l hl,tag j hj]
  exact e
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem select (o : Marked A T p) (cp : 0 < C) (big : 12*C ≤ A.card)
    (mass : A.card^2 ≤ C*T.card) :
    ∃ U ⊆ T, ∃ e : Equiv.Perm (Fin 3), A.card^2 ≤ 2*C*(24*C)^3*U.card ∧
      ∃ X, Ordered X U (fun l => p l ∘ e) := by
  obtain ⟨X,hx⟩ := Axis.generic A
  let m := A.card/(12*C)
  obtain ⟨pos,cap,small⟩ := block_scale cp big
  obtain ⟨V,v,size,inj⟩ := discard o hx pos cap mass
  have into : ∀ l ∈ V, row X A m p l ∈ boxes C := by
    intro l _
    refine Fintype.mem_piFinset.mpr ?_
    intro i
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul pos).mpr ((le_rank X A _).trans_lt small))
  have np : 0 < A.card := (by positivity : 0 < 12*C).trans_le big
  obtain ⟨U,u,num,w,eq⟩ := pigeon (row X A m p) (density_ne np size) into
  rw [box_size] at num
  have r := propagate size num
  obtain ⟨l,hl⟩ := density_ne np r
  have winj : Function.Injective w := (eq l hl) ▸ inj l (u hl)
  exact ⟨U,u.trans v,Tuple.sort w,r,X,make_order eq winj⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem all (kp : 0 < k) : Uniform (fun _ _ => True) k := by
  apply restrict_rows (ordered_case kp)
  intro C cp
  refine ⟨2*C*(24*C)^3,12*C,by positivity,?_⟩
  intro A T p big _ o h _
  obtain ⟨U,u,e,w,t⟩ := select o cp big h
  exact ⟨U,_,change_order p e (subset_marked o u),w,t⟩
end Cut
end OrchardTriple.Complete
end
end
end
