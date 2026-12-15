import Conjectures.Erdos.P556.OddEarlyPathFinite
import Conjectures.Erdos.P556.OddFamilies
import Conjectures.Erdos.P556.OddParitySeed
-- Adapted from vinnor, proof-ledger, 76eb2acc (MIT). Reorganized for 4.36. See P556.

-- EvenFinite
section
namespace Erdos556.Levels
open Finset SimpleGraph Six
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def Occurs (S : Finset V) (n : Nat) : Prop :=
  ∃ f : Fin n → V, Function.Injective f ∧ (∀ i, f i ∈ S) ∧ ∀ i, G.Adj (f i) (f (next i))

def Family (n M E : Nat) : Prop :=
  ∃ S : Finset V, #S = M ∧ edges G S = E ∧ ¬ Occurs G S n

def Upper (n : Nat) (p : Nat → Nat) : Prop :=
  ∀ S : Finset V, #S ≤ 45 → ¬ Occurs G S n → edges G S ≤ p #S

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem six_upper : Upper G 6 p6 := by
  intro S hs h
  refine six_bound G ?_ hs
  intro a ha b hb c hc e he f hf g hg hn ab bc ce ef fg ga
  let L := [a,b,c,e,f,g]
  let q : Fin 6 → V := fun i => L.get ⟨i.val,by exact i.isLt⟩
  refine h ⟨q,?_,?_,?_⟩
  · intro x y eq
    exact Fin.ext (congrArg Fin.val (List.nodup_iff_injective_get.mp hn eq))
  · intro i
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
    · exact he
    · exact hf
    · exact hg
  · intro i
    fin_cases i
    · exact ab
    · exact bc
    · exact ce
    · exact ef
    · exact fg
    · exact ga

def Geometry (l : Nat) : Prop :=
  ∀ S C : Finset V, #S ≤ 45 → C ⊆ S → #C = l → 2 ≤ #(S \ C) →
    Occurs G C l → ¬ Occurs G S (l+2) →
    let a := d G C
    let U := S \ C
    (pairs l - (l-4) < edges G C → Shape G U a) ∧
      (edges G C ≤ pairs l - (l-4) →
        (∀ x ∈ U, ∀ y ∈ U, x ≠ y → a x + a y ≤ l+1) ∧ Budget G U a l)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem reduce_graph {l : Nat} {p q : Nat → Nat} (hl : 6 ≤ l)
    (even : l % 2 = 0) (prev : Upper G l q) (geo : Geometry G l) :
    Reduction l p q (Family G (l+2)) := by
  constructor
  · rintro _ _ ⟨S,rfl,rfl,_⟩
    exact bound_edges G S
  intro m E hm hm' hF ih
  obtain ⟨S,hS,rfl,hfree⟩ := hF
  have size := le_trans hS.le hm'
  by_cases hL : Occurs G S l
  · obtain ⟨f,inj,mem,adj⟩ := hL
    let C := univ.image f
    have sub : C ⊆ S := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact mem i
    have hC : #C = l := by simp [C,card_image_of_injective _ inj]
    have cycle : Occurs G C l := ⟨f,inj,fun i => mem_image_of_mem _ (mem_univ i),adj⟩
    let U := S \ C
    have hu : #U = m := by rw [show U = S \ C from rfl,card_sdiff_of_subset sub,hC,hS];omega
    have hu' : 2 ≤ #U := by omega
    have hgeo := geo S C size sub hC hu' cycle hfree
    let a := d G C
    have hc : ∀ x ∈ U, a x ≤ l := fun x _ =>
      (card_le_card (show N G C x ⊆ C from filter_subset ..)).trans hC.le
    have hih : ∀ T ⊆ U, edges G T ≤ p #T := by
      intro T ht
      refine ih _ _ (le_trans (card_le_card ht) hu.le) ⟨T,rfl,rfl,?_⟩
      rintro ⟨v,vi,vm,va⟩
      exact hfree ⟨v,vi,fun i => (mem_sdiff.mp (ht (vm i))).1,va⟩
    have eq : edges G S = edges G U + edges G C + ∑ x ∈ U, a x := by
      have e := split_edges G sub
      have r : (∑ x ∈ C, d G U x) = ∑ x ∈ U, a x := by
        simpa only [a,d,sum_const_nat,Nat.mul_one] using sum_cross_weighted G C U (fun _ => 1)
      rw [e,r]
    have ec := bound_edges G C
    rw [hC] at ec
    by_cases lo : edges G C ≤ pairs l - (l-4)
    · obtain ⟨pair,budget⟩ := hgeo.2 lo
      obtain ⟨b,c,t,low,profile⟩ := realize G hl even hc pair budget hih
      rw [hu] at profile
      exact Or.inr (Or.inr (Or.inr ⟨_,_,_,_,b,c,t,low,profile,by omega⟩))
    · unfold a at eq
      rcases near_delete G hih (hgeo.1 (by omega)) hc with h | ⟨u,um,h⟩
      · rw [hu] at h
        exact Or.inr (Or.inl (by omega))
      · rw [hu] at h um
        exact Or.inr (Or.inr (Or.inl ⟨u,um,by omega⟩))
  · exact Or.inl (by rw [← hS]; exact prev S size hL)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem upper8 (g6 : Geometry G 6) : Upper G 8 p8 := by
  intro S hs h
  exact family8 (reduce_graph G (by decide) (by decide) (six_upper G) g6)
    _ _ hs ⟨S,rfl,rfl,h⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem upper10 (g6 : Geometry G 6) (g8 : Geometry G 8) : Upper G 10 p10 := by
  intro S hs h
  exact family10 (reduce_graph G (by decide) (by decide) (upper8 G g6) g8)
    _ _ hs ⟨S,rfl,rfl,h⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem upper12 (g6 : Geometry G 6) (g8 : Geometry G 8) (g10 : Geometry G 10) :
    Upper G 12 p12 := by
  intro S hs h
  exact family12 (reduce_graph G (by decide) (by decide) (upper10 G g6 g8) g10)
    _ _ hs ⟨S,rfl,rfl,h⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem ramsey_of_upper {n m : Nat} {p : Nat → Nat}
    (hm : m ≤ 45) (hp : 3*p m < m.choose 2)
    (upper : ∀ (c : Coloring m) (k : Color), Upper (c.colourGraph k) n p) : RamseyCycle n m := by
  intro c
  obtain ⟨k,hk⟩ := exists_colour_above c hp
  let g := c.colourGraph k
  by_contra no
  have f : ¬Occurs g univ n := by
    rintro ⟨v,inj,_,adj⟩
    exact no ⟨v,k,fun _ _ e => inj e,fun i => (adj i).2⟩
  have card : #(univ : Finset (Vertex m)) = m := by simp
  have h := upper c k univ (le_trans card.le hm) f
  have eq (v : Vertex m) : d g univ v = g.degree v := by
    simp [d,N,SimpleGraph.degree,SimpleGraph.neighborFinset_eq_filter]
  have hs := hand g univ
  simp only [eq,SimpleGraph.sum_degrees_eq_twice_card_edges] at hs
  change edges g univ ≤ _ at h
  change p m < g.edgeFinset.card at hk
  rw [card] at h
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem ten_of_geometry
    (geo : ∀ (c : Coloring 37) (k : Color), Geometry (c.colourGraph k) 6 ∧
       Geometry (c.colourGraph k) 8) : RamseyCycle 10 37 :=
  ramsey_of_upper (p:=p10) (by decide) (by decide) fun c k =>
    upper10 _ (geo c k).1 (geo c k).2

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem twelve_of_geometry
    (geo : ∀ (c : Coloring 45) (k : Color), Geometry (c.colourGraph k) 6 ∧
       Geometry (c.colourGraph k) 8 ∧ Geometry (c.colourGraph k) 10) : RamseyCycle 12 45 :=
  ramsey_of_upper (p:=p12) (by decide) (by decide) fun c k =>
    upper12 _ (geo c k).1 (geo c k).2.1 (geo c k).2.2

end Erdos556.Levels
end

-- LevelsPair
section
namespace Erdos556.Levels
open Finset SimpleGraph Six
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
    {S C : Finset V} {l : Nat}

omit [DecidableEq V] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem occurs_nat {w : Nat → V} (hin : ∀ i, i < l → w i ∈ S)
    (hinj : ∀ i j, i < l → j < l → w i = w j → i = j)
    (step : ∀ i, i+1 < l → G.Adj (w i) (w (i+1))) (close : G.Adj (w (l-1)) (w 0)) :
    Occurs G S l := by
  refine ⟨fun i => w i,fun i j e => Fin.ext (hinj i j i.isLt j.isLt e),
    fun i => hin i i.isLt,?_⟩
  intro i
  change G.Adj (w i.val) (w (next i).val)
  have h := i.isLt
  by_cases e : i.val+1 < l
  · rw [next_val_of_lt e]; exact step i e
  · rw [next_val_of_last (by omega),show i.val = l-1 by omega]
    exact close

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem splice {x y : V} {v : Nat → V} {i j : Nat}
    (sub : C ⊆ S) (xc : x ∈ S \ C) (yc : y ∈ S \ C) (xy : x ≠ y)
    (inside : ∀ t, t < l → v t ∈ C)
    (inj : ∀ r s, r < l → s < l → v r = v s → r = s)
    (step : ∀ t, t < l → G.Adj (v t) (v (t+1))) (per : v l = v 0)
    (ij : i < j) (jl : j < l)
    (xi : G.Adj x (v i)) (xj : G.Adj x (v j))
    (yi : G.Adj y (v (i+1))) (yj : G.Adj y (v (j+1))) :
    Occurs G S (l+2) := by
  obtain ⟨xs,xn⟩ := mem_sdiff.mp xc
  obtain ⟨ys,yn⟩ := mem_sdiff.mp yc
  let k := fun t : Nat => if t ≤ i then t else if t ≤ j+1 then i+j+2-t else t-2
  let w := fun t => if t = i+1 then x else if t = j+2 then y else v (k t)
  have lt (t : Nat) (ht : t < l+2) (t1 : t ≠ i+1) (t2 : t ≠ j+2) : k t < l := by
    unfold k; split_ifs <;> omega
  have ev (t : Nat) (t1 : t ≠ i+1) (t2 : t ≠ j+2) : w t = v (k t) := by
    simp [w,t1,t2]
  have ex (t : Nat) (ht : t < l+2) (t1 : t ≠ i+1) (t2 : t ≠ j+2) : w t ∈ C := by
    rw [ev t t1 t2]
    exact inside _ (lt t ht t1 t2)
  have wx : w (i+1) = x := by simp [w]
  have wy : w (j+2) = y := by simp [w,show j+2 ≠ i+1 by omega]
  refine occurs_nat G (w:=w) ?_ ?_ ?_ ?_
  · intro t ht
    by_cases e : t = i+1
    · rw [e,wx]; exact xs
    by_cases e' : t = j+2
    · rw [e',wy]; exact ys
    exact sub (ex t ht e e')
  · intro r s hr hs h
    have wx' (t : Nat) (ht : t < l+2) (e : w t = x) : t = i+1 := by
      by_contra n
      by_cases n' : t = j+2
      · rw [n',wy] at e; exact xy e.symm
      exact xn (e ▸ ex t ht n n')
    have wy' (t : Nat) (ht : t < l+2) (e : w t = y) : t = j+2 := by
      by_contra n
      by_cases n' : t = i+1
      · rw [n',wx] at e; exact xy e
      exact yn (e ▸ ex t ht n' n)
    by_cases a : r = i+1
    · rw [a,wx] at h; exact a.trans (wx' s hs h.symm).symm
    by_cases b : r = j+2
    · rw [b,wy] at h; exact b.trans (wy' s hs h.symm).symm
    have c : s ≠ i+1 := by intro e; rw [e,wx] at h; exact a (wx' r hr h)
    have d' : s ≠ j+2 := by intro e; rw [e,wy] at h; exact b (wy' r hr h)
    rw [ev _ a b,ev _ c d'] at h
    have hh := inj _ _ (lt r hr a b) (lt s hs c d') h
    unfold k at hh; split_ifs at hh <;> omega
  · intro t ht
    by_cases t0 : t = i
    · rw [t0,wx,ev _ (by omega) (by omega),show k i = i by simp [k]]
      exact xi.symm
    by_cases t1 : t = i+1
    · rw [t1,wx,ev _ (by omega) (by omega),show k (i+1+1) = j by unfold k; split_ifs <;> omega]
      exact xj
    by_cases t2 : t = j+1
    · rw [t2,wy,ev _ (by omega) (by omega),show k (j+1) = i+1 by unfold k; split_ifs <;> omega]
      exact yi.symm
    by_cases t3 : t = j+2
    · rw [t3,wy,ev _ (by omega) (by omega),show k (j+2+1) = j+1 by unfold k; split_ifs <;> omega]
      exact yj
    have h : k t < l := lt t (by omega) t1 t3
    have h' : k (t+1) < l := lt _ ht (by omega) (by omega)
    have adj : k t+1 = k (t+1) ∨ k (t+1)+1 = k t := by
      unfold k; split_ifs <;> omega
    rw [ev _ t1 t3,ev _ (by omega) (by omega)]
    rcases adj with e | e
    · rw [← e]; exact step _ h
    · rw [← e]; exact (step _ h').symm
  · rw [ev 0 (by omega) (by omega),show k 0 = 0 by simp [k]]
    by_cases eq : j+1 = l
    · rw [eq,per] at yj
      rw [show l+2-1 = j+2 by omega,wy]
      exact yj
    · rw [ev _ (by omega) (by omega),show k (l+2-1) = l-1 by unfold k; split_ifs <;> omega]
      have hh := step (l-1) (by omega)
      rw [show l-1+1=l by omega,per] at hh
      exact hh

omit [DecidableEq V] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem occurs_iff_induce (hl : 2 ≤ l) :
    Occurs G C l ↔ cycleGraph l ⊑ G.induce (C : Set V) := by
  constructor
  · rintro ⟨f,inj,mem,adj⟩
    let v := fun i => (⟨f i,mem i⟩ : ↥(C : Set V))
    refine ⟨⟨⟨v,?_⟩,fun {_ _} e => inj (congrArg Subtype.val e)⟩⟩
    intro i j hij
    rcases (cycleGraph_adj_iff_next hl i j).mp hij with rfl|rfl
    · exact (adj j).symm
    · exact adj i
  · rintro ⟨f⟩
    refine ⟨fun i => (f i).val,fun _ _ e => f.injective (Subtype.ext e),
      fun i => (f i).property,fun i => ?_⟩
    exact f.toHom.map_adj ((cycleGraph_adj_iff_next hl i (next i)).mpr (Or.inr rfl))

variable [DecidableRel G.Adj]

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem pair_cap (hl : 2 ≤ l) (hC : #C = l) (sub : C ⊆ S)
    (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2))
    (x : V) (hx : x ∈ S \ C) (y : V) (hy : y ∈ S \ C) (xy : x ≠ y) :
    d G C x + d G C y ≤ l+1 := by
  obtain ⟨f,fi,fm,adj⟩ := cycle
  have ni : Function.Injective (@next l) := by
    intro i j eq
    have e := congrArg Fin.val eq
    have i' := i.isLt
    have j' := j.isLt
    apply Fin.ext
    by_cases a : i.val+1 < l
    · rw [next_val_of_lt a] at e
      by_cases b : j.val+1 < l
      · rw [next_val_of_lt b] at e; omega
      · rw [next_val_of_last (by omega)] at e; omega
    · rw [next_val_of_last (by omega)] at e
      by_cases b : j.val+1 < l
      · rw [next_val_of_lt b] at e; omega
      · omega
  have cnt (g : Fin l → V) (ginj : Function.Injective g) (gm : ∀ i, g i ∈ C) (v : V) :
      d G C v = #(univ.filter fun i => G.Adj v (g i)) := by
    have subg : univ.image g ⊆ C := by
      intro z hz
      obtain ⟨i,_,rfl⟩ := mem_image.mp hz
      exact gm i
    have eq : C = univ.image g := (eq_of_subset_of_card_le subg (by
      rw [card_image_of_injective _ ginj,card_univ,Fintype.card_fin,hC])).symm
    unfold d N
    rw [eq,filter_image,card_image_of_injective _ ginj]
  let A := univ.filter fun i => G.Adj x (f i)
  let B := univ.filter fun i => G.Adj y (f (next i))
  have pos : 0 < l := by omega
  let v := fun t : Nat => f ⟨t % l,Nat.mod_lt _ pos⟩
  have no (i : Fin l) (hi : i ∈ A ∩ B) (j : Fin l) (hj : j ∈ A ∩ B) (ij : i < j) :
      False := by
    have e (u : Fin l) : v u.val = f u := by simp [v,Nat.mod_eq_of_lt u.isLt]
    have act (u : Fin l) (h : u ∈ A ∩ B) :
        G.Adj x (v u.val) ∧ G.Adj y (v (u.val+1)) := by
      obtain ⟨hu,hv⟩ := mem_inter.mp h
      rw [e]
      exact ⟨(mem_filter.mp hu).2,(mem_filter.mp hv).2⟩
    refine avoid (splice G (i:=i.val) (j:=j.val) (v:=v) sub hx hy xy
      (fun _ _ => fm _) ?_ ?_ (by simp [v]) ij j.isLt
      (act i hi).1 (act j hj).1 (act i hi).2 (act j hj).2)
    · intro r s hr hs he
      have he' := congrArg Fin.val (fi he)
      change r % l = s % l at he'
      simpa only [Nat.mod_eq_of_lt hr,Nat.mod_eq_of_lt hs] using he'
    · intro t ht
      rw [show v t = f ⟨t,ht⟩ from e ⟨t,ht⟩]
      exact adj ⟨t,ht⟩
  have one : #(A ∩ B) ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    rcases lt_trichotomy i j with h|h|h
    · exact False.elim (no i hi j hj h)
    · exact h
    · exact False.elim (no j hj i hi h)
  have h := card_union_add_card_inter A B
  have b := card_le_univ (A ∪ B)
  rw [Fintype.card_fin] at b
  rw [cnt f fi fm x,cnt (f ∘ next) (fi.comp ni) (fun _ => fm _) y]
  change #A + #B ≤ l + 1
  omega

end Erdos556.Levels
end

-- EvenCore
section
namespace Erdos556.EvenCore
open Finset SimpleGraph Six Levels
variable {V : Type} {l : ℕ} {S C : Finset V} (G : SimpleGraph V)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma ofAdd [NeZero l] (i j : ℕ) : Fin.ofNat l (i+j) = Fin.ofNat l i + Fin.ofNat l j := by
  apply Fin.ext
  change (i+j) % l = (i % l + j % l) % l
  exact Nat.add_mod _ _ _

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma ofSucc [NeZero l] (_hl : 2 ≤ l) (i : ℕ) : Fin.ofNat l (i+1) = Fin.ofNat l i + 1 :=
  ofAdd i 1

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma detour [DecidableEq V] [NeZero l] (hl : 2 ≤ l) (sub : C ⊆ S)
    {f : Fin l → V} (fi : Function.Injective f) (fm : ∀ i, f i ∈ C)
    (fe : ∀ i, G.Adj (f i) (f (next i)))
    {x : ℕ → V} {q : ℕ} (pos : 0 < q) (le : q ≤ l)
    (xm : ∀ i, i ≤ q → x i ∈ S \ C)
    (xi : ∀ i j, i ≤ q → j ≤ q → x i = x j → i = j)
    (xe : ∀ i, i < q → G.Adj (x i) (x (i+1)))
    {a : Fin l} (left : G.Adj (x 0) (f a)) (right : G.Adj (x q) (f (a + Fin.ofNat l q))) :
    Occurs G S (l+2) := by
  let w := fun i : ℕ => if i ≤ q then x i else f (a + Fin.ofNat l (i-1))
  have sep (i : ℕ) (hi : i ≤ q) (j : Fin l) : x i ≠ f j :=
    fun h => (mem_sdiff.mp (xm i hi)).2 (h.symm ▸ fm j)
  refine occurs_nat G (w:=w) ?_ ?_ ?_ ?_
  · intro i hi; unfold w; split
    · exact (mem_sdiff.mp (xm i (by omega))).1
    · exact sub (fm _)
  · intro i j hi hj eq
    unfold w at eq
    split at eq <;> split at eq
    · exact xi _ _ (by omega) (by omega) eq
    · exact False.elim (sep i (by omega) _ eq)
    · exact False.elim (sep j (by omega) _ eq.symm)
    · have e := congrArg Fin.val (add_left_cancel (fi eq))
      change (i-1) % l = (j-1) % l at e
      have md (s : ℕ) (hs : s ≤ l) : s % l = if s = l then 0 else s := by
        split
        · subst s; exact Nat.mod_self _
        · exact Nat.mod_eq_of_lt (by omega)
      rw [md _ (by omega), md _ (by omega)] at e
      split at e <;> split at e <;> omega
  · intro i hi
    by_cases a1 : i < q
    · simpa [w,show i ≤ q by omega,show i+1 ≤ q by omega] using xe i a1
    by_cases a2 : i = q
    · subst i; simpa [w] using right
    have e := fe (a + Fin.ofNat l (i-1))
    rw [next_eq_add_one hl, add_assoc, ← ofSucc hl, show i-1+1 = i by omega] at e
    simpa [w,show ¬i ≤ q by omega,show ¬i+1 ≤ q by omega] using e
  · simp [w,show ¬ l+1 ≤ q by omega, left.symm]

variable [DecidableEq V] [DecidableRel G.Adj]

omit [DecidableEq V] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma row [NeZero l] (hC : #C = l) {f : Fin l → V}
    (fi : Function.Injective f) (fm : ∀ i, f i ∈ C)
    (x : V) (i : ℕ) :
    d G C x = ∑ a : Fin l, if G.Adj x (f (a + Fin.ofNat l i)) then 1 else 0 := by
  let g := fun a : Fin l => f (a + Fin.ofNat l i)
  have gi : Function.Injective g := fun _ _ e => add_right_cancel (fi e)
  classical
  have eq : univ.image g = C := by
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨a,_,rfl⟩ := mem_image.mp hy
      exact fm _
    · rw [card_image_of_injective _ gi, card_univ, Fintype.card_fin, hC]
  unfold d N
  rw [Finset.card_filter, ← eq, sum_image gi.injOn]

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma window [NeZero l] (hl : 2 ≤ l) (hC : #C = l) (sub : C ⊆ S)
    (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2))
    {x : ℕ → V} {r : ℕ} (le : r ≤ l+1)
    (xm : ∀ i, i < r → x i ∈ S \ C)
    (xi : ∀ i j, i < r → j < r → x i = x j → i = j)
    (xe : ∀ i, i+1 < r → G.Adj (x i) (x (i+1))) :
    (∑ i ∈ range r, d G C (x i)) ≤ l := by
  obtain ⟨f,fi,fm,fe⟩ := cycle
  have collision (a : Fin l) (i j : ℕ) (ij : i < j) (hj : j < r)
      (u : G.Adj (x i) (f (a+Fin.ofNat l i))) (v : G.Adj (x j) (f (a+Fin.ofNat l j))) : False := by
    apply avoid
    apply detour G hl sub fi fm fe (x:=fun t => x (i+t)) (q:=j-i)
      (by omega) (by omega) _ _ _ (a:=a+Fin.ofNat l i)
    · simpa using u
    · rw [add_assoc, ← ofAdd, show i+(j-i) = j by omega]
      exact v
    · intro t ht; exact xm _ (by omega)
    · intro s t hs ht h; exact Nat.add_left_cancel (xi _ _ (by omega) (by omega) h)
    · intro t ht; exact xe _ (by omega)
  calc
    _ = ∑ i ∈ range r, ∑ a : Fin l, if G.Adj (x i) (f (a+Fin.ofNat l i)) then 1 else 0 :=
      Finset.sum_congr rfl fun i _ => row G hC fi fm _ i
    _ ≤ ∑ _ : Fin l, 1 := by
      rw [sum_comm]
      refine sum_le_sum fun a _ => ?_
      rw [← Finset.card_filter]
      apply card_le_one.mpr
      intro i hi j hj
      obtain ⟨i1,i2⟩ := mem_filter.mp hi
      obtain ⟨j1,j2⟩ := mem_filter.mp hj
      rcases lt_trichotomy i j with e | e | e
      · exact False.elim (collision a i j e (mem_range.mp j1) i2 j2)
      · exact e
      · exact False.elim (collision a j i e (mem_range.mp i1) j2 i2)
    _ = _ := by simp

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma zero_first (w : ℕ → ℕ) (cap : (∑ i ∈ range (l+1), w i) ≤ l)
    (pair : ∀ i, i < l → 2 ≤ w i + w (i+1)) : w 0 = 0 := by
  have e : (∑ _ ∈ range l, 2) ≤ ∑ i ∈ range l, (w i + w (i+1)) :=
    sum_le_sum fun i hi => pair i (mem_range.mp hi)
  rw [sum_const,card_range,smul_eq_mul,sum_add_distrib] at e
  have e1 := sum_range_succ w l
  have e2 := sum_range_succ' w l
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma sum_list {A : Type} (p : List A) (w : A → ℕ) (y : ℕ → A)
    (hy : ∀ i, (h : i < p.length) → y i = p[i]) :
    (p.map w).sum = ∑ i ∈ range p.length, w (y i) := by
  induction p generalizing y with
  | nil => simp
  | cons a p ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, sum_range_succ']
    have head : y 0 = a := hy 0 (by simp)
    rw [head, ih (fun i => y (i+1)) (fun i hi => hy (i+1) (by simpa)), Nat.add_comm]

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma retained_path (hl : 2 ≤ l) (hC : #C = l) (sub : C ⊆ S)
    (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2))
    (p : List ↥(S \ C)) (nd : p.Nodup)
    (ch : p.IsChain ((retained G (d G C)).induce (↑(S \ C) : Set V)).Adj) :
    (p.map fun i => d G C i.val).sum ≤ l := by
  let _ : NeZero l := ⟨by omega⟩
  by_cases hp : p = []
  · simp [hp]
  let y := fun i : ℕ => p[i]?.getD (p.head hp)
  have hy (i : ℕ) (h : i < p.length) : y i = p[i] := by
    simp [y, List.getElem?_eq_getElem h]
  let f := fun i => d G C (y i).val
  have step (i : ℕ) (h : i+1 < p.length) :
      G.Adj (y i).val (y (i+1)).val ∧ 2 ≤ f i + f (i+1) := by
    unfold f; rw [hy _ (by omega), hy _ h]
    exact ch.getElem i h
  have bound (s r : ℕ) (sr : s+r ≤ p.length) (len : r ≤ l+1) :
      (∑ i ∈ range r, f (s+i)) ≤ l := by
    refine window G hl hC sub cycle avoid (x:=fun i => (y (s+i)).val) len
      (fun i _ => (y (s+i)).property) ?_ (fun i hi => (step (s+i) (by omega)).1)
    intro i j hi hj eq
    have e : y (s+i) = y (s+j) := Subtype.ext eq
    rw [hy _ (by omega),hy _ (by omega)] at e
    exact Nat.add_left_cancel (nd.getElem_inj_iff.mp e)
  have len : p.length ≤ l+1 := by
    by_contra h
    have z (s : ℕ) (hs : s ≤ 1) : f (s+0) = 0 :=
      zero_first (fun i => f (s+i)) (bound s (l+1) (by omega) le_rfl)
        (fun i hi => (step (s+i) (by omega)).2)
    have a : f 0 = 0 := z 0 (by decide)
    have b : f 1 = 0 := z 1 (by decide)
    have c : 2 ≤ f 0 + f 1 := (step 0 (by omega)).2
    omega
  rw [sum_list p _ y hy]
  simpa [f] using bound 0 p.length (by omega) len

omit [DecidableEq V] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma degree_in (T : Finset V) (x : ↥T) :
    (G.induce (T : Set V)).degree x = d G T x := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
    Finset.card_filter]
  change (∑ y : ↥T, if G.Adj x.val y.val then 1 else 0) = _
  rw [Finset.sum_coe_sort T (fun y => if G.Adj x.val y then 1 else 0)]
  exact (Finset.card_filter (G.Adj x.val) T).symm

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem charge (hl : 2 ≤ l) (_he : l % 2 = 0) (hC : #C = l) (sub : C ⊆ S)
    (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2)) :
    (∑ x ∈ S \ C, d G C x * (d (retained G (d G C)) (S \ C) x + 1)) ≤ l * #(S \ C) := by
  let U := S \ C
  let H := retained G (d G C)
  have h := PPDC.weighted_bound (H.induce (U : Set V)) (fun x => d G C x.val) l
    (retained_path G hl hC sub cycle avoid)
  change (∑ x : ↥U, d G C x.val * ((H.induce (U : Set V)).degree x + 1)) ≤
    l * Fintype.card ↥U at h
  simp only [degree_in, Fintype.card_coe] at h
  rw [sum_coe_sort U (fun x => d G C x * (d H U x + 1))] at h
  exact h

end Erdos556.EvenCore
end

-- LevelsBudget
section
namespace Erdos556.Levels
open Finset SimpleGraph Six

def NearShape : Prop :=
  ∀ {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S C : Finset V) {l : Nat}, 6 ≤ l → C ⊆ S → #C = l →
      ¬ Occurs G S (l+2) → pairs l - (l-4) < edges G C →
      Shape G (S \ C) (d G C)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem geometry_of_near (near : NearShape) {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {l : Nat} (hl : 6 ≤ l) (even : l % 2 = 0) :
    Geometry G l := by
  intro S C _ sub hc _ cycle avoid
  exact ⟨near G S C hl sub hc avoid, fun _ =>
    ⟨pair_cap G (by omega) hc sub cycle avoid,
     EvenCore.charge G (by omega) even hc sub cycle avoid⟩⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem ten_of_near (near : NearShape) : RamseyCycle 10 37 :=
  ten_of_geometry fun _ _ => ⟨geometry_of_near near _ (by decide) (by decide),
    geometry_of_near near _ (by decide) (by decide)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem twelve_of_near (near : NearShape) : RamseyCycle 12 45 :=
  twelve_of_geometry fun _ _ => ⟨geometry_of_near near _ (by decide) (by decide),
    geometry_of_near near _ (by decide) (by decide),
    geometry_of_near near _ (by decide) (by decide)⟩

end Erdos556.Levels
end

-- EvenDeletion
section
namespace Erdos556.EvenCore
open Finset SimpleGraph Six Levels
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {S C : Finset V} {T l : ℕ}

def tight (S : Finset V) (T : ℕ) : Prop :=
  S.Nonempty ∧ T * #S ≤ 6 * edges G S ∧
    ∀ U : Finset V, U ⊂ S → U.Nonempty → 6 * edges G U < T * #U

omit [DecidableEq V] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma minimal (hs : S.Nonempty) (hd : T * #S ≤ 6 * edges G S) :
    ∃ U ⊆ S, tight G U T := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : ∃ U ⊂ S, U.Nonempty ∧ T * #U ≤ 6 * edges G U
    · obtain ⟨U,hu,ne,den⟩ := h
      obtain ⟨Y,hy,ht⟩ := ih U hu ne den
      exact ⟨Y,hy.trans hu.1,ht⟩
    exact ⟨S,Subset.rfl,hs,hd,fun U hu ne =>
      Nat.lt_of_not_ge (fun le => h ⟨U,hu,ne,le⟩)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma tight_min (ht : tight G S T) (hT : 0 < T) (x : V) (hx : x ∈ S) :
    T < 6 * d G S x := by
  have hd := ht.2.1
  have hv : S \ {x} = S.erase x := sdiff_singleton_eq_erase x S
  have e := split_edges G (singleton_subset_iff.mpr hx)
  have one : edges G {x} = 0 := by
    have := bound_edges G {x}
    simpa [pairs] using this
  have de : d G (S.erase x) x ≤ d G S x := card_le_card (filter_subset_filter _ (erase_subset ..))
  rw [hv,one, sum_singleton] at e
  rw [← card_erase_add_one hx, Nat.mul_add, Nat.mul_one] at hd
  by_cases ne : (S.erase x).Nonempty
  · have := ht.2.2 _ (erase_ssubset hx) ne
    omega
  · have nil := not_nonempty_iff_eq_empty.mp ne
    simp [nil,edges,d,N] at e hd
    omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma peel {U X : Finset V} (sub : X ⊆ U) :
    edges G U ≤ edges G (U \ X) + ∑ x ∈ X, d G U x := by
  rw [split_edges G sub]
  have sp : (∑ x ∈ X, d G U x) = ∑ x ∈ X, (d G X x + d G (U \ X) x) :=
    sum_congr rfl (fun x _ => split_d G sub x)
  rw [sp,sum_add_distrib,hand]
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma raw_delete (neC : C.Nonempty) (ht : tight G S T) (sub : C ⊆ S)
    {X : Finset V} (xs : X ⊆ S \ C) :
    T * (#C + #X) ≤
      6 * (edges G C + (∑ x ∈ S \ C, d G C x) + (∑ x ∈ X, d G (S \ C) x)) := by
  let U := S \ C
  let Y := U \ X
  have e : edges G S = edges G U + edges G C + ∑ x ∈ U, d G C x := by
    have eq : (∑ x ∈ C, d G U x) = ∑ x ∈ U, d G C x := by
      simpa only [d,sum_const_nat,Nat.mul_one] using sum_cross_weighted G C U (fun _ => 1)
    rw [split_edges G sub,eq]
  have pe := peel G xs
  have hd := ht.2.1
  have card : #S = #Y + (#C + #X) := by
    have a : #U + #C = #S := card_sdiff_add_card_eq_card sub
    have b : #Y + #X = #U := card_sdiff_add_card_eq_card xs
    omega
  have := card_pos.mpr neC
  have ys : Y ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset.trans sdiff_subset,
    fun e' => by rw [e'] at card; omega⟩
  have dens : 6 * edges G Y ≤ T * #Y := by
    by_cases ne : Y.Nonempty
    · exact (ht.2.2 Y ys ne).le
    · simp [not_nonempty_iff_eq_empty.mp ne,edges]
  rw [card,Nat.mul_add] at hd
  unfold Y U at *; omega

def remove (T a b : ℕ) := 2 ≤ a ∧ 6*a ≤ T+6 ∧ 6*b < T
instance (T a b : ℕ) : Decidable (remove T a b) :=
  inferInstanceAs (Decidable (2 ≤ a ∧ 6*a ≤ T+6 ∧ 6*b < T))

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma vertex (T l a b r : ℕ) (ha : a ≤ l) (hr : 2 ≤ a → b = r) :
    (T+6)*6*(a + if remove T a b then b else 0) ≤
      (if remove T a b then (T+6)*T else 0) +
      (if 1 ≤ a then (T+6)*6 else 0) + (if T+6 < 6*a then (T+6)*6*l else 0) +
      36*(a*(r+1)) := by
  by_cases h : remove T a b
  · have ⟨h1,h2,h3⟩ := h
    have k := Nat.mul_le_mul_left (T - 6*b) h2
    have m1 := Nat.sub_add_cancel h3.le
    have m2 := congrArg (fun s => s*(6*a)) m1
    have m3 := congrArg (fun s => s*(T+6)) m1
    rw [← hr h1,if_pos h,if_pos h]
    grind
  rw [if_neg h,if_neg h,Nat.add_zero]
  by_cases hi : T+6 < 6*a
  · rw [if_pos hi]
    simp only [Nat.add_zero]
    have := Nat.mul_le_mul_left ((T+6)*6) ha
    omega
  by_cases big : 2 ≤ a
  · have hb : T ≤ 6*b := Nat.le_of_not_gt (fun k => h ⟨big,by omega,k⟩)
    have m := Nat.mul_le_mul_left (6*a) (Nat.add_le_add_right hb 6)
    rw [← hr big]
    grind
  have aa : a = 0 ∨ a = 1 := by omega
  rcases aa with rfl | rfl <;> simp

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma charge_delete (ht : tight G S T) (hl : 2 ≤ l) (he : l % 2 = 0)
    (hC : #C = l) (sub : C ⊆ S) (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2))
    (hT : 3*(l+1) ≤ T+6) :
    (T+6)*T*l ≤ (T+6)*6*(pairs l + l + #((S \ C).filter (fun x => 1 ≤ d G C x))) +
      36*(l * #(S \ C)) := by
  let U := S \ C
  let a := d G C
  let b := d G U
  let r := d (retained G a) U
  let X := U.filter (fun x => remove T (a x) (b x))
  let E := U.filter (fun x => T+6 < 6*a x)
  let P := U.filter (fun x => 1 ≤ a x)
  have single : #E ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx,h1⟩ := mem_filter.mp hx
    obtain ⟨hy,h2⟩ := mem_filter.mp hy
    by_contra xy
    have cap := pair_cap G hl hC sub cycle avoid x hx y hy xy
    unfold a at *; omega
  have cost := Nat.mul_le_mul_left ((T+6)*6*l) single
  have rh (x : V) (h : 2 ≤ a x) : b x = r x := by
    unfold r b d
    congr 1
    ext y
    simp only [N,mem_filter]
    change _ ↔ (y ∈ U ∧ G.Adj x y ∧ 2 ≤ a x + a y)
    exact ⟨fun t => ⟨t.1,t.2,by omega⟩, fun t => ⟨t.1,t.2.1⟩⟩
  have ha (x : V) : a x ≤ l := (card_le_card (filter_subset ..)).trans hC.le
  have sum := sum_le_sum (s:=U) fun x _ => vertex T l (a x) (b x) (r x) (ha x) (rh x)
  simp only [← mul_sum, sum_add_distrib, ← sum_filter, sum_const,smul_eq_mul] at sum
  change (T+6)*6*((∑ x ∈ U, a x) + (∑ x ∈ X, b x)) ≤
      (T+6)*(#X*T) + (T+6)*(#P*6) + (T+6)*6*(#E*l) + 36*(∑ x ∈ U, a x*(r x+1)) at sum
  have del := raw_delete G (card_pos.mp (by omega)) ht sub (X:=X) (filter_subset ..)
  rw [hC] at del
  have raw := Nat.mul_le_mul_left (T+6) del
  have ec := bound_edges G C
  rw [hC] at ec
  have bc := Nat.mul_le_mul_left ((T+6)*6) ec
  have ch : (∑ x ∈ U, a x * (r x+1)) ≤ l * #U := charge G hl he hC sub cycle avoid
  change (T+6)*T*l ≤ (T+6)*6*(pairs l + l + #P) + 36*(l * #U)
  change (T+6) * (T * (l + #X)) ≤
    (T+6)*(6*(edges G C + (∑ x ∈ U, a x) + (∑ x ∈ X, b x))) at raw
  grind

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma positive_saving (ht : tight G S T) (hT : 0 < T) (hn : #S ≤ T+1)
    (hl : 2 ≤ l) (he : l % 2 = 0)
    (hC : #C = l) (sub : C ⊆ S) (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2)) :
    6 * #((S \ C).filter (fun x => 1 ≤ d G C x)) + T + 6 ≤ 6 * (T + 1 + l) := by
  let U := S \ C
  let P := U.filter (fun x => 1 ≤ d G C x)
  have ps : P ⊆ U := filter_subset ..
  have card : #U + l = #S := by rw [← hC]; exact card_sdiff_add_card_eq_card sub
  have cP : #(U \ P) + #P = #U := card_sdiff_add_card_eq_card ps
  change 6 * #P + T + 6 ≤ _
  by_cases ne : P.Nonempty
  · have pos := card_pos.mpr ne
    have eq : (C ∪ P) \ C = P := by
      ext x
      have sep : x ∈ P → x ∉ C := fun hx => (mem_sdiff.mp (ps hx)).2
      simp; grind
    have av : ¬ Occurs G (C ∪ P) (l+2) := by
      rintro ⟨f,fi,fm,fa⟩
      exact avoid ⟨f, fi, fun i => union_subset sub (ps.trans sdiff_subset) (fm i), fa⟩
    have ch := charge G hl he hC (subset_union_left (s₁:=C) (s₂:=P)) cycle av
    rw [eq] at ch
    by_contra bad
    have low : (∑ _x ∈ P, (l+1)) ≤ ∑ x ∈ P,
        d G C x * (d (retained G (d G C)) P x + 1) := by
      apply sum_le_sum
      intro x hx
      have a := (mem_filter.mp hx).2
      have b := tight_min G ht hT x (mem_sdiff.mp (ps hx)).1
      have sp : d G S x = d G C x + d G P x + d G (U \ P) x := by
        rw [split_d G sub, Nat.add_assoc, ← split_d G ps]
      have ll : d G C x ≤ l := (card_le_card (filter_subset ..)).trans hC.le
      have mm : d G (U \ P) x ≤ #(U \ P) := card_le_card (filter_subset ..)
      have rr : d (retained G (d G C)) P x = d G P x := by
        change #(N (retained G (d G C)) P x) = #(N G P x); congr 1
        ext y
        simp only [N,mem_filter]
        change (y ∈ P ∧ G.Adj x y ∧ 2 ≤ d G C x + d G C y) ↔ _
        refine ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,?_⟩⟩
        have yy : 1 ≤ d G C y := (mem_filter.mp h.1).2
        omega
      rw [rr]
      exact Nat.le_trans (show l+1 ≤ d G P x + 1 by omega) (Nat.le_mul_of_pos_left _ a)
    rw [sum_const,smul_eq_mul,Nat.mul_add, Nat.mul_one,Nat.mul_comm] at low
    omega
  · have z := not_nonempty_iff_eq_empty.mp ne
    rw [z,card_empty]; omega

end Erdos556.EvenCore
end

-- Eight
section
namespace Erdos556.Eight
open Finset SimpleGraph Six Levels

private def clearTwo (a b : Fin 6) : Prop :=
  a+2 ≠ b ∧ b+2 ≠ a
private instance (a b : Fin 6) : Decidable (clearTwo a b) :=
  inferInstanceAs (Decidable (a+2 ≠ b ∧ b+2 ≠ a))
private def unpaired (a b i j : Fin 6) : Prop :=
  ¬ (a+1 = i ∧ b+1 = j) ∧ ¬ (a+1 = j ∧ b+1 = i)
private instance (a b i j : Fin 6) : Decidable (unpaired a b i j) :=
  inferInstanceAs (Decidable (¬ (a+1 = i ∧ b+1 = j) ∧ ¬ (a+1 = j ∧ b+1 = i)))

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem pattern : ∀ a b c i j : Fin 6,
    i ≠ j → a ≠ b → a ≠ c → b ≠ c →
    clearTwo a i → clearTwo a j → clearTwo b i → clearTwo b j →
    clearTwo c i → clearTwo c j →
    unpaired a b i j → unpaired a c i j → unpaired b c i j → False := by
  decide +kernel

variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S C : Finset V}

omit [DecidableRel G.Adj] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem no_shift (sub : C ⊆ S) (avoid : ¬ Occurs G S 8)
    {f : Fin 6 → V} (fi : Function.Injective f) (fm : ∀ i, f i ∈ C)
    (fe : ∀ i, G.Adj (f i) (f (next i))) {x y : V}
    (hx : x ∈ S \ C) (hy : y ∈ S \ C) (xy : x ≠ y)
    {i j : Fin 6} (ij : i < j) (xi : G.Adj x (f i)) (xj : G.Adj x (f j))
    (yi : G.Adj y (f (i+1))) (yj : G.Adj y (f (j+1))) : False := by
  let v := fun t : ℕ => f (Fin.ofNat 6 t)
  have e (u : Fin 6) : v u.val = f u := by simp [v]
  have s (u : Fin 6) : v (u.val+1) = f (u+1) := by
    unfold v; rw [EvenCore.ofSucc (by decide : 2 ≤ 6)]; simp
  apply avoid
  refine splice G (l:=6) (i:=i.val) (j:=j.val) (v:=v) sub hx hy xy
    (fun _ _ => fm _) ?_ ?_ (by simp [v]) ij j.isLt ?_ ?_ ?_ ?_
  · intro a b ha hb eq
    have h := congrArg Fin.val (fi eq)
    change a % 6 = b % 6 at h
    simpa only [Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using h
  · intro t _
    simp only [v,EvenCore.ofSucc (by decide : 2 ≤ 6)]
    simpa only [next_eq_add_one (by decide : 2 ≤ 6)] using fe (Fin.ofNat 6 t)
  · rwa [e]
  · rwa [e]
  · rwa [s]
  · rwa [s]

omit [DecidableRel G.Adj] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem no_two (sub : C ⊆ S) (avoid : ¬ Occurs G S 8)
    {f : Fin 6 → V} (fi : Function.Injective f) (fm : ∀ i, f i ∈ C)
    (fe : ∀ i, G.Adj (f i) (f (next i))) {x y z : V}
    (hx : x ∈ S \ C) (hy : y ∈ S \ C) (hz : z ∈ S \ C)
    (xy : x ≠ y) (xz : G.Adj x z) (yz : G.Adj y z)
    {a : Fin 6} (xa : G.Adj x (f a)) (ya : G.Adj y (f (a+2))) : False := by
  let v := fun i : ℕ => if i = 0 then x else if i = 1 then z else y
  have xn := xz.ne
  have yn := yz.ne
  apply avoid
  apply EvenCore.detour G (by decide : 2 ≤ 6) sub fi fm fe (x:=v) (q:=2)
    (by decide) (by decide) _ _ _ xa ya
  · intro i _
    unfold v; split_ifs <;> assumption
  · intro i j hi hj he
    unfold v at he
    split_ifs at he <;> grind
  · intro i hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · exact xz
    · exact yz.symm

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem heavy_sep (hc : #C = 6) (sub : C ⊆ S) (cyc : Occurs G C 6)
    (avoid : ¬ Occurs G S 8) {x y z : V}
    (hx : x ∈ S \ C) (hy : y ∈ S \ C) (hz : z ∈ S \ C)
    (xy : x ≠ y) (xz : G.Adj x z) (yz : G.Adj y z)
    (dx : 3 ≤ d G C x) (dy : 2 ≤ d G C y) : False := by
  obtain ⟨f,fi,fm,fe⟩ := cyc
  have counts (t : V) :
      d G C t = #(univ.filter fun i => G.Adj t (f i)) := by
    rw [EvenCore.row G hc fi fm t 0,card_filter]
    simp
  rw [counts] at dx dy
  obtain ⟨a,ha,b,hb,c,hc',ab,ac,bc⟩ := two_lt_card.mp dx
  obtain ⟨i,hi,j,hj,ij⟩ := one_lt_card.mp dy
  simp only [mem_filter,mem_univ,true_and] at ha hb hc' hi hj
  have cl (u w : Fin 6) (xu : G.Adj x (f u)) (yw : G.Adj y (f w)) :
      clearTwo u w := by
    constructor
    · rintro rfl
      exact no_two G sub avoid fi fm fe hx hy hz xy xz yz xu yw
    · rintro rfl
      exact no_two G sub avoid fi fm fe hy hx hz xy.symm yz xz yw xu
  have shift (u w : Fin 6) (ne : u ≠ w) (xu : G.Adj x (f u)) (xw : G.Adj x (f w))
      (yu : G.Adj y (f (u+1))) (yw : G.Adj y (f (w+1))) : False := by
    rcases lt_or_gt_of_ne ne with h | h
    · exact no_shift G sub avoid fi fm fe hx hy xy h xu xw yu yw
    · exact no_shift G sub avoid fi fm fe hx hy xy h xw xu yw yu
  have up (u w : Fin 6) (ne : u ≠ w) (xu : G.Adj x (f u)) (xw : G.Adj x (f w)) :
      unpaired u w i j := by
    constructor
    · rintro ⟨h1,h2⟩
      exact shift u w ne xu xw (h1.symm ▸ hi) (h2.symm ▸ hj)
    · rintro ⟨h1,h2⟩
      exact shift u w ne xu xw (h1.symm ▸ hj) (h2.symm ▸ hi)
  exact pattern a b c i j ij ab ac bc
    (cl _ _ ha hi) (cl _ _ ha hj) (cl _ _ hb hi) (cl _ _ hb hj)
    (cl _ _ hc' hi) (cl _ _ hc' hj) (up _ _ ab ha hb) (up _ _ ac ha hc')
    (up _ _ bc hb hc')

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem triple_bound (hc : #C = 6) (sub : C ⊆ S) (cyc : Occurs G C 6)
    (avoid : ¬ Occurs G S 8) :
    let U := S \ C
    let T := level U (d G C) 2
    edges G U ≤ edges G (U \ T) + #U := by
  let U := S \ C
  let T := level U (d G C) 2
  have ts : T ⊆ U := filter_subset _ _
  have one (z : V) (hz : z ∈ U) : d G T z ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨xt,zx⟩ := mem_filter.mp hx
    obtain ⟨yt,zy⟩ := mem_filter.mp hy
    have xd : 2 < d G C x := (mem_filter.mp xt).2
    have yd : 2 < d G C y := (mem_filter.mp yt).2
    by_contra xy
    exact heavy_sep G hc sub cyc avoid (ts xt) (ts yt) hz xy zx.symm zy.symm xd (by omega)
  have cap : (∑ x ∈ T, d G U x) ≤ #U := by
    have eq : (∑ x ∈ T, d G U x) = ∑ z ∈ U, d G T z := by
      simpa only [d, sum_const_nat,Nat.mul_one] using sum_cross_weighted G T U (fun _ => 1)
    rw [eq]
    exact le_trans (sum_le_sum one) (by simp)
  have h := split_edges G ts
  have eq := sum_congr (s₁:=T) (s₂:=T) rfl (fun x _ => split_d G ts x)
  rw [eq,sum_add_distrib,hand] at cap
  change edges G U ≤ edges G (U \ T) + #U
  omega

end Erdos556.Eight
end

-- OddTwoColourRamsey
section
namespace Erdos556.Repair.TwoColour
open Finset SimpleGraph Levels
variable {V : Type} {B R : SimpleGraph V} {D : Finset V}

structure Chunk (B : SimpleGraph V) (D : Finset V) where
  p : List V
  a : V
  b : V
  start : p.head? = some a
  finish : p.getLast? = some b
  first : a ∈ D
  last : b ∈ D
  chain : p.IsChain B.Adj

namespace Chunk
variable (X Y : Chunk B D)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem ne : X.p ≠ [] := fun e => by have := X.start; simp [e] at this

def join (z : V) (u : B.Adj X.a z) (v : B.Adj Y.a z) : Chunk B D where
  p := X.p.reverse ++ z :: Y.p
  a := X.b
  b := Y.b
  start := by rw [List.head?_append_of_ne_nil _ (by simpa using X.ne),
    List.head?_reverse, X.finish]
  finish := by rw [List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_cons,
    Y.finish]; rfl
  first := X.last
  last := Y.last
  chain := by
    have a : X.p.reverse.IsChain B.Adj := List.isChain_reverse.mpr
      (X.chain.imp fun {_ _} h => h.symm)
    have b := Y.chain.cons (x:=z) (by simpa [Y.start] using v.symm)
    exact a.append b (by simpa [List.getLast?_reverse,X.start] using u)

def End (x : V) := x = X.a ∨ x = X.b

def Apart (E : V → V → Prop) (X Y : Chunk B D) :=
  ∀ x, X.End x → ∀ y, Y.End y → ¬ E x y

def Pure (E : V → V → Prop) (X : Chunk B D) := E X.a X.b

def flat (L : List (Chunk B D)) := L.flatMap Chunk.p

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma flat_perm {A L : List (Chunk B D)} (h : A.Perm L) : (flat A).Perm (flat L) :=
  (h.map Chunk.p).flatten

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma join_perm (z : V) (u : B.Adj X.a z) (v : B.Adj Y.a z)
    (L : List (Chunk B D)) :
    (flat (join X Y z u v :: L)).Perm (z :: flat (X :: Y :: L)) := by
  simp only [flat, List.flatMap_cons,join, List.append_assoc,List.cons_append]
  exact List.perm_middle.trans
    (List.Perm.cons z ((List.reverse_perm X.p).append_right _))

end Chunk

open Chunk

def slots (A : List (V × V)) := A.flatMap (fun t => [t.1,t.2])

def See (B : SimpleGraph V) (e : V × V) (x y : V) :=
  (B.Adj x e.1 ∧ B.Adj y e.1) ∨ (B.Adj x e.2 ∧ B.Adj y e.2)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma choice3 {e : V × V} {x y z : V}
    (a : See B e x x) (b : See B e y y) (c : See B e z z) :
    See B e x y ∨ See B e x z ∨ See B e y z := by
  unfold See at *
  grind

variable {E : V → V → Prop}

def mixed (E : V → V → Prop) (L : List (Chunk B D)) :=
  (∀ X ∈ L, Pure E X) ∧ ¬ (∃ x, ∀ X ∈ L, E x X.a)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma mixed_perm {L L' : List (Chunk B D)} (p : L.Perm L') (h : mixed E L) : mixed E L' :=
  ⟨fun X hx => h.1 X (p.mem_iff.mpr hx), fun ⟨x,hx⟩ =>
    h.2 ⟨x,fun X hm => hx X (p.mem_iff.mp hm)⟩⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma mergeMixed (eq : Equivalence E) {X Y : Chunk B D} {L : List (Chunk B D)}
    (h : mixed E (X :: Y :: L)) (rel : E X.a Y.a)
    (z : V) (u : B.Adj X.a z) (v : B.Adj Y.a z) :
    mixed E (X.join Y z u v :: L) := by
  have e : E X.a X.b := h.1 X (by simp)
  have f : E Y.a Y.b := h.1 Y (by simp)
  constructor
  · intro P hp
    rcases List.mem_cons.mp hp with hP|hP
    · subst P
      exact eq.trans (eq.symm e) (eq.trans rel f)
    · exact h.1 _ (by simp [hP])
  · rintro ⟨x,hx⟩
    have a := eq.trans (hx _ (List.mem_cons_self ..)) (eq.symm e)
    apply h.2
    refine ⟨x,?_⟩
    simp only [List.forall_mem_cons]
    exact ⟨a,eq.trans a rel,fun P hm => hx P (List.mem_cons_of_mem _ hm)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma mergeApart {X Y : Chunk B D} {L : List (Chunk B D)}
    (h : (X :: Y :: L).Pairwise (Apart E))
    (z : V) (u : B.Adj X.a z) (v : B.Adj Y.a z) :
    (X.join Y z u v :: L).Pairwise (Apart E) := by
  simp only [List.pairwise_cons,List.forall_mem_cons] at h ⊢
  refine ⟨?_,h.2.2⟩
  intro P hp x hx y hy
  rcases hx with rfl|rfl
  · exact h.1.2 P hp _ (Or.inr rfl) _ hy
  · exact h.2.1 P hp _ (Or.inr rfl) _ hy

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma extract {A : Type} (Q : A → A → Prop) (L : List A) (h : ¬L.Pairwise Q) :
    ∃ X Y T, L.Perm (X :: Y :: T) ∧ ¬ Q X Y := by
  classical
  induction L with
  | nil => simp at h
  | cons X L ih =>
    by_cases hp : L.Pairwise Q
    · have bad : ¬ ∀ Y ∈ L, Q X Y := fun k => h (List.pairwise_cons.mpr ⟨k,hp⟩)
      push Not at bad
      obtain ⟨Y,m,q⟩ := bad
      exact ⟨X,Y,L.erase Y,.cons _ (List.perm_cons_erase m),q⟩
    · obtain ⟨Y,Z,T,p,q⟩ := ih hp
      exact ⟨Y,Z,X::T, (p.cons X).trans ((List.Perm.swap _ _ _).trans
        ((List.Perm.swap _ _ _).cons Y)),q⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma selectPair (eq : Equivalence E) {L : List (Chunk B D)} (sz : 3 ≤ L.length)
    (inv : mixed E L ∨ L.Pairwise (Apart E)) {e : V × V}
    (see : ∀ x ∈ D, ∀ y ∈ D, E x y → See B e x y) :
    ∃ X Y T, L.Perm (X :: Y :: T) ∧ See B e X.a Y.a ∧
      (∀ z u v, mixed E (X.join Y z u v :: T) ∨
        (X.join Y z u v :: T).Pairwise (Apart E)) := by
  by_cases ap : L.Pairwise (Apart E)
  · match L with
    | X :: Y :: Z :: T =>
      have h (P : Chunk B D) := see P.a P.first P.a P.first (eq.refl _)
      have takePair (A F : Chunk B D) (W : List (Chunk B D))
          (p : (X :: Y :: Z :: T).Perm (A :: F :: W)) (s : See B e A.a F.a) :
          ∀ z u v, mixed E (A.join F z u v :: W) ∨
            (A.join F z u v :: W).Pairwise (Apart E) := by
        have sym : ∀ {P Q : Chunk B D}, Apart E P Q → Apart E Q P :=
          fun {_ _} k x hx y hy z => k y hy x hx (eq.symm z)
        exact fun z u v => Or.inr (mergeApart ((p.pairwise_iff sym).mp ap) z u v)
      rcases choice3 (h X) (h Y) (h Z) with a|a|a
      · exact ⟨X,Y,Z::T,.refl _,a,takePair X Y _ (.refl _) a⟩
      · have p := (List.Perm.swap Z Y T).cons X
        exact ⟨X,Z,Y::T,p,a,takePair X Z _ p a⟩
      · have p := (List.Perm.swap Y X (Z::T)).trans ((List.Perm.swap Z X T).cons Y)
        exact ⟨Y,Z,X::T,p,a,takePair Y Z _ p a⟩
    | [] | [_] | [_,_] => simp at sz
  obtain ⟨X,Y,T,p,h⟩ := extract _ _ ap
  have m := mixed_perm p (inv.resolve_right ap)
  have ex : E X.a X.b := m.1 _ (by simp)
  have ey : E Y.a Y.b := m.1 _ (by simp)
  have rel : E X.a Y.a := by
    by_contra n
    apply h
    intro a ha b hb hab
    have ax : E X.a a := ha.elim (fun e => e ▸ eq.refl _) (fun e => e.symm ▸ ex)
    have byy : E Y.a b := hb.elim (fun e => e ▸ eq.refl _) (fun e => e.symm ▸ ey)
    exact n (eq.trans ax (eq.trans hab (eq.symm byy)))
  exact ⟨X,Y,T,p,see _ X.first _ Y.first rel,fun z u v => Or.inl (mergeMixed eq m rel z u v)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma finalApart (eq : Equivalence E) (X Y : Chunk B D)
    (inv : mixed E [X,Y] ∨ [X,Y].Pairwise (Apart E)) : Apart E X Y := by
  rcases inv with h|h
  · have ex : E X.a X.b := h.1 _ (by simp)
    have ey : E Y.a Y.b := h.1 _ (by simp)
    intro x hx y hy e
    have ax : E X.a x := hx.elim (fun e => e ▸ eq.refl _) (fun e => e.symm ▸ ex)
    have byy : E Y.a y := hy.elim (fun e => e ▸ eq.refl _) (fun e => e.symm ▸ ey)
    apply h.2
    refine ⟨X.a,?_⟩
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
    exact ⟨eq.refl _,eq.trans ax (eq.trans e (eq.symm byy))⟩
  · exact (List.pairwise_cons.mp h).1 Y (by simp)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma cycleOfList {L : List V} {S : Finset V} {x y : V} (nd : L.Nodup)
    (sub : ∀ z ∈ L, z ∈ S) (a : L.head? = some x) (b : L.getLast? = some y)
    (ch : L.IsChain B.Adj) (e : B.Adj y x) : Occurs B S L.length := by
  have pos : 0 < L.length := by cases L <;> simp_all
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem pos] at a
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at b
  refine ⟨L.get,List.nodup_iff_injective_get.mp nd,
    fun i => sub _ (List.get_mem ..),?_⟩
  intro i
  change B.Adj L[i.val] L[(next i).val]
  by_cases h : i.val+1 < L.length
  · simpa only [next_val_of_lt h] using ch.getElem i.val h
  · have r : (next i).val = 0 := next_val_of_last (by omega)
    have s : i.val = L.length - 1 := by omega
    simpa only [s,r,Option.some.inj a,Option.some.inj b] using e

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma complete (eq : Equivalence E) {L : List (Chunk B D)} {A : List (V × V)}
    {S : Finset V} (sz : L.length = A.length + 2)
    (nd : (slots A ++ flat L).Nodup) (sub : ∀ z ∈ slots A ++ flat L, z ∈ S)
    (inv : mixed E L ∨ L.Pairwise (Apart E))
    (see : ∀ e ∈ A, ∀ x ∈ D, ∀ y ∈ D, E x y → See B e x y)
    (cross : ∀ x ∈ D, ∀ y ∈ D, ¬ E x y → B.Adj x y) :
    Occurs B S ((flat L).length + A.length) := by
  induction A generalizing L with
  | nil =>
    match L with
    | [X,Y] =>
      have ap := finalApart eq X Y inv
      have u := cross X.b X.last Y.a Y.first (ap _ (.inr rfl) _ (.inl rfl))
      have v := cross Y.b Y.last X.a X.first
        (fun r => ap _ (.inl rfl) _ (.inr rfl) (eq.symm r))
      simp only [slots,List.flatMap_nil,List.nil_append,flat,List.flatMap_cons,
        List.append_nil,List.length_nil,Nat.add_zero] at nd sub ⊢
      exact cycleOfList nd sub (by rw [List.head?_append_of_ne_nil _ X.ne,X.start])
        (by rw [List.getLast?_append_of_ne_nil _ Y.ne,Y.finish])
        (X.chain.append Y.chain (by simpa [X.finish,Y.start] using u)) v
    | [] | [_] | _ :: _ :: _ :: _ => simp at sz
  | cons e A ih =>
    obtain ⟨X,Y,T,p,h,next⟩ := selectPair eq (L:=L) (by simp at sz; omega)
      inv (see e (by simp))
    obtain ⟨z,hz,u,v⟩ : ∃ z ∈ [e.1,e.2], B.Adj X.a z ∧ B.Adj Y.a z := by
      rcases h with ⟨a,b⟩|⟨a,b⟩
      · exact ⟨_,by simp,a,b⟩
      · exact ⟨_,by simp,a,b⟩
    let M := X.join Y z u v :: T
    have pm : (flat M).Perm (z :: flat L) :=
      (join_perm X Y z u v T).trans ((flat_perm p.symm).cons z)
    have pm' := (pm.append_left (slots A)).trans List.perm_middle
    have ss : (z :: (slots A ++ flat L)).Sublist (slots (e :: A) ++ flat L) := by
      simp only [slots,List.flatMap_cons,List.append_assoc]
      exact (List.singleton_sublist.mpr hz).append (List.Sublist.refl _)
    have q : M.length = A.length+2 := by
      have := p.length_eq
      simp only [M,List.length_cons] at this sz ⊢; omega
    have t := ih q (pm'.nodup_iff.mpr (nd.sublist ss))
      (fun x hx => sub x (ss.subset (pm'.mem_iff.mp hx))) (next z u v)
      (fun x hx => see x (List.mem_cons_of_mem _ hx))
    have len := pm.length_eq
    rw [List.length_cons] at len
    rwa [List.length_cons,show (flat L).length + (A.length+1) = (flat M).length + A.length by omega]

variable {S : Finset V} {h : ℕ}

def Chunk.single (B : SimpleGraph V) (D : Finset V) (x : ↥D) : Chunk B D :=
  ⟨[x.val],x.val,x.val,rfl,rfl,x.property,x.property,by simp⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma detached (eq : Equivalence E) {A : List (V × V)} (len : A.length = h)
    (nd : (slots A).Nodup) (sub : ∀ z ∈ slots A, z ∈ S ∧ z ∉ D)
    (inc : D ⊆ S) (big : h+2 ≤ #D)
    (sep : ∃ x ∈ D, ∃ y ∈ D, ¬ E x y)
    (see : ∀ e ∈ A, ∀ x ∈ D, ∀ y ∈ D, E x y → See B e x y)
    (cross : ∀ x ∈ D, ∀ y ∈ D, ¬ E x y → B.Adj x y) :
    Occurs B S (2*h+2) := by
  classical
  obtain ⟨x,hx,y,hy,no⟩ := sep
  have mk : ({x,y} : Finset V) ⊆ D := insert_subset hx (singleton_subset_iff.mpr hy)
  have lim : #({x,y} : Finset V) ≤ h+2 :=
    (card_insert_le x {y}).trans (by simp)
  obtain ⟨U,xy,ud,cu⟩ := exists_subsuperset_card_eq mk lim big
  let f : ↥U → ↥D := fun z => ⟨z.val,ud z.property⟩
  let L := U.attach.toList.map (fun z => Chunk.single B D (f z))
  have flatEq : flat L = U.attach.toList.map (fun z => z.val) := by
    simp [L,flat,Chunk.single,f,List.flatMap_map]
  have cp : (flat L).length = h+2 := by simp [flatEq,cu]
  have md (z : V) : z ∈ flat L ↔ z ∈ U := by simp [flatEq]
  have dL : (flat L).Nodup := by
    rw [flatEq]
    exact (nodup_toList _).map (fun {_ _} e => Subtype.ext e)
  have dz := nd.append dL (fun z hz hm => (sub z hz).2 (ud ((md z).mp hm)))
  have sl : ∀ z ∈ slots A ++ flat L, z ∈ S := by
    intro z hz
    exact (List.mem_append.mp hz).elim (fun e => (sub z e).1)
      (fun e => inc (ud ((md z).mp e)))
  have mix : mixed E L := by
    constructor
    · intro X hm
      obtain ⟨z,_,rfl⟩ := List.mem_map.mp hm
      exact eq.refl _
    · rintro ⟨z,hz⟩
      have aux (u : V) (hu : u ∈ U) : E z u :=
        hz (Chunk.single B D (f ⟨u,hu⟩))
          (List.mem_map.mpr ⟨⟨u,hu⟩,by simp,rfl⟩)
      exact no (eq.trans (eq.symm (aux x (xy (by simp)))) (aux y (xy (by simp))))
  have result := complete eq (L:=L) (A:=A) (by simp [L,len,cu]) dz sl (.inl mix) see cross
  rwa [cp,len,show h+2+h = 2*h+2 by omega] at result

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma matching {n : ℕ} {f : Fin n → V} (fi : Function.Injective f)
    (le : 2*h ≤ n) :
    ∃ A : List (V × V), A.length = h ∧ (slots A).Nodup ∧
      (∀ e ∈ A, ∃ i : Fin n, e = (f i, f (next i))) := by
  induction h with
  | zero => exact ⟨[],rfl,by simp [slots],by simp⟩
  | succ h ih =>

    clear ih
    let q : ℕ → V := fun i => f ⟨i % n,Nat.mod_lt _ (by omega)⟩
    have aux (k : ℕ) (hk : 2*k ≤ n) :
        ∃ A : List (V × V), A.length = k ∧ (slots A).Nodup ∧
          (∀ z ∈ slots A, ∃ i < 2*k, z = q i) ∧
          (∀ e ∈ A, ∃ i : Fin n, e = (f i, f (next i))) := by
      induction k with
      | zero => exact ⟨[],rfl,by simp [slots],by simp [slots],by simp⟩
      | succ k ih =>
        obtain ⟨A,l,d,s,t⟩ := ih (by omega)
        have qi (i j : ℕ) (hi : i < n) (hj : j < n) (e : q i = q j) : i = j := by
          have r := congrArg Fin.val (fi e)
          change i % n = j % n at r
          simpa [Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] using r
        have fr (i : ℕ) (lo : 2*k ≤ i) (hi : i < n) : q i ∉ slots A := by
          intro m
          obtain ⟨j,hj,e⟩ := s _ m
          have := qi i j hi (by omega) e
          omega
        refine ⟨(q (2*k),q (2*k+1)) :: A,by simp [l],?_,?_,?_⟩
        · have ne : q (2*k) ≠ q (2*k+1) :=
            fun e => Nat.ne_of_lt (Nat.lt_succ_self _) (qi _ _ (by omega) (by omega) e)
          exact List.nodup_cons.mpr ⟨fun t => (List.mem_cons.mp t).elim ne (fr _ le_rfl (by omega)),
            List.nodup_cons.mpr ⟨fr _ (by omega) (by omega),d⟩⟩
        · intro z hz
          change z ∈ q (2*k) :: q (2*k+1) :: slots A at hz
          simp only [List.mem_cons] at hz
          rcases hz with rfl|rfl|m
          · exact ⟨_,by omega,rfl⟩
          · exact ⟨_,by omega,rfl⟩
          obtain ⟨i,hi,e⟩ := s _ m
          exact ⟨i,by omega,e⟩
        · intro e he
          rcases List.mem_cons.mp he with rfl|m
          · refine ⟨⟨2*k,by omega⟩,?_⟩
            have u : q (2*k) = f ⟨2*k,by omega⟩ :=
              congrArg f (Fin.ext (Nat.mod_eq_of_lt (by omega)))
            rw [u]; rfl
          exact t e m
    obtain ⟨A,a,b,_,d⟩ := aux _ le
    exact ⟨A,a,b,d⟩

def PathOn (R : SimpleGraph V) (D : Finset V) (x y : V) (P : List V) :=
  P.Nodup ∧ (∀ z ∈ P, z ∈ D) ∧ P.IsChain R.Adj ∧ P.head? = some x ∧ P.getLast? = some y

def restricted (R : SimpleGraph V) (D : Finset V) : SimpleGraph V where
  Adj x y := R.Adj x y ∧ x ∈ D ∧ y ∈ D
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma connectedPath {x y : V} (hx : x ∈ D) (h : (restricted R D).Reachable x y) :
    ∃ P, PathOn R D x y P := by
  obtain ⟨p,hp⟩ := h.exists_isPath
  refine ⟨p.support,hp.support_nodup,?_,p.isChain_adj_support.imp (fun {_ _} e => e.1),
    by rw [List.head?_eq_some_head p.support_ne_nil,p.head_support],
    by rw [List.getLast?_eq_some_getLast p.support_ne_nil,p.getLast_support]⟩
  clear hp h
  induction p with
  | nil => simpa
  | cons e p ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl|m
    · exact hx
    · exact ih e.2.2 z m

structure Ring (R : SimpleGraph V) (S D : Finset V) (n : ℕ) (f : Fin n → V) : Prop where
  low : 2 ≤ n
  inj : Function.Injective f
  mem : ∀ i, f i ∈ S
  out : ∀ i, f i ∉ D
  sub : D ⊆ S
  step : ∀ i, R.Adj (f i) (f (next i))
  longest : ∀ t, Occurs R S t → t ≤ n

variable {n : ℕ} {f : Fin n → V}

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma arc [NeZero n] (F : Ring R S D n f) (a : Fin n) (q : ℕ) (le : q < n)
    {P : List V} {x y : V} (p : PathOn R D x y P)
    (start : R.Adj (f (a + Fin.ofNat n q)) x) (endp : R.Adj y (f a)) :
    q+1+P.length ≤ n := by
  let g := fun i : Fin (q+1) => f (a+Fin.ofNat n i.val)
  let L := List.ofFn g
  have nl : L.length = q+1 := List.length_ofFn
  have iL : L.Nodup := by
    refine List.nodup_ofFn.mpr (fun i j eq => Fin.ext ?_)
    have e := congrArg Fin.val (add_left_cancel (F.inj eq))
    change i.val % n = j.val % n at e
    simpa [Nat.mod_eq_of_lt (show i.val < n by omega),
      Nat.mod_eq_of_lt (show j.val < n by omega)] using e
  have lmem : ∀ z ∈ L, z ∈ S ∧ z ∉ D := by
    intro z hz
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
    exact ⟨F.mem _,F.out _⟩
  have cL : L.IsChain R.Adj := by
    apply List.isChain_iff_getElem.mpr
    intro i hi
    rw [List.getElem_ofFn, List.getElem_ofFn]
    have e := F.step (a+Fin.ofNat n i)
    rw [next_eq_add_one F.low,add_assoc, ← EvenCore.ofSucc F.low] at e
    exact e
  have hL : L.head? = some (f a) := by
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega), List.getElem_ofFn]
    change some (f (a+0)) = _
    simp
  have tL : L.getLast? = some (f (a+Fin.ofNat n q)) := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega),List.getElem_ofFn]
    change some (f (a+Fin.ofNat n (L.length-1))) = _
    simp [nl]
  have non : P ≠ [] := fun e => by have := p.2.2.2.1; simp [e] at this
  have path := cL.append p.2.2.1 (by simpa [tL,p.2.2.2.1] using start)
  have nd := iL.append p.1 (fun z hz hm => (lmem z hz).2 (p.2.1 z hm))
  have e := cycleOfList (S:=S) nd (fun z hz =>
      (List.mem_append.mp hz).elim (fun m => (lmem z m).1) (fun m => F.sub (p.2.1 z m)))
      (by rw [List.head?_append_of_ne_nil _ (by intro a; simp [a] at nl),hL])
      (by rw [List.getLast?_append_of_ne_nil _ non,p.2.2.2.2]) path endp
  simpa only [List.length_append,nl] using F.longest _ e

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma noBridge (F : Ring R S D n f) (i : Fin n) {x y : V} (hx : x ∈ D)
    (h : (restricted R D).Reachable x y)
    (a : R.Adj (f i) x) (b : R.Adj (f (next i)) y) : False := by
  have low := F.low
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨P,p⟩ := connectedPath hx h
  have e : next i + Fin.ofNat n (n-1) = i := by
    rw [next_eq_add_one low, add_assoc, add_comm (1 : Fin n), ← EvenCore.ofSucc low,
      Nat.sub_add_cancel (by omega),Fin.ofNat_self,add_zero]
  have t := arc F (next i) (n-1) (by omega) p (by rw [e]; exact a) b.symm
  have l : P ≠ [] := fun eq => by have := p.2.2.2.1; simp [eq] at this
  have := List.length_pos_of_ne_nil l
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma common (F : Ring R S D n f)
    (pal : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → R.Adj x y ∨ B.Adj x y)
    (i : Fin n) (x : V) (hx : x ∈ D) (y : V) (hy : y ∈ D)
    (h : (restricted R D).Reachable x y) : See B (f i, f (next i)) x y := by
  have col (j : Fin n) (z : V) (hz : z ∈ D) :=
    pal _ (F.sub hz) _ (F.mem j) (fun e => F.out j (e ▸ hz))
  have u := noBridge F i hx h
  have v := noBridge F i hy h.symm
  have w := noBridge F i hx (.refl _)
  have t := noBridge F i hy (.refl _)
  rcases col i x hx with rx | bx
  · exact Or.inr ⟨(col _ x hx).resolve_left (fun a => w rx.symm a.symm),
      (col _ y hy).resolve_left (fun a => u rx.symm a.symm)⟩
  rcases col i y hy with ry | byy
  · exact Or.inr ⟨(col _ x hx).resolve_left (fun a => v ry.symm a.symm),
      (col _ y hy).resolve_left (fun a => t ry.symm a.symm)⟩
  exact Or.inl ⟨bx,byy⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem disconnected (F : Ring R S D n f)
    (pal : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → R.Adj x y ∨ B.Adj x y)
    (big : n/2 + 2 ≤ #D)
    (sep : ∃ x ∈ D, ∃ y ∈ D, ¬(restricted R D).Reachable x y) :
    Occurs B S (2*(n/2)+2) := by
  let H := restricted R D
  obtain ⟨A,len,nd,ed⟩ := matching F.inj (show 2*(n/2) ≤ n by omega)
  have eq : Equivalence H.Reachable := ⟨fun _ => .rfl, fun h => h.symm, fun h t => h.trans t⟩
  refine detached eq len nd ?_ F.sub big sep ?_ ?_
  · intro z hz
    obtain ⟨e,he,m⟩ := List.mem_flatMap.mp hz
    obtain ⟨i,rfl⟩ := ed e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl <;> exact ⟨F.mem _,F.out _⟩
  · intro e he
    obtain ⟨i,rfl⟩ := ed e he
    exact common F pal i
  · intro x hx y hy ne
    have xy : x ≠ y := fun e => ne (e ▸ .rfl)
    exact (pal _ (F.sub hx) _ (F.sub hy) xy).resolve_left
      (fun r => ne (SimpleGraph.Adj.reachable (G:=H) (show H.Adj x y from ⟨r,hx,hy⟩)))

variable [DecidableEq V]

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma alternating {A : Finset V} (sub : A ⊆ S) (ds : D ⊆ S) (dis : Disjoint A D)
    (complete : ∀ x ∈ D, ∀ y ∈ A, B.Adj x y)
    {P : List V} {x y : V} (nd : P.Nodup)
    (mem : ∀ z ∈ P, z ∈ S) (start : P.head? = some x) (finish : P.getLast? = some y)
    (chain : P.IsChain B.Adj) (xd : x ∈ D) (yd : y ∈ D)
    (t : ℕ) (ha : t+1 ≤ #(A \ P.toFinset)) (hd : t ≤ #(D \ P.toFinset)) :
    Occurs B S (P.length + 2*t + 1) := by
  induction t generalizing P y with
  | zero =>
    obtain ⟨a,am⟩ := Finset.card_pos.mp ha
    obtain ⟨a1,a2⟩ := mem_sdiff.mp am
    have ne : P ≠ [] := fun e => by simp [e] at start
    have f : a ∉ P := by simpa using a2
    have path : (a :: P).IsChain B.Adj := chain.cons (by
      simpa [start] using (complete _ xd _ a1).symm)
    have last : (a :: P).getLast? = some y := by simp [List.getLast?_cons,finish]
    have h := cycleOfList (S:=S) (List.nodup_cons.mpr ⟨f,nd⟩)
      (fun z hz => (List.mem_cons.mp hz).elim (fun e => e ▸ sub a1) (fun m => mem _ m))
      rfl last path (complete _ yd _ a1)
    simpa using h
  | succ t ih =>
    obtain ⟨a,am⟩ := card_pos.mp (show 0 < #(A \ P.toFinset) by omega)
    obtain ⟨z,zm⟩ := card_pos.mp (show 0 < #(D \ P.toFinset) by omega)
    obtain ⟨a1,a2⟩ := mem_sdiff.mp am
    obtain ⟨z1,z2⟩ := mem_sdiff.mp zm
    have za : z ≠ a := (complete _ z1 _ a1).ne
    let Q := P ++ [a,z]
    have nq : Q.Nodup := by
      apply List.nodup_append.mpr
      refine ⟨nd,by simp [Ne.symm za],?_⟩
      simp only [List.mem_toFinset] at a2 z2
      simp; grind
    have mq : ∀ v ∈ Q, v ∈ S := by
      intro v m
      rcases List.mem_append.mp m with m | m
      · exact mem _ m
      simp at m; rcases m with rfl|rfl
      · exact sub a1
      · exact ds z1
    have bq : Q.head? = some x := by simp [Q,List.head?_append,start]
    have eq : Q.getLast? = some z := by simp [Q]
    have cq : Q.IsChain B.Adj := chain.append
      (by simp [(complete _ z1 _ a1).symm]) (by simpa [finish] using complete _ yd _ a1)
    have ua : A \ Q.toFinset = (A \ P.toFinset).erase a := by
      have dz := Finset.disjoint_left.mp dis
      ext v; simp only [Q,mem_sdiff,List.mem_toFinset,List.mem_append,List.mem_cons,
        List.not_mem_nil,mem_erase]; grind
    have uz : D \ Q.toFinset = (D \ P.toFinset).erase z := by
      have dz := Finset.disjoint_left.mp dis
      ext v; simp only [Q,mem_sdiff,List.mem_toFinset,List.mem_append,List.mem_cons,
        List.not_mem_nil,mem_erase]; grind
    have h := ih nq mq bq eq cq z1 (by rw [ua,card_erase_of_mem am]; omega)
      (by rw [uz,card_erase_of_mem zm]; omega)
    rwa [show P.length + 2*(t+1) + 1 = Q.length + 2*t + 1 by simp [Q]; omega]

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma biclique {A : Finset V} (sub : A ⊆ S) (ds : D ⊆ S) (dis : Disjoint A D)
    (complete : ∀ x ∈ D, ∀ y ∈ A, B.Adj x y) (ha : h+1 ≤ #A) (hd : h+1 ≤ #D) :
    Occurs B S (2*h+2) := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < #D by omega)
  have out : x ∉ A := fun m => Finset.disjoint_left.mp dis m hx
  have e := alternating sub ds dis complete (P:=[x]) (by simp)
    (by simpa using ds hx) rfl rfl (by simp) hx hx h
    (by simpa [sdiff_singleton_eq_erase,erase_eq_of_notMem out] using ha)
    (by simp [sdiff_singleton_eq_erase,card_erase_of_mem hx]; omega)
  rwa [show 2*h+2 = [x].length+2*h+1 by simp; omega]

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma twoBlue {A : Finset V} (sub : A ⊆ S) (ds : D ⊆ S) (dis : Disjoint A D)
    (complete : ∀ x ∈ D, ∀ y ∈ A, B.Adj x y) (ha : h ≤ #A) (hd : h+2 ≤ #D) (hp : 1 ≤ h)
    {x y z : V} (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D)
    (ne : x ≠ z) (u : B.Adj x y) (v : B.Adj y z) :
    Occurs B S (2*h+2) := by
  let P := [x,y,z]
  have nd : P.Nodup := by simp [P,u.ne,v.ne,ne]
  have pd : P.toFinset ⊆ D := by simp [P];exact insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz))
  have pa : A \ P.toFinset = A := sdiff_eq_self_of_disjoint (dis.mono_right pd)
  have e := alternating sub ds dis complete nd
    (fun _ m => ds (pd (List.mem_toFinset.mpr m))) rfl rfl (by simp [P,u,v]) hx hz (h-1)
    (by rw [pa];omega)
    (by rw [card_sdiff_of_subset pd,List.toFinset_card_of_nodup nd]; simp [P];omega)
  rwa [show 2*h+2 = P.length+2*(h-1)+1 by simp [P]; omega]

def Thin (R : SimpleGraph V) (D : Finset V) :=
  ∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, x ≠ y → x ≠ z → ¬ R.Adj x y → ¬ R.Adj x z → y = z

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma redPath {D : Finset V} {h : ℕ} (th : Thin R D) (len : 3 ≤ h) (big : h+2 ≤ #D)
    {x y : V} (hx : x ∈ D) (hy : y ∈ D) (ne : x ≠ y) :
    ∃ P, PathOn R D x y P ∧ P.length = h := by
  classical
  have step : ∃ z ∈ D, z ≠ x ∧ z ≠ y ∧ R.Adj x z ∧ R.Adj y z := by
    let W := (D.erase x).erase y
    have wy : y ∈ D.erase x := mem_erase.mpr ⟨ne.symm,hy⟩
    have low : 3 ≤ #W := by unfold W; rw [card_erase_of_mem wy,card_erase_of_mem hx]; omega
    let A := W.filter (fun z => ¬ R.Adj x z)
    let B := W.filter (fun z => ¬ R.Adj y z)
    have ex (z : V) (hz : z ∈ W) : z ∈ D ∧ z ≠ x ∧ z ≠ y := by
      simp only [W,mem_erase] at hz; exact ⟨hz.2.2,hz.2.1,hz.1⟩
    have one (v : V) (hv : v ∈ D) (a : ∀ z ∈ W, z ≠ v) :
        #(W.filter fun z => ¬ R.Adj v z) ≤ 1 := by
      apply card_le_one.mpr
      intro r hr s hs
      obtain ⟨ar,nr⟩ := mem_filter.mp hr
      obtain ⟨as',ns⟩ := mem_filter.mp hs
      exact th v hv _ (ex _ ar).1 _ (ex _ as').1 (a _ ar).symm (a _ as').symm nr ns
    have a : #A ≤ 1 := one _ hx (fun _ u => (ex _ u).2.1)
    have b : #B ≤ 1 := one _ hy (fun _ u => (ex _ u).2.2)
    have c := card_union_le A B
    obtain ⟨z,hz,no⟩ := exists_mem_notMem_of_card_lt_card (show #(A ∪ B) < #W by omega)
    have m := ex _ hz
    simp [A,B,hz] at no
    exact ⟨z,m.1,m.2.1,m.2.2,no⟩
  obtain ⟨z,hz,nx,ny,xz,yz⟩ := step
  by_cases e : h = 3
  · exact ⟨[x,z,y],⟨by simp [nx.symm,ne,ny],by simp [hx,hz,hy],by simp [xz,yz.symm],
      rfl,rfl⟩,e.symm⟩
  have th' : Thin R (D.erase x) := fun a ha b hb c hc =>
    th a (mem_of_mem_erase ha) b (mem_of_mem_erase hb) c (mem_of_mem_erase hc)
  obtain ⟨P,⟨dp,mp,cp,s,t⟩,sz⟩ :=
    redPath (D:=D.erase x) (h:=h-1) th' (by omega) (by rw [card_erase_of_mem hx];omega)
      (mem_erase.mpr ⟨nx,hz⟩) (mem_erase.mpr ⟨ne.symm,hy⟩) ny
  have np : x ∉ P := fun m => notMem_erase _ _ (mp x m)
  refine ⟨x::P,⟨List.nodup_cons.mpr ⟨np,dp⟩,?_,cp.cons (by simpa [s] using xz),rfl,
    by simp [List.getLast?_cons,t]⟩,by simp [sz];omega⟩
  intro w hw
  rcases List.mem_cons.mp hw with rfl|m
  · exact hx
  · exact mem_of_mem_erase (mp _ m)
termination_by h

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma oppositeArcs (F : Ring R S D n f) (th : Thin R D) (big : n/2+2 ≤ #D)
    (extra : 5 ≤ #D) (ev : n % 2 = 0) {i j : Fin n} (ij : i ≠ j)
    {x y : V} (hx : x ∈ D) (hy : y ∈ D) (ne : x ≠ y)
    (a : R.Adj (f i) x) (b : R.Adj (f j) y) : False := by
  have low := F.low
  let _ : NeZero n := ⟨by omega⟩
  have bound (u v : Fin n) (_uv : u ≠ v) {z w : V} (zm : z ∈ D) (wm : w ∈ D)
      (zw : z ≠ w) (uz : R.Adj (f u) z) (vw : R.Adj (f v) w) :
      (u-v).val < n/2 := by
    obtain ⟨P,p,s⟩ := redPath (h:=max 3 (n/2)) th (by omega) (by omega) zm wm zw
    have r : v + Fin.ofNat n (u-v).val = u := by
      have e : Fin.ofNat n (u-v).val = u-v :=
        Fin.ext (Nat.mod_eq_of_lt (u-v).isLt)
      rw [e, add_comm,sub_add_cancel]
    have e := arc F v (u-v).val (u-v).isLt p (by rw [r];exact uz) vw.symm
    omega
  have p := bound i j ij hx hy ne a b
  have q := bound j i ij.symm hy hx ne.symm b a
  have e : i-j+(j-i) = 0 := by rw [add_comm,← add_sub_assoc,sub_add_cancel,sub_self]
  have t := congrArg Fin.val e
  rw [Fin.val_add_eq_of_add_lt (by omega)] at t
  have z : (i-j).val = 0 := Nat.eq_zero_of_add_eq_zero_right t
  exact ij (sub_eq_zero.mp (Fin.ext z))

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma extend (F : Ring R S D n f)
    (pal : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → R.Adj x y ∨ B.Adj x y)
    (big : n/2+2 ≤ #D) (extra : 5 ≤ #D) (low : 3 ≤ n) :
    Occurs B S (2*(n/2)+2) := by
  classical
  let _ : NeZero n := ⟨by omega⟩
  by_cases sep : ∃ x ∈ D, ∃ y ∈ D, ¬(restricted R D).Reachable x y
  · exact disconnected F pal big sep
  have linked (x : V) (hx : x ∈ D) (y : V) (hy : y ∈ D) :
      (restricted R D).Reachable x y := Classical.byContradiction
        (fun h => sep ⟨x,hx,y,hy,h⟩)
  let J := univ.filter (fun i => ∀ x ∈ D, B.Adj x (f i))
  have nextJ (i : Fin n) (hi : i ∉ J) : next i ∈ J := by
    simp only [J,mem_filter,mem_univ,true_and] at hi ⊢
    push Not at hi
    obtain ⟨x,hx,nb⟩ := hi
    intro y hy
    exact (common F pal i x hx y hy (linked x hx y hy)).elim
      (fun h => False.elim (nb h.1)) (fun h => h.2)
  have size : n ≤ 2 * #J := by
    have step : (univ \ J).image next ⊆ J := by
      intro z hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      exact nextJ _ (mem_sdiff.mp hi).2
    have inj : Function.Injective (@next n) := by
      intro i j e
      rw [next_eq_add_one F.low,next_eq_add_one F.low] at e
      exact add_right_cancel e
    have a := card_le_card step
    rw [card_image_of_injective _ inj] at a
    have b := card_sdiff_add_card_eq_card (subset_univ J)
    rw [card_univ,Fintype.card_fin] at b
    omega
  let A := J.image f
  have sub : A ⊆ S := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact F.mem i
  have dis : Disjoint A D := by
    apply Finset.disjoint_left.mpr
    intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact F.out i
  have see : ∀ x ∈ D, ∀ y ∈ A, B.Adj x y := by
    intro x hx y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact (mem_filter.mp hi).2 x hx
  have ca : #A = #J := card_image_of_injective _ F.inj
  by_cases high : n/2 + 1 ≤ #A
  · exact biclique sub F.sub dis see high (by omega)
  have ev : n % 2 = 0 := by omega
  by_cases thin : Thin R D
  · obtain ⟨i,x,hx,red⟩ : ∃ i, ∃ x ∈ D, R.Adj (f i) x := by
      by_contra! absent
      have eq : J = univ := by
        ext i; simp only [J,mem_filter,mem_univ,true_and,iff_true]
        intro x hx
        exact (pal _ (F.sub hx) _ (F.mem i) (fun e => F.out i (e ▸ hx))).resolve_left
          (fun e => absent i x hx e.symm)
      rw [eq,card_univ,Fintype.card_fin] at ca; omega
    let A' := (univ.erase i).image f
    have inc : A' ⊆ S := by
      intro v hv
      obtain ⟨j,_,rfl⟩ := mem_image.mp hv
      exact F.mem j
    have dis' : Disjoint A' (D.erase x) := by
      apply Finset.disjoint_left.mpr
      intro v hv hz
      obtain ⟨j,_,rfl⟩ := mem_image.mp hv
      exact F.out j (mem_of_mem_erase hz)
    have ha : n/2+1 ≤ #A' := by
      unfold A'; rw [card_image_of_injective _ F.inj,card_erase_of_mem (mem_univ i),
        card_univ,Fintype.card_fin]; omega
    refine biclique inc ((erase_subset ..).trans F.sub) dis' ?_ ha
      (by rw [card_erase_of_mem hx];omega)
    intro y hy z hz
    obtain ⟨yne,ym⟩ := mem_erase.mp hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    exact (pal _ (F.sub ym) _ (F.mem j) (fun e => F.out j (e ▸ ym))).resolve_left
      (fun e => oppositeArcs F thin big extra ev (mem_erase.mp hj).1.symm hx ym yne.symm red e.symm)
  unfold Thin at thin
  push Not at thin
  obtain ⟨x,hx,y,hy,z,hz,xy,xz,nr,ns,yz⟩ := thin
  exact twoBlue sub F.sub dis see (by omega) big (by omega) hy hx hz yz
    ((pal _ (F.sub hx) _ (F.sub hy) xy).resolve_left nr).symm
    ((pal _ (F.sub hx) _ (F.sub hz) xz).resolve_left ns)

end Erdos556.Repair.TwoColour

namespace Erdos556.Repair.TwoColour
open Finset SimpleGraph Levels
variable {V : Type} {R B : SimpleGraph V} {n : ℕ} {S : Finset V}

def Tour (R : SimpleGraph V) (S : Finset V) (n : ℕ) (f : Fin n → V) :=
  Function.Injective f ∧ (∀ i, f i ∈ S) ∧ ∀ i, R.Adj (f i) (f (next i))

variable {f : Fin n → V}

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma rotated [NeZero n] (hl : 2 ≤ n) (t : Tour R S n f) (a : Fin n) :
    Tour R S n (fun i => f (a+i)) := by
  refine ⟨fun _ _ e => add_left_cancel (t.1 e),fun i => t.2.1 _,fun i => ?_⟩
  have h := t.2.2 (a+i)
  rw [next_eq_add_one hl, add_assoc, ← next_eq_add_one hl] at h
  exact h

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma indexed [NeZero n] (t : Tour R S n f)
    (w : ℕ → ℕ) {m : ℕ} (inside : ∀ i, i < m → w i < n)
    (inj : ∀ i j, i < m → j < m → w i = w j → i = j)
    (step : ∀ i, i+1 < m → B.Adj (f (Fin.ofNat n (w i))) (f (Fin.ofNat n (w (i+1)))))
    (close : B.Adj (f (Fin.ofNat n (w (m-1)))) (f (Fin.ofNat n (w 0)))) :
    Occurs B S m := by
  refine occurs_nat B (w:=fun i => f (Fin.ofNat n (w i))) (fun _ _ => t.2.1 _) ?_ step close
  intro i j hi hj e
  have a := congrArg Fin.val (t.1 e)
  change w i % n = w j % n at a
  rw [Nat.mod_eq_of_lt (inside i hi),Nat.mod_eq_of_lt (inside j hj)] at a
  exact inj _ _ hi hj a

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma unit [NeZero n] (hl : 2 ≤ n) (t : Tour R S n f) (i : ℕ) :
    R.Adj (f (Fin.ofNat n i)) (f (Fin.ofNat n (i+1))) := by
  rw [EvenCore.ofSucc hl,← next_eq_add_one hl]
  exact t.2.2 _

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma forced [NeZero n] {d : ℕ} (t : Tour R S n f)
    (pal : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → R.Adj x y ∨ B.Adj x y)
    (lo : 2 ≤ d) (hi : d < n)
    (no : ¬ Occurs R S (n-d+1)) (a : Fin n) : B.Adj (f a) (f (a+Fin.ofNat n d)) := by
  have nz : a ≠ a+Fin.ofNat n d := by
    intro e
    have k := congrArg Fin.val (add_left_cancel ((add_zero a).trans e))
    change 0 = d % n at k
    rw [Nat.mod_eq_of_lt hi] at k
    omega
  refine (pal _ (t.2.1 _) _ (t.2.1 _) (t.1.ne nz)).resolve_left ?_
  intro bad
  have h := rotated (by omega) t (a+Fin.ofNat n d)
  apply no
  refine indexed h (fun i => i) (fun i hi => by omega)
    (fun _ _ _ _ e => e) (fun i _ => unit (by omega) h i) ?_
  have e' : a + Fin.ofNat n d + Fin.ofNat n (n-d) = a := by
    rw [add_assoc,← EvenCore.ofAdd,show d+(n-d)=n by omega,Fin.ofNat_self,add_zero]
  change R.Adj (f (a + Fin.ofNat n d + Fin.ofNat n (n-d+1-1)))
    (f (a+Fin.ofNat n d + 0))
  rw [Nat.add_sub_cancel,e',add_zero]
  exact bad
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma doubled [NeZero n] (t : Tour R S n f) (odd : n % 2 = 1)
    (two : ∀ i : Fin n, B.Adj (f i) (f (i+Fin.ofNat n 2))) (a : Fin n) :
    Tour B S n (fun i => f (a + Fin.ofNat n (2*i.val))) := by
  have mod2 (i : Fin n) : (2*i.val) % n = if 2*i.val < n then 2*i.val else 2*i.val-n := by
    split
    · exact Nat.mod_eq_of_lt (by omega)
    · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_,fun _ => t.2.1 _,?_⟩
  · intro i j eq
    have e := congrArg Fin.val (add_left_cancel (t.1 eq))
    change (2*i.val) % n = (2*j.val) % n at e
    rw [mod2, mod2] at e
    apply Fin.ext
    split_ifs at e <;> omega
  · intro i
    have u := two (a+Fin.ofNat n (2*i.val))
    rw [add_assoc, ← EvenCore.ofAdd,show 2*i.val+2=2*(i.val+1) by omega] at u
    dsimp only
    by_cases h : i.val+1 < n
    · rw [next_val_of_lt h];exact u
    · rw [next_val_of_last (by omega)]
      rw [show i.val+1=n by omega,show 2*n=n+n by omega,EvenCore.ofAdd,
        Fin.ofNat_self,add_zero] at u
      exact u

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma reroute [NeZero n] (hl : 7 ≤ n) (t : Tour R S n f)
    (three : R.Adj (f 0) (f (Fin.ofNat n 3)))
    (four : R.Adj (f (Fin.ofNat n 1)) (f (Fin.ofNat n 5))) :
    Occurs R S (n-1) := by
  let w := fun i : ℕ => if i = 0 then 0 else if i < 4 then 4-i else i+1
  refine indexed t w (fun i hi => by unfold w; split_ifs <;> omega)
    (fun i j hi hj e => by unfold w at e; split_ifs at e <;> omega) ?_ ?_
  · intro i hi
    by_cases e : i = 0
    · subst i; exact three
    by_cases d : i < 3
    · have u := (unit (by omega) t (4-(i+1))).symm
      rw [show 4-(i+1)+1=4-i by omega] at u
      simpa [w,e,show i<4 by omega, show i+1<4 by omega] using u
    by_cases a : i = 3
    · subst i; exact four
    have u := unit (by omega) t (i+1)
    simpa [w,e,show ¬i<4 by omega, show ¬i+1<4 by omega] using u
  · have u := unit (by omega) t (n-1)
    rw [Nat.sub_add_cancel (by omega),Fin.ofNat_self] at u
    have z : w (n-1-1) = n-1 := by unfold w; split_ifs <;> omega
    rw [z];exact u

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma threeForced [NeZero n] (hl : 7 ≤ n) (t : Tour R S n f)
    (pal : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → R.Adj x y ∨ B.Adj x y)
    (two : ∀ i : Fin n, B.Adj (f i) (f (i+Fin.ofNat n 2)))
    (nor : ¬ Occurs R S (n-1)) (nob : ¬ Occurs B S (n-1))
    (even : n % 2 = 0 → ¬ Occurs R S (n-2))
    (a : Fin n) : B.Adj (f a) (f (a+Fin.ofNat n 3)) := by
  by_cases e : n % 2 = 0
  · exact forced t pal (by decide : 2 ≤ 3) (by omega)
      (by rw [show n-3+1=n-2 by omega];exact even e) _
  have d := doubled t (by omega) two (a+Fin.ofNat n 1)
  have four := forced d (B:=R) (fun x hx y hy e => (pal x hx y hy e).symm)
    (by decide : 2 ≤ 2) (by omega) (by rw [show n-2+1=n-1 by omega];exact nob) 0
  have fm : (Fin.ofNat n 2).val = 2 := Nat.mod_eq_of_lt (by omega)
  simp only [Fin.val_zero,Nat.mul_zero,zero_add,fm] at four
  have four' : R.Adj (f (a+Fin.ofNat n 1)) (f (a+Fin.ofNat n 5)) := by
    change R.Adj (f (a+Fin.ofNat n 1+0)) (f (a+Fin.ofNat n 1+Fin.ofNat n 4)) at four
    rw [add_zero,add_assoc,← EvenCore.ofAdd] at four
    exact four
  have ne : a ≠ a+Fin.ofNat n 3 := by
    intro q
    have u := congrArg Fin.val (add_left_cancel ((add_zero a).trans q))
    change 0 = 3 % n at u
    rw [Nat.mod_eq_of_lt (by omega)] at u
    contradiction
  refine (pal _ (t.2.1 _) _ (t.2.1 _) (t.1.ne ne)).resolve_left (fun q => nor ?_)
  apply reroute hl (rotated (by omega) t a) _ four'
  simpa using q

def Close (n i j : ℕ) :=
  i+2=j ∨ i+2=j+n ∨ i+3=j ∨ i+3=j+n ∨
  j+2=i ∨ j+2=i+n ∨ j+3=i ∨ j+3=i+n

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma viaChord [NeZero n]
    (two : ∀ i : Fin n, B.Adj (f i) (f (i+Fin.ofNat n 2)))
    (three : ∀ i : Fin n, B.Adj (f i) (f (i+Fin.ofNat n 3)))
    {i j : ℕ} (h : Close n i j) :
    B.Adj (f (Fin.ofNat n i)) (f (Fin.ofNat n j)) := by
  have edge (s t d : ℕ) (hd : d = 2 ∨ d = 3) (st : s+d = t ∨ s+d = t+n) :
      B.Adj (f (Fin.ofNat n s)) (f (Fin.ofNat n t)) := by
    have e : Fin.ofNat n s + Fin.ofNat n d = Fin.ofNat n t := by
      rw [← EvenCore.ofAdd]
      rcases st with e|e
      · rw [e]
      · rw [e,EvenCore.ofAdd,Fin.ofNat_self,add_zero]
    rw [←e]
    rcases hd with rfl|rfl
    · exact two _
    · exact three _
  rcases h with a|a|a|a|a|a|a|a
  · exact edge i j 2 (.inl rfl) (.inl a)
  · exact edge i j 2 (.inl rfl) (.inr a)
  · exact edge i j 3 (.inr rfl) (.inl a)
  · exact edge i j 3 (.inr rfl) (.inr a)
  · exact (edge j i 2 (.inl rfl) (.inl a)).symm
  · exact (edge j i 2 (.inl rfl) (.inr a)).symm
  · exact (edge j i 3 (.inr rfl) (.inl a)).symm
  · exact (edge j i 3 (.inr rfl) (.inr a)).symm

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma chordsCycle [NeZero n] (hl : 7 ≤ n) (t : Tour R S n f)
    (two : ∀ i : Fin n, B.Adj (f i) (f (i+Fin.ofNat n 2)))
    (three : ∀ i : Fin n, B.Adj (f i) (f (i+Fin.ofNat n 3))) :
    Occurs B S (n-1) := by
  by_cases e : n % 2 = 0
  · let w := fun i : ℕ => if i=0 then 0 else if 2*i < n then n-2*i else 2*n-1-2*i
    refine indexed t w (fun i hi => by unfold w; split_ifs <;> omega)
      (fun i j hi hj eq => by unfold w at eq; split_ifs at eq <;> omega) ?_ ?_
    · intro i hi; apply viaChord two three
      unfold Close w; split_ifs <;> first | contradiction | omega
    · apply viaChord two three
      unfold Close w; split_ifs <;> omega
  · let w := fun i : ℕ => if i=0 then 0 else if i = 1 then 3 else
      if 2*i+1 < n then 2*i+2 else if 2*i+1 = n then 1 else if i = n-2 then 2 else 2*n-1-2*i
    refine indexed t w (fun i hi => by unfold w; split_ifs <;> omega)
      (fun i j hi hj eq => by unfold w at eq; split_ifs at eq <;> omega) ?_ ?_
    · intro i hi; apply viaChord two three
      unfold Close w; split_ifs <;> first | contradiction | omega
    · apply viaChord two three
      unfold Close w; split_ifs <;> omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem shorten (hl : 7 ≤ n) (cycle : Occurs R S n)
    (pal : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → R.Adj x y ∨ B.Adj x y) :
    Occurs R S (n-1) ∨ Occurs B S (n-1) ∨ (n % 2 = 0 ∧ Occurs R S (n-2)) := by
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨u,ui,um,us⟩ := cycle
  have t : Tour R S n u := ⟨ui,um,us⟩
  by_contra! bad
  have two := forced t pal (by decide : 2 ≤ 2) (by omega)
    (by rw [show n-2+1=n-1 by omega]; exact bad.1)
  exact bad.2.1 (chordsCycle hl t two (threeForced hl t pal two bad.1 bad.2.1 bad.2.2))

end Erdos556.Repair.TwoColour

namespace Erdos556.Repair.TwoColour
open Finset SimpleGraph Levels
variable {V : Type} {R B : SimpleGraph V} {k n : ℕ} {S : Finset V}

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma triangle {x y z : V} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (xy : R.Adj x y) (yz : R.Adj y z) (zx : R.Adj z x) :
    Occurs R S 3 := by
  exact cycleOfList (L:=[x,y,z]) (by simp [xy.ne,yz.ne,zx.ne.symm]) (by simp [hx,hy,hz])
    rfl rfl (by simp [xy,yz]) zx

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma starTriangle (pal : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → R.Adj x y ∨ B.Adj x y)
    {x : V} (hx : x ∈ S) {D : Finset V} (sub : D ⊆ S) (size : 2 < #D)
    (star : ∀ z ∈ D, R.Adj x z) : Occurs R S 3 ∨ Occurs B S 3 := by
  obtain ⟨u,hu,v,hv,w,hw,uv,uw,vw⟩ := two_lt_card.mp size
  rcases pal _ (sub hu) _ (sub hv) uv with a | a
  · exact Or.inl (triangle hx (sub hu) (sub hv) (star _ hu) a (star _ hv).symm)
  rcases pal _ (sub hv) _ (sub hw) vw with b | b
  · exact Or.inl (triangle hx (sub hv) (sub hw) (star _ hv) b (star _ hw).symm)
  rcases pal _ (sub hw) _ (sub hu) uw.symm with c | c
  · exact Or.inl (triangle hx (sub hw) (sub hu) (star _ hw) c (star _ hu).symm)
  exact Or.inr (triangle (sub hu) (sub hv) (sub hw) a b c)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma r33 (pal : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → R.Adj x y ∨ B.Adj x y) (lo : 6 ≤ #S) :
    Occurs R S 3 ∨ Occurs B S 3 := by
  classical
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < #S by omega)
  let U := S.erase x
  let A := U.filter (R.Adj x)
  have au : A ⊆ U := filter_subset ..
  by_cases h : 2 < #A
  · exact starTriangle pal hx (au.trans (erase_subset ..)) h (fun _ m => (mem_filter.mp m).2)
  have q : 2 < #(U \ A) := by
    rw [card_sdiff_of_subset au]
    unfold U; rw [card_erase_of_mem hx]; omega
  refine Or.symm (starTriangle (fun x hx y hy ne => (pal x hx y hy ne).symm)
    hx (sdiff_subset.trans (erase_subset ..)) q ?_)
  intro y hy
  obtain ⟨a,b⟩ := mem_sdiff.mp hy
  obtain ⟨ne,m⟩ := mem_erase.mp a
  exact (pal _ hx _ m ne.symm).resolve_left (fun t => b (mem_filter.mpr ⟨a,t⟩))

def Either (R B : SimpleGraph V) (S : Finset V) (n : ℕ) :=
  Occurs R S n ∨ Occurs B S n

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma descend (pal : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → R.Adj x y ∨ B.Adj x y)
    (hk : 4 ≤ k) (lo : 2*k+2 ≤ n) (cy : Either R B S n) :
    Either R B S (2*k+2) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases en : 2*k+2 = n
    · rwa [en]
    have geom (A F : SimpleGraph V)
        (c : Occurs A S n)
        (p : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → A.Adj x y ∨ F.Adj x y)
        (a : ∀ m, Occurs A S m → Either R B S m)
        (b : ∀ m, Occurs F S m → Either R B S m) : Either R B S (2*k+2) := by
      rcases shorten (by omega) c p with h|h|⟨par,h⟩
      · exact ih _ (by omega : n-1 < n) (by omega) (a _ h)
      · exact ih _ (by omega : n-1 < n) (by omega) (b _ h)
      · exact ih _ (by omega : n-2 < n) (by omega) (a _ h)
    rcases cy with h|h
    · exact geom R B h pal (fun _ => Or.inl) (fun _ => Or.inr)
    · exact geom B R h (fun x hx y hy ne => (pal x hx y hy ne).symm)
        (fun _ => Or.inr) (fun _ => Or.inl)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma occ_le (cy : Occurs R S n) : n ≤ #S := by
  obtain ⟨f,fi,fm,_⟩ := cy
  have h := Fintype.card_le_of_injective (fun i => (⟨f i,fm i⟩ : ↥S))
    (fun _ _ e => fi (congrArg Subtype.val e))
  simpa using h

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma maximal (pal : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → R.Adj x y ∨ B.Adj x y)
    (hk : 4 ≤ k) (sz : #S = 3*k+2) (hn : 3 ≤ n) (cy : Occurs R S n)
    (top : ∀ q, Either R B S q → q ≤ n) (ban : n ≠ 2*k+1) : 2*k+2 ≤ n := by
  classical
  by_contra! small
  obtain ⟨f,fi,fm,fe⟩ := cy
  let C := univ.image f
  have sub : C ⊆ S := by
    intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    exact fm _
  have card : #(S \ C) + n = 3*k+2 := by
    have h := card_sdiff_add_card_eq_card sub
    simpa only [C,card_image_of_injective _ fi,card_univ,Fintype.card_fin,sz] using h
  have F : Ring R S (S \ C) n f :=
    ⟨by omega,fi,fm,fun i h => (mem_sdiff.mp h).2 (mem_image_of_mem _ (mem_univ i)),
      sdiff_subset,fe,fun _ h => top _ (.inl h)⟩
  have u := top _ (.inr (extend F pal (by omega) (by omega) hn))
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem twoColours (pal : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → R.Adj x y ∨ B.Adj x y)
    (hk : 4 ≤ k) (sz : #S = 3*k+2) (ban : ¬ Either R B S (2*k+1)) :
    Either R B S (2*k+2) := by
  classical
  let L := Nat.findGreatest (Either R B S) #S
  have tri : Either R B S 3 := r33 pal (by omega)
  have top (q : ℕ) (h : Either R B S q) : q ≤ L := by
    by_contra! e
    exact Nat.findGreatest_is_greatest e (h.elim occ_le occ_le) h
  have low := top 3 tri
  have cy : Either R B S L := Nat.findGreatest_spec (by omega : 3 ≤ #S) tri
  have ne : L ≠ 2*k+1 := fun e => ban (e ▸ cy)
  apply descend pal hk _ cy
  rcases cy with h|h
  · exact maximal pal hk sz low h top ne
  · exact maximal (fun x hx y hy t => (pal x hx y hy t).symm)
      hk sz low h (fun q h => top q h.symm) ne

end Erdos556.Repair.TwoColour

namespace Erdos556.Repair
open TwoColour Levels
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem evenOfAvoid {m k : ℕ} {c : Coloring m} {g : Color}
    (hk : 4 ≤ k) (avoid : ¬ HasMonoCycle c (2*k+1))
    (U : List (Vertex m)) (nd : U.Nodup) (free : Free c g U) (size : U.length = 3*k+2) :
    EvenSideCycle c g k U := by
  have palette : ∀ g : Color, ∃ r b : Color, r ≠ g ∧ b ≠ g ∧
      ∀ t : Color, t ≠ g → t = r ∨ t = b := by decide
  obtain ⟨r,b,rg,bg,cols⟩ := palette g
  let R := c.colourGraph r
  let B := c.colourGraph b
  let S := U.toFinset
  have split (x : Vertex m) (hx : x ∈ S) (y : Vertex m) (hy : y ∈ S) (ne : x ≠ y) :
      R.Adj x y ∨ B.Adj x y := by
    rcases cols _ (free x (List.mem_toFinset.mp hx) y (List.mem_toFinset.mp hy) ne) with e|e
    · exact .inl ⟨ne,e⟩
    · exact .inr ⟨ne,e⟩
  have sz : S.card = 3*k+2 := (List.toFinset_card_of_nodup nd).trans size
  have no (t : Color) : ¬ Occurs (c.colourGraph t) S (2*k+1) := by
    rintro ⟨f,fi,_,fe⟩
    exact avoid ⟨f,t,fun _ _ e => fi e,fun i => (fe i).2⟩
  have ok (t : Color) (ng : t ≠ g) (p : Occurs (c.colourGraph t) S (2*k+2)) :
      EvenSideCycle c g k U := by
    obtain ⟨f,fi,fm,fe⟩ := p
    exact ⟨t,f,ng,fi,fun i => List.mem_toFinset.mp (fm i),fun i => (fe i).2⟩
  exact (twoColours split hk sz (fun h => h.elim (no r) (no b))).elim (ok r rg) (ok b bg)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem sideLawExact {m k : ℕ} {c : Coloring m} {g : Color}
    (hk : 4 ≤ k) (avoid : ¬ HasMonoCycle c (2*k+1)) : SideLaw c g k :=
  sideLawOfEven (by omega) avoid (evenOfAvoid hk avoid)

end Erdos556.Repair
end
