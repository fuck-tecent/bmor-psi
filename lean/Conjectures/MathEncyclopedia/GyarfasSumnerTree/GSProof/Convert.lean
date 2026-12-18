import Conjectures.MathEncyclopedia.GyarfasSumnerTree.GSProof.Stages
import Conjectures.MathEncyclopedia.GyarfasSumnerTree.GSProof.FinalForce
import Conjectures.MathEncyclopedia.GyarfasSumnerTree.GSProof.Realized

-- Adapted from RaphaelSteiner21/gyarfas-sumner at 403d60e417e1c7c0c7c25b18bb2e7962ab4c2104.
-- Proof authors: Jedrzej Hodor, Freddie Illingworth, Piotr Micek and Raphael Steiner.
-- SPDX-License-Identifier: Apache-2.0
-- Changes: module paths and headers, comment normalization and policy compatibility.

namespace GS.Batch
open SimpleGraph Limit
noncomputable section
open scoped Classical

variable {c : Ctx} {k h m n i j : ℕ} {P Q : List ℕ}

namespace Tower
variable (t : Tower c h)

 
def level (n : ℕ) (x : (c.g (t.r n)).V) :=
  if p : ∃ i, i < n ∧ x ∈ t.A i (t.r n) then p.choose else n

theorem level_of_mem {x : (c.g (t.r n)).V} (lo : i < n) (hx : x ∈ t.A i (t.r n)) :
    t.level n x = i := by
  have ne : ∃ i, i < n ∧ x ∈ t.A i (t.r n) := ⟨_,lo,hx⟩
  rw [level,dite_eq_left ne]
  obtain ⟨le,mem⟩ := ne.choose_spec
  rcases lt_trichotomy ne.choose i with a|e|b
  · exact ((t.valid n _ le _ x (Or.inr ⟨_,a,lo,hx⟩)).1 mem).elim
  · exact e
  · exact ((t.valid n _ lo _ x (Or.inr ⟨_,b,le,mem⟩)).1 hx).elim

theorem root (n : ℕ) : t.level n (t.x n) = n := by
  unfold level
  split
  next p =>
    obtain ⟨i,lo,mem⟩ := p
    exact ((t.valid n _ lo _ _ (Or.inl (t.mem n))).1 mem).elim
  next => rfl

theorem head_level {x : (c.g (t.r n)).V} (hx : x ∈ t.X m (t.r n)) (le : m ≤ n)
    (p : Fits P m) :
    t.level n (eval c t.A (t.r n) P x) = P.headD (t.level n x) := by
  cases P with
  | nil => rfl
  | cons i P =>
    exact t.level_of_mem ((p.2 _ List.mem_cons_self).trans_le le)
      (lands (t.valid m) p hx).1

theorem val_level (p : Fits P n) : t.level n (t.v n P) = P.headD n :=
  (t.head_level (t.mem n) le_rfl p).trans (congrArg P.headD (t.root n))

theorem before (p : Fits (i::P) n) : i < t.level n (t.v n P) := by
  rw [t.val_level p.tail]
  cases P with
  | nil => exact p.2 _ List.mem_cons_self
  | cons j P => exact (List.pairwise_cons.mp p.1).1 j List.mem_cons_self

def graph (n : ℕ) : SimpleGraph (c.g (t.r n)).V where
  Adj x y := (t.level n y < t.level n x ∧ c.R (t.r n) x y) ∨
    (t.level n x < t.level n y ∧ c.R (t.r n) y x)
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨fun _ h => (h.elim id id).1.false⟩

theorem sub (n) : t.graph n ≤ (c.g (t.r n)).G := by
  intro x y adj
  rcases adj with ⟨_,h⟩|⟨_,h⟩
  · exact c.sub _ _ _ h
  · exact (c.sub _ _ _ h).symm

theorem clique (cl : ∀ n, (c.g n).G.cliqueNum ≤ k) (n) :
    (t.graph n).CliqueFree (k+1) := by
  intro s hs
  apply (clique_iff _ _).mp (cl (t.r n)) s
  exact ⟨fun _ ha _ hb ne => t.sub n (hs.isClique ha hb ne),hs.card_eq⟩

theorem down (a : Fits (i::P) n) (b : Fits (i::Q) n) :
    (t.graph n).Adj (t.v n Q) (t.v n (i::P)) ↔ c.R (t.r n) (t.v n Q) (t.v n (i::P)) := by
  have lt : t.level n (t.v n (i::P)) < t.level n (t.v n Q) := by
    rw [t.val_level a,List.headD_cons]
    exact t.before b
  exact ⟨fun x => (x.resolve_right (fun r => lt.asymm r.1)).2,fun x => Or.inl ⟨lt,x⟩⟩

theorem cap (fit : Fits (i::Q) n)
    (S : Finset (c.g (t.r n)).V) (layer : ∀ x ∈ S, ∃ U, Fits (i::U) n ∧ t.v n (i::U) = x)
    (adj : ∀ x ∈ S, (t.graph n).Adj (t.v n Q) x) : S.card ≤ t.b i := by
  have small : {y | y ∈ t.A i (t.r n) ∧ c.R (t.r n) (t.v n Q) y}.ncard ≤ t.b i := by
    apply (t.valid n i (fit.2 i List.mem_cons_self) _ (t.v n Q) ?_).2.2
    cases Q with
    | nil => exact Or.inl (t.mem n)
    | cons j Q =>
      exact Or.inr ⟨j,(List.pairwise_cons.mp fit.1).1 j List.mem_cons_self,
        fit.tail.2 j List.mem_cons_self,(lands (t.valid n) fit.tail (t.mem n)).1⟩
  rw [← Set.ncard_coe_finset]
  refine (Set.ncard_le_ncard ?_).trans small
  intro x hx
  obtain ⟨U,hu,rfl⟩ := layer x hx
  exact ⟨(lands (t.valid n) hu (t.mem n)).1,(t.down hu fit).mp (adj _ hx)⟩

theorem heads {u : ℕ} (p : Fits P m) (q : Fits Q m) (le : m ≤ u) :
    P.headD m < Q.headD m ↔ P.headD u < Q.headD u := by
  cases P <;> cases Q
  · simp
  · rename_i j _
    have lo := q.2 j List.mem_cons_self
    simp [not_lt_of_ge lo.le,not_lt_of_ge (lo.le.trans le)]
  · rename_i i _
    have lo := p.2 i List.mem_cons_self
    simp [lo,lo.trans_le le]
  · rfl

theorem read (s : t.Sorted) {x : (c.g (t.r n)).V} (hx : x ∈ t.X m (t.r n))
    (late : m ≤ t.level n x) (le : m ≤ n) (p : Fits P m) (q : Fits Q m) :
    (rank c (t.r m) (t.v m P) < rank c (t.r m) (t.v m Q) ↔
      rank c (t.r n) (eval c t.A (t.r n) P x) < rank c (t.r n) (eval c t.A (t.r n) Q x)) ∧
    ((t.graph m).Adj (t.v m P) (t.v m Q) ↔
      (t.graph n).Adj (eval c t.A (t.r n) P x) (eval c t.A (t.r n) Q x)) := by
  refine ⟨s m _ _ p q _ _ (t.mem m) _ _ hx,?_⟩
  simp only [graph,t.val_level p,t.val_level q,t.head_level hx le p,t.head_level hx le q]
  exact or_congr (and_congr (heads q p late) (t.stable m _ _ p q _ _ (t.mem m) _ _ hx))
    (and_congr (heads p q late) (t.stable m _ _ q p _ _ (t.mem m) _ _ hx))

theorem agree (s : t.Sorted) (p : Fits P m) (q : Fits Q m) (le : m ≤ n) :
    (rank c (t.r m) (t.v m P) < rank c (t.r m) (t.v m Q) ↔
      rank c (t.r n) (t.v n P) < rank c (t.r n) (t.v n Q)) ∧
    ((t.graph m).Adj (t.v m P) (t.v m Q) ↔ (t.graph n).Adj (t.v n P) (t.v n Q)) :=
  t.read s (t.nesting le _ (t.mem n)) (by rwa [t.root]) le p q

theorem shift (s : t.Sorted) (p : Fits P m) (q : Fits Q m) (lt : m < n) :
    (rank c (t.r n) (t.v n P) < rank c (t.r n) (t.v n Q) ↔
      rank c (t.r n) (t.v n (P ++ [m])) < rank c (t.r n) (t.v n (Q ++ [m]))) ∧
    ((t.graph n).Adj (t.v n P) (t.v n Q) ↔
      (t.graph n).Adj (t.v n (P ++ [m])) (t.v n (Q ++ [m]))) := by
  have a := t.agree s p q lt.le
  have fit : Fits [m] n := ⟨List.pairwise_singleton _ _,by simpa⟩
  have mem := (lands (t.valid n) fit (t.mem n)).1
  have b := t.read s (t.inside m _ mem) (t.level_of_mem lt mem).ge lt.le p q
  unfold v
  rw [eval_append,eval_append]
  exact ⟨a.1.symm.trans b.1,a.2.symm.trans b.2⟩


theorem pathDown (a : Fits (j::P) n) (b : Fits (i::Q) n) (ij : i < j) :
    (t.graph n).Adj (t.v n (j::P)) (t.v n (i::Q)) ↔
    c.R (t.r n) (t.v n (j::P)) (t.v n (i::Q)) :=
  t.down b ⟨o18Prepend ij a.1,fun k hk => by
    rcases List.mem_cons.mp hk with rfl|tail
    · exact b.2 k List.mem_cons_self
    · exact a.2 k tail⟩

 


theorem forceGraph (i : ℕ → ℕ) (P : ℕ → List ℕ) (W : ℕ → ℕ → List ℕ)
    (inc : ∀ l, l < h → i l < i (l+1))
    (p : ∀ l, O18Inc (i l :: P l)) (w : ∀ l j, O18Inc (j :: W l j))
    (edge : ∃ N, ∀ n ≥ N, ∀ l m, l < m → m ≤ h →
      ((t.graph n).Adj (t.v n (i m :: P m)) (t.v n (i l :: P l)) ↔ m = l+1)) :
    ∃ l, l < h ∧ ∀ j, i l < j → j < i (l+1) →
      (∃ N, ∀ n ≥ N, (t.graph n).Adj (t.v n (j :: W l j)) (t.v n (i l :: P l))) →
      ∃ m, ∀ e, m ≤ e → ∀ n, e < n →
        t.v n (j :: i (l+1) :: P (l+1)) = t.v n ((j :: W l j) ++ [e]) →
        t.v n (j :: W l j) = t.v n ((j :: W l j) ++ [e]) := by
  have lt (l m : ℕ) (lm : l < m) : m ≤ h → i l < i m := by
    induction m, lm using Nat.le_induction with
    | base => exact inc l
    | succ m _ ih => exact fun mh => (ih (by omega)).trans (inc _ mh)
  obtain ⟨N,path⟩ := edge
  let u := fun l => size (i l :: P l)
  let L := (Finset.range (h+1)).sup u
  have fit (l) (hl : l ≤ h) (n) (hn : L ≤ n) : Fits (i l :: P l) n :=
    fits (p _) ((Finset.le_sup (f := u) (Finset.mem_range.mpr (Nat.lt_succ_of_le hl))).trans hn)
  obtain ⟨l,hl,result⟩ := finalForce t i P W inc p w ⟨L+N,fun n hn l m lm mh =>
    (t.pathDown (fit m mh n (by omega)) (fit l (by omega) n (by omega))
      (lt _ _ lm mh)).symm.trans (path n (by omega) l m lm mh)⟩
  refine ⟨l,hl,?_⟩
  rintro j ij ji ⟨r,edge⟩
  exact result j ij ji ⟨r+L+size (j :: W l j),fun n hn =>
    (t.pathDown (fits (w l j) (by omega)) (fit l hl.le n (by omega)) ij).mp
      (edge n (by omega))⟩

def table (s : t.Sorted) (cl : ∀ n, (c.g n).G.cliqueNum ≤ k) : Table k h where
  g n := ⟨(c.g (t.r n)).V,(c.g (t.r n)).fin,t.graph n⟩
  val := t.v
  rank n := Batch.rank c (t.r n)
  mono n := rank_injective _ _
  clique := t.clique cl
  b := t.b
  cap := fun _ _ _ fit S => t.cap fit S
  sep := by
    intro n i j P Q p q eq
    have e := congrArg (t.level n) eq
    simpa only [t.val_level p,t.val_level q,List.headD_cons] using e
  arrow := fun n i P ip =>
    (t.down ip ip).mpr (lands (t.valid n) ip (t.mem n)).2
  pre := by
    intro n i P Q _ _ eq
    exact congrArg (pick c (t.A i) (t.r n)) eq
  agree := fun _ _ _ _ p q le => t.agree s p q le
  shift := fun _ _ _ _ p q lt => t.shift s p q lt
  force := t.forceGraph

theorem realize (s : t.Sorted) (cl : ∀ n, (c.g n).G.cliqueNum ≤ k) (n : ℕ) :
    let a := alphabet (t.table s cl)
    (∀ P Q, O18Inc P → O18Inc Q → (∀ i ∈ P, i < n) → (∀ i ∈ Q, i < n) →
      (t.v n P = t.v n Q ↔ a.v P = a.v Q)) ∧
    ∀ i U Q, O18Inc (i::U) → O18Inc (i::Q) →
      (∀ j ∈ i::U, j < n) → (∀ j ∈ Q, j < n) →
      (c.R (t.r n) (t.v n Q) (t.v n (i::U)) ↔ a.G.Adj (a.v Q) (a.v (i::U))) := by
  let D := t.table s cl
  refine ⟨fun P Q ip iq lp lq => (eq_at D (P := P) (Q := Q) (n := n) ⟨ip,lp⟩ ⟨iq,lq⟩).symm,?_⟩
  intro i U Q iu iq lu lq
  have u : Fits (i::U) n := ⟨iu,lu⟩
  have q : Fits (i::Q) n := by
    refine ⟨iq,?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl|hj
    · exact lu _ List.mem_cons_self
    · exact lq _ hj
  exact ((adj_at D q.tail u).trans (t.down u q)).symm
end Tower

variable {W : Type} {T : SimpleGraph W}

 

theorem ordLimit (g : ℕ → Graph) (free : ∀ n, ¬ T ⊴ (g n).G)
    (clique : ∀ n, (g n).G.cliqueNum ≤ k) (t : Tower (ordinary g) h) (s : t.Sorted) :
    ∃ a : O18Alphabet k h, O18Realization T a :=
  ⟨alphabet (t.table s clique),fun n =>
    ⟨g (t.r n),t.v n,free _,t.realize s clique n⟩⟩

 

theorem arrLimit (e : Bool) (f : ℕ → Frame T k) (t : Tower (arrow e f) h) (s : t.Sorted) :
    ∃ a : O18Alphabet (k+1) h, A18Realization T a := by
  have cl : ∀ n, ((arrow e f).g n).G.cliqueNum ≤ k+1 := fun n => (f n).hClique
  exact ⟨alphabet (t.table s cl),fun n =>
    ⟨f (t.r n),e,t.v n,t.realize s cl n⟩⟩
end
end GS.Batch
