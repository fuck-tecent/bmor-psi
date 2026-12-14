import Mathlib
import Conjectures.Erdos.P52.Part014
import Conjectures.Erdos.P52.Part016
import Conjectures.Erdos.P52.Part017
import Conjectures.Erdos.P52.Part018
import Conjectures.Erdos.P52.Part019
import Conjectures.Erdos.P52.Part020

-- Adapted from Rohit Kumar Jha, Apache-2.0, 51ec37a5. Ported to 4.36.

section
noncomputable section
open Classical
namespace SumProductProof.Map.Euler.Runs

open Function
variable {D : Type} {M b : ℕ} (r : Runs D M b)

set_option maxHeartbeats 4000000 in
lemma shorter (d) (h : ¬ r.stop d) : r.dist d = r.dist (r.perm d) + 1 := by
  apply le_antisymm
  · exact Nat.find_min' (r.hit d) (m:=r.dist (r.perm d)+1) (r.ends (r.perm d))
  have a : r.stop (r.perm^[r.dist d] d) := r.ends d
  cases e : r.dist d with
  | zero => rw [e,iterate_zero_apply] at a; exact (h a).elim
  | succ i =>
    rw [e,iterate_succ_apply] at a
    exact Nat.succ_le_succ (Nat.find_min' (r.hit _) a)

set_option maxHeartbeats 4000000 in
lemma root_next (d) (h : r.mark d = none) : r.root (r.perm d) = r.root d := by
  by_cases e : r.stop d
  · rw [r.fixed d e]
    have m := e.resolve_left (not_not.mpr h)
    have v := r.onward (show r.perm d ∈ r.orbit d from ⟨1,rfl⟩) (r.mem (r.perm d))
    have t := (r.ends (r.perm d)).resolve_left (not_not.mpr (m _ v).1)
    exact r.inj (le_antisymm (t _ (r.rev v)).2 (m _ v).2)
  rw [root,root,r.shorter d e,iterate_succ_apply]

set_option maxHeartbeats 4000000 in
lemma minimal (d) : r.key (r.root d) ≤ r.key d := by
  rcases r.ends d with a|a
  · by_cases h : r.mark d = none
    · exact r.priority _ _ a h
    rw [r.root_stop d h]
  exact (a d (r.rev (r.mem d))).2

set_option maxHeartbeats 4000000 in
lemma bounded (d) : r.dist d < M := by
  have aux (i : ℕ) (hi : i ≤ r.dist d) : r.dist (r.perm^[i] d) + i = r.dist d := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have e := ih (by omega)
      have ne : ¬ r.stop (r.perm^[i] d) := fun h => by have := r.zero _ h; omega
      rw [iterate_succ_apply']
      have := r.shorter _ ne
      omega
  let f (i : Fin (r.dist d+1)) := r.perm^[i.val] d
  have inj : Injective f := by
    intro i j h
    have a := aux i (by omega)
    have b := aux j (by omega)
    unfold f at h
    rw [h] at a
    exact Fin.ext (by omega)
  simpa only [Nat.card_fin,Nat.lt_iff_add_one_le] using Nat.card_le_card_of_injective _ (r.inj.comp inj)

set_option maxHeartbeats 4000000 in
lemma invariant {A : Type} (f : D → A) (h : ∀ d, r.mark d = none → f (r.perm d) = f d)
    (d : D) : f (r.root d) = f d := by
  induction d using (measure r.dist).wf.induction with
  | h d ih =>
    by_cases e : r.stop d
    · rw [r.fixed _ e]
    have m : r.mark d = none := by_contra fun z => e (.inl z)
    rw [← r.root_next d m,ih (r.perm d) (show r.dist (r.perm d) < r.dist d by
      rw [r.shorter d e]; omega),h d m]

end SumProductProof.Map.Euler.Runs

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Map.Euler.Runs

open Function
variable {D : Type} {M b : ℕ} (r : Runs D M b)

abbrev Label (M b : ℕ) := Fin M × Fin M × Option (Fin b)

def label (d : D) : Label M b := (r.key (r.root d),⟨r.dist d,r.bounded d⟩,r.mark (r.root d))

structure Check (key : Fin M) (mark : Option (Fin b)) (l e : Label M b) : Prop where
  bound : l.1 ≤ key
  done : l.1 = key → l.2.1.val = 0 ∧ l.2.2 = mark
  step : l.1 ≠ key → mark = none ∧ l.2.1.val = e.2.1.val + 1
  keep : mark = none → l.1 = e.1 ∧ l.2.2 = e.2.2

def Pass (u : D → Label M b) :=
  ∀ d, Check (r.key d) (r.mark d) (u d) (u (r.perm d))

set_option maxHeartbeats 4000000 in
lemma at_root (d) : (r.label d).1 = r.key d ↔ r.root d = d := r.inj.eq_iff
set_option maxHeartbeats 4000000 in
lemma rooted (d) : (r.label (r.root d)).1 = r.key (r.root d) := (r.at_root _).mpr (r.root_root d)

set_option maxHeartbeats 4000000 in
lemma valid : r.Pass r.label := by
  intro d
  refine ⟨r.minimal _,?_,?_,?_⟩
  · intro a
    have eq := (r.at_root d).mp a
    have q := r.ends d
    rw [eq] at q
    exact ⟨r.zero _ q,congrArg r.mark eq⟩
  · intro a
    have h : ¬ r.stop d := fun q => a ((r.at_root d).mpr (r.fixed d q))
    exact ⟨by_contra fun e => h (.inl e),r.shorter d h⟩
  · intro e
    simp [label,r.root_next d e]

set_option maxHeartbeats 4000000 in
lemma force (u : D → Label M b) (h : r.Pass u) (d : D) : (u d).1 = r.key (r.root d) := by
  apply le_antisymm
  · have e := r.invariant (fun x => (u x).1) (fun x m => ((h x).keep m).1.symm) d
    exact e.symm.le.trans (h _).bound
  induction d using (measure (fun x => (u x).2.1.val)).wf.induction with
  | h d ih =>
    by_cases e : (u d).1 = r.key d
    · rw [e]; exact r.minimal d
    obtain ⟨m,k⟩ := (h d).step e
    rw [((h d).keep m).1,← r.root_next d m]
    exact ih (r.perm d) (show (u (r.perm d)).2.1.val < (u d).2.1.val by omega)

set_option maxHeartbeats 4000000 in
lemma unique (u : D → Label M b) (h : r.Pass u) : u = r.label := by
  funext d
  have eq (a) : (u a).1 = (r.label a).1 := r.force u h a
  induction d using (measure (fun x => (u x).2.1.val)).wf.induction with
  | h d ih =>
    refine Prod.ext (eq _) (Prod.ext (Fin.ext ?_) ?_)
    · by_cases e : (u d).1 = r.key d
      · exact ((h d).done e).1.trans ((r.valid d).done ((eq _).symm.trans e)).1.symm
      have k := ((h d).step e).2
      have t := ((r.valid d).step (by rwa [← eq])).2
      rw [k,t,ih _ (show (u (r.perm d)).2.1.val < (u d).2.1.val by omega)]
    · have m := r.invariant (fun x => (u x).2.2) (fun x e => ((h x).keep e).2.symm) d
      exact m.symm.trans ((h _).done ((eq _).trans (r.rooted d))).2

end SumProductProof.Map.Euler.Runs

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Map.Euler.Runs

open Function
variable {D : Type} {M b : ℕ} (r : Runs D M b)

variable [NeZero b]
def Ordered := ∀ d i, r.mark d = some i → r.mark (r.root (r.perm d)) = some (i+1)

set_option maxHeartbeats 4000000 in
lemma Ordered.count {r : Runs D M b} (ord : r.Ordered) [Fintype D] (j : Fin b) :
    (Finset.univ.filter fun d => r.mark d = some (j+1)).card =
      (Finset.univ.filter fun d => r.mark d = some j).card := by
  let w (i : Fin b) d : ℕ := if r.mark d = some i then 1 else 0
  let a d := w (j+1) (r.root d)
  have transition (d) : w (j+1) d + a (r.perm d) = w j d + a d := by
    cases e : r.mark d with
    | none => simp [w,a,e,r.root_next _ e]
    | some k =>
      have here := r.root_stop d (by simp [e])
      simp [a,w,e,here,ord d k e,add_comm]
  have h : (∑ d, w (j+1) d) + ∑ d, a d = (∑ d, w j d) + ∑ d, a d := by
    conv_lhs => rhs; rw [← Equiv.sum_comp r.perm a]
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun d _ => transition d
  simpa [w] using Nat.add_right_cancel h

set_option maxHeartbeats 4000000 in
lemma Ordered.each {r : Runs D M b} (ord : r.Ordered) (h : ∃! d, r.mark d = some 0) (i : Fin b) :
    ∃! d, r.mark d = some i := by
  have := r.finite
  let _ := Fintype.ofFinite D
  have one (j : Fin b) : (Finset.univ.filter fun d => r.mark d = some j).card = 1 ↔
      ∃! d, r.mark d = some j := by
    rw [Finset.card_eq_one]
    constructor
    · rintro ⟨x,hx⟩
      have atx (y) : r.mark y = some j ↔ y = x := by
        simpa using (Finset.ext_iff.mp hx y)
      exact ⟨x,(atx _).mpr rfl,fun y => (atx y).mp⟩
    rintro ⟨x,hx,u⟩
    refine ⟨x,Finset.ext fun y => ?_⟩
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    exact ⟨u y, by rintro rfl; exact hx⟩
  refine (one i).mp (cycle_induction (P:=fun j =>
    (Finset.univ.filter fun d => r.mark d = some j).card = 1)
    ((one 0).mpr h) (fun j g => (ord.count j).trans g) i)

end SumProductProof.Map.Euler.Runs

end
end

section
noncomputable section
open Classical
namespace SumProductProof.PanelChecker

open Function SumProductProof.Map SumProductProof.Map.Euler
variable {M b : ℕ} {V : Type}

def mark (t : Option (Fin b)) (p : Port) := if p = 0 then t else none

def key (a : Fin M) (t : Option (Fin b)) (p : Port) : Fin (8*M) :=
  ⟨4*a.val+p.val+(if mark t p = none then 4*M else 0),by
    have : p.val < 4 := p.isLt
    split <;> omega⟩

variable (G : Map V) (t : V → Option (Fin b)) (name : V → Fin M)

def runs (hi : Injective name) : Runs (Dart V) (8*M) b where
  perm := face G
  mark d := mark (t d.1) d.2
  key d := key (name d.1) (t d.1) d.2
  inj := by
    rintro ⟨v,i⟩ ⟨w,j⟩ e
    have a := congrArg Fin.val e
    have : i.val < 4 := i.isLt
    have : j.val < 4 := j.isLt
    have := (name v).isLt
    have := (name w).isLt
    dsimp only [key] at a
    clear e
    obtain ⟨h,g⟩ : (name v).val = (name w).val ∧ i.val = j.val := by split_ifs at a <;> omega
    exact Prod.ext (hi (Fin.ext h)) (Fin.ext g)
  priority := by
    intro d e hd he
    rw [Fin.le_def]
    simp [key,hd,he]
    have : d.2.val < 4 := d.2.isLt
    have := (name d.1).isLt
    omega

variable (hi : Injective name)
set_option maxHeartbeats 4000000 in
lemma mark_eq (v : V) (p : Port) (i : Fin b) :
    (runs G t name hi).mark (v,p) = some i ↔ p = 0 ∧ t v = some i := by
  simp [runs,mark]
set_option maxHeartbeats 4000000 in
lemma each_iff (i : Fin b) :
    (∃! d, (runs G t name hi).mark d = some i) ↔ ∃! v, t v = some i := by
  simp [ExistsUnique,mark_eq]

def CountEq (r : Runs (Dart V) (8*M) b) :=
  Nat.card {d // r.root d = d} + Nat.card V =
    Nat.card {d // r.mark d ≠ none ∨ r.key d < r.key (G.flip d)} + 1

end SumProductProof.PanelChecker

end
end

section
noncomputable section
open Classical
namespace SumProductProof.PanelChecker

open Function SumProductProof.Map SumProductProof.Map.Euler
variable {M b : ℕ} {V : Type}

abbrev Tags (M b : ℕ) := Port → Runs.Label (8*M) b
abbrev Data (M b : ℕ) := Option (Fin b) × Fin M × Tags M b

def code (d : Dart (Data M b)) := key d.1.2.1 d.1.1 d.2
def nextTag (e : Env (Data M b)) (i : Port) := (e.nbr i).1.2.2 ((e.nbr i).2+1)
def Generate (e : Env (Data M b)) :=
  ∀ i, Runs.Check (code (e.self,i)) (mark e.self.1 i) (e.self.2.2 i) (nextTag e i)

def count (q : Port → Prop) := Nat.card (Subtype q)
set_option maxHeartbeats 4000000 in
lemma count_le (q : Port → Prop) : count q ≤ 4 := by
  simpa [count,Port] using Nat.card_le_card_of_injective _ (Subtype.val_injective (p:=q))
set_option maxHeartbeats 4000000 in
lemma sum_count [Fintype V] (P : Dart V → Prop) :
    ∑ v, count (fun i => P (v,i)) = Nat.card (Subtype P) := by
  simp only [count,Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.card_filter,Fintype.sum_prod_type]

def left (e : Env (Data M b)) :=
  count (fun i => (e.self.2.2 i).1 = code (e.self,i)) + 1
def right (e : Env (Data M b)) :=
  count (fun i => mark e.self.1 i ≠ none ∨ code (e.self,i) < code (e.nbr i))

def Verify [NeZero b] (e : Env (Data M b)) :=
  (e.self.1 ≠ none → code (e.nbr 0) = code (e.self,0)) ∧
  ∀ i j, mark e.self.1 i = some j → (nextTag e i).2.2 = some (j+1)

variable (G : Map V) (t : V → Option (Fin b)) (name : V → Fin M) (hi : Injective name)

def view (c : V → Tags M b) := G.env (fun x => (t x,name x,c x))

set_option maxHeartbeats 4000000 in
lemma generate_iff (c : V → Tags M b) :
    (∀ v, Generate ((view G t name) c v)) ↔ c = fun v p => ((runs G t name hi)).label (v,p) := by
  constructor
  · intro h
    have u := ((runs G t name hi)).unique (fun d => c d.1 d.2) (fun d => h d.1 d.2)
    exact funext fun v => funext fun i => congrFun u (v,i)
  rintro rfl v i
  exact ((runs G t name hi)).valid (v,i)

include hi in
set_option maxHeartbeats 4000000 in
lemma gen_unique : ∃! c, ∀ v, Generate ((view G t name) c v) := by simp [generate_iff G t name hi]

end SumProductProof.PanelChecker

end
end

section
noncomputable section
open Classical
namespace SumProductProof.PanelChecker

open Function SumProductProof.Map SumProductProof.Map.Euler
variable {M b : ℕ} {V : Type}
variable (N : NameScheme M) (S : SumScheme M 5)

abbrev alphabet (b : ℕ) := N.alphabet × Tags M b × S.alphabet × S.alphabet

set_option maxHeartbeats 4000000 in
lemma card : Nat.card (alphabet N S b) ≤ (M+b+2)^1000 := by
  let a := M+b+2
  have ha : 2 ≤ a := by omega
  have big : 8*a ≤ a^4 := by
    rw [pow_succ]
    exact Nat.mul_le_mul_right a (Nat.pow_le_pow_left ha 3)
  have room : 8*M ≤ a^4 := by omega
  have f : Nat.card (Option (Fin b)) = b+1 := by simp [Nat.card_eq_fintype_card]
  have small : b+1 ≤ a^1 := by rw [pow_one]; omega
  have sizeTag : Nat.card (Tags M b) ≤ (a^4 * (a^4*a^1))^4 := by
    simp only [Tags,Runs.Label,Nat.card_fun,Nat.card_prod,Nat.card_fin,f,Port]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul room (Nat.mul_le_mul room small)) 4
  have first := N.card.trans (Nat.pow_le_pow_left (show M+2 ≤ a by omega) _)
  have last := S.card.trans (Nat.pow_le_pow_left (show M+5+2 ≤ a^4 by omega) _)
  simp only [alphabet,Nat.card_prod]
  apply (Nat.mul_le_mul first (Nat.mul_le_mul sizeTag (Nat.mul_le_mul last last))).trans
  simp only [← pow_add,← pow_mul]
  exact Nat.pow_le_pow_right (by omega) (by decide)

variable [NeZero b]
def root (t : Option (Fin b)) := decide (t = some 0)

def project (e : (Env (Option (Fin b) × alphabet N S b))) : Env (Data M b) :=
  e.map fun x => (x.1,N.name x.2.1,x.2.2.1)

structure Fill (e : (Env (Option (Fin b) × alphabet N S b))) : Prop where
  names : N.test (e.map fun x => x.2.1) (root e.self.1)
  tags : Generate (project N S e)
  lhs : S.test (e.map fun x => x.2.2.2.1) (root e.self.1) (left (project N S e))
  rhs : S.test (e.map fun x => x.2.2.2.2) (root e.self.1) (right (project N S e))

def Accept (e : (Env (Option (Fin b) × alphabet N S b))) :=
  Verify (project N S e) ∧ S.total e.self.2.2.2.1 = S.total e.self.2.2.2.2 + 1

def loc (G : Map V) (t : V → Option (Fin b)) (c : V → alphabet N S b) (v : V) : (Env (Option (Fin b) × alphabet N S b)) :=
  G.env (fun x => (t x,c x)) v

set_option maxHeartbeats 4000000 in
lemma root_unique {t : V → Option (Fin b)} (hr : ∃! v, t v = some 0) :
    ∃! v, (root ∘ t) v = true := by simpa [root] using hr

end SumProductProof.PanelChecker

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Map.Euler.Net

open Function Module
variable {V : Type} {b : ℕ} (N : Net V b)

set_option maxHeartbeats 4000000 in
lemma balance_delta (d : Dart V) (v : V) : ∑ i, delta d (v,i) = delta d.1 v := by
  rcases d with ⟨u,j⟩
  by_cases e : u = v <;> simp [delta,e]

def out (i : Fin b) : N.edges := by
  refine ⟨delta (N.t i),?_⟩
  intro d hd
  have a : N.t i ≠ d := fun e => hd (e ▸ N.mem i)
  have b : N.t i ≠ N.g.flip d := fun e => N.other hd (e ▸ N.mem i)
  simp [delta,a,b]

set_option maxHeartbeats 4000000 in
lemma out_total (i) : N.balance (N.out i) = delta (N.t i).1 :=
  funext (balance_delta _)

set_option maxHeartbeats 4000000 in
lemma flip_eq (d p : Dart V) : d = N.g.flip p ↔ N.g.flip d = p := by
  constructor
  · rintro rfl; rw [flip_flip]
  · rintro rfl; rw [flip_flip]

def along (d : Dart V) : N.edges := by
  refine ⟨delta d - delta (N.g.flip d),?_⟩
  intro p _
  simp only [Pi.sub_apply,delta,N.flip_eq d p,N.g.involutive.injective.eq_iff,neg_sub]
  split_ifs <;> rfl

set_option maxHeartbeats 4000000 in
lemma along_total (d) : N.balance (N.along d) = delta d.1 - delta (N.g.flip d).1 := by
  funext v
  change (∑ i, (delta d (v,i) - delta (N.g.flip d) (v,i))) = _
  rw [Finset.sum_sub_distrib,balance_delta,balance_delta]
  rfl

set_option maxHeartbeats 4000000 in
lemma along_terminal (d) (i) : (N.along d).val (N.t i) = 0 := by
  have e : N.g.flip d = N.t i ↔ d = N.t i := by rw [← N.flip_eq,N.fixed]
  change delta d _ - delta (N.g.flip d) _ = 0
  simp [delta,e]
  split_ifs <;> simp

set_option maxHeartbeats 4000000 in
lemma lift_vertex [NeZero b] (v : V) : ∃ x, N.balance x = delta v := by
  refine (N.conn (N.t 0).1 v).induct (P:=fun u => ∃ x, N.balance x = delta u)
    ⟨_,N.out_total 0⟩ ?_
  rintro u i ⟨x,hx⟩
  exact ⟨x-N.along (u,i),by rw [map_sub,hx,N.along_total]; simp⟩

set_option maxHeartbeats 4000000 in
lemma balance_surjective [NeZero b] [Fintype V] : Surjective N.balance := by
  choose x hx using N.lift_vertex
  intro u
  refine ⟨∑ v, u v • x v,?_⟩
  rw [map_sum]
  funext v
  simp [hx,delta]

end SumProductProof.Map.Euler.Net

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Map.Euler.Net

open Function Module
variable {V : Type} {b : ℕ} (N : Net V b)

variable [Fintype V]

set_option maxHeartbeats 4000000 in
lemma rank_of_samples (E : Submodule ℚ (Dart V → ℚ)) (P : Dart V → Prop)
    (bij : Bijective fun u : E => fun d : Subtype P => u.val d.val) :
    finrank ℚ E = Nat.card (Subtype P) := by
  let read : E →ₗ[ℚ] (Subtype P → ℚ) := {
    toFun u d := u.val d.val
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
  }
  rw [(LinearEquiv.ofBijective read bij).finrank_eq,finrank_pi,Nat.card_eq_fintype_card]

set_option maxHeartbeats 4000000 in
lemma edge_rank {K : Type} [LinearOrder K] (key : Dart V → K) (inj : Injective key)
    (P : Dart V → Prop) (spec : ∀ d, P d ↔ d ∈ N.boundary ∨ key d < key (N.g.flip d)) :
    finrank ℚ N.edges = Nat.card (Subtype P) := by
  apply rank_of_samples
  constructor
  · intro x y h
    have eq (d) (hd : P d) : x.val d = y.val d := congrFun h ⟨d,hd⟩
    refine Subtype.ext (funext fun d => ?_)
    by_cases a : P d
    · exact eq d a
    have outside : d ∉ N.boundary := fun e => a ((spec d).mpr (.inl e))
    have low := not_lt.mp fun e => a ((spec d).mpr (.inr e))
    rcases low.eq_or_lt with h|h
    · have z (u : N.edges) : u.val d = 0 := by
        have r := u.property d outside
        rw [inj h] at r
        exact neg_eq_self.mp r.symm
      rw [z,z]
    · rw [← neg_inj,← x.property d outside,← y.property d outside]
      exact eq _ ((spec _).mpr (.inr (by rw [flip_flip]; exact h)))
  intro f
  let read (d) := if e : P d then f ⟨d,e⟩ else 0
  let u (d) := if d ∈ N.boundary then read d else read d - read (N.g.flip d)
  have ok : u ∈ N.edges := by
    intro d hd
    simp [u,hd,N.other hd]
  refine ⟨⟨u,ok⟩,funext fun d => ?_⟩
  have atd : read d.val = f d := by simp [read,d.property]
  change u d.val = _
  unfold u
  split
  · exact atd
  rename_i h
  have k := ((spec _).mp d.property).resolve_left h
  have off : ¬P (N.g.flip d.val) := by
    rw [spec,flip_flip]
    exact not_or.mpr ⟨N.other h,not_lt.mpr k.le⟩
  rw [atd,show read (N.g.flip d.val) = 0 by simp [read,off],sub_zero]

end SumProductProof.Map.Euler.Net

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Map.Euler.Net

open Function Module
variable {V : Type} {b : ℕ} (N : Net V b)

variable [Fintype V]

def discrepancy (a : Dart V → ℚ) (w : Fin b → ℚ) : N.edges →ₗ[ℚ] ℚ where
  toFun x := dot a x.val - dot w (x.val ∘ N.t)
  map_add' u v := by
    change dot a (u.val+v.val) - dot w (u.val ∘ N.t + v.val ∘ N.t) = _
    rw [map_add,map_add]
    abel
  map_smul' r u := by
    change dot a (r • u.val) - dot w (r • (u.val ∘ N.t)) = r • _
    rw [map_smul,map_smul,smul_sub]

set_option maxHeartbeats 4000000 in
lemma out_diff (a : Dart V → ℚ) (w : Fin b → ℚ) (i) :
    N.discrepancy a w (N.out i) = a (N.t i)-w i := by
  have restrict : delta (N.t i) ∘ N.t = delta i := by
    funext j
    simp [delta,N.inj.eq_iff]
  change dot a (delta (N.t i)) - dot w (delta (N.t i) ∘ N.t) = _
  rw [restrict,dot_delta,dot_delta]

set_option maxHeartbeats 4000000 in
lemma along_diff (a : Dart V → ℚ) (w : Fin b → ℚ) (d) :
    N.discrepancy a w (N.along d) = a d-a (N.g.flip d) := by
  have restrict : (N.along d).val ∘ N.t = 0 := funext (N.along_terminal d)
  change dot a (delta d - delta (N.g.flip d)) - dot w ((N.along d).val ∘ N.t) = _
  rw [restrict,map_zero,sub_zero,map_sub,dot_delta,dot_delta]

set_option maxHeartbeats 4000000 in
lemma potentials (a : Dart V → ℚ) (w : Fin b → ℚ)
    (vanish : ∀ x : N.edges, N.balance x = 0 → N.discrepancy a w x = 0) :
    ∃ u : V → ℚ, (∀ i, a (N.t i) - w i = u (N.t i).1) ∧
      ∀ d, a d - a (N.g.flip d) = u d.1 - u (N.g.flip d).1 := by
  obtain ⟨g,hg⟩ := through N.balance _ vanish
  refine ⟨fun v => g (delta v),fun i => ?_,fun d => ?_⟩
  · rw [← N.out_diff, hg,N.out_total]
  rw [← N.along_diff,hg,N.along_total,map_sub]

end SumProductProof.Map.Euler.Net

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Map.Euler.Net

open Function Module
variable {V : Type} {b : ℕ} (N : Net V b)

variable [Fintype V]

set_option maxHeartbeats 4000000 in
lemma cancel (u : Dart V → ℚ) (h : ∀ d ∉ N.boundary, u (N.g.flip d) = -u d) :
    ∑ d, u d = ∑ i, u (N.t i) := by
  have eq : ∑ d, u (N.g.flip d) = ∑ d, u d := Equiv.sum_comp N.g.involutive.toPerm u
  have align : (∑ d ∈ N.boundary.toFinset, u d) = ∑ i, u (N.t i) := by
    rw [List.sum_toFinset _ N.nodup]
    simp [boundary,List.map_ofFn, List.sum_ofFn]
  have aux : ∑ d, (u d + u (N.g.flip d)) = ∑ d ∈ N.boundary.toFinset, (u d + u d) := by
    symm
    refine (Finset.sum_congr rfl (g:=fun d => u d + u (N.g.flip d)) ?_).trans
      (Finset.sum_subset (Finset.subset_univ _) ?_)
    · intro d hd
      rw [N.fixed_of_mem d (List.mem_toFinset.mp hd)]
    intro d _ hd
    rw [h d (mt List.mem_toFinset.mpr hd),add_neg_cancel]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,align,eq] at aux
  linarith

set_option maxHeartbeats 4000000 in
lemma boundary_sum {x : Dart V → ℚ} (h : N.g.Flow N.boundary x) : ∑ i, x (N.t i) = 0 := by
  rw [← N.cancel x h.neg, Fintype.sum_prod_type]
  simp [h.sum]

set_option maxHeartbeats 4000000 in
lemma inner_area (x y c : Dart V → ℚ) (hc : deriv c = x) (hy : N.g.Flow N.boundary y) :
    totalArea (pair x y) = dot (fun d => 2*c d+x d) y := by
  change _ = ∑ d, (2*c d+x d)*y d
  rw [totalArea_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v _ => ?_
  have k := area_formula (fun i => x (v,i)) _ (fun i => c (v,i))
    (fun i => congrFun hc (v,i)) (hy.sum v)
  simpa [vertexArea,Port,List.ofFn_succ,pair] using k

set_option maxHeartbeats 4000000 in
lemma outer_area [NeZero b] (x y : Dart V → ℚ) (z : Fin b → ℚ)
    (hz : ∀ i, z (i+1) - z i = x (N.t i)) (hy : N.g.Flow N.boundary y) :
    area (N.boundary.map (pair x y)) = dot (fun i => 2*z i+x (N.t i)) (y ∘ N.t) := by
  rw [boundary,List.map_ofFn]
  exact area_formula _ _ _ hz (N.boundary_sum hy)

end SumProductProof.Map.Euler.Net

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Map.Euler.Net

open Function Module
variable {V : Type} {b : ℕ} (N : Net V b)

def circulation {x : Dart V → ℚ} (h : N.g.Flow N.boundary x) : LinearMap.ker N.balance :=
  ⟨⟨x,h.neg⟩,(N.balanced _).mp h⟩

variable [NeZero b]

def anchored : N.faces →ₗ[ℚ] LinearMap.ker N.balance × ℚ where
  toFun c := (N.circulation (N.flow c),c.val (N.t 0))
  map_add' a c := by
    refine Prod.ext (Subtype.ext (Subtype.ext (funext ?_))) rfl
    intro d
    change deriv (a.val + c.val) d = deriv a.val d + deriv c.val d
    simp only [deriv,Pi.add_apply]
    abel
  map_smul' r c := by
    refine Prod.ext (Subtype.ext (Subtype.ext (funext ?_))) rfl
    intro d
    change deriv (r • c.val) d = r • deriv c.val d
    simp [deriv,mul_sub]

set_option maxHeartbeats 4000000 in
lemma anchored_injective : Injective N.anchored := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  have anchor : c.val (N.t 0) = 0 := congrArg Prod.snd hc
  have flat (d) : c.val (rot d) = c.val d :=
    sub_eq_zero.mp (congrArg (fun r => r.1.val.val d) hc)
  let f (v : V) := c.val (v,0)
  have same (d : Dart V) : c.val d = f d.1 :=
    cycle_induction (P:=fun i => c.val (d.1,i) = f d.1) rfl
      (fun i h => (flat (d.1,i)).trans h) d.2
  have compat (d : Dart V) : f d.1 = f (N.g.flip d).1 := by
    by_cases h : d ∈ N.boundary
    · rw [N.fixed_of_mem d h]
    rw [← same d,← same (N.g.flip d),← N.cross c h,flat]
  refine Subtype.ext (funext fun d => ?_)
  change c.val d = 0
  rw [← anchor,same d,same (N.t 0)]
  exact (N.conn _ _).const _ compat

end SumProductProof.Map.Euler.Net

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Map.Euler.Net

open Function Module
variable {V : Type} {b : ℕ} (N : Net V b)

variable [NeZero b]
def Follows (c : Dart V → ℚ) := ∀ i, c (face N.g (N.t i)) = c (N.t (i+1))

variable [Fintype V]

set_option maxHeartbeats 4000000 in
lemma integrate_area (c : N.faces) (ord : N.Follows c.val) {x y : Dart V → ℚ}
    (hx : deriv c.val = x) (hy : N.g.Flow N.boundary y) :
    totalArea (pair x y) = area (N.boundary.map (pair x y)) := by
  subst x
  let z i := c.val (N.t i)
  have grad (i) : z (i+1) - z i = deriv c.val (N.t i) := by
    unfold z deriv
    rw [← ord i, face_apply, N.fixed]
  rw [N.inner_area _ _ c.val rfl hy,N.outer_area _ _ z grad hy]
  apply N.cancel (fun d => (2*c.val d+deriv c.val d)*y d)
  intro d hd
  have h : c.val (rot (N.g.flip d)) = c.val d := c.property d hd
  rw [deriv,deriv,h,N.cross c hd,hy.neg d hd]
  ring

set_option maxHeartbeats 4000000 in
lemma disk_of_surjective (onto : Surjective N.anchored) (ord : ∀ c : N.faces, N.Follows c.val) :
    N.g.Disk N.boundary := by
  intro u hu
  let x d := (u d).1
  let y d := (u d).2
  have a : N.g.Flow N.boundary x :=
    ⟨fun v => by unfold x; rw [← Prod.fst_sum,hu.sum]; rfl,
     fun d h => congrArg Prod.fst (hu.neg d h)⟩
  have b : N.g.Flow N.boundary y :=
    ⟨fun v => by unfold y; rw [← Prod.snd_sum,hu.sum]; rfl,
     fun d h => congrArg Prod.snd (hu.neg d h)⟩
  obtain ⟨c,h⟩ := onto (N.circulation a,0)
  exact N.integrate_area c (ord c) (x:=x) (congrArg (fun p => p.1.val.val) h) b

end SumProductProof.Map.Euler.Net

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Map.Euler.Net

open Function Module
variable {V : Type} {b : ℕ} (N : Net V b)

variable [NeZero b] [Fintype V]

set_option maxHeartbeats 4000000 in
lemma integrate (h : N.g.Disk N.boundary) {x} (hx : N.g.Flow N.boundary x) (a : ℚ) :
    ∃ c : N.faces, deriv c.val = x ∧ c.val (N.t 0) = a ∧ N.Follows c.val := by
  choose p hp using fun v => potential_exists _ (hx.sum v)
  let c (d : Dart V) := p d.1 d.2
  have hc (d : Dart V) : c (rot d)-c d = x d := hp d.1 d.2
  obtain ⟨z,hz⟩ := potential_exists _ (N.boundary_sum hx)
  let r (d : Dart V) := 2*c d+x d
  let s (i : Fin b) := 2*z i+x (N.t i)
  have ann (y : N.edges) (h0 : N.balance y = 0) : N.discrepancy r s y = 0 := by
    have hy := (N.balanced y).mpr h0
    have e := h _ (hx.pair hy)
    rw [N.inner_area x _ c (funext hc) hy,N.outer_area x _ z hz hy] at e
    exact sub_eq_zero.mpr e
  obtain ⟨f,ends,edge⟩ := N.potentials r s ann
  dsimp only [r,s] at ends edge
  let t (d : Dart V) := c d - f d.1/2 + (a-z 0)
  have mem : t ∈ N.faces := by
    intro d hd
    change t (rot (N.g.flip d)) = t d
    have u (d : Dart V) : (rot d).1 = d.1 := rfl
    simp only [t,u]
    linear_combination hc (N.g.flip d) - edge d / 2 + hx.neg d hd / 2
  have trace (i) : t (N.t i) = z i + (a-z 0) := by
    unfold t
    linear_combination ends i / 2
  have diff (d) : t (rot d)-t d = x d := by
    simpa [t,rot_apply] using hc d
  refine ⟨⟨t,mem⟩,funext diff,?_,?_⟩
  · change t (N.t 0) = a
    rw [trace]; ring
  intro i
  rw [face_apply,N.fixed]
  change t (rot (N.t i)) = t (N.t (i+1))
  linear_combination diff (N.t i) + trace i - trace (i+1) - hz i

set_option maxHeartbeats 4000000 in
lemma disk_iff :
    N.g.Disk N.boundary ↔ Surjective N.anchored ∧ ∀ c : N.faces, N.Follows c.val := by
  refine ⟨fun h => ?_,fun e => N.disk_of_surjective e.1 e.2⟩
  have full (z : LinearMap.ker N.balance × ℚ) :
      ∃ c, N.anchored c = z ∧ N.Follows c.val := by
    obtain ⟨c,d,v,o⟩ := N.integrate h ((N.balanced _).mpr z.1.property) z.2
    exact ⟨c,Prod.ext (Subtype.ext (Subtype.ext d)) v,o⟩
  constructor
  · intro z
    obtain ⟨c,hc,_⟩ := full z
    exact ⟨c,hc⟩
  intro c
  obtain ⟨t,ht,u⟩ := full (N.anchored c)
  exact N.anchored_injective ht ▸ u

end SumProductProof.Map.Euler.Net

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Map.Euler.Net

open Function Module
variable {V : Type} {b : ℕ} (N : Net V b)

set_option maxHeartbeats 4000000 in
private lemma onto_iff {U W : Type} [AddCommGroup U] [AddCommGroup W]
    [Module ℚ U] [Module ℚ W] [FiniteDimensional ℚ U] [FiniteDimensional ℚ W]
    (f : U →ₗ[ℚ] W × ℚ) (inj : Injective f) :
    Surjective f ↔ finrank ℚ U = finrank ℚ W + 1 := by
  rw [← finrank_self ℚ, ← finrank_prod]
  constructor
  · intro h
    exact (LinearEquiv.ofBijective f ⟨inj,h⟩).finrank_eq
  intro h
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h).mp inj

variable [NeZero b] [Fintype V]

set_option maxHeartbeats 4000000 in
lemma criterion : N.g.Disk N.boundary ↔
    (finrank ℚ N.faces + Nat.card V = finrank ℚ N.edges + 1) ∧
      ∀ c : N.faces, N.Follows c.val := by
  rw [N.disk_iff]
  apply and_congr_left'
  have rank := N.balance.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr N.balance_surjective,finrank_top,finrank_pi,
    ← Nat.card_eq_fintype_card] at rank
  rw [onto_iff (U:=N.faces) (W:=LinearMap.ker N.balance) _ N.anchored_injective]
  omega

end SumProductProof.Map.Euler.Net

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Map.Euler.Net

open Function Module
variable {V : Type} {b : ℕ} (N : Net V b)

variable {M : ℕ} (r : Runs (Dart V) M b)
    (p : r.perm = face N.g)
    (marks : ∀ d i, r.mark d = some i ↔ d = N.t i)
include marks

set_option maxHeartbeats 4000000 in
lemma marked (d : Dart V) : d ∈ N.boundary ↔ r.mark d ≠ none := by
  rw [Option.ne_none_iff_exists',boundary,List.mem_ofFn]
  exact exists_congr fun i => eq_comm.trans (marks d i).symm

include p

set_option maxHeartbeats 4000000 in
lemma constant_on (x : Dart V → ℚ) :
    x ∈ N.faces ↔ ∀ d, x (r.root d) = x d := by
  constructor
  · intro h
    apply r.invariant
    intro d hd
    rw [p]
    exact h d (by simp [N.marked r marks,hd])
  intro eq d hd
  have hm : r.mark d = none := by simpa [N.marked r marks] using hd
  rw [← p,← eq (r.perm d),r.root_next d hm,eq]

set_option maxHeartbeats 4000000 in
lemma face_rank [Fintype V] : finrank ℚ N.faces = Nat.card {d // r.root d = d} := by
  apply rank_of_samples
  constructor
  · intro x y e
    refine Subtype.ext (funext fun d => ?_)
    rw [← (N.constant_on r p marks _).mp x.property d,
      ← (N.constant_on r p marks _).mp y.property d]
    exact congrFun e ⟨_,r.root_root d⟩
  intro f
  let x d := f ⟨r.root d,r.root_root d⟩
  have hx : x ∈ N.faces := (N.constant_on r p marks _).mpr fun d =>
    congrArg f (Subtype.ext (r.root_root d))
  exact ⟨⟨x,hx⟩,funext fun u => congrArg f (Subtype.ext u.property)⟩

variable [NeZero b]

set_option maxHeartbeats 4000000 in
lemma order_iff : (∀ c : N.faces, N.Follows c.val) ↔ r.Ordered := by
  constructor
  · intro h d i hd
    have e := (marks d i).mp hd
    subst d
    apply (marks _ _).mpr
    let z := N.t (i+1)
    let x (d : Dart V) : ℚ := if r.root d = z then 1 else 0
    have hx : x ∈ N.faces := (N.constant_on r p marks _).mpr (by simp [x,r.root_root])
    have e : x (r.perm (N.t i)) = x z := by rw [p]; exact h ⟨x,hx⟩ i
    have f : r.root z = z := r.root_stop _ ((N.marked r marks _).mp (N.mem _))
    simpa [x,f] using e
  intro h c i
  have e := (marks _ _).mp (h _ i ((marks _ i).mpr rfl))
  rw [← p,← e,(N.constant_on r p marks _).mp c.property]

set_option maxHeartbeats 4000000 in
lemma criterion_local [Fintype V] :
    N.g.Disk N.boundary ↔
      (Nat.card {d // r.root d = d} + Nat.card V =
        Nat.card {d // r.mark d ≠ none ∨ r.key d < r.key (N.g.flip d)} + 1) ∧ r.Ordered := by
  rw [N.criterion,N.face_rank r p marks,N.order_iff r p marks]
  rw [N.edge_rank r.key r.inj (fun d => r.mark d ≠ none ∨ r.key d < r.key (N.g.flip d))
    (by simp [N.marked r marks])]

end SumProductProof.Map.Euler.Net

end
end

section
noncomputable section
open Classical
namespace SumProductProof.PanelChecker

open Function SumProductProof.Map SumProductProof.Map.Euler
variable {M b : ℕ} {V : Type}
variable (G : Map V) (t : V → Option (Fin b)) (name : V → Fin M) (hi : Injective name)

set_option maxHeartbeats 4000000 in
lemma panel_iff [Fintype V] [NeZero b] (hr : ∃! v, t v = some 0) (hg : G.Preconn) :
    G.Panel t ↔ (∀ v, t v ≠ none → G.flip (v,0) = (v,0)) ∧ CountEq G (runs G t name hi) ∧ ((runs G t name hi)).Ordered := by
  have disk (each : ∀ i, ∃! v, t v = some i)
      (st : ∀ v, t v ≠ none → G.flip (v,0) = (v,0))
      (f : Fin b → V) (hf : ∀ i, t (f i) = some i) :
      G.Disk (List.ofFn fun i => (f i,0)) ↔ CountEq G (runs G t name hi) ∧ ((runs G t name hi)).Ordered := by
    have inj : Injective f :=
      fun i j e => Option.some.inj (by rw [← hf i,← hf j,e])
    let N : Net V b := ⟨G,fun i => (f i,0),
      fun _ _ e => inj (congrArg Prod.fst e),fun i => st _ (by simp [hf]),hg⟩
    apply N.criterion_local (runs G t name hi) rfl
    rintro ⟨v,p⟩ i
    rw [mark_eq]
    change _ ↔ (v,p) = (f i,(0 : Port))
    rw [Prod.mk.injEq]
    exact ⟨fun ⟨a,h⟩ => ⟨(each i).unique h (hf i),a⟩,by rintro ⟨rfl,rfl⟩; exact ⟨rfl,hf i⟩⟩
  constructor
  · intro h
    exact ⟨h.stub,(disk h.each h.stub _ h.terminal_root).mp h.disk⟩
  rintro ⟨st,num,ord⟩
  have every (i) := (each_iff G t name hi i).mp (ord.each ((each_iff G t name hi 0).mpr hr) i)
  exact ⟨hg,every,st,fun f hf => (disk every st f hf).mpr ⟨num,ord⟩⟩

end SumProductProof.PanelChecker

end
end

section
noncomputable section
open Classical
namespace SumProductProof.PanelChecker

open Function SumProductProof.Map SumProductProof.Map.Euler
variable {M b : ℕ} {V : Type}
variable (G : Map V) (t : V → Option (Fin b)) (name : V → Fin M) (hi : Injective name)

include hi
set_option maxHeartbeats 4000000 in
lemma verify [Fintype V] [NeZero b] (hr : ∃! v, t v = some 0) (hg : G.Preconn)
    (c : V → Tags M b) (hc : ∀ v, Generate ((view G t name) c v)) :
    G.Panel t ↔ (∀ v, Verify ((view G t name) c v)) ∧
      ∑ v, left ((view G t name) c v) = ∑ v, right ((view G t name) c v) + 1 := by
  obtain rfl := (generate_iff G t name hi _).mp hc
  let e := (view G t name) (fun v p => ((runs G t name hi)).label (v,p))
  have stub : (∀ v, Verify (e v)) ↔
      (∀ v, t v ≠ none → G.flip (v,0) = (v,0)) ∧ ((runs G t name hi)).Ordered := by
    constructor
    · intro a
      exact ⟨fun v h => ((runs G t name hi)).inj ((a v).1 h),fun d => (a d.1).2 d.2⟩
    exact fun ⟨a,o⟩ v => ⟨fun h => congrArg ((runs G t name hi)).key (a v h), fun p => o (v,p)⟩
  have countEq : (∑ v, left (e v) = (∑ v, right (e v)) + 1) ↔ CountEq G (runs G t name hi) := by
    rw [CountEq,← sum_count,← sum_count]
    have a (v) : left (e v) = count (fun i => ((runs G t name hi)).root (v,i) = (v,i))+1 := by
      simp_rw [← ((runs G t name hi)).at_root]
      rfl
    simp only [a,Finset.sum_add_distrib, Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one,
      Nat.card_eq_fintype_card]
    rfl
  rw [panel_iff G t name hi hr hg,stub,countEq]
  tauto

end SumProductProof.PanelChecker

end
end

section
noncomputable section
open Classical
namespace SumProductProof.PanelChecker

open Function SumProductProof.Map SumProductProof.Map.Euler
variable {M b : ℕ} {V : Type}
variable (N : NameScheme M) (S : SumScheme M 5)
variable [NeZero b]

variable (G : Map V) (t : V → Option (Fin b)) (hr : ∃! v, t v = some 0)

variable [Fintype V]
include hr
set_option maxHeartbeats 4000000 in
lemma fill_unique (hm : Nat.card V ≤ M) (hg : G.Preconn) :
    ∃! c, ∀ v, Fill N S ((loc N S G t) c v) := by
  have hu := root_unique hr
  obtain ⟨a,ha,uniqueA⟩ := N.valid G _ hm hu hg
  have inj : Injective (N.name ∘ a) := (N.sound G _ hu a ha).2.1
  obtain ⟨p,hp,uniqueP⟩ := gen_unique G t _ inj
  let e := view G t (N.name ∘ a) p
  obtain ⟨x,hx,uniqueX⟩ := S.valid G _ hm hu hg (left ∘ e)
    (fun _ => Nat.succ_le_succ (count_le _))
  obtain ⟨y,hy,uniqueY⟩ := S.valid G _ hm hu hg (right ∘ e)
    (fun _ => (count_le _).trans (by decide))
  refine ⟨fun v => (a v,p v,x v,y v),fun v => ⟨ha v,hp v,hx v,hy v⟩,?_⟩
  intro c hc
  have ea : (fun v => (c v).1) = a := uniqueA _ fun v => (hc v).names
  subst a
  have ep : (fun v => (c v).2.1) = p := uniqueP _ fun v => (hc v).tags
  subst p
  have ex : (fun v => (c v).2.2.1) = x := uniqueX _ fun v => (hc v).lhs
  have ey : (fun v => (c v).2.2.2) = y := uniqueY _ fun v => (hc v).rhs
  subst x y
  rfl

set_option maxHeartbeats 4000000 in
lemma fill_sound (c : V → alphabet N S b) (hc : ∀ v, Fill N S ((loc N S G t) c v)) :
    Injective (fun v => N.name (c v).1) ∧ Nat.card V ≤ M ∧
      (G.Panel t ↔ ∀ v, Accept N S ((loc N S G t) c v)) := by
  have hu := root_unique hr
  let a v := (c v).1
  let p v := (c v).2.1
  obtain ⟨hg,inj,small⟩ := N.sound G _ hu a (fun v => (hc v).names)
  let e := view G t (N.name ∘ a) p
  have x := S.sound G _ hu (left ∘ e) (fun v => (c v).2.2.1) (fun v => (hc v).lhs)
  have y := S.sound G _ hu (right ∘ e) (fun v => (c v).2.2.2) (fun v => (hc v).rhs)
  refine ⟨inj,small,?_⟩
  rw [verify G t _ inj hr hg p (fun v => (hc v).tags)]
  constructor
  · rintro ⟨hv,eq⟩ v
    exact ⟨hv v, (x v).trans (eq.trans (congrArg Nat.succ (y v).symm))⟩
  intro h
  obtain ⟨v,_⟩ := hr.exists
  exact ⟨fun w => (h w).1, (x v).symm.trans ((h v).2.trans (congrArg Nat.succ (y v)))⟩

end SumProductProof.PanelChecker

end
end

section
noncomputable section
open Classical
namespace SumProductProof.PanelChecker

open Function SumProductProof.Map SumProductProof.Map.Euler
variable {M b : ℕ} {V : Type}
variable (N : NameScheme M) (S : SumScheme M 5)

def cert (b : ℕ) [NeZero b] : PanelCert M b where
  alphabet := alphabet N S b
  finite := inferInstance
  card := card N S
  test e := Fill N S e ∧ Accept N S e
  name a := N.name a.1
  valid {V} _ G t hm h := by
    let _ := Fintype.ofFinite V
    obtain ⟨c,g,u⟩ := fill_unique N S G t (h.each 0) hm h.preconn
    have a := ((fill_sound N S G t (h.each 0) c g).2.2).mp h
    exact ⟨c,fun v => ⟨g v,a v⟩,fun y hy => u y fun v => (hy v).1⟩
  sound {V} _ G t hr c hc := by
    let _ := Fintype.ofFinite V
    obtain ⟨i,m,e⟩ := fill_sound N S G t hr c (fun v => (hc v).1)
    exact ⟨e.mpr (fun v => (hc v).2),i,m⟩
  rooted G t c hc v := by
    obtain ⟨w,h⟩ := N.rooted G (root ∘ t) (fun x => (c x).1)
      (fun x => (hc x).1.names) v
    exact ⟨w,of_decide_eq_true h⟩

def panel_certificate (M b : ℕ) [NeZero b] : PanelCert M b :=
  cert (Separator.Parent.nameScheme M) (Separator.Parent.sumScheme M 5) b

end SumProductProof.PanelChecker

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Grammar

open Function
variable {b : ℕ} {D : Type} {rate K w Z n : ℕ}

set_option maxHeartbeats 4000000 in
lemma label_room {m u : ℕ} (h : m ≤ 2^u) (h4 : 4 ≤ u) : m * 16 ≤ 2^(2*u) := by
  rw [two_mul,pow_add]
  exact Nat.mul_le_mul h (Nat.pow_le_pow_right (by decide : 0 < 2) h4)

set_option maxHeartbeats 4000000 in
theorem reset [Finite D] {U : Kit b D} (h : Well U K w Z n)
    (hw : 4 ≤ w) (hb : b ≤ n) {e : ℕ} (sep : SepScheme n rate K)
    (hsep : Nat.card sep.alphabet ≤ (n+2)^e)
    (hc : overhead K e n Z (Nat.card D) ≤ 2^w) :
    ∃ L : CutDeck b D rate K, Nonempty (L.full.Refines U) ∧ Ready L w Z n := by
  let _ : NeZero b := ⟨U.pos.ne'⟩
  obtain ⟨send,hs,h1,h2⟩ := Socket.recode U.sock (fun r => U.heat r ≤ 0)
  have all := label_room h.card (hw.trans (Nat.le_mul_of_pos_left w (Nat.succ_pos K)))
  have low : Nat.card {s // U.heat s ≤ 0} * 8 ≤ 2^(2*w) :=
    (Nat.mul_le_mul_left _ (show 8 ≤ 16 by decide)).trans (label_room (by simpa using h.records 0) hw)
  let p : Reset U rate K w Z n := {
    well := h
    cert := PanelChecker.panel_certificate n b
    sep := sep
    send := send
    same := hs
    max_send := fun r i => (h1 r i).trans_le (by rwa [mul_left_comm])
    max_clean := fun r h i => (h2 r h.le i).trans_le low }
  exact ⟨p.deck,⟨p.refines⟩,p.ready hb hsep hc⟩

end SumProductProof.Grammar

end
end

section
noncomputable section
open Classical
namespace SumProductProof

structure Window (b k : ℕ) where
  V : Type
  finite : Finite V
  nonempty : Nonempty V
  G : Map V
  conn : G.Preconn
  stub : Fin k → Dart V
  inj : Function.Injective stub
  fixed : ∀ i, G.flip (stub i) = stub i
  terminal : V → Option (Fin b)
  term_fixed : ∀ v, terminal v ≠ none → G.flip (v,0) = (v,0)
  sep : ∀ v, terminal v ≠ none → (v,0) ∉ Set.range stub

namespace Window
open SumProductProof.Map
instance instP52finite : (fun {α : Sort _} (_ : α) => α) (@finite) := @finite
instance instP52nonempty : (fun {α : Sort _} (_ : α) => α) (@nonempty) := @nonempty
variable {b k : ℕ}

inductive Subs (A : Window b k) : Window b k → Prop
  | refl : Subs A A
  | replace (B : Window b k) (old : ∀ v, A.terminal v = none) (new : ∀ v, B.terminal v = none)
      (lift : A.G.OpenLift (List.ofFn A.stub)) (disk : B.G.Disk (List.ofFn B.stub)) : Subs A B

structure Admissible (A : Window b k) (z : Fin b → Plane) (u : Dart A.V → Plane) : Prop where
  sum : ∀ v, ∑ i, u (v,i) = 0
  neg : ∀ d, d ∉ Set.range A.stub → (d.2 = 0 → A.terminal d.1 = none) → u (A.G.flip d) = -u d
  val : ∀ v i, A.terminal v = some i → u (v,0) = z i

variable {A B : Window b k} {z : Fin b → Plane}
set_option maxHeartbeats 4000000 in
lemma empty_iff (h : ∀ v, A.terminal v = none) {u : Dart A.V → Plane} :
    A.Admissible z u ↔ A.G.Flow (List.ofFn A.stub) u :=
  ⟨fun a => ⟨a.sum, fun d hd => a.neg d (by simpa using hd) (fun _ => h _)⟩,
   fun g => ⟨g.sum, fun d hd _ => g.neg d (by simpa using hd),by simp [h]⟩⟩

set_option maxHeartbeats 4000000 in
lemma Subs.pull (h : A.Subs B) {u : Dart B.V → Plane} (a : B.Admissible z u) :
    ∃ v, A.Admissible z v ∧ (∀ i, v (A.stub i) = u (B.stub i)) ∧ totalArea v = totalArea u := by
  cases h with
  | refl => exact ⟨_,a,fun _ => rfl,rfl⟩
  | replace B old new lift disk =>
    have g := (empty_iff new).mp a
    have hs := g.boundary_sum (List.nodup_ofFn.mpr B.inj) (by simp [B.fixed])
    obtain ⟨v,hv,eq,area⟩ := lift _ (by simp) hs
    rw [List.map_ofFn,List.map_ofFn] at eq
    exact ⟨v,(empty_iff old).mpr hv,congrFun (List.ofFn_injective eq),area.trans (disk u g).symm⟩

set_option maxHeartbeats 4000000 in
lemma Subs.exists_iff (h : A.Subs B) (j : Fin b) :
    (∃ v, B.terminal v = some j) ↔ ∃ v, A.terminal v = some j := by
  cases h with
  | refl => rfl
  | replace _ old new => simp [old,new]

set_option maxHeartbeats 4000000 in
lemma Subs.unique (h : A.Subs B) {j : Fin b}
    (u : ∀ v w, A.terminal v = some j → A.terminal w = some j → v = w) :
    ∀ v w, B.terminal v = some j → B.terminal w = some j → v = w := by
  cases h with
  | refl => exact u
  | replace _ _ new => simp [new]
end Window

end SumProductProof

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Window

open SumProductProof.Map Function
variable {b : ℕ} {I : Type} {k : I → ℕ} (W : ∀ i, Window b (k i))
  (φ : (Σ i, Fin (k i)) → Σ i, Fin (k i)) (inv : Involutive φ)

def glue : Map (Σ i, (W i).V) :=
  Map.join (fun i => (W i).G) (fun i => (W i).stub)
    (fun i => (W i).inj) (fun i => (W i).fixed) φ inv
def terminals (v : Σ i, (W i).V) : Option (Fin b) := (W v.1).terminal v.2
abbrev embedStub := Map.embedStub (fun i => (W i).stub)
set_option maxHeartbeats 4000000 in
lemma flip_stub (s) : (glue W φ inv).flip (embedStub W s) = embedStub W (φ s) :=
  Map.join_flip_stub ..
set_option maxHeartbeats 4000000 in
lemma flip_other (i : I) (d : Dart (W i).V) (a : d ∉ Set.range (W i).stub) :
    (glue W φ inv).flip (embedDart i d) = embedDart i ((W i).G.flip d) :=
  Map.join_flip_other _ _ _ _ _ _ _ _ a
set_option maxHeartbeats 4000000 in
lemma flip_term (v : Σ i, (W i).V) (h : terminals W v ≠ none) :
    (glue W φ inv).flip (v,0) = (v,0) := by
  rcases v with ⟨i,x⟩
  exact (flip_other W φ inv i _ ((W i).sep x h)).trans (by rw [(W i).term_fixed x h])
set_option maxHeartbeats 4000000 in
lemma glue_preconn_iff : (glue W φ inv).Preconn ↔ ∀ i j, WiringReach φ i j :=
  Map.join_preconn_iff _ _ _ _ _ _ fun i => (W i).conn

variable {W} {B : ∀ i, Window b (k i)}
set_option maxHeartbeats 4000000 in
lemma same_terminals (h : ∀ i, (W i).Subs (B i)) {t : Fin b}
    (a : ∃! v, terminals W v = some t) : ∃! v, terminals B v = some t := by
  obtain ⟨⟨i,v⟩,hv,u⟩ := a
  obtain ⟨w,hw⟩ := ((h i).exists_iff t).mpr ⟨v,hv⟩
  refine ⟨⟨i,w⟩,hw,?_⟩
  rintro ⟨j,y⟩ hy
  obtain ⟨x,hx⟩ := ((h j).exists_iff t).mp ⟨y,hy⟩
  have eq : j = i := congrArg Sigma.fst (u ⟨j,x⟩ hx)
  subst j
  refine congrArg (Sigma.mk i) ((h i).unique ?_ y w hy hw)
  intro a b ha hb
  simpa using (u ⟨i,a⟩ ha).trans (u ⟨i,b⟩ hb).symm

end SumProductProof.Window

end
end

section
noncomputable section
open Classical
namespace SumProductProof

open Function Map
variable {I K : Type} {b n : ℕ}

def Fits (φ : I → I) (s : I → Socket K) := ∀ i, s (φ i) = (s i).swap

namespace Window
variable (A : Window b n)

def Inside (s : Dart A.V → Socket K) :=
  ∀ d, d ∉ Set.range A.stub → s (A.G.flip d) = (s d).swap

set_option maxHeartbeats 4000000 in
lemma dart_cases {P : Dart A.V → Prop} (a : ∀ j, P (A.stub j))
    (g : ∀ d, d ∉ Set.range A.stub → P d) : ∀ d, P d :=
  fun d => by
    by_cases e : d ∈ Set.range A.stub
    · obtain ⟨j,rfl⟩ := e
      exact a j
    exact g d e

set_option maxHeartbeats 4000000 in
lemma flip_out {d : Dart A.V} (a : d ∉ Set.range A.stub) : A.G.flip d ∉ Set.range A.stub := by
  rintro ⟨s,e⟩
  exact a ⟨s,by simpa [A.fixed] using congrArg A.G.flip e⟩

abbrev Stubs (k : I → ℕ) := Σ i, Fin (k i)
variable {k : I → ℕ} (w : ∀ i, Window b (k i))

abbrev Vert := Σ i, (w i).V
abbrev inc (i : I) : Dart (w i).V → Dart (Vert w) := embedDart (V:=fun i => (w i).V) i

set_option maxHeartbeats 4000000 in
lemma embedStub_injective : Injective (embedStub w) := by
  rintro ⟨i,u⟩ ⟨j,v⟩ h
  have a : i = j := congrArg (fun x => x.1.1) h
  subst j
  apply congrArg (Sigma.mk i)
  apply (w i).inj
  have hu := congrArg Prod.snd h
  have he := congrArg Prod.fst h
  exact Prod.ext (eq_of_heq (Sigma.mk.inj he).2) hu

set_option maxHeartbeats 4000000 in
lemma match_glue_iff (φ : Stubs k → Stubs k) (inv : Involutive φ)
    (s : Dart (Vert w) → Socket K) :
    (glue w φ inv).Match s ↔
      (∀ i, (w i).Inside (s ∘ inc w i)) ∧ Fits φ (s ∘ embedStub w) := by
  constructor
  · intro m
    refine ⟨fun i d h => ?_,fun x => ?_⟩
    · have e := m (inc w i d)
      unfold inc at e
      rw [flip_other w φ inv i d h] at e
      exact e
    have e := m (embedStub w x)
    rw [flip_stub] at e
    exact e
  rintro ⟨h,a⟩
  refine Map.stub_cases (fun i => (w i).stub) ?_ ?_
  · intro x
    rw [flip_stub]
    exact a x
  intro i d g
  rw [flip_other _ _ _ _ _ g]
  exact h i d g
end Window

end SumProductProof

end
end

section
noncomputable section
open Classical
namespace SumProductProof

variable {X Y V D : Type} {b : ℕ}
variable (t : X → Option (Fin b)) (β : X → Bool)

def observations (m : Multiset X) : Multiset (Fin b × Bool) :=
  m.bind fun x => (t x).elim 0 fun i => {(i,β x)}

set_option maxHeartbeats 4000000 in
lemma mem_observations (m : Multiset X) (i : Fin b) (a : Bool) :
    (i,a) ∈ observations t β m ↔ ∃ x ∈ m, t x = some i ∧ β x = a := by
  rw [observations,Multiset.mem_bind]
  refine exists_congr fun x => and_congr_right fun _ => ?_
  cases t x <;> simp [eq_comm]

set_option maxHeartbeats 4000000 in
lemma observations_eq_zero (m : Multiset X) :
    observations t β m = 0 ↔ ∀ x ∈ m, t x = none := by
  rw [Multiset.eq_zero_iff_forall_notMem]
  constructor
  · intro h x hx
    cases e : t x with
    | none => rfl
    | some i => exact (h (i,β x) ((mem_observations ..).mpr ⟨x,hx,e,rfl⟩)).elim
  rintro h ⟨i,y⟩ g
  obtain ⟨x,hx,e,_⟩ := (mem_observations ..).mp g
  rw [h x hx] at e
  cases e

set_option maxHeartbeats 4000000 in
lemma count_observations (m : Multiset X) (i : Fin b) :
    ((observations t β m).map Prod.fst).count i = (m.map t).count (some i) := by
  induction m using Multiset.induction_on with
  | empty => rfl
  | cons x m ih =>
    unfold observations at *
    rw [Multiset.cons_bind,Multiset.map_add,Multiset.count_add,ih]
    cases e : t x <;> simp [e,Multiset.count_cons,Multiset.count_singleton,add_comm]

set_option maxHeartbeats 4000000 in
lemma observations_map (m : Multiset Y) (f : Y → X) :
    observations t β (m.map f) = observations (t ∘ f) (β ∘ f) m :=
  Multiset.bind_map ..

set_option maxHeartbeats 4000000 in
lemma observations_tab [Finite V] (f : V → X) :
    observations t β (Multiset.tab f) =
      observations (t ∘ f) (β ∘ f) (Multiset.tab id) := by
  rw [← observations_map,Multiset.map_tab]; rfl

set_option maxHeartbeats 4000000 in
lemma observations_bind (m : Multiset Y) (f : Y → Multiset X) :
    observations t β (m.bind f) = m.bind (fun y => observations t β (f y)) :=
  Multiset.bind_assoc ..

namespace Knit
variable (L : Knit b D) {x : Fin b → Bool}
def obs (m : Multiset L.R) := observations L.terminal L.bit m
def terms (m : Multiset L.R) := (L.obs m).card
set_option maxHeartbeats 4000000 in
lemma roots_obs (m : Multiset L.R) :
    L.roots m = ((L.obs m).map Prod.fst).count ⟨0,L.pos⟩ := (count_observations ..).symm

set_option maxHeartbeats 4000000 in
lemma valid_obs (m : Multiset L.R) :
    L.Valid x m ↔ Bal L.sock m ∧ ((L.obs m).map Prod.fst).count ⟨0,L.pos⟩ = 1 ∧
      ∀ i y, (i,y) ∈ L.obs m → y = x i := by
  rw [← roots_obs]
  simp only [obs,mem_observations]
  constructor
  · refine fun h => ⟨h.bal,h.roots,?_⟩
    rintro i _ ⟨r,hr,e,rfl⟩
    exact h.exposes r hr i e
  exact fun ⟨h,a,f⟩ => ⟨h,a,fun r hr i e => f i _ ⟨r,hr,e,rfl⟩⟩

set_option maxHeartbeats 4000000 in
lemma terms_zero (m : Multiset L.R) : L.terms m = 0 ↔ ∀ r ∈ m, L.terminal r = none := by
  rw [terms,obs,Multiset.card_eq_zero,observations_eq_zero]

set_option maxHeartbeats 4000000 in
lemma Valid.terms {L : Knit b D} {m : Multiset L.R} (a : L.Valid x m) : L.terms m = b := by
  have e : (L.obs m).map Prod.fst = Finset.univ.val := by
    obtain ⟨V,_,f,rfl⟩ := Multiset.exists_tab m
    obtain ⟨G,g⟩ := a.exists_match rfl
    apply Multiset.ext.mpr
    intro i
    rw [obs,count_observations,Multiset.map_tab,Multiset.count_tab]
    obtain ⟨v,h,u⟩ := (a.sound rfl g).2.each i
    simp
    exact Fintype.card_eq_one_iff.mpr ⟨⟨v,h⟩,fun y => Subtype.ext (u y y.2)⟩
  simpa [Knit.terms] using congrArg Multiset.card e

set_option maxHeartbeats 4000000 in
lemma terms_bind (m : Multiset X) (f : X → Multiset L.R) :
    L.terms (m.bind f) = (m.map (fun i => L.terms (f i))).sum := by
  rw [terms,obs,observations_bind,Multiset.card_bind]
  rfl
set_option maxHeartbeats 4000000 in
lemma mass_bind (q : ℕ) (m : Multiset X) (f : X → Multiset L.R) :
    L.mass q (m.bind f) = (m.map (fun i => L.mass q (f i))).sum := by
  rw [mass,Multiset.map_bind,Multiset.sum_bind]
  rfl
set_option maxHeartbeats 4000000 in
lemma cost_bind (m : Multiset X) (f : X → Multiset L.R) :
    L.cost (m.bind f) = (m.map (fun i => L.cost (f i))).sum := by
  rw [cost,Multiset.map_bind,Multiset.sum_bind]
  rfl
end Knit

end SumProductProof

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Grammar.CutDeck

open Function Window
variable {b : ℕ} {D : Type} {rate cap : ℕ} {x : Fin b → Bool}
variable {L : CutDeck b D rate cap}

structure Layout (L : CutDeck b D rate cap) where
  k : ℕ
  W : Window b k
  row : W.V → L.R
  id : L.Id
  part : ∀ v, L.part (row v) = id
  leader : ∃ v, L.name (row v) = id
  term : ∀ v, W.terminal v = L.terminal (row v)
  small : Nat.card W.V ≤ cap
  cross : ∀ d, L.outer (onPorts L.sock row d) ↔ d ∈ Set.range W.stub
  inside : W.Inside (onPorts L.sock row)
  lift : W.G.OpenLift (List.ofFn W.stub)
  pos : (∀ v, W.terminal v = none) → 0 < k

structure Desc (L : CutDeck b D rate cap) where
  rows : Multiset L.R
  spec : ∃ a : L.Layout, Multiset.tab a.row = rows

set_option maxHeartbeats 4000000 in
lemma Desc.ext {L : CutDeck b D rate cap} {a b : L.Desc} (h0 : a.rows = b.rows) : a = b := by
  cases a; cases b; simp_all

namespace Desc
variable (d : L.Desc)
def layout : L.Layout := d.spec.choose
abbrev k := d.layout.k
abbrev W : Window b d.k := d.layout.W
abbrev row := d.layout.row
set_option maxHeartbeats 4000000 in
lemma tab_row : Multiset.tab d.row = d.rows := d.spec.choose_spec
def edge (s : Fin d.k) := onPorts L.sock d.row (d.W.stub s)
abbrev rule (v : d.W.V) := L.rule (d.row v)
abbrev size := d.rows.card
abbrev terms := L.terms d.rows
abbrev mass (q : ℕ) := L.mass q d.rows
abbrev cost := L.cost d.rows
set_option maxHeartbeats 4000000 in
lemma card : Nat.card d.W.V = d.size := (Multiset.card_tab d.row).symm.trans
  (congrArg Multiset.card d.tab_row)
set_option maxHeartbeats 4000000 in
lemma small : d.size ≤ cap := d.card.ge.trans d.layout.small
set_option maxHeartbeats 4000000 in
lemma k_le : d.k ≤ 4*d.size := by
  have h := Nat.card_le_card_of_injective _ d.W.inj
  rw [Nat.card_fin,Nat.card_prod,d.card,Nat.card_fin,mul_comm] at h
  exact h
set_option maxHeartbeats 4000000 in
lemma size_pos : 0 < d.size := Nat.card_pos.trans_eq d.card
set_option maxHeartbeats 4000000 in
lemma terms_zero : d.terms = 0 ↔ ∀ v, d.W.terminal v = none := by
  rw [terms,Knit.terms_zero,← d.tab_row]
  simp [W,row,d.layout.term]
set_option maxHeartbeats 4000000 in
lemma k_pos (h : d.terms = 0) : 0 < d.k := d.layout.pos (d.terms_zero.mp h)
end Desc

set_option maxHeartbeats 4000000 in
lemma finite_desc (L : CutDeck b D rate cap) :
    Finite L.Desc ∧ Nat.card L.Desc ≤ (Nat.card L.R+1)^cap :=
  finite_card_soup (f:=Desc.rows) (fun _ _ => Desc.ext) Desc.small
instance : Finite L.Desc := (finite_desc L).1
set_option maxHeartbeats 4000000 in
lemma card_desc (L : CutDeck b D rate cap) : Nat.card L.Desc ≤ (Nat.card L.R+1)^cap :=
  (finite_desc L).2
def flat (p : Multiset L.Desc) := p.bind Desc.rows

end SumProductProof.Grammar.CutDeck

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Window

open Function Map
variable {I K : Type} {b : ℕ} {k : I → ℕ} (w : ∀ i, Window b (k i))

set_option maxHeartbeats 4000000 in
lemma stub_bijective {p : Dart (Vert w) → Prop}
    (h : ∀ i d, p (inc w i d) ↔ d ∈ Set.range (w i).stub) :
    ∃ e : Stubs k ≃ Subtype p, ∀ s, (e s).val = embedStub w s := by
  let a : Stubs k → Subtype p := fun s =>
    ⟨embedStub w s,(h _ _).mpr (Set.mem_range_self _)⟩
  have i : Injective a := fun _ _ e => embedStub_injective w (congrArg Subtype.val e)
  have o : Surjective a := by
    rintro ⟨⟨⟨j,u⟩,t⟩,m⟩
    obtain ⟨x,e⟩ := (h j (u,t)).mp m
    exact ⟨⟨j,x⟩,Subtype.ext (congrArg (inc w j) e)⟩
  exact ⟨Equiv.ofBijective a ⟨i,o⟩,fun _ => rfl⟩

set_option maxHeartbeats 4000000 in
lemma inBal_boundary [Finite I] {s : Dart (Vert w) → Socket K}
    (p : Socket K → Prop) (hp : ∀ c, p c.swap ↔ p c)
    (h : ∀ i d, p (s (inc w i d)) ↔ d ∈ Set.range (w i).stub)
    (hb : InBal (Multiset.tab s)) : InBal (Multiset.tab (s ∘ embedStub w)) := by
  obtain ⟨e,l⟩ := stub_bijective w (p:=p ∘ s) h
  have a := hb.filter p hp
  rw [Multiset.filter_tab] at a
  refine Eq.mpr (congrArg InBal (Multiset.tab_eq_iff.mpr ⟨e,?_⟩)) a
  exact fun j => congrArg s (l j).symm

end SumProductProof.Window

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Grammar.CutDeck

open Function Window
variable {b : ℕ} {D : Type} {rate cap : ℕ} {x : Fin b → Bool}
variable {L : CutDeck b D rate cap}
variable {I : Type} (d : I → L.Desc)

abbrev arity (i : I) := (d i).k
abbrev windows (i : I) : Window b (arity d i) := (d i).W
abbrev present (v : Vert (windows d)) : L.R := (d v.1).row v.2
abbrev stubs (s : Stubs (arity d)) := (d s.1).edge s.2

set_option maxHeartbeats 4000000 in
lemma tab_present [Finite I] :
    Multiset.tab (present d) = flat (Multiset.tab d) := by
  rw [Multiset.tab_sigma,flat,Multiset.bind,Multiset.map_tab,
    ← funext (fun i => (d i).tab_row)]
  rfl
set_option maxHeartbeats 4000000 in
lemma terminal_present : L.terminal ∘ present d = terminals (windows d) :=
  funext fun v => ((d v.1).layout.term v.2).symm
set_option maxHeartbeats 4000000 in
lemma cross (i : I) (p : Dart (windows d i).V) :
    L.outer (onPorts L.sock (present d) (inc (windows d) i p)) ↔
      p ∈ Set.range (windows d i).stub := (d i).layout.cross p

set_option maxHeartbeats 4000000 in
lemma glue_match {φ : Stubs (arity d) → Stubs (arity d)} (inv : Involutive φ)
    (h : Fits φ (stubs d)) : (glue (windows d) φ inv).Match (onPorts L.sock (present d)) :=
  (match_glue_iff ..).mpr ⟨fun i => (d i).layout.inside,h⟩

variable [Finite I]
set_option maxHeartbeats 4000000 in
lemma bal_flat : Bal L.sock (flat (Multiset.tab d)) ↔ InBal (Multiset.tab (stubs d)) := by
  rw [← tab_present]
  refine ⟨?_,?_⟩
  · rw [Bal,sockets_tab]
    exact inBal_boundary (windows d) (s:=onPorts L.sock (present d))
      L.outer (fun _ => ne_comm) (cross d)
  intro a
  obtain ⟨φ,m,h⟩ := (inBal_tab _).mp a
  exact bal_tab.mpr ⟨_,glue_match d m h⟩

set_option maxHeartbeats 4000000 in
lemma id_injective (hv : L.Valid x (flat (Multiset.tab d))) :
    Injective (fun i => (d i).layout.id) := by
  rw [← tab_present] at hv
  obtain ⟨G,m⟩ := hv.exists_match rfl
  have h := (L.guarantee hv m).1
  intro i j e
  obtain ⟨u,a⟩ := (d i).layout.leader
  obtain ⟨v,g⟩ := (d j).layout.leader
  have k : (⟨i,u⟩ : Vert (windows d)) = ⟨j,v⟩ := h (a.trans (e.trans g.symm))
  exact congrArg Sigma.fst k

set_option maxHeartbeats 4000000 in
lemma desc_injective (hv : L.Valid x (flat (Multiset.tab d))) : Injective d :=
  fun _ _ e => id_injective d hv (congrArg (fun r => r.layout.id) e)

end SumProductProof.Grammar.CutDeck

end
end
