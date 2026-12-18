import Conjectures.MathEncyclopedia.GyarfasSumnerTree.GSProof.GS
import Mathlib.Combinatorics.SetFamily.Shatter

-- Adapted from RaphaelSteiner21/gyarfas-sumner at 403d60e417e1c7c0c7c25b18bb2e7962ab4c2104.
-- Proof authors: Jedrzej Hodor, Freddie Illingworth, Piotr Micek and Raphael Steiner.
-- SPDX-License-Identifier: Apache-2.0
-- Changes: module paths and headers, comment normalization and policy compatibility.

namespace GS
open SimpleGraph
namespace Sampling
variable {W V : Type} {T : SimpleGraph W} {G : SimpleGraph V}

 
def Near (G : SimpleGraph V) (x y : V) : Prop := x = y ∨ G.Adj x y

theorem near_indep {C : Finset V} (hc : G.IsIndepSet C) {x y : V}
    (hx : x ∈ C) (hy : y ∈ C) (h : Near G x y) : x = y := by
  rcases h with h | h
  · exact h
  · exact ((G.isIndepSet_iff.mp hc) hx hy h.ne h).elim

def Realizes (G : SimpleGraph V) (A C : Finset V) : Prop :=
  ∀ D : Finset V, D ⊆ C → ∃ x ∈ A, ∀ y ∈ C, Near G x y ↔ y ∈ D

 


theorem embed_of_realizes [Fintype W] (ht : T.IsTree) {A C : Finset V}
    (ha : G.IsIndepSet A) (hc : G.IsIndepSet C) (real : Realizes G A C)
    (card : C.card = Fintype.card W + (Fintype.card W + 1)) : T ⊴ G := by
  classical
  let lab : (W ⊕ (W ⊕ Unit)) ≃ C := Fintype.equivOfCardEq (by simp [card])
  let f := fun i => (lab i).val
  have inj : Function.Injective f := fun i j he => lab.injective (Subtype.ext he)
  let p := fun w : W => f (.inl w)
  let q := fun w : W => f (.inr (.inl w))
  let z := f (.inr (.inr ()))
  have pm (w) : p w ∈ C := (lab _).property
  have qm (w) : q w ∈ C := (lab _).property
  have zm : z ∈ C := (lab _).property
  have pi : Function.Injective p := fun _ _ he => Sum.inl.inj (inj he)
  have qi : Function.Injective q := fun _ _ he => Sum.inl.inj (Sum.inr.inj (inj he))
  have pq (u v) : p u ≠ q v := fun e => by cases inj e
  have pz (u) : p u ≠ z := fun e => by cases inj e
  have qz (u) : q u ≠ z := fun e => by cases Sum.inr.inj (inj e)
  let D := fun w => C.filter fun y => y = z ∨ y = q w ∨ ∃ u, y = p u ∧ T.Adj w u
  choose r rm rh using fun w => real (D w) (Finset.filter_subset _ _)
  have rz (w) : Near G (r w) z := (rh w _ zm).mpr (Finset.mem_filter.mpr ⟨zm,Or.inl rfl⟩)
  have rq (w) : Near G (r w) (q w) :=
    (rh w _ (qm _)).mpr (Finset.mem_filter.mpr ⟨qm _,Or.inr (Or.inl rfl)⟩)
  have out (w) : r w ∉ C := fun hr => qz w ((near_indep hc hr (qm _) (rq w)).symm.trans
    (near_indep hc hr zm (rz w)))
  have ri : Function.Injective r := by
    intro u v h
    have e := rq u
    rw [h] at e
    rcases (Finset.mem_filter.mp ((rh v _ (qm _)).mp e)).2 with e|e|⟨j,e,_⟩
    · exact (qz u e).elim
    · exact qi e
    · exact (pq j u e.symm).elim
  have cross (u v) : r u ≠ p v := fun e => out u (e.symm ▸ pm v)
  have adj (u v) : G.Adj (r u) (p v) ↔ T.Adj u v := by
    constructor
    · intro h
      rcases (Finset.mem_filter.mp ((rh u _ (pm v)).mp (Or.inr h))).2 with e|e|⟨j,e,hj⟩
      · exact (pz _ e).elim
      · exact (pq _ _ e).elim
      · exact (pi e).symm ▸ hj
    · intro h
      exact ((rh u _ (pm v)).mpr (Finset.mem_filter.mpr
        ⟨pm v,Or.inr (Or.inr ⟨v,rfl,h⟩)⟩)).resolve_left (cross _ _)
  let c := ht.coloringTwo
  let g := fun w => if c w = 0 then p w else r w
  have gi : Function.Injective g := by
    intro u v eq
    unfold g at eq
    split at eq <;> split at eq
    · exact pi eq
    · exact (cross _ _ eq.symm).elim
    · exact (cross _ _ eq).elim
    · exact ri eq
  refine ⟨⟨⟨g,gi⟩,?_⟩⟩
  intro u v
  change G.Adj (g u) (g v) ↔ T.Adj u v
  unfold g
  split <;> split
  · exact iff_of_false (fun h => (G.isIndepSet_iff.mp hc) (pm _) (pm _) h.ne h)
      (fun h => c.valid h (by omega))
  · rw [G.adj_comm, adj, T.adj_comm]
  · exact adj _ _
  · exact iff_of_false (fun h => (G.isIndepSet_iff.mp ha) (rm _) (rm _) h.ne h)
      (fun h => c.valid h (by omega))

noncomputable def mass (C : Finset V) (π : V → ℕ) (S : Set V) : ℕ := by
  classical
  exact ∑ x ∈ C.filter (· ∈ S), π x

def region (G : SimpleGraph V) (P Q : Finset V) : Set V :=
  {x | (∀ v ∈ P, Near G v x) ∧ (∀ v ∈ Q, ¬ Near G v x)}

def Sampler (G : SimpleGraph V) (C : Finset V) (w : Set V → ℕ) (N n l : ℕ) : Prop :=
  ∃ π : V → ℕ, 0 < mass C π Set.univ ∧
    (∀ (P Q : Finset V), P.card + Q.card ≤ N+1 →
      mass C π Set.univ ≤ n * mass C π (region G P Q) →
      w C < (2*l)*w ((C : Set V) ∩ region G P Q)) ∧
    ∃ D : Finset V, D.card ≤ l ∧ ∀ v : V,
      mass C π Set.univ ≤ n * mass C π {x | Near G v x} → ∃ x ∈ D, Near G v x

 



noncomputable def trace (G : SimpleGraph V) (X : Finset V) (v : V) : Finset V := by
  classical
  exact X.filter (Near G v)

def sauer (m D : ℕ) := ∑ i ∈ Finset.range D, m.choose i
def dimBound (k N : ℕ) := (k+(N+N)).choose k
def growth (k N m : ℕ) := (k+sauer m (dimBound k N)).choose k

theorem independentTraces [Fintype W] [Finite V] [DecidableEq V] (ht : T.IsTree)
    (free : ¬ T ⊴ G) {k : ℕ} (hk : G.cliqueNum ≤ k)
    (X A : Finset V) (ha : G.IsIndepSet A) :
    (A.image (trace G X)).card ≤ sauer X.card (dimBound k (Fintype.card W)) := by
  classical
  let B := A.image (trace G X)
  let D := dimBound k (Fintype.card W)
  have small (S : Finset V) (hs : B.Shatters S) : S.card < D := by
    by_contra! h
    rcases ramsey G S k (Fintype.card W + Fintype.card W) h with ⟨K,_,hK⟩ | ⟨C,sub,card,hc⟩
    · exact (clique_iff G k).mp hk K hK
    have hc' := Finset.Shatters.mono_right sub hs
    apply free
    refine embed_of_realizes ht ha hc ?_ (by omega)
    intro Z hz
    obtain ⟨U,hu,he⟩ := hc' hz
    obtain ⟨a,ha',rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨U,hu,hsub⟩ := hc'.exists_superset
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hu
    refine ⟨a,ha',?_⟩
    intro y hy
    have hx : y ∈ X := (Finset.filter_subset _ X) (hsub hy)
    rw [← he, Finset.mem_inter, trace, Finset.mem_filter]
    simp [hx,hy]
  have occ : B.shatterer ⊆ (Finset.range D).biUnion (fun i => X.powersetCard i) := by
    intro S hs
    have sh := Finset.mem_shatterer.mp hs
    obtain ⟨U,hu,hsub⟩ := sh.exists_superset
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hu
    exact Finset.mem_biUnion.mpr ⟨S.card,Finset.mem_range.mpr (small S sh),
      Finset.mem_powersetCard.mpr ⟨hsub.trans (Finset.filter_subset _ _),rfl⟩⟩
  exact B.card_le_card_shatterer.trans ((Finset.card_le_card occ).trans
    (Finset.card_biUnion_le.trans (by simp [sauer,D])))

theorem reps {α β : Type} [DecidableEq β] (X : Finset α) (f : α → β) :
    ∃ S ⊆ X, S.card = (X.image f).card ∧ Set.InjOn f S := by
  classical
  let R := X.image f
  have pr (b : R) : ∃ a ∈ X, f a = b := Finset.mem_image.mp b.property
  choose g hg pe using pr
  have inj : Function.Injective g := fun i j e =>
    Subtype.ext ((pe i).symm.trans ((congrArg f e).trans (pe j)))
  refine ⟨Finset.univ.image g,?_,?_,?_⟩
  · intro x hx
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hx
    exact hg b
  · rw [Finset.card_image_of_injective _ inj]
    simp [R]
  · intro x hx y hy eq
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hy
    rw [pe,pe] at eq
    exact congrArg g (Subtype.ext eq)

theorem traceBound [Fintype W] [Finite V] [DecidableEq V] (ht : T.IsTree)
    (free : ¬ T ⊴ G) {k : ℕ} (hk : G.cliqueNum ≤ k) (X A : Finset V) :
    (A.image (trace G X)).card < growth k (Fintype.card W) X.card := by
  classical
  obtain ⟨S,_,card,inj⟩ := reps A (trace G X)
  by_contra! ge
  rw [← card] at ge
  rcases ramsey G S k (sauer X.card (dimBound k (Fintype.card W))) ge with
    ⟨K,_,hK⟩ | ⟨Y,sub,cy,hy⟩
  · exact (clique_iff G k).mp hk K hK
  · have le := independentTraces ht free hk X Y hy
    rw [Finset.card_image_iff.mpr (inj.mono (Finset.coe_subset.mpr sub))] at le
    omega

section Weights
variable {A : Type}

 
theorem mass_expand (C : Finset V) (f : V → ℕ) (S : Set V) [DecidablePred (· ∈ S)] :
    mass C f S = ∑ x ∈ C, if x ∈ S then f x else 0 := by
  classical
  unfold mass
  convert Finset.sum_filter (s:=C) (fun x => x ∈ S) f using 1
  congr 2

theorem total (C : Finset V) (f : V → ℕ) :
    mass C f Set.univ = ∑ x ∈ C, f x := by
  classical
  simp [mass]

theorem lowerPow (a t : ℕ) : (a+t) * a^t ≤ a * (a+1)^t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ,pow_succ,← Nat.mul_assoc a]
    refine le_trans ?_ (Nat.mul_le_mul_right (a+1) ih)
    rw [← Nat.mul_assoc, mul_right_comm _ (a^t) a, mul_right_comm _ (a^t) (a+1)]
    apply Nat.mul_le_mul_right
    rw [← Nat.add_assoc,Nat.add_mul,one_mul,Nat.mul_add,mul_one]
    omega

theorem contraction {n : ℕ} (hn : 0 < n) (j : ℕ) :
    2^j * (2*n-1)^(2*n*j) ≤ (2*n)^(2*n*j) := by
  have h := lowerPow (2*n-1) (2*n)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ 2*n)] at h
  have b : 2 * (2*n-1)^(2*n) ≤ (2*n)^(2*n) := by
    apply le_of_mul_le_mul_left _ (by omega : 0 < 2*n - 1)
    rw [← Nat.mul_assoc]
    exact le_trans (Nat.mul_le_mul_right _ (by omega)) h
  rw [pow_mul _ (2*n) j,pow_mul _ (2*n) j,← mul_pow]
  exact Nat.pow_le_pow_left b j

 

theorem game (C : Finset V) (hc : C.Nonempty) (F : Finset A) (R : A → Set V)
    {n : ℕ} (hn : 0 < n)
    (hit : ∀ π : V → ℕ, 0 < mass C π Set.univ →
      ∃ a ∈ F, mass C π Set.univ ≤ n * mass C π (R a)) :
    ∃ f : A → ℕ, 0 < mass F f Set.univ ∧
      ∀ x ∈ C, mass F f Set.univ ≤ (4*n)*mass F f {a | x ∈ R a} := by
  classical
  let H := fun (f : A → ℕ) x => mass F f {a | x ∈ R a}
  let W := fun t (f : A → ℕ) x => 2^(t-H f x)
  have rounds (t : ℕ) : ∃ f : A → ℕ, mass F f Set.univ = t ∧
      n^t * mass C (W t f) Set.univ ≤ (2*n-1)^t * C.card := by
    induction t with
    | zero =>
      refine ⟨fun _ => 0, by simp [mass],?_⟩
      simp [W,total]
    | succ t ih =>
      obtain ⟨f,hs,hw⟩ := ih
      have hp : 0 < mass C (W t f) Set.univ := by
        rw [total]
        exact Finset.sum_pos (fun x _ => Nat.pow_pos (by decide)) hc
      obtain ⟨a,ha,hh⟩ := hit _ hp
      let g := fun i => f i + (if i = a then 1 else 0)
      have update (S : Set A) : mass F g S = mass F f S + if a ∈ S then 1 else 0 := by
        simp [mass,g,Finset.sum_add_distrib,ha]
      refine ⟨g,by rw [update,hs]; simp,?_⟩
      have eq : mass C (W (t+1) g) Set.univ + mass C (W t f) (R a) =
          2 * mass C (W t f) Set.univ := by
        rw [total,total,mass_expand,← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro x hx
        have hle : H f x ≤ t := by
          rw [← hs,total]
          exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        have h' : H g x = H f x + if x ∈ R a then 1 else 0 := update _
        unfold W
        rw [h']
        by_cases ha' : x ∈ R a
        · simp [ha',two_mul]
        · simp [ha',show t+1-H f x = (t-H f x)+1 by omega,pow_succ,mul_comm]
      have le : n * mass C (W (t+1) g) Set.univ ≤ (2*n-1) * mass C (W t f) Set.univ := by
        have e := congrArg (n * ·) eq
        rw [Nat.mul_add, ← Nat.mul_assoc,n.mul_comm 2] at e
        rw [Nat.sub_mul,one_mul]
        omega
      rw [pow_succ,pow_succ,Nat.mul_assoc,mul_right_comm (_^_) _ _]
      exact le_trans (Nat.mul_le_mul_left _ le) (by
        rw [mul_left_comm, mul_comm (2*n-1)]
        exact Nat.mul_le_mul_right _ hw)
  let j := 2*C.card
  let t := 2*n*j
  obtain ⟨f,hs,hw⟩ := rounds t
  have pc := Finset.card_pos.mpr hc
  refine ⟨f,by rw [hs]; unfold t j; exact Nat.mul_pos (by omega) (by omega),?_⟩
  intro x hx
  rw [hs]
  change t ≤ 4*n * H f x
  suffices C.card ≤ H f x by
    rw [show t = 4*n*C.card by unfold t j; ac_rfl]
    exact Nat.mul_le_mul_left _ this
  by_contra! lt
  have ws : W t f x ≤ mass C (W t f) Set.univ := by
    rw [total]
    exact Finset.single_le_sum (f := W t f) (fun y _ => Nat.zero_le _) hx
  have le : 2^j * W t f x ≤ 2^t * C.card := by
    apply le_of_mul_le_mul_left _ (Nat.pow_pos hn : 0 < n^t)
    rw [mul_left_comm,← Nat.mul_assoc (n^t),← mul_pow,n.mul_comm 2]
    refine le_trans (Nat.mul_le_mul_left _
      ((Nat.mul_le_mul_left _ ws).trans hw)) ?_
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (contraction hn j)
  have pl : C.card < 2^C.card := Nat.lt_two_pow_self
  have bad := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left pl (by exact Nat.pow_pos (by decide) : 0 < 2^t))
    (show 2^t * 2^C.card ≤ 2^j * W t f x by
      unfold W
      rw [← pow_add,← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by unfold j; omega))
  exact bad.not_ge le
end Weights

 

def NetBound (k N m l : ℕ) : Prop :=
  ∀ {X Y : Type} [DecidableEq X] [DecidableEq Y] (A : Finset X) (B : Finset Y)
    (r : Y → X → Prop) [∀ y, DecidablePred (r y)],
    (∀ S ⊆ A, (B.image (fun y => S.filter (r y))).card < growth k N ((N+1)*S.card)) →
    ∀ f : X → ℕ, 0 < mass A f Set.univ →
    ∃ D ⊆ A, D.card ≤ l ∧ ∀ y ∈ B, mass A f Set.univ ≤ m * mass A f {x | r y x} →
      ∃ x ∈ D, r y x

def EpsilonNet : Prop := ∀ k N m : ℕ, 0 < m → ∃ l : ℕ, 0 < l ∧ NetBound k N m l

theorem growth_mono (k N : ℕ) : Monotone (growth k N) := by
  intro a b h
  exact Nat.choose_le_choose k (Nat.add_le_add_left (Finset.sum_le_sum
    fun i _ => Nat.choose_le_choose i h) k)

abbrev Tests (V : Type) := Finset V × Finset V

def dual (G : SimpleGraph V) (x : V) (i : Tests V) := x ∈ region G i.1 i.2

theorem dualTrace [Fintype W] [Finite V] [DecidableEq V] (ht : T.IsTree)
    (free : ¬ T ⊴ G) {k : ℕ} (hk : G.cliqueNum ≤ k)
    (C : Finset V) (S : Finset (Tests V))
    (size : ∀ i ∈ S, i.1.card + i.2.card ≤ Fintype.card W+1)
    [∀ x, DecidablePred (dual G x)] :
    (C.image (fun y => S.filter (dual G y))).card <
      growth k (Fintype.card W) ((Fintype.card W+1)*S.card) := by
  classical
  let X := S.biUnion fun i => i.1 ∪ i.2
  have small : X.card ≤ (Fintype.card W + 1) * S.card := by
    apply Finset.card_biUnion_le.trans
    rw [mul_comm]
    simpa using Finset.sum_le_card_nsmul S (fun i => (i.1 ∪ i.2).card)
      (Fintype.card W+1) (fun i hi => (Finset.card_union_le _ _).trans (size i hi))
  obtain ⟨A,sub,hc,inj⟩ := reps C fun y => S.filter (dual G y)
  have hi : Set.InjOn (trace G X) A := by
    intro x hx y hy eq
    apply inj hx hy
    ext i
    rw [Finset.mem_filter, Finset.mem_filter]
    refine and_congr_right fun h => ?_
    have test (v) (hv : v ∈ i.1 ∨ v ∈ i.2) : Near G v x ↔ Near G v y := by
      have vin : v ∈ X := Finset.mem_biUnion.mpr ⟨i,h,Finset.mem_union.mpr hv⟩
      have iff : v ∈ trace G X x ↔ v ∈ trace G X y := by rw [eq]
      simp only [trace,Finset.mem_filter,vin,true_and] at iff
      simpa only [Near,eq_comm,G.adj_comm] using iff
    unfold dual region
    simp only [Set.mem_ofPred_eq]
    exact and_congr (forall_congr' fun v => forall_congr' fun hv => test v (Or.inl hv))
      (forall_congr' fun v => forall_congr' fun hv => not_congr (test v (Or.inr hv)))
  rw [← hc,← Finset.card_image_iff.mpr hi]
  exact lt_of_lt_of_le (traceBound ht free hk X A) (growth_mono _ _ small)

theorem primalTrace [Fintype W] [Finite V] [DecidableEq V] (ht : T.IsTree)
    (free : ¬ T ⊴ G) {k : ℕ} (hk : G.cliqueNum ≤ k)
    (A X : Finset V) [∀ v, DecidablePred (Near G v)] :
    (A.image (fun v => X.filter (Near G v))).card <
      growth k (Fintype.card W) ((Fintype.card W+1)*X.card) := by
  have eq : (fun v => X.filter (Near G v)) = trace G X := by
    funext v
    unfold trace
    congr
  rw [eq]
  exact lt_of_lt_of_le (traceBound ht free hk X A)
    (growth_mono _ _ (by rw [Nat.succ_mul]; exact Nat.le_add_left _ _))

theorem cover_cost {I : Type} (C : Finset V) (D : Finset I) (R : I → Set V)
    (w : Set V → ℕ) (zero : w ∅ = 0) (mono : Monotone w)
    (sub : ∀ S T, w (S ∪ T) ≤ w S + w T)
    (cover : ∀ x ∈ C, ∃ i ∈ D, x ∈ R i) :
    w C ≤ ∑ i ∈ D, w ((C : Set V) ∩ R i) := by
  classical
  let U := fun (S : Finset I) => {x | x ∈ C ∧ ∃ i ∈ S, x ∈ R i}
  have le (S : Finset I) : w (U S) ≤ ∑ i ∈ S, w ((C : Set V) ∩ R i) := by
    induction S using Finset.induction_on with
    | empty => simp [U,zero]
    | @insert i S hi ih =>
      rw [Finset.sum_insert hi]
      refine (mono (show U (insert i S) ⊆ ((C : Set V) ∩ R i) ∪ U S from ?_)).trans
        ((sub _ _).trans (Nat.add_le_add_left ih _))
      rintro x ⟨hx,j,hj,h⟩
      rcases Finset.mem_insert.mp hj with rfl|h'
      · exact Or.inl ⟨hx,h⟩
      · exact Or.inr ⟨hx,j,h',h⟩
  exact (mono (show (C : Set V) ⊆ U D from fun x h => ⟨h,cover x h⟩)).trans (le D)

 

theorem lemma19 [Fintype W] (ht : T.IsTree) (k n : ℕ) (hn : 0 < n)
    (net : EpsilonNet) :
    ∃ l : ℕ, 0 < l ∧ ∀ {V : Type} [Finite V] (G : SimpleGraph V), ¬ T ⊴ G →
      G.cliqueNum ≤ k → ∀ (C : Finset V) (w : Set V → ℕ),
      w ∅ = 0 → Monotone w → (∀ S U, w (S ∪ U) ≤ w S + w U) →
      0 < w C → Sampler G C w (Fintype.card W) n l := by
  classical
  obtain ⟨l,hl,hit⟩ := net k (Fintype.card W) (4*n) (by omega)
  refine ⟨l,hl,?_⟩
  intro V _ G free hk C w zero mono sub pos
  let := Fintype.ofFinite V
  let small := fun i : Tests V =>
    i.1.card + i.2.card ≤ Fintype.card W + 1 ∧
      2*l*w ((C : Set V) ∩ region G i.1 i.2) ≤ w C
  let F := Finset.univ.filter small
  let R := fun i : Tests V => region G i.1 i.2
  have witness : ∃ π : V → ℕ, 0 < mass C π Set.univ ∧
      ∀ i ∈ F, n * mass C π (R i) < mass C π Set.univ := by
    by_contra! fail
    have nonempty : C.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by
      rintro rfl
      simp [zero] at pos)
    obtain ⟨f,hf,hfreq⟩ := game C nonempty F R hn fail
    obtain ⟨D,hD,hd,hmeet⟩ := hit F C (dual G)
      (fun S hS => dualTrace ht free hk C S
        (fun i hi => (Finset.mem_filter.mp (hS hi)).2.1)) f hf
    have cost := cover_cost C D R w zero mono sub (fun x hx => hmeet x hx (hfreq x hx))
    have upper : 2*l*w C ≤ l*w C := by
      apply (Nat.mul_le_mul_left (2*l) cost).trans
      rw [Finset.mul_sum]
      have le : ∀ i ∈ D, 2*l*w ((C : Set V) ∩ R i) ≤ w C :=
        fun i hi => (Finset.mem_filter.mp (hD hi)).2.2
      apply (Finset.sum_le_card_nsmul _ _ _ le).trans
      simpa using Nat.mul_le_mul_right (w C) hd
    rw [Nat.mul_assoc] at upper
    have := Nat.mul_pos hl pos
    omega
  obtain ⟨π,hπ,hs⟩ := witness
  refine ⟨π,hπ,?_,?_⟩
  · intro P Q hsize hm
    by_contra! le
    exact hm.not_gt (hs (P,Q) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hsize,le⟩))
  · obtain ⟨D,_,hd,hmeet⟩ := hit C Finset.univ (Near G)
      (fun X _ => primalTrace ht free hk _ X) π hπ
    exact ⟨D,hd,fun v hv => hmeet v (Finset.mem_univ _) (hv.trans
      (Nat.mul_le_mul_right _ (by omega : n ≤ 4*n)))⟩

 



namespace Net
variable {X Y : Type}

def wt (A : Finset X) (f : X → ℕ) (p : X → ℕ) := ∑ x ∈ A, f x * p x

def avg (A : Finset X) (f : X → ℕ) : ℕ → (List X → List X → ℕ) → ℕ
  | 0, p => p [] []
  | l+1, p => wt A f fun x => wt A f fun y => avg A f l fun u v => p (x::u) (y::v)

def flip : List X → List X → (List X → List X → ℕ) → ℕ
  | x::u, y::v, p =>
    flip u v (fun i j => p (x::i) (y::j)) + flip u v (fun i j => p (y::i) (x::j))
  | _, _, p => p [] []

variable (A : Finset X) (f : X → ℕ)

theorem wt_add (p q : X → ℕ) :
    wt A f (fun x => p x + q x) = wt A f p + wt A f q := by
  simp [wt,mul_add,Finset.sum_add_distrib]

theorem wt_mul (p : X → ℕ) (b : ℕ) :
    wt A f (fun x => b * p x) = b * wt A f p := by
  unfold wt
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by dsimp; ac_rfl

theorem wt_const (b : ℕ) : wt A f (fun _ => b) = mass A f Set.univ * b := by
  rw [total,Finset.sum_mul]; rfl

theorem wt_mono (p q : X → ℕ) (hp : ∀ x ∈ A, p x ≤ q x) :
    wt A f p ≤ wt A f q :=
  Finset.sum_le_sum fun x hx => Nat.mul_le_mul_left _ (hp x hx)

theorem wt_comm (p : X → X → ℕ) :
    wt A f (fun x => wt A f (p x)) = wt A f (fun y => wt A f fun x => p x y) := by
  unfold wt
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ac_rfl

theorem avg_wt (l : ℕ) (p : X → List X → List X → ℕ) :
    avg A f l (fun u v => wt A f fun x => p x u v) =
      wt A f (fun x => avg A f l (p x)) := by
  induction l generalizing p with
  | zero => rfl
  | succ l ih =>
    simp only [avg,ih]
    rw [wt_comm A f (fun x y => wt A f fun z => avg A f l fun u v => p x (y::u) (z::v))]
    apply congrArg (wt A f)
    funext y
    exact wt_comm _ _ _

theorem avg_add (l : ℕ) (p q : List X → List X → ℕ) :
    avg A f l (fun u v => p u v + q u v) = avg A f l p + avg A f l q := by
  induction l generalizing p q with
  | zero => rfl
  | succ l ih => simp only [avg,ih,wt_add]

theorem exchange (l : ℕ) (p : List X → List X → ℕ) :
    avg A f l (fun u v => flip u v p) = 2^l * avg A f l p := by
  induction l generalizing p with
  | zero => simp [avg,flip]
  | succ l ih =>
    simp only [avg,flip,avg_add,ih,wt_add,wt_mul]
    let q := fun x y => avg A f l fun u v => p (x::u) (y::v)
    rw [← wt_comm A f q,pow_succ,mul_assoc, two_mul,Nat.mul_add]

theorem avg_le (l b : ℕ) (p : List X → List X → ℕ)
    (h : ∀ u v, List.length u = l → List.length v = l →
      (∀ x ∈ u, x ∈ A) → (∀ x ∈ v, x ∈ A) → p u v ≤ b) :
    avg A f l p ≤ (mass A f Set.univ)^(2*l) * b := by
  induction l generalizing p with
  | zero => simpa [avg] using h [] [] rfl rfl (by simp) (by simp)
  | succ l ih =>
    rw [avg, Nat.mul_succ, pow_add,pow_two, mul_comm (_^_),mul_assoc,mul_assoc,
      ← wt_const, ← wt_const]
    apply wt_mono
    intro x hx
    apply wt_mono
    intro y hy
    apply ih
    exact fun u v hu hv au av => h _ _ (by simp [hu]) (by simp [hv]) (by simp [hx]; exact au)
      (by simp [hy]; exact av)

def reward (r : X → Prop) [DecidablePred r] : List X → ℕ
  | [] => 1
  | x::u => (if r x then 2 else 1) * reward r u

theorem wt_reward (r : X → Prop) [DecidablePred r] (v : List X) :
    wt A f (fun y => reward r (y::v)) =
    (mass A f Set.univ + mass A f {y | r y}) * reward r v := by
  rw [total,mass_expand,← Finset.sum_add_distrib, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : r y <;> simp [reward,h,mul_add,add_mul,two_mul]

theorem avg_low {m l : ℕ} (p : List X → List X → ℕ) (a b : ℕ)
    (rules : Y → X → Prop) [∀ y, DecidablePred (rules y)]
    (h : ∀ u : List X, u.length = l → (∀ x ∈ u, x ∈ A) →
      ∃ y, mass A f Set.univ ≤ m * mass A f {x | rules y x} ∧
      ∀ v, a * reward (rules y) v ≤ b * p u v) :
    (m+1)^l * (mass A f Set.univ)^(2*l) * a ≤ m^l * b * avg A f l p := by
  induction l generalizing p a b with
  | zero =>
    obtain ⟨y,_,le⟩ := h [] rfl (by simp)
    simpa [avg,reward] using le []
  | succ l ih =>
    let W := mass A f Set.univ
    let p' := fun x u v => wt A f fun y => p (x::u) (y::v)
    have bound (x : X) (hx : x ∈ A) :
        (m+1)^l * W^(2*l) * ((m+1)*W*a) ≤ m^l*(m*b)*avg A f l (p' x) := by
      apply ih
      intro u hu au
      obtain ⟨y,hy,le⟩ := h (x::u) (by simp [hu]) (by simp [hx]; exact au)
      refine ⟨y,hy,?_⟩
      intro v
      have ineq := wt_mono A f _ _ (fun z _ => le (z::v))
      rw [wt_mul, wt_mul, wt_reward] at ineq
      have small : (m+1)*W ≤ m*(W+mass A f {x | rules y x}) := by
        rw [Nat.add_mul,Nat.mul_add,one_mul]
        exact Nat.add_le_add_left hy _
      rw [Nat.mul_assoc m b]
      apply le_trans _ (Nat.mul_le_mul_left m ineq)
      apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right a small))
      exact le_of_eq (by unfold W; ac_rfl)
    have all := wt_mono A f _ _ bound
    rw [wt_const,wt_mul] at all
    have en : avg A f (l+1) p = wt A f (fun x => avg A f l (p' x)) := by
      simp only [p',avg,avg_wt]
    rw [en,pow_succ,Nat.mul_succ 2 l,pow_add _ (2*l) 2,pow_two,pow_succ m]
    unfold W at all
    apply le_trans _ (all.trans (le_of_eq (by ac_rfl)))
    exact le_of_eq (by ac_rfl)

theorem flip_sum (u v : List X) (D : Finset Y) (p : Y → List X → List X → ℕ) :
    flip u v (fun i j => ∑ y ∈ D, p y i j) = ∑ y ∈ D, flip u v (p y) := by
  induction u generalizing v p with
  | nil => simp [flip]
  | cons x u ih =>
    cases v <;> simp only [flip,ih,Finset.sum_add_distrib]

theorem flip_mul (u v : List X) (a : ℕ) (p : List X → List X → ℕ) :
    flip u v (fun i j => a * p i j) = a * flip u v p := by
  induction u generalizing v p with
  | nil => simp [flip]
  | cons x u ih =>
    cases v <;> simp only [flip,ih,mul_add]

variable [DecidableEq X]

def score (S : Finset X) (i j : List X) : ℕ :=
  if ∀ x ∈ i, x ∉ S then reward (· ∈ S) j else 0

theorem score_step (S : Finset X) (x y : X) (i j : List X) :
    score S (x::i) (y::j) =
      (if x ∈ S then 0 else if y ∈ S then 2 else 1) * score S i j := by
  unfold score
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;>
    by_cases h : ∀ a ∈ i, a ∉ S <;> simp [reward,hx,hy,h]

theorem flip_score (S : Finset X) (u v : List X) (len : v.length = u.length) :
    flip u v (score S) ≤ 2^u.length := by
  induction u generalizing v with
  | nil => simp [flip,score,reward]
  | cons x u ih =>
    cases v with
    | nil => simp at len
    | cons y v =>
      simp only [flip,score_step,flip_mul,List.length_cons,pow_succ]
      have := ih v (by simpa using len)
      by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp [hx,hy] <;> omega

omit [DecidableEq X] in
theorem flip_mono (S : Finset X) (u v : List X) (same : u.length = v.length)
    (hu : ∀ x ∈ u, x ∈ S) (hv : ∀ x ∈ v, x ∈ S)
    (p q : List X → List X → ℕ)
    (h : ∀ i j : List X, i.length = u.length → (∀ x ∈ i, x ∈ S) →
      (∀ x ∈ j, x ∈ S) → p i j ≤ q i j) : flip u v p ≤ flip u v q := by
  induction u generalizing v p q with
  | nil => exact h [] [] rfl (by simp) (by simp)
  | cons x u ih =>
    cases v with
    | nil => simp at same
    | cons y v =>
      simp only [List.forall_mem_cons] at hu hv
      rw [flip,flip]
      apply Nat.add_le_add
      · exact ih v (by simpa using same) hu.2 hv.2 _ _ fun i j hi si sj => h _ _ (by simp [hi])
          (List.forall_mem_cons.mpr ⟨hu.1,si⟩) (List.forall_mem_cons.mpr ⟨hv.1,sj⟩)
      · exact ih v (by simpa using same) hu.2 hv.2 _ _ fun i j hi si sj => h _ _ (by simp [hi])
          (List.forall_mem_cons.mpr ⟨hv.1,si⟩) (List.forall_mem_cons.mpr ⟨hu.1,sj⟩)

theorem reward_restrict (S : Finset X) (r : X → Prop) [DecidablePred r]
    (j : List X) (hj : ∀ x ∈ j, x ∈ S) :
    reward r j = reward (· ∈ S.filter r) j := by
  induction j with
  | nil => rfl
  | cons x j ih =>
    rw [reward,reward,ih (List.forall_mem_cons.mp hj).2]
    simp [Finset.mem_filter,(List.forall_mem_cons.mp hj).1]

theorem flip_bound [DecidableEq Y] (B : Finset Y) (r : Y → X → Prop)
    [∀ y, DecidablePred (r y)] (k N l : ℕ)
    (tr : ∀ S ⊆ A, (B.image (fun y => S.filter (r y))).card < growth k N ((N+1)*S.card))
    (p : List X → List X → ℕ)
    (miss : ∀ i : List X, i.length = l → (∀ x ∈ i, x ∈ A) →
      ∃ y ∈ B, (∀ x ∈ i, ¬ r y x) ∧ ∀ j, p i j = reward (r y) j)
    (u v : List X) (hu : u.length = l) (hv : v.length = l)
    (au : ∀ x ∈ u, x ∈ A) (av : ∀ x ∈ v, x ∈ A) :
    flip u v p ≤ growth k N ((N+1)*(2*l)) * 2^l := by
  let S := u.toFinset ∪ v.toFinset
  let D := B.image (fun y => S.filter (r y))
  have sub : S ⊆ A := by
    intro x hx
    rcases Finset.mem_union.mp hx with h|h
    · exact au x (List.mem_toFinset.mp h)
    · exact av x (List.mem_toFinset.mp h)
  have card : S.card ≤ 2*l := by
    have h := (Finset.card_union_le u.toFinset v.toFinset).trans
      (Nat.add_le_add u.toFinset_card_le v.toFinset_card_le)
    exact h.trans (by omega)
  have d : D.card ≤ growth k N ((N+1)*(2*l)) := (tr _ sub).le.trans
    (growth_mono _ _ (Nat.mul_le_mul_left _ card))
  apply le_trans (flip_mono S u v (hu.trans hv.symm) (fun _ hx => Finset.mem_union_left _ (List.mem_toFinset.mpr hx))
    (fun _ hx => Finset.mem_union_right _ (List.mem_toFinset.mpr hx))
    p (fun i j => ∑ a ∈ D, score a i j) ?_)
  · rw [flip_sum]
    have h := Finset.sum_le_card_nsmul D (fun a => flip u v (score a)) (2^l)
      (fun a _ => hu ▸ flip_score a u v (hv.trans hu.symm))
    exact h.trans (by simpa using Nat.mul_le_mul_right (2^l) d)
  · intro i j hi si sj
    obtain ⟨y,hy,hm,he⟩ := miss i (hi.trans hu) (fun x hx => sub (si x hx))
    have hn : ∀ x ∈ i, x ∉ S.filter (r y) := fun x hx h => hm x hx (Finset.mem_filter.mp h).2
    apply le_trans _ (Finset.single_le_sum (f:= fun a => score a i j) (fun _ _ => Nat.zero_le _)
      (show S.filter (r y) ∈ D from Finset.mem_image_of_mem _ hy))
    rw [he,score,ite_eq_left hn,reward_restrict S _ j sj]

theorem enough (k N m l : ℕ)
    (room : m^l * growth k N ((N+1)*(2*l)) < (m+1)^l) :
    NetBound k N m l := by
  classical
  intro X Y _ _ A B r _ tr f pos
  by_contra! hn
  have bad (i : List X) : ∃ y ∈ B, mass A f Set.univ ≤ m * mass A f {x | r y x} ∧
      ∀ x ∈ i, ¬ r y x ∨ x ∉ A ∨ i.length ≠ l := by
    let S := if i.length = l then i.toFinset ∩ A else ∅
    have sub : S ⊆ A := by unfold S; split; exact Finset.inter_subset_right; exact Finset.empty_subset _
    have len : S.card ≤ l := by
      unfold S; split
      · exact (Finset.card_le_card Finset.inter_subset_left).trans (i.toFinset_card_le.trans
          (by omega))
      · simp
    obtain ⟨y,hy,hm,h⟩ := hn S sub len
    refine ⟨y,hy,hm,fun x hx => ?_⟩
    by_cases ax : x ∈ A
    · by_cases hi : i.length = l
      · exact Or.inl (h x (by simp [S,hi,hx,ax]))
      exact Or.inr (Or.inr hi)
    exact Or.inr (Or.inl ax)
  choose y hb hm miss using bad
  let p := fun i => reward (r (y i))
  have upper := avg_le A f l (growth k N ((N+1)*(2*l)) * 2^l) (fun u v => flip u v p)
    (flip_bound A B r k N l tr p (fun i hi si =>
      ⟨y i,hb i,fun x hx => (miss i x hx).resolve_right
        (not_or.mpr ⟨not_not.mpr (si x hx),not_not.mpr hi⟩),fun _ => rfl⟩))
  have lower := avg_low A f (m := m) (l := l) p 1 1 r (fun i _ _ => ⟨y i,hm i,fun _ => le_rfl⟩)
  rw [exchange,mul_comm _ (2^l),← mul_assoc,mul_comm _ (2^l),mul_assoc] at upper
  have cap := le_of_mul_le_mul_left upper (Nat.pow_pos (by decide : 0 < 2))
  rw [mul_one,mul_one] at lower
  have end' := lower.trans (Nat.mul_le_mul_left _ cap)
  rw [mul_comm (mass A f Set.univ ^ _),← mul_assoc] at end'
  exact (Nat.mul_lt_mul_of_pos_right room (Nat.pow_pos pos : 0 < mass A f Set.univ ^ (2*l))).not_ge end'

 
theorem chooseBound (a r : ℕ) : a.choose r ≤ (a+1)^r := by
  induction a generalizing r with
  | zero => cases r <;> simp
  | succ a ih =>
    cases r with
    | zero => simp
    | succ r =>
      rw [Nat.choose_succ_succ,pow_succ (a+1+1), Nat.mul_succ, add_comm]
      apply Nat.add_le_add
      · exact (ih (r+1)).trans (by rw [pow_succ]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) r))
      · exact (ih r).trans (Nat.pow_le_pow_left (by omega) r)

theorem exp_big (c b z : ℕ) : ∃ j ≥ z, c*j^b < 2^j := by
  induction b generalizing z with
  | zero =>
    refine ⟨c+z,by omega,?_⟩
    rw [pow_zero,mul_one]
    exact lt_of_le_of_lt (Nat.le_add_right _ _) Nat.lt_two_pow_self
  | succ b ih =>
    obtain ⟨j,hj,h⟩ := ih (z + b + 1)
    refine ⟨4*j,by omega,?_⟩
    rw [mul_pow,pow_succ j,show 4 = 2^2 by decide,← pow_mul]
    calc
      _ = (c*j^b)*j * 2^(2*(b+1)) := by ac_rfl
      _ < 2^j*2^j * 2^(2*(b+1)) := by
        exact Nat.mul_lt_mul_of_pos_right
          (Nat.mul_lt_mul_of_lt_of_le h Nat.lt_two_pow_self.le (by omega)) (Nat.pow_pos (by decide))
      _ ≤ _ := by
        rw [← pow_add,← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega)

theorem majorant (k N m : ℕ) :
    ∃ c b : ℕ, ∀ j : ℕ, 0 < j → growth k N ((N+1)*(2*(m*j))) ≤ c * j^b := by
  let D := dimBound k N
  let u := (N+1)*(2*m)
  let d := (u+1)^D
  refine ⟨(k+D*d+1)^k,D*k,?_⟩
  intro j hj
  have sum : sauer ((N+1)*(2*(m*j))) D ≤ D * (d * j^D) := by
    rw [show (N+1)*(2*(m*j))=u*j by unfold u; ac_rfl]
    have ub (i : ℕ) (hi : i ∈ Finset.range D) : (u*j).choose i ≤ d*j^D := by
      have h := Finset.mem_range.mp hi
      apply (chooseBound (u*j) i).trans
      unfold d
      rw [← mul_pow]
      apply (Nat.pow_le_pow_left (show u*j+1 ≤ (u+1)*j by rw [Nat.succ_mul]; omega) i).trans
      exact Nat.pow_le_pow_right (by exact Nat.mul_pos (Nat.succ_pos _) hj) h.le
    simpa [sauer] using Finset.sum_le_card_nsmul _ _ _ ub
  unfold growth
  apply (chooseBound _ _).trans
  rw [pow_mul,← mul_pow]
  apply Nat.pow_le_pow_left
  have h1 : 1 ≤ j^D := Nat.pow_pos hj
  have h2 := Nat.mul_le_mul_left k h1
  rw [Nat.add_mul (k+D*d) 1, Nat.add_mul k (D*d),Nat.mul_assoc D,one_mul]
  unfold D at *
  omega

end Net

theorem epsilonNet : EpsilonNet := by
  intro k N m hm
  obtain ⟨c,b,h⟩ := Net.majorant k N m
  obtain ⟨j,hj,hj'⟩ := Net.exp_big c b 1
  have pw : 2*m^m ≤ (m+1)^m := by
    apply le_of_mul_le_mul_left _ hm
    rw [← mul_assoc,mul_comm m 2,two_mul]
    exact lowerPow m m
  refine ⟨m*j,Nat.mul_pos hm hj,Net.enough _ _ _ _ ?_⟩
  have le := Nat.pow_le_pow_left pw j
  rw [mul_pow,← pow_mul,← pow_mul] at le
  rw [mul_comm]
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (lt_of_le_of_lt (h j hj) hj')
    (Nat.pow_pos hm)) le

theorem sampling [Fintype W] (ht : T.IsTree) (k n : ℕ) (hn : 0 < n) :
    ∃ l : ℕ, 0 < l ∧ ∀ {V : Type} [Finite V] (G : SimpleGraph V), ¬ T ⊴ G →
      G.cliqueNum ≤ k → ∀ (C : Finset V) (w : Set V → ℕ),
      w ∅ = 0 → Monotone w → (∀ S U, w (S ∪ U) ≤ w S + w U) →
      0 < w C → Sampler G C w (Fintype.card W) n l :=
  lemma19 ht k n hn epsilonNet

end Sampling
end GS
