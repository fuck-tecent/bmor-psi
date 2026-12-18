import Conjectures.MathEncyclopedia.GyarfasSumnerTree.GSProof.Ordinary

-- Adapted from RaphaelSteiner21/gyarfas-sumner at 403d60e417e1c7c0c7c25b18bb2e7962ab4c2104.
-- Proof authors: Jedrzej Hodor, Freddie Illingworth, Piotr Micek and Raphael Steiner.
-- SPDX-License-Identifier: Apache-2.0
-- Changes: module paths and headers, comment normalization and policy compatibility.

namespace GS
open SimpleGraph

def O18Inc (P : List ℕ) := P.Pairwise (· < ·)

 



structure O18Alphabet (k h : ℕ) where
  V : Type
  G : SimpleGraph V
  clique : G.CliqueFree (k+1)
  v : List ℕ → V
  f : ℕ → V → V
  ext : ℕ → V → V
  distinct : ∀ i j P Q, O18Inc (i::P) → O18Inc (j::Q) → v (i::P) = v (j::Q) → i = j
  arrow : ∀ i P, O18Inc (i::P) → G.Adj (v P) (f i (v P))
  cons : ∀ i P, O18Inc (i::P) → f i (v P) = v (i::P)
  append : ∀ P e, O18Inc (P ++ [e]) → ext e (v P) = v (P ++ [e])
  ord : V → V → Prop
  ltNe : ∀ x y, ord x y → x ≠ y
  trans : ∀ x y z, ord x y → ord y z → ord x z
  compare : ∀ x y, x ≠ y → ord x y ∨ ord y x
  shiftOrd : ∀ P Q e, O18Inc (P ++ [e]) → O18Inc (Q ++ [e]) →
    ord (v P) (v Q) → ord (ext e (v P)) (ext e (v Q))
  shiftAdj : ∀ P Q e, O18Inc (P ++ [e]) → O18Inc (Q ++ [e]) →
    (G.Adj (v P) (v Q) ↔ G.Adj (ext e (v P)) (ext e (v Q)))
  b : ℕ → ℕ
  cap : ∀ i Q, O18Inc Q → (∀ j ∈ Q, i < j) →
    ∀ S : Finset V, (∀ x ∈ S, ∃ U, O18Inc (i::U) ∧ v (i::U) = x) →
      (∀ x ∈ S, G.Adj (v Q) x) → S.card ≤ b i
  forced : ∀ (i : ℕ → ℕ) (P : ℕ → List ℕ) (W : ℕ → ℕ → List ℕ),
    (∀ l, l < h → i l < i (l+1)) →
    (∀ l, O18Inc (i l :: P l)) → (∀ l j, O18Inc (j :: W l j)) →
    (∀ l m, l < m → m ≤ h →
      (G.Adj (v (i m :: P m)) (v (i l :: P l)) ↔ m = l+1)) →
    ∃ l, l < h ∧ ∀ j, i l < j → j < i (l+1) →
      G.Adj (v (j :: W l j)) (v (i l :: P l)) →
      ∃ m, ∀ e, m ≤ e →
        f j (v (i (l+1) :: P (l+1))) = ext e (v (j :: W l j)) →
        v (j :: W l j) = ext e (v (j :: W l j))

 



structure O18Edge {k h : ℕ} (a : O18Alphabet k h) where
  U : List ℕ
  Q : List ℕ
  inc : O18Inc (0 :: U)
  incQ : O18Inc (0 :: Q)
  dis : U.Disjoint Q
  sibling : U = [] → ∃ q, Q = [q]
  reindex : ∀ σ : ℕ → ℕ, StrictMono σ →
    a.G.Adj (a.v (Q.map σ)) (a.v ((0 :: U).map σ))
  transfer : ∀ (i j x y z t : ℕ) (L R M N : List ℕ),
    L.length + 1 + R.length = U.length →
    L.length = M.length → R.length = N.length →
    x ≠ y → z ≠ t →
    O18Inc (i :: (L ++ x :: R)) → O18Inc (i :: (L ++ y :: R)) →
    O18Inc (j :: (M ++ z :: N)) → O18Inc (j :: (M ++ t :: N)) →
    a.v (i :: (L ++ x :: R)) = a.v (i :: (L ++ y :: R)) →
    a.v (j :: (M ++ z :: N)) = a.v (j :: (M ++ t :: N))

theorem o18IncMap {P : List ℕ} (hp : O18Inc P) {σ : ℕ → ℕ} (mono : StrictMono σ) :
    O18Inc (P.map σ) := by
  unfold O18Inc at *
  rw [List.pairwise_map]
  exact hp.imp (fun lt => mono lt)

theorem o18Prepend {i j : ℕ} {P : List ℕ} (lt : i < j) (h : O18Inc (j::P)) :
    O18Inc (i::j::P) := by
  apply List.pairwise_cons.mpr
  refine ⟨?_,h⟩
  intro x hx
  rcases List.mem_cons.mp hx with rfl | tail
  · exact lt
  · exact lt.trans ((List.pairwise_cons.mp h).1 _ tail)

theorem o18Extend {P : List ℕ} (inc : O18Inc P) {e : ℕ} (big : ∀ x ∈ P, x < e) :
    O18Inc (P ++ [e]) := by
  exact List.pairwise_append.mpr ⟨inc,List.pairwise_singleton _ _,by simpa using big⟩

theorem o18Extension (P Q : List ℕ) (hp : O18Inc P) (hq : O18Inc Q) (n : ℕ) :
    ∃ e, n ≤ e ∧ O18Inc (P ++ [e]) ∧ O18Inc (Q ++ [e]) := by
  let M := (P ++ Q).toFinset.sup id
  have big (x : ℕ) (hx : x ∈ P ++ Q) : x < M + n + 1 :=
    Nat.lt_succ_of_le (le_trans (Finset.le_sup (f := id) (List.mem_toFinset.mpr hx))
      (Nat.le_add_right _ _))
  exact ⟨M+n+1,by omega,o18Extend hp (fun x hx => big _ (List.mem_append_left _ hx)),
    o18Extend hq (fun x hx => big _ (List.mem_append_right _ hx))⟩

variable {k h : ℕ} {a : O18Alphabet k h}

 

theorem o18Nonsibling (E : O18Edge a) : 0 < E.U.length := by
  classical
  by_contra! bad
  have en := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero bad)
  obtain ⟨q,hq⟩ := E.sibling en
  have qpos : 0 < q := (List.pairwise_cons.mp E.incQ).1 q (by simp [hq])
  let v := fun n => a.v [n*q]
  have inj : Function.Injective v := by
    intro i j he
    have eq : i*q = j*q := a.distinct _ _ _ _ (List.pairwise_singleton _ _)
      (List.pairwise_singleton _ _) he
    exact Nat.eq_of_mul_eq_mul_right qpos eq
  have edge (i j : ℕ) (ij : i < j) : a.G.Adj (v j) (v i) := by
    let σ := fun n => i*q + n*(j-i)
    have mono : StrictMono σ := fun x y lt =>
      Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right lt (by omega)) _
    have eq : σ q = j*q := by
      unfold σ
      rw [Nat.mul_comm q,← Nat.add_mul,Nat.add_sub_of_le ij.le]
    simpa [en,hq,eq,show σ 0 = i*q by simp [σ]] using E.reindex σ mono
  apply a.clique ((Finset.range (k+1)).image v)
  refine ⟨?_,by rw [Finset.card_image_of_injective _ inj,Finset.card_range]⟩
  intro x hx y hy ne
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
  rcases lt_or_gt_of_ne (show i ≠ j from fun e => ne (congrArg v e)) with lt | gt
  · exact (edge i j lt).symm
  · exact edge j i gt

 

theorem o18Collision (E : O18Edge a) (L R : List ℕ) (z : ℕ) (ez : E.U = L ++ z :: R) :
    ∃ (M N : List ℕ) (x y : ℕ), L.length = M.length ∧ R.length = N.length ∧
      x ≠ y ∧ O18Inc (0 :: (M ++ x :: N)) ∧ O18Inc (0 :: (M ++ y :: N)) ∧
      a.v (0 :: (M ++ x :: N)) = a.v (0 :: (M ++ y :: N)) := by
  classical
  have inc := E.inc
  rw [ez] at inc
  have zip := List.pairwise_append.mp (List.pairwise_cons.mp inc).2
  have pos : 0 < z := (List.pairwise_cons.mp inc).1 z (by simp)
  have zl : z ∉ L := fun hz => (Nat.lt_irrefl z) (zip.2.2 z hz z (by simp))
  have zr : z ∉ R := fun hz => (Nat.lt_irrefl z) ((List.pairwise_cons.mp zip.2.1).1 z hz)
  have zq : z ∉ E.Q := E.dis (show z ∈ E.U by simp [ez])
  let n := a.b 0 + 1
  let σ (p : Fin n) (x : ℕ) := x*n + if x = z then p.val else 0
  let ρ := fun x => x*n
  have mono (p : Fin n) : StrictMono (σ p) := by
    intro i j ij
    have := Nat.mul_le_mul_right n (show i+1 ≤ j from ij)
    rw [Nat.succ_mul] at this
    unfold σ
    split <;> split <;> omega
  have fixed (p : Fin n) (S : List ℕ) (hs : z ∉ S) : S.map (σ p) = S.map ρ :=
    List.map_congr_left fun x hx => by simp [σ,ρ,show x ≠ z from fun e => hs (e ▸ hx)]
  have zero (p : Fin n) : σ p 0 = 0 := by simp [σ,pos.ne]
  let P := fun p => (L.map ρ ++ σ p z :: R.map ρ)
  have eq (p : Fin n) : (0::E.U).map (σ p) = 0 :: P p := by
    simp only [P,ez,List.map_cons,List.map_append,zero,fixed p L zl,fixed p R zr]
  have good (p : Fin n) : O18Inc (0 :: P p) := eq p ▸ o18IncMap E.inc (mono p)
  let v := fun p => a.v (0 :: P p)
  have fail : ¬ Function.Injective v := by
    intro inj
    have hp : O18Inc (0 :: E.Q.map ρ) := by
      let p : Fin n := ⟨0,Nat.zero_lt_succ _⟩
      simpa only [List.map_cons,zero,fixed p E.Q zq] using o18IncMap E.incQ (mono p)
    have b := a.cap 0 _ (List.pairwise_cons.mp hp).2 (List.pairwise_cons.mp hp).1
      (Finset.univ.image v) (by
        intro x hx
        obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hx
        exact ⟨P p,good p,rfl⟩) (by
        intro x hx
        obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hx
        simpa only [eq,fixed p E.Q zq] using E.reindex (σ p) (mono p))
    rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin] at b
    exact Nat.not_succ_le_self _ b
  unfold Function.Injective at fail
  push Not at fail
  obtain ⟨p,q,he,ne⟩ := fail
  exact ⟨L.map ρ,R.map ρ,σ p z,σ q z,by simp,by simp,
    fun e => ne (Fin.ext (by simpa [σ] using e)),good p,good q,he⟩

 

theorem o18Change (E : O18Edge a) {i x y : ℕ} {L R : List ℕ}
    (size : L.length + 1 + R.length = E.U.length)
    (hx : O18Inc (i :: (L ++ x :: R))) (hy : O18Inc (i :: (L ++ y :: R))) :
    a.v (i :: (L ++ x :: R)) = a.v (i :: (L ++ y :: R)) := by
  by_cases same : x = y
  · rw [same]
  let P := E.U.take L.length
  let Q := E.U.drop L.length
  have eq : E.U = P ++ Q := (List.take_append_drop _ _).symm
  have len : P.length = L.length := by simp [P,Nat.min_eq_left (by omega : L.length ≤ E.U.length)]
  obtain ⟨z,R',hz⟩ := List.exists_cons_of_ne_nil (show Q ≠ [] from by
    intro h; rw [h,List.append_nil] at eq; have := congrArg List.length eq; omega)
  rw [hz] at eq
  have len' : R'.length = R.length := by
    have el := congrArg List.length eq
    rw [List.length_append,List.length_cons] at el
    omega
  obtain ⟨M,N,u,v,em,en,ne,hu,hv,h⟩ := o18Collision E P R' z eq
  exact E.transfer 0 i u v x y M N L R (by omega) (by omega) (by omega) ne same hu hv hx hy h

def O18Uniform (a : O18Alphabet k h) (t : ℕ) : Prop :=
  ∀ i P Q, P.length = t → Q.length = t → O18Inc (i::P) → O18Inc (i::Q) →
    a.v (i::P) = a.v (i::Q)

 

theorem o18Tighten (E : O18Edge a) (i : ℕ) (P L : List ℕ) (s : ℕ)
    (size : L.length + P.length = E.U.length)
    (inc : O18Inc (i :: (L ++ P)))
    (lower : ∀ x ∈ i :: L, x < s) (upper : ∀ x ∈ P, s ≤ x) :
    a.v (i :: (L ++ P)) = a.v (i :: (L ++ List.range' s P.length)) := by
  induction P generalizing L s with
  | nil => simp
  | cons x P ih =>
    have sx := upper x (by simp)
    have hp := (List.pairwise_append.mp (List.pairwise_cons.mp inc).2).2.1
    have hx := (List.pairwise_cons.mp hp).1
    have inc' : O18Inc (i :: (L ++ s :: P)) := by
      have fst := (List.pairwise_append.mp (show O18Inc ((i :: L) ++ x :: P) from inc)).1
      exact List.pairwise_append.mpr ⟨fst,List.pairwise_cons.mpr
        ⟨fun y hy => lt_of_le_of_lt sx (hx y hy),(List.pairwise_cons.mp hp).2⟩,by
          intro y hy z hz
          rcases List.mem_cons.mp hz with rfl | hz
          · exact lower y hy
          · exact lt_trans (lower y hy) (lt_of_le_of_lt sx (hx z hz))⟩
    rw [o18Change E (y := s) (by rw [List.length_cons] at size; omega) inc inc']
    have step := ih (L ++ [s]) (s+1) (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
      using size) (by simpa using inc') (by
      intro y hy
      change y ∈ (i::L) ++ [s] at hy
      rcases List.mem_append.mp hy with prev | last
      · exact Nat.lt_succ_of_lt (lower y prev)
      · simp at last; omega) (fun y hy => lt_of_le_of_lt sx (hx y hy))
    simpa [List.range'_succ] using step

theorem o18Base (E : O18Edge a) : O18Uniform a E.U.length := by
  intro i P Q hp hq inc inc'
  have go (S : List ℕ) (hs : S.length = E.U.length) (good : O18Inc (i::S)) :
      a.v (i::S) = a.v (i :: List.range' (i+1) E.U.length) := by
    rw [← hs]
    exact o18Tighten E i S [] (i+1) (by simp [hs]) good (by simp)
      (fun x hx => (List.pairwise_cons.mp good).1 x hx)
  exact (go P hp inc).trans (go Q hq inc').symm

theorem o18Range (i n : ℕ) : O18Inc (i :: List.range' (i+1) n) := by
  rw [← List.range'_succ]
  exact List.pairwise_lt_range'

 


theorem o18Lift {t : ℕ} (positive : 0 < t) (u : O18Uniform a t) :
    O18Uniform a (t+1) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero positive.ne'
  intro i P Q lp lq gp gq
  obtain ⟨x,P,rfl⟩ := List.exists_cons_of_ne_nil (show P ≠ [] by intro ep; simp [ep] at lp)
  obtain ⟨y,Q,rfl⟩ := List.exists_cons_of_ne_nil (show Q ≠ [] by intro eq; simp [eq] at lq)
  let T := fun z => z :: List.range' (z+1) n
  have prep (z : ℕ) (hz : i < z) : O18Inc (i::T z) := o18Prepend hz (o18Range z n)
  have ix := (List.pairwise_cons.mp gp).1 x (by simp)
  have iy := (List.pairwise_cons.mp gq).1 y (by simp)
  obtain ⟨e,_,ex,ey⟩ := o18Extension _ _ (prep x ix) (prep y iy) 0
  have move (z : ℕ) (R : List ℕ) (lr : (z::R).length = (n+1)+1)
      (gr : O18Inc (i::z::R)) (he : O18Inc ((i::T z) ++ [e])) :
      a.v (i::z::R) = a.ext e (a.v (i::T z)) := by
    have rest : a.v (z::R) = a.v (T z ++ [e]) :=
      u z R _ (Nat.succ.inj lr) (by simp) (List.pairwise_cons.mp gr).2
        (List.pairwise_cons.mp he).2
    rw [a.append _ _ he]
    change a.v (i::z::R) = a.v (i::(T z ++ [e]))
    rw [← a.cons _ _ gr,← a.cons i (T z ++ [e]) he,rest]
  have middle := u i (T x) (T y) (by simp [T]) (by simp [T]) (prep x ix) (prep y iy)
  rw [move x P lp gp ex, move y Q lq gq ey,middle]

theorem o18All (E : O18Edge a) (t : ℕ) : O18Uniform a (E.U.length + t) := by
  induction t with
  | zero => exact o18Base E
  | succ t ih => exact o18Lift (t := E.U.length+t) (Nat.add_pos_left (o18Nonsibling E) _) ih

 
def o18Rep (E : O18Edge a) (i t : ℕ) := i :: List.range' (i+1) (E.U.length+t)

theorem o18Good (E : O18Edge a) (i t : ℕ) : O18Inc (o18Rep E i t) :=
  o18Range _ _

theorem o18First22 (E : O18Edge a) (i j t : ℕ) (lt : i < j) :
    a.f i (a.v (o18Rep E j t)) = a.v (o18Rep E i (t+1)) := by
  have good := o18Prepend lt (o18Good E j t)
  rw [a.cons i (o18Rep E j t) good]
  exact o18All E (t+1) i (o18Rep E j t) (List.range' (i+1) (E.U.length+(t+1))) (by simp [o18Rep,Nat.add_assoc]) (by simp)
    good (o18Good E i (t+1))

theorem o18Second22 (E : O18Edge a) (i t e : ℕ) (late : O18Inc (o18Rep E i t ++ [e])) :
    a.ext e (a.v (o18Rep E i t)) = a.v (o18Rep E i (t+1)) := by
  rw [a.append _ _ late]
  exact o18All E (t+1) i (List.range' (i+1) (E.U.length+t) ++ [e])
    (List.range' (i+1) (E.U.length+(t+1))) (by simp [Nat.add_assoc]) (by simp)
    late (o18Good E i (t+1))

 
theorem o18Reduce (E : O18Edge a) : Nonempty (O18Words k h) := by
  let c := fun i t => a.v (o18Rep E i t)
  refine ⟨{
    V := a.V
    G := a.G
    clique := a.clique
    c := c
    distinct := fun i j t u eq =>
      a.distinct i j _ _ (o18Good E i t) (o18Good E j u) eq
    f := a.f
    arrow := fun i j t lt => a.arrow _ _ (o18Prepend lt (o18Good E j t))
    step := o18First22 E
    shiftEq := ?_
    shiftAdj := ?_
    ord := a.ord
    ltNe := a.ltNe
    trans := a.trans
    compare := fun _ _ => a.compare _ _
    shiftOrd := ?_
    b := a.b
    cap := ?_
    forced := ?_ }⟩
  · intro i t u eq
    obtain ⟨e,_,et,eu⟩ := o18Extension _ _ (o18Good E i t) (o18Good E i u) 0
    unfold c at *
    rw [← o18Second22 E i t e et,← o18Second22 E i u e eu,eq]
  · intro i j t u
    obtain ⟨e,_,et,eu⟩ := o18Extension _ _ (o18Good E j t) (o18Good E i u) 0
    unfold c
    rw [← o18Second22 E j t e et,← o18Second22 E i u e eu]
    exact a.shiftAdj _ _ _ et eu
  · intro i t u cmp
    obtain ⟨e,_,et,eu⟩ := o18Extension _ _ (o18Good E i t) (o18Good E i u) 0
    unfold c
    rw [← o18Second22 E i t e et,← o18Second22 E i u e eu]
    exact a.shiftOrd _ _ _ et eu cmp
  · classical
    intro i j lt P inj adj
    have lower := (List.pairwise_cons.mp (o18Prepend lt (o18Good E j 0))).1
    rw [← Finset.card_image_of_injOn inj]
    apply a.cap i (o18Rep E j 0) (o18Good E j 0) lower
    · intro x hx
      obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hx
      exact ⟨List.range' (i+1) (E.U.length+t),o18Good E i t,rfl⟩
    · intro x hx
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hx
      exact adj t ht
  · intro i t mono _ edges
    let P := fun l => List.range' (i l+1) (E.U.length+t l)
    let W := fun l j => List.range' (j+1) (E.U.length+t (l+1))
    obtain ⟨l,hl,force⟩ := a.forced i P W mono
      (fun l => o18Good E (i l) (t l)) (fun l j => o18Good E j (t (l+1))) edges
    refine ⟨l,hl,?_⟩
    intro j lo hi adj step
    obtain ⟨m,hm⟩ := force j lo hi adj
    obtain ⟨e,he,late,_⟩ := o18Extension _ _ (o18Good E j (t (l+1)))
      (o18Good E j (t (l+1))) m
    have ex := o18Second22 E j (t (l+1)) e late
    exact (hm e he (step.trans ex.symm)).trans ex

 



def O18RamseyStage {W : Type} (T : SimpleGraph W) (k : ℕ) : Prop :=
  ∀ g : ℕ → Graph, (∀ n, ¬ T ⊴ (g n).G) → (∀ n, (g n).G.cliqueNum ≤ k) →
    O18Play g → ∃ h, ∃ a : O18Alphabet k h, Nonempty (O18Edge a)

theorem o18MiddleFromRamsey {W : Type} {T : SimpleGraph W} {k : ℕ}
    (stage : O18RamseyStage T k) : O18Middle T k := by
  intro g free clique play
  obtain ⟨h,a,⟨edge⟩⟩ := stage g free clique play
  exact ⟨h,o18Reduce edge⟩

theorem ordinary18FromRamsey {W : Type} {T : SimpleGraph W} {k : ℕ}
    (stage : O18RamseyStage T k) : Ordinary18 T k :=
  ordinary18FromMiddle (o18MiddleFromRamsey stage)


 


def O18Marked {V : Type} (R : V → V → Prop) (M : ℕ) : ℕ → V → Prop
  | 0, _ => True
  | t+1, v => M ≤ Set.ncard {u | R v u ∧ O18Marked R M t u}

 


theorem o18Mark {V : Type} [Finite V] (R : V → V → Prop) (M h : ℕ) :
    ∃ decode : Fin h → Fin M → V → V,
      ∀ p : ℕ → V, (∀ l, l < h → R (p l) (p (l+1))) → ¬ O18Marked R M h (p 0) →
        ∃ l : Fin h, ∃ c : Fin M, p (l.val+1) = decode l c (p l.val) := by
  classical
  let S := fun (l : Fin h) (v : V) =>
    {u | R v u ∧ O18Marked R M (h-(l.val+1)) u ∧ ¬ O18Marked R M (h-l.val) v}
  have bound (l : Fin h) (v : V) : Set.ncard (S l v) ≤ M := by
    by_cases hv : O18Marked R M (h-l.val) v
    · have empty : S l v = ∅ := Set.eq_empty_of_forall_notMem fun _ hu => hu.2.2 hv
      simp [empty]
    · rw [show h-l.val = (h-(l.val+1))+1 by omega,O18Marked] at hv
      have sub : S l v ⊆ {u | R v u ∧ O18Marked R M (h-(l.val+1)) u} :=
        fun _ hu => ⟨hu.1,hu.2.1⟩
      exact (Set.ncard_le_ncard sub).trans (le_of_not_ge hv)
  have code (l : Fin h) (v : V) :
      ∃ f : Fin M → V, ∀ u ∈ S l v, ∃ c, u = f c := by
    let := Fintype.ofFinite (S l v)
    have sz : Fintype.card (S l v) ≤ Fintype.card (Fin M) := by
      rw [Fintype.card_fin,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
      exact bound l v
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le sz
    let r := fun c => if h : ∃ u, f u = c then h.choose.val else v
    refine ⟨r,fun x hx => ⟨f ⟨x,hx⟩,?_⟩⟩
    unfold r
    split
    next h => exact (congrArg Subtype.val (f.injective h.choose_spec)).symm
    next h => exact (h ⟨⟨x,hx⟩,rfl⟩).elim
  choose D hd using code
  refine ⟨fun l c v => D l v c,?_⟩
  intro p path root
  let P := fun l => O18Marked R M (h-l) (p l)
  have ex : ∃ l ≤ h, P l := ⟨h,le_rfl,by simp [P,O18Marked]⟩
  let m := Nat.find ex
  obtain ⟨le,yes⟩ := Nat.find_spec ex
  have bound' : m ≤ h := le
  have yes' : P m := yes
  have pos : 0 < m := by
    by_contra! bad
    have eq : m = 0 := Nat.eq_zero_of_le_zero bad
    rw [eq] at yes'
    exact root yes'
  let l : Fin h := ⟨m-1,by omega⟩
  have next : l.val+1 = m := Nat.sub_add_cancel pos
  have no : ¬ P l.val := by
    intro prev
    have hm : m ≤ l.val := Nat.find_min' ex ⟨l.isLt.le,prev⟩
    omega
  exact ⟨l,hd l (p l.val) (p (l.val+1)) ⟨path _ l.isLt,by rw [next]; exact yes',no⟩⟩

end GS
