import Conjectures.MathEncyclopedia.GyarfasSumnerTree.GSProof.Arrows
import Conjectures.MathEncyclopedia.GyarfasSumnerTree.GSProof.OrdinaryMore

-- Adapted from RaphaelSteiner21/gyarfas-sumner at 403d60e417e1c7c0c7c25b18bb2e7962ab4c2104.
-- Proof authors: Jedrzej Hodor, Freddie Illingworth, Piotr Micek and Raphael Steiner.
-- SPDX-License-Identifier: Apache-2.0
-- Changes: module paths and headers, comment normalization and policy compatibility.

namespace GS
open SimpleGraph

variable {W : Type} {T : SimpleGraph W} {a : ℕ}

abbrev A18Rows (f : ℕ → Frame T a) := ∀ n, Set (f n).g.V
abbrev A18Base (f : ℕ → Frame T a) (n : ℕ) : Graph := ⟨(f n).g.V,(f n).g.fin,(f n).H⟩
abbrev A18Rich {f : ℕ → Frame T a} (X : A18Rows f) := O18Rich (g := A18Base f) X
abbrev A18History (f : ℕ → Frame T a) := List (A18Rows f × ℕ)

def A18Goal (e : Bool) {f : ℕ → Frame T a} (X : A18Rows f) : Prop :=
  ∃ β : ℕ → ℕ, ∀ m, ∃ i, ∃ Y ⊆ X i, m < χ (f i).H Y ∧ (f i).sparse e Y β

 
structure A18Tower (e : Bool) {f : ℕ → Frame T a} (X : A18Rows f) where
  Y : ℕ → A18Rows f
  A : ℕ → A18Rows f
  b : ℕ → ℕ
  rich : ∀ i, A18Rich (f := f) (Y i)
  first : Y 0 = X
  nesting : Antitone Y
  inside : ∀ i, A i ≤ Y i
  layer : ∀ i n, ∀ x ∈ Y (i+1) n, x ∉ A i n ∧
    1 ≤ {y | y ∈ A i n ∧ (f n).dir e x y}.ncard ∧
    {y | y ∈ A i n ∧ (f n).dir e x y}.ncard ≤ b i

def A18Play (e : Bool) {f : ℕ → Frame T a} (X : A18Rows f) : Prop :=
  ∀ rule : A18History f → A18Rows f → Prop,
    (∀ L Y, A18Rich (f := f) Y → ∃ Z ≤ Y, A18Rich (f := f) Z ∧ rule L Z) →
    ∃ (t : A18Tower (f := f) e X) (L : ℕ → A18History f), L 0 = [] ∧
      ∀ i, L (i+1) = (t.A i,t.b i) :: L i ∧ rule (L (i+1)) (t.Y (i+1))

variable {e : Bool} {f : ℕ → Frame T a} {X : A18Rows f}

theorem a18Next (no : ¬ A18Goal (f := f) e X) (Y : A18Rows f) (sub : Y ≤ X)
    (hy : A18Rich (f := f) Y) :
    ∃ (b : ℕ) (A Z : A18Rows f), A ≤ Y ∧ Z ≤ Y ∧ A18Rich (f := f) Z ∧
      ∀ n, ∀ x ∈ Z n, x ∉ A n ∧ 1 ≤ {y | y ∈ A n ∧ (f n).dir e x y}.ncard ∧
        {y | y ∈ A n ∧ (f n).dir e x y}.ncard ≤ b := by
  classical
  let B := fun n (S : Set (f n).g.V) (t : ℕ) =>
    {x | x ∈ Y n ∧ x ∉ S ∧ 1 ≤ {y | y ∈ S ∧ (f n).dir e x y}.ncard ∧
      {y | y ∈ S ∧ (f n).dir e x y}.ncard ≤ t}
  have fail : ¬ ∀ t, ∃ b, ∀ n (S : Set (f n).g.V), S ⊆ Y n →
      χ (f n).H (B n S t) ≤ b := by
    intro h
    choose β bound using h
    apply no
    refine ⟨β,fun m => ?_⟩
    obtain ⟨n,hn⟩ := hy m
    exact ⟨n,Y n,sub n,hn,fun C hc t => bound t n C hc⟩
  push Not at fail
  obtain ⟨t,ht⟩ := fail
  have maxC (n : ℕ) : ∃ C ⊆ Y n, ∀ S ⊆ Y n, χ (f n).H (B n S t) ≤ χ (f n).H (B n C t) := by
    have fin : {S | S ⊆ Y n}.Finite := (Set.toFinite (Y n)).powerset
    obtain ⟨C,hC,hmax⟩ := fin.toFinset.exists_max_image (fun S => χ (f n).H (B n S t))
      ⟨∅,fin.mem_toFinset.mpr (Set.empty_subset _)⟩
    exact ⟨C,fin.mem_toFinset.mp hC,fun S hS => hmax S (fin.mem_toFinset.mpr hS)⟩
  choose A ha maj using maxC
  refine ⟨t,A,fun n => B n (A n) t,ha,fun n _ h => h.1,?_,fun _ _ h => h.2⟩
  intro m
  obtain ⟨n,C,hc,hn⟩ := ht m
  exact ⟨n,hn.trans_le (maj n C hc)⟩

theorem a18Tower (start : ∀ n, n < χ (f n).H (X n))
    (no : ¬ A18Goal (f := f) e X) : A18Play (f := f) e X := by
  classical
  intro rule thin
  let D := {Y : A18Rows f // Y ≤ X ∧ A18Rich (f := f) Y} × A18History f
  have step (J : D) :
      ∃ (K : D) (b : ℕ) (A : A18Rows f), A ≤ J.1.val ∧ K.1.val ≤ J.1.val ∧
        (K.2 = (A,b) :: J.2 ∧ rule K.2 K.1.val) ∧
        ∀ n, ∀ x ∈ K.1.val n, x ∉ A n ∧ 1 ≤ {y | y ∈ A n ∧ (f n).dir e x y}.ncard ∧
          {y | y ∈ A n ∧ (f n).dir e x y}.ncard ≤ b := by
    obtain ⟨b,A,Y,ha,hy,hY,h⟩ := a18Next no _ J.1.property.1 J.1.property.2
    obtain ⟨Z,hz,hZ,r⟩ := thin ((A,b)::J.2) Y hY
    exact ⟨(⟨Z,hz.trans (hy.trans J.1.property.1),hZ⟩,(A,b)::J.2),b,A,ha,hz.trans hy,
      ⟨rfl,r⟩,fun n x hx => h n x (hz n hx)⟩
  let base : D := (⟨X,le_rfl,fun n => ⟨n,start n⟩⟩,[])
  let Y : ℕ → D := Nat.rec base fun _ x => (step x).choose
  choose b A ha le r h using fun i => (step (Y i)).choose_spec
  exact ⟨⟨fun i => (Y i).1.val,A,b,fun i => (Y i).1.property.2,rfl,
    antitone_nat_of_succ_le le,ha,h⟩,fun i => (Y i).2,rfl,r⟩

theorem a18Tests (play : A18Play (f := f) e X)
    (colors : A18History f → Type) [∀ L, Fintype (colors L)]
    (tests : ∀ L n, (f n).g.V → colors L) :
    ∃ (t : A18Tower (f := f) e X) (L : ℕ → A18History f), L 0 = [] ∧ ∀ i,
      L (i+1) = (t.A i,t.b i) :: L i ∧
      ∃ c : colors (L (i+1)), ∀ n, ∀ x ∈ t.Y (i+1) n, tests (L (i+1)) n x = c := by
  apply play (fun L Y => ∃ c : colors L, ∀ n, ∀ x ∈ Y n, tests L n x = c)
  intro L Y hY
  obtain ⟨c,r⟩ := o18Thin (g := A18Base f) hY (tests L)
  exact ⟨fun n => {x | x ∈ Y n ∧ tests L n x = c},fun n _ h => h.1,r,c,fun _ _ h => h.2⟩

theorem a18Maps (t : A18Tower (f := f) e X) :
    ∃ F : ∀ (_ : ℕ) (n : ℕ), (f n).g.V → (f n).g.V,
      ∀ i n, ∀ x ∈ t.Y (i+1) n, F i n x ∈ t.A i n ∧ (f n).dir e x (F i n x) := by
  classical
  have ex (i n : ℕ) (x : (f n).g.V) : ∃ y : (f n).g.V,
      x ∈ t.Y (i+1) n → y ∈ t.A i n ∧ (f n).dir e x y := by
    by_cases hx : x ∈ t.Y (i+1) n
    · have pos := (t.layer i n x hx).2.1
      obtain ⟨y,ha,he⟩ := Set.nonempty_iff_ne_empty.mpr
        (show {y | y ∈ t.A i n ∧ (f n).dir e x y} ≠ ∅ by
          intro eq
          rw [eq, Set.ncard_empty] at pos
          omega)
      exact ⟨y,fun _ => ⟨ha,he⟩⟩
    · exact ⟨x,fun h => (hx h).elim⟩
  choose F hF using ex
  exact ⟨F,hF⟩

 



structure A18Alphabet (a h : ℕ) where
  V : Type
  ambient : SimpleGraph V
  clique : ambient.CliqueFree (a+1+1)
  R : V → V → Prop
  sub : ∀ x y, R x y → ambient.Adj x y
  v : List ℕ → V
  f : ℕ → V → V
  ext : ℕ → V → V
  distinct : ∀ i j P Q, O18Inc (i::P) → O18Inc (j::Q) → v (i::P) = v (j::Q) → i = j
  back : ∀ i U Q, O18Inc (i::U) → O18Inc Q → (∀ j ∈ Q, i < j) → ¬ R (v (i::U)) (v Q)
  arrow : ∀ i P, O18Inc (i::P) → R (v P) (f i (v P))
  cons : ∀ i P, O18Inc (i::P) → f i (v P) = v (i::P)
  append : ∀ P e, O18Inc (P ++ [e]) → ext e (v P) = v (P ++ [e])
  ord : V → V → Prop
  ltNe : ∀ x y, ord x y → x ≠ y
  trans : ∀ x y z, ord x y → ord y z → ord x z
  compare : ∀ x y, x ≠ y → ord x y ∨ ord y x
  shiftOrd : ∀ P Q e, O18Inc (P ++ [e]) → O18Inc (Q ++ [e]) →
    ord (v P) (v Q) → ord (ext e (v P)) (ext e (v Q))
  shift : ∀ P Q e, O18Inc (P ++ [e]) → O18Inc (Q ++ [e]) →
    (R (v P) (v Q) ↔ R (ext e (v P)) (ext e (v Q)))
  b : ℕ → ℕ
  cap : ∀ i Q, O18Inc Q → (∀ j ∈ Q, i < j) →
    ∀ S : Finset V, (∀ x ∈ S, ∃ U, O18Inc (i::U) ∧ v (i::U) = x) →
      (∀ x ∈ S, R (v Q) x) → S.card ≤ b i
  forced : ∀ (i : ℕ → ℕ) (P : ℕ → List ℕ) (W : ℕ → ℕ → List ℕ),
    (∀ l, l < h → i l < i (l+1)) →
    (∀ l, O18Inc (i l :: P l)) → (∀ l j, O18Inc (j :: W l j)) →
    (∀ l, l < h → R (v (i (l+1) :: P (l+1))) (v (i l :: P l))) →
    ∃ l, l < h ∧ ∀ j, i l < j → j < i (l+1) →
      R (v (j :: W l j)) (v (i l :: P l)) →
      ∃ m, ∀ e, m ≤ e →
        f j (v (i (l+1) :: P (l+1))) = ext e (v (j :: W l j)) →
        v (j :: W l j) = ext e (v (j :: W l j))

variable {h : ℕ}

def a18G (p : A18Alphabet a h) : SimpleGraph p.V where
  Adj x y := p.R x y ∨ p.R y x
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨fun x hx => (p.sub x x (hx.elim id id)).ne rfl⟩

theorem a18Sub (p : A18Alphabet a h) : a18G p ≤ p.ambient := by
  intro x y xy
  exact xy.elim (p.sub x y) (fun h => (p.sub y x h).symm)

theorem a18Later (p : A18Alphabet a h) {i j : ℕ} {U Q : List ℕ}
    (ij : i < j) (hi : O18Inc (i::U)) (hj : O18Inc (j::Q)) :
    (a18G p).Adj (p.v (j::Q)) (p.v (i::U)) ↔ p.R (p.v (j::Q)) (p.v (i::U)) :=
  ⟨fun e => e.resolve_right (p.back i U _ hi hj
    (List.pairwise_cons.mp (o18Prepend ij hj)).1), Or.inl⟩

 


def a18Common (p : A18Alphabet a h) : O18Alphabet (a+1) h where
  V := p.V
  G := a18G p
  clique := p.clique.anti (a18Sub p)
  v := p.v
  f := p.f
  ext := p.ext
  distinct := p.distinct
  arrow := fun i P hi => Or.inl (p.arrow i P hi)
  cons := p.cons
  append := p.append
  ord := p.ord
  ltNe := p.ltNe
  trans := p.trans
  compare := p.compare
  shiftOrd := p.shiftOrd
  shiftAdj := fun P Q e hp hq =>
    or_congr (p.shift P Q e hp hq) (p.shift Q P e hq hp)
  b := p.b
  cap := by
    intro i Q hi lt S layer adj
    apply p.cap i Q hi lt S layer
    intro x hx
    obtain ⟨U,hu,rfl⟩ := layer x hx
    exact (adj _ hx).resolve_right (p.back i U Q hu hi lt)
  forced := by
    intro i P J mono inc aux edges
    have chain (l : ℕ) (hl : l < h) :
        p.R (p.v (i (l+1)::P (l+1))) (p.v (i l::P l)) :=
      (a18Later p (mono _ hl) (inc l) (inc _)).mp ((edges l (l+1) (Nat.lt_succ_self _) hl).mpr rfl)
    obtain ⟨l,hl,collapse⟩ := p.forced i P J mono inc aux chain
    exact ⟨l,hl,fun j lt gt adj =>
      collapse j lt gt ((a18Later p lt (inc l) (aux l j)).mp adj)⟩

 



def A18RamseyStage (T : SimpleGraph W) (a : ℕ) : Prop :=
  ∀ (e : Bool) (f : ℕ → Frame T a) (X : A18Rows f),
    (∀ i, i < χ (f i).H (X i)) → A18Play (f := f) e X →
      ∃ h, ∃ p : A18Alphabet a h, Nonempty (O18Edge (a18Common p))

theorem arrow18FromRamsey (stage : A18RamseyStage T a) : Arrow18 T a := by
  intro e f X large
  change A18Goal (f := f) e X
  by_contra bad
  obtain ⟨h,p,⟨edge⟩⟩ := stage e f X large (a18Tower large bad)
  obtain ⟨words⟩ := o18Reduce edge
  exact o18Impossible words

end GS
