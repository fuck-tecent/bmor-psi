import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Fin

namespace DHP
open Finset
open scoped Classical
noncomputable section
variable {V : Type} (A : V → V → Prop)

def C (x y : V) := x ≠ y ∧ ¬ A x y ∧ ¬ A y x
def Left (v x : V) (b : Bool) := A x v ∨ (C A v x ∧ b = true)
def Right (v x : V) (b : Bool) := A v x ∨ (C A v x ∧ ¬ b = true)
def I (P : Prop) : ℕ := if P then 1 else 0
def ρ (v x y : V) (a b : Bool) :=
  I (C A x y ∧ ¬ (Left A v x a ∧ Left A v y b) ∧ ¬ (Right A v x a ∧ Right A v y b))
def τ (v x y : V) (a b : Bool) := I (Right A v x a ∧ Left A v y b ∧ A x y)
def G (v x y : V) := I (A v x ∧ A y v ∧ C A x y)
def T (v x y : V) := I (C A v x ∧ C A v y ∧ A x y)
def Q (v x y : V) := I (C A v x ∧ C A v y ∧ x ≠ y)
def D (v x y : V) := I (v = x ∧ C A v y)
def four (f : Bool → Bool → ℕ) := f false false + f true false + f false true + f true true

variable (nl : ∀ x, ¬ A x x) (ns : ∀ x y, A x y → ¬ A y x)
  (nt : ∀ x y z, A x y → A y z → ¬ A z x)
include nl ns nt

lemma census (v x y : V) :
    four (ρ A v x y) + 2 * Q A v x y =
      4 * D A v x y + 4 * D A v y x + 4 * G A v x y + 4 * G A v y x +
      2 * Q A x v y + 2 * Q A y v x + 2 * T A v x y + 2 * T A v y x ∧
    four (τ A v x y) = 2 * G A x y v + 2 * G A y v x + T A v x y := by
  have tr (u w : V) : (A u w ∧ ¬ A w u) ∨ (¬ A u w ∧ A w u) ∨ (¬ A u w ∧ ¬ A w u) := by
    by_cases a : A u w
    · exact Or.inl ⟨a,ns _ _ a⟩
    by_cases b : A w u
    · exact Or.inr (.inl ⟨a,b⟩)
    exact Or.inr (.inr ⟨a,b⟩)
  by_cases a : v = x
  · subst x
    by_cases e : v = y
    · subst y; simp [four,ρ,τ,I,G,D,T,Q,Left,Right,C,nl]
    rcases tr v y with ⟨p,q⟩|⟨p,q⟩|⟨p,q⟩ <;>
      simp [four,ρ,τ,I,G,D,T,Q,Left,Right,C,nl,p,q,e,Ne.symm e]
  by_cases b : v = y
  · subst y
    rcases tr v x with ⟨p,q⟩|⟨p,q⟩|⟨p,q⟩ <;>
      simp [four,ρ,τ,I,G,D,T,Q,Left,Right,C,nl,p,q,a,Ne.symm a]
  by_cases c : x = y
  · subst y
    simp [four,ρ,τ,I,G,D,T,Q,C,nl,a,Ne.symm a]
  rcases tr v x with ⟨p,q⟩|⟨p,q⟩|⟨p,q⟩ <;>
    rcases tr v y with ⟨r,s⟩|⟨r,s⟩|⟨r,s⟩ <;>
    rcases tr x y with ⟨t,u⟩|⟨t,u⟩|⟨t,u⟩ <;>
    simp [four,ρ,τ,I,G,D,T,Q,Left,Right,C,p,q,r,s,t,u,a,b,c,Ne.symm a,Ne.symm b,Ne.symm c]
  exact nt v x y p t s

end
end DHP

namespace DHP
open Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] (A : V → V → Prop)

def tot (F : V → V → V → ℕ) := ∑ v, ∑ x, ∑ y, F v x y

lemma rev (F : V → V → V → ℕ) : (∑ v, ∑ x, ∑ y, F v y x) = tot F := by
  apply sum_congr rfl; intros; rw [sum_comm]

lemma swap (F : V → V → V → ℕ) : (∑ v, ∑ x, ∑ y, F x v y) = tot F := by
  rw [sum_comm];rfl

lemma swap' (F : V → V → V → ℕ) : (∑ v, ∑ x, ∑ y, F y v x) = tot F := by
  rw [rev (fun a b c => F b a c)]
  exact swap F

lemma cycle (F : V → V → V → ℕ) : (∑ v, ∑ x, ∑ y, F x y v) = tot F := by
  rw [swap (fun a b c => F a c b)]
  exact rev F

lemma mass (nl : ∀ x, ¬ A x x) (ns : ∀ x y, A x y → ¬ A y x)
    (nt : ∀ x y z, A x y → A y z → ¬ A z x) :
    (∑ v, ∑ x, ∑ y, four (ρ A v x y)) = 8 * tot (D A) + 8 * tot (G A)
    + 2 * tot (Q A) + 4 * tot (T A) ∧
    (∑ v, ∑ x, ∑ y, four (τ A v x y)) = 4 * tot (G A) + tot (T A) := by
  constructor
  · have eq := sum_congr (s₁ := univ) rfl (fun v _ =>
      sum_congr (s₁ := univ) rfl (fun x _ =>
      sum_congr (s₁ := univ) rfl (fun y _ => (census A nl ns nt v x y).1)))
    simp only [sum_add_distrib,← mul_sum] at eq
    rw [rev (D A), rev (G A), swap (Q A), swap' (Q A), rev (T A)] at eq
    unfold tot at *
    omega
  · have eq := sum_congr (s₁ := univ) rfl (fun v _ =>
      sum_congr (s₁ := univ) rfl (fun x _ =>
      sum_congr (s₁ := univ) rfl (fun y _ => (census A nl ns nt v x y).2)))
    simp only [sum_add_distrib,← mul_sum] at eq
    rw [cycle (G A),swap' (G A)] at eq
    unfold tot at *
    omega

def flip (x : V) (f : V → Bool) : V → Bool := fun z => if z = x then !(f z) else f z
def inv (x : V) : Equiv.Perm (V → Bool) where
  toFun := flip x
  invFun := flip x
  left_inv := by intro f;funext z;by_cases e : z = x <;> simp [flip,e]
  right_inv := by intro f;funext z;by_cases e : z = x <;> simp [flip,e]

lemma avg (x y : V) (F : Bool → Bool → ℕ) (diag : x = y → ∀ a b, F a b = 0) :
    4 * (∑ f : V → Bool, F (f x) (f y)) = Fintype.card (V → Bool) * four F := by
  by_cases e : x = y
  · simp [diag e,four]
  have p (H : Bool → Bool → ℕ) :
      (∑ f : V → Bool, H (!(f x)) (f y)) = ∑ f : V → Bool, H (f x) (f y) := by
    exact Fintype.sum_equiv (inv x) _ _ (fun f => by simp [inv,flip,Ne.symm e])
  have q (H : Bool → Bool → ℕ) :
      (∑ f : V → Bool, H (f x) (!(f y))) = ∑ f : V → Bool, H (f x) (f y) := by
    exact Fintype.sum_equiv (inv y) _ _ (fun f => by simp [inv,flip,e])
  have u (a b : Bool) : four F = F a b + F (!a) b + F a (!b) + F (!a) (!b) := by
    cases a <;> cases b <;> simp only [four,Bool.not_true,Bool.not_false] <;> omega
  have r := sum_congr (s₁:=univ) rfl (fun (f : V → Bool) _ => u (f x) (f y))
  rw [sum_const,Nat.nsmul_eq_mul,card_univ] at r
  simp only [sum_add_distrib] at r
  have pq := p (fun a b => F a (!b))
  rw [pq,p,q] at r
  omega

lemma avgTotal (F : V → V → V → Bool → Bool → ℕ)
    (diag : ∀ v x a b, F v x x a b = 0) :
    4 * (∑ f : V → Bool, ∑ v, ∑ x, ∑ y, F v x y (f x) (f y)) =
    Fintype.card (V → Bool) * (∑ v, ∑ x, ∑ y, four (F v x y)) := by
  rw [sum_comm,mul_sum,mul_sum]
  apply sum_congr rfl; intro v _
  rw [sum_comm,mul_sum,mul_sum]
  apply sum_congr rfl; intro x _
  rw [sum_comm,mul_sum,mul_sum]
  apply sum_congr rfl; intro y _
  exact avg x y (F v x y) (by rintro rfl;exact diag _ _)
end
end DHP

namespace DHP
open Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] (A : V → V → Prop)

local instance (v x : V) : Decidable (C A v x) :=
  inferInstanceAs (Decidable (v ≠ x ∧ ¬ A v x ∧ ¬ A x v))

def B (v : V) := univ.filter (C A v)
def Gval (v : V) := (((univ.filter (A v)) ×ˢ (univ.filter (fun w => A w v))).filter
    (fun p => C A p.1 p.2)).card
def Tval (v : V) := ((B A v ×ˢ B A v).filter (fun p => A p.1 p.2)).card

lemma box (S T : Finset V) (P : V → V → Prop) :
    ((S ×ˢ T).filter (fun p => P p.1 p.2)).card =
    ∑ x, ∑ y, I (x ∈ S ∧ y ∈ T ∧ P x y) := by
  have e : (S ×ˢ T).filter (fun p => P p.1 p.2) =
      univ.filter (fun p : V × V => p.1 ∈ S ∧ p.2 ∈ T ∧ P p.1 p.2) := by
    ext p; simp only [mem_filter,mem_product,mem_univ,true_and,and_assoc]
  rw [e,card_filter,Fintype.sum_prod_type]
  unfold I
  apply sum_congr rfl;intro x _; apply sum_congr rfl; intro y _;dsimp;split_ifs <;> rfl

lemma boxC (S T : Finset V) (P : V → V → Prop) [DecidableRel P] :
    ((S ×ˢ T).filter (fun p => P p.1 p.2)).card =
    ∑ x, ∑ y, I (x ∈ S ∧ y ∈ T ∧ P x y) := by
  have e : (S ×ˢ T).filter (fun p => P p.1 p.2) =
      univ.filter (fun p : V × V => p.1 ∈ S ∧ p.2 ∈ T ∧ P p.1 p.2) := by
    ext p; simp only [mem_filter,mem_product,mem_univ,true_and,and_assoc]
  rw [e,card_filter,Fintype.sum_prod_type]
  unfold I
  apply sum_congr rfl;intro x _; apply sum_congr rfl; intro y _;dsimp;split_ifs <;> rfl

lemma cg : (∑ v, Gval A v) = tot (G A) := by
  unfold Gval tot G
  simp only [boxC,mem_filter,mem_univ,true_and]

lemma ct : (∑ v, Tval A v) = tot (T A) := by
  unfold Tval tot T B
  simp only [box,mem_filter,mem_univ,true_and]

lemma cd : tot (D A) = ∑ v, (B A v).card := by
  unfold tot D B
  apply sum_congr rfl; intro v _
  rw [sum_eq_single v,card_filter]
  · simp [I]
  · intro x _ xv
    simp [I,Ne.symm xv]
  · simp

lemma cq : tot (Q A) + tot (D A) = ∑ v, (B A v).card * (B A v).card := by
  have e (v x y : V) : Q A v x y + D A x y v = I (C A v x ∧ C A v y) := by
    by_cases eq : x = y
    · subst y
      have z : C A x v ↔ C A v x := by unfold C;rw [ne_comm];tauto
      simp [I,Q,D,z]
    · simp [I,Q,D,eq]
  rw [← cycle (D A)]
  unfold tot
  simp only [← sum_add_distrib,e]
  apply sum_congr rfl; intro v _
  have r := box (B A v) (B A v) (fun _ _ => True)
  simp [B] at r
  exact r.symm

def X (f : V → Bool) (v : V) := (B A v).filter (fun x => f x = true)
def L (f : V → Bool) (v : V) := (univ.filter (fun i => A i v)) ∪ X A f v
def R (f : V → Bool) (v : V) := (univ.filter (A v)) ∪ (B A v \ X A f v)
def rho (f : V → Bool) (v : V) :=
  (univ.filter (fun p : V × V =>
    C A p.1 p.2 ∧ ¬ (p.1 ∈ L A f v ∧ p.2 ∈ L A f v) ∧
    ¬ (p.1 ∈ R A f v ∧ p.2 ∈ R A f v))).card
def tau (f : V → Bool) (v : V) :=
  ((R A f v ×ˢ L A f v).filter (fun p => A p.1 p.2)).card

lemma ml (f : V → Bool) (v x : V) : x ∈ L A f v ↔ Left A v x (f x) := by
  simp [L,X,B,Left]

lemma mr (f : V → Bool) (v x : V) : x ∈ R A f v ↔ Right A v x (f x) := by
  simp only [R,X,B,Right,mem_union,mem_sdiff,mem_filter,mem_univ,true_and]
  tauto

lemma cr (f : V → Bool) (v : V) : rho A f v = ∑ x, ∑ y, ρ A v x y (f x) (f y) := by
  unfold rho
  rw [card_filter,Fintype.sum_prod_type]
  simp only [ρ,I,ml,mr]
  apply sum_congr rfl;intro x _; apply sum_congr rfl; intro y _;split_ifs <;> rfl

lemma ca (f : V → Bool) (v : V) : tau A f v = ∑ x, ∑ y, τ A v x y (f x) (f y) := by
  unfold tau
  rw [box]
  simp only [τ,ml,mr]

lemma expect (nl : ∀ x, ¬ A x x) (ns : ∀ x y, A x y → ¬ A y x)
    (nt : ∀ x y z, A x y → A y z → ¬ A z x) :
    4 * (∑ f, ∑ v, rho A f v) =
      Fintype.card (V → Bool) * (8 * tot (D A) + 8 * tot (G A) +
      2 * tot (Q A) + 4 * tot (T A)) ∧
    4 * (∑ f, ∑ v, tau A f v) =
      Fintype.card (V → Bool) * (4 * tot (G A) + tot (T A)) := by
  obtain ⟨u,w⟩ := mass A nl ns nt
  simp only [cr,ca,← u,← w]
  exact ⟨avgTotal (ρ A) (by intros; simp [ρ,I,C]), avgTotal (τ A) (by intros; simp [τ,I,nl])⟩

def cyc (m : ℕ) := ∃ f : Fin m → V, Function.Injective f ∧
    ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)

omit [Fintype V] in
lemma anti (nl : ∀ x, ¬ A x x) (h2 : ¬ cyc A 2) :
    ∀ x y, A x y → ¬ A y x := by
  intro x y e u
  have ne : x ≠ y := by rintro rfl;exact nl _ e
  apply h2
  refine ⟨fun i => if i.val = 0 then x else y,?_,?_⟩
  · intro i j;fin_cases i <;> fin_cases j <;> simp [ne,Ne.symm ne]
  · intro i;fin_cases i
    · exact e
    · exact u

omit [Fintype V] in
lemma tri (nl : ∀ x, ¬ A x x) (h3 : ¬ cyc A 3) :
    ∀ x y z, A x y → A y z → ¬ A z x := by
  intro x y z e u a
  have ne : x ≠ y := by rintro rfl;exact nl _ e
  have dy : y ≠ z := by rintro rfl;exact nl _ u
  have dz : z ≠ x := by rintro rfl;exact nl _ a
  apply h3
  refine ⟨fun i => if i.val = 0 then x else if i.val = 1 then y else z,?_,?_⟩
  · intro i j;fin_cases i <;> fin_cases j <;> simp [ne,Ne.symm ne,dy,Ne.symm dy,dz,Ne.symm dz]
  · intro i;fin_cases i
    · exact e
    · exact u
    · exact a

end
end DHP

namespace DHP
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [Nonempty V] (A : V → V → Prop) (μ : ℚ)

lemma calcMass (nl : ∀ x, ¬ A x x) (h₂ : ¬ cyc A 2) (h₃ : ¬ cyc A 3)
    (hyp : 4 * μ * (∑ v, (Gval A v : ℚ)) ≤
        ∑ v, (4 * ((B A v).card : ℚ) +
          ((B A v).card : ℚ) * (((B A v).card : ℚ) - 1) +
          (1 - μ) * (Tval A v : ℚ))) :
    ∃ f v, 2 * (1 + μ) * (tau A f v : ℚ) ≤ (rho A f v : ℚ) := by
  have c : (∑ v, ((B A v).card : ℚ) * (((B A v).card : ℚ) - 1)) = (tot (Q A) : ℚ) := by
    have hw := congrArg Nat.cast (α:=ℕ) (β:=ℚ) (cq A)
    rw [cd A] at hw
    push_cast at hw
    simp only [mul_sub,mul_one,sum_sub_distrib]
    linarith
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,c,← mul_sum] at hyp
  simp only [← Nat.cast_sum,cg,ct,← cd A] at hyp
  obtain ⟨u,w⟩ := expect A nl (anti A nl h₂) (tri A nl h₃)
  have u' := congrArg Nat.cast (α:=ℕ) (β:=ℚ) u
  have w' := congrArg Nat.cast (α:=ℕ) (β:=ℚ) w
  push_cast at u' w'
  have p : 0 < (Fintype.card (V → Bool) : ℚ) := by exact_mod_cast Fintype.card_pos
  have main := mul_le_mul_of_nonneg_left hyp p.le
  by_contra! bad
  have lower (f : V → Bool) :
      (∑ v, (rho A f v : ℚ)) < ∑ v, 2 * (1 + μ) * (tau A f v : ℚ) := by
    exact sum_lt_sum_of_nonempty univ_nonempty (fun v _ => bad f v)
  have mb := sum_lt_sum_of_nonempty univ_nonempty (fun f _ => lower f)
  simp only [← mul_sum] at mb
  linarith only [u',congrArg (fun x => 2 * (1 + μ) * x) w',main,mb]

end DHP

open DHP Finset

theorem Conjectures.CaccettaHaggkvist.DhpPartitionCounting : (by
  classical
  exact ∀ (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
    let Rev : Rel → Rel := fun A v w => A w v
    let Cycle : Rel → ℕ → Prop := fun A m =>
      ∃ f : Fin m → V, Function.Injective f ∧
        ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
    let NonAdj : Rel → V → V → Prop := fun A u v => u ≠ v ∧ ¬ A u v ∧ ¬ A v u
    let Cset : Rel → V → Finset V := fun A v => Finset.univ.filter (fun u => NonAdj A v u)
    let Gval : Rel → V → ℕ := fun A v =>
      ((Out A v ×ˢ Out (Rev A) v).filter (fun p => NonAdj A p.1 p.2)).card
    let Tval : Rel → V → ℕ := fun A v =>
      ((Cset A v ×ˢ Cset A v).filter (fun p => A p.1 p.2)).card
    ∀ (A : Rel) (μ : ℚ), (∀ i, ¬ A i i) → ¬ Cycle A 2 → ¬ Cycle A 3 → 0 ≤ μ → μ ≤ 1 →
      (4 * μ * (∑ v : V, (Gval A v : ℚ)) ≤
        ∑ v : V, (4 * ((Cset A v).card : ℚ) +
          ((Cset A v).card : ℚ) * (((Cset A v).card : ℚ) - 1) +
          (1 - μ) * (Tval A v : ℚ))) →
      ∃ (v : V) (CB : Finset V), CB ⊆ Cset A v ∧
        let V1 : Finset V := Out (Rev A) v ∪ CB
        let V2 : Finset V := Out A v ∪ (Cset A v \ CB)
        let TwoRho : ℕ :=
          (Finset.univ.filter (fun p : V × V =>
            NonAdj A p.1 p.2 ∧ ¬ (p.1 ∈ V1 ∧ p.2 ∈ V1) ∧ ¬ (p.1 ∈ V2 ∧ p.2 ∈ V2))).card
        let Tau : ℕ := ((V2 ×ˢ V1).filter (fun p => A p.1 p.2)).card
        2 * (1 + μ) * (Tau : ℚ) ≤ (TwoRho : ℚ)) := by
  classical
  intro V inst ne
  dsimp only
  intro A μ nl h₂ h₃ _ _ hyp
  obtain ⟨f,v,e⟩ := calcMass A μ nl h₂ h₃ hyp
  exact ⟨v,X A f v,filter_subset _ _,e⟩
