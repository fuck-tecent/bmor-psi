import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part013Grid
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part011JetSpan
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part053LatticeConstraints

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.PadicSchanuel.TraceEstimates.JetRankTests
section

/-!
# Jet data for filtered rank tests

The rank tests use jet targets together with polynomial graph identities,
regularity conditions, and agreement between the target jets and their lifts.
-/

noncomputable section

open OAI.RingTheory

namespace OAI.NumberTheory.Transcendence.PadicSchanuel

open PolyAction

namespace FilteredTestSystem

variable (r : FilteredTestSystem)

/-- Data entering the model-frame rank estimates. Jet order `i` is inclusive,
typically `R−1` on entry; truncate further for individual ranks. -/
structure JetRankData (F : Type*) [CommRing F] (i : ℕ) where
  X : ((Fin r.n ⊕ Fin r.n)) → Jet ((Fin r.n ⊕ Fin r.n)) i F
  T : Jet Unit i F
  G : Fin r.w → Jet ((Fin r.n ⊕ Fin r.n)) i F
  m : Jet Unit i F
  N : r.Mons → Jet Unit i F
  q : Fin r.w × r.Mons → Jet Unit i F

namespace JetRankData

variable {r} {F : Type*} {i : ℕ}

section
variable [CommRing F] (s : r.JetRankData F i)

/-- Desired operations, one per input per output.
Polynomial slots give Hasse coefficients (up to a scale).
-/
def plan : Bool → r.shape.In → Jet (ThetaLimit r.n) i F
  | false, .inl (.x β) => Jet.rename ThetaLimit.x (monoEval β.val s.X)
  | false, .inl (.i p) => Jet.rename ThetaLimit.x (s.G p.1 * monoEval p.2.val s.X)
  | false, .inl (.t j) => Jet.rename (fun _ => ThetaLimit.t) (s.T ^ j.val)
  | true, .inl (.v j) => Jet.rename (fun _ => ThetaLimit.t) (s.T ^ j.val)
  | false, .inl (.b j) => Jet.rename (fun _ => ThetaLimit.t) (s.m * s.T ^ j.val)
  | true, .inl (.b j) => Jet.rename (fun _ => ThetaLimit.t) (-(s.T ^ j.val))
  | false, .inl (.g β) => Jet.rename (fun _ => ThetaLimit.t) (s.N β)
  | true, .inl (.q p) => Jet.rename (fun _ => ThetaLimit.t) (s.q p)
  | false, .inr β =>
    Jet.rename ThetaLimit.x (monoEval β.val (fun j => -(s.X (.inr (r.sel j)) - 1)))
  | false, .inl (.v _)
  | false, .inl (.q _)
  | true, .inl (.x _)
  | true, .inl (.i _)
  | true, .inl (.t _)
  | true, .inl (.g _)
  | true, .inr _ => 0

/-- ArithmeticArcs identity at the selected coordinates, and interpretation
of extras as restriction and divided restriction. -/
structure Graph (τ : F) (ℓ : ThetaLimit r.n → F)
    (W : ((Fin r.n ⊕ Fin r.n)) → Jet Unit i F) : Prop where
  vanish (c) : Jet.constant (W c) = 0
  arc (j : Fin r.h) :
    τ • (W (.inl (r.sel j)) + algebraMap F _ (ℓ (.x (.inl (r.sel j))))) =
      Jet.subst W vanish (s.X (.inr (r.sel j)) - 1)
  restrict (β) :
    s.N β = Jet.subst W vanish (monoEval β.val s.X)
  div (p) :
    s.m * s.q p = Jet.subst W vanish (s.G p.1 * monoEval p.2.val s.X)

end

/-- Regular exponential coordinates and high gradient rank at center.
Scale nonzero will be a separate assumption. -/
structure Regular [Field F] [Algebra ℚ F] (s : r.JetRankData F i)
    (τ : F) (x : (Fin r.n ⊕ Fin r.n) → F) (t : F) : Prop where
  X (c) : s.X c = Jet.expCoordinate i τ x c
  T : s.T = Jet.expCoordinate i τ (fun _ => t) ()
  x_ne (c) : x c ≠ 0
  t_ne : t ≠ 0
  narrow : Jet.HasTangentCorankBound (r.h - 1) s.G

/-- Agreement of lifts with targets through required orders. -/
def LiftAgreement [Field F] (s : r.JetRankData F (r.R - 1))
    (τ : F) (A : Jet (ThetaLimit r.n) (r.R - 1) F) (h : r.shape.Lifts F) : Prop :=
  ∀ (o : Bool) (k : r.shape.In) (d : ThetaLimit r.n →₀ ℕ), d.degree < r.shape.level k →
    (h o k).coeff d =
      Jet.coeff d ((τ⁻¹ ^ r.shape.level k) • (A * s.plan o k))

/-! ### Truncation -/

section
variable [CommRing F] {i' : ℕ} (s : r.JetRankData F i) (hi : i' ≤ i)

def trunc : r.JetRankData F i' where
  X c := Jet.trunc hi (s.X c)
  T := Jet.trunc hi s.T
  G j := Jet.trunc hi (s.G j)
  m := Jet.trunc hi s.m
  N j := Jet.trunc hi (s.N j)
  q p := Jet.trunc hi (s.q p)

theorem trunc_plan (o k) :
    Jet.trunc hi (s.plan o k) = (s.trunc hi).plan o k := by
  rcases k with (_|_|_|_|_|_|_) | β <;> cases o <;>
    simp [plan, Jet.trunc_rename, map_monoEval, trunc]

theorem Graph.trunc {s : r.JetRankData F i} {τ ℓ W}
    (h : s.Graph τ ℓ W) :
    (s.trunc hi).Graph τ ℓ (fun c => Jet.trunc hi (W c)) where
  vanish c := by simp [h.vanish]
  arc j := by
    simpa [Jet.trunc_subst, JetRankData.trunc] using congrArg (Jet.trunc hi) (h.arc j)
  restrict β := by
    simpa [Jet.trunc_subst, JetRankData.trunc, map_monoEval] using
      congrArg (Jet.trunc hi) (h.restrict β)
  div p := by
    simpa [Jet.trunc_subst, JetRankData.trunc, map_monoEval] using
      congrArg (Jet.trunc hi) (h.div p)

end

theorem Regular.trunc [Field F] [Algebra ℚ F] {s : r.JetRankData F i} {τ x t}
    (h : s.Regular τ x t) {i'} (hi : i' ≤ i) :
    (s.trunc hi).Regular τ x t where
  X c := by simp [JetRankData.trunc, h.X]
  T := by simp [JetRankData.trunc, h.T]
  x_ne := h.x_ne
  t_ne := h.t_ne
  narrow := h.narrow.trunc hi

end JetRankData
end FilteredTestSystem

end OAI.NumberTheory.Transcendence.PadicSchanuel

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.TraceEstimates.ResponseSpan
section

/-!
# Spans of jet responses

The responses lie in a sum of coordinate and parameter jet spaces. At a
regular point, the basic monomial responses span these spaces. A corank bound
on linearized equations instead bounds the dimension of the quotient, and the
arc graph test kills the responses after restriction. These rank calculations
use the fact that generators of the cotangent space generate the whole
truncated jet algebra.
-/

noncomputable section

open OAI.NumberTheory.Transcendence

open OAI.RingTheory

/-!
## Jet response spans
-/

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.FilteredTestSystem.JetRankData

open Module PolyAction

variable {F : Type*} [Field F] {i : ℕ}

private theorem rename_inj {σ κ : Type*} {f : σ → κ} (h : Function.Injective f) :
    Function.Injective (Jet.rename (R := F) (r := i) f) := by
  intro z w e
  obtain ⟨p,rfl⟩ := Jet.mk_surjective _ z
  obtain ⟨q,rfl⟩ := Jet.mk_surjective _ w
  apply Jet.ext; intro d hd
  have hd' : (Finsupp.mapDomain f d).degree ≤ i := by simpa using hd
  simpa only [Jet.rename_mk, Jet.coeff_mk hd', MvPolynomial.coeff_rename_mapDomain _ h,
    Jet.coeff_mk hd] using congrArg (Jet.coeff (Finsupp.mapDomain f d)) e

/-! ### Ambient space -/

variable (r : FilteredTestSystem)

def faceX : (Jet ((Fin r.n ⊕ Fin r.n)) i F) →ₗ[F] ((Bool → (Jet (ThetaLimit r.n) i F))) :=
  LinearMap.pi fun o => cond o 0 (Jet.rename ThetaLimit.x).toLinearMap

def faceT : (Jet Unit i F) →ₗ[F] ((Bool → (Jet (ThetaLimit r.n) i F))) :=
  LinearMap.pi fun o => cond o 0 (Jet.rename (fun _ => ThetaLimit.t)).toLinearMap

def faceV : (Jet Unit i F) →ₗ[F] ((Bool → (Jet (ThetaLimit r.n) i F))) :=
  LinearMap.pi fun o => cond o (Jet.rename (fun _ => ThetaLimit.t)).toLinearMap 0

@[simp] theorem faceX_false (z : (Jet ((Fin r.n ⊕ Fin r.n)) i F)) : faceX r z false = Jet.rename ThetaLimit.x z := rfl
@[simp] theorem faceX_true (z : (Jet ((Fin r.n ⊕ Fin r.n)) i F)) : faceX r z true = 0 := rfl
@[simp] theorem faceT_false (z : (Jet Unit i F)) : faceT r z false = Jet.rename (fun _ => ThetaLimit.t) z := rfl
@[simp] theorem faceT_true (z : (Jet Unit i F)) : faceT r z true = 0 := rfl
@[simp] theorem faceV_false (z : (Jet Unit i F)) : faceV r z false = 0 := rfl
@[simp] theorem faceV_true (z : (Jet Unit i F)) : faceV r z true = Jet.rename (fun _ => ThetaLimit.t) z := rfl

theorem faceX_one : faceX r (1 : (Jet ((Fin r.n ⊕ Fin r.n)) i F)) = faceT r 1 := by
  funext o; cases o <;> simp

theorem injX : Function.Injective (faceX (F := F) (i := i) r) := by
  intro z w h
  have := congrFun h false
  rw [faceX_false, faceX_false] at this
  exact rename_inj (fun _ _ e => ThetaLimit.x.inj e) this

theorem injT : Function.Injective (faceT (F := F) (i := i) r) := by
  intro z w h
  have := congrFun h false
  rw [faceT_false, faceT_false] at this
  exact rename_inj (fun _ _ _ => Subsingleton.elim ..) this

theorem injV : Function.Injective (faceV (F := F) (i := i) r) := by
  intro z w h
  have := congrFun h true
  rw [faceV_true, faceV_true] at this
  exact rename_inj (fun _ _ _ => Subsingleton.elim ..) this

/-- Evaluate along the arc in x variables (and along identity in t).
Other variables along the center. -/
def down (W : ((Fin r.n ⊕ Fin r.n)) → (Jet Unit i F)) (h : ∀ c, Jet.constant (W c) = 0) : (Jet (ThetaLimit r.n) i F) →ₐ[F] (Jet Unit i F) :=
  Jet.subst
    (fun
      | .x c => W c
      | .t => Jet.X i ()
      | .u | .b | .j | .c | .v | .w => 0)
    (by rintro (_|_|_|_|_|_|_|_) <;> simp [h])

/-- Contraction `z(false) + m z(true)`, in terms of the arc evaluations. -/
def contract (W : ((Fin r.n ⊕ Fin r.n)) → (Jet Unit i F)) (h : ∀ c, Jet.constant (W c) = 0) (m : (Jet Unit i F)) :
    ((Bool → (Jet (ThetaLimit r.n) i F))) →ₗ[F] (Jet Unit i F) where
  toFun z := down r W h (z false) + m * down r W h (z true)
  map_add' := by intros; simp only [Pi.add_apply, map_add]; ring
  map_smul' := by intros; simp [smul_add]

section
variable (W : (Fin r.n ⊕ Fin r.n) → Jet Unit i F) (h : ∀ c, Jet.constant (W c) = 0)
  (m : Jet Unit i F)

theorem contract_apply (z : ((Bool → (Jet (ThetaLimit r.n) i F)))) : contract r W h m z =
    down r W h (z false) + m * down r W h (z true) := rfl

theorem contractX (z : (Jet ((Fin r.n ⊕ Fin r.n)) i F)) : contract r W h m (faceX r z) = Jet.subst W h z := by
  have : (down r W h).comp (Jet.rename ThetaLimit.x) = Jet.subst W h := by
    apply Jet.hom_ext; intro; simp [down]
  simp only [contract_apply, faceX_false, faceX_true, map_zero, mul_zero, add_zero]
  exact DFunLike.congr_fun this z

theorem downT (z : (Jet Unit i F)) : down r W h (Jet.rename (fun _ => ThetaLimit.t) z) = z := by
  have : (down r W h).comp (Jet.rename (fun _ => ThetaLimit.t)) = AlgHom.id F (Jet Unit i F) := by
    apply Jet.hom_ext; intro; simp [down]
  exact DFunLike.congr_fun this z

theorem contractT (z : (Jet Unit i F)) : contract r W h m (faceT r z) = z := by
  simp [contract_apply, downT]

theorem contractV (z : (Jet Unit i F)) : contract r W h m (faceV r z) = m * z := by
  simp [contract_apply, downT]

end

def ambient : Submodule F (Bool → (Jet (ThetaLimit r.n) i F)) :=
  (faceX r).range ⊔ (faceT r).range ⊔ (faceV r).range

theorem ambientX (z : (Jet (Fin r.n ⊕ Fin r.n) i F)) : faceX r z ∈ ambient r :=
  Submodule.mem_sup_left (Submodule.mem_sup_left ⟨z,rfl⟩)

theorem ambientT (z : (Jet Unit i F)) : faceT r z ∈ ambient r :=
  Submodule.mem_sup_left (Submodule.mem_sup_right ⟨z,rfl⟩)

theorem ambientV (z : (Jet Unit i F)) : faceV r z ∈ ambient r :=
  Submodule.mem_sup_right ⟨z,rfl⟩

theorem infXT :
    (faceX r).range ⊓ (faceT r).range = F ∙ faceT r (1 : (Jet Unit i F)) := by
  apply le_antisymm
  · rintro a ⟨⟨x,rfl⟩,⟨t,e⟩⟩
    have h (_c : (Fin r.n ⊕ Fin r.n)) : Jet.constant (0 : (Jet Unit i F)) = 0 := map_zero _
    have down := congrArg (contract r (fun _ => 0) h 0) e
    rw [contractT, contractX] at down
    have zero : Jet.subst (fun _ => 0) h =
        (Algebra.ofId F (Jet Unit i F)).comp Jet.constant := by apply Jet.hom_ext; intro; simp
    rw [zero, AlgHom.comp_apply, Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one] at down
    exact Submodule.mem_span_singleton.mpr ⟨Jet.constant x, by rw [←e, down, map_smul]⟩
  · exact Submodule.span_le.mpr <| Set.singleton_subset_iff.mpr ⟨⟨1,faceX_one r⟩,⟨1,rfl⟩⟩

theorem infV :
    ((faceX r).range ⊔ (faceT r).range) ⊓
      (faceV (F := F) (i := i) r).range = ⊥ := by
  apply bot_unique
  rintro y ⟨hxt,⟨v,hv⟩⟩
  obtain ⟨_,⟨x,rfl⟩,_,⟨t,rfl⟩,e⟩ := Submodule.mem_sup.mp hxt
  change y = 0
  funext o
  cases o
  · simp [← hv]
  · simp [← e]

theorem finrank_ambient :
    finrank F (ambient (F := F) (i := i) r) + 1 =
      Fintype.card (Mon (Fin r.n ⊕ Fin r.n) i) + 2 * (i+1) := by
  let X := faceX (F := F) (i := i) r
  have xt := Submodule.finrank_sup_add_finrank_inf_eq X.range (faceT r).range
  have whole := Submodule.finrank_sup_add_finrank_inf_eq
    (X.range ⊔ (faceT r).range) (faceV r).range
  dsimp only [X] at xt whole
  have one : faceT r (1 : (Jet Unit i F)) ≠ 0 := (map_ne_zero_iff _ (injT r)).mpr one_ne_zero
  rw [infXT, finrank_span_singleton one, LinearMap.finrank_range_of_inj (injX r),
    LinearMap.finrank_range_of_inj (injT r), Jet.finrank_unit, Jet.finrank_eq] at xt
  rw [infV, finrank_bot, LinearMap.finrank_range_of_inj (injV r),
    Jet.finrank_unit] at whole
  unfold ambient
  omega

/-! ### Responses -/

/-- Directions seen by the `B` slot. -/
def faceB (m : (Jet Unit i F)) : (Jet Unit i F) →ₗ[F] (Bool → (Jet (ThetaLimit r.n) i F)) where
  toFun z := faceT r (m*z) - faceV r z
  map_add' := by intros; simp only [mul_add,map_add]; abel
  map_smul' := by intros; simp [smul_sub]

theorem faceB_apply (m z : (Jet Unit i F)) : faceB r m z = faceT r (m*z) - faceV r z := rfl

theorem injB (m : (Jet Unit i F)) : Function.Injective (faceB r m) := by
  intro z z' e
  have h := congrFun e true
  simp [faceB_apply] at h
  exact rename_inj (fun _ _ _ => Subsingleton.elim ..) h

variable {r}

section
variable (s : r.JetRankData F i) (τ : F) (ℓ : ThetaLimit r.n → F)

/-- Coordinates to be substituted in polynomial inputs. -/
def pins (j : Fin r.h) : (Jet (Fin r.n ⊕ Fin r.n) i F) :=
  Jet.X i (.inl (r.sel j)) + algebraMap F _ (ℓ (.x (.inl (r.sel j)))) -
    τ⁻¹ • (s.X (.inr (r.sel j)) - 1)

/-- Predicted high output part of the inverse model frame
on input columns, up to a common multiplier.
Set to zero for non-input columns where we make no prediction. -/
def response : r.Wire → (Bool → (Jet (ThetaLimit r.n) i F))
  | .inl _ => 0
  | .inr (.inl (.x β)) => faceX r (monoEval β.val s.X)
  | .inr (.inl (.i p)) => faceX r (s.G p.1 * monoEval p.2.val s.X)
  | .inr (.inl (.t j)) => faceT r (s.T ^ j.val)
  | .inr (.inl (.v j)) => faceV r (s.T ^ j.val)
  | .inr (.inl (.b j)) => faceB r s.m (s.T ^ j.val)
  | .inr (.inl (.g β)) => faceT r (s.N β)
  | .inr (.inl (.q p)) => faceV r (s.q p)
  | .inr (.inr d) => faceX r (τ ^ r.d • monoEval d.val (s.pins τ ℓ))

theorem response_plan (k : r.Tag) (o) :
    s.response τ ℓ (r.tag k) o = s.plan o (.inl k) := by
  cases k <;> cases o <;> simp [plan, response, faceB_apply]

theorem response_pin (d) :
    s.response τ ℓ (r.pin d) = faceX r (τ ^ r.d • monoEval d.val (s.pins τ ℓ)) :=
  rfl

theorem response_zero_pin :
    s.response τ ℓ (r.pin 0) = τ ^ r.d • faceT r 1 := by
  rw [response_pin]
  simp [faceX_one]

end

section
variable (s : r.JetRankData F i) (τ : F) (ℓ : ThetaLimit r.n → F) (p : Test)

def column (k : r.Keys p) : (Bool → (Jet (ThetaLimit r.n) i F)) :=
  ∑ w, r.mat p F w k • s.response τ ℓ w

/-- The tested response space. -/
def screen : Submodule F (Bool → (Jet (ThetaLimit r.n) i F)) :=
  Submodule.span F (Set.range (s.column τ ℓ p))

theorem screen_le (W : Submodule F (Bool → (Jet (ThetaLimit r.n) i F)))
    (h : ∀ k, s.column τ ℓ p k ∈ W) :
    s.screen τ ℓ p ≤ W :=
  Submodule.span_le.mpr (Set.range_subset_iff.mpr h)

theorem screen_ambient : s.screen τ ℓ p ≤ ambient r := by
  have hall (w) : s.response τ ℓ w ∈ ambient r := by
    rcases w with _ | ((_|_|_|_|_|_|_)|_) <;>
      simp only [response, zero_mem, ambientX, ambientT, ambientV]
    exact sub_mem (ambientT r _) (ambientV r _)
  refine s.screen_le τ ℓ p _ fun k => ?_
  exact Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (hall _)

theorem column_eq (hp : p ≠ .G) (k) :
    s.column τ ℓ p k = s.response τ ℓ k.val := by
  simp [column, mat, Test.links, hp, ite_smul]

theorem screen_le_of (hp : p ≠ .G) (W : Submodule F (Bool → (Jet (ThetaLimit r.n) i F)))
    (h : ∀ w, r.allowed p w → s.response τ ℓ w ∈ W) :
    s.screen τ ℓ p ≤ W := by
  refine s.screen_le τ ℓ p _ fun k => ?_
  rw [column_eq _ _ _ _ hp]
  exact h _ k.property

theorem response_mem (hp : p ≠ .G) (w) (hw : r.allowed p w) :
    s.response τ ℓ w ∈ s.screen τ ℓ p :=
  Submodule.subset_span ⟨⟨w,hw⟩,s.column_eq τ ℓ p hp ⟨w,hw⟩⟩

end

/-! ### Simple upper estimates -/

section
variable (s : r.JetRankData F i) (τ : F) (ℓ : ThetaLimit r.n → F)

theorem bound_PI :
    finrank F (s.screen τ ℓ .PI) ≤ Fintype.card (Mon (Fin r.n ⊕ Fin r.n) i) := by
  have le : s.screen τ ℓ .PI ≤ (faceX r).range := by
    apply s.screen_le_of τ ℓ .PI (by decide)
    rintro (_|((_|_|_|_|_|_|_)|d)) h <;> try contradiction
    · rw [response]
      exact LinearMap.mem_range_self _ _
    · rw [response]
      exact LinearMap.mem_range_self _ _
  simpa only [LinearMap.finrank_range_of_inj (injX r), Jet.finrank_eq] using
    Submodule.finrank_mono le

theorem bound_VB (hm : s.m = 0) :
    finrank F (s.screen τ ℓ .VB) ≤ i + 1 := by
  have le : s.screen τ ℓ .VB ≤ (faceV r).range := by
    apply s.screen_le_of τ ℓ .VB (by decide)
    rintro (_|((_|_|_|_|_|_|_)|d)) h <;> try contradiction
    · rw [response]
      exact LinearMap.mem_range_self _ _
    · rw [response,faceB_apply,hm,zero_mul,map_zero,zero_sub]
      exact neg_mem (LinearMap.mem_range_self _ _)
    · rw [allowed,shade_pin] at h
      split at h <;> contradiction
  simpa only [LinearMap.finrank_range_of_inj (injV r), Jet.finrank_unit] using
    Submodule.finrank_mono le

theorem bound_VQ :
    finrank F (s.screen τ ℓ .VQ) ≤ i + 1 := by
  have le : s.screen τ ℓ .VQ ≤ (faceV r).range := by
    apply s.screen_le_of τ ℓ .VQ (by decide)
    rintro (_|((_|_|_|_|_|_|_)|d)) h <;> try contradiction
    · rw [response]; exact LinearMap.mem_range_self _ _
    · rw [response]; exact LinearMap.mem_range_self _ _
    · rw [allowed,shade_pin] at h
      split at h <;> contradiction
  simpa only [LinearMap.finrank_range_of_inj (injV r), Jet.finrank_unit] using
    Submodule.finrank_mono le

theorem bound_PcTN :
    finrank F (s.screen τ ℓ .PcTN) ≤ i + 1 := by
  have le : s.screen τ ℓ .PcTN ≤ (faceT r).range := by
    apply s.screen_le_of τ ℓ .PcTN (by decide)
    rintro (_|((_|_|_|_|_|_|_)|d)) h <;> try contradiction
    · rw [response]; exact LinearMap.mem_range_self _ _
    · rw [response]; exact LinearMap.mem_range_self _ _
    · rw [allowed,shade_pin] at h
      split at h
      · subst d
        rw [response_zero_pin]
        exact Submodule.smul_mem _ _ (LinearMap.mem_range_self _ _)
      · contradiction
  simpa only [LinearMap.finrank_range_of_inj (injT r), Jet.finrank_unit] using
    Submodule.finrank_mono le

end

/-! ### Window estimates -/

theorem bound_Pc (s : r.JetRankData F i) {τ : F} (hτ : τ ≠ 0) (ℓ) :
    1 ≤ finrank F (s.screen τ ℓ .Pc) := by
  have h := s.response_mem τ ℓ .Pc (by decide) (r.pin 0) (by
    rw [allowed,shade_pin,ite_eq_left rfl]; rfl)
  by_contra! he
  rw [Submodule.finrank_eq_zero.mp (Nat.lt_one_iff.mp he),response_zero_pin] at h
  have nz : faceT r (1 : (Jet Unit i F)) ≠ 0 := (map_ne_zero_iff _ (injT r)).mpr one_ne_zero
  exact smul_ne_zero (pow_ne_zero _ hτ) nz h

namespace Regular

variable [Algebra ℚ F] {s : r.JetRankData F i} {τ : F}
  {x : (Fin r.n ⊕ Fin r.n) → F} {t : F}
  (h : s.Regular τ x t) (hτ : τ ≠ 0) (hi : i < r.R) (ℓ : ThetaLimit r.n → F)

include h hτ hi

theorem coversX (W : Submodule F (Bool → (Jet (ThetaLimit r.n) i F))) (f : (Jet (Fin r.n ⊕ Fin r.n) i F) →ₗ[F] (Bool → (Jet (ThetaLimit r.n) i F)))
    (hW : ∀ β : r.Mons, f (monoEval β.val s.X) ∈ W) :
    f.range ≤ W := by
  rw [LinearMap.range_le_iff_comap]
  apply top_unique
  apply Jet.top_le_of_expCoordinate_monomials_mem hτ h.x_ne
  intro d
  rw [← funext h.X]
  exact hW ⟨d.val,d.le.trans (by omega)⟩

theorem coversT (W : Submodule F (Bool → (Jet (ThetaLimit r.n) i F))) (f : (Jet Unit i F) →ₗ[F] (Bool → (Jet (ThetaLimit r.n) i F)))
    (hW : ∀ j : Fin r.R, f (s.T ^ j.val) ∈ W) :
    f.range ≤ W := by
  rw [LinearMap.range_le_iff_comap]
  apply top_unique
  apply Jet.top_le_of_expCoordinate_pows_mem hτ h.t_ne
  intro j hj
  rw [← h.T]
  exact hW ⟨j,lt_of_le_of_lt hj hi⟩

theorem bound_V :
    i + 1 ≤ finrank F (s.screen τ ℓ .V) := by
  have le := h.coversT hτ hi (s.screen τ ℓ .V) (faceV r) (fun j =>
    s.response_mem τ ℓ .V (by decide) (r.tag (.v j)) rfl)
  simpa only [LinearMap.finrank_range_of_inj (injV r), Jet.finrank_unit] using
    Submodule.finrank_mono le

theorem bound_B :
    i + 1 ≤ finrank F (s.screen τ ℓ .B) := by
  have le := h.coversT hτ hi (s.screen τ ℓ .B) (faceB r s.m) (fun j =>
    s.response_mem τ ℓ .B (by decide) (r.tag (.b j)) rfl)
  simpa only [LinearMap.finrank_range_of_inj (injB r _), Jet.finrank_unit] using
    Submodule.finrank_mono le

theorem bound_XTV :
    Fintype.card (Mon (Fin r.n ⊕ Fin r.n) i) + 2 * (i+1) - 1 ≤ finrank F (s.screen τ ℓ .XTV) := by
  have le : ambient r ≤ s.screen τ ℓ .XTV := by
    have mem := s.response_mem τ ℓ .XTV (by decide)
    exact sup_le (sup_le
      (h.coversX hτ hi _ _ fun b => mem (r.tag (.x b)) rfl)
      (h.coversT hτ hi _ _ fun j => mem (r.tag (.t j)) rfl))
      (h.coversT hτ hi _ _ fun j => mem (r.tag (.v j)) rfl)
  rw [← finrank_ambient (F := F), Nat.add_sub_cancel]
  exact Submodule.finrank_mono le

theorem bound_I :
    Fintype.card (Mon (Fin r.n ⊕ Fin r.n) i) - Fintype.card (Mon (Fin (r.h-1)) i) ≤
      finrank F (s.screen τ ℓ .I) := by
  let W := (s.screen τ ℓ .I).comap (faceX r)
  rw [Nat.sub_le_iff_le_add, ← Jet.finrank_eq (K := F)]
  have mem (j z) : s.G j * z ∈ W := by
    let f := (faceX r).comp (LinearMap.mulLeft F (s.G j))
    exact h.coversX hτ hi (s.screen τ ℓ .I) f
      (fun b => s.response_mem τ ℓ .I (by decide) (r.tag (.i (j,b))) rfl) ⟨z,rfl⟩
  refine (h.narrow.finrank_le W mem).trans (Nat.add_le_add_right ?_ _)
  rw [← LinearMap.finrank_map_add_finrank_inf_ker (faceX r),
    LinearMap.ker_eq_bot.mpr (injX r), inf_bot_eq, finrank_bot, Nat.add_zero]
  exact Submodule.finrank_mono (Submodule.map_comap_le _ _)

end Regular

/-! ### Graph estimate -/

def peer : r.Wire → Option (r.Wire)
  | .inr (.inl (.x b)) => some (r.tag (.g b))
  | .inr (.inl (.i p)) => some (r.tag (.q p))
  | .inl _ | .inr (.inl (.t _)) | .inr (.inl (.v _)) | .inr (.inl (.b _))
  | .inr (.inl (.g _)) | .inr (.inl (.q _)) | .inr (.inr _) => none

theorem peer_spec (k w : r.Wire) : peer k = some w ↔
    Test.G.links (r.shade w) ∧ r.parent w = k := by
  constructor
  · rcases k with _|((_|_|_|_|_|_|_)|_) <;> rw [peer]
    all_goals
      intro h; cases h
    all_goals exact ⟨rfl,rfl⟩
  · rintro ⟨h,rfl⟩
    rcases w with _|((_|_|_|_|_|_|_)|_) <;> try contradiction
    · rfl
    · rfl
    · rw [shade_pin] at h
      split at h <;> contradiction

theorem mat_G (w : r.Wire) (k : r.Keys .G) :
    r.mat .G F w k = (if w = k.val then 1 else 0) -
      if peer k.val = some w then 1 else 0 := by
  simp only [mat, Matrix.of_apply, peer_spec]
  split
  · rename_i h
    have ne : w ≠ k.val := by
      rintro rfl
      rw [r.no_link k.property] at h
      contradiction
    simp [ne,h]
    split <;> simp
  · rename_i h
    simp [h]

theorem column_G (s : r.JetRankData F i) (τ ℓ) (k : r.Keys .G) :
    s.column τ ℓ .G k = s.response τ ℓ k.val -
      (peer k.val).elim 0 (s.response τ ℓ) := by
  simp only [column, mat_G, sub_smul, ite_smul, one_smul, zero_smul, Finset.sum_sub_distrib]
  cases peer k.val <;> simp

namespace Graph

variable {s : r.JetRankData F i} {τ : F} {ℓ : ThetaLimit r.n → F}
  {W : (Fin r.n ⊕ Fin r.n) → Jet Unit i F}
  (h : s.Graph τ ℓ W) (hτ : τ ≠ 0)

include h hτ

theorem subst_pins (j) : Jet.subst W h.vanish (s.pins τ ℓ j) = 0 := by
  rw [pins,map_sub,map_add,map_smul,← h.arc, Jet.subst_X, AlgHom.commutes,
    inv_smul_smul₀ hτ, sub_self]

theorem contract_pin {d} (hd : d ≠ 0) :
    contract r W h.vanish s.m (s.response τ ℓ (r.pin d)) = 0 := by
  rw [response_pin, contractX, map_smul, map_monoEval, monoEval_prod]
  obtain ⟨j,hj⟩ : ∃ j, d.val j ≠ 0 := by
    by_contra! ne
    exact hd (Mon.val_injective (Finsupp.ext ne))
  rw [Finset.prod_eq_zero (Finset.mem_univ j), smul_zero]
  rw [h.subst_pins hτ, zero_pow hj]

theorem screen_ker :
    s.screen τ ℓ .G ≤ (contract r W h.vanish s.m).ker := by
  refine s.screen_le τ ℓ .G _ ?_
  rintro ⟨w,hw⟩
  rw [LinearMap.mem_ker,column_G]
  dsimp only
  rcases w with _ | ((_|_|_|_|_|_|_)|d) <;> try contradiction
  · simp [peer,response,tag,contractX,contractT,h.restrict]
  · simp [peer,response,tag,contractX,contractV,h.div]
  · simp [peer,response,faceB_apply,contractT,contractV]
  · simp only [peer, Option.elim_none, sub_zero]
    refine h.contract_pin hτ ?_
    rintro rfl
    rw [allowed,shade_pin,ite_eq_left rfl] at hw
    contradiction

theorem bound_G :
    finrank F (s.screen τ ℓ .G) ≤ Fintype.card (Mon (Fin r.n ⊕ Fin r.n) i) + (i+1) - 1 := by
  let f := contract r W h.vanish s.m
  have top : (ambient r).map f = ⊤ :=
    top_unique fun z _ => ⟨_,ambientT r z,contractT ..⟩
  have le : s.screen τ ℓ .G ≤ ambient r ⊓ f.ker :=
    le_inf (s.screen_ambient ..) (h.screen_ker hτ)
  apply (Submodule.finrank_mono le).trans
  have eq := finrank_ambient (F := F) (i := i) r
  rw [← f.finrank_map_add_finrank_inf_ker,top,finrank_top,Jet.finrank_unit] at eq
  omega

end Graph

end OAI.NumberTheory.Transcendence.PadicSchanuel.FilteredTestSystem.JetRankData

end
end
