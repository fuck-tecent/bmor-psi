import Mathlib.Algebra.Group.Prod
import Mathlib.GroupTheory.Congruence.Hom
import Mathlib.RingTheory.Kaehler.Basic
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part002SFT
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part015PrelogSh
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part045Criterion

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Geo.Log.Assoc
section

/-!
# Associated log structure

`P.assoc` is initial among maps from `P` to log structures (also for maps
over varying rings). We give the explicit equation criterion
`assoc_eq` as well as a pushout elimination principle.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Prelog

open Function

variable {A B : Type*} [CommRing A] [CommRing B]
variable (P : Prelog A)
variable {N : Type*} [CommMonoid N]

private def con : Con (P.M × Aˣ) where
  r p q := ∃ x y, IsUnit (P.α x) ∧ IsUnit (P.α y) ∧ p.1 * x = q.1 * y ∧
    (p.2 : A) * P.α y = (q.2 : A) * P.α x
  iseqv := {
    refl := fun _ => ⟨1, 1, by simp⟩
    symm := fun ⟨x,y,a,b,c,d⟩ => ⟨y,x,b,a,c.symm,d.symm⟩
    trans := by
      rintro p q r ⟨x,y,a,b,c,d⟩ ⟨u,v,h,k,e,s⟩
      refine ⟨x*u,y*v,by rw [map_mul]; exact a.mul h,by rw [map_mul]; exact b.mul k,?_,?_⟩
      · rw [← mul_assoc, c, mul_right_comm, e, mul_assoc, mul_comm v]
      · rw [map_mul, map_mul, ← mul_assoc, d, mul_right_comm, s, mul_assoc, mul_comm (P.α u)]
  }
  mul' := by
    rintro _ _ _ _ ⟨x,y,a,b,c,d⟩ ⟨u,v,h,k,e,s⟩
    refine ⟨x*u,y*v,by rw [map_mul]; exact a.mul h,by rw [map_mul]; exact b.mul k,?_,?_⟩
    · rw [Prod.fst_mul, Prod.fst_mul, mul_mul_mul_comm, c, e, mul_mul_mul_comm]
    · simp only [Prod.snd_mul, Units.val_mul, map_mul]
      rw [mul_mul_mul_comm, d, s, mul_mul_mul_comm]

private def liftAux (f : P.M →* N) (g : Aˣ →* N)
    (h : ∀ x (u : Aˣ), P.α x = (u : A) → f x = g u) :
    P.con.Quotient →* N :=
  P.con.lift (f.coprod g) <| by
    rintro p q ⟨x,y,a,b,c,d⟩
    change f p.1 * g p.2 = f q.1 * g q.2
    have e : p.2 * b.unit = q.2 * a.unit := Units.ext (by simpa using d)
    -- p*x = q*y, s*y=t*x.
    apply ((Group.isUnit a.unit).map g).mul_left_inj.mp
    rw [mul_right_comm, ← h x _ a.unit_spec.symm, ← map_mul, c, map_mul, mul_assoc,
      h y _ b.unit_spec.symm, ← map_mul, mul_comm _ p.2, e, map_mul,
      ← h x _ a.unit_spec.symm, mul_assoc]

/-- Logification of a pre-log structure. -/
def assoc : Prelog A where
  M := P.con.Quotient
  α := P.liftAux P.α (Units.coeHom A) (fun _ _ h => h)

/-- The canonical map to the associated log structure. -/
def toAssoc : P.Hom P.assoc (RingHom.id A) where
  map := P.con.mk'.comp (MonoidHom.inl ..)
  comm x := show P.α x * 1 = P.α x from mul_one _

@[simp] public lemma α_toAssoc (x) : P.assoc.α (P.toAssoc.map x) = P.α x :=
  P.toAssoc.comm x

private def uMap : Aˣ →* P.assoc.M := P.con.mk'.comp (MonoidHom.inr ..)

private lemma u_spec (u : Aˣ) : P.assoc.α (P.uMap u) = u :=
  show P.α 1 * (u : A) = u by rw [map_one, one_mul]

lemma assoc_isLog : P.assoc.IsLog := by
  intro u
  refine ⟨P.uMap u, P.u_spec u, ?_⟩
  rintro ⟨m,v⟩ e
  change P.α m * (v : A) = u at e
  have hm : IsUnit (P.α m) := v.isUnit.mul_right_iff.mp (e.symm ▸ u.isUnit)
  change P.con.mk' (m,v) = P.con.mk' (1,u)
  exact (Con.eq _).mpr ⟨1,m,by simpa [hm, mul_comm] using e⟩

private lemma pair (m : P.M) (u : Aˣ) :
    P.toAssoc.map m * P.assoc_isLog.unit u = P.con.mk' (m,u) := by
  rw [← P.assoc_isLog.eq_unit (P.u_spec u)]
  change P.con.mk' (m,1) * P.con.mk' (1,u) = _
  rw [← map_mul]; simp

lemma assoc_surj (x : P.assoc.M) :
    ∃ m u, x = P.toAssoc.map m * P.assoc_isLog.unit u := by
  obtain ⟨m,u⟩ := x
  exact ⟨m,u,(P.pair ..).symm⟩

lemma assoc_eq (m n : P.M) (u v : Aˣ) :
    P.toAssoc.map m * P.assoc_isLog.unit u = P.toAssoc.map n * P.assoc_isLog.unit v ↔
    ∃ x y, IsUnit (P.α x) ∧ IsUnit (P.α y) ∧ m*x = n*y ∧
      (u : A) * P.α y = (v : A) * P.α x := by
  rw [pair, pair]
  exact Con.eq _

/-- Pushout elimination. -/
def assocLift (f : P.M →* N) (g : Aˣ →* N)
    (h : ∀ x (u : Aˣ), P.α x = u → f x = g u) :
    P.assoc.M →* N :=
  P.liftAux f g h

@[simp] public lemma assocLift_toAssoc (f : P.M →* N) (g : Aˣ →* N) (h) (m) :
    P.assocLift f g h (P.toAssoc.map m) = f m :=
  show f m * g 1 = _ by rw [map_one, mul_one]

@[simp] public lemma assocLift_unit (f : P.M →* N) (g : Aˣ →* N) (h) (u) :
    P.assocLift f g h (P.assoc_isLog.unit u) = g u := by
  rw [← P.assoc_isLog.eq_unit (P.u_spec u)]
  change f 1 * g u = _
  rw [map_one, one_mul]

section

instance [IsCancelMul P.M] : IsCancelMul P.assoc.M := by
  suffices hc : ∀ x y z : P.assoc.M, x*z = y*z → x = y by
    exact {
      mul_right_cancel := by intro _ _ _ e; exact hc _ _ _ e
      mul_left_cancel := by intro z x y e; exact hc x y z ((mul_comm ..).trans (e.trans (mul_comm ..)))
    }
  intro x y z e
  obtain ⟨m,u,rfl⟩ := P.assoc_surj x
  obtain ⟨n,v,rfl⟩ := P.assoc_surj y
  obtain ⟨a,w,rfl⟩ := P.assoc_surj z
  rw [← mul_assoc, ← mul_assoc _ (P.toAssoc.map a)] at e
  replace e := ((Group.isUnit w).map P.assoc_isLog.unit).mul_left_inj.mp e
  rw [mul_right_comm, mul_right_comm _ (P.assoc_isLog.unit v), ← map_mul, ← map_mul] at e
  obtain ⟨x,y,h,k,s,t⟩ := (P.assoc_eq ..).mp e
  rw [mul_right_comm, mul_right_comm n, mul_left_inj] at s
  exact (P.assoc_eq ..).mpr ⟨x,y,h,k,s,t⟩

variable {P} {Q : Prelog B} {f : A →+* B}

namespace Hom

def liftAssoc (φ : P.Hom Q f) (hq : Q.IsLog) : P.assoc.Hom Q f where
  map := P.assocLift φ.map (hq.unit.comp (Units.map f)) fun x u e =>
    hq.eq_unit (by simp [e])
  comm x := by
    obtain ⟨m,u,rfl⟩ := P.assoc_surj x
    simp

@[simp] lemma liftAssoc_toAssoc (φ : P.Hom Q f) (hq : Q.IsLog) (m) :
    (φ.liftAssoc hq).map (P.toAssoc.map m) = φ.map m :=
  by simp [liftAssoc]

lemma assoc_ext (hq : Q.IsLog) {φ ψ : P.assoc.Hom Q f}
    (h : ∀ m, φ.map (P.toAssoc.map m) = ψ.map (P.toAssoc.map m)) : φ = ψ := by
  apply Prelog.Hom.ext; apply MonoidHom.ext; intro x
  obtain ⟨m,u,rfl⟩ := P.assoc_surj x
  rw [map_mul, map_mul, h, φ.map_unit _ hq, ψ.map_unit _ hq]

lemma assoc_ext' (hq : Q.IsLog) (φ ψ : P.assoc.Hom Q f)
    (h : ∀ m, φ.map (P.toAssoc.map m) = ψ.map (P.toAssoc.map m))
    (x) : φ.map x = ψ.map x := by rw [assoc_ext hq h]

def assoc (φ : P.Hom Q f) : P.assoc.Hom Q.assoc f :=
  (Q.toAssoc.comp φ).liftAssoc Q.assoc_isLog

@[simp] lemma assoc_toAssoc (φ : P.Hom Q f) (m) :
    φ.assoc.map (P.toAssoc.map m) = Q.toAssoc.map (φ.map m) :=
  liftAssoc_toAssoc ..

@[simp] lemma assoc_id (P : Prelog A) : (id P).assoc = id P.assoc :=
  assoc_ext (assoc_isLog _) (by simp)

variable {C : Type*} [CommRing C] {R : Prelog C} {g : B →+* C}

lemma assoc_comp (ψ : Q.Hom R g) (φ : P.Hom Q f) :
    (ψ.comp φ).assoc = ψ.assoc.comp φ.assoc :=
  assoc_ext (assoc_isLog _) (by simp)

end Hom

lemma IsLog.bijective_toAssoc (h : P.IsLog) : Bijective P.toAssoc.map := by
  let φ := (Hom.id P).liftAssoc h
  have a : LeftInverse φ.map P.toAssoc.map := (Hom.id P).liftAssoc_toAssoc _
  have b : P.toAssoc.comp φ = Hom.id P.assoc :=
    Hom.assoc_ext P.assoc_isLog (by simp [φ])
  have c : RightInverse φ.map P.toAssoc.map := fun x =>
    congrArg (fun ψ => Hom.map ψ x) b
  exact ⟨a.injective, c.surjective⟩

/-! ## Strict maps -/

namespace Hom

variable {C : Type*} [CommRing C] {R : Prelog C} {g : B →+* C}

def inv {P Q : Prelog A} (φ : P.Hom Q (RingHom.id A))
    (h : Bijective φ.map) : Q.Hom P (RingHom.id A) where
  map := (MulEquiv.ofBijective φ.map h).symm
  comm x := by
    let e := MulEquiv.ofBijective φ.map h
    change P.α (e.symm x) = Q.α x
    calc
      _ = Q.α (e (e.symm x)) := (φ.comm _).symm
      _ = _ := by rw [e.apply_symm_apply]

@[simp] lemma inv_apply {P Q : Prelog A} (φ : P.Hom Q (RingHom.id A))
    (h : Bijective φ.map) (m) : (φ.inv h).map (φ.map m) = m :=
  (MulEquiv.ofBijective φ.map h).symm_apply_apply m

@[simp] lemma apply_inv {P Q : Prelog A} (φ : P.Hom Q (RingHom.id A))
    (h : Bijective φ.map) (m) : φ.map ((φ.inv h).map m) = m :=
  (MulEquiv.ofBijective φ.map h).apply_symm_apply m

/-- Strictness: isomorphism on associated log structures after change of rings. -/
def IsStrict (φ : P.Hom Q f) : Prop := Bijective φ.push.assoc.map

def asPush (g : B →+* C) (τ : P.Hom R (g.comp f)) : (P.push f).Hom R g :=
  ⟨τ.map, τ.comm⟩

namespace IsStrict

variable {φ : P.Hom Q f}

lemma assoc_surj (h : φ.IsStrict) (x : Q.assoc.M) :
    ∃ m u, x = Q.toAssoc.map (φ.map m) * Q.assoc_isLog.unit u := by
  obtain ⟨y,rfl⟩ := h.2 x
  obtain ⟨m,u,rfl⟩ := (P.push f).assoc_surj y
  refine ⟨m,u,?_⟩
  rw [map_mul, assoc_toAssoc, map_unit _ _ Q.assoc_isLog]
  rfl

lemma surj (h : φ.IsStrict) (hq : Q.IsLog) (x : Q.M) :
    ∃ m u, x = φ.map m * hq.unit u := by
  obtain ⟨m,u,e⟩ := h.assoc_surj (Q.toAssoc.map x)
  refine ⟨m,u,hq.bijective_toAssoc.1 ?_⟩
  rw [map_mul, map_unit _ _ Q.assoc_isLog]
  exact e

lemma ext (h : φ.IsStrict) (hr : R.IsLog) {ψ τ : Q.Hom R g}
    (e : ∀ m, ψ.map (φ.map m) = τ.map (φ.map m)) : ψ = τ := by
  apply Prelog.Hom.ext; apply MonoidHom.ext; intro x
  rw [← ψ.liftAssoc_toAssoc hr, ← τ.liftAssoc_toAssoc hr]
  obtain ⟨m,u,t⟩ := h.assoc_surj (Q.toAssoc.map x)
  rw [t, map_mul, map_mul, liftAssoc_toAssoc, liftAssoc_toAssoc, e,
    (ψ.liftAssoc hr).map_unit _ hr, (τ.liftAssoc hr).map_unit _ hr]

/-- Descent across a strict map. -/
def desc (h : φ.IsStrict) (hr : R.IsLog) (g : B →+* C) (τ : P.Hom R (g.comp f)) : Q.Hom R g :=
  ((τ.asPush g).liftAssoc hr).comp ((φ.push.assoc.inv h).comp Q.toAssoc)

@[simp] lemma desc_apply (h : φ.IsStrict) (hr : R.IsLog)
    (g : B →+* C) (τ : P.Hom R (g.comp f)) (m) :
    (h.desc hr g τ).map (φ.map m) = τ.map m := by
  change ((τ.asPush g).liftAssoc hr).map
    ((φ.push.assoc.inv h).map (Q.toAssoc.map (φ.push.map m))) = _
  erw [← assoc_toAssoc, inv_apply, liftAssoc_toAssoc]
  rfl

lemma criterion (inv : Q.Hom (P.push f).assoc (RingHom.id B))
    (s : ∀ m, inv.map (φ.map m) = (P.push f).toAssoc.map m)
    (e : ∀ ψ τ : Q.Hom Q.assoc (RingHom.id B),
      (∀ m, ψ.map (φ.map m) = τ.map (φ.map m)) → ψ = τ) :
    φ.IsStrict := by
  let i := inv.liftAssoc (assoc_isLog _)
  have a : i.comp φ.push.assoc = .id _ := by
    apply assoc_ext (assoc_isLog _)
    intro m
    change i.map (φ.push.assoc.map _) = _
    dsimp only [i]
    rw [assoc_toAssoc, liftAssoc_toAssoc]
    exact s _
  have b : φ.push.assoc.comp inv = Q.toAssoc := by
    apply e
    intro m
    change φ.push.assoc.map (inv.map _) = _
    rw [s, assoc_toAssoc]
    rfl
  have c : φ.push.assoc.comp i = .id _ := by
    apply assoc_ext (assoc_isLog _)
    intro m
    change φ.push.assoc.map (i.map _) = _
    dsimp only [i]
    rw [liftAssoc_toAssoc]
    exact congrArg (fun x => Hom.map x m) b
  have left : LeftInverse i.map φ.push.assoc.map :=
    fun m => congrArg (fun x => Hom.map x m) a
  have right : RightInverse i.map φ.push.assoc.map :=
    fun m => congrArg (fun x => Hom.map x m) c
  exact ⟨left.injective, right.surjective⟩

lemma comp {ψ : Q.Hom R g} (k : ψ.IsStrict) (h : φ.IsStrict) :
    (ψ.comp φ).IsStrict := by
  let τ := (P.push (g.comp f)).toAssoc.comp (P.pushHom (g.comp f))
  refine criterion (k.desc (assoc_isLog _) (RingHom.id C)
    (h.desc (assoc_isLog _) g τ)) ?_ ?_
  · intro m
    rw [comp_map, MonoidHom.comp_apply, desc_apply, desc_apply]
    rfl
  · intro r s e
    have v : r.comp ψ = s.comp ψ := h.ext (assoc_isLog _) e
    exact k.ext (assoc_isLog _) (fun x => congrArg (fun y => Hom.map y x) v)

lemma of_comp {ψ : Q.Hom R g} (k : (ψ.comp φ).IsStrict) (h : φ.IsStrict) :
    ψ.IsStrict := by
  let τ := (Q.push g).toAssoc.comp (Q.pushHom g)
  let u := k.desc (assoc_isLog _) (RingHom.id C) (τ.comp φ)
  refine criterion u ?_ ?_
  · have v : u.comp ψ = τ :=
      h.ext (assoc_isLog _) (k.desc_apply _ _ _)
    intro m
    exact congrArg (fun y => Hom.map y m) v
  · intro r s e
    exact k.ext (assoc_isLog _) (fun _ => e _)

lemma of_bijective (h : Bijective φ.map) : φ.IsStrict := by
  refine criterion ((P.push f).toAssoc.comp (φ.push.inv h)) ?_ ?_
  · intro m
    change (P.push f).toAssoc.map ((φ.push.inv h).map (φ.push.map m)) = _
    erw [inv_apply]
  · intro _ _ e
    apply Prelog.Hom.ext; apply MonoidHom.ext; intro x
    obtain ⟨m,rfl⟩ := h.2 x
    exact e _

lemma id (P : Prelog A) : (Hom.id P).IsStrict := of_bijective bijective_id

lemma ofEq (h : φ.IsStrict) {f' : A →+* B} (e : f = f') : (φ.ofEq e).IsStrict := by
  cases e; exact h

lemma push (h : φ.IsStrict) : φ.push.IsStrict :=
  of_comp (φ := P.pushHom f) h (of_bijective bijective_id)

lemma iff_lift_bijective (hq : Q.IsLog) :
    φ.IsStrict ↔ Bijective (φ.push.liftAssoc hq).map := by
  have e : φ.push.assoc = Q.toAssoc.comp (φ.push.liftAssoc hq) :=
    assoc_ext (assoc_isLog _) (by simp)
  rw [IsStrict, e]
  exact hq.bijective_toAssoc.of_comp_iff' _

end IsStrict

end Hom

lemma toAssoc_strict (P : Prelog A) : P.toAssoc.IsStrict := by
  let τ := (P.push (RingHom.id A)).toAssoc.comp (P.pushHom _)
  exact .criterion (τ.liftAssoc (assoc_isLog _)) (τ.liftAssoc_toAssoc _) (fun _ _ =>
    Hom.assoc_ext (assoc_isLog _))

lemma pushHom_strict (P : Prelog A) (f : A →+* B) : (P.pushHom f).IsStrict :=
  .of_bijective bijective_id

namespace Hom

lemma IsStrict.of_trivial (φ : P.Hom Q f)
    (hp : ∀ x, IsUnit (f (P.α x))) (hq : ∀ y, IsUnit (Q.α y)) : φ.IsStrict := by
  refine ⟨?_,?_⟩
  · intro x y e
    apply (assoc_isLog _).inj
    · obtain ⟨m,u,rfl⟩ := (P.push f).assoc_surj x
      rw [map_mul, α_toAssoc, IsLog.α_unit]
      exact (hp m).mul u.isUnit
    · simpa using congrArg Q.assoc.α e
  · intro y
    have hy : IsUnit (Q.assoc.α y) := by
      obtain ⟨n,v,rfl⟩ := Q.assoc_surj y
      rw [map_mul, α_toAssoc, IsLog.α_unit]
      exact (hq n).mul v.isUnit
    exact ⟨(assoc_isLog _).unit hy.unit, (Q.assoc_isLog.inj hy (by simp)).symm⟩

lemma IsStrict.eq (φ : P.Hom Q f) (hq : Q.IsLog) (h : φ.IsStrict)
    (m n : P.M) (u v : Bˣ) :
    φ.map m * hq.unit u = φ.map n * hq.unit v ↔
    ∃ x y, IsUnit (f (P.α x)) ∧ IsUnit (f (P.α y)) ∧ m*x = n*y ∧
      (u : B) * f (P.α y) = (v : B) * f (P.α x) := by
  have t := (P.push f).assoc_eq m n u v
  rw [← ((IsStrict.iff_lift_bijective hq).mp h).1.eq_iff] at t
  rw [map_mul, map_mul, liftAssoc_toAssoc, liftAssoc_toAssoc, map_unit _ _ hq,
    map_unit _ _ hq] at t
  exact t

/-- Strict local map between logs realizes contraction of the source
along the map on units. Explicit equality criterion. -/
lemma IsStrict.eq_local {φ : P.Hom Q f} (h : φ.IsStrict)
    (hp : P.IsLog) (hq : Q.IsLog) (loc : ∀ a, IsUnit (f a) → IsUnit a)
    (m n : P.M) (u v : Bˣ) :
    φ.map m * hq.unit u = φ.map n * hq.unit v ↔
    ∃ a : Aˣ, m = n * hp.unit a ∧ v = u * Units.map f a := by
  constructor
  · intro e
    obtain ⟨x,y,hx,hy,t,s⟩ := (h.eq _ hq ..).mp e
    let a := (loc _ hx).unit
    let b := (loc _ hy).unit
    have ax : hp.unit a = x := hp.unit_of ..
    have by' : hp.unit b = y := hp.unit_of ..
    refine ⟨b/a,?_,?_⟩
    · apply ((Group.isUnit a).map hp.unit).mul_left_inj.mp
      rw [mul_assoc n, ← map_mul, div_mul_cancel, ax, by']
      exact t
    · rw [map_div, ← mul_div_assoc]
      apply mul_right_cancel (b := Units.map f a)
      rw [div_mul_cancel]
      exact Units.ext s.symm
  · rintro ⟨a,rfl,rfl⟩
    rw [map_mul, map_unit _ _ hq, map_mul, mul_assoc,
      mul_comm (hq.unit u)]

lemma IsStrict.iff_bijective {Q : Prelog A} {φ : P.Hom Q (RingHom.id A)}
    (hp : P.IsLog) (hq : Q.IsLog) : φ.IsStrict ↔ Bijective φ.map := by
  refine ⟨fun h => ?_, IsStrict.of_bijective⟩
  have e : φ.map = (φ.push.liftAssoc hq).map.comp (P.push (RingHom.id A)).toAssoc.map :=
    MonoidHom.ext fun _ => (liftAssoc_toAssoc ..).symm
  rw [e]
  exact ((IsStrict.iff_lift_bijective hq).mp h).comp hp.bijective_toAssoc

end Hom

lemma unitsMap_strict (f : A →+* B) : (unitsMap f).IsStrict :=
  .of_trivial _ (fun x => x.isUnit.map f) (fun y => y.isUnit)

end

end OAI.NumberTheory.Transcendence.Prelog

end
end

-- OAI.NumberTheory.Transcendence.Geo.Log.Ordinary
section

/-!
# Ordinary and logarithmic parts of derivations

We split `D.IsDeriv` into the ordinary derivation condition (including
any chain rules in force), a compatible logarithmic part, and vanishing
on log constants. The compatible logarithmic parts for a given ordinary
derivation are maps into an auxiliary log structure. In particular they
extend uniquely across strict maps.

We also provide API simplifying the case of trivial prelog.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Diff

open Prelog Function

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
variable {P : Prelog A} {Q : Prelog B} {D : Diff P}
variable {f : A →+* B} {g : B →+* C}

/-- Keep only the ordinary (not logarithmic) data. -/
def ordinary (D : Diff P) : Diff (triv A) where
  const := D.const
  logConst _ := False
  chain := D.chain
  dd := D.dd

lemma ordinary_allows (D : Diff P) :
    D.ordinary.Allows D (trivHom P (RingHom.id A)) :=
  .of_raw (fun _ h => h) (fun _ => False.elim) (fun _ _ _ _ h => h)

@[simp] lemma triv_dlog (D : Diff (triv A)) (m) : D.dlog m = 0 := D.dlog_one

section

variable {N : Type*} [AddCommGroup N] [Module B N]

lemma triv_ext {D : Diff (triv A)} {u v : D.Omega →ₛₗ[f] N}
    (h : ∀ x, u (D.dx x) = v (D.dx x)) : u = v :=
  omega_ext h (by simp)

lemma triv_induction {D : Diff (triv A)} {p : D.Omega → Prop} (w : D.Omega)
    (dx : ∀ x, p (D.dx x))
    (add : ∀ x y, p x → p y → p (x+y))
    (smul : ∀ (a : A) x, p x → p (a • x)) : p w :=
  omega_induction w dx (fun _ => by simpa using dx 0) add smul

structure IsOrd (D : Diff P) (f : A →+* B) (δ : A → N) : Prop where
  add (x y) : δ (x+y) = δ x + δ y
  mul (x y) : δ (x*y) = f x • δ y + f y • δ x
  const {x} : D.const x → δ x = 0
  chain {n u x du} : D.chain n u x du → δ u = ∑ i, f (du i) • δ (x i)

/-- Compatible log part; ignores additional relations. -/
structure LogPart (P : Prelog A) (f : A →+* B) (δ : A → N) (τ : P.M → N) : Prop where
  mul (x y) : τ (x*y) = τ x + τ y
  α (x) : δ (P.α x) = f (P.α x) • τ x

variable {δ : A → N} {τ : P.M → N}

lemma IsOrd.combine (h : D.IsOrd f δ) (l : LogPart P f δ τ)
    (e : ∀ x, D.logConst x → τ x = 0) : D.IsDeriv f δ τ :=
  ⟨h.add,h.mul,l.mul,l.α,h.const,e _,h.chain⟩

lemma IsDeriv.isOrd (h : D.IsDeriv f δ τ) : D.IsOrd f δ :=
  ⟨h.add,h.mul,h.const,h.chain⟩

lemma IsDeriv.logPart (h : D.IsDeriv f δ τ) : LogPart P f δ τ :=
  ⟨h.log_mul,h.α⟩

lemma IsOrd.one (h : D.IsOrd f δ) : δ 1 = 0 := by simpa using h.mul 1 1

lemma LogPart.triv (f : A →+* B) (h : δ 1 = 0) :
    LogPart (triv A) f δ (fun _ => 0) :=
  ⟨fun _ _ => (add_zero _).symm,fun _ => h.trans (smul_zero _).symm⟩

lemma LogPart.one (h : LogPart P f δ τ) : τ 1 = 0 := by simpa using h.mul 1 1

lemma IsOrd.triv {D : Diff (triv A)} (h : D.IsOrd f δ) :
    D.IsDeriv f δ (fun _ => 0) :=
  h.combine (.triv f h.one) (fun _ _ => rfl)

lemma ordinary_isOrd : D.ordinary.IsOrd f δ ↔ D.IsOrd f δ :=
  ⟨fun h => ⟨h.add,h.mul,h.const,h.chain⟩, fun h => ⟨h.add,h.mul,h.const,h.chain⟩⟩

lemma IsOrd.ordinary (h : D.IsOrd f δ) :
    D.ordinary.IsDeriv f δ (fun _ => 0) :=
  (ordinary_isOrd.mpr h).triv

lemma isOrd_of_map (l : D.ordinary.Omega →ₛₗ[f] N)
    (dx : ∀ x, l (D.ordinary.dx x) = δ x) : D.IsOrd f δ :=
  ordinary_isOrd.mp (isDeriv_of_map l dx (τ := fun _ => 0) (by simp)).isOrd

namespace IsOrd

open Multiplicative

def graphSubmonoid (h : D.IsOrd f δ) : Submonoid (A × Multiplicative N) where
  carrier := {x | δ x.1 = f x.1 • toAdd x.2}
  one_mem' := by simpa using h.one
  mul_mem' := by
    rintro ⟨x,a⟩ ⟨y,b⟩ ha hb
    change δ x = _ at ha
    change δ y = _ at hb
    change δ (x*y) = f (x*y) • (toAdd a + toAdd b)
    rw [h.mul, ha, hb, smul_add, map_mul, ← mul_smul, ← mul_smul, mul_comm (f y), add_comm]

abbrev graph (h : D.IsOrd f δ) : Prelog A where
  M := h.graphSubmonoid
  α := (MonoidHom.fst ..).comp h.graphSubmonoid.subtype

lemma graph_isLog (h : D.IsOrd f δ) : h.graph.IsLog := by
  intro u
  let w := f (↑u⁻¹) • δ u
  have : δ u = f u • w := by simp [w, ← mul_smul, ← map_mul]
  refine ⟨⟨(u, ofAdd w),this⟩,rfl,?_⟩
  rintro ⟨⟨x,a⟩,ha⟩ e
  change x = u at e
  subst x
  change δ u = f u • toAdd a at ha
  have e : w = toAdd a := by simp [w, ha, ← mul_smul, ← map_mul]
  exact Subtype.ext (Prod.ext rfl (congrArg ofAdd e.symm))

end IsOrd

end

section

variable {N : Type*} [AddCommGroup N] [Module C N] {δ : B → N} {τ : Q.M → N}

lemma LogPart.comp (h : LogPart Q g δ τ) (φ : P.Hom Q f) :
    LogPart P (g.comp f) (fun x => δ (f x)) (fun x => τ (φ.map x)) where
  mul _ _ := by rw [map_mul, h.mul]
  α _ := by rw [RingHom.comp_apply, ← φ.comm, h.α]

namespace IsOrd

open Multiplicative

variable {E : Diff Q} {σ : P.M → N}

def graphHom (h : E.IsOrd g δ)
    (l : LogPart P (g.comp f) (fun x => δ (f x)) σ) :
    P.Hom h.graph f where
  map := {
    toFun := fun x => ⟨(f (P.α x), ofAdd (σ x)), l.α x⟩
    map_one' := Subtype.ext <| Prod.ext (by simp) (congrArg ofAdd l.one)
    map_mul' := fun _ _ => Subtype.ext <| Prod.ext (by simp) (congrArg ofAdd (l.mul _ _)) }
  comm _ := rfl

lemma graphPart (h : E.IsOrd g δ) (k : Q.Hom h.graph (RingHom.id B)) :
    LogPart Q g δ (fun x => toAdd (k.map x).val.2) where
  mul _ _ := by rw [map_mul]; rfl
  α x := by
    have e : (k.map x).val.1 = Q.α x := k.comm x
    rw [← e]
    exact (k.map x).property

lemma exists_logPart (h : E.IsOrd g δ) {φ : P.Hom Q f} (s : φ.IsStrict)
    (l : LogPart P (g.comp f) (fun x => δ (f x)) σ) :
    ∃ τ, LogPart Q g δ τ ∧ ∀ x, τ (φ.map x) = σ x := by
  refine ⟨_,h.graphPart (s.desc h.graph_isLog (RingHom.id B) (h.graphHom l)), ?_⟩
  intro x
  dsimp only
  rw [s.desc_apply]
  rfl

lemma logPart_ext (h : E.IsOrd g δ) {φ : P.Hom Q f} (s : φ.IsStrict)
    {τ₁ τ₂ : Q.M → N} (l₁ : LogPart Q g δ τ₁) (l₂ : LogPart Q g δ τ₂)
    (e : ∀ x, τ₁ (φ.map x) = τ₂ (φ.map x)) : τ₁ = τ₂ := by
  have k : h.graphHom (f := RingHom.id B) l₁ = h.graphHom (f := RingHom.id B) l₂ :=
    s.ext h.graph_isLog (fun x => Subtype.ext <| Prod.ext rfl <| congrArg ofAdd (e x))
  funext x
  exact congrArg (fun j : Q.Hom h.graph (RingHom.id B) => toAdd (Prelog.Hom.map j x).val.2) k

end IsOrd

lemma isOrd_zero (E : Diff Q) (g : B →+* C) : E.IsOrd g (fun _ => (0 : N)) where
  add _ _ := by simp
  mul _ _ := by simp
  const _ := rfl
  chain _ := by simp

lemma logPart_zero (Q : Prelog B) (g : B →+* C) :
    LogPart Q g (fun _ => (0 : N)) (fun _ => 0) where
  mul _ _ := by simp
  α _ := by simp

lemma LogPart.zero_of_strict {φ : P.Hom Q f} (l : LogPart Q g δ τ) (s : φ.IsStrict)
    (h : ∀ x, δ x = 0) (e : ∀ x, τ (φ.map x) = 0) (m : Q.M) : τ m = 0 := by
  cases funext h
  exact congrFun ((isOrd_zero (abs Q) g).logPart_ext s l (logPart_zero Q g) e) m

lemma IsDeriv.log_ext {E : Diff Q} {δ' : B → N} {τ' : Q.M → N}
    (d : E.IsDeriv g δ τ) (d' : E.IsDeriv g δ' τ') {φ : P.Hom Q f}
    (s : φ.IsStrict) (e : ∀ x, δ x = δ' x) (l : ∀ x, τ (φ.map x) = τ' (φ.map x)) :
    τ = τ' := by
  cases funext e
  exact d.isOrd.logPart_ext s d.logPart d'.logPart l

lemma omega_ext_strict {E : Diff Q} {u v : E.Omega →ₛₗ[g] N}
    {φ : P.Hom Q f} (s : φ.IsStrict) (dx : ∀ x, u (E.dx x) = v (E.dx x))
    (l : ∀ x, u (E.dlog (φ.map x)) = v (E.dlog (φ.map x))) : u = v :=
  omega_ext dx (congrFun ((E.isDeriv.map u).log_ext (E.isDeriv.map v) s dx l))

end

end OAI.NumberTheory.Transcendence.Diff

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.Log.Kaehler
section

/-! # Ordinary and strict relative differentials

The ordinary part of `Diff.rel` identifies with Kähler differentials.
For strict prelog maps, all relative differentials are ordinary.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Diff

open KaehlerDifferential Function

variable {A B : Type*} [CommRing A] [CommRing B] {P : Prelog A} {Q : Prelog B}

section
variable {f : A →+* B} {φ : P.Hom Q f}

/-- An ordinary relative derivation admits a log enhancement in the strict case. -/
lemma IsOrd.rel_lift {C : Type*} [CommRing C] {g : B →+* C}
    {N : Type*} [AddCommGroup N] [Module C N] {δ : B → N}
    (d : (rel φ).IsOrd g δ) (s : φ.IsStrict) :
    ∃ τ, (rel φ).IsDeriv g δ τ := by
  have l : LogPart P (g.comp f) (fun x => δ (f x)) (fun _ => 0) :=
    ⟨fun _ _ => (add_zero _).symm,fun x => (d.const ⟨_,rfl⟩).trans (smul_zero _).symm⟩
  obtain ⟨τ,h,h0⟩ := d.exists_logPart s l
  exact ⟨τ,d.combine h (by rintro _ ⟨x,rfl⟩; exact h0 x)⟩

/-- For a strict map, all relative differentials are ordinary. -/
lemma rel_ordinary_bijective (s : φ.IsStrict) :
    Bijective (rel φ).ordinary_allows.omegaMap := by
  obtain ⟨τ,d⟩ := (ordinary_isOrd.mp (rel φ).ordinary.isDeriv.isOrd).rel_lift s
  have e₁ : d.lift.comp (rel φ).ordinary_allows.omegaMap = .id :=
    triv_ext (by simp)
  have e₂ : (rel φ).ordinary_allows.omegaMap.comp d.lift = .id :=
    omega_ext_strict s (by simp) (by simp)
  have li : LeftInverse d.lift (rel φ).ordinary_allows.omegaMap :=
    DFunLike.congr_fun e₁
  have ri : RightInverse d.lift (rel φ).ordinary_allows.omegaMap :=
    DFunLike.congr_fun e₂
  exact ⟨li.injective,ri.surjective⟩

end

section

variable [Algebra A B]

/-- From Kähler to any differentials where the given base is constant. -/
lemma exists_ofKaehler {E : Diff Q} (h : ∀ x, E.dx (algebraMap A B x) = 0) :
    ∃ L : Ω[B⁄A] →ₗ[B] E.Omega, ∀ x, L (D A B x) = E.dx x := by
  let := Module.compHom E.Omega (algebraMap A B)
  have : IsScalarTower A B E.Omega := .of_algebraMap_smul fun _ _ => rfl
  let δ : Derivation A B E.Omega :=
    Derivation.mk' { E.dx with
      map_smul' := fun a x => show E.dx (a • x) = algebraMap A B a • E.dx x by
        rw [Algebra.smul_def, dx_mul, h, smul_zero, add_zero] }
      E.dx_mul
  exact ⟨δ.liftKaehlerDifferential,δ.liftKaehlerDifferential_comp_D⟩

variable (φ : P.Hom Q (algebraMap A B))

lemma relKaehler_isOrd : (rel φ).IsOrd (RingHom.id B) (D A B) where
  add := map_add _
  mul := (D A B).leibniz
  const := by rintro _ ⟨x,rfl⟩; simp
  chain := False.elim

lemma exists_ordEquiv :
    ∃ e : Ω[B⁄A] ≃ₗ[B] (rel φ).ordinary.Omega, ∀ x, e (D A B x) = (rel φ).ordinary.dx x := by
  obtain ⟨L,h⟩ := exists_ofKaehler (fun x => (rel φ).ordinary.dx_const ⟨x,rfl⟩)
  have d := (relKaehler_isOrd φ).ordinary
  refine ⟨.ofLinearMap L d.lift ?_ ?_,h⟩
  · exact triv_ext (by simp [h])
  · apply Derivation.liftKaehlerDifferential_unique
    ext x
    change d.lift (L (D A B x)) = _
    rw [h, d.lift_dx]; rfl

/-- Kähler differentials identify with ordinary relative differentials. -/
def ordEquiv : Ω[B⁄A] ≃ₗ[B] (rel φ).ordinary.Omega :=
  (exists_ordEquiv φ).choose

@[simp] lemma ordEquiv_D (x) : ordEquiv φ (D A B x) = (rel φ).ordinary.dx x :=
  (exists_ordEquiv φ).choose_spec _

@[simp] lemma ordEquiv_symm_dx (x) : (ordEquiv φ).symm ((rel φ).ordinary.dx x) = D A B x :=
  (ordEquiv φ).symm_apply_eq.mpr (ordEquiv_D φ x).symm

/-- Kähler differentials map to relative differentials. -/
def toRel : Ω[B⁄A] →ₗ[B] (rel φ).Omega :=
  (rel φ).ordinary_allows.omegaMap.comp (ordEquiv φ).toLinearMap

@[simp] lemma toRel_D (x) : toRel φ (D A B x) = (rel φ).dx x := by simp [toRel]

variable {φ} (s : φ.IsStrict)

lemma toRel_bijective (s : φ.IsStrict) : Bijective (toRel φ) :=
  (rel_ordinary_bijective s).comp (ordEquiv φ).bijective

/-- Kähler differentials identify with relative differentials in the strict case. -/
def relEquiv (s : φ.IsStrict) : Ω[B⁄A] ≃ₗ[B] (rel φ).Omega :=
  .ofBijective _ (toRel_bijective s)

@[simp] lemma relEquiv_D (x) : relEquiv s (D A B x) = (rel φ).dx x := toRel_D φ x

@[simp] lemma relEquiv_symm_dx (x) : (relEquiv s).symm ((rel φ).dx x) = D A B x :=
  (relEquiv s).symm_apply_eq.mpr (relEquiv_D s x).symm

end

end OAI.NumberTheory.Transcendence.Diff

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.Log.StrictBasis
section

/-! # Bases of relative differentials from coordinates -/

section
noncomputable section

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Diff Module

namespace RingHom.FormalChart

variable {A B : Type*} [CommRing A] [CommRing B] {P : Prelog A} {Q : Prelog B}
variable {f : A →+* B} {ι : Type*} {z : ι → B}

/-- Basis for ordinary relative differentials. -/
def ordBasis (h : f.FormalChart z) (φ : P.Hom Q f) : Basis ι B (rel φ).ordinary.Omega :=
  letI := f.toAlgebra
  ((show (algebraMap A B).FormalChart z from h).basis).map (ordEquiv (A := A) φ)

lemma ordBasis_apply (h : f.FormalChart z) (φ : P.Hom Q f) (i) :
    h.ordBasis φ i = (rel φ).ordinary.dx (z i) := by
  let := f.toAlgebra
  unfold ordBasis
  rw [Basis.map_apply, basis_apply, ordEquiv_D]

/-- Basis for strict relative differentials. -/
def relBasis (h : f.FormalChart z) {φ : P.Hom Q f} (s : φ.IsStrict) :
    Basis ι B (rel φ).Omega :=
  letI := f.toAlgebra
  ((show (algebraMap A B).FormalChart z from h).basis).map (relEquiv (A := A) s)

lemma relBasis_apply (h : f.FormalChart z) {φ : P.Hom Q f} (s : φ.IsStrict) (i) :
    h.relBasis s i = (rel φ).dx (z i) := by
  let := f.toAlgebra
  unfold relBasis
  rw [Basis.map_apply, basis_apply, relEquiv_D]

end RingHom.FormalChart

end
end
end
