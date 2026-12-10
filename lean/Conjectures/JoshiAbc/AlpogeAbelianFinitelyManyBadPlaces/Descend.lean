import Mathlib

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace AbelianBadPlaces.Descend


section Ops

variable {S G0 : Scheme.{0}} (gh : G0 ⟶ S)

/-- Structure maps of `G0 ×_S G0` and `G0 ×_S G0 ×_S G0`. -/
noncomputable abbrev h2 : pullback gh gh ⟶ S := pullback.fst gh gh ≫ gh
noncomputable abbrev h3 : pullback (h2 gh) gh ⟶ S := pullback.fst (h2 gh) gh ≫ h2 gh

/-- Unit, inverse and multiplication over a base `s : B ⟶ S`, as maps to `G0`. -/
structure Ops {B : Scheme.{0}} (s : B ⟶ S) where
  e : B ⟶ G0
  he : e ≫ gh = s
  i : pullback s gh ⟶ G0
  hi : i ≫ gh = pullback.fst _ _ ≫ s
  m : pullback s (h2 gh) ⟶ G0
  hm : m ≫ gh = pullback.fst _ _ ≫ s

variable {gh} {B : Scheme.{0}} {s : B ⟶ S} (O : Ops gh s)

/-- Pointwise multiplication. -/
noncomputable def Ops.pM {T : Scheme.{0}} (t : T ⟶ B) (p q : T ⟶ G0) (hp : p ≫ gh = t ≫ s)
    (hq : q ≫ gh = t ≫ s) : T ⟶ G0 :=
  pullback.lift t (pullback.lift p q (hp.trans hq.symm)) (by simp [hp]) ≫ O.m

noncomputable def Ops.pE {T : Scheme.{0}} (t : T ⟶ B) : T ⟶ G0 := t ≫ O.e

noncomputable def Ops.pI {T : Scheme.{0}} (t : T ⟶ B) (p : T ⟶ G0) (hp : p ≫ gh = t ≫ s) :
    T ⟶ G0 :=
  pullback.lift t p hp.symm ≫ O.i

@[simp] lemma Ops.pM_gh {T : Scheme.{0}} (t : T ⟶ B) (p q : T ⟶ G0) (hp : p ≫ gh = t ≫ s)
    (hq : q ≫ gh = t ≫ s) : O.pM t p q hp hq ≫ gh = t ≫ s := by
  simp [Ops.pM, O.hm]

@[simp] lemma Ops.pE_gh {T : Scheme.{0}} (t : T ⟶ B) : O.pE t ≫ gh = t ≫ s := by
  simp [Ops.pE, O.he]

@[simp] lemma Ops.pI_gh {T : Scheme.{0}} (t : T ⟶ B) (p : T ⟶ G0) (hp : p ≫ gh = t ≫ s) :
    O.pI t p hp ≫ gh = t ≫ s := by
  simp [Ops.pI, O.hi]

lemma Ops.comp_pM {T T' : Scheme.{0}} (f : T' ⟶ T) (t : T ⟶ B) (p q : T ⟶ G0)
    (hp : p ≫ gh = t ≫ s) (hq : q ≫ gh = t ≫ s) :
    f ≫ O.pM t p q hp hq = O.pM (f ≫ t) (f ≫ p) (f ≫ q) (by simp [hp]) (by simp [hq]) := by
  simp only [Ops.pM, ← Category.assoc]
  congr 1
  ext <;> simp

lemma Ops.comp_pE {T T' : Scheme.{0}} (f : T' ⟶ T) (t : T ⟶ B) : f ≫ O.pE t = O.pE (f ≫ t) := by
  simp [Ops.pE]

lemma Ops.comp_pI {T T' : Scheme.{0}} (f : T' ⟶ T) (t : T ⟶ B) (p : T ⟶ G0)
    (hp : p ≫ gh = t ≫ s) :
    f ≫ O.pI t p hp = O.pI (f ≫ t) (f ≫ p) (by simp [hp]) := by
  simp only [Ops.pI, ← Category.assoc]
  congr 1
  ext <;> simp

/-- The left-hand sides of the four group laws (associativity, left unit, commutativity,
left inverse), evaluated on points `p q r`. -/
noncomputable def Ops.lhs (l : Fin 4) {T : Scheme.{0}} (t : T ⟶ B) (p q r : T ⟶ G0)
    (hp : p ≫ gh = t ≫ s) (hq : q ≫ gh = t ≫ s) (hr : r ≫ gh = t ≫ s) : T ⟶ G0 :=
  match l with
  | 0 => O.pM t (O.pM t p q hp hq) r (by simp) hr
  | 1 => O.pM t (O.pE t) p (by simp) hp
  | 2 => O.pM t p q hp hq
  | 3 => O.pM t (O.pI t p hp) p (by simp) hp

noncomputable def Ops.rhs (l : Fin 4) {T : Scheme.{0}} (t : T ⟶ B) (p q r : T ⟶ G0)
    (hp : p ≫ gh = t ≫ s) (hq : q ≫ gh = t ≫ s) (hr : r ≫ gh = t ≫ s) : T ⟶ G0 :=
  match l with
  | 0 => O.pM t p (O.pM t q r hq hr) hp (by simp)
  | 1 => p
  | 2 => O.pM t q p hq hp
  | 3 => O.pE t

lemma Ops.comp_lhs (l : Fin 4) {T T' : Scheme.{0}} (f : T' ⟶ T) (t : T ⟶ B) (p q r : T ⟶ G0)
    (hp : p ≫ gh = t ≫ s) (hq : q ≫ gh = t ≫ s) (hr : r ≫ gh = t ≫ s) :
    f ≫ O.lhs l t p q r hp hq hr = O.lhs l (f ≫ t) (f ≫ p) (f ≫ q) (f ≫ r)
      (by simp [hp]) (by simp [hq]) (by simp [hr]) := by
  fin_cases l <;> simp [Ops.lhs, Ops.comp_pM, Ops.comp_pE, Ops.comp_pI]

lemma Ops.comp_rhs (l : Fin 4) {T T' : Scheme.{0}} (f : T' ⟶ T) (t : T ⟶ B) (p q r : T ⟶ G0)
    (hp : p ≫ gh = t ≫ s) (hq : q ≫ gh = t ≫ s) (hr : r ≫ gh = t ≫ s) :
    f ≫ O.rhs l t p q r hp hq hr = O.rhs l (f ≫ t) (f ≫ p) (f ≫ q) (f ≫ r)
      (by simp [hp]) (by simp [hq]) (by simp [hr]) := by
  fin_cases l <;> simp [Ops.rhs, Ops.comp_pM, Ops.comp_pE, Ops.comp_pI]

/-- The group laws hold for all points. -/
def Ops.Laws : Prop :=
  ∀ (l : Fin 4) {T : Scheme.{0}} (t : T ⟶ B) (p q r : T ⟶ G0)
    (hp : p ≫ gh = t ≫ s) (hq : q ≫ gh = t ≫ s) (hr : r ≫ gh = t ≫ s),
    O.lhs l t p q r hp hq hr = O.rhs l t p q r hp hq hr

/-! The universal triple of points. -/

variable (gh s) in
noncomputable abbrev U : Scheme.{0} := pullback s (h3 gh)

variable (gh s) in
noncomputable abbrev u0 : U gh s ⟶ B := pullback.fst _ _
variable (gh s) in
noncomputable abbrev u1 : U gh s ⟶ G0 := pullback.snd _ _ ≫ pullback.fst _ _ ≫ pullback.fst _ _
variable (gh s) in
noncomputable abbrev u2 : U gh s ⟶ G0 := pullback.snd _ _ ≫ pullback.fst _ _ ≫ pullback.snd _ _
variable (gh s) in
noncomputable abbrev u3 : U gh s ⟶ G0 := pullback.snd _ _ ≫ pullback.snd _ _

omit O in
lemma hu1 : u1 gh s ≫ gh = u0 gh s ≫ s := by
  simp only [u1, u0, Category.assoc]
  rw [pullback.condition (f := s) (g := h3 gh)]
omit O in
lemma hu2 : u2 gh s ≫ gh = u0 gh s ≫ s := by
  simp only [u2, u0, Category.assoc]
  rw [← pullback.condition (f := gh) (g := gh), pullback.condition (f := s) (g := h3 gh)]
omit O in
lemma hu3 : u3 gh s ≫ gh = u0 gh s ≫ s := by
  simp only [u3, u0, Category.assoc]
  rw [← pullback.condition (f := h2 gh) (g := gh), pullback.condition (f := s) (g := h3 gh)]

omit O in
/-- The classifying map of a triple of points. -/
noncomputable def cl {T : Scheme.{0}} (t : T ⟶ B) (p q r : T ⟶ G0)
    (hp : p ≫ gh = t ≫ s) (hq : q ≫ gh = t ≫ s) (hr : r ≫ gh = t ≫ s) : T ⟶ U gh s :=
  pullback.lift t (pullback.lift (pullback.lift p q (hp.trans hq.symm)) r (by simp [hp, hr]))
    (by simp [hp])

lemma Ops.laws_of_univ (h : ∀ l, O.lhs l (u0 gh s) (u1 gh s) (u2 gh s) (u3 gh s) hu1 hu2 hu3 =
    O.rhs l (u0 gh s) (u1 gh s) (u2 gh s) (u3 gh s) hu1 hu2 hu3) : O.Laws := by
  intro l T t p q r hp hq hr
  have e := congrArg (cl t p q r hp hq hr ≫ ·) (h l)
  simp only [Ops.comp_lhs, Ops.comp_rhs] at e
  simpa [cl] using e

end Ops


section Grp

open MonoidalCategory CartesianMonoidalCategory MonObj

variable {S G0 B : Scheme.{0}} {gh : G0 ⟶ S} {s : B ⟶ S}

lemma Ops.pM_congr (O : Ops gh s) {T : Scheme.{0}} {t t' : T ⟶ B} {p p' q q' : T ⟶ G0}
    (ht : t = t') (hp' : p = p') (hq' : q = q') (hp : p ≫ gh = t ≫ s) (hq : q ≫ gh = t ≫ s)
    (hp2 : p' ≫ gh = t' ≫ s) (hq2 : q' ≫ gh = t' ≫ s) :
    O.pM t p q hp hq = O.pM t' p' q' hp2 hq2 := by
  subst ht hp' hq'; rfl

lemma Ops.pI_congr (O : Ops gh s) {T : Scheme.{0}} {t t' : T ⟶ B} {p p' : T ⟶ G0}
    (ht : t = t') (hp' : p = p') (hp : p ≫ gh = t ≫ s) (hp2 : p' ≫ gh = t' ≫ s) :
    O.pI t p hp = O.pI t' p' hp2 := by
  subst ht hp'; rfl

variable (O : Ops gh s) (hO : O.Laws)

/-- Points of `G0` over `T`, compatible with `s`. -/
def Pts (_hO : O.Laws) (T : Over B) : Type := {p : T.left ⟶ G0 // p ≫ gh = T.hom ≫ s}

noncomputable instance (T : Over B) : CommGroup (Pts O hO T) where
  mul p q := ⟨O.pM T.hom p.1 q.1 p.2 q.2, by simp⟩
  one := ⟨O.pE T.hom, by simp⟩
  inv p := ⟨O.pI T.hom p.1 p.2, by simp⟩
  mul_assoc p q r := Subtype.ext (hO 0 T.hom p.1 q.1 r.1 p.2 q.2 r.2)
  one_mul p := Subtype.ext (hO 1 T.hom p.1 p.1 p.1 p.2 p.2 p.2)
  mul_one p := Subtype.ext ((hO 2 T.hom p.1 _ p.1 p.2 (O.pE_gh _) p.2).trans
    (hO 1 T.hom p.1 p.1 p.1 p.2 p.2 p.2))
  inv_mul_cancel p := Subtype.ext (hO 3 T.hom p.1 p.1 p.1 p.2 p.2 p.2)
  mul_comm p q := Subtype.ext (hO 2 T.hom p.1 q.1 q.1 p.2 q.2 q.2)

lemma Pts.mul_val {T : Over B} (p q : Pts O hO T) : (p * q).1 = O.pM T.hom p.1 q.1 p.2 q.2 := rfl
lemma Pts.one_val {T : Over B} : (1 : Pts O hO T).1 = O.pE T.hom := rfl

/-- Pullback of points along `f : T' ⟶ T`. -/
noncomputable def Pts.map {T T' : Over B} (f : T' ⟶ T) : Pts O hO T →* Pts O hO T' where
  toFun p := ⟨f.left ≫ p.1, by rw [Category.assoc, p.2, Over.w_assoc]⟩
  map_one' := by
    apply Subtype.ext
    change f.left ≫ T.hom ≫ O.e = T'.hom ≫ O.e
    rw [Over.w_assoc]
  map_mul' p q := by
    apply Subtype.ext
    change f.left ≫ O.pM T.hom p.1 q.1 p.2 q.2 =
      O.pM T'.hom (f.left ≫ p.1) (f.left ≫ q.1) (by rw [Category.assoc, p.2, Over.w_assoc])
        (by rw [Category.assoc, q.2, Over.w_assoc])
    rw [O.comp_pM]
    exact O.pM_congr (Over.w f) rfl rfl _ _ _ _

/-- The presheaf of commutative groups of points. -/
noncomputable def PtsF : (Over B)ᵒᵖ ⥤ CommGrpCat.{0} where
  obj T := CommGrpCat.of (Pts O hO T.unop)
  map f := CommGrpCat.ofHom (Pts.map O hO f.unop)
  map_id T := by
    ext p; apply Subtype.ext
    change 𝟙 _ ≫ p.1 = p.1
    simp
  map_comp f g := by
    ext p; apply Subtype.ext
    change (g.unop ≫ f.unop).left ≫ p.1 = g.unop.left ≫ f.unop.left ≫ p.1
    simp

variable (s) in
/-- The model over `B`. -/
noncomputable abbrev Gov : Over B := Over.mk (pullback.fst s gh)

noncomputable def ptsRep : (PtsF O hO ⋙ forget _).RepresentableBy (Gov (gh := gh) s) where
  homEquiv {T} :=
    { toFun f := (⟨f.left ≫ pullback.snd _ _, by
          rw [Category.assoc, ← pullback.condition, ← Category.assoc]
          exact congrArg (· ≫ s) (Over.w f)⟩ : Pts O hO T)
      invFun p := Over.homMk (pullback.lift T.hom p.1 p.2.symm) (by simp)
      left_inv f := by
        ext1
        apply pullback.hom_ext
        · simpa using (Over.w f).symm
        · simp
      right_inv p := by
        apply Subtype.ext
        change pullback.lift T.hom p.1 p.2.symm ≫ pullback.snd _ _ = p.1
        simp }
  homEquiv_comp {T T'} f g := by
    apply Subtype.ext
    change (f ≫ g).left ≫ pullback.snd _ _ = f.left ≫ g.left ≫ pullback.snd _ _
    simp

/-- The commutative group object structure on the model. -/
noncomputable def grpObj : CommGrpObj (Gov (gh := gh) s) :=
  CommGrpObj.ofRepresentableBy _ (PtsF O hO) (ptsRep O hO)

lemma grpObj_mul {T : Over B} (X Y : T ⟶ Gov (gh := gh) s) :
    letI := grpObj O hO
    (lift X Y ≫ μ[Gov (gh := gh) s]).left ≫ pullback.snd _ _ =
      O.pM T.hom (X.left ≫ pullback.snd _ _) (Y.left ≫ pullback.snd _ _)
        ((ptsRep O hO).homEquiv X).2 ((ptsRep O hO).homEquiv Y).2 := by
  letI := grpObj O hO
  have h := (ptsRep O hO).homEquiv_comp (lift X Y) μ[Gov (gh := gh) s]
  have hμ : (ptsRep O hO).homEquiv μ[Gov (gh := gh) s] =
      (ptsRep O hO).homEquiv (fst _ _) * (ptsRep O hO).homEquiv (snd _ _) :=
    (ptsRep O hO).homEquiv.apply_symm_apply _
  have h3 : (ptsRep O hO).homEquiv (lift X Y ≫ μ[Gov (gh := gh) s]) =
      (ptsRep O hO).homEquiv X * (ptsRep O hO).homEquiv Y := by
    rw [h, hμ]
    refine ((Pts.map O hO (lift X Y)).map_mul _ _).trans ?_
    congr 1
    · exact ((ptsRep O hO).homEquiv_comp _ _).symm.trans (congrArg _ (lift_fst _ _))
    · exact ((ptsRep O hO).homEquiv_comp _ _).symm.trans (congrArg _ (lift_snd _ _))
  exact congrArg Subtype.val h3

lemma grpObj_one :
    letI := grpObj O hO
    η[Gov (gh := gh) s].left ≫ pullback.snd _ _ = O.e := by
  letI := grpObj O hO
  change (pullback.lift (𝟙 B) (𝟙 B ≫ O.e) _) ≫ pullback.snd _ _ = O.e
  simp

lemma grpObj_one_fst :
    letI := grpObj O hO
    η[Gov (gh := gh) s].left ≫ pullback.fst _ _ = 𝟙 B := by
  letI := grpObj O hO
  exact Over.w η[Gov (gh := gh) s]

end Grp


section Pull

variable {S G0 B B' : Scheme.{0}} {gh : G0 ⟶ S} {s : B ⟶ S} (O : Ops gh s)

/-- Base change of operations along `v : B' ⟶ B`. -/
noncomputable def Ops.pull (v : B' ⟶ B) (s' : B' ⟶ S) (hs : v ≫ s = s') : Ops gh s' where
  e := v ≫ O.e
  he := by rw [Category.assoc, O.he, hs]
  i := pullback.lift (pullback.fst _ _ ≫ v) (pullback.snd _ _)
    (by rw [Category.assoc, hs, pullback.condition]) ≫ O.i
  hi := by rw [Category.assoc, O.hi, ← Category.assoc, pullback.lift_fst, Category.assoc, hs]
  m := pullback.lift (pullback.fst _ _ ≫ v) (pullback.snd _ _)
    (by rw [Category.assoc, hs, pullback.condition]) ≫ O.m
  hm := by rw [Category.assoc, O.hm, ← Category.assoc, pullback.lift_fst, Category.assoc, hs]

variable (v : B' ⟶ B) (s' : B' ⟶ S) (hs : v ≫ s = s')

@[simp] lemma Ops.pull_pM {T : Scheme.{0}} (t : T ⟶ B') (p q : T ⟶ G0) (hp : p ≫ gh = t ≫ s')
    (hq : q ≫ gh = t ≫ s') :
    (O.pull v s' hs).pM t p q hp hq =
      O.pM (t ≫ v) p q (by rw [hp, ← hs, Category.assoc]) (by rw [hq, ← hs, Category.assoc]) := by
  simp only [Ops.pM, Ops.pull, ← Category.assoc]
  congr 1
  ext <;> simp

@[simp] lemma Ops.pull_pE {T : Scheme.{0}} (t : T ⟶ B') :
    (O.pull v s' hs).pE t = O.pE (t ≫ v) := by
  simp [Ops.pE, Ops.pull]

@[simp] lemma Ops.pull_pI {T : Scheme.{0}} (t : T ⟶ B') (p : T ⟶ G0)
    (hp : p ≫ gh = t ≫ s') :
    (O.pull v s' hs).pI t p hp = O.pI (t ≫ v) p (by rw [hp, ← hs, Category.assoc]) := by
  simp only [Ops.pI, Ops.pull, ← Category.assoc]
  congr 1
  ext <;> simp

lemma Ops.pull_lhs (l : Fin 4) {T : Scheme.{0}} (t : T ⟶ B') (p q r : T ⟶ G0)
    (hp : p ≫ gh = t ≫ s') (hq : q ≫ gh = t ≫ s') (hr : r ≫ gh = t ≫ s') :
    (O.pull v s' hs).lhs l t p q r hp hq hr = O.lhs l (t ≫ v) p q r
      (by rw [hp, ← hs, Category.assoc]) (by rw [hq, ← hs, Category.assoc])
      (by rw [hr, ← hs, Category.assoc]) := by
  fin_cases l <;> simp [Ops.lhs]

lemma Ops.pull_rhs (l : Fin 4) {T : Scheme.{0}} (t : T ⟶ B') (p q r : T ⟶ G0)
    (hp : p ≫ gh = t ≫ s') (hq : q ≫ gh = t ≫ s') (hr : r ≫ gh = t ≫ s') :
    (O.pull v s' hs).rhs l t p q r hp hq hr = O.rhs l (t ≫ v) p q r
      (by rw [hp, ← hs, Category.assoc]) (by rw [hq, ← hs, Category.assoc])
      (by rw [hr, ← hs, Category.assoc]) := by
  fin_cases l <;> simp [Ops.rhs]

lemma Ops.laws_pull (hO : O.Laws) : (O.pull v s' hs).Laws := by
  intro l T t p q r hp hq hr
  rw [Ops.pull_lhs, Ops.pull_rhs]
  exact hO _ _ _ _ _ _ _ _

end Pull

section KOps

open MonoidalCategory CartesianMonoidalCategory MonObj

variable {S G0 Bk : Scheme.{0}} {gh : G0 ⟶ S} {sK : Bk ⟶ S} (A : Grp (Over Bk))
  {j : A.X.left ⟶ G0} (hpb : IsPullback j A.X.hom gh sK)
include hpb

/-- Lift a point of `G0` over `Bk` to a point of `A`. -/
noncomputable def lft {T : Scheme.{0}} (t : T ⟶ Bk) (p : T ⟶ G0) (hp : p ≫ gh = t ≫ sK) :
    T ⟶ A.X.left := hpb.lift p t hp

@[simp] lemma lft_j {T : Scheme.{0}} (t : T ⟶ Bk) (p : T ⟶ G0) (hp : p ≫ gh = t ≫ sK) :
    lft A hpb t p hp ≫ j = p := hpb.lift_fst _ _ _

@[simp] lemma lft_hom {T : Scheme.{0}} (t : T ⟶ Bk) (p : T ⟶ G0) (hp : p ≫ gh = t ≫ sK) :
    lft A hpb t p hp ≫ A.X.hom = t := hpb.lift_snd _ _ _

@[simp] lemma lft_hom_assoc {T Z : Scheme.{0}} (t : T ⟶ Bk) (p : T ⟶ G0)
    (hp : p ≫ gh = t ≫ sK) (f : Bk ⟶ Z) :
    lft A hpb t p hp ≫ A.X.hom ≫ f = t ≫ f := by
  rw [← Category.assoc, lft_hom]

lemma lft_ext {T : Scheme.{0}} (f g : T ⟶ A.X.left) (h1 : f ≫ j = g ≫ j)
    (h2 : f ≫ A.X.hom = g ≫ A.X.hom) : f = g := hpb.hom_ext h1 h2

lemma comp_lft {T T' : Scheme.{0}} (f : T' ⟶ T) (t : T ⟶ Bk) (p : T ⟶ G0)
    (hp : p ≫ gh = t ≫ sK) :
    f ≫ lft A hpb t p hp = lft A hpb (f ≫ t) (f ≫ p) (by simp [hp]) :=
  lft_ext A hpb _ _ (by simp) (by simp)

lemma lft_congr {T : Scheme.{0}} {t t' : T ⟶ Bk} {p p' : T ⟶ G0} (ht : t = t') (hp' : p = p')
    (hp : p ≫ gh = t ≫ sK) (hp2 : p' ≫ gh = t' ≫ sK) :
    lft A hpb t p hp = lft A hpb t' p' hp2 := by
  subst ht hp'; rfl

/-- A point as a morphism of `Over Bk`. -/
noncomputable def Φ {T : Scheme.{0}} (t : T ⟶ Bk) (p : T ⟶ G0) (hp : p ≫ gh = t ≫ sK) :
    Over.mk t ⟶ A.X :=
  Over.homMk (lft A hpb t p hp) (lft_hom A hpb t p hp)

@[simp] lemma Φ_left {T : Scheme.{0}} (t : T ⟶ Bk) (p : T ⟶ G0) (hp : p ≫ gh = t ≫ sK) :
    (Φ A hpb t p hp).left = lft A hpb t p hp := rfl

lemma Φ_of {T : Scheme.{0}} (t : T ⟶ Bk) (P : Over.mk t ⟶ A.X) (hp : (P.left ≫ j) ≫ gh = t ≫ sK) :
    Φ A hpb t (P.left ≫ j) hp = P := by
  ext1
  exact lft_ext A hpb _ _ (by simp) (by simp)

/-- The operations over `Bk` given by the group structure of `A`. -/
noncomputable def opsK : Ops gh sK where
  e := η[A.X].left ≫ j
  he := by
    simp only [Category.assoc, hpb.w]
    rw [← Category.assoc, Over.w η[A.X]]
    simp
  i := lft A hpb (pullback.fst _ _) (pullback.snd _ _) pullback.condition.symm ≫ ι[A.X].left ≫ j
  hi := by
    simp only [Category.assoc, hpb.w]
    rw [← Category.assoc ι[A.X].left, Over.w ι[A.X], lft_hom_assoc]
  m := pullback.lift
      (lft A hpb (pullback.fst sK (h2 gh)) (pullback.snd _ _ ≫ pullback.fst _ _)
        (by rw [pullback.condition (f := sK)]; simp))
      (lft A hpb (pullback.fst sK (h2 gh)) (pullback.snd _ _ ≫ pullback.snd _ _)
        (by rw [Category.assoc, ← pullback.condition (f := gh), pullback.condition (f := sK)]))
      (by simp) ≫ μ[A.X].left ≫ j
  hm := by
    simp only [Category.assoc, hpb.w]
    rw [← Category.assoc μ[A.X].left, Over.w μ[A.X]]
    simp only [Over.tensorObj_hom, Category.assoc, pullback.lift_fst_assoc, lft_hom_assoc]

variable [IsCommMonObj A.X]

lemma opsK_pM {T : Scheme.{0}} (t : T ⟶ Bk) (p q : T ⟶ G0) (hp : p ≫ gh = t ≫ sK)
    (hq : q ≫ gh = t ≫ sK) :
    (opsK A hpb).pM t p q hp hq = (Φ A hpb t p hp * Φ A hpb t q hq).left ≫ j := by
  rw [Hom.mul_def]
  simp only [Ops.pM, opsK, Over.comp_left, Over.lift_left, Φ_left, ← Category.assoc]
  congr 2
  ext
  · simp only [Category.assoc, pullback.lift_fst]
    rw [comp_lft]
    exact lft_congr A hpb (by simp) (by simp) _ _
  · simp only [Category.assoc, pullback.lift_snd]
    rw [comp_lft]
    exact lft_congr A hpb (by simp) (by simp) _ _

lemma opsK_pE {T : Scheme.{0}} (t : T ⟶ Bk) :
    (opsK A hpb).pE t = (1 : Over.mk t ⟶ A.X).left ≫ j := by
  rw [Hom.one_def]
  simp [Ops.pE, opsK]

lemma opsK_pI {T : Scheme.{0}} (t : T ⟶ Bk) (p : T ⟶ G0) (hp : p ≫ gh = t ≫ sK) :
    (opsK A hpb).pI t p hp = (Φ A hpb t p hp)⁻¹.left ≫ j := by
  rw [Hom.inv_def]
  simp only [Ops.pI, opsK, Over.comp_left, Φ_left, ← Category.assoc]
  congr 2
  rw [comp_lft]
  exact lft_congr A hpb (by simp) (by simp) _ _

lemma opsK_laws : (opsK A hpb).Laws := by
  intro l T t p q r hp hq hr
  fin_cases l
  · simp only [Ops.lhs, Ops.rhs, opsK_pM, Φ_of, Semigroup.mul_assoc]
  · simp only [Ops.lhs, Ops.rhs, opsK_pM, opsK_pE, Φ_of, MulOneClass.one_mul, Φ_left, lft_j]
  · simp only [Ops.lhs, Ops.rhs, opsK_pM, CommMagma.mul_comm]
  · simp only [Ops.lhs, Ops.rhs, opsK_pM, opsK_pI, opsK_pE, Φ_of, Group.inv_mul_cancel]

end KOps

section More

variable {S G0 B B' B'' : Scheme.{0}} {gh : G0 ⟶ S} {s : B ⟶ S}

lemma Ops.ext' {O1 O2 : Ops gh s} (he : O1.e = O2.e) (hi : O1.i = O2.i) (hm : O1.m = O2.m) :
    O1 = O2 := by
  cases O1; cases O2; cases he; cases hi; cases hm; rfl

lemma Ops.pull_congr (O : Ops gh s) {v v' : B' ⟶ B} (hv : v = v') (s' : B' ⟶ S) (hs : v ≫ s = s')
    (hs' : v' ≫ s = s') : O.pull v s' hs = O.pull v' s' hs' := by
  subst hv; rfl

lemma Ops.pull_pull (O : Ops gh s) (v1 : B' ⟶ B) (s1 : B' ⟶ S) (h1 : v1 ≫ s = s1)
    (v2 : B'' ⟶ B') (s2 : B'' ⟶ S) (h2' : v2 ≫ s1 = s2) :
    (O.pull v1 s1 h1).pull v2 s2 h2' = O.pull (v2 ≫ v1) s2 (by rw [Category.assoc, h1, h2']) := by
  apply Ops.ext'
  · simp [Ops.pull]
  · simp only [Ops.pull, ← Category.assoc]
    congr 1
    ext <;> simp
  · simp only [Ops.pull, ← Category.assoc]
    congr 1
    ext <;> simp

/-- A single group law. -/
def Ops.LawsAt (O : Ops gh s) (l : Fin 4) : Prop :=
  ∀ (T : Scheme.{0}) (t : T ⟶ B) (p q r : T ⟶ G0)
    (hp : p ≫ gh = t ≫ s) (hq : q ≫ gh = t ≫ s) (hr : r ≫ gh = t ≫ s),
    O.lhs l t p q r hp hq hr = O.rhs l t p q r hp hq hr

lemma Ops.laws_iff (O : Ops gh s) : O.Laws ↔ ∀ l, O.LawsAt l := by
  constructor
  · intro h l T t p q r hp hq hr
    exact h l t p q r hp hq hr
  · intro h l T t p q r hp hq hr
    exact h l T t p q r hp hq hr

lemma Ops.lawsAt_pull (O : Ops gh s) (l : Fin 4) (hO : O.LawsAt l) (v : B' ⟶ B) (s' : B' ⟶ S)
    (hs : v ≫ s = s') : (O.pull v s' hs).LawsAt l := by
  intro T t p q r hp hq hr
  rw [Ops.pull_lhs, Ops.pull_rhs]
  exact hO _ _ _ _ _ _ _ _

lemma Ops.lawsAt_of_univ (O : Ops gh s) (l : Fin 4)
    (h : O.lhs l (u0 gh s) (u1 gh s) (u2 gh s) (u3 gh s) hu1 hu2 hu3 =
      O.rhs l (u0 gh s) (u1 gh s) (u2 gh s) (u3 gh s) hu1 hu2 hu3) : O.LawsAt l := by
  intro T t p q r hp hq hr
  have e := congrArg (cl t p q r hp hq hr ≫ ·) h
  simp only [Ops.comp_lhs, Ops.comp_rhs] at e
  simpa [cl] using e

lemma Ops.lhs_gh (O : Ops gh s) (l : Fin 4) {T : Scheme.{0}} (t : T ⟶ B) (p q r : T ⟶ G0)
    (hp : p ≫ gh = t ≫ s) (hq : q ≫ gh = t ≫ s) (hr : r ≫ gh = t ≫ s) :
    O.lhs l t p q r hp hq hr ≫ gh = t ≫ s := by
  fin_cases l <;> simp [Ops.lhs]

lemma Ops.rhs_gh (O : Ops gh s) (l : Fin 4) {T : Scheme.{0}} (t : T ⟶ B) (p q r : T ⟶ G0)
    (hp : p ≫ gh = t ≫ s) (hq : q ≫ gh = t ≫ s) (hr : r ≫ gh = t ≫ s) :
    O.rhs l t p q r hp hq hr ≫ gh = t ≫ s := by
  fin_cases l <;> simp [Ops.rhs, hp]

lemma Ops.lhs_congr (O : Ops gh s) (l : Fin 4) {T : Scheme.{0}} {t t' : T ⟶ B}
    {p p' q q' r r' : T ⟶ G0} (ht : t = t') (e1 : p = p') (e2 : q = q') (e3 : r = r')
    (hp : p ≫ gh = t ≫ s) (hq : q ≫ gh = t ≫ s) (hr : r ≫ gh = t ≫ s)
    (hp' : p' ≫ gh = t' ≫ s) (hq' : q' ≫ gh = t' ≫ s) (hr' : r' ≫ gh = t' ≫ s) :
    O.lhs l t p q r hp hq hr = O.lhs l t' p' q' r' hp' hq' hr' := by
  subst ht e1 e2 e3; rfl

lemma Ops.rhs_congr (O : Ops gh s) (l : Fin 4) {T : Scheme.{0}} {t t' : T ⟶ B}
    {p p' q q' r r' : T ⟶ G0} (ht : t = t') (e1 : p = p') (e2 : q = q') (e3 : r = r')
    (hp : p ≫ gh = t ≫ s) (hq : q ≫ gh = t ≫ s) (hr : r ≫ gh = t ≫ s)
    (hp' : p' ≫ gh = t' ≫ s) (hq' : q' ≫ gh = t' ≫ s) (hr' : r' ≫ gh = t' ≫ s) :
    O.rhs l t p q r hp hq hr = O.rhs l t' p' q' r' hp' hq' hr' := by
  subst ht e1 e2 e3; rfl

end More


variable {K : Type} [Field K] [NumberField K]


/-- Nonzero algebraic integers, preordered by divisibility. -/
structure NZ (K : Type) [Field K] [NumberField K] where
  b : NumberField.RingOfIntegers K
  hb : b ≠ 0

instance : Preorder (NZ K) where
  le x y := x.b ∣ y.b
  le_refl x := dvd_refl _
  le_trans _ _ _ h1 h2 := dvd_trans h1 h2

instance : IsDirectedOrder (NZ K) where
  directed x y := ⟨⟨x.b * y.b, mul_ne_zero x.hb y.hb⟩, dvd_mul_right _ _, dvd_mul_left _ _⟩

instance : Nonempty (NZ K) := ⟨⟨1, one_ne_zero⟩⟩

variable (a : NumberField.RingOfIntegers K)

abbrev Rg (x : NZ K) := Localization.Away (a * x.b)

lemma unit_of_le {x y : NZ K} (h : x ≤ y) :
    IsUnit (algebraMap (NumberField.RingOfIntegers K) (Rg a y) (a * x.b)) :=
  IsLocalization.Away.isUnit_of_dvd (a * y.b) (mul_dvd_mul_left a h)

noncomputable def tr {x y : NZ K} (h : x ≤ y) : Rg a x →+* Rg a y :=
  IsLocalization.Away.lift (a * x.b) (unit_of_le a h)

@[simp] lemma tr_alg {x y : NZ K} (h : x ≤ y) (z) :
    tr a h (algebraMap (NumberField.RingOfIntegers K) _ z) = algebraMap (NumberField.RingOfIntegers K) _ z :=
  IsLocalization.Away.lift_eq _ _ _

lemma ext_R {x : NZ K} {P : Type} [CommRing P] (f g : Rg a x →+* P)
    (h : ∀ z, f (algebraMap (NumberField.RingOfIntegers K) _ z) = g (algebraMap (NumberField.RingOfIntegers K) _ z)) : f = g :=
  IsLocalization.ringHom_ext (Submonoid.powers (a * x.b)) (RingHom.ext h)

lemma ext_Ra {P : Type} [CommRing P] (f g : Localization.Away a →+* P)
    (h : ∀ z, f (algebraMap (NumberField.RingOfIntegers K) _ z) = g (algebraMap (NumberField.RingOfIntegers K) _ z)) : f = g :=
  IsLocalization.ringHom_ext (Submonoid.powers a) (RingHom.ext h)

variable {a}

lemma unitK (ha : a ≠ 0) (x : NZ K) :
    IsUnit (algebraMap (NumberField.RingOfIntegers K) K (a * x.b)) := by
  refine IsUnit.mk0 _ ?_
  rw [Ne, ← map_zero (algebraMap (NumberField.RingOfIntegers K) K)]
  exact fun h => mul_ne_zero ha x.hb (FaithfulSMul.algebraMap_injective _ _ h)

variable (ha : a ≠ 0)
include ha

noncomputable def toK (x : NZ K) : Rg a x →+* K := IsLocalization.Away.lift (a * x.b) (unitK ha x)

@[simp] lemma toK_alg (x : NZ K) (z) : toK ha x (algebraMap (NumberField.RingOfIntegers K) _ z) = algebraMap (NumberField.RingOfIntegers K) K z :=
  IsLocalization.Away.lift_eq _ _ _

lemma toK_tr {x y : NZ K} (h : x ≤ y) : (toK ha y).comp (tr a h) = toK ha x :=
  ext_R a _ _ (fun z => by simp)

lemma toK_injective (x : NZ K) : Function.Injective (toK ha x) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨n, c, hc⟩ := IsLocalization.Away.surj (a * x.b) z
  have h1 := congrArg (toK ha x) hc
  rw [map_mul, hz, zero_mul, toK_alg] at h1
  have hc0 : c = 0 := FaithfulSMul.algebraMap_injective _ K (by rw [h1.symm, map_zero])
  rw [hc0, map_zero] at hc
  exact (IsUnit.mul_left_eq_zero (IsLocalization.Away.algebraMap_pow_isUnit (a * x.b) n)).mp hc

lemma toK_surj (z : K) : ∃ (x : NZ K) (e : Rg a x), toK ha x e = z := by
  obtain ⟨y, w, hw, rfl⟩ := IsFractionRing.div_surjective (NumberField.RingOfIntegers K) z
  have hw0 : w ≠ 0 := nonZeroDivisors.ne_zero hw
  refine ⟨⟨w, hw0⟩, algebraMap (NumberField.RingOfIntegers K) (Rg a ⟨w, hw0⟩) (y * a) * IsLocalization.Away.invSelf (a * w), ?_⟩
  have h1 := congrArg (toK ha ⟨w, hw0⟩) (IsLocalization.Away.mul_invSelf (S := Rg a ⟨w, hw0⟩) (a * w))
  rw [map_mul, map_one, toK_alg] at h1
  rw [map_mul, toK_alg]
  have hu := unitK ha ⟨w, hw0⟩
  have hw' : algebraMap (NumberField.RingOfIntegers K) K w ≠ 0 := by
    intro h; apply hu.ne_zero; simp [h]
  have ha' : algebraMap (NumberField.RingOfIntegers K) K a ≠ 0 := by
    intro h; apply hu.ne_zero; simp [h]
  simp only [map_mul] at h1 ⊢
  field_simp
  linear_combination (algebraMap (NumberField.RingOfIntegers K) K y) * h1

omit ha in
variable (a) in
/-- The ring diagram. -/
noncomputable def Fd : NZ K ⥤ CommRingCat.{0} where
  obj x := .of (Rg a x)
  map h := CommRingCat.ofHom (tr a (leOfHom h))
  map_id x := by ext1; exact ext_R a _ _ (fun z => by simp)
  map_comp f g := by ext1; exact ext_R a _ _ (fun z => by simp)

noncomputable def cK : Cocone (Fd a) where
  pt := .of K
  ι := { app x := CommRingCat.ofHom (toK ha x)
         naturality _ _ h := by
           ext1; dsimp [Fd]; rw [← toK_tr ha (leOfHom h)]; rfl }

noncomputable def hcK : IsColimit (cK ha) := by
  haveI : PreservesColimitsOfShape (NZ K) (forget CommRingCat.{0}) :=
    PreservesFilteredColimitsOfSize.preserves_filtered_colimits _
  haveI : ReflectsColimitsOfShape (NZ K) (forget CommRingCat.{0}) :=
    reflectsColimitsOfShape_of_reflectsIsomorphisms
  refine isColimitOfReflects (forget _) (Types.FilteredColimit.isColimitOf' _ _ ?_ ?_)
  · intro z
    obtain ⟨x, e, he⟩ := toK_surj ha z
    exact ⟨x, e, he.symm⟩
  · intro i u v huv
    exact ⟨i, 𝟙 i, by
      have : u = v := toK_injective ha i huv
      rw [this]⟩


omit ha in
variable (a) in
noncomputable abbrev SS : Scheme := Spec (.of (Localization.Away a))

omit ha in
variable (a) in
noncomputable def sx (x : NZ K) : Spec (.of (Rg a x)) ⟶ SS a :=
  Spec.map (CommRingCat.ofHom (IsLocalization.Away.awayToAwayRight a x.b))

omit ha in
@[simp] lemma tr_refl {x : NZ K} (h : x ≤ x) : tr a h = RingHom.id _ :=
  ext_R a _ _ (fun z => by simp)

omit ha in
@[simp] lemma tr_trans {x y z : NZ K} (h1 : x ≤ y) (h2 : y ≤ z) (h3 : x ≤ z) :
    (tr a h2).comp (tr a h1) = tr a h3 :=
  ext_R a _ _ (fun z => by simp)

omit ha in
lemma tr_comp_away {x y : NZ K} (h : x ≤ y) :
    (tr a h).comp (IsLocalization.Away.awayToAwayRight a x.b) =
      IsLocalization.Away.awayToAwayRight (S := Localization.Away a) a y.b :=
  ext_Ra a _ _ (fun z => by simp [IsLocalization.Away.awayToAwayRight_eq])

omit ha in
lemma sx_comp {x y : NZ K} (h : x ≤ y) :
    Spec.map (CommRingCat.ofHom (tr a h)) ≫ sx a x = sx a y := by
  rw [sx, sx, ← Spec.map_comp, ← CommRingCat.ofHom_comp, tr_comp_away]

lemma toK_comp_away (κ : Localization.Away a →+* K)
    (hι : ∀ z, κ (algebraMap (NumberField.RingOfIntegers K) (Localization.Away a) z) = (z : K)) (x : NZ K) :
    (toK ha x).comp (IsLocalization.Away.awayToAwayRight a x.b) = κ :=
  ext_Ra a _ _ (fun z => by simp [IsLocalization.Away.awayToAwayRight_eq, hι])

lemma toK_sx (κ : Localization.Away a →+* K)
    (hι : ∀ z, κ (algebraMap (NumberField.RingOfIntegers K) (Localization.Away a) z) = (z : K)) (x : NZ K) :
    Spec.map (CommRingCat.ofHom (toK ha x)) ≫ sx a x = Spec.map (CommRingCat.ofHom κ) := by
  rw [sx, ← Spec.map_comp, ← CommRingCat.ofHom_comp, toK_comp_away ha κ hι]

omit ha in
variable (a) in
/-- The diagram of `Spec R[1/(a b)]` over `Spec R[1/a]`. -/
noncomputable def E : (NZ K)ᵒᵖ ⥤ Over (SS a) where
  obj x := Over.mk (sx a x.unop)
  map h := Over.homMk (Spec.map (CommRingCat.ofHom (tr a (leOfHom h.unop)))) (sx_comp _)
  map_id x := by
    ext1
    simp only [Over.homMk_left, Over.id_left, tr_refl, CommRingCat.ofHom_id, Spec.map_id]
    rfl
  map_comp f g := by
    ext1
    simp only [Over.homMk_left, Over.comp_left, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun φ => Spec.map (CommRingCat.ofHom φ)) (tr_trans _ _ _).symm

noncomputable def EK (κ : Localization.Away a →+* K)
    (hι : ∀ z, κ (algebraMap (NumberField.RingOfIntegers K) (Localization.Away a) z) = (z : K)) : Cone (E a) where
  pt := Over.mk (Spec.map (CommRingCat.ofHom κ))
  π := { app x := Over.homMk (Spec.map (CommRingCat.ofHom (toK ha x.unop))) (toK_sx ha κ hι _)
         naturality x y h := by
           ext1
           simp only [E, Functor.const_obj_obj, Functor.const_obj_map, Over.comp_left,
             Over.homMk_left, Category.id_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, toK_tr] }


noncomputable def hEK (κ : Localization.Away a →+* K)
    (hι : ∀ z, κ (algebraMap (NumberField.RingOfIntegers K) (Localization.Away a) z) = (z : K)) : IsLimit (EK ha κ hι) := by
  haveI : IsConnected (NZ K)ᵒᵖ := IsCofiltered.isConnected _
  have h0 : IsLimit (Scheme.Spec.mapCone (cK ha).op) := isLimitOfPreserves Scheme.Spec (hcK ha).op
  haveI : ReflectsLimit (E a) (Over.forget (SS a)) := inferInstance
  refine isLimitOfReflects (Over.forget (SS a)) ?_
  refine (IsLimit.equivOfNatIsoOfIso (NatIso.ofComponents (fun _ => Iso.refl _) ?_) _ _
    (Cone.ext (Iso.refl _) ?_)) h0
  · intro x y h; simp [E, Fd]
  · intro x; simp [EK, cK]


section Desc

variable (κ : Localization.Away a →+* K)
    (hι : ∀ z, κ (algebraMap (NumberField.RingOfIntegers K) (Localization.Away a) z) = (z : K))
variable {X : Scheme.{0}} (hX : X ⟶ SS a)

omit ha in
variable (a) in
noncomputable def DX : (NZ K)ᵒᵖ ⥤ Scheme.{0} := E a ⋙ Over.pullback hX ⋙ Over.forget X

noncomputable def hDX :
    IsLimit ((Over.pullback hX ⋙ Over.forget X).mapCone (EK ha κ hι)) :=
  haveI : IsConnected (NZ K)ᵒᵖ := IsCofiltered.isConnected _
  isLimitOfPreserves _ (hEK ha κ hι)

omit ha in
variable (a) in
noncomputable def tX : DX a hX ⟶ (Functor.const _).obj (SS a) where
  app x := pullback.snd _ _ ≫ hX
  naturality x y f := by simp [DX]

/-- The canonical map from the generic fibre. -/
noncomputable def πX (x : NZ K) :
    pullback (Spec.map (CommRingCat.ofHom κ)) hX ⟶ pullback (sx a x) hX :=
  pullback.lift (pullback.fst _ _ ≫ Spec.map (CommRingCat.ofHom (toK ha x))) (pullback.snd _ _)
    (by rw [Category.assoc, toK_sx ha κ hι, pullback.condition])

omit ha in
variable (a) in
/-- Transition maps. -/
noncomputable def trX {x y : NZ K} (h : x ≤ y) :
    pullback (sx a y) hX ⟶ pullback (sx a x) hX :=
  pullback.lift (pullback.fst _ _ ≫ Spec.map (CommRingCat.ofHom (tr a h))) (pullback.snd _ _)
    (by rw [Category.assoc, sx_comp, pullback.condition])

lemma cone_π (x : NZ K) :
    ((Over.pullback hX ⋙ Over.forget X).mapCone (EK ha κ hι)).π.app (Opposite.op x) =
      πX ha κ hι hX x := rfl

omit ha in
lemma DX_map {x y : NZ K} (h : x ≤ y) :
    (DX a hX).map (homOfLE h).op = trX a hX h := rfl

omit ha in
lemma trX_snd {x y : NZ K} (h : x ≤ y) : trX a hX h ≫ pullback.snd _ _ = pullback.snd _ _ := by
  simp [trX]

omit ha in
variable (a) in
lemma DX_inst [QuasiCompact hX] [QuasiSeparated hX] :
    (∀ i, CompactSpace ((DX a hX).obj i)) ∧ (∀ i, QuasiSeparatedSpace ((DX a hX).obj i)) ∧
      (∀ {i j} (f : i ⟶ j), IsAffineHom ((DX a hX).map f)) := by
  refine ⟨fun i => ?_, fun i => ?_, fun {i j} f => ?_⟩
  · show CompactSpace ↥(pullback (sx a i.unop) hX : Scheme)
    have : QuasiCompact (pullback.fst (sx a i.unop) hX) :=
      MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @QuasiCompact)
        (IsPullback.of_hasPullback _ _).flip ‹_›
    exact QuasiCompact.compactSpace_of_compactSpace (pullback.fst (sx a i.unop) hX)
  · show QuasiSeparatedSpace ↥(pullback (sx a i.unop) hX : Scheme)
    have : QuasiSeparated (pullback.fst (sx a i.unop) hX) :=
      MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @QuasiSeparated)
        (IsPullback.of_hasPullback _ _).flip ‹_›
    exact quasiSeparatedSpace_of_quasiSeparated (pullback.fst (sx a i.unop) hX)
  · have e : (DX a hX).map f = trX a hX (leOfHom f.unop) := rfl
    have : IsAffineHom (trX a hX (leOfHom f.unop) ≫ pullback.snd (sx a j.unop) hX) := by
      rw [trX_snd]
      exact MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsAffineHom)
        (IsPullback.of_hasPullback _ _) inferInstance
    have : IsAffineHom (pullback.snd (sx a j.unop) hX) :=
      MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsAffineHom)
        (IsPullback.of_hasPullback _ _) inferInstance
    rw [e]
    exact IsAffineHom.of_comp (trX a hX (leOfHom f.unop)) (pullback.snd (sx a j.unop) hX)

variable {G0 : Scheme.{0}} (gh : G0 ⟶ SS a)

theorem desc_exists [QuasiCompact hX] [QuasiSeparated hX] [LocallyOfFiniteType gh]
    (φ : pullback (Spec.map (CommRingCat.ofHom κ)) hX ⟶ G0)
    (hφ : φ ≫ gh = pullback.snd _ _ ≫ hX) :
    ∃ (x : NZ K) (g : pullback (sx a x) hX ⟶ G0),
      πX ha κ hι hX x ≫ g = φ ∧ g ≫ gh = pullback.snd _ _ ≫ hX := by
  obtain ⟨h1, h2, h3⟩ := DX_inst a hX
  have : LocallyOfFinitePresentation gh :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  obtain ⟨i, g, hg1, hg2⟩ := Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation
    (DX a hX) (tX a hX) gh _ (hDX ha κ hι hX) φ (by
      ext x
      simp only [tX, NatTrans.comp_app, Functor.const_obj_obj, Functor.const_map_app]
      exact (pullback.lift_snd_assoc _ _ _ _).trans hφ.symm)
  exact ⟨i.unop, g, hg1, hg2⟩

theorem desc_unique [QuasiCompact hX] [QuasiSeparated hX] [LocallyOfFiniteType gh]
    {x : NZ K} (g1 g2 : pullback (sx a x) hX ⟶ G0)
    (h1 : g1 ≫ gh = pullback.snd _ _ ≫ hX) (h2 : g2 ≫ gh = pullback.snd _ _ ≫ hX)
    (h : πX ha κ hι hX x ≫ g1 = πX ha κ hι hX x ≫ g2) :
    ∃ (y : NZ K) (hxy : x ≤ y), trX a hX hxy ≫ g1 = trX a hX hxy ≫ g2 := by
  obtain ⟨i1, i2, i3⟩ := DX_inst a hX
  obtain ⟨k, hk, e⟩ := Scheme.exists_hom_comp_eq_comp_of_locallyOfFiniteType
    (DX a hX) (tX a hX) gh _ (hDX ha κ hι hX) (i := Opposite.op x) g1 g2 h1.symm h2.symm h
  exact ⟨k.unop, leOfHom hk.unop, e⟩

end Desc


section Main

open MonoidalCategory CartesianMonoidalCategory MonObj

variable (κ : Localization.Away a →+* K)
    (hι : ∀ z, κ (algebraMap (NumberField.RingOfIntegers K) (Localization.Away a) z) = (z : K))
variable {G0 : Scheme.{0}} (gh : G0 ⟶ SS a)

lemma toK_tr_spec {x y : NZ K} (h : x ≤ y) :
    Spec.map (CommRingCat.ofHom (toK ha y)) ≫ Spec.map (CommRingCat.ofHom (tr a h)) =
      Spec.map (CommRingCat.ofHom (toK ha x)) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, toK_tr]

omit ha in
lemma tr_tr_spec {x y z : NZ K} (h1 : x ≤ y) (h2 : y ≤ z) (h3 : x ≤ z) :
    Spec.map (CommRingCat.ofHom (tr a h2)) ≫ Spec.map (CommRingCat.ofHom (tr a h1)) =
      Spec.map (CommRingCat.ofHom (tr a h3)) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, tr_trans]

lemma πX_trX {X : Scheme.{0}} (hX : X ⟶ SS a) {x y : NZ K} (h : x ≤ y) :
    πX ha κ hι hX y ≫ trX a hX h = πX ha κ hι hX x := by
  apply pullback.hom_ext
  · simp only [πX, trX, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
    rw [toK_tr_spec]
  · simp [πX, trX]

lemma piece {X : Scheme.{0}} (hX : X ⟶ SS a) [QuasiCompact hX] [QuasiSeparated hX]
    [LocallyOfFiniteType gh]
    (φ : pullback (Spec.map (CommRingCat.ofHom κ)) hX ⟶ G0)
    (hφ : φ ≫ gh = pullback.snd _ _ ≫ hX) :
    ∃ x : NZ K, ∀ y, x ≤ y → ∃ g : pullback (sx a y) hX ⟶ G0,
      πX ha κ hι hX y ≫ g = φ ∧ g ≫ gh = pullback.snd _ _ ≫ hX := by
  obtain ⟨x, g, h1, h2⟩ := desc_exists ha κ hι hX gh φ hφ
  refine ⟨x, fun y hxy => ⟨trX a hX hxy ≫ g, ?_, ?_⟩⟩
  · rw [← Category.assoc, πX_trX, h1]
  · rw [Category.assoc, h2, ← Category.assoc, trX_snd]

omit ha in
variable (a) in
/-- Operations at level `y` from the three descended maps. -/
noncomputable def mkOps (y : NZ K) (ge : pullback (sx a y) (𝟙 (SS a)) ⟶ G0)
    (hge : ge ≫ gh = pullback.snd _ _ ≫ 𝟙 _) (gi : pullback (sx a y) gh ⟶ G0)
    (hgi : gi ≫ gh = pullback.snd _ _ ≫ gh) (gm : pullback (sx a y) (h2 gh) ⟶ G0)
    (hgm : gm ≫ gh = pullback.snd _ _ ≫ h2 gh) : Ops gh (sx a y) where
  e := pullback.lift (𝟙 _) (sx a y) (by simp) ≫ ge
  he := by rw [Category.assoc, hge]; simp
  i := gi
  hi := by rw [hgi, pullback.condition]
  m := gm
  hm := by rw [hgm, pullback.condition]

variable {gh}
variable {A : Grp (Over (Spec (.of K)))} {j : A.X.left ⟶ G0}
    (hpb : IsPullback j A.X.hom gh (Spec.map (CommRingCat.ofHom κ)))

/-- `O` is a model of the generic operations. -/
def Good (x : NZ K) (O : Ops gh (sx a x)) : Prop :=
  O.pull (Spec.map (CommRingCat.ofHom (toK ha x))) (Spec.map (CommRingCat.ofHom κ))
    (toK_sx ha κ hι x) = opsK A hpb

lemma good_pull {x y : NZ K} (h : x ≤ y) (O : Ops gh (sx a x)) (hO : Good ha κ hι hpb x O) :
    Good ha κ hι hpb y (O.pull (Spec.map (CommRingCat.ofHom (tr a h))) (sx a y) (sx_comp h)) := by
  unfold Good at *
  rw [Ops.pull_pull, ← hO]
  exact Ops.pull_congr _ (toK_tr_spec ha h) _ _ _


omit ha in
lemma exists_upper (f : Fin 4 → NZ K) : ∃ z : NZ K, ∀ l, f l ≤ z :=
  ⟨⟨∏ l, (f l).b, Finset.prod_ne_zero_iff.mpr (fun l _ => (f l).hb)⟩,
    fun l => Finset.dvd_prod_of_mem (fun l => (f l).b) (Finset.mem_univ l)⟩

omit ha in
lemma exists_upper3 (x1 x2 x3 : NZ K) : ∃ z : NZ K, x1 ≤ z ∧ x2 ≤ z ∧ x3 ≤ z := by
  obtain ⟨z, hz⟩ := exists_upper (![x1, x2, x3, x3] : Fin 4 → NZ K)
  exact ⟨z, hz 0, hz 1, hz 2⟩

omit ha in
lemma inst_h2 [QuasiCompact gh] [IsSeparated gh] :
    QuasiCompact (h2 gh) ∧ QuasiSeparated (h2 gh) := by
  have : QuasiCompact (pullback.fst gh gh) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @QuasiCompact)
      (IsPullback.of_hasPullback _ _).flip ‹_›
  have : QuasiSeparated (pullback.fst gh gh) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @QuasiSeparated)
      (IsPullback.of_hasPullback _ _).flip inferInstance
  exact ⟨inferInstance, inferInstance⟩

omit ha in
lemma inst_h3 [QuasiCompact gh] [IsSeparated gh] :
    QuasiCompact (h3 gh) ∧ QuasiSeparated (h3 gh) := by
  obtain ⟨i1, i2⟩ := inst_h2 (gh := gh)
  have : QuasiCompact (pullback.fst (h2 gh) gh) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @QuasiCompact)
      (IsPullback.of_hasPullback _ _).flip ‹_›
  have : QuasiSeparated (pullback.fst (h2 gh) gh) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @QuasiSeparated)
      (IsPullback.of_hasPullback _ _).flip inferInstance
  exact ⟨inferInstance, inferInstance⟩

lemma exists_good [LocallyOfFiniteType gh] [QuasiCompact gh] [IsSeparated gh] :
    ∃ (y : NZ K) (O : Ops gh (sx a y)), Good ha κ hι hpb y O := by
  obtain ⟨i1, i2⟩ := inst_h2 (gh := gh)
  set OK := opsK A hpb
  obtain ⟨xe, he⟩ := piece ha κ hι gh (𝟙 (SS a)) (pullback.fst _ _ ≫ OK.e)
    (by rw [Category.assoc, OK.he, pullback.condition])
  obtain ⟨xi, hi⟩ := piece ha κ hι gh gh OK.i (OK.hi.trans pullback.condition)
  obtain ⟨xm, hm⟩ := piece ha κ hι gh (h2 gh) OK.m (OK.hm.trans pullback.condition)
  obtain ⟨y, hey, hiy, hmy⟩ := exists_upper3 xe xi xm
  obtain ⟨ge, ge1, ge2⟩ := he y hey
  obtain ⟨gi, gi1, gi2⟩ := hi y hiy
  obtain ⟨gm, gm1, gm2⟩ := hm y hmy
  refine ⟨y, mkOps a gh y ge ge2 gi gi2 gm gm2, ?_⟩
  apply Ops.ext'
  · change Spec.map (CommRingCat.ofHom (toK ha y)) ≫ pullback.lift (𝟙 _) (sx a y) _ ≫ ge = OK.e
    have : Spec.map (CommRingCat.ofHom (toK ha y)) ≫ pullback.lift (𝟙 _) (sx a y) (by simp) =
        pullback.lift (𝟙 _) (Spec.map (CommRingCat.ofHom κ)) (by simp) ≫
          πX ha κ hι (𝟙 (SS a)) y := by
      apply pullback.hom_ext <;> simp [πX, toK_sx ha κ hι]
    rw [← Category.assoc, this, Category.assoc, ge1]
    simp
  · exact gi1
  · exact gm1

lemma lawsAt_desc [LocallyOfFiniteType gh] [QuasiCompact gh] [IsSeparated gh] [IsCommMonObj A.X]
    {x : NZ K} (O : Ops gh (sx a x)) (hO : Good ha κ hι hpb x O) (l : Fin 4) :
    ∃ (y : NZ K) (h : x ≤ y),
      (O.pull (Spec.map (CommRingCat.ofHom (tr a h))) (sx a y) (sx_comp h)).LawsAt l := by
  obtain ⟨i1, i2⟩ := inst_h3 (gh := gh)
  let v := Spec.map (CommRingCat.ofHom (toK ha x))
  let sK := Spec.map (CommRingCat.ofHom κ)
  have hs : v ≫ sx a x = sK := toK_sx ha κ hι x
  let g1 := O.lhs l (u0 gh (sx a x)) (u1 gh (sx a x)) (u2 gh (sx a x)) (u3 gh (sx a x))
    hu1 hu2 hu3
  let g2 := O.rhs l (u0 gh (sx a x)) (u1 gh (sx a x)) (u2 gh (sx a x)) (u3 gh (sx a x))
    hu1 hu2 hu3
  have hg1 : g1 ≫ gh = pullback.snd _ _ ≫ h3 gh := (O.lhs_gh l _ _ _ _ _ _ _).trans
    pullback.condition
  have hg2 : g2 ≫ gh = pullback.snd _ _ ≫ h3 gh := (O.rhs_gh l _ _ _ _ _ _ _).trans
    pullback.condition
  have e0 : πX ha κ hι (h3 gh) x ≫ u0 gh (sx a x) = u0 gh sK ≫ v := by simp [πX, v, sK]
  have e1 : πX ha κ hι (h3 gh) x ≫ u1 gh (sx a x) = u1 gh sK := by simp [πX, sK]
  have e2 : πX ha κ hι (h3 gh) x ≫ u2 gh (sx a x) = u2 gh sK := by simp [πX, sK]
  have e3 : πX ha κ hι (h3 gh) x ≫ u3 gh (sx a x) = u3 gh sK := by simp [πX, sK]
  have p1 : u1 gh sK ≫ gh = (u0 gh sK ≫ v) ≫ sx a x := by rw [hu1, Category.assoc, hs]
  have p2 : u2 gh sK ≫ gh = (u0 gh sK ≫ v) ≫ sx a x := by rw [hu2, Category.assoc, hs]
  have p3 : u3 gh sK ≫ gh = (u0 gh sK ≫ v) ≫ sx a x := by rw [hu3, Category.assoc, hs]
  have key : πX ha κ hι (h3 gh) x ≫ g1 = πX ha κ hι (h3 gh) x ≫ g2 := by
    calc πX ha κ hι (h3 gh) x ≫ g1
        = O.lhs l (u0 gh sK ≫ v) (u1 gh sK) (u2 gh sK) (u3 gh sK) p1 p2 p3 := by
          rw [O.comp_lhs]; exact O.lhs_congr l e0 e1 e2 e3 _ _ _ _ _ _
      _ = (O.pull v sK hs).lhs l (u0 gh sK) (u1 gh sK) (u2 gh sK) (u3 gh sK) hu1 hu2 hu3 :=
          (O.pull_lhs v sK hs l _ _ _ _ hu1 hu2 hu3).symm
      _ = (opsK A hpb).lhs l (u0 gh sK) (u1 gh sK) (u2 gh sK) (u3 gh sK) hu1 hu2 hu3 := by
          rw [show O.pull v sK hs = opsK A hpb from hO]
      _ = (opsK A hpb).rhs l (u0 gh sK) (u1 gh sK) (u2 gh sK) (u3 gh sK) hu1 hu2 hu3 :=
          opsK_laws A hpb l _ _ _ _ _ _ _
      _ = (O.pull v sK hs).rhs l (u0 gh sK) (u1 gh sK) (u2 gh sK) (u3 gh sK) hu1 hu2 hu3 := by
          rw [show O.pull v sK hs = opsK A hpb from hO]
      _ = O.rhs l (u0 gh sK ≫ v) (u1 gh sK) (u2 gh sK) (u3 gh sK) p1 p2 p3 :=
          O.pull_rhs v sK hs l _ _ _ _ hu1 hu2 hu3
      _ = πX ha κ hι (h3 gh) x ≫ g2 := by
          rw [O.comp_rhs]; exact (O.rhs_congr l e0 e1 e2 e3 _ _ _ _ _ _).symm
  obtain ⟨y, hxy, e⟩ := desc_unique ha κ hι (h3 gh) gh g1 g2 hg1 hg2 key
  refine ⟨y, hxy, Ops.lawsAt_of_univ _ l ?_⟩
  let w := Spec.map (CommRingCat.ofHom (tr a hxy))
  have f0 : trX a (h3 gh) hxy ≫ u0 gh (sx a x) = u0 gh (sx a y) ≫ w := by simp [trX, w]
  have f1 : trX a (h3 gh) hxy ≫ u1 gh (sx a x) = u1 gh (sx a y) := by simp [trX]
  have f2 : trX a (h3 gh) hxy ≫ u2 gh (sx a x) = u2 gh (sx a y) := by simp [trX]
  have f3 : trX a (h3 gh) hxy ≫ u3 gh (sx a x) = u3 gh (sx a y) := by simp [trX]
  rw [Ops.pull_lhs, Ops.pull_rhs]
  calc _ = trX a (h3 gh) hxy ≫ g1 := by
          rw [O.comp_lhs]; exact (O.lhs_congr l f0 f1 f2 f3 _ _ _ _ _ _).symm
    _ = trX a (h3 gh) hxy ≫ g2 := e
    _ = _ := by rw [O.comp_rhs]; exact O.rhs_congr l f0 f1 f2 f3 _ _ _ _ _ _

lemma exists_good_laws [LocallyOfFiniteType gh] [QuasiCompact gh] [IsSeparated gh]
    [IsCommMonObj A.X] :
    ∃ (z : NZ K) (O : Ops gh (sx a z)), Good ha κ hι hpb z O ∧ O.Laws := by
  obtain ⟨y, O, hO⟩ := exists_good ha κ hι hpb
  choose yl hl hlaw using lawsAt_desc ha κ hι hpb O hO
  obtain ⟨z, hz⟩ := exists_upper yl
  have hyz : y ≤ z := le_trans (hl 0) (hz 0)
  refine ⟨z, O.pull (Spec.map (CommRingCat.ofHom (tr a hyz))) (sx a z) (sx_comp hyz),
    good_pull ha κ hι hpb hyz O hO, (Ops.laws_iff _).mpr fun l => ?_⟩
  have := Ops.lawsAt_pull (O.pull (Spec.map (CommRingCat.ofHom (tr a (hl l)))) (sx a (yl l))
    (sx_comp (hl l))) l (hlaw l) (Spec.map (CommRingCat.ofHom (tr a (hz l)))) (sx a z)
    (sx_comp (hz l))
  rw [Ops.pull_pull] at this
  rwa [Ops.pull_congr O (tr_tr_spec (hl l) (hz l) hyz)] at this
end Main

end AbelianBadPlaces.Descend

namespace AbelianBadPlaces

open MonoidalCategory CartesianMonoidalCategory MonObj

theorem descend_group_gen {K : Type} [Field K] [NumberField K]
    (A : Grp (Over (Spec (.of K)))) [IsProper A.X.hom] [GeometricallyIntegral A.X.hom]
    (a : NumberField.RingOfIntegers K) (ha : a ≠ 0) (κ : Localization.Away a →+* K)
    (hι : ∀ z, κ (algebraMap (NumberField.RingOfIntegers K) (Localization.Away a) z) = (z : K))
    (G0 : Scheme.{0}) (gh : G0 ⟶ Spec (.of (Localization.Away a)))
    [LocallyOfFiniteType gh] [QuasiCompact gh] [IsSeparated gh]
    (j : A.X.left ⟶ G0) (hpb : IsPullback j A.X.hom gh (Spec.map (CommRingCat.ofHom κ))) :
    ∃ (b : NumberField.RingOfIntegers K) (_ : b ≠ 0)
      (G : Over (Spec (.of (Localization.Away (a * b))))) (_ : GrpObj G) (_ : IsCommMonObj G)
      (κ' : Localization.Away (a * b) →+* K) (ρ : G.left ⟶ G0) (j' : A.X.left ⟶ G.left),
      (∀ z, κ' (algebraMap (NumberField.RingOfIntegers K) (Localization.Away (a * b)) z) = (z : K)) ∧
      IsPullback ρ G.hom gh (Spec.map (CommRingCat.ofHom (IsLocalization.Away.awayToAwayRight a b))) ∧
      j' ≫ ρ = j ∧ j' ≫ G.hom = A.X.hom ≫ Spec.map (CommRingCat.ofHom κ') ∧
      (∀ {T : Over (Spec (.of K))} (x y : T ⟶ A.X)
        (h : (x.left ≫ j') ≫ G.hom = (y.left ≫ j') ≫ G.hom),
        (x * y).left ≫ j' = pullback.lift (x.left ≫ j') (y.left ≫ j') h ≫ μ[G].left) ∧
      (∀ {T : Over (Spec (.of K))},
        (1 : T ⟶ A.X).left ≫ j' = T.hom ≫ Spec.map (CommRingCat.ofHom κ') ≫ η[G].left) := by
  haveI : IsCommMonObj A.X := isCommMonObj_of_isProper_of_geometricallyIntegral A.X
  obtain ⟨z, O, hgood, hlaws⟩ := Descend.exists_good_laws ha κ hι hpb
  letI := Descend.grpObj O hlaws
  let v := Spec.map (CommRingCat.ofHom (Descend.toK ha z))
  have hv : v ≫ Descend.sx a z = Spec.map (CommRingCat.ofHom κ) := Descend.toK_sx ha κ hι z
  have hj' : (A.X.hom ≫ v) ≫ Descend.sx a z = j ≫ gh := by
    rw [Category.assoc, hv, hpb.w]
  let j' : A.X.left ⟶ pullback (Descend.sx a z) gh := pullback.lift (A.X.hom ≫ v) j hj'
  refine ⟨z.b, z.hb, Descend.Gov (gh := gh) (Descend.sx a z), inferInstance, inferInstance,
    Descend.toK ha z, pullback.snd _ _, j', ?_, (IsPullback.of_hasPullback _ _).flip,
    pullback.lift_snd _ _ _, pullback.lift_fst _ _ _, ?_, ?_⟩
  · intro w
    exact Descend.toK_alg ha z w
  · intro T x y h
    let T' : Over (Spec (.of (Descend.Rg a z))) := Over.mk ((x.left ≫ j') ≫ pullback.fst _ _)
    let X : T' ⟶ Descend.Gov (gh := gh) (Descend.sx a z) := Over.homMk (x.left ≫ j') rfl
    let Y : T' ⟶ Descend.Gov (gh := gh) (Descend.sx a z) := Over.homMk (y.left ≫ j') h.symm
    have hL : pullback.lift (x.left ≫ j') (y.left ≫ j') h ≫
        μ[Descend.Gov (gh := gh) (Descend.sx a z)].left = (lift X Y ≫ μ).left := rfl
    rw [hL]
    apply pullback.hom_ext
    · have e1 := Over.w (lift X Y ≫ μ[Descend.Gov (gh := gh) (Descend.sx a z)])
      have e2 := Over.w (x * y)
      have e3 := Over.w x
      simp only [Over.mk_hom] at e1
      rw [e1]
      simp only [Category.assoc, j', pullback.lift_fst, T', Over.mk_hom]
      simp only [← Category.assoc, e2, e3]
    · rw [Category.assoc, Descend.grpObj_mul]
      simp only [Category.assoc, j', pullback.lift_snd]
      have hgood' : O.pull v (Spec.map (CommRingCat.ofHom κ)) hv = Descend.opsK A hpb := hgood
      have hx : (x.left ≫ j) ≫ gh = T.hom ≫ Spec.map (CommRingCat.ofHom κ) := by
        rw [Category.assoc, hpb.w, ← Category.assoc, Over.w x]
      have hy : (y.left ≫ j) ≫ gh = T.hom ≫ Spec.map (CommRingCat.ofHom κ) := by
        rw [Category.assoc, hpb.w, ← Category.assoc, Over.w y]
      calc (x * y).left ≫ j
          = (Descend.Φ A hpb T.hom (x.left ≫ j) hx * Descend.Φ A hpb T.hom (y.left ≫ j) hy).left
              ≫ j := by rw [Descend.Φ_of, Descend.Φ_of]
        _ = (Descend.opsK A hpb).pM T.hom (x.left ≫ j) (y.left ≫ j) hx hy :=
            (Descend.opsK_pM A hpb _ _ _ _ _).symm
        _ = (O.pull v (Spec.map (CommRingCat.ofHom κ)) hv).pM T.hom (x.left ≫ j) (y.left ≫ j)
              hx hy := by rw [hgood']
        _ = _ := by
            rw [Descend.Ops.pull_pM]
            refine O.pM_congr ?_ (by simp [X, j']) (by simp [Y, j']) _ _ _ _
            change T.hom ≫ v = (x.left ≫ j') ≫ pullback.fst _ _
            rw [Category.assoc, pullback.lift_fst, ← Category.assoc, Over.w x]
  · intro T
    apply pullback.hom_ext
    · have e2 := Over.w (1 : T ⟶ A.X)
      simp only [Category.assoc, j', pullback.lift_fst, Descend.grpObj_one_fst, Category.comp_id]
      simp only [← Category.assoc, e2]
      rfl
    · simp only [Category.assoc, j', pullback.lift_snd, Descend.grpObj_one]
      have hgood' : O.pull v (Spec.map (CommRingCat.ofHom κ)) hv = Descend.opsK A hpb := hgood
      have := Descend.opsK_pE A hpb T.hom
      rw [← hgood', Descend.Ops.pull_pE] at this
      exact this.symm

/-- The target statement of task A (`scratch/H/abelian_plan.md`). -/
theorem descend_group (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K]
    (A : Grp (Over (Spec (.of K)))) [IsProper A.X.hom] [GeometricallyIntegral A.X.hom]
    (a : NumberField.RingOfIntegers K) (ha : a ≠ 0) (κ : Localization.Away a →+* K)
    (hι : ∀ z, κ (algebraMap (NumberField.RingOfIntegers K) (Localization.Away a) z) = (z : K))
    (G0 : Scheme.{0}) (gh : G0 ⟶ Spec (.of (Localization.Away a)))
    [LocallyOfFiniteType gh] [QuasiCompact gh] [IsSeparated gh]
    (j : A.X.left ⟶ G0) (hpb : IsPullback j A.X.hom gh (Spec.map (CommRingCat.ofHom κ))) :
    ∃ (b : NumberField.RingOfIntegers K) (_ : b ≠ 0)
      (G : Over (Spec (.of (Localization.Away (a * b))))) (_ : GrpObj G) (_ : IsCommMonObj G)
      (κ' : Localization.Away (a * b) →+* K) (ρ : G.left ⟶ G0) (j' : A.X.left ⟶ G.left),
      (∀ z, κ' (algebraMap (NumberField.RingOfIntegers K) (Localization.Away (a * b)) z) =
        (z : K)) ∧
      IsPullback ρ G.hom gh (Spec.map (CommRingCat.ofHom (IsLocalization.Away.awayToAwayRight a b))) ∧
      j' ≫ ρ = j ∧ j' ≫ G.hom = A.X.hom ≫ Spec.map (CommRingCat.ofHom κ') ∧
      (∀ {T : Over (Spec (.of K))} (x y : T ⟶ A.X)
        (h : (x.left ≫ j') ≫ G.hom = (y.left ≫ j') ≫ G.hom),
        (x * y).left ≫ j' = pullback.lift (x.left ≫ j') (y.left ≫ j') h ≫ μ[G].left) ∧
      (∀ {T : Over (Spec (.of K))},
        (1 : T ⟶ A.X).left ≫ j' = T.hom ≫ Spec.map (CommRingCat.ofHom κ') ≫ η[G].left) :=
  descend_group_gen A a ha κ hι G0 gh j hpb

end AbelianBadPlaces
