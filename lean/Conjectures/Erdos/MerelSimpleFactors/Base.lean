import Mathlib

/- Adapted from the generic-point proof by andyblocker and goldbach-proofs
   contributors, Apache License 2.0, commit 8dbb0afa3.
   Source directory lean/Conjectures/Erdos/MerelPoincareRetraction.
   Use distinct namespaces here because two public modules both define
   the same transfer constructions. The source modules are listed below. -/

/- Conjectures.Erdos.MerelPoincareRetraction.D0 -/
section
namespace MsfMerelDifferential

open CategoryTheory AlgebraicGeometry

noncomputable section
variable {k A B C : CommRingCat.{0}}
abbrev D (R : CommRingCat.{0}) : CommRingCat.{0} := CommRingCat.of (TrivSqZeroExt R R)

def fst (R : CommRingCat.{0}) : D R ⟶ R :=
  CommRingCat.ofHom (TrivSqZeroExt.fstHom R R R).toRingHom

def inc (R : CommRingCat.{0}) : R ⟶ D R := CommRingCat.ofHom (TrivSqZeroExt.inlHom R R)

def mapD (f : A ⟶ B) : D A ⟶ D B :=
  CommRingCat.ofHom ({
    toFun := fun a => (f a.fst,f a.snd)
    map_zero' := TrivSqZeroExt.ext (map_zero f.hom) (map_zero f.hom)
    map_one' := TrivSqZeroExt.ext (map_one f.hom) (map_zero f.hom)
    map_add' := fun a b => TrivSqZeroExt.ext (map_add f.hom a.fst b.fst)
      (map_add f.hom a.snd b.snd)
    map_mul' := fun a b => TrivSqZeroExt.ext (map_mul f.hom a.fst b.fst) (by
      change f.hom (a.fst * b.snd + a.snd * b.fst) =
        f.hom a.fst * f.hom b.snd + f.hom a.snd * f.hom b.fst
      rw [map_add,map_mul,map_mul]) } : TrivSqZeroExt A A →+* TrivSqZeroExt B B)

lemma inc_fst (R : CommRingCat.{0}) : inc R ≫ fst R = 𝟙 R :=
  CommRingCat.hom_ext (RingHom.ext fun _ => rfl)

lemma inc_map (f : A ⟶ B) : inc A ≫ mapD f = f ≫ inc B :=
  CommRingCat.hom_ext (RingHom.ext fun _ => TrivSqZeroExt.ext rfl (map_zero f.hom))

lemma map_fst (f : A ⟶ B) : mapD f ≫ fst B = fst A ≫ f :=
  CommRingCat.hom_ext (RingHom.ext fun _ => rfl)

lemma map_comp (f : A ⟶ B) (g : B ⟶ C) : mapD f ≫ mapD g = mapD (f ≫ g) :=
  CommRingCat.hom_ext (RingHom.ext fun _ => rfl)

lemma cover (A : CommRingCat.{0}) : Function.Surjective (Spec.map (fst A)) := by
  change Function.Surjective (PrimeSpectrum.comap (fst A).hom)
  have hs : Function.Surjective (fst A).hom := fun a => ⟨inc A a,rfl⟩
  intro p
  change p ∈ Set.range (PrimeSpectrum.comap (fst A).hom)
  rw [range_comap_of_surjective A (fst A).hom hs,PrimeSpectrum.mem_zeroLocus]
  intro x hx
  have he : (x : TrivSqZeroExt A A).fst = 0 := RingHom.mem_ker.mp hx
  have hh : x*x = 0 := by
    apply TrivSqZeroExt.ext
    · rw [TrivSqZeroExt.fst_mul,he,zero_mul,TrivSqZeroExt.fst_zero]
    · change (x : TrivSqZeroExt A A).fst * (x : TrivSqZeroExt A A).snd +
        (x : TrivSqZeroExt A A).snd * (x : TrivSqZeroExt A A).fst = 0
      rw [he,zero_mul,mul_zero,add_zero]
  have hf : x * x ∈ p.asIdeal := by rw [hh]; exact p.asIdeal.zero_mem
  exact (p.isPrime.mem_or_mem hf).elim id id

abbrev aff (u : k ⟶ A) : Over (Spec k) := Over.mk (Spec.map u)
abbrev du (u : k ⟶ A) : k ⟶ D A := u ≫ inc A

def sc {u : k ⟶ A} {v : k ⟶ B} (f : A ⟶ B) (hf : u ≫ f = v) :
    aff v ⟶ aff u := Over.homMk (Spec.map f) (by
  change Spec.map f ≫ Spec.map u = Spec.map v
  rw [← Spec.map_comp,hf])

lemma sc_comp {u : k ⟶ A} {v : k ⟶ B} {w : k ⟶ C}
    (f : A ⟶ B) (hf : u ≫ f = v) (g : B ⟶ C) (hg : v ≫ g = w) :
    sc g hg ≫ sc f hf = sc (f ≫ g) (by rw [← Category.assoc,hf,hg]) :=
  Over.OverMorphism.ext (Spec.map_comp f g).symm

def red (u : k ⟶ A) : aff u ⟶ aff (du u) := sc (fst A)
  (by unfold du; rw [Category.assoc,inc_fst,Category.comp_id])
def lift₀ (u : k ⟶ A) : aff (du u) ⟶ aff u := sc (inc A) rfl
def extD {u : k ⟶ A} {v : k ⟶ B} (f : A ⟶ B) (hf : u ≫ f = v) :
    aff (du v) ⟶ aff (du u) :=
  sc (mapD f) (by unfold du; rw [Category.assoc,inc_map,← Category.assoc,hf])
def baseD (u : k ⟶ A) : aff (du u) ⟶ aff (du (𝟙 k)) :=
  extD u (Category.id_comp u)

lemma red_lift (u : k ⟶ A) : red u ≫ lift₀ u = 𝟙 _ := by
  apply Over.OverMorphism.ext
  change Spec.map (fst A) ≫ Spec.map (inc A) = 𝟙 (Spec A)
  rw [← Spec.map_comp,inc_fst,Spec.map_id]

lemma red_ext {u : k ⟶ A} {v : k ⟶ B} (f : A ⟶ B) (hf : u ≫ f = v) :
    red v ≫ extD f hf = sc f hf ≫ red u := by
  apply Over.OverMorphism.ext
  change Spec.map (fst B) ≫ Spec.map (mapD f) = Spec.map f ≫ Spec.map (fst A)
  rw [← Spec.map_comp,← Spec.map_comp,map_fst]

lemma ext_lift {u : k ⟶ A} {v : k ⟶ B} (f : A ⟶ B) (hf : u ≫ f = v) :
    extD f hf ≫ lift₀ u = lift₀ v ≫ sc f hf := by
  apply Over.OverMorphism.ext
  change Spec.map (mapD f) ≫ Spec.map (inc A) = Spec.map (inc B) ≫ Spec.map f
  rw [← Spec.map_comp,← Spec.map_comp,inc_map]

lemma ext_base {u : k ⟶ A} {v : k ⟶ B} (f : A ⟶ B) (hf : u ≫ f = v) :
    extD f hf ≫ baseD u = baseD v := by
  apply Over.OverMorphism.ext
  change Spec.map (mapD f) ≫ Spec.map (mapD u) = Spec.map (mapD v)
  rw [← Spec.map_comp,map_comp,hf]

end
end MsfMerelDifferential
end

/- Conjectures.Erdos.MerelPoincareRetraction.Family -/
section
namespace MsfMerelProjNorm.Transfer

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

variable {S : Scheme.{0}} {B Q T X U R : Over S}

lemma cancelCover (i : U ⟶ T) (hi : EffectiveEpi i.left) (a b : T ⟶ X)
    (h : i ≫ a = i ≫ b) : a = b := by
  apply Over.OverMorphism.ext
  apply (cancel_epi i.left).mp
  exact congrArg (fun g : U ⟶ X => g.left) h

lemma descend (i : U ⟶ T) (hi : EffectiveEpi i.left) (w : U ⟶ X)
    (hw : ∀ (Z : Over S) (a b : Z ⟶ U), a ≫ i = b ≫ i → a ≫ w = b ≫ w) :
    ∃ d : T ⟶ X, i ≫ d = w := by
  have comp {Z : Scheme.{0}} (a b : Z ⟶ U.left) (h : a ≫ i.left = b ≫ i.left) :
      a ≫ w.left = b ≫ w.left := by
    let V : Over S := Over.mk (a ≫ U.hom)
    let l : V ⟶ U := Over.homMk a rfl
    let r : V ⟶ U := Over.homMk b (by
      change b ≫ U.hom = a ≫ U.hom
      rw [← Over.w i, ← Category.assoc, ← Category.assoc, h])
    exact congrArg (fun u : V ⟶ X => u.left) (hw V l r (Over.OverMorphism.ext h))
  let d := EffectiveEpi.desc i.left w.left comp
  have hd : i.left ≫ d = w.left := EffectiveEpi.fac i.left w.left comp
  have hd' : d ≫ X.hom = T.hom := by
    apply (cancel_epi i.left).mp
    rw [← Category.assoc, hd, Over.w, Over.w]
  exact ⟨Over.homMk d hd',Over.OverMorphism.ext hd⟩

set_option maxHeartbeats 860000 in
lemma cover (v : Q ⟶ B) [Flat v.left] [Surjective v.left] [QuasiCompact v.left]
    (p : T ⟶ B) :
    ∃ (P : Over S) (i : P ⟶ T) (t : P ⟶ Q), i ≫ p = t ≫ v ∧ EffectiveEpi i.left ∧
      ∀ (Z : Over S) (a : Z ⟶ T) (b : Z ⟶ Q), a ≫ p = b ≫ v →
        ∃ k : Z ⟶ P, k ≫ i = a ∧ k ≫ t = b := by
  let l := pullback.fst p.left v.left
  let r := pullback.snd p.left v.left
  have h : l ≫ p.left = r ≫ v.left := pullback.condition
  let P : Over S := Over.mk (l ≫ T.hom)
  let i : P ⟶ T := Over.homMk l rfl
  let t : P ⟶ Q := Over.homMk r (by
    change r ≫ Q.hom = l ≫ T.hom
    rw [← Over.w v, ← Over.w p, ← Category.assoc, ← Category.assoc, h])
  have hu : EffectiveEpi (pullback.fst p.left v.left) := by
    infer_instance
  refine ⟨P,i,t,Over.OverMorphism.ext h,hu,?_⟩
  intro Z a b e
  have eq : a.left ≫ p.left = b.left ≫ v.left := congrArg (fun u : Z ⟶ B => u.left) e
  let k := pullback.lift a.left b.left eq
  have hl : k ≫ l = a.left := pullback.lift_fst _ _ _
  have hr : k ≫ r = b.left := pullback.lift_snd _ _ _
  have hk : k ≫ P.hom = Z.hom := by
    change k ≫ l ≫ T.hom = Z.hom
    rw [← Category.assoc,hl,Over.w]
  exact ⟨Over.homMk k hk, Over.OverMorphism.ext hl, Over.OverMorphism.ext hr⟩

set_option maxHeartbeats 1200000 in
private lemma descendFamily (v : Q ⟶ B) [Flat v.left] [Surjective v.left] [QuasiCompact v.left]
    (f : ∀ Z : Over S, (Z ⟶ Q) → (Z ⟶ R) → (Z ⟶ X))
    (hf : ∀ (Y Z : Over S) (a : Y ⟶ Z) (q : Z ⟶ Q) (x : Z ⟶ R),
      a ≫ f Z q x = f Y (a ≫ q) (a ≫ x))
    (hc : ∀ (Y : Over S) (u w : Y ⟶ Q), u ≫ v = w ≫ v →
      ∀ x : Y ⟶ R, f Y u x = f Y w x)
    (p : T ⟶ B) (x : T ⟶ R) :
    ∃ d : T ⟶ X, ∀ (U : Over S) (u : U ⟶ T) (q : U ⟶ Q), u ≫ p = q ≫ v →
      u ≫ d = f U q (u ≫ x) := by
  obtain ⟨P,i,t,e,hi,hpb⟩ := cover v p
  have hw (Z : Over S) (a b : Z ⟶ P) (h : a ≫ i = b ≫ i) :
      a ≫ f P t (i ≫ x) = b ≫ f P t (i ≫ x) := by
    rw [hf,hf,← Category.assoc a i,← Category.assoc b i,h]
    apply hc
    rw [Category.assoc, Category.assoc, ← e, ← Category.assoc, ← Category.assoc, h]
  obtain ⟨d,hd⟩ := descend i hi (f P t (i ≫ x)) hw
  refine ⟨d,?_⟩
  intro U u q e'
  obtain ⟨k,hk,ht⟩ := hpb U u q e'
  rw [← hk, Category.assoc, hd, hf, ht, Category.assoc]



def Bin (f : ∀ T : Over S, (T ⟶ Q) → (T ⟶ R) → (T ⟶ X)) : Prop :=
  ∀ (T U : Over S) (j : T ⟶ U) (x : U ⟶ Q) (y : U ⟶ R),
    j ≫ f U x y = f T (j ≫ x) (j ≫ y)

section Fpqc
variable (v : Q ⟶ B) [Flat v.left] [Surjective v.left] [QuasiCompact v.left]

private lemma extend_one (f : ∀ T : Over S, (T ⟶ Q) → (T ⟶ R) → (T ⟶ X)) (hf : Bin f)
    (hc : ∀ (T : Over S) (a b : T ⟶ Q), a ≫ v = b ≫ v → ∀ y, f T a y = f T b y) :
    ∃ g : ∀ T : Over S, (T ⟶ B) → (T ⟶ R) → (T ⟶ X),
      Bin g ∧ ∀ (T : Over S) (x : T ⟶ Q) (y : T ⟶ R), g T (x ≫ v) y = f T x y := by
  have ex (Z : Over S) (x : Z ⟶ B) (y : Z ⟶ R) := descendFamily v f hf hc x y
  choose g h using ex
  refine ⟨g,?_,?_⟩
  · intro T U j x y
    obtain ⟨P,i,t,e,hi,_⟩ := cover v (j ≫ x)
    apply cancelCover i hi
    rw [← Category.assoc, h U x y P (i ≫ j) t (by rw [Category.assoc,e]),
      h T _ _ P i t e,Category.assoc]
  · intro T x y
    simpa only [Category.id_comp] using h T (x ≫ v) y T (𝟙 T) x (Category.id_comp _)

set_option maxHeartbeats 900000 in
lemma extend_two (f : ∀ T : Over S, (T ⟶ Q) → (T ⟶ Q) → (T ⟶ B)) (hf : Bin f)
    (hc : ∀ (T : Over S) (a b c d : T ⟶ Q), a ≫ v = b ≫ v → c ≫ v = d ≫ v →
      f T a c = f T b d) :
    ∃ g : ∀ T : Over S, (T ⟶ B) → (T ⟶ B) → (T ⟶ B),
      Bin g ∧ ∀ (T : Over S) (a b : T ⟶ Q), g T (a ≫ v) (b ≫ v) = f T a b := by
  obtain ⟨g,hg,he⟩ := extend_one v f hf (fun T a b h y => hc T a b y y h rfl)
  unfold Bin at hg
  have hc' (T : Over S) (a b : T ⟶ Q) (h : a ≫ v = b ≫ v) (y : T ⟶ B) :
      g T y a = g T y b := by
    obtain ⟨P,i,t,e,hi,_⟩ := cover v y
    apply cancelCover i hi
    rw [hg,hg,e,he,he]
    apply hc P _ _ _ _ rfl
    rw [Category.assoc,Category.assoc,h]
  obtain ⟨w,hw,hw'⟩ := extend_one v (X := B) (R := B) (fun T a y => g T y a)
    (fun _ _ _ _ _ => hg _ _ _ _ _) hc'
  exact ⟨fun T x y => w T y x,fun _ _ _ _ _ => hw _ _ _ _ _,fun T a b =>
    (hw' T b _).trans (he T a b)⟩

lemma cover_three (a b c : T ⟶ B) :
    ∃ (P : Over S) (i : P ⟶ T) (_h : Epi i) (x y z : P ⟶ Q),
      i ≫ a = x ≫ v ∧ i ≫ b = y ≫ v ∧ i ≫ c = z ≫ v := by
  obtain ⟨P,i,x,ha,hi,_⟩ := cover v a
  obtain ⟨L,j,y,hb,hj,_⟩ := cover v (i ≫ b)
  obtain ⟨M,k,z,hc,hk,_⟩ := cover v (j ≫ i ≫ c)
  have : Epi i := Over.epi_of_epi_left _
  have : Epi j := Over.epi_of_epi_left _
  have : Epi k := Over.epi_of_epi_left _
  refine ⟨M,k ≫ j ≫ i,inferInstance,k ≫ j ≫ x,k ≫ y,z,?_,?_,?_⟩
  · simp only [Category.assoc,ha]
  · simp only [Category.assoc,hb]
  · simpa only [Category.assoc] using hc

end Fpqc
end MsfMerelProjNorm.Transfer
end

/- Conjectures.Erdos.MerelPoincareRetraction.Group -/
section
namespace MsfMerelProjNorm
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Transfer

variable {S : Scheme.{0}} {X Y Z : Over S}

abbrev GroupLaw (X : Over S) := ∀ T : Over S, AddCommGroup (T ⟶ X)

def Pulls (G : GroupLaw X) : Prop :=
  ∀ (U V : Over S) (u : U ⟶ V) (x y : V ⟶ X),
    u ≫ (@Add.add _ (G V).toAdd x y) = @Add.add _ (G U).toAdd (u ≫ x) (u ≫ y)

def Linear (G : GroupLaw X) (H : GroupLaw Y) (r : X ⟶ Y) : Prop :=
  ∀ (T : Over S) (x y : T ⟶ X),
    (@Add.add _ (G T).toAdd x y) ≫ r = @Add.add _ (H T).toAdd (x ≫ r) (y ≫ r)

def pull (G : GroupLaw X) (h : Pulls G) {T U : Over S} (u : T ⟶ U) :
    let _ := G U
    let _ := G T
    (U ⟶ X) →+ (T ⟶ X) := by
  let _ := G U
  let _ := G T
  exact AddMonoidHom.mk' (fun x => u ≫ x) (h T U u)

def push (G : GroupLaw X) (H : GroupLaw Y) {r : X ⟶ Y} (h : Linear G H r) (T : Over S) :
    let _ := G T
    let _ := H T
    (T ⟶ X) →+ (T ⟶ Y) := by
  let _ := G T
  let _ := H T
  exact AddMonoidHom.mk' (fun x => x ≫ r) (h T)

section Relative
variable (G : GroupLaw X) (hG : Pulls G)

include hG in
lemma pre_add {T U : Over S} (u : T ⟶ U) (x y : U ⟶ X) :
    let _ := G U
    let _ := G T
    u ≫ (x + y) = u ≫ x + u ≫ y := hG T U u x y

include hG in
lemma pre_neg {T U : Over S} (u : T ⟶ U) (x : U ⟶ X) :
    let _ := G U
    let _ := G T
    u ≫ (-x) = -(u ≫ x) := by
  let _ := G U
  let _ := G T
  exact map_neg (pull G hG u) x

include hG in
lemma pre_sub {T U : Over S} (u : T ⟶ U) (x y : U ⟶ X) :
    let _ := G U
    let _ := G T
    u ≫ (x - y) = u ≫ x - u ≫ y := by
  let _ := G U
  let _ := G T
  exact map_sub (pull G hG u) x y

include hG in
lemma pre_zero {T U : Over S} (u : T ⟶ U) :
    let _ := G U
    let _ := G T
    u ≫ (0 : U ⟶ X) = 0 := by
  let _ := G U
  let _ := G T
  exact map_zero (pull G hG u)

include hG in
lemma pre_n {T : Over S} (n : ℕ) (x : T ⟶ X) :
    let _ := G X
    let _ := G T
    x ≫ (n • 𝟙 X) = n • x := by
  let _ := G X
  let _ := G T
  have h := map_nsmul (pull G hG x) n (𝟙 X)
  change x ≫ (n • 𝟙 X) = n • (x ≫ 𝟙 X) at h
  rwa [Category.comp_id] at h

end Relative

lemma post_add {G : GroupLaw X} {H : GroupLaw Y} {r : X ⟶ Y} (h : Linear G H r)
    {T : Over S} (x y : T ⟶ X) :
    let _ := G T
    let _ := H T
    (x+y) ≫ r = x ≫ r + y ≫ r := h T x y

lemma post_sub {G : GroupLaw X} {H : GroupLaw Y} {r : X ⟶ Y} (h : Linear G H r)
    {T : Over S} (x y : T ⟶ X) :
    let _ := G T
    let _ := H T
    (x-y) ≫ r = x ≫ r - y ≫ r := by
  let _ := G T
  let _ := H T
  exact map_sub (push G H h T) x y

lemma post_zero {G : GroupLaw X} {H : GroupLaw Y} {r : X ⟶ Y} (h : Linear G H r)
    (T : Over S) :
    let _ := G T
    let _ := H T
    (0 : T ⟶ X) ≫ r = 0 := by
  let _ := G T
  let _ := H T
  exact map_zero (push G H h T)

lemma post_n {G : GroupLaw X} {H : GroupLaw Y} {r : X ⟶ Y} (h : Linear G H r)
    {T : Over S} (n : ℕ) (x : T ⟶ X) :
    let _ := G T
    let _ := H T
    (n • x) ≫ r = n • (x ≫ r) := by
  let _ := G T
  let _ := H T
  exact map_nsmul (push G H h T) n x

end MsfMerelProjNorm
end

/- Conjectures.Erdos.MerelPoincareRetraction.D5 -/
section
namespace MsfMerelDifferential

open CategoryTheory AlgebraicGeometry MsfMerelProjNorm
open TopologicalSpace

noncomputable section

lemma integral_by_tests {K : Type} [Field K] (R : Subring K) (z : K)
    (h : ∀ V : ValuationSubring K, R ≤ V.toSubring → z ∈ V) : IsIntegral R z := by
  have hz : z ∈ ⨅ V : {V : ValuationSubring K // (R : Set K) ⊆ V.toSubring},
      V.1.toSubring := Subring.mem_iInf.mpr fun V => h V.1 V.2
  rw [iInf_valuationSubring_superset,Subring.closure_eq] at hz
  exact hz

lemma closed_by_tests {k K : Type} [Field k] [IsAlgClosed k] [Field K] (u : k →+* K) (z : K)
    (h : ∀ V : ValuationSubring K, (∀ x : k, u x ∈ V) → z ∈ V) : ∃ a, u a = z := by
  have hi : IsIntegral u.range z := integral_by_tests _ _ fun V hV =>
    h V fun x => hV ⟨x,rfl⟩
  let _ := u.toAlgebra
  let e : k ≃+* u.range := RingEquiv.ofBijective u.rangeRestrict
    ⟨fun _ _ h => u.injective (congrArg Subtype.val h),fun y => by
      obtain ⟨x,hx⟩ := y.property; exact ⟨x,Subtype.ext hx⟩⟩
  have hj : IsIntegral k z := (e.isIntegral_iff (S := K) (RingHom.ext fun _ => rfl) z).mpr hi
  let T := integralClosure k K
  obtain ⟨a,ha⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := T)).2
    (⟨z,hj⟩ : T)
  exact ⟨a,congrArg Subtype.val ha⟩

variable {k : CommRingCat.{0}} {X U : Over (Spec k)} [IsIntegral X.left]

def Generic {κ : k ⟶ X.left.functionField} (x : aff κ ⟶ X) : Prop :=
  x.left = X.left.fromSpecStalk (genericPoint X.left)

lemma generic_exists :
    ∃ (κ : k ⟶ X.left.functionField) (x : aff κ ⟶ X), Generic x := by
  let x := X.left.fromSpecStalk (genericPoint X.left)
  obtain ⟨κ,hκ⟩ := Spec.map_surjective (x ≫ X.hom)
  exact ⟨κ,Over.homMk x hκ.symm,rfl⟩

lemma generic_lift (i : U ⟶ X) [IsOpenImmersion i.left] [Nonempty U.left]
    {κ : k ⟶ X.left.functionField} (x : aff κ ⟶ X) (hx : Generic x) :
    ∃ y : aff κ ⟶ U, y ≫ i = x := by
  have hr : Set.range x.left ⊆ Set.range i.left := by
    rintro _ ⟨a,rfl⟩
    have ha : a = IsLocalRing.closedPoint (X.left.functionField) :=
      @Subsingleton.elim (PrimeSpectrum X.left.functionField) inferInstance _ _
    unfold Generic at hx
    rw [ha,hx,Scheme.fromSpecStalk_closedPoint]
    exact ((genericPoint_spec X.left).mem_open_set_iff i.left.isOpenMap.isOpen_range).mpr
      (by simpa using Set.range_nonempty i.left)
  refine ⟨Over.homMk (IsOpenImmersion.lift i.left x.left hr) ?_,?_⟩
  · rw [← Over.w i,← Category.assoc,IsOpenImmersion.lift_fac,Over.w]
  · exact Over.OverMorphism.ext (IsOpenImmersion.lift_fac ..)

lemma sc_exists {A B : CommRingCat.{0}} {u : k ⟶ A} {w : k ⟶ B}
    (p : aff w ⟶ aff u) : ∃ (f : A ⟶ B) (hf : u ≫ f = w), sc f hf = p := by
  obtain ⟨f,hf⟩ := Spec.map_surjective p.left
  refine ⟨f,?_,Over.OverMorphism.ext hf⟩
  rw [← Spec.map_inj,Spec.map_comp,hf]
  exact Over.w p

lemma generic_chart {κ : k ⟶ X.left.functionField}
    (x : aff κ ⟶ X) (hx : Generic x) (W : X.left.Opens) (hW : IsAffineOpen W)
    [Nonempty W] :
    ∃ (u : k ⟶ Γ(X.left,W)) (j : aff u ⟶ X) (hf : u ≫ X.left.germToFunctionField W = κ),
      j.left = hW.fromSpec ∧ sc (X.left.germToFunctionField W) hf ≫ j = x := by
  have ha : genericPoint X.left ∈ W :=
    ((genericPoint_spec X.left).mem_open_set_iff W.isOpen).mpr (by simpa using ‹Nonempty W›)
  have h : Spec.map (X.left.germToFunctionField W) ≫ hW.fromSpec = x.left :=
    (hW.fromSpecStalk_eq_fromSpecStalk ha).trans (Eq.symm hx)
  obtain ⟨u,hu⟩ := Spec.map_surjective (hW.fromSpec ≫ X.hom)
  refine ⟨u,Over.homMk hW.fromSpec hu.symm,?_,rfl,Over.OverMorphism.ext h⟩
  rw [← Spec.map_inj,Spec.map_comp,hu,← Category.assoc,h]
  exact Over.w x

end
end MsfMerelDifferential
end

/- Conjectures.Erdos.MerelPoincareRetraction.T1 -/
section
namespace MsfMerelDifferential.Trace

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MsfMerelProjNorm TopologicalSpace

noncomputable section

open IsLocalRing

variable {k E : Type} [Field k] [Field E] {X : Over (Spec (CommRingCat.of k))}

lemma field_stalk (p : Spec (CommRingCat.of k)) :
    ∃ f : CommRingCat.of k ⟶ (Spec (CommRingCat.of k)).presheaf.stalk p,
      Spec.map f = (Spec (CommRingCat.of k)).fromSpecStalk p ∧ f.hom.EssFiniteType := by
  have h : p = closedPoint k := @Subsingleton.elim (PrimeSpectrum k) inferInstance _ _
  subst p
  let R := CommRingCat.of k
  refine ⟨(stalkClosedPointIso R).inv,Spec_stalkClosedPointIso R,?_⟩
  apply RingHom.FiniteType.essFiniteType
  apply RingHom.FiniteType.of_surjective
  intro a
  refine ⟨(stalkClosedPointIso R).hom a,?_⟩
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (stalkClosedPointIso R).hom_inv_id) a

lemma ess_stalk [LocallyOfFiniteType X.hom] (x : X.left)
    (v : CommRingCat.of k ⟶ X.left.presheaf.stalk x)
    (hv : Spec.map v = X.left.fromSpecStalk x ≫ X.hom) : v.hom.EssFiniteType := by
  obtain ⟨f,hf,he⟩ := field_stalk (X.hom x)
  have h : v = f ≫ X.hom.stalkMap x := by
    rw [← Spec.map_inj,hv,Spec.map_comp,hf,Scheme.SpecMap_stalkMap_fromSpecStalk]
  rw [h]
  exact he.comp (LocallyOfFiniteType.stalkMap X.hom x)

lemma ess_generic [IsIntegral X.left] [LocallyOfFiniteType X.hom]
    {v : CommRingCat.of k ⟶ X.left.functionField} {x : aff v ⟶ X}
    (hx : Generic x) : v.hom.EssFiniteType := by
  apply ess_stalk (X := X) (genericPoint X.left)
  rw [← show x.left = _ from hx]
  exact (Over.w x).symm

lemma ess_residue [LocallyOfFiniteType X.hom] (x : X.left)
    (v : CommRingCat.of k ⟶ X.left.residueField x)
    (hv : Spec.map v = X.left.fromSpecResidueField x ≫ X.hom) : v.hom.EssFiniteType := by
  obtain ⟨u,hu⟩ := Spec.map_surjective (X.left.fromSpecStalk x ≫ X.hom)
  have h : v = u ≫ X.left.residue x := by
    rw [← Spec.map_inj,hv,Spec.map_comp,hu,Scheme.fromSpecResidueField,Category.assoc]
  rw [h]
  exact (ess_stalk x u hu).comp
    (RingHom.FiniteType.of_surjective _ (X.left.residue_surjective x)).essFiniteType

lemma minimal_closed {Z : Type} [TopologicalSpace Z] [T0Space Z] [NoetherianSpace Z]
    (A : Set Z) (ha : A.Nonempty) :
    ∃ z ∈ A, ∀ y ∈ A, z ⤳ y → y = z := by
  let c : Z → Closeds Z := fun x => ⟨closure {x},isClosed_closure⟩
  let w : WellFounded ((· < ·) : Closeds Z → Closeds Z → Prop) := wellFounded_lt
  obtain ⟨_,⟨x,hx,rfl⟩,hm⟩ := w.has_min (c '' A) (ha.image c)
  refine ⟨x,hx,fun y hy e => ?_⟩
  have he : c y ≤ c x := e.closure_subset
  have hg : c x ≤ c y := by
    by_contra hn
    exact hm (c y) ⟨y,hy,rfl⟩ (lt_of_le_not_ge he hn)
  exact (Specializes.antisymm (specializes_iff_closure_subset.mpr hg)
    (specializes_iff_closure_subset.mpr he)).eq

end
end MsfMerelDifferential.Trace
end

/- Conjectures.Erdos.MerelPoincareRetraction.T2 -/
section
namespace MsfMerelDifferential.Trace

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MsfMerelProjNorm TopologicalSpace

noncomputable section

open IsLocalRing

variable {k R S E K : Type} [Field k] [CommRing R] [IsLocalRing R]
    [CommRing S] [IsLocalRing S] [Field E] [Field K]
    {X Y : Over (Spec (CommRingCat.of k))}

abbrev center {u : CommRingCat.of k ⟶ CommRingCat.of R} (x : aff u ⟶ X) : X.left :=
  x.left (closedPoint R)

lemma through_stalk (Z : Scheme.{0}) (z : Z) (f : Spec (CommRingCat.of R) ⟶ Z)
    (h : f (closedPoint R) = z) :
    ∃ u : Z.presheaf.stalk z ⟶ CommRingCat.of R, Spec.map u ≫ Z.fromSpecStalk z = f := by
  subst z
  exact ⟨Scheme.stalkClosedPointTo f,Scheme.Spec_stalkClosedPointTo_fromSpecStalk f⟩

lemma through_residue (Z : Scheme.{0}) (z : Z) (f : Spec (CommRingCat.of E) ⟶ Z)
    (h : f (closedPoint E) = z) :
    ∃ u : Z.residueField z ⟶ CommRingCat.of E,
      Spec.map u ≫ Z.fromSpecResidueField z = f := by
  subst z
  exact ⟨_,Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField E Z f⟩

lemma centered {u : CommRingCat.of k ⟶ CommRingCat.of R}
    {v : CommRingCat.of k ⟶ CommRingCat.of S}
    (a : CommRingCat.of R ⟶ CommRingCat.of S) (ha : u ≫ a = v) (x : aff u ⟶ X)
    (h : Spec.map a (closedPoint S) = closedPoint R) : center (sc a ha ≫ x) = center x := by
  change x.left (Spec.map a (closedPoint S)) = x.left (closedPoint R)
  rw [h]

lemma specializes_center {u : CommRingCat.of k ⟶ CommRingCat.of R}
    {v : CommRingCat.of k ⟶ CommRingCat.of S}
    (a : CommRingCat.of R ⟶ CommRingCat.of S) (ha : u ≫ a = v) (x : aff u ⟶ X) :
    center (sc a ha ≫ x) ⤳ center x :=
  (specializes_closedPoint (Spec.map a (closedPoint S))).map x.left.continuous

lemma field_center {u : CommRingCat.of k ⟶ CommRingCat.of K}
    {v : CommRingCat.of k ⟶ CommRingCat.of S}
    (a : CommRingCat.of K ⟶ CommRingCat.of S) (ha : u ≫ a = v) (x : aff u ⟶ X) :
    center (sc a ha ≫ x) = center x :=
  centered a ha x (@Subsingleton.elim (PrimeSpectrum K) inferInstance _ _)

lemma generic_center [IsIntegral X.left]
    {u : CommRingCat.of k ⟶ X.left.functionField} {x : aff u ⟶ X} (hx : Generic x) :
    x.left (closedPoint X.left.functionField) = genericPoint X.left := by
  unfold Generic at hx
  rw [hx,Scheme.fromSpecStalk_closedPoint]

lemma generic_factor [IsIntegral X.left]
    {u : CommRingCat.of k ⟶ X.left.functionField} {x : aff u ⟶ X} (hx : Generic x)
    {v : CommRingCat.of k ⟶ CommRingCat.of E} (t : aff v ⟶ X)
    (ht : center t = genericPoint X.left) :
    ∃ (a : X.left.functionField ⟶ CommRingCat.of E) (ha : u ≫ a = v), sc a ha ≫ x = t := by
  obtain ⟨a,ha⟩ := through_stalk X.left _ t.left ht
  unfold Generic at hx
  rw [← hx] at ha
  refine ⟨a,?_,Over.OverMorphism.ext ha⟩
  rw [← Spec.map_inj,Spec.map_comp]
  change Spec.map a ≫ (aff u).hom = (aff v).hom
  rw [← Over.w x,← Category.assoc,ha,Over.w]

lemma generic_unique [IsIntegral X.left]
    {u : CommRingCat.of k ⟶ X.left.functionField} {x : aff u ⟶ X} (hx : Generic x)
    {v : CommRingCat.of k ⟶ CommRingCat.of E}
    {a b : X.left.functionField ⟶ CommRingCat.of E} {ha : u ≫ a = v}
    {hb : u ≫ b = v} (h : sc a ha ≫ x = sc b hb ≫ x) : a = b := by
  have he : Spec.map a ≫ x.left = Spec.map b ≫ x.left := congrArg (fun f => f.left) h
  unfold Generic at hx
  rw [hx] at he
  exact Spec.map_inj.mp ((cancel_mono _).mp he)

variable [IsIntegral X.left]

def candidates (G : GroupLaw X) (i : Y ⟶ X) : Set X.left :=
  {z | ∃ (L : Type) (_inst : Field L) (u : CommRingCat.of k ⟶ CommRingCat.of L)
    (x : aff u ⟶ X) (y : aff u ⟶ Y),
      let _ := G (aff u)
      center x = genericPoint X.left ∧ center (x - y ≫ i) = z}

lemma minimal_point [IsProper X.hom] (G : GroupLaw X) (H : GroupLaw Y)
    (i : Y ⟶ X) :
    ∃ z ∈ candidates G i, ∀ y ∈ candidates G i, z ⤳ y → y = z := by
  have _ : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have _ : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  have _ : AlgebraicGeometry.IsNoetherian X.left := ⟨⟩
  obtain ⟨u,x,hx⟩ := generic_exists (X := X)
  let _ := G (aff u)
  let _ := H (aff u)
  apply minimal_closed
  exact ⟨_,X.left.functionField,inferInstance,u,x,0,generic_center hx,rfl⟩

end
end MsfMerelDifferential.Trace
end

/- Conjectures.Erdos.MerelPoincareRetraction.D1 -/
section
namespace MsfMerelDifferential

open CategoryTheory AlgebraicGeometry MsfMerelProjNorm

noncomputable section

variable {k A B : CommRingCat.{0}} {X U Y : Over (Spec k)}
    {u : k ⟶ A} {w : k ⟶ B}

lemma range_sc (x : aff (du u) ⟶ X) :
    Set.range x.left ⊆ Set.range (red u ≫ x).left := by
  rintro _ ⟨a,rfl⟩
  obtain ⟨b,rfl⟩ := cover A a
  exact ⟨b,rfl⟩

lemma op_lift {P T : Over (Spec k)} (i : U ⟶ X) [IsOpenImmersion i.left] (p : P ⟶ T)
    (hp : Function.Surjective p.left) (x : T ⟶ X) (y : P ⟶ U)
    (h : p ≫ x = y ≫ i) : ∃ z : T ⟶ U, z ≫ i = x := by
  have hr : Set.range x.left ⊆ Set.range i.left := by
    rintro _ ⟨a,rfl⟩
    obtain ⟨b,rfl⟩ := hp a
    exact ⟨y.left b,congrArg (fun e : P ⟶ X => e.left b) h.symm⟩
  refine ⟨Over.homMk (IsOpenImmersion.lift i.left x.left hr) ?_,?_⟩
  · rw [← Over.w i,← Category.assoc,IsOpenImmersion.lift_fac,Over.w]
  · exact Over.OverMorphism.ext (IsOpenImmersion.lift_fac ..)

structure Direction (G : GroupLaw X) where
  v : aff (du (𝟙 k)) ⟶ X
  zero : let _ := G (aff (𝟙 k)); red (𝟙 k) ≫ v = 0

variable {G : GroupLaw X} (hG : Pulls G) (d : Direction G)
    (i : U ⟶ X) [IsOpenImmersion i.left] (H : GroupLaw Y) (hH : Pulls H) (F : U ⟶ Y)

def shift (x : aff u ⟶ X) : aff (du u) ⟶ X :=
  let _ := G (aff (du u))
  (lift₀ u ≫ x) + (baseD u ≫ d.v)

include hG in
lemma red_shift (x : aff u ⟶ X) : red u ≫ shift d x = x := by
  let _ : ∀ T, AddCommGroup (T ⟶ X) := G
  unfold shift baseD
  rw [pre_add G hG,← Category.assoc,red_lift,Category.id_comp,
    ← Category.assoc,red_ext,Category.assoc,d.zero,pre_zero G hG,add_zero]

include hG in
lemma ext_shift (f : A ⟶ B) (hf : u ≫ f = w) (x : aff u ⟶ X) :
    extD f hf ≫ shift d x = shift d (sc f hf ≫ x) := by
  let _ : ∀ T, AddCommGroup (T ⟶ X) := G
  unfold shift
  rw [pre_add G hG,← Category.assoc,ext_lift,Category.assoc,← Category.assoc _ (baseD u),
    ext_base]

def shifted (hG : Pulls G) (x : aff u ⟶ U) : aff (du u) ⟶ U :=
  Classical.choose (op_lift i (red u) (cover A) (shift d (x ≫ i)) x (red_shift hG d _))

lemma shifted_spec (hG : Pulls G) (x : aff u ⟶ U) :
    shifted d i hG x ≫ i = shift d (x ≫ i) :=
  Classical.choose_spec (op_lift i (red u) (cover A) (shift d (x ≫ i)) x (red_shift hG d _))

include hG in
lemma red_shifted (x : aff u ⟶ U) : red u ≫ shifted d i hG x = x := by
  have _ : Mono i := Over.mono_of_mono_left i
  rw [← cancel_mono i,Category.assoc,shifted_spec,red_shift hG]

include hG in
lemma ext_shifted (f : A ⟶ B) (hf : u ≫ f = w) (x : aff u ⟶ U) :
    extD f hf ≫ shifted d i hG x = shifted d i hG (sc f hf ≫ x) := by
  have _ : Mono i := Over.mono_of_mono_left i
  rw [← cancel_mono i,Category.assoc,shifted_spec,ext_shift hG,shifted_spec,Category.assoc]

def grad (hG : Pulls G) (x : aff u ⟶ U) : aff (du u) ⟶ Y :=
  let _ := H (aff (du u))
  (shifted d i hG x ≫ F) - (lift₀ u ≫ x ≫ F)

include hH in
lemma red_grad (hG : Pulls G) (x : aff u ⟶ U) :
    let _ := H (aff u)
    red u ≫ grad d i H F hG x = 0 := by
  let _ : ∀ T, AddCommGroup (T ⟶ Y) := H
  unfold grad
  rw [pre_sub H hH,← Category.assoc,red_shifted,← Category.assoc _ (lift₀ u),red_lift,
    Category.id_comp,sub_self]

include hH in
lemma ext_grad (hG : Pulls G) (f : A ⟶ B) (hf : u ≫ f = w) (x : aff u ⟶ U) :
    extD f hf ≫ grad d i H F hG x = grad d i H F hG (sc f hf ≫ x) := by
  let _ : ∀ T, AddCommGroup (T ⟶ Y) := H
  unfold grad
  rw [pre_sub H hH,← Category.assoc,ext_shifted,← Category.assoc _ (lift₀ u),ext_lift,
    Category.assoc,Category.assoc]

end
end MsfMerelDifferential
end

/- Conjectures.Erdos.MerelPoincareRetraction.D2 -/
section
namespace MsfMerelDifferential

open CategoryTheory AlgebraicGeometry MsfMerelProjNorm

noncomputable section
variable {k A B C : CommRingCat.{0}} {Y : Over (Spec k)} {H : GroupLaw Y}

structure Origin (H : GroupLaw Y) where
  R : CommRingCat.{0}
  j : Spec R ⟶ Y.left
  hj : IsOpenImmersion j
  e : R ⟶ k
  he : let _ := H (aff (𝟙 k)); Spec.map e ≫ j = (0 : aff (𝟙 k) ⟶ Y).left

lemma origin_exists {k : Type} [Field k] {Y : Over (Spec (CommRingCat.of k))}
    (H : GroupLaw Y) : Nonempty (Origin H) := by
  let q := aff (𝟙 (CommRingCat.of k))
  let _ := H q
  let z := (0 : q ⟶ Y).left
  let U := Y.left.affineOpenCover
  let a := U.idx (z (IsLocalRing.closedPoint k))
  let B := U.X a
  let j : Spec B ⟶ Y.left := U.f a
  have hj : IsOpenImmersion j := by unfold j; infer_instance
  have h : Set.range z ⊆ Set.range j := by
    rintro _ ⟨b,rfl⟩
    have hb : b = IsLocalRing.closedPoint k :=
      @Subsingleton.elim (PrimeSpectrum k) inferInstance _ _
    rw [hb]
    exact U.covers _
  obtain ⟨e,he⟩ := Spec.map_surjective (IsOpenImmersion.lift j z h)
  exact ⟨⟨B,j,hj,e,by rw [he]; exact IsOpenImmersion.lift_fac ..⟩⟩

variable {u : k ⟶ A} {w : k ⟶ B}

def Infinitesimal (H : GroupLaw Y) (y : aff (du u) ⟶ Y) : Prop :=
  let _ := H (aff u)
  red u ≫ y = 0

namespace Origin

variable (o : Origin H) (hH : Pulls H)

lemma repr (y : aff (du u) ⟶ Y) (hy : Infinitesimal H y) (hH : Pulls H) :
    ∃ a : o.R ⟶ D A, Spec.map a ≫ o.j = y.left := by
  let _ := H (aff u)
  let _ := H (aff (𝟙 k))
  have h0 : Spec.map (o.e ≫ u) ≫ o.j = (0 : aff u ⟶ Y).left := by
    rw [Spec.map_comp,Category.assoc,o.he]
    exact congrArg (fun t => t.left) (pre_zero H hH (sc u (Category.id_comp u)))
  have _ := o.hj
  have hs : Set.range y.left ⊆ Set.range o.j := by
    apply (range_sc y).trans
    change red u ≫ y = 0 at hy
    rw [hy,← h0]
    rintro _ ⟨x,rfl⟩
    exact ⟨Spec.map (o.e ≫ u) x,rfl⟩
  obtain ⟨a,ha⟩ := Spec.map_surjective (IsOpenImmersion.lift o.j y.left hs)
  exact ⟨a,by rw [ha,IsOpenImmersion.lift_fac]⟩

def read (hH : Pulls H) (y : aff (du u) ⟶ Y) (hy : Infinitesimal H y) : o.R ⟶ D A :=
  Classical.choose (o.repr y hy hH)

lemma spec (hH : Pulls H) (y : aff (du u) ⟶ Y) (hy : Infinitesimal H y) :
    Spec.map (o.read hH y hy) ≫ o.j = y.left := Classical.choose_spec (o.repr y hy hH)

lemma read_map (hH : Pulls H) (f : A ⟶ B) (hf : u ≫ f = w) (y : aff (du u) ⟶ Y)
    (hy : Infinitesimal H y) (z : aff (du w) ⟶ Y) (hz : Infinitesimal H z)
    (he : extD f hf ≫ y = z) : o.read hH y hy ≫ mapD f = o.read hH z hz := by
  have _ := o.hj
  rw [← Spec.map_inj,← cancel_mono o.j,Spec.map_comp,Category.assoc,spec,spec]
  exact congrArg (fun t => t.left) he

lemma read_mod (hH : Pulls H) (y : aff (du u) ⟶ Y) (hy : Infinitesimal H y) :
    o.read hH y hy ≫ fst A = o.e ≫ u := by
  let _ := H (aff u)
  let _ := H (aff (𝟙 k))
  have _ := o.hj
  rw [← Spec.map_inj,← cancel_mono o.j,Spec.map_comp,Category.assoc,spec,
    Spec.map_comp,Category.assoc,o.he]
  exact congrArg (fun t => t.left) (show red u ≫ y =
    sc u (Category.id_comp u) ≫ (0 : aff (𝟙 k) ⟶ Y) from
      Eq.trans hy (pre_zero H hH (sc u (Category.id_comp u))).symm)

def coeff (hH : Pulls H) (y : aff (du u) ⟶ Y) (hy : Infinitesimal H y)
    (a : o.R) : A := (o.read hH y hy a : TrivSqZeroExt A A).snd

lemma coeff_map (hH : Pulls H) (f : A ⟶ B) (hf : u ≫ f = w) (y : aff (du u) ⟶ Y)
    (hy : Infinitesimal H y) (z : aff (du w) ⟶ Y) (hz : Infinitesimal H z)
    (he : extD f hf ≫ y = z) (a : o.R) :
    f (o.coeff hH y hy a) = o.coeff hH z hz a :=
  congrArg (fun t : o.R ⟶ D B => (t a : TrivSqZeroExt B B).snd)
    (o.read_map hH f hf y hy z hz he)

lemma coeff_ext (hH : Pulls H) (y z : aff (du u) ⟶ Y) (hy : Infinitesimal H y)
    (hz : Infinitesimal H z) (h : ∀ a, o.coeff hH y hy a = o.coeff hH z hz a) : y = z := by
  have he : o.read hH y hy = o.read hH z hz := by
    refine CommRingCat.hom_ext (RingHom.ext fun a => TrivSqZeroExt.ext ?_ (h a))
    exact congrArg (fun t : o.R ⟶ A => t a)
      ((o.read_mod hH y hy).trans (o.read_mod hH z hz).symm)
  apply Over.OverMorphism.ext
  rw [← o.spec hH y hy,← o.spec hH z hz,he]

end Origin
end
end MsfMerelDifferential
end

/- Conjectures.Erdos.MerelPoincareRetraction.D3 -/
section
namespace MsfMerelDifferential

open CategoryTheory AlgebraicGeometry MsfMerelProjNorm

noncomputable section
variable {k A B : CommRingCat.{0}} {u : k ⟶ A} {w : k ⟶ B}

structure Axis (u : k ⟶ A) where
  τ : A ⟶ D A
  base : u ≫ τ = du u
  proj : τ ≫ fst A = 𝟙 A

namespace Axis

def pt (a : Axis u) : aff (du u) ⟶ aff u := sc a.τ a.base

lemma red_pt (a : Axis u) : red u ≫ a.pt = 𝟙 _ := by
  apply Over.OverMorphism.ext
  change Spec.map (fst A) ≫ Spec.map a.τ = 𝟙 (Spec A)
  rw [← Spec.map_comp,a.proj,Spec.map_id]

def Ext (a : Axis u) (b : Axis w) (f : A ⟶ B) : Prop :=
  a.τ ≫ mapD f = f ≫ b.τ

lemma pt_ext {a : Axis u} {b : Axis w} {f : A ⟶ B} (hf : u ≫ f = w)
    (he : a.Ext b f) : extD f hf ≫ a.pt = b.pt ≫ sc f hf := by
  apply Over.OverMorphism.ext
  change Spec.map (mapD f) ≫ Spec.map a.τ = Spec.map b.τ ≫ Spec.map f
  rw [← Spec.map_comp,← Spec.map_comp,show a.τ ≫ mapD f = _ from he]

lemma exists_pt (p : aff (du u) ⟶ aff u) (hp : red u ≫ p = 𝟙 _) :
    ∃ a : Axis u, a.pt = p := by
  obtain ⟨t,ht⟩ := Spec.map_surjective p.left
  have hb : u ≫ t = du u := by
    rw [← Spec.map_inj,Spec.map_comp,ht]
    exact Over.w p
  have hr : t ≫ fst A = 𝟙 _ := by
    rw [← Spec.map_inj,Spec.map_comp,ht,Spec.map_id]
    exact congrArg (fun z : aff u ⟶ aff u => z.left) hp
  exact ⟨⟨t,hb,hr⟩,Over.OverMorphism.ext ht⟩

set_option maxHeartbeats 2000000 in
lemma extend {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (M : Submonoid R)
    [IsLocalization M S] {u : k ⟶ CommRingCat.of R} {w : k ⟶ CommRingCat.of S}
    (hf : u ≫ CommRingCat.ofHom (algebraMap R S) = w) (a : Axis u) :
    ∃ b : Axis w, a.Ext b (CommRingCat.ofHom (algebraMap R S)) := by
  let f := CommRingCat.ofHom (algebraMap R S)
  let g := a.τ ≫ mapD f
  have hq : g ≫ fst (CommRingCat.of S) = f := by
    unfold g
    rw [Category.assoc,map_fst,← Category.assoc,a.proj,Category.id_comp]
  have hm : ∀ r : M, IsUnit (g.hom r) := by
    intro r
    apply TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr
    change IsUnit ((g ≫ fst (CommRingCat.of S)) r)
    rw [hq]
    exact IsLocalization.map_units S r
  let h : CommRingCat.of S ⟶ D (CommRingCat.of S) :=
    CommRingCat.ofHom (IsLocalization.lift hm)
  have hfg : f ≫ h = g :=
    CommRingCat.hom_ext (RingHom.ext fun r => IsLocalization.lift_eq hm r)
  have hpr : h ≫ fst (CommRingCat.of S) = 𝟙 _ := by
    apply CommRingCat.hom_ext
    apply IsLocalization.ringHom_ext M
    have hπ : f ≫ h ≫ fst (CommRingCat.of S) = f ≫ 𝟙 _ := by
      rw [← Category.assoc,hfg,hq,Category.comp_id]
    exact congrArg CommRingCat.Hom.hom hπ
  have hbase : w ≫ h = du w := by
    change u ≫ f = w at hf
    rw [← hf,Category.assoc,hfg]
    unfold g
    rw [← Category.assoc,a.base]
    unfold du
    rw [Category.assoc,inc_map,Category.assoc]
  exact ⟨⟨h,hbase,hpr⟩,hfg.symm⟩

variable {X U Y : Over (Spec k)} {G : GroupLaw X}

lemma chart (hG : Pulls G) (d : Direction G) (j : aff u ⟶ X) [IsOpenImmersion j.left] :
    ∃ a : Axis u, a.pt ≫ j = shift d j := by
  have hred : red u ≫ shift d j = 𝟙 _ ≫ j := by rw [red_shift hG,Category.id_comp]
  obtain ⟨p,hp⟩ := op_lift j (red u) (cover A) _ _ hred
  have _ : Mono j := Over.mono_of_mono_left j
  have h : red u ≫ p = 𝟙 _ := by rw [← cancel_mono j,Category.assoc,hp,hred]
  obtain ⟨a,rfl⟩ := exists_pt p h
  exact ⟨a,hp⟩

lemma shift_pull (hG : Pulls G) (d : Direction G) {a : Axis u} {b : Axis w}
    {f : A ⟶ B} (hf : u ≫ f = w) (he : a.Ext b f) {x : aff u ⟶ X}
    (hx : a.pt ≫ x = shift d x) : b.pt ≫ sc f hf ≫ x = shift d (sc f hf ≫ x) := by
  rw [← Category.assoc,← pt_ext hf he,Category.assoc,hx,ext_shift hG]

def diff (a : Axis u) (H : GroupLaw Y) (y : aff u ⟶ Y) : aff (du u) ⟶ Y :=
  let _ := H (aff (du u))
  (a.pt ≫ y) - (lift₀ u ≫ y)

lemma red_diff (a : Axis u) (H : GroupLaw Y) (hH : Pulls H) (y : aff u ⟶ Y) :
    Infinitesimal H (a.diff H y) := by
  let _ : ∀ T, AddCommGroup (T ⟶ Y) := H
  unfold Infinitesimal diff
  rw [pre_sub H hH,← Category.assoc,red_pt,← Category.assoc _ (lift₀ u),red_lift,sub_self]

lemma diff_pull (H : GroupLaw Y) (hH : Pulls H) {a : Axis u} {b : Axis w}
    {f : A ⟶ B} (hf : u ≫ f = w) (he : a.Ext b f) (y : aff u ⟶ Y) :
    extD f hf ≫ a.diff H y = b.diff H (sc f hf ≫ y) := by
  let _ : ∀ T, AddCommGroup (T ⟶ Y) := H
  unfold diff
  rw [pre_sub H hH,← Category.assoc,pt_ext hf he,Category.assoc,
    ← Category.assoc _ (lift₀ u),ext_lift,Category.assoc]

lemma diff_grad (hG : Pulls G) (d : Direction G) (i : U ⟶ X) [IsOpenImmersion i.left]
    (H : GroupLaw Y) (F : U ⟶ Y) {a : Axis u} {x : aff u ⟶ U}
    (hx : a.pt ≫ x ≫ i = shift d (x ≫ i)) :
    a.diff H (x ≫ F) = grad d i H F hG x := by
  have _ : Mono i := Over.mono_of_mono_left i
  have hs : a.pt ≫ x = shifted d i hG x := by
    rw [← cancel_mono i,Category.assoc,hx,shifted_spec]
  unfold diff grad
  rw [← Category.assoc,hs]

end Axis
end
end MsfMerelDifferential
end

/- Conjectures.Erdos.MerelPoincareRetraction.Den -/
section
namespace MsfMerelAffine

variable (A : Type) [CommRing A] {K : Type} [Field K] [Algebra A K]

noncomputable def den (y : K) : Ideal A :=
  (LinearMap.range (Algebra.linearMap A K)).comap (LinearMap.toSpanSingleton A K y)

lemma den_mem {y : K} {a : A} :
    a ∈ den A y ↔ ∃ b : A, algebraMap A K b = algebraMap A K a * y := by
  change (∃ b : A, algebraMap A K b = a • y) ↔ _
  rw [Algebra.smul_def]

variable [IsNoetherianRing A]

lemma pole {x : K} (hx : ¬ ∃ a : A, algebraMap A K a = x) :
    ∃ y : K, (¬ ∃ a : A, algebraMap A K a = y) ∧
      den A x ≤ den A y ∧ (den A y).IsPrime := by
  let P : Set (Ideal A) := {I | ∃ y : K, (¬ ∃ a : A, algebraMap A K a = y) ∧
    den A x ≤ den A y ∧ den A y = I}
  have hh := (set_has_maximal_iff_noetherian.mpr (inferInstance : IsNoetherian A A))
    P ⟨den A x,x,hx,le_rfl,rfl⟩
  obtain ⟨I,⟨y,hy,hxy,rfl⟩,hm⟩ := hh
  refine ⟨y,hy,hxy,⟨?_,?_⟩⟩
  · intro he
    have hh : (1 : A) ∈ den A y := by rw [he]; exact Submodule.mem_top
    apply hy
    simpa only [map_one,one_mul] using (den_mem A).mp hh
  · intro a b hab
    by_cases ha : a ∈ den A y
    · exact Or.inl ha
    right
    let z := algebraMap A K a * y
    have hz : ¬ ∃ c : A, algebraMap A K c = z := fun h => ha ((den_mem A).mpr h)
    have hle : den A y ≤ den A z := by
      intro c hc
      obtain ⟨d,hd⟩ := (den_mem A).mp hc
      apply (den_mem A).mpr
      refine ⟨a*d,?_⟩
      rw [map_mul,hd]
      dsimp only [z]
      ring
    have hb : b ∈ den A z := by
      obtain ⟨c,hc⟩ := (den_mem A).mp hab
      apply (den_mem A).mpr
      refine ⟨c,?_⟩
      rw [hc,map_mul]
      dsimp only [z]
      ring
    have he := hle.eq_or_lt.resolve_right (hm (den A z) ⟨z,hz,hxy.trans hle,rfl⟩)
    exact he.symm ▸ hb

variable [IsDomain A] [IsFractionRing A K]

lemma nonstable [IsIntegrallyClosed A] {y : K}
    (hy : ¬ ∃ a : A, algebraMap A K a = y) :
    ∃ a ∈ den A y, ∃ b : A, b ∉ den A y ∧
      algebraMap A K b = algebraMap A K a * y := by
  by_contra he
  obtain ⟨b,a,ha,h⟩ := IsFractionRing.div_surjective A y
  have ha' := IsLocalization.map_units K (⟨a,ha⟩ : nonZeroDivisors A)
  have hma : a ∈ den A y :=
    (den_mem A).mpr ⟨b, ((div_eq_iff ha'.ne_zero).mp h).trans (mul_comm _ _)⟩
  apply hy
  apply IsIntegrallyClosed.algebraMap_eq_of_integral
  apply IsAlmostIntegral.isIntegral
  have ih (n : ℕ) : ∃ c ∈ den A y, algebraMap A K c = algebraMap A K a * y ^ n := by
    induction n with
    | zero => exact ⟨a,hma,by rw [pow_zero,mul_one]⟩
    | succ n ih =>
      obtain ⟨c,hc,h'⟩ := ih
      obtain ⟨d,hd⟩ := (den_mem A).mp hc
      refine ⟨d,?_,by rw [hd,h',pow_succ,mul_assoc]⟩
      by_contra hn
      exact he ⟨c,hc,d,hn,hd⟩
  refine ⟨a,ha,fun n => ?_⟩
  obtain ⟨c,_,hc⟩ := ih n
  exact ⟨c,by rw [Algebra.smul_def]; exact hc⟩

end MsfMerelAffine
end

/- Conjectures.Erdos.MerelPoincareRetraction.Normal -/
section
namespace MsfMerelAffine

open IsLocalRing

variable (A : Type) [CommRing A] [IsNoetherianRing A]

lemma noetherian_at (p : Ideal A) [p.IsPrime] (B : Type) [CommRing B] [Algebra A B]
    [IsLocalization.AtPrime B p] : IsNoetherianRing B := by
  classical
  apply (isNoetherianRing_iff_ideal_fg B).mpr
  intro I
  obtain ⟨s,hs⟩ := (I.under A).fg_of_isNoetherianRing
  refine ⟨s.image (algebraMap A B),?_⟩
  rw [Finset.coe_image,← Ideal.map_span,show Ideal.span (↑s : Set A) = I.under A from hs,
    IsLocalization.map_under p.primeCompl]

variable {K : Type} [Field K] [Algebra A K] [IsDomain A] [IsFractionRing A K]
    [IsIntegrallyClosed A]

lemma valuation_at {y : K} (hy : ¬ ∃ a : A, algebraMap A K a = y)
    [hI : (den A y).IsPrime]
    (B : Type) [CommRing B] [Algebra A B] [IsDomain B]
    [IsLocalization.AtPrime B (den A y)] : ValuationRing B := by
  have _ : IsLocalRing B := IsLocalization.AtPrime.isLocalRing B (den A y)
  have _ : IsNoetherianRing B := noetherian_at A (den A y) B
  obtain ⟨a,ha,b,hb,he⟩ := nonstable A hy
  have hunit : IsUnit (algebraMap A B b) :=
    IsLocalization.map_units B (⟨b,hb⟩ : (den A y).primeCompl)
  obtain ⟨u,hu⟩ := isUnit_iff_exists_inv.mp hunit
  apply ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain B).out 5 2).mp
  have hp : maximalIdeal B = Ideal.span {algebraMap A B a} := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (den A y) B]
    apply le_antisymm _ ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_map_of_mem _ ha))
    apply Ideal.map_le_iff_le_comap.mpr
    intro c hc
    obtain ⟨d,hd⟩ := (den_mem A).mp hc
    have hs : c * b = a * d := by
      apply IsFractionRing.injective A K
      rw [map_mul,map_mul,he,hd]
      ring
    rw [Ideal.mem_comap,Ideal.mem_span_singleton]
    refine ⟨algebraMap A B d * u,?_⟩
    rw [← mul_assoc,← map_mul,← hs,map_mul,mul_assoc,hu,mul_one]
  rw [hp]
  infer_instance

/-- The intersection test at only principal-maximal localizations.
It does not assume that the whole affine coordinate ring is factorial. -/
lemma normal_test (x : K)
    (h : ∀ (p : Ideal A) [p.IsPrime],
      let B := Localization.subalgebra.ofField K p.primeCompl p.primeCompl_le_nonZeroDivisors
      ValuationRing B → x ∈ B) : ∃ a : A, algebraMap A K a = x := by
  by_contra hx
  obtain ⟨y,hy,hxy,hi⟩ := pole A hx
  let p := den A y
  let B := Localization.subalgebra.ofField K p.primeCompl p.primeCompl_le_nonZeroDivisors
  have hm : x ∈ B := h p (valuation_at A hy B)
  have hu : ∃ (a s : A), s ∈ p.primeCompl ∧
      x = algebraMap A K a * (algebraMap A K s)⁻¹ := by
    obtain ⟨a,s,hs,e⟩ := hm
    exact ⟨a,s,hs,e⟩
  obtain ⟨a,s,hs,he⟩ := hu
  apply hs
  apply hxy
  apply (den_mem A).mpr
  have hn := (IsLocalization.map_units K
    (⟨s,p.primeCompl_le_nonZeroDivisors hs⟩ : nonZeroDivisors A)).ne_zero
  refine ⟨a,?_⟩
  rw [he,mul_left_comm,mul_inv_cancel₀ hn,mul_one]

end MsfMerelAffine
end

/- Conjectures.Erdos.MerelPoincareRetraction.D4 -/
section
namespace MsfMerelDifferential

open CategoryTheory AlgebraicGeometry MsfMerelProjNorm
open scoped nonZeroDivisors

noncomputable section

variable {k : CommRingCat.{0}} {X U Y : Over (Spec k)} {G : GroupLaw X} {H : GroupLaw Y}
    {B K : Type} [Field K] [CommRing B] [IsDomain B] [Algebra B K] [IsFractionRing B K]

abbrev ar (R S : Type) [CommRing R] [CommRing S] [Algebra R S] :
    CommRingCat.of R ⟶ CommRingCat.of S := CommRingCat.ofHom (algebraMap R S)

lemma proper_lift [ValuationRing B] [IsProper Y.hom]
    {w : k ⟶ CommRingCat.of B} {κ : k ⟶ CommRingCat.of K}
    (hg : w ≫ ar B K = κ) (x : aff κ ⟶ Y) :
    ∃ y : aff w ⟶ Y, sc (ar B K) hg ≫ y = x := by
  have hu : UniversallyClosed Y.hom := inferInstance
  rw [UniversallyClosed.eq_valuativeCriterion] at hu
  let s : ValuativeCommSq Y.hom := {
    R := B
    K := K
    i₁ := x.left
    i₂ := Spec.map w
    commSq := ⟨by
      change x.left ≫ Y.hom = Spec.map (ar B K) ≫ Spec.map w
      rw [← Spec.map_comp,hg]
      exact Over.w x⟩ }
  have hl : s.commSq.HasLift := hu.1 s
  exact ⟨Over.homMk s.commSq.lift s.commSq.fac_right,
    Over.OverMorphism.ext s.commSq.fac_left⟩

variable (hG : Pulls G) (d : Direction G)
    (i : U ⟶ X) [IsOpenImmersion i.left] (o : Origin H) (hH : Pulls H) (F : U ⟶ Y)

def coef {A : CommRingCat.{0}} {u : k ⟶ A} (hG : Pulls G) (hH : Pulls H)
    (x : aff u ⟶ U) (z : o.R) : A :=
  o.coeff hH (grad d i H F hG x) (red_grad d i H hH F hG x) z

lemma coef_map {A C : CommRingCat.{0}} {u : k ⟶ A} {v : k ⟶ C}
    (hG : Pulls G) (hH : Pulls H) (f : A ⟶ C) (hf : u ≫ f = v)
    (x : aff u ⟶ U) (z : o.R) :
    f (coef d i o F hG hH x z) = coef d i o F hG hH (sc f hf ≫ x) z :=
  o.coeff_map hH f hf _ _ _ _ (ext_grad d i H hH F hG f hf x) z

lemma coef_val [ValuationRing B] [IsProper Y.hom] {w : k ⟶ CommRingCat.of B}
    {κ : k ⟶ CommRingCat.of K} (hG : Pulls G) (hH : Pulls H)
    (hg : w ≫ ar B K = κ) (x : aff κ ⟶ U) (b : Axis w)
    (hx : ∃ y : aff w ⟶ X, sc (ar B K) hg ≫ y = x ≫ i ∧
      b.pt ≫ y = shift d y) (z : o.R) :
    ∃ t : B, algebraMap B K t = coef d i o F hG hH x z := by
  obtain ⟨y,hy,hb⟩ := hx
  obtain ⟨c,hc⟩ := Axis.extend B⁰ hg b
  obtain ⟨r,hr⟩ := proper_lift hg (x ≫ F)
  refine ⟨o.coeff hH (b.diff H r) (b.red_diff H hH r) z,?_⟩
  have he : extD (ar B K) hg ≫ b.diff H r = grad d i H F hG x := by
    rw [Axis.diff_pull H hH hg hc,hr]
    apply Axis.diff_grad hG
    rw [← hy]
    exact Axis.shift_pull hG d hg hc hb
  exact o.coeff_map hH (ar B K) hg _ _ _ _ he z

set_option maxHeartbeats 1700000 in
lemma coef_chart [IsProper Y.hom] {A : Type} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [IsIntegrallyClosed A] [Algebra A K] [IsFractionRing A K]
    {u : k ⟶ CommRingCat.of A} {κ : k ⟶ CommRingCat.of K}
    (hG : Pulls G) (hH : Pulls H) (x : aff κ ⟶ U)
    (j : aff u ⟶ X) [IsOpenImmersion j.left] (hf : u ≫ ar A K = κ)
    (hx : sc (ar A K) hf ≫ j = x ≫ i) (z : o.R) :
    ∃ a : A, algebraMap A K a = coef d i o F hG hH x z := by
  obtain ⟨a,ha⟩ := Axis.chart hG d j
  apply MsfMerelAffine.normal_test A
  intro p hp
  let C := Localization.subalgebra.ofField K p.primeCompl p.primeCompl_le_nonZeroDivisors
  change ValuationRing C → _ ∈ C
  intro hv
  let w := u ≫ ar A C
  have he : ar A C ≫ ar C K = ar A K :=
    CommRingCat.hom_ext (RingHom.ext fun _ => rfl)
  have hg : w ≫ ar C K = κ := by unfold w; rw [Category.assoc,he,hf]
  obtain ⟨b,hb⟩ := Axis.extend p.primeCompl (w := w) rfl a
  have hxy : sc (ar C K) hg ≫ sc (ar A C) (u := u) rfl ≫ j = x ≫ i := by
    rw [← Category.assoc,sc_comp]
    have hsc : sc (ar A C ≫ ar C K) (u := u) (v := κ)
        (by rw [he,hf]) = sc (ar A K) hf := by
      apply Over.OverMorphism.ext
      exact congrArg (fun q : CommRingCat.of A ⟶ CommRingCat.of K => Spec.map q) he
    rw [hsc,hx]
  obtain ⟨r,hr⟩ := coef_val d i o F hG hH hg x b
    ⟨_,hxy,Axis.shift_pull hG d rfl hb ha⟩ z
  change (r : K) = _ at hr
  rw [← hr]
  exact r.property

end
end MsfMerelDifferential
end

/- Conjectures.Erdos.MerelPoincareRetraction.T3 -/
section
namespace MsfMerelDifferential.Trace

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MsfMerelProjNorm TopologicalSpace

noncomputable section

open IsLocalRing

variable {k E K : Type} [Field k] [Field E] [Field K]
    {X Y : Over (Spec (CommRingCat.of k))}

lemma residue_in (V : ValuationSubring E) (z : X.left)
    (r : X.left.residueField z ⟶ CommRingCat.of E)
    (f : Spec (CommRingCat.of V) ⟶ X.left)
    (hc : f (closedPoint V) = z)
    (h : Spec.map (ar V E) ≫ f = Spec.map r ≫ X.left.fromSpecResidueField z) :
    ∀ y, r y ∈ V := by
  obtain ⟨t,ht⟩ := through_stalk X.left z f hc
  rw [← ht,← Category.assoc,← Spec.map_comp,
    Scheme.fromSpecResidueField,← Category.assoc,← Spec.map_comp] at h
  have he : t ≫ ar V E = X.left.residue z ≫ r :=
    Spec.map_inj.mp ((cancel_mono _).mp h)
  intro y
  obtain ⟨b,rfl⟩ := X.left.residue_surjective z y
  have h₁ : (t b : V).val = r (X.left.residue z b) :=
    congrArg (fun j => j b) he
  rw [← h₁]
  exact (t b).property

variable [IsIntegral X.left]

lemma local_candidate {B : Type} [CommRing B] [IsLocalRing B]
    (G : GroupLaw X) (hG : Pulls G) (i : Y ⟶ X)
    {u : CommRingCat.of k ⟶ CommRingCat.of B}
    (x : aff u ⟶ X) (hx : center x = genericPoint X.left) (y : aff u ⟶ Y) :
    let _ := G (aff u)
    center (x - y ≫ i) ∈ candidates G i := by
  let _ : ∀ T, AddCommGroup (T ⟶ X) := G
  let L := ResidueField B
  let t : CommRingCat.of B ⟶ CommRingCat.of L := CommRingCat.ofHom (residue B)
  let a := sc t (u := u) rfl
  have hc : Spec.map t (closedPoint L) = closedPoint B :=
    IsLocalRing.PrimeSpectrum.comap_residue _ _
  refine ⟨L,inferInstance,u ≫ t,a ≫ x,a ≫ y,
    (centered t (u := u) rfl x hc).trans hx,?_⟩
  have he := centered t (u := u) rfl (x - y ≫ i) hc
  rw [pre_sub G hG,← Category.assoc] at he
  exact he

set_option maxHeartbeats 1800000 in
lemma minimal_integral [IsProper Y.hom]
    (G : GroupLaw X) (hG : Pulls G) (i : Y ⟶ X) (z : X.left)
    (hm : ∀ y ∈ candidates G i, z ⤳ y → y = z)
    {κ : CommRingCat.of k ⟶ CommRingCat.of K} (x : aff κ ⟶ X)
    (hx : center x = genericPoint X.left)
    {u : CommRingCat.of k ⟶ CommRingCat.of E}
    (a : CommRingCat.of K ⟶ CommRingCat.of E) (ha : κ ≫ a = u)
    (r : X.left.residueField z ⟶ CommRingCat.of E)
    (y : aff u ⟶ Y)
    (h : let _ := G (aff u)
      (sc a ha ≫ x - y ≫ i).left = Spec.map r ≫ X.left.fromSpecResidueField z)
    (V : ValuationSubring E) (hV : ∀ b : K, a b ∈ V) :
    ∀ b, r b ∈ V := by
  let _ : ∀ T, AddCommGroup (T ⟶ X) := G
  let a₀ : CommRingCat.of K ⟶ CommRingCat.of V :=
    CommRingCat.ofHom (a.hom.codRestrict V.toSubring hV)
  let w := κ ≫ a₀
  have hw : w ≫ ar V E = u := by
    unfold w
    rw [Category.assoc,show a₀ ≫ ar V E = a from rfl,ha]
  let x₀ := sc a₀ (u := κ) rfl ≫ x
  obtain ⟨y₀,hy₀⟩ := proper_lift hw y
  have hx₀ : sc (ar V E) hw ≫ x₀ = sc a ha ≫ x := by
    unfold x₀
    rw [← Category.assoc,sc_comp]
    rfl
  let f := x₀ - y₀ ≫ i
  have hf : sc (ar V E) hw ≫ f = sc a ha ≫ x - y ≫ i := by
    unfold f
    rw [pre_sub G hG,hx₀,← Category.assoc,hy₀]
  have hf' : Spec.map (ar V E) ≫ f.left = Spec.map r ≫ X.left.fromSpecResidueField z :=
    (congrArg (fun g => g.left) hf).trans h
  have hz : center (sc (ar V E) hw ≫ f) = z := by
    change (Spec.map (ar V E) ≫ f.left) (closedPoint E) = z
    rw [hf']
    exact X.left.fromSpecResidueField_apply z (Spec.map r (closedPoint E))
  have h₀ : center x₀ = genericPoint X.left := (field_center a₀ (u := κ) rfl x).trans hx
  apply residue_in (X := X) V z r f.left _ hf'
  apply hm (center f) (local_candidate G hG i x₀ h₀ y₀)
  rw [← hz]
  exact specializes_center (ar V E) hw f

end
end MsfMerelDifferential.Trace
end

/- Conjectures.Erdos.MerelPoincareRetraction.T0 -/
section
namespace MsfMerelDifferential.Trace

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MsfMerelProjNorm TopologicalSpace

noncomputable section

variable {K E D₀ Ω : Type} [Field K] [Field E] [Field D₀] [Field Ω]

lemma epi_field (F E : Type) [Field F] [Field E] [Algebra F E]
    (h : Epi (CommRingCat.ofHom (algebraMap F E))) : Function.Surjective (algebraMap F E) := by
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one F (one_ne_zero : (1:E) ≠ 0)
  intro x
  refine ⟨l x,?_⟩
  have ht := (Algebra.isEpi_iff_forall_one_tmul_eq F E).mp
    (CommRingCat.epi_iff_epi.mp h) x
  have hm := congrArg (fun t => TensorProduct.lid F E
    (TensorProduct.map l (LinearMap.id : E →ₗ[F] E) t)) ht
  simpa only [TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.lid_tmul,
    hl, Algebra.smul_def, map_one, one_mul, mul_one] using hm.symm

def Together (u : CommRingCat.of K ⟶ CommRingCat.of E)
    (v : CommRingCat.of D₀ ⟶ CommRingCat.of E) : Prop :=
  ∀ {A : CommRingCat.{0}} (f g : CommRingCat.of E ⟶ A),
    u ≫ f = u ≫ g → v ≫ f = v ≫ g → f = g

lemma algebraic_joint (u : CommRingCat.of K ⟶ CommRingCat.of E)
    (v : CommRingCat.of D₀ ⟶ CommRingCat.of E) (h : Together u v)
    (hv : ∀ V : ValuationSubring E, (∀ x : K, u x ∈ V) → ∀ y : D₀, v y ∈ V) :
    let _ := u.hom.toAlgebra; Algebra.IsAlgebraic K E := by
  let _ := u.hom.toAlgebra
  let F := algebraicClosure K E
  let e : K ≃+* u.hom.range := RingEquiv.ofBijective u.hom.rangeRestrict
    ⟨fun _ _ h => u.hom.injective (congrArg Subtype.val h),fun y => by
      obtain ⟨x,hx⟩ := y.property; exact ⟨x,Subtype.ext hx⟩⟩
  have hd (y : D₀) : v y ∈ F := by
    have hi : IsIntegral u.hom.range (v y) := integral_by_tests _ _ fun V hV =>
      hv V (fun x => hV ⟨x,rfl⟩) y
    exact mem_algebraicClosure_iff'.mpr
      ((e.isIntegral_iff (S := E) (RingHom.ext fun _ => rfl) (v y)).mpr hi)
  let d : CommRingCat.of D₀ ⟶ CommRingCat.of F :=
    CommRingCat.ofHom (v.hom.codRestrict F.toSubring hd)
  have hep : Epi (CommRingCat.ofHom (algebraMap F E)) := by
    refine ⟨fun {A} f g he => h f g ?_ ?_⟩
    · exact congrArg (fun c => CommRingCat.ofHom (algebraMap K F) ≫ c) he
    · exact congrArg (fun c => d ≫ c) he
  refine ⟨fun x => mem_algebraicClosure_iff.mp ?_⟩
  obtain ⟨t,rfl⟩ := epi_field F E hep x
  exact t.property

lemma finite_embeddings [Algebra K E] [Algebra.IsAlgebraic K E]
    [Algebra K Ω] [IsAlgClosed Ω] [Algebra.EssFiniteType K E] :
    Finite (E →ₐ[K] Ω) := by
  classical
  let I := Algebra.EssFiniteType.finset K E
  let A (x : I) := Set.range (fun f : E →ₐ[K] Ω => f x.val)
  have h (x : I) : (A x).Finite := by
    unfold A
    rw [Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly]
    exact Polynomial.rootSet_finite _ _
  let _ (x : I) : Finite (A x) := h x
  let c : (E →ₐ[K] Ω) → ∀ x : I, A x := fun f x => ⟨f x.val, f, rfl⟩
  apply Finite.of_injective c
  intro f g hfg
  apply Algebra.EssFiniteType.algHom_ext
  intro x hx
  exact congrArg Subtype.val (congrFun hfg ⟨x,hx⟩)

end
end MsfMerelDifferential.Trace
end

/- Conjectures.Erdos.MerelPoincareRetraction.D7 -/
section
namespace MsfMerelDifferential.BC

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MsfMerelProjNorm

noncomputable section
variable {S D : Scheme.{0}} (X : Over S) (i : D ⟶ S)

abbrev res (T : Over D) : Over S := Over.mk (T.hom ≫ i)

abbrev liftMap {T Z : Over D} (a : T ⟶ Z) : res i T ⟶ res i Z :=
  Over.homMk a.left (by
    change a.left ≫ Z.hom ≫ i = T.hom ≫ i
    rw [← Category.assoc, Over.w])

abbrev apex (T : Over D) : res i T ⟶ Over.mk i :=
  Over.homMk T.hom rfl

abbrev base : Over D := Over.mk (pullback.snd X.hom i)

instance baseIsProper [IsProper X.hom] : IsProper (base X i).hom :=
  MorphismProperty.of_isPullback (P := @IsProper) (IsPullback.of_hasPullback X.hom i)
    ‹IsProper X.hom›

instance baseSmooth [Smooth X.hom] : Smooth (base X i).hom :=
  MorphismProperty.of_isPullback (P := @Smooth) (IsPullback.of_hasPullback X.hom i)
    ‹Smooth X.hom›

instance baseGeometricallyConnected [GeometricallyConnected X.hom] : GeometricallyConnected (base X i).hom :=
  MorphismProperty.of_isPullback (P := @GeometricallyConnected) (IsPullback.of_hasPullback X.hom i)
    ‹GeometricallyConnected X.hom›

instance baseLocallyOfFiniteType [LocallyOfFiniteType X.hom] : LocallyOfFiniteType (base X i).hom :=
  MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) (IsPullback.of_hasPullback X.hom i)
    ‹LocallyOfFiniteType X.hom›

def compEquiv (T : Over D) :
    (T ⟶ base X i) ≃ (res i T ⟶ X) where
  toFun x := Over.homMk (x.left ≫ pullback.fst X.hom i) (by
    change (x.left ≫ pullback.fst X.hom i) ≫ X.hom = T.hom ≫ i
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact congrArg (fun l => l ≫ i) (Over.w x))
  invFun u := Over.homMk (pullback.lift u.left T.hom (Over.w u)) (pullback.lift_snd _ _ _)
  left_inv x := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · exact pullback.lift_fst _ _ _
    · exact (pullback.lift_snd _ _ _).trans (Over.w x).symm
  right_inv u := Over.OverMorphism.ext (pullback.lift_fst _ _ _)

abbrev law (G : GroupLaw X) : GroupLaw (base X i) :=
  fun T => (compEquiv X i T).addCommGroup

variable {X} {T Z : Over D} {U Y : Over S}

def addEquiv (G : GroupLaw X) (T : Over D) :
    let _ := law X i G T
    let _ := G (res i T)
    (T ⟶ base X i) ≃+ (res i T ⟶ X) := by
  let _ := G (res i T)
  exact (compEquiv X i T).addEquiv

lemma natE (u : T ⟶ Z) (z : Z ⟶ base X i) :
    compEquiv X i T (u ≫ z) = liftMap i u ≫ compEquiv X i Z z :=
  Over.OverMorphism.ext (Category.assoc u.left z.left (pullback.fst X.hom i))

lemma pulls (G : GroupLaw X) (hG : Pulls G) : Pulls (law X i G) := by
  let _ : ∀ T, AddCommGroup (T ⟶ base X i) := law X i G
  let _ : ∀ T, AddCommGroup (T ⟶ X) := G
  intro P Q u x y
  apply (addEquiv i G P).injective
  change addEquiv i G P (u ≫ (x+y)) = addEquiv i G P (u ≫ x + u ≫ y)
  have e (z : Q ⟶ base X i) :
      addEquiv i G P (u ≫ z) = liftMap i u ≫ addEquiv i G Q z := natE i u z
  rw [map_add,e,e,e,map_add,pre_add G hG]

def act (f : U ⟶ X) : base U i ⟶ base X i :=
  (compEquiv X i _).symm (compEquiv U i _ (𝟙 _) ≫ f)

lemma act_app (f : U ⟶ X) (x : T ⟶ base U i) :
    compEquiv X i T (x ≫ act i f) = compEquiv U i T x ≫ f := by
  rw [natE,act,Equiv.apply_symm_apply,← Category.assoc,← natE,Category.comp_id]

lemma square (f : U ⟶ X) :
    IsPullback (pullback.fst U.hom i) (act i f).left f.left (pullback.fst X.hom i) := by
  have h : pullback.fst U.hom i ≫ f.left = (act i f).left ≫ pullback.fst X.hom i :=
    by
      have h := act_app i f (𝟙 _)
      rw [Category.id_comp] at h
      have e := congrArg (fun l => l.left) h.symm
      change (𝟙 _ ≫ pullback.fst U.hom i) ≫ f.left = _ at e
      rw [Category.id_comp] at e
      exact e
  refine IsPullback.of_bot ?_ h (IsPullback.of_hasPullback X.hom i)
  change IsPullback (pullback.fst U.hom i) ((act i f).left ≫ (base X i).hom)
    (f.left ≫ X.hom) i
  rw [Over.w,Over.w]
  exact IsPullback.of_hasPullback _ _

lemma act_open (f : U ⟶ X) [IsOpenImmersion f.left] :
    IsOpenImmersion (act i f).left :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion) (square i f) inferInstance

lemma act_closed (f : U ⟶ X) [IsClosedImmersion f.left] :
    IsClosedImmersion (act i f).left :=
  MorphismProperty.of_isPullback (P := @IsClosedImmersion) (square i f) inferInstance

end
end MsfMerelDifferential.BC
end

/- Conjectures.Erdos.MerelPoincareRetraction.T4 -/
section
namespace MsfMerelDifferential.Trace

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MsfMerelProjNorm TopologicalSpace

noncomputable section

open BC

variable {k L A : CommRingCat.{0}} {Y : Over (Spec k)}

abbrev Fiber (Y : Over (Spec k)) (δ : k ⟶ L) :=
  res (Spec.map δ) (base Y (Spec.map δ))

abbrev coord (Y : Over (Spec k)) (δ : k ⟶ L) : Fiber Y δ ⟶ Y :=
  Over.homMk (pullback.fst Y.hom (Spec.map δ)) pullback.condition

abbrev stem (Y : Over (Spec k)) (δ : k ⟶ L) : Fiber Y δ ⟶ aff δ :=
  apex (Spec.map δ) _

def pair {T : Over (Spec k)} {δ : k ⟶ L} (j : T ⟶ aff δ) (y : T ⟶ Y) :
    T ⟶ Fiber Y δ :=
  Over.homMk (pullback.lift y.left j.left ((Over.w y).trans (Over.w j).symm)) (by
    change pullback.lift _ _ _ ≫ pullback.snd _ _ ≫ Spec.map δ = _
    rw [← Category.assoc,pullback.lift_snd]
    exact Over.w j)

lemma coord_pair {T : Over (Spec k)} {δ : k ⟶ L} (j : T ⟶ aff δ) (y : T ⟶ Y) :
    pair j y ≫ coord Y δ = y :=
  Over.OverMorphism.ext (pullback.lift_fst ..)

lemma stem_pair {T : Over (Spec k)} {δ : k ⟶ L} (j : T ⟶ aff δ) (y : T ⟶ Y) :
    pair j y ≫ stem Y δ = j :=
  Over.OverMorphism.ext (pullback.lift_snd ..)

lemma fiber_ext {T : Over (Spec k)} {δ : k ⟶ L} {p q : T ⟶ Fiber Y δ}
    (h₁ : p ≫ coord Y δ = q ≫ coord Y δ) (h₂ : p ≫ stem Y δ = q ≫ stem Y δ) :
    p = q := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · exact congrArg (fun t => t.left) h₁
  · exact congrArg (fun t => t.left) h₂

lemma stem_generic (Y : Over (Spec k)) (δ : k ⟶ L) [IsIntegral (Fiber Y δ).left] :
    ∃ (v : L ⟶ (Fiber Y δ).left.functionField) (p : aff (δ ≫ v) ⟶ Fiber Y δ),
      Generic p ∧ p ≫ stem Y δ = sc v (u := δ) rfl ∧
      Spec.map v = (Fiber Y δ).left.fromSpecStalk (genericPoint (Fiber Y δ).left) ≫
        (base Y (Spec.map δ)).hom := by
  have _ : IsIntegral (base Y (Spec.map δ)).left := inferInstanceAs (IsIntegral (Fiber Y δ).left)
  obtain ⟨v,p,hp⟩ := generic_exists (X := base Y (Spec.map δ))
  let q : aff (δ ≫ v) ⟶ Fiber Y δ := Over.homMk p.left (by
    change p.left ≫ (base Y (Spec.map δ)).hom ≫ Spec.map δ = Spec.map (δ ≫ v)
    rw [← Category.assoc,Over.w,Spec.map_comp]
    rfl)
  have he : q.left = p.left := rfl
  refine ⟨v,q,he.trans hp,Over.OverMorphism.ext ?_,?_⟩
  · change q.left ≫ _ = Spec.map v
    rw [he]
    exact Over.w p
  · unfold Generic at hp
    exact (Over.w p).symm.trans (congrArg (fun f => f ≫ (base Y (Spec.map δ)).hom) hp)

lemma generic_image {U X : Scheme.{0}} [IsIntegral U] [IsIntegral X]
    (f : U ⟶ X) {t : U} (h : f t = genericPoint X) :
    f (genericPoint U) = genericPoint X := by
  have hs := (genericPoint_specializes t).map f.continuous
  rw [h] at hs
  exact (hs.antisymm (genericPoint_specializes _)).eq

lemma sc_ext {u : k ⟶ L} {w : k ⟶ A} (a b : L ⟶ A)
    (ha : u ≫ a = w) (hb : u ≫ b = w) (h : sc a ha = sc b hb) : a = b :=
  Spec.map_inj.mp (congrArg (fun x => x.left) h)

end
end MsfMerelDifferential.Trace
end

/- Conjectures.Erdos.MerelPoincareRetraction.T5 -/
section
namespace MsfMerelDifferential.Trace

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MsfMerelProjNorm TopologicalSpace

noncomputable section

variable {k L K : Type} [Field k] [Field L] [Field K]
    {X Y : Over (Spec (CommRingCat.of k))}
    {κ : CommRingCat.of k ⟶ CommRingCat.of K} {δ : CommRingCat.of k ⟶ CommRingCat.of L}
    [IsIntegral (Fiber Y δ).left]

lemma joint_generic (G : GroupLaw X) (hG : Pulls G) (i : Y ⟶ X) [Mono i]
    (ζ : aff δ ⟶ X) (x : aff κ ⟶ X)
    {v : CommRingCat.of L ⟶ (Fiber Y δ).left.functionField}
    {p : aff (δ ≫ v) ⟶ Fiber Y δ} (hp : Generic p)
    (hs : p ≫ stem Y δ = sc v (u := δ) rfl)
    (a : CommRingCat.of K ⟶ (Fiber Y δ).left.functionField)
    (ha : κ ≫ a = δ ≫ v)
    (he : let _ := G (aff (δ ≫ v))
      sc a ha ≫ x = sc v (u := δ) rfl ≫ ζ + p ≫ coord Y δ ≫ i) :
    Together (K := K) (E := (Fiber Y δ).left.functionField) (D₀ := L) a v := by
  let _ : ∀ T, AddCommGroup (T ⟶ X) := G
  intro A f g h₁ h₂
  let u := δ ≫ v
  have hu : u ≫ g = u ≫ f := by unfold u; rw [Category.assoc,Category.assoc,h₂]
  let b := sc f (u := u) rfl
  let c := sc g hu
  have h₃ : b ≫ sc v (u := δ) rfl = c ≫ sc v (u := δ) rfl :=
    Over.OverMorphism.ext (by
      change Spec.map f ≫ Spec.map v = Spec.map g ≫ Spec.map v
      rw [← Spec.map_comp,← Spec.map_comp,h₂])
  have h₄ : b ≫ sc a ha = c ≫ sc a ha :=
    Over.OverMorphism.ext (by
      change Spec.map f ≫ Spec.map a = Spec.map g ≫ Spec.map a
      rw [← Spec.map_comp,← Spec.map_comp,h₁])
  have h₅ : b ≫ sc a ha ≫ x = c ≫ sc a ha ≫ x := by
    rw [← Category.assoc b,h₄,Category.assoc c]
  rw [he,pre_add G hG,pre_add G hG,← Category.assoc b _ ζ,
    ← Category.assoc c _ ζ,h₃] at h₅
  have h₆ : b ≫ p = c ≫ p := by
    apply fiber_ext
    · rw [← cancel_mono i]
      simpa only [Category.assoc] using add_left_cancel h₅
    · rw [Category.assoc b,Category.assoc c,hs,h₃]
  have h₇ : Spec.map f ≫ p.left = Spec.map g ≫ p.left := congrArg (fun e => e.left) h₆
  unfold Generic at hp
  rw [hp] at h₇
  exact Spec.map_inj.mp ((cancel_mono _).mp h₇)

variable [IsIntegral X.left]

lemma meets_generic (G : GroupLaw X) (hG : Pulls G) (i : Y ⟶ X)
    (ζ : aff δ ⟶ X)
    {u : CommRingCat.of k ⟶ CommRingCat.of K}
    (x : aff u ⟶ X) (y : aff u ⟶ Y)
    (hx : center x = genericPoint X.left)
    (j : aff u ⟶ aff δ)
    (hj : let _ := G (aff u); j ≫ ζ = x - y ≫ i) :
    let _ := G (Fiber Y δ)
    (stem Y δ ≫ ζ + coord Y δ ≫ i).left (genericPoint (Fiber Y δ).left) =
      genericPoint X.left := by
  let _ : ∀ T, AddCommGroup (T ⟶ X) := G
  let q := stem Y δ ≫ ζ + coord Y δ ≫ i
  have h : pair j y ≫ q = x := by
    unfold q
    rw [pre_add G hG,← Category.assoc,← Category.assoc,stem_pair,coord_pair,hj,sub_add_cancel]
  apply generic_image q.left (t := center (pair j y))
  change center (pair j y ≫ q) = genericPoint X.left
  rw [h,hx]

end
end MsfMerelDifferential.Trace
end

/- Conjectures.Erdos.MerelPoincareRetraction.Conductor -/
section
namespace MsfMerelAffine

open scoped nonZeroDivisors

variable (P A : Type) [CommRing P] [IsDomain P] [CommRing A] [IsDomain A]

lemma conductor_aux [Algebra P A] [FaithfulSMul P A] [Module.IsTorsionFree P A]
    [Module.Finite P A] [IsNoetherianRing P] [IsIntegrallyClosed P] [CharZero P] :
    ∃ s : A⁰, ∀ x : FractionRing A, IsIntegral A x →
      ∃ a : A, algebraMap A (FractionRing A) a = (s : A) • x := by
  classical
  let L := FractionRing A
  let F := FractionRing P
  let B := integralClosure P L
  let _ : Algebra F L := FractionRing.liftAlgebra (R := P) (K := L)
  have _ : Module.Finite P B := IsIntegralClosure.finite P F L B
  obtain ⟨n,f,hf⟩ := Module.Finite.exists_fin (R := P) (M := B)
  obtain ⟨s,hs⟩ := IsLocalization.exist_integer_multiples_of_finite A⁰
    (fun i => (f i : L))
  refine ⟨s,fun x hx => ?_⟩
  have he : x ∈ B := isIntegral_trans x hx
  let z : B := ⟨x,he⟩
  have hz : z ∈ Submodule.span P (Set.range f) := by rw [hf]; exact Submodule.mem_top
  change IsLocalization.IsInteger A ((s : A) • (z : L))
  refine Submodule.span_induction
    (p := fun (y : B) _ => IsLocalization.IsInteger A ((s : A) • (y : L))) ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨i,rfl⟩
    exact hs i
  · change IsLocalization.IsInteger A ((s : A) • (0 : L))
    rw [smul_zero]
    exact IsLocalization.isInteger_zero
  · intro y w _ _ hy hw
    change IsLocalization.IsInteger A ((s : A) • ((y : L) + (w : L)))
    rw [smul_add]
    exact IsLocalization.isInteger_add hy hw
  · intro r y _ hy
    change IsLocalization.IsInteger A ((s : A) • (r • (y : L)))
    rw [smul_comm,← IsScalarTower.algebraMap_smul A]
    exact IsLocalization.isInteger_smul hy

lemma conductor (k : Type) [Field k] [CharZero k] [Algebra k A] [Algebra.FiniteType k A] :
    ∃ s : A⁰, ∀ x : FractionRing A, IsIntegral A x →
      ∃ a : A, algebraMap A (FractionRing A) a = (s : A) • x := by
  obtain ⟨n,g,hg,hfin⟩ := exists_finite_inj_algHom_of_fg k A
  let R := MvPolynomial (Fin n) k
  let _ : Algebra R A := g.toRingHom.toAlgebra
  have _ : Module.Finite R A := hfin
  have _ : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective R A).mpr hg
  have _ : Module.IsTorsionFree R A := by
    apply Module.isTorsionFree_iff_smul_eq_zero.mpr
    intro r a h
    rw [Algebra.smul_def,mul_eq_zero] at h
    exact h.imp_left (map_eq_zero_iff (algebraMap R A) (FaithfulSMul.algebraMap_injective R A)).mp
  exact conductor_aux R A

end MsfMerelAffine
end

/- Conjectures.Erdos.MerelPoincareRetraction.Chart -/
section
namespace MsfMerelAffine

open CategoryTheory AlgebraicGeometry
open scoped nonZeroDivisors

lemma normal_basic (k : Type) [Field k] [CharZero k] (A : CommRingCat.{0})
    [IsDomain A] [Algebra k A] [Algebra.FiniteType k A] :
    ∃ (B : CommRingCat.{0}) (_ : IsDomain B) (_ : IsIntegrallyClosed B)
      (f : Spec B ⟶ Spec A), IsOpenImmersion f := by
  obtain ⟨s,hs⟩ := conductor A k
  let L := FractionRing A
  let M : Submonoid A := Submonoid.powers (s : A)
  have hM : M ≤ A⁰ := Submonoid.powers_le.mpr s.property
  let B := Localization.subalgebra.ofField L M hM
  have hb : IsIntegrallyClosed B := by
    apply (isIntegrallyClosed_iff L).mpr
    intro x hx
    obtain ⟨u,hu⟩ := hx.exists_multiple_integral_of_isLocalization M x
    obtain ⟨a,ha⟩ := hs _ hu
    have hsu : (s : A) * (u : A) ∈ M := M.mul_mem
      (Submonoid.mem_powers (s : A)) u.property
    have hnx : algebraMap A L ((s : A) * (u : A)) ≠ 0 :=
      (IsLocalization.map_units L (⟨_,hM hsu⟩ : A⁰)).ne_zero
    have hm : x ∈ B := by
      refine ⟨a,(s : A) * (u : A),hsu,?_⟩
      rw [← div_eq_mul_inv,eq_div_iff hnx,ha]
      rw [Submonoid.smul_def,Algebra.smul_def,Algebra.smul_def,map_mul]
      ring
    exact ⟨⟨x,hm⟩,rfl⟩
  refine ⟨CommRingCat.of B, inferInstance, hb, Spec.map (CommRingCat.ofHom
    (algebraMap A B)), ?_⟩
  exact IsOpenImmersion.of_isLocalization (s : A)

lemma normal_chart {k : Type} [Field k] [CharZero k] {X : Scheme.{0}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] [IsIntegral X] :
    ∃ (B : CommRingCat.{0}) (_ : IsDomain B) (_ : IsIntegrallyClosed B)
      (f : Spec B ⟶ X), IsOpenImmersion f := by
  let x : X := Classical.arbitrary X
  let U := X.affineOpenCover
  let A := U.X (U.idx x)
  let j : Spec A ⟶ X := U.f (U.idx x)
  have hj : IsOpenImmersion j := by unfold j; infer_instance
  obtain ⟨y,_⟩ := (show x ∈ Set.range j from U.covers x)
  have _ : Nonempty (Spec A) := ⟨y⟩
  have _ : IsDomain A := (affine_isIntegral_iff A).mp (isIntegral_of_isOpenImmersion j)
  obtain ⟨a,ha⟩ := Spec.map_surjective (j ≫ p)
  have hf : LocallyOfFiniteType (Spec.map a) := by rw [ha]; infer_instance
  have hfa : RingHom.FiniteType a.hom := HasRingHomProperty.Spec_iff.mp hf
  let _ : Algebra k A := a.hom.toAlgebra
  have _ : Algebra.FiniteType k A := RingHom.finiteType_algebraMap.mp hfa
  obtain ⟨B,d,n,f,hf'⟩ := normal_basic k A
  exact ⟨B,d,n,f ≫ j,inferInstance⟩

end MsfMerelAffine
end

/- Conjectures.Erdos.MerelPoincareRetraction.Homogeneous -/
section
namespace MsfMerelAffine

open CategoryTheory AlgebraicGeometry MsfMerelProjNorm

variable {k : Type} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}

lemma transitive [LocallyOfFiniteType X.hom] (G : GroupLaw X) (hG : Pulls G)
    (x y : X.left) (hx : x ∈ closedPoints X.left) (hy : y ∈ closedPoints X.left) :
    ∃ u : X.left ≅ X.left, u.hom x = y := by
  let _ : ∀ T, AddCommGroup (T ⟶ X) := G
  let S := Spec (CommRingCat.of k)
  let P := Over.mk (𝟙 S)
  let a : P ⟶ X := Over.homMk (pointOfClosedPoint X.hom x hx) (pointOfClosedPoint_comp _ _ _)
  let b : P ⟶ X := Over.homMk (pointOfClosedPoint X.hom y hy) (pointOfClosedPoint_comp _ _ _)
  let p : X ⟶ P := Over.homMk X.hom (Category.comp_id _)
  let u : X ⟶ X := (p ≫ a + p ≫ b) - 𝟙 X
  have step (T : Over S) (z : T ⟶ X) :
      z ≫ u = ((z ≫ p) ≫ a + (z ≫ p) ≫ b) - z := by
    unfold u
    rw [pre_sub G hG,pre_add G hG,Category.comp_id,Category.assoc,Category.assoc]
  have up : u ≫ p = p := Over.OverMorphism.ext (Over.w u)
  have uu : u ≫ u = 𝟙 X := by
    rw [step,up]
    unfold u
    abel
  have ap : a ≫ p = 𝟙 P := Over.OverMorphism.ext (Over.w a)
  have au : a ≫ u = b := by rw [step,ap,Category.id_comp,Category.id_comp]; abel
  have hu : u.left ≫ u.left = 𝟙 _ := congrArg (fun f => f.left) uu
  refine ⟨⟨u.left,u.left,hu,hu⟩,?_⟩
  have hw : pointOfClosedPoint X.hom x hx ≫ u.left = pointOfClosedPoint X.hom y hy :=
    congrArg (fun f => f.left) au
  have h := congrArg (fun f : Spec (CommRingCat.of k) ⟶ X.left =>
    f (IsLocalRing.closedPoint k)) hw
  change u.left (pointOfClosedPoint X.hom x hx (IsLocalRing.closedPoint k)) =
    pointOfClosedPoint X.hom y hy (IsLocalRing.closedPoint k) at h
  have hx' := pointOfClosedPoint_apply X.hom x hx (IsLocalRing.closedPoint k)
  have hy' := pointOfClosedPoint_apply X.hom y hy (IsLocalRing.closedPoint k)
  exact (congrArg (fun z => u.left z) hx'.symm).trans (h.trans hy')

lemma irreducible [ConnectedSpace X.left] [IsProper X.hom] (G : GroupLaw X)
    (hG : Pulls G) : IrreducibleSpace X.left := by
  have _ : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have _ : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  have _ : AlgebraicGeometry.IsNoetherian X.left := ⟨⟩
  have := LocallyOfFiniteType.jacobsonSpace X.hom
  let z : X.left := Classical.arbitrary X.left
  let I := irreducibleComponent z
  have hI : IsPreirreducible I := isIrreducible_irreducibleComponent.2
  have hc : IsClosed I := isClosed_irreducibleComponent
  obtain ⟨W,hw,hn,hwi⟩ := TopologicalSpace.NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent
    I (irreducibleComponent_mem_irreducibleComponents z)
  have hi : (interior I).Nonempty := hn.mono (interior_maximal hwi hw)
  have hu : I = Set.univ := by
    by_contra he
    have hf : (frontier I).Nonempty := nonempty_frontier_iff.mpr ⟨hi.mono interior_subset,he⟩
    obtain ⟨a,ha,hac⟩ := nonempty_inter_closedPoints hf isClosed_frontier.isLocallyClosed
    obtain ⟨b,hb,hbc⟩ := nonempty_inter_closedPoints hi isOpen_interior.isLocallyClosed
    obtain ⟨u,hu⟩ := transitive G hG a b hac hbc
    let T := u.hom ⁻¹' interior I
    have hT : IsPreirreducible T := hI.interior.preimage u.hom.isOpenEmbedding
    have ho : IsOpen T := isOpen_interior.preimage u.hom.continuous
    have hat : a ∈ T := by rw [Set.mem_preimage,hu]; exact hb
    rw [frontier,hc.closure_eq] at ha
    have hint : (T ∩ interior I).Nonempty :=
      hI T (interior I) ho isOpen_interior ⟨a,ha.1,hat⟩ ⟨b,interior_subset hb,hb⟩ |>.mono
        Set.inter_subset_right
    have hti : T ⊆ I := (subset_closure_inter_of_isPreirreducible_of_isOpen
      hT isOpen_interior hint).trans (closure_minimal (Set.inter_subset_right.trans interior_subset) hc)
    exact ha.2 (interior_maximal hti ho hat)
  exact { isPreirreducible_univ := hu ▸ hI, toNonempty := inferInstance }

lemma normal_neighborhood [CharZero k] [IsIntegral X.left] [LocallyOfFiniteType X.hom]
    (G : GroupLaw X) (hG : Pulls G) (x : X.left) :
    ∃ U : X.left.Opens, IsAffineOpen U ∧ x ∈ U ∧ IsIntegrallyClosed Γ(X.left, U) := by
  have := LocallyOfFiniteType.jacobsonSpace X.hom
  obtain ⟨B,d,n,j,hj⟩ := normal_chart X.hom
  have hne : (Set.range j).Nonempty := Set.range_nonempty j
  obtain ⟨a,⟨z,hz⟩,ha⟩ := nonempty_inter_closedPoints hne j.opensRange.2.isLocallyClosed
  have hcl : (closure {x}).Nonempty := ⟨x,subset_closure rfl⟩
  obtain ⟨b,hb,hcb⟩ := nonempty_inter_closedPoints hcl isClosed_closure.isLocallyClosed
  obtain ⟨u,hu⟩ := transitive G hG a b ha hcb
  let f := j ≫ u.hom
  have hbf : b ∈ f.opensRange := ⟨z,(congrArg (fun t => u.hom t) hz).trans hu⟩
  have hxf : x ∈ f.opensRange :=
    (specializes_iff_mem_closure.mpr hb).mem_open f.opensRange.2 hbf
  let e := (Scheme.ΓSpecIso B).symm ≪≫ IsOpenImmersion.ΓIsoTop f
  exact ⟨f.opensRange,isAffineOpen_opensRange f,hxf,
    IsIntegrallyClosed.of_equiv e.commRingCatIsoToRingEquiv⟩

end MsfMerelAffine
end
