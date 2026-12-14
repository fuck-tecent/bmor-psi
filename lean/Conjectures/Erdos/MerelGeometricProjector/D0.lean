import Mathlib

namespace MGPAuxMerelDifferential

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
end MGPAuxMerelDifferential
