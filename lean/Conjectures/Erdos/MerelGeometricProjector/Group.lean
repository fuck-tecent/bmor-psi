import Mathlib
import Conjectures.Erdos.MerelGeometricProjector.Family

namespace MGPAuxMerelProjNorm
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

end MGPAuxMerelProjNorm
