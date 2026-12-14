import Mathlib
import Conjectures.Erdos.MerelEndomorphismInvariance.Uniform

namespace EIDLocalSeparated

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

variable {K Ω : Type} [Field K] [Field Ω] [CharZero Ω] [Algebra K Ω]
    (X : Test K) [IsProper X.hom] [Smooth X.hom]

set_option maxHeartbeats 2500000 in
lemma common_shift [Algebra.IsAlgebraic ℚ Ω] (h : base K Ω ⟶ base K Ω)
    (f : ∀ T : Test K, (T ⟶ base K Ω) → (T ⟶ X) → (T ⟶ X))
    (hf : ∀ (T U : Test K) (u : T ⟶ U) (p : U ⟶ base K Ω) (x : U ⟶ X),
        u ≫ f U p x = f T (u ≫ p) (u ≫ x))
    (T : Test K) (a : T ⟶ base K Ω) :
    ∃ r : ℕ, 0 < r ∧ ∀ n, ∀ v : T ⟶ X, f T (shift a h (n+r)) v = f T (shift a h n) v := by
  let q := base K Ω
  let Y := Over.mk (pullback.fst q.hom X.hom ≫ q.hom)
  let p : Y ⟶ q := Over.homMk (pullback.fst q.hom X.hom) rfl
  let x : Y ⟶ X := Over.homMk (pullback.snd q.hom X.hom) pullback.condition.symm
  have : IsProper p.left := inferInstanceAs (IsProper (pullback.fst q.hom X.hom))
  have : Smooth p.left := inferInstanceAs (Smooth (pullback.fst q.hom X.hom))
  obtain ⟨r,hr,hper⟩ := periodic_fiber X Y p x h f hf
  refine ⟨r,hr,?_⟩
  intro n v
  let c : T ⟶ Y :=
    Over.homMk (pullback.lift a.left v.left ((Over.w a).trans (Over.w v).symm))
      (by
        change _ ≫ pullback.fst q.hom X.hom ≫ q.hom = T.hom
        rw [pullback.lift_fst_assoc,Over.w])
  have hp : c ≫ p = a := Over.OverMorphism.ext (pullback.lift_fst _ _ _)
  have hx : c ≫ x = v := Over.OverMorphism.ext (pullback.lift_snd _ _ _)
  have hu := congrArg (fun m : Y ⟶ X => c ≫ m) (hper n)
  change c ≫ f Y (shift p h (n+r)) x = c ≫ f Y (shift p h n) x at hu
  rwa [hf,hf,shift_pre,shift_pre,hp,hx] at hu

set_option maxHeartbeats 2000000 in
lemma determined [IsAlgClosed Ω]
    (f g : ∀ T : Test K, (T ⟶ base K Ω) → (T ⟶ X) → (T ⟶ X))
    (hf : ∀ (T U : Test K) (u : T ⟶ U) (p : U ⟶ base K Ω) (x : U ⟶ X),
        u ≫ f U p x = f T (u ≫ p) (u ≫ x))
    (hg : ∀ (T U : Test K) (u : T ⟶ U) (p : U ⟶ base K Ω) (x : U ⟶ X),
        u ≫ g U p x = g T (u ≫ p) (u ≫ x))
    (he : ∀ z : base K Ω ⟶ X, f _ (𝟙 _) z = g _ (𝟙 _) z)
    (T : Test K) (a : T ⟶ base K Ω) (v : T ⟶ X) : f _ a v = g _ a v := by
  classical
  let q := base K Ω
  let Y := Over.mk (pullback.fst q.hom X.hom ≫ q.hom)
  let p : Y ⟶ q := Over.homMk (pullback.fst q.hom X.hom) rfl
  let x : Y ⟶ X := Over.homMk (pullback.snd q.hom X.hom) pullback.condition.symm
  have : Smooth p.left := inferInstanceAs (Smooth (pullback.fst q.hom X.hom))
  have : AlgebraicGeometry.IsReduced Y.left := EIDLocalGeometry.reduced_scheme (Ω := Ω) p.left
  have hy : f Y p x = g Y p x := by
    apply Over.OverMorphism.ext
    refine closed_detect (Ω := Ω) p.left _ _ X.hom ((Over.w _).trans (Over.w _).symm) ?_
    intro z hz
    let b : q ⟶ Y := Over.homMk z (by
      change z ≫ (p.left ≫ q.hom) = q.hom
      rw [← Category.assoc,hz,Category.id_comp])
    have hb : b ≫ p = 𝟙 q := Over.OverMorphism.ext hz
    have hu : b ≫ f Y p x = b ≫ g Y p x := by rw [hf,hg,hb,he]
    exact congrArg (fun m : q ⟶ X => m.left) hu
  let c : T ⟶ Y :=
    Over.homMk (pullback.lift a.left v.left ((Over.w a).trans (Over.w v).symm))
      (by
        change _ ≫ pullback.fst q.hom X.hom ≫ q.hom = T.hom
        rw [pullback.lift_fst_assoc,Over.w])
  have hp : c ≫ p = a := Over.OverMorphism.ext (pullback.lift_fst _ _ _)
  have hx : c ≫ x = v := Over.OverMorphism.ext (pullback.lift_snd _ _ _)
  have hu := congrArg (fun m : Y ⟶ X => c ≫ m) hy
  change c ≫ f Y p x = c ≫ g Y p x at hu
  rwa [hf,hg,hp,hx] at hu

end EIDLocalSeparated
