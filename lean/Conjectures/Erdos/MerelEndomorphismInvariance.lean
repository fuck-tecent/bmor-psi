import Mathlib
import Conjectures.Erdos.MerelLatticeDescent
import Conjectures.Erdos.MerelGeometricFactor
import Conjectures.Erdos.MerelEndomorphismInvariance.Apply
import Conjectures.Erdos.MerelEndomorphismInvariance.Continuous
import Conjectures.Erdos.MerelEndomorphismInvariance.Divisible

open CategoryTheory AlgebraicGeometry EIDLocalSeparated

set_option maxHeartbeats 7500000 in
theorem Conjectures.Erdos.MerelEndomorphismInvariance : (by
  classical
  exact
    ∀ (K : Type) [Field K] [NumberField K] (g : ℕ), 1 ≤ g →
    let S := AlgebraicGeometry.Spec (CommRingCat.of K)
    let O := CategoryTheory.Over S
    let H := fun X Y : O => Quiver.Hom X Y
    let m := fun {X Y Z : O} (f : H X Y) (g : H Y Z) => CategoryTheory.CategoryStruct.comp f g
    let pt : O := CategoryTheory.Over.mk (CategoryTheory.CategoryStruct.id S)
    let AV := fun (X : O) (G : ∀ Y : O, AddCommGroup (H Y X)) =>
      AlgebraicGeometry.IsProper X.hom ∧ AlgebraicGeometry.Smooth X.hom ∧ AlgebraicGeometry.GeometricallyConnected X.hom ∧
      ∀ (Y Z : O) (f : H Y Z) (u v : H Z X), m f (@Add.add _ (G Z).toAdd u v) = @Add.add _ (G Y).toAdd (m f u) (m f v)
    ∀ (X : O) (G : ∀ Y : O, AddCommGroup (H Y X)), AV X G →
    topologicalKrullDim X.left = g →
    let q : O := CategoryTheory.Over.mk (AlgebraicGeometry.Spec.map
      (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))
    letI : AddCommGroup (H q X) := G q
    let E := fun (B : O) => ∀ T : O, H T B → H T X → H T X
    let lin := fun (B : O) (f : E B) =>
      (∀ (T U : O) (u : H T U) (p : H U B) (x : H U X),
        m u (f U p x) = f T (m u p) (m u x)) ∧
      ∀ (T : O) (p : H T B) (x y : H T X),
        f T p (@Add.add _ (G T).toAdd x y) =
          @Add.add _ (G T).toAdd (f T p x) (f T p y)
    ∀ h : H q q, (
    ∀ x : H q X, 3 • x = 0 → m h x = x) →
    ∀ f : E q, lin q f →
    ∀ (T : O) (p : H T q) (x : H T X), f T (m p h) x = f T p x) := by
  classical
  intro K _ _ g hg S O H m _pt _ X G hX hx q E lin h ht f hf T p x
  let _ : ∀ Y : O, AddCommGroup (H Y X) := G
  have : IsProper X.hom := hX.1
  have : Smooth X.hom := hX.2.1
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure K) :=
    Algebra.isAlgebraic_iff_isIntegral.mpr (Algebra.IsIntegral.trans K)
  let Ω := AlgebraicClosure K
  let j : Ω →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let β := CommRingCat.ofHom j.toRingHom
  let κ := CommRingCat.ofHom (algebraMap K Ω) ≫ β
  let U : O := EIDLocalCompact.test κ
  let u : H U q := EIDLocalCompact.link (CommRingCat.ofHom (algebraMap K Ω)) κ β rfl
  let pull {Y Z : O} (v : H Y Z) : H Z X →+ H Y X :=
    AddMonoidHom.mk' (fun t => v ≫ t) (hX.2.2.2 Y Z v)
  let P := {i : E q // lin q i}
  let D (i : P) : E q := fun V b v => i.1 V (b ≫ h) v - i.1 V b v
  have dlin (i : P) : lin q (D i) := by
    constructor
    · intro V W u b v
      change pull u (i.1 W (b ≫ h) v - i.1 W b v) =
        i.1 V ((u ≫ b) ≫ h) (u ≫ v) - i.1 V (u ≫ b) (u ≫ v)
      rw [map_sub,Category.assoc]
      exact congrArg₂ (· - ·) (i.2.1 V W u (b ≫ h) v) (i.2.1 V W u b v)
    · intro V b v w
      change (i.1 V (b ≫ h) (v+w) - i.1 V b (v+w)) =
        (i.1 V (b ≫ h) v - i.1 V b v) + (i.1 V (b ≫ h) w - i.1 V b w)
      have hadd (c : H V q) : i.1 V c (v+w) = i.1 V c v + i.1 V c w := i.2.2 V c v w
      rw [hadd (b ≫ h),hadd b,add_sub_add_comm]
  let a := shift u h
  let z (i : P) (n : ℕ) : H U X →+ H U X :=
    AddMonoidHom.mk' (i.1 U (a n)) (i.2.2 U (a n))
  have dz (i : P) : ∃ j : P, ∀ n : ℕ, ∀ y : H U X,
      z i (n+1) y = z i n y + (3 : ℕ) • z j n y := by
    have hkill (v : H q X) (hv : (3 : ℕ) • v = 0) : D i q (𝟙 q) v = 0 := by
      let u : H q X →+ H q X :=
        AddMonoidHom.mk' (fun t => i.1 q (𝟙 q) t) (i.2.2 q (𝟙 q))
      have hu : (3 : ℕ) • u v = 0 := by rw [← map_nsmul,hv,map_zero]
      have hu' : h ≫ u v = u v := ht (u v) hu
      have hv' : h ≫ v = v := ht v hv
      have hi : h ≫ u v = i.1 q (h ≫ 𝟙 q) (h ≫ v) := i.2.1 q q h (𝟙 q) v
      rw [hu',Category.comp_id,hv'] at hi
      change i.1 q (𝟙 q ≫ h) v - u v = 0
      rw [Category.id_comp,← hi,sub_self]
    obtain ⟨j,hj,hj'⟩ := Conjectures.Erdos.MerelGeometricFactor K g hg X G hX hx (D i) (dlin i) hkill
    refine ⟨⟨j,hj⟩,fun n y => ?_⟩
    let w : H U X →+ H U X := AddMonoidHom.mk' (j U (a n)) (hj.2 U (a n))
    have hu : i.1 U (a (n+1)) y - i.1 U (a n) y = (3 : ℕ) • w y := by
      rw [← map_nsmul]
      exact hj' U (a n) y
    exact (sub_eq_iff_eq_add.mp hu).trans (add_comm _ _)
  let i : P := ⟨f,hf⟩
  obtain ⟨r,hr,hper⟩ := common_shift (Ω := AlgebraicClosure K) X h f hf.1 U u
  have hp (n : ℕ) : z i (n+r) = z i n := AddMonoidHom.ext (hper n)
  have hs (n : ℕ) (hn : 1 ≤ n) : Function.Surjective (fun v : H U X => n • v) :=
    EIDLocalCompact.complex_div K g n hg hn X G hX hx κ
  have hk (k : ℕ) (y : H U X) (hy : (3^k : ℕ) • y = 0) : D i U u y = 0 :=
    sub_eq_zero.mpr (torsion_const (hs 3 (by decide)) z dz i r hr hp k y hy)
  have hall (v : H U X) : D i U u v = 0 :=
    EIDLocalCompact.kill_dense κ X (D i) (dlin i).1 G hX.2.2.2 u ((dlin i).2 U u) hs hk v
  have : AlgebraicGeometry.Surjective (Spec.map β) := by
    apply (surjective_iff _).mpr
    intro t
    exact ⟨Classical.arbitrary _,Subsingleton.elim _ _⟩
  have : Epi (Spec.map β) := Flat.epi_of_flat_of_surjective _
  have : Epi u.left := inferInstanceAs (Epi (Spec.map β))
  have : Epi u := Over.epi_of_epi_left u
  have hq (v : H q X) : D i q (𝟙 q) v = 0 := by
    apply (cancel_epi u).mp
    have hu : u ≫ D i q (𝟙 q) v = D i U (u ≫ 𝟙 q) (u ≫ v) := (dlin i).1 U q u (𝟙 q) v
    rw [hu,Category.comp_id,hall]
    exact (map_zero (pull u)).symm
  let o : E q := fun _ _ _ => 0
  have ho (Y Z : O) (v : H Y Z) (b : H Z q) (y : H Z X) :
      v ≫ o Z b y = o Y (v ≫ b) (v ≫ y) := map_zero (pull v)
  exact sub_eq_zero.mp (determined (Ω := AlgebraicClosure K) X (D i) o (dlin i).1 ho hq T p x)
