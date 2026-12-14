import Mathlib
import Conjectures.Erdos.MerelSplitExact
import Conjectures.Erdos.MerelSimpleFactors.Projection

namespace Msf

theorem prod_le (g : ℕ) :
    (∏ j : Fin (2*g), ((3 : ℕ)^(2*g) - 3^j.val)) ≤ 3^(4*g^2) := by
  calc
    _ ≤ ∏ _j : Fin (2*g), (3 : ℕ)^(2*g) :=
      Finset.prod_le_prod (fun _ _ => Nat.sub_le _ _)
    _ = 3^(4*g^2) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
      congr 1
      ring

theorem degree (K L : Type) [Field K] [NumberField K] [Field L] [Algebra K L] [NumberField L]
    (g b : ℕ) (hb : b < g) (hd : Module.finrank K L ≤ 3^(4*g^2)) :
    Module.finrank ℚ L * 3^(4*b^3) ≤ Module.finrank ℚ K * 3^(4*g^3) := by
  have hpow : 4*g^2 + 4*b^3 ≤ 4*g^3 := by
    have h₁ := Nat.mul_le_mul_left b (Nat.pow_le_pow_left hb.le 2)
    have h₂ := Nat.mul_le_mul_right (g^2) (Nat.succ_le_of_lt hb)
    linarith only [h₁,h₂]
  rw [← Module.finrank_mul_finrank ℚ K L, Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  refine (Nat.mul_le_mul_right _ hd).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) hpow

end Msf

namespace Msf

theorem concat (P : ℕ → ENat → Prop) (b c : ℕ) (v w : ENat)
    (B : ∃ s : ℕ, 1 ≤ s ∧ s ≤ b ∧ ∃ (h : Fin s → ℕ) (N : Fin s → ENat),
      (∑ j, h j) = b ∧ (∀ j, 1 ≤ h j ∧ P (h j) (N j)) ∧ v ≤ ∏ j, N j)
    (C : ∃ s : ℕ, 1 ≤ s ∧ s ≤ c ∧ ∃ (h : Fin s → ℕ) (N : Fin s → ENat),
      (∑ j, h j) = c ∧ (∀ j, 1 ≤ h j ∧ P (h j) (N j)) ∧ w ≤ ∏ j, N j) :
    ∃ s : ℕ, 1 ≤ s ∧ s ≤ b+c ∧ ∃ (h : Fin s → ℕ) (N : Fin s → ENat),
      (∑ j, h j) = b+c ∧ (∀ j, 1 ≤ h j ∧ P (h j) (N j)) ∧ v*w ≤ ∏ j, N j := by
  obtain ⟨s,hs,hsb,f,M,hf,hM,hv⟩ := B
  obtain ⟨t,ht,htc,g,N,hg,hN,hw⟩ := C
  refine ⟨s+t,by omega,Nat.add_le_add hsb htc,Fin.append f g,Fin.append M N,?_,?_,?_⟩
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, hf, hg]
  · intro j
    cases j using Fin.addCases with
    | left i => simpa only [Fin.append_left] using hM i
    | right i => simpa only [Fin.append_right] using hN i
  · rw [Fin.prod_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    exact mul_le_mul hv hw (by exact bot_le) (by exact bot_le)

end Msf

theorem Conjectures.Erdos.MerelSimpleFactors : (by
  classical
  exact
    let simple := fun (g d : ℕ) (N : ENat) =>
      ∃ (K : Type) (_f : Field K) (_nf : NumberField K), Module.finrank ℚ K ≤ d ∧
      let S := AlgebraicGeometry.Spec (CommRingCat.of K)
      let O := CategoryTheory.Over S
      let H := fun X Y : O => Quiver.Hom X Y
      let m := fun {X Y Z : O} (f : H X Y) (g : H Y Z) => CategoryTheory.CategoryStruct.comp f g
      let pt : O := CategoryTheory.Over.mk (CategoryTheory.CategoryStruct.id S)
      let AV := fun (X : O) (G : ∀ Y : O, AddCommGroup (H Y X)) =>
        AlgebraicGeometry.IsProper X.hom ∧ AlgebraicGeometry.Smooth X.hom ∧ AlgebraicGeometry.GeometricallyConnected X.hom ∧
        ∀ (Y Z : O) (f : H Y Z) (u v : H Z X), m f (@Add.add _ (G Z).toAdd u v) = @Add.add _ (G Y).toAdd (m f u) (m f v)
      ∃ (X : O) (G : ∀ T : O, AddCommGroup (H T X)), AV X G ∧ topologicalKrullDim X.left = g ∧
      let q : O := CategoryTheory.Over.mk (AlgebraicGeometry.Spec.map
        (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))
      let sub := ∃ (h : ℕ), 1 ≤ h ∧ h < g ∧
        ∃ (Y : O) (p : H Y q) (i : H Y X),
          AlgebraicGeometry.IsProper p.left ∧ AlgebraicGeometry.Smooth p.left ∧
          AlgebraicGeometry.GeometricallyConnected p.left ∧ topologicalKrullDim Y.left = h ∧
          (∀ T : O, Function.Injective (fun y : H T Y => (m y p, m y i))) ∧
          ∀ (T : O) (t : H T q),
            letI := G T
            ∃ D : AddSubgroup (H T X), ∀ x, (x ∈ D ↔ ∃ y : H T Y, m y p = t ∧ m y i = x)
      ¬ sub ∧
        letI := G pt
        N = Set.encard {x : H pt X | IsOfFinAddOrder x}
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
    letI := G pt
    let D := Module.finrank ℚ K * 3^(4*g^3)
    ∃ s : ℕ, 1 ≤ s ∧ s ≤ g ∧ ∃ (h : Fin s → ℕ) (N : Fin s → ENat),
      (∑ j, h j) = g ∧ (∀ j, 1 ≤ h j ∧ simple (h j) D (N j)) ∧
      Set.encard {x : H pt X | IsOfFinAddOrder x} ≤ ∏ j, N j) := by
  classical
  intro simple K _ _ g
  have monoD (b d D : ℕ) (v : ENat) (h : d ≤ D) (h' : simple b d v) : simple b D v := by
    obtain ⟨L,f,n,hd,he⟩ := h'
    exact ⟨L,f,n,hd.trans h,he⟩
  induction g using Nat.strong_induction_on generalizing K with
  | ind g ih =>
    intro hg S O H m pt AV X G hX hx q D
    let _ := G pt
    by_cases hsub : ∃ (h : ℕ), 1 ≤ h ∧ h < g ∧
      ∃ (Y : O) (p : H Y q) (i : H Y X),
        AlgebraicGeometry.IsProper p.left ∧ AlgebraicGeometry.Smooth p.left ∧
        AlgebraicGeometry.GeometricallyConnected p.left ∧ topologicalKrullDim Y.left = h ∧
        (∀ T : O, Function.Injective (fun y : H T Y => (m y p, m y i))) ∧
        ∀ (T : O) (t : H T q),
          letI := G T
          ∃ D : AddSubgroup (H T X), ∀ x, (x ∈ D ↔ ∃ y : H T Y, m y p = t ∧ m y i = x)
    · obtain ⟨n,hn,f,hf⟩ := Msf.projection K g hg X G hX hx hsub
      obtain ⟨L,hL,hd,b,hb,hbg,Y,Z,J,F,hY,hZ,hy,hz,hc⟩ :=
        Conjectures.Erdos.MerelSplitExact K g hg X G hX hx n hn f hf
      have _ : NumberField L := NumberField.of_module_finite K L
      have hl := hd.trans (Msf.prod_le g)
      have he : g-b < g := by omega
      obtain ⟨u,hu,hu',a,N,ha,hN,h1⟩ := ih b hbg L hb Y J hY hy
      obtain ⟨v,hv,hv',c,M,hc',hM,h2⟩ := ih (g-b) he L (by omega) Z F hZ hz
      have hA := Msf.degree K L g b hbg hl
      have hB := Msf.degree K L g (g-b) he hl
      obtain ⟨s,hs,hs',d,R,hd',hR,hprod⟩ :=
        Msf.concat (fun j w => simple j D w) b (g-b) _ _
          ⟨u,hu,hu',a,N,ha,fun i => ⟨(hN i).1,monoD _ _ _ _ hA (hN i).2⟩,h1⟩
          ⟨v,hv,hv',c,M,hc',fun i => ⟨(hM i).1,monoD _ _ _ _ hB (hM i).2⟩,h2⟩
      rw [Nat.add_sub_of_le hbg.le] at hs' hd'
      exact ⟨s,hs,hs',d,R,hd',hR,hc.trans hprod⟩
    let N := Set.encard {x : H pt X | IsOfFinAddOrder x}
    have hd : Module.finrank ℚ K ≤ D := Nat.le_mul_of_pos_right _ (by positivity)
    have hw : simple g D N := ⟨K,inferInstance,inferInstance,hd,X,G,hX,hx,hsub,rfl⟩
    exact ⟨1,le_rfl,hg,fun _ => g,fun _ => N,by simp,fun _ => ⟨hg,hw⟩,by simp [N]⟩
