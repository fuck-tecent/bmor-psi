import Mathlib
import Conjectures.Erdos.MerelGeometricFiber
import Conjectures.Erdos.MerelFrobeniusEtale
import Conjectures.Erdos.MerelFrobeniusDegree.C01

open CategoryTheory AlgebraicGeometry

namespace MerelFD

/-- The hypotheses on the represented functor, with its specified group laws. -/
def IsAV {K : Type} [Field K] (X : Over (Spec (.of K)))
    (G : ∀ Y : Over (Spec (.of K)), AddCommGroup (Y ⟶ X)) : Prop :=
  IsProper X.hom ∧ Smooth X.hom ∧ GeometricallyConnected X.hom ∧
    ∀ (Y Z : Over (Spec (.of K))) (f : Y ⟶ Z) (u v : Z ⟶ X),
      f ≫ @Add.add _ (G Z).toAdd u v = @Add.add _ (G Y).toAdd (f ≫ u) (f ≫ v)

variable {K : Type} [Field K] [Fintype K] {g : ℕ}
  {X : Over (Spec (.of K))} (G : ∀ Y : Over (Spec (.of K)), AddCommGroup (Y ⟶ X))

omit [Fintype K] in
/-- Fibre ranks of a finite étale self-map of a geometrically connected variety. -/
theorem constantRank (hc : GeometricallyConnected X.hom) (f : X ⟶ X)
    (hf : IsFinite f.left ∧ Etale f.left) (y z : X.left) :
    f.left.finrank y = f.left.finrank z := by
  have : ConnectedSpace X.left :=
    GeometricallyConnected.connectedSpace_of_subsingleton (f := X.hom)
  have : IsFinite f.left := hf.1
  have : Etale f.left := hf.2
  exact f.left.isLocallyConstant_finrank.apply_eq_of_preconnectedSpace y z

theorem degreeAt (hg : 1 ≤ g) (hX : IsAV X G) (hdim : topologicalKrullDim X.left = g)
    (F : X ⟶ X) (hF : FrobLocal.FrobOnPoints F)
    (n : ℕ) (hn : n.Coprime (Fintype.card K)) (y z : X.left) :
    letI : AddCommGroup (X ⟶ X) := G X
    (n • (𝟙 X : X ⟶ X) - F).left.finrank y =
      (n • (𝟙 X : X ⟶ X) - F).left.finrank z := by
  let _ : AddCommGroup (X ⟶ X) := G X
  exact constantRank hX.2.2.1 _ (Conjectures.Erdos.MerelFrobeniusEtale
    K g hg X G hX hdim F hF n hn) y z

end MerelFD

namespace MerelFD

open FrobCorrectionMulEtaleFiniteAux

/- Square-zero division and lifting adapted from andyblocker,
   CGandGameEngineLearner/goldbach-proofs, commit d898b8fcf10700d0a2eadb2698a2d9e7edf70f85,
   lean/Conjectures/Erdos/MerelFrobeniusEtale.lean, lines 582–623 and 657–903.
   Apache-2.0. The perturbation now need only be constant on infinitesimal fibres. -/
set_option maxHeartbeats 700000 in
private lemma divideInfinitesimal {B R T A : CommRingCat.{0}} (φ : R ⟶ T)
    (hk : RingHom.ker φ.hom ^ 2 = ⊥) (b c : B ⟶ R) (u : A ⟶ B)
    (hφ : c ≫ φ = b ≫ φ) (hu : u ≫ c = u ≫ b)
    {n : ℕ} (hn : IsUnit (n : R)) :
    ∃ r : B ⟶ R, r ≫ φ = b ≫ φ ∧ u ≫ r = u ≫ b ∧
      ∀ x : B, (n : R) * (r x - b x) = c x - b x := by
  obtain ⟨t,ht⟩ := hn
  let v : R := ↑(t⁻¹)
  have hv : (n : R) * v = 1 := by rw [←ht]; exact t.mul_inv
  have h (x : B) : φ.hom (c.hom x - b.hom x) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact congrArg (fun g : B ⟶ T => g x) hφ
  have hnil (x y : B) : (c.hom x - b.hom x) * (c.hom y - b.hom y) = 0 := by
    have hh : (c.hom x - b.hom x) * (c.hom y - b.hom y) ∈ RingHom.ker φ.hom ^ 2 := by
      rw [pow_two]
      exact Ideal.mul_mem_mul (RingHom.mem_ker.mpr (h x)) (RingHom.mem_ker.mpr (h y))
    rwa [hk, Ideal.mem_bot] at hh
  let r : B →+* R :=
    { toFun := fun x => b.hom x + v * (c.hom x - b.hom x)
      map_one' := by simp
      map_zero' := by simp
      map_add' := by
        intro x y
        rw [map_add,map_add]
        ring
      map_mul' := by
        intro x y
        rw [map_mul,map_mul]
        linear_combination (v - v^2) * hnil x y }
  refine ⟨CommRingCat.ofHom r, ?_, ?_, ?_⟩
  · refine CommRingCat.hom_ext (RingHom.ext fun x => ?_)
    change φ.hom (b.hom x + v * (c.hom x - b.hom x)) = φ.hom (b.hom x)
    rw [map_add, map_mul, h, mul_zero, add_zero]
  · refine CommRingCat.hom_ext (RingHom.ext fun x => ?_)
    have hh : c.hom (u x) = b.hom (u x) := congrArg (fun g : A ⟶ R => g x) hu
    change b.hom (u x) + v * (c.hom (u x) - b.hom (u x)) = b.hom (u x)
    rw [hh, sub_self, mul_zero, add_zero]
  · intro x
    change (n : R) * (b.hom x + v * (c.hom x - b.hom x) - b.hom x) =
      c.hom x - b.hom x
    rw [add_sub_cancel_left, ← mul_assoc, hv, one_mul]

variable {K : Type} [Field K] {X : Over (Spec (.of K))}
  (G : ∀ Y : Over (Spec (.of K)), AddCommGroup (Y ⟶ X))

/-- A map with zero differential, expressed on square-zero thickenings. -/
def InfConstant (F : X ⟶ X) : Prop :=
  ∀ {R T : CommRingCat.{0}} (φ : R ⟶ T), Function.Surjective φ →
    RingHom.ker φ.hom ^ 2 = ⊥ → ∀ {v : Spec R ⟶ Spec (.of K)} (x y : Over.mk v ⟶ X),
      Spec.map φ ≫ x.left = Spec.map φ ≫ y.left → x ≫ F = y ≫ F

private noncomputable def precompose (hX : IsAV X G) {Y Z : Over (Spec (.of K))} (u : Y ⟶ Z) :
    let _ := G Y
    let _ := G Z
    (Z ⟶ X) →+ (Y ⟶ X) := by
  let _ := G Y
  let _ := G Z
  exact
    { toFun := fun z => u ≫ z
      map_add' := hX.2.2.2 Y Z u
      map_zero' := by
        have ht : u ≫ ((0 : Z ⟶ X) + 0) = u ≫ (0 : Z ⟶ X) + u ≫ (0 : Z ⟶ X) :=
          hX.2.2.2 Y Z u _ _
        rw [add_zero] at ht
        exact add_eq_left.mp ht.symm }

set_option maxHeartbeats 6800000 in
theorem mulSubFiniteEtaleOfUnit (hX : IsAV X G) (F : X ⟶ X) (hF : InfConstant F)
    (n : ℕ) (hn : IsUnit (n : K)) :
    let _ := G X
    let f := n • (𝟙 X : X ⟶ X) - F
    IsFinite f.left ∧ Etale f.left := by
  classical
  let S := Spec (.of K)
  let O := Over S
  let H := fun Y Z : O => Quiver.Hom Y Z
  let m := fun {Y Z W : O} (a : H Y Z) (b : H Z W) => a ≫ b
  let pt : O := Over.mk (𝟙 S)
  let _ : ∀ Y : O, AddCommGroup (H Y X) := G
  let f : H X X := n • (𝟙 X : H X X) - F
  have _ : IsProper X.hom := hX.1
  have _ : Smooth X.hom := hX.2.1
  let pull {Y Z : O} (t : H Y Z) : H Z X →+ H Y X := precompose G hX t
  have hpull {Y : O} (y : H Y X) : m y f = n • y - m y F := by
    change pull y (n • (𝟙 X : H X X) - F) = n • y - pull y F
    rw [map_sub, map_nsmul, show pull y (𝟙 X) = y from Category.comp_id y]
  have hkernel (R T : CommRingCat.{0}) (φ : R ⟶ T) (hs : Function.Surjective φ)
      (hk : RingHom.ker φ.hom ^ 2 = ⊥) (v : Spec R ⟶ S)
      (q0 : H (Over.mk v) X)
      (eq0 : Spec.map φ ≫ q0.left = Spec.map φ ≫ (0 : H (Over.mk v) X).left) :
      (n • q0 = 0 → q0 = 0) ∧
        ∃ p : H (Over.mk v) X, Spec.map φ ≫ p.left = Spec.map φ ≫
          (0 : H (Over.mk v) X).left ∧ n • p = q0 := by
    let Y : O := Over.mk v
    let z := (0 : H pt X).left
    let w : S := Classical.arbitrary S
    let U := X.left.affineOpenCover
    let B := U.X (U.idx (z w))
    let j : Spec B ⟶ X.left := U.f (U.idx (z w))
    have _ : IsOpenImmersion j := by unfold j; infer_instance
    have hrange : Set.range (0 : H Y X).left ⊆ Set.range j := by
      let t : H Y pt := Over.homMk v (Category.comp_id _)
      have hh : v ≫ z = (0 : H Y X).left :=
        congrArg (fun z : H Y X => z.left) (map_zero (pull t))
      rw [← hh]
      rintro _ ⟨a,rfl⟩
      change z (v a) ∈ Set.range j
      rw [Subsingleton.elim (v a) w]
      exact U.covers (z w)
    have hsur := coverOfThickening φ hs (by
      intro x hx
      have h : x ∈ RingHom.ker φ.hom := RingHom.mem_ker.mpr hx
      have h' := Ideal.mul_mem_mul h h
      rw [← sq,hk] at h'
      exact h')
    obtain ⟨b,hb⟩ := liftToAffine j (0 : H Y X).left hrange
    obtain ⟨c0,hc0⟩ := liftByProjection j φ hsur q0.left
      (Spec.map φ ≫ (0 : H Y X).left) eq0 (by
        rintro _ ⟨a,rfl⟩
        exact hrange ⟨Spec.map φ a,rfl⟩)
    have hcφ0 : c0 ≫ φ = b ≫ φ := by
      rw [← hc0,← hb,← Spec.map_comp_assoc,← Spec.map_comp_assoc,cancel_mono,Spec.map_inj] at eq0
      exact eq0
    obtain ⟨D,d,π,δ,hd,hδ,hπ,hπ₀,hinterp,hadd⟩ := interpolation n φ hk
    let Z : O := Over.mk (Spec.map d ≫ v)
    let ev (p : D ⟶ R) (h : d ≫ p = 𝟙 R) : H Y Z :=
      Over.homMk (Spec.map p) (by
        change Spec.map p ≫ Spec.map d ≫ v = v
        rw [← Spec.map_comp_assoc,h,Spec.map_id,Category.id_comp])
    let aπ (i : Option (Fin n)) := ev (π i) (hd i)
    let aδ := ev δ hδ
    have hn' : IsUnit (n : R) := by
      obtain ⟨ρ,_⟩ := Spec.map_surjective v
      simpa only [map_natCast] using hn.map (show K →+* R from ρ.hom)
    have coord (q : H Y X) (c : B ⟶ R) (hc : Spec.map c ≫ j = q.left)
        (hcφ : c ≫ φ = b ≫ φ) :
        ∃ l : B ⟶ R, Spec.map l ≫ j = (n • q).left ∧
          ∀ x : B, l x = b x + (n : R) * (c x - b x) := by
      have single (l : Fin n) : ∃ u : H Z X, pull aδ u = q ∧
          pull (aπ none) u = 0 ∧ ∀ i, pull (aπ (some i)) u = if i = l then q else 0 := by
        let θ := fun i : Option (Fin n) => if i = some l then c else b
        have hθ (i : Option (Fin n)) : θ i ≫ φ = θ none ≫ φ := by
          by_cases h : i = some l
          · simp [θ,h,hcφ]
          · simp [θ,h]
        obtain ⟨a,ha⟩ := hinterp B θ hθ
        let y := Spec.map a ≫ j
        have hcomp (i : Option (Fin n)) :
            Spec.map (π i) ≫ y = if i = some l then q.left else (0 : H Y X).left := by
          unfold y
          rw [← Spec.map_comp_assoc, ha]
          unfold θ
          split
          · exact hc
          · exact hb
        have hy : y ≫ X.hom = Spec.map d ≫ v := by
          refine joint π hπ _ _ fun i => ?_
          rw [← Category.assoc, hcomp, ← Spec.map_comp_assoc, hd i, Spec.map_id, Category.id_comp]
          split
          · exact Over.w q
          · exact Over.w (0 : H Y X)
        let u : H Z X := Over.homMk y hy
        refine ⟨u, ?_, ?_, ?_⟩
        · apply Over.OverMorphism.ext
          change Spec.map δ ≫ Spec.map a ≫ j = q.left
          rw [← Spec.map_comp_assoc, coordSingle π δ hadd l a b c ha, hc]
        · apply Over.OverMorphism.ext
          change Spec.map (π none) ≫ y = (0 : H Y X).left
          simpa using hcomp none
        · intro i
          apply Over.OverMorphism.ext
          change Spec.map (π (some i)) ≫ y = (if i = l then q else 0 : H Y X).left
          rw [hcomp]
          by_cases h : i = l <;> simp [h]
      choose z' hz' hz₀ hz₁ using single
      let sumPoint : H Z X := ∑ l, z' l
      have sz : pull aδ sumPoint = n • q := by
        unfold sumPoint
        rw [map_sum]
        simp only [hz',Finset.sum_const,Finset.card_univ,Fintype.card_fin]
      have s₀ : pull (aπ none) sumPoint = 0 := by
        unfold sumPoint
        rw [map_sum]
        simp only [hz₀, Finset.sum_const_zero]
      have s₁ (i : Fin n) : pull (aπ (some i)) sumPoint = q := by
        unfold sumPoint
        rw [map_sum]
        simp [hz₁]
      have hs₀ : Function.Surjective (Spec.map (π none)) := by
        apply coverOfThickening _ _ hπ₀
        intro x
        exact ⟨d x, congrArg (fun p : R ⟶ R => p x) (hd none)⟩
      obtain ⟨a,ha⟩ := liftByProjection j (π none) hs₀ sumPoint.left (0 : H Y X).left
        (congrArg (fun y : H Y X => y.left) s₀) hrange
      have hb' : a ≫ π none = b := by
        apply coordinates j
        rw [ha,hb]
        exact congrArg (fun y : H Y X => y.left) s₀
      have hc' (i : Fin n) : a ≫ π (some i) = c := by
        apply coordinates j
        rw [ha,hc]
        exact congrArg (fun y : H Y X => y.left) (s₁ i)
      refine ⟨a ≫ δ, ?_, ?_⟩
      · rw [Spec.map_comp, Category.assoc, ha]
        exact congrArg (fun y : H Y X => y.left) sz
      · intro x
        have h₀ : π none (a x) = b x := congrArg (fun t : B ⟶ R => t x) hb'
        have h₁ (i : Fin n) : π (some i) (a x) = c x :=
          congrArg (fun t : B ⟶ R => t x) (hc' i)
        change δ (a x) = _
        rw [hadd]
        simp only [h₀, h₁, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    constructor
    · intro hq
      obtain ⟨l,hl,hform⟩ := coord q0 c0 hc0 hcφ0
      have hlb : l = b := by
        rw [hq, ← hb, cancel_mono, Spec.map_inj] at hl
        exact hl
      have hcb : c0 = b := by
        refine CommRingCat.hom_ext (RingHom.ext fun x => ?_)
        have t := hform x
        rw [hlb] at t
        have hm : (n : R) * (c0 x - b x) = 0 := add_eq_left.mp t.symm
        apply sub_eq_zero.mp
        change c0 x - b x = 0
        obtain ⟨u,hu⟩ := hn'
        rw [← u.inv_mul_cancel_left (c0 x - b x),hu,hm,mul_zero]
      exact Over.OverMorphism.ext (by rw [← hc0, ← hb, hcb])
    · let u := Spec.preimage (j ≫ X.hom)
      have hu : Spec.map u = j ≫ X.hom := Spec.map_preimage _
      have hub : Spec.map (u ≫ b) = v := by
        rw [Spec.map_comp, hu, ← Category.assoc, hb]
        exact Over.w (0 : H Y X)
      have huc : u ≫ c0 = u ≫ b := by
        apply Spec.map_injective
        rw [hub, Spec.map_comp, hu, ← Category.assoc, hc0]
        exact Over.w q0
      obtain ⟨r,hr,hur,hcr⟩ := divideInfinitesimal φ hk b c0 u hcφ0 huc hn'
      have hbase : (Spec.map r ≫ j) ≫ X.hom = v := by
        rw [Category.assoc, ← hu, ← Spec.map_comp, hur, hub]
      let p : H Y X := Over.homMk (Spec.map r ≫ j) hbase
      refine ⟨p, ?_, ?_⟩
      · change Spec.map φ ≫ Spec.map r ≫ j = _
        rw [← Spec.map_comp_assoc, hr, Spec.map_comp, Category.assoc, hb]
      · obtain ⟨l,hl,hform⟩ := coord p r rfl hr
        have he : l = c0 := by
          refine CommRingCat.hom_ext (RingHom.ext fun x => ?_)
          change l x = c0 x
          rw [hform,hcr]
          abel
        exact Over.OverMorphism.ext (by rw [← hl, he, hc0])
  have hformal : FormallyUnramified f.left := by
    apply FormallyUnramified.of_hom_ext
    intro R T φ hs hk g₁ g₂ hred heq
    let v := g₁ ≫ X.hom
    have vg : g₂ ≫ X.hom = v := by
      have h := congrArg (fun z : Spec R ⟶ X.left => z ≫ X.hom) heq
      simp only [Category.assoc, Over.w] at h
      exact h.symm
    let Y : O := Over.mk v
    let y₁ : H Y X := Over.homMk g₁ rfl
    let y₂ : H Y X := Over.homMk g₂ vg
    let q : H Y X := y₁ - y₂
    have hq : n • q = 0 := by
      have he : m y₁ f = m y₂ f := Over.OverMorphism.ext heq
      have hc : m y₁ F = m y₂ F := hF φ hs hk y₁ y₂ hred
      rw [hpull, hpull, hc, sub_eq_add_neg, sub_eq_add_neg] at he
      unfold q
      rw [smul_sub, sub_eq_zero]
      exact add_right_cancel he
    let Y' : O := Over.mk (Spec.map φ ≫ v)
    let r : H Y' Y := Over.homMk (Spec.map φ) rfl
    have hq' : pull r q = 0 := by
      unfold q
      rw [map_sub, sub_eq_zero]
      exact Over.OverMorphism.ext hred
    have eq0 : Spec.map φ ≫ q.left = Spec.map φ ≫ (0 : H Y X).left :=
      congrArg (fun z : H Y' X => z.left) (hq'.trans (map_zero (pull r)).symm)
    have hqz := (hkernel R T φ hs hk v q eq0).1 hq
    have he : y₁ = y₂ := sub_eq_zero.mp hqz
    exact congrArg (fun y : H Y X => y.left) he
  refine ⟨FrobCorrectionFinite.finite X.hom f.left (Over.w f), ?_⟩
  refine FrobCorrectionMulEtaleLiftAux.etaleOfCorrection X.hom f.left (Over.w f) ?_
  intro R T φ hs hk x y hxy hmod
  let v := x ≫ X.hom
  let Y : O := Over.mk v
  let Y' : O := Over.mk (Spec.map φ ≫ v)
  let r : H Y' Y := Over.homMk (Spec.map φ) rfl
  let a : H Y X := Over.homMk x rfl
  let b : H Y X := Over.homMk y hxy.symm
  let q := b - m a f
  have hq : pull r q = 0 := by
    unfold q
    rw [map_sub, sub_eq_zero]
    exact Over.OverMorphism.ext hmod.symm
  have eq0 : Spec.map φ ≫ q.left = Spec.map φ ≫ (0 : H Y X).left :=
    congrArg (fun z : H Y' X => z.left) (hq.trans (map_zero (pull r)).symm)
  obtain ⟨p,hp,hpn⟩ := (hkernel R T φ hs hk v q eq0).2
  have he : pull r p = pull r (0 : H Y X) := Over.OverMorphism.ext hp
  have h : pull r (a+p) = pull r a := by rw [map_add,he,map_zero,add_zero]
  have hred : Spec.map φ ≫ (a+p).left = Spec.map φ ≫ a.left :=
    congrArg (fun z : H Y' X => z.left) h
  refine ⟨(a+p).left, hred, ?_⟩
  have hc : m (a+p) F = m a F := hF φ hs hk (a+p) a hred
  have hf : m (a+p) f = b := by
    rw [hpull,smul_add,hpn,hc]
    unfold q
    rw [hpull]
    abel
  exact congrArg (fun z : H Y X => z.left) hf

theorem mulFiniteEtaleOfUnit (hX : IsAV X G) (n : ℕ) (hn : IsUnit (n : K)) :
    let _ := G X
    let f := n • (𝟙 X : X ⟶ X)
    IsFinite f.left ∧ Etale f.left := by
  let _ := G X
  have hz : InfConstant (0 : X ⟶ X) := by
    intro R T φ hs hk v x y _
    let _ := G (Over.mk v)
    exact ((precompose G hX x).map_zero).trans ((precompose G hX y).map_zero).symm
  simpa only [sub_zero] using mulSubFiniteEtaleOfUnit G hX 0 hz n hn

variable [Fintype K]

private theorem unitOfCoprime (n : ℕ) (hn : n.Coprime (Fintype.card K)) :
    IsUnit (n : K) := by
  apply (hn.cast (R := K)).isUnit_of_dvd
  rw [FiniteField.cast_card_eq_zero K]
  exact dvd_zero _

theorem mulFiniteEtale (hX : IsAV X G) (n : ℕ) (hn : n.Coprime (Fintype.card K)) :
    let _ := G X
    let f := n • (𝟙 X : X ⟶ X)
    IsFinite f.left ∧ Etale f.left :=
  mulFiniteEtaleOfUnit G hX n (unitOfCoprime n hn)

theorem infConstantFrobPow (hX : IsAV X G) (F : X ⟶ X) (hF : FrobLocal.FrobOnPoints F)
    (r : ℕ) : InfConstant (End.of F ^ (r+1)).asHom := by
  have _ : IsProper X.hom := hX.1
  have _ : Smooth X.hom := hX.2.1
  intro R T φ hs hk v x y hxy
  have e : x ≫ F = y ≫ F :=
    Over.OverMorphism.ext (FrobLocal.frob_constant F hF φ hs hk x.left y.left hxy)
  rw [pow_succ]
  change x ≫ F ≫ (End.of F ^ r).asHom = y ≫ F ≫ (End.of F ^ r).asHom
  rw [← Category.assoc, ← Category.assoc, e]

theorem mulSubPowFiniteEtale (hX : IsAV X G) (F : X ⟶ X) (hF : FrobLocal.FrobOnPoints F)
    (r n : ℕ) (hn : n.Coprime (Fintype.card K)) :
    let _ := G X
    let f : X ⟶ X := n • (𝟙 X : X ⟶ X) - (End.of F ^ (r+1)).asHom
    IsFinite f.left ∧ Etale f.left :=
  mulSubFiniteEtaleOfUnit G hX _ (infConstantFrobPow G hX F hF r) n (unitOfCoprime n hn)

theorem mulAddPowFiniteEtale (hX : IsAV X G) (F : X ⟶ X) (hF : FrobLocal.FrobOnPoints F)
    (r n : ℕ) (hn : n.Coprime (Fintype.card K)) :
    let _ := G X
    let f : X ⟶ X := n • (𝟙 X : X ⟶ X) + (End.of F ^ (r+1)).asHom
    IsFinite f.left ∧ Etale f.left := by
  let _ := G X
  let B : X ⟶ X := (End.of F ^ (r+1)).asHom
  have hz : InfConstant (-B) := by
    intro R T φ hs hk v x y hxy
    let _ := G (Over.mk v)
    have e : x ≫ B = y ≫ B := infConstantFrobPow G hX F hF r φ hs hk x y hxy
    exact ((precompose G hX x).map_neg B).trans
      ((congrArg Neg.neg e).trans ((precompose G hX y).map_neg B).symm)
  simpa only [sub_neg_eq_add] using mulSubFiniteEtaleOfUnit G hX (-B) hz n (unitOfCoprime n hn)

end MerelFD

namespace MerelFD

open CategoryTheory AlgebraicGeometry

noncomputable def testObj (K : Type) [Field K] : Over (Spec (.of K)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))

variable {K : Type} [Field K] [Fintype K] {X : Over (Spec (.of K))}
  (G : ∀ Y : Over (Spec (.of K)), AddCommGroup (Y ⟶ X))

omit [Fintype K] in
/-- Count fibres over the algebraic closure with the structure map fixed. -/
theorem pointRank (hc : GeometricallyConnected X.hom) (f : X ⟶ X)
    (hf : IsFinite f.left ∧ Etale f.left) (y : X.left) (z : testObj K ⟶ X) :
    Set.encard {x : testObj K ⟶ X | x ≫ f = z} = (f.left.finrank y : ENat) := by
  let L := AlgebraicClosure K
  let raw : (testObj K ⟶ X) → (Spec (.of L) ⟶ X.left) := fun x => x.left
  have hi : Function.Injective raw := fun _ _ h => Over.OverMorphism.ext h
  have hi' : raw '' {x : testObj K ⟶ X | x ≫ f = z} =
      {x : Spec (.of L) ⟶ X.left | x ≫ f.left = z.left} := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact congrArg raw (show u ≫ f = z from hu)
    · intro h
      change x ≫ f.left = z.left at h
      have hw : x ≫ X.hom = (testObj K).hom := by
        have hh := congrArg (fun a : Spec (.of L) ⟶ X.left => a ≫ X.hom) h
        rw [Category.assoc, Over.w f] at hh
        exact hh.trans (Over.w z)
      exact ⟨Over.homMk x hw, Over.OverMorphism.ext h, rfl⟩
  rw [← hi.encard_image, hi']
  exact Conjectures.Erdos.MerelGeometricFiber L X.left X.left f.left hf.1 hf.2
    (f.left.finrank y) (fun x => constantRank hc f hf x y) z.left

/-- Frobenius acts additively on the geometric points by change of test point. -/
theorem frobActs (hX : IsAV X G) (F : End X) (hF : FrobLocal.FrobOnPoints F.asHom) :
    let _ := G (testObj K)
    ∃ T : AddMonoid.End (testObj K ⟶ X), ∀ (r : ℕ) (x : testObj K ⟶ X),
      x ≫ (F ^ r).asHom = (T ^ r) x := by
  let _ := G (testObj K)
  let L := AlgebraicClosure K
  let π := Spec.map (CommRingCat.ofHom (FiniteField.frobeniusAlgHom K L).toRingHom)
  have hπ : π ≫ (testObj K).hom = (testObj K).hom := by
    unfold testObj π
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp, Spec.map_inj]
    exact CommRingCat.hom_ext (RingHom.ext fun a => (FiniteField.frobeniusAlgHom K L).commutes a)
  let u : testObj K ⟶ testObj K := Over.homMk π hπ
  let T : AddMonoid.End (testObj K ⟶ X) := AddMonoidHom.mk'
    (fun x : testObj K ⟶ X => u ≫ x) (hX.2.2.2 _ _ u)
  have hact (x : testObj K ⟶ X) : x ≫ F.asHom = T x := Over.OverMorphism.ext (hF x)
  refine ⟨T, ?_⟩
  intro r x
  induction r generalizing x with
  | zero => exact Category.comp_id _
  | succ r ih =>
    rw [pow_succ, pow_succ]
    change x ≫ F.asHom ≫ (F ^ r).asHom = (T ^ r) (T x)
    rw [← Category.assoc, ih, hact]

end MerelFD

namespace MerelFD

private theorem encardPreimage {A B : Type*} (f : A → B) (s : Set B) (a : ℕ)
    (hf : ∀ z : B, Set.encard {x : A | f x = z} = (a : ENat)) (hs : s.Finite) :
    (f ⁻¹' s).encard = s.encard * a := by
  have hd : s.PairwiseDisjoint (fun z ↦ {x | f x = z}) := by
    intro u _ v _ huv
    exact Set.disjoint_left.mpr fun x hx hy ↦ huv ((show f x = u from hx).symm.trans hy)
  have hu : f ⁻¹' s = ⋃ z ∈ s, {x | f x = z} := by
    ext x
    simp
  rw [hu, hs.encard_biUnion hd, finsum_mem_eq_finite_toFinset_sum _ hs,
    Finset.sum_congr rfl (fun z _ ↦ hf z), Finset.sum_const, nsmul_eq_mul,
    hs.encard_eq_coe_toFinset_card]

/-- The zero fibre of `n² - T²` splits over the kernel of `n + T`. -/
theorem countSquare {A : Type*} [AddCommGroup A] (T : A →+ A) (n a b c : ℕ)
    (hm : ∀ z : A, Set.encard {x : A | n • x - T x = z} = (a : ENat))
    (hp : ∀ z : A, Set.encard {x : A | n • x + T x = z} = (b : ENat))
    (hs : Set.encard {x : A | (n ^ 2) • x - T (T x) = 0} = (c : ENat)) :
    c = a * b := by
  have he : {x : A | (n ^ 2) • x - T (T x) = 0} =
      (fun x : A ↦ n • x - T x) ⁻¹' {z : A | n • z + T z = 0} := by
    ext x
    change (n ^ 2) • x - T (T x) = 0 ↔ n • (n • x - T x) + T (n • x - T x) = 0
    rw [nsmul_sub, map_sub, map_nsmul, sub_add_sub_cancel, pow_two, mul_nsmul]
  apply Nat.cast_injective (R := ENat)
  rw [← hs, he, encardPreimage _ _ a hm (Set.finite_of_encard_eq_coe (hp 0)),
    hp 0, Nat.cast_mul, mul_comm]

end MerelFD

namespace MerelFD

open CategoryTheory AlgebraicGeometry

variable {K : Type} [Field K] [Fintype K] {X : Over (Spec (.of K))}
  (G : ∀ Y : Over (Spec (.of K)), AddCommGroup (Y ⟶ X))

/-- The product formula for the ranks follows by counting geometric fibres.
No a priori degree polynomial or Tate-module theorem is used here. -/
theorem squareRanks (hX : IsAV X G) (F : X ⟶ X) (hF : FrobLocal.FrobOnPoints F)
    (r : ℕ) (hr : 1 ≤ r) (n : ℕ) (hn : n.Coprime (Fintype.card K)) (y : X.left) :
    let _ := G X
    ((n^2) • (𝟙 X : X ⟶ X) - (End.of F ^ (r*2)).asHom).left.finrank y =
      (n • (𝟙 X : X ⟶ X) - (End.of F ^ r).asHom).left.finrank y *
      (n • (𝟙 X : X ⟶ X) + (End.of F ^ r).asHom).left.finrank y := by
  let _ := G X
  let _ := G (testObj K)
  obtain ⟨T, hT⟩ := frobActs G hX (End.of F) hF
  have act (a b : ℕ) (x : testObj K ⟶ X) :
      x ≫ (a • (𝟙 X : X ⟶ X) - (End.of F ^ b).asHom) = a • x - (T ^ b) x := by
    let l := precompose G hX x
    change l _ = _
    rw [map_sub, map_nsmul, show l (𝟙 X) = x from Category.comp_id x,
      show l (End.of F ^ b).asHom = (T ^ b) x from hT b x]
  have act' (x : testObj K ⟶ X) :
      x ≫ (n • (𝟙 X : X ⟶ X) + (End.of F ^ r).asHom) = n • x + (T ^ r) x := by
    let l := precompose G hX x
    change l _ = _
    rw [map_add, map_nsmul, show l (𝟙 X) = x from Category.comp_id x,
      show l (End.of F ^ r).asHom = (T ^ r) x from hT r x]
  refine countSquare (T ^ r) n _ _ _ ?_ ?_ ?_
  · intro z
    have hf := mulSubPowFiniteEtale G hX F hF (r - 1) n hn
    rw [Nat.sub_add_cancel hr] at hf
    have h := pointRank hX.2.2.1 _ hf y z
    simp only [act] at h
    exact h
  · intro z
    have hf := mulAddPowFiniteEtale G hX F hF (r - 1) n hn
    rw [Nat.sub_add_cancel hr] at hf
    have h := pointRank hX.2.2.1 _ hf y z
    simp only [act'] at h
    exact h
  · have hf := mulSubPowFiniteEtale G hX F hF (r*2 - 1) (n^2) (hn.pow_left 2)
    rw [Nat.sub_add_cancel (show 1 ≤ r*2 by omega)] at hf
    have h := pointRank hX.2.2.1 _ hf y (0 : testObj K ⟶ X)
    have e (x : testObj K ⟶ X) : (T ^ (r * 2)) x = (T ^ r) ((T ^ r) x) := by
      rw [pow_mul, sq]
      rfl
    simp only [act, e] at h
    exact h

end MerelFD

namespace MerelFD

open Polynomial

/-- Normalized binary form for a symmetric divisor and a mixed term. -/
def mixed {g : ℕ} (c : Fin g → ℚ) (u v : ℚ) : ℚ :=
  u ^ g + ∑ i : Fin g, c i * (u ^ (g - (i.val + 1)) * v ^ (i.val + 1))

theorem mixed_mul {g : ℕ} (c : Fin g → ℚ) (n : ℚ) :
    mixed c (n ^ 2) 0 = n ^ (2 * g) := by
  simp [mixed, pow_mul]

/-- The pullback class along the affine line is quadratic in the parameter. -/
noncomputable def linePoly {g : ℕ} (r : ℚ) (c : Fin g → ℚ) : ℚ[X] :=
  (X ^ 2 + C r) ^ g + ∑ i : Fin g,
    C (c i) * ((X ^ 2 + C r) ^ (g - (i.val + 1)) * X ^ (i.val + 1))

theorem linePoly_eval {g : ℕ} (r : ℚ) (c : Fin g → ℚ) (t : ℚ) :
    (linePoly r c).eval t = mixed c (t ^ 2 + r) t := by
  simp only [linePoly, mixed, eval_add, eval_pow, eval_X, eval_C, eval_finsetSum, eval_mul]

theorem linePoly_degree {g : ℕ} (hg : 1 ≤ g) (r : ℚ) (c : Fin g → ℚ) :
    (linePoly r c).Monic ∧ (linePoly r c).natDegree = 2 * g := by
  let A : ℚ[X] := X ^ 2 + C r
  have hm : A.Monic := monic_X_pow_add_C r (by decide)
  have hd : A.natDegree = 2 := natDegree_X_pow_add_C
  have hpow : (A ^ g).natDegree = 2 * g := by rw [hm.natDegree_pow, hd, Nat.mul_comm]
  let B (i : Fin g) : ℚ[X] := C (c i) * (A ^ (g - (i.val + 1)) * X ^ (i.val + 1))
  have hb : (∑ i : Fin g, B i).natDegree ≤ 2 * g - 1 := by
    apply natDegree_sum_le_of_forall_le
    intro i _
    unfold B
    refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
    rw [hm.natDegree_pow, hd, natDegree_X_pow]
    omega
  have hlt : (∑ i : Fin g, B i).natDegree < (A ^ g).natDegree := by omega
  exact ⟨(hm.pow g).add_of_left (degree_lt_degree hlt),
    (natDegree_add_eq_left_of_natDegree_lt hlt).trans hpow⟩

end MerelFD

namespace MerelFD

open Polynomial

private theorem commonBasisDenominator {ι : Type} [Finite ι] (B : ι → ℚ[X]) :
    ∃ b : ℕ, 0 < b ∧ ∀ i, ∃ A : ℤ[X],
      A.map (Int.castRingHom ℚ) = C (b : ℚ) * B i := by
  let _ : Algebra ℤ[X] ℚ[X] := Polynomial.algebra ℤ ℚ
  have : IsLocalization ((Submonoid.pos ℤ).map C) ℚ[X] :=
    Polynomial.isLocalization (Submonoid.pos ℤ) ℚ
  obtain ⟨⟨_, b, hb, rfl⟩, h⟩ :=
    IsLocalization.exist_integer_multiples_of_finite ((Submonoid.pos ℤ).map C) B
  change 0 < b at hb
  refine ⟨b.toNat, by omega, fun i ↦ ?_⟩
  obtain ⟨A, hA⟩ := h i
  rw [Algebra.smul_def] at hA
  change A.map (Int.castRingHom ℚ) = (C b).map (Int.castRingHom ℚ) * B i at hA
  rw [Polynomial.map_C, Int.coe_castRingHom] at hA
  refine ⟨A, ?_⟩
  rw [hA, ← Int.cast_natCast, Int.toNat_of_nonneg hb.le]

/-- Interpolation at the fixed nodes `1 + i*q` gives a single denominator for the family. -/
theorem uniformDenominator (P : ℕ → ℚ[X]) (d q : ℕ) (hq : 0 < q)
    (hd : ∀ k, (P k).natDegree ≤ d)
    (he : ∀ k n : ℕ, n.Coprime q → ∃ z : ℤ, (P k).eval (n : ℚ) = (z : ℚ)) :
    ∃ b : ℕ, 0 < b ∧ ∀ k, ∃ A : ℤ[X],
      A.map (Int.castRingHom ℚ) = C (b : ℚ) * P k := by
  let v : Fin (d + 1) → ℚ := fun i ↦ ((1 + i.val * q : ℕ) : ℚ)
  have hv : Function.Injective v := by
    intro i j h
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hq (Nat.add_left_cancel (Nat.cast_injective h)))
  obtain ⟨b, hb, hB⟩ := commonBasisDenominator (Lagrange.basis Finset.univ v)
  choose B hB' using hB
  refine ⟨b, hb, fun k ↦ ?_⟩
  have hin : ∀ i, ∃ z : ℤ, (P k).eval (v i) = (z : ℚ) := fun i ↦
    he k (1 + i.val * q) ((Nat.coprime_add_mul_right_left _ _ _).mpr (Nat.coprime_one_left _))
  choose z hz using hin
  have hdeg : (P k).degree < (Finset.univ : Finset (Fin (d + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt (degree_le_of_natDegree_le (hd k)) (Nat.cast_lt.mpr d.lt_succ_self)
  refine ⟨∑ i, C (z i) * B i, ?_⟩
  rw [Polynomial.map_sum, Lagrange.eq_interpolate hv.injOn hdeg,
    Lagrange.interpolate_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Polynomial.map_mul, Polynomial.map_C, Int.coe_castRingHom, hB' i, hz i, mul_left_comm]

end MerelFD

namespace MerelFD

open Polynomial

private theorem clearSquaring {b : ℕ} {A B : ℤ[X]} {P Q : ℚ[X]}
    (hA : A.map (Int.castRingHom ℚ) = C (b : ℚ) * P)
    (hB : B.map (Int.castRingHom ℚ) = C (b : ℚ) * Q)
    (hsq : Q.comp (X ^ 2) = P * P.comp (-X)) :
    A * A.comp (-X) = C (b : ℤ) * B.comp (X ^ 2) := by
  apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  simp only [Polynomial.map_mul, map_comp, Polynomial.map_neg, map_X, map_C,
    Polynomial.map_pow, hA, hB, mul_comp, C_comp, hsq, Int.coe_castRingHom, Int.cast_natCast]
  rw [mul_mul_mul_comm, mul_assoc]

private theorem reduceDenominator {b p : ℕ} {A B : ℤ[X]} {P : ℚ[X]}
    (hp : p.Prime) (hpb : p ∣ b)
    (hA : A.map (Int.castRingHom ℚ) = C (b : ℚ) * P)
    (hsq : A * A.comp (-X) = C (b : ℤ) * B.comp (X ^ 2)) :
    ∃ D : ℤ[X], D.map (Int.castRingHom ℚ) = C ((b / p : ℕ) : ℚ) * P := by
  have hprime : Prime (C (p : ℤ)) :=
    prime_C_iff.mpr (Nat.prime_iff_prime_int.mp hp)
  have hdvd : C (p : ℤ) ∣ A * A.comp (-X) := by
    rw [hsq]
    exact dvd_mul_of_dvd_left (map_dvd C (Int.natCast_dvd_natCast.mpr hpb)) _
  have hdiv : C (p : ℤ) ∣ A := by
    rcases hprime.dvd_or_dvd hdvd with h | h
    · exact h
    · simpa only [C_comp] using (dvd_comp_neg_X_iff _ _).mp h
  obtain ⟨D, hD⟩ := hdiv
  refine ⟨D, ?_⟩
  have hn : C (p : ℚ) ≠ 0 := C_ne_zero.mpr (Nat.cast_ne_zero.mpr hp.ne_zero)
  apply mul_left_cancel₀ hn
  simp only [hD, Polynomial.map_mul, map_C, Int.coe_castRingHom, Int.cast_natCast] at hA
  rw [hA, ← mul_assoc, ← map_mul, ← Nat.cast_mul, Nat.mul_div_cancel' hpb]

/-- Squaring the roots rules out every prime divisor of a least common denominator. -/
theorem integralOfSquaring (P : ℕ → ℚ[X])
    (hsq : ∀ k, (P (k + 1)).comp (X ^ 2) = P k * (P k).comp (-X))
    (hden : ∃ b : ℕ, 0 < b ∧ ∀ k, ∃ A : ℤ[X],
      A.map (Int.castRingHom ℚ) = C (b : ℚ) * P k) :
    ∃ A : ℤ[X], A.map (Int.castRingHom ℚ) = P 0 := by
  classical
  let b := Nat.find hden
  have hb : 0 < b ∧ ∀ k, ∃ A : ℤ[X],
      A.map (Int.castRingHom ℚ) = C (b : ℚ) * P k := Nat.find_spec hden
  have hone : b = 1 := by
    by_contra hne
    obtain ⟨p, hp, hpb⟩ := Nat.exists_prime_and_dvd hne
    have hmin : b ≤ b / p := by
      apply Nat.find_min' hden
      refine ⟨Nat.div_pos (Nat.le_of_dvd hb.1 hpb) hp.pos, fun k => ?_⟩
      obtain ⟨A, hA⟩ := hb.2 k
      obtain ⟨B, hB⟩ := hb.2 (k + 1)
      exact reduceDenominator hp hpb hA (clearSquaring hA hB (hsq k))
    exact (not_le_of_gt (Nat.div_lt_self hb.1 hp.one_lt)) hmin
  obtain ⟨A, hA⟩ := hb.2 0
  exact ⟨A, by simpa only [hone, Nat.cast_one, map_one, one_mul] using hA⟩

end MerelFD
namespace MerelFD

open Polynomial

variable {R : Type*} [CommRing R] [CharZero R] [IsDomain R]

/-- Evaluation on the progression `1 + q * k` suffices for uniqueness. -/
theorem eqOfEvalCoprime {q : ℕ} (hq : 0 < q) (P Q : R[X])
    (h : ∀ n : ℕ, n.Coprime q → P.eval (n : R) = Q.eval (n : R)) : P = Q := by
  let f : ℕ → R := fun k => ((1 + q * k : ℕ) : R)
  have hf : Function.Injective f := by
    intro i j hij
    have he : 1 + q * i = 1 + q * j := Nat.cast_injective (R := R) hij
    exact Nat.eq_of_mul_eq_mul_left hq (Nat.add_left_cancel he)
  apply P.eq_of_infinite_eval_eq Q
  apply (Set.infinite_range_of_injective hf).mono
  rintro _ ⟨k, rfl⟩
  exact h (1 + q * k) ((Nat.coprime_add_mul_left_left 1 q k).mpr (by simp))

/-- Conditional comparison for a given matrix. The coefficient map may, for example,
be the inclusion of the integers or rationals into an ℓ-adic field. -/
theorem tateComparison {A : Type*} [CommSemiring A] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ℕ} (hq : 0 < q) (f : A →+* R) (P : A[X]) (T : Matrix ι ι R)
    (hdet : ∀ n : ℕ, n.Coprime q →
      f (P.eval (n : A)) = (Matrix.scalar ι (n : R) - T).det) :
    P.map f = T.charpoly := by
  apply eqOfEvalCoprime hq
  intro n hn
  rw [Polynomial.eval_map, Polynomial.eval₂_at_natCast, Matrix.eval_charpoly]
  exact hdet n hn

end MerelFD
namespace MerelFD

open Polynomial

/-- Values on the progression 1 + q j suffice to detect the polynomial identity. -/
theorem sqRelation {q : ℕ} (hq : 0 < q) (P : ℕ → ℚ[X])
    (he : ∀ k n : ℕ, n.Coprime q →
      (P (k+1)).eval ((n : ℚ)^2) = (P k).eval (n : ℚ) * (P k).eval (-(n : ℚ))) (k : ℕ) :
    (P (k+1)).comp (X^2) = P k * (P k).comp (-X) := by
  apply eqOfEvalCoprime hq
  intro n hn
  simp only [eval_comp, eval_pow, eval_X, eval_mul, eval_neg]
  exact he k n hn

theorem descend {q g : ℕ} (hq : 0 < q) (P : ℕ → ℚ[X])
    (hd : ∀ k, (P k).Monic ∧ (P k).natDegree = 2*g)
    (he : ∀ k n : ℕ, n.Coprime q → ∃ z : ℤ, (P k).eval (n : ℚ) = (z : ℚ))
    (hs : ∀ k n : ℕ, n.Coprime q →
      (P (k+1)).eval ((n : ℚ)^2) = (P k).eval (n : ℚ) * (P k).eval (-(n : ℚ))) :
    ∃ A : ℤ[X], A.Monic ∧ A.natDegree = 2*g ∧
      ∀ n : ℕ, ((A.eval (n : ℤ) : ℤ) : ℚ) = (P 0).eval (n : ℚ) := by
  have hb := uniformDenominator P (2*g) q hq (fun k => (hd k).2.le) he
  obtain ⟨A, hA⟩ := integralOfSquaring P (sqRelation hq P hs) hb
  have hi : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
  refine ⟨A, monic_of_injective hi (hA.symm ▸ (hd 0).1), ?_, ?_⟩
  · rw [← natDegree_map_eq_of_injective hi A, hA, (hd 0).2]
  · intro n
    rw [← hA, ← map_natCast (Int.castRingHom ℚ) n, eval_map_apply]
    rfl

end MerelFD

namespace MerelFD

open CategoryTheory AlgebraicGeometry

variable {K : Type} [Field K] [Fintype K] {X : Over (Spec (.of K))}
  (G : ∀ Y : Over (Spec (.of K)), AddCommGroup (Y ⟶ X))

/-- For a symmetric divisor H with F*H = q H, the two pullbacks at n
and -n have classes (n² + q^r)H ± n Bᵣ. The coefficients below are
the normalized mixed intersections in the plane spanned by H and Bᵣ.
Only one base point and exponents r = 2^k are needed. -/
def MixedRanks (g : ℕ) (F : X ⟶ X) (y : X.left) : Prop :=
  let _ := G X
  ∀ k : ℕ, ∃ c : Fin g → ℚ, ∀ n : ℕ, n.Coprime (Fintype.card K) →
    let u := (n : ℚ)^2 + (Fintype.card K : ℚ)^(2^k : ℕ)
    let f := (End.of F ^ (2^k : ℕ)).asHom
    mixed c u n = ((n • (𝟙 X : X ⟶ X) - f).left.finrank y : ℚ) ∧
    mixed c u (-(n : ℚ)) = ((n • (𝟙 X : X ⟶ X) + f).left.finrank y : ℚ)

theorem assemble {g : ℕ} (hg : 1 ≤ g) (hX : IsAV X G)
    (hdim : topologicalKrullDim X.left = g) (F : X ⟶ X) (hF : FrobLocal.FrobOnPoints F)
    (y : X.left) (hmix : MixedRanks G g F y) :
    let _ := G X
    ∃ P : Polynomial ℤ, P.Monic ∧ P.natDegree = 2*g ∧
      ∀ n : ℕ, Nat.Coprime n (Fintype.card K) →
        ∀ z : X.left, P.eval (n : ℤ) = ((n • (𝟙 X : X ⟶ X) - F).left.finrank z : ℤ) := by
  classical
  let _ := G X
  unfold MixedRanks at hmix
  choose c hc using hmix
  let P := fun k : ℕ => linePoly ((Fintype.card K : ℚ)^(2^k : ℕ)) (c k)
  let f := fun k : ℕ => (End.of F ^ (2^k : ℕ)).asHom
  have hminus (k n : ℕ) (hn : n.Coprime (Fintype.card K)) :
      (P k).eval (n : ℚ) = ((n • (𝟙 X : X ⟶ X) - f k).left.finrank y : ℚ) :=
    (linePoly_eval _ _ _).trans (hc k n hn).1
  have hplus (k n : ℕ) (hn : n.Coprime (Fintype.card K)) :
      (P k).eval (-(n : ℚ)) = ((n • (𝟙 X : X ⟶ X) + f k).left.finrank y : ℚ) := by
    unfold P
    rw [linePoly_eval, neg_sq]
    exact (hc k n hn).2
  have he (k n : ℕ) (hn : n.Coprime (Fintype.card K)) :
      ∃ z : ℤ, (P k).eval (n : ℚ) = (z : ℚ) := by
    refine ⟨((n • (𝟙 X : X ⟶ X) - f k).left.finrank y : ℤ), ?_⟩
    rw [Int.cast_natCast, hminus k n hn]
  have hs (k n : ℕ) (hn : n.Coprime (Fintype.card K)) :
      (P (k+1)).eval ((n : ℚ)^2) = (P k).eval (n : ℚ) * (P k).eval (-(n : ℚ)) := by
    rw [← Nat.cast_pow, hminus (k+1) _ (hn.pow_left 2), hminus k n hn, hplus k n hn,
      ← Nat.cast_mul]
    apply congrArg (Nat.cast : ℕ → ℚ)
    unfold f
    rw [pow_succ 2 k]
    exact squareRanks G hX F hF _ (Nat.one_le_pow k 2 (by decide)) n hn y
  obtain ⟨A, hm, hd, hv⟩ := descend (g := g) (Fintype.card_pos (α := K)) P
    (fun k => linePoly_degree hg _ _) he hs
  refine ⟨A, hm, hd, ?_⟩
  intro n hn z
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_natCast, hv, hminus 0 n hn, degreeAt G hg hX hdim F hF n hn z y]
  simp only [f, pow_zero, pow_one]

end MerelFD

namespace MerelFD

/-- The symmetric pullback identity determines both signs of a translate. -/
theorem pullQuadratic {A W : Type*} [AddCommGroup A] [AddCommGroup W] [Module ℚ W]
    (D : A → W) (e f : A) (hs : ∀ x, D (-x) = D x)
    (hc : ∀ x, D (x + e) + D (x - e) = D x + D x + (D e + D e)) :
    ∃ B : W, ∀ n : ℕ,
      D (n • e - f) = (n : ℚ)^2 • D e + D f + (n : ℚ) • B ∧
      D (n • e + f) = (n : ℚ)^2 • D e + D f - (n : ℚ) • B := by
  let B := D (e - f) - D e - D f
  have line (a b : W) (v : A) (h0 : D v = a) (h1 : D (e + v) = D e + a + b) :
      ∀ n : ℕ, D (n • e + v) = (n : ℚ)^2 • D e + a + (n : ℚ) • b := by
    intro n
    induction n using Nat.twoStepInduction with
    | zero => simp [h0]
    | one => simp [h1]
    | more n ih0 ih1 =>
      have h := hc ((n+1) • e + v)
      rw [show (n+1) • e + v + e = (n+2) • e + v by rw [succ_nsmul e (n+1)]; abel,
        show (n+1) • e + v - e = n • e + v by rw [succ_nsmul]; abel, ih0, ih1] at h
      rw [eq_sub_of_add_eq h]
      push_cast
      module
  refine ⟨B, fun n => ⟨?_, ?_⟩⟩
  · rw [sub_eq_add_neg]
    exact line (D f) B (-f) (hs f) (by unfold B; rw [sub_eq_add_neg e f]; abel) n
  · have h := hc f
    rw [show f - e = -(e - f) by abel, hs, add_comm f e] at h
    have hp := line (D f) (-B) f rfl (by
      rw [eq_sub_of_add_eq h]
      unfold B
      abel) n
    rw [smul_neg, ← sub_eq_add_neg] at hp
    exact hp

end MerelFD

namespace MerelFD

open CategoryTheory AlgebraicGeometry

variable {K : Type} [Field K] [Fintype K] {X : Over (Spec (.of K))}
  (G : ∀ Y : Over (Spec (.of K)), AddCommGroup (Y ⟶ X))

/-- Sufficient geometric data: D(f) represents f*H, and V the normalized
top intersection number. No construction of D or V is implicit. -/
def HasPullbackData (g : ℕ) (F : X ⟶ X) (y : X.left) : Prop :=
  let _ := G X
  let e := (𝟙 X : X ⟶ X)
  ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℚ W) (D : (X ⟶ X) → W) (V : W → ℚ),
    D 0 = 0 ∧
    (∀ f, D (-f) = D f) ∧
    (∀ f, D (f + e) + D (f - e) = D f + D f + (D e + D e)) ∧
    (∀ r : ℕ, D (End.of F ^ r).asHom = (Fintype.card K : ℚ)^r • D e) ∧
    (∀ B : W, ∃ c : Fin g → ℚ, ∀ u v : ℚ, V (u • D e + v • B) = mixed c u v) ∧
    (∀ f : X ⟶ X, IsFinite f.left ∧ Etale f.left →
      V (D f) = (f.left.finrank y : ℚ))

theorem degreeOfPullbackData {g : ℕ} (hX : IsAV X G) (F : X ⟶ X)
    (hF : FrobLocal.FrobOnPoints F) (y : X.left) (h : HasPullbackData G g F y) :
    let _ := G X
    (∀ n : ℕ, n.Coprime (Fintype.card K) →
      (n • (𝟙 X : X ⟶ X)).left.finrank y = n ^ (2*g)) ∧ MixedRanks G g F y := by
  let _ := G X
  obtain ⟨W, hW, hQ, D, V, h0, hs, hc, hf, hm, hdeg⟩ := h
  let e := (𝟙 X : X ⟶ X)
  constructor
  · intro n hn
    have hD : D (n • e) = (n : ℚ)^2 • D e := by
      clear hn
      induction n using Nat.twoStepInduction with
      | zero => simp [h0]
      | one => simp
      | more n ih0 ih1 =>
        have hrec := hc ((n+1) • e)
        change D ((n+1) • e + e) + D ((n+1) • e - e) = _ at hrec
        rw [← succ_nsmul, show (n+1) • e - e = n • e by rw [succ_nsmul]; abel, ih0, ih1] at hrec
        rw [eq_sub_of_add_eq hrec]
        dsimp only [e]
        push_cast
        module
    obtain ⟨c,hc'⟩ := hm 0
    have hn' := hc' ((n : ℚ)^2) 0
    rw [zero_smul, add_zero, mixed_mul] at hn'
    apply Nat.cast_injective (R := ℚ)
    rw [← hdeg _ (mulFiniteEtale G hX n hn), Nat.cast_pow]
    change V (D (n • e)) = _
    rw [hD]
    exact hn'
  · intro k
    let a := (End.of F ^ (2^k : ℕ)).asHom
    obtain ⟨B, hb⟩ := pullQuadratic D e a hs hc
    obtain ⟨c, hv⟩ := hm B
    refine ⟨c, fun n hn => ?_⟩
    have hpow := hf (2^k)
    change D a = _ at hpow
    have hr := Nat.one_le_pow k 2 (by decide)
    have h₁ := mulSubPowFiniteEtale G hX F hF (2^k-1) n hn
    have h₂ := mulAddPowFiniteEtale G hX F hF (2^k-1) n hn
    rw [Nat.sub_add_cancel hr] at h₁ h₂
    constructor
    · rw [← hdeg _ h₁, ← hv, add_smul]
      exact congrArg V (by rw [← hpow]; exact (hb n).1.symm)
    · rw [← hdeg _ h₂, ← hv, add_smul, neg_smul, ← sub_eq_add_neg]
      exact congrArg V (by rw [← hpow]; exact (hb n).2.symm)

end MerelFD

theorem Conjectures.Erdos.MerelFrobeniusDegree : (by
  classical
  exact
    ∀ (K : Type) [Field K] [Fintype K],
    let S := AlgebraicGeometry.Spec (CommRingCat.of K)
    let O := CategoryTheory.Over S
    let H := fun X Y : O => Quiver.Hom X Y
    let m := fun {X Y Z : O} (f : H X Y) (g : H Y Z) => CategoryTheory.CategoryStruct.comp f g
    let pt : O := CategoryTheory.Over.mk (CategoryTheory.CategoryStruct.id S)
    let L := AlgebraicClosure K
    let q := CategoryTheory.Over.mk (AlgebraicGeometry.Spec.map
      (CommRingCat.ofHom (algebraMap K L)))
    let π := AlgebraicGeometry.Spec.map
      (CommRingCat.ofHom (FiniteField.frobeniusAlgHom K L).toRingHom)
    ∀ g : ℕ, 1 ≤ g →
    let AV := fun (X : O) (G : ∀ Y : O, AddCommGroup (H Y X)) =>
      AlgebraicGeometry.IsProper X.hom ∧ AlgebraicGeometry.Smooth X.hom ∧ AlgebraicGeometry.GeometricallyConnected X.hom ∧
      ∀ (Y Z : O) (f : H Y Z) (u v : H Z X), m f (@Add.add _ (G Z).toAdd u v) = @Add.add _ (G Y).toAdd (m f u) (m f v)
    ∀ (X : O) (G : ∀ Y : O, AddCommGroup (H Y X)), AV X G →
    topologicalKrullDim X.left = g →
    let frob := fun F : H X X => ∀ x : H q X,
      (m x F).left = CategoryTheory.CategoryStruct.comp π x.left
    ∀ F : H X X, frob F →
    letI : AddCommGroup (H X X) := G X
    let D := fun n : ℕ => n • (CategoryTheory.CategoryStruct.id X : H X X) - F
    let degree := fun P : Polynomial ℤ =>
      P.Monic ∧ P.natDegree = 2*g ∧
      ∀ n : ℕ, Nat.Coprime n (Fintype.card K) →
        ∀ y : X.left, P.eval (n : ℤ) = (AlgebraicGeometry.Scheme.Hom.finrank (D n).left y : ℤ)
    ∃ P : Polynomial ℤ, degree P) := by
  classical
  intro K _ _ S O H m pt L q π g hg AV X G hX hdim frob F hF D degree
  have : GeometricallyConnected X.hom := hX.2.2.1
  have : ConnectedSpace X.left :=
    GeometricallyConnected.connectedSpace_of_subsingleton (f := X.hom)
  let y : X.left := Classical.arbitrary X.left
  apply MerelFD.assemble G hg hX hdim F hF y
  have : IsProper X.hom := hX.1
  have : Smooth X.hom := hX.2.1
  have : AlgebraicGeometry.IsReduced X.left :=
    MerelFD.Rigidity.reduced_of_smooth X.hom (fun R _ _ _ => FrobLocal.smooth_reduced K R)
  let P : MerelFD.Intersection.PointLaw X := ⟨G, hX.2.2.2⟩
  have hf := MerelFD.Intersection.frobeniusOnStalks_of_affine F
    (fun j _ => FrobLocal.affine_frob F hF j)
  have hp : MerelFD.HasPullbackData G g F y :=
    MerelFD.Intersection.normalized_degree (AlgebraicClosure K) P hdim F
      (fun I hI r => MerelFD.Intersection.comap_frobenius_pow_baseChange F hf I hI r _) y
      (MerelFD.Cube.has_polarization (AlgebraicClosure K) P)
  exact (MerelFD.degreeOfPullbackData G hX F hF y hp).2
