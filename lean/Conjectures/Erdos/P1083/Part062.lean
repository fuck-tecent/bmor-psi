import Mathlib
import Conjectures.Erdos.P1083.Part042
import Conjectures.Erdos.P1083.Part054

-- Adapted and regrouped for 4.36.0 for the distance exponent problem.
-- Portions from distinct-distances-lean4, Copyright 2026 Yao Xu, and openai/math.
-- Apache License, Version 2.0. See LICENSE and the notices in P1083.

-- DistinctDistances.TrackD.ProductTangents
noncomputable section
namespace DistinctDistances.TrackD
open scoped BigOperators Classical
noncomputable section
variable {d : ℕ}
def productLinearEquiv : (Point d × Point d) ≃ₗ[ℂ] Point (d + d) where
  toFun p := productPoint p.1 p.2
  invFun p := (productLeft p, productRight p)
  left_inv p := by
    apply Prod.ext
    · funext i
      change pairPt p.1 p.2 (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i))) = p.1 i
      rw [Equiv.symm_apply_apply]
      rfl
    · funext i
      change pairPt p.1 p.2 (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr i))) = p.2 i
      rw [Equiv.symm_apply_apply]
      rfl
  right_inv := productPoint_left_right
  map_add' p q := by
    funext i
    change Sum.elim (p.1 + q.1) (p.2 + q.2) (finSumFinEquiv.symm i) =
      Sum.elim p.1 p.2 (finSumFinEquiv.symm i) + Sum.elim q.1 q.2 (finSumFinEquiv.symm i)
    cases finSumFinEquiv.symm i <;> rfl
  map_smul' c p := by
    funext i
    change Sum.elim (c • p.1) (c • p.2) (finSumFinEquiv.symm i) =
      c * Sum.elim p.1 p.2 (finSumFinEquiv.symm i)
    cases finSumFinEquiv.symm i <;> rfl
theorem pairFixRight_pderiv (f : PairPoly d) (y : Point d) (i : Fin d) :
    MvPolynomial.pderiv i (pairFixRight f y) =
      pairFixRight (MvPolynomial.pderiv (Sum.inl i) f) y := by
  exact (MvPolynomial.aeval_sumElim_pderiv_inl f y i).symm
theorem pairFixLeft_pderiv (f : PairPoly d) (x : Point d) (i : Fin d) :
    MvPolynomial.pderiv i (pairFixLeft f x) =
      pairFixLeft (MvPolynomial.pderiv (Sum.inr i) f) x := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [pairFixLeft]
  | add f g hf hg => simp_all [pairFixLeft]
  | mul_X f j hf =>
    simp only [pairFixLeft, map_mul, MvPolynomial.aeval_X, Derivation.leibniz,
      MvPolynomial.pderiv_X, map_add, smul_eq_mul] at *
    cases j <;> simp_all [Pi.single_apply]
@[simp] theorem pairFixRight_rename_inl (f : Poly d) (y : Point d) :
    pairFixRight (MvPolynomial.rename Sum.inl f) y = f := by
  simp only [pairFixRight, MvPolynomial.aeval_rename, Function.comp_def, Sum.elim_inl]
  simp
@[simp] theorem pairFixLeft_rename_inr (f : Poly d) (x : Point d) :
    pairFixLeft (MvPolynomial.rename Sum.inr f) x = f := by
  simp only [pairFixLeft, MvPolynomial.aeval_rename, Function.comp_def, Sum.elim_inr]
  simp
@[simp] theorem pairFixLeft_rename_inl (f : Poly d) (x : Point d) :
    pairFixLeft (MvPolynomial.rename Sum.inl f) x = MvPolynomial.C (MvPolynomial.eval x f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [pairFixLeft]
  | add f g hf hg => simp_all [pairFixLeft]
  | mul_X f i hf => simp_all [pairFixLeft]
@[simp] theorem pairFixRight_rename_inr (f : Poly d) (y : Point d) :
    pairFixRight (MvPolynomial.rename Sum.inr f) y = MvPolynomial.C (MvPolynomial.eval y f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [pairFixRight]
  | add f g hf hg => simp_all [pairFixRight]
  | mul_X f i hf => simp_all [pairFixRight]
@[simp] theorem differential_C (c : ℂ) (x : Point d) : differential (MvPolynomial.C c) x = 0 := by
  ext v
  simp [differential]
theorem differential_product (f : Poly (d + d)) (x y v w : Point d) :
    differential f (productPoint x y) (productPoint v w) =
      differential (pairFixRight (MvPolynomial.rename finSumFinEquiv.symm f) y) x v +
      differential (pairFixLeft (MvPolynomial.rename finSumFinEquiv.symm f) x) y w := by
  let F : PairPoly d := MvPolynomial.rename finSumFinEquiv.symm f
  have hderiv (j : Fin d ⊕ Fin d) :
      MvPolynomial.eval (pairPt x y) (MvPolynomial.pderiv j F) =
        MvPolynomial.eval (productPoint x y)
          (MvPolynomial.pderiv (finSumFinEquiv j) f) := by
    have hp := MvPolynomial.pderiv_rename finSumFinEquiv.symm.injective
      (finSumFinEquiv j) f
    simpa only [Equiv.symm_apply_apply, F, eval_product_rename] using
      congrArg (MvPolynomial.eval (pairPt x y)) hp
  have hleft (i : Fin d) :
      MvPolynomial.eval x (MvPolynomial.pderiv i (pairFixRight F y)) =
        MvPolynomial.eval (productPoint x y)
          (MvPolynomial.pderiv (finSumFinEquiv (Sum.inl i)) f) := by
    rw [pairFixRight_pderiv, eval_pairFixRight]
    exact hderiv (Sum.inl i)
  have hright (i : Fin d) :
      MvPolynomial.eval y (MvPolynomial.pderiv i (pairFixLeft F x)) =
        MvPolynomial.eval (productPoint x y)
          (MvPolynomial.pderiv (finSumFinEquiv (Sum.inr i)) f) := by
    rw [pairFixLeft_pderiv, eval_pairFixLeft]
    exact hderiv (Sum.inr i)
  change differential f (productPoint x y) (productPoint v w) =
    differential (pairFixRight F y) x v + differential (pairFixLeft F x) y w
  simp only [differential, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.proj_apply, smul_eq_mul]
  change (∑ i : Fin (d + d), MvPolynomial.eval (productPoint x y)
      (MvPolynomial.pderiv i f) * productPoint v w i) =
    (∑ i : Fin d, MvPolynomial.eval x (MvPolynomial.pderiv i (pairFixRight F y)) * v i) +
      ∑ i : Fin d, MvPolynomial.eval y (MvPolynomial.pderiv i (pairFixLeft F x)) * w i
  simp_rw [hleft, hright]
  rw [← finSumFinEquiv.sum_comp]
  simp only [Fintype.sum_sum_type, productPoint, Function.comp_apply,
    Equiv.symm_apply_apply, pairPt, Sum.elim_inl, Sum.elim_inr]
theorem product_tangent_space (X Y : AffineVariety d) (x y : Point d)
    (hx : x ∈ X) (hy : y ∈ Y) :
    ((X.tangentSpace x).prod (Y.tangentSpace y)).map productLinearEquiv.toLinearMap =
      (productVariety X Y).tangentSpace (productPoint x y) := by
  apply le_antisymm
  · intro p hp
    obtain ⟨⟨v, w⟩, hmem, rfl⟩ := Submodule.mem_map.mp hp
    rcases hmem with ⟨hv, hw⟩
    simp only [AffineVariety.tangentSpace, Submodule.mem_iInf, LinearMap.mem_ker]
    intro f
    have hf (a : Point d) (ha : a ∈ X) (b : Point d) (hb : b ∈ Y) :
        MvPolynomial.eval (productPoint a b) f.val = 0 :=
      f.property (productPoint a b) ⟨a, ha, b, hb, rfl⟩
    have hleft : pairFixRight (MvPolynomial.rename finSumFinEquiv.symm f.val) y ∈ X.ideal :=
      (mem_ideal_iff_eval_zero X _).mpr (by
        intro a ha
        simpa using hf a ha y hy)
    have hright : pairFixLeft (MvPolynomial.rename finSumFinEquiv.symm f.val) x ∈ Y.ideal :=
      (mem_ideal_iff_eval_zero Y _).mpr (by
        intro b hb
        simpa using hf x hx b hb)
    have hv0 : differential (pairFixRight (MvPolynomial.rename finSumFinEquiv.symm f.val) y) x v = 0 :=
      (Submodule.mem_iInf _).mp hv ⟨_, hleft⟩
    have hw0 : differential (pairFixLeft (MvPolynomial.rename finSumFinEquiv.symm f.val) x) y w = 0 :=
      (Submodule.mem_iInf _).mp hw ⟨_, hright⟩
    change differential f.val (productPoint x y) (productPoint v w) = 0
    rw [differential_product]
    rw [hv0, hw0, add_zero]
  · intro p hp
    let v := productLeft p
    let w := productRight p
    have hpvw : productPoint v w = p := productPoint_left_right p
    refine Submodule.mem_map.mpr ⟨(v, w), ?_, ?_⟩
    · change v ∈ X.tangentSpace x ∧ w ∈ Y.tangentSpace y
      constructor
      · simp only [AffineVariety.tangentSpace, Submodule.mem_iInf, LinearMap.mem_ker]
        intro f
        let F : Poly (d + d) := MvPolynomial.rename (fun i => finSumFinEquiv (Sum.inl i)) f.val
        have hF : F ∈ (productVariety X Y).ideal := by
          intro q hq
          obtain ⟨a, ha, b, hb, rfl⟩ := hq
          change MvPolynomial.eval (productPoint a b)
            (MvPolynomial.rename (fun i => finSumFinEquiv (Sum.inl i)) f.val) = 0
          rw [eval_product_left_rename]
          exact ha f.val f.property
        have hh := (Submodule.mem_iInf _).mp hp ⟨F, hF⟩
        change differential F (productPoint x y) p = 0 at hh
        rw [← hpvw, differential_product] at hh
        have hrename : MvPolynomial.rename finSumFinEquiv.symm F = MvPolynomial.rename Sum.inl f.val := by
          have hfun : finSumFinEquiv.symm ∘ (fun i : Fin d => finSumFinEquiv (Sum.inl i)) =
              (Sum.inl : Fin d → Fin d ⊕ Fin d) := by
            funext i
            exact Equiv.symm_apply_apply finSumFinEquiv (Sum.inl i)
          dsimp only [F]
          rw [MvPolynomial.rename_rename, hfun]
        rw [hrename, pairFixRight_rename_inl, pairFixLeft_rename_inl,
          differential_C, LinearMap.zero_apply, add_zero] at hh
        exact hh
      · simp only [AffineVariety.tangentSpace, Submodule.mem_iInf, LinearMap.mem_ker]
        intro f
        let F : Poly (d + d) := MvPolynomial.rename (fun i => finSumFinEquiv (Sum.inr i)) f.val
        have hF : F ∈ (productVariety X Y).ideal := by
          intro q hq
          obtain ⟨a, ha, b, hb, rfl⟩ := hq
          change MvPolynomial.eval (productPoint a b)
            (MvPolynomial.rename (fun i => finSumFinEquiv (Sum.inr i)) f.val) = 0
          rw [eval_product_right_rename]
          exact hb f.val f.property
        have hh := (Submodule.mem_iInf _).mp hp ⟨F, hF⟩
        change differential F (productPoint x y) p = 0 at hh
        rw [← hpvw, differential_product] at hh
        have hrename : MvPolynomial.rename finSumFinEquiv.symm F = MvPolynomial.rename Sum.inr f.val := by
          have hfun : finSumFinEquiv.symm ∘ (fun i : Fin d => finSumFinEquiv (Sum.inr i)) =
              (Sum.inr : Fin d → Fin d ⊕ Fin d) := by
            funext i
            exact Equiv.symm_apply_apply finSumFinEquiv (Sum.inr i)
          dsimp only [F]
          rw [MvPolynomial.rename_rename, hfun]
        rw [hrename, pairFixRight_rename_inr, pairFixLeft_rename_inr,
          differential_C, LinearMap.zero_apply, zero_add] at hh
        exact hh
    · exact hpvw
def prodSubmoduleEquiv (U V : Submodule ℂ (Point d)) : U.prod V ≃ₗ[ℂ] U × V where
  toFun p := (⟨p.val.1, p.property.1⟩, ⟨p.val.2, p.property.2⟩)
  invFun p := ⟨(p.1.val, p.2.val), p.1.property, p.2.property⟩
  left_inv p := by rfl
  right_inv p := by rfl
  map_add' p q := by rfl
  map_smul' c p := by rfl
theorem product_tangent_finrank (X Y : AffineVariety d) (x y : Point d)
    (hx : x ∈ X) (hy : y ∈ Y) :
    Module.finrank ℂ ((productVariety X Y).tangentSpace (productPoint x y)) =
      Module.finrank ℂ (X.tangentSpace x) + Module.finrank ℂ (Y.tangentSpace y) := by
  rw [← product_tangent_space X Y x y hx hy, LinearEquiv.finrank_map_eq]
  exact (prodSubmoduleEquiv (X.tangentSpace x) (Y.tangentSpace y)).finrank_eq.trans
    Module.finrank_prod
theorem ForGeneralPoint.on_product {X Y : AffineVariety d}
    {Q : Point (d + d) → Prop} (h : ForGeneralPoint (productVariety X Y) Q) :
    ForGeneralPair X Y (fun x y => Q (productPoint x y)) := by
  obtain ⟨g, ⟨p, hp, hgp⟩, hQ⟩ := h
  have hp' : productLeft p ∈ X ∧ productRight p ∈ Y := by
    change p ∈ (productVariety X Y).points at hp
    rw [productVariety_points] at hp
    exact hp
  refine ⟨MvPolynomial.rename finSumFinEquiv.symm g,
    ⟨productLeft p, hp'.1, productRight p, hp'.2, ?_⟩, ?_⟩
  · simpa only [eval_product_rename, productPoint_left_right] using hgp
  · intro x hx y hy hn
    apply hQ (productPoint x y)
    · exact AffineVariety.subset_closure _ ⟨x, hx, y, hy, rfl⟩
    · simpa only [eval_product_rename] using hn
theorem product_dimension (X Y : AffineVariety d)
    (hX : X.IsIrreducible) (hY : Y.IsIrreducible) :
    (productVariety X Y).dimension = X.dimension + Y.dimension := by
  have hdx := (general_tangent_finrank X hX).on_left (irreducible_points_nonempty Y hY)
  have hdy := (general_tangent_finrank Y hY).on_right (irreducible_points_nonempty X hX)
  have hdprod := (general_tangent_finrank (productVariety X Y)
    (productVariety_irreducible X Y hX hY)).on_product
  obtain ⟨x, hx, y, hy, ⟨hdx, hdy⟩, hdprod⟩ := ((hdx.and hX hY hdy).and hX hY hdprod).exists
  rw [← hdprod, product_tangent_finrank X Y x y hx hy, hdx, hdy]
end
end DistinctDistances.TrackD
end

-- DistinctDistances.TrackD.PolynomialDifferentials
noncomputable section
namespace DistinctDistances.TrackD
open scoped BigOperators Classical
noncomputable section
variable {d : ℕ}
@[simp] theorem differential_X (i : Fin d) (x : Point d) :
    differential (MvPolynomial.X i) x = LinearMap.proj i := by
  ext v
  simp [differential, Pi.single_apply]
theorem differential_sub (f g : Poly d) (x : Point d) :
    differential (f - g) x = differential f x - differential g x := by
  ext v
  simp [differential, sub_mul, Finset.sum_sub_distrib]
theorem differential_mul (f g : Poly d) (x : Point d) :
    differential (f * g) x = MvPolynomial.eval x g • differential f x +
      MvPolynomial.eval x f • differential g x := by
  apply LinearMap.ext
  intro v
  let φ : Poly d →ₐ[ℂ] ℂ := MvPolynomial.aeval x
  letI : Algebra (Poly d) ℂ := φ.toRingHom.toAlgebra
  letI : IsScalarTower ℂ (Poly d) ℂ := IsScalarTower.of_algHom φ
  let δ := MvPolynomial.mkDerivation ℂ v
  have hδ (p : Poly d) : δ p = differential p x v := by
    have hs := mk_derivation_sum ℂ v p
    simp only [Algebra.smul_def] at hs
    change δ p = ∑ i : Fin d, MvPolynomial.eval x (MvPolynomial.pderiv i p) * v i at hs
    simpa [differential, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.proj_apply, smul_eq_mul] using hs
  have hmul := δ.leibniz f g
  change δ (f * g) = MvPolynomial.eval x f * δ g + MvPolynomial.eval x g * δ f at hmul
  simpa only [hδ, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, add_comm] using hmul
theorem differential_add (f g : Poly d) (x : Point d) :
    differential (f + g) x = differential f x + differential g x := by
  ext v
  simp [differential, add_mul, Finset.sum_add_distrib]
theorem polynomial_eval_hasFDerivAt (q : Poly d) (x : Point d) :
    HasFDerivAt (fun z : Point d => MvPolynomial.eval z q)
      (LinearMap.toContinuousLinearMap (differential q x)) x := by
  induction q using MvPolynomial.induction_on with
  | C c => simpa using (hasFDerivAt_const (𝕜 := ℂ) c x)
  | add p q hp hq =>
    convert hp.add hq using 1
    · ext z
      simp
    · ext v
      simp [differential_add]
  | mul_X p i hp =>
    have hi : HasFDerivAt (fun z : Point d => z i)
        (LinearMap.toContinuousLinearMap (LinearMap.proj i : Point d →ₗ[ℂ] ℂ)) x :=
      (LinearMap.toContinuousLinearMap (LinearMap.proj i : Point d →ₗ[ℂ] ℂ)).hasFDerivAt
    convert hp.mul hi using 1
    · ext z
      simp
    · ext v
      simp [differential_mul]
      ring
end
end DistinctDistances.TrackD
end

-- DistinctDistances.TrackD.RationalTangentAll
noncomputable section
namespace DistinctDistances.TrackD
open scoped BigOperators Classical Topology
noncomputable section
theorem rationalPoint_hasFDerivAt {n m : ℕ} (f : Fin m → Poly n) (g : Poly n)
    (x : Point n) (hg : MvPolynomial.eval x g ≠ 0) :
    HasFDerivAt (rationalPoint f g)
      (LinearMap.toContinuousLinearMap (rationalDifferential f g x)) x := by
  apply hasFDerivAt_pi'.mpr
  intro i
  have hinv := (hasFDerivAt_inv hg).comp x (polynomial_eval_hasFDerivAt g x)
  have hi := (polynomial_eval_hasFDerivAt (f i) x).mul hinv
  convert hi using 1
  · ext z
    simp [rationalPoint, div_eq_mul_inv, Function.comp_def]
  · apply ContinuousLinearMap.ext
    intro v
    simp [rationalDifferential, div_eq_mul_inv]
    ring
theorem rationalNumerator_differential_at_zero {n m : ℕ}
    (f : Fin m → Poly n) (g : Poly n) (q : Poly m) (x : Point n)
    (hg : MvPolynomial.eval x g ≠ 0)
    (hq : MvPolynomial.eval (rationalPoint f g x) q = 0) :
    differential (rationalNumerator f g q) x =
      (MvPolynomial.eval x g)^q.totalDegree •
        (differential q (rationalPoint f g x)).comp (rationalDifferential f g x) := by
  have hchain := (polynomial_eval_hasFDerivAt q (rationalPoint f g x)).comp x
    (rationalPoint_hasFDerivAt f g x hg)
  have hprod := ((polynomial_eval_hasFDerivAt g x).pow q.totalDegree).mul hchain
  simp only [Function.comp_apply, hq, smul_smul, zero_mul, zero_smul, add_zero] at hprod
  have heq : (fun y : Point n => MvPolynomial.eval y (rationalNumerator f g q)) =ᶠ[𝓝 x]
      (fun y => (MvPolynomial.eval y g)^q.totalDegree * MvPolynomial.eval (rationalPoint f g y) q) := by
    filter_upwards [(polynomial_eval_hasFDerivAt g x).continuousAt.eventually_ne hg] with y hy
    exact rationalNumerator_eval f g q y hy
  have hnum := hprod.congr_of_eventuallyEq heq
  have hderiv := (polynomial_eval_hasFDerivAt (rationalNumerator f g q) x).unique hnum
  apply LinearMap.ext
  intro v
  have h := congrArg (fun L : Point n →L[ℂ] ℂ => L v) hderiv
  simpa using h
theorem rational_image_tangent_all {n m : ℕ}
    (X : AffineVariety n) (f : Fin m → Poly n) (g : Poly n)
    (x : Point n) (hx : x ∈ X) (hg : MvPolynomial.eval x g ≠ 0) :
    (X.tangentSpace x).map (rationalDifferential f g x) ≤
      (rationalImage X f g).tangentSpace (rationalPoint f g x) := by
  intro w hw
  obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hw
  simp only [AffineVariety.tangentSpace, Submodule.mem_iInf, LinearMap.mem_ker]
  intro q
  have hq0 : MvPolynomial.eval (rationalPoint f g x) q.val = 0 :=
    rationalPoint_mem_image X f g x hx hg q.val q.property
  let a := rationalNumerator f g q.val
  have hI : g * a ∈ X.ideal := (mem_ideal_iff_eval_zero X _).mpr (by
    intro z hz
    rw [map_mul]
    by_cases hzg : MvPolynomial.eval z g = 0
    · rw [hzg, zero_mul]
    · have hqz : MvPolynomial.eval (rationalPoint f g z) q.val = 0 :=
        rationalPoint_mem_image X f g z hz hzg q.val q.property
      change MvPolynomial.eval z g * MvPolynomial.eval z (rationalNumerator f g q.val) = 0
      rw [rationalNumerator_eval f g q.val z hzg, hqz, mul_zero, mul_zero])
  have hda : differential (g * a) x v = 0 :=
    (Submodule.mem_iInf _).mp hv ⟨g * a, hI⟩
  have ha0 : MvPolynomial.eval x a = 0 := by
    dsimp only [a]
    rw [rationalNumerator_eval f g q.val x hg, hq0, mul_zero]
  rw [differential_mul, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, ha0, zero_smul, zero_add, smul_eq_mul] at hda
  have hda0 : differential a x v = 0 := (mul_eq_zero.mp hda).resolve_left hg
  have hformula := rationalNumerator_differential_at_zero f g q.val x hg hq0
  have h := congrArg (fun L : Point n →ₗ[ℂ] ℂ => L v) hformula
  change differential a x v = (MvPolynomial.eval x g)^q.val.totalDegree *
    differential q.val (rationalPoint f g x) (rationalDifferential f g x v) at h
  rw [hda0] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hg)
end
end DistinctDistances.TrackD
end

-- DistinctDistances.TrackD.TangentRankSpecialization
noncomputable section
namespace DistinctDistances.TrackD
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 800000 in
theorem finrank_map_kernel_add_range (K V W U : Type*) [Field K]
    [AddCommGroup V] [AddCommGroup W] [AddCommGroup U]
    [Module K V] [Module K W] [Module K U] [Module.Finite K V]
    (f : V →ₗ[K] W) (g : V →ₗ[K] U) :
    Module.finrank K ((LinearMap.ker f).map g) +
      Module.finrank K (LinearMap.range f) =
        Module.finrank K (LinearMap.range (f.prod g)) := by
  have hrestrict := (g.domRestrict (LinearMap.ker f)).finrank_range_add_finrank_ker
  have hf := f.finrank_range_add_finrank_ker
  have hprod := (f.prod g).finrank_range_add_finrank_ker
  have hker : LinearMap.ker (g.domRestrict (LinearMap.ker f)) =
      (LinearMap.ker f ⊓ LinearMap.ker g).comap (LinearMap.ker f).subtype := by
    ext v
    simp [LinearMap.mem_ker, v.property]
  have hequiv := Submodule.comapSubtypeEquivOfLe
    (show LinearMap.ker f ⊓ LinearMap.ker g ≤ LinearMap.ker f from inf_le_left)
  rw [LinearMap.range_domRestrict, hker, hequiv.finrank_eq] at hrestrict
  rw [LinearMap.ker_prod] at hprod
  omega
def idealJacobian {n r : ℕ} (p : Fin r → Poly n) :
    Matrix (Fin r) (Fin n) (Poly n) := fun i j => MvPolynomial.pderiv j (p i)
set_option maxHeartbeats 800000 in
theorem idealJacobian_kernel {n r : ℕ} (I : Ideal (Poly n))
    (p : Fin r → Poly n) (hp : Ideal.span (Set.range p) = I)
    (K : Type*) [Field K] [Algebra ℂ K] (φ : Poly n →ₐ[ℂ] K)
    (hφ : ∀ f ∈ I, φ f = 0) :
    LinearMap.ker ((idealJacobian p).map φ).mulVecLin = fieldTangent I K φ := by
  letI : Algebra (Poly n) K := φ.toRingHom.toAlgebra
  letI : Module (Poly n) K := (φ.toRingHom.toAlgebra).toModule
  letI : IsScalarTower ℂ (Poly n) K := IsScalarTower.of_algHom φ
  ext v
  rw [mem_fieldTangent]
  constructor
  · intro hv
    let δ := MvPolynomial.mkDerivation ℂ v
    have hδ : ∀ f : Poly n, δ f = ∑ i : Fin n, φ (MvPolynomial.pderiv i f) * v i := by
      intro f
      simpa [δ, Algebra.smul_def, RingHom.algebraMap_toAlgebra] using mk_derivation_sum K v f
    have hzero : ∀ f ∈ Ideal.span (Set.range p), φ f = 0 ∧ δ f = 0 := by
      intro f hf
      induction hf using Submodule.span_induction with
      | mem f hf =>
        obtain ⟨i, rfl⟩ := hf
        have hi : p i ∈ I := hp ▸ Ideal.subset_span ⟨i, rfl⟩
        refine ⟨hφ (p i) hi, ?_⟩
        rw [hδ]
        have he := congrFun (LinearMap.mem_ker.mp hv) i
        simpa [idealJacobian, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using he
      | zero => simp
      | add f h hf hh ihf ihh => simp [map_add, ihf, ihh]
      | smul a f hf ih =>
        change φ (a * f) = 0 ∧ δ (a * f) = 0
        simp [map_mul, δ.leibniz, Algebra.smul_def, RingHom.algebraMap_toAlgebra, ih]
    intro f hf
    rw [← hδ]
    exact (hzero f (hp.symm ▸ hf)).2
  · intro hv
    apply LinearMap.mem_ker.mpr
    funext i
    have hi : p i ∈ I := hp ▸ Ideal.subset_span ⟨i, rfl⟩
    simpa [idealJacobian, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
      using hv (p i) hi
theorem fieldTangent_at_point {n : ℕ} (X : AffineVariety n) (x : Point n) :
    fieldTangent X.ideal ℂ (MvPolynomial.aeval x) = X.tangentSpace x := by
  ext v
  rw [mem_fieldTangent]
  simp only [AffineVariety.tangentSpace, Submodule.mem_iInf, LinearMap.mem_ker,
    differential, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
    smul_eq_mul]
  exact ⟨fun h f => h f.val f.property, fun h f hf => h ⟨f, hf⟩⟩
end
end DistinctDistances.TrackD
end

-- DistinctDistances.TrackD.RationalTangentSpecialization
noncomputable section
namespace DistinctDistances.TrackD
open scoped BigOperators Classical
noncomputable section
private def quotientNumeratorJacobian {n m : ℕ}
    (f : Fin m → Poly n) (g : Poly n) : Matrix (Fin m) (Fin n) (Poly n) :=
  Matrix.of fun i j => g * MvPolynomial.pderiv j (f i) -
    f i * MvPolynomial.pderiv j g
private def rowStack {r m n : ℕ} {R : Type*}
    (A : Matrix (Fin r) (Fin n) R) (B : Matrix (Fin m) (Fin n) R) :
    Matrix (Fin (r + m)) (Fin n) R :=
  (Matrix.of fun i j =>
    Sum.elim (fun k => A k j) (fun k => B k j) i).reindex
      finSumFinEquiv (Equiv.refl (Fin n))
private def sumPiEquiv {r m : ℕ} (K : Type*) [Semiring K] :
    (Fin r ⊕ Fin m → K) ≃ₗ[K] ((Fin r → K) × (Fin m → K)) where
  toFun v := (v ∘ Sum.inl, v ∘ Sum.inr)
  invFun v := Sum.elim v.1 v.2
  left_inv v := by
    funext i
    cases i <;> rfl
  right_inv v := by
    rcases v with ⟨v, w⟩
    rfl
  map_add' v w := by
    ext i <;> rfl
  map_smul' c v := by
    ext i <;> rfl
private theorem rowStack_map {n r m : ℕ} {R S : Type*}
    [NonAssocSemiring R] [NonAssocSemiring S] (ψ : R →+* S)
    (A : Matrix (Fin r) (Fin n) R) (B : Matrix (Fin m) (Fin n) R) :
    (rowStack A B).map ψ = rowStack (A.map ψ) (B.map ψ) := by
  ext i j
  cases h : finSumFinEquiv.symm i <;>
    simp [rowStack, h, Matrix.reindex_apply, Matrix.map_apply]
private theorem rowStack_rank {K : Type*} [Field K] {n r m : ℕ}
    (A : Matrix (Fin r) (Fin n) K) (B : Matrix (Fin m) (Fin n) K) :
    (rowStack A B).rank = Module.finrank K
      (LinearMap.range (A.mulVecLin.prod B.mulVecLin)) := by
  let S0 : Matrix (Fin r ⊕ Fin m) (Fin n) K :=
    Matrix.of fun i j => Sum.elim (fun k => A k j) (fun k => B k j) i
  let e := sumPiEquiv (r := r) (m := m) K
  have hrow : rowStack A B = S0.reindex finSumFinEquiv (Equiv.refl (Fin n)) := rfl
  have hcomp : e.toLinearMap.comp S0.mulVecLin = A.mulVecLin.prod B.mulVecLin := by
    apply LinearMap.ext
    intro v
    apply Prod.ext
    · funext i
      simp [S0, e, sumPiEquiv, Matrix.of_apply, Matrix.mulVec, dotProduct]
    · funext i
      simp [S0, e, sumPiEquiv, Matrix.of_apply, Matrix.mulVec, dotProduct]
  have hrange : LinearMap.range (A.mulVecLin.prod B.mulVecLin) =
      (LinearMap.range S0.mulVecLin).map e.toLinearMap := by
    rw [← hcomp, LinearMap.range_comp]
  calc
    (rowStack A B).rank = S0.rank := by rw [hrow, Matrix.rank_reindex]
    _ = Module.finrank K (LinearMap.range S0.mulVecLin) := rfl
    _ = Module.finrank K (LinearMap.range (A.mulVecLin.prod B.mulVecLin)) := by
      rw [hrange]
      exact (Submodule.equivMapOfInjective e.toLinearMap e.injective _).finrank_eq
private theorem finrank_map_smul_ne_zero {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (S : Submodule K V) (L : V →ₗ[K] W) (c : K) (hc : c ≠ 0) :
    Module.finrank K (S.map (c • L)) = Module.finrank K (S.map L) := by
  have heq : S.map (c • L) = S.map L := by
    ext y
    constructor
    · rintro ⟨v, hv, rfl⟩
      refine ⟨c • v, S.smul_mem _ hv, ?_⟩
      simp [smul_smul, hc]
    · rintro ⟨v, hv, rfl⟩
      refine ⟨c⁻¹ • v, S.smul_mem _ hv, ?_⟩
      simp [smul_smul, hc]
  rw [heq]
private theorem fieldRationalDifferential_eq_quotientNumerator {n m : ℕ}
    (K : Type*) [Field K] [Algebra ℂ K] (φ : Poly n →ₐ[ℂ] K)
    (f : Fin m → Poly n) (g : Poly n) (hg : φ g ≠ 0) :
    fieldRationalDifferential K φ f g =
      (φ g)⁻¹ ^ 2 • ((quotientNumeratorJacobian f g).map φ).mulVecLin := by
  apply LinearMap.ext
  intro v
  funext i
  simp only [fieldRationalDifferential, LinearMap.pi_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.proj_apply, smul_eq_mul]
  change (φ g)⁻¹ *
      (∑ j : Fin n, φ (MvPolynomial.pderiv j (f i)) * v j) -
    (φ (f i) / (φ g) ^ 2) *
      (∑ j : Fin n, φ (MvPolynomial.pderiv j g) * v j) =
    (φ g)⁻¹ ^ 2 *
      (∑ j : Fin n, φ (g * MvPolynomial.pderiv j (f i) -
        f i * MvPolynomial.pderiv j g) * v j)
  have hsum :
      (∑ j : Fin n, (φ g * φ (MvPolynomial.pderiv j (f i)) -
        φ (f i) * φ (MvPolynomial.pderiv j g)) * v j) =
        φ g * (∑ j : Fin n, φ (MvPolynomial.pderiv j (f i)) * v j) -
          φ (f i) * (∑ j : Fin n, φ (MvPolynomial.pderiv j g) * v j) := by
    calc
      _ = ∑ j : Fin n,
          (φ g * φ (MvPolynomial.pderiv j (f i)) * v j -
            φ (f i) * φ (MvPolynomial.pderiv j g) * v j) := by
          apply Finset.sum_congr rfl
          intro j hj
          ring
      _ = (∑ j : Fin n, φ g * φ (MvPolynomial.pderiv j (f i)) * v j) -
          ∑ j : Fin n, φ (f i) * φ (MvPolynomial.pderiv j g) * v j := by
          rw [Finset.sum_sub_distrib]
      _ = (∑ j : Fin n, φ g * (φ (MvPolynomial.pderiv j (f i)) * v j)) -
          ∑ j : Fin n, φ (f i) * (φ (MvPolynomial.pderiv j g) * v j) := by
          congr 1
          · apply Finset.sum_congr rfl
            intro j hj
            ring
          · apply Finset.sum_congr rfl
            intro j hj
            ring
      _ = φ g * (∑ j : Fin n, φ (MvPolynomial.pderiv j (f i)) * v j) -
          φ (f i) * (∑ j : Fin n, φ (MvPolynomial.pderiv j g) * v j) := by
          rw [Finset.mul_sum, Finset.mul_sum]
  have hnum : ∑ j : Fin n,
      φ (g * MvPolynomial.pderiv j (f i) - f i * MvPolynomial.pderiv j g) * v j =
        ∑ j : Fin n, (φ g * φ (MvPolynomial.pderiv j (f i)) -
          φ (f i) * φ (MvPolynomial.pderiv j g)) * v j := by
    apply Finset.sum_congr rfl
    intro j hj
    simp [map_sub, map_mul]
  rw [hnum, hsum]
  field_simp [hg]
private theorem rationalDifferential_eq_fieldRationalDifferential {n m : ℕ}
    (f : Fin m → Poly n) (g : Poly n) (x : Point n) :
    rationalDifferential f g x =
      fieldRationalDifferential ℂ (MvPolynomial.aeval x) f g := by
  ext v i
  simp [rationalDifferential, fieldRationalDifferential, differential,
    LinearMap.pi_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, LinearMap.proj_apply, smul_eq_mul]
private def tangentRankPadding {R : Type*} [Zero R] {r c : ℕ}
    (M : Matrix (Fin r) (Fin c) R) :
    Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin c) R :=
  Matrix.fromBlocks 0 M 0 0
private theorem tangentRankPadding_map {R S : Type*} [NonAssocSemiring R]
    [NonAssocSemiring S] {r c : ℕ} (ψ : R →+* S)
    (M : Matrix (Fin r) (Fin c) R) :
    (tangentRankPadding M).map ψ = tangentRankPadding (M.map ψ) := by
  ext i j
  cases i <;> cases j <;> simp [tangentRankPadding, Matrix.fromBlocks]
private def tangentRankPaddingColumnMap {K : Type*} [Semiring K] {r c : ℕ} :
    (Fin r → K) →ₗ[K] (Fin r ⊕ Fin c → K) where
  toFun v := Sum.elim v (fun _ => 0)
  map_add' v w := by funext i; cases i <;> simp
  map_smul' a v := by funext i; cases i <;> simp
private theorem tangentRankPadding_rank {K : Type*} [Field K] {r c : ℕ}
    (M : Matrix (Fin r) (Fin c) K) : (tangentRankPadding M).rank = M.rank := by
  let e := tangentRankPaddingColumnMap (K := K) (r := r) (c := c)
  have he : Function.Injective e := by
    intro v w h
    funext i
    exact congrFun h (Sum.inl i)
  have hcols (j : Fin c) : (tangentRankPadding M).col (Sum.inr j) = e (M.col j) := by
    funext i
    cases i <;> simp [e, tangentRankPadding, tangentRankPaddingColumnMap,
      Matrix.fromBlocks]
  have hzero (j : Fin r) : (tangentRankPadding M).col (Sum.inl j) = 0 := by
    funext i
    cases i <;> simp [tangentRankPadding, Matrix.fromBlocks]
  have hspan :
      Submodule.span K (Set.range (tangentRankPadding M).col) =
        (Submodule.span K (Set.range M.col)).map e := by
    apply le_antisymm
    · apply Submodule.span_le.2
      rintro v ⟨i, rfl⟩
      cases i with
      | inl i => rw [hzero]; exact Submodule.zero_mem _
      | inr i => rw [hcols]; exact Submodule.mem_map_of_mem (Submodule.subset_span ⟨i, rfl⟩)
    · rw [Submodule.map_span]
      apply Submodule.span_le.2
      rintro v ⟨w, hw, rfl⟩
      rcases hw with ⟨j, rfl⟩
      rw [← hcols j]
      exact Submodule.subset_span ⟨Sum.inr j, rfl⟩
  calc
    (tangentRankPadding M).rank =
        Module.finrank K (Submodule.span K (Set.range (tangentRankPadding M).col)) :=
      Matrix.rank_eq_finrank_span_cols _
    _ = Module.finrank K ((Submodule.span K (Set.range M.col)).map e) := by rw [hspan]
    _ = Module.finrank K (Submodule.span K (Set.range M.col)) :=
      (Submodule.equivMapOfInjective e he _).finrank_eq.symm
    _ = M.rank := (Matrix.rank_eq_finrank_span_cols M).symm
private theorem tangentRankNormalBlock {K : Type*} [Field K] (k l : ℕ) :
    (Matrix.fromBlocks (1 : Matrix (Fin k) (Fin k) K)
      0 0 (0 : Matrix (Fin l) (Fin l) K)).rank = k := by
  let B : Matrix (Fin k ⊕ Fin l) (Fin k ⊕ Fin l) K :=
    Matrix.fromBlocks (1 : Matrix (Fin k) (Fin k) K) 0 0 0
  have hlower : k ≤ B.rank := by
    have hsub : B.submatrix Sum.inl Sum.inl = 1 := by
      ext i j
      simp [B]
    calc
      k = (1 : Matrix (Fin k) (Fin k) K).rank := by simp
      _ = (B.submatrix Sum.inl Sum.inl).rank := by rw [hsub]
      _ ≤ B.rank := Matrix.rank_submatrix_le B Sum.inl Sum.inl
  have hrows : Function.support B.row ⊆
      ((Finset.univ.image Sum.inl : Finset (Fin k ⊕ Fin l)) : Set (Fin k ⊕ Fin l)) := by
    intro i hi
    simp only [Function.mem_support] at hi
    cases i with
    | inl i => exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    | inr i =>
      exfalso
      apply hi
      funext j
      cases j <;> simp [B, Matrix.fromBlocks]
  have hupper : B.rank ≤ k := by
    calc
      B.rank ≤ (Finset.univ.image Sum.inl).card := Matrix.rank_le_card_of_support_subset B _ hrows
      _ = k := by rw [Finset.card_image_of_injective _ Sum.inl_injective]; simp
  exact Nat.le_antisymm hupper hlower
private theorem tangent_matrix_rank_map {E K : Type*} [Field E] [Field K]
    (η : E →+* K) (hη : Function.Injective η) {r c : ℕ}
    (M : Matrix (Fin r) (Fin c) E) : (M.map η).rank = M.rank := by
  let P := tangentRankPadding M
  let ι := Fin r ⊕ Fin c
  obtain ⟨V, U, e, hV, hU, hnormal⟩ := Matrix.exists_rank_normal_form P
  have hVdet : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det V).mp hV
  have hUdet : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det U).mp hU
  have hVdetMap : η V.det = (V.map η).det := RingHom.map_det η V
  have hUdetMap : η U.det = (U.map η).det := RingHom.map_det η U
  have hVmap : IsUnit (V.map η).det := hVdetMap ▸ hVdet.map η
  have hUmap : IsUnit (U.map η).det := hUdetMap ▸ hUdet.map η
  have hnormalMap : (V.map η) * (P.map η) * (U.map η) =
      (Matrix.fromBlocks (1 : Matrix (Fin P.rank) (Fin P.rank) K)
        0 0 (0 : Matrix (Fin (Fintype.card ι - P.rank))
          (Fin (Fintype.card ι - P.rank)) K)).submatrix e e := by
    have h := congrArg (fun A : Matrix ι ι E => A.map η) hnormal
    have hblock : ((Matrix.fromBlocks (1 : Matrix (Fin P.rank) (Fin P.rank) E)
        0 0 (0 : Matrix (Fin (Fintype.card ι - P.rank))
          (Fin (Fintype.card ι - P.rank)) E)).submatrix e e).map η =
        (Matrix.fromBlocks (1 : Matrix (Fin P.rank) (Fin P.rank) K)
          0 0 (0 : Matrix (Fin (Fintype.card ι - P.rank))
            (Fin (Fintype.card ι - P.rank)) K)).submatrix e e := by
      ext i j
      cases hi : e i <;> cases hj : e j <;>
        simp [Matrix.map_apply, Matrix.submatrix_apply, Matrix.fromBlocks,
          Matrix.one_apply, hi, hj]
    calc
      _ = ((Matrix.fromBlocks (1 : Matrix (Fin P.rank) (Fin P.rank) E)
          0 0 (0 : Matrix (Fin (Fintype.card ι - P.rank))
            (Fin (Fintype.card ι - P.rank)) E)).submatrix e e).map η := by
            simpa only [Matrix.map_mul] using h
      _ = _ := hblock
  have hpad : (P.map η).rank = P.rank := by
    have hpres : ((V.map η) * (P.map η) * (U.map η)).rank = (P.map η).rank := by
      rw [Matrix.rank_mul_eq_left_of_isUnit_det (U.map η)
        ((V.map η) * (P.map η)) hUmap]
      exact Matrix.rank_mul_eq_right_of_isUnit_det (V.map η) (P.map η) hVmap
    calc
      (P.map η).rank =
          ((Matrix.fromBlocks (1 : Matrix (Fin P.rank) (Fin P.rank) K)
            0 0 (0 : Matrix (Fin (Fintype.card ι - P.rank))
              (Fin (Fintype.card ι - P.rank)) K)).submatrix e e).rank := by
              calc
                _ = ((V.map η) * (P.map η) * (U.map η)).rank := hpres.symm
                _ = _ := by rw [hnormalMap]
      _ = P.rank := by
        rw [Matrix.rank_submatrix]
        exact tangentRankNormalBlock _ _
  have hpadE : P.rank = M.rank := tangentRankPadding_rank M
  have hpaddingMap : P.map η = tangentRankPadding (M.map η) :=
    tangentRankPadding_map η M
  have hpadK : (P.map η).rank = (M.map η).rank := by
    rw [hpaddingMap]
    exact tangentRankPadding_rank (M.map η)
  exact hpadK.symm.trans (hpad.trans hpadE)
theorem rational_image_field_tangent_finrank {n m : ℕ}
    (X : AffineVariety n) (hX : X.IsIrreducible)
    (f : Fin m → Poly n) (g : Poly n) (hg : g ∉ X.ideal)
    (K : Type*) [Field K] [Algebra ℂ K]
    [Algebra (Poly n ⧸ X.ideal) K] [IsScalarTower ℂ (Poly n ⧸ X.ideal) K]
    [IsFractionRing (Poly n ⧸ X.ideal) K] :
    Module.finrank K (fieldTangent (rationalImage X f g).ideal K
      (rationalFieldPullback K (coordinateFieldMap X.ideal K) f g)) =
        (rationalImage X f g).dimension := by
  let Y := rationalImage X f g
  letI : Y.ideal.IsPrime := rational_image_irreducible X hX f g hg
  let E := FractionRing (Poly m ⧸ Y.ideal)
  have hη := rational_function_field_embedding X hX f g hg E K
  obtain ⟨η, hη⟩ := hη
  let φE : Poly m →ₐ[ℂ] E := coordinateFieldMap Y.ideal E
  let φK : Poly m →ₐ[ℂ] K := rationalFieldPullback K
    (coordinateFieldMap X.ideal K) f g
  have hcomp : η.comp φE = φK := by
    apply AlgHom.ext
    intro q
    exact hη q
  obtain ⟨F, hF⟩ := Y.ideal.fg_of_isNoetherianRing
  let eF : F ≃ Fin F.card := Fintype.equivFinOfCardEq (by simp)
  let p : Fin F.card → Poly m := fun i => (eF.symm i).val
  have hrange : Set.range p = (F : Set (Poly m)) := by
    ext q
    constructor
    · rintro ⟨i, rfl⟩
      exact (eF.symm i).property
    · intro hq
      refine ⟨eF ⟨q, hq⟩, ?_⟩
      simp [p]
  have hp : Ideal.span (Set.range p) = Y.ideal := by rw [hrange, hF]
  let A : Matrix (Fin F.card) (Fin m) (Poly m) := idealJacobian p
  let AE := A.map φE
  let AK := A.map φK
  have hφEK : ∀ q ∈ Y.ideal, φE q = 0 := by
    intro q hq
    have hker : RingHom.ker φE = Y.ideal := coordinateFieldMap_kernel Y.ideal E
    have hqker : q ∈ RingHom.ker φE := by rw [hker]; exact hq
    exact RingHom.mem_ker.mp hqker
  have hφKK : ∀ q ∈ Y.ideal, φK q = 0 := by
    intro q hq
    have hker : RingHom.ker φK = Y.ideal :=
      rationalFieldPullback_kernel X hX K f g hg
    have hqker : q ∈ RingHom.ker φK := by rw [hker]; exact hq
    exact RingHom.mem_ker.mp hqker
  have hkerE : LinearMap.ker (AE.mulVecLin) = fieldTangent Y.ideal E φE :=
    idealJacobian_kernel Y.ideal p hp E φE hφEK
  have hkerK : LinearMap.ker (AK.mulVecLin) = fieldTangent Y.ideal K φK :=
    idealJacobian_kernel Y.ideal p hp K φK hφKK
  have hmap : AK = AE.map η.toRingHom := by
    ext i j
    have hentry := congrArg
      (fun ψ : Poly m →ₐ[ℂ] K => ψ (MvPolynomial.pderiv j (p i))) hcomp
    change φK (MvPolynomial.pderiv j (p i)) =
      η (φE (MvPolynomial.pderiv j (p i)))
    exact hentry.symm
  have hrankExt : AK.rank = AE.rank := by
    rw [hmap]
    exact tangent_matrix_rank_map η.toRingHom η.injective AE
  have hgen : ForGeneralPoint Y (fun x =>
      (A.map (MvPolynomial.eval x)).rank = AE.rank) := by
    simpa [AE, φE] using polynomial_matrix_generic_rank Y
      (rational_image_irreducible X hX f g hg) E A
  have hY : Y.IsIrreducible := rational_image_irreducible X hX f g hg
  obtain ⟨x, hx, hgenx⟩ := (hgen.and hY (general_tangent_finrank Y hY)).exists
  have hkerx : LinearMap.ker ((A.map (MvPolynomial.eval x)).mulVecLin) =
      Y.tangentSpace x := by
    let φx : Poly m →ₐ[ℂ] ℂ := MvPolynomial.aeval x
    have hφx : ∀ q ∈ Y.ideal, φx q = 0 := by
      intro q hq
      have heval := (mem_ideal_iff_eval_zero Y q).mp hq x hx
      simpa [φx] using heval
    have h := idealJacobian_kernel Y.ideal p hp ℂ φx hφx
    exact h.trans (fieldTangent_at_point Y x)
  have hnullx := ((A.map (MvPolynomial.eval x)).mulVecLin).finrank_range_add_finrank_ker
  have hdimx : Module.finrank ℂ (Y.tangentSpace x) = Y.dimension := hgenx.2
  have hrankx : Module.finrank ℂ (LinearMap.range
      ((A.map (MvPolynomial.eval x)).mulVecLin)) =
      (A.map (MvPolynomial.eval x)).rank := rfl
  have hnullx' : (A.map (MvPolynomial.eval x)).rank + Y.dimension = m := by
    have hcard : Module.finrank ℂ (Fin m → ℂ) = m := by simp
    rw [hkerx, hdimx, hrankx, hcard] at hnullx
    exact hnullx
  have hnullE := AE.mulVecLin.finrank_range_add_finrank_ker
  have hrankE : Module.finrank E (LinearMap.range AE.mulVecLin) = AE.rank := rfl
  have hcardE : Module.finrank E (Fin m → E) = m := by simp
  have hnullE' : AE.rank + Module.finrank E (fieldTangent Y.ideal E φE) = m := by
    rw [hrankE, hcardE, hkerE] at hnullE
    exact hnullE
  have hdimE : Module.finrank E (fieldTangent Y.ideal E φE) = Y.dimension := by
    rw [hgenx.1] at hnullx'
    omega
  have hnullK := AK.mulVecLin.finrank_range_add_finrank_ker
  have hrankK : Module.finrank K (LinearMap.range AK.mulVecLin) = AK.rank := rfl
  have hcardK : Module.finrank K (Fin m → K) = m := by simp
  have hnullK' : AK.rank + Module.finrank K (fieldTangent Y.ideal K φK) = m := by
    rw [hrankK, hcardK, hkerK] at hnullK
    exact hnullK
  have hfin : Module.finrank K (fieldTangent Y.ideal K φK) = Y.dimension := by
    omega
  simpa [Y, φK] using hfin
theorem rational_differential_generic_finrank {n m : ℕ}
    (X : AffineVariety n) (hX : X.IsIrreducible)
    (f : Fin m → Poly n) (g : Poly n) (hg : g ∉ X.ideal)
    (K : Type*) [Field K] [Algebra ℂ K]
    [Algebra (Poly n ⧸ X.ideal) K] [IsScalarTower ℂ (Poly n ⧸ X.ideal) K]
    [IsFractionRing (Poly n ⧸ X.ideal) K] :
    ForGeneralPoint X (fun x => MvPolynomial.eval x g ≠ 0 ∧
      Module.finrank ℂ ((X.tangentSpace x).map (rationalDifferential f g x)) =
        Module.finrank K
          ((fieldTangent X.ideal K (coordinateFieldMap X.ideal K)).map
            (fieldRationalDifferential K (coordinateFieldMap X.ideal K) f g))) := by
  obtain ⟨E, hE⟩ := X.ideal.fg_of_isNoetherianRing
  let eE : E ≃ Fin E.card := Fintype.equivFinOfCardEq (by simp)
  let p : Fin E.card → Poly n := fun i => (eE.symm i).val
  have hrange : Set.range p = (E : Set (Poly n)) := by
    ext q
    constructor
    · rintro ⟨i, rfl⟩
      exact (eE.symm i).property
    · intro hq
      refine ⟨eE ⟨q, hq⟩, ?_⟩
      simp [p]
  have hp : Ideal.span (Set.range p) = X.ideal := by
    rw [hrange, hE]
  let A : Matrix (Fin E.card) (Fin n) (Poly n) := idealJacobian p
  let B : Matrix (Fin m) (Fin n) (Poly n) := quotientNumeratorJacobian f g
  let S := rowStack A B
  let φ : Poly n →ₐ[ℂ] K := coordinateFieldMap X.ideal K
  have hφK : ∀ q ∈ X.ideal, φ q = 0 := by
    intro q hq
    have hker : RingHom.ker φ = X.ideal := coordinateFieldMap_kernel X.ideal K
    have hqker : q ∈ RingHom.ker φ := by rw [hker]; exact hq
    exact RingHom.mem_ker.mp hqker
  have hφg : φ g ≠ 0 := by
    intro hzero
    apply hg
    have hker : RingHom.ker φ = X.ideal := coordinateFieldMap_kernel X.ideal K
    have hqker : g ∈ RingHom.ker φ := RingHom.mem_ker.mpr hzero
    rw [hker] at hqker
    exact hqker
  have hAkerK : LinearMap.ker ((A.map φ).mulVecLin) = fieldTangent X.ideal K φ :=
    idealJacobian_kernel X.ideal p hp K φ hφK
  have hdiffK : fieldRationalDifferential K φ f g =
      (φ g)⁻¹ ^ 2 • (B.map φ).mulVecLin := by
    simpa [B] using fieldRationalDifferential_eq_quotientNumerator K φ f g hφg
  let AK := A.map φ
  let BK := B.map φ
  have hstackRankK : (S.map φ).rank = Module.finrank K
      (LinearMap.range (AK.mulVecLin.prod BK.mulVecLin)) := by
    calc
      (S.map φ).rank = (rowStack AK BK).rank := by
        have hmap := rowStack_map φ.toRingHom A B
        simpa [S, AK, BK] using congrArg (fun M => M.rank) hmap
      _ = Module.finrank K (LinearMap.range (AK.mulVecLin.prod BK.mulVecLin)) :=
        rowStack_rank AK BK
  have hsumK : Module.finrank K ((LinearMap.ker AK.mulVecLin).map BK.mulVecLin) + AK.rank =
      (S.map φ).rank := by
    change Module.finrank K ((LinearMap.ker AK.mulVecLin).map BK.mulVecLin) +
      Module.finrank K (LinearMap.range AK.mulVecLin) = (S.map φ).rank
    calc
      _ = Module.finrank K (LinearMap.range (AK.mulVecLin.prod BK.mulVecLin)) :=
        finrank_map_kernel_add_range K (Fin n → K) (Fin E.card → K) (Fin m → K)
          AK.mulVecLin BK.mulVecLin
      _ = (S.map φ).rank := hstackRankK.symm
  have hscaleK : Module.finrank K ((LinearMap.ker AK.mulVecLin).map
      ((φ g)⁻¹ ^ 2 • BK.mulVecLin)) =
        Module.finrank K ((LinearMap.ker AK.mulVecLin).map BK.mulVecLin) :=
    finrank_map_smul_ne_zero (LinearMap.ker AK.mulVecLin) BK.mulVecLin
      ((φ g)⁻¹ ^ 2) (pow_ne_zero _ (inv_ne_zero hφg))
  have hformulaK : Module.finrank K ((fieldTangent X.ideal K φ).map
      (fieldRationalDifferential K φ f g)) = (S.map φ).rank - AK.rank := by
    rw [← hAkerK, hdiffK, hscaleK]
    omega
  have hgOpen : ForGeneralPoint X (fun x => MvPolynomial.eval x g ≠ 0) := by
    have hne : ∃ x ∈ X, MvPolynomial.eval x g ≠ 0 := by
      by_contra hn
      apply hg
      apply (mem_ideal_iff_eval_zero X g).mpr
      intro x hx
      by_contra hzero
      exact hn ⟨x, hx, hzero⟩
    exact ⟨g, hne, fun _ _ h => h⟩
  have hAgen : ForGeneralPoint X (fun x =>
      (A.map (MvPolynomial.eval x)).rank = AK.rank) := by
    simpa [AK, φ] using polynomial_matrix_generic_rank X hX K A
  have hSgen : ForGeneralPoint X (fun x =>
      (S.map (MvPolynomial.eval x)).rank = (S.map φ).rank) := by
    simpa [φ] using polynomial_matrix_generic_rank X hX K S
  have hAS := hAgen.and hX hSgen
  have hgood := hgOpen.and hX hAS
  exact hgood.mono (by
    intro x hx h
    rcases h with ⟨hgx, hAeq, hSeq⟩
    let φx : Poly n →ₐ[ℂ] ℂ := MvPolynomial.aeval x
    have hφx : ∀ q ∈ X.ideal, φx q = 0 := by
      intro q hq
      have heval := (mem_ideal_iff_eval_zero X q).mp hq x hx
      simpa [φx] using heval
    have hAkerx : LinearMap.ker ((A.map (MvPolynomial.eval x)).mulVecLin) =
        X.tangentSpace x := by
      have hker := idealJacobian_kernel X.ideal p hp ℂ φx hφx
      have hpoint := hker.trans (fieldTangent_at_point X x)
      simpa [φx] using hpoint
    have hdiffx : rationalDifferential f g x =
        (MvPolynomial.eval x g)⁻¹ ^ 2 •
          (B.map (MvPolynomial.eval x)).mulVecLin := by
      calc
        rationalDifferential f g x =
            fieldRationalDifferential ℂ (MvPolynomial.aeval x) f g :=
          rationalDifferential_eq_fieldRationalDifferential f g x
        _ = (MvPolynomial.eval x g)⁻¹ ^ 2 •
            (B.map (MvPolynomial.eval x)).mulVecLin := by
          simpa [B] using fieldRationalDifferential_eq_quotientNumerator ℂ
            (MvPolynomial.aeval x) f g (by simpa using hgx)
    let Ax := A.map (MvPolynomial.eval x)
    let Bx := B.map (MvPolynomial.eval x)
    have hstackRankx : (S.map (MvPolynomial.eval x)).rank = Module.finrank ℂ
        (LinearMap.range (Ax.mulVecLin.prod Bx.mulVecLin)) := by
      calc
        (S.map (MvPolynomial.eval x)).rank = (rowStack Ax Bx).rank := by
          have hmap := rowStack_map (MvPolynomial.eval x) A B
          simpa [S, Ax, Bx] using congrArg (fun M => M.rank) hmap
        _ = Module.finrank ℂ (LinearMap.range (Ax.mulVecLin.prod Bx.mulVecLin)) :=
          rowStack_rank Ax Bx
    have hsumx : Module.finrank ℂ ((LinearMap.ker Ax.mulVecLin).map Bx.mulVecLin) + Ax.rank =
        (S.map (MvPolynomial.eval x)).rank := by
      change Module.finrank ℂ ((LinearMap.ker Ax.mulVecLin).map Bx.mulVecLin) +
        Module.finrank ℂ (LinearMap.range Ax.mulVecLin) = (S.map (MvPolynomial.eval x)).rank
      calc
        _ = Module.finrank ℂ (LinearMap.range (Ax.mulVecLin.prod Bx.mulVecLin)) :=
          finrank_map_kernel_add_range ℂ (Fin n → ℂ) (Fin E.card → ℂ) (Fin m → ℂ)
            Ax.mulVecLin Bx.mulVecLin
        _ = (S.map (MvPolynomial.eval x)).rank := hstackRankx.symm
    have hscaleX : Module.finrank ℂ ((LinearMap.ker Ax.mulVecLin).map
        ((MvPolynomial.eval x g)⁻¹ ^ 2 • Bx.mulVecLin)) =
          Module.finrank ℂ ((LinearMap.ker Ax.mulVecLin).map Bx.mulVecLin) :=
      finrank_map_smul_ne_zero (LinearMap.ker Ax.mulVecLin) Bx.mulVecLin
        ((MvPolynomial.eval x g)⁻¹ ^ 2)
        (pow_ne_zero _ (inv_ne_zero hgx))
    have hformulaX : Module.finrank ℂ ((X.tangentSpace x).map (rationalDifferential f g x)) =
        (S.map (MvPolynomial.eval x)).rank - Ax.rank := by
      rw [← hAkerx, hdiffx, hscaleX]
      omega
    refine ⟨hgx, ?_⟩
    calc
      Module.finrank ℂ ((X.tangentSpace x).map (rationalDifferential f g x)) =
          (S.map (MvPolynomial.eval x)).rank - Ax.rank := hformulaX
      _ = (S.map φ).rank - AK.rank := by rw [hSeq, hAeq]
      _ = Module.finrank K ((fieldTangent X.ideal K φ).map
          (fieldRationalDifferential K φ f g)) := hformulaK.symm)
end
end DistinctDistances.TrackD
end

-- DistinctDistances.TrackD.Requests
noncomputable section
namespace DistinctDistances.TrackD
noncomputable section
theorem request_general_tangent_finrank {d : ℕ} (X : AffineVariety d)
    (hX : X.IsIrreducible) :
    ForGeneralPoint X (fun x => Module.finrank ℂ (X.tangentSpace x) = X.dimension) := by
  exact general_tangent_finrank X hX
theorem request_planar_curve_line_intersection (Y : AffineVariety 2) (hY : IsCurve Y)
    (L : AffineSubspace ℂ (Point 2)) (hL : Module.finrank ℂ L.direction = 1)
    (hproper : ¬ Y.points ⊆ L) :
    (Y.points ∩ (L : Set (Point 2))).Finite ∧
      ((Y.points ∩ (L : Set (Point 2))).ncard : ℝ) ≤ (Y.degree : ℝ) := by
  exact planar_curve_line_intersection Y hY L hL hproper
theorem request_rational_image_generic_tangent {n m : ℕ}
    (X : AffineVariety n) (hX : X.IsIrreducible)
    (f : Fin m → Poly n) (g : Poly n) (hg : g ∉ X.ideal) :
    (rationalImage X f g).IsIrreducible ∧
      ForGeneralPoint X (fun x => MvPolynomial.eval x g ≠ 0 ∧
        (X.tangentSpace x).map (rationalDifferential f g x) =
          (rationalImage X f g).tangentSpace (rationalPoint f g x) ∧
        Module.finrank ℂ ((rationalImage X f g).tangentSpace (rationalPoint f g x)) =
          (rationalImage X f g).dimension) := by
  have hY := rational_image_irreducible X hX f g hg
  refine ⟨hY, ?_⟩
  letI : X.ideal.IsPrime := hX
  let K := FractionRing (Poly n ⧸ X.ideal)
  have hsurj := rational_function_field_tangent_surjective X hX f g hg K
  have htarget := rational_image_field_tangent_finrank X hX f g hg K
  have hlower : (rationalImage X f g).dimension ≤ Module.finrank K
      ((fieldTangent X.ideal K (coordinateFieldMap X.ideal K)).map
        (fieldRationalDifferential K (coordinateFieldMap X.ideal K) f g)) := by
    rw [← htarget]
    exact Submodule.finrank_mono hsurj
  have hsource := rational_differential_generic_finrank X hX f g hg K
  obtain ⟨q, hq, hqt⟩ := general_tangent_finrank (rationalImage X f g) hY
  have hqnot : q ∉ (rationalImage X f g).ideal := by
    intro hmem
    obtain ⟨y, hy, hny⟩ := hq
    exact hny ((mem_ideal_iff_eval_zero (rationalImage X f g) q).mp hmem y hy)
  have htargetOpen := rational_image_nonzero_open X f g q hqnot
  apply (hsource.and hX htargetOpen).mono
  intro x hx h
  have hgx := h.1.1
  have hy := rationalPoint_mem_image X f g x hx hgx
  have hdim := hqt (rationalPoint f g x) hy h.2.2
  have hle := rational_image_tangent_all X f g x hx hgx
  refine ⟨hgx, ?_, hdim⟩
  apply Submodule.eq_of_le_of_finrank_eq hle
  have hupper := Submodule.finrank_mono hle
  have hlower' : (rationalImage X f g).dimension ≤
      Module.finrank ℂ ((X.tangentSpace x).map (rationalDifferential f g x)) := by
    rw [h.1.2]
    exact hlower
  omega
theorem request_rational_image_tangent_all {n m : ℕ}
    (X : AffineVariety n) (f : Fin m → Poly n) (g : Poly n)
    (x : Point n) (hx : x ∈ X) (hg : MvPolynomial.eval x g ≠ 0) :
    (X.tangentSpace x).map (rationalDifferential f g x) ≤
      (rationalImage X f g).tangentSpace (rationalPoint f g x) := by
  exact rational_image_tangent_all X f g x hx hg
theorem request_rational_image_generic_subset {n m : ℕ}
    (X : AffineVariety n) (hX : X.IsIrreducible)
    (f : Fin m → Poly n) (g : Poly n) (W : AffineVariety m)
    (h : ForGeneralPoint X (fun x => MvPolynomial.eval x g ≠ 0 ∧ rationalPoint f g x ∈ W)) :
    (rationalImage X f g).Subvariety W := by
  exact rational_image_generic_subset X hX f g W h
end
end DistinctDistances.TrackD
end

-- DistinctDistances.TrackD.RationalImageGeometry
noncomputable section
namespace DistinctDistances.TrackD
noncomputable section
variable {d : ℕ}
theorem ForGeneralPair.on_product {X Y : AffineVariety d}
    {Q : Point d → Point d → Prop} (h : ForGeneralPair X Y Q) :
    ForGeneralPoint (productVariety X Y) (fun p => Q (productLeft p) (productRight p)) := by
  obtain ⟨g, ⟨x, hx, y, hy, hg⟩, hQ⟩ := h
  have heval (p : Point (d + d)) :
      MvPolynomial.eval p (MvPolynomial.rename finSumFinEquiv g) =
        MvPolynomial.eval (pairPt (productLeft p) (productRight p)) g := by
    rw [MvPolynomial.eval_rename]
    have heq : p ∘ finSumFinEquiv = pairPt (productLeft p) (productRight p) := by
      funext i
      cases i <;> rfl
    rw [heq]
  have hleft : productLeft (productPoint x y) = x := by
    have h := productLinearEquiv.left_inv (x, y)
    exact congrArg Prod.fst h
  have hright : productRight (productPoint x y) = y := by
    have h := productLinearEquiv.left_inv (x, y)
    exact congrArg Prod.snd h
  refine ⟨MvPolynomial.rename finSumFinEquiv g,
    ⟨productPoint x y, AffineVariety.subset_closure _ ⟨x, hx, y, hy, rfl⟩, ?_⟩, ?_⟩
  · simpa only [heval, hleft, hright] using hg
  · intro p hp hn
    have hpp : productLeft p ∈ X ∧ productRight p ∈ Y := by
      change p ∈ (productVariety X Y).points at hp
      rw [productVariety_points] at hp
      exact hp
    exact hQ (productLeft p) hpp.1 (productRight p) hpp.2 (by simpa only [heval] using hn)
theorem rational_image_dimension_le_of_generic_rank {n m : ℕ}
    (X : AffineVariety n) (hX : X.IsIrreducible) (f : Fin m → Poly n) (g : Poly n)
    (hgen : ForGeneralPoint X (fun x => MvPolynomial.eval x g ≠ 0 ∧
      (X.tangentSpace x).map (rationalDifferential f g x) =
        (rationalImage X f g).tangentSpace (rationalPoint f g x) ∧
      Module.finrank ℂ ((rationalImage X f g).tangentSpace (rationalPoint f g x)) =
        (rationalImage X f g).dimension)) :
    (rationalImage X f g).dimension ≤ X.dimension := by
  obtain ⟨x, hx, ⟨hg, hmap, hdI⟩, hdX⟩ :=
    (hgen.and hX (general_tangent_finrank X hX)).exists
  have hbound := LinearMap.finrank_range_le
    ((rationalDifferential f g x).domRestrict (X.tangentSpace x))
  rw [LinearMap.range_domRestrict, hmap, hdI, hdX] at hbound
  exact hbound
theorem rational_image_dimension_eq_of_generic_rank {n m : ℕ}
    (X : AffineVariety n) (hX : X.IsIrreducible) (f : Fin m → Poly n) (g : Poly n)
    (hgen : ForGeneralPoint X (fun x => MvPolynomial.eval x g ≠ 0 ∧
      (X.tangentSpace x).map (rationalDifferential f g x) =
        (rationalImage X f g).tangentSpace (rationalPoint f g x) ∧
      Module.finrank ℂ ((rationalImage X f g).tangentSpace (rationalPoint f g x)) =
        (rationalImage X f g).dimension))
    (hrank : ForGeneralPoint X (fun x => Module.finrank ℂ
      ((X.tangentSpace x).map (rationalDifferential f g x)) = X.dimension)) :
    (rationalImage X f g).dimension = X.dimension := by
  obtain ⟨x, hx, ⟨hg, hmap, hdI⟩, hrank⟩ := (hgen.and hX hrank).exists
  rwa [hmap, hdI] at hrank
end
end DistinctDistances.TrackD
end

-- DistinctDistances.TrackD.SecantsLabelAlgebra
noncomputable section
namespace DistinctDistances.TrackD
open scoped BigOperators Classical
noncomputable section
variable {d : ℕ}
@[simp] theorem productPoint_inl (x y : Point d) (i : Fin d) :
    productPoint x y (finSumFinEquiv (Sum.inl i)) = x i := by
  change pairPt x y (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i))) = x i
  rw [Equiv.symm_apply_apply]
  rfl
@[simp] theorem productPoint_inr (x y : Point d) (i : Fin d) :
    productPoint x y (finSumFinEquiv (Sum.inr i)) = y i := by
  change pairPt x y (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr i))) = y i
  rw [Equiv.symm_apply_apply]
  rfl
def secantChartDenominator (i : Fin d) : Poly (d + d) :=
  MvPolynomial.X (finSumFinEquiv (Sum.inr i)) -
    MvPolynomial.X (finSumFinEquiv (Sum.inl i))
def secantChartNumerator (i : Fin d) (j : Fin (d + d)) : Poly (d + d) :=
  Sum.elim (fun k => MvPolynomial.X (finSumFinEquiv (Sum.inl k)) * secantChartDenominator i)
    (fun k => MvPolynomial.X (finSumFinEquiv (Sum.inr k)) -
      MvPolynomial.X (finSumFinEquiv (Sum.inl k))) (finSumFinEquiv.symm j)
@[simp] theorem eval_secantChartDenominator (i : Fin d) (x y : Point d) :
    MvPolynomial.eval (productPoint x y) (secantChartDenominator i) = (y - x) i := by
  simp only [secantChartDenominator, map_sub, MvPolynomial.eval_X,
    productPoint, Function.comp_apply, Equiv.symm_apply_apply,
    pairPt, Sum.elim_inl, Sum.elim_inr]
  rfl
@[simp] theorem eval_secantChartNumerator_left (i k : Fin d) (x y : Point d) :
    MvPolynomial.eval (productPoint x y) (secantChartNumerator i (finSumFinEquiv (Sum.inl k))) =
      x k * (y - x) i := by
  simp only [secantChartNumerator, Equiv.symm_apply_apply, Sum.elim_inl, map_mul,
    MvPolynomial.eval_X, productPoint_inl, eval_secantChartDenominator]
@[simp] theorem eval_secantChartNumerator_right (i k : Fin d) (x y : Point d) :
    MvPolynomial.eval (productPoint x y) (secantChartNumerator i (finSumFinEquiv (Sum.inr k))) =
      (y - x) k := by
  simp only [secantChartNumerator, Equiv.symm_apply_apply, Sum.elim_inr, map_sub,
    MvPolynomial.eval_X, productPoint_inl, productPoint_inr]
  rfl
theorem rational_secant_label (i : Fin d) (x y : Point d) (hi : (y - x) i ≠ 0) :
    rationalPoint (secantChartNumerator i) (secantChartDenominator i) (productPoint x y) =
      productPoint x (dirChart (LinearMap.proj i) (y - x)) := by
  funext j
  obtain ⟨q, rfl⟩ := finSumFinEquiv.surjective j
  cases q with
  | inl k =>
    change MvPolynomial.eval (productPoint x y) (secantChartNumerator i (finSumFinEquiv (Sum.inl k))) /
      MvPolynomial.eval (productPoint x y) (secantChartDenominator i) =
        productPoint x (dirChart (LinearMap.proj i) (y - x)) (finSumFinEquiv (Sum.inl k))
    rw [productPoint_inl, eval_secantChartNumerator_left, eval_secantChartDenominator]
    exact mul_div_cancel_right₀ (x k) hi
  | inr k =>
    change MvPolynomial.eval (productPoint x y) (secantChartNumerator i (finSumFinEquiv (Sum.inr k))) /
      MvPolynomial.eval (productPoint x y) (secantChartDenominator i) =
        productPoint x (dirChart (LinearMap.proj i) (y - x)) (finSumFinEquiv (Sum.inr k))
    rw [productPoint_inr, eval_secantChartNumerator_right, eval_secantChartDenominator]
    simp only [dirChart, LinearMap.proj_apply, Pi.smul_apply, smul_eq_mul]
    rw [div_eq_mul_inv, mul_comm]
@[simp] theorem differential_secantChartDenominator (i : Fin d) (x y u v : Point d) :
    differential (secantChartDenominator i) (productPoint x y) (productPoint u v) = (v - u) i := by
  rw [secantChartDenominator, differential_sub, differential_X, differential_X]
  simp only [LinearMap.sub_apply, LinearMap.proj_apply, productPoint_inl, productPoint_inr]
  rfl
@[simp] theorem differential_secantChartNumerator_left (i k : Fin d) (x y u v : Point d) :
    differential (secantChartNumerator i (finSumFinEquiv (Sum.inl k)))
        (productPoint x y) (productPoint u v) =
      (y - x) i * u k + x k * (v - u) i := by
  simp only [secantChartNumerator, Equiv.symm_apply_apply, Sum.elim_inl,
    differential_mul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    eval_secantChartDenominator, differential_X, LinearMap.proj_apply,
    MvPolynomial.eval_X, productPoint_inl, differential_secantChartDenominator]
@[simp] theorem differential_secantChartNumerator_right (i k : Fin d) (x y u v : Point d) :
    differential (secantChartNumerator i (finSumFinEquiv (Sum.inr k)))
      (productPoint x y) (productPoint u v) = (v - u) k := by
  simp only [secantChartNumerator, Equiv.symm_apply_apply, Sum.elim_inr,
    differential_sub, differential_X, LinearMap.sub_apply, LinearMap.proj_apply,
    productPoint_inl, productPoint_inr]
  rfl
theorem rational_secant_label_differential (i : Fin d) (x y : Point d) (hi : (y - x) i ≠ 0) :
    (rationalDifferential (secantChartNumerator i) (secantChartDenominator i)
      (productPoint x y)).comp productLinearEquiv.toLinearMap =
        productLinearEquiv.toLinearMap.comp (labelDeriv (LinearMap.proj i) x y) := by
  apply LinearMap.ext
  intro p
  funext j
  obtain ⟨q, rfl⟩ := finSumFinEquiv.surjective j
  cases q with
  | inl k =>
    simp only [LinearMap.comp_apply]
    change (rationalDifferential (secantChartNumerator i) (secantChartDenominator i)
      (productPoint x y) (productPoint p.1 p.2)) (finSumFinEquiv (Sum.inl k)) =
        productPoint (labelDeriv (LinearMap.proj i) x y p).1
          (labelDeriv (LinearMap.proj i) x y p).2 (finSumFinEquiv (Sum.inl k))
    rw [productPoint_inl]
    change (rationalDifferential (secantChartNumerator i) (secantChartDenominator i)
      (productPoint x y) (productPoint p.1 p.2)) (finSumFinEquiv (Sum.inl k)) = p.1 k
    simp only [rationalDifferential, LinearMap.pi_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul, eval_secantChartDenominator,
      eval_secantChartNumerator_left, differential_secantChartNumerator_left,
      differential_secantChartDenominator]
    field_simp [hi]
    ring
  | inr k =>
    simp only [LinearMap.comp_apply]
    change (rationalDifferential (secantChartNumerator i) (secantChartDenominator i)
      (productPoint x y) (productPoint p.1 p.2)) (finSumFinEquiv (Sum.inr k)) =
        productPoint (labelDeriv (LinearMap.proj i) x y p).1
          (labelDeriv (LinearMap.proj i) x y p).2 (finSumFinEquiv (Sum.inr k))
    rw [productPoint_inr]
    change (rationalDifferential (secantChartNumerator i) (secantChartDenominator i)
      (productPoint x y) (productPoint p.1 p.2)) (finSumFinEquiv (Sum.inr k)) =
        (dirChartDeriv (LinearMap.proj i) (y - x) (p.2 - p.1)) k
    simp only [rationalDifferential, LinearMap.pi_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul, eval_secantChartDenominator,
      eval_secantChartNumerator_right, differential_secantChartNumerator_right,
      differential_secantChartDenominator, dirChartDeriv, LinearMap.id_apply,
      LinearMap.smulRight_apply, LinearMap.proj_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]
    ring
theorem dirChartDeriv_kernel_mem_line (lam : Point d →ₗ[ℂ] ℂ) (u w : Point d)
    (hlu : lam u ≠ 0) (hw : dirChartDeriv lam u w = 0) : w ∈ ℂ ∙ u := by
  rw [Submodule.mem_span_singleton]
  have hform : (lam u)⁻¹ • w - (((lam u)^2)⁻¹ * lam w) • u = 0 := by
    simpa [dirChartDeriv, LinearMap.smulRight_apply, smul_smul] using hw
  have heq := sub_eq_zero.mp hform
  have hcoeff : lam u * (((lam u)^2)⁻¹ * lam w) = (lam u)⁻¹ * lam w := by
    field_simp [hlu]
  refine ⟨(lam u)⁻¹ * lam w, ?_⟩
  symm
  calc
    w = lam u • ((lam u)⁻¹ • w) := by simp [smul_smul, hlu]
    _ = lam u • ((((lam u)^2)⁻¹ * lam w) • u) := by rw [heq]
    _ = (lam u * (((lam u)^2)⁻¹ * lam w)) • u := by rw [smul_smul]
    _ = ((lam u)⁻¹ * lam w) • u := by rw [hcoeff]
theorem labelDeriv_injective_on_product (lam : Point d →ₗ[ℂ] ℂ) (x y : Point d)
    (hlam : lam (y - x) ≠ 0) (TX TY : Submodule ℂ (Point d))
    (hTY : y - x ∉ TY) :
    Function.Injective ((labelDeriv lam x y).domRestrict (TX.prod TY)) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  rintro ⟨⟨ξ, η⟩, hmem⟩ hz
  change labelDeriv lam x y (ξ, η) = 0 at hz
  have hξ : ξ = 0 := by
    simpa [labelDeriv] using congrArg Prod.fst hz
  have hηchart : dirChartDeriv lam (y - x) η = 0 := by
    simpa [labelDeriv, hξ] using congrArg Prod.snd hz
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp
    (dirChartDeriv_kernel_mem_line lam (y - x) η hlam hηchart)
  have ha0 : a = 0 := by
    by_contra hn
    apply hTY
    have hu := TY.smul_mem a⁻¹ hmem.2
    simpa only [← ha, smul_smul, inv_mul_cancel₀ hn, one_smul] using hu
  have hη : η = 0 := by rw [← ha, ha0, zero_smul]
  apply Subtype.ext
  exact Prod.ext hξ hη
theorem labelDeriv_product_finrank (lam : Point d →ₗ[ℂ] ℂ) (x y : Point d)
    (hlam : lam (y - x) ≠ 0) (TX TY : Submodule ℂ (Point d))
    (hTY : y - x ∉ TY) :
    Module.finrank ℂ ((TX.prod TY).map (labelDeriv lam x y)) =
      Module.finrank ℂ TX + Module.finrank ℂ TY := by
  rw [← LinearMap.range_domRestrict]
  exact (LinearMap.finrank_range_of_inj
    (labelDeriv_injective_on_product lam x y hlam TX TY hTY)).trans
      ((prodSubmoduleEquiv TX TY).finrank_eq.trans Module.finrank_prod)
theorem rational_secant_tangent_map (X Y : AffineVariety d) (i : Fin d)
    (x y : Point d) (hx : x ∈ X) (hy : y ∈ Y) (hi : (y - x) i ≠ 0) :
    ((productVariety X Y).tangentSpace (productPoint x y)).map
        (rationalDifferential (secantChartNumerator i) (secantChartDenominator i) (productPoint x y)) =
      (((X.tangentSpace x).prod (Y.tangentSpace y)).map
        (labelDeriv (LinearMap.proj i) x y)).map productLinearEquiv.toLinearMap := by
  rw [← product_tangent_space X Y x y hx hy, ← Submodule.map_comp,
    rational_secant_label_differential i x y hi, Submodule.map_comp]
theorem rational_secant_tangent_finrank (X Y : AffineVariety d) (i : Fin d)
    (x y : Point d) (hx : x ∈ X) (hy : y ∈ Y) (hi : (y - x) i ≠ 0)
    (hTY : y - x ∉ Y.tangentSpace y) :
    Module.finrank ℂ (((productVariety X Y).tangentSpace (productPoint x y)).map
      (rationalDifferential (secantChartNumerator i) (secantChartDenominator i) (productPoint x y))) =
        Module.finrank ℂ (X.tangentSpace x) + Module.finrank ℂ (Y.tangentSpace y) := by
  rw [rational_secant_tangent_map X Y i x y hx hy hi, LinearEquiv.finrank_map_eq]
  exact labelDeriv_product_finrank (LinearMap.proj i) x y hi
    (X.tangentSpace x) (Y.tangentSpace y) hTY
theorem dirChart_smul (lam : Point d →ₗ[ℂ] ℂ) (u : Point d) (c : ℂ)
    (hc : c ≠ 0) (hlu : lam u ≠ 0) : dirChart lam (c • u) = dirChart lam u := by
  have hcoeff : (c * lam u)⁻¹ * c = (lam u)⁻¹ := by field_simp [hc, hlu]
  simp only [dirChart, map_smul, smul_eq_mul, smul_smul, hcoeff]
end
end DistinctDistances.TrackD
end

-- DistinctDistances.TrackD.SecantsImageGeometry
noncomputable section
namespace DistinctDistances.TrackD
noncomputable section
variable {d : ℕ}
theorem further_root_scalar_ne (x y z : Point d) (c : ℂ)
    (hzx : z ≠ x) (hzy : z ≠ y) (hz : z - x = c • (y - x)) : c ≠ 0 ∧ c ≠ 1 := by
  constructor
  · intro hc
    have h : z - x = 0 := by simpa only [hc, zero_smul] using hz
    exact hzx (sub_eq_zero.mp h)
  · intro hc
    have h : z - x = y - x := by simpa only [hc, one_smul] using hz
    exact hzy (sub_left_inj.mp h)
theorem further_root_chart_ne_zero (i : Fin d) (x y z : Point d) (c : ℂ)
    (hc : c ≠ 0) (hi : (y - x) i ≠ 0) (hz : z - x = c • (y - x)) :
    (z - x) i ≠ 0 := by
  have h : (z - x) i = c * (y - x) i := by
    simpa only [Pi.smul_apply, smul_eq_mul] using congrFun hz i
  rw [h]
  exact mul_ne_zero hc hi
theorem further_root_labels_eq (i : Fin d) (x y z : Point d) (c : ℂ)
    (hc : c ≠ 0) (hi : (y - x) i ≠ 0) (hz : z - x = c • (y - x)) :
    rationalPoint (secantChartNumerator i) (secantChartDenominator i) (productPoint x y) =
      rationalPoint (secantChartNumerator i) (secantChartDenominator i) (productPoint x z) := by
  rw [rational_secant_label i x y hi,
    rational_secant_label i x z (further_root_chart_ne_zero i x y z c hc hi hz), hz,
    dirChart_smul (LinearMap.proj i) (y - x) c hc hi]
set_option maxHeartbeats 1000000 in
theorem further_root_label_tangents (X Y Y' : AffineVariety d)
    (hX : X.IsIrreducible) (hY : Y.IsIrreducible) (hY' : Y'.IsIrreducible)
    (hdim : Y'.dimension = Y.dimension) (hlpos : 0 < Y.dimension)
    (htr : ForGeneralPair X Y (fun x y =>
      y - x ∉ X.tangentSpace x ∧ y - x ∉ Y.tangentSpace y))
    (hroot : ForGeneralPair X Y (fun x y =>
      ∃ z ∈ Y', z ≠ x ∧ z ≠ y ∧ ∃ c : ℂ, z - x = c • (y - x))) :
    ∃ i : Fin d, ForGeneralPair X Y (fun x y =>
      ∃ z ∈ Y', ∃ c : ℂ, c ≠ 0 ∧ c ≠ 1 ∧ z - x = c • (y - x) ∧ (y - x) i ≠ 0 ∧
        ((X.tangentSpace x).prod (⊥ : Submodule ℂ (Point d))).map
          (labelDeriv (LinearMap.proj i) x z) ≤
            ((X.tangentSpace x).prod (Y.tangentSpace y)).map
              (labelDeriv (LinearMap.proj i) x y)) := by
  obtain ⟨x₀, hx₀, y₀, hy₀, htrans₀⟩ := htr.exists
  have hu₀ : y₀ - x₀ ≠ 0 := by
    intro h
    apply htrans₀.1
    rw [h]
    exact Submodule.zero_mem _
  have hex : ∃ i : Fin d, (y₀ - x₀) i ≠ 0 := by
    by_contra h
    push Not at h
    apply hu₀
    funext i
    exact h i
  obtain ⟨i, hi₀⟩ := hex
  let f := secantChartNumerator i
  let g := secantChartDenominator i
  let S := productVariety X Y
  let S' := productVariety X Y'
  let W := rationalImage S f g
  let W' := rationalImage S' f g
  have hS : S.IsIrreducible := productVariety_irreducible X Y hX hY
  have hS' : S'.IsIrreducible := productVariety_irreducible X Y' hX hY'
  have hchart : ForGeneralPair X Y (fun x y => (y - x) i ≠ 0) := by
    refine ⟨MvPolynomial.rename finSumFinEquiv.symm g, ⟨x₀, hx₀, y₀, hy₀, ?_⟩, ?_⟩
    · simpa only [eval_product_rename, g, eval_secantChartDenominator] using hi₀
    · intro x hx y hy hn
      simpa only [eval_product_rename, g, eval_secantChartDenominator] using hn
  have hg : g ∉ S.ideal := by
    intro hg
    have hp : productPoint x₀ y₀ ∈ S := AffineVariety.subset_closure _ ⟨x₀, hx₀, y₀, hy₀, rfl⟩
    have hzero := hp g hg
    change MvPolynomial.eval (productPoint x₀ y₀) g = 0 at hzero
    exact hi₀ (by simpa only [g, eval_secantChartDenominator] using hzero)
  have hrootchart := hroot.and hX hY hchart
  have hg' : g ∉ S'.ideal := by
    obtain ⟨x, hx, y, hy, ⟨z, hz, hzx, hzy, c, hline⟩, hi⟩ := hrootchart.exists
    have hc := (further_root_scalar_ne x y z c hzx hzy hline).1
    have hzgi := further_root_chart_ne_zero i x y z c hc hi hline
    intro hg'
    have hp : productPoint x z ∈ S' := AffineVariety.subset_closure _ ⟨x, hx, z, hz, rfl⟩
    have hzero := hp g hg'
    change MvPolynomial.eval (productPoint x z) g = 0 at hzero
    exact hzgi (by simpa only [g, eval_secantChartDenominator] using hzero)
  obtain ⟨hW, hgenW⟩ := request_rational_image_generic_tangent S hS f g hg
  obtain ⟨hW', hgenW'⟩ := request_rational_image_generic_tangent S' hS' f g hg'
  have hsubsetPair : ForGeneralPair X Y (fun x y =>
      MvPolynomial.eval (productPoint x y) g ≠ 0 ∧ rationalPoint f g (productPoint x y) ∈ W') := by
    apply hrootchart.mono
    intro x hx y hy hh
    rcases hh with ⟨⟨z, hz, hzx, hzy, c, hline⟩, hi⟩
    have hc := (further_root_scalar_ne x y z c hzx hzy hline).1
    have hzgi := further_root_chart_ne_zero i x y z c hc hi hline
    refine ⟨by simpa only [g, eval_secantChartDenominator] using hi, ?_⟩
    have heq := further_root_labels_eq i x y z c hc hi hline
    change rationalPoint (secantChartNumerator i) (secantChartDenominator i) (productPoint x y) ∈ W'
    rw [heq]
    exact rationalPoint_mem_image S' f g (productPoint x z)
      (AffineVariety.subset_closure _ ⟨x, hx, z, hz, rfl⟩)
      (by simpa only [g, eval_secantChartDenominator] using hzgi)
  have hsubsetSource : ForGeneralPoint S (fun p => MvPolynomial.eval p g ≠ 0 ∧ rationalPoint f g p ∈ W') := by
    simpa only [productPoint_left_right] using hsubsetPair.on_product
  have hsub : W.Subvariety W' := request_rational_image_generic_subset S hS f g W' hsubsetSource
  have hdx := (general_tangent_finrank X hX).on_left ⟨y₀, hy₀⟩
  have hdy := (general_tangent_finrank Y hY).on_right ⟨x₀, hx₀⟩
  have hrankPair : ForGeneralPair X Y (fun x y => Module.finrank ℂ
      ((S.tangentSpace (productPoint x y)).map (rationalDifferential f g (productPoint x y))) = S.dimension) := by
    apply (((htr.and hX hY hchart).and hX hY hdx).and hX hY hdy).mono
    intro x hx y hy hh
    rcases hh with ⟨⟨⟨htrans, hi⟩, hdx⟩, hdy⟩
    have hr := rational_secant_tangent_finrank X Y i x y hx hy hi htrans.2
    simpa only [S, f, g, product_dimension X Y hX hY, hdx, hdy] using hr
  have hrankSource : ForGeneralPoint S (fun p => Module.finrank ℂ
      ((S.tangentSpace p).map (rationalDifferential f g p)) = S.dimension) := by
    apply hrankPair.on_product.mono
    intro p hp hh
    have heq := productPoint_left_right p
    rw [heq] at hh
    exact hh
  have hdimW : W.dimension = S.dimension :=
    rational_image_dimension_eq_of_generic_rank S hS f g hgenW hrankSource
  have hdimW' : W'.dimension ≤ S'.dimension :=
    rational_image_dimension_le_of_generic_rank S' hS' f g hgenW'
  have hsourceEq : S'.dimension = S.dimension := by
    simp only [S, S', product_dimension X Y hX hY, product_dimension X Y' hX hY', hdim]
  have hdimEq : W.dimension = W'.dimension := by
    have hlo := irreducible_dimension_mono W W' hW hW' hsub
    rw [hsourceEq, ← hdimW] at hdimW'
    exact Nat.le_antisymm hlo hdimW'
  have hpos : 0 < W'.dimension := by
    rw [← hdimEq, hdimW]
    have hsdim := product_dimension X Y hX hY
    change 0 < (productVariety X Y).dimension
    rw [hsdim]
    omega
  have hWW' : W = W' := irreducible_subvariety_eq_of_pos_dimension_eq W W' hW hW' hsub hpos hdimEq
  refine ⟨i, ?_⟩
  apply (hroot.and hX hY hgenW.on_product).mono
  intro x hx y hy hh
  rcases hh with ⟨⟨z, hz, hzx, hzy, c, hline⟩, hgi, hmap, hdim⟩
  have hi : (y - x) i ≠ 0 := by simpa only [g, eval_secantChartDenominator] using hgi
  obtain ⟨hc0, hc1⟩ := further_root_scalar_ne x y z c hzx hzy hline
  have hzgi := further_root_chart_ne_zero i x y z c hc0 hi hline
  have hlabels := further_root_labels_eq i x y z c hc0 hi hline
  have hchain := request_rational_image_tangent_all S' f g (productPoint x z)
    (AffineVariety.subset_closure _ ⟨x, hx, z, hz, rfl⟩)
    (by simpa only [g, eval_secantChartDenominator] using hzgi)
  rw [rational_secant_tangent_map X Y' i x z hx hz hzgi] at hchain
  have hsmall : (X.tangentSpace x).prod (⊥ : Submodule ℂ (Point d)) ≤
      (X.tangentSpace x).prod (Y'.tangentSpace z) := by
    intro p hp
    refine ⟨hp.1, ?_⟩
    have hp0 : p.2 = 0 := by
      have hbot : p.2 ∈ (⊥ : Submodule ℂ (Point d)) := hp.2
      simpa using hbot
    rw [hp0]
    exact Submodule.zero_mem _
  have hsmallMap := (Submodule.map_mono (f := productLinearEquiv.toLinearMap)
    (Submodule.map_mono (f := labelDeriv (LinearMap.proj i) x z) hsmall)).trans hchain
  change (((X.tangentSpace x).prod (⊥ : Submodule ℂ (Point d))).map
    (labelDeriv (LinearMap.proj i) x z)).map productLinearEquiv.toLinearMap ≤
      W'.tangentSpace (rationalPoint f g (productPoint x z)) at hsmallMap
  rw [← hWW', ← hlabels] at hsmallMap
  have hfull : (((X.tangentSpace x).prod (Y.tangentSpace y)).map
      (labelDeriv (LinearMap.proj i) x y)).map productLinearEquiv.toLinearMap =
        W.tangentSpace (rationalPoint f g (productPoint x y)) := by
    rw [← rational_secant_tangent_map X Y i x y hx hy hi]
    exact hmap
  rw [← hfull] at hsmallMap
  refine ⟨z, hz, c, hc0, hc1, hline, hi, ?_⟩
  exact (Submodule.map_le_map_iff_of_injective productLinearEquiv.injective _ _).mp hsmallMap
end
end DistinctDistances.TrackD
end

-- DistinctDistances.TrackD.SecantsRank
noncomputable section
namespace DistinctDistances.TrackD
noncomputable section
variable {d : ℕ}
theorem secant_rank_conclusion (TX TY : Submodule ℂ (Point d)) (v : Point d)
    (hTX : v ∉ TX) (hTY : v ∉ TY) (hinc : TX ≤ TY ⊔ (ℂ ∙ v)) :
    Module.finrank ℂ TX ≤ Module.finrank ℂ TY ∧
      (Module.finrank ℂ TX = Module.finrank ℂ TY →
        TX ⊔ (ℂ ∙ v) = TY ⊔ (ℂ ∙ v)) := by
  have hle : TX ⊔ (ℂ ∙ v) ≤ TY ⊔ (ℂ ∙ v) := sup_le hinc le_sup_right
  have hrX : Module.finrank ℂ ↥(TX ⊔ (ℂ ∙ v)) = Module.finrank ℂ TX + 1 :=
    Submodule.finrank_sup_span_singleton hTX
  have hrY : Module.finrank ℂ ↥(TY ⊔ (ℂ ∙ v)) = Module.finrank ℂ TY + 1 :=
    Submodule.finrank_sup_span_singleton hTY
  constructor
  · have hm := Submodule.finrank_mono hle
    omega
  · intro hdim
    exact Submodule.eq_of_le_of_finrank_eq hle (by rw [hrX, hrY, hdim])
theorem generic_secant_rank (X Y : AffineVariety d) (k l : ℕ)
    (hX : X.IsIrreducible) (hY : Y.IsIrreducible)
    (hk : X.dimension = k) (hl : Y.dimension = l)
    (htr : ForGeneralPair X Y (fun x y =>
      y - x ∉ X.tangentSpace x ∧ y - x ∉ Y.tangentSpace y))
    (hinc : ForGeneralPair X Y (fun x y =>
      X.tangentSpace x ≤ Y.tangentSpace y ⊔ (ℂ ∙ (y - x)))) :
    k ≤ l ∧ (k = l → ForGeneralPair X Y (fun x y =>
      X.tangentSpace x ⊔ (ℂ ∙ (y - x)) = Y.tangentSpace y ⊔ (ℂ ∙ (y - x)))) := by
  obtain ⟨x₀, hx₀, y₀, hy₀, _⟩ := htr.exists
  have hdX : ForGeneralPoint X (fun x => Module.finrank ℂ (X.tangentSpace x) = k) := by
    simpa only [hk] using general_tangent_finrank X hX
  have hdY : ForGeneralPoint Y (fun y => Module.finrank ℂ (Y.tangentSpace y) = l) := by
    simpa only [hl] using general_tangent_finrank Y hY
  have hdata := (((htr.and hX hY hinc).and hX hY (hdX.on_left ⟨y₀, hy₀⟩)).and
    hX hY (hdY.on_right ⟨x₀, hx₀⟩))
  have hle : k ≤ l := by
    obtain ⟨x, hx, y, hy, ⟨⟨⟨htrans, hi⟩, hdx⟩, hdy⟩⟩ := hdata.exists
    have h := (secant_rank_conclusion (X.tangentSpace x) (Y.tangentSpace y)
      (y - x) htrans.1 htrans.2 hi).1
    simpa only [hdx, hdy] using h
  refine ⟨hle, ?_⟩
  intro heq
  apply hdata.mono
  intro x hx y hy h
  rcases h with ⟨⟨⟨htrans, hi⟩, hdx⟩, hdy⟩
  apply (secant_rank_conclusion (X.tangentSpace x) (Y.tangentSpace y)
    (y - x) htrans.1 htrans.2 hi).2
  rw [hdx, hdy, heq]
end
end DistinctDistances.TrackD
end

-- DistinctDistances.TrackD.PerspectiveGeometry
noncomputable section
namespace DistinctDistances.TrackD.PerspectiveCore
open scoped Classical
noncomputable section
variable {G : Type*} [Group G]
theorem planar_stabilizer_bound (Y : AffineVariety 2) (hY : IsCurve Y)
    (hne : Y.points.Nonempty)
    (hproper : ∀ L : AffineSubspace ℂ (Point 2), Module.finrank ℂ L.direction = 1 →
      ¬ Y.points ⊆ L)
    (χ : G →* ℂˣ) (b : G → Point 2)
    (hcomp : ∀ g h, b (g * h) = (χ g : ℂ) • b h + b g)
    (hfaithful : ∀ g, χ g = 1 → b g = 0 → g = 1)
    (hpreserve : ∀ g p, p ∈ Y → orbit χ b p g ∈ Y) :
    (Set.univ : Set G).Finite ∧ ((Set.univ : Set G).ncard : ℝ) ≤ (Y.degree : ℝ) := by
  obtain ⟨p₀, hp₀⟩ := hne
  have htranslation : ∀ g, χ g = 1 → b g = 0 := by
    intro g hg
    by_contra hb
    let L := AffineSubspace.mk' p₀ (ℂ ∙ b g)
    have hL : Module.finrank ℂ L.direction = 1 := by
      rw [AffineSubspace.direction_mk']
      exact finrank_span_singleton hb
    obtain ⟨hT, _⟩ := request_planar_curve_line_intersection Y hY L hL (hproper L hL)
    apply hb
    apply translation_zero_of_finite_orbit χ b hcomp g hg p₀
      (Y.points ∩ (L : Set (Point 2))) hT
    intro n
    refine ⟨hpreserve (g ^ n) p₀ hp₀, ?_⟩
    rw [translation_orbit_form χ b hcomp g hg p₀]
    apply AffineSubspace.mem_mk'.mpr
    change p₀ + n • b g - p₀ ∈ (ℂ ∙ b g : Submodule ℂ (Point 2))
    rw [add_sub_cancel_left]
    have hm : (n : ℂ) • b g ∈ (ℂ ∙ b g : Submodule ℂ (Point 2)) :=
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self (b g))
    simpa only [Nat.cast_smul_eq_nsmul] using hm
  have hinj := scalar_injective χ b hfaithful htranslation
  obtain ⟨c, hcenter⟩ := center_exists χ b hinj hcomp
  let v : Point 2 := Pi.single (0 : Fin 2) (1 : ℂ)
  have hv : v ≠ 0 := by
    intro h
    have := congrFun h (0 : Fin 2)
    simpa [v] using this
  let L₀ := AffineSubspace.mk' c (ℂ ∙ v)
  have hL₀ : Module.finrank ℂ L₀.direction = 1 := by
    rw [AffineSubspace.direction_mk']
    exact finrank_span_singleton hv
  obtain ⟨p, hp, hpL₀⟩ := Set.not_subset.mp (hproper L₀ hL₀)
  have hpc : p ≠ c := by
    rintro rfl
    exact hpL₀ (AffineSubspace.self_mem_mk' _ _)
  let L := AffineSubspace.mk' c (ℂ ∙ (p - c))
  have hL : Module.finrank ℂ L.direction = 1 := orbit_line_dimension c p hpc
  obtain ⟨hT, hdeg⟩ := request_planar_curve_line_intersection Y hY L hL (hproper L hL)
  obtain ⟨hfin, hcard⟩ := stabilizer_bound χ b c p hinj hcenter hpc
    (Y.points ∩ (L : Set (Point 2))) hT
    (fun g => ⟨hpreserve g p hp, orbit_on_line χ b c p hcenter g⟩)
  refine ⟨hfin, ?_⟩
  have hcardR : ((Set.univ : Set G).ncard : ℝ) ≤
      ((Y.points ∩ (L : Set (Point 2))).ncard : ℝ) := by exact_mod_cast hcard
  exact hcardR.trans hdeg
end
end DistinctDistances.TrackD.PerspectiveCore
end

-- DistinctDistances.TrackD.PerspectiveGroup
noncomputable section
namespace DistinctDistances.TrackD
open scoped Classical
noncomputable section
structure ScalarAffine where
  scalar : ℂˣ
  offset : Point 2
namespace ScalarAffine
theorem ext {g h : ScalarAffine} (hs : g.scalar = h.scalar) (ho : g.offset = h.offset) :
    g = h := by
  cases g
  cases h
  simp_all
instance : One ScalarAffine := ⟨⟨1, 0⟩⟩
instance : Mul ScalarAffine := ⟨fun g h =>
  ⟨g.scalar * h.scalar, (g.scalar : ℂ) • h.offset + g.offset⟩⟩
instance : Inv ScalarAffine := ⟨fun g =>
  ⟨g.scalar⁻¹, (-((g.scalar⁻¹ : ℂˣ) : ℂ)) • g.offset⟩⟩
@[simp] theorem scalar_one : (1 : ScalarAffine).scalar = 1 := rfl
@[simp] theorem offset_one : (1 : ScalarAffine).offset = 0 := rfl
@[simp] theorem scalar_mul (g h : ScalarAffine) :
    (g * h).scalar = g.scalar * h.scalar := rfl
@[simp] theorem offset_mul (g h : ScalarAffine) :
    (g * h).offset = (g.scalar : ℂ) • h.offset + g.offset := rfl
@[simp] theorem scalar_inv (g : ScalarAffine) : (g⁻¹).scalar = g.scalar⁻¹ := rfl
@[simp] theorem offset_inv (g : ScalarAffine) :
    (g⁻¹).offset = -((g.scalar⁻¹ : ℂˣ) : ℂ) • g.offset := rfl
instance : Group ScalarAffine where
  mul_assoc g h k := by
    apply ScalarAffine.ext
    · simp [mul_assoc]
    · simp [smul_add, mul_smul, add_assoc]
  one_mul g := by
    apply ScalarAffine.ext <;> simp
  mul_one g := by
    apply ScalarAffine.ext <;> simp
  inv_mul_cancel g := by
    apply ScalarAffine.ext <;> simp
def act (g : ScalarAffine) (x : Point 2) : Point 2 :=
  (g.scalar : ℂ) • x + g.offset
@[simp] theorem act_one (x : Point 2) : act 1 x = x := by simp [act]
theorem act_mul (g h : ScalarAffine) (x : Point 2) :
    act (g * h) x = act g (act h x) := by
  simp [act, smul_add, mul_smul, add_assoc]
@[simp] theorem act_inv_act (g : ScalarAffine) (x : Point 2) :
    act g⁻¹ (act g x) = x := by rw [← act_mul, inv_mul_cancel, act_one]
@[simp] theorem act_act_inv (g : ScalarAffine) (x : Point 2) :
    act g (act g⁻¹ x) = x := by rw [← act_mul, mul_inv_cancel, act_one]
def scalarHom : ScalarAffine →* ℂˣ where
  toFun := scalar
  map_one' := rfl
  map_mul' _ _ := rfl
def stabilizer (Y : AffineVariety 2) : Subgroup ScalarAffine where
  carrier := {g | ∀ x, act g x ∈ Y ↔ x ∈ Y}
  one_mem' := by simp
  mul_mem' := by
    intro g h hg hh x
    rw [act_mul, hg, hh]
  inv_mem' := by
    intro g hg x
    simpa using (hg (act g⁻¹ x)).symm
theorem stabilizer_faithful (Y : AffineVariety 2) (g : stabilizer Y)
    (hs : g.val.scalar = 1) (hb : g.val.offset = 0) : g = 1 := by
  apply Subtype.ext
  apply ScalarAffine.ext <;> assumption
theorem stabilizer_degree_bound (Y : AffineVariety 2) (hY : IsCurve Y)
    (hne : Y.points.Nonempty)
    (hproper : ∀ L : AffineSubspace ℂ (Point 2), Module.finrank ℂ L.direction = 1 →
      ¬ Y.points ⊆ L) :
    (Set.univ : Set (stabilizer Y)).Finite ∧
      ((Set.univ : Set (stabilizer Y)).ncard : ℝ) ≤ (Y.degree : ℝ) := by
  let χ : stabilizer Y →* ℂˣ := scalarHom.comp (stabilizer Y).subtype
  let b : stabilizer Y → Point 2 := fun g => g.val.offset
  apply PerspectiveCore.planar_stabilizer_bound Y hY hne hproper χ b
  · intro g h
    exact offset_mul g.val h.val
  · intro g hs hb
    exact stabilizer_faithful Y g hs hb
  · intro g x hx
    exact (g.property x).mpr hx
end ScalarAffine
end
end DistinctDistances.TrackD
end

-- DistinctDistances.Bridges.ProjectiveCurves
noncomputable section
namespace DistinctDistances.Bridges
open scoped Classical
noncomputable section
local instance ddLocal918x4z0 {σ : Type*} {R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
 theorem affineVector_ne_zero {n : ℕ} (x : Point n) : Fin.cons 1 x ≠ (0 : Point (n+1)) := by
  intro hz
  have h := congrFun hz 0
  simpa using h
 theorem affineEmbedding_injective {n : ℕ} :
    Function.Injective (affineEmbedding : Point n → ProjectivePoint (n+1)) := by
  intro x y h
  obtain ⟨c,hc⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _
    (affineVector_ne_zero x) (affineVector_ne_zero y)).mp h
  change (c : ℂ) • Fin.cons 1 y = Fin.cons 1 x at hc
  have h0 := congrFun hc 0
  have hc1 : (c : ℂ) = 1 := by simpa using h0
  funext i
  have hi := congrFun hc i.succ
  simpa [hc1] using hi.symm
 theorem affineEmbedding_rep_zero_ne {n : ℕ} (x : Point n) :
    (affineEmbedding x).rep 0 ≠ 0 := by
  obtain ⟨c,hc⟩ := Projectivization.exists_smul_eq_mk_rep ℂ
    (Fin.cons 1 x : Point (n+1)) (affineVector_ne_zero x)
  change (c : ℂ) • Fin.cons 1 x = (affineEmbedding x).rep at hc
  have he : (affineEmbedding x).rep 0 = (c : ℂ) := by
    rw [← hc]
    simp
  rw [he]
  exact Units.ne_zero c
 theorem chartCoordinates_affineEmbedding {n : ℕ} (x : Point n) :
    chartCoordinates 0 (affineEmbedding x) = x := by
  obtain ⟨c,hc⟩ := Projectivization.exists_smul_eq_mk_rep ℂ
    (Fin.cons 1 x : Point (n+1)) (affineVector_ne_zero x)
  change (c : ℂ) • Fin.cons 1 x = (affineEmbedding x).rep at hc
  funext i
  simp [chartCoordinates, ← hc, Units.ne_zero c]
 theorem homogeneous_mem_projectiveClosure_iff {n D : ℕ} (Y : AffineVariety n)
    (f : Poly (n+1)) (hf : f.IsHomogeneous D) :
    f ∈ (projectiveClosure Y).ideal ↔ chartPullback 0 f ∈ Y.ideal := by
  rw [← Y.vanishingIdeal_points]
  constructor
  · intro h x hx
    change MvPolynomial.eval x (chartPullback 0 f) = 0
    rw [eval_chartPullback_zero]
    exact h (Fin.cons 1 x) ⟨affineVector_ne_zero x, x,hx,rfl⟩
  · intro h v hv
    obtain ⟨hv,x,hx,he⟩ := hv
    obtain ⟨c,hc⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ hv
      (affineVector_ne_zero x)).mp he.symm
    change (c : ℂ) • Fin.cons 1 x = v at hc
    have hz : MvPolynomial.eval (Fin.cons 1 x) f = 0 := by
      rw [← eval_chartPullback_zero]
      exact h x hx
    change MvPolynomial.eval v f = 0
    rw [← hc, homogeneous_eval_smul f hf, hz, mul_zero]
 theorem projectiveClosure_chart_zero {n : ℕ} (Y : AffineVariety n) :
    (projectiveClosure Y).affineChart 0 = Y := by
  have hi : (projectiveClosure Y).ideal.map (chartPullback 0).toRingHom = Y.ideal := by
    apply le_antisymm
    · apply Ideal.map_le_iff_le_comap.mpr
      intro f hf
      rw [← Y.vanishingIdeal_points]
      intro x hx
      change MvPolynomial.eval x (chartPullback 0 f) = 0
      rw [eval_chartPullback_zero]
      exact hf (Fin.cons 1 x) ⟨affineVector_ne_zero x,x,hx,rfl⟩
    · intro f hf
      rw [← chartPullback_homogenize f]
      apply Ideal.mem_map_of_mem
      exact (homogeneous_mem_projectiveClosure_iff Y (homogenize f)
        (homogenize_homogeneous f)).mpr (by rw [chartPullback_homogenize]; exact hf)
  apply AffineVariety.ext
  change ((projectiveClosure Y).ideal.map (chartPullback 0).toRingHom).radical = Y.ideal
  rw [hi, Y.isRadical.radical]
 theorem projectiveClosure_irreducible {n : ℕ} (Y : AffineVariety n)
    (hY : Y.IsIrreducible) : (projectiveClosure Y).IsIrreducible := by
  apply (projectiveClosure Y).isHomogeneous.isPrime_of_homogeneous_mem_or_mem
  · intro htop
    have hchart : (projectiveClosure Y).affineChart 0 = AffineVariety.empty := by
      apply AffineVariety.ext
      simp [ProjectiveVariety.affineChart, AffineVariety.ofIdeal, htop,
        AffineVariety.empty, Ideal.map_top, Ideal.radical_top]
    have he : Y.ideal = ⊤ := by
      rw [projectiveClosure_chart_zero] at hchart
      have hi := congrArg AffineVariety.ideal hchart
      simpa [AffineVariety.empty, AffineVariety.ofIdeal, Ideal.radical_top] using hi
    exact hY.ne_top he
  · rintro f g ⟨D,hf⟩ ⟨E,hg⟩ hfg
    have hfg' : chartPullback 0 f * chartPullback 0 g ∈ Y.ideal := by
      rw [← map_mul]
      exact (homogeneous_mem_projectiveClosure_iff Y (f*g) (hf.mul hg)).mp hfg
    rcases hY.mem_or_mem hfg' with h | h
    · exact Or.inl ((homogeneous_mem_projectiveClosure_iff Y f hf).mpr h)
    · exact Or.inr ((homogeneous_mem_projectiveClosure_iff Y g hg).mpr h)
 theorem projective_irreducible_isPure {n : ℕ} (Y : ProjectiveVariety n)
    (hY : Y.IsIrreducible) : Y.IsPure Y.dimension := by
  letI : Y.ideal.IsPrime := hY
  intro W
  have hi : W.val.ideal = Y.ideal := by
    have hw := W.property
    change W.val.ideal ∈ Y.ideal.minimalPrimes at hw
    simpa only [Ideal.minimalPrimes_eq_subsingleton_self, Set.mem_singleton_iff]
      using hw
  rw [ProjectiveVariety.ext hi]
 theorem projectiveClosure_multiplicity {n : ℕ} (Y : AffineVariety n) (p : Point n) :
    (projectiveClosure Y).multiplicity (affineEmbedding p) = Y.multiplicity p := by
  rw [(projectiveClosure Y).multiplicity_chart (affineEmbedding p) 0
    (affineEmbedding_rep_zero_ne p), projectiveClosure_chart_zero,
    chartCoordinates_affineEmbedding]
end
end DistinctDistances.Bridges
end

-- DistinctDistances.Bridges.HomogeneousEnvelope
noncomputable section
local instance ddLocal1030x1z0 {σ : Type*} {R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
namespace DistinctDistances.Bridges
noncomputable section
open scoped Classical
theorem homogeneous_minimal_prime {n : ℕ} (I Q : Ideal (Poly n))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin n) ℂ))
    (hQ : Q ∈ I.minimalPrimes) :
    Q.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin n) ℂ) := by
  let A := MvPolynomial.homogeneousSubmodule (Fin n) ℂ
  have hIQ : I ≤ Q := hQ.le
  have hcore : I ≤ (Q.homogeneousCore A).toIdeal := by
    rw [← hI.toIdeal_homogeneousCore_eq_self]
    exact Ideal.homogeneousCore_mono A hIQ
  have hback : Q ≤ (Q.homogeneousCore A).toIdeal :=
    hQ.2 ⟨hQ.isPrime.homogeneousCore, hcore⟩ (Ideal.toIdeal_homogeneousCore_le A Q)
  have heq : (Q.homogeneousCore A).toIdeal = Q :=
    le_antisymm (Ideal.toIdeal_homogeneousCore_le A Q) hback
  rw [← heq]
  exact (Q.homogeneousCore A).isHomogeneous
def projectiveVarietyOfHomogeneousPrime {n : ℕ} (Q : Ideal (Poly n))
    (hQ : Q.IsPrime)
    (hhom : Q.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin n) ℂ))
    (hcoord : ∃ i : Fin n, MvPolynomial.X i ∉ Q) : ProjectiveVariety n where
  ideal := Q
  isRadical := hQ.isRadical
  isHomogeneous := hhom
  isSaturated := by
    intro f hf
    obtain ⟨i, hi⟩ := hcoord
    obtain ⟨r, hr⟩ := hf i
    exact (hQ.mem_or_mem hr).resolve_left (fun hpow => hi (hQ.mem_of_pow_mem r hpow))
theorem exists_coordinate_not_mem_minimal_prime {n : ℕ} (I Q : Ideal (Poly n))
    (hI : IrrelevantSaturated I) (hQ : Q ∈ I.minimalPrimes) :
    ∃ i : Fin n, MvPolynomial.X i ∉ Q := by
  by_contra hcoord
  have hvars : ∀ i : Fin n, MvPolynomial.X i ∈ Q := by
    intro i
    by_contra hi
    exact hcoord ⟨i, hi⟩
  have : Module.Finite (Poly n) (Poly n ⧸ I) :=
    Module.Finite.of_surjective I.mkQ (Submodule.mkQ_surjective I)
  have hmem : Q ∈ associatedPrimes (Poly n) (Poly n ⧸ I) := by
    have hsub :=
      Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes
        (Poly n) (Poly n ⧸ I)
    rw [Ideal.annihilator_quotient] at hsub
    exact hsub hQ
  have hassoc : ∃ x : Poly n ⧸ I,
      Q = (⊥ : Submodule (Poly n) (Poly n ⧸ I)).colon {x} :=
    (isAssociatedPrime_iff.mp (AssociatedPrimes.mem_iff.mp hmem)).2
  obtain ⟨x, hx⟩ := hassoc
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective x
  have hmul (i : Fin n) : MvPolynomial.X i * a ∈ I := by
    have hXi : (MvPolynomial.X i : Poly n) • x = 0 := by
      have hcol : (MvPolynomial.X i : Poly n) ∈
          (⊥ : Submodule (Poly n) (Poly n ⧸ I)).colon {x} := by
        rw [← hx]
        exact hvars i
      rw [Submodule.mem_colon_singleton, Submodule.mem_bot] at hcol
      exact hcol
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    calc
      Ideal.Quotient.mk I (MvPolynomial.X i * a)
          = Ideal.Quotient.mk I ((MvPolynomial.X i : Poly n) • a) := by rw [smul_eq_mul]
      _ = (MvPolynomial.X i : Poly n) • Ideal.Quotient.mk I a := by
            rw [← Ideal.Quotient.mk_eq_mk, Submodule.Quotient.mk_smul,
              Ideal.Quotient.mk_eq_mk]
      _ = (MvPolynomial.X i : Poly n) • x := by rw [ha]
      _ = 0 := hXi
  have haI : a ∈ I := hI a (fun i => ⟨1, by rw [pow_one]; exact hmul i⟩)
  have hx0 : x = 0 := by
    rw [← ha, Ideal.Quotient.eq_zero_iff_mem]
    exact haI
  have hcolon : (⊥ : Submodule (Poly n) (Poly n ⧸ I)).colon
      {(0 : Poly n ⧸ I)} = ⊤ := by
    ext r
    simp [Submodule.mem_colon_singleton]
  have hQtop : Q = ⊤ := by
    rw [hx, hx0, hcolon]
  exact hQ.isPrime.ne_top hQtop
theorem homogeneous_envelope_carriers (d : ℕ) (hd : 3 ≤ d) (D : ℕ) (E : Set (Poly d))
    (hE : ∀ f ∈ E, f.IsHomogeneous D) (V : ProjectiveVariety d)
    (hpoints : V.points = {z | ∀ f ∈ E, MvPolynomial.eval z.rep f = 0}) :
    ∃ F : ProjectiveFamily.Family d,
      (∀ Y ∈ F, Y.IsIrreducible ∧ Y.IsComponentOf V ∧ Y.dimension ≤ d) ∧
      ProjectiveFamily.locus F = V := by
  let Qs := {Q : Ideal (Poly d) // Q ∈ V.ideal.minimalPrimes}
  let : Fintype Qs :=
    (Ideal.finite_minimalPrimes_of_isNoetherianRing (Poly d) V.ideal).fintype
  let φ : Qs → ProjectiveVariety d := fun Q =>
    projectiveVarietyOfHomogeneousPrime Q.1 Q.2.isPrime
      (homogeneous_minimal_prime V.ideal Q.1 V.isHomogeneous Q.2)
      (exists_coordinate_not_mem_minimal_prime V.ideal Q.1 V.isSaturated Q.2)
  let F : ProjectiveFamily.Family d := Finset.univ.image φ
  refine ⟨F, ?_, ?_⟩
  · intro Y hY
    obtain ⟨Q, _, rfl⟩ := Finset.mem_image.mp hY
    refine ⟨Q.2.isPrime, Q.2, ?_⟩
    have hne := ProjectiveFamily.irreducible_points_nonempty (φ Q) Q.2.isPrime
    have hcone := (φ Q).dimension_cone hne
    have hle := affine_dimension_le (φ Q).affineCone
    rw [hcone] at hle
    exact (Nat.le_succ _).trans hle
  · apply ProjectiveVariety.ext
    have hloc : (ProjectiveFamily.locus F).ideal =
        ProjectiveVariety.vanishingIdeal (⋃ Y ∈ F, Y.points) := rfl
    rw [hloc]
    have hrad : sInf V.ideal.minimalPrimes = V.ideal := by
      rw [Ideal.sInf_minimalPrimes, V.isRadical.radical]
    ext f
    constructor
    · intro hf
      rw [← hrad, Ideal.mem_sInf]
      intro Q hQ
      have hY : φ ⟨Q, hQ⟩ ∈ F :=
        Finset.mem_image.mpr ⟨⟨Q, hQ⟩, Finset.mem_univ _, rfl⟩
      have hfY : f ∈ ProjectiveVariety.vanishingIdeal (φ ⟨Q, hQ⟩).points := by
        unfold ProjectiveVariety.vanishingIdeal
        rw [MvPolynomial.mem_vanishingIdeal_iff]
        intro x hx
        obtain ⟨hv, hxV⟩ := hx
        have hxU : x ∈ ProjectiveVariety.nonzeroRepresentatives (⋃ Y ∈ F, Y.points) :=
          ⟨hv, by
            simp only [Set.mem_iUnion]
            exact ⟨φ ⟨Q, hQ⟩, hY, hxV⟩⟩
        exact (MvPolynomial.mem_vanishingIdeal_iff.mp hf) x hxU
      rw [ProjectiveVariety.vanishingIdeal_points] at hfY
      exact hfY
    · intro hf
      unfold ProjectiveVariety.vanishingIdeal
      rw [MvPolynomial.mem_vanishingIdeal_iff]
      intro x hx
      obtain ⟨hx0, hxU⟩ := hx
      simp only [Set.mem_iUnion] at hxU
      obtain ⟨Y, hY, hxY⟩ := hxU
      obtain ⟨Q, _, rfl⟩ := Finset.mem_image.mp hY
      have hfY : f ∈ ProjectiveVariety.vanishingIdeal (φ Q).points := by
        rw [ProjectiveVariety.vanishingIdeal_points]
        exact Q.2.le hf
      exact (MvPolynomial.mem_vanishingIdeal_iff.mp hfY) x ⟨hx0, hxY⟩
end
end DistinctDistances.Bridges
end

-- DistinctDistances.TrackE.RequestsStar
noncomputable section
namespace DistinctDistances.Request
open scoped BigOperators Classical
noncomputable section
theorem homogeneous_envelope_carriers (d : ℕ) (hd : 3 ≤ d) (D : ℕ) (E : Set (Poly d))
    (hE : ∀ f ∈ E, f.IsHomogeneous D) (V : ProjectiveVariety d)
    (hpoints : V.points = {z | ∀ f ∈ E, MvPolynomial.eval z.rep f = 0}) :
    ∃ F : ProjectiveFamily.Family d,
      (∀ Y ∈ F, Y.IsIrreducible ∧ Y.IsComponentOf V ∧ Y.dimension ≤ d) ∧
      ProjectiveFamily.locus F = V :=
  Bridges.homogeneous_envelope_carriers d hd D E hE V hpoints
end
end DistinctDistances.Request
end

-- DistinctDistances.TrackE.CommonRadialChartData
noncomputable section
namespace DistinctDistances.SparseCones
noncomputable section
def commonRadialNumerator {d : ℕ} (p : Point d) (j : Fin d) : Poly d :=
  MvPolynomial.X j - MvPolynomial.C (p j)
def commonRadialDenominator {d : ℕ} (i₀ : Fin d) (p : Point d) : Poly d :=
  commonRadialNumerator p i₀
def commonRadialChartImage {d : ℕ} (i₀ : Fin d) (p : Point d)
    (Y : AffineVariety d) : AffineVariety d :=
  TrackD.rationalImage Y (commonRadialNumerator p) (commonRadialDenominator i₀ p)
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.Bridges.DirectionSections
noncomputable section
namespace DistinctDistances.Bridges
noncomputable section
open scoped BigOperators Classical
local instance ddLocal1145x4z0 {σ : Type*} {R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
variable {n : ℕ}
def linearForm (c : Point n) : Poly n :=
  ∑ i : Fin n, MvPolynomial.C (c i) * MvPolynomial.X i
theorem linearForm_homogeneous (c : Point n) : (linearForm c).IsHomogeneous 1 := by
  unfold linearForm
  apply MvPolynomial.IsHomogeneous.sum
  intro i _
  exact (MvPolynomial.isHomogeneous_C (Fin n) (c i)).mul (MvPolynomial.isHomogeneous_X ℂ i)
theorem eval_linearForm (c x : Point n) :
    MvPolynomial.eval x (linearForm c) = ∑ i, c i * x i := by
  unfold linearForm
  rw [← MvPolynomial.aeval_eq_eval, map_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  simp [map_mul, MvPolynomial.aeval_X]
theorem linearMap_eq_sum (φ : Point n →ₗ[ℂ] ℂ) (x : Point n) :
    φ x = ∑ i, x i * φ (Pi.single i 1) := by
  have hx : x = ∑ i, x i • (Pi.single i 1 : Point n) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    φ x = φ (∑ i, x i • (Pi.single i 1 : Point n)) := congrArg φ hx
    _ = ∑ i, φ (x i • (Pi.single i 1 : Point n)) := by rw [map_sum]
    _ = ∑ i, x i * φ (Pi.single i 1) := by
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [map_smul, smul_eq_mul]
def rayAlgHom (v : Point n) : Poly n →ₐ[ℂ] Polynomial ℂ :=
  MvPolynomial.aeval (fun i => Polynomial.C (v i) * Polynomial.X)
def rayVariety (v : Point n) : AffineVariety n where
  ideal := RingHom.ker (rayAlgHom v)
  isRadical := (RingHom.ker_isPrime (rayAlgHom v)).isRadical
theorem rayVariety_irreducible (v : Point n) : (rayVariety v).IsIrreducible :=
  RingHom.ker_isPrime (rayAlgHom v)
theorem rayAlgHom_linearForm (v c : Point n) :
    rayAlgHom v (linearForm c) = Polynomial.C (∑ i, c i * v i) * Polynomial.X := by
  calc
    rayAlgHom v (linearForm c)
        = ∑ i, rayAlgHom v (MvPolynomial.C (c i) * MvPolynomial.X i) := by
          simp only [linearForm, map_sum]
    _ = ∑ i, Polynomial.C (c i) * (Polynomial.C (v i) * Polynomial.X) := by
          refine Finset.sum_congr rfl ?_
          intro i _
          simp only [rayAlgHom, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
            Polynomial.algebraMap_eq]
    _ = ∑ i, Polynomial.C (c i * v i) * Polynomial.X := by
          refine Finset.sum_congr rfl ?_
          intro i _
          rw [← mul_assoc, ← Polynomial.C_mul]
    _ = (∑ i, Polynomial.C (c i * v i)) * Polynomial.X := by
          rw [← Finset.sum_mul]
    _ = Polynomial.C (∑ i, c i * v i) * Polynomial.X := by
          rw [← map_sum (Polynomial.C)]
theorem ray_eval (v : Point n) (c : ℂ) (f : Poly n) :
    MvPolynomial.aeval (c • v) f = Polynomial.eval c (rayAlgHom v f) := by
  refine MvPolynomial.hom_eq_hom (MvPolynomial.aeval (c • v)).toRingHom
    ((Polynomial.evalRingHom c).comp (rayAlgHom v).toRingHom) ?_ ?_ f
  · ext a
    simp [rayAlgHom]
  · intro i
    rw [RingHom.comp_apply]
    change MvPolynomial.aeval (c • v) (MvPolynomial.X i) =
      Polynomial.eval c (rayAlgHom v (MvPolynomial.X i))
    rw [MvPolynomial.aeval_X, rayAlgHom, MvPolynomial.aeval_X, Pi.smul_apply, smul_eq_mul,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    ring
theorem rayVariety_points (v : Point n) :
    (rayVariety v).points = {x | ∃ c : ℂ, x = c • v} := by
  ext x
  constructor
  · intro hx
    by_contra hnot
    have hspan : x ∉ Submodule.span ℂ {v} := by
      intro hxspan
      apply hnot
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hxspan
      exact ⟨c, hc.symm⟩
    obtain ⟨φ, hφx, hmap⟩ :=
      (Submodule.span ℂ {v}).exists_dual_map_eq_bot_of_notMem hspan inferInstance
    have hvanish : ∀ y ∈ Submodule.span ℂ {v}, φ y = 0 := by
      intro y hy
      have hm : φ y ∈ (Submodule.span ℂ {v}).map φ :=
        Submodule.mem_map.mpr ⟨y, hy, rfl⟩
      simpa [hmap] using hm
    let c : Point n := fun i => φ (Pi.single i 1)
    have hker : linearForm c ∈ RingHom.ker (rayAlgHom v) := by
      rw [RingHom.mem_ker, rayAlgHom_linearForm]
      have hφv : φ v = 0 := hvanish v (Submodule.subset_span (Set.mem_singleton v))
      have hcoeff : ∑ i, c i * v i = 0 := by
        have hswap : ∑ i, c i * v i = ∑ i, v i * c i := by
          refine Finset.sum_congr rfl ?_
          intro i _
          rw [mul_comm]
        rw [hswap]
        simpa [c] using (linearMap_eq_sum φ v).symm.trans hφv
      rw [hcoeff, map_zero, zero_mul]
    have hx0 : MvPolynomial.aeval x (linearForm c) = 0 := hx _ hker
    rw [MvPolynomial.aeval_eq_eval, eval_linearForm] at hx0
    have hxφ : φ x = ∑ i, x i * c i := linearMap_eq_sum φ x
    have : φ x = 0 := by
      rw [hxφ]
      simpa [mul_comm] using hx0
    exact hφx this
  · rintro ⟨c, rfl⟩
    intro f hf
    rw [ray_eval]
    have hf0 : rayAlgHom v f = 0 := by
      simpa [rayVariety] using hf
    simp [hf0]
theorem rayVariety_dimension {v : Point n} (hv : v ≠ 0) : (rayVariety v).dimension = 1 := by
  let I := (rayVariety v).ideal
  have hI : I = RingHom.ker (rayAlgHom v) := rfl
  have : I.IsPrime := by
    rw [hI]
    exact RingHom.ker_isPrime (rayAlgHom v)
  have htrdeg : Algebra.trdeg ℂ (Poly n ⧸ I) ≤ 1 := by
    calc
      Algebra.trdeg ℂ (Poly n ⧸ I) ≤ Algebra.trdeg ℂ (Polynomial ℂ) := by
        rw [hI]
        exact trdeg_le_of_injective
          (Ideal.kerLiftAlg (rayAlgHom v))
          (Ideal.kerLiftAlg_injective (rayAlgHom v))
      _ = 1 := Polynomial.trdeg_of_isDomain
  have hdim := OAI.QuarticPowerFree.hilbert_natDegree_eq_trdeg I
    (OAI.QuarticPowerFree.coordinateHilbert I)
    (OAI.QuarticPowerFree.coordinateHilbert_eventually I)
  have hle : (rayVariety v).dimension ≤ 1 := by
    have hcard : ((rayVariety v).dimension : Cardinal) ≤ 1 := by
      change ((OAI.QuarticPowerFree.coordinateHilbert I).natDegree : Cardinal) ≤ 1
      rw [hdim]
      exact htrdeg
    exact_mod_cast hcard
  have hne : (rayVariety v).dimension ≠ 0 := by
    intro hdim0
    obtain ⟨x, hx, _⟩ := TrackA.zeroDim_irreducible_data (rayVariety v)
      (rayVariety_irreducible v) hdim0
    have hzero : (0 : Point n) ∈ (rayVariety v).points := by
      rw [rayVariety_points]
      exact ⟨0, by simp⟩
    have hvmem : v ∈ (rayVariety v).points := by
      rw [rayVariety_points]
      exact ⟨1, by simp⟩
    rw [hx] at hzero hvmem
    have h0x : (0 : Point n) = x := Set.mem_singleton_iff.mp hzero
    have hvx : v = x := Set.mem_singleton_iff.mp hvmem
    exact hv (h0x.trans hvx.symm).symm
  omega
private theorem irreducible_dimension_mono (V W : AffineVariety n)
    (hV : V.IsIrreducible) (hW : W.IsIrreducible) (hVW : V.Subvariety W) :
    V.dimension ≤ W.dimension := by
  have : V.ideal.IsPrime := hV
  have : W.ideal.IsPrime := hW
  exact OAI.QuarticPowerFree.affineDimension_antitone W.ideal V.ideal hVW
private theorem irreducible_subvariety_eq (V W : AffineVariety n)
    (hV : V.IsIrreducible) (hW : W.IsIrreducible) (hVW : V.Subvariety W)
    (hpos : 0 < W.dimension) (hdim : V.dimension = W.dimension) : V = W := by
  have : V.ideal.IsPrime := hV
  by_contra hne
  have hstrict : W.ideal < V.ideal := lt_of_le_of_ne hVW (by
    intro heq
    exact hne (AffineVariety.ext heq.symm))
  obtain ⟨f, hfV, hfW⟩ := SetLike.exists_of_lt hstrict
  have hcut : W.ideal ⊔ Ideal.span {f} ≤ V.ideal := by
    apply sup_le hVW
    apply Ideal.span_le.mpr
    intro a ha
    have heq : a = f := Set.mem_singleton_iff.mp ha
    change a ∈ V.ideal
    rw [heq]
    exact hfV
  obtain ⟨J, hJ, hJV⟩ := Ideal.exists_minimalPrimes_le hcut
  let Z : AffineVariety n := ⟨J, hJ.isPrime.isRadical⟩
  have hcomp : Z.IsComponentOf (W.ideal ⊔ Ideal.span {f}) := hJ
  have hZd : Z.dimension = W.dimension - 1 :=
    TrackA.fa_bezout_proper_dimension W Z hW f hfW hcomp (W.dimension - 1) (by omega)
  have hle : V.dimension ≤ Z.dimension :=
    irreducible_dimension_mono V Z hV hJ.isPrime hJV
  omega
theorem projective_singleton_locus (V : ProjectiveVariety n) :
    ProjectiveFamily.locus {V} = V := by
  apply ProjectiveVariety.ext
  have hset : (⋃ W ∈ ({V} : ProjectiveFamily.Family n), W.points) = V.points := by
    ext z
    simp
  change ProjectiveVariety.vanishingIdeal
    (⋃ W ∈ ({V} : ProjectiveFamily.Family n), W.points) = V.ideal
  rw [hset]
  exact V.vanishingIdeal_points
theorem projective_zero_dim_singleton (Y : ProjectiveVariety n) (hY : Y.IsIrreducible)
    (hdim : Y.dimension = 0) : ∃ p : ProjectivePoint n, Y.points = {p} := by
  obtain ⟨p, hp⟩ := ProjectiveFamily.irreducible_points_nonempty Y hY
  let R := rayVariety p.rep
  have hRne : p.rep ≠ 0 := p.rep_nonzero
  have hRdim : R.dimension = 1 := rayVariety_dimension hRne
  have hcone : Y.affineCone.dimension = 1 := by
    rw [Y.dimension_cone ⟨p, hp⟩, hdim]
  have hsub : R.points ⊆ Y.affineCone.points := by
    intro x hx
    rw [rayVariety_points] at hx
    obtain ⟨c, rfl⟩ := hx
    exact TrackA.cone_smul_mem Y p.rep
      ((Y.mem_points_mk_iff p.rep p.rep_nonzero).1 (by simpa using hp)) c
  have hRsub : R.Subvariety Y.affineCone :=
    (AffineVariety.subvariety_iff_points_subset R Y.affineCone).2 hsub
  have heq : R = Y.affineCone :=
    irreducible_subvariety_eq R Y.affineCone (rayVariety_irreducible p.rep) hY hRsub
      (by rw [hcone]; exact Nat.one_pos) (hRdim.trans hcone.symm)
  refine ⟨p, ?_⟩
  ext q
  constructor
  · intro hq
    have hqrep : q.rep ∈ Y.affineCone.points :=
      (Y.mem_points_mk_iff q.rep q.rep_nonzero).1 (by simpa using hq)
    rw [← heq, rayVariety_points] at hqrep
    obtain ⟨c, hc⟩ := hqrep
    have hc0 : c ≠ 0 := by
      intro hz
      apply q.rep_nonzero
      simp [hc, hz]
    rw [← Projectivization.mk_rep q, ← Projectivization.mk_rep p]
    exact (Projectivization.mk_eq_mk_iff' ℂ q.rep p.rep q.rep_nonzero p.rep_nonzero).2
      ⟨c, hc.symm⟩
  · intro hq
    have hq' : q = p := Set.mem_singleton_iff.mp hq
    simpa [hq'] using hp
theorem projective_proper_linear_section (Y : ProjectiveVariety n) (hY : Y.IsIrreducible)
    (m : ℕ) (hm : Y.dimension = m + 1) (ℓ : Poly n) (hℓ : ℓ.IsHomogeneous 1)
    (hnot : ℓ ∉ Y.ideal) :
    ∃ F : ProjectiveFamily.Family n,
      (∀ V ∈ F, V.IsIrreducible ∧ V.dimension = m ∧
        V.ideal ∈ (Y.ideal ⊔ Ideal.span {ℓ}).minimalPrimes) ∧
      ProjectiveFamily.degree F ≤ Y.degree ∧
      ∀ z : ProjectivePoint n, z ∈ Y.points → MvPolynomial.eval z.rep ℓ = 0 →
        ∃ V ∈ F, z ∈ V.points := by
  let F0 : ProjectiveFamily.Family n := {Y}
  have hlocus : ProjectiveFamily.locus F0 = Y := projective_singleton_locus Y
  have hpure : ProjectiveFamily.IsPure F0 (m + 1) := by
    intro V hV
    have hV' : V = Y := Finset.mem_singleton.mp hV
    subst hV'
    exact ⟨hY, hm⟩
  have havoid : ∀ V ∈ F0, ℓ ∉ V.ideal := by
    intro V hV
    have hV' : V = Y := Finset.mem_singleton.mp hV
    simpa [hV'] using hnot
  let J := Y.ideal ⊔ Ideal.span {ℓ}
  have hspan : (Ideal.span {ℓ}).IsHomogeneous
      (MvPolynomial.homogeneousSubmodule (Fin n) ℂ) := by
    apply Ideal.homogeneous_span
    rintro f (rfl : f = ℓ)
    exact ⟨1, hℓ⟩
  have hJ : J.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin n) ℂ) :=
    Y.isHomogeneous.sup hspan
  let Qs := {Q : Ideal (Poly n) // Q ∈ J.minimalPrimes}
  let : Fintype Qs := (Ideal.finite_minimalPrimes_of_isNoetherianRing (Poly n) J).fintype
  have hJeq : (ProjectiveFamily.locus F0).ideal ⊔ Ideal.span {ℓ} = J := by
    rw [hlocus]
  have hAff (Q : Qs) : OAI.QuarticPowerFree.affineDimension Q.val = m + 1 := by
    have hmem : Q.val ∈ ((ProjectiveFamily.locus F0).ideal ⊔ Ideal.span {ℓ}).minimalPrimes := by
      simpa [hJeq] using Q.property
    exact TrackA.projective_linear_cut_minimal_prime_dimension F0 m hpure ℓ havoid
      Q.val hmem
  let φ : Qs → ProjectiveVariety n := fun Q =>
    TrackA.projectiveVarietyOfHomogeneousPrime Q.val Q.property.isPrime
      (TrackA.homogeneous_minimal_prime J Q.val hJ Q.property)
      (TrackA.prime_coordinate_not_mem_of_positive_dimension Q.val Q.property.isPrime
        (by rw [hAff Q]; omega))
  let F := Finset.univ.image φ
  have hmemF (Q : Qs) : φ Q ∈ F := Finset.mem_image.mpr ⟨Q, Finset.mem_univ _, rfl⟩
  have hF : ∀ V ∈ F, V.IsIrreducible ∧ V.dimension = m ∧
      V.ideal ∈ J.minimalPrimes := by
    intro V hV
    obtain ⟨Q, _, rfl⟩ := Finset.mem_image.mp hV
    refine ⟨Q.property.isPrime, ?_, Q.property⟩
    have hne := ProjectiveFamily.irreducible_points_nonempty (φ Q) Q.property.isPrime
    have hcone := (φ Q).dimension_cone hne
    change OAI.QuarticPowerFree.affineDimension Q.val = (φ Q).dimension + 1 at hcone
    rw [hAff Q] at hcone
    omega
  have hdegree : ProjectiveFamily.degree F ≤ Y.degree := by
    have hcut := TrackA.fa_bezout_projective_cut Y hY ℓ 1 hℓ hnot m hm F (by
      intro V hV
      exact (hF V hV).2.2)
    calc
      ProjectiveFamily.degree F ≤ (1 : ℚ) * Y.degree := hcut.2
      _ = Y.degree := one_mul _
  have hcover : ∀ z : ProjectivePoint n, z ∈ Y.points → MvPolynomial.eval z.rep ℓ = 0 →
      ∃ V ∈ F, z ∈ V.points := by
    intro z hzY heval
    have hzcone : z.rep ∈ Y.affineCone.points :=
      (Y.mem_points_mk_iff z.rep z.rep_nonzero).1 (by simpa using hzY)
    let P := MvPolynomial.vanishingIdeal ℂ ({z.rep} : Set (Point n))
    have hYP : Y.ideal ≤ P := by
      intro g hg
      exact (MvPolynomial.mem_vanishingIdeal_singleton_iff z.rep g).2 (hzcone g hg)
    have hℓP : Ideal.span {ℓ} ≤ P := by
      rw [Ideal.span_singleton_le_iff_mem]
      exact (MvPolynomial.mem_vanishingIdeal_singleton_iff z.rep ℓ).2 <| by
        rw [MvPolynomial.aeval_eq_eval]
        exact heval
    have hJP : J ≤ P := sup_le hYP hℓP
    obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_minimalPrimes_le hJP
    let c : Qs := ⟨Q, hQ⟩
    refine ⟨φ c, hmemF c, ?_⟩
    rw [← Projectivization.mk_rep z, ProjectiveVariety.mem_points_mk_iff]
    intro f hf
    exact (MvPolynomial.mem_vanishingIdeal_singleton_iff z.rep f).1 (hQP hf)
  exact ⟨F, hF, hdegree, hcover⟩
theorem direction_variety_basics (d : ℕ) :
    ∀ Y : ProjectiveVariety d, Y.IsIrreducible →
      1 ≤ (Y.degree : ℝ) ∧ Y.dimension < d := by
  intro Y hY
  constructor
  · have hdeg : (1 : ℚ) ≤ Y.degree := by
      rw [← Y.degree_cone]
      exact Y.affineCone.one_le_degree hY.ne_top
    exact_mod_cast hdeg
  · have hne := ProjectiveFamily.irreducible_points_nonempty Y hY
    have hcone := Y.dimension_cone hne
    have hle := affine_dimension_le Y.affineCone
    omega
theorem zero_dim_direction_locus (d : ℕ) :
    ∀ Y : ProjectiveVariety d, Y.IsIrreducible → Y.dimension = 0 →
      ∃ F : Finset (ProjectivePoint d), Y.points ⊆ (F : Set (ProjectivePoint d)) ∧
        (F.card : ℝ) ≤ (Y.degree : ℝ) := by
  intro Y hY hdim
  obtain ⟨p, hp⟩ := projective_zero_dim_singleton Y hY hdim
  refine ⟨{p}, ?_, ?_⟩
  · rw [hp, Finset.coe_singleton]
  · have hdeg : (1 : ℚ) ≤ Y.degree := by
      rw [← Y.degree_cone]
      exact Y.affineCone.one_le_degree hY.ne_top
    have hcard : ({p} : Finset (ProjectivePoint d)).card = 1 := by simp
    rw [hcard]
    exact_mod_cast hdeg
theorem sum_cplx_mul {d : ℕ} (a b : RPoint d) :
    ∑ i, cplx a i * cplx b i = ((inner ℝ a b : ℝ) : ℂ) := by
  simp only [cplx, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  ring
theorem direction_hyperplane_sections (d : ℕ) :
    ∀ Y : ProjectiveVariety d, Y.IsIrreducible → 1 ≤ Y.dimension →
      ∀ n : RPoint d, (∃ v ∈ Y.affineCone.points, ∑ i, v i * cplx n i ≠ 0) →
        ∃ F : ProjectiveFamily.Family d,
          (∀ V ∈ F, V.IsIrreducible ∧ V.dimension + 1 = Y.dimension) ∧
          (∑ V ∈ F, (V.degree : ℝ)) ≤ (Y.degree : ℝ) ∧
          ∀ p q : RPoint d, DirMem Y p q → inner ℝ (q - p) n = 0 →
            ∃ V ∈ F, DirMem V p q := by
  intro Y hY hdim n hv
  let ℓ : Poly d := linearForm (cplx n)
  have hℓ : ℓ.IsHomogeneous 1 := linearForm_homogeneous (cplx n)
  have hnot : ℓ ∉ Y.ideal := by
    intro hℓY
    obtain ⟨v, hvY, hvn⟩ := hv
    have hzero : MvPolynomial.aeval v ℓ = 0 := hvY ℓ hℓY
    rw [MvPolynomial.aeval_eq_eval, eval_linearForm] at hzero
    apply hvn
    simpa [mul_comm] using hzero
  have hm : Y.dimension = (Y.dimension - 1) + 1 := by omega
  obtain ⟨F, hF, hdegree, hcover⟩ :=
    projective_proper_linear_section Y hY (Y.dimension - 1) hm ℓ hℓ hnot
  refine ⟨F, ?_, ?_, ?_⟩
  · intro V hV
    rcases hF V hV with ⟨hirr, hVdim, _⟩
    exact ⟨hirr, by omega⟩
  · have hsum : (∑ V ∈ F, (V.degree : ℝ)) = ((ProjectiveFamily.degree F : ℚ) : ℝ) := by
      simp [ProjectiveFamily.degree]
    rw [hsum]
    exact_mod_cast hdegree
  · intro p q hdir hinner
    rcases hdir with ⟨hq, hz⟩
    let z := radialProjection (cplx p) (cplx q) hq
    have hzY : z ∈ Y.points := hz
    have hdisp : cplx q - cplx p = cplx (q - p) := by
      ext i
      simp [cplx]
    have heval0 : MvPolynomial.eval (cplx q - cplx p) ℓ = 0 := by
      rw [eval_linearForm, hdisp, sum_cplx_mul, real_inner_comm]
      exact congrArg (fun t : ℝ => (t : ℂ)) hinner
    obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ (cplx q - cplx p)
      (sub_ne_zero.mpr hq)
    have hunit : z.rep = a • (cplx q - cplx p) := by
      simpa [z, radialProjection] using ha.symm
    have hrep : z.rep = (a : ℂ) • (cplx q - cplx p) := by
      rw [hunit, Units.smul_def]
    have hevalRep : MvPolynomial.eval z.rep ℓ = 0 := by
      rw [hrep, homogeneous_eval_smul ℓ hℓ (a : ℂ) (cplx q - cplx p), heval0]
      simp
    obtain ⟨V, hV, hzV⟩ := hcover z hzY hevalRep
    exact ⟨V, hV, ⟨hq, by simpa [z] using hzV⟩⟩
theorem curve_linear_sections (d : ℕ) :
    ∀ Y : ProjectiveVariety d, Y.IsIrreducible → Y.dimension = 1 →
      ∀ W : Submodule ℂ (Point d), Module.finrank ℂ W ≤ 3 →
        (∀ z ∈ Y.points, z.submodule ≤ W) ∨
        ∃ F : Finset (ProjectivePoint d), (F.card : ℝ) ≤ (Y.degree : ℝ) ∧
          ∀ z ∈ Y.points, z.submodule ≤ W → z ∈ F := by
  intro Y hY hdim W _hW
  by_cases hcontain : ∀ z ∈ Y.points, z.submodule ≤ W
  · exact Or.inl hcontain
  · right
    push Not at hcontain
    obtain ⟨z0, hz0Y, hz0W⟩ := hcontain
    have hrep : z0.rep ∉ W := by
      intro hmem
      apply hz0W
      rw [Projectivization.submodule_eq]
      exact (Submodule.span_singleton_le_iff_mem z0.rep W).2 hmem
    obtain ⟨φ, hφ, hmap⟩ := W.exists_dual_map_eq_bot_of_notMem hrep inferInstance
    have hvanish : ∀ u ∈ W, φ u = 0 := by
      intro u hu
      have hm : φ u ∈ W.map φ := Submodule.mem_map.mpr ⟨u, hu, rfl⟩
      simpa [hmap] using hm
    let c : Point d := fun i => φ (Pi.single i 1)
    let ℓ : Poly d := linearForm c
    have hℓ : ℓ.IsHomogeneous 1 := linearForm_homogeneous c
    have hnot : ℓ ∉ Y.ideal := by
      intro hℓY
      have hzero : MvPolynomial.aeval z0.rep ℓ = 0 :=
        ((Y.mem_points_mk_iff z0.rep z0.rep_nonzero).1 (by simpa using hz0Y)) ℓ hℓY
      rw [MvPolynomial.aeval_eq_eval, eval_linearForm] at hzero
      have hφ0 : φ z0.rep = 0 := by
        rw [linearMap_eq_sum]
        simpa [c, mul_comm] using hzero
      exact hφ hφ0
    have hm : Y.dimension = 0 + 1 := by simp [hdim]
    obtain ⟨G, hG, hdegree, hcover⟩ :=
      projective_proper_linear_section Y hY 0 hm ℓ hℓ hnot
    let S := {V : ProjectiveVariety d // V ∈ G}
    let pt : S → ProjectivePoint d := fun V =>
      Classical.choose (projective_zero_dim_singleton V.val (hG V.val V.property).1
        (hG V.val V.property).2.1)
    have hpt (V : S) : V.val.points = {pt V} :=
      Classical.choose_spec (projective_zero_dim_singleton V.val (hG V.val V.property).1
        (hG V.val V.property).2.1)
    let F : Finset (ProjectivePoint d) := Finset.univ.image pt
    have hcardNat : F.card ≤ G.card := by
      have hle : F.card ≤ (Finset.univ : Finset S).card := by
        simpa [F] using Finset.card_image_le (s := (Finset.univ : Finset S)) (f := pt)
      have hS : (Finset.univ : Finset S).card = G.card := by
        rw [Finset.card_univ]
        exact Fintype.card_coe G
      exact hle.trans_eq hS
    have hGcard : (G.card : ℚ) ≤ ProjectiveFamily.degree G := by
      unfold ProjectiveFamily.degree
      calc
        (G.card : ℚ) = ∑ V ∈ G, (1 : ℚ) := by simp
        _ ≤ ∑ V ∈ G, V.degree := by
          apply Finset.sum_le_sum
          intro V hV
          rw [← (V.degree_cone)]
          exact V.affineCone.one_le_degree (hG V hV).1.ne_top
    have hcard : (F.card : ℝ) ≤ (Y.degree : ℝ) := by
      have hrat : (F.card : ℚ) ≤ Y.degree := by
        calc
          (F.card : ℚ) ≤ (G.card : ℚ) := by exact_mod_cast hcardNat
          _ ≤ ProjectiveFamily.degree G := hGcard
          _ ≤ Y.degree := hdegree
      exact_mod_cast hrat
    refine ⟨F, hcard, ?_⟩
    intro z hzY hzW
    have hrepW : z.rep ∈ W := by
      rw [Projectivization.submodule_eq] at hzW
      exact (Submodule.span_singleton_le_iff_mem z.rep W).1 hzW
    have heval : MvPolynomial.eval z.rep ℓ = 0 := by
      rw [eval_linearForm]
      have hφ0 : φ z.rep = 0 := hvanish z.rep hrepW
      rw [linearMap_eq_sum] at hφ0
      simpa [c, ℓ, mul_comm] using hφ0
    obtain ⟨V, hV, hzV⟩ := hcover z hzY heval
    have hzpt : z = pt ⟨V, hV⟩ := by
      have : z ∈ ({pt ⟨V, hV⟩} : Set (ProjectivePoint d)) := by
        rw [← hpt ⟨V, hV⟩]
        exact hzV
      exact Set.mem_singleton_iff.mp this
    exact Finset.mem_image.mpr ⟨⟨V, hV⟩, Finset.mem_univ _, hzpt.symm⟩
end
end DistinctDistances.Bridges
end

-- DistinctDistances.TrackE.DirectionalGeometry
noncomputable section
namespace DistinctDistances
noncomputable section
namespace Request
open scoped BigOperators
def DirectionVarietyBasics (d : ℕ) : Prop :=
  ∀ Y : ProjectiveVariety d, Y.IsIrreducible →
    1 ≤ (Y.degree : ℝ) ∧ Y.dimension < d
def ZeroDimDirectionLocus (d : ℕ) : Prop :=
  ∀ Y : ProjectiveVariety d, Y.IsIrreducible → Y.dimension = 0 →
    ∃ F : Finset (ProjectivePoint d), Y.points ⊆ (F : Set (ProjectivePoint d)) ∧
      (F.card : ℝ) ≤ (Y.degree : ℝ)
def DirectionHyperplaneSections (d : ℕ) : Prop :=
  ∀ Y : ProjectiveVariety d, Y.IsIrreducible → 1 ≤ Y.dimension →
    ∀ n : RPoint d, (∃ v ∈ Y.affineCone.points, ∑ i, v i * cplx n i ≠ 0) →
      ∃ F : ProjectiveFamily.Family d,
        (∀ V ∈ F, V.IsIrreducible ∧ V.dimension + 1 = Y.dimension) ∧
        (∑ V ∈ F, (V.degree : ℝ)) ≤ (Y.degree : ℝ) ∧
        ∀ p q : RPoint d, DirMem Y p q → inner ℝ (q - p) n = 0 →
          ∃ V ∈ F, DirMem V p q
def CurveLinearSections (d : ℕ) : Prop :=
  ∀ Y : ProjectiveVariety d, Y.IsIrreducible → Y.dimension = 1 →
    ∀ W : Submodule ℂ (Point d), Module.finrank ℂ W ≤ 3 →
      (∀ z ∈ Y.points, z.submodule ≤ W) ∨
      ∃ F : Finset (ProjectivePoint d), (F.card : ℝ) ≤ (Y.degree : ℝ) ∧
        ∀ z ∈ Y.points, z.submodule ≤ W → z ∈ F
theorem directionVarietyBasics (d : ℕ) : DirectionVarietyBasics d :=
  Bridges.direction_variety_basics d
theorem zeroDimDirectionLocus (d : ℕ) : ZeroDimDirectionLocus d :=
  Bridges.zero_dim_direction_locus d
theorem directionHyperplaneSections (d : ℕ) : DirectionHyperplaneSections d :=
  Bridges.direction_hyperplane_sections d
theorem curveLinearSections (d : ℕ) : CurveLinearSections d :=
  Bridges.curve_linear_sections d
end Request
end
end DistinctDistances
end

-- DistinctDistances.TrackE.CurveSpan
noncomputable section
namespace DistinctDistances
noncomputable section
namespace Reduction
variable {d : ℕ}
open Classical in
theorem curve_direction_count_of_small_span (hsections : Request.CurveLinearSections d)
    (P T : Finset (RPoint d)) (p : RPoint d) (Y : ProjectiveVariety d)
    (hY : Y.IsIrreducible) (hdim : Y.dimension = 1) (hT : T ⊆ P)
    (hdir : ∀ q ∈ T, DirMem Y p q) (U : Submodule ℝ (RPoint d))
    (hU : Module.finrank ℝ U ≤ 3) (hTU : ∀ q ∈ T, q - p ∈ U)
    (H K A : ℝ) (hA : 1 ≤ A) (hdegree : 0 ≤ (Y.degree : ℝ))
    (hlight : ∀ q ∈ T, ((P.filter (· ∈ affineSpan ℝ {p, q})).card : ℝ) ≤ H)
    (hgreedy : SpansAtMostPlane Y → (T.card : ℝ) ≤ K * A * (Y.degree : ℝ)) :
    (T.card : ℝ) ≤ (1 + |H| + |K|) * (Y.degree : ℝ) * A := by
  classical
  let C : ℝ := 1 + |H| + |K|
  have hCH : |H| ≤ C := by dsimp [C]; nlinarith [abs_nonneg K]
  have hCK : K ≤ C := by dsimp [C]; nlinarith [le_abs_self K, abs_nonneg H]
  obtain ⟨W, hW, hWU⟩ := exists_complex_span_of_real_subspace U
  rcases hsections Y hY hdim W (hW.trans hU) with hcontained | ⟨F, hFdegree, hF⟩
  · have hspan : SpansAtMostPlane Y := ⟨W, hW.trans hU, hcontained⟩
    calc
      _ ≤ K * A * (Y.degree : ℝ) := hgreedy hspan
      _ ≤ C * A * (Y.degree : ℝ) := by gcongr
      _ = C * (Y.degree : ℝ) * A := by ring
  · have hcover : ∀ q ∈ T, ∃ h : cplx q ≠ cplx p,
        radialProjection (cplx p) (cplx q) h ∈ F := by
      intro q hq
      obtain ⟨hc, hqY⟩ := hdir q hq
      refine ⟨hc, hF _ hqY ?_⟩
      exact radialProjection_submodule_le_of_mem p q hc W (hWU (q - p) (hTU q hq))
    have hcount := card_partners_on_finite_directions_le_degree P T p F |H|
      (Y.degree : ℝ) (abs_nonneg H) hT
      (fun q hq => (hlight q hq).trans (le_abs_self H)) hcover hFdegree
    calc
      _ ≤ |H| * (Y.degree : ℝ) := hcount
      _ ≤ C * (Y.degree : ℝ) := mul_le_mul_of_nonneg_right hCH hdegree
      _ ≤ C * (Y.degree : ℝ) * A := by
        have hC : 0 ≤ C := by dsimp [C]; positivity
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hA (mul_nonneg hC hdegree)
end Reduction
end
end DistinctDistances
end
