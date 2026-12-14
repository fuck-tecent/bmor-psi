import Mathlib
import Conjectures.Erdos.P1083.Part004

-- Adapted and regrouped for 4.36.0 for the distance exponent problem.
-- Portions from distinct-distances-lean4, Copyright 2026 Yao Xu, and openai/math.
-- Apache License, Version 2.0. See LICENSE and the notices in P1083.

-- DistinctDistances.TrackC.HyperplaneFactor
noncomputable section
open Filter
open scoped Topology BigOperators
namespace DistinctDistances.TrackC
abbrev OtherCoordinates (i : Fin 3) := {j : Fin 3 // j ≠ i}
noncomputable def coordinatePolynomialEquiv (i : Fin 3) :
    Poly 3 ≃ₐ[ℝ] Polynomial (MvPolynomial (OtherCoordinates i) ℝ) :=
  (MvPolynomial.renameEquiv ℝ (Equiv.optionSubtypeNe i).symm).trans
    (MvPolynomial.optionEquivLeft ℝ (OtherCoordinates i))
noncomputable def coordinateGraphPoint (i : Fin 3) (s : OtherCoordinates i → ℝ) (t : ℝ) : E 3 :=
  WithLp.toLp 2 (fun j => Option.elim ((Equiv.optionSubtypeNe i).symm j) t s)
theorem eval_coordinatePolynomialEquiv (i : Fin 3) (f : Poly 3)
    (s : OtherCoordinates i → ℝ) (t : ℝ) :
    (coordinatePolynomialEquiv i f).eval₂ (MvPolynomial.eval s) t =
      evalR f (coordinateGraphPoint i s t) := by
  have h := (MvPolynomial.optionEquivLeft_elim_eval ℝ (OtherCoordinates i) s t
    (MvPolynomial.rename (Equiv.optionSubtypeNe i).symm f)).symm
  simpa [coordinatePolynomialEquiv, MvPolynomial.renameEquiv_apply,
    MvPolynomial.eval_rename, coordinateGraphPoint, evalR,
    Polynomial.eval_map, Function.comp_def] using h
@[simp] theorem coordinatePolynomialEquiv_X_self (i : Fin 3) :
    coordinatePolynomialEquiv i (MvPolynomial.X i) = Polynomial.X := by
  simp [coordinatePolynomialEquiv, MvPolynomial.renameEquiv_apply,
    Equiv.optionSubtypeNe_symm_self]
@[simp] theorem coordinatePolynomialEquiv_X_other (i : Fin 3) (j : OtherCoordinates i) :
    coordinatePolynomialEquiv i (MvPolynomial.X j.val) = Polynomial.C (MvPolynomial.X j) := by
  simp [coordinatePolynomialEquiv, MvPolynomial.renameEquiv_apply,
    Equiv.optionSubtypeNe_symm_of_ne j.property]
@[simp] theorem coordinatePolynomialEquiv_C (i : Fin 3) (c : ℝ) :
    coordinatePolynomialEquiv i (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) := by
  simp [coordinatePolynomialEquiv, MvPolynomial.renameEquiv_apply]
@[simp] theorem coordinatePolynomialEquiv_symm_X (i : Fin 3) :
    (coordinatePolynomialEquiv i).symm Polynomial.X = MvPolynomial.X i := by
  apply (coordinatePolynomialEquiv i).injective
  simp
@[simp] theorem coordinatePolynomialEquiv_symm_C_C (i : Fin 3) (c : ℝ) :
    (coordinatePolynomialEquiv i).symm (Polynomial.C (MvPolynomial.C c)) = MvPolynomial.C c := by
  apply (coordinatePolynomialEquiv i).injective
  simp
@[simp] theorem coordinatePolynomialEquiv_symm_C_X (i : Fin 3) (j : OtherCoordinates i) :
    (coordinatePolynomialEquiv i).symm (Polynomial.C (MvPolynomial.X j)) = MvPolynomial.X j.val := by
  apply (coordinatePolynomialEquiv i).injective
  simp
@[simp] theorem coordinateGraphPoint_self (i : Fin 3) (s : OtherCoordinates i → ℝ) (t : ℝ) :
    coordinateGraphPoint i s t i = t := by
  simp [coordinateGraphPoint, Equiv.optionSubtypeNe_symm_self]
@[simp] theorem coordinateGraphPoint_other (i : Fin 3) (s : OtherCoordinates i → ℝ) (t : ℝ)
    (j : OtherCoordinates i) : coordinateGraphPoint i s t j.val = s j := by
  simp [coordinateGraphPoint, Equiv.optionSubtypeNe_symm_of_ne j.property, j.property]
private theorem coordinate_graph_factor (i : Fin 3)
    (q : MvPolynomial (OtherCoordinates i) ℝ) (f : Poly 3)
    (hf : ∀ s : OtherCoordinates i → ℝ,
      evalR f (coordinateGraphPoint i s (MvPolynomial.eval s q)) = 0) :
    (coordinatePolynomialEquiv i).symm (Polynomial.X - Polynomial.C q) ∣ f := by
  have hp : (coordinatePolynomialEquiv i f).eval q = 0 := by
    apply MvPolynomial.funext
    intro s
    rw [map_zero, ← Polynomial.eval₂_at_apply,
      eval_coordinatePolynomialEquiv]
    exact hf s
  have hd : Polynomial.X - Polynomial.C q ∣ coordinatePolynomialEquiv i f :=
    Polynomial.dvd_iff_isRoot.mpr hp
  obtain ⟨g, hg⟩ := hd
  refine ⟨(coordinatePolynomialEquiv i).symm g, ?_⟩
  apply (coordinatePolynomialEquiv i).injective
  rw [map_mul, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
  exact hg
noncomputable def affineGraphPolynomial (i : Fin 3) (g : Fin 3 → ℝ) (a : ℝ) :
    MvPolynomial (OtherCoordinates i) ℝ :=
  MvPolynomial.C (a / g i) - ∑ j : OtherCoordinates i,
    MvPolynomial.C (g j.val / g i) * MvPolynomial.X j
noncomputable def affineGraphFactor (i : Fin 3) (g : Fin 3 → ℝ) (a : ℝ) : Poly 3 :=
  (coordinatePolynomialEquiv i).symm (Polynomial.X - Polynomial.C (affineGraphPolynomial i g a))
theorem affineGraphFactor_expansion (i : Fin 3) (g : Fin 3 → ℝ) (a : ℝ) :
    affineGraphFactor i g a = MvPolynomial.X i -
      (MvPolynomial.C (a / g i) - ∑ j : OtherCoordinates i,
        MvPolynomial.C (g j.val / g i) * MvPolynomial.X j.val) := by
  simp [affineGraphFactor, affineGraphPolynomial]
theorem affineGraphFactor_totalDegree (i : Fin 3) (g : Fin 3 → ℝ) (a : ℝ) :
    (affineGraphFactor i g a).totalDegree = 1 := by
  classical
  rw [affineGraphFactor_expansion]
  have hsum : (∑ j : OtherCoordinates i,
      MvPolynomial.C (g j.val / g i) * MvPolynomial.X j.val : Poly 3).totalDegree ≤ 1 := by
    apply MvPolynomial.totalDegree_finsetSum_le
    intro j hj
    exact (MvPolynomial.totalDegree_mul _ _).trans (by simp only
      [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]; norm_num)
  have hle : (MvPolynomial.X i - (MvPolynomial.C (a / g i) -
      ∑ j : OtherCoordinates i, MvPolynomial.C (g j.val / g i) * MvPolynomial.X j.val) : Poly 3).totalDegree ≤ 1 := by
    exact (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) <|
      (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) hsum))
  have hderiv : MvPolynomial.pderiv i (MvPolynomial.X i - (MvPolynomial.C (a / g i) -
      ∑ j : OtherCoordinates i, MvPolynomial.C (g j.val / g i) * MvPolynomial.X j.val) : Poly 3) = 1 := by
    have hz : MvPolynomial.pderiv i (∑ j : OtherCoordinates i,
        MvPolynomial.C (g j.val / g i) * MvPolynomial.X j.val : Poly 3) = 0 := by
      rw [map_sum]
      apply Finset.sum_eq_zero
      intro j hj
      simp [MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_X_of_ne j.property]
    simp [hz]
  by_contra hne
  have hdegreezero : (MvPolynomial.X i - (MvPolynomial.C (a / g i) -
      ∑ j : OtherCoordinates i, MvPolynomial.C (g j.val / g i) * MvPolynomial.X j.val) : Poly 3).totalDegree = 0 := by omega
  rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdegreezero] at hderiv
  simpa using hderiv
theorem coordinateGraphPoint_sum (i : Fin 3) (g : Fin 3 → ℝ)
    (s : OtherCoordinates i → ℝ) (t : ℝ) :
    (∑ j : Fin 3, g j * coordinateGraphPoint i s t j) =
      g i * t + ∑ j : OtherCoordinates i, g j.val * s j := by
  classical
  calc
    _ = ∑ o : Option (OtherCoordinates i),
        g ((Equiv.optionSubtypeNe i) o) * coordinateGraphPoint i s t ((Equiv.optionSubtypeNe i) o) :=
      (Equiv.sum_comp (Equiv.optionSubtypeNe i) _).symm
    _ = _ := by simp
theorem affineGraphPolynomial_plane (i : Fin 3) (g : Fin 3 → ℝ) (a : ℝ) (hi : g i ≠ 0)
    (s : OtherCoordinates i → ℝ) :
    (∑ j : Fin 3, g j * coordinateGraphPoint i s (MvPolynomial.eval s (affineGraphPolynomial i g a)) j) = a := by
  classical
  rw [coordinateGraphPoint_sum]
  have hq : MvPolynomial.eval s (affineGraphPolynomial i g a) =
      a / g i - ∑ j : OtherCoordinates i, (g j.val / g i) * s j := by
    simp [affineGraphPolynomial]
  rw [hq, mul_sub, Finset.mul_sum]
  have hterm (j : OtherCoordinates i) : g i * ((g j.val / g i) * s j) = g j.val * s j := by
    field_simp
  have hconstant : g i * (a / g i) = a := by field_simp
  simp_rw [hterm]
  rw [hconstant]
  ring
theorem coordinateGraphPoint_reassemble (i : Fin 3) (y : E 3) :
    coordinateGraphPoint i (fun j => y j.val) (y i) = y := by
  ext j
  by_cases hj : j = i
  · subst j
    simp
  · exact coordinateGraphPoint_other i (fun k => y k.val) (y i) ⟨j, hj⟩
theorem affineGraphFactor_eval_zero (i : Fin 3) (g : Fin 3 → ℝ) (a : ℝ) (hi : g i ≠ 0)
    (y : E 3) (hy : (∑ j : Fin 3, g j * y j) = a) :
    evalR (affineGraphFactor i g a) y = 0 := by
  let s : OtherCoordinates i → ℝ := fun j => y j.val
  have hsum := coordinateGraphPoint_sum i g s (y i)
  rw [coordinateGraphPoint_reassemble] at hsum
  have hactual : g i * y i + ∑ j : OtherCoordinates i, g j.val * s j = a :=
    hsum.symm.trans hy
  have hgraph := affineGraphPolynomial_plane i g a hi s
  rw [coordinateGraphPoint_sum] at hgraph
  have hm : g i * (MvPolynomial.eval s (affineGraphPolynomial i g a) - y i) = 0 := by
    nlinarith
  have hval : MvPolynomial.eval s (affineGraphPolynomial i g a) = y i :=
    sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left hi)
  have he := eval_coordinatePolynomialEquiv i (affineGraphFactor i g a) s (y i)
  rw [coordinateGraphPoint_reassemble] at he
  have hz : (coordinatePolynomialEquiv i (affineGraphFactor i g a)).eval₂ (MvPolynomial.eval s) (y i) = 0 := by
    simp [affineGraphFactor, hval]
  exact he.symm.trans hz
theorem flat_surface_linear_factor_through_point (f : Poly 3) (x : E 3) (hx : regularPoint f x)
    (hflat : ∀ᶠ y in 𝓝 x, regularPoint f y → flatPoint f y) :
    ∃ l : Poly 3, l.totalDegree = 1 ∧ l ∣ f ∧ evalR l x = 0 := by
  classical
  obtain ⟨i, hi⟩ := hx.2
  let g := gradient f x
  let a := ∑ j : Fin 3, g j * x j
  have hv (y : E 3) (hy : (∑ j : Fin 3, g j * y j) = a) : evalR f y = 0 := by
    have hT : polynomialDifferential f x (y-x) = 0 := by
      simpa [polynomialDifferential_apply, gradient, mul_sub, Finset.sum_sub_distrib, g, a] using
        sub_eq_zero.mpr hy
    let v : (polynomialDifferential f x).ker := ⟨y-x, hT⟩
    have h := flat_surface_on_tangent_plane f x hx hflat v
    simpa [v] using h
  refine ⟨affineGraphFactor i g a, affineGraphFactor_totalDegree i g a, ?_, ?_⟩
  · apply coordinate_graph_factor
    intro s
    exact hv _ (affineGraphPolynomial_plane i g a hi s)
  · exact affineGraphFactor_eval_zero i g a hi x rfl
end DistinctDistances.TrackC
end

-- DistinctDistances.TrackC.FlatFactorObstruction
noncomputable section
open scoped Topology
namespace DistinctDistances.TrackC
theorem real_linear_polynomial_irreducible (l : Poly 3) (hl : l.totalDegree = 1) : Irreducible l := by
  apply MvPolynomial.irreducible_of_totalDegree_eq_one hl
  intro a ha
  apply isUnit_iff_ne_zero.mpr
  intro hzero
  subst a
  have hz : l = 0 := by
    apply MvPolynomial.ext
    intro m
    simpa using ha m
  rw [hz, MvPolynomial.totalDegree_zero] at hl
  omega
theorem irreducible_degree_one_of_linear_dvd (f l : Poly 3) (hf : Irreducible f)
    (hl : l.totalDegree = 1) (hdiv : l ∣ f) : f.totalDegree = 1 := by
  obtain ⟨h, hfh⟩ := hdiv
  have hlu : ¬ IsUnit l := by
    intro hu
    have hz := (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp hu).2
    omega
  have hhu : IsUnit h := (hf.isUnit_or_isUnit hfh).resolve_left hlu
  have hl0 : l ≠ 0 := by
    intro hz
    rw [hz, MvPolynomial.totalDegree_zero] at hl
    omega
  have hh0 : h ≠ 0 := by
    intro hz
    apply hf.ne_zero
    rw [hfh, hz, mul_zero]
  rw [hfh, MvPolynomial.totalDegree_mul_of_isDomain hl0 hh0, hl,
    (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp hhu).2]
theorem regular_product_cofactor_ne_zero (g h : Poly 3) (x : E 3)
    (hx : regularPoint (g*h) x) (hg : evalR g x = 0) : evalR h x ≠ 0 := by
  intro hh
  obtain ⟨i, hi⟩ := hx.2
  apply hi
  change MvPolynomial.eval x (MvPolynomial.pderiv i (g*h)) = 0
  change MvPolynomial.eval x g = 0 at hg
  change MvPolynomial.eval x h = 0 at hh
  simp [MvPolynomial.pderiv_mul, hg, hh]
theorem nonlinear_factor_flat_test_not_divisible (f g h : Poly 3) (hfg : f = g*h)
    (hg : Irreducible g) (hdegree : 1 < g.totalDegree) (x : E 3)
    (hx : regularPoint f x) (hgx : evalR g x = 0) (T : Fin 9 → Poly 3)
    (hT : ∀ y : E 3, regularPoint f y → (flatPoint f y ↔ ∀ j, evalR (T j) y = 0)) :
    ∃ j : Fin 9, ¬ g ∣ T j := by
  classical
  by_contra! hdiv
  have hhx : evalR h x ≠ 0 :=
    regular_product_cofactor_ne_zero g h x (hfg ▸ hx) hgx
  have hhnear : ∀ᶠ y in 𝓝 x, evalR h y ≠ 0 :=
    (polynomial_contDiff 3 h 0).continuous.continuousAt.eventually_ne hhx
  have hflat : ∀ᶠ y in 𝓝 x, regularPoint f y → flatPoint f y := by
    filter_upwards [hhnear] with y hhy
    intro hy
    have hzero : evalR g y * evalR h y = 0 := by
      simpa [hfg, evalR] using hy.1
    have hgy : evalR g y = 0 := (mul_eq_zero.mp hzero).resolve_right hhy
    apply (hT y hy).mpr
    intro j
    obtain ⟨q, hq⟩ := hdiv j
    rw [hq]
    change MvPolynomial.eval y (g*q) = 0
    change MvPolynomial.eval y g = 0 at hgy
    rw [map_mul, hgy, zero_mul]
  obtain ⟨l, hl, hlf, hlx⟩ := flat_surface_linear_factor_through_point f x hx hflat
  have hlprime : Prime l := irreducible_iff_prime.mp (real_linear_polynomial_irreducible l hl)
  have hlg_or_hlh : l ∣ g ∨ l ∣ h := hlprime.dvd_mul.mp (hfg ▸ hlf)
  rcases hlg_or_hlh with hlg | hlh
  · have hglinear := irreducible_degree_one_of_linear_dvd g l hg hl hlg
    omega
  · obtain ⟨q, hq⟩ := hlh
    apply hhx
    rw [hq]
    change MvPolynomial.eval x (l*q) = 0
    change MvPolynomial.eval x l = 0 at hlx
    rw [map_mul, hlx, zero_mul]
end DistinctDistances.TrackC
end

-- DistinctDistances.TrackC.LinePolynomial
noncomputable section
open scoped BigOperators
namespace DistinctDistances.TrackC
noncomputable def linePolynomial (d : ℕ) (f : Poly d) (x v : E d) : Polynomial ℝ :=
  MvPolynomial.eval₂Hom Polynomial.C
    (fun i => Polynomial.C (x i) + Polynomial.C (v i) * Polynomial.X) f
theorem linePolynomial_eval (d : ℕ) (f : Poly d) (x v : E d) (t : ℝ) :
    (linePolynomial d f x v).eval t = evalR f (x + t • v) := by
  let χ : Fin d → Polynomial ℝ := fun i => Polynomial.C (x i) + Polynomial.C (v i) * Polynomial.X
  have h : (Polynomial.evalRingHom t).comp (MvPolynomial.eval₂Hom Polynomial.C χ) =
      MvPolynomial.eval (x + t • v) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp
    · intro i
      simp [χ]
      ring
  exact congrArg (fun H : Poly d →+* ℝ => H f) h
theorem linePolynomial_natDegree_le (d : ℕ) (f : Poly d) (x v : E d) :
    (linePolynomial d f x v).natDegree ≤ f.totalDegree := by
  classical
  let χ : Fin d → Polynomial ℝ := fun i => Polynomial.C (x i) + Polynomial.C (v i) * Polynomial.X
  have hχ (i : Fin d) : (χ i).natDegree ≤ 1 := by
    exact (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) <|
      (Polynomial.natDegree_mul_le).trans (by simp))
  change (MvPolynomial.eval₂Hom Polynomial.C χ f).natDegree ≤ f.totalDegree
  conv_lhs => rw [MvPolynomial.as_sum f]
  rw [map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial]
  calc
    (Polynomial.C (f.coeff m) * m.prod (fun i n => χ i ^ n)).natDegree ≤
        (Polynomial.C (f.coeff m)).natDegree + (m.prod (fun i n => χ i ^ n)).natDegree :=
      Polynomial.natDegree_mul_le
    _ ≤ ∑ i ∈ m.support, m i := by
      simp only [Polynomial.natDegree_C, zero_add, Finsupp.prod]
      exact (Polynomial.natDegree_prod_le _ _).trans (Finset.sum_le_sum
        (fun i hi => by simpa using Polynomial.natDegree_pow_le_of_le (m i) (hχ i)))
    _ ≤ f.totalDegree := MvPolynomial.le_totalDegree hm
end DistinctDistances.TrackC
end

-- DistinctDistances.TrackC.LineParameter
noncomputable section
namespace DistinctDistances.TrackC
theorem affine_line_parameter (d : ℕ) (l : Line d) :
    ∃ x v : E d, v ≠ 0 ∧ Set.range (fun t : ℝ => x + t • v) = (l.1 : Set (E d)) ∧
      Function.Injective (fun t : ℝ => x + t • v) := by
  classical
  obtain ⟨x, hx⟩ := l.2.1
  obtain ⟨v, hv, hspan⟩ := finrank_eq_one_iff'.mp l.2.2
  have hv0 : (v : E d) ≠ 0 := by
    intro h
    apply hv
    exact Subtype.ext h
  refine ⟨x, v, hv0, ?_, ?_⟩
  · ext y
    constructor
    · rintro ⟨t, rfl⟩
      change x + t • (v : E d) ∈ l.1
      apply (l.1.vsub_right_mem_direction_iff_mem hx (x + t • (v : E d))).mp
      change (x + t • (v : E d)) - x ∈ l.1.direction
      simpa only [add_sub_cancel_left] using l.1.direction.smul_mem t v.property
    · intro hy
      let w : l.1.direction := ⟨y-x, l.1.vsub_mem_direction hy hx⟩
      obtain ⟨t, ht⟩ := hspan w
      refine ⟨t, ?_⟩
      have h := congrArg (fun q : l.1.direction => (q : E d)) ht
      change t • (v : E d) = y-x at h
      change x + t • (v : E d) = y
      rw [h]
      simp
  · intro a b hab
    have h : a • (v : E d) = b • (v : E d) := add_left_cancel hab
    exact smul_left_injective ℝ hv0 h
theorem linePolynomial_ne_zero_of_range (d : ℕ) (f : Poly d) (l : Line d) (x v : E d)
    (hrange : Set.range (fun t : ℝ => x+t • v) = (l.1 : Set (E d)))
    (hn : ¬ onPolynomial f l) : linePolynomial d f x v ≠ 0 := by
  intro hp
  apply hn
  intro y hy
  have hyrange : y ∈ Set.range (fun t : ℝ => x+t • v) := hrange.symm ▸ hy
  obtain ⟨t, rfl⟩ := hyrange
  have h := linePolynomial_eval d f x v t
  rw [hp] at h
  simpa using h.symm
end DistinctDistances.TrackC
end

-- DistinctDistances.TrackC.LineAlgebra
noncomputable section
open scoped BigOperators
open Classical
noncomputable section
namespace DistinctDistances.TrackC
variable [NormalizationMonoid (Poly 3)]
def lineRestrictionMap (x v : E 3) : Poly 3 →+* Polynomial ℝ :=
  MvPolynomial.eval₂Hom Polynomial.C
    (fun i => Polynomial.C (x i) + Polynomial.C (v i) * Polynomial.X)
theorem onPolynomial_iff_restriction_zero (f : Poly 3) (l : Line 3) (x v : E 3)
    (hrange : Set.range (fun t : ℝ => x+t • v) = (l.1 : Set (E 3))) :
    onPolynomial f l ↔ lineRestrictionMap x v f = 0 := by
  constructor
  · intro hf
    apply Polynomial.funext
    intro t
    change (linePolynomial 3 f x v).eval t = (0 : Polynomial ℝ).eval t
    rw [linePolynomial_eval]
    have ht : x+t • v ∈ (l.1 : Set (E 3)) := by
      rw [← hrange]
      exact Set.mem_range_self t
    simpa using hf _ ht
  · intro hf y hy
    obtain ⟨t,rfl⟩ := (hrange.symm ▸ hy : y ∈ Set.range (fun t : ℝ => x+t • v))
    rw [← linePolynomial_eval]
    change Polynomial.eval t (lineRestrictionMap x v f) = 0
    rw [hf]
    simp
theorem line_supported_by_factor (f : Poly 3) (hf : f ≠ 0) (l : Line 3)
    (hl : onPolynomial f l) :
    ∃ g ∈ UniqueFactorizationMonoid.normalizedFactors f, onPolynomial g l := by
  obtain ⟨x,v,hv,hrange,hinj⟩ := affine_line_parameter 3 l
  let I := RingHom.ker (lineRestrictionMap x v)
  have hI : I.IsPrime := RingHom.ker_isPrime _
  have hfI : f ∈ I := (onPolynomial_iff_restriction_zero f l x v hrange).mp hl
  have hprod : (UniqueFactorizationMonoid.normalizedFactors f).prod ∈ I := by
    obtain ⟨u,hu⟩ := UniqueFactorizationMonoid.prod_normalizedFactors hf
    rwa [← hu, Ideal.mul_unit_mem_iff_mem I u.isUnit] at hfI
  obtain ⟨g,hg,hgI⟩ := (hI.multiset_prod_mem_iff_exists_mem _).mp hprod
  exact ⟨g,hg,(onPolynomial_iff_restriction_zero g l x v hrange).mpr hgI⟩
theorem flatLine_regular_point (f : Poly 3) (l : Line 3) (hl : flatLine f l) :
    ∃ x ∈ l.1, regularPoint f x := by
  by_contra! h
  apply hl.2.1
  intro x hx
  refine ⟨hl.1 x hx, ?_⟩
  intro i
  by_contra hi
  exact h x hx ⟨hl.1 x hx,i,hi⟩
theorem flatLine_on_tests (f : Poly 3) (l : Line 3) (hl : flatLine f l)
    (T : Fin 9 → Poly 3)
    (hT : ∀ x, regularPoint f x → (flatPoint f x ↔ ∀ j, evalR (T j) x = 0)) :
    ∀ j, onPolynomial (T j) l := by
  obtain ⟨z,hzl,hz⟩ := flatLine_regular_point f l hl
  obtain ⟨i,hi⟩ := hz.2
  obtain ⟨x,v,hv,hrange,hinj⟩ := affine_line_parameter 3 l
  have hd : lineRestrictionMap x v (MvPolynomial.pderiv i f) ≠ 0 := by
    intro hd
    have hline := (onPolynomial_iff_restriction_zero _ l x v hrange).mpr hd
    exact hi (hline z hzl)
  intro j
  have hprod : onPolynomial (MvPolynomial.pderiv i f * T j) l := by
    intro y hy
    by_cases hreg : regularPoint f y
    · have htest := (hT y hreg).mp (hl.2.2 y hy hreg) j
      change MvPolynomial.eval y (T j) = 0 at htest
      simp only [evalR, map_mul]
      rw [htest, mul_zero]
    · have hderiv : gradient f y i = 0 := by
        by_contra hi
        exact hreg ⟨hl.1 y hy,i,hi⟩
      change MvPolynomial.eval y (MvPolynomial.pderiv i f) = 0 at hderiv
      simp only [evalR, map_mul]
      rw [hderiv, zero_mul]
  have hp := (onPolynomial_iff_restriction_zero _ l x v hrange).mp hprod
  rw [map_mul] at hp
  exact (onPolynomial_iff_restriction_zero _ l x v hrange).mpr
    ((mul_eq_zero.mp hp).resolve_left hd)
theorem real_totalDegree_associated (f g : Poly 3) (h : Associated f g) :
    f.totalDegree = g.totalDegree := by
  by_cases hf : f = 0
  · have hg : g = 0 := h.eq_zero_iff.mp hf
    simp [hf,hg]
  · obtain ⟨u,hu⟩ := h
    have hdeg : (u : Poly 3).totalDegree = 0 :=
      (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp u.isUnit).2
    rw [← hu, MvPolynomial.totalDegree_mul_of_isDomain hf u.ne_zero, hdeg, add_zero]
theorem real_totalDegree_multiset_prod (s : Multiset (Poly 3)) (hs : ∀ p ∈ s, p ≠ 0) :
    s.prod.totalDegree = (s.map MvPolynomial.totalDegree).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons p s ih =>
    have hp : p ≠ 0 := hs p (by simp)
    have hs' : ∀ q ∈ s, q ≠ 0 := fun q hq => hs q (by simp [hq])
    have hprod : s.prod ≠ 0 := Multiset.prod_ne_zero (fun hz => hs' 0 hz rfl)
    rw [Multiset.prod_cons, MvPolynomial.totalDegree_mul_of_isDomain hp hprod,
      ih hs']
    simp
theorem squarefree_factor_degree_sum (f : Poly 3) (hf : f ≠ 0) (hsq : Squarefree f) :
    ∑ g ∈ (UniqueFactorizationMonoid.normalizedFactors f).toFinset, g.totalDegree = f.totalDegree := by
  let s := UniqueFactorizationMonoid.normalizedFactors f
  have hn : s.Nodup := (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hf).mp hsq
  have hs : ∀ p ∈ s, p ≠ 0 := fun p hp => (UniqueFactorizationMonoid.prime_of_normalized_factor p hp).ne_zero
  have heq := real_totalDegree_multiset_prod s hs
  have hass := real_totalDegree_associated s.prod f (UniqueFactorizationMonoid.prod_normalizedFactors hf)
  change (s.toFinset.val.map MvPolynomial.totalDegree).sum = f.totalDegree
  change (s.dedup.map MvPolynomial.totalDegree).sum = f.totalDegree
  rw [Multiset.dedup_eq_self.mpr hn, ← heq, hass]
end DistinctDistances.TrackC
end
end

-- DistinctDistances.TrackC.FlatLineCount
noncomputable section
open scoped BigOperators
open Classical
noncomputable section
namespace DistinctDistances.TrackC
variable [NormalizationMonoid (Poly 3)]
theorem flat_line_bound_of_bezout (f : Poly 3) (hf : f ≠ 0) (hsq : Squarefree f)
    (T : Fin 9 → Poly 3) (hdegree : ∀ j, (T j).totalDegree ≤ 3*f.totalDegree)
    (hT : ∀ x, regularPoint f x → (flatPoint f x ↔ ∀ j, evalR (T j) x = 0))
    (hBezout : ∀ a b : Poly 3, a ≠ 0 → b ≠ 0 → IsRelPrime a b →
      FiniteCardBound {l : Line 3 | onPolynomial a l ∧ onPolynomial b l}
        ((a.totalDegree : ℝ)*b.totalDegree)) :
    FiniteCardBound {l : Line 3 | flatLine f l ∧ ¬ inPlaneComponent f l}
      (3*(f.totalDegree:ℝ)^2) := by
  let F := (UniqueFactorizationMonoid.normalizedFactors f).toFinset.filter
    (fun g => ∃ l : Line 3, flatLine f l ∧ ¬ inPlaneComponent f l ∧ onPolynomial g l)
  have hfactor : ∀ g ∈ F, g ∈ UniqueFactorizationMonoid.normalizedFactors f := by
    intro g hg
    exact Multiset.mem_toFinset.mp (Finset.mem_filter.mp hg).1
  have htest : ∀ g ∈ F, ∃ j : Fin 9, ¬ g ∣ T j := by
    intro g hg
    have hgp := UniqueFactorizationMonoid.prime_of_normalized_factor g (hfactor g hg)
    have hgf := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors (hfactor g hg)
    obtain ⟨l,hl,hplane,hgl⟩ := (Finset.mem_filter.mp hg).2
    have hdeg0 : g.totalDegree ≠ 0 := by
      intro hz
      have heq := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hz
      have hcoeff : g.coeff 0 ≠ 0 := by
        intro hc
        apply hgp.ne_zero
        rw [heq,hc]
        simp
      apply hgp.not_isUnit
      exact MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mpr ⟨isUnit_iff_ne_zero.mpr hcoeff,hz⟩
    have hdeg1 : g.totalDegree ≠ 1 := by
      intro hg1
      exact hplane ⟨g,hg1,hgf,hgl⟩
    obtain ⟨x,hxl,hx⟩ := flatLine_regular_point f l hl
    obtain ⟨h,hfg⟩ := hgf
    exact nonlinear_factor_flat_test_not_divisible f g h hfg hgp.irreducible (by omega)
      x hx (hgl x hxl) T hT
  let J : Poly 3 → Fin 9 := fun g => if hg : g ∈ F then (htest g hg).choose else 0
  have hJ : ∀ g ∈ F, ¬ g ∣ T (J g) := by
    intro g hg
    simpa [J,hg] using (htest g hg).choose_spec
  let A : Poly 3 → Set (Line 3) := fun g => {l | onPolynomial g l ∧ onPolynomial (T (J g)) l}
  have hcount : ∀ g ∈ F, FiniteCardBound (A g) (3*(f.totalDegree:ℝ)*g.totalDegree) := by
    intro g hg
    have hgp := UniqueFactorizationMonoid.prime_of_normalized_factor g (hfactor g hg)
    have ht : T (J g) ≠ 0 := by intro hz; exact hJ g hg (hz ▸ dvd_zero g)
    have hc := hBezout g (T (J g)) hgp.ne_zero ht (hgp.irreducible.isRelPrime_iff_not_dvd.mpr (hJ g hg))
    refine ⟨hc.1, hc.2.trans ?_⟩
    have hd : ((T (J g)).totalDegree : ℝ) ≤ 3*(f.totalDegree:ℝ) := by exact_mod_cast hdegree (J g)
    nlinarith [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg g.totalDegree)]
  have hsub : {l : Line 3 | flatLine f l ∧ ¬ inPlaneComponent f l} ⊆ ⋃ g ∈ F, A g := by
    intro l hl
    obtain ⟨g,hg,hgl⟩ := line_supported_by_factor f hf l hl.1.1
    have hgF : g ∈ F := Finset.mem_filter.mpr
      ⟨Multiset.mem_toFinset.mpr hg,l,hl.1,hl.2,hgl⟩
    exact Set.mem_iUnion.mpr ⟨g,Set.mem_iUnion.mpr
      ⟨hgF,hgl,flatLine_on_tests f l hl.1 T hT (J g)⟩⟩
  have hfinite : (⋃ g ∈ F, A g).Finite :=
    F.finite_toSet.biUnion (fun g hg => (hcount g hg).1)
  refine ⟨hfinite.subset hsub, ?_⟩
  have hsumdegree : ∑ g ∈ F, g.totalDegree ≤ f.totalDegree := by
    calc
      _ ≤ ∑ g ∈ (UniqueFactorizationMonoid.normalizedFactors f).toFinset, g.totalDegree :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = _ := squarefree_factor_degree_sum f hf hsq
  have hsumdegreeR : (∑ g ∈ F, (g.totalDegree:ℝ)) ≤ f.totalDegree := by exact_mod_cast hsumdegree
  calc
    _ ≤ ((⋃ g ∈ F, A g).ncard : ℝ) := by exact_mod_cast Set.ncard_le_ncard hsub hfinite
    _ ≤ ∑ g ∈ F, ((A g).ncard : ℝ) := by exact_mod_cast F.set_ncard_biUnion_le A
    _ ≤ ∑ g ∈ F, 3*(f.totalDegree:ℝ)*g.totalDegree :=
      Finset.sum_le_sum (fun g hg => (hcount g hg).2)
    _ = 3*(f.totalDegree:ℝ)*(∑ g ∈ F, (g.totalDegree:ℝ)) := by simp only [Finset.mul_sum]
    _ ≤ 3*(f.totalDegree:ℝ)^2 := by
      calc
        _ ≤ 3*(f.totalDegree:ℝ)*(f.totalDegree:ℝ) :=
          mul_le_mul_of_nonneg_left hsumdegreeR (by positivity)
        _ = _ := by ring
end DistinctDistances.TrackC
end
end

-- DistinctDistances.TrackC.SoftSign
noncomputable section
open Filter
open scoped Topology
namespace DistinctDistances.TrackC
noncomputable def softSign (t : ℝ) : ℝ := t / (1 + |t|)
@[simp] theorem softSign_neg (t : ℝ) : softSign (-t) = -softSign t := by
  simp [softSign, neg_div]
theorem softSign_continuous : Continuous softSign := by
  change Continuous (fun t : ℝ => t / (1 + |t|))
  apply continuous_id.div (continuous_const.add continuous_abs)
  intro t
  change 1 + |t| ≠ 0
  exact ne_of_gt (by linarith [abs_nonneg t])
theorem softSign_le_one (t : ℝ) : softSign t ≤ 1 := by
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 1 + |t|)).mpr
  linarith [le_abs_self t]
theorem neg_one_le_softSign (t : ℝ) : -1 ≤ softSign t := by
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < 1 + |t|)).mpr
  linarith [neg_abs_le t]
theorem softSign_pos_formula (t : ℝ) (ht : 0 ≤ t) :
    softSign t = 1 - (1 + t)⁻¹ := by
  rw [softSign, abs_of_nonneg ht]
  field_simp
  ring
theorem tendsto_softSign_atTop : Tendsto softSign atTop (𝓝 (1 : ℝ)) := by
  have hAdd : Tendsto (fun t : ℝ => 1 + t) atTop atTop :=
    tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id
  have hInv : Tendsto (fun t : ℝ => (1 + t)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp hAdd
  have h : Tendsto (fun t : ℝ => 1 - (1 + t)⁻¹) atTop (𝓝 (1 : ℝ)) := by
    simpa using (tendsto_const_nhds.sub hInv)
  apply h.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact (softSign_pos_formula t ht).symm
end DistinctDistances.TrackC
end

-- DistinctDistances.TrackC.BisectionCount
noncomputable section
open Filter
open scoped Topology BigOperators
namespace DistinctDistances.TrackC
theorem bisection_subset_half (d : ℕ) (S P : Finset (E d)) (hPS : P ⊆ S)
    (w : ℕ → E d → ℝ) (hbal : ∀ n, ∑ x ∈ S, w n x = 0)
    (hbound : ∀ n, ∀ x ∈ S, -1 ≤ w n x)
    (hlim : ∀ x ∈ P, Tendsto (fun n => w n x) atTop (𝓝 (1 : ℝ))) :
    (P.card : ℝ) ≤ (S.card : ℝ) / 2 := by
  classical
  by_contra hlarge
  have htwice : S.card + 1 ≤ 2 * P.card := by
    have hreal : (S.card : ℝ) < 2 * (P.card : ℝ) := by linarith
    have hnat : S.card < 2 * P.card := by exact_mod_cast hreal
    omega
  let ε : ℝ := 1 / ((S.card : ℝ) + 1)
  have hden : (0 : ℝ) < (S.card : ℝ) + 1 := by positivity
  have hε : 0 < ε := div_pos zero_lt_one hden
  have hall : ∀ᶠ n in atTop, ∀ x ∈ P, 1 - ε ≤ w n x := by
    apply (eventually_all_finset P).mpr
    intro x hx
    exact ((hlim x hx).eventually (le_mem_nhds (by linarith : 1 - ε < (1 : ℝ))))
  obtain ⟨n, hn⟩ := hall.exists
  let R := S \ P
  have hR : (R.card : ℝ) + (P.card : ℝ) = S.card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hPS
  have hsum : (∑ x ∈ R, w n x) + (∑ x ∈ P, w n x) = 0 := by
    rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hPS, hbal]
  have hp : (P.card : ℝ) * (1 - ε) ≤ ∑ x ∈ P, w n x := by
    calc
      _ = ∑ _x ∈ P, (1 - ε) := by simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum hn
  have hr : -(R.card : ℝ) ≤ ∑ x ∈ R, w n x := by
    calc
      _ = ∑ _x ∈ R, (-1 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun x hx => hbound n x (Finset.mem_sdiff.mp hx).1)
  have hmargin : (1 : ℝ) ≤ (P.card : ℝ) - R.card := by
    have hcast : (S.card : ℝ) + 1 ≤ 2 * (P.card : ℝ) := by exact_mod_cast htwice
    linarith
  have hcard : (P.card : ℝ) ≤ S.card := by exact_mod_cast Finset.card_le_card hPS
  have hεcard : ε * (P.card : ℝ) < 1 := by
    have hdiv : (P.card : ℝ) / ((S.card : ℝ) + 1) < 1 :=
      (div_lt_iff₀ hden).mpr (by linarith)
    simpa [ε, div_eq_mul_inv, mul_comm] using hdiv
  nlinarith
end DistinctDistances.TrackC
end

-- DistinctDistances.TrackC.PartitionSigns
noncomputable section
open scoped BigOperators
namespace DistinctDistances.TrackC
def factorSignCell {d : ℕ} (fs : List (Poly d)) (σ : Fin fs.length → Bool) : Set (E d) :=
  {x | ∀ i : Fin fs.length, if σ i then 0 < evalR (fs.get i) x else evalR (fs.get i) x < 0}
@[simp] theorem factorSignCell_nil {d : ℕ} (σ : Fin 0 → Bool) :
    factorSignCell ([] : List (Poly d)) σ = Set.univ := by
  ext x
  simp [factorSignCell]
theorem factorSignCell_cons {d : ℕ} (f : Poly d) (fs : List (Poly d))
    (σ : Fin (f::fs).length → Bool) :
    factorSignCell (f::fs) σ =
      {x | if σ 0 then 0 < evalR f x else evalR f x < 0} ∩
        factorSignCell fs (fun i => σ i.succ) := by
  ext x
  simp [factorSignCell, Fin.forall_fin_succ]
theorem factorSignCell_open {d : ℕ} (fs : List (Poly d)) (σ : Fin fs.length → Bool) :
    IsOpen (factorSignCell fs σ) := by
  have heq : factorSignCell fs σ = ⋂ i : Fin fs.length,
      {x : E d | if σ i then 0 < evalR (fs.get i) x else evalR (fs.get i) x < 0} := by
    ext x
    simp [factorSignCell]
  rw [heq]
  apply isOpen_iInter_of_finite
  intro i
  cases h : σ i
  · simpa [h] using isOpen_lt (polynomial_contDiff d (fs.get i) 0).continuous continuous_const
  · simpa [h] using isOpen_lt continuous_const (polynomial_contDiff d (fs.get i) 0).continuous
theorem factorSignCell_disjoint {d : ℕ} (fs : List (Poly d))
    (σ τ : Fin fs.length → Bool) (hστ : σ ≠ τ) :
    Disjoint (factorSignCell fs σ) (factorSignCell fs τ) := by
  apply Set.disjoint_left.mpr
  intro x hx hxt
  apply hστ
  funext i
  have hp := hx i
  have hq := hxt i
  cases hσ : σ i <;> cases hτ : τ i
  · rfl
  · simp [hσ, hτ] at hp hq
    linarith
  · simp [hσ, hτ] at hp hq
    linarith
  · rfl
theorem eval_product_ne_zero_iff {d : ℕ} (fs : List (Poly d)) (x : E d) :
    evalR fs.prod x ≠ 0 ↔ ∀ i : Fin fs.length, evalR (fs.get i) x ≠ 0 := by
  induction fs with
  | nil => simp [evalR]
  | cons f fs ih =>
    have he : evalR (f::fs).prod x = evalR f x * evalR fs.prod x := by simp [evalR]
    rw [he, mul_ne_zero_iff, ih]
    simp [Fin.forall_fin_succ]
noncomputable def factorSignCells {d : ℕ} (fs : List (Poly d)) : Finset (Set (E d)) :=
  Finset.univ.image (factorSignCell fs)
theorem factorSignCells_card {d : ℕ} (fs : List (Poly d)) :
    (factorSignCells fs).card ≤ 2^fs.length := by
  exact (Finset.card_image_le).trans (by simp)
theorem factorSignCells_cover {d : ℕ} (fs : List (Poly d)) :
    (⋃ R ∈ factorSignCells fs, R) = (zeroSet fs.prod)ᶜ := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨R, hR, hxR⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hR
    change evalR fs.prod x ≠ 0
    apply (eval_product_ne_zero_iff fs x).mpr
    intro i
    have h := hxR i
    cases hσi : σ i
    · exact ne_of_lt (by simpa [hσi] using h)
    · exact ne_of_gt (by simpa [hσi] using h)
  · intro hx
    have hn := (eval_product_ne_zero_iff fs x).mp hx
    let σ : Fin fs.length → Bool := fun i => decide (0 < evalR (fs.get i) x)
    apply Set.mem_iUnion₂.mpr
    refine ⟨factorSignCell fs σ, Finset.mem_image.mpr ⟨σ, Finset.mem_univ σ, rfl⟩, ?_⟩
    intro i
    dsimp [σ]
    split_ifs with hp
    · exact of_decide_eq_true hp
    · exact lt_of_le_of_ne (le_of_not_gt (by simpa using hp)) (hn i)
end DistinctDistances.TrackC
end

-- DistinctDistances.TrackC.PartitionSeries
noncomputable section
open scoped BigOperators
namespace DistinctDistances.TrackC
theorem bisection_degree_block_sum (d q : ℕ) (hd : 1 ≤ d) :
    (∑ j ∈ Finset.range (d*q), d * 2^(j/d+1)) + 2*d^2 = 2*d^2 * 2^q := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hblock : (∑ j ∈ Finset.range d, d * 2^((d*q+j)/d+1)) = d^2 * 2^(q+1) := by
      have hterm (j : ℕ) (hj : j ∈ Finset.range d) :
          d * 2^((d*q+j)/d+1) = d * 2^(q+1) := by
        have hjd : j / d = 0 := Nat.div_eq_of_lt (Finset.mem_range.mp hj)
        rw [Nat.add_div (by omega : 0 < d), Nat.mul_div_right q (by omega : 0 < d), hjd] <;>
          simp [Nat.mod_lt j (by omega : 0 < d)]
      rw [Finset.sum_congr rfl hterm]
      simp [pow_two, Nat.mul_assoc]
    rw [Nat.mul_succ, Finset.sum_range_add, hblock, pow_succ (2 : ℕ) q]
    nlinarith [ih]
theorem bisection_degree_sum_bound (d J : ℕ) (hd : 1 ≤ d) :
    (∑ j ∈ Finset.range J, d * 2^(j/d+1)) ≤ 4*d^2 * 2^(J/d) := by
  have hJ : J ≤ d * (J/d+1) := by
    have hmod := Nat.mod_lt J (by omega : 0 < d)
    have hsum := Nat.mod_add_div J d
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hle : (∑ j ∈ Finset.range J, d * 2^(j/d+1)) ≤
      ∑ j ∈ Finset.range (d*(J/d+1)), d * 2^(j/d+1) :=
    Finset.sum_le_sum_of_subset (Finset.range_mono hJ)
  have hfull := bisection_degree_block_sum d (J/d+1) hd
  rw [pow_succ (2 : ℕ) (J/d)] at hfull
  nlinarith
end DistinctDistances.TrackC
end

-- DistinctDistances.TrackC.PartitionScale
noncomputable section
namespace DistinctDistances.TrackC
def partitionLevelCount (d r : ℕ) : ℕ := Nat.log 2 (r^d) + 1
theorem partitionLevelCount_bounds (d r : ℕ) (hd : 1 ≤ d) (hr : 1 ≤ r) :
    r^d < 2^(partitionLevelCount d r) ∧
      2^(partitionLevelCount d r) ≤ 2*r^d ∧
      2^(partitionLevelCount d r / d) ≤ 2*r := by
  have hpow0 : r^d ≠ 0 := pow_ne_zero _ (by omega)
  have hlower : r^d < 2^(partitionLevelCount d r) :=
    Nat.lt_pow_succ_log_self (by norm_num) _
  have hupper : 2^(partitionLevelCount d r) ≤ 2*r^d := by
    unfold partitionLevelCount
    rw [pow_succ]
    nlinarith [Nat.pow_log_le_self 2 hpow0]
  refine ⟨hlower, hupper, ?_⟩
  have hquot : (partitionLevelCount d r / d)*d ≤ partitionLevelCount d r :=
    Nat.div_mul_le_self _ _
  have hsmall : (2^(partitionLevelCount d r / d))^d ≤ 2^(partitionLevelCount d r) := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) hquot
  have htwo : 2 ≤ (2 : ℕ)^d := by
    have := Nat.pow_le_pow_right (by norm_num : 0 < (2 : ℕ)) hd
    simpa using this
  have hlarge : 2*r^d ≤ (2*r)^d := by
    rw [mul_pow]
    exact Nat.mul_le_mul_right _ htwo
  by_contra! hbad
  have hstrict : (2*r)^d < (2^(partitionLevelCount d r / d))^d :=
    Nat.pow_lt_pow_left hbad (by omega)
  omega
end DistinctDistances.TrackC
end

-- DistinctDistances.TrackC.SignInterval
noncomputable section
namespace DistinctDistances.TrackC
theorem factor_sign_interval_root (d : ℕ) (fs : List (Poly d)) (x v : E d)
    (a b : ℝ) (hab : a < b) (σ τ : Fin fs.length → Bool) (hστ : σ ≠ τ)
    (ha : x+a • v ∈ factorSignCell fs σ) (hb : x+b • v ∈ factorSignCell fs τ) :
    ∃ u : ℝ, a < u ∧ u < b ∧ (linePolynomial d fs.prod x v).IsRoot u := by
  classical
  obtain ⟨i, hi⟩ : ∃ i : Fin fs.length, σ i ≠ τ i := by
    by_contra! h
    exact hστ (funext h)
  let q := linePolynomial d (fs.get i) x v
  have hqa := ha i
  have hqb := hb i
  have hz (u : ℝ) (hu : q.eval u = 0) : (linePolynomial d fs.prod x v).IsRoot u := by
    have hfactor : evalR (fs.get i) (x+u • v) = 0 := by
      rw [← linePolynomial_eval]
      exact hu
    change (linePolynomial d fs.prod x v).eval u = 0
    rw [linePolynomial_eval]
    by_contra hprod
    exact ((eval_product_ne_zero_iff fs (x+u • v)).mp hprod i) hfactor
  cases hσ : σ i <;> cases hτ : τ i
  · simp [hσ, hτ] at hi
  · have hneg : q.eval a < 0 := by simpa [hσ, q, linePolynomial_eval] using hqa
    have hpos : 0 < q.eval b := by simpa [hτ, q, linePolynomial_eval] using hqb
    obtain ⟨u, hu, heval⟩ := intermediate_value_Ioo hab.le q.continuous.continuousOn ⟨hneg, hpos⟩
    exact ⟨u, hu.1, hu.2, hz u heval⟩
  · have hpos : 0 < q.eval a := by simpa [hσ, q, linePolynomial_eval] using hqa
    have hneg : q.eval b < 0 := by simpa [hτ, q, linePolynomial_eval] using hqb
    obtain ⟨u, hu, heval⟩ := intermediate_value_Ioo' hab.le q.continuous.continuousOn ⟨hneg, hpos⟩
    exact ⟨u, hu.1, hu.2, hz u heval⟩
  · simp [hσ, hτ] at hi
end DistinctDistances.TrackC
end

-- DistinctDistances.TrackC.RootIntervals
noncomputable section
namespace DistinctDistances.TrackC
theorem polynomial_root_intervals_bound (p : Polynomial ℝ) (hp : p ≠ 0) (n : ℕ)
    (t : Fin (n+1) → ℝ) (ht : StrictMono t)
    (hroot : ∀ i : Fin n, ∃ u : ℝ, t i.castSucc < u ∧ u < t i.succ ∧ p.IsRoot u) :
    n ≤ p.natDegree := by
  classical
  choose u hul hur hup using hroot
  have hu : StrictMono u := by
    intro i j hij
    calc
      u i < t i.succ := hur i
      _ ≤ t j.castSucc := ht.monotone (by change i.val+1 ≤ j.val; exact Nat.succ_le_of_lt hij)
      _ < u j := hul j
  let Z : Finset ℝ := Finset.univ.image u
  have hcard : Z.card = n := by
    rw [Finset.card_image_of_injective _ hu.injective, Finset.card_univ, Fintype.card_fin]
  have hsubset : Z.val ⊆ p.roots := by
    intro z hz
    change z ∈ Finset.univ.image u at hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    exact (Polynomial.mem_roots hp).mpr (hup i)
  rw [← hcard]
  exact Polynomial.card_le_degree_of_subset_roots hsubset
theorem polynomial_sign_sample_bound (p : Polynomial ℝ) (hp : p ≠ 0) (T : Finset ℝ)
    (hroot : ∀ a ∈ T, ∀ b ∈ T, a < b → ∃ u : ℝ, a < u ∧ u < b ∧ p.IsRoot u) :
    T.card ≤ p.natDegree+1 := by
  classical
  cases hT : T.card with
  | zero => omega
  | succ n =>
    let t := T.orderEmbOfFin hT
    have ht : StrictMono t := t.strictMono
    have hmem (i : Fin (n+1)) : t i ∈ T := T.orderEmbOfFin_mem hT i
    have h := polynomial_root_intervals_bound p hp n t ht (fun i =>
      hroot _ (hmem i.castSucc) _ (hmem i.succ) (ht (by change i.val < i.val+1; omega)))
    omega
end DistinctDistances.TrackC
end

-- DistinctDistances.TrackC.PartitionLineCrossing
noncomputable section
open Classical
namespace DistinctDistances.TrackC
theorem partition_line_crossing (d : ℕ) (fs : List (Poly d)) (cells : Finset (Set (E d)))
    (hcells : ∀ R ∈ cells, ∃ σ, R = factorSignCell fs σ)
    (hdisj : ∀ R ∈ cells, ∀ R' ∈ cells, R ≠ R' → Disjoint R R')
    (l : Line d) (hn : ¬ onPolynomial fs.prod l) :
    (cells.filter (fun R => (R ∩ (l.1 : Set (E d))).Nonempty)).card ≤ fs.prod.totalDegree+1 := by
  classical
  obtain ⟨x, v, hv0, hrange, hinj⟩ := affine_line_parameter d l
  let C := cells.filter (fun R => (R ∩ (l.1 : Set (E d))).Nonempty)
  have hex (R : {R : Set (E d) // R ∈ C}) : ∃ t : ℝ, x+t • v ∈ R.val := by
    obtain ⟨y, hyR, hyl⟩ := (Finset.mem_filter.mp R.property).2
    have hy : y ∈ Set.range (fun t : ℝ => x+t • v) := hrange.symm ▸ hyl
    obtain ⟨t, rfl⟩ := hy
    exact ⟨t, hyR⟩
  choose t ht using hex
  have htinj : Function.Injective t := by
    intro R R' hteq
    apply Subtype.ext
    by_contra hRR
    have h := hdisj R.val (Finset.mem_filter.mp R.property).1
      R'.val (Finset.mem_filter.mp R'.property).1 hRR
    have hp := ht R'
    rw [← hteq] at hp
    exact Set.disjoint_left.mp h (ht R) hp
  let T : Finset ℝ := Finset.univ.image t
  let p := linePolynomial d fs.prod x v
  have hp : p ≠ 0 := linePolynomial_ne_zero_of_range d fs.prod l x v hrange hn
  have hroot : ∀ a ∈ T, ∀ b ∈ T, a < b → ∃ u : ℝ, a < u ∧ u < b ∧ p.IsRoot u := by
    intro a ha b hb hab
    obtain ⟨R, hR, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨R', hR', rfl⟩ := Finset.mem_image.mp hb
    have hRR : R.val ≠ R'.val := by
      intro h
      have he : R = R' := Subtype.ext h
      rw [he] at hab
      exact lt_irrefl _ hab
    obtain ⟨σ, hσ⟩ := hcells R.val (Finset.mem_filter.mp R.property).1
    obtain ⟨τ, hτ⟩ := hcells R'.val (Finset.mem_filter.mp R'.property).1
    have hστ : σ ≠ τ := by
      intro h
      apply hRR
      rw [hσ, hτ, h]
    have haσ : x+t R • v ∈ factorSignCell fs σ := hσ ▸ ht R
    have hbτ : x+t R' • v ∈ factorSignCell fs τ := hτ ▸ ht R'
    exact factor_sign_interval_root d fs x v (t R) (t R') hab σ τ hστ haσ hbτ
  have hbound := polynomial_sign_sample_bound p hp T hroot
  have hcard : T.card = C.card := by
    rw [Finset.card_image_of_injective _ htinj, Finset.card_univ, Fintype.card_coe]
  have hdegree := linePolynomial_natDegree_le d fs.prod x v
  rw [hcard] at hbound
  exact hbound.trans (Nat.add_le_add_right hdegree 1)
end DistinctDistances.TrackC
end

-- DistinctDistances.TrackC.PlanarLineFactor
noncomputable section
open Filter
open scoped Topology BigOperators
namespace DistinctDistances.TrackC
abbrev PlanarOtherCoordinates (i : Fin 2) := {j : Fin 2 // j ≠ i}
noncomputable def planarCoordinatePolynomialEquiv (i : Fin 2) :
    Poly 2 ≃ₐ[ℝ] Polynomial (MvPolynomial (PlanarOtherCoordinates i) ℝ) :=
  (MvPolynomial.renameEquiv ℝ (Equiv.optionSubtypeNe i).symm).trans
    (MvPolynomial.optionEquivLeft ℝ (PlanarOtherCoordinates i))
noncomputable def planarCoordinateGraphPoint (i : Fin 2) (s : PlanarOtherCoordinates i → ℝ) (t : ℝ) : E 2 :=
  WithLp.toLp 2 (fun j => Option.elim ((Equiv.optionSubtypeNe i).symm j) t s)
theorem eval_planarCoordinatePolynomialEquiv (i : Fin 2) (f : Poly 2)
    (s : PlanarOtherCoordinates i → ℝ) (t : ℝ) :
    (planarCoordinatePolynomialEquiv i f).eval₂ (MvPolynomial.eval s) t =
      evalR f (planarCoordinateGraphPoint i s t) := by
  have h := (MvPolynomial.optionEquivLeft_elim_eval ℝ (PlanarOtherCoordinates i) s t
    (MvPolynomial.rename (Equiv.optionSubtypeNe i).symm f)).symm
  simpa [planarCoordinatePolynomialEquiv, MvPolynomial.renameEquiv_apply,
    MvPolynomial.eval_rename, planarCoordinateGraphPoint, evalR,
    Polynomial.eval_map, Function.comp_def] using h
@[simp] theorem planarCoordinatePolynomialEquiv_X_self (i : Fin 2) :
    planarCoordinatePolynomialEquiv i (MvPolynomial.X i) = Polynomial.X := by
  simp [planarCoordinatePolynomialEquiv, MvPolynomial.renameEquiv_apply,
    Equiv.optionSubtypeNe_symm_self]
@[simp] theorem planarCoordinatePolynomialEquiv_X_other (i : Fin 2) (j : PlanarOtherCoordinates i) :
    planarCoordinatePolynomialEquiv i (MvPolynomial.X j.val) = Polynomial.C (MvPolynomial.X j) := by
  simp [planarCoordinatePolynomialEquiv, MvPolynomial.renameEquiv_apply,
    Equiv.optionSubtypeNe_symm_of_ne j.property]
@[simp] theorem planarCoordinatePolynomialEquiv_C (i : Fin 2) (c : ℝ) :
    planarCoordinatePolynomialEquiv i (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) := by
  simp [planarCoordinatePolynomialEquiv, MvPolynomial.renameEquiv_apply]
@[simp] theorem planarCoordinatePolynomialEquiv_symm_X (i : Fin 2) :
    (planarCoordinatePolynomialEquiv i).symm Polynomial.X = MvPolynomial.X i := by
  apply (planarCoordinatePolynomialEquiv i).injective
  simp
@[simp] theorem planarCoordinatePolynomialEquiv_symm_C_C (i : Fin 2) (c : ℝ) :
    (planarCoordinatePolynomialEquiv i).symm (Polynomial.C (MvPolynomial.C c)) = MvPolynomial.C c := by
  apply (planarCoordinatePolynomialEquiv i).injective
  simp
@[simp] theorem planarCoordinatePolynomialEquiv_symm_C_X (i : Fin 2) (j : PlanarOtherCoordinates i) :
    (planarCoordinatePolynomialEquiv i).symm (Polynomial.C (MvPolynomial.X j)) = MvPolynomial.X j.val := by
  apply (planarCoordinatePolynomialEquiv i).injective
  simp
@[simp] theorem planarCoordinateGraphPoint_self (i : Fin 2) (s : PlanarOtherCoordinates i → ℝ) (t : ℝ) :
    planarCoordinateGraphPoint i s t i = t := by
  simp [planarCoordinateGraphPoint, Equiv.optionSubtypeNe_symm_self]
@[simp] theorem planarCoordinateGraphPoint_other (i : Fin 2) (s : PlanarOtherCoordinates i → ℝ) (t : ℝ)
    (j : PlanarOtherCoordinates i) : planarCoordinateGraphPoint i s t j.val = s j := by
  simp [planarCoordinateGraphPoint, Equiv.optionSubtypeNe_symm_of_ne j.property, j.property]
private theorem planar_coordinate_graph_factor (i : Fin 2)
    (q : MvPolynomial (PlanarOtherCoordinates i) ℝ) (f : Poly 2)
    (hf : ∀ s : PlanarOtherCoordinates i → ℝ,
      evalR f (planarCoordinateGraphPoint i s (MvPolynomial.eval s q)) = 0) :
    (planarCoordinatePolynomialEquiv i).symm (Polynomial.X - Polynomial.C q) ∣ f := by
  have hp : (planarCoordinatePolynomialEquiv i f).eval q = 0 := by
    apply MvPolynomial.funext
    intro s
    rw [map_zero, ← Polynomial.eval₂_at_apply,
      eval_planarCoordinatePolynomialEquiv]
    exact hf s
  have hd : Polynomial.X - Polynomial.C q ∣ planarCoordinatePolynomialEquiv i f :=
    Polynomial.dvd_iff_isRoot.mpr hp
  obtain ⟨g, hg⟩ := hd
  refine ⟨(planarCoordinatePolynomialEquiv i).symm g, ?_⟩
  apply (planarCoordinatePolynomialEquiv i).injective
  rw [map_mul, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
  exact hg
noncomputable def planarAffineGraphPolynomial (i : Fin 2) (g : Fin 2 → ℝ) (a : ℝ) :
    MvPolynomial (PlanarOtherCoordinates i) ℝ :=
  MvPolynomial.C (a / g i) - ∑ j : PlanarOtherCoordinates i,
    MvPolynomial.C (g j.val / g i) * MvPolynomial.X j
noncomputable def planarAffineGraphFactor (i : Fin 2) (g : Fin 2 → ℝ) (a : ℝ) : Poly 2 :=
  (planarCoordinatePolynomialEquiv i).symm (Polynomial.X - Polynomial.C (planarAffineGraphPolynomial i g a))
theorem planarAffineGraphFactor_expansion (i : Fin 2) (g : Fin 2 → ℝ) (a : ℝ) :
    planarAffineGraphFactor i g a = MvPolynomial.X i -
      (MvPolynomial.C (a / g i) - ∑ j : PlanarOtherCoordinates i,
        MvPolynomial.C (g j.val / g i) * MvPolynomial.X j.val) := by
  simp [planarAffineGraphFactor, planarAffineGraphPolynomial]
theorem planarAffineGraphFactor_totalDegree (i : Fin 2) (g : Fin 2 → ℝ) (a : ℝ) :
    (planarAffineGraphFactor i g a).totalDegree = 1 := by
  classical
  rw [planarAffineGraphFactor_expansion]
  have hsum : (∑ j : PlanarOtherCoordinates i,
      MvPolynomial.C (g j.val / g i) * MvPolynomial.X j.val : Poly 2).totalDegree ≤ 1 := by
    apply MvPolynomial.totalDegree_finsetSum_le
    intro j hj
    exact (MvPolynomial.totalDegree_mul _ _).trans (by simp only
      [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]; norm_num)
  have hle : (MvPolynomial.X i - (MvPolynomial.C (a / g i) -
      ∑ j : PlanarOtherCoordinates i, MvPolynomial.C (g j.val / g i) * MvPolynomial.X j.val) : Poly 2).totalDegree ≤ 1 := by
    exact (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) <|
      (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) hsum))
  have hderiv : MvPolynomial.pderiv i (MvPolynomial.X i - (MvPolynomial.C (a / g i) -
      ∑ j : PlanarOtherCoordinates i, MvPolynomial.C (g j.val / g i) * MvPolynomial.X j.val) : Poly 2) = 1 := by
    have hz : MvPolynomial.pderiv i (∑ j : PlanarOtherCoordinates i,
        MvPolynomial.C (g j.val / g i) * MvPolynomial.X j.val : Poly 2) = 0 := by
      rw [map_sum]
      apply Finset.sum_eq_zero
      intro j hj
      simp [MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_X_of_ne j.property]
    simp [hz]
  by_contra hne
  have hdegreezero : (MvPolynomial.X i - (MvPolynomial.C (a / g i) -
      ∑ j : PlanarOtherCoordinates i, MvPolynomial.C (g j.val / g i) * MvPolynomial.X j.val) : Poly 2).totalDegree = 0 := by omega
  rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdegreezero] at hderiv
  simpa using hderiv
theorem planarCoordinateGraphPoint_sum (i : Fin 2) (g : Fin 2 → ℝ)
    (s : PlanarOtherCoordinates i → ℝ) (t : ℝ) :
    (∑ j : Fin 2, g j * planarCoordinateGraphPoint i s t j) =
      g i * t + ∑ j : PlanarOtherCoordinates i, g j.val * s j := by
  classical
  calc
    _ = ∑ o : Option (PlanarOtherCoordinates i),
        g ((Equiv.optionSubtypeNe i) o) * planarCoordinateGraphPoint i s t ((Equiv.optionSubtypeNe i) o) :=
      (Equiv.sum_comp (Equiv.optionSubtypeNe i) _).symm
    _ = _ := by simp
theorem planarAffineGraphPolynomial_plane (i : Fin 2) (g : Fin 2 → ℝ) (a : ℝ) (hi : g i ≠ 0)
    (s : PlanarOtherCoordinates i → ℝ) :
    (∑ j : Fin 2, g j * planarCoordinateGraphPoint i s (MvPolynomial.eval s (planarAffineGraphPolynomial i g a)) j) = a := by
  classical
  rw [planarCoordinateGraphPoint_sum]
  have hq : MvPolynomial.eval s (planarAffineGraphPolynomial i g a) =
      a / g i - ∑ j : PlanarOtherCoordinates i, (g j.val / g i) * s j := by
    simp [planarAffineGraphPolynomial]
  rw [hq, mul_sub, Finset.mul_sum]
  have hterm (j : PlanarOtherCoordinates i) : g i * ((g j.val / g i) * s j) = g j.val * s j := by
    field_simp
  have hconstant : g i * (a / g i) = a := by field_simp
  simp_rw [hterm]
  rw [hconstant]
  ring
theorem planarCoordinateGraphPoint_reassemble (i : Fin 2) (y : E 2) :
    planarCoordinateGraphPoint i (fun j => y j.val) (y i) = y := by
  ext j
  by_cases hj : j = i
  · subst j
    simp
  · exact planarCoordinateGraphPoint_other i (fun k => y k.val) (y i) ⟨j, hj⟩
theorem planarAffineGraphFactor_eval_identity (i : Fin 2) (g : Fin 2 → ℝ) (a : ℝ)
    (hi : g i ≠ 0) (y : E 2) :
    g i * evalR (planarAffineGraphFactor i g a) y = (∑ j : Fin 2, g j*y j)-a := by
  let s : PlanarOtherCoordinates i → ℝ := fun j => y j.val
  have he := eval_planarCoordinatePolynomialEquiv i (planarAffineGraphFactor i g a) s (y i)
  rw [planarCoordinateGraphPoint_reassemble] at he
  have hev : evalR (planarAffineGraphFactor i g a) y = y i -
      MvPolynomial.eval s (planarAffineGraphPolynomial i g a) := by
    rw [← he]
    simp [planarAffineGraphFactor]
  have hgraph := planarAffineGraphPolynomial_plane i g a hi s
  rw [planarCoordinateGraphPoint_sum] at hgraph
  have hsum := planarCoordinateGraphPoint_sum i g s (y i)
  rw [planarCoordinateGraphPoint_reassemble] at hsum
  rw [hev]
  nlinarith
theorem planar_line_normal (l : Line 2) :
    ∃ (g : Fin 2 → ℝ) (a : ℝ) (i : Fin 2), g i ≠ 0 ∧
      ∀ y : E 2, y ∈ l.1 ↔ (∑ j : Fin 2, g j*y j) = a := by
  obtain ⟨x,v,hv,hrange,hinj⟩ := affine_line_parameter 2 l
  let g : Fin 2 → ℝ := ![-v 1,v 0]
  let a := ∑ j : Fin 2, g j*x j
  have hcoord : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra! h
    apply hv
    apply PiLp.ext
    intro i
    fin_cases i
    · simpa using h.1
    · simpa using h.2
  have hnormal : ∀ y : E 2, y ∈ l.1 ↔ (∑ j : Fin 2,g j*y j) = a := by
    intro y
    have hdet : (∑ j : Fin 2,g j*y j) = a ↔ v 0*(y 1-x 1)-v 1*(y 0-x 0) = 0 := by
      simp only [g,a,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
      constructor <;> intro h <;> linarith
    rw [hdet]
    change y ∈ (l.1:Set (E 2)) ↔ _
    rw [← hrange]
    constructor
    · rintro ⟨t,rfl⟩
      simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
      ring
    · intro hzero
      by_cases hv0 : v 0 = 0
      · have hv1 : v 1 ≠ 0 := hcoord.resolve_left (not_not.mpr hv0)
        let t := (y 1-x 1)/v 1
        have ht : t*v 1 = y 1-x 1 := div_mul_cancel₀ _ hv1
        have hy0 : y 0 = x 0 := by
          have hm : v 1*(y 0-x 0) = 0 := by simpa [hv0] using hzero.symm
          exact (sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left hv1))
        refine ⟨t,?_⟩
        apply PiLp.ext
        intro i
        fin_cases i
        · change x 0+t*v 0 = y 0
          simp [hv0,hy0]
        · change x 1+t*v 1 = y 1
          linarith
      · let t := (y 0-x 0)/v 0
        have ht : t*v 0 = y 0-x 0 := div_mul_cancel₀ _ hv0
        refine ⟨t,?_⟩
        apply PiLp.ext
        intro i
        fin_cases i
        · change x 0+t*v 0 = y 0
          linarith
        · change x 1+t*v 1 = y 1
          apply mul_left_cancel₀ hv0
          calc
            v 0*(x 1+t*v 1) = v 0*x 1+(t*v 0)*v 1 := by ring
            _ = v 0*x 1+(y 0-x 0)*v 1 := by rw [ht]
            _ = v 0*y 1 := by nlinarith
  rcases hcoord with hv0 | hv1
  · exact ⟨g,a,1,by simpa [g] using hv0,hnormal⟩
  · exact ⟨g,a,0,by simpa [g] using neg_ne_zero.mpr hv1,hnormal⟩
theorem planar_line_factor (f : Poly 2) (l : Line 2) (hl : onPolynomial f l) :
    ∃ p : Poly 2, p.totalDegree = 1 ∧ p ∣ f ∧ zeroSet p = (l.1 : Set (E 2)) := by
  obtain ⟨g,a,i,hi,hnormal⟩ := planar_line_normal l
  let p := planarAffineGraphFactor i g a
  have hdiv : p ∣ f := by
    apply planar_coordinate_graph_factor
    intro s
    apply hl
    apply (hnormal _).mpr
    exact planarAffineGraphPolynomial_plane i g a hi s
  refine ⟨p,planarAffineGraphFactor_totalDegree i g a,hdiv,?_⟩
  ext y
  have he := planarAffineGraphFactor_eval_identity i g a hi y
  change evalR p y = 0 ↔ y ∈ l.1
  rw [hnormal]
  constructor
  · intro hz
    change g i * evalR p y = _ at he
    rw [hz,mul_zero] at he
    linarith
  · intro hy
    have hm : g i*evalR p y = 0 := by
      change g i*evalR p y = _ at he
      linarith
    exact (mul_eq_zero.mp hm).resolve_left hi
end DistinctDistances.TrackC
end

-- DistinctDistances.TrackC.CloudMass
noncomputable section
open scoped BigOperators
open Classical
noncomputable section
namespace DistinctDistances.TrackC
def cloudMass {d : ℕ} (X : Finset (E d)) (S : Set (E d)) : ℝ :=
  (pointsIn X S).card
theorem cloudMass_nonneg {d : ℕ} (X : Finset (E d)) (S : Set (E d)) :
    0 ≤ cloudMass X S := Nat.cast_nonneg _
theorem cloudMass_mono {d : ℕ} (X : Finset (E d)) {S T : Set (E d)} (h : S ⊆ T) :
    cloudMass X S ≤ cloudMass X T := by
  dsimp [cloudMass, pointsIn]
  have hs : X.filter (fun x => x ∈ S) ⊆ X.filter (fun x => x ∈ T) := by
    intro x hx
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, h (Finset.mem_filter.mp hx).2⟩
  exact_mod_cast Finset.card_le_card hs
theorem cloudMass_le_card {d : ℕ} (X : Finset (E d)) (S : Set (E d)) :
    cloudMass X S ≤ X.card := by
  dsimp [cloudMass, pointsIn]
  exact_mod_cast Finset.card_filter_le X (fun x => x ∈ S)
@[simp] theorem cloudMass_empty {d : ℕ} (X : Finset (E d)) :
    cloudMass X ∅ = 0 := by simp [cloudMass, pointsIn]
theorem cloudMass_diff_add {d : ℕ} (X : Finset (E d)) {S T : Set (E d)} (h : T ⊆ S) :
    cloudMass X (S \ T) + cloudMass X T = cloudMass X S := by
  have hsub : pointsIn X T ⊆ pointsIn X S := by
    intro x hx
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, h (Finset.mem_filter.mp hx).2⟩
  have heq : pointsIn X (S \ T) = pointsIn X S \ pointsIn X T := by
    ext x
    simp [pointsIn]
    tauto
  simp only [cloudMass, heq, ← Nat.cast_add]
  exact_mod_cast Finset.card_sdiff_add_card_eq_card hsub
theorem cloudMass_iUnion {d : ℕ} {ι : Type*} (X : Finset (E d))
    (s : Finset ι) (A : ι → Set (E d))
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (A i) (A j)) :
    cloudMass X (⋃ i ∈ s, A i) = ∑ i ∈ s, cloudMass X (A i) := by
  have heq : pointsIn X (⋃ i ∈ s, A i) = s.biUnion (fun i => pointsIn X (A i)) := by
    ext x
    simp only [pointsIn, Finset.mem_filter, Set.mem_iUnion, exists_prop, Finset.mem_biUnion]
    aesop
  have hdisj : (s : Set ι).PairwiseDisjoint (fun i => pointsIn X (A i)) := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro x hxi hxj
    exact Set.disjoint_left.mp (hd i hi j hj hij)
      (Finset.mem_filter.mp hxi).2 (Finset.mem_filter.mp hxj).2
  simp only [cloudMass, heq, Finset.card_biUnion hdisj, Nat.cast_sum]
theorem finite_cloud_separation (X : Finset (E 3)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ X, ∀ y ∈ X, x ≠ y → δ ≤ dist x y := by
  have hfinite : ∀ (s : Finset (E 3 × E 3)),
      (∀ z ∈ s, z.1 ≠ z.2) →
      ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ s, δ ≤ dist z.1 z.2 := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; exact ⟨1, by norm_num, by simp⟩
    | @insert z s hz ih =>
      intro h
      obtain ⟨δ, hδ, hbound⟩ := ih (fun w hw => h w (Finset.mem_insert_of_mem hw))
      have hzpos : 0 < dist z.1 z.2 := dist_pos.mpr (h z (Finset.mem_insert_self _ _))
      refine ⟨min δ (dist z.1 z.2), lt_min hδ hzpos, ?_⟩
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hbound w hw)
  let s := (X ×ˢ X).filter (fun z => z.1 ≠ z.2)
  obtain ⟨δ, hδ, hb⟩ := hfinite s (fun z hz => (Finset.mem_filter.mp hz).2)
  refine ⟨δ, hδ, ?_⟩
  intro x hx y hy hxy
  exact hb (x,y) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,hy⟩, hxy⟩)
end DistinctDistances.TrackC
end
end

-- DistinctDistances.TrackC.FiniteIncidence
noncomputable section
open scoped BigOperators
open Classical
noncomputable section
namespace DistinctDistances.TrackC
@[simp] theorem mem_pointsIn {d : ℕ} (X : Finset (E d)) (S : Set (E d)) (x : E d) :
    x ∈ pointsIn X S ↔ x ∈ X ∧ x ∈ S := by
  exact Finset.mem_filter
def relationMass {α β : Type*} (A : Finset α) (B : Finset β) (e : α → β → Prop) : ℝ :=
  ∑ a ∈ A, ∑ b ∈ B, if e a b then 1 else 0
def relationEdges {α β : Type*} (A : Finset α) (B : Finset β) (e : α → β → Prop) : Finset (α × β) :=
  (A ×ˢ B).filter (fun ab => e ab.1 ab.2)
theorem relationMass_sum_card {α β : Type*} (A : Finset α) (B : Finset β) (e : α → β → Prop) :
    relationMass A B e = ∑ a ∈ A, ((B.filter (e a)).card : ℝ) := by
  simp [relationMass]
theorem relationMass_edges {α β : Type*} (A : Finset α) (B : Finset β) (e : α → β → Prop) :
    relationMass A B e = (relationEdges A B e).card := by
  unfold relationEdges relationMass
  rw [← Finset.sum_boole (fun ab : α × β => e ab.1 ab.2) (A ×ˢ B)]
  exact (Finset.sum_product A B (fun ab => if e ab.1 ab.2 then (1:ℝ) else 0)).symm
theorem relationMass_swap {α β : Type*} (A : Finset α) (B : Finset β) (e : α → β → Prop) :
    relationMass A B e = relationMass B A (fun b a => e a b) := Finset.sum_comm
theorem finset_card_le_ncard {α : Type*} (A : Finset α) (S : Set α) (hS : S.Finite)
    (hA : (A : Set α) ⊆ S) : A.card ≤ S.ncard := by
  simpa using Set.ncard_le_ncard hA hS
theorem relationMass_mono_left {α β : Type*} (A A' : Finset α) (B : Finset β)
    (e : α → β → Prop) (hA : A ⊆ A') : relationMass A B e ≤ relationMass A' B e := by
  rw [relationMass_edges,relationMass_edges]
  have hs : relationEdges A B e ⊆ relationEdges A' B e := by
    intro ab hab
    obtain ⟨habAB,he⟩ := Finset.mem_filter.mp hab
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp habAB
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hA ha,hb⟩,he⟩
  exact_mod_cast Finset.card_le_card hs
theorem relationMass_cover {α β ι : Type*} (A : Finset α) (B : Finset β)
    (e : α → β → Prop) (I : Finset ι) (A' : ι → Finset α)
    (hcover : ∀ a ∈ A, ∃ i ∈ I, a ∈ A' i) :
    relationMass A B e ≤ ∑ i ∈ I, relationMass (A' i) B e := by
  have hsub : relationEdges A B e ⊆ I.biUnion (fun i => relationEdges (A' i) B e) := by
    intro ab hab
    obtain ⟨habAB,he⟩ := Finset.mem_filter.mp hab
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp habAB
    obtain ⟨i,hi,hai⟩ := hcover ab.1 ha
    exact Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hai,hb⟩,he⟩⟩
  simp only [relationMass_edges]
  exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
theorem relationMass_restrict_right {α β : Type*} (A : Finset α) (B : Finset β)
    (e : α → β → Prop) (p : β → Prop)
    (hp : ∀ a ∈ A, ∀ b ∈ B, e a b → p b) :
    relationMass A B e = relationMass A (B.filter p) e := by
  rw [relationMass_edges,relationMass_edges]
  congr 2
  ext ab
  simp only [relationEdges, Finset.mem_filter, Finset.mem_product]
  constructor
  · rintro ⟨⟨ha,hb⟩,he⟩
    exact ⟨⟨ha,hb,hp ab.1 ha ab.2 hb he⟩,he⟩
  · tauto
theorem relationMass_split_left {α β : Type*} (A : Finset α) (B : Finset β)
    (e : α → β → Prop) (p : α → Prop) :
    relationMass A B e = relationMass (A.filter p) B e + relationMass (A.filter (fun a => ¬p a)) B e := by
  unfold relationMass
  exact (Finset.sum_filter_add_sum_filter_not A p (fun a => ∑ b ∈ B, if e a b then (1:ℝ) else 0)).symm
theorem relationMass_split_right {α β : Type*} (A : Finset α) (B : Finset β)
    (e : α → β → Prop) (p : β → Prop) :
    relationMass A B e = relationMass A (B.filter p) e + relationMass A (B.filter (fun b => ¬p b)) e := by
  unfold relationMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a ha
  exact (Finset.sum_filter_add_sum_filter_not B p (fun b => if e a b then (1:ℝ) else 0)).symm
theorem relationMass_pointsIn {d : ℕ} {β : Type*} (X : Finset (E d)) (S : Set (E d))
    (B : Finset β) (e : E d → β → Prop) :
    relationMass (pointsIn X S) B e = ∑ b ∈ B, cloudMass X (S ∩ {x | e x b}) := by
  rw [relationMass_swap, relationMass_sum_card]
  apply Finset.sum_congr rfl
  intro b hb
  unfold cloudMass
  congr 2
  ext x
  simp [pointsIn]
  tauto
theorem cloudMass_le_finite_bound {d : ℕ} (X : Finset (E d)) (S : Set (E d)) (B : ℝ)
    (hS : FiniteCardBound S B) : cloudMass X S ≤ B := by
  have hs : (pointsIn X S).card ≤ S.ncard :=
    finset_card_le_ncard _ S hS.1 (fun x hx => (Finset.mem_filter.mp hx).2)
  exact (Nat.cast_le.mpr hs).trans hS.2
theorem sum_two_thirds_le {α : Type*} (I : Finset α) (a : α → ℝ)
    (ha : ∀ i ∈ I, 0 ≤ a i) :
    (∑ i ∈ I, (a i)^((2:ℝ)/3)) ≤ (∑ i ∈ I, a i)^((2:ℝ)/3)*(I.card:ℝ)^((1:ℝ)/3) := by
  have hpq : Real.HolderConjugate ((3:ℝ)/2) 3 := Real.holderConjugate_iff.mpr ⟨by norm_num,by norm_num⟩
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg I hpq
    (f := fun i => (a i)^((2:ℝ)/3)) (g := fun _ => 1)
    (fun i hi => Real.rpow_nonneg (ha i hi) _) (fun _ _ => by norm_num)
  have hpow : ∀ i ∈ I, ((a i)^((2:ℝ)/3))^((3:ℝ)/2) = a i := by
    intro i hi
    rw [← Real.rpow_mul (ha i hi)]
    norm_num
  have hsum : (∑ i ∈ I, ((a i)^((2:ℝ)/3))^((3:ℝ)/2)) = ∑ i ∈ I, a i :=
    Finset.sum_congr rfl hpow
  simp only [mul_one, hsum, Real.one_rpow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  norm_num at h
  exact h
end DistinctDistances.TrackC
end
end

-- DistinctDistances.TrackC.PairIncidence
noncomputable section
open scoped BigOperators
open Classical
noncomputable section
namespace DistinctDistances.TrackC
theorem relationMass_pair_bound {α β : Type*} (A : Finset α) (B : Finset β)
    (e : α → β → Prop) (t : ℕ)
    (hpair : ∀ bc ∈ B.offDiag, (A.filter (fun a => e a bc.1 ∧ e a bc.2)).card ≤ t) :
    relationMass A B e ≤ (A.card:ℝ)+(t:ℝ)*(B.card:ℝ)^2 := by
  have hrow : ∀ a, (B.filter (e a)).card ≤ 1+
      ((B.offDiag).filter (fun bc => e a bc.1 ∧ e a bc.2)).card := by
    intro a
    have heq : (B.offDiag).filter (fun bc => e a bc.1 ∧ e a bc.2) = (B.filter (e a)).offDiag := by
      ext bc
      simp [Finset.mem_offDiag]
      tauto
    rw [heq,Finset.offDiag_card]
    let d := (B.filter (e a)).card
    change d ≤ 1+(d*d-d)
    rcases le_or_gt d 1 with h | h
    · omega
    · have hh : 2*d ≤ d*d := Nat.mul_le_mul_right d (by omega : 2 ≤ d)
      omega
  have hfirst : relationMass A B e ≤ (A.card:ℝ)+
      relationMass A B.offDiag (fun a bc => e a bc.1 ∧ e a bc.2) := by
    rw [relationMass_sum_card,relationMass_sum_card]
    calc
      _ ≤ ∑ a ∈ A, ((1:ℝ)+((B.offDiag.filter (fun bc => e a bc.1 ∧ e a bc.2)).card:ℝ)) := by
        apply Finset.sum_le_sum
        intro a ha
        exact_mod_cast hrow a
      _ = _ := by
        simp [Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro a ha
        congr 2
        ext bc
        simp only [Finset.mem_filter]
  have hsecond : relationMass A B.offDiag (fun a bc => e a bc.1 ∧ e a bc.2) ≤
      (t:ℝ)*(B.card:ℝ)^2 := by
    rw [relationMass_swap,relationMass_sum_card]
    calc
      _ ≤ ∑ _bc ∈ B.offDiag, (t:ℝ) := by
        apply Finset.sum_le_sum
        intro bc hbc
        convert (show ((A.filter (fun a => e a bc.1 ∧ e a bc.2)).card:ℝ) ≤ (t:ℝ) from Nat.cast_le.mpr (hpair bc hbc)) using 1
        congr 2
        ext a
        simp only [Finset.mem_filter]
      _ = (t:ℝ)*(B.offDiag.card:ℝ) := by simp [mul_comm]
      _ ≤ (t:ℝ)*(B.card:ℝ)^2 := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg t)
        have hcard : B.offDiag.card ≤ B.card*B.card := by rw [Finset.offDiag_card]; omega
        simpa [pow_two] using (Nat.cast_le.mpr hcard : (B.offDiag.card:ℝ) ≤ ((B.card*B.card:ℕ):ℝ))
  exact hfirst.trans (add_le_add_right hsecond _)
theorem affine_lines_intersection_bound (d : ℕ) (l l' : Line d) (hne : l ≠ l') :
    FiniteCardBound ((l.1:Set (E d)) ∩ (l'.1:Set (E d))) 1 := by
  have hss : ((l.1:Set (E d)) ∩ (l'.1:Set (E d))).Subsingleton := by
    intro x hx y hy
    by_contra hxy
    have hv : y-x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
    have hdir : l.1.direction = l'.1.direction := by
      rw [eq_span_singleton_of_mem_of_finrank_eq_one l.2.2 (l.1.vsub_mem_direction hy.1 hx.1) hv,
        eq_span_singleton_of_mem_of_finrank_eq_one l'.2.2 (l'.1.vsub_mem_direction hy.2 hx.2) hv]
    exact hne (Subtype.ext ((AffineSubspace.eq_iff_direction_eq_of_mem hx.1 hx.2).mpr hdir))
  refine ⟨hss.finite,?_⟩
  exact_mod_cast (Set.ncard_le_one hss.finite).mpr hss
theorem line_pair_incidence_bound (X : Finset (E 2)) (L : Finset (Line 2)) :
    relationMass X L (fun x l => x ∈ l.1) ≤ X.card+(L.card:ℝ)^2 := by
  have h : ∀ ll ∈ L.offDiag, (X.filter (fun x => x ∈ ll.1.1 ∧ x ∈ ll.2.1)).card ≤ 1 := by
    intro ll hll
    have hc := affine_lines_intersection_bound 2 ll.1 ll.2 (Finset.mem_offDiag.mp hll).2.2
    have hsub : ((X.filter (fun x => x ∈ ll.1.1 ∧ x ∈ ll.2.1)):Set (E 2)) ⊆
        ((ll.1.1:Set (E 2)) ∩ (ll.2.1:Set (E 2))) := by
      intro x hx
      exact (Finset.mem_filter.mp hx).2
    have hb := finset_card_le_ncard _ _ hc.1 hsub
    have hreal : ((X.filter (fun x => x ∈ ll.1.1 ∧ x ∈ ll.2.1)).card:ℝ) ≤ 1 :=
      (Nat.cast_le.mpr hb).trans hc.2
    exact_mod_cast hreal
  simpa using relationMass_pair_bound X L (fun x l => x ∈ l.1) 1 h
end DistinctDistances.TrackC
end
end

-- DistinctDistances.TrackC.RichLineArithmetic
noncomputable section
namespace DistinctDistances.TrackC
noncomputable def richLineBudget (L B k : ℝ) : ℝ := L^((3:ℝ)/2)/k^2+L*B/k^3+L/k
theorem richLineBudget_nonneg (L B k : ℝ) (hL : 0 ≤ L) (hB : 0 ≤ B) (hk : 0 ≤ k) :
    0 ≤ richLineBudget L B k := by unfold richLineBudget;positivity
theorem richLineBudget_sparse (L L' B k k' : ℝ) (hL : 0 ≤ L) (hL' : 0 ≤ L')
    (hsmall : L' ≤ L/100) (hB : 0 ≤ B) (hk : 0 < k) (hk' : k/2 ≤ k') :
    richLineBudget L' B k' ≤ richLineBudget L B k/4 := by
  have hkpos : 0 < k' := lt_of_lt_of_le (by positivity) hk'
  have hLpow : L'^((3:ℝ)/2) ≤ L^((3:ℝ)/2)/100 := by
    calc
      _ ≤ (L/100)^((3:ℝ)/2) := Real.rpow_le_rpow hL' hsmall (by norm_num)
      _ = L^((3:ℝ)/2)/(100:ℝ)^((3:ℝ)/2) := Real.div_rpow hL (by norm_num) _
      _ ≤ _ := by
        apply div_le_div_of_nonneg_left (by positivity) (by norm_num)
        exact Real.self_le_rpow_of_one_le (by norm_num) (by norm_num)
  have h₁ : L'^((3:ℝ)/2)/k'^2 ≤ (L^((3:ℝ)/2)/k^2)/25 := by
    calc
      _ ≤ (L^((3:ℝ)/2)/100)/(k/2)^2 := by gcongr
      _ = _ := by field_simp;ring
  have h₂ : L'*B/k'^3 ≤ (2/25:ℝ)*(L*B/k^3) := by
    calc
      _ ≤ (L/100)*B/(k/2)^3 := by gcongr
      _ = _ := by field_simp;ring
  have h₃ : L'/k' ≤ (L/k)/50 := by
    calc
      _ ≤ (L/100)/(k/2) := by gcongr
      _ = _ := by field_simp;ring
  have hn₁ : 0 ≤ L^((3:ℝ)/2)/k^2 := by positivity
  have hn₂ : 0 ≤ L*B/k^3 := by positivity
  have hn₃ : 0 ≤ L/k := by positivity
  unfold richLineBudget
  linarith
theorem richLineBudget_double (L B k : ℝ) (hL : 0 ≤ L) (hB : 0 ≤ B) (hk : 0 < k) :
    richLineBudget L B (2*k) ≤ richLineBudget L B k/2 := by
  have h₁ : L^((3:ℝ)/2)/(2*k)^2 = (L^((3:ℝ)/2)/k^2)/4 := by field_simp;ring
  have h₂ : L*B/(2*k)^3 = (L*B/k^3)/8 := by field_simp;ring
  have h₃ : L/(2*k) = (L/k)/2 := by ring
  have hn₁ : 0 ≤ L^((3:ℝ)/2)/k^2 := by positivity
  have hn₂ : 0 ≤ L*B/k^3 := by positivity
  unfold richLineBudget
  rw [h₁,h₂,h₃]
  linarith
end DistinctDistances.TrackC
end

-- DistinctDistances.TrackC.RichLinePruning
noncomputable section
open scoped BigOperators
open Classical
noncomputable section
namespace DistinctDistances.TrackC
theorem lineMultiplicity_mono {d : ℕ} (L L' : Finset (Line d)) (hL : L ⊆ L') (x : E d) :
    lineMultiplicity L x ≤ lineMultiplicity L' x := by
  apply Finset.card_le_card
  intro l hl
  exact Finset.mem_filter.mpr ⟨hL (Finset.mem_filter.mp hl).1,(Finset.mem_filter.mp hl).2⟩
theorem lineMultiplicity_sdiff_add {d : ℕ} (L L' : Finset (Line d)) (hL : L' ⊆ L) (x : E d) :
    lineMultiplicity (L \ L') x+lineMultiplicity L' x = lineMultiplicity L x := by
  have hs : L'.filter (fun l => x ∈ l.1) ⊆ L.filter (fun l => x ∈ l.1) := by
    intro l hl
    exact Finset.mem_filter.mpr ⟨hL (Finset.mem_filter.mp hl).1,(Finset.mem_filter.mp hl).2⟩
  have heq : (L \ L').filter (fun l => x ∈ l.1) =
      L.filter (fun l => x ∈ l.1) \ L'.filter (fun l => x ∈ l.1) := by
    ext l
    simp only [Finset.mem_filter,Finset.mem_sdiff]
    tauto
  unfold lineMultiplicity
  rw [heq]
  exact Finset.card_sdiff_add_card_eq_card hs
theorem sparse_line_uniformity_selection (L : Finset (Line 3)) (S : Finset (E 3)) (k : ℕ)
    (hL : L.Nonempty) (hk : 3 ≤ k)
    (hS : ∀ x ∈ S,k ≤ lineMultiplicity L x ∧ lineMultiplicity L x ≤ 2*k)
    (L₁ : Finset (Line 3))
    (hL₁ : L₁ = L.filter (fun l => (S.card:ℝ)*k/(100*(L.card:ℝ)) ≤ (pointsOn S l).card))
    (hsparse : (L₁.card:ℝ) < (L.card:ℝ)/100) :
    ∃ (S' : Finset (E 3)) (k' : ℕ), S' ⊆ S ∧ 3 ≤ k' ∧ k' ≤ k ∧
      (k:ℝ)/2 ≤ k' ∧ (∀ x ∈ S',k' ≤ lineMultiplicity L₁ x ∧ lineMultiplicity L₁ x ≤ 2*k') ∧
      (S.card:ℝ) ≤ 4*(S'.card:ℝ) := by
  have hkpos : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hLpos : (0:ℝ) < L.card := by exact_mod_cast Finset.card_pos.mpr hL
  have hsub : L₁ ⊆ L := by rw [hL₁];exact Finset.filter_subset _ _
  let L₀ := L \ L₁
  let q : ℝ := 9*(k:ℝ)/10
  let G := S.filter (fun x => q ≤ lineMultiplicity L₁ x)
  let Z := S.filter (fun x => ¬q ≤ lineMultiplicity L₁ x)
  let θ := (S.card:ℝ)*k/(100*(L.card:ℝ))
  have hupper : relationMass S L₀ (fun x l => x ∈ l.1) ≤ (S.card:ℝ)*k/100 := by
    rw [relationMass_swap,relationMass_sum_card]
    calc
      _ ≤ ∑ _l ∈ L₀,θ := by
        apply Finset.sum_le_sum
        intro l hl
        have hlL := (Finset.mem_sdiff.mp hl).1
        have hlnot := (Finset.mem_sdiff.mp hl).2
        have hbad : ¬θ ≤ ((pointsOn S l).card:ℝ) := by
          intro hm
          apply hlnot
          rw [hL₁]
          exact Finset.mem_filter.mpr ⟨hlL,hm⟩
        simpa [pointsOn] using (le_of_lt (lt_of_not_ge hbad))
      _ = (L₀.card:ℝ)*θ := by simp
      _ ≤ (L.card:ℝ)*θ := by
        apply mul_le_mul_of_nonneg_right _ (by dsimp [θ];positivity)
        exact_mod_cast Finset.card_le_card (Finset.sdiff_subset (s := L) (t := L₁))
      _ = _ := by dsimp [θ];field_simp
  have hrow : ∀ x ∈ Z,(k:ℝ)/10 ≤ lineMultiplicity L₀ x := by
    intro x hx
    have hxS := (Finset.mem_filter.mp hx).1
    have hxlow : (lineMultiplicity L₁ x:ℝ) < q := lt_of_not_ge (Finset.mem_filter.mp hx).2
    have hsplit : (lineMultiplicity L₀ x:ℝ)+(lineMultiplicity L₁ x:ℝ) = lineMultiplicity L x := by
      exact_mod_cast lineMultiplicity_sdiff_add L L₁ hsub x
    have hmin : (k:ℝ) ≤ lineMultiplicity L x := by exact_mod_cast (hS x hxS).1
    dsimp [q] at hxlow
    linarith
  have hlower : (Z.card:ℝ)*((k:ℝ)/10) ≤ relationMass Z L₀ (fun x l => x ∈ l.1) := by
    rw [relationMass_sum_card]
    calc
      _ = ∑ _x ∈ Z,(k:ℝ)/10 := by simp
      _ ≤ _ := Finset.sum_le_sum (fun x hx => hrow x hx)
  have hZ : (Z.card:ℝ) ≤ (S.card:ℝ)/10 := by
    have hm := relationMass_mono_left Z S L₀ (fun x l => x ∈ l.1) (Finset.filter_subset _ _)
    nlinarith
  have hsplit : G.card+Z.card = S.card := Finset.card_filter_add_card_filter_not (s := S) (fun x => q ≤ lineMultiplicity L₁ x)
  have hG : (S.card:ℝ) ≤ 2*(G.card:ℝ) := by
    have hs : (G.card:ℝ)+(Z.card:ℝ) = S.card := by exact_mod_cast hsplit
    linarith
  let H := G.filter (fun x => k ≤ lineMultiplicity L₁ x)
  let U := G.filter (fun x => ¬k ≤ lineMultiplicity L₁ x)
  have hsplitGU : H.card+U.card = G.card := Finset.card_filter_add_card_filter_not (s := G) (fun x => k ≤ lineMultiplicity L₁ x)
  have hHsub : H ⊆ S := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hUsub : U ⊆ S := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  by_cases hHlarge : (S.card:ℝ) ≤ 4*(H.card:ℝ)
  · refine ⟨H,k,hHsub,hk,le_rfl,by linarith,?_,hHlarge⟩
    intro x hx
    refine ⟨(Finset.mem_filter.mp hx).2,?_⟩
    exact (lineMultiplicity_mono L₁ L hsub x).trans (hS x (hHsub hx)).2
  · let k' := ⌈q⌉₊
    have hceil : q ≤ (k':ℝ) := Nat.le_ceil q
    have hk'3 : 3 ≤ k' := by
      by_contra hnot
      have hl : (k':ℝ) ≤ 2 := by exact_mod_cast (by omega : k' ≤ 2)
      have hk3 : (3:ℝ) ≤ k := by exact_mod_cast hk
      dsimp [q] at hceil
      linarith
    have hk'k : k' ≤ k := Nat.ceil_le.mpr (by dsimp [q];linarith)
    have hkhalf : (k:ℝ)/2 ≤ k' := by dsimp [q] at hceil;linarith
    have hktwice : k ≤ 2*k' := by exact_mod_cast (by linarith : (k:ℝ) ≤ 2*(k':ℝ))
    have hUlarge : (S.card:ℝ) ≤ 4*(U.card:ℝ) := by
      have hs : (H.card:ℝ)+(U.card:ℝ) = G.card := by exact_mod_cast hsplitGU
      linarith
    refine ⟨U,k',hUsub,hk'3,hk'k,hkhalf,?_,hUlarge⟩
    intro x hx
    have hxG := (Finset.mem_filter.mp hx).1
    have hxlow := (Finset.mem_filter.mp hx).2
    have hxq : q ≤ (lineMultiplicity L₁ x:ℝ) := (Finset.mem_filter.mp hxG).2
    refine ⟨Nat.ceil_le.mpr hxq,?_⟩
    omega
end DistinctDistances.TrackC
end
end

-- OAI.AlgebraicGeometry.PlaneCurves.Factorization
noncomputable section
namespace OAI
section
namespace Nagata.Workers.W30
open MvPolynomial
open scoped BigOperators
variable {σ K : Type*} [Field K]
lemma topHomogeneousComponent_ne_zero {p : MvPolynomial σ K} (hp : p ≠ 0) :
    homogeneousComponent p.totalDegree p ≠ 0 := by
  classical
  obtain ⟨a,ha,hdeg⟩ := Finset.exists_mem_eq_sup p.support
    (support_nonempty.mpr hp) (fun a => a.sum fun _ e => e)
  intro hz
  have hz' := congrArg (fun polynomial : MvPolynomial σ K => polynomial.coeff a) hz
  have heq : a.degree = p.totalDegree := hdeg.symm
  have hc : p.coeff a = 0 := by
    simpa [coeff_homogeneousComponent, heq] using hz'
  exact (mem_support_iff.mp ha) hc
lemma topHomogeneousComponent_mul (p q : MvPolynomial σ K) :
    homogeneousComponent (p.totalDegree + q.totalDegree) (p*q) =
      homogeneousComponent p.totalDegree p * homogeneousComponent q.totalDegree q := by
  classical
  have hdecomp : p*q =
      (∑ i ∈ Finset.range (p.totalDegree+1), homogeneousComponent i p) *
      (∑ j ∈ Finset.range (q.totalDegree+1), homogeneousComponent j q) := by
    rw [sum_homogeneousComponent, sum_homogeneousComponent]
  rw [hdecomp]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum, map_sum]
  rw [Finset.sum_eq_single p.totalDegree]
  · rw [Finset.sum_eq_single q.totalDegree]
    · rw [homogeneousComponent_of_mem
        ((homogeneousComponent_isHomogeneous p.totalDegree p).mul
          (homogeneousComponent_isHomogeneous q.totalDegree q))]
      simp
    · intro j hj hne
      rw [homogeneousComponent_of_mem
        ((homogeneousComponent_isHomogeneous p.totalDegree p).mul
          (homogeneousComponent_isHomogeneous j q))]
      simp only [ite_eq_right_iff]
      intro h
      exfalso
      apply hne
      omega
    · simp
  · intro i hi hne
    apply Finset.sum_eq_zero
    intro j hj
    rw [homogeneousComponent_of_mem
      ((homogeneousComponent_isHomogeneous i p).mul
        (homogeneousComponent_isHomogeneous j q))]
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    have hne' : p.totalDegree + q.totalDegree ≠ i+j := by omega
    simp [hne']
  · simp
lemma degree_pos_of_nonzero_nonunit {p : MvPolynomial σ K} (hp : p ≠ 0)
    (hu : ¬ IsUnit p) : 0 < p.totalDegree := by
  by_contra hn
  have hz : p.totalDegree = 0 := by omega
  have heq := totalDegree_eq_zero_iff_eq_C.mp hz
  have hc : p.coeff 0 ≠ 0 := by
    intro hc
    apply hp
    rw [heq,hc,C_0]
  apply hu
  rw [heq]
  exact (isUnit_iff_ne_zero.mpr hc).map C
theorem exists_homogeneous_irreducible_factors (p : MvPolynomial σ K) {d : ℕ}
    (hp : p ≠ 0) (hhom : p.IsHomogeneous d) :
    ∃ L : Multiset (MvPolynomial σ K),
      (∀ P ∈ L, Irreducible P ∧ P.IsHomogeneous P.totalDegree) ∧ Associated L.prod p := by
  classical
  suffices H : ∀ n (p : MvPolynomial σ K), p.totalDegree = n → p ≠ 0 →
      p.IsHomogeneous n → ∃ L : Multiset (MvPolynomial σ K),
      (∀ P ∈ L, Irreducible P ∧ P.IsHomogeneous P.totalDegree) ∧ Associated L.prod p from
    H d p (hhom.totalDegree hp) hp hhom
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p hdeg hp hhom
    by_cases hu : IsUnit p
    · refine ⟨0, by simp, ?_⟩
      simpa using (associated_one_iff_isUnit.mpr hu).symm
    rcases irreducible_or_factor hu with hirr | ⟨a,b,hau,hbu,hab⟩
    · refine ⟨{p}, ?_, ?_⟩
      · intro P hP
        have heq : P = p := Multiset.mem_singleton.mp hP
        subst P
        exact ⟨hirr, by simpa only [hdeg] using hhom⟩
      · simp
    · have ha : a ≠ 0 := by intro h; simp [h] at hab; exact hp hab
      have hb : b ≠ 0 := by intro h; simp [h] at hab; exact hp hab
      have hsum : a.totalDegree+b.totalDegree = n := by
        rw [← totalDegree_mul_of_isDomain ha hb, ← hab, hdeg]
      have hapos := degree_pos_of_nonzero_nonunit ha hau
      have hbpos := degree_pos_of_nonzero_nonunit hb hbu
      let A := homogeneousComponent a.totalDegree a
      let B := homogeneousComponent b.totalDegree b
      have hA : A ≠ 0 := topHomogeneousComponent_ne_zero ha
      have hB : B ≠ 0 := topHomogeneousComponent_ne_zero hb
      have hAh : A.IsHomogeneous a.totalDegree := homogeneousComponent_isHomogeneous _ _
      have hBh : B.IsHomogeneous b.totalDegree := homogeneousComponent_isHomogeneous _ _
      have hprod : A*B = p := by
        change homogeneousComponent a.totalDegree a * homogeneousComponent b.totalDegree b = p
        rw [← topHomogeneousComponent_mul, ← hab, hsum,
          homogeneousComponent_of_mem hhom]
        simp
      obtain ⟨L,hL,hLp⟩ := ih a.totalDegree (by omega) A (hAh.totalDegree hA) hA hAh
      obtain ⟨M,hM,hMp⟩ := ih b.totalDegree (by omega) B (hBh.totalDegree hB) hB hBh
      refine ⟨L+M, ?_, ?_⟩
      · intro P hP
        exact (Multiset.mem_add.mp hP).elim (hL P) (hM P)
      · rw [Multiset.prod_add, ← hprod]
        exact hLp.mul_mul hMp
end Nagata.Workers.W30
end
section
namespace Nagata.Workers.W30
open MvPolynomial UniqueFactorizationMonoid
variable {σ K : Type*} [Field K]
lemma unit_polynomial_totalDegree (u : (MvPolynomial σ K)ˣ) :
    (u : MvPolynomial σ K).totalDegree = 0 := by
  have h := totalDegree_mul_of_isDomain u.ne_zero (u⁻¹).ne_zero
  simp only [← Units.val_mul, mul_inv_cancel, Units.val_one, totalDegree_one] at h
  omega
lemma homogeneous_of_associated {p q : MvPolynomial σ K} {d : ℕ}
    (hp : p.IsHomogeneous d) (h : Associated p q) : q.IsHomogeneous d := by
  obtain ⟨u,rfl⟩ := h
  have hu : (u : MvPolynomial σ K).IsHomogeneous 0 :=
    (totalDegree_zero_iff_isHomogeneous σ).mp (unit_polynomial_totalDegree u)
  simpa only [add_zero] using hp.mul hu
theorem factors_homogeneous {p : MvPolynomial σ K} {d : ℕ}
    (hp : p ≠ 0) (hhom : p.IsHomogeneous d) :
    ∀ f ∈ factors p, f.IsHomogeneous f.totalDegree := by
  classical
  obtain ⟨L,hL,hprod⟩ := exists_homogeneous_irreducible_factors p hp hhom
  have hrel : Multiset.Rel Associated (factors p) L :=
    factors_unique irreducible_of_factor (fun f hf => (hL f hf).1)
      ((factors_prod hp).trans hprod.symm)
  intro f hf
  obtain ⟨g,hg,hfg⟩ := Multiset.exists_mem_of_rel_of_mem hrel hf
  have hgHom := homogeneous_of_associated (hL g hg).2 hfg.symm
  have hf0 : f ≠ 0 := (prime_of_factor f hf).ne_zero
  simpa only [hgHom.totalDegree hf0] using hgHom
end Nagata.Workers.W30
end
section
namespace Nagata.Workers.W30
open MvPolynomial
local instance ddLocal642x269z0 {σ : Type*} {R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
variable {σ K : Type*} [Field K]
end Nagata.Workers.W30
end
section
namespace Nagata.Workers.W30
open MvPolynomial UniqueFactorizationMonoid
variable {σ K : Type*} [Field K]
lemma homogeneous_multiset_prod (L : Multiset (MvPolynomial σ K))
    (hL : ∀ f ∈ L, f.IsHomogeneous f.totalDegree) :
    L.prod.IsHomogeneous (L.map MvPolynomial.totalDegree).sum := by
  induction L using Multiset.induction_on with
  | empty => simpa using (isHomogeneous_one σ K)
  | @cons f L ih =>
    simpa only [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons] using
      (hL f (Multiset.mem_cons_self _ _)).mul
        (ih (fun g hg => hL g (Multiset.mem_cons_of_mem hg)))
theorem homogeneous_of_dvd {p f : MvPolynomial σ K} {d : ℕ}
    (hp : p ≠ 0) (hhom : p.IsHomogeneous d) (hf : f ∣ p) :
    f.IsHomogeneous f.totalDegree := by
  classical
  have hf0 : f ≠ 0 := by rintro rfl; exact hp (by simpa using hf)
  have hfac : ∀ a ∈ factors f, a.IsHomogeneous a.totalDegree := by
    intro a ha
    have hairr : Irreducible a := irreducible_of_factor a ha
    have hadvd : a ∣ p :=
      (Multiset.dvd_prod ha).trans ((factors_prod hf0).dvd.trans hf)
    obtain ⟨b,hb,hab⟩ := exists_mem_factors_of_dvd hp hairr hadvd
    have hah := homogeneous_of_associated (factors_homogeneous hp hhom b hb) hab.symm
    simpa only [hah.totalDegree hairr.ne_zero] using hah
  have hprod := homogeneous_multiset_prod (factors f) hfac
  have hfh := homogeneous_of_associated hprod (factors_prod hf0)
  simpa only [hfh.totalDegree hf0] using hfh
end Nagata.Workers.W30
end
end OAI
end

-- DistinctDistances.TrackB.NullHessianSupport
noncomputable section
namespace DistinctDistances.TrackB
noncomputable section
open scoped BigOperators
open LinearMap (BilinForm)
variable {K : Type*} [Field K] [Algebra ℂ K] [CharZero K]
theorem commuting_derivation_null_hessian_zero (r : ℕ)
    (δ : Fin r → Derivation ℂ K K) (ξ : Fin (r + r) → K) (ι : Fin r → Fin (r + r))
    (B : BilinForm K (Fin (r + r) → K)) (hB : B.Nondegenerate) (hSymm : B.IsSymm)
    (hBdiff : ∀ i x y, δ i (B x y) =
      B (fun l => δ i (x l)) y + B x (fun l => δ i (y l)))
    (hcomm : ∀ i j x, δ i (δ j x) = δ j (δ i x))
    (hcoords : ∀ i j, δ i (ξ (ι j)) = if i = j then 1 else 0)
    (hnull : ∀ i j, B (fun l => δ i (ξ l)) (fun l => δ j (ξ l)) = 0) :
    ∀ i j l, δ i (δ j (ξ l)) = 0 := by
  classical
  let t : Fin r → Fin (r + r) → K := fun i l => δ i (ξ l)
  let H : Fin r → Fin r → Fin (r + r) → K := fun i j l => δ i (δ j (ξ l))
  let S : Fin r → Fin r → Fin r → K := fun i j k => B (H i j) (t k)
  have hS : ∀ i j k, S i j k = S j i k := by
    intro i j k
    exact congrArg (fun x => B x (t k)) (funext fun l => hcomm i j (ξ l))
  have hdiff : ∀ i j k, S i j k + S i k j = 0 := by
    intro i j k
    have hd := congrArg (δ i) (hnull j k)
    rw [map_zero, hBdiff] at hd
    have hs : B (t j) (H i k) = B (H i k) (t j) := hSymm.eq _ _
    change B (H i j) (t k) + B (t j) (H i k) = 0 at hd
    rw [hs] at hd
    exact hd
  have hzero : ∀ i j k, S i j k = 0 := by
    intro i j k
    have e1 := hdiff i j k
    have e2 := hdiff j i k
    have e3 := hdiff k i j
    rw [hS j i k] at e2
    rw [hS k i j, hS k j i] at e3
    have htwo : (2 : K) * S i j k = 0 := by linear_combination e1 + e2 - e3
    exact (mul_eq_zero.mp htwo).resolve_left (by norm_num)
  let A : (Fin r → K) →ₗ[K] (Fin (r + r) → K) :=
    { toFun := fun c => ∑ i, c i • t i
      map_add' := by intro c d; simp [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := by intro a c; simp [Pi.smul_apply, smul_smul, Finset.smul_sum] }
  have hAcoords : ∀ c j, A c (ι j) = c j := by
    intro c j
    change (∑ i, c i • t i) (ι j) = c j
    simp [t, hcoords, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hAinj : Function.Injective A := by
    intro c d h
    funext j
    have hj := congrFun h (ι j)
    simpa only [hAcoords] using hj
  let L := LinearMap.range A
  have hLdim : Module.finrank K L = r := by
    rw [LinearMap.finrank_range_of_inj hAinj, Module.finrank_fin_fun]
  have hLle : L ≤ B.orthogonal L := by
    intro x hx
    apply B.mem_orthogonal_iff.mpr
    intro y hy
    obtain ⟨c, rfl⟩ := LinearMap.mem_range.mp hx
    obtain ⟨d, rfl⟩ := LinearMap.mem_range.mp hy
    change B (∑ i, d i • t i) (∑ j, c j • t j) = 0
    simp [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, t, hnull]
  have hLorth : L = B.orthogonal L := by
    apply Submodule.eq_of_le_of_finrank_eq hLle
    rw [B.finrank_orthogonal hB, Module.finrank_fin_fun, hLdim]
    omega
  intro i j l
  have hHL : H i j ∈ L := by
    rw [hLorth]
    apply B.mem_orthogonal_iff.mpr
    intro x hx
    obtain ⟨c, rfl⟩ := LinearMap.mem_range.mp hx
    change B (∑ k, c k • t k) (H i j) = 0
    have hz : ∀ k, B (t k) (H i j) = 0 := by
      intro k
      rw [hSymm.eq]
      exact hzero i j k
    simp [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, hz]
  obtain ⟨c, hc⟩ := LinearMap.mem_range.mp hHL
  have hc0 : c = 0 := by
    funext k
    have heq := congrFun hc (ι k)
    rw [hAcoords] at heq
    change c k = δ i (δ j (ξ (ι k))) at heq
    rw [hcoords] at heq
    split_ifs at heq <;> simpa using heq
  have hH0 : H i j = 0 := by rw [← hc, hc0, map_zero]
  exact congrFun hH0 l
end
end DistinctDistances.TrackB
end
