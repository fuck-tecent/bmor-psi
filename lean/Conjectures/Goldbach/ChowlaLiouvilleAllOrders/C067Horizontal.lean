import Mathlib
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C063StepDrop
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C064Vertical

/- Ordinary Chowla correlations of all orders, by Vlado Vojdanovski and Codex.
Adapted from https://github.com/Vlado-V/ordinary-chowla at
eb022d3b81880c295389e55757edebb56e03eb8d under Apache-2.0, see LICENSE.
This 4.36 port regroups the files, revises names, instances and proofs, and
uses the half-plane theorem from the pinned Dirichlet GRH development. -/

-- Chowla.Freeze.Basic
/-! # Univariate polynomial orbits and frozen samples -/

noncomputable section

noncomputable section
open OAI.Erdos3 Finset
open scoped TensorProduct BigOperators

namespace Chowla.Freeze

abbrev wt (_i : Unit) : ℕ := 1

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  (D : RationalFilteredNilmanifold L s d)

abbrev Poly := (D.filtration.realification.adaptedPolynomialFiltration wt).Group

/-- Integer values, viewed as a homomorphism on adapted logarithms. -/
def valAt (i : ℕ) : Poly D →* D.RealGroup :=
  (D.filtration.realification.polynomialOrbitEval wt (fun _ => (i:ℤ))).comp
    (D.filtration.realification.polynomialOrbitCoordinates wt).symm.toMonoidHom

def Bounded (a : D.RealGroup) (V : ℝ) : Prop :=
  ∀ i, |(D.basis.baseChange ℝ).repr a.coord i| ≤ V

def Rational (r : D.RealGroup) (V : ℝ) : Prop :=
  ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ V ∧
    (D.basis.baseChange ℝ).equivFun r.coord ∈ realDenominatorGrid q

def sample (Φ : D.Space → ℂ) (b : Poly D) (a₀ r₀ : D.RealGroup) (i : ℕ) : ℂ :=
  Φ (QuotientGroup.mk (a₀ * valAt D i b * r₀))

def Weighted (Φ : D.Space → ℂ) (b : Poly D) (H : ℝ) (ℓ : ℕ) (V : ℝ)
    (w : ℕ → ℂ) : Prop :=
  ∃ a₀ r₀ : D.RealGroup, Bounded D a₀ V ∧ Bounded D r₀ V ∧ Rational D r₀ V ∧
    ∃ a t n : ℕ, 0 < t ∧ (t:ℝ) ≤ V ∧ 0 < n ∧ a + t*(n-1) < ℓ ∧ H/V ≤ n ∧
      V⁻¹ ≤ ‖𝔼 j ∈ range n, w (a + t*j) * sample D Φ b a₀ r₀ (a + t*j)‖

variable {D}
variable [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

def Conclusion (T : D.Niltest wt) (b : Poly D) (H : ℝ) (ℓ : ℕ) (V : ℝ) : Prop :=
  ∃ a₀ r₀ : D.RealGroup, Bounded D a₀ V ∧ Bounded D r₀ V ∧ Rational D r₀ V ∧
    ∃ a t n : ℕ, 0 < t ∧ (t:ℝ) ≤ V ∧ 0 < n ∧ a + t*(n-1) < ℓ ∧ H/V ≤ n ∧
      V⁻¹ ≤ ‖𝔼 j ∈ range n, sample D T.observable b a₀ r₀ (a + t*j)‖

theorem unweighted {T : D.Niltest wt} {b : Poly D} {H V : ℝ} {ℓ : ℕ}
    (hw : Weighted D T.observable b H ℓ V (fun _ => 1)) :
    Conclusion T b H ℓ V := by
  simpa only [Weighted,Conclusion,one_mul] using hw

end Chowla.Freeze
end
end

-- Chowla.Freeze.Coordinates
/-! # Scalar coordinates on a long observation interval

When a polynomial is slow at scale H, passing to an observation window
of length up to exp(p) H costs one exponential factor per degree.
-/

noncomputable section

noncomputable section
open OAI.Erdos3 OAI.Erdos3.VectorPolynomial Finset
open scoped TensorProduct BigOperators

namespace Chowla.Freeze
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  (D : RationalFilteredNilmanifold L s d)

def coord (g : Poly D) (k : Fin d) : MvPolynomial Unit ℝ :=
  coordinate (((D.basis.baseChange ℝ).coord k).toAddMonoidHom)
    (g.coord : VectorPolynomial Unit ℚ (ℝ ⊗[ℚ] L))

lemma coord_degree (g : Poly D) (k : Fin d) : (coord D g k).totalDegree ≤ s :=
  (degreeLE_one_iff_basis_totalDegree (D.basis.baseChange ℝ) s _).mp
    ((D.filtration.realification.polynomialOrbitCoordinates wt).symm g).degreeLE k

lemma coord_value (g : Poly D) (k : Fin d) (x : ℕ) :
    (D.basis.baseChange ℝ).repr (valAt D x g).coord k =
      MvPolynomial.eval (fun _ => (x:ℝ)) (coord D g k) := by
  let G : VectorPolynomial Unit ℚ (ℝ ⊗[ℚ] L) := g.coord.val
  have he : eval₂ (fun _ : Unit => (x:ℝ)) G = eval (fun _ => ((x:ℤ):ℚ)) G := by
    simpa only [map_natCast,Int.cast_natCast] using
      eval₂_algebraMap (S := ℝ) (fun _ => ((x:ℤ):ℚ)) G
  change (D.basis.baseChange ℝ).coord k (eval (fun _ => ((x:ℤ):ℚ)) G) = _
  rw [← he,coordinate_eval₂]
  rfl

def terms (s : ℕ) : ℕ := (s+1) * 2^s

lemma coord_count (g : Poly D) (k : Fin d) : (coord D g k).support.card ≤ terms s := by
  simpa only [Fintype.card_unit,terms,one_add_one_eq_two] using
    polynomial_support_card_le _ (coord_degree D g k)

private lemma scale (a : ℝ) (α : Unit →₀ ℕ) :
    monomialScale (fun _ => a) α = a ^ Finsupp.weight wt α := by
  classical
  simp only [monomialScale, Finsupp.prod,prod_pow_eq_pow_sum,
    Finsupp.weight_apply,Finsupp.sum,smul_eq_mul,wt,mul_one]

variable {D} {H N p δ : ℝ} {g : Poly D}

lemma rescale (hp : 0 ≤ p) (hH : 0 < H) (hN : 0 < N) (hNH : N ≤ Real.exp p * H)
    (hg : D.filtration.PolynomialSlowBound D.basis wt (fun _ => H) (Real.exp p) g)
    (α : Unit →₀ ℕ) (k : Fin d) :
    |(coord D g k).coeff α| ≤
      Real.exp (p + s * p) / monomialScale (fun _ => N) α := by
  rw [coord, coeff_coordinate]
  by_cases h : s < Finsupp.weight wt α
  · have hz : coefficients (g.coord : VectorPolynomial Unit ℚ (ℝ ⊗[ℚ] L)) α = 0 :=
      ((D.filtration.realification.polynomialOrbitCoordinates wt).symm g).degreeLE α h
    rw [hz,map_zero,abs_zero,scale]
    positivity
  apply (hg α k).trans
  apply (div_le_div_iff₀
    (monomialScale_pos (fun _ => H) (fun _ => hH) α)
    (monomialScale_pos (fun _ => N) (fun _ => hN) α)).mpr
  rw [scale,scale,Real.exp_add,Real.exp_nat_mul,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  refine (pow_le_pow_left₀ hN.le hNH _).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (Real.one_le_exp hp)
    (le_of_not_gt h)) (by positivity)

lemma slow_size (hp : 0 ≤ p) (hH : 0 < H) (hN : 0 < N) (hNH : N ≤ Real.exp p * H)
    (hg : D.filtration.PolynomialSlowBound D.basis wt (fun _ => H) (Real.exp p) g)
    {x : ℕ} (hx : (x:ℝ) ≤ N) :
    Bounded D (valAt D x g) (terms s * Real.exp (p + s*p)) := by
  intro k
  rw [coord_value]
  have hv : ∀ _i : Unit, |(x:ℝ)| ≤ N := fun _ => (abs_of_nonneg (Nat.cast_nonneg x)).trans_le hx
  exact (abs_eval_le_scaled_box_bound _ _ _ (fun _ => hN) (Real.exp_pos _).le
    (fun α => rescale hp hH hN hNH hg α k) hv).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (coord_count D g k)) (Real.exp_pos _).le)

lemma slow_difference (hp : 0 ≤ p) (hH : 0 < H) (hN : 0 < N) (hNH : N ≤ Real.exp p * H)
    (hg : D.filtration.PolynomialSlowBound D.basis wt (fun _ => H) (Real.exp p) g)
    {x y : ℕ} (hx : (x:ℝ) ≤ N) (hy : (y:ℝ) ≤ N) (hδ : 0 ≤ δ)
    (hxy : |(x:ℝ)-y| ≤ N*δ) (k : Fin d) :
    |(D.basis.baseChange ℝ).repr (valAt D x g).coord k -
      (D.basis.baseChange ℝ).repr (valAt D y g).coord k| ≤
      terms s * Real.exp (p+s*p) * s * δ := by
  rw [coord_value,coord_value]
  have hv : ∀ _i : Unit, |(x:ℝ)| ≤ N := fun _ => (abs_of_nonneg (Nat.cast_nonneg x)).trans_le hx
  have hw : ∀ _i : Unit, |(y:ℝ)| ≤ N := fun _ => (abs_of_nonneg (Nat.cast_nonneg y)).trans_le hy
  have hu := abs_eval_sub_eval_scaled_box_bound _ _ _ _ (fun _ => hN) (Real.exp_pos _).le hδ
    (fun α => rescale hp hH hN hNH hg α k) hv hw (fun _ => hxy) (coord_degree D g k)
  rw [Fintype.card_unit,Nat.cast_one,mul_one] at hu
  exact hu.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (coord_count D g k)) (Real.exp_pos _).le)
    (Nat.cast_nonneg s)) hδ)

end Chowla.Freeze
end
end

-- Chowla.Freeze.Transfer
/-! # Retaining an arbitrary weighted signal during freezing -/

noncomputable section

noncomputable section
open OAI.Erdos3 OAI.Erdos3.NilpotentLieBCHGroup Finset
open scoped TensorProduct NNReal BigOperators

namespace Chowla.Freeze

theorem limits (a b c : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
      ∃ B : ℝ, 1 ≤ B ∧ Real.exp p ≤ B ∧
        Real.exp p * Real.exp ((p+a)^a) ≤ B ∧
        Real.exp ((p+a)^a) ≤ B ∧ Real.exp ((p+b)^b) ≤ B ∧
        Real.exp ((p+c)^c) ≤ B ∧ 8*B^4 ≤ Real.exp ((p+C)^C) := by
  let X : Polynomial ℕ := Polynomial.X
  let U := X+(X+Polynomial.C a)^a+(X+Polynomial.C b)^b+(X+Polynomial.C c)^c
  obtain ⟨C,hC,hbudget⟩ := exists_natPolynomial_eval_budget (8+4*U)
  refine ⟨C,hC,fun p hp => ?_⟩
  let u := p+(p+a)^a+(p+b)^b+(p+c)^c
  have ha : 0 ≤ (p+a)^a := by positivity
  have hb : 0 ≤ (p+b)^b := by positivity
  have hc : 0 ≤ (p+c)^c := by positivity
  have hs : 8+4*u ≤ (p+C)^C := by
    simpa [U,X,u,Polynomial.eval₂_pow] using hbudget p hp
  refine ⟨Real.exp u,Real.one_le_exp (by unfold u; linarith),
    Real.exp_le_exp.mpr (by unfold u; linarith),?_,
    Real.exp_le_exp.mpr (by unfold u; linarith),
    Real.exp_le_exp.mpr (by unfold u; linarith),
    Real.exp_le_exp.mpr (by unfold u; linarith),?_⟩
  · rw [← Real.exp_add,Real.exp_le_exp]
    unfold u
    linarith
  have h8 : 8 ≤ Real.exp 8 := by linarith [Real.add_one_le_exp 8]
  refine (mul_le_mul_of_nonneg_right h8 (pow_nonneg (Real.exp_pos u).le 4)).trans ?_
  rw [← Real.exp_nat_mul,← Real.exp_add]
  exact Real.exp_le_exp.mpr (by norm_num; exact hs)

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  (D : RationalFilteredNilmanifold L s d)

lemma dist_change (a a₀ b r r₀ : D.RealGroup)
    (hr : (QuotientGroup.mk r : D.Space) = QuotientGroup.mk r₀) :
    letI := D.metricSpace
    letI := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
      (D.basis.baseChange ℝ)
    dist (QuotientGroup.mk (a * b * r) : D.Space)
      (QuotientGroup.mk (a₀ * b * r₀)) ≤ dist a a₀ := by
  let := D.metricSpace
  let := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
    (D.basis.baseChange ℝ)
  have he := congrArg (fun x : D.Space => (a*b) • x) hr
  change (QuotientGroup.mk (a*b*r) : D.Space) = QuotientGroup.mk (a*b*r₀) at he
  rw [he,mul_assoc,mul_assoc]
  let y : D.Space := QuotientGroup.mk (b*r₀)
  have hL : LipschitzWith 1 (fun z : D.RealGroup => z • y) :=
    quotientMetricSpace_lipschitz_orbit (D.basis.baseChange ℝ) D.realLattice
      D.realLattice_closed_discrete.1 y
  change dist (a • y) (a₀ • y) ≤ dist a a₀
  simpa only [NNReal.coe_one,one_mul] using hL.dist_le_mul a a₀

variable {D} {H B V : ℝ} {ℓ t : ℕ}

theorem weighted_of_bounds (T : D.Niltest wt) (E b R : Poly D) (w : ℕ → ℂ)
    (hw : ∀ i < ℓ, ‖w i‖ ≤ 1)
    (hfac : ∀ i < ℓ, T.eval (fun _ => i) =
      sample D T.observable b (valAt D i E) (valAt D i R) i)
    (hB : 1 ≤ B) (hV : 8*B^4 ≤ V) (hH : V ≤ H) (hℓ : H ≤ ℓ*B)
    (hsig : B⁻¹ ≤ ‖𝔼 j ∈ range ℓ, w j * T.eval (fun _ => j)‖)
    (ht : 0 < t) (htB : (t:ℝ) ≤ B)
    (hs : ∀ a < ℓ, Bounded D (valAt D a E) V)
    (hd : ∀ x < ℓ, ∀ y < ℓ, ∀ δ : ℝ, 0 ≤ δ → |(x:ℝ)-y| ≤ ℓ*δ →
      letI := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
        (D.basis.baseChange ℝ)
      (T.lipBound:ℝ)*dist (valAt D x E) (valAt D y E) ≤ B*δ)
    (hr : ∀ a < ℓ, ∃ r : D.RealGroup, Bounded D r V ∧ Rational D r V ∧
      ∀ j : ℕ, (QuotientGroup.mk (valAt D (a+t*j) R) : D.Space) = QuotientGroup.mk r) :
    Weighted D T.observable b H ℓ V w := by
  have h2 := big hB hV
  obtain ⟨a,n,h⟩ := exists_cell ht htB hB hV hH hℓ hsig
  obtain ⟨r,hbr,hqr,hper⟩ := hr a h.start
  refine ⟨valAt D a E,r,hs _ h.start,hbr,hqr,a,t,n,ht,
    htB.trans (by linarith),h.pos,h.last,h.long,h.retain hB h2 ?_⟩
  intro j hj
  let := D.metricSpace
  let := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
    (D.basis.baseChange ℝ)
  have hj' := h.lt hj
  rw [hfac _ hj',← mul_sub,norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (hw _ hj')).trans ?_
  rw [sample,sample,← dist_eq_norm]
  refine (T.lipschitz.dist_le_mul _ _).trans ?_
  exact (mul_le_mul_of_nonneg_left
    (dist_change D _ _ _ _ _ (hper j)) T.lipBound.coe_nonneg).trans
      (hd _ hj' _ h.start _ (by positivity) (h.distance hj))

end Chowla.Freeze
end
end

-- Chowla.Freeze.Grid
/-! # Integer arguments of a rational vector polynomial -/

noncomputable section

noncomputable section
open OAI.Erdos3 OAI.Erdos3.VectorPolynomial Finset
open scoped TensorProduct BigOperators

namespace Chowla.Freeze
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d q : ℕ}
  {D : RationalFilteredNilmanifold L s d} {g : Poly D}

lemma grid_coeff (hg : D.filtration.PolynomialRationalGrid D.basis wt q g)
    (k : Fin d) (α : Unit →₀ ℕ) :
    ∃ u : ℤ, (u:ℝ) = (q:ℝ)*(coord D g k).coeff α := by
  obtain ⟨a,ha⟩ := hg
  refine ⟨a (α,k),?_⟩
  rw [coord,coeff_coordinate]
  exact congrFun ha (α,k)

lemma grid_value (hg : D.filtration.PolynomialRationalGrid D.basis wt q g) (x : ℕ) :
    (D.basis.baseChange ℝ).equivFun (valAt D x g).coord ∈ realDenominatorGrid q := by
  classical
  choose a ha using grid_coeff hg
  refine ⟨fun k => ∑ α ∈ (coord D g k).support, a k α * (x:ℤ) ^ α (),?_⟩
  funext k
  change (((∑ α ∈ (coord D g k).support, a k α * (x:ℤ)^α ()):ℤ):ℝ) =
    (q:ℝ)*(D.basis.baseChange ℝ).repr (valAt D x g).coord k
  rw [coord_value,MvPolynomial.eval_eq',mul_sum]
  simp only [Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_natCast,Fintype.prod_unique]
  refine sum_congr rfl (fun α _ => ?_)
  rw [ha k α]
  ring

lemma coord_rational (hq : 0 < q) (hg : D.filtration.PolynomialRationalGrid D.basis wt q g)
    (k : Fin d) :
    ∃ P : MvPolynomial Unit ℚ, P.totalDegree ≤ s ∧ (∀ α, (P.coeff α).den ∣ q) ∧
      P.map (algebraMap ℚ ℝ) = coord D g k := by
  classical
  choose u hu using grid_coeff hg k
  let P := ∑ α ∈ (coord D g k).support, MvPolynomial.monomial α ((u α : ℚ) / q)
  have hcoeff (α : Unit →₀ ℕ) :
      P.coeff α = if α ∈ (coord D g k).support then (u α:ℚ)/q else 0 := by
    simp [P,MvPolynomial.coeff_monomial]
  have heq : P.map (algebraMap ℚ ℝ) = coord D g k := by
    ext α
    rw [MvPolynomial.coeff_map,hcoeff]
    split_ifs with h
    · rw [map_div₀,map_intCast,map_natCast]
      exact (div_eq_iff (Nat.cast_ne_zero.mpr hq.ne')).mpr
        ((hu α).trans (mul_comm _ _))
    · rw [map_zero,MvPolynomial.notMem_support_iff.mp h]
  refine ⟨P,?_,?_,heq⟩
  · have ht := coord_degree D g k
    rw [← heq,MvPolynomial.totalDegree,
      MvPolynomial.support_map_of_injective _ (algebraMap ℚ ℝ).injective] at ht
    exact ht
  intro α
  rw [hcoeff]
  split_ifs
  · have hd := Rat.den_dvd (u α) (q:ℤ)
    rw [Rat.divInt_eq_div,Int.cast_natCast] at hd
    exact Int.natCast_dvd_natCast.mp hd
  · simp

end Chowla.Freeze
end
end

-- Chowla.Freeze.Maps
/-! # Quantitative maps on the common lattice cover -/

noncomputable section

noncomputable section
open OAI.Erdos3 OAI.Erdos3.NilpotentLieBCHGroup
open scoped TensorProduct NNReal

namespace Chowla.Freeze

variable {K L : Type*} [LieRing K] [LieAlgebra ℚ K] [LieRing L] [LieAlgebra ℚ L]
  [TopologicalSpace (ℝ ⊗[ℚ] K)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] K)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] K)] [T2Space (ℝ ⊗[ℚ] K)]
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {s d e : ℕ} (E : RationalFilteredNilmanifold K s e) (D : RationalFilteredNilmanifold L s d)
  (ι : K →ₗ⁅ℚ⁆ L)

abbrev incl : E.RealGroup →* D.RealGroup :=
  realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
    (hM := D.filtration.lowerCentralSeries_eq_bot) ι

def Compatible (q : ℕ) : Prop :=
  ∀ r : D.RealGroup, (D.basis.baseChange ℝ).equivFun r.coord ∈ realDenominatorGrid q →
    ∀ x ∈ E.realLattice, r⁻¹ * incl E D ι x * r ∈ D.realLattice

def Maps (q : ℕ) (U V : ℝ) : Prop :=
  ∀ a r : D.RealGroup, Bounded D a U →
    (D.basis.baseChange ℝ).equivFun r.coord ∈ realDenominatorGrid q →
      ∃ f : E.Space → D.Space,
        (letI := E.metricSpace
         letI := D.metricSpace
         ∀ x y, dist (f x) (f y) ≤ V * dist x y) ∧
        ∀ x : E.RealGroup, f (QuotientGroup.mk x) = QuotientGroup.mk (a * incl E D ι x * r)

theorem exists_maps (s k : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {K L : Type*} [LieRing K] [LieAlgebra ℚ K] [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] K)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] K)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] K)] [T2Space (ℝ ⊗[ℚ] K)]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d e : ℕ} (E : RationalFilteredNilmanifold K s e) (D : RationalFilteredNilmanifold L s d)
      (ι : K →ₗ⁅ℚ⁆ L) (p : ℝ), 0 ≤ p → (e:ℝ) ≤ p → D.GeometryComplexityLE p →
      (∀ i j, rationalLogHeight (D.basis.repr (ι (E.basis j)) i) ≤ p) →
      ∀ q : ℕ, Compatible E D ι q →
      Maps E D ι q (Real.exp ((p+k)^k)) (Real.exp ((p+C)^C)) := by
  obtain ⟨a,_,hleft⟩ := exists_uniform_left_lipschitz_exp_bound s k
  let T : Polynomial ℕ := Polynomial.X + 1 + Polynomial.C k
  obtain ⟨C,hC,hbudget⟩ := exists_natPolynomial_eval_budget
    ((T + Polynomial.C a)^a + (T+2)^2)
  refine ⟨C,hC,?_⟩
  intro K L _ _ _ _ _ _ _ _ _ _ _ _ d e E D ι p hp he hD hι q hq
  let t := p + 1 + k
  have ht1 : p+1 ≤ t := le_add_of_nonneg_right (Nat.cast_nonneg k)
  have hpt : p ≤ t := (le_add_of_nonneg_right zero_le_one).trans ht1
  have ht := hp.trans hpt
  have hs : (t+a)^a + (t+2)^2 ≤ (p+C)^C := by
    simpa [T,t,Polynomial.eval₂_pow] using hbudget p hp
  have hH := (ceil_exp_le_exp_add_one hp).trans (Real.exp_le_exp.mpr ht1)
  have he' : (Fintype.card (Fin e):ℝ) ≤ t := by simpa only [Fintype.card_fin] using he.trans hpt
  have hd' : (Fintype.card (Fin d):ℝ) ≤ t := by simpa only [Fintype.card_fin] using hD.1.trans hpt
  let := rightMetricSpace (hnil := E.filtration.realification.lowerCentralSeries_eq_bot)
    (E.basis.baseChange ℝ)
  let := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
    (D.basis.baseChange ℝ)
  obtain ⟨A,_,ha,hA⟩ := hleft (D.basis.baseChange ℝ) (lieStructureConstants D.basis)
    ⌈Real.exp p⌉₊ t D.filtration.realification.lowerCentralSeries_eq_bot
    (fun i j k => (realLieBasis_structure D.basis i j k).symm)
    ht hd' hH (fun i j k => rationalHeightLE_ceil_exp (hD.2.2.1 i j k))
  obtain ⟨B,_,hb,hB⟩ := exists_realificationMap_lipschitz_exp_bound
    (hnil := E.filtration.lowerCentralSeries_eq_bot) (hM := D.filtration.lowerCentralSeries_eq_bot)
    E.basis D.basis ι ⌈Real.exp p⌉₊ ht he' hd' hH (fun i j => rationalHeightLE_ceil_exp (hι i j))
  have hAB : ((A*B:ℝ≥0):ℝ) ≤ Real.exp ((p+C)^C) := by
    refine (mul_le_mul ha hb B.coe_nonneg (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr hs
  intro x r hx hr
  have hx' := hA x (fun i => (hx i).trans
    (Real.exp_le_exp.mpr (pow_le_pow_left₀ (by positivity) (by unfold t; linarith) _)))
  let : FiniteDimensional ℝ (ℝ ⊗[ℚ] K) := (E.basis.baseChange ℝ).finiteDimensional_of_finite
  let : FiniteDimensional ℝ (ℝ ⊗[ℚ] L) := (D.basis.baseChange ℝ).finiteDimensional_of_finite
  let := rightMetricSpace_isIsometricSMul
    (hnil := E.filtration.realification.lowerCentralSeries_eq_bot) (E.basis.baseChange ℝ)
  let := rightMetricSpace_isIsometricSMul
    (hnil := D.filtration.realification.lowerCentralSeries_eq_bot) (D.basis.baseChange ℝ)
  let f := frozenCosetMap E.realLattice D.realLattice (incl E D ι) x r (hq r hr)
  let := E.metricSpace
  let := D.metricSpace
  have hf : LipschitzWith (A*B) f :=
    lipschitz_frozenCosetMap E.realLattice D.realLattice E.realLattice_closed_discrete.1
      D.realLattice_closed_discrete.1 _ x r (hq r hr) hB hx'
  exact ⟨f,fun y z => (hf.dist_le_mul y z).trans (mul_le_mul_of_nonneg_right hAB dist_nonneg),
    fun _ => rfl⟩

end Chowla.Freeze
end
end

-- Chowla.Freeze.Slow
/-! # Metric estimates for the left polynomial factor -/

noncomputable section

noncomputable section
open OAI.Erdos3 OAI.Erdos3.NilpotentLieBCHGroup
open scoped TensorProduct NNReal

namespace Chowla.Freeze

private def cost (s : ℕ) (p : ℝ) : ℝ :=
  p + 1 + (p+s*p) + (terms s:ℝ) + s

private lemma cost_bounds (s : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    p+1 ≤ cost s p ∧
    (terms s:ℝ)*Real.exp (p+s*p) ≤ Real.exp (cost s p) ∧
    (terms s:ℝ)*Real.exp (p+s*p)*s ≤ Real.exp (cost s p) := by
  have ht : (terms s:ℝ) ≤ Real.exp (terms s) := by linarith [Real.add_one_le_exp (terms s)]
  have hs : (s:ℝ) ≤ Real.exp s := by linarith [Real.add_one_le_exp s]
  have hu := mul_le_mul_of_nonneg_right ht (Real.exp_pos (p+s*p)).le
  have hsp : 0 ≤ (s:ℝ)*p := by positivity
  unfold cost
  refine ⟨by linarith [Nat.cast_nonneg (α := ℝ) (terms s),Nat.cast_nonneg (α := ℝ) s],
    hu.trans ?_,(mul_le_mul hu hs (Nat.cast_nonneg s) (by positivity)).trans ?_⟩
  · rw [← Real.exp_add, Real.exp_le_exp]
    linarith [Nat.cast_nonneg (α := ℝ) s]
  · rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    linarith

theorem exists_slow (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type*} [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d : ℕ} (D : RationalFilteredNilmanifold L s d)
      (p H N : ℝ), 0 ≤ p → D.GeometryComplexityLE p → 0 < H → 0 < N →
      N ≤ Real.exp p * H → ∀ E : Poly D,
      D.filtration.PolynomialSlowBound D.basis wt (fun _ => H) (Real.exp p) E →
      (∀ x : ℕ, (x:ℝ) ≤ N → Bounded D (valAt D x E) (Real.exp ((p+C)^C))) ∧
      ∀ x y : ℕ, (x:ℝ) ≤ N → (y:ℝ) ≤ N → ∀ δ : ℝ, 0 ≤ δ → |(x:ℝ)-y| ≤ N*δ →
        letI := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
          (D.basis.baseChange ℝ)
        dist (valAt D x E) (valAt D y E) ≤ Real.exp ((p+C)^C)*δ := by
  obtain ⟨a,_,hbch⟩ := exists_bchBoxMetricConstant_exp_bound s 1
  let X : Polynomial ℕ := Polynomial.X
  let U := X + 1 + (X + Polynomial.C s * X) + Polynomial.C (terms s) + Polynomial.C s
  obtain ⟨C,hC,hbudget⟩ := exists_natPolynomial_eval_budget (U + (U + Polynomial.C a)^a)
  refine ⟨C,hC,?_⟩
  intro L _ _ _ _ _ _ d D p H N hp hD hH hN hNH E hE
  let u := cost s p
  obtain ⟨hu,hsize,hdiff⟩ := cost_bounds s hp
  have hpu : p ≤ u := (le_add_of_nonneg_right zero_le_one).trans hu
  have hup := hp.trans hpu
  have htotal : u + (u+a)^a ≤ (p+C)^C := by
    simpa [U,X,u,cost,Polynomial.eval₂_pow] using hbudget p hp
  let B : ℝ≥0 := ⟨Real.exp u,(Real.exp_pos _).le⟩
  have hB : 1 ≤ B := Real.one_le_exp hup
  have hx (x : ℕ) (h : (x:ℝ) ≤ N) : Bounded D (valAt D x E) B :=
    fun k => (slow_size hp hH hN hNH hE h k).trans hsize
  have hb := hbch d ⌈Real.exp p⌉₊ B u hup (hD.1.trans hpu)
    ((ceil_exp_le_exp_add_one hp).trans (Real.exp_le_exp.mpr hu))
    (by rw [pow_one]; exact Real.exp_le_exp.mpr (by linarith : u ≤ u+2))
  constructor
  · intro x h k
    exact (hx x h k).trans (Real.exp_le_exp.mpr
      ((le_add_of_nonneg_right (by positivity : 0 ≤ (u+a)^a)).trans htotal))
  intro x y hxn hyn δ hδ hxy
  have h := dist_le_bchBoxMetricConstant (D.basis.baseChange ℝ) (lieStructureConstants D.basis)
    (fun i j k => (realLieBasis_structure D.basis i j k).symm)
    (fun i j k => rationalHeightLE_ceil_exp (hD.2.2.1 i j k)) B hB
    (mul_nonneg (Real.exp_pos u).le hδ) (valAt D x E) (valAt D y E) (hx _ hxn) (hx _ hyn)
    (fun i => (slow_difference hp hH hN hNH hE hxn hyn hδ hxy i).trans
      (mul_le_mul_of_nonneg_right hdiff hδ))
  rw [Fintype.card_fin,← mul_assoc] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ hδ)
  refine (mul_le_mul_of_nonneg_right hb (Real.exp_pos u).le).trans ?_
  rw [← Real.exp_add,add_comm _ u]
  exact Real.exp_le_exp.mpr htotal

end Chowla.Freeze
end
end

-- Chowla.Freeze.Period
/-! # A common period for rational right factors -/

noncomputable section

noncomputable section
open OAI.Erdos3

namespace Chowla.Freeze
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d q : ℕ}
  (D : RationalFilteredNilmanifold L s d)

def period (q : ℕ) := uniformPolynomialBCHPeriod (σ := Unit) D.basis s s D.grid q

lemma periodic {g : Poly D} (hq : 0 < q)
    (hg : D.filtration.PolynomialRationalGrid D.basis wt q g)
    (x y : ℕ) (hxy : x % period D q = y % period D q) :
    (QuotientGroup.mk (valAt D x g) : D.Space) = QuotientGroup.mk (valAt D y g) := by
  classical
  choose P hdeg hden hcast using coord_rational hq hg
  have he (n : ℕ) : realPolynomialBCHMap
      (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
      (D.basis.baseChange ℝ) P (fun _ => (((n:ℤ):ℝ))) = valAt D n g := by
    apply NilpotentLieBCHGroup.ext
    apply (D.basis.baseChange ℝ).equivFun.injective
    rw [realPolynomialBCHMap_coordinates]
    funext k
    rw [Int.cast_natCast]
    change MvPolynomial.aeval (fun _ => (n:ℝ)) (P k) =
      (D.basis.baseChange ℝ).repr (valAt D n g).coord k
    rw [coord_value,← hcast k,MvPolynomial.eval_map]
    rfl
  rw [← he x,← he y]
  exact (realPolynomialBCHMap_uniform_cosets D.basis D.filtration.lowerCentralSeries_eq_bot
    D.lattice s D.grid q P hdeg hden D.inner_grid (fun _ => (x:ℤ)) (fun _ => (y:ℤ))
      (fun _ => Nat.modEq_iff_dvd.mp (show y ≡ x [MOD period D q] from hxy.symm))).1

theorem exists_period (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type*} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      (D : RationalFilteredNilmanifold L s d) (p : ℝ), 1 ≤ p → D.GeometryComplexityLE p →
      ∀ q : ℕ, 0 < q → (q:ℝ) ≤ Real.exp p →
        ∃ t : ℕ, 0 < t ∧ (t:ℝ) ≤ Real.exp ((p+C)^C) ∧ ∀ g : Poly D,
          D.filtration.PolynomialRationalGrid D.basis wt q g → ∀ x y : ℕ, x % t = y % t →
          (QuotientGroup.mk (valAt D x g) : D.Space) = QuotientGroup.mk (valAt D y g) := by
  obtain ⟨a,_,hper⟩ := exists_uniformPolynomialBCHPeriod_exp_bound s s
  obtain ⟨C,hC,hbudget⟩ := exists_natPolynomial_eval_budget
    ((Polynomial.X+1+Polynomial.C a)^a)
  refine ⟨C,hC,?_⟩
  intro L _ _ d D p hp hD q hq hqp
  refine ⟨period D q, uniformPolynomialBCHPeriod_pos D.basis s s D.grid q D.grid_pos hq,
    ?_, fun _ hg => periodic D hq hg⟩
  have hp0 := zero_le_one.trans hp
  have hp1 : p ≤ p+1 := le_add_of_nonneg_right zero_le_one
  have h1 := Real.exp_le_exp.mpr hp1
  refine (hper (σ := Unit) D.basis D.grid ⌈Real.exp p⌉₊ q (p+1) (hp0.trans hp1)
    (by simpa only [Fintype.card_fin] using hD.1.trans hp1)
    (by simpa only [Fintype.card_unit,Nat.cast_one] using hp.trans hp1)
    (ceil_exp_le_exp_add_one hp0) (hD.2.1.trans h1) (hqp.trans h1)
    (fun i j k => rationalHeightLE_ceil_exp (hD.2.2.1 i j k))).trans (Real.exp_le_exp.mpr ?_)
  simpa [Polynomial.eval₂_pow] using hbudget p hp0

end Chowla.Freeze
end
end

-- Chowla.Freeze.Distortion
/-! # Time-dependent maps between intrinsic orbit problems -/

noncomputable section

noncomputable section
open OAI.Erdos3 OAI.Erdos3.NilpotentLieBCHGroup
open scoped TensorProduct

namespace Chowla.Freeze

variable {K L : Type*} [LieRing K] [LieAlgebra ℚ K] [LieRing L] [LieAlgebra ℚ L]
  [TopologicalSpace (ℝ ⊗[ℚ] K)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] K)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] K)] [T2Space (ℝ ⊗[ℚ] K)]
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {s d e q t N M : ℕ} {U V : ℝ}
  (E : RationalFilteredNilmanifold K s e) (D : RationalFilteredNilmanifold L s d)
  (ι : K →ₗ⁅ℚ⁆ L) (hι : ∀ j x, x ∈ E.filtration.layer j → ι x ∈ D.filtration.layer j)

abbrev orbitCoord (a : Transport.Orbit D.filtration.realification) : Poly D :=
  D.filtration.realification.polynomialOrbitCoordinates wt a

def Pullback (N t M : ℕ) (a r : Transport.Orbit D.filtration.realification) : Prop :=
  ∃ φ : ℕ → E.Space → D.Space,
    (letI := D.metricSpace
     letI := E.metricSpace
     LocalLift.Distortion N t M dist dist φ) ∧
    ∀ u : Transport.Orbit E.filtration.realification, ∀ n < N,
      φ n (OrbitNet.point E.filtration.realification E.realLattice u n) =
        OrbitNet.point D.filtration.realification D.realLattice
          (a * Direct.projectOrbit E.filtration D.filtration ι hι u * r) n

theorem pullback_of_maps (a r : Transport.Orbit D.filtration.realification)
    (hN : 0 < N) (hu : U ≤ M) (hv : V ≤ M)
    (hm : Maps E D ι q U V)
    (hs : ∀ n < N, Bounded D (valAt D n (orbitCoord D a)) U)
    (hd : ∀ x < N, ∀ y < N, ∀ δ : ℝ, 0 ≤ δ → |(x:ℝ)-y| ≤ N*δ →
      letI := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
        (D.basis.baseChange ℝ)
      dist (valAt D x (orbitCoord D a)) (valAt D y (orbitCoord D a)) ≤ U*δ)
    (hr : D.filtration.PolynomialRationalGrid D.basis wt q (orbitCoord D r))
    (ht : ∀ n m : ℕ, n % t = m % t → (QuotientGroup.mk (valAt D n (orbitCoord D r)) : D.Space) =
      QuotientGroup.mk (valAt D m (orbitCoord D r))) :
    Pullback E D ι hι N t M a r := by
  classical
  let A := fun n => valAt D n (orbitCoord D a)
  let R := fun n => valAt D n (orbitCoord D r)
  let := D.metricSpace
  let := E.metricSpace
  let := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
    (D.basis.baseChange ℝ)
  have hf (n : ℕ) : ∃ f : E.Space → D.Space,
      (∀ x y, dist (f x) (f y) ≤ V * dist x y) ∧
      ∀ z : E.RealGroup, f (QuotientGroup.mk z) =
        QuotientGroup.mk (A (n % N) * incl E D ι z * R (n % N)) :=
    hm _ _ (hs _ (Nat.mod_lt n hN)) (grid_value hr _)
  choose φ hφ hread using hf
  have he (n : ℕ) (hn : n < N) (z : E.RealGroup) :
      φ n (QuotientGroup.mk z) = QuotientGroup.mk (A n * incl E D ι z * R n) := by
    simpa only [Nat.mod_eq_of_lt hn] using hread n z
  refine ⟨φ,?_,?_⟩
  · intro n hn m hmn hnm x y
    let δ := |(n:ℝ)/N - (m:ℝ)/N|
    have hδ : 0 ≤ δ := abs_nonneg _
    have heq : |(n:ℝ)-m| ≤ N*δ := by
      have hN' : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
      unfold δ
      rw [← sub_div,abs_div,abs_of_pos hN',mul_div_cancel₀ _ hN'.ne']
    have htime : dist (φ n x) (φ m x) ≤ U*δ := by
      obtain ⟨z,rfl⟩ := QuotientGroup.mk_surjective x
      rw [he n hn,he m hmn]
      exact (dist_change D _ _ _ _ _ (ht n m hnm)).trans (hd _ hn _ hmn δ hδ heq)
    refine (dist_triangle _ (φ m x) _).trans ?_
    rw [mul_add]
    exact add_le_add (htime.trans (mul_le_mul_of_nonneg_right hu hδ))
      ((hφ _ x y).trans (mul_le_mul_of_nonneg_right hv dist_nonneg))
  · intro u n hn
    unfold OrbitNet.point
    rw [he n hn,map_mul,map_mul,Direct.projectOrbit_eval]
    rfl

end Chowla.Freeze
end
end

-- Chowla.Freeze.Model
/-! # Controlled intrinsic geometry on any rational Lie subalgebra

Only the generators need bounded heights. Their number can be arbitrary.
The resulting model has the induced filtration and the full inverse image
of the ambient lattice. Its basis has bounded height in the original basis.
-/

noncomputable section

noncomputable section
open Module OAI.Erdos3

namespace Chowla.Freeze

variable {L ι : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}

theorem restricted_model (D : RationalFilteredNilmanifold L s d)
    (K : LieSubalgebra ℚ L) (v : ι → L)
    (hspan : Submodule.span ℚ (Set.range v) = K.toSubmodule)
    {p : ℝ} (hp : 0 ≤ p) (hD : D.GeometryComplexityLE p)
    (hv : ∀ i k, rationalLogHeight (D.basis.repr (v i) k) ≤ p) :
    ∃ E : RationalFilteredNilmanifold K s (finrank ℚ K),
      E.filtration = D.filtration.restrictLieSubalgebra K ∧
      E.lattice = D.lattice.comap (NilpotentLieBCHGroup.map
        (hnil := (D.filtration.restrictLieSubalgebra K).lowerCentralSeries_eq_bot)
        K.incl) ∧
      E.GeometryComplexityLE ((p+3)^11) ∧
      ∀ i k, rationalLogHeight (D.basis.repr (E.basis i : L) k) ≤ p+1 := by
  classical
  let u : ι → K := fun i => ⟨v i, show v i ∈ K.toSubmodule by
    rw [← hspan]
    exact Submodule.subset_span (Set.mem_range_self i)⟩
  have hu : Submodule.span ℚ (Set.range u) = ⊤ := by
    apply Submodule.map_injective_of_injective K.toSubmodule.subtype_injective
    rw [Submodule.map_span,Submodule.map_top,Submodule.range_subtype,← Set.range_comp]
    exact hspan
  let H := ⌈Real.exp p⌉₊
  have hH : 1 ≤ H := one_le_ceil_exp p
  have hHp : (H:ℝ) ≤ Real.exp (p+1) := ceil_exp_le_exp_add_one hp
  have hpp : p ≤ p+1 := le_add_of_nonneg_right zero_le_one
  have hp1 := hp.trans hpp
  have hd : (Fintype.card (Fin d):ℝ) ≤ p+1 := by
    simpa only [Fintype.card_fin] using hD.1.trans hpp
  obtain ⟨b,N,hN,hNg,hb,hc,hin,hout⟩ :=
    exists_subalgebra_basis_and_grid D.basis K u hu D.lattice hH D.grid_pos
      (fun i k => rationalHeightLE_ceil_exp (hv i k))
      (fun i j k => rationalHeightLE_ceil_exp (hD.2.2.1 i j k))
      D.inner_grid D.outer_grid hp1 hd hHp (hD.2.1.trans (Real.exp_le_exp.mpr hpp))
  let F := D.filtration.restrictLieSubalgebra K
  have hlayer (i : Fin (s+1)) :
      ∃ c : Basis (Fin (finrank ℚ (F.layer (i.val+1)))) ℚ (F.layer (i.val+1)),
        ∀ j k, rationalLogHeight (b.repr (c j : K) k) ≤ (p+1+2)^7 := by
    obtain ⟨c,hh⟩ := exists_comap_basis K.incl.toLinearMap (D.filtration.layer (i.val+1))
      b D.basis (D.layerBasis i) hH (fun k j => hb j k)
      (fun k j => rationalHeightLE_ceil_exp (hD.2.2.2 i j k)) hp1 hd hHp
    exact ⟨c, fun j k => (rationalLogHeight_le_iff _ _).mpr (hh j k)⟩
  choose c hc' using hlayer
  let E : RationalFilteredNilmanifold K s (finrank ℚ K) :=
    { filtration := F
      basis := b
      layerBasis := c
      lattice := D.lattice.comap
        (NilpotentLieBCHGroup.map (hnil := F.lowerCentralSeries_eq_bot) K.incl)
      grid := N
      grid_pos := hN
      inner_grid := hin
      outer_grid := hout }
  have h3 : 1 ≤ p+1+2 := by linarith
  have hbound : p+1 ≤ (p+1+2)^11 :=
    le_trans (by linarith : p+1 ≤ p+1+2) (le_self_pow₀ h3 (by decide))
  have h9 : (p+1+2)^9 ≤ (p+1+2)^11 := pow_le_pow_right₀ h3 (by decide)
  have h7 : (p+1+2)^7 ≤ (p+1+2)^11 := pow_le_pow_right₀ h3 (by decide)
  rw [show p+3 = p+1+2 by linarith]
  exact ⟨E,rfl,rfl,
    ⟨(Nat.cast_le.mpr (lie_subalgebra_finrank_le D.basis K)).trans (hd.trans hbound),
      hNg.trans (Real.exp_le_exp.mpr h9),
      fun i j k => (rationalLogHeight_le_iff _ _).mpr (hc i j k),
      fun i j k => (hc' i j k).trans h7⟩,
    fun i k => rationalLogHeight_le_of_height (hb i k) hHp⟩

end Chowla.Freeze
end
end

-- Chowla.StepDrop.Sample
/-! # Interval averages and their frozen subprogressions -/

noncomputable section

noncomputable section
open OAI.Erdos3
open scoped BigOperators TensorProduct

namespace Chowla.StepDrop

def box (n : ℕ) := translatedIntegerBox (0 : Unit → ℤ) (fun _ => n)

theorem box_nonempty {n : ℕ} (hn : 0 < n) : (box n).Nonempty := by
  exact ⟨0,(mem_translatedIntegerBox _ _ _).mpr (fun i => by simp [hn])⟩

theorem box_mean (n : ℕ) (f : (Unit → ℤ) → ℂ) :
    (𝔼 x ∈ box n, f x) = 𝔼 i ∈ Finset.range n, f (fun _ => i) := by
  symm
  refine Finset.expect_bij (fun i _ _ => (i:ℤ)) ?_ (fun _ _ => rfl) ?_ ?_
  · intro i hi
    exact (mem_translatedIntegerBox _ _ _).mpr
      (fun _ => by simpa using Finset.mem_range.mp hi)
  · intro i _ j _ h
    exact_mod_cast congrFun h ()
  · intro x hx
    have hx' : 0 ≤ x () ∧ x () < n := by
      simpa using (mem_translatedIntegerBox _ _ _).mp hx ()
    refine ⟨(x ()).toNat,Finset.mem_range.mpr (by omega),?_⟩
    funext i
    cases i
    exact Int.toNat_of_nonneg hx'.1

/-- A short progression on which the value function has large mean.
The upper bounds refer to the original ambient scale. -/
def Hit (f : ℕ → ℂ) (H p : ℝ) : Prop :=
  ∃ a q n : ℕ, (a:ℝ) ≤ Real.exp p*H ∧ 0 < q ∧ (q:ℝ) ≤ Real.exp p ∧
    Real.exp (-p)*H ≤ n ∧ (n:ℝ) ≤ Real.exp p*H ∧
    Real.exp (-p) ≤ ‖𝔼 j ∈ Finset.range n, f (a+q*j)‖

theorem Hit.mono {f : ℕ → ℂ} {H p r : ℝ}
    (hf : Hit f H p) (hH : 0 < H) (hpr : p ≤ r) : Hit f H r := by
  obtain ⟨a,q,n,ha,hq,hq',hn,hn',h⟩ := hf
  have hv := Real.exp_le_exp.mpr hpr
  have hu := Real.exp_le_exp.mpr (neg_le_neg hpr)
  have hs := mul_le_mul_of_nonneg_right hv hH.le
  exact ⟨a,q,n,ha.trans hs,hq,hq'.trans hv,
    (mul_le_mul_of_nonneg_right hu hH.le).trans hn,hn'.trans hs,hu.trans h⟩

variable {L M N : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  [LieRing N] [LieAlgebra ℚ N] {s d e f : ℕ} (D : RationalFilteredNilmanifold L (s+1) d)
  (E : RationalFilteredNilmanifold M (s+1) e) (Q : RationalFilteredNilmanifold N s f)
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  [TopologicalSpace (ℝ ⊗[ℚ] N)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] N)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] N)] [T2Space (ℝ ⊗[ℚ] N)]

theorem freeze_hit (T : D.Niltest wt) (b : PolyGroup D.filtration.realification)
    {H p : ℝ} {ℓ : ℕ} (hℓ : (ℓ:ℝ) ≤ Real.exp p*H)
    (h : Chowla.Freeze.Conclusion T b H ℓ (Real.exp p)) :
    ∃ a r : D.RealGroup, Chowla.Freeze.Bounded D a (Real.exp p) ∧
      Chowla.Freeze.Rational D r (Real.exp p) ∧
      Hit (Chowla.Freeze.sample D T.observable b a r) H p := by
  obtain ⟨a,r,ha,_,hr,i,t,n,ht,ht',hn,hi,hlo,hb⟩ := h
  have hst : n-1 ≤ t*(n-1) := Nat.le_mul_of_pos_left _ ht
  refine ⟨a,r,ha,hr,i,t,n,(Nat.cast_le.mpr (show i ≤ ℓ by omega)).trans hℓ,ht,ht',?_,
    (Nat.cast_le.mpr (show n ≤ ℓ by omega)).trans hℓ,?_⟩
  · rwa [Real.exp_neg,mul_comm,← div_eq_mul_inv]
  · rwa [Real.exp_neg]

theorem sample_descends (φ : M →ₗ⁅ℚ⁆ L) (ψ : M →ₗ⁅ℚ⁆ N)
    (hφ : Filtered E.filtration D.filtration φ.toLinearMap)
    (hψ : Filtered E.filtration Q.filtration ψ.toLinearMap)
    (T : D.Niltest wt) (S : Q.Niltest wt) (a r : D.RealGroup)
    (Y : PolyGroup E.filtration.realification)
    (ht : traj Q S = push E.filtration Q.filtration ψ hψ Y)
    (ho : ∀ x, S.observable (QuotientGroup.mk (groupMap Q E.filtration ψ x)) =
      T.observable (QuotientGroup.mk (a * groupMap D E.filtration φ x * r))) (i : ℕ) :
    S.eval (fun _ => i) = Chowla.Freeze.sample D T.observable
      (push E.filtration D.filtration φ hφ Y) a r i := by
  change S.observable (QuotientGroup.mk (Q.filtration.realification.polynomialOrbitEval wt
    (fun _ => (i:ℤ)) ((Q.filtration.realification.polynomialOrbitCoordinates wt).symm
      (traj Q S)))) = _
  rw [ht,push_eval]
  unfold Chowla.Freeze.sample Chowla.Freeze.valAt
  simp only [MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,push_eval]
  exact ho _

end Chowla.StepDrop
end
end

-- Chowla.StepDrop.Frozen
/-! # Restriction of the observable to the intermediate group -/

noncomputable section

noncomputable section
open OAI.Erdos3
open scoped TensorProduct NNReal

namespace Chowla.StepDrop

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s d e : ℕ} (D : RationalFilteredNilmanifold L (s+1) d)
  (E : RationalFilteredNilmanifold M (s+1) e)
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

def TopInvariant (T : D.Niltest wt) (F : NilpotentLieFiltration M (s+1))
    (φ : M →ₗ⁅ℚ⁆ L) : Prop :=
  ∀ z ∈ F.realification.subgroup (s+1), ∀ x : D.Space,
    T.observable (groupMap D F φ z • x) = T.observable x

variable [TopologicalSpace (ℝ ⊗[ℚ] M)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] M)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] M)] [T2Space (ℝ ⊗[ℚ] M)]

theorem frozen_test (T : D.Niltest wt) (Y : PolyGroup E.filtration.realification)
    (φ : M →ₗ⁅ℚ⁆ L) {p u : ℝ} (hu : 0 ≤ u)
    (hT : T.ComplexityLE p) (hE : E.GeometryComplexityLE p)
    (a r : D.RealGroup) (f : E.Space → D.Space)
    (hf : letI := E.metricSpace
          letI := D.metricSpace
          ∀ x y, dist (f x) (f y) ≤ Real.exp u * dist x y)
    (he : ∀ x, f (QuotientGroup.mk x) =
        QuotientGroup.mk (a * groupMap D E.filtration φ x * r)) :
    ∃ U : E.Niltest wt, U.ComplexityLE (p+u) ∧ traj E U = Y ∧
      ∀ x, U.observable (QuotientGroup.mk x) =
        T.observable (QuotientGroup.mk (a * groupMap D E.filtration φ x * r)) := by
  let K : ℝ≥0 := ⟨Real.exp u, (Real.exp_pos u).le⟩
  let U : E.Niltest wt := {
    orbit := (E.filtration.realification.polynomialOrbitCoordinates wt).symm Y
    observable := T.observable ∘ f
    normBound := T.normBound
    lipBound := T.lipBound * K
    norm_le := fun x => T.norm_le (f x)
    lipschitz := by
      let := E.metricSpace
      let := D.metricSpace
      exact T.lipschitz.comp (LipschitzWith.of_dist_le_mul hf)
  }
  refine ⟨U,⟨hE.mono E (le_add_of_nonneg_right hu),?_⟩,rfl,?_⟩
  · apply (Real.log_le_iff_le_exp (by positivity)).mpr
    change 2 + (T.normBound:ℝ) + ((T.lipBound * K:ℝ≥0):ℝ) ≤ _
    rw [NNReal.coe_mul,Real.exp_add]
    have h := Real.one_le_exp hu
    change 2 + (T.normBound:ℝ) + (T.lipBound:ℝ) * Real.exp u ≤ _
    linarith [mul_le_mul_of_nonneg_right (T.observable_budget hT) (Real.exp_pos u).le,
      mul_le_mul_of_nonneg_left h T.normBound.coe_nonneg]
  · intro x
    exact congrArg T.observable (he x)

theorem frozen_invariant (T : D.Niltest wt) (U : E.Niltest wt)
    (φ : M →ₗ⁅ℚ⁆ L) (hφ : Filtered E.filtration D.filtration φ.toLinearMap)
    (hinv : TopInvariant D T E.filtration φ) (a r : D.RealGroup)
    (ho : ∀ x, U.observable (QuotientGroup.mk x) =
      T.observable (QuotientGroup.mk (a * groupMap D E.filtration φ x * r))) :
    ∀ z ∈ E.filtration.realification.subgroup (s+1), ∀ x : E.RealGroup,
      U.observable (QuotientGroup.mk (z*x)) = U.observable (QuotientGroup.mk x) := by
  intro z hz x
  have hcomm : Commute (groupMap D E.filtration φ z) a := by
    apply NilpotentLieBCHGroup.commute_of_lie_eq_zero
    have hz' : (groupMap D E.filtration φ z).coord ∈ D.filtration.realification.layer (s+1) :=
      hφ.baseChange E.filtration D.filtration (s+1) z.coord hz
    have ha : a.coord ∈ D.filtration.realification.layer 1 := by
      rw [D.filtration.realification.one_eq_top]
      exact Submodule.mem_top
    have hl := D.filtration.realification.lie_mem hz' ha
    rwa [D.filtration.realification.terminal,Submodule.mem_bot] at hl
  rw [ho,ho,map_mul,← mul_assoc,hcomm.eq.symm,mul_assoc _ a,mul_assoc]
  exact hinv z hz (QuotientGroup.mk (a * groupMap D E.filtration φ x * r))

end Chowla.StepDrop
end
end

-- Chowla.Horizontal.Slow
/-! # Slowing a filtration for a bounded-degree logarithm

Dividing the layer index by a fixed integer (rounded up) preserves the
Lie-bracket condition. The corresponding nilmanifold uses exactly the
same basis and lattice. This lets us lift arbitrary low-degree polynomials
into the resulting model without adapting their individual coefficients.
-/

noncomputable section

open OAI.Erdos3 Module
open scoped TensorProduct
namespace Chowla.Horizontal

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}

def level (t i : ℕ) : ℕ := i.pred / (t+1) + 1

theorem level_le {t i j : ℕ} (hj : 0 < j) : level t i ≤ j ↔ i ≤ j*(t+1) := by
  rw [level,Nat.succ_le_iff,Nat.div_lt_iff_lt_mul (show 0 < t+1 by omega)]
  have h := Nat.mul_pos hj (show 0 < t+1 by omega)
  cases i <;> simp only [Nat.pred_zero,Nat.pred_succ] <;> omega

theorem level_add (t i j : ℕ) : level t (i+j) ≤ level t i + level t j := by
  have h (i : ℕ) : 0 < level t i := Nat.succ_pos _
  have e (i : ℕ) := (level_le (t := t) (i := i) (h i)).mp le_rfl
  rw [level_le (Nat.add_pos_left (h i) _),add_mul]
  exact Nat.add_le_add (e i) (e j)

def slow (F : NilpotentLieFiltration L s) (t : ℕ) :
    NilpotentLieFiltration L (s*(t+1)) where
  layer i := F.layer (level t i)
  antitone _ _ h := F.antitone (Nat.succ_le_succ
    (Nat.div_le_div_right (Nat.pred_le_pred h)))
  one_eq_top := by simpa [level] using F.one_eq_top
  lie_mem {i j _ _} ha hb := F.antitone (level_add t i j) (F.lie_mem ha hb)
  terminal := by simpa [level] using F.terminal

theorem slow_top (F : NilpotentLieFiltration L s) {t i : ℕ} (hi : i ≤ t+1) :
    (slow F t).layer i = ⊤ := by
  apply top_unique
  rw [← F.one_eq_top]
  exact F.antitone ((level_le Nat.one_pos).mpr (by simpa))

def slowModel (D : RationalFilteredNilmanifold L s d) (t : ℕ) :
    RationalFilteredNilmanifold L (s*(t+1)) d where
  filtration := slow D.filtration t
  basis := D.basis
  layerBasis i := D.layerBasis ⟨i.val / (t+1), by
    rw [Nat.div_lt_iff_lt_mul (show 0 < t+1 by omega), add_mul, one_mul]
    omega⟩
  lattice := D.lattice.map (NilpotentLieBCHGroup.changeStep D.filtration.lowerCentralSeries_eq_bot
    (slow D.filtration t).lowerCentralSeries_eq_bot).toMonoidHom
  grid := D.grid
  grid_pos := D.grid_pos
  inner_grid := by
    rw [bchSubgroupCoordinates_changeStep]
    exact D.inner_grid
  outer_grid := by
    rw [bchSubgroupCoordinates_changeStep]
    exact D.outer_grid

theorem slowModel_geometry (D : RationalFilteredNilmanifold L s d) (t : ℕ)
    {p : ℝ} (hD : D.GeometryComplexityLE p) :
    (slowModel D t).GeometryComplexityLE p := by
  refine ⟨hD.1,hD.2.1,hD.2.2.1,fun i j k => ?_⟩
  exact hD.2.2.2 ⟨i.val / (t+1), by
    rw [Nat.div_lt_iff_lt_mul (show 0 < t+1 by omega), add_mul, one_mul]
    omega⟩ j k

theorem slowModel_lattice (D : RationalFilteredNilmanifold L s d) (t : ℕ) :
    (slowModel D t).lattice ≤ D.lattice.comap
      (NilpotentLieBCHGroup.mapOfSteps
        (hL := (slowModel D t).filtration.lowerCentralSeries_eq_bot)
        (hM := D.filtration.lowerCentralSeries_eq_bot) (LieHom.id : L →ₗ⁅ℚ⁆ L)) := by
  intro g hg
  obtain ⟨x,hx,rfl⟩ := Subgroup.mem_map.mp hg
  exact hx

open Finset

abbrev wt (_ : Unit) := (1 : ℕ)

variable {t : ℕ}

abbrev Log (L : Type*) [AddCommGroup L] [Module ℚ L] := VectorPolynomial Unit ℚ L

abbrev valAt (f : Log L) (n : ℕ) : L :=
  VectorPolynomial.eval (fun _ => (n : ℚ)) f

def atN {F : NilpotentLieFiltration L s} (f : F.PolynomialOrbit wt) (n : ℕ) : F.Group :=
  F.polynomialOrbitEval wt (fun _ => (n : ℤ)) f

@[simp] theorem atN_coord {F : NilpotentLieFiltration L s}
    (f : F.PolynomialOrbit wt) (n : ℕ) : (atN f n).coord = valAt f.log n := by
  simp only [atN,NilpotentLieFiltration.polynomialOrbitEval_coord,Int.cast_natCast,valAt]

abbrev Degree (i : ℕ) (f : Log L) : Prop := VectorPolynomial.DegreeLE wt i f

theorem adapted_slow (F : NilpotentLieFiltration L s) {t : ℕ}
    {f : Log L} (h : Degree t f) : (slow F t).Adapted wt f := by
  rw [NilpotentLieFiltration.adapted_iff_coefficients]
  intro a
  rcases le_or_gt (Finsupp.weight wt a) t with ht | ht
  · rw [slow_top F (Nat.le_succ_of_le ht)]
    trivial
  · rw [h a ht]
    exact Submodule.zero_mem _

theorem adapted_real_slow (F : NilpotentLieFiltration L s) {t : ℕ}
    {f : Log (ℝ ⊗[ℚ] L)} (h : Degree t f) :
    (slow F t).realification.Adapted wt f := by
  rw [NilpotentLieFiltration.adapted_iff_coefficients]
  exact (slow F.realification t |>.adapted_iff_coefficients wt f).mp
    (adapted_slow F.realification h)

theorem degree_mono {f : Log L} (h : Degree s f) (hst : s ≤ t) : Degree t f :=
  fun α hα => h α (hst.trans_lt hα)

theorem degree_add {f g : Log L} (hf : Degree s f) (hg : Degree s g) :
    Degree s (f+g) := by
  intro α hα
  rw [map_add,Finsupp.add_apply,hf α hα,hg α hα,zero_add]

theorem degree_sub {f g : Log L} (hf : Degree s f) (hg : Degree s g) :
    Degree s (f-g) := by
  intro α hα
  rw [map_sub,Finsupp.sub_apply,hf α hα,hg α hα,zero_sub,neg_zero]

def polyLog (s : ℕ) (a : ℕ → L) : Log L :=
  ∑ i ∈ range (s+1), VectorPolynomial.monomial (Finsupp.single () i) (a i)

theorem degree_polyLog (s : ℕ) (a : ℕ → L) : Degree s (polyLog s a) := by
  classical
  intro α hα
  simp only [polyLog,map_sum,Finsupp.finsetSum_apply]
  refine sum_eq_zero (fun i hi => ?_)
  have hn : Finsupp.single () i ≠ α := by
    rintro rfl
    have : i ≤ s := Nat.le_of_lt_succ (mem_range.mp hi)
    simp [Finsupp.weight_single,wt,this.not_gt] at hα
  simp [hn]

theorem valAt_polyLog (s : ℕ) (a : ℕ → L) (n : ℕ) :
    valAt (polyLog s a) n = ∑ i ∈ range (s+1), (n:ℚ)^i • a i := by
  unfold valAt polyLog
  rw [map_sum]
  exact sum_congr rfl (fun i _ => by
    rw [VectorPolynomial.eval_monomial,Finsupp.prod_single_index (by simp)])

theorem eq_polyLog {f : Log L} (hf : Degree s f) :
    f = polyLog s (fun i => VectorPolynomial.coefficients f (Finsupp.single () i)) := by
  classical
  apply VectorPolynomial.coefficients.injective
  ext α
  let j := α ()
  have he : Finsupp.single () j = α := by
    apply Finsupp.ext
    intro u
    cases u
    simp [j]
  rw [polyLog,map_sum,Finsupp.finsetSum_apply,sum_eq_single j]
  · simp [he]
  · intro i _ hi
    have hi' : Finsupp.single () i ≠ α := by
      intro h
      apply hi
      exact (Finsupp.single_eq_same.symm.trans (congrArg (fun t : Unit →₀ ℕ => t ()) h))
    simp [hi']
  · intro hj
    have hj' : s < j := Nat.lt_of_succ_le (not_lt.mp (mt mem_range.mpr hj))
    have ha : s < Finsupp.weight wt α := by
      rw [← he]
      simpa [Finsupp.weight_single,wt]
    simp [he,hf α ha]

end Chowla.Horizontal
end

-- Chowla.Horizontal.Kernel
/-! # One common bounded rational kernel for horizontal elimination -/

noncomputable section

open OAI.Erdos3 Module
open scoped TensorProduct
namespace Chowla.Horizontal

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  {χ : L →ₗ[ℚ] ℚ} {p : ℝ}

def kernel (h : Subdirect.Horizontal χ) : LieSubalgebra ℚ L :=
  { (LinearMap.ker χ) with
    lie_mem' := fun {x y} _ _ => h x y }

theorem kernel_lt (D : RationalFilteredNilmanifold L s d)
    (h : Subdirect.Horizontal χ) (hn : χ ≠ 0) :
    finrank ℚ (kernel h) < d := by
  let : FiniteDimensional ℚ L := D.basis.finiteDimensional_of_finite
  have hv : (LinearMap.ker χ) < ⊤ := lt_top_iff_ne_top.mpr
    (mt LinearMap.ker_eq_top.mp hn)
  have ht := Submodule.finrank_lt_finrank_of_lt hv
  rw [finrank_top,finrank_eq_card_basis D.basis,Fintype.card_fin] at ht
  exact ht

def project (h : Subdirect.Horizontal χ) (U : L) (hU : χ U = 1) :
    L →ₗ[ℚ] kernel h :=
  (LinearMap.id - χ.smulRight U : L →ₗ[ℚ] L).codRestrict (LinearMap.ker χ) (by
    intro x
    rw [LinearMap.mem_ker]
    simp [hU])

@[simp] theorem project_apply (h : Subdirect.Horizontal χ) (U : L) (hU : χ U = 1)
    (x : L) : ((project h U hU x : kernel h) : L) = x - χ x • U := rfl

theorem project_real (h : Subdirect.Horizontal χ) (U : L) (hU : χ U = 1)
    (x : ℝ ⊗[ℚ] L) :
    realificationLieHom (kernel h).incl ((project h U hU).baseChange ℝ x) =
      x - Subdirect.realForm χ x • (1 ⊗ₜ[ℚ] U) := by
  induction x using TensorProduct.inductionOn with
  | tmul r v =>
    rw [LinearMap.baseChange_tmul,realificationLieHom_tmul,Subdirect.realForm_tmul]
    change r ⊗ₜ[ℚ] (v - χ v • U) = _
    rw [TensorProduct.tmul_sub,TensorProduct.tmul_smul,TensorProduct.smul_tmul',
      Rat.smul_def,mul_comm,TensorProduct.smul_tmul',smul_eq_mul,mul_one]
  | add a b ha hb =>
    rw [map_add,map_add,ha,hb,map_add,add_smul]
    abel

theorem project_span (b : Basis (Fin d) ℚ L) (h : Subdirect.Horizontal χ)
    (U : L) (hU : χ U = 1) :
    Submodule.span ℚ (Set.range (fun i => b i - χ (b i) • U)) = (kernel h).toSubmodule := by
  let P := (kernel h).incl.toLinearMap.comp (project h U hU)
  change Submodule.span ℚ (Set.range (P ∘ b)) = _
  rw [Set.range_comp,← Submodule.map_span,b.span_eq,Submodule.map_top]
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact (project h U hU x).property
  · intro x hx
    refine ⟨x,?_⟩
    change x - χ x • U = x
    rw [show χ x = 0 from hx,zero_smul,sub_zero]

theorem pivot (b : Basis (Fin d) ℚ L) (hn : χ ≠ 0)
    (hp : 0 ≤ p) (hc : ∀ i, rationalLogHeight (χ (b i)) ≤ p) :
    ∃ (U : L) (m : ℕ), χ U = 1 ∧ 0 < m ∧ (m : ℝ) ≤ Real.exp (p+1) ∧
      (∀ i, RationalHeightLE (b.repr U i) ⌈Real.exp p⌉₊) ∧
      (fun i => b.repr U i) ∈ denominatorGrid m := by
  classical
  obtain ⟨i,hi⟩ : ∃ i, χ (b i) ≠ 0 := by
    by_contra! he
    exact hn (b.ext (fun i => he i))
  let q := (χ (b i))⁻¹
  have hq : RationalHeightLE q ⌈Real.exp p⌉₊ := by
    have h := rationalHeightLE_ceil_exp (hc i)
    have he := Rat.den_inv_of_ne_zero (inv_ne_zero hi)
    rw [inv_inv] at he
    exact ⟨he ▸ h.2,(Rat.den_inv_of_ne_zero hi).trans_le h.1⟩
  refine ⟨q • b i,q.den,?_,q.den_pos,
    (Nat.cast_le.mpr hq.2).trans (ceil_exp_le_exp_add_one hp),?_,?_⟩
  · simp [q,hi]
  · intro k
    by_cases h : i = k
    · simpa [h] using hq
    · simpa [Finsupp.single_apply,h] using rationalHeightLE_zero (one_le_ceil_exp p)
  · apply (mem_denominatorGrid_iff _ q.den_pos _).mpr
    exact ⟨fun k => if i = k then q.num else 0,fun k => by
      by_cases h : i = k <;> simp [h,Rat.num_div_den]⟩

theorem project_height (b : Basis (Fin d) ℚ L) (hp : 0 ≤ p)
    (hc : ∀ i, rationalLogHeight (χ (b i)) ≤ p)
    {U : L} (hu : ∀ i, RationalHeightLE (b.repr U i) ⌈Real.exp p⌉₊) (i k : Fin d) :
    rationalLogHeight (b.repr (b i - χ (b i) • U) k) ≤ 4*(p+1) := by
  have h : RationalHeightLE (b.repr (b i) k) ⌈Real.exp p⌉₊ := by
    by_cases he : i = k
    · simpa [he] using rationalHeightLE_one (one_le_ceil_exp p)
    · simpa [Finsupp.single_apply,he] using rationalHeightLE_zero (one_le_ceil_exp p)
  rw [map_sub,map_smul,Finsupp.sub_apply,Finsupp.smul_apply,smul_eq_mul]
  apply rationalLogHeight_le_of_height (h.sub ((rationalHeightLE_ceil_exp (hc i)).mul (hu k)))
  have ht := ceil_exp_le_exp_add_one hp
  have h2 : 2 ≤ Real.exp (p+1) := by linarith [Real.add_one_le_exp (p+1)]
  push_cast
  rw [show 4*(p+1)=(p+1+(p+1))+(p+1+(p+1)) by ring,Real.exp_add,Real.exp_add]
  gcongr

def kernelCost (p : ℝ) := (4*(p+1)+3)^11

theorem model (D : RationalFilteredNilmanifold L s d)
    (h : Subdirect.Horizontal χ) (hp : 0 ≤ p) (hD : D.GeometryComplexityLE p)
    (hc : ∀ i, rationalLogHeight (χ (D.basis i)) ≤ p)
    {U : L} (hU : χ U = 1)
    (hu : ∀ i, RationalHeightLE (D.basis.repr U i) ⌈Real.exp p⌉₊) :
    ∃ E : RationalFilteredNilmanifold (kernel h) s (finrank ℚ (kernel h)),
      E.lattice ≤ D.lattice.comap (NilpotentLieBCHGroup.map
        (hnil := E.filtration.lowerCentralSeries_eq_bot) (kernel h).incl) ∧
      E.GeometryComplexityLE (kernelCost p) ∧
      ∀ i k, rationalLogHeight (D.basis.repr (E.basis i : L) k) ≤ 4*(p+1)+1 := by
  obtain ⟨E,_,hl,hg,hb⟩ := Freeze.restricted_model D (kernel h) _
    (project_span D.basis h U hU) (p := 4*(p+1)) (by positivity)
    (hD.mono D (by linarith)) (project_height D.basis hp hc hu)
  exact ⟨E,hl.le,hg,hb⟩

end Chowla.Horizontal
end

-- Chowla.Horizontal.Factor
/-! # Polynomial factorization into one common horizontal kernel

The period representative is already conjugated into the kernel orbit.
No change of lattice is made when passing between residue classes.
-/

noncomputable section

open OAI.Erdos3 OAI.Erdos3.NilpotentLieBCHGroup
open scoped TensorProduct
namespace Chowla.Horizontal
open Subdirect (realForm realForm_tmul)

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s t : ℕ}
  {χ : L →ₗ[ℚ] ℚ}

/-- The two outer logarithms need no adaptation hypotheses. -/
theorem sandwich (F : NilpotentLieFiltration L s) {f g r : Log L}
    (hf : Degree t f) (hg : Degree t g) (hr : Degree t r) :
    ∃ z : Log L, Degree (s*(t+1)) z ∧ ∀ n,
      valAt z n = ((⟨valAt f n⟩ : F.Group)⁻¹ * ⟨valAt g n⟩ * ⟨valAt r n⟩).coord := by
  let φ := changeStep (slow F t).lowerCentralSeries_eq_bot F.lowerCentralSeries_eq_bot
  let a := NilpotentLieFiltration.polynomialOrbitOfLog f (adapted_slow F hf)
  let b := NilpotentLieFiltration.polynomialOrbitOfLog g (adapted_slow F hg)
  let c := NilpotentLieFiltration.polynomialOrbitOfLog r (adapted_slow F hr)
  let v := a⁻¹ * b * c
  refine ⟨v.log, v.degreeLE, fun n => ?_⟩
  rw [← atN_coord]
  change (φ (atN v n)).coord = _
  dsimp only [v,atN]
  simp only [map_mul,map_inv]
  simp only [φ,coord_mul,coord_inv,changeStep_coord,
    NilpotentLieFiltration.polynomialOrbitEval_coord,
    a,b,c,NilpotentLieFiltration.polynomialOrbitOfLog_log,Int.cast_natCast,valAt]

def line (F : NilpotentLieFiltration L s) (U : L) (r : ℝ) :
    F.realification.Group := ⟨r • (1 ⊗ₜ[ℚ] U)⟩

@[simp] theorem line_coord (F : NilpotentLieFiltration L s) (U : L) (r : ℝ) :
    (line F U r).coord = r • (1 ⊗ₜ[ℚ] U) := rfl

theorem form_line (F : NilpotentLieFiltration L s) {U : L} (hU : χ U = 1)
    (r : ℝ) : realForm χ (line F U r).coord = r := by
  simp [hU]

theorem form_mul (F : NilpotentLieFiltration L s) (h : Subdirect.Horizontal χ)
    (a b : F.realification.Group) :
    realForm χ (a*b).coord = realForm χ a.coord + realForm χ b.coord := by
  by_cases hs : 1 ≤ s
  · exact linearMap_lieBCH_eq_add ((realForm χ).restrictScalars ℚ)
      (Subdirect.realForm_lie h) hs a.coord b.coord
  · obtain rfl : s = 0 := by omega
    have hz (x : ℝ ⊗[ℚ] L) : x = 0 := by
      have he : x ∈ F.realification.layer 1 := by rw [F.realification.one_eq_top]; trivial
      rwa [F.realification.terminal,Submodule.mem_bot] at he
    rw [hz (a*b).coord,hz a.coord,hz b.coord,map_zero,zero_add]

abbrev inclusion (F : NilpotentLieFiltration L s) (h : Subdirect.Horizontal χ)
    (E : NilpotentLieFiltration (kernel h) t) :
    E.realification.Group →* F.realification.Group :=
  realificationMap (hnil := E.lowerCentralSeries_eq_bot) (hM := F.lowerCentralSeries_eq_bot)
    (kernel h).incl

theorem restrict_log (F : NilpotentLieFiltration L s) (h : Subdirect.Horizontal χ)
    (E : NilpotentLieFiltration (kernel h) s) {U : L} (hU : χ U = 1)
    {z : Log (ℝ ⊗[ℚ] L)} (hz : Degree t z)
    (he : ∀ n, realForm χ (valAt z n) = 0) :
    ∃ v : (slow E t).realification.PolynomialOrbit wt, ∀ n,
      (inclusion F h (slow E t) (atN v n)).coord = valAt z n := by
  let P := ((project h U hU).baseChange ℝ).restrictScalars ℚ
  let v := NilpotentLieFiltration.polynomialOrbitOfLog _ (adapted_real_slow E (hz.map P))
  refine ⟨v,fun n => ?_⟩
  rw [inclusion,realificationMap_coord,atN_coord]
  change realificationLieHom (kernel h).incl (valAt (VectorPolynomial.map P z) n) = _
  rw [valAt,VectorPolynomial.eval_map]
  change realificationLieHom (kernel h).incl
    ((project h U hU).baseChange ℝ (valAt z n)) = _
  rw [project_real,he,zero_smul,sub_zero]

theorem factor (F : NilpotentLieFiltration L s) (h : Subdirect.Horizontal χ)
    (E : NilpotentLieFiltration (kernel h) s) {U : L} (hU : χ U = 1)
    (g : F.realification.PolynomialOrbit wt) (ht : s ≤ t)
    {r : Log (ℝ ⊗[ℚ] L)} (hr : Degree t r)
    {B : ℕ → ℝ} (hB : ∀ n, valAt r n = B n • (1 ⊗ₜ[ℚ] U)) :
    ∃ v : (slow E (s*(t+1))).realification.PolynomialOrbit wt, ∀ n,
      line F U (realForm χ (atN g n).coord + B n) *
        inclusion F h (slow E (s*(t+1))) (atN v n) = atN g n * line F U (B n) := by
  let Q := ((realForm χ).smulRight ((1:ℝ) ⊗ₜ[ℚ] U)).restrictScalars ℚ
  have hg : Degree t g.log := degree_mono g.degreeLE ht
  have hf := degree_add (hg.map Q) hr
  obtain ⟨z,hz,he⟩ := sandwich F.realification hf hg hr
  have he' (n : ℕ) :
      valAt z n = ((line F U (realForm χ (atN g n).coord + B n))⁻¹ *
        atN g n * line F U (B n)).coord := by
    have hf' : valAt (VectorPolynomial.map Q g.log + r) n =
        (realForm χ (atN g n).coord + B n) • (1 ⊗ₜ[ℚ] U) := by
      rw [valAt,map_add,VectorPolynomial.eval_map,atN_coord,add_smul,← hB]
      rfl
    rw [he,hf',hB]
    simp only [coord_mul,coord_inv,line_coord,atN_coord]
  have hzero (n : ℕ) : realForm χ (valAt z n) = 0 := by
    rw [he',form_mul F h,form_mul F h,coord_inv,map_neg,form_line F hU,form_line F hU]
    ring
  obtain ⟨v,hv⟩ := restrict_log F h E hU hz hzero
  refine ⟨v,fun n => ?_⟩
  rw [NilpotentLieBCHGroup.ext ((hv n).trans (he' n)),mul_assoc,← mul_assoc,
    mul_inv_cancel,one_mul]

end Chowla.Horizontal
end

-- Chowla.Horizontal.Metric
/-! # Metric control on the horizontal line and the kernel quotient -/

noncomputable section

open OAI.Erdos3 OAI.Erdos3.NilpotentLieBCHGroup
open OAI.Erdos3.RationalFilteredNilmanifold Module Real
open scoped TensorProduct NNReal
namespace Chowla.Horizontal

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  {D : RationalFilteredNilmanifold L s d} {U : L} {p : ℝ}

theorem line_sub (F : NilpotentLieFiltration L s) (U : L) (x y : ℝ) :
    line F U x * (line F U y)⁻¹ = line F U (x-y) := by
  apply NilpotentLieBCHGroup.ext
  rw [coord_mul,coord_inv,line_coord,line_coord,line_coord,
    lieBCH_eq_add_of_lie_eq_zero F.realification.lowerCentralSeries_eq_bot]
  · rw [sub_smul,sub_eq_add_neg]
  · rw [lie_neg,smul_lie,lie_smul,lie_self,smul_zero,smul_zero,neg_zero]

theorem line_bound (hp : 0 ≤ p)
    (hu : ∀ i, RationalHeightLE (D.basis.repr U i) ⌈exp p⌉₊)
    (x : ℝ) (i : Fin d) :
    |(D.basis.baseChange ℝ).repr (line D.filtration U x).coord i| ≤ |x| * exp (p+1) := by
  have h := (hu i).abs_real_le.trans (ceil_exp_le_exp_add_one hp)
  rw [line_coord,map_smul,Finsupp.smul_apply,smul_eq_mul,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  simpa [Basis.baseChange_repr_tmul,Rat.smul_def] using h

variable [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

theorem line_dist (hp : 0 ≤ p)
    (hu : ∀ i, RationalHeightLE (D.basis.repr U i) ⌈exp p⌉₊)
    (x y : ℝ) :
    letI := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
      (D.basis.baseChange ℝ)
    dist (line D.filtration U x) (line D.filtration U y) ≤
      (d+1)* (|x-y| * exp (p+1)) := by
  let := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
      (D.basis.baseChange ℝ)
  apply (dist_le_coordinateL2Norm_mul_inv (D.basis.baseChange ℝ) _ _).trans
  rw [line_sub]
  simpa only [Fintype.card_fin] using
    (coordinateL2Norm_le_card_bound
      (basisHomeomorph (D.basis.baseChange ℝ) (line D.filtration U (x-y)))
      (by positivity : 0 ≤ |x-y| * exp (p+1)) (line_bound hp hu (x-y)))

theorem line_observable {T : D.Niltest wt} (hp : 0 ≤ p) (hT : T.ComplexityLE p)
    (hu : ∀ i, RationalHeightLE (D.basis.repr U i) ⌈exp p⌉₊)
    (x y : ℝ) (g : D.RealGroup) :
    ‖T.observable (QuotientGroup.mk (line D.filtration U x * g)) -
      T.observable (QuotientGroup.mk (line D.filtration U y * g))‖ ≤
      exp (3*(p+1)) * |x-y| := by
  let := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
      (D.basis.baseChange ℝ)
  let := D.metricSpace
  let z : D.Space := QuotientGroup.mk g
  have h₁ := (quotientMetricSpace_lipschitz_orbit (D.basis.baseChange ℝ)
    D.realLattice D.realLattice_closed_discrete.1 z).dist_le_mul
      (line D.filtration U x) (line D.filtration U y)
  rw [NNReal.coe_one,one_mul] at h₁
  have h₂ := T.lipschitz.dist_le_mul (line D.filtration U x • z) (line D.filtration U y • z)
  rw [dist_eq_norm] at h₂
  have hl : (T.lipBound:ℝ) ≤ exp (p+1) := by
    have ht := Niltest.observable_budget hT
    exact (by linarith [T.normBound.coe_nonneg] : (T.lipBound:ℝ) ≤ exp p).trans
      (exp_le_exp.mpr (by linarith))
  have hd : (d:ℝ)+1 ≤ exp (p+1) := by linarith [hT.1.1,Real.add_one_le_exp (p+1)]
  refine h₂.trans ((mul_le_mul hl (h₁.trans (line_dist hp hu x y)) dist_nonneg
    (exp_pos _).le).trans ?_)
  calc
    _ ≤ exp (p+1) * (exp (p+1) * (|x-y| * exp (p+1))) := by gcongr
    _ = _ := by rw [show 3*(p+1) = (p+1)+(p+1)+(p+1) by ring]; simp only [exp_add]; ring

def PullBound (D : RationalFilteredNilmanifold L s d) (p : ℝ) (a : ℕ) : Prop :=
  ∀ g : D.RealGroup,
    (∀ i, |(D.basis.baseChange ℝ).repr g.coord i| ≤ exp (6*(p+1))) →
    letI := D.metricSpace
    ∃ C : ℝ≥0, (C:ℝ) ≤ exp ((8*(p+1)+a)^a) ∧
      LipschitzWith C (fun x : D.Space => g • x)

theorem pull_bound (s : ℕ) :
    ∃ a : ℕ, ∀ {L : Type*} [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d : ℕ} (D : RationalFilteredNilmanifold L s d) (p : ℝ), 0 ≤ p →
      D.GeometryComplexityLE p → PullBound D p a := by
  obtain ⟨a,_,hleft⟩ := exists_uniform_quotient_left_lipschitz_exp_bound s 1
  refine ⟨a,?_⟩
  intro L _ _ _ _ _ _ d D p hp hD
  have he : (Fintype.card (Fin d):ℝ) ≤ 8*(p+1) := by
    rw [Fintype.card_fin]
    linarith [hD.1]
  have hH := (ceil_exp_le_exp_add_one hp).trans (exp_le_exp.mpr
    (show p+1 ≤ 8*(p+1) by linarith))
  obtain ⟨C,_,hC,hg⟩ := hleft (D.basis.baseChange ℝ) (lieStructureConstants D.basis)
    ⌈exp p⌉₊ (8*(p+1)) D.filtration.realification.lowerCentralSeries_eq_bot
    (fun i j k => (realLieBasis_structure D.basis i j k).symm)
    (by positivity) he hH (fun i j k => rationalHeightLE_ceil_exp (hD.2.2.1 i j k))
  intro g hb
  exact ⟨C,hC,hg D.realLattice D.realLattice_closed_discrete.1 g
    (fun i => (hb i).trans (exp_le_exp.mpr (by rw [pow_one]; linarith)))⟩

omit [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)] in
theorem shift_bound (hp : 0 ≤ p)
    (hu : ∀ i, RationalHeightLE (D.basis.repr U i) ⌈exp p⌉₊)
    {c b : ℝ} (hc : |c| ≤ exp p) (hb : |b| ≤ exp (3*(p+1))) (i : Fin d) :
    |(D.basis.baseChange ℝ).repr (line D.filtration U (c+b)).coord i| ≤ exp (6*(p+1)) := by
  have he : exp p ≤ exp (3*(p+1)) := exp_le_exp.mpr (by linarith)
  have ha : |c+b| ≤ 2*exp (3*(p+1)) := by linarith [abs_add_le c b]
  have h2 : 2 ≤ exp (p+1) := by linarith [Real.add_one_le_exp (p+1)]
  calc
    _ ≤ |c+b| * exp (p+1) := line_bound hp hu _ _
    _ ≤ (exp (p+1) * exp (3*(p+1))) * exp (p+1) := by
      apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
      exact ha.trans (mul_le_mul_of_nonneg_right h2 (exp_pos _).le)
    _ ≤ _ := by rw [← exp_add,← exp_add,exp_le_exp]; linarith

end Chowla.Horizontal
end

-- Chowla.Horizontal.Pull
/-! # Testing an orbit on the fixed kernel quotient -/

noncomputable section

open OAI.Erdos3 OAI.Erdos3.NilpotentLieBCHGroup
open OAI.Erdos3.RationalFilteredNilmanifold Module Real
open scoped TensorProduct NNReal
namespace Chowla.Horizontal

variable {K L : Type*} [LieRing K] [LieAlgebra ℚ K] [LieRing L] [LieAlgebra ℚ L]
  [TopologicalSpace (ℝ ⊗[ℚ] K)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] K)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] K)] [T2Space (ℝ ⊗[ℚ] K)]
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {s t d e a : ℕ} {p : ℝ}
  {D : RationalFilteredNilmanifold L s d} {E : RationalFilteredNilmanifold K t e}

def obsCost (a : ℕ) (p : ℝ) :=
  p + (8*(p+1)+a)^a + (8*(p+1)+2)^2 + kernelCost p

theorem obs_bounds {x y A B : ℝ} (hp : 0 ≤ p) (hy : 0 ≤ y)
    (hb : 0 ≤ B) (hx : 2+x+y ≤ exp p)
    (hx' : 0 ≤ 2+x) (hA : A ≤ exp ((8*(p+1)+a)^a))
    (hB : B ≤ exp ((8*(p+1)+2)^2)) :
    2+x+y*(A*B) ≤ exp (obsCost a p) := by
  let q := (8*(p+1)+a)^a
  let r := (8*(p+1)+2)^2
  have hq : 1 ≤ exp q := Real.one_le_exp (by unfold q; positivity)
  have hr : 1 ≤ exp r := Real.one_le_exp (by unfold r; positivity)
  calc
    _ ≤ (2+x)*(exp q*exp r)+y*(exp q*exp r) := by
      apply add_le_add (le_mul_of_one_le_right hx' (one_le_mul_of_one_le_of_one_le hq hr))
      exact mul_le_mul_of_nonneg_left (mul_le_mul hA hB hb (exp_pos _).le) hy
    _ = (2+x+y)*(exp q*exp r) := by ring
    _ ≤ exp p * (exp q*exp r) := mul_le_mul_of_nonneg_right hx (by positivity)
    _ ≤ _ := by
      rw [← exp_add,← exp_add,exp_le_exp]
      have ht : 0 ≤ kernelCost p := by unfold kernelCost; positivity
      change p+(q+r) ≤ p+q+r+kernelCost p
      linarith

theorem pull_test (ι : K →ₗ⁅ℚ⁆ L) (hp : 0 ≤ p)
    (hφ : E.lattice ≤ D.lattice.comap (mapOfSteps ι))
    (hE : E.GeometryComplexityLE (kernelCost p)) (he : e ≤ d)
    (hb : ∀ i j, rationalLogHeight (D.basis.repr (ι (E.basis i)) j) ≤ 4*(p+1)+1)
    (hL : PullBound D p a) (T : D.Niltest wt) (hT : T.ComplexityLE p)
    (g : D.RealGroup)
    (hg : ∀ i, |(D.basis.baseChange ℝ).repr g.coord i| ≤ exp (6*(p+1)))
    (v : E.filtration.realification.PolynomialOrbit wt) :
    ∃ S : E.Niltest wt, S.ComplexityLE (obsCost a p) ∧ S.normBound = T.normBound ∧
      ∀ n : ℕ, S.eval (fun _ => n) = T.observable
        (QuotientGroup.mk (g * realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
          (hM := D.filtration.lowerCentralSeries_eq_bot) ι (atN v n))) := by
  let := E.metricSpace
  let := D.metricSpace
  obtain ⟨A,hA,hleft⟩ := hL g hg
  have hd : (Fintype.card (Fin d):ℝ) ≤ 8*(p+1) := by
    rw [Fintype.card_fin]
    linarith [hT.1.1]
  have he' : (Fintype.card (Fin e):ℝ) ≤ 8*(p+1) := by
    rw [Fintype.card_fin] at hd ⊢
    exact (Nat.cast_le.mpr he).trans hd
  have hH := (ceil_exp_le_exp_add_one
    (show 0 ≤ 4*(p+1)+1 by positivity)).trans (exp_le_exp.mpr
    (show 4*(p+1)+1+1 ≤ 8*(p+1) by linarith))
  obtain ⟨B,_,hB,hmap⟩ := exists_realificationMap_quotient_lipschitz_exp_bound
    E.basis D.basis ι E.lattice D.lattice hφ E.grid D.grid E.grid_pos D.grid_pos
    E.outer_grid D.outer_grid _ (by positivity : 0 ≤ 8*(p+1)) he' hd hH
    (fun k i => rationalHeightLE_ceil_exp (hb i k))
  let φ := realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
    (hM := D.filtration.lowerCentralSeries_eq_bot) ι
  let f := cosetMap E.realLattice D.realLattice φ
    (realificationMap_subgroup ι E.lattice D.lattice hφ)
  let S : E.Niltest wt := {
    orbit := v
    observable := fun x => T.observable (g • f x)
    normBound := T.normBound
    lipBound := T.lipBound * (A*B)
    norm_le := fun _ => T.norm_le _
    lipschitz := T.lipschitz.comp (hleft.comp hmap) }
  refine ⟨S,⟨hE.mono E ?_,?_⟩,rfl,fun _ => rfl⟩
  · unfold obsCost
    exact le_add_of_nonneg_left (by positivity)
  · apply (Real.log_le_iff_le_exp (by positivity)).mpr
    change 2 + (T.normBound : ℝ) + ((T.lipBound*(A*B):ℝ≥0):ℝ) ≤ _
    rw [NNReal.coe_mul,NNReal.coe_mul]
    exact obs_bounds hp T.lipBound.coe_nonneg B.coe_nonneg
      (Niltest.observable_budget hT) (by positivity) hA hB

end Chowla.Horizontal
end

-- Chowla.Horizontal.Budget
/-! # A single log-complexity budget for all horizontal losses -/

noncomputable section

open OAI.Erdos3 Real
namespace Chowla.Horizontal

def step (s A : ℕ) := s*(s*(s+A+1)+1)

def δ (p : ℝ) := exp (-(6*(p+1)))

def err (p : ℝ) := exp (-(3*(p+1)))

def base (t : ℕ) (p : ℝ) : ℝ := (⌈freezeCost t⌉₊ : ℝ) + p + 6*(p+1)

def parts (t : ℕ) (p : ℝ) := ⌈exp (base t p)⌉₊

def cost (a t : ℕ) (p : ℝ) : ℝ :=
  obsCost a p + ((⌈freezeCost t⌉₊ : ℝ) + 12*(p+1))

variable {p q : ℝ} {a t : ℕ}

theorem parts_pos (t : ℕ) (p : ℝ) : 0 < parts t p := one_le_ceil_exp _

theorem parts_bound (t : ℕ) (p : ℝ) :
    freezeCost t * exp p ≤ δ p * parts t p := by
  have hb : freezeCost t ≤ exp (⌈freezeCost t⌉₊ : ℝ) :=
    (Nat.le_ceil _).trans (by linarith [Real.add_one_le_exp (⌈freezeCost t⌉₊ : ℝ)])
  calc
    _ ≤ exp (⌈freezeCost t⌉₊ : ℝ) * exp p :=
      mul_le_mul_of_nonneg_right hb (exp_pos _).le
    _ = δ p * exp (base t p) := by
      unfold δ base
      rw [← exp_add,← exp_add]
      congr 1
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.le_ceil _) (exp_pos _).le

theorem err_eq (p : ℝ) : exp (3*(p+1)) * δ p = err p := by
  unfold δ err
  rw [← exp_add]
  congr 1
  ring

theorem err_bound (hp : 0 ≤ p) : 4*exp p*err p ≤ 1 := by
  have hh : 4 ≤ exp 3 := by linarith [Real.add_one_le_exp 3]
  calc
    _ ≤ exp 3 * exp p * err p := by unfold err; gcongr
    _ ≤ _ := by
      unfold err
      rw [← exp_add,← exp_add,Real.exp_le_one_iff]
      linarith

theorem cost_lower (hp : 0 ≤ p) (hc : cost a t p ≤ q) :
    obsCost a p ≤ q ∧ base t p + 1 + 1 + p + 3*(p+1) ≤ q := by
  have ho : 0 ≤ obsCost a p := by unfold obsCost kernelCost; positivity
  unfold cost at hc
  unfold base
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) ⌈freezeCost t⌉₊]

theorem price (hp : 0 ≤ p) (hc : cost a t p ≤ q)
    {M : ℕ} (hM : (M:ℝ) ≤ exp (3*(p+1))) :
    p ≤ q ∧ (M:ℝ)*exp p ≤ exp q ∧ 2*exp p*(parts t p*M:ℕ) ≤ exp q := by
  have hc' := (cost_lower hp hc).2
  have hb : 0 ≤ base t p := by unfold base; positivity
  have hJ := ceil_exp_le_exp_add_one hb
  refine ⟨by linarith,?_,?_⟩
  · apply (mul_le_mul_of_nonneg_right hM (exp_pos p).le).trans
    rw [← exp_add,exp_le_exp]
    linarith
  · have h₂ : 2 ≤ exp 1 := by linarith [Real.add_one_le_exp 1]
    rw [Nat.cast_mul]
    unfold parts
    calc
      _ ≤ exp 1 * exp p * (exp (base t p+1) * exp (3*(p+1))) := by gcongr
      _ ≤ _ := by rw [← exp_add,← exp_add,← exp_add,exp_le_exp]; linarith

theorem uniform_cost (a t : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p → cost a t p ≤ (p+C)^C := by
  let P : Polynomial ℕ := Polynomial.X + 1
  let B := 8*P
  let C := Polynomial.X + (B+Polynomial.C a)^a + (B+2)^2 + (4*P+3)^11
  obtain ⟨N,hN,h⟩ := exists_natPolynomial_eval_budget
    (C + (Polynomial.C ⌈freezeCost t⌉₊ + 12*P))
  exact ⟨N,hN,fun p hp => by
    simpa [cost,obsCost,kernelCost,P,B,C,Polynomial.eval₂_pow] using h p hp⟩

end Chowla.Horizontal
end

-- Chowla.Horizontal.Period
/-! # The lattice correction on each integer residue -/

noncomputable section

open OAI.Erdos3 OAI.Erdos3.NilpotentLieBCHGroup Finset
open scoped TensorProduct
namespace Chowla.Horizontal
open PrimeTwist.Spectrum

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}

def intVal (A : ℕ) (D : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ j ∈ range (A+1), D j * (n:ℤ)^j

theorem intVal_cast (A : ℕ) (D : ℕ → ℤ) (n : ℕ) :
    (intVal A D n : ℝ) = rightEval A D n := by
  simp [intVal,rightEval,coeffEval]

def rep (A : ℕ) (D : ℕ → ℤ) (m M b : ℕ) : ℝ :=
  ((intVal A D b % (M:ℤ) : ℤ) : ℝ) / m

theorem rep_le (A : ℕ) (D : ℕ → ℤ) {m M : ℕ} (hm : 0 < m) (hM : 0 < M)
    (b : ℕ) : |rep A D m M b| ≤ M := by
  have h : 0 < (M:ℤ) := by exact_mod_cast hM
  have hp : (0:ℝ) ≤ ((intVal A D b % (M:ℤ) : ℤ) : ℝ) := by
    exact_mod_cast Int.emod_nonneg (intVal A D b) h.ne'
  have hb : ((intVal A D b % (M:ℤ) : ℤ) : ℝ) < M := by
    exact_mod_cast Int.emod_lt_of_pos (intVal A D b) h
  rw [rep,abs_of_nonneg (by positivity)]
  exact (div_le_self hp (by exact_mod_cast hm)).trans hb.le

theorem rep_diff (A : ℕ) (D : ℕ → ℤ) {m w n b : ℕ} (hm : 0 < m)
    (hb : n % (w*m) = b) :
    ∃ z : ℤ, rep A D m (w*m) b - rightEval A D n / m = (w:ℝ)*z := by
  let M := w*m
  have he : (n:ℤ) ≡ b [ZMOD (M:ℤ)] := by
    rw [Int.natCast_modEq_iff]
    rw [← hb]
    exact (Nat.mod_modEq n M).symm
  have hd : intVal A D n ≡ intVal A D b [ZMOD (M:ℤ)] :=
    Int.ModEq.sum (fun j _ => (he.pow j).mul_left (D j))
  obtain ⟨z,hz⟩ := Int.modEq_iff_dvd.mp (hd.trans (Int.mod_modEq _ _).symm)
  have hz' := congrArg (fun z : ℤ => (z : ℝ)) hz
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast] at hz'
  refine ⟨z,?_⟩
  rw [rep,← intVal_cast,← sub_div,div_eq_iff (by positivity : (m:ℝ) ≠ 0)]
  refine hz'.trans ?_
  unfold M
  push_cast
  ring

theorem line_mem (D : RationalFilteredNilmanifold L s d) {U : L} {k : ℕ}
    (hu : (fun i => D.basis.repr U i) ∈ denominatorGrid k) (z : ℤ) :
    line D.filtration U ((↑(D.grid*k):ℝ)*z) ∈ D.realLattice := by
  obtain ⟨w,hw⟩ := hu
  let c : ℚ := (↑(D.grid*k):ℚ)*z
  let x : D.filtration.Group := ⟨c • U⟩
  have hx : D.basis.equivFun x.coord ∈ scaledIntegerGrid D.grid := by
    refine ⟨fun i => z * w i, ?_⟩
    funext i
    change D.basis.repr (c • U) i = (D.grid:ℚ)*↑(z*w i)
    have hw' : (k:ℚ)*D.basis.repr U i = w i := hw i
    rw [map_smul,Finsupp.smul_apply,smul_eq_mul,Int.cast_mul,← hw']
    unfold c
    push_cast
    ring
  have hx' := D.inner_grid hx
  change (⟨D.basis.equivFun.symm (D.basis.equivFun x.coord)⟩ : D.filtration.Group) ∈
    D.lattice at hx'
  rw [LinearEquiv.symm_apply_apply] at hx'
  refine Subgroup.mem_map.mpr ⟨x,hx',?_⟩
  apply NilpotentLieBCHGroup.ext
  change (1:ℝ) ⊗ₜ[ℚ] (c • U) = (↑(D.grid*k)*z:ℝ) • ((1:ℝ) ⊗ₜ[ℚ] U)
  rw [TensorProduct.tmul_smul,TensorProduct.smul_tmul',Rat.smul_def,
    TensorProduct.smul_tmul',smul_eq_mul,mul_one,mul_one]
  simp [c]

/-- The rational term in the logarithm is the only residue-dependent
correction on the right. -/
theorem right_log (A : ℕ) (D : ℕ → ℤ) (m : ℕ) (b : ℝ) (U : L) :
    ∃ r : Log (ℝ ⊗[ℚ] L), Degree A r ∧ ∀ n, valAt r n =
      (b - rightEval A D n / m) • ((1:ℝ) ⊗ₜ[ℚ] U) := by
  let V := (1:ℝ) ⊗ₜ[ℚ] U
  let a : ℕ → ℝ ⊗[ℚ] L := fun i => ((D i:ℝ)/m) • V
  let c : ℕ → ℝ ⊗[ℚ] L := fun _ => b • V
  refine ⟨polyLog 0 c - polyLog A a,
    degree_sub (degree_mono (degree_polyLog 0 c) (Nat.zero_le _)) (degree_polyLog A a),
    fun n => ?_⟩
  change VectorPolynomial.eval (fun _ => (n:ℚ)) (_-_) = _
  rw [map_sub]
  change valAt (polyLog 0 c) n - valAt (polyLog A a) n = _ • V
  rw [valAt_polyLog,valAt_polyLog,sub_smul]
  congr 1
  · simp [c]
  · rw [rightEval,coeffEval,sum_div,Finset.sum_smul]
    refine sum_congr rfl fun i _ => ?_
    rw [← Rat.cast_smul_eq_qsmul ℝ,Rat.cast_pow,Rat.cast_natCast]
    dsimp only [a]
    rw [smul_smul]
    congr 1
    ring

theorem scalar_log {f : Log (ℝ ⊗[ℚ] L)} {t : ℕ} (hf : Degree t f) (χ : L →ₗ[ℚ] ℚ) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ t ∧ ∀ n : ℕ,
      P.eval (n:ℝ) = Subdirect.realForm χ (valAt f n) := by
  let a := fun i => VectorPolynomial.coefficients f (Finsupp.single () i)
  let c := fun i => Subdirect.realForm χ (a i)
  refine ⟨∑ i ∈ range (t+1), Polynomial.C (c i) * Polynomial.X^i,?_,fun n => ?_⟩
  · exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi =>
      (Polynomial.natDegree_C_mul_le _ _).trans (by simpa using Nat.le_of_lt_succ (mem_range.mp hi))
  · rw [show f = polyLog t a from eq_polyLog hf,valAt_polyLog,map_sum,Polynomial.eval_finsetSum]
    apply sum_congr rfl
    intro i _
    rw [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,
      ← Rat.cast_smul_eq_qsmul ℝ,Rat.cast_pow,Rat.cast_natCast,map_smul,smul_eq_mul,mul_comm]

end Chowla.Horizontal
end
