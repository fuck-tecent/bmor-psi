import Mathlib
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C069MarkedGraph

/- Ordinary Chowla correlations of all orders, by Vlado Vojdanovski and Codex.
Adapted from https://github.com/Vlado-V/ordinary-chowla at
eb022d3b81880c295389e55757edebb56e03eb8d under Apache-2.0, see LICENSE.
This 4.36 port regroups the files, revises names, instances and proofs, and
uses the half-plane theorem from the pinned Dirichlet GRH development. -/

/- Includes material adapted from OpenAI, Quasipolynomial Bounds for
Arithmetic Progressions, openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1,
Apache-2.0. The cyclic transfer and lattice lemmas below are specialized or
restated using the verified ProgressionsPort library. -/

-- OAI.Combinatorics.Progressions.Lattices.SourceLatticeCover
noncomputable section
namespace OAI
namespace Erdos3

open Module NilpotentLieBCHGroup
open scoped Matrix
namespace RationalFilteredNilmanifold

theorem exists_intrinsic_source_cover :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L M : Type*} [LieRing L] [LieAlgebra ℚ L]
      [LieRing M] [LieAlgebra ℚ M] {s t d e : ℕ}
      (D : RationalFilteredNilmanifold L s d) (E : RationalFilteredNilmanifold M t e)
      (φ : L →ₗ⁅ℚ⁆ M) {p : ℝ}, 0 ≤ p → D.GeometryComplexityLE p → E.GeometryComplexityLE p →
      (∀ i j, rationalLogHeight (E.basis.repr (φ (D.basis j)) i) ≤ p) →
      ∃ Λ : Subgroup D.filtration.Group,
        Λ ≤ D.lattice ∧ (Λ.subgroupOf D.lattice).Characteristic ∧
        (Λ.subgroupOf D.lattice).Normal ∧ (Λ.subgroupOf D.lattice).FiniteIndex ∧
        (Λ.relIndex D.lattice : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        ∃ (N : ℕ) (hN : 0 < N)
          (hin : scaledIntegerGrid N ⊆ bchSubgroupCoordinates D.basis Λ)
          (hout : bchSubgroupCoordinates D.basis Λ ⊆ denominatorGrid N),
          (D.withLattice Λ N hN hin hout).GeometryComplexityLE ((p + C) ^ C) ∧
          Λ ≤ E.lattice.comap (mapOfSteps (hL := D.filtration.lowerCentralSeries_eq_bot)
            (hM := E.filtration.lowerCentralSeries_eq_bot) φ) := by
  let X : Polynomial ℕ := Polynomial.X
  let R := X + (X + 2) ^ 3
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (R + 2 * R ^ 2 + (R + 2) ^ 2)
  refine ⟨C, hC, ?_⟩
  intro L M _ _ _ _ s t d e D E φ p hp hD hE hφ
  classical
  let A := LinearMap.toMatrix D.basis E.basis φ.toLinearMap
  have hAb : (matrixDenominator A : ℝ) ≤ Real.exp ((p + 2) ^ 3) := by
    apply matrixDenominator_le_exp_power A hp 1
      (by simpa only [Fintype.card_fin] using hE.1)
      (by simpa only [Fintype.card_fin] using hD.1)
    intro i j
    have h := ((rationalLogHeight_le_iff _ p).mp (hφ i j)).2
    dsimp only [A]
    rw [LinearMap.toMatrix_apply]
    exact h.trans (Real.exp_le_exp.mpr (by simp only [pow_one]; linarith))
  let N₀ := E.grid * matrixDenominator A
  let Λ₀ := E.lattice.comap (mapOfSteps (hL := D.filtration.lowerCentralSeries_eq_bot)
    (hM := E.filtration.lowerCentralSeries_eq_bot) φ)
  have hN₀ : 0 < N₀ := Nat.mul_pos E.grid_pos (matrixDenominator_pos A)
  have hgrid : scaledIntegerGrid N₀ ⊆ bchSubgroupCoordinates D.basis Λ₀ := by
    rw [bchSubgroupCoordinates_comap_ofSteps
      (hL := D.filtration.lowerCentralSeries_eq_bot) D.basis E.basis φ E.lattice]
    intro x hx
    exact E.inner_grid (matrix_mulVec_fine_grid A E.grid hx)
  let r := p + (p + 2) ^ 3
  have hpr : p ≤ r := le_add_of_nonneg_right (pow_nonneg (by positivity) _)
  have hr : 0 ≤ r := hp.trans hpr
  have hN₀b : (N₀ : ℝ) ≤ Real.exp r := by
    rw [show (N₀ : ℝ) = (E.grid : ℝ) * matrixDenominator A by exact Nat.cast_mul _ _]
    exact (mul_le_mul hE.2.1 hAb (Nat.cast_nonneg _) (Real.exp_pos _).le).trans_eq
      (Real.exp_add _ _).symm
  obtain ⟨Λ, htarget, hΛ, hchar, hnormal, hfinite, hindex, N, hN, hNb, hin, hout⟩ :=
    D.filtration.exists_normal_cover_exp_quadratic D.basis D.lattice Λ₀
      D.grid N₀ D.grid_pos hN₀ D.inner_grid D.outer_grid hgrid hr
      (by simpa only [Fintype.card_fin] using hD.1.trans hpr)
      (hD.2.1.trans (Real.exp_le_exp.mpr hpr)) hN₀b
  have htotal : r + 2 * r ^ 2 + (r + 2) ^ 2 ≤ (p + C) ^ C := by
    simpa [X, R, r, Polynomial.eval₂_pow] using hbudget p hp
  have hrC : r ≤ (p + C) ^ C := by nlinarith [sq_nonneg r, sq_nonneg (r + 2)]
  have hiC : 2 * r ^ 2 ≤ (p + C) ^ C := by nlinarith [sq_nonneg (r + 2)]
  have hgC : (r + 2) ^ 2 ≤ (p + C) ^ C := by nlinarith [sq_nonneg r]
  exact ⟨Λ, hΛ, hchar, hnormal, hfinite, hindex.trans (Real.exp_le_exp.mpr hiC),
    N, hN, hin, hout,
    D.withLattice_geometry Λ N hN hin hout hD (hpr.trans hrC)
      (hNb.trans (Real.exp_le_exp.mpr hgC)), htarget⟩

end RationalFilteredNilmanifold
end Erdos3
end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NativeRationalRepresentatives
noncomputable section
namespace OAI
namespace Erdos3.RationalFilteredNilmanifold

open NilpotentLieBCHGroup
open scoped TensorProduct

theorem exists_intrinsic_rational_representatives (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type*} [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d : ℕ} (D : RationalFilteredNilmanifold L s d) (p : ℝ),
      0 ≤ p → D.GeometryComplexityLE p → ∀ q : ℕ, 0 < q → (q : ℝ) ≤ Real.exp p →
      ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        ∀ g : D.RealGroup, (D.basis.baseChange ℝ).equivFun g.coord ∈ realDenominatorGrid q →
          (∃ r : D.RealGroup,
            (∀ i, |(D.basis.baseChange ℝ).repr r.coord i| ≤ Real.exp ((p + C) ^ C)) ∧
            (D.basis.baseChange ℝ).equivFun r.coord ∈ realDenominatorGrid m ∧
            ∃ γ ∈ D.realLattice, g = r * γ) ∧
          (∃ r : D.RealGroup,
            (∀ i, |(D.basis.baseChange ℝ).repr r.coord i| ≤ Real.exp ((p + C) ^ C)) ∧
            (D.basis.baseChange ℝ).equivFun r.coord ∈ realDenominatorGrid m ∧
            ∃ γ ∈ D.realLattice, g = γ * r) := by
  obtain ⟨a, _, hrep⟩ := exists_realification_representatives_exp_bound s
  obtain ⟨b, _, hclosure⟩ := exists_real_bch_rational_closure s
  let X : Polynomial ℕ := Polynomial.X
  let P := (2 * X + 1 + Polynomial.C a) ^ a + (2 * X + 1 + Polynomial.C b) ^ b
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro L _ _ _ _ _ _ d D p hp hD q hq hqp
  let t := 2 * p + 1
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hpt : p ≤ t := by dsimp [t]; linarith
  let H := ⌈Real.exp p⌉₊
  have hH : (H : ℝ) ≤ Real.exp t := (ceil_exp_le_exp_add_one hp).trans
    (Real.exp_le_exp.mpr (by dsimp [t]; linarith))
  have hd : (Fintype.card (Fin d) : ℝ) ≤ t := by
    simpa only [Fintype.card_fin] using hD.1.trans hpt
  have hc : ∀ i j k, RationalHeightLE (lieStructureConstants D.basis i j k) H :=
    fun i j k => rationalHeightLE_ceil_exp (hD.2.2.1 i j k)
  have hprod : ((q * D.grid : ℕ) : ℝ) ≤ Real.exp t := by
    rw [Nat.cast_mul]
    calc
      _ ≤ Real.exp p * Real.exp p := mul_le_mul hqp hD.2.1 (Nat.cast_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (2 * p) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr (by dsimp [t]; linarith)
  obtain ⟨m, hm, hmb, _, hmul, _⟩ := hclosure D.basis H t
    D.filtration.lowerCentralSeries_eq_bot ht hd hH hc (q * D.grid)
    (Nat.mul_pos hq D.grid_pos) hprod
  have hsum : (t + a) ^ a + (t + b) ^ b ≤ (p + C) ^ C := by
    simpa [P, X, t, Polynomial.eval₂_pow] using hbudget p hp
  have haC : (t + a) ^ a ≤ (p + C) ^ C :=
    (le_add_of_nonneg_right (pow_nonneg (add_nonneg ht (Nat.cast_nonneg b)) _)).trans hsum
  have hbC : (t + b) ^ b ≤ (p + C) ^ C :=
    (le_add_of_nonneg_left (pow_nonneg (add_nonneg ht (Nat.cast_nonneg a)) _)).trans hsum
  have hright (g : D.RealGroup) (hg : (D.basis.baseChange ℝ).equivFun g.coord ∈ realDenominatorGrid q) :
      ∃ r : D.RealGroup,
        (∀ i, |(D.basis.baseChange ℝ).repr r.coord i| ≤ Real.exp ((p + C) ^ C)) ∧
        (D.basis.baseChange ℝ).equivFun r.coord ∈ realDenominatorGrid m ∧
        ∃ γ ∈ D.realLattice, g = r * γ := by
    obtain ⟨r, hr, γ, hγ, heq⟩ := hrep D.basis D.filtration.lowerCentralSeries_eq_bot
      D.lattice D.grid H t D.grid_pos D.inner_grid hc ht hd hH
      (hD.2.1.trans (Real.exp_le_exp.mpr hpt)) g
    have hγgrid := realification_subgroup_grid D.basis D.lattice D.grid D.outer_grid
      γ⁻¹ (D.realLattice.inv_mem hγ)
    have hrgrid : (D.basis.baseChange ℝ).equivFun r.coord ∈ realDenominatorGrid m := by
      have h := hmul g γ⁻¹
        (realDenominatorGrid_subset_of_dvd hq (dvd_mul_right q D.grid) hg)
        (realDenominatorGrid_subset_of_dvd D.grid_pos (dvd_mul_left D.grid q) hγgrid)
      simpa only [heq, mul_inv_cancel_right] using h
    exact ⟨r, fun i => (hr i).trans (Real.exp_le_exp.mpr haC), hrgrid, γ, hγ, heq⟩
  refine ⟨m, hm, hmb.trans (Real.exp_le_exp.mpr hbC), ?_⟩
  intro g hg
  refine ⟨hright g hg, ?_⟩
  have hginv : (D.basis.baseChange ℝ).equivFun g⁻¹.coord ∈ realDenominatorGrid q := by
    change (D.basis.baseChange ℝ).equivFun (-g.coord) ∈ _
    rw [map_neg]
    exact realDenominatorGrid_neg q hg
  obtain ⟨r, hr, hrgrid, γ, hγ, heq⟩ := hright g⁻¹ hginv
  refine ⟨r⁻¹, ?_, ?_, γ⁻¹, D.realLattice.inv_mem hγ, ?_⟩
  · intro i
    simpa only [coord_inv, map_neg, Finsupp.neg_apply, abs_neg] using hr i
  · change (D.basis.baseChange ℝ).equivFun (-r.coord) ∈ _
    rw [map_neg]
    exact realDenominatorGrid_neg m hrgrid
  · have h := congrArg (fun z : D.RealGroup => z⁻¹) heq
    simpa only [inv_inv, mul_inv_rev] using h

end Erdos3.RationalFilteredNilmanifold
end OAI
end

-- Chowla.Freeze.Cover
/-! # A common lattice for every right factor of one denominator

First shrink the target lattice to lie in every rational conjugate.
Then take a single controlled source cover for that target. Neither
choice uses the coefficients of an individual trajectory.
-/

noncomputable section

noncomputable section
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open OAI.Erdos3.NilpotentLieBCHGroup
open scoped TensorProduct

namespace Chowla.Freeze

variable {K L : Type*} [LieRing K] [LieAlgebra ℚ K] [LieRing L] [LieAlgebra ℚ L]
  {s d e : ℕ} (B : RationalFilteredNilmanifold K s e) (D : RationalFilteredNilmanifold L s d)
  (ι : K →ₗ⁅ℚ⁆ L)

private def stable (q : ℕ) : Subgroup D.filtration.Group :=
  ⨅ z : {z : D.filtration.Group // D.basis.equivFun z.coord ∈ denominatorGrid q},
    D.lattice.map (MulAut.conj z.val).toMonoidHom

private lemma compatible {q : ℕ} (hq : 0 < q)
    (hb : B.lattice ≤ (stable D q).comap
      (mapOfSteps (hL := B.filtration.lowerCentralSeries_eq_bot)
        (hM := D.filtration.lowerCentralSeries_eq_bot) ι)) : Compatible B D ι q := by
  intro r hr x hx
  obtain ⟨z,hz,rfl⟩ := (realification_grid_iff
    (hnil := D.filtration.lowerCentralSeries_eq_bot) D.basis q hq r).mp hr
  obtain ⟨y,hy,rfl⟩ := Subgroup.mem_map.mp hx
  let f := mapOfSteps (hL := B.filtration.lowerCentralSeries_eq_bot)
    (hM := D.filtration.lowerCentralSeries_eq_bot) ι
  have hm : f y ∈ stable D q := hb hy
  have hz' := Subgroup.mem_iInf.mp hm ⟨z,hz⟩
  obtain ⟨v,hv,he⟩ := Subgroup.mem_map.mp hz'
  have hv' : z⁻¹ * f y * z = v := by
    rw [← he]
    change z⁻¹ * (z*v*z⁻¹) * z = v
    group
  unfold incl
  rw [realificationMap_realificationHom_ofSteps,← map_inv,← map_mul,← map_mul]
  exact Subgroup.mem_map.mpr ⟨v,hv,congrArg realificationHom hv'.symm⟩

theorem exists_cover (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {K L : Type*} [LieRing K] [LieAlgebra ℚ K] [LieRing L] [LieAlgebra ℚ L]
      {d e : ℕ} (B : RationalFilteredNilmanifold K s e) (D : RationalFilteredNilmanifold L s d)
      (ι : K →ₗ⁅ℚ⁆ L) (p : ℝ),
      0 ≤ p → B.GeometryComplexityLE p → D.GeometryComplexityLE p →
      (∀ i j, rationalLogHeight (D.basis.repr (ι (B.basis j)) i) ≤ p) →
      ∀ q : ℕ, 0 < q → (q:ℝ) ≤ Real.exp p →
        ∃ E : RationalFilteredNilmanifold K s e,
          E.filtration = B.filtration ∧ E.basis = B.basis ∧
          E.GeometryComplexityLE ((p+C)^C) ∧ Compatible E D ι q := by
  obtain ⟨a,_,hconj⟩ := exists_uniform_conjugated_inner_grid s
  obtain ⟨b,_,hsource⟩ := exists_intrinsic_source_cover
  let X : Polynomial ℕ := Polynomial.X
  let U := X+1+(X+1+Polynomial.C a)^a
  let W := U+(U+2)^2
  obtain ⟨C,hC,hbud⟩ := exists_natPolynomial_eval_budget ((W+Polynomial.C b)^b)
  refine ⟨C,hC,?_⟩
  intro K L _ _ _ _ d e B D ι p hp hB hD hι q hq hqp
  have hpp : p ≤ p+1 := le_add_of_nonneg_right zero_le_one
  have he1 := Real.exp_le_exp.mpr hpp
  obtain ⟨m,hm,hmb,hmg⟩ := hconj D.basis D.filtration.lowerCentralSeries_eq_bot
    D.lattice D.grid q ⌈Real.exp p⌉₊ (p+1) D.grid_pos hq D.inner_grid (hp.trans hpp)
    (by simpa only [Fintype.card_fin] using hD.1.trans hpp)
    (ceil_exp_le_exp_add_one hp) (fun i j k => rationalHeightLE_ceil_exp (hD.2.2.1 i j k))
    (hD.2.1.trans he1) (hqp.trans he1)
  have ht : scaledIntegerGrid m ⊆ bchSubgroupCoordinates D.basis (stable D q) := by
    intro x hx
    change (⟨D.basis.equivFun.symm x⟩ : D.filtration.Group) ∈ stable D q
    exact Subgroup.mem_iInf.mpr (fun z => hmg z.val z.property hx)
  let u := p+1+(p+1+a)^a
  have hpu : p ≤ u := hpp.trans (le_add_of_nonneg_right (by positivity))
  have hu := hp.trans hpu
  obtain ⟨Λ,hΛ,_,_,_,_,_,N,hN,hNb,hin,hout⟩ :=
    D.filtration.exists_normal_cover_exp_quadratic D.basis D.lattice (stable D q)
      D.grid m D.grid_pos hm D.inner_grid D.outer_grid ht hu
      (by simpa only [Fintype.card_fin] using hD.1.trans hpu)
      (hD.2.1.trans (Real.exp_le_exp.mpr hpu))
      (hmb.trans (Real.exp_le_exp.mpr (le_add_of_nonneg_left (hp.trans hpp))))
  let w := u+(u+2)^2
  have hpw : p ≤ w := hpu.trans (le_add_of_nonneg_right (sq_nonneg _))
  let D' := D.withLattice Λ N hN hin hout
  have hD' : D'.GeometryComplexityLE w := D.withLattice_geometry Λ N hN hin hout hD hpw
    (hNb.trans (Real.exp_le_exp.mpr (le_add_of_nonneg_left hu)))
  obtain ⟨Γ,_,_,_,_,_,k,hk,ki,ko,hE,hΓ⟩ :=
    hsource B D' ι (hp.trans hpw) (hB.mono B hpw) hD' (fun i j => (hι i j).trans hpw)
  let E := B.withLattice Γ k hk ki ko
  have htotal : (w+b)^b ≤ (p+C)^C := by
    simpa [X,W,U,u,w,Polynomial.eval₂_pow] using hbud p hp
  refine ⟨E,rfl,rfl,hE.mono E htotal,compatible E D ι hq ?_⟩
  exact fun _ hx => hΛ (hΓ hx)

end Chowla.Freeze
end
end

-- Chowla.Freeze.Native
/-! # Quantitative freezing on one long arithmetic progression

The weighted form only needs an equality of observable values on the
input interval, so the factorization may hold modulo a lattice factor.
-/

noncomputable section

noncomputable section
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold Finset
open scoped TensorProduct BigOperators

namespace Chowla.Freeze

theorem exists_weighted (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type*} [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d : ℕ} (D : RationalFilteredNilmanifold L s d) (T : D.Niltest wt)
      (E b R : Poly D) (H : ℝ) (ℓ : ℕ) (p : ℝ) (m : ℕ) (w : ℕ → ℂ),
      1 ≤ p → Real.exp ((p+C)^C) ≤ H → Real.exp (-p)*H ≤ ℓ → (ℓ:ℝ) ≤ Real.exp p*H →
      T.ComplexityLE p → (∀ i < ℓ, ‖w i‖ ≤ 1) →
      (∀ i < ℓ, T.eval (fun _ => i) = sample D T.observable b (valAt D i E) (valAt D i R) i) →
      D.filtration.PolynomialSlowBound D.basis wt (fun _ => H) (Real.exp p) E →
      D.filtration.PolynomialRationalGrid D.basis wt m R → 0 < m → (m:ℝ) ≤ Real.exp p →
      Real.exp (-p) ≤ ‖𝔼 j ∈ range ℓ, w j * T.eval (fun _ => j)‖ →
      Weighted D T.observable b H ℓ (Real.exp ((p+C)^C)) w := by
  obtain ⟨a,_,hslow⟩ := exists_slow s
  obtain ⟨b',_,hperiod⟩ := exists_period s
  obtain ⟨c,_,hreps⟩ := exists_intrinsic_rational_representatives s
  obtain ⟨C,hC,hlim⟩ := limits a b' c
  refine ⟨C,hC,?_⟩
  intro L _ _ _ _ _ _ d D T E b R H ℓ p m w hp hH hlo hhi hT hw hf hE hR hm hmp hsig
  have hp0 := zero_le_one.trans hp
  have hh := (Real.exp_pos _).trans_le hH
  have hℓ := (mul_pos (Real.exp_pos _) hh).trans_le hlo
  obtain ⟨B,hB,hpB,hprod,ha,hb,hc,hV⟩ := hlim p hp0
  have hBV : B ≤ Real.exp ((p+C)^C) := by linarith only [hB,big hB hV]
  obtain ⟨hsize,hdist⟩ := hslow D p H ℓ hp0 hT.1 hh hℓ hhi E hE
  obtain ⟨t,ht,htb,htp⟩ := hperiod D p hp hT.1 m hm hmp
  obtain ⟨q,hq,hqb,hrep⟩ := hreps D p hp0 hT.1 m hm hmp
  rw [Real.exp_neg] at hlo hsig
  have hlow : H ≤ ℓ*B := by
    have h := (inv_mul_le_iff₀ (Real.exp_pos p)).mp hlo
    rw [mul_comm] at h
    exact h.trans (mul_le_mul_of_nonneg_left hpB (Nat.cast_nonneg ℓ))
  have hsignal := (inv_anti₀ (Real.exp_pos _) hpB).trans hsig
  refine weighted_of_bounds T E b R w hw hf hB hV hH hlow hsignal ht (htb.trans hb)
    (fun x hx i => (hsize x (Nat.cast_le.mpr hx.le) i).trans (ha.trans hBV)) ?_ ?_
  · intro x hx y hy δ hδ hxy
    have hlip : (T.lipBound:ℝ) ≤ Real.exp p := by
      linarith only [Niltest.observable_budget hT,T.normBound.coe_nonneg]
    have hh' := hdist x y (Nat.cast_le.mpr hx.le) (Nat.cast_le.mpr hy.le) δ hδ hxy
    refine (mul_le_mul_of_nonneg_left hh' T.lipBound.coe_nonneg).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right hlip (Real.exp_pos _).le).trans hprod) hδ
  intro x _
  obtain ⟨r,hbr,hgr,γ,hγ,he⟩ := (hrep _ (grid_value hR x)).1
  refine ⟨r,fun i => (hbr i).trans (hc.trans hBV),⟨q,hq,hqb.trans (hc.trans hBV),hgr⟩,?_⟩
  intro j
  refine (htp R hR (x+t*j) x (Nat.add_mul_mod_self_left _ _ _)).trans ?_
  rw [he]
  exact QuotientGroup.mk_mul_of_mem _ hγ

theorem exists_freezing (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type*} [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d : ℕ} (D : RationalFilteredNilmanifold L s d) (T : D.Niltest wt)
      (E b R : Poly D) (H : ℝ) (ℓ : ℕ) (p : ℝ) (m : ℕ),
      1 ≤ p → Real.exp ((p+C)^C) ≤ H → Real.exp (-p)*H ≤ ℓ → (ℓ:ℝ) ≤ Real.exp p*H →
      T.ComplexityLE p → E*b*R = D.filtration.realification.polynomialOrbitCoordinates wt T.orbit →
      D.filtration.PolynomialSlowBound D.basis wt (fun _ => H) (Real.exp p) E →
      D.filtration.PolynomialRationalGrid D.basis wt m R → 0 < m → (m:ℝ) ≤ Real.exp p →
      Real.exp (-p) ≤ ‖𝔼 j ∈ range ℓ, T.eval (fun _ => j)‖ →
      Conclusion T b H ℓ (Real.exp ((p+C)^C)) := by
  obtain ⟨C,hC,h⟩ := exists_weighted s
  refine ⟨C,hC,?_⟩
  intro L _ _ _ _ _ _ d D T E b R H ℓ p m hp hH hlo hhi hT he hE hR hm hmp hsig
  apply unweighted
  refine h D T E b R H ℓ p m _ hp hH hlo hhi hT (by simp) ?_ hE hR hm hmp
    (by simpa only [one_mul] using hsig)
  intro i _
  rw [sample,← map_mul,← map_mul,he]
  rfl

end Chowla.Freeze
end
end

-- Chowla.Freeze.Pullbacks
/-! # One child model per denominator, selected before the trajectories -/

noncomputable section

noncomputable section
open OAI.Erdos3
open scoped TensorProduct

namespace Chowla.Freeze

private theorem pullback_limits (a b c d : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
      (p+a)^a ≤ (p+C)^C ∧ Real.exp ((p+b)^b) ≤ Real.exp ((p+C)^C) ∧
        ∃ M : ℕ, (M:ℝ) ≤ Real.exp ((p+C)^C) ∧
          Real.exp ((p+c)^c) ≤ M ∧ Real.exp ((p+d)^d) ≤ M := by
  let X : Polynomial ℕ := Polynomial.X
  let U := (X+Polynomial.C a)^a + (X+Polynomial.C b)^b +
    (X+Polynomial.C c)^c + (X+Polynomial.C d)^d
  obtain ⟨C,hC,hbudget⟩ := exists_natPolynomial_eval_budget (U+1)
  refine ⟨C,hC,fun p hp => ?_⟩
  let u := (p+a)^a + (p+b)^b + (p+c)^c + (p+d)^d
  have hu : 0 ≤ u := by unfold u; positivity
  have ha : 0 ≤ (p+a)^a := by positivity
  have hb : 0 ≤ (p+b)^b := by positivity
  have hc : 0 ≤ (p+c)^c := by positivity
  have hd : 0 ≤ (p+d)^d := by positivity
  have ht : u+1 ≤ (p+C)^C := by simpa [U,X,u,Polynomial.eval₂_pow] using hbudget p hp
  refine ⟨?_,Real.exp_le_exp.mpr ?_,⌈Real.exp u⌉₊,
    (ceil_exp_le_exp_add_one hu).trans (Real.exp_le_exp.mpr ht),
    (Real.exp_le_exp.mpr ?_).trans (Nat.le_ceil _),
    (Real.exp_le_exp.mpr ?_).trans (Nat.le_ceil _)⟩
  all_goals unfold u at *; linarith

theorem exists_pullbacks (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {K L : Type*} [LieRing K] [LieAlgebra ℚ K] [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] K)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] K)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] K)] [T2Space (ℝ ⊗[ℚ] K)]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d e : ℕ} (B : RationalFilteredNilmanifold K s e) (D : RationalFilteredNilmanifold L s d)
      (ι : K →ₗ⁅ℚ⁆ L) (p : ℝ),
      1 ≤ p → B.GeometryComplexityLE p → D.GeometryComplexityLE p →
      (∀ i j, rationalLogHeight (D.basis.repr (ι (B.basis j)) i) ≤ p) →
      ∀ q : ℕ, 0 < q → (q:ℝ) ≤ Real.exp p →
        ∃ E : RationalFilteredNilmanifold K s e,
          E.filtration = B.filtration ∧ E.basis = B.basis ∧
          E.GeometryComplexityLE ((p+C)^C) ∧
          ∃ t M : ℕ, 0 < t ∧ (t:ℝ) ≤ Real.exp ((p+C)^C) ∧ (M:ℝ) ≤ Real.exp ((p+C)^C) ∧
          ∀ hι : ∀ j x, x ∈ E.filtration.layer j → ι x ∈ D.filtration.layer j,
          ∀ N : ℕ, 0 < N → ∀ a r : Transport.Orbit D.filtration.realification,
            D.filtration.PolynomialSlowBound D.basis wt (fun _ => (N:ℝ)) (Real.exp p)
              (orbitCoord D a) →
            D.filtration.PolynomialRationalGrid D.basis wt q (orbitCoord D r) →
            Pullback E D ι hι N t M a r := by
  obtain ⟨A,_,hmodel⟩ := exists_cover s
  obtain ⟨B',_,hperiod⟩ := exists_period s
  obtain ⟨a,_,hslow⟩ := exists_slow s
  obtain ⟨b,_,hmaps⟩ := exists_maps s a
  obtain ⟨C,hC,hlimit⟩ := pullback_limits A B' a b
  refine ⟨C,hC,?_⟩
  intro K L _ _ _ _ _ _ _ _ _ _ _ _ d e B D ι p hp hB hD hι q hq hqp
  have hp0 := zero_le_one.trans hp
  obtain ⟨hA,hB',M,hM,ha,hb⟩ := hlimit p hp0
  obtain ⟨E,hEF,hEb,hE,hcompat⟩ := hmodel B D ι p hp0 hB hD hι q hq hqp
  obtain ⟨t,ht,htb,hper⟩ := hperiod D p hp hD q hq hqp
  have hm := hmaps E D ι p hp0 hB.1 hD (by rw [hEb]; exact hι) q hcompat
  refine ⟨E,hEF,hEb,hE.mono E hA,t,M,ht,htb.trans hB',hM,?_⟩
  intro hπ N hN A₀ R₀ hslowA hrat
  have hN' : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  obtain ⟨hs,hd⟩ := hslow D p N N hp0 hD hN' hN'
    (le_mul_of_one_le_left hN'.le (Real.one_le_exp hp0)) (orbitCoord D A₀) hslowA
  exact pullback_of_maps E D ι hπ A₀ R₀ hN ha hb hm
    (fun _ h => hs _ (Nat.cast_le.mpr h.le))
    (fun _ h _ k => hd _ _ (Nat.cast_le.mpr h.le) (Nat.cast_le.mpr k.le))
    hrat (hper _ hrat)

end Chowla.Freeze
end
end

-- Chowla.StepDrop.Prepare
/-! # Absorbing the terminal lattice constant and freezing the two outer factors -/

noncomputable section

noncomputable section
open OAI.Erdos3
open scoped TensorProduct BigOperators

namespace Chowla.StepDrop

universe u

variable {L : Type u} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  {D : RationalFilteredNilmanifold L (s+1) d}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {T : D.Niltest wt} {H p : ℝ}

abbrev Refilter.middle (B : Refilter D T H p) : PolyGroup D.filtration.realification :=
  push B.E.filtration D.filtration B.φ B.filtered B.Y

abbrev Refilter.last (B : Refilter D T H p) : PolyGroup D.filtration.realification :=
  B.Z * D.filtration.realification.adaptedConstantGroupHom wt B.κ

theorem Refilter.identity (B : Refilter D T H p) :
    B.X * B.middle * B.last = traj D T := by
  unfold Refilter.last
  rw [← mul_assoc]
  exact B.exactness

theorem Refilter.absorb (B : Refilter D T H p) {c : ℕ} (hc : ProductLaw.{u} (s+1) c)
    (w : Fin d → ℕ) (hw : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ w i}))
    (hp : 0 ≤ p) (hH : 0 < H) (hD : D.GeometryComplexityLE p) :
    Outer D H ((p+c)^c) B.X B.last := by
  have hl := outer_lattice D hD hH B.κ B.lattice
  have hx : Outer D H p B.X (D.filtration.realification.adaptedConstantGroupHom wt B.κ) :=
    ⟨B.outer.1,hl.2⟩
  have hz : Outer D H p 1 B.Z := ⟨hl.1,B.outer.2⟩
  simpa only [mul_one] using hc D w hw hp hH hD hx hz

structure Prepared (B : Refilter D T H p) (r : ℝ) where
  a : D.RealGroup
  b : D.RealGroup
  left : Chowla.Freeze.Bounded D a (Real.exp r)
  right : Chowla.Freeze.Rational D b (Real.exp r)
  outer : Outer D H r B.X B.last
  hits : Hit (Chowla.Freeze.sample D T.observable B.middle a b) H r

theorem prepare (s : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {L : Type u} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L (s+1) d) (w : Fin d → ℕ),
      (∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ w i})) →
      ∀ (T : D.Niltest wt) (n : ℕ) (p H : ℝ) (B : Refilter D T H p),
      1 ≤ p → T.ComplexityLE p → Real.exp ((p+A)^A) ≤ H →
      Real.exp (-p)*H ≤ n → (n:ℝ) ≤ Real.exp p*H →
      Real.exp (-p) ≤ ‖𝔼 i ∈ Finset.range n, T.eval (fun _ => i)‖ →
      Nonempty (Prepared B ((p+A)^A)) := by
  obtain ⟨c,hc,hmul⟩ := product_law.{u} (s+1)
  obtain ⟨b,hb,hfreeze⟩ := Chowla.Freeze.exists_freezing.{u} (s+1)
  obtain ⟨A,hA,hcost⟩ := compose c b
  refine ⟨A,hA,?_⟩
  intro L _ _ d _ _ _ _ D w hw T n p H B hp hT hH hn hn' hB
  have hp' : 0 ≤ p := by linarith
  have hH' := (Real.exp_pos _).trans_le hH
  let r := (p+c)^c
  have hpr : p ≤ r := growth hc hp'
  have hr := hp'.trans hpr
  have hcost' := hcost p hp'
  have hrb := growth hb hr
  have hpr' := Real.exp_le_exp.mpr (neg_le_neg hpr)
  have ho := B.absorb hmul w hw hp' hH' hT.1
  obtain ⟨m,hm,hm',hz⟩ := ho.2
  have hhi := hn'.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hpr) hH'.le)
  have hlow := (mul_le_mul_of_nonneg_right hpr' hH'.le).trans hn
  have hF := hfreeze D T B.X B.middle B.last H n r m (hp.trans hpr)
    ((Real.exp_le_exp.mpr hcost').trans hH) hlow hhi (hT.mono hpr) B.identity ho.1 hz hm hm'
    (hpr'.trans hB)
  obtain ⟨a,z,ha,⟨q,hq,hq',hz'⟩,hh⟩ := freeze_hit D T B.middle
    (hhi.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hrb) hH'.le)) hF
  have hex := Real.exp_le_exp.mpr hcost'
  exact ⟨⟨a,z,fun i => (ha i).trans hex,⟨q,hq,hq'.trans hex,hz'⟩,
    ho.mono D hH' (hrb.trans hcost'),hh.mono hH' hcost'⟩⟩

end Chowla.StepDrop
end
end

-- Chowla.StepDrop.Model
/-! # Choosing a lattice on the refiltered subgroup

The right rational translation need not normalize the original lattice.
A finite-index change on the source suffices. The filtration is
unchanged, hence the middle polynomial still pushes forward exactly. -/

noncomputable section

noncomputable section
open OAI.Erdos3
open scoped TensorProduct

namespace Chowla.StepDrop

universe u

variable {L M : Type u} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s d : ℕ} {D : RationalFilteredNilmanifold L (s+1) d}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {T : D.Niltest wt} {H p : ℝ}

theorem Branch.weaken (B : Branch D T H p) {r : ℝ} (hH : 0 < H) (hpr : p ≤ r) :
    Nonempty (Branch D T H r) := by
  have he := Real.exp_le_exp.mpr hpr
  have hneg := Real.exp_le_exp.mpr (neg_le_neg hpr)
  have hM := mul_le_mul_of_nonneg_right he hH.le
  exact ⟨{
    M := B.M, e := B.e, E := B.E, cost := B.cost.mono B.E hpr
    f := B.f, Q := B.Q, top := B.top, w := B.w, adapted := B.adapted
    φ := B.φ, filtered := B.filtered, inj := B.inj
    embedding := B.embedding.mono B.E D hpr
    projection := B.projection.mono B.E B.Q hpr
    S := B.S, complexity := B.complexity.mono hpr
    a := B.a, q := B.q, n := B.n, shift := B.shift.trans hM
    pos := B.pos, stride := B.stride.trans he
    lower := (mul_le_mul_of_nonneg_right hneg hH.le).trans B.lower
    upper := B.upper.trans hM, bias := hneg.trans B.bias
    left := B.left, right := B.right, obs := B.obs
    Y := B.Y, curve := B.curve, X := B.X, Z := B.Z
    outer := B.outer.mono D hH hpr, exactness := B.exactness
  }⟩

omit [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)] in
theorem change_source {F G : NilpotentLieFiltration M (s+1)} (h : F = G)
    (φ : M →ₗ⁅ℚ⁆ L) (hF : Filtered F D.filtration φ.toLinearMap)
    (hG : Filtered G D.filtration φ.toLinearMap) (Y : PolyGroup G.realification) :
    ∃ Y' : PolyGroup F.realification, push F D.filtration φ hF Y' = push G D.filtration φ hG Y := by
  subst F
  exact ⟨Y,rfl⟩

theorem model_branch (s : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {L : Type u} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L (s+1) d) (T : D.Niltest wt) (p H r : ℝ)
      (B : Refilter D T H p), 0 ≤ r → p ≤ r → 0 < H → T.ComplexityLE r →
      Prepared B r → Nonempty (Branch D T H ((r+A)^A)) := by
  obtain ⟨a,ha,hcover⟩ := Chowla.Freeze.exists_cover.{u,u} (s+1)
  obtain ⟨b,_,hmaps⟩ := Chowla.Freeze.exists_maps.{u,u} (s+1) 1
  obtain ⟨c,_,hbranch⟩ := quotient_branch.{u} s
  let V : Polynomial ℕ := (Polynomial.X + Polynomial.C a)^a
  obtain ⟨A,hA,hcost⟩ := exists_natPolynomial_eval_budget
    ((V + (V+Polynomial.C b)^b + Polynomial.C c)^c)
  refine ⟨A,hA,?_⟩
  intro L _ _ d _ _ _ _ D T p H r B hr hpr hH hT P
  obtain ⟨m,hm,hm',hg⟩ := P.right
  obtain ⟨E,hEF,hEb,hE,hcomp⟩ := hcover B.E D B.φ r hr (B.cost.mono B.E hpr)
    hT.1 (fun i j => (B.embedding j i).trans hpr) m hm hm'
  obtain ⟨τ,hadd,hsmul,ht2,_⟩ :=
    exists_realification_topology_of_grid E.basis E.lattice E.grid E.grid_pos E.outer_grid
  let v := (r+a)^a
  let l := (v+b)^b
  let q := v+l
  have hrv : r ≤ v := growth ha hr
  have hv := hr.trans hrv
  have hl : 0 ≤ l := by dsimp [l]; positivity
  have hvq : v ≤ q := le_add_of_nonneg_right hl
  have hrq := hrv.trans hvq
  have hφ : Filtered E.filtration D.filtration B.φ.toLinearMap := by
    rw [hEF]
    exact B.filtered
  have hinv : TopInvariant D T E.filtration B.φ := by
    rw [hEF]
    exact B.invariant
  have hM : MatrixBound E D B.φ.toLinearMap v := by
    intro i j
    rw [hEb]
    exact (B.embedding i j).trans (hpr.trans hrv)
  have hleft : Chowla.Freeze.Bounded D P.a (Real.exp ((v+((1:ℕ):ℝ))^1)) :=
    fun i => (P.left i).trans (Real.exp_le_exp.mpr (by rw [pow_one,Nat.cast_one];linarith))
  obtain ⟨f,hf,hval⟩ := hmaps E D B.φ v hv hE.1 (hT.1.mono D hrv)
    (fun i j => hM j i) m hcomp P.a P.b hleft hg
  obtain ⟨Y,hY⟩ := change_source (D := D) hEF B.φ hφ B.filtered B.Y
  obtain ⟨U,hU,htraj,hobs⟩ := frozen_test D E T Y B.φ hl (hT.mono hrv) hE P.a P.b f hf hval
  have he : B.X * push E.filtration D.filtration B.φ hφ Y * B.last = traj D T := by
    rw [hY]
    exact B.identity
  have hh : Hit (Chowla.Freeze.sample D T.observable
      (push E.filtration D.filtration B.φ hφ Y) P.a P.b) H q := by
    rw [hY]
    exact P.hits.mono hH hrq
  obtain ⟨out⟩ := hbranch D E T U q H (hr.trans hrq) hH hU B.φ hφ B.inj
    (hM.mono E D hvq) hinv P.a P.b B.X B.last Y hobs htraj he
    (P.outer.mono D hH hrq) hh
  apply out.weaken hH
  simpa [q,l,v,V,Polynomial.eval₂_pow] using hcost r hr

end Chowla.StepDrop
end
end

-- Chowla.Pair.LatticeModel
noncomputable section
noncomputable section
open Finset
namespace Chowla.LocalLift

open OAI.Erdos3
open scoped TensorProduct
open Transport (rem progression Quality)
open Orbit.Affine (Pulls)

variable {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {s d e n k P H Q Q' m : ℕ} {u q ε : ℝ}
  {D : RationalFilteredNilmanifold L s d} {B : RationalFilteredNilmanifold M s e}
  {π : L →ₗ⁅ℚ⁆ M}

/-- The source of the child trajectories is specified by its filtration.
The readout, metric and lattice come from E and are allowed to vary. -/
theorem lattice_of_model (A : Data D B π (k+1) u)
    (K : LieSubalgebra ℚ L) [TopologicalSpace (ℝ ⊗[ℚ] K)]
    [IsTopologicalAddGroup (ℝ ⊗[ℚ] K)] [ContinuousSMul ℝ (ℝ ⊗[ℚ] K)]
    [T2Space (ℝ ⊗[ℚ] K)]
    (F : NilpotentLieFiltration K s)
    (hF : ∀ j, ∀ x ∈ F.layer j, K.incl x ∈ D.filtration.layer j)
    (E : RationalFilteredNilmanifold K s n) (he : E.filtration = F)
    (R : Data E B (π.comp K.incl) k q)
    (g : Paths B.filtration)
    (hg : g ∈ (A.orbit.π.comp (Direct.projectOrbit F D.filtration K.incl hF)).range)
    (hQ' : 1 ≤ Q') (hq' : (Q':ℝ) ≤ Real.exp q) {t W : ℕ}
    (ht : 0 < t) (ht' : Q*t ≤ Q') (hW : Q*(W+1) ≤ Q')
    (hpull : ∀ hι : ∀ j x, x ∈ E.filtration.layer j → K.incl x ∈ D.filtration.layer j,
      ∀ a r : Paths D.filtration,
      D.filtration.PolynomialSlowBound D.basis Freeze.wt (fun _ => (↑(P*H))) (Real.exp u)
        (Freeze.orbitCoord D a) →
      D.filtration.PolynomialRationalGrid D.basis Freeze.wt m (Freeze.orbitCoord D r) →
      Freeze.Pullback E D K.incl hι (P*H) t W a r) :
    LatticeChild A (Direct.projectOrbit F D.filtration K.incl hF) g P H Q Q' m q := by
  subst F
  let ι := Direct.projectOrbit E.filtration D.filtration K.incl hF
  have hπ : A.orbit.π.comp ι = R.orbit.π :=
    projection_comp E.filtration D.filtration B.filtration K.incl π
      hF A.layers R.layers (fun _ => rfl)
  have hr : g ∈ R.orbit.π.range := by rw [← hπ]; exact hg
  refine ⟨E.Space,R.orbit,?_,?_,.intrinsic R hQ' hq' hr,?_⟩
  · exact fun x => (DFunLike.congr_fun hπ x).symm
  · intro p b x
    refine ⟨Transport.reverse E.filtration.realification p b x,?_,?_⟩
    · change progression D.filtration.realification p b
        (Direct.projectOrbit E.filtration D.filtration K.incl hF
          (Transport.reverse E.filtration.realification p b x)) = _
      rw [← Direct.projectOrbit_progression,Transport.progression_reverse]
    · intro i
      rw [← R.progression_read,Transport.progression_reverse]
  · intro a r hs hgrid
    exact ⟨t,W,ht,ht',hW,hpull hF a r hs hgrid⟩

theorem lattice_budget (c : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ u : ℝ, 1 ≤ u →
      let v := (u+c)^c
      u+v+2 ≤ (u+C)^C ∧ (v+2)^4 ≤ (u+C)^C := by
  let X : Polynomial ℕ := Polynomial.X
  let V := (X + Polynomial.C c)^c
  obtain ⟨C,hC,h⟩ := exists_natPolynomial_eval_budget
    (X+V+2+(V+2)^4)
  refine ⟨C,hC,fun u hu => ?_⟩
  let v := (u+c)^c
  have hu₀ : 0 ≤ u := zero_le_one.trans hu
  have h₁ : u+v+2+(v+2)^4 ≤ (u+C)^C := by
    simpa [X,V,v,Polynomial.eval₂_pow] using h u hu₀
  have hv : 0 ≤ v := by unfold v; positivity
  exact ⟨(le_add_of_nonneg_right (by positivity : 0 ≤ (v+2)^4)).trans h₁,
    (le_add_of_nonneg_left (by positivity : 0 ≤ u+v+2)).trans h₁⟩

theorem lattice_size {v : ℝ} (hv : 0 ≤ v) (hQ : (Q:ℝ) ≤ Real.exp u)
    {y : ℕ} (hy : (y:ℝ) ≤ Real.exp v) :
    Q*(y+1) ≤ ⌈Real.exp (u+v+1)⌉₊ := by
  have h₁ : (y:ℝ)+1 ≤ Real.exp v * Real.exp 1 := by
    calc
      _ ≤ Real.exp v * 2 := by linarith [Real.one_le_exp hv]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp 1])
        (Real.exp_pos _).le
  apply (Nat.cast_le (α := ℝ)).mp
  refine le_trans ?_ (Nat.le_ceil _)
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Real.exp_add,Real.exp_add,mul_assoc]
  exact mul_le_mul hQ h₁ (by positivity) (Real.exp_pos _).le

end Chowla.LocalLift
end
end

-- Chowla.Pair.Lattice
noncomputable section
noncomputable section
open Finset
namespace Chowla.LocalLift

open OAI.Erdos3
open scoped TensorProduct
open Transport (rem progression Quality)

/-- Lattice children of a subgroup comparison. The denominator range
is chosen once from u, independent of the prime, test and row data.
The same logarithmic budget q suffices for every child. -/
theorem lattice_children (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L M : Type} [LieRing L] [LieAlgebra ℚ L]
      [LieRing M] [LieAlgebra ℚ M]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d e n k : ℕ} {D : RationalFilteredNilmanifold L s d}
      {B : RationalFilteredNilmanifold M s e} {π : L →ₗ⁅ℚ⁆ M}
      {u : ℝ} (A : Data D B π (k+1) u), 1 ≤ u →
      ∀ {P H Q : ℕ} {ε : ℝ}, 0 < P → 0 < H → 1 ≤ Q → (Q:ℝ) ≤ Real.exp u → 0 ≤ ε →
      ∀ (K : LieSubalgebra ℚ L) {v : L}, v ∉ K → π v = 0 →
      ∀ (E : RationalFilteredNilmanifold K s n),
        E.filtration = D.filtration.restrictLieSubalgebra K → E.GeometryComplexityLE u →
        (∀ i j, rationalLogHeight (D.basis.repr (K.incl (E.basis i)) j) ≤ u) →
      ∀ (g : Paths B.filtration) (z : Paths B.filtration × Paths B.filtration),
        rem g z ∈ (A.orbit.π.comp (subgroupPaths D K)).range →
      ∀ new : Transport.Bound (Paths D.filtration), Realizes A P H new z →
      ∀ q : ℝ, (u+C)^C ≤ q →
        A.orbit.Children (progression B.filtration.realification) g (P*H) Q P
          (subgroupPaths D K) new ε ⌈Real.exp u⌉₊ (Ranked s k P H q) z := by
  obtain ⟨c,hc,hpull⟩ := Freeze.exists_pullbacks.{0,0} s
  obtain ⟨C,hC,hbudget⟩ := lattice_budget c
  refine ⟨C,hC,?_⟩
  intro L M _ _ _ _ _ _ _ _ d e n k D B π u A hu P H Q ε hP hH hQ hQ' hε
    K v hv hπ E hf hE he g z hg new hr q hq
  let w := (u+c)^c
  have hu₀ : 0 ≤ u := zero_le_one.trans hu
  have huw : u ≤ w := (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans
    (le_self_pow₀ (by linarith : 1 ≤ u+c) (by omega : c ≠ 0))
  have hw := hu₀.trans huw
  obtain ⟨h₁,h₂⟩ := hbudget u hu
  let Q' := ⌈Real.exp (u+w+1)⌉₊
  have hQ₁ : 1 ≤ Q' := one_le_ceil_exp _
  have hQ₂ : (Q':ℝ) ≤ Real.exp q := by
    apply (ceil_exp_le_exp_add_one (by positivity : 0 ≤ u+w+1)).trans
    apply Real.exp_le_exp.mpr
    rw [show u+w+1+1 = u+w+2 by ring]
    exact h₁.trans hq
  have hN := Nat.mul_pos hP hH
  refine children_of_denominators (Q':=Q') A _ g z new hε hN hr ?_
  intro m hm hm'
  let : FiniteDimensional ℚ K := E.basis.finiteDimensional_of_finite
  let := moduleTopology ℝ (ℝ ⊗[ℚ] K)
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] K) := IsModuleTopology.isTopologicalAddGroup ℝ _
  let : T2Space (ℝ ⊗[ℚ] K) := intrinsic_t2 E
  obtain ⟨E',hfil,hbasis,hgeom,t,W,ht,ht',hW,hfun⟩ :=
    hpull E D K.incl u hu hE A.source (fun i j => he j i) m hm hm'
  have hfil' := hfil.trans hf
  have hmap (i j) : rationalLogHeight (D.basis.repr (K.incl (E'.basis i)) j) ≤ w := by
    rw [hbasis]
    exact (he i j).trans huw
  have R := ((A.mono le_rfl huw).restrict hw K hv hπ E' hfil' hgeom hmap).mono
    le_rfl (h₂.trans hq)
  have ht₁ : Q*t ≤ Q' :=
    (Nat.mul_le_mul_left Q (Nat.le_succ t)).trans (lattice_size hw hQ' ht')
  have hW₁ : Q*(W+1) ≤ Q' := lattice_size hw hQ' hW
  exact lattice_of_model A K (D.filtration.restrictLieSubalgebra K) (fun _ _ h => h)
    E' hfil' R (rem g z) hg hQ₁ hQ₂ ht ht₁ hW₁ (fun hι => hfun hι _ hN)

end Chowla.LocalLift
end
end

-- Chowla.LocalLift.Subgroup
/-! # One finite branch for a subgroup avoiding the kernel line

The subgroup is given by a small rational spanning family. The fixed
intrinsic model it determines supplies simultaneous projection bounds
and the initial lattice for every subsequent refinement. The global
pair list is selected before the local factorization is known.
-/

noncomputable section
noncomputable section

open OAI.Erdos3
open Real (exp exp_le_exp exp_lt_exp)
open scoped TensorProduct
namespace Chowla.LocalLift

open Transport (progression Quality cap cap_upper)
variable {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {s d e k P H₀ H Q t C : ℕ} {p q ε : ℝ}
  {D : RationalFilteredNilmanifold L s d} {B : RationalFilteredNilmanifold M s e}
  {π : L →ₗ⁅ℚ⁆ M}

def latticeExponent (s : ℕ) := Classical.choose (lattice_children s)

lemma latticeExponent_two (s : ℕ) : 2 ≤ latticeExponent s :=
  (Classical.choose_spec (lattice_children s)).1

abbrev Table (hs : 1 ≤ s) (C : ℕ) (p q : ℝ) :=
  Limits s C (moveExponent hs) (affineExponent s) (latticeExponent s) p q

variable {hs : 1 ≤ s}

lemma Table.wy' (b : Table hs C p q) : b.w ≤ b.y :=
  (le_add_of_nonneg_right zero_le_one).trans b.wy

lemma Table.uz (b : Table hs C p q) : b.u ≤ b.z :=
  ((b.uw.trans (Table.wy' b)).trans b.yz)

lemma Table.uf (b : Table hs C p q) : b.u ≤ b.f :=
  ((Table.uz b).trans b.zj).trans b.jf

lemma Table.ux (b : Table hs C p q) : b.u ≤ b.x :=
  ((Table.uf b).trans b.fl).trans b.lx

lemma Table.wq (b : Table hs C p q) : b.w ≤ q :=
  (((((((Table.wy' b).trans b.yz).trans b.zj).trans b.jf).trans b.fl).trans b.lx).trans b.xq.le)

lemma Table.scales (b : Table hs C p q) (sc : Scales P H₀ H p) (hr : exp q ≤ H₀) :
    2 ≤ H ∧ 0 < P ∧ exp b.x < P := by
  have h₂ := (sc.ge.trans b.start).trans (Table.ux b)
  have h₀ : (2:ℝ) ≤ H₀ := by linarith [Real.add_one_le_exp q,b.xq]
  have hm : 2 ≤ H₀ := by exact_mod_cast h₀
  have hn : H₀ ≤ P := (Nat.le_self_pow (by decide : 2 ≠ 0) H₀).trans sc.prime
  exact ⟨hm.trans sc.length,by omega,((exp_lt_exp.mpr b.xq).trans_le hr).trans_le
    (Nat.cast_le.mpr hn)⟩

set_option maxHeartbeats 1500000 in
theorem subgroup_branch (b : Table hs C p q)
    (sc : Scales P H₀ H p) (hr : exp q ≤ H₀)
    (A : Data D B π (k+1) b.u)
    (hQ : 1 ≤ Q) (hq : (Q:ℝ) ≤ exp b.u) (ht : (t:ℝ) ≤ exp b.z)
    (hε : 0 ≤ ε) (g : Paths B.filtration)
    (K : LieSubalgebra ℚ L) {v : L} (hK : StepDrop.Small D K b.w)
    (hv : v ∉ K) (hπ : π v = 0) :
    let l := progression B.filtration.realification
    (A.orbit.problem l g (P*H) Q).Branch P (P*H) ε t 1
      (cap (moveExponent hs) b.j * ⌈exp b.x⌉₊) (Ranked s k P H q)
      (A.orbit.factors l g (P*H) Q (subgroupPaths D K)
        (Quality D.filtration D.basis H ⌈exp b.w⌉₊)) := by
  have hu := sc.ge.trans b.start
  have hu₁ : 1 ≤ b.u := by linarith
  have hu₀ := zero_le_one.trans hu₁
  have hw := hu₀.trans b.uw
  have hy := hw.trans (Table.wy' b)
  have hz := hy.trans b.yz
  have hj := hz.trans b.zj
  have hf := hj.trans b.jf
  have hx := hf.trans (b.fl.trans b.lx)
  have hzf := b.zj.trans b.jf
  have hyf := b.yz.trans hzf
  have hfx := b.fl.trans b.lx
  have hyx := hyf.trans hfx
  obtain ⟨hH,hP,hroom⟩ := Table.scales b sc hr
  have hH' : 0 < H := by omega
  have hh : 0 < (H:ℝ) := Nat.cast_pos.mpr hH'
  have hX : (⌈exp b.w⌉₊:ℝ) ≤ exp b.z :=
    (ceil_exp_le_exp_add_one hw).trans (exp_le_exp.mpr (b.wy.trans b.yz))
  have hbase : (cap (mapExponent s) b.z : ℝ) ≤ exp b.j :=
    (cap_upper (mapExponent s) hz).trans (exp_le_exp.mpr b.image)
  have hmove : (cap (moveExponent hs) b.j : ℝ) ≤ exp b.f :=
    (cap_upper (moveExponent hs) hj).trans (exp_le_exp.mpr b.move)
  have hadj : (cap (productExponent s) (pushedHeight s b.f) : ℝ) ≤ exp b.l :=
    (cap_upper (productExponent s) (hf.trans (pushedHeight_ge s hf))).trans
      (exp_le_exp.mpr b.correction)
  have hc : exp (power (moveExponent hs) b.j) ≤ H₀ :=
    (exp_le_exp.mpr ((((le_add_of_nonneg_right zero_le_one).trans b.move).trans
      hfx).trans b.xq.le)).trans hr
  obtain ⟨w,hs',hw'⟩ := hK
  obtain ⟨E,hfil,_,hE,he⟩ := Freeze.restricted_model D K w hs' hw
    (A.source.mono _ b.uw) hw'
  obtain ⟨F,eb,el,eg,em,ep,ei,eo⟩ := E
  change F = _ at hfil
  subst F
  let E : RationalFilteredNilmanifold K s (Module.finrank ℚ K) :=
    ⟨D.filtration.restrictLieSubalgebra K,eb,el,eg,em,ep,ei,eo⟩
  have hE' : E.GeometryComplexityLE b.y := hE.mono _ b.model
  have he' (i j) : rationalLogHeight (D.basis.repr (K.incl (E.basis i)) j) ≤ b.y :=
    (he i j).trans b.wy
  let A₀ := A.mono le_rfl (b.uw.trans (Table.wy' b))
  let A' := (A₀.restrict hy K hv hπ E rfl hE' he').mono le_rfl b.restriction
  let A₁ := A.mono le_rfl (Table.uz b)
  let A₂ := A₁.mono le_rfl hzf
  have hi : ∀ j, ∀ x ∈ E.filtration.layer j, K.incl x ∈ D.filtration.layer j :=
    fun _ _ h => h
  have comp : A.orbit.π.comp (subgroupPaths D K) =
      Direct.projectOrbit E.filtration B.filtration (π.comp K.incl) A'.layers :=
    projection_comp E.filtration D.filtration B.filtration K.incl π hi A.layers A'.layers
      (fun _ => rfl)
  have hctrl := Data.controlled hs (A'.mono le_rfl b.zj) sc.length sc.lower hc
    (ht.trans (exp_le_exp.mpr b.zj)) hbase
  rw [← comp] at hctrl
  have hcorrect := A₂.adjusts (A'.mono le_rfl hzf) (fun i j => (he' i j).trans hyf)
    hi hh (hX.trans (exp_le_exp.mpr hzf)) hmove
  refine Orbit.factor_branch (D := A.orbit) (ι := subgroupPaths D K) hctrl
    (fun _ _ h => quality_project A₁.source A₁.target (fun i j => A₁.height j i)
      A.layers hh.le hX h) hcorrect ?_
  intro z hout hz'
  have hrz := realizes_global A₂ (hu₁.trans (Table.uf b)) b.fl b.lift b.extend b.lx
    hH' hroom hmove hadj z hout
  exact (Classical.choose_spec (lattice_children s)).2 (A₂.mono le_rfl hfx)
    (hu₁.trans (Table.ux b)) hP hH' hQ (hq.trans (exp_le_exp.mpr (Table.ux b))) hε
    K hv hπ E rfl (hE'.mono _ hyx) (fun i j => (he' i j).trans hyx) g z hz'
    _ hrz q b.lattice

end Chowla.LocalLift
end
end

-- Chowla.AdaptiveStep.Statement
/-! # Quantitative refiltration for one biased vertical nilsequence -/

noncomputable section

open OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators
namespace Chowla.AdaptiveStep
open StepDrop

universe u

def Refiltration (s C : ℕ) : Prop :=
  ∀ {L : Type u} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    (D : RationalFilteredNilmanifold L (s+1) d) (w : Fin d → ℕ),
    (∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ w i})) →
    ∀ (T : D.Niltest wt) (η : L →ₗ[ℚ] ℚ) (n : ℕ) (p H : ℝ),
    1 ≤ p → T.ComplexityLE p →
    (∀ i, rationalLogHeight (η (D.basis i)) ≤ p) →
    (∀ z : D.RealGroup, z ∈ D.filtration.realification.subgroup (s+1) → ∀ x,
      T.observable (z • x) =
        CircleFourier.character ((realifyFunctional η z.coord : ℝ) : CircleFourier.Circle) *
          T.observable x) →
    Real.exp ((p+C)^C) ≤ H → Real.exp (-p)*H ≤ n →
    Real.exp (-p) ≤ ‖𝔼 x ∈ translatedIntegerBox 0 (fun _ : Unit => n), T.eval x‖ →
    Nonempty (Refilter D T H ((p+C)^C))

end Chowla.AdaptiveStep
end

-- Chowla.StepDrop.Select
/-! # Selection of a vertical component without losing the central obstructions -/

noncomputable section

noncomputable section
open OAI.Erdos3
open scoped TensorProduct BigOperators

namespace Chowla.StepDrop

universe u

variable {L : Type u} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  {D : RationalFilteredNilmanifold L (s+1) d}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {T : D.Niltest wt} {H p : ℝ}

theorem Refilter.weaken (B : Refilter D T H p) {r : ℝ} (hH : 0 < H) (hpr : p ≤ r) :
    Nonempty (Refilter D T H r) := by
  exact ⟨{
    M := B.M, e := B.e, E := B.E, cost := B.cost.mono B.E hpr
    φ := B.φ, filtered := B.filtered, inj := B.inj
    embedding := B.embedding.mono B.E D hpr, invariant := B.invariant
    Y := B.Y, X := B.X, Z := B.Z, κ := B.κ, lattice := B.lattice
    outer := B.outer.mono D hH hpr, exactness := B.exactness
  }⟩

/-- Precise vertical extraction statement used at the top of each stage. -/
def Vertical (C : ℕ) : Prop :=
  ∀ {L : Type u} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    (D : RationalFilteredNilmanifold L s d) (T : D.Niltest wt) {p : ℝ},
    0 ≤ p → T.ComplexityLE p → ∀ S : Finset (Unit → ℤ), S.Nonempty →
    Real.exp (-p) ≤ ‖𝔼 x ∈ S, T.eval x‖ →
    ∃ (U : D.Niltest wt) (η : L →ₗ[ℚ] ℚ),
      U.orbit = T.orbit ∧ U.ComplexityLE ((p+C)^C) ∧
      (∀ i, rationalLogHeight (η (D.basis i)) ≤ (p+C)^C) ∧
      (∀ z : D.RealGroup, z ∈ D.filtration.realification.subgroup s → ∀ x,
        U.observable (z • x) =
          CircleFourier.character ((realifyFunctional η z.coord : ℝ) : CircleFourier.Circle) *
            U.observable x) ∧
      (∀ (z : D.RealGroup) (c : ℂ), (∀ x, T.observable (z • x) = c*T.observable x) →
        ∀ x, U.observable (z • x) = c*U.observable x) ∧
      Real.exp (-((p+C)^C)) ≤ ‖𝔼 x ∈ S, U.eval x‖

theorem select {a b : ℕ} (ha : 2 ≤ a) (hvert : Vertical.{u} a)
    (hb : 2 ≤ b) (hfactor : Chowla.AdaptiveStep.Refiltration.{u} s b) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type u} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L (s+1) d) (w : Fin d → ℕ),
      (∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ w i})) →
      ∀ (T : D.Niltest wt) (n : ℕ) (p H : ℝ),
      1 ≤ p → T.ComplexityLE p → Real.exp ((p+C)^C) ≤ H →
      Real.exp (-p)*H ≤ n →
      Real.exp (-p) ≤ ‖𝔼 i ∈ Finset.range n, T.eval (fun _ => i)‖ →
      ∃ U : D.Niltest wt, Preserves D T U ∧ U.ComplexityLE ((p+C)^C) ∧
        Real.exp (-((p+C)^C)) ≤ ‖𝔼 i ∈ Finset.range n, U.eval (fun _ => i)‖ ∧
        Nonempty (Refilter D U H ((p+C)^C)) := by
  obtain ⟨C,hC,hcost⟩ := compose a b
  refine ⟨C,hC,?_⟩
  intro L _ _ d _ _ _ _ D w hw T n p H hp hT hH hn hB
  have hp' : 0 ≤ p := by linarith
  have hH' := (Real.exp_pos _).trans_le hH
  have hn' : 0 < n := by
    exact_mod_cast (mul_pos (Real.exp_pos _) hH').trans_le hn
  rw [← box_mean n T.eval] at hB
  obtain ⟨U,η,hU,hc,hη,ht,hpres,hbias⟩ := hvert D T hp' hT (box n) (box_nonempty hn') hB
  have hpr := growth ha hp'
  have hr := hp'.trans hpr
  have hcost' := hcost p hp'
  have hrC := (growth hb hr).trans hcost'
  have hn0 := (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hpr)) hH'.le).trans hn
  obtain ⟨B⟩ := hfactor D w hw U η n ((p+a)^a) H (hp.trans hpr) hc hη ht
    ((Real.exp_le_exp.mpr hcost').trans hH) hn0 hbias
  rw [box_mean] at hbias
  exact ⟨U,⟨hU,hpres⟩,hc.mono hrC,(Real.exp_le_exp.mpr (neg_le_neg hrC)).trans hbias,
    B.weaken hH' hcost'⟩

end Chowla.StepDrop
end
end

-- Chowla.StepDrop.Assemble
/-! # Assembly of the one-step statement and fixed-degree induction -/

noncomputable section

noncomputable section
open OAI.Erdos3
open scoped TensorProduct BigOperators

namespace Chowla.StepDrop

universe u

theorem single {s a b : ℕ} (ha : 2 ≤ a) (hvert : Vertical.{u} a)
    (hb : 2 ≤ b) (hfactor : Chowla.AdaptiveStep.Refiltration.{u} s b) :
    ∃ C : ℕ, 2 ≤ C ∧ Single.{u} s C := by
  obtain ⟨k,hk,hselect⟩ := select ha hvert hb hfactor
  obtain ⟨l,hl,hprepare⟩ := prepare.{u} s
  obtain ⟨m,hm,hmodel⟩ := model_branch.{u} s
  let R : Polynomial ℕ := (Polynomial.X+Polynomial.C k)^k
  let V : Polynomial ℕ := (R+Polynomial.C l)^l
  obtain ⟨C,hC,hcost⟩ := exists_natPolynomial_eval_budget ((V+Polynomial.C m)^m)
  refine ⟨C,hC,?_⟩
  intro L _ _ d _ _ _ _ D w hw T n p H hp hT hH hn hn' hB
  let r := (p+k)^k
  let v := (r+l)^l
  have hp' : 0 ≤ p := by linarith
  have hpr : p ≤ r := growth hk hp'
  have hr := hp'.trans hpr
  have hrv : r ≤ v := growth hl hr
  have hv := hr.trans hrv
  have hcost' : (v+m)^m ≤ (p+C)^C := by
    simpa [v,r,V,R,Polynomial.eval₂_pow] using hcost p hp'
  have hvC := (growth hm hv).trans hcost'
  have hHv := (Real.exp_le_exp.mpr hvC).trans hH
  have hHr := (Real.exp_le_exp.mpr hrv).trans hHv
  have hH' := (Real.exp_pos _).trans_le hH
  obtain ⟨U,hpres,hU,hsig,⟨B⟩⟩ := hselect D w hw T n p H hp hT hHr hn hB
  have hlo := (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hpr)) hH'.le).trans hn
  have hhi := hn'.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hpr) hH'.le)
  obtain ⟨P⟩ := hprepare D w hw U n r H B (hp.trans hpr) hU hHv hlo hhi hsig
  obtain ⟨G⟩ := hmodel D U r H v B hv hrv hH' (hU.mono hrv) P
  exact ⟨U,hpres,G.weaken hH' hcost'⟩

theorem criterion_of_inputs (hvert : ∃ a : ℕ, 2 ≤ a ∧ Vertical.{u} a)
    (hfactor : ∀ n, ∃ b : ℕ, 2 ≤ b ∧ Chowla.AdaptiveStep.Refiltration.{u} n b) (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ Criterion.{u} s C := by
  obtain ⟨a,ha,hv⟩ := hvert
  refine criterion_of_single (fun n => ?_) s
  obtain ⟨b,hb,hf⟩ := hfactor n
  exact single ha hv hb hf

end Chowla.StepDrop
end
end

-- Chowla.AdaptiveStep.Polynomial
/-! # Exact polynomial lift to the refiltered Lie algebra

The graded layer in degree zero may be larger than the chosen subalgebra.
The constant coefficient vanishes by normalization. All other coefficients
therefore lie in the image of the realified inclusion. -/

noncomputable section

open OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators
namespace Chowla.AdaptiveStep
open StepDrop

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (W : LieSubalgebra ℚ F.AssociatedGraded)

abbrev piece (j : ℕ) : Submodule ℝ (ℝ ⊗[ℚ] L) :=
  (F.gradedRefiltrationLayer W j).baseChange ℝ

abbrev inc := (F.gradedRefiltrationSubalgebra W).incl

variable (G : NilpotentLieFiltration (F.gradedRefiltrationSubalgebra W) s)

theorem filtered (hG : G = F.gradedRefiltration W) :
    Filtered G F (inc F W).toLinearMap := by
  subst G
  exact fun j _ hx => F.gradedRefiltrationLayer_le W j hx

theorem mem_layer (hG : G = F.gradedRefiltration W) (j : ℕ)
    (x : ℝ ⊗[ℚ] F.gradedRefiltrationSubalgebra W) :
    x ∈ G.realification.layer j ↔ realificationLieHom (inc F W) x ∈ piece F W j := by
  subst G
  change x ∈ ((F.gradedRefiltrationLayer W j).comap
    (inc F W).toLinearMap).baseChange ℝ ↔ _
  rw [realification_comap]
  rfl

abbrev coords (b : PolyGroup F.realification) :=
  (b.coord : VectorPolynomial Unit ℚ (ℝ ⊗[ℚ] L))

theorem in_image (b : PolyGroup F.realification) (h₀ : coefficients (coords F b) 0 = 0)
    (hb : ∀ α, coefficients (coords F b) α ∈ piece F W (Finsupp.weight wt α))
    (α : Unit →₀ ℕ) :
    ∃ y, realificationLieHom (inc F W) y = coefficients (coords F b) α := by
  change coefficients (coords F b) α ∈ realificationLieSubalgebra
    (F.gradedRefiltrationSubalgebra W)
  by_cases h : α = 0
  · rw [h,h₀]
    exact Submodule.zero_mem (piece F W 1)
  have hne : α () ≠ 0 := fun he => h (by apply Finsupp.ext; intro i; cases i; exact he)
  have hpos : 1 ≤ Finsupp.weight wt α := Finsupp.le_weight_of_ne_zero' wt hne
  exact Submodule.baseChange_mono ℝ (F.gradedRefiltrationLayer_antitone W hpos) (hb α)

/-- The inclusion sends the lifted polynomial back to the specified
middle factor as an exact identity in the polynomial group. -/
theorem polynomial_lift (hG : G = F.gradedRefiltration W)
    (b : PolyGroup F.realification) (h₀ : coefficients (coords F b) 0 = 0)
    (hb : ∀ α, coefficients (coords F b) α ∈ piece F W (Finsupp.weight wt α)) :
    ∃ Y : PolyGroup G.realification,
      push G F (inc F W) (filtered F W G hG) Y = b := by
  let f := (realificationLieHom (inc F W)).toLinearMap
  obtain ⟨g,hg⟩ := f.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (realificationLieHom_incl_injective _))
  let y := VectorPolynomial.map (g.restrictScalars ℚ) (coords F b)
  have he (α : Unit →₀ ℕ) :
      realificationLieHom (inc F W) (coefficients y α) = coefficients (coords F b) α := by
    rw [show y = VectorPolynomial.map (g.restrictScalars ℚ) (coords F b) from rfl,
      coefficients_map]
    change f (g (coefficients (coords F b) α)) = _
    obtain ⟨u,hu⟩ := in_image F W b h₀ hb α
    rw [← hu]
    exact congrArg f (LinearMap.congr_fun hg u)
  have hy : G.realification.Adapted wt y := by
    apply (G.realification.adapted_iff_coefficients wt y).mpr
    intro α
    rw [mem_layer F W G hG, he]
    exact hb α
  let Y : PolyGroup G.realification := ⟨⟨y,(G.realification.adapted_iff_coefficients wt y).mp hy⟩⟩
  refine ⟨Y, ?_⟩
  apply NilpotentLieBCHGroup.ext
  apply Subtype.ext
  apply coefficients.injective
  apply Finsupp.ext
  intro α
  rw [push_coeff]
  exact he α

end Chowla.AdaptiveStep
end

-- Chowla.AdaptiveStep.Assembly
/-! # Assemble the model for the middle factor

A rational complexity bound on the embedding suffices. It is unnecessary
to put a second topology on the realified subgroup at this stage. -/

noncomputable section

open OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators
namespace Chowla.AdaptiveStep
open StepDrop

universe u

variable {L : Type u} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  (D : RationalFilteredNilmanifold L (s+1) d)
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

theorem assemble (T : D.Niltest wt) {H p : ℝ}
    (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
    {e : ℕ} (E : RationalFilteredNilmanifold
      (D.filtration.gradedRefiltrationSubalgebra W) (s+1) e)
    (hE : E.filtration = D.filtration.gradedRefiltration W)
    (hc : E.GeometryComplexityLE p)
    (hb : MatrixBound E D (inc D.filtration W).toLinearMap p)
    (hinv : ∀ z : D.RealGroup, z.coord ∈ piece D.filtration W (s+1) →
      ∀ x : D.Space, T.observable (z • x) = T.observable x)
    (X b Z : PolyGroup D.filtration.realification)
    (κ : D.RealGroup) (hκ : κ ∈ D.realLattice)
    (houter : Outer D H p X Z)
    (h₀ : coefficients (coords D.filtration b) 0 = 0)
    (hpiece : ∀ α, coefficients (coords D.filtration b) α ∈
      piece D.filtration W (Finsupp.weight wt α))
    (he : X*b*Z*D.filtration.realification.adaptedConstantGroupHom wt κ = traj D T) :
    Nonempty (Refilter D T H p) := by
  obtain ⟨Y,hY⟩ := polynomial_lift D.filtration W E.filtration hE b h₀ hpiece
  refine ⟨{
    M := D.filtration.gradedRefiltrationSubalgebra W
    e := e
    E := E
    cost := hc
    φ := inc D.filtration W
    filtered := filtered D.filtration W E.filtration hE
    inj := realificationLieHom_incl_injective _
    embedding := hb
    invariant := ?_
    Y := Y
    X := X
    Z := Z
    κ := κ
    lattice := hκ
    outer := houter
    exactness := ?_ }⟩
  · intro z hz
    exact hinv (groupMap D E.filtration (inc D.filtration W) z)
      ((mem_layer D.filtration W E.filtration hE (s+1) z.coord).mp hz)
  · rw [hY]
    exact he

end Chowla.AdaptiveStep
end

-- Chowla.AdaptiveStep.Inputs
/-
The two statements below specialize OpenAI, math/lean at
0a7d702ba75db81ba09de7600adeefcd637588c1. Apache-2.0.
-/

/-! # The normalized family and the rational subgroup model

Isolate the two quantitative inputs to let the dimension-independent
cost calculation use only their statements. The index sets lie in
universe zero. The Lie algebra can have arbitrary universe. -/

noncomputable section

open OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators
namespace Chowla.AdaptiveStep
open StepDrop
open Module NilpotentLieFiltration
universe u

def Factorization (s : ℕ) : Prop :=
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ J : Type} {L : Type u} [Fintype σ] [DecidableEq σ] [Fintype J]
      [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L s d) (w : Fin d → ℕ)
      (hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ w i}))
      (T0 : D.Niltest (fun _ : σ => 1)) (T : J → D.Niltest (fun _ : σ => 1))
      (_hOrbit : ∀ j, (T j).orbit = T0.orbit) (eta : J → L →ₗ[ℚ] ℚ)
      (p : ℝ), 0 ≤ p → D.GeometryComplexityLE p →
      (Fintype.card σ : ℝ) ≤ p → (Fintype.card J : ℝ) ≤ p →
      (∀ j, (T j).ComplexityLE p) →
      (∀ j i, rationalLogHeight (eta j (D.basis i)) ≤ p) →
      (∀ j z, z ∈ D.filtration.realification.subgroup s → ∀ x,
        (T j).observable (z • x) =
          CircleFourier.character ((realifyFunctional (eta j) z.coord : ℝ) : CircleFourier.Circle) *
            (T j).observable x) →
      ∀ (origin : J → σ → ℤ) (lengths : J → σ → ℕ), (∀ j i, 0 < lengths j i) →
      (∀ j, Real.exp (-p) ≤ ‖𝔼 x ∈ translatedIntegerBox (origin j) (lengths j), (T j).eval x‖) →
      ∀ A : σ → ℝ, (∀ i, Real.exp ((p + C) ^ C) ≤ A i) →
      (∀ j i, Real.exp (-p) * A i ≤ lengths j i) →
      let g : (D.filtration.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group :=
        ⟨⟨T0.orbit.log, T0.orbit.property⟩⟩
      ∃ (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
        (v : Fin d → D.filtration.AssociatedGraded) (m : ℕ) (κ : D.RealGroup)
        (E b R : (D.filtration.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group),
        Submodule.span ℚ (Set.range v) = W.toSubmodule ∧
        BasisGradedSubmodule (D.filtration.associatedGradedBasis D.basis w hF) w W.toSubmodule ∧
        (∀ i k, rationalLogHeight ((D.filtration.associatedGradedBasis D.basis w hF).repr (v i) k) ≤
          (p + C) ^ C) ∧
        (∀ j x, x ∈ piece D.filtration W s → realifyFunctional (eta j) x = 0) ∧
        0 < m ∧ (m : ℝ) ≤ Real.exp ((p + C) ^ C) ∧ κ ∈ D.realLattice ∧
        E * b * R * D.filtration.realification.adaptedConstantGroupHom (fun _ => 1) κ = g ∧
        (∀ α i, |(D.basis.baseChange ℝ).repr
          (coefficients (E.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) α) i| ≤
            Real.exp ((p + C) ^ C) / monomialScale A α) ∧
        ((fun z : (σ →₀ ℕ) × Fin d => (D.basis.baseChange ℝ).repr
          (coefficients (R.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) z.1) z.2) ∈ realDenominatorGrid m) ∧
        coefficients (b.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0 = 0 ∧
        coefficients (R.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0 = 0 ∧
        (∀ α, coefficients (b.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) α ∈
          piece D.filtration W (Finsupp.weight (fun _ => 1) α)) ∧
        (∀ t : σ → ℝ, eval₂ t (b.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) ∈
          realificationLieSubalgebra (D.filtration.gradedRefiltrationSubalgebra W))

def Models : Prop :=
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type u} {κ : Type} [LieRing L] [LieAlgebra ℚ L] [Fintype κ]
      {s d : ℕ} (D : RationalFilteredNilmanifold L s d) (w : Fin d → ℕ)
      (hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ w i}))
      (W : LieSubalgebra ℚ D.filtration.AssociatedGraded) (v : κ → D.filtration.AssociatedGraded)
      (_hspan : Submodule.span ℚ (Set.range v) = W.toSubmodule) {p : ℝ},
      0 ≤ p → D.GeometryComplexityLE p → (Fintype.card κ : ℝ) ≤ p →
      (∀ i k, rationalLogHeight ((D.filtration.associatedGradedBasis D.basis w hF).repr (v i) k) ≤ p) →
      ∃ E : RationalFilteredNilmanifold (D.filtration.gradedRefiltrationSubalgebra W) s
          (finrank ℚ (D.filtration.gradedRefiltrationSubalgebra W)),
        E.filtration = D.filtration.gradedRefiltration W ∧
        E.lattice = D.lattice.comap
          (NilpotentLieBCHGroup.map
            (hnil := (D.filtration.gradedRefiltration W).lowerCentralSeries_eq_bot)
            (D.filtration.gradedRefiltrationSubalgebra W).incl) ∧
        E.GeometryComplexityLE ((p + C) ^ C) ∧
        ∀ i k, rationalLogHeight (D.basis.repr (E.basis i : L) k) ≤ (p + C) ^ C

end Chowla.AdaptiveStep
end

-- Chowla.AdaptiveStep.Reduction
/-! # Quantitative reduction to one refiltered nilsequence

The factorization theorem is used with one variable and one observable.
The top subspace of the resulting rational model acts trivially on the
observable, because it lies in the kernel of the vertical frequency. -/

noncomputable section

open OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators
namespace Chowla.AdaptiveStep
open StepDrop

universe u

variable {L : Type u} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  (D : RationalFilteredNilmanifold L (s+1) d)
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

theorem invariance (T : D.Niltest wt)
    (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
    (η : L →ₗ[ℚ] ℚ)
    (hvert : ∀ z : D.RealGroup, z ∈ D.filtration.realification.subgroup (s+1) →
      ∀ x, T.observable (z • x) =
        CircleFourier.character ((realifyFunctional η z.coord : ℝ) : CircleFourier.Circle) *
          T.observable x)
    (hη : ∀ x ∈ piece D.filtration W (s+1), realifyFunctional η x = 0) :
    ∀ z : D.RealGroup, z.coord ∈ piece D.filtration W (s+1) →
      ∀ x : D.Space, T.observable (z • x) = T.observable x := by
  intro z hz x
  have hm : z ∈ D.filtration.realification.subgroup (s+1) :=
    Submodule.baseChange_mono ℝ (D.filtration.gradedRefiltrationLayer_le W (s+1)) hz
  rw [hvert z hm x, hη z.coord hz, AddCircle.coe_zero, CircleFourier.character_zero, one_mul]

theorem refilter_of_inputs (hfactor : Factorization.{u} (s+1)) (hmodel : Models.{u}) :
    ∃ C : ℕ, 2 ≤ C ∧ Refiltration.{u} s C := by
  obtain ⟨a,ha,hfactor⟩ := hfactor
  obtain ⟨b,hb,hmodel⟩ := hmodel
  obtain ⟨C,hC,hbound⟩ := compose a b
  refine ⟨C,hC,?_⟩
  intro L _ _ d _ _ _ _ D w hw T η n p H hp hT hη hvert hH hn hbias
  have hp' : 0 ≤ p := zero_le_one.trans hp
  have hH' : 0 < H := (Real.exp_pos _).trans_le hH
  have hn' : 0 < n := by
    exact_mod_cast (mul_pos (Real.exp_pos _) hH').trans_le hn
  let q := (p+a)^a
  have hpq : p ≤ q := growth ha hp'
  have hq := hp'.trans hpq
  have hc := hbound p hp'
  have hqC : q ≤ (p+C)^C := (growth hb hq).trans hc
  have hside : Real.exp q ≤ H := (Real.exp_le_exp.mpr hqC).trans hH
  have hone : (Fintype.card Unit : ℝ) ≤ p := by simpa using hp
  obtain ⟨W,v,m,κ,X,Y,Z,hv,_,hheight,hzero,hm,hm',hκ,he,hX,hZ,hY₀,_,hY,_⟩ :=
    hfactor D w hw T (fun _ : Unit => T) (fun _ => rfl) (fun _ => η)
      p hp' hT.1 hone hone (fun _ => hT) (fun _ => hη) (fun _ => hvert)
      (fun _ => 0) (fun _ _ => n) (fun _ _ => hn') (fun _ => hbias)
      (fun _ => H) (fun _ => hside) (fun _ _ => hn)
  have hd : (Fintype.card (Fin d) : ℝ) ≤ q := by
    simpa only [Fintype.card_fin] using hT.1.1.trans hpq
  obtain ⟨E,hE,_,hcost,hemb⟩ := hmodel D w hw W v hv hq (hT.1.mono D hpq) hd hheight
  have houter : Outer D H q X Z := ⟨hX,m,hm,hm',hZ⟩
  exact assemble D T W E hE (hcost.mono E hc) (fun i j => (hemb i j).trans hc)
    (invariance D T W η hvert (hzero ())) X Y Z κ hκ (houter.mono D hH' hqC)
    hY₀ hY he

end Chowla.AdaptiveStep
end
