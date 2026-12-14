import Mathlib
import Conjectures.Erdos.P1083.Part103

-- Adapted and regrouped for 4.36.0 for the distance exponent problem.
-- Portions from distinct-distances-lean4, Copyright 2026 Yao Xu, and openai/math.
-- Apache License, Version 2.0. See LICENSE and the notices in P1083.

-- DistinctDistances.TrackE.CommonEndpointNumerics
noncomputable section
namespace DistinctDistances.SparseCones
open Filter
open scoped Topology BigOperators Classical
noncomputable section
variable {d : ℕ} {regime : Regime d}
theorem common_rank_target_lower {F : ConeCoverageSequence regime}
    {T : SelectedProfileSequence F} (M : CommonPoolProfile T)
    (i : ℕ) (c θ τ : ℝ) (hτ : τ ≤ commonLastTime M)
    (hfirst : Real.exp (c * M.s i) *
      TrackD.testDeg (regime.B i) (M.s i) (commonLastTime M) ≤ regime.A i)
    (hpair : Real.exp (c * M.s i) *
      (TrackD.cutScale (regime.B i) (M.s i) M.b
        ⟨0, by have := regime.dimension_ge_three; omega⟩ *
       TrackD.cutScale (regime.B i) (M.s i) M.b
        ⟨1, by have := regime.dimension_ge_three; omega⟩) ≤ regime.A i) :
    regime.N i ^ 2 * TrackD.testDeg (regime.B i) (M.s i) τ / regime.A i *
      Real.exp ((c - 2 * (d : ℝ) * (commonLastTime M - τ) - θ) * M.s i) ≤
        commonRankTarget M i τ * Real.exp (-θ * M.s i) := by
  have hA : 0 < regime.A i := regime.A_pos i
  have hN : 0 < regime.N i := regime.N_pos i
  let g : ℝ := (d : ℝ) * (commonLastTime M - τ) * M.s i
  let σ : ℝ := TrackD.sigma (regime.B i) (M.s i) M.b τ
  let x : ℝ := TrackD.testDeg (regime.B i) (M.s i) τ
  let D : ℝ :=
    TrackD.cutScale (regime.B i) (M.s i) M.b
      ⟨0, by have := regime.dimension_ge_three; omega⟩ *
    TrackD.cutScale (regime.B i) (M.s i) M.b
      ⟨1, by have := regime.dimension_ge_three; omega⟩
  have hx : 0 < x := TrackD.RankCore.testDeg_pos (regime.B_pos i) _ _
  have hD : 0 < D := mul_pos
    (TrackD.RankCore.testDeg_pos (regime.B_pos i) _ _)
    (TrackD.RankCore.testDeg_pos (regime.B_pos i) _ _)
  have hσ : 0 ≤ σ := TrackD.RankCore.sigma_nonneg (regime.B_pos i).le _ _ _
  have hsig := TrackD.RankCore.sigma_lipschitz (regime.B_pos i).le
    (M.width_pos i).le hτ M.b
  rw [common_profile_sigma_last M i] at hsig
  change regime.N i ≤ σ * Real.exp g at hsig
  have hsigma : regime.N i * Real.exp (-g) ≤ σ := by
    calc
      _ ≤ (σ * Real.exp g) * Real.exp (-g) :=
        mul_le_mul_of_nonneg_right hsig (Real.exp_nonneg _)
      _ = σ := by
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hsquare : regime.N i ^ 2 * Real.exp (-2 * g) ≤ σ ^ 2 := by
    calc
      _ = (regime.N i * Real.exp (-g)) ^ 2 := by
        rw [mul_pow, pow_two (Real.exp (-g)), ← Real.exp_add,
          show -g + -g = -2 * g by ring]
      _ ≤ σ ^ 2 := pow_le_pow_left₀ (by positivity) hsigma _
  have hfirstτ : Real.exp (c * M.s i) * x ≤ regime.A i :=
    (mul_le_mul_of_nonneg_left
      (TrackD.RankCore.testDeg_mono (regime.B_pos i).le (M.width_pos i).le hτ)
      (Real.exp_nonneg _)).trans hfirst
  have hmin : Real.exp (c * M.s i) * x / regime.A i ≤ min 1 (x / D) := by
    refine le_min ((div_le_one₀ (regime.A_pos i)).mpr hfirstτ) ?_
    apply (div_le_div_iff₀ (regime.A_pos i) hD).mpr
    calc
      (Real.exp (c * M.s i) * x) * D = x * (Real.exp (c * M.s i) * D) := by ring
      _ ≤ x * regime.A i := mul_le_mul_of_nonneg_left hpair hx.le
  have heq :
      regime.N i ^ 2 * x / regime.A i *
        Real.exp ((c - 2 * (d : ℝ) * (commonLastTime M - τ) - θ) * M.s i) =
      (regime.N i ^ 2 * Real.exp (-2 * g)) *
        (Real.exp (c * M.s i) * x / regime.A i) * Real.exp (-θ * M.s i) := by
    rw [show (c - 2 * (d : ℝ) * (commonLastTime M - τ) - θ) * M.s i =
      (-2 * g + c * M.s i) + (-θ * M.s i) by dsimp [g]; ring,
      Real.exp_add, Real.exp_add]
    ring
  change regime.N i ^ 2 * x / regime.A i *
      Real.exp ((c - 2 * (d : ℝ) * (commonLastTime M - τ) - θ) * M.s i) ≤
    σ ^ 2 * min 1 (x / D) * Real.exp (-θ * M.s i)
  rw [heq]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul hsquare hmin (by positivity) (sq_nonneg σ)) (Real.exp_nonneg _)
theorem common_rank_target_dominates_cones {F : ConeCoverageSequence regime}
    {T : SelectedProfileSequence F} (M : CommonPoolProfile T)
    (C c θ τ : ℝ) (hC : 0 < C) (hτ₀ : 0 ≤ τ)
    (hτ : τ < commonLastTime M)
    (hgap : 2 * (d : ℝ) * (commonLastTime M - τ) + θ < c)
    (hfirst : ∀ᶠ i in atTop, Real.exp (c * M.s i) *
      TrackD.testDeg (regime.B i) (M.s i) (commonLastTime M) ≤ regime.A i)
    (hpair : ∀ᶠ i in atTop, Real.exp (c * M.s i) *
      (TrackD.cutScale (regime.B i) (M.s i) M.b
        ⟨0, by have := regime.dimension_ge_three; omega⟩ *
       TrackD.cutScale (regime.B i) (M.s i) M.b
        ⟨1, by have := regime.dimension_ge_three; omega⟩) ≤ regime.A i) :
    ∀ᶠ i in atTop,
      C * F.delta i * regime.N i ^ 2 / regime.A i *
        (TrackD.testDeg (regime.B i) (M.s i) τ + 1) <
          commonRankTarget M i τ * Real.exp (-θ * M.s i) := by
  let q : ℝ := c - 2 * (d : ℝ) * (commonLastTime M - τ) - θ
  have hq : 0 < q := by dsimp [q]; linarith
  have hgrows : Tendsto (fun i => q * M.s i) atTop atTop :=
    M.width_grows.const_mul_atTop hq
  have hlarge := (Real.tendsto_exp_atTop.comp hgrows).eventually
    (eventually_gt_atTop (2 * C))
  have hdelta := F.delta_tendsto.eventually (Iio_mem_nhds zero_lt_one)
  filter_upwards [hfirst, hpair, hlarge, hdelta,
    regime.B_tendsto.eventually (eventually_ge_atTop (1 : ℝ))]
    with i hfirsti hpairi hlargei hδ hB
  have hδpos : 0 < F.delta i := F.delta_pos i
  have hA : 0 < regime.A i := regime.A_pos i
  have hN : 0 < regime.N i := regime.N_pos i
  let x : ℝ := TrackD.testDeg (regime.B i) (M.s i) τ
  have hx : 0 < x := TrackD.RankCore.testDeg_pos (regime.B_pos i) _ _
  have hxone : 1 ≤ x := by
    have he : 1 ≤ Real.exp (τ * M.s i) :=
      Real.one_le_exp_iff.mpr (mul_nonneg hτ₀ (M.width_pos i).le)
    exact one_le_mul_of_one_le_of_one_le hB he
  have hscale : 0 < regime.N i ^ 2 * x / regime.A i := by
    exact div_pos (mul_pos (sq_pos_of_pos (regime.N_pos i)) hx) (regime.A_pos i)
  have hδC : 2 * C * F.delta i ≤ 2 * C := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hδ.le
      (show 0 ≤ 2 * C by positivity)
  have hlow := common_rank_target_lower M i c θ τ hτ.le hfirsti hpairi
  calc
    C * F.delta i * regime.N i ^ 2 / regime.A i * (x + 1) ≤
        C * F.delta i * regime.N i ^ 2 / regime.A i * (2 * x) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = (regime.N i ^ 2 * x / regime.A i) * (2 * C * F.delta i) := by ring
    _ < (regime.N i ^ 2 * x / regime.A i) * Real.exp (q * M.s i) :=
      mul_lt_mul_of_pos_left (hδC.trans_lt hlargei) hscale
    _ ≤ commonRankTarget M i τ * Real.exp (-θ * M.s i) := hlow
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.MELabelAux
noncomputable section
namespace DistinctDistances.SparseCones
open scoped BigOperators Classical
noncomputable section
variable {d : ℕ} {regime : Regime d}
theorem envelopeComponents_irreducible {n : ℕ} (T : Set (Point n)) (L : ℕ)
    (V : AffineVariety n) (hV : V ∈ Bridges.envelopeComponents T L) :
    V.IsIrreducible := by
  obtain ⟨W, _, rfl⟩ := Finset.mem_image.mp hV
  exact W.irreducible
theorem commonEqualDimLower_nonneg {F : ConeCoverageSequence regime}
    {T : SelectedProfileSequence F} (M : CommonPoolProfile T) (i j : ℕ) :
    0 ≤ commonEqualDimLower M i j := by
  unfold commonEqualDimLower
  split_ifs with hj0
  · unfold TrackD.cutScale TrackD.testDeg
    exact (mul_pos (regime.B_pos i) (Real.exp_pos _)).le
  · exact sq_nonneg _
end
end DistinctDistances.SparseCones
namespace DistinctDistances.SparseCones
open scoped BigOperators Classical
noncomputable section
variable {d : ℕ}
theorem cyl_eval_fixed (i₀ : Fin d) (x v : Point d) :
    MvPolynomial.eval (TrackD.productPoint x v)
      (MvPolynomial.X (finSumFinEquiv (Sum.inr i₀)) - 1) = v i₀ - 1 := by
  rw [map_sub, MvPolynomial.eval_X, map_one]
  congr 1
  show (TrackD.productPoint x v) (finSumFinEquiv (Sum.inr i₀)) = v i₀
  unfold TrackD.productPoint TrackD.pairPt
  rw [Function.comp_apply, Equiv.symm_apply_apply]
  rfl
end
end DistinctDistances.SparseCones
namespace DistinctDistances.SparseCones
open scoped BigOperators Classical
noncomputable section
variable {d : ℕ}
abbrev CylFree (d : ℕ) (i₀ : Fin d) := { j : Fin d // j ≠ i₀ }
def cylIdeal (i₀ : Fin d) (X : AffineVariety d) (T : Finset (CylFree d i₀)) :
    Ideal (Poly (d + d)) :=
  Ideal.span (commonSourcePolynomial '' (X.ideal : Set (Poly d)) ∪
    {MvPolynomial.X (finSumFinEquiv (Sum.inr i₀)) - 1} ∪
    ((fun s : CylFree d i₀ => MvPolynomial.X (finSumFinEquiv (Sum.inr s.val))) '' ↑T))
def cylVar (i₀ : Fin d) (X : AffineVariety d) (T : Finset (CylFree d i₀)) :
    AffineVariety (d + d) :=
  AffineVariety.ofIdeal (cylIdeal i₀ X T)
end
end DistinctDistances.SparseCones
namespace DistinctDistances.SparseCones
open scoped BigOperators Classical
noncomputable section
variable {d : ℕ}
abbrev CylFreeRem (d : ℕ) (i₀ : Fin d) (T : Finset (CylFree d i₀)) :=
  { s : CylFree d i₀ // s ∉ T }
def cylPhiVal (i₀ : Fin d) (X : AffineVariety d) (T : Finset (CylFree d i₀))
    (k : Fin (d + d)) : MvPolynomial (CylFreeRem d i₀ T) (Poly d ⧸ X.ideal) :=
  Sum.elim (fun j => MvPolynomial.C (Ideal.Quotient.mk _ (MvPolynomial.X j)))
    (fun j => if heq : j = i₀ then 1
      else if hT : (⟨j, heq⟩ : CylFree d i₀) ∈ T then 0
      else MvPolynomial.X ⟨⟨j, heq⟩, hT⟩)
    (finSumFinEquiv.symm k)
def cylPhi (i₀ : Fin d) (X : AffineVariety d) (T : Finset (CylFree d i₀)) :
    Poly (d + d) →ₐ[ℂ]
      MvPolynomial (CylFreeRem d i₀ T) (Poly d ⧸ X.ideal) :=
  MvPolynomial.aeval (cylPhiVal i₀ X T)
theorem cylPhiVal_inl (i₀ : Fin d) (X : AffineVariety d)
    (T : Finset (CylFree d i₀)) (j : Fin d) :
    cylPhiVal i₀ X T (finSumFinEquiv (Sum.inl j)) =
      MvPolynomial.C (Ideal.Quotient.mk _ (MvPolynomial.X j)) := by
  unfold cylPhiVal
  rw [Equiv.symm_apply_apply, Sum.elim_inl]
theorem cylPhiVal_inr_eq (i₀ : Fin d) (X : AffineVariety d)
    (T : Finset (CylFree d i₀)) :
    cylPhiVal i₀ X T (finSumFinEquiv (Sum.inr i₀)) = 1 := by
  unfold cylPhiVal
  rw [Equiv.symm_apply_apply, Sum.elim_inr, dif_pos rfl]
theorem cylPhiVal_inr_mem (i₀ : Fin d) (X : AffineVariety d)
    (T : Finset (CylFree d i₀)) (s : CylFree d i₀) (hs : s ∈ T) :
    cylPhiVal i₀ X T (finSumFinEquiv (Sum.inr s.val)) = 0 := by
  unfold cylPhiVal
  rw [Equiv.symm_apply_apply, Sum.elim_inr, dif_neg s.property]
  exact dif_pos hs
theorem cylPhiVal_inr_free (i₀ : Fin d) (X : AffineVariety d)
    (T : Finset (CylFree d i₀)) (s : CylFree d i₀) (hs : s ∉ T) :
    cylPhiVal i₀ X T (finSumFinEquiv (Sum.inr s.val)) =
      MvPolynomial.X ⟨s, hs⟩ := by
  unfold cylPhiVal
  rw [Equiv.symm_apply_apply, Sum.elim_inr, dif_neg s.property]
  exact dif_neg hs
theorem cylPhi_src (i₀ : Fin d) (X : AffineVariety d)
    (T : Finset (CylFree d i₀)) (f : Poly d) :
    cylPhi i₀ X T (commonSourcePolynomial f) =
      MvPolynomial.C (Ideal.Quotient.mk _ f) := by
  have hren_add : ∀ p q : Poly d, commonSourcePolynomial (p + q) =
      commonSourcePolynomial p + commonSourcePolynomial q := by
    intro p q
    simp only [commonSourcePolynomial, MvPolynomial.rename_eq_aeval, map_add]
  have hren_mul_X : ∀ (p : Poly d) (n : Fin d),
      commonSourcePolynomial (p * MvPolynomial.X n) =
        commonSourcePolynomial p * commonSourcePolynomial (MvPolynomial.X n) := by
    intro p n
    simp only [commonSourcePolynomial, MvPolynomial.rename_eq_aeval, map_add, map_mul]
  have hscalar : ∀ a : ℂ, (algebraMap ℂ
      (MvPolynomial (CylFreeRem d i₀ T) (Poly d ⧸ X.ideal))) a =
      MvPolynomial.C (algebraMap ℂ (Poly d ⧸ X.ideal) a) := by
    intro a
    rw [IsScalarTower.algebraMap_eq ℂ (Poly d ⧸ X.ideal) _, MvPolynomial.algebraMap_eq]
    rfl
  show cylPhi i₀ X T (commonSourcePolynomial f) = _
  induction f using MvPolynomial.induction_on with
  | C a =>
    unfold commonSourcePolynomial
    rw [MvPolynomial.rename_C]
    show cylPhi i₀ X T (MvPolynomial.C a) = _
    unfold cylPhi
    rw [MvPolynomial.aeval_C]
    have eR : (Ideal.Quotient.mk (X.ideal : Ideal (Poly d))) (MvPolynomial.C a) =
        algebraMap ℂ (Poly d ⧸ X.ideal) a := by
      rw [← MvPolynomial.algebraMap_eq]
      rfl
    rw [eR]
    exact hscalar a
  | add p q hp hq =>
    rw [hren_add, map_add, hp, hq]
    simp only [map_add]
  | mul_X p n hp =>
    rw [hren_mul_X, map_mul, hp]
    simp only [map_mul]
    congr 1
    have eX : commonSourcePolynomial (MvPolynomial.X n) =
        MvPolynomial.X (finSumFinEquiv (Sum.inl n)) := MvPolynomial.rename_X _ _
    rw [eX]
    unfold cylPhi
    rw [MvPolynomial.aeval_X, cylPhiVal_inl]
theorem cylPhi_surjective (i₀ : Fin d) (X : AffineVariety d)
    (T : Finset (CylFree d i₀)) :
    Function.Surjective (cylPhi i₀ X T) := by
  intro t
  induction t using MvPolynomial.induction_on with
  | C r =>
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective r
    exact ⟨commonSourcePolynomial f, cylPhi_src i₀ X T f⟩
  | add p q hp hq =>
    obtain ⟨gp, hgp⟩ := hp
    obtain ⟨gq, hgq⟩ := hq
    exact ⟨gp + gq, by rw [map_add, hgp, hgq]⟩
  | mul_X p s hp =>
    obtain ⟨g, hg⟩ := hp
    refine ⟨g * MvPolynomial.X (finSumFinEquiv (Sum.inr s.val.val)), ?_⟩
    rw [map_mul, hg]
    congr 1
    show cylPhi i₀ X T (MvPolynomial.X (finSumFinEquiv (Sum.inr s.val.val))) = _
    unfold cylPhi
    rw [MvPolynomial.aeval_X]
    exact cylPhiVal_inr_free i₀ X T s.val s.property
theorem prod_split_e {M : Type} [CommMonoid M] (f : Fin (d + d) → M) :
    ∏ k, f k = (∏ j : Fin d, f (finSumFinEquiv (Sum.inl j))) *
      (∏ j : Fin d, f (finSumFinEquiv (Sum.inr j))) := by
  have hR : (∏ k : Fin (d + d), f k)
      = ∏ y : Fin d ⊕ Fin d, f (finSumFinEquiv y) := by
    apply Fintype.prod_equiv finSumFinEquiv.symm
    intro k
    simp
  rw [hR, Fintype.prod_sum_type]
theorem finsupp_prod_split {M N : Type} [Zero M] [CommMonoid N]
    (ν : Fin (d + d) →₀ M) (gval : Fin (d + d) → M → N)
    (h1 : ∀ i ∈ (Finset.univ : Finset (Fin (d + d))), gval i 0 = 1) :
    ν.prod gval =
      (∏ j : Fin d, gval (finSumFinEquiv (Sum.inl j)) (ν (finSumFinEquiv (Sum.inl j)))) *
      (∏ j : Fin d, gval (finSumFinEquiv (Sum.inr j)) (ν (finSumFinEquiv (Sum.inr j)))) := by
  have hU : ν.prod gval = ∏ k : Fin (d + d), gval k (ν k) := by
    rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ h1]
  rw [hU]
  exact prod_split_e _
def cylFirst (ν : Fin (d + d) →₀ ℕ) : Poly d :=
  ∏ j : Fin d, MvPolynomial.X j ^ (ν (finSumFinEquiv (Sum.inl j)))
theorem mk_C_eq (X : AffineVariety d) (a : ℂ) :
    Ideal.Quotient.mk (X.ideal : Ideal (Poly d)) (MvPolynomial.C a) =
      algebraMap ℂ (Poly d ⧸ X.ideal) a := by
  rw [← MvPolynomial.algebraMap_eq]
  rfl
theorem target_scalar_eq (i₀ : Fin d) (X : AffineVariety d)
    (T : Finset (CylFree d i₀)) (a : ℂ) :
    (algebraMap ℂ (MvPolynomial (CylFreeRem d i₀ T) (Poly d ⧸ X.ideal))) a =
      MvPolynomial.C (algebraMap ℂ (Poly d ⧸ X.ideal) a) := by
  rw [IsScalarTower.algebraMap_eq ℂ (Poly d ⧸ X.ideal) _, MvPolynomial.algebraMap_eq]
  rfl
theorem cylPhi_monomial (i₀ : Fin d) (X : AffineVariety d)
    (T : Finset (CylFree d i₀)) (ν : Fin (d + d) →₀ ℕ) (c : ℂ) :
    cylPhi i₀ X T (MvPolynomial.monomial ν c) =
      MvPolynomial.C (Ideal.Quotient.mk _
        (MvPolynomial.C c * cylFirst ν)) *
        (∏ j : Fin d, cylPhiVal i₀ X T (finSumFinEquiv (Sum.inr j)) ^
          (ν (finSumFinEquiv (Sum.inr j)))) := by
  have hinner : algebraMap ℂ (Poly d ⧸ X.ideal) c * Ideal.Quotient.mk _ (cylFirst ν)
      = Ideal.Quotient.mk _ (MvPolynomial.C c * cylFirst ν) := by
    rw [map_mul, mk_C_eq]
  have hS : (algebraMap ℂ
        (MvPolynomial (CylFreeRem d i₀ T) (Poly d ⧸ X.ideal))) c *
      MvPolynomial.C (Ideal.Quotient.mk _ (cylFirst ν)) =
      MvPolynomial.C (Ideal.Quotient.mk _
        (MvPolynomial.C c * cylFirst ν)) := by
    rw [target_scalar_eq, ← map_mul, hinner]
  have hP1 : (∏ j : Fin d, cylPhiVal i₀ X T (finSumFinEquiv (Sum.inl j)) ^
      (ν (finSumFinEquiv (Sum.inl j))))
      = MvPolynomial.C (Ideal.Quotient.mk _ (cylFirst ν)) := by
    simp only [cylPhiVal_inl, ← map_pow, ← map_prod, cylFirst]
  unfold cylPhi
  rw [MvPolynomial.aeval_monomial]
  rw [finsupp_prod_split _ _ (fun i _ => pow_zero _)]
  rw [hP1, ← mul_assoc, hS]
def cylMExp (i₀ : Fin d) (T : Finset (CylFree d i₀)) (ν : Fin (d + d) →₀ ℕ) :
    CylFreeRem d i₀ T →₀ ℕ :=
  Finsupp.onFinset Finset.univ
    (fun s => ν (finSumFinEquiv (Sum.inr s.val.val)))
    (fun _ _ => Finset.mem_univ _)
theorem sigma_prod_eq {M : Type} [CommMonoid M]
    {i₀ : Fin d} {T : Finset (CylFree d i₀)}
    (F : CylFreeRem d i₀ T → M) (G : Fin d → M)
    (hG0 : G i₀ = 1)
    (hGT : ∀ s ∈ T, G s.val = 1)
    (hFG : ∀ s : CylFreeRem d i₀ T, F s = G s.val.val) :
    ∏ s, F s = ∏ j, G j := by
  classical
  set img : Finset (Fin d) :=
    Finset.image (fun s : CylFreeRem d i₀ T => s.val.val) Finset.univ with himgdef
  have hmaps : ∀ a : CylFreeRem d i₀ T, ∀ _ : a ∈ (Finset.univ : Finset (CylFreeRem d i₀ T)),
      (fun s : CylFreeRem d i₀ T => s.val.val) a ∈ img := by
    intro a _
    rw [himgdef]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hinj : ∀ a₁ : CylFreeRem d i₀ T, ∀ _ : a₁ ∈ (Finset.univ : Finset (CylFreeRem d i₀ T)),
      ∀ a₂ : CylFreeRem d i₀ T, ∀ _ : a₂ ∈ (Finset.univ : Finset (CylFreeRem d i₀ T)),
      (fun s : CylFreeRem d i₀ T => s.val.val) a₁ =
        (fun s : CylFreeRem d i₀ T => s.val.val) a₂ → a₁ = a₂ := by
    intro a₁ _ a₂ _ hab
    have h1 : a₁.val = a₂.val := Subtype.val_injective hab
    exact Subtype.ext h1
  have hsurj : ∀ b ∈ img, ∃ a, ∃ _ : a ∈ (Finset.univ : Finset (CylFreeRem d i₀ T)),
      (fun s : CylFreeRem d i₀ T => s.val.val) a = b := by
    intro b hb
    obtain ⟨a, ha, hab⟩ := Finset.mem_image.mp (himgdef ▸ hb)
    exact ⟨a, ha, hab⟩
  have hval : ∀ a : CylFreeRem d i₀ T, ∀ _ : a ∈ (Finset.univ : Finset (CylFreeRem d i₀ T)),
      F a = G ((fun s : CylFreeRem d i₀ T => s.val.val) a) :=
    fun a _ => hFG a
  have hB : (∏ s, F s) = ∏ j ∈ img, G j :=
    Finset.prod_bij (fun s _ => s.val.val) hmaps hinj hsurj hval
  have hA : (∏ j, G j) = ∏ j ∈ img, G j := by
    apply (Finset.prod_subset (Finset.subset_univ _) _).symm
    intro j _ hj
    by_cases heq : j = i₀
    · rw [heq]; exact hG0
    · have hmem : (⟨j, heq⟩ : CylFree d i₀) ∈ T := by
        by_contra hcon
        have hhit : j ∈ img := by
          rw [himgdef]
          exact Finset.mem_image_of_mem _
            (Finset.mem_univ (⟨⟨j, heq⟩, hcon⟩ : CylFreeRem d i₀ T))
        exact hj hhit
      have := hGT _ hmem
      simpa using this
  rw [hB, ← hA]
theorem free_part_eq (i₀ : Fin d) (X : AffineVariety d)
    (T : Finset (CylFree d i₀)) (ν : Fin (d + d) →₀ ℕ)
    (hlive : ∀ s ∈ T, ν (finSumFinEquiv (Sum.inr s.val)) = 0) :
    (∏ j : Fin d, cylPhiVal i₀ X T (finSumFinEquiv (Sum.inr j)) ^
      (ν (finSumFinEquiv (Sum.inr j))))
    = MvPolynomial.monomial (cylMExp i₀ T ν) 1 := by
  have hG0 : cylPhiVal i₀ X T (finSumFinEquiv (Sum.inr i₀)) ^
      (ν (finSumFinEquiv (Sum.inr i₀))) = 1 := by
    rw [cylPhiVal_inr_eq, one_pow]
  have hGT : ∀ s ∈ T, cylPhiVal i₀ X T (finSumFinEquiv (Sum.inr s.val)) ^
      (ν (finSumFinEquiv (Sum.inr s.val))) = 1 := by
    intro s hs
    rw [cylPhiVal_inr_mem _ _ _ _ hs, hlive s hs, pow_zero]
  have hFG : ∀ s : CylFreeRem d i₀ T,
      MvPolynomial.X s ^ (ν (finSumFinEquiv (Sum.inr s.val.val)))
      = cylPhiVal i₀ X T (finSumFinEquiv (Sum.inr s.val.val)) ^
        (ν (finSumFinEquiv (Sum.inr s.val.val))) := by
    intro s
    rw [cylPhiVal_inr_free _ _ _ _ s.property]
  have hreidx : (∏ s : CylFreeRem d i₀ T,
        MvPolynomial.X s ^ (ν (finSumFinEquiv (Sum.inr s.val.val))))
      = ∏ j : Fin d, cylPhiVal i₀ X T (finSumFinEquiv (Sum.inr j)) ^
        (ν (finSumFinEquiv (Sum.inr j))) :=
    sigma_prod_eq
      (fun s : CylFreeRem d i₀ T =>
        MvPolynomial.X s ^ (ν (finSumFinEquiv (Sum.inr s.val.val))))
      (fun j : Fin d => cylPhiVal i₀ X T (finSumFinEquiv (Sum.inr j)) ^
        (ν (finSumFinEquiv (Sum.inr j)))) hG0 hGT hFG
  rw [← hreidx]
  have hexp : ∀ s : CylFreeRem d i₀ T,
      ν (finSumFinEquiv (Sum.inr s.val.val)) = cylMExp i₀ T ν s := by
    intro s
    simp only [cylMExp, Finsupp.onFinset_apply]
  simp only [hexp]
  rw [← MvPolynomial.prod_X_pow_eq_monomial]
  apply (Finset.prod_subset (Finset.subset_univ _) _).symm
  intro s _ hs
  have h0 : cylMExp i₀ T ν s = 0 :=
    Finsupp.notMem_support_iff.mp hs
  rw [h0, pow_zero]
theorem dead_part_eq (i₀ : Fin d) (X : AffineVariety d)
    (T : Finset (CylFree d i₀)) (ν : Fin (d + d) →₀ ℕ)
    (hdead : ∃ s ∈ T, ν (finSumFinEquiv (Sum.inr s.val)) ≠ 0) :
    (∏ j : Fin d, cylPhiVal i₀ X T (finSumFinEquiv (Sum.inr j)) ^
      (ν (finSumFinEquiv (Sum.inr j)))) = 0 := by
  obtain ⟨s, hs, hne⟩ := hdead
  apply Finset.prod_eq_zero (Finset.mem_univ s.val)
  rw [cylPhiVal_inr_mem _ _ _ _ hs]
  exact zero_pow hne
theorem first_prod_eq (ν : Fin (d + d) →₀ ℕ) :
    (∏ j : Fin d, MvPolynomial.X (finSumFinEquiv (Sum.inl j)) ^
      (ν (finSumFinEquiv (Sum.inl j)))) =
      commonSourcePolynomial (cylFirst ν) := by
  unfold cylFirst commonSourcePolynomial
  rw [MvPolynomial.rename_eq_aeval, map_prod]
  apply Finset.prod_congr rfl
  intro j _
  simp only [map_pow, MvPolynomial.aeval_X]
  rfl
theorem monomial_split (ν : Fin (d + d) →₀ ℕ) (c : ℂ) :
    MvPolynomial.monomial ν c = MvPolynomial.C c *
      ((∏ j : Fin d, MvPolynomial.X (finSumFinEquiv (Sum.inl j)) ^
        (ν (finSumFinEquiv (Sum.inl j)))) *
      (∏ j : Fin d, MvPolynomial.X (finSumFinEquiv (Sum.inr j)) ^
        (ν (finSumFinEquiv (Sum.inr j))))) := by
  rw [MvPolynomial.monomial_eq]
  congr 1
  exact finsupp_prod_split _ _ (fun i _ => pow_zero _)
theorem second_part_eq (i₀ : Fin d) (X : AffineVariety d)
    (T : Finset (CylFree d i₀)) (ν : Fin (d + d) →₀ ℕ)
    (hlive : ∀ s ∈ T, ν (finSumFinEquiv (Sum.inr s.val)) = 0)
    (m₀ : CylFreeRem d i₀ T →₀ ℕ) (hm : cylMExp i₀ T ν = m₀) :
    ((∏ j : Fin d, MvPolynomial.X (finSumFinEquiv (Sum.inr j)) ^
      (ν (finSumFinEquiv (Sum.inr j))) : Poly (d + d)))
    = MvPolynomial.X (finSumFinEquiv (Sum.inr i₀)) ^ (ν (finSumFinEquiv (Sum.inr i₀))) *
      (∏ s : CylFreeRem d i₀ T, MvPolynomial.X (finSumFinEquiv (Sum.inr s.val.val)) ^ (m₀ s)) := by
  classical
  set fixedFin : Finset (Fin d) := T.image (fun s => s.val) with hfixeddef
  set freeFin : Finset (Fin d) := Finset.univ.erase i₀ \ fixedFin with hfreedef
  have hfixed_sub : fixedFin ⊆ Finset.univ.erase i₀ := by
    intro j hj
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp (hfixeddef ▸ hj)
    rw [Finset.mem_erase]
    exact ⟨s.property, Finset.mem_univ _⟩
  have hpart : Finset.univ.erase i₀ = fixedFin ∪ freeFin := by
    rw [hfreedef]
    exact (Finset.union_sdiff_of_subset hfixed_sub).symm
  have hdisj : Disjoint fixedFin freeFin := by
    rw [hfreedef]
    exact Finset.disjoint_sdiff
  have h1 : ((∏ j : Fin d, MvPolynomial.X (finSumFinEquiv (Sum.inr j)) ^
      (ν (finSumFinEquiv (Sum.inr j))) : Poly (d + d)))
      = MvPolynomial.X (finSumFinEquiv (Sum.inr i₀)) ^ (ν (finSumFinEquiv (Sum.inr i₀))) *
        ∏ j ∈ Finset.univ.erase i₀, MvPolynomial.X (finSumFinEquiv (Sum.inr j)) ^
          (ν (finSumFinEquiv (Sum.inr j))) :=
    (Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)).symm
  have hfixed1 : ((∏ j ∈ fixedFin, MvPolynomial.X (finSumFinEquiv (Sum.inr j)) ^
      (ν (finSumFinEquiv (Sum.inr j))) : Poly (d + d))) = 1 := by
    apply Finset.prod_eq_one
    intro j hj
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (hfixeddef ▸ hj)
    rw [hlive s hs, pow_zero]
  have hsplit : ((∏ j ∈ Finset.univ.erase i₀, MvPolynomial.X (finSumFinEquiv (Sum.inr j)) ^
      (ν (finSumFinEquiv (Sum.inr j))) : Poly (d + d)))
      = (∏ s : CylFreeRem d i₀ T, MvPolynomial.X (finSumFinEquiv (Sum.inr s.val.val)) ^ (m₀ s)) := by
    have hfree : ((∏ j ∈ freeFin, MvPolynomial.X (finSumFinEquiv (Sum.inr j)) ^
        (ν (finSumFinEquiv (Sum.inr j))) : Poly (d + d)))
        = ∏ s : CylFreeRem d i₀ T, MvPolynomial.X (finSumFinEquiv (Sum.inr s.val.val)) ^ (m₀ s) := by
      have hmaps : ∀ a : CylFreeRem d i₀ T, ∀ _ : a ∈ (Finset.univ : Finset (CylFreeRem d i₀ T)),
          (fun s : CylFreeRem d i₀ T => s.val.val) a ∈ freeFin := by
        intro s _
        have hne : s.val.val ≠ i₀ := s.val.property
        have hnfixed : s.val.val ∉ fixedFin := by
          intro hcon
          obtain ⟨s', hs', heq⟩ := Finset.mem_image.mp (hfixeddef ▸ hcon)
          have heq2 : s.val = s' := Subtype.ext heq.symm
          rw [← heq2] at hs'
          exact s.property hs'
        rw [hfreedef]
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩, hnfixed⟩
      have hinj : ∀ a₁ : CylFreeRem d i₀ T, ∀ _ : a₁ ∈ (Finset.univ : Finset (CylFreeRem d i₀ T)),
          ∀ a₂ : CylFreeRem d i₀ T, ∀ _ : a₂ ∈ (Finset.univ : Finset (CylFreeRem d i₀ T)),
          (fun s : CylFreeRem d i₀ T => s.val.val) a₁ =
            (fun s : CylFreeRem d i₀ T => s.val.val) a₂ → a₁ = a₂ := by
        intro a₁ _ a₂ _ hab
        have h1 : a₁.val = a₂.val := Subtype.val_injective hab
        exact Subtype.ext h1
      have hsurj : ∀ b ∈ freeFin, ∃ a, ∃ _ : a ∈ (Finset.univ : Finset (CylFreeRem d i₀ T)),
          (fun s : CylFreeRem d i₀ T => s.val.val) a = b := by
        intro j hj
        have hjne : j ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hj).1).1
        have hjnfixed : j ∉ fixedFin := (Finset.mem_sdiff.mp hj).2
        have hT : (⟨j, hjne⟩ : CylFree d i₀) ∉ T := by
          intro hcon
          apply hjnfixed
          rw [hfixeddef]
          exact Finset.mem_image_of_mem _ hcon
        exact ⟨⟨⟨j, hjne⟩, hT⟩, Finset.mem_univ _, rfl⟩
      have hval : ∀ a : CylFreeRem d i₀ T, ∀ _ : a ∈ (Finset.univ : Finset (CylFreeRem d i₀ T)),
          (MvPolynomial.X (finSumFinEquiv (Sum.inr a.val.val)) ^ (m₀ a) : Poly (d + d))
          = MvPolynomial.X (finSumFinEquiv (Sum.inr a.val.val)) ^
            (ν (finSumFinEquiv (Sum.inr a.val.val))) := by
        intro s _
        have hexp : m₀ s = ν (finSumFinEquiv (Sum.inr s.val.val)) := by
          rw [← hm]
          simp only [cylMExp, Finsupp.onFinset_apply]
        rw [hexp]
      have hbij := Finset.prod_bij (f :=
          fun s : CylFreeRem d i₀ T =>
            (MvPolynomial.X (finSumFinEquiv (Sum.inr s.val.val)) ^ (m₀ s) : Poly (d + d)))
        (g := fun j : Fin d =>
          (MvPolynomial.X (finSumFinEquiv (Sum.inr j)) ^ (ν (finSumFinEquiv (Sum.inr j))) : Poly (d + d)))
        (fun s : CylFreeRem d i₀ T => fun _ => s.val.val)
        hmaps hinj hsurj hval
      exact hbij.symm
    have hunion : Finset.univ.erase i₀ = fixedFin ∪ freeFin := hpart
    calc (∏ j ∈ Finset.univ.erase i₀, MvPolynomial.X (finSumFinEquiv (Sum.inr j)) ^
          (ν (finSumFinEquiv (Sum.inr j))) : Poly (d + d))
        = (∏ j ∈ fixedFin, MvPolynomial.X (finSumFinEquiv (Sum.inr j)) ^
            (ν (finSumFinEquiv (Sum.inr j)))) *
          (∏ j ∈ freeFin, MvPolynomial.X (finSumFinEquiv (Sum.inr j)) ^
            (ν (finSumFinEquiv (Sum.inr j)))) := by
          rw [hunion, Finset.prod_union hdisj]
      _ = 1 * (∏ s : CylFreeRem d i₀ T, MvPolynomial.X (finSumFinEquiv (Sum.inr s.val.val)) ^ (m₀ s)) := by
          rw [hfixed1, hfree]
      _ = ∏ s : CylFreeRem d i₀ T, MvPolynomial.X (finSumFinEquiv (Sum.inr s.val.val)) ^ (m₀ s) := by
          rw [one_mul]
  rw [h1, hsplit]
theorem rename_src_mul (p q : Poly d) :
    commonSourcePolynomial (p * q) =
      commonSourcePolynomial p * commonSourcePolynomial q := by
  simp only [commonSourcePolynomial, MvPolynomial.rename_eq_aeval, map_mul]
theorem rename_src_C (a : ℂ) :
    commonSourcePolynomial (MvPolynomial.C a) = (MvPolynomial.C a : Poly (d + d)) := by
  unfold commonSourcePolynomial
  rw [MvPolynomial.rename_C]
theorem rename_src_sum {ι : Type} (s : Finset ι) (f : ι → Poly d) :
    commonSourcePolynomial (∑ i ∈ s, f i) = ∑ i ∈ s, commonSourcePolynomial (f i) := by
  simp only [commonSourcePolynomial, MvPolynomial.rename_eq_aeval, map_sum]
theorem cylDead_mem (i₀ : Fin d) (X : AffineVariety d)
    (T : Finset (CylFree d i₀)) (g : Poly (d + d)) :
    ∑ ν ∈ g.support.filter (fun ν : Fin (d + d) →₀ ℕ =>
      ∃ s ∈ T, ν (finSumFinEquiv (Sum.inr s.val)) ≠ 0),
      MvPolynomial.monomial ν (g.coeff ν) ∈ cylIdeal i₀ X T := by
  classical
  apply Ideal.sum_mem
  intro ν hν
  have hdead : ∃ s ∈ T, ν (finSumFinEquiv (Sum.inr s.val)) ≠ 0 :=
    (Finset.mem_filter.mp hν).2
  obtain ⟨s, hs, hne⟩ := hdead
  have hXmem : MvPolynomial.X (finSumFinEquiv (Sum.inr s.val)) ∈ cylIdeal i₀ X T := by
    unfold cylIdeal
    exact Ideal.subset_span (Or.inr ⟨s, Finset.mem_coe.mpr hs, rfl⟩)
  obtain ⟨q, hq⟩ := MvPolynomial.X_dvd_monomial.mpr
    (Or.inr hne : (g.coeff ν) = 0 ∨ ν (finSumFinEquiv (Sum.inr s.val)) ≠ 0)
  rw [hq]
  exact Ideal.mul_mem_right _ _ hXmem
theorem cylRcoeff_vanish (i₀ : Fin d) (X : AffineVariety d)
    (T : Finset (CylFree d i₀)) (g : Poly (d + d))
    (hgPhi : cylPhi i₀ X T g = 0) (m₀ : CylFreeRem d i₀ T →₀ ℕ) :
    ∑ ν ∈ g.support.filter (fun ν =>
      (∀ s ∈ T, ν (finSumFinEquiv (Sum.inr s.val)) = 0) ∧ cylMExp i₀ T ν = m₀),
      Ideal.Quotient.mk (X.ideal : Ideal (Poly d)) (MvPolynomial.C (g.coeff ν) * cylFirst ν) = 0 := by
  classical
  have hsum0 : (∑ ν ∈ g.support, MvPolynomial.C (Ideal.Quotient.mk _
        (MvPolynomial.C (g.coeff ν) * cylFirst ν)) *
      (∏ j : Fin d, cylPhiVal i₀ X T (finSumFinEquiv (Sum.inr j)) ^
        (ν (finSumFinEquiv (Sum.inr j))))) = 0 := by
    have e : (∑ ν ∈ g.support, MvPolynomial.C (Ideal.Quotient.mk _
          (MvPolynomial.C (g.coeff ν) * cylFirst ν)) *
        (∏ j : Fin d, cylPhiVal i₀ X T (finSumFinEquiv (Sum.inr j)) ^
          (ν (finSumFinEquiv (Sum.inr j)))))
        = cylPhi i₀ X T g := by
      simp only [← cylPhi_monomial]
      rw [← map_sum, ← MvPolynomial.as_sum g]
    rw [e]
    exact hgPhi
  have hlc : (∑ ν ∈ g.support, MvPolynomial.lcoeff _ m₀
      (MvPolynomial.C (Ideal.Quotient.mk _
        (MvPolynomial.C (g.coeff ν) * cylFirst ν)) *
        (∏ j : Fin d, cylPhiVal i₀ X T (finSumFinEquiv (Sum.inr j)) ^
          (ν (finSumFinEquiv (Sum.inr j)))))) = 0 := by
    have hcongr := congrArg (MvPolynomial.lcoeff _ m₀) hsum0
    simpa using hcongr
  have hterm : ∀ ν ∈ g.support, MvPolynomial.lcoeff _ m₀
      (MvPolynomial.C (Ideal.Quotient.mk _
        (MvPolynomial.C (g.coeff ν) * cylFirst ν)) *
        (∏ j : Fin d, cylPhiVal i₀ X T (finSumFinEquiv (Sum.inr j)) ^
          (ν (finSumFinEquiv (Sum.inr j)))))
      = if ((∀ s ∈ T, ν (finSumFinEquiv (Sum.inr s.val)) = 0) ∧ cylMExp i₀ T ν = m₀)
        then Ideal.Quotient.mk _
          (MvPolynomial.C (g.coeff ν) * cylFirst ν) else 0 := by
    intro ν _
    by_cases hlive : ∀ s ∈ T, ν (finSumFinEquiv (Sum.inr s.val)) = 0
    · by_cases hmatch : cylMExp i₀ T ν = m₀
      · rw [if_pos ⟨hlive, hmatch⟩]
        have eP : (∏ j : Fin d, cylPhiVal i₀ X T (finSumFinEquiv (Sum.inr j)) ^
            (ν (finSumFinEquiv (Sum.inr j))))
            = MvPolynomial.monomial m₀ 1 := by
          rw [← hmatch]
          exact free_part_eq _ _ _ _ hlive
        rw [eP, ← MvPolynomial.smul_eq_C_mul, map_smul]
        have e1 : MvPolynomial.lcoeff (Poly d ⧸ X.ideal) m₀
            (MvPolynomial.monomial m₀ (1 : Poly d ⧸ X.ideal)) = 1 := by
          rw [MvPolynomial.lcoeff_apply, MvPolynomial.coeff_monomial]
          simp
        rw [e1, smul_eq_mul, mul_one]
      · rw [if_neg (fun h => hmatch h.2)]
        have eP : (∏ j : Fin d, cylPhiVal i₀ X T (finSumFinEquiv (Sum.inr j)) ^
            (ν (finSumFinEquiv (Sum.inr j))))
            = MvPolynomial.monomial (cylMExp i₀ T ν) 1 :=
          free_part_eq _ _ _ _ hlive
        rw [eP, ← MvPolynomial.smul_eq_C_mul, map_smul]
        have e0 : MvPolynomial.lcoeff (Poly d ⧸ X.ideal) m₀
            (MvPolynomial.monomial (cylMExp i₀ T ν) (1 : Poly d ⧸ X.ideal)) = 0 := by
          rw [MvPolynomial.lcoeff_apply, MvPolynomial.coeff_monomial]
          simp [hmatch]
        rw [e0, smul_eq_mul, mul_zero]
    · rw [if_neg (fun h => hlive h.1)]
      have eP : (∏ j : Fin d, cylPhiVal i₀ X T (finSumFinEquiv (Sum.inr j)) ^
          (ν (finSumFinEquiv (Sum.inr j)))) = 0 := by
        apply dead_part_eq
        push_neg at hlive
        exact hlive
      rw [eP, mul_zero]
      exact map_zero _
  rw [Finset.sum_congr rfl (fun ν hν => hterm ν hν)] at hlc
  rw [← Finset.sum_filter] at hlc
  exact hlc
theorem cylGroup_mem (i₀ : Fin d) (X : AffineVariety d)
    (T : Finset (CylFree d i₀)) (g : Poly (d + d))
    (hgPhi : cylPhi i₀ X T g = 0) (m₀ : CylFreeRem d i₀ T →₀ ℕ) :
    ∑ ν ∈ g.support.filter (fun ν : Fin (d + d) →₀ ℕ =>
      (∀ s ∈ T, ν (finSumFinEquiv (Sum.inr s.val)) = 0) ∧ cylMExp i₀ T ν = m₀),
      MvPolynomial.monomial ν (g.coeff ν) ∈ cylIdeal i₀ X T := by
  classical
  set Grp := g.support.filter (fun ν : Fin (d + d) →₀ ℕ =>
    (∀ s ∈ T, ν (finSumFinEquiv (Sum.inr s.val)) = 0) ∧ cylMExp i₀ T ν = m₀) with hGrpdef
  set u : Poly (d + d) := MvPolynomial.X (finSumFinEquiv (Sum.inr i₀)) with hudef
  have hmem : ∀ ν ∈ Grp, (∀ s ∈ T, ν (finSumFinEquiv (Sum.inr s.val)) = 0) ∧
      cylMExp i₀ T ν = m₀ := fun ν hν => (Finset.mem_filter.mp hν).2
  set A : Poly d := ∑ ν ∈ Grp, MvPolynomial.C (g.coeff ν) * cylFirst ν with hAdef
  have hRvan : ∑ ν ∈ Grp, Ideal.Quotient.mk (X.ideal : Ideal (Poly d))
      (MvPolynomial.C (g.coeff ν) * cylFirst ν) = 0 :=
    cylRcoeff_vanish _ _ _ _ hgPhi _
  have hmkA : Ideal.Quotient.mk (X.ideal : Ideal (Poly d)) A = 0 := by
    rw [hAdef, map_sum]
    exact hRvan
  have hAX : A ∈ X.ideal := Ideal.Quotient.eq_zero_iff_mem.mp hmkA
  set R : Poly (d + d) := commonSourcePolynomial A with hRdef
  have hRmem : R ∈ cylIdeal i₀ X T := by
    have himg : commonSourcePolynomial A ∈ commonSourcePolynomial '' (X.ideal : Set (Poly d)) :=
      ⟨A, hAX, rfl⟩
    unfold cylIdeal
    exact Ideal.subset_span (Or.inl (Or.inl himg))
  set H : Poly (d + d) := ∑ ν ∈ Grp, commonSourcePolynomial
      (MvPolynomial.C (g.coeff ν) * cylFirst ν) *
      u ^ (ν (finSumFinEquiv (Sum.inr i₀))) with hHdef
  have hGW : (∑ ν ∈ Grp, MvPolynomial.monomial ν (g.coeff ν)) = H *
      (∏ s : CylFreeRem d i₀ T, MvPolynomial.X (finSumFinEquiv (Sum.inr s.val.val)) ^ (m₀ s)) := by
    rw [hHdef, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro ν hν
    have hlive := (hmem ν hν).1
    have hmatch := (hmem ν hν).2
    rw [monomial_split, first_prod_eq,
      second_part_eq i₀ X T ν hlive m₀ hmatch]
    have eC : commonSourcePolynomial (MvPolynomial.C (g.coeff ν) * cylFirst ν)
        = MvPolynomial.C (g.coeff ν) * commonSourcePolynomial (cylFirst ν) := by
      rw [rename_src_mul, rename_src_C]
    rw [eC]
    ring
  have hHR : H - R = (u - 1) * (∑ ν ∈ Grp, commonSourcePolynomial
      (MvPolynomial.C (g.coeff ν) * cylFirst ν) *
      (∑ i ∈ Finset.range (ν (finSumFinEquiv (Sum.inr i₀))), u ^ i)) := by
    have hRexp : R = ∑ ν ∈ Grp, commonSourcePolynomial
        (MvPolynomial.C (g.coeff ν) * cylFirst ν) * 1 := by
      rw [hRdef, hAdef, rename_src_sum]
      apply Finset.sum_congr rfl
      intro ν _
      rw [mul_one]
    rw [hHdef, hRexp, ← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ν _
    have egeom : u ^ (ν (finSumFinEquiv (Sum.inr i₀))) - 1
        = (u - 1) * (∑ i ∈ Finset.range (ν (finSumFinEquiv (Sum.inr i₀))), u ^ i) := by
      have hgeom := geom_sum₂_mul u (1 : Poly (d + d)) (ν (finSumFinEquiv (Sum.inr i₀)))
      simpa [mul_comm] using hgeom.symm
    calc commonSourcePolynomial (MvPolynomial.C (g.coeff ν) * cylFirst ν) *
            u ^ (ν (finSumFinEquiv (Sum.inr i₀))) -
          commonSourcePolynomial (MvPolynomial.C (g.coeff ν) * cylFirst ν) * 1
        = commonSourcePolynomial (MvPolynomial.C (g.coeff ν) * cylFirst ν) *
            (u ^ (ν (finSumFinEquiv (Sum.inr i₀))) - 1) := by ring
      _ = commonSourcePolynomial (MvPolynomial.C (g.coeff ν) * cylFirst ν) *
            ((u - 1) * (∑ i ∈ Finset.range (ν (finSumFinEquiv (Sum.inr i₀))), u ^ i)) := by
          rw [egeom]
      _ = (u - 1) * (commonSourcePolynomial (MvPolynomial.C (g.coeff ν) * cylFirst ν) *
            (∑ i ∈ Finset.range (ν (finSumFinEquiv (Sum.inr i₀))), u ^ i)) := by ring
  have hHmem : H ∈ cylIdeal i₀ X T := by
    have hU1 : u - 1 ∈ cylIdeal i₀ X T := by
      unfold cylIdeal
      exact Ideal.subset_span (Or.inl (Or.inr rfl))
    have hmem2 : H - R ∈ cylIdeal i₀ X T := by
      rw [hHR]
      exact Ideal.mul_mem_right _ _ hU1
    have hHeq : H = R + (H - R) := by abel
    rw [hHeq]
    exact Ideal.add_mem _ hRmem hmem2
  rw [hGW]
  exact Ideal.mul_mem_right _ _ hHmem
theorem cylKer_eq (i₀ : Fin d) (X : AffineVariety d) (T : Finset (CylFree d i₀)) :
    RingHom.ker (cylPhi i₀ X T).toRingHom = cylIdeal i₀ X T := by
  apply le_antisymm
  ·
    intro g hg
    have hgPhi : cylPhi i₀ X T g = 0 := RingHom.mem_ker.mp hg
    show g ∈ Ideal.span _
    have hsplit : (∑ ν ∈ g.support.filter (fun ν : Fin (d + d) →₀ ℕ =>
          ∃ s ∈ T, ν (finSumFinEquiv (Sum.inr s.val)) ≠ 0),
          MvPolynomial.monomial ν (g.coeff ν)) +
        (∑ ν ∈ g.support.filter (fun ν : Fin (d + d) →₀ ℕ =>
          ∀ s ∈ T, ν (finSumFinEquiv (Sum.inr s.val)) = 0),
          MvPolynomial.monomial ν (g.coeff ν)) = g := by
      have hU : g.support.filter (fun ν : Fin (d + d) →₀ ℕ =>
          ∃ s ∈ T, ν (finSumFinEquiv (Sum.inr s.val)) ≠ 0) ∪
          g.support.filter (fun ν : Fin (d + d) →₀ ℕ =>
          ∀ s ∈ T, ν (finSumFinEquiv (Sum.inr s.val)) = 0) = g.support := by
        ext ν
        simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨hmem, -⟩ | ⟨hmem, -⟩) <;> exact hmem
        · intro hmem
          by_cases hd : (∃ s ∈ T, ν (finSumFinEquiv (Sum.inr s.val)) ≠ 0)
          · exact Or.inl ⟨hmem, hd⟩
          · right
            refine ⟨hmem, ?_⟩
            intro s hs
            by_contra hne
            exact hd ⟨s, hs, hne⟩
      have hD : Disjoint (g.support.filter (fun ν : Fin (d + d) →₀ ℕ =>
          ∃ s ∈ T, ν (finSumFinEquiv (Sum.inr s.val)) ≠ 0))
          (g.support.filter (fun ν : Fin (d + d) →₀ ℕ =>
          ∀ s ∈ T, ν (finSumFinEquiv (Sum.inr s.val)) = 0)) := by
        rw [Finset.disjoint_left]
        intro ν hD hL
        obtain ⟨-, hd⟩ := Finset.mem_filter.mp hD
        obtain ⟨-, hl⟩ := Finset.mem_filter.mp hL
        obtain ⟨s, hs, hne⟩ := hd
        exact hne (hl s hs)
      calc (∑ ν ∈ g.support.filter (fun ν : Fin (d + d) →₀ ℕ =>
              ∃ s ∈ T, ν (finSumFinEquiv (Sum.inr s.val)) ≠ 0),
              MvPolynomial.monomial ν (g.coeff ν)) +
            (∑ ν ∈ g.support.filter (fun ν : Fin (d + d) →₀ ℕ =>
              ∀ s ∈ T, ν (finSumFinEquiv (Sum.inr s.val)) = 0),
              MvPolynomial.monomial ν (g.coeff ν))
          = ∑ ν ∈ (g.support.filter (fun ν : Fin (d + d) →₀ ℕ =>
              ∃ s ∈ T, ν (finSumFinEquiv (Sum.inr s.val)) ≠ 0) ∪
            g.support.filter (fun ν : Fin (d + d) →₀ ℕ =>
              ∀ s ∈ T, ν (finSumFinEquiv (Sum.inr s.val)) = 0)),
            MvPolynomial.monomial ν (g.coeff ν) := (Finset.sum_union hD).symm
        _ = ∑ ν ∈ g.support, MvPolynomial.monomial ν (g.coeff ν) := by rw [hU]
        _ = g := (MvPolynomial.as_sum g).symm
    have hdead : (∑ ν ∈ g.support.filter (fun ν : Fin (d + d) →₀ ℕ =>
          ∃ s ∈ T, ν (finSumFinEquiv (Sum.inr s.val)) ≠ 0),
          MvPolynomial.monomial ν (g.coeff ν)) ∈ cylIdeal i₀ X T :=
      cylDead_mem _ _ _ _
    have hlive : (∑ ν ∈ g.support.filter (fun ν : Fin (d + d) →₀ ℕ =>
          ∀ s ∈ T, ν (finSumFinEquiv (Sum.inr s.val)) = 0),
          MvPolynomial.monomial ν (g.coeff ν)) ∈ cylIdeal i₀ X T := by
      set L := g.support.filter (fun ν : Fin (d + d) →₀ ℕ =>
        ∀ s ∈ T, ν (finSumFinEquiv (Sum.inr s.val)) = 0) with hLdef
      set Img := L.image (fun ν => cylMExp i₀ T ν) with hImgdef
      have hfib : (∑ ν ∈ L, MvPolynomial.monomial ν (g.coeff ν))
          = ∑ m₀ ∈ Img, ∑ ν ∈ L.filter (fun ν => cylMExp i₀ T ν = m₀),
            MvPolynomial.monomial ν (g.coeff ν) := by
        have hmaps : ∀ i ∈ L, (fun ν => cylMExp i₀ T ν) i ∈ Img := by
          intro i hi
          rw [hImgdef]
          exact Finset.mem_image_of_mem _ hi
        have hfw := Finset.sum_fiberwise_of_maps_to hmaps
          (fun ν => MvPolynomial.monomial ν (g.coeff ν))
        exact hfw.symm
      rw [hfib]
      apply Ideal.sum_mem
      intro m₀ _
      have hfibeq : L.filter (fun ν => cylMExp i₀ T ν = m₀)
          = g.support.filter (fun ν : Fin (d + d) →₀ ℕ =>
            (∀ s ∈ T, ν (finSumFinEquiv (Sum.inr s.val)) = 0) ∧ cylMExp i₀ T ν = m₀) := by
        rw [hLdef, Finset.filter_filter]
      rw [hfibeq]
      exact cylGroup_mem _ _ _ _ hgPhi _
    have hg_eq : g = (∑ ν ∈ g.support.filter (fun ν : Fin (d + d) →₀ ℕ =>
          ∃ s ∈ T, ν (finSumFinEquiv (Sum.inr s.val)) ≠ 0),
          MvPolynomial.monomial ν (g.coeff ν)) +
        (∑ ν ∈ g.support.filter (fun ν : Fin (d + d) →₀ ℕ =>
          ∀ s ∈ T, ν (finSumFinEquiv (Sum.inr s.val)) = 0),
          MvPolynomial.monomial ν (g.coeff ν)) := hsplit.symm
    rw [hg_eq]
    exact Ideal.add_mem _ hdead hlive
  ·
    unfold cylIdeal
    rw [Ideal.span_le]
    intro g hg
    show (cylPhi i₀ X T).toRingHom g = 0
    rw [Set.mem_union] at hg
    cases hg with
    | inl h =>
      rw [Set.mem_union] at h
      cases h with
      | inl h =>
        obtain ⟨f, hf, rfl⟩ := h
        have e0 : Ideal.Quotient.mk (X.ideal : Ideal (Poly d)) f = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr hf
        have e1 : (cylPhi i₀ X T).toRingHom (commonSourcePolynomial f)
            = MvPolynomial.C (Ideal.Quotient.mk _ f) := cylPhi_src _ _ _ _
        rw [e1, e0, map_zero]
      | inr h =>
        have hgg : g = (MvPolynomial.X (finSumFinEquiv (Sum.inr i₀)) - 1 : Poly (d + d)) :=
          Set.mem_singleton_iff.mp h
        rw [hgg]
        have e1 : (cylPhi i₀ X T).toRingHom
            (MvPolynomial.X (finSumFinEquiv (Sum.inr i₀))) = 1 := by
          show cylPhi i₀ X T _ = 1
          unfold cylPhi
          rw [MvPolynomial.aeval_X]
          exact cylPhiVal_inr_eq _ _ _
        rw [map_sub, e1, map_one, sub_self]
    | inr h =>
      obtain ⟨s, hs, rfl⟩ := h
      have hs' : s ∈ T := Finset.mem_coe.mp hs
      have e0 : (cylPhi i₀ X T).toRingHom
          (MvPolynomial.X (finSumFinEquiv (Sum.inr s.val))) = 0 := by
        show cylPhi i₀ X T _ = 0
        unfold cylPhi
        rw [MvPolynomial.aeval_X]
        exact cylPhiVal_inr_mem _ _ _ _ hs'
      exact e0
theorem cylIdeal_prime (i₀ : Fin d) (X : AffineVariety d) (hX : X.IsIrreducible)
    (T : Finset (CylFree d i₀)) : (cylIdeal i₀ X T).IsPrime := by
  haveI : IsDomain (Poly d ⧸ X.ideal) :=
    (Ideal.Quotient.isDomain_iff_prime _).mpr hX
  have hker : RingHom.ker (cylPhi i₀ X T).toRingHom = cylIdeal i₀ X T :=
    cylKer_eq _ _ _
  rw [← hker]
  exact RingHom.ker_isPrime _
theorem card_CylFree (i₀ : Fin d) : Fintype.card (CylFree d i₀) = d - 1 := by
  classical
  have h1 : (Finset.univ.erase i₀).card = d - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin]
  have e : CylFree d i₀ ≃ ↥(Finset.univ.erase i₀ : Finset (Fin d)) := by
    refine ⟨fun j => ⟨j.val, ?_⟩, fun j => ⟨j.val, ?_⟩, fun j => ?_, fun j => ?_⟩
    · rw [Finset.mem_erase]
      exact ⟨j.property, Finset.mem_univ _⟩
    · have hj := j.property
      rw [Finset.mem_erase] at hj
      exact hj.1
    · apply Subtype.ext
      rfl
    · apply Subtype.ext
      rfl
  rw [Fintype.card_congr e, Fintype.card_coe]
  exact h1
theorem card_CylFreeRem (i₀ : Fin d) (T : Finset (CylFree d i₀)) :
    Fintype.card (CylFreeRem d i₀ T) = (d - 1) - T.card := by
  classical
  have e : CylFreeRem d i₀ T ≃ ↥(Finset.univ \ T : Finset (CylFree d i₀)) := by
    refine ⟨fun s => ⟨s.val, ?_⟩, fun s => ⟨s.val, ?_⟩, fun s => ?_, fun s => ?_⟩
    · rw [Finset.mem_sdiff]
      exact ⟨Finset.mem_univ _, s.property⟩
    · have hs := s.property
      rw [Finset.mem_sdiff] at hs
      exact hs.2
    · apply Subtype.ext
      rfl
    · apply Subtype.ext
      rfl
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_sdiff,
    Finset.inter_univ, Finset.card_univ, card_CylFree]
theorem cylVar_dimension (i₀ : Fin d) (X : AffineVariety d) (hX : X.IsIrreducible)
    (T : Finset (CylFree d i₀)) :
    (cylVar i₀ X T).dimension = X.dimension + Fintype.card (CylFreeRem d i₀ T) := by
  haveI : X.ideal.IsPrime := hX
  haveI : IsDomain (Poly d ⧸ X.ideal) :=
    (Ideal.Quotient.isDomain_iff_prime _).mpr hX
  have hprime := cylIdeal_prime i₀ X hX T
  have hker := cylKer_eq i₀ X T
  have hrad : (cylVar i₀ X T).ideal = cylIdeal i₀ X T := by
    have h1 : (cylVar i₀ X T).ideal = (cylIdeal i₀ X T).radical := rfl
    rw [h1]
    exact hprime.isRadical.radical
  have hE : (Poly (d + d) ⧸ RingHom.ker (cylPhi i₀ X T).toRingHom) ≃ₐ[ℂ]
      MvPolynomial (CylFreeRem d i₀ T) (Poly d ⧸ X.ideal) :=
    Ideal.quotientKerAlgEquivOfSurjective (cylPhi_surjective _ _ _)
  haveI hF1 := (faithfulSMul_iff_algebraMap_injective ℂ (Poly d ⧸ X.ideal)).mpr
    (algebraMap ℂ (Poly d ⧸ X.ideal)).injective
  haveI hF2 : FaithfulSMul (Poly d ⧸ X.ideal)
      (MvPolynomial (CylFreeRem d i₀ T) (Poly d ⧸ X.ideal)) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (by
      rw [MvPolynomial.algebraMap_eq]
      exact MvPolynomial.C_injective _ _)
  have htower := trdeg_add_eq ℂ (Poly d ⧸ X.ideal)
    (A := MvPolynomial (CylFreeRem d i₀ T) (Poly d ⧸ X.ideal))
  have htop : Algebra.trdeg (Poly d ⧸ X.ideal)
      (MvPolynomial (CylFreeRem d i₀ T) (Poly d ⧸ X.ideal))
      = Fintype.card (CylFreeRem d i₀ T) := by
    have h := MvPolynomial.trdeg_of_isDomain (S := Poly d ⧸ X.ideal)
      (ι := CylFreeRem d i₀ T)
    simpa [Cardinal.mk_fintype] using h
  have hdimX : (OAI.QuarticPowerFree.affineDimension X.ideal : Cardinal) =
      Algebra.trdeg ℂ (Poly d ⧸ X.ideal) :=
    GenericFiber.affineDimension_eq_trdeg _
  have hdimC : (OAI.QuarticPowerFree.affineDimension (cylIdeal i₀ X T) : Cardinal) =
      Algebra.trdeg ℂ (Poly d ⧸ X.ideal) + Fintype.card (CylFreeRem d i₀ T) := by
    have e1 : (OAI.QuarticPowerFree.affineDimension (cylIdeal i₀ X T) : Cardinal)
        = Algebra.trdeg ℂ (Poly (d + d) ⧸ cylIdeal i₀ X T) :=
      GenericFiber.affineDimension_eq_trdeg _
    rw [e1, ← hker]
    have htr : Algebra.trdeg ℂ (Poly (d + d) ⧸ RingHom.ker (cylPhi i₀ X T).toRingHom)
        = Algebra.trdeg ℂ (MvPolynomial (CylFreeRem d i₀ T) (Poly d ⧸ X.ideal)) := by
      with_unfolding_all exact hE.trdeg_eq
    rw [htr, ← htower, htop]
  have hfin : OAI.QuarticPowerFree.affineDimension (cylIdeal i₀ X T)
      = OAI.QuarticPowerFree.affineDimension X.ideal +
        Fintype.card (CylFreeRem d i₀ T) := by
    have hC : ((OAI.QuarticPowerFree.affineDimension (cylIdeal i₀ X T)) : Cardinal)
        = ((OAI.QuarticPowerFree.affineDimension X.ideal) : Cardinal) +
          ((Fintype.card (CylFreeRem d i₀ T)) : Cardinal) := by
      rw [hdimC, hdimX]
    exact_mod_cast hC
  have eDim : (cylVar i₀ X T).dimension
      = OAI.QuarticPowerFree.affineDimension (cylIdeal i₀ X T) := by
    show OAI.QuarticPowerFree.affineDimension (cylVar i₀ X T).ideal = _
    rw [hrad]
  have eX : X.dimension = OAI.QuarticPowerFree.affineDimension X.ideal := rfl
  rw [eDim, eX]
  exact hfin
end
end DistinctDistances.SparseCones
namespace DistinctDistances.SparseCones
open scoped BigOperators Classical
noncomputable section
variable {d : ℕ}
def cylSubstVal (i₀ : Fin d) (k : Fin (d + d)) : Poly d :=
  Sum.elim (fun j => MvPolynomial.X j)
    (fun j => MvPolynomial.C (if j = i₀ then 1 else 0)) (finSumFinEquiv.symm k)
def cylSubst (i₀ : Fin d) : Poly (d + d) →ₐ[ℂ] Poly d :=
  MvPolynomial.aeval (cylSubstVal i₀)
theorem cylSubst_inl (i₀ : Fin d) (j : Fin d) :
    cylSubst i₀ (MvPolynomial.X (finSumFinEquiv (Sum.inl j))) =
      MvPolynomial.X j := by
  unfold cylSubst cylSubstVal
  rw [MvPolynomial.aeval_X, Equiv.symm_apply_apply, Sum.elim_inl]
theorem cylSubst_inr (i₀ : Fin d) (j : Fin d) :
    cylSubst i₀ (MvPolynomial.X (finSumFinEquiv (Sum.inr j))) =
      MvPolynomial.C (if j = i₀ then 1 else 0) := by
  unfold cylSubst cylSubstVal
  rw [MvPolynomial.aeval_X, Equiv.symm_apply_apply, Sum.elim_inr]
theorem rename_src_add (p q : Poly d) :
    commonSourcePolynomial (p + q) =
      commonSourcePolynomial p + commonSourcePolynomial q := by
  simp only [commonSourcePolynomial, MvPolynomial.rename_eq_aeval, map_add]
theorem cylSubst_rename (i₀ : Fin d) (f : Poly d) :
    cylSubst i₀ (commonSourcePolynomial f) = f := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    show cylSubst i₀ (commonSourcePolynomial (MvPolynomial.C a)) = _
    unfold commonSourcePolynomial
    rw [MvPolynomial.rename_C]
    show cylSubst i₀ (MvPolynomial.C a) = _
    unfold cylSubst
    rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
  | add p q hp hq =>
    rw [rename_src_add, map_add, hp, hq]
  | mul_X p n hp =>
    rw [rename_src_mul, map_mul, hp]
    congr 1
    unfold commonSourcePolynomial
    rw [MvPolynomial.rename_X]
    exact cylSubst_inl _ _
abbrev inlMap (d : ℕ) : Fin d → Fin (d + d) := fun k => finSumFinEquiv (Sum.inl k)
theorem aeval_rename_eq (x : Poly d) :
    (MvPolynomial.aeval (fun k => MvPolynomial.X (inlMap d k)) x : Poly (d + d))
    = MvPolynomial.rename (inlMap d) x := by
  simp only [MvPolynomial.rename_eq_aeval]
  rfl
def cylBackQ (i₀ : Fin d) (X : AffineVariety d) :
    (Poly d ⧸ X.ideal) →ₐ[ℂ] (Poly (d + d) ⧸ (cylVar i₀ X Finset.univ).ideal) :=
  have hle : X.ideal ≤ Ideal.comap
      (MvPolynomial.aeval (fun k => MvPolynomial.X (inlMap d k)) :
        Poly d →ₐ[ℂ] Poly (d + d))
      (cylVar i₀ X Finset.univ).ideal := by
    intro x hx
    have e := aeval_rename_eq x
    have hmem : MvPolynomial.aeval (fun k => MvPolynomial.X (inlMap d k)) x ∈
        cylIdeal i₀ X Finset.univ := by
      rw [e]
      have himg : MvPolynomial.rename (inlMap d) x ∈
          MvPolynomial.rename (inlMap d) '' (X.ideal : Set (Poly d)) :=
        ⟨x, hx, rfl⟩
      unfold cylIdeal
      exact Ideal.subset_span (Or.inl (Or.inl himg))
    have hle2 : cylIdeal i₀ X Finset.univ ≤ (cylVar i₀ X Finset.univ).ideal := by
      unfold cylVar
      exact Ideal.le_radical
    exact hle2 hmem
  Ideal.quotientMapₐ _ _ hle
theorem cylSubst_totalDegree_le (i₀ : Fin d) (g : Poly (d + d)) :
    (cylSubst i₀ g).totalDegree ≤ g.totalDegree := by
  classical
  have hdeg1 : ∀ k : Fin (d + d), (cylSubstVal i₀ k).totalDegree ≤ 1 := by
    intro k
    obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective k
    cases y with
    | inl j =>
      unfold cylSubstVal
      rw [Equiv.symm_apply_apply, Sum.elim_inl]
      exact (MvPolynomial.totalDegree_X _).le
    | inr j =>
      unfold cylSubstVal
      rw [Equiv.symm_apply_apply, Sum.elim_inr, MvPolynomial.totalDegree_C]
      exact zero_le_one
  have hmono : ∀ ν ∈ g.support, ∀ c : ℂ,
      (cylSubst i₀ (MvPolynomial.monomial ν c)).totalDegree ≤
        (MvPolynomial.monomial ν c).totalDegree := by
    intro ν _ c
    by_cases hc : c = 0
    · simp [hc]
    · unfold cylSubst
      rw [MvPolynomial.aeval_monomial]
      have hdeg : (algebraMap ℂ (Poly d) c *
          ν.prod (fun i k => cylSubstVal i₀ i ^ k)).totalDegree ≤
          ν.sum (fun _ e => e) := by
        have e0 : (algebraMap ℂ (Poly d) c).totalDegree = 0 := by
          rw [MvPolynomial.algebraMap_eq]
          exact MvPolynomial.totalDegree_C _
        have eP : (ν.prod (fun i k => cylSubstVal i₀ i ^ k)).totalDegree ≤
            ν.sum (fun _ e => e) := by
          have eP1 : ν.prod (fun i k => cylSubstVal i₀ i ^ k)
              = ∏ i ∈ ν.support, cylSubstVal i₀ i ^ (ν i) := rfl
          rw [eP1]
          refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
          have hle : ∀ i ∈ ν.support,
              (cylSubstVal i₀ i ^ (ν i)).totalDegree ≤ ν i := by
            intro i _
            calc (cylSubstVal i₀ i ^ (ν i)).totalDegree
                ≤ (ν i) * (cylSubstVal i₀ i).totalDegree :=
                  MvPolynomial.totalDegree_pow _ _
              _ ≤ (ν i) * 1 :=
                  mul_le_mul_of_nonneg_left (hdeg1 i) (Nat.zero_le _)
              _ = ν i := mul_one _
          calc ∑ i ∈ ν.support, (cylSubstVal i₀ i ^ (ν i)).totalDegree
              ≤ ∑ i ∈ ν.support, ν i := Finset.sum_le_sum hle
            _ = ν.sum (fun _ e => e) := rfl
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [e0, zero_add]
        exact eP
      have hmono_eq : (MvPolynomial.monomial ν c).totalDegree
          = ν.sum (fun _ e => e) :=
        MvPolynomial.totalDegree_monomial _ hc
      rw [hmono_eq]
      exact hdeg
  have hfin : (cylSubst i₀ g).totalDegree ≤ g.totalDegree := by
    conv_lhs => rw [MvPolynomial.as_sum g]
    rw [map_sum]
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
    apply Finset.sup_le
    intro ν hν
    refine (hmono ν hν _).trans ?_
    refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
    exact MvPolynomial.le_totalDegree hν
  exact hfin
theorem cylPhi_univ_eq (i₀ : Fin d) (X : AffineVariety d) (g : Poly (d + d)) :
    cylPhi i₀ X Finset.univ g =
      MvPolynomial.C (Ideal.Quotient.mk _ (cylSubst i₀ g)) := by
  induction g using MvPolynomial.induction_on with
  | C a =>
    show cylPhi i₀ X Finset.univ (MvPolynomial.C a) = _
    unfold cylPhi
    rw [MvPolynomial.aeval_C]
    have eS : cylSubst i₀ (MvPolynomial.C a) = MvPolynomial.C a := by
      unfold cylSubst
      rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    rw [eS, mk_C_eq, target_scalar_eq]
  | add p q hp hq =>
    simp only [map_add, hp, hq]
  | mul_X p n hp =>
    have eX : cylPhi i₀ X Finset.univ (MvPolynomial.X n)
        = MvPolynomial.C (Ideal.Quotient.mk _ (cylSubst i₀ (MvPolynomial.X n))) := by
      obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective n
      cases y with
      | inl j =>
        show cylPhi i₀ X Finset.univ (MvPolynomial.X (finSumFinEquiv (Sum.inl j))) = _
        unfold cylPhi
        rw [MvPolynomial.aeval_X]
        rw [cylPhiVal_inl]
        have eS : cylSubst i₀ (MvPolynomial.X (finSumFinEquiv (Sum.inl j))) =
            MvPolynomial.X j := cylSubst_inl _ _
        rw [eS]
      | inr j =>
        show cylPhi i₀ X Finset.univ (MvPolynomial.X (finSumFinEquiv (Sum.inr j))) =
          MvPolynomial.C (Ideal.Quotient.mk _ (cylSubst i₀ (MvPolynomial.X (finSumFinEquiv (Sum.inr j)))))
        unfold cylPhi
        rw [MvPolynomial.aeval_X]
        by_cases heq : j = i₀
        · rw [heq]
          rw [cylPhiVal_inr_eq]
          have eS : cylSubst i₀ (MvPolynomial.X (finSumFinEquiv (Sum.inr i₀))) =
              MvPolynomial.C 1 := by
            rw [cylSubst_inr]
            simp
          rw [eS]
          simp [mk_C_eq]
        · have ePhi : cylPhiVal i₀ X Finset.univ (finSumFinEquiv (Sum.inr j)) = 0 := by
            have hmem : (⟨j, heq⟩ : CylFree d i₀) ∈ (Finset.univ : Finset (CylFree d i₀)) :=
              Finset.mem_univ _
            unfold cylPhiVal
            rw [Equiv.symm_apply_apply, Sum.elim_inr]
            simp [heq, hmem]
          rw [ePhi]
          have eS : cylSubst i₀ (MvPolynomial.X (finSumFinEquiv (Sum.inr j))) =
              MvPolynomial.C 0 := by
            rw [cylSubst_inr]
            simp [heq]
          rw [eS]
          simp [mk_C_eq]
    simp only [map_mul, hp, eX]
theorem cylBackQ_mk (i₀ : Fin d) (X : AffineVariety d) (f : Poly d) :
    cylBackQ i₀ X (Ideal.Quotient.mkₐ ℂ X.ideal f) =
      Ideal.Quotient.mkₐ ℂ (cylVar i₀ X Finset.univ).ideal
        (MvPolynomial.aeval (fun k => MvPolynomial.X (inlMap d k)) f) := by
  rfl
def cylBack (i₀ : Fin d) (X : AffineVariety d) (D : ℕ) :
    X.restrictionSpace D →ₗ[ℂ] (cylVar i₀ X Finset.univ).restrictionSpace D where
  toFun x := ⟨cylBackQ i₀ X x.val, by
    obtain ⟨f, hf, heq⟩ := x.property
    have e1 : cylBackQ i₀ X x.val
        = Ideal.Quotient.mkₐ ℂ (cylVar i₀ X Finset.univ).ideal
          (MvPolynomial.aeval (fun k => MvPolynomial.X (inlMap d k)) f) := by
      rw [← heq]
      exact cylBackQ_mk _ _ _
    rw [e1]
    rw [aeval_rename_eq]
    refine ⟨MvPolynomial.rename (inlMap d) f, ?_, rfl⟩
    simp only [SetLike.mem_coe, OAI.QuarticPowerFree.mem_totalSpace] at hf ⊢
    exact (MvPolynomial.totalDegree_rename_le _ _).trans hf⟩
  map_add' := by
    intro x y
    apply Subtype.ext
    show cylBackQ i₀ X (x.val + y.val) = _
    rw [map_add]
    rfl
  map_smul' := by
    intro c x
    apply Subtype.ext
    show cylBackQ i₀ X (c • x.val) = _
    rw [map_smul]
    rfl
theorem cylVar_ideal_eq (i₀ : Fin d) (X : AffineVariety d) (hX : X.IsIrreducible)
    (T : Finset (CylFree d i₀)) :
    (cylVar i₀ X T).ideal = cylIdeal i₀ X T := by
  have hprime := cylIdeal_prime i₀ X hX T
  have h1 : (cylVar i₀ X T).ideal = (cylIdeal i₀ X T).radical := rfl
  rw [h1]
  exact hprime.isRadical.radical
def cylFwdQ (i₀ : Fin d) (X : AffineVariety d) :
    (Poly (d + d) ⧸ (cylVar i₀ X Finset.univ).ideal) →ₐ[ℂ] (Poly d ⧸ X.ideal) := by
  have hgen : cylIdeal i₀ X Finset.univ ≤ Ideal.comap (cylSubst i₀) X.ideal := by
    unfold cylIdeal
    rw [Ideal.span_le]
    intro g hg
    rw [Set.mem_union] at hg
    cases hg with
    | inl h =>
      rw [Set.mem_union] at h
      cases h with
      | inl h =>
        obtain ⟨f, hf, rfl⟩ := h
        show cylSubst i₀ (commonSourcePolynomial f) ∈ X.ideal
        rw [cylSubst_rename]
        exact hf
      | inr h =>
        have hgg : g = MvPolynomial.X (finSumFinEquiv (Sum.inr i₀)) - 1 :=
          Set.mem_singleton_iff.mp h
        rw [hgg]
        show cylSubst i₀ _ ∈ X.ideal
        have e1 : cylSubst i₀ (MvPolynomial.X (finSumFinEquiv (Sum.inr i₀)))
            = 1 := by
          rw [cylSubst_inr, if_pos rfl]
          exact map_one _
        rw [map_sub, e1, map_one, sub_self]
        exact Ideal.zero_mem _
    | inr h =>
      obtain ⟨s, hs, rfl⟩ := h
      show cylSubst i₀ _ ∈ X.ideal
      have e0 : cylSubst i₀ (MvPolynomial.X (finSumFinEquiv (Sum.inr s.val)))
          = 0 := by
        rw [cylSubst_inr, if_neg s.property]
        exact map_zero _
      rw [e0]
      exact Ideal.zero_mem _
  have hle : (cylVar i₀ X Finset.univ).ideal ≤ Ideal.comap (cylSubst i₀) X.ideal := by
    intro g hg
    have hrad : g ∈ (cylIdeal i₀ X Finset.univ).radical := by
      have e : (cylVar i₀ X Finset.univ).ideal
          = (cylIdeal i₀ X Finset.univ).radical := rfl
      rw [e] at hg
      exact hg
    obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hrad
    have hmem : (cylSubst i₀ g) ^ n ∈ X.ideal := by
      have h2 : cylSubst i₀ (g ^ n) ∈ X.ideal := hgen hn
      rwa [map_pow] at h2
    have hmemr : cylSubst i₀ g ∈ X.ideal.radical :=
      Ideal.mem_radical_iff.mpr ⟨n, hmem⟩
    rwa [X.isRadical.radical] at hmemr
  exact Ideal.quotientMapₐ _ _ hle
theorem cylFwdQ_mk (i₀ : Fin d) (X : AffineVariety d) (g : Poly (d + d)) :
    cylFwdQ i₀ X (Ideal.Quotient.mkₐ ℂ (cylVar i₀ X Finset.univ).ideal g) =
      Ideal.Quotient.mkₐ ℂ X.ideal (cylSubst i₀ g) := by
  rfl
def cylFwd (i₀ : Fin d) (X : AffineVariety d) (D : ℕ) :
    (cylVar i₀ X Finset.univ).restrictionSpace D →ₗ[ℂ] X.restrictionSpace D where
  toFun y := ⟨cylFwdQ i₀ X y.val, by
    obtain ⟨g, hg, heq⟩ := y.property
    have e1 : cylFwdQ i₀ X y.val
        = Ideal.Quotient.mkₐ ℂ X.ideal (cylSubst i₀ g) := by
      rw [← heq]
      exact cylFwdQ_mk _ _ _
    rw [e1]
    refine ⟨cylSubst i₀ g, ?_, rfl⟩
    simp only [SetLike.mem_coe, OAI.QuarticPowerFree.mem_totalSpace] at hg ⊢
    exact (cylSubst_totalDegree_le _ _).trans hg⟩
  map_add' := by
    intro x y
    apply Subtype.ext
    show cylFwdQ i₀ X (x.val + y.val) = _
    rw [map_add]
    rfl
  map_smul' := by
    intro c x
    apply Subtype.ext
    show cylFwdQ i₀ X (c • x.val) = _
    rw [map_smul]
    rfl
theorem cylFwdBack_id (i₀ : Fin d) (X : AffineVariety d) (D : ℕ)
    (x : X.restrictionSpace D) :
    cylFwd i₀ X D (cylBack i₀ X D x) = x := by
  obtain ⟨f, hf, heq⟩ := x.property
  apply Subtype.ext
  show cylFwdQ i₀ X (cylBackQ i₀ X x.val) = x.val
  have eB : cylBackQ i₀ X x.val = Ideal.Quotient.mkₐ ℂ
      (cylVar i₀ X Finset.univ).ideal
      (MvPolynomial.aeval (fun k => MvPolynomial.X (inlMap d k)) f) := by
    rw [← heq]
    exact cylBackQ_mk _ _ _
  rw [eB, cylFwdQ_mk, aeval_rename_eq]
  show (Ideal.Quotient.mkₐ ℂ X.ideal) (cylSubst i₀ (commonSourcePolynomial f)) = _
  rw [cylSubst_rename]
  exact heq
theorem mkA_eq_of_sub_mem {m : ℕ} (I : Ideal (Poly m)) (a b : Poly m)
    (h : a - b ∈ I) :
    Ideal.Quotient.mkₐ ℂ I a = Ideal.Quotient.mkₐ ℂ I b := by
  have h0 : Ideal.Quotient.mk I (a - b) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr h
  have e : Ideal.Quotient.mkₐ ℂ I a - Ideal.Quotient.mkₐ ℂ I b = 0 := by
    rw [← map_sub]
    exact h0
  exact sub_eq_zero.mp e
theorem cylBackFwd_id (i₀ : Fin d) (X : AffineVariety d) (D : ℕ)
    (y : (cylVar i₀ X Finset.univ).restrictionSpace D) :
    cylBack i₀ X D (cylFwd i₀ X D y) = y := by
  obtain ⟨g, hg, heq⟩ := y.property
  apply Subtype.ext
  show cylBackQ i₀ X (cylFwdQ i₀ X y.val) = y.val
  have eF : cylFwdQ i₀ X y.val
      = Ideal.Quotient.mkₐ ℂ X.ideal (cylSubst i₀ g) := by
    rw [← heq]
    exact cylFwdQ_mk _ _ _
  rw [eF, cylBackQ_mk]
  have hdiff : MvPolynomial.aeval (fun k => MvPolynomial.X (inlMap d k))
      (cylSubst i₀ g) - g ∈ (cylVar i₀ X Finset.univ).ideal := by
    have hle2 : cylIdeal i₀ X Finset.univ ≤ (cylVar i₀ X Finset.univ).ideal := by
      unfold cylVar
      exact Ideal.le_radical
    apply hle2
    have hker : RingHom.ker (cylPhi i₀ X Finset.univ).toRingHom
        = cylIdeal i₀ X Finset.univ := cylKer_eq _ _ _
    have hmem : MvPolynomial.aeval (fun k => MvPolynomial.X (inlMap d k))
        (cylSubst i₀ g) - g ∈ RingHom.ker (cylPhi i₀ X Finset.univ).toRingHom := by
      rw [RingHom.mem_ker, map_sub]
      have e1 : (cylPhi i₀ X Finset.univ).toRingHom
          (MvPolynomial.aeval (fun k => MvPolynomial.X (inlMap d k)) (cylSubst i₀ g))
          = MvPolynomial.C (Ideal.Quotient.mk _ (cylSubst i₀ g)) := by
        rw [aeval_rename_eq]
        exact cylPhi_src _ _ _ _
      rw [e1]
      have e2 : (cylPhi i₀ X Finset.univ).toRingHom g
          = MvPolynomial.C (Ideal.Quotient.mk _ (cylSubst i₀ g)) :=
        cylPhi_univ_eq _ _ _
      rw [e2, sub_self]
    rwa [hker] at hmem
  have hmk := mkA_eq_of_sub_mem _ _ _ hdiff
  rw [hmk]
  exact heq
theorem cylBase_hilbert_eq (i₀ : Fin d) (X : AffineVariety d) (D : ℕ) :
    X.hilbert D = (cylVar i₀ X Finset.univ).hilbert D := by
  have hBack_inj : Function.Injective ⇑(cylBack i₀ X D) :=
    Function.LeftInverse.injective (fun x => cylFwdBack_id i₀ X D x)
  have hFwd_inj : Function.Injective ⇑(cylFwd i₀ X D) :=
    Function.LeftInverse.injective (fun y => cylBackFwd_id i₀ X D y)
  have h1 := LinearMap.finrank_le_finrank_of_injective hBack_inj
  have h2 := LinearMap.finrank_le_finrank_of_injective hFwd_inj
  show Module.finrank ℂ ↥(X.restrictionSpace D) =
    Module.finrank ℂ ↥((cylVar i₀ X Finset.univ).restrictionSpace D)
  exact le_antisymm h1 h2
theorem cylBase_degree (i₀ : Fin d) (X : AffineVariety d) (hX : X.IsIrreducible) :
    OAI.QuarticPowerFree.affineDegree (cylIdeal i₀ X Finset.univ) =
      OAI.QuarticPowerFree.affineDegree X.ideal := by
  have hrad := cylVar_ideal_eq i₀ X hX Finset.univ
  have hP : (cylVar i₀ X Finset.univ).hilbertPolynomial = X.hilbertPolynomial := by
    apply OAI.QuarticPowerFree.polynomial_eq_of_eventually_nat_eval_eq
    filter_upwards [X.hilbert_eventually,
      (cylVar i₀ X Finset.univ).hilbert_eventually] with D hXD hCD
    rw [← hXD, ← hCD]
    exact_mod_cast (cylBase_hilbert_eq i₀ X D).symm
  rw [← hrad]
  show (cylVar i₀ X Finset.univ).degree = X.degree
  have hdim : (cylVar i₀ X Finset.univ).dimension = X.dimension := by
    show (cylVar i₀ X Finset.univ).hilbertPolynomial.natDegree
      = X.hilbertPolynomial.natDegree
    rw [hP]
  have hdeg_eq : ∀ {m : ℕ} (V : AffineVariety m), V.degree =
      ((V.dimension.factorial : ℕ) : ℚ) * V.hilbertPolynomial.coeff V.dimension :=
    fun _ => rfl
  rw [hdeg_eq, hdeg_eq, hP, hdim]
theorem cylCut_le (i₀ : Fin d) (X : AffineVariety d) (T : Finset (CylFree d i₀))
    (s : CylFree d i₀) :
    cylIdeal i₀ X T ⊔ Ideal.span {MvPolynomial.X (finSumFinEquiv (Sum.inr s.val))} ≤
      cylIdeal i₀ X (insert s T) := by
  unfold cylIdeal
  refine sup_le ?_ ?_
  · rw [Ideal.span_le]
    intro g hg
    rw [Set.mem_union] at hg
    cases hg with
    | inl h =>
      rw [Set.mem_union] at h
      cases h with
      | inl h => exact Ideal.subset_span (Or.inl (Or.inl h))
      | inr h => exact Ideal.subset_span (Or.inl (Or.inr h))
    | inr h =>
      obtain ⟨t, ht, rfl⟩ := h
      exact Ideal.subset_span (Or.inr ⟨t,
        Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp ht)), rfl⟩)
  · rw [Ideal.span_le]
    intro g hg
    have hgg : g = MvPolynomial.X (finSumFinEquiv (Sum.inr s.val)) :=
      Set.mem_singleton_iff.mp hg
    rw [hgg]
    exact Ideal.subset_span (Or.inr ⟨s,
      Finset.mem_coe.mpr (Finset.mem_insert_self s T), rfl⟩)
theorem cylCut_mem_ne (i₀ : Fin d) (X : AffineVariety d) (hX : X.IsIrreducible)
    (T : Finset (CylFree d i₀)) (s : CylFree d i₀) (hs : s ∉ T) :
    MvPolynomial.X (finSumFinEquiv (Sum.inr s.val)) ∉ (cylVar i₀ X T).ideal := by
  haveI : IsDomain (Poly d ⧸ X.ideal) :=
    (Ideal.Quotient.isDomain_iff_prime _).mpr hX
  rw [cylVar_ideal_eq i₀ X hX T]
  intro hcon
  have hker := cylKer_eq i₀ X T
  have hPhi : cylPhi i₀ X T (MvPolynomial.X (finSumFinEquiv (Sum.inr s.val)))
      = MvPolynomial.X ⟨s, hs⟩ := by
    unfold cylPhi
    rw [MvPolynomial.aeval_X]
    exact cylPhiVal_inr_free i₀ X T s hs
  have h0 : cylPhi i₀ X T (MvPolynomial.X (finSumFinEquiv (Sum.inr s.val))) = 0 := by
    have hmem : MvPolynomial.X (finSumFinEquiv (Sum.inr s.val)) ∈
        RingHom.ker (cylPhi i₀ X T).toRingHom := by
      rw [hker]
      exact hcon
    exact RingHom.mem_ker.mp hmem
  rw [hPhi] at h0
  exact MvPolynomial.X_ne_zero _ h0
theorem cylRem_card_insert (i₀ : Fin d) (T : Finset (CylFree d i₀))
    (s : CylFree d i₀) (hs : s ∉ T) :
    Fintype.card (CylFreeRem d i₀ (insert s T)) + 1
      = Fintype.card (CylFreeRem d i₀ T) := by
  have hle : T.card + 1 ≤ d - 1 := by
    have h1 : (insert s T).card ≤ (Finset.univ : Finset (CylFree d i₀)).card :=
      Finset.card_le_card (Finset.subset_univ _)
    rw [Finset.card_insert_of_notMem hs, Finset.card_univ, card_CylFree] at h1
    exact h1
  rw [card_CylFreeRem, card_CylFreeRem, Finset.card_insert_of_notMem hs]
  omega
theorem cylSection_step_degree_le (i₀ : Fin d) (X : AffineVariety d)
    (hX : X.IsIrreducible) (T : Finset (CylFree d i₀)) (s : CylFree d i₀)
    (hs : s ∉ T) :
    (cylVar i₀ X (insert s T)).degree ≤ (cylVar i₀ X T).degree := by
  classical
  have hPT : (cylVar i₀ X T).ideal = cylIdeal i₀ X T := cylVar_ideal_eq i₀ X hX T
  have hPW : (cylVar i₀ X (insert s T)).ideal = cylIdeal i₀ X (insert s T) :=
    cylVar_ideal_eq i₀ X hX _
  haveI hIprime : (cylIdeal i₀ X T).IsPrime := cylIdeal_prime i₀ X hX T
  haveI hWvprime : (cylVar i₀ X (insert s T)).ideal.IsPrime := hPW ▸
    cylIdeal_prime i₀ X hX (insert s T)
  have hf : MvPolynomial.X (finSumFinEquiv (Sum.inr s.val)) ∉ cylIdeal i₀ X T := by
    have hcon := cylCut_mem_ne i₀ X hX T s hs
    rwa [hPT] at hcon
  have hdimT := cylVar_dimension i₀ X hX T
  have hdimW := cylVar_dimension i₀ X hX (insert s T)
  have hcard := cylRem_card_insert i₀ T s hs
  have hdimEq : (cylVar i₀ X T).dimension
      = (cylVar i₀ X (insert s T)).dimension + 1 := by
    rw [hdimT, hdimW]
    omega
  have hcut_le : cylIdeal i₀ X T ⊔
      Ideal.span {MvPolynomial.X (finSumFinEquiv (Sum.inr s.val))} ≤
      cylIdeal i₀ X (insert s T) := cylCut_le i₀ X T s
  rw [← hPW] at hcut_le
  obtain ⟨Q, hQmin, hQsub⟩ := Ideal.exists_minimalPrimes_le hcut_le
  haveI hQprime : Q.IsPrime := hQmin.isPrime
  have hdT : OAI.QuarticPowerFree.affineDimension (cylIdeal i₀ X T)
      = (cylVar i₀ X (insert s T)).dimension + 1 := by
    rw [← hPT]
    exact hdimEq
  have hQdim : OAI.QuarticPowerFree.affineDimension Q
      = (cylVar i₀ X (insert s T)).dimension :=
    OAI.QuarticPowerFree.proper_cut_component_dimension
      (cylIdeal i₀ X T) Q _ hf hQmin hdT
  have hBez := OAI.QuarticPowerFree.proper_cut_sum_affineDegree_le
    (cylIdeal i₀ X T)
    (MvPolynomial.X (finSumFinEquiv (Sum.inr s.val))) hf hdT
    (fun _ : Unit => Q) (fun _ => hQmin) (fun a b _ => Subsingleton.elim a b)
  have hQle : OAI.QuarticPowerFree.affineDegree Q ≤
      OAI.QuarticPowerFree.affineDegree (cylIdeal i₀ X T) := by
    simpa [MvPolynomial.totalDegree_X] using hBez
  set Z : AffineVariety (d + d) := ⟨Q, hQmin.isPrime.isRadical⟩ with hZdef
  have hdimZ : Z.dimension = (cylVar i₀ X (insert s T)).dimension := hQdim
  have hWZ : (cylVar i₀ X (insert s T)).Subvariety Z := hQsub
  have hhilb : ∀ D, (cylVar i₀ X (insert s T)).hilbert D ≤ Z.hilbert D :=
    fun D => AffineVariety.hilbert_mono _ _ hWZ D
  have hcoeff : (cylVar i₀ X (insert s T)).hilbertPolynomial.coeff
        ((cylVar i₀ X (insert s T)).dimension)
      ≤ Z.hilbertPolynomial.coeff ((cylVar i₀ X (insert s T)).dimension) := by
    refine OAI.QuarticPowerFree.coeff_le_of_eventually_nat_eval_le _ _
      ((cylVar i₀ X (insert s T)).dimension) ?_ ?_ ?_
    · exact le_rfl
    · exact hdimZ.le
    · filter_upwards [(cylVar i₀ X (insert s T)).hilbert_eventually,
        Z.hilbert_eventually] with D hWD hZD
      rw [← hWD, ← hZD]
      exact_mod_cast hhilb D
  have hdegWQ : (cylVar i₀ X (insert s T)).degree ≤ Z.degree := by
    have hdeg_eq : ∀ {m : ℕ} (V : AffineVariety m), V.degree =
        ((V.dimension.factorial : ℕ) : ℚ) * V.hilbertPolynomial.coeff V.dimension :=
      fun _ => rfl
    have hmul := mul_le_mul_of_nonneg_left hcoeff (Nat.cast_nonneg _ :
      (0 : ℚ) ≤ ((((cylVar i₀ X (insert s T)).dimension.factorial : ℕ)) : ℚ))
    rw [hdeg_eq, hdeg_eq, hdimZ]
    exact hmul
  calc (cylVar i₀ X (insert s T)).degree ≤ Z.degree := hdegWQ
    _ = OAI.QuarticPowerFree.affineDegree Q := rfl
    _ ≤ OAI.QuarticPowerFree.affineDegree (cylIdeal i₀ X T) := hQle
    _ = (cylVar i₀ X T).degree := by rw [← hPT]
theorem cylChain_degree_le (i₀ : Fin d) (X : AffineVariety d)
    (hX : X.IsIrreducible) :
    (cylVar i₀ X Finset.univ).degree ≤ (cylVar i₀ X ∅).degree := by
  classical
  have key : ∀ (S : Finset (CylFree d i₀)) (T : Finset (CylFree d i₀)),
      T ⊆ Finset.univ → Finset.univ \ T = S →
      (cylVar i₀ X Finset.univ).degree ≤ (cylVar i₀ X T).degree := by
    intro S
    induction S using Finset.induction with
    | empty =>
      intro T hT hS
      have hTeq : T = Finset.univ := by
        have h1 : Finset.univ ⊆ T := Finset.sdiff_eq_empty_iff_subset.mp hS
        exact Finset.Subset.antisymm hT h1
      rw [hTeq]
    | insert a S ha ih =>
      intro T hT hS
      have haU : a ∈ (Finset.univ : Finset (CylFree d i₀)) :=
        (Finset.mem_sdiff.mp (by rw [hS]; exact Finset.mem_insert_self a S)).1
      have haT : a ∉ T := by
        intro hcon
        have h1 : a ∉ Finset.univ \ T :=
          fun hmem => (Finset.mem_sdiff.mp hmem).2 hcon
        rw [hS] at h1
        exact h1 (Finset.mem_insert_self a S)
      have hT'sub : insert a T ⊆ Finset.univ := Finset.insert_subset haU hT
      have hS' : Finset.univ \ insert a T = S := by
        ext y
        constructor
        · intro hy
          have hyU : y ∈ Finset.univ := (Finset.mem_sdiff.mp hy).1
          have hyT : y ∉ insert a T := (Finset.mem_sdiff.mp hy).2
          have hyT' : y ∈ Finset.univ \ T := Finset.mem_sdiff.mpr ⟨hyU,
            fun h => hyT (Finset.mem_insert_of_mem h)⟩
          rw [hS] at hyT'
          have hyne : y ≠ a := by
            intro heq
            apply hyT
            rw [heq]
            exact Finset.mem_insert_self a T
          obtain heq | hmem := Finset.mem_insert.mp hyT'
          · exact absurd heq hyne
          · exact hmem
        · intro hyS
          have hyU : y ∈ Finset.univ := Finset.mem_univ y
          have hyT : y ∉ T := by
            intro hcon
            have h1 : y ∉ Finset.univ \ T :=
              fun hmem => (Finset.mem_sdiff.mp hmem).2 hcon
            rw [hS] at h1
            exact h1 (Finset.mem_insert_of_mem hyS)
          have hyT' : y ∉ insert a T := by
            intro hmem
            obtain rfl | hmemT := Finset.mem_insert.mp hmem
            · exact ha hyS
            · exact hyT hmemT
          exact Finset.mem_sdiff.mpr ⟨hyU, hyT'⟩
      have hIH := ih (insert a T) hT'sub hS'
      have hstep := cylSection_step_degree_le i₀ X hX T a haT
      exact hIH.trans hstep
  have hS : Finset.univ \ (∅ : Finset (CylFree d i₀)) = Finset.univ :=
    Finset.sdiff_empty
  exact key _ _ (Finset.subset_univ _) hS
end
end SparseCones
end DistinctDistances
end

-- DistinctDistances.TrackE.CommonLabelGroupData
noncomputable section
namespace DistinctDistances.SparseCones
open Filter
open scoped Topology BigOperators Classical
noncomputable section
variable {d : ℕ} {regime : Regime d}
def CommonImageCertificate {F : ConeCoverageSequence regime}
    {T : SelectedProfileSequence F} (M : CommonPoolProfile T) (j : ℕ) (θ ρ : ℝ)
    (i : ℕ) (i₀ : Fin d) (L : ℕ) (Γ Γr : Finset (RPoint d × RPoint d))
    (Z : RPoint d × RPoint d → AffineVariety (d + d)) : Prop :=
  Γr ⊆ Γ ∧
  ((Γ \ Γr).card : ℝ) ≤ (ρ / 2) * ((TrackD.poolPts (T.sources i)).card : ℝ) *
    (TrackD.poolPts (T.targets i)).card ∧
  (∀ pq ∈ Γr, (Z pq).IsIrreducible ∧ (Z pq).dimension = 2 * (d - (j + 1)) ∧
    (Z pq).Subvariety (envelope (commonLabelPoints i₀ Γ) L) ∧
    (fun k => TrackD.labelPt i₀ (TrackD.toC pq.1) (TrackD.toC pq.2)
      (finSumFinEquiv.symm k)) ∈ (Z pq).points) ∧
  ∀ Γ'' ⊆ Γr, commonEqualDimLower M i j * Real.exp (-θ * M.s i) * (Γ''.card : ℝ) ≤
    ((TrackD.poolPts (T.sources i)).card : ℝ) * (TrackD.poolPts (T.targets i)).card *
      ((AffineFamily.degree (Γ''.image Z) : ℚ) : ℝ)
theorem common_label_dense_group_of_certificate {F : ConeCoverageSequence regime}
    {T : SelectedProfileSequence F} (M : CommonPoolProfile T) (j : ℕ) (hj : j + 1 < d)
    (θ ρ : ℝ) (hρ : 0 < ρ) (i : ℕ) (i₀ : Fin d) (L : ℕ)
    (Γ Γr : Finset (RPoint d × RPoint d)) (Z : RPoint d × RPoint d → AffineVariety (d + d))
    (hcert : CommonImageCertificate M j θ ρ i i₀ L Γ Γr Z)
    (hdense : ρ * ((TrackD.poolPts (T.sources i)).card : ℝ) *
      (TrackD.poolPts (T.targets i)).card ≤ Γ.card) :
    ∃ h : ℕ, 2 * (d - (j + 1)) ≤ h ∧ h ≤ 2 * d ∧
      ∃ Γ' : Finset (RPoint d × RPoint d), Γ' ⊆ Γ ∧
        (ρ / (2 * (2 * d + 1 : ℝ))) * ((TrackD.poolPts (T.sources i)).card : ℝ) *
          (TrackD.poolPts (T.targets i)).card ≤ Γ'.card ∧
        commonLabelPoints i₀ Γ' ⊆ (AffineFamily.locus (commonLabelGroup i₀ Γ L h)).points ∧
        (h = 2 * (d - (j + 1)) →
          commonEqualDimLower M i j * Real.exp (-θ * M.s i) * (ρ / (2 * (2 * d + 1 : ℝ))) ≤
            ((AffineFamily.degree (commonLabelGroup i₀ Γ L h) : ℚ) : ℝ)) := by
  classical
  have hk1 : 1 ≤ d - (j + 1) := by omega
  obtain ⟨hsub, hdiff, hZmem, hmass⟩ := hcert
  have hcard_eq : (Γ.card : ℝ) = (Γr.card : ℝ) + ((Γ \ Γr).card : ℝ) := by
    have h := Finset.card_sdiff_add_card_eq_card hsub
    have hc : ((Γ \ Γr).card + Γr.card : ℕ) = Γ.card := h
    have hcast := congrArg (Nat.cast : ℕ → ℝ) hc
    push_cast at hcast
    linarith
  have hΓr_ge : (ρ / 2) * (((TrackD.poolPts (T.sources i)).card : ℝ) *
      (TrackD.poolPts (T.targets i)).card) ≤ (Γr.card : ℝ) := by
    have h1 : ρ * (TrackD.poolPts (T.sources i)).card *
        (TrackD.poolPts (T.targets i)).card ≤ (Γ.card : ℝ) := hdense
    linarith [hcard_eq]
  by_cases hS0 : ((TrackD.poolPts (T.sources i)).card : ℝ) *
      (TrackD.poolPts (T.targets i)).card = 0
  · refine ⟨2 * (d - (j + 1)) + 1, by omega, by omega, ∅, (Finset.empty_subset Γ), ?_, ?_, ?_⟩
    · have h0 : (ρ / (2 * (2 * (d : ℝ) + 1))) *
          (TrackD.poolPts (T.sources i)).card *
          (TrackD.poolPts (T.targets i)).card = 0 := by
        have h00 : (ρ / (2 * (2 * (d : ℝ) + 1))) *
            (((TrackD.poolPts (T.sources i)).card : ℝ) *
              (TrackD.poolPts (T.targets i)).card) = 0 := by
          rw [hS0]; ring
        linarith [h00]
      rw [h0]
      simp
    · intro y hy
      simp [commonLabelPoints] at hy
    · intro heq
      omega
  · have hSpos : 0 < ((TrackD.poolPts (T.sources i)).card : ℝ) *
        (TrackD.poolPts (T.targets i)).card :=
      lt_of_le_of_ne (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Ne.symm hS0)
    have hWex : ∀ pq ∈ Γr, ∃ W : AffineVariety (d + d),
        W ∈ Bridges.envelopeComponents (commonLabelPoints i₀ Γ) L ∧
        (Z pq).Subvariety W ∧ 2 * (d - (j + 1)) ≤ W.dimension ∧ W.dimension ≤ 2 * d ∧
        W.IsIrreducible := by
      intro pq hpq
      obtain ⟨hZirr, hZdim, hZsub, _⟩ := hZmem pq hpq
      haveI : (Z pq).ideal.IsPrime := hZirr
      obtain ⟨Q, hQmin, hQle⟩ :=
        Ideal.exists_minimalPrimes_le
          (show (envelope (commonLabelPoints i₀ Γ) L).ideal ≤ (Z pq).ideal from hZsub)
      let C : (envelope (commonLabelPoints i₀ Γ) L).Component := ⟨Q, hQmin⟩
      have hCmem : C.variety ∈ Bridges.envelopeComponents (commonLabelPoints i₀ Γ) L := by
        unfold Bridges.envelopeComponents
        exact Finset.mem_image_of_mem _ (Finset.mem_univ C)
      have hCsub : (Z pq).Subvariety C.variety := by
        unfold AffineVariety.Subvariety
        have hCideal : C.variety.ideal = Q := rfl
        rw [hCideal]
        exact hQle
      have hCirr : C.variety.IsIrreducible := C.irreducible
      refine ⟨C.variety, hCmem, hCsub, ?_, ?_, hCirr⟩
      · rw [← hZdim]
        exact TrackD.irreducible_dimension_mono _ _ hZirr hCirr hCsub
      · have hle := TrackA.pooling_dimension_le_ambient C.variety hCirr
        omega
    have hWall : ∀ pq : RPoint d × RPoint d, ∃ W : AffineVariety (d + d),
        pq ∈ Γr →
          (W ∈ Bridges.envelopeComponents (commonLabelPoints i₀ Γ) L ∧
          (Z pq).Subvariety W ∧ 2 * (d - (j + 1)) ≤ W.dimension ∧ W.dimension ≤ 2 * d ∧
          W.IsIrreducible) := by
      intro pq
      by_cases h : pq ∈ Γr
      · obtain ⟨W, h1, h2, h3, h4, h5⟩ := hWex pq h
        exact ⟨W, fun _ => ⟨h1, h2, h3, h4, h5⟩⟩
      · exact ⟨Z pq, fun h' => absurd h' h⟩
    choose V hV using hWall
    have hVmem : ∀ pq ∈ Γr, V pq ∈ Bridges.envelopeComponents (commonLabelPoints i₀ Γ) L :=
      fun pq hpq => (hV pq hpq).1
    have hVsub : ∀ pq ∈ Γr, (Z pq).Subvariety (V pq) :=
      fun pq hpq => (hV pq hpq).2.1
    have hVlo : ∀ pq ∈ Γr, 2 * (d - (j + 1)) ≤ (V pq).dimension :=
      fun pq hpq => (hV pq hpq).2.2.1
    have hVhi : ∀ pq ∈ Γr, (V pq).dimension ≤ 2 * d :=
      fun pq hpq => (hV pq hpq).2.2.2.1
    have hVirr : ∀ pq ∈ Γr, (V pq).IsIrreducible :=
      fun pq hpq => (hV pq hpq).2.2.2.2
    have hHs_mem : ∀ pq ∈ Γr, (V pq).dimension ∈ Finset.Icc (2 * (d - (j + 1))) (2 * d) := by
      intro pq hpq
      exact Finset.mem_Icc.mpr ⟨hVlo pq hpq, hVhi pq hpq⟩
    have hHs_nonempty : (Finset.Icc (2 * (d - (j + 1))) (2 * d)).Nonempty :=
      Finset.nonempty_Icc.mpr (by omega)
    have hsum_nat : Γr.card =
        ∑ hh ∈ Finset.Icc (2 * (d - (j + 1))) (2 * d),
          (Γr.filter (fun pq => (V pq).dimension = hh)).card := by
      have hmap : Set.MapsTo (fun pq => (V pq).dimension) (Γr : Set (RPoint d × RPoint d))
          ((Finset.Icc (2 * (d - (j + 1))) (2 * d) : Finset ℕ) : Set ℕ) := by
        intro pq hpq
        exact Finset.mem_coe.mpr (hHs_mem pq (Finset.mem_coe.mp hpq))
      have h := Finset.card_eq_sum_card_fiberwise (s := Γr)
        (t := Finset.Icc (2 * (d - (j + 1))) (2 * d))
        (f := fun pq => (V pq).dimension) hmap
      simpa using h
    obtain ⟨h, hhHs, hmax⟩ := Finset.exists_max_image
      (Finset.Icc (2 * (d - (j + 1))) (2 * d))
      (fun hh => (Γr.filter (fun pq => (V pq).dimension = hh)).card) hHs_nonempty
    have hhIcc : 2 * (d - (j + 1)) ≤ h ∧ h ≤ 2 * d := Finset.mem_Icc.mp hhHs
    have hsum_le : ∑ hh ∈ Finset.Icc (2 * (d - (j + 1))) (2 * d),
          (Γr.filter (fun pq => (V pq).dimension = hh)).card ≤
        (Finset.Icc (2 * (d - (j + 1))) (2 * d)).card *
          (Γr.filter (fun pq => (V pq).dimension = h)).card := by
      calc ∑ hh ∈ Finset.Icc (2 * (d - (j + 1))) (2 * d),
              (Γr.filter (fun pq => (V pq).dimension = hh)).card
          ≤ ∑ _hh ∈ Finset.Icc (2 * (d - (j + 1))) (2 * d),
              (Γr.filter (fun pq => (V pq).dimension = h)).card :=
            Finset.sum_le_sum (fun hh hhh => hmax hh hhh)
        _ = (Finset.Icc (2 * (d - (j + 1))) (2 * d)).card *
              (Γr.filter (fun pq => (V pq).dimension = h)).card := by
            simp [Finset.sum_const]
    have hHs_card_le : (Finset.Icc (2 * (d - (j + 1))) (2 * d)).card ≤ 2 * d + 1 := by
      rw [Nat.card_Icc]
      omega
    have hN_le : (Γr.card : ℝ) ≤
        ((Finset.Icc (2 * (d - (j + 1))) (2 * d)).card : ℝ) *
          ((Γr.filter (fun pq => (V pq).dimension = h)).card : ℝ) := by
      have hn : Γr.card ≤ (Finset.Icc (2 * (d - (j + 1))) (2 * d)).card *
          (Γr.filter (fun pq => (V pq).dimension = h)).card := hsum_nat ▸ hsum_le
      exact_mod_cast hn
    have hdenom_pos : (0 : ℝ) < ((2 * d + 1 : ℕ) : ℝ) := by positivity
    have hΓr_le : (Γr.card : ℝ) ≤
        ((Γr.filter (fun pq => (V pq).dimension = h)).card : ℝ) * ((2 * d + 1 : ℕ) : ℝ) := by
      calc (Γr.card : ℝ)
          ≤ ((Finset.Icc (2 * (d - (j + 1))) (2 * d)).card : ℝ) *
              ((Γr.filter (fun pq => (V pq).dimension = h)).card : ℝ) := hN_le
        _ ≤ ((2 * d + 1 : ℕ) : ℝ) *
              ((Γr.filter (fun pq => (V pq).dimension = h)).card : ℝ) := by
            apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
            exact_mod_cast hHs_card_le
        _ = ((Γr.filter (fun pq => (V pq).dimension = h)).card : ℝ) *
              ((2 * d + 1 : ℕ) : ℝ) := by ring
    have havg : (Γr.card : ℝ) / ((2 * d + 1 : ℕ) : ℝ) ≤
        ((Γr.filter (fun pq => (V pq).dimension = h)).card : ℝ) :=
      (div_le_iff₀ hdenom_pos).mpr hΓr_le
    have hdense' : (ρ / (2 * (2 * (d : ℝ) + 1))) *
          (TrackD.poolPts (T.sources i)).card *
          (TrackD.poolPts (T.targets i)).card ≤
        ((Γr.filter (fun pq => (V pq).dimension = h)).card : ℝ) := by
      have hle : (ρ / 2) * (((TrackD.poolPts (T.sources i)).card : ℝ) *
          (TrackD.poolPts (T.targets i)).card) ≤
          ((Γr.filter (fun pq => (V pq).dimension = h)).card : ℝ) *
            ((2 * d + 1 : ℕ) : ℝ) := hΓr_ge.trans hΓr_le
      have heq : (ρ / (2 * (2 * (d : ℝ) + 1))) *
            (TrackD.poolPts (T.sources i)).card *
            (TrackD.poolPts (T.targets i)).card =
          (((ρ / 2) * (((TrackD.poolPts (T.sources i)).card : ℝ) *
            (TrackD.poolPts (T.targets i)).card))) / ((2 * d + 1 : ℕ) : ℝ) := by
        rw [div_eq_mul_inv, mul_inv]
        push_cast
        ring
      rw [heq]
      rwa [div_le_iff₀ hdenom_pos]
    refine ⟨h, hhIcc.1, hhIcc.2, Γr.filter (fun pq => (V pq).dimension = h),
      (Finset.filter_subset _ _).trans hsub, hdense', ?_, ?_⟩
    · intro y hy
      obtain ⟨pq, hpq_mem, rfl⟩ := hy
      have hpqΓ' : pq ∈ Γr.filter (fun pq => (V pq).dimension = h) :=
        Finset.mem_coe.mp hpq_mem
      have hpqΓr : pq ∈ Γr := (Finset.filter_subset _ _) hpqΓ'
      have hfil : (V pq).dimension = h := (Finset.mem_filter.mp hpqΓ').2
      have hVgroup : V pq ∈ commonLabelGroup i₀ Γ L h :=
        Finset.mem_filter.mpr ⟨hVmem pq hpqΓr, hfil⟩
      obtain ⟨_, _, _, hZpt⟩ := hZmem pq hpqΓr
      have hsub_pts : (Z pq).points ⊆ (V pq).points :=
        (AffineVariety.subvariety_iff_points_subset _ _).mp (hVsub pq hpqΓr)
      have hVpt : (fun kk => TrackD.labelPt i₀ (TrackD.toC pq.1) (TrackD.toC pq.2)
          (finSumFinEquiv.symm kk)) ∈ (V pq).points := hsub_pts hZpt
      rw [AffineFamily.points_locus]
      exact Set.mem_biUnion hVgroup hVpt
    · intro heq
      have hZeqV : ∀ pq ∈ Γr.filter (fun pq => (V pq).dimension = h), Z pq = V pq := by
        intro pq hpq
        have hpqΓr : pq ∈ Γr := (Finset.filter_subset _ _) hpq
        have hfil : (V pq).dimension = h := (Finset.mem_filter.mp hpq).2
        obtain ⟨hZirr, hZdim, _, _⟩ := hZmem pq hpqΓr
        have hVirr := hVirr pq hpqΓr
        have hsubVW := hVsub pq hpqΓr
        have hpos : 0 < (V pq).dimension := by omega
        have hdimEq : (Z pq).dimension = (V pq).dimension := by omega
        exact TrackD.irreducible_subvariety_eq_of_pos_dimension_eq _ _ hZirr hVirr
          hsubVW hpos hdimEq
      have himg_eq : (Γr.filter (fun pq => (V pq).dimension = h)).image Z =
          (Γr.filter (fun pq => (V pq).dimension = h)).image V := by
        apply Finset.image_congr
        intro pq hpq
        exact hZeqV pq (Finset.mem_coe.mp hpq)
      have himg_sub : (Γr.filter (fun pq => (V pq).dimension = h)).image V ⊆
          commonLabelGroup i₀ Γ L h := by
        intro W hW
        obtain ⟨pq, hpq, rfl⟩ := Finset.mem_image.mp hW
        have hpqΓr : pq ∈ Γr := (Finset.mem_filter.mp hpq).1
        have hfil : (V pq).dimension = h := (Finset.mem_filter.mp hpq).2
        exact Finset.mem_filter.mpr ⟨hVmem pq hpqΓr, hfil⟩
      have himg_subZ : (Γr.filter (fun pq => (V pq).dimension = h)).image Z ⊆
          commonLabelGroup i₀ Γ L h := himg_eq ▸ himg_sub
      have hdeg_nn : ∀ W ∈ commonLabelGroup i₀ Γ L h,
          W ∉ (Γr.filter (fun pq => (V pq).dimension = h)).image Z →
          (0 : ℚ) ≤ W.degree := by
        intro W hW _
        have hWmem : W ∈ Bridges.envelopeComponents (commonLabelPoints i₀ Γ) L := by
          unfold commonLabelGroup at hW
          exact (Finset.mem_filter.mp hW).1
        have hWirrW := envelopeComponents_irreducible _ _ W hWmem
        have h1 : (1 : ℚ) ≤ W.degree := AffineVariety.one_le_degree W hWirrW.ne_top
        linarith
      have hdeg_le_Q : AffineFamily.degree
            ((Γr.filter (fun pq => (V pq).dimension = h)).image Z) ≤
          AffineFamily.degree (commonLabelGroup i₀ Γ L h) :=
        Finset.sum_le_sum_of_subset_of_nonneg himg_subZ hdeg_nn
      have hdeg_le : ((AffineFamily.degree
          ((Γr.filter (fun pq => (V pq).dimension = h)).image Z) : ℚ) : ℝ) ≤
          ((AffineFamily.degree (commonLabelGroup i₀ Γ L h) : ℚ) : ℝ) := by
        exact_mod_cast hdeg_le_Q
      have hmass' := hmass (Γr.filter (fun pq => (V pq).dimension = h))
        (Finset.filter_subset _ _)
      have hlower_nn : 0 ≤ commonEqualDimLower M i j :=
        commonEqualDimLower_nonneg M i j
      have hexp_pos : 0 < Real.exp (-θ * M.s i) := Real.exp_pos _
      have hc0_nn : 0 ≤ commonEqualDimLower M i j * Real.exp (-θ * M.s i) :=
        mul_nonneg hlower_nn hexp_pos.le
      have hrr : (ρ / (2 * (2 * (d : ℝ) + 1))) *
          (((TrackD.poolPts (T.sources i)).card : ℝ) *
            (TrackD.poolPts (T.targets i)).card) ≤
          ((Γr.filter (fun pq => (V pq).dimension = h)).card : ℝ) := by
        have := hdense'
        rwa [mul_assoc] at this
      have h1 : (commonEqualDimLower M i j * Real.exp (-θ * M.s i)) *
          ((ρ / (2 * (2 * (d : ℝ) + 1))) *
            (((TrackD.poolPts (T.sources i)).card : ℝ) *
              (TrackD.poolPts (T.targets i)).card)) ≤
          (commonEqualDimLower M i j * Real.exp (-θ * M.s i)) *
            ((Γr.filter (fun pq => (V pq).dimension = h)).card : ℝ) :=
        mul_le_mul_of_nonneg_left hrr hc0_nn
      have h2 : (commonEqualDimLower M i j * Real.exp (-θ * M.s i)) *
          ((Γr.filter (fun pq => (V pq).dimension = h)).card : ℝ) ≤
          (((TrackD.poolPts (T.sources i)).card : ℝ) *
            (TrackD.poolPts (T.targets i)).card) *
            ((AffineFamily.degree
              ((Γr.filter (fun pq => (V pq).dimension = h)).image Z) : ℚ) : ℝ) := by
        have := hmass'
        ring_nf at this ⊢
        linarith [this]
      have h3 : (((TrackD.poolPts (T.sources i)).card : ℝ) *
          (TrackD.poolPts (T.targets i)).card) *
          ((AffineFamily.degree
            ((Γr.filter (fun pq => (V pq).dimension = h)).image Z) : ℚ) : ℝ) ≤
          (((TrackD.poolPts (T.sources i)).card : ℝ) *
            (TrackD.poolPts (T.targets i)).card) *
            ((AffineFamily.degree (commonLabelGroup i₀ Γ L h) : ℚ) : ℝ) :=
        mul_le_mul_of_nonneg_left hdeg_le (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      have h4 : (commonEqualDimLower M i j * Real.exp (-θ * M.s i)) *
          ((ρ / (2 * (2 * (d : ℝ) + 1))) *
            (((TrackD.poolPts (T.sources i)).card : ℝ) *
              (TrackD.poolPts (T.targets i)).card)) ≤
          (((TrackD.poolPts (T.sources i)).card : ℝ) *
            (TrackD.poolPts (T.targets i)).card) *
            ((AffineFamily.degree (commonLabelGroup i₀ Γ L h) : ℚ) : ℝ) :=
        h1.trans (h2.trans h3)
      have h5 : ((commonEqualDimLower M i j * Real.exp (-θ * M.s i)) *
          (ρ / (2 * (2 * (d : ℝ) + 1)))) *
          (((TrackD.poolPts (T.sources i)).card : ℝ) *
            (TrackD.poolPts (T.targets i)).card) ≤
          ((AffineFamily.degree (commonLabelGroup i₀ Γ L h) : ℚ) : ℝ) *
            (((TrackD.poolPts (T.sources i)).card : ℝ) *
              (TrackD.poolPts (T.targets i)).card) := by
        calc ((commonEqualDimLower M i j * Real.exp (-θ * M.s i)) *
              (ρ / (2 * (2 * (d : ℝ) + 1)))) *
              (((TrackD.poolPts (T.sources i)).card : ℝ) *
                (TrackD.poolPts (T.targets i)).card)
            = (commonEqualDimLower M i j * Real.exp (-θ * M.s i)) *
              ((ρ / (2 * (2 * (d : ℝ) + 1))) *
                (((TrackD.poolPts (T.sources i)).card : ℝ) *
                  (TrackD.poolPts (T.targets i)).card)) := by ring
          _ ≤ (((TrackD.poolPts (T.sources i)).card : ℝ) *
              (TrackD.poolPts (T.targets i)).card) *
              ((AffineFamily.degree (commonLabelGroup i₀ Γ L h) : ℚ) : ℝ) := h4
          _ = ((AffineFamily.degree (commonLabelGroup i₀ Γ L h) : ℚ) : ℝ) *
              (((TrackD.poolPts (T.sources i)).card : ℝ) *
                (TrackD.poolPts (T.targets i)).card) := by ring
      have hfin : (commonEqualDimLower M i j * Real.exp (-θ * M.s i)) *
          (ρ / (2 * (2 * (d : ℝ) + 1))) ≤
          ((AffineFamily.degree (commonLabelGroup i₀ Γ L h) : ℚ) : ℝ) :=
        le_of_mul_le_mul_right h5 hSpos
      calc commonEqualDimLower M i j * Real.exp (-θ * M.s i) *
            (ρ / (2 * (2 * (d : ℝ) + 1)))
          = (commonEqualDimLower M i j * Real.exp (-θ * M.s i)) *
            (ρ / (2 * (2 * (d : ℝ) + 1))) := by ring
        _ ≤ ((AffineFamily.degree (commonLabelGroup i₀ Γ L h) : ℚ) : ℝ) := hfin
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.CommonLabelCylinder
noncomputable section
namespace DistinctDistances.SparseCones
open scoped BigOperators Classical
noncomputable section
variable {d : ℕ}
def commonLabelCylinder (i₀ : Fin d) (X : AffineVariety d) : AffineVariety (d + d) :=
  AffineVariety.ofIdeal (Ideal.span (commonSourcePolynomial '' (X.ideal : Set (Poly d)) ∪
    {MvPolynomial.X (finSumFinEquiv (Sum.inr i₀)) - 1}))
theorem commonLabelCylinder_points (i₀ : Fin d) (X : AffineVariety d)
    (x v : Point d) :
    TrackD.productPoint x v ∈ commonLabelCylinder i₀ X ↔ x ∈ X ∧ v i₀ = 1 := by
  show TrackD.productPoint x v ∈ (commonLabelCylinder i₀ X).points ↔ _
  unfold commonLabelCylinder
  rw [AffineVariety.points_ofIdeal, MvPolynomial.mem_zeroLocus_iff]
  constructor
  · intro h
    have hsrc : ∀ f ∈ X.ideal, MvPolynomial.eval x f = 0 := by
      intro f hf
      have hmem : commonSourcePolynomial f ∈ Ideal.span
          (commonSourcePolynomial '' (X.ideal : Set (Poly d)) ∪
            {MvPolynomial.X (finSumFinEquiv (Sum.inr i₀)) - 1}) :=
        Ideal.subset_span (Or.inl ⟨f, hf, rfl⟩)
      have hz := h _ hmem
      rw [MvPolynomial.aeval_eq_eval, eval_common_source_polynomial] at hz
      exact hz
    have hfix : v i₀ = 1 := by
      have hmem : MvPolynomial.X (finSumFinEquiv (Sum.inr i₀)) - 1 ∈ Ideal.span
          (commonSourcePolynomial '' (X.ideal : Set (Poly d)) ∪
            {MvPolynomial.X (finSumFinEquiv (Sum.inr i₀)) - 1}) :=
        Ideal.subset_span (Or.inr rfl)
      have hz := h _ hmem
      rw [MvPolynomial.aeval_eq_eval, cyl_eval_fixed] at hz
      exact sub_eq_zero.mp hz
    have hx : x ∈ X := by
      show x ∈ MvPolynomial.zeroLocus ℂ X.ideal
      rw [MvPolynomial.mem_zeroLocus_iff]
      intro f hf
      rw [MvPolynomial.aeval_eq_eval]
      exact hsrc f hf
    exact ⟨hx, hfix⟩
  · rintro ⟨hx, hv⟩
    have hx' : ∀ f ∈ X.ideal, (MvPolynomial.aeval (TrackD.productPoint x v))
        (commonSourcePolynomial f) = 0 := by
      intro f hf
      have hfx : x ∈ MvPolynomial.zeroLocus ℂ X.ideal := hx
      have hz := (MvPolynomial.mem_zeroLocus_iff).mp hfx f hf
      rw [MvPolynomial.aeval_eq_eval, eval_common_source_polynomial]
      rw [MvPolynomial.aeval_eq_eval] at hz
      exact hz
    have hfix' : (MvPolynomial.aeval (TrackD.productPoint x v))
        ((MvPolynomial.X (finSumFinEquiv (Sum.inr i₀)) - 1 : Poly (d + d))) = 0 := by
      rw [MvPolynomial.aeval_eq_eval, cyl_eval_fixed, hv, sub_self]
    intro g hg
    have hle : Ideal.span (commonSourcePolynomial '' (X.ideal : Set (Poly d)) ∪
        {MvPolynomial.X (finSumFinEquiv (Sum.inr i₀)) - 1}) ≤
        RingHom.ker (MvPolynomial.aeval (TrackD.productPoint x v)).toRingHom := by
      rw [Ideal.span_le]
      intro g hg
      show (MvPolynomial.aeval (TrackD.productPoint x v)).toRingHom g = 0
      cases hg with
      | inl h =>
        obtain ⟨f, hf, rfl⟩ := h
        exact hx' f hf
      | inr h =>
        have : g = MvPolynomial.X (finSumFinEquiv (Sum.inr i₀)) - 1 :=
          Set.mem_singleton_iff.mp h
        rw [this]
        exact hfix'
    exact (RingHom.mem_ker).mp (hle hg)
theorem commonLabelCylinder_source_ideal (i₀ : Fin d) (X : AffineVariety d)
    (f : Poly d) :
    commonSourcePolynomial f ∈ (commonLabelCylinder i₀ X).ideal ↔ f ∈ X.ideal := by
  constructor
  · intro hf
    rw [TrackD.mem_ideal_iff_eval_zero]
    intro x hx
    let v₀ : Point d := fun _ => 1
    have hv₀ : v₀ i₀ = 1 := rfl
    have hpt : TrackD.productPoint x v₀ ∈ commonLabelCylinder i₀ X :=
      (commonLabelCylinder_points i₀ X x v₀).mpr ⟨hx, hv₀⟩
    have hz := (TrackD.mem_ideal_iff_eval_zero _ _).mp hf _ hpt
    rwa [eval_common_source_polynomial] at hz
  · intro hf
    have hmem : commonSourcePolynomial f ∈ Ideal.span
        (commonSourcePolynomial '' (X.ideal : Set (Poly d)) ∪
          {MvPolynomial.X (finSumFinEquiv (Sum.inr i₀)) - 1}) :=
      Ideal.subset_span (Or.inl ⟨f, hf, rfl⟩)
    have hle : Ideal.span (commonSourcePolynomial '' (X.ideal : Set (Poly d)) ∪
        {MvPolynomial.X (finSumFinEquiv (Sum.inr i₀)) - 1}) ≤
        (commonLabelCylinder i₀ X).ideal := by
      unfold commonLabelCylinder
      exact Ideal.le_radical
    exact hle hmem
theorem commonLabelCylinder_injective (i₀ : Fin d) (X : AffineVariety d) :
    ∀ X' : AffineVariety d,
      commonLabelCylinder i₀ X' = commonLabelCylinder i₀ X → X' = X := by
  intro X' hEq
  apply AffineVariety.ext
  ext f
  calc f ∈ X'.ideal
      ↔ commonSourcePolynomial f ∈ (commonLabelCylinder i₀ X').ideal :=
        (commonLabelCylinder_source_ideal i₀ X' f).symm
    _ ↔ commonSourcePolynomial f ∈ (commonLabelCylinder i₀ X).ideal := by
        rw [hEq]
    _ ↔ f ∈ X.ideal := commonLabelCylinder_source_ideal i₀ X f
theorem commonLabelCylinder_eq_cylVar (i₀ : Fin d) (X : AffineVariety d) :
    commonLabelCylinder i₀ X = cylVar i₀ X ∅ := by
  unfold commonLabelCylinder cylVar cylIdeal
  simp only [Finset.coe_empty, Set.image_empty, Set.union_empty]
theorem common_label_cylinder (i₀ : Fin d) (X : AffineVariety d) (hX : X.IsIrreducible) :
    (commonLabelCylinder i₀ X).IsIrreducible ∧
    (commonLabelCylinder i₀ X).dimension = X.dimension + (d - 1) ∧
    X.degree ≤ (commonLabelCylinder i₀ X).degree ∧
    (∀ (x v : Point d), TrackD.productPoint x v ∈ commonLabelCylinder i₀ X ↔
      x ∈ X ∧ v i₀ = 1) ∧
    ∀ X' : AffineVariety d, commonLabelCylinder i₀ X' = commonLabelCylinder i₀ X → X' = X := by
  have hEq : commonLabelCylinder i₀ X = cylVar i₀ X ∅ :=
    commonLabelCylinder_eq_cylVar _ _
  have hIrr : (cylVar i₀ X ∅).IsIrreducible := by
    have h := cylIdeal_prime i₀ X hX (∅ : Finset (CylFree d i₀))
    rwa [← cylVar_ideal_eq i₀ X hX ∅] at h
  have hDim : (cylVar i₀ X ∅).dimension = X.dimension + (d - 1) := by
    rw [cylVar_dimension i₀ X hX ∅, card_CylFreeRem,
      Finset.card_empty, Nat.sub_zero]
  have hDeg : X.degree ≤ (cylVar i₀ X ∅).degree := by
    have hbase := cylBase_degree i₀ X hX
    have hchain := cylChain_degree_le i₀ X hX
    have eU : (cylVar i₀ X Finset.univ).degree = X.degree := by
      have hrad := cylVar_ideal_eq i₀ X hX Finset.univ
      rw [← hrad] at hbase
      exact hbase
    rw [← eU]
    exact hchain
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hEq]
    exact hIrr
  · rw [hEq]
    exact hDim
  · rw [hEq]
    exact hDeg
  · intro x v
    exact commonLabelCylinder_points i₀ X x v
  · intro X' hX'
    apply commonLabelCylinder_injective i₀ X
    exact hX'
end
end DistinctDistances.SparseCones
end
