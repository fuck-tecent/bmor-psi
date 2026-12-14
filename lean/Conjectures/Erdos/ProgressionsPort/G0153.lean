import Conjectures.Erdos.ProgressionsPort.G0149
import Conjectures.Erdos.ProgressionsPort.G0150

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Geometry.ActualFixedSpatialPreparedCertificate
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel
open scoped BigOperators Classical NNReal

theorem exists_actualFixedSpatialPreparedParameters
    {m : ℕ} (Dmod d : ℕ)
    {X : Type*} [Fintype X]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    {P δslice : ℝ} (hP : 1 ≤ P) (hδslice : 0 < δslice)
    (hδsliceInv : δslice⁻¹ ≤ Real.exp P)
    (hX : (Fintype.card X : ℝ) ≤ P)
    (hblocks : (∑ a, (Fintype.card (B a) : ℝ)) ≤ P)
    (forward : Fin m → ℝ≥0) (K r : ℝ≥0)
    {D pcap Pscale Pbad Ppres E Pτ PK PF τ : ℝ}
    (hD : 0 ≤ D) (hDP : D ≤ P)
    (haxes : (Fintype.card (LayerSamplerAxis I n) : ℝ) ≤ D)
    (hdim : ((∑ j, Fintype.card (J j) : ℕ) : ℝ) ≤ D)
    (hpcap : 0 ≤ pcap) (hscale : 0 ≤ Pscale)
    (hbad : 0 ≤ Pbad) (hpres : 0 ≤ Ppres) (hE : 0 ≤ E)
    (hPτ : 0 ≤ Pτ) (hPK : 0 ≤ PK) (hPF : 0 ≤ PF)
    (hτ : 0 < τ) (hτinv : τ⁻¹ ≤ Real.exp Pτ)
    (hforward : ∀ j, (forward j : ℝ) ≤ Real.exp PF)
    (hK : (K : ℝ) ≤ Real.exp PK) (hr : 1 ≤ r) :
    let q := actualFixedSpatialForecastLogs m Dmod d P D pcap Pscale Pbad Ppres E Pτ PK PF
    ∃ (T : ℕ) (δ : ℝ), 0 < T ∧ (T : ℝ) ≤ Real.exp q.V ∧
      0 < δ ∧ δ ≤ 1 ∧ δ⁻¹ ≤ Real.exp q.Esite ∧
      ∀ A₀ A₁ : (X → ℝ) ≃L[ℝ] (X → ℝ),
        inverseJacobian A₁ ≤ Real.exp P → ‖A₀.symm.toContinuousLinearMap‖ ≤ Real.exp P →
        let H := (fixedSpatialOriginalForecastCap B A₁ hδslice : ℝ) + 1
        let L := fixedSpatialOriginalForecastLip B A₀ A₁ hδslice
        H ≤ Real.exp q.sm ∧ (L : ℝ) ≤ Real.exp q.sm ∧
        (∀ (Rbad Qpres : ℕ) (Icap : ℝ), Icap ≤ Real.exp q.Pin →
          (Rbad : ℝ) ≤ Real.exp Pbad → (Qpres : ℝ) ≤ Real.exp Ppres →
          H * (Icap * ((((Rbad * Qpres : ℕ) : ℝ) ^
            (modularRankDecayExponent m (modularForecastRankConstant m Dmod : ℝ) *
              modularRankChargeFactor m)) / T) + (T : ℝ) ^ d * δ) ≤ Real.exp (-E)) ∧
        (∀ a : ℕ, (a : ℝ) ≤ D →
          2 * H * ((T : ℝ) ^ d * Real.exp (a * q.O)) ≤ Real.exp q.mass) ∧
        (∀ (a period : ℕ), (a : ℝ) ≤ D → (period : ℝ) ≤ Real.exp (q.V + a * q.O) →
          (period : ℝ) ≤ Real.exp q.native ∧
          (((L + a * ⟨Real.exp q.O, Real.exp_nonneg _⟩) *
            max ⟨8 / τ, by positivity⟩ 1 : ℝ≥0) : ℝ) ≤ Real.exp q.native) ∧
        ((K * ∑ j, forward j * Fintype.card (J j) : ℝ≥0) : ℝ) ≤ Real.exp q.native ∧
        (((Fintype.card (LayerSamplerAxis I n) * normalizedSiteCutoffBound / (2 * r)) *
          (K * ∑ j, forward j * Fintype.card (J j)) : ℝ≥0) : ℝ) ≤ Real.exp q.native := by
  intro q
  obtain ⟨_, _, _, _, _, T, δ, hT, hTv, hδ, hδ1, hδb, hprepared⟩ :=
    exists_preparedFixedSpatialForecastParameters Dmod d B hP hδslice hδsliceInv hX hblocks
      forward K r hD hDP haxes hdim hpcap hscale hbad hpres hE hPτ hPK hPF
      hτ hτinv hforward hK hr
  refine ⟨T, δ, hT, hTv, hδ, hδ1, hδb, ?_⟩
  intro A₀ A₁ hjac hinverse H L
  obtain ⟨hH, hL, herror, _, hmass, hfactor, hcoord, hcut⟩ :=
    hprepared A₀ A₁ hjac hinverse
  exact ⟨hH, hL, herror, hmass, hfactor, hcoord, hcut⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel
open scoped BigOperators Classical NNReal

structure ActualFixedSpatialPreparedCertificate
    {m : ℕ} {X : Type*} [Fintype X]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    {δslice : ℝ} (hδslice : 0 < δslice)
    (forward : Fin m → ℝ≥0) (K r : ℝ≥0)
    (τ : ℝ) (hτ : 0 < τ) (Dmod d : ℕ)
    (P D Pbad Ppres E : ℝ) (q : ActualFixedSpatialForecastLogs)
    (T : ℕ) (δ : ℝ) : Prop where
  hT : 0 < T
  hTv : (T : ℝ) ≤ Real.exp q.V
  hδ : 0 < δ
  hδ1 : δ ≤ 1
  hδb : δ⁻¹ ≤ Real.exp q.Esite
  bounds : ∀ A₀ A₁ : (X → ℝ) ≃L[ℝ] (X → ℝ),
        inverseJacobian A₁ ≤ Real.exp P → ‖A₀.symm.toContinuousLinearMap‖ ≤ Real.exp P →
        let H := (fixedSpatialOriginalForecastCap B A₁ hδslice : ℝ) + 1
        let L := fixedSpatialOriginalForecastLip B A₀ A₁ hδslice
        H ≤ Real.exp q.sm ∧ (L : ℝ) ≤ Real.exp q.sm ∧
        (∀ (Rbad Qpres : ℕ) (Icap : ℝ), Icap ≤ Real.exp q.Pin →
          (Rbad : ℝ) ≤ Real.exp Pbad → (Qpres : ℝ) ≤ Real.exp Ppres →
          H * (Icap * ((((Rbad * Qpres : ℕ) : ℝ) ^
            (modularRankDecayExponent m (modularForecastRankConstant m Dmod : ℝ) *
              modularRankChargeFactor m)) / T) + (T : ℝ) ^ d * δ) ≤ Real.exp (-E)) ∧
        (∀ a : ℕ, (a : ℝ) ≤ D →
          2 * H * ((T : ℝ) ^ d * Real.exp (a * q.O)) ≤ Real.exp q.mass) ∧
        (∀ (a period : ℕ), (a : ℝ) ≤ D → (period : ℝ) ≤ Real.exp (q.V + a * q.O) →
          (period : ℝ) ≤ Real.exp q.native ∧
          (((L + a * ⟨Real.exp q.O, Real.exp_nonneg _⟩) *
            max ⟨8 / τ, by positivity⟩ 1 : ℝ≥0) : ℝ) ≤ Real.exp q.native) ∧
        ((K * ∑ j, forward j * Fintype.card (J j) : ℝ≥0) : ℝ) ≤ Real.exp q.native ∧
        (((Fintype.card (LayerSamplerAxis I n) * normalizedSiteCutoffBound / (2 * r)) *
          (K * ∑ j, forward j * Fintype.card (J j)) : ℝ≥0) : ℝ) ≤ Real.exp q.native

theorem exists_actualFixedSpatialPreparedCertificate
    {m : ℕ} (Dmod d : ℕ)
    {X : Type*} [Fintype X]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    {P δslice : ℝ} (hP : 1 ≤ P) (hδslice : 0 < δslice)
    (hδsliceInv : δslice⁻¹ ≤ Real.exp P)
    (hX : (Fintype.card X : ℝ) ≤ P)
    (hblocks : (∑ a, (Fintype.card (B a) : ℝ)) ≤ P)
    (forward : Fin m → ℝ≥0) (K r : ℝ≥0)
    {D pcap Pscale Pbad Ppres E Pτ PK PF τ : ℝ}
    (hD : 0 ≤ D) (hDP : D ≤ P)
    (haxes : (Fintype.card (LayerSamplerAxis I n) : ℝ) ≤ D)
    (hdim : ((∑ j, Fintype.card (J j) : ℕ) : ℝ) ≤ D)
    (hpcap : 0 ≤ pcap) (hscale : 0 ≤ Pscale)
    (hbad : 0 ≤ Pbad) (hpres : 0 ≤ Ppres) (hE : 0 ≤ E)
    (hPτ : 0 ≤ Pτ) (hPK : 0 ≤ PK) (hPF : 0 ≤ PF)
    (hτ : 0 < τ) (hτinv : τ⁻¹ ≤ Real.exp Pτ)
    (hforward : ∀ j, (forward j : ℝ) ≤ Real.exp PF)
    (hK : (K : ℝ) ≤ Real.exp PK) (hr : 1 ≤ r) :
    let q := actualFixedSpatialForecastLogs m Dmod d P D pcap Pscale Pbad Ppres E Pτ PK PF
    ∃ (T : ℕ) (δ : ℝ),
      ActualFixedSpatialPreparedCertificate (X := X) (J := J) B hδslice forward K r
        τ hτ Dmod d P D Pbad Ppres E q T δ := by
  intro q
  obtain ⟨T, δ, hT, hTv, hδ, hδ1, hδb, hbounds⟩ :=
    exists_actualFixedSpatialPreparedParameters Dmod d B hP hδslice hδsliceInv hX hblocks
      forward K r hD hDP haxes hdim hpcap hscale hbad hpres hE hPτ hPK hPF
      hτ hτinv hforward hK hr
  exact ⟨T, δ, hT, hTv, hδ, hδ1, hδb, hbounds⟩

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.FullTaggedAffineComplementAgreement
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open _root_.MvPolynomial _root_.OAI.MvPolynomial

variable {m : ℕ} {X : Type*} (J : Fin m → Type*) [∀ j, Fintype (J j)]

theorem fullTaggedAffineMapChart_eval_eq_of_complement
    (P : ∀ j, (J j → ℝ) →ₗ[ℝ] (J j → ℝ)) (c : ∀ j, J j → ℝ)
    (x : X ⊕ (Σ j, J j) → ℝ)
    (hvalue : ∀ j, ((LinearMap.id : (J j → ℝ) →ₗ[ℝ] (J j → ℝ)) - P j) (fun a => x (Sum.inr ⟨j, a⟩)) = c j)
    (hconstant : ∀ j, ((LinearMap.id : (J j → ℝ) →ₗ[ℝ] (J j → ℝ)) - P j) (c j) = c j) :
    (fun v => MvPolynomial.eval x (fullTaggedAffineMapChart J P c v)) = x := by
  have hfixed : ∀ j y, y ∈ LinearMap.ker
      ((LinearMap.id : (J j → ℝ) →ₗ[ℝ] (J j → ℝ)) - P j) → P j y = y := by
    intro j y hy
    change y - P j y = 0 at hy
    exact (sub_eq_zero.mp hy).symm
  apply fullTaggedAffineMapChart_eval_eq_of_quotient J P c
    (fun j => LinearMap.ker ((LinearMap.id : (J j → ℝ) →ₗ[ℝ] (J j → ℝ)) - P j)) hfixed
    (fun j => (LinearMap.id : (J j → ℝ) →ₗ[ℝ] (J j → ℝ)) - P j) (fun _ => rfl) x
  intro j
  rw [hvalue j, hconstant j]

theorem fullTaggedAffineMatrixChart_eval_eq_of_complement
    (P : ∀ j, Matrix (J j) (J j) ℚ) (c : ∀ j, J j → ℝ)
    (x : X ⊕ (Σ j, J j) → ℝ)
    (hvalue : ∀ j, rationalTagProjectionComplement (P j)
      (fun a => x (Sum.inr ⟨j, a⟩)) = c j)
    (hconstant : ∀ j, rationalTagProjectionComplement (P j) (c j) = c j) :
    (fun v => MvPolynomial.eval x
      (fullTaggedAffineMapChart J (fullTaggedRealMatrixProjection J P) c v)) = x := by
  exact fullTaggedAffineMapChart_eval_eq_of_complement J
    (fullTaggedRealMatrixProjection J P) c x hvalue hconstant

theorem fullTaggedAffineMatrixChart_eval_eq_of_anchor
    (P : ∀ j, Matrix (J j) (J j) ℚ) (c anchor : ∀ j, J j → ℝ)
    (x : X ⊕ (Σ j, J j) → ℝ)
    (hdisplacement : ∀ j, rationalTagProjectionComplement (P j)
      ((fun a => x (Sum.inr ⟨j, a⟩)) - anchor j) = 0)
    (hanchor : ∀ j, rationalTagProjectionComplement (P j) (anchor j) = c j)
    (hconstant : ∀ j, rationalTagProjectionComplement (P j) (c j) = c j) :
    (fun v => MvPolynomial.eval x
      (fullTaggedAffineMapChart J (fullTaggedRealMatrixProjection J P) c v)) = x := by
  apply fullTaggedAffineMatrixChart_eval_eq_of_complement J P c x ?_ hconstant
  intro j
  have h := hdisplacement j
  rw [map_sub, sub_eq_zero, hanchor j] at h
  exact h

theorem fullTaggedAffineMatrixChart_eval_eq_of_retraction_anchor
    (P : ∀ j, Matrix (J j) (J j) ℚ) (V : ∀ j, Submodule ℚ (J j → ℚ))
    (hrange : ∀ j, LinearMap.range (fullTaggedRealMatrixProjection J P j) =
      realRationalCoordinateSpan (V j))
    (hfix : ∀ j y, y ∈ realRationalCoordinateSpan (V j) →
      fullTaggedRealMatrixProjection J P j y = y)
    (anchor : ∀ j, J j → ℝ) (x : X ⊕ (Σ j, J j) → ℝ)
    (hdisplacement : ∀ j, rationalTagProjectionComplement (P j)
      ((fun a => x (Sum.inr ⟨j, a⟩)) - anchor j) = 0) :
    (fun v => MvPolynomial.eval x
      (fullTaggedAffineMapChart J (fullTaggedRealMatrixProjection J P)
        (fun j => rationalTagProjectionComplement (P j) (anchor j)) v)) = x := by
  apply fullTaggedAffineMatrixChart_eval_eq_of_anchor J P _ anchor x
    hdisplacement (fun _ => rfl)
  intro j
  exact rationalTagProjectionComplement_idempotent (P j) (V j)
    (hrange j) (hfix j) (anchor j)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.CertifiedFullChartForwardEarlyTree
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration.CertifiedFullChartFiniteHistory

open Module VectorPolynomial
open scoped TensorProduct Classical

attribute [local irreducible] FullChartAdmissibleStageCorrection
  realSymbolGradeEvaluation restrictedMajorCorrection outer fullChartStageCountConstant

variable {m : ℕ} {X : Type} [Fintype X] {ι L η : Type*}
  [LieRing L] [LieAlgebra ℚ L] [Fintype η] {s : ℕ}
  {F : NilpotentLieFiltration L s} {b : Basis ι ℚ L} {ω : ι → ℕ}
  {hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i})}
  {J : Fin m → Type} [∀ j, Fintype (J j)]
  {fast : Submodule ℚ F.AssociatedGraded}
  {basis : Basis η ℝ (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ fast))}
  {lift : (F.AssociatedGraded ⧸ fast) →ₗ[ℚ] F.AssociatedGraded}
  {Z : F.RealPolynomialSymbolGroup (fullTaggedVariableWeight (X := X) J)}
  {Utag : ∀ j, Submodule ℝ (J j → ℝ)}
  {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)} {N : X → ℕ} {Bphase : ℝ}

local notation "State" => CertifiedFullChartFiniteHistory F b ω hF J fast basis lift Z
  Set.univ Utag poly N Bphase

theorem exists_finite_children_of_stage_bounds {n : ℕ} (H : State n)
    {cap cumulative : ℕ → ℝ} (hH : StageBounds cap cumulative H)
    (hcap : cap n ≤ Bphase)
    {p : ℝ} (hp : 0 ≤ p) (hpast : cumulative n ≤ p) (hbudget : cap n ≤ p)
    (hX : (Fintype.card X : ℝ) ≤ p) (hm : (m : ℝ) ≤ p)
    (hJ : (Fintype.card (Σ j, J j) : ℝ) ≤ p)
    (hη : (Fintype.card η : ℝ) ≤ p)
    (hblocks : (((n + 1) * (Fintype.card η * m) : ℕ) : ℝ) ≤ p)
    (hpoly : ∀ j ex, ex ≠ 0 → coefficients (poly j) ex ∈ Utag j)
    (hN : ∀ i, 1 ≤ N i) :
    ∃ children : Finset (State (n + 1)),
      (children.card : ℝ) ≤ Real.exp
        ((Fintype.card η : ℝ) * cap n + (p + 8) ^ 8 +
          (p + fullChartStageCountConstant (n + 1) 254) ^
            fullChartStageCountConstant (n + 1) 254) ∧
      (∀ Hnext ∈ children, AdmissibleChildAt F b ω hF J fast basis lift Z
        Utag poly N Bphase (cap n) H Hnext) ∧
      ∀ q K' pair, FullChartAdmissibleStageCorrection F b ω hF J (n + 1)
        fast basis lift Z H.outer.1 H.outer.2 H.K Utag poly N (cap n) q K' pair →
        ∃ Hnext ∈ children, RepresentsCorrection F b ω hF J fast basis lift Z
          Utag poly N Bphase Hnext q K' pair := by
  obtain ⟨count, hcount, candidate, hgood, hcover⟩ :=
    exists_full_chart_finite_stage_branches F b ω hF J (n + 1) fast basis lift
      Z H.outer.1 H.outer.2 H.K Utag poly N (cap n) 254 (by omega)
      hH.certificate hp hpast hbudget hX hm hJ hη
      (by simpa only [Nat.succ_mul] using hblocks)
      (fun point hpoint => H.retained point (Set.mem_univ _) hpoint) hpoly hN
  let next (i : Fin count) : State (n + 1) :=
    H.append_admissible (cap n) hcap (candidate i).1.1 (candidate i).1.2
      (candidate i).2 (hgood i)
  refine ⟨Finset.univ.image next, ?_, ?_, ?_⟩
  · exact (Nat.cast_le.mpr ((Finset.card_image_le).trans_eq
      (Finset.card_fin count))).trans hcount
  · intro Hnext hmem
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hmem
    exact append_admissible_is_child_at H (cap n) hcap _ _ _ (hgood i)
  · intro q K' pair hpair
    obtain ⟨i, hlabel, heval⟩ := hcover q K' pair hpair
    refine ⟨next i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, ?_⟩
    have hentry := append_admissible_entry H (cap n) hcap
      (candidate i).1.1 (candidate i).1.2 (candidate i).2 (hgood i)
    refine ⟨hentry.2.2.trans (congrArg Prod.fst hlabel), ?_, ?_⟩
    · exact (append_admissible_K H (cap n) hcap _ _ _ (hgood i)).trans
        (congrArg Prod.snd hlabel)
    · intro t ht
      change eval₂ t ((next i).slow n) = _ ∧ _
      dsimp only [next]
      rw [hentry.1, hentry.2.1]
      with_reducible exact heval t ht

end Erdos3.NilpotentLieFiltration.CertifiedFullChartFiniteHistory

end

section

namespace Erdos3.NilpotentLieFiltration.CertifiedFullChartFiniteHistory
open Module VectorPolynomial
open scoped TensorProduct Classical BigOperators

attribute [local irreducible] FullChartAdmissibleStageCorrection
  realSymbolGradeEvaluation restrictedMajorCorrection outer fullChartStageCountConstant

noncomputable def stageBranchLog (dim n : ℕ) (cap p : ℝ) : ℝ :=
  (dim : ℝ) * cap + (p + 8) ^ 8 +
    (p + fullChartStageCountConstant (n + 1) 254) ^
      fullChartStageCountConstant (n + 1) 254

theorem stageBranchLog_mono (dim n : ℕ) (cap : ℝ) {p q : ℝ}
    (hp : 0 ≤ p) (hpq : p ≤ q) : stageBranchLog dim n cap p ≤ stageBranchLog dim n cap q := by
  unfold stageBranchLog
  have hfirst : (p + 8) ^ 8 ≤ (q + 8) ^ 8 := by gcongr
  have hlast : (p + fullChartStageCountConstant (n + 1) 254) ^
      fullChartStageCountConstant (n + 1) 254 ≤
      (q + fullChartStageCountConstant (n + 1) 254) ^
        fullChartStageCountConstant (n + 1) 254 := by gcongr
  exact add_le_add (add_le_add le_rfl hfirst) hlast

theorem stageBranchLog_nonneg (dim n : ℕ) {cap p : ℝ}
    (hcap : 0 ≤ cap) (hp : 0 ≤ p) : 0 ≤ stageBranchLog dim n cap p := by
  unfold stageBranchLog
  positivity

variable {m : ℕ} {X : Type} [Fintype X] {ι L η : Type*}
  [LieRing L] [LieAlgebra ℚ L] [Fintype η] {s : ℕ}
  {F : NilpotentLieFiltration L s} {b : Basis ι ℚ L} {ω : ι → ℕ}
  {hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i})}
  {J : Fin m → Type} [∀ j, Fintype (J j)]
  {fast : Submodule ℚ F.AssociatedGraded}
  {basis : Basis η ℝ (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ fast))}
  {lift : (F.AssociatedGraded ⧸ fast) →ₗ[ℚ] F.AssociatedGraded}
  {Z : F.RealPolynomialSymbolGroup (fullTaggedVariableWeight (X := X) J)}
  {Utag : ∀ j, Submodule ℝ (J j → ℝ)}
  {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)} {N : X → ℕ} {Bphase : ℝ}

local notation "State" => CertifiedFullChartFiniteHistory F b ω hF J fast basis lift Z
  Set.univ Utag poly N Bphase

theorem exists_prefix_counted_budgeted_branch_tree (depth : ℕ)
    (cap cumulative pCount : ℕ → ℝ) (pTree : ℝ)
    (hpTree : 0 ≤ pTree) (hstorage : Bphase ≤ pTree)
    (hcaps : ∀ n < depth, cap n ≤ Bphase)
    (hmono : ∀ n < depth, cumulative n ≤ cumulative (n + 1))
    (hcap : ∀ n < depth, cap n ≤ cumulative (n + 1))
    (hcount : ∀ n < depth, 0 ≤ pCount n)
    (hpast : ∀ n < depth, cumulative n ≤ pCount n)
    (hbudget : ∀ n < depth, cap n ≤ pCount n)
    (hcountTree : ∀ n < depth, pCount n ≤ pTree)
    (hX : (Fintype.card X : ℝ) ≤ pTree) (hm : (m : ℝ) ≤ pTree)
    (hJ : (Fintype.card (Σ j, J j) : ℝ) ≤ pTree)
    (hη : (Fintype.card η : ℝ) ≤ pTree)
    (hblocks : ((depth * (Fintype.card η * m) : ℕ) : ℝ) ≤ pTree)
    (hXlocal : ∀ n < depth, (Fintype.card X : ℝ) ≤ pCount n)
    (hmlocal : ∀ n < depth, (m : ℝ) ≤ pCount n)
    (hJlocal : ∀ n < depth, (Fintype.card (Σ j, J j) : ℝ) ≤ pCount n)
    (hηlocal : ∀ n < depth, (Fintype.card η : ℝ) ≤ pCount n)
    (hblockslocal : ∀ n < depth, (((n + 1) * (Fintype.card η * m) : ℕ) : ℝ) ≤ pCount n)
    (hpoly : ∀ j ex, ex ≠ 0 → coefficients (poly j) ex ∈ Utag j)
    (hN : ∀ i, 1 ≤ N i) :
    ∃ T : BudgetedBranchTree F b ω hF J fast basis lift Z Utag poly N Bphase cap depth pTree,
      ∀ n, n < depth → ∀ history ∈ T.level n,
        ((T.children n history).card : ℝ) ≤
          Real.exp (stageBranchLog (Fintype.card η) n (cap n) (pCount n)) := by
  have hchildren (n : ℕ) (hn : n < depth) (history : State n) :
      ∃ children : Finset (State (n + 1)),
        (children.card : ℝ) ≤ Real.exp (stageBranchLog (Fintype.card η) n (cap n) pTree) ∧
        (∀ next ∈ children, AdmissibleChildAt F b ω hF J fast basis lift Z
          Utag poly N Bphase (cap n) history next) ∧
        (∀ q K pair, FullChartAdmissibleStageCorrection F b ω hF J (n + 1) fast basis lift
          Z history.outer.1 history.outer.2 history.K Utag poly N (cap n) q K pair →
          ∃ next ∈ children, RepresentsCorrection F b ω hF J fast basis lift Z
            Utag poly N Bphase next q K pair) ∧
        (StageBounds cap cumulative history → (children.card : ℝ) ≤
          Real.exp (stageBranchLog (Fintype.card η) n (cap n) (pCount n))) := by
    by_cases hvalid : StageBounds cap cumulative history
    · obtain ⟨children, hcard, hadmissible, hcomplete⟩ :=
        exists_finite_children_of_stage_bounds history hvalid (hcaps n hn)
          (hcount n hn) (hpast n hn) (hbudget n hn) (hXlocal n hn) (hmlocal n hn)
          (hJlocal n hn) (hηlocal n hn) (hblockslocal n hn) hpoly hN
      refine ⟨children, ?_, hadmissible, hcomplete, fun _ => hcard⟩
      exact hcard.trans (Real.exp_le_exp.mpr
        (stageBranchLog_mono _ _ _ (hcount n hn) (hcountTree n hn)))
    · obtain ⟨children, hcard, hadmissible, hcomplete⟩ :=
        exists_finite_children_at_budget history (cap n) (hcaps n hn) hpTree hstorage
          ((hcaps n hn).trans hstorage) hX hm hJ hη
          ((Nat.cast_le.mpr (Nat.mul_le_mul_right (Fintype.card η * m)
            (Nat.succ_le_of_lt hn))).trans hblocks) hpoly hN
      exact ⟨children, hcard, hadmissible, hcomplete, fun h => (hvalid h).elim⟩
  let children : ∀ n, State n → Finset (State (n + 1)) := fun n history =>
    if hn : n < depth then Classical.choose (hchildren n hn history) else ∅
  let T : BudgetedBranchTree F b ω hF J fast basis lift Z Utag poly N Bphase cap depth pTree := {
    children := children
    card := by
      intro n hn history
      dsimp only [children]
      rw [dite_eq_left hn]
      exact_mod_cast (Classical.choose_spec (hchildren n hn history)).1.trans (Nat.le_ceil _)
    admissible := by
      intro n hn history next hmem
      have hm' : next ∈ Classical.choose (hchildren n hn history) := by
        simpa only [children, dite_eq_left hn] using hmem
      exact (Classical.choose_spec (hchildren n hn history)).2.1 next hm'
    complete := by
      intro n hn history q K pair hpair
      obtain ⟨next, hmem, hrep⟩ :=
        (Classical.choose_spec (hchildren n hn history)).2.2.1 q K pair hpair
      exact ⟨next, by simpa only [children, dite_eq_left hn] using hmem, hrep⟩ }
  refine ⟨T, ?_⟩
  intro n hn history hmem
  have hvalid := T.stage_bounds hmono hcap n (Nat.le_of_lt hn) history hmem
  have hsharp := (Classical.choose_spec (hchildren n hn history)).2.2.2 hvalid
  simpa only [T, children, dite_eq_left hn] using hsharp

omit [Fintype X] in

theorem BudgetedBranchTree.card_level_le_prefix_exp
    {cap : ℕ → ℝ} {depth : ℕ} {pTree : ℝ}
    (T : BudgetedBranchTree F b ω hF J fast basis lift Z Utag poly N Bphase cap depth pTree)
    (pCount : ℕ → ℝ)
    (hsharp : ∀ n, n < depth → ∀ history ∈ T.level n,
      ((T.children n history).card : ℝ) ≤
        Real.exp (stageBranchLog (Fintype.card η) n (cap n) (pCount n)))
    (n : ℕ) (hn : n ≤ depth) :
    ((T.level n).card : ℝ) ≤ Real.exp
      (∑ j ∈ Finset.range n, stageBranchLog (Fintype.card η) j (cap j) (pCount j)) :=
  finiteGradedBranchLevel_card_le_exp_sum _ T.children depth
    (fun j => stageBranchLog (Fintype.card η) j (cap j) (pCount j)) hsharp n hn

omit [Fintype X] in

theorem BudgetedBranchTree.card_vertices_le_prefix_exp
    {cap : ℕ → ℝ} {depth : ℕ} {pTree : ℝ}
    (T : BudgetedBranchTree F b ω hF J fast basis lift Z Utag poly N Bphase cap depth pTree)
    (pCount : ℕ → ℝ)
    (hsharp : ∀ n, n < depth → ∀ history ∈ T.level n,
      ((T.children n history).card : ℝ) ≤
        Real.exp (stageBranchLog (Fintype.card η) n (cap n) (pCount n)))
    (hcap : ∀ j < depth, 0 ≤ cap j) (hp : ∀ j < depth, 0 ≤ pCount j) :
    (T.vertices.card : ℝ) ≤ ((depth + 1 : ℕ) : ℝ) * Real.exp
      (∑ j ∈ Finset.range depth, stageBranchLog (Fintype.card η) j (cap j) (pCount j)) :=
  finiteGradedBranchVertices_card_le_mul_exp_sum _ T.children depth
    (fun j => stageBranchLog (Fintype.card η) j (cap j) (pCount j)) hsharp
    (fun j hj => stageBranchLog_nonneg _ _ (hcap j hj) (hp j hj)) depth le_rfl

end Erdos3.NilpotentLieFiltration.CertifiedFullChartFiniteHistory

end

section

namespace Erdos3.NilpotentLieFiltration.CertifiedFullChartFiniteHistory
open Module VectorPolynomial
open scoped TensorProduct Classical BigOperators

attribute [local irreducible] FullChartAdmissibleStageCorrection
  realSymbolGradeEvaluation restrictedMajorCorrection outer fullChartStageCountConstant

variable {m : ℕ} {X : Type} {ι L η : Type*}
  [LieRing L] [LieAlgebra ℚ L] [Fintype η] {s : ℕ}
  {F : NilpotentLieFiltration L s} {b : Basis ι ℚ L} {ω : ι → ℕ}
  {hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i})}
  {J : Fin m → Type} [∀ j, Fintype (J j)]
  {fast : Submodule ℚ F.AssociatedGraded}
  {basis : Basis η ℝ (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ fast))}
  {lift : (F.AssociatedGraded ⧸ fast) →ₗ[ℚ] F.AssociatedGraded}
  {Z : F.RealPolynomialSymbolGroup (fullTaggedVariableWeight (X := X) J)}
  {Utag : ∀ j, Submodule ℝ (J j → ℝ)}
  {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)} {N : X → ℕ} {Bphase : ℝ}
  {depth : ℕ} {pTree : ℝ}

local notation "Cstage" => fun n => fullChartStageCountConstant (n + 1) 254

theorem BudgetedBranchTree.card_level_le_forward_prefix
    (A : ℕ) {x : ℝ} (hx : 0 ≤ x) (hd : (Fintype.card η : ℝ) ≤ x)
    (T : BudgetedBranchTree F b ω hF J fast basis lift Z Utag poly N Bphase
      (fun n => preparedFiniteForwardCap A Cstage n x) depth pTree)
    (hsharp : ∀ n, n < depth → ∀ history ∈ T.level n,
      ((T.children n history).card : ℝ) ≤ Real.exp
        (stageBranchLog (Fintype.card η) n (preparedFiniteForwardCap A Cstage n x)
          (preparedFiniteForwardCount A Cstage n x)))
    (n : ℕ) (hn : n ≤ depth) :
    ((T.level n).card : ℝ) ≤ Real.exp (preparedFiniteForwardPrefixLog A Cstage n x) := by
  apply (T.card_level_le_prefix_exp
    (fun j => preparedFiniteForwardCount A Cstage j x) hsharp n hn).trans
  apply Real.exp_le_exp.mpr
  exact Finset.sum_le_sum (fun j _ =>
    preparedFiniteForward_branch_count_log A Cstage j hx hd)

theorem BudgetedBranchTree.card_reached_type_le_forward_prefix
    (A : ℕ) {x : ℝ} (hx : 0 ≤ x) (hd : (Fintype.card η : ℝ) ≤ x)
    (T : BudgetedBranchTree F b ω hF J fast basis lift Z Utag poly N Bphase
      (fun n => preparedFiniteForwardCap A Cstage n x) depth pTree)
    (hsharp : ∀ n, n < depth → ∀ history ∈ T.level n,
      ((T.children n history).card : ℝ) ≤ Real.exp
        (stageBranchLog (Fintype.card η) n (preparedFiniteForwardCap A Cstage n x)
          (preparedFiniteForwardCount A Cstage n x)))
    (n : ℕ) (hn : n ≤ depth) :
    (Fintype.card {history // history ∈ T.level n} : ℝ) ≤
      Real.exp (preparedFiniteForwardPrefixLog A Cstage n x) := by
  simpa only [Fintype.card_coe] using T.card_level_le_forward_prefix A hx hd hsharp n hn

end Erdos3.NilpotentLieFiltration.CertifiedFullChartFiniteHistory

end

section

namespace Erdos3.NilpotentLieFiltration.CertifiedFullChartFiniteHistory
open Module VectorPolynomial
open scoped TensorProduct Classical BigOperators

attribute [local irreducible] FullChartAdmissibleStageCorrection
  realSymbolGradeEvaluation restrictedMajorCorrection outer fullChartStageCountConstant

variable {m : ℕ} {X : Type} [Fintype X] {ι L η : Type*}
  [LieRing L] [LieAlgebra ℚ L] [Fintype η] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
  (J : Fin m → Type) [∀ j, Fintype (J j)]
  (fast : Submodule ℚ F.AssociatedGraded)
  (basis : Basis η ℝ (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ fast)))
  (lift : (F.AssociatedGraded ⧸ fast) →ₗ[ℚ] F.AssociatedGraded)
  (Z : F.RealPolynomialSymbolGroup (fullTaggedVariableWeight (X := X) J))
  (Utag : ∀ j, Submodule ℝ (J j → ℝ))
  (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)) (N : X → ℕ)

local notation "countConstants" => (fun n => fullChartStageCountConstant (n + 1) 254)

variable (depth scheduleExponent : ℕ) (x : ℝ)
    (hx : 0 ≤ x)
    (hX : (Fintype.card X : ℝ) ≤ x) (hm : (m : ℝ) ≤ x)
    (hJ : (Fintype.card (Σ j, J j) : ℝ) ≤ x)
    (hη : (Fintype.card η : ℝ) ≤ x)
    (hblocks : ((depth * (Fintype.card η * m) : ℕ) : ℝ) ≤ x)
    (hpoly : ∀ j ex, ex ≠ 0 → coefficients (poly j) ex ∈ Utag j)
    (hN : ∀ i, 1 ≤ N i)

local notation "cap" => fun n => preparedFiniteForwardCap scheduleExponent countConstants n x
local notation "cumulative" => fun n => preparedFiniteForwardCumulative scheduleExponent countConstants n x
local notation "count" => fun n => preparedFiniteForwardCount scheduleExponent countConstants n x
local notation "storage" => preparedFiniteForwardParameter scheduleExponent countConstants depth x
local notation "Tree" => BudgetedBranchTree F b ω hF J fast basis lift Z Utag poly N
  (cumulative depth) cap depth storage

include hx hX hm hJ hη hblocks hpoly hN

theorem exists_early_forward_branch_tree :
    ∃ T : Tree,
      (∀ n, n < depth → ∀ history ∈ T.level n,
        ((T.children n history).card : ℝ) ≤
          Real.exp (stageBranchLog (Fintype.card η) n (cap n) (count n))) ∧
      (∀ n, n ≤ depth → ((T.level n).card : ℝ) ≤
        Real.exp (preparedFiniteForwardPrefixLog scheduleExponent countConstants n x)) := by
  have hstorage0 := preparedFiniteForwardParameter_nonneg scheduleExponent countConstants depth hx
  have hstorage := (preparedFiniteForward_prefix_bounds scheduleExponent countConstants depth hx).1.2
  have hxtoStorage := le_preparedFiniteForwardParameter scheduleExponent countConstants depth hx
  have hxtoCount (n : ℕ) : x ≤ count n :=
    le_preparedFiniteForwardCount scheduleExponent countConstants n hx
  have hcountTree (n : ℕ) (hn : n < depth) : count n ≤ storage :=
    preparedFiniteForwardCount_le_parameter scheduleExponent countConstants hx hn
  obtain ⟨T, hsharp⟩ := exists_prefix_counted_budgeted_branch_tree
    (F := F) (b := b) (ω := ω) (hF := hF) (J := J)
    (fast := fast) (basis := basis) (lift := lift) (Z := Z)
    depth cap cumulative count storage hstorage0 hstorage
    (fun _ hn => preparedFiniteForwardCap_le_cumulative scheduleExponent countConstants hx hn)
    (fun n _ => preparedFiniteForwardCumulative_le_succ scheduleExponent countConstants n hx)
    (fun n _ => preparedFiniteForwardCap_le_cumulative_succ scheduleExponent countConstants n hx)
    (fun n _ => preparedFiniteForwardCount_nonneg scheduleExponent countConstants n hx)
    (fun n _ => ((preparedFiniteForward_prefix_bounds scheduleExponent countConstants n hx).1.2).trans
      (preparedFiniteForwardParameter_le_count scheduleExponent countConstants n hx))
    (fun n _ => preparedFiniteForwardCap_le_count scheduleExponent countConstants n hx)
    hcountTree (hX.trans hxtoStorage) (hm.trans hxtoStorage) (hJ.trans hxtoStorage)
    (hη.trans hxtoStorage) (hblocks.trans hxtoStorage)
    (fun n _ => hX.trans (hxtoCount n)) (fun n _ => hm.trans (hxtoCount n))
    (fun n _ => hJ.trans (hxtoCount n)) (fun n _ => hη.trans (hxtoCount n))
    (fun n hn => (Nat.cast_le.mpr (Nat.mul_le_mul_right (Fintype.card η * m)
      (Nat.succ_le_of_lt hn))).trans (hblocks.trans (hxtoCount n))) hpoly hN
  exact ⟨T, hsharp, fun n hn =>
    T.card_level_le_forward_prefix scheduleExponent hx hη hsharp n hn⟩

noncomputable def earlyForwardBranchTree : Tree :=
  Classical.choose (exists_early_forward_branch_tree F b ω hF J fast basis lift Z Utag poly N
    depth scheduleExponent x hx hX hm hJ hη hblocks hpoly hN)

local notation "earlyTree" => earlyForwardBranchTree F b ω hF J fast basis lift Z Utag poly N
  depth scheduleExponent x hx hX hm hJ hη hblocks hpoly hN

theorem earlyForwardBranchTree_sharp (n : ℕ) (hn : n < depth)
    (history) (hmem : history ∈ (earlyTree).level n) :
    (((earlyTree).children n history).card : ℝ) ≤
      Real.exp (stageBranchLog (Fintype.card η) n (cap n) (count n)) :=
  (Classical.choose_spec (exists_early_forward_branch_tree F b ω hF J fast basis lift Z Utag poly N
    depth scheduleExponent x hx hX hm hJ hη hblocks hpoly hN)).1 n hn history hmem

theorem earlyForwardBranchTree_card_level (n : ℕ) (hn : n ≤ depth) :
    (((earlyTree).level n).card : ℝ) ≤
      Real.exp (preparedFiniteForwardPrefixLog scheduleExponent countConstants n x) :=
  (Classical.choose_spec (exists_early_forward_branch_tree F b ω hF J fast basis lift Z Utag poly N
    depth scheduleExponent x hx hX hm hJ hη hblocks hpoly hN)).2 n hn

noncomputable abbrev earlyForwardReached (n : ℕ) :=
  {history // history ∈ (earlyTree).level n}

theorem earlyForwardReached_card (n : ℕ) (hn : n ≤ depth) :
    (Fintype.card (earlyForwardReached F b ω hF J fast basis lift Z Utag poly N
      depth scheduleExponent x hx hX hm hJ hη hblocks hpoly hN n) : ℝ) ≤
      Real.exp (preparedFiniteForwardPrefixLog scheduleExponent countConstants n x) := by
  simpa only [earlyForwardReached, Fintype.card_coe] using
    earlyForwardBranchTree_card_level F b ω hF J fast basis lift Z Utag poly N
      depth scheduleExponent x hx hX hm hJ hη hblocks hpoly hN n hn

noncomputable abbrev earlyForwardBranches (stage : Fin (depth + 1)) :=
  earlyForwardReached F b ω hF J fast basis lift Z Utag poly N
    depth scheduleExponent x hx hX hm hJ hη hblocks hpoly hN stage.val

theorem earlyForwardBranches_card (stage : Fin (depth + 1)) :
    (Fintype.card (earlyForwardBranches F b ω hF J fast basis lift Z Utag poly N
      depth scheduleExponent x hx hX hm hJ hη hblocks hpoly hN stage) : ℝ) ≤
      Real.exp (preparedFiniteForwardPrefixLog scheduleExponent countConstants stage.val x) :=
  earlyForwardReached_card F b ω hF J fast basis lift Z Utag poly N
    depth scheduleExponent x hx hX hm hJ hη hblocks hpoly hN stage.val
    (Nat.le_of_lt_succ stage.isLt)

end Erdos3.NilpotentLieFiltration.CertifiedFullChartFiniteHistory

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.FullTaggedProjectionPolynomial
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open _root_.MvPolynomial _root_.OAI.MvPolynomial
open scoped BigOperators Classical

variable {X J : Type*} [Fintype J]

theorem linearMap_pi_apply_eq_sum
    (P : (J → ℝ) →ₗ[ℝ] (J → ℝ)) (x : J → ℝ) (i : J) :
    P x i = ∑ a : J, P (Pi.single a 1) i * x a := by
  have hsum : ∑ a : J, x a • Pi.single a (1 : ℝ) = x := by
    ext a
    simp [Pi.smul_apply, Pi.single_apply]
  conv_lhs => rw [← hsum, map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro a _
  exact mul_comm _ _

theorem sum_projection_coordinate_eq
    (P : (J → ℝ) →ₗ[ℝ] (J → ℝ)) (U : Submodule ℝ (J → ℝ))
    (hP : ∀ x, x ∈ U → P x = x)
    (poly : VectorPolynomial X ℝ (J → ℝ))
    (hm : ∀ α, coefficients poly α ∈ U) (i : J) :
    (∑ a : J, P (Pi.single a 1) i •
      coordinate (LinearMap.proj a : (J → ℝ) →ₗ[ℝ] ℝ).toAddMonoidHom poly) =
      coordinate (LinearMap.proj i : (J → ℝ) →ₗ[ℝ] ℝ).toAddMonoidHom poly := by
  ext α
  simp only [coeff_sum, coeff_smul, coeff_coordinate, LinearMap.toAddMonoidHom_coe,
    LinearMap.proj_apply, smul_eq_mul]
  rw [← linearMap_pi_apply_eq_sum, hP _ (hm α)]

theorem sum_projection_C_eq
    (P : (J → ℝ) →ₗ[ℝ] (J → ℝ)) (U : Submodule ℝ (J → ℝ))
    (hP : ∀ x, x ∈ U → P x = x) (c : J → ℝ) (hc : c ∈ U) (i : J) :
    (∑ a : J, P (Pi.single a 1) i • C (c a) : MvPolynomial X ℝ) = C (c i) := by
  simp only [smul_eq_C_mul, ← C_mul, ← map_sum]
  rw [← linearMap_pi_apply_eq_sum, hP _ hc]

theorem sum_projection_coordinate_sub_C_eq
    (P : (J → ℝ) →ₗ[ℝ] (J → ℝ)) (U : Submodule ℝ (J → ℝ))
    (hP : ∀ x, x ∈ U → P x = x)
    (poly : VectorPolynomial X ℝ (J → ℝ))
    (hm : ∀ α, coefficients poly α ∈ U)
    (c : J → ℝ) (hc : c ∈ U) (i : J) :
    (∑ a : J, P (Pi.single a 1) i •
      (coordinate (LinearMap.proj a : (J → ℝ) →ₗ[ℝ] ℝ).toAddMonoidHom poly - C (c a))) =
      coordinate (LinearMap.proj i : (J → ℝ) →ₗ[ℝ] ℝ).toAddMonoidHom poly - C (c i) := by
  simp only [smul_sub, Finset.sum_sub_distrib]
  rw [sum_projection_coordinate_eq P U hP poly hm i, sum_projection_C_eq P U hP c hc i]

theorem sum_projection_remainder_eq
    {K : Type*}
    (P : (J → ℝ) →ₗ[ℝ] (J → ℝ)) (U : Submodule ℝ (J → ℝ))
    (hP : ∀ x, x ∈ U → P x = x)
    (poly : VectorPolynomial X ℝ (J → ℝ))
    (hm : ∀ α, coefficients poly α ∈ U)
    (c : J → ℝ) (hc : c ∈ U)
    (spatial : X → MvPolynomial K ℝ) (tag error : J → MvPolynomial K ℝ)
    (heq : ∀ a, aeval spatial
      (coordinate (LinearMap.proj a : (J → ℝ) →ₗ[ℝ] ℝ).toAddMonoidHom poly) - C (c a) =
        error a + tag a) (i : J) :
    (∑ a : J, P (Pi.single a 1) i • tag a) -
        aeval spatial
          (coordinate (LinearMap.proj i : (J → ℝ) →ₗ[ℝ] ℝ).toAddMonoidHom poly - C (c i)) =
      -(∑ a : J, P (Pi.single a 1) i • error a) := by
  have hcenter := congrArg (aeval spatial)
    (sum_projection_coordinate_sub_C_eq P U hP poly hm c hc i)
  simp only [map_sum, map_smul, map_sub, aeval_C, MvPolynomial.algebraMap_eq] at hcenter
  simp_rw [heq, smul_add] at hcenter
  rw [Finset.sum_add_distrib] at hcenter
  rw [map_sub, aeval_C, MvPolynomial.algebraMap_eq, heq i, ← hcenter]
  abel

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.CommonRefilteredGlobalMarkedFamilyReset
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration
open Module VectorPolynomial
open scoped TensorProduct

theorem exists_common_refiltered_terminal_native_reset (s a : ℕ) :
    ∃ Ccompare Cf Cnative : ℕ, 2 ≤ Ccompare ∧ 2 ≤ Cf ∧ 2 ≤ Cnative ∧
    ∀ {σ ι κ ξ μ χ L M : Type*} [Fintype σ] [Fintype ι] [Fintype κ]
      [Fintype ξ] [Fintype μ] [Fintype χ]
      [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
      (F : NilpotentLieFiltration L s) (G : NilpotentLieFiltration M s)
      (φ : L →ₗ⁅ℚ⁆ M) (hφ : ∀ j, ∀ x ∈ F.layer j, φ x ∈ G.layer j)
      (b : Basis ι ℚ L) (ω : ι → ℕ)
      (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
      (c : Basis κ ℚ M) (ν : κ → ℕ)
      (hG : ∀ j, G.layer j = Submodule.span ℚ (c '' {i | j ≤ ν i})),
      (∀ j, ∀ y ∈ G.layer j, ∃ x ∈ F.layer j, φ x = y) →
    ∀ (bk : Basis ξ ℚ (LinearMap.ker φ.toLinearMap))
      (W : LieSubalgebra ℚ F.AssociatedGraded) (v : μ → F.AssociatedGraded),
      BasisGradedSubmodule (F.associatedGradedBasis b ω hF) ω W.toSubmodule →
      Submodule.span ℚ (Set.range v) = W.toSubmodule →
    ∀ (vg : χ → G.PolynomialSymbol (fun _ : σ => 1)),
      Submodule.span ℚ (Set.range vg) =
        (G.symbolPointwiseSubalgebra c ν hG (fun _ : σ => 1)
          (W.map (F.associatedGradedMap G φ hφ))).toSubmodule →
    ∀ [Fintype (SymbolBasisIndex (fun _ : σ => 1) ω)]
      [Fintype (SymbolBasisIndex (fun _ : σ => 1) ν)]
      (H l : ℕ) (pMap pNative : ℝ), 1 ≤ H → 0 < l → 0 ≤ pMap → 0 ≤ pNative →
      (Fintype.card (SymbolBasisIndex (fun _ : σ => 1) ω) : ℝ) ≤ pMap →
      (Fintype.card (SymbolBasisIndex (fun _ : σ => 1) ν) : ℝ) ≤ pMap →
      (H : ℝ) ≤ Real.exp pMap → (l : ℝ) ≤ Real.exp pMap →
      Real.exp ((pMap + 2) ^ 4) ≤ Real.exp pNative →
      (Fintype.card ι : ℝ) ≤ pNative → (Fintype.card κ : ℝ) ≤ pNative →
      (Fintype.card ξ : ℝ) ≤ pNative → (Fintype.card μ : ℝ) ≤ pNative →
      (Fintype.card χ : ℝ) ≤ pNative → (Fintype.card σ : ℝ) ≤ pNative →
      (H : ℝ) ≤ Real.exp pNative →
      (∀ i j k, RationalHeightLE (b.repr ⁅b i, b j⁆ k) H) →
      (∀ i j k, RationalHeightLE (c.repr ⁅c i, c j⁆ k) H) →
      (∀ i j, RationalHeightLE (b.repr (bk j : L) i) H) →
      (∀ k i, RationalHeightLE (c.repr (φ (b i)) k) H) →
      (∀ j i, RationalHeightLE ((F.associatedGradedBasis b ω hF).repr (v j) i) H) →
      (∀ i z, RationalHeightLE
        ((G.polynomialSymbolBasis c ν hG (fun _ : σ => 1)).repr (vg i) z) H) →
    ∃ mMap m : ℕ, 0 < mMap ∧ (mMap : ℝ) ≤ Real.exp ((pMap + 2) ^ 4) ∧
      l ∣ mMap ∧ 0 < m ∧
      (m : ℝ) ≤ Real.exp ((markedNativeLiftInput
        (fullMarkedNativeInput s a Cf pNative) + Cnative) ^ Cnative) ∧ mMap ∣ m ∧
    ∀ (side : σ → ℝ), (∀ i, Real.exp ((pNative + Ccompare) ^ Ccompare) ≤ side i) →
    ∀ (q : ℝ), Real.exp q ≤ Real.exp ((pNative + 2) ^ a) →
      Real.exp ((pMap + 2) ^ 3 + q) ≤ Real.exp ((pNative + 2) ^ a) →
    ∀ X EF RF : (G.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group,
      G.PolynomialSlowBound c (fun _ : σ => 1) side (Real.exp ((pNative + 2) ^ a)) EF →
      G.PolynomialRationalGrid c (fun _ : σ => 1) mMap RF →
      (G.realPolynomialSymbolHom c ν hG (fun _ : σ => 1) (EF⁻¹ * X * RF⁻¹)).coord ∈
        realificationLieSubalgebra (G.symbolPointwiseSubalgebra c ν hG (fun _ : σ => 1)
          (W.map (F.associatedGradedMap G φ hφ))) →
      coefficients ((EF⁻¹ * X * RF⁻¹).coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] M)) 0 ∈
        G.realGradedRefiltrationLayer (W.map (F.associatedGradedMap G φ hφ)) 1 →
    ∀ g : (F.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group,
      F.realPolynomialGroupMap G φ hφ (fun _ : σ => 1) g = X →
      F.HasCommonRefilteredOrbitFactors b ω hF side q l W g →
    ∃ (e middle r : (F.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group)
      (native : (F.gradedRefiltration W).realification.PolynomialOrbit (fun _ : σ => 1)),
      e * middle * r = g ∧
      F.realPolynomialGroupMap G φ hφ (fun _ : σ => 1) e = EF ∧
      F.realPolynomialGroupMap G φ hφ (fun _ : σ => 1) r = RF ∧
      F.realPolynomialGroupMap G φ hφ (fun _ : σ => 1) middle = EF⁻¹ * X * RF⁻¹ ∧
      F.PolynomialSlowBound b (fun _ : σ => 1) side
        (Real.exp ((markedNativeLiftInput (fullMarkedNativeInput s a Cf pNative) + Cnative) ^ Cnative)) e ∧
      F.PolynomialRationalGrid b (fun _ : σ => 1) m r ∧
      VectorPolynomial.map
        (realLieHomToRat (realificationLieHom (F.gradedRefiltrationSubalgebra W).incl)).toLinearMap
        native.log = (middle.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) ∧
      ∀ t : σ → ℝ, NilpotentLieBCHGroup.realificationMap
        (hnil := (F.gradedRefiltration W).lowerCentralSeries_eq_bot)
        (hM := F.lowerCentralSeries_eq_bot) (F.gradedRefiltrationSubalgebra W).incl
        ((F.gradedRefiltration W).realification.polynomialOrbitRealEval (fun _ : σ => 1) t native) =
          F.adaptedPolynomialRealValueHom (fun _ : σ => 1) t middle := by
  obtain ⟨Ccompare, hCcompare, hcompare⟩ := exists_common_refiltered_terminal_discrepancies s a
  obtain ⟨Cf, Cnative, hCf, hCnative, hnative⟩ :=
    exists_controlled_prescribed_marked_native_factorizations s a
  refine ⟨Ccompare, Cf, Cnative, hCcompare, hCf, hCnative, ?_⟩
  intro σ ι κ ξ μ χ L M _ _ _ _ _ _ _ _ _ _ F G φ hφ b ω hF c ν hG hsurj
    bk W v hW hvspan vg hvgspan _ _ H l pMap pNative hH hl hpMap hpNative
    hsrc htgt hHmap hlmap hmabsorb hι hκ hξ hμ hχ hσ hHp hb hc hkernel hentries hv hvg
  obtain ⟨mMap, hmMap, hmMapBound, hlmMap, hdiscrepancy⟩ :=
    hcompare (χ := χ) F G b ω hF c ν hG φ hφ H l pMap hH hl hpMap hentries hsrc htgt hHmap hlmap
  obtain ⟨m, hm, hmp, hmMapm, hreset⟩ := hnative F G φ hφ b ω hF c ν hG
    (fun _ : σ => 1) (fun _ => Nat.zero_lt_one) hsurj bk W v hW hvspan H mMap pNative
    hH hmMap hpNative hι hκ hξ hμ hσ hHp (hmMapBound.trans hmabsorb)
    hb hc hkernel hentries hv
  refine ⟨mMap, m, hmMap, hmMapBound, hlmMap, hm, hmp, hmMapm, ?_⟩
  intro side hside q hq hmapslow X EF RF hEF hRF hterminal hconstant g hg hfactor
  have hsidePos : ∀ i, 0 < side i := fun i => (Real.exp_pos _).trans_le (hside i)
  obtain ⟨E, P, R, hprod, hP, hE, hR, hdiff⟩ :=
    hdiscrepancy H pNative hH hpNative hκ hσ hχ hHp hmabsorb hc
      side hside q hmapslow W vg hvgspan hvg g hfactor
  have hterminal' :
      ((G.realPolynomialSymbolHom c ν hG (fun _ : σ => 1) EF)⁻¹ *
        G.realPolynomialSymbolHom c ν hG (fun _ : σ => 1)
          (F.realPolynomialGroupMap G φ hφ (fun _ : σ => 1) g) *
        (G.realPolynomialSymbolHom c ν hG (fun _ : σ => 1) RF)⁻¹).coord ∈
        realificationLieSubalgebra (G.symbolPointwiseSubalgebra c ν hG (fun _ : σ => 1)
          (W.map (F.associatedGradedMap G φ hφ))) := by
    simpa only [map_mul, map_inv, hg] using hterminal
  obtain ⟨hleft, hright⟩ := hdiff _ _ hterminal'
    (G.polynomialSlowBound_symbol c ν hG (fun _ : σ => 1) side _ EF hEF)
    (G.polynomialRationalGrid_symbol c ν hG (fun _ : σ => 1) mMap RF hRF)
  exact hreset side hsidePos X EF RF hEF hRF hconstant g hg E P R hprod hP
    (F.symbolSlowBound_mono b ω hF (fun _ : σ => 1) side hsidePos hq E hE)
    (F.symbolRationalGrid_mono b ω hF (fun _ : σ => 1) hl hlmMap R hR) hleft hright

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration
open Module VectorPolynomial _root_.MvPolynomial _root_.OAI.MvPolynomial
open scoped TensorProduct

attribute [local irreducible] weightedAdaptedRealChartHom realPolynomialSymbolHom
  symbolPointwiseSubalgebra realificationLieSubalgebra

theorem exists_common_refiltered_globalMarked_native_reset (s a : ℕ) :
    ∃ Ccompare Cf Cnative : ℕ, 2 ≤ Ccompare ∧ 2 ≤ Cf ∧ 2 ≤ Cnative ∧
    ∀ {σ ι κ ξ μ χ L M : Type*} [Fintype σ] [Fintype ι] [Fintype κ]
      [Fintype ξ] [Fintype μ] [Fintype χ]
      [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
      (F : NilpotentLieFiltration L s) (G : NilpotentLieFiltration M s)
      (φ : L →ₗ⁅ℚ⁆ M) (hφ : ∀ j, ∀ x ∈ F.layer j, φ x ∈ G.layer j)
      (b : Basis ι ℚ L) (ω : ι → ℕ)
      (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
      (c : Basis κ ℚ M) (ν : κ → ℕ)
      (hG : ∀ j, G.layer j = Submodule.span ℚ (c '' {i | j ≤ ν i})),
      (∀ j, ∀ y ∈ G.layer j, ∃ x ∈ F.layer j, φ x = y) →
    ∀ (bk : Basis ξ ℚ (LinearMap.ker φ.toLinearMap))
      (W : LieSubalgebra ℚ F.AssociatedGraded) (v : μ → F.AssociatedGraded),
      BasisGradedSubmodule (F.associatedGradedBasis b ω hF) ω W.toSubmodule →
      Submodule.span ℚ (Set.range v) = W.toSubmodule →
    ∀ (vg : χ → G.PolynomialSymbol (fun _ : σ => 1)),
      Submodule.span ℚ (Set.range vg) =
        (G.symbolPointwiseSubalgebra c ν hG (fun _ : σ => 1)
          (W.map (F.associatedGradedMap G φ hφ))).toSubmodule →
    ∀ [Fintype (SymbolBasisIndex (fun _ : σ => 1) ω)]
      [Fintype (SymbolBasisIndex (fun _ : σ => 1) ν)]
      (H l : ℕ) (pMap pNative : ℝ), 1 ≤ H → 0 < l → 0 ≤ pMap → 0 ≤ pNative →
      (Fintype.card (SymbolBasisIndex (fun _ : σ => 1) ω) : ℝ) ≤ pMap →
      (Fintype.card (SymbolBasisIndex (fun _ : σ => 1) ν) : ℝ) ≤ pMap →
      (H : ℝ) ≤ Real.exp pMap → (l : ℝ) ≤ Real.exp pMap →
      Real.exp ((pMap + 2) ^ 4) ≤ Real.exp pNative →
      (Fintype.card ι : ℝ) ≤ pNative → (Fintype.card κ : ℝ) ≤ pNative →
      (Fintype.card ξ : ℝ) ≤ pNative → (Fintype.card μ : ℝ) ≤ pNative →
      (Fintype.card χ : ℝ) ≤ pNative → (Fintype.card σ : ℝ) ≤ pNative →
      (H : ℝ) ≤ Real.exp pNative →
      (∀ i j k, RationalHeightLE (b.repr ⁅b i, b j⁆ k) H) →
      (∀ i j k, RationalHeightLE (c.repr ⁅c i, c j⁆ k) H) →
      (∀ i j, RationalHeightLE (b.repr (bk j : L) i) H) →
      (∀ k i, RationalHeightLE (c.repr (φ (b i)) k) H) →
      (∀ j i, RationalHeightLE ((F.associatedGradedBasis b ω hF).repr (v j) i) H) →
      (∀ i z, RationalHeightLE
        ((G.polynomialSymbolBasis c ν hG (fun _ : σ => 1)).repr (vg i) z) H) →
    ∃ mMap m : ℕ, 0 < mMap ∧ (mMap : ℝ) ≤ Real.exp ((pMap + 2) ^ 4) ∧
      l ∣ mMap ∧ 0 < m ∧
      (m : ℝ) ≤ Real.exp ((markedNativeLiftInput
        (fullMarkedNativeInput s a Cf pNative) + Cnative) ^ Cnative) ∧ mMap ∣ m ∧
    ∀ (side : σ → ℝ), (∀ i, Real.exp ((pNative + Ccompare) ^ Ccompare) ≤ side i) →
    ∀ (q : ℝ), Real.exp q ≤ Real.exp ((pNative + 2) ^ a) →
      Real.exp ((pMap + 2) ^ 3 + q) ≤ Real.exp ((pNative + 2) ^ a) →
    ∀ {α : Type*} (w : α → ℕ) (β : α → MvPolynomial α ℝ)
      (hβ : ∀ i, β i ∈ weightedSupportLE w (w i))
      (marked : (G.realification.adaptedPolynomialFiltration w).Group)
      (E R : G.RealPolynomialSymbolGroup w)
      (A : GlobalMarkedNativeFactors G c ν hG w
        (W.map (F.associatedGradedMap G φ hφ))
        (G.weightedAdaptedRealChartHom w w β hβ marked) E R)
      (γ : α → MvPolynomial σ ℤ)
      (hγ : ∀ i, MvPolynomial.map (Int.castRingHom ℝ) (γ i) ∈
        weightedSupportLE (fun _ : σ => 1) (w i)),
      (∀ t : σ → ℝ,
        (fun i => MvPolynomial.eval
          (fun j => MvPolynomial.eval t (MvPolynomial.map (Int.castRingHom ℝ) (γ j))) (β i)) =
        (fun i => MvPolynomial.eval t (MvPolynomial.map (Int.castRingHom ℝ) (γ i)))) →
      G.PolynomialSlowBound c (fun _ : σ => 1) side (Real.exp ((pNative + 2) ^ a))
        (G.weightedAdaptedRealChartHom w (fun _ : σ => 1)
          (fun i => MvPolynomial.map (Int.castRingHom ℝ) (γ i)) hγ A.left) →
      G.PolynomialRationalGrid c w l A.right →
    ∀ g : (F.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group,
      F.realPolynomialGroupMap G φ hφ (fun _ : σ => 1) g =
        G.weightedAdaptedRealChartHom w (fun _ : σ => 1)
          (fun i => MvPolynomial.map (Int.castRingHom ℝ) (γ i)) hγ marked →
      F.HasCommonRefilteredOrbitFactors b ω hF side q l W g →
    ∃ (e middle r : (F.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group)
      (native : (F.gradedRefiltration W).realification.PolynomialOrbit (fun _ : σ => 1)),
      e * middle * r = g ∧
      F.realPolynomialGroupMap G φ hφ (fun _ : σ => 1) e =
        G.weightedAdaptedRealChartHom w (fun _ : σ => 1)
          (fun i => MvPolynomial.map (Int.castRingHom ℝ) (γ i)) hγ A.left ∧
      F.realPolynomialGroupMap G φ hφ (fun _ : σ => 1) r =
        G.weightedAdaptedRealChartHom w (fun _ : σ => 1)
          (fun i => MvPolynomial.map (Int.castRingHom ℝ) (γ i)) hγ A.right ∧
      F.realPolynomialGroupMap G φ hφ (fun _ : σ => 1) middle =
        G.weightedAdaptedRealChartHom w (fun _ : σ => 1)
          (fun i => MvPolynomial.map (Int.castRingHom ℝ) (γ i)) hγ A.middle ∧
      F.PolynomialSlowBound b (fun _ : σ => 1) side
        (Real.exp ((markedNativeLiftInput (fullMarkedNativeInput s a Cf pNative) + Cnative) ^ Cnative)) e ∧
      F.PolynomialRationalGrid b (fun _ : σ => 1) m r ∧
      VectorPolynomial.map
        (realLieHomToRat (realificationLieHom (F.gradedRefiltrationSubalgebra W).incl)).toLinearMap
        native.log = (middle.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) ∧
      ∀ t : σ → ℝ, NilpotentLieBCHGroup.realificationMap
        (hnil := (F.gradedRefiltration W).lowerCentralSeries_eq_bot)
        (hM := F.lowerCentralSeries_eq_bot) (F.gradedRefiltrationSubalgebra W).incl
        ((F.gradedRefiltration W).realification.polynomialOrbitRealEval (fun _ : σ => 1) t native) =
          F.adaptedPolynomialRealValueHom (fun _ : σ => 1) t middle := by
  obtain ⟨Ccompare, Cf, Cnative, hCcompare, hCf, hCnative, hreset⟩ :=
    exists_common_refiltered_terminal_native_reset s a
  refine ⟨Ccompare, Cf, Cnative, hCcompare, hCf, hCnative, ?_⟩
  intro σ ι κ ξ μ χ L M _ _ _ _ _ _ _ _ _ _ F G φ hφ b ω hF c ν hG hsurj
    bk W v hW hvspan vg hvgspan _ _ H l pMap pNative hH hl hpMap hpNative
    hsrc htgt hHmap hlmap hmabsorb hι hκ hξ hμ hχ hσ hHp hb hc hkernel hentries hv hvg
  obtain ⟨mMap, m, hmMap, hmMapBound, hlmMap, hm, hmp, hmMapm, hrun⟩ :=
    hreset F G φ hφ b ω hF c ν hG hsurj bk W v hW hvspan vg hvgspan
      H l pMap pNative hH hl hpMap hpNative hsrc htgt hHmap hlmap hmabsorb
      hι hκ hξ hμ hχ hσ hHp hb hc hkernel hentries hv hvg
  refine ⟨mMap, m, hmMap, hmMapBound, hlmMap, hm, hmp, hmMapm, ?_⟩
  intro side hside q hq hmapslow α w β hβ marked E R A γ hγ hfixed hslow hgrid g hg hcommon
  let γR := fun i => MvPolynomial.map (Int.castRingHom ℝ) (γ i)
  let pull := G.weightedAdaptedRealChartHom w (fun _ : σ => 1) γR hγ
  have hlocalGrid : G.PolynomialRationalGrid c (fun _ : σ => 1) mMap (pull A.right) :=
    G.polynomialRationalGrid_of_dvd c (fun _ : σ => 1) hl hlmMap _
      (G.polynomialRationalGrid_integerChart c w (fun _ : σ => 1) γ hγ l A.right hgrid)
  have hconditions := A.fixed_chart_native_conditions γR hγ hfixed
  have hresidual := A.fixed_chart_residual_eq γR hγ hfixed
  obtain ⟨e, middle, r, native, hprod, he, hr, hmid, heSlow, hrGrid, hlog, hvalues⟩ :=
    hrun side hside q hq hmapslow (pull marked) (pull A.left) (pull A.right)
      hslow hlocalGrid hconditions.1 hconditions.2 g hg hcommon
  exact ⟨e, middle, r, native, hprod, he, hr, hmid.trans hresidual,
    heSlow, hrGrid, hlog, hvalues⟩

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial _root_.MvPolynomial _root_.OAI.MvPolynomial
open scoped TensorProduct

attribute [local irreducible] weightedAdaptedRealChartHom realPolynomialSymbolHom
  symbolPointwiseSubalgebra realificationLieSubalgebra PolynomialRationalGrid PolynomialSlowBound

theorem HasCommonRefilteredOrbitFactors.of_dvd
    {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (side : σ → ℝ) (q : ℝ) {l n : ℕ} (hl : 0 < l) (hln : l ∣ n)
    (W : LieSubalgebra ℚ F.AssociatedGraded)
    (g : (F.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group)
    (h : F.HasCommonRefilteredOrbitFactors b ω hF side q l W g) :
    F.HasCommonRefilteredOrbitFactors b ω hF side q n W g := by
  obtain ⟨e, middle, r, hprod, hfast, he, hr, he0, hr0, hmiddle0⟩ := h
  exact ⟨e, middle, r, hprod, hfast, he,
    F.polynomialRationalGrid_of_dvd b (fun _ : σ => 1) hl hln r hr,
    he0, hr0, hmiddle0⟩

theorem exists_common_refiltered_globalMarked_family_reset (s a : ℕ) :
    ∃ Ccompare Cf Cnative : ℕ, 2 ≤ Ccompare ∧ 2 ≤ Cf ∧ 2 ≤ Cnative ∧
    ∀ {σ ι κ ξ μ χ L M : Type*} [Fintype σ] [Fintype ι] [Fintype κ]
      [Fintype ξ] [Fintype μ] [Fintype χ]
      [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
      (F : NilpotentLieFiltration L s) (G : NilpotentLieFiltration M s)
      (φ : L →ₗ⁅ℚ⁆ M) (hφ : ∀ j, ∀ x ∈ F.layer j, φ x ∈ G.layer j)
      (b : Basis ι ℚ L) (ω : ι → ℕ)
      (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
      (c : Basis κ ℚ M) (ν : κ → ℕ)
      (hG : ∀ j, G.layer j = Submodule.span ℚ (c '' {i | j ≤ ν i})),
      (∀ j, ∀ y ∈ G.layer j, ∃ x ∈ F.layer j, φ x = y) →
    ∀ (bk : Basis ξ ℚ (LinearMap.ker φ.toLinearMap))
      (W : LieSubalgebra ℚ F.AssociatedGraded) (v : μ → F.AssociatedGraded),
      BasisGradedSubmodule (F.associatedGradedBasis b ω hF) ω W.toSubmodule →
      Submodule.span ℚ (Set.range v) = W.toSubmodule →
    ∀ (vg : χ → G.PolynomialSymbol (fun _ : σ => 1)),
      Submodule.span ℚ (Set.range vg) =
        (G.symbolPointwiseSubalgebra c ν hG (fun _ : σ => 1)
          (W.map (F.associatedGradedMap G φ hφ))).toSubmodule →
    ∀ [Fintype (SymbolBasisIndex (fun _ : σ => 1) ω)]
      [Fintype (SymbolBasisIndex (fun _ : σ => 1) ν)]
      (H l nFinal : ℕ) (pMap pNative : ℝ),
      1 ≤ H → 0 < l → 0 < nFinal → 0 ≤ pMap → 0 ≤ pNative →
      (Fintype.card (SymbolBasisIndex (fun _ : σ => 1) ω) : ℝ) ≤ pMap →
      (Fintype.card (SymbolBasisIndex (fun _ : σ => 1) ν) : ℝ) ≤ pMap →
      (H : ℝ) ≤ Real.exp pMap → ((l * nFinal : ℕ) : ℝ) ≤ Real.exp pMap →
      Real.exp ((pMap + 2) ^ 4) ≤ Real.exp pNative →
      (Fintype.card ι : ℝ) ≤ pNative → (Fintype.card κ : ℝ) ≤ pNative →
      (Fintype.card ξ : ℝ) ≤ pNative → (Fintype.card μ : ℝ) ≤ pNative →
      (Fintype.card χ : ℝ) ≤ pNative → (Fintype.card σ : ℝ) ≤ pNative →
      (H : ℝ) ≤ Real.exp pNative →
      (∀ i j k, RationalHeightLE (b.repr ⁅b i, b j⁆ k) H) →
      (∀ i j k, RationalHeightLE (c.repr ⁅c i, c j⁆ k) H) →
      (∀ i j, RationalHeightLE (b.repr (bk j : L) i) H) →
      (∀ k i, RationalHeightLE (c.repr (φ (b i)) k) H) →
      (∀ j i, RationalHeightLE ((F.associatedGradedBasis b ω hF).repr (v j) i) H) →
      (∀ i z, RationalHeightLE
        ((G.polynomialSymbolBasis c ν hG (fun _ : σ => 1)).repr (vg i) z) H) →
    ∃ mMap m : ℕ, 0 < mMap ∧ (mMap : ℝ) ≤ Real.exp ((pMap + 2) ^ 4) ∧
      l * nFinal ∣ mMap ∧ 0 < m ∧
      (m : ℝ) ≤ Real.exp ((markedNativeLiftInput
        (fullMarkedNativeInput s a Cf pNative) + Cnative) ^ Cnative) ∧ mMap ∣ m ∧
    ∀ {Ω α : Type*} (w : α → ℕ) (β : α → MvPolynomial α ℝ)
      (hβ : ∀ i, β i ∈ weightedSupportLE w (w i))
      (marked : (G.realification.adaptedPolynomialFiltration w).Group)
      (E R : G.RealPolynomialSymbolGroup w)
      (A : GlobalMarkedNativeFactors G c ν hG w
        (W.map (F.associatedGradedMap G φ hφ))
        (G.weightedAdaptedRealChartHom w w β hβ marked) E R),
      G.PolynomialRationalGrid c w nFinal A.right →
    ∀ (side : Ω → σ → ℝ) (q : Ω → ℝ)
      (γ : Ω → α → MvPolynomial σ ℤ)
      (hγ : ∀ z i, MvPolynomial.map (Int.castRingHom ℝ) (γ z i) ∈
        weightedSupportLE (fun _ : σ => 1) (w i)),
      (∀ z i, Real.exp ((pNative + Ccompare) ^ Ccompare) ≤ side z i) →
      (∀ z, Real.exp (q z) ≤ Real.exp ((pNative + 2) ^ a)) →
      (∀ z, Real.exp ((pMap + 2) ^ 3 + q z) ≤ Real.exp ((pNative + 2) ^ a)) →
      (∀ z, ∀ t : σ → ℝ,
        (fun i => MvPolynomial.eval
          (fun j => MvPolynomial.eval t (MvPolynomial.map (Int.castRingHom ℝ) (γ z j))) (β i)) =
        (fun i => MvPolynomial.eval t (MvPolynomial.map (Int.castRingHom ℝ) (γ z i)))) →
      (∀ z, G.PolynomialSlowBound c (fun _ : σ => 1) (side z) (Real.exp ((pNative + 2) ^ a))
        (G.weightedAdaptedRealChartHom w (fun _ : σ => 1)
          (fun i => MvPolynomial.map (Int.castRingHom ℝ) (γ z i)) (hγ z) A.left)) →
    ∀ g : Ω → (F.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group,
      (∀ z, F.realPolynomialGroupMap G φ hφ (fun _ : σ => 1) (g z) =
        G.weightedAdaptedRealChartHom w (fun _ : σ => 1)
          (fun i => MvPolynomial.map (Int.castRingHom ℝ) (γ z i)) (hγ z) marked) →
      (∀ z, F.HasCommonRefilteredOrbitFactors b ω hF (side z) (q z) l W (g z)) →
    ∃ (e middle r : Ω → (F.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group)
      (native : Ω → (F.gradedRefiltration W).realification.PolynomialOrbit (fun _ : σ => 1)),
      ∀ z,
      e z * middle z * r z = g z ∧
      F.realPolynomialGroupMap G φ hφ (fun _ : σ => 1) (e z) =
        G.weightedAdaptedRealChartHom w (fun _ : σ => 1)
          (fun i => MvPolynomial.map (Int.castRingHom ℝ) (γ z i)) (hγ z) A.left ∧
      F.realPolynomialGroupMap G φ hφ (fun _ : σ => 1) (r z) =
        G.weightedAdaptedRealChartHom w (fun _ : σ => 1)
          (fun i => MvPolynomial.map (Int.castRingHom ℝ) (γ z i)) (hγ z) A.right ∧
      F.realPolynomialGroupMap G φ hφ (fun _ : σ => 1) (middle z) =
        G.weightedAdaptedRealChartHom w (fun _ : σ => 1)
          (fun i => MvPolynomial.map (Int.castRingHom ℝ) (γ z i)) (hγ z) A.middle ∧
      F.PolynomialSlowBound b (fun _ : σ => 1) (side z)
        (Real.exp ((markedNativeLiftInput (fullMarkedNativeInput s a Cf pNative) + Cnative) ^ Cnative)) (e z) ∧
      F.PolynomialRationalGrid b (fun _ : σ => 1) m (r z) ∧
      VectorPolynomial.map
        (realLieHomToRat (realificationLieHom (F.gradedRefiltrationSubalgebra W).incl)).toLinearMap
        (native z).log = ((middle z).coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) ∧
      ∀ t : σ → ℝ, NilpotentLieBCHGroup.realificationMap
        (hnil := (F.gradedRefiltration W).lowerCentralSeries_eq_bot)
        (hM := F.lowerCentralSeries_eq_bot) (F.gradedRefiltrationSubalgebra W).incl
        ((F.gradedRefiltration W).realification.polynomialOrbitRealEval (fun _ : σ => 1) t (native z)) =
          F.adaptedPolynomialRealValueHom (fun _ : σ => 1) t (middle z) := by
  obtain ⟨Ccompare, Cf, Cnative, hCcompare, hCf, hCnative, hreset⟩ :=
    exists_common_refiltered_globalMarked_native_reset s a
  refine ⟨Ccompare, Cf, Cnative, hCcompare, hCf, hCnative, ?_⟩
  intro σ ι κ ξ μ χ L M _ _ _ _ _ _ _ _ _ _ F G φ hφ b ω hF c ν hG hsurj
    bk W v hW hvspan vg hvgspan _ _ H l nFinal pMap pNative hH hl hnFinal hpMap hpNative
    hsrc htgt hHmap hlmap hmabsorb hι hκ hξ hμ hχ hσ hHp hb hc hkernel hentries hv hvg
  have hwide : 0 < l * nFinal := Nat.mul_pos hl hnFinal
  obtain ⟨mMap, m, hmMap, hmMapBound, hlmMap, hm, hmp, hmMapm, hrun⟩ :=
    hreset F G φ hφ b ω hF c ν hG hsurj bk W v hW hvspan vg hvgspan
      H (l * nFinal) pMap pNative hH hwide hpMap hpNative hsrc htgt hHmap hlmap hmabsorb
      hι hκ hξ hμ hχ hσ hHp hb hc hkernel hentries hv hvg
  refine ⟨mMap, m, hmMap, hmMapBound, hlmMap, hm, hmp, hmMapm, ?_⟩
  intro Ω α w β hβ marked E R A hgrid side q γ hγ hside hq hmapslow hfixed hslow g hg hcommon
  have hglobalGrid : G.PolynomialRationalGrid c w (l * nFinal) A.right :=
    G.polynomialRationalGrid_of_dvd c w hnFinal (dvd_mul_left nFinal l) A.right hgrid
  have hfamily (z : Ω) := hrun (side z) (hside z) (q z) (hq z) (hmapslow z)
    w β hβ marked E R A (γ z) (hγ z) (hfixed z) (hslow z) hglobalGrid (g z) (hg z)
    (HasCommonRefilteredOrbitFactors.of_dvd F b ω hF (side z) (q z) hl
      (dvd_mul_right l nFinal) W (g z) (hcommon z))
  classical
  choose e middle r native hproperties using hfamily
  exact ⟨e, middle, r, native, hproperties⟩

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.FullTaggedRationalChartGrid
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open _root_.MvPolynomial _root_.OAI.MvPolynomial
open scoped BigOperators Classical Matrix

variable {m : ℕ} {X : Type*} (J : Fin m → Type*) [∀ j, Fintype (J j)]

theorem fullTaggedLinearMapChart_coefficientGrid
    (P : ∀ j, (J j → ℝ) →ₗ[ℝ] (J j → ℝ)) (D : ℕ)
    (hP : ∀ j i a, ∃ z : ℤ, (D : ℝ) * P j (Pi.single a 1) i = (z : ℝ))
    (v : X ⊕ (Σ j, J j)) :
    realPolynomialCoefficientGrid D (fullTaggedLinearMapChart J P v) := by
  cases v with
  | inl x => exact realPolynomialCoefficientGrid_X D _
  | inr v =>
    apply (realPolynomialCoefficientGrid_iff D _).mpr
    change C (D : ℝ) * (∑ a : J v.1, P v.1 (Pi.single a 1) v.2 •
      MvPolynomial.X (Sum.inr ⟨v.1, a⟩ : X ⊕ (Σ j, J j))) ∈
        integralRealPolynomialSubring (X ⊕ (Σ j, J j))
    simp only [smul_eq_C_mul, Finset.mul_sum]
    apply (integralRealPolynomialSubring _).sum_mem
    intro a _
    obtain ⟨z, hz⟩ := hP v.1 v.2 a
    rw [← mul_assoc, ← map_mul, hz]
    exact (integralRealPolynomialSubring _).mul_mem
      (C_int_mem_integralRealPolynomialSubring z) (X_mem_integralRealPolynomialSubring _)

theorem exists_fullTaggedRationalChart_common_grid
    (P : ∀ j, Matrix (J j) (J j) ℚ) (D : Fin m → ℕ)
    (hD : ∀ j, 0 < D j) {B : ℝ} (hDB : ∀ j, (D j : ℝ) ≤ Real.exp B)
    (hclear : ∀ j i a, ∃ z : ℤ, (D j : ℝ) * (P j i a : ℝ) = (z : ℝ)) :
    ∃ d : ℕ, 0 < d ∧ (d : ℝ) ≤ Real.exp ((m : ℝ) * B) ∧
      (∀ j, D j ∣ d) ∧
      ∀ (c : ∀ j, J j → ℝ) (v : X ⊕ (Σ j, J j)),
        realPolynomialCoefficientGrid d
          (weightedHomogeneousComponent (fullTaggedVariableWeight J)
            (fullTaggedVariableWeight J v)
            (fullTaggedAffineMapChart J (fullTaggedRealMatrixProjection J P) c v)) := by
  let d := ∏ j, D j
  have hdiv (j : Fin m) : D j ∣ d := Finset.dvd_prod_of_mem D (Finset.mem_univ j)
  have hd : 0 < d := Finset.prod_pos (fun j _ => hD j)
  have hdB : (d : ℝ) ≤ Real.exp ((m : ℝ) * B) := by
    dsimp only [d]
    rw [Nat.cast_prod]
    calc
      _ ≤ ∏ _j : Fin m, Real.exp B :=
        Finset.prod_le_prod₀ (fun j _ => Nat.cast_nonneg _) (fun j _ => hDB j)
      _ = _ := by simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.exp_nat_mul]
  refine ⟨d, hd, hdB, hdiv, ?_⟩
  intro c v
  rw [fullTaggedAffineMapChart_top]
  apply fullTaggedLinearMapChart_coefficientGrid J (fullTaggedRealMatrixProjection J P) d
  intro j i a
  obtain ⟨z, hz⟩ := hclear j i a
  obtain ⟨k, hk⟩ := hdiv j
  refine ⟨(k : ℤ) * z, ?_⟩
  have hentry : fullTaggedRealMatrixProjection J P j (Pi.single a 1) i = (P j i a : ℝ) := by
    change (Matrix.mulVecLin (fun (i a : J j) => (P j i a : ℝ)))
      (Pi.single a (1 : ℝ)) i = (P j i a : ℝ)
    exact congrFun (Matrix.mulVec_single_one (fun (i a : J j) => (P j i a : ℝ)) a) i
  rw [hentry, hk, Nat.cast_mul, Int.cast_mul, Int.cast_natCast, ← hz]
  ring

end Erdos3.VectorPolynomial

end

end OAI
end

