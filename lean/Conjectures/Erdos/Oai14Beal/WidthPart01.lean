import Conjectures.Erdos.Oai14Beal.ABCPart01
import Conjectures.Erdos.Oai14Beal.Projection
import Conjectures.Erdos.Oai14Beal.Rate
import Conjectures.Erdos.Oai14Beal.SegrePart01
import Conjectures.Erdos.Oai14Beal.WindowPricePart01
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithPlace
import Mathlib.Analysis.BoxIntegral.UnitPartition
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics and check certificates.
-/

/- OAI/NumberTheory/Beal/Width/Sphere.lean -/
section
noncomputable section

namespace OAI.NumberTheory.Beal.Width
open NumberField Module Matrix Filter MeasureTheory Real
open scoped Topology Pointwise Kronecker

section Ellipsoid
variable {ι : Type} [Fintype ι]

private theorem count_convex {s : Set (ι → ℝ)} (hk : IsCompact s) (hc : Convex ℝ s)
    (hz : 0 ∈ s) {L : ℝ} (hL : 0 ≤ L) (hv : L < volume.real s) :
    ∀ᶠ t : ℝ in atTop, ∃ S : Finset (ι → ℤ),
      L * t ^ Fintype.card ι < S.card ∧
        ∀ a ∈ S, (fun i => (a i : ℝ)) ∈ t • s := by
  have hm : ∀ ⦃x y : ℝ⦄, 0 < x → x ≤ y → x • s ⊆ y • s := by
    rintro x y hx hxy _ ⟨u, hu, rfl⟩
    have hy := hx.trans_le hxy
    refine ⟨_, hc.smul_mem_of_zero_mem hz hu
      ⟨div_nonneg hx.le hy.le, (div_le_one hy).mpr hxy⟩, ?_⟩
    simp only [smul_smul, mul_div_cancel₀ _ hy.ne']
  have lim := tendsto_card_div_pow_atTop_volume' s hk.isBounded hk.measurableSet
    (hc.addHaar_frontier _) hm
  filter_upwards [eventually_gt_atTop 0, lim.eventually (lt_mem_nhds hv)] with t ht h
  let A := s ∩ t⁻¹ • (Submodule.span ℤ (Set.range (Pi.basisFun ℝ ι)) : Set (ι → ℝ))
  have ha : L * t ^ Fintype.card ι < Nat.card A := (lt_div_iff₀ (pow_pos ht _)).mp h
  have haf := (Nat.card_pos_iff.mp
    (Nat.cast_pos.mp ((mul_nonneg hL (pow_pos ht _).le).trans_lt ha))).2
  let := Fintype.ofFinite A
  have key (x : A) (i : ι) : ∃ n : ℤ, (n : ℝ) = (t • x.1) i := by
    have hx := (Set.mem_inv_smul_set_iff₀ ht.ne' _ _).mp x.2.2
    simpa using ((Pi.basisFun ℝ ι).mem_span_iff_repr_mem ℤ _).mp hx i
  choose a he using key
  have inj : Function.Injective a := by
    intro x y h
    apply Subtype.ext
    exact smul_right_injective _ ht.ne' (funext fun i => by simp only [← he, h])
  refine ⟨Finset.univ.map ⟨a, inj⟩, by simpa [Nat.card_eq_fintype_card] using ha, ?_⟩
  intro z hz
  obtain ⟨x, -, rfl⟩ := Finset.mem_map.mp hz
  exact ⟨x, x.2.1, (funext (he x)).symm⟩

variable [Nonempty ι] [DecidableEq ι]

private theorem volume_ellipsoid {M : Matrix ι ι ℝ} (hM : M.det ≠ 0)
    {k : ℕ} (hk : Fintype.card ι = 2 * k) {r : ℝ} (hr : 0 ≤ r) :
    volume.real ((toLin' M) ⁻¹' (WithLp.toLp 2 ⁻¹'
      (Metric.closedBall (0 : EuclideanSpace ℝ ι) r))) =
        |M.det|⁻¹ * (r ^ (2 * k) * (π ^ k / k.factorial)) := by
  rw [Measure.real, Measure.addHaar_preimage_linearMap _ (by rwa [LinearMap.det_toLin']),
    LinearMap.det_toLin', abs_inv,
    (PiLp.volume_preserving_toLp ι).measure_preimage measurableSet_closedBall.nullMeasurableSet,
    InnerProductSpace.volume_closedBall_of_dim_even (E := EuclideanSpace ℝ ι)
      (finrank_euclideanSpace.trans hk),
    finrank_euclideanSpace, hk,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]

private theorem count_ellipsoid {M : Matrix ι ι ℝ} (hM : M.det ≠ 0)
    {k : ℕ} (hk : Fintype.card ι = 2 * k) {r : ℝ} (hr : 0 ≤ r)
    {L : ℝ} (hL : 0 ≤ L)
    (hv : L < |M.det|⁻¹ * (r ^ (2 * k) * (π ^ k / k.factorial))) :
    ∀ᶠ t : ℝ in atTop, ∃ S : Finset (ι → ℤ),
      L * t ^ (2 * k) < S.card ∧
        ∀ a ∈ S, ∑ i, ((M *ᵥ fun j => (a j : ℝ)) i) ^ 2 ≤ (t * r) ^ 2 := by
  let e := (M.toLinearEquiv' (M.invertibleOfIsUnitDet (Ne.isUnit hM))).toContinuousLinearEquiv.trans
    (EuclideanSpace.equiv ι ℝ).symm
  let s := e ⁻¹' Metric.closedBall 0 r
  have hk' : IsCompact s := e.toHomeomorph.isCompact_preimage.mpr (isCompact_closedBall _ _)
  have hc : Convex ℝ s :=
    (convex_closedBall (0 : EuclideanSpace ℝ ι) r).linear_preimage e.toLinearMap
  have hz : 0 ∈ s := by simpa [s] using hr
  rw [← volume_ellipsoid hM hk hr] at hv
  filter_upwards [eventually_gt_atTop 0, count_convex hk' hc hz hL hv] with t ht h
  obtain ⟨S, hS, hs⟩ := h
  refine ⟨S, by rwa [← hk], ?_⟩
  intro a ha
  suffices h : ‖e (fun j => (a j : ℝ))‖ ^ 2 ≤ (t * r) ^ 2 by
    rw [EuclideanSpace.norm_sq_eq] at h
    simp only [Real.norm_eq_abs, sq_abs] at h
    exact h
  obtain ⟨x, hx, he⟩ := hs a ha
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [← he, map_smul, norm_smul, Real.norm_of_nonneg ht.le]
  exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx) ht.le

end Ellipsoid

variable (K : Type) [Field K] [NumberField K]

open scoped ComplexConjugate

private def fold (z : ℂ) : ℝ := z.re + z.im

private theorem fold_pair (z w : ℂ) :
    ((fold z * fold w : ℝ) : ℂ) + ((fold (conj z) * fold (conj w) : ℝ) : ℂ) =
      conj z * w + conj (conj z) * conj w := by
  apply Complex.ext <;> simp [fold] <;> ring

private theorem sum_fold (x y : K) :
    ((∑ σ : (K →+* ℂ), fold (σ x) * fold (σ y) : ℝ) : ℂ) =
      ∑ σ : (K →+* ℂ), conj (σ x) * σ y := by
  let e := (ComplexEmbedding.involutive_conjugate K).toPerm
  let f (σ : (K →+* ℂ)) := ((fold (σ x) * fold (σ y) : ℝ) : ℂ)
  let g (σ : (K →+* ℂ)) := conj (σ x) * σ y
  rw [Complex.ofReal_sum]
  have h : ∑ σ, (f σ + f (e σ)) = ∑ σ, (g σ + g (e σ)) :=
    Finset.sum_congr rfl fun σ _ => fold_pair (σ x) (σ y)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Equiv.sum_comp e, Equiv.sum_comp e,
    ← two_mul, ← two_mul] at h
  exact mul_left_cancel₀ two_ne_zero h

private theorem sum_fold_sq (x : K) :
    ∑ σ : (K →+* ℂ), fold (σ x) ^ 2 = ∑ σ : (K →+* ℂ), ‖σ x‖ ^ 2 := by
  apply Complex.ofReal_injective
  simpa only [← pow_two, Complex.conj_mul', Complex.ofReal_sum, Complex.ofReal_pow]
    using sum_fold K x x

private def base : Basis (K →+* ℂ) ℤ (𝓞 K) :=
  (RingOfIntegers.basis K).reindex (equivReindex K).symm

private theorem basis_apply (i σ : (K →+* ℂ)) :
    basisMatrix K i σ = σ (base K i) := by
  rw [basisMatrix, of_apply, canonicalEmbedding.latticeBasis_apply, integralBasis_apply,
    base, Basis.reindex_apply]
  rfl

private def Rmat : Matrix (K →+* ℂ) (K →+* ℂ) ℝ :=
  of fun σ i => fold (σ (base K i))

private theorem Rmat_gram [DecidableEq (K →+* ℂ)] :
    Complex.ofRealHom.mapMatrix ((Rmat K)ᵀ * Rmat K) =
      (basisMatrix K)ᵀᴴ * (basisMatrix K)ᵀ := by
  ext1 i j
  simp only [RingHom.mapMatrix_apply, map_apply, Complex.ofRealHom_eq_coe, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.transpose_apply, basis_apply]
  exact sum_fold K (base K i) (base K j)

private theorem Rmat_det [DecidableEq (K →+* ℂ)] :
    |(Rmat K).det| ^ 2 = |(discr K : ℝ)| := by
  have h := congrArg (fun A => ‖det A‖) (Rmat_gram K)
  simp only [← RingHom.map_det, det_mul, det_conjTranspose, det_transpose,
    Complex.ofRealHom_eq_coe, Complex.norm_real, norm_mul, Real.norm_eq_abs,
    norm_star, ← pow_two] at h
  rw [← abs_pow, h, ← norm_pow, ← discr_eq_basisMatrix_det_sq, Complex.norm_intCast]

private theorem Rmat_mulVec (a : (K →+* ℂ) → ℤ) (σ : (K →+* ℂ)) :
    (Rmat K *ᵥ fun i => (a i : ℝ)) σ = fold (σ ((base K).equivFun.symm a)) := by
  let f := ((Complex.reAddGroupHom + Complex.imAddGroupHom).comp
    (σ.comp (algebraMap (𝓞 K) K)).toAddMonoidHom)
  change ∑ i, f (base K i) * (a i : ℝ) = f _
  rw [Basis.equivFun_symm_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_zsmul, zsmul_eq_mul, mul_comm]

private def pack (n : ℕ) : (Fin n × (K →+* ℂ) → ℤ) ↪ (Fin n → 𝓞 K) where
  toFun a i := (base K).equivFun.symm (fun j => a (i, j))
  inj' _ _ h := funext fun (i,j) =>
    congrFun ((base K).equivFun.symm.injective (congrFun h i)) j

private def block (n : ℕ) : Matrix (Fin n × (K →+* ℂ)) (Fin n × (K →+* ℂ)) ℝ :=
  1 ⊗ₖ Rmat K

private theorem block_det [DecidableEq (K →+* ℂ)] (k : ℕ) :
    |(block K (2 * k)).det| = |(discr K : ℝ)| ^ k := by
  rw [block, det_kronecker, det_one, one_pow, one_mul, abs_pow, Fintype.card_fin, pow_mul, Rmat_det]

private theorem block_mulVec {n : ℕ} (a : Fin n × (K →+* ℂ) → ℤ) (i : Fin n) (σ : (K →+* ℂ)) :
    (block K n *ᵥ fun j => (a j : ℝ)) (i, σ) = fold (σ (pack K n a i)) := by
  refine Eq.trans ?_ (Rmat_mulVec K (fun j => a (i, j)) σ)
  simp [block, mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply]

def sphereTerm : ℝ :=
  OAI.NumberTheory.ABC.logRootDiscriminant K / 2 - log (2 * π * exp 1) / 2

private def normalizedVol (ε : ℝ) (n : ℕ) : ℝ :=
  (exp (2 * ε - 1) * n) ^ n / n.factorial

private theorem tendsto_normalizedVol {ε : ℝ} (hε : 0 < ε) :
    Tendsto (normalizedVol ε) atTop atTop := by
  have pos (n : ℕ) (hn : 0 < n) : 0 < normalizedVol ε n := by
    unfold normalizedVol
    positivity
  have ev : ∀ᶠ n in atTop, 0 < normalizedVol ε n ∧
      exp ε * normalizedVol ε n ≤ normalizedVol ε (n + 1) := by
    have hx : exp ε < exp (2 * ε - 1) * exp 1 := by
      rw [← exp_add, exp_lt_exp, sub_add_cancel, two_mul]
      exact lt_add_of_pos_right _ hε
    filter_upwards [eventually_gt_atTop 0,
      ((tendsto_one_add_div_pow_exp 1).const_mul _).eventually (lt_mem_nhds hx)] with n hn h
    change exp ε < exp (2 * ε - 1) * (1 + 1 / (n : ℝ)) ^ n at h
    refine ⟨pos n hn, (mul_le_mul_of_nonneg_right h.le (pos n hn).le).trans_eq ?_⟩
    rw [normalizedVol, normalizedVol, pow_succ, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp
    rw [← mul_pow]
    congr 1
    field_simp
  obtain ⟨N, hN⟩ := eventually_atTop.mp ev
  apply (tendsto_add_atTop_iff_nat N).mp
  refine tendsto_atTop_of_geom_le (hN _ (by omega)).1 (one_lt_exp_iff.mpr hε) (fun n => ?_)
  rw [add_right_comm]
  exact (hN _ (by omega)).2

private theorem abs_discr_pos : 0 < |(discr K : ℝ)| :=
  abs_pos.mpr (by exact_mod_cast discr_ne_zero K)

private def radius (ε : ℝ) (n : ℕ) : ℝ :=
  exp (sphereTerm K + ε) * √(2 * (n : ℝ))

private theorem volume_eq [DecidableEq (K →+* ℂ)] (k : ℕ) (ε : ℝ) :
    |(block K (2 * k)).det|⁻¹ * (radius K ε (k * (finrank ℚ K)) ^ (2 * (k * (finrank ℚ K))) *
      (π ^ (k * (finrank ℚ K)) / (k * (finrank ℚ K)).factorial)) =
      normalizedVol ε (k * (finrank ℚ K)) := by
  have h : |(discr K : ℝ)| ^ k = exp (OAI.NumberTheory.ABC.logRootDiscriminant K) ^ (k * (finrank ℚ K)) := by
    have he : ((finrank ℚ K) : ℝ) ≠ 0 := (Nat.cast_pos.mpr Module.finrank_pos).ne'
    rw [mul_comm k, pow_mul, ← exp_nat_mul, OAI.NumberTheory.ABC.logRootDiscriminant, mul_div_cancel₀ _ he,
      exp_log (abs_discr_pos K)]
  rw [block_det, h, pow_mul _ 2, ← mul_div_assoc, ← mul_div_assoc, ← inv_pow, ← mul_pow,
    ← mul_pow, normalizedVol]
  congr 2
  rw [radius, mul_pow, sq_sqrt (by positivity), ← exp_nat_mul,
    show ((2 : ℕ) : ℝ) * (sphereTerm K + ε) =
      OAI.NumberTheory.ABC.logRootDiscriminant K + (2 * ε - 1) - log (2 * π) by
        rw [sphereTerm, log_mul (by positivity) (exp_ne_zero _), log_exp]; push_cast; ring,
    exp_sub, exp_add, exp_log (by positivity)]
  field_simp

open scoped BigOperators

def ms {K : Type} [Field K] [NumberField K] {n : ℕ} (x : Fin n → 𝓞 K) : ℝ :=
  𝔼 i, 𝔼 σ : K →+* ℂ, ‖σ (x i)‖ ^ 2

variable {K} in
theorem ms_eq_sum {n : ℕ} (x : Fin n → 𝓞 K) :
    ms x = (∑ i, ∑ σ : (K →+* ℂ), ‖σ (x i)‖ ^ 2) / (n * (finrank ℚ K)) := by
  simp only [ms, Fintype.expect_eq_sum_div_card, Fintype.card_fin, Embeddings.card,
    ← Finset.sum_div, div_div, mul_comm ((finrank ℚ K) : ℝ)]

private theorem ms_pack {n : ℕ} (a : Fin n × (K →+* ℂ) → ℤ) :
    ms (pack K n a) =
      (∑ i, ((block K n *ᵥ fun j => (a j : ℝ)) i) ^ 2) / (n * (finrank ℚ K)) := by
  rw [ms_eq_sum, Fintype.sum_prod_type]
  simp only [block_mulVec, sum_fold_sq]

theorem exists_sphere_block {ε L : ℝ} (hε : 0 < ε) (hL : 0 ≤ L) :
    ∃ k : ℕ, 0 < k ∧ ∀ᶠ t : ℝ in atTop,
      ∃ S : Finset (Fin (2 * k) → 𝓞 K),
        L * (t ^ (2 * (finrank ℚ K))) ^ k < S.card ∧
          ∀ x ∈ S, ms x ≤ (t * exp (sphereTerm K + ε)) ^ 2 := by
  classical
  have he : 0 < (finrank ℚ K) := Module.finrank_pos
  obtain ⟨k, hk, hv⟩ : ∃ k : ℕ, 0 < k ∧ L < normalizedVol ε (k * (finrank ℚ K)) := by
    obtain ⟨k, hk⟩ := eventually_atTop.mp
      ((tendsto_normalizedVol hε).eventually (eventually_gt_atTop L))
    exact ⟨k + 1, Nat.succ_pos _, hk _ ((Nat.le_succ k).trans (Nat.le_mul_of_pos_right _ he))⟩
  refine ⟨k, hk, ?_⟩
  have hM : (block K (2 * k)).det ≠ 0 := abs_pos.mp (by
    rw [block_det]
    exact pow_pos (abs_discr_pos K) _)
  have hd : Fintype.card (Fin (2 * k) × (K →+* ℂ)) = 2 * (k * (finrank ℚ K)) := by
    rw [Fintype.card_prod, Fintype.card_fin, Embeddings.card, mul_assoc]
  have := Fintype.card_pos_iff.mp (hd.symm ▸ show 0 < 2 * (k * (finrank ℚ K)) by positivity)
  rw [← volume_eq K] at hv
  filter_upwards [count_ellipsoid hM hd (by unfold radius; positivity) hL hv] with t h
  obtain ⟨S, hS, hs⟩ := h
  refine ⟨S.map (pack K _), ?_, ?_⟩
  · rwa [Finset.card_map, ← pow_mul, mul_assoc, mul_comm (finrank ℚ K)]
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
    rw [ms_pack, div_le_iff₀ (by positivity)]
    refine (hs a ha).trans_eq ?_
    rw [radius, ← mul_assoc, mul_pow, sq_sqrt (by positivity)]
    simp only [Nat.cast_mul, Nat.cast_ofNat, mul_assoc]

end OAI.NumberTheory.Beal.Width

end
end

/- OAI/NumberTheory/Beal/Width/Laws.lean -/
section
section
noncomputable section
open NumberField Filter
open scoped Kronecker

namespace OAI.NumberTheory.Beal
open Cone WindowPrice

def Packet.slice {K : Type} [Field K] {q : ℕ} {A L : Type} (P : Packet K q (A × L))
    (l : L) : Packet K q A :=
  ⟨P.angle, P.stage, fun a => P.leaf (a,l)⟩

namespace Width

abbrev Cost (K : Type) [Field K] : Type 1 :=
  ∀ {X : Type} [Finite X] [Nonempty X] {A : Env X}, Test K A → ℝ

structure Family (K : Type) [Field K] where
  q : ℕ
  angle : Angle
  stage : Stage K q
  leaf : ℕ → Leaf K q

variable {K : Type} [Field K]

namespace Family
variable (F : Family K) {A : Type}

def packet (n : A → ℕ) : Packet K F.q A :=
  ⟨F.angle, F.stage, fun a => F.leaf (n a)⟩

@[simp] theorem packet_angle (n : A → ℕ) : (F.packet n).angle = F.angle := rfl
@[simp] theorem packet_stage (n : A → ℕ) : (F.packet n).stage = F.stage := rfl
@[simp] theorem packet_leaf (n : A → ℕ) (a : A) : (F.packet n).leaf a = F.leaf (n a) := rfl

variable [NumberField K]

structure Good (c : Cost K) (g : Rate) (D : ℕ) (ε : ℝ) : Prop where
  q_lo : g.n 10000000 ≤ F.q
  q_hi : F.q ≤ g.n 100000000
  eta_eq : F.angle.η = g.r (-1000000000)
  dvd_pow : ∃ k : ℕ, (D : 𝓞 K) ∣ F.stage.δ ^ k
  width_zero : (F.leaf 0).width ≤ g.r 10
  width_eq (n : ℕ) : (F.leaf n).width = (F.leaf 0).width + n * Real.log D
  shaped (n : ℕ) : (F.leaf n).Shaped ε
  tame (n : ℕ) : F.stage.Tame (F.leaf n) (g.r 10)

  launch (n : ℕ) (hn : n ≤ g.n 510000) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ g.r 12000) :
    let P := F.packet (fun _ : Unit => n)
    F.angle.ω * F.q *
        (t * 2 * Module.finrank ℚ K * (F.leaf n).width - g.r (-10000)) ≤
      c (P.taps 1 (fun _ => t))

  step {A : Type} [Fintype A] [DecidableEq A] (n : A → ℕ) (B : Matrix A A (𝓞 K)) (hB : IsUnit B)
      (s : A → Multiset (Slot K)) (top : ℝ) (htop : top ≤ g.r 500000)
      (h : A → ℝ) (hh : ∀ a, h a ≤ g.r 500000) :
    let P := F.packet n
    let P' := F.packet (fun a => n a + 1)
    let H := g.r 500000
    c (P.markers s top + P.taps B h) +
        F.angle.ω * F.q * Fintype.card A *
          (H * 2 * Module.finrank ℚ K * Real.log D - g.r (-10000)) ≤
      c (P'.markers s top + P'.taps B h + P'.taps B (fun _ => H) (D^2))

end Family

structure API [NumberField K] (c : Cost K) : Prop where
  slice {q : ℕ} {A L : Type} [Fintype A] [Fintype L] [DecidableEq L]
      (P : Packet K q (A × L)) (s : A → Multiset (Slot K)) (top : ℝ)
      (B : Matrix A A (𝓞 K)) (h : A → ℝ) :
    c (P.markers (fun a => s a.1) top + P.taps (B ⊗ₖ 1) (fun a => h a.1)) =
      ∑ l, c ((P.slice l).markers s top + (P.slice l).taps B h)

  slice_reserve {q : ℕ} {A L : Type} [Fintype A] [Fintype L] [DecidableEq L]
      (P : Packet K q (A × L)) (s : A → Multiset (Slot K)) (top : ℝ)
      (B : Matrix A A (𝓞 K)) (h : A → ℝ) (H : ℝ) (m : ℕ) :
    c (P.markers (fun a => s a.1) top + P.taps (B ⊗ₖ 1) (fun a => h a.1) +
        P.taps (B ⊗ₖ 1) (fun _ => H) m) =
      ∑ l, c ((P.slice l).markers s top + (P.slice l).taps B h +
        (P.slice l).taps B (fun _ => H) m)

  reserve {q : ℕ} {A : Type} [Fintype A] (P : Packet K q A) (base : Test K P.env)
      (B : Matrix A A (𝓞 K)) (h : A → ℝ) (H : ℝ) (hh : ∀ a, h a ≤ H)
      (m : ℕ) (hm : m ≠ 0) :
    c (base + P.taps B h + P.taps B (fun _ => H) m) ≤ c (base + P.taps B h) +
      P.angle.ω * q * ∑ a, ((H - h a) * (Module.finrank ℚ K * Real.log m))

  eventual (D : ℕ) (hD : 1 < D) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ g in atTop, ∃ F : Family K, F.Good c g D ε

end Width
end OAI.NumberTheory.Beal

end
end
end

/- OAI/NumberTheory/Beal/Width/Shape.lean -/
section
noncomputable section

namespace OAI.NumberTheory.Beal.Width

open NumberField Module OAI.NumberTheory.Transcendence.Arith Real Matrix Filter
open scoped BigOperators

section Project
open scoped Classical

section

variable {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y]

private def miss (p : X → Y) (y : Y) : ℝ := @ite _ (y ∈ Set.range p) (Classical.propDecidable _) 0 1

private def ker (x y : Y) : ℝ := (if x = y then (Fintype.card Y : ℝ) else 0) - 1

private theorem expect_ker (x : Y) : 𝔼 y, ker x y = 0 := by
  have : Nonempty Y := ⟨x⟩
  rw [Fintype.expect_eq_sum_div_card]
  simp [ker, Finset.sum_sub_distrib]

private theorem correlate_ker (x z : Y) : 𝔼 y, ker x y * ker z y = ker x z := by
  have : Nonempty Y := ⟨x⟩
  simp only [ker.eq_def z, mul_sub, mul_one, Finset.expect_sub_distrib, expect_ker, sub_zero,
    mul_ite, mul_zero]
  rw [Fintype.expect_eq_sum_div_card, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _),
    mul_div_cancel_right₀ _ (by positivity)]

private theorem miss_le (p : X → Y) :
    𝔼 y, miss p y ≤ 𝔼 x, 𝔼 z, ker (p x) (p z) := by
  calc
    _ ≤ 𝔼 y, (𝔼 x, ker (p x) y) ^ 2 := by
      refine Finset.expect_le_expect (fun y _ => ?_)
      unfold miss
      split
      · exact sq_nonneg _
      · rename_i h
        have hn (x) : p x ≠ y := fun he => h ⟨x, he⟩
        simp [ker, hn]
    _ = _ := by
      simp_rw [pow_two, Finset.expect_mul, Finset.mul_expect]
      rw [Finset.expect_comm]
      refine Finset.expect_congr rfl (fun x _ => ?_)
      rw [Finset.expect_comm]
      simp only [correlate_ker]

private theorem exists_projection {I : Type} [Fintype I] [Nonempty I] (p : I → X → Y)
    (h : ∀ x z, x ≠ z → 𝔼 i, ker (p i x) (p i z) = 0) :
    ∃ i, 𝔼 y, miss (p i) y ≤ (Fintype.card Y : ℝ) / Fintype.card X := by
  have aux : 𝔼 i, 𝔼 y, miss (p i) y ≤ (Fintype.card Y : ℝ) / Fintype.card X := by
    refine (Finset.expect_le_expect (fun i _ => miss_le (p i))).trans ?_
    rw [Finset.expect_comm]
    refine Finset.expect_le Finset.univ_nonempty (fun x _ => ?_)
    rw [Finset.expect_comm, Fintype.expect_eq_sum_div_card]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [Fintype.sum_eq_single x (fun z hz => h x z (Ne.symm hz))]
    simp [ker]
  simpa using Finset.exists_le_of_expect_le Finset.univ_nonempty aux

omit [Fintype X] [Nonempty X] in
private theorem exists_pair [AddCommGroup Y] {p : X → Y} (h : 𝔼 y, miss p y < 1 / 2)
    (z : Y) : ∃ x y, p x - p y = z := by
  have h₁ : 𝔼 y, (miss p (z + y) + miss p y) < 1 := by
    rw [Finset.expect_add_distrib,
      Fintype.expect_equiv (Equiv.addLeft z) (fun i => miss p (z + i)) (miss p) (fun _ => rfl)]
    exact (add_lt_add h h).trans_eq (add_halves _)
  obtain ⟨y, -, hy⟩ := Finset.exists_lt_of_expect_lt Finset.univ_nonempty h₁
  unfold miss at hy
  split_ifs at hy with h₁ h₂ <;> try norm_num at hy
  obtain ⟨y', rfl⟩ := h₂
  obtain ⟨x, hx⟩ := h₁
  exact ⟨x, y', sub_eq_iff_eq_add.mpr hx⟩

end

private theorem expect_ker_zero {I Y : Type} [Fintype I] [AddCommGroup I]
    [Fintype Y] [AddCommGroup Y] (f g : I → Y)
    (h : ∀ y, ∃ j, ∀ i, g (i + j) - f (i + j) = g i - f i + y) :
    𝔼 i, ker (f i) (g i) = 0 := by
  have e (y : Y) : 𝔼 i, ker (f i) (g i + y) = 𝔼 i, ker (f i) (g i) := by
    obtain ⟨j, hj⟩ := h y
    refine Fintype.expect_equiv (Equiv.addRight j) _ _ (fun i => ?_)
    have he : f i = g i + y ↔ f (i + j) = g (i + j) := by
      rw [eq_comm, ← sub_eq_zero, add_sub_right_comm, ← hj, sub_eq_zero, eq_comm]
    simp [ker, he]
    split <;> simp_all
  rw [← Fintype.expect_const (ι := Y) (𝔼 i, ker (f i) (g i)),
    ← Finset.expect_congr rfl (fun y _ => e y), Finset.expect_comm]
  have a (i : I) : 𝔼 y, ker (f i) (g i + y) = 0 :=
    (Fintype.expect_equiv (Equiv.addLeft _) _ _ (fun _ => rfl)).trans (expect_ker (f i))
  simp_rw [a, Fintype.expect_const]

private theorem matrix_project {X F : Type} [Fintype X] [Nonempty X] [Field F] [Fintype F]
    {q d : ℕ} (v : X → Fin q → F) (hv : Function.Injective v) :
    ∃ M : Matrix (Fin d) (Fin q) F,
      𝔼 y, miss (fun x => M *ᵥ v x) y ≤ (Fintype.card F : ℝ) ^ d / Fintype.card X := by
  rw [show (Fintype.card F : ℝ) ^ d = Fintype.card (Fin d → F) by simp]
  apply exists_projection
  intro x z h
  apply expect_ker_zero
  obtain ⟨j, hj⟩ := Function.ne_iff.mp (hv.ne h.symm)
  intro y
  let T : Matrix (Fin d) (Fin q) F :=
    of fun i j' => if j' = j then y i / (v z j - v x j) else 0
  have hT : T *ᵥ (v z - v x) = y := by
    funext i
    simpa [mulVec, dotProduct, T, ite_mul] using div_mul_cancel₀ (y i) (sub_ne_zero.mpr hj)
  refine ⟨T, fun M => ?_⟩
  simp only [← mulVec_sub]
  rw [add_mulVec, hT]

end Project

variable {K : Type} [Field K] [NumberField K]

section

def Res (v : FinPlace K) : Type := 𝓞 K ⧸ v.asIdeal

namespace Res

variable (v : FinPlace K)

instance : Field (Res v) := Ideal.Quotient.field _

instance : Fintype (Res v) :=
  @Fintype.ofFinite _ (Ideal.finiteQuotientOfFreeOfNeBot _ v.ne_bot)

theorem card : Fintype.card (Res v) = Ideal.absNorm v.asIdeal :=
  (Nat.card_eq_fintype_card (α := Res v)).symm.trans (Ideal.absNorm_eq_natCard _).symm

def red : 𝓞 K →+* Res v := Ideal.Quotient.mk v.asIdeal

theorem red_surjective : Function.Surjective (red v) := Ideal.Quotient.mk_surjective

theorem red_eq_zero {x : 𝓞 K} : red v x = 0 ↔ x ∈ v.asIdeal := Ideal.Quotient.eq_zero_iff_mem

end Res

end

def start (v : FinPlace K) : ℝ :=
  log (Fintype.card (Res v)) / (2 * (finrank ℚ K))

private theorem start_pow (v : FinPlace K) :
    exp (start v) ^ (2 * (finrank ℚ K)) = Fintype.card (Res v) := by
  have he : 0 < (finrank ℚ K) := Module.finrank_pos
  rw [← exp_nat_mul, Nat.cast_mul, Nat.cast_ofNat, start, mul_div_cancel₀ _ (by positivity),
    exp_log (by positivity)]

private theorem choose_prime {D : ℕ} (hD : 0 < D) {P : ℝ → Prop}
    (h : ∀ᶠ t in atTop, P t) :
    ∃ v : FinPlace K, (D : 𝓞 K) ∉ v.asIdeal ∧ P (exp (start v)) := by
  obtain ⟨t, ht⟩ := eventually_atTop.mp h
  obtain ⟨N, hN⟩ := exists_nat_gt (t ^ (2 * (finrank ℚ K)))
  obtain ⟨p, hp, hp'⟩ := Nat.exists_infinite_primes (D + N + 1)
  have : Fact p.Prime := ⟨hp'⟩
  obtain ⟨v, hv⟩ := Classical.ofNonempty (α := PPlace K p)
  refine ⟨v, ?_, ht _ ?_⟩
  · rw [v.natCast_mem, hv]
    exact fun h => (Nat.le_of_dvd hD h).not_gt (by omega)
  · have le : N ≤ Fintype.card (Res v) := by
      rw [Res.card, v.absNorm_eq, hv]
      exact (show N ≤ p by omega).trans (Nat.le_self_pow (by have := v.f_pos; omega) p)
    by_contra! h
    exact hN.not_ge (by
      calc
        _ ≤ exp (start v) ^ (2 * (finrank ℚ K)) := by rw [start_pow]; exact_mod_cast le
        _ ≤ _ := pow_le_pow_left₀ (exp_pos _).le h.le _)

private theorem vanish_short {v : FinPlace K} {x : 𝓞 K} (hx : Res.red v x = 0)
    {r : ℝ} (h : ∀ σ : (K →+* ℂ), ‖σ x‖ ≤ r) (hr : r < exp (start v) ^ 2) : x = 0 := by
  by_contra hne
  have hn : Algebra.norm ℤ x ≠ 0 := Algebra.norm_ne_zero_iff.mpr hne
  suffices (Ideal.absNorm v.asIdeal : ℝ) < Ideal.absNorm v.asIdeal from (lt_irrefl _ this)
  calc
    _ ≤ |(Algebra.norm ℤ x : ℝ)| := by
      exact_mod_cast Int.le_of_dvd (abs_pos.mpr hn)
        (by simpa only [Int.natCast_natAbs] using
          Int.dvd_natAbs.mpr (Ideal.absNorm_dvd_norm_of_mem ((Res.red_eq_zero v).mp hx)))
    _ = ‖algebraMap ℚ ℂ (Algebra.norm ℚ (x : K))‖ := by
      rw [← Algebra.coe_norm_int, map_intCast, Complex.norm_intCast]
    _ ≤ r ^ (finrank ℚ K) := by
      rw [Algebra.norm_eq_prod_embeddings, norm_prod]
      refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun σ _ => h σ.toRingHom)).trans_eq ?_
      rw [Finset.prod_const, Finset.card_univ, AlgHom.card]
    _ < (exp (start v) ^ 2) ^ (finrank ℚ K) :=
      pow_lt_pow_left₀ hr ((norm_nonneg _).trans (h Classical.ofNonempty)) Module.finrank_pos.ne'
    _ = _ := by rw [← pow_mul, start_pow, Res.card]

variable {q : ℕ}

def embO (σ : (K →+* ℂ)) : 𝓞 K →+* ℂ :=
  σ.comp (algebraMap _ _)

def power (B : ℝ) (x : Fin q → 𝓞 K) : ℝ :=
  𝔼 i, 𝔼 σ : (K →+* ℂ), (1 + (‖embO σ (x i)‖ + B) ^ 2)

def Small (C : ℝ) (x : Fin q → 𝓞 K) : Prop :=
  ∀ i, ∀ σ : (K →+* ℂ), ‖embO σ (x i)‖ ≤ C

omit [NumberField K] in
private theorem Small.sub {C : ℝ} {x y : Fin q → 𝓞 K}
    (hx : Small C x) (hy : Small C y) : Small (2 * C) (x - y) := by
  intro i σ
  rw [Pi.sub_apply, map_sub, two_mul]
  exact (norm_sub_le ..).trans (add_le_add (hx i σ) (hy i σ))

private theorem power_sub {B : ℝ} (hB : 0 ≤ B) (x y : Fin q → 𝓞 K) :
    power B (x - y) ≤ 2 * (power B x + power B y) := by
  have h (z w : ℂ) :
      1 + (‖z - w‖ + B) ^ 2 ≤ 2 * (1 + (‖z‖ + B) ^ 2 + (1 + (‖w‖ + B) ^ 2)) := by
    have e : ‖z - w‖ + B ≤ (‖z‖ + B) + (‖w‖ + B) := by linarith [norm_sub_le z w]
    linarith only [(pow_le_pow_left₀ (by positivity) e 2).trans add_sq_le]
  simp only [power, ← Finset.expect_add_distrib, Finset.mul_expect, Pi.sub_apply, map_sub]
  exact Finset.expect_le_expect fun _ _ => Finset.expect_le_expect fun _ _ => h _ _

private theorem small_of_ms {W : ℝ} (hW : 0 ≤ W) {x : Fin q → 𝓞 K}
    (hx : ms x ≤ W ^ 2) : Small (W * √((q : ℝ) * (finrank ℚ K))) x := by
  intro i σ
  have hq := i.pos
  have he : 0 < (finrank ℚ K) := Module.finrank_pos
  rw [ms_eq_sum, div_le_iff₀ (by positivity)] at hx
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, sq_sqrt (by positivity)]
  refine le_trans ?_ hx
  exact (Finset.single_le_sum (f := fun τ : (K →+* ℂ) => ‖τ (x i)‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ σ)).trans (Finset.single_le_sum
    (f := fun i => ∑ τ : (K →+* ℂ), ‖τ (x i)‖ ^ 2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))

private theorem power_bound [NeZero q] {C B : ℝ} (hB : 0 ≤ B) {x : Fin q → 𝓞 K}
    (h : Small C x) : power B x ≤ ms x + (1 + B ^ 2 + 2 * C * B) := by
  calc
    _ ≤ 𝔼 i, 𝔼 σ : (K →+* ℂ), (‖embO σ (x i)‖ ^ 2 + (1 + B ^ 2 + 2 * C * B)) := by
      unfold power
      refine Finset.expect_le_expect fun i _ => Finset.expect_le_expect fun σ _ => ?_
      linarith only [mul_le_mul_of_nonneg_right (h i σ) hB]
    _ = _ := by
      rw [Finset.expect_congr rfl (fun _ _ => Finset.expect_add_distrib ..),
        Finset.expect_add_distrib, Fintype.expect_const, Fintype.expect_const]
      rfl

private theorem enlarge {A A' : ℝ} (hA : 0 < A) (h : A < A') (B C : ℝ) :
    ∀ᶠ t in atTop, (t * A) ^ 2 + (1 + B ^ 2 + 2 * (t * C) * B) ≤ (t * A') ^ 2 := by
  have hp := sub_pos.mpr (pow_lt_pow_left₀ h hA.le two_ne_zero)
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop ((1 + B ^ 2 + 2 * C * B) / (A' ^ 2 - A ^ 2))] with t ht h
  have ht' := zero_le_one.trans ht
  linarith only [mul_le_mul_of_nonneg_left ((div_le_iff₀ hp).mp h) ht',
    le_mul_of_one_le_left (show 0 ≤ 1 + B ^ 2 by positivity) ht]

private structure Candidates (v : FinPlace K) (B L W C : ℝ) (q d : ℕ) where
  X : Type
  [fin : Fintype X]
  vec : X ↪ (Fin q → 𝓞 K)
  size : L * (Fintype.card (Res v) : ℝ) ^ d ≤ Fintype.card X
  small x : Small C (vec x)
  bound x : power B (vec x) ≤ W ^ 2

instance instNumberTheoryBealWidthShapeCandidatesfin : OAI.fieldType (@Candidates.fin) := @Candidates.fin

private theorem exists_candidates {D : ℕ} (hD : 0 < D) {B L ε : ℝ} (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hε : 0 < ε) :
    ∃ (v : FinPlace K), (D : 𝓞 K) ∉ v.asIdeal ∧
    ∃ C : ℝ, 0 ≤ C ∧ 2 * C < exp (start v) ^ 2 ∧
    ∃ k : ℕ, 0 < k ∧
      Nonempty (Candidates v B L (exp (start v) * exp (sphereTerm K + ε)) C (2 * k) k) := by
  obtain ⟨k, hk, hs⟩ := exists_sphere_block K (half_pos hε) hL
  let A := exp (sphereTerm K + ε / 2)
  let C := A * √(((2 * k : ℕ) : ℝ) * (finrank ℚ K))
  have hA : A < exp (sphereTerm K + ε) := exp_lt_exp.mpr (by linarith)
  obtain ⟨v, hv, ht, he, S, hS, hms⟩ := choose_prime (K := K) hD
    ((eventually_gt_atTop (2 * C)).and ((enlarge (exp_pos _) hA B C).and hs))
  let t := exp (start v)
  have hsmall x (hx : x ∈ S) : Small (t * C) x := by
    unfold C
    rw [← mul_assoc]
    exact small_of_ms (by positivity) (hms x hx)
  refine ⟨v, hv, t * C, by positivity, ?_, k, hk, ?_⟩
  · rw [mul_left_comm, pow_two]
    exact mul_lt_mul_of_pos_left ht (exp_pos _)
  · have : NeZero (2 * k) := ⟨by positivity⟩
    exact ⟨{ X := S
             vec := Function.Embedding.subtype _
             size := by rw [Fintype.card_coe, ← start_pow]; exact hS.le
             small := fun x => hsmall _ x.2
             bound := fun x => (power_bound hB (hsmall _ x.2)).trans
               ((add_le_add_left (hms _ x.2) _).trans he) }⟩

section
variable {v : FinPlace K} {B L W C : ℝ} {d : ℕ}

private theorem Candidates.repeatBlock (s : Candidates v B L W C q d)
    (hL : 1 ≤ L) {m : ℕ} (hm : 0 < m) :
    Nonempty (Candidates v B L W C (m * q) (m * d)) := by
  let e : Fin (m * q) ≃ Fin m × Fin q := finProdFinEquiv.symm
  let u (x : Fin m → s.X) (i : Fin (m * q)) := s.vec (x (e i).1) (e i).2
  have hu : Function.Injective u := by
    intro x y h
    funext j
    apply s.vec.injective
    funext k
    simpa [u] using congrFun h (e.symm (j, k))
  refine ⟨⟨_, ⟨u, hu⟩, ?_, fun x i => s.small _ _, ?_⟩⟩
  · rw [mul_comm m d, pow_mul, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    refine (mul_le_mul_of_nonneg_right (le_self_pow₀ hL hm.ne') (by positivity)).trans ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (zero_le_one.trans hL) (by positivity)) s.size _
  · intro x
    have : NeZero m := ⟨hm.ne'⟩
    calc
      _ = 𝔼 j, power B (s.vec (x j)) := by
        unfold power
        rw [← Finset.expect_product' (ι := Fin m), Finset.univ_product_univ]
        exact Fintype.expect_equiv e _ _ (fun _ => rfl)
      _ ≤ _ := Finset.expect_le Finset.univ_nonempty (fun _ _ => s.bound _)

private theorem Candidates.inj_mod (s : Candidates v B L W C q d)
    (hshort : 2 * C < exp (start v) ^ 2) :
    Function.Injective (fun x i => Res.red v (s.vec x i)) := by
  intro x y h
  apply s.vec.injective
  funext i
  exact sub_eq_zero.mp (vanish_short
    (by rw [map_sub]; exact sub_eq_zero.mpr (congrFun h i))
    ((s.small x).sub (s.small y) i) hshort)

private theorem Candidates.encode (s : Candidates v B L W C q d)
    (hB : 0 ≤ B) (hL : 2 < L) (hC : 0 ≤ C) (hshort : 2 * C < exp (start v) ^ 2) :
    ∃ (T : Matrix (Fin d) (Fin q) (Res v))
      (f : (Fin d → Res v) → Fin q → 𝓞 K),
      (∀ y, T *ᵥ (fun i => Res.red v (f y i)) = y) ∧
      (∀ y, Small (2 * C) (f y)) ∧
      𝔼 y, power B (f y) ≤ (1 + 3 * L⁻¹) * W ^ 2 := by
  have hL' := two_pos.trans hL
  have : Nonempty s.X := Fintype.card_pos_iff.mp
    (Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) s.size))
  obtain ⟨T, h⟩ := matrix_project (d := d) _ (s.inj_mod hshort)
  let P (x : Fin q → 𝓞 K) := T *ᵥ (fun i => Res.red v (x i))
  let p (x : s.X) := P (s.vec x)
  have hm : 𝔼 y, miss p y ≤ L⁻¹ := h.trans (by
    rw [← one_div, div_le_div_iff₀ (by positivity) hL', one_mul, mul_comm]
    exact s.size)
  have e (y : Fin d → Res v) :
      ∃ z, P z = y ∧ Small (2 * C) z ∧ power B z ≤ (1 + 3 * miss p y) * W ^ 2 := by
    unfold miss
    by_cases hy : y ∈ Set.range p
    · rw [ite_eq_left hy, mul_zero, add_zero, one_mul]
      obtain ⟨x, rfl⟩ := hy
      exact ⟨s.vec x, rfl, fun i σ => (s.small x i σ).trans (by linarith only [hC]), s.bound x⟩
    · rw [ite_eq_right hy]
      have hl : L⁻¹ < 1 / 2 := by rw [← one_div]; exact one_div_lt_one_div_of_lt two_pos hL
      obtain ⟨a, b, rfl⟩ := exists_pair (hm.trans_lt hl) y
      refine ⟨_, ?_, (s.small a).sub (s.small b), ?_⟩
      · simp only [P, p, Pi.sub_apply, map_sub, ← mulVec_sub]
        rfl
      · exact (power_sub hB _ _).trans (by linarith only [s.bound a, s.bound b])
  choose f hf hsmall hpow using e
  refine ⟨T, f, hf, hsmall, (Finset.expect_le_expect (fun y _ => hpow y)).trans ?_⟩
  rw [← Finset.expect_mul, Finset.expect_add_distrib, Fintype.expect_const, ← Finset.mul_expect]
  gcongr

end

variable {v : FinPlace K} {D : ℕ}

structure Shape (v : FinPlace K) (D q : ℕ) where
  d : ℕ
  len : q = 2 * d
  M : Matrix (Fin q) (Fin q) (𝓞 K)
  sig : (Fin d → Res v) → Fin q → 𝓞 K
  target x (i : Fin q) :
    Res.red v ((M *ᵥ sig x) i) = if h : i.val < d then x ⟨i, h⟩ else 0
  sub_dvd x i : (D : 𝓞 K) ^ 2 ∣ (M *ᵥ x) i - x i

namespace Shape

variable (S : Shape v D q)

def leaf : Leaf K q := ⟨_, S.sig⟩

theorem width (hq : 0 < q) : S.leaf.width = start v := by
  have hd : 0 < S.d := Nat.pos_of_mul_pos_left (S.len ▸ hq)
  have he : 0 < (finrank ℚ K) := Module.finrank_pos
  change log (Fintype.card (Fin S.d → Res v)) / (q * ((finrank ℚ K) : ℝ)) = _
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, log_pow, start]
  rw [show (q : ℝ) = 2 * S.d by exact_mod_cast S.len]
  field_simp

structure Bounds (B ε C : ℝ) : Prop where
  mat i : Small C (S.M i)
  signal x : Small C (S.sig x)
  power_le : 𝔼 x, power B (S.sig x) ≤ exp (start v + sphereTerm K + ε) ^ 2

end Shape

private theorem lift_matrix (h : (D : 𝓞 K) ∉ v.asIdeal) :
    ∃ C : ℝ, ∀ {q d : ℕ} (T : Matrix (Fin d) (Fin q) (Res v)),
      ∃ M : Matrix (Fin q) (Fin q) (𝓞 K),
        (∀ i, Small C (M i)) ∧
        (∀ x i, (D : 𝓞 K) ^ 2 ∣ (M *ᵥ x) i - x i) ∧
        ∀ x (i : Fin q), Res.red v ((M *ᵥ x) i) =
          if h : i.val < d then (T *ᵥ (fun j => Res.red v (x j))) ⟨i, h⟩ else 0 := by
  have hn : (Res.red v (D : 𝓞 K)) ^ 2 ≠ 0 :=
    pow_ne_zero _ (mt (Res.red_eq_zero v).mp h)
  have hlift (y : Res v) : ∃ z, Res.red v z = y ∧ (D : 𝓞 K) ^ 2 ∣ z := by
    obtain ⟨a, ha⟩ := Res.red_surjective v (y / (Res.red v (D : 𝓞 K)) ^ 2)
    exact ⟨_ * a, by rw [map_mul, map_pow, ha, mul_div_cancel₀ _ hn], dvd_mul_right _ _⟩
  choose f hf hdvd using hlift
  obtain ⟨C, hC⟩ := Finite.exists_le fun (x : Res v × (K →+* ℂ)) => ‖embO x.2 (f x.1)‖
  refine ⟨1 + C, fun {q d} T => ?_⟩
  let I : Matrix (Fin q) (Fin q) (𝓞 K) := 1
  let F := of fun i j => f ((if h : (i : Fin q).val < d then T ⟨i, h⟩ j else 0) -
    Res.red v (I i j))
  refine ⟨I + F, fun i j σ => ?_, fun x i => ?_, fun x i => ?_⟩
  · rw [Matrix.add_apply, map_add]
    refine (norm_add_le ..).trans (add_le_add ?_ (hC (_, σ)))
    simp only [I, Matrix.one_apply]
    split <;> simp
  · rw [add_mulVec, show I = 1 from rfl, one_mulVec, Pi.add_apply, add_sub_cancel_left]
    simp only [mulVec, dotProduct, F, of_apply]
    exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_left (hdvd _) _
  · simp only [mulVec, dotProduct, Matrix.add_apply, F, of_apply, map_sum, map_mul, map_add, hf,
      (add_sub_cancel)]
    by_cases hi : i.val < d <;> simp only [hi, ↓reduceDIte, zero_mul, Finset.sum_const_zero]
    rfl

theorem exists_shapes (hD : 0 < D) {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) :
    ∃ (v : FinPlace K) (C : ℝ), 0 ≤ C ∧ ∃ b : ℕ, 0 < b ∧
      ∀ m : ℕ, 0 < m → ∃ S : Shape v D (m * b), S.Bounds B ε C := by
  obtain ⟨L, hL, hLe⟩ : ∃ L : ℝ, 2 < L ∧ 1 + 3 * L⁻¹ ≤ exp ε := by
    have he := one_lt_exp_iff.mpr hε
    obtain ⟨L, hL⟩ := exists_gt (max 2 (3 / (exp ε - 1)))
    obtain ⟨h₂, h₃⟩ := max_lt_iff.mp hL
    refine ⟨L, h₂, ?_⟩
    rw [← div_eq_mul_inv, add_comm, ← le_sub_iff_add_le, div_le_iff₀ (two_pos.trans h₂),
      mul_comm]
    exact ((div_lt_iff₀ (sub_pos.mpr he)).mp h₃).le
  obtain ⟨v, hv, C, hC, hshort, k, hk, ⟨s⟩⟩ :=
    exists_candidates (K := K) hD hB (two_pos.trans hL).le (half_pos hε)
  obtain ⟨R, hR⟩ := lift_matrix hv
  refine ⟨v, max R (2 * C), le_max_of_le_right (by positivity),
    2 * k, by positivity, fun m hm => ?_⟩
  obtain ⟨s'⟩ := s.repeatBlock (one_lt_two.trans hL).le hm
  obtain ⟨T, f, hf, hsmall, hp⟩ := s'.encode hB hL hC hshort
  obtain ⟨M, hM, hdvd, ht⟩ := hR T
  refine ⟨⟨m * k, mul_left_comm .., M, f, fun x i => by rw [ht, hf], hdvd⟩, ?_⟩
  refine ⟨fun i j σ => le_max_of_le_left (hM i j σ),
    fun x i σ => le_max_of_le_right (hsmall x i σ),
    hp.trans ((mul_le_mul_of_nonneg_right hLe (sq_nonneg _)).trans_eq ?_)⟩
  rw [← exp_add, ← exp_nat_mul, ← exp_nat_mul, ← exp_add]
  congr 1
  push_cast
  ring

end OAI.NumberTheory.Beal.Width

end
end

/- OAI/NumberTheory/Beal/Width/Low.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Width

open NumberField Module OAI.NumberTheory.Transcendence.Arith Real
open IsDedekindDomain

structure Low (K : Type) [Field K] [NumberField K] (D : ℕ) where
  gt : 1 < D
  ι : Type
  [fin : Fintype ι]
  v : ι → FinPlace K
  inj : Function.Injective v
  m : ι → ℕ
  pos : ∀ i, 0 < m i
  factor : Ideal.span {(D : 𝓞 K)} = ∏ i, (v i).asIdeal ^ m i

instance instNumberTheoryBealWidthLowLowfin : OAI.fieldType (@Low.fin) := @Low.fin

variable {K : Type} [Field K] [NumberField K] {D : ℕ}

theorem low_exists (hD : 1 < D) : Nonempty (Low K D) := by
  classical
  let I := Ideal.span {(D : 𝓞 K)}
  have hI : I ≠ 0 := mt Ideal.span_singleton_eq_bot.mp (by exact_mod_cast (by omega : D ≠ 0))
  let m (v : FinPlace K) := (Associates.mk v.asIdeal).count (Associates.mk I).factors
  let s := Set.Finite.toFinset (Ideal.hasFiniteMulSupport hI)
  refine ⟨⟨hD, s, Subtype.val, Subtype.val_injective, fun i => m i, ?_, ?_⟩⟩
  · intro i
    have h : i.val.asIdeal ^ m i ≠ 1 := Set.Finite.mem_toFinset _ |>.mp i.property
    exact Nat.pos_of_ne_zero fun he => h (by rw [he, pow_zero])
  · have h := Ideal.finprod_heightOneSpectrum_factorization hI
    rw [finprod_def, dite_eq_left (Ideal.hasFiniteMulSupport hI), ← Finset.prod_attach] at h
    exact h.symm

namespace Low
variable (L : Low K D)

abbrev prime (i : L.ι) : Ideal (𝓞 K) := (L.v i).asIdeal
abbrev k (i : L.ι) : Type := Res (L.v i)
abbrev red (i : L.ι) : 𝓞 K →+* L.k i := Res.red (L.v i)

theorem prime_inj : Function.Injective L.prime :=
  fun _ _ h => L.inj (HeightOneSpectrum.ext h)

theorem dvd_iff (x : 𝓞 K) : (D : 𝓞 K) ∣ x ↔ ∀ i, x ∈ L.prime i ^ L.m i := by
  rw [← Ideal.mem_span_singleton, L.factor, Ideal.prod_eq_iInf_of_pairwise_isCoprime]
  · simp [prime]
  · exact fun _ _ _ _ h => (HeightOneSpectrum.isCoprime_of_ne _ _ (L.inj.ne h)).pow

theorem mem (i : L.ι) : (D : 𝓞 K) ∈ L.prime i ^ L.m i :=
  (L.dvd_iff _).mp dvd_rfl i

theorem prod_card :
    ∏ i, Fintype.card (L.k i) ^ L.m i = D ^ finrank ℚ K := by
  have h := congrArg Ideal.absNorm L.factor
  rw [Ideal.absNorm_span_singleton, Algebra.norm_natCast, RingOfIntegers.rank, Int.natAbs_pow,
    Int.natAbs_natCast, map_prod] at h
  simpa only [k, Res.card, map_pow] using h.symm

theorem crt (n : L.ι → ℕ) (x : L.ι → 𝓞 K) :
    ∃ y, ∀ i, y - x i ∈ L.prime i ^ n i := by
  obtain ⟨y, h⟩ := exists_forall_sub_mem_ideal (s := Finset.univ) L.prime n
    (fun i _ => (L.v i).prime) (fun _ _ _ _ => L.prime_inj.ne) (fun i => x i)
  exact ⟨y, fun _ => h _ (Finset.mem_univ _)⟩

theorem exists_uniformizer : ∃ x, ∀ i, (L.v i).intValuation x = WithZero.exp (-1) := by
  choose x hx using fun i => (L.v i).intValuation_exists_uniformizer
  obtain ⟨y, hy⟩ := L.crt (fun _ => 2) x
  refine ⟨y, fun i => ?_⟩
  rw [← hx i]
  apply Valuation.map_eq_of_sub_lt
  rw [hx i]
  exact (((L.v i).intValuation_le_pow_iff_mem _ 2).mpr (hy i)).trans_lt
    (WithZero.exp_lt_exp.mpr (by decide))

def δ : 𝓞 K := L.exists_uniformizer.choose

theorem val_delta_pow (i : L.ι) (b : ℕ) :
    (L.v i).intValuation (L.δ ^ b) = WithZero.exp (-(b : ℤ)) := by
  rw [δ, map_pow, L.exists_uniformizer.choose_spec]
  simp

theorem delta_pow_mem (i : L.ι) (b : ℕ) : L.δ ^ b ∈ L.prime i ^ b :=
  ((L.v i).intValuation_le_pow_iff_mem ..).mp (L.val_delta_pow i b).le

theorem dvd_delta_pow : ∃ b : ℕ, (D : 𝓞 K) ∣ L.δ ^ b := by
  obtain ⟨b, h⟩ := Finite.exists_le L.m
  exact ⟨b, (L.dvd_iff _).mpr fun i => Ideal.pow_le_pow_right (h i) (L.delta_pow_mem i b)⟩

def Prefix (i : L.ι) (b : ℕ) := 𝓞 K ⧸ (L.prime i ^ (b + 1))
deriving CommRing

instance (i : L.ι) (b : ℕ) : Finite (L.Prefix i b) :=
  Ideal.finiteQuotientOfFreeOfNeBot _ (pow_ne_zero _ (L.v i).ne_bot)

def clip (i : L.ι) (b : ℕ) : 𝓞 K →+* L.Prefix i b := Ideal.Quotient.mk _

theorem clip_zero {i : L.ι} {b : ℕ} {x : 𝓞 K} :
    L.clip i b x = 0 ↔ x ∈ L.prime i ^ (b + 1) :=
  Ideal.Quotient.eq_zero_iff_mem

theorem prefix_char {i : L.ι} {b : ℕ} (hb : b < 2 * L.m i) :
    ((D ^ 2 : ℕ) : L.Prefix i b) = 0 := by
  rw [← map_natCast (L.clip i b), clip_zero, Nat.cast_pow]
  apply Ideal.pow_le_pow_right hb
  rw [two_mul, pow_add, pow_two]
  exact Ideal.mul_mem_mul (L.mem i) (L.mem i)

theorem clip_shift_zero (i : L.ι) (b : ℕ) (x : 𝓞 K) :
    L.clip i b (L.δ ^ b * x) = 0 ↔ L.red i x = 0 := by
  rw [clip_zero, prime, ← HeightOneSpectrum.intValuation_le_pow_iff_mem, map_mul,
    val_delta_pow, Nat.cast_add, neg_add, WithZero.exp_add,
    mul_le_mul_iff_right₀ WithZero.exp_pos, HeightOneSpectrum.intValuation_le_pow_iff_mem,
    pow_one, red, Res.red_eq_zero]

def insertLast (i : L.ι) (b : ℕ) : L.k i →+ L.Prefix i b :=
  (L.red i).toAddMonoidHom.liftOfSurjective (Res.red_surjective _)
    ⟨(L.clip i b).toAddMonoidHom.comp (AddMonoidHom.mulLeft (L.δ ^ b)),
      fun _ => (L.clip_shift_zero i b _).mpr⟩

theorem insertLast_red (i : L.ι) (b : ℕ) (x : 𝓞 K) :
    L.insertLast i b (L.red i x) = L.clip i b (L.δ ^ b * x) :=
  AddMonoidHom.liftOfRightInverse_comp_apply ..

theorem insertLast_inj (i : L.ι) (b : ℕ) : Function.Injective (L.insertLast i b) := by
  rw [injective_iff_map_eq_zero]
  intro y
  obtain ⟨x, rfl⟩ := (Res.red_surjective (L.v i) : Function.Surjective (L.red i)) y
  rw [insertLast_red]
  exact (L.clip_shift_zero ..).mp

def rep (i : L.ι) (y : L.k i) : 𝓞 K := (Res.red_surjective _ y).choose
theorem red_rep (i : L.ι) (y : L.k i) : L.red i (L.rep i y) = y :=
  (Res.red_surjective _ y).choose_spec

def table (z : ∀ i, Fin (L.m i) → L.k i) : 𝓞 K :=
  (L.crt L.m (fun i => ∑ k : Fin (L.m i), L.δ ^ k.val * L.rep i (z i k))).choose

abbrev len (q : ℕ) (i : L.ι) : ℕ := L.m i * q

abbrev Digits (q : ℕ) := ∀ i, Fin (L.len q i) → L.k i

variable {q : ℕ}

def signal (z : L.Digits q) (j : Fin q) : 𝓞 K :=
  L.table (fun i k => z i (finProdFinEquiv (k, j)))

theorem signal_lead (z : L.Digits q) (j : Fin q) (i : L.ι) :
    L.signal z j -
        (∑ k : Fin (L.m i), L.δ ^ k.val * L.rep i (z i (finProdFinEquiv (k, j)))) ∈
      L.prime i ^ L.m i :=
  (L.crt _ _).choose_spec i

theorem bound_signal : ∃ B : ℝ, 0 ≤ B ∧ ∀ {q} (z : L.Digits q), Small B (L.signal z) := by
  obtain ⟨B, h⟩ := Finite.exists_le
    (fun (p : (K →+* ℂ) × (∀ i, Fin (L.m i) → L.k i)) => ‖embO p.1 (L.table p.2)‖)
  exact ⟨max 0 B, le_max_left .., fun z j σ => le_max_of_le_right (h (σ, _))⟩

theorem card_digits : Nat.card (L.Digits q) = (D ^ finrank ℚ K) ^ q := by
  classical
  rw [Digits, Nat.card_eq_fintype_card, Fintype.card_pi, ← L.prod_card, ← Finset.prod_pow]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [Fintype.card_fun, Fintype.card_fin, len, pow_mul]

theorem log_sum :
    ∑ i, L.m i * log (Nat.card (L.k i)) = finrank ℚ K * log D := by
  have h := congrArg (fun n : ℕ => log (n : ℝ)) L.prod_card
  simp only [Nat.cast_prod, Nat.cast_pow] at h
  rw [Real.log_prod (by intros; positivity)] at h
  simpa only [Nat.card_eq_fintype_card, log_pow] using h

end Low

end OAI.NumberTheory.Beal.Width

end
end
end

/- OAI/NumberTheory/Beal/Width/Setup.lean -/
section
noncomputable section

namespace OAI.NumberTheory.Beal.Width

open NumberField Module OAI.NumberTheory.Transcendence.Arith Real Filter Matrix
open scoped BigOperators

section

structure Setup (K : Type) [Field K] [NumberField K] (D : ℕ) where
  angle : Angle
  q : ℕ
  pos : 0 < q
  aux : FinPlace K
  L : Low K D
  S : Shape aux D q

variable {K : Type} [Field K] [NumberField K] {D : ℕ}

namespace Setup
variable (P : Setup K D)

instance : NeZero P.q := ⟨P.pos.ne'⟩

def stage : Stage K P.q := ⟨P.L.δ, P.S.M⟩

def packet {A : Type} (l : A → Leaf K P.q) : Packet K P.q A :=
  ⟨P.angle, P.stage, l⟩

def mix (x : Fin P.q → 𝓞 K) (z : P.L.Digits P.q) (j : Fin P.q) : 𝓞 K :=
  D * x j + P.L.signal z j

open scoped Classical in
def expand (l : Leaf K P.q) : Leaf K P.q :=
  ⟨l.α × P.L.Digits P.q, fun x => P.mix (l.sig x.1) x.2⟩

def leaf (n : ℕ) : Leaf K P.q :=
  Nat.rec P.S.leaf (fun _ => P.expand) n

def family : Family K := ⟨P.q, P.angle, P.stage, P.leaf⟩

theorem leaf_zero : P.leaf 0 = P.S.leaf := rfl
theorem leaf_succ (n) : P.leaf (n+1) = P.expand (P.leaf n) := rfl

include P in
theorem D_two : (2 : ℝ) ≤ D := by exact_mod_cast P.L.gt
include P in
theorem D_pos : (0 : ℝ) < D := two_pos.trans_le P.D_two

theorem width_expand (l) : (P.expand l).width = l.width + log D := by
  have hc : Fintype.card (P.expand l).α = Fintype.card l.α * (D ^ (finrank ℚ K)) ^ P.q := by
    rw [← Nat.card_eq_fintype_card]
    change Nat.card (l.α × P.L.Digits P.q) = _
    rw [Nat.card_prod, P.L.card_digits, Nat.card_eq_fintype_card]
  have hD := P.D_pos
  have he : 0 < (finrank ℚ K) := Module.finrank_pos
  rw [Leaf.width, Leaf.width, hc, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
    log_mul (by positivity) (by positivity), log_pow, log_pow, add_div, ← mul_assoc,
    mul_div_cancel_left₀ _ (mul_ne_zero (Nat.cast_ne_zero.mpr P.pos.ne')
      (Nat.cast_ne_zero.mpr he.ne'))]

theorem width (n) : (P.leaf n).width = start P.aux + n * log D := by
  induction n with
  | zero => rw [leaf_zero, Shape.width _ P.pos, Nat.cast_zero, zero_mul, add_zero]
  | succ n ih =>
    rw [leaf_succ, width_expand, ih, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_assoc]

structure Static (g : Rate) (ε : ℝ) : Prop where
  q_lo : g.n 10000000 ≤ P.q
  q_hi : P.q ≤ g.n 100000000
  m_le (i : P.L.ι) : P.L.m i ≤ g.n 1
  step_log : (finrank ℚ K) * log D ≤ g.r 1
  launch_log : log (Nat.card (Res P.aux)) ≤ g.r 1
  width_zero : (P.leaf 0).width ≤ g.r 10
  shaped (n : ℕ) : (P.leaf n).Shaped ε
  tame (n : ℕ) : P.stage.Tame (P.leaf n) (g.r 10)

end Setup

end

variable {K : Type} [Field K] [NumberField K] {D : ℕ}

namespace Setup
variable (P : Setup K D)

section
variable {B : ℝ} (hB : 0 ≤ B) (hlo : ∀ z : P.L.Digits P.q, Small B (P.L.signal z))
include hB hlo

private theorem margin_mix (x z j σ) :
    ‖embO σ (P.mix x z j)‖ + B ≤ D * (‖embO σ (x j)‖ + B) := by
  rw [mix, map_add, map_mul, map_natCast]
  refine (add_le_add_left (norm_add_le ..) _).trans ?_
  rw [norm_mul, Complex.norm_natCast, mul_add, add_assoc]
  exact add_le_add_right
    ((add_le_add_left (hlo z j σ) _).trans (by rw [← two_mul]; gcongr; exact P.D_two)) _

private theorem power_mix (x z) :
    power B (P.mix x z) ≤ (D : ℝ) ^ 2 * power B x := by
  simp only [power, Finset.mul_expect]
  refine Finset.expect_le_expect fun j _ => Finset.expect_le_expect fun σ _ => ?_
  rw [mul_add, mul_one, ← mul_pow]
  exact add_le_add (one_le_pow₀ (one_le_two.trans P.D_two))
    (pow_le_pow_left₀ (by positivity) (P.margin_mix hB hlo x z j σ) _)

open scoped Classical in
private theorem power_expand (l : Leaf K P.q) :
    𝔼 y, power B ((P.expand l).sig y) ≤ (D : ℝ) ^ 2 * 𝔼 x, power B (l.sig x) := by
  change 𝔼 y : l.α × P.L.Digits P.q, power B (P.mix (l.sig y.1) y.2) ≤ _
  rw [← Finset.univ_product_univ, Finset.expect_product, Finset.mul_expect]
  exact Finset.expect_le_expect fun x _ =>
    Finset.expect_le Finset.univ_nonempty (fun z _ => P.power_mix hB hlo (l.sig x) z)

variable {C ε : ℝ} (hs : P.S.Bounds B ε C)
include hs

private theorem power_le (n) :
    𝔼 x, power B ((P.leaf n).sig x) ≤ exp ((P.leaf n).width + sphereTerm K + ε) ^ 2 := by
  induction n with
  | zero =>
    rw [leaf_zero, P.S.width P.pos]
    exact hs.power_le
  | succ n ih =>
    rw [leaf_succ, width_expand]
    refine (P.power_expand hB hlo _).trans <|
      (mul_le_mul_of_nonneg_left ih (sq_nonneg _)).trans_eq ?_
    rw [add_comm _ (log D), add_assoc (log D), add_assoc (log D), exp_add (log D),
      exp_log P.D_pos, mul_pow]

private theorem shaped (n) : (P.leaf n).Shaped ε := by
  rw [Leaf.Shaped, div_le_iff₀' two_pos, log_le_iff_le_exp (by positivity),
    two_mul, exp_add, ← pow_two, add_sub_assoc]
  refine le_trans ?_ (P.power_le hB hlo hs n)
  calc
    _ = 𝔼 x, 𝔼 i, 𝔼 σ : K →+* ℂ, (1 + ‖embO σ ((P.leaf n).sig x i)‖ ^ 2) := by
      simp only [Finset.expect_add_distrib, Fintype.expect_const]
      congr 1
      refine Eq.trans ?_ (Finset.expect_comm ..).symm
      exact Finset.expect_congr rfl fun _ _ => Finset.expect_comm ..
    _ ≤ _ := by
      unfold power
      gcongr
      exact le_add_of_nonneg_right hB

private theorem signal_le {R : ℝ} (hR : 0 ≤ R) (hR' : C + B ≤ R) (n x) :
    Small (R * exp (P.leaf n).width) ((P.leaf n).sig x) := by
  intro j σ
  refine (le_add_of_nonneg_right hB).trans ?_
  induction n with
  | zero =>
    have e : 1 ≤ exp (start P.aux) := one_le_exp_iff.mpr (by
      unfold start
      exact div_nonneg (log_nonneg (by exact_mod_cast Fintype.card_pos)) (by positivity))
    refine (add_le_add_left (hs.signal x j σ) _).trans (hR'.trans ?_)
    rw [leaf_zero, P.S.width P.pos]
    exact le_mul_of_one_le_right hR e
  | succ n ih =>
    refine (P.margin_mix hB hlo ((P.leaf n).sig x.1) x.2 j σ).trans <|
      (mul_le_mul_of_nonneg_left (ih x.1) P.D_pos.le).trans_eq ?_
    rw [leaf_succ, width_expand, exp_add, exp_log P.D_pos, mul_comm (D : ℝ), mul_assoc]

end

section
variable {R : ℝ} (hR : 1 ≤ R) (hq : (P.q : ℝ) ≤ R)
include hR hq

omit hR in
private theorem sum_le {f : Fin P.q → 𝓞 K} {σ : K →+* ℂ} {u : ℝ} (hu : 0 ≤ u)
    (h : ∀ i, ‖embO σ (f i)‖ ≤ u) :
    ‖embO σ (∑ i, f i)‖ ≤ R * u := by
  rw [map_sum]
  refine (norm_sum_le_of_le _ (fun i _ => h i)).trans ?_
  simpa using mul_le_mul_of_nonneg_right hq hu

private theorem gate_le (hM : ∀ i, Small R (P.S.M i)) (hd : ∀ σ, ‖embO σ P.L.δ‖ ≤ R)
    {x y : Fin P.q → 𝓞 K} {u : ℝ} (hu : 0 ≤ u)
    (hx : Small (R * u) x) (hy : Small (R * u) y) :
    Small (R ^ 9 * u ^ 2) (P.stage.gate x y) := by
  have hR₀ := zero_le_one.trans hR
  let V := R * (R * (R * u))
  have hV : 0 ≤ V := by positivity
  intro k σ
  have hv (z : Fin P.q → 𝓞 K) (hz : Small (R * u) z) (i) :
      ‖embO σ ((P.stage.M *ᵥ z) i)‖ ≤ V := by
    rw [mulVec, dotProduct]
    refine P.sum_le hq (by positivity) (fun j => ?_)
    rw [map_mul, norm_mul]
    exact mul_le_mul (hM i j σ) (hz j σ) (norm_nonneg _) hR₀
  rw [Stage.gate, Stage.mul, show R ^ 9 * u ^ 2 = R * (R * (R * (V * V))) by unfold V; ring]
  refine P.sum_le hq (by positivity) (fun i =>
    P.sum_le hq (by positivity) (fun j => ?_))
  have h := mul_le_mul (hv x hx i) (hv y hy j) (norm_nonneg _) hV
  split_ifs
  · rw [map_mul, norm_mul]
    exact h.trans (le_mul_of_one_le_left (by positivity) hR)
  · rw [map_mul, norm_mul, map_mul, norm_mul]
    exact mul_le_mul (hd σ) h (by positivity) hR₀
  · rw [map_zero, norm_zero]
    positivity

private theorem tame {B ε C c : ℝ} (hB : 0 ≤ B)
    (hlo : ∀ z : P.L.Digits P.q, Small B (P.L.signal z))
    (hs : P.S.Bounds B ε C)
    (hR' : C + B ≤ R) (hd : ∀ σ, ‖embO σ P.L.δ‖ ≤ R) (hc : R ^ 9 ≤ exp c)
    (n : ℕ) : P.stage.Tame (P.leaf n) c := by
  have hx := P.signal_le hB hlo hs (zero_le_one.trans hR) hR' n
  constructor
  · intro σ x i
    rw [exp_add, mul_comm]
    exact (hx x i σ).trans (mul_le_mul_of_nonneg_right
      ((le_self_pow₀ hR (by decide)).trans hc) (exp_pos _).le)
  · intro σ x y i
    rw [exp_add, two_mul, exp_add, ← pow_two, mul_comm]
    have hM : ∀ i, Small R (P.S.M i) := fun i j τ =>
      (hs.mat i j τ).trans ((le_add_of_nonneg_right hB).trans hR')
    exact (P.gate_le hR hq hM hd (exp_pos _).le (hx x) (hx y) i σ).trans
      (mul_le_mul_of_nonneg_right hc (sq_nonneg _))

end

end Setup

private theorem rate_pow (g : Rate) :
    g.r 100000000 ^ 9 ≤ exp (g.r 10) := by
  rw [g.r_pow, ← log_le_iff_le_exp (g.r_pos _), g.log_r]
  have hr1 := g.r_pos 1
  have hr10 := g.r_pos 10
  have hbase := g.cast_base_pos
  have h1 : ((100000000 * (9 : ℤ) : ℤ) : ℝ) ≤ g.r 1 :=
    le_trans (by norm_num) g.big.le
  exact le_trans (mul_le_mul_of_nonneg_left (log_le_self (by positivity)) (by positivity))
    ((mul_le_mul_of_nonneg_right h1 (by positivity)).trans (by
      rw [← g.r_add]; exact g.r_strictMono.monotone (by decide)))

theorem exists_setup (hD : 1 < D) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ g in atTop, ∀ a : Angle, ∃ P : Setup K D, P.angle = a ∧ P.Static g ε := by
  obtain ⟨L⟩ := low_exists (K := K) hD
  obtain ⟨B, hB, hlo⟩ := L.bound_signal
  obtain ⟨v, C, _hC, b, hb, hs⟩ := exists_shapes (K := K) (one_pos.trans hD) hB hε
  obtain ⟨M, hM⟩ := Finite.exists_le L.m
  obtain ⟨E, hE⟩ := Finite.exists_le fun σ => ‖embO σ L.δ‖
  filter_upwards [Rate.big_n b, Rate.big_n M, Rate.big_r E,
    Rate.big_r (C + B), Rate.big_r (start v), Rate.big_r (log (Nat.card (Res v))),
    Rate.big_r (finrank ℚ K * log D)] with g hb' hm he hc hw hl hd a
  obtain ⟨S, hS⟩ := hs _ (g.n_pos 10000000)
  let P : Setup K D := ⟨a, _, Nat.mul_pos (g.n_pos _) hb, v, L, S⟩
  have hq : P.q ≤ g.n 100000000 := (Nat.mul_le_mul_left _ hb').trans (by
    rw [← g.n_add]; exact g.n_strictMono.monotone (by decide))
  have hr : g.r 1 ≤ g.r 100000000 := g.r_strictMono.monotone (by decide)
  refine ⟨P, rfl, {
    q_lo := Nat.le_mul_of_pos_right _ hb
    q_hi := hq
    m_le := fun i => (hM i).trans hm
    step_log := hd
    launch_log := hl
    width_zero := ?_
    shaped := P.shaped hB hlo hS
    tame := P.tame ?_ ?_ hB hlo hS (hc.trans hr)
      (fun σ => (hE σ).trans (he.trans hr)) (rate_pow g)
  }⟩
  · rw [P.leaf_zero, P.S.width P.pos]
    exact hw.trans (g.r_strictMono.monotone (by decide))
  · rw [← g.r_zero]
    exact g.r_strictMono.monotone (by decide)
  · exact (Nat.cast_le (α := ℝ)).mpr hq |>.trans_eq (g.cast_n _)

end OAI.NumberTheory.Beal.Width

end
end

/- OAI/NumberTheory/Beal/Width/Algebra.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Width

open NumberField Matrix

variable {K : Type} [Field K] {q : ℕ}

def twist (S : Stage K q) (k i j : Fin q) : 𝓞 K :=
  if i.val + j.val = k.val then 1 else if i.val + j.val = k.val + q then S.δ else 0

theorem mul_sum (S : Stage K q) (x y) (k) :
    S.mul x y k = ∑ i, ∑ j, twist S k i j * (x i * y j) := by
  simp [Stage.mul, twist, ite_mul]

variable [NumberField K] {D : ℕ}

namespace Setup
variable (P : Setup K D)

theorem gate_mix (x y z w k) :
    P.stage.gate (P.mix x z) (P.mix y w) k =
      D ^ 2 * P.stage.gate x y k +
      D * P.stage.gate x (P.L.signal w) k +
      P.stage.gate (P.L.signal z) (P.mix y w) k := by
  have h (x z) : P.mix x z = (D : 𝓞 K) • x + P.L.signal z := rfl
  simp only [Stage.gate, mul_sum, h, mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem launch_red (x : Bool × Fin P.S.d → Res P.aux) (k : Fin P.q) :
    Res.red P.aux (P.stage.gate (P.S.sig (fun i => x (false, i)))
      (P.S.sig (fun i => x (true, i))) k) = Segre.coeff x k := by
  have h := P.S.len
  have hd : P.S.d ≤ P.q := by omega
  have miss (i : Fin P.q) (hi : i ∉ Set.range (Fin.castLE hd)) :
      ¬i.val < P.S.d := fun e => hi ⟨⟨_, e⟩, rfl⟩
  simp only [Stage.gate, mul_sum, map_sum, map_mul, stage, P.S.target, Segre.coeff]
  symm
  refine Fintype.sum_of_injective _ (Fin.castLE_injective hd) _ _ (fun i hi => ?_) (fun i => ?_)
  · simp [miss i hi]
  refine Fintype.sum_of_injective _ (Fin.castLE_injective hd) _ _ (fun j hj => ?_) (fun j => ?_)
  · simp [miss j hj]
  have e : i.val + j.val ≠ k.val + P.q := by omega
  by_cases a : i.val + j.val = k.val
  · simp [twist, a]
  · simp [twist, a, e]

def slot (a : ℕ) : Fin P.q := ⟨a % P.q, Nat.mod_lt _ P.pos⟩

private theorem twist_slot (r a b : ℕ) :
    ∃ c : ℕ, (a + b) / P.q = a / P.q + b / P.q + c ∧
      twist P.stage (P.slot r) (P.slot a) (P.slot b) =
        if (a + b) % P.q = r % P.q then P.L.δ ^ c else 0 := by
  refine ⟨_, Nat.add_div P.pos, ?_⟩
  have hr := Nat.mod_lt r P.pos
  simp only [twist, slot, stage, Nat.add_mod_eq_sub]
  by_cases hc : a % P.q + b % P.q < P.q
  · simp [hc, not_le.mpr hc, show a % P.q + b % P.q ≠ r % P.q + P.q by omega]
  · have he : a % P.q + b % P.q - P.q = r % P.q ↔
        a % P.q + b % P.q = r % P.q + P.q := by omega
    simp [hc, le_of_not_gt hc, he, show a % P.q + b % P.q ≠ r % P.q by omega]
    split <;> simp_all

abbrev N (i : P.L.ι) := P.L.len P.q i

abbrev Idx (i : P.L.ι) := Fin (P.N i) ⊕ Fin P.q

def deg {i : P.L.ι} : P.Idx i → ℕ
  | .inl a => a.val
  | .inr j => P.N i + j.val

variable (i : P.L.ι)

def term (x : Fin P.q → 𝓞 K) (z : P.L.Digits P.q) : P.Idx i → 𝓞 K
  | .inl a => P.L.δ ^ (a.val / P.q) * P.L.rep i (z i a)
  | .inr j =>
      (P.stage.M *ᵥ P.mix x z) j -
        ∑ k : Fin (P.L.m i), P.L.δ ^ k.val * P.L.rep i (z i (finProdFinEquiv (k, j)))

private theorem term_mem (x z) (a : P.Idx i) :
    P.term i x z a ∈ P.L.prime i ^ (P.deg a / P.q) := by
  cases a with
  | inl a => exact Ideal.mul_mem_right _ _ (P.L.delta_pow_mem i _)
  | inr j =>
    have hd : (P.N i + j.val) / P.q = P.L.m i := by
      rw [N, Low.len, mul_comm, Nat.mul_add_div P.pos, Nat.div_eq_of_lt j.isLt, add_zero]
    rw [term, deg, hd]
    have h : (P.stage.M *ᵥ P.mix x z) j - P.L.signal z j ∈ P.L.prime i ^ P.L.m i := by
      refine (P.L.dvd_iff _).mp ?_ i
      rw [← sub_add_sub_cancel _ (P.mix x z j)]
      exact dvd_add (dvd_trans (dvd_pow_self _ two_ne_zero) (P.S.sub_dvd ..))
        (by rw [mix, add_sub_cancel_right]; exact dvd_mul_right _ _)
    rw [← sub_add_sub_cancel _ (P.L.signal z j)]
    exact add_mem h (P.L.signal_lead z j i)

private theorem sum_term (x z) (j : Fin P.q) :
    (∑ a, if P.slot (P.deg a) = j then P.term i x z a else 0) =
      (P.stage.M *ᵥ P.mix x z) j := by
  have s1 (k : Fin (P.L.m i)) (j : Fin P.q) :
      P.slot (finProdFinEquiv (k, j)).val = j :=
    congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (k, j))
  have s2 (j : Fin P.q) : P.slot (P.N i + j.val) = j := by
    ext
    rw [slot]
    change _ % _ = _
    rw [N, Low.len, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  have s3 (k : Fin (P.L.m i)) (j : Fin P.q) :
      (finProdFinEquiv (k, j)).val / P.q = k.val :=
    congrArg (fun a => a.1.val) (finProdFinEquiv.symm_apply_apply (k, j))
  rw [Fintype.sum_sum_type, ← Equiv.sum_comp (finProdFinEquiv
    (m := P.L.m i) (n := P.q)), Fintype.sum_prod_type]
  simp only [deg, term, s1, s2, s3, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, add_sub_cancel]

def contrib (x y : Fin P.q → 𝓞 K) (z w : P.L.Digits P.q) (r : ℕ)
    (a b : P.Idx i) : 𝓞 K :=
  twist P.stage (P.slot r) (P.slot (P.deg a)) (P.slot (P.deg b)) *
    (P.term i x z a * P.term i y w b)

private theorem gate_contrib (x y) (z w) (r : ℕ) :
    P.stage.gate (P.mix x z) (P.mix y w) (P.slot r) =
      ∑ a, ∑ b, P.contrib i x y z w r a b := by
  have row (j : Fin P.q) :
      (∑ k, twist P.stage (P.slot r) j k *
        ((P.stage.M *ᵥ P.mix x z) j * (P.stage.M *ᵥ P.mix y w) k)) =
      ∑ b, twist P.stage (P.slot r) j (P.slot (P.deg b)) *
        ((P.stage.M *ᵥ P.mix x z) j * P.term i y w b) := by
    simp only [← P.sum_term i y w, Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    simp
  simp only [Stage.gate, mul_sum, row]
  rw [Finset.sum_comm]
  refine Eq.trans ?_ (Finset.sum_comm (f := fun b a => P.contrib i x y z w r a b))
  refine Finset.sum_congr rfl (fun b _ => ?_)
  simp only [← P.sum_term i x z, Finset.sum_mul, Finset.mul_sum, ite_mul, zero_mul, mul_ite,
    mul_zero]
  rw [Finset.sum_comm]
  simp [contrib]

private theorem contrib_high (x y) (z w) (r : ℕ) (a b : P.Idx i)
    (h : r < P.deg a + P.deg b) :
    P.L.clip i (r / P.q) (P.contrib i x y z w r a b) = 0 := by
  obtain ⟨c, hc, ht⟩ := P.twist_slot r (P.deg a) (P.deg b)
  rw [contrib, ht]
  split
  · rename_i he
    have hs : r / P.q < (P.deg a + P.deg b) / P.q := by
      apply lt_of_not_ge
      intro hf
      have e := Nat.mul_le_mul_left P.q hf
      apply h.not_ge
      simpa only [Nat.mod_add_div] using Nat.add_le_add he.le e
    rw [Low.clip_zero]
    apply Ideal.pow_le_pow_right hs
    rw [hc, pow_add, pow_add, mul_comm _ (_ ^ c)]
    exact Ideal.mul_mem_mul (P.L.delta_pow_mem ..)
      (Ideal.mul_mem_mul (P.term_mem ..) (P.term_mem ..))
  · rw [zero_mul, map_zero]

private theorem contrib_head (x y) (z w) (r : ℕ) (a b : Fin (P.N i)) (h : a.val + b.val = r) :
    P.L.clip i (r / P.q) (P.contrib i x y z w r (.inl a) (.inl b)) =
      P.L.insertLast i (r / P.q) (z i a * w i b) := by
  obtain ⟨c, hc, ht⟩ := P.twist_slot r a.val b.val
  rw [contrib, deg, deg, term, term, ht, ite_eq_left (by rw [h])]
  conv_rhs =>
    rw [← P.L.red_rep i (z i a), ← P.L.red_rep i (w i b), ← map_mul, Low.insertLast_red]
  rw [h] at hc
  congr 1
  rw [hc, pow_add, pow_add]
  ac_rfl

end Setup

def wi (n a : ℕ) := 2 * n - 1 - 2 * a

def wo (n r : ℕ) := 2 * n - 1 - r

namespace Setup
variable (P : Setup K D) (i : P.L.ι)

theorem carry (x : Bool → Fin P.q → 𝓞 K) (z : Bool → P.L.Digits P.q)
    (r : ℕ) (hr : r < 2 * P.N i - 1) :
    P.L.clip i (r / P.q)
      (P.stage.gate (P.mix (x false) (z false)) (P.mix (x true) (z true)) (P.slot r)) =
    P.L.insertLast i (r / P.q) (Segre.coeff (fun v : Bool × Fin (P.N i) => z v.1 i v.2) r) +
      ∑ a, ∑ b,
        if 2 * wo (P.N i) r < wi (P.N i) (P.deg a) + wi (P.N i) (P.deg b) then
          P.L.clip i (r / P.q) (P.contrib i (x false) (x true) (z false) (z true) r a b)
        else 0 := by
  rw [P.gate_contrib i, ← sub_eq_iff_eq_add, eq_comm]
  simp only [Segre.coeff, map_sum, ← Finset.sum_sub_distrib]
  have high (a : P.Idx i) (ha : a ∉ Set.range Sum.inl) : P.N i ≤ P.deg a := by
    cases a with
    | inl a => exact (ha ⟨_, rfl⟩).elim
    | inr j => exact Nat.le_add_right ..
  unfold wo wi
  refine Fintype.sum_of_injective _ Sum.inl_injective _ _ ?_ (fun a => ?_)
  · intro a ha
    refine Finset.sum_eq_zero fun b _ => ?_
    split
    · exact sub_self _
    rw [sub_zero]
    exact P.contrib_high i _ _ _ _ _ _ _ (by have := high a ha; omega)
  refine Fintype.sum_of_injective _ Sum.inl_injective _ _ ?_ (fun b => ?_)
  · intro b hb
    split
    · exact sub_self _
    rw [sub_zero]
    exact P.contrib_high i _ _ _ _ _ _ _ (by have := high b hb; omega)
  rw [deg, deg]
  split
  · rename_i h
    rw [ite_eq_right (by omega), sub_zero, P.contrib_head _ _ _ _ _ _ _ _ h]
  rw [map_zero]
  split
  · exact (sub_self _).symm
  rw [sub_zero]
  exact (P.contrib_high i _ _ _ _ _ _ _ (by rw [deg, deg]; omega)).symm

end Setup

end OAI.NumberTheory.Beal.Width

end
end
end

/- OAI/NumberTheory/Beal/Width/Gradient.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Width

open Real

def ig (n : ℕ) (s : ℝ) (a : ℕ) := 2 * s * wi n a

def og (n : ℕ) (s H : ℝ) (r : ℕ) := 2 * s * wo n r + H

def widen (g : Angle) (x : ℝ) := (1 + 2 * g.η) * x

def cap (g : Angle) (n : ℕ) (H : ℝ) (a : ℕ) := widen g (ig n (2 * H) a + H)

def center (n : ℕ) (s : ℝ) := 2 * s * n

variable {n : ℕ} {s H : ℝ}

theorem ig_nonneg (hs : 0 ≤ s) (n a : ℕ) : 0 ≤ ig n s a := by
  unfold ig; positivity

theorem ig_lb (hs : 0 ≤ s) (a : Fin n) : 2 * s ≤ ig n s a :=
  le_mul_of_one_le_right (by positivity) (by exact_mod_cast (show 1 ≤ wi n a by unfold wi; omega))

theorem ig_high {a : ℕ} (ha : n ≤ a) : ig n s a = 0 := by
  rw [ig, show wi n a = 0 by unfold wi; omega, Nat.cast_zero, mul_zero]

theorem og_nonneg (hs : 0 ≤ s) (hH : 0 ≤ H) (n r : ℕ) : 0 ≤ og n s H r := by
  unfold og; positivity

theorem center_nonneg (hs : 0 ≤ s) (n : ℕ) : 0 ≤ center n s := by
  unfold center; positivity

theorem ig_rev (s) (a : Fin n) :
    ig n s a + ig n s a.rev = 2 * center n s := by
  have h : wi n a + wi n a.rev = 2 * n := by
    unfold wi
    rw [Fin.val_rev]
    omega
  rw [ig, ig, ← mul_add, ← Nat.cast_add, h, Nat.cast_mul, Nat.cast_ofNat, center]
  ring

theorem og_rev (s H) (r : Fin (2 * n - 1)) :
    og n s H r + og n s H r.rev = 2 * (center n s + H) := by
  have h : wo n r + wo n r.rev = 2 * n := by
    unfold wo
    rw [Fin.val_rev]
    omega
  rw [og, og, add_add_add_comm, ← mul_add, ← Nat.cast_add, h, Nat.cast_mul, Nat.cast_ofNat,
    center]
  ring

@[simp] theorem og_zero (n : ℕ) (H : ℝ) (r : ℕ) : og n 0 H r = H := by simp [og]

@[simp] theorem ig_zero (n a : ℕ) : ig n 0 a = 0 := by simp [ig]

theorem correction_le (hs : 0 ≤ s) (hs' : H ≤ s) {a b r : ℕ}
    (h : 2 * wo n r < wi n a + wi n b) :
    2 * og n s H r ≤ ig n s a + ig n s b := by
  have h' : (2 : ℝ) * wo n r + 1 ≤ wi n a + (wi n b : ℝ) := by exact_mod_cast h
  unfold og ig
  linarith only [hs', mul_le_mul_of_nonneg_left h' hs]

theorem leading_eq (s H) (a b : Fin n) :
    2 * og n s H (a.val + b.val) = (ig n s a + H) + (ig n s b + H) := by
  have h : wi n a + wi n b = 2 * wo n (a.val + b.val) := by unfold wi wo; omega
  rw [og, ig, ig, add_add_add_comm _ H, ← mul_add, ← Nat.cast_add, h, Nat.cast_mul, Nat.cast_ofNat]
  ring

variable (g : Angle)

@[simp] theorem widen_zero : widen g 0 = 0 := mul_zero _

theorem widen_mono : Monotone (widen g) :=
  fun _ _ h => mul_le_mul_of_nonneg_left h (by have := g.pos; positivity)

theorem le_widen (hx : 0 ≤ s) : s ≤ widen g s :=
  le_mul_of_one_le_left hx (by linarith [g.pos])

theorem widen_compensates (hx : 0 ≤ s) :
    s ≤ (1 - g.η) * widen g s := by
  rw [widen, ← mul_assoc]
  apply le_mul_of_one_le_left hx
  linarith only [mul_nonneg g.pos.le (show 0 ≤ 1 - 2 * g.η by linarith [g.small])]

theorem le_cap (hH : 0 ≤ H) (n a : ℕ) : widen g (ig n (2 * H) a) ≤ cap g n H a :=
  widen_mono g (le_add_of_nonneg_right hH)

theorem cap_nonneg (hH : 0 ≤ H) (n a : ℕ) : 0 ≤ cap g n H a := by
  rw [← widen_zero g]
  exact (widen_mono g (ig_nonneg (by positivity) n a)).trans (le_cap g hH n a)

theorem coeff_rev {F : Type} [NonUnitalNonAssocSemiring F] (x : Bool × Fin n → F)
    (r : Fin (2 * n - 1)) :
    Segre.coeff (fun v => x (v.1, v.2.rev)) r = Segre.coeff x r.rev := by
  unfold Segre.coeff
  refine Fintype.sum_equiv Fin.revPerm _ _ (fun a =>
    Fintype.sum_equiv Fin.revPerm _ _ (fun b => ?_))
  have e : a.val + b.val = r.val ↔ a.rev.val + b.rev.val = r.rev.val := by
    rw [Fin.val_rev, Fin.val_rev, Fin.val_rev]
    omega
  simp only [e]
  rfl

def seg (n : ℕ) (H h : ℝ) :=
  H * g.ω * h * (2 * n * (1 - 10 * g.η) - √(2 * (n : ℝ)))

def val (n : ℕ) (H h : ℝ) :=
  seg g n H h + center n H * g.ω * (2 * n * h)

def spent (n : ℕ) (H h : ℝ) :=
  ∑ v : Bool × Fin n, cap g n H v.2 * g.ω * h

def gain (n : ℕ) (H h : ℝ) :=
  2 * val g n H h - spent g n H h

private theorem sum_ig (n : ℕ) (s : ℝ) :
    ∑ a : Fin n, ig n s a = n * center n s := by
  apply mul_left_cancel₀ (show (2 : ℝ) ≠ 0 from two_ne_zero)
  calc
    _ = (∑ a : Fin n, ig n s a) + ∑ a : Fin n, ig n s a.rev := by
      rw [two_mul, Fintype.sum_equiv Fin.revPerm (fun a : Fin n => ig n s a.rev)
        (fun a => ig n s a) (fun _ => rfl)]
    _ = _ := by
      simp only [← Finset.sum_add_distrib, ig_rev, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      ring

theorem spent_eq (n : ℕ) (H h : ℝ) :
    spent g n H h = 2 * n * H * (4 * n + 1) * (1 + 2 * g.η) * g.ω * h := by
  rw [spent, Fintype.sum_prod_type]
  dsimp only
  rw [Finset.sum_const, ← Finset.sum_mul, ← Finset.sum_mul]
  simp only [cap, widen, ← Finset.mul_sum, Finset.sum_add_distrib, sum_ig, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Fintype.card_bool, Nat.cast_ofNat]
  unfold center
  ring

def loss (u : ℝ) := (22 * g.η + 4 * (g.η * u)) * u + 2 * √u

theorem gain_eq (n : ℕ) (H h : ℝ) :
    gain g n H h =
      g.ω * h * (2 * n * H - H * loss g (2 * n)) := by
  rw [gain, val, seg, center, spent_eq, loss]
  ring

theorem gain_le_seg (n : ℕ) {H h : ℝ} (hH : 0 ≤ H) (hh : 0 ≤ h) :
    gain g n H h ≤ seg g n H h := by
  have e : 2 * (n : ℝ) - loss g (2 * n) ≤
      2 * n * (1 - 10 * g.η) - √(2 * (n : ℝ)) := by
    have hp := g.pos
    unfold loss
    linarith only [show 0 ≤ (12 * g.η + 4 * (g.η * (2 * n))) * (2 * n) + √(2 * (n : ℝ))
      by positivity]
  rw [gain_eq, mul_comm _ H, ← mul_sub, ← mul_assoc, mul_comm _ H, ← mul_assoc, seg]
  exact mul_le_mul_of_nonneg_left e (by have := g.omega_pos; positivity)

open NumberField WindowPrice

variable {K : Type} [Field K] [NumberField K] {D : ℕ}

def Setup.totalGain (P : Setup K D) (H : ℝ) :=
  ∑ i, gain P.angle (P.N i) H (log (Nat.card (P.L.k i)))

structure Run (P : Setup K D) (A : Type) [Fintype A] [DecidableEq A] where
  H : ℝ
  nonneg : 0 ≤ H
  l : A → Leaf K P.q
  B : Matrix A A (𝓞 K)
  unit : IsUnit B
  h : A → ℝ
  depth_le : ∀ a, h a ≤ H
  s : A → Multiset (Slot K)
  top : ℝ
  top_le : top ≤ H

namespace Run

variable {P : Setup K D} {A : Type} [Fintype A] [DecidableEq A] (r : Run P A)

def old := P.packet r.l
def large := P.packet (fun a => P.expand (r.l a))

def base := r.old.markers r.s r.top + r.old.taps r.B r.h
def core := r.large.markers r.s r.top + r.large.taps r.B r.h
def reserve := r.large.taps r.B (fun _ => r.H) (D ^ 2)

end Run

structure Pricing (c : Cost K) : Prop where
  launch {D : ℕ} (P : Setup K D) (t : ℝ) (ht : 0 ≤ t) :
    seg P.angle P.S.d t (log (Nat.card (Res P.aux))) ≤
      c ((P.packet (fun _ : Unit => P.S.leaf)).taps 1 (fun _ => t))
  step {D : ℕ} {P : Setup K D} {A : Type} [Fintype A] [DecidableEq A] (r : Run P A) :
    c r.base + Fintype.card A * P.totalGain r.H ≤ c (r.core + r.reserve)
  reserve {q : ℕ} {A : Type} [Fintype A] (P : Packet K q A) (base : Test K P.env)
      (B : Matrix A A (𝓞 K)) (h : A → ℝ) (H : ℝ) (hh : ∀ a, h a ≤ H)
      (m : ℕ) (hm : m ≠ 0) :
    c (base + P.taps B h + P.taps B (fun _ => H) m) ≤ c (base + P.taps B h) +
      P.angle.ω * q * ∑ a, ((H - h a) * (Module.finrank ℚ K * Real.log m))

end OAI.NumberTheory.Beal.Width

end
end
end
