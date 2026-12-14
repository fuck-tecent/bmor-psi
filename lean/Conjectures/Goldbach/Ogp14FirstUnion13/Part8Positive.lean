import Conjectures.Goldbach.Ogp14FirstUnion13.Part6Lattice
import Conjectures.Goldbach.Ogp14FirstUnion13.Part7Shifts
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.M02

-- Adapted from the local six-energy team, Parts 2 and 4.
namespace SixEnergy
noncomputable section
variable {W : WeierstrassCurve ℤ}
def reg (P : Fin 6 → (W.map (Int.castRingHom ℚ)).toAffine.Point) :=
  Matrix.det (Matrix.of fun i j => (ht (P i + P j) - ht (P i) - ht (P j))/2)
def boundB (P : Fin 6 → (W.map (Int.castRingHom ℚ)).toAffine.Point) :=
  Real.pi^3 * (reg (W := W) P)^((1:ℝ)/6)/(8*Radial.m)
end
end SixEnergy

open MeasureTheory Filter Finset Real
open scoped Classical Topology
noncomputable section
namespace SixEnergy.Positive

-- Work with the logarithm of the squared length scale so both sides of
-- the critical band have the same fixed additive slack.
def radius (d p l : ℝ) := exp ((log d + log p - log l) / 3)

lemma cube {d p l : ℝ} (hd : 0 < d) (hp : 0 < p) (hl : 0 < l) :
    (radius d p l)^3 = d * p / l := by
  apply Real.log_injOn_pos (Set.mem_Ioi.2 (by unfold radius; positivity)) (Set.mem_Ioi.2 (by positivity))
  rw [Real.log_pow, radius, Real.log_exp, Real.log_div (by positivity) hl.ne',
    Real.log_mul hd.ne' hp.ne']
  norm_num
  ring

lemma scaled {d p l : ℝ} (hd : 0 < d) (hp : 0 < p) (hl : 0 < l) :
    (radius d p l)^3 * (l / p^((1:ℝ)/4)) = d * p^((3:ℝ)/4) := by
  rw [cube hd hp hl, show (3:ℝ)/4 = 1 - 1/4 by norm_num, Real.rpow_sub hp, Real.rpow_one]
  field_simp

def left (d A H x : ℝ) := exp (log d / 3 + (x-H) / 4 - A/3 - |log Radial.m| / 4)
def right (d A x : ℝ) (N : ℕ) := exp (log d / 3 + x / 4 + A / 3 + 2*log N)
def extra (A : ℝ) (N : ℕ) := 2*A/3 + 2*log N + |log Radial.m| / 4

lemma left_large (d A H : ℝ) : Tendsto (left d A H) atTop atTop := by
  unfold left
  refine tendsto_exp_atTop.comp (tendsto_atTop_atTop.mpr ?_)
  intro b
  refine ⟨4*b + H + 4*A/3 + |log Radial.m| - 4*log d/3, fun x hx => ?_⟩
  linarith

lemma width {A H : ℝ} (hA : 0 ≤ A) (hH : 0 ≤ H) (d x : ℝ) {N : ℕ} (hN : 16 ≤ N) :
    left d A H x ≤ right d A x N ∧
    log (right d A x N) - log (left d A H x) ≤ H/4 + extra A N := by
  unfold left right extra
  rw [exp_le_exp, log_exp, log_exp]
  have hlog := log_nonneg (show (1:ℝ) ≤ N by exact_mod_cast (show 1 ≤ N by omega))
  constructor <;> linarith [abs_nonneg (log Radial.m)]

lemma bounds {d p l A H x : ℝ} (h₁ : x-H < log p) (h₂ : log p ≤ x)
    (h₃ : |log p - 4*log l| ≤ 4*A) {N : ℕ} (hN : 16 ≤ N) :
    Radial.m * left d A H x ^ 4 ≤ radius d p l ^ 4 ∧
    radius d p l * (N:ℝ)^2 ≤ right d A x N := by
  have hm := Shell.mpos
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  obtain ⟨hl,hu⟩ := abs_le.mp h₃
  unfold left radius right
  rw [← log_le_log_iff (by positivity) (by positivity),
    log_mul hm.ne' (by positivity), log_pow, log_pow, log_exp, log_exp,
    ← log_le_log_iff (mul_pos (exp_pos _) (pow_pos hn 2)) (exp_pos _),
    log_mul (by positivity) (by positivity), log_pow, log_exp, log_exp]
  push_cast
  constructor <;> linarith [le_abs_self (log Radial.m)]

end SixEnergy.Positive

open FiniteLevel Artin SieveIndex
namespace SixEnergy.Positive

variable {W : WeierstrassCurve ℤ}

-- Polarization adapted from the local Ogp14SixEnergy Part2Lattice.
namespace Polar
variable {E : WeierstrassCurve ℚ} [E.IsElliptic]

theorem ht_zero : ht (0 : E.toAffine.Point) = 0 := by
  have h := ht_law (0 : E.toAffine.Point) 0
  rw [zero_add, sub_zero] at h
  linarith

def pair (P Q : E.toAffine.Point) := (ht (P+Q) - ht P - ht Q)/2

omit [E.IsElliptic] in
theorem pair_symm (P Q : E.toAffine.Point) : pair P Q = pair Q P := by
  unfold pair
  rw [add_comm P Q]
  ring

theorem pair_self (P : E.toAffine.Point) : pair P P = ht P := by
  have h := ht_law P P
  rw [sub_self, ht_zero] at h
  unfold pair
  linarith

theorem pair_jensen (P Q T : E.toAffine.Point) :
    pair (P+Q) T + pair (P-Q) T = 2 * pair P T := by
  have h := ht_law (P+T) Q
  rw [show P+T+Q = P+Q+T by abel, show P+T-Q = P-Q+T by abel] at h
  unfold pair
  linarith [ht_law P Q]

theorem pair_double (P T : E.toAffine.Point) : pair (P+P) T = 2 * pair P T := by
  have h := pair_jensen P P T
  rw [sub_self, show pair (0 : E.toAffine.Point) T = 0 by
    simp [pair, ht_zero], add_zero] at h
  exact h

theorem pair_add (P Q T : E.toAffine.Point) :
    pair (P+Q) T = pair P T + pair Q T := by
  have h := pair_jensen (P+Q) (P-Q) T
  rw [show P+Q+(P-Q) = P+P by abel, show P+Q-(P-Q) = Q+Q by abel,
    pair_double, pair_double] at h
  linarith

def pairHom (T : E.toAffine.Point) : E.toAffine.Point →+ ℝ where
  toFun P := pair P T
  map_zero' := by simp [pair,ht_zero]
  map_add' P Q := pair_add P Q T

theorem expand {r : ℕ} (P : Fin r → E.toAffine.Point) (z : Fin r → ℤ) :
    ht (∑ i, z i • P i) =
      ∑ i, ∑ j, (z i : ℝ) * ((z j : ℝ) * ((ht (P i + P j) - ht (P i) - ht (P j))/2)) := by
  let T := ∑ i, z i • P i
  change ht T = _
  rw [← pair_self]
  change pairHom T (∑ i, z i • P i) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, zsmul_eq_mul]
  change (z i : ℝ) * pair (P i) T = _
  rw [pair_symm]
  change (z i : ℝ) * pairHom (P i) (∑ j, z j • P j) = _
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul, zsmul_eq_mul, show pairHom (P i) (P j) = pair (P i) (P j) from pair_symm _ _]
  rfl

end Polar

section
open Matrix Radial

def pairingMatrix (P : Fin 6 → (Curve W).Point) : M :=
  Matrix.of fun i j => Polar.pair (E := Rational W) (P i) (P j)

lemma height_eq [(Rational W).IsElliptic] (P : Fin 6 → (Curve W).Point) (z : Z) :
    ht (E := Rational W) (comb P z) = v z ⬝ᵥ (pairingMatrix P *ᵥ v z) := by
  refine (Polar.expand (E := Rational W) P z).trans ?_
  simp only [dotProduct, mulVec, pairingMatrix, of_apply, v, Polar.pair, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma finite_level [(Rational W).IsElliptic] (P : Fin 6 → (Curve W).Point)
    (hi : Free P) (C : ℝ) :
    {z : Z | v z ⬝ᵥ (pairingMatrix P *ᵥ v z) ≤ C}.Finite := by
  have hinj : Function.Injective (comb P) := by
    intro x y he
    apply sub_eq_zero.mp
    exact funext (hi (x - y) (show comb P (x - y) = 0 by rw [map_sub, he, sub_self]))
  obtain ⟨K,hK⟩ := converges (Rational W)
  have hf := WeierstrassCurve.Affine.finite_naiveHeight_le (Curve W) (2 * (K+C))
  refine (hf.preimage hinj.injOn).subset ?_
  intro z hz
  change v z ⬝ᵥ (pairingMatrix P *ᵥ v z) ≤ C at hz
  rw [← height_eq] at hz
  change (comb P z).naiveHeight ≤ _
  rw [← hx_eq (E := Rational W)]
  linarith [(le_abs_self _).trans (hK (comb P z)).2]

-- Round in the direction that makes the linear term of the quadratic
-- expansion nonpositive. The remaining error lies in a fixed cube.
lemma round_coord (x a : ℝ) : ∃ z : ℤ, |(z:ℝ) - x| ≤ 1 ∧ ((z:ℝ) - x) * a ≤ 0 := by
  rcases le_total 0 a with ha | ha
  · exact ⟨⌊x⌋, abs_le.mpr (by constructor <;> linarith [Int.floor_le x, Int.lt_floor_add_one x]),
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Int.floor_le x)) ha⟩
  · exact ⟨⌈x⌉, abs_le.mpr (by constructor <;> linarith [Int.le_ceil x, Int.ceil_lt_add_one x]),
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (Int.le_ceil x)) ha⟩

lemma cube_bound (A : M) (u : Fin 6 → ℝ) (hu : ∀ i, |u i| ≤ 1) :
    u ⬝ᵥ (A *ᵥ u) ≤ ∑ i, ∑ j, |A i j| := by
  simp only [mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  apply le_trans (le_abs_self _)
  rw [abs_mul, abs_mul]
  simpa only [one_mul, mul_one] using mul_le_mul (hu i)
    (mul_le_mul_of_nonneg_left (hu j) (abs_nonneg (A i j)))
    (by positivity) zero_le_one

lemma round_vector (A : M) (hA : Aᵀ = A) (x : Fin 6 → ℝ) (hx : x ⬝ᵥ (A *ᵥ x) ≤ 0) :
    ∃ z : Z, (∀ i, |v z i - x i| ≤ 1) ∧
      v z ⬝ᵥ (A *ᵥ v z) ≤ ∑ i, ∑ j, |A i j| := by
  choose z hz hz' using fun i => round_coord (x i) ((A *ᵥ x) i)
  let u := v z - x
  have hm : u ⬝ᵥ (A *ᵥ x) ≤ 0 := Finset.sum_nonpos fun i _ => hz' i
  have he : x ⬝ᵥ (A *ᵥ u) = u ⬝ᵥ (A *ᵥ x) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hA, dotProduct_comm]
  refine ⟨z,hz,?_⟩
  rw [show v z = u + x from (sub_add_cancel _ _).symm, mulVec_add, add_dotProduct,
    dotProduct_add, dotProduct_add, he]
  linarith only [hx, hm, cube_bound A u hz]

lemma definite (A : M) (hA : Aᵀ = A)
    (hf : ∀ C : ℝ, {z : Z | v z ⬝ᵥ (A *ᵥ v z) ≤ C}.Finite) : A.PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_,?_⟩
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hA]
  intro x hx
  rw [star_trivial]
  by_contra! h
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  change x i ≠ 0 at hi
  obtain ⟨B,hB⟩ := ((hf (∑ i, ∑ j, |A i j|)).image (fun z => v z i)).bddAbove
  let t := (B + 2) / x i
  have ht : (t • x) ⬝ᵥ (A *ᵥ (t • x)) ≤ 0 := by
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, ← sq]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h
  obtain ⟨z,hz,hz'⟩ := round_vector A hA (t • x) ht
  have hb : v z i ≤ B := hB ⟨z,hz',rfl⟩
  have hl := (abs_le.mp (hz i)).1
  rw [Pi.smul_apply, smul_eq_mul, show t * x i = B + 2 from div_mul_cancel₀ _ hi] at hl
  linarith

open scoped MatrixOrder in
lemma gram_factor (A : M) (hA : A.PosDef) :
    ∃ B : M, B.det ≠ 0 ∧ A = Bᵀ * B := by
  have hex : ∃ B : M, A = star B * B :=
    CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.posSemidef.nonneg
  obtain ⟨B,hB⟩ := hex
  rw [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at hB
  refine ⟨B, ?_, hB⟩
  have hp := hA.det_pos.ne'
  rw [hB, Matrix.det_mul, Matrix.det_transpose] at hp
  exact left_ne_zero_of_mul hp

open Module in
set_option maxHeartbeats 800000 in
lemma basis_lattice (B : M) (hB : B.det ≠ 0) :
    ∃ L : Submodule ℤ Shell.E, ∃ _ : DiscreteTopology L, ∃ _ : IsZLattice ℝ L,
      ∃ e : L ≃+ Z, ZLattice.covolume L volume = |B.det| ∧
        ∀ x : L, q B (e x) = Shell.height x := by
  let b := basisOfLinearIndependentOfCardEqFinrank
    (Matrix.linearIndependent_cols_of_det_ne_zero hB) (by simp)
  have hb : ⇑b = B.col := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  let K := Submodule.span ℤ (Set.range b)
  let c : Basis (Fin 6) ℤ K := b.restrictScalars ℤ
  have hc (i : Fin 6) : (↑(c i) : Fin 6 → ℝ) = B.col i := by
    exact (b.restrictScalars_apply ℤ i).trans (congrFun hb i)
  let f := EuclideanSpace.equiv (Fin 6) ℝ
  have hf : MeasurePreserving f volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 6)
  let L := ZLattice.comap ℝ K f.toLinearMap
  let g : K ≃ₗ[ℤ] L := ZLattice.comap_equiv ℝ K f.toLinearEquiv
  let e := g.symm.trans c.equivFun
  refine ⟨L,inferInstance,inferInstance,e.toAddEquiv,?_,?_⟩
  · have hmat : Matrix.of ((↑) ∘ c : Fin 6 → Fin 6 → ℝ) = Bᵀ := by
      ext i j
      exact congrFun (hc i) j
    rw [ZLattice.covolume_comap K volume volume hf, ZLattice.covolume_eq_det K c,
      hmat, Matrix.det_transpose]
  · intro x
    obtain ⟨z,rfl⟩ := e.symm.surjective x
    change q B (e (e.symm z)) = _
    rw [e.apply_symm_apply]
    have hcoord (i : Fin 6) : (↑(e.symm z) : Shell.E) i = (B *ᵥ v z) i := by
      change (↑(c.equivFun.symm z) : Fin 6 → ℝ) i = _
      rw [Basis.equivFun_symm_apply]
      simp [hc, Matrix.mulVec, dotProduct, v, zsmul_eq_mul, mul_comm]
    rw [Shell.height, EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ => by rw [hcoord i]

end

open Matrix in
-- The canonical pairing is a Gram matrix, with the factor of two already
-- included in ht. Discreteness follows from Northcott over the rationals.
theorem realize [(Rational W).IsElliptic] (P : Fin 6 → (Curve W).Point) (hi : Free P) :
    ∃ L : Submodule ℤ Shell.E, ∃ _ : DiscreteTopology L, ∃ _ : IsZLattice ℝ L,
      ∃ e : L ≃+ Radial.Z, ZLattice.covolume L volume ^ 2 = reg (W := W) P ∧
        ∀ x : L, ht (E := Rational W) (comb P (e x)) = Shell.height x := by
  have hs : (pairingMatrix P)ᵀ = pairingMatrix P := by
    ext i j
    exact Polar.pair_symm (E := Rational W) (P j) (P i)
  obtain ⟨B,hB,hgram⟩ := gram_factor _ (definite _ hs (finite_level P hi))
  obtain ⟨L,hL,hZ,e,hd,he⟩ := basis_lattice B hB
  refine ⟨L,hL,hZ,e,?_,?_⟩
  · change ZLattice.covolume L volume ^ 2 = (pairingMatrix P).det
    rw [hd, sq_abs, hgram, Matrix.det_mul, Matrix.det_transpose, sq]
  · intro x
    rw [height_eq, hgram, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, ← he x]
    simp only [dotProduct, Radial.q, sq]

def lift (P : Fin 6 → (Curve W).Point) {L : Submodule ℤ Shell.E}
    (e : L ≃+ Radial.Z) (x : Shell.E) : (Curve W).Point :=
  if h : x ∈ L then comb P (e ⟨x,h⟩) else 0

-- The kernel of the reduction map has index equal to its image size.
-- Vanishing is detected on x by the specialization in Artin.DivisionAux.
section

lemma sublattice {L : Submodule ℤ Shell.E} [DiscreteTopology L] [IsZLattice ℝ L]
    {G : Type} [AddCommGroup G] [Finite G] (F : L →+ G) :
    ∃ J : Submodule ℤ Shell.E, ∃ _ : DiscreteTopology J, ∃ _ : IsZLattice ℝ J,
        J ≤ L ∧ J.toAddSubgroup.relIndex L.toAddSubgroup = Nat.card F.range ∧
        ∀ x ∈ J, ∃ hx : x ∈ L, F ⟨x,hx⟩ = 0 := by
  let J := F.ker.toIntSubmodule.map L.subtype
  have hJ : J ≤ L := by
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  have htop : DiscreteTopology J :=
    (inferInstance : DiscreteTopology L).of_subset (show (J : Set Shell.E) ⊆ L from hJ)
  have hspan : IsZLattice ℝ J := by
    constructor
    apply top_unique
    rw [← IsZLattice.span_top (K := ℝ) (L := L)]
    apply Submodule.span_le.mpr
    intro x hx
    have hx' : Nat.card G • x ∈ J := by
      refine ⟨Nat.card G • (⟨x,hx⟩ : L),?_,rfl⟩
      change F _ = 0
      rw [map_nsmul,card_nsmul_eq_zero']
    have hs := Submodule.subset_span (R := ℝ) (show Nat.card G • x ∈ (J : Set Shell.E) from hx')
    have hu := (Submodule.span ℝ (J : Set Shell.E)).smul_mem ((Nat.card G : ℝ)⁻¹) hs
    rwa [← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ (by exact_mod_cast Nat.card_pos.ne')] at hu
  refine ⟨J,htop,hspan,hJ,?_,?_⟩
  · have he : J.toAddSubgroup.addSubgroupOf L.toAddSubgroup = F.ker := by
      ext x
      change (x : Shell.E) ∈ J ↔ x ∈ F.ker
      constructor
      · rintro ⟨y,hy,h⟩
        exact (show y = x from Subtype.ext h) ▸ hy
      exact fun h => ⟨x,h,rfl⟩
    rw [AddSubgroup.relIndex, he, AddSubgroup.index_ker]
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨x.property,hx⟩

-- Specialization arguments follow Artin.DivisionAux.rational and good_reduction.
open Artin.DivisionAux WeierstrassCurve OAI.NumberTheory.Transcendence Arith Local
lemma spec_vanish {p : ℕ} [Fact p.Prime] (R : Reduction W p)
    (ι : qbar →+* K p) (z : (Curve W).Point)
    (hz : specialize R ι (liftQ W z) = 0) :
    Denominator.vanishes W p z := by
  cases z with
  | zero => exact Or.inl rfl
  | some x y h =>
    refine Or.inr ⟨x,y,h,rfl,?_⟩
    by_contra hx
    obtain ⟨hx',_⟩ := rat_mod x hx
    have e : ∀ z : ℚ, ι (algebraMap ℚ qbar z) = (z : K p) := fun z => by simp
    have h' : (W.baseChange (K p)).toAffine.Nonsingular (x : K p) (y : K p) := by
      rw [← e x,← e y]
      exact (W.toAffine.baseChange_nonsingular
        (ι.toIntAlgHom.comp (Algebra.ofId ℚ qbar).toRingHom.toIntAlgHom).injective x y).mpr h
    have ee : specialize R ι (liftQ W (.some x y h)) = R.f (.some _ _ h') := by
      apply congrArg R.f
      apply Affine.Point.some.injEq _ _ _ _ _ _ |>.mpr
      exact ⟨e x,e y⟩
    obtain ⟨_,hs,es⟩ := R.some h' hx'
    exact Affine.Point.some_ne_zero hs (es.symm.trans (ee.symm.trans hz))

set_option maxHeartbeats 1200000 in
theorem reduction [(Rational W).IsElliptic] (P : Fin 6 → (Curve W).Point)
    {L : Submodule ℤ Shell.E} [DiscreteTopology L] [IsZLattice ℝ L] (e : L ≃+ Radial.Z) :
    ∀ᶠ p : ℕ in atTop, ∀ hp : p.Prime,
      letI : Fact p.Prime := ⟨hp⟩
      (red W p).Δ ≠ 0 ∧
      ∃ J : Submodule ℤ Shell.E, ∃ _ : DiscreteTopology J, ∃ _ : IsZLattice ℝ J,
        J ≤ L ∧ J.toAddSubgroup.relIndex L.toAddSubgroup =
          Nat.card (comb (fun i => canonical p (P i))).range ∧
        ∀ x ∈ J, Denominator.vanishes W p (lift P e x) := by
  let B := W.Δ.natAbs.primeFactors ∪ Finset.univ.biUnion (fun i =>
    (px (P i)).den.primeFactors ∪ (py (P i)).den.primeFactors)
  filter_upwards [eventually_gt_atTop (B.sup id)] with p hb
  intro hp
  let : Fact p.Prime := ⟨hp⟩
  have hn : p ∉ B := fun h => hb.not_ge (le_sup (f := id) h)
  have hd : (red W p).Δ ≠ 0 := by
    change (W.map (Int.castRingHom (ZMod p))).Δ ≠ 0
    rw [map_Δ]
    change (W.Δ : ZMod p) ≠ 0
    rw [ne_eq,ZMod.intCast_zmod_eq_zero_iff_dvd]
    intro h
    have he := (Rational W).isUnit_Δ.ne_zero
    rw [Rational,map_Δ] at he
    have hw : W.Δ ≠ 0 := fun e => he (by rw [e,map_zero])
    exact hn (Finset.mem_union_left _ (Nat.mem_primeFactors.mpr
      ⟨hp,by simpa using Int.natAbs_dvd_natAbs.mpr h,by simpa using hw⟩))
  obtain ⟨R⟩ := red_exists hd
  let ι : qbar →+* K p := Prime.PIT.Cyclic.emb ⟨p,hp⟩
  let Q := fun i => canonical p (P i)
  have h (i : Fin 6) : specialize R ι (liftQ W (P i)) = incl W p (Q i) := by
    have hi : p ∉ (px (P i)).den.primeFactors ∪ (py (P i)).den.primeFactors :=
      fun h => hn (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,h⟩))
    apply (rational R ι (P i) _ _).2
    · exact fun hx => hi (Finset.mem_union_left _
        (Nat.mem_primeFactors.mpr ⟨hp,hx,Rat.den_ne_zero _⟩))
    · exact fun hy => hi (Finset.mem_union_right _
        (Nat.mem_primeFactors.mpr ⟨hp,hy,Rat.den_ne_zero _⟩))
  let := ptFinite W p
  let F := (comb Q).comp e.toAddMonoidHom
  have hr : F.range = (comb Q).range := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨e x,rfl⟩
    · rintro ⟨x,rfl⟩
      exact ⟨e.symm x,by simp [F]⟩
  obtain ⟨J,hdJ,hzJ,hsub,hidx,hker⟩ := sublattice F
  rw [hr] at hidx
  refine ⟨hd,J,hdJ,hzJ,hsub,hidx,?_⟩
  intro x hx
  obtain ⟨hx',hz⟩ := hker x hx
  apply spec_vanish R ι
  rw [lift,dite_eq_left hx']
  change comb Q (e ⟨x,hx'⟩) = 0 at hz
  have hv := congrArg (incl W p) hz
  simp only [comb,AddMonoidHom.coe_mk,ZeroHom.coe_mk,map_sum,map_zsmul,h,map_zero] at hv ⊢
  exact hv

end

theorem hasse (W : WeierstrassCurve ℤ) {D d : ℝ} (hD : 0 < D) (hd : D < d) :
    ∀ᶠ p : ℕ in atTop, ∀ hp : p.Prime,
      letI : Fact p.Prime := ⟨hp⟩
      (red W p).Δ ≠ 0 → (Nat.card (Pt W p) : ℝ) * D ≤ d * p := by
  have ht : Tendsto (fun p : ℕ => √(p:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 4, ht.eventually (eventually_ge_atTop (3*D/(d-D))),
    ht.eventually (eventually_ge_atTop 1)] with p hp hl h1
  intro hprime
  let : Fact p.Prime := ⟨hprime⟩
  intro hgood
  let E := W.map (Int.castRingHom (ZMod p))
  have : E.IsElliptic := ⟨isUnit_iff_ne_zero.mpr hgood⟩
  have h2 : (2:ZMod p) ≠ 0 := by
    exact_mod_cast (show ((2:ℕ) : ZMod p) ≠ 0 from fun e =>
      Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega : 2 < p)
        ((CharP.cast_eq_zero_iff (ZMod p) p 2).mp e))
  have h3 : (3:ZMod p) ≠ 0 := by
    exact_mod_cast (show ((3:ℕ) : ZMod p) ≠ 0 from fun e =>
      Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) (by omega : 3 < p)
        ((CharP.cast_eq_zero_iff (ZMod p) p 3).mp e))
  have hs := RamanujanPetersson.traceFrob_sq_le h2 h3 E
  rw [RamanujanPetersson.traceFrob,ZMod.card] at hs
  have hs' : ((p:ℝ) + 1 - Nat.card E.toAffine.Point)^2 ≤ 4 * p := by exact_mod_cast hs
  have hhi : (Nat.card E.toAffine.Point : ℝ) ≤ p + 1 + 2 * √(p:ℝ) := by
    by_contra! hn
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg p),
      mul_pos (sub_pos.mpr hn)
        (show 0 < (Nat.card E.toAffine.Point : ℝ) - (p + 1) + 2 * √(p:ℝ) by linarith)]
  have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ (sub_pos.mpr hd)).mp hl)
    (Real.sqrt_nonneg p)
  change (Nat.card E.toAffine.Point : ℝ) * D ≤ _
  linarith only [h, congrArg (fun z => (d-D)*z) (Real.sq_sqrt (Nat.cast_nonneg p)),
    mul_le_mul_of_nonneg_right hhi hD.le, mul_le_mul_of_nonneg_right h1 hD.le]

theorem kernel [(Rational W).IsElliptic] (P : Fin 6 → (Curve W).Point)
    {L : Submodule ℤ Shell.E} [DiscreteTopology L] [IsZLattice ℝ L] (e : L ≃+ Radial.Z)
    {d : ℝ} (hd : ZLattice.covolume L volume < d) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ l : ℕ, l.Prime → ¬ Cutoff.ok P l p →
      ∀ t : ℝ, 0 < t → t ≤ l → Shell.admissible L W (lift P e) p (radius d p t) := by
  have hD := ZLattice.covolume_pos L volume
  filter_upwards [reduction P e, hasse W hD hd] with p hr hh
  intro hp l hl ho t ht htl
  let : Fact p.Prime := ⟨hp⟩
  let := ptFinite W p
  obtain ⟨hdp,J,hdisc,hz,hsub,hidx,hvan⟩ := hr hp
  refine ⟨J,hdisc,hz,hsub,?_,hvan⟩
  let Q := fun i => canonical p (P i)
  let G := (comb Q).range
  have hdiv : l ∣ G.index := (Cutoff.obstructed Q hl).mp (fun h => ho ⟨hp,h⟩)
  have hle : t ≤ (G.index : ℝ) := htl.trans (Nat.cast_le.mpr (Nat.le_of_dvd
    (by rw [AddSubgroup.index_eq_card]; exact Nat.card_pos) hdiv))
  rw [hidx, cube (hD.trans hd) (by exact_mod_cast hp.pos) ht, le_div_iff₀ ht]
  refine le_trans (mul_le_mul_of_nonneg_left hle (by positivity)) ?_
  rw [mul_comm _ (G.index : ℝ), ← mul_assoc, ← Nat.cast_mul]
  change ((G.index * Nat.card G : ℕ) : ℝ) * _ ≤ _
  rw [G.index_mul_card]
  exact hh hp hdp

lemma clipped {s p A : ℝ} (hp : 0 < p) (ha : exp (-A) ≤ s) (hb : s ≤ exp A) :
    |log p - 4*log (s * p^((1:ℝ)/4))| ≤ 4*A := by
  have hs := (exp_pos _).trans_le ha
  have lo := log_le_log (exp_pos _) ha
  have hi := log_le_log hs hb
  rw [log_exp] at lo hi
  rw [log_mul hs.ne' (by positivity), log_rpow hp, abs_le]
  constructor <;> linarith

end SixEnergy.Positive

namespace SixEnergy
open SixEnergy.Positive

set_option maxHeartbeats 800000 in
theorem positive {W : WeierstrassCurve ℤ} [(Rational W).IsElliptic]
    (P : Fin 6 → (Curve W).Point) (hi : Free P) {A ε : ℝ} (ha : 0 ≤ A) (he : 0 < ε) :
    ∀ᶠ H : ℝ in atTop, ∀ᶠ x : ℝ in atTop,
    ∀ (S : Finset ℕ) (f : ℕ → ℕ) (s : ℕ → ℝ), UpperSelected P x H A S f s →
      (∑ p ∈ S, w p * s p ^ ((4:ℝ)/3)) ≤ (boundB (W := W) P + ε)*H := by
  obtain ⟨L,hdisc,hz,e,hcov,hnorm⟩ := realize P hi
  have ht' (x : Shell.E) (hx : x ∈ L) (hne : x ≠ 0) :
      lift P e x ≠ 0 ∧ ht (E := Rational W) (lift P e x) ≤ Shell.height x := by
    rw [lift, dite_eq_left hx]
    refine ⟨fun h => ?_,(hnorm ⟨x,hx⟩).le⟩
    have heq : e ⟨x,hx⟩ = 0 := funext (hi _ h)
    exact hne (congrArg Subtype.val (e.injective (heq.trans (map_zero e).symm)))
  obtain ⟨d,hd,N,hN,hw⟩ := Shell.window L W (lift P e) ht'
    (B := boundB (W := W) P + ε) (by rw [hcov]; exact lt_add_of_pos_right _ he)
  obtain ⟨p₀,hp₀⟩ := eventually_atTop.mp (kernel P e hd)
  have hd' := (ZLattice.covolume_pos L volume).trans hd
  filter_upwards [hw (extra A N), eventually_ge_atTop 0] with H hH hH'
  filter_upwards [(left_large d A H).eventually hH, eventually_ge_atTop (H + p₀)] with x hx hx'
  intro S f s h
  obtain ⟨hab,hlog⟩ := width ha hH' d x hN
  let t := fun p : ℕ => s p * (p:ℝ)^((1:ℝ)/4)
  refine hx _ hab hlog S s (fun p => radius d p (t p)) ?_
  intro p hp
  obtain ⟨hp',hp₁,hp₂,hf,ho,hlo,hhi,hle⟩ := h p hp
  have hpos : (0:ℝ) < p := by exact_mod_cast hp'.pos
  have hsp := (exp_pos _).trans_le hlo
  have htp : 0 < t p := by unfold t; positivity
  have htp' : t p ≤ f p := (le_div_iff₀ (by positivity : 0 < (p:ℝ)^((1:ℝ)/4))).mp hle
  have hp₀' : p₀ ≤ p := by
    exact_mod_cast (show (p₀:ℝ) ≤ p by linarith [log_le_sub_one_of_pos hpos])
  obtain ⟨h₁,h₂⟩ := bounds hp₁ hp₂ (clipped hpos hlo hhi) hN
  refine ⟨hp',hsp,exp_pos _,?_,h₁,h₂,hp₀ p hp₀' hp' (f p) hf ho _ htp htp'⟩
  simpa only [t, mul_div_cancel_right₀ _ (by positivity : (p:ℝ)^((1:ℝ)/4) ≠ 0)]
    using scaled hd' hpos htp

end SixEnergy
