import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.M02
import Conjectures.Goldbach.Ogp14SixEnergy.Part1Base
import Conjectures.Goldbach.Ogp14SixEnergy.Part2Lattice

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

section
open Matrix Radial

-- Round against the sign of the derivative. The mixed term then has
-- the right sign even before we know that the form is nonnegative.
lemma round_down (A : M) (y : Fin 6 → ℝ) :
    ∃ z : Z, v z - y ∈ Set.Icc (-1) 1 ∧ (v z - y) ⬝ᵥ (A *ᵥ y) ≤ 0 := by
  let z : Z := fun i => if 0 ≤ (A *ᵥ y) i then ⌊y i⌋ else ⌈y i⌉
  have h (i : Fin 6) :
      -1 ≤ (z i : ℝ) - y i ∧ (z i : ℝ) - y i ≤ 1 ∧
        ((z i : ℝ) - y i) * (A *ᵥ y) i ≤ 0 := by
    dsimp only [z]
    split_ifs with hi
    · have hl := Int.floor_le (y i)
      exact ⟨by linarith [Int.lt_floor_add_one (y i)], by linarith,
        mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hl) hi⟩
    · have hl := Int.le_ceil (y i)
      exact ⟨by linarith, by linarith [Int.ceil_lt_add_one (y i)],
        mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hl) (le_of_not_ge hi)⟩
  exact ⟨z, ⟨fun i => (h i).1, fun i => (h i).2.1⟩,
    sum_nonpos fun i _ => (h i).2.2⟩

-- A nonpositive direction would give integer vectors of bounded value
-- with an arbitrarily large coordinate.
lemma definite (A : M) (hs : Aᵀ = A)
    (hf : ∀ C : ℝ, {z : Z | v z ⬝ᵥ (A *ᵥ v z) ≤ C}.Finite) : A.PosDef := by
  refine posDef_iff_dotProduct_mulVec.mpr
    ⟨by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hs], ?_⟩
  intro x hx
  rw [star_trivial]
  by_contra! hn
  have hc : Continuous (fun y : Fin 6 → ℝ => y ⬝ᵥ (A *ᵥ y)) := by
    unfold mulVec dotProduct
    fun_prop
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (-1 : Fin 6 → ℝ)) (b := 1)).bddAbove_image
    hc.continuousOn
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  change x i ≠ 0 at hi
  obtain ⟨D,hD⟩ := ((hf C).image (fun z => v z i)).bddAbove
  let t := (D + 2) / x i
  let y := t • x
  have hy : y ⬝ᵥ (A *ᵥ y) ≤ 0 := by
    unfold y
    rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, ← sq]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hn
  obtain ⟨z,hz,hneg⟩ := round_down A y
  have hb : (v z - y) ⬝ᵥ (A *ᵥ (v z - y)) ≤ C := hC ⟨_, hz, rfl⟩
  have hsym : y ⬝ᵥ (A *ᵥ v z) = v z ⬝ᵥ (A *ᵥ y) := by
    rw [dotProduct_mulVec, ← vecMul_transpose, hs, dotProduct_comm]
  have hq : v z ⬝ᵥ (A *ᵥ v z) ≤ C := by
    rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hsym] at hb
    rw [sub_dotProduct] at hneg
    linarith only [hb,hneg,hy]
  have hle : v z i ≤ D := hD ⟨z,hq,rfl⟩
  have hi' : -1 ≤ v z i - y i := hz.1 i
  have he : y i = D + 2 := div_mul_cancel₀ _ hi
  linarith only [hle,hi',he]

def gramHeight (P : Fin 6 → (Curve W).Point) : M :=
  Matrix.of fun i j => pair (E := Rational W) (P i) (P j)

lemma gram_eval [(Rational W).IsElliptic] (P : Fin 6 → (Curve W).Point) (z : Z) :
    ht (E := Rational W) (comb P z) = v z ⬝ᵥ (gramHeight P *ᵥ v z) := by
  rw [show comb P z = ∑ i, z i • P i from rfl, SixEnergy.expand (E := Rational W)]
  simp only [dotProduct, mulVec, v, gramHeight, of_apply, pair, Finset.mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

lemma gram_pos [(Rational W).IsElliptic] (P : Fin 6 → (Curve W).Point) (hi : Free P) :
    (gramHeight P).PosDef := by
  apply definite
  · ext i j
    exact pair_symm (E := Rational W) (P j) (P i)
  intro C
  obtain ⟨K,hK⟩ := converges (Rational W)
  have hinj : Function.Injective (comb P) := by
    intro z w h
    exact sub_eq_zero.mp (funext (hi (z-w) (show comb P (z-w) = 0 by rw [map_sub,h,sub_self])))
  have hf := WeierstrassCurve.Affine.finite_naiveHeight_le (Curve W) (2 * (C + K))
  refine (hf.preimage hinj.injOn).subset ?_
  intro z hz
  change v z ⬝ᵥ (gramHeight P *ᵥ v z) ≤ C at hz
  rw [← gram_eval] at hz
  have ha := (abs_le.mp (hK (comb P z)).2).2
  rw [hx_eq] at ha
  change (comb P z).naiveHeight ≤ 2 * (C + K)
  linarith only [ha,hz]

open scoped MatrixOrder in
lemma factor_psd {A : M} (hp : A.PosSemidef) :
    ∃ B : M, A = star B * B :=
  CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hp.nonneg

lemma factor_gram {A : M} (hp : A.PosDef) :
    ∃ B : M, IsUnit B ∧ A = Bᵀ * B := by
  obtain ⟨B,hB⟩ := factor_psd hp.posSemidef
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at hB
  refine ⟨B, ?_, hB⟩
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro h
  apply hp.det_pos.ne'
  rw [hB, Matrix.det_mul, Matrix.det_transpose, h, zero_mul]

open Module

lemma from_matrix (B : M) (hu : IsUnit B) :
    ∃ L : Submodule ℤ Shell.E, ∃ _ : DiscreteTopology L, ∃ _ : IsZLattice ℝ L,
      ∃ e : L ≃+ Z, ZLattice.covolume L volume = |B.det| ∧
        ∀ x : L, Shell.height x = q B (e x) := by
  let b := (Pi.basisFun ℝ (Fin 6)).map (B.toLinearEquiv' hu.invertible)
  let K := Submodule.span ℤ (Set.range b)
  let c : Basis (Fin 6) ℤ K := b.restrictScalars ℤ
  have hcol (i j : Fin 6) : (c i : Fin 6 → ℝ) j = B j i := by
    dsimp only [c, K]
    rw [Basis.restrictScalars_apply, Basis.map_apply, Pi.basisFun_apply]
    change (B *ᵥ Pi.single i 1) j = _
    rw [mulVec_single_one]
    rfl
  let u := EuclideanSpace.equiv (Fin 6) ℝ
  have hm : MeasurePreserving u volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 6)
  let L := ZLattice.comap ℝ K u.toLinearMap
  let f : K ≃ₗ[ℤ] L := ZLattice.comap_equiv ℝ K u.toLinearEquiv
  let e : L ≃+ Z := (f.symm.trans c.equivFun).toAddEquiv
  refine ⟨L, inferInstance, inferInstance, e, ?_, ?_⟩
  · have he : Matrix.of ((↑) ∘ c) = Bᵀ := by
      ext i j
      exact hcol i j
    rw [show ZLattice.covolume L volume = _ from ZLattice.covolume_comap K volume volume hm,
      ZLattice.covolume_eq_det K c, he, det_transpose]
  intro x
  have hco (i : Fin 6) : (x.val) i = (B *ᵥ v (e x)) i := by
    have h : f (c.equivFun.symm (e x)) = x := by
      change f (c.equivFun.symm (c.equivFun (f.symm x))) = x
      rw [LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]
    have h' : (c.equivFun.symm (e x) : Fin 6 → ℝ) i = x.val i :=
      congrArg (fun a : L => a.val i) h
    rw [← h', Basis.equivFun_symm_apply]
    simp [Matrix.mulVec, dotProduct, v, zsmul_eq_mul, mul_comm, hcol]
  rw [Shell.height, EuclideanSpace.real_norm_sq_eq, q]
  exact sum_congr rfl fun i _ => by rw [hco]

end

-- The canonical pairing is a Gram matrix, with the factor of two already
-- included in ht. Discreteness follows from Northcott over the rationals.
theorem realize [(Rational W).IsElliptic] (P : Fin 6 → (Curve W).Point) (hi : Free P) :
    ∃ L : Submodule ℤ Shell.E, ∃ _ : DiscreteTopology L, ∃ _ : IsZLattice ℝ L,
      ∃ e : L ≃+ Radial.Z, ZLattice.covolume L volume ^ 2 = reg (W := W) P ∧
        ∀ x : L, ht (E := Rational W) (comb P (e x)) = Shell.height x := by
  obtain ⟨B,hu,hB⟩ := factor_gram (gram_pos P hi)
  obtain ⟨L,hdisc,hz,e,hcov,hq⟩ := from_matrix B hu
  refine ⟨L,hdisc,hz,e,?_,?_⟩
  · change _ = (gramHeight P).det
    rw [hcov,sq_abs,hB,Matrix.det_mul,Matrix.det_transpose,sq]
  intro x
  rw [gram_eval, hB, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose, hq]
  simp only [Radial.q, dotProduct, sq]

def lift (P : Fin 6 → (Curve W).Point) {L : Submodule ℤ Shell.E}
    (e : L ≃+ Radial.Z) (x : Shell.E) : (Curve W).Point :=
  if h : x ∈ L then comb P (e ⟨x,h⟩) else 0

-- The kernel of the reduction map has index equal to its image size.
-- Vanishing is detected on x by the specialization in Artin.DivisionAux.
open OAI.NumberTheory.Transcendence Arith Local Artin.DivisionAux WeierstrassCurve in
set_option maxHeartbeats 600000 in
lemma specialized_zero {p : ℕ} [Fact p.Prime] (R : Reduction W p) (ι : qbar →+* K p)
    (z : (Curve W).Point) (hz : specialize R ι (liftQ W z) = 0) :
    Denominator.vanishes W p z := by
  cases z with
  | zero => exact Or.inl rfl
  | some x y h =>
    refine Or.inr ⟨x,y,h,rfl,?_⟩
    by_contra hn
    obtain ⟨hx,_⟩ := rat_mod x hn
    have e : ∀ z : ℚ, ι (algebraMap ℚ qbar z) = (z : K p) := fun z => by simp
    have h' : (W.baseChange (K p)).toAffine.Nonsingular (x : K p) (y : K p) := by
      rw [← e x,← e y]
      exact (W.toAffine.baseChange_nonsingular
        (ι.toIntAlgHom.comp (Algebra.ofId ℚ qbar).toRingHom.toIntAlgHom).injective x y).mpr h
    have ee : specialize R ι (liftQ W (.some x y h)) = R.f (.some _ _ h') := by
      apply congrArg R.f
      apply Affine.Point.some.injEq _ _ _ _ _ _ |>.mpr
      exact ⟨e x,e y⟩
    obtain ⟨_,_,es⟩ := R.some h' hx
    rw [ee,es,Affine.Point.zero_def] at hz
    contradiction

lemma transport {L : Submodule ℤ Shell.E} [DiscreteTopology L] [IsZLattice ℝ L]
    (e : L ≃+ Radial.Z) {G : Type} [AddCommGroup G] [Finite G] (g : Radial.Z →+ G) :
    ∃ J : Submodule ℤ Shell.E, ∃ _ : DiscreteTopology J, ∃ _ : IsZLattice ℝ J,
      J ≤ L ∧ J.toAddSubgroup.relIndex L.toAddSubgroup = Nat.card g.range ∧
        ∀ x ∈ J, ∃ y : L, y.val = x ∧ g (e y) = 0 := by
  let H : AddSubgroup L := g.ker.comap e.toAddMonoidHom
  let J : Submodule ℤ Shell.E := (H.map L.toAddSubgroup.subtype).toIntSubmodule
  have hJ : J ≤ L := by
    rintro x ⟨y,_,rfl⟩
    exact y.property
  have hdisc : DiscreteTopology J := by
    rw [← SetLike.isDiscrete_iff_discreteTopology]
    exact (inferInstance : DiscreteTopology L).isDiscrete.mono hJ
  have hz : IsZLattice ℝ J := by
    constructor
    apply top_unique
    rw [← IsZLattice.span_top (K := ℝ) (L := L)]
    apply Submodule.span_le.mpr
    intro x hx
    have h : Nat.card G • x ∈ J := by
      refine ⟨Nat.card G • (⟨x,hx⟩ : L),?_,rfl⟩
      change g (e (Nat.card G • (⟨x,hx⟩ : L))) = 0
      rw [map_nsmul,map_nsmul,card_nsmul_eq_zero']
    have hne : (Nat.card G : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
    have hm := (Submodule.span ℝ (J : Set Shell.E)).smul_mem (Nat.card G : ℝ)⁻¹
      (Submodule.subset_span (show Nat.card G • x ∈ (J : Set Shell.E) from h))
    rwa [← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ hne] at hm
  refine ⟨J,hdisc,hz,hJ,?_,?_⟩
  · change ((H.map L.toAddSubgroup.subtype).comap L.toAddSubgroup.subtype).index = _
    rw [AddSubgroup.comap_map_eq_self_of_injective L.toAddSubgroup.subtype_injective]
    exact (g.ker.index_comap_of_surjective (f := e.toAddMonoidHom) e.surjective).trans
      (AddSubgroup.index_ker g)
  · rintro x ⟨y,hy,rfl⟩
    exact ⟨y,rfl,hy⟩

open OAI.NumberTheory.Transcendence Arith Local Artin.DivisionAux in
set_option maxHeartbeats 1000000 in
theorem reduction [(Rational W).IsElliptic] (P : Fin 6 → (Curve W).Point)
    {L : Submodule ℤ Shell.E} [DiscreteTopology L] [IsZLattice ℝ L] (e : L ≃+ Radial.Z) :
    ∀ᶠ p : ℕ in atTop, ∀ hp : p.Prime,
      letI : Fact p.Prime := ⟨hp⟩
      (red W p).Δ ≠ 0 ∧
      ∃ J : Submodule ℤ Shell.E, ∃ _ : DiscreteTopology J, ∃ _ : IsZLattice ℝ J,
        J ≤ L ∧ J.toAddSubgroup.relIndex L.toAddSubgroup =
          Nat.card (comb (fun i => canonical p (P i))).range ∧
        ∀ x ∈ J, Denominator.vanishes W p (lift P e x) := by
  obtain ⟨D,B,hB⟩ := compatible_family P
  let C := Finset.univ.biUnion (fun i =>
    (px (P i)).den.primeFactors ∪ (py (P i)).den.primeFactors)
  filter_upwards [eventually_gt_atTop ((B ∪ C).sup id)] with p hp
  intro hprime
  let : Fact p.Prime := ⟨hprime⟩
  let := ptFinite W p
  let q : Nat.Primes := ⟨p,hprime⟩
  have hbad : p ∉ B ∪ C := fun h => hp.not_ge (Finset.le_sup (f := id) h)
  have hd := ((pass_iff P 0 p).mp (hB q (fun hb => hbad (mem_union_left _ hb))).1).1
  obtain ⟨R⟩ := red_exists hd
  let ι := Prime.PIT.Cyclic.emb q
  have heq (i : Fin 6) : specialize R ι (liftQ W (P i)) =
        incl W p (canonical p (P i)) := by
    have hi : p ∉ (px (P i)).den.primeFactors ∪ (py (P i)).den.primeFactors :=
      fun h => hbad (mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,h⟩))
    exact (rational R ι (P i)
      (fun hx => hi (mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hprime,hx,Rat.den_ne_zero _⟩)))
      (fun hy => hi (mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hprime,hy,Rat.den_ne_zero _⟩)))).2
  obtain ⟨J,hdisc,hz,hsub,hidx,hj⟩ := transport e (comb (fun i => canonical p (P i)))
  refine ⟨hd,J,hdisc,hz,hsub,hidx,?_⟩
  intro x hx
  obtain ⟨y,rfl,hy⟩ := hj x hx
  apply specialized_zero R ι
  rw [lift, dite_eq_left y.property]
  change specialize R ι (liftQ W (∑ i, (e y) i • P i)) = 0
  change (∑ i, (e y) i • canonical p (P i)) = 0 at hy
  simpa only [map_sum, map_zsmul, heq, map_zero] using congrArg (incl W p) hy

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
