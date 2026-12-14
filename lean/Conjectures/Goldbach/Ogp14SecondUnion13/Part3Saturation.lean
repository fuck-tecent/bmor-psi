import Conjectures.Goldbach.Ogp14SecondUnion13.Regulator
import Conjectures.Goldbach.Ogp14SecondUnion13.Character

-- Adapted from Ogp14FirstUnion13.Part3Saturation at 25b08373e.
-- Use the lower bound 2.02 on nonzero heights and the new regulator bound.
noncomputable section
open Matrix MeasureTheory Finset Module Filter Topology
open scoped MatrixOrder
namespace SecondUnion
namespace Saturation
open Metric WithLp
abbrev Euclid := EuclideanSpace ℝ (Fin 6)

-- Pull the open Euclidean ball back to the standard integer lattice.
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
lemma minkowski (A : Mat) (hA : A.det ≠ 0)
    (hn : ∀ z : Z, z ≠ 0 → 2.02 ≤ (A *ᵥ vec z) ⬝ᵥ (A *ᵥ vec z)) :
    Real.pi^3 * 2.02^3 ≤ 384 * |A.det| := by
  let S := ball (0 : Euclid) (Real.sqrt 2.02)
  let T := (@toLp 2 V) ⁻¹' S
  let U := (Matrix.toLin' A) ⁻¹' T
  let b := Pi.basisFun ℝ (Fin 6)
  have hvol : volume U ≤ volume (ZSpan.fundamentalDomain b) * 2 ^ finrank ℝ V := by
    by_contra! hc
    have hs : ∀ x ∈ U, -x ∈ U := by
      intro x hx
      simpa [U,T,S,mem_ball,mulVec_neg] using hx
    have hv : Convex ℝ U :=
      ((convex_ball (0 : Euclid) (Real.sqrt 2.02)).linear_preimage
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 6 => ℝ)).symm.toLinearMap).linear_preimage _
    have : Countable (Submodule.span ℤ (Set.range ⇑b)).toAddSubgroup :=
      inferInstanceAs (Countable (Submodule.span ℤ (Set.range ⇑b)))
    obtain ⟨⟨x,hx⟩,h0,hu⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
      (ZSpan.isAddFundamentalDomain' b volume) hs hv hc
    change x ∈ Submodule.span ℤ (Set.range ⇑b) at hx
    rw [Basis.mem_span_iff_repr_mem] at hx
    simp only [b,Pi.basisFun_repr,Set.mem_range,algebraMap_int_eq, Int.coe_castRingHom] at hx
    choose z hz using hx
    have he : vec z = x := funext hz
    have hz0 : z ≠ 0 := by
      intro h
      apply h0
      apply Subtype.ext
      change x = 0
      rw [← he,h]
      funext i
      simp [vec]
    have hn' := hn z hz0
    rw [he] at hn'
    change (toLp 2 (A *ᵥ x) : Euclid) ∈ S at hu
    unfold S at hu
    rw [mem_ball,dist_zero_right,Real.lt_sqrt (norm_nonneg _),
      EuclideanSpace.norm_sq_eq] at hu
    simp only [Real.norm_eq_abs, sq_abs] at hu
    simp only [sq] at hu
    exact hn'.not_gt hu
  have hdim : finrank ℝ Euclid = 2 * 3 := by simp [Euclid]
  have hdet : LinearMap.det (Matrix.toLin' A) ≠ 0 := by rwa [LinearMap.det_toLin']
  have hF : volume (ZSpan.fundamentalDomain b) = 1 := by
    rw [ZSpan.fundamentalDomain_pi_basisFun, volume_pi, Measure.pi_pi]
    simp
  unfold U T S at hvol
  rw [volume.addHaar_preimage_linearMap hdet, LinearMap.det_toLin',
    (PiLp.volume_preserving_toLp _).measure_preimage measurableSet_ball.nullMeasurableSet,
    InnerProductSpace.volume_ball_of_dim_even hdim, hdim, hF,
    show finrank ℝ V = 6 by simp [V]] at hvol
  apply ENNReal.toReal_mono (by finiteness) at hvol
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal
    (abs_nonneg _), ENNReal.toReal_ofReal (Real.sqrt_nonneg _), ENNReal.toReal_ofReal
    (by positivity), pow_mul, Real.sq_sqrt (by norm_num),abs_inv] at hvol
  norm_num [Nat.factorial] at hvol
  have ha := abs_pos.mpr hA
  field_simp at hvol
  linarith

lemma sqrt_identity (A : Mat) (hA : A.PosSemidef) (x : V) :
    (CFC.sqrt A *ᵥ x) ⬝ᵥ (CFC.sqrt A *ᵥ x) = x ⬝ᵥ (A *ᵥ x) := by
  have hs : (CFC.sqrt A)ᵀ = CFC.sqrt A :=
    (CFC.sqrt_nonneg A).posSemidef.isHermitian.isSymm
  conv_lhs => lhs; rw [← vecMul_transpose,hs]
  rw [← dotProduct_mulVec, mulVec_mulVec, CFC.sqrt_mul_sqrt_self A hA.nonneg]

-- Perturb the form by tI before taking a square root. The limit as t tends
-- to zero also handles a possibly singular real Gram matrix.
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
lemma minkowski_psd (G M : Mat) (hG : G.PosSemidef) (hM : M.det ≠ 0)
    (hn : ∀ z : Z, z ≠ 0 → 2.02 ≤ (M *ᵥ vec z) ⬝ᵥ (G *ᵥ (M *ᵥ vec z))) :
    Real.pi^3 * 2.02^3 ≤ 384 * (Real.sqrt G.det * |M.det|) := by
  let F (t : ℝ) := G + t • (1 : Mat)
  have hF : Continuous F := by
    unfold F
    fun_prop
  have hFd : Continuous (fun t => (F t).det) := hF.matrix_det
  have hc : Continuous (fun t => 384 * (Real.sqrt (F t).det * |M.det|)) := by
    apply Continuous.mul continuous_const
    apply Continuous.mul _ continuous_const
    exact Real.continuous_sqrt.comp hFd
  have he : F 0 = G := by simp [F]
  conv_rhs => rw [← he]
  refine ge_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0) (hc.tendsto 0)) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  have hf : (F t).PosDef := Matrix.PosDef.posSemidef_add hG (Matrix.PosDef.one.smul ht)
  have hd : (CFC.sqrt (F t)).det = Real.sqrt (F t).det := by
    rw [hf.posSemidef.det_sqrt, RCLike.sqrt_of_nonneg hf.det_pos.le]
    rfl
  have hdet : (CFC.sqrt (F t) * M).det ≠ 0 := by
    rw [det_mul,hd]
    exact mul_ne_zero (Real.sqrt_pos.mpr hf.det_pos).ne' hM
  have hk := minkowski _ hdet
  rw [det_mul,hd,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)] at hk
  refine hk fun z hz => (hn z hz).trans ?_
  rw [← mulVec_mulVec,sqrt_identity _ hf.posSemidef]
  unfold F
  rw [add_mulVec,dotProduct_add]
  apply le_add_of_nonneg_right
  have hpos := ((Matrix.PosSemidef.one (n := Fin 6) (R := ℝ)).smul ht.le).dotProduct_mulVec_nonneg
    (M *ᵥ vec z)
  simpa only [star_trivial] using hpos

lemma normalized (P : Fin 6 → E.Point) (l : ℕ) (hl : l.Prime)
    (a : Z) (Q : E.Point) (ha : (∑ i, a i • P i) = l • Q)
    (j : Fin 6) (hj : ¬ (l : ℤ) ∣ a j) :
    ∃ b : Z, ∃ R : E.Point, b j = 1 ∧ (∑ i, b i • P i) = l • R := by
  obtain ⟨u,v,huv⟩ := (Nat.prime_iff_prime_int.mp hl).coprime_iff_not_dvd.mpr hj
  refine ⟨fun i => (if i = j then u * l else 0) + v * a i, u • P j + v • Q,
    by simpa using huv,?_⟩
  simp only [add_zsmul, sum_add_distrib, ite_smul, zero_zsmul, sum_ite_eq', mem_univ,
    ite_true, mul_smul, ← Finset.smul_sum, ha, nsmul_add, natCast_zsmul]
  simp only [← natCast_zsmul]
  rw [smul_comm u (l : ℤ), smul_comm v (l : ℤ)]

-- Bézout gives b j = 1. Replacing the j-th basis vector by b/l
-- decreases the covolume by l, with multiples represented by cleared.
def overMatrix (j : Fin 6) (b : Z) (l : ℕ) : Mat :=
  (1 : Mat).updateCol j (fun i => b i / (l : ℝ))

lemma det_overMatrix (j : Fin 6) (b : Z) (hb : b j = 1) (l : ℕ) :
    (overMatrix j b l).det = (l : ℝ)⁻¹ := by
  let c : V := fun i => b i / (l : ℝ)
  have hc : (fun k => ∑ i, c i • (1 : Mat) k i) = c := by
    funext k
    simp [Matrix.one_apply]
  have hd := det_updateCol_sum (1 : Mat) j c
  rw [hc,det_one,smul_eq_mul,mul_one] at hd
  exact hd.trans (by simp [c,hb])

def omitIndex (j : Fin 6) (z : Z) : Z := fun i => if i = j then 0 else z i
def cleared (j : Fin 6) (b : Z) (l : ℕ) (z : Z) : Z :=
  fun i => l * omitIndex j z i + z j * b i

lemma vec_cleared (j : Fin 6) (b : Z) (l : ℕ) (hl : 0 < l) (z : Z) :
    vec (cleared j b l z) = (l : ℝ) • (overMatrix j b l *ᵥ vec z) := by
  have hp : 0 < (l : ℝ) := by exact_mod_cast hl
  funext i
  simp only [vec, cleared, omitIndex, Pi.smul_apply,smul_eq_mul, mulVec, dotProduct, overMatrix]
  rw [← sum_erase_add _ _ (mem_univ j)]
  have h : (∑ k ∈ univ.erase j, (1 : Mat).updateCol j (fun i => b i / (l : ℝ)) i k * (z k : ℝ)) =
      ∑ k ∈ univ.erase j, (1 : Mat) i k * (z k : ℝ) :=
    sum_congr rfl fun k hk => by rw [updateCol_apply, ite_eq_right (mem_erase.mp hk).1]
  rw [h, updateCol_apply, ite_eq_left rfl]
  simp only [Matrix.one_apply, ite_mul,one_mul,zero_mul,sum_ite_eq,mem_erase,mem_univ,and_true]
  by_cases he : i = j <;> simp [he] <;> field_simp

lemma cleared_ne (j : Fin 6) (b : Z) (hb : b j = 1) (l : ℕ) (hl : 0 < l)
    (z : Z) (hz : z ≠ 0) : cleared j b l z ≠ 0 := by
  intro h
  have hj : z j = 0 := by simpa [cleared,omitIndex,hb] using congrFun h j
  apply hz
  funext i
  by_cases he : i = j
  · simpa [he] using hj
  · simpa [cleared,omitIndex,hj,he,hl.ne'] using congrFun h i

lemma over_min (P : Fin 6 → E.Point) (hi : Independent P)
    (hmin : ∀ Q : E.Point, Q ≠ 0 → 2.02 ≤ height Q)
    (l : ℕ) (hl : 0 < l) (b : Z) (R : E.Point)
    (hR : (∑ i, b i • P i) = l • R) (j : Fin 6) (hb : b j = 1)
    (z : Z) (hz : z ≠ 0) :
    2.02 ≤ (overMatrix j b l *ᵥ vec z) ⬝ᵥ (gram P *ᵥ (overMatrix j b l *ᵥ vec z)) := by
  let T := (∑ i, omitIndex j z i • P i) + z j • R
  have he : (∑ i, cleared j b l z i • P i) = l • T := by
    simp only [cleared,add_zsmul,sum_add_distrib,mul_smul,← Finset.smul_sum,
      hR,natCast_zsmul,T,nsmul_add]
    simp only [← natCast_zsmul]
    rw [smul_comm (z j) (l : ℤ)]
  have ht : T ≠ 0 := by
    intro h
    rw [h,nsmul_zero] at he
    exact cleared_ne j b hb l hl z hz (funext (hi _ he))
  have hq := gram_sum P (cleared j b l z)
  rw [he, height_smul, vec_cleared j b l hl z, mulVec_smul, smul_dotProduct,
    dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,← sq] at hq
  have hp : 0 < (l : ℝ) := by exact_mod_cast hl
  exact (hmin T ht).trans_eq (mul_left_cancel₀ (pow_ne_zero 2 hp.ne') hq.symm)

theorem packing (P : Fin 6 → E.Point) (hi : Independent P)
    (hmin : ∀ Q : E.Point, Q ≠ 0 → 2.02 ≤ height Q)
    (l : ℕ) (hl : l.Prime) (a : Fin 6 → ℤ) (Q : E.Point)
    (ha : (∑ i, a i • P i) = l • Q) (j : Fin 6) (hj : ¬ (l : ℤ) ∣ a j) :
    (l : ℝ) * Real.pi^3 * 2.02^3 ≤ 384 * Real.sqrt (regulator P) := by
  obtain ⟨b,R,hb,hR⟩ := normalized P l hl a Q ha j hj
  have hp : 0 < (l : ℝ) := by exact_mod_cast hl.pos
  have hd := det_overMatrix j b hb l
  have hm := minkowski_psd (gram P) (overMatrix j b l) (gram_psd P)
    (hd.symm ▸ (inv_ne_zero hp.ne')) (over_min P hi hmin l hl.pos b R hR j hb)
  rw [hd,abs_of_pos (by positivity),← mul_assoc,← div_eq_mul_inv,le_div_iff₀ hp] at hm
  rw [regulator_eq,mul_assoc,mul_comm (l : ℝ)]
  exact hm


lemma index_lt_seven (l : ℕ) (R : ℝ) (hR : R < 10.25)
    (h : (l : ℝ) * Real.pi^3 * 2.02^3 ≤ 384 * Real.sqrt R) : l < 7 := by
  have hroot : Real.sqrt R ≤ 3.202 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by norm_num, by linarith⟩
  have hpi : (3.14 : ℝ)^3 ≤ Real.pi^3 :=
    pow_le_pow_left₀ (by norm_num) Real.pi_gt_d2.le _
  by_contra! hn
  have hl : (7 : ℝ) ≤ l := by exact_mod_cast hn
  have hlow := mul_le_mul hl hpi (by norm_num) (by positivity)
  linarith only [hlow, hroot, h]

end Saturation

open Saturation in
theorem saturated (P : Fin 6 → E.Point) (hP : coords P) (hi : Independent P) : Saturated P := by
  intro l hl a Q ha j
  by_contra hj
  have bound := index_lt_seven l _ (regulator_bound P hP) (packing P hi minimum l hl a Q ha j hj)
  have cases : l = 2 ∨ l = 3 ∨ l = 5 := by
    have h : ∀ n : Fin 7, Nat.Prime n.val → n.val = 2 ∨ n.val = 3 ∨ n.val = 5 := by decide
    exact h ⟨l,bound⟩ hl
  apply hj
  rcases cases with rfl | rfl | rfl
  · exact saturated_two P hP a Q ha j
  · exact test (test3 P hP) inverse3 a Q ha j
  · exact test (test5 P hP) inverse5 a Q ha j

end SecondUnion
end
