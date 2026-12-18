import Conjectures.Erdos.P364.Costs
import Conjectures.Erdos.P364.Placement
import Mathlib.LinearAlgebra.Matrix.PosDef

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, specialize the EMW inequality and prove step-one bounds.
-/

/- Pullback.lean -/
section
namespace BealWork.Cover.Metric
open Real Matrix
open scoped ComplexConjugate ComplexOrder
noncomputable section

abbrev Two := Matrix (Fin 2) (Fin 2) ℂ
def matrix (Q : Metric) : Two := !![(Q.a:ℂ),conj Q.b; Q.b,(Q.d:ℂ)]

theorem matrix_det (Q : Metric) : Q.matrix.det = (Q.det:ℂ) := by
  simp [matrix,det_fin_two,Metric.det,Complex.conj_mul']

def dual (M : Two) (a : Fin 2 → ℂ) := (a ᵥ* M⁻¹) ⬝ᵥ star a

theorem dual_eq (Q : Metric) (a : Fin 2 → ℂ) :
    dual Q.matrix a = (Q.det:ℂ)⁻¹ * (Q.adj (a 0) (a 1):ℂ) := by
  rw [dual,Matrix.inv_def,Ring.inverse_eq_inv,matrix_det,vecMul_smul,smul_dotProduct,smul_eq_mul]
  congr 1
  rw [matrix,adjugate_fin_two_of,adj,Complex.ofReal_sub,← Complex.add_conj]
  simp only [vecMul,dotProduct,Fin.sum_univ_two,Pi.star_apply,Complex.star_def,
    Matrix.cons_val_zero,Matrix.cons_val_one, Matrix.of_apply,
    Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_pow,map_mul,RCLike.conj_conj]
  rw [← Complex.mul_conj',← Complex.mul_conj']
  ring

lemma dual_ne {M : Two} (hM : M.PosDef) {x : Fin 2 → ℂ} (hx : x ≠ 0) :
    dual M x ≠ 0 := by
  have hx' : star x ≠ 0 := by simpa
  have ht := (hM.inv.dotProduct_mulVec_pos hx').ne'
  rw [star_star,dotProduct_mulVec] at ht
  exact ht

lemma dual_pullback {B : Two} (M : Two) (x : Fin 2 → ℂ) (hb : IsUnit B.det) :
    dual (Bᴴ * M * B) (x ᵥ* B) = dual M x := by
  have hb' : IsUnit (Bᴴ).det := by rw [det_conjTranspose]; exact hb.star
  rw [dual,dual,star_vecMul,dotProduct_mulVec,Matrix.mul_inv_rev,Matrix.mul_inv_rev,
    vecMul_vecMul,vecMul_vecMul,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hb,Matrix.one_mul,
    Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hb',Matrix.mul_one]

lemma det_pullback {B : Two} (M : Two) (hb : ‖B.det‖ = 1) :
    (Bᴴ * M * B).det = M.det := by
  rw [det_mul,det_mul,det_conjTranspose,Complex.star_def,mul_right_comm,Complex.conj_mul',hb]
  simp

theorem pull_fee {M B : Two} {Q : Metric} {x : Fin 2 → ℂ} (hM : M.PosDef)
    (hb : ‖B.det‖ = 1) (he : Q.matrix = Bᴴ * M * B) (hx : x ≠ 0) :
    log ‖M.det‖ / 4 + log ‖dual M x‖ / 2 = Q.fee ((x ᵥ* B) 0) ((x ᵥ* B) 1) := by
  have hd : (Q.det:ℂ) = M.det := by rw [← matrix_det,he,det_pullback _ hb]
  have hb' : IsUnit B.det := isUnit_iff_ne_zero.mpr (norm_ne_zero_iff.mp (by rw [hb]; norm_num))
  have hv : dual M x =
      (Q.det:ℂ)⁻¹ * (Q.adj ((x ᵥ* B) 0) ((x ᵥ* B) 1):ℂ) := by
    rw [← dual_pullback M x hb',← he,dual_eq]
  have hn := dual_ne hM hx
  rw [hv] at hn
  have hh : (Q.det:ℂ) ≠ 0 := by
    intro hz
    rw [hz,show (0:ℂ)⁻¹ = 0 by simp,zero_mul] at hn
    exact hn rfl
  rw [hv,← hd,norm_mul,norm_inv,
    Real.log_mul (inv_ne_zero (norm_ne_zero_iff.mpr hh))
      (norm_ne_zero_iff.mpr (right_ne_zero_of_mul hn)),
    log_inv,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    Real.log_abs,Real.log_abs,fee]
  ring

end
end BealWork.Cover.Metric
end

/- ChangeGraph.lean -/
section
namespace BealWork.Cover.Metric
open Matrix
open scoped ComplexConjugate
noncomputable section

def changeBasis (t : ℂ) : Two :=
  !![fstSplit t Complex.I 1 0,sndSplit t Complex.I 1 0;
     fstSplit t Complex.I 0 1,sndSplit t Complex.I 0 1]

lemma changeBasis_norm (t : ℂ) : ‖(changeBasis t).det‖ = 1 := by
  have hd : (changeBasis t).det = -(1 / Complex.I) := by
    simp only [changeBasis,det_fin_two,of_apply,cons_val_zero,cons_val_one,fstSplit,sndSplit,phase]
    field_simp
    ring
  rw [hd,norm_neg,norm_div,norm_one,Complex.norm_I,div_one]

lemma change_fst (t : ℂ) (x : Fin 2 → ℂ) :
    (x ᵥ* changeBasis t) 0 = fstSplit t Complex.I (x 0) (x 1) := by
  simp [vecMul,dotProduct,Fin.sum_univ_two,changeBasis,fstSplit]
  ring

lemma change_snd (t : ℂ) (x : Fin 2 → ℂ) :
    (x ᵥ* changeBasis t) 1 = sndSplit t Complex.I (x 0) (x 1) := by
  simp [vecMul,dotProduct,Fin.sum_univ_two,changeBasis,sndSplit]
  ring

lemma matrix_outer (x : Fin 2 → ℂ) (i j : Fin 2) :
    (outer (x 0) (x 1)).matrix i j = star (x i) * x j := by
  fin_cases i <;> fin_cases j <;>
    simp [matrix,outer,Complex.mul_conj',mul_comm]

lemma matrix_id (t : ℂ) :
    (idSplit t).matrix = (changeBasis t)ᴴ * changeBasis t := by
  have h (u v : Fin 2) :
      (idSplit t).matrix u v =
        (splitOuter t 1 0).matrix u v + (splitOuter t 0 1).matrix u v := by
    fin_cases u <;> fin_cases v <;> simp [idSplit,matrix]
  apply Matrix.ext
  intro i j
  rw [h,Matrix.mul_apply,Fin.sum_univ_two,conjTranspose_apply,conjTranspose_apply]
  exact congrArg₂ (· + ·) (matrix_outer (changeBasis t 0) i j)
    (matrix_outer (changeBasis t 1) i j)

variable {G : Type*} [Fintype G]

lemma matrix_graph (P : Metric) (A : G → Metric) (i j : Fin 2) :
    (graph P A 1).matrix i j = P.matrix i j + ∑ g, (A g).matrix i j := by
  fin_cases i <;> fin_cases j <;> simp [graph,matrix]

theorem change_graph (t : ℂ) (x : G → Fin 2 → ℂ)
    {m : ℕ} (e : G ≃ Fin m) (T : Matrix (Fin m ⊕ Fin 2) (Fin 2) ℂ)
    (hr : ∀ g j, T (.inl (e g)) j = x g j)
    (hz : ∀ i j, T (.inr i) j = 0) :
    (graph (idSplit t) (fun g => splitOuter t (x g 0) (x g 1)) 1).matrix =
      (changeBasis t)ᴴ * (1 + Tᴴ * T) * changeBasis t := by
  let B := changeBasis t
  have ht : Bᴴ * (1 + Tᴴ * T) * B = Bᴴ * B + (T * B)ᴴ * (T * B) := by
    rw [Matrix.mul_add,Matrix.mul_one,Matrix.add_mul,conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [ht]
  apply Matrix.ext
  intro i j
  rw [matrix_graph,matrix_id,Matrix.add_apply]
  apply congrArg ((Bᴴ * B) i j + ·)
  rw [Matrix.mul_apply,Fintype.sum_sum_type]
  have hzero (u j : Fin 2) : (T * B) (.inr u) j = 0 := by
    simp [Matrix.mul_apply,hz]
  simp only [conjTranspose_apply,hzero,mul_zero,Finset.sum_const_zero,add_zero]
  refine Fintype.sum_equiv e _ _ (fun g => ?_)
  have hv (j : Fin 2) : (T * B) (.inl (e g)) j = (x g ᵥ* changeBasis t) j := by
    simp only [Matrix.mul_apply,hr,B,vecMul,dotProduct]
  rw [hv,hv,← matrix_outer,change_fst,change_snd]
  rfl

end
end BealWork.Cover.Metric
end

/- Unscaled.lean -/
section
namespace BealWork.Cover
open Real Filter Topology BealWork.Triples BealWork.Weighted
open scoped BigOperators
noncomputable section
namespace Metric

variable {s i z : Ω} {n : ℕ} {ε : ℝ}

def unitCoeff (_k : ℕ) := (1:ℝ)
def unitShift (k : ℕ) := log ((k:ℝ)/2)

lemma unitCoeff_pos (k : ℕ) : 0 < unitCoeff k := one_pos

lemma unitNormalizer_pos {k : ℕ} (hk : 0 < k) : 0 < normalizer k (unitCoeff k) := by
  unfold normalizer unitCoeff
  positivity

lemma unitNormalizer_log {k : ℕ} (hk : 0 < k) :
    log (normalizer k (unitCoeff k)) = -unitShift k := by
  unfold normalizer unitCoeff unitShift
  rw [div_one,log_div (by positivity) (by positivity),log_div (by positivity) (by positivity)]
  ring

lemma unitScale_pos (s i z : Ω) (n m : ℕ) :
    0 < (scaleSq n m)⁻¹ * normalizer (degree s i z) (unitCoeff (degree s i z)) :=
  mul_pos (inv_pos.mpr (scaleSq_pos _ _)) (unitNormalizer_pos (degree_pos _ _ _))

def unitJ (s i z : Ω) (m : ℕ) :=
  𝔼 σ : pointField s i z →+* ℂ, (actual s i z σ (unitCoeff (degree s i z)) m).volume
def unitS (s i z : Ω) (m l : ℕ) :=
  𝔼 σ : pointField s i z →+* ℂ, (actual s i z σ (unitCoeff (degree s i z)) m).flagFee
    (σ (realEntry s i z)) l
variable (a : Axis s i) (h : Point i n z) (he : ε ≤ 1/2)
variable (ha : ∀ σ : pointField s i z →+* ℂ, frameAt h σ ε)

include a he ha in
lemma unitJ_at (σ : pointField s i z →+* ℂ) :
    Tendsto (fun m => (actual s i z σ (unitCoeff (degree s i z)) m).volume -
      log (scaleSq n m) - unitShift (degree s i z))
      atTop (𝓝 ((limit (averageSide h σ)).volume)) := by
  have hl := scaled_converges a h σ (unitCoeff_pos (degree s i z)) (ha σ)
  have hd : 0 < (limit (averageSide h σ)).det := limit_det_pos (ha σ).2.2 he
  refine (hl.volume hd).congr' ?_
  filter_upwards [hl.det.eventually_ne hd.ne'] with m hm
  rw [scaled,det_rescale] at hm
  have hp := unitNormalizer_pos (degree_pos s i z)
  rw [scaled,volume_rescale _ (unitScale_pos _ _ _ _ _) (right_ne_zero_of_mul hm),
    log_mul (inv_ne_zero (scaleSq_pos _ _).ne') hp.ne',log_inv,unitNormalizer_log (degree_pos s i z)]
  ring

include a he ha in
lemma unitFee_at (σ : pointField s i z →+* ℂ) (l : ℕ) :
    Tendsto (fun m => (actual s i z σ (unitCoeff (degree s i z)) m).flagFee (σ (realEntry s i z)) l)
      atTop (𝓝 ((limit (averageSide h σ)).flagFee (σ (realEntry s i z)) l)) := by
  have hl := scaled_converges a h σ (unitCoeff_pos (degree s i z)) (ha σ)
  have hd : 0 < (limit (averageSide h σ)).det := limit_det_pos (ha σ).2.2 he
  have hb : ‖averageSide h σ‖ ≤ ε := (ha σ).2.2
  have hs := (complex_axis a σ).real_sq
  have hx := limit_adj_pos hb he (flag_energy_pos hs l)
  refine (hl.flag_fee hb he hs l).congr' ?_
  filter_upwards [hl.det.eventually_ne hd.ne', (hl.adj _ _).eventually_ne hx.ne'] with m hm hu
  rw [scaled,det_rescale] at hm
  rw [scaled,adj_rescale] at hu
  exact fee_rescale _ _ _ (unitScale_pos _ _ _ _ _) (right_ne_zero_of_mul hm) (right_ne_zero_of_mul hu)

include a he ha in
theorem unitJ_limit :
    Tendsto (fun m => unitJ s i z m - log (scaleSq n m) - unitShift (degree s i z))
      atTop (𝓝 (jInf s h)) := by
  have hl := expect_converges (fun σ => unitJ_at a h he ha σ)
  simpa only [unitJ,jInf,Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty] using hl

include a he ha in
theorem unitS_limit (l : ℕ) : Tendsto (fun m => unitS s i z m l) atTop (𝓝 (SInf s h l)) :=
  expect_converges (fun σ => unitFee_at a h he ha σ l)

include a he ha in
theorem unitHeight_limit :
    Tendsto (fun m => unitJ s i z m - 2 * wsum (delta s i z m))
      atTop (𝓝 (jInf s h + 2*splitHeight n + log ((degree s i z:ℝ)/2))) := by
  have hl := ((unitJ_limit a h he ha).sub ((delta_limit a h).const_mul 2)).add_const
    (log ((degree s i z:ℝ)/2))
  rw [mul_neg,sub_neg_eq_add] at hl
  refine hl.congr fun m => ?_
  unfold unitShift
  ring

end Metric

open OAI.NumberTheory.Transcendence.Arith
variable {s i z : Ω} {n : ℕ} {ε : ℝ}


 
def UnitRowBound (s i z : Ω) (n : ℕ) (l : FinPlace (pointField s i z) → ℕ) (m : ℕ) : Prop :=
  wsum (fun v : FinPlace (pointField s i z) =>
      psi n v.resPrime.val + 2*R*delta s i z m v -
        2*charge n v.resPrime.val * Metric.unitS s i z m (l v)) ≤
    R * (Metric.unitJ s i z m + log 8 + log 12 + 4*(-0.962))

lemma unit_row_rearrange (a : Axis s i) (h : Point i n z)
    {l : FinPlace (pointField s i z) → ℕ} {m : ℕ} (hi : UnitRowBound s i z n l m) :
    localTotal n + log 2 * weightTotal n ≤
      R * (Metric.unitJ s i z m - 2*wsum (delta s i z m) +
        log 8 + log 12 + 4*(-0.962)) +
      wsum (penalty n l (Metric.unitS s i z m)) := by
  have ht := (((bare_total n).add ((total_wsum (split_height a h m).finite).mul (2*R))).sub
    (penalty_total n l (Metric.unitS s i z m))).eq
  unfold UnitRowBound at hi
  unfold penalty at ht ⊢
  rw [ht] at hi
  linarith only [hi]

theorem unit_row_limit (a : Axis s i) (h : Point i n z) (he : ε ≤ 1/2)
    (ha : ∀ σ : pointField s i z →+* ℂ, frameAt h σ ε)
    (l : FinPlace (pointField s i z) → ℕ)
    (hi : ∀ m, UnitRowBound s i z n l m) :
    localTotal n ≤ R * (2*splitHeight n + log ((degree s i z:ℝ)/2) +
      log 8 + log 12 + 4*(-0.962)) + 2*ε*weightTotal n := by
  have hv := Metric.unitHeight_limit a h he ha
  have hf := penalty_limit n l (f := Metric.unitS s i z) (Metric.unitS_limit a h he ha)
  have hc := (((((hv.add_const (log 8)).add_const (log 12)).add_const (4*(-0.962))).const_mul R).add hf)
  have hh := ge_of_tendsto' hc (fun m => unit_row_rearrange a h (hi m))
  have h1 := penalty_upper n l (Metric.S_upper a h he ha)
  have h2 := mul_nonpos_of_nonneg_of_nonpos R_pos.le (Metric.j_upper h he ha)
  linarith only [hh,h1,h2]

def UnitSpectralSequence : Prop :=
  ∀ (s i z : Ω) (n : ℕ) (_ : Axis s i) (_ : Point i n z), 4 ∣ n → Regular n →
    R/2 < margin n → thetaMin 8 ≤ -0.962 →
    ∃ l : FinPlace (pointField s i z) → ℕ, ∀ m, UnitRowBound s i z n l m

theorem unit_frame_of_sequence (hi : UnitSpectralSequence) : FrameInequality := by
  intro s i z n a h hd hr hm ht ε _ he ha
  obtain ⟨l,hl⟩ := hi s i z n a h hd hr hm ht
  exact unit_row_limit a h he ha l hl

end
end BealWork.Cover
end

/- QTestMetric.lean -/
section
namespace BealWork.Cover
open NumberField Real BealWork.Triples BealWork.Weighted
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open scoped Classical BigOperators Matrix
noncomputable section

variable {s i z : Ω} {n : ℕ}

open scoped ComplexOrder
variable (a : Axis s i) (h : Point i n z)
variable (l : FinPlace (pointField s i z) → ℕ) (hl : Placement s i z n l) (m : ℕ)

lemma qData_Xi (σ : pointField s i z →+* ℂ) :
    let B := Metric.changeBasis (σ (realEntry s i z))
    (Metric.actual s i z σ 1 m).matrix = Bᴴ * (qData a h l hl m).Xi σ * B := by
  let _ := Fintype.ofFinite (GroupE s i z)
  let T := (qRows a h m).map (fun x => σ x)
  let x := fun (τ : GroupE s i z) (j : Fin 2) => σ (τ (qPair a h m j : pointField s i z))
  apply Metric.change_graph (σ (realEntry s i z)) x (qIndex s i z) T
  · intro g j
    change σ (qRows a h m (.inl (qIndex s i z g)) j) = _
    rw [qRows_apply]
  intro u j
  change σ (0 : 𝓞 (pointField s i z)) = 0
  simp

lemma qData_j : (qData a h l hl m).j = Metric.unitJ s i z m := by
  apply Finset.expect_congr rfl
  intro σ _
  have he := Metric.det_pullback ((qData a h l hl m).Xi σ)
    (Metric.changeBasis_norm (σ (realEntry s i z)))
  rw [← qData_Xi a h l hl m σ,Metric.matrix_det] at he
  rw [← he,Complex.norm_real,Real.norm_eq_abs,Real.log_abs]
  rfl

lemma qFlag_nonzero (p j : ℕ) (σ : pointField s i z →+* ℂ) :
    (fun u => σ ((qFlag a z n p j).α u)) ≠ 0 := by
  intro he
  let F := qFlag a z n p j
  have hx (u : Fin 2) : F.α u = 0 := by
    apply Subtype.ext
    have e : σ (F.α u : pointField s i z) = 0 := congrFun he u
    exact σ.injective (e.trans (map_zero σ).symm)
  have ht := F.det_eq
  rw [hx,hx,zero_mul,zero_mul,sub_zero] at ht
  exact zero_ne_one ht

lemma qData_S (v : FinPlace (pointField s i z)) :
    (qData a h l hl m).S v = Metric.unitS s i z m (l v) := by
  apply Finset.expect_congr rfl
  intro σ _
  let M := (qData a h l hl m).Xi σ
  have hp : M.PosDef :=
    Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_conjTranspose_mul_self _)
  let u := realEntry s i z
  let x : Fin 2 → ℂ := fun j => σ ((qFlag a z n v.resPrime.val (l v)).α j)
  have hx : x ≠ 0 := qFlag_nonzero a (n := n) _ _ σ
  have h0 : x 0 = (flag (σ u) (l v)).x := congrArg BasisRow.x (map_flag u σ (l v))
  have h1 : x 1 = (flag (σ u) (l v)).y := congrArg BasisRow.y (map_flag u σ (l v))
  have he := Metric.pull_fee hp (Metric.changeBasis_norm (σ u)) (qData_Xi a h l hl m σ) hx
  rw [Metric.change_fst,Metric.change_snd,h0,h1] at he
  exact he

end
end BealWork.Cover
end
