import Conjectures.LogRank.SzProduct.GramAll
import Conjectures.LogRank.SzProduct.Payoff
import Conjectures.LogRank.SzProduct.PostGaussian

/-! The log determinant tangent argument used for the metric increment
in Song and Zhang, Lemma 3.11. -/
namespace SZC.Gram
open Matrix Finset
open scoped MatrixOrder
noncomputable section

variable {d : Type} [Fintype d] [DecidableEq d] {A B D : Matrix d d ℝ}

omit [Fintype d] in
lemma one_pos (h : 1 ≤ A) : A.PosDef := by
  convert Matrix.PosDef.one.add_posSemidef (Matrix.le_iff.mp h) using 1
  abel

omit [Fintype d] [DecidableEq d] in
lemma pd_symm (h : A.PosDef) : Aᵀ = A := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using h.isHermitian.eq

lemma positive_root (h : A.PosDef) : (CFC.sqrt A).PosDef := by
  have hh : (CFC.sqrt A * CFC.sqrt A).PosDef := by
    rw [CFC.sqrt_mul_sqrt_self _ h.posSemidef.nonneg]
    exact h
  exact (CFC.sqrt_nonneg A).posSemidef.posDef_iff_isUnit.mpr
    (isUnit_mul_self_iff.mp hh.isUnit)

lemma metric_pd (h : 1 ≤ D) : (metric D).PosDef :=
  (positive_root (one_pos h)).inv

lemma metric_sq (h : 1 ≤ D) : metric D * metric D = D⁻¹ := by
  let _ := (positive_root (one_pos h)).isUnit.invertible
  symm
  apply Matrix.inv_eq_right_inv
  conv_lhs => lhs; rw [← CFC.sqrt_mul_sqrt_self D (one_pos h).posSemidef.nonneg]
  rw [metric, ← Matrix.mul_assoc, Matrix.mul_assoc _ (CFC.sqrt D) _,
    Matrix.mul_inv_of_invertible, Matrix.mul_one, Matrix.mul_inv_of_invertible]

omit [DecidableEq d] in
lemma pd_gram {R : Matrix d d ℝ} (hr : R.PosDef) (h : A.PosDef) :
    (R * A * R).PosDef := by
  have he : Rᴴ = R := hr.isHermitian.eq
  simpa only [he] using h.conjTranspose_mul_mul_same (B := R) hr.mulVec_injective

lemma log_le_trace (h : A.PosDef) :
    Real.log A.det ≤ trace A - Fintype.card d := by
  rw [Reg.diag_trace h.isHermitian, h.isHermitian.det_eq_prod_eigenvalues]
  change Real.log (∏ i, h.isHermitian.eigenvalues i) ≤ _
  have hp (i : d) : 0 < h.isHermitian.eigenvalues i := h.eigenvalues_pos i
  rw [Real.log_prod (fun i _ => (hp i).ne')]
  have he := sum_le_sum (s := univ) fun i _ => Real.log_le_sub_one_of_pos (hp i)
  simpa only [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one] using he

lemma logdet_tangent (ha : 1 ≤ A) (hb : B.PosDef) :
    Real.log B.det ≤ Real.log A.det - trace (A⁻¹ * (A-B)) := by
  let M := metric A
  have ht := log_le_trace (pd_gram (metric_pd ha) hb)
  have hd := (one_pos ha).det_pos
  have hs : (M * B * M).det = B.det / A.det := by
    rw [det_mul, det_mul, mul_right_comm, ← det_mul, show M * M = A⁻¹ from metric_sq ha,
      det_nonsing_inv, Ring.inverse_eq_inv, div_eq_inv_mul]
  have he : trace (M * B * M) = trace (A⁻¹ * B) := by
    rw [trace_mul_cycle, show M * M = A⁻¹ from metric_sq ha]
  change Real.log (M * B * M).det ≤ trace (M * B * M) - _ at ht
  rw [hs, he, Real.log_div hb.det_pos.ne' hd.ne'] at ht
  let _ := (one_pos ha).isUnit.invertible
  rw [Matrix.mul_sub, Matrix.inv_mul_of_invertible, trace_sub, trace_one]
  linarith only [ht]

/-- Finite identity moving the inverse from the output to the input space. -/
lemma exchange (R : Matrix d d ℝ) :
    Rᵀ * (1 + R * Rᵀ)⁻¹ * R = 1 - (1 + Rᵀ * R)⁻¹ := by
  have hr : (1 + R * Rᵀ).PosDef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_self_mul_conjTranspose R)
  let _ := hr.isUnit.invertible
  rw [eq_sub_iff_add_eq, add_comm, ← eq_sub_iff_add_eq]
  apply Matrix.inv_eq_right_inv
  have he : (1 + Rᵀ * R) * Rᵀ = Rᵀ * (1 + R * Rᵀ) := by
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_assoc]
  rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc, he,
    Matrix.mul_assoc Rᵀ _ _⁻¹, Matrix.mul_inv_of_invertible, Matrix.mul_one, add_sub_cancel_right]

lemma matrix_drop (R : Matrix d d ℝ) (E : Matrix d d ℝ) (he : E.PosSemidef) :
    Real.log (1 + R * E * Rᵀ).det ≤ Real.log (1 + Rᵀ * R).det -
      trace ((1-E) * (1-(1 + Rᵀ * R)⁻¹)) := by
  have hx : (1:Matrix d d ℝ) ≤ 1 + R * Rᵀ := by
    apply le_add_of_nonneg_right
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (Matrix.posSemidef_self_mul_conjTranspose R).nonneg
  have hy : (1 + R * E * Rᵀ).PosDef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      Matrix.PosDef.one.add_posSemidef (he.mul_mul_conjTranspose_same R)
  refine (logdet_tangent hx hy).trans_eq ?_
  rw [det_one_add_mul_comm, show (1 + R * Rᵀ) - (1 + R * E * Rᵀ) = R * (1-E) * Rᵀ by
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]; abel, ← exchange,
    ← Matrix.mul_assoc _ _ Rᵀ, trace_mul_comm _ Rᵀ]
  congr 1
  rw [trace_mul_comm (1-E)]
  simp only [Matrix.mul_assoc]

end
end SZC.Gram

/-! Exact metric change and the one-row log determinant estimate. -/

namespace SZC.Gram
open Matrix Finset
open scoped MatrixOrder
noncomputable section
variable {d : Type} [Fintype d] [DecidableEq d] {A B D : Matrix d d ℝ}

def whiten (D A : Matrix d d ℝ) := (metric D)ᵀ * A * metric D

lemma whiten_psd (D : Matrix d d ℝ) (ha : A.PosSemidef) : (whiten D A).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial, whiten] using
    ha.conjTranspose_mul_mul_same (metric D)

lemma whiten_inv (hd : 1 ≤ D) (hb : B.PosSemidef) :
    (D+B)⁻¹ = metric D * (1+whiten D B)⁻¹ * metric D := by
  have hA := Matrix.PosDef.one.add_posSemidef (whiten_psd D hb)
  let _ := hA.isUnit.invertible
  have he : CFC.sqrt D * metric D = 1 := by
    let _ := (positive_root (one_pos hd)).isUnit.invertible
    rw [metric, Matrix.mul_inv_of_invertible]
  have hg : (D+B)*metric D = CFC.sqrt D * (1+whiten D B) := by
    rw [whiten, pd_symm (metric_pd hd), Matrix.mul_add, Matrix.mul_one,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, he, Matrix.one_mul, Matrix.add_mul]
    have hs : D * metric D = CFC.sqrt D := by
      conv_lhs => lhs; rw [← CFC.sqrt_mul_sqrt_self D (one_pos hd).posSemidef.nonneg]
      rw [Matrix.mul_assoc, he, Matrix.mul_one]
    rw [hs]
  apply Matrix.inv_eq_right_inv
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hg, Matrix.mul_assoc (CFC.sqrt D) (1+whiten D B),
    Matrix.mul_inv_of_invertible, Matrix.mul_one, he]

lemma weighted_det {D A : Matrix d d ℝ} (hd : 1 ≤ D) (V : Matrix d d ℝ)
    (hv : Vᵀ * V = A) :
    (1 + whiten D A).det = (1 + V * D⁻¹ * Vᵀ).det := by
  rw [whiten, ← hv, pd_symm (metric_pd hd),
    ← Matrix.mul_assoc (metric D) Vᵀ V, Matrix.mul_assoc (metric D * Vᵀ),
    det_one_add_mul_comm, ← metric_sq hd]
  simp only [Matrix.mul_assoc]

lemma whiten_bill_drop (hd : 1 ≤ D) (ha : A.PosSemidef) (hb : B.PosSemidef) (r : ℝ) :
    bill r (whiten (D+B) A) ≤ bill r (whiten D A) -
      trace ((1 - (1+whiten D B)⁻¹) * (1 - (1+(r^2)⁻¹ • whiten D A)⁻¹)) := by
  let V := CFC.sqrt ((r^2)⁻¹ • A)
  let R := V * metric D
  let E := (1+whiten D B)⁻¹
  have he : E.PosSemidef := (Matrix.PosSemidef.one.add (whiten_psd D hb)).inv
  have hv : Vᵀ * V = (r^2)⁻¹ • A := by
    have hh : Vᵀ = V := by
      simpa only [V, conjTranspose_eq_transpose_of_trivial] using
        (CFC.sqrt_nonneg ((r^2)⁻¹ • A)).posSemidef.isHermitian.eq
    rw [hh]
    exact CFC.sqrt_mul_sqrt_self _ (ha.smul (by positivity : 0 ≤ (r^2)⁻¹)).nonneg
  have hr : Rᵀ * R = (r^2)⁻¹ • whiten D A := by
    unfold R
    rw [transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ Vᵀ V, hv,
      Matrix.mul_smul, Matrix.smul_mul, whiten]
  have hD := hd.trans (le_add_of_nonneg_right hb.nonneg)
  have hy : (1 + (r^2)⁻¹ • whiten (D+B) A).det =
      (1 + R * E * Rᵀ).det := by
    have hh := weighted_det hD V hv
    rw [whiten, Matrix.mul_smul, Matrix.smul_mul, whiten_inv hd hb] at hh
    rw [whiten, hh]
    simp only [R, E, transpose_mul, pd_symm (metric_pd hd), Matrix.mul_assoc]
  have ht := matrix_drop R E he
  rw [hr] at ht
  rw [bill, bill, hy]
  exact ht

end
end SZC.Gram

/-! The stopping set and initial potential in Song and Zhang, Lemma 3.11. -/

namespace SZC.Gram
open Matrix Finset
open scoped MatrixOrder
noncomputable section
variable {ι d : Type} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d]

omit [DecidableEq ι] [Fintype ι] in
lemma outer_bound {v : d → ℝ} {r : ℝ} (h : vecMulVec v v ≤ r • (1:Matrix d d ℝ)) :
    v ⬝ᵥ v ≤ r ∨ v ⬝ᵥ v = 0 := by
  have he := (Matrix.le_iff.mp h).dotProduct_mulVec_nonneg v
  rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, ← Reg.outer, Reg.outer_eval] at he
  rcases lt_or_eq_of_le (Reg.nn v) with hv|hv
  · exact .inl ((mul_le_mul_iff_left₀ hv).mp (by nlinarith only [he]))
  · exact .inr hv.symm

omit [DecidableEq ι] [Fintype ι] in
lemma outer_metric {v : d → ℝ} {D : Matrix d d ℝ} (hd : 1 ≤ D) {r : ℝ}
    (h : (metric D)ᵀ * vecMulVec v v * metric D ≤ r^2 • 1) :
    v ⬝ᵥ (D⁻¹ *ᵥ v) ≤ r^2 := by
  rw [pd_symm (metric_pd hd), mul_vecMulVec, vecMulVec_mul, ← vecMul_transpose,
    pd_symm (metric_pd hd)] at h
  rw [← metric_sq hd, ← mulVec_mulVec, dotProduct_mulVec, ← vecMul_transpose,
    pd_symm (metric_pd hd)]
  exact (outer_bound h).elim id (fun he => he.trans_le (sq_nonneg r))

variable {t : ℝ} {L j : ℕ} {Z S : Matrix ι d ℝ} {μ : ι → ℝ}
    {D : Matrix d d ℝ} {P : ℕ → ι → Matrix d d ℝ}

lemma Selection.stop (s : Selection t L Z S μ D P j) (ht : 0 < t)
    (hz : Function.Injective Z) (hd : 1 ≤ D) (i : ι) (hi : P 0 i = 0) :
    S i ⬝ᵥ (D⁻¹ *ᵥ S i) ≤ (1/(16*(Fintype.card d:ℝ)))^2 := by
  have hs := (s.picks 0 (Nat.zero_le L) i).low
  rw [hi, sub_zero, Matrix.one_mul, Matrix.mul_one, cut, pow_zero, mul_one] at hs
  exact outer_metric hd ((cong
    (Jgram_lower (ht.trans_le (level_ge ht.le (Nat.zero_le L))) hz S i) (metric D)).trans hs)

lemma Selection.start (s : Selection t L Z S μ D P j)
    (hm : ∀ i, 0 ≤ μ i) (hm' : ∑ i, μ i = 1) :
    potential t L Z S μ D ≤ (L+1:ℝ) * (logCap (Fintype.card d) L + 3) * Fintype.card d + 1 := by
  have hp : 0 ≤ logCap (Fintype.card d) L := Real.log_nonneg
    (le_add_of_nonneg_right (by positivity))
  refine s.upper.trans (add_le_add_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) _)
  have hr := rank_max μ hm hm' (fun i => (s.picks _ s.le i).proj)
  rw [discounted, inv_mul_le_iff₀ (by positivity)]
  exact hr.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))

lemma Selection.nonneg (s : Selection t L Z S μ D P j)
    (hm : ∀ i, 0 ≤ μ i) : 0 ≤ potential t L Z S μ D := by
  exact (mul_nonneg (Real.log_nonneg (by norm_num))
    (discount_nonneg (P := P) (j := j) hm (fun i => (s.picks _ s.le i).proj))).trans s.lower

def increment (t : ℝ) (L : ℕ) (Z S : Matrix ι d ℝ) (x : ι) :=
  ((cut (Fintype.card d) L)^2)⁻¹ • Jgram t Z S x

def bump (t : ℝ) (L : ℕ) (Z S : Matrix ι d ℝ) (D : Matrix d d ℝ) (x : ι) :=
  D + increment t L Z S x

omit [DecidableEq d] in
lemma increment_psd (ht : 0 < t) (hz : Function.Injective Z)
    (L : ℕ) (S : Matrix ι d ℝ) (x : ι) : (increment t L Z S x).PosSemidef :=
  (Jgram_psd ht hz S x).smul (by positivity)

omit [DecidableEq d] in
lemma bump_ge (ht : 0 < t) (hz : Function.Injective Z)
    (L : ℕ) (S : Matrix ι d ℝ) (D : Matrix d d ℝ) (x : ι) : D ≤ bump t L Z S D x :=
  le_add_of_nonneg_right (increment_psd ht hz L S x).nonneg

end
end SZC.Gram

/-! The gain at a single row when an anchor is selected. -/

namespace SZC.Gram
open Matrix Finset
open scoped MatrixOrder
noncomputable section
variable {ι d : Type} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d]

omit [Fintype ι] [DecidableEq ι] [DecidableEq d] in
lemma trace_cross {P Q : Matrix d d ℝ} (hp : Proj P) (hq : Proj Q) :
    0 ≤ trace (P * Q) := by
  simpa only [Matrix.zero_mul, Matrix.trace_zero] using trace_mono_mul hp.psd.nonneg hq.psd

omit [Fintype ι] [DecidableEq ι] [DecidableEq d] in
lemma trace_half {A B P Q : Matrix d d ℝ} (hp : Proj P) (hq : Proj Q)
    (ha : (1/2:ℝ) • P ≤ A) (hb : (1/2:ℝ) • Q ≤ B) :
    trace (P * Q)/4 ≤ trace (B * A) := by
  have hpa := hp.psd.smul (show (0:ℝ) ≤ 1/2 by norm_num)
  have hA := Matrix.nonneg_iff_posSemidef.mp (hpa.nonneg.trans ha)
  refine le_trans ?_ (trace_mono_mul hb hA)
  rw [trace_mul_comm ((1/2:ℝ) • Q)]
  have hh := trace_mono_mul ha (hq.psd.smul (show (0:ℝ) ≤ 1/2 by norm_num))
  refine le_trans (le_of_eq ?_) hh
  rw [Matrix.smul_mul, Matrix.mul_smul, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul]
  ring

variable {t : ℝ} {L j : ℕ} {Z S : Matrix ι d ℝ} {μ : ι → ℝ}
    {D : Matrix d d ℝ} {P : ℕ → ι → Matrix d d ℝ}

lemma Selection.anchor_le (s : Selection t L Z S μ D P j)
    (ht : 0 < t) (hz : Function.Injective Z) (hdim : 0 < Fintype.card d)
    {l : ℕ} (hl : l ≤ L) (x : ι) :
    P l x ≤ whiten D (increment t L Z S x) := by
  let e := cut (Fintype.card d)
  have he : 0 < e l := cut_pos hdim l
  have hL : 0 < e L := cut_pos hdim L
  have h₁ : P l x ≤ (e l ^ 2)⁻¹ • form t L Z S D l x := by
    have hh := smul_le_smul_of_nonneg_left (s.picks l hl x).lower
      (show 0 ≤ (e l ^ 2)⁻¹ by positivity)
    change (e l ^ 2)⁻¹ • ((e l ^ 2) • P l x) ≤ _ at hh
    rwa [smul_smul, inv_mul_cancel₀ (by positivity), one_smul] at hh
  have h₂ := cong (Jgram_antitone ht (level_ge ht.le hl) hz S x) (metric D)
  have h₃ : (e l ^ 2)⁻¹ ≤ (e L ^ 2)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_left₀ hL.le (cut_anti hdim hl) 2)
  rw [whiten, increment, Matrix.mul_smul, Matrix.smul_mul]
  exact h₁.trans ((smul_le_smul_of_nonneg_left h₂ (by positivity)).trans
    (smul_le_smul_of_nonneg_right h₃ (scaleForm_psd ht hz S (metric D) x).nonneg))

lemma Selection.row_drop (s : Selection t L Z S μ D P j) (ht : 0 < t)
    (hz : Function.Injective Z) (hd : 1 ≤ D) (hdim : 0 < Fintype.card d)
    {k l : ℕ} (hk : k ≤ L) (hl : l ≤ L) (i x : ι) :
    bill (cut (Fintype.card d) k) (form t L Z S (bump t L Z S D x) k i) ≤
      bill (cut (Fintype.card d) k) (form t L Z S D k i) - trace (P k i * P l x)/4 := by
  have hp := s.picks k hk i
  have hq := s.picks l hl x
  have hl' := hp.half (cut_pos hdim k)
  have hk' := hq.proj.inv_half (s.anchor_le ht hz hdim hl x)
  exact (whiten_bill_drop hd (Jgram_psd (ht.trans_le (level_ge ht.le hk)) hz S i)
    (increment_psd ht hz L S x) (cut (Fintype.card d) k)).trans
      (sub_le_sub_left (trace_half hp.proj hq.proj hl' hk') _)

def unitBill (t : ℝ) (L : ℕ) (Z S : Matrix ι d ℝ) (D : Matrix d d ℝ) (i : ι) :=
  ∑ k ∈ range (L+1), (2^k:ℝ)⁻¹ * bill (cut (Fintype.card d) k) (form t L Z S D k i)

lemma potential_sum (t : ℝ) (L : ℕ) (Z S : Matrix ι d ℝ) (μ : ι → ℝ) (D : Matrix d d ℝ) :
    potential t L Z S μ D = ∑ i, μ i * unitBill t L Z S D i := by
  simp only [potential, unitBill, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma Selection.unit_drop (s : Selection t L Z S μ D P j) (ht : 0 < t)
    (hz : Function.Injective Z) (hd : 1 ≤ D) (hdim : 0 < Fintype.card d)
    (hj : j < L) (i x : ι) :
    unitBill t L Z S (bump t L Z S D x) i ≤ unitBill t L Z S D i -
      (2^j:ℝ)⁻¹ * (trace (P j i * P (j+1) x)/4) := by
  let f := fun k => (2^k:ℝ)⁻¹ * (trace (P k i * P (j+1) x)/4)
  rw [unitBill, unitBill, le_sub_comm, ← sum_sub_distrib]
  refine le_trans (single_le_sum (f := f) ?_ (mem_range.mpr (Nat.lt_succ_of_le hj.le))) ?_
  · intro k hk
    have ha := (s.picks k (Nat.le_of_lt_succ (mem_range.mp hk)) i).proj
    have hb := (s.picks _ hj x).proj
    exact mul_nonneg (by positivity) (div_nonneg (trace_cross ha hb) (by norm_num))
  · refine sum_le_sum fun k hk => ?_
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (le_sub_comm.mp
      (s.row_drop ht hz hd hdim (Nat.le_of_lt_succ (mem_range.mp hk)) hj i x)) (by positivity)

end
end SZC.Gram

/-! Expected potential after one observation, using the joint law of
the Gaussian channel from Song and Zhang, equation (40). -/
namespace SZC.Gram
open Matrix Finset
open scoped MatrixOrder
noncomputable section

variable {ι d : Type} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d]

omit [DecidableEq ι] [DecidableEq d] [Fintype ι] in
lemma channel_weight (μ : ι → ℝ) (Z : Matrix ι d ℝ) {c : ℝ} (hc : 0 < c) :
    weighted μ (gauss c Z) = Post.gram μ Z (1/(2*c)) := by
  ext i j
  simp only [weighted, gauss, Matrix.of_apply, Post.gram, dotProduct, Pi.sub_apply, sq]
  congr 2
  field_simp

omit [DecidableEq ι] in
lemma average_posterior (μ : ι → ℝ) (R : Matrix ι ι ℝ)
    (hx : ∀ i, ∑ x, R i x ^ 2 = μ i) (hy : ∀ x, ∑ i, R i x ^ 2 = μ x)
    (f : ι → ℝ) (g e : ι → ι → ℝ) (h : ∀ i x, g x i ≤ f i - e i x) :
    (∑ x, μ x * ∑ i, Post.posterior μ R x i * g x i) ≤
      ∑ i, μ i * f i - ∑ i, ∑ x, R i x ^ 2 * e i x := by
  simp only [mul_sum, ← mul_assoc, Post.posterior_mass μ R hy]
  rw [sum_comm, ← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← hx i, sum_mul, ← sum_sub_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left (h i x) (sq_nonneg _)

variable {t : ℝ} {L j : ℕ} {Z S : Matrix ι d ℝ} {μ : ι → ℝ}
    {D : Matrix d d ℝ} {P : ℕ → ι → Matrix d d ℝ}

lemma Selection.drop (s : Selection t L Z S μ D P j)
    (ht : 1 ≤ t) (hz : Function.Injective Z) (hm : ∀ i, 0 ≤ μ i)
    (hd : 1 ≤ D) (hdim : 0 < Fintype.card d)
    (h : (∑ i ∈ univ.filter (fun i => P 0 i = 0), μ i) < 1/2)
    {R : Matrix ι ι ℝ} (hr : R.PosSemidef)
    (he : R * R = weighted μ (gauss (factorScale (level t L j) (level t L (j+1))) Z)) :
    (∑ x, μ x * potential t L Z S (Post.posterior μ R x) (bump t L Z S D x)) ≤
      potential t L Z S μ D - discounted μ P j / 20 := by
  obtain ⟨_,hj,hj'⟩ := s.next h
  have hR : Rᵀ = R := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hr.isHermitian.eq
  have he' (x : ι) : (R * R) x x = μ x := by
    rw [he]
    simp only [weighted, Matrix.of_apply, gauss_diag, mul_one, Real.mul_self_sqrt (hm x)]
  have hx (i : ι) : ∑ x, R i x ^ 2 = μ i := by rw [Post.row_mass hR, he']
  have hy (x : ι) : ∑ i, R i x ^ 2 = μ x := by rw [Post.col_mass hR, he']
  simp only [potential_sum]
  refine (average_posterior μ R hx hy (unitBill t L Z S D)
    (fun x => unitBill t L Z S (bump t L Z S D x))
    (fun i x => (2^j:ℝ)⁻¹ * (trace (P j i * P (j+1) x)/4))
    (s.unit_drop (lt_of_lt_of_le zero_lt_one ht) hz hd hdim hj)).trans
    (sub_le_sub_left ?_ _)
  have hs := mul_le_mul_of_nonneg_left (hj' R hr he)
    (show 0 ≤ (2^j:ℝ)⁻¹/4 by positivity)
  refine le_trans (le_of_eq ?_) (hs.trans_eq ?_)
  · unfold discounted
    ring
  · simp only [mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun x _ => by ring

end
end SZC.Gram
