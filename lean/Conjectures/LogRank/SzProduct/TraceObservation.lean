import Conjectures.LogRank.SzProduct.TraceRec
import Conjectures.LogRank.SzProduct.TracePrep
import Conjectures.LogRank.SzProduct.PostCov

/- The finite observation calculus in Song–Zhang, Lemma 3.7. -/
namespace SZC.Trace
open Matrix Finset
noncomputable section

/-- The single-step conclusions of Lemma 3.6. -/
def Channel (Y D : Type) [Fintype Y] [Fintype D] : Prop :=
  ∀ (r : ℕ), 2 ≤ r → Fintype.card Y ≤ 2 ^ r → Fintype.card D ≤ r+1 →
  ∀ μ : Y → ℝ, Law μ → ∀ (w : Y → D → ℝ) (L : ℝ), 0 < L →
  ∃ φ : Y → Y → ℝ, (∀ z, Law (φ z)) ∧ (∀ x, ∑ z, μ z * φ z x = μ x) ∧
    (∑ z, μ z * Post.KL (φ z) μ) ≤
      (4 + 4 * (∑ x, μ x * (w x ⬝ᵥ w x)) / L) * Real.log ((r:ℝ)+2) ∧
    ∀ {J : Type} [Fintype J] (c : J → ℝ) (g : J → D → ℝ) (m : D → ℝ),
      (∀ j x, g j ⬝ᵥ w x = 0 ∨ g j ⬝ᵥ w x = 1) →
      let b := ∑ j, c j • g j
      ∑ z, μ z * ∑ x, φ z x * (b ⬝ᵥ w x - b ⬝ᵥ w z)^2 ≤
        4*L^2*∑ x, μ x * hs
          (∑ j, (c j * (g j ⬝ᵥ m - g j ⬝ᵥ w x)) • vecMulVec (g j) (g j))

structure View {Y : Type} [Fintype Y] (q : Y → ℝ) (Z : Type) [Fintype Z] where
  wt : Z → ℝ
  row : Z → Y → ℝ
  law : Law wt
  valid : ∀ z, Law (row z)
  marginal : ∀ x, ∑ z, wt z * row z x = q x

namespace View
variable {Y Z V D : Type} [Fintype Y] [Fintype Z] [Fintype V] [Fintype D]
  {q : Y → ℝ}

def info (P : View q Z) : ℝ := ∑ z, P.wt z * Post.KL (P.row z) q

def trivial (hq : Law q) : View q Unit :=
  ⟨fun _ => 1, fun _ => q, ⟨fun _ => zero_le_one,by simp⟩, fun _ => hq, fun x => by simp⟩

lemma info_trivial (hq : Full q) : (trivial hq.law).info = 0 := by
  simp [info, trivial, Post.KL, fun i => (hq.1 i).ne']

lemma integrate (P : View q Z) (f : Y → ℝ) :
    (∑ z, P.wt z * ∑ x, P.row z x * f x) = ∑ x, q x * f x := by
  simp only [mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul, P.marginal]

lemma point_le (P : View q Z) (z : Z) (x : Y) : P.wt z * P.row z x ≤ q x := by
  rw [← P.marginal x]
  exact single_le_sum (f := fun t => P.wt t * P.row t x)
    (fun t _ => mul_nonneg (P.law.1 t) ((P.valid t).1 x)) (mem_univ z)

def refineBy (P : View q Z) (Q : ∀ z, View (P.row z) V) : View q (Z × V) where
  wt u := P.wt u.1 * (Q u.1).wt u.2
  row u := (Q u.1).row u.2
  law := ⟨fun u => mul_nonneg (P.law.1 u.1) ((Q u.1).law.1 u.2), by
    simp only [Fintype.sum_prod_type, ← mul_sum, fun z => (Q z).law.2, mul_one, P.law.2]⟩
  valid u := (Q u.1).valid u.2
  marginal x := by
    simp only [Fintype.sum_prod_type, mul_assoc, ← mul_sum, fun z => (Q z).marginal x,
      P.marginal]

lemma info_total (P : View q Z) {r : Y → ℝ} (hr : Full r) :
    (∑ z, P.wt z * Post.KL (P.row z) r) = Post.KL q r + P.info := by
  unfold info Post.KL
  rw [← P.integrate (fun x => Real.log (q x / r x)), ← sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  simp only [Finset.mul_sum, ← sum_add_distrib, ← mul_assoc]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : P.wt z * P.row z x = 0
  · simp only [h, zero_mul, add_zero]
  have hx := right_ne_zero_of_mul h
  have hq : 0 < q x := lt_of_lt_of_le
    (lt_of_le_of_ne (mul_nonneg (P.law.1 z) ((P.valid z).1 x)) (Ne.symm h)) (P.point_le z x)
  rw [Real.log_div hx (hr.1 x).ne', Real.log_div hq.ne' (hr.1 x).ne',
    Real.log_div hx hq.ne']
  ring

lemma info_refineBy (P : View q Z) (Q : ∀ z, View (P.row z) V) (hq : Full q) :
    (P.refineBy Q).info = P.info + ∑ z, P.wt z * (Q z).info := by
  change (∑ u : Z × V, P.wt u.1 * (Q u.1).wt u.2 * Post.KL ((Q u.1).row u.2) q) =
    (∑ z, P.wt z * Post.KL (P.row z) q) + _
  rw [Fintype.sum_prod_type, ← sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  simp only [mul_assoc, ← Finset.mul_sum, (Q z).info_total hq, mul_add]

def mean (P : View q Z) (v : Y → D → ℝ) (z : Z) : D → ℝ :=
  ∑ x, P.row z x • v x

lemma mean_dot (P : View q Z) (v : Y → D → ℝ) (z : Z) (u : D → ℝ) :
    u ⬝ᵥ P.mean v z = ∑ x, P.row z x * (u ⬝ᵥ v x) := by
  simp only [mean, dotProduct_sum, dotProduct_smul, smul_eq_mul]

def error (P : View q Z) (v : Y → D → ℝ) (u : D → ℝ) :=
  ∑ z, P.wt z * ∑ x, P.row z x * (u ⬝ᵥ v x - u ⬝ᵥ P.mean v z)^2

lemma estimate (P : View q Z) (v : Y → D → ℝ) (u : D → ℝ) (pred : Z → ℝ) :
    P.error v u ≤ ∑ z, P.wt z * ∑ x, P.row z x * (u ⬝ᵥ v x - pred z)^2 := by
  unfold error
  refine sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ (P.law.1 z)
  have expand (s : ℝ) :
      (∑ x, P.row z x * (u ⬝ᵥ v x - s)^2) =
      (∑ x, P.row z x * (u ⬝ᵥ v x)^2) - 2*s * (u ⬝ᵥ P.mean v z) + s^2 := by
    rw [P.mean_dot]
    calc
      _ = ∑ x, ((P.row z x * (u ⬝ᵥ v x)^2) -
          2*s * (P.row z x * (u ⬝ᵥ v x)) + P.row z x * s^2) :=
        sum_congr rfl fun _ _ => by ring
      _ = _ := by
        rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, (P.valid z).2, one_mul]
  rw [expand,expand]
  linarith only [sq_nonneg (u ⬝ᵥ P.mean v z - pred z)]

end View
end
end SZC.Trace

/- Deterministic prediction estimates, Song–Zhang, Lemma 3.7. -/
namespace SZC.Trace
open Matrix Finset
open scoped MatrixOrder
noncomputable section
variable {D Y J : Type} [Fintype D] [Fintype Y] [Fintype J] [DecidableEq D]

theorem symm_root {A : Matrix D D ℝ} (ha : A.PosDef) :
    ∃ R : Matrix D D ℝ, R.PosDef ∧ Rᵀ = R ∧ R*R = A := by
  let R := CFC.sqrt A
  have hp : R.PosSemidef := (CFC.sqrt_nonneg _).posSemidef
  have he : R*R = A := by
    rw [← sq]
    exact CFC.sq_sqrt _ ha.posSemidef.nonneg
  have hu : IsUnit (R*R) := he.symm ▸ ha.isUnit
  refine ⟨R,hp.posDef_iff_isUnit.mpr (isUnit_mul_self_iff.mp hu),?_,he⟩
  simpa only [conjTranspose_eq_transpose_of_trivial] using hp.isHermitian.eq

lemma inv_trace {A B : Matrix D D ℝ} (ha : A.PosDef) (hb : B.PosDef) (h : A ≤ B) :
    trace B⁻¹ ≤ trace A⁻¹ := by
  have ht : A⁻¹ᵀ = A⁻¹ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using ha.inv.isHermitian.eq
  have hu : B⁻¹ᵀ = B⁻¹ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hb.inv.isHermitian.eq
  have h1 := quad_nonneg (Matrix.le_iff.mp h) B⁻¹
  have h2 := quad_nonneg ha.posSemidef (A⁻¹ - B⁻¹)
  have hi := A.nonsing_inv_mul (A.isUnit_iff_isUnit_det.mp ha.isUnit)
  have hj := A.mul_nonsing_inv (A.isUnit_iff_isUnit_det.mp ha.isUnit)
  have hl := B.nonsing_inv_mul (B.isUnit_iff_isUnit_det.mp hb.isUnit)
  have he : B⁻¹ * A * A⁻¹ = B⁻¹ := by rw [Matrix.mul_assoc, hj, Matrix.mul_one]
  simp only [quad, transpose_sub,ht,hu, Matrix.mul_sub, Matrix.sub_mul, hi,hl,he,
    Matrix.one_mul, trace_sub] at h1 h2
  linarith only [h1,h2]

lemma qf_inv {R : Matrix D D ℝ} (hp : R.PosDef) (hr : Rᵀ = R)
    (u v : D → ℝ) :
    (R *ᵥ u) ⬝ᵥ (R⁻¹ *ᵥ v) = u ⬝ᵥ v := by
  have hi := R.mul_nonsing_inv (R.isUnit_iff_isUnit_det.mp hp.isUnit)
  rw [← vecMul_transpose, hr, ← dotProduct_mulVec, mulVec_mulVec, hi, one_mulVec]

lemma qf_shift {R : Matrix D D ℝ} (hr : Rᵀ = R)
    (u v : D → ℝ) :
    u ⬝ᵥ (R⁻¹ *ᵥ v) = (R⁻¹ *ᵥ u) ⬝ᵥ v := by
  rw [dotProduct_mulVec, ← mulVec_transpose, transpose_nonsing_inv, hr]

lemma qf_shift_sq {R : Matrix D D ℝ} (hp : R.PosDef) (hr : Rᵀ = R) (u : D → ℝ) :
    (R⁻¹ *ᵥ u) ⬝ᵥ ((R*R) *ᵥ (R⁻¹ *ᵥ u)) = u ⬝ᵥ u := by
  have hi := R.mul_nonsing_inv (R.isUnit_iff_isUnit_det.mp hp.isUnit)
  rw [mulVec_mulVec, Matrix.mul_assoc, hi, Matrix.mul_one,
    dotProduct_comm]
  exact qf_inv hp hr u u

lemma expected_inv {A R : Matrix D D ℝ} (hr : Rᵀ = R) (he : R*R = A)
    {q : Y → ℝ} {v : Y → D → ℝ}
    (hv : ∀ i j, ∑ x, q x * v x i * v x j = if i = j then 1 else 0) :
    (∑ x, q x * ((R⁻¹ *ᵥ v x) ⬝ᵥ (R⁻¹ *ᵥ v x))) = trace A⁻¹ := by
  rw [← expected hv]
  refine sum_congr rfl fun x _ => ?_
  rw [← he, Matrix.mul_inv_rev, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
    transpose_nonsing_inv, hr, dotProduct_comm]

lemma residual_le {T S : Matrix D D ℝ} (hs : hs S = 1) (hi : T*S = 1) (u : D → ℝ) :
    (∑ i, u i ^ 2) ≤ ∑ i, (T *ᵥ u) i ^ 2 := by
  have hr : S*T = 1 := mul_eq_one_comm.mp hi
  calc
    _ = ∑ i, (S *ᵥ (T *ᵥ u)) i ^ 2 := by rw [mulVec_mulVec,hr,one_mulVec]
    _ ≤ ∑ i, (∑ j, S i j ^ 2) * ∑ j, (T *ᵥ u) j ^ 2 :=
      sum_le_sum fun i _ => sum_mul_sq_le_sq_mul_sq univ (S i) (T *ᵥ u)
    _ = _ := by rw [← sum_mul, ← hs_sum, hs, one_mul]

variable {n k : ℝ} {T W S : Matrix D D ℝ} {a : Matrix J D ℝ} {F : ℕ → Matrix D D ℝ}

lemma Tower.predict (h : Tower n k T W a F) (hn : 0 < n) (hk : 0 < k)
    (hs : hs S = 1) (hi : T*S = 1) (i : ℕ) {R : Matrix D D ℝ}
    (hr : Rᵀ = R) (he : R*R = F i) (u : D → ℝ) :
    ∃ c : J → ℝ,
      (∑ j, (u - moment a c) j ^ 2) ≤ n⁻¹^10 * (u ⬝ᵥ (F (i+1) *ᵥ u)) ∧
      (∑ j, moment₃ R a c j ^ 2) ≤ k⁻¹^2 * (u ⬝ᵥ (F (i+1) *ᵥ u)) := by
  obtain ⟨c,hc⟩ := (h.step i u).1
  refine ⟨c,?_⟩
  have hW : 0 ≤ ∑ j, (W *ᵥ u) j ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hB := mul_nonneg hk.le (hs_nonneg (R * moment₂ a c * R))
  have hC := mul_nonneg (sq_nonneg k)
    (show 0 ≤ ∑ j, moment₃ R a c j ^ 2 from sum_nonneg fun _ _ => sq_nonneg _)
  have hT := mul_nonneg (show 0 ≤ n^10 by positivity)
    (show 0 ≤ ∑ j, (T *ᵥ (u - moment a c)) j ^ 2 from sum_nonneg fun _ _ => sq_nonneg _)
  simp only [stage, ← he, second_tensor a hr, third_tensor a hr] at hc
  constructor
  · refine (residual_le hs hi _).trans ?_
    rw [inv_pow, le_inv_mul_iff₀ (by positivity)]
    linarith only [hc,hW,hB,hC]
  · rw [inv_pow, le_inv_mul_iff₀ (by positivity)]
    linarith only [hc,hW,hB,hT]

end
end SZC.Trace

/- Revealing the sign at the end of a finite observation. The predictor is
the old conditional mean multiplied by the revealed sign. -/
namespace SZC.Trace
open Matrix Finset
open scoped MatrixOrder
noncomputable section
variable {Y Z D : Type} [Fintype Y] [Fintype Z] [Fintype D]

private lemma two_cells {μ : Y → ℝ} (hm : Law μ) (f : Y → Bool) :
    ∃ P : View μ Bool, P.info ≤ 2 ∧
      ∀ z y, P.wt z * P.row z y = if f y = z then μ y else 0 := by
  let r (z : Bool) (y : Y) := if f y = z then μ y else 0
  let u (z : Bool) := ∑ y, r z y
  have hr (z y) : 0 ≤ r z y := by unfold r; split; exact hm.1 y; exact le_rfl
  have hu (z) : 0 ≤ u z := sum_nonneg fun _ _ => hr z _
  have hsum : ∑ z, u z = 1 := by
    unfold u
    rw [sum_comm]
    simpa only [r, sum_ite_eq, mem_univ, ite_true] using hm.2
  let ρ (z : Bool) (y : Y) := if u z = 0 then μ y else r z y / u z
  have hv z : Law (ρ z) := by
    by_cases h : u z = 0
    · simpa only [ρ,h,ite_true] using hm
    · refine ⟨fun y => by simpa only [ρ,ite_eq_right h] using div_nonneg (hr z y) (hu z),?_⟩
      simp only [ρ,ite_eq_right h,← sum_div]
      exact div_self h
  have e z y : u z * ρ z y = r z y := by
    by_cases h : u z = 0
    · have he : r z y ≤ u z := single_le_sum (f := r z) (fun t _ => hr z t) (mem_univ y)
      rw [h,zero_mul]
      exact le_antisymm (hr z y) (he.trans h.le)
    · simp only [ρ,ite_eq_right h, mul_div_cancel₀ _ h]
  have ht y : ∑ z, u z * ρ z y = μ y := by simp only [e,r,sum_ite_eq,mem_univ,ite_true]
  refine ⟨⟨u,ρ,⟨hu,hsum⟩,hv,ht⟩,?_,e⟩
  have hz (z : Bool) : u z * Post.KL (ρ z) μ ≤ 1 := by
    by_cases h : u z = 0
    · rw [h,zero_mul]; exact zero_le_one
    have hp : 0 < u z := lt_of_le_of_ne (hu z) (Ne.symm h)
    have he : Post.KL (ρ z) μ = Real.log (1/u z) := by
      calc
        _ = ∑ y, ρ z y * Real.log (1/u z) := by
          refine sum_congr rfl fun y _ => ?_
          by_cases h0 : ρ z y = 0
          · rw [h0,zero_mul,zero_mul]
          have hy : μ y = u z * ρ z y := by
            have hey := e z y
            unfold r at hey
            split at hey
            · exact hey.symm
            · exact (mul_ne_zero h h0 hey).elim
          rw [hy, show ρ z y / (u z * ρ z y) = 1 / u z by field_simp]
        _ = _ := by rw [← sum_mul,(hv z).2,one_mul]
    rw [he]
    have hlog := Real.log_le_sub_one_of_pos (one_div_pos.mpr hp)
    exact (mul_le_mul_of_nonneg_left (hlog.trans (sub_le_self _ zero_le_one)) hp.le).trans_eq
      (by field_simp)
  exact (sum_le_sum (s := univ) fun z _ => hz z).trans_eq (by simp)

omit [Fintype D] in
lemma cov_psd {q : Y → ℝ} (P : View q Z) (v : Y → D → ℝ) (pred : Z → D → ℝ) :
    (Post.covariance P.wt P.row v pred).PosSemidef := by
  unfold Post.covariance
  refine posSemidef_sum _ fun z _ => PosSemidef.smul ?_ (P.law.1 z)
  refine posSemidef_sum _ fun y _ => PosSemidef.smul ?_ ((P.valid z).1 y)
  simpa only [star_trivial] using posSemidef_vecMulVec_self_star (v y - pred z)

def signed (s : D → ℝ) (v : Y → D → ℝ) (y : Y) := (s ⬝ᵥ v y) • v y

theorem View.reveal {q : Y → ℝ} (P : View q Z) (hq : Full q)
    (s : D → ℝ) (v : Y → D → ℝ) (hv : ∀ y, (s ⬝ᵥ v y)^2 = 1) :
    ∃ (Q : View q (Z × Bool)) (pred : Z × Bool → D → ℝ), Q.info ≤ P.info + 2 ∧
      let C := Post.covariance Q.wt Q.row v pred
      C.PosSemidef ∧ C *ᵥ s = 0 ∧ ∀ u, u ⬝ᵥ (C *ᵥ u) = P.error (signed s v) u := by
  let f (y : Y) := decide (s ⬝ᵥ v y = 1)
  let sgn (b : Bool) : ℝ := if b then 1 else -1
  have hsgn (y : Y) : sgn (f y) = s ⬝ᵥ v y := by
    rcases sq_eq_one_iff.mp (hv y) with h|h <;> norm_num [sgn,f,h]
  choose B hB he using fun z => two_cells (P.valid z) f
  let Q := P.refineBy B
  let m := P.mean (signed s v)
  let pred (t : Z × Bool) := sgn t.2 • m t.1
  have hi : Q.info ≤ P.info + 2 := by
    unfold Q
    rw [P.info_refineBy B hq]
    refine add_le_add le_rfl ?_
    exact (sum_le_sum (s := univ) fun z _ => mul_le_mul_of_nonneg_left (hB z)
      (P.law.1 z)).trans_eq (by rw [← sum_mul,P.law.2,one_mul])
  let C := Post.covariance Q.wt Q.row v pred
  have hps : C.PosSemidef := cov_psd Q v pred
  have hqf (u : D → ℝ) : u ⬝ᵥ (C *ᵥ u) = P.error (signed s v) u := by
    unfold C
    rw [Post.cov_form,Fintype.sum_prod_type]
    refine sum_congr rfl fun z _ => ?_
    simp only [Q, View.refineBy, mul_assoc, ← mul_sum]
    apply congrArg (P.wt z * ·)
    simp only [mul_sum, ← mul_assoc, he]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    simp only [ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
    simp only [pred,hsgn,signed,dotProduct_smul,smul_eq_mul,m]
    have eq (x a b : ℝ) (hx : x^2 = 1) : (a - x*b)^2 = (x*a - b)^2 := by
      rw [sub_sq,sub_sq,mul_pow,mul_pow,hx]
      ring
    rw [eq _ _ _ (hv y)]
  refine ⟨Q,pred,hi,hps,?_,hqf⟩
  apply hps.dotProduct_mulVec_zero_iff.mp
  rw [star_trivial,hqf]
  have hs (y : Y) : s ⬝ᵥ signed s v y = 1 := by
    rw [signed, dotProduct_smul,smul_eq_mul,← sq,hv]
  simp only [View.error,P.mean_dot,hs,mul_one,fun z => (P.valid z).2,sub_self,
    zero_pow (by decide : 2 ≠ 0),mul_zero,sum_const_zero]

end
end SZC.Trace

/- Contracting the third moment under a mean-square posterior error bound. -/
namespace SZC.Trace
open Matrix Finset
noncomputable section
variable {Y Z D J : Type} [Fintype Y] [Fintype Z] [Fintype D] [Fintype J]

def contraction (g : J → D → ℝ) (c : J → ℝ) (m w : D → ℝ) :=
  ∑ j, (c j * (g j ⬝ᵥ m - g j ⬝ᵥ w)) • vecMulVec (g j) (g j)

def fiber (g : J → D → ℝ) (c : J → ℝ) (i j : D) :=
  ∑ t, (c t * g t i * g t j) • g t

lemma contraction_sq (g : J → D → ℝ) (c : J → ℝ) (m w : D → ℝ) :
    hs (contraction g c m w) =
      ∑ i, ∑ j, (fiber g c i j ⬝ᵥ w - fiber g c i j ⬝ᵥ m)^2 := by
  rw [hs_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [← neg_sq (fiber g c i j ⬝ᵥ w - fiber g c i j ⬝ᵥ m),neg_sub]
  apply congrArg (fun x : ℝ => x^2)
  simp only [contraction, fiber, sum_dotProduct, smul_dotProduct, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, vecMulVec_apply, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

lemma fiber_sq (R : Matrix D D ℝ) (a : Matrix J D ℝ) (c : J → ℝ) :
    let g := fun j => R *ᵥ a j
    (∑ i, ∑ j, fiber g c i j ⬝ᵥ fiber g c i j) = ∑ t, moment₃ R a c t ^ 2 := by
  intro g
  simp only [Fintype.sum_prod_type, ← sq_dot]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun t _ => ?_
  simp only [fiber, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, moment₃, g]

variable [DecidableEq D]

lemma View.contract {q : Y → ℝ} (P : View q Z) (v : Y → D → ℝ)
    {R : Matrix D D ℝ} (hp : R.PosDef) (hr : Rᵀ = R)
    {e : ℝ} (herr : ∀ u, P.error v u ≤ e * (u ⬝ᵥ ((R*R) *ᵥ u)))
    (a : Matrix J D ℝ) (c : J → ℝ) :
    let g := fun j => R *ᵥ a j
    let m := fun z => R⁻¹ *ᵥ P.mean v z
    let w := fun x => R⁻¹ *ᵥ v x
    (∑ z, P.wt z * ∑ x, P.row z x * hs (contraction g c (m z) (w x))) ≤
      e * ∑ t, moment₃ R a c t ^ 2 := by
  intro g m w
  have he (u : D → ℝ) :
      (∑ z, P.wt z * ∑ x, P.row z x * (u ⬝ᵥ w x - u ⬝ᵥ m z)^2) ≤ e * (u ⬝ᵥ u) := by
    simp only [w,m,qf_shift hr]
    exact (herr (R⁻¹ *ᵥ u)).trans_eq (by rw [qf_shift_sq hp hr])
  rw [← fiber_sq]
  simp only [contraction_sq, mul_sum]
  calc
    _ = ∑ i, ∑ j, ∑ z, ∑ x, P.wt z * (P.row z x *
        (fiber g c i j ⬝ᵥ w x - fiber g c i j ⬝ᵥ m z)^2) := by
      have move (f : Z → Y → D → D → ℝ) :
          (∑ z, ∑ x, ∑ i, ∑ j, f z x i j) = ∑ i, ∑ j, ∑ z, ∑ x, f z x i j := by
        simp only [← Fintype.sum_prod_type' (α₁ := Z) (α₂ := Y),
          ← Fintype.sum_prod_type' (α₁ := D) (α₂ := D)]
        rw [sum_comm]
      exact move _
    _ ≤ _ := sum_le_sum fun i _ => sum_le_sum fun j _ => by
      simpa only [mul_sum] using he (fiber g c i j)

end
end SZC.Trace

/- One layer of recursive prediction. The channel is chosen from the old
observation, before the direction for the new error bound is specified. -/
namespace SZC.Trace
open Matrix Finset
open scoped MatrixOrder
noncomputable section
variable {Y Z D J : Type} [Fintype Y] [Fintype Z] [Fintype D] [Fintype J]
  {q : Y → ℝ}

lemma View.successor (P : View q Z) (hq : Full q)
    (ch : Channel Y D) (r : ℕ) (hr : 2 ≤ r) (hm : Fintype.card Y ≤ 2 ^ r)
    (hd : Fintype.card D ≤ r+1) (w : Y → D → ℝ) {L : ℝ} (hl : 0 < L) :
    ∃ Q : View q (Z × Y), Q.info ≤ P.info +
        (4 + 4 * (∑ x, q x * (w x ⬝ᵥ w x)) / L) * Real.log ((r:ℝ)+2) ∧
      ∀ (c : J → ℝ) (g : J → D → ℝ) (m : Z → D → ℝ),
        (∀ j x, g j ⬝ᵥ w x = 0 ∨ g j ⬝ᵥ w x = 1) →
        let b := ∑ j, c j • g j
        (∑ t, Q.wt t * ∑ x, Q.row t x * (b ⬝ᵥ w x - b ⬝ᵥ w t.2)^2) ≤
          4*L^2*∑ z, P.wt z * ∑ x, P.row z x * hs (contraction g c (m z) (w x)) := by
  choose φ hv hmarg hi he using fun z => ch r hr hm hd (P.row z) (P.valid z) w L hl
  let Q (z : Z) : View (P.row z) Y := ⟨P.row z, φ z, P.valid z, hv z, hmarg z⟩
  refine ⟨P.refineBy Q, ?_, ?_⟩
  · rw [P.info_refineBy Q hq]
    refine add_le_add le_rfl ((sum_le_sum fun z _ =>
      mul_le_mul_of_nonneg_left (hi z) (P.law.1 z)).trans_eq ?_)
    let f (x : Y) := w x ⬝ᵥ w x
    rw [← P.integrate f]
    have eq (z : Z) (s : ℝ) :
        P.wt z * ((4 + 4 * s / L) * Real.log ((r : ℝ)+2)) =
        (P.wt z * 4 + 4 * (P.wt z * s) / L) * Real.log ((r : ℝ)+2) := by ring
    simp only [eq, ← sum_mul, sum_add_distrib, ← sum_div, ← mul_sum, P.law.2, one_mul, f]
  · intro c g m hbit b
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine sum_le_sum fun z _ => ?_
    have hh := mul_le_mul_of_nonneg_left (he z c g (m z) hbit) (P.law.1 z)
    rw [mul_left_comm (4*L^2)]
    refine le_trans (le_of_eq ?_) hh
    conv_rhs => rw [Finset.mul_sum]
    exact sum_congr rfl fun y _ => mul_assoc _ _ _

lemma View.predict_error (P : View q Z) (v : Y → D → ℝ) (u h : D → ℝ) (pred : Z → ℝ) :
    P.error v u ≤ 2*(∑ x, q x * ((u-h) ⬝ᵥ v x)^2) +
      2*(∑ z, P.wt z * ∑ x, P.row z x * (h ⬝ᵥ v x - pred z)^2) := by
  apply (P.estimate v u pred).trans
  rw [← P.integrate (fun x => ((u-h) ⬝ᵥ v x)^2), Finset.mul_sum, Finset.mul_sum,
    ← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  rw [mul_left_comm (2:ℝ), mul_left_comm (2:ℝ) (P.wt z)
    (∑ x, P.row z x * (h ⬝ᵥ v x - pred z)^2), ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (P.law.1 z)
  rw [Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [mul_left_comm (2:ℝ), mul_left_comm (2:ℝ) (P.row z x)
    ((h ⬝ᵥ v x - pred z)^2),← mul_add]
  apply mul_le_mul_of_nonneg_left _ ((P.valid z).1 x)
  rw [sub_dotProduct]
  linarith only [sq_nonneg (u ⬝ᵥ v x - 2 * (h ⬝ᵥ v x) + pred z)]

lemma synthesize (R : Matrix D D ℝ) (a : Matrix J D ℝ) (c : J → ℝ) :
    (∑ j, c j • (R *ᵥ a j)) = R *ᵥ moment a c := by
  rw [moment_act R a c]
  ext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, moment]

variable [DecidableEq D]
variable {r : ℕ} {k L e : ℝ} {T W S : Matrix D D ℝ} {a : Matrix J D ℝ}
  {F : ℕ → Matrix D D ℝ}

theorem Tower.advance (H : Tower (r:ℝ) k T W a F) (P : View q Z)
    (hq : Full q) (ch : Channel Y D) (hr : 2 ≤ r)
    (hm : Fintype.card Y ≤ 2 ^ r) (hd : Fintype.card D ≤ r+1)
    (hk : 0 < k) (hl : 0 < L) (hs : hs S = 1) (hi : T*S = 1)
    (v : Y → D → ℝ) (hv : ∀ i j, ∑ x, q x * v x i * v x j = if i = j then 1 else 0)
    (hb : ∀ j x, a j ⬝ᵥ v x = 0 ∨ a j ⬝ᵥ v x = 1)
    (i : ℕ) (hi' : 1 ≤ i) (he : 0 ≤ e)
    (herr : ∀ u, P.error v u ≤ e * (u ⬝ᵥ (F i *ᵥ u))) :
    ∃ Q : View q (Z × Y), Q.info ≤ P.info +
        (4 + 4 * trace ((F 1)⁻¹) / L) * Real.log ((r:ℝ)+2) ∧
      ∀ u, Q.error v u ≤ (2*(r:ℝ)⁻¹^10 + 8*(L/k)^2*e) * (u ⬝ᵥ (F (i+1) *ᵥ u)) := by
  obtain ⟨R,hp,ht,hR⟩ := symm_root (H.pos i)
  let w (x : Y) := R⁻¹ *ᵥ v x
  obtain ⟨Q,hQ,hbQ⟩ := P.successor (J := J) hq ch r hr hm hd w hl
  refine ⟨Q,hQ.trans ?_, fun u => ?_⟩
  · unfold w
    rw [expected_inv ht hR hv]
    have hle := inv_trace (H.pos 1) (H.pos i) (H.mono hi')
    have hlog : 0 ≤ Real.log ((r:ℝ)+2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) r])
    gcongr
  · obtain ⟨c,hδ,hC⟩ := H.predict (by positivity) hk hs hi i ht hR u
    let g (j : J) := R *ᵥ a j
    let m (z : Z) := R⁻¹ *ᵥ P.mean v z
    have hbit (j x) : g j ⬝ᵥ w x = 0 ∨ g j ⬝ᵥ w x = 1 := by
      unfold g w
      rw [qf_inv hp ht]
      exact hb j x
    have he₁ := hbQ c g m hbit
    have rep (x : Y) :
        (∑ j, c j • g j) ⬝ᵥ w x = moment a c ⬝ᵥ v x := by
      unfold g w
      rw [synthesize R a c,qf_inv hp ht]
    simp only [rep] at he₁
    have he₂ := P.contract v hp ht (e:=e) (fun t => by rw [hR]; exact herr t) a c
    have he₃ := he₁.trans (mul_le_mul_of_nonneg_left
      (he₂.trans (mul_le_mul_of_nonneg_left hC he)) (by positivity))
    have he₄ : (∑ x, q x * ((u - moment a c) ⬝ᵥ v x)^2) =
        ∑ j, (u - moment a c) j ^ 2 := by
      let t := u - moment a c
      calc
        _ = ∑ j, ∑ l, ∑ x, t j * t l * (q x * v x j * v x l) := by
          simp only [sq, dotProduct, Finset.sum_mul, Finset.mul_sum]
          rw [sum_comm]
          exact sum_congr rfl fun j _ => by
            rw [sum_comm]
            exact sum_congr rfl fun l _ => sum_congr rfl fun x _ => by unfold t; ring
        _ = _ := by simp [← mul_sum, hv, t, sq]
    apply (Q.predict_error v u (moment a c) (fun z => moment a c ⬝ᵥ v z.2)).trans
    rw [he₄]
    exact (add_le_add (mul_le_mul_of_nonneg_left hδ zero_le_two)
      (mul_le_mul_of_nonneg_left he₃ zero_le_two)).trans_eq (by rw [div_eq_mul_inv]; ring)

end
end SZC.Trace

/- Iterating the averaged prediction bound, Song–Zhang, Lemma 3.7. -/
namespace SZC.Trace
open Matrix Finset
open scoped MatrixOrder
noncomputable section
variable {Y D J : Type} [Fintype Y] [Fintype D] [Fintype J]

omit [Fintype Y] [Fintype J] in
lemma signed_bits (s : D → ℝ) (s' : J → D → ℝ) (v : Y → D → ℝ)
    (hs : ∀ y, (s ⬝ᵥ v y)^2 = 1) (hs' : ∀ j y, (s' j ⬝ᵥ v y)^2 = 1)
    (a : Matrix J D ℝ) (ha : ∀ j i, a j i = (s i - s' j i)/2) (j : J) (y : Y) :
    a j ⬝ᵥ signed s v y = 0 ∨ a j ⬝ᵥ signed s v y = 1 := by
  have he : a j = (1/2:ℝ) • (s - s' j) := by
    ext i
    rw [ha, Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
    ring
  rw [he,signed,dotProduct_smul,smul_dotProduct,sub_dotProduct,smul_eq_mul,smul_eq_mul]
  rcases sq_eq_one_iff.mp (hs y) with h|h <;>
    rcases sq_eq_one_iff.mp (hs' j y) with h'|h' <;> norm_num [h,h']

variable [DecidableEq D] {q : Y → ℝ} {v : Y → D → ℝ}

lemma signed_ortho (s : D → ℝ) (hs : ∀ y, (s ⬝ᵥ v y)^2 = 1)
    (hv : ∀ i j, ∑ x, q x * v x i * v x j = if i = j then 1 else 0) :
    ∀ i j, ∑ x, q x * signed s v x i * signed s v x j = if i = j then 1 else 0 := by
  intro i j
  rw [← hv i j]
  refine sum_congr rfl fun x _ => ?_
  simp only [signed, Pi.smul_apply, smul_eq_mul]
  linear_combination q x * v x i * v x j * hs x

lemma ortho_sq (hv : ∀ i j, ∑ x, q x * v x i * v x j = if i = j then 1 else 0)
    (u : D → ℝ) : (∑ x, q x * (u ⬝ᵥ v x)^2) = u ⬝ᵥ u := by
  calc
    _ = ∑ j, ∑ l, ∑ x, u j * u l * (q x * v x j * v x l) := by
      simp only [sq, dotProduct, Finset.sum_mul, Finset.mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun j _ => by
        rw [sum_comm]
        exact sum_congr rfl fun l _ => sum_congr rfl fun x _ => by ring
    _ = _ := by simp [← mul_sum,hv,dotProduct]

private def slack (r j : ℕ) : ℝ := Real.exp ((-10:ℝ)*j) + 3*(r:ℝ)⁻¹^10

private lemma slack_pos (r j : ℕ) : 0 ≤ slack r j := by unfold slack; positivity

private lemma slack_step {k L : ℝ} (hl : 0 ≤ L/k) (hk : L/k ≤ 1/10000) (r j : ℕ) :
    2*(r:ℝ)⁻¹^10 + 8*(L/k)^2 * slack r j ≤ slack r (j+1) := by
  have hx : 8*(L/k)^2 ≤ 1/10000000 := by
    have h := pow_le_pow_left₀ hl hk 2
    linarith
  have hy : 8*(L/k)^2 ≤ Real.exp (-10) := by
    have h3 : Real.exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]
    have h10 : Real.exp 10 ≤ 3^10 := by
      simpa only [Real.exp_nat_mul, Nat.cast_ofNat, mul_one] using
        (show Real.exp ((10:ℕ)* (1:ℝ)) ≤ 3^10 by
          rw [Real.exp_nat_mul]
          exact pow_le_pow_left₀ (Real.exp_pos _).le h3 10)
    rw [Real.exp_neg]
    exact hx.trans ((le_inv_comm₀ (by norm_num) (Real.exp_pos _)).mpr
      (h10.trans (by norm_num)))
  unfold slack
  rw [Nat.cast_add, Nat.cast_one, mul_add (-10:ℝ), mul_one, Real.exp_add]
  have h := mul_le_mul_of_nonneg_right hy (Real.exp_pos ((-10:ℝ)*j)).le
  have h' := mul_le_mul_of_nonneg_right hx (show 0 ≤ (r:ℝ)⁻¹^10 by positivity)
  linarith only [h,h',show 0 ≤ (r:ℝ)⁻¹^10 by positivity]

private lemma slack_end {r j : ℕ} (hr : 0 < r) (hj : Real.log r ≤ j) :
    slack r j ≤ 4 * (r:ℝ)⁻¹^10 := by
  have h : Real.exp ((-10:ℝ)*j) ≤ (r:ℝ)⁻¹^10 := by
    calc
      _ ≤ Real.exp ((-10:ℝ) * Real.log r) := Real.exp_le_exp.mpr (by linarith only [hj])
      _ = _ := by
        rw [neg_mul, Real.exp_neg, inv_pow,
          show (10:ℝ) = (↑(10:ℕ):ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log (by positivity)]
  unfold slack
  linarith only [h]

variable {r : ℕ} {k L : ℝ} {T W S : Matrix D D ℝ} {a : Matrix J D ℝ}
  {F : ℕ → Matrix D D ℝ}

private theorem iterate (H : Tower (r:ℝ) k T W a F)
    (hq : Full q) (ch : Channel Y D) (hr : 2 ≤ r)
    (hm : Fintype.card Y ≤ 2 ^ r) (hd : Fintype.card D ≤ r+1)
    (hk : 0 < k) (hl : 0 < L) (hL : L/k ≤ 1/10000)
    (hs : hs S = 1) (hi : T*S = 1) (hw : 1 ≤ W*W)
    (htr : trace ((F 1)⁻¹) ≤ L*k)
    (hv : ∀ i j, ∑ x, q x * v x i * v x j = if i = j then 1 else 0)
    (hb : ∀ j x, a j ⬝ᵥ v x = 0 ∨ a j ⬝ᵥ v x = 1) (j : ℕ) :
    ∃ (Z : Type) (_ : Fintype Z) (P : View q Z),
      P.info ≤ (j:ℝ) * (4 + 4*k) * Real.log ((r:ℝ)+2) ∧
      ∀ u, P.error v u ≤ slack r j * (u ⬝ᵥ (F (j+1) *ᵥ u)) := by
  induction j with
  | zero =>
    refine ⟨Unit,inferInstance,View.trivial hq.law,?_,fun u => ?_⟩
    · simp [View.info_trivial hq]
    · apply ((View.trivial hq.law).estimate v u (fun _ => 0)).trans
      simp only [View.trivial, Fintype.sum_unique, sub_zero, one_mul, ortho_sq hv]
      have h : 1 ≤ F 1 := (hw.trans_eq H.initial.symm).trans (H.mono (Nat.zero_le _))
      have hu := qf_mono h u
      rw [one_mulVec] at hu
      exact hu.trans (le_mul_of_one_le_left (qf_nonneg (H.pos 1).posSemidef.nonneg u)
        (by simp [slack]))
  | succ j ih =>
    obtain ⟨Z,hZ,P,hp,he⟩ := ih
    obtain ⟨Q,hiQ,heQ⟩ := H.advance P hq ch hr hm hd hk hl hs hi v hv hb (j+1)
      (Nat.succ_pos j) (slack_pos r j) he
    refine ⟨Z × Y,inferInstance,Q,hiQ.trans ?_,fun u => (heQ u).trans ?_⟩
    · have hlog : 0 ≤ Real.log ((r:ℝ)+2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) r])
      have hh : 4 * trace ((F 1)⁻¹) / L ≤ 4*k := by
        rw [div_le_iff₀ hl]
        linarith only [htr]
      apply (add_le_add hp (mul_le_mul_of_nonneg_right (add_le_add le_rfl hh) hlog)).trans_eq
      push_cast
      ring
    · exact mul_le_mul_of_nonneg_right (slack_step (div_pos hl hk).le hL r j)
        (qf_nonneg (H.pos _).posSemidef.nonneg _)

theorem Tower.observation (H : Tower (r:ℝ) k T W a F)
    (hq : Full q) (ch : Channel Y D) (hr : 2 ≤ r)
    (hm : Fintype.card Y ≤ 2 ^ r) (hd : Fintype.card D ≤ r+1)
    (hk : 0 < k) (hl : 0 < L) (hL : L/k ≤ 1/10000)
    (hs : hs S = 1) (hi : T*S = 1) (hw : 1 ≤ W*W)
    (htr : trace ((F 1)⁻¹) ≤ L*k)
    (hv : ∀ i j, ∑ x, q x * v x i * v x j = if i = j then 1 else 0)
    (s : D → ℝ) (hsgn : ∀ y, (s ⬝ᵥ v y)^2 = 1)
    (hb : ∀ j y, a j ⬝ᵥ signed s v y = 0 ∨ a j ⬝ᵥ signed s v y = 1)
    (j : ℕ) (hj : Real.log r ≤ j) :
    ∃ (Z : Type) (_ : Fintype Z) (P : View q Z) (pred : Z → D → ℝ),
      P.info ≤ 2 + (j:ℝ) * (4 + 4*k) * Real.log ((r:ℝ)+2) ∧
      let C := Post.covariance P.wt P.row v pred
      C.PosSemidef ∧ C *ᵥ s = 0 ∧ C ≤ (4 * (r:ℝ)⁻¹^10) • F (j+1) := by
  obtain ⟨Z,hZ,P,hp,he⟩ := iterate H hq ch hr hm hd hk hl hL hs hi hw htr
    (signed_ortho s hsgn hv) hb j
  obtain ⟨Q,pred,hiQ,hpos,hzero,heq⟩ := P.reveal hq s v hsgn
  refine ⟨Z × Bool, inferInstance, Q, pred, ?_,hpos,hzero,?_⟩
  · exact hiQ.trans ((add_le_add hp le_rfl).trans_eq (add_comm _ _))
  · refine le_qf hpos ((H.pos _).posSemidef.smul (by positivity)) fun u => ?_
    rw [heq, smul_mulVec,dotProduct_smul,smul_eq_mul]
    exact (he u).trans (mul_le_mul_of_nonneg_right (slack_end (by omega : 0 < r) hj)
      (qf_nonneg (H.pos _).posSemidef.nonneg _))

end
end SZC.Trace
