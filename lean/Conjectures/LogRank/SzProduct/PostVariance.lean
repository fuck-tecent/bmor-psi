import Conjectures.LogRank.SzProduct.PostGaussian
import Conjectures.LogRank.SzProduct.TraceBasic
import Conjectures.LogRank.SzProduct.TraceLeast

/- The commutator estimate in Song and Zhang, Lemma 3.6(b). -/
namespace SZC.Post
open Matrix Finset
noncomputable section
variable {Y : Type} [Fintype Y]

lemma commute_scalar {a b x y t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : a*a*t - t*(b*b) = y*b - a*x) :
    (a*t - t*b)^2 ≤ x^2 + y^2 := by
  rcases (add_nonneg ha hb).eq_or_lt with h|h
  · have ea : a = 0 := by linarith
    have eb : b = 0 := by linarith
    simp only [ea,eb,zero_mul,mul_zero,sub_zero]
    norm_num
    positivity
  have hm : (a+b) * (a*t-t*b) = y*b - a*x := by linarith only [he]
  apply le_of_mul_le_mul_left _ (pow_pos h 2)
  rw [← mul_pow,hm]
  nlinarith only [sq_nonneg (a*y+b*x), mul_nonneg (mul_nonneg ha hb) (sq_nonneg x),
    mul_nonneg (mul_nonneg ha hb) (sq_nonneg y)]

theorem commute_cost (R F E : Matrix Y Y ℝ) (hr : R.PosSemidef)
    (he : R * R * F - F * (R * R) = Eᵀ * R - R * E) :
    Trace.hs (R*F - F*R) ≤ 2 * Trace.hs E := by
  classical
  let U := hr.isHermitian.eigenvectorUnitary
  let g := Unitary.conjStarAlgAut ℝ (Matrix Y Y ℝ) (star U)
  let a := hr.isHermitian.eigenvalues
  have hg : g R = diagonal a := hr.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  have ht (A : Matrix Y Y ℝ) : (g A)ᵀ = g Aᵀ := by
    simpa only [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
      using (map_star g A).symm
  have hi (A : Matrix Y Y ℝ) : Trace.hs (g A) = Trace.hs A := by
    rw [Trace.hs, ht, ← map_mul, Trace.hs]
    dsimp only [g]
    rw [Unitary.conjStarAlgAut_apply, trace_mul_cycle,
      (star U).property.1, Matrix.one_mul]
  have h := congrArg g he
  simp only [map_sub,map_mul,hg,← ht] at h
  have hsum : Trace.hs (g (R*F - F*R)) ≤ Trace.hs (g E) + Trace.hs ((g E)ᵀ) := by
    rw [Trace.hs_sum,Trace.hs_sum,Trace.hs_sum,← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    have eq := congrArg (fun A : Matrix Y Y ℝ => A i j) h
    simp only [Matrix.sub_apply, diagonal_mul_diagonal, Matrix.diagonal_mul, Matrix.mul_diagonal,
      transpose_apply] at eq
    simp only [map_sub,map_mul,hg,Matrix.sub_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,
      transpose_apply]
    exact commute_scalar (hr.eigenvalues_nonneg i) (hr.eigenvalues_nonneg j) eq
  rwa [Trace.hs_transpose,hi,hi,← two_mul] at hsum

end
end SZC.Post

/- A singular matrix version of the finite Gram factorization used in
Song and Zhang, Lemma 3.6(b). The bound is proved separately for every column. -/
namespace SZC.Post
open Matrix Finset
noncomputable section
variable {Y : Type} [Fintype Y]

lemma solve_column {K : Matrix Y Y ℝ} (hK : Kᵀ = K) (f : Y → ℝ) (b : ℝ)
    (he : ∀ v, (v ⬝ᵥ f)^2 ≤ b * (v ⬝ᵥ (K *ᵥ v))) :
    ∃ w, K *ᵥ w = f := by
  let F : Matrix Y Unit ℝ := Matrix.of fun x _ => f x
  obtain ⟨C,hC⟩ := Trace.solve_normal K F
  let w := C.col ()
  let v := f - K *ᵥ w
  have hz : K *ᵥ v = 0 := by
    rw [hK] at hC
    funext x
    exact congrArg (fun M : Matrix Y Unit ℝ => M x ()) hC
  have hh := he v
  rw [hz, dotProduct_zero, mul_zero] at hh
  have hf : v ⬝ᵥ f = 0 := by nlinarith
  have hm : v ⬝ᵥ (K *ᵥ w) = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hK, hz, zero_dotProduct]
  have hzero : v ⬝ᵥ v = 0 := by
    calc
      _ = v ⬝ᵥ (f - K *ᵥ w) := rfl
      _ = 0 := by rw [dotProduct_sub,hf,hm,sub_zero]
  exact ⟨w,(sub_eq_zero.mp (dotProduct_self_eq_zero.mp hzero)).symm⟩

lemma solve_cost {K R : Matrix Y Y ℝ} (hr : Rᵀ = R) (hk : R * R = K)
    (H : Matrix Y Y ℝ) (b : Y → ℝ) (hb : ∀ i, 0 ≤ b i)
    (he : ∀ i v, (v ⬝ᵥ H.col i)^2 ≤ b i * (v ⬝ᵥ (K *ᵥ v))) :
    ∃ E : Matrix Y Y ℝ, R * E = H ∧ Trace.hs E ≤ ∑ i, b i := by
  have ht : Kᵀ = K := by rw [← hk, transpose_mul, hr]
  choose w hw using fun i => solve_column ht (H.col i) (b i) (he i)
  let E := Matrix.of fun x i => (R *ᵥ w i) x
  refine ⟨E,?_,?_⟩
  · ext x i
    have h : R *ᵥ (R *ᵥ w i) = H.col i := by rw [mulVec_mulVec,hk,hw]
    exact congrFun h x
  rw [Trace.hs_sum,sum_comm]
  refine sum_le_sum fun i _ => ?_
  have h := he i (w i)
  rw [hw] at h
  have hg := Trace.gram_value R (w i)
  rw [hr,hk,hw] at hg
  change (∑ x, (R *ᵥ w i) x ^ 2) ≤ _
  rw [← hg]
  nlinarith only [h,hb i]

end
end SZC.Post

/- A finite shifted quadratic feature takes the place of the tensor isometry
in Song and Zhang, Lemma 3.6(b). -/
namespace SZC.Post
open Matrix Finset
open scoped MatrixOrder
noncomputable section
variable {Y D : Type} [Fintype D]

def feat (μ : Y → ℝ) (w : Y → D → ℝ) (L : ℝ) : Matrix Y (D × D) ℝ :=
  Matrix.of fun x i => coeff μ w L x * (w x i.1 * w x i.2)

lemma quad_order {A : Matrix Y Y ℝ} (h : 0 ≤ A) :
    Tree.epow A 2 ≤ (2 : ℝ) • Tree.expent A := by
  have bound : (1/(Nat.factorial 2:ℝ)) • Tree.epow A 2 ≤ Tree.expent A := by
    refine le_trans ?_ (cutoff_le h 3)
    exact single_le_sum (f := fun j => (1/(j.factorial:ℝ)) • Tree.epow A j)
      (fun j _ => ((Tree.epow_nonneg h j).posSemidef.smul
        (show 0 ≤ 1 / (j.factorial:ℝ) by positivity)).nonneg)
      (mem_range.mpr (by decide))
  have hh := Tree.scale_le (show 0 ≤ (2:ℝ) by norm_num) bound
  rw [smul_smul,show (2:ℝ) * (1/(Nat.factorial 2:ℝ)) = 1 by norm_num [Nat.factorial],
    one_smul] at hh
  exact hh

variable [Fintype Y]

lemma quad_feats (μ : Y → ℝ) (w : Y → D → ℝ) {L : ℝ} (hL : 0 < L) (a : D → ℝ) :
    let C := feat μ (fun x => w x - a) L
    C * Cᵀ ≤ (2*L^2) • gram μ w L := by
  classical
  let u := fun x => w x - a
  let T := innerGram u L
  let A := diagonal (coeff μ u L)
  let C := feat μ u L
  have he : C * Cᵀ = L^2 • (A * Tree.epow T 2 * A) := by
    ext x y
    dsimp only [A,C,T]
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp only [feat,Matrix.of_apply,transpose_apply,Tree.epow,innerGram,
      smul_eq_mul,Fintype.sum_prod_type]
    rw [div_pow]
    field_simp
    simp only [dotProduct,sq,Finset.sum_mul,Finset.mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have hp := Matrix.le_iff.mp (quad_order (innerGram_nonneg u hL))
  have hd : A * Tree.epow T 2 * A ≤ (2:ℝ) • (A * Tree.expent T * A) := by
    rw [Matrix.le_iff]
    simpa only [A,T,conjTranspose_eq_transpose_of_trivial,diagonal_transpose,Matrix.mul_sub,
      Matrix.sub_mul,Matrix.mul_smul,smul_mul_assoc] using hp.conjTranspose_mul_mul_same A
  change C * Cᵀ ≤ _
  rw [he,gram_center μ w L a,mul_comm 2,← smul_smul]
  exact Tree.scale_le (sq_nonneg _) hd

lemma quad_lin {C : Matrix Y (D × D) ℝ} {K : Matrix Y Y ℝ} {L : ℝ}
    (h : C * Cᵀ ≤ (2*L^2) • K) (B : Matrix D D ℝ) (v : Y → ℝ) :
    (v ⬝ᵥ (C *ᵥ (fun i => B i.1 i.2))) ^ 2 ≤
      2*L^2 * Trace.hs B * (v ⬝ᵥ (K *ᵥ v)) := by
  have hs := (Matrix.le_iff.mp h).dotProduct_mulVec_nonneg v
  simp only [star_trivial,sub_mulVec,dotProduct_sub,smul_mulVec,dotProduct_smul,
    smul_eq_mul,sub_nonneg] at hs
  have ht := Trace.gram_value Cᵀ v
  rw [transpose_transpose] at ht
  rw [ht] at hs
  rw [dotProduct_mulVec, ← mulVec_transpose]
  have hc := sum_mul_sq_le_sq_mul_sq univ (Cᵀ *ᵥ v) (fun i : D × D => B i.1 i.2)
  rw [show (∑ i : D × D, B i.1 i.2 ^ 2) = Trace.hs B by
    rw [Fintype.sum_prod_type,Trace.hs_sum]] at hc
  refine hc.trans ((mul_le_mul_of_nonneg_right hs (Trace.hs_nonneg B)).trans_eq ?_)
  ring

end
end SZC.Post

namespace SZC.Post
open Matrix Finset
noncomputable section
variable {Y D : Type} [Fintype D]

def residual (K : Matrix Y Y ℝ) (w : Y → D → ℝ) (B : Y → Matrix D D ℝ) :=
  Matrix.of fun x y => K x y * ((w x - w y) ⬝ᵥ (B y *ᵥ (w x - w y)))

lemma residual_column (μ : Y → ℝ) (w : Y → D → ℝ) (L : ℝ)
    (B : Y → Matrix D D ℝ) (y : Y) :
    (residual (gram μ w L) w B).col y = Real.sqrt (μ y) •
      (feat μ (fun x => w x - w y) L *ᵥ (fun i => B y i.1 i.2)) := by
  funext x
  simp only [residual,col_apply,gram,Matrix.of_apply,feat,coeff,Pi.smul_apply,smul_eq_mul,
    Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Finset.mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

variable [Fintype Y]

lemma residual_cost (μ : Y → ℝ) (hμ : ∀ y, 0 ≤ μ y) (w : Y → D → ℝ) {L : ℝ} (hL : 0 < L)
    (B : Y → Matrix D D ℝ) {R : Matrix Y Y ℝ} (hr : Rᵀ = R) (hk : R * R = gram μ w L) :
    ∃ E : Matrix Y Y ℝ, R * E = residual (gram μ w L) w B ∧
      Trace.hs E ≤ (2*L^2) * ∑ y, μ y * Trace.hs (B y) := by
  rw [Finset.mul_sum]
  refine solve_cost hr hk _ _ (fun i => mul_nonneg (by positivity)
    (mul_nonneg (hμ _) (Trace.hs_nonneg _))) ?_
  intro i v
  rw [residual_column,dotProduct_smul,smul_eq_mul,mul_pow,Real.sq_sqrt (hμ i)]
  exact (mul_le_mul_of_nonneg_left (quad_lin (quad_feats μ w hL (w i)) (B i) v)
    (hμ i)).trans_eq (by ring)

end
end SZC.Post

namespace SZC.Post
open Matrix Finset
noncomputable section
variable {Y D J : Type} [Fintype D] [Fintype J]

def correction (w : Y → D → ℝ) (c : J → ℝ) (g : J → D → ℝ) (m : D → ℝ)
    (y : Y) : Matrix D D ℝ :=
  ∑ j, (c j * (g j ⬝ᵥ m - g j ⬝ᵥ w y)) • vecMulVec (g j) (g j)

lemma correction_form (w : Y → D → ℝ) (c : J → ℝ) (g : J → D → ℝ) (m : D → ℝ)
    (x y : Y) :
    (w x - w y) ⬝ᵥ (correction w c g m y *ᵥ (w x - w y)) =
      ∑ j, c j * (g j ⬝ᵥ m - g j ⬝ᵥ w y) * (g j ⬝ᵥ w x - g j ⬝ᵥ w y)^2 := by
  have hv (v u : D → ℝ) : v ⬝ᵥ (vecMulVec u u *ᵥ v) = (u ⬝ᵥ v)^2 := by
    rw [dotProduct_mulVec, vecMul_vecMulVec, smul_dotProduct, smul_eq_mul,
      dotProduct_comm v u, sq]
  simp only [correction, sum_mulVec, smul_mulVec, dotProduct_sum, dotProduct_smul,
    hv, smul_eq_mul,dotProduct_sub]

lemma bit_switch (w : Y → D → ℝ) (c : J → ℝ) (g : J → D → ℝ) (m : D → ℝ)
    (hb : ∀ j x, g j ⬝ᵥ w x = 0 ∨ g j ⬝ᵥ w x = 1)
    (x y : Y) :
    let b := ∑ j, c j • g j
    let B := correction w c g m
    b ⬝ᵥ w y + (w x - w y) ⬝ᵥ (B y *ᵥ (w x - w y)) =
      b ⬝ᵥ w x + (w y - w x) ⬝ᵥ (B x *ᵥ (w y - w x)) := by
  simp only [sum_dotProduct, smul_dotProduct, smul_eq_mul, correction_form, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rcases hb j x with hx|hx <;> rcases hb j y with hy|hy <;> rw [hx,hy] <;> ring

variable [Fintype Y]

lemma single_cost (μ : Y → ℝ) (hμ : Law μ) (w : Y → D → ℝ) {L : ℝ} (hL : 0 < L)
    {R : Matrix Y Y ℝ} (hR : R.PosSemidef) (hK : R * R = gram μ w L)
    (c : J → ℝ) (g : J → D → ℝ) (m : D → ℝ)
    (hb : ∀ j x, g j ⬝ᵥ w x = 0 ∨ g j ⬝ᵥ w x = 1) :
    let b := ∑ j, c j • g j
    ∑ z, μ z * ∑ x, posterior μ R z x * (b ⬝ᵥ w x - b ⬝ᵥ w z)^2 ≤
      4*L^2*∑ x, μ x * Trace.hs (correction w c g m x) := by
  classical
  intro b
  let B := correction w c g m
  let K := gram μ w L
  let F := diagonal (fun x => b ⬝ᵥ w x)
  have ht : Rᵀ = R := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hR.isHermitian.eq
  have hsy (x y : Y) : K y x = K x y := by
    have eq : Kᵀ = K := by change (gram μ w L)ᵀ = gram μ w L; rw [← hK,transpose_mul,ht]
    exact congrArg (· x y) eq
  have hy (y : Y) : ∑ z, R z y ^ 2 = μ y := by
    rw [col_mass ht,hK,gram_diag hμ.1]
  obtain ⟨E,he,hcost⟩ := residual_cost μ hμ.1 w hL B ht hK
  have hcomm : R * R * F - F * (R * R) = Eᵀ * R - R * E := by
    rw [← show (R * E)ᵀ = Eᵀ * R by rw [transpose_mul,ht],he,hK]
    change K * F - F * K = (residual K w B)ᵀ - residual K w B
    ext x y
    simp only [F,Matrix.sub_apply,Matrix.mul_diagonal,Matrix.diagonal_mul,transpose_apply,
      residual,Matrix.of_apply,hsy x y]
    have hu := bit_switch w c g m hb x y
    change b ⬝ᵥ w y + (w x - w y) ⬝ᵥ (B y *ᵥ (w x - w y)) =
      b ⬝ᵥ w x + (w y - w x) ⬝ᵥ (B x *ᵥ (w y - w x)) at hu
    linear_combination K x y * hu
  calc
    _ = Trace.hs (R*F-F*R) := by
      rw [Trace.hs_sum]
      conv_rhs => rw [sum_comm]
      apply sum_congr rfl
      intro z _
      rw [Finset.mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [← mul_assoc,posterior_mass μ R hy]
      dsimp only [F]
      rw [Matrix.sub_apply, Matrix.mul_diagonal,Matrix.diagonal_mul]
      ring
    _ ≤ 2 * Trace.hs E := commute_cost R F E hR hcomm
    _ ≤ _ := (mul_le_mul_of_nonneg_left hcost (by norm_num : (0:ℝ) ≤ 2)).trans_eq
      (by unfold B; ring)

/-- One observation for simultaneous conditioning, with the stronger information
bound and zero-mass points allowed. -/
theorem one_step (r : ℕ) (hr : 2 ≤ r) (hm : Fintype.card Y ≤ 2^r)
    (hd : Fintype.card D ≤ r+1) (μ : Y → ℝ) (hμ : Law μ) (w : Y → D → ℝ)
    (L : ℝ) (hl : 0 < L) :
    ∃ φ : Y → Y → ℝ, (∀ z, Law (φ z)) ∧ (∀ x, ∑ z, μ z * φ z x = μ x) ∧
      (∑ z, μ z * KL (φ z) μ) ≤
        (4 + 4 * (∑ x, μ x * (w x ⬝ᵥ w x)) / L) * Real.log ((r:ℝ)+2) ∧
      ∀ {T : Type} [Fintype T] (c : T → ℝ) (g : T → D → ℝ) (m : D → ℝ),
        (∀ j x, g j ⬝ᵥ w x = 0 ∨ g j ⬝ᵥ w x = 1) →
        let b := ∑ j, c j • g j
        ∑ z, μ z * ∑ x, φ z x * (b ⬝ᵥ w x - b ⬝ᵥ w z)^2 ≤
          4*L^2*∑ x, μ x * Trace.hs
            (∑ j, (c j * (g j ⬝ᵥ m - g j ⬝ᵥ w x)) • vecMulVec (g j) (g j)) := by
  obtain ⟨R,hR,hK,hp,hx,hi⟩ := gaussian_channel r hr hm hd μ hμ w L hl
  refine ⟨posterior μ R,hp,hx,hi,?_⟩
  intro T _ c g m hb
  exact single_cost μ hμ w hl hR hK c g m hb

end
end SZC.Post
