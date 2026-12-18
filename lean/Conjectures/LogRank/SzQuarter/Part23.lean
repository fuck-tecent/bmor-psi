import Conjectures.LogRank.SzQuarter.Part22

-- Adapted from Sarim Sarfraz et al., log-rank, b237825, Apache-2.0. Combined and modified.

-- LogRank.ScaleTransfer.Sampling
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {H G I : Type} [Fintype H] [Fintype G] [Fintype I] {Y : Gauge G}
  {M t s : ℕ} {R : ℝ}

def UniformSample (μ : Law I) (x : I → H → ℝ) (Y : Gauge G)
    (t : ℕ) (R δ : ℝ) (a : Fin s → I) : Prop :=
  ∀ (F : Directions G t) (Z : H × G → ℝ), vnorm Z ≤ R →
    (∑ l, score Y F Z (x (a l))) / (s:ℝ) ≤ μ.E (fun i => score Y F Z (x i)) + 4*δ

theorem sample_scores (μ : Law I) (x : I → H → ℝ) (g : I → ℝ)
    (hM : 100 ≤ (M:ℝ)) (hr : R ≤ M)
    (hH : logCard H ≤ M) (hG : logCard G ≤ M)
    (hI : logCard I ≤ M) (hY : logCard Y.J ≤ M)
    (ht : (t:ℝ) ≤ M) (hs : (M:ℝ)^2048 ≤ s)
    (hB : ∀ j, Bound (Y.B j) R) (hx : ∀ i, vnorm (x i) ≤ 1)
    (hg : ∀ i, |g i| ≤ R) :
    ∃ a : Fin s → I, (∀ l, 0 < μ (a l)) ∧
      μ.E g - 1/M ≤ (∑ l, g (a l))/(s:ℝ) ∧ UniformSample μ x Y t R (1/M) a := by
  have hp : 0 < (M:ℝ) := by linarith
  have hu : 1 ≤ (M:ℝ) := by linarith
  have hb : ∀ j, Bound (Y.B j) M := fun j => (hB j).mono hr
  let v := fun d : ScoreData H G t R => ((M:ℝ)^2)⁻¹ • d.vec
  let A := fun i : ScoreIndex Y I t (M^50) =>
    ((M:ℝ)^4)⁻¹ • scoreOp Y (1/(M:ℝ)^32) x i
  let f := fun (d : ScoreData H G t R) i => score Y d.F d.Z (x i)
  have h₆₄ := le_self_pow₀ hu (by decide : 64 ≠ 0)
  have hv : ∀ d, vnorm (v d) ≤ 1 := by
    intro d
    rw [show v d = _ from rfl,vnorm_scale,abs_of_pos (by positivity),
      inv_mul_le_iff₀ (by positivity),mul_one]
    exact d.vec_norm hM ht hr
  have ha : ∀ i, Small (A i) := fun i =>
    (scoreOp_bound (score_params hM).toStepFit hb ht hx i).contract (by positivity)
  have hf : ∀ d i, |f d i| ≤ (M:ℝ)^64 := fun d i =>
    (score_bound Y d.F (hx i) (d.bound.trans hr)).trans (pow_le_pow_right₀ hu (by decide))
  have hc : ∀ d d', (∀ i, |quad (A i) (v d) - quad (A i) (v d')| ≤ 1/(M:ℝ)^24) →
      ∀ i, f d i ≤ f d' i + 1/M :=
    fun _ _ hi => score_close (score_params hM) hb ht hr hx (fun j => quad_unscale hp (hi j))
  have hε := one_div_le_one_div_of_le (by positivity : 0 < (M:ℝ)^24)
    (pow_le_pow_right₀ hu (by decide : 24 ≤ 64))
  obtain ⟨a,ha',he,hf'⟩ := finite_sample μ v A f g (hM.trans h₆₄)
    (one_div_le_one_div_of_le hp h₆₄) hε
    (score_space_size hM hH hG ht) (score_index_size hM hI hY ht)
    (s := s) (by rw [← pow_mul]; exact hs) hv ha hf
    (fun i => (hg i).trans (hr.trans h₆₄)) hc
  exact ⟨a,ha',he,fun F Z hz => hf' ⟨F,Z,hz⟩⟩

end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleTransfer.Violation
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {H G J : Type} [Fintype H] [Fintype G] [Fintype J]
  {W : J → Type} [∀ j, Fintype (W j)]
  {N : Gauge (∀ j, W j)} {C : Matrix (∀ j, W j) (H × G) ℝ}
  {s : ℕ} {p : Fin s → H → ℝ} {b : Fin s → G → ℝ}
  {R α : ℝ}

lemma dot_re (x : H → ℂ) (y : H → ℝ) :
    reVec x ⬝ᵥ y = (x ⬝ᵥ lift y).re := by
  simp [reVec,dotProduct,lift,Complex.re_sum]

lemma dot_im (x : H → ℂ) (y : H → ℝ) :
    imVec x ⬝ᵥ y = (x ⬝ᵥ lift y).im := by
  simp [imVec,dotProduct,lift,Complex.im_sum]

def Dominated (N : Gauge (∀ j, W j)) (C : Matrix (∀ j, W j) (H × G) ℝ)
    (Z : H × G → ℝ) : Prop :=
  ∀ x y r, Pass N C r x y → |response x y Z| ≤ r

lemma response_pull (C : Matrix (∀ j, W j) (H × G) ℝ)
    (x : H → ℝ) (y : G → ℝ) (v : (∀ j, W j) → ℝ) :
    response x y (Cᵀ *ᵥ v) = v ⬝ᵥ (C *ᵥ prodVec x y) := by
  rw [response,dotProduct_comm,← mv_dot]

lemma response_sum (C : Matrix (∀ j, W j) (H × G) ℝ)
    (p : Fin s → H → ℝ) (b : Fin s → G → ℝ) (v : (∀ j, W j) → ℝ) :
    ∑ l, response (p l) (b l) (Cᵀ *ᵥ v) = v ⬝ᵥ ∑ l, C *ᵥ prodVec (p l) (b l) := by
  simp only [response_pull,dotProduct_sum]

lemma Violates.functional (hR : 0 ≤ R) (hC : Bound C R)
    (h : Violates N C α p b) :
    ∃ Z, vnorm Z ≤ R ∧ Dominated N C Z ∧
      (s:ℝ)*(50*α) < |∑ l, response (p l) (b l) Z| := by
  unfold Violates Tests at h
  push Not at h
  obtain ⟨w,hw,he⟩ := h
  have hh := he.trans_le (Complex.norm_le_abs_re_add_abs_im _)
  have hs (v : (∀ j, W j) → ℝ) (hv : vnorm v ≤ cnorm (product w)) :
      vnorm (Cᵀ *ᵥ v) ≤ R :=
    (bound_tr hC hR v).trans (mul_le_of_le_one_right hR (hv.trans hw.1))
  by_cases hr : (s:ℝ)*(50*α) <
      |(product w ⬝ᵥ lift (∑ l, C *ᵥ prodVec (p l) (b l))).re|
  · refine ⟨_,hs _ (reVec_norm _),?_,?_⟩
    · intro x y r hp
      rw [response_pull,dot_re]
      exact (Complex.abs_re_le_norm _).trans (hp w hw)
    rwa [response_sum,dot_re]
  refine ⟨_,hs _ (imVec_norm _),?_,?_⟩
  · intro x y r hp
    rw [response_pull,dot_im]
    exact (Complex.abs_im_le_norm _).trans (hp w hw)
  rw [response_sum,dot_im]
  linarith only [hr,hh]

end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleTransfer.Update
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {H G I J : Type} [Fintype H] [Fintype G] [Fintype I] [Fintype J]
  {W : J → Type} [∀ j, Fintype (W j)]
  {N : Gauge (∀ j, W j)} {Y : Gauge G} {C : Matrix (∀ j, W j) (H × G) ℝ}
  {s t : ℕ} {p : Fin s → H → ℝ} {b u : Fin s → G → ℝ}
  {Z : H × G → ℝ} {F : Directions G t} {a : Fin s → I}
  {x : I → H → ℝ} {μ : Law I} {R α d η δ : ℝ}

lemma response_sub (x : H → ℝ) (y z : G → ℝ) (Z : H × G → ℝ) :
    response x (y-z) Z = response x y Z - response x z Z := by
  simp only [response,slice_dot,sub_dotProduct]

lemma response_rows {x : H → ℝ} (hx : vnorm x ≤ 1) (y : G → ℝ) (Z : H × G → ℝ) :
    response x y Z ^ 2 ≤ ∑ i, (y ⬝ᵥ (fun j => Z (i,j)))^2 := by
  let v := fun i => y ⬝ᵥ (fun j => Z (i,j))
  have he : response x y Z = x ⬝ᵥ v := by
    simp only [response,prodVec,dotProduct,Fintype.sum_prod_type,v,mul_sum,mul_assoc]
  rw [he]
  have h := (dot_bound x v).trans (mul_le_of_le_one_left (vnorm_nn _) hx)
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) h 2).trans_eq ((vnorm_sq v).trans (dot_sq v))

lemma LowError.responses (h : LowError b u η) (hp : ∀ l, vnorm (p l) ≤ 1)
    (Z : H × G → ℝ) :
    ∑ l, response (p l) (b l - u l) Z ^ 2 ≤ (s:ℝ)*(2*η)*vnorm Z^2 := by
  refine (sum_le_sum (s := univ) (fun l _ => response_rows (hp l) (b l - u l) Z)).trans ?_
  rw [sum_comm]
  refine (sum_le_sum (s := univ) (fun i _ => h.full (fun j => Z (i,j)))).trans_eq ?_
  simp only [← mul_sum,vnorm_sq,dotProduct,Fintype.sum_prod_type]

def rejects (N : Gauge (∀ j, W j)) (C : Matrix (∀ j, W j) (H × G) ℝ)
    (α : ℝ) (Y : Gauge G) (F : Directions G t) (x : H → ℝ) : Prop :=
  ∃ b, ¬Pass N C (2*α) x (direction Y F b)

lemma score_average (h : Dominated N C Z) (hz : vnorm Z ≤ R)
    (hx : ∀ i, vnorm (x i) ≤ 1)
    (hh : μ.prob (fun i => rejects N C α Y F (x i))*R^2 ≤ α^2) :
    μ.E (fun i => score Y F Z (x i)) ≤ 5*α^2 := by
  let P := fun i => rejects N C α Y F (x i)
  calc
    _ ≤ μ.E (fun i => 4*α^2 + R^2 * (if P i then 1 else 0)) := by
      refine μ.E_mono fun i _ => ?_
      split
      · rw [mul_one]
        exact ((le_abs_self _).trans (score_bound Y F (hx i) hz)).trans
          (le_add_of_nonneg_left (by positivity))
      next hi =>
        rw [mul_zero,add_zero]
        refine score_le fun l => ?_
        have hp := h (x i) (direction Y F l) (2*α) (by_contra fun he => hi ⟨l,he⟩)
        rw [← sq_abs]
        exact (pow_le_pow_left₀ (abs_nonneg _) hp 2).trans_eq (by ring)
    _ ≤ _ := by
      rw [Law.E_add,Law.E_const,Law.E_mul_left,← Law.prob_E]
      unfold P
      linarith only [hh]

lemma response_total (hp : ∀ l, vnorm (p l) ≤ 1)
    {c : Fin s → Signs t} (he : LowError b (used Y F c) η)
    (hh : ∑ l, score Y F Z (p l) ≤ (s:ℝ)*(9*α^2))
    (hz : 2*η*vnorm Z^2 ≤ α^2) :
    (∑ l, response (p l) (b l) Z)^2 ≤ (s:ℝ)^2*(20*α^2) := by
  have ht : ∑ l, response (p l) (b l) Z ^ 2 ≤ ∑ l,
      (2*score Y F Z (p l) + 2*response (p l) (b l-used Y F c l) Z ^ 2) := by
    refine sum_le_sum fun l _ => ?_
    rw [response_sub]
    have h' : response (p l) (used Y F c l) Z ^ 2 ≤ score Y F Z (p l) :=
      le_score Y F Z (p l) (c l)
    nlinarith only [h',sq_nonneg (response (p l) (b l) Z - 2*response (p l) (used Y F c l) Z)]
  rw [sum_add_distrib,← mul_sum,← mul_sum] at ht
  have hu : ∑ l, response (p l) (b l) Z ^ 2 ≤ (s:ℝ)*(20*α^2) := by
    linarith only [ht,hh,he.responses hp Z,
      mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg (α := ℝ) s)]
  refine (vnorm_sum_sq _).trans ?_
  rw [sq (s:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left hu (by positivity)

theorem update_mass (hR : 0 < R) (hC : Bound C R)
    (hx : ∀ i, vnorm (x i) ≤ 1) (hs : 0 < (s:ℝ))
    (hd : 0 < d) (hα : d ≤ α) (hη : 0 ≤ η)
    (hr : 2*η*R^2 ≤ d^2) (hδ : δ ≤ d^2)
    {c : Fin s → Signs t} (hel : LowError b (used Y F c) η)
    (hu : UniformSample μ x Y t R δ a)
    (hv : Violates N C α (fun l => x (a l)) b) :
    d^2/R^2 < μ.prob (fun i => rejects N C α Y F (x i)) := by
  obtain ⟨Z,hz,hh,hhi⟩ := hv.functional hR.le hC
  have hA := pow_le_pow_left₀ hd.le hα 2
  by_contra! h
  have hb := (le_div_iff₀ (by positivity : 0 < R^2)).mp h
  have hl := score_average hh hz hx (hb.trans hA)
  have ht : ∑ l, score Y F Z (x (a l)) ≤ (s:ℝ)*(9*α^2) := by
    rw [mul_comm,← div_le_iff₀ hs]
    linarith only [hu F Z hz,hl,hδ,hA]
  have hz' : 2*η*vnorm Z^2 ≤ α^2 := (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (vnorm_nn _) hz 2) (by positivity : 0 ≤ 2*η)).trans (hr.trans hA)
  have hi := response_total (fun l => hx (a l)) hel ht hz'
  have hα' := hd.trans_le hα
  have he := pow_lt_pow_left₀ hhi (by positivity) (by decide : 2 ≠ 0)
  rw [sq_abs] at he
  linarith only [he,hi,mul_nonneg (sq_nonneg (s:ℝ)) (sq_nonneg α)]

end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleTransfer.Centers
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {H G : Type} [Fintype H] [Fintype G] {Z : H × G → ℝ}
  {x y : H → ℝ} {R δ T : ℝ}

def attachR (x : H → ℝ) (a : ℝ) : H ⊕ Unit → ℝ := Sum.elim x (fun _ => a)

lemma attachR_dot (x y : H → ℝ) (a b : ℝ) :
    attachR x a ⬝ᵥ attachR y b = x ⬝ᵥ y + a*b := by
  simp [dotProduct,Fintype.sum_sum_type,attachR]

lemma attachR_norm (x : H → ℝ) (a : ℝ) :
    vnorm (attachR x a)^2 = vnorm x^2 + a^2 := by
  rw [vnorm_sq,vnorm_sq,attachR_dot,sq]

lemma rank_one_apply (x y z : H → ℝ) :
    vecMulVec x y *ᵥ z = (y ⬝ᵥ z) • x := by
  rw [vecMulVec_mulVec]
  funext i
  exact mul_comm _ _

lemma rank_one_small (hx : vnorm x ≤ 1) (hy : vnorm y ≤ 1) :
    Small (vecMulVec x y) := by
  apply Bound.small
  intro v
  rw [rank_one_apply,vnorm_scale,one_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) hx).trans
    ((dot_bound _ _).trans (mul_le_of_le_one_left (vnorm_nn _) hy))

def centerState (x : H → ℝ) := (1/2:ℝ) • attachR x 1

def centerOp (y : H → ℝ) : Mat (H ⊕ Unit) :=
  vecMulVec (attachR (unitReal y) 0) (attachR 0 1)

lemma centerState_norm (hx : vnorm x ≤ 1) : vnorm (centerState x) ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [centerState,vnorm_scale,mul_pow,sq_abs,attachR_norm]
  linarith only [pow_le_pow_left₀ (vnorm_nn _) hx 2]

lemma centerOp_small (y : H → ℝ) : Small (centerOp y) := by
  refine rank_one_small (le_of_sq_le_sq ?_ zero_le_one) (le_of_sq_le_sq ?_ zero_le_one)
  · rw [attachR_norm,zero_pow (by decide),add_zero]
    exact pow_le_pow_left₀ (vnorm_nn _) (unitReal_norm _) _
  rw [attachR_norm,vnorm_zero]
  norm_num

lemma centerOp_quad (x y : H → ℝ) :
    quad (centerOp y) (centerState x) = (x ⬝ᵥ unitReal y)/4 := by
  rw [centerState,quad_scale,centerOp,quad,rank_one_apply,dotProduct_smul,
    smul_eq_mul,attachR_dot,attachR_dot,zero_dotProduct]
  ring

lemma unitReal_eq (y : H → ℝ) : vnorm y • unitReal y = y := by
  by_cases h : vnorm y = 0
  · rw [vnorm_eq_zero.mp h,vnorm_zero,zero_smul]
  rw [unitReal,smul_inv_smul₀ h]

lemma center_close (h : |quad (centerOp y) (centerState x) -
    quad (centerOp y) (centerState (0 : H → ℝ))| ≤ δ) :
    |x ⬝ᵥ y| ≤ 4*δ*vnorm y := by
  rw [centerOp_quad,centerOp_quad,zero_dotProduct,zero_div,sub_zero,abs_div,
    abs_of_pos (by norm_num : (0:ℝ)<4),div_le_iff₀ (by norm_num)] at h
  conv_lhs => rw [← unitReal_eq y]
  rw [dotProduct_smul,smul_eq_mul,abs_mul,abs_of_nonneg (vnorm_nn _),mul_comm]
  exact mul_le_mul_of_nonneg_right (by linarith only [h]) (vnorm_nn _)

lemma center_diff (x y u : H → ℝ)
    (h : |quad (centerOp u) (centerState x) - quad (centerOp u) (centerState y)| ≤ δ) :
    |(x-y) ⬝ᵥ u| ≤ 4*δ*vnorm u := by
  apply center_close
  rw [centerOp_quad,centerOp_quad,zero_dotProduct,zero_div,sub_zero,
    sub_dotProduct,sub_div]
  rwa [centerOp_quad,centerOp_quad] at h

def column (Z : H × G → ℝ) (j : G) : H → ℝ := fun i => Z (i,j)

lemma column_sum (Z : H × G → ℝ) :
    ∑ j, vnorm (column Z j)^2 = vnorm Z^2 := by
  simp only [vnorm_sq,dotProduct,column,Fintype.sum_prod_type]
  rw [sum_comm]

omit [Fintype G] in
lemma slice_column (x : H → ℝ) (Z : H × G → ℝ) (j : G) :
    slice x Z j = x ⬝ᵥ column Z j := rfl

lemma slices_close (hd : 0 ≤ δ)
    (h : ∀ j, |quad (centerOp (column Z j)) (centerState x) -
      quad (centerOp (column Z j)) (centerState y)| ≤ δ) :
    vnorm (slice (x-y) Z) ≤ 4*δ*vnorm Z := by
  apply le_of_sq_le_sq _ (mul_nonneg (by positivity) (vnorm_nn _))
  rw [vnorm_sq,dot_sq,mul_pow,← column_sum,mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [slice_column,← sq_abs,← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (center_diff _ _ _ (h j)) _

abbrev UnitBall (H : Type) [Fintype H] := {x : H → ℝ // vnorm x ≤ 1}

structure Centers (Z : H × G → ℝ) (δ T : ℝ) where
  points : Finset (UnitBall H)
  count : logCard points ≤ T
  cover : ∀ x, vnorm x ≤ 1 → ∃ i : points, vnorm (slice (x-i.val.val) Z) ≤ δ

theorem centers_exist (hT : 100 ≤ T)
    (hH : logCard (H ⊕ Unit) ≤ T) (hG : logCard G ≤ T)
    (hz : vnorm Z ≤ R) (h : 4*(1/T)*R ≤ δ) :
    Nonempty (Centers Z δ (T^10)) := by
  let v := fun u : UnitBall H => centerState u.val
  let A := fun j => centerOp (column Z j)
  have ht : 0 < T := by linarith
  obtain ⟨B,hB,hv⟩ := finite_packing v A hT (le_refl (1/T)) hH hG
    (fun u => centerState_norm u.property) (fun _ => centerOp_small _)
  refine ⟨B,by simpa only [logCard,Fintype.card_coe] using hB,?_⟩
  intro x hx
  obtain ⟨y,hy,he⟩ := hv ⟨x,hx⟩
  exact ⟨⟨y,hy⟩,(slices_close (by positivity : 0 ≤ 1/T) he).trans
    ((mul_le_mul_of_nonneg_left hz (by positivity)).trans h)⟩

end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleTransfer.Feasible
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {H G J : Type} [Fintype H] [Fintype G] [Fintype J]
  {W : J → Type} [∀ j, Fintype (W j)]
  {N : Gauge (∀ j, W j)} {Y : Gauge G} {C : Matrix (∀ j, W j) (H × G) ℝ}
  {x x' v : H → ℝ} {y : G → ℝ} {R α δ r s : ℝ}

abbrev Family (G : Type) := Finset (G → ℝ)

def family (l : Family G) : l → G → ℝ := Subtype.val

variable {l l' : Family G}

omit [Fintype J] [∀ j, Fintype (W j)] in
lemma apply_right (C : Matrix (∀ j, W j) (H × G) ℝ) (x : H → ℝ) (y : G → ℝ) :
    C *ᵥ prodVec x y = (C * appendVec y) *ᵥ x := by
  rw [← mulVec_mulVec,appendVec_mul]
  rfl

lemma pass_closed (N : Gauge (∀ j, W j)) (C : Matrix (∀ j, W j) (H × G) ℝ)
    (α : ℝ) (y : G → ℝ) :
    IsClosed {x | Pass N C α x y} := by
  have he : {x | Pass N C α x y} = ⋂ (w : ∀ i, W i → ℂ) (_ : N.admC (product w)),
      {x | ‖product w ⬝ᵥ lift ((C * appendVec y) *ᵥ x)‖ ≤ α} := by
    ext x
    simp only [Set.mem_ofPred_eq,Pass,Tests,Set.mem_iInter,apply_right]
  rw [he]
  refine isClosed_iInter fun w => isClosed_iInter fun _ => isClosed_le ?_ continuous_const
  unfold lift mulVec dotProduct
  fun_prop

lemma Pass.combine (h : Pass N C α x y) (h' : Pass N C α x' y)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (he : r+s = 1) :
    Pass N C α (r • x + s • x') y := by
  rw [Pass,apply_right,mulVec_add,mulVec_smul,mulVec_smul,← apply_right,
    ← apply_right,lift_add,lift_smul,lift_smul]
  refine ((Tests.scale h _).add (Tests.scale h' _)).mono ?_
  rw [Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg hr,abs_of_nonneg hs,← add_mul,he,one_mul]

lemma pass_small (hR : 0 < R) (hC : Bound C R)
    (hx : vnorm x ≤ α/R) (hy : vnorm y ≤ 1) : Pass N C α x y := by
  intro w hw
  refine (cs _ _).trans ((mul_le_of_le_one_left (cnorm_nn _) hw.1).trans ?_)
  rw [cnorm_lift]
  refine (hC _).trans ?_
  rw [vnorm_prod,mul_comm R,← le_div_iff₀ hR]
  exact (mul_le_of_le_one_right (vnorm_nn _) hy).trans hx

lemma pass_near (hR : 0 < R) (hC : Bound C R)
    (h : Pass N C α x' y) (hy : vnorm y ≤ 1) (he : vnorm (x-x') ≤ α/R) :
    Pass N C (2*α) x y := by
  have hs : Tests N (lift (C *ᵥ prodVec (x-x') y)) α := pass_small hR hC he hy
  have hh := hs.add h
  rw [apply_right C (x-x'),mulVec_sub,← apply_right,← apply_right,lift_sub,sub_add_cancel] at hh
  rw [two_mul]
  exact hh

lemma feasible_zero (N : Gauge (∀ j, W j)) (C : Matrix (∀ j, W j) (H × G) ℝ)
    (l : Family G) (hα : 0 ≤ α) : feasible N C (family l) α 0 := by
  refine ⟨by rw [vnorm_zero]; exact zero_le_one,fun i w _ => ?_⟩
  rw [apply_right,mulVec_zero,lift_zero,dotProduct_zero,norm_zero]
  exact hα

lemma feasible_compact (N : Gauge (∀ j, W j)) (C : Matrix (∀ j, W j) (H × G) ℝ)
    (l : Family G) (α : ℝ) : IsCompact {x | feasible N C (family l) α x} := by
  have he : {x | feasible N C (family l) α x} =
      {x | vnorm x ≤ 1} ∩ ⋂ i, {x | Pass N C α x (family l i)} := by
    ext
    simp only [feasible,Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_iInter]
  rw [he]
  exact (compact_vball _ zero_le_one).inter_right (isClosed_iInter fun _ => pass_closed _ _ _ _)

lemma feasible_convex (N : Gauge (∀ j, W j)) (C : Matrix (∀ j, W j) (H × G) ℝ)
    (l : Family G) (α : ℝ) : Convex ℝ {x | feasible N C (family l) α x} :=
  fun _ hx _ hy _ _ hr hs he =>
    ⟨(vnorm_mix hr hs hx.1 hy.1).trans_eq he,
      fun i => (hx.2 i).combine (hy.2 i) hr hs he⟩

lemma feasible_of_subset (hl : l ⊆ l') (hx : feasible N C (family l') α x) :
    feasible N C (family l) α x :=
  ⟨hx.1,fun i => hx.2 ⟨i,hl i.property⟩⟩

def cell (N : Gauge (∀ j, W j)) (C : Matrix (∀ j, W j) (H × G) ℝ)
    (l : Family G) (Z : H × G → ℝ) (α δ : ℝ) (v : H → ℝ) :=
  {x | feasible N C (family l) α x ∧ vnorm (slice (x-v) Z) ≤ δ}

lemma cell_compact (N : Gauge (∀ j, W j)) (C : Matrix (∀ j, W j) (H × G) ℝ)
    (l : Family G) (Z : H × G → ℝ) (α δ : ℝ) (v : H → ℝ) :
    IsCompact (cell N C l Z α δ v) := by
  refine (feasible_compact N C l α).inter_right (t := {x | vnorm (slice (x-v) Z) ≤ δ})
    (isClosed_le (continuous_vnorm.comp ?_) continuous_const)
  unfold slice
  fun_prop

lemma cell_convex (N : Gauge (∀ j, W j)) (C : Matrix (∀ j, W j) (H × G) ℝ)
    (l : Family G) (Z : H × G → ℝ) (α δ : ℝ) (v : H → ℝ) :
    Convex ℝ (cell N C l Z α δ v) := by
  intro x hx y hy a b ha hb he
  refine ⟨feasible_convex N C l α hx.1 hy.1 ha hb he,?_⟩
  have hv : slice (a • x + b • y - v) Z = a • slice (x-v) Z + b • slice (y-v) Z := by
    have hh : a • x + b • y - v = a • (x-v) + b • (y-v) := by
      rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,he,one_smul]
    rw [hh]
    funext j
    simp only [slice,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc,
      sum_add_distrib,← mul_sum]
  rw [hv]
  refine (vnorm_add _ _).trans ?_
  rw [vnorm_scale,vnorm_scale,abs_of_nonneg ha,abs_of_nonneg hb]
  exact (add_le_add (mul_le_mul_of_nonneg_left hx.2 ha) (mul_le_mul_of_nonneg_left hy.2 hb)).trans_eq
    (by rw [← add_mul,he,one_mul])

end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleTransfer.Rewards
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {H G J : Type} [Fintype H] [Fintype G] [Fintype J]
  {W : J → Type} [∀ j, Fintype (W j)]
  {N : Gauge (∀ j, W j)} {Y : Gauge G} {C : Matrix (∀ j, W j) (H × G) ℝ}
  {l : Family G} {Z : H × G → ℝ} {x x' : H → ℝ} {y : G → ℝ}
  {R α δ : ℝ} {w : ∀ j, W j → ℝ}

lemma response_continuous (Z : H × G → ℝ) :
    Continuous (fun a : (H → ℝ) × (G → ℝ) => response a.1 a.2 Z) := by
  unfold response prodVec dotProduct
  fun_prop

lemma best_exists (Y : Gauge G) (Z : H × G → ℝ) (x : H → ℝ) :
    ∃ y, Y.adm y ∧ ∀ v, Y.adm v → response x v Z ≤ response x y Z := by
  obtain ⟨y,hy,hh⟩ := (compact_adm Y).exists_isMaxOn ⟨_,zero_adm Y⟩
    (f := fun v => response x v Z)
    ((response_continuous Z).comp (continuous_const.prodMk continuous_id)).continuousOn
  exact ⟨y,hy,fun _ hv => hh hv⟩

def best (Y : Gauge G) (Z : H × G → ℝ) (x : H → ℝ) : G → ℝ :=
  (best_exists Y Z x).choose

def reward (Y : Gauge G) (Z : H × G → ℝ) (x : H → ℝ) :=
  response x (best Y Z x) Z

lemma best_adm (Y : Gauge G) (Z : H × G → ℝ) (x : H → ℝ) :
    Y.adm (best Y Z x) := (best_exists Y Z x).choose_spec.1

lemma le_reward (hy : Y.adm y) (Z : H × G → ℝ) (x : H → ℝ) :
    response x y Z ≤ reward Y Z x :=
  (best_exists Y Z x).choose_spec.2 y hy

lemma reward_nn (Y : Gauge G) (Z : H × G → ℝ) (x : H → ℝ) :
    0 ≤ reward Y Z x := by
  simpa only [response,slice_dot,zero_dotProduct] using le_reward (zero_adm Y) Z x

lemma abs_reward (hy : Y.adm y) (Z : H × G → ℝ) (x : H → ℝ) :
    |response x y Z| ≤ reward Y Z x := by
  have hn : Y.adm ((-1:ℝ) • y) := by
    rw [adm_iff,value_scale,abs_neg,abs_one,one_mul]
    exact adm_iff.mp hy
  have h := le_reward hn Z x
  rw [response,slice_dot,smul_dotProduct,smul_eq_mul,neg_one_mul,← slice_dot] at h
  exact abs_le.mpr ⟨neg_le.mpr h,le_reward hy Z x⟩

lemma reward_bound (Y : Gauge G) (hz : vnorm Z ≤ R) (hx : vnorm x ≤ 1) :
    |reward Y Z x| ≤ R := response_bound hx (best_adm Y Z x).1 hz

lemma reward_delta (Y : Gauge G) (x x' : H → ℝ) (Z : H × G → ℝ) :
    reward Y Z x - reward Y Z x' ≤ vnorm (slice (x-x') Z) := by
  let y := best Y Z x
  have hy : Y.adm y := best_adm _ _ _
  refine (sub_le_sub_left (le_reward hy Z x') (reward Y Z x)).trans ?_
  change response x y Z - response x' y Z ≤ _
  rw [response,response,slice_dot,slice_dot,← dotProduct_sub]
  have ht : slice x Z - slice x' Z = slice (x-x') Z := by
    funext j
    simp only [slice,Pi.sub_apply,sub_mul,sum_sub_distrib]
  rw [ht]
  exact (le_abs_self _).trans ((dot_bound _ _).trans (mul_le_of_le_one_left (vnorm_nn _) hy.1))

lemma reward_close (Y : Gauge G) (h : vnorm (slice (x-x') Z) ≤ δ) :
    |reward Y Z x - reward Y Z x'| ≤ δ := by
  have he : slice (x'-x) Z = (-1:ℝ) • slice (x-x') Z := by
    funext j
    simp only [slice,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,neg_one_mul,sub_mul,
      sum_sub_distrib,neg_sub]
  have hi := reward_delta Y x' x Z
  rw [he,vnorm_scale,abs_neg,abs_one,one_mul] at hi
  exact abs_le.mpr ⟨by linarith only [hi,h],(reward_delta Y x x' Z).trans h⟩

lemma top_exists (N : Gauge (∀ j, W j)) (Y : Gauge G)
    (C : Matrix (∀ j, W j) (H × G) ℝ) (l : Family G) (Z : H × G → ℝ)
    (hα : 0 ≤ α) :
    ∃ x, feasible N C (family l) α x ∧
      ∀ u, feasible N C (family l) α u → reward Y Z u ≤ reward Y Z x := by
  let D := {x | feasible N C (family l) α x}
  let E := {y | Y.adm y}
  have hc : IsCompact (D ×ˢ E) := (feasible_compact _ _ _ _).prod (compact_adm _)
  obtain ⟨⟨x,y⟩,⟨hx,hy⟩,hh⟩ := hc.exists_isMaxOn
    ⟨(0,0),feasible_zero N C l hα,zero_adm Y⟩ (response_continuous Z).continuousOn
  refine ⟨x,hx,fun u hu => ?_⟩
  exact (hh (a := (u,best Y Z u)) ⟨hu,best_adm _ _ _⟩).trans (le_reward hy Z x)

def topInput (N : Gauge (∀ j, W j)) (Y : Gauge G)
    (C : Matrix (∀ j, W j) (H × G) ℝ) (l : Family G) (Z : H × G → ℝ) (α : ℝ) :=
  if h : 0 ≤ α then (top_exists N Y C l Z h).choose else 0

def topValue (N : Gauge (∀ j, W j)) (Y : Gauge G)
    (C : Matrix (∀ j, W j) (H × G) ℝ) (l : Family G) (Z : H × G → ℝ) (α : ℝ) :=
  reward Y Z (topInput N Y C l Z α)

lemma top_feasible (N : Gauge (∀ j, W j)) (Y : Gauge G)
    (C : Matrix (∀ j, W j) (H × G) ℝ) (l : Family G) (Z : H × G → ℝ)
    (hα : 0 ≤ α) : feasible N C (family l) α (topInput N Y C l Z α) := by
  rw [topInput,dite_eq_left hα]
  exact (top_exists _ _ _ _ _ hα).choose_spec.1

lemma le_top (Y : Gauge G) (Z : H × G → ℝ)
    (hα : 0 ≤ α) (hx : feasible N C (family l) α x) :
    reward Y Z x ≤ topValue N Y C l Z α := by
  rw [topValue,topInput,dite_eq_left hα]
  exact (top_exists _ _ _ _ _ hα).choose_spec.2 x hx

lemma top_bound (N : Gauge (∀ j, W j)) (Y : Gauge G)
    (C : Matrix (∀ j, W j) (H × G) ℝ) (l : Family G)
    (hα : 0 ≤ α) (hz : vnorm Z ≤ R) : topValue N Y C l Z α ≤ R :=
  (le_abs_self _).trans (reward_bound _ hz (top_feasible N Y C l Z hα).1)

lemma top_ceiling (N : Gauge (∀ j, W j)) (Y : Gauge G)
    (C : Matrix (∀ j, W j) (H × G) ℝ) (l : Family G) (w : ∀ j, W j → ℝ)
    (hα : 0 ≤ α) : ceiling N Y C (family l) α w (topValue N Y C l (Cᵀ *ᵥ product w) α) := by
  intro x y hx hy
  rw [← response_pull]
  exact (abs_reward hy _ x).trans (le_top _ _ hα hx)

end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleTransfer.Weights
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

structure Weights (I : Type) where
  val : I → ℝ
  nn : ∀ i, 0 ≤ val i
  positive : ∃ i, 0 < val i

namespace Weights

variable {I : Type} [Fintype I] (w : Weights I)

def total := ∑ i, w.val i

lemma le_total (i : I) : w.val i ≤ w.total :=
  single_le_sum (fun j _ => w.nn j) (mem_univ i)

lemma total_pos : 0 < w.total := by
  obtain ⟨i,hi⟩ := w.positive
  exact hi.trans_le (w.le_total _)

def potential := log w.total

def law : Law I where
  mass i := w.val i / w.total
  nn i := div_nonneg (w.nn _) w.total_pos.le
  total := by rw [← sum_div]; exact div_self w.total_pos.ne'

lemma law_pos (i : I) : 0 < w.law i ↔ 0 < w.val i :=
  div_pos_iff_of_pos_right w.total_pos

lemma lower (i : I) (hi : 0 < w.val i) : log (w.val i) ≤ w.potential :=
  log_le_log hi (w.le_total _)

lemma entropy : w.potential = w.law.E (fun i => log (w.val i)) + w.law.H := by
  have he : w.law.E (fun i => log (w.law i)) =
      w.law.E (fun i => log (w.val i) - w.potential) := by
    refine w.law.E_congr fun i hi => ?_
    exact log_div ((w.law_pos _).mp hi).ne' w.total_pos.ne'
  rw [Law.E_log,Law.E_sub,Law.E_const] at he
  linarith only [he]

lemma upper {f : I → ℝ} (h : ∀ i, 0 < w.val i → log (w.val i) ≤ f i) :
    w.potential ≤ w.law.E f + logCard I := by
  obtain ⟨i,_⟩ := w.positive
  have hI : Nonempty I := ⟨i⟩
  have hh := w.law.H_le_log_card univ (fun i _ => mem_univ i)
  rw [card_univ] at hh
  rw [w.entropy]
  exact add_le_add (w.law.E_mono fun i hi => h i ((w.law_pos _).mp hi))
    (hh.trans card_log)

lemma upper_const {b : ℝ} (h : ∀ i, 0 < w.val i → log (w.val i) ≤ b) :
    w.potential ≤ b + logCard I := by
  simpa only [Law.E_const] using w.upper (f := fun _ => b) h

variable {w} {v : Weights I} {P : I → Prop}

lemma mono (h : ∀ i, v.val i ≤ w.val i) : v.potential ≤ w.potential :=
  log_le_log v.total_pos (sum_le_sum fun i _ => h i)

lemma halve (h : ∀ i, v.val i ≤ w.val i) (he : ∀ i, P i → 2*v.val i ≤ w.val i) :
    v.potential + w.law.prob P/2 ≤ w.potential := by
  have hc : ∀ i, 2*(v.val i/w.total) + (if P i then w.law i else 0) ≤ 2*w.law i := by
    intro i
    change _ + (if P i then w.val i/w.total else 0) ≤ 2*(w.val i/w.total)
    split
    next hi =>
      rw [← mul_div_assoc,← add_div,← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith only [he i hi]) w.total_pos.le
    rw [add_zero]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (h i) w.total_pos.le)
      (by norm_num)
  have hb := sum_le_sum (s := univ) (fun i _ => hc i)
  rw [sum_add_distrib,← mul_sum,← mul_sum,Law.total,← sum_div] at hb
  change 2*(v.total/w.total) + w.law.prob P ≤ 2*1 at hb
  have hl := log_le_sub_one_of_pos (div_pos v.total_pos w.total_pos)
  rw [log_div v.total_pos.ne' w.total_pos.ne'] at hl
  unfold potential
  linarith only [hb,hl]

end Weights

end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleTransfer.Lifts
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {H G J : Type} [Fintype H] [Fintype G] [Fintype J]
  {W : J → Type} [∀ j, Fintype (W j)]
  {N : Gauge (∀ j, W j)} {Y : Gauge G} {C : Matrix (∀ j, W j) (H × G) ℝ}
  {l l' : Family G} {Z : H × G → ℝ} {x v : H → ℝ} {y : G → ℝ}
  {R α δ A B T d : ℝ} {t : ℕ} {F : Directions G t}

lemma minimum_exists (hh : (cell N C l Z α δ v).Nonempty) :
    ∃ x ∈ cell N C l Z α δ v, ∀ u ∈ cell N C l Z α δ v, vnorm x^2 ≤ vnorm u^2 := by
  obtain ⟨x,hx,h⟩ := (cell_compact N C l Z α δ v).exists_isMinOn hh
    ((continuous_vnorm.pow 2).continuousOn)
  exact ⟨x,hx,fun _ hu => h hu⟩

def minimum (N : Gauge (∀ j, W j)) (C : Matrix (∀ j, W j) (H × G) ℝ)
    (l : Family G) (Z : H × G → ℝ) (α δ : ℝ) (v : H → ℝ) :=
  if h : (cell N C l Z α δ v).Nonempty then (minimum_exists h).choose else 0

lemma minimum_mem (hh : (cell N C l Z α δ v).Nonempty) :
    minimum N C l Z α δ v ∈ cell N C l Z α δ v := by
  rw [minimum,dite_eq_left hh]
  exact (minimum_exists hh).choose_spec.1

lemma minimum_le (hx : x ∈ cell N C l Z α δ v) :
    vnorm (minimum N C l Z α δ v)^2 ≤ vnorm x^2 := by
  have hh : (cell N C l Z α δ v).Nonempty := ⟨x,hx⟩
  rw [minimum,dite_eq_left hh]
  exact (minimum_exists hh).choose_spec.2 _ hx

lemma minimum_norm (N : Gauge (∀ j, W j)) (C : Matrix (∀ j, W j) (H × G) ℝ)
    (l : Family G) (Z : H × G → ℝ) (α δ : ℝ) (v : H → ℝ) :
    vnorm (minimum N C l Z α δ v) ≤ 1 := by
  by_cases h : (cell N C l Z α δ v).Nonempty
  · exact (minimum_mem h).1.1
  rw [minimum,dite_eq_right h,vnorm_zero]
  exact zero_le_one

lemma cell_subset (hl : l ⊆ l') : cell N C l' Z α δ v ⊆ cell N C l Z α δ v :=
  fun _ hx => ⟨feasible_of_subset hl hx.1,hx.2⟩

lemma minimum_progress (hx : x ∈ cell N C l Z α δ v) :
    vnorm (minimum N C l Z α δ v)^2 + vnorm (minimum N C l Z α δ v - x)^2 ≤
      vnorm x^2 := by
  let u := minimum N C l Z α δ v
  have hu : u ∈ cell N C l Z α δ v := minimum_mem ⟨x,hx⟩
  have he : ∀ z ∈ cell N C l Z α δ v, vnorm (0-u)^2 ≤ vnorm (0-z)^2 := by
    intro z hz
    rw [vnorm_sub_sq,vnorm_sub_sq 0 z,zero_dotProduct,zero_dotProduct]
    exact sub_le_sub_right (add_le_add_right (minimum_le hz) _) _
  have hi := minimizer_inner (cell_convex _ _ _ _ _ _ _) hu hx he
  rw [sub_dotProduct,zero_dotProduct,dotProduct_sub,← vnorm_sq] at hi
  change vnorm u^2 + vnorm (u-x)^2 ≤ _
  rw [vnorm_sub_sq]
  linarith only [hi]

def addList (l : Family G) (Y : Gauge G) (F : Directions G t) : Family G :=
  l ∪ univ.image (direction Y F)

lemma old_subset (l : Family G) (Y : Gauge G) (F : Directions G t) :
    l ⊆ addList l Y F := subset_union_left

lemma new_member (l : Family G) (Y : Gauge G) (F : Directions G t) (b : Signs t) :
    direction Y F b ∈ addList l Y F := mem_union_right _ (mem_image_of_mem _ (mem_univ b))

lemma minimum_rejected (hR : 0 < R) (hC : Bound C R)
    (hd : 0 < d) (hα : d ≤ α)
    (hh : (cell N C (addList l Y F) Z α δ v).Nonempty)
    (hr : rejects N C α Y F (minimum N C l Z α δ v)) :
    vnorm (minimum N C l Z α δ v)^2 + (d/R)^2 ≤
      vnorm (minimum N C (addList l Y F) Z α δ v)^2 := by
  let z := minimum N C (addList l Y F) Z α δ v
  have hz : z ∈ cell N C (addList l Y F) Z α δ v := minimum_mem hh
  refine le_trans ?_ (minimum_progress (cell_subset (old_subset _ _ _) hz))
  apply add_le_add_right
  apply pow_le_pow_left₀ (by positivity)
  obtain ⟨b,hb⟩ := hr
  by_contra! he
  exact hb (pass_near hR hC (hz.1.2 ⟨_,new_member l Y F b⟩)
    (direction_adm Y F b).1 (he.le.trans (div_le_div_of_nonneg_right hα hR.le)))

end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleTransfer.Potential
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

namespace Centers

variable {H G J : Type} [Fintype H] [Fintype G] [Fintype J]
  {W : J → Type} [∀ j, Fintype (W j)]
  {N : Gauge (∀ j, W j)} {Y : Gauge G} {C : Matrix (∀ j, W j) (H × G) ℝ}
  {l l' : Family G} {Z : H × G → ℝ} {x v : H → ℝ} {y : G → ℝ}
  {R α δ A B T d : ℝ} {t : ℕ} {F : Directions G t}
variable (c : Centers Z δ T)

def pointOf (i : c.points) : H → ℝ := i.val.val

def liftOf (N : Gauge (∀ j, W j)) (C : Matrix (∀ j, W j) (H × G) ℝ)
    (l : Family G) (α : ℝ) (i : c.points) :=
  minimum N C l Z α δ (c.pointOf i)

def energy (N : Gauge (∀ j, W j)) (Y : Gauge G) (C : Matrix (∀ j, W j) (H × G) ℝ)
    (l : Family G) (A B α : ℝ) (i : c.points) :=
  A * reward Y Z (c.pointOf i) - B * vnorm (c.liftOf N C l α i)^2

def mass (N : Gauge (∀ j, W j)) (Y : Gauge G) (C : Matrix (∀ j, W j) (H × G) ℝ)
    (l : Family G) (A B α : ℝ) (i : c.points) :=
  if (cell N C l Z α δ (c.pointOf i)).Nonempty then exp (c.energy N Y C l A B α i) else 0

lemma lift_norm (N : Gauge (∀ j, W j)) (C : Matrix (∀ j, W j) (H × G) ℝ)
    (l : Family G) (α : ℝ) (i : c.points) :
    vnorm (c.liftOf N C l α i) ≤ 1 := minimum_norm _ _ _ _ _ _ _

lemma mass_pos (i : c.points) : 0 < c.mass N Y C l A B α i ↔
    (cell N C l Z α δ (c.pointOf i)).Nonempty := by
  unfold mass
  split <;> simp_all only [exp_pos,lt_self_iff_false]

lemma log_mass {i : c.points} (hi : 0 < c.mass N Y C l A B α i) :
    log (c.mass N Y C l A B α i) = c.energy N Y C l A B α i := by
  rw [mass,ite_eq_left ((c.mass_pos i).mp hi),log_exp]

def weights (N : Gauge (∀ j, W j)) (Y : Gauge G) (C : Matrix (∀ j, W j) (H × G) ℝ)
    (l : Family G) (A B : ℝ) (hα : 0 ≤ α) : Weights c.points where
  val := c.mass N Y C l A B α
  nn i := by unfold mass; split <;> [exact (exp_pos _).le; exact le_rfl]
  positive := by
    have h := feasible_zero N C l hα
    obtain ⟨i,hi⟩ := c.cover 0 h.1
    exact ⟨i,(c.mass_pos _).mpr ⟨0,h,hi⟩⟩

lemma weights_pos {hα : 0 ≤ α} {i : c.points}
    (hi : 0 < (c.weights N Y C l A B hα).law i) :
    c.liftOf N C l α i ∈ cell N C l Z α δ (c.pointOf i) :=
  minimum_mem ((c.mass_pos i).mp (((c.weights N Y C l A B hα).law_pos _).mp hi))

lemma lower_cell (Y : Gauge G) (A : ℝ) (hB : 0 ≤ B)
    {hα : 0 ≤ α} {i : c.points}
    (hi : (cell N C l Z α δ (c.pointOf i)).Nonempty) :
    A * reward Y Z (c.pointOf i) - B ≤ (c.weights N Y C l A B hα).potential := by
  have hp : 0 < c.mass N Y C l A B α i := (c.mass_pos i).mpr hi
  refine le_trans ?_ ((c.weights N Y C l A B hα).lower i hp)
  change _ ≤ log (c.mass N Y C l A B α i)
  rw [c.log_mass hp,energy]
  exact sub_le_sub_left (mul_le_of_le_one_right hB
    ((pow_le_pow_left₀ (vnorm_nn _) (c.lift_norm N C l α i) 2).trans_eq (one_pow _))) _

lemma potential_lower (N : Gauge (∀ j, W j)) (Y : Gauge G)
    (C : Matrix (∀ j, W j) (H × G) ℝ) (l : Family G)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hα : 0 ≤ α) :
    -B ≤ (c.weights N Y C l A B hα).potential := by
  have h := feasible_zero N C l hα
  obtain ⟨i,hi⟩ := c.cover 0 h.1
  have hm := c.lower_cell (N := N) (C := C) (l := l) (hα := hα) (i := i) Y A hB ⟨0,h,hi⟩
  linarith only [hm,mul_nonneg hA (reward_nn Y Z (c.pointOf i))]

lemma potential_upper (N : Gauge (∀ j, W j)) (Y : Gauge G)
    (C : Matrix (∀ j, W j) (H × G) ℝ) (l : Family G)
    (hz : vnorm Z ≤ R) (hA : 0 ≤ A) (hB : 0 ≤ B) (hα : 0 ≤ α) :
    (c.weights N Y C l A B hα).potential ≤ A*R + T := by
  refine le_trans ((c.weights N Y C l A B hα).upper_const (b := A*R) ?_)
    (add_le_add_right c.count _)
  intro i hi
  have he := c.log_mass (N := N) (Y := Y) (C := C) (l := l)
    (A := A) (B := B) (α := α) (i := i) hi
  refine he.le.trans ?_
  exact (sub_le_self _ (mul_nonneg hB (sq_nonneg _))).trans
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans
      (reward_bound Y hz i.val.property)) hA)

lemma top_lower (N : Gauge (∀ j, W j)) (Y : Gauge G)
    (C : Matrix (∀ j, W j) (H × G) ℝ) (l : Family G)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hα : 0 ≤ α) :
    A * (topValue N Y C l Z α - δ) - B ≤ (c.weights N Y C l A B hα).potential := by
  let x := topInput N Y C l Z α
  have hx := top_feasible N Y C l Z hα
  obtain ⟨i,hi⟩ := c.cover x hx.1
  have hm := c.lower_cell (N := N) (C := C) (l := l) (hα := hα) (i := i) Y A hB ⟨x,hx,hi⟩
  have he := (abs_le.mp (reward_close Y hi)).2
  refine le_trans ?_ hm
  exact sub_le_sub_right (mul_le_mul_of_nonneg_left (by
    change reward Y Z x - δ ≤ reward Y Z i.val.val
    linarith only [he]) hA) _

lemma top_upper (N : Gauge (∀ j, W j)) (Y : Gauge G)
    (C : Matrix (∀ j, W j) (H × G) ℝ) (l : Family G)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hα : 0 ≤ α) :
    (c.weights N Y C l A B hα).potential ≤
      A * ((c.weights N Y C l A B hα).law.E
        (fun i => reward Y Z (c.liftOf N C l α i)) + δ) + T := by
  let w := c.weights N Y C l A B hα
  have he (i : c.points) (hi : 0 < w.val i) :
      log (w.val i) ≤ A * (reward Y Z (c.liftOf N C l α i) + δ) := by
    change 0 < c.mass N Y C l A B α i at hi
    have hf := ((c.weights N Y C l A B hα).law_pos i).mpr hi
    have hh := (abs_le.mp (reward_close Y (c.weights_pos hf).2)).1
    refine (c.log_mass hi).le.trans ?_
    rw [energy]
    exact (sub_le_self _ (mul_nonneg hB (sq_nonneg _))).trans
      (mul_le_mul_of_nonneg_left (by linarith only [hh]) hA)
  have hh := w.upper he
  rw [Law.E_mul_left,Law.E_add,Law.E_const] at hh
  exact hh.trans (add_le_add_right c.count _)

lemma close_reward (N : Gauge (∀ j, W j)) (Y : Gauge G)
    (C : Matrix (∀ j, W j) (H × G) ℝ) (l : Family G)
    (hA : 0 < A) (hB : 0 ≤ B) (hα : 0 ≤ α)
    (h : B+T ≤ A*δ) :
    topValue N Y C l Z α - 3*δ ≤ (c.weights N Y C l A B hα).law.E
      (fun i => reward Y Z (c.liftOf N C l α i)) := by
  apply le_of_mul_le_mul_left _ hA
  linarith only [c.top_lower N Y C l hA.le hB hα,c.top_upper N Y C l hA.le hB hα,h]

end Centers

end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleTransfer.Drop
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

namespace Centers

variable {H G J : Type} [Fintype H] [Fintype G] [Fintype J]
  {W : J → Type} [∀ j, Fintype (W j)]
  {N : Gauge (∀ j, W j)} {Y : Gauge G} {C : Matrix (∀ j, W j) (H × G) ℝ}
  {l l' : Family G} {Z : H × G → ℝ} {x v : H → ℝ} {y : G → ℝ}
  {R α δ A B T d : ℝ} {t : ℕ} {F : Directions G t}
variable (c : Centers Z δ T)

lemma mass_mono (N : Gauge (∀ j, W j)) (Y : Gauge G)
    (C : Matrix (∀ j, W j) (H × G) ℝ) (A α : ℝ)
    (hl : l ⊆ l') (hB : 0 ≤ B) (i : c.points) :
    c.mass N Y C l' A B α i ≤ c.mass N Y C l A B α i := by
  unfold mass
  by_cases hh : (cell N C l' Z α δ (c.pointOf i)).Nonempty
  · have hh' := hh.mono (cell_subset hl)
    rw [ite_eq_left hh,ite_eq_left hh',exp_le_exp,energy,energy]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left
      (minimum_le (cell_subset hl (minimum_mem hh))) hB) _
  rw [ite_eq_right hh]
  split <;> [exact (exp_pos _).le; exact le_rfl]

lemma potential_mono (N : Gauge (∀ j, W j)) (Y : Gauge G)
    (C : Matrix (∀ j, W j) (H × G) ℝ) (A : ℝ)
    (hl : l ⊆ l') (hB : 0 ≤ B) (hα : 0 ≤ α) :
    (c.weights N Y C l' A B hα).potential ≤ (c.weights N Y C l A B hα).potential :=
  Weights.mono (c.mass_mono N Y C A α hl hB)

lemma mass_drop (hR : 0 < R) (hC : Bound C R)
    (hd : 0 < d) (hα : d ≤ α) (hB : 0 ≤ B) (hb : 1 ≤ B*(d/R)^2)
    (A : ℝ) (i : c.points)
    (hr : rejects N C α Y F (c.liftOf N C l α i)) :
    2*c.mass N Y C (addList l Y F) A B α i ≤ c.mass N Y C l A B α i := by
  by_cases hh : (cell N C (addList l Y F) Z α δ (c.pointOf i)).Nonempty
  · have hh' := hh.mono (cell_subset (old_subset _ _ _))
    have hm := minimum_rejected hR hC hd hα hh hr
    have he : 1+c.energy N Y C (addList l Y F) A B α i ≤ c.energy N Y C l A B α i := by
      unfold energy liftOf
      linarith only [mul_le_mul_of_nonneg_left hm hB,hb]
    rw [mass,mass,ite_eq_left hh,ite_eq_left hh']
    have h₂ : 2 ≤ exp 1 := by linarith only [add_one_le_exp 1]
    exact (mul_le_mul_of_nonneg_right h₂ (exp_pos _).le).trans
      ((exp_add _ _).symm.le.trans (exp_le_exp.mpr he))
  rw [mass,ite_eq_right hh,mul_zero]
  exact (c.weights N Y C l A B (hd.le.trans hα)).nn i

lemma potential_drop (hR : 0 < R) (hC : Bound C R)
    (hd : 0 < d) {hα : 0 ≤ α} (ha : d ≤ α) (hB : 0 ≤ B) (hb : 1 ≤ B*(d/R)^2)
    (hr : d^2/R^2 < (c.weights N Y C l A B hα).law.prob
      (fun i => rejects N C α Y F (c.liftOf N C l α i))) :
    (c.weights N Y C (addList l Y F) A B hα).potential + d^2/R^2/2 ≤
      (c.weights N Y C l A B hα).potential :=
  (add_le_add_right (div_le_div_of_nonneg_right hr.le (by norm_num : (0:ℝ) ≤ 2)) _).trans
    (Weights.halve (w := c.weights N Y C l A B hα)
      (v := c.weights N Y C (addList l Y F) A B hα)
      (c.mass_mono N Y C A α (old_subset _ _ _) hB) (c.mass_drop hR hC hd ha hB hb A))

end Centers

end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleTransfer.Parameters
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

def levelScore (τ F : ℝ) (j : ℕ) := τ*(F/gap)^j

structure Regime (K D R e τ F d : ℝ) (S J u q n : ℕ) : Prop where
  big : (10:ℝ)^100 ≤ S
  size : 2 ≤ K
  dim : 1 ≤ D
  op : 4 ≤ R
  prob : 0 < e
  prob_le : e ≤ 1
  signal : 0 < τ
  signal_le : τ ≤ 1
  slack : gap ≤ F
  power : F^2 ≤ (2:ℝ)^u
  tol : 0 < d
  tol_le : d ≤ τ/100
  factor : (q:ℝ) ≤ S
  dim_le : D ≤ S
  op_le : R ≤ S
  log_le : log K ≤ S
  slack_le : F ≤ S
  layers : (J:ℝ) ≤ S
  last : F^J ≤ S
  signal_inv : 1/τ ≤ S
  tol_inv : 1/d ≤ S
  rate_le : rate u D (e/8) ≤ S
  precision_inv : 1/precision (rate u D (e/8)) ≤ S
  margin : ∀ j : ℕ, j ≤ J →
    100*d*F^j ≤ levelScore τ F j * precision (rate u D (e/8))
  growth : (S:ℝ)^n ≤ K^((e/8)/32)

def ParameterChoice (n : ℕ) (c C : ℝ) (L : ℕ) : Prop :=
  (∀ {K D R e ξ τ : ℝ} {q : ℕ}, 2 ≤ K → 1 ≤ D → 4 ≤ R →
    0 < e → e ≤ 1 → 0 < ξ → ξ ≤ 1 → 0 < τ → τ ≤ 1 →
    (2+D+q+1/e+1/ξ+log (2*R/τ))^L ≤ log K →
    ∃ (F d : ℝ) (S J u : ℕ), Regime K D R e τ F d S J u q n ∧
      K^(c*e) ≤ S ∧ R < levelScore τ F (J+1) ∧
      τ * (τ/R)^ξ * exp (-C*(D+1)*(1+1/ξ)/e) ≤ d) ∧
  (∀ {K D R e τ : ℝ}, 2 ≤ K → 1 ≤ D → 4 ≤ R →
    0 < e → e ≤ 1 → 0 < τ → τ ≤ 1 →
    (2+D+1/e+log (2*R/τ))^L ≤ log K →
    ∃ (d : ℝ) (S u : ℕ), Regime K D R e τ gap d S 0 u 1 n ∧
      τ * exp (-C*(D+1)/e) ≤ d)

end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleTransfer.Dimensions
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

def sampleSize (S : ℕ) := S^128
def sampleCount (S : ℕ) := (sampleSize S)^2048
def signCount (S : ℕ) := S^14
def rounds (S : ℕ) := S^128
def mesh (S : ℕ) : ℝ := 1/(S:ℝ)^6
def pricePenalty (S : ℕ) : ℝ := (S:ℝ)^6
def rewardWeight (S : ℕ) : ℝ := (S:ℝ)^100
def centerCost (S : ℕ) : ℝ := ((S:ℝ)^8)^10

abbrev Cover {H G : Type} [Fintype H] [Fintype G]
    (Z : H × G → ℝ) (τ : ℝ) (S : ℕ) :=
  Centers Z (τ/100) (centerCost S)

namespace Regime

variable {K D R e τ F d : ℝ} {S J u q n : ℕ}
variable (r : Regime K D R e τ F d S J u q n)

include r

lemma hundred : 100 ≤ (S:ℝ) :=
  (by norm_num : (100:ℝ) ≤ 10^100).trans r.big

lemma four : 4 ≤ (S:ℝ) := r.op.trans r.op_le

lemma two : 2 ≤ (S:ℝ) := by linarith only [r.four]

lemma one : 1 ≤ (S:ℝ) := by linarith only [r.four]

lemma positive : 0 < (S:ℝ) := zero_lt_one.trans_le r.one

lemma radius : 0 < R := by linarith only [r.op]

lemma slack_unit : 1 ≤ F := (by norm_num [gap] : 1 ≤ gap).trans r.slack

lemma slack_pos : 0 < F := zero_lt_one.trans_le r.slack_unit

lemma major {m : ℕ} (h : m ≠ 0) : (S:ℝ) ≤ (S:ℝ)^m := le_self_pow₀ r.one h

lemma sample_size : (S:ℝ) ≤ sampleSize S := by
  rw [sampleSize,Nat.cast_pow]
  exact r.major (by decide)

lemma samples_pos : 0 < (sampleCount S:ℝ) := by
  have hh := r.positive.trans_le r.sample_size
  rw [sampleCount,Nat.cast_pow]
  exact pow_pos hh _

lemma small_signs : (signCount S:ℝ) ≤ sampleSize S := by
  simp only [signCount,sampleSize,Nat.cast_pow]
  exact pow_le_pow_right₀ r.one (by decide)

lemma penalty_pos : 0 < pricePenalty S := pow_pos r.positive _

set_option maxRecDepth 4096 in
lemma reward_pos : 0 < rewardWeight S := by unfold rewardWeight; exact pow_pos r.positive 100

lemma mesh_pos : 0 < mesh S := one_div_pos.mpr (pow_pos r.positive _)

lemma mesh_le : mesh S ≤ 1 := (div_le_one r.penalty_pos).mpr (one_le_pow₀ r.one)

lemma signs_large : 1 < (signCount S:ℝ)*mesh S^2 := by
  have hp := r.positive
  rw [signCount,Nat.cast_pow,mesh]
  field_simp
  nlinarith only [r.four]

lemma inverse_ratio : 1 ≤ (S:ℝ)^2 * (d/R) := by
  have hi : R/d ≤ (S:ℝ)^2 := by
    rw [div_eq_mul_one_div,sq]
    exact mul_le_mul r.op_le r.tol_inv (by have := r.tol; positivity) r.positive.le
  rwa [← div_le_iff₀ (div_pos r.tol r.radius),one_div,inv_div]

lemma penalty_ratio : 1 ≤ pricePenalty S*(d/R)^2 := by
  have he := pow_le_pow_left₀ (by norm_num) r.inverse_ratio 2
  rw [one_pow,mul_pow,← pow_mul] at he
  exact he.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ r.one (by decide))
    (sq_nonneg _))

lemma mesh_error : 2*mesh S*R^2 ≤ d^2 := by
  have he := pow_le_pow_left₀ (by norm_num) r.inverse_ratio 2
  rw [one_pow,mul_pow,div_pow,← pow_mul,← mul_div_assoc,le_div_iff₀ (sq_pos_of_pos r.radius),
    one_mul] at he
  rw [mesh,mul_one_div,div_mul_eq_mul_div,div_le_iff₀ (pow_pos r.positive 6)]
  have h₂ : 2*(S:ℝ)^(2*2:ℕ) ≤ (S:ℝ)^6 := by
    rw [show (6:ℕ)=2+2*2 by decide,pow_add]
    exact mul_le_mul_of_nonneg_right (r.two.trans (r.major (by decide))) (by positivity)
  linarith only [he,mul_le_mul_of_nonneg_right h₂ (sq_nonneg d)]

lemma sample_precision : 1/(sampleSize S:ℝ) ≤ d^2 := by
  have hi := pow_le_pow_left₀ (by have := r.tol; positivity) r.tol_inv 2
  rw [div_pow,one_pow] at hi
  have hh : (S:ℝ)^2 ≤ sampleSize S := by
    rw [sampleSize,Nat.cast_pow]
    exact pow_le_pow_right₀ r.one (by decide)
  rw [div_le_iff₀ (r.positive.trans_le r.sample_size),mul_comm]
  exact (div_le_iff₀ (sq_pos_of_pos r.tol)).mp (hi.trans hh)

lemma sample_loss : 1/(sampleSize S:ℝ) ≤ τ/100 :=
  r.sample_precision.trans ((pow_le_of_le_one r.tol.le
    (r.tol_le.trans (by linarith only [r.signal_le])) (by decide : 2 ≠ 0)).trans r.tol_le)

lemma cost_covered : centerCost S ≤ sampleSize S := by
  rw [centerCost,← pow_mul,sampleSize,Nat.cast_pow]
  exact pow_le_pow_right₀ r.one (by decide)

lemma entropy_allowance : pricePenalty S + centerCost S ≤ rewardWeight S*(τ/100) := by
  have hh := Fits.self r.two
  have h₁ := Fits.small r.two (by norm_num : (0:ℝ) ≤ 100) r.hundred
  have h₂ := Fits.small r.two (by have := r.signal; positivity) r.signal_inv
  have he := (((hh.pow 6).add ((hh.pow 8).pow 10)).mul (h₁.mul h₂)).upper
    (by decide : _ ≤ 100)
  rw [pricePenalty,centerCost,rewardWeight,← div_le_iff₀ (by have := r.signal; positivity)]
  rw [div_eq_mul_inv,inv_div,div_eq_mul_one_div]
  exact he

lemma low_cost {I : Type} [Fintype I] (hi : (Fintype.card I:ℝ) ≤ K^D) :
    logCard I ≤ (S:ℝ)^4 := by
  have hk : 1 ≤ K := by linarith only [r.size]
  have hk' : 0 < K := zero_lt_one.trans_le hk
  have hd : 0 ≤ D := zero_le_one.trans r.dim
  have he : 2+(Fintype.card I:ℝ) ≤ 3*K^D := by
    linarith only [hi,one_le_rpow hk hd]
  refine (log_le_log (by positivity) he).trans ?_
  rw [log_mul (by norm_num) (by positivity),log_rpow hk']
  have hc := Fits.small r.two (log_nonneg (by norm_num : (1:ℝ) ≤ 3))
    ((log_le_self (by norm_num)).trans (by linarith only [r.four]))
  exact (hc.add ((Fits.small r.two hd r.dim_le).mul
    (Fits.small r.two (log_nonneg hk) r.log_le))).upper (by decide)

lemma cover_exists {H G : Type} [Fintype H] [Fintype G]
    (hH : (Fintype.card H:ℝ) ≤ K^D) (hG : (Fintype.card G:ℝ) ≤ K^D)
    {Z : H × G → ℝ} (hz : vnorm Z ≤ R) :
    Nonempty (Cover Z τ S) := by
  have hs := r.major (by decide : 8 ≠ 0)
  have hh : Fits (S:ℝ) (logCard H) 4 := ⟨r.two,logCard_nn _,r.low_cost hH⟩
  refine centers_exist (r.hundred.trans hs)
    ((hh.sumType (Fits.unitType r.four)).upper (by decide))
    ((r.low_cost hG).trans (pow_le_pow_right₀ r.one (by decide))) hz ?_
  have h₁ := Fits.small r.two (by norm_num : (0:ℝ) ≤ 400) (by linarith only [r.big])
  have h₂ := Fits.small r.two r.radius.le r.op_le
  have h₃ := Fits.small r.two (by have := r.signal; positivity) r.signal_inv
  have he := ((h₁.mul h₂).mul h₃).upper (by decide : _ ≤ 8)
  have hp := r.positive
  have ht := r.signal
  field_simp at he ⊢
  linarith only [he]

end Regime

end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleTransfer.Layers
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {K D R e τ F d : ℝ} {S J u q n : ℕ}
variable {H G P X : Type} [Fintype H] [Fintype G] [Fintype P] [Fintype X]
  {W : P → Type} [∀ i, Fintype (W i)]
  {N : Gauge (∀ i, W i)} {Y : Gauge G} {C : Matrix (∀ i, W i) (H × G) ℝ}
  {l l' : Family G} {Z : H × G → ℝ} {w : ∀ i, W i → ℝ}

structure Operators (N : Gauge (∀ i, W i)) (Y : Gauge G)
    (C : Matrix (∀ i, W i) (H × G) ℝ) (K D R : ℝ) (S : ℕ) : Prop where
  left : (Fintype.card H:ℝ) ≤ K^D
  right : (Fintype.card G:ℝ) ≤ K^D
  second : logCard Y.J ≤ S
  output : logCard N.J ≤ S
  op : Bound C R
  ybound : ∀ j, Bound (Y.B j) R
  nbound : ∀ j, Bound (N.B j) R

lemma Operators.witness (o : Operators N Y C K D R S) (hr : 0 ≤ R)
    (hw : N.adm (product w)) : vnorm (Cᵀ *ᵥ product w) ≤ R :=
  (bound_tr o.op hr _).trans (mul_le_of_le_one_right hr hw.1)

def selectedLevel (N : Gauge (∀ i, W i)) (Y : Gauge G)
    (C : Matrix (∀ i, W i) (H × G) ℝ) (l : Family G)
    (Z : H × G → ℝ) (τ F d : ℝ) (j : ℕ) :=
  levelScore τ F j ≤ topValue N Y C l Z (d*F^j) ∧
    (topValue N Y C l Z (d*F^(j+1)) ≤ (F/gap)*topValue N Y C l Z (d*F^j) ∨
      Hilbert N Y)

namespace Regime

variable (r : Regime K D R e τ F d S J u q n)

include r

lemma alpha_lower (j : ℕ) : d ≤ d*F^j :=
  le_mul_of_one_le_right r.tol.le (one_le_pow₀ r.slack_unit)

lemma alpha_pos (j : ℕ) : 0 < d*F^j := r.tol.trans_le (r.alpha_lower j)

lemma level_lower (j : ℕ) : τ ≤ levelScore τ F j :=
  le_mul_of_one_le_right r.signal.le (one_le_pow₀ ((one_le_div gap_pos).mpr r.slack))

lemma level_pos (j : ℕ) : 0 < levelScore τ F j := r.signal.trans_le (r.level_lower j)

lemma layer_step {h : ℕ → ℝ} (h₀ : τ ≤ h 0)
    (hh : h (J+1) ≤ R) (he : R < levelScore τ F (J+1)) :
    ∃ j : Fin (J+1), levelScore τ F j ≤ h j ∧ h (j.val+1) ≤ (F/gap) * h j := by
  by_contra! hc
  have hi (j : ℕ) (hj : j ≤ J+1) : levelScore τ F j ≤ h j := by
    induction j with
    | zero => simpa [levelScore] using h₀
    | succ j ih =>
      have hx := ih (by omega)
      have hu := hc ⟨j,hj⟩ hx
      have hb := mul_le_mul_of_nonneg_left hx (div_pos r.slack_pos gap_pos).le
      rw [levelScore,pow_succ',mul_left_comm]
      exact hb.trans hu.le
  exact he.not_ge ((hi (J+1) le_rfl).trans hh)

lemma select_level (hz : vnorm Z ≤ R)
    (he : R < levelScore τ F (J+1) ∨ Hilbert N Y)
    (h₀ : τ ≤ topValue N Y C l Z d) :
    ∃ j : Fin (J+1), selectedLevel N Y C l Z τ F d j := by
  rcases he with h|h
  · let v := fun j : ℕ => topValue N Y C l Z (d*F^j)
    have hv : τ ≤ v 0 := by simpa [v] using h₀
    have hr : v (J+1) ≤ R := top_bound _ _ _ _ (r.alpha_pos _).le hz
    obtain ⟨j,hj,hk⟩ := r.layer_step hv hr h
    exact ⟨j,hj,Or.inl hk⟩
  refine ⟨0,?_,Or.inr h⟩
  simpa [levelScore] using h₀

lemma selection_ready {x : H → ℝ} {y : G → ℝ} (o : Operators N Y C K D R S)
    (he : R < levelScore τ F (J+1) ∨ Hilbert N Y)
    (hx : feasible N C (family l) d x) (hy : Y.adm y)
    (hw : N.adm (product w)) (hh : τ ≤ |product w ⬝ᵥ (C *ᵥ prodVec x y)|) :
    ∃ j : Fin (J+1), selectedLevel N Y C l (Cᵀ *ᵥ product w) τ F d j := by
  apply r.select_level (o.witness r.radius.le hw) he
  rw [← response_pull] at hh
  exact hh.trans ((abs_reward hy _ _).trans (le_top _ _ r.tol.le hx))

end Regime

end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleTransfer.Aggregate
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {K D R e τ F d : ℝ} {S J u q n : ℕ}
variable {H G P X : Type} [Fintype H] [Fintype G] [Fintype P] [Fintype X]
  {W : P → Type} [∀ i, Fintype (W i)]
  {N : Gauge (∀ i, W i)} {Y : Gauge G} {C : Matrix (∀ i, W i) (H × G) ℝ}
  {l l' : Family G} {Z : H × G → ℝ} {w : ∀ i, W i → ℝ}

namespace Regime

variable (r : Regime K D R e τ F d S J u q n)

def atLevel (N : Gauge (∀ i, W i)) (Y : Gauge G)
    (C : Matrix (∀ i, W i) (H × G) ℝ) (l : Family G)
    (c : Cover Z τ S) (j : ℕ) :=
  (c.weights N Y C l (rewardWeight S) (pricePenalty S) (r.alpha_pos j).le).potential +
    pricePenalty S

def aggregate (N : Gauge (∀ i, W i)) (Y : Gauge G)
    (C : Matrix (∀ i, W i) (H × G) ℝ) (l : Family G)
    (c : Cover Z τ S) :=
  ∑ j : Fin (J+1), r.atLevel N Y C l c j

set_option maxRecDepth 4096 in
lemma aggregate_nn (N : Gauge (∀ i, W i)) (Y : Gauge G)
    (C : Matrix (∀ i, W i) (H × G) ℝ) (l : Family G)
    (c : Cover Z τ S) : 0 ≤ r.aggregate N Y C l c := by
  refine sum_nonneg fun j _ => ?_
  exact neg_le_iff_add_nonneg.mp (c.potential_lower N Y C l r.reward_pos.le
    r.penalty_pos.le (r.alpha_pos j).le)

set_option maxRecDepth 4096 in
lemma aggregate_upper (N : Gauge (∀ i, W i)) (Y : Gauge G)
    (C : Matrix (∀ i, W i) (H × G) ℝ) (l : Family G)
    (c : Cover Z τ S) (hz : vnorm Z ≤ R) :
    r.aggregate N Y C l c ≤ (S:ℝ)^110 := by
  let L := rewardWeight S*R + centerCost S + pricePenalty S
  have hh : r.aggregate N Y C l c ≤ ∑ _ : Fin (J+1), L :=
    sum_le_sum fun j _ => add_le_add_left
      (c.potential_upper N Y C l hz r.reward_pos.le r.penalty_pos.le (r.alpha_pos j).le) _
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at hh
  have hJ := Fits.small r.two (Nat.cast_nonneg (α := ℝ) J) r.layers
  have hR := Fits.small r.two r.radius.le r.op_le
  have hs := Fits.self r.two
  have hL := ((((hs.pow 100).mul hR).add ((hs.pow 8).pow 10)).add (hs.pow 6))
  exact hh.trans (((hJ.add (Fits.one r.two)).mul hL).upper (by decide))

lemma atLevel_mono (N : Gauge (∀ i, W i)) (Y : Gauge G)
    (C : Matrix (∀ i, W i) (H × G) ℝ)
    (c : Cover Z τ S) (hl : l ⊆ l') (j : ℕ) :
    r.atLevel N Y C l' c j ≤ r.atLevel N Y C l c j :=
  (add_le_add_left (c.potential_mono N Y C _ hl r.penalty_pos.le (r.alpha_pos j).le) _)

lemma aggregate_drop (c : Cover Z τ S) (hl : l ⊆ l') (j : Fin (J+1))
    (h : r.atLevel N Y C l' c j + mesh S ≤ r.atLevel N Y C l c j) :
    r.aggregate N Y C l' c + mesh S ≤ r.aggregate N Y C l c := by
  have hh := sum_le_sum (s := univ.erase j) fun i _ => r.atLevel_mono N Y C c hl i
  unfold aggregate
  rw [← sum_erase_add _ _ (mem_univ j),← sum_erase_add _ (fun i : Fin (J+1) =>
    r.atLevel N Y C l c i) (mem_univ j),add_assoc]
  exact add_le_add hh h

set_option maxRecDepth 4096 in
lemma enough_rounds (r : Regime K D R e τ F d S J u q n) :
    (S:ℝ)^110 < (rounds S:ℝ)*mesh S := by
  rw [rounds,Nat.cast_pow,mesh,mul_one_div,lt_div_iff₀ (pow_pos r.positive _),← pow_add]
  exact pow_lt_pow_right₀ (show (1:ℝ) < S by linarith only [r.two]) (by decide : 110+6 < 128)

lemma enough_drop (r : Regime K D R e τ F d S J u q n) : mesh S ≤ d^2/R^2/2 := by
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<2),le_div_iff₀ (sq_pos_of_pos r.radius),
    mul_comm (mesh S)]
  exact r.mesh_error

end Regime

end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleTransfer.Pick
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {K D R e τ F d : ℝ} {S J u q n : ℕ}
variable {H G P X : Type} [Fintype H] [Fintype G] [Fintype P] [Fintype X]
  {W : P → Type} [∀ i, Fintype (W i)]
  {N : Gauge (∀ i, W i)} {Y : Gauge G} {C : Matrix (∀ i, W i) (H × G) ℝ}
  {l l' : Family G} {Z : H × G → ℝ} {w : ∀ i, W i → ℝ}

namespace Regime

variable (r : Regime K D R e τ F d S J u q n)

def improves (N : Gauge (∀ i, W i)) (Y : Gauge G)
    (C : Matrix (∀ i, W i) (H × G) ℝ) (l : Family G)
    (c : Cover Z τ S) (j : Fin (J+1)) (p : Fin (sampleCount S) → H → ℝ) :=
  ∀ (b : Fin (sampleCount S) → G → ℝ) (D' : Directions G (signCount S))
    (a : Fin (sampleCount S) → Signs (signCount S)),
    LowError b (used Y D' a) (mesh S) → Violates N C (d*F^j.val) p b →
      r.aggregate N Y C (addList l Y D') c + mesh S ≤ r.aggregate N Y C l c

include r in
lemma sample_log {I : Type} [Fintype I] (hi : (Fintype.card I:ℝ) ≤ K^D) :
    logCard I ≤ (sampleSize S:ℝ) := by
  rw [sampleSize,Nat.cast_pow]
  exact (r.low_cost hi).trans (pow_le_pow_right₀ r.one (by decide))

set_option maxRecDepth 4096 in
theorem pick (o : Operators N Y C K D R S)
    (hw : N.adm (product w)) (c : Cover (Cᵀ *ᵥ product w) τ S)
    {j : Fin (J+1)} (hj : selectedLevel N Y C l (Cᵀ *ᵥ product w) τ F d j) :
    ∃ (p : Fin (sampleCount S) → H → ℝ) (y : Fin (sampleCount S) → G → ℝ),
      Candidate N Y C (family l) F (d*F^j.val) (levelScore τ F j) p y ∧
        r.improves N Y C l c j p := by
  let z := Cᵀ *ᵥ product w
  let α := d*F^j.val
  let h := topValue N Y C l z α
  have hα := (r.alpha_pos j).le
  let v := c.liftOf N C l α
  let μ := (c.weights N Y C l (rewardWeight S) (pricePenalty S) hα).law
  have hz := o.witness r.radius.le hw
  have hv : ∀ i, vnorm (v i) ≤ 1 := c.lift_norm N C l α
  have hg : ∀ i, |reward Y z (v i)| ≤ R := fun i => reward_bound _ hz (hv i)
  have hs : (sampleSize S:ℝ)^2048 ≤ sampleCount S := by
    rw [sampleCount,Nat.cast_pow]
  obtain ⟨a,ha,havg,hunif⟩ := sample_scores μ v (fun i => reward Y z (v i))
    (r.hundred.trans r.sample_size) (r.op_le.trans r.sample_size)
    (r.sample_log o.left) (r.sample_log o.right) (c.count.trans r.cost_covered)
    (o.second.trans r.sample_size) r.small_signs hs o.ybound hv hg
  let p := fun k => v (a k)
  let y := fun k => best Y z (p k)
  refine ⟨p,y,⟨fun k => (c.weights_pos (ha k)).1,fun _ => best_adm _ _ _,
    w,h,hw,hj.1,?_,top_ceiling _ _ _ _ _ hα,?_⟩,?_⟩
  · have hb : h - 3*(τ/100) ≤ μ.E (fun i => reward Y z (v i)) :=
      c.close_reward N Y C l r.reward_pos r.penalty_pos.le hα r.entropy_allowance
    have hl : τ ≤ h := (r.level_lower j).trans hj.1
    simp only [← response_pull]
    change 2*h/3 ≤ (∑ k, reward Y z (v (a k))) / (sampleCount S:ℝ)
    linarith only [hb,hl,havg,r.sample_loss,r.signal]
  · rcases hj.2 with hnext|hlin
    · left
      rw [mul_assoc,← pow_succ]
      intro x u hx hu
      exact (top_ceiling N Y C l w (r.alpha_pos (j.val+1)).le x u hx hu).trans hnext
    exact Or.inr hlin
  intro b D' choices he ht
  have hmass := update_mass r.radius o.op hv r.samples_pos r.tol (r.alpha_lower j)
    r.mesh_pos.le r.mesh_error r.sample_precision he hunif ht
  have hh := c.potential_drop r.radius o.op r.tol (hα := hα) (r.alpha_lower j)
    r.penalty_pos.le r.penalty_ratio hmass
  apply r.aggregate_drop c (old_subset l Y D') j
  rw [atLevel,atLevel,add_right_comm]
  exact add_le_add_left ((add_le_add_right r.enough_drop _).trans hh) _

end Regime

end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleTransfer.FamilyCost
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

def selectionPower : ℕ := 100000000

def listCost (S k : ℕ) : ℝ := 4 + (k:ℝ)*(S:ℝ)^20

def stackLimit (S : ℕ) : ℝ := (S:ℝ)^300000

def stackBudget (S : ℕ) : ℕ := S^400000

variable {K D R e τ F d : ℝ} {S J u q n : ℕ}
variable {H G P X : Type} [Fintype H] [Fintype G] [Fintype P] [Fintype X]
  {W : P → Type} [∀ i, Fintype (W i)]
  {N : Gauge (∀ i, W i)} {Y : Gauge G} {C : Matrix (∀ i, W i) (H × G) ℝ}
  {l l' : Family G} {Z : H × G → ℝ} {w : ∀ i, W i → ℝ}
variable {k : ℕ}

lemma logCard_addList (l : Family G) (Y : Gauge G) {t : ℕ} (A : Directions G t) :
    logCard (addList l Y A) ≤ logCard l + logCard (Signs t) := by
  refine le_trans ?_ (logCard_sum l (Signs t))
  unfold logCard
  refine log_le_log (by positivity) (add_le_add_right (Nat.cast_le.mpr ?_) _)
  rw [Fintype.card_sum,Fintype.card_coe,Fintype.card_coe]
  exact (card_union_le _ _).trans (Nat.add_le_add_left
    (card_image_le.trans_eq (card_univ (α := Signs t))) _)

lemma family_adm (hl : ∀ i, Y.adm (family l i)) {t : ℕ} (A : Directions G t) :
    ∀ i, Y.adm (family (addList l Y A) i) := by
  rintro ⟨x,hx⟩
  rcases mem_union.mp hx with hi|hi
  · exact hl ⟨_,hi⟩
  obtain ⟨b,_,rfl⟩ := mem_image.mp hi
  exact direction_adm _ _ _

namespace Regime

variable (r : Regime K D R e τ F d S J u q n)

include r

lemma signs_cost :
    logCard (Signs (signCount S)) ≤ (S:ℝ)^20 := by
  have hs : Fits (S:ℝ) (signCount S) 14 :=
    ⟨r.two,by positivity,by rw [signCount,Nat.cast_pow]⟩
  exact (hs.finFun (Fits.boolean r.four) r.four).upper (by decide)

lemma next_count (hl : logCard l ≤ listCost S k)
    (Y : Gauge G) (A : Directions G (signCount S)) :
    logCard (addList l Y A) ≤ listCost S (k+1) := by
  refine (logCard_addList _ _ _).trans ?_
  have hh := add_le_add hl r.signs_cost
  unfold listCost at *
  rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]
  exact hh

omit [Fintype G] in
lemma list_small (hk : k ≤ rounds S) (hl : logCard l ≤ listCost S k) :
    Fits (S:ℝ) (logCard l) 150 := by
  have hh : Fits (S:ℝ) k 128 :=
    ⟨r.two,by positivity,by exact_mod_cast hk⟩
  have h₄ := Fits.small r.two (by norm_num : (0:ℝ) ≤ 4) r.four
  exact ((h₄.add (hh.mul ((Fits.self r.two).pow 20))).lower (logCard_nn _) hl).mono
    (by decide)

lemma samples_fit : Fits (S:ℝ) (sampleCount S) 262144 :=
  ⟨r.two,by positivity,by
    rw [sampleCount,sampleSize,Nat.cast_pow,Nat.cast_pow,← pow_mul]⟩

lemma stack_big : (S:ℝ) ≤ stackBudget S := by
  rw [stackBudget,Nat.cast_pow]
  exact r.major (by decide)

lemma stack_size : stackLimit S ≤ stackBudget S := by
  rw [stackLimit,stackBudget,Nat.cast_pow]
  exact pow_le_pow_right₀ r.one (by decide)

lemma stack_lower : R ≤ stackLimit S := r.op_le.trans (r.major (by decide))

lemma input_cost {α : ℝ} (ha : 0 < α) (hh : 1/α ≤ S) :
    (sampleCount S:ℝ)*R/α ≤ stackLimit S := by
  rw [div_eq_mul_one_div]
  have h₁ := Fits.small r.two r.radius.le r.op_le
  have h₂ := Fits.small r.two (by positivity) hh
  exact ((r.samples_fit.mul h₁).mul h₂).upper (by decide)

omit [Fintype G] in
lemma swapped_count (hk : k ≤ rounds S) (hl : logCard l ≤ listCost S k) :
    logCard (Fin (sampleCount S) → Option l) ≤ (stackBudget S:ℝ) := by
  rw [stackBudget,Nat.cast_pow]
  exact (r.samples_fit.finFun (r.list_small hk hl).optType r.four).upper (by decide)

end Regime

end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleBundle.Pad
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

namespace Bundle

variable {H : Type} [Fintype H] {s : ℕ}

abbrev Space (s : ℕ) (H : Type) := (Fin s × H) ⊕ Unit

def interval (s : ℕ) := (√(s:ℝ))⁻¹

lemma interval_pos (hs : 0 < (s:ℝ)) : 0 < interval s :=
  inv_pos.mpr (sqrt_pos.mpr hs)

lemma interval_sq (s : ℕ) : interval s * interval s = (s:ℝ)⁻¹ := by
  rw [interval,← mul_inv,mul_self_sqrt (by positivity)]

lemma interval_norm (hs : 0 < (s:ℝ)) : (∑ _l : Fin s, interval s ^ 2) = 1 := by
  rw [sq,interval_sq,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_inv_cancel₀ hs.ne']

def part (x : Space s H → ℝ) (l : Fin s) (i : H) := x (.inl (l,i))

def idx (H : Type) (l : Fin s) : H ↪ Space s H where
  toFun i := .inl (l,i)
  inj' := by intro i k h; simpa using h

def project (H : Type) (l : Fin s) := ScaleTransfer.read (idx H l)

lemma project_mul (x : Space s H → ℝ) (l : Fin s) :
    project H l *ᵥ x = part x l := read_apply _ _

lemma project_bound (H : Type) [Fintype H] (l : Fin s) :
    Small (project H l) := read_small _

lemma space_sq (x : Space s H → ℝ) :
    vnorm x ^ 2 = (∑ l, vnorm (part x l) ^ 2) + x (.inr ()) ^ 2 := by
  simp only [vnorm_sq,dotProduct,Fintype.sum_sum_type,Fintype.sum_prod_type,
    Fintype.sum_unique,part]
  rw [sq]

lemma parts_le {x : Space s H → ℝ} (hx : vnorm x ≤ 1) :
    (∑ l, vnorm (part x l)^2) ≤ 1 := by
  have hh := pow_le_one₀ (vnorm_nn _) hx (n := 2)
  rw [space_sq] at hh
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans hh

def pad (p : Fin s → H → ℝ) : Space s H → ℝ :=
  Sum.elim (fun z => interval s * p z.1 z.2) (fun _ =>
    √(1 - ∑ l, vnorm (interval s • p l)^2))

lemma part_pad (p : Fin s → H → ℝ) (l : Fin s) :
    part (pad p) l = interval s • p l := rfl

lemma pad_unit (hs : 0 < (s:ℝ)) {p : Fin s → H → ℝ} (hp : ∀ l, vnorm (p l) ≤ 1) :
    vnorm (pad p) = 1 := by
  have hr := interval_pos hs
  have hn : 0 ≤ 1 - ∑ l, vnorm (interval s • p l)^2 := by
    rw [sub_nonneg]
    refine le_trans ?_ (interval_norm hs).le
    refine sum_le_sum fun l _ => pow_le_pow_left₀ (vnorm_nn _) ?_ _
    rw [vnorm_scale,abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le (hp l)
  apply (sq_eq_sq₀ (vnorm_nn _) zero_le_one).mp
  rw [space_sq,one_pow]
  simp only [part_pad]
  exact (congrArg ((∑ l, vnorm (interval s • p l)^2) + ·) (sq_sqrt hn)).trans
    (add_sub_cancel _ _)

lemma card_space (s : ℕ) {K D : ℝ} (hk : 2 ≤ K) (hd : 1 ≤ D)
    (hs : (s:ℝ) ≤ K) (hh : (Fintype.card H:ℝ) ≤ K^D) :
    (Fintype.card (Space s H):ℝ) ≤ K^(10*(D+1)) := by
  have h₁ : 1 ≤ K := by linarith
  have hp : 0 < K := by linarith
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_unit]
  push_cast
  have hu : (s:ℝ)*Fintype.card H ≤ K^(1+D) := by
    rw [rpow_add hp,rpow_one]
    exact mul_le_mul hs hh (by positivity) hp.le
  have ht : 1 ≤ K^(1+D) := one_le_rpow h₁ (by linarith)
  refine (add_le_add hu ht).trans ?_
  rw [← two_mul]
  refine (mul_le_mul_of_nonneg_right hk (by positivity)).trans ?_
  rw [show K*K^(1+D) = K^(1+(1+D)) by rw [rpow_add hp (1:ℝ) (1+D),rpow_one]]
  exact rpow_le_rpow_of_exponent_le h₁ (by linarith)

end Bundle
end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleBundle.Gauge
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

namespace Bundle

variable {H : Type} [Fintype H] {s : ℕ} {Y : Gauge H} {R : ℝ}

abbrev Range (Y : Gauge H) (b : Fin s → Option Y.J) := Σ l, output Y (b l)

def direct (Y : Gauge H) (b : Fin s → Option Y.J) :
    Matrix (Range Y b) (Space s H) ℝ :=
  Matrix.of fun z i => (observe Y (b z.1) * project H z.1) z.2 i

def gauge (s : ℕ) (Y : Gauge H) : Gauge (Space s H) where
  J := Fin s → Option Y.J
  E b := Range Y b
  B b := direct Y b

lemma direct_mul (b : Fin s → Option Y.J) (x : Space s H → ℝ)
    (l : Fin s) (i : output Y (b l)) :
    (direct Y b *ᵥ x) ⟨l,i⟩ = (observe Y (b l) *ᵥ part x l) i := by
  change ((observe Y (b l) * project H l) *ᵥ x) i = _
  rw [← mulVec_mulVec,project_mul]

lemma direct_sq (b : Fin s → Option Y.J) (x : Space s H → ℝ) :
    vnorm (direct Y b *ᵥ x) ^ 2 = ∑ l, vnorm (observe Y (b l) *ᵥ part x l) ^ 2 := by
  simp only [vnorm_sq,dotProduct,Fintype.sum_sigma,direct_mul]

lemma gauge_bound (s : ℕ) (hr : 1 ≤ R) (hy : ∀ j, Bound (Y.B j) R) :
    ∀ b, Bound ((gauge s Y).B b) R := by
  intro (b : Fin s → Option Y.J) x
  have hp := zero_le_one.trans hr
  apply le_of_sq_le_sq _ (mul_nonneg hp (vnorm_nn _))
  change vnorm (direct Y b *ᵥ x)^2 ≤ _
  rw [direct_sq,mul_pow,space_sq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg R))
  rw [Finset.mul_sum]
  refine sum_le_sum fun l _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (vnorm_nn _) (observed_bound hr hy (b l) _) _

lemma gauge_parts {x : Space s H → ℝ} (hx : (gauge s Y).adm x) :
    (∑ l, gaugeValue Y (part x l)^2) ≤ 1 := by
  choose b hb using fun l => value_eq Y (part x l)
  have h : vnorm (direct Y b *ᵥ x) ≤ 1 := hx.2 b
  have hh := pow_le_one₀ (vnorm_nn _) h (n := 2)
  rw [direct_sq] at hh
  simpa only [hb] using hh

lemma gauge_pad (hs : 0 < (s:ℝ)) {p : Fin s → H → ℝ} (hp : ∀ l, Y.adm (p l)) :
    (gauge s Y).adm (pad p) := by
  refine ⟨(pad_unit hs (fun l => (hp l).1)).le,?_⟩
  intro (b : Fin s → Option Y.J)
  apply le_of_sq_le_sq _ zero_le_one
  change vnorm (direct Y b *ᵥ pad p)^2 ≤ _
  rw [direct_sq,one_pow]
  refine le_trans ?_ (interval_norm hs).le
  refine sum_le_sum fun l _ => pow_le_pow_left₀ (vnorm_nn _) ?_ _
  rw [part_pad,mulVec_smul,vnorm_scale,abs_of_pos (interval_pos hs)]
  exact mul_le_of_le_one_right (interval_pos hs).le
    ((observed_value _ _ _).trans (adm_iff.mp (hp l)))

end Bundle
end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleBundle.Map
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

namespace Bundle

variable {H G U : Type} [Fintype H] [Fintype G] [Fintype U] {s : ℕ}
  {C : Matrix U (H × G) ℝ} {R Q : ℝ}

def collect (s : ℕ) (C : Matrix U (H × G) ℝ) (Q : ℝ) :
    Matrix U (Space s H × Space s G) ℝ :=
  Q⁻¹ • ∑ l : Fin s, C * (project H l ⊗ₖ project G l)

lemma norm_sum {I : Type} (a : Finset I) (v : I → U → ℝ) :
    vnorm (∑ i ∈ a, v i) ≤ ∑ i ∈ a, vnorm (v i) := by
  induction a using Finset.induction_on with
  | empty => simp [vnorm_zero]
  | @insert i a h ih =>
    rw [sum_insert h,sum_insert h]
    exact (vnorm_add _ _).trans (add_le_add le_rfl ih)

lemma collect_bound (s : ℕ) (hr : 0 ≤ R) (hc : Bound C R) (hq : 0 < Q) :
    Bound (collect s C Q) ((s:ℝ)*R/Q) := by
  intro x
  rw [collect,smul_mulVec,vnorm_scale,abs_of_pos (inv_pos.mpr hq),Matrix.sum_mulVec]
  have hh (l : Fin s) : vnorm ((C * (project H l ⊗ₖ project G l)) *ᵥ x) ≤ R*vnorm x :=
    hc.post (small_kron (project_bound _ _) (project_bound _ _)) hr x
  refine (mul_le_mul_of_nonneg_left ((norm_sum _ _).trans
    (sum_le_sum fun l _ => hh l)) (inv_nonneg.mpr hq.le)).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

omit [Fintype U] in
lemma collect_mul (C : Matrix U (H × G) ℝ) (Q : ℝ)
    (x : Space s H → ℝ) (z : Space s G → ℝ) :
    collect s C Q *ᵥ prodVec x z = Q⁻¹ • ∑ l, C *ᵥ prodVec (part x l) (part z l) := by
  simp only [collect,smul_mulVec,Matrix.sum_mulVec,← mulVec_mulVec,kron_prod,project_mul]

omit [Fintype U] in
lemma collect_pad (C : Matrix U (H × G) ℝ) (Q : ℝ) (p : Fin s → H → ℝ) (y : Fin s → G → ℝ) :
    collect s C Q *ᵥ prodVec (pad p) (pad y) =
      (Q⁻¹*(s:ℝ)⁻¹) • ∑ l, C *ᵥ prodVec (p l) (y l) := by
  rw [collect_mul]
  simp only [part_pad,prodVec_scale,interval_sq,mulVec_smul,← Finset.smul_sum,smul_smul]

def exchange (C : Matrix U (H × G) ℝ) : Matrix U (G × H) ℝ :=
  C.submatrix id (Equiv.prodComm G H)

lemma exchange_bound (h : Bound C R) : Bound (exchange C) R := by
  intro x
  let e := Equiv.prodComm G H
  have he : vnorm (x ∘ e.symm) = vnorm x := by
    apply (sq_eq_sq₀ (vnorm_nn _) (vnorm_nn _)).mp
    rw [vnorm_sq,vnorm_sq]
    exact e.symm.sum_comp (fun i => x i * x i)
  rw [exchange,submatrix_mulVec_equiv,Function.comp_id]
  exact (h _).trans_eq (congrArg (R * ·) he)

omit [Fintype U] in
lemma exchange_mul (C : Matrix U (H × G) ℝ) (x : H → ℝ) (y : G → ℝ) :
    exchange C *ᵥ prodVec y x = C *ᵥ prodVec x y := by
  rw [exchange,submatrix_mulVec_equiv,Function.comp_id]
  congr 1
  funext z
  exact mul_comm _ _

end Bundle
end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleBundle.Pairing
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

namespace Bundle

variable {H G I J : Type} [Fintype H] [Fintype G] [Fintype J]
  {W : J → Type} [∀ j, Fintype (W j)] {s : ℕ}
  {N : Gauge (∀ j, W j)} {Y : Gauge G} {C : Matrix (∀ j, W j) (H × G) ℝ}
  {β : I → G → ℝ} {w : ∀ j, W j → ℝ} {p : Fin s → H → ℝ} {y : Fin s → G → ℝ}
  {F α Q R L h t b : ℝ}

def evalPair (C : Matrix (∀ j, W j) (H × G) ℝ) (w : ∀ j, W j → ℝ)
    (x : H → ℝ) (z : G → ℝ) : ℝ := product w ⬝ᵥ (C *ᵥ prodVec x z)

lemma eval_scale (C : Matrix (∀ j, W j) (H × G) ℝ) (w : ∀ j, W j → ℝ)
    (x : H → ℝ) (z : G → ℝ) (a b : ℝ) :
    evalPair C w (a • x) (b • z) = a*b*evalPair C w x z := by
  rw [evalPair,evalPair,prodVec_scale,mulVec_smul,dotProduct_smul,smul_eq_mul]

lemma collect_target (hq : 0 < Q) (h : ℝ)
    (x : Space s H → ℝ) (z : Space s G → ℝ) :
    prodVec x z ⬝ᵥ target (collect s C Q) w (Q/h) =
      (∑ l, evalPair C w (part x l) (part z l))/h := by
  rw [target_dot,collect_mul,smul_dotProduct,smul_eq_mul,dotProduct_comm _ (product w),
    dotProduct_sum]
  unfold evalPair
  rw [← mul_assoc,show Q/h*Q⁻¹ = h⁻¹ by field_simp,inv_mul_eq_div]

lemma pad_target (hq : 0 < Q) (h : ℝ) (p : Fin s → H → ℝ) (y : Fin s → G → ℝ) :
    prodVec (pad p) (pad y) ⬝ᵥ target (collect s C Q) w (Q/h) =
      ((∑ l, evalPair C w (p l) (y l))/(s:ℝ))/h := by
  rw [collect_target hq]
  simp only [part_pad,eval_scale,interval_sq,← Finset.sum_div,inv_mul_eq_div]

lemma exchange_target (C : Matrix (∀ j, W j) (H × G) ℝ) (w : ∀ j, W j → ℝ)
    (r : ℝ) (x : H → ℝ) (z : G → ℝ) :
    prodVec z x ⬝ᵥ target (exchange C) w r = prodVec x z ⬝ᵥ target C w r := by
  rw [target_dot,target_dot,exchange_mul]

lemma pad_score (hq : 0 < Q) (hh : 0 < h)
    (hc : 2*h/3 ≤ (∑ l, product w ⬝ᵥ (C *ᵥ prodVec (p l) (y l))) / (s:ℝ)) :
    2/3 ≤ prodVec (pad p) (pad y) ⬝ᵥ target (collect s C Q) w (Q/h) := by
  rw [pad_target hq,le_div_iff₀ hh]
  unfold evalPair
  linarith only [hc]

lemma pass_scaled {r : ℝ} {z : (∀ j, W j) → ℝ} (hr : 0 ≤ r)
    (ht : Tests N (lift z) t) : Tests N (lift (r • z)) (r*t) := by
  rw [lift_smul]
  simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr] using ht.scale (r:ℂ)

lemma pass_pad (hq : 0 < Q) (hs : 0 < (s:ℝ)) (hm : 100*α ≤ Q*b)
    (ha : ¬Pass N (collect s C Q) b (pad p) (pad y)) : Violates N C α p y := by
  intro htest
  apply ha
  rw [Pass,collect_pad]
  refine (pass_scaled (by positivity) htest).mono ?_
  rw [mul_assoc,inv_mul_cancel_left₀ hs.ne',inv_mul_le_iff₀ hq]
  exact hm

end Bundle
end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleBundle.Bounds
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

namespace Bundle

variable {H G I J : Type} [Fintype H] [Fintype G] [Fintype J]
  {W : J → Type} [∀ j, Fintype (W j)] {s : ℕ}
  {N : Gauge (∀ j, W j)} {Y : Gauge G} {C : Matrix (∀ j, W j) (H × G) ℝ}
  {β : I → G → ℝ} {w : ∀ j, W j → ℝ} {p : Fin s → H → ℝ} {y : Fin s → G → ℝ}
  {F α Q R L h t b : ℝ}

lemma aggregate {A B f : Fin s → ℝ} (hb : 0 ≤ b) (ht : 0 ≤ t)
    (hA : (∑ l, A l ^ 2) ≤ b^2) (hB : (∑ l, B l ^ 2) ≤ 1)
    (hf : ∀ l, |f l| ≤ A l * B l * t) : |∑ l, f l| ≤ b*t := by
  refine ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => hf l)).trans ?_
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right (le_of_sq_le_sq ?_ hb) ht
  exact (sum_mul_sq_le_sq_mul_sq _ A B).trans
    ((mul_le_mul hA hB (by positivity) (sq_nonneg _)).trans_eq (mul_one _))

lemma term_bound {x : H → ℝ} {z : G → ℝ} {a : ℝ}
    (hc : ceiling N Y C β α w t) (ha : 0 ≤ a)
    (hx : ∃ x', feasible N C β α x' ∧ x = a • x') :
    |evalPair C w x z| ≤ a * gaugeValue Y z * t := by
  obtain ⟨x',hx',rfl⟩ := hx
  have he : evalPair C w (a • x') z =
      a * gaugeValue Y z * evalPair C w x' (normalize Y z) := by
    rw [← eval_scale,normalize_eq]
  rw [he,abs_mul,abs_of_nonneg (mul_nonneg ha (value_nn _ _))]
  exact mul_le_mul_of_nonneg_left (hc x' _ hx' (normalize_adm _ _))
    (mul_nonneg ha (value_nn _ _))

lemma combined {x : Space s H → ℝ} {z : Space s G → ℝ} {a : Fin s → ℝ}
    (hq : 0 < Q) (hh : 0 < h) (hb : 0 ≤ b) (ht : 0 ≤ t)
    (hc : ceiling N Y C β α w t) (ha : ∀ l, 0 ≤ a l)
    (hx : ∀ l, ∃ x', feasible N C β α x' ∧ part x l = a l • x')
    (hA : (∑ l, a l ^ 2) ≤ b^2) (hz : (∑ l, gaugeValue Y (part z l) ^ 2) ≤ 1) :
    |prodVec x z ⬝ᵥ target (collect s C Q) w (Q/h)| ≤ b*t/h := by
  rw [collect_target hq,abs_div,abs_of_pos hh]
  exact div_le_div_of_nonneg_right (aggregate hb ht hA hz
    (fun l => term_bound hc (ha l) (hx l))) hh.le

lemma fixed_cap (hs : 0 < (s:ℝ)) (hq : 0 < Q) (hh : 0 < h)
    (hc : ceiling N Y C β α w h) (hp : ∀ l, feasible N C β α (p l)) :
    ∀ z, (gauge s Y).adm z →
      |prodVec (pad p) z ⬝ᵥ target (collect s C Q) w (Q/h)| ≤ 1 := by
  intro z hz
  have hs' : (∑ _l : Fin s, interval s ^ 2) ≤ (1:ℝ)^2 := by
    rw [interval_norm hs,one_pow]
  exact (combined hq hh zero_le_one hh.le hc (fun _ => (interval_pos hs).le)
    (fun l => ⟨p l,hp l,part_pad p l⟩) hs' (gauge_parts hz)).trans_eq
    (by rw [one_mul,div_self hh.ne'])

lemma max_bound {x : Space s H → ℝ} (hs : 0 < (s:ℝ)) (hx : vnorm x ≤ 1) :
    (∑ l, max (vnorm (part x l)) (interval s) ^ 2) ≤ (2:ℝ)^2 := by
  have hh (l : Fin s) :
      max (vnorm (part x l)) (interval s) ^ 2 ≤ vnorm (part x l)^2 + interval s^2 := by
    rcases max_choice (vnorm (part x l)) (interval s) with he|he <;>
      rw [he] <;> linarith only [sq_nonneg (vnorm (part x l)),sq_nonneg (interval s)]
  refine (sum_le_sum fun l _ => hh l).trans ?_
  rw [sum_add_distrib,interval_norm hs]
  linarith only [parts_le hx]

end Bundle
end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleBundle.Tests
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

namespace Bundle

variable {H G I J : Type} [Fintype H] [Fintype G] [Fintype J]
  {W : J → Type} [∀ j, Fintype (W j)] {s : ℕ}
  {N : Gauge (∀ j, W j)} {Y : Gauge G} {C : Matrix (∀ j, W j) (H × G) ℝ}
  {β : I → G → ℝ} {w : ∀ j, W j → ℝ} {p : Fin s → H → ℝ} {y : Fin s → G → ℝ}
  {F α Q R L h t b : ℝ}

lemma card_pos_one (hs : 0 < (s:ℝ)) : 1 ≤ (s:ℝ) := by
  exact_mod_cast (Nat.cast_pos.mp hs : 0 < s)

lemma scale_bound (hs : 0 < (s:ℝ)) (ha : 0 < α) (hf : gap ≤ F) (hr : 0 ≤ R) :
    (α*F*interval s)⁻¹*R ≤ (s:ℝ)*R/α := by
  have h₁ : 1 ≤ F := by linarith only [gap_large,hf]
  have h₂ : 0 < F := by linarith only [h₁]
  have h₃ : √(s:ℝ) ≤ s :=
    (sqrt_le_iff.mpr ⟨hs.le,le_self_pow₀ (card_pos_one hs) (by decide)⟩)
  have h₄ := h₃.trans (le_mul_of_one_le_right hs.le h₁)
  rw [interval,mul_inv,inv_inv,← div_eq_inv_mul]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right h₄ hr]

def insertMap (C : Matrix (∀ j, W j) (H × G) ℝ) (z : G → ℝ) :
    Matrix (∀ j, W j) H ℝ := C * appendVec z

omit [Fintype J] [∀ j, Fintype (W j)] in
lemma insert_mul (C : Matrix (∀ j, W j) (H × G) ℝ) (x : H → ℝ) (z : G → ℝ) :
    insertMap C z *ᵥ x = C *ᵥ prodVec x z := by
  rw [insertMap,← mulVec_mulVec,appendVec_mul]
  rfl

lemma insert_bound {z : G → ℝ} (hr : 0 ≤ R) (hc : Bound C R) (hz : vnorm z ≤ 1) :
    Bound (insertMap C z) R :=
  hc.post ((append_bound z).mono hz).small hr

def tests (s : ℕ) (C : Matrix (∀ j, W j) (H × G) ℝ) (β : I → G → ℝ) (α F : ℝ)
    (k : Fin s × I) : Matrix (∀ j, W j) (Space s H) ℝ :=
  (α*F*interval s)⁻¹ • (insertMap C (β k.2) * project H k.1)

omit [Fintype J] [∀ j, Fintype (W j)] in
lemma tests_mul (s : ℕ) (C : Matrix (∀ j, W j) (H × G) ℝ) (β : I → G → ℝ)
    (α F : ℝ) (l : Fin s) (i : I) (x : Space s H → ℝ) :
    tests s C β α F (l,i) *ᵥ x =
      (α*F*interval s)⁻¹ • (C *ᵥ prodVec (part x l) (β i)) := by
  rw [tests,smul_mulVec,← mulVec_mulVec,project_mul,insert_mul]

lemma tests_bound (hs : 0 < (s:ℝ)) (ha : 0 < α) (hf : gap ≤ F) (hr : 0 ≤ R)
    (hc : Bound C R) (hy : ∀ i, Y.adm (β i)) : ∀ k, Bound (tests s C β α F k) ((s:ℝ)*R/α) := by
  have hpos := gap_pos.trans_le hf
  have hv := interval_pos hs
  intro k
  refine Bound.mono (((insert_bound hr hc (hy k.2).1).post (project_bound H k.1) hr).scale _) ?_
  rw [abs_of_pos (by positivity)]
  exact scale_bound hs ha hf hr

omit [Fintype H] [Fintype G] in
lemma scale_left (c : ℝ) (x : H → ℝ) (z : G → ℝ) :
    prodVec (c • x) z = c • prodVec x z := by
  simpa only [one_smul,mul_one] using prodVec_scale c 1 x z

lemma pad_tests (hs : 0 < (s:ℝ)) (ha : 0 < α) (hf : gap ≤ F)
    (hp : ∀ l, feasible N C β α (p l)) :
    firstTests N (tests s C β α F) (pad p) (1/F) := by
  have hpos := gap_pos.trans_le hf
  have hv := interval_pos hs
  rintro ⟨l,i⟩
  rw [tests_mul,part_pad,scale_left,mulVec_smul,smul_smul]
  refine (pass_scaled (by positivity) ((hp l).2 i)).mono ?_
  exact le_of_eq (by field_simp)

end Bundle
end LogRank.ScaleTransfer.Coord
end
