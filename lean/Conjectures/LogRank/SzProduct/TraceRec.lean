import Conjectures.LogRank.SzProduct.TraceStage

/- The increasing sequence of positive definite forms in Song–Zhang,
Lemma 3.7. No independence of the anchor differences is required. -/
namespace SZC.Trace
open Matrix Finset
open scoped MatrixOrder
noncomputable section
variable {ι τ : Type*} [Fintype ι] [Fintype τ]

lemma stage_lower (n : ℝ) {k : ℝ} (hk : 0 ≤ k) (T : Matrix ι ι ℝ)
    {W : Matrix ι ι ℝ} (hw : Wᵀ = W) (a : Matrix τ ι ℝ)
    {F : Matrix ι ι ℝ} (hf : 0 ≤ F) (v : ι → ℝ) (c : τ → ℝ) :
    v ⬝ᵥ ((W*W) *ᵥ v) ≤ stage n k T W a F v c := by
  have ha := gram_pos a hf
  have hb := Tree.schur_nonneg ha ha
  have base : v ⬝ᵥ ((W*W) *ᵥ v) = ∑ i, (W *ᵥ v) i ^ 2 := by
    simpa only [hw] using gram_value W v
  rw [base]
  exact ((le_add_of_nonneg_right (mul_nonneg hk (qf_nonneg hb c))).trans
    (le_add_of_nonneg_right (mul_nonneg (by positivity : 0 ≤ n^10)
      (sum_nonneg fun _ _ => sq_nonneg _)))).trans
    (le_add_of_nonneg_right (mul_nonneg (sq_nonneg k)
      (qf_nonneg (Tree.schur_nonneg hb ha) c)))

private lemma next_exists [DecidableEq ι]
    (n k : ℝ) (hk : 0 ≤ k) (T W : Matrix ι ι ℝ) (hw : Wᵀ = W)
    (hww : (W*W).PosDef) (a : Matrix τ ι ℝ) {F : Matrix ι ι ℝ} (hf : F.PosDef) :
    ∃ G : Matrix ι ι ℝ, G.PosDef ∧
      ∀ v, IsLeast (Set.range (stage n k T W a F v)) (v ⬝ᵥ (G *ᵥ v)) := by
  let R := CFC.sqrt F
  have hr : Rᵀ = R := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (show R.PosSemidef from (CFC.sqrt_nonneg _).posSemidef).isHermitian.eq
  have hr2 : R*R = F := by
    rw [← sq]
    exact CFC.sq_sqrt _ hf.posSemidef.nonneg
  obtain ⟨P,hP,hmin⟩ := first_exists n k hk T R hr (hr2.symm ▸ hf) a
  have hfp : F ≤ P := by
    apply le_qf hf.posSemidef hP.posSemidef
    intro v
    obtain ⟨c,hc⟩ := (hmin v).1
    rw [← hc, ← stage_cost n k T hr a v c, ← hr2]
    exact stage_lower n hk T hr a (hr2.symm ▸ hf.posSemidef.nonneg) v c
  refine ⟨W*W + (P-F), hww.add_posSemidef (Matrix.le_iff.mp hfp), fun v => ?_⟩
  have lift (c : τ → ℝ) :
      stage n k T W a F v c - v ⬝ᵥ ((W*W + (P-F)) *ᵥ v) =
        cost n k T R a v c - v ⬝ᵥ (P *ᵥ v) := by
    have hwv := gram_value W v
    have hrv := gram_value R v
    rw [hw] at hwv
    rw [hr,hr2] at hrv
    rw [← stage_cost n k T hr a v c, hr2, add_mulVec, sub_mulVec, dotProduct_add, dotProduct_sub,
      hwv, hrv]
    unfold stage
    ring
  refine ⟨?_, ?_⟩
  · obtain ⟨c,hc⟩ := (hmin v).1
    exact ⟨c,sub_eq_zero.mp ((lift c).trans (sub_eq_zero.mpr hc))⟩
  · rintro _ ⟨c,rfl⟩
    rw [← sub_nonneg, lift, sub_nonneg]
    exact (hmin v).2 ⟨c,rfl⟩

theorem tower_exists (n k : ℝ) (hk : 0 ≤ k) (T W : Matrix ι ι ℝ)
    (hw : Wᵀ = W) (hww : (W*W).PosDef) (a : Matrix τ ι ℝ) :
    ∃ F, Tower n k T W a F := by
  classical
  let D := {A : Matrix ι ι ℝ // A.PosDef}
  choose g hg hstep using fun A : D => next_exists n k hk T W hw hww a A.property
  let V : ℕ → D := Nat.rec ⟨W*W,hww⟩ fun _ A => ⟨g A, hg A⟩
  let F (i : ℕ) := (V i).val
  have hp (i : ℕ) : (F i).PosDef := (V i).property
  have init : F 0 = W*W := rfl
  have step (j : ℕ) (v : ι → ℝ) :
      IsLeast (Set.range (stage n k T W a (F j) v)) (v ⬝ᵥ (F (j+1) *ᵥ v)) :=
    hstep (V j) v
  refine ⟨F, init, hp, monotone_nat_of_le_succ ?_, ⟨hp 1,?_⟩, step⟩
  · intro j
    induction j with
    | zero =>
      refine le_qf (hp 0).posSemidef (hp 1).posSemidef fun v => ?_
      obtain ⟨c,hc⟩ := (step 0 v).1
      rw [← hc, init]
      exact stage_lower n hk T hw a hww.posSemidef.nonneg v c
    | succ j ih =>
      refine le_qf (hp (j+1)).posSemidef (hp (j+1+1)).posSemidef fun v => ?_
      obtain ⟨c,hc⟩ := (step (j+1) v).1
      rw [← hc]
      exact le_trans ((step j v).2 ⟨c,rfl⟩)
        (stage_mono n hk T W a (hp j).posSemidef.nonneg ih v c)
  · intro v
    have hs := step 0 v
    rw [init, show stage n k T W a (W*W) v = cost n k T W a v from
      funext (stage_cost n k T hw a v)] at hs
    exact hs

variable {n k : ℝ} {T W : Matrix ι ι ℝ} {a : Matrix τ ι ℝ}
  {F : ℕ → Matrix ι ι ℝ}

lemma Tower.upper (h : Tower n k T W a F) (ht : Tᵀ = T) (hw : Wᵀ = W) (i : ℕ) :
    F i ≤ F 0 + n^10 • (T*T) := by
  have ht2 : (T*T).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial, ht] using
      posSemidef_conjTranspose_mul_self T
  have h0 : 0 ≤ n^10 := by positivity
  cases i with
  | zero => exact le_add_of_nonneg_right (ht2.smul h0).nonneg
  | succ i =>
    apply le_qf (h.pos _).posSemidef ((h.pos _).posSemidef.add (ht2.smul h0))
    intro v
    apply le_trans ((h.step i v).2 ⟨0,rfl⟩)
    have hev := gram_value W v
    have het := gram_value T v
    rw [hw] at hev
    rw [ht] at het
    have hm : moment a (0 : τ → ℝ) = 0 := by ext; simp [moment]
    simp only [stage, h.initial, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul, hm, sub_zero, zero_dotProduct, mul_zero, add_zero, hev, het, le_refl]

lemma Tower.gram_step (h : Tower n k T W a F) (hk : 0 ≤ k) (hw : Wᵀ = W) (i : ℕ) :
    let N := fun j => gram a (F j)
    N (i+1) ≤ N 0 + k • (N i ⊙ N i) + k^2 • (N i ⊙ N i ⊙ N i) := by
  intro N
  have hp (j : ℕ) : 0 ≤ N j := gram_pos a (h.pos j).posSemidef.nonneg
  have h2 := Tree.schur_nonneg (hp i) (hp i)
  have h3 := Tree.schur_nonneg h2 (hp i)
  refine le_qf (hp _).posSemidef
    (((hp 0).posSemidef.add (h2.posSemidef.smul hk)).add
      (h3.posSemidef.smul (sq_nonneg k))) fun c => ?_
  unfold N
  rw [gram_qf]
  apply le_trans ((h.step i (moment a c)).2 ⟨c,rfl⟩)
  have he := gram_value W (moment a c)
  rw [hw] at he
  rw [add_mulVec, add_mulVec, dotProduct_add, dotProduct_add, gram_qf, h.initial, he]
  simp only [stage, smul_mulVec, dotProduct_smul, smul_eq_mul, sub_self, mulVec_zero,
    Pi.zero_apply, zero_pow (by decide : 2 ≠ 0), sum_const_zero, mul_zero, add_zero, le_refl]

lemma Tower.gram_bounds [DecidableEq ι] (h : Tower n k T W a F)
    (hn : 3 ≤ n) (hk : 0 ≤ k) {d : ℝ} (hd : 0 < d) (hdn : d ≤ n+1)
    (ht : Tᵀ = T) (hw : Wᵀ = W) {J : Matrix ι ι ℝ} (hj : J.PosSemidef)
    (hw2 : W*W = 1 + J + d⁻¹ • (T*T)) :
    let N := fun i => gram a (F i)
    (∀ i, 0 ≤ N i) ∧ (∀ i, N i ≤ (n^12) • N 0) ∧
      ∀ i, N (i+1) ≤ N 0 + k • (N i ⊙ N i) + k^2 • (N i ⊙ N i ⊙ N i) := by
  intro N
  refine ⟨fun i => gram_pos a (h.pos i).posSemidef.nonneg, ?_, h.gram_step hk hw⟩
  have hs : d⁻¹ • (T*T) ≤ F 0 := by
    rw [h.initial, hw2]
    exact le_add_of_nonneg_left (PosSemidef.one.add hj).nonneg
  have hT : T*T ≤ d • F 0 := by
    simpa only [smul_smul, mul_inv_cancel₀ hd.ne', one_smul] using Tree.scale_le hd.le hs
  have h10 : 1 ≤ n^10 := one_le_pow₀ (by linarith only [hn])
  have hs' : 1 + n^10 * d ≤ n^12 := by
    calc
      _ ≤ n^10 + n^10 * d := by gcongr
      _ = n^10 * (1+d) := by ring
      _ ≤ n^10 * n^2 := mul_le_mul_of_nonneg_left
        (by nlinarith only [hn,hdn]) (by positivity)
      _ = n^12 := by ring
  intro i
  have hFi : F i ≤ n^12 • F 0 := by
    calc
      F i ≤ F 0 + n^10 • (T*T) := h.upper ht hw i
      _ ≤ F 0 + n^10 • d • F 0 := add_le_add le_rfl (Tree.scale_le (by positivity) hT)
      _ = (1 + n^10 * d) • F 0 := by rw [add_smul, one_smul, smul_smul]
      _ ≤ _ := Tree.weight_le hs' (h.pos 0).posSemidef.nonneg
  simpa only [N, gram, Matrix.mul_smul, Matrix.smul_mul] using gram_mono a hFi

end
end SZC.Trace
