import Mathlib.Analysis.Complex.ExponentialBounds
import Conjectures.LogRank.SzQuarter.Part17

-- Adapted from Sarim Sarfraz et al., log-rank, b237825, Apache-2.0. Combined and modified.

-- LogRank.TangentAlgebra.SampleError
noncomputable section
namespace LogRank.TangentAlgebra
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function

open ScaleModel

variable {I V Y : Type} [Fintype I] [Fintype V] [Fintype Y] [DecidableEq V]
  {X G : Matrix I V ℝ} {R P : Mat I} {μ : Law Y} {s : Y → V → ℝ}
  {L : Matrix Y (V × V) ℝ} {Q M η z : ℝ}

private lemma difference_cost (hq : 16 ≤ Q) {a b x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h₁ : a ≤ 1) (h₂ : b ≤ a + 1/Q^10) (hx' : x ≤ Q) :
    x * (1/Q^10 * (a+b)) + 1/Q^10 ≤ 1/Q^7 := by
  have hu : 1 ≤ Q := by linarith
  have hv : 1 / Q^10 ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ hu) (by positivity)
  calc
    _ ≤ Q * (1/Q^10 * 3) + 1/Q^10 := by
      exact add_le_add (mul_le_mul hx' (mul_le_mul_of_nonneg_left (by linarith)
        (by positivity)) (by positivity) (zero_le_one.trans hu)) le_rfl
    _ = (3*Q+1) / Q^10 := by ring
    _ ≤ Q^3 / Q^10 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith [mul_le_mul_of_nonneg_right hq (sq_nonneg Q)]
    _ = _ := by field_simp

lemma rotation_cost {A B : Matrix I Y ℝ} (e : Equiv.Perm I) (hq : 16 ≤ Q)
    (ha : fnorm A ≤ Q) (hb : fnorm (A-B) ≤ 1/Q^7) :
    ip B (rotate e B) ≤ ip A (rotate e A) + 1/Q^5 := by
  have hu : 1 ≤ Q := by linarith
  have hv : 1/Q^7 ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ hu) (by positivity)
  have hh : fnorm A + fnorm B ≤ Q^2 := by nlinarith [norm_change A B]
  apply sub_le_iff_le_add'.mp
  rw [← neg_sub]
  exact (((neg_le_abs _).trans (rotate_error e A B)).trans (mul_le_mul hb hh
    (add_nonneg (fnorm_nn _) (fnorm_nn _)) (by positivity))).trans_eq (by field_simp)

omit [DecidableEq V] in
lemma lift_norm {B : Matrix I V ℝ} (hb : fnorm B ≤ 1) (hl : Op L (√M)) :
    fnorm (liftPair B L) ≤ √M := by
  refine (op_fnorm_right hl.transpose _).trans (mul_le_of_le_one_right hl.nn ?_)
  rw [fnorm_kron]
  exact (mul_le_of_le_one_left (fnorm_nn _) hb).trans hb

theorem sample_approx [DecidableEq I]
    (hq : 16 ≤ Q) (hM : √M ≤ Q) (hx : 0 < fnorm X)
    (hg : Op G (Q ^ 20)) (hz : 0 < z) (he : X * thetaRoot μ s = z • (R * G))
    (hn : ip (G*Gᵀ) R = 1) (hp : P.PosSemidef) (hd : Dom P R)
    (hη : fnorm X^2 * η ≤ z^2 / Q^100)
    (hl : Op L (√M)) (hs : fnorm (doubleSample μ s - L * (thetaRoot μ s ⊗ₖ thetaRoot μ s)) ≤ η) :
    let B := root hp * G
    ∃ T : Matrix I V ℝ, fnorm (B - T * thetaRoot μ s) ≤ 1/Q^10 ∧
      ∀ e : Equiv.Perm (I × I),
      ip (liftPair T (doubleSample μ s)) (rotate e (liftPair T (doubleSample μ s))) ≤
        ip (liftPair B L) (rotate e (liftPair B L)) + 1/Q^5 := by
  intro B
  have h₁ : 1 ≤ Q := by linarith
  obtain ⟨hb,hd'⟩ := weighted_copy hp hd hn
  obtain ⟨T,b,ht,hT,hk⟩ := approximate_weight_size h₁ hx hg hz he hd' hη
  refine ⟨T,hT,fun e => rotation_cost e hq ((lift_norm hb hl).trans hM) ?_⟩
  refine (paired_approximation ht hl (thetaRoot_transpose μ s) hs).trans ?_
  have h₂ := fnorm_nn B
  have h₃ := fnorm_nn (T*thetaRoot μ s)
  have h₄ := (norm_change B (T*thetaRoot μ s)).trans (add_le_add le_rfl hT)
  exact (add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hT (add_nonneg h₂ h₃)) (sqrt_nonneg _)) hk).trans
      (difference_cost hq h₂ h₃ hb h₄ hM)

lemma identity_lower [DecidableEq I]
    (hq : 16 ≤ Q) (hM : √M ≤ Q) (hx : 0 < fnorm X)
    (hg : Op G (Q ^ 20)) (hz : 0 < z) (he : X * thetaRoot μ s = z • (R * G))
    (hn : ip (G*Gᵀ) R = 1) (hr : R.PosSemidef) (hη : fnorm X^2 * η ≤ z^2 / Q^100)
    (hl : Op L (√M)) (hs : fnorm (doubleSample μ s - L * (thetaRoot μ s ⊗ₖ thetaRoot μ s)) ≤ η) :
    1/16 ≤ ip (liftPair (R * G) L) (liftPair G L) + 1/Q^5 := by
  obtain ⟨T,ht,hu⟩ := sample_approx hq hM hx hg hz he hn hr (Dom.refl _) hη hl hs
  have hb : fnorm (root hr * G) = 1 := by
    have he' : fnorm (root hr * G)^2 = 1 := by rw [root_cost,ip_comm,hn]
    nlinarith [fnorm_nn (root hr * G)]
  have hk := norm_change (T * thetaRoot μ s) (root hr * G)
  rw [← fnorm_neg (_-_),neg_sub,hb] at hk
  have h₁ : 1 ≤ Q := by linarith
  have h₂ : 1 / Q^10 ≤ 1/2 := one_div_le_one_div_of_le (by norm_num)
    ((show 2 ≤ Q by linarith).trans (le_self_pow₀ h₁ (by decide)))
  have h₃ : 1/2 ≤ fnorm (T * thetaRoot μ s) := by linarith
  have hv := hu (Equiv.refl _)
  have hw := (sample_lower T μ s).trans hv
  rw [liftPair_mul R,root_pair (kron_psd hr hr),tensor_root hr hr,← liftPair_mul]
  exact le_trans (by norm_num : (1:ℝ)/16 ≤ (1/2)^4)
    ((pow_le_pow_left₀ (by norm_num) h₃ 4).trans hw)

end LogRank.TangentAlgebra
end

-- LogRank.TangentAlgebra.Average
noncomputable section
namespace LogRank.TangentAlgebra
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function

variable {A W V Y : Type}

lemma SymmetricRows.right [Fintype V] {F : Matrix (A → W) V ℝ} (h : SymmetricRows F)
    (B : Matrix V Y ℝ) : SymmetricRows (F * B) := by
  intro x y σ
  rw [Matrix.mul_apply,Matrix.mul_apply]
  exact sum_congr rfl fun i _ => by rw [h]

lemma SymmetricRows.unscale {F : Matrix (A → W) V ℝ} {z : ℝ}
    (hz : z ≠ 0) (h : SymmetricRows (z • F)) : SymmetricRows F := by
  intro x y σ
  exact mul_left_cancel₀ hz (h x y σ)

variable [Fintype A] [DecidableEq A]

def ParallelRows (B : Matrix ((A → W) × (A → W)) Y ℝ) :=
  ∀ p, rotate (shuffle W (parallel p)) B = B

omit [Fintype A] [DecidableEq A] in
lemma parallel_input [Fintype V] {F : Matrix (A → W) V ℝ} (h : SymmetricRows F)
    (L : Matrix Y (V × V) ℝ) : ParallelRows (liftPair F L) := by
  intro p
  have he : rotate (shuffle W (parallel p)) (F ⊗ₖ F) = F ⊗ₖ F := by
    apply rotate_eq
    intro x y
    rw [shuffle_parallel,kron_entry,kron_entry,h,h]
  rw [liftPair,rotate_mul,he]

variable [Fintype W] [Fintype Y]

lemma to_exchange {C B : Matrix ((A → W) × (A → W)) Y ℝ}
    (hc : ParallelRows C) (hb : ParallelRows B) (σ : Equiv.Perm (A ⊕ A)) :
    ∃ S : Finset A, ip C (rotate (shuffle W σ) B) =
      ip C (rotate (shuffle W (exchange S)) B) := by
  have h₁ (τ : Equiv.Perm (A ⊕ A)) (p) :
      rotate (shuffle W (τ * parallel p)) B = rotate (shuffle W τ) B := by
    ext x y
    rw [rotate_apply,rotate_apply,shuffle_mul]
    exact congrArg (fun X => X (shuffle W τ x) y) (hb p)
  have h₂ (τ : Equiv.Perm (A ⊕ A)) (p) :
      ip C (rotate (shuffle W (parallel p * τ)) B) = ip C (rotate (shuffle W τ) B) := by
    have he : rotate (shuffle W (parallel p * τ)) B =
        rotate (shuffle W (parallel p)) (rotate (shuffle W τ) B) := by
      ext x y
      rw [rotate_apply,rotate_apply,rotate_apply,shuffle_mul]
    rw [he,← ip_via (shuffle W (parallel p)) (Equiv.refl Y) C (rotate (shuffle W τ) B)]
    exact congrArg (fun X => ip X _) (hc p).symm
  obtain ⟨S,p,q,he⟩ := exchange_normal σ
  exact ⟨S,by rw [← h₁ σ p,he,h₂]⟩

lemma average_parallel {d P : ℝ} (hp : (2:ℝ)^(Fintype.card A + Fintype.card A) ≤ P)
    (g : Equiv.Perm (A ⊕ A) → ℝ) (h : ∀ σ, -d ≤ g σ)
    (hg : ∀ p, 1/16 ≤ g (parallel p) + d) :
    1/(16*P) - d ≤ (Fintype.card (Equiv.Perm (A ⊕ A)):ℝ)⁻¹ * ∑ σ, g σ := by
  have hh := sum_injection parallel_injective (g := fun σ => g σ + d)
    (fun σ => neg_le_iff_add_nonneg.mp (h σ))
  have hu := (sum_le_sum (s := univ) fun p _ => hg p).trans hh
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at hu
  have hc := parallel_count (Equiv.refl (A ⊕ A))
  rw [Fintype.card_sum] at hc
  have hP : 0 < P := lt_of_lt_of_le (by positivity) hp
  have ht := hc.trans (mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg _))
  have hv := (div_le_iff₀ hP).mpr (ht.trans_eq (mul_comm _ _))
  rw [le_inv_mul_iff₀ (by positivity)]
  rw [div_eq_mul_inv] at hv
  rw [one_div,mul_inv]
  linarith only [hu,hv]

variable {a : ℕ} {M : ℝ}

lemma average_loss (ha : 1 ≤ a) (M : ℝ) :
    1/(size a M)^5 + 4/(base a M)^8 ≤ 1/(32*base a M) := by
  have hm := size_base a M
  have hb := base_large ha M
  have hp : 0 < base a M := by linarith
  have hx : 160 ≤ base a M ^ 4 := by
    have ht := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 16) hb 4
    norm_num at ht
    linarith
  calc
    _ ≤ 1 / (base a M)^5 + 4/(base a M)^5 := by
      exact add_le_add (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hp.le hm _))
        (div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (pow_le_pow_right₀ (base_one _ _) (by norm_num)))
    _ = 5 / (base a M)^5 := by ring
    _ ≤ _ := by field_simp; linarith

lemma merge_average
    (C B : Matrix ((Fin a → W) × (Fin a → W)) Y ℝ) :
    ip (merge W a a * C) (push (appendEquiv W a a) * B) =
      (Fintype.card (Equiv.Perm (Fin a ⊕ Fin a)) : ℝ)⁻¹ *
        ∑ σ, ip C (rotate (shuffle W σ) B) := by
  have he : ip (merge W a a * C) (push (appendEquiv W a a) * B) =
      ip C ((push (appendEquiv W a a))ᵀ * (merge W a a * B)) := by
    rw [merge,ip_adjoint,transpose_mul,symm_tr]
    simp only [Matrix.mul_assoc]
  rw [he]
  have hr (i : (Fin a → W) × (Fin a → W)) (j : Y) :
      ((push (appendEquiv W a a))ᵀ * (merge W a a * B)) i j =
        (Fintype.card (Equiv.Perm (Fin a ⊕ Fin a)):ℝ)⁻¹ * ∑ σ, B (shuffle W σ i) j := by
    rw [tr_push_apply]
    exact merge_apply (B.col j) i
  simp only [ip_sum,hr,rotate_apply]
  rw [Finset.mul_sum]
  conv_rhs => rw [show ∑ σ, _ =
    ∑ i, ∑ j, (Fintype.card (Equiv.Perm (Fin a ⊕ Fin a)):ℝ)⁻¹ *
      (∑ σ, C i j * B (shuffle W σ i) j) by
        simp only [Finset.mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun i _ => ?_
        rw [sum_comm]]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [← mul_sum,mul_left_comm]

end LogRank.TangentAlgebra
end

-- LogRank.TangentAlgebra.Witness
noncomputable section
namespace LogRank.TangentAlgebra
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function

open ScaleModel

variable {a : ℕ} {W V Y : Type} [Fintype W] [Fintype V] [Fintype Y] [DecidableEq V]
  {M η z : ℝ} {μ : Law Y} {s : Y → V → ℝ}
  {D : Family (Fin a) W} {X G : Matrix (Fin a → W) V ℝ}
  {L : Matrix Y (V × V) ℝ}

lemma size_sqrt (a : ℕ) (hM : 1 ≤ M) : √M ≤ size a M :=
  (show √M ≤ M from sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩).trans
    ((base_factor _ hM).trans (size_base _ _))

private lemma doubleBound (k : ℕ) : k+k ≤ (k+1)^2 := by nlinarith

lemma Certificate.average [DecidableEq W] (ha : 1 ≤ a) (hM : 1 ≤ M)
    (h : Certificate (TangentAlgebra.scale a M) D G)
    (hx : 0 < fnorm X) (hs : SymmetricRows X) (hz : 0 < z)
    (he : X * thetaRoot μ s = z • (whole (TangentAlgebra.scale a M) D * G))
    (hη : fnorm X^2 * η ≤ z^2 / (size a M)^100)
    (hl : Op L (√M)) (ht : fnorm (doubleSample μ s - L * (thetaRoot μ s ⊗ₖ thetaRoot μ s)) ≤ η) :
    1/(32 * base a M) ≤
      ip (merge W a a * liftPair (whole (TangentAlgebra.scale a M) D * G) L)
        (push (appendEquiv W a a) * liftPair G L) := by
  let n := TangentAlgebra.scale a M
  let R := whole n D
  have hq := size_large ha M
  have hd := h.profile.adm
  have hg := h.operator (Fintype.card_fin a)
  have h₁ := size_sqrt a hM
  have hf : SymmetricRows (R*G) :=
    SymmetricRows.unscale hz.ne' (he ▸ hs.right (thetaRoot μ s))
  let C := liftPair (R*G) L
  let B := liftPair G L
  let g := fun σ => ip C (rotate (shuffle W σ) B)
  have hc : ParallelRows C := parallel_input hf L
  have hb : ParallelRows B := parallel_input h.sym L
  let d := 1/(size a M)^5 + 4/(base a M)^8
  have h₂ : ∀ σ, -d ≤ g σ := by
    intro σ
    obtain ⟨S,hs⟩ := to_exchange hc hb σ
    have hw := h.cut_loss (Fintype.card_fin a) hM hl S
    obtain ⟨T,_,hu⟩ := sample_approx hq h₁ hx hg hz he h.normal (free_psd n hd S)
      (uncrossed_dom n hd S) hη hl ht
    have hv := (sample_exchange T μ s S).trans (hu (shuffle W (exchange S)))
    change _ ≤ ip C (rotate (shuffle W σ) B)
    rw [hs]
    have hb' := hv.trans (add_le_add hw (le_refl _))
    change 0 ≤ ip C (rotate (shuffle W (exchange S)) B) + 4 / base a M ^ 8 +
      1 / size a M ^ 5 at hb'
    unfold d
    linarith only [hb']
  have h₃ : ∀ p, 1/16 ≤ g (parallel p) + d := by
    intro p
    unfold g d
    rw [hb p,← add_assoc]
    have hf' := identity_lower hq h₁ hx hg hz he h.normal (whole_pd n hd).posSemidef hη hl ht
    exact hf'.trans (le_add_of_nonneg_right (by unfold base; positivity))
  have hp : (2:ℝ)^(Fintype.card (Fin a) + Fintype.card (Fin a)) ≤ base a M := by
    rw [Fintype.card_fin]
    exact pow_le_pow_right₀ (by norm_num)
      ((doubleBound a).trans (scale_lower a M))
  rw [merge_average]
  apply le_trans _ (average_parallel hp g h₂ h₃)
  have hd' : d ≤ 1 / (32 * base a M) := average_loss ha M
  have he' : 1 / (16 * base a M) = 2 * (1 / (32 * base a M)) := by
    rw [div_mul_eq_div_div,div_mul_eq_div_div]
    ring
  rw [he']
  linarith

omit [DecidableEq V] in
lemma Certificate.dual_bound [DecidableEq W] (hM : 1 ≤ M)
    (h : Certificate (TangentAlgebra.scale a M) D G) (hl : Op L (√M)) :
    Op (push (appendEquiv W a a) * liftPair G L) ((size a M)^41) := by
  have hg := h.operator (Fintype.card_fin a)
  have ho := (Op.push (appendEquiv W a a).injective).on_left ((hg.kron hg).comp hl.transpose)
  apply ho.mono
  rw [← sq,← pow_mul,show 20*2 = 40 by rfl,pow_succ]
  exact mul_le_mul_of_nonneg_left (size_sqrt _ hM) (by have := size_positive a M; positivity)

theorem Certificate.scaled_bound [DecidableEq W] (ha : 1 ≤ a) (hM : 1 ≤ M)
    (h : Certificate (TangentAlgebra.scale a M) D G)
    (hx : 0 < fnorm X) (hs : SymmetricRows X) (hz : 0 < z)
    (he : X * thetaRoot μ s = z • (whole (TangentAlgebra.scale a M) D * G))
    (hη : fnorm X^2 * η ≤ z^2 / (size a M)^100)
    (hl : Op L (√M)) (ht : fnorm (doubleSample μ s - L * (thetaRoot μ s ⊗ₖ thetaRoot μ s)) ≤ η) :
    z^2 / (32 * base a M) ≤
      size a M ^ 41 * nuclear (merge W a a * liftPair (X * thetaRoot μ s) L) := by
  have hb := op_dual (h.dual_bound hM hl) (pow_pos (size_positive _ _) _)
    (merge W a a * liftPair (X * thetaRoot μ s) L)
  apply le_trans _ hb
  rw [ip_comm,he,liftPair_scale,Matrix.mul_smul,ip_smul,div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (h.average ha hM hx hs hz he hη hl ht) (sq_nonneg _)

end LogRank.TangentAlgebra
end

-- LogRank.TangentAlgebra.Homogeneous
noncomputable section
namespace LogRank.TangentAlgebra
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function

open ScaleModel
variable {a : ℕ} {W V Y : Type} [Fintype W] [Fintype V] [Fintype Y]
  {M η z : ℝ} {μ : Law Y} {s : Y → V → ℝ}
  {X : Matrix (Fin a → W) V ℝ} {L : Matrix Y (V × V) ℝ}

lemma merge_contraction (W : Type) [Fintype W] (a : ℕ) : Small (merge W a a) :=
  symm_small.comp (push_small (appendEquiv W a a).injective)

lemma undo_whitening [DecidableEq V]
    (ht : fnorm (doubleSample μ s - L * (thetaRoot μ s ⊗ₖ thetaRoot μ s)) ≤ η) :
    nuclear (merge W a a * liftPair (X * thetaRoot μ s) L) ≤
      nuclear (merge W a a * liftPair X (doubleSample μ s)) + fnorm X ^ 2 * η := by
  let S := doubleSample μ s
  let S₀ := L * (thetaRoot μ s ⊗ₖ thetaRoot μ s)
  have he : merge W a a * liftPair (X * thetaRoot μ s) L =
      merge W a a * liftPair X S - merge W a a * liftPair X (S-S₀) := by
    rw [paired_root X L (thetaRoot_transpose μ s)]
    unfold liftPair
    rw [transpose_sub,Matrix.mul_sub,Matrix.mul_sub,sub_sub_cancel]
  rw [he]
  refine (ScaleNuclear.sub_le _ _).trans (add_le_add le_rfl ?_)
  refine (contract_left _ (merge_contraction _ _)).trans ?_
  refine (schatten _ _).trans ?_
  rw [fnorm_kron,← sq]
  exact mul_le_mul_of_nonneg_left ht (sq_nonneg _)

lemma homogeneous_error {N : ℝ} (h : N^2 ≤ z^2 * budget a) (M : ℝ) :
    N^2 / size a M^200 ≤ z^2 / size a M^100 := by
  have hs := size_positive a M
  have hb := ((budget_base a M).trans
    (pow_le_pow_left₀ (zero_le_one.trans (base_one _ _)) (size_base _ _) 3)).trans
      (pow_le_pow_right₀ (size_one a M) (by norm_num : 3 ≤ 100))
  calc
    _ ≤ (z^2 * size a M^100) / size a M^200 := div_le_div_of_nonneg_right
      (h.trans (mul_le_mul_of_nonneg_left hb (sq_nonneg _))) (by positivity)
    _ = _ := by field_simp

private lemma final_scalar {P Q x y : ℝ} (hp : 16 ≤ P) (hq : P ≤ Q)
    (hx : x ≤ z^2 / Q^100) (hy : z^2/(32 * P) ≤ Q^41 * (y + x)) :
    z^2 / Q^100 ≤ y := by
  have hu : 0 < P := by linarith
  have hv : 0 < Q := hu.trans_le hq
  have hu' : 1 ≤ Q := by linarith
  have hk : 64 * P * Q^41 ≤ Q^100 := by
    calc
      _ ≤ Q^2 * Q * Q^41 :=
        mul_le_mul_of_nonneg_right (mul_le_mul (by nlinarith : 64 ≤ Q^2)
          hq hu.le (sq_nonneg _)) (by positivity)
      _ = Q^44 := by ring
      _ ≤ _ := pow_le_pow_right₀ hu' (by norm_num)
  have hl : Q^41 * (z^2 / Q^100 + z^2 / Q^100) ≤ z^2 / (32*P) := by
    rw [le_div_iff₀ (by positivity)]
    calc
      _ = (64 * P * Q^41) * (z^2 / Q^100) := by ring
      _ ≤ Q^100 * (z^2 / Q^100) := mul_le_mul_of_nonneg_right hk (by positivity)
      _ = _ := by field_simp
  have ht := le_of_mul_le_mul_left (hl.trans hy) (by positivity)
  linarith only [ht,hx]

theorem homogeneous [DecidableEq V] (ha : 1 ≤ a) (hr : Relative μ s M η)
    (hs : SymmetricRows X)
    (hη : fnorm X^2 * η ≤ nuclear (X * thetaRoot μ s)^2 / size a M^200) :
    nuclear (X * thetaRoot μ s)^2 / size a M^200 ≤
      nuclear (merge W a a * liftPair X (doubleSample μ s)) := by
  by_cases hf : X * thetaRoot μ s = 0
  · rw [hf,ScaleNuclear.zero,zero_pow (by decide : 2 ≠ 0),zero_div]
    exact ScaleNuclear.nonneg _
  have : Nonempty (Fin a → W) := by
    by_contra! hh
    exact hf (Matrix.ext fun i => isEmptyElim i)
  have hx : 0 < fnorm X := fnorm_pos.mpr fun h => hf (by rw [h,Matrix.zero_mul])
  have hc : Fintype.card (Fin a) ≤ TangentAlgebra.scale a M :=
    (Fintype.card_fin _).trans_le ((Nat.le_succ _).trans (scale_degree _ _))
  obtain ⟨D,G,z,h,hz,he,hn⟩ := certificate hc (hs.right _) hf
  rw [Fintype.card_fin] at hn
  have h₁ := homogeneous_error hn M
  have h₂ := hη.trans h₁
  obtain ⟨L,hl,ht⟩ := hr.whiten
  have hv := h.scaled_bound ha hr.hM hx hs hz he h₂ hl ht
  exact h₁.trans (final_scalar (base_large ha M) (size_base _ _) h₂ (hv.trans
    (mul_le_mul_of_nonneg_left (undo_whitening ht) (pow_nonneg (size_positive a M).le _))))

end LogRank.TangentAlgebra
end

-- LogRank.TangentAlgebra.Main
noncomputable section
namespace LogRank.TangentAlgebra
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function

variable {W V : Type} [Fintype W] [Fintype V] {a : ℕ} {X : Matrix (Graded W a) V ℝ}

lemma homogenize_first (h : Symmetric X) (R : Mat V) :
    nuclear (X*R) ≤ a.factorial * nuclear (homog W a * X * R) := by
  obtain ⟨C,hc,he⟩ := homog_recover h
  have hp : 0 < (a.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos a
  have ht := contract_left (homog W a * X * R) hc
  rwa [← Matrix.mul_assoc,he,Matrix.smul_mul,ScaleNuclear.scale,
    abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp] at ht

lemma homogenize_gain (h : Symmetric X) (R : Mat V) (M : ℝ) :
    polynomialGain a M * nuclear (X*R)^2 ≤
      nuclear (homog W a * X * R)^2 / size a M^200 := by
  have hs := size_positive a M
  have ht := (homogenize_first h R).trans (mul_le_mul_of_nonneg_right
    ((factorial_base a M).trans (size_base _ _)) (ScaleNuclear.nonneg _))
  have hb : (size a M)^2 ≤ (size a M)^800 :=
    pow_le_pow_right₀ (size_one _ _) (by norm_num)
  rw [polynomialGain_eq,mul_comm 1000, pow_mul,← size,inv_mul_eq_div]
  calc
    _ ≤ (size a M * nuclear (homog W a * X * R))^2 / size a M ^ 1000 :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (ScaleNuclear.nonneg _) ht _) (by positivity)
    _ ≤ (size a M ^ 800 * nuclear (homog W a * X * R)^2) / size a M ^ 1000 := by
      rw [mul_pow]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hb (sq_nonneg _))
        (by positivity)
    _ = _ := by field_simp

theorem one_sided : OneSided := by
  intro Y V W _ _ _ _ n M η μ s A hn hr hs he
  have h := homogenize_gain hs (thetaRoot μ s) M
  have hη := (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (fnorm_nn _) (fnorm_small_left (homog_small (W := W) (n := n)) A) 2)
      hr.hη).trans (he.trans h)
  have hu := homogeneous hn hr (X := homog W n * A) (fun x v σ => homog_mul_symmetric A x σ v) hη
  rw [liftPair,← Matrix.mul_assoc (merge (Option W) n n),merge_square,
    Matrix.mul_assoc (homog W (n+n))] at hu
  have hk := contract_left (square A * (doubleSample μ s)ᵀ)
    (homog_small (W := W) (n := n+n))
  exact h.trans (hu.trans hk)

end LogRank.TangentAlgebra
end

-- LogRank.TangentResidual.Main
noncomputable section
namespace LogRank.TangentResidual
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function TangentAlgebra

theorem criterion : Criterion := criterion_of_one_sided TangentAlgebra.one_sided

theorem projected : Projected := projected_of_criterion criterion

end LogRank.TangentResidual
end

-- LogRank.TangentSeed.Prepare
noncomputable section
namespace LogRank.TangentSeed
open Entropy PowersEntropy SongZhang SongZhang.Gram CubePower ScaleNuclear CubeJets ScaleAlgebra TangentAlgebra
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleModel ScaleTransfer
variable {X U V W : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype W]
    [DecidableEq V] {μ ν ρ : Law X} {R ε : ℝ} {A C : Mat V} {Ω : State V}
    {Y : X → Matrix U V ℝ} {Z : X → Matrix W V ℝ}

variable {Θ : Mat V} {p : ℝ} {ht : Θ.PosSemidef}

omit [DecidableEq V] in
lemma stack_le {r : ℝ} (hr : 0 ≤ r) (h : ∀ x, 0 < μ x → fnorm (Y x) ≤ r) :
    fnorm (weightedStack μ Y) ≤ r := by
  apply le_of_sq_le_sq _ hr
  rw [weightedStack_fnorm]
  exact μ.E_le_of_forall_le fun x hx => pow_le_pow_left₀ (fnorm_nn _) (h x hx) 2

lemma Metric.physical (h : Metric (weightedStack μ Y) ht p A Ω) :
    Dom (TangentSeed.physical μ (fun x => Y x * A)) Ω.A := by
  rw [TangentSeed.physical,weightedStack_mul]
  exact h.dom

lemma Metric.average (h : Metric (weightedStack μ Y) ht p A Ω) :
    μ.E (fun x => fnorm (Y x * A)^2) ≤ 1 := by
  rw [← weightedStack_fnorm μ (fun x => Y x*A),weightedStack_mul]
  exact h.energy

lemma Metric.variance (h : Metric (weightedStack μ Y) ht p A Ω)
    {δ : ℝ} (hd : 0 ≤ δ)
    (he : δ * nuclear (weightedStack μ Y * root ht) <
      nuclear (weightedStack μ (center μ Y) * root ht)) :
    δ^2/4 < μ.E (fun x => fnorm (center μ (fun t => Y t * A) x)^2) := by
  rw [← weightedStack_fnorm,center_mul,weightedStack_mul]
  exact h.variation hd he

variable {I : Type} [Fintype I] {s : I → V → ℝ} {μ₀ : Law I}
    {n : ℕ} {f : X → Matrix (Graded W n) V ℝ} {P : Mat (V × V)} {H M η κ ζ : ℝ}

theorem prepare (hn : 1 ≤ n) (hr : Relative μ₀ s M η)
    (htr : (second μ₀ s).trace ≤ 4) (hs : ∀ x, 0 < μ x → Symmetric (f x))
    (hh : 1 ≤ H) (hf : ∀ x, 0 < μ x → fnorm (f x) ≤ H)
    (hl : 1/2 ≤ TangentResidual.pairing μ₀ s μ f)
    (he : H^2 * η ≤ residualGain n M * (1/2)^2)
    (hp : Pᵀ = P) (hd : fnorm (doubleSample μ₀ s) ≤ 9)
    (hk : fnorm (doubleSample μ₀ s - doubleSample μ₀ s * P) ≤ κ)
    (hz : ∀ x, 0 < μ x → fnorm (square (f x) * P) ≤ ζ)
    (hb : 9*ζ + productBound n * H^2 * κ ≤ residualGain n M * (1/2)^2) :
    ∃ p A Ω, Metric (weightedStack μ f) (second_psd μ₀ s) p A Ω ∧
      residualGain n M ^ 2/4 < μ.E (fun x => fnorm (center μ (fun t => f t*A) x)^2) := by
  obtain ⟨p,A,Ω,h⟩ := metric (X := weightedStack μ f) (second_psd μ₀ s) htr hl
  have hu := TangentResidual.projected hn hr hs hh (stack_le (by linarith) hf)
    (by norm_num : (0:ℝ) < 1/2) hl he hp hd hk hz hb
  exact ⟨p,A,Ω,h,h.variance (residualGain_pos _ _).le hu⟩

end LogRank.TangentSeed
end

-- LogRank.TangentSeed.Clip
noncomputable section
namespace LogRank.TangentSeed
open Entropy PowersEntropy SongZhang SongZhang.Gram CubePower ScaleNuclear CubeJets ScaleAlgebra TangentAlgebra
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleModel ScaleTransfer
variable {X U V W : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype W]
    [DecidableEq V] {μ ν ρ : Law X} {R ε : ℝ} {A C : Mat V} {Ω : State V}
    {Y : X → Matrix U V ℝ} {Z : X → Matrix W V ℝ}

structure Certificate (μ : Law X) (Z : X → Matrix W V ℝ) (Ω : State V)
    (R : ℝ) (C : Mat V) : Prop where
  effect : Contractive C
  control : Dom (physical μ (fun x => Z x * C)) (R^2 • Ω.A)
  loss : ((1-C) * Ω.A).trace ≤ 2/R^2

theorem certificate (hz : ∀ x, 0 < μ x → fnorm (Z x) ≤ 1)
    (Ω : State V) (hr : 0 < R) : ∃ C, Certificate μ Z Ω R C := by
  have hs : (physical μ Z).trace ≤ 1 := by
    rw [physical_trace]
    exact μ.E_le_of_forall_le fun x hx => (pow_le_pow_left₀ (fnorm_nn _) (hz x hx) 2).trans_eq
      (one_pow _)
  obtain ⟨C,hc⟩ := TangentStates.clip Ω.psd (physical_psd μ Z) hs (pow_pos hr 2)
  refine ⟨C,hc.effect,?_,hc.loss⟩
  rw [physical_mul,symm_of_psd hc.effect.1]
  exact hc.other

lemma Certificate.persist (h : Certificate μ Z Ω R C) (hz : Stable μ ν Z ε) :
    Controlled (weightedStack ν (fun x => Z x * C)) Ω R ε :=
  (hz.after (effect_norm h.effect)).control h.control

lemma Certificate.clip_loss (h : Certificate μ Z Ω R C) (hy : Dom (physical ρ Y) Ω.A)
    (hs : Stable ρ ν Y ε) :
    ν.E (fun x => fnorm (Y x * (1-C))^2) ≤ 2/R^2 + ε^2 := by
  have hc := TangentStates.complement h.effect
  refine (hs _ (effect_norm hc)).trans (add_le_add_left ?_ _)
  have hh := hy.pair (gram_psd (1-C))
  rw [trace_mul_comm,trace_mul_comm Ω.A] at hh
  have ht := (effect_sq hc).pair Ω.psd
  rw [physical_test,symm_of_psd hc.1]
  rw [symm_of_psd hc.1] at hh ht
  exact hh.trans (ht.trans h.loss)

lemma Certificate.bounded (h : Certificate μ Z Ω R C) (x : X) :
    fnorm (Z x * C) ≤ fnorm (Z x) := fnorm_small_right (effect_norm h.effect) _

end LogRank.TangentSeed
end

-- LogRank.TangentSeed.Join
noncomputable section
namespace LogRank.TangentSeed
open Entropy PowersEntropy SongZhang SongZhang.Gram CubePower ScaleNuclear CubeJets ScaleAlgebra TangentAlgebra
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleModel
variable {U V W I : Type} [Fintype U] [Fintype V] [Fintype W] [Fintype I]

def joinRows (X : Matrix U V ℝ) (Y : Matrix W V ℝ) : Matrix (U ⊕ W) V ℝ :=
  Matrix.of (Sum.elim X Y)

omit [Fintype V] in
lemma join_gram (X A : Matrix U V ℝ) (Y B : Matrix W V ℝ) :
    (joinRows X Y)ᵀ * joinRows A B = Xᵀ * A + Yᵀ * B := by
  ext i j
  simp only [Matrix.mul_apply,Fintype.sum_sum_type,Matrix.add_apply]
  rfl

lemma join_ip (X A : Matrix U V ℝ) (Y B : Matrix W V ℝ) :
    ip (joinRows X Y) (joinRows A B) = ip X A + ip Y B := by
  rw [ip,join_gram,trace_add,ip,ip]

lemma join_op {A : Matrix U V ℝ} {B : Matrix W V ℝ} (ha : Small A) (hb : Small B)
    (a b : ℝ) : Op (joinRows (a • A) (b • B)) (√(a^2+b^2)) := by
  refine ⟨sqrt_nonneg _,fun v => ?_⟩
  apply le_of_sq_le_sq _ (mul_nonneg (sqrt_nonneg _) (vnorm_nn _))
  rw [vnorm_sq,← quad_gram,join_gram,quad_plus,quad_gram,quad_gram,
    ← vnorm_sq,← vnorm_sq,smul_mulVec,smul_mulVec,vnorm_scale,vnorm_scale,
    mul_pow,mul_pow,mul_pow,sq_abs,sq_abs,sq_sqrt (by positivity),add_mul,
    vnorm_sq,vnorm_sq,vnorm_sq]
  exact add_le_add (mul_le_mul_of_nonneg_left (ha v) (sq_nonneg _))
    (mul_le_mul_of_nonneg_left (hb v) (sq_nonneg _))

theorem nuclear_join (X : Matrix U V ℝ) (Y : Matrix W V ℝ) :
    nuclear X ^ 2 + nuclear Y ^ 2 ≤ nuclear (joinRows X Y) ^ 2 := by
  let r := nuclear X ^ 2 + nuclear Y ^ 2
  have hr : 0 ≤ r := by unfold r; positivity
  rcases hr.eq_or_lt with h|h
  · exact h.ge.trans (sq_nonneg _)
  obtain ⟨A,ha,he⟩ := ScaleNuclear.polar X
  obtain ⟨B,hb,hf⟩ := ScaleNuclear.polar Y
  have ht := op_dual (join_op ha hb (nuclear X) (nuclear Y)) (sqrt_pos_of_pos h) (joinRows X Y)
  rw [join_ip,ip_scale,ip_scale,ip_comm A,ip_comm B,he,hf,← sq,← sq] at ht
  have hs : √r ≤ nuclear (joinRows X Y) := by
    apply le_of_mul_le_mul_left _ (sqrt_pos_of_pos h)
    rw [mul_self_sqrt hr]
    exact ht
  exact (sq_sqrt hr).symm.le.trans (pow_le_pow_left₀ (sqrt_nonneg _) hs _)

theorem nuclear_dom {X : Matrix U V ℝ} {Y : Matrix W V ℝ}
    (h : Dom (Xᵀ*X) (Yᵀ*Y)) : nuclear X ≤ nuclear Y := by
  simpa only [transpose_one,Matrix.mul_one] using product_le h (1 : Mat V)

theorem nuclear_energy {X : Matrix U V ℝ} {Y : Matrix W V ℝ} {Z : Matrix I V ℝ}
    (h : Dom (Xᵀ*X + Yᵀ*Y) (Zᵀ*Z)) : nuclear X^2 + nuclear Y^2 ≤ nuclear Z^2 := by
  refine (nuclear_join X Y).trans (pow_le_pow_left₀ (ScaleNuclear.nonneg _) (nuclear_dom ?_) _)
  rwa [join_gram]

theorem energy_weighted {X : Matrix U V ℝ} {Y : Matrix W V ℝ} {Z : Matrix I V ℝ}
    {s : ℝ} (hs : 0 ≤ s) (h : Dom (Xᵀ*X + s • (Yᵀ*Y)) (Zᵀ*Z)) (P : Mat V) :
    nuclear (X*P)^2 + s*nuclear (Y*P)^2 ≤ nuclear (Z*P)^2 := by
  have he : Dom ((X*P)ᵀ*(X*P) + (√s • (Y*P))ᵀ * (√s • (Y*P))) ((Z*P)ᵀ*(Z*P)) := by
    simpa only [transpose_mul,transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
      mul_self_sqrt hs,Matrix.add_mul,Matrix.mul_add,Matrix.mul_assoc] using h.compress P
  have hx := nuclear_energy he
  rwa [ScaleNuclear.scale,abs_of_nonneg (sqrt_nonneg _),mul_pow,sq_sqrt hs] at hx

end LogRank.TangentSeed
end

-- LogRank.TangentSeed.Gain
noncomputable section
namespace LogRank.TangentSeed
open Entropy PowersEntropy SongZhang SongZhang.Gram CubePower ScaleNuclear CubeJets ScaleAlgebra TangentAlgebra
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleModel ScaleTransfer
variable {X U V W : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype W]
    [DecidableEq V] {μ ν ρ : Law X} {R ε : ℝ} {A C : Mat V} {Ω : State V}
    {Y : X → Matrix U V ℝ} {Z : X → Matrix W V ℝ}

variable {Θ : Mat V} {p w G e s : ℝ} {ht : Θ.PosSemidef}
    {D B : X → Matrix W V ℝ}

theorem Metric.on_law (h : Metric (weightedStack μ Y) ht p A Ω) (htr : Θ.trace ≤ 4)
    (hl : 1/2 ≤ nuclear (weightedStack μ Y * root ht))
    (hc : Certificate ρ Z Ω R C) (hz : Stable ρ ν Z ε)
    (hr : 0 < R) (he : 0 ≤ ε) (hw : 0 ≤ w) (hg : 0 ≤ G) (he' : ε*G ≤ w/2)
    (he₀ : 0 ≤ e) (hp : 16 * R * e ≤ w)
    (hD : ∀ x, 0 < ν x → fnorm (D x * A) ≤ G)
    (hZ : ∀ x, 0 < ν x → w ≤ ip (Z x * C) (D x * A))
    (hB : ∀ x, 0 < ν x → fnorm (B x - D x) ≤ e) :
    nuclear (weightedStack μ Y * root ht) * (w/(4*R)) ≤ nuclear (weightedStack ν B * root ht) := by
  apply h.robust htr hl (hc.persist hz) hr he hw he' (Y := weightedStack ν D)
  · rw [← weightedStack_mul]
    exact stack_le hg hD
  · rw [← weightedStack_mul,physical_ip]
    exact ν.le_E_of_forall_le hZ
  · rw [← weightedStack_sub]
    exact (mul_le_mul_of_nonneg_left (stack_le he₀ hB) (by positivity : 0 ≤ 16*R)).trans hp

variable {I J : Type} [Fintype I] [Fintype J] {F : X → Matrix I V ℝ} {F' : X → Matrix J V ℝ}

omit [DecidableEq V] in
lemma mean_dom {A B : X → Mat V} (h : ∀ x, 0 < ν x → Dom (A x) (B x)) :
    Dom (matMean ν A) (matMean ν B) := by
  apply Dom.sum
  intro x _
  rcases (ν.nn x).eq_or_lt with hx|hx
  · simp only [← hx,zero_smul]; exact Dom.refl _
  exact (h x hx).scale hx.le

omit [DecidableEq V] in
lemma energy_step (P : Mat V) (hs : 0 ≤ s)
    (h : ∀ x, 0 < ν x → Dom ((F x)ᵀ * F x + s • ((B x)ᵀ * B x)) ((F' x)ᵀ * F' x)) :
    nuclear (weightedStack ν F * P)^2 + s*nuclear (weightedStack ν B * P)^2 ≤
      nuclear (weightedStack ν F' * P)^2 := by
  refine energy_weighted hs ?_ P
  rw [weightedStack_gram,weightedStack_gram,weightedStack_gram]
  have hh := mean_dom h
  rw [matMean_add] at hh
  simpa only [matMean,Finset.smul_sum,smul_comm s] using hh

end LogRank.TangentSeed
end

-- LogRank.TangentSeed.Main
noncomputable section
namespace LogRank.TangentSeed
open Entropy PowersEntropy SongZhang SongZhang.Gram CubePower ScaleNuclear CubeJets ScaleAlgebra TangentAlgebra
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleModel ScaleTransfer
variable {X U V W : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype W]
    [DecidableEq V] {μ ν ρ : Law X} {R ε : ℝ} {A C : Mat V} {Ω : State V}
    {Y : X → Matrix U V ℝ} {Z : X → Matrix W V ℝ}

variable {Θ : Mat V} {p w G e s : ℝ} {ht : Θ.PosSemidef}
    {D B : X → Matrix W V ℝ}
    {I J : Type} [Fintype I] [Fintype J] {F : X → Matrix I V ℝ} {F' : X → Matrix J V ℝ}

def earned (i : ℕ) (s L w R : ℝ) : ℝ := i * s * (L * (w/(4*R)))^2

theorem Metric.increment (h : Metric (weightedStack μ Y) ht p A Ω) (htr : Θ.trace ≤ 4)
    (hl : 1/2 ≤ nuclear (weightedStack μ Y * root ht))
    (hc : Certificate ρ Z Ω R C) (hz : Stable ρ ν Z ε)
    (hr : 0 < R) (he : 0 ≤ ε) (hw : 0 ≤ w) (hg : 0 ≤ G) (he' : ε*G ≤ w/2)
    (he₀ : 0 ≤ e) (hp : 16 * R * e ≤ w)
    (hD : ∀ x, 0 < ν x → fnorm (D x * A) ≤ G)
    (hZ : ∀ x, 0 < ν x → w ≤ ip (Z x * C) (D x * A))
    (hB : ∀ x, 0 < ν x → fnorm (B x - D x) ≤ e)
    (hs : 0 ≤ s)
    (hstep : ∀ x, 0 < ν x → Dom ((F x)ᵀ * F x + s • ((B x)ᵀ * B x)) ((F' x)ᵀ * F' x))
    {i : ℕ} (hprev : earned i s (nuclear (weightedStack μ Y * root ht)) w R ≤
      nuclear (weightedStack ν F * root ht)^2) :
    earned (i+1) s (nuclear (weightedStack μ Y * root ht)) w R ≤
      nuclear (weightedStack ν F' * root ht)^2 := by
  have hh := h.on_law htr hl hc hz hr he hw hg he' he₀ hp hD hZ hB
  have hp' : 0 ≤ nuclear (weightedStack μ Y * root ht) := ScaleNuclear.nonneg _
  have hu := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh 2) hs
  refine le_trans ?_ (energy_step (root ht) hs hstep)
  unfold earned at *
  rw [Nat.cast_add,Nat.cast_one]
  linarith only [hu,hprev]

theorem doubling {T : ℕ} {h L M : ℝ} (ht : 0 < T) (hh : 0 ≤ h) (hr : 0 < R)
    (hL : 0 ≤ L) (hM : 0 ≤ M) (hd : 8*R ≤ w*√h)
    (he : earned T (h/T) L w R ≤ M^2) : 2 * L ≤ M := by
  have hn : 0 < (T:ℝ) := by positivity
  rw [earned,mul_div_cancel₀ _ hn.ne'] at he
  have hs : √h*(L*(w/(4*R))) ≤ M := by
    apply le_of_sq_le_sq _ hM
    rwa [mul_pow,sq_sqrt hh]
  refine le_trans ?_ hs
  rw [← mul_div_assoc,← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hd hL]

end LogRank.TangentSeed
end

-- LogRank.TangentClip.Physical
noncomputable section
namespace LogRank.TangentClip
open Entropy PowersEntropy SongZhang SongZhang.Gram ScaleModel ScaleFock ScaleAlgebra CubeJets
open TangentSeed TangentFock TangentSpan TangentQuantum TangentArray TangentBudget TangentPoint ScaleTransfer
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X U V I J Y : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype I]
    [Fintype J] [Fintype Y] {μ ν ρ η : Law X} {y : X → Y → ℝ} {Z : X → U × Y → ℝ}
    {A : Matrix (X × U) X ℝ} {p : Plan} {K C₀ C : ℝ} {D L₀ L B H J' : ℕ}

variable {M : Matrix (I × V) Y ℝ} {F : X → Matrix I V ℝ} {d : ℝ}

def test (M : Matrix (I × V) Y ℝ) (Z : X → U × Y → ℝ) (x : X) :=
  unroll (onMark U M *ᵥ Z x)

def payoff (M : Matrix (I × V) Y ℝ) (Z : X → U × Y → ℝ) (F : X → Matrix I V ℝ)
    (N : Mat V) (A : Matrix (X × U) X ℝ) (x : X) :=
  ip (test M Z x * N) (forward A F x)

omit [Fintype X] in
lemma test_norm (hi : ∀ v, Mᵀ *ᵥ (M *ᵥ v) = v) (Z : X → U × Y → ℝ) (x : X) :
    fnorm (test M Z x) = vnorm (Z x) := by
  rw [test,unroll_norm,mark_norm hi]

lemma test_observable (h : Small M) (Z : X → U × Y → ℝ) (ν : Law X) :
    Observable ν Z 1 (fun x => coords (test M Z x)) := by
  refine ⟨_,(Op.push (Equiv.prodAssoc U I V).symm.injective).on_left
    (Op.of_small (mark_small U h)),fun x _ => ?_⟩
  rw [← mulVec_mulVec,associate]
  rfl

variable (hi : ∀ v, Mᵀ *ᵥ (M *ᵥ v) = v)
    (hy : ∀ x, 0 < ρ x → coords (F x) = (2:ℝ) • (M *ᵥ y x))
    (hs : Supported ρ A)
include hy hs

omit [Fintype V] [Fintype I] in
lemma expanded (x : X) :
    pack (forward A F x) = (2:ℝ) • (onMark U M *ᵥ action A y x) :=
  hs.image hy x

include hi in
lemma forward_norm (x : X) : fnorm (forward A F x) = 2 * vnorm (action A y x) := by
  rw [← packed_norm,expanded hy hs,vnorm_scale,mark_norm hi,abs_of_pos (by norm_num : (0:ℝ) < 2)]

include hi in
lemma pairing_eq (Z : X → U × Y → ℝ) (x : X) :
    ip (test M Z x) (forward A F x) = 2 * (Z x ⬝ᵥ action A y x) := by
  rw [← packed_dot,expanded hy hs,dotProduct_smul,test,pack_unroll,mark_dot hi,smul_eq_mul]

include hi in
lemma mean_sq (hr : rms η (action A y) ≤ 3*p.G₀/2) :
    η.E (fun x => fnorm (forward A F x)^2) ≤ (3*p.G₀)^2 := by
  simp only [forward_norm hi hy hs,mul_pow,Law.E_mul_left,← rms_sq]
  have ht := pow_le_pow_left₀ (rms_nn _ _) hr 2
  linarith only [ht]

lemma right_growth (hm : Small M) {N : Mat V} (hn : Small N) (hr : Shift ρ η d)
    (hg : Growth p η A y) :
    rms η (action A (fun x => coords (F x * N))) ≤
      p.G₀ * rms η (fun x => coords (F x * N)) + 2*p.ε := by
  have hc : Small ((1 : Mat I) ⊗ₖ Nᵀ) := small_kron (Op.one I).small hn.transpose
  apply relative hg hs hr (hc.comp hm)
  intro x hx
  rw [← coords_right,hy x hx,mulVec_smul,mulVec_mulVec]

end LogRank.TangentClip
end

-- LogRank.TangentClip.Loss
noncomputable section
namespace LogRank.TangentClip
open Entropy PowersEntropy SongZhang SongZhang.Gram ScaleModel ScaleFock ScaleAlgebra CubeJets
open TangentSeed TangentFock TangentSpan TangentQuantum TangentArray TangentBudget TangentPoint ScaleTransfer
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X U V I J Y : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype I]
    [Fintype J] [Fintype Y] {μ ν ρ η : Law X} {y : X → Y → ℝ} {Z : X → U × Y → ℝ}
    {A : Matrix (X × U) X ℝ} {p : Plan} {K C₀ C : ℝ} {D L₀ L B H J' : ℕ}

variable {M : Matrix (I × V) Y ℝ} {F : X → Matrix I V ℝ} {d : ℝ}

open CubePower
variable [DecidableEq V] {Ω : State V} {N : Mat V}

lemma pairing_split (N : Mat V) (hn : Nᵀ = N) (Z D : Matrix I V ℝ) :
    ip Z D - ip (Z*N) D = ip Z (D * (1-N)) := by
  rw [Matrix.mul_sub,Matrix.mul_one,ip_sub_right]
  congr 1
  rw [ip,ip,transpose_mul,hn,Matrix.mul_assoc,trace_mul_comm,Matrix.mul_assoc]

lemma pairing_difference (hn : Nᵀ = N) (M : Matrix (I × V) Y ℝ)
    (Z : X → U × Y → ℝ) (F : X → Matrix I V ℝ) (A : Matrix (X × U) X ℝ) (x : X) :
    ip (test M Z x) (forward A F x) - payoff M Z F N A x =
      pack (test M Z x) ⬝ᵥ action A (fun t => coords (F t * (1-N))) x := by
  rw [payoff,pairing_split _ hn,← forward_right,← packed_dot,forward_pack]

variable (q : Checks p K C₀ C D L₀ L B H J')
    (hc : Certificate ν (test M Z) Ω p.R N)
    (hf : Dom (physical μ F) Ω.A) (hF : Stable μ η F p.εcov)
include q hc hf hF

lemma small_error :
    rms η (fun x => coords (F x * (1-N))) ≤ p.w/(4*p.G₀) := by
  have hg := q.G₀_pos
  have hw := q.w_pos
  rw [rms]
  simp only [coords_norm]
  exact Real.sqrt_le_iff.mpr ⟨by positivity,(hc.clip_loss hf hF).trans q.clip⟩

lemma clipped_action (hm : Small M) (hs : Supported ρ A) (hr : Shift ρ η d)
    (hy : ∀ x, 0 < ρ x → coords (F x) = (2:ℝ) • (M *ᵥ y x))
    (hg : Growth p η A y) :
    rms η (action A (fun t => coords (F t * (1-N)))) ≤ p.w/2 := by
  have hh := right_growth hy hs hm (effect_norm (TangentStates.complement hc.effect)) hr hg
  have he := mul_le_mul_of_nonneg_left (small_error q hc hf hF) q.G₀_pos.le
  rw [show p.G₀ * (p.w/(4*p.G₀)) = p.w/4 by have := q.G₀_pos; field_simp] at he
  linarith only [he,hh,q.ε_le]

lemma clipping (hm : Small M) (hs : Supported ρ A) (hr : Shift ρ η d)
    (hy : ∀ x, 0 < ρ x → coords (F x) = (2:ℝ) • (M *ᵥ y x))
    (hg : Growth p η A y)
    (hz : ∀ x, 0 < η x → fnorm (test M Z x) ≤ 1) :
    η.E (fun x => ip (test M Z x) (forward A F x)) - η.E (payoff M Z F N A) ≤ p.w/2 := by
  have hn : Nᵀ = N := symm_of_psd hc.effect.1
  rw [← Law.E_sub]
  simp only [pairing_difference hn]
  have ht : rms η (fun x => pack (test M Z x)) ≤ 1 := by
    apply rms_le zero_le_one
    intro x hx
    rw [packed_norm]
    exact hz x hx
  refine (le_abs_self _).trans ((rms_cs _ _ _).trans ?_)
  exact (mul_le_mul ht (clipped_action q hc hf hF hm hs hr hy hg) (rms_nn _ _)
    zero_le_one).trans_eq (one_mul _)

end LogRank.TangentClip
end

-- LogRank.TangentClip.Main
noncomputable section
namespace LogRank.TangentClip
open Entropy PowersEntropy SongZhang SongZhang.Gram ScaleModel ScaleFock ScaleAlgebra CubeJets
open TangentSeed TangentFock TangentSpan TangentQuantum TangentArray TangentBudget TangentPoint ScaleTransfer
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X U V I J Y : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype I]
    [Fintype J] [Fintype Y] {μ ν ρ η : Law X} {y : X → Y → ℝ} {Z : X → U × Y → ℝ}
    {A : Matrix (X × U) X ℝ} {p : Plan} {K C₀ C : ℝ} {D L₀ L B H J' : ℕ}

variable {M : Matrix (I × V) Y ℝ} {F : X → Matrix I V ℝ} {d : ℝ}

open CubePower
variable [DecidableEq V] {Ω : State V} {N : Mat V}

open TangentCoarse (rate gain)

theorem pairing (q : Checks p K C₀ C D L₀ L B H J')
    (hi : ∀ v, Mᵀ *ᵥ (M *ᵥ v) = v) (hm : Small M)
    (hy : ∀ x, 0 < ρ x → coords (F x) = (2:ℝ) • (M *ᵥ y x))
    (hz : Bdd ρ Z 1)
    (hc : Certificate ν (test M Z) Ω p.R N)
    (hf : Dom (physical μ F) Ω.A)
    (hF : ∀ η, Change ρ η (K^(2*rate)) → Stable μ η F p.εcov) :
    Pairing p K B ρ y Z (payoff M Z F N) := by
  intro η A hr hs hg ha hu
  have ht : ∀ x, 0 < η x → fnorm (test M Z x) ≤ 1 := by
    intro x hx
    rw [test_norm hi]
    exact hz.shift hr x hx
  constructor
  · have hl := clipping q hc hf (hF η hr) hm hs hr hy hu ht
    simp only [pairing_eq hi hy hs,Law.E_mul_left] at hl
    linarith only [hl,hg,q.gain,q.w_pos]
  refine le_trans (η.E_mono ?_) (mean_sq hi hy hs ha)
  intro x hx
  rw [← sq_abs]
  apply pow_le_pow_left₀ (abs_nonneg _)
  refine (ip_bound _ _).trans ?_
  exact (mul_le_mul_of_nonneg_right ((hc.bounded x).trans (ht x hx)) (fnorm_nn _)).trans_eq
    (one_mul _)

omit [DecidableEq V] in
lemma physical_bound
    (hi : ∀ v, Mᵀ *ᵥ (M *ᵥ v) = v)
    (hy : ∀ x, 0 < ρ x → coords (F x) = (2:ℝ) • (M *ᵥ y x))
    (hs : Supported ρ A) {x : X} (ha : vnorm (action A y x) ≤ p.G/2) :
    fnorm (forward A F x) ≤ p.G := by
  rw [forward_norm hi hy hs]
  linarith only [ha]

end LogRank.TangentClip
end

-- LogRank.TangentFront.Metric
noncomputable section
namespace LogRank.TangentFront
open Entropy PowersEntropy SongZhang SongZhang.Gram CubePower ScaleNuclear CubeJets ScaleAlgebra TangentAlgebra
open TangentSeed TangentFock ScaleModel ScaleTransfer ScaleBalance
open Matrix Finset Real
open scoped Classical Matrix Kronecker ComplexOrder

variable {X I V W : Type} [Fintype X] [Fintype I] [Fintype V] [Fintype W]
  {μ : Law X} {n : ℕ} {f : X → Matrix (Mono W n) V ℝ}

omit [Fintype V] in
lemma basis_stack_gram (μ : Law X) (f : X → Matrix (Mono W n) V ℝ) :
    (weightedStack μ (fun x => basis W n * f x))ᵀ *
        weightedStack μ (fun x => basis W n * f x) =
      (weightedStack μ f)ᵀ * weightedStack μ f := by
  rw [weightedStack_gram,weightedStack_gram]
  congr 1
  funext x
  rw [transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (basis W n)ᵀ,
    basis_gram,Matrix.one_mul]

lemma basis_stack_nuclear (μ : Law X) (f : X → Matrix (Mono W n) V ℝ) (A : Mat V) :
    nuclear (weightedStack μ (fun x => basis W n * f x) * A) =
      nuclear (weightedStack μ f * A) := by
  simpa only [transpose_transpose] using product_eq (basis_stack_gram μ f) Aᵀ

variable [DecidableEq V] {s : I → V → ℝ} {μ₀ : Law I}
    {P : Mat (V × V)} {H M η κ ζ : ℝ}

theorem prepare (hn : 1 ≤ n) (hr : Relative μ₀ s M η)
    (htr : (second μ₀ s).trace ≤ 4)
    (hh : 1 ≤ H) (hf : ∀ x, 0 < μ x → fnorm (f x) ≤ H)
    (hl : 1/2 ≤ nuclear (weightedStack μ f * root (second_psd μ₀ s)))
    (he : H^2 * η ≤ residualGain n M * (1/2)^2)
    (hp : Pᵀ = P) (hd : fnorm (doubleSample μ₀ s) ≤ 9)
    (hk : fnorm (doubleSample μ₀ s - doubleSample μ₀ s * P) ≤ κ)
    (hz : ∀ x, 0 < μ x → fnorm (bad P (f x)) ≤ ζ)
    (hb : 9*ζ + productBound n * H^2 * κ ≤ residualGain n M * (1/2)^2) :
    ∃ p A Ω, Metric (weightedStack μ f) (second_psd μ₀ s) p A Ω ∧
      residualGain n M ^ 2/4 < μ.E (fun x => fnorm (center μ (fun t => f t*A) x)^2) := by
  have hs : ∀ x, 0 < μ x → ScaleAlgebra.Symmetric (basis W n * f x) :=
    fun x _ => basis_symmetric (f x)
  have hh' : ∀ x, 0 < μ x → fnorm (basis W n * f x) ≤ H :=
    fun x hx => (basis_norm _).trans_le (hf x hx)
  have hl' : 1/2 ≤ TangentResidual.pairing μ₀ s μ (fun x => basis W n * f x) := by
    rw [TangentResidual.pairing,basis_stack_nuclear]
    exact hl
  have hz' : ∀ x, 0 < μ x → fnorm (square (basis W n * f x) * P) ≤ ζ := by
    intro x hx
    rw [square_basis,Matrix.mul_assoc,basis_norm]
    exact hz x hx
  obtain ⟨p,A,Ω,h,hv⟩ := TangentSeed.prepare hn hr htr hs hh hh' hl' he hp hd hk hz' hb
  have hdom := h.dom
  rw [transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc
    (weightedStack μ (fun x => basis W n * f x))ᵀ,basis_stack_gram,
    Matrix.mul_assoc,← Matrix.mul_assoc Aᵀ,← transpose_mul] at hdom
  refine ⟨p,A,Ω,⟨h.lower,?_,?_,h.bounded,hdom,h.exactness⟩,?_⟩
  · rw [← basis_stack_nuclear]
    exact h.first
  · rw [← basis_stack_nuclear]
    exact h.second
  simpa only [center,Matrix.mul_assoc,mul_matMean,← Matrix.mul_sub,basis_norm] using hv

end LogRank.TangentFront
end

-- LogRank.TangentShift.Spec
noncomputable section
namespace LogRank.TangentShift
open Entropy PowersEntropy SongZhang SongZhang.Gram ScaleModel ScaleTransfer ScaleAlgebra ScaleNuclear CubeJets
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

def NuclearChange : Prop :=
  ∀ {X V : Type} [Fintype X] [Fintype V] {μ ν : Law X}
    {K a σ : ℝ} {v : X → V → ℝ}, 2 ≤ K → 0 < σ → σ ≤ a → a ≤ 1 →
    10^6/σ ≤ log K → Scalar μ K a v → Bdd μ v 1 → Change μ ν (K^(a-σ)) →
    nuclear (second ν v - second μ v) ≤ 2*K^(-σ/3)

def EntropyChange : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] {ρ η : State I} {t : ℝ},
    nuclear (ρ.A - η.A) ≤ t → 0 ≤ t → t ≤ 1 →
    |ρ.H - η.H| ≤ 4 + 4*t*log (Fintype.card I : ℝ)

def NormalizedScalar : Prop :=
  ∀ {X V U : Type} [Fintype X] [Fintype V] [Fintype U] {μ ν : Law X}
    {K a σ : ℝ} {v : X → V → ℝ} {A : Matrix U V ℝ} {z : X → U → ℝ},
    2 ≤ K → 0 < σ → σ ≤ a → a ≤ 1 → 10^6/σ ≤ log K →
    Scalar μ K a v → Bdd μ v 1 → Change μ ν 1 → Op A 1 →
    (∀ x, 0 < ν x → K^(-σ/20) ≤ vnorm (A *ᵥ v x)) →
    (∀ x, 0 < ν x → z x = (vnorm (A *ᵥ v x))⁻¹ • (A *ᵥ v x)) →
    Scalar ν K (a-σ) z

end LogRank.TangentShift
end

-- LogRank.TangentStates.Approximate
noncomputable section
namespace LogRank.TangentStates
open Entropy PowersEntropy SongZhang SongZhang.Gram CubePower Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {ι : Type} [Fintype ι] [DecidableEq ι] {R Z : State ι} {M α : ℝ}

lemma Rare.order (h : Rare R Z M α) (hM : 1 ≤ M) :
    ∃ A : Mat ι, A.PosSemidef ∧ A.trace ≤ M^(-α) ∧ Dom R.A (M • Z.A + A) := by
  have hm : 0 < M := by linarith
  refine ScaleCuts.order_of_trace R.psd Z.psd hm.le ?_
  intro T ht
  have hw : Contractive (Tᵀ * T) := by
    apply of_dom_one (gram_psd T)
    intro v
    rw [quad_gram,quad_one]
    exact ht v
  by_cases hh : (Tᵀ*T*Z.A).trace ≤ 1/M
  · exact (h _ hw hh).trans (le_add_of_nonneg_left
      (mul_nonneg hm.le (psd_pair hw.1 Z.psd)))
  · have h₁ := (Dom.of_psd hw.2).pair R.psd
    rw [one_mul,R.tr] at h₁
    have h₂ := (div_lt_iff₀ hm).mp (not_le.mp hh)
    linarith only [h₁,h₂,rpow_pos_of_pos hm (-α)]

theorem Rare.approximate (h : Rare R Z M α) (hM : 1 ≤ M) :
    ∃ T : Mat ι, Small T ∧ hs2 (root R.psd - T * (√M • root Z.psd)) ≤ M^(-α) := by
  obtain ⟨A,ha,htr,hd⟩ := h.order hM
  have hm : 0 ≤ M := by linarith
  have hb := (Z.psd.smul hm).add ha
  let B := root hb
  let P := √M • root Z.psd
  have hs : Bᵀ = B := root_symm _
  have hx : B*B = M • Z.A + A := root_mul _
  have hp : P.PosSemidef := (root_psd _).smul (sqrt_nonneg _)
  have hy : P*P = M • Z.A := by
    unfold P
    rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_self_sqrt hm,root_mul]
  have he : hs2 (B-P) ≤ M^(-α) := by
    refine (ScaleNuclear.ps_test (root_psd hb) hp).trans ?_
    rw [show root hb * root hb = _ from root_mul hb,hy,add_sub_cancel_left,
      ScaleNuclear.psd_eq ha]
    exact htr
  have hh : Dom (root R.psd * (root R.psd)ᵀ) (B * Bᵀ) := by
    rw [root_symm,root_mul,hs,hx]
    exact hd
  obtain ⟨heq,ht⟩ := factor hh
  refine ⟨_,ht.transpose,?_⟩
  have hu := congrArg Matrix.transpose heq
  rw [transpose_mul,hs,root_symm] at hu
  have hz := ht.transpose.hs_left (B-P)
  rw [Matrix.mul_sub,hu] at hz
  exact hz.trans he

end LogRank.TangentStates
end

-- LogRank.TangentStates.Mixed
noncomputable section
namespace LogRank.TangentStates
open Entropy PowersEntropy SongZhang SongZhang.Gram CubePower Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {ι : Type} [Fintype ι] [DecidableEq ι] {R Z : State ι} {M α : ℝ}

lemma axes_small (R : State ι) : Small R.U := by
  intro v
  rw [← quad_gram,R.U_left,quad_one]

lemma col_l2 {V : Mat ι} (h : Small V) (i : ι) : ∑ j, V i j ^ 2 ≤ 1 := by
  have hv := h.transpose (Pi.single i 1)
  simpa [dotProduct,Matrix.mulVec_single,Matrix.col,Pi.single_apply,sq] using hv

def residue (R Z : State ι) (M : ℝ) (V : Mat ι) : Mat ι := Matrix.of fun i j =>
  √(R.eigen i) * overlap R Z i j - √M * V i j * √(Z.eigen j)

lemma root_act (R : State ι) :
    root R.psd * R.U = R.U * diagonal (fun i => √(R.eigen i)) :=
  (frame R.psd.isHermitian).op_act _

lemma act_root (R : State ι) :
    R.Uᵀ * root R.psd = diagonal (fun i => √(R.eigen i)) * R.Uᵀ :=
  (frame R.psd.isHermitian).act_op _

lemma residue_eq (R Z : State ι) (M : ℝ) (T : Mat ι) :
    residue R Z M (R.Uᵀ * T * Z.U) = R.Uᵀ * (root R.psd - T * (√M • root Z.psd)) * Z.U := by
  rw [Matrix.mul_sub,Matrix.sub_mul,act_root,Matrix.mul_assoc (diagonal _),
    ← Matrix.mul_assoc R.Uᵀ T,Matrix.mul_assoc _ (√M • _),Matrix.smul_mul,root_act,
    Matrix.mul_smul,← Matrix.mul_assoc _ Z.U (diagonal _)]
  ext i j
  rw [residue,of_apply,Matrix.sub_apply,Matrix.diagonal_mul,Matrix.smul_apply,Matrix.mul_diagonal,
    smul_eq_mul,overlap,mul_assoc]

lemma Rare.residue (h : Rare R Z M α) (hM : 1 ≤ M) :
    ∃ V : Mat ι, Small V ∧ hs2 (TangentStates.residue R Z M V) ≤ M^(-α) := by
  obtain ⟨T,ht,he⟩ := h.approximate hM
  refine ⟨_,((axes_small R).transpose.comp ht).comp (axes_small Z),?_⟩
  rw [residue_eq,hs2_right Z.U_right,hs2_left (by rw [transpose_transpose,R.U_right])]
  exact he

end LogRank.TangentStates
end

-- LogRank.TangentStates.Tail
noncomputable section
namespace LogRank.TangentStates
open Entropy PowersEntropy SongZhang SongZhang.Gram CubePower Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {ι : Type} [Fintype ι] [DecidableEq ι] {R Z : State ι} {M α : ℝ}

lemma tail_term (x y p v : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hm : 0 < M) :
    (if M^2*y < x then x*p^2 else 0) ≤
      2 * ((√x*p - √M*v*√y)^2) + 2/M * x * v^2 := by
  split
  · next h =>
    have h₁ : (√M*v*√y)^2 ≤ 1/M * x * v^2 := by
      rw [mul_pow,mul_pow,sq_sqrt hy,sq_sqrt hm.le]
      have hv : M*y ≤ 1/M*x := by
        rw [one_div,inv_mul_eq_div,le_div_iff₀ hm]
        linarith
      linarith only [mul_le_mul_of_nonneg_right hv (sq_nonneg v)]
    have he : (√x*p)^2 = x*p^2 := by rw [mul_pow,sq_sqrt hx]
    linarith only [he,h₁,sq_nonneg (√x*p - 2*(√M*v*√y)),
      show 2/M*x*v^2 = 2*(1/M*x*v^2) by ring]
  · positivity

lemma rows_weight {V : Mat ι} (hv : Small V) (R : State ι) (hm : 0 < M) :
    (∑ i, ∑ j, 2/M * R.eigen i * (V i j)^2) ≤ 2/M := by
  simp_rw [← mul_sum]
  calc
    _ ≤ ∑ i, 2/M * R.eigen i :=
      sum_le_sum fun i _ => mul_le_of_le_one_right
        (mul_nonneg (by positivity) (R.eigen_nonneg _)) (col_l2 hv i)
    _ = _ := by rw [← mul_sum,R.eigen_sum,mul_one]

theorem Rare.tail (h : Rare R Z M α) (hM : 1 ≤ M) :
    TangentStates.tail R Z (M^2) ≤ 2*M^(-α) + 2/M := by
  have hm : 0 < M := by linarith
  obtain ⟨V,hv,he⟩ := h.residue hM
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2))
    (rows_weight hv R hm))
  simp only [TangentStates.tail,hs2,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => tail_term _ _ _ _
    (R.eigen_nonneg i) (Z.eigen_nonneg j) hm

end LogRank.TangentStates
end

-- LogRank.TangentStates.Reciprocal
noncomputable section
namespace LogRank.TangentStates
open Entropy PowersEntropy SongZhang SongZhang.Gram CubePower Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleAlgebra

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {A B : Mat ι}

def recRoot (h : A.PosSemidef) : Mat ι :=
  (frame h.isHermitian).op (fun i => (√(h.isHermitian.eigenvalues i))⁻¹)

lemma recRoot_psd (h : A.PosSemidef) : (recRoot h).PosSemidef :=
  Frame.op_psd _ fun _ => inv_nonneg.mpr (sqrt_nonneg _)

lemma recRoot_sq (h : A.PosSemidef) : recRoot h * recRoot h = pinv h := by
  rw [recRoot,Frame.op_mul,pinv]
  exact congrArg _ (funext fun i => by rw [← mul_inv,mul_self_sqrt (spectral_nn h i)])

lemma recRoot_low (h : A.PosSemidef) : Dom (recRoot h * A * recRoot h) 1 := by
  let e := frame h.isHermitian
  have hx : e.op h.isHermitian.eigenvalues = A := spectral _
  suffices Dom (recRoot h * e.op h.isHermitian.eigenvalues * recRoot h) 1 by rwa [hx] at this
  ·
      unfold recRoot
      rw [Frame.op_mul,Frame.op_mul,← e.op_one]
      apply e.op_dom
      intro i
      generalize ht : h.isHermitian.eigenvalues i = z
      have hz := spectral_nn h i
      rw [ht] at hz
      rcases hz.eq_or_lt with he|hp
      · simp [← he]
      rw [mul_assoc,← mul_assoc, mul_right_comm,← mul_inv,mul_self_sqrt hz,inv_mul_cancel₀ hp.ne']

lemma pinv_unique (ha : A.PosSemidef) (he : A*B = B*A)
    (h₁ : A * B * A = A) (h₂ : B * A * B = B) : pinv ha = B := by
  let P := pinv ha
  have hp : A*P = P*A := pinv_comm ha
  have hu : A*P = A*B := by
    calc
      _ = (A*B*A)*P := by rw [h₁]
      _ = B*(A*P*A) := by
        rw [he]
        simp only [Matrix.mul_assoc]
        rw [← hp]
      _ = _ := by rw [show A*P*A = A from pinv_right ha,he]
  calc
    _ = P*A*P := (pinv_left ha).symm
    _ = P*A*B := by rw [Matrix.mul_assoc,hu,Matrix.mul_assoc]
    _ = B := by rw [← hp,hu,he,h₂]

lemma recRoot_tensor (ha : A.PosSemidef) {C : Mat κ} (hc : C.PosSemidef) :
    recRoot (kron_psd ha hc) = recRoot ha ⊗ₖ recRoot hc := by
  apply square_unique (recRoot_psd _) (kron_psd (recRoot_psd _) (recRoot_psd _))
  rw [← mul_kronecker_mul,recRoot_sq,recRoot_sq,recRoot_sq]
  apply pinv_unique
  · rw [← mul_kronecker_mul,← mul_kronecker_mul,pinv_comm,pinv_comm hc]
  · rw [← mul_kronecker_mul,← mul_kronecker_mul,pinv_right,pinv_right]
  · rw [← mul_kronecker_mul,← mul_kronecker_mul,pinv_left,pinv_left]

end LogRank.TangentStates
end

-- LogRank.TangentStates.Marginal
noncomputable section
namespace LogRank.TangentStates
open Entropy PowersEntropy SongZhang SongZhang.Gram CubePower Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleAlgebra CubeJets
variable {X ι κ : Type} [Fintype X] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ] {μ : Law X}

omit [DecidableEq ι] in
lemma signal_entry (a : Signal μ ι) (i j : ι) :
    a.ensemble.state.A i j = μ.E (fun x => a.v x i * a.v x j) := by
  simp only [Signal.ensemble,Ensemble.state,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    projector,vecMulVec_apply,Law.E]

omit [DecidableEq ι] [DecidableEq κ] in
theorem reference_eq (a : Signal μ ι) (b : Signal μ κ) :
    (a.independent b).ensemble.state.A = a.ensemble.state.A ⊗ₖ b.ensemble.state.A := by
  ext i j
  rw [signal_entry,kron_entry,signal_entry,signal_entry]
  change (μ.samples Bool).E (fun ω =>
    a.v (ω true) i.1 * b.v (ω false) i.2 * (a.v (ω true) j.1 * b.v (ω false) j.2)) = _
  rw [samples_bool μ (fun x z => a.v x i.1*b.v z i.2 * (a.v x j.1*b.v z j.2)),
    ← μ.E_mul_left]
  refine μ.E_congr fun z _ => ?_
  rw [← μ.E_mul_right]
  exact μ.E_congr fun _ _ => by ring

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
lemma pair_projector (v : ι → ℝ) (w : κ → ℝ) :
    projector (pairVec v w) = projector v ⊗ₖ projector w := by
  ext i j
  simp only [kron_entry,projector,vecMulVec_apply,pairVec]
  ring

omit [DecidableEq κ] in
theorem marginal_dom (a : Signal μ ι) (b : Signal μ κ) :
    Dom (a.prod b).ensemble.state.A ((1:Mat ι) ⊗ₖ b.ensemble.state.A) := by
  have he : (1:Mat ι) ⊗ₖ b.ensemble.state.A =
      average μ (fun x => (1:Mat ι) ⊗ₖ projector (b.v x)) := by
    ext i j
    rw [kron_entry,signal_entry]
    simp only [average,Law.E,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,kron_entry,
      projector,vecMulVec_apply,Finset.mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [he]
  intro v
  change quad (average μ (fun x => projector (pairVec (a.v x) (b.v x)))) v ≤ _
  rw [quad_average,quad_average]
  refine μ.E_mono fun x hx => ?_
  rw [pair_projector]
  have hv : Dom (projector (a.v x)) 1 := by
    intro w
    rw [quad_projector,quad_one]
    simpa only [a.unit x hx,one_mul] using dot_cs (a.v x) w
  exact kron_dom (posSemidef_projector _) (posSemidef_projector _) PosSemidef.one
    (posSemidef_projector _) hv (Dom.refl _) v

omit [DecidableEq ι] in
theorem first_trace (a : Signal μ ι) (b : Signal μ κ) (T : Mat ι) :
    ((T ⊗ₖ (1:Mat κ)) * (a.prod b).ensemble.state.A).trace =
      (T * a.ensemble.state.A).trace := by
  rw [← (a.prod b).ensemble.mean_test,← a.ensemble.mean_test]
  refine μ.E_congr fun x hx => ?_
  change quad (T ⊗ₖ (1:Mat κ)) (pairVec (a.v x) (b.v x)) = quad T (a.v x)
  rw [quad,kron_pair,one_mulVec,pair_dot_full,b.unit x hx,mul_one]
  rfl

end LogRank.TangentStates
end

-- LogRank.TangentStates.Cauchy
noncomputable section
namespace LogRank.TangentStates
open Entropy PowersEntropy SongZhang SongZhang.Gram CubePower Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleAlgebra CubeJets
variable {X ι κ : Type} [Fintype X] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ] {μ : Law X}

def leftFactor (a : Signal μ ι) (κ : Type) [DecidableEq κ] :=
  recRoot a.ensemble.state.psd ⊗ₖ (1 : Mat κ)

def rightFactor (ι : Type) [DecidableEq ι] (b : Signal μ κ) :=
  (1 : Mat ι) ⊗ₖ recRoot b.ensemble.state.psd

theorem recRoot_prod (a : Signal μ ι) (b : Signal μ κ) :
    recRoot (a.independent b).ensemble.state.psd = rightFactor ι b * (leftFactor a κ)ᵀ := by
  unfold leftFactor rightFactor
  rw [kron_trans,transpose_one,symm_of_psd (recRoot_psd _),← mul_kronecker_mul,
    one_mul,mul_one,← recRoot_tensor]
  congr 1
  exact reference_eq a b

lemma first_cost (a : Signal μ ι) (b : Signal μ κ) :
    hs2 (root (a.prod b).ensemble.state.psd * leftFactor a κ) ≤ (Fintype.card ι : ℝ) := by
  rw [hs2_tr,transpose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ (root _)ᵀ,root_gram,
    trace_mul_cycle,leftFactor,kron_trans,transpose_one,symm_of_psd (recRoot_psd _),
    ← mul_kronecker_mul,one_mul,first_trace]
  have ht := (recRoot_low a.ensemble.state.psd).trace_le
  rwa [trace_mul_cycle,trace_one] at ht

lemma second_small (a : Signal μ ι) (b : Signal μ κ) :
    Small (root (a.prod b).ensemble.state.psd * rightFactor ι b) := by
  let C := recRoot b.ensemble.state.psd
  have hp := recRoot_psd b.ensemble.state.psd
  have hc : Cᵀ = C := symm_of_psd hp
  have ha := (marginal_dom a b).compress (rightFactor ι b)
  have hh : Dom ((rightFactor ι b)ᵀ * (a.prod b).ensemble.state.A * rightFactor ι b) 1 := by
    refine ha.trans ?_
    change Dom (((1:Mat ι) ⊗ₖ C)ᵀ * (1 ⊗ₖ b.ensemble.state.A) * (1 ⊗ₖ C)) 1
    rw [kron_trans,transpose_one,hc,← mul_kronecker_mul,← mul_kronecker_mul,one_mul,one_mul]
    have hb := psd_compress b.ensemble.state.psd C
    rw [hc] at hb
    simpa only [one_kronecker_one] using kron_dom (PosSemidef.one (n := ι)) hb
      PosSemidef.one PosSemidef.one (Dom.refl _) (recRoot_low b.ensemble.state.psd)
  intro v
  rw [← quad_gram,transpose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ (root _)ᵀ,root_gram,
    ← quad_one v]
  exact hh _

lemma second_cost (a : Signal μ ι) (b : Signal μ κ) :
    hs2 ((a.prod b).ensemble.state.A * rightFactor ι b) ≤ 1 := by
  have ht := (second_small a b).hs_right (root (a.prod b).ensemble.state.psd)
  rwa [← Matrix.mul_assoc,root_mul,hs2_tr (root _),root_gram,State.tr] at ht

end LogRank.TangentStates
end

-- LogRank.TangentStates.Moment
noncomputable section
namespace LogRank.TangentStates
open Entropy PowersEntropy SongZhang SongZhang.Gram CubePower Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {ι : Type} [Fintype ι] [DecidableEq ι] {R Z : State ι} {M α : ℝ}

lemma recRoot_quad (R Z : State ι) (i : ι) :
    quad (recRoot Z.psd) (R.U.col i) =
      ∑ j, (overlap R Z i j)^2 * (√(Z.eigen j))⁻¹ := by
  have hp : Z.Uᵀ * R.U = (R.Uᵀ * Z.U)ᵀ := by rw [transpose_mul,transpose_transpose]
  change quad (Z.U * diagonal (fun j => (√(Z.eigen j))⁻¹) * Z.Uᵀ) (R.U.col i) = _
  rw [← gram_entry,Matrix.mul_assoc R.Uᵀ,Matrix.mul_assoc _ Z.Uᵀ,hp,
    ← Matrix.mul_assoc R.Uᵀ,← Matrix.mul_assoc R.Uᵀ,Matrix.mul_apply]
  refine sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_diagonal,transpose_apply,overlap]
  ring

theorem moment_trace (R Z : State ι) :
    halfMoment R Z = (root R.psd * R.A * recRoot Z.psd).trace := by
  let e := frame R.psd.isHermitian
  have he : root R.psd * R.A = e.op (fun i => √(R.eigen i) * R.eigen i) := by
    calc
      _ = root R.psd * e.op R.eigen := by rw [show e.op R.eigen = R.A from R.spectral]
      _ = _ := e.op_mul _ _
  rw [he,trace_mul_comm,e.trace_op]
  refine sum_congr rfl fun i _ => ?_
  change _ = _ * quad (recRoot Z.psd) (R.U.col i)
  rw [recRoot_quad,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Real.sqrt_div (R.eigen_nonneg i)]
  ring

end LogRank.TangentStates
end

-- LogRank.TangentStates.Main
noncomputable section
namespace LogRank.TangentStates
open Entropy PowersEntropy SongZhang SongZhang.Gram CubePower Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X ι κ : Type} [Fintype X] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ] {μ : Law X}

theorem halfMoment_le (a : Signal μ ι) (b : Signal μ κ) :
    halfMoment (a.prod b).ensemble.state (a.independent b).ensemble.state ≤
      √(Fintype.card ι : ℝ) := by
  let R := (a.prod b).ensemble.state
  let P := root R.psd * leftFactor a κ
  let Q := R.A * rightFactor ι b
  have he : halfMoment R (a.independent b).ensemble.state = (Pᵀ * Q).trace := by
    unfold P Q
    rw [moment_trace,recRoot_prod,transpose_mul,root_symm,
      Matrix.mul_assoc (leftFactor a κ)ᵀ,trace_mul_comm (leftFactor a κ)ᵀ]
    simp only [Matrix.mul_assoc]
  rw [he]
  have h := (hs2_cs P Q).trans
    (mul_le_mul (first_cost a b) (second_cost a b) (hs2_nn _) (Nat.cast_nonneg _))
  rw [mul_one] at h
  exact Real.le_sqrt_of_sq_le h

end LogRank.TangentStates
end

-- LogRank.TangentStates.Ratio
noncomputable section
namespace LogRank.TangentStates
open Entropy PowersEntropy SongZhang SongZhang.Gram CubePower Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {ι : Type} [Fintype ι] [DecidableEq ι] {R Z : State ι} {t : ℝ}

def spectralLaw (R Z : State ι) : Law (ι × ι) where
  mass p := DPI.weight R Z p.1 p.2
  nn _ := DPI.weight_nn _ _ _ _
  total := by rw [Fintype.sum_prod_type]; exact DPI.weight_sum R Z

def score (R Z : State ι) (p : ι × ι) : ℝ := log (R.eigen p.1) - log (Z.eigen p.2)

lemma spectral_mass (i j : ι) :
    spectralLaw R Z (i,j) = R.eigen i * (overlap R Z i j)^2 := by
  change DPI.weight R Z i j = _
  rw [DPI.weight,DPI.overlap,overlap,← transpose_apply (Z.Uᵀ * R.U) i j,
    transpose_mul,transpose_transpose]

lemma score_mean (R Z : State ι) : (spectralLaw R Z).E (score R Z) = R.rel Z := by
  unfold score
  rw [Law.E_sub,State.rel_eq,← DPI.weighted_log_left R Z,← DPI.weighted_log_right]
  simp only [Law.E,Fintype.sum_prod_type,spectralLaw]

lemma score_exp (h : R.AC Z) (p : ι × ι) (hp : spectralLaw R Z p ≠ 0) :
    exp (score R Z p) = R.eigen p.1 / Z.eigen p.2 := by
  obtain ⟨hx,hy⟩ := DPI.weight_pos h hp
  rw [score,exp_sub,exp_log hx,exp_log hy]

lemma score_tail (h : R.AC Z) (t : ℝ) :
    (spectralLaw R Z).prob (fun p => t < score R Z p) = tail R Z (exp t) := by
  rw [Law.prob,Fintype.sum_prod_type,tail]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [← spectral_mass]
  by_cases hp : spectralLaw R Z (i,j) = 0
  · simp [hp]
  obtain ⟨_,hy⟩ := DPI.weight_pos h hp
  rw [← exp_lt_exp,score_exp h _ hp,lt_div_iff₀ hy]

lemma score_reverse (h : R.AC Z) :
    (spectralLaw R Z).E (fun p => exp (-score R Z p)) ≤ 1 := by
  rw [Law.E,Fintype.sum_prod_type,← DPI.weight_sum Z R,sum_comm]
  refine sum_le_sum fun j _ => sum_le_sum fun i _ => ?_
  by_cases hp : spectralLaw R Z (i,j) = 0
  · rw [hp,zero_mul]
    exact DPI.weight_nn _ _ _ _
  obtain ⟨hx,_⟩ := DPI.weight_pos h hp
  rw [exp_neg,score_exp h _ hp,inv_div,spectral_mass,DPI.weight]
  change R.eigen i * (overlap R Z i j)^2 * (Z.eigen j / R.eigen i) ≤
    Z.eigen j * (overlap R Z i j)^2
  exact le_of_eq (by field_simp)

lemma exp_markov {X : Type} [Fintype X] (μ : Law X) (f : X → ℝ) (t : ℝ) :
    μ.prob (fun x => t < f x) * exp t ≤ μ.E (fun x => exp (f x)) := by
  rw [Law.prob,sum_mul,Law.E]
  refine sum_le_sum fun x _ => ?_
  split
  · next h => exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr h.le) (μ.nn x)
  · rw [zero_mul]
    exact mul_nonneg (μ.nn x) (exp_pos _).le

theorem negative_tail (h : R.AC Z) (t : ℝ) :
    (spectralLaw R Z).prob (fun p => score R Z p < -t) ≤ exp (-t) := by
  have hh := (exp_markov (spectralLaw R Z) (fun p => -score R Z p) t).trans (score_reverse h)
  rw [exp_neg,← one_div,le_div_iff₀ (exp_pos _)]
  simpa only [lt_neg] using hh

lemma half_eq (h : R.AC Z) :
    (spectralLaw R Z).E (fun p => exp (score R Z p / 2)) = halfMoment R Z := by
  rw [Law.E,Fintype.sum_prod_type,halfMoment]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [← spectral_mass]
  by_cases hp : spectralLaw R Z (i,j) = 0
  · simp [hp]
  have he : √(exp (score R Z (i,j))) = exp (score R Z (i,j) / 2) := by
    rw [sqrt_eq_iff_mul_self_eq (exp_pos _).le (exp_pos _).le,← exp_add]
    congr 1
    ring
  rw [← he,score_exp h _ hp]

end LogRank.TangentStates
end

-- LogRank.TangentStates.Upper
noncomputable section
namespace LogRank.TangentStates
open Entropy PowersEntropy SongZhang SongZhang.Gram CubePower Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {D k : ℝ} {m : ℕ}

structure Input {X ι κ : Type} [Fintype X] [Fintype ι] [Fintype κ] [DecidableEq ι] {μ : Law X}
    (a : Signal μ ι) (b : Signal μ κ) (D k : ℝ) (m : ℕ) : Prop where
  dim : 1 ≤ D
  kp : 2 ≤ k
  copies : 1 ≤ m
  large : exponent D ≤ log k
  data : (Fintype.card ι : ℝ) ≤ k^D
  aux : (Fintype.card κ : ℝ) ≤ k^(D*m)
  cap : a.ensemble.Cap 2 1 k

lemma exponent_big (hd : 1 ≤ D) : 200 ≤ exponent D := by
  nlinarith only [exponent_large hd,hd,sq_nonneg D]

lemma deg_log (hm : 1 ≤ m) : 1/2 ≤ log (2*(m:ℝ)) :=
  two_log.1.trans (log_le_log (by norm_num)
    (by linarith [show (1:ℝ) ≤ m from Nat.one_le_cast.mpr hm]))

variable {X ι κ : Type} [Fintype X] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ] {μ : Law X}
 {a : Signal μ ι} {b : Signal μ κ}

theorem Input.far (h : Input a b D k m) {t : ℝ} (hf : k^(4*(D+1)) ≤ exp (t/2)) :
    (spectralLaw (a.prod b).ensemble.state (a.independent b).ensemble.state).prob
      (fun p => t < score (a.prod b).ensemble.state (a.independent b).ensemble.state p) ≤
      exp (-t/4) := by
  let R := (a.prod b).ensemble.state
  let Z := (a.independent b).ensemble.state
  have hc := exp_markov (spectralLaw R Z) (fun p => score R Z p / 2) (t/2)
  rw [half_eq (a.ac b)] at hc
  simp only [div_lt_div_iff_of_pos_right (by norm_num : (0:ℝ) < 2)] at hc
  apply le_of_mul_le_mul_right _ (exp_pos (t/2))
  refine hc.trans ((halfMoment_le a b).trans ?_)
  rw [← exp_add]
  apply sqrt_le_iff.mpr
  refine ⟨(exp_pos _).le,h.data.trans ?_⟩
  rw [sq,← exp_add,show -t/4+t/2+(-t/4+t/2) = t/2 by ring]
  exact (rpow_le_rpow_of_exponent_le (by linarith [h.kp]) (by linarith [h.dim] :
    D ≤ 4*(D+1))).trans hf

theorem Input.positive_tail (h : Input a b D k m) {t : ℝ}
    (ht : 2 * exponent D * log (2*(m:ℝ)) ≤ t) :
    (spectralLaw (a.prod b).ensemble.state (a.independent b).ensemble.state).prob
      (fun p => t < score (a.prod b).ensemble.state (a.independent b).ensemble.state p) ≤
      4 * exp (-50 * (t / exponent D)) := by
  have ha := exponent_big h.dim
  have ha' : 0 < exponent D := by linarith
  have ht' : 0 ≤ t := le_trans (mul_nonneg (by positivity)
    (by linarith [deg_log h.copies])) ht
  have h₁ : -t/4 ≤ -50 * (t / exponent D) := by
    rw [← mul_div_assoc,le_div_iff₀ ha']
    nlinarith only [mul_le_mul_of_nonneg_left ha ht']
  rcases le_total (k^(4*(D+1))) (exp (t/2)) with hf|hi
  · exact (h.far hf).trans ((exp_le_exp.mpr h₁).trans
      (le_mul_of_one_le_left (exp_pos _).le (by norm_num)))
  have h₂ : (2*(m:ℝ))^(exponent D) ≤ exp (t/2) := by
    have hm := h.copies
    rw [rpow_def_of_pos (by positivity),exp_le_exp]
    linarith only [ht]
  have hu := (comparison a b h.dim h.kp h.copies h.large h.data h.aux h.cap h₂ hi).tail
    (one_le_exp_iff.mpr (by positivity))
  rw [score_tail (a.ac b),show exp t = exp (t/2)^2 by rw [sq,← exp_add]; congr 1; ring]
  refine hu.trans ?_
  rw [rpow_def_of_pos (exp_pos _),log_exp,rate,div_eq_mul_inv 2 (exp (t/2)),← exp_neg,
    show t/2 * -(100/exponent D) = -50*(t/exponent D) by ring]
  linarith only [exp_le_exp.mpr ((by linarith only [ht'] : -(t/2) ≤ -t/4).trans h₁)]

end LogRank.TangentStates
end

-- LogRank.TangentStates.Dyadic
noncomputable section
namespace LogRank.TangentStates
open Entropy PowersEntropy SongZhang SongZhang.Gram CubePower Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

section
variable {X : Type} [Fintype X] {μ : Law X} {g : X → ℝ} {B : ℝ}

lemma cap_step (μ : Law X) (g : X → ℝ) (r : ℝ) :
    μ.E (fun x => min (g x) (2*r)) ≤
      μ.E (fun x => min (g x) r) + r * μ.prob (fun x => r < g x) := by
  rw [Law.prob_E,← Law.E_mul_left,← Law.E_add]
  apply μ.E_mono
  intro x _
  split
  · next hx =>
    rw [min_eq_right hx.le,mul_one,← two_mul]
    exact min_le_right _ _
  · next hx =>
    rw [mul_zero,add_zero,min_eq_left (le_of_not_gt hx)]
    exact min_le_left _ _

lemma capped (hb : 4 ≤ B) (ht : ∀ r, B ≤ r → μ.prob (fun x => r < g x) ≤ 4/r^2) (n : ℕ) :
    μ.E (fun x => min (g x) (2^n * B)) ≤ 2*B - 8/(2^n * B) := by
  have hp : 0 < B := by linarith
  induction n with
  | zero =>
    rw [pow_zero,one_mul]
    refine (μ.E_le_of_forall_le (b := B) (fun _ _ => min_le_right _ _)).trans ?_
    rw [le_sub_comm,div_le_iff₀ hp]
    nlinarith
  | succ n ih =>
    let r := (2:ℝ)^n * B
    have hr : B ≤ r := le_mul_of_one_le_left hp.le (one_le_pow₀ (by norm_num))
    have hp' := hp.trans_le hr
    rw [pow_succ',mul_assoc]
    refine (cap_step μ g r).trans ((add_le_add ih
      (mul_le_mul_of_nonneg_left (ht _ hr) hp'.le)).trans ?_)
    change 2*B - 8/r + r*(4/r^2) ≤ 2*B - 8/(2*r)
    exact le_of_eq (by field_simp; ring)

theorem dyadic (hb : 4 ≤ B) (ht : ∀ r, B ≤ r → μ.prob (fun x => r < g x) ≤ 4/r^2) :
    μ.E g ≤ 2*B := by
  obtain ⟨x,_⟩ := μ.exists_pos
  obtain ⟨y,_,h⟩ := Finset.exists_max_image univ g ⟨x,mem_univ _⟩
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (g y) (by norm_num : (1:ℝ) < 2)
  have he : μ.E g = μ.E (fun x => min (g x) (2^n * B)) := by
    exact μ.E_congr fun i _ => (min_eq_left ((h i (mem_univ i)).trans
      (hn.le.trans (le_mul_of_one_le_right (by positivity) (by linarith : 1 ≤ B))))).symm
  rw [he]
  have hp : 0 < B := by linarith
  exact (capped hb ht n).trans (sub_le_self _ (by positivity))

end

variable {X ι κ : Type} [Fintype X] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ] {μ : Law X}
 {a : Signal μ ι} {b : Signal μ κ} {D k : ℝ} {m : ℕ}

lemma degree_sq (hm : 1 ≤ m) : 4 ≤ (2*(m:ℝ))^2 := by
  nlinarith only [show (1:ℝ) ≤ m from Nat.one_le_cast.mpr hm]

theorem Input.fractional (h : Input a b D k m) :
    (spectralLaw (a.prod b).ensemble.state (a.independent b).ensemble.state).E
      (fun p => exp (score (a.prod b).ensemble.state (a.independent b).ensemble.state p / exponent D)) ≤
      2 * (2*(m:ℝ))^2 := by
  apply dyadic (degree_sq h.copies)
  intro r hr
  have hp : 0 < r := by linarith [degree_sq h.copies]
  have hd : 0 < exponent D := by linarith [exponent_big h.dim]
  have hm := h.copies
  have ht : 2 * exponent D * log (2*(m:ℝ)) ≤ log r * exponent D := by
    have hh := log_le_log (by positivity) hr
    rw [log_pow,Nat.cast_ofNat] at hh
    linarith only [mul_le_mul_of_nonneg_right hh hd.le]
  simp_rw [← log_lt_iff_lt_exp hp,lt_div_iff₀ hd]
  refine (h.positive_tail ht).trans ?_
  rw [mul_div_cancel_right₀ _ hd.ne',div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have he : (r^2)⁻¹ = exp (-(2*log r)) := by
    rw [exp_neg,two_mul,exp_add,exp_log hp,sq]
  rw [he,exp_le_exp]
  linarith [log_nonneg (by linarith [degree_sq h.copies] : 1 ≤ r)]

end LogRank.TangentStates
end

-- LogRank.TangentShift.Mean
noncomputable section
namespace LogRank.TangentShift
open Entropy PowersEntropy SongZhang SongZhang.Gram ScaleModel ScaleTransfer ScaleAlgebra ScaleNuclear CubeJets
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X V U : Type} [Fintype X] [Fintype V] [Fintype U] {μ ν : Law X}
  {K a σ : ℝ} {v : X → V → ℝ}

variable {g f h : X → ℝ} {L r t : ℝ}

def dev (μ : Law X) (g : X → ℝ) (x : X) := |g x - μ.E g|

lemma gaussian_dyadic {r : ℝ} (hr : 4 ≤ r) : exp 1 * (2 * exp (-(r^2))) ≤ 4/r^2 := by
  have hp : 0 < r := by linarith
  have he : 3*r^2 ≤ 2*exp (r^2) := by
    have hh := pow_le_pow_left₀ (by positivity : 0 ≤ r^2/2)
      (le_trans (le_add_of_nonneg_right zero_le_one) (add_one_le_exp _)) 2
    rw [sq (exp _),← exp_add,add_halves] at hh
    nlinarith only [hh,mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num) hr 2) (sq_nonneg r),sq_nonneg r]
  rw [exp_neg,← mul_assoc,← div_eq_mul_inv,div_le_div_iff₀ (exp_pos _) (by positivity)]
  nlinarith only [he,mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le (sq_nonneg r),sq_nonneg r]

lemma dev_tail (hg : Tails μ K a g) (hn : Change μ ν 1) (ht : 0 < t) :
    ν.prob (fun x => t < dev μ g x) ≤ exp 1 * (2 * exp (-(K^a) * t^2)) :=
  (hn.prob _).trans (mul_le_mul_of_nonneg_left (hg t ht) (exp_pos _).le)

lemma mean_dev (hk : 0 < K) (hg : Tails μ K a g) (hn : Change μ ν 1) :
    ν.E (dev μ g) ≤ 8/√(K^a) := by
  have hp : 0 < K^a := by positivity
  have hs := sqrt_pos_of_pos hp
  rw [le_div_iff₀ hs,mul_comm,← Law.E_mul_left,show (8:ℝ) = 2*4 by norm_num]
  apply TangentStates.dyadic (by norm_num)
  intro r hr
  have hr' : 0 < r := by linarith
  simp_rw [← div_lt_iff₀' hs]
  refine (dev_tail hg hn (div_pos hr' hs)).trans ?_
  rw [neg_mul,div_pow,sq_sqrt hp.le,mul_div_cancel₀ _ hp.ne']
  exact gaussian_dyadic hr

end LogRank.TangentShift
end

-- LogRank.TangentShift.Recenter
noncomputable section
namespace LogRank.TangentShift
open Entropy PowersEntropy SongZhang SongZhang.Gram ScaleModel ScaleTransfer ScaleAlgebra ScaleNuclear CubeJets
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X V U : Type} [Fintype X] [Fintype V] [Fintype U] {μ ν : Law X}
  {K a σ : ℝ} {v : X → V → ℝ}

variable {g f h : X → ℝ} {L r t : ℝ}

def Differences (ν : Law X) (g h f : X → ℝ) (L : ℝ) : Prop :=
  ∀ x y, 0 < ν x → 0 < ν y → |f x - f y| ≤ L * (|g x - g y| + |h x - h y|)

lemma centered (hL : 0 < L) (hd : Differences ν g h f L) (μ : Law X)
    (x : X) (hx : 0 < ν x) :
    dev ν f x ≤ L * (dev μ g x + dev μ h x + (ν.E (dev μ g) + ν.E (dev μ h))) := by
  have he : dev ν f x = |ν.E (fun y => f x - f y)| := by rw [Law.E_sub,Law.E_const]; rfl
  rw [he,← Law.E_add,← ν.E_const (dev μ g x + dev μ h x),← Law.E_add,← Law.E_mul_left]
  refine (ν.abs_E_le _).trans (ν.E_mono fun y hy => ?_)
  refine (hd x y hx hy).trans (mul_le_mul_of_nonneg_left ?_ hL.le)
  have ht (u : X → ℝ) : |u x-u y| ≤ dev μ u x + dev μ u y := by
    unfold dev
    rw [abs_sub_comm (u y)]
    exact abs_sub_le _ _ _
  linarith only [ht g,ht h]

lemma large_deviation {A B : ℝ} (ha : 0 < A) (ht : 0 < t)
    (hc : 10^4 * L^2 * B ≤ A) (hb : 1/2 ≤ B*t^2) :
    L * (8/√A + 8/√A) ≤ t/2 := by
  rw [← add_div,← mul_div_assoc,div_le_iff₀ (sqrt_pos_of_pos ha)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow (t/2),sq_sqrt ha.le]
  nlinarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg t),
    mul_le_mul_of_nonneg_left hb (sq_nonneg L),sq_nonneg L]

lemma two_deviations {A B : ℝ} (hl : 0 < L)
    (hc : 10^4 * L^2 * B ≤ A) (hb : 1/2 ≤ B*t^2) :
    exp 1 * (2 * exp (-A * (t/(4*L))^2)) + exp 1 * (2 * exp (-A * (t/(4*L))^2)) ≤
      2 * exp (-B * t^2) := by
  have hh : exp 1 * exp 1 * exp (-A * (t/(4*L))^2) ≤ exp (-B * t^2) := by
    rw [← exp_add,← exp_add,exp_le_exp,div_pow,← mul_div_assoc,
      ← le_sub_iff_add_le',div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg t),
      mul_le_mul_of_nonneg_left hb (sq_nonneg L),sq_nonneg L]
  have h₁ : 2 ≤ exp 1 := by linarith [add_one_le_exp 1]
  linarith only [hh,mul_le_mul_of_nonneg_right h₁
    (mul_nonneg (exp_pos 1).le (exp_pos (-A * (t/(4*L))^2)).le)]

theorem recenter (hk : 0 < K) (hL : 0 < L) (hl : 10^4 * L^2 * K^r ≤ K^a)
    (hg : Tails μ K a g) (hh : Tails μ K a h) (hn : Change μ ν 1)
    (hd : Differences ν g h f L) : Tails ν K r f := by
  intro t ht
  rcases le_total (K^r * t^2) (1/2) with hs|hs
  · refine (ν.prob_le_one _).trans ?_
    rw [neg_mul,exp_neg,← div_eq_mul_inv,one_le_div (exp_pos _),
      ← le_log_iff_exp_le (by norm_num : (0:ℝ) < 2)]
    exact hs.trans TangentStates.two_log.1
  let q := t/(4*L)
  have hq : 0 < q := by unfold q; positivity
  have he : ν.prob (fun x => t < |f x - ν.E f|) ≤
      ν.prob (fun x => q < dev μ g x ∨ q < dev μ h x) := by
    apply Stretched.prob_mono_on
    intro x hx hx'
    by_contra! hf
    have hc := centered hL hd μ x hx
    have h₀ := large_deviation (by positivity) ht hl hs
    have h₁ := mul_le_mul_of_nonneg_left
      (add_le_add (mean_dev hk hg hn) (mean_dev hk hh hn)) hL.le
    have h₂ := mul_le_mul_of_nonneg_left (add_le_add hf.1 hf.2) hL.le
    have h₃ : (4*L)*q = t := mul_div_cancel₀ _ (by positivity)
    change t < dev ν f x at hx'
    linarith only [hc,h₀,h₁,h₂,h₃,hx']
  exact he.trans ((Stretched.prob_or ν _ _).trans
    ((add_le_add (dev_tail hg hn hq) (dev_tail hh hn hq)).trans (two_deviations hL hl hs)))

end LogRank.TangentShift
end

-- LogRank.TangentBudget.Restriction
noncomputable section
namespace LogRank.TangentBudget
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra TangentAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function

open ScaleTransfer ScaleModel

variable {X V U : Type} [Fintype X] [Fintype V] [Fintype U]
  {μ ν : Law X} {f : X → V → ℝ} {y : X → U → ℝ} {g : X → ℝ}
  {p : Plan} {K C₀ C r a R : ℝ} {D L₀ L B U' J : ℕ}

lemma restrict_unit (he : μ.E (fun x => vnorm (y x)^2) ≤ 1/4) :
    ∃ ν, Change μ ν 1 ∧ Bdd ν y 1 := by
  have h : -1+(1/2:ℝ) ≤ μ.E (fun x => -(vnorm (y x)^2)) := by
    rw [Law.E_neg]
    linarith
  obtain ⟨ν,hs,ht⟩ := Shift.of_gap μ _ (by norm_num : (0:ℝ) < 1/2)
    (by norm_num : (0:ℝ) < 1) h (fun x _ => by linarith [sq_nonneg (vnorm (y x))])
  have hb : log ((1:ℝ)/(1/2)) ≤ 1 := by
    linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1/(1/2))]
  exact ⟨ν,hs.mono hb,fun x hx => le_of_sq_le_sq (by linarith only [ht x hx]) zero_le_one⟩

lemma image_linear (hm : Mixed μ K r f (fun _ (_ : Unit) => 1))
    (ho : Observable μ f R y) (hp : 0 < R) (hr : R^2*K^a ≤ K^r) :
    Mixed μ K a y (fun _ (_ : Unit) => 1) := by
  obtain ⟨A,hA,he⟩ := ho
  intro B hB
  have ht := hA.transpose.on_right (Op.of_small hB)
  have h' := (ht.scale (inv_nonneg.mpr hp.le)).mono (inv_mul_cancel₀ hp.ne').le
  apply scaled_tails (hm _ h'.small) hp hr
  intro x hx
  rw [smul_mulVec,dotProduct_smul,smul_eq_mul,mul_inv_cancel_left₀ hp.ne',
    ← mulVec_mulVec,mv_dot Aᵀ,transpose_transpose,he x hx]

namespace Checks

variable (q : Checks p K C₀ C D L₀ L B U' J)
include q

lemma half_margin (hk : 2 ≤ K) : 10^4 ≤ K^(p.σ/2) := by
  have h := (div_le_iff₀ q.σ_pos).mp q.log_gap
  rw [rpow_def_of_pos (by linarith : 0 < K)]
  exact le_trans (by linarith) (add_one_le_exp _)

lemma recenter (hk : 2 ≤ K) (hn : Change μ ν 1) (h : Tails μ K (r-p.σ/2) g) :
    Tails ν K (r-p.σ) g := by
  have hr : 10^4*(1:ℝ)^2*K^(r-p.σ) ≤ K^(r-p.σ/2) := by
    rw [one_pow,mul_one,show r-p.σ/2 = p.σ/2+(r-p.σ) by ring,rpow_add
      (by linarith : 0 < K)]
    exact mul_le_mul_of_nonneg_right (q.half_margin hk) (by positivity)
  apply TangentShift.recenter (by linarith : 0 < K) zero_lt_one hr h h hn
  intro x y _ _
  rw [one_mul]
  exact le_add_of_nonneg_right (abs_nonneg _)

lemma image_bounds (hk : 2 ≤ K) (hs : Scalar μ K r f)
    (hm : Mixed μ K r f (fun _ (_ : Unit) => 1)) (ho : Observable μ f (4*p.H) y) :
    Scalar μ K (r-p.σ/2) y ∧ Mixed μ K (r-p.σ/2) y (fun _ (_ : Unit) => 1) := by
  have hh := q.H_pos
  have h₁ : (4*p.H)^2 ≤ (8*p.H)^4 :=
    (pow_le_pow_left₀ (by positivity) (by linarith : 4*p.H ≤ 8*p.H) 2).trans
      (pow_le_pow_right₀ (by linarith [q.H_ge]) (by norm_num))
  have h₂ : (4*p.H)^4 ≤ (8*p.H)^4 := by gcongr; norm_num
  have h₀ := (rpow_pos_of_pos (by linarith : 0 < K) (r-p.σ/2)).le
  exact ⟨ho.mixed ho hs (by positivity)
      ((mul_le_mul_of_nonneg_right h₂ h₀).trans (q.rescale _)),
    image_linear hm ho (by positivity) ((mul_le_mul_of_nonneg_right h₁ h₀).trans (q.rescale _))⟩

lemma mean_shift (hk : 2 ≤ K) (hr : 0.12 ≤ r) (hn : Change μ ν 1)
    (h : Tails μ K (r-p.σ/2) g) :
    |ν.E g - μ.E g| ≤ K^(-p.σ/3) := by
  have hp : 0 < K := by linarith
  have h₁ := ν.abs_E_le (fun x => g x - μ.E g)
  rw [Law.E_sub,Law.E_const] at h₁
  refine h₁.trans ((TangentShift.mean_dev hp h hn).trans ?_)
  rw [div_le_iff₀ (by positivity),sqrt_eq_rpow,← rpow_mul hp.le,
    ← rpow_add hp]
  exact le_trans (by linarith only [q.half_margin hk] : 8 ≤ K^(p.σ/2))
    (rpow_le_rpow_of_exponent_le (by linarith) (by linarith only [hr,q.sigma_small]))

end Checks

end LogRank.TangentBudget
end
