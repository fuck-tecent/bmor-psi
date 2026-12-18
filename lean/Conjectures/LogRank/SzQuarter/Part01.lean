import Conjectures.LogRank.SzQuarter.Part00

-- Adapted from Sarim Sarfraz et al., log-rank, b237825, Apache-2.0. Combined and modified.

-- LogRank.CubeJets.Polar
noncomputable section
namespace LogRank.CubeJets
open SongZhang SongZhang.Gram PowersEntropy Matrix Finset Real
open scoped Classical Matrix Kronecker

variable {V W E F I J : Type}

variable [Fintype V] [Fintype F]

def nuclear (M : Matrix V F ℝ) : ℝ := (root (cogram_psd M)).trace

lemma contract_quad {A : Mat F} (ha : Small A) (x : F → ℝ) :
    |quad A x| ≤ x ⬝ᵥ x := by
  have h := (dot_cs x (A *ᵥ x)).trans
    (mul_le_mul_of_nonneg_left (ha x) (dot_nn x))
  rw [← sq] at h
  exact abs_le.mpr (abs_le_of_sq_le_sq' h (dot_nn x))

lemma psd_contract {R A : Mat F} (hr : R.PosSemidef) (ha : Small A) :
    |(R * A).trace| ≤ R.trace := by
  let e := frame hr.isHermitian
  let w := hr.isHermitian.eigenvalues
  have he : e.op w = R := spectral hr.isHermitian
  rw [trace_mul_comm,← he,e.trace_op,e.op_trace]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  have hi : 0 ≤ w i := spectral_nn hr i
  rw [abs_mul,abs_of_nonneg hi]
  exact mul_le_of_le_one_right hi ((contract_quad ha _).trans_eq (e.col_unit i))

lemma trace_le_nuclear (M : Mat F) : |M.trace| ≤ nuclear M := by
  let R := root (cogram_psd M)
  have h : R * Rᵀ = M * Mᵀ := by rw [show Rᵀ = R from root_symm _,root_mul]
  obtain ⟨ha,hb⟩ := factor (show Dom (M * Mᵀ) (R * Rᵀ) by rw [h]; exact Dom.refl _)
  have hh := psd_contract (root_psd (cogram_psd M)) hb
  rwa [ha] at hh

lemma polar_test (M : Mat F) :
    ∃ O : Mat F, Small O ∧ M * O = root (cogram_psd M) := by
  let R := root (cogram_psd M)
  have h : R * Rᵀ = M * Mᵀ := by rw [show Rᵀ = R from root_symm _,root_mul]
  obtain ⟨ha,hb⟩ := factor (show Dom (R * Rᵀ) (M * Mᵀ) by rw [h]; exact Dom.refl _)
  exact ⟨_,hb,ha⟩

theorem nuclear_test (A B : Matrix V F ℝ) {δ : ℝ}
    (h : ∀ O : Mat F, Small O →
      |ip (sym (A ⊗ₖ A)) ((B ⊗ₖ B) * (O ⊗ₖ O))| ≤ δ) :
    (nuclear (Aᵀ * B))^2 ≤ 2 * δ ∧ (ip A B)^2 ≤ 2 * δ := by
  let M := Aᵀ * B
  obtain ⟨O,ho,hm⟩ := polar_test M
  have hb := (le_abs_self _).trans (h O ho)
  have ht := mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 2)
  rw [← mul_kronecker_mul,sym_kron_pair,← Matrix.mul_assoc,hm,root_mul] at ht
  have hh : nuclear M ^ 2 ≤ 2 * δ :=
    (le_add_of_nonneg_right (cogram_psd M).trace_nonneg).trans ht
  have hl := trace_le_nuclear M
  exact ⟨hh,(show M.trace^2 ≤ nuclear M^2 by
    simpa using pow_le_pow_left₀ (abs_nonneg _) hl 2).trans hh⟩

end LogRank.CubeJets
end

-- LogRank.ScaleAlgebra.Sym
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

variable {I J K A B W : Type}

def push (f : I → J) : Matrix J I ℝ :=
  Matrix.of fun y x => if f x = y then 1 else 0

lemma push_tr_apply [Fintype J] (f : I → J) (v : J → ℝ) (x : I) :
    ((push f)ᵀ *ᵥ v) x = v (f x) := by
  simp [mulVec_apply,dotProduct,push]

lemma push_apply [Fintype I] (e : I ≃ J) (v : I → ℝ) (x : J) :
    (push e *ᵥ v) x = v (e.symm x) := by
  simp [mulVec_apply,dotProduct,push,← e.eq_symm_apply]

lemma push_mul [Fintype J] (f : I → J) (g : J → K) :
    push g * push f = push (g ∘ f) := by
  ext i j
  simp [Matrix.mul_apply,push]

lemma push_gram [Fintype J] [DecidableEq I] {f : I → J} (hf : Function.Injective f) :
    (push f)ᵀ * push f = 1 := by
  ext i j
  simp [Matrix.mul_apply,push,Matrix.one_apply,Function.swap,hf.eq_iff]

lemma push_small [Fintype I] [Fintype J] {f : I → J} (hf : Function.Injective f) :
    Small (push f) := by
  intro v
  rw [← quad_gram,push_gram hf,quad_one]

lemma push_mulVec_dot [Fintype I] [Fintype J] {f : I → J} (hf : Function.Injective f)
    (v w : I → ℝ) : (push f *ᵥ v) ⬝ᵥ (push f *ᵥ w) = v ⬝ᵥ w := by
  rw [mv_dot,mulVec_mulVec,push_gram hf,one_mulVec]

lemma push_tr [Fintype J] (f : I → J) (v : J → ℝ) :
    (push f)ᵀ *ᵥ v = v ∘ f := funext (push_tr_apply _ _)

lemma push_perm (e : I ≃ J) : (push e)ᵀ = push e.symm := by
  ext i j
  simp only [push,transpose_apply,of_apply,← e.eq_symm_apply,eq_comm]

lemma push_mul_apply [Fintype I] (e : I ≃ J) (M : Matrix I K ℝ) (j : J) (k : K) :
    (push e * M) j k = M (e.symm j) k := push_apply e (M.col k) j

lemma mul_push_apply [Fintype J] (f : I → J) (M : Matrix K J ℝ) (k : K) (i : I) :
    (M * push f) k i = M k (f i) := by simp [push,Matrix.mul_apply]

def symm (W A : Type) [Fintype A] [DecidableEq A] : Mat (A → W) :=
  (Fintype.card (Equiv.Perm A) : ℝ)⁻¹ •
    ∑ σ : Equiv.Perm A, (push (fun x : A → W => x ∘ σ))ᵀ

variable [Fintype A] [DecidableEq A] [Fintype W]

lemma symm_apply (v : (A → W) → ℝ) (x : A → W) :
    (symm W A *ᵥ v) x =
      (Fintype.card (Equiv.Perm A) : ℝ)⁻¹ * ∑ σ : Equiv.Perm A, v (x ∘ σ) := by
  simp only [symm,smul_mulVec,sum_mulVec,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,push_tr_apply]

lemma symm_invariant (v : (A → W) → ℝ) (x : A → W) (σ : Equiv.Perm A) :
    (symm W A *ᵥ v) (x ∘ σ) = (symm W A *ᵥ v) x := by
  simp only [symm_apply]
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft σ) (fun τ => v (x ∘ τ))

lemma symm_fixed {v : (A → W) → ℝ} (h : ∀ x (σ : Equiv.Perm A), v (x ∘ σ) = v x) :
    symm W A *ᵥ v = v := by
  ext x
  simp only [symm_apply,h,sum_const,card_univ,nsmul_eq_mul]
  rw [inv_mul_cancel_left₀ (by positivity)]

lemma symm_idem : symm W A * symm W A = symm W A := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [← mulVec_mulVec]
  exact symm_fixed (symm_invariant _)

omit [Fintype W] in
lemma symm_tr : (symm W A)ᵀ = symm W A := by
  rw [symm,transpose_smul,transpose_sum]
  congr 1
  refine Fintype.sum_equiv (Equiv.inv _) _ _ fun σ => ?_
  rw [transpose_transpose]
  let e := Equiv.arrowCongr (σ : A ≃ A) (Equiv.refl W)
  change push e.symm = (push e)ᵀ
  exact (push_perm _).symm

lemma symm_small : Small (symm W A) := small_of_projection symm_tr symm_idem

lemma symm_precomp (v : (A → W) → ℝ) (σ : Equiv.Perm A) :
    symm W A *ᵥ (fun x => v (x ∘ σ)) = symm W A *ᵥ v := by
  ext x
  simp only [symm_apply]
  congr 1
  exact Equiv.sum_comp (Equiv.mulRight σ) (fun τ => v (x ∘ τ))

lemma symm_dot (v w : (A → W) → ℝ) :
    (symm W A *ᵥ v) ⬝ᵥ (symm W A *ᵥ w) = v ⬝ᵥ (symm W A *ᵥ w) := by
  rw [dotProduct_comm,mv_dot,symm_tr,mulVec_mulVec,symm_idem,dotProduct_comm]

end LogRank.ScaleAlgebra
end

-- LogRank.ScaleAlgebra.Graded
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

variable {W I J : Type} {a b i j n : ℕ}

abbrev Graded (W : Type) (n : ℕ) := Σ d : Fin (n+1), Fin d.val → W

def Symmetric (X : Matrix (Graded W n) I ℝ) : Prop :=
  ∀ d : Fin (n+1), ∀ (x : Fin d.val → W) (σ : Equiv.Perm (Fin d.val)) (k : I),
    X ⟨d, x ∘ σ⟩ k = X ⟨d,x⟩ k

def grade (W : Type) {n : ℕ} (d : Fin (n+1)) : Matrix (Graded W n) (Fin d.val → W) ℝ :=
  push (fun x => ⟨d,x⟩)

abbrev addDegree (d : Fin (a+1)) (e : Fin (b+1)) : Fin (a+b+1) :=
  ⟨d.val+e.val, by omega⟩

def appendEquiv (W : Type) (i j : ℕ) :
    (Fin i → W) × (Fin j → W) ≃ (Fin (i+j) → W) :=
  (Equiv.sumArrowEquivProdArrow _ _ _).symm.trans
    (Equiv.arrowCongr finSumFinEquiv (Equiv.refl W))

lemma appendEquiv_symm (x : Fin (i+j) → W) :
    (appendEquiv W i j).symm x = (x ∘ Fin.castAdd j, x ∘ Fin.natAdd i) := rfl

lemma appendEquiv_apply (x : Fin i → W) (y : Fin j → W) :
    appendEquiv W i j (x,y) = Fin.append x y := by
  apply (appendEquiv W i j).symm.injective
  rw [Equiv.symm_apply_apply,appendEquiv_symm]
  exact Prod.ext (funext fun k => (Fin.append_left _ _ k).symm)
    (funext fun k => (Fin.append_right _ _ k).symm)

variable [Fintype W]

def block (W : Type) [Fintype W] (i j : ℕ) :
    Matrix (Fin (i+j) → W) ((Fin i → W) × (Fin j → W)) ℝ :=
  √((i+j).choose j : ℝ) • (symm W (Fin (i+j)) * push (appendEquiv W i j))

def mul (W : Type) [Fintype W] (a b : ℕ) :
    Matrix (Graded W (a+b)) (Graded W a × Graded W b) ℝ :=
  Matrix.of fun x y =>
    (grade W (addDegree y.1.1 y.2.1) * block W y.1.1.val y.2.1.val) x (y.1.2,y.2.2)

def square (X : Matrix (Graded W n) I ℝ) : Matrix (Graded W (n+n)) (I × I) ℝ :=
  mul W n n * (X ⊗ₖ X)

lemma grade_small (d : Fin (n+1)) : Small (grade W d) := by
  apply push_small
  exact fun _ _ h => by simpa using h

lemma grade_tr (d : Fin (n+1)) (v : Graded W n → ℝ) (x : Fin d.val → W) :
    ((grade W d)ᵀ *ᵥ v) x = v ⟨d,x⟩ := push_tr_apply _ _ _

omit [Fintype W] in
lemma grade_prod (d : Fin (a+1)) (e : Fin (b+1)) :
    grade W d ⊗ₖ grade W e =
      push (fun x => ((⟨d,x.1⟩ : Graded W a), (⟨e,x.2⟩ : Graded W b))) := by
  ext ⟨k,x⟩ ⟨l,y⟩
  simp only [kron_entry,grade,push,of_apply,Prod.mk.injEq]
  split_ifs <;> simp_all

lemma mul_grade (d : Fin (a+1)) (e : Fin (b+1)) :
    mul W a b * (grade W d ⊗ₖ grade W e) =
      grade W (addDegree d e) * block W d.val e.val := by
  rw [grade_prod]
  ext x y
  rw [mul_push_apply]
  rfl

lemma kron_prodVec {A B C D : Type} [Fintype C] [Fintype D]
    (P : Matrix A C ℝ) (Q : Matrix B D ℝ) (x : C → ℝ) (y : D → ℝ) :
    (P ⊗ₖ Q) *ᵥ prodVec x y = prodVec (P *ᵥ x) (Q *ᵥ y) := by
  ext ⟨i,j⟩
  simp only [mulVec_apply,dotProduct,Fintype.sum_prod_type,Matrix.row_apply,
    prodVec,kron_entry,Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

lemma mul_grade_vec (d : Fin (a+1)) (e : Fin (b+1))
    (v : (Fin d.val → W) → ℝ) (w : (Fin e.val → W) → ℝ) :
    mul W a b *ᵥ prodVec (grade W d *ᵥ v) (grade W e *ᵥ w) =
      grade W (addDegree d e) *ᵥ (block W d.val e.val *ᵥ prodVec v w) := by
  rw [← kron_prodVec,mulVec_mulVec,mul_grade,mulVec_mulVec]

lemma mul_apply (x : Graded W a × Graded W b → ℝ) :
    mul W a b *ᵥ x =
      ∑ d : Fin (a+1), ∑ e : Fin (b+1),
        (grade W (addDegree d e) * block W d.val e.val) *ᵥ
          (fun y => x (⟨d,y.1⟩,⟨e,y.2⟩)) := by
  funext i
  simp only [mulVec_apply,dotProduct,Fintype.sum_prod_type,Fintype.sum_sigma,
    Matrix.row_apply,Finset.sum_apply,mul,of_apply]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_comm]

lemma dot_sum_le [Fintype I] (u : I → W → ℝ) :
    (∑ i, u i) ⬝ᵥ (∑ i, u i) ≤ (Fintype.card I : ℝ) * ∑ i, u i ⬝ᵥ u i := by
  simp only [dot_sq,Finset.sum_apply]
  rw [sum_comm (f := fun i j => u i j ^ 2),Finset.mul_sum]
  refine sum_le_sum fun j _ => ?_
  simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ : I => (1:ℝ)) (fun i => u i j)

lemma block_bound (x : (Fin i → W) × (Fin j → W) → ℝ) :
    (block W i j *ᵥ x) ⬝ᵥ (block W i j *ᵥ x) ≤ (2:ℝ)^(i+j) * (x ⬝ᵥ x) := by
  rw [block,smul_mulVec,dot_scale,sq_sqrt (by positivity)]
  rw [← mulVec_mulVec]
  refine mul_le_mul ?_ ?_ (dot_nn _) (by positivity)
  · exact_mod_cast Nat.choose_le_two_pow (i+j) j
  rw [← push_mulVec_dot (appendEquiv W i j).injective x x]
  exact symm_small (A := Fin (i+j)) (W := W) _

lemma mul_bound {m : ℕ} (ha : a ≤ m) (hb : b ≤ m) (x : Graded W a × Graded W b → ℝ) :
    (mul W a b *ᵥ x) ⬝ᵥ (mul W a b *ᵥ x) ≤ (((m+1:ℕ):ℝ) * 2^m)^2 * (x ⬝ᵥ x) := by
  let u (d : Fin (a+1)) (e : Fin (b+1)) :=
    fun y : (Fin d.val → W) × (Fin e.val → W) => x (⟨d,y.1⟩,⟨e,y.2⟩)
  let v (d : Fin (a+1)) (e : Fin (b+1)) :=
    (grade W (addDegree d e) * block W d.val e.val) *ᵥ u d e
  have hv (d : Fin (a+1)) (e : Fin (b+1)) :
      v d e ⬝ᵥ v d e ≤ (2:ℝ)^(m+m) * (u d e ⬝ᵥ u d e) := by
    dsimp only [v]
    rw [← mulVec_mulVec]
    exact (grade_small _ _).trans ((block_bound _).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (dot_nn _)))
  have hu : ∑ d, ∑ e, u d e ⬝ᵥ u d e = x ⬝ᵥ x := by
    simp only [dotProduct,Fintype.sum_prod_type,Fintype.sum_sigma,u]
    refine sum_congr rfl fun d _ => ?_
    rw [sum_comm]
  rw [mul_apply]
  refine (dot_sum_le (fun d => ∑ e, v d e)).trans ?_
  calc
    _ ≤ (Fintype.card (Fin (a+1)) : ℝ) * ∑ d,
        (Fintype.card (Fin (b+1)) : ℝ) * ∑ e, (2:ℝ)^(m+m) * (u d e ⬝ᵥ u d e) := by
      gcongr with d
      exact (dot_sum_le (v d)).trans (mul_le_mul_of_nonneg_left
        (sum_le_sum fun e _ => hv d e) (by positivity))
    _ = (((a+1:ℕ):ℝ) * (b+1:ℕ)) * (2^m)^2 * (x ⬝ᵥ x) := by
      simp only [Fintype.card_fin,← Finset.mul_sum,hu,pow_add]
      ring
    _ ≤ _ := by
      rw [mul_pow,sq ((m+1:ℕ):ℝ)]
      have := dot_nn x
      gcongr

lemma mul_small_of_le {m : ℕ} (ha : a ≤ m) (hb : b ≤ m) :
    Small (((((m+1:ℕ):ℝ) * 2^m)⁻¹) • mul W a b) := by
  intro x
  rw [smul_mulVec,dot_scale,inv_pow,inv_mul_le_iff₀ (by positivity)]
  exact mul_bound ha hb x

theorem mul_small (W : Type) [Fintype W] (a b : ℕ) :
    Small (((((a+b+1:ℕ):ℝ) * 2^(a+b))⁻¹) • mul W a b) :=
  mul_small_of_le (by omega) (by omega)

end LogRank.ScaleAlgebra
end

-- LogRank.ScaleAlgebra.Wick
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

variable {W A : Type} {a b d i j : ℕ}

def pureTensor [Fintype A] (f : A → W → ℝ) (x : A → W) : ℝ := ∏ k, f k (x k)

def pureSym [Fintype W] (f : Fin d → W → ℝ) : (Fin d → W) → ℝ :=
  √(d.factorial : ℝ) • (symm W (Fin d) *ᵥ pureTensor f)

lemma pureTensor_append (f : Fin i → W → ℝ) (g : Fin j → W → ℝ) (x : Fin (i+j) → W) :
    pureTensor (Fin.append f g) x =
      pureTensor f (x ∘ Fin.castAdd j) * pureTensor g (x ∘ Fin.natAdd i) := by
  simp [pureTensor,Fin.prod_univ_add]

variable [Fintype W]

lemma pureSym_invariant (f : Fin d → W → ℝ) (x : Fin d → W) (σ : Equiv.Perm (Fin d)) :
    pureSym f (x ∘ σ) = pureSym f x := by
  simp only [pureSym,Pi.smul_apply,symm_invariant]

lemma pureTensor_match [Fintype A] [DecidableEq A] (f g : A → W → ℝ) (σ : Equiv.Perm A) :
    ∑ x, pureTensor f (x ∘ σ) * pureTensor g x = ∏ k, f k ⬝ᵥ g (σ k) := by
  simp only [dotProduct]
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl W)) _ _ fun x => ?_
  change _ = ∏ k, f k (x (σ k)) * g (σ k) (x (σ k))
  rw [prod_mul_distrib]
  exact congrArg (_ * ·) (Equiv.prod_comp σ (fun k => g k (x k))).symm

theorem wick (f g : Fin d → W → ℝ) :
    pureSym f ⬝ᵥ pureSym g = ∑ σ : Equiv.Perm (Fin d), ∏ k, f k ⬝ᵥ g (σ k) := by
  rw [pureSym,pureSym,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    ← mul_assoc,← sq,sq_sqrt (by positivity),dotProduct_comm,symm_dot,dotProduct_comm]
  simp only [dotProduct,symm_apply,Fintype.card_perm,Fintype.card_fin,
    Finset.sum_mul,mul_assoc,← Finset.mul_sum]
  rw [sum_comm]
  simp only [pureTensor_match]
  rw [mul_inv_cancel_left₀ (by positivity)]
  rfl

def appendPerm (σ : Equiv.Perm (Fin i)) (τ : Equiv.Perm (Fin j)) : Equiv.Perm (Fin (i+j)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr σ τ).trans finSumFinEquiv)

lemma appendPerm_left (σ : Equiv.Perm (Fin i)) (τ : Equiv.Perm (Fin j)) (k : Fin i) :
    appendPerm σ τ (Fin.castAdd j k) = Fin.castAdd j (σ k) := by
  simp [appendPerm]

lemma appendPerm_right (σ : Equiv.Perm (Fin i)) (τ : Equiv.Perm (Fin j)) (k : Fin j) :
    appendPerm σ τ (Fin.natAdd i k) = Fin.natAdd i (τ k) := by
  simp [appendPerm]

lemma join_precomp (v : (Fin i → W) → ℝ) (w : (Fin j → W) → ℝ)
    (σ : Equiv.Perm (Fin i)) (τ : Equiv.Perm (Fin j)) :
    push (appendEquiv W i j) *ᵥ prodVec (fun x => v (x ∘ σ)) (fun y => w (y ∘ τ)) =
      fun x => (push (appendEquiv W i j) *ᵥ prodVec v w) (x ∘ appendPerm σ τ) := by
  funext x
  simp only [push_apply,appendEquiv_symm,prodVec]
  congr 2
  · funext k
    simp [appendPerm_left]
  · funext k
    simp [appendPerm_right]

lemma prodVec_sum_left {K L J : Type} [Fintype J] (v : J → K → ℝ) (w : L → ℝ) :
    prodVec (∑ j, v j) w = ∑ j, prodVec (v j) w := by
  funext x
  simp only [prodVec,Finset.sum_apply,Finset.sum_mul]

lemma prodVec_sum_right {K L J : Type} [Fintype J] (v : K → ℝ) (w : J → L → ℝ) :
    prodVec v (∑ j, w j) = ∑ j, prodVec v (w j) := by
  funext x
  simp only [prodVec,Finset.sum_apply,Finset.mul_sum]

lemma prodVec_scale {K L : Type} (v : K → ℝ) (w : L → ℝ) (c e : ℝ) :
    prodVec (c • v) (e • w) = (c * e) • prodVec v w := by
  funext x
  simp only [prodVec,Pi.smul_apply,smul_eq_mul]
  ring

lemma symm_avg {A : Type} [Fintype A] [DecidableEq A] (v : (A → W) → ℝ) :
    symm W A *ᵥ v = (Fintype.card (Equiv.Perm A):ℝ)⁻¹ •
      ∑ σ : Equiv.Perm A, fun x => v (x ∘ σ) := by
  funext x
  simp only [symm_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_apply]

lemma block_symm (v : (Fin i → W) → ℝ) (w : (Fin j → W) → ℝ) :
    block W i j *ᵥ prodVec (symm W (Fin i) *ᵥ v) (symm W (Fin j) *ᵥ w) =
      block W i j *ᵥ prodVec v w := by
  rw [symm_avg,symm_avg,prodVec_scale]
  simp only [block,smul_mulVec,← mulVec_mulVec,prodVec_sum_left,prodVec_sum_right,
    mulVec_smul,mulVec_sum,join_precomp,symm_precomp,sum_const,card_univ]
  simp only [← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
  congr 1
  field_simp

lemma block_pureSym (f : Fin i → W → ℝ) (g : Fin j → W → ℝ) :
    block W i j *ᵥ prodVec (pureSym f) (pureSym g) = pureSym (Fin.append f g) := by
  have hp : push (appendEquiv W i j) *ᵥ prodVec (pureTensor f) (pureTensor g) =
      pureTensor (Fin.append f g) := by
    funext x
    rw [push_apply,appendEquiv_symm,pureTensor_append]
    rfl
  rw [pureSym,pureSym,pureSym,prodVec_scale,mulVec_smul,block_symm,block,
    smul_mulVec,← mulVec_mulVec,hp,smul_smul]
  congr 1
  rw [← sqrt_mul (by positivity),← sqrt_mul (by positivity),mul_comm]
  exact congrArg Real.sqrt (by exact_mod_cast
    (mul_assoc _ _ _).symm.trans (Nat.add_choose_mul_factorial_mul_factorial i j))

theorem mul_pureSym (d : Fin (a+1)) (e : Fin (b+1))
    (f : Fin d.val → W → ℝ) (g : Fin e.val → W → ℝ) :
    mul W a b *ᵥ prodVec (grade W d *ᵥ pureSym f) (grade W e *ᵥ pureSym g) =
      grade W (addDegree d e) *ᵥ pureSym (Fin.append f g) := by
  rw [mul_grade_vec,block_pureSym]

end LogRank.ScaleAlgebra
end

-- LogRank.ScaleFock.Words
noncomputable section
namespace LogRank.ScaleFock
open MvPolynomial Finset Matrix ScaleAlgebra CubeJets
open scoped Classical Matrix Kronecker

variable {A W : Type} [Fintype A] {a b : ℕ}

def counts (x : A → W) : W →₀ ℕ := ∑ i, Finsupp.single (x i) 1

lemma counts_comp (x : A → W) (σ : Equiv.Perm A) : counts (x ∘ σ) = counts x :=
  Equiv.sum_comp σ (fun i => Finsupp.single (x i) 1)

lemma counts_apply (x : A → W) (w : W) :
    counts x w = Fintype.card {i // x i = w} := by
  simp only [counts,Finsupp.finsetSum_apply,Finsupp.single_apply,
    Fintype.card_subtype,Finset.card_filter]

lemma counts_append (x : Fin a → W) (y : Fin b → W) :
    counts (Fin.append x y) = counts x + counts y := by
  simp only [counts,Fin.sum_univ_add,Fin.append_left,Fin.append_right]

variable [Fintype W]

lemma sum_counts (x : A → W) : (∑ w, counts x w) = Fintype.card A := by
  simpa only [Fintype.card_sigma,counts_apply] using Fintype.card_congr (Equiv.sigmaFiberEquiv x)

lemma length_eq_of_counts {x : Fin a → W} {y : Fin b → W} (h : counts x = counts y) :
    a = b := by
  have he := sum_counts x
  rwa [h,sum_counts,Fintype.card_fin,Fintype.card_fin,eq_comm] at he

lemma counts_fst (e : W →₀ ℕ) : counts (Sigma.fst : (Σ w, Fin (e w)) → W) = e := by
  rw [counts,Fintype.sum_sigma]
  simp only [sum_const,card_univ,Fintype.card_fin,Finsupp.smul_single,smul_eq_mul,mul_one]
  rw [← Finsupp.sum_fintype e Finsupp.single (fun i => Finsupp.single_zero i)]
  exact e.sum_single

lemma exists_word (e : W →₀ ℕ) :
    ∃ x : Fin (e.sum fun _ k => k) → W, counts x = e := by
  have h : Fintype.card (Σ w, Fin (e w)) = e.sum fun _ k => k := by
    rw [Fintype.card_sigma,e.sum_fintype _ (by simp)]
    simp
  let σ := (Fintype.equivFinOfCardEq h).symm
  refine ⟨fun i => (σ i).1,?_⟩
  exact (σ.sum_comp (fun z => Finsupp.single z.1 1)).trans (counts_fst e)

end LogRank.ScaleFock
end

-- LogRank.ScaleFock.Match
noncomputable section
namespace LogRank.ScaleFock
open MvPolynomial Finset Matrix ScaleAlgebra CubeJets
open scoped Classical Matrix Kronecker

variable {A W : Type}

abbrev Fiber (x : A → W) (w : W) := {i // x i = w}

abbrev Matches (x y : A → W) := {σ : Equiv.Perm A // ∀ i, x i = y (σ i)}

def matchEquiv (x y : A → W) : Matches x y ≃ (∀ w, Fiber x w ≃ Fiber y w) where
  toFun σ w := σ.val.subtypeEquiv (fun i => by rw [σ.property i])
  invFun f :=
    ⟨(Equiv.sigmaFiberEquiv x).symm.trans
      ((Equiv.sigmaCongrRight f).trans (Equiv.sigmaFiberEquiv y)),
      fun i => (f (x i) ⟨i,rfl⟩).property.symm⟩
  left_inv σ := by
    apply Subtype.ext
    exact Equiv.ext (fun i => rfl)
  right_inv f := by
    funext w
    apply Equiv.ext
    rintro ⟨i,rfl⟩
    exact Subtype.ext rfl

variable [Fintype A] [DecidableEq A] [Fintype W]

lemma card_match (x y : A → W) (h : counts x = counts y) :
    Fintype.card (Matches x y) = factorial (counts x) := by
  rw [Fintype.card_congr (matchEquiv x y),Fintype.card_pi,factorial]
  refine prod_congr rfl fun w _ => ?_
  have hh : Fintype.card (Fiber x w) = Fintype.card (Fiber y w) := by
    rw [← counts_apply,h,counts_apply]
  exact (Fintype.card_equiv (Fintype.equivOfCardEq hh)).trans
    (congrArg Nat.factorial (counts_apply x w).symm)

omit [Fintype W] in
lemma card_mismatch (x y : A → W) (h : counts x ≠ counts y) :
    Fintype.card (Matches x y) = 0 := by
  apply Fintype.card_eq_zero_iff.mpr
  refine ⟨fun σ => h ?_⟩
  exact (congrArg counts (funext σ.property : x = y ∘ σ.val)).trans (counts_comp y _)

lemma match_sum (x y : A → W) :
    (∑ σ : Equiv.Perm A, ∏ i, if x i = y (σ i) then (1:ℝ) else 0) =
      if counts x = counts y then (factorial (counts x) : ℝ) else 0 := by
  simp only [Finset.prod_boole,mem_univ,forall_true_left,Finset.sum_boole,
    ← Fintype.card_subtype]
  split
  · rename_i h
    exact congrArg Nat.cast (card_match x y h)
  rename_i h
  exact (congrArg Nat.cast (card_mismatch x y h)).trans Nat.cast_zero

end LogRank.ScaleFock
end

-- LogRank.ScaleFock.Atoms
noncomputable section
namespace LogRank.ScaleFock
open MvPolynomial Finset Matrix ScaleAlgebra CubeJets
open scoped Classical Matrix Kronecker

variable {W : Type} {a b n : ℕ}

def letters (x : Fin a → W) (i : Fin a) (w : W) : ℝ := if x i = w then 1 else 0

lemma letters_append (x : Fin a → W) (y : Fin b → W) :
    letters (Fin.append x y) = Fin.append (letters x) (letters y) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]
    funext w
    simp [letters]
  rw [Fin.append_right]
  funext w
  simp [letters]

variable [Fintype W]

lemma letters_dot (x y : Fin a → W) (i j : Fin a) :
    letters x i ⬝ᵥ letters y j = if x i = y j then 1 else 0 := by
  simp [dotProduct,letters,eq_comm]

lemma word_dot (x y : Fin a → W) :
    pureSym (letters x) ⬝ᵥ pureSym (letters y) =
      if counts x = counts y then (factorial (counts x) : ℝ) else 0 := by
  rw [wick]
  simp only [letters_dot]
  exact match_sum x y

lemma grade_here (d : Fin (n+1)) (v : (Fin d.val → W) → ℝ) (x : Fin d.val → W) :
    (grade W d *ᵥ v) ⟨d,x⟩ = v x := by
  simp [grade,push,mulVec,dotProduct]

lemma grade_there {d e : Fin (n+1)} (h : d ≠ e) (v : (Fin d.val → W) → ℝ)
    (x : Fin e.val → W) : (grade W d *ᵥ v) ⟨e,x⟩ = 0 := by
  simp [grade,push,mulVec,dotProduct,h]

def wordVec (d : Fin (n+1)) (x : Fin d.val → W) :=
  grade W d *ᵥ pureSym (letters x)

lemma word_invariant (d e : Fin (n+1)) (x : Fin d.val → W) (z : Fin e.val → W)
    (σ : Equiv.Perm (Fin e.val)) : wordVec d x ⟨e,z ∘ σ⟩ = wordVec d x ⟨e,z⟩ := by
  unfold wordVec
  by_cases hd : d = e
  · subst e
    rw [grade_here,grade_here,pureSym_invariant]
  rw [grade_there hd,grade_there hd]

lemma word_gram (d e : Fin (n+1)) (x : Fin d.val → W) (y : Fin e.val → W) :
    wordVec d x ⬝ᵥ wordVec e y =
      if counts x = counts y then (factorial (counts x) : ℝ) else 0 := by
  unfold wordVec
  by_cases hd : d = e
  · subst e
    rw [grade, push_mulVec_dot (by intro i j h; simpa using h),word_dot]
  have he : counts x ≠ counts y := fun h => hd (Fin.ext (length_eq_of_counts h))
  rw [ite_eq_right he, SongZhang.Gram.mv_dot]
  simp [dotProduct,grade_tr,grade_there hd]

lemma word_mul (d : Fin (a+1)) (e : Fin (b+1)) (x : Fin d.val → W) (y : Fin e.val → W) :
    ScaleAlgebra.mul W a b *ᵥ prodVec (wordVec d x) (wordVec e y) =
      wordVec (addDegree d e) (Fin.append x y) := by
  rw [wordVec,wordVec,mul_pureSym,wordVec,letters_append]

end LogRank.ScaleFock
end

-- LogRank.ScaleFock.Representation
noncomputable section
namespace LogRank.ScaleFock
open MvPolynomial Finset Matrix ScaleAlgebra CubeJets
open scoped Classical Matrix Kronecker

variable {W : Type} [Fintype W] {n : ℕ}

inductive Represents (n : ℕ) : MvPolynomial W ℝ → (Graded W n → ℝ) → Prop
  | zero : Represents n 0 0
  | word (d : Fin (n+1)) (x : Fin d.val → W) (r : ℝ) :
      Represents n (monomial (counts x) r) (r • wordVec d x)
  | add {p q : MvPolynomial W ℝ} {v z : Graded W n → ℝ} :
      Represents n p v → Represents n q z → Represents n (p + q) (v + z)

namespace Represents

variable {p : MvPolynomial W ℝ} {v : Graded W n → ℝ}

lemma invariant (h : Represents n p v) (e : Fin (n+1))
    (z : Fin e.val → W) (σ : Equiv.Perm (Fin e.val)) : v ⟨e,z ∘ σ⟩ = v ⟨e,z⟩ := by
  induction h with
  | zero => rfl
  | word d x r => rw [Pi.smul_apply,Pi.smul_apply,word_invariant]
  | add _ _ ih jh => rw [Pi.add_apply,Pi.add_apply,ih,jh]

lemma term (e : W →₀ ℕ) (r : ℝ) (hd : (e.sum fun _ k => k) ≤ n) :
    ∃ v, Represents n (monomial e r) v := by
  let d : Fin (n+1) := ⟨_,Nat.lt_succ_of_le hd⟩
  obtain ⟨x,hx⟩ := exists_word e
  exact ⟨_,hx ▸ word d x r⟩

lemma sum {I : Type} (s : Finset I) (p : I → MvPolynomial W ℝ)
    (hp : ∀ i ∈ s, ∃ v, Represents n (p i) v) :
    ∃ v, Represents n (∑ i ∈ s, p i) v := by
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty]
    exact ⟨0,zero⟩
  | @insert i s hi ih =>
    obtain ⟨v,hv⟩ := hp i (mem_insert_self _ _)
    obtain ⟨z,hz⟩ := ih (fun j hj => hp j (mem_insert_of_mem hj))
    rw [sum_insert hi]
    exact ⟨v+z,hv.add hz⟩

lemma exists_of_degree (p : MvPolynomial W ℝ) (hp : p.totalDegree ≤ n) :
    ∃ v, Represents n p v := by
  have he := sum p.support (fun e => monomial e (p.coeff e))
    (fun e h => term e (p.coeff e) ((le_totalDegree h).trans hp))
  rwa [← p.as_sum] at he

end Represents
end LogRank.ScaleFock
end

-- LogRank.ScaleFock.Products
noncomputable section
namespace LogRank.ScaleFock
open MvPolynomial Finset Matrix ScaleAlgebra CubeJets
open scoped Classical Matrix Kronecker

namespace Represents

variable {W : Type} [Fintype W] {a b n : ℕ}
  {p q : MvPolynomial W ℝ}

lemma word_inner (d e : Fin (n+1)) (x : Fin d.val → W) (y : Fin e.val → W) (r s : ℝ) :
    (r • wordVec d x) ⬝ᵥ (s • wordVec e y) =
      inner (monomial (counts x) r) (monomial (counts y) s) := by
  rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,word_gram,
    inner_monomial,coeff_monomial]
  by_cases h : counts x = counts y
  · rw [ite_eq_left h,ite_eq_left h.symm]
    ring
  rw [ite_eq_right h,ite_eq_right (Ne.symm h)]
  ring

lemma pairing {v z : Graded W n → ℝ} (h : Represents n p v) (g : Represents n q z) :
    v ⬝ᵥ z = inner p q := by
  induction h with
  | zero => rw [zero_dotProduct,inner_zero]
  | add _ _ ih jh => rw [add_dotProduct,inner_add_left,ih,jh]
  | word d x r =>
    induction g with
    | zero => rw [dotProduct_zero,inner_zero_right]
    | add _ _ ih jh => rw [dotProduct_add,inner_add_right,ih,jh]
    | word e y s => exact word_inner d e x y r s

lemma multiply {v : Graded W a → ℝ} {z : Graded W b → ℝ}
    (h : Represents a p v) (g : Represents b q z) :
    Represents (a+b) (p*q) (ScaleAlgebra.mul W a b *ᵥ prodVec v z) := by
  induction h with
  | zero =>
    rw [zero_mul,show prodVec 0 z = (0 : Graded W a × Graded W b → ℝ) by
      funext i; simp [prodVec],mulVec_zero]
    exact zero
  | @add p₁ p₂ v₁ v₂ _ _ ih jh =>
    rw [add_mul,show prodVec (v₁+v₂) z = prodVec v₁ z + prodVec v₂ z by
      funext i; simp [prodVec,add_mul],mulVec_add]
    exact ih.add jh
  | word d x r =>
    induction g with
    | zero =>
      rw [mul_zero,show prodVec (r • wordVec d x) 0 = (0 : Graded W a × Graded W b → ℝ) by
        funext i; simp [prodVec],mulVec_zero]
      exact zero
    | @add q₁ q₂ z₁ z₂ _ _ ih jh =>
      rw [mul_add,show prodVec (r • wordVec d x) (z₁+z₂) =
          prodVec (r • wordVec d x) z₁ + prodVec (r • wordVec d x) z₂ by
        funext i; simp [prodVec,mul_add],mulVec_add]
      exact ih.add jh
    | word e y s =>
      rw [monomial_mul_monomial,ScaleAlgebra.prodVec_scale,mulVec_smul,word_mul,
        ← counts_append]
      exact word (addDegree d e) (Fin.append x y) (r*s)

end Represents

end LogRank.ScaleFock
end

-- LogRank.ScaleFock.Main
noncomputable section
namespace LogRank.ScaleFock
open MvPolynomial Finset Matrix ScaleAlgebra CubeJets
open scoped Classical Matrix Kronecker

variable {I W : Type} [Fintype W]

def through (n : ℕ) (p : MvPolynomial W ℝ) :=
  ∑ e ∈ p.support with (e.sum fun _ k => k) ≤ n, monomial e (p.coeff e)

omit [Fintype W] in
lemma through_eq {n : ℕ} {p : MvPolynomial W ℝ} (h : p.totalDegree ≤ n) :
    through n p = p := by
  rw [through,filter_eq_self.mpr (fun _ he => (le_totalDegree he).trans h)]
  exact p.as_sum.symm

lemma through_exists (n : ℕ) (p : MvPolynomial W ℝ) :
    ∃ v, Represents n (through n p) v :=
  Represents.sum _ _ (fun e he => Represents.term e (p.coeff e) (mem_filter.mp he).2)

def embed (n : ℕ) (p : I → MvPolynomial W ℝ) : Matrix (Graded W n) I ℝ :=
  Matrix.of fun x i => (through_exists n (p i)).choose x

lemma embed_rep (n : ℕ) (p : I → MvPolynomial W ℝ) (i : I) :
    Represents n (through n (p i)) ((embed n p).col i) :=
  (through_exists n (p i)).choose_spec

theorem embed_symmetric (n : ℕ) (p : I → MvPolynomial W ℝ) :
    Symmetric (embed n p) := fun d x σ i => (embed_rep n p i).invariant d x σ

lemma embed_member (n : ℕ) (p : I → MvPolynomial W ℝ)
    (h : ∀ i, (p i).totalDegree ≤ n) (i : I) :
    Represents n (p i) ((embed n p).col i) := by
  simpa only [through_eq (h i)] using embed_rep n p i

theorem embed_gram (n : ℕ) (p : I → MvPolynomial W ℝ)
    (h : ∀ i, (p i).totalDegree ≤ n) (i j : I) :
    ((embed n p)ᵀ * embed n p) i j = inner (p i) (p j) :=
  (embed_member n p h i).pairing (embed_member n p h j)

lemma square_member (n : ℕ) (p : I → MvPolynomial W ℝ)
    (h : ∀ i, (p i).totalDegree ≤ n) (i : I × I) :
    Represents (n+n) (p i.1 * p i.2) ((square (embed n p)).col i) :=
  (embed_member n p h i.1).multiply (embed_member n p h i.2)

theorem square_gram (n : ℕ) (p : I → MvPolynomial W ℝ)
    (h : ∀ i, (p i).totalDegree ≤ n) (i j : I × I) :
    ((square (embed n p))ᵀ * square (embed n p)) i j =
      inner (p i.1 * p i.2) (p j.1 * p j.2) :=
  (square_member n p h i).pairing (square_member n p h j)

end LogRank.ScaleFock
end

-- LogRank.Heat.WeakSpec
noncomputable section
namespace LogRank.Heat
open Entropy Entropy.Law Finset Real
open scoped Classical

variable {G I Ω : Type} [Fintype G] [AddCommGroup G] [Fintype Ω]
  [Fintype I] [DecidableEq I]

structure Coupling (η : Law G) (μ : Law Ω) (X Y : Ω → I → G) : Prop where
  left : μ.push X = η.samples I
  right : μ.push Y = η.samples I
  same : ∀ x, 0 < μ x → ∑ i, X x i = ∑ i, Y x i

def view (X : Ω → I → G) (J : Finset I) (x : Ω) : J → G := fun j => X x j

def weak (μ : Law Ω) (X : Ω → I → G) (A : Ω → G) (K : ℝ) (i : I) (x : Ω) : Prop :=
  K ^ (-(1/50:ℝ)) ≤ (posterior μ (view X (univ.erase i)) x).push A (A x)

def regular (η : Law G) (K d : ℝ) (a : G) : Prop := K ^ (-2*d) ≤ η a

def WeakBound (η : Law G) (K d : ℝ) : Prop :=
  ∀ (Ω I : Type) [Fintype Ω] [Fintype I] [DecidableEq I]
    (μ : Law Ω) (X Y : Ω → I → G) (E : Ω → Prop) (J : Finset I) (i₀ : I),
    Coupling η μ X Y →
    10000 * (Fintype.card I:ℝ)^2 * d ≤ K ^ (1/20:ℝ) →
    K ^ (-(1/100:ℝ)) ≤ μ.prob E →
    (∀ x, 0 < μ x → E x → ∀ i, regular η K d (X x i) ∧ regular η K d (Y x i)) →
    (∀ x, 0 < μ x → E x → ∀ i ∉ J, weak μ X (fun y => Y y i₀) K i x) →
    truncH (μ.condition E) (fun x => ∑ j ∈ J, X x j) (fun x => Y x i₀) (log K/10)
      ≤ 1000 * d * log (2 * (Fintype.card I:ℝ)) ∧
    truncH (μ.condition E) (view X J) (fun x => Y x i₀) (log K/10)
      ≤ 1000 * d * log (2 * (Fintype.card I:ℝ))

end LogRank.Heat
end

-- LogRank.Stretched.Events
noncomputable section
namespace LogRank.Stretched
open Heat Entropy Entropy.Law Finset Real
open scoped Classical

variable {Ω B : Type} [Fintype Ω] (μ : Law Ω)

theorem prob_mono_on {P Q : Ω → Prop} (h : ∀ x, 0 < μ x → P x → Q x) :
    μ.prob P ≤ μ.prob Q := by
  rw [prob_E, prob_E]
  refine μ.E_mono fun x hx => ?_
  by_cases hp : P x
  · rw [ite_eq_left hp, ite_eq_left (h x hx hp)]
  rw [ite_eq_right hp]
  split <;> simp

theorem prob_congr_on {P Q : Ω → Prop} (h : ∀ x, 0 < μ x → (P x ↔ Q x)) :
    μ.prob P = μ.prob Q := by
  exact le_antisymm (prob_mono_on μ fun x hx => (h x hx).mp)
    (prob_mono_on μ fun x hx => (h x hx).mpr)

theorem prob_or (P Q : Ω → Prop) :
    μ.prob (fun x => P x ∨ Q x) ≤ μ.prob P + μ.prob Q := by
  rw [prob_E, prob_E, prob_E, ← E_add]
  exact μ.E_mono fun x _ => by by_cases hp : P x <;> by_cases hq : Q x <;> simp [hp,hq]

theorem prob_not (P : Ω → Prop) : μ.prob (fun x => ¬ P x) = 1 - μ.prob P := by
  rw [prob_E, prob_E, ← μ.E_const 1, ← E_sub]
  exact μ.E_congr fun x _ => by by_cases h : P x <;> simp [h]

theorem prob_union (s : Finset B) (P : B → Ω → Prop) :
    μ.prob (fun x => ∃ b ∈ s, P b x) ≤ ∑ b ∈ s, μ.prob (P b) := by
  simp only [prob_E]
  rw [← E_sum_finset]
  refine μ.E_mono fun x _ => ?_
  have hn (b : B) (_ : b ∈ s) : (0:ℝ) ≤ if P b x then 1 else 0 := by split <;> simp
  split
  · next h =>
    obtain ⟨b,hb,hx⟩ := h
    simpa only [ite_eq_left hx] using single_le_sum hn hb
  exact sum_nonneg hn

theorem prob_union_le (s : Finset B) (P : B → Ω → Prop) {b : ℝ}
    (h : ∀ i ∈ s, μ.prob (P i) ≤ b) :
    μ.prob (fun x => ∃ i ∈ s, P i x) ≤ s.card * b := by
  refine (prob_union μ s P).trans ?_
  simpa only [sum_const, nsmul_eq_mul] using sum_le_sum h

theorem prob_cond_mul (P Q : Ω → Prop) :
    μ.prob P * (μ.condition P).prob Q = μ.prob (fun x => P x ∧ Q x) := by
  rcases (μ.prob_nn P).eq_or_lt with h|h
  · rw [← h, zero_mul]
    exact le_antisymm (μ.prob_nn _) ((μ.prob_mono fun _ h => h.1).trans h.ge)
  rw [prob_E (μ.condition P), E_condition _ _ h, mul_div_cancel₀ _ h.ne', prob_E]
  exact μ.E_congr fun x _ => by by_cases hx : P x <;> simp [hx]

theorem prob_push [Fintype B] (f : Ω → B) (P : B → Prop) :
    (μ.push f).prob P = μ.prob (fun x => P (f x)) := by
  rw [prob_E, prob_E, E_push]

theorem prob_markov {f : Ω → ℝ} (hf : ∀ x, 0 ≤ f x) (P : Ω → Prop) {t : ℝ}
    (h : ∀ x, 0 < μ x → P x → t ≤ f x) : t * μ.prob P ≤ μ.E f := by
  rw [prob_E, ← E_mul_left]
  refine μ.E_mono fun x hx => ?_
  split
  · next hp => rw [mul_one]; exact h x hx hp
  rw [mul_zero]; exact hf x

variable {G I : Type} [Fintype G] [Fintype I] [DecidableEq I] {η : Law G}
  {d : ℕ} {K : ℝ} {μ : Law Ω} {X Y : Ω → I → G}

theorem coord_law (hc : μ.push X = η.samples I) (i : I) :
    μ.push (fun x => X x i) = η := by
  rw [show (fun x => X x i) = (fun z => z i) ∘ X from rfl, ← push_comp, hc]
  exact ext_E fun f => by rw [E_push]; exact E_tensor_coord (fun _ => η) i f

theorem irregular_single (hk : 1 ≤ K)
    (hs : ((univ.filter fun a => 0 < η a).card : ℝ) ≤ K^d) :
    η.prob (fun a => ¬ regular η K d a) ≤ K ^ (-(d:ℝ)) := by
  let s := univ.filter fun a => 0 < η a
  have h0 : 0 < K := zero_lt_one.trans_le hk
  calc
    _ ≤ ∑ a ∈ s, K ^ (-2*(d:ℝ)) := by
      rw [prob, sum_filter]
      refine sum_le_sum fun a _ => ?_
      by_cases h : 0 < η a
      · rw [ite_eq_left h]
        split
        · next hh => exact le_of_not_ge hh
        exact (rpow_pos_of_pos h0 _).le
      have hz := le_antisymm (le_of_not_gt h) (η.nn a)
      simp [hz]
    _ ≤ K^d * K ^ (-2*(d:ℝ)) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hs (rpow_pos_of_pos h0 _).le
    _ = _ := by
      rw [← rpow_natCast, ← rpow_add h0]
      congr 1
      ring

theorem irregular_bound [AddCommGroup G] (hc : Coupling η μ X Y) (hk : 1 ≤ K)
    (hs : ((univ.filter fun a => 0 < η a).card : ℝ) ≤ K^d) :
    μ.prob (fun x => ¬ ∀ i, regular η K d (X x i) ∧ regular η K d (Y x i)) ≤
       2 * (Fintype.card I:ℝ) * K ^ (-(d:ℝ)) := by
  have h (W : Ω → I → G) (hW : μ.push W = η.samples I) (i : I) :
      μ.prob (fun x => ¬ regular η K d (W x i)) ≤ K ^ (-(d:ℝ)) := by
    rw [← prob_push μ (fun x => W x i) (fun z => ¬ regular η K d z), coord_law hW]
    exact irregular_single hk hs
  let bad (i : I) (x : Ω) := ¬ regular η K d (X x i) ∨ ¬ regular η K d (Y x i)
  have he (x) : (¬ ∀ i, regular η K d (X x i) ∧ regular η K d (Y x i)) ↔
      ∃ i ∈ univ, bad i x := by simp only [bad, not_forall, not_and_or, mem_univ, true_and]
  simp_rw [he]
  refine (prob_union_le μ univ bad (b := K ^ (-(d:ℝ)) + K ^ (-(d:ℝ))) ?_).trans ?_
  · intro i _
    exact (prob_or μ _ _).trans (add_le_add (h X hc.left i) (h Y hc.right i))
  rw [card_univ]
  exact le_of_eq (by ring)

end LogRank.Stretched
end

-- LogRank.ScaleModel.Change
noncomputable section
namespace LogRank.ScaleModel
open Entropy CubeJets SongZhang SongZhang.Gram Finset Real
open scoped Classical Matrix

variable {X V : Type} [Fintype X] [Fintype V] {μ ν ρ : Law X} {a b c : ℝ}

def Shift (μ ν : Law X) (a : ℝ) : Prop := ∀ x, ν x ≤ exp a * μ x

lemma Shift.refl (μ : Law X) : Shift μ μ 0 := by
  intro x
  rw [exp_zero, one_mul]

lemma Shift.mono (h : Shift μ ν a) (hab : a ≤ b) : Shift μ ν b :=
  fun x => (h x).trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hab) (μ.nn x))

lemma Shift.trans (h : Shift μ ν a) (g : Shift ν ρ b) : Shift μ ρ (a+b) := by
  intro x
  rw [add_comm, exp_add, mul_assoc]
  exact (g x).trans (mul_le_mul_of_nonneg_left (h x) (exp_pos _).le)

lemma Shift.step (h : Shift μ ν a) (g : Shift ν ρ b) (hcost : a+b ≤ c) : Shift μ ρ c :=
  (h.trans g).mono hcost

lemma Shift.support (h : Shift μ ν a) {x : X} (hx : 0 < ν x) : 0 < μ x :=
  pos_of_mul_pos_right (hx.trans_le (h x)) (exp_pos _).le

lemma Shift.prob (h : Shift μ ν a) (P : X → Prop) : ν.prob P ≤ exp a * μ.prob P := by
  rw [Law.prob, Law.prob, mul_sum]
  exact sum_le_sum fun x _ => by split; exact h x; rw [mul_zero]

lemma Shift.condition {P : X → Prop} (hp : exp (-a) ≤ μ.prob P) :
    Shift μ (μ.condition P) a := by
  intro x
  refine (μ.condition_dom P ((exp_pos _).trans_le hp) x).trans ?_
  apply mul_le_mul_of_nonneg_right _ (μ.nn x)
  simpa only [one_div, exp_neg, inv_inv] using one_div_le_one_div_of_le (exp_pos _) hp

lemma Shift.on_set {P : X → Prop} (hp : exp (-a) ≤ μ.prob P) :
    ∃ ν : Law X, Shift μ ν a ∧ ∀ x, 0 < ν x → P x :=
  ⟨μ.condition P, Shift.condition hp, fun x hx =>
    ((μ.condition_pos_iff P ((exp_pos _).trans_le hp) x).mp hx).2⟩

lemma Shift.on_weight {P : X → Prop} (ha : 0 < a) (hp : a⁻¹ ≤ μ.prob P) :
    ∃ ν : Law X, Shift μ ν (log a) ∧ ∀ x, 0 < ν x → P x :=
  Shift.on_set (by rwa [exp_neg, exp_log ha])

lemma Shift.of_gap (μ : Law X) (f : X → ℝ) {t d L : ℝ}
    (hd : 0 < d) (hL : 0 < L) (h : t+d ≤ μ.E f)
    (hmax : ∀ x, 0 < μ x → f x ≤ t+L) :
    ∃ ν : Law X, Shift μ ν (log (L / d)) ∧ ∀ x, 0 < ν x → t ≤ f x := by
  apply Shift.on_weight (div_pos hL hd)
  rw [inv_div, div_le_iff₀ hL, mul_comm, ← add_le_add_iff_left t]
  refine h.trans ?_
  rw [Law.prob_E, ← Law.E_mul_left, ← μ.E_const t, ← Law.E_add]
  refine μ.E_mono fun x hx => ?_
  split
  · rw [mul_one]
    exact hmax x hx
  · next hn => rw [mul_zero, add_zero]; rw [Law.E_const] at hn; exact le_of_not_ge hn

def Bdd (μ : Law X) (v : X → V → ℝ) (b : ℝ) : Prop :=
  ∀ x, 0 < μ x → vnorm (v x) ≤ b

lemma Bdd.shift {v : X → V → ℝ} (h : Bdd μ v b) (g : Shift μ ν a) : Bdd ν v b :=
  fun x hx => h x (g.support hx)

lemma Bdd.mono {v : X → V → ℝ} (h : Bdd μ v b) (g : b ≤ c) : Bdd μ v c :=
  fun x hx => (h x hx).trans g

lemma vnorm_add (v w : V → ℝ) : vnorm (v + w) ≤ vnorm v + vnorm w := by
  rw [vnorm_iff (add_nonneg (vnorm_nn _) (vnorm_nn _)), add_dotProduct,
    dotProduct_add, dotProduct_add, dotProduct_comm w v, add_sq, vnorm_sq, vnorm_sq]
  linarith only [(le_abs_self _).trans (dot_bound v w)]

lemma vnorm_neg (v : V → ℝ) : vnorm (-v) = vnorm v := by
  simpa using vnorm_scale (-1) v

lemma vnorm_sub (v w : V → ℝ) : vnorm (v - w) ≤ vnorm v + vnorm w := by
  simpa only [sub_eq_add_neg, vnorm_neg] using vnorm_add v (-w)

lemma vnorm_small {U : Type} [Fintype U] {A : Matrix U V ℝ} (h : Small A) (v : V → ℝ) :
    vnorm (A *ᵥ v) ≤ vnorm v :=
  sqrt_le_sqrt (h v)

lemma Bdd.sub {v w : X → V → ℝ} (h : Bdd μ v a) (g : Bdd μ w b) :
    Bdd μ (v - w) (a+b) :=
  fun x hx => (vnorm_sub _ _).trans (add_le_add (h x hx) (g x hx))

lemma Bdd.add {v w : X → V → ℝ} (h : Bdd μ v a) (g : Bdd μ w b) :
    Bdd μ (v + w) (a+b) :=
  fun x hx => (vnorm_add _ _).trans (add_le_add (h x hx) (g x hx))

lemma Bdd.smul {v : X → V → ℝ} (h : Bdd μ v b) (a : ℝ) :
    Bdd μ (a • v) (|a| * b) := by
  intro x hx
  rw [Pi.smul_apply, vnorm_scale]
  exact mul_le_mul_of_nonneg_left (h x hx) (abs_nonneg a)

lemma Bdd.dot {v w : X → V → ℝ} (h : Bdd μ v a) (g : Bdd μ w b) (x : X) (hx : 0 < μ x) :
    |v x ⬝ᵥ w x| ≤ a*b :=
  (dot_bound _ _).trans
    (mul_le_mul (h x hx) (g x hx) (vnorm_nn _) ((vnorm_nn _).trans (h x hx)))

end LogRank.ScaleModel
end

-- LogRank.ScaleModel.Atoms
noncomputable section
namespace LogRank.ScaleModel
open Entropy CubeJets SongZhang SongZhang.Gram Finset Real
open scoped Classical Matrix

structure Dictionary (X V : Type) [Fintype X] [Fintype V] (D : ℝ) where
  atom : Law X → (X → V → ℝ) → Prop
  bound : ∀ {μ a}, atom μ a → Bdd μ a D
  restrict : ∀ {μ ν c a}, Shift μ ν c → atom μ a → atom ν a
  zero : ∀ μ, atom μ 0

namespace Dictionary
variable {X V : Type} [Fintype X] [Fintype V] {μ ν : Law X} {D c L θ : ℝ}
  {S : Dictionary X V D} {k n : ℕ} {a f y : X → V → ℝ}

def Mix (S : Dictionary X V D) (μ : Law X) (L : ℝ) (n : ℕ) (y : X → V → ℝ) : Prop :=
  ∃ (k : ℕ) (_ : k ≤ n) (w : Fin k → ℝ) (a : Fin k → X → V → ℝ),
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i) ≤ L ∧ (∀ i, S.atom μ (a i)) ∧
    ∀ x, y x = ∑ i, w i • a i x

lemma Mix.shift (h : S.Mix μ L n y) (g : Shift μ ν c) : S.Mix ν L n y := by
  obtain ⟨k, hk, w, a, hw, hl, ha, hy⟩ := h
  exact ⟨k, hk, w, a, hw, hl, fun i => S.restrict g (ha i), hy⟩

lemma Mix.mono (h : S.Mix μ L n y) (g : n ≤ k) : S.Mix μ L k y := by
  obtain ⟨m, hm, w, a, hw, hl, ha, hy⟩ := h
  exact ⟨m, hm.trans g, w, a, hw, hl, ha, hy⟩

lemma Mix.zero (S : Dictionary X V D) (μ : Law X) (hL : 0 ≤ L) :
    S.Mix μ L 0 0 := by
  refine ⟨0, le_rfl, 0, 0, fun i => Fin.elim0 i, ?_, fun i => Fin.elim0 i, ?_⟩ <;>
    simp [hL]

lemma Mix.update (h : S.Mix μ L n y) (ha : S.atom μ a)
    (hL : 0 ≤ L) (ht : 0 ≤ θ) (ht' : θ ≤ 1) :
    S.Mix μ L (n+1) (y + θ • (L • a - y)) := by
  obtain ⟨k, hk, w, b, hw, hl, hb, hy⟩ := h
  have hu := sub_nonneg.mpr ht'
  refine ⟨k+1, Nat.succ_le_succ hk,
    Fin.cons (θ*L) (fun i => (1-θ) * w i), Fin.cons a b, ?_, ?_, ?_, ?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact mul_nonneg ht hL
    | succ j => exact mul_nonneg hu (hw j)
  · rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, ← mul_sum]
    linarith only [mul_le_mul_of_nonneg_left hl hu]
  · intro i
    cases i using Fin.cases with
    | zero => exact ha
    | succ j => exact hb j
  · intro x
    rw [Fin.sum_univ_succ]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Fin.cons_zero,
      Fin.cons_succ, mul_smul, ← Finset.smul_sum, ← hy]
    rw [sub_smul, one_smul, smul_sub]
    abel

def Stationary (S : Dictionary X V D) (μ : Law X) (L c ε : ℝ)
    (f y : X → V → ℝ) : Prop :=
  ∀ ν : Law X, Shift μ ν c → ∀ a, S.atom ν a →
    ν.E (fun x => (f x - y x) ⬝ᵥ (L • a x - y x)) ≤ ε

end Dictionary
end LogRank.ScaleModel
end

-- LogRank.ScaleModel.Fit
noncomputable section
namespace LogRank.ScaleModel.Dictionary
open Entropy CubeJets SongZhang SongZhang.Gram Finset Real
open scoped Classical Matrix

variable {X V : Type} [Fintype X] [Fintype V] {μ ν : Law X} {D c L θ U ε d : ℝ}
  {S : Dictionary X V D} {k n : ℕ} {a f y : X → V → ℝ}

def Cap (μ : Law X) (f y : X → V → ℝ) (U : ℝ) : Prop :=
  ∀ x, 0 < μ x → (f x - y x) ⬝ᵥ (f x - y x) ≤ U

lemma Cap.shift (h : Cap μ f y U) (g : Shift μ ν c) : Cap ν f y U :=
  fun x hx => h x (g.support hx)

lemma Cap.nonneg (h : Cap μ f y U) : 0 ≤ U := by
  obtain ⟨x, hx⟩ := μ.exists_pos
  exact (dot_nn _).trans (h x hx)

lemma Cap.bdd (h : Cap μ f y U) (hD : 0 ≤ D) (hu : U ≤ D^2) : Bdd μ (f-y) D :=
  fun x hx => (vnorm_iff hD).mpr ((h x hx).trans hu)

lemma Cap.approx (h : Cap μ f y U) (hf : Bdd μ f D) (hD : 0 ≤ D)
    (hu : U ≤ D^2) : Bdd μ y (2*D) := by
  have g := hf.sub (h.bdd hD hu)
  rwa [sub_sub_cancel, ← two_mul] at g

private lemma decrease {z : X → V → ℝ} {R : ℝ}
    (h : Cap μ f y U) (hz : Bdd μ z R) (ht : 0 ≤ θ) (hr : θ * R^2 ≤ ε)
    (hgap : ε ≤ μ.E (fun x => (f x - y x) ⬝ᵥ z x)) :
    -U + θ*ε ≤ μ.E (fun x =>
      -((f x - (y + θ • z) x) ⬝ᵥ (f x - (y + θ • z) x))) := by
  have hg := mul_le_mul_of_nonneg_left hgap (show 0 ≤ 2*θ by positivity)
  calc
    _ ≤ -(U + θ^2*R^2) + 2*θ * μ.E (fun x => (f x - y x) ⬝ᵥ z x) := by
      linarith only [hg, mul_le_mul_of_nonneg_left hr ht]
    _ ≤ _ := by
      rw [← Law.E_mul_left, ← μ.E_const (-(U + θ^2*R^2)), ← Law.E_add]
      refine μ.E_mono fun x hx => ?_
      rw [Pi.add_apply, Pi.smul_apply, ← sub_sub, dot_sub_sq, dot_scale, dotProduct_smul,
        smul_eq_mul]
      have hq : z x ⬝ᵥ z x ≤ R^2 := by
        rw [← vnorm_sq]
        exact pow_le_pow_left₀ (vnorm_nn _) (hz x hx) _
      linarith only [h x hx, mul_le_mul_of_nonneg_left hq (sq_nonneg θ)]

private lemma improve (hD : 0 < D) (hL : 0 ≤ L)
    (ht : 0 ≤ θ) (hr : θ * (L*D + 2*D)^2 ≤ ε)
    (hd : 0 < d) (hd' : 2*d ≤ θ*ε) (hf : Bdd μ f D) (hy : Cap μ f y U)
    (hu : U ≤ D^2) (ha : S.atom μ a)
    (hgap : ε ≤ μ.E (fun x => (f x - y x) ⬝ᵥ (L • a x - y x))) :
    ∃ ν : Law X, Shift μ ν (log (D^2 / d)) ∧
      Cap ν f (y + θ • (L • a - y)) (U - d) := by
  let z := L • a - y
  let y' := y + θ • z
  have hz : Bdd μ z (L*D + 2*D) := by
    have hz := ((S.bound ha).smul L).sub (hy.approx hf hD.le hu)
    rwa [abs_of_nonneg hL] at hz
  have hg := decrease hy hz ht hr hgap
  have hU : -(U-d)+d ≤ -U+θ*ε := by linarith only [hd']
  have hm (x : X) (_ : 0 < μ x) :
      -((f x - y' x) ⬝ᵥ (f x - y' x)) ≤ -(U-d) + D^2 := by
    linarith only [dot_nn (f x - y' x), hd, hu]
  obtain ⟨ν, hn, hc⟩ := Shift.of_gap μ _ hd (sq_pos_of_pos hD) (hU.trans hg) hm
  exact ⟨ν, hn, fun x hx => neg_le_neg_iff.mp (hc x hx)⟩

theorem fit_aux (S : Dictionary X V D) (hD : 0 < D) (hL : 0 ≤ L)
    (ht : 0 ≤ θ) (ht' : θ ≤ 1) (hr : θ * (L*D + 2*D)^2 ≤ ε)
    (hd : 0 < d) (hd' : 2*d ≤ θ*ε) (hdD : d ≤ D^2)
    (hn : D^2 < (n:ℝ)*d) (hc : 0 ≤ c) (hf : Bdd μ f D) :
    ∃ (ν : Law X) (y : X → V → ℝ),
      Shift μ ν (n * (c + log (D^2/d))) ∧ S.Mix ν L n y ∧ Bdd ν (f-y) D ∧
        S.Stationary ν L c ε f y := by
  have hcost : 0 ≤ c + log (D^2/d) :=
    (add_nonneg hc (log_nonneg ((one_le_div hd).mpr hdD)))
  by_contra hno
  have step (k : ℕ) (hk : k ≤ n) :
      ∃ (ν : Law X) (y : X → V → ℝ), Shift μ ν (k * (c + log (D^2/d))) ∧
        S.Mix ν L k y ∧ Cap ν f y (D^2 - k*d) := by
    induction k with
    | zero =>
      refine ⟨μ, 0, by simpa using Shift.refl μ, Mix.zero S μ hL, ?_⟩
      intro x hx
      simpa using (vnorm_iff hD.le).mp (hf x hx)
    | succ k ih =>
      obtain ⟨ν, y, hν, hy, hcap⟩ := ih (Nat.le_of_succ_le hk)
      have hu : D^2 - k*d ≤ D^2 := sub_le_self _ (by positivity)
      have hfail : ¬ S.Stationary ν L c ε f y := by
        intro hs
        have kn : k ≤ n := Nat.le_of_succ_le hk
        exact hno ⟨ν, y, hν.mono (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr kn) hcost),
          hy.mono kn, hcap.bdd hD.le hu, hs⟩
      unfold Stationary at hfail
      push Not at hfail
      obtain ⟨ρ, hρ, a, ha, hgap⟩ := hfail
      obtain ⟨τ, hτ, he⟩ := improve hD hL ht hr hd hd' (hf.shift (hν.trans hρ))
        (hcap.shift hρ) hu ha hgap.le
      refine ⟨τ, y + θ • (L • a - y), (hν.trans (hρ.trans hτ)).mono ?_,
        (((hy.shift hρ).update ha hL ht ht').shift hτ), ?_⟩
      · rw [Nat.cast_succ, add_mul, one_mul]
      · rw [Nat.cast_succ, add_mul, one_mul, ← sub_sub]
        exact he
  obtain ⟨ν, y, _, _, hcap⟩ := step n le_rfl
  exact (not_le_of_gt hn) (sub_nonneg.mp hcap.nonneg)

def fraction (D L ε : ℝ) : ℝ := ε / (1+(L*D+2*D)^2)

def gain (D L ε : ℝ) : ℝ := fraction D L ε * ε / 2

def count (D L ε : ℝ) : ℕ := ⌈D^2 / gain D L ε⌉₊ + 1

def expense (D L ε c : ℝ) : ℝ := count D L ε * (c + log (D^2 / gain D L ε))

theorem fit (S : Dictionary X V D) (hD : 1 ≤ D) (hL : 0 ≤ L) (he : 0 < ε)
    (he' : ε ≤ 1) (hc : 0 ≤ c) (hf : Bdd μ f D) :
    ∃ (ν : Law X) (y : X → V → ℝ),
      Shift μ ν (expense D L ε c) ∧ S.Mix ν L (count D L ε) y ∧ Bdd ν (f-y) D ∧
        S.Stationary ν L c ε f y := by
  have hD' := zero_lt_one.trans_le hD
  have hr := sq_nonneg (L*D + 2*D)
  have ht : 0 < fraction D L ε := by unfold fraction; positivity
  have ht' : fraction D L ε ≤ 1 := by
    rw [fraction, div_le_iff₀ (by positivity)]
    linarith only [hr, he']
  have hd : 0 < gain D L ε := by unfold gain; positivity
  refine fit_aux S hD' hL ht.le ht' ?_ hd ?_ ?_ ?_ hc hf
  · rw [fraction, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith only [he]
  · rw [gain, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  · unfold gain
    linarith only [(mul_le_of_le_one_left he.le ht').trans he', one_le_pow₀ (n := 2) hD]
  · rw [← div_lt_iff₀ hd, count, Nat.cast_succ]
    exact (Nat.le_ceil _).trans_lt (lt_add_one _)

end LogRank.ScaleModel.Dictionary
end

-- LogRank.ScaleModel.Residual
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real
open scoped Classical Matrix

variable {X U V : Type} [Fintype X] [Fintype V] [Fintype U] {μ ν : Law X}
  {D c L ε : ℝ} {n : ℕ} {a b f y : X → V → ℝ}

def moment (μ : Law X) (f : X → V → ℝ) (g : X → U → ℝ) : Matrix V U ℝ :=
  ∑ x, μ x • vecMulVec (f x) (g x)

lemma moment_trace (μ : Law X) (f g : X → V → ℝ) :
    (moment μ f g).trace = μ.E (fun x => f x ⬝ᵥ g x) := by
  simp only [moment, trace_sum, trace_smul, trace_vecMulVec, smul_eq_mul, Law.E]

lemma moment_test (μ : Law X) (f : X → V → ℝ) (g : X → U → ℝ) (A : Matrix U V ℝ) :
    (moment μ f g * A).trace = μ.E (fun x => f x ⬝ᵥ (Aᵀ *ᵥ g x)) := by
  simp only [moment, Matrix.sum_mul, Matrix.smul_mul, vecMulVec_mul, trace_sum,
    trace_smul, trace_vecMulVec, smul_eq_mul, Law.E, mulVec_transpose]

omit [Fintype V] [Fintype U] in
lemma moment_transpose (μ : Law X) (f : X → V → ℝ) (g : X → U → ℝ) :
    (moment μ f g)ᵀ = moment μ g f := by
  simp only [moment, transpose_sum, transpose_smul, transpose_vecMulVec]

omit [Fintype V] in
lemma moment_self (μ : Law X) (f : X → V → ℝ) : moment μ f f = second μ f := rfl

namespace Dictionary
variable {S : Dictionary X V D}

def Contractive (S : Dictionary X V D) : Prop :=
  ∀ {μ a}, S.atom μ a → ∀ A : Mat V, Small A → S.atom μ (fun x => A *ᵥ a x)

lemma Contractive.mix (hS : S.Contractive) (h : S.Mix μ L n y) {A : Mat V} (ha : Small A) :
    S.Mix μ L n (fun x => A *ᵥ y x) := by
  obtain ⟨k, hk, w, a, hw, hl, hg, hy⟩ := h
  refine ⟨k, hk, w, fun i x => A *ᵥ a i x, hw, hl, fun i => hS (hg i) _ ha, ?_⟩
  intro x
  simp only [hy, mulVec_sum, mulVec_smul]

lemma Stationary.bound (h : S.Stationary μ L c ε f y) (g : Shift μ ν c)
    (ha : S.atom ν a) :
    L * ν.E (fun x => (f x-y x) ⬝ᵥ a x) ≤ ε + ν.E (fun x => (f x-y x) ⬝ᵥ y x) := by
  have hc := h ν g a ha
  simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul, Law.E_sub, Law.E_mul_left] at hc
  exact sub_le_iff_le_add.mp hc

lemma Stationary.mix (h : S.Stationary μ L c ε f y) (g : Shift μ ν c)
    (hL : 0 < L) (ha : S.Mix ν L n b) :
    ν.E (fun x => (f x-y x) ⬝ᵥ b x) ≤ ε + ν.E (fun x => (f x-y x) ⬝ᵥ y x) := by
  let z := ε + ν.E (fun x => (f x-y x) ⬝ᵥ y x)
  have hz : 0 ≤ z := by
    simpa [z] using h.bound g (S.zero ν)
  obtain ⟨k, _, w, a, hw, hl, hg, hb⟩ := ha
  apply le_of_mul_le_mul_left _ hL
  have he : ν.E (fun x => (f x-y x) ⬝ᵥ b x) =
      ∑ i, w i * ν.E (fun x => (f x-y x) ⬝ᵥ a i x) := by
    simpa only [hb, dotProduct_sum, dotProduct_smul, smul_eq_mul, Law.E_mul_left] using
      ν.E_sum_finset univ (fun i x => w i * ((f x-y x) ⬝ᵥ a i x))
  rw [he, mul_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hl hz)
  rw [Finset.sum_mul]
  exact sum_le_sum fun i _ => by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h.bound g (hg i)) (hw i)

lemma Stationary.nuclear_gap (h : S.Stationary μ L c ε f y) (g : Shift μ ν c)
    (hL : 0 < L) (hS : S.Contractive) (hy : S.Mix μ L n y) :
    nuclear (moment ν (f-y) y) - (moment ν (f-y) y).trace ≤ ε := by
  obtain ⟨O, ho, hm⟩ := polar_test (moment ν (f-y) y)
  rw [sub_le_iff_le_add, nuclear, ← hm, moment_test, moment_trace]
  exact h.mix g hL (hS.mix (hy.shift g) ho.transpose)

lemma Stationary.orthogonal {S : Dictionary X V 1}
    (h : S.Stationary μ L c ε f y) (g : Shift μ ν c)
    (hL : 0 < L) (hS : S.Contractive) (hf : Bdd μ f 1) (hr : Bdd μ (f-y) 1)
    (ha : S.atom ν a) :
    |ν.E (fun x => (f x-y x) ⬝ᵥ a x)| ≤ (ε+2)/L := by
  have hy : Bdd μ y 2 := by simpa only [sub_sub_cancel, one_add_one_eq_two] using hf.sub hr
  have hzy : ν.E (fun x => (f x-y x) ⬝ᵥ y x) ≤ 2 := by
    refine ν.E_le_of_forall_le fun x hx => (le_abs_self _).trans ?_
    simpa using (hr.shift g).dot (hy.shift g) x hx
  have hn : S.atom ν (-a) := by
    have ho : Small (-1 : Mat V) := by
      intro v
      rw [neg_mulVec, one_mulVec, neg_dotProduct, dotProduct_neg, neg_neg]
    simpa only [neg_mulVec, one_mulVec, Pi.neg_def] using hS ha (-1) ho
  rw [le_div_iff₀ hL, mul_comm, ← abs_of_pos hL, ← abs_mul, abs_le]
  refine ⟨?_, (h.bound g ha).trans (by linarith only [hzy])⟩
  have hs := h.bound g hn
  simp only [Pi.neg_apply, dotProduct_neg, Law.E_neg, mul_neg] at hs
  linarith only [hs,hzy]

end Dictionary
end LogRank.ScaleModel
end

-- LogRank.SongZhang.Observation
noncomputable section
namespace LogRank.SongZhang.Gram
open Entropy PowersEntropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder

variable {X Z T : Type} [Fintype X] [Fintype Z] [Fintype T]

structure Obs (p : Law X) (Z : Type) [Fintype Z] where
  q : Law Z
  post : Z → Law X
  mix : q.bind post = p

def variance (p : Law X) (f : X → ℝ) : ℝ := p.E fun x => (f x - p.E f)^2

lemma variance_le (p : Law X) (f : X → ℝ) (c : ℝ) :
    variance p f ≤ p.E (fun x => (f x - c)^2) := by
  have h (b : ℝ) : p.E (fun x => (f x - b)^2) =
      p.E (fun x => (f x)^2) - 2*b*p.E f + b^2 := by
    rw [← p.E_mul_left,← p.E_sub,← p.E_const (b^2),← p.E_add]
    exact p.E_congr fun _ _ => by ring
  rw [variance,h,h]
  linarith [sq_nonneg (p.E f - c)]

lemma variance_nonneg (p : Law X) (f : X → ℝ) : 0 ≤ variance p f :=
  p.E_nonneg fun _ => sq_nonneg _

namespace Obs
variable {p : Law X} (o : Obs p Z)

def cost : ℝ := o.q.E fun z => (o.post z).KL p

def risk (f : X → ℝ) : ℝ := o.q.E fun z => variance (o.post z) f

lemma ac {z : Z} (hz : 0 < o.q z) : (o.post z).AC p := by
  have h := o.q.ac_bind o.post hz
  rwa [o.mix] at h

lemma cost_nn : 0 ≤ o.cost := by
  exact o.q.le_E_of_forall_le fun z hz => Law.KL_nonneg (o.ac hz)

lemma avg (f : X → ℝ) : o.q.E (fun z => (o.post z).E f) = p.E f := by
  rw [← Law.E_bind,o.mix]

lemma avg_kl (r : Law X) :
    o.q.E (fun z => (o.post z).KL r) = o.cost + p.KL r := by
  rw [Law.KL_chain,o.mix,cost]

lemma risk_le (f : X → ℝ) (b : Z → ℝ) :
    o.risk f ≤ o.q.E (fun z => (o.post z).E fun x => (f x - b z)^2) :=
  o.q.E_mono fun z _ => variance_le _ f (b z)

lemma risk_nn (f : X → ℝ) : 0 ≤ o.risk f :=
  o.q.E_nonneg fun _ => variance_nonneg _ _

lemma risk_le_sq (f : X → ℝ) : o.risk f ≤ p.E (fun x => (f x)^2) := by
  simpa only [sub_zero,o.avg] using o.risk_le f (fun _ => 0)

lemma risk_triangle (f g : X → ℝ) :
    o.risk f ≤ 2 * p.E (fun x => (f x - g x)^2) + 2 * o.risk g := by
  refine (o.risk_le f fun z => (o.post z).E g).trans ?_
  rw [← o.avg,risk,← Law.E_mul_left,← Law.E_mul_left,← Law.E_add]
  refine o.q.E_mono fun z _ => ?_
  rw [variance,← Law.E_mul_left,← Law.E_mul_left,← Law.E_add]
  exact (o.post z).E_mono fun x _ => by nlinarith [sq_nonneg (f x - 2*g x + (o.post z).E g)]

def trivial (p : Law X) : Obs p Unit where
  q := Law.atom ()
  post := fun _ => p
  mix := Law.ext_E fun f => by rw [Law.E_bind,Law.atom_E]

lemma trivial_cost (p : Law X) : (trivial p).cost = 0 := by
  simp only [cost,trivial,Law.KL,sub_self,Law.E_const]

def refineBy (b : ∀ z : Z, Obs (o.post z) T) : Obs p (Z × T) where
  q := o.q.joint fun z => (b z).q
  post := fun zt => (b zt.1).post zt.2
  mix := by
    apply Law.ext_E
    intro f
    rw [Law.E_bind,Law.E_joint]
    simp only [avg]

lemma cost_refine (b : ∀ z : Z, Obs (o.post z) T) :
    (o.refineBy b).cost = o.cost + o.q.E (fun z => (b z).cost) := by
  simp only [cost,refineBy,Law.E_joint]
  rw [add_comm,← Law.E_add]
  exact o.q.E_congr fun z _ => (b z).avg_kl p

lemma risk_refine (b : ∀ z : Z, Obs (o.post z) T) (f : X → ℝ) :
    (o.refineBy b).risk f = o.q.E (fun z => (b z).risk f) := by
  simp only [risk,refineBy,Law.E_joint]

lemma risk_decrease (b : ∀ z : Z, Obs (o.post z) T) (f : X → ℝ) :
    (o.refineBy b).risk f ≤ o.risk f := by
  rw [risk_refine]
  exact o.q.E_mono fun z _ => (show (b z).risk f ≤ variance (o.post z) f by
    simpa only [avg,variance] using (b z).risk_le f (fun _ => (o.post z).E f))

def reveal (p : Law X) (F : X → T) : Obs p X where
  q := p
  post := Heat.posterior p F
  mix := Law.ext_E fun f => by rw [Law.E_bind,Heat.E_posterior]

lemma reveal_cost (p : Law X) (F : X → T) :
    (reveal p F).cost = (p.push F).H := by
  simp only [cost,reveal,Law.H,Law.E_push,← Law.E_neg]
  refine p.E_congr fun x hx => ?_
  have hf := Heat.fiber_pos p F hx
  rw [Law.push_eq_prob]
  conv_rhs => rw [← (Heat.posterior p F x).E_const (-log (p.prob (fun y => F y = F x)))]
  refine (Heat.posterior p F x).E_congr fun y hy => ?_
  obtain ⟨hp,he⟩ := (Heat.posterior_pos_iff p F hx y).mp hy
  rw [Heat.posterior_apply p F hx,ite_eq_left he,log_div hp.ne' hf.ne']
  ring

omit [Fintype T] in
lemma reveal_risk (p : Law X) (F : X → T) (g : T → ℝ) :
    (reveal p F).risk (g ∘ F) = 0 := by
  apply le_antisymm _ (risk_nn _ _)
  refine (risk_le _ _ (g ∘ F)).trans ?_
  refine p.E_le_of_forall_le fun x hx => ?_
  refine (Heat.posterior p F x).E_le_of_forall_le fun y hy => ?_
  simp only [Function.comp_apply,((Heat.posterior_pos_iff p F hx y).mp hy).2,sub_self]
  norm_num

end Obs
end LogRank.SongZhang.Gram
end

-- LogRank.SongZhang.Inverse
noncomputable section
namespace LogRank.SongZhang.Gram
open Entropy PowersEntropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B : Mat ι}

lemma left_inv (ha : A.PosDef) : A⁻¹ * A = 1 :=
  Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp ha.isUnit)

lemma right_inv (ha : A.PosDef) : A * A⁻¹ = 1 :=
  Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp ha.isUnit)

omit [Fintype ι] [DecidableEq ι] in
lemma pd_symm (ha : A.PosDef) : Aᵀ = A := symm_of_psd ha.posSemidef

lemma inv_symm (ha : A.PosDef) : (A⁻¹)ᵀ = A⁻¹ := pd_symm ha.inv

omit [DecidableEq ι] in
lemma quad_sub_vec (h : Aᵀ = A) (v w : ι → ℝ) :
    quad A (v - w) = quad A v + quad A w - 2 * (v ⬝ᵥ (A *ᵥ w)) := by
  rw [quad,quad,quad,mulVec_sub,sub_dotProduct,dotProduct_sub,dotProduct_sub,
    mv_dot A w v,h,dotProduct_comm (A *ᵥ w) v]
  ring

lemma quad_inv_opt (h : A.PosDef) (v : ι → ℝ) :
    quad A (A⁻¹ *ᵥ v) = quad A⁻¹ v := by
  rw [quad,mulVec_mulVec,right_inv h,one_mulVec,dotProduct_comm,quad]

lemma quad_inv_max (h : A.PosDef) (v w : ι → ℝ) :
    2 * (w ⬝ᵥ v) - quad A w ≤ quad A⁻¹ v := by
  have hh := quad_nonneg h.posSemidef (w - A⁻¹ *ᵥ v)
  rw [quad_sub_vec (pd_symm h),quad_inv_opt h,mulVec_mulVec,right_inv h,one_mulVec] at hh
  linarith

lemma Dom.inverse (h : Dom A B) (ha : A.PosDef) (hb : B.PosDef) : Dom B⁻¹ A⁻¹ := by
  intro v
  have h1 := quad_inv_max ha v (B⁻¹ *ᵥ v)
  have h2 := h (B⁻¹ *ᵥ v)
  rw [quad_inv_opt hb] at h2
  rw [dotProduct_comm,← quad] at h1
  linarith

lemma inv_root_mul (h : A.PosDef) :
    (root h.posSemidef)⁻¹ * (root h.posSemidef)⁻¹ = A⁻¹ := by
  have hr := root_pd h
  symm
  refine Matrix.inv_eq_right_inv ?_
  calc
    _ = root h.posSemidef * root h.posSemidef *
        ((root h.posSemidef)⁻¹ * (root h.posSemidef)⁻¹) := by rw [root_mul]
    _ = 1 := by
      rw [Matrix.mul_assoc,← Matrix.mul_assoc (root h.posSemidef) (root h.posSemidef)⁻¹,right_inv hr,
        Matrix.one_mul,right_inv hr]

lemma inv_root_gram (h : A.PosDef) :
    ((root h.posSemidef)⁻¹)ᵀ * (root h.posSemidef)⁻¹ = A⁻¹ := by
  rw [inv_symm (root_pd h),inv_root_mul h]

lemma inv_root_congr (h : A.PosDef) :
    ((root h.posSemidef)⁻¹)ᵀ * A * (root h.posSemidef)⁻¹ = 1 := by
  have hr := root_pd h
  rw [inv_symm hr]
  calc
    _ = (root h.posSemidef)⁻¹ * (root h.posSemidef * root h.posSemidef) *
        (root h.posSemidef)⁻¹ := by rw [root_mul]
    _ = 1 := by
      rw [← Matrix.mul_assoc,left_inv hr,Matrix.one_mul,right_inv hr]

end LogRank.SongZhang.Gram
end

-- LogRank.SongZhang.Covariance
noncomputable section
namespace LogRank.SongZhang.Gram
open Entropy PowersEntropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder

variable {X ι Z R : Type} [Fintype X] [Fintype ι] [Fintype Z] [Fintype R]

omit [Fintype ι] in
lemma second_psd (p : Law X) (v : X → ι → ℝ) : (second p v).PosSemidef :=
  posSemidef_sum _ fun x _ => (posSemidef_projector _).smul (p.nn x)

lemma quad_second (p : Law X) (v : X → ι → ℝ) (u : ι → ℝ) :
    quad (second p v) u = p.E (fun x => (u ⬝ᵥ v x)^2) := by
  simp only [second,quad_sum,quad_smul,quad_projector,Law.E,dotProduct_comm]

lemma trace_second (p : Law X) (v : X → ι → ℝ) (F : Mat ι) :
    p.E (fun x => quad F (v x)) = (F * second p v).trace := by
  simp only [second,Law.E,Finset.mul_sum,Matrix.mul_smul,trace_sum,trace_smul,
    quad_trace,smul_eq_mul]

lemma white_quad [DecidableEq ι] {p : Law X} {v : X → ι → ℝ} (h : White p v)
    (u : ι → ℝ) : p.E (fun x => (u ⬝ᵥ v x)^2) = u ⬝ᵥ u := by
  rw [← quad_second,h,quad_one]

lemma white_trace [DecidableEq ι] {p : Law X} {v : X → ι → ℝ} (h : White p v)
    (F : Mat ι) : p.E (fun x => quad F (v x)) = F.trace := by
  rw [trace_second,h,Matrix.mul_one]

def mean (p : Law X) (v : X → ι → ℝ) : ι → ℝ := ∑ x, p x • v x

lemma dot_mean (p : Law X) (v : X → ι → ℝ) (u : ι → ℝ) :
    u ⬝ᵥ mean p v = p.E (fun x => u ⬝ᵥ v x) := by
  simp only [mean,Law.E,dotProduct_sum,dotProduct_smul,smul_eq_mul]

namespace Obs
variable {p : Law X} (o : Obs p Z)

def cov (v : X → ι → ℝ) : Mat ι :=
  ∑ z, o.q z • second (o.post z) (fun x => v x - mean (o.post z) v)

omit [Fintype ι] in
lemma cov_psd (v : X → ι → ℝ) : (o.cov v).PosSemidef :=
  posSemidef_sum _ fun z _ => (second_psd _ _).smul (o.q.nn z)

lemma cov_eval (v : X → ι → ℝ) (u : ι → ℝ) :
    quad (o.cov v) u = o.risk (fun x => u ⬝ᵥ v x) := by
  simp only [cov,quad_sum,quad_smul,quad_second,dotProduct_sub,dot_mean,
    risk,variance,Law.E]

lemma cov_bound [DecidableEq ι] {v : X → ι → ℝ} (h : White p v) :
    Dom (o.cov v) 1 := by
  intro u
  rw [cov_eval,quad_one,← white_quad h u]
  exact o.risk_le_sq _

lemma cov_mono {o' : Obs p R} (h : ∀ f, o'.risk f ≤ o.risk f) (v : X → ι → ℝ) :
    Dom (o'.cov v) (o.cov v) := by
  intro u
  rw [cov_eval,cov_eval]
  exact h _

def withSign (s : X → ℝ) : Obs p (Z × X) :=
  o.refineBy fun z => reveal (o.post z) (fun x => decide (s x = 1))

lemma withSign_cost (s : X → ℝ) : (o.withSign s).cost ≤ o.cost + 1 := by
  rw [withSign,cost_refine]
  refine add_le_add le_rfl (o.q.E_le_of_forall_le fun z _ => ?_)
  rw [reveal_cost]
  refine le_trans (Law.H_le_log_card _ univ fun x _ => mem_univ x) ?_
  rw [card_univ,Fintype.card_bool,Nat.cast_ofNat]
  linarith [log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))]

lemma withSign_risk (s f : X → ℝ) : (o.withSign s).risk f ≤ o.risk f :=
  o.risk_decrease _ f

lemma withSign_zero (s : X → ℝ) (hs : ∀ x, (s x)^2 = 1) :
    (o.withSign s).risk s = 0 := by
  let F := fun x => decide (s x = 1)
  let g := fun b : Bool => if b then (1:ℝ) else -1
  have e : s = g ∘ F := by
    funext x
    rcases sq_eq_one_iff.mp (hs x) with t|t <;> simp [g,F,t]
  rw [withSign,risk_refine]
  change (o.q.E fun z => (reveal (o.post z) F).risk s) = _
  conv_lhs => enter [2,z]; arg 2; rw [e]
  simp only [reveal_risk,Law.E_const]

lemma withSign_identity (s f : X → ℝ) (hs : ∀ x, (s x)^2 = 1) :
    (o.withSign s).risk (fun x => s x * f x) = (o.withSign s).risk f := by
  let F := fun x => decide (s x = 1)
  rw [withSign,risk_refine,risk_refine]
  refine o.q.E_congr fun z _ => ?_
  refine (o.post z).E_congr fun x hx => ?_
  let r := Heat.posterior (o.post z) F x
  have h (y : X) (hy : 0 < r y) : s y = s x := by
    have t := ((Heat.posterior_pos_iff (o.post z) F hx y).mp hy).2
    rcases sq_eq_one_iff.mp (hs x) with h1|h1 <;>
      rcases sq_eq_one_iff.mp (hs y) with h2|h2 <;> norm_num [F,h1,h2] at t <;> simp [h1,h2]
  have he : r.E (fun y => s y * f y) = s x * r.E f := by
    rw [← r.E_mul_left]
    exact r.E_congr fun y hy => by rw [h y hy]
  change variance r _ = variance r _
  rw [variance,variance,he]
  exact r.E_congr fun y hy => by rw [h y hy,← mul_sub,mul_pow,hs,one_mul]

end Obs
end LogRank.SongZhang.Gram
end

-- LogRank.ScaleModel.Covariance
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real
open scoped Classical Matrix

variable {X V : Type} [Fintype X] [Fintype V] {μ ν : Law X}
  {D c L ε : ℝ} {n : ℕ} {r y f : X → V → ℝ}

lemma Bdd.trace_second (h : Bdd μ r D) : (second μ r).trace ≤ D^2 := by
  rw [← moment_self, moment_trace]
  refine μ.E_le_of_forall_le fun x hx => ?_
  rw [← vnorm_sq]
  exact pow_le_pow_left₀ (vnorm_nn _) (h x hx) _

lemma Bdd.nuclear (h : Bdd μ r D) (g : Bdd μ y L) :
    CubeJets.nuclear (moment μ r y) ≤ D*L := by
  obtain ⟨O, ho, hm⟩ := polar_test (moment μ r y)
  rw [CubeJets.nuclear, ← hm, moment_test]
  have ht : Bdd μ (fun x => Oᵀ *ᵥ y x) L :=
    fun x hx => (vnorm_small ho.transpose _).trans (g x hx)
  exact μ.E_le_of_forall_le fun x hx => (le_abs_self _).trans (h.dot ht x hx)

lemma polar_adjustment (M : Mat V) (h : nuclear M - M.trace ≤ ε) :
    ∃ P : Mat V, P.PosSemidef ∧ P.trace ≤ 2*nuclear M ∧
      (P - (M + Mᵀ)).PosSemidef ∧ (P - (M + Mᵀ)).trace ≤ 2*ε := by
  let H := root (cogram_psd M)
  have hh : H.PosSemidef := root_psd _
  have he : H * Hᵀ = M * Mᵀ := by rw [symm_of_psd hh]; exact root_mul _
  obtain ⟨U, hu, hU⟩ : ∃ U : Mat V, H * U = M ∧ Small U := by
    have hb := factor (show Dom (M * Mᵀ) (H * Hᵀ) by rw [he]; exact Dom.refl _)
    exact ⟨_, hb⟩
  let P := H + Uᵀ * H * U
  have htr : P.trace ≤ 2*nuclear M := by
    have hlo := (le_abs_self _).trans (psd_contract hh (hU.comp hU.transpose))
    rw [Matrix.trace_mul_comm H] at hlo
    change P.trace ≤ 2*H.trace
    rw [trace_add, Matrix.trace_mul_cycle]
    linarith only [hlo]
  refine ⟨P, hh.add (psd_compress hh U), htr, ?_, ?_⟩
  · have hp : P - (M + Mᵀ) = (1-U)ᵀ * H * (1-U) := by
      have hu' : Uᵀ * H = Mᵀ := by rw [← hu, transpose_mul, symm_of_psd hh]
      unfold P
      rw [transpose_sub, transpose_one, Matrix.sub_mul, Matrix.one_mul,
        Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hu, hu']
      abel
    rw [hp]
    exact psd_compress hh _
  · rw [trace_sub, trace_add M, trace_transpose]
    linarith only [htr,h]

theorem covariance (hr : Bdd μ r 1) (hy : Bdd μ y 2)
    (h : nuclear (moment μ r y) - (moment μ r y).trace ≤ ε) :
    ∃ Γ : Mat V, Γ.PosSemidef ∧ Γ.trace ≤ 5 ∧
      let Δ := Γ - (second μ r + moment μ r y + moment μ y r)
      Δ.PosSemidef ∧ Δ.trace ≤ 2*ε := by
  obtain ⟨P, hp, ht, hd, he⟩ := polar_adjustment _ h
  refine ⟨second μ r + P, (second_psd μ r).add hp, ?_, ?_⟩
  · rw [trace_add]
    linarith only [hr.trace_second, hr.nuclear hy, ht]
  · dsimp only
    rw [add_assoc (second μ r), add_sub_add_left_eq_sub, ← moment_transpose μ r y]
    exact ⟨hd, he⟩

namespace Dictionary

theorem residual_fit (S : Dictionary X V 1) (hS : S.Contractive)
    (hf : Bdd μ f 1) (he : 0 < ε) (he' : ε ≤ 1) (hc : 0 ≤ c) :
    ∃ (ν : Law X) (y : X → V → ℝ),
      Shift μ ν (expense 1 (4/ε) ε c) ∧ S.Mix ν (4/ε) (count 1 (4/ε) ε) y ∧
      Bdd ν (f-y) 1 ∧ Bdd ν y 2 ∧
      ∀ ρ : Law X, Shift ν ρ c →
        (∀ a, S.atom ρ a → |ρ.E (fun x => (f x-y x) ⬝ᵥ a x)| ≤ ε) ∧
          ∃ Γ : Mat V, Γ.PosSemidef ∧ Γ.trace ≤ 5 ∧
            let Δ := Γ - (second ρ (f-y) + moment ρ (f-y) y + moment ρ y (f-y))
            Δ.PosSemidef ∧ Δ.trace ≤ 2*ε := by
  have hL : 0 < 4 / ε := by positivity
  obtain ⟨ν, y, hn, hm, hr, hs⟩ := S.fit le_rfl hL.le he he' hc hf
  have hy : Bdd ν y 2 := by
    simpa only [sub_sub_cancel, one_add_one_eq_two] using (hf.shift hn).sub hr
  refine ⟨ν, y, hn, hm, hr, hy, fun ρ hρ =>
    ⟨fun a ha => (hs.orthogonal hρ hL hS (hf.shift hn) hr ha).trans ?_,
    covariance (hr.shift hρ) (hy.shift hρ) (hs.nuclear_gap hρ hL hS hm)⟩⟩
  rw [div_le_iff₀ hL, mul_div_cancel₀ _ he.ne']
  linarith only [he']

end Dictionary
end LogRank.ScaleModel
end

-- LogRank.PowersEntropy.ComparisonSpec
noncomputable section
namespace LogRank.PowersEntropy
open Entropy Matrix Finset Real
open scoped Classical Matrix

variable {ι X J : Type} [Fintype ι] [Fintype X] [Fintype J] [DecidableEq ι]

def testKL (p q : J → ℝ) (ε : ℝ) : ℝ :=
  ∑ j, p j * log (p j / (q j + ε))

def ProductComparison : Prop :=
  ∀ {X ι J : Type} [Fintype X] [Fintype ι] [Fintype J] [DecidableEq ι]
    (e : Ensemble X ι) {m N : ℕ} {C c K ε : ℝ}
    (M : Measurement J (Fin m → ι)),
    0 < m → 0 < N → 0 < ε → 0 ≤ C → e.Isotropic 4 → e.Cap C c K →
    Fintype.card J * (m:ℝ) * C * exp (-c * K * (ε/m)^2) ≤ ε^N →
    (N:ℝ) * testKL (M.mass (e.ρ m))
      (fun j => 4^m * (M.F j).trace / (Fintype.card ι:ℝ)^m) ε ≤
      m * e.H N - e.H (m*N) + log 2

def firstVec (m : ℕ) (v w : ι → ℝ) : (Fin (m+1) → ι) → ℝ :=
  tensorVec (Fin.cons v (fun _ : Fin m => w))

def SplitComparison : Prop :=
  ∀ {X ι J : Type} [Fintype X] [Fintype ι] [Fintype J] [DecidableEq ι]
    (e : Ensemble X ι) {m N : ℕ} {C c K ε : ℝ}
    (M : Measurement J (Fin (m+1) → ι)) (q : J → ℝ),
    0 < N → 0 < ε → 0 ≤ C → e.Cap C c K →
    (∀ j z, 0 < e.μ z →
      e.μ.E (fun x => quad (M.F j) (firstVec m (e.s x) (e.s z))) ≤ q j) →
    Fintype.card J * C * exp (-c * K * ε^2) ≤ ε^N →
    (N:ℝ) * testKL (M.mass (e.ρ (m+1))) q ε ≤
      e.H N + e.H (m*N) - e.H ((m+1)*N) + log 2

def Diminishing : Prop :=
  ∀ {X ι : Type} [Fintype X] [Fintype ι] [DecidableEq ι] (e : Ensemble X ι) (n : ℕ),
    e.H (n+2) - e.H (n+1) ≤ e.H (n+1) - e.H n

end LogRank.PowersEntropy
end

-- LogRank.PowersEntropy.Resolution
noncomputable section
namespace LogRank.PowersEntropy
open Entropy Matrix Finset Real
open scoped Classical Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

structure Resolution (ρ : State ι) where
  W : Mat ι
  w : ι → ℝ
  left : Wᵀ * W = 1
  right : W * Wᵀ = 1
  decomp : W * diagonal w * Wᵀ = ρ.A

namespace State

variable (ρ : State ι)

def resolution : Resolution ρ := ⟨ρ.U,ρ.eigen,ρ.U_left,ρ.U_right,ρ.spectral⟩

lemma rank_eq : ρ.A.rank = (univ.filter fun i => ρ.eigen i ≠ 0).card := by
  rw [ρ.psd.isHermitian.rank_eq_card_non_zero_eigs,Fintype.card_subtype]
  rfl

lemma H_le_log_rank : ρ.H ≤ log (ρ.A.rank:ℝ) := by
  rw [H_spectrum,rank_eq]
  exact ρ.spectrum.H_le_log_card _ (fun i hi => mem_filter.mpr ⟨mem_univ _,hi.ne'⟩)

lemma rank_pos : 0 < ρ.A.rank := by
  obtain ⟨i,hi⟩ := ρ.spectrum.exists_pos
  rw [rank_eq]
  exact card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi.ne'⟩⟩

end State

namespace Resolution
variable {ρ : State ι} (D E : Resolution ρ)

lemma act : ρ.A * D.W = D.W * diagonal D.w := by
  rw [← D.decomp,Matrix.mul_assoc,D.left,Matrix.mul_one]

lemma act' : D.Wᵀ * ρ.A = diagonal D.w * D.Wᵀ := by
  rw [← D.decomp,← Matrix.mul_assoc,← Matrix.mul_assoc,D.left,one_mul]

lemma commute :
    diagonal D.w * (D.Wᵀ * E.W) = (D.Wᵀ * E.W) * diagonal E.w := by
  rw [← Matrix.mul_assoc,← D.act',Matrix.mul_assoc,E.act,Matrix.mul_assoc]

lemma commute_fun (f : ℝ → ℝ) :
    diagonal (f ∘ D.w) * (D.Wᵀ * E.W) = (D.Wᵀ * E.W) * diagonal (f ∘ E.w) := by
  ext i j
  have h := congrArg (fun M : Mat ι => M i j) (D.commute E)
  rw [diagonal_mul,mul_diagonal,mul_comm (D.w i)] at h
  rw [diagonal_mul,mul_diagonal,mul_comm (f ∘ D.w <| i)]
  by_cases hz : (D.Wᵀ * E.W) i j = 0
  · rw [hz,zero_mul,zero_mul]
  exact congrArg (fun z => (D.Wᵀ * E.W) i j * f z) (mul_left_cancel₀ hz h)

lemma agrees (f : ℝ → ℝ) :
    D.W * diagonal (f ∘ D.w) * D.Wᵀ = E.W * diagonal (f ∘ E.w) * E.Wᵀ := by
  have h := congrArg (fun T : Mat ι => D.W * T * E.Wᵀ) (D.commute_fun E f)
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ E.W,
    E.right,Matrix.mul_one,← Matrix.mul_assoc D.W,← Matrix.mul_assoc D.W,
    D.right,one_mul] at h
  exact h

lemma logM : ρ.logM = D.W * diagonal (log ∘ D.w) * D.Wᵀ :=
  ρ.resolution.agrees D log

lemma trace_test (F : Mat ι) : (F * ρ.A).trace = ∑ i, (D.Wᵀ * F * D.W) i i * D.w i := by
  rw [← D.decomp,← Matrix.mul_assoc,← Matrix.mul_assoc,trace_mul_cycle,
    ← Matrix.mul_assoc]
  simp only [Matrix.trace,diag_apply,mul_diagonal]

lemma H_eq : ρ.H = -∑ i, D.w i * log (D.w i) := by
  rw [← neg_inj,← ρ.trace_log_self,D.logM,← D.decomp,← Matrix.mul_assoc,
    ← Matrix.mul_assoc,Matrix.mul_assoc (D.W * diagonal D.w),D.left,Matrix.mul_one,
    Matrix.mul_assoc D.W,diagonal_mul_diagonal,trace_mul_cycle,D.left,
    one_mul,trace_diagonal,neg_neg]
  rfl

end Resolution
end LogRank.PowersEntropy
end

-- LogRank.PowersEntropy.Tensor.Reindex
noncomputable section
namespace LogRank.PowersEntropy
open Entropy Matrix Finset Real
open scoped Classical Matrix

variable {ι κ X : Type} [Fintype ι] [Fintype κ] [Fintype X]

lemma trace_submatrix (f : ι ≃ κ) (A : Mat κ) : (A.submatrix f f).trace = A.trace :=
  Equiv.sum_comp f (fun j => A j j)

lemma quad_submatrix (f : ι ≃ κ) (A : Mat κ) (v : ι → ℝ) :
    quad (A.submatrix f f) v = quad A (v ∘ f.symm) := by
  rw [quad_trace,quad_trace,← trace_submatrix f (A * _),submatrix_mul _ _ _ f _ f.bijective]
  have he : (projector (v ∘ f.symm)).submatrix f f = projector v := by
    ext i j
    simp [projector,vecMulVec_apply]
  rw [he]

namespace State
variable (ρ σ : State κ) (f : ι ≃ κ)

lemma ext {ρ σ : State κ} (h : ρ.A = σ.A) : ρ = σ := by
  cases ρ
  cases σ
  congr 1

def pull : State ι where
  A := ρ.A.submatrix f f
  psd := ρ.psd.submatrix f
  tr := (trace_submatrix f ρ.A).trans ρ.tr

lemma pull_ac (h : ρ.AC σ) : (ρ.pull f).AC (σ.pull f) := by
  intro v hv
  simp only [pull,quad_submatrix] at hv ⊢
  exact h _ hv

variable [DecidableEq ι] [DecidableEq κ]

def pullResolution : Resolution (ρ.pull f) where
  W := ρ.U.submatrix f f
  w := ρ.eigen ∘ f
  left := by
    rw [transpose_submatrix,← submatrix_mul _ _ _ f _ f.bijective,ρ.U_left,
      submatrix_one _ f.injective]
  right := by
    rw [transpose_submatrix,← submatrix_mul _ _ _ f _ f.bijective,ρ.U_right,
      submatrix_one _ f.injective]
  decomp := by
    rw [transpose_submatrix,← submatrix_diagonal _ f f.injective,
      ← submatrix_mul _ _ _ f _ f.bijective,← submatrix_mul _ _ _ f _ f.bijective,ρ.spectral]
    rfl

lemma pull_H : (ρ.pull f).H = ρ.H := by
  rw [(ρ.pullResolution f).H_eq,H]
  exact congrArg Neg.neg (Equiv.sum_comp f (fun j => ρ.eigen j * log (ρ.eigen j)))

lemma pull_logM : (ρ.pull f).logM = ρ.logM.submatrix f f := by
  rw [(ρ.pullResolution f).logM,logM,submatrix_mul _ _ _ f _ f.bijective,
    submatrix_mul _ _ _ f _ f.bijective,submatrix_diagonal _ f f.injective]
  change ρ.U.submatrix f f * _ * (ρ.U.submatrix f f)ᵀ = _
  rw [transpose_submatrix]
  rfl

lemma pull_rel : (ρ.pull f).rel (σ.pull f) = ρ.rel σ := by
  rw [rel_eq,rel_eq,pull_H,pull_logM]
  change _ - (ρ.A.submatrix f f * _).trace = _
  rw [← submatrix_mul _ _ _ f _ f.bijective,trace_submatrix]

end State

lemma Ensemble.state_apply (e : Ensemble X ι) (i j : ι) :
    e.state.A i j = e.μ.E (fun x => e.s x i * e.s x j) := by
  simp only [state,projector,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    vecMulVec_apply,Law.E]

lemma Ensemble.state_pull (e : Ensemble X ι) (d : Ensemble X κ) (f : ι ≃ κ)
    (hμ : e.μ = d.μ) (hs : ∀ x i, e.s x i = d.s x (f i)) :
    e.state = d.state.pull f := by
  have he : e.state.A = (d.state.pull f).A := by
    ext i j
    simp only [state_apply,State.pull,submatrix_apply,hμ,hs]
  exact State.ext he

variable {I : Type} [Fintype I] [DecidableEq I] [DecidableEq ι]

lemma Ensemble.H_copies (e : Ensemble X ι) (I : Type) [Fintype I] [DecidableEq I] :
    (e.copies I).state.H = e.H (Fintype.card I) := by
  let f := Fintype.equivFin I
  let g : (I → ι) ≃ (Fin (Fintype.card I) → ι) := Equiv.arrowCongr f (Equiv.refl ι)
  have he : (e.copies I).state = (e.ρ (Fintype.card I)).pull g := by
    apply Ensemble.state_pull (e.copies I) (e.copies (Fin (Fintype.card I))) g rfl
    intro x i
    change (∏ a : I, e.s x (i a)) = ∏ a, e.s x (i (f.symm a))
    exact (Equiv.prod_comp f.symm (fun a => e.s x (i a))).symm
  rw [he,State.pull_H,H]

end LogRank.PowersEntropy
end

-- LogRank.PowersEntropy.Tensor.Products
noncomputable section
namespace LogRank.PowersEntropy
open Entropy Matrix Finset Real
open scoped Classical Matrix

variable {I : Type} [Fintype I] {β : I → Type}

def productVec (v : ∀ i, β i → ℝ) : (∀ i, β i) → ℝ := fun x => ∏ i, v i (x i)

def productMat (M : ∀ i, Mat (β i)) : Mat (∀ i, β i) :=
  Matrix.of fun x y => ∏ i, M i (x i) (y i)

lemma productMat_transpose (M : ∀ i, Mat (β i)) :
    (productMat M)ᵀ = productMat (fun i => (M i)ᵀ) := rfl

section
variable [∀ i, DecidableEq (β i)]

lemma productMat_diag (d : ∀ i, β i → ℝ) :
    productMat (fun i => diagonal (d i)) = diagonal (productVec d) := by
  ext x y
  by_cases h : x = y
  · subst y
    simp [productMat,productVec]
  rw [diagonal_apply_ne _ h]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact prod_eq_zero (mem_univ i) (diagonal_apply_ne _ hi)

lemma productMat_one : productMat (fun i => (1 : Mat (β i))) = 1 := by
  ext x y
  by_cases h : x = y
  · subst y
    simp [productMat]
  rw [Matrix.one_apply_ne h]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact prod_eq_zero (mem_univ i) (Matrix.one_apply_ne hi)

end

section
variable [DecidableEq I] [∀ i, Fintype (β i)]

lemma productMat_mul (M N : ∀ i, Mat (β i)) :
    productMat M * productMat N = productMat (fun i => M i * N i) := by
  ext x y
  simp only [productMat,Matrix.mul_apply,of_apply,← prod_mul_distrib,Fintype.prod_sum]

lemma productVec_dot (v w : ∀ i, β i → ℝ) :
    productVec v ⬝ᵥ productVec w = ∏ i, v i ⬝ᵥ w i := by
  simp only [productVec,dotProduct,← prod_mul_distrib,Fintype.prod_sum]

lemma productMat_mulVec (M : ∀ i, Mat (β i)) (v : ∀ i, β i → ℝ) :
    productMat M *ᵥ productVec v = productVec fun i => M i *ᵥ v i := by
  funext x
  simp only [productMat,productVec,Matrix.mulVec,dotProduct,of_apply,
    ← prod_mul_distrib,Fintype.prod_sum]

lemma quad_product (M : ∀ i, Mat (β i)) (v : ∀ i, β i → ℝ) :
    quad (productMat M) (productVec v) = ∏ i, quad (M i) (v i) := by
  rw [quad,productMat_mulVec,productVec_dot]
  rfl

lemma tensor_E_prod (p : ∀ i, Law (β i)) (f : ∀ i, β i → ℝ) :
    (Law.tensor p).E (productVec f) = ∏ i, (p i).E (f i) := by
  simp only [Law.E,Law.tensor_apply,productVec,← prod_mul_distrib,Fintype.prod_sum]

lemma samples_E_prod {X : Type} [Fintype X] (μ : Law X) (f : I → X → ℝ) :
    (μ.samples I).E (fun x => ∏ i, f i (x i)) = ∏ i, μ.E (f i) :=
  tensor_E_prod (fun _ => μ) f

lemma tensor_E_log (p q : ∀ i, Law (β i)) (h : ∀ i, (p i).AC (q i)) :
    (Law.tensor p).E (fun x => log (Law.tensor q x)) =
      ∑ i, (p i).E (fun x => log (q i x)) := by
  have he : (Law.tensor p).E (fun x => log (Law.tensor q x)) =
      (Law.tensor p).E (fun x => ∑ i, log (q i (x i))) := by
    refine (Law.tensor p).E_congr fun x hx => ?_
    rw [Law.tensor_apply,log_prod (fun i _ => (h i _ (Law.tensor_pos p hx i)).ne')]
  rw [he,Law.E_sum]
  exact sum_congr rfl fun i _ => Law.E_tensor_coord p i (fun x => log (q i x))

end

namespace State

variable [DecidableEq I] [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
  (d : ∀ i, State (β i)) (ρ : State (∀ i, β i))

def productResolution (h : ρ.A = productMat fun i => (d i).A) :
    Resolution ρ where
  W := productMat fun i => (d i).U
  w := productVec fun i => (d i).eigen
  left := by
    rw [productMat_transpose,productMat_mul]
    simp only [U_left,productMat_one]
  right := by
    rw [productMat_transpose,productMat_mul]
    simp only [U_right,productMat_one]
  decomp := by
    rw [productMat_transpose,← productMat_diag,productMat_mul,productMat_mul]
    simp only [spectral,h]

lemma product_H (h : ρ.A = productMat fun i => (d i).A) :
    ρ.H = ∑ i, (d i).H := by
  rw [(productResolution d ρ h).H_eq]
  exact Law.H_tensor (fun i => (d i).spectrum)

end State
end LogRank.PowersEntropy
end

-- LogRank.PowersEntropy.DPI.Overlap
noncomputable section
namespace LogRank.PowersEntropy
open Entropy Matrix Finset Real
open scoped Classical Matrix

variable {ι κ : Type} [Fintype ι]

lemma quad_col (F : Mat ι) (T : Matrix ι κ ℝ) (j : κ) :
    quad F (T.col j) = (Tᵀ * F * T) j j := by
  rw [Matrix.mul_assoc,Matrix.mul_apply,quad,dotProduct]
  exact sum_congr rfl fun i _ => rfl

lemma sandwich_diag [DecidableEq ι] (T : Matrix ι κ ℝ) (d : ι → ℝ) (j : κ) :
    (Tᵀ * diagonal d * T) j j = ∑ i, d i * (T i j)^2 := by
  rw [Matrix.mul_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_diagonal,transpose_apply]
  ring

namespace State
variable [DecidableEq ι] (ρ σ : State ι)

lemma quad_eigen (j : ι) : quad ρ.A (ρ.U.col j) = ρ.eigen j := by
  rw [quad_col,← ρ.spectral,← Matrix.mul_assoc,← Matrix.mul_assoc,
    ρ.U_left,one_mul,Matrix.mul_assoc,ρ.U_left,Matrix.mul_one,diagonal_apply_eq]

lemma quad_spectral {κ : Type} (T : Matrix ι κ ℝ) (j : κ) :
    quad ρ.A (T.col j) = ∑ i, ρ.eigen i * ((ρ.Uᵀ * T) i j)^2 := by
  rw [quad_col,← ρ.spectral,← sandwich_diag,transpose_mul,transpose_transpose]
  simp only [Matrix.mul_assoc]

end State

namespace DPI

variable [DecidableEq ι] (ρ σ : State ι)

def overlap : Mat ι := σ.Uᵀ * ρ.U

def weight (i j : ι) : ℝ := ρ.eigen i * (overlap ρ σ j i)^2

lemma weight_nn (i j : ι) : 0 ≤ weight ρ σ i j :=
  mul_nonneg (ρ.eigen_nonneg i) (sq_nonneg _)

lemma overlap_left : (overlap ρ σ)ᵀ * overlap ρ σ = 1 := by
  rw [overlap,transpose_mul,transpose_transpose,Matrix.mul_assoc,← Matrix.mul_assoc σ.U,
    σ.U_right,one_mul,ρ.U_left]

lemma overlap_norm (i : ι) : ∑ j, (overlap ρ σ j i)^2 = 1 := by
  have h := congrArg (fun M : Mat ι => M i i) (overlap_left ρ σ)
  simpa only [Matrix.mul_apply,transpose_apply,← sq,Matrix.one_apply_eq] using h

lemma weight_row (i : ι) : ∑ j, weight ρ σ i j = ρ.eigen i := by
  rw [show (∑ j, weight ρ σ i j) = ρ.eigen i * ∑ j, (overlap ρ σ j i)^2 from
    (Finset.mul_sum _ _ _).symm,overlap_norm,mul_one]

lemma weight_sum : ∑ i, ∑ j, weight ρ σ i j = 1 := by
  simp only [weight_row,ρ.eigen_sum]

lemma quad_overlap (j : ι) : quad ρ.A (σ.U.col j) = ∑ i, weight ρ σ i j := by
  rw [ρ.quad_spectral]
  refine sum_congr rfl fun i _ => ?_
  rw [weight,overlap,← transpose_apply (σ.Uᵀ * ρ.U) i j,transpose_mul,transpose_transpose]

variable {ρ σ}

lemma weight_eq_zero (h : ρ.AC σ) (i j : ι) (hb : σ.eigen j = 0) :
    weight ρ σ i j = 0 := by
  have he := h _ ((σ.quad_eigen j).trans hb)
  rw [quad_overlap] at he
  exact (sum_eq_zero_iff_of_nonneg (fun i _ => weight_nn ρ σ i j)).mp he i (mem_univ _)

lemma weight_pos (h : ρ.AC σ) {i j : ι} (hw : weight ρ σ i j ≠ 0) :
    0 < ρ.eigen i ∧ 0 < σ.eigen j := by
  refine ⟨lt_of_le_of_ne (ρ.eigen_nonneg i) (fun he => hw ?_),
    lt_of_le_of_ne (σ.eigen_nonneg j) (fun he => hw (weight_eq_zero h i j he.symm))⟩
  rw [weight,← he,zero_mul]

variable (ρ σ)

lemma weighted_left (f : ι → ℝ) : ∑ i, ∑ j, weight ρ σ i j * f i =
    ∑ i, ρ.eigen i * f i := by
  simp only [← Finset.sum_mul,weight_row]

lemma weighted_right (f : ι → ℝ) : ∑ i, ∑ j, weight ρ σ i j * f j =
    (ρ.A * (σ.U * diagonal f * σ.Uᵀ)).trace := by
  rw [Finset.sum_comm,← Matrix.mul_assoc,← Matrix.mul_assoc,trace_mul_cycle,
    ← Matrix.mul_assoc]
  simp only [Matrix.trace,diag_apply,Matrix.mul_diagonal,← quad_col,quad_overlap,
    Finset.sum_mul]

lemma weighted_log_left :
    ∑ i, ∑ j, weight ρ σ i j * log (ρ.eigen i) = -ρ.H := by
  rw [weighted_left,State.H,neg_neg]

lemma weighted_log_right :
    ∑ i, ∑ j, weight ρ σ i j * log (σ.eigen j) = (ρ.A * σ.logM).trace :=
  weighted_right ρ σ (fun j => log (σ.eigen j))

end DPI
end LogRank.PowersEntropy
end
