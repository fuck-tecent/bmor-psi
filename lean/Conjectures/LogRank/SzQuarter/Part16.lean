import Conjectures.LogRank.SzQuarter.Part15

-- Adapted from Sarim Sarfraz et al., log-rank, b237825, Apache-2.0. Combined and modified.

-- LogRank.ScaleAlgebra.Merge
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

variable {W I A J K : Type} {n a b i j : ℕ}

lemma kron_col (P : Matrix W I ℝ) (Q : Matrix J K ℝ) (x : I) (y : K) :
    (P ⊗ₖ Q).col (x,y) = prodVec (P.col x) (Q.col y) := rfl

lemma kron_push (f : I → J) (g : W → K) :
    push f ⊗ₖ push g = push (Prod.map f g) := by
  ext ⟨x,y⟩ ⟨i,j⟩
  simp only [kron_entry,push,of_apply,Prod.map_apply,Prod.mk.injEq]
  split_ifs <;> simp_all

variable [Fintype A] [DecidableEq A]

lemma symm_entry (x y : A → W) :
    symm W A x y = (Fintype.card (Equiv.Perm A):ℝ)⁻¹ *
      ∑ σ : Equiv.Perm A, if x ∘ σ = y then (1:ℝ) else 0 := by
  simp only [symm,Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply,
    transpose_apply,push,of_apply]
  congr 1
  refine sum_congr rfl fun σ _ => ?_
  by_cases h : x ∘ σ = y <;> simp [h]

lemma symm_left (x y : A → W) (σ : Equiv.Perm A) :
    symm W A (x ∘ σ) y = symm W A x y := by
  simp only [symm_entry]
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft σ) (fun τ => if x ∘ τ = y then (1:ℝ) else 0)

lemma symm_right (x y : A → W) (σ : Equiv.Perm A) :
    symm W A x (y ∘ σ) = symm W A x y := by
  rw [← symm_tr,transpose_apply,transpose_apply,symm_left]

variable [Fintype W]

lemma fixed_right {M : Matrix I (A → W) ℝ}
    (h : ∀ i y (σ : Equiv.Perm A), M i (y ∘ σ) = M i y) :
    M * symm W A = M := by
  apply transpose_injective
  rw [transpose_mul,symm_tr]
  apply Matrix.ext_col
  intro j
  rw [col_mul]
  exact symm_fixed (h j)

def merge (W : Type) [Fintype W] (a b : ℕ) :
    Matrix (Fin (a+b) → W) ((Fin a → W) × (Fin b → W)) ℝ :=
  symm W (Fin (a+b)) * push (appendEquiv W a b)

lemma merge_symm_vec (v : (Fin i → W) → ℝ) (w : (Fin j → W) → ℝ) :
    merge W i j *ᵥ prodVec (symm W (Fin i) *ᵥ v) (symm W (Fin j) *ᵥ w) =
      merge W i j *ᵥ prodVec v w := by
  have hp : (0:ℝ) < √((i+j).choose j : ℝ) :=
    sqrt_pos_of_pos (by exact_mod_cast Nat.choose_pos (by omega))
  have ht := block_symm v w
  rw [block,smul_mulVec,smul_mulVec] at ht
  exact (smul_right_injective _ hp.ne') ht

lemma merge_symm :
    merge W a b * (symm W (Fin a) ⊗ₖ symm W (Fin b)) = merge W a b := by
  apply Matrix.ext_col
  rintro ⟨x,y⟩
  have ht := merge_symm_vec (Pi.single x 1) (Pi.single y 1)
  have he : prodVec (Pi.single x (1:ℝ)) (Pi.single y 1) = Pi.single (x,y) 1 := by
    funext ⟨u,v⟩
    simp only [prodVec,Pi.single_apply,Prod.mk.injEq]
    split_ifs <;> simp_all
  simp only [he,mulVec_single,MulOpposite.op_one,one_smul] at ht
  rw [col_mul,kron_col]
  exact ht

def homog (W : Type) [Fintype W] (n : ℕ) :
    Matrix (Fin n → Option W) (Graded W n) ℝ :=
  symm (Option W) (Fin n) * push pad *
    diagonal (fun x => (√(x.1.val.factorial:ℝ))⁻¹)

lemma homog_entry (x : Fin n → Option W) (y : Graded W n) :
    homog W n x y =
      symm (Option W) (Fin n) x (pad y) * (√(y.1.val.factorial:ℝ))⁻¹ := by
  rw [homog,mul_diagonal,mul_push_apply]

lemma homog_symm :
    symm (Option W) (Fin n) * homog W n = homog W n := by
  rw [homog,← Matrix.mul_assoc,← Matrix.mul_assoc,symm_idem]

lemma homog_left (x : Fin n → Option W) (y : Graded W n) (σ : Equiv.Perm (Fin n)) :
    homog W n (x ∘ σ) y = homog W n x y := by
  rw [homog_entry,homog_entry,symm_left]

lemma homog_grade (d : Fin (n+1)) :
    homog W n * grade W d * symm W (Fin d.val) = homog W n * grade W d := by
  apply fixed_right
  intro k y σ
  rw [grade,mul_push_apply,mul_push_apply,homog_entry,homog_entry]
  obtain ⟨τ,hτ⟩ := (pad_perm_iff (⟨d,y⟩ : Graded W n) ⟨d,y ∘ σ⟩).mpr
    (fun q => ⟨(Equiv.sum_comp σ (fun i => q (y i))).symm,rfl⟩)
  rw [← hτ,symm_right]

lemma merge_homog_entry (z : Fin (a+b) → Option W) (x : Graded W a) (y : Graded W b) :
    (merge (Option W) a b * (homog W a ⊗ₖ homog W b)) z (x,y) =
      symm (Option W) (Fin (a+b)) z (pad (appendWord x y)) *
        ((√(x.1.val.factorial:ℝ))⁻¹ * (√(y.1.val.factorial:ℝ))⁻¹) := by
  obtain ⟨σ,hσ⟩ := pad_append x y
  rw [homog,homog,mul_kronecker_mul,mul_kronecker_mul,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,merge_symm,diagonal_kronecker_diagonal,
    mul_diagonal,kron_push,mul_push_apply,merge,mul_push_apply]
  simp only [Prod.map_apply,← hσ,symm_right]

lemma factorial_scale (i j : ℕ) :
    √((i+j).choose j : ℝ) * (√((i+j).factorial:ℝ))⁻¹ =
      (√(i.factorial:ℝ))⁻¹ * (√(j.factorial:ℝ))⁻¹ := by
  have he : √((i+j).choose j : ℝ) * √(i.factorial:ℝ) * √(j.factorial:ℝ) =
      √((i+j).factorial:ℝ) := by
    rw [← sqrt_mul (by positivity),← sqrt_mul (by positivity)]
    exact congrArg Real.sqrt (by exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial i j)
  have hi := Nat.factorial_pos i
  have hj := Nat.factorial_pos j
  have ht := Nat.factorial_pos (i+j)
  field_simp
  linarith only [he]

theorem merge_homog :
    merge (Option W) a b * (homog W a ⊗ₖ homog W b) = homog W (a+b) * mul W a b := by
  ext z ⟨x,y⟩
  rw [merge_homog_entry]
  change _ = (homog W (a+b) * (grade W (addDegree x.1 y.1) * block W x.1.val y.1.val))
    z (x.2,y.2)
  rw [← Matrix.mul_assoc,block,Matrix.mul_smul,← Matrix.mul_assoc,homog_grade,
    Matrix.smul_apply,mul_push_apply,grade,mul_push_apply,homog_entry,smul_eq_mul]
  rw [← factorial_scale]
  unfold appendWord addDegree
  ring

end LogRank.ScaleAlgebra
end

-- LogRank.ScaleAlgebra.Homogenize
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

variable {W I A J : Type} {n : ℕ}

lemma symm_nonneg [Fintype A] [DecidableEq A] (x y : A → W) : 0 ≤ symm W A x y := by
  rw [symm_entry]
  exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => by split <;> norm_num)

lemma symm_diag_lb (x : Fin n → W) :
    (n.factorial : ℝ)⁻¹ ≤ symm W (Fin n) x x := by
  rw [symm_entry,Fintype.card_perm,Fintype.card_fin]
  apply le_mul_of_one_le_right (by positivity)
  have h := single_le_sum
    (f := fun σ : Equiv.Perm (Fin n) => if x ∘ σ = x then (1:ℝ) else 0)
    (fun _ _ => by split <;> norm_num) (mem_univ (1 : Equiv.Perm (Fin n)))
  exact le_trans (by simp) h

variable [Fintype W]

lemma homog_small : Small (homog W n) := by
  rw [homog]
  refine (symm_small.comp (push_small pad_injective)).comp ?_
  intro x
  rw [dot_sq,dot_sq]
  refine sum_le_sum fun k _ => ?_
  rw [mulVec_diagonal,mul_pow,inv_pow,sq_sqrt (by positivity)]
  exact mul_le_of_le_one_left (sq_nonneg _) (inv_le_one_of_one_le₀
    (by exact_mod_cast Nat.factorial_pos _))

omit [Fintype W] in
lemma tr_push_apply [Fintype J] (f : I → J) (M : Matrix J W ℝ) (i : I) (k : W) :
    ((push f)ᵀ * M) i k = M (f i) k := push_tr_apply f (M.col k) i

lemma homog_gram (x y : Graded W n) :
    ((homog W n)ᵀ * homog W n) x y =
      (√(x.1.val.factorial:ℝ))⁻¹ * symm (Option W) (Fin n) (pad x) (pad y) *
        (√(y.1.val.factorial:ℝ))⁻¹ := by
  rw [homog,transpose_mul,transpose_mul,diagonal_transpose,symm_tr]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc _ (symm _ _) (symm _ _),symm_idem,
    mul_diagonal,Matrix.mul_assoc,Matrix.mul_assoc,diagonal_mul,
    tr_push_apply,mul_push_apply]

lemma homog_diag_lb (x : Graded W n) :
    ((n.factorial:ℝ)⁻¹)^2 ≤ ((homog W n)ᵀ * homog W n) x x := by
  rw [homog_gram,mul_right_comm,← sq,sq ((n.factorial:ℝ)⁻¹),inv_pow,sq_sqrt (by positivity)]
  refine mul_le_mul ?_ (symm_diag_lb _) (by positivity) (by positivity)
  exact inv_anti₀ (by positivity)
    (by exact_mod_cast Nat.factorial_le (show x.1.val ≤ n by omega))

lemma homog_cross {u : Graded W n → ℝ}
    (hu : ∀ d : Fin (n+1), ∀ x (σ : Equiv.Perm (Fin d.val)), u ⟨d,x ∘ σ⟩ = u ⟨d,x⟩)
    (x y : Graded W n) :
    0 ≤ u x * (((homog W n)ᵀ * homog W n) x y * u y) := by
  rw [homog_gram]
  by_cases h : ∃ σ : Equiv.Perm (Fin n), pad x ∘ σ = pad y
  · obtain ⟨σ,hσ⟩ := h
    rw [pad_symm hu x y σ hσ,← mul_assoc,mul_comm (u y),mul_assoc,← sq]
    have := symm_nonneg (pad x) (pad y)
    positivity
  push Not at h
  simp [symm_entry,h]

lemma homog_lb {u : Graded W n → ℝ}
    (hu : ∀ d : Fin (n+1), ∀ x (σ : Equiv.Perm (Fin d.val)), u ⟨d,x ∘ σ⟩ = u ⟨d,x⟩) :
    ((n.factorial:ℝ)⁻¹)^2 * (u ⬝ᵥ u) ≤
      (homog W n *ᵥ u) ⬝ᵥ (homog W n *ᵥ u) := by
  rw [← quad_gram,quad]
  simp only [dotProduct,mulVec_apply,Matrix.row_apply,Finset.mul_sum]
  refine sum_le_sum fun x _ => ?_
  refine le_trans ?_ (single_le_sum (fun y _ => homog_cross hu x y) (mem_univ x))
  rw [mul_left_comm (u x) (((homog W n)ᵀ * homog W n) x x)]
  exact mul_le_mul_of_nonneg_right (homog_diag_lb x) (mul_self_nonneg _)

variable [Fintype I]

omit [Fintype W] in
lemma symm_mulVec {X : Matrix (Graded W n) I ℝ} (hX : Symmetric X)
    (v : I → ℝ) (d : Fin (n+1)) (x : Fin d.val → W) (σ : Equiv.Perm (Fin d.val)) :
    (X *ᵥ v) ⟨d,x ∘ σ⟩ = (X *ᵥ v) ⟨d,x⟩ := by
  simp only [mulVec_apply,dotProduct,Matrix.row_apply,hX d x σ]

lemma homog_recover {X : Matrix (Graded W n) I ℝ} (hX : Symmetric X) :
    ∃ C : Matrix (Graded W n) (Fin n → Option W) ℝ, Small C ∧
      C * (homog W n * X) = (n.factorial:ℝ)⁻¹ • X := by
  let A := (n.factorial:ℝ)⁻¹ • X
  let B := homog W n * X
  have hd : Dom (Aᵀ * (Aᵀ)ᵀ) (Bᵀ * (Bᵀ)ᵀ) := by
    intro v
    rw [transpose_transpose,transpose_transpose,quad_gram,quad_gram]
    unfold A B
    rw [smul_mulVec,dot_scale,← mulVec_mulVec]
    exact homog_lb (symm_mulVec hX v)
  obtain ⟨he,hc⟩ := factor hd
  refine ⟨_,hc.transpose,?_⟩
  have ht := congrArg Matrix.transpose he
  rw [transpose_mul,transpose_transpose,transpose_transpose] at ht
  exact ht

variable {V : Type} [Fintype V]

lemma nuclear_scale_lb (M : Matrix W I ℝ) (r : ℝ) :
    r * nuclear M ≤ nuclear (r • M) := by
  obtain ⟨B,hb,he⟩ := ScaleNuclear.polar M
  have h := (le_abs_self _).trans (ScaleNuclear.dual (r • M) hb)
  rw [ip,transpose_smul,Matrix.smul_mul,trace_smul,smul_eq_mul,← ip,he] at h
  exact h

lemma homog_nuclear {X : Matrix (Graded W n) I ℝ} {Y : Matrix (Graded V n) I ℝ}
    (hX : Symmetric X) (hY : Symmetric Y) :
    (n.factorial:ℝ)⁻¹ ^ 2 * nuclear (X * Yᵀ) ≤
      nuclear ((homog W n * X) * (homog V n * Y)ᵀ) := by
  obtain ⟨A,ha,he⟩ := homog_recover hX
  obtain ⟨B,hb,hf⟩ := homog_recover hY
  have h := ScaleNuclear.contract ((homog W n * X) * (homog V n * Y)ᵀ) ha hb.transpose
  rw [← Matrix.mul_assoc,he,Matrix.mul_assoc,← transpose_mul,hf,transpose_smul,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,← sq] at h
  exact (nuclear_scale_lb _ _).trans h

end LogRank.ScaleAlgebra
end

-- LogRank.ScaleAlgebra.Reduction
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

variable {W V I A B : Type} {a b n : ℕ}

def BiSymmetric (F : Matrix (A → W) (B → V) ℝ) : Prop :=
  ∀ (x : A → W) (y : B → V) (σ : Equiv.Perm A) (τ : Equiv.Perm B),
    F (x ∘ σ) (y ∘ τ) = F x y

variable [Fintype W] [Fintype V]

def tensorSquare (F : Matrix (Fin a → W) (Fin b → V) ℝ) :
    Matrix (Fin (a+a) → W) (Fin (b+b) → V) ℝ :=
  merge W a a * (F ⊗ₖ F) * (merge V b b)ᵀ

variable [Fintype I]

omit [Fintype I] in
lemma homog_mul_symmetric (X : Matrix (Graded W n) I ℝ)
    (x : Fin n → Option W) (σ : Equiv.Perm (Fin n)) (k : I) :
    (homog W n * X) (x ∘ σ) k = (homog W n * X) x k := by
  simp only [Matrix.mul_apply,homog_left]

lemma homog_bisymmetric (X : Matrix (Graded W n) I ℝ) (Y : Matrix (Graded V n) I ℝ) :
    BiSymmetric ((homog W n * X) * (homog V n * Y)ᵀ) := by
  intro x y σ τ
  rw [Matrix.mul_apply,Matrix.mul_apply]
  simp only [transpose_apply,homog_mul_symmetric]

omit [Fintype I] in
lemma merge_square (X : Matrix (Graded W n) I ℝ) :
    merge (Option W) n n * ((homog W n * X) ⊗ₖ (homog W n * X)) =
      homog W (n+n) * square X := by
  rw [mul_kronecker_mul,← Matrix.mul_assoc,merge_homog,Matrix.mul_assoc,square]

lemma tensorSquare_homog (X : Matrix (Graded W n) I ℝ) (Y : Matrix (Graded V n) I ℝ) :
    tensorSquare ((homog W n * X) * (homog V n * Y)ᵀ) =
      homog W (n+n) * (square X * (square Y)ᵀ) * (homog V (n+n))ᵀ := by
  rw [tensorSquare,mul_kronecker_mul,← Matrix.mul_assoc,merge_square,
    Matrix.mul_assoc (homog W (n+n) * square X),← kron_trans,← transpose_mul,
    merge_square,transpose_mul]
  simp only [Matrix.mul_assoc]

lemma factorial_cost (n : ℕ) :
    (2:ℝ)^(40*(n+n)^2) * (n.factorial:ℝ)^4 ≤ (2:ℝ)^(165*n^2) := by
  have hf : (n.factorial:ℝ) ≤ (2:ℝ)^(n^2) := by
    exact_mod_cast calc
      _ ≤ n^n := Nat.factorial_le_pow n
      _ ≤ (2^n)^n := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := n)).le n
      _ = _ := by rw [← pow_mul,sq]
  calc
    _ ≤ (2:ℝ)^(40*(n+n)^2) * ((2:ℝ)^(n^2))^4 := by gcongr
    _ ≤ _ := by
      rw [← pow_mul,← pow_add]
      apply pow_le_pow_right₀ (by norm_num)
      nlinarith

theorem graded_of_homogeneous
    {X : Matrix (Graded W n) I ℝ} {Y : Matrix (Graded V n) I ℝ}
    (hX : Symmetric X) (hY : Symmetric Y)
    (h : ((2:ℝ)^(40*(n+n)^2))⁻¹ *
      nuclear ((homog W n * X) * (homog V n * Y)ᵀ)^2 ≤
      nuclear (tensorSquare ((homog W n * X) * (homog V n * Y)ᵀ))) :
    ((2:ℝ)^(165*n^2))⁻¹ * nuclear (X * Yᵀ)^2 ≤ nuclear (square X * (square Y)ᵀ) := by
  rw [tensorSquare_homog] at h
  refine le_trans ?_ (h.trans (ScaleNuclear.contract _ homog_small homog_small.transpose))
  have ht := inv_anti₀ (by positivity) (factorial_cost n)
  calc
    _ ≤ ((2:ℝ)^(40*(n+n)^2) * (n.factorial:ℝ)^4)⁻¹ * nuclear (X * Yᵀ)^2 :=
      mul_le_mul_of_nonneg_right ht (sq_nonneg _)
    _ = ((2:ℝ)^(40*(n+n)^2))⁻¹ * ((n.factorial:ℝ)⁻¹^2 * nuclear (X * Yᵀ))^2 := by
      rw [mul_inv,← inv_pow]
      ring
    _ ≤ _ := by
      have hn := ScaleNuclear.nonneg (X * Yᵀ)
      gcongr
      exact homog_nuclear hX hY

end LogRank.ScaleAlgebra
end

-- LogRank.ScaleAlgebra.Permute
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

variable {A B W V I J K L : Type} {a b : ℕ}

def term [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype W] [Fintype V] (F G : Matrix (A → W) (B → V) ℝ)
    (σ : Equiv.Perm (A ⊕ A)) (τ : Equiv.Perm (B ⊕ B)) : ℝ :=
  ∑ x, ∑ y, (F ⊗ₖ F) (shuffle W σ x) (shuffle V τ y) * (G ⊗ₖ G) x y

lemma pair_fixed {F : Matrix (A → W) (B → V) ℝ} (hf : BiSymmetric F)
    (p : Equiv.Perm A × Equiv.Perm A) (q : Equiv.Perm B × Equiv.Perm B)
    (x : (A → W) × (A → W)) (y : (B → V) × (B → V)) :
    (F ⊗ₖ F) (shuffle W (parallel p) x) (shuffle V (parallel q) y) = (F ⊗ₖ F) x y := by
  simp only [shuffle_parallel,kron_entry,hf _ _ _ _]

variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype W] [Fintype V]
  {F G : Matrix (A → W) (B → V) ℝ}

lemma term_parallel (hf : BiSymmetric F) (G : Matrix (A → W) (B → V) ℝ)
    (p : Equiv.Perm A × Equiv.Perm A) (q : Equiv.Perm B × Equiv.Perm B) :
    term F G (parallel p) (parallel q) = ip F G ^ 2 := by
  simp only [term,pair_fixed hf,← ip_sum]
  rw [ip,ip,kron_trans,← mul_kronecker_mul,trace_kronecker,sq]

lemma term_post (hf : BiSymmetric F) (G : Matrix (A → W) (B → V) ℝ)
    (σ : Equiv.Perm (A ⊕ A)) (τ : Equiv.Perm (B ⊕ B))
    (p : Equiv.Perm A × Equiv.Perm A) (q : Equiv.Perm B × Equiv.Perm B) :
    term F G (σ * parallel p) (τ * parallel q) = term F G σ τ := by
  simp only [term,shuffle_mul,pair_fixed hf]

lemma term_pre (F : Matrix (A → W) (B → V) ℝ) (hg : BiSymmetric G)
    (σ : Equiv.Perm (A ⊕ A)) (τ : Equiv.Perm (B ⊕ B))
    (p : Equiv.Perm A × Equiv.Perm A) (q : Equiv.Perm B × Equiv.Perm B) :
    term F G (parallel p * σ) (parallel q * τ) = term F G σ τ := by
  rw [term,term]
  refine Fintype.sum_equiv (shuffle W (parallel p)) _ _ fun x => ?_
  refine Fintype.sum_equiv (shuffle V (parallel q)) _ _ fun y => ?_
  rw [shuffle_mul,shuffle_mul,pair_fixed hg]

theorem term_normal (hf : BiSymmetric F) (hg : BiSymmetric G)
    (σ : Equiv.Perm (A ⊕ A)) (τ : Equiv.Perm (B ⊕ B)) :
    ∃ (S : Finset A) (T : Finset B), term F G σ τ = term F G (exchange S) (exchange T) := by
  obtain ⟨S,p,p',hp⟩ := exchange_normal σ
  obtain ⟨T,q,q',hq⟩ := exchange_normal τ
  refine ⟨S,T,?_⟩
  rw [← term_post hf G σ τ p q,hp,hq,term_pre F hg]

omit [Fintype W] in
lemma append_shuffle (σ : Equiv.Perm (Fin a ⊕ Fin a)) (x : (Fin a → W) × (Fin a → W)) :
    appendEquiv W a a (shuffle W σ x) =
      appendEquiv W a a x ∘ (finSumFinEquiv.permCongr σ) := by
  let e : Fin a ⊕ Fin a ≃ Fin (a+a) := finSumFinEquiv
  let y := (Equiv.sumArrowEquivProdArrow (Fin a) (Fin a) W).symm x
  funext i
  change (Sum.elim (fun k => y (σ (.inl k))) (fun k => y (σ (.inr k)))) (e.symm i) =
    y (e.symm ((e.permCongr σ) i))
  rw [Equiv.permCongr_apply,Equiv.symm_apply_apply]
  cases e.symm i <;> rfl

lemma merge_apply (v : (Fin a → W) × (Fin a → W) → ℝ)
    (x : (Fin a → W) × (Fin a → W)) :
    (merge W a a *ᵥ v) (appendEquiv W a a x) =
      (Fintype.card (Equiv.Perm (Fin a ⊕ Fin a)):ℝ)⁻¹ *
        ∑ σ, v (shuffle W σ x) := by
  rw [merge,← mulVec_mulVec,symm_apply,Fintype.card_congr finSumFinEquiv.permCongr]
  congr 1
  symm
  refine Fintype.sum_equiv finSumFinEquiv.permCongr _ _ fun σ => ?_
  rw [← append_shuffle,push_apply,Equiv.symm_apply_apply]

lemma act_apply [Fintype I] [Fintype J] (P : Matrix K I ℝ) (Q : Matrix L J ℝ)
    (M : Matrix I J ℝ) (x : K) (y : L) :
    act P Q M x y = (P *ᵥ (fun i => (Q *ᵥ M.row i) y)) x := by
  rw [act,Matrix.mul_assoc]
  simp only [Matrix.mul_apply,mulVec_apply,dotProduct,Matrix.row_apply,transpose_apply]
  exact sum_congr rfl fun _ _ => congrArg (_ * ·)
    (sum_congr rfl fun _ _ => mul_comm _ _)

lemma tensorSquare_apply (F : Matrix (Fin a → W) (Fin b → V) ℝ)
    (x : (Fin a → W) × (Fin a → W)) (y : (Fin b → V) × (Fin b → V)) :
    tensorSquare F (appendEquiv W a a x) (appendEquiv V b b y) =
      (Fintype.card (Equiv.Perm (Fin a ⊕ Fin a)):ℝ)⁻¹ *
      (Fintype.card (Equiv.Perm (Fin b ⊕ Fin b)):ℝ)⁻¹ *
        ∑ σ, ∑ τ, (F ⊗ₖ F) (shuffle W σ x) (shuffle V τ y) := by
  change act (merge W a a) (merge V b b) (F ⊗ₖ F) _ _ = _
  rw [act_apply,merge_apply]
  simp only [merge_apply,Matrix.row_apply,← Finset.mul_sum,mul_assoc]

def dualSquare (G : Matrix (Fin a → W) (Fin b → V) ℝ) :
    Matrix (Fin (a+a) → W) (Fin (b+b) → V) ℝ :=
  act (push (appendEquiv W a a)) (push (appendEquiv V b b)) (G ⊗ₖ G)

lemma dualSquare_small {G : Matrix (Fin a → W) (Fin b → V) ℝ} {r : ℝ}
    (hg : Small (r • G)) : Small (r^2 • dualSquare G) := by
  have ht := small_kron hg hg
  rw [smul_kronecker,kronecker_smul,smul_smul,← sq] at ht
  have hl := push_small (appendEquiv W a a).injective
  have hr := push_small (appendEquiv V b b).injective
  rw [dualSquare,← act_scale]
  exact (hl.comp ht).comp hr.transpose

lemma ip_dualSquare (M : Matrix (Fin (a+a) → W) (Fin (b+b) → V) ℝ)
    (G : Matrix (Fin a → W) (Fin b → V) ℝ) :
    ip M (dualSquare G) =
      ∑ x, ∑ y, M (appendEquiv W a a x) (appendEquiv V b b y) * (G ⊗ₖ G) x y := by
  rw [dualSquare,ip_comm,act_adjoint,ip_comm,ip_sum,act,transpose_transpose]
  simp only [mul_push_apply,tr_push_apply]

lemma sum_cross [Fintype I] [Fintype J] [Fintype K] [Fintype L] (f : I → J → K → L → ℝ) :
    ∑ i, ∑ j, ∑ k, ∑ l, f i j k l = ∑ k, ∑ l, ∑ i, ∑ j, f i j k l := by
  simpa only [Fintype.sum_prod_type] using sum_comm (s := univ) (t := univ)
    (f := fun p : I × J => fun q : K × L => f p.1 p.2 q.1 q.2)

theorem dualSquare_average (F G : Matrix (Fin a → W) (Fin b → V) ℝ) :
    ip (tensorSquare F) (dualSquare G) =
      (Fintype.card (Equiv.Perm (Fin a ⊕ Fin a)):ℝ)⁻¹ *
      (Fintype.card (Equiv.Perm (Fin b ⊕ Fin b)):ℝ)⁻¹ * ∑ σ, ∑ τ, term F G σ τ := by
  rw [ip_dualSquare]
  simp only [tensorSquare_apply,term,mul_assoc,Finset.sum_mul,← Finset.mul_sum]
  congr 1
  congr 1
  exact sum_cross (fun x y σ τ =>
    (F ⊗ₖ F) (shuffle W σ x) (shuffle V τ y) * (G ⊗ₖ G) x y)

end LogRank.ScaleAlgebra
end

-- LogRank.ScaleAlgebra.Cut
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

variable {I J K L U V W T : Type}
  [Fintype I] [Fintype J] [Fintype K] [Fintype L]
  [Fintype U] [Fintype V] [Fintype W] [Fintype T]

lemma remove_weight (M N : Matrix I J ℝ) (P E : Mat I) (A : Mat J) :
    ip (M * Aᵀ) (P * act E A N) = ip (act (P * E)ᵀ (Aᵀ * A) M) N := by
  rw [act_adjoint,transpose_transpose,act,act,transpose_mul,transpose_transpose,
    ip,ip,transpose_mul,transpose_transpose]
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm A]
  simp only [Matrix.mul_assoc,symm_of_psd (gram_psd A)]

lemma remove_aux (M N : Matrix (I × U) (J × V) ℝ) (P E : Mat I) (Q F : Mat J)
    (A : Mat U) (B : Mat V) :
    ip (realign M * (A ⊗ₖ B)ᵀ) ((P ⊗ₖ Q) * realign (act (E ⊗ₖ A) (F ⊗ₖ B) N)) =
      ip (act ((P * E)ᵀ ⊗ₖ (Aᵀ * A)) ((Q * F)ᵀ ⊗ₖ (Bᵀ * B)) M) N := by
  rw [realign_act,remove_weight,← mul_kronecker_mul,kron_trans,kron_trans,
    ← mul_kronecker_mul,← realign_act,ip_realign]

lemma interleave_act (w : Matrix (I × U) (J × V) ℝ) (v : Matrix (K × W) (L × T) ℝ)
    (E : Mat I) (F : Mat J) (E' : Mat K) (F' : Mat L)
    (A : Mat U) (B : Mat V) (A' : Mat W) (B' : Mat T) :
    interleave (realign (act (E ⊗ₖ A) (F ⊗ₖ B) w))
      (realign (act (E' ⊗ₖ A') (F' ⊗ₖ B') v)) =
    realign (act ((E ⊗ₖ E') ⊗ₖ (A ⊗ₖ A')) ((F ⊗ₖ F') ⊗ₖ (B ⊗ₖ B')) (interleave w v)) := by
  rw [← realign_interleave,act,act,act,← interleave_mul,← interleave_mul,
    ← interleave_tr,interleave_kron,interleave_kron]

lemma weighted_cost (w : Matrix (I × U) (J × V) ℝ)
    (E : Mat I) (F : Mat J) (A : Mat U) (B : Mat V) :
    hs2 (realign (act (E ⊗ₖ A) (F ⊗ₖ B) w)) =
      energy w ((Eᵀ * E) ⊗ₖ (Aᵀ * A)) ((Fᵀ * F) ⊗ₖ (Bᵀ * B)) := by
  rw [hs2_realign,act_norm,kron_trans,kron_trans,← mul_kronecker_mul,← mul_kronecker_mul]

theorem crossing_cut {c : ℝ} (hc : 0 ≤ c)
    (G : Matrix ((I × K) × (U × W)) ((J × L) × (V × T)) ℝ)
    (w : Matrix (I × U) (J × V) ℝ) (v : Matrix (K × W) (L × T) ℝ)
    {D : Mat (I × K)} {C : Mat (J × L)}
    {E : Mat I} {F : Mat J} {E' : Mat K} {F' : Mat L}
    {A : Mat U} {B : Mat V} {A' : Mat W} {B' : Mat T}
    (hd : D.PosSemidef) (hh : C.PosSemidef)
    (he : E.PosDef) (hf : F.PosDef) (he' : E'.PosDef) (hf' : F'.PosDef)
    (ha : A.PosSemidef) (hb : B.PosSemidef) (ha' : A'.PosSemidef) (hb' : B'.PosSemidef)
    (hD : MarginalBound D E E') (hC : MarginalBound C F F')
    (hG : ∀ X : Mat (I × K), X.PosSemidef → ∀ Y : Mat (J × L), Y.PosSemidef →
      energy G (X ⊗ₖ (A ⊗ₖ A')) (Y ⊗ₖ (B ⊗ₖ B')) ≤ c * fnorm X * fnorm Y) :
    ip (act (D ⊗ₖ (A ⊗ₖ A')) (C ⊗ₖ (B ⊗ₖ B')) G) (interleave w v)^2 ≤
      c * energy w (E ⊗ₖ A) (F ⊗ₖ B) * energy v (E' ⊗ₖ A') (F' ⊗ₖ B') := by
  let Z := realign G * ((root ha ⊗ₖ root ha') ⊗ₖ (root hb ⊗ₖ root hb'))ᵀ
  let x := realign (act (root he.posSemidef ⊗ₖ root ha) (root hf.posSemidef ⊗ₖ root hb) w)
  let y := realign (act (root he'.posSemidef ⊗ₖ root ha') (root hf'.posSemidef ⊗ₖ root hb') v)
  have hz (X : Mat (I × K)) (hx : X.PosSemidef) (Y : Mat (J × L)) (hy : Y.PosSemidef) :
      probe (Z * Zᵀ) X Y ≤ c * fnorm X * fnorm Y := by
    unfold Z
    rw [density_sq,kron_trans,kron_trans,← mul_kronecker_mul,← mul_kronecker_mul,
      root_gram,root_gram,root_gram,root_gram,probe_density]
    exact hG X hx Y hy
  have ht := product_cut hc Z x y (crossed_product he he' hD)
    (crossed_product hf hf' hC) hz
  unfold Z x y at ht
  rw [interleave_act,remove_aux,crossed_cancel,crossed_cancel,symm_of_psd hd,symm_of_psd hh,
    weighted_cost,weighted_cost,kron_trans,kron_trans,← mul_kronecker_mul,
    ← mul_kronecker_mul] at ht
  simpa only [root_gram] using ht

end LogRank.ScaleAlgebra
end

-- LogRank.ScaleAlgebra.TraceLower
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

lemma trace_sq_lower (N S : Mat I) (hs : Sᵀ = S) :
    -hs2 (N-S) ≤ (N*N).trace := by
  have he : (N*N).trace = ∑ i, ∑ j, N i j * N j i := rfl
  have hh : hs2 (N-S) = ∑ i, ∑ j, (N i j - S i j)^2 := rfl
  have hk : hs2 (N-S) = ∑ i, ∑ j, (N j i - S i j)^2 := by
    rw [hh,sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [← transpose_apply S i j,hs]
  have ht : 0 ≤ hs2 (N-S) + hs2 (N-S) + 2*(N*N).trace := by
    conv_rhs => lhs; lhs; rw [hh]
    conv_rhs => lhs; rhs; rw [hk]
    rw [he]
    simp only [Finset.mul_sum,← sum_add_distrib]
    refine sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
    nlinarith [sq_nonneg (N i j + N j i - S i j),sq_nonneg (S i j)]
  linarith

lemma sq_contraction {D : Matrix I J ℝ} {B : Mat J} {ε : ℝ} (hb : B.PosSemidef)
    (h : ∀ (x : I → ℝ) (y : J → ℝ),
      (x ⬝ᵥ (D *ᵥ y))^2 ≤ ε^2 * (x ⬝ᵥ x) * quad B y) (y : J → ℝ) :
    (D *ᵥ y) ⬝ᵥ (D *ᵥ y) ≤ ε^2 * quad B y := by
  have ht := h (D *ᵥ y) y
  by_contra! h'
  have hh := mul_nonneg (sq_nonneg ε) (quad_nonneg hb y)
  nlinarith [mul_lt_mul_of_pos_right h' (hh.trans_lt h')]

lemma hs_contraction {D : Matrix I J ℝ} {B : Mat J} {ε : ℝ} (hb : B.PosSemidef)
    (h : ∀ (x : I → ℝ) (y : J → ℝ),
      (x ⬝ᵥ (D *ᵥ y))^2 ≤ ε^2 * (x ⬝ᵥ x) * quad B y) (Y : Matrix J K ℝ) :
    hs2 (D * Y) ≤ ε^2 * (Yᵀ * B * Y).trace := by
  rw [hs2_cols,trace,Finset.mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [diag_apply,gram_entry,col_mul]
  exact sq_contraction hb h _

variable [DecidableEq I]
variable {A : Mat I} {B : Mat J} {G M : Matrix I J ℝ} {ε : ℝ}

lemma local_error (ha : A.PosDef) (hb : B.PosSemidef)
    (h : ∀ (x : I → ℝ) (y : J → ℝ),
      (x ⬝ᵥ ((M - act A B G) *ᵥ y))^2 ≤ ε^2 * quad A x * quad B y) :
    hs2 ((root ha.posSemidef)⁻¹ * (M - act A B G) * (Gᵀ * root ha.posSemidef)) ≤
      ε^2 * energy G A B := by
  let R := root ha.posSemidef
  let D := R⁻¹ * (M - act A B G)
  have ht (x : I → ℝ) (y : J → ℝ) :
      (x ⬝ᵥ (D *ᵥ y))^2 ≤ ε^2 * (x ⬝ᵥ x) * quad B y := by
    have hw := h (R⁻¹ *ᵥ x) y
    rw [← quad_compress,inv_root_congr ha,quad_one] at hw
    unfold D
    rw [← mulVec_mulVec,mv_dot,inv_symm (root_pd ha)]
    exact hw
  refine (hs_contraction hb ht (Gᵀ * R)).trans_eq ?_
  rw [energy_flip,ip,pd_symm ha,act,transpose_mul,transpose_transpose,root_symm]
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm R]
  simp only [Matrix.mul_assoc]
  rw [root_mul,trace_mul_comm A]
  simp only [Matrix.mul_assoc]

lemma trace_product_lower (ha : A.PosDef) (hb : B.PosSemidef) (hg : energy G A B ≤ 1)
    (h : ∀ (x : I → ℝ) (y : J → ℝ),
      (x ⬝ᵥ ((M - act A B G) *ᵥ y))^2 ≤ ε^2 * quad A x * quad B y) :
    -(ε^2) ≤ ((M * Gᵀ) * (M * Gᵀ)).trace := by
  let R := root ha.posSemidef
  let N := R⁻¹ * M * (Gᵀ * R)
  let S := R * G * B * (R * G)ᵀ
  have hs : Sᵀ = S := symm_of_psd (tr_congr (R*G) hb)
  have hd : N - S = R⁻¹ * (M - act A B G) * (Gᵀ * R) := by
    unfold N S
    rw [Matrix.mul_sub,Matrix.sub_mul,act,symm_of_psd hb,transpose_mul,root_symm]
    simp only [← Matrix.mul_assoc]
    rw [inv_root_act ha]
  have ht : (N * N).trace = ((M * Gᵀ) * (M * Gᵀ)).trace := by
    unfold N
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc R R⁻¹,right_inv (root_pd ha),Matrix.one_mul,trace_mul_comm R⁻¹]
    simp only [Matrix.mul_assoc]
    rw [right_inv (root_pd ha),Matrix.mul_one]
  rw [← ht]
  refine le_trans ?_ (trace_sq_lower N S hs)
  rw [hd,neg_le_neg_iff]
  exact (local_error ha hb h).trans (mul_le_of_le_one_right (sq_nonneg _) hg)

omit [DecidableEq I] in
lemma asMat_ip (x y : I × J → ℝ) : ip (asMat x) (asMat y) = x ⬝ᵥ y := by
  simp only [ip_sum,asMat,of_apply,dotProduct,Fintype.sum_prod_type]

omit [DecidableEq I] in
lemma asMat_energy (x : I × J → ℝ) (P : Mat I) (Q : Mat J) :
    energy (asMat x) P Q = quad (P ⊗ₖ Q) x := by
  rw [energy,act,← asMat_mul,asMat_ip,quad]

omit [DecidableEq I] in
lemma pair_realign (F : Matrix (I × K) (J × L) ℝ) (x : I × J → ℝ) (y : K × L → ℝ) :
    ip F (asMat x ⊗ₖ asMat y) = x ⬝ᵥ (realign F *ᵥ y) := by
  rw [← ip_realign,ip_sum]
  simp only [dotProduct,mulVec_apply,Matrix.row_apply,Finset.mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  change realign F i j * (x i * y j) = _
  ring

omit [DecidableEq I] in

theorem cut_trace_lower {P : Mat I} {Q : Mat J} {U : Mat K} {V : Mat L}
    (hp : P.PosDef) (hq : Q.PosDef) (hu : U.PosSemidef) (hv : V.PosSemidef)
    (F H : Matrix (I × K) (J × L) ℝ)
    (hh : energy H (P ⊗ₖ U) (Q ⊗ₖ V) ≤ 1)
    (h : ∀ (w : Matrix I J ℝ) (v : Matrix K L ℝ),
      |ip (F - act (P ⊗ₖ U) (Q ⊗ₖ V) H) (w ⊗ₖ v)| ≤
        ε * √(energy w P Q) * √(energy v U V)) :
    -(ε^2) ≤ (realign F * (realign H)ᵀ * (realign F * (realign H)ᵀ)).trace := by
  have ha := kron_pd hp hq
  have hb := kron_psd hu hv
  rw [energy,← ip_realign,realign_act,← energy] at hh
  refine trace_product_lower ha hb hh ?_
  intro x y
  have ht := pow_le_pow_left₀ (abs_nonneg _) (h (asMat x) (asMat y)) 2
  rw [pair_realign,realign_sub,realign_act,asMat_energy,asMat_energy,sq_abs,
    mul_pow,mul_pow,sq_sqrt (quad_nonneg ha.posSemidef x),sq_sqrt (quad_nonneg hb y)] at ht
  exact ht

end LogRank.ScaleAlgebra
end

-- LogRank.ScaleAlgebra.Swap
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

variable {A B W V I J : Type}

lemma trace_square_sum [Fintype I] [Fintype J] (X Y : Matrix I J ℝ) :
    ((X * Yᵀ) * (X * Yᵀ)).trace =
      ∑ p : I × I, ∑ q : J × J, X p.1 q.2 * X p.2 q.1 * (Y p.1 q.1 * Y p.2 q.2) := by
  simp only [trace,diag_apply,Matrix.mul_apply,transpose_apply,Fintype.sum_prod_type,
    Finset.sum_mul,Finset.mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  ring

variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

abbrev Half (W V : Type) (S : Finset A) (T : Finset B) := Words W S × Words V T

def crossCopies (W V : Type) (S : Finset A) (T : Finset B) :
    ((A → W) × (A → W)) × ((B → V) × (B → V)) ≃
      (Half W V S T × Half W V S T) × (Half W V (Sᶜ) (Tᶜ) × Half W V (Sᶜ) (Tᶜ)) :=
  let e := ((cutWords W S).prodCongr (cutWords V T)).trans
    (Equiv.prodProdProdComm _ _ _ _)
  (Equiv.prodProdProdComm _ _ _ _).trans ((e.prodCongr e).trans
    (Equiv.prodProdProdComm _ _ _ _))

def across (S : Finset A) (T : Finset B) (F : Matrix (A → W) (B → V) ℝ) :
    Matrix (Half W V S T) (Half W V (Sᶜ) (Tᶜ)) ℝ := realign (cutAt S T F)

lemma term_exchange_entry (F G : Matrix (A → W) (B → V) ℝ)
    (S : Finset A) (T : Finset B) (x y : A → W) (u v : B → V) :
    (F ⊗ₖ F) (shuffle W (exchange S) (x,y)) (shuffle V (exchange T) (u,v)) *
      (G ⊗ₖ G) (x,y) (u,v) =
      let p := crossCopies W V S T ((x,y),(u,v))
      across S T F p.1.1 p.2.2 * across S T F p.1.2 p.2.1 *
        (across S T G p.1.1 p.2.1 * across S T G p.1.2 p.2.2) := by
  rw [kron_entry,kron_entry]
  conv_lhs =>
    simp only [← cutAt_apply S T F,← cutAt_apply S T G,
      exchange_cut_left,exchange_cut_right]
  rfl

variable [Fintype W] [Fintype V]

lemma term_exchange (F G : Matrix (A → W) (B → V) ℝ) (S : Finset A) (T : Finset B) :
    term F G (exchange S) (exchange T) =
      ((across S T F * (across S T G)ᵀ) * (across S T F * (across S T G)ᵀ)).trace := by
  rw [trace_square_sum,term]
  let f (p : ((A → W) × (A → W)) × ((B → V) × (B → V))) :=
    (F ⊗ₖ F) (shuffle W (exchange S) p.1) (shuffle V (exchange T) p.2) *
      (G ⊗ₖ G) p.1 p.2
  let g (p : (Half W V S T × Half W V S T) × (Half W V (Sᶜ) (Tᶜ) × Half W V (Sᶜ) (Tᶜ))) :=
    across S T F p.1.1 p.2.2 * across S T F p.1.2 p.2.1 *
      (across S T G p.1.1 p.2.1 * across S T G p.1.2 p.2.2)
  rw [← Fintype.sum_prod_type f,← Fintype.sum_prod_type g]
  exact Fintype.sum_equiv (crossCopies W V S T) _ _ fun p =>
    term_exchange_entry F G S T p.1.1 p.1.2 p.2.1 p.2.2

theorem term_lower {F G : Matrix (A → W) (B → V) ℝ}
    (hf : BiSymmetric F) (hg : BiSymmetric G) {δ : ℝ}
    (h : ∀ S T, -(δ^2) ≤
      ((across S T F * (across S T G)ᵀ) * (across S T F * (across S T G)ᵀ)).trace)
    (σ : Equiv.Perm (A ⊕ A)) (τ : Equiv.Perm (B ⊕ B)) :
    -(δ^2) ≤ term F G σ τ := by
  obtain ⟨S,T,e⟩ := term_normal hf hg σ τ
  rw [e,term_exchange]
  exact h S T

end LogRank.ScaleAlgebra
end

-- LogRank.ScaleAlgebra.Average
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

lemma sum_injection {f : I → J} (hf : Function.Injective f) {g : J → ℝ}
    (hg : ∀ j, 0 ≤ g j) : ∑ i, g (f i) ≤ ∑ j, g j := by
  rw [← sum_image hf.injOn]
  exact sum_le_univ_sum_of_nonneg hg

lemma injection_lower {f : I → J} (hf : Function.Injective f)
    (g : J → ℝ) {d : ℝ} (hd : 0 ≤ d)
    (hl : ∀ j, -d ≤ g j) (h : ∀ i, g (f i) = 1) :
    (Fintype.card I : ℝ) ≤ ∑ j, g j + (Fintype.card J:ℝ) * d := by
  have hh := sum_injection hf (g := fun j => g j + d)
    (fun j => neg_le_iff_add_nonneg.mp (hl j))
  simp only [h,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one] at hh
  exact (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hd)).trans hh

lemma parallel_count [DecidableEq I] [DecidableEq J] [DecidableEq K] (e : I ⊕ J ≃ K) :
    (Fintype.card (Equiv.Perm K) : ℝ) ≤
      (2:ℝ)^Fintype.card K * Fintype.card (Equiv.Perm I × Equiv.Perm J) := by
  rw [Fintype.card_prod,Fintype.card_perm,Fintype.card_perm,Fintype.card_perm,
    ← Fintype.card_congr e,Fintype.card_sum]
  norm_cast
  rw [← Nat.add_choose_mul_factorial_mul_factorial,mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.choose_le_two_pow _ _)

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

lemma average_lower (g : Equiv.Perm (A ⊕ A) → Equiv.Perm (B ⊕ B) → ℝ)
    {d : ℝ} (hd : 0 ≤ d) (hl : ∀ σ τ, -d ≤ g σ τ)
    (h : ∀ p q, g (parallel p) (parallel q) = 1) :
    ((2:ℝ)^(2 * (Fintype.card A + Fintype.card B)))⁻¹ - d ≤
    (Fintype.card (Equiv.Perm (A ⊕ A)) : ℝ)⁻¹ *
    (Fintype.card (Equiv.Perm (B ⊕ B)) : ℝ)⁻¹ * ∑ σ, ∑ τ, g σ τ := by
  let X := Equiv.Perm (A ⊕ A)
  let Y := Equiv.Perm (B ⊕ B)
  let Z := (Equiv.Perm A × Equiv.Perm A) × (Equiv.Perm B × Equiv.Perm B)
  let f : Z → X × Y := Prod.map parallel parallel
  have hf : Function.Injective f := Prod.map_injective.mpr ⟨parallel_injective,parallel_injective⟩
  let c : ℝ := 2^(2 * (Fintype.card A + Fintype.card B))
  have hc : 0 < c := by unfold c; positivity
  have hs := injection_lower hf (fun p => g p.1 p.2) hd (fun p => hl p.1 p.2)
    (fun p => h p.1 p.2)
  have hcard : (Fintype.card (X × Y):ℝ) ≤ c * Fintype.card Z := by
    have ha := parallel_count (Equiv.refl (A ⊕ A))
    have hb := parallel_count (Equiv.refl (B ⊕ B))
    rw [Fintype.card_sum] at ha hb
    unfold X Y c Z
    rw [Fintype.card_prod,Fintype.card_prod,Nat.cast_mul,Nat.cast_mul,
      show 2 * (Fintype.card A + Fintype.card B) =
        Fintype.card A + Fintype.card A + (Fintype.card B + Fintype.card B) by omega,
      pow_add,mul_mul_mul_comm]
    exact mul_le_mul ha hb (by positivity) (by positivity)
  have hh := (inv_mul_le_iff₀ hc).mpr hcard
  rw [Fintype.sum_prod_type] at hs
  rw [← mul_inv,← Nat.cast_mul,← Fintype.card_prod,le_inv_mul_iff₀ (by positivity)]
  change (Fintype.card (X × Y):ℝ) * (c⁻¹ - d) ≤ _
  linarith only [hs,hh]

variable {a b : ℕ} {W V : Type} [Fintype W] [Fintype V]

lemma average_test {F G : Matrix (Fin a → W) (Fin b → V) ℝ}
    (hf : BiSymmetric F) (hg : BiSymmetric G) (he : ip F G = 1)
    {δ : ℝ} (hd : δ^2 ≤ ((2:ℝ)^(2*(a+b)+1))⁻¹)
    (h : ∀ S T, -(δ^2) ≤
      ((across S T F * (across S T G)ᵀ) * (across S T F * (across S T G)ᵀ)).trace) :
    ((2:ℝ)^(2*(a+b)+1))⁻¹ ≤ ip (tensorSquare F) (dualSquare G) := by
  have ht := average_lower (term F G) (sq_nonneg δ) (term_lower hf hg h)
    (fun p q => by rw [term_parallel hf,he,one_pow])
  rw [Fintype.card_fin,Fintype.card_fin] at ht
  rw [dualSquare_average]
  refine le_trans ?_ ht
  rw [pow_succ (2:ℝ),mul_inv] at hd ⊢
  linarith

theorem nuclear_of_test {F G : Matrix (Fin a → W) (Fin b → V) ℝ}
    (hf : BiSymmetric F) (hg : BiSymmetric G) (he : ip F G = 1)
    {δ : ℝ} (hd : δ^2 ≤ ((2:ℝ)^(2*(a+b)+1))⁻¹)
    (h : ∀ S T, -(δ^2) ≤
      ((across S T F * (across S T G)ᵀ) * (across S T F * (across S T G)ᵀ)).trace)
    {r : ℝ} (hr : Small (r • G)) :
    r^2 * ((2:ℝ)^(2*(a+b)+1))⁻¹ ≤ nuclear (tensorSquare F) := by
  have ht := (le_abs_self _).trans (ScaleNuclear.dual (tensorSquare F) (dualSquare_small hr))
  rw [ip_smul_right] at ht
  exact (mul_le_mul_of_nonneg_left (average_test hf hg he hd h) (sq_nonneg _)).trans ht

end LogRank.ScaleAlgebra
end

-- LogRank.ScaleAlgebra.Invariant
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

variable {A B W V : Type} {C : Finset A} {σ : Equiv.Perm A}

def permWord (W : Type) (σ : Equiv.Perm A) : Equiv.Perm (A → W) :=
  Equiv.arrowCongr σ.symm (Equiv.refl W)

lemma permWord_apply (σ : Equiv.Perm A) (x : A → W) : permWord W σ x = x ∘ σ := rfl

lemma permWord_mul (σ τ : Equiv.Perm A) :
    permWord W (σ * τ) = (permWord W σ).trans (permWord W τ) := Equiv.ext fun _ => rfl

def Invariant (Z : Mat (A → W)) : Prop := ∀ σ, pull (permWord W σ) Z = Z

lemma BiSymmetric.via_eq {F : Matrix (A → W) (B → V) ℝ} (hf : BiSymmetric F)
    (σ : Equiv.Perm A) (τ : Equiv.Perm B) : via (permWord W σ) (permWord V τ) F = F :=
  Matrix.ext fun _ _ => hf _ _ _ _

lemma BiSymmetric.scale {F : Matrix (A → W) (B → V) ℝ} (hf : BiSymmetric F) (a : ℝ) :
    BiSymmetric (a • F) := by
  intro x y σ τ
  rw [Matrix.smul_apply,hf,Matrix.smul_apply]

lemma Invariant.inv [Fintype A] [DecidableEq A] [Fintype W] [DecidableEq W]
    {Z : Mat (A → W)} (hz : Invariant Z) : Invariant Z⁻¹ := by
  intro σ
  rw [pull_inv,hz]

lemma BiSymmetric.action [Fintype A] [DecidableEq A] [Fintype W]
    [Fintype B] [DecidableEq B] [Fintype V] {F : Matrix (A → W) (B → V) ℝ}
    (hf : BiSymmetric F) {P : Mat (A → W)} {Q : Mat (B → V)}
    (hp : Invariant P) (hq : Invariant Q) : BiSymmetric (act P Q F) := by
  intro x y σ τ
  change via (permWord W σ) (permWord V τ) (act P Q F) x y = _
  rw [via_act,hp,hq,hf.via_eq]

def move (σ : Equiv.Perm A) (C : Finset A) := C.map σ.toEmbedding

@[simp] lemma move_mem (σ : Equiv.Perm A) (C : Finset A) (x : A) :
    σ x ∈ move σ C ↔ x ∈ C := by simp [move]

@[simp] lemma move_cancel (σ : Equiv.Perm A) (C : Finset A) :
    move σ.symm (move σ C) = C := by
  ext x
  exact (show x ∈ move σ.symm (move σ C) ↔ σ x ∈ move σ C by simp [move]).trans
    (move_mem σ C x)

lemma move_inj (σ : Equiv.Perm A) : Function.Injective (move σ) :=
  Function.LeftInverse.injective (move_cancel σ)

def piece (σ : Equiv.Perm A) (C : Finset A) : ↥C ≃ ↥(move σ C) :=
  Equiv.subtypeEquiv σ fun i => (move_mem σ C i).symm

def pieceWords (W : Type) (σ : Equiv.Perm A) (C : Finset A) :
    Words W (move σ C) ≃ Words W C :=
  Equiv.arrowCongr (piece σ C).symm (Equiv.refl W)

lemma piece_portion (σ : Equiv.Perm A) (C : Finset A) (x : A → W) :
    pieceWords W σ C (portionOf (move σ C) x) = portionOf C (x ∘ σ) := rfl

def Natural (D : Family A W) : Prop :=
  ∀ σ C, D (move σ C) = pull (pieceWords W σ C) (D C)

variable [Fintype A] [DecidableEq A]

def restPiece (σ : Equiv.Perm A) (C : Finset A) : ↥(Cᶜ) ≃ ↥(move σ C)ᶜ :=
  Equiv.subtypeEquiv σ fun i => by simp only [mem_compl,move_mem]

def restWords (W : Type) (σ : Equiv.Perm A) (C : Finset A) :
    Words W (move σ C)ᶜ ≃ Words W Cᶜ :=
  Equiv.arrowCongr (restPiece σ C).symm (Equiv.refl W)

lemma piece_cut (σ : Equiv.Perm A) (C : Finset A) :
    ((cutWords W (move σ C)).trans ((pieceWords W σ C).prodCongr (restWords W σ C))).trans
      (cutWords W C).symm = permWord W σ := by
  ext x i
  apply congrFun _ i
  apply (cutWords W C).injective
  rw [Equiv.trans_apply,Equiv.apply_symm_apply]
  rfl

variable [Fintype W] {Z : Mat (A → W)}

lemma Invariant.marginals (hz : Invariant Z) : Natural (marginals Z) := by
  intro σ C
  have he : pull (cutWords W (move σ C)).symm Z =
      pull ((pieceWords W σ C).prodCongr (restWords W σ C)) (pull (cutWords W C).symm Z) := by
    apply pull_injective (cutWords W (move σ C))
    rw [pull_cancel',pull_comp,pull_comp,piece_cut,hz]
  unfold ScaleAlgebra.marginals marginal
  rw [he,turn_pull,ptr_pull]

lemma Invariant.derived [Nonempty (A → W)] [DecidableEq W] (hz : Invariant Z) (hp : Z.PosDef) :
    Natural (derivedFamily hp) := by
  intro σ C
  apply square_unique (root_psd _) (pull_psd _ (root_psd _))
  rw [← pull_mul,root_mul,root_mul]
  exact hz.marginals _ _

end LogRank.ScaleAlgebra
end

-- LogRank.ScaleAlgebra.Equivariance
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

variable {A W : Type} [DecidableEq A] {p : Blocks A}

def moveBlocks (σ : Equiv.Perm A) (p : Blocks A) := p.image (move σ)

@[simp] lemma moveBlocks_cancel (σ : Equiv.Perm A) (p : Blocks A) :
    moveBlocks σ.symm (moveBlocks σ p) = p := by
  simp [moveBlocks,image_image,Function.comp_def]

lemma moveBlocks_packing (σ : Equiv.Perm A) (hp : Packing p) : Packing (moveBlocks σ p) := by
  constructor
  · intro C hc
    obtain ⟨E,he,rfl⟩ := mem_image.mp hc
    obtain ⟨x,hx⟩ := hp.nonempty E he
    exact ⟨σ x,(move_mem _ _ _).mpr hx⟩
  intro C hc D hd hn
  obtain ⟨E,he,rfl⟩ := mem_image.mp hc
  obtain ⟨F,hf,rfl⟩ := mem_image.mp hd
  apply Finset.disjoint_left.mpr
  intro i hi hj
  obtain ⟨x,rfl⟩ := σ.surjective i
  exact Finset.disjoint_left.mp (hp.disjoint _ he _ hf (fun h => hn (by rw [h])))
    ((move_mem _ _ _).mp hi) ((move_mem _ _ _).mp hj)

lemma coeff_move (n : ℕ) (σ : Equiv.Perm A) (p : Blocks A) :
    coeff n (moveBlocks σ p) = coeff n p := by
  rw [coeff,moveBlocks,prod_image (move_inj σ).injOn,coeff]
  simp only [move,card_map]

variable [Fintype A]

lemma moveBlocks_full (σ : Equiv.Perm A) (hp : p ∈ parts univ) :
    moveBlocks σ p ∈ parts univ := by
  obtain ⟨hp,he⟩ := mem_parts.mp hp
  refine mem_parts.mpr ⟨moveBlocks_packing σ hp,eq_univ_of_forall fun x => ?_⟩
  obtain ⟨i,rfl⟩ := σ.surjective x
  obtain ⟨C,hc,hi⟩ := mem_biUnion.mp (show i ∈ covered p by rw [he]; simp)
  exact subset_covered (show move σ C ∈ moveBlocks σ p from mem_image_of_mem _ hc)
    ((move_mem σ C i).mpr hi)

lemma sum_moveBlocks {T : Type} [AddCommMonoid T] (σ : Equiv.Perm A) (f : Blocks A → T) :
    ∑ p ∈ parts univ, f (moveBlocks σ p) = ∑ p ∈ parts univ, f p := by
  exact sum_bij' (fun p _ => moveBlocks σ p) (fun p _ => moveBlocks σ.symm p)
    (fun _ hp => moveBlocks_full _ hp) (fun _ hp => moveBlocks_full _ hp)
    (fun _ _ => moveBlocks_cancel _ _) (fun p _ => moveBlocks_cancel σ.symm p) (fun _ _ => rfl)

variable {D : Family A W}

lemma Natural.block (hd : Natural D) (σ : Equiv.Perm A) (C : Finset A) (x y : A → W) :
    blockEntry D univ (move σ C) (allWords A W x) (allWords A W y) =
      blockEntry D univ C (allWords A W (permWord W σ x)) (allWords A W (permWord W σ y)) := by
  rw [blockEntry_of_subset _ (subset_univ _),blockEntry_of_subset _ (subset_univ _),
    hd σ C]
  rfl

lemma Natural.tensor (hd : Natural D) (σ : Equiv.Perm A) (p : Blocks A) (x y : A → W) :
    blockTensor D univ (moveBlocks σ p) (allWords A W x) (allWords A W y) =
      blockTensor D univ p (allWords A W (permWord W σ x)) (allWords A W (permWord W σ y)) := by
  rw [blockTensor_apply,moveBlocks,prod_image (move_inj σ).injOn,blockTensor_apply]
  exact prod_congr rfl fun _ _ => hd.block _ _ _ _

theorem Natural.whole_invariant (hd : Natural D) (n : ℕ) : Invariant (whole n D) := by
  intro σ
  ext x y
  simp only [whole,assemble,pull_apply,Matrix.sum_apply]
  conv_rhs => rw [← sum_moveBlocks σ]
  refine sum_congr rfl fun p _ => ?_
  rw [weightedBlock,weightedBlock,Matrix.smul_apply,Matrix.smul_apply,coeff_move,hd.tensor]

end LogRank.ScaleAlgebra
end

-- LogRank.ScaleAlgebra.Orbit
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

open scoped ComplexOrder

variable {A W : Type} [Fintype A] [DecidableEq A] {S : Finset A}

abbrev Both (S : Finset A) := Equiv.Perm (↥S) × Equiv.Perm (↥(Sᶜ))

def within (S : Finset A) (p : Both S) : Equiv.Perm A :=
  (halves S).symm.trans ((parallel p).trans (halves S))

lemma within_left (S : Finset A) (p : Both S) (i : S) :
    within S p i.val = (p.1 i).val := by
  change halves S (parallel p ((halves S).symm (halves S (.inl i)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

lemma within_right (S : Finset A) (p : Both S) (i : ↥(Sᶜ)) :
    within S p i.val = (p.2 i).val := by
  change halves S (parallel p ((halves S).symm (halves S (.inr i)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

lemma within_injective (S : Finset A) : Function.Injective (within S) := by
  intro p q h
  apply Prod.ext
  · exact Equiv.ext fun i => Subtype.ext
      ((within_left S p i).symm.trans ((congrArg (fun σ : Equiv.Perm A => σ i) h).trans
        (within_left S q i)))
  exact Equiv.ext fun i => Subtype.ext
    ((within_right S p i).symm.trans ((congrArg (fun σ : Equiv.Perm A => σ i) h).trans
      (within_right S q i)))

lemma within_cut (W : Type) (S : Finset A) (p : Both S) :
    (permWord W (within S p)).trans (cutWords W S) =
      (cutWords W S).trans ((permWord W p.1).prodCongr (permWord W p.2)) := by
  apply Equiv.ext
  intro x
  apply Prod.ext
  · funext i
    exact congrArg x (within_left S p i)
  funext i
  exact congrArg x (within_right S p i)

def orbit (n : ℕ) (X : Mat (A → W)) : Mat (A → W) :=
  ((2:ℝ)^n / (Fintype.card (Equiv.Perm A):ℝ)) •
    ∑ σ : Equiv.Perm A, pull (permWord W σ) X

lemma orbit_invariant (n : ℕ) (X : Mat (A → W)) : Invariant (orbit n X) := by
  intro σ
  rw [orbit,pull_smul,pull_sum]
  simp_rw [pull_comp,← permWord_mul]
  exact congrArg (fun Y => ((2:ℝ)^n / (Fintype.card (Equiv.Perm A):ℝ)) • Y)
    (Equiv.sum_comp (Equiv.mulLeft σ) (fun τ => pull (permWord W τ) X))

lemma orbit_psd (n : ℕ) {X : Mat (A → W)} (hx : X.PosSemidef) : (orbit n X).PosSemidef :=
  (posSemidef_sum _ fun _ _ => pull_psd _ hx).smul (by positivity)

variable [Fintype W]

lemma orbit_trace (n : ℕ) (X : Mat (A → W)) :
    (orbit n X).trace = (2:ℝ)^n * X.trace := by
  rw [orbit,trace_smul,trace_sum]
  simp only [trace_pull,sum_const,card_univ,nsmul_eq_mul,smul_eq_mul]
  field_simp

theorem orbit_dominates {n : ℕ} (ha : Fintype.card A ≤ n)
    (S : Finset A) {X : Mat (A → W)} (hx : X.PosSemidef)
    (h : ∀ p, pull (permWord W (within S p)) X = X) : Dom X (orbit n X) := by
  intro v
  have hh := sum_injection (within_injective S)
    (g := fun σ => quad (pull (permWord W σ) X) v)
    (fun _ => quad_nonneg (pull_psd _ hx) v)
  simp only [h,sum_const,card_univ,nsmul_eq_mul] at hh
  have hc : (Fintype.card (Equiv.Perm A):ℝ) ≤ 2^n * Fintype.card (Both S) :=
    (parallel_count (halves S)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) ha) (Nat.cast_nonneg _))
  rw [orbit,quad_smul,quad_sum,div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
  refine (mul_le_mul_of_nonneg_right hc (quad_nonneg hx v)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hh (by positivity)

end LogRank.ScaleAlgebra
end

-- LogRank.ScaleAlgebra.Seed
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

open scoped ComplexOrder

variable {I A W : Type}

def flat (I : Type) [Fintype I] [DecidableEq I] : Mat I := (Fintype.card I:ℝ)⁻¹ • (1 : Mat I)

lemma flat_pd [Fintype I] [DecidableEq I] [Nonempty I] : (flat I).PosDef :=
  PosDef.one.smul (by positivity)

lemma flat_trace [Fintype I] [DecidableEq I] [Nonempty I] : (flat I).trace = 1 := by
  rw [flat,trace_smul,trace_one,smul_eq_mul,inv_mul_cancel₀ (by positivity)]

lemma pull_flat [Fintype I] [DecidableEq I] (e : Equiv.Perm I) :
    pull e (flat I) = flat I := by rw [flat,pull_smul,pull_one]

variable [Fintype A] [DecidableEq A] [Fintype W]

def projectTest (X : Mat (A → W)) : Mat (A → W) := act (symm W A) (symm W A) X

lemma projectTest_psd {X : Mat (A → W)} (hx : X.PosSemidef) :
    (projectTest X).PosSemidef := tr_congr _ hx

lemma projectTest_bound (X : Mat (A → W)) : fnorm (projectTest X) ≤ fnorm X :=
  (fnorm_small_right symm_small.transpose _).trans (fnorm_small_left symm_small _)

lemma symm_row (x y : A → W) (σ : Equiv.Perm A) :
    symm W A (permWord W σ x) y = symm W A x y := by
  have ht : (symm W A * symm W A) (permWord W σ x) y =
      (symm W A * symm W A) x y := symm_invariant ((symm W A).col y) x σ
  rwa [symm_idem] at ht

lemma projectTest_invariant (X : Mat (A → W)) : Invariant (projectTest X) := by
  intro σ
  ext x y
  simp only [projectTest,act,pull_apply,Matrix.mul_apply,transpose_apply,symm_row]

variable [DecidableEq W] {S : Finset A}

def seed (S : Finset A) (X : Mat (Words W S)) : Mat (A → W) :=
  pull (cutWords W S) ((projectTest X * projectTest X) ⊗ₖ flat (Words W Sᶜ))

lemma seed_within (S : Finset A) (X : Mat (Words W S)) (p : Both S) :
    pull (permWord W (within S p)) (seed S X) = seed S X := by
  rw [seed,pull_comp,within_cut,← pull_comp,pull_prod,pull_mul,
    projectTest_invariant,pull_flat]

local instance {A W : Type} [Nonempty (A → W)] (S : Finset A) : Nonempty (Words W S) := words_nonempty S

variable [Nonempty (A → W)]

lemma seed_psd {X : Mat (Words W S)} (hx : X.PosSemidef) : (seed S X).PosSemidef := by
  have hs := projectTest_psd hx
  apply pull_psd
  apply kron_psd _ flat_pd.posSemidef
  simpa only [symm_of_psd hs] using gram_psd (projectTest X)

lemma seed_trace {X : Mat (Words W S)} (hx : X ∈ coneBall _) : (seed S X).trace ≤ 1 := by
  have hs := projectTest_psd hx.1
  rw [seed,trace_pull,trace_kronecker,flat_trace,mul_one]
  have ht := pow_le_pow_left₀ (fnorm_nn _) ((projectTest_bound X).trans hx.2) 2
  rw [fnorm_sq,hs2_tr,symm_of_psd hs,one_pow] at ht
  exact ht

lemma marginal_seed (S : Finset A) (X : Mat (Words W S)) :
    marginal S (seed S X) = projectTest X * projectTest X := by
  rw [seed,marginal_tensor,flat_trace,one_smul]

lemma seed_dominates {n : ℕ} (ha : Fintype.card A ≤ n)
    {X : Mat (Words W S)} (hx : X.PosSemidef) :
    Dom (projectTest X * projectTest X) (marginal S (orbit n (seed S X))) := by
  rw [← marginal_seed S X]
  exact marginal_dom S (orbit_dominates ha S (seed_psd hx) (seed_within S X))

end LogRank.ScaleAlgebra
end

-- LogRank.ScaleAlgebra.Trial
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

open scoped ComplexOrder

variable {A W I : Type} [Fintype A] [DecidableEq A] [Fintype W] [DecidableEq W]
  [Fintype I] {n : ℕ}

abbrev Tests (C : I → Finset A) (W : Type) := (i : I) → Mat (Words W (C i))

def Valid (C : I → Finset A) (X : Tests C W) := ∀ i, X i ∈ coneBall _

def trial (n : ℕ) (C : I → Finset A) (X : Tests C W) : Mat (A → W) :=
  portion n • (flat (A → W) + ∑ i, orbit n (seed (C i) (X i)))

variable {C : I → Finset A} {X : Tests C W}

lemma trial_invariant (n : ℕ) (C : I → Finset A) (X : Tests C W) :
    Invariant (trial n C X) := by
  intro σ
  have hh (Y Z : Mat (A → W)) :
      pull (permWord W σ) (Y + Z) = pull (permWord W σ) Y + pull (permWord W σ) Z := rfl
  rw [trial,pull_smul,hh,pull_flat,pull_sum]
  simp_rw [orbit_invariant _ _ σ]

variable [Nonempty (A → W)]

lemma trial_pd (n : ℕ) (hx : Valid C X) : (trial n C X).PosDef := by
  exact (flat_pd.add_posSemidef
    (posSemidef_sum _ fun i _ => orbit_psd _ (seed_psd (hx i).1))).smul (portion_pos _)

lemma trial_trace (hi : Fintype.card I ≤ 2^n) (hx : Valid C X) : (trial n C X).trace ≤ 1 := by
  rw [trial,trace_smul,trace_add,flat_trace,trace_sum,smul_eq_mul,portion,
    inv_mul_le_iff₀ (by positivity),mul_one]
  apply add_le_add_right
  calc
    _ ≤ ∑ _i : I, (2:ℝ)^n := sum_le_sum fun i _ => by
      rw [orbit_trace]
      exact mul_le_of_le_one_right (by positivity) (seed_trace (hx i))
    _ ≤ _ := by
      rw [sum_const,card_univ,nsmul_eq_mul,mul_comm 2 n,pow_mul,sq]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) (by positivity)

lemma trial_dom (n : ℕ) (hx : Valid C X) (i : I) :
    Dom (portion n • orbit n (seed (C i) (X i))) (trial n C X) := by
  apply Dom.scale _ (portion_pos n).le
  intro v
  rw [quad_plus,quad_sum]
  exact (single_le_sum (f := fun j => quad (orbit n (seed (C j) (X j))) v)
    (fun j _ => quad_nonneg (orbit_psd _ (seed_psd (hx j).1)) v) (mem_univ i)).trans
    (le_add_of_nonneg_left (quad_nonneg flat_pd.posSemidef _))

def trialFamily (n : ℕ) (hx : Valid C X) : Family A W := derivedFamily (trial_pd n hx)

lemma trial_valid (hi : Fintype.card I ≤ 2^n) (hx : Valid C X) :
    Admissible (trialFamily n hx) :=
  derived_admissible (trial_pd n hx) (trial_trace hi hx)

lemma trial_natural (n : ℕ) (hx : Valid C X) : Natural (trialFamily n hx) :=
  (trial_invariant _ _ _).derived _

lemma trial_derived (n : ℕ) (hx : Valid C X) : Derived (trialFamily n hx) (trial n C X) :=
  derived_family _

theorem trial_covers (ha : Fintype.card A ≤ n) (hx : Valid C X) (i : I) :
    Dom (√(portion n) • projectTest (X i)) (trialFamily n hx (C i)) := by
  have hf := portion_pos n
  have ht : (trialFamily n hx (C i)).PosSemidef :=
    root_psd (marginal_pd (C i) (trial_pd n hx)).posSemidef
  apply square_dom ((projectTest_psd (hx i).1).smul (sqrt_nonneg _)) ht
  rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,← sq,sq_sqrt hf.le,
    trial_derived n hx (C i)]
  refine ((seed_dominates ha (hx i).1).scale hf.le).trans ?_
  rw [← marginal_scale]
  exact marginal_dom _ (trial_dom n hx i)

end LogRank.ScaleAlgebra
end

-- LogRank.ScaleAlgebra.Single
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

open scoped ComplexOrder

variable {I J : Type} [Fintype I] [Fintype J]

lemma projector_norm (v : I → ℝ) : fnorm (projector v) = v ⬝ᵥ v := by
  rw [fnorm,hs2_trace,symm_of_psd (posSemidef_projector _),← quad_trace,
    quad_projector,sqrt_sq (dot_nn _)]

lemma cone_le_one [DecidableEq I] {X : Mat I} (hx : X ∈ coneBall I) : Dom X 1 := by
  intro v
  have h := (le_abs_self _).trans (ip_bound X (projector v))
  rw [ip,symm_of_psd hx.1,← quad_trace,projector_norm] at h
  rw [quad_one]
  exact h.trans (mul_le_of_le_one_left (dot_nn _) hx.2)

lemma energy_projector (X : Matrix I J ℝ) (v : I → ℝ) (w : J → ℝ) :
    energy X (projector v) (projector w) = (v ⬝ᵥ X *ᵥ w)^2 := by
  have ht := quad_compress Xᵀ (projector w) v
  rw [transpose_transpose] at ht
  rw [energy_flip,ip,symm_of_psd (posSemidef_projector _),trace_mul_comm,← quad_trace,
    act,ht,quad_projector,dotProduct_comm,← mv_dot]

lemma small_of_energy (X : Matrix I J ℝ) {r c : ℝ} (hc : r^2 * c ≤ 1)
    (h : ∀ P : Mat I, P.PosSemidef → ∀ Q : Mat J, Q.PosSemidef →
      energy X P Q ≤ c * fnorm P * fnorm Q) : Small (r • X) := by
  intro w
  let v := X *ᵥ w
  have ht := h (projector v) (posSemidef_projector _) (projector w) (posSemidef_projector _)
  rw [energy_projector,projector_norm,projector_norm] at ht
  rw [smul_mulVec,dot_scale]
  by_cases hv : v = 0
  · change r^2 * (v ⬝ᵥ v) ≤ _
    rw [hv,zero_dotProduct,mul_zero]
    exact dot_nn _
  have hp : 0 < v ⬝ᵥ v := (dot_nn v).lt_of_ne (Ne.symm (dot_eq_zero.not.mpr hv))
  apply le_of_mul_le_mul_left _ hp
  calc
    _ = r^2 * (v ⬝ᵥ v)^2 := by change v ⬝ᵥ v * (r^2 * (v ⬝ᵥ v)) = _; ring
    _ ≤ r^2 * (c * (v ⬝ᵥ v) * (w ⬝ᵥ w)) := mul_le_mul_of_nonneg_left ht (sq_nonneg _)
    _ = r^2 * c * (v ⬝ᵥ v * (w ⬝ᵥ w)) := by ring
    _ ≤ _ := mul_le_of_le_one_left (mul_nonneg hp.le (dot_nn _)) hc

variable {A W : Type} [Fintype A] [DecidableEq A] [Fintype W]
  {S : Finset A} {D : Family A W}

def unitFactor (n s : ℕ) : ℝ := √(portion n) * blockWeight n s ^ 2

lemma unitFactor_pos (n s : ℕ) : 0 < unitFactor n s :=
  mul_pos (sqrt_pos.mpr (portion_pos _)) (pow_pos (blockWeight_pos _ _) _)

lemma unitFactor_product (n s t : ℕ) :
    unitFactor n s * unitFactor n t =
      portion n * blockWeight n s ^ 2 * blockWeight n t ^ 2 := by
  unfold unitFactor
  rw [mul_mul_mul_comm,← sq,sq_sqrt (portion_pos _).le,mul_assoc]

lemma retain_one (n : ℕ) (d : Admissible D) (S : Finset A) :
    Dom ((Division.all S).combine (blockWeight n S.card ^ 2 • D S)
      (assemble n D Sᶜ)) (assemble n D univ) := by
  rcases S.eq_empty_or_nonempty with rfl|hs
  · rw [card_empty,blockWeight_zero,one_pow,one_smul]
    refine Dom.trans ?_ (retain_empty n d (Division.all ∅))
    apply dom_pull
    exact kron_dom (d.pd _).posSemidef (assemble_pd n d _).posSemidef PosSemidef.one
      (assemble_pd n d _).posSemidef (cone_le_one ⟨(d.pd _).posSemidef,d.bound _⟩) (Dom.refl _)
  exact retain_single n d (Division.all S) hs

lemma cut_lower {X : Mat (Words W S)} (n : ℕ) (d : Admissible D) (hx : X.PosSemidef)
    (h : Dom (√(portion n) • X) (D S)) :
    Dom ((unitFactor n S.card • X) ⊗ₖ assemble n D Sᶜ)
      (pull (cutWords W S).symm (whole n D)) := by
  apply pull_dom (cutWords W S)
  rw [pull_cancel',whole,← all_cut,← pull_comp]
  apply dom_pull
  refine Dom.trans ?_ (retain_one n d S)
  apply dom_pull
  refine kron_dom (hx.smul (unitFactor_pos _ _).le) (assemble_pd _ d _).posSemidef
    ((d.pd _).posSemidef.smul (sq_nonneg _)) (assemble_pd _ d _).posSemidef ?_ (Dom.refl _)
  simpa only [smul_smul,mul_comm _ (√_),unitFactor] using h.scale (sq_nonneg (blockWeight n S.card))

end LogRank.ScaleAlgebra
end

-- LogRank.ScaleAlgebra.Projection
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

variable {A B W V I J : Type}

lemma energy_congr [Fintype I] [Fintype J] [Fintype A] [Fintype B]
    (P : Matrix A I ℝ) (Q : Matrix B J ℝ) (G : Matrix I J ℝ) (X : Mat A) (Y : Mat B) :
    energy (act P Q G) X Y = energy G (act Pᵀ Pᵀ X) (act Qᵀ Qᵀ Y) := by
  rw [energy,act_comp,act_pair,energy]
  simp only [act,transpose_transpose,Matrix.mul_assoc]

lemma energy_project [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    [Fintype W] [Fintype V] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {G : Matrix ((A → W) × I) ((B → V) × J) ℝ}
    (hg : act (symm W A ⊗ₖ (1 : Mat I)) (symm V B ⊗ₖ (1 : Mat J)) G = G)
    (X : Mat (A → W)) (Y : Mat (B → V)) (R : Mat I) (T : Mat J) :
    energy G (projectTest X ⊗ₖ R) (projectTest Y ⊗ₖ T) =
      energy G (X ⊗ₖ R) (Y ⊗ₖ T) := by
  have h := energy_congr (symm W A ⊗ₖ (1 : Mat I))
    (symm V B ⊗ₖ (1 : Mat J)) G (X ⊗ₖ R) (Y ⊗ₖ T)
  simp only [hg,kron_trans,symm_tr,transpose_one,act_kron,act_one] at h
  exact h.symm

variable [Fintype A] [DecidableEq A]

lemma cut_permute (S : Finset A) (x : Words W S) (y : Words W Sᶜ) (σ : Equiv.Perm (↥S)) :
    (cutWords W S).symm (x ∘ σ,y) = (cutWords W S).symm (x,y) ∘ within S (σ,1) := by
  apply (cutWords W S).injective
  rw [Equiv.apply_symm_apply]
  have hh := Equiv.congr_fun (within_cut W S (σ,1)) ((cutWords W S).symm (x,y))
  rw [Equiv.trans_apply,Equiv.trans_apply,Equiv.apply_symm_apply] at hh
  exact hh.symm

variable [Fintype W]

lemma project_left [Fintype I] [DecidableEq I] (F : Matrix ((A → W) × I) J ℝ)
    (h : ∀ x i j (σ : Equiv.Perm A), F (x ∘ σ,i) j = F (x,i) j) :
    (symm W A ⊗ₖ (1 : Mat I)) * F = F := by
  ext ⟨x,i⟩ j
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,kron_entry,Matrix.one_apply,
    mul_ite,mul_one,mul_zero,ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]
  exact congrFun (symm_fixed (v := fun y => F (y,i) j) (fun y σ => h y i j σ)) x

variable [Fintype B] [DecidableEq B] [Fintype V] {G : Matrix (A → W) (B → V) ℝ}

lemma BiSymmetric.cut_fixed (hg : BiSymmetric G) (S : Finset A) (T : Finset B)
    [DecidableEq (Words W Sᶜ)] [DecidableEq (Words V Tᶜ)] :
    act (symm W S ⊗ₖ (1 : Mat (Words W Sᶜ))) (symm V T ⊗ₖ (1 : Mat (Words V Tᶜ)))
      (cutAt S T G) = cutAt S T G := by
  have hl : (symm W S ⊗ₖ (1 : Mat (Words W Sᶜ))) * cutAt S T G = cutAt S T G := by
    apply project_left
    intro x i j σ
    rw [cutAt,Matrix.submatrix_apply,Matrix.submatrix_apply,cut_permute]
    exact hg _ _ _ 1
  have hr : (symm V T ⊗ₖ (1 : Mat (Words V Tᶜ))) * (cutAt S T G)ᵀ = (cutAt S T G)ᵀ := by
    apply project_left
    intro x i j σ
    rw [transpose_apply,transpose_apply,cutAt,Matrix.submatrix_apply,Matrix.submatrix_apply,
      cut_permute]
    exact hg _ _ 1 _
  rw [act,hl]
  exact Matrix.transpose_injective (by rw [transpose_mul,transpose_transpose,hr])

lemma BiSymmetric.cut_energy (hg : BiSymmetric G) (S : Finset A) (T : Finset B)
    (X : Mat (Words W S)) (Y : Mat (Words V T)) (R : Mat (Words W Sᶜ)) (U : Mat (Words V Tᶜ)) :
    energy (cutAt S T G) (projectTest X ⊗ₖ R) (projectTest Y ⊗ₖ U) =
      energy (cutAt S T G) (X ⊗ₖ R) (Y ⊗ₖ U) :=
  energy_project (hg.cut_fixed S T) X Y R U

end LogRank.ScaleAlgebra
end

-- LogRank.ScaleAlgebra.Tests
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

open scoped ComplexOrder

variable {A B W V : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  [Fintype W] [Fintype V] {D : Family A W} {E : Family B V} {n : ℕ}
  {S : Finset A} {T : Finset B} {G : Matrix (A → W) (B → V) ℝ}

def form (n : ℕ) (D : Family A W) (E : Family B V) (G : Matrix (A → W) (B → V) ℝ)
    (S : Finset A) (T : Finset B) : Mat (Words W S × Words V T) :=
  density (cutAt S T G) (assemble n D Sᶜ) (assemble n E Tᶜ)

lemma form_psd (n : ℕ) (d : Admissible D) (e : Admissible E)
    (G : Matrix (A → W) (B → V) ℝ) (S : Finset A) (T : Finset B) :
    (form n D E G S T).PosSemidef := density_psd _
      (assemble_pd _ d _).posSemidef (assemble_pd _ e _).posSemidef

lemma form_probe (n : ℕ) (D : Family A W) (E : Family B V)
    (G : Matrix (A → W) (B → V) ℝ) (S : Finset A) (T : Finset B)
    (X : Mat (Words W S)) (Y : Mat (Words V T)) :
    probe (form n D E G S T) X Y =
      energy (cutAt S T G) (X ⊗ₖ assemble n D Sᶜ) (Y ⊗ₖ assemble n E Tᶜ) :=
  probe_density _ _ _ _ _

lemma energy_whole (n : ℕ) (D : Family A W) (E : Family B V)
    (G : Matrix (A → W) (B → V) ℝ) (S : Finset A) (T : Finset B) :
    energy (cutAt S T G) (pull (cutWords W S).symm (whole n D))
      (pull (cutWords V T).symm (whole n E)) = energy G (whole n D) (whole n E) :=
  energy_via _ _ _ _ _

lemma covered_test (d : Admissible D) (e : Admissible E)
    (hg : BiSymmetric G) (he : energy G (whole n D) (whole n E) = 1)
    {X : Mat (Words W S)} {Y : Mat (Words V T)} (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (hX : Dom (√(portion n) • projectTest X) (D S))
    (hY : Dom (√(portion n) • projectTest Y) (E T)) :
    probe (form n D E G S T) X Y ≤ threshold n S.card T.card := by
  have hh := energy_mono (cutAt S T G) (pull_psd _ (whole_pd n d).posSemidef)
    (kron_psd ((projectTest_psd hy).smul (unitFactor_pos n T.card).le)
      (assemble_pd n e _).posSemidef)
    (cut_lower n d (projectTest_psd hx) hX) (cut_lower n e (projectTest_psd hy) hY)
  rw [energy_whole,he,smul_kronecker,smul_kronecker,energy_scale,hg.cut_energy,
    unitFactor_product] at hh
  rw [form_probe,threshold,← one_div,le_div_iff₀, mul_comm]
  · exact hh
  exact mul_pos (mul_pos (portion_pos _) (pow_pos (blockWeight_pos _ _) _))
    (pow_pos (blockWeight_pos _ _) _)

def TestBound (n : ℕ) (D : Family A W) (E : Family B V) (G : Matrix (A → W) (B → V) ℝ) : Prop :=
  ∀ (S : Finset A) (T : Finset B) (X : Mat (Words W S)), X.PosSemidef →
    ∀ Y : Mat (Words V T), Y.PosSemidef →
      energy (cutAt S T G) (X ⊗ₖ assemble n D Sᶜ) (Y ⊗ₖ assemble n E Tᶜ) ≤
        2 * threshold n S.card T.card * fnorm X * fnorm Y

omit [Fintype W] in
lemma assemble_trivial (n : ℕ) (D : Family A W) {S : Finset A} (hs : S = ∅)
    (x y : Words W S) : assemble n D S x y = 1 := by
  subst S
  rw [assemble_empty,Subsingleton.elim x y,Matrix.one_apply_eq]

omit [Fintype W] in
lemma all_extension (n : ℕ) (D : Family A W) (X : Mat (A → W)) :
    pull (cutWords W univ) (pull (allWords A W).symm X ⊗ₖ assemble n D univᶜ) = X := by
  ext x y
  rw [pull_apply,kron_entry,assemble_trivial n D (by simp),mul_one]
  rfl

theorem TestBound.small (h : TestBound n D E G) :
    Small (gain n (Fintype.card A) (Fintype.card B) • G) := by
  apply small_of_energy G (gain_threshold n _ _)
  intro X hx Y hy
  have hh := h univ univ _ (pull_psd (allWords A W).symm hx) _
    (pull_psd (allWords B V).symm hy)
  change energy (via (cutWords W univ).symm (cutWords V univ).symm G) _ _ ≤ _ at hh
  rw [energy_pull,Equiv.symm_symm,Equiv.symm_symm,all_extension,all_extension,
    card_univ,card_univ] at hh
  simpa only [pull,fnorm_via] using hh

end LogRank.ScaleAlgebra
end

-- LogRank.ScaleAlgebra.Normalize
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {P : Mat I} {Q : Mat J} {F G : Matrix I J ℝ}

lemma act_inverse (hp : P.PosDef) (hq : Q.PosDef) (F : Matrix I J ℝ) :
    act P Q (act P⁻¹ Q⁻¹ F) = F := by
  rw [act_comp,right_inv hp,right_inv hq,act_one]

lemma act_ne_zero (hp : P.PosDef) (hq : Q.PosDef) (h : F ≠ 0) : act P Q F ≠ 0 := by
  intro he
  have ht := congrArg (act P⁻¹ Q⁻¹) he
  rw [act_comp,left_inv hp,left_inv hq,act_one] at ht
  exact h (ht.trans (by simp [act]))

lemma energy_as_norm (hp : P.PosSemidef) (hq : Q.PosSemidef) (F : Matrix I J ℝ) :
    energy F P Q = fnorm (act (root hp) (root hq) F)^2 := by
  rw [fnorm_sq,act_norm,root_gram,root_gram]

lemma energy_pos (hp : P.PosDef) (hq : Q.PosDef) (h : F ≠ 0) : 0 < energy F P Q := by
  rw [energy_as_norm hp.posSemidef hq.posSemidef]
  exact pow_pos (fnorm_pos.mpr (act_ne_zero (root_pd hp) (root_pd hq) h)) _

def scale (P : Mat I) (Q : Mat J) (F : Matrix I J ℝ) : ℝ :=
  √(ip F (act P⁻¹ Q⁻¹ F))

def witness (P : Mat I) (Q : Mat J) (F : Matrix I J ℝ) : Matrix I J ℝ :=
  (scale P Q F)⁻¹ • act P⁻¹ Q⁻¹ F

lemma inverse_pair (hp : P.PosDef) (hq : Q.PosDef) (F : Matrix I J ℝ) :
    ip F (act P⁻¹ Q⁻¹ F) = energy (act P⁻¹ Q⁻¹ F) P Q := by
  rw [energy,act_inverse hp hq,ip_comm]

lemma inverse_pos (hp : P.PosDef) (hq : Q.PosDef) (h : F ≠ 0) :
    0 < ip F (act P⁻¹ Q⁻¹ F) := by
  rw [inverse_pair hp hq]
  apply energy_pos hp hq
  intro hz
  apply h
  rw [← act_inverse hp hq F,hz]
  simp [act]

lemma scale_pos (hp : P.PosDef) (hq : Q.PosDef) (h : F ≠ 0) : 0 < scale P Q F :=
  sqrt_pos.mpr (inverse_pos hp hq h)

lemma witness_norm (hp : P.PosDef) (hq : Q.PosDef) (h : F ≠ 0) :
    energy (witness P Q F) P Q = 1 := by
  have ht : scale P Q F ^ 2 = ip F (act P⁻¹ Q⁻¹ F) := sq_sqrt (inverse_pos hp hq h).le
  have hs := scale_pos hp hq h
  rw [witness,energy,act_scale,act_inverse hp hq,ip_smul,ip_smul_right,
    ip_comm,← ht]
  field_simp

lemma witness_recover (hp : P.PosDef) (hq : Q.PosDef) (h : F ≠ 0) :
    F = scale P Q F • act P Q (witness P Q F) := by
  rw [witness,act_scale,act_inverse hp hq,smul_smul,
    mul_inv_cancel₀ (scale_pos hp hq h).ne',one_smul]

lemma weighted_pair (hp : P.PosSemidef) (hq : Q.PosSemidef) (G Y : Matrix I J ℝ) :
    ip (act P Q G) Y ^ 2 ≤ energy G P Q * energy Y P Q := by
  have hh := pow_le_pow_left₀ (abs_nonneg _)
    (ip_bound (act (root hp) (root hq) G) (act (root hp) (root hq) Y)) 2
  rw [sq_abs,act_pair,root_gram,root_gram,mul_pow,
    ← energy_as_norm hp hq,← energy_as_norm hp hq] at hh
  rw [act_adjoint,symm_of_psd hp,symm_of_psd hq]
  exact hh

omit [DecidableEq I] [DecidableEq J] in
lemma small_energy {Y : Matrix I J ℝ} (hy : Small Y) (P : Mat I) (Q : Mat J) :
    energy Y P Q ≤ fnorm P * fnorm Q := by
  rw [energy_flip]
  refine ((le_abs_self _).trans (ip_bound P (act Y Y Q))).trans ?_
  exact mul_le_mul_of_nonneg_left
    ((fnorm_small_right hy.transpose _).trans (fnorm_small_left hy _)) (fnorm_nn _)

theorem nuclear_weighted (hp : P.PosSemidef) (hq : Q.PosSemidef)
    (hg : energy G P Q = 1) (z : ℝ) :
    nuclear (z • act P Q G)^2 ≤ z^2 * (fnorm P * fnorm Q) := by
  obtain ⟨Y,hy,he⟩ := ScaleNuclear.polar (z • act P Q G)
  rw [← he,ip_smul,mul_pow]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have hh := weighted_pair hp hq G Y
  rw [hg,one_mul] at hh
  exact hh.trans (small_energy hy _ _)

variable {A B W V : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  [Fintype W] [Fintype V] [DecidableEq W] [DecidableEq V]

lemma witness_symmetry {F : Matrix (A → W) (B → V) ℝ} (hf : BiSymmetric F)
    {X : Mat (A → W)} {Y : Mat (B → V)} (hx : Invariant X) (hy : Invariant Y) :
    BiSymmetric (witness X Y F) := (hf.action hx.inv hy.inv).scale _

end LogRank.ScaleAlgebra
end

-- LogRank.ScaleAlgebra.Iteration
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

open scoped ComplexOrder

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  [Nonempty I] [Nonempty J] {c : ℝ} {X A : Mat I} {Y : Mat J} {R : Mat (I × J)}

lemma pd_norm_pos (ha : A.PosDef) : 0 < fnorm A := fnorm_pos.mpr ha.isUnit.ne_zero

def offset (I : Type) [Fintype I] [DecidableEq I] (c : ℝ) : Mat I :=
  (c / fnorm (1 : Mat I)) • (1 : Mat I)

lemma offset_pd (hc : 0 < c) : (offset I c).PosDef :=
  PosDef.one.smul (div_pos hc (pd_norm_pos PosDef.one))

lemma offset_norm (hc : 0 < c) : fnorm (offset I c) = c := by
  have h : 0 < fnorm (1 : Mat I) := pd_norm_pos PosDef.one
  rw [offset,fnorm_scale,abs_of_pos (by positivity),div_mul_cancel₀ _ h.ne']

def normalized (A : Mat I) : Mat I := (fnorm A)⁻¹ • A

def step (c : ℝ) (A : Mat I) : Mat I := normalized (offset I c + A)

lemma offset_add_pd (hc : 0 < c) (ha : A.PosSemidef) : (offset I c + A).PosDef :=
  (offset_pd hc).add_posSemidef ha

lemma step_pd (hc : 0 < c) (ha : A.PosSemidef) : (step c A).PosDef := by
  have ht := offset_add_pd hc ha
  exact ht.smul (inv_pos.mpr (pd_norm_pos ht))

lemma step_ball (hc : 0 < c) (ha : A.PosSemidef) : step c A ∈ coneBall I :=
  cone_normalize (offset_add_pd hc ha).posSemidef (pd_norm_pos (offset_add_pd hc ha))

lemma step_eq (hc : 0 < c) (ha : A.PosSemidef) :
    offset I c + A = fnorm (offset I c + A) • step c A := by
  rw [step,normalized,smul_smul,mul_inv_cancel₀ (pd_norm_pos (offset_add_pd hc ha)).ne',
    one_smul]

lemma step_pair (hc : 0 < c) (ha : A.PosSemidef) :
    ip (step c A) (offset I c + A) = fnorm (offset I c + A) := by
  rw [step,normalized,ip_smul,fnorm_ip_self,sq,
    inv_mul_cancel_left₀ (pd_norm_pos (offset_add_pd hc ha)).ne']

omit [DecidableEq I] [Nonempty I] in
lemma ip_add_right (X A B : Mat I) : ip X (A + B) = ip X A + ip X B := by
  rw [ip,ip,ip,Matrix.mul_add,trace_add]

lemma response_bound (hc : 0 < c) (ha : A.PosSemidef) (hx : X = step c A)
    (h : ip X A ≤ c) {U : Mat I} (hu : U.PosSemidef) : ip U A ≤ 2 * c * ip U X := by
  have he : fnorm (offset I c + A) ≤ 2*c := by
    have ht := (le_abs_self _).trans (ip_bound X (offset I c))
    rw [offset_norm hc] at ht
    have hh : fnorm X ≤ 1 := hx.symm ▸ (step_ball hc ha).2
    rw [← step_pair hc ha,← hx,ip_add_right,two_mul]
    exact add_le_add (ht.trans (mul_le_of_le_one_left hc.le hh)) h
  calc
    _ ≤ ip U (offset I c + A) := by
      rw [ip_add_right]
      exact le_add_of_nonneg_left (ip_nonneg hu (offset_pd hc).posSemidef)
    _ = fnorm (offset I c + A) * ip U X := by
      rw [← ip_smul_right,hx,← step_eq hc ha]
    _ ≤ _ := mul_le_mul_of_nonneg_right he
      (ip_nonneg hu (by rw [hx]; exact (step_pd hc ha).posSemidef))

theorem fixed_estimate (hc : 0 < c) (hr : R.PosSemidef) (hx : X.PosSemidef)
    (hy : Y.PosSemidef) (he : X = step c (response R Y))
    (hf : Y = step c (response (turn R) X)) (hp : probe R X Y ≤ c)
    {U : Mat I} {V : Mat J} (hu : U.PosSemidef) (hv : V.PosSemidef) :
    probe R U V ≤ 2 * c * fnorm U * fnorm V := by
  have hx' : X.PosDef := he.symm ▸ step_pd hc (response_psd hr hy)
  have hy' : Y.PosDef := hf.symm ▸ step_pd hc (response_psd (turn_psd hr) hx)
  refine compare_probe hr (by positivity) hx' hy' ?_ ?_ hu hv
  · intro A ha
    rw [probe_response]
    exact response_bound hc (response_psd hr hy) he (by rwa [← probe_response]) ha
  intro B hb
  rw [probe_response_right]
  exact response_bound hc (response_psd (turn_psd hr) hx) hf
    (by rwa [← probe_response_right]) hb

end LogRank.ScaleAlgebra
end

-- LogRank.ScaleAlgebra.Continuity
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

variable {I J K L T : Type} [TopologicalSpace T]

lemma continuous_pull (e : K ≃ I) {X : T → Mat I} (h : Continuous X) :
    Continuous fun t => pull e (X t) := h.matrix_submatrix _ _

lemma continuous_kron {X : T → Mat I} {Y : T → Mat J} (hx : Continuous X)
    (hy : Continuous Y) : Continuous fun t => X t ⊗ₖ Y t :=
  continuous_matrix fun i j => (hx.matrix_elem i.1 j.1).mul (hy.matrix_elem i.2 j.2)

lemma continuous_turn {X : T → Mat (I × J)} (hx : Continuous X) :
    Continuous fun t => turn (X t) := hx.matrix_submatrix _ _

lemma continuous_realign {X : T → Matrix (I × K) (J × L) ℝ} (hx : Continuous X) :
    Continuous fun t => realign (X t) :=
  continuous_matrix fun i j => hx.matrix_elem (i.1,j.1) (i.2,j.2)

lemma continuous_ptr [Fintype I] {X : T → Mat (I × J)} (hx : Continuous X) :
    Continuous fun t => ptr (X t) := continuous_matrix fun i j =>
  continuous_finsetSum _ fun k _ => hx.matrix_elem (k,i) (k,j)

lemma continuous_response [Fintype J] {R : T → Mat (I × J)} {Y : T → Mat J}
    (hr : Continuous R) (hy : Continuous Y) : Continuous fun t => response (R t) (Y t) :=
  continuous_matrix fun i j => continuous_finsetSum _ fun k _ =>
    continuous_finsetSum _ fun l _ => (hr.matrix_elem (i,k) (j,l)).mul (hy.matrix_elem k l)

variable [Fintype I] [Fintype J]

lemma continuous_act {P : T → Matrix K I ℝ} {Q : T → Matrix L J ℝ}
    {F : T → Matrix I J ℝ} (hp : Continuous P) (hq : Continuous Q) (hf : Continuous F) :
    Continuous fun t => act (P t) (Q t) (F t) :=
  (hp.matrix_mul hf).matrix_mul hq.matrix_transpose

lemma continuous_ip {X Y : T → Matrix I J ℝ} (hx : Continuous X) (hy : Continuous Y) :
    Continuous fun t => ip (X t) (Y t) := (hx.matrix_transpose.matrix_mul hy).matrix_trace

omit [Fintype I] [Fintype J] in
lemma continuous_density [Fintype K] [Fintype L] {G : T → Matrix (I × K) (J × L) ℝ}
    {P : T → Mat K} {Q : T → Mat L} (hg : Continuous G) (hp : Continuous P)
    (hq : Continuous Q) : Continuous fun t => density (G t) (P t) (Q t) :=
  continuous_act (continuous_realign hg) (continuous_realign hg) (continuous_kron hp hq)

variable [DecidableEq I] {P : T → Mat I}

lemma continuous_pd_inv (hp : Continuous P) (h : ∀ t, (P t).PosDef) :
    Continuous fun t => (P t)⁻¹ := by
  simp only [Matrix.inv_def,Ring.inverse_eq_inv]
  exact (hp.matrix_det.inv₀ fun t => (h t).det_pos.ne').smul hp.matrix_adjugate

lemma continuous_step [Nonempty I] {c : ℝ} (hc : 0 < c) (hp : Continuous P)
    (h : ∀ t, (P t).PosSemidef) : Continuous fun t => step c (P t) := by
  have hu : Continuous fun t => offset I c + P t := continuous_const.add hp
  exact ((fnorm_continuous.comp hu).inv₀
    (fun t => (pd_norm_pos (offset_add_pd hc (h t))).ne')).smul hu

variable [DecidableEq J] {Q : T → Mat J}

lemma continuous_witness (hp : Continuous P) (hq : Continuous Q)
    (h : ∀ t, (P t).PosDef) (k : ∀ t, (Q t).PosDef) {F : Matrix I J ℝ} (hf : F ≠ 0) :
    Continuous fun t => witness (P t) (Q t) F := by
  have hg : Continuous fun t => act (P t)⁻¹ (Q t)⁻¹ F :=
    continuous_act (continuous_pd_inv hp h) (continuous_pd_inv hq k) continuous_const
  have hs : Continuous fun t => scale (P t) (Q t) F :=
    (continuous_ip continuous_const hg).sqrt
  exact (hs.inv₀ fun t => (scale_pos (h t) (k t) hf).ne').smul hg

end LogRank.ScaleAlgebra
end

-- LogRank.ScaleAlgebra.ContinuousWeights
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

variable {A B W V I T : Type} [TopologicalSpace T] [DecidableEq A]
  {D : T → Family A W} {n : ℕ}

lemma continuous_blockEntry (hd : ∀ C, Continuous fun t => D t C)
    (E C : Finset A) (x y : Words W E) :
    Continuous fun t => blockEntry (D t) E C x y := by
  by_cases h : C ⊆ E
  · simp only [blockEntry_of_subset _ h]
    exact (hd C).matrix_elem _ _
  simp only [blockEntry,dite_eq_right h]
  exact continuous_const

lemma continuous_blockTensor (hd : ∀ C, Continuous fun t => D t C) (E : Finset A)
    (p : Blocks A) : Continuous fun t => blockTensor (D t) E p :=
  continuous_matrix fun x y => continuous_finsetProd _ fun C _ =>
    continuous_blockEntry hd E C x y

variable [Fintype A]

lemma continuous_assemble (n : ℕ) (hd : ∀ C, Continuous fun t => D t C)
    (E : Finset A) : Continuous fun t => assemble n (D t) E :=
  continuous_finsetSum _ fun p _ => (continuous_const (y := coeff n p ^ 2)).smul (continuous_blockTensor hd E p)

lemma continuous_whole (n : ℕ) (hd : ∀ C, Continuous fun t => D t C) :
    Continuous fun t => whole n (D t) := continuous_pull _ (continuous_assemble n hd _)

variable [Fintype W]

lemma continuous_marginal (E : Finset A) {Z : T → Mat (A → W)} (hz : Continuous Z) :
    Continuous fun t => marginal E (Z t) :=
  continuous_ptr (continuous_turn (continuous_pull _ hz))

lemma continuous_form [Fintype B] [DecidableEq B] [Fintype V]
    {E : T → Family B V} {G : T → Matrix (A → W) (B → V) ℝ}
    (n : ℕ) (hd : ∀ C, Continuous fun t => D t C) (he : ∀ C, Continuous fun t => E t C)
    (hg : Continuous G) (S : Finset A) (U : Finset B) :
    Continuous fun t => form n (D t) (E t) (G t) S U :=
  continuous_density (hg.matrix_submatrix _ _) (continuous_assemble n hd _)
    (continuous_assemble n he _)

variable [DecidableEq W]

lemma continuous_seed (S : Finset A) {X : T → Mat (Words W S)} (hx : Continuous X) :
    Continuous fun t => seed S (X t) := by
  have hs : Continuous fun t => projectTest (X t) := continuous_act continuous_const
    continuous_const hx
  exact continuous_pull _ (continuous_kron (hs.matrix_mul hs) continuous_const)

omit [Fintype W] [DecidableEq W] in
lemma continuous_orbit (n : ℕ) {Z : T → Mat (A → W)} (hz : Continuous Z) :
    Continuous fun t => orbit n (Z t) :=
  (continuous_const (y := (2:ℝ)^n / (Fintype.card (Equiv.Perm A):ℝ))).smul
    (continuous_finsetSum univ fun σ _ => continuous_pull (permWord W σ) hz)

variable [Fintype I] {C : I → Finset A} {X : T → Tests C W}

lemma continuous_trial (n : ℕ) (hx : ∀ i, Continuous fun t => X t i) :
    Continuous fun t => trial n C (X t) :=
  (continuous_const (y := portion n)).smul ((continuous_const (y := flat (A → W))).add
    (continuous_finsetSum univ fun i _ =>
    continuous_orbit n (continuous_seed (C i) (hx i))))

theorem continuous_trialFamily [Nonempty (A → W)] (hi : Fintype.card I ≤ 2^n)
    (hx : ∀ i, Continuous fun t => X t i) (hv : ∀ t, Valid C (X t)) (E : Finset A) :
    Continuous fun t => trialFamily n (hv t) E :=
  continuous_root (continuous_marginal E (continuous_trial n hx))
    (fun t => (marginal_pd E (trial_pd n (hv t))).posSemidef)
    (fun t => by rw [marginal_trace]; exact trial_trace hi (hv t))

end LogRank.ScaleAlgebra
end

-- LogRank.ScaleAlgebra.Simultaneous
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

open scoped Matrix.Norms.Frobenius

variable {I : Type} {U V : I → Type} [∀ i, Fintype (U i)] [∀ i, Fintype (V i)]

def testSpace (U : I → Type) [∀ i, Fintype (U i)] : Set ((i : I) → Mat (U i)) :=
  {X | ∀ i, X i ∈ coneBall _}

lemma testSpace_nonempty (U : I → Type) [∀ i, Fintype (U i)] : (testSpace U).Nonempty := by
  choose X hX using (fun i => (coneBall_nonempty (I := U i)))
  exact ⟨X,hX⟩

lemma testSpace_compact (U : I → Type) [∀ i, Fintype (U i)] :
    IsCompact (testSpace U) :=
  isCompact_pi_infinite (s := fun i => coneBall (U i)) fun _ => coneBall_compact

lemma testSpace_convex (U : I → Type) [∀ i, Fintype (U i)] :
    Convex ℝ (testSpace U) := fun _ hx _ hy _ _ ha hb he i =>
  coneBall_convex (hx i) (hy i) ha hb he

abbrev Domain (U V : I → Type) [∀ i, Fintype (U i)] [∀ i, Fintype (V i)] :=
  ↥(testSpace U ×ˢ testSpace V)

lemma continuous_first (i : I) : Continuous fun p : Domain U V => p.val.1 i :=
  (continuous_apply i).comp continuous_subtype_val.fst

lemma continuous_second (i : I) : Continuous fun p : Domain U V => p.val.2 i :=
  (continuous_apply i).comp continuous_subtype_val.snd

variable [Fintype I] [∀ i, DecidableEq (U i)] [∀ i, DecidableEq (V i)]
  [∀ i, Nonempty (U i)] [∀ i, Nonempty (V i)]

theorem simultaneous_response (c : I → ℝ) (hc : ∀ i, 0 < c i)
    (R : Domain U V → (i : I) → Mat (U i × V i))
    (hr : ∀ p i, (R p i).PosSemidef)
    (hR : ∀ i, Continuous fun p => R p i)
    (hm : ∀ p i, probe (R p i) (p.val.1 i) (p.val.2 i) ≤ c i) :
    ∃ p, ∀ (i : I) (X : Mat (U i)), X.PosSemidef → ∀ Y : Mat (V i), Y.PosSemidef →
      probe (R p i) X Y ≤ 2 * c i * fnorm X * fnorm Y := by
  let f (p : Domain U V) : Domain U V :=
    ⟨(fun i => step (c i) (response (R p i) (p.val.2 i)),
      fun i => step (c i) (response (turn (R p i)) (p.val.1 i))),
      fun i => step_ball (hc i) (response_psd (hr p i) (p.property.2 i).1),
      fun i => step_ball (hc i) (response_psd (turn_psd (hr p i)) (p.property.1 i).1)⟩
  have hf : Continuous f := by
    apply Continuous.subtype_mk
    apply Continuous.prodMk
    · exact continuous_pi fun i => continuous_step (hc i)
        (continuous_response (hR i) (continuous_second i))
        (fun p => response_psd (hr p i) (p.property.2 i).1)
    exact continuous_pi fun i => continuous_step (hc i)
      (continuous_response (continuous_turn (hR i)) (continuous_first i))
      (fun p => response_psd (turn_psd (hr p i)) (p.property.1 i).1)
  obtain ⟨p,hp⟩ := Brouwer.fixed_point
    ((testSpace_compact U).prod (testSpace_compact V))
    ((testSpace_convex U).prod (testSpace_convex V))
    ((testSpace_nonempty U).prod (testSpace_nonempty V)) f hf
  refine ⟨p,fun i _ hx _ hy => fixed_estimate (hc i) (hr p i)
    (p.property.1 i).1 (p.property.2 i).1 ?_ ?_ (hm p i) hx hy⟩
  · exact congrArg (fun p : Domain U V => p.val.1 i) hp.symm
  exact congrArg (fun p : Domain U V => p.val.2 i) hp.symm

end LogRank.ScaleAlgebra
end
