import Mathlib

private lemma isp_smul_pow {M N : Type*} [Monoid M] [Monoid N] [MulAction M N]
    [SMulCommClass M N N] [IsScalarTower M N N] (r : M) (x : N) (n : ℕ) :
    (r • x) ^ n = r ^ n • x ^ n := smul_pow r x n


section ISP_Blocks

open Polynomial Module
open scoped InnerProductSpace

noncomputable section

namespace IspMinimal

section Block

variable {K : Type} [NormedAddCommGroup K] [NormedSpace ℂ K]

def IsBlock (t : K →L[ℂ] K) (d : ℕ) : Prop :=
  ∃ x0 : K, (∀ ξ : K, ∃ f : ℂ[X], aeval t f x0 = ξ) ∧
    ∀ f : ℂ[X], aeval t f x0 = 0 ↔ X ^ d ∣ f

def Alg2 (t : K →L[ℂ] K) : Set (K →L[ℂ] K) :=
  {A | ∃ f : ℂ[X], A = aeval t (X ^ 2 * f)}

def I1 (t : K →L[ℂ] K) : Set (K →L[ℂ] K) := {A | A ∈ Alg2 t ∧ ‖A‖ ≤ 1}

def l1 (p : ℂ[X]) : ℝ := ∑ j ∈ p.support, ‖p.coeff j‖

def ell (p : ℂ[X]) : ℝ := ∑ j ∈ p.support, (j : ℝ) * ‖p.coeff j‖

def CoeffBound (t : K →L[ℂ] K) (L : ℝ) : Prop :=
  1 ≤ L ∧ ∀ A ∈ I1 t, ∃ p : ℂ[X], A = aeval t (X ^ 2 * p) ∧ l1 p + ell p ≤ L

theorem mem_I1 {t A : K →L[ℂ] K} : A ∈ I1 t ↔ A ∈ Alg2 t ∧ ‖A‖ ≤ 1 := Iff.rfl

theorem l1_nonneg (p : ℂ[X]) : 0 ≤ l1 p :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem ell_nonneg (p : ℂ[X]) : 0 ≤ ell p :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)

end Block

private def wt (w : ℕ → ℝ) (p : ℂ[X]) : ℝ := ∑ j ∈ p.support, w j * ‖p.coeff j‖

private theorem wt_eq_of_subset (w : ℕ → ℝ) (p : ℂ[X]) {s : Finset ℕ} (hs : p.support ⊆ s) :
    wt w p = ∑ j ∈ s, w j * ‖p.coeff j‖ := by
  refine Finset.sum_subset hs fun j _ hj => ?_
  rw [Polynomial.notMem_support_iff.1 hj, norm_zero, mul_zero]

private theorem wt_add_le {w : ℕ → ℝ} (hw : ∀ j, 0 ≤ w j) (p q : ℂ[X]) :
    wt w (p + q) ≤ wt w p + wt w q := by
  rw [wt_eq_of_subset w (p + q) (s := p.support ∪ q.support) Polynomial.support_add,
    wt_eq_of_subset w p (s := p.support ∪ q.support) Finset.subset_union_left,
    wt_eq_of_subset w q (s := p.support ∪ q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← mul_add, Polynomial.coeff_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (hw j)

private theorem wt_smul (w : ℕ → ℝ) (a : ℂ) (p : ℂ[X]) : wt w (a • p) = ‖a‖ * wt w p := by
  rw [wt_eq_of_subset w (a • p) (Polynomial.support_smul a p), wt, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.coeff_smul, norm_smul]
  ring

private theorem wt_sum_le {w : ℕ → ℝ} (hw : ∀ j, 0 ≤ w j) {ι : Type} (s : Finset ι)
    (a : ι → ℂ) (y : ι → ℂ[X]) :
    wt w (∑ i ∈ s, a i • y i) ≤ ∑ i ∈ s, ‖a i‖ * wt w (y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [wt]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    refine (wt_add_le hw _ _).trans ?_
    rw [wt_smul]
    linarith

private theorem l1_eq_wt (p : ℂ[X]) : l1 p = wt (fun _ => 1) p := by
  simp [l1, wt]

private theorem ell_eq_wt (p : ℂ[X]) : ell p = wt (fun j => (j : ℝ)) p := rfl

private theorem l1_sum_le {ι : Type} (s : Finset ι) (a : ι → ℂ) (y : ι → ℂ[X]) :
    l1 (∑ i ∈ s, a i • y i) ≤ ∑ i ∈ s, ‖a i‖ * l1 (y i) := by
  simp only [l1_eq_wt]
  exact wt_sum_le (fun _ => zero_le_one) s a y

private theorem ell_sum_le {ι : Type} (s : Finset ι) (a : ι → ℂ) (y : ι → ℂ[X]) :
    ell (∑ i ∈ s, a i • y i) ≤ ∑ i ∈ s, ‖a i‖ * ell (y i) := by
  simp only [ell_eq_wt]
  exact wt_sum_le (fun _ => Nat.cast_nonneg _) s a y

theorem ell_X2_mul_le (p : ℂ[X]) : ell (X ^ 2 * p) ≤ 2 * (l1 p + ell p) := by
  have hsupp : (X ^ 2 * p).support ⊆ p.support.map (addLeftEmbedding 2) := by
    intro j hj
    rw [Polynomial.mem_support_iff, Polynomial.coeff_X_pow_mul'] at hj
    split_ifs at hj with h
    · rw [Finset.mem_map]
      exact ⟨j - 2, Polynomial.mem_support_iff.2 hj, by simp [addLeftEmbedding]; omega⟩
    · exact absurd rfl hj
  rw [ell_eq_wt, wt_eq_of_subset _ _ hsupp, Finset.sum_map, l1, ell, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [addLeftEmbedding_apply, Polynomial.coeff_X_pow_mul', le_add_iff_nonneg_right, zero_le,
    ite_true, add_tsub_cancel_left]
  have := norm_nonneg (p.coeff j)
  push_cast
  nlinarith

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

theorem zero_mem_Alg2 (T : E →L[ℂ] E) : (0 : E →L[ℂ] E) ∈ Alg2 T :=
  ⟨0, by simp⟩

theorem zero_mem_I1 (T : E →L[ℂ] E) : (0 : E →L[ℂ] E) ∈ I1 T :=
  ⟨zero_mem_Alg2 T, by simp⟩

theorem add_mem_Alg2 {T S S' : E →L[ℂ] E} (h : S ∈ Alg2 T) (h' : S' ∈ Alg2 T) :
    S + S' ∈ Alg2 T := by
  obtain ⟨f, rfl⟩ := h
  obtain ⟨g, rfl⟩ := h'
  exact ⟨f + g, by rw [mul_add, map_add]⟩

theorem smul_mem_Alg2 {T S : E →L[ℂ] E} (a : ℂ) (h : S ∈ Alg2 T) : a • S ∈ Alg2 T := by
  obtain ⟨f, rfl⟩ := h
  exact ⟨a • f, by rw [mul_smul_comm, map_smul]⟩

theorem aeval_mul_mem_Alg2 {T S : E →L[ℂ] E} (p : ℂ[X]) (h : S ∈ Alg2 T) :
    aeval T p * S ∈ Alg2 T := by
  obtain ⟨f, rfl⟩ := h
  exact ⟨p * f, by rw [← map_mul, mul_left_comm]⟩

theorem mul_mem_Alg2 {T S S' : E →L[ℂ] E} (h : S ∈ Alg2 T) (h' : S' ∈ Alg2 T) :
    S * S' ∈ Alg2 T := by
  obtain ⟨f, rfl⟩ := h
  exact aeval_mul_mem_Alg2 _ h'

theorem sum_mem_Alg2 {T : E →L[ℂ] E} {ι : Type} (s : Finset ι) (S : ι → E →L[ℂ] E)
    (h : ∀ i ∈ s, S i ∈ Alg2 T) : ∑ i ∈ s, S i ∈ Alg2 T := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero_mem_Alg2 T
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact add_mem_Alg2 (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem pow_mem_Alg2 (T : E →L[ℂ] E) (k : ℕ) : T ^ (k + 2) ∈ Alg2 T :=
  ⟨X ^ k, by rw [← pow_add, add_comm, map_pow, aeval_X]⟩

private theorem aeval_eq_sum_supp (A : E →L[ℂ] E) (p : ℂ[X]) :
    aeval A p = ∑ j ∈ p.support, p.coeff j • A ^ j := by
  rw [aeval_def, eval₂_eq_sum, Polynomial.sum_def]
  exact Finset.sum_congr rfl fun j _ => (Algebra.smul_def _ _).symm

theorem norm_pow_le_one (A : E →L[ℂ] E) (hA : ‖A‖ ≤ 1) (j : ℕ) : ‖A ^ j‖ ≤ 1 := by
  induction j with
  | zero => rw [pow_zero]; exact ContinuousLinearMap.norm_id_le
  | succ j ih =>
    rw [pow_succ]
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hA).trans ih)

theorem norm_aeval_le (A : E →L[ℂ] E) (hA : ‖A‖ ≤ 1) (p : ℂ[X]) : ‖aeval A p‖ ≤ l1 p := by
  rw [aeval_eq_sum_supp, l1]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_pow_le_one A hA j)

theorem norm_pow_intertwine (A : E →L[ℂ] E) (B : F →L[ℂ] F) (W : F →L[ℂ] E)
    (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) (j : ℕ) :
    ‖(A ^ j) ∘L W - W ∘L (B ^ j)‖ ≤ j * ‖A ∘L W - W ∘L B‖ := by
  induction j with
  | zero =>
    have : (A ^ 0) ∘L W - W ∘L (B ^ 0) = 0 := by
      ext v
      simp
    rw [this]
    simp
  | succ j ih =>
    have e : (A ^ (j + 1)) ∘L W - W ∘L (B ^ (j + 1)) =
        A ∘L ((A ^ j) ∘L W - W ∘L (B ^ j)) + (A ∘L W - W ∘L B) ∘L (B ^ j) := by
      ext v
      simp [pow_succ']
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have h1 := ContinuousLinearMap.opNorm_comp_le A ((A ^ j) ∘L W - W ∘L (B ^ j))
    have h2 := ContinuousLinearMap.opNorm_comp_le (A ∘L W - W ∘L B) (B ^ j)
    have h3 := mul_le_of_le_one_left (norm_nonneg ((A ^ j) ∘L W - W ∘L (B ^ j))) hA
    have h4 := mul_le_of_le_one_right (norm_nonneg (A ∘L W - W ∘L B)) (norm_pow_le_one B hB j)
    push_cast
    linarith

theorem norm_aeval_intertwine (A : E →L[ℂ] E) (B : F →L[ℂ] F) (W : F →L[ℂ] E)
    (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) (p : ℂ[X]) :
    ‖aeval A p ∘L W - W ∘L aeval B p‖ ≤ ell p * ‖A ∘L W - W ∘L B‖ := by
  have e : aeval A p ∘L W - W ∘L aeval B p =
      ∑ j ∈ p.support, p.coeff j • ((A ^ j) ∘L W - W ∘L (B ^ j)) := by
    rw [aeval_eq_sum_supp, aeval_eq_sum_supp]
    ext v
    simp [smul_sub, Finset.sum_sub_distrib]
  rw [e, ell, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_smul]
  have := mul_le_mul_of_nonneg_left (norm_pow_intertwine A B W hA hB j) (norm_nonneg (p.coeff j))
  linarith

theorem norm_aeval_sub_le (A B : E →L[ℂ] E) (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) (p : ℂ[X]) :
    ‖aeval A p - aeval B p‖ ≤ ell p * ‖A - B‖ := by
  simpa using norm_aeval_intertwine A B (ContinuousLinearMap.id ℂ E) hA hB p

theorem norm_aeval_le_of_coeff {p : ℂ[X]} {L : ℝ} (hp : l1 p + ell p ≤ L) (A : E →L[ℂ] E)
    (hA : ‖A‖ ≤ 1) : ‖aeval A p‖ ≤ L :=
  (norm_aeval_le A hA p).trans (by linarith [ell_nonneg p])

theorem norm_aeval_sub_le_of_coeff {p : ℂ[X]} {L : ℝ} (hp : l1 p + ell p ≤ L) (A B : E →L[ℂ] E)
    (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) : ‖aeval A p - aeval B p‖ ≤ L * ‖A - B‖ :=
  (norm_aeval_sub_le A B hA hB p).trans
    (mul_le_mul_of_nonneg_right (by linarith [l1_nonneg p]) (norm_nonneg _))

theorem norm_aeval_X2_sub_le_of_coeff {p : ℂ[X]} {L : ℝ} (hp : l1 p + ell p ≤ L)
    (A B : E →L[ℂ] E) (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) :
    ‖aeval A (X ^ 2 * p) - aeval B (X ^ 2 * p)‖ ≤ 2 * L * ‖A - B‖ :=
  (norm_aeval_sub_le A B hA hB _).trans
    (mul_le_mul_of_nonneg_right ((ell_X2_mul_le p).trans (by linarith)) (norm_nonneg _))

private theorem exists_bound_submodule [FiniteDimensional ℂ F] (W : Submodule ℂ F)
    (g : W →ₗ[ℂ] ℂ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ S : W, ‖g S‖ ≤ C * ‖(S : F)‖ :=
  ⟨‖LinearMap.toContinuousLinearMap g‖, ContinuousLinearMap.opNorm_nonneg _,
    fun S => (LinearMap.toContinuousLinearMap g).le_opNorm S⟩

private theorem exists_coeffBound' [FiniteDimensional ℂ E] (T : E →L[ℂ] E) :
    ∃ L : ℝ, 0 < L ∧ ∀ S ∈ Alg2 T, ∃ y : ℂ[X], S = aeval T (X ^ 2 * y) ∧
      l1 y ≤ L * ‖S‖ ∧ ell y ≤ L * ‖S‖ := by
  let φ : ℂ[X] →ₗ[ℂ] (E →L[ℂ] E) :=
    (aeval T).toLinearMap ∘ₗ LinearMap.mulLeft ℂ (X ^ 2 : ℂ[X])
  have hφ : ∀ y, φ y = aeval T (X ^ 2 * y) := fun _ => rfl
  let W := LinearMap.range φ
  let b := Module.finBasis ℂ W
  have hy : ∀ i, ∃ y, φ y = (b i : E →L[ℂ] E) := fun i => (b i).2
  choose y hy using hy
  have hC : ∀ i, ∃ C : ℝ, 0 ≤ C ∧ ∀ S : W, ‖b.repr S i‖ ≤ C * ‖(S : E →L[ℂ] E)‖ := fun i =>
    exists_bound_submodule W (b.coord i)
  choose C hC0 hC using hC
  let N : Fin (finrank ℂ W) → ℝ := fun i => l1 (y i) + ell (y i)
  have hN0 : ∀ i, 0 ≤ N i := fun i => add_nonneg (l1_nonneg _) (ell_nonneg _)
  have hsum : 0 ≤ ∑ i, C i * N i := Finset.sum_nonneg fun i _ => mul_nonneg (hC0 i) (hN0 i)
  refine ⟨1 + ∑ i, C i * N i, by linarith, ?_⟩
  rintro S ⟨f, hf⟩
  have hS : S ∈ W := ⟨f, hf.symm⟩
  let a : Fin (finrank ℂ W) → ℂ := fun i => b.repr ⟨S, hS⟩ i
  have key : ∀ g : Fin (finrank ℂ W) → ℝ, (∀ i, 0 ≤ g i) → (∀ i, g i ≤ N i) →
      ∑ i, ‖a i‖ * g i ≤ (1 + ∑ i, C i * N i) * ‖S‖ := by
    intro g hg0 hg
    have h1 : ∑ i, ‖a i‖ * g i ≤ (∑ i, C i * N i) * ‖S‖ := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      have h2 : ‖a i‖ ≤ C i * ‖S‖ := hC i ⟨S, hS⟩
      have h3 := mul_le_mul h2 (hg i) (hg0 i) (mul_nonneg (hC0 i) (norm_nonneg _))
      linarith
    have := norm_nonneg S
    linarith
  refine ⟨∑ i, a i • y i, ?_, ?_, ?_⟩
  · rw [← hφ, map_sum]
    simp only [map_smul, hy]
    have := congrArg W.subtype (b.sum_repr ⟨S, hS⟩)
    rw [map_sum] at this
    simp only [map_smul] at this
    exact this.symm
  · refine (l1_sum_le _ _ _).trans (key _ (fun i => l1_nonneg _) fun i => ?_)
    have := ell_nonneg (y i)
    simp only [N]
    linarith
  · refine (ell_sum_le _ _ _).trans (key _ (fun i => ell_nonneg _) fun i => ?_)
    have := l1_nonneg (y i)
    simp only [N]
    linarith

theorem exists_coeffBound [FiniteDimensional ℂ E] (t : E →L[ℂ] E) : ∃ L : ℝ, CoeffBound t L := by
  obtain ⟨L, hL, h⟩ := exists_coeffBound' t
  refine ⟨1 + 2 * L, by linarith, fun A hA => ?_⟩
  obtain ⟨y, hy, h1, h2⟩ := h A hA.1
  refine ⟨y, hy, ?_⟩
  have := mul_le_of_le_one_right hL.le hA.2
  linarith

def Lconst [FiniteDimensional ℂ E] (t : E →L[ℂ] E) : ℝ := Classical.choose (exists_coeffBound t)

theorem Lconst_spec [FiniteDimensional ℂ E] (t : E →L[ℂ] E) : CoeffBound t (Lconst t) :=
  Classical.choose_spec (exists_coeffBound t)

theorem one_le_Lconst [FiniteDimensional ℂ E] (t : E →L[ℂ] E) : 1 ≤ Lconst t := (Lconst_spec t).1

end

section OneBlock

variable {K : Type} [NormedAddCommGroup K] [NormedSpace ℂ K]

private theorem block_aeval_mul (T : K →L[ℂ] K) (f g : ℂ[X]) (x : K) :
    aeval T (f * g) x = aeval T f (aeval T g x) := by
  rw [map_mul]; rfl

private theorem block_pow_mul (T : K →L[ℂ] K) (k : ℕ) (g : ℂ[X]) (x : K) :
    aeval T (X ^ k * g) x = (T ^ k) (aeval T g x) := by
  rw [block_aeval_mul, map_pow, aeval_X]

private theorem block_aeval_eq_sum {T : K →L[ℂ] K} {q : ℕ} (hT : T ^ q = 0) (f : ℂ[X]) (x : K) :
    aeval T f x = ∑ a : Fin q, f.coeff a • (T ^ (a : ℕ)) x := by
  have h1 : aeval T f = ∑ a ∈ Finset.range (f.natDegree + 1 + q), f.coeff a • T ^ a :=
    aeval_eq_sum_range' (by omega) T
  have h2 : ∑ a ∈ Finset.range q, f.coeff a • T ^ a
      = ∑ a ∈ Finset.range (f.natDegree + 1 + q), f.coeff a • T ^ a := by
    apply Finset.sum_subset
    · intro a ha
      simp only [Finset.mem_range] at ha ⊢
      omega
    · intro a _ ha
      simp only [Finset.mem_range, not_lt] at ha
      rw [pow_eq_zero_of_le ha hT, smul_zero]
  rw [h1, ← h2, Finset.sum_range (fun a => f.coeff a • T ^ a), sum_apply]
  rfl

theorem IsBlock.pow_eq_zero {T : K →L[ℂ] K} {q : ℕ} (h : IsBlock T q) : T ^ q = 0 := by
  obtain ⟨x0, hc, ha⟩ := h
  ext ξ
  obtain ⟨f, rfl⟩ := hc ξ
  rw [← block_pow_mul, (ha _).2 (dvd_mul_right _ _)]
  rfl

theorem span_pow_of_cyclic {T : K →L[ℂ] K} {q : ℕ} {x0 : K} (hT : T ^ q = 0)
    (hcyc : ∀ ξ : K, ∃ f : ℂ[X], aeval T f x0 = ξ) :
    Submodule.span ℂ (Set.range fun a : Fin q => (T ^ (a : ℕ)) x0) = ⊤ := by
  rw [eq_top_iff]
  intro ξ _
  obtain ⟨f, rfl⟩ := hcyc ξ
  rw [block_aeval_eq_sum hT]
  exact Submodule.sum_mem _ fun a _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

theorem IsBlock.finrank_eq {T : K →L[ℂ] K} {q : ℕ} (h : IsBlock T q) : finrank ℂ K = q := by
  have hT := h.pow_eq_zero
  obtain ⟨x0, hc, ha⟩ := h
  have hspan := span_pow_of_cyclic hT hc
  have hli : LinearIndependent ℂ (fun a : Fin q => (T ^ (a : ℕ)) x0) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hcoef : ∀ a : Fin q,
        (∑ b : Fin q, monomial (b : ℕ) (g b) : ℂ[X]).coeff a = g a := by
      intro a
      rw [finsetSum_coeff, Finset.sum_eq_single a]
      · simp
      · intro b _ hb
        rw [coeff_monomial, Finsupp.single_apply, if_neg]
        exact fun h => hb (Fin.ext h)
      · simp
    have h0 : aeval T (∑ b : Fin q, monomial (b : ℕ) (g b) : ℂ[X]) x0 = 0 := by
      rw [block_aeval_eq_sum hT]
      simp only [hcoef]
      exact hg
    have hd := X_pow_dvd_iff.1 ((ha _).1 h0)
    intro a
    rw [← hcoef a]
    exact hd a a.2
  have := finrank_eq_card_basis (Basis.mk hli hspan.ge)
  simpa using this

theorem isBlock_of_cyclic [FiniteDimensional ℂ K] {T : K →L[ℂ] K} {q : ℕ} {x0 : K}
    (hfin : finrank ℂ K = q) (hT : T ^ q = 0)
    (hcyc : ∀ ξ : K, ∃ f : ℂ[X], aeval T f x0 = ξ) : IsBlock T q := by
  have hspan := span_pow_of_cyclic hT hcyc
  have hli : LinearIndependent ℂ (fun a : Fin q => (T ^ (a : ℕ)) x0) :=
    linearIndependent_of_top_le_span_of_card_eq_finrank hspan.ge (by simp [hfin])
  refine ⟨x0, hcyc, fun f => ⟨fun hf => ?_, ?_⟩⟩
  · rw [block_aeval_eq_sum hT] at hf
    have := Fintype.linearIndependent_iff.1 hli (fun a => f.coeff a) hf
    exact X_pow_dvd_iff.2 fun a ha => this ⟨a, ha⟩
  · rintro ⟨g, rfl⟩
    rw [block_pow_mul, hT]
    rfl

theorem IsBlock.reach {T : K →L[ℂ] K} {Q : ℕ} (h : IsBlock T Q) (k : ℕ) (hk : 2 * k + 1 ≤ Q)
    (ξ v : K) (hξ : ∀ w : K, (T ^ k) w ≠ ξ) (hv : (T ^ k) v = 0) :
    ∃ S ∈ Alg2 T, S ξ = v := by
  obtain ⟨x0, hc, ha⟩ := h
  obtain ⟨f, rfl⟩ := hc ξ
  obtain ⟨p, rfl⟩ := hc v
  have hf : f ≠ 0 := by
    rintro rfl
    exact hξ 0 (by simp)
  obtain ⟨l, g, hg, rfl⟩ := WfDvdMonoid.max_power_factor hf (irreducible_X (R := ℂ))
  have hl : l < k := by
    by_contra hlk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hlk)
    apply hξ (aeval T (X ^ m * g) x0)
    rw [← block_pow_mul, pow_add, mul_assoc]
  rw [← block_pow_mul, ha] at hv
  obtain ⟨m, rfl⟩ : ∃ m, Q = k + (l + 2 + m) := ⟨Q - k - (l + 2), by omega⟩
  rw [pow_add, mul_dvd_mul_iff_left (pow_ne_zero k X_ne_zero)] at hv
  obtain ⟨p', rfl⟩ := hv
  have hcop : IsCoprime ((X : ℂ[X]) ^ (k + (l + 2 + m))) g :=
    ((irreducible_X (R := ℂ)).coprime_iff_not_dvd.2 hg).pow_left
  obtain ⟨a, b, hab⟩ := hcop
  refine ⟨aeval T (X ^ 2 * (X ^ m * p' * b)), ⟨_, rfl⟩, ?_⟩
  rw [← block_aeval_mul, ← sub_eq_zero, ← sub_apply, ← map_sub, ha]
  refine ⟨-(a * (X ^ (l + 2 + m) * p')), ?_⟩
  linear_combination (X ^ (l + 2 + m) * p') * hab

end OneBlock

end IspMinimal

end
end ISP_Blocks
section ISP_Lemma1

open Polynomial

noncomputable section

namespace IspMinimal

private theorem descPochhammer_smeval_eq_prod (a : ℂ) (n : ℕ) :
    (descPochhammer ℤ n).smeval a = ∏ j ∈ Finset.range n, (a - j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [descPochhammer_succ_right, Polynomial.smeval_mul, ih, Polynomial.smeval_sub,
      Polynomial.smeval_X, Polynomial.smeval_natCast, Finset.prod_range_succ]
    simp

private theorem prod_add_le_factorial (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (n : ℕ) (hn : 1 ≤ n) :
    ∏ j ∈ Finset.range n, (ε + j) ≤ n.factorial * ε := by
  induction n, hn using Nat.le_induction with
  | base => simp [Nat.factorial]
  | succ m hm ih =>
    rw [Finset.prod_range_succ, Nat.factorial_succ]
    push_cast
    have hp : 0 ≤ ∏ j ∈ Finset.range m, (ε + (j : ℝ)) :=
      Finset.prod_nonneg fun j _ => by positivity
    calc (∏ j ∈ Finset.range m, (ε + (j : ℝ))) * (ε + m)
        ≤ (m.factorial * ε) * (m + 1) := mul_le_mul ih (by linarith) (by positivity) (by positivity)
      _ = (m + 1) * m.factorial * ε := by ring

private theorem norm_choose_le (ν : ℕ) (hν : 1 ≤ ν) (n : ℕ) (hn : 1 ≤ n) :
    ‖Ring.choose (-(ν : ℂ)⁻¹) n‖ ≤ (ν : ℝ)⁻¹ := by
  have hν1 : (1 : ℝ) ≤ ν := by exact_mod_cast hν
  have hε1 : (ν : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hν1
  rw [Ring.choose_eq_smul, descPochhammer_smeval_eq_prod, smul_eq_mul, norm_mul, norm_inv,
    Complex.norm_natCast, norm_prod]
  have hterm : ∀ j ∈ Finset.range n, ‖(-(ν : ℂ)⁻¹ - (j : ℂ))‖ = (ν : ℝ)⁻¹ + j := by
    intro j _
    rw [show (-(ν : ℂ)⁻¹ - (j : ℂ)) = -((((ν : ℝ)⁻¹ + j : ℝ)) : ℂ) by push_cast; ring, norm_neg,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [Finset.prod_congr rfl hterm, inv_mul_le_iff₀ (by positivity)]
  exact prod_add_le_factorial _ (by positivity) hε1 n hn

private theorem binomialSeries_pow (a : ℂ) :
    ∀ m : ℕ, (PowerSeries.binomialSeries ℂ a) ^ m = PowerSeries.binomialSeries ℂ ((m : ℂ) * a)
  | 0 => by simp
  | m + 1 => by
    rw [pow_succ, binomialSeries_pow a m, ← PowerSeries.binomialSeries_add]
    congr 1; push_cast; ring

private theorem binomialSeries_inv_pow (ν : ℕ) (hν : ν ≠ 0) :
    (PowerSeries.binomialSeries ℂ (-(ν : ℂ)⁻¹)) ^ ν * (1 + PowerSeries.X) = 1 := by
  have hνC : (ν : ℂ) ≠ 0 := by exact_mod_cast hν
  rw [binomialSeries_pow, mul_neg, mul_inv_cancel₀ hνC,
    show (1 + PowerSeries.X : PowerSeries ℂ) = PowerSeries.binomialSeries ℂ ((1 : ℕ) : ℂ) by
      rw [PowerSeries.binomialSeries_nat, pow_one],
    ← PowerSeries.binomialSeries_add]
  simp

private theorem X_pow_dvd_sub_of_trunc_eq {n : ℕ} {P Q : ℂ[X]}
    (h : PowerSeries.trunc n (P : PowerSeries ℂ) = PowerSeries.trunc n (Q : PowerSeries ℂ)) :
    (X : ℂ[X]) ^ n ∣ P - Q := by
  rw [X_pow_dvd_iff]
  intro d hd
  have := congrArg (fun p : ℂ[X] => p.coeff d) h
  simp only [PowerSeries.coeff_trunc, hd, ite_true, Polynomial.coeff_coe] at this
  rw [coeff_sub, this, sub_self]

private theorem trunc_pow_mul (ν N : ℕ) (hν : ν ≠ 0) :
    (X : ℂ[X]) ^ N ∣
      (PowerSeries.trunc N (PowerSeries.binomialSeries ℂ (-(ν : ℂ)⁻¹))) ^ ν * (1 + X) - 1 := by
  apply X_pow_dvd_sub_of_trunc_eq
  simp only [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_one,
    Polynomial.coe_X]
  rw [← PowerSeries.trunc_trunc_mul, PowerSeries.trunc_trunc_pow, PowerSeries.trunc_trunc_mul,
    binomialSeries_inv_pow ν hν]

private theorem comp_neg_sq (ν N : ℕ) (G : ℂ[X]) (h : (X : ℂ[X]) ^ N ∣ G ^ ν * (1 + X) - 1) :
    (X : ℂ[X]) ^ (2 * N) ∣ (G.comp (-X ^ 2)) ^ ν * (1 - X ^ 2) - 1 := by
  obtain ⟨Q, hQ⟩ := h
  have hc := congrArg (fun p : ℂ[X] => p.comp (-X ^ 2)) hQ
  simp only [sub_comp, mul_comp, pow_comp, add_comp, one_comp, X_comp] at hc
  rw [← sub_eq_add_neg] at hc
  refine ⟨(-1) ^ N * Q.comp (-X ^ 2), ?_⟩
  rw [hc, neg_pow (X ^ 2 : ℂ[X]) N, pow_mul]
  ring

private def gPoly (ν N' : ℕ) : ℂ[X] :=
  (PowerSeries.trunc (N' + 1) (PowerSeries.binomialSeries ℂ (-(ν : ℂ)⁻¹))).comp (-X ^ 2)

private theorem gPoly_dvd (ν N' : ℕ) (hν : ν ≠ 0) :
    (X : ℂ[X]) ^ (2 * (N' + 1)) ∣ gPoly ν N' ^ ν * (1 - X ^ 2) - 1 :=
  comp_neg_sq ν (N' + 1) _ (trunc_pow_mul ν (N' + 1) hν)

private theorem gPoly_eval (ν N' : ℕ) (z : ℂ) :
    (gPoly ν N').eval z =
      ∑ i ∈ Finset.range (N' + 1), Ring.choose (-(ν : ℂ)⁻¹) i * (-z ^ 2) ^ i := by
  rw [gPoly, eval_comp, eval_neg, eval_pow, eval_X, ← eval₂_id,
    PowerSeries.eval₂_trunc_eq_sum_range]
  simp only [RingHom.id_apply, PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one]

private theorem gPoly_coeff_zero (ν N' : ℕ) : (gPoly ν N').coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero, gPoly_eval, Finset.sum_range_succ']
  simp

private theorem one_le_of_root (N' : ℕ) (c : ℕ → ℂ) (ε B : ℝ) (hB : 1 ≤ B) (hc0 : c 0 = 1)
    (hc : ∀ i, 1 ≤ i → ‖c i‖ ≤ ε) (w : ℂ) (hw : ‖w‖ ≤ B)
    (hroot : ∑ i ∈ Finset.range (N' + 1), c i * w ^ i = 0) : 1 ≤ N' * B ^ N' * ε := by
  rw [Finset.sum_range_succ', hc0, pow_zero, one_mul] at hroot
  have hsum : ∑ i ∈ Finset.range N', c (i + 1) * w ^ (i + 1) = -1 := by
    linear_combination hroot
  have hε : 0 ≤ ε := (norm_nonneg _).trans (hc 1 le_rfl)
  calc (1 : ℝ) = ‖∑ i ∈ Finset.range N', c (i + 1) * w ^ (i + 1)‖ := by rw [hsum]; simp
    _ ≤ ∑ i ∈ Finset.range N', ‖c (i + 1) * w ^ (i + 1)‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range N', ε * B ^ N' := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [norm_mul, norm_pow]
      have hi' : i + 1 ≤ N' := Finset.mem_range.1 hi
      exact mul_le_mul (hc (i + 1) (Nat.le_add_left 1 i))
        ((pow_le_pow_left₀ (norm_nonneg w) hw (i + 1)).trans (pow_le_pow_right₀ hB hi'))
        (pow_nonneg (norm_nonneg w) _) hε
    _ = N' * B ^ N' * ε := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

private theorem gPoly_inv_root_le (ν N' : ℕ) (hν : 1 ≤ ν) (τ : ℝ) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hlarge : (N' : ℝ) * (τ⁻¹ ^ 2) ^ N' < ν) (ρ : ℂ) (hρ : ρ ∈ (gPoly ν N').roots) :
    ‖ρ⁻¹‖ ≤ τ := by
  have hg0 : gPoly ν N' ≠ 0 := fun h => by simpa [h] using gPoly_coeff_zero ν N'
  have hroot : ∑ i ∈ Finset.range (N' + 1), Ring.choose (-(ν : ℂ)⁻¹) i * (-ρ ^ 2) ^ i = 0 := by
    rw [← gPoly_eval]
    exact (mem_roots hg0).1 hρ
  have hρ0 : ρ ≠ 0 := by
    rintro rfl
    rw [Finset.sum_range_succ'] at hroot
    simp at hroot
  by_contra hlt
  rw [not_le, norm_inv] at hlt
  have hρn : 0 < ‖ρ‖ := norm_pos_iff.2 hρ0
  have hρlt : ‖ρ‖ < τ⁻¹ := (lt_inv_comm₀ hτ0 hρn).1 hlt
  have hw : ‖-ρ ^ 2‖ ≤ τ⁻¹ ^ 2 := by
    rw [norm_neg, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hρlt.le 2
  have hB : 1 ≤ τ⁻¹ ^ 2 := one_le_pow₀ ((one_le_inv₀ hτ0).2 hτ1)
  have h1 := one_le_of_root N' (Ring.choose (-(ν : ℂ)⁻¹)) (ν : ℝ)⁻¹ (τ⁻¹ ^ 2) hB
    (Ring.choose_zero_right _) (fun i hi => norm_choose_le ν hν i hi) (-ρ ^ 2) hw hroot
  have hν0 : (0 : ℝ) < ν := by exact_mod_cast hν
  have h2 : (N' : ℝ) * (τ⁻¹ ^ 2) ^ N' * (ν : ℝ)⁻¹ < 1 := by
    rw [← div_eq_mul_inv, div_lt_one hν0]
    exact hlarge
  linarith

private theorem eq_prod_one_sub_inv_roots (p : ℂ[X]) (h0 : p.coeff 0 = 1) :
    p = (p.roots.map fun ρ => 1 - C ρ⁻¹ * X).prod := by
  have hp : p ≠ 0 := fun h => by simp [h] at h0
  have hne : ∀ ρ ∈ p.roots, ρ ≠ 0 := by
    intro ρ hρ hρ0
    rw [mem_roots hp, IsRoot.def, hρ0, ← coeff_zero_eq_eval_zero, h0] at hρ
    exact one_ne_zero hρ
  have h1 := C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := p))
  have h2 : (p.roots.map fun a => X - C a).prod
      = C (p.roots.map fun a => -a).prod * (p.roots.map fun ρ => 1 - C ρ⁻¹ * X).prod := by
    rw [map_multiset_prod C, Multiset.map_map, ← Multiset.prod_map_mul]
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun a ha => ?_)
    simp only [Function.comp_apply]
    calc X - C a = -C a + C (a * a⁻¹) * X := by
          rw [mul_inv_cancel₀ (hne a ha), C_1, one_mul, neg_add_eq_sub]
      _ = C (-a) * (1 - C a⁻¹ * X) := by rw [C_mul, C_neg]; ring
  have h3 : ((p.roots.map fun ρ => 1 - C ρ⁻¹ * X).prod).coeff 0 = 1 := by
    rw [coeff_zero_multiset_prod]
    refine Multiset.prod_eq_one fun x hx => ?_
    obtain ⟨f, hf, rfl⟩ := Multiset.mem_map.1 hx
    obtain ⟨ρ, _, rfl⟩ := Multiset.mem_map.1 hf
    simp
  have h4 : p = C (p.leadingCoeff * (p.roots.map fun a => -a).prod)
      * (p.roots.map fun ρ => 1 - C ρ⁻¹ * X).prod := by
    rw [C_mul, mul_assoc, ← h2]
    exact h1.symm
  have h5 : p.leadingCoeff * (p.roots.map fun a => -a).prod = 1 := by
    have := congrArg (fun f : ℂ[X] => f.coeff 0) h4
    simp only [coeff_C_mul, h3, h0, mul_one] at this
    exact this.symm
  rw [h5, C_1, one_mul] at h4
  exact h4

private def RootsGood (r : ℝ) (p : ℂ[X]) : Prop :=
  ∃ l : List ℂ, (∀ v ∈ l, ‖v‖ ≤ r) ∧ p = (l.map fun v => (1 - C v * X : ℂ[X])).prod

private theorem rootsGood_one (r : ℝ) : RootsGood r 1 := ⟨[], by simp, by simp⟩

private theorem rootsGood_mul {r : ℝ} {p q : ℂ[X]} (hp : RootsGood r p) (hq : RootsGood r q) :
    RootsGood r (p * q) := by
  obtain ⟨l, hl, rfl⟩ := hp
  obtain ⟨m, hm, rfl⟩ := hq
  refine ⟨l ++ m, ?_, by simp⟩
  intro v hv
  rcases List.mem_append.1 hv with h | h
  · exact hl v h
  · exact hm v h

private theorem rootsGood_pow {r : ℝ} {p : ℂ[X]} (hp : RootsGood r p) (m : ℕ) :
    RootsGood r (p ^ m) := by
  induction m with
  | zero => simpa using rootsGood_one r
  | succ m ih => rw [pow_succ]; exact rootsGood_mul ih hp

private theorem rootsGood_multiset {r : ℝ} (s : Multiset ℂ) (hs : ∀ v ∈ s, ‖v‖ ≤ r) :
    RootsGood r (s.map fun v => (1 - C v * X : ℂ[X])).prod :=
  ⟨s.toList, fun v hv => hs v (Multiset.mem_toList.1 hv), by
    rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]⟩

theorem exists_multipliers (q : ℕ) (r : ℝ) (hr : 0 < r) :
    ∃ d : ℕ, 2 * q ≤ d ∧ 1 ≤ d ∧ ∃ u : Fin (d + 1) → ℂ, u 0 = -1 ∧ u (Fin.last d) = 1 ∧
      (∀ t, t ≠ 0 → t ≠ Fin.last d → ‖u t‖ ≤ r) ∧
      (X : ℂ[X]) ^ q ∣ (∏ t, (1 - C (u t) * X)) - 1 := by
  
  obtain ⟨τ, hτ0, hτ1, hτr⟩ : ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧ τ ≤ r :=
    ⟨min r 1, lt_min hr one_pos, min_le_right _ _, min_le_left _ _⟩
  
  obtain ⟨N', hqN⟩ : ∃ N' : ℕ, q ≤ 2 * (N' + 1) := ⟨(q - 1) / 2, by omega⟩
  
  obtain ⟨ν, hν1, hlarge⟩ : ∃ ν : ℕ, 1 ≤ ν ∧ (N' : ℝ) * (τ⁻¹ ^ 2) ^ N' < ν := by
    refine ⟨⌊(N' : ℝ) * (τ⁻¹ ^ 2) ^ N'⌋₊ + 1, Nat.le_add_left 1 _, ?_⟩
    push_cast
    exact Nat.lt_floor_add_one _
  have hν0 : ν ≠ 0 := by omega
  
  have hfac := eq_prod_one_sub_inv_roots (gPoly ν N') (gPoly_coeff_zero ν N')
  have hgood : RootsGood τ (gPoly ν N') := by
    have hmap : ((gPoly ν N').roots.map fun ρ => 1 - C ρ⁻¹ * X)
        = (((gPoly ν N').roots.map (·⁻¹)).map fun v => (1 - C v * X : ℂ[X])) := by
      rw [Multiset.map_map]; rfl
    rw [hfac, hmap]
    refine rootsGood_multiset _ fun v hv => ?_
    obtain ⟨ρ, hρ, rfl⟩ := Multiset.mem_map.1 hv
    exact gPoly_inv_root_le ν N' hν1 τ hτ0 hτ1 hlarge ρ hρ
  
  obtain ⟨l, hl, hlprod⟩ := rootsGood_pow hgood ν
  
  obtain ⟨L, hLlen, hL, hLprod⟩ : ∃ L : List ℂ, 2 * q ≤ L.length + 1 ∧ (∀ v ∈ L, ‖v‖ ≤ r) ∧
      (L.map fun v => (1 - C v * X : ℂ[X])).prod = gPoly ν N' ^ ν := by
    refine ⟨l ++ List.replicate (2 * q - 1) 0, ?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_replicate]; omega
    · intro v hv
      rcases List.mem_append.1 hv with h | h
      · exact (hl v h).trans hτr
      · rw [List.eq_of_mem_replicate h]; simpa using hr.le
    · rw [hlprod]; simp
  
  refine ⟨L.length + 1, by omega, by omega,
    Fin.cons (-1) (Fin.snoc (α := fun _ => ℂ) (fun i : Fin L.length => L[i.1]) 1), ?_, ?_, ?_, ?_⟩
  · simp
  · rw [← Fin.succ_last, Fin.cons_succ, Fin.snoc_last]
  · intro t
    refine Fin.cases ?_ (fun s => ?_) t
    · intro h; exact absurd rfl h
    · refine Fin.lastCases ?_ (fun i => ?_) s
      · intro _ h; exact absurd (Fin.succ_last _) h
      · intro _ _
        rw [Fin.cons_succ, Fin.snoc_castSucc]
        exact hL _ (List.getElem_mem _)
  · rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.snoc_castSucc, Fin.snoc_last]
    rw [Fin.prod_univ_fun_getElem L (fun v => (1 - C v * X : ℂ[X])), hLprod]
    refine (pow_dvd_pow X hqN).trans ?_
    convert gPoly_dvd ν N' hν0 using 1
    rw [C_neg, C_1]
    ring

end IspMinimal

end
end ISP_Lemma1
section ISP_Slots

open Polynomial Module
open scoped InnerProductSpace

noncomputable section

namespace IspMinimal

abbrev Pw (d : ℕ) (K : Type) : Type := PiLp 2 (fun _ : Fin (d + 1) => K)

section Next

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {d : ℕ}

def prj (t : Fin (d + 1)) : Pw d K →L[ℂ] K := PiLp.proj 2 (fun _ : Fin (d + 1) => K) t

def mkPi {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (B : Fin (d + 1) → E →L[ℂ] K) :
    E →L[ℂ] Pw d K :=
  ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin (d + 1) => K)).symm :
      (Fin (d + 1) → K) →L[ℂ] Pw d K) ∘L ContinuousLinearMap.pi B

def sing (t : Fin (d + 1)) : K →L[ℂ] Pw d K :=
  mkPi (fun s => if s = t then ContinuousLinearMap.id ℂ K else 0)

def coord (A : Fin (d + 1) → K →L[ℂ] K) : Pw d K →L[ℂ] Pw d K :=
  mkPi (fun t => A t ∘L prj t)

def lift (d : ℕ) (A : K →L[ℂ] K) : Pw d K →L[ℂ] Pw d K := coord (fun _ => A)

def shift (d : ℕ) (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] :
    Pw d K →L[ℂ] Pw d K :=
  mkPi (fun t => Fin.cases 0 (fun s : Fin d => prj s.castSucc) t)

def isq2 : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)

def sq2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)

def Vminus (d : ℕ) (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] : Pw d K →L[ℂ] K :=
  sq2 • prj 0

def Vplus (d : ℕ) (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] : Pw d K →L[ℂ] K :=
  sq2 • prj (Fin.last d)

def Eminus (d : ℕ) (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] :
    Pw d K →L[ℂ] Pw d K :=
  coord (fun t => if t = 0 then 1 else 0)

def Eplus (d : ℕ) (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] :
    Pw d K →L[ℂ] Pw d K :=
  coord (fun t => if t = Fin.last d then 1 else 0)

def Vmap (d : ℕ) (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] : K →L[ℂ] Pw d K :=
  isq2 • (sing 0 + sing (Fin.last d))

def sepOp (d : ℕ) (Ap Am : K →L[ℂ] K) : Pw d K →L[ℂ] Pw d K :=
  coord (fun t => if t = Fin.last d then Ap else if t = 0 then Am else 0)

@[simp] theorem prj_apply (t : Fin (d + 1)) (ξ : Pw d K) : prj t ξ = ξ t := rfl

@[simp] theorem mkPi_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (B : Fin (d + 1) → E →L[ℂ] K) (x : E) (t : Fin (d + 1)) : mkPi B x t = B t x := rfl

theorem sing_apply (t s : Fin (d + 1)) (v : K) : sing t v s = if s = t then v else 0 := by
  unfold sing
  rw [mkPi_apply]
  split_ifs <;> rfl

@[simp] theorem sing_apply_self (t : Fin (d + 1)) (v : K) : sing t v t = v := by
  simp [sing_apply]

theorem sing_apply_ne {t s : Fin (d + 1)} (h : s ≠ t) (v : K) : sing t v s = 0 := by
  simp [sing_apply, h]

@[simp] theorem coord_apply (A : Fin (d + 1) → K →L[ℂ] K) (ξ : Pw d K) (t : Fin (d + 1)) :
    coord A ξ t = A t (ξ t) := rfl

@[simp] theorem lift_apply (A : K →L[ℂ] K) (ξ : Pw d K) (t : Fin (d + 1)) :
    lift d A ξ t = A (ξ t) := rfl

@[simp] theorem shift_apply_zero (ξ : Pw d K) : shift d K ξ 0 = 0 := rfl

@[simp] theorem shift_apply_succ (ξ : Pw d K) (s : Fin d) :
    shift d K ξ s.succ = ξ s.castSucc := rfl

theorem Vmap_apply (v : K) (t : Fin (d + 1)) :
    Vmap d K v t = isq2 • (sing 0 v t + sing (Fin.last d) v t) := rfl

@[simp] theorem Vminus_apply (ξ : Pw d K) : Vminus d K ξ = sq2 • ξ 0 := rfl

@[simp] theorem Vplus_apply (ξ : Pw d K) : Vplus d K ξ = sq2 • ξ (Fin.last d) := rfl

theorem coord_mul (A B : Fin (d + 1) → K →L[ℂ] K) :
    coord A * coord B = coord (fun t => A t * B t) := rfl

theorem coord_add (A B : Fin (d + 1) → K →L[ℂ] K) :
    coord A + coord B = coord (fun t => A t + B t) := rfl

theorem coord_sub (A B : Fin (d + 1) → K →L[ℂ] K) :
    coord A - coord B = coord (fun t => A t - B t) := rfl

theorem coord_smul (a : ℂ) (A : Fin (d + 1) → K →L[ℂ] K) :
    a • coord A = coord (fun t => a • A t) := rfl

theorem coord_congr {A B : Fin (d + 1) → K →L[ℂ] K} (h : ∀ t, A t = B t) : coord A = coord B := by
  rw [show A = B from funext h]

theorem lift_mul (A B : K →L[ℂ] K) : lift d (A * B) = lift d A * lift d B := rfl

theorem lift_one : lift d (1 : K →L[ℂ] K) = 1 := rfl

theorem lift_zero : lift d (0 : K →L[ℂ] K) = 0 := rfl

theorem lift_sub (A B : K →L[ℂ] K) : lift d (A - B) = lift d A - lift d B := rfl

theorem lift_pow (A : K →L[ℂ] K) (n : ℕ) : lift d A ^ n = lift d (A ^ n) := by
  induction n with
  | zero => simp [lift_one]
  | succ n ih => rw [pow_succ, pow_succ, ih, lift_mul]

theorem aeval_lift (A : K →L[ℂ] K) (p : ℂ[X]) : aeval (lift d A) p = lift d (aeval A p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq]
    rfl
  | monomial n a =>
    rw [aeval_monomial, aeval_monomial, lift_pow, ← Algebra.smul_def, ← Algebra.smul_def]
    rfl

theorem zero_ne_last (hd : 1 ≤ d) : (0 : Fin (d + 1)) ≠ Fin.last d := by
  intro h
  have := congrArg Fin.val h
  simp at this
  omega

omit [InnerProductSpace ℂ K] in
theorem norm_sq_Pw (ξ : Pw d K) : ‖ξ‖ ^ 2 = ∑ t, ‖ξ t‖ ^ 2 :=
  PiLp.norm_sq_eq_of_L2 (fun _ : Fin (d + 1) => K) ξ

theorem le_of_sq_le {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b :=
  (le_abs_self a).trans (abs_le_of_sq_le_sq h hb)

theorem norm_isq2_sq : ‖isq2‖ ^ 2 = 1 / 2 := by
  unfold isq2
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem norm_sq2 : ‖sq2‖ = Real.sqrt 2 := by
  unfold sq2
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]

theorem norm_sq2_sq : ‖sq2‖ ^ 2 = 2 := by
  rw [norm_sq2, Real.sq_sqrt (by norm_num)]

theorem sq2_mul_isq2 : sq2 * isq2 = 1 := by
  unfold sq2 isq2
  rw [← Complex.ofReal_mul, mul_inv_cancel₀ (by positivity)]
  simp

theorem finrank_Pw [FiniteDimensional ℂ K] : finrank ℂ (Pw d K) = finrank ℂ K * (d + 1) := by
  rw [(WithLp.linearEquiv 2 ℂ (Fin (d + 1) → K)).finrank_eq, Module.finrank_pi_fintype]
  simp [mul_comm]

omit [InnerProductSpace ℂ K] in
theorem norm_apply_le (ξ : Pw d K) (t : Fin (d + 1)) : ‖ξ t‖ ≤ ‖ξ‖ :=
  PiLp.norm_apply_le ξ t

theorem norm_coord_le (A : Fin (d + 1) → K →L[ℂ] K) (C : ℝ) (hA : ∀ t, ‖A t‖ ≤ C) :
    ‖coord A‖ ≤ C := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hA 0)
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun ξ => ?_
  refine le_of_sq_le (by positivity) ?_
  rw [mul_pow, norm_sq_Pw, norm_sq_Pw, Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [coord_apply, ← mul_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  exact ((A t).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hA t) (norm_nonneg _))

theorem norm_lift_le (A : K →L[ℂ] K) : ‖lift d A‖ ≤ ‖A‖ :=
  norm_coord_le _ _ fun _ => le_rfl

theorem norm_shift_le : ‖shift d K‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ => ?_
  refine le_of_sq_le (by positivity) ?_
  rw [one_mul, norm_sq_Pw, norm_sq_Pw, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp only [shift_apply_zero, shift_apply_succ, norm_zero]
  have := sq_nonneg ‖ξ (Fin.last d)‖
  linarith

theorem norm_prj_le (t : Fin (d + 1)) : ‖(prj t : Pw d K →L[ℂ] K)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ => by
    rw [one_mul]; exact norm_apply_le ξ t

theorem inner_sing (ζ : Pw d K) (t : Fin (d + 1)) (v : K) :
    ⟪ζ, sing t v⟫_ℂ = ⟪ζ t, v⟫_ℂ := by
  rw [PiLp.inner_apply, Finset.sum_eq_single t]
  · rw [sing_apply_self]
  · intro s _ hs
    rw [sing_apply_ne hs, inner_zero_right]
  · intro h
    exact absurd (Finset.mem_univ t) h

theorem norm_sing (t : Fin (d + 1)) (v : K) : ‖(sing t v : Pw d K)‖ = ‖v‖ := by
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
  rw [norm_sq_Pw, Finset.sum_eq_single t]
  · rw [sing_apply_self]
  · intro s _ hs
    rw [sing_apply_ne hs, norm_zero]
    simp
  · intro h
    exact absurd (Finset.mem_univ t) h

theorem Vmap_apply_zero (hd : 1 ≤ d) (v : K) : Vmap d K v 0 = isq2 • v := by
  rw [Vmap_apply, sing_apply_self, sing_apply_ne (zero_ne_last hd), add_zero]

theorem Vmap_apply_last (hd : 1 ≤ d) (v : K) : Vmap d K v (Fin.last d) = isq2 • v := by
  rw [Vmap_apply, sing_apply_self, sing_apply_ne (zero_ne_last hd).symm, zero_add]

theorem Vmap_apply_ne {t : Fin (d + 1)} (h0 : t ≠ 0) (hl : t ≠ Fin.last d) (v : K) :
    Vmap d K v t = 0 := by
  rw [Vmap_apply, sing_apply_ne h0, sing_apply_ne hl]
  simp

theorem norm_Vmap (hd : 1 ≤ d) (v : K) : ‖Vmap d K v‖ = ‖v‖ := by
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
  rw [norm_sq_Pw, Finset.sum_eq_add_of_mem 0 (Fin.last d) (Finset.mem_univ _)
    (Finset.mem_univ _) (zero_ne_last hd)]
  · rw [Vmap_apply_zero hd, Vmap_apply_last hd, norm_smul, mul_pow, norm_isq2_sq]
    ring
  · intro c _ hc
    rw [Vmap_apply_ne hc.1 hc.2]
    simp

theorem Vminus_Vmap (hd : 1 ≤ d) (v : K) : Vminus d K (Vmap d K v) = v := by
  rw [Vminus_apply, Vmap_apply_zero hd, smul_smul, sq2_mul_isq2, one_smul]

theorem Vplus_Vmap (hd : 1 ≤ d) (v : K) : Vplus d K (Vmap d K v) = v := by
  rw [Vplus_apply, Vmap_apply_last hd, smul_smul, sq2_mul_isq2, one_smul]

theorem lift_Vmap (A : K →L[ℂ] K) (v : K) : lift d A (Vmap d K v) = Vmap d K (A v) := by
  refine PiLp.ext fun t => ?_
  rw [lift_apply, Vmap_apply, Vmap_apply]
  simp only [sing_apply, map_smul, map_add]
  split_ifs <;> simp

omit [InnerProductSpace ℂ K] in
theorem pyth_last_zero (hd : 1 ≤ d) (ξ : Pw d K) :
    ‖ξ (Fin.last d)‖ ^ 2 + ‖ξ 0‖ ^ 2 ≤ ‖ξ‖ ^ 2 := by
  rw [norm_sq_Pw, ← Finset.sum_pair (f := fun t => ‖ξ t‖ ^ 2) (zero_ne_last hd).symm]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity

theorem pyth_V (hd : 1 ≤ d) (ξ : Pw d K) :
    (‖Vminus d K ξ‖ ^ 2 + ‖Vplus d K ξ‖ ^ 2) / 2 ≤ ‖ξ‖ ^ 2 := by
  rw [Vminus_apply, Vplus_apply, norm_smul, norm_smul, mul_pow, mul_pow, norm_sq2_sq]
  have := pyth_last_zero hd ξ
  linarith

theorem norm_sepOp_le (Sp Sm : K →L[ℂ] K) (M : ℝ) (hp : ‖Sp‖ ≤ M) (hm : ‖Sm‖ ≤ M) :
    ‖sepOp d Sp Sm‖ ≤ M := by
  have hM : 0 ≤ M := (norm_nonneg _).trans hp
  refine norm_coord_le _ _ fun t => ?_
  split_ifs
  · exact hp
  · exact hm
  · rwa [norm_zero]

theorem inner_sepOp (hd : 1 ≤ d) (Sp Sm : K →L[ℂ] K) (ξ ζ : Pw d K) :
    ⟪ζ, sepOp d Sp Sm ξ⟫_ℂ =
      ⟪ζ (Fin.last d), Sp (ξ (Fin.last d))⟫_ℂ + ⟪ζ 0, Sm (ξ 0)⟫_ℂ := by
  rw [PiLp.inner_apply, Finset.sum_eq_add_of_mem (Fin.last d) 0 (Finset.mem_univ _)
    (Finset.mem_univ _) (zero_ne_last hd).symm]
  · unfold sepOp
    rw [coord_apply, coord_apply]
    simp only [ite_true, zero_ne_last hd, ite_false]
  · intro c _ hc
    unfold sepOp
    rw [coord_apply]
    simp [hc.1, hc.2]

theorem inner_sepOp_V (hd : 1 ≤ d) (Sp Sm : K →L[ℂ] K) (ξ ζ : Pw d K) :
    ⟪ζ, sepOp d Sp Sm ξ⟫_ℂ =
      (⟪Vplus d K ζ, Sp (Vplus d K ξ)⟫_ℂ + ⟪Vminus d K ζ, Sm (Vminus d K ξ)⟫_ℂ) / 2 := by
  rw [inner_sepOp hd]
  simp only [Vplus_apply, Vminus_apply, map_smul, inner_smul_left, inner_smul_right]
  have hc : (starRingEnd ℂ) sq2 = sq2 := by unfold sq2; exact Complex.conj_ofReal _
  have hs : sq2 * sq2 = 2 := by
    unfold sq2; rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  rw [hc, ← mul_assoc, ← mul_assoc, hs]
  ring

theorem sepOp_add (Ap Am Bp Bm : K →L[ℂ] K) :
    sepOp d (Ap + Bp) (Am + Bm) = sepOp d Ap Am + sepOp d Bp Bm := by
  unfold sepOp
  rw [coord_add]
  refine coord_congr fun t => ?_
  split_ifs <;> simp

theorem sepOp_sub (Ap Am Bp Bm : K →L[ℂ] K) :
    sepOp d (Ap - Bp) (Am - Bm) = sepOp d Ap Am - sepOp d Bp Bm := by
  unfold sepOp
  rw [coord_sub]
  refine coord_congr fun t => ?_
  split_ifs <;> simp

theorem sepOp_smul (a : ℂ) (Ap Am : K →L[ℂ] K) :
    sepOp d (a • Ap) (a • Am) = a • sepOp d Ap Am := by
  unfold sepOp
  rw [coord_smul]
  refine coord_congr fun t => ?_
  split_ifs <;> simp

end Next

end IspMinimal

end
end ISP_Slots
section ISP_Lemma2Setup

open Polynomial Module
open scoped InnerProductSpace

noncomputable section

namespace IspMinimal

def flagProd {A : Type} [Ring A] [Algebra ℂ A] (Φ T : A) (w : ℕ → ℂ) : ℕ → A
  | 0 => 1
  | k + 1 => (Φ - w k • T) * flagProd Φ T w k

section Y

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {d : ℕ}

def yDiag (T : K →L[ℂ] K) (u : Fin (d + 1) → ℂ) : Pw d K →L[ℂ] Pw d K :=
  coord (fun t => u t • T)

def yOp (T : K →L[ℂ] K) (u : Fin (d + 1) → ℂ) (η : ℂ) : Pw d K →L[ℂ] Pw d K :=
  yDiag T u + η • shift d K

@[simp] theorem yDiag_apply (T : K →L[ℂ] K) (u : Fin (d + 1) → ℂ) (ξ : Pw d K)
    (t : Fin (d + 1)) : yDiag T u ξ t = u t • T (ξ t) := rfl

theorem yOp_apply (T : K →L[ℂ] K) (u : Fin (d + 1) → ℂ) (η : ℂ) (ξ : Pw d K)
    (t : Fin (d + 1)) : yOp T u η ξ t = u t • T (ξ t) + η • shift d K ξ t := rfl

end Y

private def homog {A : Type} [Ring A] [Algebra ℂ A] (Φ T : A) (p : ℂ[X]) (k : ℕ) : A :=
  ∑ j ∈ Finset.range (k + 1), p.coeff j • (T ^ j * Φ ^ (k - j))

private theorem homog_step {A : Type} [Ring A] [Algebra ℂ A] (Φ T : A) (hc : Commute Φ T)
    (p : ℂ[X]) (k : ℕ) (hp : p.coeff (k + 1) = 0) (c : ℂ) :
    (Φ - c • T) * homog Φ T p k = homog Φ T (p * (1 - C c * X)) (k + 1) := by
  have h1 : Φ * homog Φ T p k = homog Φ T p (k + 1) := by
    unfold homog
    rw [Finset.sum_range_succ _ (k + 1), hp, zero_smul, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    rw [mul_smul_comm, ← mul_assoc, (hc.pow_right j).eq, mul_assoc, ← pow_succ',
      Nat.succ_sub hj']
  have h2 : T * homog Φ T p k = homog Φ T (p * X) (k + 1) := by
    unfold homog
    rw [Finset.sum_range_succ' _ (k + 1), Finset.mul_sum]
    simp only [coeff_mul_X, mul_coeff_zero, coeff_X_zero, mul_zero, zero_smul, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_smul_comm, ← mul_assoc, ← pow_succ', Nat.add_sub_add_right]
  have h3 : p * (1 - C c * X) = p - C c * (p * X) := by ring
  rw [sub_mul, smul_mul_assoc, h1, h2, h3]
  unfold homog
  rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_sub, coeff_C_mul, sub_smul, mul_smul]

private theorem roots_natDegree_le (w : ℕ → ℂ) (k : ℕ) :
    (∏ i ∈ Finset.range k, (1 - C (w i) * X : ℂ[X])).natDegree ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ]
    refine natDegree_mul_le.trans (Nat.add_le_add ih ?_)
    compute_degree

private theorem flagProd_eq_homog {A : Type} [Ring A] [Algebra ℂ A] (Φ T : A)
    (hc : Commute Φ T) (w : ℕ → ℂ) (k : ℕ) :
    flagProd Φ T w k = homog Φ T (∏ i ∈ Finset.range k, (1 - C (w i) * X)) k := by
  induction k with
  | zero => simp [flagProd, homog]
  | succ k ih =>
    rw [flagProd, ih, Finset.prod_range_succ, homog_step Φ T hc]
    exact coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le (roots_natDegree_le w k))

theorem homogenise {A : Type} [Ring A] [Algebra ℂ A] (Φ T : A) (hc : Commute Φ T) (q : ℕ)
    (hT : T ^ q = 0) (w : ℕ → ℂ) (n : ℕ)
    (hw : (X : ℂ[X]) ^ q ∣ (∏ k ∈ Finset.range n, (1 - C (w k) * X)) - 1) :
    flagProd Φ T w n = Φ ^ n := by
  rw [flagProd_eq_homog Φ T hc]
  generalize (∏ k ∈ Finset.range n, (1 - C (w k) * X : ℂ[X])) = P at hw
  rw [X_pow_dvd_iff] at hw
  have h1 : homog Φ T P n = homog Φ T 1 n := by
    unfold homog
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases lt_or_ge j q with h | h
    · have := hw j h
      rw [coeff_sub, sub_eq_zero] at this
      rw [this]
    · rw [pow_eq_zero_of_le h hT]
      simp
  rw [h1]
  unfold homog
  rw [Finset.sum_range_succ']
  simp [coeff_one]

section NextAlg

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {d : ℕ}

theorem yOp_commute (T : K →L[ℂ] K) (u : Fin (d + 1) → ℂ) (η : ℂ) :
    Commute (yOp T u η) (lift d T) := by
  refine ContinuousLinearMap.ext fun ξ => PiLp.ext fun t => ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, yOp_apply, lift_apply,
    lift_apply, yOp_apply, map_add, map_smul, map_smul]
  induction t using Fin.cases with
  | zero => simp
  | succ s => simp

private theorem shift_eq_zero (ζ : Pw d K) (k : ℕ) (h : ∀ s : Fin (d + 1), s.val < k → ζ s = 0)
    (s : Fin (d + 1)) (hs : s.val < k + 1) : shift d K ζ s = 0 := by
  induction s using Fin.cases with
  | zero => rfl
  | succ s =>
    rw [shift_apply_succ]
    apply h
    simp only [Fin.val_succ] at hs
    simp only [Fin.val_castSucc]
    omega

private theorem flagProd_apply_eq_zero (T : K →L[ℂ] K) (u : Fin (d + 1) → ℂ) (η : ℂ)
    (w : ℕ → ℂ) (hw : ∀ s : Fin (d + 1), w s.val = u s) (k : ℕ) (ξ : Pw d K) :
    ∀ s : Fin (d + 1), s.val < k → flagProd (yOp T u η) (lift d T) w k ξ s = 0 := by
  induction k with
  | zero => intro s hs; omega
  | succ k ih =>
    intro s hs
    have e : flagProd (yOp T u η) (lift d T) w (k + 1) ξ s =
        u s • T (flagProd (yOp T u η) (lift d T) w k ξ s)
          + η • shift d K (flagProd (yOp T u η) (lift d T) w k ξ) s
          - w k • T (flagProd (yOp T u η) (lift d T) w k ξ s) := rfl
    rw [e, shift_eq_zero _ k ih s hs]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hs with h | h
    · rw [ih s h]; simp
    · rw [← h, hw s]; simp

theorem yOp_pow_eq_zero (T : K →L[ℂ] K) (q : ℕ) (hT : T ^ q = 0) (u : Fin (d + 1) → ℂ) (η : ℂ)
    (hu : (X : ℂ[X]) ^ q ∣ (∏ t, (1 - C (u t) * X)) - 1) : yOp T u η ^ (d + 1) = 0 := by
  let w : ℕ → ℂ := fun k => if h : k < d + 1 then u ⟨k, h⟩ else 0
  have hw : ∀ s : Fin (d + 1), w s.val = u s := fun s => by simp only [w, dif_pos s.isLt]
  have h := homogenise (yOp T u η) (lift d T) (yOp_commute T u η) q
    (by rw [lift_pow, hT, lift_zero]) w (d + 1) (by
      rw [Finset.prod_range]
      simpa only [hw] using hu)
  rw [← h]
  refine ContinuousLinearMap.ext fun ξ => PiLp.ext fun t => ?_
  exact flagProd_apply_eq_zero T u η w hw (d + 1) ξ t t.isLt

private theorem yOp_pow_apply_zero' (T : K →L[ℂ] K) (u : Fin (d + 1) → ℂ)
    (η : ℂ) (ξ : Pw d K) (n : ℕ) : (yOp T u η ^ n) ξ 0 = (u 0) ^ n • (T ^ n) (ξ 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, yOp_apply, ih, shift_apply_zero, smul_zero, add_zero,
      map_smul, smul_smul, pow_succ' (u 0), pow_succ' T, mul_apply_eq_comp]

theorem yOp_pow_apply_zero (T : K →L[ℂ] K) (q : ℕ) (hT : T ^ q = 0) (u : Fin (d + 1) → ℂ)
    (η : ℂ) (ξ : Pw d K) : (yOp T u η ^ q) ξ 0 = 0 := by
  rw [yOp_pow_apply_zero', hT]
  simp

private theorem yOp_sing_last (T : K →L[ℂ] K) (u : Fin (d + 1) → ℂ) (η : ℂ) (v : K) :
    yOp T u η (sing (Fin.last d) v) = sing (Fin.last d) (u (Fin.last d) • T v) := by
  refine PiLp.ext fun t => ?_
  have hs : shift d K (sing (Fin.last d) v) t = 0 := by
    induction t using Fin.cases with
    | zero => rfl
    | succ s => rw [shift_apply_succ, sing_apply_ne (Fin.castSucc_lt_last s).ne]
  rw [yOp_apply, hs, smul_zero, add_zero]
  by_cases h : t = Fin.last d
  · subst h; rw [sing_apply_self, sing_apply_self]
  · rw [sing_apply_ne h, sing_apply_ne h, map_zero, smul_zero]

private theorem yOp_pow_sing_last' (T : K →L[ℂ] K) (u : Fin (d + 1) → ℂ)
    (η : ℂ) (v : K) (n : ℕ) : (yOp T u η ^ n) (sing (Fin.last d) v) =
      sing (Fin.last d) ((u (Fin.last d)) ^ n • (T ^ n) v) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, yOp_sing_last, map_smul T, smul_smul,
      pow_succ' (u _), pow_succ' T, mul_apply_eq_comp]

theorem yOp_pow_sing_last (T : K →L[ℂ] K) (q : ℕ) (hT : T ^ q = 0) (u : Fin (d + 1) → ℂ)
    (η : ℂ) (v : K) : (yOp T u η ^ q) (sing (Fin.last d) v) = 0 := by
  rw [yOp_pow_sing_last', hT]
  simp

private theorem yOp_pow_sing_zero (T : K →L[ℂ] K) (u : Fin (d + 1) → ℂ) (η : ℂ) (x0 : K)
    (i : ℕ) : (∀ s : Fin (d + 1), i < s.val → (yOp T u η ^ i) (sing 0 x0) s = 0) ∧
      ∀ s : Fin (d + 1), s.val = i → (yOp T u η ^ i) (sing 0 x0) s = η ^ i • x0 := by
  induction i with
  | zero =>
    constructor
    · intro s hs
      rw [pow_zero, one_apply_eq_self]
      exact sing_apply_ne (by rintro rfl; simp at hs) _
    · intro s hs
      have : s = 0 := Fin.ext hs
      subst this
      simp
  | succ i ih =>
    obtain ⟨h1, h2⟩ := ih
    constructor
    · intro s hs
      rw [pow_succ', mul_apply_eq_comp, yOp_apply, h1 s (by omega)]
      induction s using Fin.cases with
      | zero => simp
      | succ s =>
        simp only [Fin.val_succ] at hs
        rw [shift_apply_succ, h1 _ (by simp only [Fin.val_castSucc]; omega)]
        simp
    · intro s hs
      rw [pow_succ', mul_apply_eq_comp, yOp_apply, h1 s (by omega)]
      induction s using Fin.cases with
      | zero => simp at hs
      | succ s =>
        simp only [Fin.val_succ] at hs
        rw [shift_apply_succ, h2 _ (by simp only [Fin.val_castSucc]; omega), smul_smul,
          pow_succ' η]
        simp

private theorem sum_sing (ξ : Pw d K) : ∑ s, sing s (ξ s) = ξ := by
  refine PiLp.ext fun t => ?_
  have : (∑ s, sing s (ξ s) : Pw d K) t = ∑ s, (sing s (ξ s) : Pw d K) t :=
    map_sum (prj t) (fun s => (sing s (ξ s) : Pw d K)) Finset.univ
  rw [this, Finset.sum_eq_single t]
  · exact sing_apply_self _ _
  · intro s _ hs
    exact sing_apply_ne hs.symm _
  · simp

theorem span_lift_yOp (T : K →L[ℂ] K) (q : ℕ) (x0 : K)
    (hx0 : Submodule.span ℂ (Set.range fun a : Fin q => (T ^ (a : ℕ)) x0) = ⊤)
    (u : Fin (d + 1) → ℂ) (η : ℂ) (hη : η ≠ 0) :
    Submodule.span ℂ (Set.range fun p : Fin q × Fin (d + 1) =>
      (lift d T ^ (p.1 : ℕ)) ((yOp T u η ^ (p.2 : ℕ)) (sing 0 x0))) = ⊤ := by
  set W := Submodule.span ℂ (Set.range fun p : Fin q × Fin (d + 1) =>
      (lift d T ^ (p.1 : ℕ)) ((yOp T u η ^ (p.2 : ℕ)) (sing 0 x0))) with hW
  have key : ∀ n : ℕ, ∀ i : Fin (d + 1), i.val = n → ∀ v : K, (sing i v : Pw d K) ∈ W := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro i hi
      have hgen : ∀ a : Fin q, (sing i ((T ^ (a : ℕ)) x0) : Pw d K) ∈ W := by
        intro a
        set ζ : Pw d K := (lift d T ^ (a : ℕ)) ((yOp T u η ^ (i : ℕ)) (sing 0 x0)) with hζ
        have hζW : ζ ∈ W := Submodule.subset_span ⟨(a, i), rfl⟩
        have hζs : ∀ s, ζ s = (T ^ (a : ℕ)) ((yOp T u η ^ (i : ℕ)) (sing 0 x0) s) := by
          intro s
          rw [hζ, lift_pow, lift_apply]
        have hrest : ∑ s ∈ Finset.univ.erase i, (sing s (ζ s) : Pw d K) ∈ W := by
          refine Submodule.sum_mem _ fun s hs => ?_
          have hne : s.val ≠ i.val := fun h => (Finset.ne_of_mem_erase hs) (Fin.ext h)
          rcases lt_or_gt_of_ne hne with h | h
          · exact ih s.val (hi ▸ h) s rfl _
          · rw [hζs, (yOp_pow_sing_zero T u η x0 i).1 s h, map_zero, map_zero]
            exact W.zero_mem
        have hsum := sum_sing ζ
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hsum
        have h1 : (sing i (ζ i) : Pw d K) ∈ W := by
          rw [eq_sub_of_add_eq hsum]
          exact W.sub_mem hζW hrest
        rw [hζs, (yOp_pow_sing_zero T u η x0 i).2 i rfl, map_smul, map_smul] at h1
        exact (W.smul_mem_iff (pow_ne_zero _ hη)).mp h1
      intro v
      have hv : v ∈ Submodule.span ℂ (Set.range fun a : Fin q => (T ^ (a : ℕ)) x0) := by
        rw [hx0]; exact Submodule.mem_top
      induction hv using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨a, rfl⟩ := hx
        exact hgen a
      | zero => rw [map_zero]; exact W.zero_mem
      | add x y _ _ hx hy => rw [map_add]; exact W.add_mem hx hy
      | smul c x _ hx => rw [map_smul]; exact W.smul_mem c hx
  rw [eq_top_iff]
  intro ξ _
  rw [← sum_sing ξ]
  exact Submodule.sum_mem _ fun s _ => key s.val s rfl _

end NextAlg

theorem exists_chain {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (L Φ : E →L[ℂ] E) (q D : ℕ) (hq : 1 ≤ q) (_hD : 1 ≤ D) (hc : Commute Φ L)
    (hL : L ^ q = 0) (hΦ : Φ ^ D = 0) (hfin : finrank ℂ E = q * D) (e : E)
    (hspan : Submodule.span ℂ
      (Set.range fun p : Fin q × Fin D => (L ^ (p.1 : ℕ)) ((Φ ^ (p.2 : ℕ)) e)) = ⊤) :
    ∃ R : E →L[ℂ] E, ∀ ε : ℂ, ε ≠ 0 →
      IsBlock (L + ε • R) (q * D) ∧ (L + ε • R) ^ q = ε • Φ := by
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  have hcard : Fintype.card (Fin (r + 1) × Fin D) = finrank ℂ E := by
    rw [hfin, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  obtain ⟨b, hb⟩ : ∃ b : Basis (Fin (r + 1) × Fin D) ℂ E,
      ∀ p, b p = (L ^ (p.1 : ℕ)) ((Φ ^ (p.2 : ℕ)) e) :=
    ⟨basisOfTopLeSpanOfCardEqFinrank _ hspan.ge hcard, fun p => by
      rw [coe_basisOfTopLeSpanOfCardEqFinrank]⟩
  obtain ⟨R, hR⟩ : ∃ R : E →L[ℂ] E, ∀ p : Fin (r + 1) × Fin D,
      R (b p) = if (p.1 : ℕ) = r then (Φ ^ ((p.2 : ℕ) + 1)) e else 0 :=
    ⟨LinearMap.toContinuousLinearMap (b.constr ℂ fun p : Fin (r + 1) × Fin D =>
      if (p.1 : ℕ) = r then (Φ ^ ((p.2 : ℕ) + 1)) e else 0), fun p => by
      rw [LinearMap.coe_toContinuousLinearMap', Basis.constr_basis]⟩
  
  have h1 : ∀ a i : ℕ, a < r + 1 →
      R ((L ^ a) ((Φ ^ i) e)) = if a = r then (Φ ^ (i + 1)) e else 0 := by
    intro a i ha
    by_cases hi : i < D
    · have := hR (⟨a, ha⟩, ⟨i, hi⟩)
      rw [hb] at this
      exact this
    · have hi0 : Φ ^ i = 0 := pow_eq_zero_of_le (by omega) hΦ
      have hi1 : Φ ^ (i + 1) = 0 := pow_eq_zero_of_le (by omega) hΦ
      simp [hi0, hi1]
  refine ⟨R, fun ε hε => ?_⟩
  set T : E →L[ℂ] E := L + ε • R with hT
  have hTapp : ∀ v, T v = L v + ε • R v := fun v => rfl
  have hpow : ∀ (A : E →L[ℂ] E) (n : ℕ) (v : E), (A ^ (n + 1)) v = A ((A ^ n) v) := by
    intro A n v
    rw [pow_succ']
    rfl
  
  have h2 : ∀ a i : ℕ, a < r + 1 → (T ^ a) ((Φ ^ i) e) = (L ^ a) ((Φ ^ i) e) := by
    intro a i
    induction a with
    | zero => intro _; simp
    | succ a ih =>
      intro ha
      rw [hpow, ih (by omega), hTapp, h1 a i (by omega), if_neg (by omega), smul_zero, add_zero,
        hpow]
  
  have h3 : ∀ i : ℕ, (T ^ (r + 1)) ((Φ ^ i) e) = ε • (Φ ^ (i + 1)) e := by
    intro i
    rw [hpow, h2 r i (by omega), hTapp, h1 r i (by omega), if_pos rfl, ← hpow, hL]
    simp
  
  have h4 : T ^ (r + 1) = ε • Φ := by
    apply ContinuousLinearMap.coe_injective
    apply b.ext
    rintro ⟨⟨a, ha⟩, ⟨i, hi⟩⟩
    rw [hb]
    change (T ^ (r + 1)) ((L ^ a) ((Φ ^ i) e)) = ε • Φ ((L ^ a) ((Φ ^ i) e))
    have e1 : (T ^ (r + 1)) ((L ^ a) ((Φ ^ i) e)) = (T ^ a) ((T ^ (r + 1)) ((Φ ^ i) e)) := by
      rw [← h2 a i ha]
      change (T ^ (r + 1) * T ^ a) _ = (T ^ a * T ^ (r + 1)) _
      rw [← pow_add, ← pow_add, add_comm]
    have e2 : Φ ((L ^ a) ((Φ ^ i) e)) = (L ^ a) ((Φ ^ (i + 1)) e) := by
      rw [hpow]
      change (Φ * L ^ a) _ = (L ^ a * Φ) _
      rw [(hc.pow_right a).eq]
    rw [e1, e2, h3, map_smul, h2 a (i + 1) ha]
  refine ⟨?_, h4⟩
  
  have h5 : T ^ ((r + 1) * D) = 0 := by
    rw [pow_mul, h4, isp_smul_pow, hΦ, smul_zero]
  
  refine isBlock_of_cyclic (x0 := e) hfin h5 ?_
  let F : ℂ[X] →ₗ[ℂ] E :=
    { toFun := fun f => aeval T f e
      map_add' := fun f g => by simp
      map_smul' := fun c f => by simp }
  have hF : (⊤ : Submodule ℂ E) ≤ LinearMap.range F := by
    rw [← hspan, Submodule.span_le]
    rintro _ ⟨⟨⟨a, ha⟩, ⟨i, hi⟩⟩, rfl⟩
    refine ⟨(ε⁻¹ ^ i) • X ^ (a + (r + 1) * i), ?_⟩
    rw [map_smul]
    change (ε⁻¹ ^ i) • aeval T (X ^ (a + (r + 1) * i) : ℂ[X]) e = (L ^ a) ((Φ ^ i) e)
    rw [map_pow, aeval_X, pow_add, pow_mul, h4, isp_smul_pow]
    change (ε⁻¹ ^ i) • (T ^ a) ((ε ^ i) • (Φ ^ i) e) = _
    rw [map_smul, smul_smul, ← mul_pow, inv_mul_cancel₀ hε, one_pow, one_smul, h2 a i ha]
  intro ξ
  exact hF (Submodule.mem_top (x := ξ))

section Assemble

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K] {d : ℕ}

theorem exists_S (T : K →L[ℂ] K) (q : ℕ) (hT : IsBlock T q) (hq : 1 ≤ q)
    (u : Fin (d + 1) → ℂ) (hu : (X : ℂ[X]) ^ q ∣ (∏ t, (1 - C (u t) * X)) - 1) (η : ℂ) (hη : η ≠ 0) :
    ∃ R : Pw d K →L[ℂ] Pw d K, ∀ ε : ℂ, ε ≠ 0 →
      IsBlock (lift d T + ε • R) (q * (d + 1)) ∧ (lift d T + ε • R) ^ q = ε • yOp T u η := by
  have hT0 := hT.pow_eq_zero
  have hfin := hT.finrank_eq
  obtain ⟨x0, hcyc, -⟩ := hT
  exact exists_chain (lift d T) (yOp T u η) q (d + 1) hq (by omega)
    (yOp_commute T u η) (by rw [lift_pow, hT0, lift_zero]) (yOp_pow_eq_zero T q hT0 u η hu)
    (by rw [finrank_Pw, hfin]) (sing 0 x0)
    (span_lift_yOp T q x0 (span_pow_of_cyclic hT0 hcyc) u η hη)

end Assemble

end IspMinimal

end
end ISP_Lemma2Setup
section ISP_Lemma2Reach

open Polynomial Module
open scoped InnerProductSpace

noncomputable section

namespace IspMinimal

section Qual

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K] {d : ℕ}

theorem qual_reach (T : K →L[ℂ] K) (q : ℕ) (hT0 : T ^ q = 0) (hq : 1 ≤ q) (hd : 2 * q ≤ d)
    (u : Fin (d + 1) → ℂ) (η ε : ℂ) (S : Pw d K →L[ℂ] Pw d K) (hB : IsBlock S (q * (d + 1)))
    (hpow : S ^ q = ε • yOp T u η) (ξ ζ : Pw d K) (hξ : ξ 0 ≠ 0) (hζ : ζ (Fin.last d) ≠ 0) :
    ∃ A ∈ Alg2 S, ⟪ζ, A ξ⟫_ℂ ≠ 0 := by
  have hk : S ^ (q * q) = ε ^ q • yOp T u η ^ q := by
    rw [pow_mul, hpow, isp_smul_pow]
  have hqd : 2 * (q * q) + 1 ≤ q * (d + 1) := by
    have := Nat.mul_le_mul_left q hd
    nlinarith
  obtain ⟨A, hA, hAξ⟩ := hB.reach (q * q) hqd ξ
    (sing (Fin.last d) (ζ (Fin.last d)))
    (fun w hw => hξ (by
      rw [← hw, hk, smul_apply, PiLp.smul_apply,
        yOp_pow_apply_zero T q hT0, smul_zero]))
    (by rw [hk, smul_apply, yOp_pow_sing_last T q hT0, smul_zero])
  refine ⟨A, hA, ?_⟩
  rw [hAξ, inner_sing]
  exact fun h => hζ (inner_self_eq_zero.1 h)

end Qual

section Compact

private theorem rescale_phase {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {T S : E →L[ℂ] E} (hS : S ∈ Alg2 T) {ξ η : E} (hw : ⟪η, S ξ⟫_ℂ ≠ 0) :
    ∃ S' ∈ I1 T, 0 < (⟪η, S' ξ⟫_ℂ).re := by
  set w := ⟪η, S ξ⟫_ℂ with hwdef
  have hw0 : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hS0 : 0 < ‖S‖ := by
    refine norm_pos_iff.2 ?_
    rintro rfl
    exact hw (by simp [hwdef])
  have hr : 0 < (‖w‖ * ‖S‖)⁻¹ := by positivity
  refine ⟨((((‖w‖ * ‖S‖)⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ) w) • S, ⟨smul_mem_Alg2 _ hS, ?_⟩, ?_⟩
  · rw [norm_smul, norm_mul, Complex.norm_real, Complex.norm_conj, Real.norm_of_nonneg hr.le]
    apply le_of_eq
    field_simp
  · rw [smul_apply, inner_smul_right, ← hwdef, mul_assoc,
      Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    positivity

theorem reach_of_qual {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (T : E →L[ℂ] E) (Pm Pp : E →L[ℂ] F)
    (h : ∀ ξ η : E, Pm ξ ≠ 0 → Pp η ≠ 0 → ∃ S ∈ Alg2 T, ⟪η, S ξ⟫_ℂ ≠ 0) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ ξ η : E, ‖ξ‖ ≤ 2 → ‖η‖ ≤ 2 → 1 / 2 ≤ ‖Pm ξ‖ → 1 / 2 ≤ ‖Pp η‖ →
      ∃ S ∈ I1 T, μ ≤ (⟪η, S ξ⟫_ℂ).re := by
  have := FiniteDimensional.proper ℂ E
  let A : Set (E × E) := (Metric.closedBall (0 : E) 2 ×ˢ Metric.closedBall (0 : E) 2) ∩
    ({z | 1 / 2 ≤ ‖Pm z.1‖} ∩ {z | 1 / 2 ≤ ‖Pp z.2‖})
  have hA : IsCompact A := by
    refine ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).inter_right
      (IsClosed.inter ?_ ?_)
    · exact isClosed_le continuous_const (by fun_prop)
    · exact isClosed_le continuous_const (by fun_prop)
  let U : ℕ → Set (E × E) := fun n =>
    {z | ∃ S ∈ I1 T, 1 / ((n : ℝ) + 1) < (⟪z.2, S z.1⟫_ℂ).re}
  have hUo : ∀ n, IsOpen (U n) := by
    intro n
    rw [isOpen_iff_forall_mem_open]
    rintro z ⟨S, hS, hz⟩
    refine ⟨{z | 1 / ((n : ℝ) + 1) < (⟪z.2, S z.1⟫_ℂ).re}, fun y hy => ⟨S, hS, hy⟩, ?_, hz⟩
    exact isOpen_lt continuous_const (by fun_prop)
  have hmono : Monotone U := by
    rintro m n hmn z ⟨S, hS, hz⟩
    exact ⟨S, hS, lt_of_le_of_lt (Nat.one_div_le_one_div hmn) hz⟩
  have hcov : A ⊆ ⋃ n, U n := by
    rintro z ⟨-, h1, h2⟩
    have h1' : Pm z.1 ≠ 0 := by
      intro h0
      simp only [Set.mem_ofPred_eq, h0, norm_zero] at h1
      linarith
    have h2' : Pp z.2 ≠ 0 := by
      intro h0
      simp only [Set.mem_ofPred_eq, h0, norm_zero] at h2
      linarith
    obtain ⟨S, hS, hw⟩ := h _ _ h1' h2'
    obtain ⟨S', hS', hpos⟩ := rescale_phase hS hw
    obtain ⟨n, hn'⟩ := exists_nat_one_div_lt hpos
    exact Set.mem_iUnion.2 ⟨n, S', hS', hn'⟩
  obtain ⟨n, hn⟩ := hA.elim_directed_cover U hUo hcov hmono.directed_le
  refine ⟨1 / ((n : ℝ) + 1), Nat.one_div_pos_of_nat, fun ξ η hξ hη h1 h2 => ?_⟩
  obtain ⟨S, hS, hlt⟩ :=
    hn (show (ξ, η) ∈ A from ⟨⟨by simpa using hξ, by simpa using hη⟩, h1, h2⟩)
  exact ⟨S, hS, hlt.le⟩

end Compact

end IspMinimal

end
end ISP_Lemma2Reach
section ISP_Lemma2Split

open Polynomial Module
open scoped InnerProductSpace

noncomputable section

namespace IspMinimal

section NormAlgebra

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem norm_mul_le_of_le {A B : E →L[ℂ] E} {a b : ℝ} (ha : ‖A‖ ≤ a) (hb : ‖B‖ ≤ b) :
    ‖A * B‖ ≤ a * b :=
  (norm_mul_le A B).trans (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))

theorem norm_smul_half (A : E →L[ℂ] E) : ‖(1 / 2 : ℂ) • A‖ = ‖A‖ / 2 := by
  rw [norm_smul]
  simp
  ring

theorem norm_W_sub_aux (y Z S x : E →L[ℂ] E) (e : ℂ) (he : ‖e‖ = 1) (τ : ℝ)
    (hy : ‖y‖ ≤ 2) (hZ : ‖Z‖ ≤ 1) (hS1 : ‖S‖ ≤ 1) (hyZ : ‖y - Z‖ ≤ 2 * τ) (hS : ‖S - x‖ ≤ τ) :
    ‖(1 / 2 : ℂ) • (y * y + e • (S * y)) - (1 / 2 : ℂ) • (Z * Z + e • (x * Z))‖ ≤
      (6 * τ + 3 * τ) / 2 := by
  
  have h1 : ‖y * y - Z * Z‖ ≤ 6 * τ := by
    have : y * y - Z * Z = y * (y - Z) + (y - Z) * Z := by rw [mul_sub, sub_mul]; abel
    rw [this]
    refine (norm_add_le _ _).trans ?_
    have k1 := norm_mul_le_of_le hy hyZ
    have k2 := norm_mul_le_of_le hyZ hZ
    linarith
  
  have h2 : ‖S * y - x * Z‖ ≤ 3 * τ := by
    have : S * y - x * Z = S * (y - Z) + (S - x) * Z := by rw [mul_sub, sub_mul]; abel
    rw [this]
    refine (norm_add_le _ _).trans ?_
    have k1 := norm_mul_le_of_le hS1 hyZ
    have k2 := norm_mul_le_of_le hS hZ
    linarith
  have hid : (1 / 2 : ℂ) • (y * y + e • (S * y)) - (1 / 2 : ℂ) • (Z * Z + e • (x * Z)) =
      (1 / 2 : ℂ) • ((y * y - Z * Z) + e • (S * y - x * Z)) := by
    simp only [smul_add, smul_sub]
    abel
  rw [hid, norm_smul_half]
  have h3 : ‖y * y - Z * Z + e • (S * y - x * Z)‖ ≤ 6 * τ + 3 * τ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, he, one_mul]
    linarith
  linarith

theorem norm_mul_sub_mul_le (A B W W' : E →L[ℂ] E) {a c w δ : ℝ} (hA : ‖A‖ ≤ a)
    (hAB : ‖A - B‖ ≤ c) (hW : ‖W - W'‖ ≤ δ) (hW' : ‖W'‖ ≤ w) :
    ‖A * W - B * W'‖ ≤ a * δ + c * w := by
  have : A * W - B * W' = A * (W - W') + (A - B) * W' := by rw [mul_sub, sub_mul]; abel
  rw [this]
  refine (norm_add_le _ _).trans ?_
  have k1 := norm_mul_le_of_le hA hW
  have k2 := norm_mul_le_of_le hAB hW'
  linarith

end NormAlgebra

section Split

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K] {d : ℕ}

def sigma (d : ℕ) (j : Fin (d + 1)) : ℂ := if j = Fin.last d then 1 else if j = 0 then -1 else 0

def Zop (d : ℕ) (t : K →L[ℂ] K) : Pw d K →L[ℂ] Pw d K := coord (fun j => sigma d j • t)

def x2E (d : ℕ) (t : K →L[ℂ] K) (s : Fin (d + 1)) : Pw d K →L[ℂ] Pw d K :=
  coord (fun j => if j = s then t * t else 0)

def Wop (y S : Pw d K →L[ℂ] Pw d K) (e : ℂ) : Pw d K →L[ℂ] Pw d K :=
  (1 / 2 : ℂ) • (y * y + e • (S * y))

theorem sigma_last : sigma d (Fin.last d) = 1 := by
  unfold sigma; rw [if_pos rfl]

theorem sigma_zero (hd : 1 ≤ d) : sigma d 0 = -1 := by
  unfold sigma; rw [if_neg (zero_ne_last hd), if_pos rfl]

theorem sigma_other {j : Fin (d + 1)} (hl : j ≠ Fin.last d) (h0 : j ≠ 0) : sigma d j = 0 := by
  unfold sigma; rw [if_neg hl, if_neg h0]

omit [FiniteDimensional ℂ K] in
theorem Zop_eq (hd : 1 ≤ d) (t : K →L[ℂ] K) : Zop d t = lift d t * (Eplus d K - Eminus d K) := by
  unfold Zop lift Eplus Eminus
  rw [coord_sub, coord_mul]
  refine coord_congr fun j => ?_
  by_cases hl : j = Fin.last d
  · subst hl
    rw [sigma_last, if_pos rfl, if_neg (zero_ne_last hd).symm, sub_zero, mul_one, one_smul]
  · by_cases h0 : j = 0
    · subst h0
      rw [sigma_zero hd, if_neg hl, if_pos rfl, zero_sub, mul_neg, mul_one, neg_one_smul]
    · rw [sigma_other hl h0, if_neg hl, if_neg h0, sub_zero, mul_zero, zero_smul]

theorem norm_sigma_le_one (j : Fin (d + 1)) : ‖sigma d j‖ ≤ 1 := by
  unfold sigma; split_ifs <;> simp

theorem sigma_rel_plus (hd : 1 ≤ d) (j : Fin (d + 1)) :
    sigma d j ^ 2 + 1 * sigma d j = if j = Fin.last d then 2 else 0 := by
  by_cases hl : j = Fin.last d
  · subst hl; rw [sigma_last, if_pos rfl]; norm_num
  · by_cases h0 : j = 0
    · subst h0; rw [sigma_zero hd, if_neg hl]; norm_num
    · rw [sigma_other hl h0, if_neg hl]; norm_num

theorem sigma_rel_minus (hd : 1 ≤ d) (j : Fin (d + 1)) :
    sigma d j ^ 2 + (-1) * sigma d j = if j = 0 then 2 else 0 := by
  by_cases hl : j = Fin.last d
  · subst hl; rw [sigma_last, if_neg (zero_ne_last hd).symm]; norm_num
  · by_cases h0 : j = 0
    · subst h0; rw [sigma_zero hd, if_pos rfl]; norm_num
    · rw [sigma_other hl h0, if_neg h0]; norm_num

omit [FiniteDimensional ℂ K] in

theorem Z_sq_add_smul_xZ (t : K →L[ℂ] K) (e : ℂ) (s : Fin (d + 1))
    (hrel : ∀ j, sigma d j ^ 2 + e * sigma d j = if j = s then 2 else 0) :
    Zop d t * Zop d t + e • (lift d t * Zop d t) = (2 : ℂ) • x2E d t s := by
  unfold Zop lift x2E
  rw [coord_mul, coord_mul, coord_smul, coord_add, coord_smul]
  refine coord_congr fun j => ?_
  have h := hrel j
  rw [smul_mul_smul_comm, mul_smul_comm, smul_smul, ← add_smul, ← sq, h]
  split_ifs <;> simp

omit [FiniteDimensional ℂ K] in
theorem norm_Zop_le (t : K →L[ℂ] K) (ht : ‖t‖ ≤ 1) : ‖Zop d t‖ ≤ 1 := by
  refine norm_coord_le _ _ fun j => ?_
  rw [norm_smul]
  exact (mul_le_mul (norm_sigma_le_one j) ht (norm_nonneg _) zero_le_one).trans (by norm_num)

omit [FiniteDimensional ℂ K] in
theorem norm_x2E_le (t : K →L[ℂ] K) (ht : ‖t‖ ≤ 1) (s : Fin (d + 1)) : ‖x2E d t s‖ ≤ 1 := by
  refine norm_coord_le _ _ fun j => ?_
  split_ifs
  · exact norm_mul_le_of_le ht ht |>.trans (by norm_num)
  · simp

omit [FiniteDimensional ℂ K] in
theorem norm_yDiag_le (t : K →L[ℂ] K) (ht : ‖t‖ ≤ 1) (u : Fin (d + 1) → ℂ)
    (hu : ∀ j, ‖u j‖ ≤ 1) : ‖yDiag t u‖ ≤ 1 := by
  refine norm_coord_le _ _ fun j => ?_
  rw [norm_smul]
  exact (mul_le_mul (hu j) ht (norm_nonneg _) zero_le_one).trans (by norm_num)

theorem norm_yOp_le_two (t : K →L[ℂ] K) (ht : ‖t‖ ≤ 1) (u : Fin (d + 1) → ℂ)
    (hu : ∀ j, ‖u j‖ ≤ 1) (η : ℂ) (hη : ‖η‖ ≤ 1) : ‖yOp t u η‖ ≤ 2 := by
  unfold yOp
  refine (norm_add_le _ _).trans ?_
  have h1 := norm_yDiag_le t ht u hu
  have h2 : ‖η • shift d K‖ ≤ 1 :=
    (norm_smul_le η (shift d K)).trans ((mul_le_mul hη norm_shift_le (norm_nonneg _)
      zero_le_one).trans (by norm_num))
  linarith

theorem norm_y_sub_Z_le (hd : 1 ≤ d) (t : K →L[ℂ] K) (ht : ‖t‖ ≤ 1) (u : Fin (d + 1) → ℂ)
    (hu0 : u 0 = -1) (hul : u (Fin.last d) = 1) (τ : ℝ)
    (hu : ∀ j, j ≠ 0 → j ≠ Fin.last d → ‖u j‖ ≤ τ) (η : ℂ) (hη : ‖η‖ ≤ τ) :
    ‖yOp t u η - Zop d t‖ ≤ 2 * τ := by
  have hτ : 0 ≤ τ := (norm_nonneg _).trans hη
  have e1 : yOp t u η - Zop d t = coord (fun j => (u j - sigma d j) • t) + η • shift d K := by
    unfold yOp yDiag Zop
    rw [add_sub_right_comm, coord_sub]
    congr 1
    exact coord_congr fun j => (sub_smul _ _ _).symm
  rw [e1]
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖coord (fun j => (u j - sigma d j) • t)‖ ≤ τ := by
    refine norm_coord_le _ _ fun j => ?_
    rw [norm_smul]
    refine (mul_le_of_le_one_right (norm_nonneg _) ht).trans ?_
    by_cases hl : j = Fin.last d
    · subst hl; rw [sigma_last, hul, sub_self, norm_zero]; exact hτ
    · by_cases h0 : j = 0
      · subst h0; rw [sigma_zero hd, hu0, sub_self, norm_zero]; exact hτ
      · rw [sigma_other hl h0, sub_zero]; exact hu j h0 hl
  have h2 : ‖η • shift d K‖ ≤ τ :=
    (norm_smul_le η (shift d K)).trans ((mul_le_mul hη norm_shift_le (norm_nonneg _) hτ).trans
      (by simp))
  linarith

theorem Wop_mem {S y : Pw d K →L[ℂ] Pw d K} {q : ℕ} (hq : 1 ≤ q) {ε : ℂ} (hε : ε ≠ 0)
    (hpow : S ^ q = ε • y) (e : ℂ) : Wop y S e ∈ Alg2 S := by
  have hy : y = ε⁻¹ • S ^ q := by
    rw [hpow, smul_smul, inv_mul_cancel₀ hε, one_smul]
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  unfold Wop
  refine smul_mem_Alg2 _ (add_mem_Alg2 ?_ (smul_mem_Alg2 _ ?_))
  · rw [hy, smul_mul_smul_comm, ← pow_add, show r + 1 + (r + 1) = 2 * r + 2 by ring]
    exact smul_mem_Alg2 _ (pow_mem_Alg2 S _)
  · rw [hy, mul_smul_comm, ← pow_succ', show r + 1 + 1 = r + 2 by ring]
    exact smul_mem_Alg2 _ (pow_mem_Alg2 S _)

omit [FiniteDimensional ℂ K] in

theorem x2E_eq (t : K →L[ℂ] K) (e : ℂ) (s : Fin (d + 1))
    (hrel : ∀ j, sigma d j ^ 2 + e * sigma d j = if j = s then 2 else 0) :
    x2E d t s = (1 / 2 : ℂ) • (Zop d t * Zop d t + e • (lift d t * Zop d t)) := by
  rw [Z_sq_add_smul_xZ t e s hrel, smul_smul]
  norm_num

theorem norm_W_sub_le (hd : 1 ≤ d) (t : K →L[ℂ] K) (ht : ‖t‖ ≤ 1) (u : Fin (d + 1) → ℂ)
    (hu0 : u 0 = -1) (hul : u (Fin.last d) = 1) (τ : ℝ) (hτ1 : τ ≤ 1)
    (hu : ∀ j, j ≠ 0 → j ≠ Fin.last d → ‖u j‖ ≤ τ) (η : ℂ) (hη : ‖η‖ ≤ τ)
    (S : Pw d K →L[ℂ] Pw d K) (hS : ‖S - lift d t‖ ≤ τ) (hS1 : ‖S‖ ≤ 1)
    (e : ℂ) (he : ‖e‖ = 1) (s : Fin (d + 1))
    (hrel : ∀ j, sigma d j ^ 2 + e * sigma d j = if j = s then 2 else 0) :
    ‖Wop (yOp t u η) S e - x2E d t s‖ ≤ (6 * τ + 3 * τ) / 2 := by
  have hτ : 0 ≤ τ := (norm_nonneg _).trans hη
  have hu1 : ∀ j, ‖u j‖ ≤ 1 := by
    intro j
    by_cases h0 : j = 0
    · rw [h0, hu0]; simp
    by_cases hl : j = Fin.last d
    · rw [hl, hul]; simp
    exact (hu j h0 hl).trans hτ1
  rw [x2E_eq t e s hrel, Wop]
  exact norm_W_sub_aux _ _ _ _ e he τ (norm_yOp_le_two t ht u hu1 η (hη.trans hτ1))
    (norm_Zop_le t ht) hS1 (norm_y_sub_Z_le hd t ht u hu0 hul τ hu η hη) hS

theorem split_one_sign (hd : 1 ≤ d) (t : K →L[ℂ] K) (ht : ‖t‖ ≤ 1) (u : Fin (d + 1) → ℂ)
    (hu0 : u 0 = -1) (hul : u (Fin.last d) = 1) (τ : ℝ) (hτ1 : τ ≤ 1)
    (hu : ∀ j, j ≠ 0 → j ≠ Fin.last d → ‖u j‖ ≤ τ) (η : ℂ) (hη : ‖η‖ ≤ τ)
    (S : Pw d K →L[ℂ] Pw d K) (hS : ‖S - lift d t‖ ≤ τ) (hS1 : ‖S‖ ≤ 1)
    {q : ℕ} (hq : 1 ≤ q) {ε : ℂ} (hε : ε ≠ 0) (hpow : S ^ q = ε • yOp t u η)
    (e : ℂ) (he : ‖e‖ = 1) (s : Fin (d + 1))
    (hrel : ∀ j, sigma d j ^ 2 + e * sigma d j = if j = s then 2 else 0)
    (L : ℝ) (p : ℂ[X]) (hp : l1 p + ell p ≤ L) (A : K →L[ℂ] K) (hA : A = aeval t (X ^ 2 * p)) :
    aeval S p * Wop (yOp t u η) S e ∈ Alg2 S ∧
    ‖aeval S p * Wop (yOp t u η) S e - coord (fun j => if j = s then A else 0)‖
      ≤ (9 / 2 + 1) * L * τ := by
  have hτ : 0 ≤ τ := (norm_nonneg _).trans hη
  have hL : 0 ≤ L := (add_nonneg (l1_nonneg p) (ell_nonneg p)).trans hp
  refine ⟨aeval_mul_mem_Alg2 p (Wop_mem hq hε hpow e), ?_⟩
  have hx : ‖lift d t‖ ≤ 1 := (norm_lift_le t).trans ht
  
  have hC : coord (fun j => if j = s then A else 0) = aeval (lift d t) p * x2E d t s := by
    rw [aeval_lift]
    unfold lift x2E
    rw [coord_mul]
    refine coord_congr fun j => ?_
    split_ifs
    · rw [hA, mul_comm (X ^ 2) p, map_mul, map_pow, aeval_X, pow_two]
    · rw [mul_zero]
  rw [hC]
  
  have h := norm_mul_sub_mul_le (aeval S p) (aeval (lift d t) p) (Wop (yOp t u η) S e) (x2E d t s)
    (norm_aeval_le_of_coeff hp S hS1) (norm_aeval_sub_le_of_coeff hp S (lift d t) hS1 hx)
    (norm_W_sub_le hd t ht u hu0 hul τ hτ1 hu η hη S hS hS1 e he s hrel) (norm_x2E_le t ht s)
  have k3 : L * ‖S - lift d t‖ * 1 ≤ L * τ := by
    rw [mul_one]; exact mul_le_mul_of_nonneg_left hS hL
  linarith

theorem split (hd : 1 ≤ d) (t : K →L[ℂ] K) (ht : ‖t‖ ≤ 1) (u : Fin (d + 1) → ℂ)
    (hu0 : u 0 = -1) (hul : u (Fin.last d) = 1) (τ : ℝ) (hτ1 : τ ≤ 1)
    (hu : ∀ j, j ≠ 0 → j ≠ Fin.last d → ‖u j‖ ≤ τ) (η : ℂ) (hη : ‖η‖ ≤ τ)
    (S : Pw d K →L[ℂ] Pw d K) (hS : ‖S - lift d t‖ ≤ τ) (hS1 : ‖S‖ ≤ 1)
    {q : ℕ} (hq : 1 ≤ q) {ε : ℂ} (hε : ε ≠ 0) (hpow : S ^ q = ε • yOp t u η)
    (L : ℝ) (hL : CoeffBound t L) (Ap Am : K →L[ℂ] K) (hAp : Ap ∈ I1 t) (hAm : Am ∈ I1 t) :
    ∃ G ∈ I1 S, ‖G - sepOp d Ap Am‖ ≤ 24 * L * τ := by
  have hτ : 0 ≤ τ := (norm_nonneg _).trans hη
  have hL1 : 1 ≤ L := hL.1
  obtain ⟨pp, hpp, hppL⟩ := hL.2 Ap hAp
  obtain ⟨pm, hpm, hpmL⟩ := hL.2 Am hAm
  
  set Gp := aeval S pp * Wop (yOp t u η) S 1
  set Gm := aeval S pm * Wop (yOp t u η) S (-1)
  set Cp : Pw d K →L[ℂ] Pw d K := coord (fun j => if j = Fin.last d then Ap else 0)
  set Cm : Pw d K →L[ℂ] Pw d K := coord (fun j => if j = 0 then Am else 0)
  set C := sepOp d Ap Am
  obtain ⟨hGp, hGp'⟩ := split_one_sign hd t ht u hu0 hul τ hτ1 hu η hη S hS hS1 hq hε hpow 1
    (by simp) (Fin.last d) (sigma_rel_plus hd) L pp hppL Ap hpp
  obtain ⟨hGm, hGm'⟩ := split_one_sign hd t ht u hu0 hul τ hτ1 hu η hη S hS hS1 hq hε hpow (-1)
    (by simp) 0 (sigma_rel_minus hd) L pm hpmL Am hpm
  have hC : C = Cp + Cm := by
    simp only [C, Cp, Cm, sepOp, coord_add]
    refine coord_congr fun j => ?_
    by_cases hl : j = Fin.last d
    · subst hl; simp [(zero_ne_last hd).symm]
    · simp [hl]
  
  set β : ℝ := 12 * L * τ
  have hβ : 0 ≤ β := by positivity
  have hG0C : ‖(Gp + Gm) - C‖ ≤ β := by
    have : Gp + Gm - C = (Gp - Cp) + (Gm - Cm) := by rw [hC]; abel
    rw [this]
    refine (norm_add_le _ _).trans ?_
    show _ ≤ 12 * L * τ
    nlinarith
  
  have hC1 : ‖C‖ ≤ 1 := norm_sepOp_le Ap Am 1 hAp.2 hAm.2
  have hc0 : (0 : ℝ) < 1 + β := by positivity
  set c : ℝ := (1 + β)⁻¹
  have hcβ : (c : ℂ) + (c : ℂ) * (β : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_add]
    have : c + c * β = 1 := by
      rw [show c + c * β = c * (1 + β) by ring]
      exact inv_mul_cancel₀ hc0.ne'
    rw [this, Complex.ofReal_one]
  refine ⟨(c : ℂ) • (Gp + Gm), ⟨smul_mem_Alg2 _ (add_mem_Alg2 hGp hGm), ?_⟩, ?_⟩
  · 
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      inv_mul_le_iff₀ hc0, mul_one]
    have := norm_le_norm_add_norm_sub' (Gp + Gm) C
    linarith
  · 
    have hid : (c : ℂ) • (Gp + Gm) - C = (c : ℂ) • ((Gp + Gm - C) - (β : ℂ) • C) := by
      have e1 : (c : ℂ) • ((Gp + Gm - C) - (β : ℂ) • C) =
          (c : ℂ) • (Gp + Gm) - ((c : ℂ) • C + ((c : ℂ) * (β : ℂ)) • C) := by
        rw [smul_sub, smul_sub, smul_smul]
        abel
      rw [e1]
      congr 1
      refine ContinuousLinearMap.ext fun v => ?_
      rw [add_apply, smul_apply, smul_apply, ← add_smul, hcβ, one_smul]
    rw [hid, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      inv_mul_le_iff₀ hc0]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hβ]
    have : β * ‖C‖ ≤ β := mul_le_of_le_one_right hβ hC1
    show _ ≤ (1 + 12 * L * τ) * (24 * L * τ)
    nlinarith

end Split

end IspMinimal

end
end ISP_Lemma2Split
