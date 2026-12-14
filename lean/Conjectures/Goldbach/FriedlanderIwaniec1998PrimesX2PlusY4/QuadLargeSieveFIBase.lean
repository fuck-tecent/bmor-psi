import Mathlib
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.LargeSieve
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.CharacterSumBound
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.JacobiBilinearCancellation

/-!
# Heath-Brown (1995) Quadratic Large Sieve — Base Infrastructure

Sets up the foundational definitions, matrix duality, quadratic reciprocity symmetry,
primitivity of the Jacobi Dirichlet character on odd squarefree moduli, and the
base bound `B(M, N) ≪ M + N^2` derived directly from `LargeSieve.multiplicative_large_sieve`.
-/

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators

/-- Odd squarefree positive integers in `[1, N]`. -/
noncomputable def oddSqf (N : ℕ) : Finset ℕ := by
  letI := Classical.propDecidable
  exact (Finset.Icc 1 N).filter (fun n => Odd n ∧ Squarefree n)

/-- Odd positive integers in `[1, N]`. -/
noncomputable def oddPos (N : ℕ) : Finset ℕ := by
  letI := Classical.propDecidable
  exact (Finset.Icc 1 N).filter Odd

lemma mem_oddSqf_iff {N n : ℕ} :
    n ∈ oddSqf N ↔ 1 ≤ n ∧ n ≤ N ∧ Odd n ∧ Squarefree n := by
  unfold oddSqf
  simp only [Finset.mem_filter, Finset.mem_Icc]
  tauto

lemma mem_oddPos_iff {N n : ℕ} :
    n ∈ oddPos N ↔ 1 ≤ n ∧ n ≤ N ∧ Odd n := by
  unfold oddPos
  simp only [Finset.mem_filter, Finset.mem_Icc]
  tauto

lemma oddSqf_subset_mono {M N : ℕ} (h : M ≤ N) : oddSqf M ⊆ oddSqf N := by
  intro x hx
  rw [mem_oddSqf_iff] at hx ⊢
  exact ⟨hx.1, hx.2.1.trans h, hx.2.2.1, hx.2.2.2⟩

lemma oddSqf_subset_Icc (N : ℕ) : oddSqf N ⊆ Finset.Icc 1 N := by
  intro x hx
  have h := mem_oddSqf_iff.mp hx
  exact Finset.mem_Icc.mpr ⟨h.1, h.2.1⟩

lemma oddSqf_subset_oddPos (N : ℕ) : oddSqf N ⊆ oddPos N := by
  intro x hx
  rw [mem_oddSqf_iff] at hx
  rw [mem_oddPos_iff]
  exact ⟨hx.1, hx.2.1, hx.2.2.1⟩

/-- Mean-square quadratic large sieve predicate on odd squarefree positive integers:
`∑_{m ∈ oddSqf M} ‖∑_{n ∈ oddSqf N} a n * (n / m)‖^2 ≤ B * ∑_{n ∈ oddSqf N} ‖a n‖^2`. -/
def QuadSieveBound (M N : ℕ) (B : ℝ) : Prop :=
  ∀ a : ℕ → ℂ,
    ∑ m ∈ oddSqf M, ‖∑ n ∈ oddSqf N, a n * (jacobiSym (n : ℤ) m : ℂ)‖ ^ 2 ≤
      B * ∑ n ∈ oddSqf N, ‖a n‖ ^ 2

/-- Bilinear quadratic large sieve predicate on odd squarefree positive integers. -/
def QuadBilinearBound (M N : ℕ) (B : ℝ) : Prop :=
  ∀ a b : ℕ → ℂ,
    ‖∑ m ∈ oddSqf M, ∑ n ∈ oddSqf N, b m * a n * (jacobiSym (n : ℤ) m : ℂ)‖ ^ 2 ≤
      B * (∑ m ∈ oddSqf M, ‖b m‖ ^ 2) * (∑ n ∈ oddSqf N, ‖a n‖ ^ 2)

lemma quadSieveBound_mono {M₁ M₂ N₁ N₂ : ℕ} {B₁ B₂ : ℝ}
    (hM : M₁ ≤ M₂) (hN : N₁ ≤ N₂) (hB : B₁ ≤ B₂)
    (h : QuadSieveBound M₂ N₂ B₁) : QuadSieveBound M₁ N₁ B₂ := by
  intro a
  let a' : ℕ → ℂ := fun n => if n ∈ oddSqf N₁ then a n else 0
  have h1 : ∑ m ∈ oddSqf M₁, ‖∑ n ∈ oddSqf N₁, a n * (jacobiSym (n : ℤ) m : ℂ)‖ ^ 2 ≤
      ∑ m ∈ oddSqf M₂, ‖∑ n ∈ oddSqf N₂, a' n * (jacobiSym (n : ℤ) m : ℂ)‖ ^ 2 := by
    have heq : ∀ m ∈ oddSqf M₁,
        ∑ n ∈ oddSqf N₁, a n * (jacobiSym (n : ℤ) m : ℂ) =
          ∑ n ∈ oddSqf N₂, a' n * (jacobiSym (n : ℤ) m : ℂ) := by
      intro m _
      symm
      rw [← Finset.sum_subset (oddSqf_subset_mono hN)]
      · apply Finset.sum_congr rfl; intro n hn; simp [a', hn]
      · intro n _ hn; simp [a', hn]
    calc ∑ m ∈ oddSqf M₁, ‖∑ n ∈ oddSqf N₁, a n * (jacobiSym (n : ℤ) m : ℂ)‖ ^ 2
        = ∑ m ∈ oddSqf M₁, ‖∑ n ∈ oddSqf N₂, a' n * (jacobiSym (n : ℤ) m : ℂ)‖ ^ 2 := by
          apply Finset.sum_congr rfl; intro m hm; rw [heq m hm]
      _ ≤ ∑ m ∈ oddSqf M₂, ‖∑ n ∈ oddSqf N₂, a' n * (jacobiSym (n : ℤ) m : ℂ)‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (oddSqf_subset_mono hM) (fun _ _ _ => sq_nonneg _)
  have ha' : ∑ n ∈ oddSqf N₂, ‖a' n‖ ^ 2 = ∑ n ∈ oddSqf N₁, ‖a n‖ ^ 2 := by
    rw [← Finset.sum_subset (oddSqf_subset_mono hN)]
    · apply Finset.sum_congr rfl; intro n hn; simp [a', hn]
    · intro n _ hn; simp [a', hn]
  have h2 := h a'
  rw [ha'] at h2
  have hnn : 0 ≤ ∑ n ∈ oddSqf N₁, ‖a n‖ ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right hB hnn))

/-- General complex Cauchy-Schwarz inequality on a Finset. -/
lemma norm_sum_mul_sq_le {ι : Type*} (s : Finset ι) (u v : ι → ℂ) :
    ‖∑ i ∈ s, u i * v i‖ ^ 2 ≤ (∑ i ∈ s, ‖u i‖ ^ 2) * (∑ i ∈ s, ‖v i‖ ^ 2) := by
  have h1 : ‖∑ i ∈ s, u i * v i‖ ≤ ∑ i ∈ s, ‖u i‖ * ‖v i‖ := by
    calc ‖∑ i ∈ s, u i * v i‖ ≤ ∑ i ∈ s, ‖u i * v i‖ := norm_sum_le _ _
      _ = ∑ i ∈ s, ‖u i‖ * ‖v i‖ := by
          apply Finset.sum_congr rfl; intro i _; exact norm_mul _ _
  have h2 : ‖∑ i ∈ s, u i * v i‖ ^ 2 ≤ (∑ i ∈ s, ‖u i‖ * ‖v i‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  exact h2.trans (Finset.sum_mul_sq_le_sq_mul_sq s (fun i => ‖u i‖) (fun i => ‖v i‖))

/-- General finite-matrix L2 duality principle:
the squared operator norm of `K` equals the squared operator norm of its conjugate transpose. -/
theorem matrix_l2_duality {ι κ : Type*} (S : Finset ι) (T : Finset κ)
    (K : ι → κ → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ a : κ → ℂ,
      ∑ i ∈ S, ‖∑ j ∈ T, a j * K i j‖ ^ 2 ≤ B * ∑ j ∈ T, ‖a j‖ ^ 2) :
    ∀ b : ι → ℂ,
      ∑ j ∈ T, ‖∑ i ∈ S, b i * starRingEnd ℂ (K i j)‖ ^ 2 ≤ B * ∑ i ∈ S, ‖b i‖ ^ 2 := by
  intro b
  set g : κ → ℂ := fun j => ∑ i ∈ S, b i * starRingEnd ℂ (K i j)
  set G : ℝ := ∑ j ∈ T, ‖g j‖ ^ 2
  by_cases hG0 : G = 0
  · rw [hG0]
    exact mul_nonneg hB (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hGpos : 0 < G := lt_of_le_of_ne (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Ne.symm hG0)
  let a : κ → ℂ := fun j => starRingEnd ℂ (g j)
  have hident : ((G : ℝ) : ℂ) = ∑ i ∈ S, b i * (∑ j ∈ T, a j * starRingEnd ℂ (K i j)) := by
    have h1 : ((G : ℝ) : ℂ) = ∑ j ∈ T, a j * g j := by
      dsimp only [G, a]
      rw [Complex.ofReal_sum]
      apply Finset.sum_congr rfl; intro j _
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [h1]
    calc ∑ j ∈ T, a j * ∑ i ∈ S, b i * starRingEnd ℂ (K i j)
        = ∑ j ∈ T, ∑ i ∈ S, b i * (a j * starRingEnd ℂ (K i j)) := by
          apply Finset.sum_congr rfl; intro j _
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
      _ = ∑ i ∈ S, ∑ j ∈ T, b i * (a j * starRingEnd ℂ (K i j)) := Finset.sum_comm
      _ = ∑ i ∈ S, b i * ∑ j ∈ T, a j * starRingEnd ℂ (K i j) := by
          apply Finset.sum_congr rfl; intro i _; rw [← Finset.mul_sum]
  have hnorm_G : G ^ 2 ≤ (∑ i ∈ S, ‖b i‖ ^ 2) *
      (∑ i ∈ S, ‖∑ j ∈ T, a j * starRingEnd ℂ (K i j)‖ ^ 2) := by
    have hGeq : G = ‖((G : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hGpos]
    rw [hGeq, hident]
    exact norm_sum_mul_sq_le S b (fun i => ∑ j ∈ T, a j * starRingEnd ℂ (K i j))
  have hconj : ∀ i ∈ S,
      ‖∑ j ∈ T, a j * starRingEnd ℂ (K i j)‖ = ‖∑ j ∈ T, g j * K i j‖ := by
    intro i _
    have hc : ∑ j ∈ T, a j * starRingEnd ℂ (K i j) =
        starRingEnd ℂ (∑ j ∈ T, g j * K i j) := by
      rw [map_sum]
      apply Finset.sum_congr rfl; intro j _
      rw [map_mul]
    rw [hc, Complex.norm_conj]
  have hsum_eq : ∑ i ∈ S, ‖∑ j ∈ T, a j * starRingEnd ℂ (K i j)‖ ^ 2 =
      ∑ i ∈ S, ‖∑ j ∈ T, g j * K i j‖ ^ 2 := by
    apply Finset.sum_congr rfl; intro i hi; rw [hconj i hi]
  rw [hsum_eq] at hnorm_G
  have hstep := h g
  have hG2 : G ^ 2 ≤ (∑ i ∈ S, ‖b i‖ ^ 2) * (B * G) :=
    hnorm_G.trans (mul_le_mul_of_nonneg_left hstep (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
  have hmul : G * G ≤ (B * ∑ i ∈ S, ‖b i‖ ^ 2) * G := by linarith [show G ^ 2 = G * G by ring]
  exact le_of_mul_le_mul_right hmul hGpos

/-- Equivalence between `QuadSieveBound` and `QuadBilinearBound`. -/
theorem quadSieveBound_iff_bilinear {M N : ℕ} {B : ℝ} (hB : 0 ≤ B) :
    QuadSieveBound M N B ↔ QuadBilinearBound M N B := by
  constructor
  · intro h a b
    have hrew : ∑ m ∈ oddSqf M, ∑ n ∈ oddSqf N, b m * a n * (jacobiSym (n : ℤ) m : ℂ) =
        ∑ m ∈ oddSqf M, b m * (∑ n ∈ oddSqf N, a n * (jacobiSym (n : ℤ) m : ℂ)) := by
      apply Finset.sum_congr rfl; intro m _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro n _; ring
    rw [hrew]
    have hcs := norm_sum_mul_sq_le (oddSqf M) b
      (fun m => ∑ n ∈ oddSqf N, a n * (jacobiSym (n : ℤ) m : ℂ))
    have h1 := h a
    have hb_nn : 0 ≤ ∑ m ∈ oddSqf M, ‖b m‖ ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    calc ‖∑ m ∈ oddSqf M, b m * ∑ n ∈ oddSqf N, a n * (jacobiSym (n : ℤ) m : ℂ)‖ ^ 2
        ≤ (∑ m ∈ oddSqf M, ‖b m‖ ^ 2) *
            ∑ m ∈ oddSqf M, ‖∑ n ∈ oddSqf N, a n * (jacobiSym (n : ℤ) m : ℂ)‖ ^ 2 := hcs
      _ ≤ (∑ m ∈ oddSqf M, ‖b m‖ ^ 2) * (B * ∑ n ∈ oddSqf N, ‖a n‖ ^ 2) :=
            mul_le_mul_of_nonneg_left h1 hb_nn
      _ = B * (∑ m ∈ oddSqf M, ‖b m‖ ^ 2) * (∑ n ∈ oddSqf N, ‖a n‖ ^ 2) := by ring
  · intro h a
    set s : ℕ → ℂ := fun m => ∑ n ∈ oddSqf N, a n * (jacobiSym (n : ℤ) m : ℂ)
    set S : ℝ := ∑ m ∈ oddSqf M, ‖s m‖ ^ 2
    by_cases hS0 : S = 0
    · rw [hS0]
      exact mul_nonneg hB (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    have hSpos : 0 < S := lt_of_le_of_ne (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Ne.symm hS0)
    let b : ℕ → ℂ := fun m => starRingEnd ℂ (s m)
    have hbil := h a b
    have hlhs : ∑ m ∈ oddSqf M, ∑ n ∈ oddSqf N, b m * a n * (jacobiSym (n : ℤ) m : ℂ) =
        ((S : ℝ) : ℂ) := by
      have h1 : ∑ m ∈ oddSqf M, ∑ n ∈ oddSqf N, b m * a n * (jacobiSym (n : ℤ) m : ℂ) =
          ∑ m ∈ oddSqf M, b m * s m := by
        apply Finset.sum_congr rfl; intro m _
        dsimp only [s]; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro n _; ring
      rw [h1]
      dsimp only [S, b]
      rw [Complex.ofReal_sum]
      apply Finset.sum_congr rfl; intro m _
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hb2 : ∑ m ∈ oddSqf M, ‖b m‖ ^ 2 = S := by
      dsimp only [S, b]
      apply Finset.sum_congr rfl; intro m _
      rw [Complex.norm_conj]
    rw [hlhs, hb2, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hSpos] at hbil
    have hmul : S * S ≤ (B * ∑ n ∈ oddSqf N, ‖a n‖ ^ 2) * S := by
      linarith [show S ^ 2 = S * S by ring]
    exact le_of_mul_le_mul_right hmul hSpos

/-- Quadratic reciprocity sign for odd natural numbers `m, n`, valid even when `gcd(m, n) > 1`
(since both Jacobi symbols vanish). -/
lemma jacobiSym_reciprocity_odd {m n : ℕ} (hm : Odd m) (hn : Odd n) :
    jacobiSym (n : ℤ) m =
      ((-1 : ℤ) ^ ((m / 2) * (n / 2))) * jacobiSym (m : ℤ) n := by
  have h1 := jacobiSym.quadratic_reciprocity hm hn
  -- `jacobiSym (n : ℤ) m = (-1)^(m/2 * (n/2)) * jacobiSym (m : ℤ) n`
  -- Check orientation of Mathlib's `jacobiSym.quadratic_reciprocity`:
  -- `jacobiSym m n = (-1)^(m/2 * (n/2)) * jacobiSym n m`
  have hsq : ((-1 : ℤ) ^ ((m / 2) * (n / 2))) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  calc jacobiSym (n : ℤ) m
      = 1 * jacobiSym (n : ℤ) m := (one_mul _).symm
    _ = (((-1 : ℤ) ^ ((m / 2) * (n / 2))) ^ 2) * jacobiSym (n : ℤ) m := by rw [hsq]
    _ = ((-1 : ℤ) ^ ((m / 2) * (n / 2))) *
          (((-1 : ℤ) ^ ((m / 2) * (n / 2))) * jacobiSym (n : ℤ) m) := by ring
    _ = ((-1 : ℤ) ^ ((m / 2) * (n / 2))) * jacobiSym (m : ℤ) n := by rw [← h1]

/-- For odd `m, n` in fixed residue classes mod 4, `jacobiSym n m = σ * jacobiSym m n`
where `σ = if m % 4 = 3 ∧ n % 4 = 3 then -1 else 1`. -/
lemma jacobiSym_reciprocity_mod4 {m n : ℕ} (hm : Odd m) (hn : Odd n) :
    jacobiSym (n : ℤ) m =
      (if m % 4 = 3 ∧ n % 4 = 3 then (-1 : ℤ) else 1) * jacobiSym (m : ℤ) n := by
  rw [jacobiSym_reciprocity_odd hm hn]
  congr 1
  have hm4 : m % 4 = 1 ∨ m % 4 = 3 := by rcases hm with ⟨k, rfl⟩; omega
  have hn4 : n % 4 = 1 ∨ n % 4 = 3 := by rcases hn with ⟨k, rfl⟩; omega
  rcases hm4 with hm1 | hm3 <;> rcases hn4 with hn1 | hn3
  · have hpar : Even ((m / 2) * (n / 2)) := by
      refine Even.mul_right ?_ _; exact Nat.even_iff.mpr (by omega)
    rw [ite_eq_right_iff.mpr (by omega), hpar.neg_one_pow]
  · have hpar : Even ((m / 2) * (n / 2)) := by
      refine Even.mul_right ?_ _; exact Nat.even_iff.mpr (by omega)
    rw [ite_eq_right_iff.mpr (by omega), hpar.neg_one_pow]
  · have hpar : Even ((m / 2) * (n / 2)) := by
      refine Even.mul_left ?_ _; exact Nat.even_iff.mpr (by omega)
    rw [ite_eq_right_iff.mpr (by omega), hpar.neg_one_pow]
  · have hpar : Odd ((m / 2) * (n / 2)) := by
      exact (Nat.odd_iff.mpr (by omega)).mul (Nat.odd_iff.mpr (by omega))
    rw [ite_eq_left_iff.mpr (fun h => (h ⟨hm3, hn3⟩).elim), hpar.neg_one_pow]

/-- Symmetry of `QuadSieveBound` under `M ↔ N` via quadratic reciprocity and matrix L2 duality,
losing at most a factor of 4 (from splitting `m, n` mod 4). -/
theorem quadSieveBound_symm {M N : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (h : QuadSieveBound N M B) : QuadSieveBound M N (4 * B) := by
  intro a
  set S1 := (oddSqf M).filter (fun m => m % 4 = 1)
  set S3 := (oddSqf M).filter (fun m => m % 4 = 3)
  set T1 := (oddSqf N).filter (fun n => n % 4 = 1)
  set T3 := (oddSqf N).filter (fun n => n % 4 = 3)
  have hSdisj : Disjoint S1 S3 := by
    rw [Finset.disjoint_left]
    intro m hm1 hm3
    simp only [S1, S3, Finset.mem_filter] at hm1 hm3
    omega
  have hSunion : oddSqf M = S1 ∪ S3 := by
    ext m
    simp only [S1, S3, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hm
      have hodd := (mem_oddSqf_iff.mp hm).2.2.1
      rcases hodd with ⟨k, rfl⟩
      by_cases h1 : (2 * k + 1) % 4 = 1
      · left; exact ⟨hm, h1⟩
      · right; exact ⟨hm, by omega⟩
    · rintro (⟨hm, _⟩ | ⟨hm, _⟩) <;> exact hm
  have hTdisj : Disjoint T1 T3 := by
    rw [Finset.disjoint_left]
    intro n hn1 hn3
    simp only [T1, T3, Finset.mem_filter] at hn1 hn3
    omega
  have hTunion : oddSqf N = T1 ∪ T3 := by
    ext n
    simp only [T1, T3, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hn
      have hodd := (mem_oddSqf_iff.mp hn).2.2.1
      rcases hodd with ⟨k, rfl⟩
      by_cases h1 : (2 * k + 1) % 4 = 1
      · left; exact ⟨hn, h1⟩
      · right; exact ⟨hn, by omega⟩
    · rintro (⟨hn, _⟩ | ⟨hn, _⟩) <;> exact hn
  have hblock : ∀ (S : Finset ℕ) (T : Finset ℕ),
      S ⊆ oddSqf M → T ⊆ oddSqf N →
      (∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧
        ∀ m ∈ S, ∀ n ∈ T, jacobiSym (n : ℤ) m = σ * jacobiSym (m : ℤ) n) →
      ∑ m ∈ S, ‖∑ n ∈ T, a n * (jacobiSym (n : ℤ) m : ℂ)‖ ^ 2 ≤
        B * ∑ n ∈ T, ‖a n‖ ^ 2 := by
    intro S T hS hT ⟨σ, hσ, hrec⟩
    have hdual := matrix_l2_duality T S (fun n m => (jacobiSym (m : ℤ) n : ℂ)) B hB (by
      intro c
      let c' : ℕ → ℂ := fun m => if m ∈ S then c m else 0
      have hc1 : ∑ n ∈ T, ‖∑ m ∈ S, c m * (jacobiSym (m : ℤ) n : ℂ)‖ ^ 2 ≤
          ∑ n ∈ oddSqf N, ‖∑ m ∈ oddSqf M, c' m * (jacobiSym (m : ℤ) n : ℂ)‖ ^ 2 := by
        have heq : ∀ n ∈ T, ∑ m ∈ S, c m * (jacobiSym (m : ℤ) n : ℂ) =
            ∑ m ∈ oddSqf M, c' m * (jacobiSym (m : ℤ) n : ℂ) := by
          intro n _
          symm
          rw [← Finset.sum_subset hS]
          · apply Finset.sum_congr rfl; intro m hm; simp [c', hm]
          · intro m _ hm; simp [c', hm]
        calc ∑ n ∈ T, ‖∑ m ∈ S, c m * (jacobiSym (m : ℤ) n : ℂ)‖ ^ 2
            = ∑ n ∈ T, ‖∑ m ∈ oddSqf M, c' m * (jacobiSym (m : ℤ) n : ℂ)‖ ^ 2 := by
              apply Finset.sum_congr rfl; intro n hn; rw [heq n hn]
          _ ≤ ∑ n ∈ oddSqf N, ‖∑ m ∈ oddSqf M, c' m * (jacobiSym (m : ℤ) n : ℂ)‖ ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg hT (fun _ _ _ => sq_nonneg _)
      have hc2 : ∑ m ∈ oddSqf M, ‖c' m‖ ^ 2 = ∑ m ∈ S, ‖c m‖ ^ 2 := by
        rw [← Finset.sum_subset hS]
        · apply Finset.sum_congr rfl; intro m hm; simp [c', hm]
        · intro m _ hm; simp [c', hm]
      have hh := h c'
      rw [hc2] at hh
      exact hc1.trans hh) a
    have hσ_norm : ‖(σ : ℂ)‖ = 1 := by
      rcases hσ with rfl | rfl <;> simp
    have hrew : ∑ m ∈ S, ‖∑ n ∈ T, a n * (jacobiSym (n : ℤ) m : ℂ)‖ ^ 2 =
        ∑ m ∈ S, ‖∑ n ∈ T, a n * starRingEnd ℂ (jacobiSym (m : ℤ) n : ℂ)‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro m hm
      have hinner : ∑ n ∈ T, a n * (jacobiSym (n : ℤ) m : ℂ) =
          (σ : ℂ) * ∑ n ∈ T, a n * starRingEnd ℂ (jacobiSym (m : ℤ) n : ℂ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro n hn
        rw [hrec m hm n hn, Int.cast_mul]
        have hconj : starRingEnd ℂ (jacobiSym (m : ℤ) n : ℂ) = (jacobiSym (m : ℤ) n : ℂ) := by
          simp
        rw [hconj]; ring
      rw [hinner, norm_mul, hσ_norm, one_mul]
    rw [hrew]
    exact hdual
  have h11 : ∑ m ∈ S1, ‖∑ n ∈ T1, a n * (jacobiSym (n : ℤ) m : ℂ)‖ ^ 2 ≤
      B * ∑ n ∈ T1, ‖a n‖ ^ 2 := by
    apply hblock S1 T1 (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    refine ⟨1, Or.inl rfl, fun m hm n hn => ?_⟩
    have hm' := Finset.mem_filter.mp hm
    have hn' := Finset.mem_filter.mp hn
    rw [jacobiSym_reciprocity_mod4 (mem_oddSqf_iff.mp hm'.1).2.2.1 (mem_oddSqf_iff.mp hn'.1).2.2.1]
    simp [hm'.2, hn'.2]
  have h13 : ∑ m ∈ S1, ‖∑ n ∈ T3, a n * (jacobiSym (n : ℤ) m : ℂ)‖ ^ 2 ≤
      B * ∑ n ∈ T3, ‖a n‖ ^ 2 := by
    apply hblock S1 T3 (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    refine ⟨1, Or.inl rfl, fun m hm n hn => ?_⟩
    have hm' := Finset.mem_filter.mp hm
    have hn' := Finset.mem_filter.mp hn
    rw [jacobiSym_reciprocity_mod4 (mem_oddSqf_iff.mp hm'.1).2.2.1 (mem_oddSqf_iff.mp hn'.1).2.2.1]
    simp [hm'.2, hn'.2]
  have h31 : ∑ m ∈ S3, ‖∑ n ∈ T1, a n * (jacobiSym (n : ℤ) m : ℂ)‖ ^ 2 ≤
      B * ∑ n ∈ T1, ‖a n‖ ^ 2 := by
    apply hblock S3 T1 (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    refine ⟨1, Or.inl rfl, fun m hm n hn => ?_⟩
    have hm' := Finset.mem_filter.mp hm
    have hn' := Finset.mem_filter.mp hn
    rw [jacobiSym_reciprocity_mod4 (mem_oddSqf_iff.mp hm'.1).2.2.1 (mem_oddSqf_iff.mp hn'.1).2.2.1]
    simp [hm'.2, hn'.2]
  have h33 : ∑ m ∈ S3, ‖∑ n ∈ T3, a n * (jacobiSym (n : ℤ) m : ℂ)‖ ^ 2 ≤
      B * ∑ n ∈ T3, ‖a n‖ ^ 2 := by
    apply hblock S3 T3 (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    refine ⟨-1, Or.inr rfl, fun m hm n hn => ?_⟩
    have hm' := Finset.mem_filter.mp hm
    have hn' := Finset.mem_filter.mp hn
    rw [jacobiSym_reciprocity_mod4 (mem_oddSqf_iff.mp hm'.1).2.2.1 (mem_oddSqf_iff.mp hn'.1).2.2.1]
    simp [hm'.2, hn'.2]
  have hnorm_add2 : ∀ x y : ℂ, ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
    intro x y
    have htri : ‖x + y‖ ≤ ‖x‖ + ‖y‖ := norm_add_le x y
    have hsq : ‖x + y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
  have hsplit_m : ∀ S : Finset ℕ,
      ∑ m ∈ S, ‖∑ n ∈ oddSqf N, a n * (jacobiSym (n : ℤ) m : ℂ)‖ ^ 2 ≤
        2 * ∑ m ∈ S, ‖∑ n ∈ T1, a n * (jacobiSym (n : ℤ) m : ℂ)‖ ^ 2 +
        2 * ∑ m ∈ S, ‖∑ n ∈ T3, a n * (jacobiSym (n : ℤ) m : ℂ)‖ ^ 2 := by
    intro S
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro m _
    rw [hTunion, Finset.sum_union hTdisj]
    exact hnorm_add2 _ _
  have hTnorm : ∑ n ∈ oddSqf N, ‖a n‖ ^ 2 =
      (∑ n ∈ T1, ‖a n‖ ^ 2) + (∑ n ∈ T3, ‖a n‖ ^ 2) := by
    rw [hTunion, Finset.sum_union hTdisj]
  rw [hSunion, Finset.sum_union hSdisj, hTnorm]
  linarith [hsplit_m S1, hsplit_m S3]

/-- For any odd squarefree `m ≥ 1`, `jacobiDirichletChar m` is a primitive Dirichlet character mod `m`. -/
theorem jacobiDirichletChar_isPrimitive {m : ℕ} [NeZero m]
    (hodd : Odd m) (hsqf : Squarefree m) :
    (jacobiDirichletChar m).IsPrimitive := by
  rw [DirichletCharacter.isPrimitive_def]
  have hm_pos : 0 < m := NeZero.pos m
  have hdvd : (jacobiDirichletChar m).conductor ∣ m :=
    DirichletCharacter.conductor_dvd_level _
  have hle : (jacobiDirichletChar m).conductor ≤ m := Nat.le_of_dvd hm_pos hdvd
  by_contra hne
  have hlt : (jacobiDirichletChar m).conductor < m := lt_of_le_of_ne hle hne
  set d := (jacobiDirichletChar m).conductor
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hm_pos
  have hmul_dm : d * (m / d) = m := Nat.mul_div_cancel' hdvd
  have hquot_ne1 : m / d ≠ 1 := by
    intro h1; rw [h1, mul_one] at hmul_dm; exact hne hmul_dm
  obtain ⟨p, hp, hp_dvd_q⟩ := Nat.exists_prime_and_dvd hquot_ne1
  have hp_dvd_m : p ∣ m := hp_dvd_q.trans (Nat.div_dvd_of_dvd hdvd)
  have hp_ndvd_d : ¬ p ∣ d := by
    intro hpd
    have hp2 : p * p ∣ m := by
      rcases hpd with ⟨k₁, hk₁⟩
      rcases hp_dvd_q with ⟨k₂, hk₂⟩
      refine ⟨k₁ * k₂, ?_⟩
      have hmul : d * (m / d) = m := Nat.mul_div_cancel' hdvd
      rw [hk₂, hk₁] at hmul
      linarith
    exact hp.not_isUnit (hsqf p hp2)
  have hp_ne2 : p ≠ 2 := by
    intro h2; subst h2
    rcases hp_dvd_m with ⟨k, rfl⟩
    rcases hodd with ⟨t, ht⟩
    omega
  set m₂ := m / p
  have hm_eq : m = p * m₂ := (Nat.mul_div_cancel' hp_dvd_m).symm
  have hd_dvd_m₂ : d ∣ m₂ := by
    have hcop_pd : Nat.Coprime p d := hp.coprime_iff_not_dvd.mpr hp_ndvd_d
    have h1 : d ∣ p * m₂ := by rwa [← hm_eq]
    exact hcop_pd.symm.dvd_of_dvd_mul_left h1
  have hcop_pm₂ : Nat.Coprime p m₂ := by
    apply hp.coprime_iff_not_dvd.mpr
    intro hp_m₂
    have hp2 : p * p ∣ m := by
      rcases hp_m₂ with ⟨k, hk⟩
      exact ⟨k, by rw [hm_eq, hk]; ring⟩
    exact hp.not_isUnit (hsqf p hp2)
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨u, hu⟩ := quadraticChar_exists_neg_one (F := ZMod p)
    (by rw [ZMod.ringChar_zmod_n]; exact hp_ne2)
  set a₀ : ℤ := (u.val : ℤ)
  have ha₀ : legendreSym p a₀ = -1 := by
    change quadraticChar (ZMod p) ((u.val : ℤ) : ZMod p) = -1
    simpa [Int.cast_natCast, ZMod.natCast_zmod_val] using hu
  set r₁ : ℕ := (a₀ % p).toNat
  have hr₁_eq : (r₁ : ℤ) ≡ a₀ [ZMOD (p : ℤ)] := by
    have hnn : 0 ≤ a₀ % p := Int.emod_nonneg a₀ (by exact_mod_cast hp.ne_zero)
    dsimp only [r₁]
    rw [Int.toNat_of_nonneg hnn]
    exact Int.mod_modEq a₀ p
  obtain ⟨x, hx1, hx2⟩ := Nat.chineseRemainder hcop_pm₂ r₁ 1
  have hjac_p : jacobiSym (x : ℤ) p = -1 := by
    have hx_mod_p : (x : ℤ) % (p : ℤ) = a₀ % (p : ℤ) :=
      (Int.natCast_modEq_iff.mpr hx1).trans hr₁_eq
    rw [jacobiSym.mod_left' hx_mod_p, ← jacobiSym.legendreSym.to_jacobiSym]
    exact ha₀
  have hjac_m₂ : jacobiSym (x : ℤ) m₂ = 1 := by
    have hx_mod_m₂ : (x : ℤ) % (m₂ : ℤ) = (1 : ℤ) % (m₂ : ℤ) :=
      Int.natCast_modEq_iff.mpr hx2
    rw [jacobiSym.mod_left' hx_mod_m₂, jacobiSym.one_left]
  have hm₂_pos : 0 < m₂ := Nat.div_pos (Nat.le_of_dvd hm_pos hp_dvd_m) hp.pos
  have : NeZero m₂ := ⟨hm₂_pos.ne'⟩
  have hjac_m : jacobiSym (x : ℤ) m = -1 := by
    rw [hm_eq, jacobiSym.mul_right, hjac_p, hjac_m₂, mul_one]
  -- On the other hand, `jacobiDirichletChar m` factors through `d`, and `x ≡ 1 [MOD d]`,
  -- and `IsCoprime x m`, so `(jacobiDirichletChar m) x = 1`.
  have hcop_xm : Nat.Coprime x m := by
    by_contra hnc
    have h0 : jacobiSym (x : ℤ) m = 0 := by
      rw [jacobiSym.eq_zero_iff]
      refine ⟨hm_pos.ne', ?_⟩
      intro hcop
      apply hnc
      simpa [Int.gcd_def, Int.natAbs_natCast] using hcop
    omega
  have hx_mod_d : x ≡ 1 [MOD d] := hx2.of_dvd hd_dvd_m₂
  have hx_zmod_d : (x : ZMod d) = (1 : ZMod d) := by
    simpa using (ZMod.natCast_eq_natCast_iff x 1 d).mpr hx_mod_d
  have hfac : (jacobiDirichletChar m).FactorsThrough d :=
    DirichletCharacter.factorsThrough_conductor _
  rcases hfac with ⟨hdvd', ψ, hψ⟩
  have hval_one : jacobiDirichletChar m (x : ZMod m) = 1 := by
    rw [hψ]
    have hunit : IsUnit (x : ZMod m) := (ZMod.isUnit_iff_coprime x m).mpr hcop_xm
    rcases hunit with ⟨u, hu⟩
    rw [← hu, DirichletCharacter.changeLevel_eq_cast_of_dvd ψ hdvd' u]
    have hcast : (u : ZMod m).cast = (1 : ZMod d) := by
      rw [← ZMod.castHom_apply (h := hdvd') (R := ZMod d), hu, map_natCast]
      exact hx_zmod_d
    rw [hcast, map_one]
  rw [jacobiDirichletChar_natCast, hjac_m] at hval_one
  norm_num at hval_one

private lemma single_jacobi_le_prim_sum {q N : ℕ} (hq_pos : 0 < q)
    (hodd : Odd q) (hsqf : Squarefree q) (a' : ℕ → ℂ) :
    ‖∑ n ∈ Finset.Icc 1 N, a' n * (jacobiSym (n : ℤ) q : ℂ)‖ ^ 2 ≤
      ((q : ℝ) / (Nat.totient q : ℝ)) *
        (letI : DecidablePred (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive) := Classical.decPred _;
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive),
          ‖∑ n ∈ Finset.Icc 1 N, a' n * χ (n : ZMod q)‖ ^ 2) := by
  have : NeZero q := ⟨hq_pos.ne'⟩
  have hprim : (jacobiDirichletChar q).IsPrimitive :=
    jacobiDirichletChar_isPrimitive hodd hsqf
  have hratio_ge1 : (1 : ℝ) ≤ (q : ℝ) / (Nat.totient q : ℝ) := by
    have hphi_pos : (0 : ℝ) < (Nat.totient q : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq_pos
    rw [one_le_div hphi_pos]
    exact_mod_cast Nat.totient_le q
  have hrew : ∑ n ∈ Finset.Icc 1 N, a' n * (jacobiSym (n : ℤ) q : ℂ) =
      ∑ n ∈ Finset.Icc 1 N, a' n * jacobiDirichletChar q (n : ZMod q) := by
    apply Finset.sum_congr rfl; intro n _; rw [jacobiDirichletChar_natCast]
  rw [hrew]
  let : DecidablePred (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive) := Classical.decPred _
  have hmem : jacobiDirichletChar q ∈
      (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hprim⟩
  have hsingle : ‖∑ n ∈ Finset.Icc 1 N, a' n * jacobiDirichletChar q (n : ZMod q)‖ ^ 2 ≤
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive),
        ‖∑ n ∈ Finset.Icc 1 N, a' n * χ (n : ZMod q)‖ ^ 2 :=
    Finset.single_le_sum
      (f := fun χ : DirichletCharacter ℂ q => ‖∑ n ∈ Finset.Icc 1 N, a' n * χ (n : ZMod q)‖ ^ 2)
      (fun _ _ => sq_nonneg _) hmem
  have hsum_nn : 0 ≤ ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
      (fun χ => χ.IsPrimitive), ‖∑ n ∈ Finset.Icc 1 N, a' n * χ (n : ZMod q)‖ ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  calc ‖∑ n ∈ Finset.Icc 1 N, a' n * jacobiDirichletChar q (n : ZMod q)‖ ^ 2
      ≤ 1 * ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive),
          ‖∑ n ∈ Finset.Icc 1 N, a' n * χ (n : ZMod q)‖ ^ 2 := by rw [one_mul]; exact hsingle
    _ ≤ ((q : ℝ) / (Nat.totient q : ℝ)) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive),
          ‖∑ n ∈ Finset.Icc 1 N, a' n * χ (n : ZMod q)‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hratio_ge1 hsum_nn

/-- Base quadratic large sieve bound from `LargeSieve.multiplicative_large_sieve`:
`QuadSieveBound M N (4 * N + 4 * M^2 + 4)`. -/
theorem quadSieveBound_largeSieve {M N : ℕ} (hM : 1 ≤ M) :
    QuadSieveBound M N (4 * (N : ℝ) + 4 * (M : ℝ) ^ 2 + 4) := by
  intro a
  let a' : ℕ → ℂ := fun n => if n ∈ oddSqf N then a n else 0
  have hls := multiplicative_large_sieve hM 0 N a'
  have hIcc_eq : Finset.Icc (0 + 1) (0 + N) = Finset.Icc 1 N := by simp
  rw [hIcc_eq] at hls
  have hsum_a' : ∑ n ∈ Finset.Icc 1 N, ‖a' n‖ ^ 2 = ∑ n ∈ oddSqf N, ‖a n‖ ^ 2 := by
    rw [← Finset.sum_subset (oddSqf_subset_Icc N)]
    · apply Finset.sum_congr rfl; intro n hn; simp [a', hn]
    · intro n _ hn; simp [a', hn]
  rw [hsum_a'] at hls
  have hinner_eq : ∀ q : ℕ,
      ∑ n ∈ oddSqf N, a n * (jacobiSym (n : ℤ) q : ℂ) =
        ∑ n ∈ Finset.Icc 1 N, a' n * (jacobiSym (n : ℤ) q : ℂ) := by
    intro q
    symm
    rw [← Finset.sum_subset (oddSqf_subset_Icc N)]
    · apply Finset.sum_congr rfl; intro n hn; simp [a', hn]
    · intro n _ hn; simp [a', hn]
  have hstep1 : ∑ m ∈ oddSqf M, ‖∑ n ∈ oddSqf N, a n * (jacobiSym (n : ℤ) m : ℂ)‖ ^ 2 ≤
      ∑ q ∈ Finset.Icc 1 M, ((q : ℝ) / (Nat.totient q : ℝ)) *
        (letI : DecidablePred (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive) := Classical.decPred _;
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive),
          ‖∑ n ∈ Finset.Icc 1 N, a' n * χ (n : ZMod q)‖ ^ 2) := by
    calc ∑ m ∈ oddSqf M, ‖∑ n ∈ oddSqf N, a n * (jacobiSym (n : ℤ) m : ℂ)‖ ^ 2
        ≤ ∑ q ∈ oddSqf M, ((q : ℝ) / (Nat.totient q : ℝ)) *
            (letI : DecidablePred (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive) := Classical.decPred _;
            ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive),
              ‖∑ n ∈ Finset.Icc 1 N, a' n * χ (n : ZMod q)‖ ^ 2) := by
          apply Finset.sum_le_sum
          intro q hq
          have hq' := mem_oddSqf_iff.mp hq
          rw [hinner_eq q]
          exact single_jacobi_le_prim_sum (by omega) hq'.2.2.1 hq'.2.2.2 a'
      _ ≤ ∑ q ∈ Finset.Icc 1 M, ((q : ℝ) / (Nat.totient q : ℝ)) *
            (letI : DecidablePred (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive) := Classical.decPred _;
            ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive),
              ‖∑ n ∈ Finset.Icc 1 N, a' n * χ (n : ZMod q)‖ ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg (oddSqf_subset_Icc M) (fun q _ _ =>
            mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
              (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
  exact hstep1.trans hls

/-- Dual base quadratic large sieve bound (`ξ₀ = 2`):
for all `M, N ≥ 1`, `QuadSieveBound M N (48 * (M + N^2))`. -/
theorem quadSieveBound_base_xi2 {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) :
    QuadSieveBound M N (48 * ((M : ℝ) + (N : ℝ) ^ (2 : ℝ))) := by
  have h1 := quadSieveBound_largeSieve (M := N) (N := M) hN
  have h2 := quadSieveBound_symm (by positivity) h1
  refine quadSieveBound_mono le_rfl le_rfl ?_ h2
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN2 : (N : ℝ) ^ (2 : ℝ) = (N : ℝ) ^ (2 : ℕ) := Real.rpow_two (N : ℝ)
  rw [hN2]
  nlinarith

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
