import Conjectures.Goldbach.Maynard2019LargeBaseRestrictedDigits57over80.ThreeCore

namespace LargeBaseDigits.Sieving

open scoped BigOperators
open Finset Filter Maynard2019PrimesMissingDecimalDigit

section Term4BadSlots

lemma term4_diag_slot_le (cfg : Profile) {k M D_max z : ℕ} {B_pair : ℝ}
    (hz20 : ((cfg.radix ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 20) ≤ (z : ℝ))
    (T_bad : Finset (ℕ × ℕ × ℕ)) (termVal : ℕ × ℕ × ℕ → ℝ)
    (htv : ∀ t ∈ T_bad, termVal t ≤
      ∑ m ∈ siftSet (cfg.radix ^ k) (t.1 * t.2.1 * t.2.2) z, |cfg.weight k (t.1 * t.2.1 * t.2.2 * m)|)
    (hB_pair : ∑ j ∈ (Finset.range M).filter (fun j => z ≤ bucketEdge (cfg.radix ^ k) M j),
      ∑ x ∈ primeBucket (cfg.radix ^ k) M j, ∑ y ∈ primeBucket (cfg.radix ^ k) M j,
        (if x * y ≤ D_max then ∑ m ∈ siftSet (cfg.radix ^ k) (x * y) z, |cfg.weight k (x * y * m)| else 0) ≤ B_pair)
    (π₁ π₂ π₃ : ℕ × ℕ × ℕ → ℕ)
    (hπ : ∀ t ∈ T_bad, π₁ t * π₂ t * π₃ t = t.1 * t.2.1 * t.2.2 ∧
      π₁ t ∈ primeIco z (cfg.radix ^ k) ∧ π₂ t ∈ primeIco z (cfg.radix ^ k) ∧ π₃ t ∈ primeIco z (cfg.radix ^ k))
    (hπ_inj : Set.InjOn (fun t : ℕ × ℕ × ℕ => (π₁ t, π₂ t, π₃ t)) (T_bad : Set _)) :
    ∑ t ∈ T_bad.filter (fun t => ∃ j ∈ Finset.range M,
        z ≤ bucketEdge (cfg.radix ^ k) M j ∧ π₁ t ∈ primeBucket (cfg.radix ^ k) M j ∧ π₂ t ∈ primeBucket (cfg.radix ^ k) M j ∧
        π₁ t * π₂ t ≤ D_max), termVal t ≤ 20 * B_pair := by
  classical
  set P := primeIco z (cfg.radix ^ k)
  have hP_spec : ∀ p ∈ P, p.Prime ∧ z ≤ p := fun p hp =>
    ⟨(Finset.mem_filter.mp hp).2, (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1⟩
  set F := T_bad.filter (fun t => ∃ j ∈ Finset.range M,
    z ≤ bucketEdge (cfg.radix ^ k) M j ∧ π₁ t ∈ primeBucket (cfg.radix ^ k) M j ∧ π₂ t ∈ primeBucket (cfg.radix ^ k) M j ∧
    π₁ t * π₂ t ≤ D_max)
  have h1 : ∑ t ∈ F, termVal t ≤
      ∑ j ∈ (Finset.range M).filter (fun j => z ≤ bucketEdge (cfg.radix ^ k) M j),
        ∑ a ∈ primeBucket (cfg.radix ^ k) M j, ∑ b ∈ primeBucket (cfg.radix ^ k) M j,
          (if a * b ≤ D_max then ∑ c ∈ P, ∑ m ∈ siftSet (cfg.radix ^ k) (a * b * c) z,
            |cfg.weight k (a * b * c * m)| else 0) := by
    set S_rhs := ((Finset.range M).filter (fun j => z ≤ bucketEdge (cfg.radix ^ k) M j)).sigma (fun j =>
      (primeBucket (cfg.radix ^ k) M j).sigma (fun a =>
        ((primeBucket (cfg.radix ^ k) M j).filter (fun b => a * b ≤ D_max)).sigma (fun b => P)))
    have hrhs : ∑ j ∈ (Finset.range M).filter (fun j => z ≤ bucketEdge (cfg.radix ^ k) M j),
          ∑ a ∈ primeBucket (cfg.radix ^ k) M j, ∑ b ∈ primeBucket (cfg.radix ^ k) M j,
            (if a * b ≤ D_max then ∑ c ∈ P, ∑ m ∈ siftSet (cfg.radix ^ k) (a * b * c) z,
              |cfg.weight k (a * b * c * m)| else 0) =
        ∑ y ∈ S_rhs, ∑ m ∈ siftSet (cfg.radix ^ k) (y.2.1 * y.2.2.1 * y.2.2.2) z,
          |cfg.weight k (y.2.1 * y.2.2.1 * y.2.2.2 * m)| := by
      dsimp only [S_rhs]
      rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_sigma, Finset.sum_filter]
    rw [hrhs]
    let ψ : ℕ × ℕ × ℕ → (Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, ℕ) := fun t =>
      ⟨if h : ∃ j ∈ Finset.range M, z ≤ bucketEdge (cfg.radix ^ k) M j ∧ π₁ t ∈ primeBucket (cfg.radix ^ k) M j ∧
          π₂ t ∈ primeBucket (cfg.radix ^ k) M j ∧ π₁ t * π₂ t ≤ D_max then Classical.choose h else 0,
        π₁ t, π₂ t, π₃ t⟩
    have hψ_mem : ∀ t ∈ F, ψ t ∈ S_rhs := by
      intro t ht
      have ht' := Finset.mem_filter.mp ht
      have hπt := hπ t ht'.1
      have hspec := Classical.choose_spec ht'.2
      dsimp only [ψ]; simp only [ht'.2, ↓reduceDIte]
      exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨hspec.1, hspec.2.1⟩,
        Finset.mem_sigma.mpr ⟨hspec.2.2.1,
          Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨hspec.2.2.2.1, hspec.2.2.2.2⟩, hπt.2.2.2⟩⟩⟩
    have hψ_inj : Set.InjOn ψ (F : Set _) := by
      intro t₁ h₁ t₂ h₂ heq
      dsimp only [ψ] at heq
      have heq1 := eq_of_heq (Sigma.mk.inj heq).2
      have e1 : π₁ t₁ = π₁ t₂ := congrArg Sigma.fst heq1
      have heq2 := eq_of_heq (Sigma.mk.inj heq1).2
      have e2 : π₂ t₁ = π₂ t₂ := congrArg Sigma.fst heq2
      have e3 : π₃ t₁ = π₃ t₂ := eq_of_heq (Sigma.mk.inj heq2).2
      exact hπ_inj (Finset.mem_filter.mp h₁).1 (Finset.mem_filter.mp h₂).1 (by dsimp only; rw [e1, e2, e3])
    calc ∑ t ∈ F, termVal t
        ≤ ∑ t ∈ F, ∑ m ∈ siftSet (cfg.radix ^ k) (π₁ t * π₂ t * π₃ t) z,
            |cfg.weight k (π₁ t * π₂ t * π₃ t * m)| := by
          refine Finset.sum_le_sum fun t ht => ?_
          have ht_bad := (Finset.mem_filter.mp ht).1
          rw [(hπ t ht_bad).1]; exact htv t ht_bad
      _ = ∑ y ∈ F.image ψ, ∑ m ∈ siftSet (cfg.radix ^ k) (y.2.1 * y.2.2.1 * y.2.2.2) z,
            |cfg.weight k (y.2.1 * y.2.2.1 * y.2.2.2 * m)| := by
          rw [Finset.sum_image (fun a ha b hb h => hψ_inj ha hb h)]
      _ ≤ ∑ y ∈ S_rhs, ∑ m ∈ siftSet (cfg.radix ^ k) (y.2.1 * y.2.2.1 * y.2.2.2) z,
            |cfg.weight k (y.2.1 * y.2.2.1 * y.2.2.2 * m)| :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hψ_mem)
            fun _ _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine h1.trans ?_
  have h2 : ∑ j ∈ (Finset.range M).filter (fun j => z ≤ bucketEdge (cfg.radix ^ k) M j),
        ∑ a ∈ primeBucket (cfg.radix ^ k) M j, ∑ b ∈ primeBucket (cfg.radix ^ k) M j,
          (if a * b ≤ D_max then ∑ c ∈ P, ∑ m ∈ siftSet (cfg.radix ^ k) (a * b * c) z,
            |cfg.weight k (a * b * c * m)| else 0) ≤
      20 * ∑ j ∈ (Finset.range M).filter (fun j => z ≤ bucketEdge (cfg.radix ^ k) M j),
        ∑ a ∈ primeBucket (cfg.radix ^ k) M j, ∑ b ∈ primeBucket (cfg.radix ^ k) M j,
          (if a * b ≤ D_max then ∑ m ∈ siftSet (cfg.radix ^ k) (a * b) z,
            |cfg.weight k (a * b * m)| else 0) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun a ha => ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun b hb => ?_
    split_ifs
    · exact collapse_1prime_sift_le cfg (Nat.mul_pos (mem_primeBucket.mp ha).2.2.one_le (mem_primeBucket.mp hb).2.2.one_le)
        hz20 P hP_spec (cfg.weight k)
    · norm_num
  exact h2.trans (mul_le_mul_of_nonneg_left hB_pair (by norm_num))

lemma term4_str1_slot_le (cfg : Profile) {k D_max z : ℕ} {B_strip lo hi : ℝ}
    (hz20 : ((cfg.radix ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 20) ≤ (z : ℝ))
    (T_bad : Finset (ℕ × ℕ × ℕ)) (termVal : ℕ × ℕ × ℕ → ℝ)
    (htv : ∀ t ∈ T_bad, termVal t ≤
      ∑ m ∈ siftSet (cfg.radix ^ k) (t.1 * t.2.1 * t.2.2) z, |cfg.weight k (t.1 * t.2.1 * t.2.2 * m)|)
    (hstrip : ∑ a ∈ (primeIco z (cfg.radix ^ k)).filter (fun a => a ≤ D_max ∧ lo ≤ (a : ℝ) ∧ (a : ℝ) ≤ hi),
      ∑ m ∈ siftSet (cfg.radix ^ k) a z, |cfg.weight k (a * m)| ≤ B_strip)
    (π₁ π₂ π₃ : ℕ × ℕ × ℕ → ℕ)
    (hπ : ∀ t ∈ T_bad, π₁ t * π₂ t * π₃ t = t.1 * t.2.1 * t.2.2 ∧
      π₁ t ∈ primeIco z (cfg.radix ^ k) ∧ π₂ t ∈ primeIco z (cfg.radix ^ k) ∧ π₃ t ∈ primeIco z (cfg.radix ^ k))
    (hπ_inj : Set.InjOn (fun t : ℕ × ℕ × ℕ => (π₁ t, π₂ t, π₃ t)) (T_bad : Set _)) :
    ∑ t ∈ T_bad.filter (fun t => π₁ t ≤ D_max ∧ lo ≤ (π₁ t : ℝ) ∧ (π₁ t : ℝ) ≤ hi),
      termVal t ≤ 400 * B_strip := by
  classical
  set P := primeIco z (cfg.radix ^ k)
  have hP_spec : ∀ p ∈ P, p.Prime ∧ z ≤ p := fun p hp =>
    ⟨(Finset.mem_filter.mp hp).2, (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1⟩
  set F := T_bad.filter (fun t => π₁ t ≤ D_max ∧ lo ≤ (π₁ t : ℝ) ∧ (π₁ t : ℝ) ≤ hi)
  set S_rhs := (P.filter (fun a => a ≤ D_max ∧ lo ≤ (a : ℝ) ∧ (a : ℝ) ≤ hi) ×ˢ P) ×ˢ P
  have h1 : ∑ t ∈ F, termVal t ≤
      ∑ a ∈ P.filter (fun a => a ≤ D_max ∧ lo ≤ (a : ℝ) ∧ (a : ℝ) ≤ hi),
        ∑ b ∈ P, ∑ c ∈ P, ∑ m ∈ siftSet (cfg.radix ^ k) (a * b * c) z, |cfg.weight k (a * b * c * m)| := by
    have hrhs : ∑ a ∈ P.filter (fun a => a ≤ D_max ∧ lo ≤ (a : ℝ) ∧ (a : ℝ) ≤ hi),
          ∑ b ∈ P, ∑ c ∈ P, ∑ m ∈ siftSet (cfg.radix ^ k) (a * b * c) z, |cfg.weight k (a * b * c * m)| =
        ∑ y ∈ S_rhs, ∑ m ∈ siftSet (cfg.radix ^ k) (y.1.1 * y.1.2 * y.2) z, |cfg.weight k (y.1.1 * y.1.2 * y.2 * m)| := by
      dsimp only [S_rhs]; rw [Finset.sum_product, Finset.sum_product]
    rw [hrhs]
    have hinj : Set.InjOn (fun t : ℕ × ℕ × ℕ => ((π₁ t, π₂ t), π₃ t)) (F : Set _) := by
      intro t₁ h₁ t₂ h₂ heq
      rcases Prod.mk.inj heq with ⟨h12, e3⟩; rcases Prod.mk.inj h12 with ⟨e1, e2⟩
      exact hπ_inj (Finset.mem_filter.mp h₁).1 (Finset.mem_filter.mp h₂).1 (by dsimp only; rw [e1, e2, e3])
    have hsub : F.image (fun t => ((π₁ t, π₂ t), π₃ t)) ⊆ S_rhs := by
      intro y hy; rcases Finset.mem_image.mp hy with ⟨t, ht, rfl⟩
      have ht' := Finset.mem_filter.mp ht; have hπt := hπ t ht'.1
      exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hπt.2.1, ht'.2⟩, hπt.2.2.1⟩, hπt.2.2.2⟩
    calc ∑ t ∈ F, termVal t
        ≤ ∑ t ∈ F, ∑ m ∈ siftSet (cfg.radix ^ k) (π₁ t * π₂ t * π₃ t) z,
            |cfg.weight k (π₁ t * π₂ t * π₃ t * m)| := by
          refine Finset.sum_le_sum fun t ht => ?_
          have ht_bad := (Finset.mem_filter.mp ht).1
          rw [(hπ t ht_bad).1]; exact htv t ht_bad
      _ = ∑ y ∈ F.image (fun t => ((π₁ t, π₂ t), π₃ t)),
            ∑ m ∈ siftSet (cfg.radix ^ k) (y.1.1 * y.1.2 * y.2) z, |cfg.weight k (y.1.1 * y.1.2 * y.2 * m)| := by
          rw [Finset.sum_image (fun a ha b hb h => hinj ha hb h)]
      _ ≤ ∑ y ∈ S_rhs, ∑ m ∈ siftSet (cfg.radix ^ k) (y.1.1 * y.1.2 * y.2) z,
            |cfg.weight k (y.1.1 * y.1.2 * y.2 * m)| :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine h1.trans ?_
  have h2 : ∑ a ∈ P.filter (fun a => a ≤ D_max ∧ lo ≤ (a : ℝ) ∧ (a : ℝ) ≤ hi),
        ∑ b ∈ P, ∑ c ∈ P, ∑ m ∈ siftSet (cfg.radix ^ k) (a * b * c) z, |cfg.weight k (a * b * c * m)| ≤
      400 * ∑ a ∈ P.filter (fun a => a ≤ D_max ∧ lo ≤ (a : ℝ) ∧ (a : ℝ) ≤ hi),
        ∑ m ∈ siftSet (cfg.radix ^ k) a z, |cfg.weight k (a * m)| := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun a ha =>
      collapse_2primes_sift_le cfg (hP_spec a (Finset.mem_filter.mp ha).1).1.one_le hz20 P P hP_spec hP_spec _
  exact h2.trans (mul_le_mul_of_nonneg_left hstrip (by norm_num))

lemma term4_str2_slot_le (cfg : Profile) {k D_max z : ℕ} {B_strip : ℝ} (lo hi : ℕ → ℝ)
    (hz20 : ((cfg.radix ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 20) ≤ (z : ℝ))
    (T_bad : Finset (ℕ × ℕ × ℕ)) (termVal : ℕ × ℕ × ℕ → ℝ)
    (htv : ∀ t ∈ T_bad, termVal t ≤
      ∑ m ∈ siftSet (cfg.radix ^ k) (t.1 * t.2.1 * t.2.2) z, |cfg.weight k (t.1 * t.2.1 * t.2.2 * m)|)
    (hstrip : ∑ a ∈ primeIco z (cfg.radix ^ k),
      ∑ b ∈ (primeIco z (cfg.radix ^ k)).filter (fun b => a * b ≤ D_max ∧ lo a ≤ (b : ℝ) ∧ (b : ℝ) ≤ hi a),
        ∑ m ∈ siftSet (cfg.radix ^ k) (a * b) z, |cfg.weight k (a * b * m)| ≤ B_strip)
    (π₁ π₂ π₃ : ℕ × ℕ × ℕ → ℕ)
    (hπ : ∀ t ∈ T_bad, π₁ t * π₂ t * π₃ t = t.1 * t.2.1 * t.2.2 ∧
      π₁ t ∈ primeIco z (cfg.radix ^ k) ∧ π₂ t ∈ primeIco z (cfg.radix ^ k) ∧ π₃ t ∈ primeIco z (cfg.radix ^ k))
    (hπ_inj : Set.InjOn (fun t : ℕ × ℕ × ℕ => (π₁ t, π₂ t, π₃ t)) (T_bad : Set _)) :
    ∑ t ∈ T_bad.filter (fun t => π₁ t * π₂ t ≤ D_max ∧ lo (π₁ t) ≤ (π₂ t : ℝ) ∧ (π₂ t : ℝ) ≤ hi (π₁ t)),
      termVal t ≤ 20 * B_strip := by
  classical
  set P := primeIco z (cfg.radix ^ k)
  have hP_spec : ∀ p ∈ P, p.Prime ∧ z ≤ p := fun p hp =>
    ⟨(Finset.mem_filter.mp hp).2, (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1⟩
  set F := T_bad.filter (fun t => π₁ t * π₂ t ≤ D_max ∧ lo (π₁ t) ≤ (π₂ t : ℝ) ∧ (π₂ t : ℝ) ≤ hi (π₁ t))
  set S_rhs := (P.sigma (fun a => P.filter (fun b => a * b ≤ D_max ∧ lo a ≤ (b : ℝ) ∧ (b : ℝ) ≤ hi a))) ×ˢ P
  have h1 : ∑ t ∈ F, termVal t ≤
      ∑ a ∈ P, ∑ b ∈ P.filter (fun b => a * b ≤ D_max ∧ lo a ≤ (b : ℝ) ∧ (b : ℝ) ≤ hi a),
        ∑ c ∈ P, ∑ m ∈ siftSet (cfg.radix ^ k) (a * b * c) z, |cfg.weight k (a * b * c * m)| := by
    have hrhs : ∑ a ∈ P, ∑ b ∈ P.filter (fun b => a * b ≤ D_max ∧ lo a ≤ (b : ℝ) ∧ (b : ℝ) ≤ hi a),
          ∑ c ∈ P, ∑ m ∈ siftSet (cfg.radix ^ k) (a * b * c) z, |cfg.weight k (a * b * c * m)| =
        ∑ y ∈ S_rhs, ∑ m ∈ siftSet (cfg.radix ^ k) (y.1.1 * y.1.2 * y.2) z,
          |cfg.weight k (y.1.1 * y.1.2 * y.2 * m)| := by
      dsimp only [S_rhs]; rw [Finset.sum_product, Finset.sum_sigma]
    rw [hrhs]
    let ψ : ℕ × ℕ × ℕ → (Σ _ : ℕ, ℕ) × ℕ := fun t => (⟨π₁ t, π₂ t⟩, π₃ t)
    have hinj : Set.InjOn ψ (F : Set _) := by
      intro t₁ h₁ t₂ h₂ heq
      rcases Prod.mk.inj heq with ⟨h12, e3⟩
      have e1 : π₁ t₁ = π₁ t₂ := congrArg Sigma.fst h12
      have e2 : π₂ t₁ = π₂ t₂ := eq_of_heq (Sigma.mk.inj h12).2
      exact hπ_inj (Finset.mem_filter.mp h₁).1 (Finset.mem_filter.mp h₂).1 (by dsimp only; rw [e1, e2, e3])
    have hsub : F.image ψ ⊆ S_rhs := by
      intro y hy; rcases Finset.mem_image.mp hy with ⟨t, ht, rfl⟩
      have ht' := Finset.mem_filter.mp ht; have hπt := hπ t ht'.1
      exact Finset.mem_product.mpr ⟨Finset.mem_sigma.mpr ⟨hπt.2.1, Finset.mem_filter.mpr ⟨hπt.2.2.1, ht'.2⟩⟩, hπt.2.2.2⟩
    calc ∑ t ∈ F, termVal t
        ≤ ∑ t ∈ F, ∑ m ∈ siftSet (cfg.radix ^ k) (π₁ t * π₂ t * π₃ t) z,
            |cfg.weight k (π₁ t * π₂ t * π₃ t * m)| := by
          refine Finset.sum_le_sum fun t ht => ?_
          have ht_bad := (Finset.mem_filter.mp ht).1
          rw [(hπ t ht_bad).1]; exact htv t ht_bad
      _ = ∑ y ∈ F.image ψ, ∑ m ∈ siftSet (cfg.radix ^ k) (y.1.1 * y.1.2 * y.2) z,
            |cfg.weight k (y.1.1 * y.1.2 * y.2 * m)| := by
          rw [Finset.sum_image (fun a ha b hb h => hinj ha hb h)]
      _ ≤ ∑ y ∈ S_rhs, ∑ m ∈ siftSet (cfg.radix ^ k) (y.1.1 * y.1.2 * y.2) z,
            |cfg.weight k (y.1.1 * y.1.2 * y.2 * m)| :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine h1.trans ?_
  have h2 : ∑ a ∈ P, ∑ b ∈ P.filter (fun b => a * b ≤ D_max ∧ lo a ≤ (b : ℝ) ∧ (b : ℝ) ≤ hi a),
        ∑ c ∈ P, ∑ m ∈ siftSet (cfg.radix ^ k) (a * b * c) z, |cfg.weight k (a * b * c * m)| ≤
      20 * ∑ a ∈ P, ∑ b ∈ P.filter (fun b => a * b ≤ D_max ∧ lo a ≤ (b : ℝ) ∧ (b : ℝ) ≤ hi a),
        ∑ m ∈ siftSet (cfg.radix ^ k) (a * b) z, |cfg.weight k (a * b * m)| := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun a ha => ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun b hb =>
      collapse_1prime_sift_le cfg (Nat.mul_pos (hP_spec a ha).1.one_le (hP_spec b (Finset.mem_filter.mp hb).1).1.one_le)
        hz20 P hP_spec _
  exact h2.trans (mul_le_mul_of_nonneg_left hstrip (by norm_num))

lemma term4_nearX_le (cfg : Profile) {k D_max z : ℕ} {B_strip δ : ℝ}
    (hXgt1 : (1 : ℝ) < ((cfg.radix ^ k : ℕ) : ℝ))
    (hz20 : ((cfg.radix ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 20) ≤ (z : ℝ))
    (h4δ_le : 4 * δ ≤ (1 : ℝ) / 40)
    (hle_Dmax : ∀ {n : ℕ}, (n : ℝ) ≤ ((cfg.radix ^ k : ℕ) : ℝ) ^ ((644 : ℝ) / 1000) → n ≤ D_max)
    (T_bad : Finset (ℕ × ℕ × ℕ))
    (hT_bad : ∀ t ∈ T_bad, t.1 ∈ primeIco z (cfg.radix ^ k) ∧ t.2.1 ∈ primeIco z (cfg.radix ^ k) ∧
      t.2.2 ∈ primeIco z (cfg.radix ^ k) ∧ ((cfg.radix ^ k : ℕ) : ℝ) ^ ((42485 : ℝ) / 100000) ≤ ((t.1 * t.2.1 : ℕ) : ℝ))
    (hstrip : ∑ r ∈ primeIco z (cfg.radix ^ k),
      ∑ p' ∈ (primeIco z (cfg.radix ^ k)).filter (fun p' => r * p' ≤ D_max ∧ (r : ℝ) ≤ (p' : ℝ) ∧
        (p' : ℝ) ≤ (r : ℝ) * ((cfg.radix ^ k : ℕ) : ℝ) ^ (4 * δ)),
        ∑ m ∈ siftSet (cfg.radix ^ k) (r * p') z, |cfg.weight k (r * p' * m)| ≤ B_strip) :
    ∑ t ∈ T_bad.filter (fun t => ((cfg.radix ^ k : ℕ) : ℝ) ≤ ((t.1 * t.2.1 * t.2.2 : ℕ) : ℝ) * (t.2.2 : ℝ) *
        ((cfg.radix ^ k : ℕ) : ℝ) ^ (4 * δ)),
      ∑ n ∈ (siftSet (cfg.radix ^ k) (t.1 * t.2.1 * t.2.2) t.2.2).erase 1,
        |cfg.weight k (t.1 * t.2.1 * t.2.2 * n)| ≤ 400 * B_strip := by
  classical
  set X : ℝ := ((cfg.radix ^ k : ℕ) : ℝ)
  set P := primeIco z (cfg.radix ^ k)
  have hXpos : 0 < X := by dsimp [X]; linarith
  have hX1 : 1 ≤ X := hXgt1.le
  have hP_spec : ∀ p ∈ P, p.Prime ∧ z ≤ p := fun p hp =>
    ⟨(Finset.mem_filter.mp hp).2, (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1⟩
  set F := T_bad.filter (fun t => X ≤ ((t.1 * t.2.1 * t.2.2 : ℕ) : ℝ) * (t.2.2 : ℝ) * X ^ (4 * δ))
  set LHS_s := F.sigma (fun t => (siftSet (cfg.radix ^ k) (t.1 * t.2.1 * t.2.2) t.2.2).erase 1)
  set RHS_s := P.sigma (fun r => (P.filter (fun p' => r * p' ≤ D_max ∧ (r : ℝ) ≤ (p' : ℝ) ∧
    (p' : ℝ) ≤ (r : ℝ) * X ^ (4 * δ))).sigma (fun p' =>
      P.sigma (fun p => P.sigma (fun q => siftSet (cfg.radix ^ k) (r * p' * p * q) z))))
  have h1 : ∑ t ∈ F, ∑ n ∈ (siftSet (cfg.radix ^ k) (t.1 * t.2.1 * t.2.2) t.2.2).erase 1,
        |cfg.weight k (t.1 * t.2.1 * t.2.2 * n)| ≤
      ∑ r ∈ P, ∑ p' ∈ P.filter (fun p' => r * p' ≤ D_max ∧ (r : ℝ) ≤ (p' : ℝ) ∧ (p' : ℝ) ≤ (r : ℝ) * X ^ (4 * δ)),
        ∑ p ∈ P, ∑ q ∈ P, ∑ m ∈ siftSet (cfg.radix ^ k) (r * p' * p * q) z,
          |cfg.weight k (r * p' * p * q * m)| := by
    have hrhs : ∑ r ∈ P, ∑ p' ∈ P.filter (fun p' => r * p' ≤ D_max ∧ (r : ℝ) ≤ (p' : ℝ) ∧ (p' : ℝ) ≤ (r : ℝ) * X ^ (4 * δ)),
          ∑ p ∈ P, ∑ q ∈ P, ∑ m ∈ siftSet (cfg.radix ^ k) (r * p' * p * q) z,
            |cfg.weight k (r * p' * p * q * m)| =
        ∑ y ∈ RHS_s, |cfg.weight k (y.1 * y.2.1 * y.2.2.1 * y.2.2.2.1 * y.2.2.2.2)| := by
      dsimp only [RHS_s]
      rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun p' _ => ?_
      rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun p _ => by rw [Finset.sum_sigma]
    have hlhs : ∑ t ∈ F, ∑ n ∈ (siftSet (cfg.radix ^ k) (t.1 * t.2.1 * t.2.2) t.2.2).erase 1,
          |cfg.weight k (t.1 * t.2.1 * t.2.2 * n)| =
        ∑ y ∈ LHS_s, |cfg.weight k (y.1.1 * y.1.2.1 * y.1.2.2 * y.2)| :=
      (Finset.sum_sigma F (fun t => (siftSet (cfg.radix ^ k) (t.1 * t.2.1 * t.2.2) t.2.2).erase 1)
        (fun y => |cfg.weight k (y.1.1 * y.1.2.1 * y.1.2.2 * y.2)|)).symm
    rw [hrhs, hlhs]
    let φ : (Σ _ : ℕ × ℕ × ℕ, ℕ) → (Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, ℕ) :=
      fun y => ⟨y.1.2.2, y.2, y.1.1, y.1.2.1, 1⟩
    have hφ_mem : ∀ y ∈ LHS_s, φ y ∈ RHS_s := by
      intro ⟨⟨p, q, r⟩, n⟩ hy
      rcases Finset.mem_sigma.mp hy with ⟨ht, hn⟩
      have ht' := Finset.mem_filter.mp ht
      have hPt := hT_bad (p, q, r) ht'.1
      have hr20 : X ^ ((1 : ℝ) / 20) ≤ (r : ℝ) := hz20.trans (Nat.cast_le.mpr (hP_spec r hPt.2.2.1).2)
      have hpr := prime_of_near_X_sift cfg hXgt1 hr20 h4δ_le ht'.2 hn
      have hn_s := mem_siftSet.mp (Finset.mem_erase.mp hn).2
      have hn_P : n ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr
        ⟨(hP_spec r hPt.2.2.1).2.trans (by exact_mod_cast hpr.2.1), hn_s.2.1⟩, hpr.1⟩
      have hrn_le : r * n ≤ D_max := by
        have h1' : X ^ ((42485 : ℝ) / 100000) * ((r * n : ℕ) : ℝ) ≤ X := by
          have hle : ((p * q : ℕ) : ℝ) * ((r * n : ℕ) : ℝ) ≤ X := by
            have h2 : (p * q) * (r * n) < cfg.radix ^ k := by
              have : (p * q) * (r * n) = p * q * r * n := by ring
              rw [this]; exact hn_s.2.2.1
            dsimp [X]; exact_mod_cast h2.le
          exact (mul_le_mul_of_nonneg_right hPt.2.2.2 (Nat.cast_nonneg _)).trans hle
        have h2 : X = X ^ ((42485 : ℝ) / 100000) * X ^ ((57515 : ℝ) / 100000) := by
          rw [← Real.rpow_add hXpos]; norm_num
        have h3 : ((r * n : ℕ) : ℝ) ≤ X ^ ((57515 : ℝ) / 100000) := by
          conv_rhs at h1' => rw [h2]
          exact le_of_mul_le_mul_left h1' (by positivity)
        exact hle_Dmax (h3.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)))
      have h1mem : 1 ∈ siftSet (cfg.radix ^ k) (r * n * p * q) z := by
        have hmul : r * n * p * q * 1 = p * q * r * n := by ring
        have h1X : 1 < cfg.radix ^ k := by dsimp [X] at hXgt1; exact_mod_cast hXgt1
        exact mem_siftSet.mpr ⟨le_refl 1, h1X, hmul ▸ hn_s.2.2.1, isRough_one _⟩
      exact Finset.mem_sigma.mpr ⟨hPt.2.2.1, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨hn_P, hrn_le, hpr.2.1, hpr.2.2⟩,
        Finset.mem_sigma.mpr ⟨hPt.1, Finset.mem_sigma.mpr ⟨hPt.2.1, h1mem⟩⟩⟩⟩
    have hφ_inj : Set.InjOn φ (LHS_s : Set _) := by
      intro ⟨⟨p₁, q₁, r₁⟩, n₁⟩ _ ⟨⟨p₂, q₂, r₂⟩, n₂⟩ _ heq
      dsimp only [φ] at heq
      have er : r₁ = r₂ := congrArg Sigma.fst heq
      have h1 := eq_of_heq (Sigma.mk.inj heq).2
      have en : n₁ = n₂ := congrArg Sigma.fst h1
      have h2 := eq_of_heq (Sigma.mk.inj h1).2
      have ep : p₁ = p₂ := congrArg Sigma.fst h2
      have h3 := eq_of_heq (Sigma.mk.inj h2).2
      have eq_q : q₁ = q₂ := congrArg Sigma.fst h3
      subst er; subst en; subst ep; subst eq_q; rfl
    calc ∑ y ∈ LHS_s, |cfg.weight k (y.1.1 * y.1.2.1 * y.1.2.2 * y.2)|
        = ∑ z' ∈ LHS_s.image φ, |cfg.weight k (z'.1 * z'.2.1 * z'.2.2.1 * z'.2.2.2.1 * z'.2.2.2.2)| := by
          rw [Finset.sum_image (fun a ha b hb h => hφ_inj ha hb h)]
          refine Finset.sum_congr rfl fun ⟨⟨p, q, r⟩, n⟩ _ => by dsimp only [φ]; congr 2; ring
      _ ≤ ∑ z' ∈ RHS_s, |cfg.weight k (z'.1 * z'.2.1 * z'.2.2.1 * z'.2.2.2.1 * z'.2.2.2.2)| :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hφ_mem) fun _ _ _ => abs_nonneg _
  refine h1.trans ?_
  have h2 : ∑ r ∈ P, ∑ p' ∈ P.filter (fun p' => r * p' ≤ D_max ∧ (r : ℝ) ≤ (p' : ℝ) ∧ (p' : ℝ) ≤ (r : ℝ) * X ^ (4 * δ)),
        ∑ p ∈ P, ∑ q ∈ P, ∑ m ∈ siftSet (cfg.radix ^ k) (r * p' * p * q) z,
          |cfg.weight k (r * p' * p * q * m)| ≤
      400 * ∑ r ∈ P, ∑ p' ∈ P.filter (fun p' => r * p' ≤ D_max ∧ (r : ℝ) ≤ (p' : ℝ) ∧ (p' : ℝ) ≤ (r : ℝ) * X ^ (4 * δ)),
        ∑ m ∈ siftSet (cfg.radix ^ k) (r * p') z, |cfg.weight k (r * p' * m)| := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun r hr => ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun p' hp' =>
      collapse_2primes_sift_le cfg (Nat.mul_pos (hP_spec r hr).1.one_le (hP_spec p' (Finset.mem_filter.mp hp').1).1.one_le)
        hz20 P P hP_spec hP_spec _
  exact h2.trans (mul_le_mul_of_nonneg_left hstrip (by norm_num))

lemma term4_bad_cover (cfg : Profile) {k M D_max : ℕ} {C : HarmanCutoffs}
    (hCX : C.X = cfg.radix ^ k) (hM10000 : 10000 ≤ M)
    (hX_100 : (2 : ℝ) ≤ ((cfg.radix ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 100))
    (hgap : (2 : ℝ) ≤ ((cfg.radix ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / (M : ℝ)))
    (hz1_lo : ((cfg.radix ^ k : ℕ) : ℝ) ^ ((647 : ℝ) / 10000) ≤ (C.z₁ : ℝ))
    (hz2_lo : ((cfg.radix ^ k : ℕ) : ℝ) ^ ((36005 : ℝ) / 100000) ≤ (C.z₂ : ℝ))
    (hz2_hi : (C.z₂ : ℝ) ≤ ((cfg.radix ^ k : ℕ) : ℝ) ^ ((3601 : ℝ) / 10000))
    (hz3_lo : ((cfg.radix ^ k : ℕ) : ℝ) ^ ((42485 : ℝ) / 100000) ≤ (C.z₃ : ℝ))
    (hz3_hi : (C.z₃ : ℝ) ≤ ((cfg.radix ^ k : ℕ) : ℝ) ^ ((42495 : ℝ) / 100000))
    (hz5_hi : (C.z₅ : ℝ) ≤ ((cfg.radix ^ k : ℕ) : ℝ) ^ ((5751 : ℝ) / 10000))
    (hz6_hi : (C.z₆ : ℝ) ≤ ((cfg.radix ^ k : ℕ) : ℝ) ^ ((63991 : ℝ) / 100000))
    (hle_Dmax : ∀ {n : ℕ}, (n : ℝ) ≤ ((cfg.radix ^ k : ℕ) : ℝ) ^ ((644 : ℝ) / 1000) → n ≤ D_max)
    (j : (ℕ × ℕ) × ℕ) (hjp : j.1.1 < M) (hjq : j.1.2 < M) (hj_bad : ¬ isGood3 C M j.1.1 j.1.2 j.2)
    (t : ℕ × ℕ × ℕ)
    (htm : (t.1, t.2.1) ∈ reg2 C ∧
      t.2.2 ∈ primeIco t.2.1 (Nat.sqrt (C.X / (t.1 * t.2.1)) + 1) ∧ ¬ noTypeII3 C t.1 t.2.1 t.2.2)
    (hPt : t.1 ∈ primeIco C.z₁ (cfg.radix ^ k) ∧ t.2.1 ∈ primeIco C.z₁ (cfg.radix ^ k) ∧
      t.2.2 ∈ primeIco C.z₁ (cfg.radix ^ k) ∧ t.1 * t.2.1 * t.2.2 * t.2.2 ≤ cfg.radix ^ k)
    (hb1 : t.1 ∈ primeBucket (cfg.radix ^ k) M j.1.1)
    (hb2 : t.2.1 ∈ primeBucket (cfg.radix ^ k) M j.1.2)
    (hb3 : t.2.2 ∈ primeBucket (cfg.radix ^ k) M j.2) :
    let X : ℝ := ((cfg.radix ^ k : ℕ) : ℝ)
    let δ : ℝ := (2 : ℝ) / (M : ℝ)
    let Z4 : Finset ℕ := {C.z₂, C.z₃, C.z₅, C.z₆}
    (∃ j' ∈ Finset.range M, C.z₁ ≤ bucketEdge (cfg.radix ^ k) M j' ∧
        t.1 ∈ primeBucket (cfg.radix ^ k) M j' ∧ t.2.1 ∈ primeBucket (cfg.radix ^ k) M j' ∧ t.1 * t.2.1 ≤ D_max) ∨
    (∃ j' ∈ Finset.range M, C.z₁ ≤ bucketEdge (cfg.radix ^ k) M j' ∧
        t.2.1 ∈ primeBucket (cfg.radix ^ k) M j' ∧ t.2.2 ∈ primeBucket (cfg.radix ^ k) M j' ∧ t.2.1 * t.2.2 ≤ D_max) ∨
    (∃ j' ∈ Finset.range M, C.z₁ ≤ bucketEdge (cfg.radix ^ k) M j' ∧
        t.1 ∈ primeBucket (cfg.radix ^ k) M j' ∧ t.2.2 ∈ primeBucket (cfg.radix ^ k) M j' ∧ t.1 * t.2.2 ≤ D_max) ∨
    (t.1 ≤ D_max ∧ (C.z₁ : ℝ) ≤ (t.1 : ℝ) ∧ (t.1 : ℝ) ≤ (C.z₁ : ℝ) * X ^ δ) ∨
    (t.2.1 ≤ D_max ∧ (C.z₁ : ℝ) ≤ (t.2.1 : ℝ) ∧ (t.2.1 : ℝ) ≤ (C.z₁ : ℝ) * X ^ δ) ∨
    (t.2.2 ≤ D_max ∧ (C.z₁ : ℝ) ≤ (t.2.2 : ℝ) ∧ (t.2.2 : ℝ) ≤ (C.z₁ : ℝ) * X ^ δ) ∨
    (t.1 ≤ D_max ∧ (C.z₂ : ℝ) / X ^ δ ≤ (t.1 : ℝ) ∧ (t.1 : ℝ) ≤ (C.z₂ : ℝ)) ∨
    (t.2.1 * t.1 ≤ D_max ∧ (C.z₃ : ℝ) / (t.2.1 : ℝ) ≤ (t.1 : ℝ) ∧
        (t.1 : ℝ) ≤ (C.z₃ : ℝ) * X ^ (2 * δ) / (t.2.1 : ℝ)) ∨
    (t.2.1 * t.1 ≤ D_max ∧ (C.z₅ : ℝ) / (X ^ (2 * δ) * (t.2.1 : ℝ)) ≤ (t.1 : ℝ) ∧
        (t.1 : ℝ) ≤ (C.z₅ : ℝ) / (t.2.1 : ℝ)) ∨
    (t.2.1 * t.1 ≤ D_max ∧ (C.z₆ : ℝ) / ((t.2.1 : ℝ) * (t.2.1 : ℝ)) ≤ (t.1 : ℝ) ∧
        (t.1 : ℝ) ≤ (C.z₆ : ℝ) * X ^ (3 * δ) / ((t.2.1 : ℝ) * (t.2.1 : ℝ))) ∨
    (X ≤ ((t.1 * t.2.1 * t.2.2 : ℕ) : ℝ) * (t.2.2 : ℝ) * X ^ (4 * δ)) ∨
    (∃ Z ∈ Z4, t.1 * t.2.2 ≤ D_max ∧
        (Z : ℝ) / (X ^ (2 * δ) * (t.1 : ℝ)) ≤ (t.2.2 : ℝ) ∧ (t.2.2 : ℝ) ≤ (Z : ℝ) * X ^ (2 * δ) / (t.1 : ℝ)) ∨
    (∃ Z ∈ Z4, t.2.1 * t.2.2 ≤ D_max ∧
        (Z : ℝ) / (X ^ (2 * δ) * (t.2.1 : ℝ)) ≤ (t.2.2 : ℝ) ∧ (t.2.2 : ℝ) ≤ (Z : ℝ) * X ^ (2 * δ) / (t.2.1 : ℝ)) := by
  intro X δ Z4
  set P := primeIco C.z₁ (cfg.radix ^ k)
  have hX1 : 1 ≤ X := by dsimp [X]; exact_mod_cast Nat.one_le_pow k cfg.radix (lt_of_lt_of_le (by decide : 0 < 16) cfg.large)
  have hXpos : 0 < X := lt_of_lt_of_le zero_lt_one hX1
  have hM1 : 1 ≤ M := by omega
  have hδ_le : δ ≤ (2 : ℝ) / 10000 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast hM10000)
  have hP_spec : ∀ p ∈ P, p.Prime ∧ C.z₁ ≤ p := fun p hp =>
    ⟨(Finset.mem_filter.mp hp).2, (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1⟩
  have hp_pos : (0 : ℝ) < (t.1 : ℝ) := by exact_mod_cast (hP_spec t.1 hPt.1).1.pos
  have hq_pos : (0 : ℝ) < (t.2.1 : ℝ) := by exact_mod_cast (hP_spec t.2.1 hPt.2.1).1.pos
  have hpq_D : t.1 * t.2.1 ≤ D_max := hle_Dmax ((Nat.cast_le.mpr (Finset.mem_filter.mp htm.1).2.2.2.1.le).trans
    (hz5_hi.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num))))
  have hp_D : t.1 ≤ D_max := le_trans (Nat.le_mul_of_pos_right _ (hP_spec t.2.1 hPt.2.1).1.pos) hpq_D
  have hq_D : t.2.1 ≤ D_max := le_trans (Nat.le_mul_of_pos_left _ (hP_spec t.1 hPt.1).1.pos) hpq_D
  have hr2_le : (t.2.2 : ℝ) * (t.2.2 : ℝ) ≤ X ^ ((57515 : ℝ) / 100000) := by
    have hpq_ge : C.z₃ ≤ t.1 * t.2.1 := (Finset.mem_filter.mp htm.1).2.2.1
    have h1 : X ^ ((42485 : ℝ) / 100000) * ((t.2.2 : ℝ) * (t.2.2 : ℝ)) ≤ X := by
      have hle : ((t.1 * t.2.1 : ℕ) : ℝ) * ((t.2.2 : ℝ) * (t.2.2 : ℝ)) ≤ X := by
        have h2 : t.1 * t.2.1 * (t.2.2 * t.2.2) ≤ cfg.radix ^ k := by linarith [hPt.2.2.2, show t.1 * t.2.1 * (t.2.2 * t.2.2) = t.1 * t.2.1 * t.2.2 * t.2.2 by ring]
        dsimp [X]; exact_mod_cast h2
      exact (mul_le_mul_of_nonneg_right (hz3_lo.trans (Nat.cast_le.mpr hpq_ge)) (by positivity)).trans hle
    have h2 : X = X ^ ((42485 : ℝ) / 100000) * X ^ ((57515 : ℝ) / 100000) := by rw [← Real.rpow_add hXpos]; norm_num
    conv_rhs at h1 => rw [h2]
    exact le_of_mul_le_mul_left h1 (by positivity)
  have hr_D : t.2.2 ≤ D_max := hle_Dmax (by
    have h1 : (t.2.2 : ℝ) ≤ (t.2.2 : ℝ) * (t.2.2 : ℝ) := le_mul_of_one_le_right (Nat.cast_nonneg _)
      (by exact_mod_cast (hP_spec t.2.2 hPt.2.2.1).1.one_le)
    exact h1.trans (hr2_le.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num))))
  have h_z1_strip_or_ge : ∀ (x jx : ℕ), x ∈ P → x ∈ primeBucket (cfg.radix ^ k) M jx →
      C.z₁ ≤ bucketEdge (cfg.radix ^ k) M jx ∨ ((C.z₁ : ℝ) ≤ (x : ℝ) ∧ (x : ℝ) ≤ (C.z₁ : ℝ) * X ^ δ) := by
    intro x jx hx hbx
    by_cases hle : C.z₁ ≤ bucketEdge (cfg.radix ^ k) M jx
    · exact Or.inl hle
    · right
      have hxb := primeBucket_bounds cfg hM1 (bucketEdge_ge_2500_of_mem_z1 cfg hM10000 hX_100
        (hz1_lo.trans (Nat.cast_le.mpr (hP_spec x hx).2)) (mem_primeBucket.mp hbx).2.1) hgap hbx
      exact ⟨Nat.cast_le.mpr (hP_spec x hx).2, hxb.2.2.2.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (by positivity))⟩
  have hZ_D : ∀ Z ∈ Z4, ∀ (a b : ℕ), ((a * b : ℕ) : ℝ) ≤ (Z : ℝ) * X ^ (2 * δ) → a * b ≤ D_max := by
    intro Z hZ a b hab
    have hZ_le : (Z : ℝ) ≤ X ^ ((63991 : ℝ) / 100000) := by
      simp only [Z4, Finset.mem_insert, Finset.mem_singleton] at hZ
      rcases hZ with rfl | rfl | rfl | rfl
      · exact hz2_hi.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num))
      · exact hz3_hi.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num))
      · exact hz5_hi.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num))
      · exact hz6_hi
    refine hle_Dmax (hab.trans ?_)
    calc (Z : ℝ) * X ^ (2 * δ) ≤ X ^ ((63991 : ℝ) / 100000) * X ^ ((4 : ℝ) / 10000) :=
          mul_le_mul hZ_le (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)) (by positivity) (by positivity)
      _ = X ^ ((64031 : ℝ) / 100000) := by rw [← Real.rpow_add hXpos]; norm_num
      _ ≤ X ^ ((644 : ℝ) / 1000) := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
  have hcases := term4_bad_cases cfg hCX hM10000 hX_100 hgap hz1_lo hz2_lo hz3_lo htm.1 htm.2.1 htm.2.2
    hb1 hb2 hb3 hj_bad
  rcases hcases with (h1 | h2 | h3) | h | h | h | h | h | h | h | h | ⟨Z, hZ, hlo, hhi⟩ | ⟨Z, hZ, hlo, hhi⟩
  · rcases h_z1_strip_or_ge t.1 j.1.1 hPt.1 hb1 with hge | hst
    · left; exact ⟨j.1.1, Finset.mem_range.mpr hjp, hge, hb1, h1 ▸ hb2, hpq_D⟩
    · right; right; right; left; exact ⟨hp_D, hst⟩
  · rcases h_z1_strip_or_ge t.2.1 j.1.2 hPt.2.1 hb2 with hge | hst
    · right; left
      have hqr_D : t.2.1 * t.2.2 ≤ D_max := hle_Dmax (by
        have hqr_le : t.2.1 * t.2.2 ≤ t.2.2 * t.2.2 :=
          Nat.mul_le_mul_right _ (Finset.mem_Ico.mp (Finset.mem_filter.mp htm.2.1).1).1
        exact (Nat.cast_le.mpr hqr_le).trans (by rw [Nat.cast_mul]; exact hr2_le.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num))))
      exact ⟨j.1.2, Finset.mem_range.mpr hjq, hge, hb2, h2 ▸ hb3, hqr_D⟩
    · right; right; right; right; left; exact ⟨hq_D, hst⟩
  · rcases h_z1_strip_or_ge t.1 j.1.1 hPt.1 hb1 with hge | hst
    · right; right; left
      have hpr_D : t.1 * t.2.2 ≤ D_max := hle_Dmax (by
        have hr_b := primeBucket_bounds cfg hM1 (bucketEdge_ge_2500_of_mem_z1 cfg hM10000 hX_100
          (hz1_lo.trans (Nat.cast_le.mpr (hP_spec t.2.2 hPt.2.2.1).2)) (mem_primeBucket.mp hb3).2.1) hgap hb3
        have hp_le : (t.1 : ℝ) ≤ (t.2.2 : ℝ) * X ^ δ :=
          (Nat.cast_le.mpr (mem_primeBucket.mp (h3 ▸ hb1)).2.1.le).trans hr_b.2.2.1
        rw [Nat.cast_mul]
        calc (t.1 : ℝ) * (t.2.2 : ℝ) ≤ (t.2.2 : ℝ) * X ^ δ * (t.2.2 : ℝ) := mul_le_mul_of_nonneg_right hp_le (Nat.cast_nonneg _)
          _ = (t.2.2 : ℝ) * (t.2.2 : ℝ) * X ^ δ := by ring
          _ ≤ X ^ ((57515 : ℝ) / 100000) * X ^ ((2 : ℝ) / 10000) :=
              mul_le_mul hr2_le (Real.rpow_le_rpow_of_exponent_le hX1 hδ_le) (by positivity) (by positivity)
          _ = X ^ ((57535 : ℝ) / 100000) := by rw [← Real.rpow_add hXpos]; norm_num
          _ ≤ X ^ ((644 : ℝ) / 1000) := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num))
      exact ⟨j.1.1, Finset.mem_range.mpr hjp, hge, hb1, h3 ▸ hb3, hpr_D⟩
    · right; right; right; left; exact ⟨hp_D, hst⟩
  · right; right; right; left; exact ⟨hp_D, h⟩
  · right; right; right; right; left; exact ⟨hq_D, h⟩
  · right; right; right; right; right; left; exact ⟨hr_D, h⟩
  · right; right; right; right; right; right; left; exact ⟨hp_D, h⟩
  · right; right; right; right; right; right; right; left
    exact ⟨by rwa [mul_comm], (div_le_iff₀ hq_pos).mpr (by rw [Nat.cast_mul] at h; exact h.1),
      (le_div_iff₀ hq_pos).mpr (by rw [Nat.cast_mul] at h; exact h.2)⟩
  · right; right; right; right; right; right; right; right; left
    exact ⟨by rwa [mul_comm],
      (div_le_iff₀ (by positivity)).mpr (by rw [Nat.cast_mul, div_le_iff₀ (by positivity)] at h; linarith),
      (le_div_iff₀ hq_pos).mpr (by rw [Nat.cast_mul] at h; exact h.2)⟩
  · right; right; right; right; right; right; right; right; right; left
    exact ⟨by rwa [mul_comm],
      (div_le_iff₀ (by positivity)).mpr (by rw [Nat.cast_mul, Nat.cast_mul] at h; rw [← mul_assoc]; exact h.1),
      (le_div_iff₀ (by positivity)).mpr (by rw [Nat.cast_mul, Nat.cast_mul] at h; rw [← mul_assoc]; exact h.2)⟩
  · right; right; right; right; right; right; right; right; right; right; left
    exact h
  · right; right; right; right; right; right; right; right; right; right; right; left
    exact ⟨Z, hZ, hZ_D Z hZ t.1 t.2.2 hhi,
      (div_le_iff₀ (by positivity)).mpr (by rw [Nat.cast_mul, div_le_iff₀ (by positivity)] at hlo; linarith),
      (le_div_iff₀ hp_pos).mpr (by rw [Nat.cast_mul] at hhi; linarith)⟩
  · right; right; right; right; right; right; right; right; right; right; right; right
    exact ⟨Z, hZ, hZ_D Z hZ t.2.1 t.2.2 hhi,
      (div_le_iff₀ (by positivity)).mpr (by rw [Nat.cast_mul, div_le_iff₀ (by positivity)] at hlo; linarith),
      (le_div_iff₀ hq_pos).mpr (by rw [Nat.cast_mul] at hhi; linarith)⟩

lemma term4_bad_bd (cfg : Profile) {k M D_max : ℕ} {B_pair B_strip : ℝ} {C : HarmanCutoffs}
    (hCX : C.X = cfg.radix ^ k) (hM10000 : 10000 ≤ M)
    (hX_100 : (2 : ℝ) ≤ ((cfg.radix ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 100))
    (hgap : (2 : ℝ) ≤ ((cfg.radix ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / (M : ℝ)))
    (hz1_lo : ((cfg.radix ^ k : ℕ) : ℝ) ^ ((647 : ℝ) / 10000) ≤ (C.z₁ : ℝ))
    (hz1_20 : ((cfg.radix ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 20) ≤ (C.z₁ : ℝ))
    (hz2_lo : ((cfg.radix ^ k : ℕ) : ℝ) ^ ((36005 : ℝ) / 100000) ≤ (C.z₂ : ℝ))
    (hz2_hi : (C.z₂ : ℝ) ≤ ((cfg.radix ^ k : ℕ) : ℝ) ^ ((3601 : ℝ) / 10000))
    (hz3_lo : ((cfg.radix ^ k : ℕ) : ℝ) ^ ((42485 : ℝ) / 100000) ≤ (C.z₃ : ℝ))
    (hz3_hi : (C.z₃ : ℝ) ≤ ((cfg.radix ^ k : ℕ) : ℝ) ^ ((42495 : ℝ) / 100000))
    (hz5_hi : (C.z₅ : ℝ) ≤ ((cfg.radix ^ k : ℕ) : ℝ) ^ ((5751 : ℝ) / 10000))
    (hz6_hi : (C.z₆ : ℝ) ≤ ((cfg.radix ^ k : ℕ) : ℝ) ^ ((63991 : ℝ) / 100000))
    (hle_Dmax : ∀ {n : ℕ}, (n : ℝ) ≤ ((cfg.radix ^ k : ℕ) : ℝ) ^ ((644 : ℝ) / 1000) → n ≤ D_max)
    (hBs_nn : 0 ≤ B_strip)
    (T_all : Finset (ℕ × ℕ × ℕ))
    (hT_mem : ∀ t ∈ T_all, (t.1, t.2.1) ∈ reg2 C ∧
      t.2.2 ∈ primeIco t.2.1 (Nat.sqrt (C.X / (t.1 * t.2.1)) + 1) ∧ ¬ noTypeII3 C t.1 t.2.1 t.2.2)
    (hT_P : ∀ t ∈ T_all, t.1 ∈ primeIco C.z₁ (cfg.radix ^ k) ∧ t.2.1 ∈ primeIco C.z₁ (cfg.radix ^ k) ∧
      t.2.2 ∈ primeIco C.z₁ (cfg.radix ^ k) ∧ t.1 * t.2.1 * t.2.2 * t.2.2 ≤ cfg.radix ^ k)
    (hB_pair : ∑ j ∈ (Finset.range M).filter (fun j => C.z₁ ≤ bucketEdge (cfg.radix ^ k) M j),
      ∑ x ∈ primeBucket (cfg.radix ^ k) M j, ∑ y ∈ primeBucket (cfg.radix ^ k) M j,
        (if x * y ≤ D_max then ∑ m ∈ siftSet (cfg.radix ^ k) (x * y) C.z₁, |cfg.weight k (x * y * m)| else 0) ≤ B_pair)
    (hstrip1 : ∀ (lo hi c_exp : ℝ), 0 < lo → lo ≤ hi → 0 ≤ c_exp → c_exp ≤ 8 * ((2 : ℝ) / (M : ℝ)) →
      hi ≤ lo * ((cfg.radix ^ k : ℕ) : ℝ) ^ c_exp →
      ∑ a ∈ (primeIco C.z₁ (cfg.radix ^ k)).filter (fun a => a ≤ D_max ∧ lo ≤ (a : ℝ) ∧ (a : ℝ) ≤ hi),
        ∑ m ∈ siftSet (cfg.radix ^ k) a C.z₁, |cfg.weight k (a * m)| ≤ B_strip)
    (hstrip2 : ∀ (lo hi : ℕ → ℝ) (c_exp : ℝ), 0 ≤ c_exp → c_exp ≤ 8 * ((2 : ℝ) / (M : ℝ)) →
      (∀ q ∈ primeIco C.z₁ (cfg.radix ^ k), 0 < lo q ∧ lo q ≤ hi q ∧ hi q ≤ lo q * ((cfg.radix ^ k : ℕ) : ℝ) ^ c_exp) →
      ∑ q ∈ primeIco C.z₁ (cfg.radix ^ k),
        ∑ p ∈ (primeIco C.z₁ (cfg.radix ^ k)).filter (fun p => q * p ≤ D_max ∧ lo q ≤ (p : ℝ) ∧ (p : ℝ) ≤ hi q),
          ∑ m ∈ siftSet (cfg.radix ^ k) (q * p) C.z₁, |cfg.weight k (q * p * m)| ≤ B_strip) :
    let J3 := (Finset.range M ×ˢ Finset.range M) ×ˢ Finset.range M
    let box3 : (ℕ × ℕ) × ℕ → Finset (ℕ × ℕ × ℕ) := fun j =>
      T_all.filter (fun t => t.1 ∈ primeBucket (cfg.radix ^ k) M j.1.1 ∧
        t.2.1 ∈ primeBucket (cfg.radix ^ k) M j.1.2 ∧ t.2.2 ∈ primeBucket (cfg.radix ^ k) M j.2)
    |∑ j ∈ J3.filter (fun j => ¬ isGood3 C M j.1.1 j.1.2 j.2),
        ∑ t ∈ box3 j, ∑ n ∈ (siftSet (cfg.radix ^ k) (t.1 * t.2.1 * t.2.2) t.2.2).erase 1,
          cfg.weight k (t.1 * t.2.1 * t.2.2 * n)| ≤ 60 * B_pair + 2300 * B_strip := by
  classical
  intro J3 box3
  set X : ℝ := ((cfg.radix ^ k : ℕ) : ℝ)
  set P := primeIco C.z₁ (cfg.radix ^ k)
  set δ : ℝ := (2 : ℝ) / (M : ℝ)
  have hX1 : 1 ≤ X := by dsimp [X]; exact_mod_cast Nat.one_le_pow k cfg.radix (lt_of_lt_of_le (by decide : 0 < 16) cfg.large)
  have hXpos : 0 < X := lt_of_lt_of_le zero_lt_one hX1
  have hX1N : 1 ≤ cfg.radix ^ k := Nat.one_le_pow k cfg.radix (lt_of_lt_of_le (by decide : 0 < 16) cfg.large)
  have hM1 : 1 ≤ M := by omega
  have hXgt1 : 1 < X := by
    have h2 : X ^ ((1 : ℝ) / 100) ≤ X :=
      (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)).trans_eq (Real.rpow_one X)
    linarith only [hX_100, h2]
  have hδ_le : δ ≤ (2 : ℝ) / 10000 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast hM10000)
  have hP_spec : ∀ p ∈ P, p.Prime ∧ C.z₁ ≤ p := fun p hp =>
    ⟨(Finset.mem_filter.mp hp).2, (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1⟩
  let termVal : ℕ × ℕ × ℕ → ℝ := fun t =>
    ∑ n ∈ (siftSet (cfg.radix ^ k) (t.1 * t.2.1 * t.2.2) t.2.2).erase 1, |cfg.weight k (t.1 * t.2.1 * t.2.2 * n)|
  set T_bad := (J3.filter (fun j => ¬ isGood3 C M j.1.1 j.1.2 j.2)).biUnion box3
  have hbad_to_T : |∑ j ∈ J3.filter (fun j => ¬ isGood3 C M j.1.1 j.1.2 j.2),
        ∑ t ∈ box3 j, ∑ n ∈ (siftSet (cfg.radix ^ k) (t.1 * t.2.1 * t.2.2) t.2.2).erase 1,
          cfg.weight k (t.1 * t.2.1 * t.2.2 * n)| ≤ ∑ t ∈ T_bad, termVal t := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_biUnion]
    · refine Finset.sum_le_sum fun j _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
      exact Finset.sum_le_sum fun t _ => Finset.abs_sum_le_sum_abs _ _
    · intro j₁ _ j₂ _ hne
      dsimp only [Function.onFun, box3]
      rw [Finset.disjoint_left]; intro t ht₁ ht₂
      have h1 := (Finset.mem_filter.mp ht₁).2; have h2 := (Finset.mem_filter.mp ht₂).2
      have ej1 := bucketEdge_idx_unique hX1N hM1 ⟨(mem_primeBucket.mp h1.1).1, (mem_primeBucket.mp h1.1).2.1⟩
        ⟨(mem_primeBucket.mp h2.1).1, (mem_primeBucket.mp h2.1).2.1⟩
      have ej2 := bucketEdge_idx_unique hX1N hM1 ⟨(mem_primeBucket.mp h1.2.1).1, (mem_primeBucket.mp h1.2.1).2.1⟩
        ⟨(mem_primeBucket.mp h2.2.1).1, (mem_primeBucket.mp h2.2.1).2.1⟩
      have ej3 := bucketEdge_idx_unique hX1N hM1 ⟨(mem_primeBucket.mp h1.2.2).1, (mem_primeBucket.mp h1.2.2).2.1⟩
        ⟨(mem_primeBucket.mp h2.2.2).1, (mem_primeBucket.mp h2.2.2).2.1⟩
      rcases j₁ with ⟨⟨a₁, b₁⟩, c₁⟩; rcases j₂ with ⟨⟨a₂, b₂⟩, c₂⟩
      dsimp only at ej1 ej2 ej3; subst ej1; subst ej2; subst ej3; exact hne rfl
  refine hbad_to_T.trans ?_
  have hTbad_all : ∀ t ∈ T_bad, t ∈ T_all := fun t ht => by
    rcases Finset.mem_biUnion.mp ht with ⟨_, _, hb⟩; exact (Finset.mem_filter.mp hb).1
  have hTbad_P : ∀ t ∈ T_bad, t.1 ∈ P ∧ t.2.1 ∈ P ∧ t.2.2 ∈ P := fun t ht =>
    let h := hT_P t (hTbad_all t ht); ⟨h.1, h.2.1, h.2.2.1⟩
  have htv_z1 : ∀ t ∈ T_bad, termVal t ≤
      ∑ m ∈ siftSet (cfg.radix ^ k) (t.1 * t.2.1 * t.2.2) C.z₁, |cfg.weight k (t.1 * t.2.1 * t.2.2 * m)| := fun t ht =>
    Finset.sum_le_sum_of_subset_of_nonneg
      ((Finset.erase_subset 1 _).trans (siftSet_subset_of_le (hP_spec t.2.2 (hTbad_P t ht).2.2).2))
      (fun _ _ _ => abs_nonneg _)
  let Z4 : Finset ℕ := {C.z₂, C.z₃, C.z₅, C.z₆}
  let D_pq : ℕ × ℕ × ℕ → Prop := fun t => ∃ j ∈ Finset.range M, C.z₁ ≤ bucketEdge (cfg.radix ^ k) M j ∧
    t.1 ∈ primeBucket (cfg.radix ^ k) M j ∧ t.2.1 ∈ primeBucket (cfg.radix ^ k) M j ∧ t.1 * t.2.1 ≤ D_max
  let D_qr : ℕ × ℕ × ℕ → Prop := fun t => ∃ j ∈ Finset.range M, C.z₁ ≤ bucketEdge (cfg.radix ^ k) M j ∧
    t.2.1 ∈ primeBucket (cfg.radix ^ k) M j ∧ t.2.2 ∈ primeBucket (cfg.radix ^ k) M j ∧ t.2.1 * t.2.2 ≤ D_max
  let D_pr : ℕ × ℕ × ℕ → Prop := fun t => ∃ j ∈ Finset.range M, C.z₁ ≤ bucketEdge (cfg.radix ^ k) M j ∧
    t.1 ∈ primeBucket (cfg.radix ^ k) M j ∧ t.2.2 ∈ primeBucket (cfg.radix ^ k) M j ∧ t.1 * t.2.2 ≤ D_max
  let S_p1 : ℕ × ℕ × ℕ → Prop := fun t => t.1 ≤ D_max ∧ (C.z₁ : ℝ) ≤ (t.1 : ℝ) ∧ (t.1 : ℝ) ≤ (C.z₁ : ℝ) * X ^ δ
  let S_q1 : ℕ × ℕ × ℕ → Prop := fun t => t.2.1 ≤ D_max ∧ (C.z₁ : ℝ) ≤ (t.2.1 : ℝ) ∧ (t.2.1 : ℝ) ≤ (C.z₁ : ℝ) * X ^ δ
  let S_r1 : ℕ × ℕ × ℕ → Prop := fun t => t.2.2 ≤ D_max ∧ (C.z₁ : ℝ) ≤ (t.2.2 : ℝ) ∧ (t.2.2 : ℝ) ≤ (C.z₁ : ℝ) * X ^ δ
  let S_p2 : ℕ × ℕ × ℕ → Prop := fun t => t.1 ≤ D_max ∧ (C.z₂ : ℝ) / X ^ δ ≤ (t.1 : ℝ) ∧ (t.1 : ℝ) ≤ (C.z₂ : ℝ)
  let S_pq3 : ℕ × ℕ × ℕ → Prop := fun t => t.2.1 * t.1 ≤ D_max ∧ (C.z₃ : ℝ) / (t.2.1 : ℝ) ≤ (t.1 : ℝ) ∧
    (t.1 : ℝ) ≤ (C.z₃ : ℝ) * X ^ (2 * δ) / (t.2.1 : ℝ)
  let S_pq5 : ℕ × ℕ × ℕ → Prop := fun t => t.2.1 * t.1 ≤ D_max ∧ (C.z₅ : ℝ) / (X ^ (2 * δ) * (t.2.1 : ℝ)) ≤ (t.1 : ℝ) ∧
    (t.1 : ℝ) ≤ (C.z₅ : ℝ) / (t.2.1 : ℝ)
  let S_pq26 : ℕ × ℕ × ℕ → Prop := fun t => t.2.1 * t.1 ≤ D_max ∧ (C.z₆ : ℝ) / ((t.2.1 : ℝ) * (t.2.1 : ℝ)) ≤ (t.1 : ℝ) ∧
    (t.1 : ℝ) ≤ (C.z₆ : ℝ) * X ^ (3 * δ) / ((t.2.1 : ℝ) * (t.2.1 : ℝ))
  let S_nearX : ℕ × ℕ × ℕ → Prop := fun t => X ≤ ((t.1 * t.2.1 * t.2.2 : ℕ) : ℝ) * (t.2.2 : ℝ) * X ^ (4 * δ)
  let S_prZ : ℕ → ℕ × ℕ × ℕ → Prop := fun Z t => t.1 * t.2.2 ≤ D_max ∧
    (Z : ℝ) / (X ^ (2 * δ) * (t.1 : ℝ)) ≤ (t.2.2 : ℝ) ∧ (t.2.2 : ℝ) ≤ (Z : ℝ) * X ^ (2 * δ) / (t.1 : ℝ)
  let S_qrZ : ℕ → ℕ × ℕ × ℕ → Prop := fun Z t => t.2.1 * t.2.2 ≤ D_max ∧
    (Z : ℝ) / (X ^ (2 * δ) * (t.2.1 : ℝ)) ≤ (t.2.2 : ℝ) ∧ (t.2.2 : ℝ) ≤ (Z : ℝ) * X ^ (2 * δ) / (t.2.1 : ℝ)
  have hcov_pt : ∀ t ∈ T_bad,
      termVal t ≤
        (if D_pq t then termVal t else 0) + (if D_qr t then termVal t else 0) + (if D_pr t then termVal t else 0) +
        (if S_p1 t then termVal t else 0) + (if S_q1 t then termVal t else 0) + (if S_r1 t then termVal t else 0) +
        (if S_p2 t then termVal t else 0) + (if S_pq3 t then termVal t else 0) + (if S_pq5 t then termVal t else 0) +
        (if S_pq26 t then termVal t else 0) + (if S_nearX t then termVal t else 0) +
        (∑ Z ∈ Z4, if S_prZ Z t then termVal t else 0) + (∑ Z ∈ Z4, if S_qrZ Z t then termVal t else 0) := by
    intro t ht
    have htv_nn : 0 ≤ termVal t := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hnn_ite : ∀ (P' : Prop) [Decidable P'], 0 ≤ if P' then termVal t else 0 := fun P' _ => by split_ifs <;> linarith
    have hnn_s1 : 0 ≤ ∑ Z ∈ Z4, if S_prZ Z t then termVal t else 0 := Finset.sum_nonneg fun _ _ => hnn_ite _
    have hnn_s2 : 0 ≤ ∑ Z ∈ Z4, if S_qrZ Z t then termVal t else 0 := Finset.sum_nonneg fun _ _ => hnn_ite _
    rcases Finset.mem_biUnion.mp ht with ⟨j, hj, hbox⟩
    have hj_rng := Finset.mem_product.mp (Finset.mem_filter.mp hj).1
    have hbox' := Finset.mem_filter.mp hbox
    have hcov := term4_bad_cover cfg hCX hM10000 hX_100 hgap hz1_lo hz2_lo hz2_hi hz3_lo hz3_hi hz5_hi hz6_hi
      hle_Dmax j (Finset.mem_range.mp (Finset.mem_product.mp hj_rng.1).1)
      (Finset.mem_range.mp (Finset.mem_product.mp hj_rng.1).2) (Finset.mem_filter.mp hj).2
      t (hT_mem t hbox'.1) (hT_P t hbox'.1) hbox'.2.1 hbox'.2.2.1 hbox'.2.2.2
    have hite_self : ∀ {P' : Prop} [Decidable P'], P' → termVal t ≤ if P' then termVal t else 0 := fun hP' => by
      split_ifs; exact le_rfl
    rcases hcov with h | h | h | h | h | h | h | h | h | h | h | ⟨Z, hZ, hS⟩ | ⟨Z, hZ, hS⟩
    · linarith only [hite_self (P' := D_pq t) h, hnn_ite (D_qr t), hnn_ite (D_pr t),
        hnn_ite (S_p1 t), hnn_ite (S_q1 t), hnn_ite (S_r1 t), hnn_ite (S_p2 t), hnn_ite (S_pq3 t), hnn_ite (S_pq5 t),
        hnn_ite (S_pq26 t), hnn_ite (S_nearX t), hnn_s1, hnn_s2]
    · linarith only [hite_self (P' := D_qr t) h, hnn_ite (D_pq t), hnn_ite (D_pr t),
        hnn_ite (S_p1 t), hnn_ite (S_q1 t), hnn_ite (S_r1 t), hnn_ite (S_p2 t), hnn_ite (S_pq3 t), hnn_ite (S_pq5 t),
        hnn_ite (S_pq26 t), hnn_ite (S_nearX t), hnn_s1, hnn_s2]
    · linarith only [hite_self (P' := D_pr t) h, hnn_ite (D_pq t), hnn_ite (D_qr t),
        hnn_ite (S_p1 t), hnn_ite (S_q1 t), hnn_ite (S_r1 t), hnn_ite (S_p2 t), hnn_ite (S_pq3 t), hnn_ite (S_pq5 t),
        hnn_ite (S_pq26 t), hnn_ite (S_nearX t), hnn_s1, hnn_s2]
    · linarith only [hite_self (P' := S_p1 t) h, hnn_ite (D_pq t), hnn_ite (D_qr t),
        hnn_ite (D_pr t), hnn_ite (S_q1 t), hnn_ite (S_r1 t), hnn_ite (S_p2 t), hnn_ite (S_pq3 t), hnn_ite (S_pq5 t),
        hnn_ite (S_pq26 t), hnn_ite (S_nearX t), hnn_s1, hnn_s2]
    · linarith only [hite_self (P' := S_q1 t) h, hnn_ite (D_pq t), hnn_ite (D_qr t),
        hnn_ite (D_pr t), hnn_ite (S_p1 t), hnn_ite (S_r1 t), hnn_ite (S_p2 t), hnn_ite (S_pq3 t), hnn_ite (S_pq5 t),
        hnn_ite (S_pq26 t), hnn_ite (S_nearX t), hnn_s1, hnn_s2]
    · linarith only [hite_self (P' := S_r1 t) h, hnn_ite (D_pq t), hnn_ite (D_qr t),
        hnn_ite (D_pr t), hnn_ite (S_p1 t), hnn_ite (S_q1 t), hnn_ite (S_p2 t), hnn_ite (S_pq3 t), hnn_ite (S_pq5 t),
        hnn_ite (S_pq26 t), hnn_ite (S_nearX t), hnn_s1, hnn_s2]
    · linarith only [hite_self (P' := S_p2 t) h, hnn_ite (D_pq t), hnn_ite (D_qr t),
        hnn_ite (D_pr t), hnn_ite (S_p1 t), hnn_ite (S_q1 t), hnn_ite (S_r1 t), hnn_ite (S_pq3 t), hnn_ite (S_pq5 t),
        hnn_ite (S_pq26 t), hnn_ite (S_nearX t), hnn_s1, hnn_s2]
    · linarith only [hite_self (P' := S_pq3 t) h, hnn_ite (D_pq t), hnn_ite (D_qr t),
        hnn_ite (D_pr t), hnn_ite (S_p1 t), hnn_ite (S_q1 t), hnn_ite (S_r1 t), hnn_ite (S_p2 t), hnn_ite (S_pq5 t),
        hnn_ite (S_pq26 t), hnn_ite (S_nearX t), hnn_s1, hnn_s2]
    · linarith only [hite_self (P' := S_pq5 t) h, hnn_ite (D_pq t), hnn_ite (D_qr t),
        hnn_ite (D_pr t), hnn_ite (S_p1 t), hnn_ite (S_q1 t), hnn_ite (S_r1 t), hnn_ite (S_p2 t), hnn_ite (S_pq3 t),
        hnn_ite (S_pq26 t), hnn_ite (S_nearX t), hnn_s1, hnn_s2]
    · linarith only [hite_self (P' := S_pq26 t) h, hnn_ite (D_pq t), hnn_ite (D_qr t),
        hnn_ite (D_pr t), hnn_ite (S_p1 t), hnn_ite (S_q1 t), hnn_ite (S_r1 t), hnn_ite (S_p2 t), hnn_ite (S_pq3 t),
        hnn_ite (S_pq5 t), hnn_ite (S_nearX t), hnn_s1, hnn_s2]
    · linarith only [hite_self (P' := S_nearX t) h, hnn_ite (D_pq t), hnn_ite (D_qr t),
        hnn_ite (D_pr t), hnn_ite (S_p1 t), hnn_ite (S_q1 t), hnn_ite (S_r1 t), hnn_ite (S_p2 t), hnn_ite (S_pq3 t),
        hnn_ite (S_pq5 t), hnn_ite (S_pq26 t), hnn_s1, hnn_s2]
    · have hle : termVal t ≤ ∑ Z' ∈ Z4, if S_prZ Z' t then termVal t else 0 :=
        (hite_self (P' := S_prZ Z t) hS).trans
          (Finset.single_le_sum (f := fun Z' => if S_prZ Z' t then termVal t else 0) (fun _ _ => hnn_ite _) hZ)
      linarith only [hle, hnn_ite (D_pq t), hnn_ite (D_qr t), hnn_ite (D_pr t), hnn_ite (S_p1 t), hnn_ite (S_q1 t),
        hnn_ite (S_r1 t), hnn_ite (S_p2 t), hnn_ite (S_pq3 t), hnn_ite (S_pq5 t), hnn_ite (S_pq26 t),
        hnn_ite (S_nearX t), hnn_s2]
    · have hle : termVal t ≤ ∑ Z' ∈ Z4, if S_qrZ Z' t then termVal t else 0 :=
        (hite_self (P' := S_qrZ Z t) hS).trans
          (Finset.single_le_sum (f := fun Z' => if S_qrZ Z' t then termVal t else 0) (fun _ _ => hnn_ite _) hZ)
      linarith only [hle, hnn_ite (D_pq t), hnn_ite (D_qr t), hnn_ite (D_pr t), hnn_ite (S_p1 t), hnn_ite (S_q1 t),
        hnn_ite (S_r1 t), hnn_ite (S_p2 t), hnn_ite (S_pq3 t), hnn_ite (S_pq5 t), hnn_ite (S_pq26 t),
        hnn_ite (S_nearX t), hnn_s1]
  have hsum_cov := Finset.sum_le_sum hcov_pt
  simp only [Finset.sum_add_distrib, ← Finset.sum_filter] at hsum_cov
  have hb_Dpq : ∑ t ∈ T_bad.filter D_pq, termVal t ≤ 20 * B_pair :=
    term4_diag_slot_le cfg hz1_20 T_bad termVal htv_z1 hB_pair (fun t => t.1) (fun t => t.2.1) (fun t => t.2.2)
      (fun t ht => ⟨rfl, hTbad_P t ht⟩) (fun ⟨a₁, b₁, c₁⟩ _ ⟨a₂, b₂, c₂⟩ _ h => by simpa using h)
  have hb_Dqr : ∑ t ∈ T_bad.filter D_qr, termVal t ≤ 20 * B_pair :=
    term4_diag_slot_le cfg hz1_20 T_bad termVal htv_z1 hB_pair (fun t => t.2.1) (fun t => t.2.2) (fun t => t.1)
      (fun t ht => ⟨by ring, (hTbad_P t ht).2.1, (hTbad_P t ht).2.2, (hTbad_P t ht).1⟩)
      (fun ⟨a₁, b₁, c₁⟩ _ ⟨a₂, b₂, c₂⟩ _ h => by simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl)
  have hb_Dpr : ∑ t ∈ T_bad.filter D_pr, termVal t ≤ 20 * B_pair :=
    term4_diag_slot_le cfg hz1_20 T_bad termVal htv_z1 hB_pair (fun t => t.1) (fun t => t.2.2) (fun t => t.2.1)
      (fun t ht => ⟨by ring, (hTbad_P t ht).1, (hTbad_P t ht).2.2, (hTbad_P t ht).2.1⟩)
      (fun ⟨a₁, b₁, c₁⟩ _ ⟨a₂, b₂, c₂⟩ _ h => by simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl)
  have hz1_pos : (0 : ℝ) < (C.z₁ : ℝ) := by exact_mod_cast (show 0 < C.z₁ by have := C.hz₁; omega)
  have hz2_pos : (0 : ℝ) < (C.z₂ : ℝ) := by exact_mod_cast (show 0 < C.z₂ by have := C.hz₁; have := C.h12; omega)
  have hz3_pos : (0 : ℝ) < (C.z₃ : ℝ) := by exact_mod_cast (show 0 < C.z₃ by have := C.hz₁; have := C.h12; have := C.h23; omega)
  have hz5_pos : (0 : ℝ) < (C.z₅ : ℝ) := by exact_mod_cast (show 0 < C.z₅ by have := C.hz₁; have := C.h12; have := C.h23; have := C.h34; have := C.h45; omega)
  have hz6_pos : (0 : ℝ) < (C.z₆ : ℝ) := by exact_mod_cast (show 0 < C.z₆ by have := C.hz₁; have := C.h12; have := C.h23; have := C.h34; have := C.h45; have := C.h56; omega)
  have hXδ1 : 1 ≤ X ^ δ := Real.one_le_rpow hX1 (by positivity)
  have hX2δ1 : 1 ≤ X ^ (2 * δ) := Real.one_le_rpow hX1 (by positivity)
  have hX3δ1 : 1 ≤ X ^ (3 * δ) := Real.one_le_rpow hX1 (by positivity)
  have hδ_nn : 0 ≤ δ := by dsimp [δ]; positivity
  have hb_s1 := hstrip1 (C.z₁ : ℝ) ((C.z₁ : ℝ) * X ^ δ) δ hz1_pos (le_mul_of_one_le_right hz1_pos.le hXδ1)
    hδ_nn (by linarith) le_rfl
  have hb_s2 := hstrip1 ((C.z₂ : ℝ) / X ^ δ) (C.z₂ : ℝ) δ (by positivity) (div_le_self hz2_pos.le hXδ1)
    hδ_nn (by linarith) (by rw [div_mul_cancel₀ _ (by positivity)])
  have hb_p1 : ∑ t ∈ T_bad.filter S_p1, termVal t ≤ 400 * B_strip :=
    term4_str1_slot_le cfg hz1_20 T_bad termVal htv_z1 hb_s1 (fun t => t.1) (fun t => t.2.1) (fun t => t.2.2)
      (fun t ht => ⟨rfl, hTbad_P t ht⟩) (fun ⟨a₁, b₁, c₁⟩ _ ⟨a₂, b₂, c₂⟩ _ h => by simpa using h)
  have hb_q1 : ∑ t ∈ T_bad.filter S_q1, termVal t ≤ 400 * B_strip :=
    term4_str1_slot_le cfg hz1_20 T_bad termVal htv_z1 hb_s1 (fun t => t.2.1) (fun t => t.1) (fun t => t.2.2)
      (fun t ht => ⟨by ring, (hTbad_P t ht).2.1, (hTbad_P t ht).1, (hTbad_P t ht).2.2⟩)
      (fun ⟨a₁, b₁, c₁⟩ _ ⟨a₂, b₂, c₂⟩ _ h => by simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl)
  have hb_r1 : ∑ t ∈ T_bad.filter S_r1, termVal t ≤ 400 * B_strip :=
    term4_str1_slot_le cfg hz1_20 T_bad termVal htv_z1 hb_s1 (fun t => t.2.2) (fun t => t.1) (fun t => t.2.1)
      (fun t ht => ⟨by ring, (hTbad_P t ht).2.2, (hTbad_P t ht).1, (hTbad_P t ht).2.1⟩)
      (fun ⟨a₁, b₁, c₁⟩ _ ⟨a₂, b₂, c₂⟩ _ h => by simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl)
  have hb_p2 : ∑ t ∈ T_bad.filter S_p2, termVal t ≤ 400 * B_strip :=
    term4_str1_slot_le cfg hz1_20 T_bad termVal htv_z1 hb_s2 (fun t => t.1) (fun t => t.2.1) (fun t => t.2.2)
      (fun t ht => ⟨rfl, hTbad_P t ht⟩) (fun ⟨a₁, b₁, c₁⟩ _ ⟨a₂, b₂, c₂⟩ _ h => by simpa using h)
  have hb_pq3 : ∑ t ∈ T_bad.filter S_pq3, termVal t ≤ 20 * B_strip :=
    term4_str2_slot_le cfg (fun q => (C.z₃ : ℝ) / (q : ℝ)) (fun q => (C.z₃ : ℝ) * X ^ (2 * δ) / (q : ℝ))
      hz1_20 T_bad termVal htv_z1
      (hstrip2 _ _ (2 * δ) (by positivity) (by linarith) fun q hq => by
        have hqp : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (hP_spec q hq).1.pos
        exact ⟨by positivity, div_le_div_of_nonneg_right (le_mul_of_one_le_right hz3_pos.le hX2δ1) hqp.le, by rw [div_mul_eq_mul_div]⟩)
      (fun t => t.2.1) (fun t => t.1) (fun t => t.2.2)
      (fun t ht => ⟨by ring, (hTbad_P t ht).2.1, (hTbad_P t ht).1, (hTbad_P t ht).2.2⟩)
      (fun ⟨a₁, b₁, c₁⟩ _ ⟨a₂, b₂, c₂⟩ _ h => by simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl)
  have hb_pq5 : ∑ t ∈ T_bad.filter S_pq5, termVal t ≤ 20 * B_strip :=
    term4_str2_slot_le cfg (fun q => (C.z₅ : ℝ) / (X ^ (2 * δ) * (q : ℝ))) (fun q => (C.z₅ : ℝ) / (q : ℝ))
      hz1_20 T_bad termVal htv_z1
      (hstrip2 _ _ (2 * δ) (by positivity) (by linarith) fun q hq => by
        have hqp : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (hP_spec q hq).1.pos
        refine ⟨by positivity, ?_, le_of_eq (by field_simp [hqp.ne', (show X ^ (2 * δ) ≠ 0 by positivity)])⟩
        rw [div_le_div_iff₀ (by positivity) hqp]; nlinarith [mul_le_mul_of_nonneg_left hX2δ1 hqp.le])
      (fun t => t.2.1) (fun t => t.1) (fun t => t.2.2)
      (fun t ht => ⟨by ring, (hTbad_P t ht).2.1, (hTbad_P t ht).1, (hTbad_P t ht).2.2⟩)
      (fun ⟨a₁, b₁, c₁⟩ _ ⟨a₂, b₂, c₂⟩ _ h => by simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl)
  have hb_pq26 : ∑ t ∈ T_bad.filter S_pq26, termVal t ≤ 20 * B_strip :=
    term4_str2_slot_le cfg (fun q => (C.z₆ : ℝ) / ((q : ℝ) * (q : ℝ))) (fun q => (C.z₆ : ℝ) * X ^ (3 * δ) / ((q : ℝ) * (q : ℝ)))
      hz1_20 T_bad termVal htv_z1
      (hstrip2 _ _ (3 * δ) (by positivity) (by linarith) fun q hq => by
        have hqp : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (hP_spec q hq).1.pos
        exact ⟨by positivity, div_le_div_of_nonneg_right (le_mul_of_one_le_right hz6_pos.le hX3δ1) (by positivity), by rw [div_mul_eq_mul_div]⟩)
      (fun t => t.2.1) (fun t => t.1) (fun t => t.2.2)
      (fun t ht => ⟨by ring, (hTbad_P t ht).2.1, (hTbad_P t ht).1, (hTbad_P t ht).2.2⟩)
      (fun ⟨a₁, b₁, c₁⟩ _ ⟨a₂, b₂, c₂⟩ _ h => by simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl)
  have hb_nearX : ∑ t ∈ T_bad.filter S_nearX, termVal t ≤ 400 * B_strip :=
    term4_nearX_le cfg hXgt1 hz1_20 (by linarith [hδ_le]) hle_Dmax T_bad
      (fun t ht => ⟨(hTbad_P t ht).1, (hTbad_P t ht).2.1, (hTbad_P t ht).2.2,
        hz3_lo.trans (Nat.cast_le.mpr (Finset.mem_filter.mp (hT_mem t (hTbad_all t ht)).1).2.2.1)⟩)
      (hstrip2 (fun r => (r : ℝ)) (fun r => (r : ℝ) * X ^ (4 * δ)) (4 * δ) (by positivity) (by linarith)
        fun r hr => ⟨by exact_mod_cast (hP_spec r hr).1.pos,
          le_mul_of_one_le_right (Nat.cast_nonneg _) (Real.one_le_rpow hX1 (by positivity)), le_rfl⟩)
  have hZ_pos : ∀ Z ∈ Z4, (0 : ℝ) < (Z : ℝ) := fun Z hZ => by
    simp only [Z4, Finset.mem_insert, Finset.mem_singleton] at hZ
    rcases hZ with rfl | rfl | rfl | rfl <;> assumption
  have hZ4_card : (Z4.card : ℝ) ≤ 4 := by
    have h1 : Z4.card ≤ 4 := by
      dsimp [Z4]
      calc ({C.z₂, C.z₃, C.z₅, C.z₆} : Finset ℕ).card ≤ ({C.z₃, C.z₅, C.z₆} : Finset ℕ).card + 1 := Finset.card_insert_le _ _
        _ ≤ (({C.z₅, C.z₆} : Finset ℕ).card + 1) + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
        _ ≤ ((({C.z₆} : Finset ℕ).card + 1) + 1) + 1 := Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1
        _ = 4 := by simp
    exact_mod_cast h1
  have hstrip_Z : ∀ Z ∈ Z4,
      ∑ a ∈ P, ∑ b ∈ P.filter (fun b => a * b ≤ D_max ∧ (Z : ℝ) / (X ^ (2 * δ) * (a : ℝ)) ≤ (b : ℝ) ∧
        (b : ℝ) ≤ (Z : ℝ) * X ^ (2 * δ) / (a : ℝ)),
        ∑ m ∈ siftSet (cfg.radix ^ k) (a * b) C.z₁, |cfg.weight k (a * b * m)| ≤ B_strip := by
    intro Z hZ
    have hZp := hZ_pos Z hZ
    exact hstrip2 (fun a => (Z : ℝ) / (X ^ (2 * δ) * (a : ℝ))) (fun a => (Z : ℝ) * X ^ (2 * δ) / (a : ℝ))
      (4 * δ) (by positivity) (by linarith only [hδ_nn]) fun a ha => by
      have hap : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (hP_spec a ha).1.pos
      have hpow : X ^ (2 * δ) * X ^ (2 * δ) = X ^ (4 * δ) := by rw [← Real.rpow_add hXpos]; ring_nf
      refine ⟨by positivity, ?_, ?_⟩
      · rw [div_le_div_iff₀ (by positivity) hap]
        have h1 : (1 : ℝ) ≤ X ^ (2 * δ) * X ^ (2 * δ) := one_le_mul_of_one_le_of_one_le hX2δ1 hX2δ1
        have h2 := mul_le_mul_of_nonneg_left h1 (mul_pos hZp hap).le
        have h3 : (Z : ℝ) * (a : ℝ) * (X ^ (2 * δ) * X ^ (2 * δ)) =
            (Z : ℝ) * X ^ (2 * δ) * (X ^ (2 * δ) * (a : ℝ)) := by ring
        linarith only [h2, h3]
      · rw [← hpow]; field_simp [hap.ne', (show X ^ (2 * δ) ≠ 0 by positivity)]; ring_nf; rfl
  have hb_prZ : ∑ t ∈ T_bad, ∑ Z ∈ Z4.filter (fun Z => S_prZ Z t), termVal t ≤ 80 * B_strip := by
    have hrew : ∑ t ∈ T_bad, ∑ Z ∈ Z4.filter (fun Z => S_prZ Z t), termVal t =
        ∑ Z ∈ Z4, ∑ t ∈ T_bad.filter (S_prZ Z), termVal t := by
      calc ∑ t ∈ T_bad, ∑ Z ∈ Z4.filter (fun Z => S_prZ Z t), termVal t
          = ∑ t ∈ T_bad, ∑ Z ∈ Z4, (if S_prZ Z t then termVal t else 0) :=
              Finset.sum_congr rfl fun t _ => Finset.sum_filter _ _
        _ = ∑ Z ∈ Z4, ∑ t ∈ T_bad, (if S_prZ Z t then termVal t else 0) := Finset.sum_comm
        _ = ∑ Z ∈ Z4, ∑ t ∈ T_bad.filter (S_prZ Z), termVal t :=
              Finset.sum_congr rfl fun Z _ => (Finset.sum_filter _ _).symm
    rw [hrew]
    calc ∑ Z ∈ Z4, ∑ t ∈ T_bad.filter (S_prZ Z), termVal t
        ≤ ∑ _Z ∈ Z4, 20 * B_strip := Finset.sum_le_sum fun Z hZ =>
          term4_str2_slot_le cfg _ _ hz1_20 T_bad termVal htv_z1 (hstrip_Z Z hZ)
            (fun t => t.1) (fun t => t.2.2) (fun t => t.2.1)
            (fun t ht => ⟨by ring, (hTbad_P t ht).1, (hTbad_P t ht).2.2, (hTbad_P t ht).2.1⟩)
            (fun ⟨a₁, b₁, c₁⟩ _ ⟨a₂, b₂, c₂⟩ _ h => by simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl)
      _ = (Z4.card : ℝ) * (20 * B_strip) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 4 * (20 * B_strip) := mul_le_mul_of_nonneg_right hZ4_card (by positivity)
      _ = 80 * B_strip := by ring
  have hb_qrZ : ∑ t ∈ T_bad, ∑ Z ∈ Z4.filter (fun Z => S_qrZ Z t), termVal t ≤ 80 * B_strip := by
    have hrew : ∑ t ∈ T_bad, ∑ Z ∈ Z4.filter (fun Z => S_qrZ Z t), termVal t =
        ∑ Z ∈ Z4, ∑ t ∈ T_bad.filter (S_qrZ Z), termVal t := by
      calc ∑ t ∈ T_bad, ∑ Z ∈ Z4.filter (fun Z => S_qrZ Z t), termVal t
          = ∑ t ∈ T_bad, ∑ Z ∈ Z4, (if S_qrZ Z t then termVal t else 0) :=
              Finset.sum_congr rfl fun t _ => Finset.sum_filter _ _
        _ = ∑ Z ∈ Z4, ∑ t ∈ T_bad, (if S_qrZ Z t then termVal t else 0) := Finset.sum_comm
        _ = ∑ Z ∈ Z4, ∑ t ∈ T_bad.filter (S_qrZ Z), termVal t :=
              Finset.sum_congr rfl fun Z _ => (Finset.sum_filter _ _).symm
    rw [hrew]
    calc ∑ Z ∈ Z4, ∑ t ∈ T_bad.filter (S_qrZ Z), termVal t
        ≤ ∑ _Z ∈ Z4, 20 * B_strip := Finset.sum_le_sum fun Z hZ =>
          term4_str2_slot_le cfg _ _ hz1_20 T_bad termVal htv_z1 (hstrip_Z Z hZ)
            (fun t => t.2.1) (fun t => t.2.2) (fun t => t.1)
            (fun t ht => ⟨by ring, (hTbad_P t ht).2.1, (hTbad_P t ht).2.2, (hTbad_P t ht).1⟩)
            (fun ⟨a₁, b₁, c₁⟩ _ ⟨a₂, b₂, c₂⟩ _ h => by simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl)
      _ = (Z4.card : ℝ) * (20 * B_strip) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 4 * (20 * B_strip) := mul_le_mul_of_nonneg_right hZ4_card (by positivity)
      _ = 80 * B_strip := by ring
  linarith only [hsum_cov, hb_Dpq, hb_Dqr, hb_Dpr, hb_p1, hb_q1, hb_r1, hb_p2, hb_pq3, hb_pq5, hb_pq26, hb_nearX, hb_prZ, hb_qrZ, hBs_nn]

end Term4BadSlots

section Term4Main

lemma term4_B_small (cfg : Profile) {k M : ℕ} {ε : ℝ} (hε : 0 < ε) (hM1 : 1 ≤ M) (hk1 : 1 ≤ k)
    (hM_eps : (10 : ℝ) ^ 25 / ε ≤ (M : ℝ)) (hk_big : (10 : ℝ) ^ 25 * (M : ℝ) / ε ≤ (k : ℝ)) :
    (4 * (10 : ℝ) ^ 18 / (M : ℝ) + 4 * (10 : ℝ) ^ 18 * (M : ℝ) / (k : ℝ) ^ 2 + 4 / (k : ℝ) ^ 2) *
        (cfg.mass k / (k : ℝ)) ≤ (ε / 100000) * (cfg.mass k / (k : ℝ)) ∧
    8 * (10 : ℝ) ^ 9 * (cfg.mass k / (k : ℝ)) *
        (6000 * (8 * ((2 : ℝ) / (M : ℝ)) + 1 / (M : ℝ)) + 6000 / (k : ℝ)) +
        40 * cfg.mass k / (k : ℝ) ^ 3 ≤ (ε / 1000000) * (cfg.mass k / (k : ℝ)) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hM1R : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
  have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hM' : (10 : ℝ) ^ 25 ≤ ε * (M : ℝ) := by have h := (div_le_iff₀ hε).mp hM_eps; linarith
  have hkb : (10 : ℝ) ^ 25 * (M : ℝ) ≤ ε * (k : ℝ) := by have h := (div_le_iff₀ hε).mp hk_big; linarith
  have hkk : (k : ℝ) ≤ (k : ℝ) ^ 2 := by rw [sq]; exact le_mul_of_one_le_right hkpos.le hk1R
  have hεkk : ε * (k : ℝ) ≤ ε * (k : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hkk hε.le
  have h10k : (10 : ℝ) ^ 25 ≤ ε * (k : ℝ) := (le_mul_of_one_le_right (by norm_num) hM1R).trans hkb
  have h10k2 : (10 : ℝ) ^ 25 ≤ ε * (k : ℝ) ^ 2 := h10k.trans hεkk
  have h10Mk2 : (10 : ℝ) ^ 25 * (M : ℝ) ≤ ε * (k : ℝ) ^ 2 := hkb.trans hεkk
  constructor
  · refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (cfg.pos k).le (Nat.cast_nonneg k))
    have h1 : 4 * (10 : ℝ) ^ 18 / (M : ℝ) ≤ ε / 300000 := by
      rw [div_le_iff₀ hMpos]; nlinarith
    have h2 : 4 * (10 : ℝ) ^ 18 * (M : ℝ) / (k : ℝ) ^ 2 ≤ ε / 300000 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have h3 : 4 / (k : ℝ) ^ 2 ≤ ε / 300000 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith
  · have hrew : 8 * (10 : ℝ) ^ 9 * (cfg.mass k / (k : ℝ)) *
          (6000 * (8 * ((2 : ℝ) / (M : ℝ)) + 1 / (M : ℝ)) + 6000 / (k : ℝ)) +
          40 * cfg.mass k / (k : ℝ) ^ 3 =
        (816 * (10 : ℝ) ^ 12 / (M : ℝ) + 48 * (10 : ℝ) ^ 12 / (k : ℝ) + 40 / (k : ℝ) ^ 2) *
          (cfg.mass k / (k : ℝ)) := by field_simp [hkpos.ne', hMpos.ne']; ring
    rw [hrew]; refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (cfg.pos k).le (Nat.cast_nonneg k))
    have h1 : 816 * (10 : ℝ) ^ 12 / (M : ℝ) ≤ ε / 3000000 := by rw [div_le_iff₀ hMpos]; nlinarith
    have h2 : 48 * (10 : ℝ) ^ 12 / (k : ℝ) ≤ ε / 3000000 := by rw [div_le_iff₀ hkpos]; nlinarith
    have h3 : 40 / (k : ℝ) ^ 2 ≤ ε / 3000000 := by rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith

lemma term4_good_split_le (cfg : Profile) {k M : ℕ} {ε : ℝ} {C : HarmanCutoffs}
    (hε : 0 < ε) (hCX : C.X = cfg.radix ^ k) (hM1 : 1 ≤ M)
    (hz1_2500 : ((cfg.radix ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2500) ≤ (C.z₁ : ℝ))
    (hz1_20 : ((cfg.radix ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 20) ≤ (C.z₁ : ℝ))
    (hz2_lo : ((cfg.radix ^ k : ℕ) : ℝ) ^ ((36005 : ℝ) / 100000) ≤ (C.z₂ : ℝ))
    (hz3_hi : (C.z₃ : ℝ) ≤ ((cfg.radix ^ k : ℕ) : ℝ) ^ ((42495 : ℝ) / 100000))
    (hz5_lo : ((cfg.radix ^ k : ℕ) : ℝ) ^ ((57505 : ℝ) / 100000) ≤ (C.z₅ : ℝ))
    (hz6_hi : (C.z₆ : ℝ) ≤ ((cfg.radix ^ k : ℕ) : ℝ) ^ ((63991 : ℝ) / 100000))
    (hsum_inv : ∑ p ∈ primeIco C.z₁ (cfg.radix ^ k), (1 : ℝ) / (p : ℝ) ≤ 4)
    (T_all : Finset (ℕ × ℕ × ℕ))
    (hT_iff : ∀ t, t ∈ T_all ↔ (t.1, t.2.1) ∈ reg2 C ∧
      t.2.2 ∈ primeIco t.2.1 (Nat.sqrt (C.X / (t.1 * t.2.1)) + 1) ∧ ¬ noTypeII3 C t.1 t.2.1 t.2.2)
    (hT_P : ∀ t ∈ T_all, t.1 ∈ primeIco C.z₁ (cfg.radix ^ k) ∧ t.2.1 ∈ primeIco C.z₁ (cfg.radix ^ k) ∧
      t.2.2 ∈ primeIco C.z₁ (cfg.radix ^ k))
    (htII : ∀ (z L : ℕ) (U_set V_set : Finset ℕ) (α_u β_v : ℕ → ℝ),
      ((cfg.radix ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2500) ≤ (z : ℝ) → z ≤ L →
      ((∀ u ∈ U_set, ((cfg.radix ^ k : ℕ) : ℝ) ^ ((36005 : ℝ) / 100000) ≤ (u : ℝ) ∧
          (u : ℝ) ≤ ((cfg.radix ^ k : ℕ) : ℝ) ^ ((42495 : ℝ) / 100000)) ∨
        (∀ u ∈ U_set, ((cfg.radix ^ k : ℕ) : ℝ) ^ ((57505 : ℝ) / 100000) ≤ (u : ℝ) ∧
          (u : ℝ) ≤ ((cfg.radix ^ k : ℕ) : ℝ) ^ ((63991 : ℝ) / 100000))) →
      (∀ u ∈ U_set, 1 ≤ u ∧ isRough z u ∧ |α_u u| ≤ (1 : ℝ)) →
      (∀ v ∈ V_set, 1 ≤ v ∧ isRough z v ∧ |β_v v| ≤ (1 : ℝ)) →
      (∀ m < cfg.radix ^ k, ∑ v ∈ V_set.filter (fun v => v ∣ m ∧ 2 ≤ m / v ∧ isRough L (m / v)), |β_v v| ≤ (500 : ℝ)) →
      (∑ u ∈ U_set, (1 : ℝ) / (u : ℝ)) * (∑ v ∈ V_set, (1 : ℝ) / (v : ℝ)) ≤ (4096 : ℝ) →
      ∑ v ∈ V_set, (1 : ℝ) / (v : ℝ) ≤ (4096 : ℝ) →
      |∑ u ∈ U_set, ∑ v ∈ V_set, ∑ n ∈ (siftSet (cfg.radix ^ k) (u * v) L).erase 1,
        α_u u * β_v v * cfg.weight k (u * v * n)| ≤
        (ε / (10 * (M : ℝ) ^ 3)) * (cfg.mass k / (k : ℝ))) :
    let J3 := (Finset.range M ×ˢ Finset.range M) ×ˢ Finset.range M
    let box3 : (ℕ × ℕ) × ℕ → Finset (ℕ × ℕ × ℕ) := fun j =>
      T_all.filter (fun t => t.1 ∈ primeBucket (cfg.radix ^ k) M j.1.1 ∧
        t.2.1 ∈ primeBucket (cfg.radix ^ k) M j.1.2 ∧ t.2.2 ∈ primeBucket (cfg.radix ^ k) M j.2)
    |∑ t ∈ T_all, ∑ n ∈ (siftSet (cfg.radix ^ k) (t.1 * t.2.1 * t.2.2) t.2.2).erase 1,
        cfg.weight k (t.1 * t.2.1 * t.2.2 * n)| ≤
      (ε / 10) * (cfg.mass k / (k : ℝ)) +
      |∑ j ∈ J3.filter (fun j => isGood3 C M j.1.1 j.1.2 j.2),
        ∑ t ∈ box3 j, ∑ n ∈ (siftSet (cfg.radix ^ k) (t.1 * t.2.1 * t.2.2) t.2.2 \
            siftSet (cfg.radix ^ k) (t.1 * t.2.1 * t.2.2) (bucketEdge (cfg.radix ^ k) M (j.2 + 1))).erase 1,
          cfg.weight k (t.1 * t.2.1 * t.2.2 * n)| +
      |∑ j ∈ J3.filter (fun j => ¬ isGood3 C M j.1.1 j.1.2 j.2),
        ∑ t ∈ box3 j, ∑ n ∈ (siftSet (cfg.radix ^ k) (t.1 * t.2.1 * t.2.2) t.2.2).erase 1,
          cfg.weight k (t.1 * t.2.1 * t.2.2 * n)| := by
  classical
  intro J3 box3
  have hX1N : 1 ≤ cfg.radix ^ k := Nat.one_le_pow k cfg.radix (lt_of_lt_of_le (by decide : 0 < 16) cfg.large)
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
  set ε_box : ℝ := ε / (10 * (M : ℝ) ^ 3)
  have hpart_T : ∑ t ∈ T_all, ∑ n ∈ (siftSet (cfg.radix ^ k) (t.1 * t.2.1 * t.2.2) t.2.2).erase 1,
        cfg.weight k (t.1 * t.2.1 * t.2.2 * n) =
      ∑ j ∈ J3, ∑ t ∈ box3 j, ∑ n ∈ (siftSet (cfg.radix ^ k) (t.1 * t.2.1 * t.2.2) t.2.2).erase 1,
        cfg.weight k (t.1 * t.2.1 * t.2.2 * n) := by
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext t; simp only [Finset.mem_biUnion, box3, J3, Finset.mem_product, Finset.mem_range, Finset.mem_filter]
      constructor
      · intro ht
        have hPt := hT_P t ht
        have hp' := Finset.mem_filter.mp hPt.1; have hq' := Finset.mem_filter.mp hPt.2.1; have hr' := Finset.mem_filter.mp hPt.2.2
        obtain ⟨jp, hjp, hp1, hp2⟩ := exists_unique_bucketEdge hX1N hM1 hp'.2.one_le (Finset.mem_Ico.mp hp'.1).2
        obtain ⟨jq, hjq, hq1, hq2⟩ := exists_unique_bucketEdge hX1N hM1 hq'.2.one_le (Finset.mem_Ico.mp hq'.1).2
        obtain ⟨jr, hjr, hr1, hr2⟩ := exists_unique_bucketEdge hX1N hM1 hr'.2.one_le (Finset.mem_Ico.mp hr'.1).2
        exact ⟨((jp, jq), jr), ⟨⟨hjp, hjq⟩, hjr⟩, ht, mem_primeBucket.mpr ⟨hp1, hp2, hp'.2⟩,
          mem_primeBucket.mpr ⟨hq1, hq2, hq'.2⟩, mem_primeBucket.mpr ⟨hr1, hr2, hr'.2⟩⟩
      · rintro ⟨_, _, ht, _, _, _⟩; exact ht
    · intro j₁ _ j₂ _ hne
      dsimp only [Function.onFun, box3]
      rw [Finset.disjoint_left]; intro t ht₁ ht₂
      have h1 := (Finset.mem_filter.mp ht₁).2; have h2 := (Finset.mem_filter.mp ht₂).2
      have ej1 := bucketEdge_idx_unique hX1N hM1 ⟨(mem_primeBucket.mp h1.1).1, (mem_primeBucket.mp h1.1).2.1⟩
        ⟨(mem_primeBucket.mp h2.1).1, (mem_primeBucket.mp h2.1).2.1⟩
      have ej2 := bucketEdge_idx_unique hX1N hM1 ⟨(mem_primeBucket.mp h1.2.1).1, (mem_primeBucket.mp h1.2.1).2.1⟩
        ⟨(mem_primeBucket.mp h2.2.1).1, (mem_primeBucket.mp h2.2.1).2.1⟩
      have ej3 := bucketEdge_idx_unique hX1N hM1 ⟨(mem_primeBucket.mp h1.2.2).1, (mem_primeBucket.mp h1.2.2).2.1⟩
        ⟨(mem_primeBucket.mp h2.2.2).1, (mem_primeBucket.mp h2.2.2).2.1⟩
      rcases j₁ with ⟨⟨a₁, b₁⟩, c₁⟩; rcases j₂ with ⟨⟨a₂, b₂⟩, c₂⟩
      dsimp only at ej1 ej2 ej3; subst ej1; subst ej2; subst ej3; exact hne rfl
  rw [hpart_T, sum_split_pred J3 (fun j => isGood3 C M j.1.1 j.1.2 j.2)]
  have hgood_split : ∑ j ∈ J3.filter (fun j => isGood3 C M j.1.1 j.1.2 j.2),
        ∑ t ∈ box3 j, ∑ n ∈ (siftSet (cfg.radix ^ k) (t.1 * t.2.1 * t.2.2) t.2.2).erase 1,
          cfg.weight k (t.1 * t.2.1 * t.2.2 * n) =
      (∑ j ∈ J3.filter (fun j => isGood3 C M j.1.1 j.1.2 j.2),
        ∑ p ∈ primeBucket (cfg.radix ^ k) M j.1.1, ∑ q ∈ primeBucket (cfg.radix ^ k) M j.1.2, ∑ r ∈ primeBucket (cfg.radix ^ k) M j.2,
          ∑ n ∈ (siftSet (cfg.radix ^ k) (p * q * r) (bucketEdge (cfg.radix ^ k) M (j.2 + 1))).erase 1,
            cfg.weight k (p * q * r * n)) +
      (∑ j ∈ J3.filter (fun j => isGood3 C M j.1.1 j.1.2 j.2),
        ∑ t ∈ box3 j, ∑ n ∈ (siftSet (cfg.radix ^ k) (t.1 * t.2.1 * t.2.2) t.2.2 \
            siftSet (cfg.radix ^ k) (t.1 * t.2.1 * t.2.2) (bucketEdge (cfg.radix ^ k) M (j.2 + 1))).erase 1,
          cfg.weight k (t.1 * t.2.1 * t.2.2 * n)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_g : isGood3 C M j.1.1 j.1.2 j.2 := (Finset.mem_filter.mp hj).2
    have hbox_eq : box3 j = ((primeBucket (cfg.radix ^ k) M j.1.1 ×ˢ primeBucket (cfg.radix ^ k) M j.1.2) ×ˢ
        primeBucket (cfg.radix ^ k) M j.2).image (fun y => (y.1.1, y.1.2, y.2)) := by
      ext ⟨p, q, r⟩
      simp only [box3, Finset.mem_filter, Finset.mem_image, Finset.mem_product, Prod.mk.injEq]
      constructor
      · rintro ⟨_, hp, hq, hr⟩; exact ⟨⟨⟨p, q⟩, r⟩, ⟨⟨hp, hq⟩, hr⟩, rfl, rfl, rfl⟩
      · rintro ⟨⟨⟨p', q'⟩, r'⟩, ⟨⟨hp, hq⟩, hr⟩, rfl, rfl, rfl⟩
        exact ⟨(hT_iff (p', q', r')).mpr (mem_term4_of_isGood3 (hCX ▸ hX1N) hM1 hj_g (hCX ▸ hp) (hCX ▸ hq) (hCX ▸ hr)),
          hp, hq, hr⟩
    have hsum_box : ∑ t ∈ box3 j, ∑ n ∈ (siftSet (cfg.radix ^ k) (t.1 * t.2.1 * t.2.2) (bucketEdge (cfg.radix ^ k) M (j.2 + 1))).erase 1,
          cfg.weight k (t.1 * t.2.1 * t.2.2 * n) =
        ∑ p ∈ primeBucket (cfg.radix ^ k) M j.1.1, ∑ q ∈ primeBucket (cfg.radix ^ k) M j.1.2, ∑ r ∈ primeBucket (cfg.radix ^ k) M j.2,
          ∑ n ∈ (siftSet (cfg.radix ^ k) (p * q * r) (bucketEdge (cfg.radix ^ k) M (j.2 + 1))).erase 1,
            cfg.weight k (p * q * r * n) := by
      rw [hbox_eq, Finset.sum_image (fun a _ b _ h => by
        rcases a with ⟨⟨a1, a2⟩, a3⟩; rcases b with ⟨⟨b1, b2⟩, b3⟩
        simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl),
        Finset.sum_product, Finset.sum_product]
    rw [← hsum_box, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t ht => ?_
    have htr := mem_primeBucket.mp (Finset.mem_filter.mp ht).2.2.2
    have hsub_e : (siftSet (cfg.radix ^ k) (t.1 * t.2.1 * t.2.2) (bucketEdge (cfg.radix ^ k) M (j.2 + 1))).erase 1 ⊆
        (siftSet (cfg.radix ^ k) (t.1 * t.2.1 * t.2.2) t.2.2).erase 1 :=
      Finset.erase_subset_erase 1 (siftSet_subset_of_le htr.2.1.le)
    have heq_sd : ((siftSet (cfg.radix ^ k) (t.1 * t.2.1 * t.2.2) t.2.2).erase 1) \
          ((siftSet (cfg.radix ^ k) (t.1 * t.2.1 * t.2.2) (bucketEdge (cfg.radix ^ k) M (j.2 + 1))).erase 1) =
        (siftSet (cfg.radix ^ k) (t.1 * t.2.1 * t.2.2) t.2.2 \
          siftSet (cfg.radix ^ k) (t.1 * t.2.1 * t.2.2) (bucketEdge (cfg.radix ^ k) M (j.2 + 1))).erase 1 := by
      ext n; simp only [Finset.mem_sdiff, Finset.mem_erase]; tauto
    rw [← Finset.sum_sdiff hsub_e, heq_sd, add_comm]
  rw [hgood_split]
  have hgood_off_bd : |∑ j ∈ J3.filter (fun j => isGood3 C M j.1.1 j.1.2 j.2),
        ∑ p ∈ primeBucket (cfg.radix ^ k) M j.1.1, ∑ q ∈ primeBucket (cfg.radix ^ k) M j.1.2, ∑ r ∈ primeBucket (cfg.radix ^ k) M j.2,
          ∑ n ∈ (siftSet (cfg.radix ^ k) (p * q * r) (bucketEdge (cfg.radix ^ k) M (j.2 + 1))).erase 1,
            cfg.weight k (p * q * r * n)| ≤ (ε / 10) * (cfg.mass k / (k : ℝ)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hcard_le : ((J3.filter (fun j => isGood3 C M j.1.1 j.1.2 j.2)).card : ℝ) ≤ (M : ℝ) ^ 3 := by
      have h1 : (J3.filter (fun j => isGood3 C M j.1.1 j.1.2 j.2)).card ≤ J3.card := Finset.card_filter_le _ _
      have h2 : J3.card = M * M * M := by simp [J3]
      exact_mod_cast (show (J3.filter (fun j => isGood3 C M j.1.1 j.1.2 j.2)).card ≤ M ^ 3 by
        rw [pow_three, ← mul_assoc]; exact h1.trans h2.le)
    calc ∑ j ∈ J3.filter (fun j => isGood3 C M j.1.1 j.1.2 j.2),
          |∑ p ∈ primeBucket (cfg.radix ^ k) M j.1.1, ∑ q ∈ primeBucket (cfg.radix ^ k) M j.1.2, ∑ r ∈ primeBucket (cfg.radix ^ k) M j.2,
            ∑ n ∈ (siftSet (cfg.radix ^ k) (p * q * r) (bucketEdge (cfg.radix ^ k) M (j.2 + 1))).erase 1,
              cfg.weight k (p * q * r * n)|
        ≤ ∑ _j ∈ J3.filter (fun j => isGood3 C M j.1.1 j.1.2 j.2), ε_box * (cfg.mass k / (k : ℝ)) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj' := Finset.mem_filter.mp hj
          rcases Finset.mem_product.mp hj'.1 with ⟨hjpq, hjr⟩
          rcases Finset.mem_product.mp hjpq with ⟨hjp, hjq⟩
          exact term4_good_box_le cfg hCX hM1 (Finset.mem_range.mp hjp) (Finset.mem_range.mp hjq) (Finset.mem_range.mp hjr)
            hz1_2500 hz1_20 hz2_lo hz3_hi hz5_lo hz6_hi hsum_inv hj'.2 htII
      _ = ((J3.filter (fun j => isGood3 C M j.1.1 j.1.2 j.2)).card : ℝ) * (ε_box * (cfg.mass k / (k : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (M : ℝ) ^ 3 * (ε_box * (cfg.mass k / (k : ℝ))) :=
          mul_le_mul_of_nonneg_right hcard_le (mul_nonneg (by positivity) (div_nonneg (cfg.pos k).le (Nat.cast_nonneg k)))
      _ = (ε / 10) * (cfg.mass k / (k : ℝ)) := by dsimp [ε_box]; field_simp [hMpos.ne']
  linarith [abs_add_le
    ((∑ j ∈ J3.filter (fun j => isGood3 C M j.1.1 j.1.2 j.2),
      ∑ p ∈ primeBucket (cfg.radix ^ k) M j.1.1, ∑ q ∈ primeBucket (cfg.radix ^ k) M j.1.2, ∑ r ∈ primeBucket (cfg.radix ^ k) M j.2,
        ∑ n ∈ (siftSet (cfg.radix ^ k) (p * q * r) (bucketEdge (cfg.radix ^ k) M (j.2 + 1))).erase 1,
          cfg.weight k (p * q * r * n)) +
     (∑ j ∈ J3.filter (fun j => isGood3 C M j.1.1 j.1.2 j.2),
      ∑ t ∈ box3 j, ∑ n ∈ (siftSet (cfg.radix ^ k) (t.1 * t.2.1 * t.2.2) t.2.2 \
          siftSet (cfg.radix ^ k) (t.1 * t.2.1 * t.2.2) (bucketEdge (cfg.radix ^ k) M (j.2 + 1))).erase 1,
        cfg.weight k (t.1 * t.2.1 * t.2.2 * n)))
    (∑ j ∈ J3.filter (fun j => ¬ isGood3 C M j.1.1 j.1.2 j.2),
      ∑ t ∈ box3 j, ∑ n ∈ (siftSet (cfg.radix ^ k) (t.1 * t.2.1 * t.2.2) t.2.2).erase 1,
        cfg.weight k (t.1 * t.2.1 * t.2.2 * n)),
    abs_add_le
    (∑ j ∈ J3.filter (fun j => isGood3 C M j.1.1 j.1.2 j.2),
      ∑ p ∈ primeBucket (cfg.radix ^ k) M j.1.1, ∑ q ∈ primeBucket (cfg.radix ^ k) M j.1.2, ∑ r ∈ primeBucket (cfg.radix ^ k) M j.2,
        ∑ n ∈ (siftSet (cfg.radix ^ k) (p * q * r) (bucketEdge (cfg.radix ^ k) M (j.2 + 1))).erase 1,
          cfg.weight k (p * q * r * n))
    (∑ j ∈ J3.filter (fun j => isGood3 C M j.1.1 j.1.2 j.2),
      ∑ t ∈ box3 j, ∑ n ∈ (siftSet (cfg.radix ^ k) (t.1 * t.2.1 * t.2.2) t.2.2 \
          siftSet (cfg.radix ^ k) (t.1 * t.2.1 * t.2.2) (bucketEdge (cfg.radix ^ k) M (j.2 + 1))).erase 1,
        cfg.weight k (t.1 * t.2.1 * t.2.2 * n)),
    hgood_off_bd]

theorem eventually_harmanTypeII_term4_le (cfg : Profile) {ε : ℝ} (hε : 0 < ε) :
    ∃ K₀ : ℕ, 500000 ≤ K₀ ∧ ∀ k : ℕ, K₀ ≤ k → ∀ (hX : 2 ^ 40 ≤ cfg.radix ^ k),
      let C := maynardDecimalCutoffs (cfg.radix ^ k) hX
      |∑ x ∈ reg2 C,
          ∑ r ∈ (primeIco x.2 (Nat.sqrt (C.X / (x.1 * x.2)) + 1)).filter
            (fun r => ¬ noTypeII3 C x.1 x.2 r),
            siftSum (cfg.weight k) C.X (x.1 * x.2 * r) r| ≤
        ε * (cfg.mass k / (k : ℝ)) := by
  classical
  obtain ⟨M, hM_eq⟩ : ∃ M : ℕ, M = max (Nat.ceil (10 ^ 25 / ε)) 10000 := ⟨_, rfl⟩
  have hM10000 : 10000 ≤ M := by rw [hM_eq]; exact le_max_right _ _
  have hM1 : 1 ≤ M := by omega
  have hM_eps : (10 : ℝ) ^ 25 / ε ≤ (M : ℝ) := by
    rw [hM_eq]; exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_left _ _))
  clear hM_eq
  set ε_box : ℝ := ε / (10 * (M : ℝ) ^ 3)
  have hε_box : 0 < ε_box := by dsimp [ε_box]; positivity
  obtain ⟨K_cut, hK_cut500, hK_cut⟩ := maynardDecimalCutoffs_eventually_bounds cfg
  obtain ⟨K_pi, _, hK_pi⟩ := eventually_primeIco_inv_bounds cfg
  obtain ⟨K_sm, _, hK_sm⟩ := harmanWeight_small_d_sum_le cfg (ε := ε / 10) (C_w := 6) (by positivity) (by norm_num)
  obtain ⟨_, _, hK_pair_fn⟩ := prime_pair_same_bucket_brun_le cfg
  obtain ⟨K_pair, _, hK_pair⟩ := hK_pair_fn M hM1
  obtain ⟨K_pin, _, hK_pin⟩ := pinned_prime_strip_brun_le cfg
  obtain ⟨K_tII, _, hK_tII⟩ := typeII_uncoupled_siftSet_le cfg hε_box (C_w := 1) (C_mult := 500) (C_UV := 4096)
    le_rfl (by norm_num) (by norm_num)
  obtain ⟨K_gap, hK_gap⟩ := eventually_poly_le_pow10_rpow cfg (2 : ℝ) 0 (show (0 : ℝ) < 1 / (M : ℝ) by positivity)
  obtain ⟨K_100, hK_100⟩ := eventually_poly_le_pow10_rpow cfg (2 : ℝ) 0 (show (0 : ℝ) < 1 / 100 by norm_num)
  set K_k2 : ℕ := Nat.ceil (10 ^ 25 * (M : ℝ) / ε) + 500000
  set K_all : ℕ := max (max (max K_cut K_pi) (max K_sm K_pair))
    (max (max K_pin K_tII) (max (max K_gap K_100) K_k2))
  refine ⟨K_all, le_trans hK_cut500 (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))), fun k hk hX => ?_⟩
  have hk_cut : K_cut ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hk)
  have hk_pi : K_pi ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hk)
  have hk_sm : K_sm ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hk)
  have hk_pair : K_pair ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hk)
  have hk_pin : K_pin ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hk)
  have hk_tII : K_tII ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hk)
  have hk_gap : K_gap ≤ k := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hk)))
  have hk_100 : K_100 ≤ k := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hk)))
  have hk_k2 : K_k2 ≤ k := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hk))
  have hk500 : 500000 ≤ k := le_trans hK_cut500 hk_cut
  have hMass : 0 < cfg.mass k := cfg.pos k
  set X : ℝ := ((cfg.radix ^ k : ℕ) : ℝ)
  have hX1 : 1 ≤ X := by dsimp [X]; exact_mod_cast Nat.one_le_pow k cfg.radix (lt_of_lt_of_le (by decide : 0 < 16) cfg.large)
  have hXpos : 0 < X := lt_of_lt_of_le zero_lt_one hX1
  have hgap : (2 : ℝ) ≤ X ^ ((1 : ℝ) / (M : ℝ)) := by
    have h := hK_gap k hk_gap; rwa [pow_zero, mul_one] at h
  have hX_100 : (2 : ℝ) ≤ X ^ ((1 : ℝ) / 100) := by
    have h := hK_100 k hk_100; rwa [pow_zero, mul_one] at h
  obtain ⟨C, hC_eq⟩ : ∃ C : HarmanCutoffs, C = maynardDecimalCutoffs (cfg.radix ^ k) hX := ⟨_, rfl⟩
  have hcut := hK_cut k hk_cut hX
  dsimp only
  rw [← hC_eq] at hcut ⊢
  rcases hcut with ⟨_, _, _, hz1_20, hz1_lo, _, hz2_lo, hz2_hi, hz3_lo, hz3_hi,
    hz5_lo, hz5_hi, _, hz6_hi, _, _, _, _⟩
  have hCX : C.X = cfg.radix ^ k := by rw [hC_eq]; rfl
  have hz1_2500 : X ^ ((1 : ℝ) / 2500) ≤ (C.z₁ : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)).trans hz1_20
  have hz1_X : C.z₁ ≤ cfg.radix ^ k := by rw [← hCX]; exact le_trans C.h12 (le_trans C.h23 (le_trans C.h34 (le_trans C.h45 (le_trans C.h56 C.h6X))))
  have hsum_inv : ∑ p ∈ primeIco C.z₁ (cfg.radix ^ k), (1 : ℝ) / (p : ℝ) ≤ 4 := by
    have hpi := (hK_pi k hk_pi).2.1
    have hz1_eq : C.z₁ = ⌊X ^ ((648 : ℝ) / 10000)⌋₊ := by
      rw [hC_eq]; dsimp [maynardDecimalCutoffs, maynardParamCutoffs, X]; congr 2; norm_num
    rwa [hz1_eq]
  clear hC_eq
  set P := primeIco C.z₁ (cfg.radix ^ k)
  set D_max : ℕ := ⌊X ^ ((6445 : ℝ) / 10000)⌋₊
  have hD_max : (D_max : ℝ) ≤ X ^ ((6445 : ℝ) / 10000) := Nat.floor_le (by positivity)
  have hle_Dmax : ∀ {n : ℕ}, (n : ℝ) ≤ X ^ ((644 : ℝ) / 1000) → n ≤ D_max := fun {n} hn =>
    Nat.le_floor (hn.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)))
  set δ : ℝ := (2 : ℝ) / (M : ℝ)
  obtain ⟨T_all, hT_all_eq⟩ : ∃ T : Finset (ℕ × ℕ × ℕ), T =
      ((reg2 C).sigma (fun x => (primeIco x.2 (Nat.sqrt (C.X / (x.1 * x.2)) + 1)).filter
        (fun r => ¬ noTypeII3 C x.1 x.2 r))).image (fun y => (y.1.1, y.1.2, y.2)) := ⟨_, rfl⟩
  have hT_rew : ∑ x ∈ reg2 C, ∑ r ∈ (primeIco x.2 (Nat.sqrt (C.X / (x.1 * x.2)) + 1)).filter
        (fun r => ¬ noTypeII3 C x.1 x.2 r), siftSum (cfg.weight k) C.X (x.1 * x.2 * r) r =
      ∑ t ∈ T_all, siftSum (cfg.weight k) (cfg.radix ^ k) (t.1 * t.2.1 * t.2.2) t.2.2 := by
    symm; rw [hT_all_eq]
    rw [Finset.sum_image (fun a _ b _ h => by
      rcases a with ⟨⟨a1, a2⟩, a3⟩; rcases b with ⟨⟨b1, b2⟩, b3⟩
      simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl)]
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun r _ => by rw [hCX]
  rw [hT_rew]
  have hT_iff : ∀ t, t ∈ T_all ↔ (t.1, t.2.1) ∈ reg2 C ∧
      t.2.2 ∈ primeIco t.2.1 (Nat.sqrt (C.X / (t.1 * t.2.1)) + 1) ∧ ¬ noTypeII3 C t.1 t.2.1 t.2.2 := by
    intro ⟨p, q, r⟩; rw [hT_all_eq]
    simp only [Finset.mem_image, Finset.mem_sigma, Finset.mem_filter, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨p', q'⟩, r'⟩, ⟨hpq, hr, hnot3⟩, rfl, rfl, rfl⟩; exact ⟨hpq, hr, hnot3⟩
    · rintro ⟨hpq, hr, hnot3⟩; exact ⟨⟨(p, q), r⟩, ⟨hpq, hr, hnot3⟩, rfl, rfl, rfl⟩
  clear hT_all_eq
  have hT_P : ∀ t ∈ T_all, t.1 ∈ P ∧ t.2.1 ∈ P ∧ t.2.2 ∈ P ∧ t.1 * t.2.1 * t.2.2 * t.2.2 ≤ cfg.radix ^ k ∧
      t.1 * t.2.1 * t.2.2 < cfg.radix ^ (k - k / 30000) := by
    intro t ht
    rcases (hT_iff t).mp ht with ⟨hpq, hr, _⟩
    have hpq' := Finset.mem_filter.mp hpq
    rcases mem_pairSet.mp hpq'.1 with ⟨hp, hq⟩
    have hp' := Finset.mem_filter.mp hp; have hq' := Finset.mem_filter.mp hq; have hr' := Finset.mem_filter.mp hr
    have hp_ltX : t.1 < cfg.radix ^ k := lt_of_lt_of_le (Finset.mem_Ico.mp hp'.1).2
      (le_trans C.h23 (le_trans C.h34 (le_trans C.h45 (le_trans C.h56 (hCX ▸ C.h6X)))))
    have hq_ltX : t.2.1 < cfg.radix ^ k := lt_trans (Finset.mem_Ico.mp hq'.1).2 hp_ltX
    have hr_sq : t.2.2 ≤ Nat.sqrt (C.X / (t.1 * t.2.1)) := by
      have := (Finset.mem_Ico.mp hr'.1).2; omega
    have hr2_le : t.2.2 * t.2.2 ≤ C.X / (t.1 * t.2.1) := Nat.le_sqrt.mp hr_sq
    have hpqr2 : t.1 * t.2.1 * t.2.2 * t.2.2 ≤ cfg.radix ^ k := by
      have h1 := (Nat.mul_le_mul_left (t.1 * t.2.1) hr2_le).trans (Nat.mul_div_le C.X (t.1 * t.2.1))
      rw [hCX] at h1; linarith [show t.1 * t.2.1 * t.2.2 * t.2.2 = t.1 * t.2.1 * (t.2.2 * t.2.2) by ring]
    have hr_ltX : t.2.2 < cfg.radix ^ k := by
      have h1 : t.2.2 ≤ Nat.sqrt (cfg.radix ^ k) := hr_sq.trans (Nat.sqrt_le_sqrt (by rw [hCX]; exact Nat.div_le_self _ _))
      exact lt_of_le_of_lt h1 (Nat.sqrt_lt_self (by omega))
    have hge_z1 : C.z₁ ≤ t.2.2 := (Finset.mem_Ico.mp hq'.1).1.trans (Finset.mem_Ico.mp hr'.1).1
    have hpqr_sm : t.1 * t.2.1 * t.2.2 < cfg.radix ^ (k - k / 30000) := by
      have h1 : ((t.1 * t.2.1 * t.2.2 : ℕ) : ℝ) * X ^ ((647 : ℝ) / 10000) ≤ X := by
        have hleR : ((t.1 * t.2.1 * t.2.2 * t.2.2 : ℕ) : ℝ) ≤ X := by dsimp [X]; exact_mod_cast hpqr2
        rw [Nat.cast_mul] at hleR
        exact (mul_le_mul_of_nonneg_left (hz1_lo.trans (Nat.cast_le.mpr hge_z1)) (Nat.cast_nonneg _)).trans hleR
      have h2 : X = X ^ ((9353 : ℝ) / 10000) * X ^ ((647 : ℝ) / 10000) := by
        rw [← Real.rpow_add hXpos]; norm_num
      have h3 : ((t.1 * t.2.1 * t.2.2 : ℕ) : ℝ) ≤ X ^ ((9353 : ℝ) / 10000) := by
        conv_rhs at h1 => rw [h2]
        exact le_of_mul_le_mul_right h1 (by positivity)
      have h4 : X ^ ((9353 : ℝ) / 10000) < ((cfg.radix ^ (k - k / 30000) : ℕ) : ℝ) := by
        have hexp : (9353 : ℝ) / 10000 * (k : ℝ) < ((k - k / 30000 : ℕ) : ℝ) := by
          have hdiv : k / 30000 ≤ k := Nat.div_le_self k 30000
          have hmul : 30000 * ((k / 30000 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.mul_div_le k 30000
          rw [Nat.cast_sub hdiv]; linarith [show (500000 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk500]
        have hradix : (1 : ℝ) < (cfg.radix : ℝ) := by
          exact_mod_cast (show 1 < cfg.radix from lt_of_lt_of_le (by decide : 1 < 16) cfg.large)
        dsimp [X]
        rw [Nat.cast_pow, Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
          ← Real.rpow_mul (Nat.cast_nonneg cfg.radix), mul_comm (k : ℝ)]
        exact Real.rpow_lt_rpow_of_exponent_lt hradix hexp
      exact_mod_cast h3.trans_lt h4
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hp'.1).1, hp_ltX⟩, hp'.2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hq'.1).1, hq_ltX⟩, hq'.2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hge_z1, hr_ltX⟩, hr'.2⟩, hpqr2, hpqr_sm⟩
  have hsplit_n1 : ∑ t ∈ T_all, siftSum (cfg.weight k) (cfg.radix ^ k) (t.1 * t.2.1 * t.2.2) t.2.2 =
      (∑ t ∈ T_all, cfg.weight k (t.1 * t.2.1 * t.2.2)) +
      (∑ t ∈ T_all, ∑ n ∈ (siftSet (cfg.radix ^ k) (t.1 * t.2.1 * t.2.2) t.2.2).erase 1,
        cfg.weight k (t.1 * t.2.1 * t.2.2 * n)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t ht => ?_
    have hlt : t.1 * t.2.1 * t.2.2 < cfg.radix ^ k :=
      (hT_P t ht).2.2.2.2.trans_le (Nat.pow_le_pow_right (lt_of_lt_of_le (by decide : 0 < 16) cfg.large) (Nat.sub_le k _))
    have h1mem : 1 ∈ siftSet (cfg.radix ^ k) (t.1 * t.2.1 * t.2.2) t.2.2 :=
      mem_siftSet.mpr ⟨le_refl 1, by omega, by simpa using hlt, isRough_one _⟩
    unfold siftSum; rw [← Finset.add_sum_erase _ _ h1mem, mul_one]
  rw [hsplit_n1]
  have hn1_bd : |∑ t ∈ T_all, cfg.weight k (t.1 * t.2.1 * t.2.2)| ≤
      (ε / 10) * (cfg.mass k / (k : ℝ)) :=
    term4_n1_bd cfg P (fun p hp => (Finset.mem_filter.mp hp).2) T_all
      (fun t ht => let h := hT_P t ht; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩) (hK_sm k hk_sm)
  have hgood_sp := term4_good_split_le cfg hε hCX hM1 hz1_2500 hz1_20 hz2_lo hz3_hi hz5_lo hz6_hi
    hsum_inv T_all hT_iff (fun t ht => let h := hT_P t ht; ⟨h.1, h.2.1, h.2.2.1⟩) (hK_tII k hk_tII)
  set B_pair : ℝ := (4 * (10 : ℝ) ^ 18 / (M : ℝ) + 4 * (10 : ℝ) ^ 18 * (M : ℝ) / (k : ℝ) ^ 2 + 4 / (k : ℝ) ^ 2) *
      (cfg.mass k / (k : ℝ))
  have hB_pair_le := hK_pair k hk_pair D_max C.z₁ hD_max hz1_2500
  set B_strip : ℝ := 8 * (10 : ℝ) ^ 9 * (cfg.mass k / (k : ℝ)) *
      (6000 * (8 * δ + 1 / (M : ℝ)) + 6000 / (k : ℝ)) + 40 * cfg.mass k / (k : ℝ) ^ 3
  have hk_big : (10 : ℝ) ^ 25 * (M : ℝ) / ε ≤ (k : ℝ) := by
    have h1 : (K_k2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_k2
    have h2 : (10 : ℝ) ^ 25 * (M : ℝ) / ε ≤ (K_k2 : ℝ) := by
      dsimp [K_k2]; push_cast; linarith [Nat.le_ceil ((10 : ℝ) ^ 25 * (M : ℝ) / ε)]
    linarith
  obtain ⟨hB_pair_small, hB_strip_small⟩ := term4_B_small cfg hε hM1 (by omega : 1 ≤ k) hM_eps hk_big
  have hgood_diag_bd := term4_good_diag_bd cfg hCX hM10000 hX_100 hgap hz1_lo hz1_20 hz3_lo hle_Dmax T_all
    (fun t ht => let h := hT_P t ht; ⟨h.1, h.2.1, h.2.2.1, (Finset.mem_filter.mp ((hT_iff t).mp ht).1).2.2.1, h.2.2.2.1⟩)
    hB_pair_le
  have hstrip1_bd : ∀ (lo hi c_exp : ℝ), 0 < lo → lo ≤ hi → 0 ≤ c_exp → c_exp ≤ 8 * δ → hi ≤ lo * X ^ c_exp →
      ∑ a ∈ P.filter (fun a => a ≤ D_max ∧ lo ≤ (a : ℝ) ∧ (a : ℝ) ≤ hi),
        ∑ m ∈ siftSet (cfg.radix ^ k) a C.z₁, |cfg.weight k (a * m)| ≤ B_strip := by
    intro lo hi c_exp hlo hlh hc hc8 hhi
    have h1 := strip_1prime_brun_le cfg C.hz₁ hz1_X hlo hlh hc hD_max hz1_20 hgap hhi (hK_pin k hk_pin)
    have hmono : 2 * (10 : ℝ) ^ 9 * (cfg.mass k / (k : ℝ)) * (6000 * (c_exp + 1 / (M : ℝ)) + 6000 / (k : ℝ)) ≤
        8 * (10 : ℝ) ^ 9 * (cfg.mass k / (k : ℝ)) * (6000 * (8 * δ + 1 / (M : ℝ)) + 6000 / (k : ℝ)) := by
      have ha : 2 * (10 : ℝ) ^ 9 * (cfg.mass k / (k : ℝ)) ≤ 8 * (10 : ℝ) ^ 9 * (cfg.mass k / (k : ℝ)) :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      exact mul_le_mul ha (by linarith) (by positivity) (by positivity)
    dsimp [B_strip]; linarith
  have hstrip2_bd : ∀ (lo hi : ℕ → ℝ) (c_exp : ℝ), 0 ≤ c_exp → c_exp ≤ 8 * δ →
      (∀ q ∈ P, 0 < lo q ∧ lo q ≤ hi q ∧ hi q ≤ lo q * X ^ c_exp) →
      ∑ q ∈ P, ∑ p ∈ P.filter (fun p => q * p ≤ D_max ∧ lo q ≤ (p : ℝ) ∧ (p : ℝ) ≤ hi q),
        ∑ m ∈ siftSet (cfg.radix ^ k) (q * p) C.z₁, |cfg.weight k (q * p * m)| ≤ B_strip := by
    intro lo hi c_exp hc hc8 hlh
    have h1 := strip_2prime_brun_le cfg lo hi C.hz₁ hz1_X hc hD_max hz1_20 hgap hsum_inv hlh (hK_pin k hk_pin)
    have hmono : 8 * (10 : ℝ) ^ 9 * (cfg.mass k / (k : ℝ)) * (6000 * (c_exp + 1 / (M : ℝ)) + 6000 / (k : ℝ)) ≤
        8 * (10 : ℝ) ^ 9 * (cfg.mass k / (k : ℝ)) * (6000 * (8 * δ + 1 / (M : ℝ)) + 6000 / (k : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    dsimp [B_strip]; linarith
  have hbad_bd := term4_bad_bd cfg hCX hM10000 hX_100 hgap hz1_lo hz1_20 hz2_lo hz2_hi hz3_lo hz3_hi hz5_hi hz6_hi
    hle_Dmax (by positivity : 0 ≤ B_strip) T_all (fun t ht => (hT_iff t).mp ht)
    (fun t ht => let h := hT_P t ht; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩) hB_pair_le hstrip1_bd hstrip2_bd
  have hMassDiv_nonneg : 0 ≤ cfg.mass k / (k : ℝ) := div_nonneg (cfg.pos k).le (Nat.cast_nonneg k)
  linarith [abs_add_le
    (∑ t ∈ T_all, cfg.weight k (t.1 * t.2.1 * t.2.2))
    (∑ t ∈ T_all, ∑ n ∈ (siftSet (cfg.radix ^ k) (t.1 * t.2.1 * t.2.2) t.2.2).erase 1,
      cfg.weight k (t.1 * t.2.1 * t.2.2 * n)),
    hn1_bd, hgood_sp, hgood_diag_bd, hbad_bd, hB_pair_small, hB_strip_small,
    mul_nonneg hε.le hMassDiv_nonneg]

end Term4Main

end LargeBaseDigits.Sieving
