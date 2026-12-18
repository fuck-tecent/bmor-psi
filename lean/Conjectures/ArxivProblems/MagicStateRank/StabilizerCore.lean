import Mathlib

/-!
# Stabilizer States and Explicit T-to-Witness Preparation

Defines affine-support quadratic-phase stabilizer states matching the frozen
statement of `Conjectures.ArxivProblems.MagicStateRank`, proves closure under
affine pullbacks, subspace restrictions, stabilizer phases, and bit summations,
and constructs the explicit stabilizer-preserving linear map taking `4 * k * m`
copies of the unnormalized `T` state to `2^(k*m)` times the `m`-fold tensor
power of the controlled-SWAP witness `Ψ_k`.
-/

noncomputable section

namespace MagicStateRank

open scoped BigOperators

/-- Unnormalized stabilizer state evaluation on an arbitrary finite index set `α`. -/
def stabEvalOn {α : Type} [Fintype α]
    (U : Submodule (ZMod 2) (α → ZMod 2)) (t l : α → ZMod 2)
    (q : α → α → ZMod 2) : (α → ZMod 2) → ℂ :=
  fun x =>
    letI := Classical.propDecidable (x - t ∈ U)
    if x - t ∈ U then
      Complex.I ^ (∑ i, l i * x i).val * (-1 : ℂ) ^ (∑ i, ∑ k, q i k * x i * x k).val
    else 0

/-- A function `f : (α → ZMod 2) → ℂ` is a scaled stabilizer state. -/
def IsStabOn {α : Type} [Fintype α] (f : (α → ZMod 2) → ℂ) : Prop :=
  ∃ (c : ℂ) (U : Submodule (ZMod 2) (α → ZMod 2)) (t l : α → ZMod 2) (q : α → α → ZMod 2),
    f = fun x => c * stabEvalOn U t l q x

/-- Every element of `ZMod 2` is `0` or `1`. -/
lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · left; rfl
  · right; rfl

/-- Sum over `ZMod 2` splits into values at `0` and `1`. -/
lemma sum_zmod2 {M : Type*} [AddCommMonoid M] (g : ZMod 2 → M) :
    (∑ b : ZMod 2, g b) = g 0 + g 1 :=
  Fin.sum_univ_two g

/-- Phase identity for `I^(a + b).val` over `ZMod 2`. -/
lemma I_pow_zmod2_add (a b : ZMod 2) :
    Complex.I ^ (a + b).val = Complex.I ^ a.val * Complex.I ^ b.val * (-1 : ℂ) ^ (a * b).val := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
    simp [ZMod.val_zero, ZMod.val_one]
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rw [h11]
  simp [ZMod.val_zero]

/-- Phase identity for `(-1)^(a + b).val` over `ZMod 2`. -/
lemma neg_one_pow_zmod2_add (a b : ZMod 2) :
    (-1 : ℂ) ^ (a + b).val = (-1 : ℂ) ^ a.val * (-1 : ℂ) ^ b.val := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
    simp [ZMod.val_zero, ZMod.val_one]
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rw [h11]
  simp [ZMod.val_zero]

/-- Product form for `(-1)^(∑ i, f i).val` over `ZMod 2`. -/
lemma neg_one_pow_zmod2_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    (-1 : ℂ) ^ (∑ i ∈ s, f i).val = ∏ i ∈ s, (-1 : ℂ) ^ (f i).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, neg_one_pow_zmod2_add, Finset.prod_insert ha, ih]

/-- Identity `1 + I * (-1)^a.val = (1 + I) * I^a.val * (-1)^a.val` over `ZMod 2`. -/
lemma one_add_I_mul_neg_one_zmod2 (a : ZMod 2) :
    1 + Complex.I * (-1 : ℂ) ^ a.val =
      (1 + Complex.I) * Complex.I ^ a.val * (-1 : ℂ) ^ a.val := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl
  · simp [ZMod.val_zero]
  · simp only [ZMod.val_one, pow_one]
    have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
    calc
      1 + Complex.I * (-1 : ℂ) = 1 - Complex.I := by ring
      _ = -Complex.I ^ 2 - Complex.I := by rw [hi2]; ring
      _ = (1 + Complex.I) * Complex.I * (-1 : ℂ) := by ring

/-- Over `ZMod 2`, `a * a = a`. -/
lemma zmod2_mul_self (a : ZMod 2) : a * a = a := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> simp

/-- Over `ZMod 2`, `a + a = 0`. -/
lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> decide

/-- Over `ZMod 2`, `a - b = a + b`. -/
lemma zmod2_sub_eq_add (a b : ZMod 2) : a - b = a + b := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;> decide

lemma IsStabOn.zero {α : Type} [Fintype α] : IsStabOn (0 : (α → ZMod 2) → ℂ) :=
  ⟨0, ⊥, 0, 0, 0, by funext x; simp⟩

lemma IsStabOn.smul {α : Type} [Fintype α] {f : (α → ZMod 2) → ℂ} (a : ℂ) (hf : IsStabOn f) :
    IsStabOn (fun x => a * f x) := by
  rcases hf with ⟨c, U, t, l, q, rfl⟩
  exact ⟨a * c, U, t, l, q, by funext x; ring⟩

lemma IsStabOn.mul_quad_phase {α : Type} [Fintype α] {f : (α → ZMod 2) → ℂ}
    (q' : α → α → ZMod 2) (hf : IsStabOn f) :
    IsStabOn (fun x => (-1 : ℂ) ^ (∑ i, ∑ k, q' i k * x i * x k).val * f x) := by
  rcases hf with ⟨c, U, t, l, q, rfl⟩
  refine ⟨c, U, t, l, fun i k => q i k + q' i k, ?_⟩
  funext x
  simp only [stabEvalOn]
  by_cases hmem : x - t ∈ U
  · simp only [hmem, ↓reduceIte]
    have hsum : (∑ i, ∑ k, (q i k + q' i k) * x i * x k) =
        (∑ i, ∑ k, q i k * x i * x k) + (∑ i, ∑ k, q' i k * x i * x k) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsum, neg_one_pow_zmod2_add]
    ring
  · simp [hmem]

lemma IsStabOn.mul_neg_one_linear {α : Type} [Fintype α] {f : (α → ZMod 2) → ℂ}
    (v : α → ZMod 2) (hf : IsStabOn f) :
    IsStabOn (fun x => (-1 : ℂ) ^ (∑ i, v i * x i).val * f x) := by
  classical
  let q' : α → α → ZMod 2 := fun i k => if i = k then v i else 0
  have heq : ∀ x : α → ZMod 2,
      (∑ i, ∑ k, q' i k * x i * x k) = ∑ i, v i * x i := by
    intro x
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp only [q', ↓reduceIte, mul_assoc, zmod2_mul_self]
    · intro k _ hki
      simp [q', hki.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simpa only [heq] using hf.mul_quad_phase q'

lemma IsStabOn.mul_I_linear {α : Type} [Fintype α] {f : (α → ZMod 2) → ℂ}
    (l' : α → ZMod 2) (hf : IsStabOn f) :
    IsStabOn (fun x => Complex.I ^ (∑ i, l' i * x i).val * f x) := by
  rcases hf with ⟨c, U, t, l, q, rfl⟩
  refine ⟨c, U, t, fun i => l i + l' i, fun i k => q i k + l i * l' k, ?_⟩
  funext x
  simp only [stabEvalOn]
  by_cases hmem : x - t ∈ U
  · simp only [hmem, ↓reduceIte]
    set a : ZMod 2 := ∑ i, l i * x i
    set b : ZMod 2 := ∑ i, l' i * x i
    have hlin : (∑ i, (l i + l' i) * x i) = a + b := by
      simp only [a, b, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hprod : (∑ i, ∑ k, (l i * l' k) * x i * x k) = a * b := by
      simp only [a, b]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hq : (∑ i, ∑ k, (q i k + l i * l' k) * x i * x k) =
        (∑ i, ∑ k, q i k * x i * x k) + a * b := by
      rw [← hprod, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hlin, hq, I_pow_zmod2_add, neg_one_pow_zmod2_add]
    have hsq : (-1 : ℂ) ^ (a * b).val * (-1 : ℂ) ^ (a * b).val = 1 := by
      rw [← neg_one_pow_zmod2_add, zmod2_add_self]; simp
    calc
      Complex.I ^ b.val * (c * (Complex.I ^ a.val * (-1 : ℂ) ^ (∑ i, ∑ k, q i k * x i * x k).val))
          = Complex.I ^ b.val * (c * (Complex.I ^ a.val *
              (-1 : ℂ) ^ (∑ i, ∑ k, q i k * x i * x k).val)) * 1 := by ring
      _ = Complex.I ^ b.val * (c * (Complex.I ^ a.val *
              (-1 : ℂ) ^ (∑ i, ∑ k, q i k * x i * x k).val)) *
              ((-1 : ℂ) ^ (a * b).val * (-1 : ℂ) ^ (a * b).val) := by rw [hsq]
      _ = c * (Complex.I ^ a.val * Complex.I ^ b.val * (-1 : ℂ) ^ (a * b).val *
              ((-1 : ℂ) ^ (∑ i, ∑ k, q i k * x i * x k).val * (-1 : ℂ) ^ (a * b).val)) := by ring
  · simp [hmem]

lemma IsStabOn.restrict_affine {α : Type} [Fintype α] {f : (α → ZMod 2) → ℂ}
    (U' : Submodule (ZMod 2) (α → ZMod 2)) (t' : α → ZMod 2) (hf : IsStabOn f) :
    IsStabOn (fun x => letI := Classical.propDecidable (x - t' ∈ U'); if x - t' ∈ U' then f x else 0) := by
  classical
  rcases hf with ⟨c, U, t, l, q, rfl⟩
  by_cases hne : ∃ x₀ : α → ZMod 2, x₀ - t ∈ U ∧ x₀ - t' ∈ U'
  · rcases hne with ⟨x₀, hx₀U, hx₀U'⟩
    refine ⟨c, U ⊓ U', x₀, l, q, ?_⟩
    funext x
    simp only [stabEvalOn]
    have hiff : (x - x₀ ∈ U ⊓ U') ↔ (x - t' ∈ U' ∧ x - t ∈ U) := by
      rw [Submodule.mem_inf]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨?_, ?_⟩
        · have : x - t' = (x - x₀) + (x₀ - t') := by abel
          rw [this]; exact U'.add_mem h2 hx₀U'
        · have : x - t = (x - x₀) + (x₀ - t) := by abel
          rw [this]; exact U.add_mem h1 hx₀U
      · rintro ⟨h2, h1⟩
        refine ⟨?_, ?_⟩
        · have : x - x₀ = (x - t) - (x₀ - t) := by abel
          rw [this]; exact U.sub_mem h1 hx₀U
        · have : x - x₀ = (x - t') - (x₀ - t') := by abel
          rw [this]; exact U'.sub_mem h2 hx₀U'
    by_cases h1 : x - t' ∈ U' <;> by_cases h2 : x - t ∈ U
    · simp [h1, h2, hiff.mpr ⟨h1, h2⟩]
    · have hnot : ¬ (x - x₀ ∈ U ⊓ U') := fun h => h2 (hiff.mp h).2
      simp [h1, h2, hnot]
    · have hnot : ¬ (x - x₀ ∈ U ⊓ U') := fun h => h1 (hiff.mp h).1
      simp [h1, hnot]
    · have hnot : ¬ (x - x₀ ∈ U ⊓ U') := fun h => h1 (hiff.mp h).1
      simp [h1, hnot]
  · push Not at hne
    refine ⟨0, ⊥, 0, 0, 0, ?_⟩
    funext x
    simp only [stabEvalOn, zero_mul]
    by_cases h1 : x - t' ∈ U'
    · have h2 : x - t ∉ U := fun h => hne x h h1
      simp [h1, h2]
    · simp [h1]

/-- Restricting to the vanishing locus of a linear functional with a target value. -/
lemma IsStabOn.restrict_eq {α : Type} [Fintype α] {f : (α → ZMod 2) → ℂ}
    (v : α → ZMod 2) (b : ZMod 2) (hf : IsStabOn f) :
    IsStabOn (fun x => if (∑ i, v i * x i) = b then f x else 0) := by
  classical
  let φ : (α → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun x => ∑ i, v i * x i
      map_add' := fun x y => by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by simp [mul_add]
      map_smul' := fun r x => by
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring }
  by_cases hne : ∃ t' : α → ZMod 2, φ t' = b
  · rcases hne with ⟨t', ht'⟩
    have h := hf.restrict_affine (LinearMap.ker φ) t'
    refine Eq.mp ?_ h
    congr 1
    funext x
    have hmem : (x - t' ∈ LinearMap.ker φ) ↔ (∑ i, v i * x i) = b := by
      rw [LinearMap.mem_ker, map_sub, ht', sub_eq_zero]
      rfl
    simp [hmem]
  · push Not at hne
    have h0 : (fun x => if (∑ i, v i * x i) = b then f x else 0) = 0 := by
      funext x
      have : (∑ i, v i * x i) ≠ b := hne x
      simp [this]
    rw [h0]
    exact IsStabOn.zero

/-- Pulling back a stabilizer state along an affine map `y ↦ L y + b` over `ZMod 2`. -/
lemma IsStabOn.comp_affine {α β : Type} [Fintype α] [Fintype β]
    {f : (α → ZMod 2) → ℂ}
    (L : (β → ZMod 2) →ₗ[ZMod 2] (α → ZMod 2)) (b : α → ZMod 2)
    (hf : IsStabOn f) :
    IsStabOn (fun y => f (L y + b)) := by
  classical
  rcases hf with ⟨c, U, t, l, q, rfl⟩
  by_cases hne : ∃ y₀ : β → ZMod 2, L y₀ + b - t ∈ U
  · rcases hne with ⟨y₀, hy₀⟩
    let M : α → β → ZMod 2 := fun i j => L (Pi.single j 1) i
    have hL : ∀ (y : β → ZMod 2) (i : α), L y i = ∑ j, M i j * y j := by
      intro y i
      have hy : y = ∑ j : β, y j • Pi.single j (1 : ZMod 2) := by
        funext k
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hy]
      rw [map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    let l₁ : β → ZMod 2 := fun j => ∑ i, l i * M i j
    let lb : ZMod 2 := ∑ i, l i * b i
    let q₁ : β → β → ZMod 2 := fun j₁ j₂ => ∑ i, ∑ k, q i k * M i j₁ * M k j₂
    let v₁ : β → ZMod 2 := fun j =>
      (∑ i, ∑ k, q i k * M i j * b k) + (∑ i, ∑ k, q i k * b i * M k j) + lb * l₁ j
    let qb : ZMod 2 := ∑ i, ∑ k, q i k * b i * b k
    let U' : Submodule (ZMod 2) (β → ZMod 2) := U.comap L
    have hbase : IsStabOn (fun y =>
        (c * Complex.I ^ lb.val * (-1 : ℂ) ^ qb.val) *
          stabEvalOn U' y₀ l₁ q₁ y) :=
      ⟨c * Complex.I ^ lb.val * (-1 : ℂ) ^ qb.val, U', y₀, l₁, q₁, rfl⟩
    have hstep := hbase.mul_neg_one_linear v₁
    refine Eq.mp ?_ hstep
    congr 1
    funext y
    have hmem_iff : (y - y₀ ∈ U') ↔ (L y + b - t ∈ U) := by
      change L (y - y₀) ∈ U ↔ L y + b - t ∈ U
      rw [map_sub]
      constructor
      · intro h
        have : L y + b - t = (L y - L y₀) + (L y₀ + b - t) := by abel
        rw [this]; exact U.add_mem h hy₀
      · intro h
        have : L y - L y₀ = (L y + b - t) - (L y₀ + b - t) := by abel
        rw [this]; exact U.sub_mem h hy₀
    simp only [stabEvalOn]
    by_cases hmem : L y + b - t ∈ U
    · simp only [hmem, hmem_iff.mpr hmem, ↓reduceIte]
      have hlin : (∑ i, l i * (L y + b) i) = (∑ j, l₁ j * y j) + lb := by
        simp only [Pi.add_apply, hL, mul_add, Finset.sum_add_distrib, lb, l₁]
        congr 1
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
      have hquad : (∑ i, ∑ k, q i k * (L y + b) i * (L y + b) k) =
          (∑ j₁, ∑ j₂, q₁ j₁ j₂ * y j₁ * y j₂) +
          (∑ j, ((∑ i, ∑ k, q i k * M i j * b k) + (∑ i, ∑ k, q i k * b i * M k j)) * y j) +
          qb := by
        have h1 : (∑ i, ∑ k, q i k * (L y + b) i * (L y + b) k) =
            (∑ i, ∑ k, q i k * L y i * L y k) +
            (∑ i, ∑ k, q i k * L y i * b k) +
            (∑ i, ∑ k, q i k * b i * L y k) + qb := by
          simp only [qb, Pi.add_apply]
          simp_rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
        rw [h1]
        have hA : (∑ i, ∑ k, q i k * L y i * L y k) =
            ∑ j₁, ∑ j₂, q₁ j₁ j₂ * y j₁ * y j₂ := by
          have hlhs : (∑ i, ∑ k, q i k * L y i * L y k) =
              ∑ i, ∑ k, ∑ j₁, ∑ j₂, q i k * M i j₁ * M k j₂ * y j₁ * y j₂ := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
            rw [hL y i, hL y k]
            conv_lhs => arg 1; rw [Finset.mul_sum]
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j₁ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j₂ _ => by ring
          have hrhs : (∑ j₁, ∑ j₂, q₁ j₁ j₂ * y j₁ * y j₂) =
              ∑ j₁, ∑ j₂, ∑ i, ∑ k, q i k * M i j₁ * M k j₂ * y j₁ * y j₂ := by
            refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => ?_
            simp only [q₁, Finset.sum_mul]
          rw [hlhs, hrhs]
          calc
            (∑ i, ∑ k, ∑ j₁, ∑ j₂, q i k * M i j₁ * M k j₂ * y j₁ * y j₂)
                = ∑ i, ∑ j₁, ∑ k, ∑ j₂, q i k * M i j₁ * M k j₂ * y j₁ * y j₂ := by
                  refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
            _ = ∑ j₁, ∑ i, ∑ k, ∑ j₂, q i k * M i j₁ * M k j₂ * y j₁ * y j₂ := Finset.sum_comm
            _ = ∑ j₁, ∑ i, ∑ j₂, ∑ k, q i k * M i j₁ * M k j₂ * y j₁ * y j₂ := by
                  refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
            _ = ∑ j₁, ∑ j₂, ∑ i, ∑ k, q i k * M i j₁ * M k j₂ * y j₁ * y j₂ := by
                  refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_comm
        have hB : (∑ i, ∑ k, q i k * L y i * b k) =
            ∑ j, (∑ i, ∑ k, q i k * M i j * b k) * y j := by
          simp only [hL, Finset.mul_sum, Finset.sum_mul]
          conv_lhs =>
            arg 2; ext i
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun k _ => by ring
        have hC : (∑ i, ∑ k, q i k * b i * L y k) =
            ∑ j, (∑ i, ∑ k, q i k * b i * M k j) * y j := by
          simp only [hL, Finset.mul_sum, Finset.sum_mul]
          conv_lhs =>
            arg 2; ext i
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun k _ => by ring
        rw [hA, hB, hC]
        have hBC : (∑ j, (∑ i, ∑ k, q i k * M i j * b k) * y j) +
            (∑ j, (∑ i, ∑ k, q i k * b i * M k j) * y j) =
            ∑ j, ((∑ i, ∑ k, q i k * M i j * b k) + (∑ i, ∑ k, q i k * b i * M k j)) * y j := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
        rw [add_assoc (∑ j₁, ∑ j₂, q₁ j₁ j₂ * y j₁ * y j₂), hBC]
      have hv : (∑ j, v₁ j * y j) =
          (∑ j, ((∑ i, ∑ k, q i k * M i j * b k) + (∑ i, ∑ k, q i k * b i * M k j)) * y j) +
          (∑ j, l₁ j * y j) * lb := by
        simp only [v₁, add_mul, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hlin, hquad, hv, I_pow_zmod2_add, neg_one_pow_zmod2_add, neg_one_pow_zmod2_add,
        neg_one_pow_zmod2_add]
      ring
    · have hnot : ¬ (y - y₀ ∈ U') := fun h => hmem (hmem_iff.mp h)
      simp [hmem, hnot]
  · push Not at hne
    have h0 : (fun y => c * stabEvalOn U t l q (L y + b)) = 0 := by
      funext y
      simp [stabEvalOn, hne y]
    rw [h0]
    exact IsStabOn.zero

/-- Summing a stabilizer state over a single extra bit preserves `IsStabOn`. -/
lemma IsStabOn.sum_option {α : Type} [Fintype α]
    {f : (Option α → ZMod 2) → ℂ} (hf : IsStabOn f) :
    IsStabOn (fun x : α → ZMod 2 => ∑ b : ZMod 2, f (Option.elim' b x)) := by
  classical
  rcases hf with ⟨c, U, t, l, q, rfl⟩
  have hf0 : IsStabOn (fun u : Option α → ZMod 2 => c * stabEvalOn U t l q u) :=
    ⟨c, U, t, l, q, rfl⟩
  let e₀ : Option α → ZMod 2 := Option.elim' 1 0
  let π : (Option α → ZMod 2) →ₗ[ZMod 2] (α → ZMod 2) :=
    { toFun := fun u => fun i => u (some i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let ι₀ : (α → ZMod 2) →ₗ[ZMod 2] (Option α → ZMod 2) :=
    { toFun := fun x => Option.elim' 0 x
      map_add' := fun x y => by funext o; cases o <;> simp
      map_smul' := fun r x => by funext o; cases o <;> simp }
  by_cases he₀ : e₀ ∈ U
  · -- Case 2: e₀ ∈ U, so both b = 0 and b = 1 have identical support membership.
    let v : α → ZMod 2 := fun i => q none (some i) + q (some i) none
    let c₀ : ZMod 2 := q none none
    have hbase : IsStabOn (fun x => c * stabEvalOn U t l q (ι₀ x)) := by
      simpa using hf0.comp_affine ι₀ 0
    have hmem_one : ∀ x : α → ZMod 2,
        (Option.elim' (1 : ZMod 2) x - t ∈ U) ↔ (ι₀ x - t ∈ U) := by
      intro x
      have h1 : Option.elim' (1 : ZMod 2) x = ι₀ x + e₀ := by
        funext o; cases o <;> simp [ι₀, e₀]
      rw [h1]
      constructor
      · intro h
        have : ι₀ x - t = (ι₀ x + e₀ - t) - e₀ := by abel
        rw [this]; exact U.sub_mem h he₀
      · intro h
        have : ι₀ x + e₀ - t = (ι₀ x - t) + e₀ := by abel
        rw [this]; exact U.add_mem h he₀
    have hlin_one : ∀ x : α → ZMod 2,
        (∑ o : Option α, l o * Option.elim' (1 : ZMod 2) x o) =
          (∑ o : Option α, l o * ι₀ x o) + l none := by
      intro x
      simp [Fintype.sum_option, ι₀, add_comm]
    have hquad_one : ∀ x : α → ZMod 2,
        (∑ o₁ : Option α, ∑ o₂ : Option α,
            q o₁ o₂ * Option.elim' (1 : ZMod 2) x o₁ * Option.elim' (1 : ZMod 2) x o₂) =
          (∑ o₁ : Option α, ∑ o₂ : Option α, q o₁ o₂ * ι₀ x o₁ * ι₀ x o₂) +
          (c₀ + ∑ i : α, v i * x i) := by
      intro x
      have hι0 : ι₀ x none = 0 := rfl
      have hιs : ∀ i : α, ι₀ x (some i) = x i := fun _ => rfl
      simp only [Fintype.sum_option, Option.elim'_none, Option.elim'_some, hι0, hιs, c₀, v]
      simp only [mul_zero, zero_mul, zero_add, mul_one, Finset.sum_const_zero]
      have hsplit : (∑ i : α, (q (some i) none * x i + ∑ j : α, q (some i) (some j) * x i * x j)) =
          (∑ i : α, q (some i) none * x i) + (∑ i : α, ∑ j : α, q (some i) (some j) * x i * x j) :=
        Finset.sum_add_distrib
      have hsum : (∑ i : α, (q none (some i) + q (some i) none) * x i) =
          (∑ i : α, q none (some i) * x i) + (∑ i : α, q (some i) none * x i) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => add_mul _ _ _
      rw [hsplit, hsum]
      ring
    by_cases hln : l none = 0
    · -- Subcase 2a: l none = 0
      have hres := (hbase.smul 2).restrict_eq v c₀
      refine Eq.mp ?_ hres
      congr 1
      funext x
      rw [sum_zmod2]
      change (if (∑ i, v i * x i) = c₀ then 2 * (c * stabEvalOn U t l q (ι₀ x)) else 0) =
        c * stabEvalOn U t l q (ι₀ x) + c * stabEvalOn U t l q (Option.elim' 1 x)
      simp only [stabEvalOn, hmem_one]
      by_cases hmem : ι₀ x - t ∈ U
      · simp only [hmem, ↓reduceIte]
        rw [hlin_one, hln, add_zero, hquad_one, neg_one_pow_zmod2_add]
        have hfactor :
            c * (Complex.I ^ (∑ o, l o * ι₀ x o).val *
              (-1 : ℂ) ^ (∑ o₁, ∑ o₂, q o₁ o₂ * ι₀ x o₁ * ι₀ x o₂).val) +
            c * (Complex.I ^ (∑ o, l o * ι₀ x o).val *
              ((-1 : ℂ) ^ (∑ o₁, ∑ o₂, q o₁ o₂ * ι₀ x o₁ * ι₀ x o₂).val *
                (-1 : ℂ) ^ (c₀ + ∑ i, v i * x i).val)) =
            (1 + (-1 : ℂ) ^ (c₀ + ∑ i, v i * x i).val) *
              (c * (Complex.I ^ (∑ o, l o * ι₀ x o).val *
                (-1 : ℂ) ^ (∑ o₁, ∑ o₂, q o₁ o₂ * ι₀ x o₁ * ι₀ x o₂).val)) := by ring
        rw [hfactor]
        have hval : (1 + (-1 : ℂ) ^ (c₀ + ∑ i, v i * x i).val) =
            if (∑ i, v i * x i) = c₀ then 2 else 0 := by
          set s := ∑ i, v i * x i
          have h11 : (1 : ZMod 2) + 1 = 0 := by decide
          rcases zmod2_eq_zero_or_one c₀ with hc0 | hc0 <;>
            rcases zmod2_eq_zero_or_one s with hs0 | hs0 <;>
            simp [hc0, hs0, h11, ZMod.val_zero, ZMod.val_one] <;>
            norm_num
        rw [hval]
        split_ifs <;> ring
      · simp [hmem]
    · -- Subcase 2b: l none = 1
      have hln1 : l none = 1 := (zmod2_eq_zero_or_one (l none)).resolve_left hln
      let w : α → ZMod 2 := fun i => v i + l (some i)
      have hstep1 := ((hbase.smul ((1 + Complex.I) * Complex.I ^ c₀.val * (-1 : ℂ) ^ c₀.val)).mul_I_linear w).mul_neg_one_linear (fun i => w i + c₀ * w i)
      refine Eq.mp ?_ hstep1
      congr 1
      funext x
      rw [sum_zmod2]
      change (-1 : ℂ) ^ (∑ i, (w i + c₀ * w i) * x i).val *
          (Complex.I ^ (∑ i, w i * x i).val *
            (((1 + Complex.I) * Complex.I ^ c₀.val * (-1 : ℂ) ^ c₀.val) *
              (c * stabEvalOn U t l q (ι₀ x)))) =
        c * stabEvalOn U t l q (ι₀ x) + c * stabEvalOn U t l q (Option.elim' 1 x)
      simp only [stabEvalOn, hmem_one]
      by_cases hmem : ι₀ x - t ∈ U
      · simp only [hmem, ↓reduceIte]
        rw [hlin_one, hln1, hquad_one, I_pow_zmod2_add, neg_one_pow_zmod2_add]
        have hsum_l0 : (∑ o : Option α, l o * ι₀ x o) = ∑ i : α, l (some i) * x i := by
          simp [Fintype.sum_option, ι₀]
        have hsum_w : (∑ i : α, w i * x i) = (∑ i, v i * x i) + (∑ o, l o * ι₀ x o) := by
          rw [hsum_l0, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by simp only [w]; ring
        have hsum_wc : (∑ i : α, (w i + c₀ * w i) * x i) =
            (∑ i, w i * x i) + c₀ * (∑ i, w i * x i) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
        set a := ∑ i, w i * x i
        have hphase :
            (-1 : ℂ) ^ (a + c₀ * a).val *
              (Complex.I ^ a.val * ((1 + Complex.I) * Complex.I ^ c₀.val * (-1 : ℂ) ^ c₀.val)) =
            1 + Complex.I * (-1 : ℂ) ^ (c₀ + a).val := by
          rw [one_add_I_mul_neg_one_zmod2, I_pow_zmod2_add, neg_one_pow_zmod2_add,
            neg_one_pow_zmod2_add]
          ring
        have hneg_a : (-1 : ℂ) ^ (c₀ + a).val =
            (-1 : ℂ) ^ (c₀ + ∑ i, v i * x i).val * (-1 : ℂ) ^ (∑ o, l o * ι₀ x o).val := by
          rw [← neg_one_pow_zmod2_add, add_assoc, hsum_w]
        rw [hsum_wc]
        have hmul :
            (-1 : ℂ) ^ (a + c₀ * a).val *
              (Complex.I ^ a.val * (((1 + Complex.I) * Complex.I ^ c₀.val * (-1 : ℂ) ^ c₀.val) *
                (c * (Complex.I ^ (∑ o, l o * ι₀ x o).val *
                  (-1 : ℂ) ^ (∑ o₁, ∑ o₂, q o₁ o₂ * ι₀ x o₁ * ι₀ x o₂).val)))) =
            ((-1 : ℂ) ^ (a + c₀ * a).val *
              (Complex.I ^ a.val * ((1 + Complex.I) * Complex.I ^ c₀.val * (-1 : ℂ) ^ c₀.val))) *
              (c * (Complex.I ^ (∑ o, l o * ι₀ x o).val *
                (-1 : ℂ) ^ (∑ o₁, ∑ o₂, q o₁ o₂ * ι₀ x o₁ * ι₀ x o₂).val)) := by ring
        rw [hmul, hphase, hneg_a]
        have h1val : (1 : ZMod 2).val = 1 := rfl
        rw [h1val, pow_one, mul_one]
        ring
      · simp [hmem]
  · -- Case 1: e₀ ∉ U, so for each x at most one b satisfies Option.elim' b x - t ∈ U.
    let U' : Submodule (ZMod 2) (α → ZMod 2) := U.map π
    have hker : ∀ u ∈ U, π u = 0 → u = 0 := by
      intro u hu hπu
      by_cases hun : u none = 0
      · funext o; cases o with
        | none => exact hun
        | some i => exact congrFun hπu i
      · have hun1 : u none = 1 := (zmod2_eq_zero_or_one (u none)).resolve_left hun
        have hue : u = e₀ := by
          funext o; cases o with
          | none => exact hun1
          | some i => exact congrFun hπu i
        exact (he₀ (hue ▸ hu)).elim
    have hex_phi : ∃ φ : (α → ZMod 2) →ₗ[ZMod 2] ZMod 2, ∀ u ∈ U, u none = φ (π u) := by
      obtain ⟨V, hV⟩ := Submodule.exists_isCompl U'
      let eπ : U ≃ₗ[ZMod 2] U' := LinearEquiv.ofBijective
        (π.restrict (fun u hu => Submodule.mem_map_of_mem hu))
        ⟨fun u₁ u₂ h => Subtype.ext (sub_eq_zero.mp (hker _ (U.sub_mem u₁.2 u₂.2) (by
            have := congrArg Subtype.val h
            exact sub_eq_zero.mpr this))),
         fun y => by
            rcases y.2 with ⟨u, hu, hyu⟩
            exact ⟨⟨u, hu⟩, Subtype.ext hyu⟩⟩
      let evalNone : U →ₗ[ZMod 2] ZMod 2 :=
        { toFun := fun u => u.1 none
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      let ψ : U' →ₗ[ZMod 2] ZMod 2 := evalNone.comp eπ.symm.toLinearMap
      let proj : (α → ZMod 2) →ₗ[ZMod 2] U' := Submodule.projectionOnto U' V hV
      refine ⟨ψ.comp proj, fun u hu => ?_⟩
      change u none = ψ (proj (π u))
      have hmem : π u ∈ U' := Submodule.mem_map_of_mem hu
      have hproj : proj (π u) = ⟨π u, hmem⟩ :=
        Submodule.projectionOnto_apply_left hV ⟨π u, hmem⟩
      rw [hproj]
      have hsym : eπ.symm ⟨π u, hmem⟩ = ⟨u, hu⟩ := eπ.symm_apply_apply ⟨u, hu⟩
      simp [ψ, evalNone, hsym]
    rcases hex_phi with ⟨φ, hφ⟩
    let L : (α → ZMod 2) →ₗ[ZMod 2] (Option α → ZMod 2) :=
      { toFun := fun x => Option.elim' (φ x) x
        map_add' := fun x y => by funext o; cases o <;> simp [map_add]
        map_smul' := fun r x => by funext o; cases o <;> simp [map_smul] }
    let b₀ : Option α → ZMod 2 := Option.elim' (t none - φ (π t)) 0
    have hcomp := hf0.comp_affine L b₀
    have hres := hcomp.restrict_affine U' (π t)
    refine Eq.mp ?_ hres
    congr 1
    funext x
    by_cases hmem : x - π t ∈ U'
    · simp only [hmem, ↓reduceIte]
      rcases hmem with ⟨u, hu, hπu⟩
      have hb_eq : L x + b₀ = Option.elim' (t none + u none) x := by
        funext o; cases o with
        | none =>
          simp only [L, b₀, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Option.elim'_none]
          have h1 : φ x - φ (π t) = φ (x - π t) := (map_sub φ x (π t)).symm
          have h2 : φ (x - π t) = u none := by rw [← hπu]; exact (hφ u hu).symm
          calc
            φ x + (t none - φ (π t)) = t none + (φ x - φ (π t)) := by abel
            _ = t none + u none := by rw [h1, h2]
        | some i => simp [L, b₀]
      have hmem_b : Option.elim' (t none + u none) x - t ∈ U := by
        have heq : Option.elim' (t none + u none) x - t = u := by
          funext o; cases o with
          | none => simp
          | some i =>
            have hi : u (some i) = x i - t (some i) := congrFun hπu i
            simp [hi]
        rw [heq]; exact hu
      rw [hb_eq, Finset.sum_eq_single (t none + u none)]
      · intro b _ hbne
        have hnot : Option.elim' b x - t ∉ U := by
          intro hbU
          have hdiff : Option.elim' b x - Option.elim' (t none + u none) x ∈ U := by
            have : Option.elim' b x - Option.elim' (t none + u none) x =
                (Option.elim' b x - t) - (Option.elim' (t none + u none) x - t) := by abel
            rw [this]; exact U.sub_mem hbU hmem_b
          have hzero : Option.elim' b x - Option.elim' (t none + u none) x = 0 :=
            hker _ hdiff (by funext i; simp [π])
          have hnone := congrFun hzero none
          simp at hnone
          exact hbne (sub_eq_zero.mp hnone)
        simp [stabEvalOn, hnot]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp only [hmem, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun b _ => ?_
      have hnot : Option.elim' b x - t ∉ U := by
        intro hbU
        apply hmem
        exact ⟨Option.elim' b x - t, hbU, by funext i; simp [π]⟩
      simp [stabEvalOn, hnot]

/-- Summing a stabilizer state over any finite bit register `β → ZMod 2` preserves `IsStabOn`. -/
lemma IsStabOn.sum_bits {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    {f : (α ⊕ β → ZMod 2) → ℂ} (hf : IsStabOn f) :
    IsStabOn (fun x : α → ZMod 2 => ∑ y : β → ZMod 2, f (Sum.elim x y)) := by
  -- Reduce to `Fin (Fintype.card β)` via `Fintype.equivFin β` and induct on `n`.
  let eβ : β ≃ Fin (Fintype.card β) := Fintype.equivFin β
  suffices ∀ (n : ℕ) (g : (α ⊕ Fin n → ZMod 2) → ℂ), IsStabOn g →
      IsStabOn (fun x : α → ZMod 2 => ∑ y : Fin n → ZMod 2, g (Sum.elim x y)) by
    let Lpull : (α ⊕ Fin (Fintype.card β) → ZMod 2) →ₗ[ZMod 2] (α ⊕ β → ZMod 2) :=
      { toFun := fun u s => match s with
          | Sum.inl a => u (Sum.inl a)
          | Sum.inr b => u (Sum.inr (eβ b))
        map_add' := fun _ _ => by funext s; cases s <;> rfl
        map_smul' := fun _ _ => by funext s; cases s <;> rfl }
    have hcomp : IsStabOn (fun u => f (Lpull u)) := by simpa using hf.comp_affine Lpull 0
    have hfin := this (Fintype.card β) _ hcomp
    refine Eq.mp ?_ hfin
    congr 1
    funext x
    let eFun : (Fin (Fintype.card β) → ZMod 2) ≃ (β → ZMod 2) := Equiv.arrowCongr eβ.symm (Equiv.refl _)
    rw [← eFun.sum_comp]
    refine Finset.sum_congr rfl fun y _ => ?_
    congr 1
    funext s
    cases s with
    | inl a => rfl
    | inr b => simp [Lpull, eFun]
  intro n
  induction n with
  | zero =>
    intro g hg
    let L : (α → ZMod 2) →ₗ[ZMod 2] (α ⊕ Fin 0 → ZMod 2) :=
      { toFun := fun x => Sum.elim x Fin.elim0
        map_add' := fun _ _ => by funext s; cases s with | inl a => rfl | inr b => exact Fin.elim0 b
        map_smul' := fun _ _ => by funext s; cases s with | inl a => rfl | inr b => exact Fin.elim0 b }
    have hcomp := hg.comp_affine L 0
    refine Eq.mp ?_ hcomp
    congr 1
    funext x
    rw [Fintype.sum_unique]
    congr 1
    funext s
    cases s with
    | inl a => simp [L]
    | inr b => exact Fin.elim0 b
  | succ k ih =>
    intro g hg
    let eSum : Option (α ⊕ Fin k) ≃ (α ⊕ Fin (k + 1)) :=
      { toFun := fun o => match o with
          | none => Sum.inr (Fin.last k)
          | some (Sum.inl a) => Sum.inl a
          | some (Sum.inr j) => Sum.inr j.castSucc
        invFun := fun s => match s with
          | Sum.inl a => some (Sum.inl a)
          | Sum.inr j => Fin.lastCases none (fun i => some (Sum.inr i)) j
        left_inv := fun o => by
          cases o with
          | none => simp
          | some s =>
            cases s with
            | inl a => rfl
            | inr j => simp
        right_inv := fun s => by
          cases s with
          | inl a => rfl
          | inr j =>
            refine Fin.lastCases ?_ ?_ j
            · simp
            · intro i; simp }
    let Lpull : (Option (α ⊕ Fin k) → ZMod 2) →ₗ[ZMod 2] (α ⊕ Fin (k + 1) → ZMod 2) :=
      { toFun := fun u => u ∘ eSum.symm
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hg' : IsStabOn (fun u : Option (α ⊕ Fin k) → ZMod 2 => g (u ∘ eSum.symm)) := by
      simpa [Lpull] using hg.comp_affine Lpull 0
    have hopt := hg'.sum_option
    have hrec := ih _ hopt
    refine Eq.mp ?_ hrec
    congr 1
    funext x
    let eFun : ((Fin k → ZMod 2) × ZMod 2) ≃ (Fin (k + 1) → ZMod 2) :=
      { toFun := fun p => Fin.snoc p.1 p.2
        invFun := fun y => (Fin.init y, y (Fin.last k))
        left_inv := fun p => by
          ext i
          · simp [Fin.init_snoc]
          · simp
        right_inv := fun y => Fin.snoc_init_self y }
    rw [← Fintype.sum_prod_type', ← eFun.sum_comp]
    refine Finset.sum_congr rfl fun p _ => ?_
    congr 1
    funext s
    cases s with
    | inl a => simp [eSum, eFun]
    | inr j =>
      refine Fin.lastCases ?_ ?_ j
      · simp [eSum, eFun]
      · intro i; simp [eSum, eFun]

/-! ## Explicit `T` state, controlled-SWAP witness `Ψ_k`, and `4k → 4k+1` stabilizer-preserving map -/

/-- The unnormalized `T` state on a finite register `α`. -/
def Tstate (α : Type) [Fintype α] : (α → ZMod 2) → ℂ :=
  fun x => Complex.exp (Real.pi * Complex.I / 4) ^ (∑ i, (x i).val)

lemma omega_sq : Complex.exp (Real.pi * Complex.I / 4) ^ 2 = Complex.I := by
  rw [← Complex.exp_nat_mul]
  have h : (2 : ℕ) * (Real.pi * Complex.I / 4) = (Real.pi / 2) * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_pi_div_two_mul_I]

/-- Jones's 4-T-to-AND phase identity:
`I^z * ∑ b : ZMod 2, (-1)^(z*b) * (-I)^(b+x) * (-I)^(b+y) * ω^(b + (b+x) + (b+y) + (b+x+y)) = 2 * 1_{z = x*y}`. -/
lemma jones_and_identity (x y z : ZMod 2) :
    Complex.I ^ z.val *
      ∑ b : ZMod 2,
        (-1 : ℂ) ^ (z * b).val *
        (Complex.I ^ (b + x).val * (-1 : ℂ) ^ (b + x).val) *
        (Complex.I ^ (b + y).val * (-1 : ℂ) ^ (b + y).val) *
        Complex.exp (Real.pi * Complex.I / 4) ^
          (b.val + (b + x).val + (b + y).val + (b + x + y).val) =
      if z = x * y then 2 else 0 := by
  set ω := Complex.exp (Real.pi * Complex.I / 4)
  have hω2 : ω ^ 2 = Complex.I := omega_sq
  have hω4 : ω ^ 4 = -1 := by
    calc ω ^ 4 = (ω ^ 2) ^ 2 := by ring
    _ = Complex.I ^ 2 := by rw [hω2]
    _ = -1 := Complex.I_sq
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rw [sum_zmod2]
  rcases zmod2_eq_zero_or_one x with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one y with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one z with rfl | rfl <;>
    simp only [add_zero, zero_add, mul_zero, mul_one, one_mul, h11,
      ZMod.val_zero, ZMod.val_one, pow_zero, pow_one, ↓reduceIte] <;>
    norm_num [hω2, hω4, Complex.I_sq] ;
    (ring_nf; simp [Complex.I_sq])

/-- Index type for one copy of the tripartite controlled-SWAP witness `Ψ_k`:
`A = A₀ ⊕ A₁` (`Unit ⊕ Fin k`), `B = Fin k`, `C = C₁ ⊕ C₂` (`Fin k ⊕ Fin k`). -/
abbrev PsiIdx (k : ℕ) := (Unit ⊕ Fin k) ⊕ (Fin k ⊕ (Fin k ⊕ Fin k))

/-- Accessors for the five registers of `PsiIdx k`. -/
def psiA0 {k : ℕ} (z : PsiIdx k → ZMod 2) : ZMod 2 := z (Sum.inl (Sum.inl ()))
def psiA1 {k : ℕ} (z : PsiIdx k → ZMod 2) (j : Fin k) : ZMod 2 := z (Sum.inl (Sum.inr j))
def psiB  {k : ℕ} (z : PsiIdx k → ZMod 2) (j : Fin k) : ZMod 2 := z (Sum.inr (Sum.inl j))
def psiC1 {k : ℕ} (z : PsiIdx k → ZMod 2) (j : Fin k) : ZMod 2 := z (Sum.inr (Sum.inr (Sum.inl j)))
def psiC2 {k : ℕ} (z : PsiIdx k → ZMod 2) (j : Fin k) : ZMod 2 := z (Sum.inr (Sum.inr (Sum.inr j)))

/-- Unnormalized controlled-SWAP witness tensor `Ψ_k`:
`∑_{x,y} (|0,x⟩_A |y⟩_B + |1,y⟩_A |x⟩_B) |x,y⟩_C`. -/
def PsiTensor (k : ℕ) : (PsiIdx k → ZMod 2) → ℂ :=
  fun z =>
    if ∀ j : Fin k,
        psiA1 z j = psiC1 z j + psiA0 z * (psiC1 z j + psiC2 z j) ∧
        psiB  z j = psiC2 z j + psiA0 z * (psiC1 z j + psiC2 z j)
    then 1 else 0

/-- Linear coordinate map embedding `(z, b)` into `4 * k * m` `T`-state inputs. -/
def jonesInputMap (k m : ℕ) :
    ((Fin m × PsiIdx k) ⊕ (Fin m × Fin k) → ZMod 2) →ₗ[ZMod 2]
      (Fin m × Fin k × Fin 4 → ZMod 2) where
  toFun zb := fun ⟨r, j, t⟩ =>
    let z := fun idx => zb (Sum.inl (r, idx))
    let b := zb (Sum.inr (r, j))
    let a0 := psiA0 z
    let d  := psiC1 z j + psiC2 z j
    match t with
    | ⟨0, _⟩ => b
    | ⟨1, _⟩ => b + a0
    | ⟨2, _⟩ => b + d
    | ⟨3, _⟩ => b + a0 + d
  map_add' u v := by
    funext ⟨r, j, t⟩
    fin_cases t <;> simp [psiA0, psiC1, psiC2] <;> ring
  map_smul' c u := by
    funext ⟨r, j, t⟩
    fin_cases t <;> simp [psiA0, psiC1, psiC2] <;> ring

/-- Explicit linear operator sending `4 * k * m` qubits to `(4*k + 1) * m` qubits,
preparing `2^(m*k) • Ψ_k^{⊗ m}` from `T^{⊗ 4km}` and preserving stabilizer states. -/
def liftTtoPsi (k m : ℕ) (g : (Fin m × Fin k × Fin 4 → ZMod 2) → ℂ) :
    (Fin m × PsiIdx k → ZMod 2) → ℂ :=
  fun z =>
    if ∀ (r : Fin m) (j : Fin k),
        psiA1 (fun idx => z (r, idx)) j + psiB (fun idx => z (r, idx)) j =
        psiC1 (fun idx => z (r, idx)) j + psiC2 (fun idx => z (r, idx)) j
    then
      (∏ r : Fin m, ∏ j : Fin k,
          Complex.I ^ (psiA1 (fun idx => z (r, idx)) j + psiC1 (fun idx => z (r, idx)) j).val) *
      ∑ b : Fin m × Fin k → ZMod 2,
        (∏ r : Fin m, ∏ j : Fin k,
          (-1 : ℂ) ^ ((psiA1 (fun idx => z (r, idx)) j + psiC1 (fun idx => z (r, idx)) j) * b (r, j)).val *
          (Complex.I ^ (b (r, j) + psiA0 (fun idx => z (r, idx))).val *
            (-1 : ℂ) ^ (b (r, j) + psiA0 (fun idx => z (r, idx))).val) *
          (Complex.I ^ (b (r, j) + (psiC1 (fun idx => z (r, idx)) j + psiC2 (fun idx => z (r, idx)) j)).val *
            (-1 : ℂ) ^ (b (r, j) + (psiC1 (fun idx => z (r, idx)) j + psiC2 (fun idx => z (r, idx)) j)).val)) *
        g (jonesInputMap k m (Sum.elim z b))
    else 0

/-- `liftTtoPsi` is linear in sums of functions. -/
lemma liftTtoPsi_sum {ι : Type*} (k m : ℕ) (s : Finset ι)
    (c : ι → ℂ) (g : ι → (Fin m × Fin k × Fin 4 → ZMod 2) → ℂ) (z : Fin m × PsiIdx k → ZMod 2) :
    liftTtoPsi k m (fun u => ∑ i ∈ s, c i * g i u) z =
      ∑ i ∈ s, c i * liftTtoPsi k m (g i) z := by
  simp only [liftTtoPsi]
  split_ifs with hcond
  · simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun b _ => by ring
  · simp

/-- `liftTtoPsi` maps `T^{⊗ 4km}` to `2^(m*k) • Ψ_k^{⊗ m}`. -/
lemma liftTtoPsi_Tstate (k m : ℕ) (z : Fin m × PsiIdx k → ZMod 2) :
    liftTtoPsi k m (Tstate (Fin m × Fin k × Fin 4)) z =
      (2 : ℂ) ^ (m * k) * ∏ r : Fin m, PsiTensor k (fun idx => z (r, idx)) := by
  set ω := Complex.exp (Real.pi * Complex.I / 4)
  simp only [liftTtoPsi]
  split_ifs with hcond
  · have hT : ∀ b : Fin m × Fin k → ZMod 2,
        Tstate (Fin m × Fin k × Fin 4) (jonesInputMap k m (Sum.elim z b)) =
          ∏ r : Fin m, ∏ j : Fin k,
            ω ^ ((b (r, j)).val +
              (b (r, j) + psiA0 (fun idx => z (r, idx))).val +
              (b (r, j) + (psiC1 (fun idx => z (r, idx)) j + psiC2 (fun idx => z (r, idx)) j)).val +
              (b (r, j) + psiA0 (fun idx => z (r, idx)) +
                (psiC1 (fun idx => z (r, idx)) j + psiC2 (fun idx => z (r, idx)) j)).val) := by
      intro b
      simp only [Tstate, Fintype.sum_prod_type]
      rw [← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun r _ => ?_
      rw [← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [Fin.sum_univ_four]
      simp only [jonesInputMap, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl, Sum.elim_inr]
      rfl
    simp_rw [hT, ← Finset.prod_mul_distrib]
    let term : (Fin m × Fin k) → ZMod 2 → ℂ := fun p b =>
      (-1 : ℂ) ^ ((psiA1 (fun idx => z (p.1, idx)) p.2 + psiC1 (fun idx => z (p.1, idx)) p.2) * b).val *
        (Complex.I ^ (b + psiA0 (fun idx => z (p.1, idx))).val *
          (-1 : ℂ) ^ (b + psiA0 (fun idx => z (p.1, idx))).val) *
        (Complex.I ^ (b + (psiC1 (fun idx => z (p.1, idx)) p.2 + psiC2 (fun idx => z (p.1, idx)) p.2)).val *
          (-1 : ℂ) ^ (b + (psiC1 (fun idx => z (p.1, idx)) p.2 + psiC2 (fun idx => z (p.1, idx)) p.2)).val) *
        ω ^ (b.val +
          (b + psiA0 (fun idx => z (p.1, idx))).val +
          (b + (psiC1 (fun idx => z (p.1, idx)) p.2 + psiC2 (fun idx => z (p.1, idx)) p.2)).val +
          (b + psiA0 (fun idx => z (p.1, idx)) +
            (psiC1 (fun idx => z (p.1, idx)) p.2 + psiC2 (fun idx => z (p.1, idx)) p.2)).val)
    have hprod_rewrite :
        (∑ b : Fin m × Fin k → ZMod 2, ∏ r : Fin m, ∏ j : Fin k, term (r, j) (b (r, j))) =
        ∏ r : Fin m, ∏ j : Fin k, ∑ b : ZMod 2, term (r, j) b := by
      simp_rw [← Fintype.prod_prod_type']
      exact (Fintype.prod_sum term).symm
    change (∏ r : Fin m, ∏ j : Fin k,
        Complex.I ^ (psiA1 (fun idx => z (r, idx)) j + psiC1 (fun idx => z (r, idx)) j).val) *
        (∑ b : Fin m × Fin k → ZMod 2, ∏ r : Fin m, ∏ j : Fin k, term (r, j) (b (r, j))) = _
    rw [hprod_rewrite, ← Finset.prod_mul_distrib]
    have heach : ∀ r : Fin m,
        (∏ j : Fin k, Complex.I ^ (psiA1 (fun idx => z (r, idx)) j + psiC1 (fun idx => z (r, idx)) j).val) *
          (∏ j : Fin k, ∑ b : ZMod 2, term (r, j) b) =
        (2 : ℂ) ^ k * PsiTensor k (fun idx => z (r, idx)) := by
      intro r
      rw [← Finset.prod_mul_distrib]
      have hterm : ∀ j : Fin k,
          Complex.I ^ (psiA1 (fun idx => z (r, idx)) j + psiC1 (fun idx => z (r, idx)) j).val *
            (∑ b : ZMod 2, term (r, j) b) =
          if psiA1 (fun idx => z (r, idx)) j + psiC1 (fun idx => z (r, idx)) j =
              psiA0 (fun idx => z (r, idx)) * (psiC1 (fun idx => z (r, idx)) j + psiC2 (fun idx => z (r, idx)) j)
          then 2 else 0 := fun j => jones_and_identity _ _ _
      simp_rw [hterm]
      simp only [PsiTensor]
      have hiff : (∀ j : Fin k,
          psiA1 (fun idx => z (r, idx)) j + psiC1 (fun idx => z (r, idx)) j =
            psiA0 (fun idx => z (r, idx)) * (psiC1 (fun idx => z (r, idx)) j + psiC2 (fun idx => z (r, idx)) j)) ↔
          (∀ j : Fin k,
            psiA1 (fun idx => z (r, idx)) j =
              psiC1 (fun idx => z (r, idx)) j +
                psiA0 (fun idx => z (r, idx)) * (psiC1 (fun idx => z (r, idx)) j + psiC2 (fun idx => z (r, idx)) j) ∧
            psiB (fun idx => z (r, idx)) j =
              psiC2 (fun idx => z (r, idx)) j +
                psiA0 (fun idx => z (r, idx)) * (psiC1 (fun idx => z (r, idx)) j + psiC2 (fun idx => z (r, idx)) j)) := by
        constructor
        · intro h j
          have hj1 : psiA1 (fun idx => z (r, idx)) j =
              psiC1 (fun idx => z (r, idx)) j +
                psiA0 (fun idx => z (r, idx)) * (psiC1 (fun idx => z (r, idx)) j + psiC2 (fun idx => z (r, idx)) j) := by
            have h0 := congrArg (· + psiC1 (fun idx => z (r, idx)) j) (h j)
            have hl : psiA1 (fun idx => z (r, idx)) j + psiC1 (fun idx => z (r, idx)) j +
                psiC1 (fun idx => z (r, idx)) j = psiA1 (fun idx => z (r, idx)) j := by
              rw [add_assoc, zmod2_add_self, add_zero]
            rw [hl, add_comm] at h0
            exact h0
          have hj2 : psiB (fun idx => z (r, idx)) j =
              psiC2 (fun idx => z (r, idx)) j +
                psiA0 (fun idx => z (r, idx)) * (psiC1 (fun idx => z (r, idx)) j + psiC2 (fun idx => z (r, idx)) j) := by
            have hc := hcond r j
            have h0 := congrArg (· + psiA1 (fun idx => z (r, idx)) j) hc
            rw [add_comm (psiA1 (fun idx => z (r, idx)) j), add_assoc, zmod2_add_self, add_zero] at h0
            rw [h0, hj1]
            have hcc : psiC1 (fun idx => z (r, idx)) j + psiC2 (fun idx => z (r, idx)) j +
                (psiC1 (fun idx => z (r, idx)) j +
                  psiA0 (fun idx => z (r, idx)) * (psiC1 (fun idx => z (r, idx)) j + psiC2 (fun idx => z (r, idx)) j)) =
                psiC2 (fun idx => z (r, idx)) j +
                  psiA0 (fun idx => z (r, idx)) * (psiC1 (fun idx => z (r, idx)) j + psiC2 (fun idx => z (r, idx)) j) +
                  (psiC1 (fun idx => z (r, idx)) j + psiC1 (fun idx => z (r, idx)) j) := by ring
            rw [hcc, zmod2_add_self, add_zero]
          exact ⟨hj1, hj2⟩
        · intro h j
          have hj1 := (h j).1
          rw [hj1, add_comm (psiC1 (fun idx => z (r, idx)) j), add_assoc, zmod2_add_self, add_zero]
      by_cases hall : ∀ j : Fin k,
          psiA1 (fun idx => z (r, idx)) j + psiC1 (fun idx => z (r, idx)) j =
            psiA0 (fun idx => z (r, idx)) * (psiC1 (fun idx => z (r, idx)) j + psiC2 (fun idx => z (r, idx)) j)
      · have htrue : ∀ j : Fin k,
            psiA1 (fun idx => z (r, idx)) j =
              psiC1 (fun idx => z (r, idx)) j +
                psiA0 (fun idx => z (r, idx)) * (psiC1 (fun idx => z (r, idx)) j + psiC2 (fun idx => z (r, idx)) j) ∧
            psiB (fun idx => z (r, idx)) j =
              psiC2 (fun idx => z (r, idx)) j +
                psiA0 (fun idx => z (r, idx)) * (psiC1 (fun idx => z (r, idx)) j + psiC2 (fun idx => z (r, idx)) j) :=
          hiff.mp hall
        have hrhs : (if ∀ j : Fin k,
            psiA1 (fun idx => z (r, idx)) j =
              psiC1 (fun idx => z (r, idx)) j +
                psiA0 (fun idx => z (r, idx)) * (psiC1 (fun idx => z (r, idx)) j + psiC2 (fun idx => z (r, idx)) j) ∧
            psiB (fun idx => z (r, idx)) j =
              psiC2 (fun idx => z (r, idx)) j +
                psiA0 (fun idx => z (r, idx)) * (psiC1 (fun idx => z (r, idx)) j + psiC2 (fun idx => z (r, idx)) j)
            then (1 : ℂ) else 0) = 1 := by
          simp [htrue]
        rw [hrhs, mul_one]
        have hprod2 : ∀ j ∈ (Finset.univ : Finset (Fin k)),
            (if psiA1 (fun idx => z (r, idx)) j + psiC1 (fun idx => z (r, idx)) j =
                psiA0 (fun idx => z (r, idx)) * (psiC1 (fun idx => z (r, idx)) j + psiC2 (fun idx => z (r, idx)) j)
              then (2 : ℂ) else 0) = 2 := fun j _ => by simp [hall j]
        rw [Finset.prod_congr rfl hprod2, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      · have hfalse : ¬ (∀ j : Fin k,
            psiA1 (fun idx => z (r, idx)) j =
              psiC1 (fun idx => z (r, idx)) j +
                psiA0 (fun idx => z (r, idx)) * (psiC1 (fun idx => z (r, idx)) j + psiC2 (fun idx => z (r, idx)) j) ∧
            psiB (fun idx => z (r, idx)) j =
              psiC2 (fun idx => z (r, idx)) j +
                psiA0 (fun idx => z (r, idx)) * (psiC1 (fun idx => z (r, idx)) j + psiC2 (fun idx => z (r, idx)) j)) :=
          fun h => hall (hiff.mpr h)
        have hrhs : (if ∀ j : Fin k,
            psiA1 (fun idx => z (r, idx)) j =
              psiC1 (fun idx => z (r, idx)) j +
                psiA0 (fun idx => z (r, idx)) * (psiC1 (fun idx => z (r, idx)) j + psiC2 (fun idx => z (r, idx)) j) ∧
            psiB (fun idx => z (r, idx)) j =
              psiC2 (fun idx => z (r, idx)) j +
                psiA0 (fun idx => z (r, idx)) * (psiC1 (fun idx => z (r, idx)) j + psiC2 (fun idx => z (r, idx)) j)
            then (1 : ℂ) else 0) = 0 := by
          simp [hfalse]
        rw [hrhs, mul_zero]
        push Not at hall
        rcases hall with ⟨j₀, hj₀⟩
        exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])
    simp_rw [heach, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← pow_mul, mul_comm k m]
  · push Not at hcond
    rcases hcond with ⟨r₀, j₀, hne⟩
    symm
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ r₀) ?_)
    simp only [PsiTensor]
    have hfalse : ¬ (∀ j : Fin k,
        psiA1 (fun idx => z (r₀, idx)) j =
          psiC1 (fun idx => z (r₀, idx)) j +
            psiA0 (fun idx => z (r₀, idx)) * (psiC1 (fun idx => z (r₀, idx)) j + psiC2 (fun idx => z (r₀, idx)) j) ∧
        psiB (fun idx => z (r₀, idx)) j =
          psiC2 (fun idx => z (r₀, idx)) j +
            psiA0 (fun idx => z (r₀, idx)) * (psiC1 (fun idx => z (r₀, idx)) j + psiC2 (fun idx => z (r₀, idx)) j)) := by
      intro h
      apply hne
      have hj := h j₀
      rw [hj.1, hj.2]
      set s := psiA0 (fun idx => z (r₀, idx)) *
        (psiC1 (fun idx => z (r₀, idx)) j₀ + psiC2 (fun idx => z (r₀, idx)) j₀)
      calc
        psiC1 (fun idx => z (r₀, idx)) j₀ + s + (psiC2 (fun idx => z (r₀, idx)) j₀ + s)
            = psiC1 (fun idx => z (r₀, idx)) j₀ + psiC2 (fun idx => z (r₀, idx)) j₀ + (s + s) := by ring
        _ = psiC1 (fun idx => z (r₀, idx)) j₀ + psiC2 (fun idx => z (r₀, idx)) j₀ := by
            rw [zmod2_add_self, add_zero]
    simp [hfalse]

/-- `liftTtoPsi` maps every stabilizer state to a scaled stabilizer state. -/
lemma liftTtoPsi_isStab (k m : ℕ) {g : (Fin m × Fin k × Fin 4 → ZMod 2) → ℂ}
    (hg : IsStabOn g) :
    IsStabOn (liftTtoPsi k m g) := by
  have h1 : IsStabOn (fun zb => g (jonesInputMap k m zb)) := by
    simpa using hg.comp_affine (jonesInputMap k m) 0
  let α := (Fin m × PsiIdx k) ⊕ (Fin m × Fin k)
  let phaseProd : Finset (Fin m × Fin k) → (α → ZMod 2) → ℂ := fun S zb =>
    ∏ p ∈ S,
      ((-1 : ℂ) ^ ((psiA1 (fun idx => zb (Sum.inl (p.1, idx))) p.2 +
          psiC1 (fun idx => zb (Sum.inl (p.1, idx))) p.2) * zb (Sum.inr p)).val *
        (Complex.I ^ (zb (Sum.inr p) + psiA0 (fun idx => zb (Sum.inl (p.1, idx)))).val *
          (-1 : ℂ) ^ (zb (Sum.inr p) + psiA0 (fun idx => zb (Sum.inl (p.1, idx)))).val) *
        (Complex.I ^ (zb (Sum.inr p) +
            (psiC1 (fun idx => zb (Sum.inl (p.1, idx))) p.2 +
              psiC2 (fun idx => zb (Sum.inl (p.1, idx))) p.2)).val *
          (-1 : ℂ) ^ (zb (Sum.inr p) +
            (psiC1 (fun idx => zb (Sum.inl (p.1, idx))) p.2 +
              psiC2 (fun idx => zb (Sum.inl (p.1, idx))) p.2)).val))
  have h2 : ∀ S : Finset (Fin m × Fin k),
      IsStabOn (fun zb => phaseProd S zb * g (jonesInputMap k m zb)) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simpa [phaseProd] using h1
    | insert p S hp ih =>
      let iA1 : α := Sum.inl (p.1, Sum.inl (Sum.inr p.2))
      let iC1 : α := Sum.inl (p.1, Sum.inr (Sum.inr (Sum.inl p.2)))
      let iC2 : α := Sum.inl (p.1, Sum.inr (Sum.inr (Sum.inr p.2)))
      let iA0 : α := Sum.inl (p.1, Sum.inl (Sum.inl ()))
      let iB  : α := Sum.inr p
      let qP : α → α → ZMod 2 := fun u v =>
        (if u = iA1 ∧ v = iB then 1 else 0) + (if u = iC1 ∧ v = iB then 1 else 0)
      let l1 : α → ZMod 2 := fun u => (if u = iB then 1 else 0) + (if u = iA0 then 1 else 0)
      let l2 : α → ZMod 2 := fun u =>
        (if u = iB then 1 else 0) + (if u = iC1 then 1 else 0) + (if u = iC2 then 1 else 0)
      have hstep := ((((ih.mul_neg_one_linear l2).mul_I_linear l2).mul_neg_one_linear l1).mul_I_linear l1).mul_quad_phase qP
      refine Eq.mp ?_ hstep
      congr 1
      funext zb
      have hqP : (∑ u, ∑ v, qP u v * zb u * zb v) =
          (psiA1 (fun idx => zb (Sum.inl (p.1, idx))) p.2 +
            psiC1 (fun idx => zb (Sum.inl (p.1, idx))) p.2) * zb (Sum.inr p) := by
        simp only [qP, add_mul, Finset.sum_add_distrib]
        have hA : (∑ u : α, ∑ v : α, (if u = iA1 ∧ v = iB then (1 : ZMod 2) else 0) * zb u * zb v) =
            zb iA1 * zb iB := by
          rw [Finset.sum_eq_single iA1]
          · rw [Finset.sum_eq_single iB]
            · simp
            · intro v _ hv; simp [hv]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · intro u _ hu; simp [hu]
          · intro h; exact (h (Finset.mem_univ _)).elim
        have hC : (∑ u : α, ∑ v : α, (if u = iC1 ∧ v = iB then (1 : ZMod 2) else 0) * zb u * zb v) =
            zb iC1 * zb iB := by
          rw [Finset.sum_eq_single iC1]
          · rw [Finset.sum_eq_single iB]
            · simp
            · intro v _ hv; simp [hv]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · intro u _ hu; simp [hu]
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hA, hC]
        simp only [iA1, iC1, iB, psiA1, psiC1]
      have hl1 : (∑ u : α, l1 u * zb u) =
          zb (Sum.inr p) + psiA0 (fun idx => zb (Sum.inl (p.1, idx))) := by
        simp only [l1, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, iB, iA0, psiA0]
      have hl2 : (∑ u : α, l2 u * zb u) =
          zb (Sum.inr p) +
            (psiC1 (fun idx => zb (Sum.inl (p.1, idx))) p.2 +
              psiC2 (fun idx => zb (Sum.inl (p.1, idx))) p.2) := by
        simp only [l2, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, iB, iC1, iC2, psiC1, psiC2, add_assoc]
      rw [hqP, hl1, hl2]
      simp only [phaseProd, Finset.prod_insert hp]
      ring
  have h3 : IsStabOn (fun z => ∑ b : Fin m × Fin k → ZMod 2,
      phaseProd Finset.univ (Sum.elim z b) * g (jonesInputMap k m (Sum.elim z b))) :=
    (h2 Finset.univ).sum_bits
  have h4 : ∀ S : Finset (Fin m × Fin k),
      IsStabOn (fun z =>
        (∏ p ∈ S, Complex.I ^ (psiA1 (fun idx => z (p.1, idx)) p.2 +
            psiC1 (fun idx => z (p.1, idx)) p.2).val) *
        ∑ b : Fin m × Fin k → ZMod 2,
          phaseProd Finset.univ (Sum.elim z b) * g (jonesInputMap k m (Sum.elim z b))) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simpa using h3
    | insert p S hp ih =>
      let lP : Fin m × PsiIdx k → ZMod 2 := fun u =>
        (if u = (p.1, Sum.inl (Sum.inr p.2)) then 1 else 0) +
        (if u = (p.1, Sum.inr (Sum.inr (Sum.inl p.2))) then 1 else 0)
      have hstep := ih.mul_I_linear lP
      refine Eq.mp ?_ hstep
      congr 1
      funext z
      have hlP : (∑ u : Fin m × PsiIdx k, lP u * z u) =
          psiA1 (fun idx => z (p.1, idx)) p.2 + psiC1 (fun idx => z (p.1, idx)) p.2 := by
        simp only [lP, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, psiA1, psiC1]
      rw [hlP, Finset.prod_insert hp]
      ring
  let Ucond : Submodule (ZMod 2) (Fin m × PsiIdx k → ZMod 2) :=
    Submodule.mk
      (AddSubmonoid.mk
        (AddSubsemigroup.mk
          {z | ∀ r j,
            psiA1 (fun idx => z (r, idx)) j + psiB (fun idx => z (r, idx)) j =
            psiC1 (fun idx => z (r, idx)) j + psiC2 (fun idx => z (r, idx)) j}
          (fun {x y} hx hy r j => by
            simp only [psiA1, psiB, psiC1, psiC2, Pi.add_apply]
            have h1 := hx r j
            have h2 := hy r j
            simp only [psiA1, psiB, psiC1, psiC2] at h1 h2
            calc
              x (r, Sum.inl (Sum.inr j)) + y (r, Sum.inl (Sum.inr j)) +
                (x (r, Sum.inr (Sum.inl j)) + y (r, Sum.inr (Sum.inl j)))
                  = (x (r, Sum.inl (Sum.inr j)) + x (r, Sum.inr (Sum.inl j))) +
                    (y (r, Sum.inl (Sum.inr j)) + y (r, Sum.inr (Sum.inl j))) := by ring
              _ = (x (r, Sum.inr (Sum.inr (Sum.inl j))) + x (r, Sum.inr (Sum.inr (Sum.inr j)))) +
                    (y (r, Sum.inr (Sum.inr (Sum.inl j))) + y (r, Sum.inr (Sum.inr (Sum.inr j)))) := by
                      rw [h1, h2]
              _ = x (r, Sum.inr (Sum.inr (Sum.inl j))) + y (r, Sum.inr (Sum.inr (Sum.inl j))) +
                    (x (r, Sum.inr (Sum.inr (Sum.inr j))) + y (r, Sum.inr (Sum.inr (Sum.inr j)))) := by ring))
        (fun r j => by simp [psiA1, psiB, psiC1, psiC2]))
      (fun c {x} hx r j => by
        simp only [psiA1, psiB, psiC1, psiC2, Pi.smul_apply, smul_eq_mul]
        have h1 := hx r j
        simp only [psiA1, psiB, psiC1, psiC2] at h1
        rw [← mul_add, h1, mul_add])
  have h5 := (h4 Finset.univ).restrict_affine Ucond 0
  refine Eq.mp ?_ h5
  congr 1
  funext z
  simp only [liftTtoPsi]
  have hmem : (z ∈ Ucond) ↔ (∀ r j,
      psiA1 (fun idx => z (r, idx)) j + psiB (fun idx => z (r, idx)) j =
      psiC1 (fun idx => z (r, idx)) j + psiC2 (fun idx => z (r, idx)) j) := Iff.rfl
  by_cases hc : z ∈ Ucond
  · have hc0 : z - 0 ∈ Ucond := by simpa using hc
    have hc1 := hmem.mp hc
    rw [ite_eq_left_of_eq_true _ _ (eq_true hc0), ite_eq_left_of_eq_true _ _ (eq_true hc1)]
    rw [Fintype.prod_prod_type]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    congr 1
    simp only [phaseProd, Fintype.prod_prod_type, Sum.elim_inl, Sum.elim_inr]
  · have hc0 : z - 0 ∉ Ucond := by simpa using hc
    have hc1 := hmem.not.mp hc
    rw [ite_eq_right_of_eq_false _ _ (eq_false hc0), ite_eq_right_of_eq_false _ _ (eq_false hc1)]

/-- Padding reduction: restricting `n ≥ 4*k*m` qubits to `Fin m × Fin k × Fin 4` by setting
the remaining coordinates to `0` maps `T^{⊗ n}` to `T^{⊗ 4km}` and preserves `IsStabOn`. -/
lemma restrict_T_to_block {n k m : ℕ} (h : 4 * k * m ≤ n) :
    ∃ ι : (Fin m × Fin k × Fin 4 → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2),
      (∀ u, Tstate (Fin n) (ι u) = Tstate (Fin m × Fin k × Fin 4) u) ∧
      (∀ f : (Fin n → ZMod 2) → ℂ, IsStabOn f → IsStabOn (fun u => f (ι u))) := by
  let emb : Fin m × Fin k × Fin 4 ↪ Fin n :=
    { toFun := fun ⟨r, j, t⟩ =>
        ⟨4 * k * r.1 + 4 * j.1 + t.1, by
          have hr : r.1 + 1 ≤ m := r.2
          have hj : j.1 + 1 ≤ k := j.2
          have ht : t.1 < 4 := t.2
          nlinarith⟩
      inj' := by
        rintro ⟨r₁, j₁, t₁⟩ ⟨r₂, j₂, t₂⟩ heq
        simp only [Fin.mk.injEq] at heq
        have ht1 := t₁.2; have ht2 := t₂.2
        have hj1 := j₁.2; have hj2 := j₂.2
        have heq' : 4 * (k * r₁.1 + j₁.1) + t₁.1 = 4 * (k * r₂.1 + j₂.1) + t₂.1 := by linarith
        have hmod4 : t₁.1 = t₂.1 := by omega
        have hdiv4 : k * r₁.1 + j₁.1 = k * r₂.1 + j₂.1 := by omega
        have hk : 0 < k := Nat.pos_of_ne_zero (by intro hk0; subst hk0; exact Fin.elim0 j₁)
        have hj_eq : j₁.1 = j₂.1 := by
          have h1 := congrArg (· % k) hdiv4
          simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt hj1, Nat.mod_eq_of_lt hj2] at h1
          exact h1
        have hr_eq : r₁.1 = r₂.1 := by
          have : k * r₁.1 = k * r₂.1 := by omega
          exact Nat.eq_of_mul_eq_mul_left hk this
        ext
        · exact hr_eq
        · exact hj_eq
        · exact hmod4 }
  let ι : (Fin m × Fin k × Fin 4 → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
    { toFun := fun u i => ∑ p : Fin m × Fin k × Fin 4, if emb p = i then u p else 0
      map_add' := fun u v => by
        funext i
        simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => by split_ifs <;> simp
      map_smul' := fun c u => by
        funext i
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => by split_ifs <;> simp }
  refine ⟨ι, ?_, fun f hf => by simpa using hf.comp_affine ι 0⟩
  intro u
  simp only [Tstate]
  congr 1
  have hsum : (∑ i : Fin n, (ι u i).val) = ∑ p : Fin m × Fin k × Fin 4, (u p).val := by
    have h1 : (∑ i : Fin n, (ι u i).val) =
        ∑ i ∈ Finset.univ.image emb, (ι u i).val := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
      have hzero : ι u i = 0 := by
        change (∑ p, if emb p = i then u p else 0) = 0
        refine Finset.sum_eq_zero fun p _ => ?_
        have hne : emb p ≠ i := fun h => hi (Finset.mem_image.mpr ⟨p, Finset.mem_univ p, h⟩)
        simp [hne]
      rw [hzero]
      rfl
    rw [h1, Finset.sum_image (fun a _ b _ hab => emb.injective hab)]
    refine Finset.sum_congr rfl fun p _ => ?_
    have heval : ι u (emb p) = u p := by
      change (∑ q, if emb q = emb p then u q else 0) = u p
      rw [Finset.sum_eq_single p]
      · simp
      · intro q _ hqp
        have hne : emb q ≠ emb p := fun h => hqp (emb.injective h)
        simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [heval]
  exact hsum

end MagicStateRank

end
