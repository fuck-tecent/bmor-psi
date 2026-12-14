import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

open scoped BigOperators

namespace TwinPrimesSharedMultiplier

-- Abstract finite bipartite relation maximal correlation framework

private noncomputable def relE {α β : Type*} (R : Finset (α × β)) (F : α → β → ℝ) : ℝ :=
  (∑ z ∈ R, F z.1 z.2) / (R.card : ℝ)

private noncomputable def relV {α β : Type*} (R : Finset (α × β)) (F : α → β → ℝ) : ℝ :=
  relE R (fun a b => (F a b - relE R F) ^ 2)

private noncomputable def relCP {α β : Type*} (R : Finset (α × β)) (f : α → ℝ) (g : β → ℝ) : ℝ × ℝ :=
  let A := fun a (_ : β) => f a
  let B := fun (_ : α) b => g b
  ((relE R (A * B) - relE R A * relE R B) ^ 2, relV R A * relV R B)

private def HasCorrBound {α β : Type*} (R : Finset (α × β)) (c : ℝ) : Prop :=
  0 ≤ c ∧ ∀ f g, (relCP R f g).1 ≤ c * (relCP R f g).2

private lemma relE_const {α β : Type*} {R : Finset (α × β)} (hR : R.Nonempty) (c : ℝ) :
    relE R (fun _ _ => c) = c := by
  unfold relE
  have hcard : (R.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hR)
  simp [Finset.sum_const, nsmul_eq_mul, hcard]

private lemma relE_add {α β : Type*} (R : Finset (α × β)) (F G : α → β → ℝ) :
    relE R (fun a b => F a b + G a b) = relE R F + relE R G := by
  unfold relE
  rw [Finset.sum_add_distrib, add_div]

private lemma relE_sub {α β : Type*} (R : Finset (α × β)) (F G : α → β → ℝ) :
    relE R (fun a b => F a b - G a b) = relE R F - relE R G := by
  unfold relE
  rw [Finset.sum_sub_distrib, sub_div]

private lemma relE_const_mul {α β : Type*} (R : Finset (α × β)) (c : ℝ) (F : α → β → ℝ) :
    relE R (fun a b => c * F a b) = c * relE R F := by
  unfold relE
  rw [← Finset.mul_sum, mul_div_assoc]

private lemma relE_nonneg {α β : Type*} (R : Finset (α × β)) {F : α → β → ℝ}
    (hF : ∀ z ∈ R, 0 ≤ F z.1 z.2) : 0 ≤ relE R F := by
  unfold relE
  exact div_nonneg (Finset.sum_nonneg hF) (Nat.cast_nonneg _)

private lemma relV_nonneg {α β : Type*} (R : Finset (α × β)) (F : α → β → ℝ) :
    0 ≤ relV R F := by
  unfold relV
  exact relE_nonneg R (fun z _ => sq_nonneg _)

private lemma relCP_shift {α β : Type*} {R : Finset (α × β)} (hR : R.Nonempty)
    (f : α → ℝ) (g : β → ℝ) (c₁ c₂ : ℝ) :
    relCP R (fun a => f a - c₁) (fun b => g b - c₂) = relCP R f g := by
  unfold relCP
  have hA : relE R (fun a _ => f a - c₁) = relE R (fun a _ => f a) - c₁ := by
    rw [relE_sub, relE_const hR]
  have hB : relE R (fun _ b => g b - c₂) = relE R (fun _ b => g b) - c₂ := by
    rw [relE_sub, relE_const hR]
  have hVA : relV R (fun a _ => f a - c₁) = relV R (fun a _ => f a) := by
    unfold relV
    rw [hA]
    congr 1; ext a b; ring
  have hVB : relV R (fun _ b => g b - c₂) = relV R (fun _ b => g b) := by
    unfold relV
    rw [hB]
    congr 1; ext a b; ring
  have hAB : relE R ((fun a (_ : β) => f a - c₁) * (fun (_ : α) b => g b - c₂)) -
      relE R (fun a _ => f a - c₁) * relE R (fun _ b => g b - c₂) =
      relE R ((fun a (_ : β) => f a) * (fun (_ : α) b => g b)) -
      relE R (fun a _ => f a) * relE R (fun _ b => g b) := by
    have hmul : (fun a b => ((fun a (_ : β) => f a - c₁) * (fun (_ : α) b => g b - c₂)) a b) =
        fun a b => (f a * g b - c₂ * f a) - (c₁ * g b - c₁ * c₂) := by
      ext a b; simp [Pi.mul_apply]; ring
    have he1 : relE R ((fun a (_ : β) => f a - c₁) * (fun (_ : α) b => g b - c₂)) =
        relE R (fun a b => f a * g b) - c₂ * relE R (fun a _ => f a) -
        (c₁ * relE R (fun _ b => g b) - c₁ * c₂) := by
      change relE R (fun a b => ((fun a (_ : β) => f a - c₁) * (fun (_ : α) b => g b - c₂)) a b) = _
      rw [hmul, relE_sub, relE_sub, relE_sub, relE_const_mul, relE_const_mul, relE_const hR]
    rw [he1, hA, hB]
    change _ = relE R (fun a b => f a * g b) - _
    ring
  dsimp only
  exact Prod.ext (by rw [hAB]) (by rw [hVA, hVB])

private lemma hasCorrBound_of_centered {α β : Type*} {R : Finset (α × β)} (hR : R.Nonempty)
    {c : ℝ} (hc : 0 ≤ c)
    (hcent : ∀ f : α → ℝ, ∀ g : β → ℝ,
      relE R (fun a _ => f a) = 0 → relE R (fun _ b => g b) = 0 →
      (relE R (fun a b => f a * g b)) ^ 2 ≤
        c * (relE R (fun a _ => f a ^ 2) * relE R (fun _ b => g b ^ 2))) :
    HasCorrBound R c := by
  refine ⟨hc, fun f g => ?_⟩
  let mf := relE R (fun a _ => f a)
  let mg := relE R (fun _ b => g b)
  rw [← relCP_shift hR f g mf mg]
  unfold relCP
  have hmf : relE R (fun a _ => f a - mf) = 0 := by
    rw [relE_sub, relE_const hR]; simp [mf]
  have hmg : relE R (fun _ b => g b - mg) = 0 := by
    rw [relE_sub, relE_const hR]; simp [mg]
  have hVA : relV R (fun a _ => f a - mf) = relE R (fun a _ => (f a - mf) ^ 2) := by
    unfold relV; rw [hmf]; simp
  have hVB : relV R (fun _ b => g b - mg) = relE R (fun _ b => (g b - mg) ^ 2) := by
    unfold relV; rw [hmg]; simp
  dsimp only
  rw [hmf, hmg, mul_zero, sub_zero, hVA, hVB]
  exact hcent (fun a => f a - mf) (fun b => g b - mg) hmf hmg

private lemma hasCorrBound_centered_apply {α β : Type*} {R : Finset (α × β)}
    {c : ℝ} (hB : HasCorrBound R c) (f : α → ℝ) (g : β → ℝ)
    (hf : relE R (fun a _ => f a) = 0) (hg : relE R (fun _ b => g b) = 0) :
    |relE R (fun a b => f a * g b)| ≤
      Real.sqrt c * Real.sqrt (relE R (fun a _ => f a ^ 2)) *
        Real.sqrt (relE R (fun _ b => g b ^ 2)) := by
  have h := hB.2 f g
  unfold relCP relV at h
  dsimp only at h
  rw [hf, hg, mul_zero, sub_zero] at h
  simp only [sub_zero] at h
  have h1 : (relE R (fun a b => f a * g b)) ^ 2 ≤
      c * (relE R (fun a _ => f a ^ 2) * relE R (fun _ b => g b ^ 2)) := h
  have hvf : 0 ≤ relE R (fun a _ => f a ^ 2) := relE_nonneg R (fun _ _ => sq_nonneg _)
  have hvg : 0 ≤ relE R (fun _ b => g b ^ 2) := relE_nonneg R (fun _ _ => sq_nonneg _)
  have hsq : |relE R (fun a b => f a * g b)| ^ 2 ≤
      (Real.sqrt c * Real.sqrt (relE R (fun a _ => f a ^ 2)) *
        Real.sqrt (relE R (fun _ b => g b ^ 2))) ^ 2 := by
    rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt hB.1, Real.sq_sqrt hvf, Real.sq_sqrt hvg, mul_assoc]
    exact h1
  have hnn : 0 ≤ Real.sqrt c * Real.sqrt (relE R (fun a _ => f a ^ 2)) *
      Real.sqrt (relE R (fun _ b => g b ^ 2)) := by positivity
  nlinarith [abs_nonneg (relE R (fun a b => f a * g b))]

-- Product tensorization: ρ²(R₁ × R₂) ≤ max(c₁, c₂)

private lemma hasCorrBound_prod {α₁ β₁ α₂ β₂ : Type*} [DecidableEq α₁] [DecidableEq β₁]
    [DecidableEq α₂] [DecidableEq β₂]
    {R₁ : Finset (α₁ × β₁)} {R₂ : Finset (α₂ × β₂)}
    (hR₁ : R₁.Nonempty) (hR₂ : R₂.Nonempty)
    {c₁ c₂ : ℝ} (hb₁ : HasCorrBound R₁ c₁) (hb₂ : HasCorrBound R₂ c₂) :
    HasCorrBound ((R₁ ×ˢ R₂).image fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2))) (max c₁ c₂) := by
  let R := (R₁ ×ˢ R₂).image fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2))
  have hinj : Set.InjOn (fun p : (α₁ × β₁) × (α₂ × β₂) => ((p.1.1, p.2.1), (p.1.2, p.2.2)))
      ↑(R₁ ×ˢ R₂) := by
    rintro ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩ _ ⟨⟨a₁', b₁'⟩, ⟨a₂', b₂'⟩⟩ _ h
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    rfl
  have hRcard : (R.card : ℝ) = (R₁.card : ℝ) * (R₂.card : ℝ) := by
    have : R.card = (R₁ ×ˢ R₂).card := Finset.card_image_of_injOn hinj
    rw [this, Finset.card_product, Nat.cast_mul]
  have hRne : R.Nonempty := (hR₁.product hR₂).image _
  have hE_eq : ∀ F : (α₁ × α₂) → (β₁ × β₂) → ℝ,
      relE R F = relE R₁ (fun a₁ b₁ => relE R₂ (fun a₂ b₂ => F (a₁, a₂) (b₁, b₂))) := by
    intro F
    unfold relE
    rw [Finset.sum_image hinj, Finset.sum_product, hRcard]
    simp only [Finset.sum_div, div_div, mul_comm (R₁.card : ℝ)]
  refine hasCorrBound_of_centered hRne (le_max_of_le_left hb₁.1) fun f g hf hg => ?_
  let f₁ : α₁ → ℝ := fun a₁ => relE R₂ (fun a₂ _ => f (a₁, a₂))
  let g₁ : β₁ → ℝ := fun b₁ => relE R₂ (fun _ b₂ => g (b₁, b₂))
  let fr : (α₁ × α₂) → ℝ := fun a => f a - f₁ a.1
  let gr : (β₁ × β₂) → ℝ := fun b => g b - g₁ b.1
  have hfr0 : ∀ a₁, relE R₂ (fun a₂ _ => fr (a₁, a₂)) = 0 := by
    intro a₁; simp only [fr, f₁, relE_sub, relE_const hR₂, sub_self]
  have hgr0 : ∀ b₁, relE R₂ (fun _ b₂ => gr (b₁, b₂)) = 0 := by
    intro b₁; simp only [gr, g₁, relE_sub, relE_const hR₂, sub_self]
  have hf₁0 : relE R₁ (fun a₁ _ => f₁ a₁) = 0 := by
    rw [← hE_eq (fun a _ => f a)]; exact hf
  have hg₁0 : relE R₁ (fun _ b₁ => g₁ b₁) = 0 := by
    rw [← hE_eq (fun _ b => g b)]; exact hg
  have hcross1 : ∀ a₁ b₁, relE R₂ (fun a₂ b₂ => f₁ a₁ * gr (b₁, b₂)) = 0 := by
    intro a₁ b₁; rw [relE_const_mul, hgr0, mul_zero]
  have hcross2 : ∀ a₁ b₁, relE R₂ (fun a₂ b₂ => fr (a₁, a₂) * g₁ b₁) = 0 := by
    intro a₁ b₁
    have : (fun (a₂ : α₂) (b₂ : β₂) => fr (a₁, a₂) * g₁ b₁) = fun a₂ _ => g₁ b₁ * fr (a₁, a₂) := by
      ext a₂ b₂; ring
    rw [this, relE_const_mul, hfr0, mul_zero]
  have hcov : relE R (fun a b => f a * g b) =
      relE R₁ (fun a₁ b₁ => f₁ a₁ * g₁ b₁) +
      relE R₁ (fun a₁ b₁ => relE R₂ (fun a₂ b₂ => fr (a₁, a₂) * gr (b₁, b₂))) := by
    rw [hE_eq, ← relE_add]
    congr 1; ext a₁ b₁
    have hpt : (fun a₂ b₂ => f (a₁, a₂) * g (b₁, b₂)) =
        fun a₂ b₂ => (f₁ a₁ * g₁ b₁ + f₁ a₁ * gr (b₁, b₂)) +
          (fr (a₁, a₂) * g₁ b₁ + fr (a₁, a₂) * gr (b₁, b₂)) := by
      ext a₂ b₂; simp only [fr, gr]; ring
    rw [hpt, relE_add, relE_add, relE_add, relE_const hR₂, hcross1, hcross2]
    ring
  have hvf : relE R (fun a _ => f a ^ 2) =
      relE R₁ (fun a₁ _ => f₁ a₁ ^ 2) +
      relE R₁ (fun a₁ _ => relE R₂ (fun a₂ _ => fr (a₁, a₂) ^ 2)) := by
    rw [hE_eq, ← relE_add]
    congr 1; ext a₁ b₁
    have hpt : (fun a₂ (_ : β₂) => f (a₁, a₂) ^ 2) =
        fun a₂ _ => (f₁ a₁ ^ 2 + (2 * f₁ a₁) * fr (a₁, a₂)) + fr (a₁, a₂) ^ 2 := by
      ext a₂ b₂; simp only [fr]; ring
    rw [hpt, relE_add, relE_add, relE_const hR₂, relE_const_mul, hfr0]
    ring
  have hvg : relE R (fun _ b => g b ^ 2) =
      relE R₁ (fun _ b₁ => g₁ b₁ ^ 2) +
      relE R₁ (fun _ b₁ => relE R₂ (fun _ b₂ => gr (b₁, b₂) ^ 2)) := by
    rw [hE_eq, ← relE_add]
    congr 1; ext a₁ b₁
    have hpt : (fun (_ : α₂) b₂ => g (b₁, b₂) ^ 2) =
        fun _ b₂ => (g₁ b₁ ^ 2 + (2 * g₁ b₁) * gr (b₁, b₂)) + gr (b₁, b₂) ^ 2 := by
      ext a₂ b₂; simp only [gr]; ring
    rw [hpt, relE_add, relE_add, relE_const hR₂, relE_const_mul, hgr0]
    ring
  let A₁ := Real.sqrt (relE R₁ (fun a₁ _ => f₁ a₁ ^ 2))
  let B₁ := Real.sqrt (relE R₁ (fun _ b₁ => g₁ b₁ ^ 2))
  let A₂ := Real.sqrt (relE R₁ (fun a₁ _ => relE R₂ (fun a₂ _ => fr (a₁, a₂) ^ 2)))
  let B₂ := Real.sqrt (relE R₁ (fun _ b₁ => relE R₂ (fun _ b₂ => gr (b₁, b₂) ^ 2)))
  have hT1 : |relE R₁ (fun a₁ b₁ => f₁ a₁ * g₁ b₁)| ≤ Real.sqrt c₁ * A₁ * B₁ :=
    hasCorrBound_centered_apply hb₁ f₁ g₁ hf₁0 hg₁0
  have hT2 : |relE R₁ (fun a₁ b₁ => relE R₂ (fun a₂ b₂ => fr (a₁, a₂) * gr (b₁, b₂)))| ≤
      Real.sqrt c₂ * A₂ * B₂ := by
    have hpt : ∀ z ∈ R₁, |relE R₂ (fun a₂ b₂ => fr (z.1, a₂) * gr (z.2, b₂))| ≤
        Real.sqrt c₂ * Real.sqrt (relE R₂ (fun a₂ _ => fr (z.1, a₂) ^ 2)) *
          Real.sqrt (relE R₂ (fun _ b₂ => gr (z.2, b₂) ^ 2)) :=
      fun z _ => hasCorrBound_centered_apply hb₂ (fun a₂ => fr (z.1, a₂))
        (fun b₂ => gr (z.2, b₂)) (hfr0 z.1) (hgr0 z.2)
    have hcard_pos : (0 : ℝ) < R₁.card := Nat.cast_pos.mpr hR₁.card_pos
    have h1 : |relE R₁ (fun a₁ b₁ => relE R₂ (fun a₂ b₂ => fr (a₁, a₂) * gr (b₁, b₂)))| ≤
        Real.sqrt c₂ * relE R₁ (fun a₁ b₁ =>
          Real.sqrt (relE R₂ (fun a₂ _ => fr (a₁, a₂) ^ 2)) *
          Real.sqrt (relE R₂ (fun _ b₂ => gr (b₁, b₂) ^ 2))) := by
      unfold relE
      rw [abs_div, abs_of_pos hcard_pos, ← mul_div_assoc, div_le_div_iff_of_pos_right hcard_pos,
        Finset.mul_sum]
      calc
        |∑ z ∈ R₁, relE R₂ (fun a₂ b₂ => fr (z.1, a₂) * gr (z.2, b₂))|
          ≤ ∑ z ∈ R₁, |relE R₂ (fun a₂ b₂ => fr (z.1, a₂) * gr (z.2, b₂))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ z ∈ R₁, Real.sqrt c₂ * (Real.sqrt (relE R₂ (fun a₂ _ => fr (z.1, a₂) ^ 2)) *
              Real.sqrt (relE R₂ (fun _ b₂ => gr (z.2, b₂) ^ 2))) :=
            Finset.sum_le_sum fun z hz => by rw [← mul_assoc]; exact hpt z hz
    have hcs : relE R₁ (fun a₁ b₁ =>
        Real.sqrt (relE R₂ (fun a₂ _ => fr (a₁, a₂) ^ 2)) *
        Real.sqrt (relE R₂ (fun _ b₂ => gr (b₁, b₂) ^ 2))) ≤ A₂ * B₂ := by
      have hsq_le : (relE R₁ (fun a₁ b₁ =>
          Real.sqrt (relE R₂ (fun a₂ _ => fr (a₁, a₂) ^ 2)) *
          Real.sqrt (relE R₂ (fun _ b₂ => gr (b₁, b₂) ^ 2)))) ^ 2 ≤ (A₂ * B₂) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (relE_nonneg R₁ fun _ _ => relE_nonneg R₂ fun _ _ => sq_nonneg _),
          Real.sq_sqrt (relE_nonneg R₁ fun _ _ => relE_nonneg R₂ fun _ _ => sq_nonneg _)]
        unfold relE
        rw [div_pow, div_mul_div_comm, ← sq, div_le_div_iff_of_pos_right (sq_pos_of_pos hcard_pos)]
        have hraw := Finset.sum_mul_sq_le_sq_mul_sq R₁
          (fun z => Real.sqrt (relE R₂ (fun a₂ _ => fr (z.1, a₂) ^ 2)))
          (fun z => Real.sqrt (relE R₂ (fun _ b₂ => gr (z.2, b₂) ^ 2)))
        refine le_trans hraw ?_
        apply le_of_eq
        congr 1
        · refine Finset.sum_congr rfl fun z _ =>
            Real.sq_sqrt (relE_nonneg R₂ fun _ _ => sq_nonneg _)
        · refine Finset.sum_congr rfl fun z _ =>
            Real.sq_sqrt (relE_nonneg R₂ fun _ _ => sq_nonneg _)
      have hnn : 0 ≤ relE R₁ (fun a₁ b₁ =>
          Real.sqrt (relE R₂ (fun a₂ _ => fr (a₁, a₂) ^ 2)) *
          Real.sqrt (relE R₂ (fun _ b₂ => gr (b₁, b₂) ^ 2))) :=
        relE_nonneg R₁ fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      have hnn2 : 0 ≤ A₂ * B₂ := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      nlinarith
    calc
      |relE R₁ (fun a₁ b₁ => relE R₂ (fun a₂ b₂ => fr (a₁, a₂) * gr (b₁, b₂)))|
        ≤ Real.sqrt c₂ * relE R₁ (fun a₁ b₁ =>
            Real.sqrt (relE R₂ (fun a₂ _ => fr (a₁, a₂) ^ 2)) *
            Real.sqrt (relE R₂ (fun _ b₂ => gr (b₁, b₂) ^ 2))) := h1
      _ ≤ Real.sqrt c₂ * (A₂ * B₂) := mul_le_mul_of_nonneg_left hcs (Real.sqrt_nonneg _)
      _ = Real.sqrt c₂ * A₂ * B₂ := by ring
  let M := max c₁ c₂
  have hM1 : Real.sqrt c₁ ≤ Real.sqrt M := Real.sqrt_le_sqrt (le_max_left _ _)
  have hM2 : Real.sqrt c₂ ≤ Real.sqrt M := Real.sqrt_le_sqrt (le_max_right _ _)
  have hA₁0 : 0 ≤ A₁ := Real.sqrt_nonneg _
  have hB₁0 : 0 ≤ B₁ := Real.sqrt_nonneg _
  have hA₂0 : 0 ≤ A₂ := Real.sqrt_nonneg _
  have hB₂0 : 0 ≤ B₂ := Real.sqrt_nonneg _
  have habs : |relE R (fun a b => f a * g b)| ≤ Real.sqrt M * (A₁ * B₁ + A₂ * B₂) := by
    rw [hcov]
    calc
      |relE R₁ (fun a₁ b₁ => f₁ a₁ * g₁ b₁) +
          relE R₁ (fun a₁ b₁ => relE R₂ (fun a₂ b₂ => fr (a₁, a₂) * gr (b₁, b₂)))|
        ≤ |relE R₁ (fun a₁ b₁ => f₁ a₁ * g₁ b₁)| +
          |relE R₁ (fun a₁ b₁ => relE R₂ (fun a₂ b₂ => fr (a₁, a₂) * gr (b₁, b₂)))| :=
            abs_add_le _ _
      _ ≤ Real.sqrt c₁ * A₁ * B₁ + Real.sqrt c₂ * A₂ * B₂ := add_le_add hT1 hT2
      _ ≤ Real.sqrt M * A₁ * B₁ + Real.sqrt M * A₂ * B₂ := by
            gcongr
      _ = Real.sqrt M * (A₁ * B₁ + A₂ * B₂) := by ring
  have hA_sq : A₁ ^ 2 + A₂ ^ 2 = relE R (fun a _ => f a ^ 2) := by
    rw [hvf, Real.sq_sqrt (relE_nonneg R₁ fun _ _ => sq_nonneg _),
      Real.sq_sqrt (relE_nonneg R₁ fun _ _ => relE_nonneg R₂ fun _ _ => sq_nonneg _)]
  have hB_sq : B₁ ^ 2 + B₂ ^ 2 = relE R (fun _ b => g b ^ 2) := by
    rw [hvg, Real.sq_sqrt (relE_nonneg R₁ fun _ _ => sq_nonneg _),
      Real.sq_sqrt (relE_nonneg R₁ fun _ _ => relE_nonneg R₂ fun _ _ => sq_nonneg _)]
  have hM0 : 0 ≤ M := le_max_of_le_left hb₁.1
  have hcs2 : (A₁ * B₁ + A₂ * B₂) ^ 2 ≤ (A₁ ^ 2 + A₂ ^ 2) * (B₁ ^ 2 + B₂ ^ 2) := by
    nlinarith [sq_nonneg (A₁ * B₂ - A₂ * B₁)]
  calc
    (relE R (fun a b => f a * g b)) ^ 2
      = |relE R (fun a b => f a * g b)| ^ 2 := (sq_abs _).symm
    _ ≤ (Real.sqrt M * (A₁ * B₁ + A₂ * B₂)) ^ 2 := by
        nlinarith [abs_nonneg (relE R (fun a b => f a * g b)), Real.sqrt_nonneg M,
          mul_nonneg hA₁0 hB₁0, mul_nonneg hA₂0 hB₂0]
    _ = M * (A₁ * B₁ + A₂ * B₂) ^ 2 := by rw [mul_pow, Real.sq_sqrt hM0]
    _ ≤ M * ((A₁ ^ 2 + A₂ ^ 2) * (B₁ ^ 2 + B₂ ^ 2)) :=
        mul_le_mul_of_nonneg_left hcs2 hM0
    _ = M * (relE R (fun a _ => f a ^ 2) * relE R (fun _ b => g b ^ 2)) := by
        rw [hA_sq, hB_sq]

private lemma hasCorrBound_full_prod {α β : Type*} [DecidableEq α] [DecidableEq β]
    {A : Finset α} {B : Finset β} (hA : A.Nonempty) (hB : B.Nonempty) :
    HasCorrBound (A ×ˢ B) 0 := by
  have hR : (A ×ˢ B).Nonempty := hA.product hB
  refine hasCorrBound_of_centered hR le_rfl fun f g hf _ => ?_
  have hzero : relE (A ×ˢ B) (fun a b => f a * g b) = 0 := by
    unfold relE at hf ⊢
    have hcard : ((A ×ˢ B).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hR)
    have hsumf : ∑ z ∈ A ×ˢ B, f z.1 = 0 := (div_eq_zero_iff.mp hf).resolve_right hcard
    rw [Finset.sum_product] at hsumf ⊢
    simp only [Finset.sum_const, nsmul_eq_mul] at hsumf
    have hBne : (B.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hB)
    have hsumA : ∑ a ∈ A, f a = 0 := by
      have : (B.card : ℝ) * ∑ a ∈ A, f a = 0 := by
        rw [Finset.mul_sum]
        simpa [mul_comm] using hsumf
      exact (mul_eq_zero.mp this).resolve_left hBne
    have hnum : ∑ a ∈ A, ∑ b ∈ B, f a * g b = 0 := by
      calc
        ∑ a ∈ A, ∑ b ∈ B, f a * g b
          = ∑ a ∈ A, f a * ∑ b ∈ B, g b := Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
        _ = (∑ a ∈ A, f a) * ∑ b ∈ B, g b := (Finset.sum_mul _ _ _).symm
        _ = 0 := by rw [hsumA, zero_mul]
    rw [hnum, zero_div]
  rw [hzero, zero_pow two_ne_zero, zero_mul]

private lemma relCP_pullback_left {α₁ β₁ α₂ β₂ : Type*} [DecidableEq α₁] [DecidableEq β₁]
    [DecidableEq α₂] [DecidableEq β₂]
    {R₁ : Finset (α₁ × β₁)} {R₂ : Finset (α₂ × β₂)}
    (hR₂ : R₂.Nonempty) (f₁ : α₁ → ℝ) (g₁ : β₁ → ℝ) :
    relCP ((R₁ ×ˢ R₂).image fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2)))
      (fun a => f₁ a.1) (fun b => g₁ b.1) = relCP R₁ f₁ g₁ := by
  let R := (R₁ ×ˢ R₂).image fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2))
  have hinj : Set.InjOn (fun p : (α₁ × β₁) × (α₂ × β₂) => ((p.1.1, p.2.1), (p.1.2, p.2.2)))
      ↑(R₁ ×ˢ R₂) := by
    rintro ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩ _ ⟨⟨a₁', b₁'⟩, ⟨a₂', b₂'⟩⟩ _ h
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    rfl
  have hE : ∀ F : α₁ → β₁ → ℝ,
      relE R (fun a b => F a.1 b.1) = relE R₁ F := by
    intro F
    unfold relE
    have hcard : (R.card : ℝ) = (R₁.card : ℝ) * (R₂.card : ℝ) := by
      rw [Finset.card_image_of_injOn hinj, Finset.card_product, Nat.cast_mul]
    rw [Finset.sum_image hinj, Finset.sum_product, hcard]
    have hR₂ne : (R₂.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hR₂)
    have hsum : ∑ p ∈ R₁, ∑ _q ∈ R₂, F p.1 p.2 = (R₂.card : ℝ) * ∑ p ∈ R₁, F p.1 p.2 := by
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
    rw [hsum, mul_comm (R₁.card : ℝ), mul_div_mul_left _ _ hR₂ne]
  unfold relCP
  dsimp only
  have h1 : relE R ((fun a (_ : β₁ × β₂) => f₁ a.1) * (fun (_ : α₁ × α₂) b => g₁ b.1)) =
      relE R₁ ((fun a (_ : β₁) => f₁ a) * (fun (_ : α₁) b => g₁ b)) := hE (fun a b => f₁ a * g₁ b)
  have h2 : relE R (fun a (_ : β₁ × β₂) => f₁ a.1) = relE R₁ (fun a (_ : β₁) => f₁ a) :=
    hE (fun a _ => f₁ a)
  have h3 : relE R (fun (_ : α₁ × α₂) b => g₁ b.1) = relE R₁ (fun (_ : α₁) b => g₁ b) :=
    hE (fun _ b => g₁ b)
  have h4 : relV R (fun a (_ : β₁ × β₂) => f₁ a.1) = relV R₁ (fun a (_ : β₁) => f₁ a) := by
    unfold relV; rw [h2]; exact hE (fun a _ => (f₁ a - relE R₁ (fun a _ => f₁ a)) ^ 2)
  have h5 : relV R (fun (_ : α₁ × α₂) b => g₁ b.1) = relV R₁ (fun (_ : α₁) b => g₁ b) := by
    unfold relV; rw [h3]; exact hE (fun _ b => (g₁ b - relE R₁ (fun _ b => g₁ b)) ^ 2)
  exact Prod.ext (by rw [h1, h2, h3]) (by rw [h4, h5])

private lemma relCP_pullback_right {α₁ β₁ α₂ β₂ : Type*} [DecidableEq α₁] [DecidableEq β₁]
    [DecidableEq α₂] [DecidableEq β₂]
    {R₁ : Finset (α₁ × β₁)} {R₂ : Finset (α₂ × β₂)}
    (hR₁ : R₁.Nonempty) (f₂ : α₂ → ℝ) (g₂ : β₂ → ℝ) :
    relCP ((R₁ ×ˢ R₂).image fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2)))
      (fun a => f₂ a.2) (fun b => g₂ b.2) = relCP R₂ f₂ g₂ := by
  let R := (R₁ ×ˢ R₂).image fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2))
  have hinj : Set.InjOn (fun p : (α₁ × β₁) × (α₂ × β₂) => ((p.1.1, p.2.1), (p.1.2, p.2.2)))
      ↑(R₁ ×ˢ R₂) := by
    rintro ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩ _ ⟨⟨a₁', b₁'⟩, ⟨a₂', b₂'⟩⟩ _ h
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    rfl
  have hE : ∀ F : α₂ → β₂ → ℝ,
      relE R (fun a b => F a.2 b.2) = relE R₂ F := by
    intro F
    unfold relE
    have hcard : (R.card : ℝ) = (R₁.card : ℝ) * (R₂.card : ℝ) := by
      rw [Finset.card_image_of_injOn hinj, Finset.card_product, Nat.cast_mul]
    rw [Finset.sum_image hinj, Finset.sum_product, hcard]
    have hR₁ne : (R₁.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hR₁)
    have hsum : ∑ _p ∈ R₁, ∑ q ∈ R₂, F q.1 q.2 = (R₁.card : ℝ) * ∑ q ∈ R₂, F q.1 q.2 := by
      simp only [Finset.sum_const, nsmul_eq_mul]
    rw [hsum, mul_div_mul_left _ _ hR₁ne]
  unfold relCP
  dsimp only
  have h1 : relE R ((fun a (_ : β₁ × β₂) => f₂ a.2) * (fun (_ : α₁ × α₂) b => g₂ b.2)) =
      relE R₂ ((fun a (_ : β₂) => f₂ a) * (fun (_ : α₂) b => g₂ b)) := hE (fun a b => f₂ a * g₂ b)
  have h2 : relE R (fun a (_ : β₁ × β₂) => f₂ a.2) = relE R₂ (fun a (_ : β₂) => f₂ a) :=
    hE (fun a _ => f₂ a)
  have h3 : relE R (fun (_ : α₁ × α₂) b => g₂ b.2) = relE R₂ (fun (_ : α₂) b => g₂ b) :=
    hE (fun _ b => g₂ b)
  have h4 : relV R (fun a (_ : β₁ × β₂) => f₂ a.2) = relV R₂ (fun a (_ : β₂) => f₂ a) := by
    unfold relV; rw [h2]; exact hE (fun a _ => (f₂ a - relE R₂ (fun a _ => f₂ a)) ^ 2)
  have h5 : relV R (fun (_ : α₁ × α₂) b => g₂ b.2) = relV R₂ (fun (_ : α₂) b => g₂ b) := by
    unfold relV; rw [h3]; exact hE (fun _ b => (g₂ b - relE R₂ (fun _ b => g₂ b)) ^ 2)
  exact Prod.ext (by rw [h1, h2, h3]) (by rw [h4, h5])

private lemma relCP_map_bijective {α₁ β₁ α₂ β₂ : Type*} [DecidableEq α₂] [DecidableEq β₂]
    {R₁ : Finset (α₁ × β₁)} {R₂ : Finset (α₂ × β₂)}
    (φ : α₁ → α₂) (ψ : β₁ → β₂)
    (himg : R₁.image (fun z => (φ z.1, ψ z.2)) = R₂)
    (hinj : Set.InjOn (fun z : α₁ × β₁ => (φ z.1, ψ z.2)) ↑R₁)
    (f : α₂ → ℝ) (g : β₂ → ℝ) :
    relCP R₂ f g = relCP R₁ (f ∘ φ) (g ∘ ψ) := by
  have hE : ∀ F : α₂ → β₂ → ℝ, relE R₂ F = relE R₁ (fun a b => F (φ a) (ψ b)) := by
    intro F
    unfold relE
    rw [← himg, Finset.sum_image hinj, Finset.card_image_of_injOn hinj]
  unfold relCP
  dsimp only [Function.comp_def]
  have h1 : relE R₂ ((fun a (_ : β₂) => f a) * (fun (_ : α₂) b => g b)) =
      relE R₁ ((fun a (_ : β₁) => f (φ a)) * (fun (_ : α₁) b => g (ψ b))) :=
    hE (fun a b => f a * g b)
  have h2 : relE R₂ (fun a (_ : β₂) => f a) = relE R₁ (fun a (_ : β₁) => f (φ a)) :=
    hE (fun a _ => f a)
  have h3 : relE R₂ (fun (_ : α₂) b => g b) = relE R₁ (fun (_ : α₁) b => g (ψ b)) :=
    hE (fun _ b => g b)
  have h4 : relV R₂ (fun a (_ : β₂) => f a) = relV R₁ (fun a (_ : β₁) => f (φ a)) := by
    unfold relV; rw [h2]; exact hE (fun a _ => (f a - relE R₁ (fun a _ => f (φ a))) ^ 2)
  have h5 : relV R₂ (fun (_ : α₂) b => g b) = relV R₁ (fun (_ : α₁) b => g (ψ b)) := by
    unfold relV; rw [h3]; exact hE (fun _ b => (g b - relE R₁ (fun _ b => g (ψ b))) ^ 2)
  exact Prod.ext (by rw [h1, h2, h3]) (by rw [h4, h5])

-- Concrete residue relation Rmod m and small prime cases

private def Rmod (m : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range m) ×ˢ (Finset.range m)).filter fun z : ℕ × ℕ =>
    Nat.Coprime (z.2 * z.1 * (z.1 + 2) * (z.2 * z.1 + 2) * (z.2 * (z.1 + 2) + m - 2)) m

private lemma coprime_sub_one_self {m : ℕ} (hm : 1 ≤ m) : Nat.Coprime (m - 1) m := by
  have h : m - 1 + 1 = m := Nat.sub_add_cancel hm
  rw [← h]
  exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)

private lemma coprime_two_mul_sub_one {m : ℕ} (hm : 1 ≤ m) : Nat.Coprime (2 * m - 1) m := by
  have h : 2 * m - 1 + 1 = 2 * m := Nat.sub_add_cancel (by omega)
  rw [Nat.coprime_iff_gcd_eq_one]
  have hdvd : Nat.gcd (2 * m - 1) m ∣ 1 := by
    have h1 : Nat.gcd (2 * m - 1) m ∣ 2 * m - 1 := Nat.gcd_dvd_left _ _
    have h2 : Nat.gcd (2 * m - 1) m ∣ 2 * m := dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) 2
    rw [← h] at h2
    exact (Nat.dvd_add_right h1).mp h2
  exact Nat.eq_one_of_dvd_one hdvd

private lemma Rmod_nonempty {m : ℕ} (hm : 2 ≤ m) : (Rmod m).Nonempty := by
  refine ⟨(m - 1, 1), ?_⟩
  simp only [Rmod, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  have h1 : 1 * (m - 1) = m - 1 := one_mul _
  have h2 : m - 1 + 2 = m + 1 := by omega
  have h4 : 1 * (m - 1 + 2) + m - 2 = 2 * m - 1 := by omega
  rw [h1, h4, h2]
  have hc1 : Nat.Coprime (m - 1) m := coprime_sub_one_self (by omega)
  have hc2 : Nat.Coprime (m + 1) m := Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
  have hc3 : Nat.Coprime (2 * m - 1) m := coprime_two_mul_sub_one (by omega)
  exact ((hc1.mul_left hc2).mul_left hc2).mul_left hc3

private lemma Rmod_two : Rmod 2 = {(1, 1)} := by decide

private lemma Rmod_three : Rmod 3 = {(2, 1)} := by decide

private lemma Rmod_five :
    Rmod 5 = {(1, 1), (1, 2), (2, 1), (2, 2), (4, 1), (4, 3), (4, 4)} := by decide

private lemma hasCorrBound_singleton {α β : Type*} (z : α × β) : HasCorrBound ({z} : Finset (α × β)) 0 := by
  refine ⟨le_rfl, fun f g => ?_⟩
  unfold relCP relE relV
  simp

private lemma hasCorrBound_Rmod_two : HasCorrBound (Rmod 2) 0 := by
  rw [Rmod_two]; exact hasCorrBound_singleton (1, 1)

private lemma hasCorrBound_Rmod_three : HasCorrBound (Rmod 3) 0 := by
  rw [Rmod_three]; exact hasCorrBound_singleton (2, 1)

private lemma hasCorrBound_Rmod_five : HasCorrBound (Rmod 5) (11 / 18) := by
  refine hasCorrBound_of_centered (Rmod_nonempty (by decide)) (by norm_num) fun f g hf hg => ?_
  rw [Rmod_five] at hf hg ⊢
  unfold relE at hf hg ⊢
  simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
    Prod.mk.injEq, Nat.reduceEqDiff, and_self, and_false, false_and, or_self, not_false_eq_true,
    Finset.card_insert_of_notMem, Finset.card_singleton] at hf hg ⊢
  norm_num at hf hg ⊢
  set x1 := f 1
  set x2 := f 2
  set x4 := f 4
  set y1 := g 1
  set y2 := g 2
  set y3 := g 3
  set y4 := g 4
  have hsumf : 2 * x1 + 2 * x2 + 3 * x4 = 0 := by linarith
  have hsumg : 3 * y1 + 2 * y2 + y3 + y4 = 0 := by linarith
  have hN1 : x1 + x2 + x4 = -x4 / 2 := by linarith
  have hN2 : x1 + x2 = -3 * x4 / 2 := by linarith
  have hcov : x1 * y1 + x1 * y2 + x2 * y1 + x2 * y2 + x4 * y1 + x4 * y3 + x4 * y4 =
      (-x4 / 2) * y1 + (-3 * x4 / 2) * y2 + x4 * y3 + x4 * y4 := by
    linear_combination y1 * hN1 + y2 * hN2
  have hcs : ((-x4 / 2) * y1 + (-3 * x4 / 2) * y2 + x4 * y3 + x4 * y4) ^ 2 ≤
      (77 / 24 * x4 ^ 2) * (3 * y1 ^ 2 + 2 * y2 ^ 2 + y3 ^ 2 + y4 ^ 2) := by
    have hdiff :
        (77 / 24 * x4 ^ 2) * (3 * y1 ^ 2 + 2 * y2 ^ 2 + y3 ^ 2 + y4 ^ 2) -
        ((-x4 / 2) * y1 + (-3 * x4 / 2) * y2 + x4 * y3 + x4 * y4) ^ 2 =
        1 / 24 * (x4 * (9 * y1 - 2 * y2)) ^ 2 +
        1 / 12 * (x4 * (6 * y1 + y3)) ^ 2 +
        1 / 12 * (x4 * (6 * y1 + y4)) ^ 2 +
        1 / 8 * (x4 * (4 * y2 + 3 * y3)) ^ 2 +
        1 / 8 * (x4 * (4 * y2 + 3 * y4)) ^ 2 +
        (x4 * (y3 - y4)) ^ 2 := by ring
    have hnn : (0 : ℝ) ≤
        1 / 24 * (x4 * (9 * y1 - 2 * y2)) ^ 2 +
        1 / 12 * (x4 * (6 * y1 + y3)) ^ 2 +
        1 / 12 * (x4 * (6 * y1 + y4)) ^ 2 +
        1 / 8 * (x4 * (4 * y2 + 3 * y3)) ^ 2 +
        1 / 8 * (x4 * (4 * y2 + 3 * y4)) ^ 2 +
        (x4 * (y3 - y4)) ^ 2 := by positivity
    linarith
  have hvarf : 21 / 4 * x4 ^ 2 ≤ 2 * x1 ^ 2 + 2 * x2 ^ 2 + 3 * x4 ^ 2 := by
    have hsq : 0 ≤ (x1 - x2) ^ 2 := sq_nonneg _
    have hid : 2 * x1 ^ 2 + 2 * x2 ^ 2 = (x1 + x2) ^ 2 + (x1 - x2) ^ 2 := by ring
    rw [hN2] at hid
    linarith
  have hvarg : 0 ≤ 3 * y1 ^ 2 + 2 * y2 ^ 2 + y3 ^ 2 + y4 ^ 2 := by positivity
  have hnum : (x1 * y1 + x1 * y2 + x2 * y1 + x2 * y2 + x4 * y1 + x4 * y3 + x4 * y4) ^ 2 ≤
      (11 / 18) * ((2 * x1 ^ 2 + 2 * x2 ^ 2 + 3 * x4 ^ 2) *
        (3 * y1 ^ 2 + 2 * y2 ^ 2 + y3 ^ 2 + y4 ^ 2)) := by
    rw [hcov]
    have h1 : 77 / 24 * x4 ^ 2 ≤ 11 / 18 * (2 * x1 ^ 2 + 2 * x2 ^ 2 + 3 * x4 ^ 2) := by linarith
    have h2 : (77 / 24 * x4 ^ 2) * (3 * y1 ^ 2 + 2 * y2 ^ 2 + y3 ^ 2 + y4 ^ 2) ≤
        (11 / 18 * (2 * x1 ^ 2 + 2 * x2 ^ 2 + 3 * x4 ^ 2)) *
          (3 * y1 ^ 2 + 2 * y2 ^ 2 + y3 ^ 2 + y4 ^ 2) :=
      mul_le_mul_of_nonneg_right h1 hvarg
    have h3 : (11 / 18 * (2 * x1 ^ 2 + 2 * x2 ^ 2 + 3 * x4 ^ 2)) *
        (3 * y1 ^ 2 + 2 * y2 ^ 2 + y3 ^ 2 + y4 ^ 2) =
        11 / 18 * ((2 * x1 ^ 2 + 2 * x2 ^ 2 + 3 * x4 ^ 2) *
          (3 * y1 ^ 2 + 2 * y2 ^ 2 + y3 ^ 2 + y4 ^ 2)) := by ring
    linarith
  have hsum1 : x1 * y1 + x1 * y2 + x2 * y1 + x2 * y2 + x4 * y1 + x4 * y3 + x4 * y4 =
      x1 * y1 + (x1 * y2 + (x2 * y1 + (x2 * y2 + (x4 * y1 + (x4 * y3 + x4 * y4))))) := by ring
  have hsum2 : 2 * x1 ^ 2 + 2 * x2 ^ 2 + 3 * x4 ^ 2 =
      x1 ^ 2 + (x1 ^ 2 + (x2 ^ 2 + (x2 ^ 2 + (x4 ^ 2 + (x4 ^ 2 + x4 ^ 2))))) := by ring
  have hsum3 : 3 * y1 ^ 2 + 2 * y2 ^ 2 + y3 ^ 2 + y4 ^ 2 =
      y1 ^ 2 + (y2 ^ 2 + (y1 ^ 2 + (y2 ^ 2 + (y1 ^ 2 + (y3 ^ 2 + y4 ^ 2))))) := by ring
  rw [← hsum1, ← hsum2, ← hsum3]
  have h49 : (0 : ℝ) < 49 := by norm_num
  rw [div_pow, div_mul_div_comm, ← mul_div_assoc]
  have hden : (7 : ℝ) ^ 2 = 49 := by norm_num
  have hden2 : (7 : ℝ) * 7 = 49 := by norm_num
  rw [hden, hden2, div_le_div_iff_of_pos_right h49]
  exact hnum

private lemma attain_Rmod_five :
    ∃ f g : ℕ → ℝ, 0 < (relCP (Rmod 5) f g).2 ∧
      (relCP (Rmod 5) f g).1 = (11 / 18 : ℝ) * (relCP (Rmod 5) f g).2 := by
  let f : ℕ → ℝ := fun h => if h = 4 then 4 else -3
  let g : ℕ → ℝ := fun b => if b = 1 then -2 else if b = 2 then -9 else 12
  refine ⟨f, g, ?_, ?_⟩
  · unfold relCP relV relE
    rw [Rmod_five]
    simp [f, g]
    norm_num
  · unfold relCP relV relE
    rw [Rmod_five]
    simp [f, g]
    norm_num

private lemma corr_transfer_of_bij {α₁ β₁ α₂ β₂ : Type*} [DecidableEq α₂] [DecidableEq β₂]
    {R₁ : Finset (α₁ × β₁)} {R₂ : Finset (α₂ × β₂)}
    (φ : α₁ → α₂) (ψ : β₁ → β₂)
    (himg : R₁.image (fun z => (φ z.1, ψ z.2)) = R₂)
    (hinjA : ∀ z₁ ∈ R₁, ∀ z₂ ∈ R₁, φ z₁.1 = φ z₂.1 → z₁.1 = z₂.1)
    (hinjB : ∀ z₁ ∈ R₁, ∀ z₂ ∈ R₁, ψ z₁.2 = ψ z₂.2 → z₁.2 = z₂.2) :
    (∀ c, HasCorrBound R₂ c → HasCorrBound R₁ c) ∧
    (∀ c, (∃ f g, 0 < (relCP R₂ f g).2 ∧ (relCP R₂ f g).1 = c * (relCP R₂ f g).2) →
      (∃ f g, 0 < (relCP R₁ f g).2 ∧ (relCP R₁ f g).1 = c * (relCP R₁ f g).2)) := by
  have hinj : Set.InjOn (fun z : α₁ × β₁ => (φ z.1, ψ z.2)) ↑R₁ := by
    intro z₁ hz₁ z₂ hz₂ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (hinjA z₁ hz₁ z₂ hz₂ h.1) (hinjB z₁ hz₁ z₂ hz₂ h.2)
  refine ⟨fun c hc => ⟨hc.1, fun f g => ?_⟩, fun c ⟨f, g, hpos, heq⟩ => ?_⟩
  · classical
    let f₂ : α₂ → ℝ := fun a₂ =>
      if h : ∃ z ∈ R₁, φ z.1 = a₂ then f (Classical.choose h).1 else 0
    let g₂ : β₂ → ℝ := fun b₂ =>
      if h : ∃ z ∈ R₁, ψ z.2 = b₂ then g (Classical.choose h).2 else 0
    have hf₂ : ∀ z ∈ R₁, f₂ (φ z.1) = f z.1 := by
      intro z hz
      have hex : ∃ w ∈ R₁, φ w.1 = φ z.1 := ⟨z, hz, rfl⟩
      simp only [f₂, hex, dite_true]
      have hspec := Classical.choose_spec hex
      rw [hinjA _ hspec.1 z hz hspec.2]
    have hg₂ : ∀ z ∈ R₁, g₂ (ψ z.2) = g z.2 := by
      intro z hz
      have hex : ∃ w ∈ R₁, ψ w.2 = ψ z.2 := ⟨z, hz, rfl⟩
      simp only [g₂, hex, dite_true]
      have hspec := Classical.choose_spec hex
      rw [hinjB _ hspec.1 z hz hspec.2]
    have hcp : relCP R₂ f₂ g₂ = relCP R₁ f g := by
      rw [relCP_map_bijective φ ψ himg hinj f₂ g₂]
      have hE1 : ∀ F G : α₁ → β₁ → ℝ, (∀ z ∈ R₁, F z.1 z.2 = G z.1 z.2) →
          relE R₁ F = relE R₁ G := fun F G h => by
        unfold relE; rw [Finset.sum_congr rfl fun z hz => h z hz]
      unfold relCP
      dsimp only [Function.comp_def]
      have hA : relE R₁ (fun a (_ : β₁) => f₂ (φ a)) = relE R₁ (fun a _ => f a) :=
        hE1 _ _ fun z hz => hf₂ z hz
      have hB : relE R₁ (fun (_ : α₁) b => g₂ (ψ b)) = relE R₁ (fun _ b => g b) :=
        hE1 _ _ fun z hz => hg₂ z hz
      have hAB : relE R₁ ((fun a (_ : β₁) => f₂ (φ a)) * (fun (_ : α₁) b => g₂ (ψ b))) =
          relE R₁ ((fun a (_ : β₁) => f a) * (fun (_ : α₁) b => g b)) :=
        hE1 _ _ fun z hz => by simp [Pi.mul_apply, hf₂ z hz, hg₂ z hz]
      have hVA : relV R₁ (fun a (_ : β₁) => f₂ (φ a)) = relV R₁ (fun a (_ : β₁) => f a) := by
        unfold relV; rw [hA]; exact hE1 _ _ fun z hz => by dsimp only; rw [hf₂ z hz]
      have hVB : relV R₁ (fun (_ : α₁) b => g₂ (ψ b)) = relV R₁ (fun (_ : α₁) b => g b) := by
        unfold relV; rw [hB]; exact hE1 _ _ fun z hz => by dsimp only; rw [hg₂ z hz]
      exact Prod.ext (by rw [hA, hB, hAB]) (by rw [hVA, hVB])
    rw [← hcp]
    exact hc.2 f₂ g₂
  · refine ⟨f ∘ φ, g ∘ ψ, ?_, ?_⟩
    · rw [← relCP_map_bijective φ ψ himg hinj f g]; exact hpos
    · rw [← relCP_map_bijective φ ψ himg hinj f g]; exact heq

-- Prime p >= 7 analysis via ZMod p and involution sigma(x) = x / (x - 1)

section PrimeGeSeven

variable (p : ℕ) [hp : Fact p.Prime]

private def Hp : Finset (ZMod p) := Finset.univ.filter fun x : ZMod p => x ≠ 0 ∧ x ≠ 1

private def Bp : Finset (ZMod p) := Finset.univ.filter fun b : ZMod p => b ≠ 0

private def Rp : Finset (ZMod p × ZMod p) :=
  (Hp p ×ˢ Bp p).filter fun z => z.2 ≠ z.1 ∧ z.2 * (z.1 - 1) ≠ z.1

private def Hp2 : Finset (ZMod p) := (Hp p).erase 2

private noncomputable def sigma (x : ZMod p) : ZMod p := x * (x - 1)⁻¹

private lemma two_ne_zero_zmod (hp7 : 7 ≤ p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  omega

private lemma two_ne_one_zmod (_hp7 : 7 ≤ p) : (2 : ZMod p) ≠ 1 := by
  intro h
  have h1 : (1 : ZMod p) = 0 := by linear_combination h
  exact one_ne_zero h1

private lemma neg_two_ne_zero_zmod (hp7 : 7 ≤ p) : (-2 : ZMod p) ≠ 0 :=
  neg_ne_zero.mpr (two_ne_zero_zmod p hp7)

private lemma mem_Hp2_iff (x : ZMod p) : x ∈ Hp2 p ↔ x ≠ 0 ∧ x ≠ 1 ∧ x ≠ 2 := by
  simp only [Hp2, Hp, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
  tauto

private lemma sigma_mem_Hp2 {x : ZMod p} (hx : x ∈ Hp2 p) : sigma p x ∈ Hp2 p := by
  rw [mem_Hp2_iff] at hx ⊢
  have hx1 : x - 1 ≠ 0 := sub_ne_zero.mpr hx.2.1
  refine ⟨?_, ?_, ?_⟩
  · exact mul_ne_zero hx.1 (inv_ne_zero hx1)
  · intro h
    unfold sigma at h
    have hmul : x = x - 1 := by
      calc x = x * (x - 1)⁻¹ * (x - 1) := by rw [mul_assoc, inv_mul_cancel₀ hx1, mul_one]
        _ = 1 * (x - 1) := by rw [h]
        _ = x - 1 := one_mul _
    have : (1 : ZMod p) = 0 := by linear_combination hmul
    exact one_ne_zero this
  · intro h
    unfold sigma at h
    have hmul : x = 2 * (x - 1) := by
      calc x = x * (x - 1)⁻¹ * (x - 1) := by rw [mul_assoc, inv_mul_cancel₀ hx1, mul_one]
        _ = 2 * (x - 1) := by rw [h]
    have hx2 : x = 2 := by linear_combination -hmul
    exact hx.2.2 hx2

private lemma sigma_invol {x : ZMod p} (hx : x ∈ Hp2 p) : sigma p (sigma p x) = x := by
  rw [mem_Hp2_iff] at hx
  have hx1 : x - 1 ≠ 0 := sub_ne_zero.mpr hx.2.1
  unfold sigma
  have hsub : x * (x - 1)⁻¹ - 1 = (x - 1)⁻¹ := by
    have : (x * (x - 1)⁻¹ - 1) * (x - 1) = 1 := by
      rw [sub_mul, mul_assoc, inv_mul_cancel₀ hx1, mul_one, one_mul]; ring
    calc x * (x - 1)⁻¹ - 1
        = (x * (x - 1)⁻¹ - 1) * (x - 1) * (x - 1)⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hx1, mul_one]
      _ = 1 * (x - 1)⁻¹ := by rw [this]
      _ = (x - 1)⁻¹ := one_mul _
  rw [hsub, inv_inv, mul_assoc, inv_mul_cancel₀ hx1, mul_one]

private lemma sigma_ne_self {x : ZMod p} (hx : x ∈ Hp2 p) : sigma p x ≠ x := by
  rw [mem_Hp2_iff] at hx
  have hx1 : x - 1 ≠ 0 := sub_ne_zero.mpr hx.2.1
  intro h
  unfold sigma at h
  have hmul : x = x * (x - 1) := by
    calc x = x * (x - 1)⁻¹ * (x - 1) := by rw [mul_assoc, inv_mul_cancel₀ hx1, mul_one]
      _ = x * (x - 1) := by rw [h]
  have h2 : x * (x - 2) = 0 := by linear_combination -hmul
  rcases mul_eq_zero.mp h2 with h0 | h2'
  · exact hx.1 h0
  · exact hx.2.2 (sub_eq_zero.mp h2')

private lemma card_Hp (hp7 : 7 ≤ p) : (Hp p).card = p - 2 := by
  have heq : Hp p = (Finset.univ.erase (0 : ZMod p)).erase 1 := by
    ext x; simp only [Hp, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]
    tauto
  rw [heq, Finset.card_erase_of_mem, Finset.card_erase_of_mem (Finset.mem_univ 0),
    Finset.card_univ, ZMod.card]
  · omega
  · simp

private lemma card_Hp2 (hp7 : 7 ≤ p) : (Hp2 p).card = p - 3 := by
  have h2 : (2 : ZMod p) ∈ Hp p := by
    simp only [Hp, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨two_ne_zero_zmod p hp7, two_ne_one_zmod p hp7⟩
  rw [Hp2, Finset.card_erase_of_mem h2, card_Hp p hp7]
  omega

private lemma card_Bp : (Bp p).card = p - 1 := by
  have heq : Bp p = Finset.univ.erase (0 : ZMod p) := by
    ext x; simp [Bp]
  rw [heq, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card]

private lemma row_filter_two (_hp7 : 7 ≤ p) :
    (Bp p).filter (fun b => b ≠ (2 : ZMod p) ∧ b * ((2 : ZMod p) - 1) ≠ 2) = (Bp p).erase 2 := by
  ext b
  simp only [Finset.mem_filter, Finset.mem_erase]
  have h1 : (2 : ZMod p) - 1 = 1 := by ring
  rw [h1, mul_one]
  tauto

private lemma row_filter_Hp2 {x : ZMod p} (hx : x ∈ Hp2 p) :
    (Bp p).filter (fun b => b ≠ x ∧ b * (x - 1) ≠ x) = ((Bp p).erase x).erase (sigma p x) := by
  have hx' := (mem_Hp2_iff p x).mp hx
  have hx1 : x - 1 ≠ 0 := sub_ne_zero.mpr hx'.2.1
  ext b
  simp only [Finset.mem_filter, Finset.mem_erase]
  have hiff : b * (x - 1) ≠ x ↔ b ≠ sigma p x := by
    unfold sigma
    constructor
    · intro h heq
      apply h
      rw [heq, mul_assoc, inv_mul_cancel₀ hx1, mul_one]
    · intro h heq
      apply h
      calc b = b * (x - 1) * (x - 1)⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hx1, mul_one]
        _ = x * (x - 1)⁻¹ := by rw [heq]
  rw [hiff]
  tauto

private lemma col_filter_one :
    (Hp p).filter (fun x => (1 : ZMod p) ≠ x ∧ (1 : ZMod p) * (x - 1) ≠ x) = Hp p := by
  ext x
  simp only [Finset.mem_filter, and_iff_left_iff_imp]
  intro hx
  simp only [Hp, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  refine ⟨hx.2.symm, ?_⟩
  intro h
  have : (1 : ZMod p) = 0 := by linear_combination -h
  exact one_ne_zero this

private lemma col_filter_two :
    (Hp p).filter (fun x => (2 : ZMod p) ≠ x ∧ (2 : ZMod p) * (x - 1) ≠ x) = Hp2 p := by
  ext x
  simp only [Finset.mem_filter, Hp2, Finset.mem_erase]
  constructor
  · rintro ⟨hx, h1, _⟩; exact ⟨h1.symm, hx⟩
  · rintro ⟨h1, hx⟩
    refine ⟨hx, h1.symm, ?_⟩
    intro h
    apply h1
    linear_combination h

private lemma col_filter_Hp2 {b : ZMod p} (hb : b ∈ Hp2 p) :
    (Hp p).filter (fun x => b ≠ x ∧ b * (x - 1) ≠ x) = ((Hp p).erase b).erase (sigma p b) := by
  have hb' := (mem_Hp2_iff p b).mp hb
  have hb1 : b - 1 ≠ 0 := sub_ne_zero.mpr hb'.2.1
  ext x
  simp only [Finset.mem_filter, Finset.mem_erase]
  have hiff : b * (x - 1) ≠ x ↔ x ≠ sigma p b := by
    unfold sigma
    constructor
    · intro h heq
      apply h
      have h1 : b * (b * (b - 1)⁻¹ - 1) = b * (b - 1)⁻¹ := by
        have hsub : b * (b - 1)⁻¹ - 1 = (b - 1)⁻¹ := by
          have : (b * (b - 1)⁻¹ - 1) * (b - 1) = 1 := by
            rw [sub_mul, mul_assoc, inv_mul_cancel₀ hb1, mul_one, one_mul]; ring
          calc b * (b - 1)⁻¹ - 1
              = (b * (b - 1)⁻¹ - 1) * (b - 1) * (b - 1)⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hb1, mul_one]
            _ = 1 * (b - 1)⁻¹ := by rw [this]
            _ = (b - 1)⁻¹ := one_mul _
        rw [hsub]
      rw [heq, h1]
    · intro h heq
      apply h
      have hmul : x * (b - 1) = b := by linear_combination heq
      calc x = x * (b - 1) * (b - 1)⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hb1, mul_one]
        _ = b * (b - 1)⁻¹ := by rw [hmul]
  rw [hiff]
  tauto

private lemma hasCorrBound_Rp (hp7 : 7 ≤ p) :
    HasCorrBound (Rp p) (4 / (((p : ℝ) - 3) * ((p : ℝ) - 4))) := by
  have hp_pos3 : (0 : ℝ) < (p : ℝ) - 3 := by
    have : (7 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp7
    linarith
  have hp_pos4 : (0 : ℝ) < (p : ℝ) - 4 := by
    have : (7 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp7
    linarith
  have hp_pos2 : (0 : ℝ) < (p : ℝ) - 2 := by linarith
  have h2Hp : (2 : ZMod p) ∈ Hp p := by
    simp only [Hp, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨two_ne_zero_zmod p hp7, two_ne_one_zmod p hp7⟩
  have h1Bp : (1 : ZMod p) ∈ Bp p := by simp [Bp]
  have h2Bp : (2 : ZMod p) ∈ Bp p := by simp [Bp, two_ne_zero_zmod p hp7]
  have hRp_ne : (Rp p).Nonempty := by
    refine ⟨(2, 1), ?_⟩
    simp only [Rp, Finset.mem_filter, Finset.mem_product, h2Hp, h1Bp, true_and]
    refine ⟨(two_ne_one_zmod p hp7).symm, ?_⟩
    have : (1 : ZMod p) * (2 - 1) = 1 := by ring
    rw [this]; exact (two_ne_one_zmod p hp7).symm
  have hRp_sum_row : ∀ F : ZMod p → ZMod p → ℝ,
      ∑ z ∈ Rp p, F z.1 z.2 =
      ∑ x ∈ Hp p, ∑ b ∈ (Bp p).filter (fun b => b ≠ x ∧ b * (x - 1) ≠ x), F x b := by
    intro F
    unfold Rp
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_filter]
  have hRp_sum_col : ∀ F : ZMod p → ZMod p → ℝ,
      ∑ z ∈ Rp p, F z.1 z.2 =
      ∑ b ∈ Bp p, ∑ x ∈ (Hp p).filter (fun x => b ≠ x ∧ b * (x - 1) ≠ x), F x b := by
    intro F
    unfold Rp
    rw [Finset.sum_filter, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_filter]
  have hcard_row2 : ((Bp p).filter (fun b => b ≠ (2 : ZMod p) ∧ b * ((2 : ZMod p) - 1) ≠ 2)).card = p - 2 := by
    rw [row_filter_two p hp7, Finset.card_erase_of_mem h2Bp, card_Bp p]; omega
  have hcard_rowx : ∀ x ∈ Hp2 p,
      ((Bp p).filter (fun b => b ≠ x ∧ b * (x - 1) ≠ x)).card = p - 3 := by
    intro x hx
    rw [row_filter_Hp2 p hx]
    have hxBp : x ∈ Bp p := by simp [Bp, ((mem_Hp2_iff p x).mp hx).1]
    have hsBp : sigma p x ∈ Bp p := by simp [Bp, ((mem_Hp2_iff p _).mp (sigma_mem_Hp2 p hx)).1]
    have hsne : sigma p x ≠ x := sigma_ne_self p hx
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hsne, hsBp⟩),
      Finset.card_erase_of_mem hxBp, card_Bp p]
    omega
  have hcard_col1 : ((Hp p).filter (fun x => (1 : ZMod p) ≠ x ∧ (1 : ZMod p) * (x - 1) ≠ x)).card = p - 2 := by
    rw [col_filter_one p, card_Hp p hp7]
  have hcard_col2 : ((Hp p).filter (fun x => (2 : ZMod p) ≠ x ∧ (2 : ZMod p) * (x - 1) ≠ x)).card = p - 3 := by
    rw [col_filter_two p, card_Hp2 p hp7]
  have hcard_colb : ∀ b ∈ Hp2 p,
      ((Hp p).filter (fun x => b ≠ x ∧ b * (x - 1) ≠ x)).card = p - 4 := by
    intro b hb
    rw [col_filter_Hp2 p hb]
    have hbHp : b ∈ Hp p := Finset.mem_of_mem_erase hb
    have hsHp : sigma p b ∈ Hp p := Finset.mem_of_mem_erase (sigma_mem_Hp2 p hb)
    have hsne : sigma p b ≠ b := sigma_ne_self p hb
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hsne, hsHp⟩),
      Finset.card_erase_of_mem hbHp, card_Hp p hp7]
    omega
  have hBp_split : ∀ h : ZMod p → ℝ,
      ∑ b ∈ Bp p, h b = h 1 + h 2 + ∑ b ∈ Hp2 p, h b := by
    intro h
    have h1 : Bp p = insert 1 (Hp p) := by
      ext b; simp only [Bp, Hp, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hb1 : b = 1
      · subst hb1; simp
      · simp [hb1]
    have h1not : (1 : ZMod p) ∉ Hp p := by simp [Hp]
    rw [h1, Finset.sum_insert h1not, ← Finset.add_sum_erase (Hp p) h h2Hp]
    change h 1 + (h 2 + ∑ b ∈ Hp2 p, h b) = _
    ring
  have hHp_split : ∀ h : ZMod p → ℝ,
      ∑ x ∈ Hp p, h x = h 2 + ∑ x ∈ Hp2 p, h x := fun h =>
    (Finset.add_sum_erase (Hp p) h h2Hp).symm
  refine hasCorrBound_of_centered hRp_ne (by positivity) fun f g hf _ => ?_
  have hRcard_pos : (0 : ℝ) < (Rp p).card := Nat.cast_pos.mpr hRp_ne.card_pos
  have hRcard_ne : ((Rp p).card : ℝ) ≠ 0 := ne_of_gt hRcard_pos
  have hsum_f_zero : ∑ z ∈ Rp p, f z.1 = 0 := by
    unfold relE at hf
    exact (div_eq_zero_iff.mp hf).resolve_right hRcard_ne
  have hrow_sum : ∀ h : ZMod p → ℝ,
      ∑ z ∈ Rp p, h z.1 = ((p : ℝ) - 2) * h 2 + ((p : ℝ) - 3) * ∑ x ∈ Hp2 p, h x := by
    intro h
    rw [hRp_sum_row (fun x _ => h x), hHp_split]
    simp only [Finset.sum_const, nsmul_eq_mul, hcard_row2]
    have hcast2 : ((p - 2 : ℕ) : ℝ) = (p : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
    have hcast3 : ((p - 3 : ℕ) : ℝ) = (p : ℝ) - 3 := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [hcast2, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [hcard_rowx x hx, hcast3]
  set f2 : ℝ := f 2
  set S0 : ℝ := ∑ x ∈ Hp2 p, f x
  have hf_bal : ((p : ℝ) - 2) * f2 + ((p : ℝ) - 3) * S0 = 0 := by
    rw [← hrow_sum f]; exact hsum_f_zero
  have hS0 : S0 = -(((p : ℝ) - 2) / ((p : ℝ) - 3)) * f2 := by
    have hne : (p : ℝ) - 3 ≠ 0 := ne_of_gt hp_pos3
    field_simp [hne]; linarith
  let degB : ZMod p → ℝ := fun b =>
    (((Hp p).filter (fun x => b ≠ x ∧ b * (x - 1) ≠ x)).card : ℝ)
  let N : ZMod p → ℝ := fun b =>
    ∑ x ∈ (Hp p).filter (fun x => b ≠ x ∧ b * (x - 1) ≠ x), f x
  have hdegB_pos : ∀ b ∈ Bp p, 0 < degB b := by
    intro b hb
    by_cases hb1 : b = 1
    · subst hb1; simp only [degB, hcard_col1]; rw [Nat.cast_sub (by omega)]; push_cast; exact hp_pos2
    · by_cases hb2 : b = 2
      · subst hb2; simp only [degB, hcard_col2]; rw [Nat.cast_sub (by omega)]; push_cast; exact hp_pos3
      · have hbHp2 : b ∈ Hp2 p := by
          rw [mem_Hp2_iff]; simp only [Bp, Finset.mem_filter, Finset.mem_univ, true_and] at hb
          exact ⟨hb, hb1, hb2⟩
        simp only [degB, hcard_colb b hbHp2]; rw [Nat.cast_sub (by omega)]; push_cast; exact hp_pos4
  have hcov_sum : ∑ z ∈ Rp p, f z.1 * g z.2 = ∑ b ∈ Bp p, g b * N b := by
    rw [hRp_sum_col (fun x b => f x * g b)]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [N, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => mul_comm _ _
  have hvarg_sum : ∑ z ∈ Rp p, g z.2 ^ 2 = ∑ b ∈ Bp p, degB b * g b ^ 2 := by
    rw [hRp_sum_col (fun _ b => g b ^ 2)]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [degB, Finset.sum_const, nsmul_eq_mul]
  have hcs_b : (∑ b ∈ Bp p, g b * N b) ^ 2 ≤
      (∑ b ∈ Bp p, degB b * g b ^ 2) * (∑ b ∈ Bp p, N b ^ 2 / degB b) := by
    have hrew : ∑ b ∈ Bp p, g b * N b =
        ∑ b ∈ Bp p, (g b * Real.sqrt (degB b)) * (N b / Real.sqrt (degB b)) := by
      refine Finset.sum_congr rfl fun b hb => ?_
      have hsq : Real.sqrt (degB b) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hdegB_pos b hb))
      field_simp [hsq]
    rw [hrew]
    refine le_trans (Finset.sum_mul_sq_le_sq_mul_sq (Bp p)
      (fun b => g b * Real.sqrt (degB b)) (fun b => N b / Real.sqrt (degB b))) ?_
    apply le_of_eq
    congr 1
    · refine Finset.sum_congr rfl fun b hb => ?_
      rw [mul_pow, Real.sq_sqrt (le_of_lt (hdegB_pos b hb))]; ring
    · refine Finset.sum_congr rfl fun b hb => ?_
      rw [div_pow, Real.sq_sqrt (le_of_lt (hdegB_pos b hb))]
  -- Evaluate Qn = ∑_{b ∈ Bp} N b ^ 2 / degB b using involution sigma on Hp2
  have hN1 : N 1 = -f2 / ((p : ℝ) - 3) := by
    simp only [N, col_filter_one, hHp_split]
    have hne : (p : ℝ) - 3 ≠ 0 := ne_of_gt hp_pos3
    change f2 + S0 = _
    rw [hS0]; field_simp [hne]; ring
  have hN2 : N 2 = -(((p : ℝ) - 2) / ((p : ℝ) - 3)) * f2 := by
    simp only [N, col_filter_two]
    exact hS0
  have hNb : ∀ b ∈ Hp2 p, N b = -f2 / ((p : ℝ) - 3) - (f b + f (sigma p b)) := by
    intro b hb
    simp only [N, col_filter_Hp2 p hb]
    have hbHp : b ∈ Hp p := Finset.mem_of_mem_erase hb
    have hsHp : sigma p b ∈ Hp p := Finset.mem_of_mem_erase (sigma_mem_Hp2 p hb)
    have hsne : sigma p b ≠ b := sigma_ne_self p hb
    have h1 : f (sigma p b) + ∑ x ∈ ((Hp p).erase b).erase (sigma p b), f x =
        ∑ x ∈ (Hp p).erase b, f x :=
      Finset.add_sum_erase ((Hp p).erase b) f (Finset.mem_erase.mpr ⟨hsne, hsHp⟩)
    have h2 : f b + ∑ x ∈ (Hp p).erase b, f x = ∑ x ∈ Hp p, f x :=
      Finset.add_sum_erase (Hp p) f hbHp
    have htot : ∑ x ∈ Hp p, f x = -f2 / ((p : ℝ) - 3) := by
      rw [hHp_split]; change f2 + S0 = _; rw [hS0]
      have hne : (p : ℝ) - 3 ≠ 0 := ne_of_gt hp_pos3
      field_simp [hne]; ring
    linarith
  -- Involution sums on Hp2
  have hsum_sig : ∀ h : ZMod p → ℝ, ∑ x ∈ Hp2 p, h (sigma p x) = ∑ x ∈ Hp2 p, h x := by
    intro h
    refine Finset.sum_nbij (sigma p) (fun x hx => sigma_mem_Hp2 p hx) ?_ ?_ (fun _ _ => rfl)
    · intro x₁ hx₁ x₂ hx₂ heq
      have := congrArg (sigma p) heq
      rwa [sigma_invol p hx₁, sigma_invol p hx₂] at this
    · intro y hy
      exact ⟨sigma p y, sigma_mem_Hp2 p hy, sigma_invol p hy⟩
  let u : ZMod p → ℝ := fun b => f b + f (sigma p b)
  let v : ZMod p → ℝ := fun b => u b - 2 * S0 / ((p : ℝ) - 3)
  have hcard_Hp2_r : ((Hp2 p).card : ℝ) = (p : ℝ) - 3 := by
    rw [card_Hp2 p hp7, Nat.cast_sub (by omega)]; norm_num
  have hsum_u : ∑ b ∈ Hp2 p, u b = 2 * S0 := by
    simp only [u, Finset.sum_add_distrib, hsum_sig f]
    change S0 + S0 = 2 * S0; ring
  have hsum_v : ∑ b ∈ Hp2 p, v b = 0 := by
    simp only [v, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard_Hp2_r, hsum_u]
    have hne : (p : ℝ) - 3 ≠ 0 := ne_of_gt hp_pos3
    field_simp [hne]; ring
  have hsum_u2 : ∑ b ∈ Hp2 p, u b ^ 2 = (∑ b ∈ Hp2 p, v b ^ 2) + 4 * S0 ^ 2 / ((p : ℝ) - 3) := by
    have hpt : ∀ b ∈ Hp2 p, u b ^ 2 =
        v b ^ 2 + (4 * S0 / ((p : ℝ) - 3)) * v b + (2 * S0 / ((p : ℝ) - 3)) ^ 2 := by
      intro b _; simp only [v]; ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, hsum_v, mul_zero, add_zero, Finset.sum_const, nsmul_eq_mul, hcard_Hp2_r]
    have hne : (p : ℝ) - 3 ≠ 0 := ne_of_gt hp_pos3
    field_simp [hne]; ring
  have hsum_f2_ge : (∑ b ∈ Hp2 p, u b ^ 2) ≤ 4 * ∑ x ∈ Hp2 p, f x ^ 2 := by
    have hpt : ∀ b ∈ Hp2 p, u b ^ 2 ≤ 2 * f b ^ 2 + 2 * f (sigma p b) ^ 2 := by
      intro b _; simp only [u]; nlinarith [sq_nonneg (f b - f (sigma p b))]
    calc
      ∑ b ∈ Hp2 p, u b ^ 2
        ≤ ∑ b ∈ Hp2 p, (2 * f b ^ 2 + 2 * f (sigma p b) ^ 2) := Finset.sum_le_sum hpt
      _ = 2 * (∑ b ∈ Hp2 p, f b ^ 2) + 2 * (∑ b ∈ Hp2 p, f (sigma p b) ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = 4 * ∑ x ∈ Hp2 p, f x ^ 2 := by rw [hsum_sig (fun x => f x ^ 2)]; ring
  have hNb_v : ∀ b ∈ Hp2 p, N b = ((p : ℝ) - 1) / ((p : ℝ) - 3) ^ 2 * f2 - v b := by
    intro b hb
    rw [hNb b hb]
    simp only [v, u]
    rw [hS0]
    have hne : (p : ℝ) - 3 ≠ 0 := ne_of_gt hp_pos3
    field_simp [hne]; ring
  have hsum_Nb2 : ∑ b ∈ Hp2 p, N b ^ 2 =
      ((p : ℝ) - 1) ^ 2 / ((p : ℝ) - 3) ^ 3 * f2 ^ 2 + ∑ b ∈ Hp2 p, v b ^ 2 := by
    have hpt : ∀ b ∈ Hp2 p, N b ^ 2 =
        (((p : ℝ) - 1) / ((p : ℝ) - 3) ^ 2 * f2) ^ 2 -
        (2 * (((p : ℝ) - 1) / ((p : ℝ) - 3) ^ 2 * f2)) * v b + v b ^ 2 := by
      intro b hb; rw [hNb_v b hb]; ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hsum_v, mul_zero, sub_zero, Finset.sum_const, nsmul_eq_mul, hcard_Hp2_r]
    have hne : (p : ℝ) - 3 ≠ 0 := ne_of_gt hp_pos3
    field_simp [hne]
  have hQn_eq : ∑ b ∈ Bp p, N b ^ 2 / degB b =
      (1 / (((p : ℝ) - 2) * ((p : ℝ) - 3) ^ 2) +
        ((p : ℝ) - 2) ^ 2 / ((p : ℝ) - 3) ^ 3 +
        ((p : ℝ) - 1) ^ 2 / (((p : ℝ) - 3) ^ 3 * ((p : ℝ) - 4))) * f2 ^ 2 +
      (1 / ((p : ℝ) - 4)) * ∑ b ∈ Hp2 p, v b ^ 2 := by
    rw [hBp_split]
    have hd1 : degB 1 = (p : ℝ) - 2 := by
      simp only [degB, hcard_col1]; rw [Nat.cast_sub (by omega)]; norm_num
    have hd2 : degB 2 = (p : ℝ) - 3 := by
      simp only [degB, hcard_col2]; rw [Nat.cast_sub (by omega)]; norm_num
    have hdb : ∀ b ∈ Hp2 p, N b ^ 2 / degB b = N b ^ 2 / ((p : ℝ) - 4) := by
      intro b hb
      simp only [degB, hcard_colb b hb]; rw [Nat.cast_sub (by omega)]; norm_num
    rw [hd1, hd2, hN1, hN2, Finset.sum_congr rfl hdb, ← Finset.sum_div, hsum_Nb2]
    have hne2 : (p : ℝ) - 2 ≠ 0 := ne_of_gt hp_pos2
    have hne3 : (p : ℝ) - 3 ≠ 0 := ne_of_gt hp_pos3
    have hne4 : (p : ℝ) - 4 ≠ 0 := ne_of_gt hp_pos4
    field_simp [hne2, hne3, hne4]; ring
  have hQd_ge : (((p : ℝ) - 2) * ((p : ℝ) ^ 2 - 5 * (p : ℝ) + 7) / ((p : ℝ) - 3) ^ 2) * f2 ^ 2 +
      (((p : ℝ) - 3) / 4) * ∑ b ∈ Hp2 p, v b ^ 2 ≤ ∑ z ∈ Rp p, f z.1 ^ 2 := by
    rw [hrow_sum (fun x => f x ^ 2)]
    have h1 : (∑ b ∈ Hp2 p, v b ^ 2) / 4 + S0 ^ 2 / ((p : ℝ) - 3) ≤ ∑ x ∈ Hp2 p, f x ^ 2 := by
      have h4 : 4 * (S0 ^ 2 / ((p : ℝ) - 3)) = 4 * S0 ^ 2 / ((p : ℝ) - 3) := by ring
      linarith [hsum_u2, hsum_f2_ge, h4]
    have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hp_pos3)
    have hne3 : (p : ℝ) - 3 ≠ 0 := ne_of_gt hp_pos3
    have halg : ((p : ℝ) - 2) * f2 ^ 2 + ((p : ℝ) - 3) * ((∑ b ∈ Hp2 p, v b ^ 2) / 4 + S0 ^ 2 / ((p : ℝ) - 3)) =
        (((p : ℝ) - 2) * ((p : ℝ) ^ 2 - 5 * (p : ℝ) + 7) / ((p : ℝ) - 3) ^ 2) * f2 ^ 2 +
        (((p : ℝ) - 3) / 4) * ∑ b ∈ Hp2 p, v b ^ 2 := by
      rw [hS0]; field_simp [hne3]; ring
    linarith
  have hcoeff_le :
      (1 / (((p : ℝ) - 2) * ((p : ℝ) - 3) ^ 2) +
        ((p : ℝ) - 2) ^ 2 / ((p : ℝ) - 3) ^ 3 +
        ((p : ℝ) - 1) ^ 2 / (((p : ℝ) - 3) ^ 3 * ((p : ℝ) - 4))) ≤
      (4 / (((p : ℝ) - 3) * ((p : ℝ) - 4))) *
        (((p : ℝ) - 2) * ((p : ℝ) ^ 2 - 5 * (p : ℝ) + 7) / ((p : ℝ) - 3) ^ 2) := by
    have hden : (0 : ℝ) < ((p : ℝ) - 2) * ((p : ℝ) - 3) ^ 3 * ((p : ℝ) - 4) := by positivity
    have hne2 : (p : ℝ) - 2 ≠ 0 := ne_of_gt hp_pos2
    have hne3 : (p : ℝ) - 3 ≠ 0 := ne_of_gt hp_pos3
    have hne4 : (p : ℝ) - 4 ≠ 0 := ne_of_gt hp_pos4
    rw [← sub_nonneg]
    have hnum_eq :
        (4 / (((p : ℝ) - 3) * ((p : ℝ) - 4))) *
          (((p : ℝ) - 2) * ((p : ℝ) ^ 2 - 5 * (p : ℝ) + 7) / ((p : ℝ) - 3) ^ 2) -
        (1 / (((p : ℝ) - 2) * ((p : ℝ) - 3) ^ 2) +
          ((p : ℝ) - 2) ^ 2 / ((p : ℝ) - 3) ^ 3 +
          ((p : ℝ) - 1) ^ 2 / (((p : ℝ) - 3) ^ 3 * ((p : ℝ) - 4))) =
        (1533 + 1287 * ((p : ℝ) - 7) + 406 * ((p : ℝ) - 7) ^ 2 +
          57 * ((p : ℝ) - 7) ^ 3 + 3 * ((p : ℝ) - 7) ^ 4) /
          (((p : ℝ) - 2) * ((p : ℝ) - 3) ^ 3 * ((p : ℝ) - 4)) := by
      field_simp [hne2, hne3, hne4]; ring
    rw [hnum_eq]
    have hp7r : (0 : ℝ) ≤ (p : ℝ) - 7 := by
      have : (7 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp7
      linarith
    positivity
  have hQn_le : ∑ b ∈ Bp p, N b ^ 2 / degB b ≤
      (4 / (((p : ℝ) - 3) * ((p : ℝ) - 4))) * ∑ z ∈ Rp p, f z.1 ^ 2 := by
    rw [hQn_eq]
    have hv_eq : (1 / ((p : ℝ) - 4)) * ∑ b ∈ Hp2 p, v b ^ 2 =
        (4 / (((p : ℝ) - 3) * ((p : ℝ) - 4))) * ((((p : ℝ) - 3) / 4) * ∑ b ∈ Hp2 p, v b ^ 2) := by
      have hne3 : (p : ℝ) - 3 ≠ 0 := ne_of_gt hp_pos3
      have hne4 : (p : ℝ) - 4 ≠ 0 := ne_of_gt hp_pos4
      field_simp [hne3, hne4]
    have h1 : (1 / (((p : ℝ) - 2) * ((p : ℝ) - 3) ^ 2) +
        ((p : ℝ) - 2) ^ 2 / ((p : ℝ) - 3) ^ 3 +
        ((p : ℝ) - 1) ^ 2 / (((p : ℝ) - 3) ^ 3 * ((p : ℝ) - 4))) * f2 ^ 2 ≤
        (4 / (((p : ℝ) - 3) * ((p : ℝ) - 4))) *
          ((((p : ℝ) - 2) * ((p : ℝ) ^ 2 - 5 * (p : ℝ) + 7) / ((p : ℝ) - 3) ^ 2) * f2 ^ 2) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hcoeff_le (sq_nonneg f2)
    have h2 : (4 / (((p : ℝ) - 3) * ((p : ℝ) - 4))) *
        ((((p : ℝ) - 2) * ((p : ℝ) ^ 2 - 5 * (p : ℝ) + 7) / ((p : ℝ) - 3) ^ 2) * f2 ^ 2 +
          (((p : ℝ) - 3) / 4) * ∑ b ∈ Hp2 p, v b ^ 2) ≤
        (4 / (((p : ℝ) - 3) * ((p : ℝ) - 4))) * ∑ z ∈ Rp p, f z.1 ^ 2 :=
      mul_le_mul_of_nonneg_left hQd_ge (by positivity)
    linarith
  unfold relE
  rw [div_pow, div_mul_div_comm, ← sq, ← mul_div_assoc,
    div_le_div_iff_of_pos_right (sq_pos_of_pos hRcard_pos)]
  rw [hcov_sum, hvarg_sum]
  have hvg_nn : 0 ≤ ∑ b ∈ Bp p, degB b * g b ^ 2 :=
    Finset.sum_nonneg fun b hb => mul_nonneg (le_of_lt (hdegB_pos b hb)) (sq_nonneg _)
  have hstep := mul_le_mul_of_nonneg_left hQn_le hvg_nn
  linarith

private lemma attain_Rp (hp7 : 7 ≤ p) :
    ∃ f g : ZMod p → ℝ, 0 < (relCP (Rp p) f g).2 ∧
      (relCP (Rp p) f g).1 = (4 / (((p : ℝ) - 3) * ((p : ℝ) - 4))) * (relCP (Rp p) f g).2 := by
  have hcard2 : (Hp2 p).card = p - 3 := card_Hp2 p hp7
  have hne1 : (Hp2 p).Nonempty := Finset.card_pos.mp (by omega)
  rcases hne1 with ⟨x₁, hx₁⟩
  let s₁ := sigma p x₁
  have hs₁ : s₁ ∈ Hp2 p := sigma_mem_Hp2 p hx₁
  have hxs₁ : s₁ ≠ x₁ := sigma_ne_self p hx₁
  have hne2 : (((Hp2 p).erase x₁).erase s₁).Nonempty := by
    refine Finset.card_pos.mp ?_
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxs₁, hs₁⟩),
      Finset.card_erase_of_mem hx₁, hcard2]
    omega
  rcases hne2 with ⟨x₂, hx₂_mem⟩
  have hx₂_ne_s₁ : x₂ ≠ s₁ := (Finset.mem_erase.mp hx₂_mem).1
  have hx₂_ne_x₁ : x₂ ≠ x₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx₂_mem).2).1
  have hx₂ : x₂ ∈ Hp2 p := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx₂_mem)
  let s₂ := sigma p x₂
  have hs₂ : s₂ ∈ Hp2 p := sigma_mem_Hp2 p hx₂
  have hxs₂ : s₂ ≠ x₂ := sigma_ne_self p hx₂
  have hs₂_ne_x₁ : s₂ ≠ x₁ := by
    intro h; apply hx₂_ne_s₁
    have := congrArg (sigma p) h; rwa [sigma_invol p hx₂] at this
  have hs₂_ne_s₁ : s₂ ≠ s₁ := by
    intro h; apply hx₂_ne_x₁
    have := congrArg (sigma p) h; rwa [sigma_invol p hx₂, sigma_invol p hx₁] at this
  let f : ZMod p → ℝ := fun x =>
    if x = x₁ ∨ x = s₁ then 1 else if x = x₂ ∨ x = s₂ then -1 else 0
  let g : ZMod p → ℝ := fun b =>
    if b = x₁ ∨ b = s₁ then -1 else if b = x₂ ∨ b = s₂ then 1 else 0
  have hRp_sum_row : ∀ F : ZMod p → ZMod p → ℝ,
      ∑ z ∈ Rp p, F z.1 z.2 =
      ∑ x ∈ Hp p, ∑ b ∈ (Bp p).filter (fun b => b ≠ x ∧ b * (x - 1) ≠ x), F x b := by
    intro F; unfold Rp; rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun x _ => (Finset.sum_filter _ _).symm
  have hRp_sum_col : ∀ F : ZMod p → ZMod p → ℝ,
      ∑ z ∈ Rp p, F z.1 z.2 =
      ∑ b ∈ Bp p, ∑ x ∈ (Hp p).filter (fun x => b ≠ x ∧ b * (x - 1) ≠ x), F x b := by
    intro F; unfold Rp; rw [Finset.sum_filter, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun b _ => (Finset.sum_filter _ _).symm
  have hcard_rowx : ∀ x ∈ Hp2 p,
      (((Bp p).filter (fun b => b ≠ x ∧ b * (x - 1) ≠ x)).card : ℝ) = (p : ℝ) - 3 := by
    intro x hx
    rw [row_filter_Hp2 p hx]
    have hxBp : x ∈ Bp p := by simp [Bp, ((mem_Hp2_iff p x).mp hx).1]
    have hsBp : sigma p x ∈ Bp p := by simp [Bp, ((mem_Hp2_iff p _).mp (sigma_mem_Hp2 p hx)).1]
    have hnat : (((Bp p).erase x).erase (sigma p x)).card = p - 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨sigma_ne_self p hx, hsBp⟩),
        Finset.card_erase_of_mem hxBp, card_Bp p]
      omega
    rw [hnat, Nat.cast_sub (by omega)]
    push_cast; ring
  have hcard_colb : ∀ b ∈ Hp2 p,
      (((Hp p).filter (fun x => b ≠ x ∧ b * (x - 1) ≠ x)).card : ℝ) = (p : ℝ) - 4 := by
    intro b hb
    rw [col_filter_Hp2 p hb]
    have hbHp : b ∈ Hp p := Finset.mem_of_mem_erase hb
    have hsHp : sigma p b ∈ Hp p := Finset.mem_of_mem_erase (sigma_mem_Hp2 p hb)
    have hnat : (((Hp p).erase b).erase (sigma p b)).card = p - 4 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨sigma_ne_self p hb, hsHp⟩),
        Finset.card_erase_of_mem hbHp, card_Hp p hp7]
      omega
    rw [hnat, Nat.cast_sub (by omega)]
    push_cast; ring
  have hfour_sum : ∀ (S : Finset (ZMod p)) (h : ZMod p → ℝ),
      x₁ ∈ S → s₁ ∈ S → x₂ ∈ S → s₂ ∈ S →
      (∀ z ∈ S, z ≠ x₁ → z ≠ s₁ → z ≠ x₂ → z ≠ s₂ → h z = 0) →
      ∑ z ∈ S, h z = h x₁ + h s₁ + h x₂ + h s₂ := by
    intro S h h1 h2 h3 h4 hz0
    have hsub : ({x₁, s₁, x₂, s₂} : Finset (ZMod p)) ⊆ S := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> assumption
    rw [← Finset.sum_subset hsub (fun z hz hnot => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      exact hz0 z hz hnot.1 hnot.2.1 hnot.2.2.1 hnot.2.2.2)]
    rw [Finset.sum_insert (by simp [hxs₁.symm, hx₂_ne_x₁.symm, hs₂_ne_x₁.symm]),
      Finset.sum_insert (by simp [hx₂_ne_s₁.symm, hs₂_ne_s₁.symm]),
      Finset.sum_insert (by simp [hxs₂.symm]), Finset.sum_singleton]
    ring
  have hx₁Hp : x₁ ∈ Hp p := Finset.mem_of_mem_erase hx₁
  have hs₁Hp : s₁ ∈ Hp p := Finset.mem_of_mem_erase hs₁
  have hx₂Hp : x₂ ∈ Hp p := Finset.mem_of_mem_erase hx₂
  have hs₂Hp : s₂ ∈ Hp p := Finset.mem_of_mem_erase hs₂
  have hx₁Bp : x₁ ∈ Bp p := by simp [Bp, ((mem_Hp2_iff p x₁).mp hx₁).1]
  have hs₁Bp : s₁ ∈ Bp p := by simp [Bp, ((mem_Hp2_iff p s₁).mp hs₁).1]
  have hx₂Bp : x₂ ∈ Bp p := by simp [Bp, ((mem_Hp2_iff p x₂).mp hx₂).1]
  have hs₂Bp : s₂ ∈ Bp p := by simp [Bp, ((mem_Hp2_iff p s₂).mp hs₂).1]
  have hf_vals : f x₁ = 1 ∧ f s₁ = 1 ∧ f x₂ = -1 ∧ f s₂ = -1 := by
    simp [f, hx₂_ne_x₁, hx₂_ne_s₁, hs₂_ne_x₁, hs₂_ne_s₁]
  have hg_vals : g x₁ = -1 ∧ g s₁ = -1 ∧ g x₂ = 1 ∧ g s₂ = 1 := by
    simp [g, hx₂_ne_x₁, hx₂_ne_s₁, hs₂_ne_x₁, hs₂_ne_s₁]
  have hsum_f : ∑ z ∈ Rp p, f z.1 = 0 := by
    rw [hRp_sum_row (fun x _ => f x)]
    simp only [Finset.sum_const, nsmul_eq_mul]
    rw [hfour_sum (Hp p) _ hx₁Hp hs₁Hp hx₂Hp hs₂Hp (fun z _ h1 h2 h3 h4 => by simp [f, h1, h2, h3, h4])]
    rw [hcard_rowx x₁ hx₁, hcard_rowx s₁ hs₁, hcard_rowx x₂ hx₂, hcard_rowx s₂ hs₂,
      hf_vals.1, hf_vals.2.1, hf_vals.2.2.1, hf_vals.2.2.2]
    ring
  have hsum_g : ∑ z ∈ Rp p, g z.2 = 0 := by
    rw [hRp_sum_col (fun _ b => g b)]
    simp only [Finset.sum_const, nsmul_eq_mul]
    rw [hfour_sum (Bp p) _ hx₁Bp hs₁Bp hx₂Bp hs₂Bp (fun z _ h1 h2 h3 h4 => by simp [g, h1, h2, h3, h4])]
    rw [hcard_colb x₁ hx₁, hcard_colb s₁ hs₁, hcard_colb x₂ hx₂, hcard_colb s₂ hs₂,
      hg_vals.1, hg_vals.2.1, hg_vals.2.2.1, hg_vals.2.2.2]
    ring
  have hsum_f2 : ∑ z ∈ Rp p, f z.1 ^ 2 = 4 * ((p : ℝ) - 3) := by
    rw [hRp_sum_row (fun x _ => f x ^ 2)]
    simp only [Finset.sum_const, nsmul_eq_mul]
    rw [hfour_sum (Hp p) _ hx₁Hp hs₁Hp hx₂Hp hs₂Hp (fun z _ h1 h2 h3 h4 => by simp [f, h1, h2, h3, h4])]
    rw [hcard_rowx x₁ hx₁, hcard_rowx s₁ hs₁, hcard_rowx x₂ hx₂, hcard_rowx s₂ hs₂,
      hf_vals.1, hf_vals.2.1, hf_vals.2.2.1, hf_vals.2.2.2]
    ring
  have hsum_g2 : ∑ z ∈ Rp p, g z.2 ^ 2 = 4 * ((p : ℝ) - 4) := by
    rw [hRp_sum_col (fun _ b => g b ^ 2)]
    simp only [Finset.sum_const, nsmul_eq_mul]
    rw [hfour_sum (Bp p) _ hx₁Bp hs₁Bp hx₂Bp hs₂Bp (fun z _ h1 h2 h3 h4 => by simp [g, h1, h2, h3, h4])]
    rw [hcard_colb x₁ hx₁, hcard_colb s₁ hs₁, hcard_colb x₂ hx₂, hcard_colb s₂ hs₂,
      hg_vals.1, hg_vals.2.1, hg_vals.2.2.1, hg_vals.2.2.2]
    ring
  have hsum_fHp : ∑ x ∈ Hp p, f x = 0 := by
    rw [hfour_sum (Hp p) f hx₁Hp hs₁Hp hx₂Hp hs₂Hp (fun z _ h1 h2 h3 h4 => by simp [f, h1, h2, h3, h4]),
      hf_vals.1, hf_vals.2.1, hf_vals.2.2.1, hf_vals.2.2.2]
    ring
  have hN_val : ∀ b ∈ Hp2 p, ∑ x ∈ (Hp p).filter (fun x => b ≠ x ∧ b * (x - 1) ≠ x), f x =
      -(f b + f (sigma p b)) := by
    intro b hb
    rw [col_filter_Hp2 p hb]
    have hbHp : b ∈ Hp p := Finset.mem_of_mem_erase hb
    have hsHp : sigma p b ∈ Hp p := Finset.mem_of_mem_erase (sigma_mem_Hp2 p hb)
    have h1 := Finset.add_sum_erase ((Hp p).erase b) f (Finset.mem_erase.mpr ⟨sigma_ne_self p hb, hsHp⟩)
    have h2 := Finset.add_sum_erase (Hp p) f hbHp
    linarith
  have hsum_fg : ∑ z ∈ Rp p, f z.1 * g z.2 = 8 := by
    rw [hRp_sum_col (fun x b => f x * g b)]
    have hpull : ∀ b ∈ Bp p,
        ∑ x ∈ (Hp p).filter (fun x => b ≠ x ∧ b * (x - 1) ≠ x), f x * g b =
        g b * ∑ x ∈ (Hp p).filter (fun x => b ≠ x ∧ b * (x - 1) ≠ x), f x := by
      intro b _; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => mul_comm _ _
    rw [Finset.sum_congr rfl hpull]
    rw [hfour_sum (Bp p) _ hx₁Bp hs₁Bp hx₂Bp hs₂Bp (fun z _ h1 h2 h3 h4 => by simp [g, h1, h2, h3, h4])]
    rw [hN_val x₁ hx₁, hN_val s₁ hs₁, hN_val x₂ hx₂, hN_val s₂ hs₂,
      sigma_invol p hx₁, sigma_invol p hx₂]
    change g x₁ * -(f x₁ + f s₁) + g s₁ * -(f s₁ + f x₁) +
      g x₂ * -(f x₂ + f s₂) + g s₂ * -(f s₂ + f x₂) = 8
    rw [hf_vals.1, hf_vals.2.1, hf_vals.2.2.1, hf_vals.2.2.2,
      hg_vals.1, hg_vals.2.1, hg_vals.2.2.1, hg_vals.2.2.2]
    ring
  have hRp_ne : (Rp p).Nonempty := by
    refine ⟨(2, 1), ?_⟩
    have h2Hp : (2 : ZMod p) ∈ Hp p := by
      simp only [Hp, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨two_ne_zero_zmod p hp7, two_ne_one_zmod p hp7⟩
    have h1Bp : (1 : ZMod p) ∈ Bp p := by simp [Bp]
    simp only [Rp, Finset.mem_filter, Finset.mem_product, h2Hp, h1Bp, true_and]
    refine ⟨(two_ne_one_zmod p hp7).symm, ?_⟩
    have : (1 : ZMod p) * (2 - 1) = 1 := by ring
    rw [this]; exact (two_ne_one_zmod p hp7).symm
  have hcard_pos : (0 : ℝ) < (Rp p).card := Nat.cast_pos.mpr hRp_ne.card_pos
  have hp_pos3 : (0 : ℝ) < (p : ℝ) - 3 := by
    have : (7 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp7
    linarith
  have hp_pos4 : (0 : ℝ) < (p : ℝ) - 4 := by
    have : (7 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp7
    linarith
  refine ⟨f, g, ?_, ?_⟩
  · unfold relCP relV relE
    dsimp only
    rw [hsum_f, hsum_g, zero_div]
    simp only [sub_zero]
    rw [hsum_f2, hsum_g2]
    positivity
  · unfold relCP relV relE
    dsimp only
    rw [hsum_f, hsum_g, zero_div, mul_zero, sub_zero]
    simp only [sub_zero]
    have hfg : ∑ z ∈ Rp p, ((fun a (_ : ZMod p) => f a) * (fun (_ : ZMod p) b => g b)) z.1 z.2 = 8 := hsum_fg
    rw [hfg, hsum_f2, hsum_g2]
    have hne_c : ((Rp p).card : ℝ) ≠ 0 := ne_of_gt hcard_pos
    have hne3 : (p : ℝ) - 3 ≠ 0 := ne_of_gt hp_pos3
    have hne4 : (p : ℝ) - 4 ≠ 0 := ne_of_gt hp_pos4
    field_simp [hne_c, hne3, hne4]
    ring

private lemma Rmod_prime_bij_Rp (hp7 : 7 ≤ p) :
    let φ : ℕ → ZMod p := fun h => (-2 : ZMod p) * (h : ZMod p)⁻¹
    let ψ : ℕ → ZMod p := fun b => (b : ZMod p)
    ((Rmod p).image (fun z => (φ z.1, ψ z.2)) = Rp p) ∧
    (∀ z₁ ∈ Rmod p, ∀ z₂ ∈ Rmod p, φ z₁.1 = φ z₂.1 → z₁.1 = z₂.1) ∧
    (∀ z₁ ∈ Rmod p, ∀ z₂ ∈ Rmod p, ψ z₁.2 = ψ z₂.2 → z₁.2 = z₂.2) := by
  intro φ ψ
  have hcast_sub : ∀ h b : ℕ, (((b * (h + 2) + p - 2 : ℕ) : ZMod p)) = (b : ZMod p) * ((h : ZMod p) + 2) - 2 := by
    intro h b
    have hge : 2 ≤ b * (h + 2) + p := by omega
    have hadd : b * (h + 2) + p - 2 + 2 = b * (h + 2) + p := Nat.sub_add_cancel hge
    have hmod : (((b * (h + 2) + p - 2 : ℕ) : ZMod p)) + 2 = (b : ZMod p) * ((h : ZMod p) + 2) := by
      have := congrArg (fun n : ℕ => (n : ZMod p)) hadd
      push_cast at this
      simpa [ZMod.natCast_self] using this
    linear_combination hmod
  have hcop_iff : ∀ n : ℕ, Nat.Coprime n p ↔ (n : ZMod p) ≠ 0 := by
    intro n
    rw [Nat.coprime_comm, hp.out.coprime_iff_not_dvd, ne_eq, ZMod.natCast_eq_zero_iff]
  have hmem_Rmod : ∀ h b : ℕ, (h, b) ∈ Rmod p ↔
      h < p ∧ b < p ∧ (b : ZMod p) ≠ 0 ∧ (h : ZMod p) ≠ 0 ∧
      ((h : ZMod p) + 2) ≠ 0 ∧ ((b : ZMod p) * (h : ZMod p) + 2) ≠ 0 ∧
      ((b : ZMod p) * ((h : ZMod p) + 2) - 2) ≠ 0 := by
    intro h b
    simp only [Rmod, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      Nat.coprime_mul_iff_left]
    rw [hcop_iff b, hcop_iff h, hcop_iff (h + 2), hcop_iff (b * h + 2), hcop_iff (b * (h + 2) + p - 2),
      hcast_sub h b]
    push_cast
    tauto
  refine ⟨?_, ?_, ?_⟩
  · ext ⟨x, b⟩
    simp only [Finset.mem_image, Prod.exists, Prod.mk.injEq]
    constructor
    · rintro ⟨h0, b0, hmem, rfl, rfl⟩
      rcases (hmem_Rmod h0 b0).mp hmem with ⟨_, _, hb0, hh0, hh2, hbh, hbh2⟩
      simp only [Rp, Hp, Bp, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
      refine ⟨⟨⟨mul_ne_zero (neg_two_ne_zero_zmod p hp7) (inv_ne_zero hh0), ?_⟩, hb0⟩, ?_, ?_⟩
      · intro heq
        simp only [φ] at heq
        apply hh2
        have : (-2 : ZMod p) = (h0 : ZMod p) := by
          calc (-2 : ZMod p) = (-2 : ZMod p) * (h0 : ZMod p)⁻¹ * (h0 : ZMod p) := by
                rw [mul_assoc, inv_mul_cancel₀ hh0, mul_one]
            _ = 1 * (h0 : ZMod p) := by rw [heq]
            _ = (h0 : ZMod p) := one_mul _
        linear_combination -this
      · intro heq
        simp only [φ, ψ] at heq
        apply hbh
        have : (b0 : ZMod p) * (h0 : ZMod p) = -2 := by
          rw [heq, mul_assoc, inv_mul_cancel₀ hh0, mul_one]
        linear_combination this
      · intro heq
        simp only [φ, ψ] at heq
        apply hbh2
        have hmul := congrArg (fun t : ZMod p => t * (h0 : ZMod p)) heq
        have h1 : (b0 : ZMod p) * ((-2 : ZMod p) * (h0 : ZMod p)⁻¹ - 1) * (h0 : ZMod p) =
            -(b0 : ZMod p) * ((h0 : ZMod p) + 2) := by
          rw [mul_assoc, sub_mul, mul_assoc, inv_mul_cancel₀ hh0, mul_one, one_mul]; ring
        have h2 : (-2 : ZMod p) * (h0 : ZMod p)⁻¹ * (h0 : ZMod p) = -2 := by
          rw [mul_assoc, inv_mul_cancel₀ hh0, mul_one]
        rw [h1, h2] at hmul
        linear_combination -hmul
    · intro hmem
      simp only [Rp, Hp, Bp, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hmem
      rcases hmem with ⟨⟨⟨hx0, hx1⟩, hb0⟩, hbx, hbxs⟩
      let hz : ZMod p := (-2 : ZMod p) * x⁻¹
      let h0 : ℕ := hz.val
      let b0 : ℕ := b.val
      have hh0_cast : (h0 : ZMod p) = hz := ZMod.natCast_zmod_val hz
      have hb0_cast : (b0 : ZMod p) = b := ZMod.natCast_zmod_val b
      have hhz0 : hz ≠ 0 := mul_ne_zero (neg_two_ne_zero_zmod p hp7) (inv_ne_zero hx0)
      refine ⟨h0, b0, (hmem_Rmod h0 b0).mpr ?_, ?_, hb0_cast⟩
      · refine ⟨ZMod.val_lt hz, ZMod.val_lt b, by rwa [hb0_cast], by rwa [hh0_cast], ?_, ?_, ?_⟩
        · rw [hh0_cast]; intro heq; apply hx1
          have hmul := congrArg (fun t : ZMod p => t * x) heq
          dsimp only [hz] at hmul
          rw [add_mul, mul_assoc, inv_mul_cancel₀ hx0, mul_one, zero_mul] at hmul
          have : (2 : ZMod p) * (x - 1) = 0 := by linear_combination hmul
          rcases mul_eq_zero.mp this with h2 | hx1'
          · exact False.elim (two_ne_zero_zmod p hp7 h2)
          · exact sub_eq_zero.mp hx1'
        · rw [hh0_cast, hb0_cast]; intro heq; apply hbx
          have hmul := congrArg (fun t : ZMod p => t * x) heq
          dsimp only [hz] at hmul
          have h1 : (b * ((-2 : ZMod p) * x⁻¹) + 2) * x = 2 * (x - b) := by
            rw [add_mul, mul_assoc, mul_assoc, inv_mul_cancel₀ hx0, mul_one]; ring
          rw [h1, zero_mul] at hmul
          rcases mul_eq_zero.mp hmul with h2 | hxb
          · exact False.elim (two_ne_zero_zmod p hp7 h2)
          · exact (sub_eq_zero.mp hxb).symm
        · rw [hh0_cast, hb0_cast]; intro heq; apply hbxs
          have hmul := congrArg (fun t : ZMod p => t * x) heq
          dsimp only [hz] at hmul
          have h1 : (b * ((-2 : ZMod p) * x⁻¹ + 2) - 2) * x = 2 * (b * (x - 1) - x) := by
            rw [sub_mul, mul_assoc, add_mul, mul_assoc, inv_mul_cancel₀ hx0, mul_one]; ring
          rw [h1, zero_mul] at hmul
          rcases mul_eq_zero.mp hmul with h2 | heq'
          · exact False.elim (two_ne_zero_zmod p hp7 h2)
          · exact sub_eq_zero.mp heq'
      · simp only [φ, hh0_cast, hz]
        have h2ne : (-2 : ZMod p) ≠ 0 := neg_two_ne_zero_zmod p hp7
        rw [mul_inv, inv_inv, ← mul_assoc, mul_inv_cancel₀ h2ne, one_mul]
  · intro z₁ hz₁ z₂ hz₂ heq
    rcases (hmem_Rmod z₁.1 z₁.2).mp hz₁ with ⟨h1lt, _, _, _, _, _, _⟩
    rcases (hmem_Rmod z₂.1 z₂.2).mp hz₂ with ⟨h2lt, _, _, _, _, _, _⟩
    have hinv : (z₁.1 : ZMod p)⁻¹ = (z₂.1 : ZMod p)⁻¹ :=
      mul_left_cancel₀ (neg_two_ne_zero_zmod p hp7) heq
    have hcast : (z₁.1 : ZMod p) = (z₂.1 : ZMod p) := by
      simpa using congrArg Inv.inv hinv
    have hv := congrArg ZMod.val hcast
    rwa [ZMod.val_natCast_of_lt h1lt, ZMod.val_natCast_of_lt h2lt] at hv
  · intro z₁ hz₁ z₂ hz₂ heq
    rcases (hmem_Rmod z₁.1 z₁.2).mp hz₁ with ⟨_, h1lt, _, _, _, _, _⟩
    rcases (hmem_Rmod z₂.1 z₂.2).mp hz₂ with ⟨_, h2lt, _, _, _, _, _⟩
    have hv := congrArg ZMod.val heq
    rwa [ZMod.val_natCast_of_lt h1lt, ZMod.val_natCast_of_lt h2lt] at hv

private lemma hasCorrBound_Rmod_prime_ge_seven (hp7 : 7 ≤ p) :
    HasCorrBound (Rmod p) (4 / (((p : ℝ) - 3) * ((p : ℝ) - 4))) := by
  have hbij := Rmod_prime_bij_Rp p hp7
  dsimp only at hbij
  rcases hbij with ⟨himg, hinjA, hinjB⟩
  exact (corr_transfer_of_bij (fun h : ℕ => (-2 : ZMod p) * (h : ZMod p)⁻¹) (fun b : ℕ => (b : ZMod p))
    himg hinjA hinjB).1 _ (hasCorrBound_Rp p hp7)

private lemma attain_Rmod_prime_ge_seven (hp7 : 7 ≤ p) :
    ∃ f g : ℕ → ℝ, 0 < (relCP (Rmod p) f g).2 ∧
      (relCP (Rmod p) f g).1 = (4 / (((p : ℝ) - 3) * ((p : ℝ) - 4))) * (relCP (Rmod p) f g).2 := by
  have hbij := Rmod_prime_bij_Rp p hp7
  dsimp only at hbij
  rcases hbij with ⟨himg, hinjA, hinjB⟩
  exact (corr_transfer_of_bij (fun h : ℕ => (-2 : ZMod p) * (h : ZMod p)⁻¹) (fun b : ℕ => (b : ZMod p))
    himg hinjA hinjB).2 _ (attain_Rp p hp7)

end PrimeGeSeven

-- Congruence, CRT, prime power lifting, Cmod, and strong induction

private lemma modEq_coprime_iff {d a b : ℕ} (hmod : a ≡ b [MOD d]) :
    Nat.Coprime a d ↔ Nat.Coprime b d := by
  rw [Nat.coprime_iff_gcd_eq_one, Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm a d, Nat.gcd_comm b d,
    Nat.gcd_rec d a, Nat.gcd_rec d b, hmod]

private lemma coprime_sub_two_congr {d a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hmod : a ≡ b [MOD d]) : Nat.Coprime (a - 2) d ↔ Nat.Coprime (b - 2) d := by
  have hsub : a - 2 ≡ b - 2 [MOD d] := by
    refine Nat.ModEq.add_right_cancel' 2 ?_
    rwa [Nat.sub_add_cancel ha, Nat.sub_add_cancel hb]
  exact modEq_coprime_iff hsub

private lemma coprime_expr_mod_dvd {d m h b : ℕ} (hd : 2 ≤ d) (hm : 2 ≤ m) (hdvd : d ∣ m) :
    Nat.Coprime (b * h * (h + 2) * (b * h + 2) * (b * (h + 2) + m - 2)) d ↔
    Nat.Coprime ((b % d) * (h % d) * ((h % d) + 2) * ((b % d) * (h % d) + 2) *
      ((b % d) * ((h % d) + 2) + d - 2)) d := by
  have hbh : b % d ≡ b [MOD d] := Nat.mod_modEq b d
  have hhh : h % d ≡ h [MOD d] := Nat.mod_modEq h d
  have h1 : (b % d) * (h % d) * ((h % d) + 2) * ((b % d) * (h % d) + 2) ≡
      b * h * (h + 2) * (b * h + 2) [MOD d] :=
    (((hbh.mul hhh).mul (hhh.add_right 2)).mul ((hbh.mul hhh).add_right 2))
  have h2 : (b % d) * ((h % d) + 2) + d ≡ b * (h + 2) + m [MOD d] := by
    have hbase : (b % d) * ((h % d) + 2) ≡ b * (h + 2) [MOD d] := hbh.mul (hhh.add_right 2)
    have hmd : d ≡ m [MOD d] := by
      rw [Nat.ModEq, Nat.mod_self, Nat.mod_eq_zero_of_dvd hdvd]
    exact hbase.add hmd
  rw [Nat.coprime_mul_iff_left, (modEq_coprime_iff h1).symm,
    (coprime_sub_two_congr (by omega) (by omega) h2).symm, ← Nat.coprime_mul_iff_left]

private lemma Rmod_prime_pow_bij {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    let q := p ^ (k - 1)
    let R2 := ((Rmod p) ×ˢ ((Finset.range q) ×ˢ (Finset.range q))).image
      fun z => ((z.1.1, z.2.1), (z.1.2, z.2.2))
    let φ : ℕ → ℕ × ℕ := fun x => (x % p, x / p)
    ((Rmod (p ^ k)).image (fun z => (φ z.1, φ z.2)) = R2) ∧
    (∀ z₁ ∈ Rmod (p ^ k), ∀ z₂ ∈ Rmod (p ^ k), φ z₁.1 = φ z₂.1 → z₁.1 = z₂.1) ∧
    (∀ z₁ ∈ Rmod (p ^ k), ∀ z₂ ∈ Rmod (p ^ k), φ z₁.2 = φ z₂.2 → z₁.2 = z₂.2) := by
  intro q R2 φ
  have hpk : p ^ k = p * q := by
    have : k = (k - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  have hp_pos : 0 < p := hp.pos
  have hpdvd : p ∣ p ^ k := dvd_pow_self p (by omega)
  have hcop_pk : ∀ n : ℕ, Nat.Coprime n (p ^ k) ↔ Nat.Coprime n p := fun n =>
    (Nat.coprime_pow_right_iff (by omega) n p)
  refine ⟨?_, ?_, ?_⟩
  · ext ⟨⟨h0, h1⟩, ⟨b0, b1⟩⟩
    simp only [R2, Finset.mem_image, Finset.mem_product, Prod.exists, Prod.mk.injEq]
    constructor
    · rintro ⟨h, b, hmem, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      simp only [Rmod, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hmem
      rcases hmem with ⟨⟨hh, hb⟩, hcop⟩
      rw [hcop_pk, coprime_expr_mod_dvd hp.two_le (by have := Nat.le_self_pow (by omega : k ≠ 0) p; have := hp.two_le; omega) hpdvd] at hcop
      refine ⟨h % p, b % p, h / p, b / p, ⟨?_, ⟨?_, ?_⟩⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      · simp only [Rmod, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨Nat.mod_lt _ hp_pos, Nat.mod_lt _ hp_pos⟩, hcop⟩
      · exact Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by rwa [← hpk]))
      · exact Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by rwa [← hpk]))
    · rintro ⟨h0', b0', h1', b1', ⟨hmem, hh1, hb1⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      simp only [Rmod, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hmem
      rcases hmem with ⟨⟨hh0, hb0⟩, hcop⟩
      rw [Finset.mem_range] at hh1 hb1
      let h := h0' + p * h1'
      let b := b0' + p * b1'
      have hh_mod : h % p = h0' := by
        simp only [h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hh0]
      have hb_mod : b % p = b0' := by
        simp only [b, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb0]
      have hh_div : h / p = h1' := by
        simp only [h, Nat.add_mul_div_left _ _ hp_pos, Nat.div_eq_of_lt hh0, zero_add]
      have hb_div : b / p = b1' := by
        simp only [b, Nat.add_mul_div_left _ _ hp_pos, Nat.div_eq_of_lt hb0, zero_add]
      have hh_lt : h < p ^ k := by
        rw [hpk]
        calc h0' + p * h1' < p + p * h1' := Nat.add_lt_add_right hh0 _
          _ = p * (h1' + 1) := by ring
          _ ≤ p * q := Nat.mul_le_mul_left p hh1
      have hb_lt : b < p ^ k := by
        rw [hpk]
        calc b0' + p * b1' < p + p * b1' := Nat.add_lt_add_right hb0 _
          _ = p * (b1' + 1) := by ring
          _ ≤ p * q := Nat.mul_le_mul_left p hb1
      refine ⟨h, b, ?_, Prod.ext hh_mod hh_div, Prod.ext hb_mod hb_div⟩
      simp only [Rmod, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      refine ⟨⟨hh_lt, hb_lt⟩, ?_⟩
      rw [hcop_pk, coprime_expr_mod_dvd hp.two_le (by have := Nat.le_self_pow (by omega : k ≠ 0) p; have := hp.two_le; omega) hpdvd, hh_mod, hb_mod]
      exact hcop
  · intro z₁ _ z₂ _ heq
    simp only [φ, Prod.mk.injEq] at heq
    rw [← Nat.mod_add_div z₁.1 p, ← Nat.mod_add_div z₂.1 p, heq.1, heq.2]
  · intro z₁ _ z₂ _ heq
    simp only [φ, Prod.mk.injEq] at heq
    rw [← Nat.mod_add_div z₁.2 p, ← Nat.mod_add_div z₂.2 p, heq.1, heq.2]

private lemma Rmod_mul_coprime_bij {m₁ m₂ : ℕ} (hm₁ : 2 ≤ m₁) (hm₂ : 2 ≤ m₂)
    (hcop : Nat.Coprime m₁ m₂) :
    let R2 := ((Rmod m₁) ×ˢ (Rmod m₂)).image fun z => ((z.1.1, z.2.1), (z.1.2, z.2.2))
    let φ : ℕ → ℕ × ℕ := fun x => (x % m₁, x % m₂)
    ((Rmod (m₁ * m₂)).image (fun z => (φ z.1, φ z.2)) = R2) ∧
    (∀ z₁ ∈ Rmod (m₁ * m₂), ∀ z₂ ∈ Rmod (m₁ * m₂), φ z₁.1 = φ z₂.1 → z₁.1 = z₂.1) ∧
    (∀ z₁ ∈ Rmod (m₁ * m₂), ∀ z₂ ∈ Rmod (m₁ * m₂), φ z₁.2 = φ z₂.2 → z₁.2 = z₂.2) := by
  intro R2 φ
  have hmul_pos : 0 < m₁ * m₂ := by positivity
  refine ⟨?_, ?_, ?_⟩
  · ext ⟨⟨h1, h2⟩, ⟨b1, b2⟩⟩
    simp only [R2, Finset.mem_image, Finset.mem_product, Prod.exists, Prod.mk.injEq]
    constructor
    · rintro ⟨h, b, hmem, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      simp only [Rmod, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Nat.coprime_mul_iff_right] at hmem
      rcases hmem with ⟨_, hc1, hc2⟩
      rw [coprime_expr_mod_dvd hm₁ (by nlinarith) (dvd_mul_right m₁ m₂)] at hc1
      rw [coprime_expr_mod_dvd hm₂ (by nlinarith) (dvd_mul_left m₂ m₁)] at hc2
      refine ⟨h % m₁, b % m₁, h % m₂, b % m₂, ⟨?_, ?_⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      · simp only [Rmod, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega)⟩, hc1⟩
      · simp only [Rmod, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega)⟩, hc2⟩
    · rintro ⟨h1', b1', h2', b2', ⟨hm1, hm2⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      simp only [Rmod, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hm1 hm2
      rcases hm1 with ⟨⟨hh1, hb1⟩, hc1⟩
      rcases hm2 with ⟨⟨hh2, hb2⟩, hc2⟩
      let ch := Nat.chineseRemainder hcop h1' h2'
      let cb := Nat.chineseRemainder hcop b1' b2'
      let h := ch.val % (m₁ * m₂)
      let b := cb.val % (m₁ * m₂)
      have hh_m1 : h % m₁ = h1' := by
        calc h % m₁ = ch.val % m₁ := Nat.mod_mod_of_dvd ch.val (dvd_mul_right m₁ m₂)
          _ = h1' % m₁ := ch.property.1
          _ = h1' := Nat.mod_eq_of_lt hh1
      have hh_m2 : h % m₂ = h2' := by
        calc h % m₂ = ch.val % m₂ := Nat.mod_mod_of_dvd ch.val (dvd_mul_left m₂ m₁)
          _ = h2' % m₂ := ch.property.2
          _ = h2' := Nat.mod_eq_of_lt hh2
      have hb_m1 : b % m₁ = b1' := by
        calc b % m₁ = cb.val % m₁ := Nat.mod_mod_of_dvd cb.val (dvd_mul_right m₁ m₂)
          _ = b1' % m₁ := cb.property.1
          _ = b1' := Nat.mod_eq_of_lt hb1
      have hb_m2 : b % m₂ = b2' := by
        calc b % m₂ = cb.val % m₂ := Nat.mod_mod_of_dvd cb.val (dvd_mul_left m₂ m₁)
          _ = b2' % m₂ := cb.property.2
          _ = b2' := Nat.mod_eq_of_lt hb2
      refine ⟨h, b, ?_, Prod.ext hh_m1 hh_m2, Prod.ext hb_m1 hb_m2⟩
      simp only [Rmod, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Nat.coprime_mul_iff_right]
      refine ⟨⟨Nat.mod_lt _ hmul_pos, Nat.mod_lt _ hmul_pos⟩, ?_, ?_⟩
      · rw [coprime_expr_mod_dvd hm₁ (by nlinarith) (dvd_mul_right m₁ m₂), hh_m1, hb_m1]; exact hc1
      · rw [coprime_expr_mod_dvd hm₂ (by nlinarith) (dvd_mul_left m₂ m₁), hh_m2, hb_m2]; exact hc2
  · intro z₁ hz₁ z₂ hz₂ heq
    simp only [Rmod, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hz₁ hz₂
    simp only [φ, Prod.mk.injEq] at heq
    have hm : z₁.1 ≡ z₂.1 [MOD m₁ * m₂] :=
      (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨heq.1, heq.2⟩
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hz₁.1.1, Nat.mod_eq_of_lt hz₂.1.1] at hm
  · intro z₁ hz₁ z₂ hz₂ heq
    simp only [Rmod, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hz₁ hz₂
    simp only [φ, Prod.mk.injEq] at heq
    have hm : z₁.2 ≡ z₂.2 [MOD m₁ * m₂] :=
      (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨heq.1, heq.2⟩
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hz₁.1.2, Nat.mod_eq_of_lt hz₂.1.2] at hm

private noncomputable def Cmod (m : ℕ) : ℝ :=
  let P := m.primeFactors.filter fun p => 7 ≤ p
  if 5 ∣ m then (11 / 18 : ℝ)
  else if w : P.Nonempty then
    let p := (P.min' w : ℝ)
    4 / ((p - 3) * (p - 4))
  else 0

private lemma Cmod_prime_ge7_le {p : ℕ} (hp : 7 ≤ p) :
    4 / (((p : ℝ) - 3) * ((p : ℝ) - 4)) < 11 / 18 := by
  have hp7 : (7 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hden : (12 : ℝ) ≤ ((p : ℝ) - 3) * ((p : ℝ) - 4) := by nlinarith
  have hdiv : 4 / (((p : ℝ) - 3) * ((p : ℝ) - 4)) ≤ 4 / 12 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden
  linarith

private lemma Cmod_antitone {p q : ℕ} (hp : 7 ≤ p) (hpq : p ≤ q) :
    4 / (((q : ℝ) - 3) * ((q : ℝ) - 4)) ≤ 4 / (((p : ℝ) - 3) * ((p : ℝ) - 4)) := by
  have hp7 : (7 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hpqr : (p : ℝ) ≤ (q : ℝ) := by exact_mod_cast hpq
  have h1 : (0 : ℝ) < ((p : ℝ) - 3) * ((p : ℝ) - 4) := by nlinarith
  have h2 : ((p : ℝ) - 3) * ((p : ℝ) - 4) ≤ ((q : ℝ) - 3) * ((q : ℝ) - 4) := by nlinarith
  exact div_le_div_of_nonneg_left (by norm_num) h1 h2

private lemma Cmod_le_eleven_eighteenths (m : ℕ) : Cmod m ≤ 11 / 18 := by
  unfold Cmod
  dsimp only
  split_ifs with h5 w
  · exact le_rfl
  · have hmem := Finset.min'_mem (m.primeFactors.filter fun p => 7 ≤ p) w
    have hp7 : 7 ≤ (m.primeFactors.filter fun p => 7 ≤ p).min' w := (Finset.mem_filter.mp hmem).2
    exact le_of_lt (Cmod_prime_ge7_le hp7)
  · norm_num

private lemma Cmod_lt_of_not_five_dvd {m : ℕ} (h5 : ¬ 5 ∣ m) : Cmod m < 11 / 18 := by
  unfold Cmod
  dsimp only
  simp only [h5, ite_false]
  split_ifs with w
  · have hmem := Finset.min'_mem (m.primeFactors.filter fun p => 7 ≤ p) w
    have hp7 : 7 ≤ (m.primeFactors.filter fun p => 7 ≤ p).min' w := (Finset.mem_filter.mp hmem).2
    exact Cmod_prime_ge7_le hp7
  · norm_num

private lemma Cmod_nonneg (m : ℕ) : 0 ≤ Cmod m := by
  unfold Cmod
  dsimp only
  split_ifs with h5 w
  · norm_num
  · have hmem := Finset.min'_mem (m.primeFactors.filter fun p => 7 ≤ p) w
    have hp7 : (7 : ℝ) ≤ ((m.primeFactors.filter fun p => 7 ≤ p).min' w : ℝ) := by
      exact_mod_cast (Finset.mem_filter.mp hmem).2
    have hden : (0 : ℝ) < (((m.primeFactors.filter fun p => 7 ≤ p).min' w : ℝ) - 3) *
        (((m.primeFactors.filter fun p => 7 ≤ p).min' w : ℝ) - 4) := by nlinarith
    exact div_nonneg (by norm_num) (le_of_lt hden)
  · exact le_rfl

private lemma Cmod_prime_pow {p k : ℕ} (_hp : p.Prime) (hk : 1 ≤ k) :
    Cmod (p ^ k) = Cmod p := by
  unfold Cmod
  have hpf : (p ^ k).primeFactors = p.primeFactors := by
    rw [Nat.primeFactors_pow p (by omega)]
  have h5 : (5 ∣ p ^ k) ↔ (5 ∣ p) :=
    ⟨fun h => (by decide : Nat.Prime 5).dvd_of_dvd_pow h, fun h => dvd_pow h (by omega)⟩
  simp only [hpf, h5]

private lemma Cmod_prime_val {p : ℕ} (hp : p.Prime) :
    Cmod p = if p = 5 then (11 / 18 : ℝ)
      else if 7 ≤ p then 4 / (((p : ℝ) - 3) * ((p : ℝ) - 4))
      else 0 := by
  unfold Cmod
  have hpf : p.primeFactors = {p} := hp.primeFactors
  have h5 : (5 ∣ p) ↔ p = 5 := by
    constructor
    · intro h; exact ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp h).symm
    · rintro rfl; exact dvd_refl 5
  simp only [hpf, h5]
  by_cases hp5 : p = 5
  · simp [hp5]
  · simp only [hp5, ite_false]
    by_cases hp7 : 7 ≤ p
    · have hfilt : ({p} : Finset ℕ).filter (fun q => 7 ≤ q) = {p} := by
        ext q; simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · exact fun h => h.1
        · rintro rfl; exact ⟨rfl, hp7⟩
      have hne : (({p} : Finset ℕ).filter (fun q => 7 ≤ q)).Nonempty := by
        rw [hfilt]; exact Finset.singleton_nonempty p
      simp only [hp7, ite_true, hne, dite_true]
      have hmin : (({p} : Finset ℕ).filter (fun q => 7 ≤ q)).min' hne = p := by
        have hmem := Finset.min'_mem (({p} : Finset ℕ).filter (fun q => 7 ≤ q)) hne
        simp only [Finset.mem_filter, Finset.mem_singleton] at hmem
        exact hmem.1
      rw [hmin]
    · have hfilt : ({p} : Finset ℕ).filter (fun q => 7 ≤ q) = ∅ := by
        ext q; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
        rintro ⟨rfl, hq⟩; exact hp7 hq
      have hne : ¬ (({p} : Finset ℕ).filter (fun q => 7 ≤ q)).Nonempty := by
        rw [hfilt]; exact Finset.not_nonempty_empty
      simp only [hp7, ite_false, hne, dite_false]

private lemma Cmod_mul_coprime {m₁ m₂ : ℕ} (hm₁ : 2 ≤ m₁) (hm₂ : 2 ≤ m₂)
    (hcop : Nat.Coprime m₁ m₂) :
    Cmod (m₁ * m₂) = max (Cmod m₁) (Cmod m₂) := by
  have hpf : (m₁ * m₂).primeFactors = m₁.primeFactors ∪ m₂.primeFactors :=
    Nat.primeFactors_mul (by omega) (by omega)
  have h5 : (5 ∣ m₁ * m₂) ↔ (5 ∣ m₁ ∨ 5 ∣ m₂) :=
    Nat.Prime.dvd_mul (by decide)
  by_cases h51 : 5 ∣ m₁
  · have h5m : 5 ∣ m₁ * m₂ := dvd_mul_of_dvd_left h51 m₂
    have hc1 : Cmod m₁ = 11 / 18 := by unfold Cmod; simp [h51]
    have hcm : Cmod (m₁ * m₂) = 11 / 18 := by unfold Cmod; simp [h5m]
    rw [hcm, hc1, max_eq_left (Cmod_le_eleven_eighteenths m₂)]
  · by_cases h52 : 5 ∣ m₂
    · have h5m : 5 ∣ m₁ * m₂ := dvd_mul_of_dvd_right h52 m₁
      have hc2 : Cmod m₂ = 11 / 18 := by unfold Cmod; simp [h52]
      have hcm : Cmod (m₁ * m₂) = 11 / 18 := by unfold Cmod; simp [h5m]
      rw [hcm, hc2, max_eq_right (Cmod_le_eleven_eighteenths m₁)]
    · have h5m : ¬ 5 ∣ m₁ * m₂ := fun h => (h5.mp h).elim h51 h52
      unfold Cmod
      dsimp only
      simp only [h5m, h51, h52, ite_false]
      set P₁ := m₁.primeFactors.filter fun p => 7 ≤ p
      set P₂ := m₂.primeFactors.filter fun p => 7 ≤ p
      have hPu : (m₁ * m₂).primeFactors.filter (fun p => 7 ≤ p) = P₁ ∪ P₂ := by
        rw [hpf, Finset.filter_union]
      rw [hPu]
      by_cases w1 : P₁.Nonempty
      · by_cases w2 : P₂.Nonempty
        · have wu : (P₁ ∪ P₂).Nonempty := w1.mono Finset.subset_union_left
          simp only [wu, w1, w2, dite_true]
          have hmin : (P₁ ∪ P₂).min' wu = min (P₁.min' w1) (P₂.min' w2) :=
            Finset.min'_union w1 w2
          have hp1 : 7 ≤ P₁.min' w1 := (Finset.mem_filter.mp (Finset.min'_mem P₁ w1)).2
          have hp2 : 7 ≤ P₂.min' w2 := (Finset.mem_filter.mp (Finset.min'_mem P₂ w2)).2
          rw [hmin]
          rcases le_total (P₁.min' w1) (P₂.min' w2) with hle | hle
          · rw [min_eq_left hle, max_eq_left (Cmod_antitone hp1 hle)]
          · rw [min_eq_right hle, max_eq_right (Cmod_antitone hp2 hle)]
        · have hP2 : P₂ = ∅ := Finset.not_nonempty_iff_eq_empty.mp w2
          have wu : (P₁ ∪ P₂).Nonempty := w1.mono Finset.subset_union_left
          simp only [wu, w1, w2, dite_true, dite_false]
          have heq : (P₁ ∪ P₂).min' wu = P₁.min' w1 := by simp [hP2]
          rw [heq]
          have hp1 : (7 : ℝ) ≤ (P₁.min' w1 : ℝ) := by
            exact_mod_cast (Finset.mem_filter.mp (Finset.min'_mem P₁ w1)).2
          have hnn : (0 : ℝ) ≤ 4 / (((P₁.min' w1 : ℝ) - 3) * ((P₁.min' w1 : ℝ) - 4)) := by
            have : (0 : ℝ) < ((P₁.min' w1 : ℝ) - 3) * ((P₁.min' w1 : ℝ) - 4) := by nlinarith
            exact div_nonneg (by norm_num) (le_of_lt this)
          exact (max_eq_left hnn).symm
      · by_cases w2 : P₂.Nonempty
        · have hP1 : P₁ = ∅ := Finset.not_nonempty_iff_eq_empty.mp w1
          have wu : (P₁ ∪ P₂).Nonempty := w2.mono Finset.subset_union_right
          simp only [wu, w1, w2, dite_true, dite_false]
          have heq : (P₁ ∪ P₂).min' wu = P₂.min' w2 := by simp [hP1]
          rw [heq]
          have hp2 : (7 : ℝ) ≤ (P₂.min' w2 : ℝ) := by
            exact_mod_cast (Finset.mem_filter.mp (Finset.min'_mem P₂ w2)).2
          have hnn : (0 : ℝ) ≤ 4 / (((P₂.min' w2 : ℝ) - 3) * ((P₂.min' w2 : ℝ) - 4)) := by
            have : (0 : ℝ) < ((P₂.min' w2 : ℝ) - 3) * ((P₂.min' w2 : ℝ) - 4) := by nlinarith
            exact div_nonneg (by norm_num) (le_of_lt this)
          exact (max_eq_right hnn).symm
        · have hP1 : P₁ = ∅ := Finset.not_nonempty_iff_eq_empty.mp w1
          have hP2 : P₂ = ∅ := Finset.not_nonempty_iff_eq_empty.mp w2
          have wu : ¬ (P₁ ∪ P₂).Nonempty := by simp [hP1, hP2]
          simp only [wu, w1, w2, dite_false, max_self]

private lemma prime_result {p : ℕ} (hp : p.Prime) :
    HasCorrBound (Rmod p) (Cmod p) ∧
    (0 < Cmod p → ∃ f g : ℕ → ℝ, 0 < (relCP (Rmod p) f g).2 ∧
      (relCP (Rmod p) f g).1 = Cmod p * (relCP (Rmod p) f g).2) := by
  rw [Cmod_prime_val hp]
  by_cases hp5 : p = 5
  · subst hp5
    simp only [ite_true]
    exact ⟨hasCorrBound_Rmod_five, fun _ => attain_Rmod_five⟩
  · by_cases hp7 : 7 ≤ p
    · simp only [hp5, hp7, ite_false, ite_true]
      have : Fact p.Prime := ⟨hp⟩
      exact ⟨hasCorrBound_Rmod_prime_ge_seven p hp7, fun _ => attain_Rmod_prime_ge_seven p hp7⟩
    · simp only [hp5, hp7, ite_false]
      have hp23 : p = 2 ∨ p = 3 := by
        have h2 := hp.two_le
        have h4 : p ≠ 4 := fun h => by subst h; exact (by decide : ¬ Nat.Prime 4) hp
        have h6 : p ≠ 6 := fun h => by subst h; exact (by decide : ¬ Nat.Prime 6) hp
        omega
      rcases hp23 with rfl | rfl
      · exact ⟨hasCorrBound_Rmod_two, fun h => (lt_irrefl _ h).elim⟩
      · exact ⟨hasCorrBound_Rmod_three, fun h => (lt_irrefl _ h).elim⟩

private lemma main_induction : ∀ m : ℕ, 2 ≤ m →
    HasCorrBound (Rmod m) (Cmod m) ∧
    (0 < Cmod m → ∃ f g : ℕ → ℝ, 0 < (relCP (Rmod m) f g).2 ∧
      (relCP (Rmod m) f g).1 = Cmod m * (relCP (Rmod m) f g).2) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    let p := m.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpdvd : p ∣ m := Nat.minFac_dvd m
    let k := m.factorization p
    have hk_pos : 1 ≤ k := by
      have : k ≠ 0 := Nat.Prime.factorization_pos_of_dvd hp (by omega) hpdvd |>.ne'
      omega
    let a := p ^ k
    let b := m / a
    have hadvd : a ∣ m := Nat.ordProj_dvd m p
    have hm_eq : m = a * b := (Nat.mul_div_cancel' hadvd).symm
    have ha2 : 2 ≤ a := by
      have : p ≤ p ^ k := Nat.le_self_pow (by omega) p
      have := hp.two_le
      omega
    have hcop_ab : Nat.Coprime a b := (Nat.coprime_ordCompl hp (by omega)).pow_left k
    by_cases hb1 : b = 1
    · have hm_pk : m = p ^ k := by rw [hm_eq, hb1, mul_one]
      rw [hm_pk, Cmod_prime_pow hp hk_pos]
      rcases prime_result hp with ⟨hbp, hatp⟩
      have hbij := Rmod_prime_pow_bij hp hk_pos
      dsimp only at hbij
      rcases hbij with ⟨himg, hinjA, hinjB⟩
      have htr := corr_transfer_of_bij (fun x : ℕ => (x % p, x / p)) (fun x : ℕ => (x % p, x / p))
        himg hinjA hinjB
      have hq_pos : 0 < p ^ (k - 1) := pow_pos hp.pos _
      have hfull_ne : ((Finset.range (p ^ (k - 1))) ×ˢ (Finset.range (p ^ (k - 1)))).Nonempty :=
        (Finset.nonempty_range_iff.mpr hq_pos.ne').product (Finset.nonempty_range_iff.mpr hq_pos.ne')
      have hfull_bnd : HasCorrBound ((Finset.range (p ^ (k - 1))) ×ˢ (Finset.range (p ^ (k - 1)))) 0 :=
        hasCorrBound_full_prod (Finset.nonempty_range_iff.mpr hq_pos.ne')
          (Finset.nonempty_range_iff.mpr hq_pos.ne')
      have hprod_bnd := hasCorrBound_prod (Rmod_nonempty hp.two_le) hfull_ne hbp hfull_bnd
      rw [max_eq_left (Cmod_nonneg p)] at hprod_bnd
      refine ⟨htr.1 _ hprod_bnd, fun hpos => ?_⟩
      rcases hatp hpos with ⟨f₀, g₀, hvp, heqp⟩
      refine htr.2 _ ⟨fun x => f₀ x.1, fun y => g₀ y.1, ?_, ?_⟩
      · rw [relCP_pullback_left hfull_ne f₀ g₀]; exact hvp
      · rw [relCP_pullback_left hfull_ne f₀ g₀]; exact heqp
    · have hb_pos : 0 < b := Nat.div_pos (Nat.le_of_dvd (by omega) hadvd) (by omega)
      have hb2 : 2 ≤ b := by omega
      have ha_lt : a < m := by
        rw [hm_eq]; exact lt_mul_of_one_lt_right (by omega) (by omega)
      have hb_lt : b < m := by
        rw [hm_eq]; exact lt_mul_of_one_lt_left (by omega) (by omega)
      rcases ih a ha_lt ha2 with ⟨hba, hata⟩
      rcases ih b hb_lt hb2 with ⟨hbb, hatb⟩
      rw [hm_eq, Cmod_mul_coprime ha2 hb2 hcop_ab]
      have hbij := Rmod_mul_coprime_bij ha2 hb2 hcop_ab
      dsimp only at hbij
      rcases hbij with ⟨himg, hinjA, hinjB⟩
      have htr := corr_transfer_of_bij (fun x : ℕ => (x % a, x % b)) (fun x : ℕ => (x % a, x % b))
        himg hinjA hinjB
      have hRane := Rmod_nonempty ha2
      have hRbne := Rmod_nonempty hb2
      have hprod_bnd := hasCorrBound_prod hRane hRbne hba hbb
      refine ⟨htr.1 _ hprod_bnd, fun hpos => ?_⟩
      rcases le_total (Cmod b) (Cmod a) with hle | hle
      · rw [max_eq_left hle] at hpos ⊢
        rcases hata hpos with ⟨f₁, g₁, hv1, heq1⟩
        refine htr.2 _ ⟨fun x => f₁ x.1, fun y => g₁ y.1, ?_, ?_⟩
        · rw [relCP_pullback_left hRbne f₁ g₁]; exact hv1
        · rw [relCP_pullback_left hRbne f₁ g₁]; exact heq1
      · rw [max_eq_right hle] at hpos ⊢
        rcases hatb hpos with ⟨f₂, g₂, hv2, heq2⟩
        refine htr.2 _ ⟨fun x => f₂ x.2, fun y => g₂ y.2, ?_, ?_⟩
        · rw [relCP_pullback_right hRane f₂ g₂]; exact hv2
        · rw [relCP_pullback_right hRane f₂ g₂]; exact heq2

private lemma main_theorem (m : ℕ) (hm : 2 ≤ m) :
    (Rmod m).Nonempty ∧
    IsLeast {c : ℝ | 0 ≤ c ∧ ∀ f g, (relCP (Rmod m) f g).1 ≤ c * (relCP (Rmod m) f g).2} (Cmod m) ∧
    Cmod m ≤ 11 / 18 ∧
    ((∃ f g, 0 < (relCP (Rmod m) f g).2 ∧ (relCP (Rmod m) f g).1 = 11 / 18 * (relCP (Rmod m) f g).2) ↔
      5 ∣ m) := by
  rcases main_induction m hm with ⟨hbnd, hat⟩
  refine ⟨Rmod_nonempty hm, ⟨hbnd, ?_⟩, Cmod_le_eleven_eighteenths m, ?_⟩
  · intro c ⟨hc0, hcb⟩
    by_cases hC0 : Cmod m = 0
    · rw [hC0]; exact hc0
    · have hCpos : 0 < Cmod m := lt_of_le_of_ne (Cmod_nonneg m) (Ne.symm hC0)
      rcases hat hCpos with ⟨f, g, hvp, heqp⟩
      have hle := hcb f g
      rw [heqp] at hle
      exact le_of_mul_le_mul_right hle hvp
  · constructor
    · rintro ⟨f, g, hvp, heqp⟩
      by_contra h5
      have hlt : Cmod m < 11 / 18 := Cmod_lt_of_not_five_dvd h5
      have hle := hbnd.2 f g
      rw [heqp] at hle
      have : (11 / 18 : ℝ) ≤ Cmod m := le_of_mul_le_mul_right hle hvp
      linarith
    · intro h5
      have hC : Cmod m = 11 / 18 := by unfold Cmod; simp [h5]
      rw [← hC]
      exact hat (by rw [hC]; norm_num)

end TwinPrimesSharedMultiplier

theorem Conjectures.TwinPrimes.SharedMultiplierSharpResidueCorrelation : (by
  classical
  exact
    ∀ m : ℕ, 2 ≤ m →
    let R := ((Finset.range m) ×ˢ (Finset.range m)).filter fun z : ℕ × ℕ =>
     let h := z.1
     let b := z.2
     Nat.Coprime (b*h*(h+2)*(b*h+2)*(b*(h+2)+m-2)) m
    let E := fun f : ℕ → ℕ → ℝ => (∑ z ∈ R, f z.1 z.2)/R.card
    let V := fun f : ℕ → ℕ → ℝ => E (fun h b => (f h b - E f)^2)
    let cp := fun f g : ℕ → ℝ =>
     let A := fun h (_ : ℕ) => f h
     let B := fun (_ : ℕ) b => g b
     ((E (A*B)-E A * E B)^2,V A * V B)
    let P := m.primeFactors.filter fun p => 7 ≤ p
    let C := if 5 ∣ m then (11/18:ℝ) else if w : P.Nonempty then
     let p := (P.min' w : ℝ)
     4/((p-3)*(p-4)) else 0
    R.Nonempty ∧ IsLeast {c : ℝ | 0 ≤ c ∧ ∀ f g, (cp f g).1 ≤ c*(cp f g).2} C ∧ C ≤ 11/18 ∧
    ((∃ f g, 0 < (cp f g).2 ∧ (cp f g).1 = 11/18*(cp f g).2) ↔ 5 ∣ m)) := by
  intro m hm
  exact TwinPrimesSharedMultiplier.main_theorem m hm
