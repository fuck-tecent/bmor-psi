import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Conjectures.TwinPrimes.Char2ChowlaGowersHypercubeBridge_aux

open scoped BigOperators

def cubeMask {V : Type*} [AddCommGroup V] {d : ℕ} (h : Fin d → V) (ω : Fin d → Bool) : V :=
  ∑ j : Fin d, if ω j then h j else 0

noncomputable def gowersU {V : Type*} [AddCommGroup V] [Fintype V] (d : ℕ) (f : V → ℝ) : ℝ :=
  (1 / (Fintype.card V : ℝ) ^ (d + 1)) *
    ∑ x : V, ∑ h : Fin d → V, ∏ ω : Fin d → Bool, f (x + cubeMask h ω)

lemma gowersU_zero {V : Type*} [AddCommGroup V] [Fintype V] (f : V → ℝ) :
    gowersU 0 f = (1 / (Fintype.card V : ℝ)) * ∑ x : V, f x := by
  unfold gowersU cubeMask
  simp

lemma cubeMask_cons {V : Type*} [AddCommGroup V] {d : ℕ}
    (v : V) (h₀ : Fin d → V) (b : Bool) (ω₀ : Fin d → Bool) :
    cubeMask (Fin.cons v h₀) (Fin.cons b ω₀) =
      (if b then v else 0) + cubeMask h₀ ω₀ := by
  unfold cubeMask
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

lemma prod_cubeMask_cons {V : Type*} [AddCommGroup V] {d : ℕ}
    (f : V → ℝ) (x v : V) (h₀ : Fin d → V) :
    (∏ ω : Fin (d + 1) → Bool, f (x + cubeMask (Fin.cons v h₀) ω)) =
      (∏ ω₀ : Fin d → Bool, f (x + cubeMask h₀ ω₀)) *
        (∏ ω₀ : Fin d → Bool, f ((x + v) + cubeMask h₀ ω₀)) := by
  let e : (Bool × (Fin d → Bool)) ≃ (Fin (d + 1) → Bool) :=
    (Fin.consEquiv (fun _ : Fin (d + 1) => Bool))
  rw [← Equiv.prod_comp e]
  rw [Fintype.prod_prod_type]
  rw [Fintype.prod_bool]
  rw [mul_comm]
  congr 1
  · apply Finset.prod_congr rfl
    intro ω₀ _
    change f (x + cubeMask (Fin.cons v h₀) (Fin.cons false ω₀)) = f (x + cubeMask h₀ ω₀)
    rw [cubeMask_cons]
    simp
  · apply Finset.prod_congr rfl
    intro ω₀ _
    change f (x + cubeMask (Fin.cons v h₀) (Fin.cons true ω₀)) = f (x + v + cubeMask h₀ ω₀)
    rw [cubeMask_cons]
    simp [add_assoc]

lemma sum_mul_shift {V : Type*} [AddCommGroup V] [Fintype V] (g : V → ℝ) :
    (∑ x : V, ∑ v : V, g x * g (x + v)) = (∑ x : V, g x) ^ 2 := by
  have hshift : ∀ x : V, (∑ v : V, g (x + v)) = ∑ y : V, g y := by
    intro x
    exact Equiv.sum_comp (Equiv.addLeft x) g
  calc ∑ x : V, ∑ v : V, g x * g (x + v)
      = ∑ x : V, g x * ∑ v : V, g (x + v) := by
          apply Finset.sum_congr rfl
          intro x _
          rw [Finset.mul_sum]
    _ = ∑ x : V, g x * ∑ y : V, g y := by
          apply Finset.sum_congr rfl
          intro x _
          rw [hshift x]
    _ = (∑ x : V, g x) * (∑ y : V, g y) := by rw [← Finset.sum_mul]
    _ = (∑ x : V, g x) ^ 2 := (sq _).symm

lemma gowersU_succ_eq {V : Type*} [AddCommGroup V] [Fintype V] (d : ℕ) (f : V → ℝ) :
    gowersU (d + 1) f =
      (1 / (Fintype.card V : ℝ) ^ d) *
        ∑ h₀ : Fin d → V,
          ((1 / (Fintype.card V : ℝ)) * ∑ x : V, ∏ ω₀ : Fin d → Bool, f (x + cubeMask h₀ ω₀)) ^ 2 := by
  unfold gowersU
  let e : (V × (Fin d → V)) ≃ (Fin (d + 1) → V) :=
    (Fin.consEquiv (fun _ : Fin (d + 1) => V))
  have hsum :
      (∑ x : V, ∑ h : Fin (d + 1) → V, ∏ ω : Fin (d + 1) → Bool, f (x + cubeMask h ω)) =
        ∑ h₀ : Fin d → V, (∑ x : V, ∏ ω₀ : Fin d → Bool, f (x + cubeMask h₀ ω₀)) ^ 2 := by
    calc ∑ x : V, ∑ h : Fin (d + 1) → V, ∏ ω : Fin (d + 1) → Bool, f (x + cubeMask h ω)
        = ∑ x : V, ∑ p : V × (Fin d → V),
            ∏ ω : Fin (d + 1) → Bool, f (x + cubeMask (Fin.cons p.1 p.2) ω) := by
            apply Finset.sum_congr rfl
            intro x _
            exact (Equiv.sum_comp e (fun h => ∏ ω : Fin (d + 1) → Bool, f (x + cubeMask h ω))).symm
      _ = ∑ x : V, ∑ v : V, ∑ h₀ : Fin d → V,
            ∏ ω : Fin (d + 1) → Bool, f (x + cubeMask (Fin.cons v h₀) ω) := by
            apply Finset.sum_congr rfl
            intro x _
            rw [Fintype.sum_prod_type]
      _ = ∑ x : V, ∑ h₀ : Fin d → V, ∑ v : V,
            (∏ ω₀ : Fin d → Bool, f (x + cubeMask h₀ ω₀)) *
              (∏ ω₀ : Fin d → Bool, f ((x + v) + cubeMask h₀ ω₀)) := by
            apply Finset.sum_congr rfl
            intro x _
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro h₀ _
            apply Finset.sum_congr rfl
            intro v _
            exact prod_cubeMask_cons f x v h₀
      _ = ∑ h₀ : Fin d → V, ∑ x : V, ∑ v : V,
            (∏ ω₀ : Fin d → Bool, f (x + cubeMask h₀ ω₀)) *
              (∏ ω₀ : Fin d → Bool, f ((x + v) + cubeMask h₀ ω₀)) := by
            rw [Finset.sum_comm]
      _ = ∑ h₀ : Fin d → V, (∑ x : V, ∏ ω₀ : Fin d → Bool, f (x + cubeMask h₀ ω₀)) ^ 2 := by
            apply Finset.sum_congr rfl
            intro h₀ _
            exact sum_mul_shift (fun x => ∏ ω₀ : Fin d → Bool, f (x + cubeMask h₀ ω₀))
  rw [hsum]
  have hsq : ∀ h₀ : Fin d → V,
      ((1 / (Fintype.card V : ℝ)) * ∑ x : V, ∏ ω₀ : Fin d → Bool, f (x + cubeMask h₀ ω₀)) ^ 2 =
        (1 / (Fintype.card V : ℝ) ^ 2) *
          (∑ x : V, ∏ ω₀ : Fin d → Bool, f (x + cubeMask h₀ ω₀)) ^ 2 := by
    intro h₀
    ring
  simp_rw [hsq, ← Finset.mul_sum]
  have hpow : (1 / (Fintype.card V : ℝ) ^ (d + 1 + 1)) =
      (1 / (Fintype.card V : ℝ) ^ d) * (1 / (Fintype.card V : ℝ) ^ 2) := by
    rw [pow_succ, pow_succ]
    ring
  rw [hpow, mul_assoc]

lemma gowersU_succ_nonneg {V : Type*} [AddCommGroup V] [Fintype V] (d : ℕ) (f : V → ℝ) :
    0 ≤ gowersU (d + 1) f := by
  rw [gowersU_succ_eq]
  apply mul_nonneg
  · positivity
  · apply Finset.sum_nonneg
    intro h₀ _
    exact sq_nonneg _

lemma gowersU_sq_le_succ {V : Type*} [AddCommGroup V] [Fintype V] [Nonempty V]
    (d : ℕ) (f : V → ℝ) :
    (gowersU d f) ^ 2 ≤ gowersU (d + 1) f := by
  let A : (Fin d → V) → ℝ := fun h₀ =>
    (1 / (Fintype.card V : ℝ)) * ∑ x : V, ∏ ω₀ : Fin d → Bool, f (x + cubeMask h₀ ω₀)
  have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
  have hVdpos : (0 : ℝ) < (Fintype.card V : ℝ) ^ d := pow_pos hVpos d
  have hUd : gowersU d f = (1 / (Fintype.card V : ℝ) ^ d) * ∑ h₀ : Fin d → V, A h₀ := by
    unfold gowersU
    rw [Finset.sum_comm]
    dsimp only [A]
    rw [← Finset.mul_sum]
    have hpow : (1 / (Fintype.card V : ℝ) ^ (d + 1)) =
        (1 / (Fintype.card V : ℝ) ^ d) * (1 / (Fintype.card V : ℝ)) := by
      rw [pow_succ]
      ring
    rw [hpow, mul_assoc]
  have hUsucc : gowersU (d + 1) f = (1 / (Fintype.card V : ℝ) ^ d) * ∑ h₀ : Fin d → V, (A h₀) ^ 2 :=
    gowersU_succ_eq d f
  rw [hUd, hUsucc]
  have hcs : (∑ h₀ : Fin d → V, A h₀) ^ 2 ≤
      ((Finset.univ : Finset (Fin d → V)).card : ℝ) * ∑ h₀ : Fin d → V, (A h₀) ^ 2 := by
    have hnn : (0 : ℝ) ≤ ∑ a : Fin d → V, ∑ b : Fin d → V, (A a - A b) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp : ∑ a : Fin d → V, ∑ b : Fin d → V, (A a - A b) ^ 2 =
        2 * (((Finset.univ : Finset (Fin d → V)).card : ℝ) * ∑ a : Fin d → V, (A a) ^ 2 -
          (∑ a : Fin d → V, A a) ^ 2) := by
      have h1 : ∀ a b : Fin d → V, (A a - A b) ^ 2 = (A a) ^ 2 - 2 * (A a * A b) + (A b) ^ 2 := by
        intro a b; ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    linarith
  have hcard : ((Finset.univ : Finset (Fin d → V)).card : ℝ) = (Fintype.card V : ℝ) ^ d := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    push_cast
    rfl
  rw [hcard] at hcs
  have h1 : ((1 / (Fintype.card V : ℝ) ^ d) * ∑ h₀ : Fin d → V, A h₀) ^ 2 =
      (1 / ((Fintype.card V : ℝ) ^ d) ^ 2) * (∑ h₀ : Fin d → V, A h₀) ^ 2 := by ring
  rw [h1]
  calc (1 / ((Fintype.card V : ℝ) ^ d) ^ 2) * (∑ h₀ : Fin d → V, A h₀) ^ 2
      ≤ (1 / ((Fintype.card V : ℝ) ^ d) ^ 2) *
          ((Fintype.card V : ℝ) ^ d * ∑ h₀ : Fin d → V, (A h₀) ^ 2) := by
            exact mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = (1 / (Fintype.card V : ℝ) ^ d) * ∑ h₀ : Fin d → V, (A h₀) ^ 2 := by
          field_simp [hVdpos.ne']

lemma abs_mean_pow_le_gowersU {V : Type*} [AddCommGroup V] [Fintype V] [Nonempty V]
    (f : V → ℝ) :
    ∀ d : ℕ, 1 ≤ d →
      |(1 / (Fintype.card V : ℝ)) * ∑ x : V, f x| ^ (2 ^ d) ≤ gowersU d f := by
  intro d hd
  induction d with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk
      have h0 : gowersU 0 f = (1 / (Fintype.card V : ℝ)) * ∑ x : V, f x := gowersU_zero f
      have hsq : (gowersU 0 f) ^ 2 ≤ gowersU 1 f := gowersU_sq_le_succ 0 f
      rw [h0] at hsq
      rw [pow_one, sq_abs]
      exact hsq
    · have hk1 : 1 ≤ k := by omega
      have hih := ih hk1
      have hnn : 0 ≤ |(1 / (Fintype.card V : ℝ)) * ∑ x : V, f x| ^ (2 ^ k) := by positivity
      have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := by ring
      rw [hpow, pow_mul]
      calc (|(1 / (Fintype.card V : ℝ)) * ∑ x : V, f x| ^ (2 ^ k)) ^ 2
          ≤ (gowersU k f) ^ 2 := pow_le_pow_left₀ hnn hih 2
        _ ≤ gowersU (k + 1) f := gowersU_sq_le_succ k f

lemma cubeMask_xor_of_add_self_zero {V : Type*} [AddCommGroup V]
    (hchar : ∀ v : V, v + v = 0) {d : ℕ}
    (h : Fin d → V) (ω₁ ω₂ : Fin d → Bool) :
    cubeMask h (fun j => xor (ω₁ j) (ω₂ j)) = cubeMask h ω₁ + cubeMask h ω₂ := by
  unfold cubeMask
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  cases h1 : ω₁ j <;> cases h2 : ω₂ j <;> simp [h1, h2, hchar]

lemma card_cubeMask_zero_le {V : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V]
    {d : ℕ} (τ : Fin d → Bool) (hτ : τ ≠ fun _ => false) :
    ((Finset.univ.filter (fun h : Fin d → V => cubeMask h τ = 0)).card) ≤
      (Fintype.card V) ^ (d - 1) := by
  have hex : ∃ j₀ : Fin d, τ j₀ = true := by
    by_contra hall
    push Not at hall
    apply hτ
    funext j
    cases htj : τ j
    · rfl
    · exact absurd htj (hall j)
  obtain ⟨j₀, hj₀⟩ := hex
  let φ : (Fin d → V) → ({j : Fin d // j ≠ j₀} → V) := fun h j => h j.1
  have hinj : Set.InjOn φ (Finset.univ.filter (fun h : Fin d → V => cubeMask h τ = 0)) := by
    intro h₁ hh₁ h₂ hh₂ hfeq
    have hz₁ : cubeMask h₁ τ = 0 := (Finset.mem_filter.mp hh₁).2
    have hz₂ : cubeMask h₂ τ = 0 := (Finset.mem_filter.mp hh₂).2
    have hrest : ∀ j : Fin d, j ≠ j₀ → h₁ j = h₂ j := by
      intro j hj
      exact congrFun hfeq ⟨j, hj⟩
    funext j
    by_cases hjj : j = j₀
    · subst hjj
      have h1 : (if τ j then h₁ j else 0) +
          ∑ i ∈ Finset.univ.erase j, (if τ i then h₁ i else 0) = 0 := by
        simpa [cubeMask] using
          (Finset.add_sum_erase Finset.univ (fun i => if τ i then h₁ i else 0) (Finset.mem_univ j)).trans hz₁
      have h2 : (if τ j then h₂ j else 0) +
          ∑ i ∈ Finset.univ.erase j, (if τ i then h₂ i else 0) = 0 := by
        simpa [cubeMask] using
          (Finset.add_sum_erase Finset.univ (fun i => if τ i then h₂ i else 0) (Finset.mem_univ j)).trans hz₂
      have hsum_eq :
          (∑ i ∈ Finset.univ.erase j, (if τ i then h₁ i else 0)) =
            ∑ i ∈ Finset.univ.erase j, (if τ i then h₂ i else 0) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hrest i (Finset.ne_of_mem_erase hi)]
      rw [hj₀, ite_eq_left rfl] at h1 h2
      rw [hsum_eq] at h1
      exact add_right_cancel (h1.trans h2.symm)
    · exact hrest j hjj
  have hle : (Finset.univ.filter (fun h : Fin d → V => cubeMask h τ = 0)).card ≤
      (Finset.univ : Finset ({j : Fin d // j ≠ j₀} → V)).card :=
    Finset.card_le_card_of_injOn φ (fun _ _ => Finset.mem_univ _) hinj
  have hsubcard : Fintype.card {j : Fin d // j ≠ j₀} = d - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  calc (Finset.univ.filter (fun h : Fin d → V => cubeMask h τ = 0)).card
      ≤ (Finset.univ : Finset ({j : Fin d // j ≠ j₀} → V)).card := hle
    _ = Fintype.card ({j : Fin d // j ≠ j₀} → V) := Finset.card_univ
    _ = (Fintype.card V) ^ (Fintype.card {j : Fin d // j ≠ j₀}) := Fintype.card_fun
    _ = (Fintype.card V) ^ (d - 1) := by rw [hsubcard]

lemma card_not_injective_le {V : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V]
    (hchar : ∀ v : V, v + v = 0) (d : ℕ) :
    (Finset.univ.filter (fun h : Fin d → V => ¬ Function.Injective (cubeMask h))).card ≤
      (2 ^ d - 1) * (Fintype.card V) ^ (d - 1) := by
  classical
  let nonzeroMasks : Finset (Fin d → Bool) := Finset.univ.erase (fun _ => false)
  have hsub :
      (Finset.univ.filter (fun h : Fin d → V => ¬ Function.Injective (cubeMask h))) ⊆
        nonzeroMasks.biUnion (fun τ => Finset.univ.filter (fun h : Fin d → V => cubeMask h τ = 0)) := by
    intro h hh
    have hninj : ¬ Function.Injective (cubeMask h) := (Finset.mem_filter.mp hh).2
    unfold Function.Injective at hninj
    push Not at hninj
    obtain ⟨ω₁, ω₂, heq, hne⟩ := hninj
    let τ : Fin d → Bool := fun j => xor (ω₁ j) (ω₂ j)
    have hτne : τ ≠ fun _ => false := by
      intro htriv
      apply hne
      funext j
      have hj := congrFun htriv j
      dsimp only [τ] at hj
      cases h1 : ω₁ j <;> cases h2 : ω₂ j <;> simp [h1, h2] at hj ⊢
    have hτmem : τ ∈ nonzeroMasks := Finset.mem_erase.mpr ⟨hτne, Finset.mem_univ _⟩
    have hτzero : cubeMask h τ = 0 := by
      dsimp only [τ]
      rw [cubeMask_xor_of_add_self_zero hchar h ω₁ ω₂, heq, hchar]
    exact Finset.mem_biUnion.mpr ⟨τ, hτmem, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτzero⟩⟩
  have hcard_nz : nonzeroMasks.card = 2 ^ d - 1 := by
    dsimp only [nonzeroMasks]
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  calc (Finset.univ.filter (fun h : Fin d → V => ¬ Function.Injective (cubeMask h))).card
      ≤ (nonzeroMasks.biUnion (fun τ => Finset.univ.filter (fun h : Fin d → V => cubeMask h τ = 0))).card :=
          Finset.card_le_card hsub
    _ ≤ ∑ τ ∈ nonzeroMasks, (Finset.univ.filter (fun h : Fin d → V => cubeMask h τ = 0)).card :=
          Finset.card_biUnion_le
    _ ≤ ∑ _τ ∈ nonzeroMasks, (Fintype.card V) ^ (d - 1) := by
          apply Finset.sum_le_sum
          intro τ hτ
          exact card_cubeMask_zero_le τ (Finset.ne_of_mem_erase hτ)
    _ = nonzeroMasks.card * (Fintype.card V) ^ (d - 1) := by
          rw [Finset.sum_const, smul_eq_mul]
    _ = (2 ^ d - 1) * (Fintype.card V) ^ (d - 1) := by rw [hcard_nz]

lemma gowersU_le_delta_add {V : Type*} [AddCommGroup V] [Fintype V] [Nonempty V] [DecidableEq V]
    (hchar : ∀ v : V, v + v = 0) (d : ℕ) (hd : 1 ≤ d)
    (f : V → ℝ) (δ : ℝ) (hδ : 0 ≤ δ) (hf : ∀ x, |f x| ≤ 1)
    (hinj_bound : ∀ h : Fin d → V, Function.Injective (cubeMask h) →
      |(1 / (Fintype.card V : ℝ)) * ∑ x : V, ∏ ω : Fin d → Bool, f (x + cubeMask h ω)| ≤ δ) :
    gowersU d f ≤ δ + (((2 ^ d - 1 : ℕ) : ℝ) / (Fintype.card V : ℝ)) := by
  classical
  have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
  have hVdpos : (0 : ℝ) < (Fintype.card V : ℝ) ^ d := pow_pos hVpos d
  let avg : (Fin d → V) → ℝ := fun h =>
    (1 / (Fintype.card V : ℝ)) * ∑ x : V, ∏ ω : Fin d → Bool, f (x + cubeMask h ω)
  have hUeq : gowersU d f = (1 / (Fintype.card V : ℝ) ^ d) * ∑ h : Fin d → V, avg h := by
    unfold gowersU
    rw [Finset.sum_comm]
    dsimp only [avg]
    rw [← Finset.mul_sum]
    have hpow : (1 / (Fintype.card V : ℝ) ^ (d + 1)) =
        (1 / (Fintype.card V : ℝ) ^ d) * (1 / (Fintype.card V : ℝ)) := by
      rw [pow_succ]
      ring
    rw [hpow, mul_assoc]
  have havg_le_one : ∀ h : Fin d → V, avg h ≤ 1 := by
    intro h
    dsimp only [avg]
    have hprod_le : ∀ x : V, (∏ ω : Fin d → Bool, f (x + cubeMask h ω)) ≤ 1 := by
      intro x
      calc (∏ ω : Fin d → Bool, f (x + cubeMask h ω))
          ≤ |∏ ω : Fin d → Bool, f (x + cubeMask h ω)| := le_abs_self _
        _ = ∏ ω : Fin d → Bool, |f (x + cubeMask h ω)| := Finset.abs_prod _ _
        _ ≤ 1 := by
              have hle1 : ∀ s : Finset (Fin d → Bool),
                  (∏ ω ∈ s, |f (x + cubeMask h ω)|) ≤ 1 := by
                intro s
                induction s using Finset.induction_on with
                | empty => simp
                | @insert ω s hns ih =>
                  rw [Finset.prod_insert hns]
                  have hnn : 0 ≤ ∏ ω' ∈ s, |f (x + cubeMask h ω')| :=
                    Finset.prod_nonneg fun _ _ => abs_nonneg _
                  calc |f (x + cubeMask h ω)| * ∏ ω' ∈ s, |f (x + cubeMask h ω')|
                      ≤ 1 * 1 := mul_le_mul (hf _) ih hnn zero_le_one
                    _ = 1 := one_mul 1
              exact hle1 Finset.univ
    calc (1 / (Fintype.card V : ℝ)) * ∑ x : V, ∏ ω : Fin d → Bool, f (x + cubeMask h ω)
        ≤ (1 / (Fintype.card V : ℝ)) * ∑ _x : V, (1 : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hprod_le x) (by positivity)
      _ = (1 / (Fintype.card V : ℝ)) * (Fintype.card V : ℝ) := by simp
      _ = 1 := by field_simp [hVpos.ne']
  let Good : Finset (Fin d → V) :=
    Finset.univ.filter (fun h : Fin d → V => Function.Injective (cubeMask h))
  let Bad : Finset (Fin d → V) :=
    Finset.univ.filter (fun h : Fin d → V => ¬ Function.Injective (cubeMask h))
  have hsplit : (∑ h : Fin d → V, avg h) = (∑ h ∈ Good, avg h) + (∑ h ∈ Bad, avg h) := by
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun h : Fin d → V => Function.Injective (cubeMask h)) avg).symm
  have hGood_le : (∑ h ∈ Good, avg h) ≤ (Fintype.card V : ℝ) ^ d * δ := by
    have hcard_le : (Good.card : ℝ) ≤ (Fintype.card V : ℝ) ^ d := by
      have hnat : Good.card ≤ (Finset.univ : Finset (Fin d → V)).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      have huniv : ((Finset.univ : Finset (Fin d → V)).card : ℝ) = (Fintype.card V : ℝ) ^ d := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
        push_cast
        rfl
      exact (Nat.cast_le.mpr hnat).trans_eq huniv
    calc ∑ h ∈ Good, avg h
        ≤ ∑ _h ∈ Good, δ :=
            Finset.sum_le_sum fun h hh =>
              (le_abs_self _).trans (hinj_bound h (Finset.mem_filter.mp hh).2)
      _ = (Good.card : ℝ) * δ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Fintype.card V : ℝ) ^ d * δ := mul_le_mul_of_nonneg_right hcard_le hδ
  have hBad_le : (∑ h ∈ Bad, avg h) ≤ ((2 ^ d - 1 : ℕ) : ℝ) * (Fintype.card V : ℝ) ^ (d - 1) := by
    have hcard_nat : Bad.card ≤ (2 ^ d - 1) * (Fintype.card V) ^ (d - 1) :=
      card_not_injective_le hchar d
    have hcard_real : (Bad.card : ℝ) ≤ ((2 ^ d - 1 : ℕ) : ℝ) * (Fintype.card V : ℝ) ^ (d - 1) := by
      exact_mod_cast hcard_nat
    calc ∑ h ∈ Bad, avg h
        ≤ ∑ _h ∈ Bad, (1 : ℝ) := Finset.sum_le_sum fun h _ => havg_le_one h
      _ = (Bad.card : ℝ) := by simp
      _ ≤ ((2 ^ d - 1 : ℕ) : ℝ) * (Fintype.card V : ℝ) ^ (d - 1) := hcard_real
  have hpow_pred : (Fintype.card V : ℝ) ^ d = (Fintype.card V : ℝ) ^ (d - 1) * (Fintype.card V : ℝ) := by
    conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
  rw [hUeq, hsplit]
  calc (1 / (Fintype.card V : ℝ) ^ d) * ((∑ h ∈ Good, avg h) + (∑ h ∈ Bad, avg h))
      ≤ (1 / (Fintype.card V : ℝ) ^ d) *
          ((Fintype.card V : ℝ) ^ d * δ + ((2 ^ d - 1 : ℕ) : ℝ) * (Fintype.card V : ℝ) ^ (d - 1)) :=
          mul_le_mul_of_nonneg_left (add_le_add hGood_le hBad_le) (by positivity)
    _ = δ + (((2 ^ d - 1 : ℕ) : ℝ) / (Fintype.card V : ℝ)) := by
          rw [mul_add, hpow_pred]
          have hVp : (Fintype.card V : ℝ) ^ (d - 1) ≠ 0 := (pow_pos hVpos (d - 1)).ne'
          field_simp [hVpos.ne', hVp]

end Conjectures.TwinPrimes.Char2ChowlaGowersHypercubeBridge_aux

theorem Conjectures.TwinPrimes.Char2ChowlaGowersHypercubeBridge :
∀ (F : Type) [Field F] [Fintype F] [CharP F 2] (n d : ℕ), 1 ≤ n → 1 ≤ d →
  ∀ (f : (Fin n → F) → ℝ) (δ : ℝ), 0 ≤ δ → (∀ x, |f x| ≤ 1) →
  (∀ h : Fin d → (Fin n → F),
    Function.Injective (fun ω : Fin d → Bool => ∑ j : Fin d, if ω j then h j else 0) →
    |(1 / (Fintype.card (Fin n → F) : ℝ)) *
      ∑ x : Fin n → F, ∏ ω : Fin d → Bool,
        f (x + ∑ j : Fin d, if ω j then h j else 0)| ≤ δ) →
  let Vcard : ℝ := (Fintype.card (Fin n → F) : ℝ)
  let U : ℝ := (1 / Vcard ^ (d + 1)) *
    ∑ x : Fin n → F, ∑ h : Fin d → (Fin n → F),
      ∏ ω : Fin d → Bool, f (x + ∑ j : Fin d, if ω j then h j else 0)
  0 ≤ U ∧ U ≤ δ + (((2 ^ d - 1 : ℕ) : ℝ) / Vcard) ∧
    |(1 / Vcard) * ∑ x : Fin n → F, f x| ^ (2 ^ d) ≤ U := by
  classical
  intro F _ _ _ n d _ hd f δ hδ hf hinj
  dsimp only
  have hchar : ∀ v : Fin n → F, v + v = 0 := by
    intro v
    funext i
    simp [CharTwo.add_self_eq_zero]
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, d = k + 1 := ⟨d - 1, by omega⟩
  refine ⟨?_, ?_, ?_⟩
  · exact Conjectures.TwinPrimes.Char2ChowlaGowersHypercubeBridge_aux.gowersU_succ_nonneg k f
  · exact Conjectures.TwinPrimes.Char2ChowlaGowersHypercubeBridge_aux.gowersU_le_delta_add
      hchar (k + 1) hd f δ hδ hf hinj
  · exact Conjectures.TwinPrimes.Char2ChowlaGowersHypercubeBridge_aux.abs_mean_pow_le_gowersU
      f (k + 1) hd
