import Mathlib
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.Defs

/-! Structure of the set `A` at the shift (adapted from KTb,
KcTargetThm114SupShortIntervals/Sec10/Bilinear/Struct.lean, to the mark sets of TypeII/Defs).
For `lam 1 > 0` and `7 lam i ≤ lam (i+1)` the mark sets are pairwise disjoint, every `a ∈ A`
is the product of its marks, `∑_{a ∈ S} 1/a ≤ V` for `S ⊆ A`, every prime factor of `a` is at
most `exp (2 lam k)`, and `a ≤ exp (2 ∑ lam)`. -/

namespace KcShiftTII.F

open Finset
open Classical

variable {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ}

/-- The mark of `a` in the `i`-th interval. -/
noncomputable def pr (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (a : ℕ) (i : Fin k) : ℕ :=
  ∑ p ∈ a.primeFactors.filter (fun p => p ∈ markSet x N k lam i), p

/-- `lam 1 > 0` and the growth `7 lam i ≤ lam (i+1)`. -/
def Adm (k : ℕ) (lam : ℕ → ℝ) : Prop :=
  0 < lam 1 ∧ ∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1)

theorem lam_pos (h : Adm k lam) : ∀ i : ℕ, 1 ≤ i → i ≤ k → 0 < lam i := by
  intro i hi hik
  induction i, hi using Nat.le_induction with
  | base => exact h.1
  | succ j hj ih =>
    have h1 := ih (by omega)
    have h2 := h.2 j hj (by omega)
    linarith

theorem lam_mono (h : Adm k lam) : ∀ i j : ℕ, 1 ≤ i → i < j → j ≤ k → 7 * lam i ≤ lam j := by
  intro i j hi hij hjk
  induction j, hij using Nat.le_induction with
  | base => exact h.2 i hi (by omega)
  | succ j hj ih =>
    have h1 := ih (by omega)
    have h2 := h.2 j (by omega) (by omega)
    have h3 := lam_pos h j (by omega) (by omega)
    linarith

theorem lam_le_top (h : Adm k lam) : ∀ i : ℕ, 1 ≤ i → i ≤ k → lam i ≤ lam k := by
  intro i hi hik
  rcases lt_or_eq_of_le hik with hlt | heq
  · have h1 := lam_mono h i k hi hlt le_rfl
    have h2 := lam_pos h i hi hik
    linarith
  · rw [heq]

theorem markSet_disjoint (h : Adm k lam) {i j : Fin k} (hij : i ≠ j) :
    Disjoint (markSet x N k lam i) (markSet x N k lam j) := by
  rw [Finset.disjoint_left]
  intro p hpi hpj
  have key : ∀ i j : Fin k, (i : ℕ) < j → p ∈ markSet x N k lam i →
      p ∈ markSet x N k lam j → False := by
    intro i j hlt hi hj
    simp only [markSet, Finset.mem_filter] at hi hj
    have hm := lam_mono h ((i : ℕ) + 1) ((j : ℕ) + 1) (by omega) (by omega) (by omega)
    have hp := lam_pos h ((i : ℕ) + 1) (by omega) (by omega)
    have h1 : Real.exp (2 * lam ((i : ℕ) + 1)) < Real.exp (lam ((j : ℕ) + 1)) :=
      Real.exp_lt_exp.mpr (by linarith)
    linarith [hi.2.2.2, hj.2.2.1]
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
  · exact key i j hlt hpi hpj
  · exact key j i hlt hpj hpi

theorem filter_eq_singleton {a : ℕ} (ha : InA x N k lam a) (i : Fin k) :
    a.primeFactors.filter (fun p => p ∈ markSet x N k lam i) = {pr x N k lam a i} := by
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (ha.2.2 i)
  rw [hy]
  simp [pr, hy]

theorem pr_mem_primeFactors {a : ℕ} (ha : InA x N k lam a) (i : Fin k) :
    pr x N k lam a i ∈ a.primeFactors := by
  have h := filter_eq_singleton ha i
  have : pr x N k lam a i ∈ a.primeFactors.filter (fun p => p ∈ markSet x N k lam i) := by
    rw [h]; exact Finset.mem_singleton_self _
  exact (Finset.mem_filter.mp this).1

theorem pr_mem_markSet {a : ℕ} (ha : InA x N k lam a) (i : Fin k) :
    pr x N k lam a i ∈ markSet x N k lam i := by
  have h := filter_eq_singleton ha i
  have : pr x N k lam a i ∈ a.primeFactors.filter (fun p => p ∈ markSet x N k lam i) := by
    rw [h]; exact Finset.mem_singleton_self _
  exact (Finset.mem_filter.mp this).2

theorem pr_injective (h : Adm k lam) {a : ℕ} (ha : InA x N k lam a) :
    Function.Injective (pr x N k lam a) := by
  intro i j hij
  by_contra hne
  have h1 := pr_mem_markSet ha i
  have h2 := pr_mem_markSet ha j
  rw [hij] at h1
  exact Finset.disjoint_left.mp (markSet_disjoint (x := x) (N := N) h hne) h1 h2

theorem primeFactors_eq_image (h : Adm k lam) {a : ℕ} (ha : InA x N k lam a) :
    a.primeFactors = Finset.univ.image (pr x N k lam a) := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro p hp
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
    exact pr_mem_primeFactors ha i
  · rw [ha.2.1, Finset.card_image_of_injective _ (pr_injective h ha), Finset.card_univ,
      Fintype.card_fin]

theorem eq_prod_pr (h : Adm k lam) {a : ℕ} (ha : InA x N k lam a) :
    a = ∏ i : Fin k, pr x N k lam a i := by
  have h1 := Nat.prod_primeFactors_of_squarefree ha.1
  rw [primeFactors_eq_image h ha,
    Finset.prod_image (fun i _ j _ hij => pr_injective h ha hij)] at h1
  exact h1.symm

theorem prVec_injOn (h : Adm k lam) :
    Set.InjOn (fun a => fun i : Fin k => pr x N k lam a i) {a | InA x N k lam a} := by
  intro a ha b hb hab
  have hab' : ∀ i, pr x N k lam a i = pr x N k lam b i := fun i => congrFun hab i
  rw [eq_prod_pr h ha, eq_prod_pr h hb]
  exact Finset.prod_congr rfl (fun i _ => hab' i)

theorem sum_prod_le (h : Adm k lam) (S : Finset ℕ) (hS : ∀ a ∈ S, InA x N k lam a)
    (g : Fin k → ℕ → ℝ) (hg : ∀ i p, 0 ≤ g i p) :
    ∑ a ∈ S, ∏ i : Fin k, g i (pr x N k lam a i) ≤
      ∏ i : Fin k, ∑ p ∈ markSet x N k lam i, g i p := by
  rw [Finset.prod_univ_sum]
  have hinj : Set.InjOn (fun a => fun i : Fin k => pr x N k lam a i) (S : Set ℕ) :=
    fun a ha b hb hab => prVec_injOn h (hS a ha) (hS b hb) hab
  rw [← Finset.sum_image (f := fun y : Fin k → ℕ => ∏ i : Fin k, g i (y i)) hinj]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro y hy
    obtain ⟨a, haS, rfl⟩ := Finset.mem_image.mp hy
    rw [Fintype.mem_piFinset]
    intro i
    exact pr_mem_markSet (hS a haS) i
  · intro y _ _
    exact Finset.prod_nonneg (fun i _ => hg i (y i))

/-- `∑_{a ∈ S} 1/a ≤ V`. -/
theorem sum_inv_le_V (h : Adm k lam) (S : Finset ℕ) (hS : ∀ a ∈ S, InA x N k lam a) :
    ∑ a ∈ S, (1 : ℝ) / (a : ℝ) ≤ Vmass x N k lam := by
  have e : ∀ a ∈ S, (1 : ℝ) / (a : ℝ) = ∏ i : Fin k, (1 : ℝ) / (pr x N k lam a i : ℝ) := by
    intro a ha
    conv_lhs => rw [eq_prod_pr h (hS a ha)]
    push_cast
    rw [Finset.prod_div_distrib, Finset.prod_const_one]
  rw [Finset.sum_congr rfl e]
  exact sum_prod_le h S hS (fun _ p => (1 : ℝ) / (p : ℝ)) (fun _ p => by positivity)

/-- Every prime factor of `a ∈ A` is at most `exp (2 lam k)`. -/
theorem primeFactor_le (h : Adm k lam) {a : ℕ} (ha : InA x N k lam a) {p : ℕ}
    (hp : p ∈ a.primeFactors) : (p : ℝ) ≤ Real.exp (2 * lam k) := by
  rw [primeFactors_eq_image h ha] at hp
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
  have hm := pr_mem_markSet ha i
  simp only [markSet, Finset.mem_filter] at hm
  refine le_trans hm.2.2.2 (Real.exp_le_exp.mpr ?_)
  have := lam_le_top h ((i : ℕ) + 1) (by omega) (by omega)
  linarith

/-- `a ≤ exp (2 ∑_i lam (i+1))`. -/
theorem le_exp_Lam (h : Adm k lam) {a : ℕ} (ha : InA x N k lam a) :
    (a : ℝ) ≤ Real.exp (2 * ∑ i : Fin k, lam ((i : ℕ) + 1)) := by
  conv_lhs => rw [eq_prod_pr h ha]
  push_cast
  rw [Finset.mul_sum, Real.exp_sum]
  apply Finset.prod_le_prod₀ (fun i _ => by positivity)
  intro i _
  have hm := pr_mem_markSet ha i
  simp only [markSet, Finset.mem_filter] at hm
  exact hm.2.2.2

/-- `a ≤ exp (2 k lam k)`. -/
theorem le_exp_top (h : Adm k lam) {a : ℕ} (ha : InA x N k lam a) :
    (a : ℝ) ≤ Real.exp (2 * (k : ℝ) * lam k) := by
  refine le_trans (le_exp_Lam h ha) (Real.exp_le_exp.mpr ?_)
  have hs : ∑ i : Fin k, lam ((i : ℕ) + 1) ≤ ∑ _i : Fin k, lam k :=
    Finset.sum_le_sum (fun i _ => lam_le_top h ((i : ℕ) + 1) (by omega) (by omega))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  linarith

/-- Coprimality of a rough `m` with `a ∈ A`, when `exp (2 lam k) < minFac m`. -/
theorem coprime_of_rough (h : Adm k lam) {a : ℕ} (ha : InA x N k lam a) {m : ℕ}
    (hm : Real.exp (2 * lam k) < (m.minFac : ℝ)) : Nat.Coprime m a := by
  apply Nat.coprime_of_dvd
  intro p hp hpm hpa
  have hpf : p ∈ a.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpa, ha.1.ne_zero⟩
  have h1 := primeFactor_le h ha hpf
  have h2 : m.minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le hpm
  have h3 : (m.minFac : ℝ) ≤ p := by exact_mod_cast h2
  linarith

end KcShiftTII.F
