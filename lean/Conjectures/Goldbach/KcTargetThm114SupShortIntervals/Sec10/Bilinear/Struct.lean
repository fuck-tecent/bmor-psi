import Mathlib
import Conjectures.Goldbach.KcTargetThm26BilinearV2.Defs
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Defs

/-! Block (b), KTb: the structure of the set `A` of products of one mark from each interval.
For an admissible family (`lam 1 > 0`, `7 lam i ≤ lam (i+1)`) the mark sets are pairwise
disjoint, every `a ∈ A` is the product of its marks `pr a i ∈ P i`, and `a ↦ (pr a i)_i` is
injective.  Consequences: `∑_{a ∈ A} ∏_i g_i (pr a i) ≤ ∏_i ∑_{p ∈ P_i} g_i p`, hence
`∑_{a ∈ A} 1/a ≤ V`, `∑_{a ∈ A} ϖ(a) ≤ 1`, `a ≤ exp (2 Λ)` and `#A ≤ exp (2 Λ)`. -/

namespace KcSec10.Bil

open Finset
open Classical

variable {N k : ℕ} {lam : ℕ → ℝ}

/-- The mark of `a` in the `i`-th interval (the unique prime factor of `a` in `P i`). -/
noncomputable def pr (N k : ℕ) (lam : ℕ → ℝ) (a : ℕ) (i : Fin k) : ℕ :=
  ∑ p ∈ a.primeFactors.filter (fun p => p ∈ KcThm26.markSet N k lam i), p

/-- Admissibility used here: `lam 1 > 0` and the growth `7 lam i ≤ lam (i+1)`. -/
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

theorem markSet_disjoint (h : Adm k lam) {i j : Fin k} (hij : i ≠ j) :
    Disjoint (KcThm26.markSet N k lam i) (KcThm26.markSet N k lam j) := by
  rw [Finset.disjoint_left]
  intro p hpi hpj
  simp only [KcThm26.markSet, Finset.mem_filter] at hpi hpj
  have key : ∀ i j : Fin k, (i : ℕ) < j → p ∈ KcThm26.markSet N k lam i →
      p ∈ KcThm26.markSet N k lam j → False := by
    intro i j hlt hi hj
    simp only [KcThm26.markSet, Finset.mem_filter] at hi hj
    have hm := lam_mono h ((i : ℕ) + 1) ((j : ℕ) + 1) (by omega) (by omega) (by omega)
    have hp := lam_pos h ((i : ℕ) + 1) (by omega) (by omega)
    have h1 : Real.exp (2 * lam ((i : ℕ) + 1)) < Real.exp (lam ((j : ℕ) + 1)) :=
      Real.exp_lt_exp.mpr (by linarith)
    linarith [hi.2.2.2.2, hj.2.2.2.1]
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
  · exact key i j hlt (by simp [KcThm26.markSet, hpi]) (by simp [KcThm26.markSet, hpj])
  · exact key j i hlt (by simp [KcThm26.markSet, hpj]) (by simp [KcThm26.markSet, hpi])

theorem filter_eq_singleton {a : ℕ} (ha : KcThm26.InA N k lam a) (i : Fin k) :
    a.primeFactors.filter (fun p => p ∈ KcThm26.markSet N k lam i) = {pr N k lam a i} := by
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (ha.2.2 i)
  rw [hx]
  simp [pr, hx]

theorem pr_mem_primeFactors {a : ℕ} (ha : KcThm26.InA N k lam a) (i : Fin k) :
    pr N k lam a i ∈ a.primeFactors := by
  have h := filter_eq_singleton ha i
  have : pr N k lam a i ∈ a.primeFactors.filter (fun p => p ∈ KcThm26.markSet N k lam i) := by
    rw [h]; exact Finset.mem_singleton_self _
  exact (Finset.mem_filter.mp this).1

theorem pr_mem_markSet {a : ℕ} (ha : KcThm26.InA N k lam a) (i : Fin k) :
    pr N k lam a i ∈ KcThm26.markSet N k lam i := by
  have h := filter_eq_singleton ha i
  have : pr N k lam a i ∈ a.primeFactors.filter (fun p => p ∈ KcThm26.markSet N k lam i) := by
    rw [h]; exact Finset.mem_singleton_self _
  exact (Finset.mem_filter.mp this).2

theorem pr_injective (h : Adm k lam) {a : ℕ} (ha : KcThm26.InA N k lam a) :
    Function.Injective (pr N k lam a) := by
  intro i j hij
  by_contra hne
  have h1 := pr_mem_markSet ha i
  have h2 := pr_mem_markSet ha j
  rw [hij] at h1
  exact Finset.disjoint_left.mp (markSet_disjoint (N := N) h hne) h1 h2

theorem primeFactors_eq_image (h : Adm k lam) {a : ℕ} (ha : KcThm26.InA N k lam a) :
    a.primeFactors = Finset.univ.image (pr N k lam a) := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro p hp
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
    exact pr_mem_primeFactors ha i
  · rw [ha.2.1, Finset.card_image_of_injective _ (pr_injective h ha), Finset.card_univ,
      Fintype.card_fin]

theorem eq_prod_pr (h : Adm k lam) {a : ℕ} (ha : KcThm26.InA N k lam a) :
    a = ∏ i : Fin k, pr N k lam a i := by
  have h1 := Nat.prod_primeFactors_of_squarefree ha.1
  rw [primeFactors_eq_image h ha, Finset.prod_image (fun i _ j _ hij => pr_injective h ha hij)] at h1
  exact h1.symm

theorem prVec_injOn (h : Adm k lam) :
    Set.InjOn (fun a => fun i : Fin k => pr N k lam a i) {a | KcThm26.InA N k lam a} := by
  intro a ha b hb hab
  have hab' : ∀ i, pr N k lam a i = pr N k lam b i := fun i => congrFun hab i
  rw [eq_prod_pr h ha, eq_prod_pr h hb]
  exact Finset.prod_congr rfl (fun i _ => hab' i)

/-- The basic inequality: a sum over `A` of a product weight is at most the product of the
sums over the mark sets. -/
theorem sum_prod_le (h : Adm k lam) (S : Finset ℕ) (hS : ∀ a ∈ S, KcThm26.InA N k lam a)
    (g : Fin k → ℕ → ℝ) (hg : ∀ i p, 0 ≤ g i p) :
    ∑ a ∈ S, ∏ i : Fin k, g i (pr N k lam a i) ≤
      ∏ i : Fin k, ∑ p ∈ KcThm26.markSet N k lam i, g i p := by
  rw [Finset.prod_univ_sum]
  have hinj : Set.InjOn (fun a => fun i : Fin k => pr N k lam a i) (S : Set ℕ) :=
    fun a ha b hb hab => prVec_injOn h (hS a ha) (hS b hb) hab
  rw [← Finset.sum_image (f := fun x : Fin k → ℕ => ∏ i : Fin k, g i (x i)) hinj]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro x hx
    obtain ⟨a, haS, rfl⟩ := Finset.mem_image.mp hx
    rw [Fintype.mem_piFinset]
    intro i
    exact pr_mem_markSet (hS a haS) i
  · intro x _ _
    exact Finset.prod_nonneg (fun i _ => hg i (x i))

theorem pr_pos {a : ℕ} (ha : KcThm26.InA N k lam a) (i : Fin k) : 0 < pr N k lam a i :=
  (Nat.prime_of_mem_primeFactors (pr_mem_primeFactors ha i)).pos

/-- `∑_{a ∈ S} 1/a ≤ V`. -/
theorem sum_inv_le_V (h : Adm k lam) (S : Finset ℕ) (hS : ∀ a ∈ S, KcThm26.InA N k lam a) :
    ∑ a ∈ S, (1 : ℝ) / (a : ℝ) ≤ KcThm26.Vmass N k lam := by
  have e : ∀ a ∈ S, (1 : ℝ) / (a : ℝ) = ∏ i : Fin k, (1 : ℝ) / (pr N k lam a i : ℝ) := by
    intro a ha
    conv_lhs => rw [eq_prod_pr h (hS a ha)]
    push_cast
    rw [Finset.prod_div_distrib, Finset.prod_const_one]
  rw [Finset.sum_congr rfl e]
  exact sum_prod_le h S hS (fun _ p => (1 : ℝ) / (p : ℝ)) (fun _ p => by positivity)

/-- `ϖ(a) = ∏_i 1/(V_i (pr a i + 1))`. -/
theorem varpi_eq (h : Adm k lam) {a : ℕ} (ha : KcThm26.InA N k lam a) :
    KcThm114.varpi N k lam a = ∏ i : Fin k,
      (1 : ℝ) / ((∑ ℓ ∈ KcThm26.markSet N k lam i, (1 : ℝ) / (ℓ : ℝ)) *
        ((pr N k lam a i : ℝ) + 1)) := by
  unfold KcThm114.varpi
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [filter_eq_singleton ha i, Finset.prod_singleton]

/-- `∑_{a ∈ S} ϖ(a) ≤ 1` when all `V_i > 0`. -/
theorem sum_varpi_le_one (h : Adm k lam) (S : Finset ℕ) (hS : ∀ a ∈ S, KcThm26.InA N k lam a)
    (hV : ∀ i : Fin k, 0 < ∑ ℓ ∈ KcThm26.markSet N k lam i, (1 : ℝ) / (ℓ : ℝ)) :
    ∑ a ∈ S, KcThm114.varpi N k lam a ≤ 1 := by
  rw [Finset.sum_congr rfl (fun a ha => varpi_eq h (hS a ha))]
  refine (sum_prod_le h S hS (fun i p => (1 : ℝ) / ((∑ ℓ ∈ KcThm26.markSet N k lam i,
    (1 : ℝ) / (ℓ : ℝ)) * ((p : ℝ) + 1))) (fun i p => by have := hV i; positivity)).trans ?_
  apply Finset.prod_le_one₀ (fun i _ => Finset.sum_nonneg (fun p _ => by have := hV i; positivity))
  intro i _
  have hVi := hV i
  calc ∑ p ∈ KcThm26.markSet N k lam i, (1 : ℝ) / ((∑ ℓ ∈ KcThm26.markSet N k lam i,
        (1 : ℝ) / (ℓ : ℝ)) * ((p : ℝ) + 1))
      ≤ ∑ p ∈ KcThm26.markSet N k lam i, (1 / (p : ℝ)) /
          (∑ ℓ ∈ KcThm26.markSet N k lam i, (1 : ℝ) / (ℓ : ℝ)) := by
        apply Finset.sum_le_sum
        intro p hp
        have hp0 : (0 : ℝ) < p := by
          have := (Finset.mem_filter.mp hp).2.1.pos
          exact_mod_cast this
        rw [div_div, one_div_le_one_div (by positivity) (by positivity)]
        nlinarith
    _ = 1 := by rw [← Finset.sum_div, div_self hVi.ne']

/-- Each mark is at most `exp (2 lam (i+1))`, so `a ≤ exp (2 ∑_i lam (i+1))`. -/
theorem le_exp_Lam (h : Adm k lam) {a : ℕ} (ha : KcThm26.InA N k lam a) :
    (a : ℝ) ≤ Real.exp (2 * ∑ i : Fin k, lam ((i : ℕ) + 1)) := by
  conv_lhs => rw [eq_prod_pr h ha]
  push_cast
  rw [Finset.mul_sum, Real.exp_sum]
  apply Finset.prod_le_prod₀ (fun i _ => by positivity)
  intro i _
  exact (Finset.mem_filter.mp (pr_mem_markSet ha i)).2.2.2.2

/-- `a ≥ 2` when `k ≥ 1`. -/
theorem two_le (hk : 1 ≤ k) {a : ℕ} (ha : KcThm26.InA N k lam a) : 2 ≤ a := by
  have h1 : a.primeFactors.Nonempty := by
    rw [← Finset.card_pos, ha.2.1]; omega
  obtain ⟨p, hp⟩ := h1
  have hpa := Nat.dvd_of_mem_primeFactors hp
  have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
  have ha0 : a ≠ 0 := ha.1.ne_zero
  exact le_trans hp2 (Nat.le_of_dvd (Nat.pos_of_ne_zero ha0) hpa)

/-- The marks avoid `N`, so every `a ∈ A` is prime to `N`. -/
theorem coprime_N (h : Adm k lam) {a : ℕ} (ha : KcThm26.InA N k lam a) : Nat.Coprime a N := by
  rw [Nat.coprime_comm]
  apply Nat.coprime_of_dvd
  intro p hp hpN hpa
  have hpf : p ∈ a.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpa, ha.1.ne_zero⟩
  rw [primeFactors_eq_image h ha] at hpf
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hpf
  exact (Finset.mem_filter.mp (pr_mem_markSet ha i)).2.2.1 hpN

end KcSec10.Bil
