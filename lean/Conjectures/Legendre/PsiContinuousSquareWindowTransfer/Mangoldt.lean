import Conjectures.Legendre.PsiContinuousSquareWindowTransfer.Short
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

noncomputable section
namespace WindowSieve
open Finset Filter Real
open ArithmeticFunction hiding log
open scoped Classical

def ψ (x : ℝ) := ∑ j ∈ Icc 1 ⌊x⌋₊, vonMangoldt j
def deficit (x : ℝ) := ψ (x+2*√x) - ψ x - 2*√x

def leak (n : ℕ) := ((Ioc (n^2) (n^2+2*n)).filter (fun m => ¬ m.Prime))
def E (M : ℕ) := (Ico M (2*M)).filter fun n =>
  ∀ p ∈ Ioc (n^2) (n^2+2*n), ¬ Nat.Prime p

lemma memE {n M : ℕ} : n ∈ E M ↔ n ∈ Ico M (2*M) ∧
    ∀ p ∈ Ioc (n^2) (n^2+2*n), ¬ Nat.Prime p := by
  simp only [E,mem_filter]

def Pollution : Prop := ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n →
    (∑ m ∈ leak n, vonMangoldt m) ≤ C * log (n+1 : ℝ) * log (log (n+1 : ℝ))

lemma unionV (s t : Finset ℕ) :
    (∑ p ∈ s ∪ t, vonMangoldt p) ≤ (∑ p ∈ s, vonMangoldt p) + ∑ p ∈ t, vonMangoldt p := by
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => vonMangoldt_nonneg)

lemma cover {n M B : ℕ} (hn : n ∈ E M) (hb : B ≤ (n+1)^2 + 2*(n+1)) :
    Ioc (n^2) B ⊆ leak n ∪ leak (n+1) ∪ {(n+1)^2} ∪
      (Ioc (n^2+2*n) B).filter Nat.Prime := by
  intro p hp
  obtain ⟨h1,h2⟩ := mem_Ioc.mp hp
  simp only [mem_union,leak,mem_filter,mem_Ioc,mem_singleton]
  by_cases h : p ≤ n^2+2*n
  · exact Or.inl (Or.inl (Or.inl ⟨⟨h1,h⟩,(memE.mp hn).2 p (mem_Ioc.mpr ⟨h1,h⟩)⟩))
  by_cases pp : p.Prime
  · exact Or.inr ⟨⟨lt_of_not_ge h,h2⟩,pp⟩
  have he : (n+1)^2 = n^2+2*n+1 := by ring
  by_cases hs : p = (n+1)^2
  · exact Or.inl (Or.inr hs)
  exact Or.inl (Or.inl (Or.inr ⟨⟨by omega,h2.trans hb⟩,pp⟩))

lemma subtotal {x : ℝ} {n M B : ℕ} (hx : (n:ℝ)^2 ≤ x) (hn : n ∈ E M)
    (hb : B ≤ (n+1)^2+2*(n+1)) (he : ⌊x+2*√x⌋₊ = B) :
    ψ (x+2*√x)-ψ x ≤ (∑ p ∈ leak n, vonMangoldt p) + (∑ p ∈ leak (n+1), vonMangoldt p) +
      vonMangoldt ((n+1)^2) + ∑ p ∈ (Ioc (n^2+2*n) B).filter Nat.Prime, log p := by
  let P := (Ioc (n^2+2*n) B).filter Nat.Prime
  let A := leak n ∪ leak (n+1)
  let C := A ∪ {(n+1)^2}
  have h : Icc 1 B ⊆ Icc 1 ⌊x⌋₊ ∪ (C ∪ P) := by
    intro p hp
    obtain ⟨h1,h2⟩ := mem_Icc.mp hp
    rcases le_or_gt p (n^2) with hl|hl
    · exact mem_union_left _ (mem_Icc.mpr ⟨h1,Nat.le_floor
        (le_trans (by exact_mod_cast hl : (p:ℝ) ≤ (n:ℝ)^2) hx)⟩)
    · exact mem_union_right _ (cover hn hb (mem_Ioc.mpr ⟨hl,h2⟩))
  have h0 := sum_le_sum_of_subset_of_nonneg (f := fun m => vonMangoldt m) h
    (fun _ _ _ => vonMangoldt_nonneg)
  have h1 := unionV (Icc 1 ⌊x⌋₊) (C ∪ P)
  have h2 := unionV C P
  have h3 := unionV A {(n+1)^2}
  rw [sum_singleton] at h3
  have h4 := unionV (leak n) (leak (n+1))
  have h5 : (∑ p ∈ P, vonMangoldt p) = ∑ p ∈ P, log p :=
    sum_congr rfl fun _ h => vonMangoldt_apply_prime (mem_filter.mp h).2
  unfold ψ
  rw [he]
  unfold C A P at *
  linarith only [h0,h1,h2,h3,h4,h5]

lemma leakBound (h : Pollution) :
    ∀ᶠ M : ℕ in atTop, ∀ n : ℕ, M ≤ n → n ≤ 2*M →
      (∑ p ∈ leak n, vonMangoldt p) + vonMangoldt (n^2) ≤ (M:ℝ)/4 := by
  obtain ⟨C,hc,hC⟩ := h
  have ht : Tendsto (fun M : ℕ => (log M)^2 / (M:ℝ)) atTop (nhds 0) :=
    isLittleO_pow_log_id_atTop.tendsto_div_nhds_zero.comp castTop
  filter_upwards [eventually_ge_atTop 4,logTop.eventually (eventually_ge_atTop 1),
    ht.eventually (gt_mem_nhds (show (0:ℝ) < 1/(16*(C+1)) by positivity))]
    with M hm hl ht'
  intro n h1 h2
  have hm' : (4:ℝ) ≤ M := by exact_mod_cast hm
  have hm0 : (0:ℝ) < M := by linarith
  have hn : (M:ℝ) ≤ n := by exact_mod_cast h1
  have hn' : (n:ℝ) ≤ 2*M := by exact_mod_cast h2
  have hu := log_le_log (show (0:ℝ) < n+1 by positivity)
    (show (n:ℝ)+1 ≤ (M:ℝ)^2 by nlinarith)
  rw [log_pow] at hu
  push_cast at hu
  have hpos := log_pos (show (1:ℝ) < n+1 by linarith)
  have h3 := hC n (by omega)
  have h4 := log_le_sub_one_of_pos hpos
  have h5 := mul_le_mul_of_nonneg_left h4 (mul_pos hc hpos).le
  have h6 := mul_self_le_mul_self hpos.le hu
  have h7 := log_le_log (show (0:ℝ) < n by linarith) (show (n:ℝ) ≤ n+1 by linarith)
  have h8 := vonMangoldt_le_log (n := n^2)
  rw [Nat.cast_pow,log_pow] at h8
  push_cast at h8
  rw [div_lt_div_iff₀ hm0 (by positivity)] at ht'
  have hl' : 1 ≤ log M := hl
  nlinarith [mul_le_mul_of_nonneg_left h6 hc.le,mul_pos hc hpos]

end WindowSieve
