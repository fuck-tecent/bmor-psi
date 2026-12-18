import Conjectures.Goldbach.GmxRoughFifthMass.FiniteCert
import Conjectures.Goldbach.GmxRoughFifthMass.SieveGrid
import Conjectures.Goldbach.GmxRoughFifthMass.TailAnalytic
import Conjectures.Goldbach.ExplicitPsiSubTheta

/-! Exact reduction to two lower bounds for sifted weighted mass. -/
noncomputable section
namespace Conjectures.Goldbach.GmxRoughFifthMass
open Finset Real
open ArithmeticFunction (vonMangoldt vonMangoldt_apply_prime vonMangoldt_nonneg)

def hits (n : ℕ) := (Icc 2 (n-2)).filter (fun p => p.Prime ∧ n < (n-p).minFac^5)

/-- Keep the endpoint b=n-1 during the sieve. A unit has no prime divisor. -/
def sifted (n : ℕ) := (Ico 1 n).filter
    (fun b => n < b.minFac^5 ∧ (n-b = 1 ∨ n < (n-b).minFac^5))

def mass (n : ℕ) := ∑ b ∈ sifted n, vonMangoldt b * W ((b:ℝ)/n)
def ratio (n : ℕ) := mass n / n

lemma sifted_subset (n : ℕ) : sifted n ⊆ Icc 1 n := by
  intro b hb
  obtain ⟨h,_⟩ := mem_filter.mp hb
  exact mem_Icc.mpr ⟨(mem_Ico.mp h).1,(mem_Ico.mp h).2.le⟩

lemma sifted_primes (n : ℕ) :
    ((sifted n).filter Nat.Prime).card ≤ (hits n).card + 1 := by
  have sub : (sifted n).filter Nat.Prime ⊆ insert (n-1) (hits n) := by
    intro b hb
    obtain ⟨h,hp⟩ := mem_filter.mp hb
    obtain ⟨hh,_,hc⟩ := mem_filter.mp h
    obtain ⟨_,hu⟩ := mem_Ico.mp hh
    rw [mem_insert]
    by_cases he : n-b = 1
    · exact Or.inl (by omega)
    · exact Or.inr (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le, by omega⟩,hp,hc.resolve_left he⟩)
  exact (card_le_card sub).trans (card_insert_le _ _)

lemma prime_sum (n : ℕ) : (∑ b ∈ (sifted n).filter Nat.Prime, vonMangoldt b) ≤
    ((hits n).card + 1 : ℝ) * Real.log n := by
  calc
    _ ≤ ∑ _b ∈ (sifted n).filter Nat.Prime, Real.log n := by
      apply sum_le_sum
      intro b hb
      obtain ⟨h,hp⟩ := mem_filter.mp hb
      rw [vonMangoldt_apply_prime hp]
      have hu := (mem_Icc.mp (sifted_subset n h)).2
      exact Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hu)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (Real.log_natCast_nonneg _)
      exact_mod_cast sifted_primes n

lemma powers_sum (n : ℕ) (hn : 2 ≤ n) :
    (∑ b ∈ (sifted n).filter (fun b => ¬b.Prime), vonMangoldt b) ≤
      Real.log 4 * Real.sqrt n + 2*(n:ℝ)^(1/3:ℝ)*Real.log n := by
  have h := (Conjectures.Goldbach.ExplicitPsiSubTheta n (by exact_mod_cast hn)).2
  simp only [Nat.floor_natCast] at h
  have hp : (∑ p ∈ (Icc 1 n).filter Nat.Prime, Real.log p) =
      ∑ p ∈ (Icc 1 n).filter Nat.Prime, vonMangoldt p := by
    apply sum_congr rfl
    intro p h
    exact (vonMangoldt_apply_prime (mem_filter.mp h).2).symm
  rw [hp, ← sum_filter_add_sum_filter_not (Icc 1 n) Nat.Prime (fun b => vonMangoldt b), add_sub_cancel_left] at h
  exact le_trans (sum_le_sum_of_subset_of_nonneg
    (filter_subset_filter _ (sifted_subset n)) (fun _ _ _ => vonMangoldt_nonneg)) h

lemma loss_rescale {x : ℝ} (hx : 0 < x) :
    log x + log 4*√x + 2*x^(1/3:ℝ)*log x ≤ x * loss (log x) := by
  have h4 : log 4 ≤ 1387/1000 := by
    rw [show (4:ℝ) = 2^2 by norm_num, log_pow]
    push_cast
    linarith [log_two_lt_d9]
  have h1 : x * exp (-(log x/2)) = √x := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx]
    conv_lhs => lhs; rw [← Real.exp_log hx]
    rw [← exp_add]
    congr 1
    ring
  have h2 : x * exp (-(log x/6)) * exp (-(log x/2)) = x^(1/3:ℝ) := by
    rw [Real.rpow_def_of_pos hx]
    conv_lhs => lhs; lhs; rw [← Real.exp_log hx]
    rw [← exp_add, ← exp_add]
    congr 1
    ring
  have h3 : x * exp (-log x) = 1 := by rw [exp_neg, exp_log hx, mul_inv_cancel₀ hx.ne']
  calc
    _ ≤ log x + 1387/1000*√x + 2*x^(1/3:ℝ)*log x := by gcongr
    _ = _ := by
      rw [← h1, ← h2]
      unfold loss
      linear_combination -(log x) * h3

theorem mass_upper {n : ℕ} (hn : 2 ≤ n) :
    mass n ≤ ((hits n).card * log (n:ℝ) + n * loss (log (n:ℝ))) * (61/50) := by
  have hx : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  calc
    _ ≤ ∑ b ∈ sifted n, vonMangoldt b * (61/50) := by
      apply sum_le_sum
      intro b hb
      apply mul_le_mul_of_nonneg_left _ vonMangoldt_nonneg
      apply W_le
      have h := (mem_Icc.mp (sifted_subset n hb)).2
      exact ⟨by positivity,(div_le_one hx).mpr (by exact_mod_cast h)⟩
    _ ≤ _ := by
      rw [← sum_mul, ← sum_filter_add_sum_filter_not (sifted n) Nat.Prime
        (fun b => vonMangoldt b)]
      apply mul_le_mul_of_nonneg_right _ (by norm_num)
      linarith only [prime_sum n,powers_sum n hn,loss_rescale hx]

theorem coefficient_le {n : ℕ} (hn : 2 ≤ n) :
    n * coefficient (log n) (ratio n) ≤ (hits n).card * log (n:ℝ)^2 := by
  have hx : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h := mass_upper hn
  unfold coefficient ratio
  field_simp
  have hm := mul_le_mul_of_nonneg_right h (Real.log_natCast_nonneg n)
  linarith only [hm]

def Moderate : Prop := ∀ n : ℕ, 442414 < n → Even n → log (n:ℝ) < 800 →
  Grid.MassBound Grid.table (log n) (ratio n)
def Asymptotic : Prop := ∀ n : ℕ, 442414 < n → Even n → 800 ≤ log (n:ℝ) →
  Tail.residual (log n) (756/1000) ≤ ratio n

/-- The two remaining hypotheses are explicit inequalities for the same sum. -/
theorem reduction (hm : Moderate) (ht : Asymptotic) :
    ∀ n : ℕ, 10000 ≤ n → Even n →
      let S := (Finset.Icc 2 (n - 2)).filter (fun p => Nat.Prime p ∧ n < (Nat.minFac (n - p)) ^ 5)
      2 * n ≤ S.card * (Nat.log 2 n) ^ 2 := by
  intro n hn he
  by_cases hc : n ≤ 442414
  · exact Finite.finite_lower n hn hc he
  have h := lt_of_not_ge hc
  have hL := log_cut h
  have hr : required (log n) ≤ coefficient (log n) (ratio n) := by
    rcases lt_or_ge (log (n:ℝ)) 800 with hu|hu
    · exact le_trans (le_add_of_nonneg_right (by norm_num)) (Grid.interval_bound hL hu (hm n h he hu))
    · exact le_trans (le_add_of_nonneg_right (by norm_num)) (Tail.tail_bound hu le_rfl (ht n h he hu))
  exact convert_mass (m := (hits n).card) hn hL
    ((mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg n)).trans (coefficient_le (by omega)))

end Conjectures.Goldbach.GmxRoughFifthMass
