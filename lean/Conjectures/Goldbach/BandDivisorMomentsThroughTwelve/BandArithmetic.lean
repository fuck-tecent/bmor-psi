import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError

/-!
Weighted prime counts and distinct prime subsets for the band divisor moments.
The analytic input is the public Goldbach progression estimate under
Levent Alpöge's Dirichlet GRH theorem from Main.
-/

namespace BandMoments
open Finset Filter ArithmeticFunction
noncomputable section

def band (N : ℕ) : Finset ℕ :=
  (Nat.primesLE N).filter fun r => ¬ r ∣ N ∧ N ≤ r^42 ∧ r^24 ≤ N

def hits (N p : ℕ) : Finset ℕ :=
  (N-p).primeFactors.filter fun r => ¬ r ∣ N ∧ N ≤ r^42 ∧ r^24 ≤ N

def block (N : ℕ) := (Ioc (N/4) (2*(N/4))).filter Nat.Prime

def theta (N q X : ℕ) : ℝ :=
  ∑ p ∈ (Ioc 0 X).filter Nat.Prime with p % q = N % q, Real.log p

def interval (N q : ℕ) : ℝ :=
  ∑ p ∈ block N with p % q = N % q, Real.log p

def modOf (A : Finset ℕ) : ℕ := ∏ r ∈ A, r

def weight (r : ℕ) : ℝ := (r.totient : ℝ)⁻¹

def elem (S : Finset ℕ) (j : ℕ) : ℝ :=
  ∑ A ∈ S.powersetCard j, ∏ r ∈ A, weight r

def moment (N j : ℕ) : ℝ :=
  ∑ p ∈ block N, Real.log p * (((hits N p).card.choose j : ℕ) : ℝ)

theorem mem_band {N r : ℕ} :
    r ∈ band N ↔ r.Prime ∧ ¬ r ∣ N ∧ N ≤ r^42 ∧ r^24 ≤ N := by
  rw [band, mem_filter, Nat.mem_primesLE]
  constructor
  · exact fun h => ⟨h.1.2, h.2⟩
  · exact fun h => ⟨⟨(Nat.le_self_pow (by decide : 24 ≠ 0) r).trans h.2.2.2, h.1⟩, h.2⟩

private theorem nonprime_sum (X : ℕ) :
    (∑ p ∈ Ioc 0 X with ¬p.Prime, vonMangoldt p) =
      Chebyshev.psi (X : ℝ) - Chebyshev.theta X := by
  rw [Chebyshev.psi, Chebyshev.theta, Nat.floor_natCast, eq_sub_iff_add_eq, add_comm]
  convert sum_filter_add_sum_filter_not (Ioc 0 X) Nat.Prime vonMangoldt using 2
  exact sum_congr rfl fun p hp => (vonMangoldt_apply_prime (mem_filter.mp hp).2).symm

private theorem remove_powers (N q X : ℕ) (hX : 2 ≤ X) :
    |theta N q X -
      ∑ n ∈ range (X+1) with n % q = N % q, vonMangoldt n| ≤
      2 * Real.sqrt X * Real.log X := by
  let S := (Ioc 0 X).filter fun n => n % q = N % q
  have h0 : (∑ n ∈ range (X+1) with n % q = N % q, vonMangoldt n) =
      ∑ n ∈ S, vonMangoldt n := by
    symm
    apply sum_subset
    · intro n hn
      simp only [S, mem_filter, mem_Ioc, mem_range] at hn ⊢
      exact ⟨by omega, hn.2⟩
    · intro n hn h
      simp only [S, mem_filter, mem_Ioc, mem_range] at hn h
      have : n = 0 := by by_contra hx; exact h ⟨⟨by omega, by omega⟩, hn.2⟩
      simp [this]
  have ht : theta N q X = ∑ n ∈ S with n.Prime, vonMangoldt n := by
    unfold theta S
    rw [filter_filter, filter_filter]
    refine sum_congr ?_ fun p hp => (vonMangoldt_apply_prime (mem_filter.mp hp).2.2).symm
    ext; simp only [mem_filter, and_comm]
  rw [h0, ht, abs_sub_comm, ← sum_filter_add_sum_filter_not S Nat.Prime vonMangoldt, add_sub_cancel_left,
    abs_of_nonneg (sum_nonneg (fun _ _ => vonMangoldt_nonneg))]
  refine le_trans (b := ∑ n ∈ Ioc 0 X with ¬ n.Prime, vonMangoldt n) ?_ ?_
  · apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => vonMangoldt_nonneg)
    exact fun n hn => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hn).1).1, (mem_filter.mp hn).2⟩
  · rw [nonprime_sum]
    exact Chebyshev.psi_sub_theta_le (by exact_mod_cast (show 1 ≤ X by omega))

private theorem interval_eq (N q : ℕ) :
    interval N q = theta N q (2*(N/4)) - theta N q (N/4) := by
  let f := fun p : ℕ => if p.Prime ∧ p % q = N % q then Real.log (p:ℝ) else 0
  unfold interval block theta
  simp only [filter_filter, sum_filter]
  change (∑ p ∈ Ioc (N/4) (2*(N/4)), f p) =
    (∑ p ∈ Ioc 0 (2*(N/4)), f p) - ∑ p ∈ Ioc 0 (N/4), f p
  rw [eq_sub_iff_add_eq, add_comm, sum_Ioc_consecutive f (by omega) (by omega)]

theorem interval_error :
    ∃ C : ℝ, 0 < C ∧ ∀ N q : ℕ, 8 ≤ N → 1 ≤ q → q ≤ N → N.Coprime q →
      |interval N q - (↑(N/4 : ℕ) : ℝ) / q.totient| ≤ C * Real.sqrt N * (Real.log N)^2 := by
  obtain ⟨D,hD,h⟩ := Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re
  refine ⟨2 * (2 + 9*D), by positivity, ?_⟩
  intro N q hN hq hqN hcop
  have hn : (8:ℝ) ≤ N := by exact_mod_cast hN
  have hlo : 1 ≤ Real.log N := by
    have ht := Real.one_sub_inv_le_log_of_pos (show (0:ℝ)<2 by norm_num)
    have hu := Real.log_le_log (by norm_num : (0:ℝ)<2^3) (show (2:ℝ)^3 ≤ N by linarith)
    rw [Real.log_pow] at hu
    norm_num at ht hu
    linarith
  have hp (X : ℕ) (hl : 2 ≤ X) (hu : X ≤ N) :
      |theta N q X - (X:ℝ) / q.totient| ≤ (2+9*D) * Real.sqrt N * (Real.log N)^2 := by
    have hx : (2:ℝ) ≤ X := by exact_mod_cast hl
    have hxu : (X:ℝ) ≤ N := by exact_mod_cast hu
    have hlog := Real.log_le_log (show (0:ℝ) < 2 * q * X by positivity)
      (show 2 * (q:ℝ) * X ≤ (N:ℝ)^3 by
        rw [pow_succ, sq]; gcongr; linarith)
    rw [Real.log_pow] at hlog
    norm_num at hlog
    have hpos : 0 ≤ Real.log (2*q*X) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2*q*X from Nat.one_le_iff_ne_zero.mpr (by positivity)))
    refine (abs_sub_le _ _ _).trans ((add_le_add (remove_powers N q X hl) (h q N X hq hcop hl)).trans ?_)
    calc
      _ ≤ 2 * Real.sqrt N * (Real.log N)^2 + D * Real.sqrt N * (3 * Real.log N)^2 := by
        have h1 : Real.log X ≤ (Real.log N)^2 :=
          (Real.log_le_log (by linarith) hxu).trans (by nlinarith)
        have h2 := Real.log_natCast_nonneg X
        gcongr
      _ = _ := by ring
  have h₁ := hp (2*(N/4)) (by omega) (by omega)
  have h₂ := hp (N/4) (by omega) (by omega)
  rw [interval_eq, show theta N q (2*(N/4)) - theta N q (N/4) - (↑(N/4:ℕ):ℝ) / q.totient =
    (theta N q (2*(N/4)) - (↑(2*(N/4):ℕ):ℝ) / q.totient) -
      (theta N q (N/4) - (↑(N/4:ℕ):ℝ) / q.totient) by push_cast; ring]
  exact (abs_sub _ _).trans ((add_le_add h₁ h₂).trans (by right; ring))

private theorem hits_powerset {N p : ℕ} (hp : p < N) (j : ℕ) :
    (hits N p).powersetCard j = ((band N).powersetCard j).filter
      (fun A => p % modOf A = N % modOf A) := by
  ext A
  rw [mem_filter, mem_powersetCard, mem_powersetCard]
  change _ ↔ _ ∧ p ≡ N [MOD modOf A]
  rw [Nat.modEq_iff_dvd' hp.le]
  have hsub : hits N p ⊆ band N := by
    intro r hr
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hr
    exact mem_band.mpr ⟨(Nat.mem_primeFactors.mp h₁).1, h₂⟩
  constructor
  · rintro ⟨hA,hj⟩
    have he : A ⊆ (N-p).primeFactors := fun _ ht => (mem_filter.mp (hA ht)).1
    exact ⟨⟨hA.trans hsub,hj⟩, (prod_dvd_prod_of_subset _ _ id he).trans (Nat.prod_primeFactors_dvd _)⟩
  · rintro ⟨⟨hA,hj⟩,hd⟩
    refine ⟨?_,hj⟩
    intro r hr
    obtain ⟨h₁,h₂⟩ := mem_band.mp (hA hr)
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨h₁,(dvd_prod_of_mem (fun t => t) hr).trans hd,by omega⟩,h₂⟩

theorem moment_eq (N j : ℕ) (hN : 8 ≤ N) :
    moment N j = ∑ A ∈ (band N).powersetCard j, interval N (modOf A) := by
  unfold moment interval
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  have hlt : p < N := by
    obtain ⟨_,h⟩ := mem_Ioc.mp (mem_filter.mp hp).1
    omega
  rw [← card_powersetCard, hits_powerset hlt, ← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

theorem mod_weight {A : Finset ℕ} (ha : ∀ r ∈ A, Nat.Prime r) :
    ((modOf A).totient : ℝ)⁻¹ = ∏ r ∈ A, weight r := by
  unfold modOf
  induction A using Finset.induction_on with
  | empty => simp
  | @insert r A hr ih =>
    have hA : ∀ t ∈ A, Nat.Prime t := fun t ht => ha t (mem_insert_of_mem ht)
    have hc : r.Coprime (∏ t ∈ A, t) :=
      Nat.coprime_prod_right_iff.mpr fun t ht =>
        (Nat.coprime_primes (ha r (mem_insert_self ..)) (hA t ht)).mpr
          (by rintro rfl; contradiction)
    rw [prod_insert hr, prod_insert hr, Nat.totient_mul hc, Nat.cast_mul, mul_inv, ih hA]
    rfl

private theorem mod_props {N j : ℕ} (hn : 1 ≤ N) (hj : j ≤ 12) {A : Finset ℕ}
    (ha : A ∈ (band N).powersetCard j) :
    1 ≤ modOf A ∧ modOf A ≤ N ∧ N.Coprime (modOf A) := by
  obtain ⟨hs,hj'⟩ := mem_powersetCard.mp ha
  refine ⟨prod_pos (fun r hr => (mem_band.mp (hs hr)).1.pos), ?_, ?_⟩
  · have hle : (modOf A)^24 ≤ N^24 := by
      rw [modOf, ← prod_pow]
      calc
        _ ≤ ∏ _r ∈ A, N := prod_le_prod fun r hr => (mem_band.mp (hs hr)).2.2.2
        _ = N^j := by rw [prod_const, hj']
        _ ≤ _ := Nat.pow_le_pow_right hn (by omega)
    exact le_of_pow_le_pow_left₀ (by decide : 24 ≠ 0) (Nat.zero_le N) hle
  · exact Nat.coprime_prod_right_iff.mpr fun r hr =>
      ((mem_band.mp (hs hr)).1.coprime_iff_not_dvd.mpr (mem_band.mp (hs hr)).2.1).symm

theorem moment_error :
    ∃ C : ℝ, 0 < C ∧ ∀ N j : ℕ, 8 ≤ N → j ≤ 12 →
      |moment N j - (↑(N/4 : ℕ) : ℝ) * elem (band N) j| ≤
        ((band N).card : ℝ)^j * (C * Real.sqrt N * (Real.log N)^2) := by
  obtain ⟨C,hC,h⟩ := interval_error
  refine ⟨C,hC,?_⟩
  intro N j hN hj
  rw [moment_eq N j hN, elem, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
    (g := fun _ => C * Real.sqrt N * (Real.log N)^2) ?_).trans ?_)
  · intro A ha
    obtain ⟨h₁,h₂,h₃⟩ := mod_props (by omega) hj ha
    have hp : ∀ r ∈ A, Nat.Prime r := fun r hr =>
      (mem_band.mp ((mem_powersetCard.mp ha).1 hr)).1
    rw [← mod_weight hp, ← div_eq_mul_inv]
    exact h _ _ hN h₁ h₂ h₃
  · rw [sum_const, nsmul_eq_mul, card_powersetCard]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow (band N).card j)
      (by positivity)

end
end BandMoments
