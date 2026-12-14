import Mathlib
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments
import Conjectures.Goldbach.Ramanujan1919PartitionCongruences5Part7Part11.FiveAndSeven
import Conjectures.Goldbach.Mordell1917RamanujanTauMultiplicativity

-- Adapted from 66maer, Goldbach-Proofs, Deligne1974RamanujanPeterssonTauBound (36599b1f0).
namespace DTauPack

-- Balanced digits separate the coefficients of the eighth power.
def base : ℤ := 79228162514264337593543950336
def mid : ℤ := 39614081257132168796771975168
def digit (z : ℤ) := (z + mid) % base - mid
def step (z : ℤ) := (z + mid) / base
def check (i : ℕ) (z : ℤ) : ℕ → Bool
  | 0 => true
  | k+1 => (i == 799 || decide ((digit z)^2 ≤ 4 * (i:ℤ)^11)) && check (i+1) (step z) k
def val : ℕ → ℤ
  | 0 => 0
  | n+1 => val n + (-1 : ℤ)^n * (2*(n:ℤ)+1) * base ^ ((n+1)*n/2)

-- The only exceptional index is 799, equal to 17 times 47.
theorem checkTable : check 1 ((val 52)^8 % (base^1343)) 1343 = true := by decide +kernel

end DTauPack

namespace DTauPack
open Polynomial

theorem readFirst (P : Polynomial ℤ) (k : ℕ) (u : ℤ)
    (hc : |P.coeff 0| < mid) :
    let z := P.eval base + base^(k+1) * u
    digit z = P.coeff 0 ∧ step z = P.divX.eval base + base^k * u := by
  have he := congrArg (Polynomial.eval base) (X_mul_divX_add P)
  rw [eval_add, eval_mul, eval_X, eval_C] at he
  intro z
  have h : z = P.coeff 0 + base * (P.divX.eval base + base^k * u) := by
    unfold z
    rw [← he, pow_succ]
    ring
  rw [h]
  rw [abs_lt] at hc
  unfold digit step base mid at *
  omega

theorem checkSound (k i : ℕ) (P : Polynomial ℤ) (u : ℤ)
    (hc : ∀ n, |P.coeff n| < mid)
    (ht : check i (P.eval base + base^k * u) k = true) :
    ∀ n < k, i+n ≠ 799 → P.coeff n ^ 2 ≤ 4*((i+n:ℕ):ℤ)^11 := by
  induction k generalizing i P with
  | zero => intro n hn; omega
  | succ k ih =>
    obtain ⟨hd,hs⟩ := readFirst P k u (hc 0)
    rw [check, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
      decide_eq_true_eq, hd, hs] at ht
    rintro (_|n) hn hn'
    · simpa only [Nat.add_zero] using ht.1.resolve_left hn'
    · have h := ih (i+1) P.divX (fun m => by rw [coeff_divX]; exact hc _) ht.2 n
        (by omega) (by omega)
      rw [coeff_divX, show i+1+n = i+n.succ by omega] at h
      exact h

end DTauPack

namespace DTauPack
open Polynomial
noncomputable def poly (r : ℕ) : Polynomial ℤ :=
  ∑ t ∈ Finset.range r, C ((-1 : ℤ)^t * (2*(t:ℤ)+1)) * X^((t+1).choose 2)

theorem eval_poly (r : ℕ) : (poly r).eval base = val r := by
  induction r with
  | zero => simp [poly, val]
  | succ r ih =>
    unfold poly at *
    rw [Finset.sum_range_succ,eval_add,eval_mul,eval_C,eval_pow,eval_X,ih,val,
      Nat.choose_two_right, Nat.add_sub_cancel]

theorem bound_aux (Q : Polynomial ℤ) (M : ℤ) (hM : 0 ≤ M)
    (hq : ∀ n : ℕ, |Q.coeff n| ≤ M) (r n : ℕ) :
    |(Q * poly r).coeff n| ≤ M * (r:ℤ)^2 := by
  induction r with
  | zero => simp [poly]
  | succ r ih =>
    unfold poly at *
    rw [Finset.sum_range_succ,mul_add,coeff_add,← mul_assoc,coeff_mul_X_pow']
    refine (abs_add_le _ _).trans ?_
    have he : |if (r+1).choose 2 ≤ n then
        (Q * C ((-1 : ℤ)^r * (2*(r:ℤ)+1))).coeff (n - (r+1).choose 2) else 0| ≤
        M*(2*(r:ℤ)+1) := by
      split
      · rw [coeff_mul_C, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg (by positivity : 0 ≤ 2*(r:ℤ)+1)]
        exact mul_le_mul_of_nonneg_right (hq _) (by positivity)
      · rw [abs_zero]
        positivity
    refine (add_le_add ih he).trans ?_
    push_cast
    exact le_of_eq (by ring)

theorem bound_pow (k n : ℕ) : |((poly 52)^k).coeff n| ≤ (2704:ℤ)^k := by
  induction k generalizing n with
  | zero => rw [pow_zero,coeff_one,pow_zero]; split <;> norm_num
  | succ k ih =>
    rw [pow_succ,pow_succ]
    exact bound_aux _ _ (by positivity) ih 52 n

theorem small (n : ℕ) (hn : n < 1343) (hne : n+1 ≠ 799) :
    ((poly 52)^8).coeff n ^ 2 ≤ 4*((n+1:ℕ):ℤ)^11 := by
  have ht := checkTable
  rw [← eval_poly, ← eval_pow,Int.emod_def, sub_eq_add_neg, ← mul_neg] at ht
  have hb : ∀ m, |((poly 52)^8).coeff m| < mid :=
    fun m => (bound_pow 8 m).trans_lt (by decide)
  rw [Nat.add_comm n 1]
  exact checkSound 1343 1 _ _ hb ht n hn (by omega)

end DTauPack

namespace DTauPack
open Polynomial MetaMathlibExt

theorem poly_eq : poly 52 = PowerSeries.trunc 1343 jacobiCubeSeries := by
  ext n
  rw [poly, finsetSum_coeff, PowerSeries.coeff_trunc]
  simp only [coeff_C_mul_X_pow]
  by_cases hn : n < 1343
  · rw [if_pos hn]
    by_cases h : ∃ t : ℕ, (t+1).choose 2 = n
    · obtain ⟨t,rfl⟩ := h
      have ht : t < 52 := by
        by_contra! h
        have := Nat.choose_le_choose 2 (show 53 ≤ t+1 by omega)
        have : 1378 ≤ (t+1).choose 2 := this
        omega
      rw [coeff_jacobiCubeSeries_triangle, Finset.sum_eq_single_of_mem t (Finset.mem_range.mpr ht),
        if_pos rfl]
      intro s hs hne
      refine if_neg ?_
      have hm : StrictMono (fun t : ℕ => (t+1).choose 2) := by
        intro a b hab
        dsimp only
        nlinarith [two_mul_choose_two_succ a,two_mul_choose_two_succ b]
      exact fun he => hne (hm.injective he.symm)
    · push Not at h
      rw [coeff_jacobiCubeSeries_eq_zero h]
      exact Finset.sum_eq_zero fun t _ => if_neg (Ne.symm (h t))
  · rw [if_neg hn]
    apply Finset.sum_eq_zero
    intro t ht
    have hu : (t+1).choose 2 ≤ 1326 :=
      Nat.choose_le_choose 2 (show t+1 ≤ 52 from Finset.mem_range.mp ht)
    exact if_neg (by omega)

theorem read_tau (n : ℕ) (hn : n < 1343) :
    (Polynomial.X * (∏ k ∈ Finset.Icc 1 (n+1), (1-(Polynomial.X:Polynomial ℤ)^k)^24)).coeff (n+1)
      = ((poly 52)^8).coeff n := by
  rw [GoldbachShortDisplacements.frozenPentagonal, show 24 = 3*8 by decide, pow_mul,
    pentagonalSeries_pow_three, poly_eq]
  have h := congrArg (fun P : Polynomial ℤ => P.coeff n)
    (PowerSeries.trunc_trunc_pow jacobiCubeSeries 1343 8)
  simp only [PowerSeries.coeff_trunc,if_pos hn,← Polynomial.coe_pow,Polynomial.coeff_coe] at h
  exact h.symm

end DTauPack

theorem DTauPack.reduction (large : ∀ (p : ℕ), Nat.Prime p → 1344 ≤ p →
    ((Polynomial.X : Polynomial ℤ) * (∏ k ∈ Finset.Icc 1 p,
      (1 - (Polynomial.X : Polynomial ℤ)^k)^24)).coeff p ^ 2 ≤ 4*(p:ℤ)^11) : (letI := Classical.propDecidable;
let tau (n : ℕ) : ℤ :=
  (Finset.prod (Finset.Icc 1 n) (fun m => (1 - (Polynomial.X : Polynomial ℤ) ^ m) ^ 24)).coeff (n - 1);
∀ (p : ℕ), Nat.Prime p →
  (tau p) ^ 2 ≤ 4 * (p : ℤ) ^ 11) := by
  intro tau p hp
  obtain _|n := p
  · exact (Nat.not_prime_zero hp).elim
  have he : tau (n+1) =
      ((Polynomial.X : Polynomial ℤ) * (∏ k ∈ Finset.Icc 1 (n+1),
        (1 - (Polynomial.X : Polynomial ℤ)^k)^24)).coeff (n+1) := by
    simp only [tau, Nat.add_sub_cancel, Polynomial.coeff_X_mul]
  rw [he]
  by_cases h : 1344 ≤ n+1
  · exact large _ hp h
  have hn : n < 1343 := by omega
  rw [DTauPack.read_tau n hn]
  exact DTauPack.small n hn (fun h799 => (by norm_num : ¬ Nat.Prime 799) (h799 ▸ hp))

theorem DTauPack.allPrimes : (letI := Classical.propDecidable;
let tau (n : ℕ) : ℤ :=
  (Finset.prod (Finset.Icc 1 n) (fun m => (1 - (Polynomial.X : Polynomial ℤ) ^ m) ^ 24)).coeff (n - 1);
∀ (p : ℕ), Nat.Prime p →
  (tau p) ^ 2 ≤ 4 * (p : ℤ) ^ 11) := by
  apply DTauPack.reduction
  intro p hp h
  letI : Fact p.Prime := ⟨hp⟩
  exact R67.tau_bound (p := p) h
