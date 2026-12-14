import Conjectures.Legendre.PsiContinuousSquareWindowTransfer.Orthogonal
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.Harmonic.Bounds

noncomputable section
namespace WindowSieve
open Finset ArithmeticFunction Real

def factors (u : ℕ) := ∏ p ∈ u.primesLE, p

lemma factorSet (u : ℕ) : (factors u).primeFactors = u.primesLE :=
  Nat.primeFactors_prod (fun _ hp => (Nat.mem_primesLE.mp hp).2)

lemma smooth (u : ℕ) : Squarefree (factors u) := by
  have h := Nat.squarefree_prod_primeFactors (factors u)
  rw [factorSet] at h
  exact h

lemma nuEval {d : ℕ} (hd : Squarefree d) :
    prodPrimeFactors (fun p => (p:ℝ)⁻¹) d = (d:ℝ)⁻¹ := by
  rw [prodPrimeFactors_apply hd.ne_zero,prod_inv_distrib,← Nat.cast_prod,
    Nat.prod_primeFactors_of_squarefree hd]

def sieve (u : ℕ) : BoundingSieve where
  support := ∅
  prodPrimes := factors u
  prodPrimes_squarefree := smooth u
  weights := fun _ => 0
  weights_nonneg := fun _ => le_rfl
  totalMass := 0
  nu := prodPrimeFactors (fun p => (p:ℝ)⁻¹)
  nu_mult := ArithmeticFunction.IsMultiplicative.prodPrimeFactors _
  nu_pos_of_prime := by
    intro p hp _
    rw [nuEval hp.squarefree]
    exact inv_pos.mpr (by exact_mod_cast hp.pos)
  nu_lt_one_of_prime := by
    intro p hp _
    rw [nuEval hp.squarefree]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)

def D (u : ℕ) := dom (sieve u) u

lemma cardD (u : ℕ) : (D u).card ≤ u := by
  have h : D u ⊆ Icc 1 u := by
    intro d hd
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors (mem_filter.mp hd).1, (mem_filter.mp hd).2⟩
  simpa using card_le_card h

lemma memD {d u : ℕ} (hd : Squarefree d) (he : d ≤ u) : d ∈ D u := by
  refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, (smooth u).ne_zero⟩,he⟩
  change d ∣ factors u
  have hs : d.primeFactors ⊆ u.primesLE := by
    intro p hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd (Nat.pos_of_ne_zero hd.ne_zero)
      (Nat.dvd_of_mem_primeFactors hp)).trans he,Nat.prime_of_mem_primeFactors hp⟩
  conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hd]
  exact Finset.prod_dvd_prod_of_subset d.primeFactors u.primesLE (fun p => p) hs

lemma termBound {d u : ℕ} (hd : d ∈ D u) :
    (d:ℝ)⁻¹ ≤ (sieve u).selbergTerms d := by
  have he : (sieve u).nu d = (d:ℝ)⁻¹ := nuEval (sf hd)
  rw [BoundingSieve.selbergTerms_apply,he]
  refine le_mul_of_one_le_right (by positivity) ?_
  apply one_le_prod₀
  intro p hp
  have hp' := Nat.prime_of_mem_primeFactors hp
  rw [show (sieve u).nu p = (p:ℝ)⁻¹ from nuEval hp'.squarefree]
  have h1 : 1 < (p:ℝ) := by exact_mod_cast hp'.one_lt
  exact one_le_inv₀ (sub_pos.mpr (inv_lt_one_of_one_lt₀ h1)) |>.mpr
    (sub_le_self _ (by positivity))

end WindowSieve
