import Conjectures.Goldbach.KcShiftThm115RTupleAverage.LocalRoots

open Finset

namespace KcShiftTuple

def tupleDiscriminant {r : ℕ} (N : ℤ) (a : Fin r → ℕ) : ℕ :=
  N.natAbs * (∏ i, a i) *
    ∏ i, ∏ j, if i = j then 1 else ((a i : ℤ) - a j).natAbs

theorem discriminant_pos {r : ℕ} {N : ℤ} (hN : N ≠ 0) {a : Fin r → ℕ}
    (ha : ∀ i, 0 < a i) (hinj : Function.Injective a) : 0 < tupleDiscriminant N a := by
  unfold tupleDiscriminant
  apply Nat.mul_pos (Nat.mul_pos (Int.natAbs_pos.mpr hN) (prod_pos fun i _ => ha i))
  apply prod_pos
  intro i _
  apply prod_pos
  intro j _
  split_ifs with hij
  · decide
  · exact Int.natAbs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast (hinj.ne hij)))

theorem discriminant_le {r M : ℕ} (hM : 1 ≤ M) {N : ℤ} (hN : N.natAbs ≤ M)
    {a : Fin r → ℕ} (ha : ∀ i, a i ≤ M) :
    tupleDiscriminant N a ≤ M ^ (1 + r + r*r) := by
  have hdiff (i j : Fin r) : (if i = j then 1 else ((a i : ℤ) - a j).natAbs) ≤ M := by
    split_ifs
    · exact hM
    · zify
      rw [abs_le]
      constructor <;> linarith [show (a i : ℤ) ≤ M by exact_mod_cast ha i,
        show (a j : ℤ) ≤ M by exact_mod_cast ha j, Int.natCast_nonneg (a i), Int.natCast_nonneg (a j)]
  have hu : (∏ i, a i) ≤ M ^ r := by simpa using prod_le_prod (fun i (_ : i ∈ univ) => ha i)
  have hv (i : Fin r) : (∏ j, if i = j then 1 else ((a i : ℤ) - a j).natAbs) ≤ M ^ r := by
    simpa using prod_le_prod (fun j (_ : j ∈ univ) => hdiff i j)
  have hw : (∏ i, ∏ j, if i = j then 1 else ((a i : ℤ) - a j).natAbs) ≤ (M ^ r) ^ r := by
    simpa using prod_le_prod (fun i (_ : i ∈ univ) => hv i)
  simpa only [tupleDiscriminant, pow_add, pow_one, pow_mul] using
    Nat.mul_le_mul (Nat.mul_le_mul hN hu) hw

/-- Outside the prime divisors of the discriminant the tuple has exactly r reduced roots. -/
theorem roots_off_discriminant {r p : ℕ} (hp : p.Prime) (N : ℤ) (a : Fin r → ℕ)
    (hd : ¬p ∣ tupleDiscriminant N a) : (roots N a p).card = r := by
  have hn : ¬ (p : ℤ) ∣ N := fun h => hd ((Int.ofNat_dvd_left.mp h).trans
    ((dvd_mul_right _ _).trans (dvd_mul_right _ _)))
  apply card_roots_eq hp N a hn
  · intro i h
    have hai := (ZMod.natCast_eq_zero_iff (a i) p).mp h
    exact hd ((hai.trans (dvd_prod_of_mem _ (mem_univ i))).trans
      ((dvd_mul_left _ _).trans (dvd_mul_right _ _)))
  · intro i j hij
    by_contra hne
    have hdiff : (p : ℤ) ∣ ((a i : ℤ) - a j) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
      push_cast
      exact sub_eq_zero.mpr hij
    let f := fun (i j : Fin r) => if i = j then 1 else ((a i : ℤ) - a j).natAbs
    have hj : p ∣ f i j := by simpa [f, hne] using Int.ofNat_dvd_left.mp hdiff
    exact hd ((((hj.trans (dvd_prod_of_mem _ (mem_univ j))).trans
      (dvd_prod_of_mem (fun i => ∏ j, f i j) (mem_univ i))).trans (dvd_mul_left _ _)))

/-- A polynomial height bound gives a constant count of exceptional primes above w. -/
theorem large_prime_factor_count {w d K : ℕ} (hw : 1 < w) (hd : d ≠ 0) (hsize : d ≤ w ^ K) :
    (d.primeFactors.filter (fun p => w < p)).card ≤ K := by
  let S := d.primeFactors.filter (fun p => w < p)
  have hprod : (∏ p ∈ S, p) ∣ d := (prod_dvd_prod_of_subset S d.primeFactors id
    (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd d)
  have hpow : w ^ S.card ≤ d := calc
    w ^ S.card = ∏ _p ∈ S, w := by rw [prod_const]
    _ ≤ ∏ p ∈ S, p := prod_le_prod (fun p hp => (mem_filter.mp hp).2.le)
    _ ≤ d := Nat.le_of_dvd (Nat.pos_of_ne_zero hd) hprod
  exact (Nat.pow_le_pow_iff_right hw).mp (hpow.trans hsize)

end KcShiftTuple
