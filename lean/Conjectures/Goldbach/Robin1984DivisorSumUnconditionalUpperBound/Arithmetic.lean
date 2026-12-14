import Conjectures.Goldbach.Robin1984DivisorSumUnconditionalUpperBound.Base
import Conjectures.Cuts.Task19b04fac3280ad8fa6b00a0b

namespace Robin1984

noncomputable section

theorem robin_prime_reference_atom_sign {u v : Real} (hu : 1 < u) (hv : 1 < v) :
    And (u <= v -> 0 <= 1 / u - Real.log u / (v * Real.log v))
      (v <= u -> 1 / u - Real.log u / (v * Real.log v) <= 0) := by
  have huPos : 0 < u := by linarith
  have hvPos : 0 < v := by linarith
  have hLogU := Real.log_pos hu
  have hLogV := Real.log_pos hv
  have hFactor : 0 < u * (v * Real.log v) := by positivity
  have hEq : (1 / u - Real.log u / (v * Real.log v)) *
      (u * (v * Real.log v)) = v * Real.log v - u * Real.log u := by
    field_simp
  constructor
  . intro h
    have hLog := Real.log_le_log huPos h
    have hMul : u * Real.log u <= v * Real.log v := by gcongr
    nlinarith
  . intro h
    have hLog := Real.log_le_log hvPos h
    have hMul : v * Real.log v <= u * Real.log u := by gcongr
    nlinarith


end

end Robin1984
namespace Robin1984

noncomputable section

def robinExponentLogProxy (H p : Real) (a : Nat) : Real :=
  if a = 0 then 0 else
    1 / p - (a : Real) * Real.log p / (H * Real.log H) - (Inv.inv p)^(a + 1)

theorem robin_absent_prime_cost {H p : Real} (hH : 2 <= H) (hp : 2 <= p) (hpH : p <= H / 2) :
    (Inv.inv p)^2 <= 1 / p - Real.log p / (H * Real.log H) := by
  have hHPos : 0 < H := by linarith
  have hpPos : 0 < p := by linarith
  have hpOne : 1 < p := by linarith
  have hHOne : 1 < H := by linarith
  have hLogH := Real.log_pos hHOne
  have hLogP := Real.log_pos hpOne
  have hLog : Real.log p <= Real.log H := Real.log_le_log hpPos (by linarith)
  have hSmall : Real.log p / (H * Real.log H) <= 1 / H := by
    have h := div_le_div_of_nonneg_right hLog (mul_nonneg hHPos.le hLogH.le)
    have hEq : Real.log H / (H * Real.log H) = 1 / H := by field_simp
    exact h.trans_eq hEq
  have hInv : 1 / H <= 1 / (2 * p) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have hLast : (Inv.inv p)^2 <= 1 / p - 1 / (2 * p) := by
    have hInvP : 0 < Inv.inv p := inv_pos.mpr hpPos
    have hInvLe : Inv.inv p <= (1 / 2 : Real) := by
      simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : Real) < 2) hp
    have hEq : 1 / p - 1 / (2 * p) = (1 / 2 : Real) * Inv.inv p := by ring
    rw [hEq]
    nlinarith
  linarith

/-- The a=0 branch is essential: omitted primes pay from the benchmark. -/
theorem robin_exponent_proxy_plus_cost_le_benchmark
    {H p : Real} (hH : 2 <= H) (hp : 2 <= p) (a : Nat) :
    robinExponentLogProxy H p a +
        (if p <= H / 2 then min (Real.log p / (H * Real.log H)) ((Inv.inv p)^2) else 0) <=
      (if p <= H then 1 / p - Real.log p / (H * Real.log H) else 0) := by
  have hpOne : 1 < p := by linarith
  have hHOne : 1 < H := by linarith
  have hLogP := Real.log_pos hpOne
  have hLogH := Real.log_pos hHOne
  have hCost : 0 <= Real.log p / (H * Real.log H) := by positivity
  have hPow : 0 <= (Inv.inv p)^(a + 1) := by positivity
  have hSigns := robin_prime_reference_atom_sign hpOne hHOne
  by_cases ha : a = 0
  . subst a
    rw [robinExponentLogProxy, ite_eq_left rfl, zero_add]
    by_cases hpHalf : p <= H / 2
    . have hpFull : p <= H := by linarith
      rw [ite_eq_left hpHalf, ite_eq_left hpFull]
      exact (min_le_right _ _).trans (robin_absent_prime_cost hH hp hpHalf)
    . rw [ite_eq_right hpHalf]
      split_ifs with hpFull
      . exact hSigns.1 hpFull
      . exact le_rfl
  . have haOne : 1 <= a := by omega
    have haReal : (1 : Real) <= a := by exact_mod_cast haOne
    unfold robinExponentLogProxy
    rw [ite_eq_right ha]
    have hMul : (a : Real) * Real.log p / (H * Real.log H) =
        (a : Real) * (Real.log p / (H * Real.log H)) := by ring
    rw [hMul]
    by_cases hpHalf : p <= H / 2
    . have hpFull : p <= H := by linarith
      rw [ite_eq_left hpHalf, ite_eq_left hpFull]
      by_cases haEq : a = 1
      . subst a
        norm_num
        linarith [min_le_right (Real.log p / (H * Real.log H)) (Inv.inv (p^2))]
      . have haTwo : (2 : Real) <= a := by exact_mod_cast (show 2 <= a by omega)
        have hMin := min_le_left (Real.log p / (H * Real.log H)) ((Inv.inv p)^2)
        nlinarith
    . rw [ite_eq_right hpHalf, add_zero]
      by_cases hpFull : p <= H
      . rw [ite_eq_left hpFull]
        nlinarith
      . rw [ite_eq_right hpFull]
        have hNeg := hSigns.2 (le_of_lt (lt_of_not_ge hpFull))
        nlinarith

theorem robin_complete_exponent_proxy_bound
    {H : Real} (hH : 2 <= H) (a : Nat -> Nat) (S : Finset Nat)
    (hPrime : forall p, Membership.mem S p -> Nat.Prime p)
    (hContains : forall p, Membership.mem (Nat.primesLE (Nat.floor H)) p -> Membership.mem S p) :
    Finset.sum S (fun p => robinExponentLogProxy H p (a p)) +
        Finset.sum (Nat.primesLE (Nat.floor (H / 2)))
          (fun p => min (Real.log p / (H * Real.log H)) ((Inv.inv (p : Real))^2)) <=
      Finset.sum (Nat.primesLE (Nat.floor H))
        (fun p => 1 / (p : Real) - Real.log p / (H * Real.log H)) := by
  classical
  have hHNonneg : 0 <= H := by linarith
  have hHalfNonneg : 0 <= H / 2 := by linarith
  have hSubset : Nat.primesLE (Nat.floor H) <= S := hContains
  have hHalfSubset : Nat.primesLE (Nat.floor (H / 2)) <= S :=
    (Nat.primesLE_mono (Nat.floor_mono (by linarith : H / 2 <= H))).trans hSubset
  have hSum := Finset.sum_le_sum (s := S) (fun p hp =>
    robin_exponent_proxy_plus_cost_le_benchmark (p := (p : Real)) hH
      (by exact_mod_cast (hPrime p hp).two_le) (a p))
  rw [Finset.sum_add_distrib] at hSum
  have hFilter (y : Real) (hy : 0 <= y)
      (hSub : Nat.primesLE (Nat.floor y) <= S) :
      S.filter (fun p : Nat => (p : Real) <= y) = Nat.primesLE (Nat.floor y) := by
    ext p
    simp only [Finset.mem_filter, Nat.mem_primesLE]
    constructor
    . intro hp
      exact And.intro (Nat.le_floor hp.2) (hPrime p hp.1)
    . intro hp
      exact And.intro (hSub (Nat.mem_primesLE.mpr hp)) ((Nat.le_floor_iff hy).mp hp.1)
  rw [<- Finset.sum_filter, <- Finset.sum_filter,
    hFilter (H / 2) hHalfNonneg hHalfSubset, hFilter H hHNonneg hSubset] at hSum
  exact hSum

end

end Robin1984

namespace Robin1984
noncomputable section
theorem robin_mertens_summand_nonpos (p : Nat) : Mertens.M_eq_summand p <= 0 := by
  classical
  unfold Mertens.M_eq_summand
  split_ifs with hp
  . have hpOne : (1 : Real) < p := by exact_mod_cast hp.one_lt
    have hpPos : (0 : Real) < p := by linarith
    have hFrac : (1 : Real) / p < 1 := (div_lt_one hpPos).mpr hpOne
    have hLog := Real.log_le_sub_one_of_pos (by linarith : (0 : Real) < 1 - 1 / p)
    linarith
  . exact le_rfl
theorem robin_mertens_summand_sum_lower (S : Finset Nat) :
    Mertens.M - Real.eulerMascheroniConstant <= Finset.sum S Mertens.M_eq_summand := by
  have h := Mertens.M_eq_summable.neg.sum_le_tsum S
    (fun p _ => neg_nonneg.mpr (robin_mertens_summand_nonpos p))
  simp only [Finset.sum_neg_distrib, tsum_neg, Mertens.tsum_M_eq_summand_eq,
    Mertens.γ.eq_eulerMascheroni] at h
  linarith

theorem robin_prime_factor_gain_le {p : Nat} (hp : Nat.Prime p) (a : Nat) :
    primeTowerTopCorrection p 0 - primeTowerTopCorrection p a <=
      1 / (p : Real) - (Inv.inv (p : Real))^(a + 1) - Mertens.M_eq_summand p := by
  have hpOne : (1 : Real) < p := by exact_mod_cast hp.one_lt
  have hPow : (p : Real)^(-(a + 1 : Int)) = (Inv.inv (p : Real))^(a + 1) := by
    rw [zpow_neg, show (a : Int) + 1 = ((a + 1 : Nat) : Int) by omega,
      zpow_natCast, <- inv_pow]
  have hNext : 0 < 1 - (Inv.inv (p : Real))^(a + 1) := by
    rw [<- hPow]
    exact one_sub_prime_zpow_neg_pos hpOne (by omega : 0 < a + 1)
  have hLog := Real.log_le_sub_one_of_pos hNext
  have hTop : primeTowerTopCorrection p a = -Real.log (1 - (Inv.inv (p : Real))^(a + 1)) := by
    unfold primeTowerTopCorrection
    rw [hPow]
  have hZero : primeTowerTopCorrection p 0 = -Real.log (1 - 1 / (p : Real)) := by
    norm_num [primeTowerTopCorrection, one_div]
  rw [hZero, hTop]
  simp only [Mertens.M_eq_summand, ite_eq_left hp]
  linarith

theorem robin_log_abundancy_le_actual_proxy {n : Nat} (hn : Not (n = 0)) (H : Real) :
    Real.log (abundancy n) <= Real.eulerMascheroniConstant - Mertens.M +
      Finset.sum n.factorization.support (fun p => robinExponentLogProxy H p (n.factorization p)) +
        Real.log (n : Real) / (H * Real.log H) := by
  classical
  have hPrime (p : Nat) (hp : Membership.mem n.factorization.support p) : Nat.Prime p :=
    Nat.prime_of_mem_primeFactors (by simpa only [Nat.support_factorization] using hp)
  have hGain := Finset.sum_le_sum (s := n.factorization.support)
    (fun p hp => robin_prime_factor_gain_le (hPrime p hp) (n.factorization p))
  have hGainEq := factorization_primeTowerTopCorrection_sum_eq_log_abundancy hn
  rw [Finsupp.sum] at hGainEq
  rw [hGainEq, Finset.sum_sub_distrib] at hGain
  have hM := robin_mertens_summand_sum_lower n.factorization.support
  have hHeight : Finset.sum n.factorization.support
      (fun p => (n.factorization p : Real) * Real.log p / (H * Real.log H)) =
        Real.log (n : Real) / (H * Real.log H) := by
    rw [<- Finset.sum_div, Real.log_nat_eq_sum_factorization, Finsupp.sum]
  have hProxy : Finset.sum n.factorization.support (fun p => robinExponentLogProxy H p (n.factorization p)) =
      Finset.sum n.factorization.support (fun p => 1 / (p : Real) - (Inv.inv (p : Real))^(n.factorization p + 1)) -
        Real.log (n : Real) / (H * Real.log H) := by
    rw [<- hHeight, <- Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    have hNe : Not (n.factorization p = 0) := Finsupp.mem_support_iff.mp hp
    rw [robinExponentLogProxy, ite_eq_right hNe]
    ring
  linarith

theorem log_margin_upper {n : ℕ} (hn : n ≠ 0) {H : ℝ} (heq : H=Real.log (n:ℝ))
    (hH : 2 ≤ H) :
    Real.log (abundancy n) - Real.eulerMascheroniConstant - Real.log (Real.log H) ≤
      MertensLowerTransfer.primeSum H - Real.log (Real.log H) - Mertens.M +
        (H-Chebyshev.theta H)/(H*Real.log H) := by
  classical
  let S : Finset Nat := n.factorization.support ∪ Nat.primesLE (Nat.floor H)
  have hHTwo : 2 <= H := hH
  have hPrime (p : Nat) (hp : Membership.mem S p) : Nat.Prime p := by
    rcases Finset.mem_union.mp hp with hLeft | hRight
    . exact Nat.prime_of_mem_primeFactors (by simpa only [Nat.support_factorization] using hLeft)
    . exact Nat.prime_of_mem_primesLE hRight
  have hContains : forall p, Membership.mem (Nat.primesLE (Nat.floor H)) p -> Membership.mem S p :=
    fun p hp => Finset.mem_union_right _ hp
  have hProxy := robin_complete_exponent_proxy_bound hHTwo n.factorization S hPrime hContains
  have hSubset : n.factorization.support <= S := Finset.subset_union_left
  have hSumEq : Finset.sum n.factorization.support (fun p => robinExponentLogProxy H p (n.factorization p)) =
      Finset.sum S (fun p => robinExponentLogProxy H p (n.factorization p)) := by
    apply Finset.sum_subset hSubset
    intro p _ hp
    have hZero : n.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
    rw [robinExponentLogProxy, hZero, ite_eq_left rfl]
  rw [<- hSumEq] at hProxy

  have hArithmetic := robin_log_abundancy_le_actual_proxy hn H
  rw [←heq] at hArithmetic
  have cost : 0 ≤ Finset.sum (Nat.primesLE ⌊H/2⌋₊)
      (fun p => min (Real.log p / (H * Real.log H)) ((p:ℝ)⁻¹^2)) := by
    apply Finset.sum_nonneg
    intro p hp
    have pos := (Nat.prime_of_mem_primesLE hp).one_le
    exact le_min (div_nonneg (Real.log_nonneg (by exact_mod_cast pos))
      (mul_nonneg (by linarith) (Real.log_nonneg (by linarith)))) (sq_nonneg _)
  have primes : Nat.primesLE ⌊H⌋₊ = (Finset.Ioc 0 ⌊H⌋₊).filter Nat.Prime := by
    ext p
    simp only [Nat.mem_primesLE,Finset.mem_filter,Finset.mem_Ioc]
    exact ⟨fun h => ⟨⟨h.2.pos,h.1⟩,h.2⟩,fun h => ⟨h.1.2,h.2⟩⟩
  rw [Finset.sum_sub_distrib,←Finset.sum_div,primes] at hProxy
  change _ ≤ MertensLowerTransfer.primeSum H - Chebyshev.theta H/(H*Real.log H) at hProxy
  rw [sub_div]
  linarith only [hProxy,hArithmetic,cost]
end
end Robin1984
