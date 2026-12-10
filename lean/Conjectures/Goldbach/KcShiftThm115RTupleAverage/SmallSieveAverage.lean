import Conjectures.Goldbach.KcShiftThm115RTupleAverage.SmallEulerWeights
import Conjectures.Goldbach.KcShiftThm115RTupleAverage.CofactorPrimeInterval

open Finset Filter

namespace KcShiftTuple

noncomputable def roughTupleMean {r : ℕ} (N : ℤ) (a : Fin r → ℕ) (Q w : ℝ) : ℝ :=
  let S := (Ioc ⌊Q⌋₊ ⌊2*Q⌋₊).filter Nat.Prime
  let P := ∏ p ∈ primesTo w, p
  smallNormalizer w^r * ((S.filter fun q : ℕ => (∏ i, ((a i : ℤ)*q+N)).natAbs.Coprime P).card : ℝ)/S.card

/-- First equality of Lemma 15.2 with the prime-count denominator included. -/
theorem rough_mean_prefix (r : ℕ) {κ A : ℝ} (hκ : 0 < κ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Q : ℝ in atTop, ∀ (N : ℤ) (a : Fin r → ℕ),
      (∀ i, (a i).Coprime N.natAbs) →
      let L := Real.log Q
      let w := L^κ
      |roughTupleMean N a Q w - ∏ p ∈ range (⌊w⌋₊+1), tupleFactor N a p| ≤ C*L^(-A) := by
  let t := A+r+1
  have ht : 0 < t := by dsimp [t]; positivity
  obtain ⟨B,hB,hU⟩ := small_normalizer_bound
  obtain ⟨D,hD,hBr⟩ := uniform_brun r hκ ht
  let K := (B*κ)^r
  refine ⟨K*8*D,by dsimp [K]; positivity,?_⟩
  filter_upwards [prime_interval_lower, (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<2)).eventually hBr,
    eventually_ge_atTop (2:ℝ),Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    ((tendsto_rpow_atTop hκ).comp Real.tendsto_log_atTop).eventually (eventually_ge_atTop 2),
    (isLittleO_log_rpow_rpow_atTop κ (by norm_num : (0:ℝ)<1)).bound zero_lt_one]
    with Q hden hBr hQ hL1 hw2 hwQ
  intro N a hcop L w
  let S := (Ioc ⌊Q⌋₊ ⌊2*Q⌋₊).filter Nat.Prime
  let P := ∏ p ∈ primesTo w, p
  let E := ∏ p ∈ primesTo w, (1 - ((roots N a p).card:ℝ)/((p:ℝ)-1))
  let F := ((S.filter fun q : ℕ => (∏ i, ((a i : ℤ)*q+N)).natAbs.Coprime P).card : ℝ)
  have hQ0 : 0 < Q := by linarith
  have hL : 0 < L := zero_lt_one.trans_le hL1
  change 2 ≤ w at hw2
  have hwR : w ≤ Q := by simpa [L,w,Real.norm_eq_abs,abs_of_pos hQ0,abs_of_pos (Real.rpow_pos_of_pos hL κ)] using hwQ
  have hp (p : ℕ) (h : p ∈ primesTo w) := (mem_filter.mp h).2
  have hpf : P.primeFactors = primesTo w := Nat.primeFactors_prod hp
  have hPS : Squarefree P := by simpa only [hpf] using Nat.squarefree_prod_primeFactors P
  have hQ2 : Q ≤ 2*Q := by linarith
  have hlog := Real.log_le_log hQ0 hQ2
  have hBr' := hBr N a P hPS ⌊Q⌋₊ ⌊2*Q⌋₊ (Nat.floor_mono hQ2) (Nat.floor_le (by positivity)) (by
    intro q hq hpr
    apply Nat.Coprime.prod_right
    intro p hp'
    have hpw := (Nat.le_floor_iff (by linarith : (0:ℝ) ≤ w)).mp (mem_Ioc.mp (mem_filter.mp hp').1).2
    have hqR := (Nat.floor_lt hQ0.le).mp (mem_Ioc.mp hq).1
    apply hpr.coprime_iff_not_dvd.mpr
    intro hd
    have hle : (q:ℝ) ≤ p := by exact_mod_cast Nat.le_of_dvd (hp p hp').pos hd
    linarith)
    (by
      intro p h; rw [hpf] at h
      refine ⟨?_,coprime_roots_le (hp p h) N a hcop⟩
      exact ((Nat.le_floor_iff (by linarith : 0 ≤ w)).mp (mem_Ioc.mp (mem_filter.mp h).1).2).trans
        (Real.rpow_le_rpow hL.le hlog hκ.le))
  rw [hpf] at hBr'
  change |F-E*(S.card:ℝ)| ≤ D*(2*Q)*Real.log (2*Q)^(-t) at hBr'
  change Q ≤ 4*(S.card : ℝ)*L at hden
  have hS : 0 < (S.card:ℝ) := by
    by_contra! hh
    have hz : (S.card:ℝ)=0 := le_antisymm hh (by positivity)
    rw [hz] at hden; linarith
  have hU' := hU w hw2
  have hU1 : smallNormalizer w ≤ B*κ*L := by
    have hlw : Real.log w = κ * Real.log L := Real.log_rpow hL _
    rw [hlw] at hU'
    have hl := Real.log_le_sub_one_of_pos hL
    exact hU'.2.trans (by nlinarith [mul_le_mul_of_nonneg_left (by linarith only [hl] : Real.log L ≤ L) (mul_nonneg hB.le hκ.le)])
  have hUn : smallNormalizer w^r ≤ K*L^r := (pow_le_pow_left₀ hU'.1.le hU1 r).trans_eq (mul_pow _ _ _)
  rw [normalized_prefix]
  change |smallNormalizer w^r*F/(S.card:ℝ) - smallNormalizer w^r*E| ≤ _
  rw [show smallNormalizer w^r*F/(S.card:ℝ)-smallNormalizer w^r*E =
          smallNormalizer w^r*(F-E*(S.card:ℝ))/(S.card:ℝ) by field_simp,
      abs_div,abs_mul,abs_of_nonneg (pow_nonneg hU'.1.le r),abs_of_pos hS,div_le_iff₀ hS]
  have hpow := Real.rpow_le_rpow_of_nonpos hL hlog (neg_nonpos.mpr ht.le)
  have hδ : |F-E*(S.card:ℝ)| ≤ D*(2*Q)*L^(-t) := hBr'.trans (mul_le_mul_of_nonneg_left hpow (by positivity))
  have hpow' : L^r * L^(-t) * L = L^(-A) := by
    rw [← Real.rpow_natCast,← Real.rpow_add hL]
    conv_lhs => rhs; rw [← Real.rpow_one L]
    rw [← Real.rpow_add hL]; congr 1; dsimp [t]; ring
  calc _ ≤ (K*L^r)*(D*(2*Q)*L^(-t)) := mul_le_mul hUn hδ (abs_nonneg _) (by dsimp [K]; positivity)
       _ = (2*K*D*(L^r*L^(-t)))*Q := by ring
       _ ≤ (2*K*D*(L^r*L^(-t)))*(4*(S.card:ℝ)*L) :=
          mul_le_mul_of_nonneg_left hden (by dsimp [K]; positivity)
       _ = _ := by rw [← hpow']; ring


/-- Expand the finite rough-tuple mean into the product of the individual
small sieve weights at each prime cofactor. -/
theorem rough_mean_product {r : ℕ} (N : ℤ) (a : Fin r → ℕ) (Q w : ℝ) (hw : 0 ≤ w)
    (hv : ∀ q ∈ (Ioc ⌊Q⌋₊ ⌊2*Q⌋₊).filter Nat.Prime, ∀ i, 0 < (a i:ℤ)*q+N) :
    roughTupleMean N a Q w =
      (∑ q ∈ (Ioc ⌊Q⌋₊ ⌊2*Q⌋₊).filter Nat.Prime,
        ∏ i, (smallNormalizer w*KcShiftP71.Rz w (((a i:ℤ)*q+N).toNat))) /
        ((Ioc ⌊Q⌋₊ ⌊2*Q⌋₊).filter Nat.Prime).card := by
  classical
  let S := (Ioc ⌊Q⌋₊ ⌊2*Q⌋₊).filter Nat.Prime
  let P := ∏ p ∈ primesTo w,p
  let f := fun (q : ℕ) (i : Fin r) => (a i:ℤ)*q+N
  have one (n : ℕ) (hn : 0 < n) : KcShiftP71.Rz w n = 1 ↔ n.Coprime P := by
    rw [KcShiftP71.TypeI.Rz_eq_one_iff _ hn.ne']
    change _ ↔ n.Coprime (∏ p ∈ primesTo w,p)
    rw [Nat.coprime_prod_right_iff]
    constructor
    · intro h p hp
      obtain ⟨hpw,hpr⟩ := mem_filter.mp hp
      apply Nat.Coprime.symm; apply hpr.coprime_iff_not_dvd.mpr
      intro hd; exact (h p hpr hd).not_ge ((Nat.le_floor_iff hw).mp (mem_Ioc.mp hpw).2)
    · intro h p hp hd; by_contra! hle
      have hm : p ∈ primesTo w := mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp.pos,Nat.le_floor hle⟩,hp⟩
      exact hp.coprime_iff_not_dvd.mp (h p hm).symm hd
  have eq (q : ℕ) (hq : q ∈ S) :
      (∏ i, (smallNormalizer w*KcShiftP71.Rz w ((f q i).toNat))) =
      if (∏ i, f q i).natAbs.Coprime P then smallNormalizer w^r else 0 := by
    rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
    have hprod : (∏ i, f q i).natAbs = ∏ i, (f q i).toNat := by
      have hcast : (∏ i, f q i) = ((∏ i, (f q i).toNat : ℕ):ℤ) := by
        push_cast
        apply prod_congr rfl
        intro i _; exact (Int.toNat_of_nonneg (hv q hq i).le).symm
      rw [hcast,Int.natAbs_natCast]
    have hiff : (∏ i, f q i).natAbs.Coprime P ↔ ∀ i, (f q i).toNat.Coprime P := by
      rw [hprod,Nat.coprime_prod_left_iff]; simp only [mem_univ,forall_true_left]
    split_ifs with hp
    · have h := hiff.mp hp
      have ho (i : Fin r) := (one _ (show 0 < (f q i).toNat by have h : 0 < f q i := hv q hq i; omega)).mpr (h i)
      simp only [ho,prod_const_one,mul_one]
    · obtain ⟨i,hi⟩ := not_forall.mp (fun h => hp (hiff.mpr h))
      have hz := (KcShiftP71.TypeI.Rz_eq_zero_or_one w ((f q i).toNat)).resolve_right
        (fun hh => hi ((one _ (show 0 < (f q i).toNat by have h : 0 < f q i := hv q hq i; omega)).mp hh))
      have hz' : (∏ j, KcShiftP71.Rz w (f q j).toNat) = 0 := prod_eq_zero (mem_univ i) hz
      rw [hz',mul_zero]
  change smallNormalizer w^r * ((S.filter fun q => (∏ i, f q i).natAbs.Coprime P).card:ℝ)/S.card = _/_
  congr 1
  rw [sum_congr rfl eq,←sum_filter,sum_const,nsmul_eq_mul,mul_comm]

end KcShiftTuple
