import Mathlib
import Conjectures.Goldbach.ChenProgressionsNThirtieth.Core
import Conjectures.Goldbach.ChenProgressionsNThirtieth.BjsBridge
import Conjectures.Goldbach.ChenProgressionsNThirtieth.ExceptionalModuli
import Conjectures.Goldbach.ChenProgressionsNThirtieth.Mertens
import Conjectures.Goldbach.ChenProgressionsNThirtieth.SwitchBoxes
import Conjectures.Goldbach.ChenProgressionsNThirtieth.SieveDirect

open scoped BigOperators
open Finset Filter BuchstabSwitching ChenCore BjsBridge ChenMertens SwitchBoxes SieveDirect

namespace SieveEval

/-! ### 1. Switched Remainder Error and Basic Helpers -/

/-- Modulus-only switched sieve remainder error (independent of residue class `a`). -/
noncomputable def switchRemError (N d : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 ⌊(N : ℝ) ^ ChenCore.θ⌋₊, SwitchBoxes.switchBoxErrorSum N (d * k)

theorem switchRemError_nonneg (N d : ℕ) : 0 ≤ switchRemError N d :=
  Finset.sum_nonneg fun _ _ => SwitchBoxes.switchBoxErrorSum_nonneg N _

private lemma totalSwitchMass_nonneg (N : ℕ) : 0 ≤ SwitchBoxes.totalSwitchMass N := by
  unfold SwitchBoxes.totalSwitchMass
  refine List.sum_nonneg fun x hx => ?_
  rcases List.mem_map.mp hx with ⟨v, hv, rfl⟩
  exact mul_nonneg (SwitchBoxes.posSwitchOccs_weightW_pos hv).le
    (Finset.sum_nonneg fun _ _ => SwitchBoxes.switchWeight_nonneg N v _)

private lemma realSwitchIntegral_nonneg : 0 ≤ BjsBridge.realSwitchIntegral := by
  unfold BjsBridge.realSwitchIntegral
  have hθ : 0 < ChenCore.θ := by unfold ChenCore.θ; norm_num
  refine mul_nonneg (by positivity) (List.sum_nonneg fun x hx => ?_)
  rcases List.mem_map.mp hx with ⟨v, hv, rfl⟩
  have hmem := (ChenCore.mem_allSwitchOccs_iff v).mp hv
  have hne : v ≠ [] := by intro h; subst h; simp at hmem
  have hJ : 0 ≤ BjsBridge.switchOccJ v := by
    unfold BjsBridge.switchOccJ
    exact div_nonneg (SwitchBoxes.switchSliceIntegral_basic v hne hmem.2.2.1 1).1
      (Nat.cast_nonneg _)
  exact mul_nonneg (le_max_right _ _) hJ

private def distToN (N m : ℕ) : ℕ :=
  if m ≤ N then N - m else m - N

private lemma distToN_le {N m : ℕ} (hm : m ≤ 2 * N) : distToN N m ≤ N := by
  unfold distToN; split_ifs <;> omega

private lemma distToN_of_le {N m : ℕ} (hm : m ≤ N) : distToN N m = N - m := by
  simp [distToN, hm]

private lemma dvd_distToN_iff (N m k : ℕ) : k ∣ distToN N m ↔ (m ≡ N [MOD k]) := by
  unfold distToN
  split_ifs with h
  · constructor
    · intro hd
      have h1 := (Nat.modEq_zero_iff_dvd.mpr hd).add_right m
      rw [Nat.sub_add_cancel h, zero_add] at h1
      exact h1.symm
    · intro hm
      exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' m
        (by rw [Nat.sub_add_cancel h, zero_add]; exact hm.symm))
  · have hle : N ≤ m := by omega
    constructor
    · intro hd
      have h1 := (Nat.modEq_zero_iff_dvd.mpr hd).add_right N
      rw [Nat.sub_add_cancel hle, zero_add] at h1
      exact h1
    · intro hm
      exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' N
        (by rw [Nat.sub_add_cancel hle, zero_add]; exact hm))

private lemma shiftedCand_modEq_se {N d a m : ℕ} (hN : 4 ≤ N) (hdN : d ≤ N) (ha : a < d)
    (hm : m ∈ ChenCore.shiftedCand N d a) : m ≡ N - a [MOD d] := by
  rcases Finset.mem_image.mp hm with ⟨p, hp, rfl⟩
  rcases Finset.mem_filter.mp hp with ⟨hIcc, _, hpmod, _⟩
  have hpN : p ≤ N := by have := (Finset.mem_Icc.mp hIcc).2; omega
  have hpa : p ≡ a [MOD d] := by
    change Nat.mod p d = Nat.mod a d
    rw [show Nat.mod a d = a from Nat.mod_eq_of_lt ha]
    exact hpmod
  have hadd : (N - p) + p ≡ (N - a) + a [MOD d] := by
    rw [Nat.sub_add_cancel hpN, Nat.sub_add_cancel (by omega : a ≤ N)]
  exact Nat.ModEq.add_right_cancel hpa hadd

private lemma prod_totient_of_prime_finset_se {R : Finset ℕ} (hR : ∀ p ∈ R, p.Prime) :
    (∏ p ∈ R, p).totient = ∏ p ∈ R, (p - 1) := by
  induction R using Finset.induction_on with
  | empty => simp
  | insert p s hps ih =>
    have hp := hR p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hR q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) :=
      Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes hp (hs q hq)).mpr (fun h => hps (h ▸ hq))
    rw [Finset.prod_insert hps, Finset.prod_insert hps, Nat.totient_mul hcop,
      Nat.totient_prime hp, ih hs]

private lemma gProd_chenG_eq_inv_totient_se {R : Finset ℕ}
    (hR : ∀ p ∈ R, p.Prime ∧ 2 < p) :
    gProd ChenCore.chenG (∏ p ∈ R, p) = 1 / (((∏ p ∈ R, p).totient : ℕ) : ℝ) := by
  unfold gProd
  rw [SieveDirect.primeFactors_prod_of_prime_sd (fun p hp => (hR p hp).1),
    prod_totient_of_prime_finset_se (fun p hp => (hR p hp).1),
    Nat.cast_prod, one_div, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp2 := (hR p hp).2
  simp only [ChenCore.chenG, hp2, ↓reduceIte, one_div,
    Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]

private lemma prod_union_injOn_se {Q P' : Finset ℕ} (hdisj : Disjoint Q P')
    (hprime : ∀ p ∈ Q ∪ P', p.Prime) (W : Finset ℕ → Prop) [DecidablePred W] :
    Set.InjOn (fun ST : Finset ℕ × Finset ℕ => ∏ p ∈ ST.1 ∪ ST.2, p)
      ((Q.powerset ×ˢ P'.powerset.filter W : Finset (Finset ℕ × Finset ℕ)) :
        Set (Finset ℕ × Finset ℕ)) := by
  rintro ⟨S₁, T₁⟩ h₁ ⟨S₂, T₂⟩ h₂ heq
  rcases Finset.mem_product.mp h₁ with ⟨hS₁, hT₁⟩
  rcases Finset.mem_product.mp h₂ with ⟨hS₂, hT₂⟩
  have hS₁Q := Finset.mem_powerset.mp hS₁
  have hS₂Q := Finset.mem_powerset.mp hS₂
  have hT₁P := Finset.mem_powerset.mp (Finset.mem_filter.mp hT₁).1
  have hT₂P := Finset.mem_powerset.mp (Finset.mem_filter.mp hT₂).1
  have hun : S₁ ∪ T₁ = S₂ ∪ T₂ := by
    rw [← SieveDirect.primeFactors_prod_of_prime_sd
        (fun p hp => hprime p (Finset.union_subset_union hS₁Q hT₁P hp)),
      ← SieveDirect.primeFactors_prod_of_prime_sd
        (fun p hp => hprime p (Finset.union_subset_union hS₂Q hT₂P hp))]
    exact congrArg Nat.primeFactors heq
  have hS : S₁ = S₂ := by
    ext p; constructor <;> intro hp
    · rcases Finset.mem_union.mp (hun ▸ Finset.mem_union_left T₁ hp) with h | h
      · exact h
      · exact absurd (hT₂P h) (Finset.disjoint_left.mp hdisj (hS₁Q hp))
    · rcases Finset.mem_union.mp (hun.symm ▸ Finset.mem_union_left T₂ hp) with h | h
      · exact h
      · exact absurd (hT₁P h) (Finset.disjoint_left.mp hdisj (hS₂Q hp))
  have hT : T₁ = T₂ := by
    ext p; constructor <;> intro hp
    · rcases Finset.mem_union.mp (hun ▸ Finset.mem_union_right S₁ hp) with h | h
      · exact absurd (hT₁P hp) (Finset.disjoint_left.mp hdisj (hS₂Q h))
      · exact h
    · rcases Finset.mem_union.mp (hun.symm ▸ Finset.mem_union_right S₂ hp) with h | h
      · exact absurd (hT₂P hp) (Finset.disjoint_left.mp hdisj (hS₁Q h))
      · exact h
  rw [hS, hT]

/-! ### 2. Fiber Weight on `distToN N m` and Exact Sieve Mass Identities -/

private noncomputable def switchFiberWeight (N d a : ℕ) (n : ℕ) : ℝ :=
  ∑ m ∈ (Finset.Icc 1 (2 * N)).filter
      (fun m => Nat.mod m d = Nat.mod (N - a) d ∧ distToN N m = n),
    SwitchBoxes.totalSwitchWeight N m

private lemma switchFiberWeight_nonneg (N d a n : ℕ) : 0 ≤ switchFiberWeight N d a n :=
  Finset.sum_nonneg fun m _ => SwitchBoxes.totalSwitchWeight_nonneg N m

private lemma sum_switchFiberWeight_filter (N d a : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ∑ n ∈ (Finset.range (N + 1)).filter P, switchFiberWeight N d a n =
      ∑ m ∈ (Finset.Icc 1 (2 * N)).filter
          (fun m => Nat.mod m d = Nat.mod (N - a) d ∧ P (distToN N m)),
        SwitchBoxes.totalSwitchWeight N m := by
  let S := (Finset.Icc 1 (2 * N)).filter
    (fun m => Nat.mod m d = Nat.mod (N - a) d ∧ P (distToN N m))
  have hmaps : ∀ m ∈ S, distToN N m ∈ (Finset.range (N + 1)).filter P := fun m hm => by
    rcases Finset.mem_filter.mp hm with ⟨hmI, _, hP⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (distToN_le (Finset.mem_Icc.mp hmI).2)), hP⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun m => SwitchBoxes.totalSwitchWeight N m)]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hPn : P n := (Finset.mem_filter.mp hn).2
  unfold switchFiberWeight
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext m
  simp only [S, Finset.mem_filter]
  constructor
  · rintro ⟨hmI, hmod, hdist⟩
    exact ⟨⟨hmI, hmod, hdist.symm ▸ hPn⟩, hdist⟩
  · rintro ⟨⟨hmI, hmod, _⟩, hdist⟩
    exact ⟨hmI, hmod, hdist⟩

private lemma sieveDivMass_switchFiberWeight_eq {N d a k c : ℕ}
    (hclt : c < d * k)
    (hcrt : ∀ m : ℕ, (m ≡ N - a [MOD d]) ∧ (m ≡ N [MOD k]) ↔ (m ≡ c [MOD d * k])) :
    sieveDivMass (Finset.range (N + 1)) (switchFiberWeight N d a) k =
      ∑ m ∈ Finset.Icc 1 (2 * N),
        if Nat.mod m (d * k) = c then SwitchBoxes.totalSwitchWeight N m else 0 := by
  unfold sieveDivMass
  rw [sum_switchFiberWeight_filter N d a (fun n => k ∣ n), Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hiff : (Nat.mod m d = Nat.mod (N - a) d ∧ k ∣ distToN N m) ↔
      Nat.mod m (d * k) = c := by
    have h1 : Nat.mod m d = Nat.mod (N - a) d ↔ (m ≡ N - a [MOD d]) := Iff.rfl
    have h2 : k ∣ distToN N m ↔ (m ≡ N [MOD k]) := dvd_distToN_iff N m k
    have h3 : Nat.mod m (d * k) = c ↔ (m ≡ c [MOD d * k]) := by
      change Nat.mod m (d * k) = c ↔ Nat.mod m (d * k) = Nat.mod c (d * k)
      rw [show Nat.mod c (d * k) = c from Nat.mod_eq_of_lt hclt]
    rw [h1, h2, h3]
    exact hcrt m
  by_cases h : Nat.mod m (d * k) = c
  · simp [hiff, h]
  · simp [hiff, h]

private lemma sieveCount_switchFiberWeight_ge {N d a : ℕ} {z : ℝ}
    (hN : 4 ≤ N) (hdN : d ≤ N) (ha : a < d) :
    ∑ m ∈ (ChenCore.roughSqfreeGe3Cand N d a).filter
        (fun m => ChenCore.occVec N m ∈ ChenCore.allSwitchOccs ∧ z ≤ ((N - m : ℕ) : ℝ)),
        max (ChenCore.weightW (ChenCore.occVec N m)) 0 ≤
      sieveCount (Finset.range (N + 1)) (switchFiberWeight N d a) (ChenCore.siftPrimes N d z) := by
  let S := (ChenCore.roughSqfreeGe3Cand N d a).filter
    (fun m => ChenCore.occVec N m ∈ ChenCore.allSwitchOccs ∧ z ≤ ((N - m : ℕ) : ℝ))
  let T := (Finset.Icc 1 (2 * N)).filter
    (fun m => Nat.mod m d = Nat.mod (N - a) d ∧
      ∀ q ∈ ChenCore.siftPrimes N d z, ¬ q ∣ distToN N m)
  have hsub : S ⊆ T := by
    intro m hm
    rcases Finset.mem_filter.mp hm with ⟨hm3, _, hzle⟩
    have hmR : m ∈ ChenCore.roughCand N d a := (Finset.mem_filter.mp hm3).1
    have hmsh : m ∈ ChenCore.shiftedCand N d a := (Finset.mem_filter.mp hmR).1
    have hbd := ChenCore.shiftedCand_mem_bounds hN hmsh
    have hmod : Nat.mod m d = Nat.mod (N - a) d := shiftedCand_modEq_se hN hdN ha hmsh
    rcases Finset.mem_image.mp hmsh with ⟨p, hp, rfl⟩
    rcases Finset.mem_filter.mp hp with ⟨hpIcc, hpP, _, _⟩
    have hpN : p ≤ N := by have := (Finset.mem_Icc.mp hpIcc).2; omega
    have hdist : distToN N (N - p) = p := by
      rw [distToN_of_le (Nat.sub_le N p), Nat.sub_sub_self hpN]
    have hpz : z ≤ (p : ℝ) := by rwa [Nat.sub_sub_self hpN] at hzle
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hmod, ?_⟩
    intro q hq hqdiv
    rw [hdist] at hqdiv
    rcases Finset.mem_filter.mp hq with ⟨hqR, hqP, _, _⟩
    have hqlt : (q : ℝ) < z := Nat.lt_ceil.mp (Finset.mem_range.mp hqR)
    have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hqP hpP).mp hqdiv
    subst hqp
    linarith
  have hstep1 : ∑ m ∈ S, max (ChenCore.weightW (ChenCore.occVec N m)) 0 ≤
      ∑ m ∈ S, SwitchBoxes.totalSwitchWeight N m :=
    Finset.sum_le_sum fun m hm =>
      SwitchBoxes.max_weightW_le_totalSwitchWeight hN
        (Finset.mem_filter.mp hm).1 (Finset.mem_filter.mp hm).2.1
  have hstep2 : ∑ m ∈ S, SwitchBoxes.totalSwitchWeight N m ≤
      ∑ m ∈ T, SwitchBoxes.totalSwitchWeight N m :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ =>
      SwitchBoxes.totalSwitchWeight_nonneg N m
  have hstep3 : sieveCount (Finset.range (N + 1)) (switchFiberWeight N d a)
      (ChenCore.siftPrimes N d z) = ∑ m ∈ T, SwitchBoxes.totalSwitchWeight N m := by
    unfold sieveCount
    exact sum_switchFiberWeight_filter N d a (fun n => ∀ q ∈ ChenCore.siftPrimes N d z, ¬ q ∣ n)
  linarith

/-! ### 3. Uniform Small-Error Bounds -/

private lemma out_of_box_sum_small {δ : ℝ} (hδ : 0 < δ) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N d a : ℕ,
      N₀ ≤ N → 1 ≤ d → d ^ 30 ≤ N → a < d →
      ∑ m ∈ (ChenCore.roughSqfreeGe3Cand N d a).filter
          (fun m => ChenCore.occVec N m ∉ ChenCore.allSwitchOccs),
          max (ChenCore.weightW (ChenCore.occVec N m)) 0 ≤
        δ * ChenCore.mainScale N d := by
  obtain ⟨Na, hNa4, hNa⟩ := SieveDirect.exists_nat_log_pow_le_rpow
    (c := δ / (16 * 576)) (α := 1 / 1000) (by positivity) (by norm_num) 2
  obtain ⟨Nb, _, hNb⟩ := SieveDirect.exists_nat_log_pow_le_rpow
    (c := δ / (16 * 576)) (α := 29 / 30) (by positivity) (by norm_num) 2
  refine ⟨max Na Nb, le_trans hNa4 (le_max_left _ _), fun N d a hN hd1 hd30 ha => ?_⟩
  have hNaN : Na ≤ N := (le_max_left _ _).trans hN
  have hNbN : Nb ≤ N := (le_max_right _ _).trans hN
  have hN4 : 4 ≤ N := hNa4.trans hNaN
  have hdN : d ≤ N := (Nat.le_self_pow (by decide : 30 ≠ 0) d).trans hd30
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hraw := SwitchBoxes.sum_roughSqfreeGe3_not_mem_allSwitchOccs_le hN4 hd1 hdN ha
  have hp1 : 576 * ((N : ℝ) ^ (999 / 1000 : ℝ) / (d : ℝ)) ≤
      (δ / 4) * (N : ℝ) / ((d : ℝ) * (Real.log (N : ℝ)) ^ 2) := by
    have hmul : 576 * (Real.log (N : ℝ)) ^ 2 ≤ (δ / 16) * (N : ℝ) ^ (1 / 1000 : ℝ) := by
      have h := mul_le_mul_of_nonneg_left (hNa N hNaN) (by norm_num : (0 : ℝ) ≤ 576)
      linarith [show (576 : ℝ) * (δ / (16 * 576) * (N : ℝ) ^ (1 / 1000 : ℝ)) =
        (δ / 16) * (N : ℝ) ^ (1 / 1000 : ℝ) by ring]
    rw [le_div_iff₀ (mul_pos hdpos (sq_pos_of_pos hlog))]
    calc 576 * ((N : ℝ) ^ (999 / 1000 : ℝ) / (d : ℝ)) * ((d : ℝ) * (Real.log (N : ℝ)) ^ 2)
        = (N : ℝ) ^ (999 / 1000 : ℝ) * (576 * (Real.log (N : ℝ)) ^ 2) := by
            field_simp [hdpos.ne']
      _ ≤ (N : ℝ) ^ (999 / 1000 : ℝ) * ((δ / 16) * (N : ℝ) ^ (1 / 1000 : ℝ)) :=
            mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = (δ / 16) * ((N : ℝ) ^ (999 / 1000 : ℝ) * (N : ℝ) ^ (1 / 1000 : ℝ)) := by ring
      _ = (δ / 16) * (N : ℝ) := by
            rw [← Real.rpow_add hNpos, show (999 / 1000 : ℝ) + 1 / 1000 = 1 by norm_num,
              Real.rpow_one]
      _ ≤ (δ / 4) * (N : ℝ) := by nlinarith
  have hp2 : (576 : ℝ) ≤ (δ / 4) * (N : ℝ) / ((d : ℝ) * (Real.log (N : ℝ)) ^ 2) := by
    have hmul : 576 * (Real.log (N : ℝ)) ^ 2 ≤ (δ / 16) * (N : ℝ) ^ (29 / 30 : ℝ) := by
      have h := mul_le_mul_of_nonneg_left (hNb N hNbN) (by norm_num : (0 : ℝ) ≤ 576)
      linarith [show (576 : ℝ) * (δ / (16 * 576) * (N : ℝ) ^ (29 / 30 : ℝ)) =
        (δ / 16) * (N : ℝ) ^ (29 / 30 : ℝ) by ring]
    rw [le_div_iff₀ (mul_pos hdpos (sq_pos_of_pos hlog))]
    calc (576 : ℝ) * ((d : ℝ) * (Real.log (N : ℝ)) ^ 2)
        = (d : ℝ) * (576 * (Real.log (N : ℝ)) ^ 2) := by ring
      _ ≤ (N : ℝ) ^ (1 / 30 : ℝ) * ((δ / 16) * (N : ℝ) ^ (29 / 30 : ℝ)) :=
            mul_le_mul (SieveDirect.d_le_rpow_thirtieth hd30) hmul (by positivity) (by positivity)
      _ = (δ / 16) * ((N : ℝ) ^ (1 / 30 : ℝ) * (N : ℝ) ^ (29 / 30 : ℝ)) := by ring
      _ = (δ / 16) * (N : ℝ) := by
            rw [← Real.rpow_add hNpos, show (1 / 30 : ℝ) + 29 / 30 = 1 by norm_num, Real.rpow_one]
      _ ≤ (δ / 4) * (N : ℝ) := by nlinarith
  have htot : 576 * ((N : ℝ) ^ (999 / 1000 : ℝ) / (d : ℝ) + 1) ≤
      δ * ((1 / 2 : ℝ) * (N : ℝ) / ((d : ℝ) * (Real.log (N : ℝ)) ^ 2)) := by
    have : (δ / 4) * (N : ℝ) / ((d : ℝ) * (Real.log (N : ℝ)) ^ 2) +
        (δ / 4) * (N : ℝ) / ((d : ℝ) * (Real.log (N : ℝ)) ^ 2) =
        δ * ((1 / 2 : ℝ) * (N : ℝ) / ((d : ℝ) * (Real.log (N : ℝ)) ^ 2)) := by ring
    linarith
  exact hraw.trans (htot.trans (mul_le_mul_of_nonneg_left
    (SieveDirect.mainScale_ge_div (by omega) hd1) hδ.le))

private lemma small_prime_sum_small {δ : ℝ} (hδ : 0 < δ) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N d a : ℕ,
      N₀ ≤ N → 1 ≤ d → d ^ 30 ≤ N →
      ∑ m ∈ (ChenCore.roughSqfreeGe3Cand N d a).filter
          (fun m => ChenCore.occVec N m ∈ ChenCore.allSwitchOccs ∧
            ((N - m : ℕ) : ℝ) < (N : ℝ) ^ (ChenCore.θ / 2)),
          max (ChenCore.weightW (ChenCore.occVec N m)) 0 ≤
        δ * ChenCore.mainScale N d := by
  obtain ⟨N₀, hN₀4, hN₀⟩ := SieveDirect.exists_nat_log_pow_le_rpow
    (c := δ / (2 * 1152)) (α := 1 - 1 / 30 - ChenCore.θ / 2)
    (by positivity) (by unfold ChenCore.θ; norm_num) 2
  refine ⟨N₀, hN₀4, fun N d a hN hd1 hd30 => ?_⟩
  have hN4 : 4 ≤ N := hN₀4.trans hN
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  set z : ℝ := (N : ℝ) ^ (ChenCore.θ / 2)
  have hz_ge1 : 1 ≤ z := Real.one_le_rpow hN1.le (by unfold ChenCore.θ; norm_num)
  let S := (ChenCore.roughSqfreeGe3Cand N d a).filter
    (fun m => ChenCore.occVec N m ∈ ChenCore.allSwitchOccs ∧ ((N - m : ℕ) : ℝ) < z)
  have hterm : ∀ m ∈ S, max (ChenCore.weightW (ChenCore.occVec N m)) 0 ≤ 576 := fun m hm => by
    have hmR : m ∈ ChenCore.roughCand N d a :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1
    have hlen : (ChenCore.occVec N m).length ≤ 15 := by
      rw [ChenCore.occVec_length]
      exact ChenCore.primeFactors_card_le_15_of_roughCand hN4 hmR
    exact max_le ((le_abs_self _).trans (ChenCore.abs_weightW_le_576 hlen)) (by norm_num)
  have hcard : S.card ≤ Nat.ceil z := by
    refine (Finset.card_le_card_of_injOn (fun m => N - m)
      (s := S) (t := Finset.range (Nat.ceil z))
      (fun m hm => Finset.mem_range.mpr (Nat.lt_ceil.mpr (Finset.mem_filter.mp hm).2.2))
      (fun m₁ hm₁ m₂ hm₂ heq => by
        have h1 : m₁ ≤ N := (ChenCore.shiftedCand_mem_bounds hN4
          (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm₁).1).1).1).2.2.le
        have h2 : m₂ ≤ N := (ChenCore.shiftedCand_mem_bounds hN4
          (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm₂).1).1).1).2.2.le
        dsimp only at heq
        omega)).trans (by simp)
  have hcardR : (S.card : ℝ) ≤ 2 * z := by
    have h1 : (S.card : ℝ) ≤ (Nat.ceil z : ℝ) := by exact_mod_cast hcard
    have h2 : (Nat.ceil z : ℝ) < z + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have hsum : ∑ m ∈ S, max (ChenCore.weightW (ChenCore.occVec N m)) 0 ≤ 1152 * z := by
    calc ∑ m ∈ S, max (ChenCore.weightW (ChenCore.occVec N m)) 0
        ≤ ∑ _m ∈ S, (576 : ℝ) := Finset.sum_le_sum hterm
      _ = 576 * (S.card : ℝ) := by simp [mul_comm]
      _ ≤ 576 * (2 * z) := mul_le_mul_of_nonneg_left hcardR (by norm_num)
      _ = 1152 * z := by ring
  have hmul : 1152 * (Real.log (N : ℝ)) ^ 2 ≤ (δ / 2) * (N : ℝ) ^ (1 - 1 / 30 - ChenCore.θ / 2) := by
    have h := mul_le_mul_of_nonneg_left (hN₀ N hN) (by norm_num : (0 : ℝ) ≤ 1152)
    linarith [show (1152 : ℝ) * (δ / (2 * 1152) * (N : ℝ) ^ (1 - 1 / 30 - ChenCore.θ / 2)) =
      (δ / 2) * (N : ℝ) ^ (1 - 1 / 30 - ChenCore.θ / 2) by ring]
  have hbd : 1152 * z ≤ δ * ((1 / 2 : ℝ) * (N : ℝ) / ((d : ℝ) * (Real.log (N : ℝ)) ^ 2)) := by
    rw [show δ * ((1 / 2 : ℝ) * (N : ℝ) / ((d : ℝ) * (Real.log (N : ℝ)) ^ 2)) =
        (δ / 2) * (N : ℝ) / ((d : ℝ) * (Real.log (N : ℝ)) ^ 2) by ring,
      le_div_iff₀ (mul_pos hdpos (sq_pos_of_pos hlog))]
    calc 1152 * z * ((d : ℝ) * (Real.log (N : ℝ)) ^ 2)
        = z * (d : ℝ) * (1152 * (Real.log (N : ℝ)) ^ 2) := by ring
      _ ≤ z * (N : ℝ) ^ (1 / 30 : ℝ) * ((δ / 2) * (N : ℝ) ^ (1 - 1 / 30 - ChenCore.θ / 2)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (SieveDirect.d_le_rpow_thirtieth hd30) (by positivity))
              hmul (by positivity) (by positivity)
      _ = (δ / 2) * ((N : ℝ) ^ (ChenCore.θ / 2) * (N : ℝ) ^ (1 / 30 : ℝ) *
            (N : ℝ) ^ (1 - 1 / 30 - ChenCore.θ / 2)) := by dsimp [z]; ring
      _ = (δ / 2) * (N : ℝ) := by
            rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos,
              show ChenCore.θ / 2 + 1 / 30 + (1 - 1 / 30 - ChenCore.θ / 2) = 1 by ring,
              Real.rpow_one]
  exact hsum.trans (hbd.trans (mul_le_mul_of_nonneg_left
    (SieveDirect.mainScale_ge_div (by omega) hd1) hδ.le))

private lemma coprime_tail_sum_small {C_ap δ : ℝ} (hCap : 0 < C_ap) (hδ : 0 < δ) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N d : ℕ,
      N₀ ≤ N → 1 ≤ d →
      C_ap * (N : ℝ) ^ (1 - ChenCore.t0 / 2) *
          (Real.log (N : ℝ)) ^ (15 * (SwitchBoxes.gridB + 1) + 1) *
          (∑ k ∈ Finset.Icc 1 ⌊(N : ℝ) ^ ChenCore.θ⌋₊, (1 : ℝ) / ((d * k).totient : ℝ)) ≤
        δ * ChenCore.mainScale N d := by
  let K_c : ℝ := C_ap * (2 * Real.exp 1)
  have hKc : 0 < K_c := by dsimp [K_c]; positivity
  obtain ⟨N₀, hN₀4, hN₀⟩ := SieveDirect.exists_nat_log_pow_le_rpow
    (c := δ / (2 * K_c)) (α := ChenCore.t0 / 2)
    (by positivity) (by unfold ChenCore.t0; norm_num) (15 * (SwitchBoxes.gridB + 1) + 4)
  refine ⟨N₀, hN₀4, fun N d hN hd1 => ?_⟩
  have hN4 : 4 ≤ N := hN₀4.trans hN
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlog_ge1 : 1 ≤ Real.log (N : ℝ) := (Real.log_exp 1).symm.trans_le
    (Real.log_le_log (Real.exp_pos 1)
      ((by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 4).trans (by exact_mod_cast hN4)))
  have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
  have hphi_pos : 0 < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  set D : ℕ := ⌊(N : ℝ) ^ ChenCore.θ⌋₊
  have hD1 : 1 ≤ D := Nat.le_floor
    (by simpa using Real.one_le_rpow hN1.le (by unfold ChenCore.θ; norm_num))
  have hD_leN : (D : ℝ) ≤ (N : ℝ) :=
    (Nat.floor_le (by positivity)).trans
      (Real.rpow_le_self_of_one_le hN1.le (by unfold ChenCore.θ; norm_num))
  have hlogD : 1 + Real.log (D : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    linarith [Real.log_le_log (by exact_mod_cast hD1 : (0 : ℝ) < (D : ℝ)) hD_leN]
  have hsum_tot : ∑ k ∈ Finset.Icc 1 D, (1 : ℝ) / ((d * k).totient : ℝ) ≤
      (2 * Real.exp 1) * Real.log (N : ℝ) / (d.totient : ℝ) :=
    (ExceptionalModuli.sum_inv_totient_mul_le d D hd1 hD1).trans
      (div_le_div_of_nonneg_right
        (by nlinarith [Real.exp_pos 1]) hphi_pos.le)
  have hmul : K_c * (Real.log (N : ℝ)) ^ (15 * (SwitchBoxes.gridB + 1) + 4) ≤
      (δ / 2) * (N : ℝ) ^ (ChenCore.t0 / 2) := by
    have h := mul_le_mul_of_nonneg_left (hN₀ N hN) hKc.le
    have hid : K_c * (δ / (2 * K_c) * (N : ℝ) ^ (ChenCore.t0 / 2)) =
        (δ / 2) * (N : ℝ) ^ (ChenCore.t0 / 2) := by field_simp [hKc.ne']
    linarith
  have hstep1 : C_ap * (N : ℝ) ^ (1 - ChenCore.t0 / 2) *
        (Real.log (N : ℝ)) ^ (15 * (SwitchBoxes.gridB + 1) + 1) *
        (∑ k ∈ Finset.Icc 1 D, (1 : ℝ) / ((d * k).totient : ℝ)) ≤
      K_c * (N : ℝ) ^ (1 - ChenCore.t0 / 2) *
        (Real.log (N : ℝ)) ^ (15 * (SwitchBoxes.gridB + 1) + 2) / (d.totient : ℝ) := by
    calc C_ap * (N : ℝ) ^ (1 - ChenCore.t0 / 2) *
            (Real.log (N : ℝ)) ^ (15 * (SwitchBoxes.gridB + 1) + 1) *
            (∑ k ∈ Finset.Icc 1 D, (1 : ℝ) / ((d * k).totient : ℝ))
        ≤ C_ap * (N : ℝ) ^ (1 - ChenCore.t0 / 2) *
            (Real.log (N : ℝ)) ^ (15 * (SwitchBoxes.gridB + 1) + 1) *
            ((2 * Real.exp 1) * Real.log (N : ℝ) / (d.totient : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_tot (by positivity)
      _ = K_c * (N : ℝ) ^ (1 - ChenCore.t0 / 2) *
            (Real.log (N : ℝ)) ^ (15 * (SwitchBoxes.gridB + 1) + 2) / (d.totient : ℝ) := by
          dsimp [K_c]; rw [pow_succ]; ring
  have hstep2 : K_c * (N : ℝ) ^ (1 - ChenCore.t0 / 2) *
        (Real.log (N : ℝ)) ^ (15 * (SwitchBoxes.gridB + 1) + 2) / (d.totient : ℝ) ≤
      (δ / 2) * (N : ℝ) / ((d.totient : ℝ) * (Real.log (N : ℝ)) ^ 2) := by
    rw [div_le_div_iff₀ hphi_pos (mul_pos hphi_pos (sq_pos_of_pos hlog_pos))]
    have hpow4 : (Real.log (N : ℝ)) ^ (15 * (SwitchBoxes.gridB + 1) + 2) *
        (Real.log (N : ℝ)) ^ 2 =
        (Real.log (N : ℝ)) ^ (15 * (SwitchBoxes.gridB + 1) + 4) := by
      rw [← pow_add]
    calc K_c * (N : ℝ) ^ (1 - ChenCore.t0 / 2) *
            (Real.log (N : ℝ)) ^ (15 * (SwitchBoxes.gridB + 1) + 2) *
            ((d.totient : ℝ) * (Real.log (N : ℝ)) ^ 2)
        = (d.totient : ℝ) * (N : ℝ) ^ (1 - ChenCore.t0 / 2) *
            (K_c * (Real.log (N : ℝ)) ^ (15 * (SwitchBoxes.gridB + 1) + 4)) := by
          rw [← hpow4]; ring
      _ ≤ (d.totient : ℝ) * (N : ℝ) ^ (1 - ChenCore.t0 / 2) *
            ((δ / 2) * (N : ℝ) ^ (ChenCore.t0 / 2)) :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = (δ / 2) * ((N : ℝ) ^ (1 - ChenCore.t0 / 2) * (N : ℝ) ^ (ChenCore.t0 / 2)) *
            (d.totient : ℝ) := by ring
      _ = (δ / 2) * (N : ℝ) * (d.totient : ℝ) := by
          rw [← Real.rpow_add hNpos, show (1 - ChenCore.t0 / 2) + ChenCore.t0 / 2 = 1 by ring,
            Real.rpow_one]
  have hms : (1 / 2 : ℝ) * (N : ℝ) / ((d.totient : ℝ) * (Real.log (N : ℝ)) ^ 2) ≤
      ChenCore.mainScale N d := by
    unfold ChenCore.mainScale
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (ChenCore.singularFactor_ge_half N d) hNpos.le)
      (by positivity)
  have hstep3 : (δ / 2) * (N : ℝ) / ((d.totient : ℝ) * (Real.log (N : ℝ)) ^ 2) ≤
      δ * ChenCore.mainScale N d := by
    have := mul_le_mul_of_nonneg_left hms hδ.le
    linarith [show δ * ((1 / 2 : ℝ) * (N : ℝ) / ((d.totient : ℝ) * (Real.log (N : ℝ)) ^ 2)) =
      (δ / 2) * (N : ℝ) / ((d.totient : ℝ) * (Real.log (N : ℝ)) ^ 2) by ring]
  exact hstep1.trans (hstep2.trans hstep3)

/-! ### 4. Switched Remainder Bound and Main Upper Sieve Theorem -/

private lemma riRem_switch_le {N d a : ℕ} {u₀ z D_sieve C_ap : ℝ}
    {Q P' : Finset ℕ} (hdisj : Disjoint Q P') (hQP : Q ∪ P' = ChenCore.siftPrimes N d z)
    (hQ_sub : Q ⊆ SieveDirect.smallPrimeSet u₀)
    (hN : 4 ≤ N) (hd1 : 1 ≤ d) (hd30 : d ^ 30 ≤ N)
    (hcop2 : Nat.Coprime (N - a) d)
    (hD_eq : D_sieve = (N : ℝ) ^ ChenCore.θ / SieveDirect.prodSmallPrimes u₀)
    (hCap : 0 ≤ C_ap)
    (hap : ∀ q c : ℕ, 1 ≤ q → (q : ℝ) ≤ (N : ℝ) → c < q → Nat.Coprime c q →
      |(∑ m ∈ Finset.Icc 1 (2 * N),
          if Nat.mod m q = c then SwitchBoxes.totalSwitchWeight N m else 0)
        - SwitchBoxes.totalSwitchMass N / (q.totient : ℝ)| ≤
        SwitchBoxes.switchBoxErrorSum N q +
          C_ap * (N : ℝ) ^ (1 - ChenCore.t0 / 2) *
            (Real.log (N : ℝ)) ^ (15 * (SwitchBoxes.gridB + 1) + 1) / (q.totient : ℝ))
    (hW_bound : ∀ S ∈ Q.powerset, ∀ T ∈ P'.powerset.filter (DPlus D_sieve),
      ((∏ p ∈ S ∪ T, p : ℕ) : ℝ) < (∏ q ∈ Q, (q : ℝ)) * D_sieve) :
    SieveDirect.riRemX (Finset.range (N + 1)) (switchFiberWeight N d a) (gProd ChenCore.chenG)
        (SwitchBoxes.totalSwitchMass N / (d.totient : ℝ)) Q P' (DPlus D_sieve) ≤
      switchRemError N d +
        C_ap * (N : ℝ) ^ (1 - ChenCore.t0 / 2) *
          (Real.log (N : ℝ)) ^ (15 * (SwitchBoxes.gridB + 1) + 1) *
          (∑ k ∈ Finset.Icc 1 ⌊(N : ℝ) ^ ChenCore.θ⌋₊, (1 : ℝ) / ((d * k).totient : ℝ)) := by
  have hprime : ∀ p ∈ Q ∪ P', p.Prime := fun p hp => (Finset.mem_filter.mp (hQP ▸ hp)).2.1
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hQ_le : (∏ q ∈ Q, (q : ℝ)) ≤ SieveDirect.prodSmallPrimes u₀ :=
    Finset.prod_le_prod_of_subset_of_one_le₀ hQ_sub
      (fun q hq => by exact_mod_cast (Finset.mem_filter.mp (hQ_sub hq)).2.1.pos.le)
      (fun q hq _ => by exact_mod_cast (Finset.mem_filter.mp hq).2.1.one_le)
  have hD_nn : 0 ≤ D_sieve := by
    rw [hD_eq]; have := SieveDirect.prodSmallPrimes_pos u₀; positivity
  set dom := Q.powerset ×ˢ P'.powerset.filter (DPlus D_sieve)
  set F : ℕ → ℝ := fun k =>
    SwitchBoxes.switchBoxErrorSum N (d * k) +
      C_ap * (N : ℝ) ^ (1 - ChenCore.t0 / 2) *
        (Real.log (N : ℝ)) ^ (15 * (SwitchBoxes.gridB + 1) + 1) / ((d * k).totient : ℝ)
  have hmaps : ∀ ST ∈ dom, (∏ p ∈ ST.1 ∪ ST.2, p) ∈ Finset.Icc 1 ⌊(N : ℝ) ^ ChenCore.θ⌋₊ := by
    intro ST hST
    rcases Finset.mem_product.mp hST with ⟨hS, hT⟩
    have hk_pos : 1 ≤ ∏ p ∈ ST.1 ∪ ST.2, p := Finset.prod_pos fun p hp =>
      (hprime p (Finset.union_subset_union
        (Finset.mem_powerset.mp hS) (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1) hp)).pos
    have hk_lt : ((∏ p ∈ ST.1 ∪ ST.2, p : ℕ) : ℝ) < (N : ℝ) ^ ChenCore.θ :=
      calc ((∏ p ∈ ST.1 ∪ ST.2, p : ℕ) : ℝ)
          < (∏ q ∈ Q, (q : ℝ)) * D_sieve := hW_bound ST.1 hS ST.2 hT
        _ ≤ SieveDirect.prodSmallPrimes u₀ * D_sieve := mul_le_mul_of_nonneg_right hQ_le hD_nn
        _ = (N : ℝ) ^ ChenCore.θ := by
            rw [hD_eq]; field_simp [(SieveDirect.prodSmallPrimes_pos u₀).ne']
    exact Finset.mem_Icc.mpr ⟨hk_pos, Nat.le_floor hk_lt.le⟩
  have hterm : ∀ ST ∈ dom,
      |sieveDivMass (Finset.range (N + 1)) (switchFiberWeight N d a) (∏ p ∈ ST.1 ∪ ST.2, p) -
        gProd ChenCore.chenG (∏ p ∈ ST.1 ∪ ST.2, p) *
          (SwitchBoxes.totalSwitchMass N / (d.totient : ℝ))| ≤
      F (∏ p ∈ ST.1 ∪ ST.2, p) := by
    intro ST hST
    rcases Finset.mem_product.mp hST with ⟨hS, hT⟩
    set R := ST.1 ∪ ST.2
    set k := ∏ p ∈ R, p
    have hR_sift : ∀ p ∈ R, p ∈ ChenCore.siftPrimes N d z := fun p hp =>
      hQP ▸ Finset.union_subset_union
        (Finset.mem_powerset.mp hS) (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1) hp
    have hR_prop : ∀ p ∈ R, p.Prime ∧ 2 < p ∧ ¬ p ∣ N * d := fun p hp => by
      rcases Finset.mem_filter.mp (hR_sift p hp) with ⟨_, hpP, hp2, hpnd⟩
      exact ⟨hpP, hp2, hpnd⟩
    have hk_pos : 0 < k := Finset.prod_pos fun p hp => (hR_prop p hp).1.pos
    have hcop_dk : Nat.Coprime d k := Nat.Coprime.prod_right fun p hp =>
      ((hR_prop p hp).1.coprime_iff_not_dvd.mpr
        fun h => (hR_prop p hp).2.2 (dvd_mul_of_dvd_right h N)).symm
    have hcop_Nk : Nat.Coprime N k := Nat.Coprime.prod_right fun p hp =>
      ((hR_prop p hp).1.coprime_iff_not_dvd.mpr
        fun h => (hR_prop p hp).2.2 (dvd_mul_of_dvd_left h d)).symm
    obtain ⟨c, hclt, hccop, hcrt⟩ :=
      ExceptionalModuli.reduced_crt (by omega) hk_pos hcop_dk hcop2 hcop_Nk
    have hdiv_eq := sieveDivMass_switchFiberWeight_eq (N := N) (d := d) (a := a) hclt hcrt
    have hmain_eq : gProd ChenCore.chenG k * (SwitchBoxes.totalSwitchMass N / (d.totient : ℝ)) =
        SwitchBoxes.totalSwitchMass N / ((d * k).totient : ℝ) := by
      rw [gProd_chenG_eq_inv_totient_se (fun p hp => ⟨(hR_prop p hp).1, (hR_prop p hp).2.1⟩),
        Nat.totient_mul hcop_dk, Nat.cast_mul]
      ring
    have hk_le : (k : ℝ) ≤ (N : ℝ) ^ ChenCore.θ :=
      (by exact_mod_cast (Finset.mem_Icc.mp (hmaps ST hST)).2 :
        (k : ℝ) ≤ (⌊(N : ℝ) ^ ChenCore.θ⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
    have hdk_leN : ((d * k : ℕ) : ℝ) ≤ (N : ℝ) := by
      rw [Nat.cast_mul]
      calc (d : ℝ) * (k : ℝ)
          ≤ (N : ℝ) ^ (1 / 30 : ℝ) * (N : ℝ) ^ ChenCore.θ :=
            mul_le_mul (SieveDirect.d_le_rpow_thirtieth hd30) hk_le (by positivity) (by positivity)
        _ = (N : ℝ) ^ (1 / 30 + ChenCore.θ) := (Real.rpow_add hNpos _ _).symm
        _ ≤ (N : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hN1 (by unfold ChenCore.θ; norm_num)
        _ = (N : ℝ) := Real.rpow_one _
    rw [hdiv_eq, hmain_eq]
    exact hap (d * k) c (Nat.mul_pos hd1 hk_pos) hdk_leN hclt hccop
  have hF_nn : ∀ k ∈ Finset.Icc 1 ⌊(N : ℝ) ^ ChenCore.θ⌋₊, 0 ≤ F k := fun k _ => by
    have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
    exact (add_nonneg (SwitchBoxes.switchBoxErrorSum_nonneg N (d * k)) (by positivity))
  have hsum_F : ∑ k ∈ Finset.Icc 1 ⌊(N : ℝ) ^ ChenCore.θ⌋₊, F k =
      switchRemError N d +
        C_ap * (N : ℝ) ^ (1 - ChenCore.t0 / 2) *
          (Real.log (N : ℝ)) ^ (15 * (SwitchBoxes.gridB + 1) + 1) *
          (∑ k ∈ Finset.Icc 1 ⌊(N : ℝ) ^ ChenCore.θ⌋₊, (1 : ℝ) / ((d * k).totient : ℝ)) := by
    unfold switchRemError
    dsimp [F]
    rw [Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [SieveDirect.riRemX, ← Finset.sum_product', ← hsum_F]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_image (prod_union_injOn_se hdisj hprime (DPlus D_sieve))]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
    fun k hk _ => hF_nn k hk

/-- Main Track 2B-Switch upper bound on the rough squarefree candidates with at least 3 prime
factors, uniformly over `1 ≤ d`, `d^30 ≤ N`, and reduced residue classes `a < d` with
`Nat.Coprime a d` and `Nat.Coprime (N - a) d`, with `d`-only remainder `switchRemError N d`. -/
theorem switched_sieve_upper_bound (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₂ : ℕ, ∀ N d a : ℕ,
      N₂ ≤ N → Even N → 1 ≤ d → d ^ 30 ≤ N → a < d →
      Nat.Coprime a d → Nat.Coprime (N - a) d →
      (∑ m ∈ ChenCore.roughSqfreeGe3Cand N d a,
        max (ChenCore.weightW (ChenCore.occVec N m)) 0) ≤
      (BjsBridge.realSwitchIntegral + η) * ChenCore.mainScale N d + C * switchRemError N d := by
  have hθ_pos : 0 < ChenCore.θ := by unfold ChenCore.θ; norm_num
  obtain ⟨I_sw, hIsw_eq, hIsw_nn⟩ : ∃ I : ℝ, I = BjsBridge.realSwitchIntegral ∧ 0 ≤ I :=
    ⟨BjsBridge.realSwitchIntegral, rfl, realSwitchIntegral_nonneg⟩
  set B_sw : ℝ := I_sw + η / 8 + 1
  have hBsw_pos : 0 < B_sw := by dsimp [B_sw]; linarith
  set α : ℝ := min (1 / 2) ((η / 8) / (4 * B_sw))
  have hα_pos : 0 < α := lt_min (by norm_num) (by positivity)
  have hα_half : α ≤ 1 / 2 := min_le_left _ _
  have hα_B : 4 * α * B_sw ≤ η / 8 := by
    have h := mul_le_mul_of_nonneg_left (min_le_right _ _ : α ≤ (η / 8) / (4 * B_sw))
      (by positivity : 0 ≤ 4 * B_sw)
    have hid : 4 * B_sw * ((η / 8) / (4 * B_sw)) = η / 8 := by field_simp [hBsw_pos.ne']
    linarith
  set ε : ℝ := min (1 / 74) (α / (SieveDirect.bjsLyapBound + 1))
  have hε0 : 0 < ε := lt_min (by norm_num) (by have := SieveDirect.bjsLyapBound_nonneg; positivity)
  have hε74 : ε ≤ 1 / 74 := min_le_left _ _
  have hε_bjs : ε * SieveDirect.bjsLyapBound ≤ α := by
    have hb := SieveDirect.bjsLyapBound_nonneg
    have hmul := mul_le_mul_of_nonneg_left
      (min_le_right _ _ : ε ≤ α / (SieveDirect.bjsLyapBound + 1)) hb
    have hle : SieveDirect.bjsLyapBound * (α / (SieveDirect.bjsLyapBound + 1)) ≤ α := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
    linarith
  obtain ⟨u₀, _, hMert⟩ := ChenMertens.chen_allLevelsMertensCond hε0
  obtain ⟨N_V, hNV⟩ := ChenMertens.chen_eulerProd_asymp_mul α hα_pos
  obtain ⟨C_ap, hCap, hAP_ev⟩ := SwitchBoxes.totalSwitchWeight_ap_approx
  obtain ⟨N_ap, hNap⟩ := Filter.eventually_atTop.mp hAP_ev
  obtain ⟨N_m, hNm⟩ := Filter.eventually_atTop.mp (SwitchBoxes.total_switch_mass_asymp (η / 8) (by positivity))
  obtain ⟨N_out, hNout4, hNout⟩ := out_of_box_sum_small (δ := η / 4) (by positivity)
  obtain ⟨N_sp, _, hNsp⟩ := small_prime_sum_small (δ := η / 4) (by positivity)
  obtain ⟨N_ct, _, hNct⟩ := coprime_tail_sum_small hCap (δ := η / 4) (by positivity)
  set Δ_lim : ℝ := (α / 2) * ChenCore.θ
  have hΔlim_pos : 0 < Δ_lim := by dsimp [Δ_lim]; positivity
  set N_Q : ℕ := max 4 (Nat.ceil (Real.exp ((Real.log (SieveDirect.prodSmallPrimes u₀) + 1) / Δ_lim)))
  set N₂ : ℕ := max (max (max N_V N_ap) (max N_m N_Q)) (max (max N_out N_sp) N_ct)
  refine ⟨1, zero_lt_one, N₂, fun N d a hN hEven hd1 hd30 ha _ hcop2 => ?_⟩
  rw [one_mul]
  have hN_V : N_V ≤ N := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hN
  have hN_ap : N_ap ≤ N := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hN
  have hN_m : N_m ≤ N := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hN
  have hN_Q : N_Q ≤ N := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hN
  have hN_out : N_out ≤ N := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hN
  have hN_sp : N_sp ≤ N := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hN
  have hN_ct : N_ct ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hN4 : 4 ≤ N := hNout4.trans hN_out
  have hdN : d ≤ N := (Nat.le_self_pow (by decide : 30 ≠ 0) d).trans hd30
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  have hphi_pos : 0 < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  set z : ℝ := (N : ℝ) ^ (ChenCore.θ / 2)
  have hz1 : 1 < z := Real.one_lt_rpow hN1 (by positivity)
  have hz_lo : (N : ℝ) ^ (ChenCore.t0 / 2) ≤ z :=
    Real.rpow_le_rpow_of_exponent_le hN1.le (by unfold ChenCore.t0 ChenCore.θ; norm_num)
  have hz_hi : z ≤ (N : ℝ) := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN1.le
      (by unfold ChenCore.θ; norm_num : ChenCore.θ / 2 ≤ 1)
  set Δ_Q : ℝ := Real.log (SieveDirect.prodSmallPrimes u₀) / Real.log (N : ℝ)
  have hΔQ_nn : 0 ≤ Δ_Q := div_nonneg (Real.log_nonneg (SieveDirect.prodSmallPrimes_ge_one u₀)) hlogN.le
  have hΔQ_lt : Δ_Q < Δ_lim := by
    have hlog_ge : (Real.log (SieveDirect.prodSmallPrimes u₀) + 1) / Δ_lim ≤ Real.log (N : ℝ) :=
      (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _)
        ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hN_Q)))
    dsimp [Δ_Q]
    rw [div_lt_iff₀ hlogN]
    have h := mul_le_mul_of_nonneg_left hlog_ge hΔlim_pos.le
    rw [mul_div_cancel₀ _ hΔlim_pos.ne'] at h
    linarith
  have hΔQ_quarter : Δ_Q ≤ ChenCore.θ / 4 := by
    dsimp [Δ_lim] at hΔQ_lt; nlinarith only [hΔQ_lt, hα_half, hθ_pos]
  set D_sieve : ℝ := (N : ℝ) ^ ChenCore.θ / SieveDirect.prodSmallPrimes u₀
  have hD_pos : 0 < D_sieve := by
    dsimp [D_sieve]; have := SieveDirect.prodSmallPrimes_pos u₀; positivity
  have hlogD : Real.log D_sieve = (ChenCore.θ - Δ_Q) * Real.log (N : ℝ) := by
    dsimp [D_sieve, Δ_Q]
    rw [Real.log_div (Real.rpow_pos_of_pos hNpos ChenCore.θ).ne'
        (SieveDirect.prodSmallPrimes_pos u₀).ne',
      Real.log_rpow hNpos ChenCore.θ]
    field_simp [hlogN.ne']
  have hlogz : Real.log z = (ChenCore.θ / 2) * Real.log (N : ℝ) :=
    Real.log_rpow hNpos (ChenCore.θ / 2)
  set s : ℝ := Real.log D_sieve / Real.log z
  have hs_eq : s = (ChenCore.θ - Δ_Q) / (ChenCore.θ / 2) := by
    dsimp [s]; rw [hlogD, hlogz]; field_simp [hlogN.ne', hθ_pos.ne']
  have hs_ge1 : 1 ≤ s := by
    rw [hs_eq, one_le_div (by positivity)]; linarith
  have hs_le3 : s ≤ 3 := by
    rw [hs_eq, div_le_iff₀ (by positivity)]; linarith
  have hDz : z ≤ D_sieve := by
    rw [← Real.log_le_log_iff (by linarith) hD_pos, hlogz, hlogD]
    exact mul_le_mul_of_nonneg_right (by linarith) hlogN.le
  set Q : Finset ℕ := (ChenCore.siftPrimes N d z).filter (fun p => (p : ℝ) < u₀)
  set P' : Finset ℕ := (ChenCore.siftPrimes N d z).filter (fun p => u₀ ≤ (p : ℝ))
  have hdisj : Disjoint Q P' := Finset.disjoint_left.mpr fun p h1 h2 => by
    linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
  have hQP : Q ∪ P' = ChenCore.siftPrimes N d z := by
    ext p; simp only [Q, P', Finset.mem_union, Finset.mem_filter]
    exact ⟨by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h,
      fun h => (lt_or_ge (p : ℝ) u₀).elim (fun h1 => Or.inl ⟨h, h1⟩) (fun h2 => Or.inr ⟨h, h2⟩)⟩
  have hQ_sub : Q ⊆ SieveDirect.smallPrimeSet u₀ := fun p hp => by
    rcases Finset.mem_filter.mp hp with ⟨hs, hpu⟩
    rcases Finset.mem_filter.mp hs with ⟨_, hpP, hp2, _⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_ceil.mpr hpu), hpP, hp2⟩
  have hprime : ∀ p ∈ Q ∪ P', p.Prime := fun p hp => (Finset.mem_filter.mp (hQP ▸ hp)).2.1
  have hQ_V : 0 ≤ eulerProd ChenCore.chenG Q := Finset.prod_nonneg fun p hp => by
    have hp2 : 2 < p := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.2.1
    have hp2R : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
    simp only [ChenCore.chenG, hp2, ↓reduceIte]
    have : 1 / ((p : ℝ) - 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  have hP'_lt : ∀ p ∈ P', (p : ℝ) < z := fun p hp =>
    Nat.lt_ceil.mp (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1)
  have hg : ∀ p ∈ P', 0 ≤ ChenCore.chenG p ∧ ChenCore.chenG p ≤ 1 := fun p hp => by
    have hp2 : 2 < p := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.2.1
    have hp2R : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
    simp only [ChenCore.chenG, hp2, ↓reduceIte]
    exact ⟨one_div_nonneg.mpr (by linarith), by rw [div_le_one (by linarith)]; linarith⟩
  -- Split LHS into out-of-box, small-prime, and main-sifted parts
  have hsplit_all :
      (∑ m ∈ ChenCore.roughSqfreeGe3Cand N d a, max (ChenCore.weightW (ChenCore.occVec N m)) 0) =
      (∑ m ∈ (ChenCore.roughSqfreeGe3Cand N d a).filter
          (fun m => ChenCore.occVec N m ∉ ChenCore.allSwitchOccs),
          max (ChenCore.weightW (ChenCore.occVec N m)) 0) +
      (∑ m ∈ (ChenCore.roughSqfreeGe3Cand N d a).filter
          (fun m => ChenCore.occVec N m ∈ ChenCore.allSwitchOccs ∧ ((N - m : ℕ) : ℝ) < z),
          max (ChenCore.weightW (ChenCore.occVec N m)) 0) +
      (∑ m ∈ (ChenCore.roughSqfreeGe3Cand N d a).filter
          (fun m => ChenCore.occVec N m ∈ ChenCore.allSwitchOccs ∧ z ≤ ((N - m : ℕ) : ℝ)),
          max (ChenCore.weightW (ChenCore.occVec N m)) 0) := by
    have h1 := (Finset.sum_filter_add_sum_filter_not (ChenCore.roughSqfreeGe3Cand N d a)
      (fun m => ChenCore.occVec N m ∈ ChenCore.allSwitchOccs)
      (fun m => max (ChenCore.weightW (ChenCore.occVec N m)) 0)).symm
    have h2 := (Finset.sum_filter_add_sum_filter_not
      ((ChenCore.roughSqfreeGe3Cand N d a).filter (fun m => ChenCore.occVec N m ∈ ChenCore.allSwitchOccs))
      (fun m => ((N - m : ℕ) : ℝ) < z)
      (fun m => max (ChenCore.weightW (ChenCore.occVec N m)) 0)).symm
    simp only [Finset.filter_filter, not_lt] at h2
    linarith
  have hpart_out := hNout N d a hN_out hd1 hd30 ha
  have hpart_sp := hNsp N d a hN_sp hd1 hd30
  have hpart_main_le := sieveCount_switchFiberWeight_ge (z := z) hN4 hdN ha
  -- Apply BJS upper sieve with mass X = totalSwitchMass N / φ(d)
  set X : ℝ := SwitchBoxes.totalSwitchMass N / (d.totient : ℝ)
  have hX_nn : 0 ≤ X := div_nonneg (totalSwitchMass_nonneg N) hphi_pos.le
  have hub := SieveDirect.upper_explicit_with_X (I := Finset.range (N + 1)) hdisj
    (switchFiberWeight N d a) ChenCore.chenG hX_nn hz1 hDz hε0 hε74
    (fun n _ => switchFiberWeight_nonneg N d a n) hprime hQ_V hP'_lt hg (hMert N d z)
  dsimp only at hub
  rw [hQP] at hub
  change sieveCount (Finset.range (N + 1)) (switchFiberWeight N d a) (ChenCore.siftPrimes N d z) ≤
      (buchstabF cBuchstab s + ε * C1_bjs constDecaySeq ε * Real.exp 2 * h_bjs s) * X *
        eulerProd ChenCore.chenG (ChenCore.siftPrimes N d z) +
      SieveDirect.riRemX (Finset.range (N + 1)) (switchFiberWeight N d a) (gProd ChenCore.chenG)
        X Q P' (DPlus D_sieve) at hub
  -- Remainder bound
  have hrem_le : SieveDirect.riRemX (Finset.range (N + 1)) (switchFiberWeight N d a)
        (gProd ChenCore.chenG) X Q P' (DPlus D_sieve) ≤
      switchRemError N d + (η / 4) * ChenCore.mainScale N d := by
    have h1 := riRem_switch_le hdisj hQP hQ_sub hN4 hd1 hd30 hcop2 rfl hCap.le (hNap N hN_ap)
      fun S hS T hT => (riRemPlus_modulus_bounds hdisj hprime (lt_of_lt_of_le hz1 hDz) hS hT).2.2
    have h2 := hNct N d hN_ct hd1
    linarith
  -- Main term bound
  set V_base : ℝ :=
    2 * ChenCore.singularFactor N d * Real.exp (-Real.eulerMascheroniConstant) / Real.log z
  have hVbase_pos : 0 < V_base :=
    div_pos (mul_pos (mul_pos (by norm_num) (ChenCore.singularFactor_pos N d)) (Real.exp_pos _))
      (Real.log_pos hz1)
  have hV_le : eulerProd ChenCore.chenG (ChenCore.siftPrimes N d z) ≤ (1 + α) * V_base := by
    have h := (abs_le.mp (hNV N d z hN_V hEven hd1 hd30 hz_lo hz_hi)).2
    linarith
  have hF_gamma : buchstabF cBuchstab s * Real.exp (-Real.eulerMascheroniConstant) ≤ 1 + α := by
    rw [BjsBridge.buchstabF_cBuchstab_mul_exp_neg_gamma (by linarith : s ≠ 0),
      BjsBridge.u_F_on_zero_three (by linarith) hs_le3, mul_one, hs_eq]
    have hsimp : 2 / ((ChenCore.θ - Δ_Q) / (ChenCore.θ / 2)) = ChenCore.θ / (ChenCore.θ - Δ_Q) := by
      field_simp [hθ_pos.ne', (show ChenCore.θ - Δ_Q ≠ 0 by linarith)]
    rw [hsimp, div_le_iff₀ (by linarith)]
    have hα_Δ : (1 + α) * Δ_Q ≤ α * ChenCore.θ := by
      dsimp [Δ_lim] at hΔQ_lt
      nlinarith only [hΔQ_lt, hα_pos, hα_half, hΔQ_nn, hθ_pos]
    linarith
  have hC1_nn : 0 ≤ C1_bjs constDecaySeq ε :=
    tsum_nonneg fun _ => tauBJS_nonneg hε0.le (fun m hm => (validDecaySeq_const.1 m hm).1.le) _
  have hbjs_err : (ε * C1_bjs constDecaySeq ε * Real.exp 2 * h_bjs s) *
      Real.exp (-Real.eulerMascheroniConstant) ≤ α := by
    have hexp1 : Real.exp (-Real.eulerMascheroniConstant) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [Real.one_half_lt_eulerMascheroniConstant])
    have hh_le := SieveDirect.exp_two_mul_h_bjs_le_one (by linarith : 0 ≤ s)
    have hC1_le := SieveDirect.C1_bjs_le_lyapBound hε0 hε74
    have h1 : ε * C1_bjs constDecaySeq ε * Real.exp 2 * h_bjs s ≤ ε * SieveDirect.bjsLyapBound := by
      rw [mul_assoc (ε * C1_bjs constDecaySeq ε)]
      exact (mul_le_mul_of_nonneg_left hh_le (mul_nonneg hε0.le hC1_nn)).trans
        (by rw [mul_one]; exact mul_le_mul_of_nonneg_left hC1_le hε0.le)
    have h2 : (ε * C1_bjs constDecaySeq ε * Real.exp 2 * h_bjs s) *
        Real.exp (-Real.eulerMascheroniConstant) ≤
        ε * C1_bjs constDecaySeq ε * Real.exp 2 * h_bjs s := by
      have hnn : 0 ≤ ε * C1_bjs constDecaySeq ε * Real.exp 2 * h_bjs s := by
        have := h_bjs_nonneg s; positivity
      exact mul_le_of_le_one_right hnn hexp1
    linarith
  have hcoef_nn : 0 ≤ buchstabF cBuchstab s + ε * C1_bjs constDecaySeq ε * Real.exp 2 * h_bjs s := by
    have hF_nn : 0 ≤ buchstabF cBuchstab s := by
      have h := BjsBridge.buchstabF_cBuchstab_mul_exp_neg_gamma (s := s) (by linarith only [hs_ge1])
      rw [BjsBridge.u_F_on_zero_three (by linarith only [hs_ge1]) hs_le3, mul_one] at h
      have hpos : 0 < Real.exp (-Real.eulerMascheroniConstant) := Real.exp_pos _
      exact nonneg_of_mul_nonneg_left
        (h.symm ▸ div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (by linarith only [hs_ge1])) hpos
    have herr_nn : 0 ≤ ε * C1_bjs constDecaySeq ε * Real.exp 2 * h_bjs s := by
      have := h_bjs_nonneg s; positivity
    linarith
  have hmain_step1 : (buchstabF cBuchstab s + ε * C1_bjs constDecaySeq ε * Real.exp 2 * h_bjs s) * X *
        eulerProd ChenCore.chenG (ChenCore.siftPrimes N d z) ≤
      (1 + α) * (1 + 2 * α) * ((4 / ChenCore.θ) * SwitchBoxes.totalSwitchMass N) *
        (ChenCore.singularFactor N d / ((d.totient : ℝ) * Real.log (N : ℝ))) := by
    have h1 := mul_le_mul_of_nonneg_left hV_le (mul_nonneg hcoef_nn hX_nn)
    have hrew : (buchstabF cBuchstab s + ε * C1_bjs constDecaySeq ε * Real.exp 2 * h_bjs s) * X *
          ((1 + α) * V_base) =
        (1 + α) *
          (buchstabF cBuchstab s * Real.exp (-Real.eulerMascheroniConstant) +
            (ε * C1_bjs constDecaySeq ε * Real.exp 2 * h_bjs s) *
              Real.exp (-Real.eulerMascheroniConstant)) *
          ((4 / ChenCore.θ) * SwitchBoxes.totalSwitchMass N) *
          (ChenCore.singularFactor N d / ((d.totient : ℝ) * Real.log (N : ℝ))) := by
      dsimp [X, V_base]; rw [hlogz]
      field_simp [hθ_pos.ne', hlogN.ne', hphi_pos.ne']
      ring
    rw [hrew] at h1
    have hfac_nn : 0 ≤ ((4 / ChenCore.θ) * SwitchBoxes.totalSwitchMass N) *
        (ChenCore.singularFactor N d / ((d.totient : ℝ) * Real.log (N : ℝ))) :=
      mul_nonneg (mul_nonneg (by positivity) (totalSwitchMass_nonneg N))
        (div_nonneg (ChenCore.singularFactor_pos N d).le (mul_nonneg hphi_pos.le hlogN.le))
    have h2 : (1 + α) *
          (buchstabF cBuchstab s * Real.exp (-Real.eulerMascheroniConstant) +
            (ε * C1_bjs constDecaySeq ε * Real.exp 2 * h_bjs s) *
              Real.exp (-Real.eulerMascheroniConstant)) ≤
        (1 + α) * (1 + 2 * α) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h3 := mul_le_mul_of_nonneg_right h2 hfac_nn
    linarith [show (1 + α) * (1 + 2 * α) * (((4 / ChenCore.θ) * SwitchBoxes.totalSwitchMass N) *
        (ChenCore.singularFactor N d / ((d.totient : ℝ) * Real.log (N : ℝ)))) =
      (1 + α) * (1 + 2 * α) * ((4 / ChenCore.θ) * SwitchBoxes.totalSwitchMass N) *
        (ChenCore.singularFactor N d / ((d.totient : ℝ) * Real.log (N : ℝ))) by ring,
      show (1 + α) * (buchstabF cBuchstab s * Real.exp (-Real.eulerMascheroniConstant) +
        ε * C1_bjs constDecaySeq ε * Real.exp 2 * h_bjs s *
          Real.exp (-Real.eulerMascheroniConstant)) *
        (((4 / ChenCore.θ) * SwitchBoxes.totalSwitchMass N) *
          (ChenCore.singularFactor N d / ((d.totient : ℝ) * Real.log (N : ℝ)))) =
      (1 + α) * (buchstabF cBuchstab s * Real.exp (-Real.eulerMascheroniConstant) +
        ε * C1_bjs constDecaySeq ε * Real.exp 2 * h_bjs s *
          Real.exp (-Real.eulerMascheroniConstant)) *
        ((4 / ChenCore.θ) * SwitchBoxes.totalSwitchMass N) *
        (ChenCore.singularFactor N d / ((d.totient : ℝ) * Real.log (N : ℝ))) by ring]
  have hmass_asymp : (4 / ChenCore.θ) * SwitchBoxes.totalSwitchMass N ≤
      (I_sw + η / 8) * (N : ℝ) / Real.log (N : ℝ) := by
    rw [hIsw_eq]; exact hNm N hN_m
  have hmain_step2 : (1 + α) * (1 + 2 * α) * ((4 / ChenCore.θ) * SwitchBoxes.totalSwitchMass N) *
        (ChenCore.singularFactor N d / ((d.totient : ℝ) * Real.log (N : ℝ))) ≤
      (1 + α) * (1 + 2 * α) * (I_sw + η / 8) * ChenCore.mainScale N d := by
    have h1 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hmass_asymp (by positivity : 0 ≤ (1 + α) * (1 + 2 * α)))
      (div_nonneg (ChenCore.singularFactor_pos N d).le (mul_nonneg hphi_pos.le hlogN.le))
    refine h1.trans_eq ?_
    unfold ChenCore.mainScale
    field_simp [hlogN.ne', hphi_pos.ne']
  have hconst_le : (1 + α) * (1 + 2 * α) * (I_sw + η / 8) ≤ I_sw + η / 4 := by
    have h1 : (1 + α) * (1 + 2 * α) ≤ 1 + 4 * α := by nlinarith only [hα_pos, hα_half]
    have h2 : 0 ≤ I_sw + η / 8 := by linarith
    have h3 : I_sw + η / 8 ≤ B_sw := by dsimp [B_sw]; linarith
    have h4 : (1 + α) * (1 + 2 * α) * (I_sw + η / 8) ≤ (1 + 4 * α) * (I_sw + η / 8) :=
      mul_le_mul_of_nonneg_right h1 h2
    have h5 : 4 * α * (I_sw + η / 8) ≤ 4 * α * B_sw :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    linarith
  have hmain_le : (buchstabF cBuchstab s + ε * C1_bjs constDecaySeq ε * Real.exp 2 * h_bjs s) * X *
        eulerProd ChenCore.chenG (ChenCore.siftPrimes N d z) ≤
      (I_sw + η / 4) * ChenCore.mainScale N d :=
    hmain_step1.trans (hmain_step2.trans
      (mul_le_mul_of_nonneg_right hconst_le (SieveDirect.mainScale_pos (by omega) hd1).le))
  rw [← hIsw_eq]
  linarith

end SieveEval
