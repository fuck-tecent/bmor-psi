import Mathlib
import Conjectures.Goldbach.Cai2002ChenTheoremSmallPrimes19over20.Core
import Conjectures.Goldbach.Cai2002ChenTheoremSmallPrimes19over20.BjsBridge
import Conjectures.Goldbach.Cai2002ChenTheoremSmallPrimes19over20.ExceptionalModuli
import Conjectures.Goldbach.Cai2002ChenTheoremSmallPrimes19over20.Mertens
import Conjectures.Goldbach.Cai2002ChenTheoremSmallPrimes19over20.SmallCore
import Conjectures.Goldbach.Cai2002ChenTheoremSmallPrimes19over20.GrhPrimeAP
import Conjectures.Goldbach.Cai2002ChenTheoremSmallPrimes19over20.SmallSieveDirectAux
import Conjectures.Goldbach.Cai2002ChenTheoremSmallPrimes19over20.ShortSwitchBoxesAux
import Conjectures.Goldbach.Cai2002ChenTheoremSmallPrimes19over20.ShortSwitchBoxes

open scoped BigOperators
open Finset Filter MeasureTheory CaiBuchstabSwitching CaiChenCore CaiBjsBridge CaiChenMertens
  CaiSmallCore CaiGrhPrimeAP CaiSieveDirect CaiShortSwitchBoxes

namespace CaiShortSieveEval

/-! ### 1. Basic Arithmetic and Product Helpers -/

private lemma totalShortSwitchMass_nonneg (N : ℕ) : 0 ≤ totalShortSwitchMass N := by
  rw [totalShortSwitchMass_eq_sum]
  exact Finset.sum_nonneg fun m _ => totalShortSwitchWeight_nonneg N m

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

private lemma prod_totient_of_prime_finset_sse {R : Finset ℕ} (hR : ∀ p ∈ R, p.Prime) :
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

private lemma gProd_chenG_eq_inv_totient_sse {R : Finset ℕ}
    (hR : ∀ p ∈ R, p.Prime ∧ 2 < p) :
    gProd chenG (∏ p ∈ R, p) = 1 / (((∏ p ∈ R, p).totient : ℕ) : ℝ) := by
  unfold gProd
  rw [primeFactors_prod_of_prime_sd (fun p hp => (hR p hp).1),
    prod_totient_of_prime_finset_sse (fun p hp => (hR p hp).1),
    Nat.cast_prod, one_div, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp2 := (hR p hp).2
  simp only [chenG, hp2, ↓reduceIte, one_div,
    Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]

private lemma prod_union_injOn_sse {Q P' : Finset ℕ} (hdisj : Disjoint Q P')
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
    rw [← primeFactors_prod_of_prime_sd
        (fun p hp => hprime p (Finset.union_subset_union hS₁Q hT₁P hp)),
      ← primeFactors_prod_of_prime_sd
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

private noncomputable def switchFiberWeightSmall (N n : ℕ) : ℝ :=
  ∑ m ∈ (Finset.Icc 1 (2 * N)).filter (fun m => distToN N m = n),
    totalShortSwitchWeight N m

private lemma switchFiberWeightSmall_nonneg (N n : ℕ) : 0 ≤ switchFiberWeightSmall N n :=
  Finset.sum_nonneg fun m _ => totalShortSwitchWeight_nonneg N m

private lemma sum_switchFiberWeightSmall_filter (N : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ∑ n ∈ (Finset.range (N + 1)).filter P, switchFiberWeightSmall N n =
      ∑ m ∈ (Finset.Icc 1 (2 * N)).filter (fun m => P (distToN N m)),
        totalShortSwitchWeight N m := by
  let S := (Finset.Icc 1 (2 * N)).filter (fun m => P (distToN N m))
  have hmaps : ∀ m ∈ S, distToN N m ∈ (Finset.range (N + 1)).filter P := fun m hm => by
    rcases Finset.mem_filter.mp hm with ⟨hmI, hP⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (distToN_le (Finset.mem_Icc.mp hmI).2)), hP⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun m => totalShortSwitchWeight N m)]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hPn : P n := (Finset.mem_filter.mp hn).2
  unfold switchFiberWeightSmall
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext m
  simp only [S, Finset.mem_filter]
  constructor
  · rintro ⟨hmI, hdist⟩
    exact ⟨⟨hmI, hdist.symm ▸ hPn⟩, hdist⟩
  · rintro ⟨⟨hmI, _⟩, hdist⟩
    exact ⟨hmI, hdist⟩

private lemma sieveDivMass_switchFiberWeightSmall_eq (N k : ℕ) :
    sieveDivMass (Finset.range (N + 1)) (switchFiberWeightSmall N) k =
      ∑ m ∈ Finset.Icc 1 (2 * N),
        if Nat.mod m k = Nat.mod N k then totalShortSwitchWeight N m else 0 := by
  unfold sieveDivMass
  rw [sum_switchFiberWeightSmall_filter N (fun n => k ∣ n), Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hiff : k ∣ distToN N m ↔ Nat.mod m k = Nat.mod N k := dvd_distToN_iff N m k
  by_cases h : Nat.mod m k = Nat.mod N k
  · simp [hiff, h]
  · simp [hiff, h]

private lemma sieveCount_switchFiberWeightSmall_ge {N : ℕ} {z : ℝ} (hN : 1048576 ≤ N)
    (hcov : ∀ m ∈ roughSqfreeGe3CandSmall N,
      max (weightW (occVec N m)) 0 ≤ totalShortSwitchWeight N m) :
    ∑ m ∈ (roughSqfreeGe3CandSmall N).filter (fun m => z ≤ ((N - m : ℕ) : ℝ)),
        max (weightW (occVec N m)) 0 ≤
      sieveCount (Finset.range (N + 1)) (switchFiberWeightSmall N) (siftPrimes N 1 z) := by
  let S := (roughSqfreeGe3CandSmall N).filter (fun m => z ≤ ((N - m : ℕ) : ℝ))
  let T := (Finset.Icc 1 (2 * N)).filter
    (fun m => ∀ q ∈ siftPrimes N 1 z, ¬ q ∣ distToN N m)
  have hsub : S ⊆ T := by
    intro m hm
    rcases Finset.mem_filter.mp hm with ⟨hm3, hzle⟩
    have hmR : m ∈ roughCandSmall N := (Finset.mem_filter.mp hm3).1
    have hmsh : m ∈ shiftedCandSmall N := (Finset.mem_filter.mp hmR).1
    have hbd := shiftedCandSmall_mem_bounds hN hmsh
    rcases Finset.mem_image.mp hmsh with ⟨p, hp, rfl⟩
    rcases Finset.mem_filter.mp hp with ⟨hpIcc, hpP, _⟩
    have hXle := XNat_le_sub_two hN
    have hpN : p ≤ N := by have := (Finset.mem_Icc.mp hpIcc).2; omega
    have hdist : distToN N (N - p) = p := by
      rw [distToN_of_le (Nat.sub_le N p), Nat.sub_sub_self hpN]
    have hpz : z ≤ (p : ℝ) := by rwa [Nat.sub_sub_self hpN] at hzle
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    intro q hq hqdiv
    rw [hdist] at hqdiv
    rcases Finset.mem_filter.mp hq with ⟨hqR, hqP, _, _⟩
    have hqlt : (q : ℝ) < z := Nat.lt_ceil.mp (Finset.mem_range.mp hqR)
    have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hqP hpP).mp hqdiv
    subst hqp
    linarith
  have hstep1 : ∑ m ∈ S, max (weightW (occVec N m)) 0 ≤
      ∑ m ∈ S, totalShortSwitchWeight N m :=
    Finset.sum_le_sum fun m hm => hcov m (Finset.mem_filter.mp hm).1
  have hstep2 : ∑ m ∈ S, totalShortSwitchWeight N m ≤
      ∑ m ∈ T, totalShortSwitchWeight N m :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ =>
      totalShortSwitchWeight_nonneg N m
  have hstep3 : sieveCount (Finset.range (N + 1)) (switchFiberWeightSmall N) (siftPrimes N 1 z) =
      ∑ m ∈ T, totalShortSwitchWeight N m := by
    unfold sieveCount
    exact sum_switchFiberWeightSmall_filter N (fun n => ∀ q ∈ siftPrimes N 1 z, ¬ q ∣ n)
  linarith

/-! ### 3. Small-Prime and Coprime-Tail Error Bounds -/

private lemma small_prime_sum_small_cai {δ : ℝ} (hδ : 0 < δ) :
    ∃ N₀ : ℕ, 1048576 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∑ m ∈ (roughSqfreeGe3CandSmall N).filter (fun m => ((N - m : ℕ) : ℝ) < (N : ℝ) ^ (θSw / 2)),
          max (weightW (occVec N m)) 0 ≤
        δ * smallScale N := by
  obtain ⟨N₁, _, hN₁⟩ := exists_nat_log_pow_le_rpow
    (c := δ / (2 * 1152)) (α := (19 : ℝ) / 20 - θSw / 2)
    (by positivity) (by unfold θSw; norm_num) 2
  refine ⟨max 1048576 N₁, le_max_left _ _, fun N hN => ?_⟩
  have hNbig : 1048576 ≤ N := (le_max_left _ _).trans hN
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  set z : ℝ := (N : ℝ) ^ (θSw / 2)
  have hz_ge1 : 1 ≤ z := Real.one_le_rpow hN1.le (by unfold θSw; norm_num)
  let S := (roughSqfreeGe3CandSmall N).filter (fun m => ((N - m : ℕ) : ℝ) < z)
  have hterm : ∀ m ∈ S, max (weightW (occVec N m)) 0 ≤ 576 := fun m hm => by
    have hmR : m ∈ roughCand N 1 0 :=
      roughCandSmall_subset_roughCand hNbig (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1
    have hlen : (occVec N m).length ≤ 15 := by
      rw [occVec_length]
      exact primeFactors_card_le_15_of_roughCand (by omega) hmR
    exact max_le ((le_abs_self _).trans (abs_weightW_le_576 hlen)) (by norm_num)
  have hcard : S.card ≤ Nat.ceil z := by
    refine (Finset.card_le_card_of_injOn (fun m => N - m)
      (s := S) (t := Finset.range (Nat.ceil z))
      (fun m hm => Finset.mem_range.mpr (Nat.lt_ceil.mpr (Finset.mem_filter.mp hm).2))
      (fun m₁ hm₁ m₂ hm₂ heq => by
        have h1 : m₁ ≤ N := (shiftedCandSmall_mem_bounds hNbig
          (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm₁).1).1).1).2.2.2.le
        have h2 : m₂ ≤ N := (shiftedCandSmall_mem_bounds hNbig
          (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm₂).1).1).1).2.2.2.le
        dsimp only at heq
        omega)).trans (by simp)
  have hcardR : (S.card : ℝ) ≤ 2 * z := by
    have h1 : (S.card : ℝ) ≤ (Nat.ceil z : ℝ) := by exact_mod_cast hcard
    have h2 : (Nat.ceil z : ℝ) < z + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have hsum : ∑ m ∈ S, max (weightW (occVec N m)) 0 ≤ 1152 * z := by
    calc ∑ m ∈ S, max (weightW (occVec N m)) 0
        ≤ ∑ _m ∈ S, (576 : ℝ) := Finset.sum_le_sum hterm
      _ = 576 * (S.card : ℝ) := by simp [mul_comm]
      _ ≤ 576 * (2 * z) := mul_le_mul_of_nonneg_left hcardR (by norm_num)
      _ = 1152 * z := by ring
  have hmul : 1152 * (Real.log (N : ℝ)) ^ 2 ≤ (δ / 2) * (N : ℝ) ^ ((19 : ℝ) / 20 - θSw / 2) := by
    have h := mul_le_mul_of_nonneg_left (hN₁ N ((le_max_right _ _).trans hN)) (by norm_num : (0 : ℝ) ≤ 1152)
    linarith [show (1152 : ℝ) * (δ / (2 * 1152) * (N : ℝ) ^ ((19 : ℝ) / 20 - θSw / 2)) =
      (δ / 2) * (N : ℝ) ^ ((19 : ℝ) / 20 - θSw / 2) by ring]
  have hbd : 1152 * z ≤ δ * ((1 / 2 : ℝ) * XReal N / (Real.log (N : ℝ)) ^ 2) := by
    rw [show δ * ((1 / 2 : ℝ) * XReal N / (Real.log (N : ℝ)) ^ 2) =
        (δ / 2) * XReal N / (Real.log (N : ℝ)) ^ 2 by ring,
      le_div_iff₀ (sq_pos_of_pos hlog)]
    calc 1152 * z * (Real.log (N : ℝ)) ^ 2
        = z * (1152 * (Real.log (N : ℝ)) ^ 2) := by ring
      _ ≤ z * ((δ / 2) * (N : ℝ) ^ ((19 : ℝ) / 20 - θSw / 2)) :=
            mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = (δ / 2) * ((N : ℝ) ^ (θSw / 2) * (N : ℝ) ^ ((19 : ℝ) / 20 - θSw / 2)) := by dsimp [z]; ring
      _ = (δ / 2) * XReal N := by
            rw [← Real.rpow_add hNpos, show θSw / 2 + ((19 : ℝ) / 20 - θSw / 2) = 19 / 20 by ring]
            rfl
  exact hsum.trans (hbd.trans (mul_le_mul_of_nonneg_left (smallScale_ge_div (by omega)) hδ.le))

private lemma coprime_tail_sum_small_cai {C_cop δ : ℝ} (hCcop : 0 < C_cop) (hδ : 0 < δ) :
    ∃ N₀ : ℕ, 1048576 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      C_cop * (N : ℝ) ^ ((887 : ℝ) / 1000) *
          (∑ k ∈ Finset.Icc 1 ⌊(N : ℝ) ^ θSw⌋₊, (1 : ℝ) / (k.totient : ℝ)) ≤
        δ * smallScale N := by
  let K_c : ℝ := C_cop * (2 * Real.exp 1)
  have hKc : 0 < K_c := by dsimp [K_c]; positivity
  obtain ⟨N₁, _, hN₁⟩ := exists_nat_log_pow_le_rpow
    (c := δ / (2 * K_c)) (α := (63 : ℝ) / 1000) (by positivity) (by norm_num) 3
  refine ⟨max 1048576 N₁, le_max_left _ _, fun N hN => ?_⟩
  have hNbig : 1048576 ≤ N := (le_max_left _ _).trans hN
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlog_ge1 : 1 ≤ Real.log (N : ℝ) := (Real.log_exp 1).symm.trans_le
    (Real.log_le_log (Real.exp_pos 1)
      ((by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 4).trans (by exact_mod_cast (by omega : 4 ≤ N))))
  have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
  set D : ℕ := ⌊(N : ℝ) ^ θSw⌋₊
  have hD1 : 1 ≤ D := Nat.le_floor
    (by simpa using Real.one_le_rpow hN1.le (by unfold θSw; norm_num))
  have hD_leN : (D : ℝ) ≤ (N : ℝ) :=
    (Nat.floor_le (by positivity)).trans
      (Real.rpow_le_self_of_one_le hN1.le (by unfold θSw; norm_num))
  have hlogD : 1 + Real.log (D : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    linarith [Real.log_le_log (by exact_mod_cast hD1 : (0 : ℝ) < (D : ℝ)) hD_leN]
  have hsum_tot : ∑ k ∈ Finset.Icc 1 D, (1 : ℝ) / (k.totient : ℝ) ≤
      (2 * Real.exp 1) * Real.log (N : ℝ) :=
    (CaiExceptionalModuli.sum_inv_totient_le D hD1).trans (by nlinarith [Real.exp_pos 1])
  have hmul : K_c * (Real.log (N : ℝ)) ^ 3 ≤ (δ / 2) * (N : ℝ) ^ ((63 : ℝ) / 1000) := by
    have h := mul_le_mul_of_nonneg_left (hN₁ N ((le_max_right _ _).trans hN)) hKc.le
    have hid : K_c * (δ / (2 * K_c) * (N : ℝ) ^ ((63 : ℝ) / 1000)) =
        (δ / 2) * (N : ℝ) ^ ((63 : ℝ) / 1000) := by field_simp [hKc.ne']
    linarith
  have hstep1 : C_cop * (N : ℝ) ^ ((887 : ℝ) / 1000) *
        (∑ k ∈ Finset.Icc 1 D, (1 : ℝ) / (k.totient : ℝ)) ≤
      K_c * (N : ℝ) ^ ((887 : ℝ) / 1000) * Real.log (N : ℝ) := by
    calc C_cop * (N : ℝ) ^ ((887 : ℝ) / 1000) * (∑ k ∈ Finset.Icc 1 D, (1 : ℝ) / (k.totient : ℝ))
        ≤ C_cop * (N : ℝ) ^ ((887 : ℝ) / 1000) * ((2 * Real.exp 1) * Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_tot (by positivity)
      _ = K_c * (N : ℝ) ^ ((887 : ℝ) / 1000) * Real.log (N : ℝ) := by dsimp [K_c]; ring
  have hstep2 : K_c * (N : ℝ) ^ ((887 : ℝ) / 1000) * Real.log (N : ℝ) ≤
      δ * ((1 / 2 : ℝ) * XReal N / (Real.log (N : ℝ)) ^ 2) := by
    rw [show δ * ((1 / 2 : ℝ) * XReal N / (Real.log (N : ℝ)) ^ 2) =
        (δ / 2) * XReal N / (Real.log (N : ℝ)) ^ 2 by ring,
      le_div_iff₀ (sq_pos_of_pos hlog_pos)]
    calc K_c * (N : ℝ) ^ ((887 : ℝ) / 1000) * Real.log (N : ℝ) * (Real.log (N : ℝ)) ^ 2
        = (N : ℝ) ^ ((887 : ℝ) / 1000) * (K_c * (Real.log (N : ℝ)) ^ 3) := by ring
      _ ≤ (N : ℝ) ^ ((887 : ℝ) / 1000) * ((δ / 2) * (N : ℝ) ^ ((63 : ℝ) / 1000)) :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = (δ / 2) * ((N : ℝ) ^ ((887 : ℝ) / 1000) * (N : ℝ) ^ ((63 : ℝ) / 1000)) := by ring
      _ = (δ / 2) * XReal N := by
          rw [← Real.rpow_add hNpos]
          unfold XReal; congr 1; norm_num
  exact hstep1.trans (hstep2.trans (mul_le_mul_of_nonneg_left (smallScale_ge_div (by omega)) hδ.le))

/-! ### 4. Switched Remainder Bound and Main Upper Sieve Theorem -/

private lemma riRem_switch_small_le {N : ℕ} {u₀ z D_sieve C_cop : ℝ}
    {Q P' : Finset ℕ} (hdisj : Disjoint Q P') (hQP : Q ∪ P' = siftPrimes N 1 z)
    (hQ_sub : Q ⊆ smallPrimeSet u₀) (hN : 1048576 ≤ N)
    (hD_eq : D_sieve = (N : ℝ) ^ θSw / prodSmallPrimes u₀)
    (hCcop : 0 ≤ C_cop)
    (hcop_bd : ∀ q : ℕ, 1 ≤ q → q ≤ N →
      |totalShortSwitchMass N - totalShortSwitchCoprimeMass N q| ≤
        C_cop * (N : ℝ) ^ ((887 : ℝ) / 1000))
    (hW_bound : ∀ S ∈ Q.powerset, ∀ T ∈ P'.powerset.filter (DPlus D_sieve),
      ((∏ p ∈ S ∪ T, p : ℕ) : ℝ) < (∏ q ∈ Q, (q : ℝ)) * D_sieve) :
    riRemX (Finset.range (N + 1)) (switchFiberWeightSmall N) (gProd chenG)
        (totalShortSwitchMass N) Q P' (DPlus D_sieve) ≤
      shortSwitchRemError N +
        C_cop * (N : ℝ) ^ ((887 : ℝ) / 1000) *
          (∑ k ∈ Finset.Icc 1 ⌊(N : ℝ) ^ θSw⌋₊, (1 : ℝ) / (k.totient : ℝ)) := by
  have hprime : ∀ p ∈ Q ∪ P', p.Prime := fun p hp => (Finset.mem_filter.mp (hQP ▸ hp)).2.1
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hQ_le : (∏ q ∈ Q, (q : ℝ)) ≤ prodSmallPrimes u₀ :=
    Finset.prod_le_prod_of_subset_of_one_le₀ hQ_sub
      (fun q hq => by exact_mod_cast (Finset.mem_filter.mp (hQ_sub hq)).2.1.pos.le)
      (fun q hq _ => by exact_mod_cast (Finset.mem_filter.mp hq).2.1.one_le)
  have hD_nn : 0 ≤ D_sieve := by
    rw [hD_eq]; have := prodSmallPrimes_pos u₀; positivity
  set dom := Q.powerset ×ˢ P'.powerset.filter (DPlus D_sieve)
  set F : ℕ → ℝ := fun k =>
    shortSwitchErrorSum N k + C_cop * (N : ℝ) ^ ((887 : ℝ) / 1000) / (k.totient : ℝ)
  have hmaps : ∀ ST ∈ dom, (∏ p ∈ ST.1 ∪ ST.2, p) ∈ Finset.Icc 1 ⌊(N : ℝ) ^ θSw⌋₊ := by
    intro ST hST
    rcases Finset.mem_product.mp hST with ⟨hS, hT⟩
    have hk_pos : 1 ≤ ∏ p ∈ ST.1 ∪ ST.2, p := Finset.prod_pos fun p hp =>
      (hprime p (Finset.union_subset_union
        (Finset.mem_powerset.mp hS) (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1) hp)).pos
    have hk_lt : ((∏ p ∈ ST.1 ∪ ST.2, p : ℕ) : ℝ) < (N : ℝ) ^ θSw :=
      calc ((∏ p ∈ ST.1 ∪ ST.2, p : ℕ) : ℝ)
          < (∏ q ∈ Q, (q : ℝ)) * D_sieve := hW_bound ST.1 hS ST.2 hT
        _ ≤ prodSmallPrimes u₀ * D_sieve := mul_le_mul_of_nonneg_right hQ_le hD_nn
        _ = (N : ℝ) ^ θSw := by
            rw [hD_eq]; field_simp [(prodSmallPrimes_pos u₀).ne']
    exact Finset.mem_Icc.mpr ⟨hk_pos, Nat.le_floor hk_lt.le⟩
  have hterm : ∀ ST ∈ dom,
      |sieveDivMass (Finset.range (N + 1)) (switchFiberWeightSmall N) (∏ p ∈ ST.1 ∪ ST.2, p) -
        gProd chenG (∏ p ∈ ST.1 ∪ ST.2, p) * totalShortSwitchMass N| ≤
      F (∏ p ∈ ST.1 ∪ ST.2, p) := by
    intro ST hST
    rcases Finset.mem_product.mp hST with ⟨hS, hT⟩
    set R := ST.1 ∪ ST.2
    set k := ∏ p ∈ R, p
    have hR_sift : ∀ p ∈ R, p ∈ siftPrimes N 1 z := fun p hp =>
      hQP ▸ Finset.union_subset_union
        (Finset.mem_powerset.mp hS) (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1) hp
    have hR_prop : ∀ p ∈ R, p.Prime ∧ 2 < p ∧ ¬ p ∣ N * 1 := fun p hp => by
      rcases Finset.mem_filter.mp (hR_sift p hp) with ⟨_, hpP, hp2, hpnd⟩
      exact ⟨hpP, hp2, hpnd⟩
    have hk_pos : 0 < k := Finset.prod_pos fun p hp => (hR_prop p hp).1.pos
    have hcop_Nk : Nat.Coprime N k := Nat.Coprime.prod_right fun p hp =>
      ((hR_prop p hp).1.coprime_iff_not_dvd.mpr
        fun h => (hR_prop p hp).2.2 (dvd_mul_of_dvd_left h 1)).symm
    set c : ℕ := Nat.mod N k
    have hclt : c < k := Nat.mod_lt N hk_pos
    have hccop : Nat.Coprime c k := by
      have h1 : Nat.gcd (Nat.mod N k) k = Nat.gcd N k := by
        rw [Nat.gcd_comm N k, Nat.gcd_rec k N, Nat.gcd_comm]
        exact Nat.gcd_comm _ _
      exact h1.trans hcop_Nk.gcd_eq_one
    have hdiv_eq : sieveDivMass (Finset.range (N + 1)) (switchFiberWeightSmall N) k =
        ∑ m ∈ Finset.Icc 1 (2 * N),
          if Nat.mod m k = c then totalShortSwitchWeight N m else 0 :=
      sieveDivMass_switchFiberWeightSmall_eq N k
    have hmain_eq : gProd chenG k * totalShortSwitchMass N =
        totalShortSwitchMass N / (k.totient : ℝ) := by
      rw [gProd_chenG_eq_inv_totient_sse (fun p hp => ⟨(hR_prop p hp).1, (hR_prop p hp).2.1⟩)]
      ring
    have hk_leN : k ≤ N := by
      have h1 : (k : ℝ) ≤ (N : ℝ) ^ θSw :=
        (by exact_mod_cast (Finset.mem_Icc.mp (hmaps ST hST)).2 :
          (k : ℝ) ≤ (⌊(N : ℝ) ^ θSw⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
      have h2 : (N : ℝ) ^ θSw ≤ (N : ℝ) :=
        Real.rpow_le_self_of_one_le hN1 (by unfold θSw; norm_num)
      exact_mod_cast h1.trans h2
    rw [hdiv_eq, hmain_eq]
    have hap := abs_totalShortSwitch_ap_sub_le hN (by omega : 1 ≤ k) hclt hccop
    have hrep := div_le_div_of_nonneg_right (hcop_bd k (by omega) hk_leN) (Nat.cast_nonneg k.totient)
    dsimp [F]
    linarith
  have hF_nn : ∀ k ∈ Finset.Icc 1 ⌊(N : ℝ) ^ θSw⌋₊, 0 ≤ F k := fun k _ =>
    (add_nonneg (shortSwitchErrorSum_nonneg N k) (by positivity))
  have hsum_F : ∑ k ∈ Finset.Icc 1 ⌊(N : ℝ) ^ θSw⌋₊, F k =
      shortSwitchRemError N +
        C_cop * (N : ℝ) ^ ((887 : ℝ) / 1000) *
          (∑ k ∈ Finset.Icc 1 ⌊(N : ℝ) ^ θSw⌋₊, (1 : ℝ) / (k.totient : ℝ)) := by
    unfold shortSwitchRemError
    dsimp [F]
    rw [Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [riRemX, ← Finset.sum_product', ← hsum_F]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_image (prod_union_injOn_sse hdisj hprime (DPlus D_sieve))]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
    fun k hk _ => hF_nn k hk

/-- Switched sieve upper bound on the rough squarefree candidates with at least 3 prime
factors in the short range `p ≤ N^(19/20)`. -/
theorem switched_sieve_upper_bound_small (hGRH : GrhPsiHyp) (η : ℝ) (hη : 0 < η) :
    ∃ N₀ : ℕ, 1048576 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Even N →
      (∑ m ∈ roughSqfreeGe3CandSmall N,
        max (weightW (occVec N m)) 0) ≤
      ((θ / θSw) * realSwitchIntegral + η) * smallScale N + shortSwitchRemError N := by
  have hθSw_pos : 0 < θSw := by unfold θSw; norm_num
  obtain ⟨I_sw, hIsw_eq⟩ : ∃ I : ℝ, I = (θ / θSw) * realSwitchIntegral :=
    ⟨(θ / θSw) * realSwitchIntegral, rfl⟩
  set B_sw : ℝ := max (I_sw + η / 8) 0 + 1
  have hBsw_pos : 0 < B_sw := by
    dsimp [B_sw]; linarith [le_max_right (I_sw + η / 8) 0]
  have hIsw_le_B : I_sw + η / 8 ≤ B_sw := by
    dsimp [B_sw]; linarith [le_max_left (I_sw + η / 8) 0]
  set α : ℝ := min (1 / 2) ((η / 8) / (4 * B_sw))
  have hα_pos : 0 < α := lt_min (by norm_num) (by positivity)
  have hα_half : α ≤ 1 / 2 := min_le_left _ _
  have hα_B : 4 * α * B_sw ≤ η / 8 := by
    have h := mul_le_mul_of_nonneg_left (min_le_right _ _ : α ≤ (η / 8) / (4 * B_sw))
      (by positivity : 0 ≤ 4 * B_sw)
    have hid : 4 * B_sw * ((η / 8) / (4 * B_sw)) = η / 8 := by field_simp [hBsw_pos.ne']
    linarith
  set ε : ℝ := min (1 / 74) (α / (bjsLyapBound + 1))
  have hε0 : 0 < ε := lt_min (by norm_num) (by have := bjsLyapBound_nonneg; positivity)
  have hε74 : ε ≤ 1 / 74 := min_le_left _ _
  have hε_bjs : ε * bjsLyapBound ≤ α := by
    have hb := bjsLyapBound_nonneg
    have hmul := mul_le_mul_of_nonneg_left
      (min_le_right _ _ : ε ≤ α / (bjsLyapBound + 1)) hb
    have hle : bjsLyapBound * (α / (bjsLyapBound + 1)) ≤ α := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
    linarith
  obtain ⟨u₀, _, hMert⟩ := chen_allLevelsMertensCond hε0
  obtain ⟨N_V, hNV⟩ := chen_eulerProd_asymp_mul α hα_pos
  obtain ⟨C_cop, hCcop, hCop⟩ := shortSwitch_coprime_mass_replace
  obtain ⟨N_cov, hNcov_big, hCov⟩ := max_weightW_le_totalShortSwitchWeight
  obtain ⟨N_m, _, hNm⟩ := totalShortSwitchMass_upper_asymp hGRH (η / 8) (by positivity)
  obtain ⟨N_sp, _, hNsp⟩ := small_prime_sum_small_cai (δ := η / 4) (by positivity)
  obtain ⟨N_ct, _, hNct⟩ := coprime_tail_sum_small_cai hCcop (δ := η / 4) (by positivity)
  set Δ_lim : ℝ := (α / 2) * θSw
  have hΔlim_pos : 0 < Δ_lim := by dsimp [Δ_lim]; positivity
  set N_Q : ℕ := max 1048576 (Nat.ceil (Real.exp ((Real.log (prodSmallPrimes u₀) + 1) / Δ_lim)))
  set N₀ : ℕ := max (max (max N_V N_cov) (max N_m N_Q)) (max N_sp N_ct)
  have hN₀_big : 1048576 ≤ N₀ :=
    hNcov_big.trans ((le_max_right N_V N_cov).trans ((le_max_left _ _).trans (le_max_left _ _)))
  refine ⟨N₀, hN₀_big, fun N hN hEven => ?_⟩
  have hN_V : N_V ≤ N := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hN
  have hN_cov : N_cov ≤ N := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hN
  have hN_m : N_m ≤ N := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hN
  have hN_Q : N_Q ≤ N := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hN
  have hN_sp : N_sp ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN_ct : N_ct ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hNbig : 1048576 ≤ N := hN₀_big.trans hN
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  set z : ℝ := (N : ℝ) ^ (θSw / 2)
  have hz1 : 1 < z := Real.one_lt_rpow hN1 (by positivity)
  have hz_lo : (N : ℝ) ^ (t0 / 2) ≤ z :=
    Real.rpow_le_rpow_of_exponent_le hN1.le (by unfold t0 θSw; norm_num)
  have hz_hi : z ≤ (N : ℝ) := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN1.le
      (by unfold θSw; norm_num : θSw / 2 ≤ 1)
  set Δ_Q : ℝ := Real.log (prodSmallPrimes u₀) / Real.log (N : ℝ)
  have hΔQ_nn : 0 ≤ Δ_Q := div_nonneg (Real.log_nonneg (prodSmallPrimes_ge_one u₀)) hlogN.le
  have hΔQ_lt : Δ_Q < Δ_lim := by
    have hlog_ge : (Real.log (prodSmallPrimes u₀) + 1) / Δ_lim ≤ Real.log (N : ℝ) :=
      (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _)
        ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hN_Q)))
    dsimp [Δ_Q]
    rw [div_lt_iff₀ hlogN]
    have h := mul_le_mul_of_nonneg_left hlog_ge hΔlim_pos.le
    rw [mul_div_cancel₀ _ hΔlim_pos.ne'] at h
    linarith
  have hΔQ_quarter : Δ_Q ≤ θSw / 4 := by
    dsimp [Δ_lim] at hΔQ_lt; nlinarith only [hΔQ_lt, hα_half, hθSw_pos]
  set D_sieve : ℝ := (N : ℝ) ^ θSw / prodSmallPrimes u₀
  have hD_pos : 0 < D_sieve := by
    dsimp [D_sieve]; have := prodSmallPrimes_pos u₀; positivity
  have hlogD : Real.log D_sieve = (θSw - Δ_Q) * Real.log (N : ℝ) := by
    dsimp [D_sieve, Δ_Q]
    rw [Real.log_div (Real.rpow_pos_of_pos hNpos θSw).ne'
        (prodSmallPrimes_pos u₀).ne',
      Real.log_rpow hNpos θSw]
    field_simp [hlogN.ne']
  have hlogz : Real.log z = (θSw / 2) * Real.log (N : ℝ) :=
    Real.log_rpow hNpos (θSw / 2)
  set s : ℝ := Real.log D_sieve / Real.log z
  have hs_eq : s = (θSw - Δ_Q) / (θSw / 2) := by
    dsimp [s]; rw [hlogD, hlogz]; field_simp [hlogN.ne', hθSw_pos.ne']
  have hs_ge1 : 1 ≤ s := by
    rw [hs_eq, one_le_div (by positivity)]; linarith
  have hs_le3 : s ≤ 3 := by
    rw [hs_eq, div_le_iff₀ (by positivity)]; linarith
  have hDz : z ≤ D_sieve := by
    rw [← Real.log_le_log_iff (by linarith) hD_pos, hlogz, hlogD]
    exact mul_le_mul_of_nonneg_right (by linarith) hlogN.le
  set Q : Finset ℕ := (siftPrimes N 1 z).filter (fun p => (p : ℝ) < u₀)
  set P' : Finset ℕ := (siftPrimes N 1 z).filter (fun p => u₀ ≤ (p : ℝ))
  have hdisj : Disjoint Q P' := Finset.disjoint_left.mpr fun p h1 h2 => by
    linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
  have hQP : Q ∪ P' = siftPrimes N 1 z := by
    ext p; simp only [Q, P', Finset.mem_union, Finset.mem_filter]
    exact ⟨by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h,
      fun h => (lt_or_ge (p : ℝ) u₀).elim (fun h1 => Or.inl ⟨h, h1⟩) (fun h2 => Or.inr ⟨h, h2⟩)⟩
  have hQ_sub : Q ⊆ smallPrimeSet u₀ := fun p hp => by
    rcases Finset.mem_filter.mp hp with ⟨hs, hpu⟩
    rcases Finset.mem_filter.mp hs with ⟨_, hpP, hp2, _⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_ceil.mpr hpu), hpP, hp2⟩
  have hprime : ∀ p ∈ Q ∪ P', p.Prime := fun p hp => (Finset.mem_filter.mp (hQP ▸ hp)).2.1
  have hQ_V : 0 ≤ eulerProd chenG Q := Finset.prod_nonneg fun p hp => by
    have hp2 : 2 < p := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.2.1
    have hp2R : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
    simp only [chenG, hp2, ↓reduceIte]
    have : 1 / ((p : ℝ) - 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  have hP'_lt : ∀ p ∈ P', (p : ℝ) < z := fun p hp =>
    Nat.lt_ceil.mp (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1)
  have hg : ∀ p ∈ P', 0 ≤ chenG p ∧ chenG p ≤ 1 := fun p hp => by
    have hp2 : 2 < p := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.2.1
    have hp2R : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
    simp only [chenG, hp2, ↓reduceIte]
    exact ⟨one_div_nonneg.mpr (by linarith), by rw [div_le_one (by linarith)]; linarith⟩
  -- Split LHS into small-prime (`N - m < z`) and main-sifted (`z ≤ N - m`) parts
  have hsplit_all :
      (∑ m ∈ roughSqfreeGe3CandSmall N, max (weightW (occVec N m)) 0) =
      (∑ m ∈ (roughSqfreeGe3CandSmall N).filter (fun m => ((N - m : ℕ) : ℝ) < z),
          max (weightW (occVec N m)) 0) +
      (∑ m ∈ (roughSqfreeGe3CandSmall N).filter (fun m => z ≤ ((N - m : ℕ) : ℝ)),
          max (weightW (occVec N m)) 0) := by
    have h := (Finset.sum_filter_add_sum_filter_not (roughSqfreeGe3CandSmall N)
      (fun m => ((N - m : ℕ) : ℝ) < z)
      (fun m => max (weightW (occVec N m)) 0)).symm
    simpa only [not_lt] using h
  have hpart_sp := hNsp N hN_sp
  have hpart_main_le := sieveCount_switchFiberWeightSmall_ge (z := z) hNbig (hCov N hN_cov)
  -- Apply BJS upper sieve with mass X = totalShortSwitchMass N
  set X : ℝ := totalShortSwitchMass N
  have hX_nn : 0 ≤ X := totalShortSwitchMass_nonneg N
  have hub := upper_explicit_with_X (I := Finset.range (N + 1)) hdisj
    (switchFiberWeightSmall N) chenG hX_nn hz1 hDz hε0 hε74
    (fun n _ => switchFiberWeightSmall_nonneg N n) hprime hQ_V hP'_lt hg (hMert N 1 z)
  dsimp only at hub
  rw [hQP] at hub
  change sieveCount (Finset.range (N + 1)) (switchFiberWeightSmall N) (siftPrimes N 1 z) ≤
      (buchstabF cBuchstab s + ε * C1_bjs constDecaySeq ε * Real.exp 2 * h_bjs s) * X *
        eulerProd chenG (siftPrimes N 1 z) +
      riRemX (Finset.range (N + 1)) (switchFiberWeightSmall N) (gProd chenG)
        X Q P' (DPlus D_sieve) at hub
  -- Remainder bound
  have hrem_le : riRemX (Finset.range (N + 1)) (switchFiberWeightSmall N)
        (gProd chenG) X Q P' (DPlus D_sieve) ≤
      shortSwitchRemError N + (η / 4) * smallScale N := by
    have h1 := riRem_switch_small_le hdisj hQP hQ_sub hNbig rfl hCcop.le (hCop N hNbig)
      fun S hS T hT => (riRemPlus_modulus_bounds hdisj hprime (lt_of_lt_of_le hz1 hDz) hS hT).2.2
    have h2 := hNct N hN_ct
    linarith
  -- Main term bound
  set V_base : ℝ :=
    2 * singularFactor N 1 * Real.exp (-Real.eulerMascheroniConstant) / Real.log z
  have hV_le : eulerProd chenG (siftPrimes N 1 z) ≤ (1 + α) * V_base := by
    have h := (abs_le.mp (hNV N 1 z hN_V hEven le_rfl (by omega) hz_lo hz_hi)).2
    linarith
  have hF_gamma : buchstabF cBuchstab s * Real.exp (-Real.eulerMascheroniConstant) ≤ 1 + α := by
    rw [buchstabF_cBuchstab_mul_exp_neg_gamma (by linarith : s ≠ 0),
      u_F_on_zero_three (by linarith) hs_le3, mul_one, hs_eq]
    have hsimp : 2 / ((θSw - Δ_Q) / (θSw / 2)) = θSw / (θSw - Δ_Q) := by
      field_simp [hθSw_pos.ne', (show θSw - Δ_Q ≠ 0 by linarith)]
    rw [hsimp, div_le_iff₀ (by linarith)]
    have hα_Δ : (1 + α) * Δ_Q ≤ α * θSw := by
      dsimp [Δ_lim] at hΔQ_lt
      nlinarith only [hΔQ_lt, hα_pos, hα_half, hΔQ_nn, hθSw_pos]
    linarith
  have hC1_nn : 0 ≤ C1_bjs constDecaySeq ε :=
    tsum_nonneg fun _ => tauBJS_nonneg hε0.le (fun m hm => (validDecaySeq_const.1 m hm).1.le) _
  have hbjs_err : (ε * C1_bjs constDecaySeq ε * Real.exp 2 * h_bjs s) *
      Real.exp (-Real.eulerMascheroniConstant) ≤ α := by
    have hexp1 : Real.exp (-Real.eulerMascheroniConstant) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [Real.one_half_lt_eulerMascheroniConstant])
    have hh_le := exp_two_mul_h_bjs_le_one (by linarith : 0 ≤ s)
    have hC1_le := C1_bjs_le_lyapBound hε0 hε74
    have h1 : ε * C1_bjs constDecaySeq ε * Real.exp 2 * h_bjs s ≤ ε * bjsLyapBound := by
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
      have h := buchstabF_cBuchstab_mul_exp_neg_gamma (s := s) (by linarith only [hs_ge1])
      rw [u_F_on_zero_three (by linarith only [hs_ge1]) hs_le3, mul_one] at h
      have hpos : 0 < Real.exp (-Real.eulerMascheroniConstant) := Real.exp_pos _
      exact nonneg_of_mul_nonneg_left
        (h.symm ▸ div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (by linarith only [hs_ge1])) hpos
    have herr_nn : 0 ≤ ε * C1_bjs constDecaySeq ε * Real.exp 2 * h_bjs s := by
      have := h_bjs_nonneg s; positivity
    linarith
  have hmain_step1 : (buchstabF cBuchstab s + ε * C1_bjs constDecaySeq ε * Real.exp 2 * h_bjs s) * X *
        eulerProd chenG (siftPrimes N 1 z) ≤
      (1 + α) * (1 + 2 * α) * ((4 / θSw) * totalShortSwitchMass N) *
        (singularFactor N 1 / Real.log (N : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left hV_le (mul_nonneg hcoef_nn hX_nn)
    have hrew : (buchstabF cBuchstab s + ε * C1_bjs constDecaySeq ε * Real.exp 2 * h_bjs s) * X *
          ((1 + α) * V_base) =
        (1 + α) *
          (buchstabF cBuchstab s * Real.exp (-Real.eulerMascheroniConstant) +
            (ε * C1_bjs constDecaySeq ε * Real.exp 2 * h_bjs s) *
              Real.exp (-Real.eulerMascheroniConstant)) *
          ((4 / θSw) * totalShortSwitchMass N) *
          (singularFactor N 1 / Real.log (N : ℝ)) := by
      dsimp [X, V_base]; rw [hlogz]
      field_simp [hθSw_pos.ne', hlogN.ne']
      ring
    rw [hrew] at h1
    have hfac_nn : 0 ≤ ((4 / θSw) * totalShortSwitchMass N) *
        (singularFactor N 1 / Real.log (N : ℝ)) :=
      mul_nonneg (mul_nonneg (by positivity) (totalShortSwitchMass_nonneg N))
        (div_nonneg (singularFactor_pos N 1).le hlogN.le)
    have h2 : (1 + α) *
          (buchstabF cBuchstab s * Real.exp (-Real.eulerMascheroniConstant) +
            (ε * C1_bjs constDecaySeq ε * Real.exp 2 * h_bjs s) *
              Real.exp (-Real.eulerMascheroniConstant)) ≤
        (1 + α) * (1 + 2 * α) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h3 := mul_le_mul_of_nonneg_right h2 hfac_nn
    linarith [show (1 + α) * (1 + 2 * α) * (((4 / θSw) * totalShortSwitchMass N) *
        (singularFactor N 1 / Real.log (N : ℝ))) =
      (1 + α) * (1 + 2 * α) * ((4 / θSw) * totalShortSwitchMass N) *
        (singularFactor N 1 / Real.log (N : ℝ)) by ring,
      show (1 + α) * (buchstabF cBuchstab s * Real.exp (-Real.eulerMascheroniConstant) +
        ε * C1_bjs constDecaySeq ε * Real.exp 2 * h_bjs s *
          Real.exp (-Real.eulerMascheroniConstant)) *
        (((4 / θSw) * totalShortSwitchMass N) *
          (singularFactor N 1 / Real.log (N : ℝ))) =
      (1 + α) * (buchstabF cBuchstab s * Real.exp (-Real.eulerMascheroniConstant) +
        ε * C1_bjs constDecaySeq ε * Real.exp 2 * h_bjs s *
          Real.exp (-Real.eulerMascheroniConstant)) *
        ((4 / θSw) * totalShortSwitchMass N) *
        (singularFactor N 1 / Real.log (N : ℝ)) by ring]
  have hmass_asymp : (4 / θSw) * totalShortSwitchMass N ≤
      (I_sw + η / 8) * (XReal N / Real.log (N : ℝ)) := by
    rw [hIsw_eq]; exact hNm N hN_m
  have hIsw_nn : 0 ≤ I_sw + η / 8 := by
    have hnn : 0 ≤ (I_sw + η / 8) * (XReal N / Real.log (N : ℝ)) :=
      (mul_nonneg (by positivity) (totalShortSwitchMass_nonneg N)).trans hmass_asymp
    exact nonneg_of_mul_nonneg_left hnn (div_pos (XReal_pos (by omega)) hlogN)
  have hmain_step2 : (1 + α) * (1 + 2 * α) * ((4 / θSw) * totalShortSwitchMass N) *
        (singularFactor N 1 / Real.log (N : ℝ)) ≤
      (1 + α) * (1 + 2 * α) * (I_sw + η / 8) * smallScale N := by
    have h1 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hmass_asymp (by positivity : 0 ≤ (1 + α) * (1 + 2 * α)))
      (div_nonneg (singularFactor_pos N 1).le hlogN.le)
    refine h1.trans_eq ?_
    unfold smallScale
    field_simp [hlogN.ne']
  have hconst_le : (1 + α) * (1 + 2 * α) * (I_sw + η / 8) ≤ I_sw + η / 4 := by
    have h1 : (1 + α) * (1 + 2 * α) ≤ 1 + 4 * α := by nlinarith only [hα_pos, hα_half]
    have h4 : (1 + α) * (1 + 2 * α) * (I_sw + η / 8) ≤ (1 + 4 * α) * (I_sw + η / 8) :=
      mul_le_mul_of_nonneg_right h1 hIsw_nn
    have h5 : 4 * α * (I_sw + η / 8) ≤ 4 * α * B_sw :=
      mul_le_mul_of_nonneg_left hIsw_le_B (by positivity)
    linarith
  have hmain_le : (buchstabF cBuchstab s + ε * C1_bjs constDecaySeq ε * Real.exp 2 * h_bjs s) * X *
        eulerProd chenG (siftPrimes N 1 z) ≤
      (I_sw + η / 4) * smallScale N :=
    hmain_step1.trans (hmain_step2.trans
      (mul_le_mul_of_nonneg_right hconst_le (smallScale_pos (by omega)).le))
  have hss_pos := smallScale_pos (by omega : 2 ≤ N)
  have hηss : 0 ≤ η * smallScale N := mul_nonneg hη.le hss_pos.le
  rw [← hIsw_eq]
  linarith

end CaiShortSieveEval
