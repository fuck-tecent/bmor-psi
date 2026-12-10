import Mathlib
import Conjectures.Goldbach.ChenProgressionsNThirtieth.Core
import Conjectures.Goldbach.ChenProgressionsNThirtieth.BjsBridge
import Conjectures.Goldbach.ChenProgressionsNThirtieth.ExceptionalModuli
import Conjectures.Goldbach.ChenProgressionsNThirtieth.Mertens
import Conjectures.Goldbach.ChenProgressionsNThirtieth.SwitchBoxes
import Conjectures.Goldbach.ChenProgressionsNThirtieth.SieveDirect
import Conjectures.Goldbach.ChenProgressionsNThirtieth.SieveEval
import Conjectures.Goldbach.Chen1973ShiftedTwinPrimePlus2hP2.TwinCore
import Conjectures.Goldbach.Chen1973ShiftedTwinPrimePlus2hP2.TwinSwitchCover

open scoped BigOperators Classical
open Finset Filter BuchstabSwitching ChenCore BjsBridge ChenMertens SwitchBoxes SieveDirect SieveEval

namespace ChenTwin2h

private def distTo2h (h m : ℕ) : ℕ :=
  if 2 * h ≤ m then m - 2 * h else 2 * h - m

private lemma distTo2h_le {N h m : ℕ} (h2h : 2 * h ≤ N) (hm : m ≤ 2 * N) :
    distTo2h h m ≤ 2 * N := by
  unfold distTo2h; split_ifs <;> omega

private lemma dvd_distTo2h_iff (h m k : ℕ) : k ∣ distTo2h h m ↔ (m ≡ 2 * h [MOD k]) := by
  unfold distTo2h
  split_ifs with hle
  · constructor
    · intro hd
      have h1 := (Nat.modEq_zero_iff_dvd.mpr hd).add_right (2 * h)
      rw [Nat.sub_add_cancel hle, zero_add] at h1
      exact h1
    · intro hm
      exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' (2 * h)
        (by rw [Nat.sub_add_cancel hle, zero_add]; exact hm))
  · have hge : m ≤ 2 * h := by omega
    constructor
    · intro hd
      have h1 := (Nat.modEq_zero_iff_dvd.mpr hd).add_right m
      rw [Nat.sub_add_cancel hge, zero_add] at h1
      exact h1.symm
    · intro hm
      exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' m
        (by rw [Nat.sub_add_cancel hge, zero_add]; exact hm.symm))

private lemma prod_totient_of_prime_finset_tw {R : Finset ℕ} (hR : ∀ p ∈ R, p.Prime) :
    (∏ p ∈ R, p).totient = ∏ p ∈ R, (p - 1) := by
  induction R using Finset.induction_on with
  | empty => simp
  | insert p s hps ih =>
    have hp := hR p (mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hR q (mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) :=
      Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes hp (hs q hq)).mpr (fun h => hps (h ▸ hq))
    rw [prod_insert hps, prod_insert hps, Nat.totient_mul hcop, Nat.totient_prime hp, ih hs]

private lemma gProd_chenG_eq_inv_totient_tw {R : Finset ℕ} (hR : ∀ p ∈ R, p.Prime ∧ 2 < p) :
    gProd chenG (∏ p ∈ R, p) = 1 / (((∏ p ∈ R, p).totient : ℕ) : ℝ) := by
  unfold gProd
  rw [SieveDirect.primeFactors_prod_of_prime_sd (fun p hp => (hR p hp).1),
    prod_totient_of_prime_finset_tw (fun p hp => (hR p hp).1),
    Nat.cast_prod, one_div, ← prod_inv_distrib]
  refine prod_congr rfl fun p hp => ?_
  have hp2 := (hR p hp).2
  simp only [chenG, hp2, ↓reduceIte, one_div, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]

private lemma prod_union_injOn_tw {Q P' : Finset ℕ} (hdisj : Disjoint Q P')
    (hprime : ∀ p ∈ Q ∪ P', p.Prime) (W : Finset ℕ → Prop) [DecidablePred W] :
    Set.InjOn (fun ST : Finset ℕ × Finset ℕ => ∏ p ∈ ST.1 ∪ ST.2, p)
      ((Q.powerset ×ˢ P'.powerset.filter W : Finset (Finset ℕ × Finset ℕ)) :
        Set (Finset ℕ × Finset ℕ)) := by
  rintro ⟨S₁, T₁⟩ h₁ ⟨S₂, T₂⟩ h₂ heq
  rcases mem_product.mp h₁ with ⟨hS₁, hT₁⟩; rcases mem_product.mp h₂ with ⟨hS₂, hT₂⟩
  have hS₁Q := mem_powerset.mp hS₁; have hS₂Q := mem_powerset.mp hS₂
  have hT₁P := mem_powerset.mp (mem_filter.mp hT₁).1; have hT₂P := mem_powerset.mp (mem_filter.mp hT₂).1
  have hun : S₁ ∪ T₁ = S₂ ∪ T₂ := by
    rw [← SieveDirect.primeFactors_prod_of_prime_sd (fun p hp => hprime p (union_subset_union hS₁Q hT₁P hp)),
      ← SieveDirect.primeFactors_prod_of_prime_sd (fun p hp => hprime p (union_subset_union hS₂Q hT₂P hp))]
    exact congrArg Nat.primeFactors heq
  have hS : S₁ = S₂ := by
    ext p; constructor <;> intro hp
    · rcases mem_union.mp (hun ▸ mem_union_left T₁ hp) with h | h
      · exact h
      · exact absurd (hT₂P h) (disjoint_left.mp hdisj (hS₁Q hp))
    · rcases mem_union.mp (hun.symm ▸ mem_union_left T₂ hp) with h | h
      · exact h
      · exact absurd (hT₁P h) (disjoint_left.mp hdisj (hS₂Q hp))
  have hT : T₁ = T₂ := by
    ext p; constructor <;> intro hp
    · rcases mem_union.mp (hun ▸ mem_union_right S₁ hp) with h | h
      · exact absurd (hT₁P hp) (disjoint_left.mp hdisj (hS₂Q h))
      · exact h
    · rcases mem_union.mp (hun.symm ▸ mem_union_right S₂ hp) with h | h
      · exact absurd (hT₂P hp) (disjoint_left.mp hdisj (hS₁Q h))
      · exact h
  rw [hS, hT]

private noncomputable def twinSwitchFiberWeight (N h : ℕ) (n : ℕ) : ℝ :=
  ∑ m ∈ (Finset.Icc 1 (2 * N)).filter (fun m => distTo2h h m = n),
    SwitchBoxes.totalSwitchWeight N m

private lemma twinSwitchFiberWeight_nonneg (N h n : ℕ) : 0 ≤ twinSwitchFiberWeight N h n :=
  Finset.sum_nonneg fun m _ => SwitchBoxes.totalSwitchWeight_nonneg N m

private lemma sum_twinSwitchFiberWeight_filter {N h : ℕ} (h2h : 2 * h ≤ N)
    (P : ℕ → Prop) [DecidablePred P] :
    ∑ n ∈ (Finset.range (2 * N + 1)).filter P, twinSwitchFiberWeight N h n =
      ∑ m ∈ (Finset.Icc 1 (2 * N)).filter (fun m => P (distTo2h h m)),
        SwitchBoxes.totalSwitchWeight N m := by
  let S := (Finset.Icc 1 (2 * N)).filter (fun m => P (distTo2h h m))
  have hmaps : ∀ m ∈ S, distTo2h h m ∈ (Finset.range (2 * N + 1)).filter P := fun m hm => by
    rcases mem_filter.mp hm with ⟨hmI, hP⟩
    exact mem_filter.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le (distTo2h_le h2h (mem_Icc.mp hmI).2)), hP⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun m => SwitchBoxes.totalSwitchWeight N m)]
  refine sum_congr rfl fun n hn => ?_
  have hPn : P n := (mem_filter.mp hn).2
  unfold twinSwitchFiberWeight
  refine sum_congr ?_ fun _ _ => rfl
  ext m; simp only [S, mem_filter]
  exact ⟨fun ⟨hmI, hdist⟩ => ⟨⟨hmI, hdist.symm ▸ hPn⟩, hdist⟩, fun ⟨⟨hmI, _⟩, hdist⟩ => ⟨hmI, hdist⟩⟩

private lemma sieveDivMass_twinSwitchFiberWeight_eq {N h k : ℕ} (h2h : 2 * h ≤ N) :
    sieveDivMass (Finset.range (2 * N + 1)) (twinSwitchFiberWeight N h) k =
      ∑ m ∈ Finset.Icc 1 (2 * N),
        if Nat.mod m k = Nat.mod (2 * h) k then SwitchBoxes.totalSwitchWeight N m else 0 := by
  unfold sieveDivMass
  rw [sum_twinSwitchFiberWeight_filter h2h (fun n => k ∣ n), Finset.sum_filter]
  refine sum_congr rfl fun m _ => ?_
  have hiff : k ∣ distTo2h h m ↔ Nat.mod m k = Nat.mod (2 * h) k := dvd_distTo2h_iff h m k
  by_cases hm : Nat.mod m k = Nat.mod (2 * h) k <;> simp [hiff, hm]

private lemma sieveCount_twinSwitchFiberWeight_ge {N h : ℕ} {z : ℝ} (hN : 2 * h + 4 ≤ N) :
    ∑ m ∈ (twinRoughSqfreeGe3Cand N h).filter
        (fun m => ChenCore.occVec N m ∈ ChenCore.allSwitchOccs ∧ z ≤ ((m - 2 * h : ℕ) : ℝ)),
        max (ChenCore.weightW (ChenCore.occVec N m)) 0 ≤
      sieveCount (Finset.range (2 * N + 1)) (twinSwitchFiberWeight N h) (ChenCore.siftPrimes N 1 z) := by
  let S := (twinRoughSqfreeGe3Cand N h).filter
    (fun m => ChenCore.occVec N m ∈ ChenCore.allSwitchOccs ∧ z ≤ ((m - 2 * h : ℕ) : ℝ))
  let T := (Finset.Icc 1 (2 * N)).filter
    (fun m => ∀ q ∈ ChenCore.siftPrimes N 1 z, ¬ q ∣ distTo2h h m)
  have hsub : S ⊆ T := by
    intro m hm
    rcases mem_filter.mp hm with ⟨hm3, _, hzle⟩
    have hmR : m ∈ twinRoughCand N h := (mem_filter.mp hm3).1
    have hmsh : m ∈ twinShiftedCand N h := (mem_filter.mp hmR).1
    have hbd := twinShiftedCand_mem_bounds hN hmsh
    rcases mem_image.mp hmsh with ⟨p, hp, rfl⟩
    rcases mem_filter.mp hp with ⟨_, hpP, _⟩
    have hdist : distTo2h h (p + 2 * h) = p := by
      unfold distTo2h; simp [show 2 * h ≤ p + 2 * h by omega]
    have hpz : z ≤ (p : ℝ) := by simpa [Nat.add_sub_cancel] using hzle
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, fun q hq hqdiv => ?_⟩
    rw [hdist] at hqdiv
    rcases mem_filter.mp hq with ⟨hqR, hqP, _, _⟩
    have hqlt : (q : ℝ) < z := Nat.lt_ceil.mp (mem_range.mp hqR)
    have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hqP hpP).mp hqdiv
    subst hqp; linarith
  have hstep1 : ∑ m ∈ S, max (ChenCore.weightW (ChenCore.occVec N m)) 0 ≤
      ∑ m ∈ S, SwitchBoxes.totalSwitchWeight N m :=
    sum_le_sum fun m hm =>
      twin_max_weightW_le_totalSwitchWeight hN (mem_filter.mp hm).1 (mem_filter.mp hm).2.1
  have hstep2 : ∑ m ∈ S, SwitchBoxes.totalSwitchWeight N m ≤
      ∑ m ∈ T, SwitchBoxes.totalSwitchWeight N m :=
    sum_le_sum_of_subset_of_nonneg hsub fun m _ _ => SwitchBoxes.totalSwitchWeight_nonneg N m
  have hstep3 : sieveCount (Finset.range (2 * N + 1)) (twinSwitchFiberWeight N h)
      (ChenCore.siftPrimes N 1 z) = ∑ m ∈ T, SwitchBoxes.totalSwitchWeight N m := by
    unfold sieveCount
    exact sum_twinSwitchFiberWeight_filter (by omega)
      (fun n => ∀ q ∈ ChenCore.siftPrimes N 1 z, ¬ q ∣ n)
  linarith

private lemma twin_out_of_box_sum_small {δ : ℝ} (hδ : 0 < δ) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N h : ℕ, N₀ ≤ N → 2 * h + 4 ≤ N →
      ∑ m ∈ (twinRoughSqfreeGe3Cand N h).filter (fun m => ChenCore.occVec N m ∉ ChenCore.allSwitchOccs),
          max (ChenCore.weightW (ChenCore.occVec N m)) 0 ≤
        δ * ChenCore.mainScale N 1 := by
  obtain ⟨Na, hNa4, hNa⟩ := SieveDirect.exists_nat_log_pow_le_rpow
    (c := δ / (16 * 576)) (α := 1 / 1000) (by positivity) (by norm_num) 2
  obtain ⟨Nb, _, hNb⟩ := SieveDirect.exists_nat_log_pow_le_rpow
    (c := δ / (16 * 576)) (α := 1) (by positivity) (by norm_num) 2
  refine ⟨max Na Nb, le_trans hNa4 (le_max_left _ _), fun N h hN h2h => ?_⟩
  have hNaN : Na ≤ N := (le_max_left _ _).trans hN
  have hNbN : Nb ≤ N := (le_max_right _ _).trans hN
  have hN4 : 4 ≤ N := hNa4.trans hNaN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hraw := twin_sum_not_mem_allSwitchOccs_le h2h
  have hp1 : 576 * (N : ℝ) ^ (999 / 1000 : ℝ) ≤ (δ / 4) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
    have hmul : 576 * (Real.log (N : ℝ)) ^ 2 ≤ (δ / 16) * (N : ℝ) ^ (1 / 1000 : ℝ) := by
      have := mul_le_mul_of_nonneg_left (hNa N hNaN) (by norm_num : (0 : ℝ) ≤ 576)
      linarith [show (576 : ℝ) * (δ / (16 * 576) * (N : ℝ) ^ (1 / 1000 : ℝ)) =
        (δ / 16) * (N : ℝ) ^ (1 / 1000 : ℝ) by ring]
    rw [le_div_iff₀ (sq_pos_of_pos hlog)]
    calc 576 * (N : ℝ) ^ (999 / 1000 : ℝ) * (Real.log (N : ℝ)) ^ 2
        = (N : ℝ) ^ (999 / 1000 : ℝ) * (576 * (Real.log (N : ℝ)) ^ 2) := by ring
      _ ≤ (N : ℝ) ^ (999 / 1000 : ℝ) * ((δ / 16) * (N : ℝ) ^ (1 / 1000 : ℝ)) :=
            mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = (δ / 16) * ((N : ℝ) ^ (999 / 1000 : ℝ) * (N : ℝ) ^ (1 / 1000 : ℝ)) := by ring
      _ = (δ / 16) * (N : ℝ) := by
            rw [← Real.rpow_add hNpos, show (999 / 1000 : ℝ) + 1 / 1000 = 1 by norm_num, Real.rpow_one]
      _ ≤ (δ / 4) * (N : ℝ) := by nlinarith
  have hp2 : (576 : ℝ) ≤ (δ / 4) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
    have hmul : 576 * (Real.log (N : ℝ)) ^ 2 ≤ (δ / 16) * (N : ℝ) := by
      have h := mul_le_mul_of_nonneg_left (hNb N hNbN) (by norm_num : (0 : ℝ) ≤ 576)
      rw [Real.rpow_one] at h
      linarith [show (576 : ℝ) * (δ / (16 * 576) * (N : ℝ)) = (δ / 16) * (N : ℝ) by ring]
    rw [le_div_iff₀ (sq_pos_of_pos hlog)]
    have hnn : 0 ≤ δ * (N : ℝ) := by positivity
    linarith
  have hms := SieveDirect.mainScale_ge_div (N := N) (d := 1) (by omega) le_rfl
  simp only [Nat.cast_one, one_mul] at hms
  have htot : 576 * ((N : ℝ) ^ (999 / 1000 : ℝ) + 1) ≤
      δ * ((1 / 2 : ℝ) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) := by
    have hring : δ * ((1 / 2 : ℝ) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) =
        (δ / 4) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 + (δ / 4) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by ring
    linarith
  exact hraw.trans (htot.trans (mul_le_mul_of_nonneg_left hms hδ.le))

private lemma twin_small_prime_sum_small {δ : ℝ} (hδ : 0 < δ) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N h : ℕ, N₀ ≤ N → 2 * h + 4 ≤ N →
      ∑ m ∈ (twinRoughSqfreeGe3Cand N h).filter
          (fun m => ChenCore.occVec N m ∈ ChenCore.allSwitchOccs ∧
            ((m - 2 * h : ℕ) : ℝ) < (N : ℝ) ^ (ChenCore.θ / 2)),
          max (ChenCore.weightW (ChenCore.occVec N m)) 0 ≤
        δ * ChenCore.mainScale N 1 := by
  obtain ⟨N₀, hN₀4, hN₀⟩ := SieveDirect.exists_nat_log_pow_le_rpow
    (c := δ / (2 * 1152)) (α := 1 - ChenCore.θ / 2)
    (by positivity) (by unfold ChenCore.θ; norm_num) 2
  refine ⟨N₀, hN₀4, fun N h hN h2h => ?_⟩
  have hN4 : 4 ≤ N := hN₀4.trans hN
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  set z : ℝ := (N : ℝ) ^ (ChenCore.θ / 2)
  have hz_ge1 : 1 ≤ z := Real.one_le_rpow hN1.le (by unfold ChenCore.θ; norm_num)
  let S := (twinRoughSqfreeGe3Cand N h).filter
    (fun m => ChenCore.occVec N m ∈ ChenCore.allSwitchOccs ∧ ((m - 2 * h : ℕ) : ℝ) < z)
  have hterm : ∀ m ∈ S, max (ChenCore.weightW (ChenCore.occVec N m)) 0 ≤ 576 := fun m hm => by
    have hmR : m ∈ twinRoughCand N h := (mem_filter.mp (mem_filter.mp hm).1).1
    have hbd := twinShiftedCand_mem_bounds h2h (mem_filter.mp hmR).1
    have hlen : (ChenCore.occVec N m).length ≤ 15 := by
      rw [ChenCore.occVec_length]
      exact primeFactors_card_le_15_of_bounds (by omega) (by omega) hbd.2 (mem_filter.mp hmR).2
    exact max_le ((le_abs_self _).trans (ChenCore.abs_weightW_le_576 hlen)) (by norm_num)
  have hcard : S.card ≤ Nat.ceil z := by
    refine (Finset.card_le_card_of_injOn (fun m => m - 2 * h)
      (s := S) (t := Finset.range (Nat.ceil z))
      (fun m hm => mem_range.mpr (Nat.lt_ceil.mpr (mem_filter.mp hm).2.2))
      (fun m₁ hm₁ m₂ hm₂ heq => by
        have h1 : 2 * h ≤ m₁ := by
          have hmsh := (mem_filter.mp (mem_filter.mp (mem_filter.mp hm₁).1).1).1
          rcases mem_image.mp hmsh with ⟨p, _, rfl⟩; omega
        have h2 : 2 * h ≤ m₂ := by
          have hmsh := (mem_filter.mp (mem_filter.mp (mem_filter.mp hm₂).1).1).1
          rcases mem_image.mp hmsh with ⟨p, _, rfl⟩; omega
        dsimp only at heq; omega)).trans (by simp)
  have hcardR : (S.card : ℝ) ≤ 2 * z := by
    have h1 : (S.card : ℝ) ≤ (Nat.ceil z : ℝ) := by exact_mod_cast hcard
    linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ z)]
  have hsum : ∑ m ∈ S, max (ChenCore.weightW (ChenCore.occVec N m)) 0 ≤ 1152 * z := by
    calc ∑ m ∈ S, max (ChenCore.weightW (ChenCore.occVec N m)) 0
        ≤ ∑ _m ∈ S, (576 : ℝ) := sum_le_sum hterm
      _ = 576 * (S.card : ℝ) := by simp [mul_comm]
      _ ≤ 576 * (2 * z) := mul_le_mul_of_nonneg_left hcardR (by norm_num)
      _ = 1152 * z := by ring
  have hmul : 1152 * (Real.log (N : ℝ)) ^ 2 ≤ (δ / 2) * (N : ℝ) ^ (1 - ChenCore.θ / 2) := by
    have := mul_le_mul_of_nonneg_left (hN₀ N hN) (by norm_num : (0 : ℝ) ≤ 1152)
    linarith [show (1152 : ℝ) * (δ / (2 * 1152) * (N : ℝ) ^ (1 - ChenCore.θ / 2)) =
      (δ / 2) * (N : ℝ) ^ (1 - ChenCore.θ / 2) by ring]
  have hms := SieveDirect.mainScale_ge_div (N := N) (d := 1) (by omega) le_rfl
  simp only [Nat.cast_one, one_mul] at hms
  have hbd : 1152 * z ≤ δ * ((1 / 2 : ℝ) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) := by
    rw [show δ * ((1 / 2 : ℝ) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) =
        (δ / 2) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 by ring, le_div_iff₀ (sq_pos_of_pos hlog)]
    calc 1152 * z * (Real.log (N : ℝ)) ^ 2
        = z * (1152 * (Real.log (N : ℝ)) ^ 2) := by ring
      _ ≤ z * ((δ / 2) * (N : ℝ) ^ (1 - ChenCore.θ / 2)) := mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = (δ / 2) * ((N : ℝ) ^ (ChenCore.θ / 2) * (N : ℝ) ^ (1 - ChenCore.θ / 2)) := by dsimp [z]; ring
      _ = (δ / 2) * (N : ℝ) := by
            rw [← Real.rpow_add hNpos, show ChenCore.θ / 2 + (1 - ChenCore.θ / 2) = 1 by ring, Real.rpow_one]
  exact hsum.trans (hbd.trans (mul_le_mul_of_nonneg_left hms hδ.le))

private lemma twin_coprime_tail_sum_small {C_ap δ : ℝ} (hCap : 0 < C_ap) (hδ : 0 < δ) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      C_ap * (N : ℝ) ^ (1 - ChenCore.t0 / 2) *
          (Real.log (N : ℝ)) ^ (15 * (SwitchBoxes.gridB + 1) + 1) *
          (∑ k ∈ Finset.Icc 1 ⌊(N : ℝ) ^ ChenCore.θ⌋₊, (1 : ℝ) / (k.totient : ℝ)) ≤
        δ * ChenCore.mainScale N 1 := by
  let K_c : ℝ := C_ap * (2 * Real.exp 1)
  have hKc : 0 < K_c := by dsimp [K_c]; positivity
  obtain ⟨N₀, hN₀4, hN₀⟩ := SieveDirect.exists_nat_log_pow_le_rpow
    (c := δ / (2 * K_c)) (α := ChenCore.t0 / 2)
    (by positivity) (by unfold ChenCore.t0; norm_num) (15 * (SwitchBoxes.gridB + 1) + 4)
  refine ⟨N₀, hN₀4, fun N hN => ?_⟩
  have hN4 : 4 ≤ N := hN₀4.trans hN
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlog_ge1 : 1 ≤ Real.log (N : ℝ) := (Real.log_exp 1).symm.trans_le
    (Real.log_le_log (Real.exp_pos 1)
      ((by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 4).trans (by exact_mod_cast hN4)))
  have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
  set D : ℕ := ⌊(N : ℝ) ^ ChenCore.θ⌋₊
  have hD1 : 1 ≤ D := Nat.le_floor (by simpa using Real.one_le_rpow hN1.le (by unfold ChenCore.θ; norm_num))
  have hD_leN : (D : ℝ) ≤ (N : ℝ) :=
    (Nat.floor_le (by positivity)).trans (Real.rpow_le_self_of_one_le hN1.le (by unfold ChenCore.θ; norm_num))
  have hlogD : 1 + Real.log (D : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    linarith [Real.log_le_log (by exact_mod_cast hD1 : (0 : ℝ) < (D : ℝ)) hD_leN]
  have hsum_tot : ∑ k ∈ Finset.Icc 1 D, (1 : ℝ) / (k.totient : ℝ) ≤
      (2 * Real.exp 1) * Real.log (N : ℝ) := by
    have h0 := ExceptionalModuli.sum_inv_totient_mul_le 1 D le_rfl hD1
    simp only [one_mul, Nat.totient_one, Nat.cast_one, div_one] at h0
    exact h0.trans (by nlinarith [Real.exp_pos 1])
  have hmul : K_c * (Real.log (N : ℝ)) ^ (15 * (SwitchBoxes.gridB + 1) + 4) ≤
      (δ / 2) * (N : ℝ) ^ (ChenCore.t0 / 2) := by
    have h := mul_le_mul_of_nonneg_left (hN₀ N hN) hKc.le
    have hid : K_c * (δ / (2 * K_c) * (N : ℝ) ^ (ChenCore.t0 / 2)) =
        (δ / 2) * (N : ℝ) ^ (ChenCore.t0 / 2) := by field_simp [hKc.ne']
    linarith
  have hstep1 : C_ap * (N : ℝ) ^ (1 - ChenCore.t0 / 2) *
        (Real.log (N : ℝ)) ^ (15 * (SwitchBoxes.gridB + 1) + 1) *
        (∑ k ∈ Finset.Icc 1 D, (1 : ℝ) / (k.totient : ℝ)) ≤
      K_c * (N : ℝ) ^ (1 - ChenCore.t0 / 2) * (Real.log (N : ℝ)) ^ (15 * (SwitchBoxes.gridB + 1) + 2) := by
    calc _ ≤ C_ap * (N : ℝ) ^ (1 - ChenCore.t0 / 2) *
            (Real.log (N : ℝ)) ^ (15 * (SwitchBoxes.gridB + 1) + 1) *
            ((2 * Real.exp 1) * Real.log (N : ℝ)) := mul_le_mul_of_nonneg_left hsum_tot (by positivity)
      _ = K_c * (N : ℝ) ^ (1 - ChenCore.t0 / 2) * (Real.log (N : ℝ)) ^ (15 * (SwitchBoxes.gridB + 1) + 2) := by
            dsimp [K_c]; rw [pow_succ]; ring
  have hstep2 : K_c * (N : ℝ) ^ (1 - ChenCore.t0 / 2) *
        (Real.log (N : ℝ)) ^ (15 * (SwitchBoxes.gridB + 1) + 2) ≤
      (δ / 2) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hlog_pos)]
    have hpow4 : (Real.log (N : ℝ)) ^ (15 * (SwitchBoxes.gridB + 1) + 2) * (Real.log (N : ℝ)) ^ 2 =
        (Real.log (N : ℝ)) ^ (15 * (SwitchBoxes.gridB + 1) + 4) := by rw [← pow_add]
    calc _ = (N : ℝ) ^ (1 - ChenCore.t0 / 2) *
              (K_c * (Real.log (N : ℝ)) ^ (15 * (SwitchBoxes.gridB + 1) + 4)) := by rw [← hpow4]; ring
      _ ≤ (N : ℝ) ^ (1 - ChenCore.t0 / 2) * ((δ / 2) * (N : ℝ) ^ (ChenCore.t0 / 2)) :=
            mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = (δ / 2) * ((N : ℝ) ^ (1 - ChenCore.t0 / 2) * (N : ℝ) ^ (ChenCore.t0 / 2)) := by ring
      _ = (δ / 2) * (N : ℝ) := by
            rw [← Real.rpow_add hNpos, show (1 - ChenCore.t0 / 2) + ChenCore.t0 / 2 = 1 by ring, Real.rpow_one]
  have hms := SieveDirect.mainScale_ge_div (N := N) (d := 1) (by omega) le_rfl
  simp only [Nat.cast_one, one_mul] at hms
  exact hstep1.trans (hstep2.trans (by
    have := mul_le_mul_of_nonneg_left hms hδ.le
    linarith [show δ * ((1 / 2 : ℝ) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) =
      (δ / 2) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 by ring]))

private lemma riRem_twinSwitch_le {N h : ℕ} {u₀ z D_sieve C_ap : ℝ}
    {Q P' : Finset ℕ} (hdisj : Disjoint Q P') (hQP : Q ∪ P' = ChenCore.siftPrimes N 1 z)
    (hQ_sub : Q ⊆ SieveDirect.smallPrimeSet u₀)
    (hN : 2 * h + 4 ≤ N) (hS : SamePrimes2h N h)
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
    SieveDirect.riRemX (Finset.range (2 * N + 1)) (twinSwitchFiberWeight N h) (gProd ChenCore.chenG)
        (SwitchBoxes.totalSwitchMass N) Q P' (DPlus D_sieve) ≤
      switchRemError N 1 +
        C_ap * (N : ℝ) ^ (1 - ChenCore.t0 / 2) *
          (Real.log (N : ℝ)) ^ (15 * (SwitchBoxes.gridB + 1) + 1) *
          (∑ k ∈ Finset.Icc 1 ⌊(N : ℝ) ^ ChenCore.θ⌋₊, (1 : ℝ) / (k.totient : ℝ)) := by
  have hprime : ∀ p ∈ Q ∪ P', p.Prime := fun p hp => (mem_filter.mp (hQP ▸ hp)).2.1
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hQ_le : (∏ q ∈ Q, (q : ℝ)) ≤ SieveDirect.prodSmallPrimes u₀ :=
    prod_le_prod_of_subset_of_one_le₀ hQ_sub
      (fun q hq => by exact_mod_cast (mem_filter.mp (hQ_sub hq)).2.1.pos.le)
      (fun q hq _ => by exact_mod_cast (mem_filter.mp hq).2.1.one_le)
  have hD_nn : 0 ≤ D_sieve := by rw [hD_eq]; have := SieveDirect.prodSmallPrimes_pos u₀; positivity
  set dom := Q.powerset ×ˢ P'.powerset.filter (DPlus D_sieve)
  set F : ℕ → ℝ := fun k =>
    SwitchBoxes.switchBoxErrorSum N k +
      C_ap * (N : ℝ) ^ (1 - ChenCore.t0 / 2) *
        (Real.log (N : ℝ)) ^ (15 * (SwitchBoxes.gridB + 1) + 1) / (k.totient : ℝ)
  have hmaps : ∀ ST ∈ dom, (∏ p ∈ ST.1 ∪ ST.2, p) ∈ Finset.Icc 1 ⌊(N : ℝ) ^ ChenCore.θ⌋₊ := fun ST hST => by
    rcases mem_product.mp hST with ⟨hS0, hT0⟩
    have hk_pos : 1 ≤ ∏ p ∈ ST.1 ∪ ST.2, p := prod_pos fun p hp =>
      (hprime p (union_subset_union (mem_powerset.mp hS0) (mem_powerset.mp (mem_filter.mp hT0).1) hp)).pos
    have hk_lt : ((∏ p ∈ ST.1 ∪ ST.2, p : ℕ) : ℝ) < (N : ℝ) ^ ChenCore.θ :=
      calc ((∏ p ∈ ST.1 ∪ ST.2, p : ℕ) : ℝ)
          < (∏ q ∈ Q, (q : ℝ)) * D_sieve := hW_bound ST.1 hS0 ST.2 hT0
        _ ≤ SieveDirect.prodSmallPrimes u₀ * D_sieve := mul_le_mul_of_nonneg_right hQ_le hD_nn
        _ = (N : ℝ) ^ ChenCore.θ := by rw [hD_eq]; field_simp [(SieveDirect.prodSmallPrimes_pos u₀).ne']
    exact mem_Icc.mpr ⟨hk_pos, Nat.le_floor hk_lt.le⟩
  have hterm : ∀ ST ∈ dom,
      |sieveDivMass (Finset.range (2 * N + 1)) (twinSwitchFiberWeight N h) (∏ p ∈ ST.1 ∪ ST.2, p) -
        gProd ChenCore.chenG (∏ p ∈ ST.1 ∪ ST.2, p) * SwitchBoxes.totalSwitchMass N| ≤
      F (∏ p ∈ ST.1 ∪ ST.2, p) := fun ST hST => by
    rcases mem_product.mp hST with ⟨hS0, hT0⟩
    set R := ST.1 ∪ ST.2
    set k := ∏ p ∈ R, p
    have hR_sift : ∀ p ∈ R, p ∈ ChenCore.siftPrimes N 1 z := fun p hp =>
      hQP ▸ union_subset_union (mem_powerset.mp hS0) (mem_powerset.mp (mem_filter.mp hT0).1) hp
    have hR_prop : ∀ p ∈ R, p.Prime ∧ 2 < p ∧ ¬ p ∣ N := fun p hp => by
      rcases mem_filter.mp (hR_sift p hp) with ⟨_, hpP, hp2, hpnd⟩
      exact ⟨hpP, hp2, by simpa using hpnd⟩
    have hk_pos : 0 < k := prod_pos fun p hp => (hR_prop p hp).1.pos
    have hcop_Nk : Nat.Coprime N k := Nat.Coprime.prod_right fun p hp =>
      ((hR_prop p hp).1.coprime_iff_not_dvd.mpr (hR_prop p hp).2.2).symm
    have hcop_2hk : Nat.Coprime (2 * h) k := hS.coprime_iff.mp hcop_Nk
    have hcop_c : Nat.Coprime (Nat.mod (2 * h) k) k := by
      change Nat.gcd ((2 * h) % k) k = 1
      rw [← Nat.gcd_rec, Nat.gcd_comm]
      exact hcop_2hk
    have hmain_eq : gProd ChenCore.chenG k * SwitchBoxes.totalSwitchMass N =
        SwitchBoxes.totalSwitchMass N / (k.totient : ℝ) := by
      rw [gProd_chenG_eq_inv_totient_tw (fun p hp => ⟨(hR_prop p hp).1, (hR_prop p hp).2.1⟩)]; ring
    have hk_le : (k : ℝ) ≤ (N : ℝ) :=
      ((by exact_mod_cast (mem_Icc.mp (hmaps ST hST)).2 : (k : ℝ) ≤ (⌊(N : ℝ) ^ ChenCore.θ⌋₊ : ℝ)).trans
        (Nat.floor_le (by positivity))).trans
        (Real.rpow_le_self_of_one_le hN1 (by unfold ChenCore.θ; norm_num))
    rw [sieveDivMass_twinSwitchFiberWeight_eq (by omega), hmain_eq]
    exact hap k (Nat.mod (2 * h) k) hk_pos hk_le (Nat.mod_lt (2 * h) hk_pos) hcop_c
  have hF_nn : ∀ k ∈ Finset.Icc 1 ⌊(N : ℝ) ^ ChenCore.θ⌋₊, 0 ≤ F k := fun k _ => by
    have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
    exact add_nonneg (SwitchBoxes.switchBoxErrorSum_nonneg N k) (by positivity)
  have hsum_F : ∑ k ∈ Finset.Icc 1 ⌊(N : ℝ) ^ ChenCore.θ⌋₊, F k =
      switchRemError N 1 +
        C_ap * (N : ℝ) ^ (1 - ChenCore.t0 / 2) *
          (Real.log (N : ℝ)) ^ (15 * (SwitchBoxes.gridB + 1) + 1) *
          (∑ k ∈ Finset.Icc 1 ⌊(N : ℝ) ^ ChenCore.θ⌋₊, (1 : ℝ) / (k.totient : ℝ)) := by
    unfold switchRemError; dsimp [F]; simp only [one_mul]
    rw [sum_add_distrib, mul_sum]; congr 1; exact sum_congr rfl fun k _ => by ring
  rw [SieveDirect.riRemX, ← sum_product', ← hsum_F]
  refine (sum_le_sum hterm).trans ?_
  rw [← sum_image (prod_union_injOn_tw hdisj hprime (DPlus D_sieve))]
  exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hmaps) fun k hk _ => hF_nn k hk

private lemma totalSwitchMass_nonneg_tw (N : ℕ) : 0 ≤ SwitchBoxes.totalSwitchMass N := by
  unfold SwitchBoxes.totalSwitchMass
  refine List.sum_nonneg fun x hx => ?_
  rcases List.mem_map.mp hx with ⟨v, hv, rfl⟩
  exact mul_nonneg (SwitchBoxes.posSwitchOccs_weightW_pos hv).le
    (Finset.sum_nonneg fun _ _ => SwitchBoxes.switchWeight_nonneg N v _)

private lemma realSwitchIntegral_nonneg_tw : 0 ≤ BjsBridge.realSwitchIntegral := by
  unfold BjsBridge.realSwitchIntegral
  have hθ : 0 < ChenCore.θ := by unfold ChenCore.θ; norm_num
  refine mul_nonneg (by positivity) (List.sum_nonneg fun x hx => ?_)
  rcases List.mem_map.mp hx with ⟨v, hv, rfl⟩
  have hmem := (ChenCore.mem_allSwitchOccs_iff v).mp hv
  have hne : v ≠ [] := by intro h; subst h; simp at hmem
  have hJ : 0 ≤ BjsBridge.switchOccJ v := by
    unfold BjsBridge.switchOccJ
    exact div_nonneg (SwitchBoxes.switchSliceIntegral_basic v hne hmem.2.2.1 1).1 (Nat.cast_nonneg _)
  exact mul_nonneg (le_max_right _ _) hJ

theorem twin_switched_sieve_upper_bound (η : ℝ) (hη : 0 < η) :
    ∃ N₂ : ℕ, 4 ≤ N₂ ∧ ∀ N h : ℕ,
      N₂ ≤ N → 2 * h + 4 ≤ N → SamePrimes2h N h →
      (∑ m ∈ twinRoughSqfreeGe3Cand N h, max (ChenCore.weightW (ChenCore.occVec N m)) 0) ≤
        (BjsBridge.realSwitchIntegral + η) * ChenCore.mainScale N 1 + switchRemError N 1 := by
  have hθ_pos : 0 < ChenCore.θ := by unfold ChenCore.θ; norm_num
  obtain ⟨I_sw, hIsw_eq, hIsw_nn⟩ : ∃ I : ℝ, I = BjsBridge.realSwitchIntegral ∧ 0 ≤ I :=
    ⟨BjsBridge.realSwitchIntegral, rfl, realSwitchIntegral_nonneg_tw⟩
  set B_sw : ℝ := I_sw + η / 8 + 1
  have hBsw_pos : 0 < B_sw := by dsimp [B_sw]; linarith
  set α : ℝ := min (1 / 2) ((η / 8) / (4 * B_sw))
  have hα_pos : 0 < α := lt_min (by norm_num) (by positivity)
  have hα_half : α ≤ 1 / 2 := min_le_left _ _
  have hα_B : 4 * α * B_sw ≤ η / 8 := by
    have h := mul_le_mul_of_nonneg_left (min_le_right _ _ : α ≤ (η / 8) / (4 * B_sw)) (by positivity : 0 ≤ 4 * B_sw)
    have hid : 4 * B_sw * ((η / 8) / (4 * B_sw)) = η / 8 := by field_simp [hBsw_pos.ne']
    linarith
  set ε : ℝ := min (1 / 74) (α / (SieveDirect.bjsLyapBound + 1))
  have hε0 : 0 < ε := lt_min (by norm_num) (by have := SieveDirect.bjsLyapBound_nonneg; positivity)
  have hε74 : ε ≤ 1 / 74 := min_le_left _ _
  have hε_bjs : ε * SieveDirect.bjsLyapBound ≤ α := by
    have hb := SieveDirect.bjsLyapBound_nonneg
    have hmul := mul_le_mul_of_nonneg_left (min_le_right _ _ : ε ≤ α / (SieveDirect.bjsLyapBound + 1)) hb
    have hle : SieveDirect.bjsLyapBound * (α / (SieveDirect.bjsLyapBound + 1)) ≤ α := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
    linarith
  obtain ⟨u₀, _, hMert⟩ := ChenMertens.chen_allLevelsMertensCond hε0
  obtain ⟨N_V, hNV⟩ := ChenMertens.chen_eulerProd_asymp_mul α hα_pos
  obtain ⟨C_ap, hCap, hAP_ev⟩ := SwitchBoxes.totalSwitchWeight_ap_approx
  obtain ⟨N_ap, hNap⟩ := Filter.eventually_atTop.mp hAP_ev
  obtain ⟨N_m, hNm⟩ := Filter.eventually_atTop.mp (SwitchBoxes.total_switch_mass_asymp (η / 8) (by positivity))
  obtain ⟨N_out, hNout4, hNout⟩ := twin_out_of_box_sum_small (δ := η / 4) (by positivity)
  obtain ⟨N_sp, _, hNsp⟩ := twin_small_prime_sum_small (δ := η / 4) (by positivity)
  obtain ⟨N_ct, _, hNct⟩ := twin_coprime_tail_sum_small hCap (δ := η / 4) (by positivity)
  set Δ_lim : ℝ := (α / 2) * ChenCore.θ
  have hΔlim_pos : 0 < Δ_lim := by dsimp [Δ_lim]; positivity
  set N_Q : ℕ := max 4 (Nat.ceil (Real.exp ((Real.log (SieveDirect.prodSmallPrimes u₀) + 1) / Δ_lim)))
  set N₂ : ℕ := max (max (max N_V N_ap) (max N_m N_Q)) (max (max N_out N_sp) N_ct)
  refine ⟨N₂, le_trans hNout4 ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))),
    fun N h hN h2h hS => ?_⟩
  have hN_V : N_V ≤ N := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hN
  have hN_ap : N_ap ≤ N := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hN
  have hN_m : N_m ≤ N := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hN
  have hN_Q : N_Q ≤ N := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hN
  have hN_out : N_out ≤ N := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hN
  have hN_sp : N_sp ≤ N := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hN
  have hN_ct : N_ct ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hN4 : 4 ≤ N := hNout4.trans hN_out
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  set z : ℝ := (N : ℝ) ^ (ChenCore.θ / 2)
  have hz1 : 1 < z := Real.one_lt_rpow hN1 (by positivity)
  have hz_lo : (N : ℝ) ^ (ChenCore.t0 / 2) ≤ z :=
    Real.rpow_le_rpow_of_exponent_le hN1.le (by unfold ChenCore.t0 ChenCore.θ; norm_num)
  have hz_hi : z ≤ (N : ℝ) := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN1.le (by unfold ChenCore.θ; norm_num : ChenCore.θ / 2 ≤ 1)
  set Δ_Q : ℝ := Real.log (SieveDirect.prodSmallPrimes u₀) / Real.log (N : ℝ)
  have hΔQ_nn : 0 ≤ Δ_Q := div_nonneg (Real.log_nonneg (SieveDirect.prodSmallPrimes_ge_one u₀)) hlogN.le
  have hΔQ_lt : Δ_Q < Δ_lim := by
    have hlog_ge : (Real.log (SieveDirect.prodSmallPrimes u₀) + 1) / Δ_lim ≤ Real.log (N : ℝ) :=
      (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _)
        ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hN_Q)))
    dsimp [Δ_Q]; rw [div_lt_iff₀ hlogN]
    have h0 := mul_le_mul_of_nonneg_left hlog_ge hΔlim_pos.le
    rw [mul_div_cancel₀ _ hΔlim_pos.ne'] at h0; linarith
  have hΔQ_quarter : Δ_Q ≤ ChenCore.θ / 4 := by dsimp [Δ_lim] at hΔQ_lt; nlinarith only [hΔQ_lt, hα_half, hθ_pos]
  set D_sieve : ℝ := (N : ℝ) ^ ChenCore.θ / SieveDirect.prodSmallPrimes u₀
  have hD_pos : 0 < D_sieve := by dsimp [D_sieve]; have := SieveDirect.prodSmallPrimes_pos u₀; positivity
  have hlogD : Real.log D_sieve = (ChenCore.θ - Δ_Q) * Real.log (N : ℝ) := by
    dsimp [D_sieve, Δ_Q]
    rw [Real.log_div (Real.rpow_pos_of_pos hNpos ChenCore.θ).ne' (SieveDirect.prodSmallPrimes_pos u₀).ne',
      Real.log_rpow hNpos ChenCore.θ]; field_simp [hlogN.ne']
  have hlogz : Real.log z = (ChenCore.θ / 2) * Real.log (N : ℝ) := Real.log_rpow hNpos (ChenCore.θ / 2)
  set s : ℝ := Real.log D_sieve / Real.log z
  have hs_eq : s = (ChenCore.θ - Δ_Q) / (ChenCore.θ / 2) := by
    dsimp [s]; rw [hlogD, hlogz]; field_simp [hlogN.ne', hθ_pos.ne']
  have hs_ge1 : 1 ≤ s := by rw [hs_eq, one_le_div (by positivity)]; linarith
  have hs_le3 : s ≤ 3 := by rw [hs_eq, div_le_iff₀ (by positivity)]; linarith
  have hDz : z ≤ D_sieve := by
    rw [← Real.log_le_log_iff (by linarith) hD_pos, hlogz, hlogD]
    exact mul_le_mul_of_nonneg_right (by linarith) hlogN.le
  set Q : Finset ℕ := (ChenCore.siftPrimes N 1 z).filter (fun p => (p : ℝ) < u₀)
  set P' : Finset ℕ := (ChenCore.siftPrimes N 1 z).filter (fun p => u₀ ≤ (p : ℝ))
  have hdisj : Disjoint Q P' := Finset.disjoint_left.mpr fun p h1 h2 => by
    linarith [(mem_filter.mp h1).2, (mem_filter.mp h2).2]
  have hQP : Q ∪ P' = ChenCore.siftPrimes N 1 z := by
    ext p; simp only [Q, P', mem_union, mem_filter]
    exact ⟨by rintro (⟨h1, _⟩ | ⟨h2, _⟩) <;> assumption,
      fun h0 => (lt_or_ge (p : ℝ) u₀).elim (fun h1 => Or.inl ⟨h0, h1⟩) (fun h2 => Or.inr ⟨h0, h2⟩)⟩
  have hQ_sub : Q ⊆ SieveDirect.smallPrimeSet u₀ := fun p hp => by
    rcases mem_filter.mp hp with ⟨hs, hpu⟩
    rcases mem_filter.mp hs with ⟨_, hpP, hp2, _⟩
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_ceil.mpr hpu), hpP, hp2⟩
  have hprime : ∀ p ∈ Q ∪ P', p.Prime := fun p hp => (mem_filter.mp (hQP ▸ hp)).2.1
  have hQ_V : 0 ≤ eulerProd ChenCore.chenG Q := prod_nonneg fun p hp => by
    have hp2 : 2 < p := (mem_filter.mp (mem_filter.mp hp).1).2.2.1
    have hp2R : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
    simp only [ChenCore.chenG, hp2, ↓reduceIte]
    have : 1 / ((p : ℝ) - 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  have hP'_lt : ∀ p ∈ P', (p : ℝ) < z := fun p hp =>
    Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp (mem_filter.mp hp).1).1)
  have hg : ∀ p ∈ P', 0 ≤ ChenCore.chenG p ∧ ChenCore.chenG p ≤ 1 := fun p hp => by
    have hp2 : 2 < p := (mem_filter.mp (mem_filter.mp hp).1).2.2.1
    have hp2R : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
    simp only [ChenCore.chenG, hp2, ↓reduceIte]
    exact ⟨one_div_nonneg.mpr (by linarith), by rw [div_le_one (by linarith)]; linarith⟩
  have hsplit_all :
      (∑ m ∈ twinRoughSqfreeGe3Cand N h, max (ChenCore.weightW (ChenCore.occVec N m)) 0) =
      (∑ m ∈ (twinRoughSqfreeGe3Cand N h).filter (fun m => ChenCore.occVec N m ∉ ChenCore.allSwitchOccs),
          max (ChenCore.weightW (ChenCore.occVec N m)) 0) +
      (∑ m ∈ (twinRoughSqfreeGe3Cand N h).filter
          (fun m => ChenCore.occVec N m ∈ ChenCore.allSwitchOccs ∧ ((m - 2 * h : ℕ) : ℝ) < z),
          max (ChenCore.weightW (ChenCore.occVec N m)) 0) +
      (∑ m ∈ (twinRoughSqfreeGe3Cand N h).filter
          (fun m => ChenCore.occVec N m ∈ ChenCore.allSwitchOccs ∧ z ≤ ((m - 2 * h : ℕ) : ℝ)),
          max (ChenCore.weightW (ChenCore.occVec N m)) 0) := by
    have h1 := (Finset.sum_filter_add_sum_filter_not (twinRoughSqfreeGe3Cand N h)
      (fun m => ChenCore.occVec N m ∈ ChenCore.allSwitchOccs)
      (fun m => max (ChenCore.weightW (ChenCore.occVec N m)) 0)).symm
    have h2 := (Finset.sum_filter_add_sum_filter_not
      ((twinRoughSqfreeGe3Cand N h).filter (fun m => ChenCore.occVec N m ∈ ChenCore.allSwitchOccs))
      (fun m => ((m - 2 * h : ℕ) : ℝ) < z)
      (fun m => max (ChenCore.weightW (ChenCore.occVec N m)) 0)).symm
    simp only [Finset.filter_filter, not_lt] at h2; linarith
  have hpart_out := hNout N h hN_out h2h
  have hpart_sp := hNsp N h hN_sp h2h
  have hpart_main_le := sieveCount_twinSwitchFiberWeight_ge (z := z) h2h
  set X : ℝ := SwitchBoxes.totalSwitchMass N
  have hX_nn : 0 ≤ X := totalSwitchMass_nonneg_tw N
  have hub := SieveDirect.upper_explicit_with_X (I := Finset.range (2 * N + 1)) hdisj
    (twinSwitchFiberWeight N h) ChenCore.chenG hX_nn hz1 hDz hε0 hε74
    (fun n _ => twinSwitchFiberWeight_nonneg N h n) hprime hQ_V hP'_lt hg (hMert N 1 z)
  dsimp only at hub; rw [hQP] at hub
  change sieveCount (Finset.range (2 * N + 1)) (twinSwitchFiberWeight N h) (ChenCore.siftPrimes N 1 z) ≤
      (buchstabF cBuchstab s + ε * C1_bjs constDecaySeq ε * Real.exp 2 * h_bjs s) * X *
        eulerProd ChenCore.chenG (ChenCore.siftPrimes N 1 z) +
      SieveDirect.riRemX (Finset.range (2 * N + 1)) (twinSwitchFiberWeight N h) (gProd ChenCore.chenG)
        X Q P' (DPlus D_sieve) at hub
  have hrem_le : SieveDirect.riRemX (Finset.range (2 * N + 1)) (twinSwitchFiberWeight N h)
        (gProd ChenCore.chenG) X Q P' (DPlus D_sieve) ≤
      switchRemError N 1 + (η / 4) * ChenCore.mainScale N 1 := by
    have h1 := riRem_twinSwitch_le hdisj hQP hQ_sub h2h hS rfl hCap.le (hNap N hN_ap)
      fun S hS0 T hT0 => (riRemPlus_modulus_bounds hdisj hprime (lt_of_lt_of_le hz1 hDz) hS0 hT0).2.2
    have h2 := hNct N hN_ct; linarith
  set V_base : ℝ := 2 * ChenCore.singularFactor N 1 * Real.exp (-Real.eulerMascheroniConstant) / Real.log z
  have hV_le : eulerProd ChenCore.chenG (ChenCore.siftPrimes N 1 z) ≤ (1 + α) * V_base := by
    have h0 := (abs_le.mp (hNV N 1 z hN_V hS.even le_rfl (by omega) hz_lo hz_hi)).2; linarith
  have hF_gamma : buchstabF cBuchstab s * Real.exp (-Real.eulerMascheroniConstant) ≤ 1 + α := by
    rw [BjsBridge.buchstabF_cBuchstab_mul_exp_neg_gamma (by linarith : s ≠ 0),
      BjsBridge.u_F_on_zero_three (by linarith) hs_le3, mul_one, hs_eq]
    have hsimp : 2 / ((ChenCore.θ - Δ_Q) / (ChenCore.θ / 2)) = ChenCore.θ / (ChenCore.θ - Δ_Q) := by
      field_simp [hθ_pos.ne', (show ChenCore.θ - Δ_Q ≠ 0 by linarith)]
    rw [hsimp, div_le_iff₀ (by linarith)]
    have hα_Δ : (1 + α) * Δ_Q ≤ α * ChenCore.θ := by
      dsimp [Δ_lim] at hΔQ_lt; nlinarith only [hΔQ_lt, hα_pos, hα_half, hΔQ_nn, hθ_pos]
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
        Real.exp (-Real.eulerMascheroniConstant) ≤ ε * C1_bjs constDecaySeq ε * Real.exp 2 * h_bjs s := by
      have hnn : 0 ≤ ε * C1_bjs constDecaySeq ε * Real.exp 2 * h_bjs s := by
        have := h_bjs_nonneg s; positivity
      exact mul_le_of_le_one_right hnn hexp1
    linarith
  have hcoef_nn : 0 ≤ buchstabF cBuchstab s + ε * C1_bjs constDecaySeq ε * Real.exp 2 * h_bjs s := by
    have hF_nn : 0 ≤ buchstabF cBuchstab s := by
      have h0 := BjsBridge.buchstabF_cBuchstab_mul_exp_neg_gamma (s := s) (by linarith only [hs_ge1])
      rw [BjsBridge.u_F_on_zero_three (by linarith only [hs_ge1]) hs_le3, mul_one] at h0
      exact nonneg_of_mul_nonneg_left
        (h0.symm ▸ div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (by linarith only [hs_ge1])) (Real.exp_pos _)
    have herr_nn : 0 ≤ ε * C1_bjs constDecaySeq ε * Real.exp 2 * h_bjs s := by
      have := h_bjs_nonneg s; positivity
    linarith
  have hmain_step1 : (buchstabF cBuchstab s + ε * C1_bjs constDecaySeq ε * Real.exp 2 * h_bjs s) * X *
        eulerProd ChenCore.chenG (ChenCore.siftPrimes N 1 z) ≤
      (1 + α) * (1 + 2 * α) * ((4 / ChenCore.θ) * SwitchBoxes.totalSwitchMass N) *
        (ChenCore.singularFactor N 1 / Real.log (N : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left hV_le (mul_nonneg hcoef_nn hX_nn)
    have hrew : (buchstabF cBuchstab s + ε * C1_bjs constDecaySeq ε * Real.exp 2 * h_bjs s) * X *
          ((1 + α) * V_base) =
        (1 + α) *
          (buchstabF cBuchstab s * Real.exp (-Real.eulerMascheroniConstant) +
            (ε * C1_bjs constDecaySeq ε * Real.exp 2 * h_bjs s) * Real.exp (-Real.eulerMascheroniConstant)) *
          ((4 / ChenCore.θ) * SwitchBoxes.totalSwitchMass N) *
          (ChenCore.singularFactor N 1 / Real.log (N : ℝ)) := by
      dsimp [X, V_base]; rw [hlogz]; field_simp [hθ_pos.ne', hlogN.ne']; ring
    rw [hrew] at h1
    have hfac_nn : 0 ≤ ((4 / ChenCore.θ) * SwitchBoxes.totalSwitchMass N) *
        (ChenCore.singularFactor N 1 / Real.log (N : ℝ)) :=
      mul_nonneg (mul_nonneg (by positivity) (totalSwitchMass_nonneg_tw N))
        (div_nonneg (ChenCore.singularFactor_pos N 1).le hlogN.le)
    have h2 : (1 + α) *
          (buchstabF cBuchstab s * Real.exp (-Real.eulerMascheroniConstant) +
            (ε * C1_bjs constDecaySeq ε * Real.exp 2 * h_bjs s) * Real.exp (-Real.eulerMascheroniConstant)) ≤
        (1 + α) * (1 + 2 * α) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h3 := mul_le_mul_of_nonneg_right h2 hfac_nn
    linarith [mul_assoc ((1 + α) * (1 + 2 * α)) ((4 / ChenCore.θ) * SwitchBoxes.totalSwitchMass N)
        (ChenCore.singularFactor N 1 / Real.log (N : ℝ)),
      mul_assoc ((1 + α) * (buchstabF cBuchstab s * Real.exp (-Real.eulerMascheroniConstant) +
        ε * C1_bjs constDecaySeq ε * Real.exp 2 * h_bjs s * Real.exp (-Real.eulerMascheroniConstant)))
        ((4 / ChenCore.θ) * SwitchBoxes.totalSwitchMass N)
        (ChenCore.singularFactor N 1 / Real.log (N : ℝ))]
  have hmass_asymp : (4 / ChenCore.θ) * SwitchBoxes.totalSwitchMass N ≤
      (I_sw + η / 8) * (N : ℝ) / Real.log (N : ℝ) := by rw [hIsw_eq]; exact hNm N hN_m
  have hmain_step2 : (1 + α) * (1 + 2 * α) * ((4 / ChenCore.θ) * SwitchBoxes.totalSwitchMass N) *
        (ChenCore.singularFactor N 1 / Real.log (N : ℝ)) ≤
      (1 + α) * (1 + 2 * α) * (I_sw + η / 8) * ChenCore.mainScale N 1 := by
    have h1 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hmass_asymp (by positivity : 0 ≤ (1 + α) * (1 + 2 * α)))
      (div_nonneg (ChenCore.singularFactor_pos N 1).le hlogN.le)
    refine h1.trans_eq ?_
    unfold ChenCore.mainScale; simp only [Nat.totient_one, Nat.cast_one, one_mul]
    field_simp [hlogN.ne']
  have hconst_le : (1 + α) * (1 + 2 * α) * (I_sw + η / 8) ≤ I_sw + η / 4 := by
    have h1 : (1 + α) * (1 + 2 * α) ≤ 1 + 4 * α := by nlinarith only [hα_pos, hα_half]
    have h2 : 0 ≤ I_sw + η / 8 := by linarith
    have h3 : I_sw + η / 8 ≤ B_sw := by dsimp [B_sw]; linarith
    have h4 := mul_le_mul_of_nonneg_right h1 h2
    have h5 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 4 * α)
    linarith
  have hmain_le : (buchstabF cBuchstab s + ε * C1_bjs constDecaySeq ε * Real.exp 2 * h_bjs s) * X *
        eulerProd ChenCore.chenG (ChenCore.siftPrimes N 1 z) ≤
      (I_sw + η / 4) * ChenCore.mainScale N 1 :=
    hmain_step1.trans (hmain_step2.trans
      (mul_le_mul_of_nonneg_right hconst_le (SieveDirect.mainScale_pos (by omega) le_rfl).le))
  rw [← hIsw_eq]
  linarith

end ChenTwin2h
