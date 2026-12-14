import Conjectures.Goldbach.Anon03Single.AsIDefs

/-!
Count smooth integers by Möbius inversion on the rough part, using the
factorization in Goldbach-Proofs contributors, Apache-2.0,
ChowlaTypicalLiouvilleCancellation.lean, ChowlaCore.
-/

open Finset ArithmeticFunction ChowlaCore
open scoped ArithmeticFunction.Moebius Classical
noncomputable section
namespace ASingle.TI

lemma roughD_one {z h : ℕ} (hh : 1 ≤ h) (hhz : h ≤ z) (W : ℕ) :
    roughD z W h = roughD z W 1 := by
  have hs : isSmooth z h := ⟨hh, fun p hp =>
    (Nat.le_of_dvd hh (Nat.dvd_of_mem_primeFactors hp)).trans hhz⟩
  have heq : rough z W h = rough z W 1 := by
    ext d
    simp only [rough, mem_filter, Nat.coprime_one_right_iff, true_and]
    exact ⟨fun hd => ⟨hd.1,hd.2.2⟩, fun hd =>
      ⟨hd.1,(coprime_of_isSmooth_isRough hs hd.2).symm,hd.2⟩⟩
  rw [roughD,heq,← roughD]

private lemma rough_divisor_set {U n : ℕ} (hn : n ∈ Icc 1 U) (z : ℕ) :
    (rough z U 1).filter (fun d => d ∣ n) = (roughPart z n).divisors := by
  obtain ⟨hn1,hnu⟩ := mem_Icc.mp hn
  have hprod := smoothPart_mul_roughPart z n hn1
  have hr := roughPart_isRough z n
  have hr0 := Nat.one_le_iff_ne_zero.mp hr.1
  ext d
  simp only [rough,mem_filter,Nat.coprime_one_right_iff,true_and,mem_Icc,Nat.mem_divisors]
  constructor
  · rintro ⟨⟨_,hd⟩,hdn⟩
    rw [← hprod] at hdn
    exact ⟨(coprime_of_isSmooth_isRough (smoothPart_isSmooth z n) hd).symm.dvd_of_dvd_mul_left
      hdn,hr0⟩
  · rintro ⟨hdr,_⟩
    have hdn := hdr.trans ((Nat.dvd_mul_left _ _).trans (dvd_of_eq hprod))
    have hd1 := Nat.pos_of_dvd_of_pos hdr hr.1
    exact ⟨⟨⟨hd1,(Nat.le_of_dvd hn1 hdn).trans hnu⟩,hd1,
      fun p hp => hr.2 p (Nat.primeFactors_mono hdr hr0 hp)⟩,hdn⟩

private lemma rough_floor_count (z U : ℕ) :
    (∑ d ∈ rough z U 1, (moebius d : ℝ) * ((U/d:ℕ):ℝ)) =
      (((Icc 1 U).filter (fun n => roughPart z n = 1)).card:ℝ) := by
  have hcard (d : ℕ) : ((Icc 1 U).filter (fun n => d ∣ n)).card = U/d := by
    rw [← Nat.card_multiples']
    congr 1
    ext n
    simp only [mem_filter,mem_Icc,mem_range]
    omega
  have hdiv (r : ℕ) : (∑ d ∈ r.divisors, (moebius d:ℝ)) = if r = 1 then 1 else 0 := by
    have hm := congrArg (fun f : ArithmeticFunction ℝ => f r)
      (coe_moebius_mul_coe_zeta (R := ℝ))
    simpa only [coe_mul_zeta_apply,intCoe_apply,ArithmeticFunction.one_apply] using hm
  calc
    _ = ∑ d ∈ rough z U 1, ∑ n ∈ Icc 1 U, if d ∣ n then (moebius d:ℝ) else 0 := by
      refine sum_congr rfl fun d _ => ?_
      rw [← sum_filter,sum_const,hcard,nsmul_eq_mul,mul_comm]
    _ = ∑ n ∈ Icc 1 U, if roughPart z n = 1 then (1:ℝ) else 0 := by
      rw [sum_comm]
      refine sum_congr rfl fun n hn => ?_
      rw [← sum_filter,rough_divisor_set hn,hdiv]
    _ = _ := sum_boole _ _

lemma rough_full_bound (z U S : ℕ) :
    |∑ d ∈ rough z U 1, (moebius d:ℝ) * ((U/d:ℕ):ℝ)| ≤
      (S:ℝ) + (((Icc 1 U).filter (fun n => S ≤ smoothPart z n)).card:ℝ) := by
  have hsub : (Icc 1 U).filter (fun n => roughPart z n = 1) ⊆
      Icc 1 S ∪ (Icc 1 U).filter (fun n => S ≤ smoothPart z n) := by
    intro n hn
    obtain ⟨hi,hr⟩ := mem_filter.mp hn
    have hs := smoothPart_mul_roughPart z n (mem_Icc.mp hi).1
    rw [hr,mul_one] at hs
    rcases le_total n S with hns | hsn
    · exact mem_union_left _ (mem_Icc.mpr ⟨(mem_Icc.mp hi).1,hns⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hi,hsn.trans_eq hs.symm⟩)
  rw [rough_floor_count,abs_of_nonneg (Nat.cast_nonneg _)]
  have h := (card_le_card hsub).trans (card_union_le _ _)
  rw [Nat.card_Icc,Nat.add_sub_cancel] at h
  exact_mod_cast h

end ASingle.TI
end
