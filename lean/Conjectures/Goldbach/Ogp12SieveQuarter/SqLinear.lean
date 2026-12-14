import Conjectures.Goldbach.Ogp12SieveQuarter.SqRough
import Conjectures.Goldbach.Ogp12SieveShift.SsSLinear

namespace Conjectures.Goldbach.Ogp12SieveQuarter_aux
open Conjectures.Goldbach.Ogp12SieveShift_aux

open Finset Filter Topology Ogp12ErdosTotal_aux
noncomputable section

open GaussianChen

lemma sqR_le (X : ℕ) (D : ℝ) :
    ssR (sqA X) (fun _ => 1) sqN (ssG 1) (ssPr (ssZ X)) (sqBase X) D ≤ sqTail X D := by
  unfold ssR sqTail
  have he : ((Icc 1 ⌊D⌋₊).filter
      (fun d : ℕ => Squarefree d ∧ d.primeFactors ⊆ ssPr (ssZ X))) ⊆
      (Icc 1 ⌊D⌋₊).filter Squarefree :=
    fun d hd => mem_filter.mpr ⟨(mem_filter.mp hd).1,(mem_filter.mp hd).2.1⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg he (fun d _ _ =>
    mul_nonneg (ssTau_nn d) (abs_nonneg _)))
  refine sum_le_sum fun d hd => ?_
  obtain ⟨hm,hs,_⟩ := mem_filter.mp hd
  rw [sum_const, nsmul_eq_mul, mul_one]
  exact le_mul_of_one_le_left (abs_nonneg _) (one_le_tau (mem_Icc.mp hm).1)

def sqErrQ (X q : ℕ) (D : ℝ) :=
  ∑ m ∈ (Icc 1 ⌊D⌋₊).filter Squarefree with q ∣ m, sqE X m

lemma sqErrQ_sum (X : ℕ) (D : ℝ) (S : Finset ℕ) :
    (∑ q ∈ S, sqErrQ X q D) ≤ sqTail X D := by
  unfold sqErrQ sqTail
  have hB (m : ℕ) (hm : m ∈ (Icc 1 ⌊D⌋₊).filter Squarefree) : 0 < m := (mem_Icc.mp (mem_filter.mp hm).1).1
  generalize (Icc 1 ⌊D⌋₊).filter Squarefree = B at hB ⊢
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun m hm => ?_
  have hsub : (S.filter fun q => q ∣ m) ⊆ m.divisors := fun q hq =>
    Nat.mem_divisors.mpr ⟨(mem_filter.mp hq).2, (hB m hm).ne'⟩
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hsub)) (abs_nonneg _)

lemma sqErrQ_nn (X q : ℕ) (D : ℝ) : 0 ≤ sqErrQ X q D :=
  sum_nonneg fun _ _ => abs_nonneg _

set_option maxHeartbeats 600000 in
lemma sqR_q (X : ℕ) (D : ℝ) {q : ℕ} (hq : q.Prime)
    (hz : ssZ X ≤ (q:ℝ)) :
    ssR (sqFiber (sqA X) q) (fun _ => 1) sqN (ssG 1) (ssPr (ssZ X))
      (sqBase X * ssG 1 q) (D / q) ≤ sqErrQ X q D := by
  let S := (Icc 1 ⌊D/q⌋₊).filter (fun d : ℕ => Squarefree d ∧ d.primeFactors ⊆ ssPr (ssZ X))
  have hq0 : (0:ℝ) < q := Nat.cast_pos.mpr hq.pos
  have hsub : S.image (fun d => q*d) ⊆ ((Icc 1 ⌊D⌋₊).filter Squarefree).filter (fun m => q ∣ m) := by
    intro m hm
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hm
    obtain ⟨hd1,hd2⟩ := mem_Icc.mp (mem_filter.mp hd).1
    have hle : (d:ℝ) ≤ D/q := (Nat.le_floor_iff' (by omega : d ≠ 0)).mp hd2
    rw [le_div_iff₀ hq0, mul_comm] at hle
    obtain ⟨hs,hss⟩ := (mem_filter.mp hd).2
    have hcop : q.Coprime d := hq.coprime_iff_not_dvd.mpr fun h =>
      hz.not_gt (mem_ssPr.mp (hss (Nat.mem_primeFactors.mpr ⟨hq,h,hs.ne_zero⟩))).2
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hq.pos hd1,
      Nat.le_floor (by push_cast; exact hle)⟩,(Nat.squarefree_mul hcop).mpr ⟨hq.squarefree,hs⟩⟩,dvd_mul_right _ _⟩
  unfold sqErrQ
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _))
  rw [sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hq.pos h)]
  refine sum_le_sum fun d hd => le_of_eq ?_
  obtain ⟨hm,hs,hss⟩ := mem_filter.mp hd
  have hcop : q.Coprime d := hq.coprime_iff_not_dvd.mpr fun h =>
    hz.not_gt (mem_ssPr.mp (hss (Nat.mem_primeFactors.mpr ⟨hq,h,hs.ne_zero⟩))).2
  have heq : ((sqFiber (sqA X) q).filter (fun p => d ∣ sqN p)) =
      ((sqA X).filter (fun p => q*d ∣ sqN p)) := by
    ext p
    simp only [sqFiber,mem_filter]
    exact ⟨fun ⟨⟨h1,h2⟩,h3⟩ => ⟨h1,hcop.mul_dvd_of_dvd_of_dvd h2 h3⟩,fun ⟨h1,h2⟩ =>
      ⟨⟨h1,(dvd_mul_right _ _).trans h2⟩,(dvd_mul_left _ _).trans h2⟩⟩
  have hprod : (∏ p ∈ (q*d).primeFactors, ssG 1 p) = ssG 1 q * ∏ p ∈ d.primeFactors, ssG 1 p := by
    rw [Nat.primeFactors_mul hq.ne_zero hs.ne_zero,hq.primeFactors, singleton_union, prod_insert]
    intro h
    exact (hq.coprime_iff_not_dvd.mp hcop) (Nat.dvd_of_mem_primeFactors h)
  rw [heq, sum_const, nsmul_eq_mul, mul_one, sqE, hprod, mul_assoc, sqBase]

def sqAErr (D C : ℝ) := C * (Real.log D)^(-(1/10:ℝ))

lemma sqLinear :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (X : ℕ) (D : ℝ), 2 ≤ ssZ X → 0 < sqBase X →
      ssZ X ≤ D →
      sqScale X * (sievef (Real.log D / Real.log (ssZ X)) -
        sqAErr D C * sieveHMinus (Real.log D / Real.log (ssZ X))) -
        sqTail X D ≤ (sqRough X).card ∧
      ∀ q : ℕ, q.Prime → ssZ X ≤ (q:ℝ) → ssZ X ≤ D/q →
      ((sqFiber (sqRough X) q).card:ℝ) ≤
        sqScale X * ssG 1 q * (sieveF (Real.log (D/q) / Real.log (ssZ X)) +
          sqAErr (D/q) C * sieveHPlus (Real.log (D/q) / Real.log (ssZ X))) +
        sqErrQ X q D := by
  obtain ⟨C,hC,h⟩ := ss_linear_sieve (ssMert 1) (ssMert_ge 1)
  refine ⟨C,hC,?_⟩
  intro X D hz hb hd
  rw [sqScale_eq]
  have hp (p) (hp : p ∈ ssPr (ssZ X)) : Nat.Prime p ∧ (p:ℝ) ≤ ssZ X :=
    ⟨(mem_ssPr.mp hp).1,(mem_ssPr.mp hp).2.le⟩
  have hg (p) (hh : p ∈ ssPr (ssZ X)) := ssG_mem 1 (hp p hh).1
  have hm := ssMert_bound (by decide : (1:ℤ) ≠ 0) (P := ssPr (ssZ X)) (fun p hh => (hp p hh).1)
  constructor
  · have h1 := (h (sqA X) (fun _ => 1) sqN (ssG 1) (ssPr (ssZ X))
        (sqBase X) D (ssZ X) (by intros; norm_num) hb.le hz hd hp hg hm).2
    rw [sum_const, nsmul_eq_mul, mul_one] at h1
    exact (sub_le_sub le_rfl (sqR_le X D)).trans h1
  intro q hq hqz hqd
  have h2 := (h (sqFiber (sqA X) q) (fun _ => 1) sqN (ssG 1) (ssPr (ssZ X))
      (sqBase X * ssG 1 q) (D/q) (ssZ X) (by intros; norm_num)
      (mul_nonneg hb.le (ssG_mem 1 hq).1) hz hqd hp hg hm).1
  have hh : ((sqFiber (sqA X) q).filter (fun p => ∀ r ∈ ssPr (ssZ X), ¬r ∣ sqN p)) =
      sqFiber (sqRough X) q := by
    ext p
    simp only [sqFiber, sqRough, mem_filter]
    tauto
  rw [hh, sum_const, nsmul_eq_mul, mul_one, mul_right_comm (sqBase X) (ssG 1 q)] at h2
  exact h2.trans (add_le_add le_rfl (sqR_q X D hq hqz))

end
end Conjectures.Goldbach.Ogp12SieveQuarter_aux
