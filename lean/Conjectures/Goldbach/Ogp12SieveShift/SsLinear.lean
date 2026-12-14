import Conjectures.Goldbach.Ogp12SieveShift.SsRough
import Conjectures.Goldbach.Ogp12SieveShift.SsSLinear

namespace Conjectures.Goldbach.Ogp12SieveShift_aux

open Finset Filter Topology Ogp12ErdosTotal_aux
noncomputable section

open GaussianChen

lemma ssR_le {c : ℤ} (he : Even c) (X : ℕ) (D : ℝ) :
    ssR (ssA c X) (fun _ => 1) (ssN c) (ssG c) (ssPr (ssZ X)) (ssBase X) D ≤ ssTail c X D := by
  unfold ssR ssTail
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset
    (fun d : ℕ => Squarefree d ∧ d.primeFactors ⊆ ssPr (ssZ X)) (Icc 1 ⌊D⌋₊)) (fun d _ _ =>
    mul_nonneg (ssTau_nn d) (abs_nonneg _)))
  refine sum_le_sum fun d hd => ?_
  obtain ⟨hm,hs,_⟩ := mem_filter.mp hd
  rw [ssG_prod he hs, sum_const, nsmul_eq_mul, mul_one]
  exact le_mul_of_one_le_left (abs_nonneg _) (one_le_tau (mem_Icc.mp hm).1)

def ssErrQ (c : ℤ) (X q : ℕ) (D : ℝ) :=
  ∑ m ∈ Icc 1 ⌊D⌋₊ with q ∣ m, ssE c X m

lemma ssErrQ_sum (c : ℤ) (X : ℕ) (D : ℝ) (S : Finset ℕ) :
    (∑ q ∈ S, ssErrQ c X q D) ≤ ssTail c X D := by
  unfold ssErrQ ssTail
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun m hm => ?_
  have hsub : (S.filter fun q => q ∣ m) ⊆ m.divisors := fun q hq =>
    Nat.mem_divisors.mpr ⟨(mem_filter.mp hq).2, (show 0 < m from (mem_Icc.mp hm).1).ne'⟩
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hsub)) (abs_nonneg _)

lemma ssErrQ_nn (c : ℤ) (X q : ℕ) (D : ℝ) : 0 ≤ ssErrQ c X q D :=
  sum_nonneg fun _ _ => abs_nonneg _

set_option maxHeartbeats 600000 in
lemma ssR_q {c : ℤ} (he : Even c) (X : ℕ) (D : ℝ) {q : ℕ} (hq : q.Prime)
    (hz : ssZ X ≤ (q:ℝ)) :
    ssR (ssFiber c (ssA c X) q) (fun _ => 1) (ssN c) (ssG c) (ssPr (ssZ X))
      (ssBase X * ssG c q) (D / q) ≤ ssErrQ c X q D := by
  let S := (Icc 1 ⌊D/q⌋₊).filter (fun d : ℕ => Squarefree d ∧ d.primeFactors ⊆ ssPr (ssZ X))
  have hq0 : (0:ℝ) < q := Nat.cast_pos.mpr hq.pos
  have hsub : S.image (fun d => q*d) ⊆ (Icc 1 ⌊D⌋₊).filter (fun m => q ∣ m) := by
    intro m hm
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hm
    obtain ⟨hd1,hd2⟩ := mem_Icc.mp (mem_filter.mp hd).1
    have hle : (d:ℝ) ≤ D/q := (Nat.le_floor_iff' (by omega : d ≠ 0)).mp hd2
    rw [le_div_iff₀ hq0, mul_comm] at hle
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hq.pos hd1,
      Nat.le_floor (by push_cast; exact hle)⟩,dvd_mul_right _ _⟩
  unfold ssErrQ
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _))
  rw [sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hq.pos h)]
  refine sum_le_sum fun d hd => le_of_eq ?_
  obtain ⟨hm,hs,hss⟩ := mem_filter.mp hd
  have hcop : q.Coprime d := hq.coprime_iff_not_dvd.mpr fun h =>
    hz.not_gt (mem_ssPr.mp (hss (Nat.mem_primeFactors.mpr ⟨hq,h,hs.ne_zero⟩))).2
  have heq : ((ssFiber c (ssA c X) q).filter (fun p => d ∣ ssN c p)) =
      ((ssA c X).filter (fun p => q*d ∣ ssN c p)) := by
    ext p
    simp only [ssFiber,mem_filter]
    exact ⟨fun ⟨⟨h1,h2⟩,h3⟩ => ⟨h1,hcop.mul_dvd_of_dvd_of_dvd h2 h3⟩,fun ⟨h1,h2⟩ =>
      ⟨⟨h1,(dvd_mul_right _ _).trans h2⟩,(dvd_mul_left _ _).trans h2⟩⟩
  have hs' := (Nat.squarefree_mul hcop).mpr ⟨hq.squarefree,hs⟩
  have hprod : (∏ p ∈ (q*d).primeFactors, ssG c p) = ssG c q * ∏ p ∈ d.primeFactors, ssG c p := by
    rw [Nat.primeFactors_mul hq.ne_zero hs.ne_zero,hq.primeFactors, singleton_union, prod_insert]
    intro h
    exact (hq.coprime_iff_not_dvd.mp hcop) (Nat.dvd_of_mem_primeFactors h)
  rw [heq, sum_const, nsmul_eq_mul, mul_one, ssE, ← ssG_prod he hs', hprod, mul_assoc]

def ssAErr (D C : ℝ) := C * (Real.log D)^(-(1/10:ℝ))

lemma ssLinear {c : ℤ} (hc : c ≠ 0) (he : Even c) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (X : ℕ) (D : ℝ), 2 ≤ ssZ X → 0 < ssBase X →
      ssZ X ≤ D →
      ssScale c X * (sievef (Real.log D / Real.log (ssZ X)) -
        ssAErr D C * sieveHMinus (Real.log D / Real.log (ssZ X))) -
        ssTail c X D ≤ (ssRough c X).card ∧
      ∀ q : ℕ, q.Prime → ssZ X ≤ (q:ℝ) → ssZ X ≤ D/q →
      ((ssFiber c (ssRough c X) q).card:ℝ) ≤
        ssScale c X * ssG c q * (sieveF (Real.log (D/q) / Real.log (ssZ X)) +
          ssAErr (D/q) C * sieveHPlus (Real.log (D/q) / Real.log (ssZ X))) +
        ssErrQ c X q D := by
  obtain ⟨C,hC,h⟩ := ss_linear_sieve (ssMert c) (ssMert_ge c)
  refine ⟨C,hC,?_⟩
  intro X D hz hb hd
  have hp (p) (hp : p ∈ ssPr (ssZ X)) : Nat.Prime p ∧ (p:ℝ) ≤ ssZ X :=
    ⟨(mem_ssPr.mp hp).1,(mem_ssPr.mp hp).2.le⟩
  have hg (p) (hh : p ∈ ssPr (ssZ X)) := ssG_mem c (hp p hh).1
  have hm := ssMert_bound hc (P := ssPr (ssZ X)) (fun p hh => (hp p hh).1)
  constructor
  · have h1 := (h (ssA c X) (fun _ => 1) (ssN c) (ssG c) (ssPr (ssZ X))
        (ssBase X) D (ssZ X) (by intros; norm_num) hb.le hz hd hp hg hm).2
    rw [sum_const, nsmul_eq_mul, mul_one] at h1
    exact (sub_le_sub le_rfl (ssR_le he X D)).trans h1
  intro q hq hqz hqd
  have h2 := (h (ssFiber c (ssA c X) q) (fun _ => 1) (ssN c) (ssG c) (ssPr (ssZ X))
      (ssBase X * ssG c q) (D/q) (ssZ X) (by intros; norm_num)
      (mul_nonneg hb.le (ssG_mem c hq).1) hz hqd hp hg hm).1
  have hh : ((ssFiber c (ssA c X) q).filter (fun p => ∀ r ∈ ssPr (ssZ X), ¬r ∣ ssN c p)) =
      ssFiber c (ssRough c X) q := by
    ext p
    simp only [ssFiber, ssRough, mem_filter]
    tauto
  rw [hh, sum_const, nsmul_eq_mul, mul_one, mul_right_comm (ssBase X) (ssG c q)] at h2
  exact h2.trans (add_le_add le_rfl (ssR_q he X D hq hqz))

end
end Conjectures.Goldbach.Ogp12SieveShift_aux
