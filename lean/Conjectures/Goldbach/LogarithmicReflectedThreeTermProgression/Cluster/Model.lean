import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.Cluster.Poly
import Conjectures.Goldbach.PrimeMidpointRamseyTriangles.Ramanujan

/- Derived from FixedDiameterClusterPowerExceptions.Model in the same project. -/

/-!
On a unit class modulo the primorial, split each squarefree Ramanujan
denominator into its wheel part and a part coprime to the wheel. The
wheel divisors give a positive normalization and a probability weight.
-/

namespace FixedCluster

open Finset

noncomputable section

private theorem wheel_ratio_pos (D : ℕ) :
    0 < (primorial D : ℝ) / (primorial D).totient := by
  exact div_pos (by exact_mod_cast primorial_pos D)
    (by exact_mod_cast Nat.totient_pos.mpr (primorial_pos D))

/-- Summing the reciprocal totients over squarefree divisors exactly
accounts for the factors removed by the wheel. -/
theorem sum_inv_totient_sqfree {W : ℕ} (hW : Squarefree W) :
    ∑ s ∈ W.divisors, 1 / (s.totient : ℝ) = (W : ℝ) / W.totient := by
  have hpos : 0 < (W.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hW.ne_zero)
  rw [eq_div_iff hpos.ne', Finset.sum_mul]
  calc
    _ = ∑ s ∈ W.divisors, ((W / s).totient : ℝ) := by
      refine sum_congr rfl fun s hs => ?_
      have hd := (Nat.mem_divisors.mp hs).1
      have hcop : s.Coprime (W / s) := Nat.coprime_of_squarefree_mul (by
        rwa [Nat.mul_div_cancel' hd])
      have he : W.totient = s.totient * (W / s).totient :=
        (congrArg Nat.totient (Nat.mul_div_cancel' hd).symm).trans (Nat.totient_mul hcop)
      have hspos : 0 < (s.totient : ℝ) := by
        exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_mem_divisors hs)
      rw [he,Nat.cast_mul,← mul_assoc,one_div,inv_mul_cancel₀ hspos.ne',one_mul]
    _ = _ := by rw [← Nat.cast_sum,Nat.sum_div_divisors W Nat.totient,Nat.sum_totient]

def beta (D Y d : ℕ) : ℝ :=
  (∑ s ∈ (primorial D).divisors.filter (fun s => s*d ≤ Y), 1 / (s.totient : ℝ)) /
    ((primorial D : ℝ) / (primorial D).totient)

theorem beta_nonneg (D Y d : ℕ) : 0 ≤ beta D Y d := by
  unfold beta
  positivity

theorem beta_le_one (D Y d : ℕ) : beta D Y d ≤ 1 := by
  unfold beta
  rw [div_le_one (wheel_ratio_pos D), ← sum_inv_totient_sqfree (squarefree_primorial D)]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)

theorem beta_one {D Y : ℕ} (hY : primorial D ≤ Y) : beta D Y 1 = 1 := by
  unfold beta
  rw [filter_true_of_mem (fun s hs => by rw [mul_one]; exact (Nat.divisor_le hs).trans hY),
    sum_inv_totient_sqfree (squarefree_primorial D), div_self (wheel_ratio_pos D).ne']

def modelPoly (D Y : ℕ) (b n : ℤ) : ℝ :=
  1 + ∑ d ∈ ds D Y, beta D Y d * mon d (fun _ => b) n

theorem model_poly (D Y : ℕ) (b : ℤ) : Poly D Y {b} 1 0 (modelPoly D Y b) := by
  refine ⟨1, fun d n => beta D Y d * mon d (fun _ => b) n, by simp, ?_, fun _ => rfl⟩
  intro d _
  refine ⟨Unit, {()}, fun _ => beta D Y d, fun _ _ => b, by simp, ?_, by simp⟩
  simpa [abs_of_nonneg (beta_nonneg D Y d)] using beta_le_one D Y d

private theorem model_mon {u : ℕ} {b n : ℤ} (he : n-b = (u : ℤ)) (Y : ℕ) :
    PrimeMid.model Y u = ∑ q ∈ PrimeMid.Q Y, mon q (fun _ => b) n := by
  have h : u ≤ 2 * u := by omega
  have hu : 2 * u - u = u := by omega
  have hm := PrimeMid.model_eq_sum_V Y h
  rw [hu] at hm
  rw [hm]
  refine sum_congr rfl fun q _ => prod_congr rfl fun p _ => ?_
  have hd : u % p = (2*u) % p ↔ (p : ℤ) ∣ (u : ℤ) := by
    exact (Nat.modEq_iff_dvd' h).trans (by rw [hu,Int.natCast_dvd_natCast])
  simp only [PrimeMid.V, rp, he, hd]
  split <;> simp

theorem mon_const_of_coprime {s u : ℕ} (hs : Squarefree s) (hu : s.Coprime u)
    (b n : ℤ) (he : n-b = (u : ℤ)) :
    mon s (fun _ => b) n = 1 / (s.totient : ℝ) := by
  have ht : (s.totient : ℝ) = ∏ p ∈ s.primeFactors, ((p : ℝ) - 1) := by
    rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hs,
      Nat.div_self (Nat.pos_of_ne_zero hs.ne_zero), one_mul, Nat.cast_prod]
    refine prod_congr rfl fun p hp => ?_
    rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le, Nat.cast_one]
  rw [mon,ht,← prod_const_one (s := s.primeFactors) (M := ℝ),← prod_div_distrib]
  refine prod_congr rfl fun p hp => ?_
  have hc := hu.symm.coprime_dvd_right (Nat.dvd_of_mem_primeFactors hp)
  have hnd := (Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mp hc.symm
  simp [rp,he,Int.natCast_dvd_natCast,hnd]

private def supported (W Y : ℕ) :=
  (Icc 1 Y).filter (fun d => Squarefree d ∧ d.Coprime W)

private theorem split_squarefree {W Y : ℕ} (hW : Squarefree W) (f : ℕ → ℝ) :
    ∑ q ∈ PrimeMid.Q Y, f q = ∑ d ∈ supported W Y,
      ∑ s ∈ W.divisors.filter (fun s => s*d ≤ Y), f (s*d) := by
  rw [← sum_sigma _ _ (fun x : Σ _ : ℕ, ℕ => f (x.2*x.1))]
  refine sum_nbij' (fun q => ⟨q / q.gcd W, q.gcd W⟩) (fun x => x.2*x.1) ?_ ?_ ?_ ?_ ?_
  · intro q hq
    obtain ⟨hq,hqf⟩ := mem_filter.mp hq
    have hd := Nat.gcd_dvd_left q W
    have hs := Nat.gcd_dvd_right q W
    have hf := Squarefree.squarefree_of_dvd (Nat.div_dvd_of_dvd hd) hqf
    have hy := (mem_Icc.mp hq).2
    exact mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero hf.ne_zero,
      (Nat.div_le_self _ _).trans hy⟩,hf,Nat.coprime_div_gcd_of_squarefree hqf⟩,
      mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hs,hW.ne_zero⟩,(Nat.mul_div_cancel' hd).le.trans hy⟩⟩
  · rintro ⟨d,s⟩ h
    obtain ⟨hd,hs⟩ := mem_sigma.mp h
    obtain ⟨hdi,hdf,hc⟩ := mem_filter.mp hd
    obtain ⟨hsi,hy⟩ := mem_filter.mp hs
    have hsd := (Nat.mem_divisors.mp hsi).1
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos (Nat.pos_of_mem_divisors hsi)
      (mem_Icc.mp hdi).1,hy⟩,Nat.squarefree_mul_iff.mpr ⟨(hc.coprime_dvd_right hsd).symm,
        Squarefree.squarefree_of_dvd hsd hW,hdf⟩⟩
  · intro q _
    exact Nat.mul_div_cancel' (Nat.gcd_dvd_left q W)
  · rintro ⟨d,s⟩ h
    obtain ⟨hd,hs⟩ := mem_sigma.mp h
    have hcop : d.Coprime W := (mem_filter.mp hd).2.2
    have hsm : s ∈ W.divisors := (mem_filter.mp hs).1
    have hsg : (s*d).gcd W = s :=
      (hcop.gcd_mul_right_cancel s).trans (Nat.gcd_eq_left (Nat.mem_divisors.mp hsm).1)
    change (⟨s*d / (s*d).gcd W, (s*d).gcd W⟩ : Σ _ : ℕ, ℕ) = ⟨d,s⟩
    rw [hsg,Nat.mul_div_cancel_left _ (Nat.pos_of_mem_divisors hsm)]
  · intro q _
    exact congrArg f (Nat.mul_div_cancel' (Nat.gcd_dvd_left q W)).symm

private theorem model_split {D Y u : ℕ} {b n : ℤ}
    (hu : u.Coprime (primorial D)) (he : n-b = (u : ℤ)) :
    PrimeMid.model Y u = ((primorial D : ℝ) / (primorial D).totient) *
      ∑ d ∈ supported (primorial D) Y, beta D Y d * mon d (fun _ => b) n := by
  rw [model_mon he,split_squarefree (squarefree_primorial D),Finset.mul_sum]
  refine sum_congr rfl fun d hd => ?_
  have hc := (mem_filter.mp hd).2.2
  rw [← mul_assoc,beta,mul_div_cancel₀ _ (wheel_ratio_pos D).ne',Finset.sum_mul]
  refine sum_congr rfl fun s hs => ?_
  have hsW := (Nat.mem_divisors.mp (mem_filter.mp hs).1).1
  have hsf := Squarefree.squarefree_of_dvd hsW (squarefree_primorial D)
  have hsd := (hc.coprime_dvd_right hsW).symm
  rw [← mon_const_of_coprime hsf (hu.coprime_dvd_right hsW).symm b n he]
  unfold mon
  rw [hsd.primeFactors_mul,prod_union hsd.disjoint_primeFactors]

/-- On any unit class, the normalized model is the polynomial with the
specified integer root. The root convention is uniform for both signs. -/
theorem model_eq_mul {D Y u : ℕ} {b n : ℤ} (hY : primorial D ≤ Y)
    (hu : u.Coprime (primorial D)) (he : n-b = (u : ℤ)) :
    PrimeMid.model Y u = ((primorial D : ℝ) / (primorial D).totient) * modelPoly D Y b n := by
  have h1 : 1 ∈ supported (primorial D) Y := by
    have hy : 1 ≤ Y := (primorial_pos D).trans_le hY
    simp [supported,hy]
  have hs : (supported (primorial D) Y).erase 1 = ds D Y := by
    ext d
    simp only [mem_erase,supported,ds,mem_filter,mem_Icc]
    constructor
    · rintro ⟨hd,⟨h,h'⟩,hf⟩
      exact ⟨⟨by omega,h'⟩,hf⟩
    · rintro ⟨⟨h,h'⟩,hf⟩
      exact ⟨by omega,⟨by omega,h'⟩,hf⟩
  have hm : mon 1 (fun _ => b) n = 1 := by simp [mon]
  rw [model_split hu he,← add_sum_erase _ _ h1,hs,beta_one hY,hm,one_mul,modelPoly]

end
end FixedCluster
