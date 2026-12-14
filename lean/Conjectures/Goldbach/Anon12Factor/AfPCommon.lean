import Conjectures.Goldbach.Anon12Factor.AfBase

namespace Conjectures.Goldbach.Anon12Factor_aux

open Finset Filter Topology Ogp12ErdosTotal_aux Ogp12SieveShift_aux
open Ogp12FiPrimes_aux (primeErr primeIntegral primeMass primeMain)
open scoped Classical
noncomputable section

/- Use the full congruence class, including the small primes p ≤ a.
   The cast and main term identities follow Ogp12SieveShift.SsSequence. -/
lemma afFiber_raw {d : ℕ} (hd : 0 < d) (a X : ℕ) :
    afFiber a (afS X) d = ssRaw X d (ssRes (-(a:ℤ)) d) := by
  ext p
  have h : ((d:ℤ) ∣ ((p+a:ℕ):ℤ)) ↔ ((p % d:ℕ):ℤ) = (ssRes (-(a:ℤ)) d : ℤ) := by
    rw [Nat.cast_add, ← sub_neg_eq_add, Int.natCast_emod, ssRes_cast _ hd,
      ← Int.modEq_iff_dvd]
    exact ⟨fun he => he.symm, fun he =>
      (show (p:ℤ) ≡ -(a:ℤ) [ZMOD (d:ℤ)] from he).symm⟩
  have h' : d ∣ p + a ↔ p % d = ssRes (-(a:ℤ)) d := by exact_mod_cast h
  rw [afFiber, mem_filter, ssRaw_mem, afS_mem, h', Nat.mod_eq_of_lt (ssRes_lt (-(a:ℤ)) hd)]
  tauto

lemma afFiber_le {d : ℕ} (hd : 0 < d) (a X : ℕ) :
    ((afFiber a (afS X) d).card : ℝ) ≤ ssBase X * law (ssRes (-(a:ℤ)) d) d +
      tau d * primeErr X d (ssRes (-(a:ℤ)) d) := by
  have hB (t : ℕ) : ssBase X * law t d = primeMain X d t := by
    change psi 1 * primeIntegral X * (density d t / psi 1) =
      density d t * primeIntegral X
    have h := psi_one.1
    field_simp
  rw [afFiber_raw hd, hB, ← sub_le_iff_le_add']
  exact (le_abs_self _).trans (le_mul_of_one_le_left (abs_nonneg _) (one_le_tau hd))

lemma afBV_weight (h : SsVolume) (hb : SsBV) (a : ℕ) {θ ε : ℝ}
    (ht : 0 ≤ θ) (ht' : θ < 1/8) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ D : Finset ℕ, (∀ d ∈ D, 0 < d ∧ (d:ℝ) ≤ (X:ℝ)^θ) →
    (∑ d ∈ D, Real.log d * (afFiber a (afS X) d).card) ≤
      ssBase X * (∑ d ∈ D, law (ssRes (-(a:ℤ)) d) d * Real.log d) +
       ε * (ssBase X * Real.log X) := by
  obtain ⟨K,_,hk⟩ := hb θ ht ht'
  filter_upwards [hk,afBudget_le h K he,eventually_ge_atTop 1] with X heX hK hx
  intro D hD
  have hx1 : (1:ℝ) ≤ X := by exact_mod_cast hx
  have hsub : D ⊆ Icc 1 ⌊(X:ℝ)^θ⌋₊ :=
    fun d hd => mem_Icc.mpr ⟨(hD d hd).1,Nat.le_floor (hD d hd).2⟩
  have herr : (∑ d ∈ D, tau d * primeErr X d (ssRes (-(a:ℤ)) d)) ≤ ε * ssBase X := by
    refine (sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ =>
      mul_nonneg (ssTau_nn _) (abs_nonneg _))).trans ?_
    refine (heX (ssRes (-(a:ℤ)))).trans ?_
    rwa [ssBudget, ← mul_div_assoc] at hK
  rw [← mul_assoc ε]
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_right herr (Real.log_nonneg hx1)))
  rw [mul_sum, sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun d hd => ?_
  obtain ⟨hd0,hdu⟩ := hD d hd
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd0
  have hlog : Real.log d ≤ Real.log X := Real.log_le_log (by positivity)
    (hdu.trans (Real.rpow_le_self_of_one_le hx1 (by linarith)))
  refine (mul_le_mul_of_nonneg_left (afFiber_le hd0 a X) (Real.log_nonneg hd1)).trans ?_
  rw [mul_add, mul_comm (Real.log d), mul_comm (Real.log d), ← mul_assoc (ssBase X)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hlog (mul_nonneg (ssTau_nn _) (abs_nonneg _)))

end
end Conjectures.Goldbach.Anon12Factor_aux
