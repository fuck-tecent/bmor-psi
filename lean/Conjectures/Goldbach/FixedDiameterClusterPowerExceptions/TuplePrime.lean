import Conjectures.Goldbach.FixedDiameterClusterPowerExceptions.TupleBasic
import Conjectures.Goldbach.FixedDiameterClusterPowerExceptions.Model

/-!
When a slot takes a prime value larger than the level, all the primes
in its coordinate are coprime to that value. Replace its monomial by a
scalar and collect the coefficients using the coordinate-deletion bijection.
-/

namespace FixedCluster
open Finset Function
variable {W R K : ℕ}

theorem tdom_split (W R : ℕ) (j : Fin K) (f : (Fin K → ℕ) → ℝ) :
    ∑ d ∈ tdom W R K, f d =
      ∑ e ∈ (tdom W R K).filter (fun e => e j = 1),
        ∑ a ∈ (gDomain W R).filter (fun a => update e j a ∈ tdom W R K),
          f (update e j a) := by
  rw [← sum_sigma _ _ (fun x : Σ _ : Fin K → ℕ, ℕ => f (update x.1 j x.2))]
  refine sum_nbij' (fun d => ⟨update d j 1, d j⟩) (fun x => update x.1 j x.2)
    ?_ ?_ ?_ ?_ ?_
  · intro d hd
    have her : update d j 1 ∈ tdom W R K := by
      apply tdom_of_dvd hd
      intro i
      by_cases he : i = j
      · simp [he]
      · simp [update_of_ne he]
    refine mem_sigma.mpr ⟨mem_filter.mpr ⟨her,update_self ..⟩,
      mem_filter.mpr ⟨(mem_tdom.mp hd).1 j, ?_⟩⟩
    rwa [update_idem, update_eq_self]
  · intro x hx
    exact (mem_filter.mp (mem_sigma.mp hx).2).2
  · intro d _
    exact (update_idem _ _ _).trans (update_eq_self j d)
  · rintro ⟨e,a⟩ he
    have hj := (mem_filter.mp (mem_sigma.mp he).1).2
    have her : update e j 1 = e := update_eq_self_iff.mpr hj.symm
    change (⟨update (update e j a) j 1, update e j a j⟩ : Σ _ : Fin K → ℕ, ℕ) = ⟨e,a⟩
    rw [update_idem, her, update_self]
  · intro d _
    dsimp only
    rw [update_idem, update_eq_self]

theorem tmon_insert {j : Fin K} {e : Fin K → ℕ} (he : e j = 1)
    (a : ℕ) (h : Fin K → ℤ) (t : ℤ) :
    tmon h (update e j a) t = mon a (fun _ => h j) t * tmon h e t := by
  unfold tmon
  rw [← mul_prod_erase _ (fun i => mon (update e j a i) (fun _ => h i) t) (mem_univ j),
      ← mul_prod_erase _ (fun i => mon (e i) (fun _ => h i) t) (mem_univ j), update_self, he,
      show mon 1 (fun _ => h j) t = 1 by simp [mon], one_mul]
  refine congrArg (_ * ·) (prod_congr rfl fun i hi => ?_)
  rw [update_of_ne (mem_erase.mp hi).1]

theorem sieveP_prime {a : ℕ} (ha : a.Prime) (hra : R < a)
    (g : ℕ → ℝ) (h : Fin K → ℤ) (t : ℤ) (j : Fin K) (ht : t-h j = (a:ℤ)) :
    sieveP W R (y g) h t = sieveP W R (yj W R g j) h t := by
  unfold sieveP
  rw [tdom_split W R j]
  have hsub : ∀ e ∈ tdom W R K, yj W R g j e * tmon h e t ≠ 0 → e j = 1 := by
    intro e _ hn
    exact yj_slot (left_ne_zero_of_mul hn)
  rw [← sum_filter_of_ne hsub]
  refine sum_congr rfl fun e he => ?_
  have hej := (mem_filter.mp he).2
  rw [yj, ite_eq_left hej, ← sum_filter, sum_mul]
  refine sum_congr rfl fun b hb => ?_
  obtain ⟨hb',hs,_⟩ := mem_filter.mp (mem_filter.mp hb).1
  obtain ⟨hpos,hle⟩ := mem_Icc.mp hb'
  have hc : b.Coprime a :=
    (ha.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hpos (hle.trans_lt hra))).symm
  rw [tmon_insert hej, mon_const_of_coprime hs hc _ _ ht]
  ring

theorem w_mul_nu {a : ℕ} (hra : R < a)
    (g : ℕ → ℝ) (h : Fin K → ℤ) (t : ℤ) (j : Fin K) (ht : t-h j = (a:ℤ))
    (hj : 0 < sieveA W R (yj W R g j)) :
    PrimeMid.w a * nu W R (y g) h t =
      (sieveA W R (yj W R g j) / sieveA W R (y (K:=K) g)) *
        (PrimeMid.w a * nu W R (yj W R g j) h t) := by
  by_cases ha : a.Prime
  · rw [nu, nu, sieveP_prime ha hra g h t j ht]
    let Aj := sieveA W R (yj W R g j)
    nth_rw 1 [← one_mul (PrimeMid.w a)]
    rw [← div_self (show Aj ≠ 0 from hj.ne')]
    unfold Aj
    ring
  · simp [PrimeMid.w,ha]

end FixedCluster
