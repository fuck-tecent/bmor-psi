import Conjectures.OddPerfect.RedASoleHubAndWindow.RedAHeavyHub

/-! Restrict the loss sum to positions actually changed, without a tail. -/
namespace RedAMulti
open Finset RedAOneStep
open scoped Classical
noncomputable section
variable {j n r s m p q P C : ℕ} {K : Finset ℕ}

theorem sharp_close (d : Seed j n r s) (hd : CloseSeed j n) : 2*j*r < 2*j*s+r := by
  have he : 2*j*n < j*sig n + n := by
    have h : j*(2*n-sig n) < n := hd
    rw [Nat.mul_sub] at h
    rw [show 2*j*n = j*(2*n) by ring]
    omega
  rw [d.balance] at he
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (n/r))
  have ht := Nat.div_mul_cancel d.hrn
  nlinarith only [he,ht,congrArg (fun t => 2*j*t) ht]

theorem prime_lower (d : Seed j n r s) (hd : CloseSeed j n) (a : Completion n m)
    (hp : p ∈ m.primeFactors) : 2*j < p := by
  have pp := Nat.prime_of_mem_primeFactors hp
  have hpm := Nat.dvd_of_mem_primeFactors hp
  have hmp := Nat.div_mul_cancel hpm
  have hlt : m + m/p ≤ sig m := by
    have hsmall : m/p < m := Nat.div_lt_self a.pos pp.one_lt
    have hsub : ({m,m/p} : Finset ℕ) ⊆ m.divisors := by
      simp only [insert_subset_iff,singleton_subset_iff,Nat.mem_divisors]
      exact ⟨⟨dvd_refl _,a.pos.ne'⟩,Nat.div_dvd_of_dvd hpm,a.pos.ne'⟩
    have hle := sum_le_sum_of_subset_of_nonneg (f := fun x : ℕ => x) hsub
      (fun _ _ _ => Nat.zero_le _)
    rw [sum_insert (by simpa using hsmall.ne'),sum_singleton] at hle
    exact hle
  have hr : 2*j*sig m < 2*j*m + sig m := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le s)
    have he := complete_eq d a
    nlinarith only [he,congrArg (fun t => 2*j*t) he,
      Nat.mul_lt_mul_of_pos_right (sharp_close d hd) a.pos]
  have hodd := pp.odd_of_ne_two (by have := prime_bound d hd a hp; omega)
  have h : 2*j ≤ p := by
    by_contra! bad
    have h1 := Nat.mul_le_mul_left (m/p) bad
    have hj := d.hj
    nlinarith only [hr,hmp,h1,hlt,Nat.mul_le_mul_left (2*j) hlt,
      Nat.mul_le_mul_right (sig m - (m+m/p)) (show 1 ≤ 2*j by omega),
      Nat.sub_add_cancel hlt,congrArg (fun t => 2*j*t) (Nat.sub_add_cancel hlt)]
  rw [Nat.odd_iff] at hodd
  omega

theorem lift_loss (d : Seed j n r s) (a : Completion n m) :
    1 - ∑ t ∈ liftSupport s m, loss s t ≤ abund (sqCover s) / abund m := by
  have hle : ∀ t, (sqCover s).factorization t ≤ m.factorization t := by
    intro t
    by_cases h : t ∈ s.primeFactors
    · have hsm := (Nat.factorization_le_iff_dvd d.hs.ne' a.pos.ne').mpr (s_dvd d a) t
      obtain ⟨u,hu⟩ := a.even t
      rw [cover_val h]
      omega
    · rw [absent_val (show t ∉ (sqCover s).primeFactors by rwa [cover_support])]
      omega
  have hsub : liftSupport s m ⊆ m.primeFactors := filter_subset _ _
  have h := loss_sum (S := liftSupport s m) s m
    (fun _ hp => (Nat.prime_of_mem_primeFactors (hsub hp)).one_lt)
  have hprod : (∏ t ∈ liftSupport s m, localA (sqCover s) t / localA m t) =
      ∏ t ∈ m.primeFactors, localA (sqCover s) t / localA m t := by
    refine prod_subset hsub fun t ht hu => ?_
    have he := (hle t).antisymm (le_of_not_gt fun hh => hu (mem_filter.mpr ⟨ht,hh⟩))
    have ha : localA (sqCover s) t = localA m t := by simp only [localA,he]
    rw [ha,div_self (local_pos m (Nat.prime_of_mem_primeFactors ht).one_lt).ne']
  have hs : (sqCover s).primeFactors ⊆ m.primeFactors := by
    rw [cover_support]; exact Nat.primeFactors_mono (s_dvd d a) a.pos.ne'
  rwa [hprod,prod_div_distrib,product_abund (cover_pos s) hs,product_abund a.pos (Subset.refl _)] at h

theorem lift_mass (d : Seed j n r s) (hd : CloseSeed j n) (room : Room j r s)
    (a : Completion n m) (hj : 24 ≤ j) :
    47/(960*(j:ℚ)) < ∑ t ∈ liftSupport s m, loss s t := by
  have hd' : 47*r < 48*s := by
    have h := sharp_close d hd
    by_cases hsr : r ≤ s
    · have := d.hr.pos; omega
    nlinarith only [h,Nat.mul_le_mul_right (r-s) hj,Nat.sub_add_cancel (le_of_not_ge hsr),
      congrArg (fun t => 2*j*t) (Nat.sub_add_cancel (le_of_not_ge hsr))]
  have h := lift_loss d a
  rw [full_ratio d a] at h
  have hj0 : (0:ℚ) < j := by exact_mod_cast (show 0 < j by omega)
  have hr : (0:ℚ) < r := by exact_mod_cast d.hr.pos
  have hb : (0:ℚ) < sqCover s := by exact_mod_cast cover_pos s
  have hroom : (20:ℚ)*j*sig (sqCover s)*s + s*sqCover s ≤ 20*j*r*sqCover s := by
    unfold Room at room
    exact_mod_cast room
  have hc : (47:ℚ)*r < 48*s := by exact_mod_cast hd'
  have hratio : (sig (sqCover s) : ℚ)*s / ((r:ℚ)*sqCover s) < 1 - 47/(960*(j:ℚ)) := by
    field_simp
    nlinarith only [hroom,mul_lt_mul_of_pos_right hc hb]
  linarith only [h,hratio]

theorem loss_le_recip (s : ℕ) (hp : p.Prime) : loss s p ≤ 1/(p:ℚ) := by
  have hp0 : (0:ℚ) < p := by exact_mod_cast hp.pos
  rw [loss]
  split
  · apply one_div_le_one_div_of_le hp0
    have h : p ≤ p^3 := by simpa only [pow_one] using Nat.pow_le_pow_right hp.pos (by decide : 1 ≤ 3)
    exact_mod_cast h
  · exact le_rfl

theorem no_two_large_lifts (d : Seed j n r s) (hd : CloseSeed j n) (room : Room j r s)
    (a : Completion n m) (hj : 24 ≤ j) (hsize : (liftSupport s m).card ≤ 2) :
    ∃ t ∈ liftSupport s m, t < 48*j := by
  by_contra! bad
  have h := lift_mass d hd room a hj
  have hj0 : (0:ℚ) < j := by exact_mod_cast (show 0 < j by omega)
  have hh : (∑ t ∈ liftSupport s m, loss s t) ≤ ∑ _t ∈ liftSupport s m, 1/(48*(j:ℚ)) := by
    refine sum_le_sum fun t ht => (loss_le_recip s (Nat.prime_of_mem_primeFactors
      (mem_filter.mp ht).1)).trans (one_div_le_one_div_of_le (by positivity) ?_)
    exact_mod_cast bad t ht
  rw [sum_const,nsmul_eq_mul] at hh
  have hu : ((liftSupport s m).card:ℚ) ≤ 2 := by exact_mod_cast hsize
  have hbad := (h.trans_le hh).trans_le
    (mul_le_mul_of_nonneg_right hu (by positivity))
  field_simp at hbad
  linarith

end
end RedAMulti

