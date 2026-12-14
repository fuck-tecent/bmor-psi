import Conjectures.Goldbach.Ogp12SieveShift.SsALift

/- The four-sign comparison of Ogp12SieveShift.SsALift, with a moving cutoff
   for the norm and only the real coordinate sifted. -/

namespace Conjectures.Goldbach.Anon12Factor_aux
open Conjectures.Goldbach.Ogp12SieveShift_aux
open GaussianChen Finset Filter
open scoped Classical
noncomputable section

theorem afLift {X q : ℕ} {c : ℤ} {δ : ℝ} (hd : 0 < 1 - δ) {I A : Finset ℕ} (hx : 2 ≤ X) (hq : q.Prime)
    (hqx : (q:ℝ) ≤ (X:ℝ)^(0.4:ℝ))
    (ha : ∀ r ∈ A, r.Prime ∧ (r:ℝ) ≤ (X:ℝ)^(0.4:ℝ))
    (hi : ∀ p ∈ I, p.Prime ∧ (∃ u v : ℕ, u.Prime ∧ (X:ℝ)^(0.4:ℝ)<u ∧ p=u^2+v^2) ∧
      (X:ℝ)^((1-δ):ℝ)<p ∧ p≤X ∧ (q:ℤ) ∣ (p:ℤ)-c) :
    4*(1-δ)*Real.log X*I.card ≤
      ssSelbergSift (ssPrimeB X q c) (fun w => Real.log (gnorm w)) (ssBad 0 c) A := by
  let W := (ssPrimeB X q c).filter (fun w => ∀ r ∈ A, ¬ ssBad 0 c w r)
  have hcard (p : ℕ) (h : p ∈ I) :
      4 ≤ (W.filter fun w => gnorm w = p).card := by
    obtain ⟨hp,⟨u,v,hu,huX,he⟩,_,hpX,hc⟩ := hi p h
    refine ss_four hp hu he _ ?_
    intro w hw hre
    have hfree (r : ℕ) (hr : r.Prime) (hrX : (r:ℝ) ≤ (X:ℝ)^(0.4:ℝ)) : ¬(r:ℤ) ∣ w.re := by
      intro hd
      have hd' : r ∣ u := by
        rcases hre with he|he
        · rwa [he, Int.natCast_dvd_natCast] at hd
        · rwa [he, Int.dvd_neg, Int.natCast_dvd_natCast] at hd
      have hur := (hu.dvd_iff_eq hr.ne_one).mp hd'
      exact (lt_of_le_of_lt hrX huX).ne (by rw [hur])
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_gPrimeBall.mpr ?_,
      hfree q hq hqx, ?_⟩, ?_⟩, hw⟩
    · exact ⟨prime_of_natPrime_gnorm (by rwa [hw]), hw.le.trans hpX⟩
    · rw [hw]
      exact (Int.modEq_of_dvd hc).symm
    intro r hr hbad
    rcases hbad.2 with hr'|⟨hr',_⟩
    · exact hfree r (ha r hr).1 (ha r hr).2 hr'
    · exact (Nat.cast_nonneg r).not_gt hr'
  change _ ≤ ∑ w ∈ W, Real.log (gnorm w:ℝ)
  calc
    _ = ∑ _ ∈ I, 4 * ((1-δ) * Real.log X) := by rw [sum_const,nsmul_eq_mul]; ring
    _ ≤ ∑ p ∈ I, ∑ w ∈ W with gnorm w = p, Real.log (gnorm w:ℝ) := by
      refine sum_le_sum fun p hp => ?_
      have h := hi p hp
      have hx' : (0:ℝ) < X := by exact_mod_cast (by omega : 0 < X)
      have hlog := Real.log_le_log (Real.rpow_pos_of_pos hx' _) h.2.2.1.le
      rw [Real.log_rpow hx'] at hlog
      have hnn : 0 ≤ Real.log (X:ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
      calc
        _ ≤ ((W.filter fun w => gnorm w = p).card : ℝ) * ((1-δ) * Real.log X) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard p hp) (by positivity)
        _ = ∑ _ ∈ W.filter (fun w => gnorm w = p), ((1-δ) * Real.log X) := by
          rw [sum_const,nsmul_eq_mul]
        _ ≤ _ := sum_le_sum fun w hw => by rw [(mem_filter.mp hw).2]; exact hlog
    _ ≤ _ := by
      apply Finset.sum_fiberwise_le_sum_of_sum_fiber_nonneg
      intro p _
      refine sum_nonneg fun w hw => ?_
      have hpr := (mem_gPrimeBall.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hw).1).1).1).1
      have hnorm := gnorm_prime_ge_two hpr
      exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ gnorm w))

lemma afResidue {q a : ℕ} (hq : q.Prime) (hq2 : 2 < q) (ha : 0 < a) (haq : a < q) :
    ∃ c : ℤ, Even c ∧ ¬ (q:ℤ) ∣ c ∧ ssG c q = ssG (-(a:ℤ)) q ∧
      ∀ p : ℕ, q ∣ p + a → (q:ℤ) ∣ (p:ℤ) - c := by
  let c := ((q:ℤ)+1)*(-(a:ℤ))
  have hev : Even ((q:ℤ)+1) := by
    exact_mod_cast (hq.odd_of_ne_two hq2.ne').add_one
  have he : c ≡ -(a:ℤ) [ZMOD q] := by
    rw [Int.modEq_iff_dvd,show -(a:ℤ) - c = (q:ℤ) * a by unfold c; ring]
    exact dvd_mul_right _ _
  refine ⟨c,hev.mul_right _,?_,?_,?_⟩
  · rw [he.dvd_iff, Int.dvd_neg,Int.natCast_dvd_natCast]
    exact fun h => haq.not_ge (Nat.le_of_dvd ha h)
  · simp only [ssG,ssRes,show c % (q:ℤ) = -(a:ℤ) % (q:ℤ) from he]
  · intro p hp
    apply (he.trans (show -(a:ℤ) ≡ (p:ℤ) [ZMOD q] from ?_)).dvd
    rw [Int.modEq_iff_dvd,sub_neg_eq_add]
    exact_mod_cast hp

end
end Conjectures.Goldbach.Anon12Factor_aux
