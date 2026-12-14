import Conjectures.Goldbach.Ogp12SieveShift.SsPEvent
import Conjectures.Goldbach.Ogp12SieveShift.SsPSieve

namespace Conjectures.Goldbach.Ogp12SieveShift_aux
open GaussianChen Finset Filter
open scoped Classical
noncomputable section

theorem ss_four {p u v : ℕ} (hp : p.Prime) (hu : u.Prime) (he : p = u^2+v^2)
    (W : Finset GaussianInt)
    (hw : ∀ w : GaussianInt, gnorm w = p → w.re = u ∨ w.re = -(u:ℤ) → w ∈ W) :
    4 ≤ W.card := by
  have hv : 0 < v := by
    by_contra! h
    have h0 : v = 0 := by omega
    rw [h0, zero_pow (by decide), add_zero] at he
    have he' : p = u := (hp.dvd_iff_eq hu.ne_one).mp (by rw [he]; exact dvd_pow_self _ (by decide : (2:ℕ) ≠ 0))
    nlinarith [hu.two_le]
  let S : Finset ℤ := {(u:ℤ), -(u:ℤ)}
  let T : Finset ℤ := {(v:ℤ), -(v:ℤ)}
  let f : ℤ × ℤ → GaussianInt := fun b => ⟨b.1,b.2⟩
  have hf : Function.Injective f := by
    intro a b h
    exact Prod.ext (congrArg (fun w : GaussianInt => w.re) h) (congrArg (fun w : GaussianInt => w.im) h)
  have hs : ((S ×ˢ T).image f) ⊆ W := by
    intro w h
    obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp h
    simp only [mem_product,S,T,mem_insert,mem_singleton] at hxy
    apply hw
    · apply Int.ofNat.inj
      change (gnorm (f (x,y)) : ℤ) = (p:ℤ)
      rw [gnorm_eq_int, he]
      change x^2+y^2 = _
      rcases hxy with ⟨rfl|rfl,rfl|rfl⟩ <;> simp
    · exact hxy.1
  have h1 : (u:ℤ) ≠ -(u:ℤ) := by have := hu.pos; omega
  have h2 : (v:ℤ) ≠ -(v:ℤ) := by omega
  refine le_trans ?_ (Finset.card_le_card hs)
  rw [Finset.card_image_of_injective _ hf, card_product]
  simp [S,T,h1,h2]

theorem ss_lift {X q : ℕ} {c : ℤ} {z : ℝ} {I A : Finset ℕ} (hx : 2 ≤ X) (hq : q.Prime)
    (hqx : (q:ℝ) ≤ (X:ℝ)^(0.30:ℝ))
    (ha : ∀ r ∈ A, r.Prime ∧ (r:ℝ) ≤ (X:ℝ)^(0.30:ℝ))
    (hi : ∀ p ∈ I, p.Prime ∧ (∃ u v : ℕ, u.Prime ∧ (X:ℝ)^(0.30:ℝ)<u ∧ p=u^2+v^2) ∧
      (X:ℝ)^(0.9999:ℝ)<p ∧ p≤X ∧ (q:ℤ) ∣ (p:ℤ)-c ∧
      ∀ r:ℕ, r.Prime → (r:ℝ)<z → ¬ (r:ℤ) ∣ (p:ℤ)-c) :
    4*0.9999*Real.log X*I.card ≤
      ssSelbergSift (ssPrimeB X q c) (fun w => Real.log (gnorm w)) (ssBad z c) A := by
  let W := (ssPrimeB X q c).filter (fun w => ∀ r ∈ A, ¬ ssBad z c w r)
  have hcard (p : ℕ) (h : p ∈ I) :
      4 ≤ (W.filter fun w => gnorm w = p).card := by
    obtain ⟨hp,⟨u,v,hu,huX,he⟩,_,hpX,hc,hrough⟩ := hi p h
    refine ss_four hp hu he _ ?_
    intro w hw hre
    have hfree (r : ℕ) (hr : r.Prime) (hrX : (r:ℝ) ≤ (X:ℝ)^(0.30:ℝ)) : ¬(r:ℤ) ∣ w.re := by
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
    rcases hbad.2 with hr'|⟨hr',hc'⟩
    · exact hfree r (ha r hr).1 (ha r hr).2 hr'
    · rw [hw] at hc'
      exact hrough r (ha r hr).1 hr' hc'.symm.dvd
  change _ ≤ ∑ w ∈ W, Real.log (gnorm w:ℝ)
  calc
    _ = ∑ _ ∈ I, 4 * (0.9999 * Real.log X) := by rw [sum_const,nsmul_eq_mul]; ring
    _ ≤ ∑ p ∈ I, ∑ w ∈ W with gnorm w = p, Real.log (gnorm w:ℝ) := by
      refine sum_le_sum fun p hp => ?_
      have h := hi p hp
      have hx' : (0:ℝ) < X := by exact_mod_cast (by omega : 0 < X)
      have hlog := Real.log_le_log (Real.rpow_pos_of_pos hx' _) h.2.2.1.le
      rw [Real.log_rpow hx'] at hlog
      have hnn : 0 ≤ Real.log (X:ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
      calc
        _ ≤ ((W.filter fun w => gnorm w = p).card : ℝ) * (0.9999 * Real.log X) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard p hp) (by positivity)
        _ = ∑ _ ∈ W.filter (fun w => gnorm w = p), (0.9999 * Real.log X) := by
          rw [sum_const,nsmul_eq_mul]
        _ ≤ _ := sum_le_sum fun w hw => by rw [(mem_filter.mp hw).2]; exact hlog
    _ ≤ _ := by
      apply Finset.sum_fiberwise_le_sum_of_sum_fiber_nonneg
      intro p _
      refine sum_nonneg fun w hw => ?_
      have hpr := (mem_gPrimeBall.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hw).1).1).1).1
      have hnorm := gnorm_prime_ge_two hpr
      exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ gnorm w))

end
end Conjectures.Goldbach.Ogp12SieveShift_aux
