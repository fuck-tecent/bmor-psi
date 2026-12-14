import Conjectures.TwinPrimes.RefinedChenCount1715218.WeightPack023
import Conjectures.TwinPrimes.RefinedChenCount1715218.PrimePack020
import Conjectures.TwinPrimes.RefinedChenCount1715218.BasePack028

open Finset Real Dyadic2k.RI TwinSwitch.Sieve
open scoped Classical

namespace Chen1715.Weight

theorem convolution_odd_le {f g : ArithmeticFunction ℝ} {U D n : ℕ}
    (hf : ∀ d, f d ≠ 0 → Odd d ∧ d ≤ U)
    (hg : ∀ d, g d ≠ 0 → Odd d ∧ d ≤ D)
    (hn : (f*g) n ≠ 0) : Odd n ∧ n ≤ U*D := by
  rw [convolution_apply] at hn
  have hh : ∃ d ∈ n.divisors, f d*g (n/d) ≠ 0 := by
    by_contra! h
    exact hn (sum_eq_zero h)
  obtain ⟨d,hd,hfg⟩ := hh
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hfg
  have he := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
  exact ⟨he ▸ (hf d ha).1.mul (hg (n/d) hb).1, he ▸ Nat.mul_le_mul (hf d ha).2 (hg (n/d) hb).2⟩

theorem convolution_abs {f g : ArithmeticFunction ℝ}
    (hf : ∀ d, |f d| ≤ 1) (hg : ∀ d, |g d| ≤ 1) (n : ℕ) :
    |(f*g) n| ≤ n.divisors.card := by
  rw [convolution_apply]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _d ∈ n.divisors, (1:ℝ) := by
      apply sum_le_sum
      intro d _
      rw [abs_mul]
      simpa using mul_le_mul (hf d) (hg _) (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
    _ = _ := by simp

theorem trimmed_abs (X j D : ℕ) (P : Finset ℕ) (n : ℕ) : |Chen1715.Base.trimmed X j D P n| ≤ 1 := by
  change |if Chen1715.Base.survives X j n.primeFactors then mainRosser P D true n else 0| ≤ 1
  split
  · exact rosserArithmeticWeight_abs_le_one P D true n
  · simp

theorem oddRestriction_convolution {f g : ArithmeticFunction ℝ} {U D : ℕ}
    (hf : ∀ d, f d ≠ 0 → Odd d ∧ d ≤ U)
    (hg : ∀ d, g d ≠ 0 → Odd d ∧ d ≤ D) (n : ℕ) :
    oddRestriction (oddModuli (U*D)) (fun d => (f*g) d) n = ((f*g) n:ℂ) := by
  unfold oddRestriction
  split
  · rfl
  · rename_i h
    have hz : (f*g) n = 0 := by
      by_contra hn
      obtain ⟨ho,hD⟩ := convolution_odd_le hf hg hn
      exact h (mem_filter.mpr ⟨mem_Icc.mpr ⟨ho.pos,hD⟩,ho⟩)
    simp [hz]

private theorem coefficient_convolution {R : Finset ℕ} {D n : ℕ} {w : ArithmeticFunction ℝ}
    (hR : ∀ p ∈ R, p.Prime) (hn : 0 < n)
    (hw : ∀ d, w d ≠ 0 → Odd d ∧ d ≤ D) :
    Chen1715.Prime.markCoefficient R (oddModuli D) w n = (mark (· ∈ R)*w) n := by
  rw [convolution_apply]
  let S : Finset (ℕ × ℕ) := (R ×ˢ oddModuli D).filter (fun a => a.1*a.2=n)
  let T := (n.divisors).filter (· ∈ R)
  let T' := T.filter (fun a => n/a ∈ oddModuli D)
  have hsum : (∑ a ∈ n.divisors, mark (· ∈ R) a*w (n/a)) = ∑ a ∈ T, w (n/a) := by
    unfold T
    rw [sum_filter]
    exact sum_congr rfl (fun a _ => by by_cases ha : a ∈ R <;>
      simp [mark_apply, ha, hR])
  have hsum' : (∑ a ∈ T', w (n/a)) = ∑ a ∈ T, w (n/a) := by
    apply sum_subset (filter_subset _ _)
    intro a ha hnot
    by_contra hne
    obtain ⟨ho,hD⟩ := hw _ hne
    exact hnot (mem_filter.mpr ⟨ha,mem_filter.mpr ⟨mem_Icc.mpr ⟨ho.pos,hD⟩,ho⟩⟩)
  rw [hsum, ← hsum']
  change (∑ a ∈ S, w a.2) = _
  refine sum_bij (fun a _ => a.1) ?_ ?_ ?_ ?_
  · intro a ha
    obtain ⟨hm,he⟩ := mem_filter.mp ha
    obtain ⟨hr,hd⟩ := mem_product.mp hm
    have hdiv : a.1 ∣ n := ⟨a.2,he.symm⟩
    have he' : n/a.1 = a.2 := by rw [← he,Nat.mul_div_cancel_left _ (hR _ hr).pos]
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdiv,hn.ne'⟩,hr⟩,he' ▸ hd⟩
  · intro a ha d hd he
    have h₁ := (mem_filter.mp ha).2
    have h₂ := (mem_filter.mp hd).2
    have hpos := (hR _ (mem_product.mp (mem_filter.mp ha).1).1).pos
    exact Prod.ext he (Nat.eq_of_mul_eq_mul_left hpos (by rw [h₁,he,h₂]))
  · intro a ha
    obtain ⟨hm,hd⟩ := mem_filter.mp ha
    obtain ⟨hdiv,hr⟩ := mem_filter.mp hm
    exact ⟨(a,n/a),mem_filter.mpr
      ⟨mem_product.mpr ⟨hr,hd⟩,Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hdiv)⟩,rfl⟩
  · intro a ha
    have he := (mem_filter.mp ha).2
    rw [← he,Nat.mul_div_cancel_left _ (hR _ (mem_product.mp (mem_filter.mp ha).1).1).pos]

theorem oddRestriction_markCoefficient {R : Finset ℕ} {D n : ℕ} {w : ArithmeticFunction ℝ}
    (hR : ∀ p ∈ R, p.Prime) (hn : 0 < n)
    (hw : ∀ d, w d ≠ 0 → Odd d ∧ d ≤ D) :
    oddRestriction (Chen1715.Prime.productModuli R (oddModuli D))
      (Chen1715.Prime.markCoefficient R (oddModuli D) w) n = ((mark (· ∈ R)*w) n:ℂ) := by
  rw [← coefficient_convolution hR hn hw]
  unfold oddRestriction
  split
  · rfl
  · rename_i h
    have hzero : Chen1715.Prime.markCoefficient R (oddModuli D) w n = 0 := by
      apply sum_eq_zero
      intro a ha
      obtain ⟨hm,he⟩ := mem_filter.mp ha
      exact (h (mem_image.mpr ⟨a,hm,he⟩)).elim
    simp [hzero]

theorem cast_convolution (f g : ArithmeticFunction ℝ) (n : ℕ) :
    ((f*g) n:ℂ) = ∑ d ∈ n.divisors, rChen_asComplex f d*(g (n/d):ℂ) := by
  rw [convolution_apply,Complex.ofReal_sum]
  simp only [Complex.ofReal_mul,asComplex_apply]

end Chen1715.Weight
