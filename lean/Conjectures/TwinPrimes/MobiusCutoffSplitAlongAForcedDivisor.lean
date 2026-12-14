import Mathlib

namespace TwCommon

open Finset ArithmeticFunction

/-- Separate the factors supported on `f` from the coprime part of a Möbius sum.
Only squarefree divisors need to be covered by the product parametrization. -/
theorem moebius_split {q f : ℕ} (hq : 0 < q) (hf : 0 < f) (h : f ∣ q) (W : ℕ → ℝ) :
    (∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℝ) * W d) =
      ∑ e ∈ q.divisors, if Nat.Coprime e f then
        (ArithmeticFunction.moebius e : ℝ) *
          ∑ a ∈ f.divisors, (ArithmeticFunction.moebius a : ℝ) * W (a*e)
        else 0 := by
  let E := q.divisors.filter (fun e => Nat.Coprime e f)
  let S := E ×ˢ f.divisors
  let prod : ℕ × ℕ → ℕ := fun x => x.2 * x.1
  have mem {x : ℕ × ℕ} (hx : x ∈ S) :
      x.1 ∣ q ∧ Nat.Coprime x.1 f ∧ x.2 ∣ f := by
    obtain ⟨hx₁, hx₂⟩ := mem_product.mp hx
    obtain ⟨hd, hc⟩ := mem_filter.mp hx₁
    exact ⟨(Nat.mem_divisors.mp hd).1, hc, (Nat.mem_divisors.mp hx₂).1⟩
  have sub : S.image prod ⊆ q.divisors := by
    intro d hd
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hd
    obtain ⟨hd, hc, ha⟩ := mem hx
    exact Nat.mem_divisors.mpr
      ⟨(hc.of_dvd_right ha).symm.mul_dvd_of_dvd_of_dvd (ha.trans h) hd, hq.ne'⟩
  have recover {x : ℕ × ℕ} (hx : x ∈ S) : Nat.gcd (prod x) f = x.2 := by
    obtain ⟨_, hc, ha⟩ := mem hx
    rw [show prod x = x.1 * x.2 from mul_comm _ _]
    exact Nat.gcd_mul_of_coprime_of_dvd hc ha
  have inj : Set.InjOn prod (S : Set (ℕ × ℕ)) := by
    intro x hx y hy hxy
    have ha : x.2 = y.2 := (recover hx).symm.trans
      ((congrArg (fun d => Nat.gcd d f) hxy).trans (recover hy))
    have hp : 0 < y.2 := Nat.pos_of_dvd_of_pos (mem hy).2.2 hf
    change x.2 * x.1 = y.2 * y.1 at hxy
    rw [ha] at hxy
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left hp hxy) ha
  rw [← sum_filter]
  calc
    _ = ∑ d ∈ S.image prod, (ArithmeticFunction.moebius d : ℝ) * W d := by
      symm
      apply sum_subset sub
      intro d hd hout
      have hns : ¬Squarefree d := by
        intro hs
        apply hout
        refine mem_image.mpr ⟨(d / Nat.gcd d f, Nat.gcd d f), mem_product.mpr ⟨?_, ?_⟩, ?_⟩
        · exact mem_filter.mpr ⟨Nat.mem_divisors.mpr
            ⟨(Nat.div_dvd_of_dvd (Nat.gcd_dvd_left d f)).trans (Nat.mem_divisors.mp hd).1,
              hq.ne'⟩, Nat.coprime_div_gcd_of_squarefree hs⟩
        · exact Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d f, hf.ne'⟩
        · exact Nat.mul_div_cancel' (Nat.gcd_dvd_left d f)
      rw [moebius_eq_zero_of_not_squarefree hns, Int.cast_zero, zero_mul]
    _ = _ := by
      rw [sum_image inj]
      change (∑ x ∈ E ×ˢ f.divisors, (ArithmeticFunction.moebius (x.2*x.1) : ℝ) *
          W (x.2*x.1)) = _
      rw [sum_product]
      refine sum_congr rfl fun e he => ?_
      rw [mul_sum]
      refine sum_congr rfl fun a ha => ?_
      have hc := (mem_filter.mp he).2.of_dvd_right (Nat.mem_divisors.mp ha).1
      rw [isMultiplicative_moebius.map_mul_of_coprime hc.symm, Int.cast_mul,
        mul_comm (ArithmeticFunction.moebius a : ℝ), mul_assoc]

end TwCommon

theorem Conjectures.TwinPrimes.MobiusCutoffSplitAlongAForcedDivisor : (by
  classical
  exact
    ∀ (q f D : ℕ) (w : ℕ → ℝ), 0 < q → f ∣ q →
      (∑ d ∈ q.divisors, if d ≤ D then (ArithmeticFunction.moebius d : ℝ) * w d else 0) =
        (∑ e ∈ q.divisors, if Nat.Coprime e f ∧ e ≤ D then
           (ArithmeticFunction.moebius e : ℝ) *
           ∑ a ∈ f.divisors, if a*e ≤ D then (ArithmeticFunction.moebius a : ℝ) * w (a*e) else 0
         else 0) ∧
      (∀ a e : ℕ, a ∣ f → Nat.Coprime e f → Nat.lcm f (a*e) = f*e)) := by
  classical
  intro q f D w hq hf
  constructor
  · let W : ℕ → ℝ := fun d => if d ≤ D then w d else 0
    have hfp : 0 < f := Nat.pos_of_dvd_of_pos hf hq
    calc
      _ = ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℝ) * W d := by
        apply Finset.sum_congr rfl
        intro d _
        simp [W, mul_ite]
      _ = _ := by
        rw [TwCommon.moebius_split hq hfp hf W]
        refine Finset.sum_congr rfl fun e he => ?_
        by_cases hc : Nat.Coprime e f
        · rw [ite_eq_left hc]
          by_cases hD : e ≤ D
          · rw [ite_eq_left (And.intro hc hD)]
            simp [W, mul_ite]
          · rw [ite_eq_right (fun h => hD h.2)]
            have hz : ∀ a ∈ f.divisors, W (a*e) = 0 := by
              intro a ha
              have ha' := Nat.pos_of_mem_divisors ha
              exact ite_eq_right (fun h => hD ((Nat.le_mul_of_pos_left e ha').trans h))
            rw [Finset.sum_eq_zero (fun a ha => by rw [hz a ha, mul_zero]), mul_zero]
        · rw [ite_eq_right hc, ite_eq_right (fun h => hc h.1)]
  · intro a e ha he
    apply Nat.dvd_antisymm
    · exact Nat.lcm_dvd (dvd_mul_right _ _) (mul_dvd_mul_right ha _)
    · exact he.symm.mul_dvd_of_dvd_of_dvd (Nat.dvd_lcm_left _ _)
        (dvd_trans (dvd_mul_left _ _) (Nat.dvd_lcm_right _ _))
