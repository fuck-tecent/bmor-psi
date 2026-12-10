import Mathlib
open Finset
theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtDyadicLowerEndpointTargetSplit : (by
  classical
  exact
    let χW := fun (N n m : ℕ) =>
      ((Real.sinc (Real.pi*(((n : ℝ)+(m : ℝ))/(N : ℝ)-1))^2 : ℝ) : ℂ)
    ∀ (N d : ℕ), 0 < d → 0 < N → d ∣ N →
      ∀ a b : ℕ → ℂ, Summable (fun n => ‖a n‖) → Summable (fun n => ‖b n‖) →
        let target := ∑ n ∈ Finset.range (N+1), a n*star (b (N-n))
        let lower := ∑' p : ℕ × ℕ,
          if d ∣ p.1+p.2 then a p.1*star (b p.2)*χW N p.1 p.2 else 0
        let off := ∑' p : ℕ × ℕ,
          if d ∣ p.1+p.2 ∧ p.1+p.2 ≠ N then a p.1*star (b p.2)*χW N p.1 p.2 else 0
        (N.totient : ℂ)*target-(d.totient : ℂ)*lower =
          ((N.totient : ℂ)-(d.totient : ℂ))*target-(d.totient : ℂ)*off) := by
  classical
  intro W N d hd hN hdN a b ha hb target lower off
  let D := fun p:ℕ×ℕ => if p.1+p.2=N then a p.1*star (b p.2) else 0
  let O := fun p:ℕ×ℕ => if d∣p.1+p.2 ∧ p.1+p.2≠N then a p.1*star (b p.2)*W N p.1 p.2 else 0
  have hz (p:ℕ×ℕ) (hp:p∉HasAntidiagonal.antidiagonal N) : D p=0 := if_neg (fun he => hp (HasAntidiagonal.mem_antidiagonal.mpr he))
  have hD : Summable D := summable_of_ne_finset_zero hz
  have ho : Summable O := by
    apply (ha.mul_of_nonneg hb (fun _=>norm_nonneg _) (fun _=>norm_nonneg _)).of_norm_bounded
    intro p
    dsimp only [O]
    split_ifs
    · rw [norm_mul,norm_mul,norm_star]
      apply mul_le_of_le_one_right (by positivity)
      simp only [W,Complex.norm_real,Real.norm_eq_abs,abs_pow]
      simpa using pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sinc_le_one _) 2
    · simp [mul_nonneg]
  have htarget : (∑' p,D p) = target := by
    rw [tsum_eq_sum hz]
    dsimp only [target]
    rw [←Nat.sum_antidiagonal_eq_sum_range_succ (fun n m=>a n*star (b m))]
    exact sum_congr rfl fun p hp => if_pos (HasAntidiagonal.mem_antidiagonal.mp hp)
  have hl : lower = (∑' p, D p)+off := by
    change _ = (∑' p, D p)+∑' p,O p
    rw [←hD.tsum_add ho]
    apply tsum_congr
    intro p
    by_cases ht:p.1+p.2=N
    · have hh : d∣p.1+p.2 := ht ▸ hdN
      have hcast : (p.1:ℝ)+(p.2:ℝ)=N := by exact_mod_cast ht
      have hNr : (N:ℝ)≠0 := by exact_mod_cast hN.ne'
      simp [D,O,hh,ht,W,hcast,hNr,hdN]
    · by_cases h : d∣p.1+p.2 <;> simp [D,O,h,ht]
  rw [hl,htarget]
  ring
