import Mathlib

open MeasureTheory Finset

theorem Conjectures.Goldbach.AlpogeWangLowFareyZeroModeLargeGcd : (by
  classical
  exact
    ∀ (D f K : ℕ) (B : ℝ) (γ : ℕ → ℂ),
      0 < D → 0 < f → 0 < K → 0 ≤ B →
      (∀ d ∈ Finset.Ioc D (2*D), ‖γ d‖ ≤ B) →
      ‖∑ d₁ ∈ Finset.Ioc D (2*D),
        ∑ d₂ ∈ (Finset.Ioc D (2*D)).filter
          (fun d => K < Nat.gcd d₁ d ∧ Nat.gcd d₁ d ∣ f),
          ((Nat.gcd d₁ d₂ : ℂ) / ((d₁ : ℂ)*(d₂ : ℂ))) * γ d₁ * star (γ d₂)‖ ≤
        4 * B^2 * (f.divisors.card : ℝ) / (K : ℝ)) := by
  classical
  intro D f K B γ hD hf hK hB hγ
  let S := Ioc D (2*D)
  let R := f.divisors.filter (K < ·)
  let t (r i : ℕ) : ℝ := if r ∣ i then 1 else 0
  let v (r i j : ℕ) := (r:ℝ) * (B/(D:ℝ))^2 * t r i * t r j
  have ht (r i : ℕ) : 0 ≤ t r i := by dsimp [t]; split <;> norm_num
  have hv (r i j : ℕ) : 0 ≤ v r i j :=
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (ht ..)) (ht ..)
  have hDr : 0 < (D:ℝ) := by exact_mod_cast hD
  have hKr : 0 < (K:ℝ) := by exact_mod_cast hK
  have count (r : ℕ) (hr : 0 < r) : (∑ i ∈ S, t r i) ≤ 2*(D:ℝ)/r := by
    have subs : S.filter (r ∣ ·) ⊆ (range (2*D).succ).filter (fun i => i ≠ 0 ∧ r ∣ i) := by
      intro i hi
      obtain ⟨hm,hd⟩ := mem_filter.mp hi
      obtain ⟨hl,hu⟩ := mem_Ioc.mp hm
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,hd⟩
    have hc := card_le_card subs
    rw [Nat.card_multiples'] at hc
    simp only [t,sum_boole]
    apply (le_div_iff₀ (by exact_mod_cast hr : (0:ℝ) < r)).mpr
    exact_mod_cast (Nat.mul_le_mul_right r hc).trans (Nat.div_mul_le_self _ _)
  have entry (i j : ℕ) (hi : i ∈ S) (hj : j ∈ S)
      (hg : K < i.gcd j ∧ i.gcd j ∣ f) :
      ‖((i.gcd j : ℂ)/((i:ℂ)*(j:ℂ))) * γ i * star (γ j)‖ ≤ ∑ r ∈ R, v r i j := by
    have him : (D:ℝ) ≤ i := by exact_mod_cast (mem_Ioc.mp hi).1.le
    have hjm : (D:ℝ) ≤ j := by exact_mod_cast (mem_Ioc.mp hj).1.le
    have hm : i.gcd j ∈ R := mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hg.2,hf.ne'⟩,hg.1⟩
    apply le_trans _ (single_le_sum (fun r _ => hv r i j) hm)
    simp only [v,t,Nat.gcd_dvd_left,Nat.gcd_dvd_right,ite_true,mul_one,norm_mul,norm_div,
      Complex.norm_natCast,norm_star]
    calc
      _ ≤ (i.gcd j : ℝ)/((D:ℝ)*D)*B*B := by
        gcongr
        · exact hγ i hi
        · exact hγ j hj
      _ = _ := by ring
  have col (r : ℕ) (hr : r ∈ R) : (∑ i ∈ S, ∑ j ∈ S, v r i j) ≤ 4*B^2/K := by
    have hlt := (mem_filter.mp hr).2
    have hp : 0 < r := lt_trans hK hlt
    have hr' : 0 < (r:ℝ) := by exact_mod_cast hp
    have hcomp : (K:ℝ) ≤ r := by exact_mod_cast hlt.le
    let s := ∑ i ∈ S, t r i
    have hs : 0 ≤ s := sum_nonneg (fun i _ => ht r i)
    have hc : s ≤ 2*(D:ℝ)/r := count r hp
    calc
      _ = (r:ℝ)*(B/D)^2*s^2 := by simp only [v,s,pow_two,← mul_sum,← sum_mul]; ring
      _ ≤ (r:ℝ)*(B/D)^2*(2*(D:ℝ)/r)^2 := by gcongr
      _ = 4*B^2/r := by field_simp; ring
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hKr hcomp
  calc
    _ ≤ ∑ i ∈ S, ∑ j ∈ S.filter (fun j => K < i.gcd j ∧ i.gcd j ∣ f),
        ‖((i.gcd j : ℂ)/((i:ℂ)*(j:ℂ)))*γ i*star (γ j)‖ :=
      (norm_sum_le _ _).trans (sum_le_sum fun i _ => norm_sum_le _ _)
    _ ≤ ∑ i ∈ S, ∑ j ∈ S, ∑ r ∈ R, v r i j := by
      apply sum_le_sum; intro i hi
      rw [sum_filter]
      apply sum_le_sum; intro j hj
      split
      · exact entry i j hi hj (by assumption)
      · exact sum_nonneg fun r _ => hv r i j
    _ = ∑ r ∈ R, ∑ i ∈ S, ∑ j ∈ S, v r i j := by
      conv_lhs => enter [2,i]; rw [sum_comm]
      rw [sum_comm]
    _ ≤ ∑ _r ∈ R, 4*B^2/K := sum_le_sum col
    _ ≤ _ := by
      have hc : (R.card:ℝ) ≤ f.divisors.card := by exact_mod_cast card_filter_le _ _
      simp only [sum_const,nsmul_eq_mul]
      calc
        _ ≤ (f.divisors.card:ℝ)*(4*B^2/K) := mul_le_mul_of_nonneg_right hc (by positivity)
        _ = _ := by ring
