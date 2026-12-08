import Conjectures.Goldbach.B22BalancedShortFactorResidual.UniformPrimeLine

section

open Filter Finset
open scoped Classical

namespace B22BalancedDoubleMass

noncomputable section

open B22BalancedUniformPrimeLine B22BalancedExactBlocks B22BalancedSquarefreeCount
open Conjectures.Goldbach.B22BalancedShortFactorResidual_aux

def reciprocalShortMass (unmarked : ℕ → ℕ → Prop) (n i g : ℕ) : ℝ :=
  ∑ a ∈ (unmarkedShorts unmarked n i).filter (fun a => g ∣ a),
    ‖shortWeight n a‖ / (a : ℝ)

theorem reciprocalShortMass_nonneg (unmarked : ℕ → ℕ → Prop) (n i g : ℕ) :
    0 ≤ reciprocalShortMass unmarked n i g := by
  unfold reciprocalShortMass
  positivity

/-- Execute the fixed-target affine sieve on the original two short windows.
The remaining dependence on the short weights is precisely a weighted
gcd sum of their two one-sided absolute masses. -/
theorem double_unmarked_gcd_mass :
    ∃ C > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ (unmarked : ℕ → ℕ → Prop) (i : ℕ × ℕ),
      ‖doubleUnmarkedPrimeBlock unmarked n i‖ ≤
        C*(n : ℝ)*(logScale n)^(3/1000 : ℝ) *
          ∑ g ∈ n.divisors, (g : ℝ) *
            reciprocalShortMass unmarked n i.1 g * reciprocalShortMass unmarked n i.2 g := by
  obtain ⟨C,hC,hline⟩ := original_primeLine_uniform
  refine ⟨C,hC,?_⟩
  filter_upwards [hline,eventually_ge_atTop (1 : ℕ)] with n hline hn unmarked i
  let S := unmarkedShorts unmarked n i.1
  let T := unmarkedShorts unmarked n i.2
  let w (a : ℕ) := ‖shortWeight n a‖ / (a : ℝ)
  let D := C*(n : ℝ)*(logScale n)^(3/1000 : ℝ)
  have hD : 0 ≤ D := mul_nonneg (mul_nonneg hC.le (Nat.cast_nonneg _))
    (Real.rpow_nonneg (zero_le_one.trans (one_le_logScale n)) _)
  have hw (a : ℕ) : 0 ≤ w a := by dsimp [w]; positivity
  have hterm (a b : ℕ) (ha : a ∈ S) (hb : b ∈ T) :
      ‖shortWeight n a‖ * ‖shortWeight n b‖ * primeLineWeight n a b ≤
        D * ∑ g ∈ n.divisors, if g ∣ a ∧ g ∣ b then (g : ℝ)*w a*w b else 0 := by
    obtain ⟨ha₀,haU⟩ := mem_Ioc.mp (mem_filter.mp ha).1
    obtain ⟨hb₀,hbU⟩ := mem_Ioc.mp (mem_filter.mp hb).1
    have haP : 0 < a := (Nat.zero_le _).trans_lt ha₀
    have hbP : 0 < b := (Nat.zero_le _).trans_lt hb₀
    have haR : (a : ℝ) ≠ 0 := by positivity
    have hbR : (b : ℝ) ≠ 0 := by positivity
    by_cases hg : a.gcd b ∣ n
    · have hmain := hline a b haP hbP haU hbU hg
      change primeLineWeight n a b ≤
        C * ((n : ℝ)*(a.gcd b : ℝ)/((a : ℝ)*(b : ℝ)))*(Real.log (n : ℝ))^(3/1000 : ℝ) at hmain
      have hp : (Real.log (n : ℝ))^(3/1000 : ℝ) ≤ (logScale n)^(3/1000 : ℝ) :=
        Real.rpow_le_rpow (Real.log_natCast_nonneg _) (by unfold logScale; linarith) (by norm_num)
      have hgM : a.gcd b ∈ n.divisors := Nat.mem_divisors.mpr ⟨hg,by omega⟩
      have hgg : a.gcd b ∣ a ∧ a.gcd b ∣ b := ⟨Nat.gcd_dvd_left _ _,Nat.gcd_dvd_right _ _⟩
      calc
        _ ≤ ‖shortWeight n a‖ * ‖shortWeight n b‖ *
            (C * ((n : ℝ)*(a.gcd b : ℝ)/((a : ℝ)*(b : ℝ))) * (logScale n)^(3/1000 : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (hmain.trans ?_) (by positivity)
          exact mul_le_mul_of_nonneg_left hp (by positivity)
        _ = D * ((a.gcd b : ℝ)*w a*w b) := by dsimp [D,w]; field_simp
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ hD
          refine le_trans ?_ (single_le_sum
            (f := fun g : ℕ => if g ∣ a ∧ g ∣ b then (g : ℝ)*w a*w b else 0) ?_ hgM)
          · rw [ite_eq_left hgg]
          · intro g _
            split_ifs <;> positivity
    · rw [primeLine_eq_zero_of_gcd_not_dvd hg,mul_zero]
      apply mul_nonneg hD
      refine sum_nonneg fun g _ => ?_
      split_ifs <;> positivity
  calc
    _ ≤ ∑ a ∈ S, ∑ b ∈ T, ‖shortWeight n a‖ * ‖shortWeight n b‖ * primeLineWeight n a b :=
      double_unmarked_le_affine _ _ _
    _ ≤ ∑ a ∈ S, ∑ b ∈ T, D *
          ∑ g ∈ n.divisors, if g ∣ a ∧ g ∣ b then (g : ℝ)*w a*w b else 0 :=
      sum_le_sum fun a ha => sum_le_sum fun b hb => hterm a b ha hb
    _ = D * ∑ g ∈ n.divisors, ∑ a ∈ S, ∑ b ∈ T,
          if g ∣ a ∧ g ∣ b then (g : ℝ)*w a*w b else 0 := by
      simp only [← mul_sum]
      congr 1
      trans ∑ a ∈ S, ∑ g ∈ n.divisors, ∑ b ∈ T,
          if g ∣ a ∧ g ∣ b then (g : ℝ)*w a*w b else 0
      · exact sum_congr rfl fun a _ => sum_comm
      · exact sum_comm
    _ = _ := by
      congr 1
      refine sum_congr rfl fun g _ => ?_
      simp only [reciprocalShortMass, sum_filter]
      change _ = (g : ℝ) * (∑ a ∈ S, if g ∣ a then w a else 0) *
        (∑ b ∈ T, if g ∣ b then w b else 0)
      simp only [mul_sum, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
      by_cases ha : g ∣ a <;> by_cases hb : g ∣ b <;> simp [ha,hb]

theorem harmonic_multiples_le {n g : ℕ} (hg : 0 < g) :
    (∑ a ∈ (Ioc 0 n).filter (fun a => g ∣ a), (1 : ℝ)/(a : ℝ)) ≤ logScale n / (g : ℝ) := by
  rw [rescale_multiples n g hg (fun a => (1 : ℝ)/(a : ℝ))]
  have hgR : (g : ℝ) ≠ 0 := by positivity
  have he : (Ioc 0 (n/g)) = (Icc 1 (n/g)) := by
    ext j
    simp only [mem_Ioc,mem_Icc]
    omega
  rw [he]
  have hsum :
      (∑ j ∈ Icc 1 (n/g), (1 : ℝ)/((g*j : ℕ) : ℝ)) = (g : ℝ)⁻¹ * (harmonic (n/g) : ℝ) := by
    rw [harmonic_eq_sum_Icc,Rat.cast_sum,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    push_cast
    ring
  rw [hsum, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ((harmonic_le_one_add_log _).trans ?_) (by positivity)
  unfold logScale
  by_cases h : n/g = 0
  · simp only [h,Nat.cast_zero,Real.log_zero,add_zero]
    exact le_add_of_nonneg_right (Real.log_natCast_nonneg _)
  · exact add_le_add_right (Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero h)
      (by exact_mod_cast Nat.div_le_self n g)) _

theorem reciprocalShortMass_subpower :
    ∃ C > (0 : ℝ), ∀ n ≥ (1 : ℕ), ∀ (unmarked : ℕ → ℕ → Prop) (i g : ℕ), 0 < g →
      reciprocalShortMass unmarked n i g ≤ C * (n : ℝ)^(2/1000 : ℝ) / (g : ℝ) := by
  obtain ⟨C,hC,hτ⟩ := card_divisors_le_rpow (show (0 : ℝ) < 1/1000 by norm_num)
  refine ⟨1001*C,by positivity,fun n hn unmarked i g hg => ?_⟩
  let x : ℝ := n
  have hx : 1 ≤ x := by dsimp [x]; exact_mod_cast hn
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hlog : logScale n ≤ 1001*x^(1/1000 : ℝ) := by
    have h := Real.log_le_rpow_div hx₀.le (by norm_num : (0 : ℝ) < 1/1000)
    have hone := Real.one_le_rpow hx (show (0 : ℝ) ≤ 1/1000 by norm_num)
    change 1+Real.log x ≤ 1001*x^(1/1000 : ℝ)
    linarith
  have hs : (unmarkedShorts unmarked n i).filter (fun a => g ∣ a) ⊆
      (Ioc 0 n).filter (fun a => g ∣ a) := by
    intro a ha
    obtain ⟨hA,hgA⟩ := mem_filter.mp ha
    obtain ⟨ha₀,haU⟩ := mem_Ioc.mp (mem_filter.mp hA).1
    have hU : (shortUpper n : ℝ) ≤ x := (Nat.floor_le (Real.rpow_nonneg hx₀.le _)).trans
      (Real.rpow_le_self_of_one_le hx (by norm_num))
    have han : a ≤ n := haU.trans (by dsimp [x] at hU; exact_mod_cast hU)
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.zero_le _).trans_lt ha₀,han⟩,hgA⟩
  unfold reciprocalShortMass
  calc
    _ ≤ ∑ a ∈ (Ioc 0 n).filter (fun a => g ∣ a), ‖shortWeight n a‖/(a : ℝ) :=
      sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)
    _ ≤ ∑ a ∈ (Ioc 0 n).filter (fun a => g ∣ a), (C*x^(1/1000 : ℝ))*((1 : ℝ)/(a : ℝ)) := by
      refine sum_le_sum fun a ha => ?_
      obtain ⟨ha₀,han⟩ := mem_Ioc.mp (mem_filter.mp ha).1
      have h := (norm_shortWeight_le_divisors n a).trans (hτ a ha₀.ne')
      have hx' : (a : ℝ) ≤ x := by dsimp [x]; exact_mod_cast han
      have h' := h.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) hx' (by norm_num : (0 : ℝ) ≤ 1/1000)) hC.le)
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right h' (Nat.cast_nonneg _)
    _ ≤ (C*x^(1/1000 : ℝ))*(logScale n/(g : ℝ)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (harmonic_multiples_le hg) (by positivity)
    _ ≤ (C*x^(1/1000 : ℝ))*(1001*x^(1/1000 : ℝ)/(g : ℝ)) := by
      gcongr
    _ = _ := by
      rw [show (C*x^(1/1000 : ℝ))*(1001*x^(1/1000 : ℝ)/(g : ℝ)) =
          (1001*C)*(x^(1/1000 : ℝ)*x^(1/1000 : ℝ))/(g : ℝ) by ring,
        ← Real.rpow_add hx₀]
      norm_num [x]

/-- Large common factors contribute a power-saving tail even when the
unmarked restrictions are arbitrary. -/
theorem double_mass_large_gcd :
    ∃ C > (0 : ℝ), ∀ n ≥ (1 : ℕ), ∀ (unmarked : ℕ → ℕ → Prop) (i : ℕ × ℕ),
      (∑ g ∈ n.divisors.filter (fun g : ℕ => (n : ℝ)^(1/100 : ℝ) < (g : ℝ)),
        (g : ℝ) * reciprocalShortMass unmarked n i.1 g * reciprocalShortMass unmarked n i.2 g) ≤
      C*(n : ℝ)^(-1/200 : ℝ) := by
  obtain ⟨A,hA,hM⟩ := reciprocalShortMass_subpower
  obtain ⟨B,hB,hτ⟩ := card_divisors_le_rpow (show (0 : ℝ) < 1/1000 by norm_num)
  refine ⟨A^2*B,by positivity,fun n hn unmarked i => ?_⟩
  let s := n.divisors.filter (fun g : ℕ => (n : ℝ)^(1/100 : ℝ) < (g : ℝ))
  let x : ℝ := n
  let D := A*x^(2/1000 : ℝ)
  have hx : 0 < x := by dsimp [x]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hs : (s.card : ℝ) ≤ B*x^(1/1000 : ℝ) := by
    have hc : s.card ≤ n.divisors.card := card_le_card (filter_subset _ _)
    exact (by exact_mod_cast hc : (s.card : ℝ) ≤ n.divisors.card).trans (hτ n (by omega))
  calc
    _ ≤ ∑ _g ∈ s, D^2*x^(-1/100 : ℝ) := by
      refine sum_le_sum fun g hg => ?_
      have hg₀ := Nat.pos_of_mem_divisors (mem_filter.mp hg).1
      have hgR : (0 : ℝ) < g := by positivity
      have hg' : x^(1/100 : ℝ) ≤ (g : ℝ) := (mem_filter.mp hg).2.le
      have hgi : (g : ℝ)⁻¹ ≤ x^(-1/100 : ℝ) := by
        rw [show (-1/100 : ℝ) = -(1/100) by ring, Real.rpow_neg hx.le]
        exact (inv_le_inv₀ hgR (Real.rpow_pos_of_pos hx _)).2 hg'
      calc
        _ ≤ (g : ℝ)*(D/(g : ℝ))*(D/(g : ℝ)) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hM n hn unmarked i.1 g hg₀) hgR.le)
            (hM n hn unmarked i.2 g hg₀) (reciprocalShortMass_nonneg _ _ _ _) (by positivity)
        _ = D^2*(g : ℝ)⁻¹ := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hgi (sq_nonneg _)
    _ = (s.card : ℝ)*(D^2*x^(-1/100 : ℝ)) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (B*x^(1/1000 : ℝ))*(D^2*x^(-1/100 : ℝ)) :=
      mul_le_mul_of_nonneg_right hs (by positivity)
    _ = _ := by
      dsimp [D]
      rw [mul_pow, ← Real.rpow_mul_natCast hx.le]
      rw [show B*x^(1/1000 : ℝ)*(A^2*x^((2/1000 : ℝ)*((2 : ℕ) : ℝ))*x^(-1/100 : ℝ)) =
        A^2*B*(x^(1/1000 : ℝ)*(x^((2/1000 : ℝ)*2)*x^(-1/100 : ℝ))) by ring,
        ← Real.rpow_add hx, ← Real.rpow_add hx]
      norm_num [x]

end
end B22BalancedDoubleMass

end

section

open Finset ArithmeticFunction
open scoped Classical

namespace B22BalancedRoughShortPrefix

noncomputable section

open B22BalancedPrimeProduct B22BalancedSquarefreeCount B22BalancedTiltConvolution
open B22BalancedRoughTarget B22BalancedDoubleMass

theorem roughMoebius_abs_eq_squarefree {S : Finset ℕ} {w : ℕ → ℝ}
    (hw : ∀ p, 0 ≤ w p) {d : ℕ} (hd : 0 < d) :
    |roughMoebius (fun p => p ∉ S) w d| =
      squarefreeWeight (fun p => if p ∉ S then w p else 0) d := by
  rw [roughMoebius,pmul_apply,intCoe_apply,prodPrimeFactors_apply hd.ne',squarefreeWeight,abs_mul]
  have hprod : 0 ≤ ∏ p ∈ d.primeFactors, if p ∉ S then w p else 0 :=
    prod_nonneg (fun p _ => by split_ifs <;> first | exact hw p | exact le_rfl)
  rw [abs_of_nonneg hprod]
  by_cases h : Squarefree d
  · rw [ite_eq_left h,show |((ArithmeticFunction.moebius d : ℤ) : ℝ)| = 1 from
      by exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree h,one_mul]
  · simp [h,ArithmeticFunction.moebius_eq_zero_of_not_squarefree]

private theorem exp_floor_log {W : ℝ} (hW : 2 ≤ W) :
    2 ≤ ⌊Real.exp W⌋₊ ∧ W/2 ≤ Real.log (⌊Real.exp W⌋₊ : ℕ) := by
  let Z := ⌊Real.exp W⌋₊
  have hX : 3 ≤ Real.exp W := by linarith [Real.add_one_le_exp W]
  have hZ : 2 ≤ Z := Nat.le_floor (show (2 : ℝ) ≤ Real.exp W by linarith)
  have hL := Nat.lt_floor_add_one (Real.exp W)
  change Real.exp W < (Z : ℝ)+1 at hL
  have hhalf : Real.exp W/2 ≤ (Z : ℝ) := by linarith
  have hh := Real.log_le_log (show 0 < Real.exp W/2 by positivity) hhalf
  rw [Real.log_div (Real.exp_pos _).ne' (by norm_num),Real.log_exp] at hh
  have H := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  exact ⟨hZ,by linarith⟩

/-- The small rough harmonic prefixes are bounded by the actual ratio of
logarithmic endpoints, uniformly in the fixed divisor and the tilt. -/
theorem rough_prefix_absolute_bound :
    ∃ C > (0 : ℝ), ∀ W : ℝ, 2 ≤ W → ∀ c D : ℕ, ∀ w : ℕ → ℝ,
      (∀ p, 0 ≤ w p) → (∀ p, w p ≤ 1) →
      |∑ d ∈ Ioc 0 D, roughMoebius (fun p => p ∉ forbiddenPrimes W c) w d/(d : ℝ)| ≤
      C*(1+Real.log (D : ℝ)/W) := by
  obtain ⟨M,hM,hProd⟩ := prime_interval_tilt_product
  refine ⟨2*Real.exp M,by positivity,fun W hW c D w hw hw' => ?_⟩
  let f (p : ℕ) : ℝ := if p ∉ forbiddenPrimes W c then w p else 0
  let Z := ⌊Real.exp W⌋₊
  let Y := max Z D
  let P₀ := (Ioc 0 D).filter Nat.Prime
  let P := (Ioc 0 Y).filter Nat.Prime
  let I := intervalPrimes Z Y
  have hf (p : ℕ) : 0 ≤ f p := by dsimp [f]; split_ifs <;> first | exact hw p | exact le_rfl
  have hf' (p : ℕ) : f p ≤ 1 := by dsimp [f]; split_ifs <;> first | exact hw' p | norm_num
  obtain ⟨hZ,hlog⟩ := exp_floor_log hW
  have hW₀ : 0 < W := by linarith
  have hZlog : 0 < Real.log (Z : ℝ) := (show 0 < W/2 by positivity).trans_le hlog
  have hDlog := Real.log_natCast_nonneg D
  have hYlog := Real.log_natCast_nonneg Y
  have hY : Z ≤ Y := le_max_left _ _
  have hP₀ : P₀ ⊆ P := by
    intro p hp
    obtain ⟨hpI,hpP⟩ := mem_filter.mp hp
    obtain ⟨hp₀,hpD⟩ := mem_Ioc.mp hpI
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp₀,hpD.trans (le_max_right _ _)⟩,hpP⟩
  have hI : I ⊆ P := by
    intro p hp
    change p ∈ (Ioc Z Y).filter Nat.Prime at hp
    obtain ⟨hpI,hpP⟩ := mem_filter.mp hp
    obtain ⟨hp₀,hpY⟩ := mem_Ioc.mp hpI
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.zero_le _).trans_lt hp₀,hpY⟩,hpP⟩
  have hEq : (∏ p ∈ I, (1+f p/(p : ℝ))) = ∏ p ∈ P, (1+f p/(p : ℝ)) := by
    refine prod_subset hI fun p hp hpI => ?_
    obtain ⟨hpM,hpP⟩ := mem_filter.mp hp
    have hpZ : p ≤ Z := by
      by_contra! h
      exact hpI (mem_filter.mpr ⟨mem_Ioc.mpr ⟨h,(mem_Ioc.mp hpM).2⟩,hpP⟩)
    have hforbid : p ∈ forbiddenPrimes W c :=
      mem_union.mpr (Or.inl (ErdosStraus.PrimeEstimates.Mertens.mem_primesUpTo.mpr ⟨hpP,hpZ⟩))
    simp [f,hforbid]
  have hratio : Real.log (Y : ℝ)/Real.log (Z : ℝ) ≤ 2*(1+Real.log (D : ℝ)/W) := by
    rcases le_total D Z with h | h
    · have he : Y=Z := max_eq_left h
      rw [he,div_self hZlog.ne']
      linarith [div_nonneg hDlog hW₀.le]
    · have he : Y=D := max_eq_right h
      rw [he]
      calc
        _ ≤ Real.log (D : ℝ)/(W/2) := div_le_div_of_nonneg_left hDlog (by positivity) hlog
        _ = 2*(Real.log (D : ℝ)/W) := by ring
        _ ≤ _ := by linarith
  calc
    _ ≤ ∑ d ∈ Ioc 0 D, |roughMoebius (fun p => p ∉ forbiddenPrimes W c) w d/(d : ℝ)| :=
      abs_sum_le_sum_abs _ _
    _ = ∑ d ∈ Ioc 0 D, squarefreeWeight f d/(d : ℝ) := by
      refine sum_congr rfl fun d hd => ?_
      rw [abs_div,abs_of_nonneg (show (0 : ℝ) ≤ d from Nat.cast_nonneg _),roughMoebius_abs_eq_squarefree hw (mem_Ioc.mp hd).1]
    _ ≤ ∏ p ∈ P₀, (1+f p/(p : ℝ)) := squarefree_harmonic_euler hf D
    _ ≤ ∏ p ∈ P, (1+f p/(p : ℝ)) := prod_le_prod_of_subset_of_one_le₀ hP₀
      (fun p _ => add_nonneg zero_le_one (div_nonneg (hf p) (Nat.cast_nonneg _)))
      (fun p _ _ => le_add_of_nonneg_right (div_nonneg (hf p) (Nat.cast_nonneg _)))
    _ = ∏ p ∈ I, (1+f p/(p : ℝ)) := hEq.symm
    _ ≤ ∏ p ∈ I, (1+1/(p : ℝ)) :=
      prod_le_prod₀ (fun p _ => add_nonneg zero_le_one (div_nonneg (hf p) (Nat.cast_nonneg _)))
        (fun p _ => add_le_add le_rfl (div_le_div_of_nonneg_right (hf' p) (Nat.cast_nonneg _)))
    _ ≤ Real.exp M*(Real.log (Y : ℝ)/Real.log (Z : ℝ)) := by
      simpa only [mul_one,Real.rpow_one] using hProd Z Y hZ hY 1 zero_le_one
    _ ≤ Real.exp M*(2*(1+Real.log (D : ℝ)/W)) := mul_le_mul_of_nonneg_left hratio (Real.exp_nonneg _)
    _ = _ := by ring

end
end B22BalancedRoughShortPrefix

end

section

open Finset ArithmeticFunction
open scoped Classical

namespace B22BalancedTiltCorrectionBand

noncomputable section

open B22BalancedDoubleMass B22BalancedTiltConvolution B22BalancedRoughLogBands
open B22BalancedSquarefreeCount B22BalancedRoughTarget
open Conjectures.Goldbach.B22BalancedShortFactorResidual_aux

theorem correction_bounds {S : Finset ℕ} {w : ℕ → ℝ}
    (hw : ∀ p, 0 ≤ w p ∧ w p ≤ 1) {d : ℕ} (hd : 0 < d) :
    0 ≤ tiltCorrection (fun p => p ∉ S) w d ∧ tiltCorrection (fun p => p ∉ S) w d ≤ 1 := by
  rw [tiltCorrection,prodPrimeFactors_apply hd.ne']
  have h (p : ℕ) : 0 ≤ (if p ∉ S then 1-w p else 0) ∧ (if p ∉ S then 1-w p else 0) ≤ 1 := by
    by_cases hp : p ∈ S
    · simp [hp]
    · exact ⟨by simp [hp,(hw p).2],by simp [hp,(hw p).1]⟩
  exact ⟨prod_nonneg (fun p _ => (h p).1),
    (prod_le_prod₀ (fun p _ => (h p).1) (fun p _ => (h p).2)).trans_eq prod_const_one⟩

/-- The total harmonic correction costs just the elementary harmonic sum,
irrespective of the number of primes in its support. -/
theorem tiltCorrection_harmonic_le {S : Finset ℕ} {w : ℕ → ℝ}
    (hw : ∀ p, 0 ≤ w p ∧ w p ≤ 1) (J : ℕ) :
    (∑ d ∈ Ioc 0 J, tiltCorrection (fun p => p ∉ S) w d/(d : ℝ)) ≤ logScale J := by
  refine le_trans ?_ (show (∑ d ∈ Ioc 0 J, (1 : ℝ)/(d : ℝ)) ≤ logScale J by
    simpa using harmonic_multiples_le (n := J) (g := 1) (by decide))
  exact sum_le_sum fun d hd => div_le_div_of_nonneg_right
    (correction_bounds hw (mem_Ioc.mp hd).1).2 (Nat.cast_nonneg _)

private theorem tiltCorrection_vanishes_of_forbidden {S : Finset ℕ} {w : ℕ → ℝ}
    {p d : ℕ} (hp : p.Prime) (hpS : p ∈ S) (hpD : p ∣ d) (hd : d ≠ 0) :
    tiltCorrection (fun p => p ∉ S) w d = 0 := by
  rw [tiltCorrection,prodPrimeFactors_apply hd]
  exact prod_eq_zero (Nat.mem_primeFactors.mpr ⟨hp,hpD,hd⟩) (ite_eq_right (not_not_intro hpS))

/-- Prime powers in the positive correction convolution cost the reciprocal
square tail above the original smooth cutoff. -/
theorem tiltCorrection_nonsquarefree_bound (S : Finset ℕ) (Z J : ℕ) (hZ : 0 < Z)
    (hS : ∀ p ≤ Z, p.Prime → p ∈ S)
    {w : ℕ → ℝ} (hw : ∀ p, 0 ≤ w p ∧ w p ≤ 1) :
    (∑ d ∈ (Ioc 0 J).filter (fun d => ¬Squarefree d),
      tiltCorrection (fun p => p ∉ S) w d/(d : ℝ)) ≤ logScale J/(Z : ℝ) := by
  let A := Ioc 0 J
  let P := Ioc Z J
  let h := tiltCorrection (fun p => p ∉ S) w
  have hn (d : ℕ) (hd : d ∈ A) (hsq : ¬Squarefree d) :
      h d/(d : ℝ) ≤ ∑ p ∈ P, if p*p ∣ d then (1 : ℝ)/(d : ℝ) else 0 := by
    have hd₀ := (mem_Ioc.mp hd).1
    have hD := (mem_Ioc.mp hd).2
    obtain ⟨p,hp,hdiv⟩ : ∃ p, p.Prime ∧ p*p ∣ d := by
      simpa only [Nat.squarefree_iff_prime_squarefree,not_forall,not_imp,not_not,exists_prop] using hsq
    by_cases hpZ : p ≤ Z
    · have he : h d=0 := tiltCorrection_vanishes_of_forbidden hp (hS p hpZ hp)
        ((dvd_mul_right _ _).trans hdiv) hd₀.ne'
      rw [he,zero_div]
      exact sum_nonneg fun _ _ => by split_ifs <;> positivity
    · have hpD : p ≤ J := (Nat.le_of_dvd hd₀ ((dvd_mul_right _ _).trans hdiv)).trans hD
      have hpP : p ∈ P := mem_Ioc.mpr ⟨not_le.mp hpZ,hpD⟩
      refine (div_le_div_of_nonneg_right (correction_bounds hw hd₀).2 (Nat.cast_nonneg _)).trans ?_
      have hterm : (if p*p ∣ d then (1 : ℝ)/(d : ℝ) else 0) = 1/(d : ℝ) := ite_eq_left hdiv
      have hm := single_le_sum (f := fun p : ℕ => if p*p ∣ d then (1 : ℝ)/(d : ℝ) else 0)
        (fun _ _ => by split_ifs <;> positivity) hpP
      exact hterm.symm.le.trans hm
  have hE {p : ℕ} (hp : p ∈ P) :
      (∑ d ∈ A, if p*p ∣ d then (1 : ℝ)/(d : ℝ) else 0) ≤ logScale J*((p : ℝ)^2)⁻¹ := by
    rw [← sum_filter]
    have hp₀ : 0 < p := (Nat.zero_le _).trans_lt (mem_Ioc.mp hp).1
    simpa only [div_eq_mul_inv,Nat.cast_mul,pow_two] using
      harmonic_multiples_le (n := J) (g := p*p) (Nat.mul_pos hp₀ hp₀)
  have hsq : (∑ p ∈ P, ((p : ℝ)^2)⁻¹) ≤ (Z : ℝ)⁻¹ := by
    by_cases hZJ : Z ≤ J
    · exact (sum_Ioc_inv_sq_le_sub (α := ℝ) hZ.ne' hZJ).trans (sub_le_self _ (by positivity))
    · dsimp [P]
      rw [Ioc_eq_empty_of_le (not_le.mp hZJ).le,sum_empty]
      positivity
  calc
    _ ≤ ∑ d ∈ A, ∑ p ∈ P, if p*p ∣ d then (1 : ℝ)/(d : ℝ) else 0 := by
      refine (sum_le_sum fun d hd => hn d (mem_filter.mp hd).1 (mem_filter.mp hd).2).trans
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun d _ _ => sum_nonneg (fun _ _ => by split_ifs <;> positivity)))
    _ ≤ ∑ p ∈ P, logScale J*((p : ℝ)^2)⁻¹ := by
      rw [sum_comm]
      exact sum_le_sum fun p hp => hE hp
    _ ≤ _ := by
      rw [← mul_sum,div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hsq (zero_le_one.trans (one_le_logScale J))

/-- The short logarithmic band of the actual positive correction factor,
including the nonsquarefree contribution. -/
theorem tiltCorrection_log_band {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    ∃ C > (0 : ℝ), ∀ (Z J : ℕ), 2 ≤ Z → ∀ V : ℝ, Real.log (Z : ℝ) ≤ V →
      V ≤ Real.log (J : ℝ) → ∀ (S : Finset ℕ), (∀ p ≤ Z, p.Prime → p ∈ S) →
      ∀ w : ℕ → ℝ, (∀ p, u ≤ w p ∧ w p ≤ 1) →
      (∑ b ∈ (Ioc 0 J).filter (fun b : ℕ => V ≤ Real.log (b : ℝ)),
        tiltCorrection (fun p => p ∉ S) w b/(b : ℝ)) ≤
        ((Real.log (J : ℝ)-V)/Real.log 2+2) *
          (C/Real.log (Z : ℝ)*(V/Real.log (Z : ℝ))^(-u)) + logScale J/(Z : ℝ) := by
  obtain ⟨C,hC,hBand⟩ := squarefree_log_band_decay hu hu'
  refine ⟨C,hC,fun Z J hZ V hV hVJ S hS w hw => ?_⟩
  let A := (Ioc 0 J).filter (fun b : ℕ => V ≤ Real.log (b : ℝ))
  let f (p : ℕ) := if p ∉ S then 1-w p else 0
  let g := tiltCorrection (fun p => p ∉ S) w
  have hw₀ (p : ℕ) : 0 ≤ w p ∧ w p ≤ 1 := ⟨hu.trans (hw p).1,(hw p).2⟩
  have hf (p : ℕ) : 0 ≤ f p := by
    by_cases hp : p ∈ S <;> simp [f,hp,(hw p).2]
  have hf' (p : ℕ) : f p ≤ 1-u := by
    by_cases hp : p ∈ S
    · simpa [f,hp] using sub_nonneg.mpr hu'
    · simp only [f,ite_eq_left hp]
      linarith [(hw p).1]
  let f' (p : ℕ) := if p ≤ Z then 0 else f p
  have hp' (p : ℕ) (hp : p.Prime) : f' p=f p := by
    by_cases h : p ≤ Z
    · simp [f',f,h,hS p h hp]
    · simp [f',h]
  have hfEq (b : ℕ) : squarefreeWeight f' b=squarefreeWeight f b := by
    unfold squarefreeWeight
    split_ifs
    · exact prod_congr rfl fun p hp => hp' p (Nat.prime_of_mem_primeFactors hp)
    · rfl
  have hfac (d : ℕ) (hd : 0 < d) :
      g d = squarefreeWeight f' d + if Squarefree d then 0 else g d := by
    rw [hfEq,squarefreeWeight]
    by_cases hs : Squarefree d
    · rw [ite_eq_left hs,ite_eq_left hs,add_zero]
      exact prodPrimeFactors_apply hd.ne'
    · simp [hs]
  have hpart :
      (∑ b ∈ A, g b/(b : ℝ)) =
        (∑ b ∈ A, squarefreeWeight f' b/(b : ℝ)) +
        (∑ b ∈ A.filter (fun b => ¬Squarefree b), g b/(b : ℝ)) := by
    rw [show (∑ b ∈ A.filter (fun b => ¬Squarefree b), g b/(b : ℝ)) =
        ∑ b ∈ A, if ¬Squarefree b then g b/(b : ℝ) else 0 from sum_filter (fun b : ℕ => ¬Squarefree b) (fun b => g b/(b : ℝ))]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun b hb => ?_
    by_cases h : Squarefree b
    · have heq := hfac b (mem_Ioc.mp (mem_filter.mp hb).1).1
      rw [ite_eq_left h,add_zero] at heq
      rw [ite_eq_right (not_not_intro h),add_zero,heq]
    · have hc : squarefreeWeight f' b = 0 := by simp [squarefreeWeight,h]
      simp [h,hc]
  rw [hpart]
  apply add_le_add
  · exact hBand Z J hZ V hV hVJ f'
      (fun p => by dsimp [f']; split_ifs; exact le_rfl; exact hf p)
      (fun p => by dsimp [f']; split_ifs; linarith; exact hf' p)
      (fun p hp => ite_eq_left hp)
  · refine (sum_le_sum_of_subset_of_nonneg
      (filter_subset_filter _ (filter_subset _ _)) (fun d hd _ => ?_)).trans
      (tiltCorrection_nonsquarefree_bound S Z J (by omega) hS hw₀)
    exact div_nonneg (correction_bounds hw₀ (mem_Ioc.mp (mem_filter.mp hd).1).1).1 (Nat.cast_nonneg _)

end
end B22BalancedTiltCorrectionBand

end

section

open Finset Filter
open scoped Classical

namespace B22BalancedTiltedPrefix

noncomputable section

open B22BalancedRoughTarget B22BalancedLongRoughPrefix B22BalancedRoughShortPrefix
open B22BalancedTiltConvolution B22BalancedTiltCorrectionBand
open Conjectures.Goldbach.B22BalancedShortFactorResidual_aux

set_option maxHeartbeats 1800000 in
private theorem floor_quotient_long {J b : ℕ} (hJ : 0 < J) (hb : 0 < b) {X : ℝ}
    (hX : 1 ≤ X) (hl : Real.log (b : ℝ) < Real.log (J : ℝ)-2*X) :
    Real.exp X ≤ ((J/b : ℕ) : ℝ) := by
  have hbr : (0 : ℝ) < b := by positivity
  have hJr : (0 : ℝ) < J := by positivity
  have hlog : 2*X < Real.log ((J : ℝ)/(b : ℝ)) := by
    rw [Real.log_div hJr.ne' hbr.ne']
    linarith
  have hrat : (Real.exp X)^2 < (J : ℝ)/(b : ℝ) := by
    have h := Real.exp_lt_exp.mpr hlog
    rw [Real.exp_log (div_pos hJr hbr),show 2*X=X+X by ring,Real.exp_add,← pow_two] at h
    exact h
  have hx : 2 ≤ Real.exp X := by linarith [Real.add_one_le_exp X]
  have hmod : (((Nat.mod J b) : ℕ) : ℝ) < b := by exact_mod_cast Nat.mod_lt J hb
  have he : (b : ℝ)*((J/b : ℕ) : ℝ)+(((Nat.mod J b) : ℕ) : ℝ) = J := by exact_mod_cast Nat.div_add_mod J b
  have hfloor : (J : ℝ)/(b : ℝ) < ((J/b : ℕ) : ℝ)+1 :=
    (div_lt_iff₀ hbr).mpr (by nlinarith)
  nlinarith [mul_nonneg (show 0 ≤ Real.exp X-2 by linarith) (Real.exp_nonneg X)]

set_option maxHeartbeats 1800000 in
private theorem log_quotient_short {J b : ℕ} (hb : 0 < b) (hbJ : b ≤ J) {L : ℝ}
    (hbL : Real.log (J : ℝ)-L ≤ Real.log (b : ℝ)) :
    Real.log ((J/b : ℕ) : ℝ) ≤ L := by
  have hbr : (0 : ℝ) < b := by positivity
  have hJ : (0 : ℝ) < J := by exact_mod_cast hb.trans_le hbJ
  have hQ : (0 : ℝ) < (J/b : ℕ) := by exact_mod_cast Nat.div_pos hbJ hb
  have hQ' : ((J/b : ℕ) : ℝ) ≤ (J : ℝ)/(b : ℝ) :=
    (le_div_iff₀ hbr).mpr (by exact_mod_cast Nat.div_mul_le_self J b)
  have he := Real.log_le_log hQ hQ'
  rw [Real.log_div hJ.ne' hbr.ne'] at he
  linarith

set_option maxHeartbeats 1800000 in
theorem exp_floor_bounds {W : ℝ} (hW : 2 ≤ W) :
    let Z := ⌊Real.exp W⌋₊
    2 ≤ Z ∧ Real.exp W/2 ≤ (Z : ℝ) ∧ W/2 ≤ Real.log (Z : ℝ) ∧ Real.log (Z : ℝ) ≤ W := by
  intro Z
  have hX : 3 ≤ Real.exp W := by linarith [Real.add_one_le_exp W]
  have hZ : 2 ≤ Z := Nat.le_floor (show (2 : ℝ) ≤ Real.exp W by linarith)
  have hL := Nat.lt_floor_add_one (Real.exp W)
  change Real.exp W < (Z : ℝ)+1 at hL
  have hhalf : Real.exp W/2 ≤ (Z : ℝ) := by linarith
  have hh := Real.log_le_log (show 0 < Real.exp W/2 by positivity) hhalf
  rw [Real.log_div (Real.exp_pos _).ne' (by norm_num),Real.log_exp] at hh
  have H := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  have hZ₀ : (0 : ℝ) < Z := by exact_mod_cast (show 0 < Z by omega)
  have hhi := Real.log_le_log hZ₀ (show (Z : ℝ) ≤ Real.exp W from Nat.floor_le (Real.exp_nonneg _))
  rw [Real.log_exp] at hhi
  exact ⟨hZ,hhalf,by linarith,hhi⟩

set_option maxHeartbeats 1800000 in
/-- A long part of the numerical Rankin choice. The smooth-prime cutoff is
already larger than two log powers throughout the allowed W window. -/
private theorem floor_exp_dominates_log_power {α : ℝ} (hα : 0 < α) :
    ∀ᶠ L : ℝ in atTop, ∀ W : ℝ, L^α ≤ W → L^2 ≤ Real.exp W/2 := by
  have h := ((isLittleO_rpow_exp_atTop (2/α)).comp_tendsto (tendsto_rpow_atTop hα)).bound
    (by norm_num : (0 : ℝ) < 1/2)
  filter_upwards [h,eventually_gt_atTop (0 : ℝ)] with L h hL W hW
  change ‖(L^α)^(2/α)‖ ≤ (1/2 : ℝ)*‖Real.exp (L^α)‖ at h
  rw [← Real.rpow_mul hL.le,show α*(2/α)=2 by field_simp,
    Real.rpow_two,Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg (Real.exp_nonneg _)] at h
  exact (by linarith : L^2 ≤ Real.exp (L^α)/2).trans
    (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hW) (by norm_num))

set_option maxHeartbeats 1800000 in
/-- The tilted harmonic initial interval in the squarefree diagonal, with the actual
moving set of forbidden primes and a fixed inverse-power saving in its log
length. -/
theorem tilted_rough_prefix_bound {α σ u : ℝ} (hα : 0 < α) (hσ : 0 < σ) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    ∃ C > (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ W : ℝ, L^α ≤ W → W ≤ L →
      ∀ c J : ℕ, 0 < c → Real.log (c : ℝ) ≤ L → 0 < J → Real.log (J : ℝ) ≤ L →
      ∀ w : ℕ → ℝ, (∀ p, u ≤ w p ∧ w p ≤ 1) →
      |∑ j ∈ Ioc 0 J, roughMoebius (fun p => p ∉ forbiddenPrimes W c) w j/(j : ℝ)| ≤
        C * L^(2*σ) * (1+Real.log (J : ℝ)/W)^(-u) := by
  obtain ⟨C,hC,hAbs⟩ := rough_prefix_absolute_bound
  obtain ⟨D,hD,hBand⟩ := tiltCorrection_log_band hu hu'
  let T := 2/Real.log 2+2
  let A := 8*D*T
  let K := 25*C+4+3*C*(A+4)
  have hT : 0 < T := by dsimp [T]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K,hK,?_⟩
  have hLong := ordinary_rough_long_prefix_log_saving hα hσ (show (0 : ℝ) < 10 by norm_num)
  have hW2 := (tendsto_rpow_atTop hα).eventually (eventually_ge_atTop (2 : ℝ))
  filter_upwards [hLong,hW2,floor_exp_dominates_log_power hα,eventually_ge_atTop (1 : ℝ)] with
    L hLong hW2 hWlarge hL W hLW hWL c J hc hcL hJ hJL w hw
  let Z := ⌊Real.exp W⌋₊
  let S := forbiddenPrimes W c
  let R := 1+Real.log (J : ℝ)/W
  let G := L^(2*σ)*R^(-u)
  have hW : 2 ≤ W := hW2.trans hLW
  have hW₀ : 0 < W := by linarith
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hLσ : 1 ≤ L^σ := Real.one_le_rpow hL hσ.le
  have hLσ₀ : 0 < L^σ := zero_lt_one.trans_le hLσ
  have hG : 0 ≤ G := by dsimp [G,R]; positivity
  have hR : 1 ≤ R := le_add_of_nonneg_right (div_nonneg (Real.log_natCast_nonneg J) hW₀.le)
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hRupper : R ≤ 2*L := by
    have h := (div_le_one hW₀).mpr (show (1 : ℝ) ≤ W by linarith)
    have hrat : Real.log (J : ℝ)/W ≤ L :=
      ((div_le_div_of_nonneg_right hJL hW₀.le).trans (by rw [div_eq_mul_one_div]; exact mul_le_of_le_one_right hL₀.le h))
    dsimp [R]; linarith
  have hJlog₀ := Real.log_natCast_nonneg J
  have hRinv : (1 : ℝ)/(2*L) ≤ R^(-u) := by
    calc
      _ ≤ 1/R := one_div_le_one_div_of_le hR₀ hRupper
      _ = R^(-1 : ℝ) := by rw [one_div,Real.rpow_neg_one]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hR (by linarith)
  have hWgt : (1 : ℝ) ≤ W := by linarith
  obtain ⟨hZ,hZlarge,hZlog,hZup⟩ := exp_floor_bounds hW
  have hZ2 : L^2 ≤ (Z : ℝ) := (hWlarge W hLW).trans hZlarge
  have hZlog₀ : 0 < Real.log (Z : ℝ) := (show 0 < W/2 by positivity).trans_le hZlog
  have hZp (p : ℕ) (hpZ : p ≤ Z) (hp : p.Prime) : p ∈ S :=
    mem_union.mpr (Or.inl (ErdosStraus.PrimeEstimates.Mertens.mem_primesUpTo.mpr ⟨hp,hpZ⟩))
  have hw₀ (p : ℕ) : 0 ≤ w p := hu.trans (hw p).1
  have hw₁ (p : ℕ) : w p ≤ 1 := (hw p).2
  have hL2 : L^σ ≤ L^(2*σ) := Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have hG1 : R^(-u) ≤ G :=
    le_mul_of_one_le_left (Real.rpow_nonneg hR₀.le _) (Real.one_le_rpow hL (by positivity))
  by_cases hJsmall : Real.log (J : ℝ) ≤ 4*W*L^σ
  · have hRa : R ≤ 5*L^σ := by
      have h := (div_le_iff₀ hW₀).mpr (show Real.log (J : ℝ) ≤ (4*L^σ)*W by nlinarith)
      dsimp [R]
      linarith
    have hR2 : R^(1+u) ≤ (25 : ℝ)*L^(2*σ) := by
      calc
        _ ≤ R^(2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hR (by linarith)
        _ = R^2 := Real.rpow_two R
        _ ≤ (5*L^σ)^2 := pow_le_pow_left₀ hR₀.le hRa 2
        _ = _ := by rw [mul_pow,← Real.rpow_mul_natCast hL₀.le]; ring
    have hR' : R ≤ 25*G := by
      have hh := mul_le_mul_of_nonneg_right hR2 (Real.rpow_nonneg hR₀.le (-u))
      rw [← Real.rpow_add hR₀, show 1+u+-u=1 by ring,Real.rpow_one] at hh
      exact hh.trans_eq (by dsimp [G]; ring)
    refine (hAbs W hW c J w hw₀ hw₁).trans ?_
    change C*R ≤ K*L^(2*σ)*R^(-u)
    rw [mul_assoc K]
    calc
      _ ≤ C*(25*G) := mul_le_mul_of_nonneg_left hR' hC.le
      _ = (25*C)*G := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (show 25*C ≤ K by
        have hp : 0 ≤ 3*C*(A+4) := by positivity
        dsimp only [K]
        linarith) hG
  · let V := Real.log (J : ℝ)-2*W*L^σ
    have hJ' := not_le.mp hJsmall
    have hV : Real.log (Z : ℝ) ≤ V := by
      dsimp [V]
      nlinarith [mul_le_mul_of_nonneg_left hLσ (show (0 : ℝ) ≤ W by positivity)]
    have hVJ : V ≤ Real.log (J : ℝ) := sub_le_self _ (by positivity)
    let h := tiltCorrection (fun p => p ∉ S) w
    let U (b : ℕ) : ℝ := ∑ d ∈ Ioc 0 (J/b),
      roughMoebius (fun p => p ∉ S) (fun _ => 1) d/(d : ℝ)
    let B := (Ioc 0 J).filter (fun b : ℕ => V ≤ Real.log (b : ℝ))
    have hpos (b : ℕ) (hb : b ∈ Ioc 0 J) : 0 ≤ h b/(b : ℝ) :=
      div_nonneg ((correction_bounds (fun p => ⟨hw₀ p, hw₁ p⟩) (mem_Ioc.mp hb).1).1) (Nat.cast_nonneg _)
    have hnear (b : ℕ) (hb : b ∈ Ioc 0 J) (hb' : V ≤ Real.log (b : ℝ)) : |U b| ≤ 3*C*L^σ := by
      have hu' := log_quotient_short (mem_Ioc.mp hb).1 (mem_Ioc.mp hb).2 hb'
      have H := hAbs W hW c (J/b) (fun _ => 1) (fun _ => zero_le_one) (fun _ => le_rfl)
      refine H.trans ?_
      have hRat : Real.log ((J/b : ℕ) : ℝ)/W ≤ 2*L^σ := by
        apply (div_le_iff₀ hW₀).mpr
        linarith
      nlinarith [mul_le_mul_of_nonneg_left hRat hC.le]
    have hfar (b : ℕ) (hb : b ∈ Ioc 0 J) (hb' : ¬V ≤ Real.log (b : ℝ)) : |U b| ≤ L^(-10 : ℝ) := by
      have hb₀ := (mem_Ioc.mp hb).1
      have hX : 1 ≤ W*L^σ := one_le_mul_of_one_le_of_one_le hWgt hLσ
      have hbLog : Real.log (b : ℝ) < Real.log (J : ℝ)-2*(W*L^σ) := by
        have ht := not_le.mp hb'
        dsimp [V] at ht
        linarith
      have hQ := floor_quotient_long hJ hb₀ hX hbLog
      exact hLong W hLW hWL c hc hcL (J/b) hQ
    have hMass : (∑ b ∈ Ioc 0 J, h b/(b : ℝ)) ≤ 2*L :=
      (tiltCorrection_harmonic_le (S := S) (fun p => ⟨hw₀ p,hw₁ p⟩) J).trans
        (by unfold logScale; linarith)
    have hNearMass : (∑ b ∈ B, h b/(b : ℝ)) ≤ (A+4)*L^σ*R^(-u) := by
      have hB := hBand Z J hZ V hV hVJ S hZp w hw
      have hWidth : (Real.log (J : ℝ)-V)/Real.log 2 + 2 ≤ T*W*L^σ := by
        have hWσ : 1 ≤ W*L^σ := one_le_mul_of_one_le_of_one_le hWgt hLσ
        calc
          _ = (2/Real.log 2)*(W*L^σ)+2 := by dsimp [V]; ring
          _ ≤ _ := by dsimp [T]; linarith
      have hLogZ' : 1/Real.log (Z : ℝ) ≤ 2/W :=
        (one_div_le_one_div_of_le (by positivity : 0 < W/2) hZlog).trans_eq (by ring)
      have hComp : R/4 ≤ V/Real.log (Z : ℝ) := by
        have hv₀ : 0 ≤ V := hZlog₀.le.trans hV
        have hX : Real.log (J : ℝ)/2 ≤ V := by dsimp [V]; linarith
        have hLX : W ≤ Real.log (J : ℝ) := by
          nlinarith [mul_le_mul_of_nonneg_left hLσ (show (0 : ℝ) ≤ W by positivity)]
        calc
          _ ≤ (Real.log (J : ℝ)/2)/W := by
            change (1+Real.log (J : ℝ)/W)/4 ≤ _
            rw [show (Real.log (J : ℝ)/2)/W = (Real.log (J : ℝ)/W)/2 by ring]
            have hh : 1 ≤ Real.log (J : ℝ)/W := (le_div_iff₀ hW₀).mpr (by simpa using hLX)
            linarith
          _ ≤ V/W := div_le_div_of_nonneg_right hX hW₀.le
          _ ≤ _ := div_le_div_of_nonneg_left hv₀ hZlog₀ hZup
      have hPow : (V/Real.log (Z : ℝ))^(-u) ≤ 4*R^(-u) := by
        refine (Real.rpow_le_rpow_of_nonpos (by positivity : 0 < R/4) hComp (by linarith)).trans ?_
        rw [Real.div_rpow hR₀.le (by norm_num),Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4),div_inv_eq_mul,mul_comm]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_self_of_one_le (by norm_num) hu') (by positivity)
      have hTail : logScale J/(Z : ℝ) ≤ 4*L^σ*R^(-u) := by
        calc
          _ ≤ (2*L)/(L^2) := by
            have h0 : logScale J ≤ 2*L := by unfold logScale; linarith
            exact (div_le_div_of_nonneg_right h0 (by positivity)).trans
              (div_le_div_of_nonneg_left (by positivity) (by positivity) hZ2)
          _ = 4*(1/(2*L)) := by field_simp <;> norm_num
          _ ≤ 4*R^(-u) := mul_le_mul_of_nonneg_left hRinv (by norm_num)
          _ ≤ _ := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hLσ) (by norm_num)
      calc
        _ ≤ ((Real.log (J : ℝ)-V)/Real.log 2+2) *
            (D/Real.log (Z : ℝ)*(V/Real.log (Z : ℝ))^(-u)) + logScale J/(Z : ℝ) := hB
        _ ≤ (T*W*L^σ)*(D*(2/W)*(4*R^(-u))) + 4*L^σ*R^(-u) := by
          apply add_le_add _ hTail
          rw [div_eq_mul_one_div D]
          have hp : 0 ≤ (V/Real.log (Z : ℝ))^(-u) :=
            Real.rpow_nonneg (div_nonneg (hZlog₀.le.trans hV) hZlog₀.le) _
          exact mul_le_mul hWidth (mul_le_mul (mul_le_mul_of_nonneg_left hLogZ' hD.le)
            hPow hp (by positivity)) (by positivity) (by positivity)
        _ = _ := by dsimp [A]; field_simp; ring
    have hproduct : |∑ j ∈ Ioc 0 J, roughMoebius (fun p => p ∉ S) w j/(j : ℝ)| ≤
        L^(-10 : ℝ)*(∑ b ∈ Ioc 0 J, h b/(b : ℝ)) + (3*C*L^σ)*∑ b ∈ B, h b/(b : ℝ) := by
      rw [tilted_harmonic_sum (fun p => p ∉ S) w J]
      change |∑ b ∈ Ioc 0 J, h b/(b : ℝ)*U b| ≤ _
      refine (abs_sum_le_sum_abs _ _).trans ?_
      rw [mul_sum,mul_sum,sum_filter,← sum_add_distrib]
      refine sum_le_sum fun b hb => ?_
      rw [abs_mul,abs_of_nonneg (hpos b hb)]
      by_cases h : V ≤ Real.log (b : ℝ)
      · rw [ite_eq_left h]
        have ht := mul_le_mul_of_nonneg_left (hnear b hb h) (hpos b hb)
        have hx := mul_nonneg (hpos b hb) (show 0 ≤ L^(-10 : ℝ) by positivity)
        linear_combination (norm := ring_nf <;> exact le_rfl) ht + hx
      · rw [ite_eq_right h,add_zero]
        convert mul_le_mul_of_nonneg_left (hfar b hb h) (hpos b hb) using 1
        ring
    have hpay : L^(-10 : ℝ)*(2*L) ≤ 4*G := by
      have hh : L^(-10 : ℝ)*L = L^(-9 : ℝ) := by
        calc
          _ = L^(-10 : ℝ)*L^(1 : ℝ) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add hL₀]; norm_num
      calc
        _ = 2*L^(-9 : ℝ) := by rw [show L^(-10 : ℝ)*(2*L) = 2*(L^(-10 : ℝ)*L) by ring,hh]
        _ ≤ 2*L^(-1 : ℝ) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hL (by norm_num)) (by norm_num)
        _ = 4*(1/(2*L)) := by rw [Real.rpow_neg_one]; field_simp <;> norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_left (hRinv.trans hG1) (by norm_num)
    have hNu : L^σ*L^σ = L^(2*σ) := by rw [← Real.rpow_add hL₀]; congr 1; ring
    calc
      _ ≤ _ := hproduct
      _ ≤ L^(-10 : ℝ)*(2*L) + (3*C*L^σ)*((A+4)*L^σ*R^(-u)) :=
        (add_le_add) (mul_le_mul_of_nonneg_left hMass (by positivity)) (mul_le_mul_of_nonneg_left hNearMass (by positivity))
      _ ≤ 4*G + (3*C*(A+4))*G := by
        apply add_le_add hpay
        rw [show (3*C*L^σ)*((A+4)*L^σ*R^(-u)) = (3*C*(A+4))*((L^σ*L^σ)*R^(-u)) by ring,hNu]
      _ ≤ _ := by dsimp [K]; nlinarith [mul_nonneg hC.le hG]

end
end B22BalancedTiltedPrefix

end

section

open Finset
open scoped Classical

namespace B22BalancedDiagonalSummation

noncomputable section

def logGapBand (D : ℕ) (W : ℝ) (c : ℕ) : ℕ :=
  ⌊(Real.log (D : ℝ)-Real.log (c : ℝ))/W⌋₊

private theorem log_gap_nonneg {c D : ℕ} (hc : 0 < c) (hD : c ≤ D) :
    0 ≤ Real.log (D : ℝ)-Real.log (c : ℝ) :=
  sub_nonneg.mpr (Real.log_le_log (by positivity) (by exact_mod_cast hD))

theorem logGapBand_bounds {c D i : ℕ} {W : ℝ} (hc : 0 < c) (hD : c ≤ D)
    (hW : 0 < W) (hi : logGapBand D W c = i) :
    Real.log (D : ℝ)-((i : ℝ)+1)*W < Real.log (c : ℝ) ∧
      Real.log (c : ℝ) ≤ Real.log (D : ℝ)-(i : ℝ)*W := by
  let T := (Real.log (D : ℝ)-Real.log (c : ℝ))/W
  have hT : 0 ≤ T := div_nonneg (log_gap_nonneg hc hD) hW.le
  change ⌊T⌋₊ = i at hi
  have h₀ : (i : ℝ) ≤ T := hi ▸ Nat.floor_le hT
  have h₁ : T < (i : ℝ)+1 := hi ▸ Nat.lt_floor_add_one T
  change _ ≤ (Real.log (D : ℝ)-Real.log (c : ℝ))/W at h₀
  change (Real.log (D : ℝ)-Real.log (c : ℝ))/W < _ at h₁
  have hlow := (div_lt_iff₀ hW).mp h₁
  have hhigh := (le_div_iff₀ hW).mp h₀
  exact ⟨by linarith,by linarith⟩

/-- The region beyond the square-root split is summed with (2u>1).
The remaining diagonal uses the unpartitioned Euler-product mass. -/
theorem log_diagonal_sum {u : ℝ} (hu : 1/2 < u) (hu' : u ≤ 1) :
    ∃ C > (0 : ℝ), ∀ (D : ℕ), 0 < D → ∀ W P E : ℝ, 0 < W → 0 ≤ P → 0 ≤ E →
      ∀ F : ℕ → ℝ, (∀ c, 0 ≤ F c) →
      (∑ c ∈ Ioc 0 D, F c) ≤ P*(Real.log (D : ℝ)/W) →
      (∀ i : ℕ, (∑ c ∈ (Ioc 0 D).filter
          (fun c : ℕ => Real.log (D : ℝ)/2 < Real.log (c : ℝ) ∧ logGapBand D W c=i), F c) ≤ P*E) →
      (∑ c ∈ Ioc 0 D, F c*(1+(Real.log (D : ℝ)-Real.log (c : ℝ))/W)^(-2*u)) ≤ C*P*(1+E) := by
  let A (i : ℕ) := ((i : ℝ)+1)^(-2*u)
  have hA (i : ℕ) : 0 ≤ A i := by dsimp [A]; positivity
  have hAs : Summable A := by
    have h := Real.summable_nat_rpow.mpr (show -2*u < -1 by linarith)
    simpa only [A,Nat.cast_add,Nat.cast_one] using ((summable_nat_add_iff 1).mpr h)
  let B := ∑' i, A i
  have hB : 0 ≤ B := tsum_nonneg hA
  refine ⟨4+B,by linarith,fun D hD W P E hW hP hE F hF hMass hBand => ?_⟩
  let S : Finset ℕ := Ioc 0 D
  let t := Real.log (D : ℝ)
  let g (c : ℕ) := 1+(t-Real.log (c : ℝ))/W
  let v (c : ℕ) := F c*(g c)^(-2*u)
  let Q := S.filter (fun c : ℕ => t/2 < Real.log (c : ℝ))
  let R := S.filter (fun c : ℕ => ¬t/2 < Real.log (c : ℝ))
  have ht : 0 ≤ t := Real.log_natCast_nonneg D
  have hT : 0 ≤ t/W := div_nonneg ht hW.le
  have hTp : 0 < 1+t/W := by linarith
  have hp (c : ℕ) (hc : c ∈ S) : 1 ≤ g c :=
    le_add_of_nonneg_right (div_nonneg (log_gap_nonneg (mem_Ioc.mp hc).1 (mem_Ioc.mp hc).2) hW.le)
  have hshort : (∑ c ∈ R, v c) ≤ 4*P := by
    have hpoint (c : ℕ) (hc : c ∈ R) : (g c)^(-2*u) ≤ 4/(1+t/W) := by
      have hl := le_of_not_gt (mem_filter.mp hc).2
      have he : (1+t/W)/2 ≤ g c := by
        have hh := div_le_div_of_nonneg_right (show t/2 ≤ t-Real.log (c : ℝ) by linarith) hW.le
        change _ ≤ 1 + (t-Real.log (c : ℝ))/W
        rw [show (t/2)/W = (t/W)/2 by ring] at hh
        linarith
      calc
        _ ≤ ((1+t/W)/2)^(-2*u) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) he (by linarith)
        _ = (2 : ℝ)^(2*u)*(1+t/W)^(-2*u) := by
          rw [Real.div_rpow hTp.le (by norm_num),show (-2*u : ℝ) = -(2*u) by ring,
            Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),div_inv_eq_mul,mul_comm]
        _ ≤ 4*(1+t/W)^(-1 : ℝ) := by
          have hpow : (2 : ℝ)^(2*u) ≤ 4 := by
            refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
              (show 2*u ≤ 2 by linarith)).trans_eq ?_
            rw [Real.rpow_two]; norm_num
          exact mul_le_mul hpow (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
            (by positivity) (by norm_num)
        _ = _ := by simp only [Real.rpow_neg_one,div_eq_mul_inv]
    calc
      _ ≤ ∑ c ∈ R, F c*(4/(1+t/W)) := sum_le_sum fun c hc =>
        mul_le_mul_of_nonneg_left (hpoint c hc) (hF c)
      _ = (∑ c ∈ R, F c)*(4/(1+t/W)) := by rw [sum_mul]
      _ ≤ (P*(t/W))*(4/(1+t/W)) := mul_le_mul_of_nonneg_right
        ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun c _ _ => hF c)).trans hMass)
        (by positivity)
      _ ≤ _ := by
        have heq : P*(t/W)*(4/(1+t/W)) = (4*P)*((t/W)/(1+t/W)) := by ring
        rw [heq]
        exact mul_le_of_le_one_right (by positivity) ((div_le_one hTp).mpr (by linarith))
  have hlong : (∑ c ∈ Q, v c) ≤ (P*E)*B := by
    let I := Q.image (logGapBand D W)
    rw [← sum_fiberwise_of_maps_to (t := I) (fun c hc => mem_image_of_mem _ hc)]
    calc
      _ ≤ ∑ i ∈ I, (P*E)*A i := by
        refine sum_le_sum fun i _ => ?_
        have hpoint (c : ℕ) (hc : c ∈ Q.filter (fun c => logGapBand D W c=i)) :
            (g c)^(-2*u) ≤ A i := by
          have hi := (mem_filter.mp hc).2
          have hcS := (mem_filter.mp (mem_filter.mp hc).1).1
          have h := (logGapBand_bounds (mem_Ioc.mp hcS).1 (mem_Ioc.mp hcS).2 hW hi).2
          have h' : (i : ℝ) ≤ (t-Real.log (c : ℝ))/W :=
            (le_div_iff₀ hW).mpr (by dsimp only [t]; linarith)
          exact Real.rpow_le_rpow_of_nonpos (by positivity : 0 < (i : ℝ)+1)
            (by dsimp only [g]; linarith) (by linarith)
        calc
          _ ≤ ∑ c ∈ Q.filter (fun c => logGapBand D W c=i), F c*A i :=
            sum_le_sum fun c hc => mul_le_mul_of_nonneg_left (hpoint c hc) (hF c)
          _ = (∑ c ∈ Q.filter (fun c => logGapBand D W c=i), F c)*A i := by rw [sum_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_right
            (by simpa only [Q,S,t,filter_filter] using hBand i) (hA i)
      _ = (P*E)*∑ i ∈ I, A i := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hAs.sum_le_tsum I (fun i _ => hA i)) (mul_nonneg hP hE)
  change (∑ c ∈ S, v c) ≤ _
  rw [← sum_filter_add_sum_filter_not S (fun c : ℕ => t/2 < Real.log (c : ℝ)) v]
  refine (add_le_add hlong hshort).trans ?_
  have hp : 0 ≤ P*B := mul_nonneg hP hB
  have hq : 0 ≤ (4*P)*E := by positivity
  linarith [show (4+B)*P*(1+E)-((P*E)*B+4*P) = P*B+(4*P)*E by ring]

end
end B22BalancedDiagonalSummation

end

section

open Finset
open scoped Classical

namespace B22BalancedPositiveDiagonal

noncomputable section

open B22BalancedSquarefreeCount B22BalancedPositiveTiltBands B22BalancedDiagonalSummation

/-- The genuine positive diagonal from the two prime bands can be summed
over every logarithmic gap, with no power of the short scale lost. -/
theorem positive_diagonal_log_gap {u v : ℝ} (hu : 1/2 < u) (hu' : u ≤ 1) (hv : 0 ≤ v) :
    ∃ C > (0 : ℝ), ∀ Z K D : ℕ, 2 ≤ Z → Z ≤ K → K ≤ D →
      Real.log (K : ℝ) ≤ Real.log (D : ℝ)/2 →
      ∀ f : ℕ → ℝ, (∀ p, 0 ≤ f p) → (∀ p, f p ≤ 1) →
        (∀ p ≤ Z, f p = 0) → (∀ p ≤ K, f p ≤ v) →
      (∑ c ∈ Ioc 0 D, squarefreeWeight f c/(c : ℝ)*
        (1+(Real.log (D : ℝ)-Real.log (c : ℝ))/Real.log (Z : ℝ))^(-2*u)) ≤
          C*(Real.log (K : ℝ)/Real.log (Z : ℝ))^(v-1) := by
  obtain ⟨S,hS,hBand⟩ := mixed_squarefree_bands hv
  obtain ⟨A,hA,hDiagonal⟩ := log_diagonal_sum hu hu'
  let E := 3/Real.log 2
  have hE : 0 ≤ E := by dsimp [E]; positivity
  refine ⟨A*S*(1+E),by positivity,?_⟩
  intro Z K D hZ hZK hKD hKl f hf hf₁ hz hvK
  let W := Real.log (Z : ℝ)
  let R := (Real.log (K : ℝ)/W)^(v-1)
  have hW : 0 < W := Real.log_pos (by exact_mod_cast (show 1 < Z by omega))
  have hK : 0 < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hlgK : 0 < Real.log (K : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < K by omega))
  have hD : 0 < D := by omega
  have hR : 0 ≤ R := Real.rpow_nonneg (div_nonneg hlgK.le hW.le) _
  refine (hDiagonal D hD W (S*R) E hW (by positivity) hE
    (fun c => squarefreeWeight f c/(c : ℝ)) (fun c => by positivity [weight_nonneg hf c]) ?_ ?_).trans_eq ?_
  · convert (hBand Z K hZ hZK f hf hf₁ hz hvK D hKD).1 using 1
    dsimp only [W,R]
    ring
  · intro i
    let T := (Ioc 0 D).filter (fun c : ℕ =>
      Real.log (D : ℝ)/2 < Real.log (c : ℝ) ∧ logGapBand D W c = i)
    change (∑ c ∈ T, squarefreeWeight f c/(c : ℝ)) ≤ S*R*E
    by_cases ht : T.Nonempty
    · let U := Real.log (D : ℝ)-(i : ℝ)*W
      let V := max (Real.log (K : ℝ)) (U-W)
      let J := ⌊Real.exp U⌋₊
      have hT (c : ℕ) (hc : c ∈ T) : c ≤ J ∧ V ≤ Real.log (c : ℝ) := by
        obtain ⟨hcI,hcH,hcG⟩ := mem_filter.mp hc
        have hcP : (0 : ℝ) < c := by exact_mod_cast (mem_Ioc.mp hcI).1
        obtain ⟨hlo,hhi⟩ := logGapBand_bounds (mem_Ioc.mp hcI).1 (mem_Ioc.mp hcI).2 hW hcG
        have hUp : Real.log (c : ℝ) ≤ U := hhi
        refine ⟨Nat.le_floor ?_, max_le (hKl.trans hcH.le) ?_⟩
        · rw [← Real.exp_log hcP]
          exact Real.exp_le_exp.mpr hUp
        · change Real.log (D : ℝ)-(i : ℝ)*W-W ≤ Real.log (c : ℝ)
          linarith
      obtain ⟨c,hc⟩ := ht
      have hc₀ : 0 < c := (mem_Ioc.mp (mem_filter.mp hc).1).1
      have hc₁ := hT c hc
      have hJ : 0 < J := hc₀.trans_le hc₁.1
      have hKc : K ≤ c := by
        have hl := Real.log_le_log_iff hK (by positivity : (0 : ℝ) < c)
        exact_mod_cast hl.mp ((le_max_left _ _).trans hc₁.2)
      have hVJ : V ≤ Real.log (J : ℝ) :=
        hc₁.2.trans (Real.log_le_log (by positivity) (by exact_mod_cast hc₁.1))
      have hsub : T ⊆ (Ioc 0 J).filter (fun c : ℕ => V ≤ Real.log (c : ℝ)) := by
        intro b hb
        have h := hT b hb
        exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp (mem_filter.mp hb).1).1,h.1⟩,h.2⟩
      have hJU : Real.log (J : ℝ) ≤ U := by
        have h := Real.log_le_log (by positivity : (0 : ℝ) < J)
          (show (J : ℝ) ≤ Real.exp U from Nat.floor_le (Real.exp_nonneg _))
        rwa [Real.log_exp] at h
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hW2 : Real.log 2 ≤ W := by
        exact Real.log_le_log (by norm_num) (by exact_mod_cast hZ)
      have hWidth : (Real.log (J : ℝ)-V)/Real.log 2+2 ≤ E*W := by
        have hV' : U-W ≤ V := le_max_right _ _
        have hdiff : Real.log (J : ℝ)-V ≤ W := by linarith
        have h1 : 1 ≤ W/Real.log 2 := (le_div_iff₀ hlog2).mpr (by simpa using hW2)
        have h := div_le_div_of_nonneg_right hdiff hlog2.le
        change _ ≤ 3/Real.log 2*W
        rw [div_mul_eq_mul_div,show (3 : ℝ)*W/Real.log 2 = 3*(W/Real.log 2) by ring]
        linarith
      calc
        _ ≤ ∑ b ∈ (Ioc 0 J).filter (fun b : ℕ => V ≤ Real.log (b : ℝ)), squarefreeWeight f b/(b : ℝ) :=
          sum_le_sum_of_subset_of_nonneg hsub fun b _ _ => by positivity [weight_nonneg hf b]
        _ ≤ ((Real.log (J : ℝ)-V)/Real.log 2+2)*(S/W*R) :=
          (hBand Z K hZ hZK f hf hf₁ hz hvK J (hKc.trans hc₁.1)).2 V (le_max_left _ _) hVJ
        _ ≤ (E*W)*(S/W*R) := mul_le_mul_of_nonneg_right hWidth (by positivity)
        _ = _ := by field_simp <;> ring
    · rw [not_nonempty_iff_eq_empty.mp ht,sum_empty]
      positivity
  · dsimp only [R]
    ring

end
end B22BalancedPositiveDiagonal

end

section

open Finset ArithmeticFunction
open scoped Classical

namespace B22BalancedDiagonalMain

noncomputable section

open B22BalancedDiagonalInner B22BalancedRoughMoment B22BalancedRoughTarget
open B22BalancedTiltConvolution B22BalancedSquarefreeCount

def diagonalPrefix (Z D c : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Ioc 0 (D/c), roughMoebius (fun p => p ∉ forbiddenPrimes (Real.log (Z : ℝ)) c) f j/(j : ℝ)

private theorem supportWeight_inverse_square_le (P : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ p ∈ P, 0 < w p ∧ w p ≤ 1) :
    supportWeight (fun p => (w p)⁻¹-1) P * (supportWeight w P)^2 ≤ supportWeight w P := by
  unfold supportWeight
  rw [← prod_pow,← prod_mul_distrib]
  refine prod_le_prod₀ (fun p hp => ?_) (fun p hp => ?_)
  · exact mul_nonneg (sub_nonneg.mpr ((one_le_inv₀ (hw p hp).1).mpr (hw p hp).2)) (sq_nonneg _)
  · have h := (hw p hp).1
    rw [sub_mul,show (w p)⁻¹*(w p)^2 = w p by field_simp]
    exact sub_le_self _ (by positivity)

/-- The actual weighted cutoff-square main kernel is dominated by the
positive diagonal indexed by natural squarefree divisors. -/
theorem original_lcm_main_le_diagonal {Z D : ℕ} (hZ : 0 < Z)
    (f : ℕ → ℝ) (hf : ∀ p, Z < p → 0 < f p ∧ f p ≤ 1) :
    (∑ d ∈ roughSquarefrees Z D, ∑ e ∈ roughSquarefrees Z D,
      (ArithmeticFunction.moebius d : ℝ)*(ArithmeticFunction.moebius e : ℝ)*
        supportWeight (fun p => f p/(p : ℝ)) (Nat.lcm d e).primeFactors) ≤
      ∑ c ∈ roughSquarefrees Z D, (squarefreeWeight f c/(c : ℝ))*(diagonalPrefix Z D c f)^2 := by
  let S := roughSquarefrees Z D
  let P := (Ioc Z D).filter Nat.Prime
  let w (p : ℕ) := f p/(p : ℝ)
  let C (U : Finset ℕ) := ∏ p ∈ U, p
  have hp (p : ℕ) (hp : p ∈ P) : p.Prime ∧ Z < p := ⟨(mem_filter.mp hp).2,(mem_Ioc.mp (mem_filter.mp hp).1).1⟩
  have hw (p : ℕ) (h : p ∈ P) : 0 < w p ∧ w p ≤ 1 := by
    obtain ⟨hprime,hZp⟩ := hp p h
    have hp₀ : 0 < (p : ℝ) := by exact_mod_cast hprime.pos
    have hp₁ : (1 : ℝ) ≤ p := by exact_mod_cast hprime.one_le
    exact ⟨div_pos (hf p hZp).1 hp₀,(div_le_one hp₀).mpr ((hf p hZp).2.trans hp₁)⟩
  have hS (d : ℕ) (hd : d ∈ S) :
      (0 < d ∧ d ≤ D) ∧ Squarefree d ∧ ∀ p ∈ d.primeFactors, Z < p := by
    have h := mem_filter.mp hd
    exact ⟨mem_Ioc.mp h.1,h.2⟩
  have hdP (d : ℕ) (hd : d ∈ S) : d.primeFactors ⊆ P := by
    intro p hp'
    have h := hS d hd
    have hl := Nat.le_of_dvd h.1.1 (Nat.dvd_of_mem_primeFactors hp')
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨h.2.2 p hp',hl.trans h.1.2⟩,Nat.prime_of_mem_primeFactors hp'⟩
  have hfac (U : Finset ℕ) (hU : U ⊆ P) : (C U).primeFactors = U :=
    Nat.primeFactors_prod fun p h => (hp p (hU h)).1
  have hpos (U : Finset ℕ) (hU : U ⊆ P) : 0 < C U :=
    prod_pos fun p h => (hp p (hU h)).1.pos
  have hsq (U : Finset ℕ) (hU : U ⊆ P) : Squarefree (C U) := by
    simpa only [hfac U hU] using Nat.squarefree_prod_primeFactors (C U)
  let F (U : Finset ℕ) :=
    ∑ d ∈ S, if U ⊆ d.primeFactors then (ArithmeticFunction.moebius d : ℝ)*supportWeight w d.primeFactors else 0
  let G (U : Finset ℕ) := supportWeight (fun p => (w p)⁻¹-1) U * (F U)^2
  let V := P.powerset.filter (fun U => C U ≤ D)
  have hF (U : Finset ℕ) (hU : U ⊆ P) : F U = harmonicCoefficient Z f (C U)*diagonalPrefix Z D (C U) f := by
    have hiff (d : ℕ) (hd : 0 < d) : U ⊆ d.primeFactors ↔ C U ∣ d := by
      have hh := Nat.prod_primeFactors_dvd_iff hd.ne' (n := C U)
      rw [hfac U hU] at hh
      exact hh.symm
    have hcut : (∑ d ∈ S, if U ⊆ d.primeFactors then
        (ArithmeticFunction.moebius d : ℝ)*supportWeight w d.primeFactors else 0) =
        ∑ d ∈ S.filter (fun d => C U ∣ d), (ArithmeticFunction.moebius d : ℝ)*supportWeight w d.primeFactors := by
      rw [sum_filter]
      refine sum_congr rfl fun d hd => ?_
      simp only [hiff d (hS d hd).1.1]
    exact hcut.trans (diagonal_inner_eq_prefix hZ (hpos U hU) f)
  have hG0 (U : Finset ℕ) (hU : U ∈ P.powerset) (h : U ∉ V) : G U = 0 := by
    have hUD : D < C U := lt_of_not_ge (fun h' => h (mem_filter.mpr ⟨hU,h'⟩))
    have hUp : U ⊆ P := mem_powerset.mp hU
    change supportWeight (fun p => (w p)⁻¹-1) U * (F U)^2 = 0
    rw [hF U hUp]
    have h0 : D/(C U)=0 := Nat.div_eq_of_lt hUD
    simp [diagonalPrefix,h0,Ioc_eq_empty_of_le (le_rfl (a := (0 : ℕ)))]
  have hCW (U : Finset ℕ) (hU : U ⊆ P) :
      supportWeight w U = squarefreeWeight f (C U)/(C U : ℝ) := by
    simp only [squarefreeWeight,hsq U hU,if_true,hfac U hU]
    unfold supportWeight w
    rw [prod_div_distrib,Nat.cast_prod]
  have hCoeff (U : Finset ℕ) (hU : U ⊆ P) :
      harmonicCoefficient Z f (C U) = (ArithmeticFunction.moebius (C U) : ℝ)*supportWeight w U := by
    have hfacU := hfac U hU
    unfold harmonicCoefficient roughMoebius
    rw [pmul_apply,intCoe_apply,prodPrimeFactors_apply (hpos U hU).ne',hfacU]
    have he : (∏ p ∈ U, if Z < p then f p else 0) = ∏ p ∈ U, f p :=
      prod_congr rfl fun p h => ite_eq_left ((hp p (hU h)).2)
    rw [he,supportWeight]
    dsimp only [w]
    rw [prod_div_distrib,Nat.cast_prod,mul_div_assoc]
  have hBound (U : Finset ℕ) (hU : U ∈ V) :
      G U ≤ squarefreeWeight f (C U)/(C U : ℝ)*(diagonalPrefix Z D (C U) f)^2 := by
    have hUp := mem_powerset.mp (mem_filter.mp hU).1
    have hm : |(ArithmeticFunction.moebius (C U) : ℝ)| = 1 := by
      exact_mod_cast abs_moebius_eq_one_of_squarefree (hsq U hUp)
    have hm' : (ArithmeticFunction.moebius (C U) : ℝ)^2=1 := by
      rw [← sq_abs,hm,one_pow]
    change supportWeight (fun p => (w p)⁻¹-1) U * (F U)^2 ≤ _
    rw [hF U hUp,hCoeff U hUp,mul_pow,mul_pow,hm',one_mul,← mul_assoc,← hCW U hUp]
    exact mul_le_mul_of_nonneg_right
      (supportWeight_inverse_square_le U w (fun p hp' => hw p (hUp hp'))) (sq_nonneg _)
  have hMap (U : Finset ℕ) (hU : U ∈ V) : C U ∈ S := by
    have hUp := mem_powerset.mp (mem_filter.mp hU).1
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpos U hUp,(mem_filter.mp hU).2⟩,hsq U hUp,?_⟩
    rw [hfac U hUp]
    exact fun p hp' => (hp p (hUp hp')).2
  have hBack (d : ℕ) (hd : d ∈ S) : d.primeFactors ∈ V :=
    mem_filter.mpr ⟨mem_powerset.mpr (hdP d hd),by
      change C d.primeFactors ≤ D
      dsimp only [C]
      rw [Nat.prod_primeFactors_of_squarefree (hS d hd).2.1]
      exact (hS d hd).1.2⟩
  calc
    _ = ∑ U ∈ P.powerset, G U :=
      lcm_quadratic S P (fun d => (ArithmeticFunction.moebius d : ℝ)) w
        (fun d hd => (hS d hd).1.1) hdP (fun p hp => (hw p hp).1.ne')
    _ = ∑ U ∈ V, G U := (sum_subset (filter_subset _ _) hG0).symm
    _ ≤ ∑ U ∈ V, squarefreeWeight f (C U)/(C U : ℝ)*(diagonalPrefix Z D (C U) f)^2 := sum_le_sum hBound
    _ = _ := by
      refine sum_bij' (fun U _ => C U) (fun d _ => d.primeFactors) hMap hBack ?_ ?_ ?_
      · intro U hU
        exact hfac U (mem_powerset.mp (mem_filter.mp hU).1)
      · intro d hd
        exact Nat.prod_primeFactors_of_squarefree (hS d hd).2.1
      · simp

end
end B22BalancedDiagonalMain

end

section

open Finset Filter ArithmeticFunction
open scoped Classical

namespace B22BalancedTiltedMainBound

noncomputable section

open B22BalancedDiagonalMain B22BalancedDiagonalInner B22BalancedPositiveDiagonal
open B22BalancedSquarefreeCount B22BalancedRoughMoment B22BalancedTiltedPrefix

/-- The natural quotient in the complementary divisor initial interval only loses a
bounded factor from its continuous logarithmic gap. -/
theorem floor_gap_comparison {D c : ℕ} (hc : 0 < c) (hcD : c ≤ D) {W : ℝ}
    (hW : Real.log 2 ≤ W) :
    (1+(Real.log (D : ℝ)-Real.log (c : ℝ))/W)/2 ≤ 1+Real.log ((D/c : ℕ) : ℝ)/W := by
  have hJ : 0 < D/c := Nat.div_pos hcD hc
  have hcp : (0 : ℝ) < c := by exact_mod_cast hc
  have hDp : (0 : ℝ) < D := by exact_mod_cast hc.trans_le hcD
  have hJp : (0 : ℝ) < (D/c : ℕ) := by exact_mod_cast hJ
  have hJ1 : (1 : ℝ) ≤ (D/c : ℕ) := by exact_mod_cast hJ
  have hW₀ : 0 < W := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).trans_le hW
  have hmod : (((Nat.mod D c) : ℕ) : ℝ) < c := by exact_mod_cast Nat.mod_lt D hc
  have he : (c : ℝ)*((D/c : ℕ) : ℝ)+(((Nat.mod D c) : ℕ) : ℝ) = D := by exact_mod_cast Nat.div_add_mod D c
  have hr : (D : ℝ)/(c : ℝ) ≤ 2*((D/c : ℕ) : ℝ) := by
    have hh : (D : ℝ)/(c : ℝ) ≤ ((D/c : ℕ) : ℝ)+1 :=
      (div_le_iff₀ hcp).mpr (by nlinarith)
    linarith
  have hLog := Real.log_le_log (div_pos hDp hcp) hr
  rw [Real.log_div hDp.ne' hcp.ne',Real.log_mul (by norm_num) hJp.ne'] at hLog
  have hr' := div_le_div_of_nonneg_right hLog hW₀.le
  rw [add_div] at hr'
  have hr'' : Real.log 2/W ≤ 1 := (div_le_one hW₀).mpr hW
  have hpos : 0 ≤ Real.log ((D/c : ℕ) : ℝ)/W := div_nonneg (Real.log_nonneg hJ1) hW₀.le
  linarith

set_option maxHeartbeats 1600000 in
/-- The full lcm main term has the tilted logarithmic saving, uniformly for
the actual cutoff and the change of tilt. -/
theorem tilted_lcm_main_bound {α σ u v : ℝ}
    (hα : 0 < α) (hσ : 0 < σ) (hu : 1/2 < u) (hu' : u ≤ 1) (hv : 0 ≤ v) :
    ∃ C > (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ Z K D : ℕ,
      2 ≤ Z → Z ≤ K → K ≤ D →
      L^α ≤ Real.log (Z : ℝ) → Real.log (Z : ℝ) ≤ L → Real.log (D : ℝ) ≤ L →
      Real.log (K : ℝ) ≤ Real.log (D : ℝ)/2 →
      ∀ f : ℕ → ℝ, (∀ p, u ≤ f p ∧ f p ≤ 1) →
      (∀ p, Z < p → p ≤ K → f p ≤ v) →
      (∑ d ∈ roughSquarefrees Z D, ∑ e ∈ roughSquarefrees Z D,
        (ArithmeticFunction.moebius d : ℝ)*(ArithmeticFunction.moebius e : ℝ)*
          supportWeight (fun p => f p/(p : ℝ)) (Nat.lcm d e).primeFactors) ≤
        C*L^(4*σ)*(Real.log (K : ℝ)/Real.log (Z : ℝ))^(v-1) := by
  obtain ⟨A,hA,hPrefix⟩ := tilted_rough_prefix_bound hα hσ (by linarith : 0 ≤ u) hu'
  obtain ⟨B,hB,hDiag⟩ := positive_diagonal_log_gap hu hu' hv
  refine ⟨(4*A^2)*B,by positivity,?_⟩
  filter_upwards [hPrefix,eventually_gt_atTop (0 : ℝ)] with L hL hL₀ Z K D hZ hZK hKD hWL hLW hDL hKHalf f hf hvK
  let W := Real.log (Z : ℝ)
  let U := roughSquarefrees Z D
  let G (c : ℕ) := 1+(Real.log (D : ℝ)-Real.log (c : ℝ))/W
  let F (p : ℕ) := if Z < p then f p else 0
  let M := (4*A^2)*L^(4*σ)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hW : Real.log 2 ≤ W := Real.log_le_log (by norm_num) (by exact_mod_cast hZ)
  have hW₀ := hlog2.trans_le hW
  have hF₀ (p : ℕ) : 0 ≤ F p := by
    by_cases h : Z < p
    · change 0 ≤ if Z < p then f p else 0
      rw [ite_eq_left h]
      linarith [(hf p).1]
    · simp [F,h]
  have hF₁ (p : ℕ) : F p ≤ 1 := by
    by_cases h : Z < p <;> simp [F,h,(hf p).2]
  have hFz (p : ℕ) (hp : p ≤ Z) : F p=0 := if_neg (not_lt.mpr hp)
  have hFK (p : ℕ) (hp : p ≤ K) : F p ≤ v := by
    by_cases h : Z < p
    · exact (ite_eq_left h).trans_le (hvK p h hp)
    · exact (ite_eq_right h).trans_le hv
  have hPt (c : ℕ) (hc : c ∈ U) : (diagonalPrefix Z D c f)^2 ≤ M*(G c)^(-2*u) := by
    have hI := mem_Ioc.mp (mem_filter.mp hc).1
    have hc₀ : (0 : ℝ) < c := by exact_mod_cast hI.1
    have hlogc : Real.log (c : ℝ) ≤ L :=
      (Real.log_le_log hc₀ (by exact_mod_cast hI.2)).trans hDL
    have hJpos : 0 < D/c := Nat.div_pos hI.2 hI.1
    have hJp : (0 : ℝ) < (D/c : ℕ) := by exact_mod_cast hJpos
    have hJ := Real.log_le_log hJp
      (show ((D/c : ℕ) : ℝ) ≤ D by exact_mod_cast Nat.div_le_self D c)
    have hP := hL W hWL hLW c (D/c) hI.1 hlogc hJpos (hJ.trans hDL) f hf
    have hG : 0 < G c := by
      dsimp only [G]
      have hD : Real.log (c : ℝ) ≤ Real.log (D : ℝ) :=
        Real.log_le_log hc₀ (by exact_mod_cast hI.2)
      exact zero_lt_one.trans_le (le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr hD) hW₀.le))
    have hR := floor_gap_comparison hI.1 hI.2 hW
    have hRa : (1+Real.log ((D/c : ℕ) : ℝ)/W)^(-u) ≤ 2*(G c)^(-u) := by
      refine (Real.rpow_le_rpow_of_nonpos (div_pos hG (by norm_num : (0 : ℝ) < 2))
        hR (by linarith)).trans ?_
      rw [Real.div_rpow hG.le (by norm_num),Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        div_inv_eq_mul,mul_comm]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_self_of_one_le (by norm_num) hu') (by positivity)
    have hP' : |diagonalPrefix Z D c f| ≤ (2*A)*L^(2*σ)*(G c)^(-u) := by
      exact hP.trans ((mul_le_mul_of_nonneg_left hRa (by positivity)).trans_eq (by ring))
    calc
      _ = |diagonalPrefix Z D c f|^2 := (sq_abs _).symm
      _ ≤ ((2*A)*L^(2*σ)*(G c)^(-u))^2 := pow_le_pow_left₀ (abs_nonneg _) hP' 2
      _ = _ := by
        rw [mul_pow,mul_pow,mul_pow,← Real.rpow_mul_natCast hL₀.le,← Real.rpow_mul_natCast hG.le]
        push_cast
        rw [show 2*σ*2 = 4*σ by ring,show -u*2 = -2*u by ring]
        dsimp only [M]; ring
  refine (original_lcm_main_le_diagonal (by omega) f (fun p _ => ⟨(by linarith [(hf p).1]),(hf p).2⟩)).trans ?_
  calc
    _ ≤ ∑ c ∈ U, squarefreeWeight F c/(c : ℝ)*(M*(G c)^(-2*u)) := by
      refine sum_le_sum fun c hc => ?_
      have hc' := (mem_filter.mp hc).2
      have hF : squarefreeWeight F c = squarefreeWeight f c := by
        simp only [squarefreeWeight,hc'.1,if_true]
        exact prod_congr rfl fun p hp => ite_eq_left (hc'.2 p hp)
      rw [hF]
      exact mul_le_mul_of_nonneg_left (hPt c hc)
        (div_nonneg (by rw [← hF]; exact weight_nonneg hF₀ c) (Nat.cast_nonneg _))
    _ ≤ M*(∑ c ∈ Ioc 0 D, squarefreeWeight F c/(c : ℝ)*(G c)^(-2*u)) := by
      rw [mul_sum]
      calc
        _ = ∑ c ∈ U, M*(squarefreeWeight F c/(c : ℝ)*(G c)^(-2*u)) :=
          sum_congr rfl fun c _ => by ring
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun c hc _ => by
          have hc' := mem_Ioc.mp hc
          have hcp : (0 : ℝ) < c := by exact_mod_cast hc'.1
          have hlog := Real.log_le_log hcp (show (c : ℝ) ≤ D by exact_mod_cast hc'.2)
          have hG : 0 ≤ G c := by
            dsimp only [G]
            exact add_nonneg zero_le_one (div_nonneg (sub_nonneg.mpr hlog) hW₀.le)
          exact mul_nonneg (by dsimp only [M]; positivity)
            (mul_nonneg (div_nonneg (weight_nonneg hF₀ c) (Nat.cast_nonneg _)) (Real.rpow_nonneg hG _))
    _ ≤ M*(B*(Real.log (K : ℝ)/W)^(v-1)) := mul_le_mul_of_nonneg_left
      (hDiag Z K D hZ hZK hKD hKHalf F hF₀ hF₁ hFz hFK) (by dsimp only [M]; positivity)
    _ = _ := by dsimp only [W,M]; ring

end
end B22BalancedTiltedMainBound

end

section

open Finset
open scoped Classical

namespace B22BalancedTiltedSieveError

noncomputable section

open B22BalancedDoubleMass B22BalancedRoughMoment
open Conjectures.Goldbach.B22BalancedShortFactorResidual_aux

private def reciprocalMultiple (g d : ℕ) : ℝ := if g ∣ d then 1/(d : ℝ) else 0

private theorem reciprocal_lcm_term (D d e : ℕ) (hd : d ∈ Ioc 0 D) (he : e ∈ Ioc 0 D) :
    (1 : ℝ)/(d.lcm e : ℝ) ≤
      ∑ g ∈ Ioc 0 D, (g : ℝ)*reciprocalMultiple g d*reciprocalMultiple g e := by
  obtain ⟨hd₀,hdD⟩ := mem_Ioc.mp hd
  obtain ⟨he₀,heD⟩ := mem_Ioc.mp he
  have hl := Nat.lcm_pos hd₀ he₀
  have hdR : (d : ℝ) ≠ 0 := by positivity
  have heR : (e : ℝ) ≠ 0 := by positivity
  have hlR : (d.lcm e : ℝ) ≠ 0 := by positivity
  have hn : (d.gcd e : ℝ)*(d.lcm e : ℝ) = (d : ℝ)*(e : ℝ) := by exact_mod_cast Nat.gcd_mul_lcm d e
  have hdiv : (d.gcd e).divisors ⊆ Ioc 0 D := fun g hg =>
    mem_Ioc.mpr ⟨Nat.pos_of_mem_divisors hg,
      (Nat.le_of_dvd hd₀ ((Nat.dvd_of_mem_divisors hg).trans (Nat.gcd_dvd_left d e))).trans hdD⟩
  calc
    _ = (d.gcd e : ℝ)/((d : ℝ)*(e : ℝ)) := by field_simp; linarith
    _ = ∑ g ∈ (d.gcd e).divisors, (g.totient : ℝ)/((d : ℝ)*(e : ℝ)) := by
      rw [← sum_div, ← Nat.cast_sum,Nat.sum_totient]
    _ ≤ ∑ g ∈ (d.gcd e).divisors, (g : ℝ)*reciprocalMultiple g d*reciprocalMultiple g e := by
      refine sum_le_sum fun g hg => ?_
      have hgd := (Nat.dvd_of_mem_divisors hg).trans (Nat.gcd_dvd_left d e)
      have hge := (Nat.dvd_of_mem_divisors hg).trans (Nat.gcd_dvd_right d e)
      simp only [reciprocalMultiple,ite_eq_left hgd,ite_eq_left hge]
      rw [show (g : ℝ)*(1/(d : ℝ))*(1/(e : ℝ)) = (g : ℝ)/((d : ℝ)*(e : ℝ)) by ring]
      exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.totient_le g) (by positivity)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hdiv (fun g _ _ => by
      unfold reciprocalMultiple
      split_ifs <;> positivity)

/-- The lcm denominators in the two short Möbius cutoffs cost three
harmonic logarithms, with no restrictions on the target. -/
theorem reciprocal_lcm_double_sum (D : ℕ) :
    (∑ d ∈ Ioc 0 D, ∑ e ∈ Ioc 0 D, (1 : ℝ)/(d.lcm e : ℝ)) ≤ (logScale D)^3 := by
  let A := Ioc 0 D
  let L := logScale D
  let F := reciprocalMultiple
  have hL : 0 ≤ L := zero_le_one.trans (one_le_logScale D)
  have hF (g d : ℕ) : 0 ≤ F g d := by dsimp [F,reciprocalMultiple]; split_ifs <;> positivity
  have hcol (g : ℕ) (hg : g ∈ A) : (∑ d ∈ A, F g d) ≤ L/(g : ℝ) := by
    change (∑ d ∈ Ioc 0 D, if g ∣ d then 1/(d : ℝ) else 0) ≤ _
    rw [← sum_filter]
    exact harmonic_multiples_le (mem_Ioc.mp hg).1
  calc
    _ ≤ ∑ d ∈ A, ∑ e ∈ A, ∑ g ∈ A, (g : ℝ)*F g d*F g e :=
      sum_le_sum fun d hd => sum_le_sum fun e he => reciprocal_lcm_term D d e hd he
    _ = ∑ g ∈ A, (g : ℝ)*(∑ d ∈ A, F g d)^2 := by
      trans ∑ d ∈ A, ∑ g ∈ A, ∑ e ∈ A, (g : ℝ)*F g d*F g e
      · exact sum_congr rfl fun _ _ => sum_comm
      rw [sum_comm]
      refine sum_congr rfl fun g _ => ?_
      calc
        _ = ∑ d ∈ A, ((g : ℝ)*F g d)*(∑ e ∈ A, F g e) := by
          exact sum_congr rfl fun d _ => (mul_sum _ _ _).symm
        _ = _ := by rw [← sum_mul,← mul_sum,mul_assoc,← pow_two]
    _ ≤ ∑ g ∈ A, L^2*((1 : ℝ)/(g : ℝ)) := by
      refine sum_le_sum fun g hg => ?_
      have hgR : (g : ℝ) ≠ 0 := by
        have := (mem_Ioc.mp hg).1
        positivity
      calc
        _ ≤ (g : ℝ)*(L/(g : ℝ))^2 := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (sum_nonneg fun d _ => hF g d) (hcol g hg) 2) (Nat.cast_nonneg _)
        _ = _ := by field_simp
    _ ≤ L^2*L := by
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have h := harmonic_multiples_le (n := D) (g := 1) (by decide)
      simpa [A,L] using h
    _ = _ := by dsimp [L]; ring

/-- Sum the actual weighted sieve error over its two Möbius divisor variables.
The main error and the CRT floor error use different bounds. -/
theorem tilted_progression_errors_uniform (S D : Finset ℕ) (U X J : ℕ) (w v : ℕ → ℝ)
    (hD : D ⊆ Ioc 0 U) (hw : ∀ p ∈ S, 0 ≤ w p ∧ w p ≤ 1)
    (hv : ∀ d ∈ D, |v d| ≤ 1) {E F : ℝ} (hE : 0 ≤ E) (hF : 0 ≤ F)
    (hTail : (∑ p ∈ S, w p/(p : ℝ))^(J+1)/(J+1).factorial ≤ E)
    (hFloor : ((S.powerset.filter (fun s => s.card ≤ J)).card : ℝ) ≤ F) :
    (∑ d ∈ D, ∑ e ∈ D, |v d*v e| * progressionError S w X (d.lcm e) J) ≤
      2*(X : ℝ)*E*(logScale U)^3 + (U : ℝ)^2*(F+1) := by
  have hErr (k : ℕ) :
      0 ≤ progressionError S w X k J ∧
      progressionError S w X k J ≤ 2*(X : ℝ)*E*((1 : ℝ)/(k : ℝ))+(F+1) := by
    let S₀ := S.filter (fun p => p ∣ k)
    let S₁ := S.filter (fun p => ¬p ∣ k)
    let P := ∏ p ∈ S₀, (1-w p)
    let T := ∑ p ∈ S₁, w p/(p : ℝ)
    have hP₀ : 0 ≤ P := prod_nonneg fun p hp => sub_nonneg.mpr (hw p (mem_filter.mp hp).1).2
    have hP : P ≤ 1 := by
      exact (prod_le_prod₀ (fun p hp => sub_nonneg.mpr (hw p (mem_filter.mp hp).1).2)
        (fun p hp => sub_le_self _ (hw p (mem_filter.mp hp).1).1)).trans_eq prod_const_one
    have hT₀ : 0 ≤ T := sum_nonneg fun p hp => div_nonneg (hw p (mem_filter.mp hp).1).1 (Nat.cast_nonneg _)
    have hTail' : T^(J+1)/(J+1).factorial ≤ E := by
      refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ hT₀ ?_ _) (Nat.cast_nonneg _)).trans hTail
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p hp _ => div_nonneg (hw p hp).1 (Nat.cast_nonneg _))
    have hsub : S₁.powerset.filter (fun s => s.card ≤ J) ⊆ S.powerset.filter (fun s => s.card ≤ J) := by
      intro a ha
      obtain ⟨ha',hal⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨mem_powerset.mpr ((mem_powerset.mp ha').trans (filter_subset _ _)),hal⟩
    have hF' : ((S₁.powerset.filter (fun s => s.card ≤ J)).card : ℝ) ≤ F :=
      (by exact_mod_cast card_le_card hsub : ((S₁.powerset.filter (fun s => s.card ≤ J)).card : ℝ) ≤ _).trans hFloor
    change 0 ≤ P*(2*((X : ℝ)/k)*(T^(J+1)/(J+1).factorial)+
      ((S₁.powerset.filter (fun s => s.card ≤ J)).card : ℝ)+1) ∧
      P*(2*((X : ℝ)/k)*(T^(J+1)/(J+1).factorial)+
      ((S₁.powerset.filter (fun s => s.card ≤ J)).card : ℝ)+1) ≤ _
    constructor
    · positivity
    · calc
        _ ≤ 2*((X : ℝ)/k)*(T^(J+1)/(J+1).factorial)+
            ((S₁.powerset.filter (fun s => s.card ≤ J)).card : ℝ)+1 :=
          mul_le_of_le_one_left (by positivity) hP
        _ ≤ 2*((X : ℝ)/k)*E+F+1 := by
          gcongr
        _ = _ := by ring
  have hDcard : (D.card : ℝ) ≤ U := by
    exact_mod_cast (show D.card ≤ U from by simpa using card_le_card hD)
  have hX₀ : 0 ≤ 2*(X : ℝ)*E := by positivity
  have hRec : (∑ d ∈ D, ∑ e ∈ D, (1 : ℝ)/(d.lcm e : ℝ)) ≤ (logScale U)^3 := by
    refine le_trans ?_ (reciprocal_lcm_double_sum U)
    calc
      _ ≤ ∑ d ∈ D, ∑ e ∈ Ioc 0 U, (1 : ℝ)/(d.lcm e : ℝ) :=
        sum_le_sum fun d _ => sum_le_sum_of_subset_of_nonneg hD (fun e _ _ => by positivity)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hD (fun d _ _ => by positivity)
  calc
    _ ≤ ∑ d ∈ D, ∑ e ∈ D, (2*(X : ℝ)*E*((1 : ℝ)/(d.lcm e : ℝ))+(F+1)) := by
      refine sum_le_sum fun d hd => sum_le_sum fun e he => ?_
      have hp : |v d*v e| ≤ 1 := by
        rw [abs_mul]
        exact (mul_le_mul (hv d hd) (hv e he) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      exact (mul_le_of_le_one_left (hErr (d.lcm e)).1 hp).trans (hErr (d.lcm e)).2
    _ = 2*(X : ℝ)*E*(∑ d ∈ D, ∑ e ∈ D, (1 : ℝ)/(d.lcm e : ℝ)) +
          (D.card : ℝ)^2*(F+1) := by
      simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
      ring
    _ ≤ _ := by
      exact add_le_add (mul_le_mul_of_nonneg_left hRec hX₀)
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hDcard 2) (by positivity))

end
end B22BalancedTiltedSieveError

end

section

open Finset ArithmeticFunction
open scoped Classical

namespace B22BalancedTiltedSquareAssembly

noncomputable section

open B22BalancedRoughMoment B22BalancedTiltedPrimeDensity B22BalancedDiagonalInner
open B22BalancedTiltedSieveError
open ErdosStraus.PrimeEstimates.Mertens
open Conjectures.Goldbach.B22BalancedShortFactorResidual_aux

def tiltedSquare (Z K X D : ℕ) (u : ℝ) : ℝ :=
  ∑ y ∈ Ioc 0 X, roughWeight (sievePrimes K) (tiltWeight Z u) y * (cutoffMoebius D y)^2

/-- The finite progression estimate applies to the actual truncated Möbius
square. The missing small primes are supplied by the exact tilt weight. -/
theorem tiltedSquare_le_main_and_crt (Z K X D j : ℕ) (hZK : Z ≤ K)
    {u E F : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) (hE : 0 ≤ E) (hF : 0 ≤ F)
    (hTail : (∑ p ∈ sievePrimes K, tiltWeight Z u p/(p : ℝ))^(j+1)/(j+1).factorial ≤ E)
    (hFloor : (((sievePrimes K).powerset.filter (fun s => s.card ≤ j)).card : ℝ) ≤ F) :
    tiltedSquare Z K X D u ≤
      ((X : ℝ)*sieveDensity (sievePrimes K) (tiltWeight Z u))*
        (∑ d ∈ roughSquarefrees Z D, ∑ e ∈ roughSquarefrees Z D,
          (ArithmeticFunction.moebius d : ℝ)*(ArithmeticFunction.moebius e : ℝ)*
            supportWeight (fun p => diagonalWeight Z K u p/(p : ℝ)) (Nat.lcm d e).primeFactors) +
      (2*(X : ℝ)*E*(logScale D)^3+(D : ℝ)^2*(F+1)) := by
  let S := sievePrimes K
  let T := roughSquarefrees Z D
  let w := tiltWeight Z u
  let μ (d : ℕ) := -((ArithmeticFunction.moebius d : ℤ) : ℝ)
  have hS (p : ℕ) (hp : p ∈ S) : p.Prime := (mem_primesUpTo.mp hp).1
  have hw (p : ℕ) (_ : p ∈ S) : 0 ≤ w p ∧ w p ≤ 1 := by
    by_cases h : p ≤ Z
    · simp [w,tiltWeight,h]
    · simp [w,tiltWeight,h,hu,hu']
  have hT (d : ℕ) (hd : d ∈ T) : (0 < d ∧ d ≤ D) ∧ Squarefree d ∧
      ∀ p ∈ d.primeFactors, Z < p := by
    have h := mem_filter.mp hd
    exact ⟨mem_Ioc.mp h.1,h.2⟩
  have hTw : T ⊆ Ioc 0 D := filter_subset _ _
  have hμ (d : ℕ) (_ : d ∈ T) : |μ d| ≤ 1 := by
    simpa only [μ,abs_neg] using (show |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 by
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d)))
  have hExact : tiltedSquare Z K X D u =
      ∑ y ∈ Ioc 0 X, roughWeight S w y*(∑ d ∈ T.filter (fun d => d ∣ y), μ d)^2 := by
    unfold tiltedSquare
    refine sum_congr rfl fun y hy => ?_
    by_cases h : roughWeight S w y = 0
    · simp [S,w] at h
      simp [S,w,h]
    · congr 2
      rw [original_cutoff_eq_squarefree_sum (mem_Ioc.mp hy).1 D]
      have he : ((Icc 1 D).filter Squarefree).filter (fun d => d ∣ y) =
          T.filter (fun d => d ∣ y) := by
        ext d
        constructor
        · intro hd
          obtain ⟨hd₀,hdy⟩ := mem_filter.mp hd
          obtain ⟨hdI,hsq⟩ := mem_filter.mp hd₀
          obtain ⟨hd₁,hd₂⟩ := mem_Icc.mp hdI
          refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hd₁,hd₂⟩,hsq,?_⟩,hdy⟩
          intro p hp
          by_contra! hZp
          have hpS : p ∈ S := mem_primesUpTo.mpr ⟨Nat.prime_of_mem_primeFactors hp,hZp.trans hZK⟩
          have hpY := (Nat.dvd_of_mem_primeFactors hp).trans hdy
          apply h
          unfold roughWeight
          exact prod_eq_zero hpS (by simp [restrictedWeight,w,tiltWeight,hZp,hpY])
        · intro hd
          have hD := hT d (mem_filter.mp hd).1
          exact mem_filter.mpr
            ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hD.1.1,hD.1.2⟩,hD.2.1⟩,(mem_filter.mp hd).2⟩
      rw [he]
  have hQ :
      (∑ d ∈ T, ∑ e ∈ T, μ d*μ e*supportWeight (fun p => localDensity S w p/(p : ℝ)) (d.lcm e).primeFactors) =
      ∑ d ∈ T, ∑ e ∈ T,
        (ArithmeticFunction.moebius d : ℝ)*(ArithmeticFunction.moebius e : ℝ)*
          supportWeight (fun p => diagonalWeight Z K u p/(p : ℝ)) (d.lcm e).primeFactors := by
    refine sum_congr rfl fun d hd => sum_congr rfl fun e he => ?_
    simp only [μ,neg_mul_neg]
    congr 1
    unfold supportWeight
    refine prod_congr rfl fun p hp => ?_
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hU := (primeFactors_lcm_of_pos (hT d hd).1.1 (hT e he).1.1)
    rw [hU] at hp
    have hpZ := (mem_union.mp hp).elim ((hT d hd).2.2 p) ((hT e he).2.2 p)
    change localDensity S w p/(p : ℝ) = diagonalWeight Z K u p/(p : ℝ)
    rw [show localDensity S w p = diagonalWeight Z K u p from actual_diagonalWeight hp' hpZ]
  have hmain := weighted_cutoff_square_main S T w μ X j hS hw (fun d hd => (hT d hd).2.1)
  rw [← hExact,hQ] at hmain
  have hErr := tilted_progression_errors_uniform S T D X j w μ hTw hw hμ hE hF hTail hFloor
  have hdev := (le_abs_self _).trans (hmain.trans hErr)
  linarith

end
end B22BalancedTiltedSquareAssembly

end

section

open Finset Filter
open scoped Classical Topology

namespace B22BalancedTiltedSieveParameters

noncomputable section

open B22BalancedAffineParameters B22BalancedSieveError B22BalancedTiltedPrimeDensity
open ErdosStraus.PrimeEstimates.Mertens

/-- The same prime cutoff as in the affine two-prime sieve, with the
Bonferroni degree increased to pay for any prescribed logarithmic tail. -/
theorem tilted_sieve_parameters {B ε : ℝ} (hB : 0 < B) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∃ K j : ℕ,
      2 ≤ K ∧ L^(999/1000 : ℝ)/2 ≤ Real.log (K : ℝ) ∧
      Real.log (K : ℝ) ≤ L^(999/1000 : ℝ) ∧
      (((sievePrimes K).powerset.filter (fun s => s.card ≤ j)).card : ℝ) ≤ Real.exp (ε*L) ∧
      ∀ w : ℕ → ℝ, (∀ p ∈ sievePrimes K, 0 ≤ w p ∧ w p ≤ 1) →
        (∑ p ∈ sievePrimes K, w p/(p : ℝ))^(j+1)/(j+1).factorial ≤ L^(-B) := by
  obtain ⟨C,hC,hMass⟩ := sieve_mass_upper
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let A := (2*C+B)/Real.log 2
  have hA : 0 < A := by dsimp [A]; positivity
  have hCRT := floor_budget_eventually (A := A+3) (θ := (999/1000 : ℝ))
    (by positivity) (by norm_num) (by norm_num) hε
  filter_upwards [primeCutoff_eventually,hCRT,eventually_ge_atTop (Real.exp 1)] with L hL hCRT hLexp
  obtain ⟨hL5,hKm,hKl,hKu,hKcut⟩ := hL
  let K := primeCutoff L
  let j := ⌈A*Real.log L⌉₊
  let S := sievePrimes K
  have hL1 : 1 ≤ L := by linarith
  have hLlog : 1 ≤ Real.log L := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hLexp
  have hLθ : (2 : ℝ) ≤ L^(999/1000 : ℝ) := by
    have hθ := Real.rpow_le_rpow_of_exponent_le hL1 (show (1/2 : ℝ) ≤ 999/1000 by norm_num)
    rw [← Real.sqrt_eq_rpow] at hθ
    have hL₀ : 0 ≤ L := zero_le_one.trans hL1
    have hsqrt : 2 ≤ Real.sqrt L := by nlinarith [Real.sq_sqrt hL₀,Real.sqrt_nonneg L]
    exact hsqrt.trans hθ
  have hj₀ : (A*Real.log L) ≤ (j : ℝ) := Nat.le_ceil _
  have hj₁ : (j : ℝ) < A*Real.log L+1 := Nat.ceil_lt_add_one (by positivity)
  have hdeg : ((j+2 : ℕ) : ℝ) ≤ (A+3)*Real.log L := by
    push_cast
    nlinarith
  refine ⟨K,j,hKm,hKl,hKu,?_,?_⟩
  · have hcard : S.card ≤ K+1 := by
      unfold S sievePrimes primesUpTo
      simpa only [card_range] using card_filter_le (s := range (K+1)) (p := Nat.Prime)
    let Y : ℝ := 2*(max 1 S.card : ℕ)
    have hY : 1 ≤ Y := by
      have hm : (1 : ℝ) ≤ (max 1 S.card : ℕ) := by exact_mod_cast le_max_left 1 S.card
      dsimp [Y]
      linarith
    have hyn : Y ≤ 4*Real.exp (L^(999/1000 : ℝ)) := by
      have hm : (max 1 S.card : ℕ) ≤ K+1 := max_le (by omega) hcard
      have hmr : (max 1 S.card : ℕ) ≤ (K : ℝ)+1 := by exact_mod_cast hm
      have hKfloor : (K : ℝ) ≤ Real.exp (L^(999/1000 : ℝ)) := Nat.floor_le (Real.exp_nonneg _)
      dsimp [Y]
      linarith [Real.add_one_le_exp (L^(999/1000 : ℝ))]
    have hYlog : Real.log Y ≤ 2*L^(999/1000 : ℝ) := by
      have h := Real.log_le_log (zero_lt_one.trans_le hY) hyn
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp] at h
      have hl : Real.log 4 ≤ 2 := by
        have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
        rw [show (4 : ℝ) = 2*2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
        linarith
      linarith
    let U := S.powerset.filter (fun t => t.card ≤ j)
    change (U.card : ℝ) ≤ _
    calc
      _ = ∑ _t ∈ U, (1 : ℝ) := by rw [sum_const,nsmul_eq_mul,mul_one]
      _ ≤ ∑ t ∈ U, (2 : ℝ)^t.card := sum_le_sum fun _ _ => one_le_pow₀ (by norm_num)
      _ ≤ ((j+1 : ℕ) : ℝ)*Y^j := powerset_prefix_error S j
      _ ≤ ((j+2 : ℕ) : ℝ)*Y^(j+1) := by
        exact mul_le_mul (by exact_mod_cast (show j+1 ≤ j+2 by omega))
          (pow_le_pow_right₀ hY (by omega)) (by positivity) (by positivity)
      _ ≤ _ := hCRT j Y hdeg hY hYlog
  · intro w hw
    have hcost : (2*C+B)*Real.log L ≤ ((j+1 : ℕ) : ℝ)*Real.log 2 := by
      have h := mul_le_mul_of_nonneg_right hj₀ hlog2.le
      have he : A*Real.log 2 = 2*C+B := by dsimp [A]; field_simp
      rw [mul_right_comm,he] at h
      push_cast
      nlinarith
    have hKlog : Real.log (K : ℝ) ≤ L :=
      hKu.trans (Real.rpow_le_self_of_one_le hL1 (by norm_num))
    have hMass' := hMass L hLexp K hKm hKlog (primesUpTo K) (fun _ h => h)
    have h₀ : 0 ≤ ∑ p ∈ S, w p/(p : ℝ) := sum_nonneg fun p hp =>
      div_nonneg (hw p hp).1 (Nat.cast_nonneg _)
    apply factorial_log_cost hL1 h₀ hC.le _ (j+1) hcost
    refine (sum_le_sum fun p hp => div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)).trans hMass'
    exact (hw p hp).2.trans (by norm_num)

end
end B22BalancedTiltedSieveParameters

end

section

open Finset Filter
open scoped Classical Topology

namespace B22BalancedTiltedSquareBound

noncomputable section

open B22BalancedTiltedSquareAssembly B22BalancedTiltedSieveParameters
open B22BalancedTiltedMainBound B22BalancedTiltedPrimeDensity B22BalancedRoughMoment B22BalancedDiagonalInner
open Conjectures.Goldbach.B22BalancedShortFactorResidual_aux

private abbrev θ : ℝ := 999/1000
private abbrev tilt : ℝ := 7/10
private abbrev upperTilt : ℝ := 701/1000

theorem cutoff_log_small : ∀ᶠ L : ℝ in atTop, L^θ ≤ L/100 := by
  have h := (tendsto_rpow_atTop (by norm_num : 0 < 1-θ)).eventually (eventually_ge_atTop (100 : ℝ))
  filter_upwards [h,eventually_gt_atTop (0 : ℝ)] with L hL hL₀
  have hm := mul_le_mul_of_nonneg_left hL (show 0 ≤ L^θ by positivity)
  rw [← Real.rpow_add hL₀,show θ+(1-θ)=1 by ring,Real.rpow_one] at hm
  linarith

private theorem floor_error_exp : ∀ᶠ L : ℝ in atTop,
    Real.exp (-(4/75 : ℝ)*L) ≤ L^(-2 : ℝ) := by
  have h := (isLittleO_rpow_exp_pos_mul_atTop 2 (by norm_num : (0 : ℝ) < 4/75)).bound
    (by norm_num : (0 : ℝ) < 1)
  filter_upwards [h,eventually_gt_atTop (0 : ℝ)] with L h hL
  change ‖L^(2 : ℝ)‖ ≤ 1*‖Real.exp ((4/75 : ℝ)*L)‖ at h
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hL.le _),Real.norm_of_nonneg (Real.exp_nonneg _),one_mul] at h
  rw [show -(4/75 : ℝ)*L = -((4/75 : ℝ)*L) by ring,Real.exp_neg,Real.rpow_neg hL.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hL _) h

set_option maxHeartbeats 2000000 in
/-- The full tilted second moment, with the actual finite progression errors,
is uniform throughout the short-factor scale needed by B22. -/
theorem tilted_short_square_bound {α σ : ℝ} (hα : 0 < α) (hσ : 0 < σ) :
    ∃ C > (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∃ K : ℕ,
      L^θ/2 ≤ Real.log (K : ℝ) ∧ Real.log (K : ℝ) ≤ L^θ ∧
      ∀ Z X D : ℕ, 1000 ≤ Z → Z ≤ K →
        L^α ≤ Real.log (Z : ℝ) → Real.log (Z : ℝ) ≤ L →
        Real.exp (11*L/50) ≤ X →
        Real.exp (L/25) ≤ D → (D : ℝ) ≤ Real.exp (L/16) →
        tiltedSquare Z K X D tilt ≤
          C*((X : ℝ)/Real.log (Z : ℝ))*
            (Real.log (K : ℝ)/Real.log (Z : ℝ))^(-599/1000 : ℝ)*L^(4*σ) := by
  obtain ⟨A,hA,hMain⟩ := tilted_lcm_main_bound (u := tilt) (v := upperTilt) hα hσ
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨B,hB,hDensity⟩ := tiltedDensity_upper (u := tilt) (by norm_num) (by norm_num)
  let C := A*B+18
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  filter_upwards [hMain,tilted_sieve_parameters (by norm_num : (0 : ℝ) < 10)
    (by norm_num : (0 : ℝ) < 1/24),cutoff_log_small,floor_error_exp,eventually_ge_atTop (1 : ℝ)] with
    L hMain hSieve hKsmall hExp hL
  obtain ⟨K,j,hK,hKl,hKu,hF,hT⟩ := hSieve
  refine ⟨K,hKl,hKu,fun Z X D hZ hZK hWL hLW hX hDlo hDhi => ?_⟩
  let W := Real.log (Z : ℝ)
  let R := Real.log (K : ℝ)/W
  let Q := (X : ℝ)/W*R^(-599/1000 : ℝ)*L^(4*σ)
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hW : 1 ≤ W := (Real.one_le_rpow hL hα.le).trans hWL
  have hW₀ : 0 < W := zero_lt_one.trans_le hW
  have hDl : (0 : ℝ) < D := (Real.exp_pos _).trans_le hDlo
  have hlogDl := Real.log_le_log (Real.exp_pos (L/25)) hDlo
  rw [Real.log_exp] at hlogDl
  have hlogDu := Real.log_le_log hDl hDhi
  rw [Real.log_exp] at hlogDu
  have hKhalf : Real.log (K : ℝ) ≤ Real.log (D : ℝ)/2 := by linarith [hKu.trans hKsmall]
  have hlogK := hKu.trans hKsmall
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hKD : K ≤ D := by
    exact_mod_cast (Real.log_le_log_iff hKpos hDl).mp (by linarith)
  have hR : 1 ≤ R := (le_div_iff₀ hW₀).mpr (by
    simpa only [one_mul] using Real.log_le_log (by exact_mod_cast (show 0 < Z by omega))
      (show (Z : ℝ) ≤ K by exact_mod_cast hZK))
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hRL : R ≤ L := by
    apply (div_le_iff₀ hW₀).mpr
    have h := le_mul_of_one_le_right hL₀.le hW
    linarith
  have hQ : (X : ℝ)*L^(-2 : ℝ) ≤ Q := by
    have hw : 1/L ≤ 1/W := one_div_le_one_div_of_le hW₀ hLW
    have hr : 1/L ≤ R^(-599/1000 : ℝ) := by
      calc
        _ ≤ 1/R := one_div_le_one_div_of_le hR₀ hRL
        _ = R^(-1 : ℝ) := by rw [Real.rpow_neg_one,one_div]
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hR (by norm_num)
    have hσp := Real.one_le_rpow hL (show 0 ≤ 4*σ by positivity)
    have hpow : L^(-2 : ℝ) = (1/L)*(1/L) := by rw [Real.rpow_neg hL₀.le,Real.rpow_two]; ring
    rw [hpow]
    calc
      _ = ((X : ℝ)*(1/L))*(1/L) := by ring
      _ ≤ ((X : ℝ)/W)*R^(-599/1000 : ℝ) := by
        rw [div_eq_mul_one_div (X : ℝ) W]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α := ℝ) X)) hr
          (by positivity) (by positivity)
      _ ≤ Q := le_mul_of_one_le_right (by positivity) hσp
  have hTilt (p : ℕ) (_ : p ∈ sievePrimes K) : 0 ≤ tiltWeight Z tilt p ∧ tiltWeight Z tilt p ≤ 1 := by
    by_cases h : p ≤ Z <;> norm_num [tiltWeight,h,tilt]
  have hDen0 : 0 ≤ sieveDensity (sievePrimes K) (tiltWeight Z tilt) := by
    unfold sieveDensity
    refine prod_nonneg fun p hp => sub_nonneg.mpr ?_
    have hp' := (ErdosStraus.PrimeEstimates.Mertens.mem_primesUpTo.mp hp).1
    have hp₁ : (1 : ℝ) ≤ p := by exact_mod_cast hp'.one_le
    exact (div_le_one (zero_lt_one.trans_le hp₁)).mpr ((hTilt p hp).2.trans hp₁)
  have hDw := diagonalWeight_bounds (K := K) (u := tilt) (by omega : 2 ≤ Z) (by norm_num) (by norm_num)
  have hMid (p : ℕ) (hp : Z < p) (hpK : p ≤ K) : diagonalWeight Z K tilt p ≤ upperTilt := by
    have hpc : (1000 : ℝ) ≤ p := by exact_mod_cast (show 1000 ≤ p by omega)
    have h := inv_anti₀ (by norm_num : (0 : ℝ) < 1000) hpc
    exact (hDw.2 p hp hpK).trans (by norm_num [tilt,upperTilt] at *; linarith)
  let lcmMain := ∑ d ∈ roughSquarefrees Z D, ∑ e ∈ roughSquarefrees Z D,
      (ArithmeticFunction.moebius d : ℝ)*(ArithmeticFunction.moebius e : ℝ)*
        supportWeight (fun p => diagonalWeight Z K tilt p/(p : ℝ)) (Nat.lcm d e).primeFactors
  have hM : lcmMain ≤ A*L^(4*σ)*R^(upperTilt-1) :=
    hMain Z K D (by omega) hZK hKD hWL hLW (by linarith) hKhalf _ hDw.1 hMid
  have hM' : (X : ℝ)*sieveDensity (sievePrimes K) (tiltWeight Z tilt)*lcmMain ≤ (A*B)*Q := by
    have hDen := hDensity Z K (by omega) hZK
    calc
      _ ≤ (X : ℝ)*sieveDensity (sievePrimes K) (tiltWeight Z tilt)*
          (A*L^(4*σ)*R^(upperTilt-1)) := mul_le_mul_of_nonneg_left hM (by positivity)
      _ ≤ ((X : ℝ)*(B/W*R^(tilt-1)))*(A*L^(4*σ)*R^(upperTilt-1)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDen (Nat.cast_nonneg _)) (by positivity)
      _ = _ := by
        change ((X : ℝ)*(B/W*R^(tilt-1)))*(A*L^(4*σ)*R^(upperTilt-1)) = _
        have hr : R^(tilt-1)*R^(upperTilt-1) = R^(-599/1000 : ℝ) := by
          rw [← Real.rpow_add hR₀]
          norm_num
        calc
          _ = A*B*((X : ℝ)/W)*(R^(tilt-1)*R^(upperTilt-1))*L^(4*σ) := by ring
          _ = _ := by rw [hr]; dsimp only [Q]; ring
  have hScale : logScale D ≤ 2*L := by
    unfold logScale
    linarith
  have hE₁ : 2*(X : ℝ)*L^(-10 : ℝ)*(logScale D)^3 ≤ 16*Q := by
    have hPow : L^(-10 : ℝ)*(2*L)^3 = 8*L^(-7 : ℝ) := by
      rw [mul_pow,← Real.rpow_natCast L 3]
      change L^(-10 : ℝ)*(2^3*L^(3 : ℝ)) = _
      rw [show L^(-10 : ℝ)*(2^3*L^(3 : ℝ)) = 2^3*(L^(-10 : ℝ)*L^(3 : ℝ)) by ring,
        ← Real.rpow_add hL₀]
      norm_num
    calc
      _ ≤ 2*(X : ℝ)*L^(-10 : ℝ)*(2*L)^3 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (zero_le_one.trans (one_le_logScale D)) hScale 3) (by positivity)
      _ = 16*((X : ℝ)*L^(-7 : ℝ)) := by rw [mul_assoc (2*(X : ℝ)),hPow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hL (by norm_num)) (Nat.cast_nonneg _)).trans hQ) (by norm_num)
  have hE₂ : (D : ℝ)^2*(Real.exp ((1/24 : ℝ)*L)+1) ≤ 2*Q := by
    have he : 1 ≤ Real.exp ((1/24 : ℝ)*L) := Real.one_le_exp_iff.mpr (by positivity)
    calc
      _ ≤ (Real.exp (L/16))^2*(2*Real.exp ((1/24 : ℝ)*L)) :=
        mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hDhi 2) (by linarith)
          (by positivity) (by positivity)
      _ = 2*(Real.exp (11*L/50)*Real.exp (-(4/75 : ℝ)*L)) := by
        rw [← Real.exp_nat_mul,show Real.exp ((2 : ℕ)*(L/16))*(2*Real.exp ((1/24 : ℝ)*L)) =
          2*(Real.exp ((2 : ℕ)*(L/16))*Real.exp ((1/24 : ℝ)*L)) by ring,
          ← Real.exp_add,← Real.exp_add]
        congr 2
        push_cast
        ring
      _ ≤ 2*((X : ℝ)*L^(-2 : ℝ)) := mul_le_mul_of_nonneg_left
        (mul_le_mul hX hExp (by positivity) (Nat.cast_nonneg _)) (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_left hQ (by norm_num)
  have hBase := tiltedSquare_le_main_and_crt Z K X D j hZK (u := tilt) (by norm_num)
    (by norm_num) (by positivity : 0 ≤ L^(-10 : ℝ))
    (Real.exp_nonneg ((1/24 : ℝ)*L)) (hT _ hTilt) hF
  refine hBase.trans ((add_le_add hM' (add_le_add hE₁ hE₂)).trans_eq ?_)
  dsimp only [C,Q,W,R]
  ring

end
end B22BalancedTiltedSquareBound

end

section

open Finset Filter
open scoped Classical Topology

namespace B22BalancedInverseTiltBound

noncomputable section

open B22BalancedInverseTilt B22BalancedSquarefreeCount B22BalancedPositiveTiltBands

private theorem polynomial_below_small_prime_cutoff {α : ℝ} (hα : 0 < α) (J : ℕ) :
    ∀ᶠ L : ℝ in atTop, L^(J+1) ≤ Real.exp (L^α/2) := by
  have h := ((isLittleO_rpow_exp_pos_mul_atTop (((J : ℝ)+1)/α) (by norm_num : (0 : ℝ) < 1/2)).comp_tendsto
    (tendsto_rpow_atTop hα)).bound (by norm_num : (0 : ℝ) < 1)
  filter_upwards [h,eventually_gt_atTop (0 : ℝ)] with L h hL
  change ‖(L^α)^(((J : ℝ)+1)/α)‖ ≤ 1*‖Real.exp ((1/2 : ℝ)*L^α)‖ at h
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (Real.exp_nonneg _),one_mul,
    ← Real.rpow_mul hL.le,show α*(((J : ℝ)+1)/α) = (J : ℝ)+1 by field_simp] at h
  rw [← Real.rpow_natCast, Nat.cast_succ, div_eq_mul_inv, mul_comm (L^α)]
  simpa only [one_div] using h

private theorem physical_scale_dominates_logs : ∀ᶠ L : ℝ in atTop, L ≤ Real.exp ((11/200 : ℝ)*L) := by
  have h := (isLittleO_rpow_exp_pos_mul_atTop 1 (by norm_num : (0 : ℝ) < 11/200)).bound
    (by norm_num : (0 : ℝ) < 1)
  filter_upwards [h,eventually_ge_atTop (0 : ℝ)] with L h hL
  change ‖L^(1 : ℝ)‖ ≤ 1*‖Real.exp ((11/200 : ℝ)*L)‖ at h
  simpa only [Real.rpow_one,Real.norm_of_nonneg hL,Real.norm_of_nonneg (Real.exp_nonneg _),one_mul] using h

set_option maxHeartbeats 1800000 in
/-- The inverse tilt over the actual rough integers, including prime powers,
has the expected middle-prime density. -/
theorem inverseTilt_prefix_bound {u α : ℝ} (hu : 1/2 ≤ u) (hu' : u ≤ 1) (hα : 0 < α) :
    ∃ C > (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ Z K X : ℕ, 4 ≤ Z → Z ≤ K → K ≤ X →
      L^α ≤ Real.log (Z : ℝ) → Real.log (Z : ℝ) ≤ L →
      Real.exp (11*L/50) ≤ X → Real.log (X : ℝ) ≤ L →
      (∑ y ∈ roughPrefix Z X, inverseTilt Z K u y) ≤
        C*((X : ℝ)/Real.log (Z : ℝ))*(Real.log (K : ℝ)/Real.log (Z : ℝ))^(u⁻¹-1) := by
  have hu₀ : 0 < u := by linarith
  have hUi₁ : 1 ≤ u⁻¹ := (one_le_inv₀ hu₀).mpr hu'
  have hUi₂ : u⁻¹ ≤ 2 := (inv_anti₀ (by norm_num : (0 : ℝ) < 1/2) hu).trans_eq (by norm_num)
  obtain ⟨A,hA,hP⟩ := mixed_prime_product (v := u⁻¹) (inv_nonneg.mpr hu₀.le)
  obtain ⟨B,hB,J,hSq⟩ := inverseTilt_nonsquare_bound
  let C := 1+4*Real.log 4*A+B*3^J
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  filter_upwards [polynomial_below_small_prime_cutoff hα J,physical_scale_dominates_logs,
    eventually_ge_atTop (1 : ℝ)] with L hZbig hXbig hL Z K X hZ hZK hKX hWL hLW hX hXL
  let W := Real.log (Z : ℝ)
  let R := Real.log (K : ℝ)/W
  let f := inversePrimeWeight Z K u
  let Q := (X : ℝ)/W*R^(u⁻¹-1)
  let S := roughPrefix Z X
  have hW : 1 ≤ W := (Real.one_le_rpow hL hα.le).trans hWL
  have hW₀ := zero_lt_one.trans_le hW
  have hX₀ : 0 < (X : ℝ) := (Real.exp_pos _).trans_le hX
  have hL₀ := zero_lt_one.trans_le hL
  have hlogX : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hZle := hZK.trans hKX
  have hR : 1 ≤ R := (le_div_iff₀ hW₀).mpr (by
    simpa only [one_mul] using Real.log_le_log
      (show (0 : ℝ) < Z by exact_mod_cast (show 0 < Z by omega)) (by exact_mod_cast hZK))
  have hf₀ (p : ℕ) : 0 ≤ f p := by
    dsimp [f,inversePrimeWeight]
    split_ifs <;> positivity
  have hpf (p : ℕ) (hp : p ≤ Z) : f p=0 := if_pos hp
  have hf₂ (p : ℕ) : f p ≤ 2 := by
    dsimp [f,inversePrimeWeight]
    split_ifs <;> norm_num [hUi₂]
  have hfs (p : ℕ) (hp : p.Prime) : f p ≤ Real.sqrt (p : ℝ) := by
    by_cases hpZ : p ≤ Z
    · rw [hpf p hpZ]; positivity
    · have h : (4 : ℝ) ≤ p := by exact_mod_cast (show 4 ≤ p by omega)
      exact (hf₂ p).trans ((Real.sqrt_le_sqrt h).trans_eq' (by norm_num))
  have hfK (p : ℕ) (hp : p ≤ K) : f p ≤ u⁻¹ := by
    by_cases hpZ : p ≤ Z <;> simp [f,inversePrimeWeight,hp,hpZ,hu₀.le]
  have hfAfter (p : ℕ) (hp : K < p) : f p ≤ 1 := by
    simp [f,inversePrimeWeight,not_le.mpr hp,not_le.mpr (hZK.trans_lt hp)]
  have hLo : (X : ℝ)/W ≤ Q := le_mul_of_one_le_right (by positivity)
    (Real.one_le_rpow hR (sub_nonneg.mpr hUi₁))
  have hSqfree : (∑ y ∈ S.filter Squarefree, inverseTilt Z K u y) ≤
      (1+4*Real.log 4*A)*Q := by
    have hsub : S.filter Squarefree ⊆ Ioc 0 X := (filter_subset _ _).trans (filter_subset _ _)
    have hEq : (∑ y ∈ S.filter Squarefree, inverseTilt Z K u y) =
        ∑ y ∈ S.filter Squarefree, squarefreeWeight f y := by
      refine sum_congr rfl fun y hy => ?_
      exact (squarefree_inverse_eq (mem_filter.mp hy).2 (mem_filter.mp (mem_filter.mp hy).1).2).symm
    have hbase := squarefree_count_le hf₀ (K := 2) (by norm_num) (fun p _ => hf₂ p) hfs X (by omega)
    have hPr := hP Z K X (by omega) hZK hKX f hf₀ hpf hfK hfAfter
    have hVert : Real.sqrt (X : ℝ)*Real.sqrt (Real.sqrt (X : ℝ)) ≤ Q := by
      have hExp : Real.exp ((11/200 : ℝ)*L) ≤ (X : ℝ)^(1/4 : ℝ) := by
        have h := Real.rpow_le_rpow (Real.exp_nonneg _) hX (by norm_num : (0 : ℝ) ≤ 1/4)
        rwa [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,
          show (11*L/50)*(1/4)= (11/200 : ℝ)*L by ring] at h
      have hpower : W ≤ (X : ℝ)^(1/4 : ℝ) := hLW.trans (hXbig.trans hExp)
      have hEq : Real.sqrt (X : ℝ)*Real.sqrt (Real.sqrt (X : ℝ)) = (X : ℝ)^(3/4 : ℝ) := by
        simp only [Real.sqrt_eq_rpow]
        rw [← Real.rpow_mul hX₀.le,← Real.rpow_add hX₀]
        norm_num
      rw [hEq]
      refine (le_div_iff₀ hW₀).mpr ?_ |>.trans hLo
      refine (mul_le_mul_of_nonneg_left hpower (by positivity)).trans_eq ?_
      rw [← Real.rpow_add hX₀,show (3/4 : ℝ)+1/4=1 by norm_num,Real.rpow_one]
    rw [hEq]
    refine ((sum_le_sum_of_subset_of_nonneg hsub (fun y _ _ => weight_nonneg hf₀ y)).trans hbase).trans ?_
    calc
      _ ≤ Q+(2*2*Real.log 4*(X : ℝ)/Real.log (X : ℝ))*(A*(Real.log (X : ℝ)/W)*R^(u⁻¹-1)) :=
        (add_le_add) hVert (mul_le_mul_of_nonneg_left hPr (by positivity))
      _ = _ := by dsimp only [Q]; field_simp <;> ring
  have hNonSq : (∑ y ∈ S.filter (fun y => ¬Squarefree y), inverseTilt Z K u y) ≤ B*3^J*Q := by
    have h := hSq Z K X (by omega) hZle (by omega) u hu
    have hx1 : ((X+1 : ℕ) : ℝ) ≤ 2*(X : ℝ) := by
      rw [Nat.cast_succ]
      have h : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
      linarith
    have hlog := Real.log_le_log (show (0 : ℝ) < (X+1 : ℕ) by positivity) hx1
    rw [Real.log_mul (by norm_num) hX₀.ne'] at hlog
    have hScale : 1+Real.log ((X+1 : ℕ) : ℝ) ≤ 3*L := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hZp : (0 : ℝ) < Z := by exact_mod_cast (show 0 < Z by omega)
    have hSqrt : Real.exp (L^α/2) ≤ Real.sqrt (Z : ℝ) := by
      rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos hZp]
      apply Real.exp_le_exp.mpr
      linarith
    have hY : W*L^J ≤ Real.sqrt (Z : ℝ) :=
      (mul_le_mul_of_nonneg_right hLW (by positivity)).trans (by rw [mul_comm L,← pow_succ]; exact hZbig.trans hSqrt)
    have hZs := Real.sqrt_pos.mpr hZp
    calc
      _ ≤ B*(X : ℝ)*((1+Real.log ((X+1 : ℕ) : ℝ))^J)/Real.sqrt (Z : ℝ) := h
      _ ≤ B*(X : ℝ)*(3*L)^J/Real.sqrt (Z : ℝ) := by
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity [Real.log_natCast_nonneg (X+1)]) hScale _) (by positivity)) hZs.le
      _ ≤ (B*3^J)*((X : ℝ)/W) := by
        rw [mul_pow]
        apply (div_le_iff₀ hZs).mpr
        have hh := mul_le_mul_of_nonneg_left hY (show 0 ≤ (B*3^J)*((X : ℝ)/W) by positivity)
        rwa [show B*(X : ℝ)*(3^J*L^J) = ((B*3^J)*((X : ℝ)/W))*(W*L^J) by field_simp <;> ring]
      _ ≤ _ := mul_le_mul_of_nonneg_left hLo (by positivity)
  change (∑ y ∈ S, inverseTilt Z K u y) ≤ _
  rw [← sum_filter_add_sum_filter_not S Squarefree]
  refine (add_le_add hSqfree hNonSq).trans_eq ?_
  dsimp only [C,Q,W,R]
  ring

end
end B22BalancedInverseTiltBound

end

section

open Finset Filter
open scoped Classical Topology

namespace B22BalancedRoughFirstMoment

noncomputable section

open B22BalancedInverseTilt B22BalancedInverseTiltBound B22BalancedTiltedSquareBound
open B22BalancedTiltedSquareAssembly B22BalancedTiltedPrimeDensity B22BalancedRoughMoment
open ErdosStraus.PrimeEstimates.Mertens
open Conjectures.Goldbach.B22BalancedShortFactorResidual_aux

theorem roughWeight_eq_exact_tilt {Z K X y : ℕ} {u : ℝ} (hy : y ∈ roughPrefix Z X) :
    roughWeight (sievePrimes K) (tiltWeight Z u) y = u^(middleFactors Z K y).card := by
  obtain ⟨hyI,hyF⟩ := mem_filter.mp hy
  have hy₀ := (mem_Ioc.mp hyI).1
  let M := middleFactors Z K y
  let S := sievePrimes K
  have hSub : M ⊆ S := by
    intro p hp
    have hh := mem_filter.mp hp
    exact mem_primesUpTo.mpr ⟨Nat.prime_of_mem_primeFactors hh.1,hh.2.2⟩
  have he (p : ℕ) (hp : p ∈ S) :
      1-restrictedWeight (tiltWeight Z u) y p = if p ∈ M then u else 1 := by
    by_cases h : p ∣ y
    · have hpP := (mem_primesUpTo.mp hp).1
      have hm := Nat.mem_primeFactors.mpr ⟨hpP,h,hy₀.ne'⟩
      have hz : Z < p := hyF p hm
      have hM : p ∈ M := mem_filter.mpr ⟨hm,hz,(mem_primesUpTo.mp hp).2⟩
      simp [restrictedWeight,tiltWeight,h,not_le.mpr hz,hM]
    · have hm : p ∉ M := fun hm => h (Nat.dvd_of_mem_primeFactors (mem_filter.mp hm).1)
      simp [restrictedWeight,h,hm]
  calc
    _ = ∏ p ∈ S, if p ∈ M then u else 1 := prod_congr rfl he
    _ = ∏ _p ∈ M, u := by
      rw [← prod_filter]
      congr 1
      ext p
      simp only [mem_filter]
      exact ⟨And.right,fun h => ⟨hSub h,h⟩⟩
    _ = _ := prod_const _

set_option maxHeartbeats 1900000 in
/-- The actual rough first absolute moment after Cauchy–Schwarz with the
reciprocal tilt. The saving still exceeds the exponent needed by the two
short-factor masses after taking the square root. -/
theorem rough_short_first_moment {α σ : ℝ} (hα : 0 < α) (hσ : 0 < σ) :
    ∃ C > (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∃ K : ℕ,
      L^(999/1000 : ℝ)/2 ≤ Real.log (K : ℝ) ∧ Real.log (K : ℝ) ≤ L^(999/1000 : ℝ) ∧
      ∀ Z X D : ℕ, 1000 ≤ Z → Z ≤ K →
        L^α ≤ Real.log (Z : ℝ) → Real.log (Z : ℝ) ≤ L →
        Real.exp (11*L/50) ≤ X → Real.log (X : ℝ) ≤ L →
        Real.exp (L/25) ≤ D → (D : ℝ) ≤ Real.exp (L/16) →
        (∑ y ∈ roughPrefix Z X, |cutoffMoebius D y|) ≤
          C*((X : ℝ)/Real.log (Z : ℝ))*
            (Real.log (K : ℝ)/Real.log (Z : ℝ))^(-1193/14000 : ℝ)*L^(2*σ) := by
  obtain ⟨A,hA,hSecond⟩ := tilted_short_square_bound hα hσ
  obtain ⟨B,hB,hInv⟩ := inverseTilt_prefix_bound (u := 7/10) (by norm_num) (by norm_num) hα
  let C := Real.sqrt (A*B)
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  filter_upwards [hSecond,hInv,cutoff_log_small,eventually_ge_atTop (1 : ℝ)] with L hSecond hInv hSmall hL
  obtain ⟨K,hKl,hKu,hSecond⟩ := hSecond
  refine ⟨K,hKl,hKu,fun Z X D hZ hZK hWL hLW hX hXl hDlo hDhi => ?_⟩
  let W := Real.log (Z : ℝ)
  let R := Real.log (K : ℝ)/W
  let S := roughPrefix Z X
  let u : ℝ := 7/10
  let j (y : ℕ) := (middleFactors Z K y).card
  have hu : 0 < u := by norm_num [u]
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hX₀ : (0 : ℝ) < X := (Real.exp_pos _).trans_le hX
  have hK₀ : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hW₀ : 0 < W := zero_lt_one.trans_le ((Real.one_le_rpow hL hα.le).trans hWL)
  have hR₀ : 0 < R := div_pos (Real.log_pos (by exact_mod_cast (show 1 < K by omega))) hW₀
  have hKX : K ≤ X := by
    have hlogX := Real.log_le_log (Real.exp_pos (11*L/50)) hX
    rw [Real.log_exp] at hlogX
    exact_mod_cast (Real.log_le_log_iff hK₀ hX₀).mp (by linarith [hKu.trans hSmall])
  have h2 : (∑ y ∈ S, u^j y*(cutoffMoebius D y)^2) ≤
      A*((X : ℝ)/W)*R^(-599/1000 : ℝ)*L^(4*σ) := by
    calc
      _ = ∑ y ∈ S, roughWeight (sievePrimes K) (tiltWeight Z u) y*(cutoffMoebius D y)^2 :=
        sum_congr rfl fun y hy => by rw [roughWeight_eq_exact_tilt hy]
      _ ≤ tiltedSquare Z K X D u := by
        unfold tiltedSquare
        refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun y _ _ => ?_
        apply mul_nonneg _ (sq_nonneg _)
        unfold roughWeight
        refine prod_nonneg fun p _ => ?_
        unfold restrictedWeight
        by_cases hp : p ∣ y
        · rw [ite_eq_left hp]
          have h : tiltWeight Z u p ≤ 1 := by by_cases hz : p ≤ Z <;> norm_num [tiltWeight,hz,u]
          exact sub_nonneg.mpr h
        · simp [hp]
      _ ≤ _ := hSecond Z X D hZ hZK hWL hLW hX hDlo hDhi
  have h1 : (∑ y ∈ S, (u^j y)⁻¹) ≤ B*((X : ℝ)/W)*R^(u⁻¹-1) := by
    simp_rw [← inv_pow]
    change (∑ y ∈ roughPrefix Z X, inverseTilt Z K (7/10) y) ≤ _
    exact hInv Z K X (by omega) hZK hKX hWL hLW hX hXl
  let Q := C*((X : ℝ)/W)*R^(-1193/14000 : ℝ)*L^(2*σ)
  have hQ : 0 ≤ Q := by dsimp only [Q,C]; positivity
  have hSum := abs_sum_sq_le_weighted S (cutoffMoebius D) (fun y => u^j y) (fun _ _ => pow_pos hu _)
  calc
    _ ≤ Q := by
      have h := hSum.trans (mul_le_mul h2 h1 (sum_nonneg fun _ _ => by positivity) (by positivity))
      have he :
          (A*((X : ℝ)/W)*R^(-599/1000 : ℝ)*L^(4*σ))*(B*((X : ℝ)/W)*R^(u⁻¹-1)) = Q^2 := by
        have hr : R^(-599/1000 : ℝ)*R^(u⁻¹-1) = R^(-1193/7000 : ℝ) := by
          rw [← Real.rpow_add hR₀]
          norm_num [u]
        have hr' : (R^(-1193/14000 : ℝ))^2 = R^(-1193/7000 : ℝ) := by
          rw [← Real.rpow_mul_natCast hR₀.le]; norm_num
        have hl : (L^(2*σ))^2 = L^(4*σ) := by
          rw [← Real.rpow_mul_natCast hL₀.le]
          push_cast
          congr 1; ring
        dsimp only [Q,C]
        rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt (by positivity),hr',hl,← hr]
        ring
      rw [he] at h
      exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) hQ h
    _ = _ := rfl

end
end B22BalancedRoughFirstMoment

end

section

open Finset ArithmeticFunction
open scoped Classical

namespace B22BalancedShortMassFactors

noncomputable section

open B22BalancedRoughMoment B22BalancedInverseTilt B22BalancedSmoothFactorSplit
open Conjectures.Goldbach.B22BalancedShortFactorResidual_aux

/-- An actual divisor of a product injects into a divisor of either factor. -/
theorem divisor_count_submultiplicative {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (a*b).divisors.card ≤ a.divisors.card*b.divisors.card := by
  rw [← card_product]
  refine card_le_card_of_injOn (fun d => (d.gcd a,d/(d.gcd a))) ?_ ?_
  · intro d hd
    have hd₀ := Nat.pos_of_mem_divisors hd
    let g := d.gcd a
    have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hd₀
    have hga : g ∣ a := Nat.gcd_dvd_right _ _
    have hgd : g ∣ d := Nat.gcd_dvd_left _ _
    have ha' : (a/g)*g=a := Nat.div_mul_cancel hga
    have hd' : (d/g)*g=d := Nat.div_mul_cancel hgd
    have hD := Nat.dvd_of_mem_divisors hd
    have he : ((d/g)*g) ∣ (((a/g)*b)*g) := by
      rw [mul_right_comm _ b,ha',hd']
      exact hD
    have hC : (d/g).Coprime (a/g) := Nat.coprime_div_gcd_div_gcd hg
    have he' : (d/g) ∣ (a/g)*b := (Nat.dvd_of_mul_dvd_mul_right hg he)
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hga,ha.ne'⟩,
      Nat.mem_divisors.mpr ⟨hC.dvd_of_dvd_mul_left he',hb.ne'⟩⟩
  · intro d _ e _ he
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    change d.gcd a=e.gcd a at h₁
    change d/(d.gcd a)=e/(e.gcd a) at h₂
    calc
      _ = d/(d.gcd a)*(d.gcd a) := (Nat.div_mul_cancel (Nat.gcd_dvd_left d a)).symm
      _ = e/(e.gcd a)*(e.gcd a) := by rw [h₂,h₁]
      _ = _ := Nat.div_mul_cancel (Nat.gcd_dvd_left e a)

private theorem truncated_weight_factor_bound {g f y : ℕ} (hg : 0 < g) (hf : 0 < f)
    (hy : 0 < y) (D : ℕ) :
    |cutoffMoebius D (g*f*y)| ≤ ∑ h ∈ (g*f).divisors, |cutoffMoebius (D/h) y| := by
  let c := ∏ p ∈ (g*f).primeFactors \ y.primeFactors, p
  have hsub : (g*f).primeFactors \ y.primeFactors ⊆ (g*f).primeFactors := sdiff_subset
  have hc : c ∣ g*f := (Finset.prod_dvd_prod_of_subset _ _ id hsub).trans (Nat.prod_primeFactors_dvd _)
  have hdiv : c.divisors ⊆ (g*f).divisors := fun d hd =>
    Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors hd).trans hc,(Nat.mul_pos hg hf).ne'⟩
  have h := original_cutoff_split_rough_rest (Nat.mul_pos hg hf) hy D
  change cutoffMoebius D (g*f*y) =
    ∑ h ∈ c.divisors, (ArithmeticFunction.moebius h : ℝ)*cutoffMoebius (D/h) y at h
  rw [h]
  refine ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d _ => ?_)).trans
    (sum_le_sum_of_subset_of_nonneg hdiv fun _ _ _ => abs_nonneg _)
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _)
    (by exact_mod_cast (abs_moebius_le_one (n := d)))

/-- The original truncated short weight is controlled by actual rough
prefixes, one for each smooth component and complementary divisor. This
comparison allows a common prime between the fixed gcd and the rough part. -/
theorem short_mass_from_factor_prefixes {Z n A g : ℕ} {S F : Finset ℕ}
    (hA : 0 < A) (hg : 0 < g)
    (hF : ∀ f ∈ F, 0 < f)
    (hS : ∀ a ∈ S, A ≤ a ∧ a ≤ 2*A)
    (hRep : ∀ a ∈ S, ∃ f ∈ F, ∃ y ∈ roughPrefix Z (2*A/(g*f)), a=g*f*y)
    (H : ℕ → ℝ) (hH : ∀ f ∈ F, 0 ≤ H f)
    (hPrefix : ∀ f ∈ F, ∀ h ∈ (g*f).divisors,
      (∑ y ∈ roughPrefix Z (2*A/(g*f)), |cutoffMoebius (cutoff n/h) y|) ≤
        ((2*(A : ℝ))/((g : ℝ)*(f : ℝ)))*H f) :
    (∑ a ∈ S, ‖shortWeight n a‖/(a : ℝ)) ≤
      (2*(g.divisors.card : ℝ)/(g : ℝ))*
        ∑ f ∈ F, (f.divisors.card : ℝ)/(f : ℝ)*H f := by
  have hAp : (0 : ℝ) < A := by exact_mod_cast hA
  have hgp : (0 : ℝ) < g := by exact_mod_cast hg
  classical
  let z (a : ℕ) : Σ _ : ℕ, ℕ :=
    if ha : a ∈ S then ⟨(hRep a ha).choose,((hRep a ha).choose_spec.2).choose⟩ else ⟨1,1⟩
  let T := F.sigma fun f => roughPrefix Z (2*A/(g*f))
  let U (p : Σ _ : ℕ, ℕ) := ∑ h ∈ (g*p.1).divisors, |cutoffMoebius (cutoff n/h) p.2|
  have hz (a : ℕ) (ha : a ∈ S) : z a ∈ T ∧ a=g*(z a).1*(z a).2 := by
    dsimp only [z]
    rw [dite_eq_left ha]
    have h := (hRep a ha).choose_spec
    exact ⟨mem_sigma.mpr ⟨h.1,h.2.choose_spec.1⟩,h.2.choose_spec.2⟩
  have hinj : Set.InjOn z S := by
    intro a ha b hb he
    rw [(hz a ha).2,(hz b hb).2,he]
  have hImage : S.image z ⊆ T := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
    exact (hz a ha).1
  have hU (p : Σ _ : ℕ, ℕ) : 0 ≤ U p := sum_nonneg fun _ _ => abs_nonneg _
  have hPt (a : ℕ) (ha : a ∈ S) : ‖shortWeight n a‖/(a : ℝ) ≤ (A : ℝ)⁻¹*U (z a) := by
    have h := hz a ha
    obtain ⟨hf,hy⟩ := mem_sigma.mp h.1
    have hya := (mem_Ioc.mp (mem_filter.mp hy).1).1
    have hfp := hF _ hf
    have haa : (0 : ℝ) < a := hAp.trans_le (by exact_mod_cast (hS a ha).1)
    have he : ‖shortWeight n a‖ ≤ U (z a) := by
      rw [Real.norm_eq_abs]
      change |cutoffMoebius (cutoff n) a| ≤ _
      nth_rw 1 [h.2]
      exact truncated_weight_factor_bound hg hfp hya _
    refine (div_le_div_of_nonneg_right he haa.le).trans ?_
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hAp (by exact_mod_cast (hS a ha).1)) (hU _)
  calc
    _ ≤ ∑ a ∈ S, (A : ℝ)⁻¹*U (z a) := sum_le_sum hPt
    _ = ∑ p ∈ S.image z, (A : ℝ)⁻¹*U p := by rw [sum_image hinj]
    _ ≤ ∑ p ∈ T, (A : ℝ)⁻¹*U p :=
      sum_le_sum_of_subset_of_nonneg hImage fun p _ _ => mul_nonneg (inv_nonneg.mpr hAp.le) (hU p)
    _ = (A : ℝ)⁻¹*∑ f ∈ F, ∑ h ∈ (g*f).divisors, ∑ y ∈ roughPrefix Z (2*A/(g*f)),
        |cutoffMoebius (cutoff n/h) y| := by
      unfold T U
      rw [← mul_sum,sum_sigma]
      apply congrArg ((A : ℝ)⁻¹*·)
      refine sum_congr rfl fun f _ => ?_
      change (∑ y ∈ roughPrefix Z (2*A/(g*f)), ∑ h ∈ (g*f).divisors, |cutoffMoebius (cutoff n/h) y|) =
        ∑ h ∈ (g*f).divisors, ∑ y ∈ roughPrefix Z (2*A/(g*f)), |cutoffMoebius (cutoff n/h) y|
      exact sum_comm
    _ ≤ (A : ℝ)⁻¹*∑ f ∈ F, ((g*f).divisors.card : ℝ)*((2*(A : ℝ))/((g : ℝ)*(f : ℝ)))*H f := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hAp.le)
      refine sum_le_sum fun f hf => ?_
      refine (sum_le_sum (hPrefix f hf)).trans_eq ?_
      rw [sum_const,nsmul_eq_mul]
      ring
    _ ≤ (A : ℝ)⁻¹*∑ f ∈ F, ((g.divisors.card : ℝ)*(f.divisors.card : ℝ))*
        ((2*(A : ℝ))/((g : ℝ)*(f : ℝ)))*H f := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hAp.le)
      refine sum_le_sum fun f hf => ?_
      have hCard : ((g*f).divisors.card : ℝ) ≤ (g.divisors.card : ℝ)*(f.divisors.card : ℝ) := by
        exact_mod_cast divisor_count_submultiplicative hg (hF f hf)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCard (by positivity)) (hH f hf)
    _ = _ := by
      rw [mul_sum,mul_sum]
      refine sum_congr rfl fun f hf => ?_
      have hp : (0 : ℝ) < f := by exact_mod_cast hF f hf
      field_simp <;> ring

end
end B22BalancedShortMassFactors

end

section

open Finset
open scoped Classical

namespace B22BalancedDivisorPrimeSupport

noncomputable section

open Conjectures.Goldbach.ShiftPairSieve.Foundation.OAI.Problem337

/-- A common local bound for a fixed divisor-moment order, including the
slightly tilted local geometric ratios in the large smooth-factor tail. -/
theorem divisor_local_geometric {r : ℕ} :
    ∃ C ≥ (0 : ℝ), ∀ q : ℝ, 0 < q → q ≤ 3/4 →
      (∑' j : ℕ, ((j+1 : ℕ) : ℝ)^r*q^j) ≤ Real.exp (C*q) := by
  let F (j : ℕ) : ℝ := ((j+2 : ℕ) : ℝ)^r*(3/4 : ℝ)^j
  have hF : Summable F := by
    have h := (summable_successor_pow_geometric r (by norm_num : (0 : ℝ) < 3/4) (by norm_num)).of_norm
    convert ((summable_nat_add_iff 1).2 h).mul_left (4/3 : ℝ) using 1
    funext j
    dsimp only [F]
    push_cast
    rw [pow_succ (3/4 : ℝ) j]
    ring
  let C := ∑' j, F j
  have hC : 0 ≤ C := tsum_nonneg fun j => by dsimp only [F]; positivity
  refine ⟨C,hC,fun q hq hq₁ => ?_⟩
  let G (j : ℕ) : ℝ := ((j+1 : ℕ) : ℝ)^r*q^j
  have hg := (summable_successor_pow_geometric r hq (hq₁.trans_lt (by norm_num))).of_norm
  have hshift : G 0 + (∑' j : ℕ, G (j+1)) = ∑' j : ℕ, G j :=
    (((summable_nat_add_iff 1).2 hg).hasSum.zero_add (f := G)).tsum_eq.symm
  have hpoint (j : ℕ) : G (j+1) ≤ q*F j := by
    dsimp only [G,F]
    rw [pow_succ q j]
    calc
      _ = q*(((j+2 : ℕ) : ℝ)^r*q^j) := by push_cast; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq.le hq₁ j) (by positivity)) hq.le
  have hsum := ((summable_nat_add_iff 1).2 hg).tsum_le_tsum hpoint (hF.mul_left q)
  rw [tsum_mul_left] at hsum
  change (∑' j, G j) ≤ _
  rw [← hshift,show G 0=1 by simp [G]]
  exact (add_le_add_right hsum 1).trans (by
    simpa [add_comm,mul_comm,C] using Real.add_one_le_exp (C*q))

/-- Divisor harmonic mass over a specified set of prime generators, with an
optional Rankin weight. In particular the bound depends on the actual
unmarked prime cover instead of all primes below its endpoint. -/
theorem restricted_divisor_harmonic_bound (r : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {β V : ℝ}, 0 ≤ β → β ≤ 1/2 →
      ∀ S T : Finset ℕ, (∀ p ∈ S, p.Prime) →
      (∀ d ∈ T, d ∈ Nat.factoredNumbers S) →
      (∀ d ∈ T, Real.exp V ≤ (d : ℝ)) →
      (∑ d ∈ T, (d.divisors.card : ℝ)^r/(d : ℝ)) ≤
        Real.exp (-β*V + C*∑ p ∈ S, (p : ℝ)^(β-1)) := by
  obtain ⟨C,hC,hEuler⟩ := divisor_local_geometric (r := r)
  refine ⟨C,hC,fun {β V} hβ hβ' S T hS hT hV => ?_⟩
  let F (d : ℕ) := divisorHarmonicWeight r d * (d : ℝ)^β
  have hF (d : ℕ) : 0 ≤ F d :=
    mul_nonneg (divisorHarmonicWeight_nonneg r d) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hF₁ : F 1=1 := by simp [F,divisorHarmonicWeight_one]
  have hMul {d e : ℕ} (hh : d.Coprime e) : F (d*e)=F d*F e := by
    dsimp only [F]
    rw [divisorHarmonicWeight_mul r hh,Nat.cast_mul,Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    ring
  have hβ1 : β < 1 := hβ'.trans_lt (by norm_num)
  obtain ⟨_,hProd⟩ := EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
    hF₁ (fun h => hMul h) (fun hp => divisorHarmonicWeight_local_summable r hβ1 hp) S
  have hPrime : S.filter Nat.Prime=S := filter_eq_self.mpr hS
  have hSum : (∑ d ∈ T, F d) ≤ ∏ p ∈ S, ∑' j : ℕ, F (p^j) := by
    calc
      _ = ∑ d ∈ T.subtype (fun d => d ∈ Nat.factoredNumbers S), F d := (sum_subtype_of_mem F hT).symm
      _ ≤ ∑' d : Nat.factoredNumbers S, F d := hProd.summable.sum_le_tsum _ (fun d _ => hF d)
      _ = _ := by rw [hProd.tsum_eq,hPrime]
  have hLocal (p : ℕ) (hp : p ∈ S) : (∑' j, F (p^j)) ≤ Real.exp (C*(p : ℝ)^(β-1)) := by
    have hpp := hS p hp
    have hp₂ : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    have hp₀ : 0 < (p : ℝ) := by linarith
    have hSq : 4/3 ≤ Real.sqrt (p : ℝ) := by
      nlinarith [Real.sq_sqrt hp₀.le,Real.sqrt_nonneg (p : ℝ)]
    have hq : (p : ℝ)^(β-1) ≤ 3/4 := by
      refine (Real.rpow_le_rpow_of_exponent_le (by linarith) (show β-1 ≤ -(1/2) by linarith)).trans ?_
      rw [Real.rpow_neg hp₀.le,← Real.sqrt_eq_rpow]
      exact (inv_le_iff_one_le_mul₀ (by linarith)).mpr (by linarith)
    simp_rw [F,divisorHarmonicWeight_prime_power r hpp]
    exact hEuler _ (Real.rpow_pos_of_pos hp₀ _) hq
  have hPt (d : ℕ) (hd : d ∈ T) : (d.divisors.card : ℝ)^r/(d : ℝ) ≤ Real.exp (-β*V)*F d := by
    have hdp := (Real.exp_pos _).trans_le (hV d hd)
    have hlog := Real.log_le_log (Real.exp_pos V) (hV d hd)
    rw [Real.log_exp] at hlog
    have he : 1 ≤ Real.exp (-β*V)*(d : ℝ)^β := by
      rw [Real.rpow_def_of_pos hdp,← Real.exp_add,Real.one_le_exp_iff]
      nlinarith only [mul_nonneg hβ (sub_nonneg.mpr hlog)]
    change divisorHarmonicWeight r d ≤ _
    exact (le_mul_of_one_le_right (divisorHarmonicWeight_nonneg r d) he).trans_eq (by dsimp only [F]; ring)
  calc
    _ ≤ ∑ d ∈ T, Real.exp (-β*V)*F d := sum_le_sum hPt
    _ = Real.exp (-β*V)*(∑ d ∈ T, F d) := by rw [mul_sum]
    _ ≤ Real.exp (-β*V)*(∏ p ∈ S, ∑' j : ℕ, F (p^j)) :=
      mul_le_mul_of_nonneg_left hSum (Real.exp_nonneg _)
    _ ≤ Real.exp (-β*V)*(∏ p ∈ S, Real.exp (C*(p : ℝ)^(β-1))) :=
      mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun p _ => tsum_nonneg fun _ => hF _) hLocal)
        (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_sum,← Real.exp_add,mul_sum]

end
end B22BalancedDivisorPrimeSupport

end
