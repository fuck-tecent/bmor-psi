import Conjectures.Goldbach.AlpogeRouteRatiosSqrtMellinShortenedExterior.Scalar

/- The conductor normalization and parity assembly follow AlpogeRouteRatiosSqrtMellinTotalExterior, 7040784bc0bc66df, with new scalar bounds at the shorter height. -/
open Finset

namespace ShortCutConductor

theorem inv_sq_sum (N : ℕ) (hN : 1 ≤ N) :
    (∑ q ∈ N.divisors.filter (fun q => 3 ≤ q), ((q : ℝ) ^ 2)⁻¹) ≤ 2 := by
  let f (q : ℕ) : ℝ := (q : ℝ)⁻¹
  let D := N.divisors.filter fun q => 3 ≤ q
  have hsub : D ⊆ Ico 1 (N + 1) := by
    intro q hq
    obtain ⟨hqN, h3⟩ := mem_filter.mp hq
    exact mem_Ico.mpr ⟨by omega, Nat.lt_succ_of_le
      (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hqN))⟩
  have hpoint (q : ℕ) (hq : q ∈ Ico 1 (N + 1)) :
      ((q : ℝ) ^ 2)⁻¹ ≤ 2 * (f q - f (q + 1)) := by
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (mem_Ico.mp hq).1
    dsimp [f]
    push_cast
    field_simp
    linarith
  calc
    _ ≤ ∑ q ∈ Ico 1 (N + 1), ((q : ℝ) ^ 2)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => by positivity)
    _ ≤ ∑ q ∈ Ico 1 (N + 1), 2 * (f q - f (q + 1)) := sum_le_sum hpoint
    _ = 2 * (f 1 - f (N + 1)) := by
      rw [← mul_sum, sum_Ico_eq_sub _ (show 1 ≤ N + 1 by omega)]
      simp only [sum_range_sub', sub_sub_sub_cancel_left]
    _ ≤ 2 := by
      have : 0 ≤ f (N + 1) := by dsimp [f]; positivity
      simp only [f, Nat.cast_one, inv_one] at *
      linarith

theorem normalized_weight (N : ℕ) (hN : 4096 ≤ N) (η : ℝ) (hη : η ≤ 1 / 16)
    (hbudget : ((N : ℝ) / (N.totient : ℝ)) *
        (∑ q ∈ N.divisors, ((q : ℝ) / (N : ℝ)) ^ (1 / 2 : ℝ)) ≤
      64 * (N : ℝ) ^ (1 / 16 : ℝ)) :
    (N : ℝ) ^ (2 * η) / (N.totient : ℝ) ≤ 1 := by
  have hx : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hx₁ : 1 ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have ht : 0 < (N.totient : ℝ) := by
    exact_mod_cast (Nat.totient_pos.mpr (show 0 < N by omega))
  have hsum : (1 : ℝ) ≤ ∑ q ∈ N.divisors, ((q : ℝ) / (N : ℝ)) ^ (1 / 2 : ℝ) := by
    have hmem : N ∈ N.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩
    calc
      _ = ((N : ℝ) / (N : ℝ)) ^ (1 / 2 : ℝ) := by rw [div_self hx.ne', Real.one_rpow]
      _ ≤ _ := single_le_sum (fun d _ => Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg d) hx.le) _) hmem
  have hratio : (N : ℝ) / (N.totient : ℝ) ≤ 64 * (N : ℝ) ^ (1 / 16 : ℝ) := by
    exact (le_mul_of_one_le_right (div_nonneg hx.le ht.le) hsum).trans hbudget
  have hx4096 : (4096 : ℝ) ≤ N := by exact_mod_cast hN
  have hs : (64 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    apply Real.le_sqrt_of_sq_le
    norm_num only [show (64 : ℝ) ^ 2 = 4096 by norm_num]
    exact hx4096
  have hcomp : (64 : ℝ) ≤ (N : ℝ) ^ (1 - 2 * η - 1 / 16 : ℝ) :=
    hs.trans (Real.rpow_le_rpow_of_exponent_le hx₁ (by linarith))
  have hratio' : (N : ℝ) / (N.totient : ℝ) ≤ (N : ℝ) ^ (1 - 2 * η : ℝ) := by
    apply hratio.trans
    calc
      _ ≤ (N : ℝ) ^ (1 - 2 * η - 1 / 16 : ℝ) * (N : ℝ) ^ (1 / 16 : ℝ) :=
        mul_le_mul_of_nonneg_right hcomp (Real.rpow_nonneg hx.le _)
      _ = _ := by rw [← Real.rpow_add hx]; congr 1; ring
  apply (div_le_one ht).mpr
  have hh := (div_le_iff₀ ht).mp hratio'
  have hpower : (N : ℝ) ^ (2 * η) * (N : ℝ) ^ (1 - 2 * η : ℝ) = N := by
    rw [← Real.rpow_add hx, show 2 * η + (1 - 2 * η) = 1 by ring, Real.rpow_one]
  apply (mul_le_mul_iff_of_pos_right (Real.rpow_pos_of_pos hx (1 - 2 * η))).mp
  rw [hpower]
  exact hh.trans_eq (mul_comm _ _)

end ShortCutConductor

namespace ShortCutConductor

theorem total (N : ℕ) (hN : 4096 ≤ N) {η : ℝ} (hη : 0 < η)
    (hη' : η ≤ 1 / 16) (F : ℕ → ℝ)
    (hbudget : ((N : ℝ) / (N.totient : ℝ)) *
        (∑ q ∈ N.divisors, ((q : ℝ) / (N : ℝ)) ^ (1 / 2 : ℝ)) ≤
      64 * (N : ℝ) ^ (1 / 16 : ℝ))
    (hF : ∀ q ≥ 3, F q ≤ (2 : ℝ) ^ (-94 : ℝ) / ((q : ℝ) ^ 2 * η ^ 2)) :
    (N : ℝ) ^ (2 * η) / (N.totient : ℝ) *
        (∑ q ∈ N.divisors.filter (fun q => 3 ≤ q), F q) ≤ (2 : ℝ) ^ (-90 : ℝ) / η ^ 2 := by
  let D := N.divisors.filter fun q => 3 ≤ q
  let C := (2 : ℝ) ^ (-94 : ℝ) / η ^ 2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hs : (∑ q ∈ D, F q) ≤ C * 2 := by
    calc
      _ ≤ ∑ q ∈ D, C * ((q : ℝ) ^ 2)⁻¹ := by
        apply sum_le_sum
        intro q hq
        have hq3 := (mem_filter.mp hq).2
        have hh := hF q hq3
        simpa only [C, div_eq_mul_inv, mul_inv_rev, mul_assoc] using hh
      _ = C * ∑ q ∈ D, ((q : ℝ) ^ 2)⁻¹ := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (inv_sq_sum N (by omega)) hC
  have hw := normalized_weight N hN η hη' hbudget
  calc
    _ ≤ ((N : ℝ) ^ (2 * η) / (N.totient : ℝ)) * (C * 2) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ ≤ C * 2 := mul_le_of_le_one_left (by positivity) hw
    _ = (2 : ℝ) ^ (-93 : ℝ) / η ^ 2 := by
      dsimp only [C]
      rw [div_mul_eq_mul_div, ← Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0)]
      norm_num
    _ ≤ _ := div_le_div_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)) (sq_nonneg _)

end ShortCutConductor

open MeasureTheory
open scoped Classical

namespace ShortCutCombine

theorem parity_count_le (q : ℕ) [NeZero q] :
    let num := fun e : ℕ => (Finset.univ.filter (fun χ : DirichletCharacter ℂ q =>
      χ.IsPrimitive ∧ χ (-1 : ZMod q) = (-1 : ℂ) ^ e)).card
    num 0 + num 1 ≤ q := by
  dsimp only
  let P (e : ℕ) : Finset (DirichletCharacter ℂ q) := Finset.univ.filter (fun χ =>
    χ.IsPrimitive ∧ χ (-1 : ZMod q) = (-1 : ℂ) ^ e)
  change (P 0).card + (P 1).card ≤ q
  have hd : Disjoint (P 0) (P 1) := by
    rw [Finset.disjoint_left]
    intro χ h₀ h₁
    have he := (Finset.mem_filter.mp h₀).2.2
    have ho := (Finset.mem_filter.mp h₁).2.2
    rw [pow_zero] at he
    rw [pow_one] at ho
    exact (by norm_num : (1 : ℂ) ≠ -1) (he.symm.trans ho)
  rw [← Finset.card_union_of_disjoint hd]
  have h : (P 0 ∪ P 1).card ≤ Fintype.card (DirichletCharacter ℂ q) := Finset.card_le_univ _
  rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q] at h
  exact h.trans (Nat.totient_le q)

theorem norm_parity_coefficients_le (q : ℕ) [NeZero q] :
    let num := fun e : ℕ => (Finset.univ.filter (fun χ : DirichletCharacter ℂ q =>
      χ.IsPrimitive ∧ χ (-1 : ZMod q) = (-1 : ℂ) ^ e)).card
    ‖(num 0 : ℂ)‖ + ‖-(num 1 : ℂ)‖ ≤ (q : ℝ) := by
  dsimp only
  simp only [norm_neg, Complex.norm_natCast]
  exact_mod_cast parity_count_le q

theorem reflected_eq (W x₀ y₀ x₁ y₁ K : ℂ) (n₀ n₁ : ℕ) :
    W * ((n₀ : ℂ) * x₀ * y₀ - (n₁ : ℂ) * x₁ * y₁) * K =
      W * ((n₀ : ℂ) * x₀ * y₀ + (-(n₁ : ℂ)) * x₁ * y₁) * K := by ring

/-- Integrate the two norms over the same exterior and use their separate bounds. -/
theorem exterior_le {α : Type*} [MeasureSpace α] {f g : α → ℂ} {E : Set α}
    (hf : Integrable f) (hg : Integrable g) {q η : ℝ}
    (hq : 0 < q) (hη : 0 < η)
    (hfE : (∫ p in E, ‖f p‖) ≤ 1 / ((2 : ℝ)^100 * q^2 * η^2))
    (hgE : (∫ p in E, ‖g p‖) ≤ (2 : ℝ)^(-95 : ℝ) / (q^2 * η^2)) :
    (∫ p in E, ‖f p‖ + ‖g p‖) ≤ (2 : ℝ)^(-94 : ℝ) / (q^2 * η^2) := by
  rw [integral_add hf.norm.integrableOn hg.norm.integrableOn]
  refine (add_le_add hfE hgE).trans ?_
  have hpow (n : ℕ) : (2 : ℝ)^(-(n : ℝ)) = 1 / (2 : ℝ)^n := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div]
  have hpow95 : (2 : ℝ)^(-95 : ℝ) = 1 / (2 : ℝ)^95 := by
    calc
      _ = (2 : ℝ)^(-((95 : ℕ) : ℝ)) := congrArg (fun y : ℝ => (2 : ℝ)^y) (by norm_num)
      _ = _ := hpow 95
  have hpow94 : (2 : ℝ)^(-94 : ℝ) = 1 / (2 : ℝ)^94 := by
    calc
      _ = (2 : ℝ)^(-((94 : ℕ) : ℝ)) := congrArg (fun y : ℝ => (2 : ℝ)^y) (by norm_num)
      _ = _ := hpow 94
  rw [hpow95, hpow94]
  have hd : 0 < q^2 * η^2 := by positivity
  calc
    _ = (1/(2:ℝ)^100 + 1/(2:ℝ)^95) / (q^2 * η^2) := by
      field_simp [hq.ne', hη.ne']
    _ ≤ _ := div_le_div_of_nonneg_right (by norm_num) hd.le

private theorem euler_factor_bound {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    {p : ℕ} (hp : p.Prime) :
    0 ≤ (1+(p : ℝ)^(-1+δ))*(1+(p : ℝ)^(-1-δ))/(1-1/(p : ℝ))^2 ∧
    (1+(p : ℝ)^(-1+δ))*(1+(p : ℝ)^(-1-δ))/(1-1/(p : ℝ))^2 ≤ (p : ℝ)^4 := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp1 : (1 : ℝ) ≤ p := by linarith
  have hp0 : (0 : ℝ) ≤ p := by positivity
  have hhalf : (1/2 : ℝ) ≤ 1 - 1/(p:ℝ) := by
    linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) h2]
  have hden : 0 < (1-1/(p:ℝ))^2 := sq_pos_of_pos (by linarith)
  have hm := Real.rpow_le_one_of_one_le_of_nonpos hp1 (by linarith : -1+δ ≤ 0)
  have hn := Real.rpow_le_one_of_one_le_of_nonpos hp1 (by linarith : -1-δ ≤ 0)
  have hnum : (1+(p : ℝ)^(-1+δ))*(1+(p : ℝ)^(-1-δ)) ≤ 4 := by
    have h := mul_le_mul (show 1+(p:ℝ)^(-1+δ)≤2 by linarith)
      (show 1+(p:ℝ)^(-1-δ)≤2 by linarith) (by positivity) (by norm_num : (0:ℝ)≤2)
    norm_num at h
    exact h
  have hsq := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/2) hhalf 2
  have hpow : (16 : ℝ) ≤ (p : ℝ)^4 := by
    simpa only [show (2:ℝ)^4=16 by norm_num] using pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) h2 4
  refine ⟨by positivity, (div_le_iff₀ hden).mpr ?_⟩
  calc
    _ ≤ 4 := hnum
    _ ≤ 16 * (1-1/(p:ℝ))^2 := by linarith
    _ ≤ _ := by
      rw [mul_comm ((p:ℝ)^4) ((1-1/(p:ℝ))^2), mul_comm (16:ℝ) ((1-1/(p:ℝ))^2)]
      exact mul_le_mul_of_nonneg_left hpow hden.le

theorem euler_bound (q : ℕ) (hq : 0 < q) {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) :
    let B := 20 * ∏ p ∈ q.primeFactors,
      (1+(p : ℝ)^(-1+δ))*(1+(p : ℝ)^(-1-δ))/(1-1/(p : ℝ))^2
    0 ≤ B ∧ B ≤ 20 * (q : ℝ)^4 := by
  dsimp only
  have he (p : ℕ) (hp : p ∈ q.primeFactors) := euler_factor_bound hδ hδ' (Nat.prime_of_mem_primeFactors hp)
  constructor
  · exact mul_nonneg (by norm_num) (Finset.prod_nonneg (fun p hp => (he p hp).1))
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine (Finset.prod_le_prod₀ (fun p hp => (he p hp).1) (fun p hp => (he p hp).2)).trans ?_
    rw [Finset.prod_pow]
    apply pow_le_pow_left₀ (by positivity)
    rw [← Nat.cast_prod]
    exact Nat.cast_le.mpr (Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q))

end ShortCutCombine

theorem ShortCutAssembly.assemble
    (actual : (by
  classical
  exact
    let sinc : ℝ → ℝ := fun x =>
      if x=1 then 1 else Real.sin (Real.pi*(x-1))/(Real.pi*(x-1))
    let w : ℝ → ℂ := fun x => ((Real.exp (20*(1-x))*(sinc x)^2 : ℝ) : ℂ)
    let W : ℂ → ℂ → ℂ := fun s t =>
      Complex.Gamma (s+1/2) * Complex.Gamma (t+1/2) /
        Complex.Gamma (s+t+1) * mellin w (s+t+1)
    let point := fun (η y : ℝ) => ((1/2+η : ℝ) : ℂ)+(y : ℂ)*Complex.I
    let S := fun (q : ℕ) [NeZero q] (s t : ℂ) =>
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
        χ (-1 : ZMod q) * (deriv χ.LFunction s / χ.LFunction s) *
          (deriv (χ⁻¹).LFunction t / (χ⁻¹).LFunction t)
    let k : ℝ := 5/4
    let A := fun (a b x : ℝ) =>
      a/k + (5*a+b)*(x/k+1/k^2) +
      (4*a+5*b)*(x^2/k+2*x/k^2+2/k^3) +
      4*b*(x^3/k+3*x^2/k^2+6*x/k^3+6/k^4)
    ∀ (η : ℝ), 0 < η → η ≤ 1/16 → ∀ (q : ℕ) [NeZero q], 3 ≤ q →
      let L := Real.log (2*(q : ℝ))
      let m := 3/(2*η)-1
      let a := 2+5*(3/2-η)+m*(4+L/2)
      let b := m/4
      let f := fun p : ℝ × ℝ => W (point η p.1) (point η p.2) *
        S q (point η p.1) (point η p.2)
      MeasureTheory.Integrable f ∧ ∀ T : ℝ, 0 ≤ T →
        (∫ p : ℝ × ℝ in {p : ℝ × ℝ | T < |p.1| ∨ T < |p.2|}, ‖f p‖) ≤
          8 * Real.exp 20 * (20 : ℝ)^(-2-2*η) * (q : ℝ) *
            Real.exp (-k*T) * A a b 0 * A a b T))
    (reflected : (by
  classical
  exact
    let ζq := fun (q : ℕ) (s : ℂ) => riemannZeta s * ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s))
    let Aq := fun (q : ℕ) (a b c d : ℂ) => ∏' p : ℕ, if Nat.Prime p ∧ ¬ p ∣ q then ((1 - (p : ℂ) ^ (-c - d)) * (1 - (p : ℂ) ^ (-a - d) - (p : ℂ) ^ (-b - c) + (p : ℂ) ^ (-c - d))) / ((1 - (p : ℂ) ^ (-a - d)) * (1 - (p : ℂ) ^ (-b - c))) else 1
    let K := fun (q : ℕ) (s t : ℂ) =>
      ζq q (2-s-t) * ζq q (s+t) * Aq q (1-t) (1-s) s t /
        (∏ p ∈ q.primeFactors, (1-1/(p : ℂ)))^2
    let B := fun (q : ℕ) (δ : ℝ) => 20 * ∏ p ∈ q.primeFactors,
      (1+(p : ℝ)^(-1+δ))*(1+(p : ℝ)^(-1-δ))/(1-1/(p : ℝ))^2
    let sinc : ℝ → ℝ := fun x =>
      if x=1 then 1 else Real.sin (Real.pi*(x-1))/(Real.pi*(x-1))
    let w : ℝ → ℂ := fun x => ((Real.exp (20*(1-x))*(sinc x)^2 : ℝ) : ℂ)
    let W : ℂ → ℂ → ℂ := fun s t =>
      Complex.Gamma (s+1/2) * Complex.Gamma (t+1/2) /
        Complex.Gamma (s+t+1) * mellin w (s+t+1)
    let X := fun (q e : ℕ) (s : ℂ) => ((q : ℂ)/(Real.pi : ℂ))^(1/2-s) *
      Complex.Gamma ((1-s+(e : ℂ))/2) / Complex.Gamma ((s+(e : ℂ))/2)
    let point := fun (η y : ℝ) => ((1/2+η : ℝ) : ℂ)+(y : ℂ)*Complex.I
    let k : ℝ := 5/4
    let A := fun x : ℝ => (1+x)^2/k+2*(1+x)/k^2+2/k^3
    ∀ (q : ℕ), 3 ≤ q → ∀ (η T : ℝ), 0 < η → η ≤ 1/16 → 0 ≤ T →
      ∀ (m₀ m₁ : ℂ),
        let f := fun p : ℝ × ℝ =>
          let s := point η p.1
          let t := point η p.2
          W s t * (m₀*X q 0 s*X q 0 t + m₁*X q 1 s*X q 1 t) * K q s t
        MeasureTheory.Integrable f ∧
        (∫ p : ℝ × ℝ in {p : ℝ × ℝ | T < |p.1| ∨ T < |p.2|}, ‖f p‖) ≤
          128 * Real.pi * Real.exp 24 * (20 : ℝ)^(-2-2*η) *
            ((q : ℝ)/Real.pi)^(-2*η) * (‖m₀‖+‖m₁‖) * B q (2*η) *
            (1+1/(2*η)) * (1/(2*η)+8/7) * Real.exp (-k*T) * A 0 * A T))
    (budget : ∀ (N : ℕ), 2 ≤ N → ∀ s : ℝ, (1/2 : ℝ) ≤ s →
  ((N : ℝ) / (N.totient : ℝ)) *
    (∑ q ∈ N.divisors, ((q : ℝ) / (N : ℝ)) ^ s) ≤
    64 * (N : ℝ) ^ (1/16 : ℝ)) : (by
  classical
  exact
    let ζq := fun (q : ℕ) (s : ℂ) => riemannZeta s * ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s))
    let Aq := fun (q : ℕ) (a b c d : ℂ) => ∏' p : ℕ, if Nat.Prime p ∧ ¬ p ∣ q then ((1 - (p : ℂ) ^ (-c - d)) * (1 - (p : ℂ) ^ (-a - d) - (p : ℂ) ^ (-b - c) + (p : ℂ) ^ (-c - d))) / ((1 - (p : ℂ) ^ (-a - d)) * (1 - (p : ℂ) ^ (-b - c))) else 1
    let K := fun (q : ℕ) (s t : ℂ) =>
      ζq q (2-s-t) * ζq q (s+t) * Aq q (1-t) (1-s) s t /
        (∏ p ∈ q.primeFactors, (1-1/(p : ℂ)))^2
    let B := fun (q : ℕ) (δ : ℝ) => 20 * ∏ p ∈ q.primeFactors,
      (1+(p : ℝ)^(-1+δ))*(1+(p : ℝ)^(-1-δ))/(1-1/(p : ℝ))^2
    let sinc : ℝ → ℝ := fun x =>
      if x=1 then 1 else Real.sin (Real.pi*(x-1))/(Real.pi*(x-1))
    let w : ℝ → ℂ := fun x => ((Real.exp (20*(1-x))*(sinc x)^2 : ℝ) : ℂ)
    let W : ℂ → ℂ → ℂ := fun s t =>
      Complex.Gamma (s+1/2) * Complex.Gamma (t+1/2) /
        Complex.Gamma (s+t+1) * mellin w (s+t+1)
    let X := fun (q e : ℕ) (s : ℂ) => ((q : ℂ)/(Real.pi : ℂ))^(1/2-s) *
      Complex.Gamma ((1-s+(e : ℂ))/2) / Complex.Gamma ((s+(e : ℂ))/2)
    let point := fun (η y : ℝ) => ((1/2+η : ℝ) : ℂ)+(y : ℂ)*Complex.I
    let S := fun (q : ℕ) [NeZero q] (s t : ℂ) =>
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
        χ (-1 : ZMod q) * (deriv χ.LFunction s / χ.LFunction s) *
          (deriv (χ⁻¹).LFunction t / (χ⁻¹).LFunction t)
    let num := fun (q : ℕ) [NeZero q] (e : ℕ) =>
      (Finset.univ.filter (fun χ : DirichletCharacter ℂ q =>
        χ.IsPrimitive ∧ χ (-1 : ZMod q) = (-1 : ℂ)^e)).card
    let exterior := fun (q : ℕ) [NeZero q] (η : ℝ) =>
      let T := 30*Real.log (2*(q : ℝ))+60
      ∫ p : ℝ × ℝ in {p : ℝ × ℝ | T < |p.1| ∨ T < |p.2|},
        let s := point η p.1
        let t := point η p.2
        ‖W s t * S q s t‖ +
        ‖W s t * ((num q 0 : ℂ)*X q 0 s*X q 0 t -
          (num q 1 : ℂ)*X q 1 s*X q 1 t) * K q s t‖
    ∀ η : ℝ, 0 < η → η ≤ 1/16 → ∀ N : ℕ, 4000000000000000000 ≤ N →
      let D := N.divisors.filter (fun q => 3 ≤ q)
      (N : ℝ)^(2*η) / (N.totient : ℝ) *
        (∑ q ∈ D, if hq : q = 0 then 0 else
          @exterior q ⟨hq⟩ η) ≤ (2 : ℝ)^(-90 : ℝ)/η^2) := by
  classical
  intro ζq Aq K B sinc w W X point S num exterior η hη hη₁ N hN D
  let F (q : ℕ) := if hq : q = 0 then 0 else @exterior q ⟨hq⟩ η
  have hF (q : ℕ) (hq : 3 ≤ q) :
      F q ≤ (2 : ℝ) ^ (-94 : ℝ) / ((q : ℝ) ^ 2 * η ^ 2) := by
    have hne : q ≠ 0 := by omega
    let : NeZero q := ⟨hne⟩
    simp only [F, dite_eq_right hne]
    have hqR : (3 : ℝ) ≤ q := by exact_mod_cast hq
    have hq0 : (0 : ℝ) < q := by linarith
    let T := 30 * Real.log (2 * (q : ℝ))+60
    have hT : 0 ≤ T := by
      dsimp [T]
      have hl : 0 ≤ Real.log (2*(q:ℝ)) := Real.log_nonneg (by linarith)
      linarith
    let c₀ : ℂ := (num q 0 : ℕ)
    let c₁ : ℂ := -((num q 1 : ℕ) : ℂ)
    let fa (p : ℝ × ℝ) := W (point η p.1) (point η p.2) * S q (point η p.1) (point η p.2)
    let fr (p : ℝ × ℝ) :=
      let s := point η p.1
      let t := point η p.2
      W s t * (c₀ * X q 0 s * X q 0 t + c₁ * X q 1 s * X q 1 t) * K q s t
    have hactual := actual η hη hη₁ q hq
    have hreflected := reflected
      q hq η T hη hη₁ hT c₀ c₁
    have hA0 : MeasureTheory.Integrable fa := hactual.1
    have hR0 : MeasureTheory.Integrable fr := hreflected.1
    let U : Set (ℝ × ℝ) := {p | T < |p.1| ∨ T < |p.2|}
    have hAb : (∫ p in U, ‖fa p‖) ≤ 1 / ((2 : ℝ) ^ 100 * (q : ℝ) ^ 2 * η ^ 2) :=
      (hactual.2 T hT).trans (ShortCutActual.bound (q : ℝ) η hqR hη hη₁)
    have hn : ‖c₀‖ + ‖c₁‖ ≤ (q : ℝ) := ShortCutCombine.norm_parity_coefficients_le q
    have hB : 0 ≤ B q (2 * η) ∧ B q (2 * η) ≤ 20 * (q : ℝ) ^ 4 :=
      ShortCutCombine.euler_bound q (by omega) (by positivity) (by linarith)
    have hRb : (∫ p in U, ‖fr p‖) ≤ (2 : ℝ) ^ (-95 : ℝ) / ((q : ℝ) ^ 2 * η ^ 2) :=
      hreflected.2.trans (ShortCutReflected.bound hqR hη hη₁ (by positivity) hn hB.1 hB.2)
    have hsum := ShortCutCombine.exterior_le hA0 hR0 hq0 hη hAb hRb
    change (∫ p in U, ‖fa p‖ +
      ‖W (point η p.1) (point η p.2) *
        ((num q 0 : ℂ) * X q 0 (point η p.1) * X q 0 (point η p.2) -
          (num q 1 : ℂ) * X q 1 (point η p.1) * X q 1 (point η p.2)) *
        K q (point η p.1) (point η p.2)‖) ≤ _
    simp_rw [ShortCutCombine.reflected_eq]
    exact hsum
  exact ShortCutConductor.total N (by omega) hη hη₁ F
    (budget N (by omega) (1 / 2) le_rfl) hF
