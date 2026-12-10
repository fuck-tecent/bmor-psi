import Mathlib
open Finset Filter
theorem Conjectures.Goldbach.AlpogeWangLichtmanPrimeSupportEulerBudget : (by
  classical
  exact
    ∀ σ ε : ℝ, 0 < σ → 0 < ε →
      ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 0 < m →
        let a := fun h : ℕ =>
          if 0 < h ∧ h.primeFactors ⊆ m.primeFactors then (h : ℝ)^(-σ) else 0
        Summable a ∧
        (∑' h : ℕ, a h) = ∏ p ∈ m.primeFactors, (1-(p : ℝ)^(-σ))⁻¹ ∧
        (∑' h : ℕ, a h) ≤ C * (m : ℝ)^ε) := by
  classical
  intro σ ε hσ hε
  let f (h:ℕ) := (h:ℝ)^(-σ)
  let B := (1-f 2)⁻¹
  have hf (p:ℕ) : 0 ≤ f p := Real.rpow_nonneg (Nat.cast_nonneg p) _
  have hlt {p:ℕ} (hp:p.Prime) : f p < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (neg_lt_zero.mpr hσ)
  have hpos : 0 < 1-f 2 := sub_pos.mpr (hlt Nat.prime_two)
  have hB : 1 ≤ B := (one_le_inv₀ hpos).mpr (sub_le_self _ (hf _))
  obtain ⟨P,hP⟩ := tendsto_atTop_atTop.mp ((tendsto_rpow_atTop hε).comp (tendsto_natCast_atTop_atTop (R:=ℝ))) B
  refine ⟨B^P, pow_pos (by linarith) _,?_⟩
  intro m hm a
  have hpow (p n:ℕ) : f (p^n) = f p ^ n := by
    dsimp only [f]
    rw [Nat.cast_pow,←Real.rpow_natCast_mul (Nat.cast_nonneg p),mul_comm (n:ℝ),Real.rpow_mul_natCast (Nat.cast_nonneg p)]
  have geom {p:ℕ} (hp:p.Prime) := hasSum_geometric_of_lt_one (hf p) (hlt hp)
  have hs := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
    (f:=f) (by simp [f]) (fun {u v} _ => by simp only [f,Nat.cast_mul,Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)])
    (fun {p} hp => by simpa only [hpow,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (hf p) _)] using (geom hp).summable)
    m.primeFactors).2
  have hs' := (hasSum_subtype_iff_indicator (s:=Nat.factoredNumbers m.primeFactors) (f:=f)).mp hs
  have ha : a = (Nat.factoredNumbers m.primeFactors).indicator f := by
    funext n
    simp only [a,Set.indicator_apply,Nat.mem_factoredNumbers_iff_primeFactors_subset,Nat.pos_iff_ne_zero,f]
  rw [←ha] at hs'
  have hprod : (∑' h:ℕ, a h) = ∏ p ∈ m.primeFactors,(1-f p)⁻¹ := by
    rw [hs'.tsum_eq, filter_true_of_mem (fun p hp => Nat.prime_of_mem_primeFactors hp)]
    apply prod_congr rfl
    intro p hp
    simpa only [hpow] using (geom (Nat.prime_of_mem_primeFactors hp)).tsum_eq
  refine ⟨hs'.summable,hprod,?_⟩
  rw [hprod]
  have hle {p:ℕ} (hp:p.Prime) : (1-f p)⁻¹ ≤ B := by
    apply inv_le_inv₀ (sub_pos.mpr (hlt hp)) hpos |>.mpr
    have H : f p ≤ f 2 := Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast hp.two_le) (by linarith)
    linarith
  have bound (p) (hp:p ∈ m.primeFactors) : (1-f p)⁻¹ ≤ (if p < P then B else 1)*(p:ℝ)^ε := by
    have h := Nat.prime_of_mem_primeFactors hp
    by_cases h' : p < P
    · rw [if_pos h']
      exact (hle h).trans (le_mul_of_one_le_right (by linarith) (Real.one_le_rpow (by exact_mod_cast h.one_le) hε.le))
    · rw [if_neg h',one_mul]
      exact (hle h).trans (hP _ (le_of_not_gt h'))
  have small : (∏ p ∈ m.primeFactors, if p < P then B else 1) ≤ B^P := by
    rw [←prod_filter,prod_const]
    apply pow_le_pow_right₀ hB
    simpa only [card_range] using card_le_card (show m.primeFactors.filter (· < P) ⊆ range P from fun p hp => mem_range.mpr (mem_filter.mp hp).2)
  have large : (∏ p ∈ m.primeFactors, (p:ℝ)^ε) ≤ (m:ℝ)^ε := by
    rw [Real.finsetProd_rpow _ _ (fun _ _ => Nat.cast_nonneg _) ε]
    apply Real.rpow_le_rpow (by positivity) _ hε.le
    have hp : ((∏ p ∈ m.primeFactors, p : ℕ):ℝ) ≤ (m:ℝ) := by exact_mod_cast Nat.le_of_dvd hm m.prod_primeFactors_dvd
    simpa only [Nat.cast_prod] using hp
  calc
    _ ≤ ∏ p ∈ m.primeFactors, (if p < P then B else 1)*(p:ℝ)^ε :=
      Finset.prod_le_prod₀ (fun p hp => inv_nonneg.mpr (sub_pos.mpr (hlt (Nat.prime_of_mem_primeFactors hp))).le) bound
    _ ≤ _ := by rw [prod_mul_distrib]; exact mul_le_mul small large (by positivity) (by positivity)