import Conjectures.Goldbach.KcOmegaSlicePoissonTv.Sources.MertensSmoothCoefficients

-- Source: KcOmegaMertensSmooth.Rankin by aaronzhu-dev.
section
open Finset Real Filter
open scoped BigOperators Topology

noncomputable section
namespace KcSmooth

def rankin (a : ℝ) (p : ℕ) : ℝ := Real.exp (a * Real.log (p : ℝ))

lemma tp_nonneg (b : ℤ) (p : ℕ) : 0 ≤ tp b p := by
  unfold tp
  split_ifs with h2 hodd hp
  · positivity
  · rfl
  · have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp.1
    exact div_nonneg (by linarith) (by nlinarith)
  · rfl

lemma rankin_one_le (a : ℝ) (ha : 0 ≤ a) (p : ℕ) : 1 ≤ rankin a p := by
  apply Real.one_le_exp
  exact mul_nonneg ha (Real.log_natCast_nonneg _)

lemma rankin_le_e (a : ℝ) (p : ℕ) (h : a * Real.log (p : ℝ) ≤ 1) :
    rankin a p ≤ Real.exp 1 := Real.exp_le_exp.mpr h

lemma sum_rankin_le (b : ℤ) (E : Finset ℕ) (a : ℝ) (ha : 0 ≤ a)
    (hE : ∀ p ∈ E, a * Real.log (p : ℝ) ≤ 1) :
    ∑ p ∈ E, tp b p * rankin a p ≤
      (∑ p ∈ E, tp b p) + 2*a*(∑ p ∈ E, tp b p * Real.log (p : ℝ)) := by
  calc ∑ p ∈ E, tp b p * rankin a p
      ≤ ∑ p ∈ E, tp b p * (1+2*a*Real.log (p : ℝ)) := by
        apply Finset.sum_le_sum
        intro p hp
        have h0 := mul_nonneg ha (Real.log_natCast_nonneg p)
        have h := Real.abs_exp_sub_one_le (x := a * Real.log (p : ℝ))
          (by rw [abs_of_nonneg h0]; exact hE p hp)
        rw [abs_of_nonneg h0] at h
        apply mul_le_mul_of_nonneg_left _ (tp_nonneg ..)
        unfold rankin
        linarith [(le_abs_self (Real.exp (a * Real.log (p : ℝ))-1)).trans h]
    _ = _ := by
      simp_rw [mul_add, mul_one]
      rw [Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro p _
      ring

lemma rankin_prod (a : ℝ) (d : ℕ) (hd : d ≠ 0) :
    ∏ p ∈ d.primeFactors, (rankin a p)^d.factorization p =
      Real.exp (a * Real.log (d : ℝ)) := by
  have hdprod : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ)^d.factorization p := by
    exact_mod_cast (show d = ∏ p ∈ d.primeFactors, p^d.factorization p from by
      simpa [Finsupp.prod, Nat.support_factorization] using (Nat.prod_factorization_pow_eq_self hd).symm)
  have hlog : Real.log (d : ℝ) = ∑ p ∈ d.primeFactors,
      (d.factorization p : ℝ)*Real.log (p : ℝ) := by
    rw [hdprod, Real.log_prod]
    · simp [Real.log_pow]
    · intro p hp
      exact pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)
  simp only [rankin, ← Real.exp_nat_mul, ← Real.exp_sum]
  congr 1
  rw [hlog, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  ring

lemma rankin_large (a y z : ℝ) (d : ℕ) (hd : 1 ≤ d) (ha : 0 ≤ a)
    (hy : 0 < y) (hz : y^z ≤ (d : ℝ)) :
    Real.exp (a*z*Real.log y) ≤ ∏ p ∈ d.primeFactors, rankin a p ^ d.factorization p := by
  rw [rankin_prod a d (by omega)]
  apply Real.exp_le_exp.mpr
  have h := Real.log_le_log (Real.rpow_pos_of_pos hy z) hz
  rw [Real.log_rpow hy] at h
  nlinarith [mul_le_mul_of_nonneg_left h ha]

lemma rankin_gap (R P : ℝ) (hR : 0 < R) (hRP : R < P) :
    ∃ Θ : ℝ, 0 < Θ ∧ Θ < 1 ∧
      ∀ᶠ L : ℝ in atTop, ∀ p : ℕ, P ≤ (p : ℝ) →
        ∀ a : ℝ, 0 ≤ a → a ≤ 2/Real.sqrt L →
          rankin a p ≤ Real.exp 1 → rankin a p*R ≤ Θ*(p : ℝ) := by
  let Θ := (R/P+1)/2
  have hP : 0 < P := lt_trans hR hRP
  have hdiv : 0 < R/P ∧ R/P < 1 := ⟨div_pos hR hP, (div_lt_one hP).mpr hRP⟩
  have hΘ0 : 0 < Θ := by dsimp [Θ]; linarith
  have hΘ1 : Θ < 1 := by dsimp [Θ]; linarith
  have hstrict : R < Θ*P := by dsimp [Θ]; field_simp; nlinarith
  let B := max P (Real.exp 1*R/Θ)
  have hlim : Tendsto (fun L : ℝ => Real.exp ((2/Real.sqrt L)*Real.log B)*R) atTop (𝓝 R) := by
    have ht : Tendsto (fun L : ℝ => 2/Real.sqrt L) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
    have ht' : Tendsto (fun L : ℝ => (2/Real.sqrt L)*Real.log B) atTop (𝓝 0) := by
      simpa using ht.mul_const (Real.log B)
    convert ((Real.continuous_exp.tendsto 0).comp ht').mul_const R using 1 <;> simp
  refine ⟨Θ, hΘ0, hΘ1, ?_⟩
  filter_upwards [hlim.eventually (gt_mem_nhds hstrict), eventually_gt_atTop 0] with L hL hL0
  intro p hp a ha haL hκ
  by_cases hpB : (p : ℝ) ≤ B
  · have hp0 : 0 < (p : ℝ) := lt_of_lt_of_le hP hp
    have hlogp := Real.log_le_log hp0 hpB
    have hsqrt : 0 ≤ 2/Real.sqrt L := by positivity
    have hlogp0 := Real.log_natCast_nonneg p
    have hκB : rankin a p ≤ Real.exp ((2/Real.sqrt L)*Real.log B) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul haL hlogp hlogp0 hsqrt
    calc rankin a p*R ≤ Real.exp ((2/Real.sqrt L)*Real.log B)*R := mul_le_mul_of_nonneg_right hκB hR.le
      _ ≤ Θ*P := hL.le
      _ ≤ Θ*(p : ℝ) := mul_le_mul_of_nonneg_left hp hΘ0.le
  · have hpB' : B < (p : ℝ) := not_le.mp hpB
    have hbp : Real.exp 1*R/Θ ≤ (p : ℝ) := (le_max_right ..).trans hpB'.le
    have hmain := (div_le_iff₀ hΘ0).mp hbp
    exact (mul_le_mul_of_nonneg_right hκ hR.le).trans (by nlinarith)

end KcSmooth

end

-- Source: KcOmegaMertensSmooth.FiniteBound by aaronzhu-dev.
section
open Finset Real
open scoped BigOperators

noncomputable section
namespace KcSmooth

lemma sum_sq_le (E : Finset ℕ) (hE : ∀ p ∈ E, Nat.Prime p)
    (κ : ℕ → ℝ) (hκ0 : ∀ p ∈ E, 0 ≤ κ p)
    (hκ : ∀ p ∈ E, κ p ≤ Real.exp 1) :
    ∑ p ∈ E, κ p^2/(p : ℝ)^2 ≤ 2*(Real.exp 1)^2 := by
  have he : E ⊆ Finset.Ioo 0 (E.sup id+1) := by
    intro p hp
    exact Finset.mem_Ioo.mpr ⟨(hE p hp).pos, Nat.lt_succ_of_le (Finset.le_sup (f := id) hp)⟩
  calc ∑ p ∈ E, κ p^2/(p : ℝ)^2
      ≤ ∑ p ∈ E, (Real.exp 1)^2*((p : ℝ)^2)⁻¹ := by
        apply Finset.sum_le_sum
        intro p hp
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hκ0 p hp) (hκ p hp) 2) (inv_nonneg.mpr (sq_nonneg _))
    _ = (Real.exp 1)^2*(∑ p ∈ E, ((p : ℝ)^2)⁻¹) := by rw [Finset.mul_sum]
    _ ≤ (Real.exp 1)^2*(∑ p ∈ Finset.Ioo 0 (E.sup id+1), ((p : ℝ)^2)⁻¹) := by
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg he (fun _ _ _ => by positivity)) (sq_nonneg _)
    _ ≤ _ := by
      have h := sum_Ioo_inv_sq_le (α := ℝ) 0 (E.sup id+1)
      norm_num at h
      nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg (Real.exp 1))]

def boundConst (R U Θ C : ℝ) : ℝ :=
  Real.exp 2 * Real.exp (R*C) * Real.exp (2*U^2*(Real.exp 1)^2/(1-Θ))

lemma finite_bound (flat : Bool) (b : ℤ) (E S : Finset ℕ) (κ : ℕ → ℝ)
    (R U Θ C m z B : ℝ) (r' : ℕ)
    (hb : b ≠ 0) (hR : 0 < R) (hU : 0 < U) (hΘ : 0 < Θ) (hΘ1 : Θ < 1)
    (hC : 1 ≤ C) (hm : 0 < m) (hz0 : 0 ≤ z) (hz1 : z < 1) (hB : 0 < B)
    (hr : (r' : ℝ) ≤ R*m)
    (hE : ∀ p ∈ E, Nat.Prime p) (h2 : Odd b → 2 ∈ E)
    (hκ : ∀ p ∈ E, 1 ≤ κ p) (hκe : ∀ p ∈ E, κ p ≤ Real.exp 1)
    (hκ2 : κ 2 ≤ Real.exp 1)
    (hsum : ∑ p ∈ E, tp b p*κ p ≤ (1-z)*m+C)
    (hord : flat = false → z ≤ 1-R/U ∧ ∀ p ∈ E, tp b p ≠ 0 → κ p*U ≤ Θ*(p : ℝ))
    (hs : ∀ d ∈ S, 1 ≤ d → ArithmeticFunction.cardFactors d = r'+vp b →
      weight flat b d ≠ 0 → ∀ p ∈ d.primeFactors, p ∈ E)
    (hprod : ∀ d ∈ S, 1 ≤ d → ArithmeticFunction.cardFactors d = r'+vp b →
      weight flat b d ≠ 0 → B ≤ ∏ p ∈ d.primeFactors, κ p ^ d.factorization p) :
    B * mr flat b (r'+vp b) S ≤
      Real.exp 1 * Real.exp (R*C) * Real.exp (2*U^2*(Real.exp 1)^2/(1-Θ)) *
        Real.exp (-z*(r' : ℝ)) * (m^r'/(r'.factorial : ℝ)) := by
  let n := (1-z)*m+C
  let υ := R/(1-z)
  have hn : 0 < n := by dsimp [n]; nlinarith [mul_pos (by linarith : 0 < 1-z) hm]
  have hυ : 0 < υ := div_pos hR (by linarith)
  have hrn : (r' : ℝ) ≤ υ*n := by
    have he : υ*((1-z)*m) = R*m := by dsimp [υ]; field_simp
    have hC0 : 0 ≤ C := by linarith
    have hmul := mul_nonneg hυ.le hC0
    dsimp [n]
    nlinarith
  have hυU : flat = false → υ ≤ U := by
    intro hf
    have hz := (hord hf).1
    apply (div_le_iff₀ (by linarith : 0 < 1-z)).mpr
    have h := (div_le_iff₀ hU).mp (show R/U ≤ 1-z by linarith)
    nlinarith
  have hmom := moment_bound flat b E κ n υ Θ r' hb hE h2 hκ hn hsum (by
    intro hf
    refine ⟨hυ, hΘ, hΘ1, hrn, ?_⟩
    intro p hp htp
    exact (mul_le_mul_of_nonneg_left (hυU hf) (le_trans (by norm_num) (hκ p hp))).trans ((hord hf).2 p hp htp))
  have htr := transfer flat b E S κ (r'+vp b) B hB hE hκ hs hprod
  have hpref : (if Even b then 1 else κ 2/2) ≤ Real.exp 1 := by
    split_ifs
    · exact Real.one_le_exp (by norm_num)
    · linarith [Real.exp_pos (1 : ℝ)]
  have hpref0 : 0 ≤ (if Even b then 1 else κ 2/2) := by
    split_ifs with he
    · norm_num
    · have h2E := h2 (Int.not_even_iff_odd.mp he)
      have h := hκ 2 h2E
      linarith
  have hcor : (if flat then 1 else Real.exp (υ^2/(1-Θ)*∑ p ∈ E, κ p^2/(p : ℝ)^2)) ≤
      Real.exp (2*U^2*(Real.exp 1)^2/(1-Θ)) := by
    cases flat
    · simp only [Bool.false_eq_true, ↓reduceIte]
      apply Real.exp_le_exp.mpr
      have hsq := sum_sq_le E hE κ (fun p hp => le_trans (by norm_num) (hκ p hp)) hκe
      have huv := pow_le_pow_left₀ hυ.le (hυU rfl) 2
      have h00 : 0 ≤ ∑ p ∈ E, κ p^2/(p : ℝ)^2 := Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (sq_nonneg _)
      calc υ^2/(1-Θ)*(∑ p ∈ E, κ p^2/(p : ℝ)^2)
          ≤ U^2/(1-Θ)*(2*(Real.exp 1)^2) := by gcongr
        _ = _ := by ring
    · simp only [↓reduceIte]
      apply Real.one_le_exp
      positivity
  have hfac0 : 0 ≤ n^r'/(r'.factorial : ℝ) := by positivity
  have hcor0 : 0 ≤ (if flat then 1 else Real.exp (υ^2/(1-Θ)*∑ p ∈ E, κ p^2/(p : ℝ)^2)) := by
    split_ifs <;> positivity
  have hpower := power_factorial_bound m C z R r' hm (by linarith) hz1.le hr
  have hmom' := hmom.trans (mul_le_mul (mul_le_mul hpref hpower hfac0 (Real.exp_pos _).le) hcor hcor0 (by positivity))
  calc B * mr flat b (r'+vp b) S ≤ _ := htr.trans hmom'
    _ = _ := by ring

lemma finite_rankin_bound (flat : Bool) (b : ℤ) (E S : Finset ℕ) (κ : ℕ → ℝ)
    (R U Θ C m z u : ℝ) (r' : ℕ)
    (hb : b ≠ 0) (hR : 0 < R) (hU : 0 < U) (hΘ : 0 < Θ) (hΘ1 : Θ < 1)
    (hC : 1 ≤ C) (hm : 0 < m) (hz0 : 0 ≤ z) (hz1 : z < 1)
    (hr : (r' : ℝ) ≤ R*m)
    (hE : ∀ p ∈ E, Nat.Prime p) (h2 : Odd b → 2 ∈ E)
    (hκ : ∀ p ∈ E, 1 ≤ κ p) (hκe : ∀ p ∈ E, κ p ≤ Real.exp 1)
    (hκ2 : κ 2 ≤ Real.exp 1)
    (hsum : ∑ p ∈ E, tp b p*κ p ≤ (1-z)*m+C)
    (hord : flat = false → z ≤ 1-R/U ∧ ∀ p ∈ E, tp b p ≠ 0 → κ p*U ≤ Θ*(p : ℝ))
    (hs : ∀ d ∈ S, 1 ≤ d → ArithmeticFunction.cardFactors d = r'+vp b →
      weight flat b d ≠ 0 → ∀ p ∈ d.primeFactors, p ∈ E)
    (hprod : ∀ d ∈ S, 1 ≤ d → ArithmeticFunction.cardFactors d = r'+vp b →
      weight flat b d ≠ 0 → Real.exp (u-1) ≤ ∏ p ∈ d.primeFactors, κ p ^ d.factorization p) :
    mr flat b (r'+vp b) S ≤ boundConst R U Θ C * Real.exp (-u) *
      Real.exp (-z*(r' : ℝ)) * (m^r'/(r'.factorial : ℝ)) := by
  have h := finite_bound flat b E S κ R U Θ C m z (Real.exp (u-1)) r' hb hR hU hΘ hΘ1 hC hm hz0 hz1
    (Real.exp_pos _) hr hE h2 hκ hκe hκ2 hsum hord hs hprod
  apply le_of_mul_le_mul_left ?_ (Real.exp_pos (u-1))
  have he : Real.exp (u-1)*(Real.exp 2*Real.exp (-u)) = Real.exp 1 := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  convert h using 1
  dsimp [boundConst]
  calc Real.exp (u-1)*(Real.exp 2*Real.exp (R*C)*Real.exp (2*U^2*(Real.exp 1)^2/(1-Θ))*Real.exp (-u)*
      Real.exp (-z*(r' : ℝ))*(m^r'/(r'.factorial : ℝ)))
      = (Real.exp (u-1)*(Real.exp 2*Real.exp (-u)))*
        (Real.exp (R*C)*Real.exp (2*U^2*(Real.exp 1)^2/(1-Θ))*Real.exp (-z*(r' : ℝ))*(m^r'/(r'.factorial : ℝ))) := by ring
    _ = _ := by rw [he]; ring

end KcSmooth

end
