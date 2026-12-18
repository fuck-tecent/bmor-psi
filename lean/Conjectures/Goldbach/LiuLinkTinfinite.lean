import Mathlib

private theorem evenBound : (by
  classical
  exact
    let twin : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p : ℝ)-1)^2 else 1
    let S : ℕ → ℝ := fun n => if Even n then 2*twin*∏ p ∈ n.primeFactors, if 2<p then ((p:ℝ)-1)/(p-2:ℝ) else 1 else 0
    ∃ c : ℝ, 0<c ∧ ∀ n : ℕ, 0<n → Even n → c ≤ S n) := by
  intro twin S
  let f : ℕ → ℝ := fun p => if p.Prime ∧ 2 < p then 1/((p : ℝ)-1)^2 else 0
  have hs : Summable f := by
    rw [← summable_nat_add_iff 1]
    refine (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).of_nonneg_of_le ?_ ?_
    · intro n
      unfold f
      split <;> positivity
    · intro n
      simp only [f, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      split
      · exact le_rfl
      · positivity
  have hp (p : ℕ) : 0 < 1 + -f p := by
    unfold f
    split
    · next h =>
      have h2 : (2:ℝ) < p := by exact_mod_cast h.2
      have hsq : 1 < ((p:ℝ)-1)^2 := by nlinarith
      rw [← sub_eq_add_neg]
      exact sub_pos.mpr ((div_lt_one (by linarith : 0 < ((p:ℝ)-1)^2)).mpr hsq)
    · norm_num
  have ht : 0 < twin := by
    have hprod := Real.rexp_tsum_eq_tprod hp (Real.summable_log_one_add_of_summable hs.neg)
    have heq : twin = ∏' p : ℕ, (1 + -f p) := by
      apply tprod_congr
      intro p
      unfold f
      split <;> simp [sub_eq_add_neg]
    rw [heq, ← hprod]
    exact Real.exp_pos _
  have hS (n : ℕ) (he : Even n) : 2*twin ≤ S n := by
    unfold S
    rw [ite_eq_left he]
    apply le_mul_of_one_le_right (by positivity)
    apply Finset.one_le_prod₀
    intro p _
    split
    · next h =>
      have h2 : (2:ℝ) < p := by exact_mod_cast h
      exact (one_le_div (by linarith : 0 < (p:ℝ)-2)).mpr (by linarith)
    · exact le_rfl
  exact ⟨2*twin, by positivity, fun n _ he => hS n he⟩
open MeasureTheory
private lemma dominates (c C : ℝ) (hc : 0 < c) :
    ∀ᶠ n : ℕ in Filter.atTop, C * (n:ℝ)^((1:ℝ)/2+1/4) +
        4 * Real.sqrt n * Real.log n ^ 2 < c*n := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha := (isLittleO_log_rpow_rpow_atTop ((2:ℕ):ℝ)
    (by norm_num : 0 < (1:ℝ)/2)).bound (show 0 < c / 16 by positivity)
  have hb := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).eventually
    (Filter.eventually_ge_atTop (2*C/c))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually ha,
    tendsto_natCast_atTop_atTop.eventually hb, Filter.eventually_ge_atTop 2] with n hlog hq hn
  have hp : (0:ℝ) < n := by positivity
  have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  rw [Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg (Real.log_nonneg h1) _),
    ← Real.sqrt_eq_rpow, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hlog
  have hsmall : 4 * Real.sqrt n * Real.log n ^ 2 ≤ c*n/4 := by
    apply le_trans (mul_le_mul_of_nonneg_left hlog (by positivity))
    apply le_of_eq
    linear_combination c / 4 * Real.sq_sqrt hp.le
  have hlarge : C * (n:ℝ)^((1:ℝ)/2+1/4) ≤ c*n/2 := by
    have ht : C ≤ c/2 * (n:ℝ)^((1:ℝ)/4) := by
      linarith [(div_le_iff₀ hc).mp hq]
    apply le_trans (mul_le_mul_of_nonneg_right ht (by positivity))
    rw [mul_assoc, ← Real.rpow_add hp, show (1:ℝ)/4+(1/2+1/4) = 1 by norm_num, Real.rpow_one]
    exact le_of_eq (by ring)
  linarith [mul_pos hc hp]

set_option maxHeartbeats 1600000 in
theorem Conjectures.Goldbach.LiuLinkTinfinite : (by
  classical
  exact
    let twin : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p : ℝ)-1)^2 else 1
    let S : ℕ → ℝ := fun n => if Even n then 2*twin*∏ p ∈ n.primeFactors, if 2<p then ((p:ℝ)-1)/(p-2:ℝ) else 1 else 0
    let V := fun n : ℕ => ArithmeticFunction.vonMangoldt n
    let R := fun (W : ℝ → ℂ) (X : ℝ) (h : ℕ) => ∑ m ∈ Finset.Icc 1 (h-1), (V m:ℂ)*V (h-m)*W (m/X)*star (W ((h-m:ℕ)/X))
    let Good := fun W : ℝ → ℂ => ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) W ∧ HasCompactSupport W ∧ tsupport W ⊆ Set.Ioi 0
    let Small := fun W : ℝ → ℂ => Good W ∧ tsupport W ⊆ Set.Ioo 0 1
    let D := fun (W : ℝ → ℂ) (y : ℝ) => ∫ u in (0:ℝ)..y, W u*star (W (y-u))
    let J := fun (W : ℝ → ℂ) (y : ℝ) => ∫ u in Set.Ioi (0:ℝ), W (u+y)*star (W u)
    let Minus := ∀ W, Good W → ∀ ε : ℝ, 0<ε → ∃ C X₀ : ℝ, 0<C ∧ ∀ X : ℝ, X₀≤X → ∀ h : ℕ, 0<h →
      let T := ∑' m : ℕ, (V (m+h):ℂ)*V m*W ((m+h:ℕ)/X)*star (W (m/X))
      ‖T - (X:ℂ)*S h*J W (h/X)‖ ≤ C*X^((1:ℝ)/2+ε)
    Minus → ∀ B : ℕ, ∃ p : ℕ, B<p ∧ p.Prime ∧ (p+2).Prime) := by

  classical
  intro twin S V R Good Small D J Minus hm B
  by_contra hnone
  let f : ContDiffBump (1/2 : ℝ) := ⟨1/8, 1/4, by norm_num, by norm_num⟩
  let W : ℝ → ℂ := fun x => (f x : ℂ)
  have hs : tsupport W ⊆ tsupport f :=
    tsupport_comp_subset (g := Complex.ofReal) Complex.ofReal_zero f
  have hi : tsupport W ⊆ Set.Ioo (0:ℝ) 1 := by
    intro x hx
    have hx' := hs hx
    rw [f.tsupport_eq, Metric.mem_closedBall, Real.dist_eq, abs_le] at hx'
    change -(1/4 : ℝ) ≤ x - 1/2 ∧ x - 1/2 ≤ 1/4 at hx'
    constructor <;> linarith
  have hc : ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) W := Complex.ofRealCLM.contDiff.comp f.contDiff
  have hk : HasCompactSupport W :=
    IsCompact.of_isClosed_subset f.hasCompactSupport (isClosed_tsupport W) hs
  obtain ⟨C,X,hC,hest⟩ := hm W ⟨hc,hk,fun x hx => (hi hx).1⟩ (1/4) (by norm_num)
  obtain ⟨a,ha,hS⟩ := evenBound
  have hsa : a ≤ S 2 := hS 2 (by decide) (by decide)
  obtain ⟨n,hd,hnX,hnB⟩ := ((dominates (a/16) C (by positivity)).and
    ((tendsto_natCast_atTop_atTop.eventually (Filter.eventually_ge_atTop X)).and
    (Filter.eventually_ge_atTop (4*B+32)))).exists
  have hn : (32:ℝ) ≤ n := by exact_mod_cast (show 32 ≤ n by omega)
  have hp : (0:ℝ) < n := by linarith
  have hy : (2:ℝ)/n ≤ 1/16 := (div_le_iff₀ hp).mpr (by linarith)
  have hj : 1/16 ≤ ‖J W ((2:ℝ)/n)‖ := by
    unfold J W
    simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      integral_complex_ofReal, Complex.norm_real, Real.norm_eq_abs]
    apply le_trans _ (le_abs_self _)
    let g : ℝ → ℝ := fun u => f (u+2/n)*f u
    have hg : Integrable g :=
      ((f.continuous.comp (continuous_id.add continuous_const)).mul f.continuous).integrable_of_hasCompactSupport
        f.hasCompactSupport.mul_left
    have he : (∫ u in Set.Ioc (1/2:ℝ) (9/16), g u) = 1/16 := by
      calc
        _ = ∫ _ in Set.Ioc (1/2:ℝ) (9/16), (1:ℝ) := by
          apply setIntegral_congr_fun measurableSet_Ioc
          intro u hu
          obtain ⟨hl,hr⟩ := hu
          have h0 : 0 ≤ (2:ℝ)/n := by positivity
          unfold g
          rw [f.one_of_mem_closedBall, f.one_of_mem_closedBall, one_mul] <;>
            rw [Metric.mem_closedBall, Real.dist_eq, abs_le] <;>
            change -(1/8:ℝ) ≤ _ ∧ _ ≤ (1/8:ℝ) <;> constructor <;> linarith
        _ = _ := by norm_num [setIntegral_const, Real.volume_real_Ioc]
    rw [← he]
    exact setIntegral_mono_set hg.integrableOn
      (Filter.Eventually.of_forall fun u => mul_nonneg f.nonneg f.nonneg)
      (Filter.Eventually.of_forall fun u hu => lt_trans (by norm_num : (0:ℝ)<1/2) hu.1)
  have he := hest n hnX 2 (by decide)
  let t (m : ℕ) := (V (m+2):ℂ)*V m*W ((m+2:ℕ)/(n:ℝ))*star (W (m/(n:ℝ)))
  let s := Finset.Ioc B (n-2)
  have ht : (∑' m, t m) = ∑ m ∈ s, t m := by
    apply tsum_eq_sum
    intro m h
    have hz : W (m/(n:ℝ)) = 0 := by
      by_contra hw
      have hu := hs (subset_tsupport W hw)
      rw [f.tsupport_eq, Metric.mem_closedBall, Real.dist_eq, abs_le] at hu
      change -(1/4:ℝ) ≤ _ ∧ _ ≤ (1/4:ℝ) at hu
      have hl := (le_div_iff₀ hp).mp (show (1:ℝ)/4 ≤ m/(n:ℝ) by linarith)
      have hr := (div_le_iff₀ hp).mp (show m/(n:ℝ) ≤ (3:ℝ)/4 by linarith)
      have l : n ≤ 4*m := by exact_mod_cast (show (n:ℝ) ≤ 4*m by linarith)
      have r : 4*m ≤ 3*n := by exact_mod_cast (show 4*(m:ℝ) ≤ 3*n by linarith)
      exact h (Finset.mem_Ioc.mpr (by omega))
    simp [t,hz]
  let F (i : ℕ) := if ¬ i.Prime then V i else 0
  have hf (i : ℕ) : 0 ≤ F i := by unfold F; split <;> positivity
  have hsum (u : Finset ℕ) (hu : u ⊆ Finset.Ioc 0 n) :
      ∑ i ∈ u, F i ≤ 2*Real.sqrt n*Real.log n := by
    apply le_trans _ (Chebyshev.psi_sub_theta_le (x := n) (by linarith))
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, Finset.sum_filter]
    exact Finset.sum_le_sum_of_subset_of_nonneg (f := F) hu (fun i _ _ => hf i)
  have h1 := hsum s (by intro i hi; simp [s] at hi; simp; omega)
  have h2 : ∑ i ∈ s, F (i+2) ≤ 2*Real.sqrt n*Real.log n := by
    have hh := hsum (s.image (fun i => i+2)) (by
      intro j hj
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
      simp [s] at hi
      simp
      omega)
    rw [Finset.sum_image (by intro x _ y _ h; simp at h; exact h)] at hh
    exact hh
  have hv (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ n) : V i ≤ Real.log n :=
    ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log (by positivity) (by exact_mod_cast hi'))
  have hw (x : ℝ) : ‖W x‖ ≤ 1 := by
    rw [show W x = (f x : ℂ) from rfl, Complex.norm_real, Real.norm_of_nonneg f.nonneg]
    exact f.le_one
  have hln := Real.log_pos (show 1 < (n:ℝ) by linarith)
  have hu : ‖∑' i, t i‖ ≤ 4*Real.sqrt n*Real.log n^2 := by
    rw [ht]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ i ∈ s, (F i + F (i+2))*Real.log n := by
        refine Finset.sum_le_sum fun i hi => ?_
        obtain ⟨hl,hr⟩ := Finset.mem_Ioc.mp hi
        have a := hf i
        have b := hf (i+2)
        have hab : V (i+2)*V i ≤ (F i + F (i+2))*Real.log n := by
          by_cases h : i.Prime
          · have e : F (i+2) = V (i+2) := if_pos (fun h' => hnone ⟨i,hl,h,h'⟩)
            exact mul_le_mul (e.symm.le.trans (le_add_of_nonneg_left a))
              (hv i (by omega) (by omega)) (by positivity) (by positivity)
          · have e : F i = V i := if_pos h
            rw [mul_comm (V (i+2))]
            exact mul_le_mul (e.symm.le.trans (le_add_of_nonneg_right b))
              (hv (i+2) (by omega) (by omega)) (by positivity) (by positivity)
        unfold t
        rw [norm_mul, norm_mul, norm_mul, norm_star, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (show 0 ≤ V (i+2) by positivity), Real.norm_of_nonneg (show 0 ≤ V i by positivity)]
        exact (mul_le_of_le_one_right (by positivity) (hw _)).trans
          ((mul_le_of_le_one_right (by positivity) (hw _)).trans hab)
      _ ≤ _ := by
        rw [← Finset.sum_mul, Finset.sum_add_distrib]
        exact (mul_le_mul_of_nonneg_right (add_le_add h1 h2) hln.le).trans (by apply le_of_eq; ring)
  change ‖(∑' i, t i) - ((n:ℝ):ℂ)*S 2*J W ((2:ℕ)/(n:ℝ))‖ ≤ _ at he
  rw [norm_sub_rev, Nat.cast_ofNat] at he
  have hl := (norm_sub_norm_le _ _).trans he
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hp.le,
    Real.norm_of_nonneg (ha.le.trans hsa)] at hl
  have hm' := mul_le_mul (mul_le_mul_of_nonneg_left hsa hp.le) hj (by norm_num)
    (mul_nonneg hp.le (ha.le.trans hsa))
  linarith only [hm',hl,hu,hd]
