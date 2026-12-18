import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

open Filter MeasureTheory

private theorem liuTwinHalf :
    (1 : ℝ) / 2 ≤ ∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p : ℝ)-1)^2 else 1 := by
  let f : ℕ → ℝ := fun p => if p.Prime ∧ 2 < p then 1-1/((p : ℝ)-1)^2 else 1
  change (1 : ℝ) / 2 ≤ ∏' p, f p
  by_cases h : Multipliable f
  · have bound (n : ℕ) (hn : 3 ≤ n) :
        ((n : ℝ)-1) / (2*((n : ℝ)-2)) ≤ ∏ p ∈ Finset.range n, f p := by
      induction n, hn using Nat.le_induction with
      | base =>
        norm_num [Finset.prod_range_succ, f]
      | succ n hn ih =>
        have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
        have ha : 0 < (n:ℝ)-1 := by linarith
        have hb : 0 < (n:ℝ)-2 := by linarith
        have hc : 0 ≤ 1-1/((n:ℝ)-1)^2 := by
          apply sub_nonneg.mpr
          exact (div_le_one (by positivity)).mpr (by nlinarith)
        have hf : 1-1/((n:ℝ)-1)^2 ≤ f n := by
          unfold f
          split
          · exact le_rfl
          · exact sub_le_self _ (by positivity)
        rw [Finset.prod_range_succ, Nat.cast_succ]
        calc
          _ = ((n:ℝ)-1) / (2*((n:ℝ)-2)) * (1-1/((n:ℝ)-1)^2) := by
            rw [show (n:ℝ) + 1 - 2 = n - 1 by ring]
            field_simp
            ring
          _ ≤ _ := mul_le_mul ih hf hc (le_trans (by positivity) ih)
    apply ge_of_tendsto h.hasProd.tendsto_prod_nat
    filter_upwards [eventually_ge_atTop 3] with n hn
    have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
    refine le_trans ?_ (bound n hn)
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]
    linarith
  · rw [tprod_eq_one_of_not_multipliable h]
    norm_num

private theorem liuOverlap (w : ℝ → ℝ) (hc : Continuous w) (hk : HasCompactSupport w)
    (hp : ∀ x, 0 ≤ w x) (ho : ∀ x, 1/3 ≤ x → x ≤ 2/3 → w x = 1)
    (y : ℝ) (hy : 0 ≤ y) (hy' : y ≤ 1/30) :
    (3:ℝ)/10 ≤ ‖∫ u in Set.Ioi (0:ℝ), (w (u+y):ℂ) * star (w u : ℂ)‖ := by
  simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    integral_complex_ofReal, Complex.norm_real, Real.norm_eq_abs]
  let f : ℝ → ℝ := fun u => w (u+y) * w u
  have hi : Integrable f volume := by
    have hc' : Continuous f := (hc.comp (continuous_id.add continuous_const)).mul hc
    exact hc'.integrable_of_hasCompactSupport
      (HasCompactSupport.mul_left (f := fun u => w (u+y)) hk)
  have he : Set.EqOn f (fun _ => 1) (Set.Icc (1/3) (19/30)) := by
    intro u hu
    obtain ⟨ha,hb⟩ := hu
    unfold f
    rw [ho (u+y) (by linarith) (by linarith), ho u ha (by linarith), mul_one]
  refine le_trans ?_ (le_abs_self _)
  calc
    (3:ℝ)/10 = ∫ _ in Set.Icc (1/3:ℝ) (19/30), (1:ℝ) := by
      rw [setIntegral_const, Real.volume_real_Icc, smul_eq_mul]
      norm_num
    _ = ∫ u in Set.Icc (1/3:ℝ) (19/30), f u := (setIntegral_congr_fun measurableSet_Icc he).symm
    _ ≤ ∫ u in Set.Ioi (0:ℝ), f u := by
      refine setIntegral_mono_set hi.integrableOn
        (ae_of_all _ fun u => mul_nonneg (hp (u+y)) (hp u)) ?_
      exact ae_of_all _ fun u hu => lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/3) hu.1

theorem Conjectures.Goldbach.LiuLinkTspecial : (by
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
    let w := fun u : ℝ => Real.smoothTransition (6*u-1)*Real.smoothTransition (5-6*u)
    let W := fun u : ℝ => (w u:ℂ)
    let T := fun n : ℕ => ∑ m ∈ Finset.range n, (V (m+2):ℂ)*V m*W ((m+2:ℕ)/(n:ℝ))*star (W (m/(n:ℝ)))
    let Q := fun n : ℕ => ∑ m ∈ Finset.range n, if m.Prime ∧ (m+2).Prime then
      (V (m+2):ℂ)*V m*W ((m+2:ℕ)/(n:ℝ))*star (W (m/(n:ℝ))) else 0
    Minus → ∃ M : ℕ, ∀ n : ℕ, M≤n → (n:ℝ)/4 ≤ ‖T n‖) := by
  intro twin S V R Good Small D J Minus w W T Q hminus
  have hS : 1 ≤ S 2 := by
    have ht : 1/2 ≤ twin := liuTwinHalf
    simp only [S, even_two, if_true, Nat.prime_two.primeFactors, Finset.prod_singleton,
      lt_self_iff_false, if_false, mul_one]
    linarith
  have hc : ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) w := by
    unfold w
    exact (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
      (Real.smoothTransition.contDiff.comp
        (contDiff_const.sub (contDiff_const.mul contDiff_id)))
  have hz (x : ℝ) (hx : 5/6 ≤ x) : w x = 0 := by
    unfold w
    rw [Real.smoothTransition.zero_of_nonpos (show 5-6*x ≤ 0 by linarith), mul_zero]
  have hs : tsupport w ⊆ Set.Icc (1/6:ℝ) (5/6) := by
    refine closure_minimal ?_ isClosed_Icc
    intro x hx
    change w x ≠ 0 at hx
    constructor
    · by_contra! h
      apply hx
      unfold w
      rw [Real.smoothTransition.zero_of_nonpos (show 6*x-1 ≤ 0 by linarith), zero_mul]
    · exact le_of_not_gt fun h => hx (hz x h.le)
  have hk : HasCompactSupport w :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport w) hs
  have hW : Good W := by
    have hw : tsupport W ⊆ tsupport w :=
      tsupport_comp_subset (g := Complex.ofReal) Complex.ofReal_zero w
    exact ⟨Complex.ofRealCLM.contDiff.comp hc,
      IsCompact.of_isClosed_subset hk (isClosed_tsupport W) hw,
      fun x hx => lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/6) (hs (hw hx)).1⟩
  have hp (x : ℝ) : 0 ≤ w x :=
    mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  have ho (x : ℝ) (ha : 1/3 ≤ x) (hb : x ≤ 2/3) : w x = 1 := by
    unfold w
    rw [Real.smoothTransition.one_of_one_le (show 1 ≤ 6*x-1 by linarith),
      Real.smoothTransition.one_of_one_le (show 1 ≤ 5-6*x by linarith), mul_one]
  obtain ⟨C, X, hC, hx⟩ := hminus W hW (1/4) (by norm_num)
  have hlim : Tendsto (fun n : ℕ => (n:ℝ)^((1:ℝ)/4)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp tendsto_natCast_atTop_atTop
  apply eventually_atTop.mp
  filter_upwards [hlim.eventually_ge_atTop (20*C),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop X,
    eventually_ge_atTop 60] with n hpow hnX hn
  have hn60 : (60:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have hj : (3:ℝ)/10 ≤ ‖J W ((2:ℕ)/(n:ℝ))‖ := by
    apply liuOverlap w hc.continuous hk hp ho _ (by positivity)
    rw [div_le_iff₀ hn0, Nat.cast_ofNat]
    linarith
  have herr : C * (n:ℝ)^((1:ℝ)/2+1/4) ≤ (n:ℝ)/20 := by
    calc
      _ ≤ (1/20 * (n:ℝ)^((1:ℝ)/4)) * (n:ℝ)^((1:ℝ)/2+1/4) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        linarith only [hpow]
      _ = (n:ℝ)/20 := by
        rw [mul_assoc, ← Real.rpow_add hn0, show (1:ℝ)/4+(1/2+1/4)=1 by norm_num, Real.rpow_one]
        ring
  let A := ((n:ℝ):ℂ)*S 2*J W ((2:ℕ)/(n:ℝ))
  have hmain : (n:ℝ)*1*(3/10) ≤ ‖A‖ := by
    unfold A
    rw [norm_mul, norm_mul, Complex.ofReal_natCast, Complex.norm_natCast,
      Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hS.trans (le_abs_self _)) hn0.le)
      hj (by norm_num) (by positivity)
  have he := hx n hnX 2 (by norm_num)
  dsimp only at he
  rw [tsum_eq_sum (s := Finset.range n)] at he
  · have hd : ‖T n - A‖ ≤ (n:ℝ)/20 := he.trans herr
    have ht := norm_sub_norm_le A (T n)
    rw [norm_sub_rev] at ht
    linarith only [ht, hd, hmain]
  · intro m hm
    have hmn : (n:ℝ) ≤ m := by
      exact_mod_cast (not_lt.mp (mt Finset.mem_range.mpr hm))
    have hw : W ((m:ℝ)/n) = 0 := by
      unfold W
      rw [hz _ ((le_div_iff₀ hn0).mpr (by linarith)), Complex.ofReal_zero]
    rw [hw, star_zero, mul_zero]
