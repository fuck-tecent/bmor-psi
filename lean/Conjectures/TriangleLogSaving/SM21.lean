import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
open Filter Topology Finset Real

private noncomputable def mtP (n : ℕ) := Nat.primesLE n
private noncomputable def mtA (n : ℕ) : ℝ := ∑ p ∈ mtP n, (log n - log p)

private lemma mtAeq (n : ℕ) :
    mtA n = ((mtP n).card:ℝ) * log n - Chebyshev.theta n := by
  simp only [mtA,mtP,sum_sub_distrib,sum_const,nsmul_eq_mul,Chebyshev.theta_eq_sum_primesLE_log]

private lemma mtSmall : Tendsto (fun n : ℕ => mtA n / n) atTop (𝓝 0) := by
  have h := Chebyshev.isLittleO_primeCounting_mul_log_sub_theta.tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa only [Function.comp_def,Pi.div_apply,Nat.floor_natCast,id_eq,mtAeq,mtP,
    Nat.primesLE_card_eq_primeCounting] using h

private lemma mtPrime : Tendsto (fun n : ℕ => ((mtP n).card:ℝ) * log n / n) atTop (𝓝 1) := by
  have h := mtSmall.add (Chebyshev.tendsto_theta_div_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ)))
  rw [zero_add] at h
  exact h.congr fun n => by simp only [Function.comp_apply,mtAeq,sub_div,sub_add_cancel]

private lemma mtStep (n : ℕ) :
    mtA (n+1) - mtA n = ((mtP n).card:ℝ) * (log (↑(n+1:ℕ)) - log n) := by
  have he : mtA (n+1) = ∑ p ∈ mtP n, (log (↑(n+1:ℕ)) - log p) := by
    symm
    apply sum_subset (Nat.primesLE_mono (Nat.le_succ n))
    intro p hp h
    have hx := Nat.mem_primesLE.mp hp
    have e : p = n+1 := by
      by_contra hne
      apply h
      apply Nat.mem_primesLE.mpr
      grind
    rw [e,sub_self]
  rw [he,mtA,← sum_sub_distrib]
  simp only [sub_sub_sub_cancel_right,sum_const,nsmul_eq_mul]

private noncomputable def mtD (n : ℕ) := log (↑(n+1:ℕ)) - log n

private lemma mtLog : Tendsto (fun n : ℕ => (n:ℝ)*mtD n) atTop (𝓝 1) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_natCast_atTop_atTop.inv_tendsto_atTop,?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact inv_ne_zero (by positivity)
  have hd := (hasDerivAt_iff_tendsto_slope_zero.mp (Real.hasDerivAt_log one_ne_zero)).comp ht
  rw [inv_one] at hd
  apply hd.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h : (n:ℝ) ≠ 0 := by positivity
  simp only [Function.comp_apply,mtD,Nat.cast_add,Nat.cast_one,smul_eq_mul,inv_inv,log_one,sub_zero]
  rw [← log_div (by positivity) h, add_div, div_self h,one_div]

private lemma mtAverage : Tendsto (fun n : ℕ => mtA n * log n / n) atTop (𝓝 1) := by
  have h₁ := mtPrime.mul mtLog
  have h₂ := (mtSmall.comp (tendsto_add_atTop_nat 1)).mul
    ((tendsto_const_nhds (x := (1:ℝ))).add
      (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop)
  have h₃ := h₁.add (h₂.mul mtLog)
  simp only [one_mul,zero_mul,add_zero] at h₃
  let F := fun n : ℕ => mtA n * log n
  have ht : Tendsto (fun n => F (n+1) - F n) atTop (𝓝 1) := by
    apply h₃.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have e : ((mtP n).card:ℝ) * mtD n = mtA (n+1) - mtA n := (mtStep n).symm
    have hn' : (n:ℝ) ≠ 0 := by positivity
    simp only [Function.comp_apply,F,Pi.inv_apply,Nat.cast_add,Nat.cast_one]
    have hne : (n:ℝ)+1 ≠ 0 := by positivity
    calc
      _ = ((mtP n).card:ℝ) * mtD n * log n + mtA (n+1)*mtD n := by field_simp
      _ = _ := by rw [e]; simp only [mtD,Nat.cast_add,Nat.cast_one]; ring
  apply ht.cesaro.congr
  intro n
  rw [sum_range_sub]
  simp [F,div_eq_inv_mul]

private noncomputable def mtE (L : ℝ) (n : ℕ) : ℝ :=
  ∑ q ∈ (mtP n).filter (fun q => ¬ n < q^2), (L + (log n - log q) / 2)

private lemma mtBound (L : ℝ) (hL : 0 ≤ L) (n : ℕ) (hn : 1 ≤ n) :
    0 ≤ mtE L n ∧ mtE L n ≤ Real.sqrt n * (L + log n) := by
  let T := (mtP n).filter (fun q => ¬ n < q^2)
  have hh (p : ℕ) (hp : p ∈ T) : 0 ≤ log p ∧ log p ≤ log n := by
    have a := Nat.mem_primesLE.mp (mem_filter.mp hp).1
    have h : (1:ℝ) ≤ p := by exact_mod_cast a.2.one_le
    exact ⟨log_nonneg h,log_le_log (by linarith) (by exact_mod_cast a.1)⟩
  have hc : (T.card:ℝ) ≤ Real.sqrt n := by
    have he : T ⊆ Icc 1 (Nat.sqrt n) := by
      intro p hp
      have a := mem_filter.mp hp
      exact mem_Icc.mpr ⟨(Nat.mem_primesLE.mp a.1).2.one_le,
        Nat.le_sqrt.mpr (by simpa [sq] using le_of_not_gt a.2)⟩
    have h : T.card ≤ n.sqrt := by simpa using card_le_card he
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast (show T.card ^ 2 ≤ n by rw [sq]; exact (Nat.mul_le_mul h h).trans (Nat.sqrt_le n))
  constructor
  · exact sum_nonneg fun p hp => by linarith [(hh p hp).2]
  · refine (sum_le_sum (s := T) (g := fun _ => L + log n) (fun p hp => ?_)).trans ?_
    · linarith [(hh p hp).1,(hh p hp).2]
    · rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc (add_nonneg hL (log_nonneg (by exact_mod_cast hn)))

private lemma mtError (L : ℝ) (hL : 0 ≤ L) :
    Tendsto (fun n : ℕ => mtE L n * log n / n) atTop (𝓝 0) := by
  have a := (isLittleO_log_rpow_atTop (show (0:ℝ) < 1/2 by norm_num)).tendsto_div_nhds_zero
  have b := (isLittleO_log_rpow_rpow_atTop 2 (show (0:ℝ) < 1/2 by norm_num)).tendsto_div_nhds_zero
  have ht := ((a.const_mul L).add b).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  rw [mul_zero,zero_add] at ht
  apply squeeze_zero' _ _ ht
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact div_nonneg (mul_nonneg (mtBound L hL n hn).1
      (log_nonneg (by exact_mod_cast hn))) (by positivity)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hl : 0 ≤ log n := log_nonneg (by exact_mod_cast hn)
    have h : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hs := Real.sqrt_pos.mpr h
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mtBound L hL n hn).2 hl) h.le).trans_eq ?_
    simp only [Function.comp_apply,← Real.sqrt_eq_rpow,Real.rpow_two]
    field_simp
    simp only [Real.sq_sqrt h.le]
    ring

private lemma mtFormula (L : ℝ) (n : ℕ) (hn : 0 < n) :
    (∑ q ∈ (mtP n).filter (fun q => n < q^2), (L+log ((n:ℝ)/q)/2)) =
    ((mtP n).card:ℝ)*L + mtA n/2 - mtE L n := by
  rw [eq_sub_iff_add_eq]
  have he : (∑ q ∈ (mtP n).filter (fun q => n < q^2), (L+log ((n:ℝ)/q)/2)) =
      ∑ q ∈ (mtP n).filter (fun q => n < q^2), (L + (log n - log q)/2) := by
    refine sum_congr rfl fun q hq => ?_
    have h := (Nat.mem_primesLE.mp (mem_filter.mp hq).1).2.pos
    rw [log_div (by positivity) (by positivity)]
  rw [he,mtE,sum_filter_add_sum_filter_not,sum_add_distrib,sum_const,nsmul_eq_mul,
    ← Finset.sum_div,mtA]

private lemma mtFinal (L : ℝ) (hL : 0 ≤ L) :
    Tendsto (fun n : ℕ =>
      (∑ q ∈ (mtP n).filter (fun q => n < q^2), (L+log ((n:ℝ)/q)/2)) / ((mtP n).card:ℝ))
      atTop (𝓝 (L+1/2)) := by
  have h := (((mtPrime.mul_const L).add (mtAverage.div_const 2)).sub
    (mtError L hL)).div mtPrime one_ne_zero
  rw [one_mul,sub_zero,div_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 1] with n hn
  have h₁ : (1:ℝ) < n := by exact_mod_cast hn
  have h₂ := Real.log_pos h₁
  have h₃ : (0:ℝ) < n := by linarith
  have h₄ : (0:ℝ) < (mtP n).card := by
    exact_mod_cast Finset.card_pos.mpr (show (mtP n).Nonempty from
      ⟨2,Nat.mem_primesLE.mpr ⟨hn,Nat.prime_two⟩⟩)
  rw [Pi.div_apply,mtFormula L n (by omega)]
  field_simp

private lemma mtOpt (V x m b t p : ℝ) (H : ℝ → ℝ) (hm : 0 ≤ m) (hb : 0 ≤ b)
    (ht : 0 < t) (_hp : 0 < p)
    (h : ∀ s : ℝ, 0 < s → s ≤ t → b*s < 2 →
      s*x/2+Real.log p-V ≤ H s ∧ H s ≤ s*m/(1-b*s/2)) :
    x ≤ 4*m+2*(b+1/t)*(V+Real.log (1/p)) := by
  let s := 1/(b+1/t)
  have hs : 0 < s := by unfold s; positivity
  have eq : s*(b+1/t) = 1 := by unfold s; field_simp
  have hu : s ≤ t := by
    have hq : s/t ≤ 1 := by
      rw [mul_add,mul_one_div] at eq
      nlinarith
    simpa using (div_le_iff₀ ht).mp hq
  have hv : b*s ≤ 1 := by nlinarith [show 0 ≤ s*(1/t) by positivity]
  obtain ⟨ha,hc⟩ := h s hs hu (by linarith)
  have he : s*m/(1-b*s/2) ≤ 2*s*m := by
    rw [div_le_iff₀ (by linarith : 0 < 1-b*s/2)]
    nlinarith [mul_le_mul_of_nonneg_left hv (mul_nonneg hs.le hm)]
  rw [one_div p,Real.log_inv]
  apply le_of_mul_le_mul_left _ hs
  rw [mul_add, ← mul_assoc s (2 * (b + 1 / t)), ← mul_assoc s 2, mul_right_comm s 2,eq]
  linarith

set_option maxHeartbeats 1500000 in
theorem Conjectures.TriangleLogSaving.SM21 : (∀ r : ℝ, 0 < r → r ≤ 1 →
let P : ℕ → Finset ℕ := fun K => (Finset.Icc 2 K).filter Nat.Prime
let V : ℕ → ℝ := fun K => ∑ q ∈ (P K).filter (fun q : ℕ => K < q^2),
 (Real.log (Real.pi/r)+Real.log ((K:ℝ)/(q:ℝ))/2)
Filter.Tendsto (fun K : ℕ => V K/((P K).card:ℝ)) Filter.atTop (nhds (Real.log (Real.pi/r)+1/2)) ∧
∀ (K : ℕ) (x m b t p : ℝ) (H : ℝ → ℝ), 0 ≤ m → 0 ≤ b → 0 < t → 0 < p → p ≤ 1 →
 (∀ s : ℝ, 0 < s → s ≤ t → b*s < 2 →
   s*x/2+Real.log p-V K ≤ H s ∧ H s ≤ s*m/(1-b*s/2)) →
 x ≤ 4*m+2*(b+1/t)*(V K+Real.log (1/p))) := by
  intro r hr hu P V
  constructor
  · have h := mtFinal (log (Real.pi/r))
      (log_nonneg ((one_le_div hr).mpr (by linarith [Real.two_le_pi])))
    simpa only [V,P,mtP,Nat.primesLE_eq_filter_Icc_two] using h
  · intro K x m b t p H hm hb ht hp _ h
    exact mtOpt (V K) x m b t p H hm hb ht hp h
