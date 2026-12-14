import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuPoolPrime

/-!
SPDX-License-Identifier: Apache-2.0
Uniform convergence of all fixed log moments on moving prime intervals.
We integrate the finite tails of the previous moment against Lebesgue measure.
Original proof by Tazocin with Codex assistance.
-/
noncomputable section
namespace WuChen.Pool
open Finset Filter ChenP3 MeasureTheory
open scoped Topology Interval

def moment (n : ℕ) (l u : ℝ) : ℝ := (u^(n+1) - l^(n+1))/((n:ℝ)+1)

private def layer (N : ℕ) (l : ℝ) (n p : ℕ) :=
  (Set.Ioc l (xp N p)).indicator (fun _ => wp N p * (xp N p)^n)

private def layers (N : ℕ) (l u : ℝ) (n : ℕ) (s : ℝ) :=
  ∑ p ∈ primeBlock N l u, layer N l n p s

private theorem layer_int (N : ℕ) (l u : ℝ) (n p : ℕ) :
    IntervalIntegrable (layer N l n p) volume l u := by
  apply intervalIntegrable_iff.mpr
  exact IntegrableOn.indicator (intervalIntegrable_const.def') measurableSet_Ioc

private theorem layers_int (N : ℕ) (l u : ℝ) (n : ℕ) :
    IntervalIntegrable (layers N l u n) volume l u := by
  have hi := IntervalIntegrable.sum (primeBlock N l u) (fun p _ => layer_int N l u n p)
  have he : layers N l u n = ∑ p ∈ primeBlock N l u, layer N l n p := by
    ext s
    exact (Finset.sum_apply s (primeBlock N l u) (layer N l n)).symm
  exact he.symm ▸ hi

private theorem layers_val {N : ℕ} (hN : 1 < (N:ℝ)) {l u s : ℝ} (hs : l < s) (n : ℕ) :
    layers N l u n s = avg N s u (fun x => x^n) := by
  have hb : primeBlock N s u = (primeBlock N l u).filter (fun p => s ≤ xp N p) := by
    ext p
    rw [mem_filter,mem_block hN,mem_block hN]
    grind
  rw [avg,hb,Finset.sum_filter,layers]
  exact sum_congr rfl (fun p _ => by simp [layer,Set.indicator,hs])

private theorem layer_integral {N : ℕ} (hN : 1 < (N:ℝ)) {l u : ℝ}
    (n : ℕ) {p : ℕ} (hp : p ∈ primeBlock N l u) :
    (∫ s in l..u, layer N l n p s) = (xp N p - l) * (wp N p * (xp N p)^n) := by
  obtain ⟨_,hl,hu⟩ := (mem_block hN).mp hp
  have hs : Set.Ioc l (xp N p) ⊆ Set.Ioc l u :=
    fun _ h => ⟨h.1,h.2.trans hu.le⟩
  rw [layer,intervalIntegral.integral_of_le (hl.trans hu.le),
    setIntegral_indicator measurableSet_Ioc,Set.inter_eq_self_of_subset_right hs,
    setIntegral_const,Real.volume_real_Ioc_of_le hl,smul_eq_mul]

private theorem layer_identity {N : ℕ} (hN : 1 < (N:ℝ)) (l u : ℝ) (n : ℕ) :
    avg N l u (fun x => x^(n+1)) = l * avg N l u (fun x => x^n) +
      ∫ s in l..u, layers N l u n s := by
  unfold layers avg
  rw [intervalIntegral.integral_finsetSum (fun p _ => layer_int N l u n p),mul_sum,
    ← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  rw [layer_integral hN n hp]
  simp only [pow_succ]
  ring

private theorem moment_identity (l u : ℝ) (n : ℕ) :
    moment (n+1) l u = l * moment n l u + ∫ s in l..u, moment n s u := by
  unfold moment
  rw [intervalIntegral.integral_div,intervalIntegral.integral_sub intervalIntegrable_const
    ((continuous_pow (n+1)).intervalIntegrable _ _),integral_pow,
    intervalIntegral.integral_const,smul_eq_mul]
  push_cast
  rw [pow_succ _ (n+1),pow_succ _ (n+1)]
  field_simp
  ring

theorem moment_close (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ l u : ℝ, b ≤ l → l ≤ u → u ≤ 1 →
      |avg N l u (fun x => x^n) - moment n l u| ≤ δ := by
  induction n generalizing δ with
  | zero =>
    filter_upwards [mass_close hδ] with N h l u hl hu _
    simpa [moment] using h l u hl hu
  | succ n ih =>
    filter_upwards [ih (show 0 < δ/2 by positivity),eventually_ge_atTop (2:ℕ)]
      with N h hN' l u hl hu hu'
    have hN : 1 < (N:ℝ) := by exact_mod_cast hN'
    have hl₀ := b_pos.le.trans hl
    have h₁ : |l*(avg N l u (fun x => x^n) - moment n l u)| ≤ δ/2 := by
      rw [abs_mul,abs_of_nonneg hl₀]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hu.trans hu')).trans (h l u hl hu hu')
    have h₂ : |∫ s in l..u, layers N l u n s - moment n s u| ≤ δ/2 := by
      rw [← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := δ/2) ?_).trans ?_
      · intro s hs
        rw [Set.uIoc_of_le hu] at hs
        rw [Real.norm_eq_abs,layers_val hN hs.1]
        exact h s u (hl.trans hs.1.le) hs.2 hu'
      · rw [abs_of_nonneg (sub_nonneg.mpr hu)]
        exact mul_le_of_le_one_right (by positivity) (by linarith)
    have hi : IntervalIntegrable (fun s => moment n s u) volume l u := by
      apply Continuous.intervalIntegrable
      unfold moment
      fun_prop
    rw [intervalIntegral.integral_sub (layers_int N l u n) hi] at h₂
    rw [layer_identity hN,moment_identity,add_sub_add_comm,← mul_sub]
    exact (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (add_halves δ))

end WuChen.Pool
end


/-!
SPDX-License-Identifier: Apache-2.0
A uniform replacement rule for a prime sum with polynomial limit and
a uniformly small error term. All coefficient bounds come from compactness.
Original proof by Tazocin with Codex assistance.
-/
noncomputable section
namespace WuChen.Pool
open Finset Filter ChenP3
open scoped Topology

def evalP {d : ℕ} (c : Fin d → ℝ) (x : ℝ) : ℝ := ∑ i, c i * x^i.val
def integP {d : ℕ} (c : Fin d → ℝ) (l u : ℝ) : ℝ := ∑ i, c i * moment i.val l u

theorem coeff_bound {d : ℕ} (c : ℝ → ℝ → ℝ → ℝ → Fin d → ℝ)
    (hc : ∀ i, Continuous (fun v : ℝ × ℝ × ℝ × ℝ => c v.1 v.2.1 v.2.2.1 v.2.2.2 i)) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y z t : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      0 ≤ z → z ≤ 1 → 0 ≤ t → t ≤ 1 → ∑ i, |c x y z t i| ≤ C := by
  let f : ℝ × ℝ × ℝ × ℝ → ℝ := fun v => ∑ i, |c v.1 v.2.1 v.2.2.1 v.2.2.2 i|
  have hf : Continuous f := continuous_finsetSum _ (fun i _ => (hc i).abs)
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := ((0,0,0,0) : ℝ × ℝ × ℝ × ℝ)) (b := (1,1,1,1))).exists_bound_of_continuousOn
    hf.continuousOn
  refine ⟨max C 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),?_⟩
  intro x y z t hx hx' hy hy' hz hz' ht ht'
  have h := hC (x,y,z,t) ⟨⟨hx,hy,hz,ht⟩,⟨hx',hy',hz',ht'⟩⟩
  exact (le_abs_self (f (x,y,z,t))).trans ((Real.norm_eq_abs _).symm.le.trans
    (h.trans (le_max_left _ _)))

private theorem avg_eval {d N : ℕ} (l u : ℝ) (c : Fin d → ℝ) :
    avg N l u (evalP c) = ∑ i, c i * avg N l u (fun x => x^i.val) := by
  unfold avg evalP
  simp_rw [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl (fun i _ => sum_congr rfl (fun p _ => by ring))

private theorem avg_shift {N : ℕ} (hN : 1 < (N:ℝ)) {l u : ℝ} {δ : ℝ}
    (hm : avg N l u (fun _ => 1) ≤ 2) (hδ : 0 ≤ δ)
    {g f : ℝ → ℝ} (h : ∀ x, l ≤ x → x < u → |g x - f x| ≤ δ) :
    |avg N l u g - avg N l u f| ≤ 2*δ := by
  unfold avg at *
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_right hm hδ))
  rw [sum_mul]
  apply sum_le_sum
  intro p hp
  obtain ⟨hp,hl,hu⟩ := (mem_block hN).mp hp
  have hw := wp_nonneg hN hp.pos
  rw [← mul_sub,abs_mul,abs_of_nonneg hw,mul_one]
  exact mul_le_mul_of_nonneg_left (h _ hl hu) hw

theorem bind_close (d : ℕ) {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ l u : ℝ, b ≤ l → l ≤ u → u ≤ 1 →
      ∀ c : Fin d → ℝ, (∑ i, |c i|) ≤ C → ∀ g f : ℝ → ℝ, ∀ I : ℝ,
      (∀ x, f x = evalP c x) → I = integP c l u →
      (∀ x, l ≤ x → x < u → |g x - f x| ≤ ε/4) → |avg N l u g - I| ≤ ε := by
  let δ := ε/2/C
  have hδ : 0 < δ := by unfold δ; positivity
  have ha : ∀ᶠ N : ℕ in atTop, ∀ i : Fin d, ∀ l u : ℝ, b ≤ l → l ≤ u → u ≤ 1 →
      |avg N l u (fun x => x^i.val) - moment i.val l u| ≤ δ :=
    eventually_all.mpr fun i => moment_close i.val hδ
  filter_upwards [ha,mass_close zero_lt_one,eventually_ge_atTop (2:ℕ)]
    with N h hm hN l u hl hu hu' c hc g f I hf hI hg
  have hi := (abs_le.mp (hm l u hl hu)).2
  have hm' : avg N l u (fun _ => 1) ≤ 2 := by linarith [b_pos]
  have hx := avg_shift (by exact_mod_cast hN : 1 < (N:ℝ)) hm' (by positivity) hg
  have hy : |avg N l u f - I| ≤ ε/2 := by
    rw [funext hf,hI,avg_eval,integP,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ i, |c i| * δ := by
        refine sum_le_sum fun i _ => ?_
        rw [← mul_sub,abs_mul]
        exact mul_le_mul_of_nonneg_left (h i l u hl hu hu') (abs_nonneg _)
      _ ≤ C * δ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hc hδ.le
      _ = ε/2 := by unfold δ; field_simp
  exact (abs_sub_le _ _ _).trans ((add_le_add hx hy).trans_eq (by ring))

theorem tendsto_of_close {f : ℕ → ℝ} {L : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, |f N - L| ≤ ε) :
    Tendsto f atTop (𝓝 L) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h (ε/2) (by positivity)] with N hN
  exact (Real.dist_eq _ _).trans_lt (hN.trans_lt (by linarith))

end WuChen.Pool
end
