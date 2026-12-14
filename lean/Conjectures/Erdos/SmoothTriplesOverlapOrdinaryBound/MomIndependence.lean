import Conjectures.Erdos.SmoothTriplesOverlapOrdinaryBound.MomMomentDefs
import Conjectures.Erdos.SmoothTriplesOverlapOrdinaryBound.MomApprox
import Conjectures.Erdos.SmoothTriplesOverlapOrdinaryBound.MomBounds

noncomputable section
namespace OrdinaryPairInput
open Finset Filter Topology

private abbrev Obs := ℝ → ℕ → ℝ
private def fe (t : ℝ) : Obs := fun X => F X t
private def lin (a b : ℝ) (f g : Obs) : Obs := fun X n => a * f X n + b * g X n

-- The finite linear combinations of exponentials also form an algebra.
private def Comb (f : Obs) : Prop :=
  ∀ P : Obs → Prop, (∀ t : ℝ, 0 ≤ t → P (fe t)) →
    (∀ (a b : ℝ) (u v : Obs), P u → P v → P (lin a b u v)) → P f

private theorem comb_fe (t : ℝ) (ht : 0 ≤ t) : Comb (fe t) := fun _ h _ => h t ht

private theorem comb_lin (a b : ℝ) (u v : Obs) (hu : Comb u) (hv : Comb v) :
    Comb (lin a b u v) := fun P h i => i a b u v (hu P h i) (hv P h i)

private theorem comb_sq (f : Obs) (hf : Comb f) : Comb (fun X n => f X n ^ 2) := by
  simp only [sq]
  refine hf (fun g => Comb (fun X n => g X n * f X n)) ?_ ?_
  · intro t ht
    refine hf (fun g => Comb (fun X n => fe t X n * g X n)) ?_ ?_
    · intro s hs
      have he : (fun X n => fe t X n * fe s X n) = fe (t+s) := by
        funext X n
        unfold fe F
        rw [← Real.exp_add, neg_add, add_mul]
      exact he.symm ▸ comb_fe (t+s) (add_nonneg ht hs)
    · intro a b u v hu hv
      convert comb_lin a b _ _ hu hv using 1
      funext X n
      simp only [lin]
      ring
  · intro a b u v hu hv
    convert comb_lin a b _ _ hu hv using 1
    funext X n
    simp only [lin]
    ring

private def cov (h : ℕ) (f g : Obs) (X : ℝ) : ℝ :=
  avg X (fun n => f X n * g X (n+h)) - avg X (f X) * avg X (g X)

private theorem tend_lin {f g : ℝ → ℝ} (a b : ℝ)
    (hu : Tendsto f atTop (𝓝 0)) (hv : Tendsto g atTop (𝓝 0)) :
    Tendsto (fun X => a * f X + b * g X) atTop (𝓝 0) := by
  simpa using (hu.const_mul a).add (hv.const_mul b)

private def Factored (h : ℕ) : Prop :=
  ∀ t s : ℝ, 0 ≤ t → 0 ≤ s → Tendsto (cov h (fe t) (fe s)) atTop (𝓝 0)

private theorem cov_limit (h : ℕ) (H : Factored h) (f : Obs) (hf : Comb f) :
    Tendsto (cov h f f) atTop (𝓝 0) := by
  refine hf (fun g => Tendsto (cov h g f) atTop (𝓝 0)) ?_ ?_
  · intro t ht
    refine hf (fun g => Tendsto (cov h (fe t) g) atTop (𝓝 0)) (fun s hs => H t s ht hs) ?_
    intro a b u v hu hv
    refine (tend_lin a b hu hv).congr' (Eventually.of_forall fun X => ?_)
    simp only [cov, avg, lin, mul_add, mul_left_comm (fe t X _), sum_add_distrib, ← mul_sum]
    ring
  · intro a b u v hu hv
    refine (tend_lin a b hu hv).congr' (Eventually.of_forall fun X => ?_)
    simp only [cov, avg, lin, add_mul, mul_assoc, sum_add_distrib, ← mul_sum]
    ring

private theorem S_four (X : ℝ) (hX : 1 < X) (n : ℕ) (hn : 0 < n) (hnX : (n:ℝ) ≤ X^2) :
    S X n ≤ 4 := by
  have hz := (S_bounds (X^2) (by nlinarith) n hn hnX).2.2
  unfold Z at hz
  rw [sub_add_cancel] at hz
  refine le_trans ?_ (show 4 * (∑ p ∈ n.primeFactors,
    (n.factorization p:ℝ) * (u (X^2) p)^2) ≤ 4 by linarith)
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  have ho : 1 ≤ (n.factorization p:ℝ) := by
    obtain ⟨h,d,z⟩ := Nat.mem_primeFactors.mp hp
    exact_mod_cast (show 1 ≤ n.factorization p from h.factorization_pos_of_dvd z d)
  have he : u X p = 2 * u (X^2) p := by
    unfold u
    rw [Real.log_pow]
    push_cast
    ring
  unfold wt
  split
  · rw [he, mul_pow, show (2:ℝ)^2 = 4 by norm_num]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (sq_nonneg _) ho) (by norm_num)
  · positivity

private def linTarget (t : ℝ) : Obs := lin (1/t - 1/2) (-1/t) (fe 0) (fe t)

private theorem close_target (t : ℝ) (ht : 0 < t) (X : ℝ) (n : ℕ) (h : S X n ≤ 4) :
    |target X n| ≤ 4 ∧ |linTarget t X n| ≤ 4 ∧ |target X n - linTarget t X n| ≤ 16*t := by
  have hs := S_nonneg X n
  have he := Real.add_one_le_exp (-t * S X n)
  have h1 := Real.add_one_le_exp (t * S X n)
  have hr := (F_range X t ht.le n).2
  unfold F at hr
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-t * S X n)).le
  rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero] at h2
  let r := (1 - Real.exp (-(t * S X n))) / t
  have h3 : 0 ≤ r := div_nonneg (sub_nonneg.mpr (by rwa [neg_mul] at hr)) ht.le
  have h4 : r ≤ S X n := (div_le_iff₀ ht).mpr (by rw [neg_mul] at he; linarith)
  have h5 : S X n - 16*t ≤ r := by
    apply (le_div_iff₀ ht).mpr
    rw [neg_mul] at he
    have h6 := mul_le_mul_of_nonneg_left he (mul_nonneg ht.le hs)
    have h7 := mul_le_mul_of_nonneg_left (show S X n ^ 2 ≤ 16 by nlinarith) (sq_nonneg t)
    linarith only [h6,h7,h2]
  have e : linTarget t X n = r - 1/2 := by
    simp only [linTarget, lin, fe, F, neg_zero, zero_mul, Real.exp_zero, neg_mul, r]
    ring
  rw [e, target, abs_le, abs_le, abs_le]
  constructor
  · constructor <;> linarith
  constructor <;> constructor <;> linarith


private theorem mean_abs {X M : ℝ} (hx : 0 < X) (hm : 0 ≤ M) (f : ℕ → ℝ)
    (hf : ∀ n ∈ Icc 1 ⌊X⌋₊, |f n| ≤ M) : |avg X f| ≤ M := by
  rw [avg, abs_div, abs_of_pos hx, div_le_iff₀ hx]
  calc
    _ ≤ ∑ _n ∈ Icc 1 ⌊X⌋₊, M := (abs_sum_le_sum_abs _ _).trans (sum_le_sum hf)
    _ = M * (⌊X⌋₊:ℝ) := by simp [mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.floor_le hx.le) hm

private theorem close_mul {M ε a b c d : ℝ} (ha : |a| ≤ M) (hd : |d| ≤ M)
    (hac : |a-c| ≤ ε) (hbd : |b-d| ≤ ε) : |a*b-c*d| ≤ 2*M*ε := by
  rw [show a*b-c*d = a*(b-d)+d*(a-c) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, two_mul, add_mul]
  exact add_le_add (mul_le_mul ha hbd (abs_nonneg _) ((abs_nonneg _).trans ha))
    (mul_le_mul hd hac (abs_nonneg _) ((abs_nonneg _).trans hd))

private def Close (f g : Obs) (t : ℝ) : Prop :=
  ∀ X n, S X n ≤ 4 → |f X n| ≤ 16 ∧ |g X n| ≤ 16 ∧ |f X n - g X n| ≤ 128*t

private theorem limit_close (h : ℕ) (H : Factored h) (f : Obs)
    (ha : ∀ t : ℝ, 0 < t → ∃ g : Obs, Comb g ∧ Close f g t) : indep h f := by
  unfold indep
  simp only [sq]
  change Tendsto (cov h f f) atTop (𝓝 0)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let t := ε/32768
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨g, hg, he⟩ := ha t ht
  filter_upwards [Metric.tendsto_nhds.mp (cov_limit h H g hg) (ε/2) (by positivity),
    eventually_ge_atTop (2:ℝ), eventually_ge_atTop (h:ℝ)] with X hsmall hx hx'
  have hx0 : 0 < X := by linarith
  have hb (n : ℕ) (hn : n ∈ Icc 1 ⌊X⌋₊) (k : ℕ) (hk : k ≤ h) : S X (n+k) ≤ 4 := by
    obtain ⟨hn1,hn2⟩ := mem_Icc.mp hn
    have hl := (Nat.cast_le.mpr hn2).trans (Nat.floor_le hx0.le)
    apply S_four X (by linarith) _ (by omega)
    rw [Nat.cast_add]
    nlinarith [(Nat.cast_le.mpr hk).trans hx']
  have hb' (n : ℕ) (hn : n ∈ Icc 1 ⌊X⌋₊) := he X n (hb n hn 0 (Nat.zero_le _))
  have hu := mean_abs hx0 (by norm_num : (0:ℝ) ≤ 16) (f X) (fun n hn => (hb' n hn).1)
  have hv := mean_abs hx0 (by norm_num : (0:ℝ) ≤ 16) (g X) (fun n hn => (hb' n hn).2.1)
  have hd : |avg X (f X) - avg X (g X)| ≤ 128*t := by
    simpa only [avg, sum_sub_distrib, sub_div] using
      mean_abs hx0 (by positivity : 0 ≤ 128*t) (fun n => f X n - g X n)
        (fun n hn => (hb' n hn).2.2)
  have hp := close_mul hu hv hd hd
  have hq := mean_abs hx0 (by positivity : (0:ℝ) ≤ 2*16*(128*t))
    (fun n => f X n * f X (n+h) - g X n * g X (n+h))
    (fun n hn => close_mul (hb' n hn).1 (he X _ (hb n hn h le_rfl)).2.1
      (hb' n hn).2.2 (he X _ (hb n hn h le_rfl)).2.2)
  rw [dist_zero_right, Real.norm_eq_abs, abs_lt] at hsmall ⊢
  simp only [cov, avg, sum_sub_distrib, sub_div, abs_le] at hp hq hsmall ⊢
  unfold t at hp hq
  constructor <;> linarith

theorem independence
    (decay : ∀ h : ℕ, 0 < h → ∀ t s : ℝ, 0 ≤ t → 0 ≤ s →
      Tendsto (fun X => avg X (fun n => F X t n * F X s (n+h)) - center X t * center X s)
        atTop (𝓝 0))
    (h : ℕ) (hh : 0 < h) : indep h target ∧ indep h (fun X n => target X n ^ 2) := by
  have H : Factored h := decay h hh
  have hc (t : ℝ) (ht : 0 < t) : Comb (linTarget t) :=
    comb_lin _ _ _ _ (comb_fe 0 le_rfl) (comb_fe t ht.le)
  constructor
  · refine limit_close h H _ fun t ht => ⟨_, hc t ht, ?_⟩
    intro X n hn
    obtain ⟨h1,h2,h3⟩ := close_target t ht X n hn
    exact ⟨by linarith, by linarith, by linarith⟩
  · refine limit_close h H _ fun t ht => ⟨_, comb_sq _ (hc t ht), ?_⟩
    intro X n hn
    obtain ⟨h1,h2,h3⟩ := close_target t ht X n hn
    refine ⟨?_, ?_, ?_⟩
    · rw [abs_pow]
      exact (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans (by norm_num)
    · rw [abs_pow]
      exact (pow_le_pow_left₀ (abs_nonneg _) h2 2).trans (by norm_num)
    · simp only [sq]
      exact (close_mul h1 h2 h3 h3).trans (by linarith)

end OrdinaryPairInput
