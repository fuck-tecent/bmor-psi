import Conjectures.Goldbach.ErdosKac1940NormalDistributionOmega
import Mathlib

open Filter Topology MeasureTheory
namespace MovingOmega
noncomputable section
private abbrev L (n : ℕ) := Real.log (Real.log (n : ℝ))
private abbrev threshold (n : ℕ) (z : ℝ) := L n + z * Real.sqrt (L n)
private abbrev omegaN (n : ℕ) : ℝ := n.primeFactors.card
private noncomputable def fixed (N : ℕ) (z : ℝ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 N).filter fun n => omegaN n ≤ threshold N z
private abbrev freq (S : Finset ℕ) (N : ℕ) : ℝ := S.card / (N : ℝ)
private abbrev g (t : ℝ) := Real.exp (-(t ^ 2) / 2)
private abbrev c := 1 / Real.sqrt (2 * Real.pi)
private abbrev F (z : ℝ) := c * ∫ t in Set.Iic z, g t
private theorem g_int : Integrable g := by
  convert integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/2) using 1
  funext x
  unfold g
  congr 1
  ring
private theorem F_diff (a b : ℝ) : F b - F a = c * ∫ t in a..b, g t := by
  unfold F
  rw [← mul_sub, intervalIntegral.integral_Iic_sub_Iic g_int.integrableOn g_int.integrableOn]
private theorem F_cont : Continuous F := by
  have h : F = fun x => c * (∫ t in (0:ℝ)..x, g t) + F 0 := by
    funext x
    linarith [F_diff 0 x]
  rw [h]
  exact (continuous_const.mul (g_int.continuous_primitive 0)).add continuous_const
private theorem fixed_lim (z : ℝ) :
    Tendsto (fun N => freq (fixed N z) N) atTop (𝓝 (F z)) :=
  Conjectures.Goldbach.ErdosKac1940NormalDistributionOmega z

private abbrev skip (N : ℕ) := N.sqrt + 4
private theorem skip_lim : Tendsto (fun N => ((skip N : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
  have hroot : Tendsto (fun N : ℕ => Real.sqrt (N : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h := (tendsto_const_nhds (x := (1:ℝ))).div_atTop hroot
  have h4 := (tendsto_const_nhds (x := (4:ℝ))).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))
  apply squeeze_zero' (Eventually.of_forall fun N => by positivity)
    _ (show Tendsto _ _ (𝓝 (0:ℝ)) from (zero_add (0:ℝ)) ▸ h.add h4)
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hn : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hsq : (N.sqrt : ℝ) ≤ Real.sqrt N := by
    apply (Real.le_sqrt (by positivity) hn.le).2
    exact_mod_cast Nat.sqrt_le' N
  have hs := Real.sq_sqrt hn.le
  dsimp only [skip, Function.comp_apply]
  push_cast
  rw [add_div]
  apply add_le_add_left
  rw [div_le_div_iff₀ hn (Real.sqrt_pos.2 hn)]
  nlinarith [mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg (N:ℝ))]
private theorem shift (z : ℝ) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ N : ℕ in atTop, ∀ n, skip N ≤ n → n ≤ N →
      threshold N (z-d) < threshold n z ∧ threshold n z < threshold N (z+d) := by
  have hL : Tendsto L atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hs := (Real.tendsto_sqrt_atTop.comp hL).eventually_gt_atTop ((1+|z|)/d)
  filter_upwards [hs, hL.eventually_ge_atTop 2] with N hbig hlog
  intro n hn hnN
  have hn1 : (1:ℝ) < n := by exact_mod_cast (by dsimp [skip] at hn; omega : 1 < n)
  have hnpos : (0:ℝ) < n := by linarith
  have hln := Real.log_pos hn1
  have hlt : N < n ^ 2 := (Nat.lt_succ_sqrt' N).trans_le (Nat.pow_le_pow_left (by dsimp [skip] at hn; omega) _)
  have h1 : L n ≤ L N := Real.log_le_log hln (Real.log_le_log hnpos (by exact_mod_cast hnN))
  have h2 : L N ≤ L n + 1 := by
    have hh : Real.log (N:ℝ) ≤ 2 * Real.log n := by
      have hN : (0:ℝ) < N := hnpos.trans_le (by exact_mod_cast hnN)
      simpa [Real.log_pow] using Real.log_le_log hN (show (N:ℝ) ≤ (n:ℝ)^2 by exact_mod_cast hlt.le)
    have hh' := Real.log_le_log (hln.trans_le (Real.log_le_log hnpos (by exact_mod_cast hnN))) hh
    rw [Real.log_mul (by norm_num) hln.ne'] at hh'
    have hc := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    dsimp [L] at *
    linarith
  have hnn : 0 ≤ L n := by linarith
  have hNN : 0 ≤ L N := by linarith
  have h3 := Real.sqrt_le_sqrt h1
  have h4 : Real.sqrt (L N) ≤ Real.sqrt (L n) + 1 := by
    nlinarith [Real.sq_sqrt hnn, Real.sq_sqrt hNN, Real.sqrt_nonneg (L n),
      Real.sqrt_nonneg (L N), sq_nonneg (Real.sqrt (L N) - (Real.sqrt (L n) + 1))]
  have h5 : |z * (Real.sqrt (L N) - Real.sqrt (L n))| ≤ |z| := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr h3)]
    exact (mul_le_mul_of_nonneg_left (by linarith : Real.sqrt (L N) - Real.sqrt (L n) ≤ 1) (abs_nonneg z)).trans_eq (mul_one _)
  have h6 := abs_le.mp h5
  change (1+|z|)/d < Real.sqrt (L N) at hbig
  have hb := (div_lt_iff₀ hd).mp hbig
  unfold threshold
  constructor <;> nlinarith [h6.1,h6.2]
private noncomputable def moving (R : ℝ → ℝ → Prop) (z : ℝ) (N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 3 N).filter fun n => R (omegaN n) (threshold n z)

private theorem cover {s t : Finset ℕ} {N : ℕ}
    (h : ∀ n ∈ s, skip N ≤ n → n ∈ t) :
    freq s N ≤ freq t N + (skip N : ℝ) / N := by
  classical
  have hs : s ⊆ t ∪ Finset.range (skip N) := by
    intro n hn
    by_cases hh : skip N ≤ n
    · exact Finset.mem_union.mpr (.inl (h n hn hh))
    · exact Finset.mem_union.mpr (.inr (Finset.mem_range.mpr (by omega)))
  have hc := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
  rw [Finset.card_range] at hc
  unfold freq
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity)

private theorem moving_lim (R : ℝ → ℝ → Prop)
    (h₁ : ∀ {u v}, u < v → R u v) (h₂ : ∀ {u v}, R u v → u ≤ v) (z : ℝ) :
    Tendsto (fun N => freq (moving R z N) N) atTop (𝓝 (F z)) := by
  classical
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : 0 < ε / 4 := by linarith
  obtain ⟨r, hr, hclose⟩ := Metric.continuousAt_iff.mp F_cont.continuousAt (ε/4) he
  let d := r/2
  have hd : 0 < d := by dsimp [d]; positivity
  have hz₁ : dist (z-d) z < r := by rw [Real.dist_eq]; simpa [d, abs_of_pos hd, abs_of_pos hr] using (show r/2 < r by linarith)
  have hz₂ : dist (z+d) z < r := by rw [Real.dist_eq]; simpa [d, abs_of_pos hd, abs_of_pos hr] using (show r/2 < r by linarith)
  have hf₁ := hclose hz₁
  have hf₂ := hclose hz₂
  filter_upwards [shift z hd, Metric.tendsto_nhds.mp (fixed_lim (z-d)) _ he,
    Metric.tendsto_nhds.mp (fixed_lim (z+d)) _ he,
    Metric.tendsto_nhds.mp skip_lim _ he] with N hshift hlo hhi hskip
  have hlow : freq (fixed N (z-d)) N ≤ freq (moving R z N) N + (skip N : ℝ)/N := by
    apply cover
    intro n hn hlarge
    obtain ⟨hnN, hnω⟩ := Finset.mem_filter.mp (show n ∈ (Finset.Icc 1 N).filter _ from hn)
    have hle := (Finset.mem_Icc.mp hnN).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by dsimp [skip] at hlarge; omega, hle⟩,
      h₁ (hnω.trans_lt (hshift n hlarge hle).1)⟩
  have hupp : freq (moving R z N) N ≤ freq (fixed N (z+d)) N + (skip N : ℝ)/N := by
    apply cover
    intro n hn hlarge
    obtain ⟨hnN, hnω⟩ := Finset.mem_filter.mp (show n ∈ (Finset.Icc 3 N).filter _ from hn)
    obtain ⟨h3, hle⟩ := Finset.mem_Icc.mp hnN
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hle⟩,
      (h₂ hnω).trans (hshift n hlarge hle).2.le⟩
  rw [Real.dist_eq, abs_lt] at *
  constructor <;> linarith

end
end MovingOmega

open MovingOmega in
theorem Conjectures.Goldbach.ErdosKac1940NormalLawPrimeFactors : (letI := Classical.propDecidable;
∀ a b : ℝ, a < b → ∀ ε : ℝ, ε > 0 → ∃ N₀ : ℕ, N₀ ≥ 3 ∧ ∀ N : ℕ, N ≥ N₀ →
  |((((Finset.Icc 3 N).filter (fun n : ℕ =>
      let ll := Real.log (Real.log (n : ℝ))
      a * Real.sqrt ll ≤ (n.primeFactors.card : ℝ) - ll ∧
      (n.primeFactors.card : ℝ) - ll ≤ b * Real.sqrt ll)).card : ℝ) / (N : ℝ))
    - (1 / Real.sqrt (2 * Real.pi)) * ∫ t in a..b, Real.exp (-(t ^ 2) / 2)| ≤ ε) := by
  classical
  letI := Classical.propDecidable
  intro a b hab ε hε
  have hl := moving_lim (· < ·) (fun h => h) (fun h => h.le) a
  have hu := moving_lim (· ≤ ·) (fun h => h.le) (fun h => h) b
  have h := hu.sub hl
  rw [F_diff] at h
  have hev := Metric.tendsto_nhds.mp h _ hε
  obtain ⟨M,hM⟩ := eventually_atTop.mp hev
  refine ⟨max 3 M, le_max_left _ _, fun N hN => ?_⟩
  have hlim := hM N ((le_max_right _ _).trans hN)
  have hsub : moving (· < ·) a N ⊆ moving (· ≤ ·) b N := by
    intro n hn
    obtain ⟨hi, ho⟩ := Finset.mem_filter.mp (show n ∈ (Finset.Icc 3 N).filter _ from hn)
    exact Finset.mem_filter.mpr ⟨hi, ho.le.trans (add_le_add_right
      (mul_le_mul_of_nonneg_right hab.le (Real.sqrt_nonneg (L n))) _)⟩
  have heq : (Finset.Icc 3 N).filter (fun n => a * Real.sqrt (L n) ≤ omegaN n - L n ∧
      omegaN n - L n ≤ b * Real.sqrt (L n)) =
      moving (· ≤ ·) b N \ moving (· < ·) a N := by
    ext n
    simp only [moving, Finset.mem_filter, Finset.mem_sdiff, threshold]
    constructor
    · rintro ⟨hi,ha,hb⟩
      exact ⟨⟨hi,by linarith⟩,fun hh => by linarith [hh.2]⟩
    · rintro ⟨⟨hi,hb⟩,hlow⟩
      have ha : ¬ omegaN n < L n + a * Real.sqrt (L n) := fun hh => hlow ⟨hi,hh⟩
      exact ⟨hi, by linarith, by linarith⟩
  have hcard := Finset.card_sdiff_add_card_eq_card hsub
  have hc : (((moving (· ≤ ·) b N \ moving (· < ·) a N).card : ℕ) : ℝ) =
      ((moving (· ≤ ·) b N).card : ℝ) - ((moving (· < ·) a N).card : ℝ) := by
    exact sub_eq_of_eq_add (by exact_mod_cast hcard.symm) |>.symm
  rw [Real.dist_eq] at hlim
  rw [heq, hc, sub_div]
  exact hlim.le
