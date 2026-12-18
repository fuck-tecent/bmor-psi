import Conjectures.Cuts.Refute20a9f61063251284452456cd.Debit
import Conjectures.Cuts.Refute20a9f61063251284452456cd.PairMass
import Conjectures.Cuts.Refute20a9f61063251284452456cd.ShortEnergy
import Conjectures.Cuts.Refute20a9f61063251284452456cd.Sizes
import Conjectures.Cuts.Refute20a9f61063251284452456cd.SquareLoss
import Conjectures.Cuts.Refute20a9f61063251284452456cd.PrimeBound

/-!
Construction of continuous light and discarded parts. The number of prime scales
is selected before the short-polynomial cutoff and the excluded small primes.
-/
noncomputable section
namespace Shift20
open MeasureTheory Filter Dir

private theorem price_power {K m : ℕ} {ε : ℝ} (hb : 1 ≤ Real.log K)
    (hm : 0 < m) (hmε : 12 ≤ ε * m) :
    step m K ^ (12*m) ≤ (Real.log K)^ε := by
  have hm' : (0:ℝ) < m := by positivity
  unfold step
  rw [← Real.rpow_natCast, ← Real.rpow_mul (zero_le_one.trans hb)]
  apply Real.rpow_le_rpow_of_exponent_le hb
  push_cast
  rw [one_div, inv_mul_eq_div,div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hmε hm'.le]

private theorem price_pair {K m X R H P : ℕ} {C ε : ℝ}
    (h : Budget m K X R P H (step m K) C) (hmε : 12 ≤ ε * m) :
    (∫ s in Set.Icc (-14:ℝ) 14, ∫ t in box K,
      saved m K X R P H (step m K) t * saved m K X R P H (step m K) (t+s)) ≤
      (28 * m * 200 * 2 * reserve C P) * K * (Real.log K)^(2+ε) := by
  refine h.pair_mass.trans ?_
  have hm := h.hm
  have hp := price_power h.base (by omega : 0 < m) hmε
  have hr := reserve_pos C P
  have hb : 0 < Real.log K := zero_lt_one.trans_le h.base
  rw [Real.rpow_add hb,Real.rpow_two]
  calc
    _ ≤ 28 * m * (200 * K * (2 * reserve C P * (Real.log K)^2 * (Real.log K)^ε)) := by
      gcongr
    _ = _ := by ring

private theorem price_total {K m X R H P : ℕ} {C α u ρ D : ℝ}
    (h : Budget m K X R P H u C) (ha : 0 < α)
    (hgap : gapCost X R ≤ 2*α*Real.log K) (hsq : squareCost P K ≤ α*Real.log K)
    (h₁ : 1 ≤ α*Real.log K) (hres : reserve C P / u ≤ α)
    (hc : (D + 57600 * m) * α ≤ ρ) {V : ℝ → ℝ}
    (hv : Continuous V) (hc' : (∫ t in box K, V t) ≤ D*α*K*Real.log K) :
    (∫ t in box K, V t + 16 * total m K X R P H u t) ≤ ρ*K*Real.log K := by
  have hi : IntegrableOn V (box K) := hv.integrableOn_Icc
  have hj : IntegrableOn (total m K X R P H u) (box K) :=
    (total_cont m K X R P H u).integrableOn_Icc
  rw [integral_add hi (hj.integrable.const_mul _),integral_const_mul]
  linarith only [hc',h.total_bound ha hgap hsq h₁ hres,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc
      (Nat.cast_nonneg (α:=ℝ) K)) (zero_le_one.trans h.base)]

theorem low_moments : LowMoments := by
  intro ε ρ he hr
  obtain ⟨m,hm⟩ := exists_nat_gt (max 2 (12/ε))
  have hm' : 2 ≤ m := by exact_mod_cast (le_of_lt (lt_of_le_of_lt (le_max_left _ _) hm))
  have hm₀ : 0 < m := by omega
  have hmε : 12 ≤ ε * m := by
    rw [mul_comm]
    exact ((div_lt_iff₀ he).mp ((le_max_right _ _).trans_lt hm)).le
  obtain ⟨D,hD,hshort⟩ := short_energy
  let α := min (1/20) (ρ/(D+57600*m))
  have ha : 0 < α := by unfold α; positivity
  have ha' : α < 1/10 := (min_le_left _ _).trans_lt (by norm_num)
  have hc : (D+57600*m) * α ≤ ρ := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  obtain ⟨P,_,hsq⟩ := square_loss α ha
  obtain ⟨C,hp⟩ := primeData prime_bound
  have hcst := reserve_pos C P
  refine ⟨28 * m * 200 * 2 * reserve C P, by positivity, ?_⟩
  have ht := step_toTop hm₀
  have hlog : Tendsto (fun K : ℕ => Real.log K) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (100:ℕ),hshort α ha ha',hsq,
    sizes prime_bound m hm' α ha ha',gap_loss α ha ha',ht.eventually_ge_atTop 1,
    ht.eventually_ge_atTop (reserve C P / α),hlog.eventually_ge_atTop (1/α)]
    with K hk hs hsquare hsize hgap hu hres hb
  let X := ⌊(K:ℝ)^(1/2-α)⌋₊
  let R := ⌊(K:ℝ)^(1/2-2*α)⌋₊
  let u := step m K
  let H := ⌊u⌋₊
  have h : Budget m K X R P H u C :=
    ⟨hp,hm',hk,hu,step_pow hm₀ (by omega),hsize⟩
  have h₁ : 1 ≤ α * Real.log K := by rw [mul_comm]; exact (div_le_iff₀ ha).mp hb
  have h₂ : reserve C P / u ≤ α := by
    rw [div_le_iff₀ (zero_lt_one.trans_le h.hu),mul_comm]
    exact (div_le_iff₀ ha).mp hres
  obtain ⟨V,hV,hVp,hVb,hVi⟩ := hs
  refine ⟨saved m K X R P H u,fun t => V t + 16 * total m K X R P H u t,
    saved_cont _ _ _ _ _ _ _, hV.add (continuous_const.mul (total_cont _ _ _ _ _ _ _)),
    fun t => Energy.retain_nonneg _ _ _ _ _ _, fun t => ?_, fun t ht => ?_,
    price_total h ha hgap hsquare h₁ h₂ hc hV hVi, price_pair h hmε⟩
  · exact add_nonneg (hVp t) (mul_nonneg (by norm_num) (total_pos hu _ _ _ _ _ _ _))
  · linarith only [hVb t ht, saved_energy m K X R P H u t]

end Shift20
