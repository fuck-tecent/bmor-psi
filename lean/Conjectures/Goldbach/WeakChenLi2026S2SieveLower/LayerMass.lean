import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.Levels

/-!
Normalized mass adapted from Conjectures.Goldbach.RoughSemiprimeJointTenth.SieveWeights
(Goldbach-Proofs 535756d182695a46dcc52db63def774131db933d, Apache-2.0).
Only the uncut weights use the continuous sieve bounds. The loss on removing
branches is charged to the lower factor before applying the two presieves.
-/

noncomputable section
namespace Wang2.Layer

open Finset Filter WangSieve Dyadic2k.RI
open MathlibNt.SieveTheory
open scoped Topology

variable (P : Layer)

def f : ℝ := suzukiContinuousLowerFactor P.l
def adjusted : ℝ := P.f - P.δ / densityLimit P.z

theorem factor_eq : P.l * P.f =
    2 * Real.exp Real.eulerMascheroniConstant * Real.log (P.l-1) := by
  have hs := suzuki_delay.minus_first P.l P.llo.le P.lhi
  rw [rosserSieveAmplitude_eq] at hs
  exact hs

lemma density_pos : 0 < densityLimit P.z := by
  have := P.zpos
  unfold densityLimit
  positivity

theorem normalized_factor : densityLimit P.z * P.adjusted =
    4 * Real.log (P.l - 1) / (P.l * P.z) - P.δ := by
  rw [adjusted,mul_sub,mul_div_cancel₀ _ P.density_pos.ne']
  congr 1
  have hl : 0 < P.l := by linarith [P.llo]
  have hz := P.zpos
  rw [eq_div_iff (mul_pos hl hz).ne', mul_comm P.l P.z, mul_mul_mul_comm,
    mul_comm P.f, P.factor_eq]
  unfold densityLimit
  rw [Real.exp_neg]
  field_simp
  ring

lemma adjusted_pos : 0 < P.adjusted := by
  have ht := P.pos.trans P.room
  rw [← P.normalized_factor] at ht
  exact pos_of_mul_pos_right ht P.density_pos.le

def low (e : ℝ) : ℝ :=
  P.adjusted - e - (Real.exp e - 1 + e * Real.exp e) * (upperThree + e)

structure Margin (e : ℝ) : Prop where
  pos : 0 < e
  factor : 0 ≤ P.adjusted - e
  rate : 0 ≤ P.low e
  lower : P.rate ≤ (densityLimit P.z-e) * P.low e

theorem choose : ∃ e : ℝ, P.Margin e := by
  have hz : P.low 0 = P.adjusted := by simp [low]
  have hc : Continuous P.low := by unfold low; fun_prop
  have ha : Continuous (fun e : ℝ => (densityLimit P.z-e) * P.low e) := by fun_prop
  have h : ∀ᶠ e : ℝ in 𝓝[>] (0:ℝ), 0 < e := self_mem_nhdsWithin
  have hf : ∀ᶠ e : ℝ in 𝓝[>] (0:ℝ), e < P.adjusted :=
    (gt_mem_nhds P.adjusted_pos).filter_mono nhdsWithin_le_nhds
  have ht : ∀ᶠ e : ℝ in 𝓝[>] (0:ℝ), 0 < P.low e :=
    (hc.continuousAt.eventually (lt_mem_nhds
      (show 0 < P.low 0 by rw [hz]; exact P.adjusted_pos))).filter_mono nhdsWithin_le_nhds
  have hl : ∀ᶠ e : ℝ in 𝓝[>] (0:ℝ), P.rate < (densityLimit P.z-e) * P.low e := by
    apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
    apply ha.continuousAt.eventually
    exact lt_mem_nhds (show P.rate < (densityLimit P.z-0)*P.low 0 by
      rw [sub_zero,hz,P.normalized_factor]
      exact P.room)
  obtain ⟨e,he,hf,ht,hl⟩ := (h.and (hf.and (ht.and hl))).exists
  exact ⟨e,he,sub_nonneg.mpr hf.le,ht.le,hl.le⟩

structure Mass (e : ℝ) (L : ℕ) : Prop where
  below : ∀ η : ℝ, rosserDensityProduct (P.primes η L) * (P.f-e) ≤
    oddTotientMass (P.D false L) (P.large false η L)
  above : ∀ η : ℝ, oddTotientMass (P.D false L) (P.large true η L) ≤
    rosserDensityProduct (P.primes η L) * (upperThree + e)
  ratioL : densityLimit P.z-e ≤ densityRatio P.z L

theorem mass_eventually {e : ℝ} (he : 0 < e) : ∀ᶠ L : ℕ in atTop, P.Mass e L := by
  have hl : 0 < P.l := by linarith [P.llo]
  have hz : P.z * 3 < P.level true := by norm_num [level]; linarith [P.zhi]
  filter_upwards [densityRatio_bounds P.zpos (by linarith [P.zhi]) he,
    band_cut P.zpos.le hl P.cut,
    (floor_power_tendsto (P.range_level false).1).eventually
      (rosser_lower_density P.llo.le he), band_upper_mass P.zpos hz he,
    eventually_ge_atTop 1] with L hb hcut h₁ h₂ hL
  refine ⟨fun η => h₁ _ (fun _ hp => band_gt hp) (hcut η), ?_, hb.1⟩
  intro η
  rw [oddMass_extend (P.upper_le hL) (P.outer_support true η)]
  exact h₂ η

theorem normalized {L k : ℕ} {a b w : ArithmeticFunction ℝ} {η e : ℝ}
    (hη : η < 1/100000) (hu : L ≤ 2^k) (hL : 1 < L)
    (ht : P.Margin e) (hr : P.Mass e L) (hs : SeedPair η e L a b)
    (hp : HasPrimeSupport (P.primes η L) w) (hw : Supported (P.D false L) w)
    (hl : oddTotientMass (P.D false L) (P.large false η L) -
      oddTotientMass (P.D false L) w ≤
      P.δ / densityLimit P.z * rosserDensityProduct (P.primes η L)) :
    P.rate * base L ≤ (L:ℝ) * oddTotientMass (total k)
      (presievedLower a b w (P.large true η L)) := by
  have hU : Supported (P.D false L) (P.large true η L) :=
    rosser_support (fun _ h => band_info h) (P.upper_le hL.le)
  have hd := presievedRosser_totient_mass (band_disjoint η P.z L)
    a b w (P.large true η L) hs.lower.prime hs.upper.prime hp (P.outer_prime true)
    (P.total_budget false hu) hs.lower.support hs.upper.support hw hU
  have hb : rosserDensityProduct (P.primes η L) * (P.adjusted - e) ≤
      oddTotientMass (P.D false L) w := by
    unfold adjusted
    linarith only [hr.below η, hl]
  have hf : 0 ≤ upperThree + e := add_nonneg (by unfold upperThree; positivity) ht.pos.le
  have hm : rosserDensityProduct (primeSet P.z L) * P.low e ≤
      oddTotientMass (total k) (presievedLower a b w (P.large true η L)) := by
    rw [hd.1, ← density_split hL.le (show η ≤ P.z by linarith [P.zlo])]
    exact (presievedRosser_density_bounds (density_nonneg η L) (density_band_nonneg η P.z L)
      ht.factor hf hs.massL hs.massU hs.massV hs.massLU hb (hr.above η)).1
  have h₁ := ht.lower.trans (mul_le_mul_of_nonneg_right hr.ratioL ht.rate)
  refine (mul_le_mul_of_nonneg_right h₁ (base_pos universal_half hL).le).trans ?_
  rw [mul_right_comm (densityRatio _ _),densityRatio_eq hL,mul_assoc (L:ℝ)]
  exact mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)

end Wang2.Layer
end
