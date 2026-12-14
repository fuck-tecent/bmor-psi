import Conjectures.Goldbach.Ogp12FiWeighted.Weights
import Conjectures.Goldbach.Ogp12FactorWeighted.FwParameters

/- The mesh argument of Ogp12FiWeighted for a product family of moduli.
   The residue stays fixed when passing to larger dyadic bounds. -/

namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux

open Conjectures.Goldbach.Ogp12FiWeighted_aux
open Finset Filter
noncomputable section

def FwEndpoint (θ σ : ℝ) : Prop := ∀ j : ℕ, ∀ᶠ X : ℝ in atTop, ∀ c : ℕ,
  ∑ q ∈ fwModuli X θ σ, err X q c ≤ X / Real.log X ^ j

def FwVarying (θ σ : ℝ) : Prop := ∀ j : ℕ, ∀ᶠ X : ℝ in atTop, ∀ (c : ℕ) (y : ℕ → ℝ),
  (∀ q ∈ fwModuli X θ σ, 0 ≤ y q ∧ y q ≤ X) →
  ∑ q ∈ fwModuli X θ σ, err (y q) q c ≤ X / Real.log X ^ j

lemma fw_mesh_sum {X θ σ : ℝ} (hx : 1 ≤ X) {N : ℕ} (hn : 1 ≤ N)
    (c : ℕ) (y : ℕ → ℝ) (hy : ∀ q ∈ fwModuli X θ σ, 0 ≤ y q ∧ y q ≤ X) :
    ∑ q ∈ fwModuli X θ σ, err (y q) q c ≤
      2 * (∑ i ∈ range (N + 1), ∑ q ∈ fwModuli X θ σ, err (node X N i) q c) +
      (∑ q ∈ fwModuli X θ σ, total X q c) / N := by
  rw [sum_comm (s := range (N + 1)), mul_sum, sum_div, ← sum_add_distrib]
  exact sum_le_sum fun q hq => mesh_single (by linarith : 0 < X)
    (hy q hq).1 (hy q hq).2 hn (mem_Icc.mp (fw_all hx hq)).1 c

theorem fw_endpoint_transfer {θ σ η ξ γ : ℝ} (hη : 0 < η) (hξ : Region ξ γ)
    (ha : θ - σ ≤ η * (ξ - γ)) (hb : σ ≤ η * γ)
    (h : FwEndpoint ξ γ) (j : ℕ) : ∀ᶠ X : ℝ in atTop, ∀ Y : ℝ, X ^ η ≤ Y → Y ≤ X →
      ∀ c : ℕ, ∑ q ∈ fwModuli X θ σ, err Y q c ≤ X / Real.log X ^ j := by
  obtain ⟨T, ht⟩ := eventually_atTop.mp (h (j + 1))
  filter_upwards [eventually_gt_atTop 1, log_large 1, log_large ((η ^ (j + 1))⁻¹),
    (tendsto_rpow_atTop hη).eventually (eventually_ge_atTop T)] with X hx hl hl' hT
  intro Y hy hyX c
  have hx' : 0 < X := by linarith
  have hl₀ : 0 < Real.log X := by linarith
  have hs := fw_mono hx.le hy (by linarith [hξ.sub_bound] : γ ≤ ξ) hξ.pos.le ha hb
  have hlog : η * Real.log X ≤ Real.log Y := by
    rw [← Real.log_rpow hx']
    exact Real.log_le_log (by positivity) hy
  have hpow : Real.log X ^ j ≤ Real.log Y ^ (j + 1) := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hlog (j + 1))
    rw [mul_pow, pow_succ (Real.log X), mul_left_comm]
    exact le_mul_of_one_le_right (by positivity) ((inv_le_iff_one_le_mul₀' (by positivity)).mp hl')
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => abs_nonneg _)).trans ?_
  refine (ht Y (hT.trans hy) c).trans ?_
  exact (div_le_div_of_nonneg_right hyX ((pow_pos hl₀ j).le.trans hpow)).trans
    (div_le_div_of_nonneg_left hx'.le (pow_pos hl₀ _) hpow)

theorem fw_varying_of_endpoint {θ σ : ℝ} (h : ∀ ξ γ, Region ξ γ → FwEndpoint ξ γ)
    (hts : Region θ σ) : FwVarying θ σ := by
  obtain ⟨η, ξ, γ, hη, hη', hξ, ha, hb⟩ := hts.enlarge
  have hθ : 0 ≤ θ := by linarith [hts.left]
  have hθ' : θ ≤ 1 := by linarith [hts.right]
  obtain ⟨k, hk⟩ := total_moment
  intro j
  let m := k + j + 1
  filter_upwards [eventually_gt_atTop 1, log_large 7, hk, power_saving hη' 3 m 0,
    fw_endpoint_transfer hη hξ ha hb (h ξ γ hξ) (m + j + 1)] with X hx hl htot hpow he
  intro c y hy
  let N := ⌊Real.log X ^ m⌋₊ + 1
  have hx' : 0 < X := by linarith
  have hl' : 0 < Real.log X := by linarith
  have hn : 1 ≤ N := Nat.succ_pos _
  have hn' : 0 < (N : ℝ) := Nat.cast_pos.mpr hn
  have hn₁ : Real.log X ^ m ≤ (N : ℝ) := by
    unfold N; push_cast; exact (Nat.lt_floor_add_one _).le
  have hn₂ : (N : ℝ) + 1 ≤ 3 * Real.log X ^ m := by
    unfold N; push_cast
    linarith [Nat.floor_le (pow_pos hl' m).le, one_le_pow₀ (show 1 ≤ Real.log X by linarith) (n := m)]
  have hr : X ^ η ≤ X / N := by
    rw [pow_zero, div_one] at hpow
    rw [le_div_iff₀ hn', mul_comm]
    exact le_trans (mul_le_mul_of_nonneg_right (by linarith : (N : ℝ) ≤ 3 * Real.log X ^ m)
      (by positivity)) hpow
  obtain ⟨hq, hqx⟩ := modulus_range hx.le hθ hθ'
  have ht : ∑ q ∈ fwModuli X θ σ, total X q c ≤ X * Real.log X ^ k :=
    (sum_le_sum_of_subset_of_nonneg (fw_all hx.le) (fun q hq _ =>
      total_nonneg hx'.le (mem_Icc.mp hq).1 c)).trans (htot _ hq hqx (fun _ => c))
  refine (fw_mesh_sum hx.le hn c y hy).trans (le_trans ?_ (mesh_algebra hx' hl k j m rfl hn₁ hn₂))
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (div_le_div_of_nonneg_right ht hn'.le)
  refine le_trans (b := ∑ _i ∈ range (N + 1), X / Real.log X ^ (m + j + 1)) ?_
    (le_of_eq (by rw [sum_const, nsmul_eq_mul, card_range, Nat.cast_add, Nat.cast_one]))
  refine sum_le_sum fun i hi => ?_
  rcases node_range hx' hn hi with hz | ⟨hlow, hupp⟩
  · simp only [hz, zero_err, sum_const_zero]; positivity
  · exact he _ (hr.trans hlow) hupp c

def FwWeighted (θ σ J C : ℝ) : Prop := ∃ K X₀ : ℝ, 0 < K ∧ ∀ X : ℝ, X₀ ≤ X →
  ∀ (c : ℕ) (y : ℕ → ℝ), (∀ q ∈ fwModuli X θ σ, 0 ≤ y q ∧ y q ≤ X) →
    ∑ q ∈ fwModuli X θ σ, tau q ^ C * err (y q) q c ≤ K * X / Real.log X ^ J

theorem fw_weighted_of_varying {θ σ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (h : FwVarying θ σ)
    (J C : ℝ) : FwWeighted θ σ J C := by
  let j := ⌈J⌉₊
  obtain ⟨k, hk⟩ := moments (C + C)
  let m := k + j
  have hev : ∀ᶠ X : ℝ in atTop, ∀ (c : ℕ) (y : ℕ → ℝ),
      (∀ q ∈ fwModuli X θ σ, 0 ≤ y q ∧ y q ≤ X) →
      ∑ q ∈ fwModuli X θ σ, tau q ^ C * err (y q) q c ≤ 2 * X / Real.log X ^ J := by
    filter_upwards [eventually_gt_atTop 1, log_large 1, hk, h (m + j)] with X hx hl ht he
    intro c y hy
    obtain ⟨hq, hqX⟩ := modulus_range hx.le hθ hθ'
    have htotal : ∑ q ∈ fwModuli X θ σ, tau q ^ (C + C) * total X q c ≤ X * Real.log X ^ k := by
      refine (sum_le_sum_of_subset_of_nonneg (fw_all hx.le) ?_).trans (ht _ hq hqX (fun _ => c))
      intro q hq _
      have hq' := (mem_Icc.mp hq).1
      exact mul_nonneg (Real.rpow_nonneg (zero_le_one.trans (one_le_tau hq')) _)
        (total_nonneg (by linarith) hq' c)
    have hlog : 0 < Real.log X := by linarith
    have hx' : 0 < X := by linarith
    calc
      _ ≤ Real.log X ^ m * (∑ q ∈ fwModuli X θ σ, err (y q) q c) +
          (∑ q ∈ fwModuli X θ σ, tau q ^ (C + C) * total X q c) / Real.log X ^ m := by
        rw [mul_sum, sum_div, ← sum_add_distrib]
        refine sum_le_sum fun q hq => ?_
        have hq' := (mem_Icc.mp (fw_all hx.le hq)).1
        have hτ := lt_of_lt_of_le zero_lt_one (one_le_tau hq')
        rw [Real.rpow_add hτ, ← sq]
        exact split_weight (by positivity) (abs_nonneg _)
          (err_le_total hq' _ (hy q hq).1 (hy q hq).2) (by positivity)
      _ ≤ Real.log X ^ m * (X / Real.log X ^ (m + j)) + X * Real.log X ^ k / Real.log X ^ m := by
        exact add_le_add (mul_le_mul_of_nonneg_left (he c y hy) (by positivity))
          (div_le_div_of_nonneg_right htotal (by positivity))
      _ = 2 * X / Real.log X ^ j := by
        rw [pow_add (Real.log X) m j, pow_add (Real.log X) k j]
        field_simp
        ring
      _ ≤ _ := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hl (Nat.le_ceil J)
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hev
  exact ⟨2, X₀, by norm_num, hX₀⟩

theorem fw_weighted_of_endpoint (h : ∀ ξ γ, Region ξ γ → FwEndpoint ξ γ)
    {θ σ : ℝ} (hr : Region θ σ) (J C : ℝ) : FwWeighted θ σ J C :=
  fw_weighted_of_varying (by linarith [hr.left]) (by linarith [hr.right])
    (fw_varying_of_endpoint h hr) J C

end
end Conjectures.Goldbach.Ogp12FactorWeighted_aux
