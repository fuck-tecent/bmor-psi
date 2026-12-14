import Conjectures.Goldbach.Ogp12FiPrimes.Core
import Conjectures.Goldbach.Ogp12FactorWeighted.FwMesh

/- Adapted from the product-modulus mesh in Ogp12FactorWeighted and
   the prime mass estimates in Ogp12FiPrimes.Assembly. The factor two
   in the prime error bound is retained through the weighted step. -/

namespace Conjectures.Goldbach.Ogp12FactorPrimes_aux

open Conjectures.Goldbach.Ogp12FiWeighted_aux Conjectures.Goldbach.Ogp12FiPrimes_aux
open Conjectures.Goldbach.Ogp12FactorWeighted_aux
open Finset Filter
noncomputable section

def FpEndpoint (θ σ : ℝ) : Prop := ∀ j : ℕ, ∀ᶠ X : ℝ in atTop, ∀ c : ℕ,
  ∑ q ∈ fwModuli X θ σ, primeErr X q c ≤ X / Real.log X ^ j

def FpVarying (θ σ : ℝ) : Prop := ∀ j : ℕ, ∀ᶠ X : ℝ in atTop, ∀ (c : ℕ) (y : ℕ → ℝ),
  (∀ q ∈ fwModuli X θ σ, 0 ≤ y q ∧ y q ≤ X) →
  ∑ q ∈ fwModuli X θ σ, primeErr (y q) q c ≤ X / Real.log X ^ j

structure FpMeshData : Prop where
  zero : ∀ q c, primeErr 0 q c = 0
  point : ∀ {X y : ℝ}, 0 < X → 0 ≤ y → y ≤ X → ∀ {N q : ℕ}, 1 ≤ N → 1 ≤ q → ∀ c : ℕ,
    primeErr y q c ≤ 2 * (∑ i ∈ range (N + 1), primeErr (node X N i) q c) + total X q c / N
  bound : ∀ {X y : ℝ} {q : ℕ}, 1 ≤ q → ∀ c : ℕ, 0 ≤ y → y ≤ X →
    primeErr y q c ≤ 2 * total X q c

lemma fp_mesh_sum (d : FpMeshData) {X θ σ : ℝ} (hx : 1 ≤ X) {N : ℕ} (hn : 1 ≤ N)
    (c : ℕ) (y : ℕ → ℝ) (hy : ∀ q ∈ fwModuli X θ σ, 0 ≤ y q ∧ y q ≤ X) :
    ∑ q ∈ fwModuli X θ σ, primeErr (y q) q c ≤
      2 * (∑ i ∈ range (N + 1), ∑ q ∈ fwModuli X θ σ, primeErr (node X N i) q c) +
      (∑ q ∈ fwModuli X θ σ, total X q c) / N := by
  rw [sum_comm (s := range (N + 1)), mul_sum, sum_div, ← sum_add_distrib]
  exact sum_le_sum fun q hq => d.point (by linarith : 0 < X)
    (hy q hq).1 (hy q hq).2 hn (mem_Icc.mp (fw_all hx hq)).1 c

theorem fp_endpoint_transfer {θ σ η ξ γ : ℝ} (hη : 0 < η) (hξ : Region ξ γ)
    (ha : θ - σ ≤ η * (ξ - γ)) (hb : σ ≤ η * γ)
    (h : FpEndpoint ξ γ) (j : ℕ) : ∀ᶠ X : ℝ in atTop, ∀ Y : ℝ, X ^ η ≤ Y → Y ≤ X →
      ∀ c : ℕ, ∑ q ∈ fwModuli X θ σ, primeErr Y q c ≤ X / Real.log X ^ j := by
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

theorem fp_varying_of_endpoint (d : FpMeshData) {θ σ : ℝ} (h : ∀ ξ γ, Region ξ γ → FpEndpoint ξ γ)
    (hts : Region θ σ) : FpVarying θ σ := by
  obtain ⟨η, ξ, γ, hη, hη', hξ, ha, hb⟩ := hts.enlarge
  have hθ : 0 ≤ θ := by linarith [hts.left]
  have hθ' : θ ≤ 1 := by linarith [hts.right]
  obtain ⟨k, hk⟩ := total_moment
  intro j
  let m := k + j + 1
  filter_upwards [eventually_gt_atTop 1, log_large 7, hk, power_saving hη' 3 m 0,
    fp_endpoint_transfer hη hξ ha hb (h ξ γ hξ) (m + j + 1)] with X hx hl htot hpow he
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
  refine (fp_mesh_sum d hx.le hn c y hy).trans (le_trans ?_ (mesh_algebra hx' hl k j m rfl hn₁ hn₂))
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (div_le_div_of_nonneg_right ht hn'.le)
  refine le_trans (b := ∑ _i ∈ range (N + 1), X / Real.log X ^ (m + j + 1)) ?_
    (le_of_eq (by rw [sum_const, nsmul_eq_mul, card_range, Nat.cast_add, Nat.cast_one]))
  refine sum_le_sum fun i hi => ?_
  rcases node_range hx' hn hi with hz | ⟨hlow, hupp⟩
  · simp only [hz, d.zero, sum_const_zero]; positivity
  · exact he _ (hr.trans hlow) hupp c

def FpWeighted (θ σ J C : ℝ) : Prop := ∃ K X₀ : ℝ, 0 < K ∧ ∀ X : ℝ, X₀ ≤ X →
  ∀ (c : ℕ) (y : ℕ → ℝ), (∀ q ∈ fwModuli X θ σ, 0 ≤ y q ∧ y q ≤ X) →
    ∑ q ∈ fwModuli X θ σ, tau q ^ C * primeErr (y q) q c ≤ K * X / Real.log X ^ J

theorem fp_weighted_of_varying (d : FpMeshData) {θ σ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (h : FpVarying θ σ)
    (J C : ℝ) : FpWeighted θ σ J C := by
  let j := ⌈J⌉₊
  obtain ⟨k, hk⟩ := moments (C + C)
  let m := k + j
  have hev : ∀ᶠ X : ℝ in atTop, ∀ (c : ℕ) (y : ℕ → ℝ),
      (∀ q ∈ fwModuli X θ σ, 0 ≤ y q ∧ y q ≤ X) →
      ∑ q ∈ fwModuli X θ σ, tau q ^ C * primeErr (y q) q c ≤ 3 * X / Real.log X ^ J := by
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
      _ ≤ Real.log X ^ m * (∑ q ∈ fwModuli X θ σ, primeErr (y q) q c) +
          (2 * ∑ q ∈ fwModuli X θ σ, tau q ^ (C + C) * total X q c) / Real.log X ^ m := by
        rw [mul_sum, mul_sum, sum_div, ← sum_add_distrib]
        refine sum_le_sum fun q hq => ?_
        have hq' := (mem_Icc.mp (fw_all hx.le hq)).1
        have hτ := lt_of_lt_of_le zero_lt_one (one_le_tau hq')
        rw [Real.rpow_add hτ, ← sq]
        have hsw := split_weight (by positivity : 0 ≤ tau q ^ C) (abs_nonneg _)
          (d.bound hq' c (hy q hq).1 (hy q hq).2) (by positivity : 0 < Real.log X ^ m)
        unfold primeErr
        exact hsw.trans_eq (by ring)
      _ ≤ Real.log X ^ m * (X / Real.log X ^ (m + j)) + 2 * (X * Real.log X ^ k) / Real.log X ^ m := by
        exact add_le_add (mul_le_mul_of_nonneg_left (he c y hy) (by positivity))
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htotal (by norm_num)) (by positivity))
      _ = 3 * X / Real.log X ^ j := by
        rw [pow_add (Real.log X) m j, pow_add (Real.log X) k j]
        field_simp
        ring
      _ ≤ _ := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hl (Nat.le_ceil J)
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hev
  exact ⟨3, X₀, by norm_num, hX₀⟩

theorem fp_weighted_from_mesh (d : FpMeshData) (h : ∀ ξ γ, Region ξ γ → FpEndpoint ξ γ)
    {θ σ : ℝ} (hr : Region θ σ) (J C : ℝ) : FpWeighted θ σ J C :=
  fp_weighted_of_varying d (by linarith [hr.left]) (by linarith [hr.right])
    (fp_varying_of_endpoint d h hr) J C

end
end Conjectures.Goldbach.Ogp12FactorPrimes_aux
