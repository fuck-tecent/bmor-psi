import Conjectures.Goldbach.Hx1454MeanSquare.Part004

/- Copyright 2026 Tianbao Zhou, Lutong Zou, Kairui Yang, Xu Miao and Tong Yang
CC BY 4.0 https://creativecommons.org/licenses/by/4.0/
Adapted from https://github.com/czynb666/goldbach-19-8/tree/a1e203b0e313cec3c4027392e8e6724ce1237891/lean
Changed module layout, namespaces and large power calculations.
Omitted diagnostic commands. -/

/- Goldbach19.PrimeEnergy -/
section
namespace HXMS19.ExtendedModel

open Finset AddCircle GoldbachDensityCircle ArithmeticFunction

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {ψ : ℝ → ℝ} {X : ℕ}

private theorem vanish (hψ : Cutoff ψ) (hX : 0 < X) {j : ℕ}
    (hj : j ∉ range (4 * X)) : weights ψ X j = 0 := by
  have hh : (4 : ℝ) * X ≤ j := by exact_mod_cast (not_lt.mp (mt mem_range.mpr hj))
  simp [weights, hψ.zero _ ((one_le_div (by positivity : 0 < (4 : ℝ) * X)).mpr hh)]

theorem weight_norm (hψ : Cutoff ψ) (hm : AntitoneOn ψ (Set.Ici 0)) (X j : ℕ) :
    ‖weights ψ X j‖ ≤ 1 := by
  let u := (j : ℝ) / (4 * X)
  have hp : 0 ≤ u := by unfold u; positivity
  have hu : ψ u ≤ 1 := (hm (by simp : (0 : ℝ) ∈ Set.Ici 0) hp hp).trans_eq (hψ.one 0 le_rfl (by norm_num))
  have hl : 0 ≤ ψ u := by
    rcases le_total 1 u with h | h
    · exact (hψ.zero _ h).ge
    · exact (hψ.zero 1 le_rfl).ge.trans (hm hp (by norm_num : (1 : ℝ) ∈ Set.Ici 0) h)
  rw [weights]
  split
  · simp
  · change ‖(ψ u : ℂ)‖ ≤ 1
    rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hl]

theorem kernel_size (hψ : Cutoff ψ) (hm : AntitoneOn ψ (Set.Ici 0)) (hX : 0 < X)
    (t : AddCircle (1 : ℝ)) :
    ‖positiveFrequencySeries (weights ψ X) t‖ ≤ 4 * (X : ℝ) := by
  rw [positiveFrequencySeries, tsum_eq_sum (s := range (4*X))]
  · apply (norm_sum_le _ _).trans
    apply le_trans (b := ∑ _j ∈ range (4*X), (1 : ℝ))
    · apply sum_le_sum
      intro j _
      simpa using weight_norm hψ hm X j
    · simp
  · intro j hj
    rw [vanish hψ hX hj, zero_mul]

theorem prime_energy_log (hψ : Cutoff ψ) (hm : AntitoneOn ψ (Set.Ici 0)) (hX : 0 < X) :
    (∫ t, ‖positiveFrequencySeries (primeWeights ψ X) t‖ ^ 2 ∂haarAddCircle) ≤
      4 * (X : ℝ) * Real.log (4 * (X : ℝ)) ^ 2 := by
  have hx1 : 1 ≤ (X : ℝ) := by exact_mod_cast hX
  rw [series_energy (primeWeights_summable hψ hX), tsum_eq_sum (s := range (4*X))]
  · calc
      _ ≤ ∑ _j ∈ range (4*X), Real.log (4 * (X : ℝ)) ^ 2 := by
        refine sum_le_sum fun j hj => pow_le_pow_left₀ (norm_nonneg _) ?_ _
        rw [primeWeights, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg vonMangoldt_nonneg]
        apply (mul_le_of_le_one_right vonMangoldt_nonneg (weight_norm hψ hm X j)).trans
        by_cases hz : j = 0
        · subst j
          simp only [ArithmeticFunction.map_zero]
          exact Real.log_nonneg (by linarith)
        have hjp : 0 < (j : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
        have hb : (j : ℝ) ≤ 4 * X := by exact_mod_cast (mem_range.mp hj).le
        apply (vonMangoldt_le_log (n := j)).trans
        exact Real.log_le_log hjp hb
      _ = _ := by simp
  · intro j hj
    simp [primeWeights, vanish hψ hX hj]

theorem prime_energy (hψ : Cutoff ψ) (hm : AntitoneOn ψ (Set.Ici 0)) (hX : 0 < X) :
    (∫ t, ‖positiveFrequencySeries (primeWeights ψ X) t‖ ^ 2 ∂haarAddCircle) ≤
      40000 * (X : ℝ) ^ (1 + 1/48 : ℝ) := by
  have hx1 : 1 ≤ (X : ℝ) := by exact_mod_cast hX
  have hx : 0 < (X : ℝ) := by positivity
  have hlog : Real.log (4*(X:ℝ)) ≤ 100 * (X:ℝ)^(1/96:ℝ) := by
    rw [Real.log_mul (by norm_num) hx.ne']
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4),
      Real.one_le_rpow hx1 (by norm_num : (0 : ℝ) ≤ 1 / 96),
      Real.log_le_rpow_div hx.le (by norm_num : (0 : ℝ) < 1 / 96)]
  apply (prime_energy_log hψ hm hX).trans
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (Real.log_nonneg (by linarith : 1 ≤ 4*(X:ℝ))) hlog 2) (by positivity :
      0 ≤ 4*(X:ℝ))).trans_eq
  rw [mul_pow, ← Real.rpow_mul_natCast hx.le, Real.rpow_add hx, Real.rpow_one]
  norm_num
  ring

end HXMS19.ExtendedModel
end

/- Goldbach19.ShortArcs -/
section
namespace HXMS19.ArcChoice

open AddCircle Finset MeasureTheory GoldbachDensity GoldbachDensityCircle ExtendedModel

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem mixed_point {M D S : ℂ} {B : ℝ} (hb : 0 ≤ B) (he : S = D + M)
    (h : ‖M‖ ≤ B ∨ ‖D‖ ≤ B) :
    ‖M * D‖ ^ 2 ≤ 2 * (‖D‖ ^ 4 + B ^ 2 * ‖S‖ ^ 2) := by
  have hmul : ‖M * D‖ ≤ ‖D‖ ^ 2 + B * ‖S‖ := by
    rw [norm_mul]
    by_cases hle : ‖M‖ ≤ ‖D‖
    · rw [sq]
      exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right hle (norm_nonneg _))
        (mul_nonneg hb (norm_nonneg _))
    have hd : ‖D‖ ≤ B := h.elim (fun hm => (le_of_not_ge hle).trans hm) id
    have hm : ‖M‖ ≤ ‖S‖ + ‖D‖ := by
      rw [show M = S - D by rw [he]; ring]
      exact norm_sub_le _ _
    nlinarith only [mul_le_mul_of_nonneg_right hm (norm_nonneg D),
      mul_le_mul_of_nonneg_right hd (norm_nonneg S)]
  apply (pow_le_pow_left₀ (norm_nonneg _) hmul 2).trans
  linarith only [sq_nonneg (‖D‖ ^ 2 - B * ‖S‖)]

variable {ψ : ℝ → ℝ} {X : ℕ}

private theorem integral_step {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f g h : α → ℝ) (B R : ℝ) (hf : Integrable f μ) (hg : Integrable g μ)
    (hh : Integrable h μ) (hr : (∫ t, h t ∂μ) ≤ R)
    (hp : ∀ t, f t ≤ 2 * (g t + B ^ 2 * h t)) :
    (∫ t, f t ∂μ) ≤ 2 * ((∫ t, g t ∂μ) + B ^ 2 * R) := by
  have hb : Integrable (fun t => B ^ 2 * h t) μ := hh.const_mul _
  calc
    _ ≤ ∫ t, 2 * (g t + B ^ 2 * h t) ∂μ := integral_mono hf ((hg.add hb).const_mul 2) hp
    _ = 2 * ((∫ t, g t ∂μ) + B ^ 2 * (∫ t, h t ∂μ)) := by
      rw [integral_const_mul, integral_add hg hb, integral_const_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hr (sq_nonneg _))) (by norm_num)

private theorem mixed_integral {M D S : AddCircle (1 : ℝ) → ℂ} {B R : ℝ}
    (hB : 0 ≤ B) (he : ∀ t, S t = D t + M t)
    (h : ∀ t, ‖M t‖ ≤ B ∨ ‖D t‖ ≤ B)
    (hd : MemLp (fun t => D t ^ 2) 2 haarAddCircle)
    (hi : MemLp (fun t => M t * D t) 2 haarAddCircle)
    (hs' : MemLp S 2 haarAddCircle)
    (hr : (∫ t, ‖S t‖ ^ 2 ∂haarAddCircle) ≤ R) :
    (∫ t, ‖M t * D t‖ ^ 2 ∂haarAddCircle) ≤
      2 * ((∫ t, ‖D t‖ ^ 4 ∂haarAddCircle) + B ^ 2 * R) := by
  have hD : Integrable (fun t => ‖D t‖ ^ 4) haarAddCircle := by
    have heq : (fun t => ‖D t‖ ^ 4) = (fun t => ‖D t ^ 2‖ ^ 2) := by
      funext t
      rw [norm_pow, ← pow_mul]
    rw [heq]
    exact hd.norm.integrable_sq
  have hI : Integrable (fun t => ‖M t * D t‖ ^ 2) haarAddCircle := hi.norm.integrable_sq
  have hs : Integrable (fun t => ‖S t‖ ^ 2) haarAddCircle := hs'.norm.integrable_sq
  exact integral_step _ _ _ B R hI hD hs hr fun t => mixed_point hB (he t) (h t)

theorem finite_mixed (hψ : Cutoff ψ) (hm : AntitoneOn ψ (Set.Ici 0)) (hx : 0 < X)
    {B : ℝ} (hB : 0 ≤ B) :
    let D := discrepancy ψ X (pick (order X))
    let M := localModel ψ X (pick (order X))
    (∀ t, ‖M t‖ ≤ B ∨ ‖D t‖ ≤ B) →
    (∫ t, ‖M t * D t‖ ^ 2 ∂haarAddCircle) ≤
      2 * ((∫ t, ‖D t‖ ^ 4 ∂haarAddCircle) + B ^ 2 * (40000 * (X : ℝ) ^ (1 + 1/48 : ℝ))) := by
  intro D M h
  let S := positiveFrequencySeries (primeWeights ψ X)
  have hS : MemLp S 2 haarAddCircle :=
    (series_continuous (primeWeights_summable hψ hx)).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hq := order_ge_two hx
  obtain ⟨hsel, hp⟩ := pick_spec (show 0 < order X by omega)
  obtain ⟨hd, hi, _⟩ := cell_integrability hψ hx (majorArcIndices (order X))
    (pick (order X)) (fun t => (hp t).1)
    (fun i _ => measurableSet_eq_fun hsel measurable_const)
  have he (t) : S t = D t + M t := (sub_add_cancel (S t) (M t)).symm
  exact mixed_integral hB he h hd hi hS (prime_energy hψ hm hx)

def Short (X : ℕ) (j : ℕ × ℕ) (t : AddCircle (1 : ℝ)) : Prop :=
  (j.1 : ℝ) ≤ (X : ℝ) ^ (1/3 : ℝ) ∧ cost j t ≤ (X : ℝ) ^ (-2/3 : ℝ)

theorem kernel_outside (hψ : Cutoff ψ) (hm : AntitoneOn ψ (Set.Ici 0)) (hx : 0 < X)
    {j : ℕ × ℕ} {t : AddCircle (1 : ℝ)} (hout : ¬ Short X j t) :
    ‖positiveFrequencySeries (weights ψ X) (t - (arcCenter j : AddCircle (1 : ℝ)))‖ ≤
      4 * (j.1 : ℝ) * (X : ℝ) ^ (2/3 : ℝ) := by
  have hx' : 0 < (X : ℝ) := by positivity
  by_cases hq : (j.1 : ℝ) ≤ (X : ℝ) ^ (1/3 : ℝ)
  · have hc : (X : ℝ) ^ (-2/3 : ℝ) < cost j t := lt_of_not_ge (fun h => hout ⟨hq, h⟩)
    have he : t - (arcCenter j : AddCircle (1 : ℝ)) =
        (arcCoordinate j t : AddCircle (1 : ℝ)) := by
      have h := lift_arcCoordinate j t
      rw [AddCircle.coe_add] at h
      exact sub_eq_of_eq_add h.symm
    rw [he]
    have ht := kernel_decay hψ hm hx (coordinate_half j t)
    have hc' : 1 < (j.1 : ℝ) * |arcCoordinate j t| * (X : ℝ) ^ (2/3 : ℝ) := by
      rw [show (-2/3 : ℝ) = -(2/3 : ℝ) by norm_num, Real.rpow_neg hx'.le, ← one_div] at hc
      exact (div_lt_iff₀ (by positivity : 0 < (X : ℝ) ^ (2/3 : ℝ))).mp hc
    have hd : 0 < |arcCoordinate j t| := pos_of_mul_pos_right
      (show 0 < cost j t from (by positivity : 0 < (X : ℝ) ^ (-2/3 : ℝ)).trans hc)
      (Nat.cast_nonneg _)
    apply le_of_mul_le_mul_left _ hd
    linarith only [ht, hc']
  · apply (kernel_size hψ hm hx _).trans
    have he : (X : ℝ) ^ (1/3 : ℝ) * (X : ℝ) ^ (2/3 : ℝ) = X := by
      rw [← Real.rpow_add hx']
      norm_num
    linarith only [he, mul_le_mul_of_nonneg_right (le_of_not_ge hq)
      (by positivity : 0 ≤ (X : ℝ) ^ (2/3 : ℝ))]

theorem outside_short :
    ∃ C : ℝ, 0 < C ∧ ∀ (ψ : ℝ → ℝ), Cutoff ψ → AntitoneOn ψ (Set.Ici 0) →
      ∀ X : ℕ, 4 ≤ X → ∀ t, ¬ Short X (pick (order X) t) t →
        ‖localModel ψ X (pick (order X)) t‖ ≤ C * (X : ℝ) ^ (65/96 : ℝ) := by
  obtain ⟨C, hC, hφ⟩ := totient_ratio_bound (by norm_num : (0 : ℝ) < 1/96)
  refine ⟨4*C, by positivity, ?_⟩
  intro ψ hψ hm X hX t hout
  have hx : 0 < X := by omega
  have hx4 : 4 ≤ (X : ℝ) := by exact_mod_cast hX
  have hx' : 0 < (X : ℝ) := by positivity
  let j := pick (order X) t
  have hq := order_ge_two hx
  obtain ⟨hj, hjq, _⟩ := mem_majorArcIndices.mp ((pick_spec
    (show 0 < order X by omega)).2 t).1
  have hle : (j.1 : ℝ) ≤ X := by
    apply le_trans (Nat.cast_le.mpr hjq)
    apply le_trans (Nat.floor_le (Real.sqrt_nonneg _))
    exact (Real.sqrt_le_iff.mpr ⟨hx'.le, by nlinarith⟩)
  have hratio : (j.1 : ℝ) / j.1.totient ≤ C * (X : ℝ) ^ (1/96 : ℝ) :=
    (hφ j.1 hj).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hle (by norm_num)) hC.le)
  rw [localModel, norm_mul, norm_div, Complex.norm_natCast]
  apply (mul_le_mul (div_le_div_of_nonneg_right (norm_moebius_le j.1)
    (Nat.cast_nonneg _)) (kernel_outside hψ hm hx hout)
    (norm_nonneg _) (by positivity)).trans
  calc
    _ = 4 * ((j.1 : ℝ) / j.1.totient) * (X : ℝ) ^ (2/3 : ℝ) := by
      dsimp only [j]
      ring
    _ ≤ 4 * (C * (X : ℝ) ^ (1/96 : ℝ)) * (X : ℝ) ^ (2/3 : ℝ) := by gcongr
    _ = _ := by
      rw [show (65/96 : ℝ) = 1/96 + 2/3 by norm_num, Real.rpow_add hx']
      ring

def Fourth (ψ : ℝ → ℝ) (ε : ℝ) : Prop :=
  ∃ A : ℝ, ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
    let D := discrepancy ψ X (pick (order X))
    (∫ t, ‖D t‖ ^ 4 ∂haarAddCircle) ≤ A * (X : ℝ) ^ (19 / 8 + ε)

def ShortError (ψ : ℝ → ℝ) : Prop :=
  ∃ B : ℝ, ∃ N : ℕ, ∀ X : ℕ, N ≤ X → ∀ t, Short X (pick (order X) t) t →
    ‖discrepancy ψ X (pick (order X)) t‖ ≤ B * (X : ℝ) ^ (65/96 : ℝ)

theorem two_of_short (hψ : Cutoff ψ) (hm : AntitoneOn ψ (Set.Ici 0))
    {ε : ℝ} (hε : 0 < ε) (hf : Fourth ψ ε) (hs : ShortError ψ) : TwoBounds ψ ε := by
  obtain ⟨A, N, ha⟩ := hf
  obtain ⟨B, U, hb⟩ := hs
  obtain ⟨C, hC, hc⟩ := outside_short
  let V := max B C
  let K := 2 * (A + V ^ 2 * 40000)
  refine ⟨max A K, max 4 (max N U), ?_⟩
  intro X hX
  obtain ⟨hx4, hnu⟩ := max_le_iff.mp hX
  obtain ⟨hn, hu⟩ := max_le_iff.mp hnu
  have hx : 0 < X := by omega
  have hx' : 0 < (X : ℝ) := by positivity
  have hv : 0 < V := hC.trans_le (le_max_right ..)
  let P := (X : ℝ) ^ (19 / 8 + ε)
  have hp : 0 ≤ P := by unfold P; positivity
  have h4 := ha X hn
  refine ⟨h4.trans (mul_le_mul_of_nonneg_right (le_max_left ..) hp), ?_⟩
  have hi := finite_mixed hψ hm hx (show 0 ≤ V * (X : ℝ) ^ (65/96 : ℝ) by positivity)
    (fun t => by
      by_cases h : Short X (pick (order X) t) t
      · exact Or.inr ((hb X hu t h).trans
          (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)))
      · exact Or.inl ((hc ψ hψ hm X hx4 t h).trans
          (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))))
  have hb' : (V * (X : ℝ) ^ (65/96 : ℝ)) ^ 2 *
      (40000 * (X : ℝ) ^ (1 + 1/48 : ℝ)) ≤ V ^ 2 * 40000 * P := by
    have hpow : (X : ℝ) ^ (19/8 : ℝ) ≤ P :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hx) (by linarith)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hpow (by positivity))
    rw [mul_pow, ← Real.rpow_mul_natCast hx'.le, show (19/8 : ℝ) =
      65/96 * (↑(2 : ℕ) : ℝ) + (1 + 1/48) by norm_num, Real.rpow_add hx' (65/96 * (↑(2 : ℕ) : ℝ)) (1 + 1/48)]
    ring
  apply hi.trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right A K) hp)
  unfold K
  rw [mul_assoc 2, add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add h4 hb') (by norm_num)

end HXMS19.ArcChoice
end

/- Goldbach19.LocalEnergy -/
section
namespace HXMS19.ArcChoice

open AddCircle MeasureTheory GoldbachDensityCircle GoldbachDensity Finset
open ExtendedModel ArithmeticFunction

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {ψ : ℝ → ℝ} {X Q : ℕ}

private theorem kernel_energy (hψ : Cutoff ψ) (hm : AntitoneOn ψ (Set.Ici 0))
    (hx : 0 < X) (c : AddCircle (1 : ℝ)) :
    (∫ t, ‖positiveFrequencySeries (weights ψ X) (t-c)‖ ^ 2 ∂haarAddCircle) ≤ 4 * (X : ℝ) := by
  let f := fun t => ‖positiveFrequencySeries (weights ψ X) (t-c)‖ ^ 2
  have he : (∫ t, f t ∂haarAddCircle) =
      ∫ t, ‖positiveFrequencySeries (weights ψ X) t‖ ^ 2 ∂haarAddCircle := by
    rw [← integral_add_right_eq_self (μ := haarAddCircle) f c]
    simp only [f, add_sub_cancel_right]
  change (∫ t, f t ∂haarAddCircle) ≤ _
  rw [he, series_energy (weights_flat hψ hx).summable, tsum_eq_sum (s := range (4*X))]
  · apply le_trans (b := ∑ _j ∈ range (4*X), (1 : ℝ) ^ 2)
    · exact sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (weight_norm hψ hm X j) 2
    · simp
  · intro j hj
    have hh : (4 : ℝ) * X ≤ j := by exact_mod_cast (not_lt.mp (mt mem_range.mpr hj))
    simp [weights, hψ.zero _ ((one_le_div (by positivity : 0 < (4 : ℝ) * X)).mpr hh)]

private theorem single_label (hψ : Cutoff ψ) (hm : AntitoneOn ψ (Set.Ici 0))
    (hx : 0 < X) (j : ℕ × ℕ) :
    (∫ t, ‖localModel ψ X (fun _ => j) t‖ ^ 2 ∂haarAddCircle) ≤
      (1 / (j.1.totient : ℝ)) ^ 2 * (4 * (X : ℝ)) := by
  have h := kernel_energy hψ hm hx (arcCenter j : AddCircle (1 : ℝ))
  simp only [localModel, norm_mul, mul_pow, norm_div, Complex.norm_natCast]
  rw [integral_const_mul]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right (norm_moebius_le j.1) (Nat.cast_nonneg _)) _)
    h (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)

theorem selected_energy (hψ : Cutoff ψ) (hm : AntitoneOn ψ (Set.Ici 0))
    (hx : 0 < X) (hQ : 0 < Q) :
    (∫ t, ‖localModel ψ X (pick Q) t‖ ^ 2 ∂haarAddCircle) ≤
      4 * (X : ℝ) * ∑ q ∈ Icc 1 Q, (1 / (q.totient : ℝ)) := by
  let F := fun j : ℕ × ℕ => localModel ψ X (fun _ => j)
  have hc (j) : Continuous (F j) :=
    continuous_const.mul ((series_continuous (weights_flat hψ hx).summable).comp
      (continuous_id.sub continuous_const))
  have hi (j) (_ : j ∈ majorArcIndices Q) :
      Integrable (fun t => ‖F j t‖ ^ 2) haarAddCircle :=
    ((hc j).norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨hsel,hp⟩ := pick_spec hQ
  have hmem := memLp_select _ (pick Q) (fun t => (hp t).1)
    (fun i _ => measurableSet_eq_fun hsel measurable_const) F hc
  have hle (t) : ‖F (pick Q t) t‖ ^ 2 ≤ ∑ i ∈ majorArcIndices Q, ‖F i t‖ ^ 2 :=
    single_le_sum (f := fun i => ‖F i t‖ ^ 2) (fun _ _ => sq_nonneg _) (hp t).1
  calc
    _ ≤ ∫ t, ∑ i ∈ majorArcIndices Q, ‖F i t‖ ^ 2 ∂haarAddCircle :=
      integral_mono hmem.norm.integrable_sq (integrable_finsetSum _ hi) hle
    _ ≤ ∑ i ∈ majorArcIndices Q, (1 / (i.1.totient : ℝ)) ^ 2 * (4 * (X : ℝ)) := by
      rw [integral_finsetSum _ hi]
      exact sum_le_sum fun j _ => single_label hψ hm hx j
    _ = _ := by
      rw [sum_arcIndices, mul_sum]
      apply sum_congr rfl
      intro q hq
      have hφ : 0 < (q.totient : ℝ) :=
        Nat.cast_pos.mpr (Nat.totient_pos.mpr (mem_Icc.mp hq).1)
      have hcard : ((range q).filter (fun a => a.Coprime q)).card = q.totient := by
        simpa only [Nat.coprime_comm] using (Nat.totient_eq_card_coprime q).symm
      simp only [sum_const, nsmul_eq_mul, hcard]
      field_simp

theorem local_energy :
    ∃ C : ℝ, 0 < C ∧ ∀ (ψ : ℝ → ℝ), Cutoff ψ → AntitoneOn ψ (Set.Ici 0) →
      ∀ X : ℕ, 4 ≤ X →
        (∫ t, ‖localModel ψ X (pick (order X)) t‖ ^ 2 ∂haarAddCircle) ≤
          C * (X : ℝ) ^ (1 + 1/48 : ℝ) := by
  obtain ⟨A,hA,hφ⟩ := totient_ratio_bound (by norm_num : (0 : ℝ) < 1/96)
  refine ⟨4 * A * 97, by positivity, ?_⟩
  intro ψ hψ hm X hX
  have hx : 0 < X := by omega
  have hx4 : 4 ≤ (X : ℝ) := by exact_mod_cast hX
  have hx' : 0 < (X : ℝ) := by positivity
  have h2 := order_ge_two hx
  have hq : 0 < order X := by omega
  have hle : (order X : ℝ) ≤ X :=
    (Nat.floor_le (Real.sqrt_nonneg _)).trans (Real.sqrt_le_iff.mpr ⟨hx'.le, by nlinarith⟩)
  have hh : ∑ q ∈ Icc 1 (order X), (q : ℝ)⁻¹ ≤ 97 * (X : ℝ) ^ (1/96 : ℝ) := by
    have h := harmonic_le_one_add_log (order X)
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at h
    have hl := Real.log_le_log (Nat.cast_pos.mpr hq) hle
    linarith only [h, hl, Real.log_le_rpow_div hx'.le (by norm_num : (0 : ℝ) < 1/96),
      Real.one_le_rpow (by linarith : 1 ≤ (X : ℝ)) (by norm_num : (0 : ℝ) ≤ 1/96)]
  apply (selected_energy hψ hm hx hq).trans
  let B := A * (X : ℝ) ^ (1/96 : ℝ)
  have hB : 0 < B := by unfold B; positivity
  have hs : ∑ q ∈ Icc 1 (order X), (1 / (q.totient : ℝ)) ≤ B * (97 * (X : ℝ) ^ (1/96 : ℝ)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hh hB.le)
    rw [mul_sum]
    apply sum_le_sum
    intro q h
    obtain ⟨h1, h2'⟩ := mem_Icc.mp h
    have hp : 0 < (q : ℝ) := by exact_mod_cast h1
    have hqx := (Nat.cast_le.mpr h2').trans hle
    have hr : (q : ℝ) / q.totient ≤ B := (hφ q h1).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hp.le hqx (by norm_num)) hA.le)
    rw [← div_eq_mul_inv, le_div_iff₀ hp, one_div, mul_comm, ← div_eq_mul_inv]
    exact hr
  apply (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 4 * (X : ℝ))).trans_eq
  unfold B
  rw [Real.rpow_add hx', Real.rpow_one, show (1/48 : ℝ) = 1/96 + 1/96 by norm_num,
    Real.rpow_add hx']
  ring

end HXMS19.ArcChoice
end

/- Goldbach19.HighMinor -/
section
namespace HXMS19.ArcChoice

open AddCircle MeasureTheory GoldbachDensityCircle Finset ExtendedModel
open scoped Classical

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {X : ℕ} {ψ : ℝ → ℝ}

private theorem threshold (hX : 4096 < X) :
    (X : ℝ) ^ (-2/3 : ℝ) < 1 / (2 * (order X : ℝ)) := by
  have hx : (4 : ℝ)^6 < X := by norm_num; exact_mod_cast hX
  have hx' : 0 < (X : ℝ) := by positivity
  have hroot : 4 < (X : ℝ) ^ (1/6 : ℝ) := by
    have hh := Real.rpow_lt_rpow (by positivity) hx (by norm_num : (0 : ℝ) < 1/6)
    rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 4)] at hh
    norm_num at hh
    exact hh
  have hq : (order X : ℝ) ≤ 2 * (X : ℝ) ^ (1/2 : ℝ) := by
    apply (Nat.floor_le (Real.sqrt_nonneg _)).trans
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (x := (X : ℝ))]
    norm_num
  have h2 := order_ge_two (X := X) (by omega)
  have hp : 0 < order X := by omega
  rw [show (-2/3 : ℝ) = -(2/3 : ℝ) by norm_num, Real.rpow_neg hx'.le, ← one_div]
  apply one_div_lt_one_div_of_lt (by positivity)
  rw [show (2/3 : ℝ) = 1/6 + 1/2 by norm_num, Real.rpow_add hx']
  linarith only [hq, mul_lt_mul_of_pos_right hroot (by positivity : 0 < (X : ℝ) ^ (1/2 : ℝ))]

theorem short_selected (hX : 4096 < X) {t : AddCircle (1 : ℝ)} {i : ℕ × ℕ}
    (hi : i ∈ majorArcIndices (order X)) (hs : Short X i t) : i = pick (order X) t := by
  by_contra hne
  exact (threshold hX).not_ge (((widths (by omega : 0 < X) t).2 i hi hne).trans hs.2)

def highMinor (ψ : ℝ → ℝ) (X : ℕ) : Set (AddCircle (1 : ℝ)) :=
  {t | (X : ℝ) ^ (65/96 : ℝ) < ‖positiveFrequencySeries (primeWeights ψ X) t‖ ∧
    ∀ i ∈ majorArcIndices (order X), ¬ Short X i t}

theorem highMinor_measurable (hψ : Cutoff ψ) (hx : 0 < X) :
    MeasurableSet (highMinor ψ X) := by
  have hc := series_continuous (primeWeights_summable hψ hx)
  simp only [highMinor, Set.ofPred_and, Set.ofPred_forall]
  refine (measurableSet_lt measurable_const hc.norm.measurable).inter ?_
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => ?_
  have hi : Measurable (cost i) := measurable_const.mul (measurable_arcCoordinate i).abs
  change MeasurableSet {t | Short X i t}ᶜ
  simp only [Short, Set.ofPred_and]
  exact ((MeasurableSet.const _).inter (measurableSet_le hi measurable_const)).compl

def HighFourth (ψ : ℝ → ℝ) (ε : ℝ) : Prop :=
  ∃ A : ℝ, ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
    (∫ t in highMinor ψ X, ‖positiveFrequencySeries (primeWeights ψ X) t‖ ^ 4
      ∂haarAddCircle) ≤ A * (X : ℝ) ^ (19 / 8 + ε)

private theorem local_fourth {D S M : ℂ} {B : ℝ}
    (h : D = S - M) (E : Prop) [Decidable E]
    (hhigh : 2 * B < ‖D‖ → E ∧ ‖D‖ ≤ 2 * ‖S‖) :
    ‖D‖ ^ 4 ≤ 16 * (if E then ‖S‖ ^ 4 else 0) + 8 * B ^ 2 * (‖S‖ ^ 2 + ‖M‖ ^ 2) := by
  rcases lt_or_ge (2 * B) ‖D‖ with ht | ht
  · obtain ⟨he, hs⟩ := hhigh ht
    rw [ite_eq_left he]
    apply (pow_le_pow_left₀ (norm_nonneg _) hs 4).trans
    rw [mul_pow]
    norm_num
    positivity
  · have h2 : ‖D‖ ^ 2 ≤ 2 * (‖S‖ ^ 2 + ‖M‖ ^ 2) := by
      rw [h]
      apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans
      linarith only [sq_nonneg (‖S‖ - ‖M‖)]
    apply le_add_of_nonneg_of_le (by split <;> positivity)
    have h4 := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ht 2) h2
      (sq_nonneg _) (sq_nonneg _)
    linarith only [h4]

private theorem integral_high {D M S : AddCircle (1 : ℝ) → ℂ}
    {E : Set (AddCircle (1 : ℝ))} (hE : MeasurableSet E) (B : ℝ) (he : ∀ t, D t = S t - M t)
    (hi : ∀ t, 2 * B < ‖D t‖ → t ∈ E ∧ ‖D t‖ ≤ 2 * ‖S t‖)
    (hc : Continuous S) (hm : MemLp M 2 haarAddCircle)
    (hd : MemLp (fun t => D t ^ 2) 2 haarAddCircle) :
    (∫ t, ‖D t‖ ^ 4 ∂haarAddCircle) ≤ 16 * (∫ t in E, ‖S t‖ ^ 4 ∂haarAddCircle) +
      8 * B ^ 2 * ((∫ t, ‖S t‖ ^ 2 ∂haarAddCircle) + ∫ t, ‖M t‖ ^ 2 ∂haarAddCircle) := by
  let F := fun t => ‖S t‖ ^ 4
  have hF : Integrable F haarAddCircle :=
    (hc.norm.pow 4).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hS : Integrable (fun t => ‖S t‖ ^ 2) haarAddCircle :=
    (hc.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hM : Integrable (fun t => ‖M t‖ ^ 2) haarAddCircle := hm.norm.integrable_sq
  have hD : Integrable (fun t => ‖D t‖ ^ 4) haarAddCircle := by
    have heq : (fun t => ‖D t‖ ^ 4) = (fun t => ‖D t ^ 2‖ ^ 2) := by
      funext t
      rw [norm_pow, ← pow_mul]
    rw [heq]
    exact hd.norm.integrable_sq
  have h1 := (hF.indicator hE).const_mul 16
  have h2 : Integrable (fun t => 8 * B ^ 2 * (‖S t‖ ^ 2 + ‖M t‖ ^ 2)) haarAddCircle :=
    (hS.add hM).const_mul _
  apply (integral_mono hD (h1.add h2) ?_).trans_eq
  · simp only [Pi.add_apply]
    rw [integral_add h1 h2, integral_const_mul, integral_const_mul,
      integral_indicator hE, integral_add hS hM]
  · intro t
    exact local_fourth (he t) (t ∈ E) (hi t)

private theorem raw_large {D M S : ℂ} {B L : ℝ} (h : D = S - M)
    (hl : L ≤ B) (hm : ‖M‖ ≤ B) (ht : 2 * B < ‖D‖) : L < ‖S‖ ∧ ‖D‖ ≤ 2 * ‖S‖ := by
  have hh := (congrArg norm h).le.trans (norm_sub_le _ _)
  constructor <;> linarith only [hl, hm, ht, hh]

theorem high_reduction (hψ : Cutoff ψ) (hX : 4096 < X)
    {B : ℝ} (hb : (X : ℝ) ^ (65/96 : ℝ) ≤ B) :
    let D := discrepancy ψ X (pick (order X))
    let M := localModel ψ X (pick (order X))
    let S := positiveFrequencySeries (primeWeights ψ X)
    (∀ t, Short X (pick (order X) t) t → ‖D t‖ ≤ B) →
    (∀ t, ¬ Short X (pick (order X) t) t → ‖M t‖ ≤ B) →
    (∫ t, ‖D t‖ ^ 4 ∂haarAddCircle) ≤
      16 * (∫ t in highMinor ψ X, ‖S t‖ ^ 4 ∂haarAddCircle) +
      8 * B ^ 2 * ((∫ t, ‖S t‖ ^ 2 ∂haarAddCircle) + ∫ t, ‖M t‖ ^ 2 ∂haarAddCircle) := by
  intro D M S hs hl
  have hx : 0 < X := by omega
  have hc : Continuous S := series_continuous (primeWeights_summable hψ hx)
  have hq := order_ge_two hx
  obtain ⟨hsel, hp⟩ := pick_spec (show 0 < order X by omega)
  have hf (i : ℕ × ℕ) : Continuous (localModel ψ X (fun _ => i)) :=
    continuous_const.mul ((series_continuous (weights_flat hψ hx).summable).comp
      (continuous_id.sub continuous_const))
  have hM := memLp_select (majorArcIndices (order X)) (pick (order X))
    (fun t => (hp t).1) (fun i _ => measurableSet_eq_fun hsel measurable_const)
    (fun i => localModel ψ X (fun _ => i)) hf
  have hD := (cell_integrability hψ hx (majorArcIndices (order X))
    (pick (order X)) (fun t => (hp t).1)
    (fun i _ => measurableSet_eq_fun hsel measurable_const)).1
  have he (t) : D t = S t - M t := rfl
  refine integral_high (D := D) (M := M) (S := S) (highMinor_measurable hψ hx) B he ?_ hc hM hD
  intro t ht
  have hb' : 0 ≤ B := (by positivity : 0 ≤ (X : ℝ) ^ (65/96 : ℝ)).trans hb
  have hout : ¬ Short X (pick (order X) t) t :=
    fun h => (not_le_of_gt ht) ((hs t h).trans (by linarith only [hb']))
  have hm' := raw_large (he t) hb (hl t hout) ht
  refine ⟨⟨hm'.1, ?_⟩, hm'.2⟩
  intro i hi h
  exact hout ((short_selected hX hi h) ▸ h)

private theorem absorb {V J x P : ℝ} (hx : 0 < x) (hJ : 0 ≤ J)
    (hp : x ^ (19/8 : ℝ) ≤ P) :
    8 * (V * x ^ (65/96 : ℝ)) ^ 2 * (J * x ^ (1 + 1/48 : ℝ)) ≤
      8 * V ^ 2 * J * P := by
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hp (by positivity))
  rw [mul_pow, ← Real.rpow_mul_natCast hx.le, show (19/8 : ℝ) =
    65/96 * (↑(2 : ℕ) : ℝ) + (1 + 1/48) by norm_num,
    Real.rpow_add hx (65/96 * (↑(2 : ℕ) : ℝ)) (1 + 1/48)]
  ring

theorem fourth_of_high (hψ : Cutoff ψ) (hm : AntitoneOn ψ (Set.Ici 0))
    {ε : ℝ} (hε : 0 < ε) (hs : ShortError ψ) (hh : HighFourth ψ ε) : Fourth ψ ε := by
  obtain ⟨A, N, ha⟩ := hh
  obtain ⟨B, U, hb⟩ := hs
  obtain ⟨C, _, hc⟩ := outside_short
  obtain ⟨L, hL, hl⟩ := local_energy
  let V := max 1 (max B C)
  refine ⟨16 * A + 8 * V ^ 2 * (40000 + L), max 4097 (max N U), ?_⟩
  intro X hX
  obtain ⟨hx0, hnu⟩ := max_le_iff.mp hX
  obtain ⟨hn, hu⟩ := max_le_iff.mp hnu
  have hx : 0 < X := by omega
  have hx4 : 4 ≤ X := by omega
  have hx' : 0 < (X : ℝ) := by positivity
  let T := (X : ℝ) ^ (65/96 : ℝ)
  have ht : 0 ≤ T := by unfold T; positivity
  have hT : (X : ℝ) ^ (65/96 : ℝ) ≤ V * T := le_mul_of_one_le_left ht (le_max_left ..)
  have hB : B ≤ V := (le_max_left B C).trans (le_max_right ..)
  have hC : C ≤ V := (le_max_right B C).trans (le_max_right ..)
  have hi := high_reduction hψ (by omega : 4096 < X) hT
    (fun t h => (hb X hu t h).trans (mul_le_mul_of_nonneg_right hB ht))
    (fun t h => (hc ψ hψ hm X hx4 t h).trans (mul_le_mul_of_nonneg_right hC ht))
  apply hi.trans
  rw [add_mul, mul_assoc 16]
  refine add_le_add (mul_le_mul_of_nonneg_left (ha X hn) (by norm_num)) ?_
  have hen := add_le_add (prime_energy hψ hm hx) (hl ψ hψ hm X hx4)
  rw [← add_mul] at hen
  exact (mul_le_mul_of_nonneg_left hen (by positivity : 0 ≤ 8 * (V * T) ^ 2)).trans
    (absorb hx' (by positivity) (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hx)
      (by linarith)))

end HXMS19.ArcChoice
end
