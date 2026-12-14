import Conjectures.Erdos.EpsMrtL2ShortVariance.Zeta

namespace MrtShortVariance

open Filter Finset OAI.JointDickman OAI.TwoPointCorrelations
open scoped Classical Topology

private theorem cofactor_budget :
    ∀ᶠ L : ℝ in atTop,
      ((163 / 4000 : ℝ) * Real.log L + 1) *
        Real.exp (-(163 / 4000 : ℝ) * Real.log L) + 3 * Real.log L / L
        ≤ 5 * L ^ (-(81 / 2000 : ℝ)) := by
  have h₁ := (log_power_div_power_tendsto_zero 1 (by norm_num : 0 < (1 / 4000 : ℝ))).eventually
    (eventually_le_nhds (by norm_num : (0 : ℝ) < 1))
  have h₂ := (log_power_div_power_tendsto_zero 1 (by norm_num : 0 < (1919 / 2000 : ℝ))).eventually
    (eventually_le_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [h₁, h₂, eventually_ge_atTop (Real.exp 1)] with L h₁ h₂ hL
  have hLp : 0 < L := (Real.exp_pos _).trans_le hL
  have hlog : 1 ≤ Real.log L := (Real.le_log_iff_exp_le hLp).mpr hL
  simp only [Real.rpow_one] at h₁ h₂
  have h₁' := (div_le_iff₀ (Real.rpow_pos_of_pos hLp (1 / 4000 : ℝ))).mp h₁
  have h₂' := (div_le_iff₀ (Real.rpow_pos_of_pos hLp (1919 / 2000 : ℝ))).mp h₂
  have he : Real.exp (-(163 / 4000 : ℝ) * Real.log L) = L ^ (-(163 / 4000 : ℝ)) := by
    rw [Real.rpow_def_of_pos hLp, mul_comm]
  have hmul₁ : L ^ (1 / 4000 : ℝ) * L ^ (-(163 / 4000 : ℝ)) =
      L ^ (-(81 / 2000 : ℝ)) := by rw [← Real.rpow_add hLp]; norm_num
  have hmul₂ : L ^ (1919 / 2000 : ℝ) / L = L ^ (-(81 / 2000 : ℝ)) := by
    rw [← Real.rpow_sub_one hLp.ne']
    norm_num
  rw [he]
  calc
    _ ≤ (2 * L ^ (1 / 4000 : ℝ)) * L ^ (-(163 / 4000 : ℝ)) +
        3 * L ^ (1919 / 2000 : ℝ) / L := by
      gcongr
      · linarith
      · simpa only [one_mul] using h₂'
    _ = _ := by
      rw [mul_assoc, hmul₁, mul_div_assoc, hmul₂]
      ring

private theorem cofactor_scale :
    ∀ᶠ X : ℝ in atTop, ∀ (N : ℕ), X / 2 ≤ (N : ℝ) → (N : ℝ) ≤ 2 * X →
      ∀ a : ℝ, 1 ≤ a → a ≤ X ^ (1 / 10 : ℝ) →
      let n := ⌊(2 * (N : ℝ)) / a⌋₊
      X ^ (4 / 5 : ℝ) ≤ (⌊(N : ℝ) / a⌋₊ : ℝ) ∧
        2 ≤ n ∧ n ≤ ⌊4 * X⌋₊ ∧ ⌊4 * X⌋₊ ≤ n ^ 3 ∧
        Real.log (n : ℝ) ≤ Real.log (4 * X) ∧
        Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) ≤ 3 * Real.log (Real.log X) / Real.log X := by
  filter_upwards [eventually_ge_atTop (4 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 4,
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).eventually_ge_atTop 4]
    with X hX hL hroot
  intro N hlo hhi a ha hau
  dsimp only
  let m := ⌊(N : ℝ) / a⌋₊
  let n := ⌊(2 * (N : ℝ)) / a⌋₊
  have hX0 : 0 < X := by linarith
  have hL0 : 0 < Real.log X := by linarith
  have ha0 : 0 < a := by linarith
  have hp : 0 < X ^ (4 / 5 : ℝ) := Real.rpow_pos_of_pos hX0 _
  have hp₁ : 1 ≤ X ^ (4 / 5 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hma : 2 * X ^ (4 / 5 : ℝ) ≤ (N : ℝ) / a := by
    apply (le_div_iff₀ ha0).mpr
    have he : 2 * X ^ (4 / 5 : ℝ) * X ^ (1 / 10 : ℝ) * X ^ (1 / 10 : ℝ) = 2 * X := by
      rw [mul_assoc, mul_assoc, ← Real.rpow_add hX0, ← Real.rpow_add hX0]
      norm_num
    have hh := mul_le_mul_of_nonneg_left hroot
      (show 0 ≤ 2 * X ^ (4 / 5 : ℝ) * X ^ (1 / 10 : ℝ) by positivity)
    rw [he] at hh
    calc
      _ ≤ 2 * X ^ (4 / 5 : ℝ) * X ^ (1 / 10 : ℝ) := by gcongr
      _ ≤ (N : ℝ) := by linarith
  have hm : X ^ (4 / 5 : ℝ) ≤ (m : ℝ) := by
    have hh := Nat.lt_floor_add_one ((N : ℝ) / a)
    change (N : ℝ) / a < (m : ℝ) + 1 at hh
    linarith
  have hmn : m ≤ n := Nat.floor_mono (div_le_div_of_nonneg_right
    (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]) ha0.le)
  have hn : X ^ (4 / 5 : ℝ) ≤ (n : ℝ) := hm.trans (by exact_mod_cast hmn)
  have hnp : (0 : ℝ) < n := hp.trans_le hn
  have hn₂ : 2 ≤ n := by
    have hh : (2 : ℝ) ≤ X ^ (4 / 5 : ℝ) := by
      have he : (2 : ℝ) = (4 : ℝ) ^ (1 / 2 : ℝ) := by norm_num [← Real.sqrt_eq_rpow]
      rw [he]
      exact (Real.rpow_le_rpow (by norm_num) hX (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
    exact_mod_cast hh.trans hn
  have hnmax : n ≤ ⌊4 * X⌋₊ := by
    apply Nat.floor_mono
    apply (div_le_iff₀ ha0).mpr
    have hh := mul_le_mul_of_nonneg_left ha (show 0 ≤ 4 * X by positivity)
    linarith
  have hncube : ⌊4 * X⌋₊ ≤ n ^ 3 := by
    have he : X ^ (12 / 5 : ℝ) ≤ (n : ℝ) ^ 3 := by
      rw [show (12 / 5 : ℝ) = (4 / 5 : ℝ) * (3 : ℕ) by norm_num,
        Real.rpow_mul_natCast hX0.le]
      exact pow_le_pow_left₀ hp.le hn 3
    have h₁ : X ^ 2 ≤ X ^ (12 / 5 : ℝ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hh : (⌊4 * X⌋₊ : ℝ) ≤ (n : ℝ) ^ 3 :=
      (Nat.floor_le (by positivity)).trans ((by nlinarith : 4 * X ≤ X ^ 2).trans (h₁.trans he))
    exact_mod_cast hh
  have hU : Real.log (n : ℝ) ≤ Real.log (4 * X) :=
    Real.log_le_log hnp
      ((show (n : ℝ) ≤ (⌊4 * X⌋₊ : ℕ) by exact_mod_cast hnmax).trans
        (Nat.floor_le (by positivity)))
  have hlog := Real.log_le_log hp hn
  rw [Real.log_rpow hX0] at hlog
  have hln : 0 < Real.log (n : ℝ) := by linarith
  have hLtop : Real.log (4 * X) ≤ 2 * Real.log X := by
    rw [Real.log_mul (by norm_num) hX0.ne']
    have hlog4 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
    linarith
  have hll := Real.log_le_log hln (hU.trans hLtop)
  rw [Real.log_mul (by norm_num) hL0.ne'] at hll
  have hlog2 : Real.log 2 ≤ Real.log (Real.log X) := Real.log_le_log (by norm_num) (by linarith)
  have hLnn : 0 ≤ Real.log (Real.log X) := Real.log_nonneg (by linarith)
  refine ⟨hm, hn₂, hnmax, hncube, hU, ?_⟩
  calc
    _ ≤ (2 * Real.log (Real.log X)) / Real.log (n : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hln.le
    _ ≤ (2 * Real.log (Real.log X)) / ((4 / 5 : ℝ) * Real.log X) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hlog
    _ ≤ _ := by
      rw [show (2 * Real.log (Real.log X)) / ((4 / 5 : ℝ) * Real.log X) =
        (5 / 2 : ℝ) * Real.log (Real.log X) / Real.log X by ring]
      gcongr
      norm_num

theorem cofactor_away_from_center :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      ∀ f : ℕ → ℂ, f 1 = 1 → Multiplicative f → OneBounded f →
      ∀ t₀ : ℝ, |t₀| ≤ X →
        (∀ u : ℝ, |u| ≤ X → distanceSquared f ⌊4 * X⌋₊ t₀ ≤ distanceSquared f ⌊4 * X⌋₊ u) →
      ∀ (N : ℕ) (a : ℝ), X / 2 ≤ (N : ℝ) → (N : ℝ) ≤ 2 * X →
        1 ≤ a → a ≤ X ^ (1 / 10 : ℝ) →
      ∀ Q P : Finset ℕ, (∀ p ∈ Q, p.Prime) → (∀ p ∈ P, p.Prime) →
      ∀ t : ℝ, |t| ≤ X / 2 →
        (Real.log (Real.log (4 * X)) / 8 ≤ distanceSquared f ⌊4 * X⌋₊ t₀ ∨
          (Real.log (4 * X)) ^ 8 + 1 ≤ |t - t₀|) →
        ‖mrtCofactorPolynomial P (mrtMissingCoefficient f Q) N a t‖ ≤
          C * (Real.log X) ^ (-(81 / 2000 : ℝ)) := by
  obtain ⟨C, K, X₀, hC, hK, hwindow⟩ := halasz_local_count_window
  obtain ⟨J, hJ, hcut⟩ := halasz_distance_cutoff_loss
  have hscale₄ : Tendsto (fun X : ℝ => 4 * X) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  have hst := hscale₄.eventually logarithmic_repulsion
  have hconst := (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop (2000 * (K + J))
  have hcof := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 4 / 5)).eventually_ge_atTop X₀
  have hspread := (log_power_div_power_tendsto_zero 8 (by norm_num : (0 : ℝ) < 1)).comp hscale₄
  have hspr := hspread.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 8))
  refine ⟨5 * C, by positivity, ?_⟩
  filter_upwards [hst, hconst, hcof, hspr, cofactor_scale,
    Real.tendsto_log_atTop.eventually cofactor_budget, eventually_ge_atTop (4 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 2]
    with X hst hconst hcof hspr hscale hbudget hX hLX
  intro f hf₁ hfm hf t₀ ht₀ hmin N a hlo hhi ha haX Q P hQ hP t ht hsep
  let L := Real.log X
  let M := (163 / 4000 : ℝ) * Real.log L
  let n := ⌊(2 * (N : ℝ)) / a⌋₊
  obtain ⟨hm, hn₂, hnmax, hncube, hnlog, hnerr⟩ := hscale N hlo hhi a ha haX
  change 2 ≤ n at hn₂
  change n ≤ ⌊4 * X⌋₊ at hnmax
  change ⌊4 * X⌋₊ ≤ n ^ 3 at hncube
  change Real.log (n : ℝ) ≤ Real.log (4 * X) at hnlog
  have hL0 : 0 < L := by dsimp [L]; linarith
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg (by dsimp [L]; linarith)
  have hM : 0 ≤ M := by unfold M; positivity
  have hX0 : 0 < X := by linarith
  have hspread' : Real.log (4 * X) ^ 8 ≤ X / 2 := by
    change Real.log (4 * X) ^ (8 : ℝ) / (4 * X) ^ (1 : ℝ) ≤ 1 / 8 at hspr
    rw [Real.rpow_one, Real.rpow_ofNat] at hspr
    linarith [(div_le_iff₀ (by positivity : 0 < 4 * X)).mp hspr]
  have hd (u : ℝ) (hu : |u - t| ≤ Real.log (n : ℝ) ^ 8) :
      2 * M + K ≤ distanceSquared f n u := by
    have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hwin := hu.trans (pow_le_pow_left₀ hlogn hnlog 8)
    have huX : |u| ≤ X := by
      have hh := abs_add_le (u - t) t
      rw [sub_add_cancel] at hh
      linarith
    have hcut' := hcut f hf n ⌊4 * X⌋₊ hn₂ hnmax hncube u
    have hll : Real.log L ≤ Real.log (Real.log (4 * X)) := by
      exact Real.log_le_log hL0 (Real.log_le_log hX0 (by linarith))
    have hdist : (41 / 500 : ℝ) * Real.log (Real.log (4 * X)) ≤ distanceSquared f ⌊4 * X⌋₊ u := by
      rcases hsep with hm | hsep
      · have hh := hmin u huX
        linarith only [hh, hm, hll, hlogL]
      · have hund : 1 ≤ |u - t₀| := by
          have hh := abs_add_le (t - u) (u - t₀)
          rw [show t - u + (u - t₀) = t - t₀ by ring, abs_sub_comm t u] at hh
          linarith
        have huup : |u - t₀| ≤ (4 * X) ^ (2 : ℝ) := by
          rw [Real.rpow_two]
          exact (abs_sub _ _).trans ((add_le_add huX ht₀).trans (by nlinarith))
        exact hst f hf t₀ u (hmin u huX) hund huup
    change 2000 * (K + J) ≤ Real.log L at hconst
    change distanceSquared f ⌊4 * X⌋₊ u ≤ distanceSquared f n u + J at hcut'
    unfold M
    nlinarith only [hdist, hll, hcut', hconst]
  have hh := hwindow N a ha (hcof.trans hm) f hf₁ hfm hf Q P hQ hP t M hM hd
  apply hh.trans
  have he : Real.exp (-M) = Real.exp (-(163 / 4000 : ℝ) * Real.log L) :=
    congrArg Real.exp (by unfold M; ring)
  rw [he]
  have hR := hbudget
  change ((163 / 4000 : ℝ) * Real.log L + 1) *
    Real.exp (-(163 / 4000 : ℝ) * Real.log L) + 3 * Real.log L / L ≤ _ at hR
  change Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) ≤ 3 * Real.log L / L at hnerr
  have hc := add_le_add (show (M + 1) * Real.exp (-(163 / 4000 : ℝ) * Real.log L) ≤
    ((163 / 4000 : ℝ) * Real.log L + 1) * Real.exp (-(163 / 4000 : ℝ) * Real.log L) by rfl) hnerr
  exact (mul_le_mul_of_nonneg_left (hc.trans hR) hC.le).trans_eq (by ring)

end MrtShortVariance
