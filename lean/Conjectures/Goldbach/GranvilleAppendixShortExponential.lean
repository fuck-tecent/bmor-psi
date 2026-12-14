import Mathlib

open Filter
open scoped Topology

private theorem appShort_rate : ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧
    ∀ D : ℝ, Real.exp (L ^ (199 / 200 : ℝ)) / 2 ≤ D → D ≤ Real.exp (2 * L) →
      10 ≤ D ∧ 1 ≤ Real.log D ∧ (Real.log D) ^ 5 ≤ (2 * L) ^ 5 ∧
        Real.log (Real.log D) / Real.log D ≤ L ^ (-(4 / 5 : ℝ)) := by
  have hlog := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 39 / 200 by norm_num)).bound
    (show (0 : ℝ) < 1 / 4 by norm_num)
  filter_upwards [eventually_ge_atTop (1 : ℝ), hlog,
    (tendsto_rpow_atTop (show (0 : ℝ) < 39 / 200 by norm_num)).eventually_ge_atTop 4,
    (tendsto_rpow_atTop (show (0 : ℝ) < 199 / 200 by norm_num)).eventually_ge_atTop 20]
    with L hL hlogL hgap hpow
  refine ⟨hL, ?_⟩
  intro D hlo hhi
  have hD : 10 ≤ D := by
    linarith only [hlo, hpow, Real.add_one_le_exp (L ^ (199 / 200 : ℝ))]
  have hD' : 0 < D := by linarith
  have h₂ : Real.log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hl : L ^ (199 / 200 : ℝ) / 2 ≤ Real.log D := by
    have h := Real.log_le_log (by positivity) hlo
    rw [Real.log_div (by positivity) (by positivity), Real.log_exp] at h
    linarith only [h, h₂, hpow]
  have hu : Real.log D ≤ 2 * L := by simpa using Real.log_le_log hD' hhi
  have hd : 1 ≤ Real.log D := by linarith only [hl, hpow]
  have hd' : 0 < Real.log D := zero_lt_one.trans_le hd
  refine ⟨hD, hd, pow_le_pow_left₀ hd'.le hu 5, (div_le_iff₀ hd').mpr ?_⟩
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity : 0 ≤ L ^ (39 / 200 : ℝ)),
    abs_of_nonneg (Real.log_nonneg hL)] at hlogL
  calc
    Real.log (Real.log D) ≤ Real.log (2 * L) := Real.log_le_log hd' hu
    _ ≤ L ^ (39 / 200 : ℝ) / 2 := by
      rw [Real.log_mul (by norm_num) (by positivity)]
      linarith only [hlogL, hgap, h₂]
    _ = L ^ (-(4 / 5 : ℝ)) * (L ^ (199 / 200 : ℝ) / 2) := by
      rw [← mul_div_assoc, ← Real.rpow_add (by positivity)]
      norm_num
    _ ≤ L ^ (-(4 / 5 : ℝ)) * Real.log D := mul_le_mul_of_nonneg_left hl (by positivity)

private theorem appShort_height (L : ℝ) (hL : 1 ≤ L) :
    ∃ R : ℝ, ∀ X : ℝ, R ≤ X →
      1 / (Real.log X) ^ (1 / 700 : ℝ) ≤ L ^ (-(4 / 5 : ℝ)) := by
  have hX : Tendsto (fun X : ℝ => 1 / (Real.log X) ^ (1 / 700 : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 700 by norm_num)).comp Real.tendsto_log_atTop)
  have he : 0 < L ^ (-(4 / 5 : ℝ)) := by positivity
  obtain ⟨R, hR⟩ := eventually_atTop.mp (hX.eventually (gt_mem_nhds he))
  exact ⟨R, fun X h => le_of_lt (hR X h)⟩

private theorem appShort_bound {B D X Y M L : ℝ} (hB : 0 < B) (hD : 10 ≤ D)
    (hX : D ≤ X) (hY : X ≤ 2 * Y) (hL : 1 ≤ L)
    (hm : 16 * Real.log L ≤ M)
    (h₁ : Real.log (Real.log D) / Real.log D ≤ L ^ (-(4 / 5 : ℝ)))
    (h₂ : 1 / (Real.log X) ^ (1 / 700 : ℝ) ≤ L ^ (-(4 / 5 : ℝ))) :
    B * D * X * (Real.exp (-M / 20) + Real.log (Real.log D) / Real.log D +
        1 / (Real.log X) ^ (1 / 700 : ℝ)) ≤
      6 * B * Y * D / L ^ (4 / 5 : ℝ) := by
  have hD' : 0 < D := by linarith only [hD]
  have hX' := hD'.trans_le hX
  have hL' := zero_lt_one.trans_le hL
  have h₃ : Real.exp (-M / 20) ≤ L ^ (-(4 / 5 : ℝ)) := by
    rw [Real.rpow_def_of_pos hL', Real.exp_le_exp]
    linarith only [hm]
  calc
    _ ≤ B * D * X * (3 * L ^ (-(4 / 5 : ℝ))) :=
      mul_le_mul_of_nonneg_left (by linarith only [h₁, h₂, h₃]) (by positivity)
    _ ≤ B * D * (2 * Y) * (3 * L ^ (-(4 / 5 : ℝ))) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hY (by positivity)) (by positivity)
    _ = _ := by
      rw [Real.rpow_neg hL'.le]
      ring

private theorem appShort_good (Y : ℕ) (b : Bool) (t : ℝ) :
    let w := fun n : ℕ =>
      if b then (if n ∈ Nat.smoothNumbers Y then (1 : ℂ) else 0) else 1
    let f := fun n : ℕ => w n * Complex.exp (((t * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I)
    f 1 = 1 ∧ (∀ n : ℕ, 0 < n → ‖f n‖ ≤ 1) ∧
      (∀ m n : ℕ, 0 < m → 0 < n → f (m * n) = f m * f n) := by
  intro w f
  refine ⟨?_, ?_, ?_⟩
  · simp [f, w, Nat.mem_smoothNumbers]
  · intro n _
    unfold f
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    unfold w
    split_ifs <;> simp
  · intro m n hm hn
    have h : m * n ∈ Nat.smoothNumbers Y ↔
        m ∈ Nat.smoothNumbers Y ∧ n ∈ Nat.smoothNumbers Y :=
      ⟨fun h => ⟨Nat.mem_smoothNumbers_of_dvd h (dvd_mul_right _ _),
        Nat.mem_smoothNumbers_of_dvd h (dvd_mul_left _ _)⟩,
        fun h => Nat.mul_mem_smoothNumbers h.1 h.2⟩
    have hw : w (m * n) = w m * w n := by
      by_cases hm' : m ∈ Nat.smoothNumbers Y <;> by_cases hn' : n ∈ Nat.smoothNumbers Y <;>
        cases b <;> simp [w, h, hm', hn']
    unfold f
    rw [hw, Nat.cast_mul, Real.log_mul (by positivity) (by positivity), mul_add,
      Complex.ofReal_add, add_mul, Complex.exp_add]
    ring

theorem Conjectures.Goldbach.GranvilleAppendixShortExponential : (by
  classical
  exact
    let e := fun (θ : ℝ) (n : ℕ) =>
      Complex.exp (((2 * Real.pi * θ * (n : ℤ) : ℝ) : ℂ) * Complex.I)
    let S := fun (g : ℕ → ℂ) (K D : ℕ) (θ : ℝ) =>
      Finset.sum (Finset.Icc 1 K) (fun v =>
        ‖Finset.sum (Finset.Icc 1 D) (fun m => g (v + m) * e θ m)‖)
    let M := fun (g : ℕ → ℂ) (K D : ℕ) =>
      let Z := K + 1
      let Q := min ((Real.log (Z : ℝ)) ^ (1 / 125 : ℝ)) ((Real.log (D : ℝ)) ^ 5)
      sInf {r : ℝ | ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ Q ∧
        ∃ χ : DirichletCharacter ℂ q, ∃ u : ℝ, |u| ≤ (Z : ℝ) ∧
          r = Finset.sum (Nat.primesLE Z) (fun p : ℕ =>
            (1 - (g p * star (χ (p : ZMod q) *
              Complex.exp (((u * Real.log (p : ℝ) : ℝ) : ℂ) * Complex.I))).re) / (p : ℝ))}
    let Good := fun g : ℕ → ℂ =>
      g 1 = 1 ∧ (∀ n : ℕ, 0 < n → ‖g n‖ ≤ 1) ∧
        (∀ m n : ℕ, 0 < m → 0 < n → g (m * n) = g m * g n)
    let allowed := fun (L D : ℕ) (U Y : ℝ) =>
      Real.exp ((L : ℝ) ^ (199 / 200 : ℝ)) / 2 ≤ (D : ℝ) ∧
        (D : ℝ) ≤ Real.exp (2 * (L : ℝ)) ∧
        U / Real.exp 1 ≤ Y ∧ Y ≤ U * Real.exp (2 * (L : ℝ))
    let twist := fun (α : ℝ) (h : ℕ) (k : ℤ) (smooth : Bool) (s N : ℝ) (n : ℕ) =>
      (if smooth then
        if n ∈ Nat.smoothNumbers (⌊N ^ (2 * α)⌋₊ + 1) then (1 : ℂ) else 0
      else 1) * Complex.exp
        (((s * (2 * Real.pi * (k : ℝ) * N ^ (2 : ℕ) / (h : ℝ)) * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I)
    (∃ B : ℝ, 0 < B ∧ ∀ (K D : ℕ), 10 ≤ D → D ≤ K + 1 →
      ∀ g : ℕ → ℂ, Good g → ∀ θ : ℝ,
        S g K D θ ≤ B * (D : ℝ) * ((K + 1 : ℕ) : ℝ) *
          (Real.exp (-(M g K D) / 20) + Real.log (Real.log (D : ℝ)) / Real.log (D : ℝ) +
            1 / (Real.log ((K + 1 : ℕ) : ℝ)) ^ (1 / 700 : ℝ))) →
    ∃ (B₀ : ℝ) (L₀ : ℕ), 0 < B₀ ∧ 2 ≤ L₀ ∧
      ∀ (α C : ℝ) (h : ℕ) (k : ℤ) (smoothMinus smoothPlus : Bool), 0 < α → 0 < C → 0 < h → k ≠ 0 →
        let gMinus := twist α h k smoothMinus (-1)
        let gPlus := twist α h k smoothPlus 1
        (∀ L : ℕ, 2 ≤ L → Filter.Eventually (fun N : ℝ =>
          ∀ (D : ℕ) (Y : ℝ), allowed L D (C * N) Y →
            16 * Real.log (L : ℝ) ≤ M (gMinus N) ⌊Y⌋₊ D) Filter.atTop) →
        (∀ N : ℝ, 1 ≤ N → Good (gMinus N) ∧ Good (gPlus N)) ∧
        (∀ p : ℕ, p.Prime → Filter.Eventually (fun N : ℝ =>
          gMinus N p * gPlus N p = 1) Filter.atTop) ∧
        (∀ L : ℕ, L₀ ≤ L → Filter.Eventually (fun N : ℝ =>
          ∀ (D : ℕ) (Y θ : ℝ), allowed L D (C * N) Y →
            S (gMinus N) ⌊Y⌋₊ D θ ≤ B₀ * Y * (D : ℝ) / (L : ℝ) ^ (4 / 5 : ℝ)) Filter.atTop)) := by
  classical
  intro e S M Good allowed twist hInput
  obtain ⟨B, hB, hMRT⟩ := hInput
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.mp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually appShort_rate)
  refine ⟨6 * B, max 2 L₁, by positivity, le_max_left _ _, ?_⟩
  intro α C h k bm bp hα hC _ _ gMinus gPlus hdist
  have hgood (N : ℝ) (_ : 1 ≤ N) : Good (gMinus N) ∧ Good (gPlus N) := by
    let Y := ⌊N ^ (2 * α)⌋₊ + 1
    let t := 2 * Real.pi * (k : ℝ) * N ^ (2 : ℕ) / (h : ℝ)
    exact ⟨appShort_good Y bm (-1 * t), appShort_good Y bp (1 * t)⟩
  refine ⟨hgood, ?_, ?_⟩
  · intro p hp
    have hg := tendsto_rpow_atTop (show 0 < 2 * α by positivity)
    filter_upwards [hg.eventually_ge_atTop (p : ℝ)] with N hN
    have hs : p ∈ Nat.smoothNumbers (⌊N ^ (2 * α)⌋₊ + 1) :=
      Nat.mem_smoothNumbers_of_lt hp.pos (Nat.lt_succ_iff.mpr (Nat.le_floor hN))
    simp only [gMinus, gPlus, twist, if_pos hs, ite_self, one_mul, neg_mul,
      Complex.ofReal_neg, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  · intro L hL
    obtain ⟨hL₂, hL₁'⟩ := max_le_iff.mp hL
    obtain ⟨hLr, hrate⟩ := hL₁ L hL₁'
    obtain ⟨R, hR⟩ := appShort_height L hLr
    have hsize : Tendsto (fun N : ℝ => C * N / Real.exp 1) atTop atTop :=
      (tendsto_id.const_mul_atTop hC).atTop_div_const (Real.exp_pos _)
    filter_upwards [hdist L hL₂, hsize.eventually_ge_atTop R,
      hsize.eventually_ge_atTop (Real.exp (2 * (L : ℝ))), eventually_ge_atTop (1 : ℝ)]
      with N hdistN hRN hEN hN
    intro D Y θ hall
    have hm := hdistN D Y hall
    obtain ⟨hlo, hhi, hYlo, _⟩ := hall
    obtain ⟨hD, _, _, hlog⟩ := hrate D hlo hhi
    have hDY := hhi.trans (hEN.trans hYlo)
    have hY : 1 ≤ Y := by linarith only [hD, hDY]
    let Z := ⌊Y⌋₊ + 1
    have hYZ : Y ≤ (Z : ℝ) := by
      simpa only [Z, Nat.cast_add, Nat.cast_one] using (Nat.lt_floor_add_one Y).le
    have hZY : (Z : ℝ) ≤ 2 * Y := by
      simp only [Z, Nat.cast_add, Nat.cast_one]
      linarith only [hY, Nat.floor_le (zero_le_one.trans hY)]
    have hDZ := hDY.trans hYZ
    have hsmall := hR Z (hRN.trans (hYlo.trans hYZ))
    have hmain := hMRT ⌊Y⌋₊ D (by exact_mod_cast hD) (Nat.cast_le.mp hDZ)
      (gMinus N) (hgood N hN).1 θ
    exact hmain.trans (appShort_bound hB hD hDZ hZY hLr hm hlog hsmall)
