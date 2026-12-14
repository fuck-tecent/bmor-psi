import Conjectures.EmberEdisonNumberTheory.FrontierDs6BranchClosing.Goldbach.DoubleSieve3GapAuxModel

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve3GapAuxProfile (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach

open Finset Filter
open scoped Classical Topology

noncomputable section

namespace DoubleSieve3Gap

theorem sum_Ioc_sub_const (w : ℕ → ℝ) (c : ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Ioc a b, (w k - c) = ∑ k ∈ Ioc a b, w k - ((b : ℝ) - a) * c := by
  rw [sum_sub_distrib, sum_const, Nat.card_Ioc, nsmul_eq_mul, Nat.cast_sub hab]

theorem uniform_partial (w : ℕ → ℝ) (hw : ∀ k, 0 ≤ w k) (a : ℕ → ℕ) (N : ℕ) (MT η₁ ℓ : ℝ)
    (hMT : 0 ≤ MT) (hη₁ : 0 ≤ η₁) (hℓ : 0 ≤ ℓ)
    (hmono : ∀ i < N, a i ≤ a (i + 1))
    (hlen : ∀ i < N, |((a (i + 1) : ℝ) - a i) - ℓ| ≤ 1)
    (hblock : ∀ i < N, |∑ k ∈ Ioc (a i) (a (i + 1)), w k - MT * ℓ| ≤ η₁ * ℓ) :
    ∀ y, a 0 ≤ y → y ≤ a N → |∑ k ∈ Ioc (a 0) y, (w k - MT)| ≤
      N * (η₁ * ℓ + MT) + (MT + η₁) * ℓ + MT * (ℓ + 1) := by
  let G (y : ℕ) : ℝ := ∑ k ∈ Ioc (a 0) y, (w k - MT)
  have hbase : ∀ m ≤ N, a 0 ≤ a m := by
    intro m
    induction m with
    | zero => intro _; exact le_rfl
    | succ m ih => intro hm; exact (ih (by omega)).trans (hmono m (by omega))

  have hends : ∀ m ≤ N, |G (a m)| ≤ m * (η₁ * ℓ + MT) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp [G, Finset.Ioc_eq_empty_of_le (le_refl (a 0))]
    | succ m ih =>
      intro hm
      have hm' : m < N := by omega
      have hsplit : G (a (m + 1)) = G (a m) + ∑ k ∈ Ioc (a m) (a (m + 1)), (w k - MT) := by
        simp only [G]
        rw [← sum_Ioc_consecutive _ (hbase m hm'.le) (hmono m hm')]
      have hblk : |∑ k ∈ Ioc (a m) (a (m + 1)), (w k - MT)| ≤ η₁ * ℓ + MT := by
        rw [sum_Ioc_sub_const w MT (hmono m hm')]
        have h1 := hblock m hm'
        have h2 := hlen m hm'
        have h3 : |(((a (m + 1) : ℝ) - a m) - ℓ) * MT| ≤ MT := by
          rw [abs_mul, abs_of_nonneg hMT]
          exact (mul_le_mul_of_nonneg_right h2 hMT).trans_eq (one_mul _)
        calc
          _ = |(∑ k ∈ Ioc (a m) (a (m + 1)), w k - MT * ℓ) -
                (((a (m + 1) : ℝ) - a m) - ℓ) * MT| := by ring_nf
          _ ≤ _ := (abs_sub _ _).trans (add_le_add h1 h3)
      rw [hsplit]
      push_cast
      calc
        _ ≤ |G (a m)| + |∑ k ∈ Ioc (a m) (a (m + 1)), (w k - MT)| := abs_add_le _ _
        _ ≤ m * (η₁ * ℓ + MT) + (η₁ * ℓ + MT) := add_le_add (ih (by omega)) hblk
        _ = _ := by ring
  have hB0 : 0 ≤ (N : ℝ) * (η₁ * ℓ + MT) := by positivity
  intro y hy0 hyN

  have key : ∀ m ≤ N, ∀ y, a 0 ≤ y → y ≤ a m → |G y| ≤
      N * (η₁ * ℓ + MT) + (MT + η₁) * ℓ + MT * (ℓ + 1) := by
    intro m
    induction m with
    | zero =>
      intro _ y h1 h2
      have : y = a 0 := le_antisymm h2 h1
      subst this
      simp only [G, Ioc_self, sum_empty, abs_zero]
      positivity
    | succ m ih =>
      intro hm y h1 h2
      by_cases hy : y ≤ a m
      · exact ih (by omega) y h1 hy
      · have hm' : m < N := by omega
        have hy' : a m ≤ y := by omega
        have hsplit : G y = G (a m) + ∑ k ∈ Ioc (a m) y, (w k - MT) := by
          simp only [G]
          rw [← sum_Ioc_consecutive _ (hbase m hm'.le) hy']
        have hS0 : 0 ≤ ∑ k ∈ Ioc (a m) y, w k := sum_nonneg fun k _ => hw k
        have hS1 : ∑ k ∈ Ioc (a m) y, w k ≤ ∑ k ∈ Ioc (a m) (a (m + 1)), w k :=
          sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc le_rfl h2) (fun k _ _ => hw k)
        have hblk := abs_le.mp (hblock m hm')
        have hlen' := abs_le.mp (hlen m hm')
        have hyc : ((y : ℝ) - a m) ≤ ((a (m + 1) : ℝ) - a m) := by
          have : (y : ℝ) ≤ a (m + 1) := by exact_mod_cast h2
          linarith
        have hyc0 : 0 ≤ ((y : ℝ) - a m) := by
          have : (a m : ℝ) ≤ y := by exact_mod_cast hy'
          linarith
        have hloc : |∑ k ∈ Ioc (a m) y, (w k - MT)| ≤ (MT + η₁) * ℓ + MT * (ℓ + 1) := by
          rw [sum_Ioc_sub_const w MT hy', abs_le]
          constructor
          · have hyc2 : (y : ℝ) - a m ≤ ℓ + 1 := by linarith [hlen'.2]
            nlinarith [mul_le_mul_of_nonneg_left hyc2 hMT]
          · nlinarith [mul_nonneg hyc0 hMT]
        have hGm := hends m hm'.le
        have hGm' : |G (a m)| ≤ N * (η₁ * ℓ + MT) :=
          hGm.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hm'.le) (by positivity))
        rw [hsplit]
        calc
          _ ≤ |G (a m)| + |∑ k ∈ Ioc (a m) y, (w k - MT)| := abs_add_le _ _
          _ ≤ _ := by linarith
  exact key N le_rfl y hy0 hyN

theorem floor_half (X : ℕ) : ⌊(1 / 2 : ℝ) * (X : ℝ)⌋₊ = X / 2 := by
  rw [show (1 / 2 : ℝ) * (X : ℝ) = (X : ℝ) / ((2 : ℕ) : ℝ) by push_cast; ring,
    Nat.floor_div_eq_div]

theorem floor_diff (u v : ℝ) (hv : 0 ≤ v) (huv : v ≤ u) :
    |(((⌊u⌋₊ : ℕ) : ℝ) - ((⌊v⌋₊ : ℕ) : ℝ)) - (u - v)| ≤ 1 := by
  have h1 := Nat.floor_le (hv.trans huv)
  have h2 := Nat.lt_floor_add_one u
  have h3 := Nat.floor_le hv
  have h4 := Nat.lt_floor_add_one v
  rw [abs_le]
  constructor <;> linarith

end DoubleSieve3Gap

open DoubleSieve3Gap

private theorem finite_uniform_limit (f : ℕ → ℕ → ℝ) (N : ℕ) (M η : ℝ) (hη : 0 < η)
    (hT : ∀ i < N, Tendsto (f i) atTop (𝓝 M)) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ i < N, |f i X - M| < η := by
  apply eventually_atTop.mp
  have hFin : ∀ᶠ X : ℕ in atTop, ∀ i : Fin N, |f i.val X - M| < η := by
    rw [eventually_all]
    intro i
    refine (Metric.tendsto_nhds.mp (hT i.val i.isLt) η hη).mono ?_
    intro X hX
    simpa only [Real.dist_eq] using hX
  exact hFin.mono fun X hX i hi => hX ⟨i, hi⟩

private theorem finite_uniform_sum (w : ℕ → ℕ → ℝ) (a : ℕ → ℕ → ℕ) (len : ℕ → ℝ)
    (N : ℕ) (M η : ℝ) (hη : 0 < η)
    (hT : ∀ i < N, Tendsto (fun X => (∑ k ∈ Ioc (a X i) (a X (i + 1)), w X k) / len X)
      atTop (𝓝 M)) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, 0 < len X → ∀ i < N,
      |∑ k ∈ Ioc (a X i) (a X (i + 1)), w X k - M * len X| ≤ η * len X := by
  obtain ⟨X₀, hX₀⟩ := finite_uniform_limit _ N M η hη hT
  refine ⟨X₀, fun X hX hlen i hi => ?_⟩
  let S := ∑ k ∈ Ioc (a X i) (a X (i + 1)), w X k
  have h : |S / len X - M| < η := hX₀ X hX i hi
  have heq : S - M * len X = (S / len X - M) * len X := by field_simp
  rw [heq, abs_mul, abs_of_pos hlen]
  exact mul_le_mul_of_nonneg_right h.le hlen.le

set_option maxRecDepth 4096 in
theorem ds3_profile_convolution_of (hMean : ds3_marked_mean) (hRho : ds3_rho_regular) :
    ds3_profile_convolution := by
  intro H τm τp hτm hτp hSigns η hη
  obtain ⟨C, hC, hRhoAt⟩ := hRho
  obtain ⟨Xρ, hXρ, hρ⟩ := hRhoAt τm hτm
  obtain ⟨Xs, _, hsign⟩ := hSigns
  set MT := ds3Limit τp with hMTdef

  have hMT : 0 ≤ MT := by
    have hT := hMean H τp hτp true (1 / 2) 1 (by simp) (by norm_num) (by simp)
    refine ge_of_tendsto hT (eventually_atTop.2 ⟨Xs, fun X hX => ?_⟩)
    apply div_nonneg _ (by unfold x; positivity)
    exact sum_nonneg fun k _ => (hsign X hX k).2.1
  set η' := η / (2 * C) with hη'def
  have hη' : 0 < η' := by positivity
  set η₁ := η' / 4 with hη₁def
  have hη₁ : 0 < η₁ := by positivity
  obtain ⟨N, hN1, hMTN⟩ : ∃ N : ℕ, 1 ≤ N ∧ MT ≤ N * η' / 4 := by
    let N := ⌈4 * MT / η'⌉₊ + 1
    refine ⟨N, Nat.succ_le_succ (Nat.zero_le _), ?_⟩
    have h1 : 4 * MT / η' ≤ N := by
      dsimp only [N]
      push_cast
      linarith only [Nat.le_ceil (4 * MT / η')]
    rw [div_le_iff₀ hη'] at h1
    linarith only [h1]
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  let β : ℕ → ℝ := fun i => 1 / 2 + (i : ℝ) / (2 * N)
  have hβstep : ∀ i : ℕ, β (i + 1) - β i = 1 / (2 * N) := by
    intro i
    simp only [β]
    field_simp
    push_cast
    ring
  have hβ0 : 0 ≤ β 0 := by simp only [β]; positivity
  have hβbounds : ∀ i < N, (1 / 2 : ℝ) ≤ β i ∧ β i < β (i + 1) ∧ β (i + 1) ≤ 1 := by
    intro i hi
    have hlo : (1 / 2 : ℝ) ≤ β i := by
      simp only [β]
      have : (0 : ℝ) ≤ (i : ℝ) / (2 * N) := by positivity
      linarith
    have hlt : β i < β (i + 1) := by
      have := hβstep i
      have : (0 : ℝ) < 1 / (2 * N) := by positivity
      linarith
    have hhi : β (i + 1) ≤ 1 := by
      simp only [β]
      have hc : ((i + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hi
      have : ((i + 1 : ℕ) : ℝ) / (2 * N) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      linarith
    exact ⟨hlo, hlt, hhi⟩
  let intervals (X i : ℕ) := ⌊β i * x X⌋₊
  let step (X : ℕ) := x X / (2 * N)
  have hstep_eq (X i : ℕ) : (β (i + 1) - β i) * x X = step X := by
    rw [hβstep]
    dsimp [step]
    ring
  have hMeans (i : ℕ) (hi : i < N) : Tendsto (fun X =>
      (∑ k ∈ Ioc (intervals X i) (intervals X (i + 1)), ds3W τp true X k) / step X)
      atTop (𝓝 MT) := by
    obtain ⟨hlo, hlt, hhi⟩ := hβbounds i hi
    simpa only [dsMassIv, intervals, hstep_eq] using hMean H τp hτp true (β i) (β (i + 1)) hlo hlt hhi
  obtain ⟨Xb, hXb⟩ := finite_uniform_sum (ds3W τp true) intervals step N MT η₁ hη₁ hMeans
  let Xg : ℕ := ⌈2 * ((N : ℝ) + 1) * MT / η'⌉₊
  refine ⟨max Xρ (max Xs (max Xb Xg)), hXρ.trans (le_max_left _ _), ?_⟩
  intro X hX n hn
  have hX₀ : 1 ≤ X := by omega
  have hx : 0 < x X := Nat.cast_pos.mpr (by omega)
  obtain ⟨⟨_, hn2X⟩, -, -, hnlo, _⟩ := target_mem hn
  obtain ⟨hρpt, hvar⟩ := hρ X (by omega)
  have hρabs : ∀ j, |ds3Rho τm X j| ≤ C := fun j =>
    abs_le.mpr ⟨by linarith [(hρpt j).1], (hρpt j).2.1⟩
  have hsupp : ∀ k, k ∉ dsIv true X → ds3W τp true X k = 0 := fun k hk =>
    (hsign X (by omega) k).1 hk
  have hw : ∀ k, 0 ≤ ds3W τp true X k := fun k => (hsign X (by omega) k).2.1

  let a : ℕ → ℕ := intervals X
  let ℓ : ℝ := step X
  have hℓ : 0 ≤ ℓ := by positivity
  have hstepx : ∀ i : ℕ, (β (i + 1) - β i) * x X = ℓ := by
    exact hstep_eq X
  have ha0 : a 0 = X / 2 := by
    simp only [a, intervals, β, Nat.cast_zero, zero_div, add_zero]
    exact floor_half X
  have haN : a N = X := by
    simp only [a, intervals, β]
    rw [show (1 / 2 + (N : ℝ) / (2 * N)) * x X = (X : ℝ) by
      unfold x; field_simp; ring]
    exact Nat.floor_natCast X
  have hmono : ∀ i < N, a i ≤ a (i + 1) := by
    intro i _
    apply Nat.floor_le_floor
    apply mul_le_mul_of_nonneg_right _ hx.le
    have := hβstep i
    have : (0 : ℝ) < 1 / (2 * N) := by positivity
    linarith
  have hβnn : ∀ i : ℕ, 0 ≤ β i * x X := by
    intro i; simp only [β]; positivity
  have hlen : ∀ i < N, |((a (i + 1) : ℝ) - a i) - ℓ| ≤ 1 := by
    intro i _
    rw [← hstepx i, sub_mul]
    refine floor_diff _ _ (hβnn i) ?_
    apply mul_le_mul_of_nonneg_right _ hx.le
    have := hβstep i
    have : (0 : ℝ) < 1 / (2 * N) := by positivity
    linarith
  have hblock : ∀ i < N, |∑ k ∈ Ioc (a i) (a (i + 1)), ds3W τp true X k - MT * ℓ| ≤ η₁ * ℓ := by
    have hXbX : Xb ≤ X := by omega
    have hℓpos : 0 < ℓ := by positivity
    exact hXb X hXbX hℓpos
  have hunif := uniform_partial (ds3W τp true X) hw a N MT η₁ ℓ hMT hη₁.le hℓ hmono hlen hblock

  have hXg : 2 * ((N : ℝ) + 1) * MT / η' ≤ x X := by
    exact le_trans (Nat.le_ceil _)
      (by exact_mod_cast (show Xg ≤ X by omega) : ((Xg : ℕ) : ℝ) ≤ (X : ℝ))
  have hNℓ : (N : ℝ) * ℓ = x X / 2 := by simp only [ℓ, step]; field_simp
  have hℓle : ℓ ≤ x X / 2 := by
    simp only [ℓ, step]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hNreal : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    exact mul_le_mul_of_nonneg_left (by linarith only [hNreal]) hx.le
  have hbound : (N : ℝ) * (η₁ * ℓ + MT) + (MT + η₁) * ℓ + MT * (ℓ + 1) ≤ η' * x X := by
    have h1 : ((N : ℝ) + 1) * MT ≤ η' * x X / 2 := by
      rw [div_le_iff₀ hη'] at hXg
      linarith only [hXg]
    have h2 : MT * ℓ ≤ η' * x X / 8 := by
      have : MT * ℓ = MT / N * (x X / 2) := by simp only [ℓ, step]; field_simp
      rw [this]
      have hratio : MT / N ≤ η' / 4 := by
        rw [div_le_iff₀ hNpos]
        linarith only [hMTN]
      exact (mul_le_mul_of_nonneg_right hratio (by positivity)).trans_eq (by ring)
    have h3 : η₁ * ℓ ≤ η₁ * (x X / 2) := mul_le_mul_of_nonneg_left hℓle hη₁.le
    have h4 : (N : ℝ) * (η₁ * ℓ) = η₁ * (x X / 2) := by rw [← mul_assoc, mul_comm (N : ℝ),
      mul_assoc, hNℓ]
    calc
      _ = ((N : ℝ) + 1) * MT + (MT * ℓ + MT * ℓ) +
          (η₁ * (x X / 2) + η₁ * ℓ) := by
        rw [mul_add, h4]
        ring
      _ ≤ η' * x X / 2 + (η' * x X / 8 + η' * x X / 8) +
          (η₁ * (x X / 2) + η₁ * (x X / 2)) := add_le_add
        (add_le_add h1 (add_le_add h2 h2)) (add_le_add le_rfl h3)
      _ = _ := by rw [hη₁def]; ring
  have hB : ∀ y, X / 2 ≤ y → y ≤ X →
      |∑ k ∈ Ioc (X / 2) y, (ds3W τp true X k - MT)| ≤ η' * x X := by
    intro y h1 h2
    have := hunif y (by rw [ha0]; exact h1) (by rw [haN]; exact h2)
    rw [ha0] at this
    exact this.trans hbound
  have habel := abel_profile_real (fun k => ds3W τp true X k - MT) (ds3Rho τm X) hnlo hn2X
    hB hρabs hvar
  have hJ := sum_plus_real hnlo hn2X hsupp (ds3Rho τm X)

  have hshift : ∑ k ∈ Ioc (X / 2) X, ds3Rho τm X (n - k) ≤ ∑ j ∈ Icc 1 (Y X), ds3Rho τm X j := by
    have hinj : Set.InjOn (fun k => n - k) (Ioc (X / 2) X : Set ℕ) := by
      intro u hu v hv huv
      rw [Finset.mem_coe, mem_Ioc] at hu hv
      simp only at huv
      omega
    rw [← sum_image (f := ds3Rho τm X) hinj]
    refine sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) (fun j _ _ => (hρpt j).1)
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hj
    have := mem_Ioc.mp hk
    exact mem_Icc.mpr ⟨by omega, by unfold Y; omega⟩
  have hsplit : ∑ k ∈ Ioc (X / 2) X, ds3Rho τm X (n - k) * ds3W τp true X k =
      ∑ k ∈ Ioc (X / 2) X, (ds3W τp true X k - MT) * ds3Rho τm X (n - k) +
        MT * ∑ k ∈ Ioc (X / 2) X, ds3Rho τm X (n - k) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    ring
  have hηx : η' * x X * (2 * C) = η * x X := by
    simp only [η']; field_simp
  rw [hJ, hsplit]
  have h1 := (abs_le.mp habel).2
  have h2 := mul_le_mul_of_nonneg_left hshift hMT
  linarith

end
end Goldbach
