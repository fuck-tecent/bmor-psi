import Mathlib
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Bilinear.MertensFork
import Conjectures.Goldbach.KcTargetThm26BilinearV2.Defs

/-! Block (b), KTb: premise-free fork of Conjectures/Goldbach/KcTargetThm26BilinearV2/VLower.lean
(verified on main; B-V for T26, proof by TV), copied verbatim into the namespace
`KcThm26.KTbFork`.  The Mertens input is the premise-free fork `KcSec10.Bil.mertensShortNoZF`,
used with `β₀ = 0`, so `vLowerNoZF` needs no hypothesis on L-functions. -/

namespace KcThm26.KTbFork

open Finset

theorem lam_ge_first {k : ℕ} {lam : ℕ → ℝ} (hpos : 0 < lam 1)
    (hsep : ∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1)) :
    ∀ j, 1 ≤ j → j ≤ k → lam 1 ≤ lam j := by
  intro j
  induction j with
  | zero => intro h; omega
  | succ j ih =>
    intro _ hj
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · subst h0; exact le_refl _
    · have h1 := ih h0 (by omega)
      have h2 := hsep j h0 (by omega)
      linarith

theorem lam_mono {k : ℕ} {lam : ℕ → ℝ} (hpos : 0 < lam 1)
    (hsep : ∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1)) :
    ∀ d j, 1 ≤ j → j + d ≤ k → lam j ≤ lam (j + d) := by
  intro d
  induction d with
  | zero => intro j _ _; exact le_refl _
  | succ d ih =>
    intro j hj hjd
    have h1 := ih j hj (by omega)
    have h2 := lam_ge_first hpos hsep (j + d) (by omega) (by omega)
    have h3 := hsep (j + d) (by omega) (by omega)
    show lam j ≤ lam (j + d + 1)
    linarith

theorem err_small (C e : ℝ) (he : e < 0) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ y : ℝ, T ≤ y → C * y ^ e * Real.log y ^ 2 ≤ 1 / 20 := by
  set ε : ℝ := -e / 4 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  have ht : Filter.Tendsto (fun y : ℝ => y ^ (-(-e / 2))) Filter.atTop (nhds 0) :=
    tendsto_rpow_neg_atTop (by linarith)
  have hB : (0 : ℝ) < 1 / 20 / (|C| / ε ^ 2 + 1) := by positivity
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp (ht.eventually (gt_mem_nhds hB))
  refine ⟨max T 1, le_max_right _ _, ?_⟩
  intro y hy
  have hyT : T ≤ y := le_trans (le_max_left _ _) hy
  have hy1 : 1 ≤ y := le_trans (le_max_right _ _) hy
  have hy0 : 0 < y := by linarith
  have h1 : y ^ (-(-e / 2)) < 1 / 20 / (|C| / ε ^ 2 + 1) := hT y hyT
  have hlog : Real.log y ≤ y ^ ε / ε := Real.log_le_rpow_div hy0.le hε0
  have hlog0 : 0 ≤ Real.log y := Real.log_nonneg hy1
  have hpw : (y ^ ε) ^ 2 = y ^ (-e / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy0.le]; congr 1; rw [hε]; push_cast; ring
  have hsq : Real.log y ^ 2 ≤ y ^ (-e / 2) / ε ^ 2 := by
    calc Real.log y ^ 2 ≤ (y ^ ε / ε) ^ 2 := pow_le_pow_left₀ hlog0 hlog 2
      _ = y ^ (-e / 2) / ε ^ 2 := by rw [div_pow, hpw]
  have hmul : y ^ e * y ^ (-e / 2) = y ^ (-(-e / 2)) := by
    rw [← Real.rpow_add hy0]; congr 1; ring
  have hye : 0 ≤ y ^ e := by positivity
  have hX : 0 ≤ y ^ e * Real.log y ^ 2 := by positivity
  have hY0 : 0 ≤ y ^ (-(-e / 2)) := by positivity
  have ha : 0 ≤ |C| / ε ^ 2 := by positivity
  calc C * y ^ e * Real.log y ^ 2 ≤ |C| * (y ^ e * Real.log y ^ 2) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (le_abs_self C) hX
    _ ≤ |C| * (y ^ e * (y ^ (-e / 2) / ε ^ 2)) := by gcongr
    _ = |C| / ε ^ 2 * y ^ (-(-e / 2)) := by rw [← hmul]; ring
    _ ≤ (|C| / ε ^ 2 + 1) * (1 / 20 / (|C| / ε ^ 2 + 1)) := by
        nlinarith [mul_nonneg ha (sub_nonneg.2 h1.le)]
    _ = 1 / 20 := by field_simp

theorem vLowerNoZF : ∀ θ₂ : ℝ, 0 < θ₂ → θ₂ < 1 / 2 → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ (k : ℕ) (lam : ℕ → ℝ), Family N k lam 2 θ₂ →
      ∀ i : Fin k, (1 : ℝ) / 2 ≤ ∑ ℓ ∈ markSet N k lam i, (1 : ℝ) / (ℓ : ℝ) := by
  intro θ₂ hθ₂ hθ₂'
  obtain ⟨β₀, hβ₀⟩ : ∃ β₀ : ℝ, β₀ < 1 := ⟨0, by norm_num⟩
  obtain ⟨C, _, hMert⟩ := KcSec10.Bil.mertensShortNoZF β₀ hβ₀
  have he0 : max ((1 + β₀) / 2) (5 / 6) - 1 < 0 := by
    have : max ((1 + β₀) / 2) (5 / 6) < 1 := max_lt (by linarith) (by norm_num)
    linarith
  obtain ⟨T, hT1, hT⟩ := err_small C _ he0
  refine ⟨⌈Real.exp (max 40 T)⌉₊, ?_⟩
  intro N hN k lam hfam i
  obtain ⟨hl1, hlk, hsep⟩ := hfam
  have hNe : Real.exp (max 40 T) ≤ (N : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hN)
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le (Real.exp_pos _) hNe
  have hN0 : N ≠ 0 := by intro h; rw [h] at hNpos; simp at hNpos
  obtain ⟨L, hLdef⟩ : ∃ L, L = Real.log (N : ℝ) := ⟨_, rfl⟩
  rw [← hLdef] at hl1 hlk
  have hLL₀ : max 40 T ≤ L := by rw [hLdef, Real.le_log_iff_exp_le hNpos]; exact hNe
  have hL40 : 40 ≤ L := le_trans (le_max_left _ _) hLL₀
  have hLT : T ≤ L := le_trans (le_max_right _ _) hLL₀
  have hlogL : 0 < Real.log L := Real.log_pos (by linarith)
  have hpos1 : 0 < lam 1 := by linarith
  have hj1 : 1 ≤ (i : ℕ) + 1 := by omega
  have hjk : (i : ℕ) + 1 ≤ k := i.isLt
  have hlo : lam 1 ≤ lam ((i : ℕ) + 1) := lam_ge_first hpos1 hsep _ hj1 hjk
  have hhi : lam ((i : ℕ) + 1) ≤ lam k := by
    have := lam_mono hpos1 hsep (k - ((i : ℕ) + 1)) ((i : ℕ) + 1) hj1 (by omega)
    rwa [Nat.add_sub_cancel' hjk] at this
  obtain ⟨y, hy⟩ : ∃ y, y = Real.exp (lam ((i : ℕ) + 1)) := ⟨_, rfl⟩
  have hy0 : 0 < y := by rw [hy]; exact Real.exp_pos _
  have h2exp : Real.exp (2 * lam ((i : ℕ) + 1)) = Real.exp (lam ((i : ℕ) + 1)) ^ 2 := by
    rw [sq, ← Real.exp_add]; ring_nf
  -- y ≥ L²
  have hyL2 : L ^ 2 ≤ y := by
    have hL2 : L ^ 2 = Real.exp (2 * Real.log L) := by
      rw [show 2 * Real.log L = Real.log L + Real.log L by ring, Real.exp_add,
        Real.exp_log (by linarith)]
      ring
    rw [hL2, hy]
    exact Real.exp_le_exp.mpr (le_trans hl1 hlo)
  have hyL : 40 * L ≤ y := by nlinarith
  have hyT : T ≤ y := by nlinarith
  have hy3 : 3 ≤ y := by nlinarith
  -- y² ≤ N
  have hy2N : y ^ 2 ≤ (N : ℝ) := by
    have hrp : L ^ θ₂ ≤ L ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) hθ₂'.le
    have hsq : L ^ ((1 : ℝ) / 2) = Real.sqrt L := (Real.sqrt_eq_rpow L).symm
    have hs0 : 0 ≤ Real.sqrt L := Real.sqrt_nonneg L
    have hss : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt (by linarith)
    have h2s : 2 * Real.sqrt L ≤ L := by nlinarith
    have hle : 2 * lam ((i : ℕ) + 1) ≤ L := by linarith
    rw [hy, ← h2exp]
    calc Real.exp (2 * lam ((i : ℕ) + 1)) ≤ Real.exp L := Real.exp_le_exp.mpr hle
      _ = N := by rw [hLdef, Real.exp_log hNpos]
  have hfloorN : ⌊y ^ 2⌋₊ ≤ N := Nat.floor_le_of_le hy2N
  -- the two sets
  have hmemM : ∀ ℓ : ℕ, ℓ ∈ markSet N k lam i ↔
      (1 ≤ ℓ ∧ ℓ ≤ N) ∧ Nat.Prime ℓ ∧ ¬ ℓ ∣ N ∧ y < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ y ^ 2 := by
    intro ℓ
    simp only [markSet, mem_filter, mem_Icc]
    rw [h2exp, ← hy]
  set S := (Finset.Icc 1 (Nat.floor (y ^ 2))).filter
    (fun p : ℕ => Nat.Prime p ∧ y < (p : ℝ)) with hS
  have hmemS : ∀ ℓ : ℕ, ℓ ∈ S ↔ (1 ≤ ℓ ∧ ℓ ≤ ⌊y ^ 2⌋₊) ∧ Nat.Prime ℓ ∧ y < (ℓ : ℝ) := by
    intro ℓ; rw [hS, mem_filter, mem_Icc]
  have hfl : ∀ ℓ : ℕ, ℓ ≤ ⌊y ^ 2⌋₊ ↔ (ℓ : ℝ) ≤ y ^ 2 := fun ℓ => Nat.le_floor_iff (sq_nonneg y)
  have hsub : markSet N k lam i ⊆ S := by
    intro ℓ hℓ
    rw [hmemM] at hℓ
    rw [hmemS, hfl]
    exact ⟨⟨hℓ.1.1, hℓ.2.2.2.2⟩, hℓ.2.1, hℓ.2.2.2.1⟩
  have hdiff : S \ markSet N k lam i ⊆ N.primeFactors := by
    intro ℓ hℓ
    rw [mem_sdiff, hmemS, hmemM] at hℓ
    obtain ⟨⟨⟨h1, h2⟩, hp, hyl⟩, hn⟩ := hℓ
    rw [Nat.mem_primeFactors]
    refine ⟨hp, ?_, hN0⟩
    by_contra hd
    exact hn ⟨⟨h1, le_trans h2 hfloorN⟩, hp, hd, hyl, (hfl ℓ).mp h2⟩
  have hsplit := Finset.sum_sdiff hsub (f := fun ℓ : ℕ => (1 : ℝ) / (ℓ : ℝ))
  -- the number of prime factors of N
  have hcard : ((N.primeFactors.card : ℕ) : ℝ) ≤ 2 * L := by
    have hpow : 2 ^ N.primeFactors.card ≤ ∏ p ∈ N.primeFactors, p :=
      Finset.pow_card_le_prod _ _ _ (fun x hx => (Nat.prime_of_mem_primeFactors hx).two_le)
    have hprod : ∏ p ∈ N.primeFactors, p ≤ N :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hN0) (Nat.prod_primeFactors_dvd N)
    have hR : (2 : ℝ) ^ N.primeFactors.card ≤ (N : ℝ) := by exact_mod_cast le_trans hpow hprod
    have hl := Real.log_le_log (by positivity) hR
    rw [Real.log_pow, ← hLdef] at hl
    have h2 : (1 : ℝ) / 2 ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
    have hc0 : (0 : ℝ) ≤ (N.primeFactors.card : ℝ) := by positivity
    nlinarith
  have hrest : ∑ ℓ ∈ S \ markSet N k lam i, (1 : ℝ) / (ℓ : ℝ) ≤ 1 / 20 := by
    have h1 : ∑ ℓ ∈ S \ markSet N k lam i, (1 : ℝ) / (ℓ : ℝ) ≤
        (S \ markSet N k lam i).card • ((1 : ℝ) / y) := by
      apply Finset.sum_le_card_nsmul
      intro ℓ hℓ
      rw [mem_sdiff, hmemS] at hℓ
      exact one_div_le_one_div_of_le hy0 hℓ.1.2.2.le
    have h2 : (((S \ markSet N k lam i).card : ℕ) : ℝ) ≤ 2 * L := by
      have : (S \ markSet N k lam i).card ≤ N.primeFactors.card := Finset.card_le_card hdiff
      have : (((S \ markSet N k lam i).card : ℕ) : ℝ) ≤ (N.primeFactors.card : ℝ) := by
        exact_mod_cast this
      linarith
    rw [nsmul_eq_mul] at h1
    have h3 : (((S \ markSet N k lam i).card : ℕ) : ℝ) * ((1 : ℝ) / y) ≤ 1 / 20 := by
      rw [mul_one_div, div_le_iff₀ hy0]
      linarith
    linarith
  have hmain := hMert y hy3
  rw [← hS] at hmain
  have hlow := (abs_le.mp hmain).1
  have herr := hT y hyT
  have hlog2 : (0.69 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  linarith

end KcThm26.KTbFork
