import Mathlib
import Conjectures.Goldbach.KcTargetThm16Interval.Inputs.Divisor
import Conjectures.Goldbach.KcTargetThm16Interval.Defs
import Conjectures.Goldbach.KcTargetThm16Interval.Major.Main

/- Upgraded major-arc estimate for Conjectures.Goldbach.KcTargetThm16Interval:
Step (3) of Proposition 10.3(i) of Karalis-Cleveland (Zenodo v4), proving KcThm16.Prop33SharpStmt.
Adapted from Conjectures.Goldbach.KcTargetThm26BilinearV2.Major; this file chooses the
parameters and discharges the size conditions for large N. -/

noncomputable section
open Finset
open scoped Classical

namespace KcThm16Maj

/-- The second divisor moment, from Inputs.Divisor with l = 1. -/
theorem tau_bound : ∃ C₃ : ℝ, 0 < C₃ ∧ ∃ N₃ : ℕ, ∀ X : ℕ,
    (∑ x ∈ Icc 1 X, (x.divisors.card : ℝ) ^ 2) ≤
      C₃ * ((X + N₃ + 4 : ℕ) : ℝ) * Real.log ((X + N₃ + 4 : ℕ) : ℝ) ^ 3 := by
  obtain ⟨C₃, hC₃, N₃, h⟩ := Conjectures.Goldbach.KcTargetLem31DivisorSums
  refine ⟨C₃, hC₃, N₃, fun X => ?_⟩
  set N' := X + N₃ + 4 with hN'
  have h1 := h N' 1 (by omega) le_rfl
    (Real.one_le_rpow (by norm_cast; omega) (by norm_num)) (Nat.coprime_one_left N')
  rw [Nat.cast_one, div_one] at h1
  refine le_trans ?_ h1
  have hinj : Set.InjOn (fun x => N' - x) (Icc 1 X : Set ℕ) := by
    intro x hx y hy hxy
    simp only [coe_Icc, Set.mem_Icc] at hx hy
    simp only at hxy
    omega
  have himg : (∑ x ∈ Icc 1 X, (x.divisors.card : ℝ) ^ 2) =
      ∑ q ∈ (Icc 1 X).image (fun x => N' - x), ((N' - 1 * q).divisors.card : ℝ) ^ 2 := by
    rw [sum_image hinj]
    refine sum_congr rfl fun x hx => ?_
    have := (mem_Icc.mp hx)
    rw [one_mul, show N' - (N' - x) = x by omega]
  rw [himg]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
  intro q hq
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hq
  have := mem_Icc.mp hx
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩

theorem final_ineq {L C A₀ D κ z E Cb K : ℝ} (hL : 1 ≤ L) (hCb : 0 < Cb)
    (hK1 : L ^ κ ≤ K) (hK2 : K ≤ 2 * L ^ κ)
    (hκ : 2 * κ = 2 * C + 6 * A₀ + 6 * D + 2 * E)
    (hz : 2 * z = 2 * C + 4 * A₀ + 6 * κ + 8 * D + 2 * E) (hD : 0 ≤ D) (hE : 0 ≤ E) :
    (L ^ C) ^ 2 * (L ^ A₀ * Cb * (K ^ 6 * (L ^ D) ^ 7 / (L ^ z) ^ 2 +
      (L ^ A₀ / K) ^ 2 * (L ^ D) ^ 2 * (256 * (L ^ D) ^ 3))) * (16 * (L ^ A₀) ^ 3) ≤
      5120 * Cb * L ^ (-E) := by
  have hLp : 0 < L := by linarith
  have hL0 : 0 ≤ L := hLp.le
  have hκp : 0 < L ^ κ := Real.rpow_pos_of_pos hLp κ
  have hK0 : 0 < K := lt_of_lt_of_le hκp hK1
  have hX1 : (L ^ C) ^ 2 * L ^ A₀ * (L ^ D) ^ 7 * (L ^ A₀) ^ 3 / (L ^ z) ^ 2 * (L ^ κ) ^ 6 =
      L ^ (-D - 2 * E) := by
    rw [← Real.rpow_mul_natCast hL0 C 2, ← Real.rpow_mul_natCast hL0 D 7,
      ← Real.rpow_mul_natCast hL0 A₀ 3, ← Real.rpow_mul_natCast hL0 z 2,
      ← Real.rpow_mul_natCast hL0 κ 6, ← Real.rpow_add hLp, ← Real.rpow_add hLp,
      ← Real.rpow_add hLp, ← Real.rpow_sub hLp, ← Real.rpow_add hLp]
    congr 1
    push_cast
    linarith
  have hX2 : (L ^ C) ^ 2 * L ^ A₀ * (L ^ A₀) ^ 2 * (L ^ D) ^ 5 * (L ^ A₀) ^ 3 / (L ^ κ) ^ 2 =
      L ^ (-D - 2 * E) := by
    rw [← Real.rpow_mul_natCast hL0 C 2, ← Real.rpow_mul_natCast hL0 A₀ 2,
      ← Real.rpow_mul_natCast hL0 D 5, ← Real.rpow_mul_natCast hL0 A₀ 3,
      ← Real.rpow_mul_natCast hL0 κ 2, ← Real.rpow_add hLp, ← Real.rpow_add hLp,
      ← Real.rpow_add hLp, ← Real.rpow_add hLp, ← Real.rpow_sub hLp]
    congr 1
    push_cast
    linarith
  have hmono : L ^ (-D - 2 * E) ≤ L ^ (-E) := Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have hK6 : K ^ 6 ≤ 64 * (L ^ κ) ^ 6 := by
    calc K ^ 6 ≤ (2 * L ^ κ) ^ 6 := pow_le_pow_left₀ hK0.le hK2 6
      _ = 64 * (L ^ κ) ^ 6 := by ring
  have hK2' : 1 / K ^ 2 ≤ 1 / (L ^ κ) ^ 2 := by
    apply one_div_le_one_div_of_le (by positivity)
    exact pow_le_pow_left₀ hκp.le hK1 2
  have hpos1 : 0 ≤ (L ^ C) ^ 2 * L ^ A₀ * (L ^ D) ^ 7 * (L ^ A₀) ^ 3 / (L ^ z) ^ 2 := by
    positivity
  have hpos2 : 0 ≤ (L ^ C) ^ 2 * L ^ A₀ * (L ^ A₀) ^ 2 * (L ^ D) ^ 5 * (L ^ A₀) ^ 3 := by
    positivity
  have hT1 : (L ^ C) ^ 2 * L ^ A₀ * (L ^ D) ^ 7 * (L ^ A₀) ^ 3 / (L ^ z) ^ 2 * K ^ 6 ≤
      64 * L ^ (-D - 2 * E) := by
    rw [← hX1]
    calc _ ≤ (L ^ C) ^ 2 * L ^ A₀ * (L ^ D) ^ 7 * (L ^ A₀) ^ 3 / (L ^ z) ^ 2 *
          (64 * (L ^ κ) ^ 6) := mul_le_mul_of_nonneg_left hK6 hpos1
      _ = _ := by ring
  have hT2 : (L ^ C) ^ 2 * L ^ A₀ * (L ^ A₀) ^ 2 * (L ^ D) ^ 5 * (L ^ A₀) ^ 3 * (1 / K ^ 2) ≤
      L ^ (-D - 2 * E) := by
    rw [← hX2]
    calc _ ≤ (L ^ C) ^ 2 * L ^ A₀ * (L ^ A₀) ^ 2 * (L ^ D) ^ 5 * (L ^ A₀) ^ 3 *
          (1 / (L ^ κ) ^ 2) := mul_le_mul_of_nonneg_left hK2' hpos2
      _ = _ := by ring
  have heq : (L ^ C) ^ 2 * (L ^ A₀ * Cb * (K ^ 6 * (L ^ D) ^ 7 / (L ^ z) ^ 2 +
      (L ^ A₀ / K) ^ 2 * (L ^ D) ^ 2 * (256 * (L ^ D) ^ 3))) * (16 * (L ^ A₀) ^ 3) =
      16 * Cb * ((L ^ C) ^ 2 * L ^ A₀ * (L ^ D) ^ 7 * (L ^ A₀) ^ 3 / (L ^ z) ^ 2 * K ^ 6) +
      4096 * Cb * ((L ^ C) ^ 2 * L ^ A₀ * (L ^ A₀) ^ 2 * (L ^ D) ^ 5 * (L ^ A₀) ^ 3 *
        (1 / K ^ 2)) := by
    field_simp
    ring
  rw [heq]
  have hLE : 0 ≤ L ^ (-D - 2 * E) := by positivity
  calc _ ≤ 16 * Cb * (64 * L ^ (-D - 2 * E)) + 4096 * Cb * L ^ (-D - 2 * E) := by
        gcongr
    _ = 5120 * Cb * L ^ (-D - 2 * E) := by ring
    _ ≤ 5120 * Cb * L ^ (-E) := by gcongr

theorem ceil_bounds {x : ℝ} (hx : 1 ≤ x) :
    x ≤ (⌈x⌉₊ : ℝ) ∧ (⌈x⌉₊ : ℝ) ≤ 2 * x ∧ 0 < ⌈x⌉₊ := by
  refine ⟨Nat.le_ceil x, ?_, Nat.ceil_pos.mpr (by linarith)⟩
  have := Nat.ceil_lt_add_one (show 0 ≤ x by linarith)
  linarith

theorem P_facts {L D : ℝ} (hL : 5 ≤ L) (hD : 3 ≤ D) : 100 ≤ L ^ D ∧ 4 * L + 2 ≤ L ^ D := by
  have hP1 : L ^ (3 : ℝ) ≤ L ^ D := Real.rpow_le_rpow_of_exponent_le (by linarith) hD
  have hL3 : L ^ (3 : ℝ) = L * L * L := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
  have hP2 : L * L * L ≤ L ^ D := hL3 ▸ hP1
  have h25 : 25 ≤ L * L := by nlinarith
  have h125 : 125 ≤ L * L * L := by nlinarith
  have h4 : 25 * L ≤ L * L * L := by nlinarith
  constructor
  · exact le_trans (by norm_num) (h125.trans hP2)
  · exact le_trans (by linarith) (h4.trans hP2)

theorem lsmall_lemma {L A₀ A₁ z Cη K₂ : ℝ} {k' : ℕ} (hL1 : 1 < L) (hA₀ : 0 < A₀) (hCη : 0 ≤ Cη)
    (hz0 : 0 ≤ z)
    (hA₁ : A₁ = 2 * z + 4 * A₀ + 4)
    (hck : 5 * (Cη + 16) + 108 * ((k' : ℝ) + 4) ≤ L)
    (hK1 : L ^ (A₁ / 2) ≤ K₂) (hK2 : K₂ ≤ 2 * L ^ (A₁ / 2)) :
    L ^ A₀ * (5 * ((Cη + 16 * L ^ A₀) / K₂) +
      (4 * K₂ + 1) * (3 * L ^ (-A₁) * (4 * (3 + (k' + 1) * L)))) ≤ 1 / L ^ z := by
  have hL0 : 0 < L := by linarith
  set W := L ^ A₀ with hWdef
  set s := L ^ (A₁ / 2) with hsdef
  have hW1 : 1 ≤ W := Real.one_le_rpow hL1.le hA₀.le
  have hs1 : 1 ≤ s := Real.one_le_rpow hL1.le (by rw [hA₁]; positivity)
  have hs0 : 0 < s := by linarith
  have hK0 : 0 < K₂ := by linarith
  have hsA : L ^ (-A₁) = 1 / (s * s) := by
    rw [hsdef, Real.rpow_neg hL0.le, ← Real.rpow_add hL0]; ring_nf
  have hkey : W * W * L * L = s * (1 / L ^ z) := by
    have e1 : W * W * L * L = L ^ (A₀ + A₀ + 1 + 1) := by
      rw [hWdef, Real.rpow_add hL0, Real.rpow_add hL0, Real.rpow_add hL0, Real.rpow_one]
    have e2 : s * (1 / L ^ z) = L ^ (A₁ / 2 + -z) := by
      rw [hsdef, Real.rpow_add hL0, Real.rpow_neg hL0.le]; ring
    rw [e1, e2]
    congr 1
    rw [hA₁]; ring
  have t1 : 5 * ((Cη + 16 * W) / K₂) ≤ 5 * (Cη + 16) * W * L / s := by
    have h1 : (Cη + 16 * W) / K₂ ≤ (Cη + 16 * W) / s :=
      div_le_div_of_nonneg_left (by positivity) hs0 hK1
    have a1 : Cη + 16 * W ≤ (Cη + 16) * W := by nlinarith
    have a2 : (Cη + 16) * W ≤ (Cη + 16) * W * L :=
      le_mul_of_one_le_right (by positivity) hL1.le
    have h2 : Cη + 16 * W ≤ (Cη + 16) * W * L := a1.trans a2
    have h3 : (Cη + 16 * W) / s ≤ (Cη + 16) * W * L / s := div_le_div_of_nonneg_right h2 hs0.le
    have h4 : 5 * ((Cη + 16) * W * L / s) = 5 * (Cη + 16) * W * L / s := by ring
    linarith
  have t2 : (4 * K₂ + 1) * (3 * L ^ (-A₁) * (4 * (3 + (k' + 1) * L))) ≤
      108 * ((k' : ℝ) + 4) * W * L / s := by
    rw [hsA]
    have h1 : 4 * K₂ + 1 ≤ 9 * s := by linarith
    have h2 : 3 + ((k' : ℝ) + 1) * L ≤ ((k' : ℝ) + 4) * L := by nlinarith
    have h3 : 0 ≤ 3 + ((k' : ℝ) + 1) * L := by positivity
    calc (4 * K₂ + 1) * (3 * (1 / (s * s)) * (4 * (3 + (k' + 1) * L)))
        ≤ (9 * s) * (3 * (1 / (s * s)) * (4 * (((k' : ℝ) + 4) * L))) := by gcongr
      _ = 108 * ((k' : ℝ) + 4) * L / s := by field_simp; ring
      _ ≤ 108 * ((k' : ℝ) + 4) * W * L / s := by
        apply div_le_div_of_nonneg_right _ hs0.le
        have : 0 ≤ 108 * ((k' : ℝ) + 4) * L := by positivity
        have h5 := le_mul_of_one_le_right this hW1
        linarith
  have hfin : (5 * (Cη + 16) + 108 * ((k' : ℝ) + 4)) * (W * W * L / s) ≤ 1 / L ^ z := by
    have e : W * W * L / s = (1 / L ^ z) / L := by
      rw [div_eq_div_iff hs0.ne' hL0.ne', mul_comm (1 / L ^ z) s]
      exact hkey
    rw [e]
    have hz : 0 ≤ 1 / L ^ z := by positivity
    calc (5 * (Cη + 16) + 108 * ((k' : ℝ) + 4)) * (1 / L ^ z / L) ≤ L * (1 / L ^ z / L) := by
          gcongr
      _ = 1 / L ^ z := by field_simp
  calc W * (5 * ((Cη + 16 * W) / K₂) + (4 * K₂ + 1) * (3 * L ^ (-A₁) * (4 * (3 + (k' + 1) * L))))
      ≤ W * (5 * (Cη + 16) * W * L / s + 108 * ((k' : ℝ) + 4) * W * L / s) := by
        gcongr
    _ = (5 * (Cη + 16) + 108 * ((k' : ℝ) + 4)) * (W * W * L / s) := by ring
    _ ≤ 1 / L ^ z := hfin

end KcThm16Maj

set_option maxHeartbeats 1600000 in
open KcThm16Maj in
/-- Upgraded Proposition 3.3 (Step (3) of Proposition 10.3(i), major arcs). -/
theorem KcThm16.prop33_sharp : KcThm16.Prop33SharpStmt := by
  intro θ₂ ζ hθ₂ hθ₂' hζ hζ1 C E A₀ γ₀ hC hE hA₀ _ η ψ hη hψ
  set D : ℝ := C + A₀ + 3 with hDdef
  set κ : ℝ := C + 3 * A₀ + 3 * D + E with hκdef
  set z : ℝ := C + 2 * A₀ + 3 * κ + 4 * D + E with hzdef
  set A₁ : ℝ := 2 * z + 4 * A₀ + 4 with hA₁def
  have hD0 : 0 < D := by rw [hDdef]; linarith
  have hκ0 : 0 < κ := by rw [hκdef]; linarith
  have hz0 : 0 < z := by rw [hzdef]; linarith
  refine ⟨A₁, by rw [hA₁def]; linarith, ?_⟩
  intro k hk B₀ hB₀2 hB₀A δc hδc _
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨Cb, hCb, hBox⟩ := boxEst_exists
  obtain ⟨Cψ, hCψ, hMaj⟩ := majEst_exists ψ hψ.1 hψ.2.2.1
  -- Lipschitz constant of the bump
  have hcs : HasCompactSupport η := HasCompactSupport.intro (isCompact_Icc (a := (0 : ℝ)) (b := 5))
    (fun x hx => hη.2.1 x (by
      simp only [Set.mem_Icc, not_and_or, not_le] at hx
      rcases hx with h | h
      · left; linarith
      · right; linarith))
  obtain ⟨Cl, hCl⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hcs hη.1 (by simp)
  set Cη : ℝ := (Cl : ℝ) with hCηdef
  have hlip : ∀ x y, |η x - η y| ≤ Cη * |x - y| := by
    intro x y
    have := hCl.dist_le_mul x y
    simpa [Real.dist_eq] using this
  have hCη0 : 0 ≤ Cη := Cl.2
  obtain ⟨C₃, hC₃, N₃, hτ⟩ := tau_bound
  -- threshold for L = log N
  set ck : ℝ := 5 * (Cη + 16) + 108 * ((k' : ℝ) + 4) with hckdef
  set L₀ : ℝ := max (max 5 (8 * C₃ * ((N₃ : ℝ) + 5))) (max ck ((2 * A₀ / ζ + 1) ^ (2 / ζ)))
    with hL₀def
  refine ⟨5120 * Cψ * Cb, by positivity, max (⌈Real.exp L₀⌉₊) (N₃ + 8), ?_⟩
  intro N _ hN lam hfam M₁ M₂ a b c₂ d₂ hran α β hco hM hP Y hY hne
  set L := Real.log (N : ℝ) with hLdef
  have hN8 : N₃ + 8 ≤ N := (le_max_right _ _).trans hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hLL₀ : L₀ ≤ L := by
    have h1 : Real.exp L₀ ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_left _ _).trans hN)
    rw [hLdef, ← Real.log_exp L₀]
    exact Real.log_le_log (Real.exp_pos _) h1
  have hL5 : 5 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hLL₀
  have hL4 : 4 ≤ L := by linarith
  have hLC3 : 8 * C₃ * ((N₃ : ℝ) + 5) ≤ L :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hLL₀
  have hLck : ck ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hLL₀
  have hLζ : (2 * A₀ / ζ + 1) ^ (2 / ζ) ≤ L :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hLL₀
  have hL1 : 1 < L := by linarith
  have hL0 : 0 < L := by linarith
  have hexpL : Real.exp L = N := by rw [hLdef, Real.exp_log hNr]
  obtain ⟨hlam1, hlamk, hsep⟩ := hfam
  -- lam 1 facts
  have hlogL : 0 < Real.log L := Real.log_pos hL1
  have hpos : 0 < lam 1 := by
    have : 0 < B₀ * Real.log L := by positivity
    linarith
  have hexpB : L ^ B₀ ≤ Real.exp (lam 1) := by
    rw [Real.rpow_def_of_pos hL0]
    exact Real.exp_le_exp.mpr (by rw [mul_comm]; exact hlam1)
  have hWexp : L ^ A₀ < Real.exp (lam 1) :=
    lt_of_lt_of_le (Real.rpow_lt_rpow_of_exponent_lt hL1 (by rw [hA₁def] at hB₀A; linarith)) hexpB
  have hlam1k : lam 1 ≤ L ^ θ₂ :=
    (lam_ge_first hpos hsep (k' + 1) (by omega) le_rfl).trans hlamk
  have hsqrt : L ^ ((1 : ℝ) / 2) * L ^ ((1 : ℝ) / 2) = L := by
    rw [← Real.rpow_add hL0]; norm_num
  have hsqrt2 : 2 ≤ L ^ ((1 : ℝ) / 2) := by
    have : (4 : ℝ) ^ ((1 : ℝ) / 2) ≤ L ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow (by norm_num) hL4 (by norm_num)
    have h4 : (4 : ℝ) ^ ((1 : ℝ) / 2) = 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    linarith
  have hexp2 : Real.exp (2 * lam 1) ≤ N := by
    rw [← hexpL]
    apply Real.exp_le_exp.mpr
    have h1 : L ^ θ₂ ≤ L ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le hL1.le hθ₂'.le
    have h2 : 0 ≤ L ^ ((1 : ℝ) / 2) := by positivity
    nlinarith
  -- W < exp (L ^ ζ)
  have hWz : L ^ A₀ < Real.exp (L ^ ζ) := by
    have hζ0 : 0 < ζ := hθ₂.trans hζ
    have h1 : Real.log L ≤ L ^ (ζ / 2) / (ζ / 2) := Real.log_le_rpow_div hL0.le (by linarith)
    have h2 : 2 * A₀ / ζ + 1 ≤ L ^ (ζ / 2) := by
      have := Real.rpow_le_rpow (by positivity) hLζ (show (0 : ℝ) ≤ ζ / 2 by linarith)
      rwa [← Real.rpow_mul (by positivity), show 2 / ζ * (ζ / 2) = 1 by field_simp,
        Real.rpow_one] at this
    have h3 : L ^ (ζ / 2) * L ^ (ζ / 2) = L ^ ζ := by rw [← Real.rpow_add hL0]; ring_nf
    have h4 : A₀ * Real.log L < L ^ ζ := by
      have hp : 0 < L ^ (ζ / 2) := by positivity
      calc A₀ * Real.log L ≤ A₀ * (L ^ (ζ / 2) / (ζ / 2)) := mul_le_mul_of_nonneg_left h1 hA₀.le
        _ = (2 * A₀ / ζ) * L ^ (ζ / 2) := by field_simp
        _ < (2 * A₀ / ζ + 1) * L ^ (ζ / 2) := by nlinarith
        _ ≤ L ^ (ζ / 2) * L ^ (ζ / 2) := mul_le_mul_of_nonneg_right h2 hp.le
        _ = L ^ ζ := h3
    rw [Real.rpow_def_of_pos hL0]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hWN : L ^ A₀ ≤ N := by
    rw [← hexpL]
    refine hWz.le.trans (Real.exp_le_exp.mpr ?_)
    have := Real.rpow_le_rpow_of_exponent_le hL1.le hζ1.le
    simpa using this
  -- P and its properties
  have hL3 : L ^ (3 : ℝ) = L ^ 3 := by norm_cast
  obtain ⟨hP100, hP4⟩ := P_facts hL5 (show 3 ≤ D by rw [hDdef]; linarith)
  have hPC : L ^ C ≤ L ^ D := Real.rpow_le_rpow_of_exponent_le hL1.le (by rw [hDdef]; linarith)
  have hWP : L ^ A₀ ≤ L ^ D := Real.rpow_le_rpow_of_exponent_le hL1.le (by rw [hDdef]; linarith)
  -- divisor moment
  have hD : ∀ X : ℕ, X ≤ 4 * M₁ * M₂ →
      (∑ x ∈ Icc 1 X, (x.divisors.card : ℝ) ^ 2) ≤ X * (L ^ D) ^ 3 := by
    intro X hX
    rcases Nat.eq_zero_or_pos X with h0 | hX1
    · subst h0; simp
    have hMN : M₁ * M₂ ≤ N := by exact_mod_cast hran.2.2.2.1
    have hXN : X ≤ 4 * N := hX.trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left 4 hMN)
    have hlog : Real.log ((X + N₃ + 4 : ℕ) : ℝ) ≤ 2 * L := by
      have h1 : ((X + N₃ + 4 : ℕ) : ℝ) ≤ (N : ℝ) * N := by
        have : X + N₃ + 4 ≤ N * N := by nlinarith
        exact_mod_cast this
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_mul hNr.ne' hNr.ne'] at h2
      linarith
    have hlog0 : 0 ≤ Real.log ((X + N₃ + 4 : ℕ) : ℝ) := Real.log_nonneg (by norm_cast; omega)
    have hXr : (1 : ℝ) ≤ X := by exact_mod_cast hX1
    have hsize : ((X + N₃ + 4 : ℕ) : ℝ) ≤ X * ((N₃ : ℝ) + 5) := by push_cast; nlinarith
    refine (hτ X).trans ?_
    have hL3D : 8 * C₃ * ((N₃ : ℝ) + 5) * L ^ 3 ≤ (L ^ D) ^ 3 := by
      have : L ^ 3 * L ≤ (L ^ D) ^ 3 := by
        have h1 : L ^ (3 : ℝ) * L ^ (1 : ℝ) ≤ (L ^ D) ^ 3 := by
          rw [← Real.rpow_add hL0, ← Real.rpow_mul_natCast hL0.le]
          apply Real.rpow_le_rpow_of_exponent_le hL1.le
          rw [hDdef]; push_cast; nlinarith
        rwa [hL3, Real.rpow_one] at h1
      have h0 : 0 ≤ L ^ 3 := by positivity
      nlinarith
    calc C₃ * ((X + N₃ + 4 : ℕ) : ℝ) * Real.log ((X + N₃ + 4 : ℕ) : ℝ) ^ 3
        ≤ C₃ * (X * ((N₃ : ℝ) + 5)) * (2 * L) ^ 3 := by gcongr
      _ = X * (8 * C₃ * ((N₃ : ℝ) + 5) * L ^ 3) := by ring
      _ ≤ X * (L ^ D) ^ 3 := by gcongr
  -- parameters K, K₂
  have hLκ : 1 ≤ L ^ κ := Real.one_le_rpow hL1.le hκ0.le
  obtain ⟨hK1, hK2, hK0⟩ := ceil_bounds hLκ
  have hLA2 : 1 ≤ L ^ (A₁ / 2) := Real.one_le_rpow hL1.le (by rw [hA₁def]; linarith)
  obtain ⟨hK₂1, hK₂2, hK₂0⟩ := ceil_bounds hLA2
  -- hZU
  have hZU : (L ^ C)⁻¹ * L ^ (-A₁) ≤ 1 / L ^ z := by
    rw [← Real.rpow_neg hL0.le, ← Real.rpow_add hL0, one_div, ← Real.rpow_neg hL0.le]
    exact Real.rpow_le_rpow_of_exponent_le hL1.le (by rw [hA₁def]; linarith)
  -- hLsmall
  have hLsmall := lsmall_lemma (k' := k') hL1 hA₀ hCη0 hz0.le (show A₁ = 2 * z + 4 * A₀ + 4 from hA₁def)
    (show ck ≤ L by rw [hckdef] at hLck; exact hLck) hK₂1 hK₂2
  have hfinal0 := final_ineq (L := L) (C := C) (A₀ := A₀) (D := D) (κ := κ) (z := z) (E := E)
    (Cb := Cb) (K := (⌈L ^ κ⌉₊ : ℝ)) hL1.le hCb hK1 hK2 (by rw [hκdef]; ring)
    (by rw [hzdef]; ring) hD0.le hE.le
  have hfinal : Cψ * ((L ^ C) ^ 2 * (L ^ A₀ * Cb *
      ((⌈L ^ κ⌉₊ : ℝ) ^ 6 * (L ^ D) ^ 7 / (L ^ z) ^ 2 +
        (L ^ A₀ / (⌈L ^ κ⌉₊ : ℝ)) ^ 2 * (L ^ D) ^ 2 * (256 * (L ^ D) ^ 3))) *
      (16 * (L ^ A₀) ^ 3)) ≤ (5120 * Cψ * Cb) * L ^ (-E) := by
    calc Cψ * _ ≤ Cψ * (5120 * Cb * L ^ (-E)) := mul_le_mul_of_nonneg_left hfinal0 hCψ.le
      _ = (5120 * Cψ * Cb) * L ^ (-E) := by ring
  exact main_estimate (P := L ^ D) (Z := L ^ z) (K := ⌈L ^ κ⌉₊) (K₂ := ⌈L ^ (A₁ / 2)⌉₊)
    hBox hCb hMaj hCψ hlip hη hA₀ ⟨hlam1, hlamk, hsep⟩ hran hco hM hP hY hne hK0 hK₂0 hL1 hpos
    hWexp hWz hexp2 hWN hP100 hPC hWP hP4 (by positivity) hD hZU hLsmall hfinal
