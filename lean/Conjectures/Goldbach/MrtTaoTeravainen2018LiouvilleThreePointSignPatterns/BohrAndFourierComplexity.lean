import Mathlib
import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.BohrAndFourierComplexityAux

/-! # Bohr Sets, Locally Quadratic 3-Cube Identity, and Fourier L1 Complexity on ZMod P -/

namespace MrtTt2018

noncomputable section

/-! ## Regular Bohr Sets -/

def IsRegularBohr {P : ℕ} [NeZero P] (S : Finset (ZMod P)) (ρ : ℝ) : Prop :=
  0 < ρ ∧ ∀ κ : ℝ, 100 * (S.card : ℝ) * |κ| ≤ 1 → |κ| ≤ 1 / 2 →
    |((BohrSet S (ρ * (1 + κ))).card : ℝ) - ((BohrSet S ρ).card : ℝ)| ≤
      100 * (S.card : ℝ) * |κ| * ((BohrSet S ρ).card : ℝ)

lemma IsRegularBohr.card_sub_le {P : ℕ} [NeZero P] {S : Finset (ZMod P)} {ρ : ℝ}
    (hreg : IsRegularBohr S ρ) {κ : ℝ} (hS : S.Nonempty) (hκ : |κ| ≤ 1 / (100 * (S.card : ℝ))) :
    |((BohrSet S (ρ * (1 + κ))).card : ℝ) - ((BohrSet S ρ).card : ℝ)| ≤
      100 * (S.card : ℝ) * |κ| * ((BohrSet S ρ).card : ℝ) := by
  have hS1 : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hS.card_pos
  have h1 : 100 * (S.card : ℝ) * |κ| ≤ 1 := by rwa [le_div_iff₀ (by linarith), mul_comm] at hκ
  exact hreg.2 κ h1 (by nlinarith)

private lemma log_four_le_seven_fifths : Real.log 4 ≤ 7 / 5 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have hexp1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hpow5 : (4 : ℝ) ^ 5 < (Real.exp (7 / 5)) ^ 5 := by
    rw [← Real.exp_nat_mul, show ((5 : ℕ) : ℝ) * (7 / 5 : ℝ) = (7 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
    linarith [pow_lt_pow_left₀ hexp1 (by norm_num) (by norm_num : 7 ≠ 0), show (4 : ℝ) ^ 5 < (2.7 : ℝ) ^ 7 by norm_num]
  by_contra hlt; push Not at hlt; linarith [pow_lt_pow_left₀ hlt (Real.exp_pos _).le (by norm_num : 5 ≠ 0)]

theorem exists_regular_bohr_strong {P : ℕ} [NeZero P] (S : Finset (ZMod P)) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) :
    ∃ ρ ∈ Set.Icc (ρ₀ / 2) ρ₀, IsRegularBohr S ρ ∧
      (∀ η : ℝ, 0 ≤ η → η ≤ 1 / 24 → ((BohrSet S ρ).card : ℝ) - ((BohrSet S (ρ * (1 - η))).card : ℝ) ≤
        13 * (S.card : ℝ) * η * ((BohrSet S ρ).card : ℝ)) := by
  by_cases hS : S = ∅
  · subst hS; exact ⟨ρ₀, ⟨by linarith, le_rfl⟩, ⟨hρ₀, fun _ _ _ => by simp [bohrSet_empty]⟩,
      fun _ _ _ => by simp [bohrSet_empty]⟩
  · have hSn : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
    have hd : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hSn
    let c : ℝ → ℝ := fun r => ((BohrSet S r).card : ℝ)
    have hc_pos : ∀ {r}, 0 ≤ r → 0 < c r := fun hr => Nat.cast_pos.mpr (bohrSet_card_pos S hr)
    have hc_mono : ∀ {r₁ r₂}, r₁ ≤ r₂ → c r₁ ≤ c r₂ := fun h => by
      dsimp [c]; exact_mod_cast Finset.card_le_card (bohrSet_mono S h)
    let rad : ℝ → ℝ := fun u => ρ₀ * (1 / 2 + u / 2)
    let f : ℝ → ℝ := fun u => (S.card : ℝ)⁻¹ * Real.log (c (rad u))
    have hf_mono : MonotoneOn f (Set.Icc 0 1) := fun u hu v _ huv =>
      mul_le_mul_of_nonneg_left (Real.log_le_log (hc_pos (by dsimp [rad]; nlinarith [hu.1]))
        (hc_mono (by dsimp [rad]; nlinarith))) (inv_nonneg.mpr hd.le)
    have hf_diff : f 1 - f 0 ≤ 7 / 5 := by
      have hdbl := bohrSet_card_double S (r := ρ₀ / 2) (by linarith)
      rw [show 2 * (ρ₀ / 2) = ρ₀ by ring] at hdbl
      have hlog : Real.log (c ρ₀) - Real.log (c (ρ₀ / 2)) ≤ (S.card : ℝ) * Real.log 4 := by
        rw [← Real.log_div (hc_pos hρ₀.le).ne' (hc_pos (by linarith)).ne', ← Real.log_pow]
        exact Real.log_le_log (div_pos (hc_pos hρ₀.le) (hc_pos (by linarith)))
          ((div_le_iff₀ (hc_pos (by linarith))).mpr hdbl)
      rw [show f 1 - f 0 = (S.card : ℝ)⁻¹ * (Real.log (c ρ₀) - Real.log (c (ρ₀ / 2))) by
        dsimp [f, rad]; rw [show ρ₀ * (1 / 2 + 1 / 2) = ρ₀ by ring, show ρ₀ * (1 / 2 + 0 / 2) = ρ₀ / 2 by ring]; ring]
      exact (mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hd.le)).trans
        ((by field_simp [hd.ne'] : (S.card : ℝ)⁻¹ * ((S.card : ℝ) * Real.log 4) = Real.log 4).trans_le log_four_le_seven_fifths)
    obtain ⟨x, hxI, hslope⟩ := exists_good_slope_of_monotoneOn hf_mono hf_diff
      (by norm_num) (show (0 : ℝ) < 1 / 12 by norm_num) (by norm_num)
    set ρ : ℝ := rad x
    have hρ_mem : ρ ∈ Set.Icc (ρ₀ / 2) ρ₀ := ⟨by dsimp [ρ, rad]; nlinarith [hxI.1], by dsimp [ρ, rad]; nlinarith [hxI.2]⟩
    have hρ_pos : 0 < ρ := by linarith [hρ_mem.1]
    have hBρ : 0 < c ρ := hc_pos hρ_pos.le
    have hlog_bound : ∀ κ : ℝ, |κ| ≤ 1 / 24 →
        |Real.log (c (ρ * (1 + κ))) - Real.log (c ρ)| ≤ 13 * (S.card : ℝ) * |κ| := fun κ hκ => by
      by_cases hκ0 : κ = 0
      · simp [hκ0]
      · set δ : ℝ := (1 + x) * |κ|
        have hx0 : 0 < 1 + x := by linarith [hxI.1]
        have hsl := hslope δ (mul_pos hx0 (abs_pos.mpr hκ0)) (by nlinarith [hxI.2])
        have hdiff_f : f (x + δ) - f (x - δ) ≤ 13 * |κ| :=
          (by linarith : f (x + δ) - f (x - δ) ≤ (4 * (7 / 5 : ℝ) / (1 - 2 * (1 / 12)) * (1 + x)) * |κ|).trans
            (mul_le_mul_of_nonneg_right (by nlinarith [hxI.2]) (abs_nonneg κ))
        have habs := abs_le.mp (le_of_eq (show |(1 + x) * κ| = δ by rw [abs_mul, abs_of_pos hx0]))
        have hmem : ∀ y, x - δ ≤ y → y ≤ x + δ → y ∈ Set.Icc (0 : ℝ) 1 := fun _ _ _ => ⟨by nlinarith [hxI.1, hxI.2], by nlinarith [hxI.2]⟩
        have hf_abs : |f (x + (1 + x) * κ) - f x| ≤ 13 * |κ| := by
          have hl := hmem (x - δ) le_rfl (by linarith); have hr := hmem (x + δ) (by linarith) le_rfl
          have hm := hmem (x + (1 + x) * κ) (by linarith) (by linarith); have hx' := hmem x (by linarith) (by linarith)
          rw [abs_le]; constructor <;> linarith [hf_mono hl hm (by linarith), hf_mono hm hr (by linarith),
            hf_mono hl hx' (by linarith), hf_mono hx' hr (by linarith)]
        rw [show Real.log (c (ρ * (1 + κ))) - Real.log (c ρ) = (S.card : ℝ) * (f (x + (1 + x) * κ) - f x) by
          rw [show ρ * (1 + κ) = rad (x + (1 + x) * κ) by dsimp [ρ, rad]; ring]; dsimp [f, ρ]; field_simp [hd.ne'],
          abs_mul, abs_of_pos hd]
        nlinarith [mul_le_mul_of_nonneg_left hf_abs hd.le]
    have hshrink : ∀ η : ℝ, 0 ≤ η → η ≤ 1 / 24 → c ρ - c (ρ * (1 - η)) ≤ 13 * (S.card : ℝ) * η * c ρ := fun η hη0 hη1 => by
      have hlb := hlog_bound (-η) (by rwa [abs_neg, abs_of_nonneg hη0])
      rw [abs_neg, abs_of_nonneg hη0, show ρ * (1 + -η) = ρ * (1 - η) by ring] at hlb
      have hBη : 0 < c (ρ * (1 - η)) := hc_pos (by nlinarith)
      have hexp1 : Real.exp (-(13 * (S.card : ℝ) * η)) ≤ c (ρ * (1 - η)) / c ρ := by
        rw [← Real.exp_log (div_pos hBη hBρ), Real.log_div hBη.ne' hBρ.ne']
        exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp hlb).1])
      linarith [(le_div_iff₀ hBρ).mp ((by linarith [Real.add_one_le_exp (-(13 * (S.card : ℝ) * η))] :
        1 - 13 * (S.card : ℝ) * η ≤ _).trans hexp1)]
    refine ⟨ρ, hρ_mem, ⟨hρ_pos, fun κ hκ1 _ => ?_⟩, hshrink⟩
    have hS1 : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hSn
    have hκ_small : |κ| ≤ 1 / 24 := by nlinarith
    rcases le_or_gt 0 κ with hκ0 | hκ0
    · have hmono : ((BohrSet S ρ).card : ℝ) ≤ ((BohrSet S (ρ * (1 + κ))).card : ℝ) := hc_mono (by nlinarith)
      rw [abs_of_nonneg hκ0] at hκ1 hκ_small ⊢; rw [abs_of_nonneg (sub_nonneg.mpr hmono)]
      have hlb := hlog_bound κ (by rwa [abs_of_nonneg hκ0]); rw [abs_of_nonneg hκ0] at hlb
      have hBκ : 0 < c (ρ * (1 + κ)) := hc_pos (by nlinarith)
      set t : ℝ := 13 * (S.card : ℝ) * κ
      have ht0 : 0 ≤ t := by dsimp [t]; positivity
      have hth : t ≤ 1 / 2 := by dsimp [t]; nlinarith
      have hexp : c (ρ * (1 + κ)) / c ρ ≤ Real.exp t := by
        rw [← Real.exp_log (div_pos hBκ hBρ), Real.log_div hBκ.ne' hBρ.ne']; exact Real.exp_le_exp.mpr (abs_le.mp hlb).2
      have hpos1t : 0 < 1 - t := by linarith
      have hinv : Real.exp t ≤ (1 - t)⁻¹ := by
        have hprod := mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-t)] : 1 - t ≤ Real.exp (-t)) (Real.exp_pos t).le
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hprod; rw [inv_eq_one_div, le_div_iff₀ hpos1t]; linarith
      have hrat : (1 - t)⁻¹ ≤ 1 + 2 * t := by rw [inv_eq_one_div, div_le_iff₀ hpos1t]; nlinarith
      have hmul : ((BohrSet S (ρ * (1 + κ))).card : ℝ) ≤ (1 + 2 * t) * ((BohrSet S ρ).card : ℝ) :=
        (div_le_iff₀ hBρ).mp (hexp.trans (hinv.trans hrat))
      dsimp [t] at hmul; nlinarith
    · have hmono : ((BohrSet S (ρ * (1 + κ))).card : ℝ) ≤ ((BohrSet S ρ).card : ℝ) := hc_mono (by nlinarith)
      rw [abs_of_nonpos (sub_nonpos.mpr hmono), abs_of_neg hκ0]
      have hsh : ((BohrSet S ρ).card : ℝ) - ((BohrSet S (ρ * (1 - -κ))).card : ℝ) ≤ 13 * (S.card : ℝ) * (-κ) * ((BohrSet S ρ).card : ℝ) :=
        hshrink (-κ) (by linarith) (by rwa [abs_of_neg hκ0] at hκ_small)
      rw [show ρ * (1 - -κ) = ρ * (1 + κ) by ring] at hsh; nlinarith

theorem exists_regular_bohr {P : ℕ} [NeZero P] (S : Finset (ZMod P)) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) :
    ∃ ρ ∈ Set.Icc (ρ₀ / 2) ρ₀, IsRegularBohr S ρ := by
  obtain ⟨ρ, hm, hr, _⟩ := exists_regular_bohr_strong S hρ₀; exact ⟨ρ, hm, hr⟩

/-! ## Smooth Bohr Cutoff Lipschitz Bounds -/

lemma bohrCutoff_lip_of_shrink {P : ℕ} [NeZero P] (S : Finset (ZMod P)) {ρ κ δ : ℝ}
    (hρ : 0 < ρ) (hκ : 0 < κ) (hδ : 0 ≤ δ) (x : ZMod P) {h : ZMod P} (hh : h ∈ BohrSet S δ) :
    |bohrCutoff S ρ κ (x + h) - bohrCutoff S ρ κ x| ≤
      (((BohrSet S (ρ * κ)).card : ℝ) - ((BohrSet S ((ρ * κ) * (1 - δ / (ρ * κ)))).card : ℝ)) /
      ((BohrSet S (ρ * κ)).card : ℝ) := by
  classical
  set B := BohrSet S (ρ * κ); set Bin := BohrSet S ((ρ * κ) * (1 - δ / (ρ * κ))); set Bh := B.image (· + h)
  have hρκ : 0 < ρ * κ := mul_pos hρ hκ; have hBpos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr (bohrSet_card_pos S hρκ.le)
  have hBin_B : Bin ⊆ B := bohrSet_mono S (by rw [show (ρ * κ) * (1 - δ / (ρ * κ)) = ρ * κ - δ by field_simp [hρκ.ne']]; linarith)
  have hBin_Bh : Bin ⊆ Bh := fun z hz => Finset.mem_image.mpr ⟨z - h, by
    have hs := sub_mem_bohrSet hz hh; rwa [show (ρ * κ) * (1 - δ / (ρ * κ)) + δ = ρ * κ by field_simp [hρκ.ne']; ring] at hs, sub_add_cancel z h⟩
  let g : ZMod P → ℝ := fun z => if x + z ∈ BohrSet S ρ then (1 : ℝ) else 0
  have hsum_h : (∑ y ∈ B, if x + h + y ∈ BohrSet S ρ then (1 : ℝ) else 0) = ∑ z ∈ Bh, g z := by
    rw [Finset.sum_image (fun _ _ _ _ e => add_right_cancel e)]
    exact Finset.sum_congr rfl fun y _ => by simp only [g, show x + (y + h) = x + h + y by ring]
  have hsp : ∀ {U}, Bin ⊆ U → ∑ z ∈ U, g z = ∑ z ∈ Bin, g z + ∑ z ∈ U \ Bin, g z := fun hU => by
    rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hU]
  have hdiff : bohrCutoff S ρ κ (x + h) - bohrCutoff S ρ κ x =
      (B.card : ℝ)⁻¹ * ((∑ z ∈ Bh \ Bin, g z) - (∑ z ∈ B \ Bin, g z)) := by
    unfold bohrCutoff; change (B.card : ℝ)⁻¹ * (∑ y ∈ B, if x + h + y ∈ BohrSet S ρ then (1 : ℝ) else 0) - (B.card : ℝ)⁻¹ * (∑ y ∈ B, g y) = _
    rw [hsum_h, hsp hBin_Bh, hsp hBin_B]; ring
  have hbnd : ∀ T : Finset (ZMod P), 0 ≤ ∑ z ∈ T, g z ∧ ∑ z ∈ T, g z ≤ (T.card : ℝ) := fun T =>
    ⟨Finset.sum_nonneg fun _ _ => by dsimp [g]; split_ifs <;> norm_num,
     (Finset.sum_le_sum (f := g) (g := fun _ => (1 : ℝ)) fun _ _ => by dsimp [g]; split_ifs <;> norm_num).trans_eq (by simp)⟩
  have hBh_card : Bh.card = B.card := Finset.card_image_of_injective B (fun _ _ e => add_right_cancel e)
  have hc1 : ((Bh \ Bin).card : ℝ) = (B.card : ℝ) - (Bin.card : ℝ) := by rw [Finset.card_sdiff_of_subset hBin_Bh, hBh_card, Nat.cast_sub (Finset.card_le_card hBin_B)]
  have hc2 : ((B \ Bin).card : ℝ) = (B.card : ℝ) - (Bin.card : ℝ) := by rw [Finset.card_sdiff_of_subset hBin_B, Nat.cast_sub (Finset.card_le_card hBin_B)]
  rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr hBpos), div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left (abs_le.mpr ⟨?_, ?_⟩) (inv_nonneg.mpr hBpos.le) <;>
    linarith [(hbnd (Bh \ Bin)).1, (hbnd (Bh \ Bin)).2, (hbnd (B \ Bin)).1, (hbnd (B \ Bin)).2]

lemma bohrCutoff_lip_of_regular {P : ℕ} [NeZero P] (S : Finset (ZMod P)) {ρ κ ε₀ : ℝ}
    (hρ : 0 < ρ) (hκ : 0 < κ) (hε₀ : 0 ≤ ε₀) (hreg : IsRegularBohr S (ρ * κ))
    (hsmall1 : 100 * (S.card : ℝ) * (ε₀ / κ) ≤ 1) (hsmall2 : ε₀ / κ ≤ 1 / 2)
    (x : ZMod P) {h : ZMod P} (hh : h ∈ BohrSet S (ε₀ * ρ)) :
    |bohrCutoff S ρ κ (x + h) - bohrCutoff S ρ κ x| ≤ 100 * (S.card : ℝ) * (ε₀ / κ) := by
  have hlip := bohrCutoff_lip_of_shrink S hρ hκ (mul_nonneg hε₀ hρ.le) x hh
  rw [show ε₀ * ρ / (ρ * κ) = ε₀ / κ by field_simp [hρ.ne', hκ.ne']] at hlip
  have hsp := hreg.2 (-(ε₀ / κ)) (by rwa [abs_neg, abs_of_nonneg (div_nonneg hε₀ hκ.le)])
    (by rwa [abs_neg, abs_of_nonneg (div_nonneg hε₀ hκ.le)])
  rw [abs_neg, abs_of_nonneg (div_nonneg hε₀ hκ.le), show (ρ * κ) * (1 + -(ε₀ / κ)) = (ρ * κ) * (1 - ε₀ / κ) by ring] at hsp
  exact hlip.trans ((div_le_iff₀ (Nat.cast_pos.mpr (bohrSet_card_pos S (mul_pos hρ hκ).le))).mpr (by linarith [(abs_le.mp hsp).1]))

/-! ## Locally Quadratic Phases and Pointwise L-Infinity 3-Cube Identity -/

def cubeDiff3 {P : ℕ} (φ : ZMod P → ℝ) (x h₁ h₂ h₃ : ZMod P) : ℝ :=
  φ (x + h₁ + h₂ + h₃) - φ (x + h₁ + h₂) - φ (x + h₁ + h₃) - φ (x + h₂ + h₃) + φ (x + h₁) + φ (x + h₂) + φ (x + h₃) - φ x

def IsLocQuad {P : ℕ} [NeZero P] (S : Finset (ZMod P)) (ρ : ℝ) (φ : ZMod P → ℝ) : Prop :=
  ∀ x h₁ h₂ h₃ : ZMod P, (∀ ω₁ ω₂ ω₃ : Bool,
    x + (if ω₁ then h₁ else 0) + (if ω₂ then h₂ else 0) + (if ω₃ then h₃ else 0) ∈ BohrSet S (64 * ρ)) →
    eR (cubeDiff3 φ x h₁ h₂ h₃) = 1

theorem locQuad_cube_approx {P : ℕ} [NeZero P] (S : Finset (ZMod P))
    {ρ ε₀ : ℝ} (hρ : 0 < ρ) (hε₀ : 0 < ε₀)
    (hε₀_le : ε₀ ≤ 1 / (200 * ((S.card : ℝ) + 1)))
    (ψ₀ ψ₁ : ZMod P → ℝ) (φ : ZMod P → ℝ)
    (hψ₀_supp : ∀ x, x ∉ BohrSet S ρ → ψ₀ x = 0)
    (hψ₀_lip : ∀ x h, h ∈ BohrSet S (3 * ε₀ * ρ) →
      |ψ₀ (x + h) - ψ₀ x| ≤ 100 * ((S.card : ℝ) + 1) * ε₀)
    (hψ₁_one : ∀ x, x ∈ BohrSet S (2 * ρ) → ψ₁ x = 1)
    (hφ : IsLocQuad S ρ φ) (x : ZMod P) :
    ‖(ψ₀ x : ℂ) * eR (φ x) -
      ((BohrSet S (ε₀ * ρ)).card : ℂ)⁻¹ ^ 3 *
        ∑ h₁ ∈ BohrSet S (ε₀ * ρ), ∑ h₂ ∈ BohrSet S (ε₀ * ρ), ∑ h₃ ∈ BohrSet S (ε₀ * ρ),
          (ψ₀ (x + h₁ + h₂ + h₃) : ℂ) *
          ((ψ₁ (x + h₁) * ψ₁ (x + h₂) * ψ₁ (x + h₃) *
            ψ₁ (x + h₁ + h₂) * ψ₁ (x + h₁ + h₃) * ψ₁ (x + h₂ + h₃) : ℝ) : ℂ) *
          eR (φ (x + h₁) + φ (x + h₂) + φ (x + h₃)
              - φ (x + h₁ + h₂) - φ (x + h₁ + h₃) - φ (x + h₂ + h₃)
              + φ (x + h₁ + h₂ + h₃))‖
      ≤ 100 * ((S.card : ℝ) + 1) * ε₀ := by
  set L : ℝ := 100 * ((S.card : ℝ) + 1) * ε₀; set H := BohrSet S (ε₀ * ρ)
  let T : ZMod P → ZMod P → ZMod P → ℂ := fun h₁ h₂ h₃ =>
    (ψ₀ (x + h₁ + h₂ + h₃) : ℂ) * ((ψ₁ (x + h₁) * ψ₁ (x + h₂) * ψ₁ (x + h₃) *
      ψ₁ (x + h₁ + h₂) * ψ₁ (x + h₁ + h₃) * ψ₁ (x + h₂ + h₃) : ℝ) : ℂ) *
      eR (φ (x + h₁) + φ (x + h₂) + φ (x + h₃) - φ (x + h₁ + h₂) - φ (x + h₁ + h₃) - φ (x + h₂ + h₃) + φ (x + h₁ + h₂ + h₃))
  let S3 (F : ZMod P → ZMod P → ZMod P → ℂ) : ℂ := ∑ h₁ ∈ H, ∑ h₂ ∈ H, ∑ h₃ ∈ H, F h₁ h₂ h₃
  change ‖(ψ₀ x : ℂ) * eR (φ x) - ((H.card : ℂ)⁻¹ ^ 3) * S3 T‖ ≤ L
  have hε₀_s : ε₀ ≤ 1 / 200 := hε₀_le.trans (one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) S.card]))
  have hHpos : (0 : ℝ) < (H.card : ℝ) := Nat.cast_pos.mpr (bohrSet_card_pos S (mul_pos hε₀ hρ).le)
  have hHne : (H.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (bohrSet_card_pos S (mul_pos hε₀ hρ).le).ne'
  have h3mem : ∀ {h₁ h₂ h₃}, h₁ ∈ H → h₂ ∈ H → h₃ ∈ H → h₁ + h₂ + h₃ ∈ BohrSet S (3 * ε₀ * ρ) := fun a b c => by
    have ha := add_mem_bohrSet (add_mem_bohrSet a b) c; rwa [show ε₀ * ρ + ε₀ * ρ + ε₀ * ρ = 3 * ε₀ * ρ by ring] at ha
  by_cases hx : x ∈ BohrSet S (ρ * (1 + 4 * ε₀))
  · let D : ZMod P → ZMod P → ZMod P → ℂ := fun h₁ h₂ h₃ => (((ψ₀ x - ψ₀ (x + h₁ + h₂ + h₃) : ℝ) : ℂ) * eR (φ x))
    have hterm : ∀ h₁ ∈ H, ∀ h₂ ∈ H, ∀ h₃ ∈ H, T h₁ h₂ h₃ = (ψ₀ (x + h₁ + h₂ + h₃) : ℂ) * eR (φ x) := by
      intro h₁ hh₁ h₂ hh₂ h₃ hh₃
      have h0 : (0 : ZMod P) ∈ H := zero_mem_bohrSet S (mul_pos hε₀ hρ).le
      have hw : ∀ (b : Bool) {v}, v ∈ H → (if b then v else 0) ∈ H := fun b _ hv => by cases b; exact h0; exact hv
      have hvert : ∀ ω₁ ω₂ ω₃ : Bool,
          x + (if ω₁ then h₁ else 0) + (if ω₂ then h₂ else 0) + (if ω₃ then h₃ else 0) ∈ BohrSet S (2 * ρ) := fun ω₁ ω₂ ω₃ => by
        have ha := bohrSet_mono S (ρ₂ := 2 * ρ) (by nlinarith)
          (add_mem_bohrSet hx (h3mem (hw ω₁ hh₁) (hw ω₂ hh₂) (hw ω₃ hh₃)))
        rwa [← add_assoc, ← add_assoc] at ha
      have hcube := hφ x h₁ h₂ h₃ (fun ω₁ ω₂ ω₃ => bohrSet_mono S (by linarith) (hvert ω₁ ω₂ ω₃))
      have heR_eq : eR (φ (x + h₁) + φ (x + h₂) + φ (x + h₃) - φ (x + h₁ + h₂) - φ (x + h₁ + h₃)
          - φ (x + h₂ + h₃) + φ (x + h₁ + h₂ + h₃)) = eR (φ x) := by
        rw [show φ (x + h₁) + φ (x + h₂) + φ (x + h₃) - φ (x + h₁ + h₂) - φ (x + h₁ + h₃) -
            φ (x + h₂ + h₃) + φ (x + h₁ + h₂ + h₃) = φ x + cubeDiff3 φ x h₁ h₂ h₃ by unfold cubeDiff3; ring, eR_add, hcube, mul_one]
      dsimp only [T]
      rw [hψ₁_one _ (by simpa using hvert true false false), hψ₁_one _ (by simpa using hvert false true false),
        hψ₁_one _ (by simpa using hvert false false true), hψ₁_one _ (by simpa using hvert true true false),
        hψ₁_one _ (by simpa using hvert true false true), hψ₁_one _ (by simpa using hvert false true true), heR_eq]
      simp only [mul_one, Complex.ofReal_one]
    have hsum_eq : (ψ₀ x : ℂ) * eR (φ x) - ((H.card : ℂ)⁻¹ ^ 3) * S3 T = ((H.card : ℂ)⁻¹ ^ 3) * S3 D := by
      have hconst : (ψ₀ x : ℂ) * eR (φ x) = ((H.card : ℂ)⁻¹ ^ 3) * S3 (fun _ _ _ => (ψ₀ x : ℂ) * eR (φ x)) := by
        dsimp only [S3]; simp only [Finset.sum_const, nsmul_eq_mul]; field_simp [hHne]
      conv_lhs => rw [hconst]
      rw [← mul_sub]; refine congrArg (((H.card : ℂ)⁻¹ ^ 3) * ·) ?_; dsimp only [S3]
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun h₁ hh₁ => ?_
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun h₂ hh₂ => ?_
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun h₃ hh₃ => ?_
      rw [hterm h₁ hh₁ h₂ hh₂ h₃ hh₃]; dsimp only [D]; rw [Complex.ofReal_sub, sub_mul]
    rw [hsum_eq, norm_mul, norm_pow, norm_inv, Complex.norm_natCast]
    have hnorm : ‖S3 D‖ ≤ (H.card : ℝ) ^ 3 * L := by
      calc ‖S3 D‖ ≤ ∑ h₁ ∈ H, ∑ h₂ ∈ H, ∑ h₃ ∈ H, ‖D h₁ h₂ h₃‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => (norm_sum_le _ _).trans
              (Finset.sum_le_sum fun _ _ => norm_sum_le _ _))
        _ ≤ ∑ _h₁ ∈ H, ∑ _h₂ ∈ H, ∑ _h₃ ∈ H, L := Finset.sum_le_sum fun h₁ hh₁ => Finset.sum_le_sum fun h₂ hh₂ =>
            Finset.sum_le_sum fun h₃ hh₃ => by
              dsimp only [D]; rw [norm_mul, norm_eR, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm,
                show x + h₁ + h₂ + h₃ = x + (h₁ + h₂ + h₃) by ring]
              exact hψ₀_lip x (h₁ + h₂ + h₃) (h3mem hh₁ hh₂ hh₃)
        _ = (H.card : ℝ) ^ 3 * L := by simp_rw [Finset.sum_const, nsmul_eq_mul]; ring
    calc (H.card : ℝ)⁻¹ ^ 3 * ‖S3 D‖ ≤ (H.card : ℝ)⁻¹ ^ 3 * ((H.card : ℝ) ^ 3 * L) :=
          mul_le_mul_of_nonneg_left hnorm (pow_nonneg (inv_nonneg.mpr hHpos.le) 3)
      _ = L := by rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hHpos.ne', one_pow, one_mul]
  · have hψ₀x : ψ₀ x = 0 := hψ₀_supp x fun hxρ => hx (bohrSet_mono S (by nlinarith) hxρ)
    have hsum0 : S3 T = 0 := Finset.sum_eq_zero fun h₁ hh₁ => Finset.sum_eq_zero fun h₂ hh₂ =>
      Finset.sum_eq_zero fun h₃ hh₃ => by
        have hnot : x + h₁ + h₂ + h₃ ∉ BohrSet S ρ := fun hmem => by
          have hx3 := sub_mem_bohrSet hmem (h3mem hh₁ hh₂ hh₃)
          rw [show x + h₁ + h₂ + h₃ - (h₁ + h₂ + h₃) = x by ring] at hx3
          exact hx (bohrSet_mono S (by nlinarith) hx3)
        dsimp only [T]; rw [hψ₀_supp _ hnot]; simp only [Complex.ofReal_zero, zero_mul]
    rw [hψ₀x, hsum0]; simpa using (by dsimp [L]; positivity : 0 ≤ L)

theorem exists_bohrCutoff_for_locQuad {P : ℕ} [NeZero P] (S : Finset (ZMod P)) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ ρ ∈ Set.Icc (r₀ / 2) r₀,
      (∀ x, x ∉ BohrSet S ρ → bohrCutoff S (3 / 5 * ρ) (2 / 3) x = 0) ∧
      (∀ x, x ∈ BohrSet S (2 * ρ) → bohrCutoff S (3 * ρ) (1 / 3) x = 1) ∧
      (∀ {ε₀ : ℝ}, 0 < ε₀ → ε₀ ≤ 1 / (200 * ((S.card : ℝ) + 1)) → ∀ x h, h ∈ BohrSet S (3 * ε₀ * ρ) →
        |bohrCutoff S (3 / 5 * ρ) (2 / 3) (x + h) - bohrCutoff S (3 / 5 * ρ) (2 / 3) x| ≤ 100 * ((S.card : ℝ) + 1) * ε₀) := by
  obtain ⟨ρa, hρa, _, hsh⟩ := exists_regular_bohr_strong S (show 0 < 2 / 5 * r₀ by linarith)
  set ρ : ℝ := 5 / 2 * ρa; have hρp : 0 < ρ := by dsimp [ρ]; linarith [hρa.1]
  refine ⟨ρ, ⟨by dsimp [ρ]; linarith [hρa.1], by dsimp [ρ]; linarith [hρa.2]⟩,
    fun _ hx => bohrCutoff_eq_zero_of_not_mem S (by rwa [show 3 / 5 * ρ * (1 + 2 / 3) = ρ by ring]),
    fun _ hx => bohrCutoff_eq_one_of_mem S (by nlinarith) (by rwa [show 3 * ρ * (1 - 1 / 3) = 2 * ρ by ring]),
    fun {ε₀} hε₀ hε₀_le y h hh => ?_⟩
  have hlip := bohrCutoff_lip_of_shrink S (show 0 < 3 / 5 * ρ by linarith) (show (0 : ℝ) < 2 / 3 by norm_num) (by positivity) y hh
  rw [show 3 * ε₀ * ρ / (3 / 5 * ρ * (2 / 3)) = 15 / 2 * ε₀ by field_simp [hρp.ne']; ring,
    show 3 / 5 * ρ * (2 / 3) = ρa by dsimp [ρ]; ring] at hlip
  have hε₀_s : ε₀ ≤ 1 / 200 := hε₀_le.trans (one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) S.card]))
  have hdiv := (div_le_iff₀ (Nat.cast_pos.mpr (bohrSet_card_pos S (by linarith [hρa.1])))).mpr (hsh (15 / 2 * ε₀) (by linarith) (by linarith))
  nlinarith [hlip.trans hdiv, Nat.cast_nonneg (α := ℝ) S.card]

/-! ## Fourier L1 Complexity -/

def fourierL1 (P : ℕ) [NeZero P] (f : ZMod P → ℂ) : ℝ := ∑ ξ : ZMod P, ‖dft P f ξ‖

lemma fourierL1_nonneg (P : ℕ) [NeZero P] (f : ZMod P → ℂ) : 0 ≤ fourierL1 P f := Finset.sum_nonneg fun _ _ => norm_nonneg _

lemma fourierL1_zero (P : ℕ) [NeZero P] : fourierL1 P 0 = 0 := by simp [fourierL1, dft]

lemma fourierL1_add_le (P : ℕ) [NeZero P] (f g : ZMod P → ℂ) : fourierL1 P (f + g) ≤ fourierL1 P f + fourierL1 P g := by
  unfold fourierL1; rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun ξ _ => by
    rw [show dft P (f + g) ξ = dft P f ξ + dft P g ξ by unfold dft; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]]
    exact norm_add_le _ _

lemma norm_le_fourierL1 (P : ℕ) [NeZero P] (f : ZMod P → ℂ) (x : ZMod P) : ‖f x‖ ≤ fourierL1 P f := by
  rw [fourier_inversion P f x]
  exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ => by rw [norm_mul, norm_eP, mul_one])

theorem fourierL1_mul_le (P : ℕ) [NeZero P] (f g : ZMod P → ℂ) :
    fourierL1 P (f * g) ≤ fourierL1 P f * fourierL1 P g := by
  unfold fourierL1
  calc ∑ ξ : ZMod P, ‖dft P (f * g) ξ‖
      ≤ ∑ ξ : ZMod P, ∑ η : ZMod P, ‖dft P f η‖ * ‖dft P g (ξ - η)‖ :=
        Finset.sum_le_sum fun ξ _ => by rw [dft_mul]; exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ => norm_mul _ _)
    _ = ∑ η : ZMod P, ‖dft P f η‖ * ∑ ξ : ZMod P, ‖dft P g (ξ - η)‖ := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => by rw [← Finset.mul_sum]
    _ = (∑ η : ZMod P, ‖dft P f η‖) * ∑ ζ : ZMod P, ‖dft P g ζ‖ := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun η _ => congrArg (‖dft P f η‖ * ·) (sum_sub_right_zmod (fun ζ => ‖dft P g ζ‖) η)

def intervalInd (P : ℕ) [NeZero P] (a b : ℕ) (x : ZMod P) : ℂ := if a ≤ x.val ∧ x.val ≤ b then 1 else 0

theorem fourierL1_interval_le {P : ℕ} [NeZero P] (hP : 2 ≤ P) (a b : ℕ) :
    fourierL1 P (intervalInd P a b) ≤ 4 * Real.log (P : ℝ) := by
  have hPR : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (NeZero.pos P)
  have hlog2 : Real.log 2 ≤ Real.log (P : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hP)
  have h2le : (2 : ℝ) ≤ 3 * Real.log 2 := by
    have hlog := Real.log_le_log (Real.exp_pos 2) (show Real.exp 2 ≤ (2 : ℝ) ^ 3 by
      rw [show Real.exp 2 = Real.exp 1 * Real.exp 1 by rw [← Real.exp_add]; norm_num]
      nlinarith [lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < 2.72), Real.exp_pos 1])
    rw [Real.log_exp, Real.log_pow] at hlog; simpa using hlog
  suffices hmain : fourierL1 P (intervalInd P a b) ≤ 2 + Real.log (P : ℝ) by linarith
  by_cases hemp : b < a ∨ P ≤ a
  · have hf0 : intervalInd P a b = 0 := by ext x; unfold intervalInd; have := ZMod.val_lt x; simp [show ¬ (a ≤ x.val ∧ x.val ≤ b) by omega]
    rw [hf0, fourierL1_zero]; linarith [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ P) : (1 : ℝ) ≤ (P : ℝ))]
  · push Not at hemp
    set L : ℕ := min b (P - 1) - a + 1
    have hdft_eq : ∀ ξ : ZMod P, dft P (intervalInd P a b) ξ = (P : ℂ)⁻¹ * eP P (-ξ * (a : ZMod P)) * ∑ j ∈ Finset.range L, (eP P (-ξ)) ^ j := fun ξ => by
      unfold dft; rw [mul_assoc]; refine congrArg ((P : ℂ)⁻¹ * ·) ?_
      rw [Finset.sum_congr rfl fun x _ => (by unfold intervalInd; split_ifs <;> simp : intervalInd P a b x * eP P (-ξ * x) = if a ≤ x.val ∧ x.val ≤ b then eP P (-ξ * x) else 0),
        ← Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_nbij (fun x : ZMod P => x.val - a)
        (fun x hx => Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hx).2; have := ZMod.val_lt x; omega))
        (fun x hx y hy hEq => by dsimp only at hEq; have := (Finset.mem_filter.mp hx).2; have := (Finset.mem_filter.mp hy).2; exact ZMod.val_injective P (by omega))
        (fun j hj => by
          have hjP : a + j < P := by have := Finset.mem_range.mp hj; omega
          exact ⟨((a + j : ℕ) : ZMod P), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [ZMod.val_natCast_of_lt hjP]; have := Finset.mem_range.mp hj; omega⟩,
            by dsimp only; rw [ZMod.val_natCast_of_lt hjP]; omega⟩)
        (fun x hx => by
          have := (Finset.mem_filter.mp hx).2
          conv_lhs => rw [← ZMod.natCast_zmod_val x, show x.val = a + (x.val - a) by omega]
          rw [Nat.cast_add, mul_add, eP_add]; exact congrArg (eP P (-ξ * ↑a) * ·) (by rw [mul_comm, eP_nat_mul]))
    have h0 : ‖dft P (intervalInd P a b) 0‖ ≤ 1 := by
      rw [hdft_eq 0]; simp only [neg_zero, zero_mul, eP_zero, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, norm_mul, norm_inv, Complex.norm_natCast]
      rw [inv_mul_le_iff₀ hPR, mul_one]; exact_mod_cast (by omega : L ≤ P)
    have htd_eq : ∀ ξ : ZMod P, (P : ℝ) * torusDist ((ξ.val : ℝ) / (P : ℝ)) = if 2 * ξ.val ≤ P then (ξ.val : ℝ) else ((P - ξ.val : ℕ) : ℝ) := fun ξ => by
      have hxvP : ξ.val < P := ZMod.val_lt ξ
      split_ifs with hle
      · have h2 : (2 : ℝ) * (ξ.val : ℝ) ≤ (P : ℝ) := by exact_mod_cast hle
        rw [torusDist_of_nonneg_of_le_half (by positivity) ((div_le_iff₀ hPR).mpr (by linarith))]; field_simp [hPR.ne']
      · have h2 : (P : ℝ) ≤ (2 : ℝ) * (ξ.val : ℝ) := by exact_mod_cast (Nat.lt_of_not_ge hle).le
        rw [torusDist_of_half_le_of_le_one ((le_div_iff₀ hPR).mpr (by linarith)) ((div_le_one hPR).mpr (by exact_mod_cast hxvP.le)), Nat.cast_sub hxvP.le]
        field_simp [hPR.ne']
    have hnz : ∀ ξ : ZMod P, ξ ≠ 0 → ‖dft P (intervalInd P a b) ξ‖ ≤ 1 / (2 * ((P : ℝ) * torusDist ((ξ.val : ℝ) / (P : ℝ)))) := fun ξ hξ => by
      have hne1 : eP P (-ξ) ≠ 1 := fun h1 => hξ (neg_eq_zero.mp ((eP_eq_one_iff P (-ξ)).mp h1))
      rw [hdft_eq ξ, geom_sum_eq hne1 L, norm_mul, norm_mul, norm_inv, Complex.norm_natCast, norm_eP, mul_one, norm_div]
      set d : ℝ := torusDist ((ξ.val : ℝ) / (P : ℝ))
      have hd_pos : 0 < d := pos_of_mul_pos_right (by
        rw [htd_eq ξ]; have := Nat.pos_of_ne_zero fun h0 => hξ ((ZMod.val_eq_zero ξ).mp h0); have := ZMod.val_lt ξ
        split_ifs <;> exact Nat.cast_pos.mpr (by omega)) hPR.le
      have hden : 4 * d ≤ ‖eP P (-ξ) - 1‖ := by
        rw [show eP P (-ξ) - 1 = -(eP P (-ξ) * (eP P ξ - 1)) by rw [mul_sub, ← eP_add, neg_add_cancel, eP_zero]; ring, norm_neg, norm_mul, norm_eP, one_mul]
        exact four_mul_torusDist_le_norm_eR_sub_one _
      have hnum : ‖(eP P (-ξ)) ^ L - 1‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_pow, norm_eP, one_pow, norm_one]; norm_num)
      have hdiv := div_le_div₀ (by norm_num) hnum (mul_pos (by norm_num) hd_pos) hden
      calc (P : ℝ)⁻¹ * _ ≤ (P : ℝ)⁻¹ * (2 / (4 * d)) := mul_le_mul_of_nonneg_left hdiv (inv_nonneg.mpr hPR.le)
        _ = 1 / (2 * ((P : ℝ) * d)) := by field_simp [hPR.ne', hd_pos.ne']; ring
    set E := (Finset.univ : Finset (ZMod P)).erase 0; set S1 := E.filter (fun ξ => 2 * ξ.val ≤ P); set S2 := E.filter (fun ξ => ¬ 2 * ξ.val ≤ P)
    have hsplit : fourierL1 P (intervalInd P a b) = ‖dft P (intervalInd P a b) 0‖ + (∑ ξ ∈ S1, ‖dft P (intervalInd P a b) ξ‖ + ∑ ξ ∈ S2, ‖dft P (intervalInd P a b) ξ‖) := by
      unfold fourierL1; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod P)), ← Finset.sum_filter_add_sum_filter_not E (fun ξ => 2 * ξ.val ≤ P)]
    have hsub : ∀ (T : Finset (ZMod P)) (g : ZMod P → ℕ), Set.InjOn g (T : Set (ZMod P)) → (∀ ξ ∈ T, g ξ ∈ Finset.Icc 1 (P / 2)) →
        (∀ ξ ∈ T, (P : ℝ) * torusDist ((ξ.val : ℝ) / (P : ℝ)) = (g ξ : ℝ)) → (∀ ξ ∈ T, ξ ≠ 0) →
        ∑ ξ ∈ T, ‖dft P (intervalInd P a b) ξ‖ ≤ ∑ k ∈ Finset.Icc 1 (P / 2), 1 / (2 * (k : ℝ)) := fun T g hi hm ht hn =>
      (Finset.sum_le_sum fun ξ hξ => by have h := hnz ξ (hn ξ hξ); rwa [ht ξ hξ] at h).trans <|
        (Finset.sum_image (f := fun k : ℕ => 1 / (2 * (k : ℝ))) (fun _ hx _ hy e => hi hx hy e)).symm.trans_le <|
          Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => by rcases Finset.mem_image.mp hk with ⟨ξ, hξ, rfl⟩; exact hm ξ hξ) (fun _ _ _ => by positivity)
    have hS1 := hsub S1 (fun ξ => ξ.val) (fun _ _ _ _ h => ZMod.val_injective P h)
      (fun ξ hξ => Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero fun h0 => (Finset.mem_erase.mp (Finset.mem_filter.mp hξ).1).1 ((ZMod.val_eq_zero ξ).mp h0), by have := (Finset.mem_filter.mp hξ).2; omega⟩)
      (fun ξ hξ => by rw [htd_eq ξ]; simp only [(Finset.mem_filter.mp hξ).2, ↓reduceIte]) (fun ξ hξ => (Finset.mem_erase.mp (Finset.mem_filter.mp hξ).1).1)
    have hS2 := hsub S2 (fun ξ => P - ξ.val)
      (fun x _ y _ hxy => by dsimp only at hxy; have := ZMod.val_lt x; have := ZMod.val_lt y; exact ZMod.val_injective P (by omega))
      (fun ξ hξ => by have := Nat.lt_of_not_ge (Finset.mem_filter.mp hξ).2; have := ZMod.val_lt ξ; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun ξ hξ => by rw [htd_eq ξ, ite_eq_right_iff.mpr fun h => ((Finset.mem_filter.mp hξ).2 h).elim]) (fun ξ hξ => (Finset.mem_erase.mp (Finset.mem_filter.mp hξ).1).1)
    have hharm : ∑ k ∈ Finset.Icc 1 (P / 2), (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (P : ℝ) :=
      (sum_inv_le_one_add_log (by omega : 1 ≤ P / 2)).trans (by linarith [Real.log_le_log (Nat.cast_pos.mpr (by omega : 0 < P / 2)) (by exact_mod_cast Nat.div_le_self P 2 : ((P / 2 : ℕ) : ℝ) ≤ (P : ℝ))])
    have hsum2 : ∑ k ∈ Finset.Icc 1 (P / 2), 1 / (2 * (k : ℝ)) + ∑ k ∈ Finset.Icc 1 (P / 2), 1 / (2 * (k : ℝ)) = ∑ k ∈ Finset.Icc 1 (P / 2), (1 : ℝ) / (k : ℝ) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    linarith

private lemma dft_finset_ind {P : ℕ} [NeZero P] (T : Finset (ZMod P)) (ξ : ZMod P) :
    dft P (fun x => if x ∈ T then (1 : ℂ) else 0) ξ = (P : ℂ)⁻¹ * ∑ z ∈ T, eP P (-ξ * z) := by
  unfold dft; refine congrArg ((P : ℂ)⁻¹ * ·) ?_
  have hf : Finset.univ.filter (fun z : ZMod P => z ∈ T) = T := by ext z; simp
  rw [Finset.sum_congr rfl fun z _ => (by split_ifs <;> simp : (if z ∈ T then (1 : ℂ) else 0) * eP P (-ξ * z) = if z ∈ T then eP P (-ξ * z) else 0), ← Finset.sum_filter, hf]

private lemma parseval_finset_ind {P : ℕ} [NeZero P] (T : Finset (ZMod P)) :
    ∑ ξ : ZMod P, ‖dft P (fun x => if x ∈ T then (1 : ℂ) else 0) ξ‖ ^ 2 = (P : ℝ)⁻¹ * (T.card : ℝ) := by
  rw [parseval]; refine congrArg ((P : ℝ)⁻¹ * ·) ?_
  have hf : Finset.univ.filter (fun x : ZMod P => x ∈ T) = T := by ext x; simp
  rw [Finset.sum_congr rfl fun x _ => (by split_ifs <;> simp : ‖if x ∈ T then (1 : ℂ) else 0‖ ^ 2 = if x ∈ T then (1 : ℝ) else 0), ← Finset.sum_filter, hf]; simp

theorem fourierL1_bohrCutoff_le_sqrt {P : ℕ} [NeZero P] (S : Finset (ZMod P))
    {ρ κ : ℝ} (hρ : 0 < ρ) (hκ : 0 < κ) :
    fourierL1 P (fun x => (bohrCutoff S ρ κ x : ℂ)) ≤ Real.sqrt (((BohrSet S ρ).card : ℝ) / ((BohrSet S (ρ * κ)).card : ℝ)) := by
  set A := BohrSet S ρ; set B := BohrSet S (ρ * κ)
  let iA : ZMod P → ℂ := fun x => if x ∈ A then 1 else 0; let iB : ZMod P → ℂ := fun x => if x ∈ B then 1 else 0
  have hP : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (NeZero.pos P); have hPc : (P : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne P)
  have hB : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr (bohrSet_card_pos S (mul_pos hρ hκ).le)
  have hBc : (B.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (bohrSet_card_pos S (mul_pos hρ hκ).le).ne'
  have hcast : ∀ x : ZMod P, (bohrCutoff S ρ κ x : ℂ) = (B.card : ℂ)⁻¹ * ∑ y ∈ B, if x + y ∈ A then (1 : ℂ) else 0 := fun x => by
    unfold bohrCutoff; push_cast; exact congrArg ((B.card : ℂ)⁻¹ * ·) (Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp)
  have hdft_eq : ∀ ξ : ZMod P, dft P (fun x => (bohrCutoff S ρ κ x : ℂ)) ξ = ((P : ℂ) / (B.card : ℂ)) * dft P iA ξ * starRingEnd ℂ (dft P iB ξ) := fun ξ => by
    have hsB : starRingEnd ℂ (dft P iB ξ) = (P : ℂ)⁻¹ * ∑ y ∈ B, eP P (ξ * y) := by
      rw [dft_finset_ind, map_mul, map_inv₀, Complex.conj_natCast, map_sum]
      exact congrArg ((P : ℂ)⁻¹ * ·) (Finset.sum_congr rfl fun _ _ => by rw [star_eP, neg_mul, neg_neg])
    rw [dft_finset_ind, hsB]; unfold dft
    have hswap : ∑ x : ZMod P, (bohrCutoff S ρ κ x : ℂ) * eP P (-ξ * x) = (B.card : ℂ)⁻¹ * ((∑ z ∈ A, eP P (-ξ * z)) * ∑ y ∈ B, eP P (ξ * y)) := by
      rw [Finset.sum_congr rfl fun x _ => by rw [hcast x, mul_assoc, Finset.sum_mul], ← Finset.mul_sum]
      refine congrArg ((B.card : ℂ)⁻¹ * ·) ?_; rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => ?_
      have hcomp : ∑ x : ZMod P, (if x + y ∈ A then (1 : ℂ) else 0) * eP P (-ξ * x) = ∑ z : ZMod P, (if z ∈ A then (1 : ℂ) else 0) * eP P (-ξ * (z - y)) := by
        rw [← sum_add_right_zmod (fun z => (if z ∈ A then (1 : ℂ) else 0) * eP P (-ξ * (z - y))) y]
        exact Finset.sum_congr rfl fun _ _ => by simp only [add_sub_cancel_right]
      have hfA : Finset.univ.filter (fun z : ZMod P => z ∈ A) = A := by ext z; simp
      have hre : ∀ z : ZMod P, (if z ∈ A then (1 : ℂ) else 0) * eP P (-ξ * (z - y)) =
          if z ∈ A then eP P (-ξ * z) * eP P (ξ * y) else 0 := fun z => by
        split_ifs
        · rw [one_mul, ← eP_add]; exact congrArg (eP P) (by ring)
        · exact zero_mul _
      rw [hcomp, Finset.sum_mul, Finset.sum_congr rfl fun z _ => hre z, ← Finset.sum_filter, hfA]
    rw [hswap]; field_simp [hPc, hBc]
  have hL1 : fourierL1 P (fun x => (bohrCutoff S ρ κ x : ℂ)) = ((P : ℝ) / (B.card : ℝ)) * ∑ ξ : ZMod P, ‖dft P iA ξ‖ * ‖dft P iB ξ‖ := by
    unfold fourierL1; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun ξ _ => by rw [hdft_eq, norm_mul, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast, starRingEnd_apply, norm_star]; ring
  refine Real.le_sqrt_of_sq_le ?_; rw [hL1, mul_pow]
  calc ((P : ℝ) / (B.card : ℝ)) ^ 2 * (∑ ξ : ZMod P, ‖dft P iA ξ‖ * ‖dft P iB ξ‖) ^ 2
      ≤ ((P : ℝ) / (B.card : ℝ)) ^ 2 * ((∑ ξ : ZMod P, ‖dft P iA ξ‖ ^ 2) * ∑ ξ : ZMod P, ‖dft P iB ξ‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _) (sq_nonneg _)
    _ = (A.card : ℝ) / (B.card : ℝ) := by rw [parseval_finset_ind A, parseval_finset_ind B]; field_simp [hP.ne', hB.ne']

theorem fourierL1_bohrCutoff_le {P : ℕ} [NeZero P] (S : Finset (ZMod P))
    {ρ κ : ℝ} (hρ : 0 < ρ) (hκ₀ : 0 < κ) (hκ₁ : κ ≤ 1) :
    fourierL1 P (fun x => (bohrCutoff S ρ κ x : ℂ)) ≤ (3 / κ) ^ S.card := by
  have hBpos : (0 : ℝ) < ((BohrSet S (ρ * κ)).card : ℝ) := Nat.cast_pos.mpr (bohrSet_card_pos S (mul_pos hρ hκ₀).le)
  have hratio : ((BohrSet S ρ).card : ℝ) / ((BohrSet S (ρ * κ)).card : ℝ) ≤ (3 / κ) ^ S.card :=
    (div_le_iff₀ hBpos).mpr (bohrSet_card_scale_inv S hρ hκ₀ hκ₁)
  have hpow1 : (1 : ℝ) ≤ (3 / κ) ^ S.card := one_le_pow₀ ((one_le_div hκ₀).mpr (by linarith))
  exact (fourierL1_bohrCutoff_le_sqrt S hρ hκ₀).trans (Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩)

end

end MrtTt2018
