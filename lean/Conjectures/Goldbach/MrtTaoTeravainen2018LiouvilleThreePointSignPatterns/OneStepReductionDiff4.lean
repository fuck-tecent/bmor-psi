import Mathlib
import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.OneStepReductionBootstrap

/-!
# Four-Fold Locally Quadratic Differencing (Leng Lemma 6.1) and 4-Variable Exponential Sums

Pure Mathlib module proving:
- `locQuad_fourfold_diff_bilinear` (Leng Lemma 6.1 for any bilinear map
  `h_map u v = W * u * v + c_u * u + c_v * v + c_0`),
- `four_var_exp_sum_major_arc`: extracts `∃ 1 ≤ q ≤ C / δ^7` with
  `torusDist (q * θ) ≤ C / (δ^22 * U^2 * V^2)` from a large 4-variable exponential sum
  via three applications of `linear_torusDist_bootstrap`.
-/

namespace MrtTt2018

open Finset

noncomputable section

/-! ## Four-Fold Locally Quadratic Differencing (Leng Lemma 6.1) -/

/-- Alternating sign `(-1)^(ω₁ + ω₂ + η₁ + η₂)` for a 4-cube vertex. -/
def sign4 (ω₁ ω₂ η₁ η₂ : Bool) : ℝ :=
  if xor ω₁ (xor ω₂ (xor η₁ η₂)) then -1 else 1

/-- General bilinear map `h_map(u, v) = W u v + c_u u + c_v v + c_0` in `ZMod P`. -/
def bilMap {P : ℕ} (W : ℕ) (c_u c_v c_0 : ZMod P) (u v : ℤ) : ZMod P :=
  (W : ZMod P) * (u : ZMod P) * (v : ZMod P) + c_u * (u : ZMod P) + c_v * (v : ZMod P) + c_0

private lemma eR_zpow_eq {s t : ℝ} (h : eR s = eR t) (k : ℤ) :
    eR ((k : ℝ) * s) = eR ((k : ℝ) * t) := by
  have h1 : eR (s - t) = 1 := by
    rw [sub_eq_add_neg, eR_add, eR_neg, h, mul_inv_cancel₀ (by unfold eR; exact Complex.exp_ne_zero _)]
  obtain ⟨m, hm⟩ := (eR_eq_one_iff _).mp h1
  rw [show (k : ℝ) * s = (k : ℝ) * t + ((k * m : ℤ) : ℝ) by
    push_cast; linear_combination (k : ℝ) * hm, eR_add_int]

set_option maxHeartbeats 600000 in
/-- Leng Lemma 6.1: the 4-fold difference of a locally quadratic phase `φ (· - t)` composed
with `bilMap W c_u c_v c_0` along steps `(u₁ a, u₂ a)` and `(v₁ b, v₂ b)` equals
`eR (2 * u₁ * u₂ * v₁ * v₂ * quadBracket φ (W * a * b) (W * a * b))` whenever all 16
vertices lie in `BohrSet S (2 * ρ)` and multiples up to `max |uᵢ| * max |vⱼ|` of `W a b`
stay in `BohrSet S ρ`. -/
theorem locQuad_fourfold_diff_bilinear {P : ℕ} [NeZero P] {S : Finset (ZMod P)} {ρ : ℝ}
    (hρ : 0 < ρ) {φ : ZMod P → ℝ} (hφ : IsLocQuad S ρ φ) (t : ZMod P)
    (W a b : ℕ) (c_u c_v c_0 : ZMod P) (u v u₁ u₂ v₁ v₂ : ℤ)
    (h16 : ∀ ω₁ ω₂ η₁ η₂ : Bool,
      bilMap W c_u c_v c_0
        (u + (if ω₁ then u₁ * (a : ℤ) else 0) + (if ω₂ then u₂ * (a : ℤ) else 0))
        (v + (if η₁ then v₁ * (b : ℤ) else 0) + (if η₂ then v₂ * (b : ℤ) else 0)) - t ∈
      BohrSet S (2 * ρ))
    (hab_stay : ∀ s : ℕ, s ≤ max u₁.natAbs u₂.natAbs * max v₁.natAbs v₂.natAbs →
      (s : ZMod P) * ((W * a * b : ℕ) : ZMod P) ∈ BohrSet S ρ) :
    eR (∑ ω₁ : Bool, ∑ ω₂ : Bool, ∑ η₁ : Bool, ∑ η₂ : Bool,
        sign4 ω₁ ω₂ η₁ η₂ *
          φ (bilMap W c_u c_v c_0
            (u + (if ω₁ then u₁ * (a : ℤ) else 0) + (if ω₂ then u₂ * (a : ℤ) else 0))
            (v + (if η₁ then v₁ * (b : ℤ) else 0) + (if η₂ then v₂ * (b : ℤ) else 0)) - t)) =
      eR (2 * (u₁ : ℝ) * (u₂ : ℝ) * (v₁ : ℝ) * (v₂ : ℝ) *
          quadBracket φ ((W * a * b : ℕ) : ZMod P) ((W * a * b : ℕ) : ZMod P)) := by
  set ab : ZMod P := ((W * a * b : ℕ) : ZMod P)
  let x : Bool → Bool → Bool → Bool → ZMod P := fun ω₁ ω₂ η₁ η₂ =>
    bilMap W c_u c_v c_0
      (u + (if ω₁ then u₁ * (a : ℤ) else 0) + (if ω₂ then u₂ * (a : ℤ) else 0))
      (v + (if η₁ then v₁ * (b : ℤ) else 0) + (if η₂ then v₂ * (b : ℤ) else 0)) - t
  -- Step 1: evaluate the inner `(η₁, η₂)` second difference for each `(ω₁, ω₂)`
  let k1 : Bool → Bool → ZMod P := fun ω₁ ω₂ => x ω₁ ω₂ true false - x ω₁ ω₂ false false
  let k2 : Bool → Bool → ZMod P := fun ω₁ ω₂ => x ω₁ ω₂ false true - x ω₁ ω₂ false false
  have hk_inner : ∀ ω₁ ω₂ : Bool,
      eR (φ (x ω₁ ω₂ true true) - φ (x ω₁ ω₂ true false) - φ (x ω₁ ω₂ false true) + φ (x ω₁ ω₂ false false)) =
        eR (quadBracket φ (k1 ω₁ ω₂) (k2 ω₁ ω₂)) := by
    intro ω₁ ω₂
    have hn : x ω₁ ω₂ false false ∈ BohrSet S (20 * ρ) :=
      bohrSet_mono S (by linarith) (h16 ω₁ ω₂ false false)
    have h1m : k1 ω₁ ω₂ ∈ BohrSet S (20 * ρ) :=
      bohrSet_mono S (by linarith) (sub_mem_bohrSet (h16 ω₁ ω₂ true false) (h16 ω₁ ω₂ false false))
    have h2m : k2 ω₁ ω₂ ∈ BohrSet S (20 * ρ) :=
      bohrSet_mono S (by linarith) (sub_mem_bohrSet (h16 ω₁ ω₂ false true) (h16 ω₁ ω₂ false false))
    have ha1 : x ω₁ ω₂ false false + k1 ω₁ ω₂ = x ω₁ ω₂ true false := by dsimp [k1]; ring
    have ha2 : x ω₁ ω₂ false false + k2 ω₁ ω₂ = x ω₁ ω₂ false true := by dsimp [k2]; ring
    have ha12 : x ω₁ ω₂ false false + k1 ω₁ ω₂ + k2 ω₁ ω₂ = x ω₁ ω₂ true true := by
      dsimp only [k1, k2, x, bilMap]; cases ω₁ <;> cases ω₂ <;> simp <;> ring
    have hsd := eR_second_diff_eq_quadBracket hρ hφ hn h1m h2m
    rwa [ha12, ha1, ha2] at hsd
  -- Step 2: expand `k1 ω₁ ω₂` and `k2 ω₁ ω₂` linearly in `(ω₁, ω₂)`
  set A₀ : ZMod P := k1 false false
  set B₀ : ZMod P := k2 false false
  set A₁ : ZMod P := ((u₁ * v₁ : ℤ) : ZMod P) * ab
  set A₂ : ZMod P := ((u₂ * v₁ : ℤ) : ZMod P) * ab
  set B₁ : ZMod P := ((u₁ * v₂ : ℤ) : ZMod P) * ab
  set B₂ : ZMod P := ((u₂ * v₂ : ℤ) : ZMod P) * ab
  have hA₀ : A₀ ∈ BohrSet S (4 * ρ) := by
    have h := sub_mem_bohrSet (h16 false false true false) (h16 false false false false)
    rwa [show 2 * ρ + 2 * ρ = 4 * ρ by ring] at h
  have hB₀ : B₀ ∈ BohrSet S (4 * ρ) := by
    have h := sub_mem_bohrSet (h16 false false false true) (h16 false false false false)
    rwa [show 2 * ρ + 2 * ρ = 4 * ρ by ring] at h
  have hstay_uv : ∀ (uu vv : ℤ), uu.natAbs ≤ max u₁.natAbs u₂.natAbs →
      vv.natAbs ≤ max v₁.natAbs v₂.natAbs →
      ∀ s : ℕ, s ≤ (uu * vv).natAbs → (s : ZMod P) * ab ∈ BohrSet S ρ := by
    intro uu vv huu hvv s hs
    have hmul : (uu * vv).natAbs ≤ max u₁.natAbs u₂.natAbs * max v₁.natAbs v₂.natAbs := by
      rw [Int.natAbs_mul]; exact Nat.mul_le_mul huu hvv
    exact hab_stay s (hs.trans hmul)
  have hmem_uv : ∀ (uu vv : ℤ), uu.natAbs ≤ max u₁.natAbs u₂.natAbs →
      vv.natAbs ≤ max v₁.natAbs v₂.natAbs → ((uu * vv : ℤ) : ZMod P) * ab ∈ BohrSet S ρ := by
    intro uu vv huu hvv
    rcases Int.natAbs_eq (uu * vv) with h1 | h1
    · have hc : ((uu * vv : ℤ) : ZMod P) = (((uu * vv).natAbs : ℕ) : ZMod P) := by
        have := congrArg (fun z : ℤ => (z : ZMod P)) h1; simpa using this
      rw [hc]; exact hstay_uv uu vv huu hvv _ le_rfl
    · have hc : ((uu * vv : ℤ) : ZMod P) = -(((uu * vv).natAbs : ℕ) : ZMod P) := by
        have := congrArg (fun z : ℤ => (z : ZMod P)) h1; simpa using this
      rw [hc, neg_mul]; exact neg_mem_bohrSet (hstay_uv uu vv huu hvv _ le_rfl)
  have hA₁ : A₁ ∈ BohrSet S ρ := hmem_uv u₁ v₁ (le_max_left _ _) (le_max_left _ _)
  have hA₂ : A₂ ∈ BohrSet S ρ := hmem_uv u₂ v₁ (le_max_right _ _) (le_max_left _ _)
  have hB₁ : B₁ ∈ BohrSet S ρ := hmem_uv u₁ v₂ (le_max_left _ _) (le_max_right _ _)
  have hB₂ : B₂ ∈ BohrSet S ρ := hmem_uv u₂ v₂ (le_max_right _ _) (le_max_right _ _)
  have hk1_eq : ∀ ω₁ ω₂ : Bool,
      k1 ω₁ ω₂ = A₀ + (if ω₁ then A₁ else 0) + (if ω₂ then A₂ else 0) := by
    intro ω₁ ω₂; dsimp only [k1, A₀, A₁, A₂, x, bilMap, ab]
    cases ω₁ <;> cases ω₂ <;> simp <;> push_cast <;> ring
  have hk2_eq : ∀ ω₁ ω₂ : Bool,
      k2 ω₁ ω₂ = B₀ + (if ω₁ then B₁ else 0) + (if ω₂ then B₂ else 0) := by
    intro ω₁ ω₂; dsimp only [k2, B₀, B₁, B₂, x, bilMap, ab]
    cases ω₁ <;> cases ω₂ <;> simp <;> push_cast <;> ring
  have h0m : (0 : ZMod P) ∈ BohrSet S ρ := zero_mem_bohrSet S hρ.le
  have hexp_br : ∀ ω₁ ω₂ : Bool,
      eR (quadBracket φ (k1 ω₁ ω₂) (k2 ω₁ ω₂)) =
        eR (quadBracket φ A₀ B₀ +
          (if ω₁ then quadBracket φ A₀ B₁ + quadBracket φ A₁ B₀ + quadBracket φ A₁ B₁ else 0) +
          (if ω₂ then quadBracket φ A₀ B₂ + quadBracket φ A₂ B₀ + quadBracket φ A₂ B₂ else 0) +
          (if ω₁ && ω₂ then quadBracket φ A₁ B₂ + quadBracket φ A₂ B₁ else 0)) := by
    intro ω₁ ω₂
    rw [hk1_eq ω₁ ω₂, hk2_eq ω₁ ω₂]
    set X₁ : ZMod P := if ω₁ then A₁ else 0
    set X₂ : ZMod P := if ω₂ then A₂ else 0
    set Y₁ : ZMod P := if ω₁ then B₁ else 0
    set Y₂ : ZMod P := if ω₂ then B₂ else 0
    have hX₁ : X₁ ∈ BohrSet S ρ := by dsimp [X₁]; cases ω₁; exact h0m; exact hA₁
    have hX₂ : X₂ ∈ BohrSet S ρ := by dsimp [X₂]; cases ω₂; exact h0m; exact hA₂
    have hY₁ : Y₁ ∈ BohrSet S ρ := by dsimp [Y₁]; cases ω₁; exact h0m; exact hB₁
    have hY₂ : Y₂ ∈ BohrSet S ρ := by dsimp [Y₂]; cases ω₂; exact h0m; exact hB₂
    have hA₀X₁ : A₀ + X₁ ∈ BohrSet S (20 * ρ) := bohrSet_mono S (by linarith) (add_mem_bohrSet hA₀ hX₁)
    have hB₀Y₁ : B₀ + Y₁ ∈ BohrSet S (20 * ρ) := bohrSet_mono S (by linarith) (add_mem_bohrSet hB₀ hY₁)
    have hBY : B₀ + Y₁ + Y₂ ∈ BohrSet S (20 * ρ) :=
      bohrSet_mono S (by linarith) (add_mem_bohrSet (add_mem_bohrSet hB₀ hY₁) hY₂)
    have hA₀20 : A₀ ∈ BohrSet S (20 * ρ) := bohrSet_mono S (by linarith) hA₀
    have hB₀20 : B₀ ∈ BohrSet S (20 * ρ) := bohrSet_mono S (by linarith) hB₀
    have hX₁20 : X₁ ∈ BohrSet S (20 * ρ) := bohrSet_mono S (by linarith) hX₁
    have hX₂20 : X₂ ∈ BohrSet S (20 * ρ) := bohrSet_mono S (by linarith) hX₂
    have hY₁20 : Y₁ ∈ BohrSet S (20 * ρ) := bohrSet_mono S (by linarith) hY₁
    have hY₂20 : Y₂ ∈ BohrSet S (20 * ρ) := bohrSet_mono S (by linarith) hY₂
    rw [eR_quadBracket_add_left hρ hφ hA₀X₁ hX₂20 hBY,
      eR_quadBracket_add_left hρ hφ hA₀20 hX₁20 hBY,
      eR_quadBracket_add_right hρ hφ hA₀20 hB₀Y₁ hY₂20,
      eR_quadBracket_add_right hρ hφ hA₀20 hB₀20 hY₁20,
      eR_quadBracket_add_right hρ hφ hX₁20 hB₀Y₁ hY₂20,
      eR_quadBracket_add_right hρ hφ hX₁20 hB₀20 hY₁20,
      eR_quadBracket_add_right hρ hφ hX₂20 hB₀Y₁ hY₂20,
      eR_quadBracket_add_right hρ hφ hX₂20 hB₀20 hY₁20]
    simp only [← eR_add]
    congr 1; dsimp only [X₁, X₂, Y₁, Y₂]
    cases ω₁ <;> cases ω₂ <;> simp [quadBracket_zero_left, quadBracket_zero_right] <;> ring
  -- Step 3: take the alternating sum over `(ω₁, ω₂)` and pull out the integer scalars
  have hsum_eq : ∑ ω₁ : Bool, ∑ ω₂ : Bool, ∑ η₁ : Bool, ∑ η₂ : Bool,
        sign4 ω₁ ω₂ η₁ η₂ * φ (x ω₁ ω₂ η₁ η₂) =
      (φ (x true true true true) - φ (x true true true false) - φ (x true true false true) + φ (x true true false false)) -
      (φ (x true false true true) - φ (x true false true false) - φ (x true false false true) + φ (x true false false false)) -
      (φ (x false true true true) - φ (x false true true false) - φ (x false true false true) + φ (x false true false false)) +
      (φ (x false false true true) - φ (x false false true false) - φ (x false false false true) + φ (x false false false false)) := by
    simp [sign4]; ring
  change eR (∑ ω₁ : Bool, ∑ ω₂ : Bool, ∑ η₁ : Bool, ∑ η₂ : Bool, sign4 ω₁ ω₂ η₁ η₂ * φ (x ω₁ ω₂ η₁ η₂)) = _
  rw [hsum_eq, sub_eq_add_neg, sub_eq_add_neg, eR_add, eR_add, eR_add, eR_neg, eR_neg,
    hk_inner true true, hk_inner true false, hk_inner false true, hk_inner false false,
    hexp_br true true, hexp_br true false, hexp_br false true, hexp_br false false,
    ← eR_neg, ← eR_neg, ← eR_add, ← eR_add, ← eR_add]
  have hcancel :
      (quadBracket φ A₀ B₀ + (quadBracket φ A₀ B₁ + quadBracket φ A₁ B₀ + quadBracket φ A₁ B₁) +
        (quadBracket φ A₀ B₂ + quadBracket φ A₂ B₀ + quadBracket φ A₂ B₂) +
        (quadBracket φ A₁ B₂ + quadBracket φ A₂ B₁)) +
      -(quadBracket φ A₀ B₀ + (quadBracket φ A₀ B₁ + quadBracket φ A₁ B₀ + quadBracket φ A₁ B₁) + 0 + 0) +
      -(quadBracket φ A₀ B₀ + 0 + (quadBracket φ A₀ B₂ + quadBracket φ A₂ B₀ + quadBracket φ A₂ B₂) + 0) +
      (quadBracket φ A₀ B₀ + 0 + 0 + 0) =
      quadBracket φ A₁ B₂ + quadBracket φ A₂ B₁ := by ring
  simp only [Bool.and_self, Bool.and_false, Bool.false_and, ↓reduceIte, Bool.false_eq_true]
  rw [hcancel, eR_add]
  have hbr_mul : ∀ (uu₁ vv₁ uu₂ vv₂ : ℤ),
      uu₁.natAbs ≤ max u₁.natAbs u₂.natAbs → vv₁.natAbs ≤ max v₁.natAbs v₂.natAbs →
      uu₂.natAbs ≤ max u₁.natAbs u₂.natAbs → vv₂.natAbs ≤ max v₁.natAbs v₂.natAbs →
      eR (quadBracket φ (((uu₁ * vv₁ : ℤ) : ZMod P) * ab) (((uu₂ * vv₂ : ℤ) : ZMod P) * ab)) =
        eR (((uu₁ * vv₁ : ℤ) : ℝ) * ((uu₂ * vv₂ : ℤ) : ℝ) * quadBracket φ ab ab) := by
    intro uu₁ vv₁ uu₂ vv₂ h1 h2 h3 h4
    have hm1 : ((uu₂ * vv₂ : ℤ) : ZMod P) * ab ∈ BohrSet S (20 * ρ) :=
      bohrSet_mono S (by linarith) (hmem_uv uu₂ vv₂ h3 h4)
    have hst1 : ∀ s : ℕ, s ≤ (uu₁ * vv₁).natAbs → (s : ZMod P) * ab ∈ BohrSet S (20 * ρ) :=
      fun s hs => bohrSet_mono S (by linarith) (hstay_uv uu₁ vv₁ h1 h2 s hs)
    have hst2 : ∀ s : ℕ, s ≤ (uu₂ * vv₂).natAbs → (s : ZMod P) * ab ∈ BohrSet S (20 * ρ) :=
      fun s hs => bohrSet_mono S (by linarith) (hstay_uv uu₂ vv₂ h3 h4 s hs)
    rcases eq_or_ne (uu₁ * vv₁) 0 with hz | hnz
    · simp [hz, quadBracket_zero_left]
    · have hab20 : ab ∈ BohrSet S (20 * ρ) := by
        simpa using hst1 1 (Int.natAbs_pos.mpr hnz)
      rw [eR_quadBracket_int_mul_left hρ hφ hm1 (uu₁ * vv₁) hst1,
        eR_zpow_eq (eR_quadBracket_int_mul_right hρ hφ hab20 (uu₂ * vv₂) hst2) (uu₁ * vv₁)]
      congr 1; ring
  rw [hbr_mul u₁ v₁ u₂ v₂ (le_max_left _ _) (le_max_left _ _) (le_max_right _ _) (le_max_right _ _),
    hbr_mul u₂ v₁ u₁ v₂ (le_max_right _ _) (le_max_left _ _) (le_max_left _ _) (le_max_right _ _),
    ← eR_add]
  congr 1; push_cast; ring

end

end MrtTt2018
