import Mathlib
import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.OneStepReductionBootstrap
import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.OneStepReductionClear
import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.OneStepReductionConv

/-!
# Propagation and Polarization for Locally Quadratic Brackets (Leng Lemmas 7.3-7.4)

Pure Mathlib module proving:
- `quadBracket_add_nat_mul_self` and `quadBracket_polarize_diff`,
- `propagate_locQuad_bohr` (Leng Lemma 7.3: dense diagonal bound → full shrunk Bohr set),
- `polarize_locQuad_bohr` (Leng Lemma 7.4: diagonal bound → bilinear off-diagonal bound),
- `dense_diag_implies_corr_le` (combined Leng 7.3 → 7.4 → 7.5 → Theorem A pipeline).
-/

namespace MrtTt2018

open Finset

noncomputable section

private lemma eR_quadBracket_add_self {P : ℕ} [NeZero P] {S' : Finset (ZMod P)} {ρ : ℝ}
    (hρ : 0 < ρ) {φ : ZMod P → ℝ} (hφ : IsLocQuad S' ρ φ)
    {u v : ZMod P} (hu : u ∈ BohrSet S' (10 * ρ)) (hv : v ∈ BohrSet S' (10 * ρ)) :
    eR (quadBracket φ (u + v) (u + v)) =
      eR (quadBracket φ u u + 2 * quadBracket φ u v + quadBracket φ v v) := by
  have hu20 : u ∈ BohrSet S' (20 * ρ) := bohrSet_mono S' (by linarith) hu
  have hv20 : v ∈ BohrSet S' (20 * ρ) := bohrSet_mono S' (by linarith) hv
  have huv20 : u + v ∈ BohrSet S' (20 * ρ) := by
    have h := add_mem_bohrSet hu hv; rwa [show 10 * ρ + 10 * ρ = 20 * ρ by ring] at h
  rw [eR_quadBracket_add_left hρ hφ hu20 hv20 huv20,
    eR_quadBracket_add_right hρ hφ hu20 hu20 hv20,
    eR_quadBracket_add_right hρ hφ hv20 hu20 hv20,
    quadBracket_comm φ v u, ← eR_add, ← eR_add, ← eR_add]
  congr 1; ring

lemma eR_quadBracket_add_nat_mul_self {P : ℕ} [NeZero P] {S' : Finset (ZMod P)} {ρ : ℝ}
    (hρ : 0 < ρ) {φ : ZMod P → ℝ} (hφ : IsLocQuad S' ρ φ)
    {n₀ a : ZMod P} (hn₀ : n₀ ∈ BohrSet S' (10 * ρ)) {ℓ : ℕ}
    (hstay : ∀ k : ℕ, k ≤ ℓ → (k : ZMod P) * a ∈ BohrSet S' (10 * ρ)) :
    eR (quadBracket φ (n₀ + (ℓ : ZMod P) * a) (n₀ + (ℓ : ZMod P) * a)) =
      eR (quadBracket φ a a * (ℓ : ℝ) ^ 2 + (2 * quadBracket φ n₀ a) * (ℓ : ℝ) +
          quadBracket φ n₀ n₀) := by
  have hℓ10 : (ℓ : ZMod P) * a ∈ BohrSet S' (10 * ρ) := hstay ℓ le_rfl
  have hℓ20 : (ℓ : ZMod P) * a ∈ BohrSet S' (20 * ρ) := bohrSet_mono S' (by linarith) hℓ10
  have hn20 : n₀ ∈ BohrSet S' (20 * ρ) := bohrSet_mono S' (by linarith) hn₀
  have hstay20 : ∀ k : ℕ, k ≤ ℓ → (k : ZMod P) * a ∈ BohrSet S' (20 * ρ) := fun k hk =>
    bohrSet_mono S' (by linarith) (hstay k hk)
  have hpow : ∀ (m : ℕ) (s t : ℝ), eR s = eR t → eR ((m : ℝ) * s) = eR ((m : ℝ) * t) := by
    intro m s t hst
    have h1 : eR (s - t) = 1 := by
      rw [sub_eq_add_neg, eR_add, eR_neg, hst, mul_inv_cancel₀ (by unfold eR; exact Complex.exp_ne_zero _)]
    obtain ⟨k, hk⟩ := (eR_eq_one_iff _).mp h1
    rw [show (m : ℝ) * s = (m : ℝ) * t + (((m : ℤ) * k : ℤ) : ℝ) by
      push_cast; linear_combination (m : ℝ) * hk, eR_add_int]
  have h1 : eR (quadBracket φ n₀ ((ℓ : ZMod P) * a)) = eR ((ℓ : ℝ) * quadBracket φ n₀ a) :=
    eR_quadBracket_nat_mul_right hρ hφ hn20 ℓ hstay20
  have h2 : eR (quadBracket φ ((ℓ : ZMod P) * a) ((ℓ : ZMod P) * a)) =
      eR ((ℓ : ℝ) ^ 2 * quadBracket φ a a) := by
    rcases eq_or_ne ℓ 0 with rfl | hℓ0
    · simp [quadBracket_zero_left]
    · have ha20 : a ∈ BohrSet S' (20 * ρ) := by simpa using hstay20 1 (by omega)
      rw [eR_quadBracket_nat_mul_left hρ hφ hℓ20 ℓ hstay20,
        hpow ℓ _ _ (eR_quadBracket_nat_mul_right hρ hφ ha20 ℓ hstay20)]
      congr 1; ring
  rw [eR_quadBracket_add_self hρ hφ hn₀ hℓ10, eR_add, eR_add, h2,
    show 2 * quadBracket φ n₀ ((ℓ : ZMod P) * a) = ((2 : ℕ) : ℝ) * quadBracket φ n₀ ((ℓ : ZMod P) * a) by norm_num,
    hpow 2 _ _ h1, ← eR_add, ← eR_add]
  congr 1; push_cast; ring

private lemma eR_quadBracket_polarize_diff {P : ℕ} [NeZero P] {S' : Finset (ZMod P)} {ρ : ℝ}
    (hρ : 0 < ρ) {φ : ZMod P → ℝ} (hφ : IsLocQuad S' ρ φ)
    {a b : ZMod P} (ha : a ∈ BohrSet S' (10 * ρ)) {c : ℕ}
    (hstay : ∀ k : ℕ, k ≤ c → (k : ZMod P) * b ∈ BohrSet S' (10 * ρ)) :
    eR (quadBracket φ (a + (c : ZMod P) * b) (a + (c : ZMod P) * b) -
        quadBracket φ (a - (c : ZMod P) * b) (a - (c : ZMod P) * b)) =
      eR (4 * (c : ℝ) * quadBracket φ a b) := by
  have hcb10 : (c : ZMod P) * b ∈ BohrSet S' (10 * ρ) := hstay c le_rfl
  have hcb20 : (c : ZMod P) * b ∈ BohrSet S' (20 * ρ) := bohrSet_mono S' (by linarith) hcb10
  have ha20 : a ∈ BohrSet S' (20 * ρ) := bohrSet_mono S' (by linarith) ha
  have hstay20 : ∀ k : ℕ, k ≤ c → (k : ZMod P) * b ∈ BohrSet S' (20 * ρ) := fun k hk =>
    bohrSet_mono S' (by linarith) (hstay k hk)
  have hp := eR_quadBracket_add_self hρ hφ ha hcb10
  have hm := eR_quadBracket_add_self hρ hφ ha (neg_mem_bohrSet hcb10)
  rw [← sub_eq_add_neg] at hm
  have hneg1 : eR (quadBracket φ a (-((c : ZMod P) * b))) = eR (-quadBracket φ a ((c : ZMod P) * b)) := by
    rw [quadBracket_comm, quadBracket_comm φ a, eR_quadBracket_neg_left hρ hφ hcb20 ha20]
  have hneg2 : eR (quadBracket φ (-((c : ZMod P) * b)) (-((c : ZMod P) * b))) =
      eR (quadBracket φ ((c : ZMod P) * b) ((c : ZMod P) * b)) := by
    rw [eR_quadBracket_neg_left hρ hφ hcb20 (neg_mem_bohrSet hcb20), eR_neg,
      quadBracket_comm, eR_quadBracket_neg_left hρ hφ hcb20 hcb20, eR_neg, inv_inv]
  have hpow : ∀ (m : ℕ) (s t : ℝ), eR s = eR t → eR ((m : ℝ) * s) = eR ((m : ℝ) * t) := by
    intro m s t hst
    have h1 : eR (s - t) = 1 := by
      rw [sub_eq_add_neg, eR_add, eR_neg, hst, mul_inv_cancel₀ (by unfold eR; exact Complex.exp_ne_zero _)]
    obtain ⟨k, hk⟩ := (eR_eq_one_iff _).mp h1
    rw [show (m : ℝ) * s = (m : ℝ) * t + (((m : ℤ) * k : ℤ) : ℝ) by
      push_cast; linear_combination (m : ℝ) * hk, eR_add_int]
  have hm' : eR (quadBracket φ (a - (c : ZMod P) * b) (a - (c : ZMod P) * b)) =
      eR (quadBracket φ a a - 2 * quadBracket φ a ((c : ZMod P) * b) +
          quadBracket φ ((c : ZMod P) * b) ((c : ZMod P) * b)) := by
    rw [hm, eR_add, eR_add,
      show 2 * quadBracket φ a (-((c : ZMod P) * b)) = ((2 : ℕ) : ℝ) * quadBracket φ a (-((c : ZMod P) * b)) by norm_num,
      hpow 2 _ _ hneg1, hneg2, ← eR_add, ← eR_add]
    congr 1; push_cast; ring
  rw [sub_eq_add_neg, eR_add, eR_neg, hp, hm', ← eR_neg, ← eR_add]
  have hdiff : quadBracket φ a a + 2 * quadBracket φ a ((c : ZMod P) * b) +
      quadBracket φ ((c : ZMod P) * b) ((c : ZMod P) * b) +
      -(quadBracket φ a a - 2 * quadBracket φ a ((c : ZMod P) * b) +
        quadBracket φ ((c : ZMod P) * b) ((c : ZMod P) * b)) =
      ((4 : ℕ) : ℝ) * quadBracket φ a ((c : ZMod P) * b) := by push_cast; ring
  rw [hdiff, hpow 4 _ _ (eR_quadBracket_nat_mul_right hρ hφ ha20 c hstay20)]
  congr 1; push_cast; ring

set_option maxHeartbeats 600000 in
/-- Leng Lemma 7.3 (Propagation): propagates a rational diagonal bracket bound from a dense
subset `A ⊆ BohrSet S' r` (with `IsRegularBohr S' r`) to every `a ∈ BohrSet S' (κ_L * r)`. -/
theorem propagate_locQuad_bohr {P : ℕ} [NeZero P] (S' : Finset (ZMod P))
    (h1S : (1 : ZMod P) ∈ S') {ρ : ℝ} (hρ : 0 < ρ) {φ : ZMod P → ℝ} (hφ : IsLocQuad S' ρ φ)
    {r : ℝ} (hr : 0 < r) (hr_le : r ≤ 5 * ρ) (hreg : IsRegularBohr S' r)
    (A : Finset (ZMod P)) (hAB : A ⊆ BohrSet S' r)
    {ε Q₀ Δ_A : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hQ₀ : 1 ≤ Q₀)
    (hAcard : ε * ((BohrSet S' r).card : ℝ) ≤ (A.card : ℝ))
    (hA : ∀ x ∈ A, ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ Q₀ ∧
      torusDist ((q : ℝ) * quadBracket φ x x) ≤ Δ_A)
    (hsmall : 16 * ((⌈16 / (ε / (2 * Q₀))⌉₊ : ℕ) : ℝ) * Δ_A ≤ 1) :
    let α := ε / (2 * Q₀)
    let r₃ := (ε / (400 * (S'.card : ℝ))) * r
    0 < r₃ ∧ r₃ ≤ 4 * ρ ∧
    ∀ a ∈ BohrSet S' r₃,
      ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ 1500000000 * Q₀ / α ^ 5 ∧
        torusDist ((q : ℝ) * quadBracket φ a a) ≤
          (360000000 / (α ^ 4 * r₃ ^ 2)) * (bohrNorm S' a) ^ 2 := by
  classical
  intro α r₃
  have hS1 : 1 ≤ S'.card := Finset.card_pos.mpr ⟨1, h1S⟩
  have hSR : (1 : ℝ) ≤ (S'.card : ℝ) := by exact_mod_cast hS1
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  have hα_le1 : α ≤ 1 := by dsimp only [α]; rw [div_le_one (by linarith)]; linarith
  set κ_L : ℝ := ε / (400 * (S'.card : ℝ))
  have hκL_pos : 0 < κ_L := by dsimp only [κ_L]; positivity
  have hκL_small : 100 * (S'.card : ℝ) * κ_L ≤ ε / 4 := by
    dsimp only [κ_L]; field_simp [(by positivity : (S'.card : ℝ) ≠ 0)]; linarith
  have hκL_half : κ_L ≤ 1 / 2 := by
    have : 100 * (S'.card : ℝ) * κ_L ≤ 1 / 4 := by linarith
    nlinarith
  have hr₃_pos : 0 < r₃ := mul_pos hκL_pos hr
  have hr₃_le : r₃ ≤ 4 * ρ := by
    change κ_L * r ≤ 4 * ρ; nlinarith
  refine ⟨hr₃_pos, hr₃_le, fun a ha => ?_⟩
  by_cases ha0 : a = 0
  · subst ha0
    refine ⟨1, le_rfl, ?_, by simp [quadBracket_zero_left, torusDist_zero, bohrNorm_zero]⟩
    have h1 : (1 : ℝ) ≤ 1500000000 * Q₀ := by linarith
    have hα5 : α ^ 5 ≤ 1 := pow_le_one₀ hα_pos.le hα_le1
    rw [Nat.cast_one, le_div_iff₀ (pow_pos hα_pos 5)]; nlinarith
  · have hna_pos : 0 < bohrNorm S' a :=
      lt_of_lt_of_le (div_pos zero_lt_one (Nat.cast_pos.mpr (NeZero.pos P))) (bohrNorm_pos_of_ne_zero h1S ha0)
    have hna_le : bohrNorm S' a ≤ r₃ := (bohrNorm_le_iff_mem_bohrSet S' hr₃_pos.le a).mpr ha
    set L : ℕ := ⌊r₃ / bohrNorm S' a⌋₊
    have h1_le_ratio : (1 : ℝ) ≤ r₃ / bohrNorm S' a := (one_le_div hna_pos).mpr hna_le
    have hL1 : 1 ≤ L := Nat.le_floor (by simpa using h1_le_ratio)
    have hLR_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL1
    have hL_le : (L : ℝ) ≤ r₃ / bohrNorm S' a := Nat.floor_le (by positivity)
    have hL_ge : r₃ / (2 * bohrNorm S' a) ≤ (L : ℝ) := by
      have hlt := Nat.lt_floor_add_one (r₃ / bohrNorm S' a)
      have hL1R : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
      have hhalf : r₃ / (2 * bohrNorm S' a) = (r₃ / bohrNorm S' a) / 2 := by ring
      linarith
    have hstay_a : ∀ k : ℕ, k ≤ L → (k : ZMod P) * a ∈ BohrSet S' r₃ := by
      intro k hk
      rw [← bohrNorm_le_iff_mem_bohrSet S' hr₃_pos.le]
      have hkR : (k : ℝ) ≤ (L : ℝ) := by exact_mod_cast hk
      calc bohrNorm S' ((k : ZMod P) * a) ≤ (k : ℝ) * bohrNorm S' a := bohrNorm_nat_mul_le S' k a
        _ ≤ (L : ℝ) * bohrNorm S' a := mul_le_mul_of_nonneg_right hkR hna_pos.le
        _ ≤ (r₃ / bohrNorm S' a) * bohrNorm S' a := mul_le_mul_of_nonneg_right hL_le hna_pos.le
        _ = r₃ := div_mul_cancel₀ r₃ hna_pos.ne'
    set B := BohrSet S' r
    set Bin := BohrSet S' (r * (1 - κ_L))
    have hB_pos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr (bohrSet_card_pos S' hr.le)
    have hreg_m := hreg.2 (-κ_L) (by rw [abs_neg, abs_of_pos hκL_pos]; linarith)
      (by rw [abs_neg, abs_of_pos hκL_pos]; exact hκL_half)
    rw [abs_neg, abs_of_pos hκL_pos, show r * (1 + -κ_L) = r * (1 - κ_L) by ring] at hreg_m
    have hshrink : (B.card : ℝ) - (Bin.card : ℝ) ≤ (ε / 4) * (B.card : ℝ) := by
      have h1 : (B.card : ℝ) - (Bin.card : ℝ) ≤ 100 * (S'.card : ℝ) * κ_L * (B.card : ℝ) := by
        linarith [(abs_le.mp hreg_m).1]
      exact h1.trans (mul_le_mul_of_nonneg_right hκL_small hB_pos.le)
    have hAin_card : (3 * ε / 4) * (B.card : ℝ) ≤ ((A ∩ Bin).card : ℝ) := by
      have hsub_sdiff : A \ (A ∩ Bin) ⊆ B \ Bin := fun x hx => by
        rcases Finset.mem_sdiff.mp hx with ⟨hxA, hnot⟩
        exact Finset.mem_sdiff.mpr ⟨hAB hxA, fun hxBin => hnot (Finset.mem_inter.mpr ⟨hxA, hxBin⟩)⟩
      have hBin_sub : Bin ⊆ B := bohrSet_mono S' (by nlinarith)
      have hc1 : A.card ≤ (A ∩ Bin).card + (B \ Bin).card := by
        have h1 := Finset.card_sdiff_add_card_inter A Bin
        have h2 : (A \ (A ∩ Bin)).card = (A \ Bin).card := by
          congr 1; ext x; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
        have h3 := Finset.card_le_card hsub_sdiff
        omega
      have hc2 : ((B \ Bin).card : ℝ) = (B.card : ℝ) - (Bin.card : ℝ) := by
        rw [Finset.card_sdiff_of_subset hBin_sub, Nat.cast_sub (Finset.card_le_card hBin_sub)]
      have hc1R : (A.card : ℝ) ≤ ((A ∩ Bin).card : ℝ) + ((B \ Bin).card : ℝ) := by exact_mod_cast hc1
      linarith
    have hdouble : (3 * ε / 4) * (L : ℝ) * (B.card : ℝ) ≤
        ∑ n ∈ B, (((Icc 1 L).filter (fun ℓ : ℕ => n + (ℓ : ZMod P) * a ∈ A)).card : ℝ) := by
      have hswap : ∑ n ∈ B, (((Icc 1 L).filter (fun ℓ : ℕ => n + (ℓ : ZMod P) * a ∈ A)).card : ℝ) =
          ∑ ℓ ∈ Icc 1 L, ((B.filter (fun n => n + (ℓ : ZMod P) * a ∈ A)).card : ℝ) := by
        have h1 : ∀ n ∈ B, (((Icc 1 L).filter (fun ℓ : ℕ => n + (ℓ : ZMod P) * a ∈ A)).card : ℝ) =
            ∑ ℓ ∈ Icc 1 L, if n + (ℓ : ZMod P) * a ∈ A then (1 : ℝ) else 0 := fun _ _ => by
          rw [← Finset.sum_filter]; simp
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        exact Finset.sum_congr rfl fun ℓ _ => by rw [← Finset.sum_filter]; simp
      rw [hswap]
      have hterm : ∀ ℓ ∈ Icc 1 L, ((A ∩ Bin).card : ℝ) ≤
          ((B.filter (fun n => n + (ℓ : ZMod P) * a ∈ A)).card : ℝ) := by
        intro ℓ hℓ
        have hinj : (A ∩ Bin).card ≤ (B.filter (fun n => n + (ℓ : ZMod P) * a ∈ A)).card :=
          Finset.card_le_card_of_injOn (fun x => x - (ℓ : ZMod P) * a)
            (fun x hx => by
              rcases Finset.mem_inter.mp hx with ⟨hxA, hxBin⟩
              refine Finset.mem_filter.mpr ⟨?_, by rwa [sub_add_cancel]⟩
              have hsub := sub_mem_bohrSet hxBin (hstay_a ℓ (mem_Icc.mp hℓ).2)
              rwa [show r * (1 - κ_L) + r₃ = r by dsimp only [r₃, κ_L]; ring] at hsub)
            (fun _ _ _ _ hEq => sub_left_inj.mp hEq)
        exact_mod_cast hinj
      calc (3 * ε / 4) * (L : ℝ) * (B.card : ℝ)
          = (L : ℝ) * ((3 * ε / 4) * (B.card : ℝ)) := by ring
        _ ≤ (L : ℝ) * ((A ∩ Bin).card : ℝ) := mul_le_mul_of_nonneg_left hAin_card hLR_pos.le
        _ = ∑ _ℓ ∈ Icc 1 L, ((A ∩ Bin).card : ℝ) := by simp
        _ ≤ ∑ ℓ ∈ Icc 1 L, ((B.filter (fun n => n + (ℓ : ZMod P) * a ∈ A)).card : ℝ) :=
            Finset.sum_le_sum hterm
    have hex_n : ∃ n₀ ∈ B, (3 * ε / 4) * (L : ℝ) ≤
        (((Icc 1 L).filter (fun ℓ : ℕ => n₀ + (ℓ : ZMod P) * a ∈ A)).card : ℝ) := by
      by_contra hno; push Not at hno
      have hlt : ∑ n ∈ B, (((Icc 1 L).filter (fun ℓ : ℕ => n + (ℓ : ZMod P) * a ∈ A)).card : ℝ) <
          (3 * ε / 4) * (L : ℝ) * (B.card : ℝ) := by
        calc _ < ∑ _n ∈ B, ((3 * ε / 4) * (L : ℝ)) :=
              Finset.sum_lt_sum_of_nonempty ⟨0, zero_mem_bohrSet S' hr.le⟩ hno
          _ = (B.card : ℝ) * ((3 * ε / 4) * (L : ℝ)) := by simp
          _ = (3 * ε / 4) * (L : ℝ) * (B.card : ℝ) := by ring
      linarith
    obtain ⟨n₀, hn₀B, hn₀_card⟩ := hex_n
    set G₀ : Finset ℕ := (Icc 1 L).filter (fun ℓ : ℕ => n₀ + (ℓ : ZMod P) * a ∈ A)
    let q_of : ℕ → ℕ := fun ℓ =>
      if h : n₀ + (ℓ : ZMod P) * a ∈ A then (hA _ h).choose else 1
    set Q_box : Finset ℕ := Icc 1 ⌊Q₀⌋₊
    have hQbox_ne : Q_box.Nonempty := ⟨1, mem_Icc.mpr ⟨le_rfl, Nat.le_floor (by simpa using hQ₀)⟩⟩
    have hQbox_card : (Q_box.card : ℝ) ≤ Q₀ := by
      rw [Nat.card_Icc, Nat.add_sub_cancel]; exact Nat.floor_le (by linarith)
    have hmaps_q : ∀ ℓ ∈ G₀, q_of ℓ ∈ Q_box := by
      intro ℓ hℓ
      have hm : n₀ + (ℓ : ZMod P) * a ∈ A := (Finset.mem_filter.mp hℓ).2
      have hs := (hA _ hm).choose_spec
      have heq : q_of ℓ = (hA _ hm).choose := by simp [q_of, hm]
      rw [heq]
      exact mem_Icc.mpr ⟨hs.1, Nat.le_floor hs.2.1⟩
    have hex_q : ∃ q₀ ∈ Q_box, α * (L : ℝ) ≤ ((G₀.filter (fun ℓ => q_of ℓ = q₀)).card : ℝ) := by
      by_contra hno; push Not at hno
      have hsum_card : (G₀.card : ℝ) = ∑ q₀ ∈ Q_box, ((G₀.filter (fun ℓ => q_of ℓ = q₀)).card : ℝ) := by
        exact_mod_cast (Finset.card_eq_sum_card_fiberwise hmaps_q)
      have hlt : (G₀.card : ℝ) < (3 * ε / 4) * (L : ℝ) := by
        rw [hsum_card]
        calc _ < ∑ _q₀ ∈ Q_box, (α * (L : ℝ)) := Finset.sum_lt_sum_of_nonempty hQbox_ne hno
          _ = (Q_box.card : ℝ) * (α * (L : ℝ)) := by simp
          _ ≤ Q₀ * (α * (L : ℝ)) := mul_le_mul_of_nonneg_right hQbox_card (by positivity)
          _ = (ε / 2) * (L : ℝ) := by dsimp only [α]; field_simp [(by linarith : Q₀ ≠ 0)]
          _ < (3 * ε / 4) * (L : ℝ) := by nlinarith
      linarith
    obtain ⟨q₀, hq₀_mem, hq₀_card⟩ := hex_q
    have hq₀1 : 1 ≤ q₀ := (mem_Icc.mp hq₀_mem).1
    have hq₀_le : (q₀ : ℝ) ≤ Q₀ := (by exact_mod_cast (mem_Icc.mp hq₀_mem).2 : (q₀ : ℝ) ≤ (⌊Q₀⌋₊ : ℝ)).trans (Nat.floor_le (by linarith))
    set G₁ : Finset ℕ := G₀.filter (fun ℓ => q_of ℓ = q₀)
    have hG₁_sub : G₁ ⊆ Icc 1 L := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    have hG₁_td : ∀ ℓ ∈ G₁,
        torusDist (((q₀ : ℝ) * quadBracket φ a a) * (ℓ : ℝ) ^ 2 +
          ((q₀ : ℝ) * (2 * quadBracket φ n₀ a)) * (ℓ : ℝ) +
          ((q₀ : ℝ) * quadBracket φ n₀ n₀)) ≤ Δ_A := by
      intro ℓ hℓ
      rcases Finset.mem_filter.mp hℓ with ⟨hℓG₀, hqeq⟩
      rcases Finset.mem_filter.mp hℓG₀ with ⟨hℓI, hmemA⟩
      have hs := (hA _ hmemA).choose_spec
      have hq_val : q₀ = (hA _ hmemA).choose := by rw [← hqeq]; simp [q_of, hmemA]
      have hquad := eR_quadBracket_add_nat_mul_self hρ hφ
        (bohrSet_mono S' (by linarith) hn₀B)
        (fun k hk => bohrSet_mono S' (by linarith) (hstay_a k (hk.trans (mem_Icc.mp hℓI).2)))
      have hpow : ∀ (m : ℕ) (s t : ℝ), eR s = eR t → eR ((m : ℝ) * s) = eR ((m : ℝ) * t) := by
        intro m s t hst
        have h1 : eR (s - t) = 1 := by
          rw [sub_eq_add_neg, eR_add, eR_neg, hst, mul_inv_cancel₀ (by unfold eR; exact Complex.exp_ne_zero _)]
        obtain ⟨k, hk⟩ := (eR_eq_one_iff _).mp h1
        rw [show (m : ℝ) * s = (m : ℝ) * t + (((m : ℤ) * k : ℤ) : ℝ) by
          push_cast; linear_combination (m : ℝ) * hk, eR_add_int]
      have heq_eR := hpow q₀ _ _ hquad
      have htd_eq := torusDist_eq_of_eR_eq heq_eR
      rw [show ((q₀ : ℝ) * quadBracket φ a a) * (ℓ : ℝ) ^ 2 +
          ((q₀ : ℝ) * (2 * quadBracket φ n₀ a)) * (ℓ : ℝ) + ((q₀ : ℝ) * quadBracket φ n₀ n₀) =
          (q₀ : ℝ) * (quadBracket φ a a * (ℓ : ℝ) ^ 2 + (2 * quadBracket φ n₀ a) * (ℓ : ℝ) +
            quadBracket φ n₀ n₀) by ring, ← htd_eq, hq_val]
      exact hs.2.2
    obtain ⟨Q₁, hQ₁1, hQ₁_le, hQ₁_td⟩ := quad_torusDist_major_arc hL1 G₁ hG₁_sub hα_pos hα_le1 hq₀_card hsmall hG₁_td
    refine ⟨Q₁ * q₀, by nlinarith, ?_, ?_⟩
    · push_cast
      calc (Q₁ : ℝ) * (q₀ : ℝ) ≤ (1500000000 / α ^ 5) * Q₀ :=
            mul_le_mul hQ₁_le hq₀_le (Nat.cast_nonneg q₀) (by positivity)
        _ = 1500000000 * Q₀ / α ^ 5 := by ring
    · have harg : ((Q₁ * q₀ : ℕ) : ℝ) * quadBracket φ a a = (Q₁ : ℝ) * ((q₀ : ℝ) * quadBracket φ a a) := by
        push_cast; ring
      rw [harg]
      have hLsq : r₃ ^ 2 / (4 * (bohrNorm S' a) ^ 2) ≤ (L : ℝ) ^ 2 := by
        calc r₃ ^ 2 / (4 * (bohrNorm S' a) ^ 2) = (r₃ / (2 * bohrNorm S' a)) ^ 2 := by ring
          _ ≤ (L : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hL_ge 2
      calc torusDist ((Q₁ : ℝ) * ((q₀ : ℝ) * quadBracket φ a a))
          ≤ 90000000 / (α ^ 4 * (L : ℝ) ^ 2) := hQ₁_td
        _ ≤ 90000000 / (α ^ 4 * (r₃ ^ 2 / (4 * (bohrNorm S' a) ^ 2))) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity)
              (mul_le_mul_of_nonneg_left hLsq (by positivity))
        _ = (360000000 / (α ^ 4 * r₃ ^ 2)) * (bohrNorm S' a) ^ 2 := by
            field_simp [hα_pos.ne', hr₃_pos.ne', hna_pos.ne']; ring

set_option maxHeartbeats 600000 in
/-- Leng Lemma 7.4 (Polarization): upgrades a diagonal rational bound on `BohrSet S' r₃`
to an off-diagonal bilinear rational bound on `BohrSet S' r₄`. -/
theorem polarize_locQuad_bohr {P : ℕ} [NeZero P] (S' : Finset (ZMod P))
    (h1S : (1 : ZMod P) ∈ S') {ρ : ℝ} (hρ : 0 < ρ) {φ : ZMod P → ℝ} (hφ : IsLocQuad S' ρ φ)
    {r₃ Q₃ M₃ : ℝ} (hr₃ : 0 < r₃) (hr₃_le : r₃ ≤ 4 * ρ) (hQ₃ : 1 ≤ Q₃) (hM₃ : 0 < M₃)
    (hdiag : ∀ a ∈ BohrSet S' r₃, ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ Q₃ ∧
      torusDist ((q : ℝ) * quadBracket φ a a) ≤ M₃ * (bohrNorm S' a) ^ 2) :
    let α₄ := 1 / Q₃ ^ 2
    let r₄ := min (r₃ / 3) (min (1 / 4) (1 / Real.sqrt (16 * ((⌈16 / α₄⌉₊ : ℕ) : ℝ) * (18 * Q₃ * M₃) + 1)))
    0 < r₄ ∧ r₄ ≤ 20 * ρ ∧ r₄ ≤ 1 / 4 ∧
    ∀ a ∈ BohrSet S' r₄, ∀ b ∈ BohrSet S' r₄,
      ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ 68 * Q₃ ^ 4 ∧
        torusDist ((q : ℝ) * quadBracket φ a b) ≤ (27000 * Q₃ ^ 7 * M₃) * bohrNorm S' a * bohrNorm S' b := by
  classical
  intro α₄ r₄
  have hQ₃_pos : 0 < Q₃ := by linarith
  have hα₄_pos : 0 < α₄ := by dsimp only [α₄]; positivity
  have hα₄_le1 : α₄ ≤ 1 := by
    dsimp only [α₄]; rw [div_le_one (sq_pos_of_pos hQ₃_pos)]; nlinarith
  have hr₄_pos : 0 < r₄ := by
    dsimp only [r₄]; refine lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have hr₄_le_r3 : r₄ ≤ r₃ / 3 := min_le_left _ _
  have hr₄_le_4 : r₄ ≤ 1 / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hr₄_le_sq : r₄ ≤ 1 / Real.sqrt (16 * ((⌈16 / α₄⌉₊ : ℕ) : ℝ) * (18 * Q₃ * M₃) + 1) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hordered : ∀ a ∈ BohrSet S' r₄, ∀ b ∈ BohrSet S' r₄, bohrNorm S' b ≤ bohrNorm S' a →
      ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ 68 * Q₃ ^ 4 ∧
        torusDist ((q : ℝ) * quadBracket φ a b) ≤ (27000 * Q₃ ^ 7 * M₃) * bohrNorm S' a * bohrNorm S' b := by
    intro a ha b hb hba
    by_cases hb0 : b = 0
    · subst hb0
      exact ⟨1, le_rfl, by rw [Nat.cast_one]; nlinarith [one_le_pow₀ (n := 4) hQ₃], by simp [quadBracket_zero_right, torusDist_zero, bohrNorm_zero]⟩
    · have hnb_pos : 0 < bohrNorm S' b :=
        lt_of_lt_of_le (div_pos zero_lt_one (Nat.cast_pos.mpr (NeZero.pos P))) (bohrNorm_pos_of_ne_zero h1S hb0)
      have hna_pos : 0 < bohrNorm S' a := lt_of_lt_of_le hnb_pos hba
      have hna_le : bohrNorm S' a ≤ r₄ := (bohrNorm_le_iff_mem_bohrSet S' hr₄_pos.le a).mpr ha
      set C₀ : ℕ := ⌈bohrNorm S' a / bohrNorm S' b⌉₊
      have hratio_ge1 : (1 : ℝ) ≤ bohrNorm S' a / bohrNorm S' b := (one_le_div hnb_pos).mpr hba
      have hC₀1 : 1 ≤ C₀ := by
        exact_mod_cast (hratio_ge1.trans (Nat.le_ceil _))
      have hC₀_ge : bohrNorm S' a / bohrNorm S' b ≤ (C₀ : ℝ) := Nat.le_ceil _
      have hC₀_le : (C₀ : ℝ) ≤ 2 * (bohrNorm S' a / bohrNorm S' b) := by
        have hlt := Nat.ceil_lt_add_one (show 0 ≤ bohrNorm S' a / bohrNorm S' b by positivity)
        linarith
      have hstay_b : ∀ k : ℕ, k ≤ C₀ → (k : ZMod P) * b ∈ BohrSet S' (2 * bohrNorm S' a) := by
        intro k hk
        rw [← bohrNorm_le_iff_mem_bohrSet S' (by positivity)]
        have hkR : (k : ℝ) ≤ (C₀ : ℝ) := by exact_mod_cast hk
        calc bohrNorm S' ((k : ZMod P) * b) ≤ (k : ℝ) * bohrNorm S' b := bohrNorm_nat_mul_le S' k b
          _ ≤ (C₀ : ℝ) * bohrNorm S' b := mul_le_mul_of_nonneg_right hkR hnb_pos.le
          _ ≤ (2 * (bohrNorm S' a / bohrNorm S' b)) * bohrNorm S' b := mul_le_mul_of_nonneg_right hC₀_le hnb_pos.le
          _ = 2 * bohrNorm S' a := by field_simp [hnb_pos.ne']
      have hpair_c : ∀ c : ℕ, c ≤ C₀ →
          ∃ q_c : ℕ, 1 ≤ q_c ∧ (q_c : ℝ) ≤ Q₃ ^ 2 ∧
            torusDist ((q_c : ℝ) * (4 * (c : ℝ) * quadBracket φ a b)) ≤ 18 * Q₃ * M₃ * (bohrNorm S' a) ^ 2 := by
        intro c hc
        have hcb := hstay_b c hc
        have hplus : a + (c : ZMod P) * b ∈ BohrSet S' (3 * bohrNorm S' a) := by
          have h := add_mem_bohrSet (mem_bohrSet_bohrNorm S' a) hcb
          rwa [show bohrNorm S' a + 2 * bohrNorm S' a = 3 * bohrNorm S' a by ring] at h
        have hminus : a - (c : ZMod P) * b ∈ BohrSet S' (3 * bohrNorm S' a) := by
          have h := sub_mem_bohrSet (mem_bohrSet_bohrNorm S' a) hcb
          rwa [show bohrNorm S' a + 2 * bohrNorm S' a = 3 * bohrNorm S' a by ring] at h
        have h3a_le : 3 * bohrNorm S' a ≤ r₃ := by linarith
        obtain ⟨q₁, hq₁1, hq₁_le, hq₁_td⟩ := hdiag _ (bohrSet_mono S' h3a_le hplus)
        obtain ⟨q₂, hq₂1, hq₂_le, hq₂_td⟩ := hdiag _ (bohrSet_mono S' h3a_le hminus)
        refine ⟨q₁ * q₂, by nlinarith, by push_cast; rw [sq]; exact mul_le_mul hq₁_le hq₂_le (Nat.cast_nonneg q₂) hQ₃_pos.le, ?_⟩
        have hpol := eR_quadBracket_polarize_diff hρ hφ
          (bohrSet_mono S' (by linarith) ha)
          (fun k hk => bohrSet_mono S' (by linarith) (hstay_b k (hk.trans hc)))
        have hpow : ∀ (m : ℕ) (s t : ℝ), eR s = eR t → eR ((m : ℝ) * s) = eR ((m : ℝ) * t) := by
          intro m s t hst
          have h1 : eR (s - t) = 1 := by
            rw [sub_eq_add_neg, eR_add, eR_neg, hst, mul_inv_cancel₀ (by unfold eR; exact Complex.exp_ne_zero _)]
          obtain ⟨k, hk⟩ := (eR_eq_one_iff _).mp h1
          rw [show (m : ℝ) * s = (m : ℝ) * t + (((m : ℤ) * k : ℤ) : ℝ) by
            push_cast; linear_combination (m : ℝ) * hk, eR_add_int]
        rw [← torusDist_eq_of_eR_eq (hpow (q₁ * q₂) _ _ hpol)]
        have hsplit : ((q₁ * q₂ : ℕ) : ℝ) * (quadBracket φ (a + (c : ZMod P) * b) (a + (c : ZMod P) * b) -
            quadBracket φ (a - (c : ZMod P) * b) (a - (c : ZMod P) * b)) =
            (q₂ : ℝ) * ((q₁ : ℝ) * quadBracket φ (a + (c : ZMod P) * b) (a + (c : ZMod P) * b)) +
            -((q₁ : ℝ) * ((q₂ : ℝ) * quadBracket φ (a - (c : ZMod P) * b) (a - (c : ZMod P) * b))) := by
          push_cast; ring
        rw [hsplit]
        have hbp : bohrNorm S' (a + (c : ZMod P) * b) ≤ 3 * bohrNorm S' a :=
          (bohrNorm_le_iff_mem_bohrSet S' (by positivity) _).mpr hplus
        have hbm : bohrNorm S' (a - (c : ZMod P) * b) ≤ 3 * bohrNorm S' a :=
          (bohrNorm_le_iff_mem_bohrSet S' (by positivity) _).mpr hminus
        have ht1 : torusDist ((q₂ : ℝ) * ((q₁ : ℝ) * quadBracket φ (a + (c : ZMod P) * b) (a + (c : ZMod P) * b))) ≤
            9 * Q₃ * M₃ * (bohrNorm S' a) ^ 2 := by
          calc _ ≤ (q₂ : ℝ) * torusDist ((q₁ : ℝ) * quadBracket φ (a + (c : ZMod P) * b) (a + (c : ZMod P) * b)) :=
                torusDist_nat_mul_le q₂ _
            _ ≤ Q₃ * (M₃ * (3 * bohrNorm S' a) ^ 2) :=
                mul_le_mul hq₂_le (hq₁_td.trans (mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (bohrNorm_nonneg _ _) hbp 2) hM₃.le)) (torusDist_nonneg _) hQ₃_pos.le
            _ = 9 * Q₃ * M₃ * (bohrNorm S' a) ^ 2 := by ring
        have ht2 : torusDist ((q₁ : ℝ) * ((q₂ : ℝ) * quadBracket φ (a - (c : ZMod P) * b) (a - (c : ZMod P) * b))) ≤
            9 * Q₃ * M₃ * (bohrNorm S' a) ^ 2 := by
          calc _ ≤ (q₁ : ℝ) * torusDist ((q₂ : ℝ) * quadBracket φ (a - (c : ZMod P) * b) (a - (c : ZMod P) * b)) :=
                torusDist_nat_mul_le q₁ _
            _ ≤ Q₃ * (M₃ * (3 * bohrNorm S' a) ^ 2) :=
                mul_le_mul hq₁_le (hq₂_td.trans (mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (bohrNorm_nonneg _ _) hbm 2) hM₃.le)) (torusDist_nonneg _) hQ₃_pos.le
            _ = 9 * Q₃ * M₃ * (bohrNorm S' a) ^ 2 := by ring
        calc torusDist _ ≤ torusDist ((q₂ : ℝ) * _) + torusDist (-((q₁ : ℝ) * _)) := torusDist_add_le _ _
          _ = torusDist ((q₂ : ℝ) * _) + torusDist ((q₁ : ℝ) * _) := by rw [torusDist_neg]
          _ ≤ 18 * Q₃ * M₃ * (bohrNorm S' a) ^ 2 := by linarith
      by_cases hCbig : 42 / α₄ ^ 2 ≤ (C₀ : ℝ)
      · -- Large aspect ratio: pigeonhole `q_c` and apply `linear_torusDist_bootstrap`
        set Q_box : Finset ℕ := Icc 1 ⌊Q₃ ^ 2⌋₊
        have hQbox_ne : Q_box.Nonempty := ⟨1, mem_Icc.mpr ⟨le_rfl, Nat.le_floor (by rw [Nat.cast_one]; nlinarith)⟩⟩
        have hQbox_card : (Q_box.card : ℝ) ≤ Q₃ ^ 2 := by
          rw [Nat.card_Icc, Nat.add_sub_cancel]; exact Nat.floor_le (by positivity)
        let q_of : ℤ → ℕ := fun c =>
          if h : 1 ≤ c ∧ c ≤ (C₀ : ℤ) then (hpair_c c.toNat (by omega)).choose else 1
        have hmaps : ∀ c ∈ Icc (1 : ℤ) (C₀ : ℤ), q_of c ∈ Q_box := by
          intro c hc; rcases mem_Icc.mp hc with ⟨h1, h2⟩
          have hs := (hpair_c c.toNat (by omega)).choose_spec
          have heq : q_of c = (hpair_c c.toNat (by omega)).choose := by simp [q_of, h1, h2]
          rw [heq]; exact mem_Icc.mpr ⟨hs.1, Nat.le_floor hs.2.1⟩
        have hIcard : ((Icc (1 : ℤ) (C₀ : ℤ)).card : ℝ) = (C₀ : ℝ) := by
          rw [Int.card_Icc]; have : ((C₀ : ℤ) + 1 - 1).toNat = C₀ := by omega
          rw [this]
        have hex_q : ∃ q₀ ∈ Q_box, α₄ * (C₀ : ℝ) ≤
            (((Icc (1 : ℤ) (C₀ : ℤ)).filter (fun c => q_of c = q₀)).card : ℝ) := by
          by_contra hno; push Not at hno
          have hsum_card : (C₀ : ℝ) = ∑ q₀ ∈ Q_box,
              (((Icc (1 : ℤ) (C₀ : ℤ)).filter (fun c => q_of c = q₀)).card : ℝ) := by
            rw [← hIcard]; exact_mod_cast (Finset.card_eq_sum_card_fiberwise hmaps)
          have hlt : (C₀ : ℝ) < (C₀ : ℝ) := by
            conv_lhs => rw [hsum_card]
            calc _ < ∑ _q₀ ∈ Q_box, (α₄ * (C₀ : ℝ)) := Finset.sum_lt_sum_of_nonempty hQbox_ne hno
              _ = (Q_box.card : ℝ) * (α₄ * (C₀ : ℝ)) := by simp
              _ ≤ Q₃ ^ 2 * (α₄ * (C₀ : ℝ)) := mul_le_mul_of_nonneg_right hQbox_card (by positivity)
              _ = (C₀ : ℝ) := by dsimp only [α₄]; field_simp [hQ₃_pos.ne']
          exact lt_irrefl _ hlt
        obtain ⟨q₀, hq₀_mem, hq₀_card⟩ := hex_q
        have hq₀1 : 1 ≤ q₀ := (mem_Icc.mp hq₀_mem).1
        have hq₀_le : (q₀ : ℝ) ≤ Q₃ ^ 2 :=
          (by exact_mod_cast (mem_Icc.mp hq₀_mem).2 : (q₀ : ℝ) ≤ (⌊Q₃ ^ 2⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
        set G : Finset ℤ := (Icc (1 : ℤ) (C₀ : ℤ)).filter (fun c => q_of c = q₀)
        have hsmall4 : 16 * ((⌈16 / α₄⌉₊ : ℕ) : ℝ) * (18 * Q₃ * M₃ * (bohrNorm S' a) ^ 2) ≤ 1 := by
          set K : ℝ := 16 * ((⌈16 / α₄⌉₊ : ℕ) : ℝ) * (18 * Q₃ * M₃)
          have hK_nn : 0 ≤ K := by positivity
          have hr₄sq : r₄ ^ 2 ≤ 1 / (K + 1) := by
            calc r₄ ^ 2 ≤ (1 / Real.sqrt (K + 1)) ^ 2 := pow_le_pow_left₀ hr₄_pos.le hr₄_le_sq 2
              _ = 1 / (K + 1) := by rw [div_pow, one_pow, Real.sq_sqrt (by linarith)]
          have hnasq : (bohrNorm S' a) ^ 2 ≤ 1 / (K + 1) :=
            (pow_le_pow_left₀ (bohrNorm_nonneg _ _) hna_le 2).trans hr₄sq
          rw [show 16 * ((⌈16 / α₄⌉₊ : ℕ) : ℝ) * (18 * Q₃ * M₃ * (bohrNorm S' a) ^ 2) =
              K * (bohrNorm S' a) ^ 2 by dsimp only [K]; ring]
          calc K * (bohrNorm S' a) ^ 2 ≤ K * (1 / (K + 1)) := mul_le_mul_of_nonneg_left hnasq hK_nn
            _ = K / (K + 1) := by ring
            _ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        have hG_td : ∀ c ∈ G, torusDist ((c : ℝ) * (4 * (q₀ : ℝ) * quadBracket φ a b) + 0) ≤
            18 * Q₃ * M₃ * (bohrNorm S' a) ^ 2 := by
          intro c hc
          rcases Finset.mem_filter.mp hc with ⟨hcI, hqeq⟩
          rcases mem_Icc.mp hcI with ⟨h1, h2⟩
          have hc_le : c.toNat ≤ C₀ := by omega
          have hs := (hpair_c c.toNat hc_le).choose_spec
          have hq_val : q₀ = (hpair_c c.toNat hc_le).choose := by rw [← hqeq]; simp [q_of, h1, h2]
          have hc_cast : (c.toNat : ℝ) = (c : ℝ) := by
            have hz : (c.toNat : ℤ) = c := Int.toNat_of_nonneg (by omega)
            exact_mod_cast hz
          have harg : (c : ℝ) * (4 * (q₀ : ℝ) * quadBracket φ a b) + 0 =
              (((hpair_c c.toNat hc_le).choose : ℕ) : ℝ) * (4 * (c.toNat : ℝ) * quadBracket φ a b) := by
            rw [hq_val, ← hc_cast]; ring
          rw [harg]; exact hs.2.2
        obtain ⟨j, hj1, hj_le, hboot⟩ := linear_torusDist_bootstrap (by omega : (1 : ℤ) ≤ (C₀ : ℤ))
          G (Finset.filter_subset _ _) hα₄_pos hα₄_le1 (by positivity)
          (hIcard.symm ▸ hq₀_card) hsmall4 (hIcard.symm ▸ hCbig) hG_td
        rw [hIcard] at hboot
        refine ⟨4 * j * q₀, by nlinarith, ?_, ?_⟩
        · push_cast
          have hj_Q : (j : ℝ) ≤ 17 * Q₃ ^ 2 := by
            refine hj_le.trans_eq ?_; dsimp only [α₄]; field_simp [hQ₃_pos.ne']
          calc 4 * (j : ℝ) * (q₀ : ℝ) ≤ 4 * (17 * Q₃ ^ 2) * Q₃ ^ 2 := by
                have := mul_le_mul hj_Q hq₀_le (Nat.cast_nonneg q₀) (by positivity)
                linarith
            _ = 68 * Q₃ ^ 4 := by ring
        · have harg : ((4 * j * q₀ : ℕ) : ℝ) * quadBracket φ a b =
              (j : ℝ) * (4 * (q₀ : ℝ) * quadBracket φ a b) := by push_cast; ring
          rw [harg]
          calc torusDist ((j : ℝ) * (4 * (q₀ : ℝ) * quadBracket φ a b))
              ≤ 1500 * (18 * Q₃ * M₃ * (bohrNorm S' a) ^ 2) / (α₄ ^ 3 * (C₀ : ℝ)) := hboot
            _ ≤ 1500 * (18 * Q₃ * M₃ * (bohrNorm S' a) ^ 2) / (α₄ ^ 3 * (bohrNorm S' a / bohrNorm S' b)) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity)
                  (mul_le_mul_of_nonneg_left hC₀_ge (by positivity))
            _ = (27000 * Q₃ ^ 7 * M₃) * bohrNorm S' a * bohrNorm S' b := by
                dsimp only [α₄]; field_simp [hQ₃_pos.ne', hna_pos.ne', hnb_pos.ne']; ring
      · -- Small aspect ratio: `c = 1` already suffices!
        push Not at hCbig
        obtain ⟨q₁, hq₁1, hq₁_le, hq₁_td⟩ := hpair_c 1 hC₀1
        have hba_lt : bohrNorm S' a ≤ 42 * Q₃ ^ 4 * bohrNorm S' b := by
          have h1 : bohrNorm S' a / bohrNorm S' b ≤ 42 * Q₃ ^ 4 := by
            have h2 : 42 / α₄ ^ 2 = 42 * Q₃ ^ 4 := by dsimp only [α₄]; field_simp [hQ₃_pos.ne']
            linarith
          exact (div_le_iff₀ hnb_pos).mp h1
        refine ⟨4 * q₁, by omega, ?_, ?_⟩
        · push_cast
          have hQ2_4 : Q₃ ^ 2 ≤ Q₃ ^ 4 := pow_le_pow_right₀ hQ₃ (by norm_num)
          linarith
        · have harg : ((4 * q₁ : ℕ) : ℝ) * quadBracket φ a b =
              (q₁ : ℝ) * (4 * ((1 : ℕ) : ℝ) * quadBracket φ a b) := by push_cast; ring
          rw [harg]
          calc torusDist ((q₁ : ℝ) * (4 * ((1 : ℕ) : ℝ) * quadBracket φ a b))
              ≤ 18 * Q₃ * M₃ * (bohrNorm S' a) ^ 2 := hq₁_td
            _ = (18 * Q₃ * M₃ * bohrNorm S' a) * bohrNorm S' a := by ring
            _ ≤ (18 * Q₃ * M₃ * bohrNorm S' a) * (42 * Q₃ ^ 4 * bohrNorm S' b) :=
                mul_le_mul_of_nonneg_left hba_lt (by positivity)
            _ = (756 * Q₃ ^ 5 * M₃) * bohrNorm S' a * bohrNorm S' b := by ring
            _ ≤ (27000 * Q₃ ^ 7 * M₃) * bohrNorm S' a * bohrNorm S' b := by
                have hQ5_7 : Q₃ ^ 5 ≤ Q₃ ^ 7 := pow_le_pow_right₀ hQ₃ (by norm_num)
                have hcoeff : 756 * Q₃ ^ 5 * M₃ ≤ 27000 * Q₃ ^ 7 * M₃ :=
                  mul_le_mul_of_nonneg_right (by linarith [pow_nonneg hQ₃_pos.le 5]) hM₃.le
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hcoeff (bohrNorm_nonneg _ _)) (bohrNorm_nonneg _ _)
  refine ⟨hr₄_pos, by linarith, hr₄_le_4, fun a ha b hb => ?_⟩
  rcases le_total (bohrNorm S' b) (bohrNorm S' a) with hle | hle
  · exact hordered a ha b hb hle
  · obtain ⟨q, hq1, hq_le, htd⟩ := hordered b hb a ha hle
    refine ⟨q, hq1, hq_le, ?_⟩
    rw [quadBracket_comm φ a b]
    exact htd.trans_eq (by ring)

end

end MrtTt2018
