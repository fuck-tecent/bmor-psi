import Conjectures.Goldbach.Maynard2025UniformApAndPascadiSmooth5over8.SparseBilinearGenCoreA

/-!
Layer 4 (Part 5a): Core `U₀`-scaled bilinear-difference weights, Lorentz peak integral,
diagonal bound, and single-pair `costAt` bound at `q = c * u * v` (`scale = 1`).
-/

noncomputable section

namespace PascadiTwf.Bilinear

open Finset Filter MeasureTheory Set FourierTransform Real
open scoped UpperHalfPlane ComplexConjugate BigOperators ContDiff Topology

open Goldbach.Dyadic2k.HighModulus
open Goldbach.Dyadic2k.HighModulus.BilateralLocal
open Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
open Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson.Window
open PascadiTwf.Exc
open PascadiTwf.Sparse
open PascadiTwf.Weighted
open PascadiTwf.Watt

/-! ### 1. `U₀`-scaled weights, Lorentz peak integral, and packet bound (`scale = 1`) -/

private theorem card_cong_Icc_U_le_kb {B K_B : ℝ} {U₀ v : ℕ}
    (hU₀ : 1 ≤ U₀) (hv : U₀ ≤ v) (hKB : 1 ≤ K_B) (hB : B ≤ K_B * (U₀ : ℝ)) (h₀ : ℕ) :
    (((Finset.Icc 1 ⌊2 * B⌋₊).filter (fun h => h ≡ h₀ [MOD v])).card : ℝ) ≤ 2 * K_B + 1 := by
  have hvpos : 0 < v := Nat.lt_of_lt_of_le Nat.zero_lt_one (hU₀.trans hv)
  have hvR_pos : (0 : ℝ) < (v : ℝ) := Nat.cast_pos.mpr hvpos
  let F := (Finset.Icc 1 ⌊2 * B⌋₊).filter (fun h => h ≡ h₀ [MOD v])
  have hinj : Set.InjOn (fun h : ℕ => h / v) (F : Set ℕ) := by
    intro a ha b hb hab
    dsimp only at hab
    have hma : a % v = h₀ % v := (Finset.mem_filter.mp ha).2
    have hmb : b % v = h₀ % v := (Finset.mem_filter.mp hb).2
    rw [← Nat.div_add_mod' a v, ← Nat.div_add_mod' b v, hab, hma, hmb]
  have hsub : F.image (fun h : ℕ => h / v) ⊆ Finset.range (⌊2 * K_B⌋₊ + 1) := by
    intro q hq
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hq
    have hle : h ≤ ⌊2 * B⌋₊ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hh).1).2
    have hR : (h : ℝ) ≤ 2 * K_B * (v : ℝ) := by
      have hvR : (U₀ : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv
      have hB_nn : 0 ≤ 2 * B := by
        have hpos : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hh).1).1
        by_contra hlt; push Not at hlt
        have hfl0 : ⌊2 * B⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
        have h1 : 1 ≤ h := (Finset.mem_Icc.mp (Finset.mem_filter.mp hh).1).1
        omega
      have h1 : (h : ℝ) ≤ 2 * B := (Nat.cast_le.mpr hle).trans (Nat.floor_le hB_nn)
      calc (h : ℝ) ≤ 2 * B := h1
        _ ≤ 2 * (K_B * (U₀ : ℝ)) := by linarith
        _ ≤ 2 * (K_B * (v : ℝ)) := by gcongr
        _ = 2 * K_B * (v : ℝ) := by ring
    have hqR : ((h / v : ℕ) : ℝ) ≤ 2 * K_B := by
      have h1 : ((h / v : ℕ) : ℝ) ≤ (h : ℝ) / (v : ℝ) := Nat.cast_div_le
      exact h1.trans ((div_le_iff₀ hvR_pos).mpr hR)
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hqR))
  have hcard : F.card ≤ ⌊2 * K_B⌋₊ + 1 := by
    calc
      F.card = (F.image (fun h : ℕ => h / v)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range (⌊2 * K_B⌋₊ + 1)).card := Finset.card_le_card hsub
      _ = ⌊2 * K_B⌋₊ + 1 := Finset.card_range _
  have hfl : (⌊2 * K_B⌋₊ : ℝ) ≤ 2 * K_B := Nat.floor_le (by linarith)
  have hcast : (F.card : ℝ) ≤ (⌊2 * K_B⌋₊ : ℝ) + 1 := by exact_mod_cast hcard
  linarith

private theorem card_v_dvd_U_le_kb {U₀ m h₁ h₂ : ℕ} {B K_B : ℝ}
    (hB1 : 1 ≤ B) (hKB : 1 ≤ K_B) (hB2 : B ≤ K_B * (U₀ : ℝ)) (hh₁_lo : B / 2 ≤ (h₁ : ℝ)) :
    (((Finset.Icc U₀ (4 * U₀)).filter (fun v => h₁ ∣ m + v * h₂)).card : ℝ) ≤
      (8 + K_B) * ((U₀ : ℝ) / B) * (Nat.gcd h₁ h₂ : ℝ) := by
  have hBpos : 0 < B := by linarith
  have hh₁_pos : 0 < h₁ := by
    have : (0 : ℝ) < (h₁ : ℝ) := by linarith
    exact_mod_cast this
  set g : ℕ := Nat.gcd h₁ h₂
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left h₂ hh₁_pos
  set h₁' : ℕ := h₁ / g
  set h₂' : ℕ := h₂ / g
  have hh₁'_pos : 0 < h₁' := Nat.div_pos (Nat.le_of_dvd hh₁_pos (Nat.gcd_dvd_left h₁ h₂)) hg_pos
  have hcop : h₁'.Coprime h₂' := Nat.coprime_div_gcd_div_gcd hg_pos
  have hh₁_eq : h₁' * g = h₁ := Nat.div_mul_cancel (Nat.gcd_dvd_left h₁ h₂)
  have hh₂_eq : h₂' * g = h₂ := Nat.div_mul_cancel (Nat.gcd_dvd_right h₁ h₂)
  let V := (Finset.Icc U₀ (4 * U₀)).filter (fun v => h₁ ∣ m + v * h₂)
  change (V.card : ℝ) ≤ _
  rcases V.eq_empty_or_nonempty with hempty | ⟨v₀, hv₀⟩
  · rw [hempty, Finset.card_empty, Nat.cast_zero]; positivity
  have hmod (v : ℕ) (hv : v ∈ V) : v ≡ v₀ [MOD h₁'] := by
    have hd1 : h₁ ∣ m + v * h₂ := (Finset.mem_filter.mp hv).2
    have hd0 : h₁ ∣ m + v₀ * h₂ := (Finset.mem_filter.mp hv₀).2
    have hdZ : (h₁ : ℤ) ∣ ((v₀ : ℤ) - (v : ℤ)) * (h₂ : ℤ) := by
      have h1 : (h₁ : ℤ) ∣ (m : ℤ) + (v : ℤ) * (h₂ : ℤ) := by exact_mod_cast hd1
      have h0 : (h₁ : ℤ) ∣ (m : ℤ) + (v₀ : ℤ) * (h₂ : ℤ) := by exact_mod_cast hd0
      have hsub := dvd_sub h0 h1
      convert hsub using 1; ring
    have hdZ' : (h₁' : ℤ) ∣ ((v₀ : ℤ) - (v : ℤ)) * (h₂' : ℤ) := by
      rw [← hh₁_eq, ← hh₂_eq] at hdZ; push_cast at hdZ
      have hgZ : (g : ℤ) ≠ 0 := by exact_mod_cast hg_pos.ne'
      obtain ⟨k, hk⟩ := hdZ
      refine ⟨k, mul_left_cancel₀ hgZ (by linarith)⟩
    exact Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr (hcop.isCoprime.dvd_of_dvd_mul_right hdZ'))
  have hinj : Set.InjOn (fun v : ℕ => v / h₁') (V : Set ℕ) := by
    intro a ha b hb hab
    dsimp only at hab
    rw [← Nat.div_add_mod' a h₁', ← Nat.div_add_mod' b h₁', hab, hmod a ha, hmod b hb]
  have hsub : V.image (fun v : ℕ => v / h₁') ⊆ Finset.range (4 * U₀ / h₁' + 1) := by
    intro q hq
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hq
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (Finset.mem_Icc.mp (Finset.mem_filter.mp hv).1).2))
  have hcard : V.card ≤ 4 * U₀ / h₁' + 1 := by
    calc
      V.card = (V.image (fun v : ℕ => v / h₁')).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range (4 * U₀ / h₁' + 1)).card := Finset.card_le_card hsub
      _ = 4 * U₀ / h₁' + 1 := Finset.card_range _
  have hcardR : (V.card : ℝ) ≤ 4 * (U₀ : ℝ) / (h₁' : ℝ) + 1 := by
    have hc : (V.card : ℝ) ≤ ((4 * U₀ / h₁' : ℕ) : ℝ) + 1 := by exact_mod_cast hcard
    have hdiv : ((4 * U₀ / h₁' : ℕ) : ℝ) ≤ 4 * (U₀ : ℝ) / (h₁' : ℝ) := by
      simpa using (Nat.cast_div_le (m := 4 * U₀) (n := h₁') (α := ℝ))
    linarith
  have hh₁'_ge : B / (2 * (g : ℝ)) ≤ (h₁' : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have heq : (h₁' : ℝ) * (g : ℝ) = (h₁ : ℝ) := by exact_mod_cast hh₁_eq
    linarith
  have hterm1 : 4 * (U₀ : ℝ) / (h₁' : ℝ) ≤ 8 * ((U₀ : ℝ) / B) * (g : ℝ) := by
    have h1 := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ 4 * (U₀ : ℝ)) (by positivity) hh₁'_ge
    refine h1.trans_eq ?_
    field_simp [hBpos.ne', (show (g : ℝ) ≠ 0 by exact_mod_cast hg_pos.ne')]; ring
  have hterm2 : (1 : ℝ) ≤ K_B * ((U₀ : ℝ) / B) * (g : ℝ) := by
    have hg1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg_pos
    have hUB : (1 : ℝ) ≤ K_B * (U₀ : ℝ) / B := (one_le_div hBpos).mpr hB2
    calc
      (1 : ℝ) = 1 * 1 := by ring
      _ ≤ (K_B * (U₀ : ℝ) / B) * (g : ℝ) := mul_le_mul hUB hg1 (by norm_num) (by positivity)
      _ = K_B * ((U₀ : ℝ) / B) * (g : ℝ) := by ring
  linarith

private theorem sum_gcd_Icc_U_le (M : ℕ) (hM : 1 ≤ M) :
    (∑ h₁ ∈ Finset.Icc 1 M, ∑ h₂ ∈ Finset.Icc 1 M, (Nat.gcd h₁ h₂ : ℝ)) ≤
      (M : ℝ) ^ 2 * (1 + Real.log (M : ℝ)) := by
  have hle :
      (∑ h₁ ∈ Finset.Icc 1 M, ∑ h₂ ∈ Finset.Icc 1 M, (Nat.gcd h₁ h₂ : ℝ)) ≤
        ∑ g ∈ Finset.Icc 1 M, (g : ℝ) * (((Finset.Icc 1 M).filter (fun h => g ∣ h)).card : ℝ) ^ 2 := by
    have hpt (h₁ h₂ : ℕ) (hh₁ : h₁ ∈ Finset.Icc 1 M) (_ : h₂ ∈ Finset.Icc 1 M) :
        (Nat.gcd h₁ h₂ : ℝ) ≤ ∑ g ∈ Finset.Icc 1 M, if g ∣ h₁ ∧ g ∣ h₂ then (g : ℝ) else 0 := by
      have hg_pos : 0 < Nat.gcd h₁ h₂ := Nat.gcd_pos_of_pos_left h₂ (Finset.mem_Icc.mp hh₁).1
      have hg_le : Nat.gcd h₁ h₂ ≤ M :=
        (Nat.le_of_dvd (Finset.mem_Icc.mp hh₁).1 (Nat.gcd_dvd_left h₁ h₂)).trans (Finset.mem_Icc.mp hh₁).2
      have h1 := Finset.single_le_sum (f := fun g : ℕ => if g ∣ h₁ ∧ g ∣ h₂ then (g : ℝ) else 0)
        (fun _ _ => by split_ifs <;> positivity) (Finset.mem_Icc.mpr ⟨hg_pos, hg_le⟩)
      rwa [ite_eq_left ⟨Nat.gcd_dvd_left h₁ h₂, Nat.gcd_dvd_right h₁ h₂⟩] at h1
    refine (Finset.sum_le_sum fun h₁ hh₁ => Finset.sum_le_sum fun h₂ hh₂ => hpt h₁ h₂ hh₁ hh₂).trans_eq ?_
    have hswap (g : ℕ) :
        (∑ h₁ ∈ Finset.Icc 1 M, ∑ h₂ ∈ Finset.Icc 1 M, if g ∣ h₁ ∧ g ∣ h₂ then (g : ℝ) else 0) =
          (g : ℝ) * (((Finset.Icc 1 M).filter (fun h => g ∣ h)).card : ℝ) ^ 2 := by
      have h1 :
          (∑ h₁ ∈ Finset.Icc 1 M, ∑ h₂ ∈ Finset.Icc 1 M, if g ∣ h₁ ∧ g ∣ h₂ then (g : ℝ) else 0) =
            ∑ h₁ ∈ Finset.Icc 1 M,
              (if g ∣ h₁ then (g : ℝ) * (((Finset.Icc 1 M).filter (fun h => g ∣ h)).card : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun h₁ _ => ?_
        by_cases h : g ∣ h₁
        · simp [h, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_comm]
        · simp [h]
      rw [h1, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]; ring
    calc
      (∑ h₁ ∈ Finset.Icc 1 M, ∑ h₂ ∈ Finset.Icc 1 M, ∑ g ∈ Finset.Icc 1 M, if g ∣ h₁ ∧ g ∣ h₂ then (g : ℝ) else 0)
          = ∑ h₁ ∈ Finset.Icc 1 M, ∑ g ∈ Finset.Icc 1 M, ∑ h₂ ∈ Finset.Icc 1 M, if g ∣ h₁ ∧ g ∣ h₂ then (g : ℝ) else 0 :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ g ∈ Finset.Icc 1 M, ∑ h₁ ∈ Finset.Icc 1 M, ∑ h₂ ∈ Finset.Icc 1 M, if g ∣ h₁ ∧ g ∣ h₂ then (g : ℝ) else 0 :=
        Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun g _ => hswap g
  refine hle.trans ?_
  have hmult (g : ℕ) (hg : g ∈ Finset.Icc 1 M) :
      (((Finset.Icc 1 M).filter (fun h => g ∣ h)).card : ℝ) ≤ (M : ℝ) / (g : ℝ) := by
    have hg_pos : 0 < g := (Finset.mem_Icc.mp hg).1
    have hsub : ((Finset.Icc 1 M).filter (fun h => g ∣ h)).image (fun h => h / g) ⊆ Finset.Icc 1 (M / g) := by
      intro q hq; obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hq
      have hf := Finset.mem_filter.mp hh; have hi := Finset.mem_Icc.mp hf.1
      exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hi.1 hf.2) hg_pos, Nat.div_le_div_right hi.2⟩
    have hinj : Set.InjOn (fun h => h / g) (((Finset.Icc 1 M).filter (fun h => g ∣ h)) : Set ℕ) := by
      intro a ha b hb hab; dsimp only at hab
      rw [← Nat.div_mul_cancel (Finset.mem_filter.mp ha).2, ← Nat.div_mul_cancel (Finset.mem_filter.mp hb).2, hab]
    have hc : ((Finset.Icc 1 M).filter (fun h => g ∣ h)).card ≤ M / g :=
      ((Finset.card_image_of_injOn hinj).symm.trans_le (Finset.card_le_card hsub)).trans_eq
        (by rw [Nat.card_Icc]; exact Nat.add_sub_cancel (M / g) 1)
    exact (Nat.cast_le.mpr hc).trans (Nat.cast_div_le (m := M) (n := g))
  have hsum2 :
      (∑ g ∈ Finset.Icc 1 M, (g : ℝ) * (((Finset.Icc 1 M).filter (fun h => g ∣ h)).card : ℝ) ^ 2) ≤
        (M : ℝ) ^ 2 * ∑ g ∈ Finset.Icc 1 M, ((g : ℝ))⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun g hg => ?_
    have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hg).1
    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) (hmult g hg) 2
    calc
      (g : ℝ) * (((Finset.Icc 1 M).filter (fun h => g ∣ h)).card : ℝ) ^ 2
          ≤ (g : ℝ) * ((M : ℝ) / (g : ℝ)) ^ 2 := mul_le_mul_of_nonneg_left hsq hg_pos.le
      _ = (M : ℝ) ^ 2 * ((g : ℝ))⁻¹ := by field_simp [hg_pos.ne']
  refine hsum2.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  have hharm := harmonic_sum_le M
  rwa [max_eq_right (show (1 : ℝ) ≤ (M : ℝ) by exact_mod_cast hM)] at hharm

/-- Pair-averaged diagonal `L²` bound (no tuple-multiplicity `τ²` factor!). -/
theorem bilDiff_diag_pairs_kb_le {χ W₁ W₂ : ℝ → ℂ} {B N₀ Kχ Kw K_B α β : ℝ} {U₀ : ℕ}
    (hU₀ : 1 ≤ U₀) (hB1 : 1 ≤ B) (hKB : 1 ≤ K_B) (hB2 : B ≤ K_B * (U₀ : ℝ))
    (hN1 : 1 ≤ N₀) (hKχ : 0 ≤ Kχ) (hKw : 0 ≤ Kw)
    (hχ_bd : ∀ t, ‖χ t‖ ≤ Kχ)
    (hW₁_supp : ∀ x ∉ Set.Icc (B / 2) (2 * B), W₁ x = 0)
    (hW₁_bd : ∀ x, ‖W₁ x‖ ≤ Kw)
    (hW₂_supp : ∀ x ∉ Set.Icc (B / 2) (2 * B), W₂ x = 0)
    (hW₂_bd : ∀ x, ‖W₂ x‖ ≤ Kw)
    (Pairs : Finset (ℕ × ℕ))
    (hPairs : ∀ p ∈ Pairs, U₀ ≤ p.1 ∧ p.1 ≤ 4 * U₀ ∧ U₀ ≤ p.2 ∧ p.2 ≤ 4 * U₀ ∧ p.1.Coprime p.2) :
    (∑ p ∈ Pairs, coeffSq (Finset.Icc 1 ⌊2 * N₀⌋₊) (bilDiffCoeff χ W₁ W₂ B N₀ α β 1 p.1 p.2)) ≤
      ((2 * K_B + 1) * (8 * (8 + K_B))) * Kχ ^ 2 * Kw ^ 4 * (1 + Real.log (2 * B)) *
        (U₀ : ℝ) ^ 2 * B ^ 2 * min 1 (N₀ / (B * (U₀ : ℝ))) := by
  have hBpos : 0 < B := by linarith
  have hUpos : (0 : ℝ) < (U₀ : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hU₀
  set S : Finset ℕ := Finset.Icc 1 ⌊2 * N₀⌋₊
  set H : Finset ℕ := (Finset.Icc 1 ⌊2 * B⌋₊).filter (fun h => B / 2 ≤ (h : ℝ))
  let Act (u v : ℕ) : Finset (ℕ × ℕ) :=
    (H ×ˢ H).filter (fun hh => ∃ n ∈ S, u * hh.1 = n + v * hh.2)
  have hper_pair (p : ℕ × ℕ) (hp : p ∈ Pairs) :
      coeffSq S (bilDiffCoeff χ W₁ W₂ B N₀ α β 1 p.1 p.2) ≤
        (2 * K_B + 1) * Kχ ^ 2 * Kw ^ 4 * ((Act p.1 p.2).card : ℝ) := by
    have hpr := hPairs p hp
    have hv_ge : U₀ ≤ p.2 := hpr.2.2.1
    have hcop : p.1.Coprime p.2 := hpr.2.2.2.2
    have hper_n (n : ℕ) :
        ‖bilDiffCoeff χ W₁ W₂ B N₀ α β 1 p.1 p.2 n‖ ^ 2 ≤
          (2 * K_B + 1) * Kχ ^ 2 * Kw ^ 4 *
            (((H ×ˢ H).filter (fun hh => p.1 * hh.1 = n + p.2 * hh.2)).card : ℝ) := by
      let Pn := (H ×ˢ H).filter (fun hh => p.1 * hh.1 = n + p.2 * hh.2)
      have hcardR : (Pn.card : ℝ) ≤ 2 * K_B + 1 := by
        rcases Pn.eq_empty_or_nonempty with hemp | ⟨h₀, hh₀⟩
        · rw [hemp, Finset.card_empty, Nat.cast_zero]; linarith
        have hinj : Set.InjOn (fun hh : ℕ × ℕ => hh.1) (Pn : Set (ℕ × ℕ)) := by
          intro a ha b hb hab
          dsimp only at hab
          have ha_eq := (Finset.mem_filter.mp ha).2
          have hb_eq := (Finset.mem_filter.mp hb).2
          have hvpos : 0 < p.2 := Nat.lt_of_lt_of_le Nat.zero_lt_one (hU₀.trans hv_ge)
          have heq2 : a.2 = b.2 := Nat.eq_of_mul_eq_mul_left hvpos (by rw [hab] at ha_eq; omega)
          exact Prod.ext hab heq2
        have hsub : Pn.image (fun hh : ℕ × ℕ => hh.1) ⊆
            (Finset.Icc 1 ⌊2 * B⌋₊).filter (fun h => h ≡ h₀.1 [MOD p.2]) := by
          intro h hh
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hh
          have hq_mem := (Finset.mem_filter.mp hq).1
          have hq_eq := (Finset.mem_filter.mp hq).2
          have h₀_eq := (Finset.mem_filter.mp hh₀).2
          refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_product.mp hq_mem).1).1, ?_⟩
          have hdZ : (p.2 : ℤ) ∣ (p.1 : ℤ) * ((h₀.1 : ℤ) - (q.1 : ℤ)) := by
            refine ⟨(h₀.2 : ℤ) - (q.2 : ℤ), ?_⟩
            have haZ : (p.1 : ℤ) * (q.1 : ℤ) = (n : ℤ) + (p.2 : ℤ) * (q.2 : ℤ) := by exact_mod_cast hq_eq
            have hbZ : (p.1 : ℤ) * (h₀.1 : ℤ) = (n : ℤ) + (p.2 : ℤ) * (h₀.2 : ℤ) := by exact_mod_cast h₀_eq
            linarith
          exact Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr (hcop.symm.isCoprime.dvd_of_dvd_mul_left hdZ))
        have hle_nat : Pn.card ≤ ((Finset.Icc 1 ⌊2 * B⌋₊).filter (fun h => h ≡ h₀.1 [MOD p.2])).card := by
          rw [← Finset.card_image_of_injOn hinj]; exact Finset.card_le_card hsub
        exact (Nat.cast_le.mpr hle_nat).trans (card_cong_Icc_U_le_kb hU₀ hv_ge hKB hB2 h₀.1)
      have hnorm_bd : ‖bilDiffCoeff χ W₁ W₂ B N₀ α β 1 p.1 p.2 n‖ ≤ Kχ * Kw ^ 2 * (Pn.card : ℝ) := by
        unfold bilDiffCoeff
        rw [norm_mul]
        have hsum_eq :
            (∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                if 1 * p.1 * h₁ = n + 1 * p.2 * h₂ then
                  W₁ (h₁ : ℝ) * W₂ (h₂ : ℝ) *
                    Complex.exp (2 * ↑Real.pi * Complex.I *
                      ((α * (p.1 : ℝ) * (h₁ : ℝ) - β * (p.2 : ℝ) * (h₂ : ℝ) : ℝ) : ℂ))
                else 0) =
            ∑ hh ∈ Pn, W₁ (hh.1 : ℝ) * W₂ (hh.2 : ℝ) *
                Complex.exp (2 * ↑Real.pi * Complex.I *
                  ((α * (p.1 : ℝ) * (hh.1 : ℝ) - β * (p.2 : ℝ) * (hh.2 : ℝ) : ℝ) : ℂ)) := by
          simp only [one_mul]
          rw [← Finset.sum_product']
          have hpn_eq :
              (∑ hh ∈ Pn, W₁ (hh.1 : ℝ) * W₂ (hh.2 : ℝ) *
                Complex.exp (2 * ↑Real.pi * Complex.I *
                  ((α * (p.1 : ℝ) * (hh.1 : ℝ) - β * (p.2 : ℝ) * (hh.2 : ℝ) : ℝ) : ℂ))) =
              ∑ hh ∈ Pn, if p.1 * hh.1 = n + p.2 * hh.2 then
                W₁ (hh.1 : ℝ) * W₂ (hh.2 : ℝ) *
                  Complex.exp (2 * ↑Real.pi * Complex.I *
                    ((α * (p.1 : ℝ) * (hh.1 : ℝ) - β * (p.2 : ℝ) * (hh.2 : ℝ) : ℝ) : ℂ))
              else 0 :=
            Finset.sum_congr rfl fun hh hhh => (ite_eq_left (Finset.mem_filter.mp hhh).2).symm
          rw [hpn_eq]; symm
          refine Finset.sum_subset ?_ ?_
          · intro hh hhh
            have h1 := Finset.mem_product.mp (Finset.mem_filter.mp hhh).1
            exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp h1.1).1, (Finset.mem_filter.mp h1.2).1⟩
          · intro hh hhh hnot
            by_cases heq : p.1 * hh.1 = n + p.2 * hh.2
            · rw [ite_eq_left heq]
              have hp12 := Finset.mem_product.mp hhh
              by_cases h1 : B / 2 ≤ (hh.1 : ℝ)
              · by_cases h2 : B / 2 ≤ (hh.2 : ℝ)
                · exfalso; exact hnot (Finset.mem_filter.mpr
                    ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hp12.1, h1⟩,
                      Finset.mem_filter.mpr ⟨hp12.2, h2⟩⟩, heq⟩)
                · rw [hW₂_supp (hh.2 : ℝ) (fun hm => h2 hm.1), mul_zero, zero_mul]
              · rw [hW₁_supp (hh.1 : ℝ) (fun hm => h1 hm.1), zero_mul, zero_mul]
            · rw [ite_eq_right heq]
        rw [hsum_eq]
        have hinner :
            ‖∑ hh ∈ Pn, W₁ (hh.1 : ℝ) * W₂ (hh.2 : ℝ) *
                Complex.exp (2 * ↑Real.pi * Complex.I *
                  ((α * (p.1 : ℝ) * (hh.1 : ℝ) - β * (p.2 : ℝ) * (hh.2 : ℝ) : ℝ) : ℂ))‖ ≤
              (Pn.card : ℝ) * Kw ^ 2 := by
          refine (norm_sum_le _ _).trans ?_
          calc
            ∑ hh ∈ Pn, ‖W₁ (hh.1 : ℝ) * W₂ (hh.2 : ℝ) * _‖
                ≤ ∑ _hh ∈ Pn, Kw ^ 2 := by
              refine Finset.sum_le_sum fun hh _ => ?_
              rw [norm_mul, norm_mul]
              have hexp1 : ‖Complex.exp (2 * ↑Real.pi * Complex.I *
                  ((α * (p.1 : ℝ) * (hh.1 : ℝ) - β * (p.2 : ℝ) * (hh.2 : ℝ) : ℝ) : ℂ))‖ = 1 := by
                have hre : (2 * ↑Real.pi * Complex.I *
                    ((α * (p.1 : ℝ) * (hh.1 : ℝ) - β * (p.2 : ℝ) * (hh.2 : ℝ) : ℝ) : ℂ)).re = 0 := by
                  simp [Complex.mul_re]
                rw [Complex.norm_exp, hre, Real.exp_zero]
              rw [hexp1, mul_one, sq]
              exact mul_le_mul (hW₁_bd _) (hW₂_bd _) (norm_nonneg _) hKw
            _ = (Pn.card : ℝ) * Kw ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        calc
          ‖χ ((n : ℝ) / N₀)‖ * ‖∑ hh ∈ Pn, _‖
              ≤ Kχ * ((Pn.card : ℝ) * Kw ^ 2) := mul_le_mul (hχ_bd _) hinner (norm_nonneg _) hKχ
          _ = Kχ * Kw ^ 2 * (Pn.card : ℝ) := by ring
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm_bd 2
      calc
        ‖bilDiffCoeff χ W₁ W₂ B N₀ α β 1 p.1 p.2 n‖ ^ 2
            ≤ (Kχ * Kw ^ 2 * (Pn.card : ℝ)) ^ 2 := hsq
        _ = Kχ ^ 2 * Kw ^ 4 * (Pn.card : ℝ) * (Pn.card : ℝ) := by ring
        _ ≤ Kχ ^ 2 * Kw ^ 4 * (2 * K_B + 1) * (Pn.card : ℝ) := by gcongr
        _ = (2 * K_B + 1) * Kχ ^ 2 * Kw ^ 4 * (Pn.card : ℝ) := by ring
    unfold coeffSq
    refine (Finset.sum_le_sum fun n _ => hper_n n).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hsum_card :
        (∑ n ∈ S, ((H ×ˢ H).filter (fun hh => p.1 * hh.1 = n + p.2 * hh.2)).card) = (Act p.1 p.2).card := by
      have h1 :
          (∑ n ∈ S, ((H ×ˢ H).filter (fun hh => p.1 * hh.1 = n + p.2 * hh.2)).card) =
            ∑ hh ∈ H ×ˢ H, ∑ n ∈ S, if p.1 * hh.1 = n + p.2 * hh.2 then 1 else 0 := by
        simp_rw [Finset.card_filter]; exact Finset.sum_comm
      rw [h1]; unfold Act; rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun hh _ => ?_
      by_cases hex : ∃ n ∈ S, p.1 * hh.1 = n + p.2 * hh.2
      · obtain ⟨n₀, hn₀, heq⟩ := hex
        rw [ite_eq_left ⟨n₀, hn₀, heq⟩, Finset.sum_eq_single n₀]
        · rw [ite_eq_left heq]
        · intro n _ hne; rw [ite_eq_right (by omega)]
        · intro hnot; exact absurd hn₀ hnot
      · rw [ite_eq_right hex]
        exact Finset.sum_eq_zero fun n hn => ite_eq_right (fun heq => hex ⟨n, hn, heq⟩)
    exact_mod_cast hsum_card.le
  refine (Finset.sum_le_sum hper_pair).trans ?_
  rw [← Finset.mul_sum]
  have hlog_nn : 0 ≤ Real.log (2 * B) := Real.log_nonneg (by linarith)
  set UV : Finset (ℕ × ℕ) := Finset.Icc U₀ (4 * U₀) ×ˢ Finset.Icc U₀ (4 * U₀)
  have hPsub : Pairs ⊆ UV := fun p hp => by
    have h := hPairs p hp
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨h.1, h.2.1⟩, Finset.mem_Icc.mpr ⟨h.2.2.1, h.2.2.2.1⟩⟩
  have hmin_bound :
      (∑ p ∈ Pairs, ((Act p.1 p.2).card : ℝ)) ≤
        (8 * (8 + K_B)) * (1 + Real.log (2 * B)) * (U₀ : ℝ) ^ 2 * B ^ 2 * min 1 (N₀ / (B * (U₀ : ℝ))) := by
    rw [mul_min_of_nonneg _ _ (by positivity), le_min_iff]
    constructor
    · have hPcard : (Pairs.card : ℝ) ≤ 16 * (U₀ : ℝ) ^ 2 := by
        have hc : Pairs.card ≤ (3 * U₀ + 1) * (3 * U₀ + 1) := by
          refine (Finset.card_le_card hPsub).trans ?_
          rw [Finset.card_product, Nat.card_Icc, show 4 * U₀ + 1 - U₀ = 3 * U₀ + 1 by omega]
        have hU1 : (1 : ℝ) ≤ (U₀ : ℝ) := by exact_mod_cast hU₀
        have hcR : (Pairs.card : ℝ) ≤ (3 * (U₀ : ℝ) + 1) * (3 * (U₀ : ℝ) + 1) := by exact_mod_cast hc
        nlinarith
      have hAcard (u v : ℕ) : ((Act u v).card : ℝ) ≤ 4 * B ^ 2 := by
        have h1 : (Act u v).card ≤ (Finset.Icc 1 ⌊2 * B⌋₊ ×ˢ Finset.Icc 1 ⌊2 * B⌋₊).card :=
          Finset.card_le_card (fun hh hhh => by
            have h := Finset.mem_product.mp (Finset.mem_filter.mp hhh).1
            exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp h.1).1, (Finset.mem_filter.mp h.2).1⟩)
        rw [Finset.card_product, Nat.card_Icc, show ⌊2 * B⌋₊ + 1 - 1 = ⌊2 * B⌋₊ by omega] at h1
        have hcast : ((Act u v).card : ℝ) ≤ (⌊2 * B⌋₊ : ℝ) ^ 2 := by rw [sq]; exact_mod_cast h1
        exact hcast.trans ((pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by linarith)) 2).trans_eq (by ring))
      calc
        ∑ p ∈ Pairs, ((Act p.1 p.2).card : ℝ)
            ≤ ∑ _p ∈ Pairs, (4 * B ^ 2) := Finset.sum_le_sum fun p _ => hAcard _ _
        _ = (Pairs.card : ℝ) * (4 * B ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (16 * (U₀ : ℝ) ^ 2) * (4 * B ^ 2) := mul_le_mul_of_nonneg_right hPcard (by positivity)
        _ = 64 * 1 * (U₀ : ℝ) ^ 2 * B ^ 2 * 1 := by ring
        _ ≤ (8 * (8 + K_B)) * (1 + Real.log (2 * B)) * (U₀ : ℝ) ^ 2 * B ^ 2 * 1 := by
          have h1 : (1 : ℝ) ≤ 1 + Real.log (2 * B) := by linarith
          have h64 : (64 : ℝ) ≤ 8 * (8 + K_B) := by linarith
          gcongr
    · refine (Finset.sum_le_sum_of_subset_of_nonneg hPsub (fun _ _ _ => Nat.cast_nonneg _)).trans ?_
      have hcount_nat :
          (∑ p ∈ UV, (Act p.1 p.2).card) ≤
            ∑ m ∈ S, ∑ h₁ ∈ H, ∑ h₂ ∈ H,
              ((Finset.Icc U₀ (4 * U₀)).filter (fun v => h₁ ∣ m + v * h₂)).card := by
        have hleft :
            (∑ p ∈ UV, (Act p.1 p.2).card) =
              ∑ h₁ ∈ H, ∑ h₂ ∈ H, ∑ p ∈ UV, if ∃ n ∈ S, p.1 * h₁ = n + p.2 * h₂ then 1 else 0 := by
          simp_rw [Act, Finset.card_filter]; rw [Finset.sum_comm, Finset.sum_product]
        rw [hleft]
        have hswap :
            (∑ m ∈ S, ∑ h₁ ∈ H, ∑ h₂ ∈ H, ((Finset.Icc U₀ (4 * U₀)).filter (fun v => h₁ ∣ m + v * h₂)).card) =
            ∑ h₁ ∈ H, ∑ h₂ ∈ H, ∑ m ∈ S, ((Finset.Icc U₀ (4 * U₀)).filter (fun v => h₁ ∣ m + v * h₂)).card := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        rw [hswap]
        refine Finset.sum_le_sum fun h₁ hh₁ => Finset.sum_le_sum fun h₂ _ => ?_
        have hh₁_pos : 0 < h₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hh₁).1).1
        let LHS := UV.filter (fun p => ∃ n ∈ S, p.1 * h₁ = n + p.2 * h₂)
        let RHS := (S ×ˢ Finset.Icc U₀ (4 * U₀)).filter (fun mv => h₁ ∣ mv.1 + mv.2 * h₂)
        have hlhs_eq : (∑ p ∈ UV, if ∃ n ∈ S, p.1 * h₁ = n + p.2 * h₂ then 1 else 0) = LHS.card :=
          (Finset.card_filter _ _).symm
        have hrhs_eq :
            (∑ m ∈ S, ((Finset.Icc U₀ (4 * U₀)).filter (fun v => h₁ ∣ m + v * h₂)).card) = RHS.card := by
          unfold RHS; rw [Finset.card_filter, Finset.sum_product]
          refine Finset.sum_congr rfl fun _ _ => Finset.card_filter _ _
        rw [hlhs_eq, hrhs_eq]
        refine Finset.card_le_card_of_injOn (fun p : ℕ × ℕ => (p.1 * h₁ - p.2 * h₂, p.2)) ?_ ?_
        · intro p hp
          obtain ⟨hpUV, n, hnS, heq⟩ := Finset.mem_filter.mp hp
          have hsub_eq : p.1 * h₁ - p.2 * h₂ = n := by omega
          refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, (Finset.mem_product.mp hpUV).2⟩, ?_⟩
          · dsimp only; exact hsub_eq ▸ hnS
          · dsimp only; refine ⟨p.1, ?_⟩; rw [hsub_eq]; linarith
        · intro a ha b hb hab
          obtain ⟨h1, h2⟩ := Prod.ext_iff.mp hab; dsimp only at h1 h2
          obtain ⟨_, na, _, haeq⟩ := Finset.mem_filter.mp ha
          obtain ⟨_, nb, _, hbeq⟩ := Finset.mem_filter.mp hb
          have ha1 : a.1 * h₁ = (a.1 * h₁ - a.2 * h₂) + a.2 * h₂ := by omega
          have hb1 : b.1 * h₁ = (b.1 * h₁ - b.2 * h₂) + b.2 * h₂ := by omega
          have hmul : a.1 * h₁ = b.1 * h₁ := by rw [ha1, h1, h2, ← hb1]
          exact Prod.ext (Nat.eq_of_mul_eq_mul_right hh₁_pos hmul) h2
      have hcast :
          (∑ p ∈ UV, ((Act p.1 p.2).card : ℝ)) ≤
            ∑ m ∈ S, ∑ h₁ ∈ H, ∑ h₂ ∈ H,
              (((Finset.Icc U₀ (4 * U₀)).filter (fun v => h₁ ∣ m + v * h₂)).card : ℝ) := by
        exact_mod_cast hcount_nat
      refine hcast.trans ?_
      have hinner (m : ℕ) :
          (∑ h₁ ∈ H, ∑ h₂ ∈ H, (((Finset.Icc U₀ (4 * U₀)).filter (fun v => h₁ ∣ m + v * h₂)).card : ℝ)) ≤
            (4 * (8 + K_B)) * (1 + Real.log (2 * B)) * (U₀ : ℝ) * B := by
        have hstep1 :
            (∑ h₁ ∈ H, ∑ h₂ ∈ H, (((Finset.Icc U₀ (4 * U₀)).filter (fun v => h₁ ∣ m + v * h₂)).card : ℝ)) ≤
              ∑ h₁ ∈ H, ∑ h₂ ∈ H, (8 + K_B) * ((U₀ : ℝ) / B) * (Nat.gcd h₁ h₂ : ℝ) :=
          Finset.sum_le_sum fun h₁ hh₁ => Finset.sum_le_sum fun h₂ _ =>
            card_v_dvd_U_le_kb hB1 hKB hB2 (Finset.mem_filter.mp hh₁).2
        refine hstep1.trans ?_
        have hpull :
            (∑ h₁ ∈ H, ∑ h₂ ∈ H, (8 + K_B) * ((U₀ : ℝ) / B) * (Nat.gcd h₁ h₂ : ℝ)) =
              (8 + K_B) * ((U₀ : ℝ) / B) * ∑ h₁ ∈ H, ∑ h₂ ∈ H, (Nat.gcd h₁ h₂ : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
        rw [hpull]
        have hHsub : H ⊆ Finset.Icc 1 ⌊2 * B⌋₊ := Finset.filter_subset _ _
        have hgcd_sub :
            (∑ h₁ ∈ H, ∑ h₂ ∈ H, (Nat.gcd h₁ h₂ : ℝ)) ≤
              ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊, (Nat.gcd h₁ h₂ : ℝ) :=
          (Finset.sum_le_sum fun _ _ => Finset.sum_le_sum_of_subset_of_nonneg hHsub
            (fun _ _ _ => Nat.cast_nonneg _)).trans
            (Finset.sum_le_sum_of_subset_of_nonneg hHsub
              (fun _ _ _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _))
        have h2B1 : 1 ≤ ⌊2 * B⌋₊ := Nat.le_floor (by norm_num; linarith)
        have hgcd_bd := sum_gcd_Icc_U_le ⌊2 * B⌋₊ h2B1
        have hfl_le : (⌊2 * B⌋₊ : ℝ) ≤ 2 * B := Nat.floor_le (by linarith)
        have hgcd_2B :
            (⌊2 * B⌋₊ : ℝ) ^ 2 * (1 + Real.log (⌊2 * B⌋₊ : ℝ)) ≤ (2 * B) ^ 2 * (1 + Real.log (2 * B)) := by
          have hfl_pos : (0 : ℝ) < (⌊2 * B⌋₊ : ℝ) := by exact_mod_cast h2B1
          have hlog_le : Real.log (⌊2 * B⌋₊ : ℝ) ≤ Real.log (2 * B) := Real.log_le_log hfl_pos hfl_le
          have h1 : 0 ≤ 1 + Real.log (⌊2 * B⌋₊ : ℝ) := by
            have := Real.log_nonneg (show (1 : ℝ) ≤ (⌊2 * B⌋₊ : ℝ) by exact_mod_cast h2B1); linarith
          gcongr
        calc
          (8 + K_B) * ((U₀ : ℝ) / B) * ∑ h₁ ∈ H, ∑ h₂ ∈ H, (Nat.gcd h₁ h₂ : ℝ)
              ≤ (8 + K_B) * ((U₀ : ℝ) / B) * ((2 * B) ^ 2 * (1 + Real.log (2 * B))) :=
            mul_le_mul_of_nonneg_left (hgcd_sub.trans (hgcd_bd.trans hgcd_2B)) (by positivity)
          _ = (4 * (8 + K_B)) * (1 + Real.log (2 * B)) * (U₀ : ℝ) * B := by field_simp [hBpos.ne']; ring
      refine (Finset.sum_le_sum fun m _ => hinner m).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have hScard : (S.card : ℝ) ≤ 2 * N₀ := by
        have hc : S.card = ⌊2 * N₀⌋₊ := by unfold S; rw [Nat.card_Icc]; omega
        rw [hc]; exact Nat.floor_le (by linarith)
      calc
        (S.card : ℝ) * ((4 * (8 + K_B)) * (1 + Real.log (2 * B)) * (U₀ : ℝ) * B)
            ≤ (2 * N₀) * ((4 * (8 + K_B)) * (1 + Real.log (2 * B)) * (U₀ : ℝ) * B) :=
          mul_le_mul_of_nonneg_right hScard (by positivity)
        _ = (8 * (8 + K_B)) * (1 + Real.log (2 * B)) * (U₀ : ℝ) ^ 2 * B ^ 2 * (N₀ / (B * (U₀ : ℝ))) := by
          field_simp [hBpos.ne', hUpos.ne']; ring
  exact (mul_le_mul_of_nonneg_left hmin_bound (by positivity)).trans_eq (by ring)

theorem bilDiff_diag_pairs_le {χ W₁ W₂ : ℝ → ℂ} {B N₀ Kχ Kw α β : ℝ} {U₀ : ℕ}
    (hU₀ : 1 ≤ U₀) (hB1 : 1 ≤ B) (hB2 : B ≤ 4 * (U₀ : ℝ))
    (hN1 : 1 ≤ N₀) (hKχ : 0 ≤ Kχ) (hKw : 0 ≤ Kw)
    (hχ_bd : ∀ t, ‖χ t‖ ≤ Kχ)
    (hW₁_supp : ∀ x ∉ Set.Icc (B / 2) (2 * B), W₁ x = 0)
    (hW₁_bd : ∀ x, ‖W₁ x‖ ≤ Kw)
    (hW₂_supp : ∀ x ∉ Set.Icc (B / 2) (2 * B), W₂ x = 0)
    (hW₂_bd : ∀ x, ‖W₂ x‖ ≤ Kw)
    (Pairs : Finset (ℕ × ℕ))
    (hPairs : ∀ p ∈ Pairs, U₀ ≤ p.1 ∧ p.1 ≤ 4 * U₀ ∧ U₀ ≤ p.2 ∧ p.2 ≤ 4 * U₀ ∧ p.1.Coprime p.2) :
    (∑ p ∈ Pairs, coeffSq (Finset.Icc 1 ⌊2 * N₀⌋₊) (bilDiffCoeff χ W₁ W₂ B N₀ α β 1 p.1 p.2)) ≤
      864 * Kχ ^ 2 * Kw ^ 4 * (1 + Real.log (2 * B)) *
        (U₀ : ℝ) ^ 2 * B ^ 2 * min 1 (N₀ / (B * (U₀ : ℝ))) :=
  (bilDiff_diag_pairs_kb_le (K_B := 4) hU₀ hB1 (by norm_num) hB2 hN1 hKχ hKw
    hχ_bd hW₁_supp hW₁_bd hW₂_supp hW₂_bd Pairs hPairs).trans_eq (by ring)

/-! ### 3. Single-pair `costAt` bound at `q = c * u * v` (`scale = 1`) -/

private theorem grid_sum_le_rk_sum_U {U₀ c u v : ℕ} {B N₀ x : ℝ} {ε sgn : ℤ}
    [NeZero (c * u * v)] (w : (ZMod (c * u * v))ˣ)
    (hU₀ : 1 ≤ U₀) (hc : 1 ≤ c) (hu1 : U₀ ≤ u) (hu2 : u ≤ 4 * U₀) (hv1 : U₀ ≤ v) (hv2 : v ≤ 4 * U₀)
    (hN1 : 1 ≤ N₀) (hε : |ε| = 1) (_hsgn : |sgn| = 1)
    (hx : |x| ≤ heightK / ((c * u * v : ℕ) : ℝ)) :
    let Q_pair : ℝ := (U₀ : ℝ) ^ 2
    let q : ℕ := c * u * v
    let z : ℝ := x - (sgn : ℝ) * (unitRep w : ℝ) / (q : ℝ)
    let R_max : ℤ := ⌈64 * heightK * (c : ℝ) * Q_pair⌉
    let K_box : Finset ℤ := Finset.Icc (-(4 * (U₀ : ℤ))) (4 * (U₀ : ℤ))
    (∑ m₁ ∈ mBox u ((ε : ℝ) * z), ∑ m₂ ∈ mBox v ((ε : ℝ) * z),
      if |(v : ℤ) * m₁ - (u : ℤ) * m₂| ≤ 4 * (U₀ : ℤ) then
        gapWeightU B U₀ ((u : ℤ) * m₂ - (v : ℤ) * m₁) ^ 2 *
          (max 1 (N₀ * |((m₁ : ℝ) / (u : ℝ) - (ε : ℝ) * z)|))⁻¹ ^ 2
      else 0) ≤
    ∑ r ∈ Finset.Icc (-R_max) R_max, ∑ k ∈ K_box,
      if r ≡ (ε * sgn) * unitRep w [ZMOD ((c * v : ℕ) : ℤ)] ∧
         r + (c : ℤ) * k ≡ (ε * sgn) * unitRep w [ZMOD ((c * u : ℕ) : ℤ)] then
        gapWeightU B U₀ k ^ 2 * radWeightQ N₀ 1 c Q_pair r
      else 0 := by
  intro Q_pair q z R_max K_box
  have hK1 := one_le_heightK
  have hNpos : 0 < N₀ := by linarith
  have hcpos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hc
  have hu_pos : 0 < u := Nat.lt_of_lt_of_le Nat.zero_lt_one (hU₀.trans hu1)
  have hv_pos : 0 < v := Nat.lt_of_lt_of_le Nat.zero_lt_one (hU₀.trans hv1)
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast NeZero.pos q
  have hq_le : (q : ℝ) ≤ 16 * (c : ℝ) * Q_pair := by
    have huR : (u : ℝ) ≤ 4 * (U₀ : ℝ) := by exact_mod_cast hu2
    have hvR : (v : ℝ) ≤ 4 * (U₀ : ℝ) := by exact_mod_cast hv2
    unfold q Q_pair; push_cast
    calc
      (c : ℝ) * (u : ℝ) * (v : ℝ) ≤ (c : ℝ) * (4 * (U₀ : ℝ)) * (4 * (U₀ : ℝ)) := by gcongr
      _ = 16 * (c : ℝ) * (U₀ : ℝ) ^ 2 := by ring
  have hεR : |(ε : ℝ)| = 1 := by exact_mod_cast hε
  let φ : ℤ × ℤ → ℤ × ℤ := fun p =>
    (((c * v : ℕ) : ℤ) * p.1 + (ε * sgn) * unitRep w, (u : ℤ) * p.2 - (v : ℤ) * p.1)
  have hφ_inj : Function.Injective φ := by
    intro a b hab
    obtain ⟨h1, h2⟩ := Prod.ext_iff.mp hab; dsimp only [φ] at h1 h2
    have hcv_ne : (((c * v : ℕ) : ℤ)) ≠ 0 := by
      exact_mod_cast (Nat.mul_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hc) hv_pos).ne'
    have hu_ne : (u : ℤ) ≠ 0 := by exact_mod_cast hu_pos.ne'
    have hp1 : a.1 = b.1 := mul_left_cancel₀ hcv_ne (by linarith)
    have hp2 : a.2 = b.2 := mul_left_cancel₀ hu_ne (by rw [hp1] at h2; linarith)
    exact Prod.ext hp1 hp2
  set Dom : Finset (ℤ × ℤ) :=
    (mBox u ((ε : ℝ) * z) ×ˢ mBox v ((ε : ℝ) * z)).filter
      (fun p => |(v : ℤ) * p.1 - (u : ℤ) * p.2| ≤ 4 * (U₀ : ℤ))
  set Cod : Finset (ℤ × ℤ) :=
    (Finset.Icc (-R_max) R_max ×ˢ K_box).filter (fun rk =>
      rk.1 ≡ (ε * sgn) * unitRep w [ZMOD ((c * v : ℕ) : ℤ)] ∧
      rk.1 + (c : ℤ) * rk.2 ≡ (ε * sgn) * unitRep w [ZMOD ((c * u : ℕ) : ℤ)])
  rw [← Finset.sum_product', ← Finset.sum_filter, ← Finset.sum_product', ← Finset.sum_filter]
  have hmaps : ∀ p ∈ Dom, φ p ∈ Cod := by
    intro p hp
    obtain ⟨hpB, hgap⟩ := Finset.mem_filter.mp hp
    have hdiff : |((p.1 : ℝ) / (u : ℝ) - (ε : ℝ) * z)| ≤ 3 :=
      abs_mBox_div_sub_le hu_pos (Finset.mem_product.mp hpB).1
    have hratio : ((φ p).1 : ℝ) / (q : ℝ) = ((p.1 : ℝ) / (u : ℝ) - (ε : ℝ) * z) + (ε : ℝ) * x := by
      dsimp only [φ, z, q]; push_cast
      have huR : (u : ℝ) ≠ 0 := by exact_mod_cast hu_pos.ne'
      have hvR : (v : ℝ) ≠ 0 := by exact_mod_cast hv_pos.ne'
      field_simp [hcpos.ne', huR, hvR]; ring
    have hr_abs : |((φ p).1 : ℝ)| ≤ 64 * heightK * (c : ℝ) * Q_pair := by
      have h1 : |((φ p).1 : ℝ) / (q : ℝ)| ≤ 4 * heightK := by
        rw [hratio]
        have hεx : |(ε : ℝ) * x| ≤ heightK := by
          rw [abs_mul, hεR, one_mul]
          exact hx.trans (div_le_self (by positivity) (by exact_mod_cast NeZero.pos q))
        exact (abs_add_le _ _).trans (by linarith)
      rw [abs_div, abs_of_pos hqpos, div_le_iff₀ hqpos] at h1
      calc
        |((φ p).1 : ℝ)| ≤ 4 * heightK * (q : ℝ) := h1
        _ ≤ 4 * heightK * (16 * (c : ℝ) * Q_pair) := by gcongr
        _ = 64 * heightK * (c : ℝ) * Q_pair := by ring
    have hr_mem : (φ p).1 ∈ Finset.Icc (-R_max) R_max := by
      have hcast : ((|(φ p).1| : ℤ) : ℝ) ≤ (R_max : ℝ) := by
        rw [Int.cast_abs]; exact hr_abs.trans (Int.le_ceil _)
      exact Finset.mem_Icc.mpr (abs_le.mp (by exact_mod_cast hcast))
    have hk_mem : (φ p).2 ∈ K_box := by
      dsimp only [φ, K_box]; refine Finset.mem_Icc.mpr (abs_le.mp ?_)
      simpa only [abs_sub_comm] using hgap
    have hmod1 : (φ p).1 ≡ (ε * sgn) * unitRep w [ZMOD ((c * v : ℕ) : ℤ)] := by
      dsimp only [φ]; rw [Int.modEq_iff_dvd]; exact ⟨-p.1, by ring⟩
    have hmod2 : (φ p).1 + (c : ℤ) * (φ p).2 ≡ (ε * sgn) * unitRep w [ZMOD ((c * u : ℕ) : ℤ)] := by
      dsimp only [φ]; rw [Int.modEq_iff_dvd]; exact ⟨-p.2, by push_cast; ring⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hr_mem, hk_mem⟩, hmod1, hmod2⟩
  have hterm (p : ℤ × ℤ) (_ : p ∈ Dom) :
      gapWeightU B U₀ ((u : ℤ) * p.2 - (v : ℤ) * p.1) ^ 2 *
          (max 1 (N₀ * |((p.1 : ℝ) / (u : ℝ) - (ε : ℝ) * z)|))⁻¹ ^ 2 ≤
        gapWeightU B U₀ (φ p).2 ^ 2 * radWeightQ N₀ 1 c Q_pair (φ p).1 := by
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    unfold radWeightQ
    simp only [Nat.cast_one, mul_one]
    split_ifs with hsm
    · exact (pow_le_pow_left₀ (by positivity) (inv_le_one_of_one_le₀ (le_max_left _ _)) 2).trans_eq (one_pow 2)
    · push Not at hsm
      have hratio : ((p.1 : ℝ) / (u : ℝ) - (ε : ℝ) * z) = ((φ p).1 : ℝ) / (q : ℝ) - (ε : ℝ) * x := by
        dsimp only [φ, z, q]; push_cast
        have huR : (u : ℝ) ≠ 0 := by exact_mod_cast hu_pos.ne'
        have hvR : (v : ℝ) ≠ 0 := by exact_mod_cast hv_pos.ne'
        field_simp [hcpos.ne', huR, hvR]; ring
      rw [hratio]
      have hlower : |((φ p).1 : ℝ)| / (32 * (c : ℝ) * Q_pair) ≤ |((φ p).1 : ℝ) / (q : ℝ) - (ε : ℝ) * x| := by
        have htri : |((φ p).1 : ℝ) / (q : ℝ)| - |(ε : ℝ) * x| ≤ |((φ p).1 : ℝ) / (q : ℝ) - (ε : ℝ) * x| :=
          abs_sub_abs_le_abs_sub _ _
        have h1 : |((φ p).1 : ℝ)| / (2 * (q : ℝ)) ≤ |((φ p).1 : ℝ) / (q : ℝ)| - |(ε : ℝ) * x| := by
          rw [abs_div, abs_of_pos hqpos, abs_mul, hεR, one_mul]
          have hkx : heightK / (q : ℝ) ≤ |((φ p).1 : ℝ)| / (2 * (q : ℝ)) := by
            rw [div_le_div_iff₀ hqpos (by positivity)]; nlinarith
          have hhalf : |((φ p).1 : ℝ)| / (q : ℝ) - |((φ p).1 : ℝ)| / (2 * (q : ℝ)) =
              |((φ p).1 : ℝ)| / (2 * (q : ℝ)) := by field_simp [hqpos.ne']; ring
          linarith
        have h2 : |((φ p).1 : ℝ)| / (32 * (c : ℝ) * Q_pair) ≤ |((φ p).1 : ℝ)| / (2 * (q : ℝ)) :=
          div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by linarith)
        linarith
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      refine inv_anti₀ (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) (max_le_max le_rfl ?_)
      calc
        N₀ * |((φ p).1 : ℝ)| / (32 * (c : ℝ) * Q_pair)
            = N₀ * (|((φ p).1 : ℝ)| / (32 * (c : ℝ) * Q_pair)) := by ring
        _ ≤ N₀ * |((φ p).1 : ℝ) / (q : ℝ) - (ε : ℝ) * x| := mul_le_mul_of_nonneg_left hlower hNpos.le
  calc
    ∑ p ∈ Dom, gapWeightU B U₀ ((u : ℤ) * p.2 - (v : ℤ) * p.1) ^ 2 *
        (max 1 (N₀ * |((p.1 : ℝ) / (u : ℝ) - (ε : ℝ) * z)|))⁻¹ ^ 2
        ≤ ∑ p ∈ Dom, gapWeightU B U₀ (φ p).2 ^ 2 * radWeightQ N₀ 1 c Q_pair (φ p).1 :=
      Finset.sum_le_sum hterm
    _ = ∑ rk ∈ Dom.image φ, gapWeightU B U₀ rk.2 ^ 2 * radWeightQ N₀ 1 c Q_pair rk.1 :=
      (Finset.sum_image (f := fun rk : ℤ × ℤ =>
        gapWeightU B U₀ rk.2 ^ 2 * radWeightQ N₀ 1 c Q_pair rk.1) (fun _ _ _ _ h => hφ_inj h)).symm
    _ ≤ ∑ rk ∈ Cod, gapWeightU B U₀ rk.2 ^ 2 * radWeightQ N₀ 1 c Q_pair rk.1 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
        (fun _ _ _ => mul_nonneg (sq_nonneg _) (radWeightQ_pos _ _ _ _ _).le)

private theorem packet_point_add_int_U (ε : ℤ) (F : ℝ → ℂ) (S : Finset ℕ) (c : ℕ → ℂ)
    {z y : ℝ} (k : ℤ) (hy : 0 < y) :
    R15Gram.packet ε F S c (R15Gram.point (z + (k : ℝ)) y) =
      R15Gram.packet ε F S c (R15Gram.point z y) := by
  rw [R15Gram.packet_point _ _ _ _ _ hy, R15Gram.packet_point _ _ _ _ _ hy]
  refine Finset.sum_congr rfl fun n _ => ?_
  congr 1; unfold cuspPhase
  have hexp :
      2 * ↑Real.pi * Complex.I * ↑(ε * (n : ℤ)) * ↑(z + (k : ℝ)) =
        2 * ↑Real.pi * Complex.I * ↑(ε * (n : ℤ)) * (z : ℂ) +
          ((ε * (n : ℤ) * k : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    push_cast; ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem bilDiff_costAt_U_le {χ W₁ W₂ : ℝ → ℂ} {B N₀ Kχ Kw α β U d : ℝ}
    {U₀ c u v : ℕ} {ε : ℤ} [NeZero (c * u * v)]
    (hU₀ : 1 ≤ U₀) (hc : 1 ≤ c) (hu1 : U₀ ≤ u) (hu2 : u ≤ 4 * U₀) (hv1 : U₀ ≤ v) (hv2 : v ≤ 4 * U₀)
    (hB : 1 ≤ B) (hN1 : 1 ≤ N₀) (hN2 : N₀ ≤ 16 * B * (U₀ : ℝ))
    (hKχ : 0 ≤ Kχ) (hKw : 0 ≤ Kw) (hU : |U| ≤ 4) (hd : 0 < d) (hε : |ε| = 1)
    (hχ : ContDiff ℝ 2 χ)
    (hχ_supp : ∀ t ∉ Set.Icc (1 / 2 : ℝ) 2, χ t = 0)
    (hχ_deriv : ∀ k : ℕ, k ≤ 2 → ∀ t, ‖iteratedDeriv k χ t‖ ≤ Kχ)
    (hW₁ : ContDiff ℝ 4 W₁)
    (hW₁_supp : ∀ x ∉ Set.Icc (B / 2) (2 * B), W₁ x = 0)
    (hW₁_deriv : ∀ k : ℕ, k ≤ 4 → ∀ x, ‖iteratedDeriv k W₁ x‖ ≤ Kw * B ^ (-(k : ℤ)))
    (hW₂ : ContDiff ℝ 4 W₂)
    (hW₂_supp : ∀ x ∉ Set.Icc (B / 2) (2 * B), W₂ x = 0)
    (hW₂_deriv : ∀ k : ℕ, k ≤ 4 → ∀ x, ‖iteratedDeriv k W₂ x‖ ≤ Kw * B ^ (-(k : ℤ))) :
    let Q_pair : ℝ := (U₀ : ℝ) ^ 2
    let Z : ℝ := bilPacketConst * Kχ * Kw ^ 2 * phaseFactorU B N₀ α β U₀ * (B * N₀ / (U₀ : ℝ))
    let R_max : ℤ := ⌈64 * heightK * (c : ℝ) * Q_pair⌉
    let K_box : Finset ℤ := Finset.Icc (-(4 * (U₀ : ℤ))) (4 * (U₀ : ℤ))
    let s : ℍ → ℂ := R15Gram.packet ε (R15Spec.profile U d) (Finset.Icc 1 ⌊2 * N₀⌋₊)
      (bilDiffCoeff χ W₁ W₂ B N₀ α β 1 u v)
    R15.costAt s s (lowHeight d N₀) (2 * highHeight d N₀) (c * u * v) ≤
      36 * heightK ^ 3 * Z ^ 2 * ((c : ℝ) * Q_pair)⁻¹ *
        ∑ w : (ZMod (c * u * v))ˣ,
          ∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max,
            ∑ k ∈ K_box, ∑ l ∈ K_box,
              if bilValid 1 c u v ε w r r' k l then
                gapWeightU B U₀ k ^ 2 * gapWeightU B U₀ l ^ 2 *
                  radWeightQ N₀ 1 c Q_pair r * radWeightQ N₀ 1 c Q_pair r'
              else 0 := by
  intro Q_pair Z R_max K_box s
  have hK1 := one_le_heightK
  have hNpos : 0 < N₀ := by linarith
  have hUpos : (0 : ℝ) < (U₀ : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hU₀
  have hcpos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hc
  set a := lowHeight d N₀
  set b := 2 * highHeight d N₀
  set q := c * u * v
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hq_ge : (c : ℝ) * Q_pair ≤ (q : ℝ) := by
    unfold q Q_pair; push_cast
    have huR : (U₀ : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu1
    have hvR : (U₀ : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv1
    calc
      (c : ℝ) * (U₀ : ℝ) ^ 2 = (c : ℝ) * (U₀ : ℝ) * (U₀ : ℝ) := by ring
      _ ≤ (c : ℝ) * (u : ℝ) * (v : ℝ) := by gcongr
  obtain ⟨ha, hab, hlog_le⟩ := R15.broad_heights hd hNpos
  have hba : b ≤ heightK ^ 2 * a := two_highHeight_le_heightK_sq hd hNpos
  have hZ_nn : 0 ≤ Z := by
    have := bilPacketConst_pos
    have := one_le_phaseFactorU (B := B) (N₀ := N₀) (α := α) (β := β) (U₀ := U₀) (by linarith) hNpos.le
    unfold Z; positivity
  have hs_cont : Continuous s := R15Gram.packet_continuous ε (R15Spec.profile_smooth U hd).continuous _ _
  have hs_eq_band : s = R15Gram.packet ε (R15Spec.profile U d) (R15.leftBand N₀)
      (bilDiffCoeff χ W₁ W₂ B N₀ α β 1 u v) := by
    funext z; unfold s R15Gram.packet; symm
    refine Finset.sum_subset ?_ ?_
    · intro m hm; obtain ⟨h1, h2⟩ := (R15.mem_leftBand hNpos).mp hm
      exact Finset.mem_Icc.mpr ⟨by exact_mod_cast (show (0 : ℝ) < (m : ℝ) by linarith), Nat.le_floor h2⟩
    · intro m _ hnot
      have hnot_mem : (m : ℝ) / N₀ ∉ Set.Icc (1 / 2 : ℝ) 2 := by
        intro hmem; apply hnot
        refine (R15.mem_leftBand hNpos).mpr ⟨?_, ?_⟩
        · have := (le_div_iff₀ hNpos).mp hmem.1; linarith
        · have := (div_le_iff₀ hNpos).mp hmem.2; linarith
      unfold bilDiffCoeff; rw [hχ_supp _ hnot_mem, zero_mul, zero_mul]
  have hs_supp : R15Gram.Supported s a b :=
    hs_eq_band ▸ R15Gram.packet_supported ε
      (R15.broad_scaled U hd hNpos fun _ hm => (R15.mem_leftBand hNpos).mp hm) _
  let F1 (w : (ZMod q)ˣ) : ℝ :=
    ∑ r ∈ Finset.Icc (-R_max) R_max, ∑ k ∈ K_box,
      if r ≡ ε * unitRep w [ZMOD ((c * v : ℕ) : ℤ)] ∧
         r + (c : ℤ) * k ≡ ε * unitRep w [ZMOD ((c * u : ℕ) : ℤ)] then
        gapWeightU B U₀ k ^ 2 * radWeightQ N₀ 1 c Q_pair r
      else 0
  let F2 (w : (ZMod q)ˣ) : ℝ :=
    ∑ r' ∈ Finset.Icc (-R_max) R_max, ∑ l ∈ K_box,
      if r' ≡ -ε * unitRep w⁻¹ [ZMOD ((c * v : ℕ) : ℤ)] ∧
         r' + (c : ℤ) * l ≡ -ε * unitRep w⁻¹ [ZMOD ((c * u : ℕ) : ℤ)] then
        gapWeightU B U₀ l ^ 2 * radWeightQ N₀ 1 c Q_pair r'
      else 0
  have hF1_nn (w : (ZMod q)ˣ) : 0 ≤ F1 w :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
      split_ifs
      · exact mul_nonneg (sq_nonneg _) (radWeightQ_pos _ _ _ _ _).le
      · exact le_rfl
  have hF2_nn (w : (ZMod q)ˣ) : 0 ≤ F2 w :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
      split_ifs
      · exact mul_nonneg (sq_nonneg _) (radWeightQ_pos _ _ _ _ _).le
      · exact le_rfl
  have hF_prod (w : (ZMod q)ˣ) :
      F1 w * F2 w =
        ∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max,
          ∑ k ∈ K_box, ∑ l ∈ K_box,
            if bilValid 1 c u v ε w r r' k l then
              gapWeightU B U₀ k ^ 2 * gapWeightU B U₀ l ^ 2 *
                radWeightQ N₀ 1 c Q_pair r * radWeightQ N₀ 1 c Q_pair r'
            else 0 := by
    unfold F1 F2
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r' _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => ?_
    unfold bilValid; simp only [Nat.cast_one, mul_one]
    by_cases h1 : r ≡ ε * unitRep w [ZMOD ((c * v : ℕ) : ℤ)] ∧
        r + (c : ℤ) * k ≡ ε * unitRep w [ZMOD ((c * u : ℕ) : ℤ)]
    · by_cases h2 : r' ≡ -ε * unitRep w⁻¹ [ZMOD ((c * v : ℕ) : ℤ)] ∧
          r' + (c : ℤ) * l ≡ -ε * unitRep w⁻¹ [ZMOD ((c * u : ℕ) : ℤ)]
      · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left ⟨h1.1, h1.2, h2.1, h2.2⟩]; ring
      · rw [ite_eq_left h1, ite_eq_right h2, mul_zero, ite_eq_right (fun h => h2 ⟨h.2.2.1, h.2.2.2⟩)]
    · rw [ite_eq_right h1, zero_mul, ite_eq_right (fun h => h1 ⟨h.1, h.2.1⟩)]
  have hx_int (w : (ZMod q)ˣ) (y : ℝ) (hy : y ∈ Set.Icc a b) :
      (∫ x, R15Gram.mixedKernel s s q w y x) ≤
        y * heightK * Z ^ 2 * (2 * heightK / (q : ℝ)) * (F1 w * F2 w) := by
    have hypos : 0 < y := ha.trans_le hy.1
    set Lx : ℝ := heightK / (q : ℝ)
    let Mval : ℝ := y * heightK * Z ^ 2 * (F1 w * F2 w)
    have hMval_nn : 0 ≤ Mval := mul_nonneg (by positivity) (mul_nonneg (hF1_nn w) (hF2_nn w))
    let maj (x : ℝ) : ℝ := (Set.Icc (-Lx) Lx).indicator (fun _ => Mval) x
    have hint_k := R15Gram.mixed_integrable ha hs_cont hs_cont hs_supp hs_supp w hypos
    have hint_maj : Integrable maj :=
      (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne)).integrable_indicator measurableSet_Icc
    have hmono : (∫ x, R15Gram.mixedKernel s s q w y x) ≤ ∫ x, maj x := by
      refine integral_mono hint_k hint_maj fun x => ?_
      by_cases hpos : 0 < R15Gram.mixedKernel s s q w y x
      · set Δ := (q : ℝ) ^ 2 * (x ^ 2 + y ^ 2)
        have hΔpos : 0 < Δ := by unfold Δ; positivity
        have hyΔ : y / Δ ∈ Set.Icc a b := by
          by_contra hne
          have h0 := hs_supp (R15Gram.point (R15Gram.shift q w⁻¹ - x / Δ) (y / Δ))
            (by rw [R15Gram.point_im _ (div_pos hypos hΔpos)]; exact hne)
          change 0 < ‖s _‖ * ‖s (R15Gram.point (R15Gram.shift q w⁻¹ - x / Δ) (y / Δ))‖ at hpos
          simp [h0] at hpos
        have hret := R15.return_of_band ha hqpos hK1 hba hy hyΔ
        have hx1 : |x| ≤ Lx := by
          have h1 := hret.hx; rw [abs_mul, abs_of_pos hqpos] at h1; exact (le_div_iff₀' hqpos).mpr h1
        have hx2 : |x / Δ| ≤ Lx := by
          have h1 := hret.ht; rw [abs_mul, abs_of_pos hqpos] at h1; exact (le_div_iff₀' hqpos).mpr h1
        have hΔ_inv : Δ⁻¹ ≤ heightK ^ 2 := by
          have h1 : y / Δ ≤ heightK ^ 2 * y :=
            hyΔ.2.trans (hba.trans (mul_le_mul_of_nonneg_left hy.1 (sq_nonneg heightK)))
          rw [div_eq_mul_inv] at h1
          exact le_of_mul_le_mul_left (show y * Δ⁻¹ ≤ y * heightK ^ 2 by linarith) hypos
        have hsqrt_prod : Real.sqrt y * Real.sqrt (y / Δ) ≤ y * heightK := by
          rw [Real.sqrt_div hypos.le, mul_div_assoc', ← sq (Real.sqrt y), Real.sq_sqrt hypos.le, div_eq_mul_inv]
          refine mul_le_mul_of_nonneg_left ?_ hypos.le
          rw [← Real.sqrt_inv]
          exact (Real.sqrt_le_sqrt hΔ_inv).trans_eq (Real.sqrt_sq (by linarith))
        obtain ⟨k₁, hk₁⟩ := shift_sub_unitRep_div w
        obtain ⟨k₂, hk₂⟩ := shift_sub_unitRep_div w⁻¹
        have hs1_eq : s (R15Gram.point (x - R15Gram.shift q w) y) =
            s (R15Gram.point (x - (unitRep w : ℝ) / (q : ℝ)) y) := by
          have harg : x - R15Gram.shift q w = (x - (unitRep w : ℝ) / (q : ℝ)) + ((-k₁ : ℤ) : ℝ) := by
            push_cast; linarith
          rw [harg]; exact packet_point_add_int_U _ _ _ _ (-k₁) hypos
        have hs2_eq : s (R15Gram.point (R15Gram.shift q w⁻¹ - x / Δ) (y / Δ)) =
            s (R15Gram.point (-(x / Δ) - (-1 : ℤ) * (unitRep w⁻¹ : ℝ) / (q : ℝ)) (y / Δ)) := by
          have harg : R15Gram.shift q w⁻¹ - x / Δ =
              (-(x / Δ) - ((-1 : ℤ) : ℝ) * (unitRep w⁻¹ : ℝ) / (q : ℝ)) + (k₂ : ℝ) := by
            push_cast; rw [neg_mul, one_mul, neg_div, sub_neg_eq_add]; linarith
          rw [harg]; exact packet_point_add_int_U _ _ _ _ k₂ (div_pos hypos hΔpos)
        have hb1 : ‖s (R15Gram.point (x - R15Gram.shift q w) y)‖ ≤ Real.sqrt y * Z * F1 w := by
          rw [hs1_eq]
          have hpk := bilDiff_packet_bound_U (α := α) (β := β)
            (z := x - (1 : ℤ) * (unitRep w : ℝ) / (q : ℝ))
            (ε := ε) hU₀ hu1 hu2 hv1 hv2 hB hN1 hN2 hKχ hKw hU hd hypos
            hχ hχ_supp hχ_deriv hW₁ hW₁_supp hW₁_deriv hW₂ hW₂_supp hW₂_deriv
          have hgrid := grid_sum_le_rk_sum_U (B := B) (N₀ := N₀) (x := x) (ε := ε) (sgn := 1) w
            hU₀ hc hu1 hu2 hv1 hv2 hN1 hε (by decide) hx1
          simp only [Int.cast_one, one_mul, mul_one] at hpk hgrid
          exact hpk.trans (mul_le_mul_of_nonneg_left hgrid (mul_nonneg (Real.sqrt_nonneg y) hZ_nn))
        have hb2 : ‖s (R15Gram.point (R15Gram.shift q w⁻¹ - x / Δ) (y / Δ))‖ ≤
            Real.sqrt (y / Δ) * Z * F2 w := by
          rw [hs2_eq]
          have hpk := bilDiff_packet_bound_U (α := α) (β := β)
            (z := -(x / Δ) - (-1 : ℤ) * (unitRep w⁻¹ : ℝ) / (q : ℝ))
            (ε := ε) hU₀ hu1 hu2 hv1 hv2 hB hN1 hN2 hKχ hKw hU hd (div_pos hypos hΔpos)
            hχ hχ_supp hχ_deriv hW₁ hW₁_supp hW₁_deriv hW₂ hW₂_supp hW₂_deriv
          have hgrid := grid_sum_le_rk_sum_U (B := B) (N₀ := N₀) (x := -(x / Δ)) (ε := ε) (sgn := -1) w⁻¹
            hU₀ hc hu1 hu2 hv1 hv2 hN1 hε (by decide) (by simpa only [abs_neg, Lx, q] using hx2)
          have heq_f2 :
              (∑ r ∈ Finset.Icc (-R_max) R_max, ∑ k ∈ K_box,
                if r ≡ ε * -1 * unitRep w⁻¹ [ZMOD ((c * v : ℕ) : ℤ)] ∧
                   r + (c : ℤ) * k ≡ ε * -1 * unitRep w⁻¹ [ZMOD ((c * u : ℕ) : ℤ)] then
                  gapWeightU B U₀ k ^ 2 * radWeightQ N₀ 1 c Q_pair r
                else 0) = F2 w := by
            unfold F2; refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun l _ => ?_
            have hneg : ε * -1 * unitRep w⁻¹ = -ε * unitRep w⁻¹ := by ring
            rw [hneg]
          dsimp only at hgrid; rw [heq_f2] at hgrid
          exact hpk.trans (mul_le_mul_of_nonneg_left hgrid (mul_nonneg (Real.sqrt_nonneg _) hZ_nn))
        unfold maj; rw [Set.indicator_of_mem (abs_le.mp hx1)]
        change ‖s (R15Gram.point (x - R15Gram.shift q w) y)‖ *
            ‖s (R15Gram.point (R15Gram.shift q w⁻¹ - x / Δ) (y / Δ))‖ ≤ Mval
        calc
          _ ≤ (Real.sqrt y * Z * F1 w) * (Real.sqrt (y / Δ) * Z * F2 w) :=
            mul_le_mul hb1 hb2 (norm_nonneg _) ((norm_nonneg _).trans hb1)
          _ = (Real.sqrt y * Real.sqrt (y / Δ)) * (Z ^ 2 * (F1 w * F2 w)) := by ring
          _ ≤ (y * heightK) * (Z ^ 2 * (F1 w * F2 w)) :=
            mul_le_mul_of_nonneg_right hsqrt_prod (mul_nonneg (sq_nonneg Z) (mul_nonneg (hF1_nn w) (hF2_nn w)))
          _ = Mval := by unfold Mval; ring
      · exact (le_of_not_gt hpos).trans (Set.indicator_nonneg (fun _ _ => hMval_nn) x)
    refine hmono.trans ?_
    have hLx_nn : 0 ≤ Lx := by unfold Lx; positivity
    unfold maj
    rw [integral_indicator measurableSet_Icc, setIntegral_const, Measure.real_def,
      Real.volume_Icc, ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
    unfold Mval Lx; ring_nf; exact le_rfl
  have hy_int (w : (ZMod q)ˣ) :
      (∫ y in Set.Icc a b, (y ^ 2)⁻¹ * ∫ x, R15Gram.mixedKernel s s q w y x) ≤
        36 * heightK ^ 3 * Z ^ 2 * ((c : ℝ) * Q_pair)⁻¹ * (F1 w * F2 w) := by
    have hf := R15Gram.mixed_orbital_integrable ha hs_cont hs_cont hs_supp hs_supp w
    set Cw : ℝ := heightK * Z ^ 2 * (2 * heightK / (q : ℝ)) * (F1 w * F2 w)
    have hCw_nn : 0 ≤ Cw := mul_nonneg (by positivity) (mul_nonneg (hF1_nn w) (hF2_nn w))
    have hcont_inv : ContinuousOn (fun y : ℝ => y⁻¹) (Set.Icc a b) :=
      continuousOn_inv₀.mono fun y hy => (ha.trans_le hy.1).ne'
    have hint_inv : IntegrableOn (fun y : ℝ => Cw * y⁻¹) (Set.Icc a b) :=
      (continuousOn_const.mul hcont_inv).integrableOn_Icc
    have hmono_y :
        (∫ y in Set.Icc a b, (y ^ 2)⁻¹ * ∫ x, R15Gram.mixedKernel s s q w y x) ≤
          ∫ y in Set.Icc a b, Cw * y⁻¹ := by
      refine integral_mono_ae hf hint_inv ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      have hypos : 0 < y := ha.trans_le hy.1
      refine (mul_le_mul_of_nonneg_left (hx_int w y hy) (by positivity)).trans_eq ?_
      unfold Cw; field_simp [hypos.ne', hqpos.ne']
    have hlog_eq : (∫ y in Set.Icc a b, y⁻¹) = Real.log (b / a) := by
      have h1 : (∫ y in Set.Icc a b, y⁻¹) = ∫ y in a..b, y⁻¹ := by
        rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo, integral_Icc_eq_integral_Ioo]
      rw [h1]
      have hderiv : ∀ y ∈ Set.uIcc a b, HasDerivAt Real.log y⁻¹ y := by
        intro y hy
        rw [Set.uIcc_of_le hab] at hy
        exact Real.hasDerivAt_log (ha.trans_le hy.1).ne'
      have hint : IntervalIntegrable (fun y : ℝ => y⁻¹) volume a b := by
        have hcont : ContinuousOn (fun y : ℝ => y⁻¹) (Set.uIcc a b) :=
          continuousOn_id.inv₀ fun y hy => by
            rw [Set.uIcc_of_le hab] at hy
            exact (ha.trans_le hy.1).ne'
        exact hcont.intervalIntegrable
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
        Real.log_div (ha.trans_le hab).ne' ha.ne']
    refine hmono_y.trans ?_
    rw [integral_const_mul, hlog_eq]
    have hq_inv : (q : ℝ)⁻¹ ≤ ((c : ℝ) * Q_pair)⁻¹ := inv_anti₀ (by positivity) hq_ge
    have hK_le : heightK ^ 2 ≤ heightK ^ 3 := by rw [pow_succ]; exact le_mul_of_one_le_right (sq_nonneg _) hK1
    have hlog_nn : 0 ≤ Real.log (b / a) := Real.log_nonneg ((one_le_div ha).mpr hab)
    have hF_nn : 0 ≤ F1 w * F2 w := mul_nonneg (hF1_nn w) (hF2_nn w)
    calc
      Cw * Real.log (b / a)
          = Real.log (b / a) * (2 * heightK ^ 2) * Z ^ 2 * (q : ℝ)⁻¹ * (F1 w * F2 w) := by
            unfold Cw; rw [div_eq_mul_inv]; ring
      _ ≤ 18 * (2 * heightK ^ 3) * Z ^ 2 * ((c : ℝ) * Q_pair)⁻¹ * (F1 w * F2 w) := by gcongr
      _ = 36 * heightK ^ 3 * Z ^ 2 * ((c : ℝ) * Q_pair)⁻¹ * (F1 w * F2 w) := by ring
  unfold R15.costAt
  refine (Finset.sum_le_sum fun w _ => hy_int w).trans_eq ?_
  rw [← Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun w _ => hF_prod w



/-! ### 4. Per-`c` pair-averaged combinatorial bounds (Cases A, B, C1, C2, `scale = 1`) -/

theorem card_units_bilValid1_le {c u v : ℕ} {ε : ℤ} [NeZero (c * u * v)]
    (hc : 1 ≤ c) (hcop : u.Coprime v) (hε : |ε| = 1) (r r' k l : ℤ) :
    ((Finset.univ : Finset (ZMod (c * u * v))ˣ).filter
      (fun w => bilValid 1 c u v ε w r r' k l)).card ≤ 1 := by
  have hsub :
      (Finset.univ : Finset (ZMod (c * u * v))ˣ).filter (fun w => bilValid 1 c u v ε w r r' k l) ⊆
      (Finset.univ : Finset (ZMod (c * u * v))ˣ).filter (fun w =>
        r ≡ ε * (1 : ℤ) * unitRep w [ZMOD ((c * v : ℕ) : ℤ)] ∧
        r + (c : ℤ) * k ≡ ε * (1 : ℤ) * unitRep w [ZMOD ((c * u : ℕ) : ℤ)]) :=
    fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ w, (Finset.mem_filter.mp hw).2.1, (Finset.mem_filter.mp hw).2.2.1⟩
  exact (Finset.card_le_card hsub).trans (card_units_congruence_le hc hcop le_rfl hε)

theorem natAbs_Mv1_le {R_max r r' : ℤ} (hR : 0 ≤ R_max)
    (hr : r ∈ Finset.Icc (-R_max) R_max) (hr' : r' ∈ Finset.Icc (-R_max) R_max) :
    (r * r' + 1).natAbs ≤ R_max.toNat ^ 2 + 1 := by
  have hr1 := Finset.mem_Icc.mp hr; have hr2 := Finset.mem_Icc.mp hr'
  have habs1 : r.natAbs ≤ R_max.toNat := by omega
  have habs2 : r'.natAbs ≤ R_max.toNat := by omega
  have hprod : (r * r').natAbs ≤ R_max.toNat ^ 2 := by
    rw [Int.natAbs_mul, sq]; exact Nat.mul_le_mul habs1 habs2
  have htri : (r * r' + 1).natAbs ≤ (r * r').natAbs + 1 := Int.natAbs_add_le _ _
  omega

theorem natAbs_Mu1_le {U₀ c : ℕ} {R_max r r' k l : ℤ}
    (hR : 4 * (c : ℤ) * (U₀ : ℤ) ≤ R_max)
    (hr : r ∈ Finset.Icc (-R_max) R_max) (hr' : r' ∈ Finset.Icc (-R_max) R_max)
    (hk : k ∈ Finset.Icc (-(4 * (U₀ : ℤ))) (4 * (U₀ : ℤ)))
    (hl : l ∈ Finset.Icc (-(4 * (U₀ : ℤ))) (4 * (U₀ : ℤ))) :
    ((r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + 1).natAbs ≤ 4 * R_max.toNat ^ 2 + 1 := by
  have hr1 := Finset.mem_Icc.mp hr; have hr2 := Finset.mem_Icc.mp hr'
  have hk1 := Finset.mem_Icc.mp hk; have hl1 := Finset.mem_Icc.mp hl
  have hR_nn : 0 ≤ R_max := le_trans (by positivity) hR
  have hck : |(c : ℤ) * k| ≤ R_max := by
    rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg c)]
    have hka : |k| ≤ 4 * (U₀ : ℤ) := abs_le.mpr hk1
    calc (c : ℤ) * |k| ≤ (c : ℤ) * (4 * (U₀ : ℤ)) := mul_le_mul_of_nonneg_left hka (Int.natCast_nonneg c)
      _ = 4 * (c : ℤ) * (U₀ : ℤ) := by ring
      _ ≤ R_max := hR
  have hcl : |(c : ℤ) * l| ≤ R_max := by
    rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg c)]
    have hla : |l| ≤ 4 * (U₀ : ℤ) := abs_le.mpr hl1
    calc (c : ℤ) * |l| ≤ (c : ℤ) * (4 * (U₀ : ℤ)) := mul_le_mul_of_nonneg_left hla (Int.natCast_nonneg c)
      _ = 4 * (c : ℤ) * (U₀ : ℤ) := by ring
      _ ≤ R_max := hR
  have hR_eq : (R_max.toNat : ℤ) = R_max := Int.toNat_of_nonneg hR_nn
  have hs1 : (r + (c : ℤ) * k).natAbs ≤ 2 * R_max.toNat := by
    have h1 : |r + (c : ℤ) * k| ≤ 2 * R_max := by
      have := abs_add_le r ((c : ℤ) * k); have := abs_le.mpr hr1; linarith
    have h2 : ((r + (c : ℤ) * k).natAbs : ℤ) ≤ 2 * R_max := by
      simpa [Int.natCast_natAbs] using h1
    omega
  have hs2 : (r' + (c : ℤ) * l).natAbs ≤ 2 * R_max.toNat := by
    have h1 : |r' + (c : ℤ) * l| ≤ 2 * R_max := by
      have := abs_add_le r' ((c : ℤ) * l); have := abs_le.mpr hr2; linarith
    have h2 : ((r' + (c : ℤ) * l).natAbs : ℤ) ≤ 2 * R_max := by
      simpa [Int.natCast_natAbs] using h1
    omega
  have hprod : ((r + (c : ℤ) * k) * (r' + (c : ℤ) * l)).natAbs ≤ 4 * R_max.toNat ^ 2 := by
    rw [Int.natAbs_mul]
    calc _ ≤ (2 * R_max.toNat) * (2 * R_max.toNat) := Nat.mul_le_mul hs1 hs2
      _ = 4 * R_max.toNat ^ 2 := by ring
  have htri := Int.natAbs_add_le ((r + (c : ℤ) * k) * (r' + (c : ℤ) * l)) 1
  omega

theorem bilDiff_pairs_caseA_le {U₀ c X τ_div : ℕ} {B N₀ : ℝ}
    (hU₀ : 1 ≤ U₀) (hc : 1 ≤ c) (hB1 : 1 ≤ B) (hN1 : 1 ≤ N₀)
    (Pairs : Finset (ℕ × ℕ))
    (hPairs : ∀ p ∈ Pairs, U₀ ≤ p.1 ∧ p.1 ≤ 4 * U₀ ∧ U₀ ≤ p.2 ∧ p.2 ≤ 4 * U₀ ∧ p.1.Coprime p.2)
    (εp : (ℕ × ℕ) → ℤ) (hεp : ∀ p ∈ Pairs, |εp p| = 1)
    (hX2 : 4 * (⌈64 * heightK * (c : ℝ) * (U₀ : ℝ) ^ 2⌉).toNat ^ 2 + 1 ≤ X)
    (hτ : ∀ m : ℕ, 0 < m → m ≤ X → m.divisors.card ≤ τ_div) :
    let Q_pair : ℝ := (U₀ : ℝ) ^ 2
    let R_max : ℤ := ⌈64 * heightK * (c : ℝ) * Q_pair⌉
    let K_box : Finset ℤ := Finset.Icc (-(4 * (U₀ : ℤ))) (4 * (U₀ : ℤ))
    let R_star : ℝ := 32 * (c : ℝ) * Q_pair / N₀
    (∑ p ∈ Pairs,
      if hq : c * p.1 * p.2 ≠ 0 then
        haveI : NeZero (c * p.1 * p.2) := ⟨hq⟩
        ∑ w : (ZMod (c * p.1 * p.2))ˣ,
          ∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max,
            ∑ k ∈ K_box, ∑ l ∈ K_box,
              if bilValid 1 c p.1 p.2 (εp p) w r r' k l ∧
                  r * r' + 1 ≠ 0 ∧ (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + 1 ≠ 0 then
                gapWeightU B U₀ k ^ 2 * gapWeightU B U₀ l ^ 2 *
                  radWeightQ N₀ 1 c Q_pair r * radWeightQ N₀ 1 c Q_pair r'
              else 0
      else 0) ≤
    (τ_div : ℝ) ^ 2 * (49 * max 1 ((U₀ : ℝ) / B)) ^ 2 *
      ((if c ∣ 1 then 2 * (4 * heightK + 1 + 8 * R_star) else 0) +
        (if c ≤ 2 then 2 * (τ_div : ℝ) else 0) +
        36 * heightK ^ 2 * (τ_div : ℝ) / (c : ℝ) +
        288 * heightK * (τ_div : ℝ) * (R_star / (c : ℝ)) +
        512 * (τ_div : ℝ) * (R_star ^ 2 / (c : ℝ))) := by
  intro Q_pair R_max K_box R_star
  have hK1 := one_le_heightK
  have hNpos : 0 < N₀ := by linarith
  have hQpos : 0 < Q_pair := by
    have : (0 : ℝ) < (U₀ : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hU₀
    unfold Q_pair; positivity
  have hRmax_nn : 0 ≤ R_max := Int.ceil_nonneg (by positivity)
  have hR_ge : 4 * (c : ℤ) * (U₀ : ℤ) ≤ R_max := by
    have h1 : (4 * (c : ℤ) * (U₀ : ℤ) : ℝ) ≤ 64 * heightK * (c : ℝ) * Q_pair := by
      unfold Q_pair; push_cast
      have hU1 : (1 : ℝ) ≤ (U₀ : ℝ) := by exact_mod_cast hU₀
      have hU12 : (U₀ : ℝ) ≤ (U₀ : ℝ) ^ 2 := by nlinarith
      have hc_nn : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
      have h4_64 : (4 : ℝ) ≤ 64 * heightK := by linarith
      calc
        4 * (c : ℝ) * (U₀ : ℝ) ≤ (64 * heightK) * (c : ℝ) * (U₀ : ℝ) := by gcongr
        _ ≤ (64 * heightK) * (c : ℝ) * (U₀ : ℝ) ^ 2 := by gcongr
    exact_mod_cast h1.trans (Int.le_ceil _)
  let cntA (r r' k l : ℤ) : ℝ :=
    ∑ p ∈ Pairs,
      if hq : c * p.1 * p.2 ≠ 0 then
        haveI : NeZero (c * p.1 * p.2) := ⟨hq⟩
        (((Finset.univ : Finset (ZMod (c * p.1 * p.2))ˣ).filter
          (fun w => bilValid 1 c p.1 p.2 (εp p) w r r' k l ∧
            r * r' + 1 ≠ 0 ∧ (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + 1 ≠ 0)).card : ℝ)
      else 0
  have hswap :
      (∑ p ∈ Pairs,
        if hq : c * p.1 * p.2 ≠ 0 then
          haveI : NeZero (c * p.1 * p.2) := ⟨hq⟩
          ∑ w : (ZMod (c * p.1 * p.2))ˣ,
            ∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max,
              ∑ k ∈ K_box, ∑ l ∈ K_box,
                if bilValid 1 c p.1 p.2 (εp p) w r r' k l ∧
                    r * r' + 1 ≠ 0 ∧ (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + 1 ≠ 0 then
                  gapWeightU B U₀ k ^ 2 * gapWeightU B U₀ l ^ 2 *
                    radWeightQ N₀ 1 c Q_pair r * radWeightQ N₀ 1 c Q_pair r'
                else 0
        else 0) =
      ∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max,
        ∑ k ∈ K_box, ∑ l ∈ K_box,
          cntA r r' k l * (gapWeightU B U₀ k ^ 2 * gapWeightU B U₀ l ^ 2 *
            radWeightQ N₀ 1 c Q_pair r * radWeightQ N₀ 1 c Q_pair r') := by
    have hinner (p : ℕ × ℕ) :
        (if hq : c * p.1 * p.2 ≠ 0 then
          haveI : NeZero (c * p.1 * p.2) := ⟨hq⟩
          ∑ w : (ZMod (c * p.1 * p.2))ˣ,
            ∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max,
              ∑ k ∈ K_box, ∑ l ∈ K_box,
                if bilValid 1 c p.1 p.2 (εp p) w r r' k l ∧
                    r * r' + 1 ≠ 0 ∧ (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + 1 ≠ 0 then
                  gapWeightU B U₀ k ^ 2 * gapWeightU B U₀ l ^ 2 *
                    radWeightQ N₀ 1 c Q_pair r * radWeightQ N₀ 1 c Q_pair r'
                else 0
        else 0) =
        ∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max,
          ∑ k ∈ K_box, ∑ l ∈ K_box,
            (if hq : c * p.1 * p.2 ≠ 0 then
              haveI : NeZero (c * p.1 * p.2) := ⟨hq⟩
              (((Finset.univ : Finset (ZMod (c * p.1 * p.2))ˣ).filter
                (fun w => bilValid 1 c p.1 p.2 (εp p) w r r' k l ∧
                  r * r' + 1 ≠ 0 ∧ (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + 1 ≠ 0)).card : ℝ)
            else 0) * (gapWeightU B U₀ k ^ 2 * gapWeightU B U₀ l ^ 2 *
              radWeightQ N₀ 1 c Q_pair r * radWeightQ N₀ 1 c Q_pair r') := by
      split_ifs with hq
      · let : NeZero (c * p.1 * p.2) := ⟨hq⟩
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r' _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      · simp
    simp_rw [hinner]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r' _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.sum_mul]
  rw [hswap]
  have hcntA (r : ℤ) (hr : r ∈ Finset.Icc (-R_max) R_max)
      (r' : ℤ) (hr' : r' ∈ Finset.Icc (-R_max) R_max)
      (k : ℤ) (hk : k ∈ K_box) (l : ℤ) (hl : l ∈ K_box) :
      cntA r r' k l ≤ if ((c : ℤ) ∣ r * r' + 1) ∧ r * r' + 1 ≠ 0 then (τ_div : ℝ) ^ 2 else 0 := by
    set Mv : ℤ := r * r' + 1
    set Mu : ℤ := (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + 1
    by_cases hcond : ((c : ℤ) ∣ Mv) ∧ Mv ≠ 0 ∧ Mu ≠ 0
    · rw [ite_eq_left ⟨hcond.1, hcond.2.1⟩]
      set Iuv := Finset.Icc U₀ (4 * U₀)
      set Uset := Iuv.filter (fun u : ℕ => (u : ℤ) ∣ Mu)
      set Vset := Iuv.filter (fun v : ℕ => (v : ℤ) ∣ Mv)
      have hU_card : Uset.card ≤ τ_div :=
        card_int_divisors_le hcond.2.2 ((natAbs_Mu1_le hR_ge hr hr' hk hl).trans hX2) hτ Iuv
      have hV_card : Vset.card ≤ τ_div :=
        card_int_divisors_le hcond.2.1
          ((natAbs_Mv1_le hRmax_nn hr hr').trans (by unfold R_max Q_pair at *; omega)) hτ Iuv
      let Good := Pairs.filter (fun p => p.1 ∈ Uset ∧ p.2 ∈ Vset)
      have hGood_card : Good.card ≤ τ_div ^ 2 := by
        have hsub : Good ⊆ Uset ×ˢ Vset := fun p hp => Finset.mem_product.mpr (Finset.mem_filter.mp hp).2
        calc Good.card ≤ (Uset ×ˢ Vset).card := Finset.card_le_card hsub
          _ = Uset.card * Vset.card := Finset.card_product _ _
          _ ≤ τ_div * τ_div := Nat.mul_le_mul hU_card hV_card
          _ = τ_div ^ 2 := by ring
      have hterm (p : ℕ × ℕ) (hp : p ∈ Pairs) :
          (if hq : c * p.1 * p.2 ≠ 0 then
            haveI : NeZero (c * p.1 * p.2) := ⟨hq⟩
            (((Finset.univ : Finset (ZMod (c * p.1 * p.2))ˣ).filter
              (fun w => bilValid 1 c p.1 p.2 (εp p) w r r' k l ∧ Mv ≠ 0 ∧ Mu ≠ 0)).card : ℝ)
          else 0) ≤ if p ∈ Good then (1 : ℝ) else 0 := by
        have hpr := hPairs p hp
        have hu_mem : p.1 ∈ Iuv := Finset.mem_Icc.mpr ⟨hpr.1, hpr.2.1⟩
        have hv_mem : p.2 ∈ Iuv := Finset.mem_Icc.mpr ⟨hpr.2.2.1, hpr.2.2.2.1⟩
        split_ifs with hq hG
        · let : NeZero (c * p.1 * p.2) := ⟨hq⟩
          have hsub :
              (Finset.univ : Finset (ZMod (c * p.1 * p.2))ˣ).filter
                (fun w => bilValid 1 c p.1 p.2 (εp p) w r r' k l ∧ Mv ≠ 0 ∧ Mu ≠ 0) ⊆
              (Finset.univ : Finset (ZMod (c * p.1 * p.2))ˣ).filter
                (fun w => bilValid 1 c p.1 p.2 (εp p) w r r' k l) :=
            fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ w, (Finset.mem_filter.mp hw).2.1⟩
          exact_mod_cast (Finset.card_le_card hsub).trans
            (card_units_bilValid1_le hc hpr.2.2.2.2 (hεp p hp) r r' k l)
        · let : NeZero (c * p.1 * p.2) := ⟨hq⟩
          have hemp :
              (Finset.univ : Finset (ZMod (c * p.1 * p.2))ˣ).filter
                (fun w => bilValid 1 c p.1 p.2 (εp p) w r r' k l ∧ Mv ≠ 0 ∧ Mu ≠ 0) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]; intro w hw
            have hv := (Finset.mem_filter.mp hw).2.1
            have hd_v : (p.2 : ℤ) ∣ Mv := by
              have := bilValid_dvd_rr' (hεp p hp) hv
              simp only [Nat.cast_one, one_pow] at this
              exact dvd_trans ⟨(c : ℤ), by push_cast; ring⟩ this
            have hd_u : (p.1 : ℤ) ∣ Mu := by
              have := bilValid_dvd_ss' (hεp p hp) hv
              simp only [Nat.cast_one, one_pow] at this
              exact dvd_trans ⟨(c : ℤ), by push_cast; ring⟩ this
            exact hG (Finset.mem_filter.mpr ⟨hp, Finset.mem_filter.mpr ⟨hu_mem, hd_u⟩,
              Finset.mem_filter.mpr ⟨hv_mem, hd_v⟩⟩)
          rw [hemp, Finset.card_empty, Nat.cast_zero]
        · exact Nat.cast_nonneg _
        · exact le_rfl
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.sum_filter, show Pairs.filter (fun p => p ∈ Good) = Good by
        ext p; simp only [Finset.mem_filter, and_iff_right_iff_imp]; intro h; exact (Finset.mem_filter.mp h).1,
        Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast hGood_card
    · have hzero : cntA r r' k l = 0 := by
        refine Finset.sum_eq_zero fun p hp => ?_
        split_ifs with hq
        · let : NeZero (c * p.1 * p.2) := ⟨hq⟩
          have hemp :
              (Finset.univ : Finset (ZMod (c * p.1 * p.2))ˣ).filter
                (fun w => bilValid 1 c p.1 p.2 (εp p) w r r' k l ∧ Mv ≠ 0 ∧ Mu ≠ 0) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]; intro w hw
            have hwf := (Finset.mem_filter.mp hw).2
            have hdc : (c : ℤ) ∣ Mv := by
              have := bilValid_dvd_rr' (hεp p hp) hwf.1
              simp only [Nat.cast_one, one_pow] at this
              exact dvd_trans ⟨(p.2 : ℤ), by push_cast; ring⟩ this
            exact hcond ⟨hdc, hwf.2.1, hwf.2.2⟩
          rw [hemp, Finset.card_empty, Nat.cast_zero]
        · rfl
      rw [hzero]; split_ifs <;> positivity
  have h1 :
      (∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max,
        ∑ k ∈ K_box, ∑ l ∈ K_box,
          cntA r r' k l * (gapWeightU B U₀ k ^ 2 * gapWeightU B U₀ l ^ 2 *
            radWeightQ N₀ 1 c Q_pair r * radWeightQ N₀ 1 c Q_pair r')) ≤
      (τ_div : ℝ) ^ 2 * (∑ k ∈ K_box, gapWeightU B U₀ k ^ 2) ^ 2 *
        (∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max,
          if ((c : ℤ) ∣ r * r' + 1) ∧ r * r' + 1 ≠ 0 then
            radWeightQ N₀ 1 c Q_pair r * radWeightQ N₀ 1 c Q_pair r'
          else 0) := by
    have hstep :
        (∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max,
          ∑ k ∈ K_box, ∑ l ∈ K_box,
            cntA r r' k l * (gapWeightU B U₀ k ^ 2 * gapWeightU B U₀ l ^ 2 *
              radWeightQ N₀ 1 c Q_pair r * radWeightQ N₀ 1 c Q_pair r')) ≤
        ∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max,
          ∑ k ∈ K_box, ∑ l ∈ K_box,
            (if ((c : ℤ) ∣ r * r' + 1) ∧ r * r' + 1 ≠ 0 then (τ_div : ℝ) ^ 2 else 0) *
              (gapWeightU B U₀ k ^ 2 * gapWeightU B U₀ l ^ 2 *
                radWeightQ N₀ 1 c Q_pair r * radWeightQ N₀ 1 c Q_pair r') :=
      Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun r' hr' =>
        Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun l hl =>
          mul_le_mul_of_nonneg_right (hcntA r hr r' hr' k hk l hl)
            (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
              (radWeightQ_pos _ _ _ _ _).le) (radWeightQ_pos _ _ _ _ _).le)
    refine hstep.trans_eq ?_
    have hkl : (∑ k ∈ K_box, gapWeightU B U₀ k ^ 2) ^ 2 =
        ∑ k ∈ K_box, ∑ l ∈ K_box, gapWeightU B U₀ k ^ 2 * gapWeightU B U₀ l ^ 2 := by
      rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by rw [Finset.mul_sum]
    rw [hkl, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r' _ => ?_
    by_cases hcrr : ((c : ℤ) ∣ r * r' + 1) ∧ r * r' + 1 ≠ 0
    · simp only [ite_eq_left hcrr]
      rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun l _ => by ring
    · simp only [ite_eq_right hcrr, zero_mul, mul_zero, Finset.sum_const_zero]
  refine h1.trans ?_
  have hg_sq : (∑ k ∈ K_box, gapWeightU B U₀ k ^ 2) ^ 2 ≤ (49 * max 1 ((U₀ : ℝ) / B)) ^ 2 :=
    pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sum_gapWeightU_sq_le hU₀ hB1) 2
  have hhyp := sum_radWeightQ_hyperbola_le (N₀ := N₀) (Q_lev := Q_pair) (scale := 1) (c := c)
    (X := X) (τ_div := τ_div) (R_max := R_max) hNpos hQpos le_rfl hc hRmax_nn
    (by unfold R_max Q_pair at *; omega) hτ
  simp only [Nat.cast_one, one_pow, mul_one] at hhyp
  have hrr_nn : 0 ≤ ∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max,
      if ((c : ℤ) ∣ r * r' + 1) ∧ r * r' + 1 ≠ 0 then
        radWeightQ N₀ 1 c Q_pair r * radWeightQ N₀ 1 c Q_pair r'
      else 0 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
      split_ifs
      · exact mul_nonneg (radWeightQ_pos _ _ _ _ _).le (radWeightQ_pos _ _ _ _ _).le
      · exact le_rfl
  gcongr


end PascadiTwf.Bilinear
end
