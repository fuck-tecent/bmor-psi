import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack12
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack23
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack25
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack30

/-
Machine-merged proof bundle for task L-goldbach-blue-kloosterman-modulation-v2 (file 50 of 64).
The licence text is the file LICENSE at the root of this repository.
-/

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/FixedIndex/SieveMass.lean (this project)
section
namespace BlueMod.FI.Sieve

open MeasureTheory Set BlueMod.FI

noncomputable def WS (R m L : ℕ) : ℝ :=
  ∑ i ∈ Finset.range L, (if R ∣ i + 1 then
    ‖S (i+1) (m : ZMod (i+1)) (m : ZMod (i+1))‖ / ((i+1 : ℕ) : ℝ) else 0)

def MassProductFixed (Mo : SpecModel) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ (R : ℕ) (n : ℤ) (T U : ℝ), 0 < R → n ≠ 0 → 1 ≤ T →
    ∫ r in Iic (1 / 4 + T ^ 2), sechW r ∂(Mo.μ R {n} one U) ≤
      C * (1 + T) ^ 2 * ((R : ℝ) * n.natAbs) ^ δ *
        (1 + Real.sqrt ((Nat.gcd R n.natAbs : ℝ) * n.natAbs) / R)

def MassFixedWindow (Mo : SpecModel) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C T₀ : ℝ, 0 < C ∧ ∀ (R : ℕ) (n : ℤ) (T U : ℝ), 0 < R → n ≠ 0 → T₀ ≤ T →
    ((n.natAbs : ℝ) + 1) ^ δ ≤ T →
    ∫ r in Ioc (1 / 4 + T ^ 2) (1 / 4 + (2 * T) ^ 2), sechW r ∂(Mo.μ R {n} one U) ≤
      C * T ^ 2 * T ^ δ * (1 + Real.sqrt ((⌈(n.natAbs : ℝ) * T ^ (δ - 2)⌉₊ : ℝ) / n.natAbs) *
        WS R n.natAbs ⌈(n.natAbs : ℝ) * T ^ (δ - 2)⌉₊)

lemma WS_le (δ : ℝ) (hδ : 0 < δ) : ∃ K : ℝ, 0 < K ∧ ∀ (R m L : ℕ), 0 < R → 0 < m →
    WS R m L ≤ K * ((R : ℝ) * m * (L + 1)) ^ δ * Real.sqrt (Exc.gR R m * L) / R :=
  Exc.weil_count' δ hδ

lemma window_arith {C Kw t m g R δ W V Lr : ℝ} (hC : 0 < C) (hKw : 0 < Kw) (ht : 1 ≤ t)
    (hm : 1 ≤ m) (hg0 : 0 ≤ g) (hgm : g ≤ m) (hR : 1 ≤ R) (hL0 : 0 ≤ Lr)
    (hLx : Lr ≤ 1 + m * t ^ (δ - 2)) (hV : 1 ≤ V) (hδ : 0 < δ)
    (hWS : W ≤ Kw * V * Real.sqrt (g * Lr) / R) :
    C * t ^ 2 * t ^ δ * (1 + Real.sqrt (Lr / m) * W) ≤
      C * (1 + Kw) * V * t ^ (2 * δ) * (t ^ 2 + Real.sqrt (g * m) / R) := by
  have ht0 : 0 < t := by linarith
  have hm0 : 0 < m := by linarith
  have hR0 : 0 < R := by linarith
  have hb0 : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm0
  have ha0 : 0 ≤ Real.sqrt g := Real.sqrt_nonneg g
  have hab : Real.sqrt g ≤ Real.sqrt m := Real.sqrt_le_sqrt hgm
  have hbb : Real.sqrt m * Real.sqrt m = m := Real.mul_self_sqrt hm0.le
  have hss : Real.sqrt Lr * Real.sqrt Lr = Lr := Real.mul_self_sqrt hL0
  have e1 : Real.sqrt (Lr / m) = Real.sqrt Lr / Real.sqrt m := Real.sqrt_div hL0 m
  have e2 : Real.sqrt (g * Lr) = Real.sqrt g * Real.sqrt Lr := Real.sqrt_mul hg0 Lr
  have e3 : Real.sqrt (g * m) = Real.sqrt g * Real.sqrt m := Real.sqrt_mul hg0 m
  have hbR : 0 < Real.sqrt m * R := mul_pos hb0 hR0
  have hq0 : 0 ≤ Real.sqrt g / (Real.sqrt m * R) := div_nonneg ha0 hbR.le
  have hq1 : Real.sqrt g / (Real.sqrt m * R) ≤ 1 := by
    rw [div_le_one hbR]
    calc Real.sqrt g ≤ Real.sqrt m := hab
      _ ≤ Real.sqrt m * R := le_mul_of_one_le_right hb0.le hR
  have hG0 : 0 ≤ Real.sqrt (g * m) / R := div_nonneg (Real.sqrt_nonneg _) hR0.le
  have hqG : m * (Real.sqrt g / (Real.sqrt m * R)) = Real.sqrt (g * m) / R := by
    calc m * (Real.sqrt g / (Real.sqrt m * R))
        = (Real.sqrt m * Real.sqrt m) * (Real.sqrt g / (Real.sqrt m * R)) := by rw [hbb]
      _ = Real.sqrt (g * m) / R := by rw [e3]; field_simp
  have hy0 : 0 ≤ t ^ (δ - 2) := Real.rpow_nonneg ht0.le _
  have hlin : Lr * (Real.sqrt g / (Real.sqrt m * R)) ≤ 1 + t ^ (δ - 2) * (Real.sqrt (g * m) / R) := by
    have h1 : Lr * (Real.sqrt g / (Real.sqrt m * R)) ≤
        (1 + m * t ^ (δ - 2)) * (Real.sqrt g / (Real.sqrt m * R)) := mul_le_mul_of_nonneg_right hLx hq0
    have h2 : (1 + m * t ^ (δ - 2)) * (Real.sqrt g / (Real.sqrt m * R)) =
        Real.sqrt g / (Real.sqrt m * R) + t ^ (δ - 2) * (m * (Real.sqrt g / (Real.sqrt m * R))) := by
      ring
    rw [h2, hqG] at h1
    linarith
  have hV0 : 0 ≤ V := by linarith
  have hKV : 0 ≤ Kw * V := by positivity
  have hsW : Real.sqrt (Lr / m) * W ≤ Kw * V * (1 + t ^ (δ - 2) * (Real.sqrt (g * m) / R)) := by
    have hs0 : 0 ≤ Real.sqrt (Lr / m) := Real.sqrt_nonneg _
    have h1 := mul_le_mul_of_nonneg_left hWS hs0
    have h2 : Real.sqrt (Lr / m) * (Kw * V * Real.sqrt (g * Lr) / R) =
        Kw * V * (Lr * (Real.sqrt g / (Real.sqrt m * R))) := by
      rw [e1, e2]
      calc Real.sqrt Lr / Real.sqrt m * (Kw * V * (Real.sqrt g * Real.sqrt Lr) / R)
          = Kw * V * ((Real.sqrt Lr * Real.sqrt Lr) * (Real.sqrt g / (Real.sqrt m * R))) := by
            field_simp
        _ = Kw * V * (Lr * (Real.sqrt g / (Real.sqrt m * R))) := by rw [hss]
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hlin hKV)
  have hY1 : 1 ≤ V * (1 + t ^ (δ - 2) * (Real.sqrt (g * m) / R)) :=
    one_le_mul_of_one_le_of_one_le hV (le_add_of_nonneg_right (mul_nonneg hy0 hG0))
  have hstep : 1 + Real.sqrt (Lr / m) * W ≤
      (1 + Kw) * V * (1 + t ^ (δ - 2) * (Real.sqrt (g * m) / R)) := by
    calc 1 + Real.sqrt (Lr / m) * W ≤ 1 + Kw * V * (1 + t ^ (δ - 2) * (Real.sqrt (g * m) / R)) :=
          by linarith
      _ ≤ V * (1 + t ^ (δ - 2) * (Real.sqrt (g * m) / R)) +
            Kw * V * (1 + t ^ (δ - 2) * (Real.sqrt (g * m) / R)) := by linarith
      _ = (1 + Kw) * V * (1 + t ^ (δ - 2) * (Real.sqrt (g * m) / R)) := by ring
  have hu : t ^ (2 * δ) = t ^ δ * t ^ δ := by rw [← Real.rpow_add ht0]; congr 1; ring
  have h2y : t ^ 2 * t ^ (δ - 2) = t ^ δ := by
    rw [← Real.rpow_natCast t 2, ← Real.rpow_add ht0]; congr 1; push_cast; ring
  have hyt : t ^ 2 * t ^ δ * t ^ (δ - 2) = t ^ (2 * δ) := by
    rw [hu]
    calc t ^ 2 * t ^ δ * t ^ (δ - 2) = (t ^ 2 * t ^ (δ - 2)) * t ^ δ := by ring
      _ = t ^ δ * t ^ δ := by rw [h2y]
  have hTd : t ^ δ ≤ t ^ (2 * δ) := Real.rpow_le_rpow_of_exponent_le ht (by linarith)
  have hCKV : 0 ≤ C * (1 + Kw) * V := by positivity
  have ht2 : 0 ≤ t ^ 2 := by positivity
  calc C * t ^ 2 * t ^ δ * (1 + Real.sqrt (Lr / m) * W)
      ≤ C * t ^ 2 * t ^ δ * ((1 + Kw) * V * (1 + t ^ (δ - 2) * (Real.sqrt (g * m) / R))) :=
        mul_le_mul_of_nonneg_left hstep (by positivity)
    _ = C * (1 + Kw) * V * (t ^ 2 * t ^ δ + (t ^ 2 * t ^ δ * t ^ (δ - 2)) * (Real.sqrt (g * m) / R)) := by
        ring
    _ = C * (1 + Kw) * V * (t ^ 2 * t ^ δ + t ^ (2 * δ) * (Real.sqrt (g * m) / R)) := by rw [hyt]
    _ ≤ C * (1 + Kw) * V * (t ^ 2 * t ^ (2 * δ) + t ^ (2 * δ) * (Real.sqrt (g * m) / R)) := by
        apply mul_le_mul_of_nonneg_left _ hCKV
        have := mul_le_mul_of_nonneg_left hTd ht2
        linarith
    _ = C * (1 + Kw) * V * t ^ (2 * δ) * (t ^ 2 + Real.sqrt (g * m) / R) := by ring

lemma small_arith {C₀ M t G A B blk : ℝ} (hC₀ : 0 < C₀) (hM : 1 ≤ M) (ht : 1 ≤ t) (hG : 0 ≤ G)
    (hA : 0 ≤ A) (hB : 1 ≤ B) (htM : t ^ 2 ≤ M * B)
    (hblk : blk ≤ C₀ * (1 + 2 * t) ^ 2 * A * (1 + G)) :
    blk ≤ 9 * C₀ * M * A * B * (t ^ 2 + G) := by
  have h9 : (1 + 2 * t) ^ 2 ≤ 9 * t ^ 2 := by nlinarith
  have hMB : 1 ≤ M * B := one_le_mul_of_one_le_of_one_le hM hB
  have h1 : t ^ 2 ≤ M * B * t ^ 2 := le_mul_of_one_le_left (by positivity) hMB
  have h2 : t ^ 2 * G ≤ M * B * G := mul_le_mul_of_nonneg_right htM hG
  have hCA : 0 ≤ 9 * C₀ * A := by positivity
  calc blk ≤ C₀ * (1 + 2 * t) ^ 2 * A * (1 + G) := hblk
    _ ≤ C₀ * (9 * t ^ 2) * A * (1 + G) := by gcongr
    _ = 9 * C₀ * A * (t ^ 2 + t ^ 2 * G) := by ring
    _ ≤ 9 * C₀ * A * (M * B * t ^ 2 + M * B * G) := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hCA
    _ = 9 * C₀ * M * A * B * (t ^ 2 + G) := by ring

lemma final_slack {R m T P δ ε : ℝ} (hR : 1 ≤ R) (hm : 1 ≤ m) (hT : 1 ≤ T) (hP0 : 0 ≤ P)
    (hPm : P ≤ m) (hδ : 0 < δ) (hδε : 7 * δ ≤ ε) (hδ1 : 7 * δ ≤ 1) :
    (R * (P + 1) * T) ^ (4 * δ) * ((R * m) ^ δ * ((3 * m) ^ δ) ^ 2) ≤ 3 * (R * m * T) ^ ε := by
  have hR0 : 0 ≤ R := by linarith
  have hm0 : 0 ≤ m := by linarith
  have hT0 : 0 ≤ T := by linarith
  have hRm : 1 ≤ R * m := one_le_mul_of_one_le_of_one_le hR hm
  have hRmT : 1 ≤ R * m * T := one_le_mul_of_one_le_of_one_le hRm hT
  have hZ0 : 0 < 3 * (R * m * T) := by linarith
  have hRmZ : R * m ≤ 3 * (R * m * T) := by
    have : R * m ≤ R * m * T := le_mul_of_one_le_right (by linarith) hT
    linarith
  have hmZ : 3 * m ≤ 3 * (R * m * T) := by
    have h1 : m ≤ R * m := le_mul_of_one_le_left hm0 hR
    have h2 : R * m ≤ R * m * T := le_mul_of_one_le_right (by linarith) hT
    linarith
  have hPZ : R * (P + 1) * T ≤ 3 * (R * m * T) := by
    have h1 : P + 1 ≤ 3 * m := by linarith
    calc R * (P + 1) * T ≤ R * (3 * m) * T := by gcongr
      _ = 3 * (R * m * T) := by ring
  have h1 : (R * (P + 1) * T) ^ (4 * δ) ≤ (3 * (R * m * T)) ^ (4 * δ) :=
    Real.rpow_le_rpow (by positivity) hPZ (by positivity)
  have h2 : (R * m) ^ δ ≤ (3 * (R * m * T)) ^ δ := Real.rpow_le_rpow (by positivity) hRmZ hδ.le
  have h3 : (3 * m) ^ δ ≤ (3 * (R * m * T)) ^ δ := Real.rpow_le_rpow (by positivity) hmZ hδ.le
  have h3' : ((3 * m) ^ δ) ^ 2 ≤ ((3 * (R * m * T)) ^ δ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h3 2
  have hprod : (R * (P + 1) * T) ^ (4 * δ) * ((R * m) ^ δ * ((3 * m) ^ δ) ^ 2) ≤
      (3 * (R * m * T)) ^ (4 * δ) * ((3 * (R * m * T)) ^ δ * ((3 * (R * m * T)) ^ δ) ^ 2) := by
    apply mul_le_mul h1 _ (by positivity) (by positivity)
    exact mul_le_mul h2 h3' (by positivity) (by positivity)
  have hcomb : (3 * (R * m * T)) ^ (4 * δ) * ((3 * (R * m * T)) ^ δ * ((3 * (R * m * T)) ^ δ) ^ 2) =
      (3 * (R * m * T)) ^ (7 * δ) := by
    calc (3 * (R * m * T)) ^ (4 * δ) * ((3 * (R * m * T)) ^ δ * ((3 * (R * m * T)) ^ δ) ^ 2)
        = (3 * (R * m * T)) ^ (4 * δ) * ((3 * (R * m * T)) ^ δ *
            ((3 * (R * m * T)) ^ δ * (3 * (R * m * T)) ^ δ)) := by ring
      _ = (3 * (R * m * T)) ^ (4 * δ + (δ + (δ + δ))) := by
          rw [Real.rpow_add hZ0, Real.rpow_add hZ0, Real.rpow_add hZ0]
      _ = (3 * (R * m * T)) ^ (7 * δ) := by congr 1; ring
  have h3e : (3 : ℝ) ^ (7 * δ) ≤ 3 := by
    calc (3 : ℝ) ^ (7 * δ) ≤ 3 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hδ1
      _ = 3 := Real.rpow_one 3
  have hRe : (R * m * T) ^ (7 * δ) ≤ (R * m * T) ^ ε := Real.rpow_le_rpow_of_exponent_le hRmT hδε
  calc (R * (P + 1) * T) ^ (4 * δ) * ((R * m) ^ δ * ((3 * m) ^ δ) ^ 2)
      ≤ (3 * (R * m * T)) ^ (7 * δ) := hcomb ▸ hprod
    _ = (3 : ℝ) ^ (7 * δ) * (R * m * T) ^ (7 * δ) := Real.mul_rpow (by norm_num) (by linarith)
    _ ≤ 3 * (R * m * T) ^ ε := mul_le_mul h3e hRe (by positivity) (by norm_num)

set_option maxHeartbeats 800000 in

lemma fixed_block_le (Mo : SpecModel) {δ C₀ C T₀ Kw : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 2) (hC₀ : 0 < C₀)
    (hC : 0 < C) (hKw : 0 < Kw)
    (hP' : ∀ (R : ℕ) (n : ℤ) (T U : ℝ), 0 < R → n ≠ 0 → 1 ≤ T →
      ∫ r in Iic (1 / 4 + T ^ 2), sechW r ∂(Mo.μ R {n} one U) ≤
        C₀ * (1 + T) ^ 2 * ((R : ℝ) * n.natAbs) ^ δ *
          (1 + Real.sqrt ((Nat.gcd R n.natAbs : ℝ) * n.natAbs) / R))
    (hW' : ∀ (R : ℕ) (n : ℤ) (T U : ℝ), 0 < R → n ≠ 0 → T₀ ≤ T →
      ((n.natAbs : ℝ) + 1) ^ δ ≤ T →
      ∫ r in Ioc (1 / 4 + T ^ 2) (1 / 4 + (2 * T) ^ 2), sechW r ∂(Mo.μ R {n} one U) ≤
        C * T ^ 2 * T ^ δ * (1 + Real.sqrt ((⌈(n.natAbs : ℝ) * T ^ (δ - 2)⌉₊ : ℝ) / n.natAbs) *
          WS R n.natAbs ⌈(n.natAbs : ℝ) * T ^ (δ - 2)⌉₊))
    (hWS : ∀ (R m L : ℕ), 0 < R → 0 < m →
      WS R m L ≤ Kw * ((R : ℝ) * m * (L + 1)) ^ δ * Real.sqrt (Exc.gR R m * L) / R)
    (R : ℕ) (n : ℤ) (t U : ℝ) (hR0 : 0 < R) (hn : n ≠ 0) (ht : 1 ≤ t) :
    ∫ r in Ioc (1 / 4 + t ^ 2) (1 / 4 + (2 * t) ^ 2), sechW r ∂(Mo.μ R {n} one U) ≤
      (9 * C₀ * max (T₀ ^ 2) 1 + C * (1 + Kw)) *
        (t ^ 2 + Real.sqrt ((Nat.gcd R n.natAbs : ℝ) * n.natAbs) / R) * t ^ (2 * δ) *
        (((R : ℝ) * n.natAbs) ^ δ * ((3 * (n.natAbs : ℝ)) ^ δ) ^ 2) := by
  have := Mo.finite R {n} one U
  have ht0 : 0 < t := by linarith
  have hm : 0 < n.natAbs := Int.natAbs_pos.mpr hn
  have hm1 : (1 : ℝ) ≤ n.natAbs := by exact_mod_cast hm
  have hRr : (1 : ℝ) ≤ R := by exact_mod_cast hR0
  have hgm : Nat.gcd R n.natAbs ≤ n.natAbs := Nat.gcd_le_right _ hm
  have hgmr : ((Nat.gcd R n.natAbs : ℕ) : ℝ) ≤ n.natAbs := by exact_mod_cast hgm
  have hg0 : (0 : ℝ) ≤ (Nat.gcd R n.natAbs : ℕ) := Nat.cast_nonneg _
  have hG0 : 0 ≤ Real.sqrt ((Nat.gcd R n.natAbs : ℝ) * n.natAbs) / R := by positivity
  have hA1 : 1 ≤ ((R : ℝ) * n.natAbs) ^ δ :=
    Real.one_le_rpow (one_le_mul_of_one_le_of_one_le hRr hm1) hδ.le
  have h3m : 1 ≤ (3 * (n.natAbs : ℝ)) ^ δ := Real.one_le_rpow (by linarith) hδ.le
  have ht2d : 1 ≤ t ^ (2 * δ) := Real.one_le_rpow ht (by linarith)
  have hM1 : 1 ≤ max (T₀ ^ 2) 1 := le_max_right _ _
  have hX0 : 0 ≤ (t ^ 2 + Real.sqrt ((Nat.gcd R n.natAbs : ℝ) * n.natAbs) / R) * t ^ (2 * δ) *
      (((R : ℝ) * n.natAbs) ^ δ * ((3 * (n.natAbs : ℝ)) ^ δ) ^ 2) := by positivity
  by_cases h : T₀ ≤ t ∧ ((n.natAbs : ℝ) + 1) ^ δ ≤ t
  · obtain ⟨hT₀, htm⟩ := h
    have hw := hW' R n t U hR0 hn hT₀ htm
    have hy1 : t ^ (δ - 2) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht (by linarith)
    have hy0 : 0 ≤ t ^ (δ - 2) := Real.rpow_nonneg ht0.le _
    have hx0 : 0 ≤ (n.natAbs : ℝ) * t ^ (δ - 2) := by positivity
    have hLlt : (⌈(n.natAbs : ℝ) * t ^ (δ - 2)⌉₊ : ℝ) < n.natAbs * t ^ (δ - 2) + 1 :=
      Nat.ceil_lt_add_one hx0
    have hLx : (⌈(n.natAbs : ℝ) * t ^ (δ - 2)⌉₊ : ℝ) ≤ 1 + n.natAbs * t ^ (δ - 2) := by linarith
    have hL3 : (⌈(n.natAbs : ℝ) * t ^ (δ - 2)⌉₊ : ℝ) + 1 ≤ 3 * n.natAbs := by
      have : (n.natAbs : ℝ) * t ^ (δ - 2) ≤ n.natAbs := mul_le_of_le_one_right (by positivity) hy1
      linarith
    have hws := hWS R n.natAbs ⌈(n.natAbs : ℝ) * t ^ (δ - 2)⌉₊ hR0 hm
    have hL0 : (0 : ℝ) ≤ (⌈(n.natAbs : ℝ) * t ^ (δ - 2)⌉₊ : ℝ) := Nat.cast_nonneg _
    have hV1 : 1 ≤ ((R : ℝ) * n.natAbs * ((⌈(n.natAbs : ℝ) * t ^ (δ - 2)⌉₊ : ℝ) + 1)) ^ δ := by
      apply Real.one_le_rpow _ hδ.le
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hRr hm1) (by linarith)
    have hVW : ((R : ℝ) * n.natAbs * ((⌈(n.natAbs : ℝ) * t ^ (δ - 2)⌉₊ : ℝ) + 1)) ^ δ ≤
        ((R : ℝ) * n.natAbs) ^ δ * ((3 * (n.natAbs : ℝ)) ^ δ) ^ 2 := by
      rw [Real.mul_rpow (by positivity) (by positivity)]
      have h1 : ((⌈(n.natAbs : ℝ) * t ^ (δ - 2)⌉₊ : ℝ) + 1) ^ δ ≤ (3 * (n.natAbs : ℝ)) ^ δ :=
        Real.rpow_le_rpow (by positivity) hL3 hδ.le
      have h2 : (3 * (n.natAbs : ℝ)) ^ δ ≤ ((3 * (n.natAbs : ℝ)) ^ δ) ^ 2 := by
        rw [sq]; exact le_mul_of_one_le_left (by positivity) h3m
      exact mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
    have harith := window_arith (C := C) hC hKw ht hm1 hg0 hgmr hRr hL0 hLx hV1 hδ hws
    have hCK : 0 ≤ C * (1 + Kw) := by positivity
    calc ∫ r in Ioc (1 / 4 + t ^ 2) (1 / 4 + (2 * t) ^ 2), sechW r ∂(Mo.μ R {n} one U)
        ≤ C * (1 + Kw) * ((R : ℝ) * n.natAbs * ((⌈(n.natAbs : ℝ) * t ^ (δ - 2)⌉₊ : ℝ) + 1)) ^ δ *
            t ^ (2 * δ) * (t ^ 2 + Real.sqrt ((Nat.gcd R n.natAbs : ℝ) * n.natAbs) / R) :=
          hw.trans harith
      _ ≤ C * (1 + Kw) * (((R : ℝ) * n.natAbs) ^ δ * ((3 * (n.natAbs : ℝ)) ^ δ) ^ 2) *
            t ^ (2 * δ) * (t ^ 2 + Real.sqrt ((Nat.gcd R n.natAbs : ℝ) * n.natAbs) / R) := by
          gcongr
      _ ≤ (9 * C₀ * max (T₀ ^ 2) 1 + C * (1 + Kw)) *
            (t ^ 2 + Real.sqrt ((Nat.gcd R n.natAbs : ℝ) * n.natAbs) / R) * t ^ (2 * δ) *
            (((R : ℝ) * n.natAbs) ^ δ * ((3 * (n.natAbs : ℝ)) ^ δ) ^ 2) := by
          have h0 : 0 ≤ 9 * C₀ * max (T₀ ^ 2) 1 *
              ((t ^ 2 + Real.sqrt ((Nat.gcd R n.natAbs : ℝ) * n.natAbs) / R) * t ^ (2 * δ) *
                (((R : ℝ) * n.natAbs) ^ δ * ((3 * (n.natAbs : ℝ)) ^ δ) ^ 2)) := by positivity
          have e : (9 * C₀ * max (T₀ ^ 2) 1 + C * (1 + Kw)) *
              (t ^ 2 + Real.sqrt ((Nat.gcd R n.natAbs : ℝ) * n.natAbs) / R) * t ^ (2 * δ) *
              (((R : ℝ) * n.natAbs) ^ δ * ((3 * (n.natAbs : ℝ)) ^ δ) ^ 2) =
              9 * C₀ * max (T₀ ^ 2) 1 *
                ((t ^ 2 + Real.sqrt ((Nat.gcd R n.natAbs : ℝ) * n.natAbs) / R) * t ^ (2 * δ) *
                  (((R : ℝ) * n.natAbs) ^ δ * ((3 * (n.natAbs : ℝ)) ^ δ) ^ 2)) +
              C * (1 + Kw) * (((R : ℝ) * n.natAbs) ^ δ * ((3 * (n.natAbs : ℝ)) ^ δ) ^ 2) *
                t ^ (2 * δ) * (t ^ 2 + Real.sqrt ((Nat.gcd R n.natAbs : ℝ) * n.natAbs) / R) := by
            ring
          rw [e]; linarith
  · have hprod := hP' R n (2 * t) U hR0 hn (by linarith)
    have hsub := setIntegral_Ioc_le_Iic (Mo.μ R {n} one U) (1 / 4 + t ^ 2) (1 / 4 + (2 * t) ^ 2)
    have hB1 : 1 ≤ (((n.natAbs : ℝ) + 1) ^ δ) ^ 2 :=
      one_le_pow₀ (Real.one_le_rpow (by linarith) hδ.le)
    have htM : t ^ 2 ≤ max (T₀ ^ 2) 1 * (((n.natAbs : ℝ) + 1) ^ δ) ^ 2 := by
      rcases not_and_or.mp h with h1 | h1
      · push Not at h1
        have hK2 : t ^ 2 ≤ T₀ ^ 2 := pow_le_pow_left₀ ht0.le h1.le 2
        have hmK : T₀ ^ 2 ≤ max (T₀ ^ 2) 1 := le_max_left _ _
        have : max (T₀ ^ 2) 1 ≤ max (T₀ ^ 2) 1 * (((n.natAbs : ℝ) + 1) ^ δ) ^ 2 :=
          le_mul_of_one_le_right (by linarith) hB1
        linarith
      · push Not at h1
        have hK2 : t ^ 2 ≤ (((n.natAbs : ℝ) + 1) ^ δ) ^ 2 := pow_le_pow_left₀ ht0.le h1.le 2
        have : (((n.natAbs : ℝ) + 1) ^ δ) ^ 2 ≤ max (T₀ ^ 2) 1 * (((n.natAbs : ℝ) + 1) ^ δ) ^ 2 :=
          le_mul_of_one_le_left (by positivity) hM1
        linarith
    have hblk : ∫ r in Ioc (1 / 4 + t ^ 2) (1 / 4 + (2 * t) ^ 2), sechW r ∂(Mo.μ R {n} one U) ≤
        C₀ * (1 + 2 * t) ^ 2 * ((R : ℝ) * n.natAbs) ^ δ *
          (1 + Real.sqrt ((Nat.gcd R n.natAbs : ℝ) * n.natAbs) / R) := hsub.trans hprod
    have hsm := small_arith hC₀ hM1 ht hG0 (by linarith) hB1 htM hblk
    have hBW : (((n.natAbs : ℝ) + 1) ^ δ) ^ 2 ≤ ((3 * (n.natAbs : ℝ)) ^ δ) ^ 2 := by
      apply pow_le_pow_left₀ (by positivity)
      exact Real.rpow_le_rpow (by positivity) (by linarith) hδ.le
    calc ∫ r in Ioc (1 / 4 + t ^ 2) (1 / 4 + (2 * t) ^ 2), sechW r ∂(Mo.μ R {n} one U)
        ≤ 9 * C₀ * max (T₀ ^ 2) 1 * ((R : ℝ) * n.natAbs) ^ δ * (((n.natAbs : ℝ) + 1) ^ δ) ^ 2 *
            (t ^ 2 + Real.sqrt ((Nat.gcd R n.natAbs : ℝ) * n.natAbs) / R) := hsm
      _ ≤ 9 * C₀ * max (T₀ ^ 2) 1 * ((R : ℝ) * n.natAbs) ^ δ * ((3 * (n.natAbs : ℝ)) ^ δ) ^ 2 *
            (t ^ 2 + Real.sqrt ((Nat.gcd R n.natAbs : ℝ) * n.natAbs) / R) := by gcongr
      _ = 9 * C₀ * max (T₀ ^ 2) 1 *
            ((t ^ 2 + Real.sqrt ((Nat.gcd R n.natAbs : ℝ) * n.natAbs) / R) *
              (((R : ℝ) * n.natAbs) ^ δ * ((3 * (n.natAbs : ℝ)) ^ δ) ^ 2)) := by ring
      _ ≤ 9 * C₀ * max (T₀ ^ 2) 1 *
            ((t ^ 2 + Real.sqrt ((Nat.gcd R n.natAbs : ℝ) * n.natAbs) / R) * t ^ (2 * δ) *
              (((R : ℝ) * n.natAbs) ^ δ * ((3 * (n.natAbs : ℝ)) ^ δ) ^ 2)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have hY : 0 ≤ (t ^ 2 + Real.sqrt ((Nat.gcd R n.natAbs : ℝ) * n.natAbs) / R) *
              (((R : ℝ) * n.natAbs) ^ δ * ((3 * (n.natAbs : ℝ)) ^ δ) ^ 2) := by positivity
          calc (t ^ 2 + Real.sqrt ((Nat.gcd R n.natAbs : ℝ) * n.natAbs) / R) *
                (((R : ℝ) * n.natAbs) ^ δ * ((3 * (n.natAbs : ℝ)) ^ δ) ^ 2)
              ≤ (t ^ 2 + Real.sqrt ((Nat.gcd R n.natAbs : ℝ) * n.natAbs) / R) *
                (((R : ℝ) * n.natAbs) ^ δ * ((3 * (n.natAbs : ℝ)) ^ δ) ^ 2) * t ^ (2 * δ) :=
                le_mul_of_one_le_right hY ht2d
            _ = (t ^ 2 + Real.sqrt ((Nat.gcd R n.natAbs : ℝ) * n.natAbs) / R) * t ^ (2 * δ) *
                (((R : ℝ) * n.natAbs) ^ δ * ((3 * (n.natAbs : ℝ)) ^ δ) ^ 2) := by ring
      _ ≤ (9 * C₀ * max (T₀ ^ 2) 1 + C * (1 + Kw)) *
            (t ^ 2 + Real.sqrt ((Nat.gcd R n.natAbs : ℝ) * n.natAbs) / R) * t ^ (2 * δ) *
            (((R : ℝ) * n.natAbs) ^ δ * ((3 * (n.natAbs : ℝ)) ^ δ) ^ 2) := by
          have h0 : 0 ≤ C * (1 + Kw) *
              ((t ^ 2 + Real.sqrt ((Nat.gcd R n.natAbs : ℝ) * n.natAbs) / R) * t ^ (2 * δ) *
                (((R : ℝ) * n.natAbs) ^ δ * ((3 * (n.natAbs : ℝ)) ^ δ) ^ 2)) := by positivity
          have e : (9 * C₀ * max (T₀ ^ 2) 1 + C * (1 + Kw)) *
              (t ^ 2 + Real.sqrt ((Nat.gcd R n.natAbs : ℝ) * n.natAbs) / R) * t ^ (2 * δ) *
              (((R : ℝ) * n.natAbs) ^ δ * ((3 * (n.natAbs : ℝ)) ^ δ) ^ 2) =
              9 * C₀ * max (T₀ ^ 2) 1 *
                ((t ^ 2 + Real.sqrt ((Nat.gcd R n.natAbs : ℝ) * n.natAbs) / R) * t ^ (2 * δ) *
                  (((R : ℝ) * n.natAbs) ^ δ * ((3 * (n.natAbs : ℝ)) ^ δ) ^ 2)) +
              C * (1 + Kw) *
                ((t ^ 2 + Real.sqrt ((Nat.gcd R n.natAbs : ℝ) * n.natAbs) / R) * t ^ (2 * δ) *
                  (((R : ℝ) * n.natAbs) ^ δ * ((3 * (n.natAbs : ℝ)) ^ δ) ^ 2)) := by ring
          rw [e]; linarith

set_option maxHeartbeats 800000 in

theorem massFixed_of_parts (Mo : SpecModel) (hP : MassProductFixed Mo) (hW : MassFixedWindow Mo) :
    MassFixed Mo := by
  intro ε hε
  have hm0 : 0 < min ε 1 := lt_min hε one_pos
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = min ε 1 / 7 := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδdef]; positivity
  have hδε : 7 * δ ≤ ε := by have := min_le_left ε 1; rw [hδdef]; linarith
  have hδ1 : 7 * δ ≤ 1 := by have := min_le_right ε 1; rw [hδdef]; linarith
  obtain ⟨C₀, hC₀, hP'⟩ := hP δ hδ
  obtain ⟨C, T₀, hC, hW'⟩ := hW δ hδ
  obtain ⟨Kw, hKw, hWS⟩ := WS_le δ hδ
  obtain ⟨Cb, hCbdef⟩ : ∃ Cb : ℝ, Cb = 9 * C₀ * max (T₀ ^ 2) 1 + C * (1 + Kw) := ⟨_, rfl⟩
  have hCb : 0 < Cb := by
    have : 0 < max (T₀ ^ 2) 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    rw [hCbdef]; positivity
  refine ⟨(4 * C₀ + Cb * (2 + 2 / (4 * δ / 2))) * 3, by positivity, ?_⟩
  intro R n T U hR0 hn hT
  have := Mo.finite R {n} one U
  have hm : 0 < n.natAbs := Int.natAbs_pos.mpr hn
  have hm1 : (1 : ℝ) ≤ n.natAbs := by exact_mod_cast hm
  have hRr : (1 : ℝ) ≤ R := by exact_mod_cast hR0
  have hg1 : 0 < Nat.gcd R n.natAbs := Nat.gcd_pos_of_pos_left _ hR0
  have hgm : Nat.gcd R n.natAbs ≤ n.natAbs := Nat.gcd_le_right _ hm
  have hg1r : (0 : ℝ) < (Nat.gcd R n.natAbs : ℕ) := by exact_mod_cast hg1
  have hP0 : 0 < Real.sqrt ((Nat.gcd R n.natAbs : ℝ) * n.natAbs) :=
    Real.sqrt_pos.mpr (mul_pos hg1r (by linarith))
  have hPm : Real.sqrt ((Nat.gcd R n.natAbs : ℝ) * n.natAbs) ≤ n.natAbs := by
    calc Real.sqrt ((Nat.gcd R n.natAbs : ℝ) * n.natAbs)
        ≤ Real.sqrt ((n.natAbs : ℝ) * n.natAbs) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by exact_mod_cast hgm) (by positivity))
      _ = n.natAbs := Real.sqrt_mul_self (by positivity)
  have hW0 : 0 ≤ ((R : ℝ) * n.natAbs) ^ δ * ((3 * (n.natAbs : ℝ)) ^ δ) ^ 2 := by positivity
  set N := ⌊T⌋₊ with hNdef
  have hN1 : 1 ≤ N := Nat.le_floor (by exact_mod_cast hT)
  have hNT : (N : ℝ) ≤ T := Nat.floor_le (by linarith)
  set J := Nat.log 2 N with hJdef
  have hNlt : N < 2 ^ (J + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
  have hJN : 2 ^ J ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hJT : (2 : ℝ) ^ J ≤ T := by
    calc (2 : ℝ) ^ J = ((2 ^ J : ℕ) : ℝ) := by push_cast; ring
      _ ≤ N := by exact_mod_cast hJN
      _ ≤ T := hNT
  have hTtop : T ≤ 2 * (2 : ℝ) ^ J := by
    have h1 : T < (N : ℝ) + 1 := Nat.lt_floor_add_one T
    have h2 : (N : ℝ) + 1 ≤ ((2 ^ (J + 1) : ℕ) : ℝ) := by exact_mod_cast hNlt
    have h3 : ((2 ^ (J + 1) : ℕ) : ℝ) = 2 * (2 : ℝ) ^ J := by push_cast; ring
    linarith
  have hmono : ∫ r in Iic (1 / 4 + T ^ 2), sechW r ∂(Mo.μ R {n} one U) ≤
      ∫ r in Iic (1 / 4 + (2 * (2 : ℝ) ^ J) ^ 2), sechW r ∂(Mo.μ R {n} one U) := by
    apply setIntegral_Iic_mono
    have : T ^ 2 ≤ (2 * (2 : ℝ) ^ J) ^ 2 := pow_le_pow_left₀ (by linarith) hTtop 2
    linarith
  have hlow : ∫ r in Iic (1 / 4 + ((2 : ℝ) ^ 0) ^ 2), sechW r ∂(Mo.μ R {n} one U) ≤
      (4 * C₀) * (1 + Real.sqrt ((Nat.gcd R n.natAbs : ℝ) * n.natAbs) / R) *
        (((R : ℝ) * n.natAbs) ^ δ * ((3 * (n.natAbs : ℝ)) ^ δ) ^ 2) := by
    have h := hP' R n 1 U hR0 hn le_rfl
    rw [pow_zero]
    have h3m : 1 ≤ (3 * (n.natAbs : ℝ)) ^ δ := Real.one_le_rpow (by linarith) hδ.le
    have hAW : ((R : ℝ) * n.natAbs) ^ δ ≤
        ((R : ℝ) * n.natAbs) ^ δ * ((3 * (n.natAbs : ℝ)) ^ δ) ^ 2 :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ h3m)
    have hG1 : 0 ≤ 1 + Real.sqrt ((Nat.gcd R n.natAbs : ℝ) * n.natAbs) / R := by positivity
    calc ∫ r in Iic (1 / 4 + (1 : ℝ) ^ 2), sechW r ∂(Mo.μ R {n} one U)
        ≤ C₀ * (1 + 1) ^ 2 * ((R : ℝ) * n.natAbs) ^ δ *
            (1 + Real.sqrt ((Nat.gcd R n.natAbs : ℝ) * n.natAbs) / R) := h
      _ ≤ C₀ * (1 + 1) ^ 2 * (((R : ℝ) * n.natAbs) ^ δ * ((3 * (n.natAbs : ℝ)) ^ δ) ^ 2) *
            (1 + Real.sqrt ((Nat.gcd R n.natAbs : ℝ) * n.natAbs) / R) := by gcongr
      _ = (4 * C₀) * (1 + Real.sqrt ((Nat.gcd R n.natAbs : ℝ) * n.natAbs) / R) *
            (((R : ℝ) * n.natAbs) ^ δ * ((3 * (n.natAbs : ℝ)) ^ δ) ^ 2) := by ring
  have hblocks : ∀ j ∈ Finset.range (J + 1),
      ∫ r in Ioc (1 / 4 + ((2 : ℝ) ^ j) ^ 2) (1 / 4 + (2 * (2 : ℝ) ^ j) ^ 2), sechW r
          ∂(Mo.μ R {n} one U) ≤
        Cb * (((2 : ℝ) ^ j) ^ 2 + Real.sqrt ((Nat.gcd R n.natAbs : ℝ) * n.natAbs) / R) *
          ((Real.sqrt ((Nat.gcd R n.natAbs : ℝ) * n.natAbs) + 1) * (2 : ℝ) ^ j) ^ (4 * δ / 2) *
          (((R : ℝ) * n.natAbs) ^ δ * ((3 * (n.natAbs : ℝ)) ^ δ) ^ 2) := by
    intro j _
    have ht : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    have hb := fixed_block_le Mo hδ (by linarith) hC₀ hC hKw hP' hW' hWS R n ((2 : ℝ) ^ j) U hR0 hn ht
    rw [← hCbdef] at hb
    have hexp : ((2 : ℝ) ^ j) ^ (2 * δ) ≤
        ((Real.sqrt ((Nat.gcd R n.natAbs : ℝ) * n.natAbs) + 1) * (2 : ℝ) ^ j) ^ (4 * δ / 2) := by
      rw [show 4 * δ / 2 = 2 * δ by ring]
      exact Real.rpow_le_rpow (by positivity)
        (le_mul_of_one_le_left (by positivity) (by linarith)) (by positivity)
    refine hb.trans ?_
    have hc : 0 ≤ Cb * (((2 : ℝ) ^ j) ^ 2 + Real.sqrt ((Nat.gcd R n.natAbs : ℝ) * n.natAbs) / R) := by
      positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hc) hW0
  have hslack := final_slack hRr hm1 hT hP0.le hPm hδ hδε hδ1
  have hK0 : 0 ≤ (4 * C₀ + Cb * (2 + 2 / (4 * δ / 2))) *
      (T ^ 2 + Real.sqrt ((Nat.gcd R n.natAbs : ℝ) * n.natAbs) / R) := by positivity
  calc ∫ r in Iic (1 / 4 + T ^ 2), 1 / Real.cosh (Real.pi * tpar r) ∂(Mo.μ R {n} one U)
      = ∫ r in Iic (1 / 4 + T ^ 2), sechW r ∂(Mo.μ R {n} one U) := rfl
    _ ≤ ∫ r in Iic (1 / 4 + (2 * (2 : ℝ) ^ J) ^ 2), sechW r ∂(Mo.μ R {n} one U) := hmono
    _ = _ := setIntegral_dyadic (Mo.μ R {n} one U) J
    _ ≤ (4 * C₀ + Cb * (2 + 2 / (4 * δ / 2))) *
          (T ^ 2 + Real.sqrt ((Nat.gcd R n.natAbs : ℝ) * n.natAbs) / R) *
          (R * (Real.sqrt ((Nat.gcd R n.natAbs : ℝ) * n.natAbs) + 1) * T) ^ (4 * δ) *
          (((R : ℝ) * n.natAbs) ^ δ * ((3 * (n.natAbs : ℝ)) ^ δ) ^ 2) :=
        dyadic_close (by positivity) (by positivity) hCb hT hP0 hRr hW0 hJT hlow hblocks
    _ = (4 * C₀ + Cb * (2 + 2 / (4 * δ / 2))) *
          (T ^ 2 + Real.sqrt ((Nat.gcd R n.natAbs : ℝ) * n.natAbs) / R) *
          ((R * (Real.sqrt ((Nat.gcd R n.natAbs : ℝ) * n.natAbs) + 1) * T) ^ (4 * δ) *
            (((R : ℝ) * n.natAbs) ^ δ * ((3 * (n.natAbs : ℝ)) ^ δ) ^ 2)) := by ring
    _ ≤ (4 * C₀ + Cb * (2 + 2 / (4 * δ / 2))) *
          (T ^ 2 + Real.sqrt ((Nat.gcd R n.natAbs : ℝ) * n.natAbs) / R) *
          (3 * ((R : ℝ) * n.natAbs * T) ^ ε) := mul_le_mul_of_nonneg_left hslack hK0
    _ = (4 * C₀ + Cb * (2 + 2 / (4 * δ / 2))) * 3 *
          (T ^ 2 + Real.sqrt ((Nat.gcd R n.natAbs : ℝ) * n.natAbs) / R) *
          ((R : ℝ) * n.natAbs * T) ^ ε := by ring

end BlueMod.FI.Sieve
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/FixedIndex/SieveCleanDefs.lean (this project)
section
namespace BlueMod.FI.Sieve

open MeasureTheory Set BlueMod.FI

noncomputable def kerKs (r y : ℝ) : ℝ :=
  ∫ v in Ioi (0 : ℝ), Real.exp (-(y * Real.cosh v)) * (Real.cosh (thpar r * v) * Real.cos (tpar r * v))

noncomputable def probeProf (g : ℝ → ℂ) (r : ℝ) : ℂ :=
  ∫ s in Ioi (0 : ℝ), ((1 / s : ℝ) : ℂ) * g s * (kerKs r (2 * Real.pi * s) : ℂ)

noncomputable def chirpBump : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

noncomputable def chirp (u ℓ τ : ℝ) (s : ℝ) : ℂ :=
  if 0 < s then ((chirpBump (Real.log (s / u) / ℓ) : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((τ * Real.log (s / u) : ℝ) : ℂ)) else 0

noncomputable def u₀ : ℝ := 1 / 1000

end BlueMod.FI.Sieve
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/FixedIndex/SieveChirpGeo.lean (this project)
section
namespace BlueMod.FI.Sieve

open MeasureTheory Set Filter Topology
open scoped ContDiff

lemma cg_norm_cexp_I_mul (a : ℝ) : ‖Complex.exp (Complex.I * (a : ℂ))‖ = 1 := by
  rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I a

def NSGood (S : Set ℝ) (N : ℕ) (M : ℝ) (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ (∀ w ∉ S, f w = 0) ∧ ∀ k ≤ N, ∀ w, |iteratedDeriv k f w| ≤ M

lemma cg_iteratedDeriv_eq_zero {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hf : ∀ w ∈ U, f w = 0) (k : ℕ) {w : ℝ} (hw : w ∈ U) : iteratedDeriv k f w = 0 := by
  have h : f =ᶠ[𝓝 w] (0 : ℝ → ℝ) := by
    filter_upwards [hU.mem_nhds hw] with y hy using hf y hy
  rw [h.iteratedDeriv_eq, iteratedDeriv_const_zero]

lemma cg_abs_iteratedDeriv_mul_le {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (n : ℕ)
    (w : ℝ) {M K : ℝ} (hM : ∀ i ≤ n, |iteratedDeriv i f w| ≤ M)
    (hK : ∀ i ≤ n, |iteratedDeriv i g w| ≤ K) (_hK0 : 0 ≤ K) :
    |iteratedDeriv n (fun y => f y * g y) w| ≤ 2 ^ n * M * K := by
  have h := norm_iteratedFDeriv_mul_le hf hg w (n := n) (by exact_mod_cast le_top)
  simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] at h
  refine h.trans ?_
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 (Nat.zero_le _))
  have h2 : ∑ i ∈ Finset.range (n + 1),
      (n.choose i : ℝ) * |iteratedDeriv i f w| * |iteratedDeriv (n - i) g w|
      ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * M * K := by
    apply Finset.sum_le_sum
    intro i hi
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h1 := hM i hi'
    have h2 := hK (n - i) (Nat.sub_le _ _)
    have hc : (0:ℝ) ≤ n.choose i := Nat.cast_nonneg _
    have := mul_le_mul (mul_le_mul_of_nonneg_left h1 hc) h2 (abs_nonneg _) (mul_nonneg hc hM0)
    exact this
  refine h2.trans (le_of_eq ?_)
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  have : (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ)) = 2 ^ n := by
    exact_mod_cast Nat.sum_range_choose n
  rw [this]

lemma cg_nsGood_step {S : Set ℝ} (hS : IsClosed S) {ι : ℝ → ℝ} (hι : ContDiff ℝ ∞ ι) {N : ℕ} {M K : ℝ}
    (hK0 : 0 ≤ K) (hK : ∀ k ≤ N + 1, ∀ w ∈ S, |iteratedDeriv k ι w| ≤ K) {f : ℝ → ℝ}
    (hf : NSGood S (N + 1) M f) :
    NSGood S N (2 ^ (N + 1) * M * K) (deriv fun w => f w * ι w) := by
  obtain ⟨hfc, hfs, hfb⟩ := hf
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hfb 0 (Nat.zero_le _) 0)
  have hp : ContDiff ℝ ∞ (fun w => f w * ι w) := hfc.mul hι
  have hpz : ∀ w ∈ Sᶜ, f w * ι w = 0 := fun w hw => by rw [hfs w hw, zero_mul]
  refine ⟨?_, ?_, ?_⟩
  · simpa using hp.iterate_deriv 1
  · intro w hw
    have := cg_iteratedDeriv_eq_zero hS.isOpen_compl hpz 1 hw
    simpa [iteratedDeriv_one] using this
  · intro k hk w
    rw [← iteratedDeriv_succ']
    by_cases hw : w ∈ S
    · calc _ ≤ 2 ^ (k + 1) * M * K :=
            cg_abs_iteratedDeriv_mul_le hfc hι (k + 1) w (fun i hi => hfb i (by omega) w)
              (fun i hi => hK i (by omega) w hw) hK0
        _ ≤ 2 ^ (N + 1) * M * K := by
            gcongr
            norm_num
    · rw [cg_iteratedDeriv_eq_zero hS.isOpen_compl hpz (k + 1) hw, abs_zero]; positivity

lemma cg_integrable_of_vanish {h : ℝ → ℂ} (hc : Continuous h)
    (hS : ∀ w, w ∉ Icc (-1 : ℝ) 1 → h w = 0) : Integrable h :=
  hc.integrable_of_hasCompactSupport (HasCompactSupport.intro isCompact_Icc hS)

lemma cg_norm_integral_le_of_vanish {h : ℝ → ℂ} {M : ℝ}
    (hS : ∀ w, w ∉ Icc (-1 : ℝ) 1 → h w = 0) (hM : ∀ w, ‖h w‖ ≤ M) : ‖∫ w, h w‖ ≤ 2 * M := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hS]
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Icc (-1 : ℝ) 1) (f := h)
    measure_Icc_lt_top (fun w _ => hM w)
  rw [Real.volume_real_Icc_of_le (by norm_num)] at this
  linarith

lemma cg_ibp_step {S : Set ℝ} (hS : IsClosed S) (hS1 : S ⊆ Icc (-1) 1) {ι ψ Φ : ℝ → ℝ} {lam : ℝ}
    (hlam : lam ≠ 0) (hι : ContDiff ℝ ∞ ι) (hΦ : ∀ w, HasDerivAt Φ (lam * ψ w) w)
    (hιψ : ∀ w ∈ S, ι w * ψ w = 1) {f : ℝ → ℝ} (hfc : ContDiff ℝ ∞ f) (hfs : ∀ w ∉ S, f w = 0) :
    ∫ w, (f w : ℂ) * Complex.exp (Complex.I * Φ w) =
      (Complex.I / lam) * ∫ w, ((deriv (fun w => f w * ι w) w : ℝ) : ℂ) *
        Complex.exp (Complex.I * Φ w) := by
  set p : ℝ → ℝ := fun w => f w * ι w with hp_def
  have hpc : ContDiff ℝ ∞ p := hfc.mul hι
  have hpd : Differentiable ℝ p := hpc.differentiable (by simp)
  have hdpc : Continuous (deriv p) := hpc.continuous_deriv (by simp)
  have hΦc : Continuous Φ := continuous_iff_continuousAt.2 fun w => (hΦ w).continuousAt
  set E : ℝ → ℂ := fun w => Complex.exp (Complex.I * Φ w) with hE_def
  have hEc : Continuous E := by
    simp only [hE_def]; fun_prop
  have hE : ∀ w, HasDerivAt E (E w * (Complex.I * ((lam * ψ w : ℝ) : ℂ))) w := fun w => by
    have := ((hΦ w).ofReal_comp).const_mul Complex.I
    exact this.cexp
  have hpz : ∀ w ∈ Sᶜ, p w = 0 := fun w hw => by simp [hp_def, hfs w hw]
  have hdpz : ∀ w, w ∉ S → deriv p w = 0 := fun w hw => by
    have := cg_iteratedDeriv_eq_zero hS.isOpen_compl hpz 1 hw
    simpa [iteratedDeriv_one] using this
  have hout : ∀ w, w ∉ Icc (-1 : ℝ) 1 → w ∉ S := fun w hw hS' => hw (hS1 hS')
  have hu : ∀ w, HasDerivAt (fun w => (p w : ℂ) * E w)
      (((deriv p w : ℝ) : ℂ) * E w + Complex.I * lam * ((f w : ℂ) * E w)) w := by
    intro w
    have h1 := ((hpd w).hasDerivAt.ofReal_comp).mul (hE w)
    convert h1 using 1
    by_cases hw : w ∈ S
    · have h' : (ι w : ℂ) * ψ w = 1 := by exact_mod_cast hιψ w hw
      simp only [hp_def]
      push_cast
      linear_combination (-(Complex.I * lam * f w * E w)) * h'
    · simp [hp_def, hfs w hw]
  have hI1 : Integrable (fun w => ((deriv p w : ℝ) : ℂ) * E w) :=
    cg_integrable_of_vanish (by fun_prop) (fun w hw => by simp [hdpz w (hout w hw)])
  have hI2 : Integrable (fun w => Complex.I * lam * ((f w : ℂ) * E w)) :=
    cg_integrable_of_vanish (by have := hfc.continuous; fun_prop)
      (fun w hw => by simp [hfs w (hout w hw)])
  have hI3 : Integrable (fun w => (p w : ℂ) * E w) :=
    cg_integrable_of_vanish (by have := hpc.continuous; fun_prop)
      (fun w hw => by simp [hpz w (hout w hw)])
  have h0 := integral_eq_zero_of_hasDerivAt_of_integrable hu (hI1.add hI2) hI3
  rw [integral_add hI1 hI2, integral_const_mul] at h0
  have hlamc : (lam : ℂ) ≠ 0 := by exact_mod_cast hlam
  rw [div_mul_eq_mul_div, eq_div_iff hlamc]
  linear_combination (-Complex.I) * h0 + lam * (∫ w, (f w : ℂ) * E w) * Complex.I_sq

theorem nsp_abstract {S : Set ℝ} (hS : IsClosed S) (hS1 : S ⊆ Icc (-1) 1) {ι ψ Φ : ℝ → ℝ} {lam : ℝ}
    (hlam : 0 < lam) (hι : ContDiff ℝ ∞ ι) (hΦ : ∀ w, HasDerivAt Φ (lam * ψ w) w)
    (hιψ : ∀ w ∈ S, ι w * ψ w = 1) {K : ℝ} (hK0 : 0 ≤ K) (A : ℕ)
    (hK : ∀ k ≤ A, ∀ w ∈ S, |iteratedDeriv k ι w| ≤ K) :
    ∀ (M : ℝ) (f : ℝ → ℝ), NSGood S A M f →
      ‖∫ w, (f w : ℂ) * Complex.exp (Complex.I * Φ w)‖ ≤ 2 * (2 ^ A * K) ^ A * M * lam⁻¹ ^ A := by
  induction A with
  | zero =>
    intro M f hf
    obtain ⟨_, hfs, hfb⟩ := hf
    have := cg_norm_integral_le_of_vanish (h := fun w => (f w : ℂ) * Complex.exp (Complex.I * Φ w))
      (M := M) (fun w hw => by simp [hfs w (fun h => hw (hS1 h))])
      (fun w => by
        rw [norm_mul, cg_norm_cexp_I_mul, mul_one, Complex.norm_real, Real.norm_eq_abs]
        simpa using hfb 0 le_rfl w)
    simpa using this
  | succ A ih =>
    intro M f hf
    have hT := cg_nsGood_step hS hι hK0 hK hf
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hf.2.2 0 (Nat.zero_le _) 0)
    have h1 := ih (fun k hk w hw => hK k (by omega) w hw) _ _ hT
    rw [cg_ibp_step hS hS1 hlam.ne' hι hΦ hιψ hf.1 hf.2.1, norm_mul]
    have hn : ‖Complex.I / (lam : ℂ)‖ = lam⁻¹ := by
      rw [norm_div, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlam, one_div]
    rw [hn]
    have hlinv : 0 ≤ lam⁻¹ := inv_nonneg.2 hlam.le
    calc lam⁻¹ * ‖∫ w, ((deriv (fun w => f w * ι w) w : ℝ) : ℂ) * Complex.exp (Complex.I * Φ w)‖
        ≤ lam⁻¹ * (2 * (2 ^ A * K) ^ A * (2 ^ (A + 1) * M * K) * lam⁻¹ ^ A) :=
          mul_le_mul_of_nonneg_left h1 hlinv
      _ = 2 * ((2 ^ A * K) ^ A * (2 ^ (A + 1) * K)) * M * lam⁻¹ ^ (A + 1) := by ring
      _ ≤ 2 * (2 ^ (A + 1) * K) ^ (A + 1) * M * lam⁻¹ ^ (A + 1) := by
          have hb : 2 ^ A * K ≤ 2 ^ (A + 1) * K := by
            gcongr
            · norm_num
            · omega
          have hc : (2 ^ A * K) ^ A * (2 ^ (A + 1) * K) ≤ (2 ^ (A + 1) * K) ^ (A + 1) := by
            rw [pow_succ (2 ^ (A + 1) * K) A]
            gcongr
          gcongr

lemma cg_exists_bound_on (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) {s : Set ℝ} (hs : IsCompact s) (A : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ m ≤ A, ∀ t ∈ s, |iteratedDeriv m φ t| ≤ M := by
  have hb : ∀ m : ℕ, ∃ M : ℝ, ∀ t ∈ s, |iteratedDeriv m φ t| ≤ M := by
    intro m
    obtain ⟨M, hM⟩ := hs.exists_bound_of_continuousOn
      (hφ.continuous_iteratedDeriv m (by exact_mod_cast le_top)).continuousOn
    exact ⟨M, fun t ht => by simpa [Real.norm_eq_abs] using hM t ht⟩
  induction A with
  | zero =>
    obtain ⟨M, hM⟩ := hb 0
    refine ⟨max M 0, le_max_right _ _, fun m hm t ht => ?_⟩
    obtain rfl : m = 0 := by omega
    exact (hM t ht).trans (le_max_left _ _)
  | succ A ih =>
    obtain ⟨M, hM0, hM⟩ := ih
    obtain ⟨M', hM'⟩ := hb (A + 1)
    refine ⟨max M M', le_max_of_le_left hM0, fun m hm t ht => ?_⟩
    rcases Nat.lt_or_ge m (A + 1) with h | h
    · exact (hM m (by omega) t ht).trans (le_max_left _ _)
    · obtain rfl : m = A + 1 := by omega
      exact (hM' t ht).trans (le_max_right _ _)

lemma cg_bump_zero {z : ℝ} (hz : 1 ≤ |z|) : chirpBump z = 0 := by
  apply chirpBump.zero_of_le_dist
  have : chirpBump.rOut = 1 := rfl
  rw [this, Real.dist_eq, sub_zero]; exact hz

lemma cg_bump_ne_zero {z : ℝ} (h : chirpBump z ≠ 0) : |z| < 1 := by
  by_contra h'
  push Not at h'
  exact h (cg_bump_zero h')

lemma cg_one_lt_abs_of_not_mem {w : ℝ} (hw : w ∉ Icc (-1 : ℝ) 1) : 1 < |w| := by
  simp only [mem_Icc, not_and_or, not_le] at hw
  rcases hw with h | h
  · exact lt_abs.2 (Or.inr (by linarith))
  · exact lt_abs.2 (Or.inl h)

lemma cg_bump_bound (A : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ k ≤ A, ∀ t, |iteratedDeriv k chirpBump t| ≤ B := by
  obtain ⟨B, hB0, hB⟩ := cg_exists_bound_on (chirpBump : ℝ → ℝ) chirpBump.contDiff
    (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) A
  refine ⟨B, hB0, fun k hk t => ?_⟩
  by_cases ht : t ∈ Icc (-1 : ℝ) 1
  · exact hB k hk t ht
  · rw [cg_iteratedDeriv_eq_zero (U := (Icc (-1 : ℝ) 1)ᶜ) isClosed_Icc.isOpen_compl
      (fun w hw => cg_bump_zero (cg_one_lt_abs_of_not_mem hw).le) k ht, abs_zero]
    exact hB0

noncomputable def cgPair (c0 c1 c2 ℓ m : ℝ) (w : ℝ) : ℝ :=
  c0 + c1 * Real.exp (ℓ * w) + c2 * Real.exp (ℓ * (m - w))

lemma cg_hasDerivAt_pair (c0 c1 c2 ℓ m w : ℝ) :
    HasDerivAt (cgPair c0 c1 c2 ℓ m)
      (c1 * ℓ * Real.exp (ℓ * w) - c2 * ℓ * Real.exp (ℓ * (m - w))) w := by
  have h1 : HasDerivAt (fun w => Real.exp (ℓ * w)) (Real.exp (ℓ * w) * (ℓ * 1)) w :=
    ((hasDerivAt_id w).const_mul ℓ).exp
  have h2 : HasDerivAt (fun w => Real.exp (ℓ * (m - w))) (Real.exp (ℓ * (m - w)) * (ℓ * -1)) w :=
    (((hasDerivAt_id w).const_sub m).const_mul ℓ).exp
  have h := ((h1.const_mul c1).const_add c0).add (h2.const_mul c2)
  have hfun : cgPair c0 c1 c2 ℓ m =
      ((fun x => c0 + c1 * Real.exp (ℓ * x)) + fun y => c2 * Real.exp (ℓ * (m - y))) := by
    funext y; simp [cgPair]
  rw [hfun]
  convert h using 1
  ring

lemma cgPair_deriv (c0 c1 c2 ℓ m : ℝ) :
    deriv (cgPair c0 c1 c2 ℓ m) = cgPair 0 (c1 * ℓ) (c2 * (-ℓ)) ℓ m := by
  funext w
  rw [(cg_hasDerivAt_pair c0 c1 c2 ℓ m w).deriv]
  simp only [cgPair]; ring

lemma cgPair_iteratedDeriv (c0 c1 c2 ℓ m : ℝ) (k : ℕ) :
    iteratedDeriv (k + 1) (cgPair c0 c1 c2 ℓ m) = cgPair 0 (c1 * ℓ ^ (k + 1)) (c2 * (-ℓ) ^ (k + 1)) ℓ m := by
  induction k with
  | zero => rw [iteratedDeriv_one, cgPair_deriv]; simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih, cgPair_deriv]
    funext w; simp only [cgPair]; ring

lemma cgPair_contDiff (c0 c1 c2 ℓ m : ℝ) : ContDiff ℝ ∞ (cgPair c0 c1 c2 ℓ m) := by
  unfold cgPair; fun_prop

lemma cg_exp_bounds {t ℓ : ℝ} (hℓ : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1 / 4) (ht : |t| ≤ 1) :
    1 - ℓ ≤ Real.exp (ℓ * t) ∧ Real.exp (ℓ * t) ≤ 1 + 2 * ℓ := by
  have h1 : |ℓ * t| ≤ ℓ := by
    rw [abs_mul, abs_of_nonneg hℓ]; nlinarith [abs_nonneg t]
  have h2 : |ℓ * t| ≤ 1 := by linarith
  have h3 := Real.abs_exp_sub_one_sub_id_le h2
  have h4 : (ℓ * t) ^ 2 ≤ ℓ ^ 2 := by
    rw [← sq_abs (ℓ * t)]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have h5 := Real.add_one_le_exp (ℓ * t)
  have h6 := neg_abs_le (ℓ * t)
  have h7 := le_abs_self (ℓ * t)
  have h8 := le_abs_self (Real.exp (ℓ * t) - 1 - ℓ * t)
  constructor
  · linarith
  · nlinarith

noncomputable def cgH (y : ℝ) : ℝ := 1 / 2 + (y - 1 / 2) * Real.smoothTransition (2 * y - 1)

noncomputable def cgG (y : ℝ) : ℝ := (cgH y)⁻¹

lemma cgH_ge (y : ℝ) : 1 / 2 ≤ cgH y := by
  unfold cgH
  rcases le_or_gt y (1 / 2) with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith)]; simp
  · have := Real.smoothTransition.nonneg (2 * y - 1)
    nlinarith

lemma cgH_contDiff : ContDiff ℝ ∞ cgH := by
  unfold cgH
  have : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  fun_prop

lemma cgG_contDiff : ContDiff ℝ ∞ cgG :=
  cgH_contDiff.inv (fun y => by have := cgH_ge y; positivity)

lemma cgG_eq {y : ℝ} (hy : 1 ≤ y) : cgG y = y⁻¹ := by
  unfold cgG cgH
  rw [Real.smoothTransition.one_of_one_le (by linarith)]
  congr 1; ring

lemma cg_iota_bound (A : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (ψ : ℝ → ℝ), ContDiff ℝ ∞ ψ → ∀ w, ψ w ∈ Icc (1 : ℝ) 3 →
    (∀ i, 1 ≤ i → i ≤ A → |iteratedDeriv i ψ w| ≤ 1) →
    ∀ k ≤ A, |iteratedDeriv k (cgG ∘ ψ) w| ≤ K := by
  obtain ⟨C, hC0, hC⟩ := cg_exists_bound_on cgG cgG_contDiff (isCompact_Icc (a := (1 : ℝ)) (b := 3)) A
  refine ⟨(A.factorial : ℝ) * C, by positivity, ?_⟩
  intro ψ hψ w hw hd k hk
  have h := norm_iteratedFDeriv_comp_le cgG_contDiff hψ (n := k) (by exact_mod_cast le_top) w
    (C := C) (D := 1)
    (fun i hi => by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
      exact hC i (hi.trans hk) (ψ w) hw)
    (fun i hi1 hi2 => by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs, one_pow]
      exact hd i hi1 (hi2.trans hk))
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs, one_pow, mul_one] at h
  refine h.trans ?_
  gcongr

noncomputable def cgPhase (ℓ lam m β w : ℝ) : ℝ :=
  lam * (2 * w - m) + β * (Real.exp (ℓ * w) + Real.exp (ℓ * (m - w)))

lemma cg_hasDerivAt_phase {ℓ lam m β : ℝ} (hlam : lam ≠ 0) (w : ℝ) :
    HasDerivAt (cgPhase ℓ lam m β) (lam * cgPair 2 (β * ℓ / lam) (-(β * ℓ / lam)) ℓ m w) w := by
  have := ((hasDerivAt_id w).const_mul (2 * lam)).add (cg_hasDerivAt_pair (-(lam * m)) β β ℓ m w)
  convert this using 1
  · funext v; simp only [cgPhase, cgPair, Pi.add_apply, id]; ring
  · simp only [cgPair]; field_simp; ring

theorem nsp_chirp (A : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ ℓ lam m β : ℝ, 0 < ℓ → ℓ ≤ 1 / 4 → 0 < lam →
    |β| * ℓ ^ 2 ≤ lam / 4 →
    ‖∫ w, ((chirpBump w * chirpBump (m - w) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (cgPhase ℓ lam m β w : ℂ))‖ ≤ C * lam⁻¹ ^ A := by
  obtain ⟨B, hB0, hB⟩ := cg_bump_bound A
  obtain ⟨K, hK0, hK⟩ := cg_iota_bound A
  refine ⟨2 * (2 ^ A * K) ^ A * (2 ^ A * B * B) + 1, by positivity, ?_⟩
  intro ℓ lam m β hℓ hℓ1 hlam hβ
  set γ := β * ℓ / lam with hγ_def
  have hγ : |γ| * ℓ ≤ 1 / 4 := by
    rw [hγ_def, abs_div, abs_mul, abs_of_pos hℓ, abs_of_pos hlam, div_mul_eq_mul_div,
      div_le_iff₀ hlam]
    nlinarith
  set S : Set ℝ := {w | |w| ≤ 1} ∩ {w | |m - w| ≤ 1} with hS_def
  have hS : IsClosed S :=
    (isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop))
  have hS1 : S ⊆ Icc (-1) 1 := fun w hw => abs_le.mp hw.1
  set ψ := cgPair 2 γ (-γ) ℓ m with hψ_def
  have hψc : ContDiff ℝ ∞ ψ := cgPair_contDiff _ _ _ _ _
  have hγ0 : 0 ≤ |γ| := abs_nonneg _
  have hψS : ∀ w ∈ S, ψ w ∈ Icc (1 : ℝ) 3 := by
    intro w hw
    obtain ⟨a1, a2⟩ := cg_exp_bounds hℓ.le hℓ1 hw.1
    obtain ⟨b1, b2⟩ := cg_exp_bounds hℓ.le hℓ1 hw.2
    have hd : |Real.exp (ℓ * w) - Real.exp (ℓ * (m - w))| ≤ 3 * ℓ := by
      rw [abs_le]; constructor <;> linarith
    have he : |γ * (Real.exp (ℓ * w) - Real.exp (ℓ * (m - w)))| ≤ 3 / 4 := by
      rw [abs_mul]
      calc |γ| * |Real.exp (ℓ * w) - Real.exp (ℓ * (m - w))| ≤ |γ| * (3 * ℓ) :=
            mul_le_mul_of_nonneg_left hd hγ0
        _ ≤ 3 / 4 := by nlinarith
    have hψw : ψ w = 2 + γ * (Real.exp (ℓ * w) - Real.exp (ℓ * (m - w))) := by
      simp only [hψ_def, cgPair]; ring
    rw [hψw]
    obtain ⟨c1, c2⟩ := abs_le.mp he
    constructor <;> linarith
  have hψd : ∀ w ∈ S, ∀ i, 1 ≤ i → |iteratedDeriv i ψ w| ≤ 1 := by
    intro w hw i hi
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    obtain ⟨a1, a2⟩ := cg_exp_bounds hℓ.le hℓ1 hw.1
    obtain ⟨b1, b2⟩ := cg_exp_bounds hℓ.le hℓ1 hw.2
    rw [hψ_def, cgPair_iteratedDeriv]
    simp only [cgPair, zero_add]
    have hpow : ℓ ^ (k + 1) ≤ ℓ := pow_le_of_le_one hℓ.le (by linarith) (by omega)
    have hpow0 : 0 ≤ ℓ ^ (k + 1) := by positivity
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_neg, abs_pow, abs_pow, abs_neg, abs_of_pos hℓ,
      abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
    have h1 : |γ| * ℓ ^ (k + 1) ≤ 1 / 4 := (mul_le_mul_of_nonneg_left hpow hγ0).trans hγ
    have h2 : 0 ≤ |γ| * ℓ ^ (k + 1) := by positivity
    nlinarith [Real.exp_pos (ℓ * w), Real.exp_pos (ℓ * (m - w))]
  have hιψ : ∀ w ∈ S, (cgG ∘ ψ) w * ψ w = 1 := by
    intro w hw
    have h1 := (hψS w hw).1
    rw [Function.comp_apply, cgG_eq h1, inv_mul_cancel₀ (by linarith)]
  have hΦ : ∀ w, HasDerivAt (cgPhase ℓ lam m β) (lam * ψ w) w := cg_hasDerivAt_phase hlam.ne'
  have hb2 : ContDiff ℝ ∞ (fun y => chirpBump (m - y)) :=
    chirpBump.contDiff.comp (contDiff_const.sub contDiff_id)
  have hf : NSGood S A (2 ^ A * B * B) (fun w => chirpBump w * chirpBump (m - w)) := by
    refine ⟨chirpBump.contDiff.mul hb2, ?_, ?_⟩
    · intro w hw
      simp only [hS_def, mem_inter_iff, mem_ofPred_eq, not_and_or, not_le] at hw
      show chirpBump w * chirpBump (m - w) = 0
      rcases hw with h | h
      · rw [cg_bump_zero h.le, zero_mul]
      · rw [cg_bump_zero h.le, mul_zero]
    · intro k hk w
      have h := cg_abs_iteratedDeriv_mul_le chirpBump.contDiff hb2 k w (M := B) (K := B)
        (fun i hi => hB i (hi.trans hk) w)
        (fun i hi => by
          rw [iteratedDeriv_comp_const_sub]
          simp only
          rw [smul_eq_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
            one_mul]
          exact hB i (hi.trans hk) _) hB0
      refine h.trans ?_
      gcongr
      · norm_num
  have := nsp_abstract hS hS1 hlam (cgG_contDiff.comp hψc) hΦ hιψ hK0 A
    (fun k hk w hw => hK ψ hψc w (hψS w hw) (fun i hi1 _ => hψd w hw i hi1) k hk) _ _ hf
  refine le_trans this ?_
  have : 0 ≤ lam⁻¹ ^ A := by positivity
  nlinarith

lemma cg_u0_pos : (0 : ℝ) < u₀ := by norm_num [u₀]

lemma cg_chirp_measurable (u ℓ τ : ℝ) : Measurable (chirp u ℓ τ) := by
  unfold chirp
  refine Measurable.ite (measurableSet_lt measurable_const measurable_id) ?_ measurable_const
  have hb : Measurable (chirpBump : ℝ → ℝ) := chirpBump.continuous.measurable
  fun_prop

lemma cg_chirp_norm_le_one (u ℓ τ y : ℝ) : ‖chirp u ℓ τ y‖ ≤ 1 := by
  unfold chirp
  split_ifs
  · rw [norm_mul, cg_norm_cexp_I_mul, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg chirpBump.nonneg]
    exact chirpBump.le_one
  · simp

lemma cg_chirp_supp {ℓ τ y : ℝ} (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1 / 4) (h : chirp u₀ ℓ τ y ≠ 0) :
    0 < y ∧ u₀ / 2 ≤ y ∧ y ≤ 2 * u₀ := by
  unfold chirp at h
  split_ifs at h with hy
  swap
  · exact absurd rfl h
  have hb : chirpBump (Real.log (y / u₀) / ℓ) ≠ 0 := by
    intro h0; apply h; rw [h0]; simp
  have h1 := cg_bump_ne_zero hb
  rw [abs_div, abs_of_pos hℓ, div_lt_one hℓ] at h1
  have hu := cg_u0_pos
  have hyu : 0 < y / u₀ := div_pos hy hu
  have h4 : |4 * Real.log (y / u₀)| ≤ 1 := by rw [abs_mul]; norm_num; linarith
  have := cg_exp_bounds (t := 4 * Real.log (y / u₀)) (ℓ := 1 / 4) (by norm_num) le_rfl h4
  rw [show (1 / 4 : ℝ) * (4 * Real.log (y / u₀)) = Real.log (y / u₀) by ring, Real.exp_log hyu] at this
  obtain ⟨a1, a2⟩ := this
  rw [le_div_iff₀ hu] at a1
  rw [div_le_iff₀ hu] at a2
  refine ⟨hy, by linarith, by linarith⟩

lemma cg_norm_cexp_two_pi (t : ℝ) :
    ‖Complex.exp ((2 * Real.pi * Complex.I) * (t : ℂ))‖ = 1 := by
  rw [show (2 * Real.pi * Complex.I) * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma cg_kernel_supp {ℓ τ x α r s : ℝ} (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1 / 4) (hx : 0 < x)
    (h : Exc.geoKernel (chirp u₀ ℓ τ) (chirp u₀ ℓ τ) α α x r s ≠ 0) :
    0 < r ∧ u₀ / 2 ≤ r ∧ r ≤ 2 * u₀ ∧ |s| ≤ 2 * x / u₀ ∧ x / (2 * u₀) ≤ Real.sqrt (1 + s ^ 2) := by
  have hr : chirp u₀ ℓ τ r ≠ 0 := fun h0 => h (by simp [Exc.geoKernel, h0])
  have hρ : chirp u₀ ℓ τ (x ^ 2 / (r * (1 + s ^ 2))) ≠ 0 := fun h0 => h (by simp [Exc.geoKernel, h0])
  obtain ⟨r0, r1, r2⟩ := cg_chirp_supp hℓ hℓ1 hr
  obtain ⟨p0, p1, p2⟩ := cg_chirp_supp hℓ hℓ1 hρ
  have hu := cg_u0_pos
  set Q := 1 + s ^ 2 with hQ_def
  have hQ : 0 < Q := by positivity
  set ρ := x ^ 2 / (r * Q) with hρ_def
  have hx2 : x ^ 2 = r * ρ * Q := by rw [hρ_def]; field_simp
  have hrρ1 : r * ρ ≤ (2 * u₀) * (2 * u₀) := mul_le_mul r2 p2 p0.le (by positivity)
  have hrρ2 : (u₀ / 2) * (u₀ / 2) ≤ r * ρ := mul_le_mul r1 p1 (by positivity) r0.le
  have hA : x ^ 2 ≤ (2 * u₀) * (2 * u₀) * Q := by rw [hx2]; exact mul_le_mul_of_nonneg_right hrρ1 hQ.le
  have hB : (u₀ / 2) * (u₀ / 2) * Q ≤ x ^ 2 := by rw [hx2]; exact mul_le_mul_of_nonneg_right hrρ2 hQ.le
  refine ⟨r0, r1, r2, ?_, ?_⟩
  · apply abs_le_of_sq_le_sq _ (by positivity)
    rw [div_pow, le_div_iff₀ (by positivity)]
    nlinarith
  · rw [Real.le_sqrt (by positivity) hQ.le, div_pow, div_le_iff₀ (by positivity)]
    nlinarith

lemma cg_kernel_norm_le {ℓ τ x α : ℝ} (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1 / 4) (hx : 0 < x) (r s : ℝ) :
    ‖Exc.geoKernel (chirp u₀ ℓ τ) (chirp u₀ ℓ τ) α α x r s‖ ≤
      (Icc (u₀ / 2) (2 * u₀) ×ˢ Icc (-(2 * x / u₀)) (2 * x / u₀)).indicator (fun _ => 2 / u₀) (r, s) := by
  have hu := cg_u0_pos
  by_cases h : Exc.geoKernel (chirp u₀ ℓ τ) (chirp u₀ ℓ τ) α α x r s = 0
  · rw [h, norm_zero]
    exact Set.indicator_nonneg (fun _ _ => by positivity) _
  obtain ⟨r0, r1, r2, hs, _⟩ := cg_kernel_supp hℓ hℓ1 hx h
  rw [Set.indicator_of_mem (by exact ⟨⟨r1, r2⟩, abs_le.mp hs⟩)]
  have hQ : 1 ≤ Real.sqrt (1 + s ^ 2) := by
    rw [Real.le_sqrt zero_le_one (by positivity)]; nlinarith
  unfold Exc.geoKernel
  rw [norm_smul, norm_mul, norm_mul, Complex.norm_conj, cg_norm_cexp_two_pi, mul_one,
    Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h1 := cg_chirp_norm_le_one u₀ ℓ τ r
  have h2 := cg_chirp_norm_le_one u₀ ℓ τ (x ^ 2 / (r * (1 + s ^ 2)))
  calc 1 / (r * Real.sqrt (1 + s ^ 2)) * (‖chirp u₀ ℓ τ r‖ * ‖chirp u₀ ℓ τ (x ^ 2 / (r * (1 + s ^ 2)))‖)
      ≤ 1 / (r * Real.sqrt (1 + s ^ 2)) * (1 * 1) := by gcongr
    _ ≤ 1 / (u₀ / 2 * 1) := by
        rw [mul_one, mul_one, mul_one]
        apply one_div_le_one_div_of_le (by positivity)
        nlinarith
    _ = 2 / u₀ := by field_simp

lemma cg_kernel_integrable {ℓ τ x α : ℝ} (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1 / 4) (hx : 0 < x) :
    Integrable (Function.uncurry fun r s => Exc.geoKernel (chirp u₀ ℓ τ) (chirp u₀ ℓ τ) α α x r s)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
  have hc := cg_chirp_measurable u₀ ℓ τ
  have hm : Measurable (Function.uncurry fun r s =>
      Exc.geoKernel (chirp u₀ ℓ τ) (chirp u₀ ℓ τ) α α x r s) := by
    change Measurable (fun p : ℝ × ℝ => Exc.geoKernel (chirp u₀ ℓ τ) (chirp u₀ ℓ τ) α α x p.1 p.2)
    unfold Exc.geoKernel
    fun_prop
  set R := Icc (u₀ / 2) (2 * u₀) ×ˢ Icc (-(2 * x / u₀)) (2 * x / u₀)
  have hR : MeasurableSet R := measurableSet_Icc.prod measurableSet_Icc
  have hg : Integrable (R.indicator (fun _ => 2 / u₀)) ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    rw [integrable_indicator_iff hR]
    refine integrableOn_const ?_
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top
      (ne_top_of_le_ne_top measure_Icc_lt_top.ne (Measure.restrict_apply_le _ _))
      measure_Icc_lt_top.ne
  refine hg.mono' hm.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
  exact cg_kernel_norm_le hℓ hℓ1 hx p.1 p.2

lemma cg_chirp_exp {ℓ τ : ℝ} (hℓ : 0 < ℓ) (t : ℝ) :
    chirp u₀ ℓ τ (u₀ * Real.exp (ℓ * t)) =
      ((chirpBump t : ℝ) : ℂ) * Complex.exp (Complex.I * ((τ * (ℓ * t) : ℝ) : ℂ)) := by
  have hu := cg_u0_pos
  have hpos : 0 < u₀ * Real.exp (ℓ * t) := by positivity
  have hlog : Real.log (u₀ * Real.exp (ℓ * t) / u₀) = ℓ * t := by
    rw [mul_div_cancel_left₀ _ hu.ne', Real.log_exp]
  rw [chirp, ite_eq_left_of_eq_true _ _ (eq_true hpos), hlog, mul_div_cancel_left₀ _ hℓ.ne']

lemma cg_r_integral_eq {ℓ τ x α : ℝ} (hℓ : 0 < ℓ) (hx : 0 < x) (s : ℝ) :
    ∫ r in Ioi (0 : ℝ), Exc.geoKernel (chirp u₀ ℓ τ) (chirp u₀ ℓ τ) α α x r s =
      ((ℓ / Real.sqrt (1 + s ^ 2) : ℝ) : ℂ) *
        ∫ w, ((chirpBump w * chirpBump (Real.log (x ^ 2 / (u₀ ^ 2 * (1 + s ^ 2))) / ℓ - w) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (cgPhase ℓ (τ * ℓ) (Real.log (x ^ 2 / (u₀ ^ 2 * (1 + s ^ 2))) / ℓ)
            (2 * Real.pi * α * s * u₀) w : ℂ)) := by
  have hu := cg_u0_pos
  set m := Real.log (x ^ 2 / (u₀ ^ 2 * (1 + s ^ 2))) / ℓ with hm_def
  have hQ : 0 < 1 + s ^ 2 := by positivity
  have hP : 0 < x ^ 2 / (u₀ ^ 2 * (1 + s ^ 2)) := by positivity
  have hm : Real.exp (ℓ * m) = x ^ 2 / (u₀ ^ 2 * (1 + s ^ 2)) := by
    rw [hm_def, mul_div_cancel₀ _ hℓ.ne', Real.exp_log hP]
  have himg : (fun w => u₀ * Real.exp (ℓ * w)) '' univ = Ioi 0 := by
    ext r
    simp only [mem_image, mem_univ, true_and, mem_Ioi]
    constructor
    · rintro ⟨w, rfl⟩; positivity
    · intro hr
      refine ⟨Real.log (r / u₀) / ℓ, ?_⟩
      rw [mul_div_cancel₀ _ hℓ.ne', Real.exp_log (div_pos hr hu)]
      field_simp
  have hderiv : ∀ w ∈ (univ : Set ℝ), HasDerivWithinAt (fun w => u₀ * Real.exp (ℓ * w))
      (u₀ * (Real.exp (ℓ * w) * (ℓ * 1))) univ w :=
    fun w _ => (((hasDerivAt_id w).const_mul ℓ).exp.const_mul u₀).hasDerivWithinAt
  have hinj : InjOn (fun w => u₀ * Real.exp (ℓ * w)) univ := by
    intro a _ b _ hab
    have := Real.exp_injective (mul_left_cancel₀ hu.ne' hab)
    exact mul_left_cancel₀ hℓ.ne' this
  rw [← himg, integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hderiv hinj,
    Measure.restrict_univ, ← integral_const_mul]
  congr 1
  funext w
  have hE := Real.exp_pos (ℓ * w)
  have hρ : x ^ 2 / (u₀ * Real.exp (ℓ * w) * (1 + s ^ 2)) = u₀ * Real.exp (ℓ * (m - w)) := by
    rw [show ℓ * (m - w) = ℓ * m - ℓ * w by ring, Real.exp_sub, hm]
    field_simp
  simp only [Exc.geoKernel]
  rw [hρ, cg_chirp_exp hℓ, cg_chirp_exp hℓ, smul_smul]
  have hsc : |u₀ * (Real.exp (ℓ * w) * (ℓ * 1))| * (1 / (u₀ * Real.exp (ℓ * w) * Real.sqrt (1 + s ^ 2))) =
      ℓ / Real.sqrt (1 + s ^ 2) := by
    rw [abs_of_pos (by positivity)]
    have : 0 < Real.sqrt (1 + s ^ 2) := Real.sqrt_pos.2 hQ
    field_simp
  rw [hsc, Complex.real_smul]
  set sφ : ℝ := s * (α * (u₀ * Real.exp (ℓ * w)) + α * (u₀ * Real.exp (ℓ * (m - w)))) with hsφ
  have hexp : Complex.exp (Complex.I * ((τ * (ℓ * w) : ℝ) : ℂ)) *
      (starRingEnd ℂ) (Complex.exp (Complex.I * ((τ * (ℓ * (m - w)) : ℝ) : ℂ))) *
      Complex.exp ((2 * Real.pi * Complex.I) * ((sφ : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (cgPhase ℓ (τ * ℓ) m (2 * Real.pi * α * s * u₀) w : ℂ)) := by
    rw [← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, cgPhase, hsφ]
    push_cast
    ring
  rw [← hexp]
  simp only [map_mul, Complex.conj_ofReal]
  push_cast
  ring

lemma cg_lt_abs_of_not_mem {Y w : ℝ} (hw : w ∉ Icc (-Y) Y) : Y < |w| := by
  simp only [mem_Icc, not_and_or, not_le] at hw
  rcases hw with h | h
  · exact lt_abs.2 (Or.inr (by linarith))
  · exact lt_abs.2 (Or.inl h)

theorem chirpGeo_small' (A : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (τ ℓ x α : ℝ), 1 ≤ τ → 0 < ℓ → ℓ ≤ 1 / 4 →
    (α = 1 ∨ α = -1) → 0 < x → 16 * Real.pi * ℓ * x ≤ τ →
    ‖Exc.geoProfile (chirp u₀ ℓ τ) (chirp u₀ ℓ τ) α α x‖ ≤ C * (τ * ℓ)⁻¹ ^ A := by
  obtain ⟨C, hC0, hC⟩ := nsp_chirp A
  refine ⟨2 * C, by positivity, ?_⟩
  intro τ ℓ x α hτ hℓ hℓ1 hα hx hτx
  have hu := cg_u0_pos
  have hαabs : |α| = 1 := by rcases hα with rfl | rfl <;> simp
  have hlam : 0 < τ * ℓ := mul_pos (by linarith) hℓ
  set Y := 2 * x / u₀ with hY
  have hY0 : 0 ≤ Y := by positivity
  set L := C * (τ * ℓ)⁻¹ ^ A with hL
  have hL0 : 0 ≤ L := by positivity
  set D := ℓ * (2 * u₀ / x) * L with hD
  have hbound : ∀ s, ‖∫ r in Ioi (0 : ℝ), Exc.geoKernel (chirp u₀ ℓ τ) (chirp u₀ ℓ τ) α α x r s‖ ≤ D ∧
      (Y < |s| → ∫ r in Ioi (0 : ℝ), Exc.geoKernel (chirp u₀ ℓ τ) (chirp u₀ ℓ τ) α α x r s = 0) := by
    intro s
    by_cases hz : ∀ r ∈ Ioi (0 : ℝ), Exc.geoKernel (chirp u₀ ℓ τ) (chirp u₀ ℓ τ) α α x r s = 0
    · rw [setIntegral_eq_zero_of_forall_eq_zero hz, norm_zero]
      exact ⟨by positivity, fun _ => rfl⟩
    push Not at hz
    obtain ⟨r, _, hr⟩ := hz
    obtain ⟨_, _, _, hs, hsq⟩ := cg_kernel_supp hℓ hℓ1 hx hr
    refine ⟨?_, fun h => absurd hs (not_le.2 h)⟩
    rw [cg_r_integral_eq hℓ hx s, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    have hβ : |2 * Real.pi * α * s * u₀| * ℓ ^ 2 ≤ τ * ℓ / 4 := by
      rw [show |2 * Real.pi * α * s * u₀| = 2 * Real.pi * (|s| * u₀) by
        rw [abs_mul, abs_mul, abs_mul, hαabs, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi),
          abs_of_pos hu]; ring]
      have h1 : |s| * u₀ ≤ 2 * x := by rw [le_div_iff₀ hu] at hs; linarith
      nlinarith [mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 2 * Real.pi * ℓ ^ 2),
        mul_le_mul_of_nonneg_right hτx hℓ.le]
    have hN := hC ℓ (τ * ℓ) (Real.log (x ^ 2 / (u₀ ^ 2 * (1 + s ^ 2))) / ℓ) _ hℓ hℓ1 hlam hβ
    have hsq0 : 0 < x / (2 * u₀) := by positivity
    have hlq : ℓ / Real.sqrt (1 + s ^ 2) ≤ ℓ * (2 * u₀ / x) :=
      calc ℓ / Real.sqrt (1 + s ^ 2) ≤ ℓ / (x / (2 * u₀)) := div_le_div_of_nonneg_left hℓ.le hsq0 hsq
        _ = ℓ * (2 * u₀ / x) := by field_simp
    exact mul_le_mul hlq hN (norm_nonneg _) (by positivity)
  unfold Exc.geoProfile
  rw [integral_integral_swap (cg_kernel_integrable hℓ hℓ1 hx),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (-Y) Y)
      (fun s hs => (hbound s).2 (cg_lt_abs_of_not_mem hs))]
  have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Icc (-Y) Y) measure_Icc_lt_top
    (fun s _ => (hbound s).1)
  rw [Real.volume_real_Icc_of_le (by linarith)] at h
  refine h.trans ?_
  have hDY : D * (Y - -Y) = 8 * ℓ * L := by
    rw [hD, hY]; field_simp; ring
  rw [hDY]
  nlinarith

end BlueMod.FI.Sieve
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/FixedIndex/SieveChirpProf.lean (this project)
section
namespace BlueMod.FI.Sieve

open MeasureTheory Set

noncomputable section

lemma cp_thpar_eq_zero {r : ℝ} (hr : 1 / 4 ≤ r) : thpar r = 0 := by
  unfold thpar
  exact Real.sqrt_eq_zero'.mpr (by linarith)

lemma cp_kerKs_eq {r : ℝ} (hr : 1 / 4 ≤ r) (y : ℝ) :
    (kerKs r y : ℂ) = Erdos287.BesselTransform.K ((tpar r : ℂ) * Complex.I) y := by
  rw [kerKs, Erdos287.BesselTransform.K, integral_Ici_eq_integral_Ioi, ← integral_complex_ofReal]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro v _
  simp only [Erdos287.BesselTransform.kIntegrand, cp_thpar_eq_zero hr, zero_mul, Real.cosh_zero,
    one_mul]
  rw [show (tpar r : ℂ) * Complex.I * (v : ℂ) = ((tpar r * v : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.cosh_mul_I]
  push_cast
  ring_nf

def cpB (ℓ w : ℝ) : ℝ := chirpBump (w / ℓ)

lemma cpB_nonneg (ℓ w : ℝ) : 0 ≤ cpB ℓ w := chirpBump.nonneg

lemma cpB_le_one (ℓ w : ℝ) : cpB ℓ w ≤ 1 := chirpBump.le_one

lemma cpB_eq_one {ℓ w : ℝ} (hℓ : 0 < ℓ) (hw : |w| ≤ ℓ / 2) : cpB ℓ w = 1 := by
  apply chirpBump.one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_div, abs_of_pos hℓ]
  show |w| / ℓ ≤ 1 / 2
  rw [div_le_iff₀ hℓ]
  linarith

lemma cpB_eq_zero {ℓ w : ℝ} (hℓ : 0 < ℓ) (hw : ℓ ≤ |w|) : cpB ℓ w = 0 := by
  apply chirpBump.zero_of_le_dist
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hℓ]
  show 1 ≤ |w| / ℓ
  rw [le_div_iff₀ hℓ]
  linarith

lemma cpB_lt {ℓ w : ℝ} (hℓ : 0 < ℓ) (hw : cpB ℓ w ≠ 0) : |w| < ℓ := by
  by_contra h
  push Not at h
  exact hw (cpB_eq_zero hℓ h)

lemma continuous_cpB (ℓ : ℝ) : Continuous (cpB ℓ) :=
  chirpBump.continuous.comp (continuous_id.div_const ℓ)

lemma cp_notMem_Icc {ℓ w : ℝ} (hw : w ∉ Icc (-ℓ) ℓ) : ℓ ≤ |w| := by
  simp only [mem_Icc, not_and_or, not_le] at hw
  rcases hw with h | h
  · exact le_trans (by linarith) (neg_le_abs w)
  · exact le_trans h.le (le_abs_self w)

lemma cp_integrable {ℓ : ℝ} (hℓ : 0 < ℓ) {g : ℝ → ℂ} (hg : Continuous g) :
    Integrable (fun w => (cpB ℓ w : ℂ) * g w) := by
  apply Continuous.integrable_of_hasCompactSupport
  · exact (Complex.continuous_ofReal.comp (continuous_cpB ℓ)).mul hg
  · apply HasCompactSupport.intro (isCompact_Icc (a := -ℓ) (b := ℓ))
    intro w hw
    simp [cpB_eq_zero hℓ (cp_notMem_Icc hw)]

lemma cp_integrable_re {ℓ : ℝ} (hℓ : 0 < ℓ) : Integrable (cpB ℓ) := by
  apply Continuous.integrable_of_hasCompactSupport (continuous_cpB ℓ)
  apply HasCompactSupport.intro (isCompact_Icc (a := -ℓ) (b := ℓ))
  intro w hw
  exact cpB_eq_zero hℓ (cp_notMem_Icc hw)

lemma cp_integral_le {ℓ : ℝ} (hℓ : 0 < ℓ) : ∫ w, cpB ℓ w ≤ 2 * ℓ := by
  have hi : Integrable ((Icc (-ℓ) ℓ).indicator (1 : ℝ → ℝ)) :=
    (continuous_one.integrableOn_Icc).integrable_indicator measurableSet_Icc
  calc ∫ w, cpB ℓ w ≤ ∫ w, (Icc (-ℓ) ℓ).indicator (1 : ℝ → ℝ) w := by
        apply integral_mono (cp_integrable_re hℓ) hi
        intro w
        by_cases h : w ∈ Icc (-ℓ) ℓ
        · rw [indicator_of_mem h]
          exact cpB_le_one ℓ w
        · rw [indicator_of_notMem h, cpB_eq_zero hℓ (cp_notMem_Icc h)]
    _ = 2 * ℓ := by
        rw [integral_indicator_one measurableSet_Icc, Real.volume_real_Icc_of_le (by linarith)]
        ring

lemma cp_u₀_pos : 0 < u₀ := by unfold u₀; norm_num

lemma cp_probeProf_eq {r : ℝ} (hr : 1 / 4 ≤ r) (ℓ τ : ℝ) :
    probeProf (chirp u₀ ℓ τ) r = ∫ w : ℝ, (cpB ℓ w : ℂ) *
      (Erdos287.SpectralProbe.logPhase τ w *
      Erdos287.BesselTransform.K ((tpar r : ℂ) * Complex.I) (Erdos287.SpectralProbe.highArgument w)) := by
  unfold probeProf cpB
  rw [← integral_comp_exp, ← integral_add_right_eq_self _ (Real.log u₀)]
  congr 1
  funext w
  have hu := cp_u₀_pos
  have he : Real.exp (w + Real.log u₀) = u₀ * Real.exp w := by
    rw [Real.exp_add, Real.exp_log hu, mul_comm]
  have hl : Real.log (u₀ * Real.exp w / u₀) = w := by
    rw [mul_div_cancel_left₀ _ hu.ne', Real.log_exp]
  have ha : 2 * Real.pi * (u₀ * Real.exp w) = Erdos287.SpectralProbe.highArgument w := by
    unfold Erdos287.SpectralProbe.highArgument u₀
    ring
  simp only [he]
  have hpos : (0 : ℝ) < u₀ * Real.exp w := by positivity
  simp only [chirp, hpos, ↓reduceIte]
  rw [hl, ha, cp_kerKs_eq hr, Complex.real_smul]
  unfold Erdos287.SpectralProbe.logPhase
  have hx : (u₀ * Real.exp w) ≠ 0 := by positivity
  have hu' : (u₀ : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  push_cast
  field_simp

lemma cp_highArgument_le {w : ℝ} (hw : w ≤ 1 / 4) :
    Erdos287.SpectralProbe.highArgument w ≤ 1 / 60 := by
  have h2 : Real.exp w ≤ 2 := by
    calc Real.exp w ≤ Real.exp (Real.log 2) :=
          Real.exp_le_exp.mpr (by linarith [Real.log_two_gt_d9])
      _ = 2 := Real.exp_log (by norm_num)
  have hp := mul_le_mul_of_nonneg_right Real.pi_le_four (Real.exp_pos w).le
  unfold Erdos287.SpectralProbe.highArgument
  nlinarith

section
open Erdos287.BesselConnection Erdos287.BesselTransform Erdos287.BesselSeries Erdos287.SpectralProbe

theorem cp_kernel_sub_leading {t : ℝ} (ht : t ≠ 0) {w : ℝ}
    (hw : highArgument w ≤ 1 / 60) :
    ‖Erdos287.BesselTransform.K ((t : ℂ) * Complex.I) (highArgument w) - highLeading t w‖ ≤
      ‖Complex.Gamma ((t : ℂ) * Complex.I)‖ / 10000 := by
  have hstrip : (t : ℂ) * Complex.I ∈ orderStrip := by norm_num [orderStrip]
  have hx := highArgument_pos w
  have hm : ‖remainder (((highArgument w : ℂ) / 2) ^ 2)
      (-((t : ℂ) * Complex.I))‖ ≤ 1 / 10000 := by
    have h := norm_imaginary_remainder_lt (t := -t) hx.le hw
    simpa only [Complex.ofReal_neg, neg_mul] using h.le
  have hp := (norm_imaginary_remainder_lt (t := t) hx.le hw).le
  have he := K_eq_gamma_expansion hstrip (sin_pi_imag_ne_zero ht) hx
    (show highArgument w < 1 / 4 by linarith)
  have he' : Erdos287.BesselTransform.K ((t : ℂ) * Complex.I) (highArgument w) - highLeading t w =
      highCoefficientMinus t * logPhase (-t) w *
        remainder (((highArgument w : ℂ) / 2) ^ 2) (-((t : ℂ) * Complex.I)) +
      highCoefficientPlus t * logPhase t w *
        remainder (((highArgument w : ℂ) / 2) ^ 2) ((t : ℂ) * Complex.I) := by
    rw [he, show -((t : ℂ) * Complex.I) = ((-t : ℝ) : ℂ) * Complex.I by simp,
      cpow_highArgument, cpow_highArgument]
    unfold highLeading highCoefficientMinus highCoefficientPlus
    push_cast
    ring
  rw [he']
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_highCoefficientMinus, norm_highCoefficientPlus,
    norm_logPhase, norm_logPhase, mul_one]
  have hG := norm_nonneg (Complex.Gamma ((t : ℂ) * Complex.I))
  nlinarith [mul_le_mul_of_nonneg_left hm (show 0 ≤ ‖Complex.Gamma ((t : ℂ) * Complex.I)‖ / 2 by positivity),
    mul_le_mul_of_nonneg_left hp (show 0 ≤ ‖Complex.Gamma ((t : ℂ) * Complex.I)‖ / 2 by positivity)]

end

def cpF (ℓ k : ℝ) : ℂ := ∫ w, (cpB ℓ w : ℂ) * Erdos287.SpectralProbe.logPhase k w

lemma cp_re_F_ge {ℓ d : ℝ} (hℓ : 0 < ℓ) (hd : |d| ≤ 1 / (2 * ℓ)) :
    7 / 8 * ∫ w, cpB ℓ w ≤ (cpF ℓ d).re := by
  unfold cpF
  have hre : (∫ w, (cpB ℓ w : ℂ) * Erdos287.SpectralProbe.logPhase d w).re =
      ∫ w, ((cpB ℓ w : ℂ) * Erdos287.SpectralProbe.logPhase d w).re :=
    (integral_re (cp_integrable hℓ (Erdos287.SpectralProbe.continuous_logPhase d))).symm
  rw [hre, ← integral_const_mul]
  apply integral_mono ((cp_integrable_re hℓ).const_mul _)
    (cp_integrable hℓ (Erdos287.SpectralProbe.continuous_logPhase d)).re
  intro w
  simp only [Erdos287.SpectralProbe.logPhase, RCLike.re_to_complex, Complex.re_ofReal_mul,
    Complex.exp_ofReal_mul_I_re]
  rcases eq_or_ne (cpB ℓ w) 0 with h0 | h0
  · rw [h0]; simp
  have hw := cpB_lt hℓ h0
  have hdw : |d * w| ≤ 1 / 2 := by
    rw [abs_mul]
    calc |d| * |w| ≤ 1 / (2 * ℓ) * ℓ := mul_le_mul hd hw.le (abs_nonneg _) (by positivity)
      _ = 1 / 2 := by field_simp
  have hsq : (d * w) ^ 2 ≤ 1 / 4 := by
    rw [← sq_abs]; nlinarith [abs_nonneg (d * w)]
  have hc := Real.one_sub_sq_div_two_le_cos (x := d * w)
  nlinarith [cpB_nonneg ℓ w]

lemma cp_norm_F_le {ℓ S : ℝ} (hℓ : 0 < ℓ) (hS : 0 < S) :
    ‖cpF ℓ S‖ ≤ 2 / S + ((∫ w, cpB ℓ w) - ℓ) := by
  set s : Set ℝ := Icc (-(ℓ / 2)) (ℓ / 2) with hs
  have hph := Erdos287.SpectralProbe.continuous_logPhase S
  have hind : Integrable (s.indicator (Erdos287.SpectralProbe.logPhase S)) :=
    (hph.integrableOn_Icc).integrable_indicator measurableSet_Icc
  have hind1 : Integrable (s.indicator (1 : ℝ → ℝ)) :=
    (continuous_one.integrableOn_Icc).integrable_indicator measurableSet_Icc

  have hcore : ‖∫ w, s.indicator (Erdos287.SpectralProbe.logPhase S) w‖ ≤ 2 / S := by
    rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith)]
    have hc : ((S : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hS.ne') Complex.I_ne_zero
    have he : (fun w : ℝ => Erdos287.SpectralProbe.logPhase S w) =
        fun w : ℝ => Complex.exp (((S : ℂ) * Complex.I) * (w : ℂ)) := by
      funext w
      unfold Erdos287.SpectralProbe.logPhase
      congr 1
      push_cast
      ring
    have hn : ∀ x : ℝ, ‖Complex.exp (((S : ℂ) * Complex.I) * (x : ℂ))‖ = 1 := by
      intro x
      rw [show ((S : ℂ) * Complex.I) * (x : ℂ) = ((S * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [he, integral_exp_mul_complex hc, norm_div]
    have hnc : ‖(S : ℂ) * Complex.I‖ = S := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hS.le]
    rw [hnc, div_le_div_iff_of_pos_right hS]
    calc _ ≤ ‖Complex.exp (((S : ℂ) * Complex.I) * ((ℓ / 2 : ℝ) : ℂ))‖ +
          ‖Complex.exp (((S : ℂ) * Complex.I) * ((-(ℓ / 2) : ℝ) : ℂ))‖ := norm_sub_le _ _
      _ = 2 := by rw [hn, hn]; norm_num

  have hrest : ‖cpF ℓ S - ∫ w, s.indicator (Erdos287.SpectralProbe.logPhase S) w‖ ≤
      (∫ w, cpB ℓ w) - ℓ := by
    unfold cpF
    rw [← integral_sub (cp_integrable hℓ hph) hind]
    have hv : (∫ w, cpB ℓ w) - ℓ = ∫ w, (cpB ℓ w - s.indicator (1 : ℝ → ℝ) w) := by
      rw [integral_sub (cp_integrable_re hℓ) hind1, integral_indicator_one measurableSet_Icc,
        Real.volume_real_Icc_of_le (by linarith)]
      ring
    rw [hv]
    apply norm_integral_le_of_norm_le ((cp_integrable_re hℓ).sub hind1)
    refine Filter.Eventually.of_forall (fun w => ?_)
    simp only [Pi.sub_apply]
    by_cases h : w ∈ s
    · have h1 : cpB ℓ w = 1 := cpB_eq_one hℓ (abs_le.mpr ⟨by linarith [h.1], h.2⟩)
      rw [indicator_of_mem h, indicator_of_mem h, h1, Pi.one_apply]
      simp
    · rw [indicator_of_notMem h, indicator_of_notMem h, sub_zero, sub_zero, norm_mul,
        Erdos287.SpectralProbe.norm_logPhase, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (cpB_nonneg ℓ w)]
  calc ‖cpF ℓ S‖ ≤ ‖∫ w, s.indicator (Erdos287.SpectralProbe.logPhase S) w‖ +
        ‖cpF ℓ S - ∫ w, s.indicator (Erdos287.SpectralProbe.logPhase S) w‖ := norm_le_insert' _ _
    _ ≤ _ := add_le_add hcore hrest

section
open Erdos287.SpectralProbe

lemma cp_leading_eq (ℓ τ t : ℝ) (hℓ : 0 < ℓ) :
    (∫ w, (cpB ℓ w : ℂ) * (logPhase τ w * highLeading t w)) =
      highCoefficientMinus t * cpF ℓ (τ - t) + highCoefficientPlus t * cpF ℓ (τ + t) := by
  unfold cpF
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((cp_integrable hℓ (continuous_logPhase _)).const_mul _)
      ((cp_integrable hℓ (continuous_logPhase _)).const_mul _)]
  congr 1
  funext w
  unfold highLeading
  rw [sub_eq_add_neg, ← logPhase_mul, ← logPhase_mul]
  ring

lemma cp_error_le {ℓ τ t : ℝ} (hℓ : 0 < ℓ) (hℓ4 : ℓ ≤ 1 / 4) (ht : t ≠ 0) :
    ‖(∫ w, (cpB ℓ w : ℂ) * (logPhase τ w *
        Erdos287.BesselTransform.K ((t : ℂ) * Complex.I) (highArgument w))) -
      ∫ w, (cpB ℓ w : ℂ) * (logPhase τ w * highLeading t w)‖ ≤
      (∫ w, cpB ℓ w) * (‖Complex.Gamma ((t : ℂ) * Complex.I)‖ / 10000) := by
  have i1 : Integrable (fun w => (cpB ℓ w : ℂ) * (logPhase τ w *
      Erdos287.BesselTransform.K ((t : ℂ) * Complex.I) (highArgument w))) :=
    cp_integrable hℓ ((continuous_logPhase τ).mul (continuous_highKernel t))
  have i2 : Integrable (fun w => (cpB ℓ w : ℂ) * (logPhase τ w * highLeading t w)) :=
    cp_integrable hℓ ((continuous_logPhase τ).mul (continuous_highLeading t))
  rw [← integral_sub i1 i2, ← integral_mul_const]
  apply norm_integral_le_of_norm_le ((cp_integrable_re hℓ).mul_const _)
  refine Filter.Eventually.of_forall (fun w => ?_)
  rw [← mul_sub, ← mul_sub, norm_mul, norm_mul, norm_logPhase, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (cpB_nonneg ℓ w)]
  rcases eq_or_ne (cpB ℓ w) 0 with h0 | h0
  · rw [h0, zero_mul, zero_mul]
  have hw := cpB_lt hℓ h0
  have hw4 : w ≤ 1 / 4 := le_trans (le_abs_self w) (by linarith)
  exact mul_le_mul_of_nonneg_left (cp_kernel_sub_leading ht (cp_highArgument_le hw4))
    (cpB_nonneg ℓ w)

theorem cp_norm_profile_ge {τ ℓ r : ℝ} (hℓ : 0 < ℓ) (hℓ4 : ℓ ≤ 1 / 4) (hτℓ : 4 ≤ τ * ℓ)
    (hr : 1 / 4 ≤ r) (hm : |tpar r - τ| ≤ 1 / (2 * ℓ)) (ht : 0 < tpar r) :
    ‖Complex.Gamma ((tpar r : ℂ) * Complex.I)‖ * ℓ / 5 ≤ ‖probeProf (chirp u₀ ℓ τ) r‖ := by
  set t := tpar r with htdef
  set G := ‖Complex.Gamma ((t : ℂ) * Complex.I)‖ with hGdef
  set I := ∫ w, cpB ℓ w with hIdef
  have hG : 0 ≤ G := norm_nonneg _
  have hmm := abs_le.mp hm

  have hA := cp_re_F_ge (d := τ - t) hℓ (by rw [abs_sub_comm]; exact hm)
  have hA' : 7 / 8 * I ≤ ‖cpF ℓ (τ - t)‖ := hA.trans (Complex.re_le_norm _)
  have hSpos : 0 < τ + t := by
    have : 0 < τ := by
      by_contra h
      push Not at h
      nlinarith
    linarith
  have hB := cp_norm_F_le hℓ hSpos
  have h2S : 2 / (τ + t) ≤ 4 * ℓ / 15 := by
    rw [div_le_div_iff₀ hSpos (by norm_num : (0 : ℝ) < 15)]
    have h1 : 1 / (2 * ℓ) * ℓ = 1 / 2 := by field_simp
    have h2 : (τ - 1 / (2 * ℓ)) * ℓ ≤ t * ℓ := mul_le_mul_of_nonneg_right (by linarith) hℓ.le
    nlinarith
  have hI := cp_integral_le hℓ

  have hL : G / 2 * ‖cpF ℓ (τ - t)‖ - G / 2 * ‖cpF ℓ (τ + t)‖ ≤
      ‖∫ w, (cpB ℓ w : ℂ) * (logPhase τ w * highLeading t w)‖ := by
    rw [cp_leading_eq ℓ τ t hℓ]
    have h := norm_sub_le
      (highCoefficientMinus t * cpF ℓ (τ - t) + highCoefficientPlus t * cpF ℓ (τ + t))
      (highCoefficientPlus t * cpF ℓ (τ + t))
    rw [add_sub_cancel_right, norm_mul, norm_mul, norm_highCoefficientMinus,
      norm_highCoefficientPlus] at h
    linarith
  have hE := cp_error_le (τ := τ) hℓ hℓ4 ht.ne'
  rw [cp_probeProf_eq hr ℓ τ]
  have htri := norm_sub_le
    (∫ w, (cpB ℓ w : ℂ) * (logPhase τ w *
        Erdos287.BesselTransform.K ((t : ℂ) * Complex.I) (highArgument w)))
    ((∫ w, (cpB ℓ w : ℂ) * (logPhase τ w *
        Erdos287.BesselTransform.K ((t : ℂ) * Complex.I) (highArgument w))) -
      ∫ w, (cpB ℓ w : ℂ) * (logPhase τ w * highLeading t w))
  rw [sub_sub_cancel] at htri
  nlinarith [mul_le_mul_of_nonneg_left hA' (by positivity : 0 ≤ G / 2),
    mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ G / 2),
    mul_le_mul_of_nonneg_left h2S (by positivity : 0 ≤ G / 2),
    mul_le_mul_of_nonneg_left hI hG]

end

theorem chirpProf_lower4 : ∃ c₀ τ₀ : ℝ, 0 < c₀ ∧ 0 < τ₀ ∧ ∀ (τ ℓ r : ℝ), τ₀ ≤ τ → 0 < ℓ → ℓ ≤ 1 / 4 →
    4 ≤ τ * ℓ → 1 / 4 ≤ r → |tpar r - τ| ≤ 1 / (2 * ℓ) →
    c₀ * ℓ ^ 2 / τ ≤ Real.cosh (Real.pi * tpar r) * ‖probeProf (chirp u₀ ℓ τ) r‖ ^ 2 := by
  refine ⟨1 / 75, 1, by norm_num, by norm_num, ?_⟩
  intro τ ℓ r hτ hℓ hℓ4 hτℓ hr hm
  set t := tpar r with htdef
  have hmm := abs_le.mp hm
  have h12 : 1 / (2 * ℓ) ≤ τ / 8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have ht : 0 < t := by linarith
  have ht2 : 1 + t ≤ 3 * τ := by linarith
  have hP := cp_norm_profile_ge hℓ hℓ4 hτℓ hr hm ht
  set G := ‖Complex.Gamma ((t : ℂ) * Complex.I)‖ with hGdef
  have hΓ := Erdos287.BesselConnection.inv_one_add_le_cosh_mul_norm_Gamma_imag_sq ht
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ G * ℓ / 5) hP 2
  have hc := Real.cosh_pos (Real.pi * t)
  have h1 : ℓ ^ 2 / 25 * (1 / (1 + t)) ≤ Real.cosh (Real.pi * t) * ‖probeProf (chirp u₀ ℓ τ) r‖ ^ 2 := by
    calc ℓ ^ 2 / 25 * (1 / (1 + t)) ≤ ℓ ^ 2 / 25 * (Real.cosh (Real.pi * t) * G ^ 2) :=
          mul_le_mul_of_nonneg_left hΓ (by positivity)
      _ = Real.cosh (Real.pi * t) * (G * ℓ / 5) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsq hc.le
  refine le_trans ?_ h1
  rw [show 1 / 75 * ℓ ^ 2 / τ = ℓ ^ 2 / 25 * (1 / (3 * τ)) by field_simp; ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact one_div_le_one_div_of_le (by positivity) ht2

end

end BlueMod.FI.Sieve
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/FixedIndex/SieveClean.lean (this project)
section
namespace BlueMod.FI.Sieve

open MeasureTheory Set BlueMod.FI

def MaassSignSplit (Mo : SpecModel) : Prop :=
  ∀ (M : ℕ) (I : Finset ℤ) (a : ℤ → ℂ) (U : ℝ),
    Mo.μ M I a U ≤ (2 : ENNReal) • Mo.μ M (I.filter (fun n => 0 < n)) a U +
      (2 : ENNReal) • Mo.μ M (I.filter (fun n => n < 0)) a U

def MaassProbeBessel (Mo : SpecModel) : Prop :=
  ∀ (M : ℕ) (P l U : ℝ) (I : Finset ℤ) (a : ℤ → ℂ) (g : ℝ → ℂ) (B : Set ℝ),
    0 < M → 0 < P → 0 < l → MaassIdx P I → Continuous g → (∀ s, g s ≠ 0 → l ≤ s ∧ s ≤ 2 * l) →
    MeasurableSet B → B ⊆ Ici (1 / 4) →
    IntegrableOn (fun r => ‖probeProf g r‖ ^ 2) B (Mo.μ M I a U) ∧
    ∫ r in B, ‖probeProf g r‖ ^ 2 ∂(Mo.μ M I a U) ≤
      Exc.logMass g * l2 I a +
        ∑ m ∈ I, ∑ n ∈ I, ‖a m‖ * ‖a n‖ *
          ∑ i ∈ Finset.range ⌊2 * P / l⌋₊, (if M ∣ i + 1 then
            ‖klS n m (i + 1)‖ / ((i + 1 : ℕ) : ℝ) *
              ‖Exc.geoProfile g g (n.sign : ℝ) (m.sign : ℝ)
                (Real.sqrt ((n.natAbs : ℝ) * m.natAbs) / ((i + 1 : ℕ) : ℝ))‖ else 0)

theorem chirpProf_lower : ∃ c₀ τ₀ : ℝ, 0 < c₀ ∧ 0 < τ₀ ∧ ∀ (τ ℓ r : ℝ), τ₀ ≤ τ → 0 < ℓ → ℓ ≤ 1 / 4 →
    4 ≤ τ * ℓ → 1 / 4 ≤ r → |tpar r - τ| ≤ 1 / (2 * ℓ) →
    c₀ * ℓ ^ 2 / τ ≤ Real.cosh (Real.pi * tpar r) * ‖probeProf (chirp u₀ ℓ τ) r‖ ^ 2 :=
  chirpProf_lower4

theorem chirpGeo_small (A : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (τ ℓ x α : ℝ), 1 ≤ τ → 0 < ℓ → ℓ ≤ 1 / 4 →
    (α = 1 ∨ α = -1) → 0 < x → 16 * Real.pi * ℓ * x ≤ τ →
    ‖Exc.geoProfile (chirp u₀ ℓ τ) (chirp u₀ ℓ τ) α α x‖ ≤ C * (τ * ℓ)⁻¹ ^ A :=
  chirpGeo_small' A

lemma exp_half_le_two : Real.exp (1 / 2) ≤ 2 := by
  have h1 : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have h2 := Real.exp_one_lt_d9
  have h3 := Real.exp_pos (1 / 2)
  nlinarith

lemma chirpBump_eq_zero_of_le {x : ℝ} (hx : 1 ≤ |x|) : chirpBump x = 0 :=
  chirpBump.zero_of_le_dist (by show (1 : ℝ) ≤ dist x 0; rw [Real.dist_eq, sub_zero]; exact hx)

lemma norm_chirp_le_one (u ℓ τ s : ℝ) : ‖chirp u ℓ τ s‖ ≤ 1 := by
  unfold chirp
  split_ifs
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg chirpBump.nonneg,
      mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact chirpBump.le_one
  · simp

lemma chirp_ne_zero {u ℓ τ s : ℝ} (hu : 0 < u) (hℓ : 0 < ℓ) (h : chirp u ℓ τ s ≠ 0) :
    u * Real.exp (-ℓ) < s ∧ s < u * Real.exp ℓ := by
  unfold chirp at h
  split_ifs at h with hs
  · have hb : chirpBump (Real.log (s / u) / ℓ) ≠ 0 := by
      intro h0; apply h; rw [h0]; simp
    have hlt : |Real.log (s / u) / ℓ| < 1 := by
      by_contra hc; push Not at hc; exact hb (chirpBump_eq_zero_of_le hc)
    rw [abs_lt, lt_div_iff₀ hℓ, div_lt_iff₀ hℓ] at hlt
    have hsu : 0 < s / u := div_pos hs hu
    have h1 := Real.exp_lt_exp.mpr (show -ℓ < Real.log (s / u) by linarith [hlt.1])
    have h2 := Real.exp_lt_exp.mpr (show Real.log (s / u) < ℓ by linarith [hlt.2])
    rw [Real.exp_log hsu, lt_div_iff₀ hu] at h1
    rw [Real.exp_log hsu, div_lt_iff₀ hu] at h2
    constructor <;> linarith
  · exact absurd rfl h

lemma chirp_supp {u ℓ τ s : ℝ} (hu : 0 < u) (hℓ : 0 < ℓ) (hℓ4 : ℓ ≤ 1 / 4) (h : chirp u ℓ τ s ≠ 0) :
    u * Real.exp (-ℓ) ≤ s ∧ s ≤ 2 * (u * Real.exp (-ℓ)) := by
  obtain ⟨h1, h2⟩ := chirp_ne_zero hu hℓ h
  refine ⟨h1.le, h2.le.trans ?_⟩
  have he : Real.exp ℓ = Real.exp (-ℓ) * Real.exp (2 * ℓ) := by rw [← Real.exp_add]; ring_nf
  have h3 : Real.exp (2 * ℓ) ≤ 2 := (Real.exp_le_exp.mpr (by linarith)).trans exp_half_le_two
  have h4 : 0 < u * Real.exp (-ℓ) := by positivity
  rw [he]; nlinarith

lemma continuous_chirp {u ℓ : ℝ} (τ : ℝ) (hu : 0 < u) (hℓ : 0 < ℓ) : Continuous (chirp u ℓ τ) := by
  rw [continuous_iff_continuousAt]
  intro s
  rcases lt_or_ge 0 s with hs | hs
  · have heq : (fun x : ℝ => ((chirpBump (Real.log (x / u) / ℓ) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((τ * Real.log (x / u) : ℝ) : ℂ))) =ᶠ[nhds s] chirp u ℓ τ := by
      filter_upwards [lt_mem_nhds hs] with x hx
      simp [chirp, hx]
    refine ContinuousAt.congr ?_ heq
    have hlog : ContinuousAt (fun x : ℝ => Real.log (x / u)) s :=
      (continuousAt_id.div_const u).log (div_pos hs hu).ne'
    have hb : ContinuousAt (fun x : ℝ => ((chirpBump (Real.log (x / u) / ℓ) : ℝ) : ℂ)) s :=
      Complex.continuous_ofReal.continuousAt.comp
        (chirpBump.continuous.continuousAt.comp (hlog.div_const ℓ))
    have he : ContinuousAt
        (fun x : ℝ => Complex.exp (Complex.I * ((τ * Real.log (x / u) : ℝ) : ℂ))) s :=
      Complex.continuous_exp.continuousAt.comp
        (continuousAt_const.mul
          (Complex.continuous_ofReal.continuousAt.comp (continuousAt_const.mul hlog)))
    exact hb.mul he
  · have hpos : 0 < u * Real.exp (-ℓ) := by positivity
    have heq : (fun _ : ℝ => (0 : ℂ)) =ᶠ[nhds s] chirp u ℓ τ := by
      filter_upwards [gt_mem_nhds (lt_of_le_of_lt hs hpos)] with x hx
      by_contra hne
      exact absurd (chirp_ne_zero hu hℓ (Ne.symm hne)).1 (not_lt.mpr hx.le)
    exact continuousAt_const.congr heq

lemma logMass_chirp_le {u ℓ : ℝ} (τ : ℝ) (hu : 0 < u) (hℓ : 0 < ℓ) :
    Exc.logMass (chirp u ℓ τ) ≤ 2 * ℓ := by
  set a := u * Real.exp (-ℓ) with ha_def
  set b := u * Real.exp ℓ with hb_def
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  have hab : a ≤ b := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hu.le
  have hint : IntegrableOn (fun y : ℝ => y⁻¹) (Ioc a b) :=
    ((continuousOn_inv₀.mono fun x (hx : x ∈ Icc a b) => (ha.trans_le hx.1).ne').integrableOn_Icc).mono_set
      Ioc_subset_Icc_self
  have hle : ∀ y ∈ Ioi (0 : ℝ),
      ‖chirp u ℓ τ y‖ ^ 2 / y ≤ (Ioc a b).indicator (fun y : ℝ => y⁻¹) y := by
    intro y hy
    have hy0 : (0 : ℝ) < y := hy
    by_cases h0 : chirp u ℓ τ y = 0
    · rw [h0, norm_zero, zero_pow two_ne_zero, zero_div]
      exact Set.indicator_nonneg (fun x (hx : x ∈ Ioc a b) => inv_nonneg.mpr (ha.trans hx.1).le) y
    · obtain ⟨h1, h2⟩ := chirp_ne_zero hu hℓ h0
      rw [Set.indicator_of_mem (show y ∈ Ioc a b from ⟨h1, h2.le⟩), div_eq_mul_inv]
      have hn : ‖chirp u ℓ τ y‖ ^ 2 ≤ 1 := by
        have := norm_chirp_le_one u ℓ τ y; have := norm_nonneg (chirp u ℓ τ y); nlinarith
      have := inv_pos.mpr hy0
      nlinarith
  unfold Exc.logMass
  calc ∫ y in Ioi (0 : ℝ), ‖chirp u ℓ τ y‖ ^ 2 / y
      ≤ ∫ y in Ioi (0 : ℝ), (Ioc a b).indicator (fun y : ℝ => y⁻¹) y := by
        refine integral_mono_of_nonneg ?_
          ((hint.integrable_indicator measurableSet_Ioc).integrableOn) ?_
        · exact (ae_restrict_iff' measurableSet_Ioi).mpr
            (Filter.Eventually.of_forall fun y hy => div_nonneg (sq_nonneg _) (le_of_lt hy))
        · exact (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall hle)
    _ = ∫ y in Ioc a b, y⁻¹ := by
        rw [setIntegral_indicator measurableSet_Ioc,
          Set.inter_eq_right.mpr (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi ha.le))]
    _ = Real.log (b / a) := by
        rw [← intervalIntegral.integral_of_le hab, integral_inv_of_pos ha hb]
    _ = 2 * ℓ := by
        rw [ha_def, hb_def, mul_div_mul_left _ _ hu.ne', ← Real.exp_sub, Real.log_exp]; ring

lemma clean_norm_S_le (c : ℕ) [NeZero c] (a b : ZMod c) : ‖S c a b‖ ≤ c := by
  unfold S
  refine (norm_sum_le _ _).trans ?_
  calc ∑ x : (ZMod c)ˣ, ‖(ZMod.stdAddChar (a * (x : ZMod c) + b * (↑x⁻¹ : ZMod c)) : ℂ)‖
      = ∑ x : (ZMod c)ˣ, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [ZMod.stdAddChar_apply, Circle.norm_coe]
    _ = Fintype.card (ZMod c)ˣ := by simp
    _ ≤ c := by
        rw [ZMod.card_units_eq_totient]
        exact_mod_cast Nat.totient_le c

lemma clean_norm_klS_le (m n : ℤ) (c : ℕ) : ‖klS m n c‖ ≤ c := by
  unfold klS
  split_ifs with h
  · simp
  · exact @clean_norm_S_le c ⟨h⟩ _ _

lemma card_le_of_maassIdx {P : ℝ} {I : Finset ℤ} (hP : 0 < P) (hI : MaassIdx P I) :
    (I.card : ℝ) ≤ 4 * P + 1 := by
  set K := ⌊2 * P⌋₊ with hK
  have hsub : I ⊆ Finset.Icc (-(K : ℤ)) K := by
    intro n hn
    have h1 : n.natAbs ≤ K := Nat.le_floor (hI n hn).2
    rw [Finset.mem_Icc]; omega
  have hc := Finset.card_le_card hsub
  rw [Int.card_Icc] at hc
  have hK2 : (K : ℝ) ≤ 2 * P := Nat.floor_le (by positivity)
  have h2 : I.card ≤ 2 * K + 1 := by omega
  have h3 : (I.card : ℝ) ≤ 2 * K + 1 := by exact_mod_cast h2
  linarith

lemma offdiag_le {M : ℕ} {P l ε B : ℝ} {I : Finset ℤ} (a : ℤ → ℂ) (g : ℝ → ℂ) (hM : 0 < M)
    (hP : 0 < P) (hl : 1 / 2000 ≤ l) (hI : MaassIdx P I) (hsign : ∀ n ∈ I, ((n.sign : ℤ) : ℝ) = ε)
    (hgeo : ∀ x : ℝ, 0 < x → x ≤ 2 * P / M → ‖Exc.geoProfile g g ε ε x‖ ≤ B) (hB : 0 ≤ B) :
    ∑ m ∈ I, ∑ n ∈ I, ‖a m‖ * ‖a n‖ *
        ∑ i ∈ Finset.range ⌊2 * P / l⌋₊, (if M ∣ i + 1 then
          ‖klS n m (i + 1)‖ / ((i + 1 : ℕ) : ℝ) *
            ‖Exc.geoProfile g g (n.sign : ℝ) (m.sign : ℝ)
              (Real.sqrt ((n.natAbs : ℝ) * m.natAbs) / ((i + 1 : ℕ) : ℝ))‖ else 0) ≤
      16000 * (P + 1) ^ 2 * B * l2 I a := by
  have hl0 : 0 < l := by linarith
  have hinner : ∀ m ∈ I, ∀ n ∈ I, ∑ i ∈ Finset.range ⌊2 * P / l⌋₊, (if M ∣ i + 1 then
          ‖klS n m (i + 1)‖ / ((i + 1 : ℕ) : ℝ) *
            ‖Exc.geoProfile g g (n.sign : ℝ) (m.sign : ℝ)
              (Real.sqrt ((n.natAbs : ℝ) * m.natAbs) / ((i + 1 : ℕ) : ℝ))‖ else 0) ≤
        4000 * (P + 1) * B := by
    intro m hm n hn
    have hterm : ∀ i ∈ Finset.range ⌊2 * P / l⌋₊, (if M ∣ i + 1 then
          ‖klS n m (i + 1)‖ / ((i + 1 : ℕ) : ℝ) *
            ‖Exc.geoProfile g g (n.sign : ℝ) (m.sign : ℝ)
              (Real.sqrt ((n.natAbs : ℝ) * m.natAbs) / ((i + 1 : ℕ) : ℝ))‖ else 0) ≤ B := by
      intro i _
      split_ifs with hdiv
      · have hc : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) := by positivity
        have hk : ‖klS n m (i + 1)‖ / ((i + 1 : ℕ) : ℝ) ≤ 1 := by
          rw [div_le_one hc]; exact clean_norm_klS_le n m (i + 1)
        have hMi : (M : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.le_of_dvd (Nat.succ_pos i) hdiv
        have hn0 : (0 : ℝ) < n.natAbs := by exact_mod_cast Int.natAbs_pos.mpr (hI n hn).1
        have hm0 : (0 : ℝ) < m.natAbs := by exact_mod_cast Int.natAbs_pos.mpr (hI m hm).1
        have hsq : Real.sqrt ((n.natAbs : ℝ) * m.natAbs) ≤ 2 * P := by
          calc Real.sqrt ((n.natAbs : ℝ) * m.natAbs) ≤ Real.sqrt ((2 * P) * (2 * P)) :=
                Real.sqrt_le_sqrt (mul_le_mul (hI n hn).2 (hI m hm).2 hm0.le (by linarith))
            _ = 2 * P := Real.sqrt_mul_self (by linarith)
        have hx0 : 0 < Real.sqrt ((n.natAbs : ℝ) * m.natAbs) / ((i + 1 : ℕ) : ℝ) :=
          div_pos (Real.sqrt_pos.mpr (mul_pos hn0 hm0)) hc
        have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
        have hx1 : Real.sqrt ((n.natAbs : ℝ) * m.natAbs) / ((i + 1 : ℕ) : ℝ) ≤ 2 * P / M :=
          calc Real.sqrt ((n.natAbs : ℝ) * m.natAbs) / ((i + 1 : ℕ) : ℝ)
              ≤ 2 * P / ((i + 1 : ℕ) : ℝ) := div_le_div_of_nonneg_right hsq hc.le
            _ ≤ 2 * P / M := div_le_div_of_nonneg_left (by linarith) hMpos hMi
        rw [hsign n hn, hsign m hm]
        calc _ ≤ 1 * B := mul_le_mul hk (hgeo _ hx0 hx1) (norm_nonneg _) zero_le_one
          _ = B := one_mul B
      · exact hB
    calc _ ≤ ∑ i ∈ Finset.range ⌊2 * P / l⌋₊, B := Finset.sum_le_sum hterm
      _ = (⌊2 * P / l⌋₊ : ℝ) * B := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (4000 * (P + 1)) * B := by
          apply mul_le_mul_of_nonneg_right _ hB
          refine (Nat.floor_le (by positivity)).trans ?_
          rw [div_le_iff₀ hl0]
          nlinarith [mul_le_mul_of_nonneg_left hl (by linarith : (0 : ℝ) ≤ 4000 * (P + 1))]
  have hcard := card_le_of_maassIdx hP hI
  have hY0 : 0 ≤ 4000 * (P + 1) * B := by positivity
  have hl2 := l2_nonneg I a
  calc _ ≤ ∑ m ∈ I, ∑ n ∈ I, ‖a m‖ * ‖a n‖ * (4000 * (P + 1) * B) := by
        apply Finset.sum_le_sum; intro m hm; apply Finset.sum_le_sum; intro n hn
        exact mul_le_mul_of_nonneg_left (hinner m hm n hn) (by positivity)
    _ = (∑ n ∈ I, ‖a n‖) ^ 2 * (4000 * (P + 1) * B) := by
        rw [sq, Finset.sum_mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.sum_mul]
    _ ≤ ((I.card : ℝ) * l2 I a) * (4000 * (P + 1) * B) := by
        apply mul_le_mul_of_nonneg_right _ hY0
        unfold l2; exact sq_sum_le_card_mul_sum_sq
    _ ≤ (4 * (P + 1) * l2 I a) * (4000 * (P + 1) * B) := by
        apply mul_le_mul_of_nonneg_right _ hY0
        apply mul_le_mul_of_nonneg_right _ hl2
        linarith
    _ = 16000 * (P + 1) ^ 2 * B * l2 I a := by ring

lemma setIntegral_telescope (μ : Measure ℝ) [IsFiniteMeasure μ] (b : ℕ → ℝ) (hb : Monotone b)
    (N : ℕ) :
    ∫ r in Ioc (b 0) (b N), sechW r ∂μ =
      ∑ i ∈ Finset.range N, ∫ r in Ioc (b i) (b (i + 1)), sechW r ∂μ := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ← ih,
      ← Set.Ioc_union_Ioc_eq_Ioc (hb (Nat.zero_le N)) (hb (Nat.le_succ N)),
      setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (integrable_sechW μ).integrableOn (integrable_sechW μ).integrableOn]

lemma signSplit_le (Mo : SpecModel) (hS : MaassSignSplit Mo) (M : ℕ) (I : Finset ℤ) (a : ℤ → ℂ)
    (U : ℝ) (s : Set ℝ) :
    ∫ r in s, sechW r ∂(Mo.μ M I a U) ≤
      2 * ∫ r in s, sechW r ∂(Mo.μ M (I.filter (fun n => 0 < n)) a U) +
        2 * ∫ r in s, sechW r ∂(Mo.μ M (I.filter (fun n => n < 0)) a U) := by
  have := Mo.finite M (I.filter (fun n => 0 < n)) a U
  have := Mo.finite M (I.filter (fun n => n < 0)) a U
  have h1 := Measure.restrict_mono (subset_refl s) (hS M I a U)
  rw [Measure.restrict_add, Measure.restrict_smul, Measure.restrict_smul] at h1
  have hi1 : Integrable sechW
      ((2 : ENNReal) • (Mo.μ M (I.filter (fun n => 0 < n)) a U).restrict s) :=
    ((integrable_sechW _).integrableOn).smul_measure (by norm_num)
  have hi2 : Integrable sechW
      ((2 : ENNReal) • (Mo.μ M (I.filter (fun n => n < 0)) a U).restrict s) :=
    ((integrable_sechW _).integrableOn).smul_measure (by norm_num)
  calc ∫ r in s, sechW r ∂(Mo.μ M I a U)
      ≤ ∫ r, sechW r ∂((2 : ENNReal) • (Mo.μ M (I.filter (fun n => 0 < n)) a U).restrict s +
          (2 : ENNReal) • (Mo.μ M (I.filter (fun n => n < 0)) a U).restrict s) :=
        integral_mono_measure h1 (ae_of_all _ sechW_nonneg) (hi1.add_measure hi2)
    _ = _ := by
        rw [integral_add_measure hi1 hi2, integral_smul_measure, integral_smul_measure]
        simp

lemma sechW_le_of_lower {c τ ℓ r X : ℝ} (hc : 0 < c) (hτ : 0 < τ) (hℓ : 0 < ℓ)
    (h : c * ℓ ^ 2 / τ ≤ Real.cosh (Real.pi * tpar r) * X) : sechW r ≤ τ / (c * ℓ ^ 2) * X := by
  unfold sechW
  have hcosh := Real.cosh_pos (Real.pi * tpar r)
  rw [div_le_iff₀ hcosh]
  calc (1 : ℝ) = τ / (c * ℓ ^ 2) * (c * ℓ ^ 2 / τ) := by field_simp
    _ ≤ τ / (c * ℓ ^ 2) * (Real.cosh (Real.pi * tpar r) * X) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = τ / (c * ℓ ^ 2) * X * Real.cosh (Real.pi * tpar r) := by ring

lemma window_bound (Mo : SpecModel) (hB : MaassProbeBessel Mo) {M : ℕ} {P U ε ℓ τ lo hi Kc B : ℝ}
    {I : Finset ℤ} {a : ℤ → ℂ} (hM : 0 < M) (hP : 0 < P) (hI : MaassIdx P I)
    (hsign : ∀ n ∈ I, ((n.sign : ℤ) : ℝ) = ε) (hℓ : 0 < ℓ) (hℓ4 : ℓ ≤ 1 / 4) (hlo : 1 / 4 ≤ lo)
    (hK : 0 ≤ Kc) (hlow : ∀ r ∈ Ioc lo hi, sechW r ≤ Kc * ‖probeProf (chirp u₀ ℓ τ) r‖ ^ 2)
    (hgeo : ∀ x : ℝ, 0 < x → x ≤ 2 * P / M →
      ‖Exc.geoProfile (chirp u₀ ℓ τ) (chirp u₀ ℓ τ) ε ε x‖ ≤ B)
    (hB0 : 0 ≤ B) (hoff : 16000 * (P + 1) ^ 2 * B ≤ ℓ) :
    ∫ r in Ioc lo hi, sechW r ∂(Mo.μ M I a U) ≤ Kc * (3 * ℓ * l2 I a) := by
  have := Mo.finite M I a U
  have hu : (0 : ℝ) < u₀ := by unfold u₀; norm_num
  have hl : 0 < u₀ * Real.exp (-ℓ) := by positivity
  have hl2000 : 1 / 2000 ≤ u₀ * Real.exp (-ℓ) := by
    have h1 := Real.add_one_le_exp (-ℓ)
    unfold u₀; nlinarith
  obtain ⟨hint, hbes⟩ := hB M P (u₀ * Real.exp (-ℓ)) U I a (chirp u₀ ℓ τ) (Ioc lo hi) hM hP hl hI
    (continuous_chirp τ hu hℓ) (fun s hs => chirp_supp hu hℓ hℓ4 hs) measurableSet_Ioc
    (fun r hr => (show 1 / 4 ≤ r from hlo.trans hr.1.le))
  have hoffle := offdiag_le a (chirp u₀ ℓ τ) hM hP hl2000 hI hsign hgeo hB0
  have hlm := logMass_chirp_le τ hu hℓ
  have hl2 := l2_nonneg I a
  calc ∫ r in Ioc lo hi, sechW r ∂(Mo.μ M I a U)
      ≤ ∫ r in Ioc lo hi, Kc * ‖probeProf (chirp u₀ ℓ τ) r‖ ^ 2 ∂(Mo.μ M I a U) :=
        setIntegral_mono_on (integrable_sechW _).integrableOn (Integrable.const_mul hint Kc)
          measurableSet_Ioc hlow
    _ = Kc * ∫ r in Ioc lo hi, ‖probeProf (chirp u₀ ℓ τ) r‖ ^ 2 ∂(Mo.μ M I a U) :=
        integral_const_mul _ _
    _ ≤ Kc * (3 * ℓ * l2 I a) := by
        apply mul_le_mul_of_nonneg_left _ hK
        refine hbes.trans ?_
        have e1 : Exc.logMass (chirp u₀ ℓ τ) * l2 I a ≤ 2 * ℓ * l2 I a :=
          mul_le_mul_of_nonneg_right hlm hl2
        have e2 : 16000 * (P + 1) ^ 2 * B * l2 I a ≤ ℓ * l2 I a :=
          mul_le_mul_of_nonneg_right hoff hl2
        linarith

lemma tpar_mem_of_Ioc {p q r : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hr : r ∈ Ioc (1 / 4 + p ^ 2) (1 / 4 + q ^ 2)) : p < tpar r ∧ tpar r ≤ q := by
  unfold tpar
  constructor
  · rw [Real.lt_sqrt hp]; linarith [hr.1]
  · calc Real.sqrt (r - 1 / 4) ≤ Real.sqrt (q ^ 2) := Real.sqrt_le_sqrt (by linarith [hr.2])
      _ = q := Real.sqrt_sq hq

lemma clean_x_bound {M : ℕ} {P T L x : ℝ} (hM : 0 < M) (hT0 : 0 < T) (hL4 : 4 ≤ L)
    (hclean : 8 * Real.pi * P ≤ M * (T ^ 2 / L ^ 2)) (hx : x ≤ 2 * P / M) :
    16 * Real.pi * (L / T) * x ≤ T := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hL0 : 0 < L := by linarith
  have hxM : x * M ≤ 2 * P := by rwa [le_div_iff₀ hMpos] at hx
  have hcl : 8 * Real.pi * P * L ^ 2 ≤ M * T ^ 2 := by
    rw [mul_div_assoc', le_div_iff₀ (by positivity)] at hclean; linarith
  have h1 : 16 * Real.pi * L * x * (M * L) ≤ 4 * (M * T ^ 2) := by
    have := mul_le_mul_of_nonneg_left hxM (by positivity : (0 : ℝ) ≤ 16 * Real.pi * L ^ 2)
    nlinarith
  have h2 : 16 * Real.pi * L * x ≤ T ^ 2 := by
    have h3 : 16 * Real.pi * L * x * (M * L) ≤ T ^ 2 * (M * L) := by
      nlinarith [mul_le_mul_of_nonneg_right hL4 (by positivity : (0 : ℝ) ≤ M * T ^ 2)]
    exact le_of_mul_le_mul_right h3 (by positivity)
  calc 16 * Real.pi * (L / T) * x = 16 * Real.pi * L * x / T := by ring
    _ ≤ T ^ 2 / T := div_le_div_of_nonneg_right h2 hT0.le
    _ = T := by field_simp

lemma off_arith {P T L y CA : ℝ} {A : ℕ} (hT0 : 0 < T) (hL0 : 0 < L) (hy : L ≤ y)
    (hLC : 16000 * CA ≤ L) (hCA : 0 < CA) (hPT : (P + 1) ^ 2 * T ≤ L ^ A) :
    16000 * (P + 1) ^ 2 * (CA * y⁻¹ ^ A) ≤ L / T := by
  have hLA : 0 < L ^ A := by positivity
  have hinv : y⁻¹ ^ A ≤ L⁻¹ ^ A :=
    pow_le_pow_left₀ (inv_nonneg.mpr (hL0.le.trans hy)) (inv_anti₀ hL0 hy) A
  have hq : (P + 1) ^ 2 * L⁻¹ ^ A ≤ 1 / T := by
    rw [inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ hLA hT0, one_mul]; exact hPT
  have hq0 : 0 ≤ (P + 1) ^ 2 * L⁻¹ ^ A := mul_nonneg (sq_nonneg _) (pow_nonneg (inv_nonneg.mpr hL0.le) A)
  calc 16000 * (P + 1) ^ 2 * (CA * y⁻¹ ^ A)
      ≤ 16000 * (P + 1) ^ 2 * (CA * L⁻¹ ^ A) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv hCA.le) (by positivity)
    _ = (16000 * CA) * ((P + 1) ^ 2 * L⁻¹ ^ A) := by ring
    _ ≤ L * ((P + 1) ^ 2 * L⁻¹ ^ A) := mul_le_mul_of_nonneg_right hLC hq0
    _ ≤ L * (1 / T) := mul_le_mul_of_nonneg_left hq hL0.le
    _ = L / T := by ring

lemma window_low {c₀ τ₀ T L : ℝ} {i : ℕ} (hc₀ : 0 < c₀)
    (hlowP : ∀ (τ ℓ r : ℝ), τ₀ ≤ τ → 0 < ℓ → ℓ ≤ 1 / 4 →
      4 ≤ τ * ℓ → 1 / 4 ≤ r → |tpar r - τ| ≤ 1 / (2 * ℓ) →
      c₀ * ℓ ^ 2 / τ ≤ Real.cosh (Real.pi * tpar r) * ‖probeProf (chirp u₀ ℓ τ) r‖ ^ 2)
    (hT0 : 0 < T) (hL1 : 4 ≤ L) (hτ₀ : τ₀ ≤ T) (hℓ4 : L / T ≤ 1 / 4) (r : ℝ)
    (hr : r ∈ Ioc (1 / 4 + (T + (i : ℝ) * (T / L)) ^ 2)
      (1 / 4 + (T + ((i + 1 : ℕ) : ℝ) * (T / L)) ^ 2)) :
    sechW r ≤ (T + ((i : ℝ) + 1 / 2) * (T / L)) / (c₀ * (L / T) ^ 2) *
      ‖probeProf (chirp u₀ (L / T) (T + ((i : ℝ) + 1 / 2) * (T / L))) r‖ ^ 2 := by
  have hL0 : 0 < L := by linarith
  have hw0 : 0 < T / L := div_pos hT0 hL0
  have hℓ0 : 0 < L / T := div_pos hL0 hT0
  have hi0 : 0 ≤ T + (i : ℝ) * (T / L) := by positivity
  have hi1 : 0 ≤ T + ((i + 1 : ℕ) : ℝ) * (T / L) := by positivity
  obtain ⟨ht1, ht2⟩ := tpar_mem_of_Ioc hi0 hi1 hr
  have e2 : T + ((i + 1 : ℕ) : ℝ) * (T / L) = T + (i : ℝ) * (T / L) + T / L := by push_cast; ring
  have e3 : T + ((i : ℝ) + 1 / 2) * (T / L) = T + (i : ℝ) * (T / L) + T / L / 2 := by ring
  have h2l : 1 / (2 * (L / T)) = T / L / 2 := by field_simp
  have habs : |tpar r - (T + ((i : ℝ) + 1 / 2) * (T / L))| ≤ 1 / (2 * (L / T)) := by
    rw [h2l, abs_le, e3]
    constructor <;> linarith
  have hτT : T ≤ T + ((i : ℝ) + 1 / 2) * (T / L) := by
    have : 0 ≤ ((i : ℝ) + 1 / 2) * (T / L) := by positivity
    linarith
  have hτℓ : 4 ≤ (T + ((i : ℝ) + 1 / 2) * (T / L)) * (L / T) := by
    calc (4 : ℝ) ≤ L := hL1
      _ = T * (L / T) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hτT hℓ0.le
  have hr1 : 1 / 4 ≤ r := le_trans (le_add_of_nonneg_right (sq_nonneg _)) hr.1.le
  exact sechW_le_of_lower hc₀ (by linarith) hℓ0
    (hlowP _ (L / T) r (hτ₀.trans hτT) hℓ0 hℓ4 hτℓ hr1 habs)

lemma window_i (Mo : SpecModel) (hB : MaassProbeBessel Mo) {c₀ τ₀ CA : ℝ} {A : ℕ} (hc₀ : 0 < c₀)
    (hlowP : ∀ (τ ℓ r : ℝ), τ₀ ≤ τ → 0 < ℓ → ℓ ≤ 1 / 4 →
      4 ≤ τ * ℓ → 1 / 4 ≤ r → |tpar r - τ| ≤ 1 / (2 * ℓ) →
      c₀ * ℓ ^ 2 / τ ≤ Real.cosh (Real.pi * tpar r) * ‖probeProf (chirp u₀ ℓ τ) r‖ ^ 2)
    (hgeoP : ∀ (τ ℓ x α : ℝ), 1 ≤ τ → 0 < ℓ → ℓ ≤ 1 / 4 →
      (α = 1 ∨ α = -1) → 0 < x → 16 * Real.pi * ℓ * x ≤ τ →
      ‖Exc.geoProfile (chirp u₀ ℓ τ) (chirp u₀ ℓ τ) α α x‖ ≤ CA * (τ * ℓ)⁻¹ ^ A)
    (hCA : 0 < CA) {M : ℕ} {P T U L ε : ℝ} {I : Finset ℤ} {a : ℤ → ℂ} (hM : 0 < M) (hP : 0 < P)
    (hT1 : 1 ≤ T) (hTτ : τ₀ ≤ T) (hL4 : 4 ≤ L) (hLC : 16000 * CA ≤ L) (hℓ4 : L / T ≤ 1 / 4)
    (hPT : (P + 1) ^ 2 * T ≤ L ^ A) (hclean : 8 * Real.pi * P ≤ M * (T ^ 2 / L ^ 2))
    (hI : MaassIdx P I) (hε : ε = 1 ∨ ε = -1) (hsign : ∀ n ∈ I, ((n.sign : ℤ) : ℝ) = ε)
    (i : ℕ) (hi : (i : ℝ) < L) :
    ∫ r in Ioc (1 / 4 + (T + (i : ℝ) * (T / L)) ^ 2) (1 / 4 + (T + ((i + 1 : ℕ) : ℝ) * (T / L)) ^ 2),
      sechW r ∂(Mo.μ M I a U) ≤ 9 * T ^ 2 / (c₀ * L) * l2 I a := by
  have hT0 : 0 < T := by linarith
  have hL0 : 0 < L := by linarith
  have hl2 := l2_nonneg I a
  have hℓ0 : 0 < L / T := div_pos hL0 hT0
  have hw0 : 0 < T / L := div_pos hT0 hL0
  have hwL : 2 * L * (T / L) = 2 * T := by field_simp
  have hτT : T ≤ T + ((i : ℝ) + 1 / 2) * (T / L) := by
    have : 0 ≤ ((i : ℝ) + 1 / 2) * (T / L) := by positivity
    linarith
  have hτ3 : T + ((i : ℝ) + 1 / 2) * (T / L) ≤ 3 * T := by
    have := mul_le_mul_of_nonneg_right (show (i : ℝ) + 1 / 2 ≤ 2 * L by linarith) hw0.le
    linarith
  have hτℓ : L ≤ (T + ((i : ℝ) + 1 / 2) * (T / L)) * (L / T) := by
    calc L = T * (L / T) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hτT hℓ0.le
  have hτ1 : 1 ≤ T + ((i : ℝ) + 1 / 2) * (T / L) := le_trans hT1 hτT
  have hτ0 : 0 < T + ((i : ℝ) + 1 / 2) * (T / L) := by linarith
  have hB0 : 0 ≤ CA * ((T + ((i : ℝ) + 1 / 2) * (T / L)) * (L / T))⁻¹ ^ A := by positivity
  have hstep := window_bound Mo hB (Kc := (T + ((i : ℝ) + 1 / 2) * (T / L)) / (c₀ * (L / T) ^ 2))
    (τ := T + ((i : ℝ) + 1 / 2) * (T / L)) (a := a) (U := U)
    hM hP hI hsign hℓ0 hℓ4 (le_add_of_nonneg_right (sq_nonneg _)) (by positivity)
    (fun r hr => window_low hc₀ hlowP hT0 (by linarith) hTτ hℓ4 r hr)
    (fun x hx0 hx => hgeoP _ (L / T) x ε hτ1 hℓ0 hℓ4 hε hx0
      ((clean_x_bound hM hT0 hL4 hclean hx).trans hτT)) hB0
    (off_arith hT0 hL0 hτℓ hLC hCA hPT)
  refine hstep.trans ?_
  have e : (T + ((i : ℝ) + 1 / 2) * (T / L)) / (c₀ * (L / T) ^ 2) * (3 * (L / T) * l2 I a) =
      3 * (T + ((i : ℝ) + 1 / 2) * (T / L)) * T / (c₀ * L) * l2 I a := by
    field_simp
  rw [e]
  apply mul_le_mul_of_nonneg_right _ hl2
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith

lemma oneSign_core (Mo : SpecModel) (hB : MaassProbeBessel Mo) {c₀ τ₀ CA : ℝ} {A : ℕ} (hc₀ : 0 < c₀)
    (hlowP : ∀ (τ ℓ r : ℝ), τ₀ ≤ τ → 0 < ℓ → ℓ ≤ 1 / 4 →
      4 ≤ τ * ℓ → 1 / 4 ≤ r → |tpar r - τ| ≤ 1 / (2 * ℓ) →
      c₀ * ℓ ^ 2 / τ ≤ Real.cosh (Real.pi * tpar r) * ‖probeProf (chirp u₀ ℓ τ) r‖ ^ 2)
    (hgeoP : ∀ (τ ℓ x α : ℝ), 1 ≤ τ → 0 < ℓ → ℓ ≤ 1 / 4 →
      (α = 1 ∨ α = -1) → 0 < x → 16 * Real.pi * ℓ * x ≤ τ →
      ‖Exc.geoProfile (chirp u₀ ℓ τ) (chirp u₀ ℓ τ) α α x‖ ≤ CA * (τ * ℓ)⁻¹ ^ A)
    (hCA : 0 < CA) {M : ℕ} {P T U L ε : ℝ} {I : Finset ℤ} {a : ℤ → ℂ} (hM : 0 < M) (hP : 0 < P)
    (hT1 : 1 ≤ T) (hTτ : τ₀ ≤ T) (hL4 : 4 ≤ L) (hLC : 16000 * CA ≤ L) (hLT : L ^ 2 ≤ T)
    (hPT : (P + 1) ^ 2 * T ≤ L ^ A) (hclean : 8 * Real.pi * P ≤ M * (T ^ 2 / L ^ 2))
    (hI : MaassIdx P I) (hε : ε = 1 ∨ ε = -1) (hsign : ∀ n ∈ I, ((n.sign : ℤ) : ℝ) = ε) :
    ∫ r in Ioc (1 / 4 + T ^ 2) (1 / 4 + (2 * T) ^ 2), sechW r ∂(Mo.μ M I a U) ≤
      18 / c₀ * T ^ 2 * l2 I a := by
  have := Mo.finite M I a U
  have hT0 : 0 < T := by linarith
  have hL0 : 0 < L := by linarith
  have hl2 := l2_nonneg I a
  have hℓ4 : L / T ≤ 1 / 4 := by
    rw [div_le_iff₀ hT0]
    nlinarith
  have hw0 : 0 < T / L := div_pos hT0 hL0
  have hNL : L ≤ (⌈L⌉₊ : ℝ) := Nat.le_ceil L
  have hNL' : (⌈L⌉₊ : ℝ) < L + 1 := Nat.ceil_lt_add_one hL0.le
  have hbmono : Monotone (fun i : ℕ => 1 / 4 + (T + (i : ℝ) * (T / L)) ^ 2) := by
    intro i j hij
    have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
    have h1 : 0 ≤ T + (i : ℝ) * (T / L) := by positivity
    have h2 : T + (i : ℝ) * (T / L) ≤ T + (j : ℝ) * (T / L) := by
      have := mul_le_mul_of_nonneg_right hij' hw0.le
      linarith
    show 1 / 4 + (T + (i : ℝ) * (T / L)) ^ 2 ≤ 1 / 4 + (T + (j : ℝ) * (T / L)) ^ 2
    have := pow_le_pow_left₀ h1 h2 2
    linarith
  have hcover : ∫ r in Ioc (1 / 4 + T ^ 2) (1 / 4 + (2 * T) ^ 2), sechW r ∂(Mo.μ M I a U) ≤
      ∫ r in Ioc (1 / 4 + (T + ((0 : ℕ) : ℝ) * (T / L)) ^ 2)
        (1 / 4 + (T + ((⌈L⌉₊ : ℕ) : ℝ) * (T / L)) ^ 2), sechW r ∂(Mo.μ M I a U) := by
    apply setIntegral_mono_set (integrable_sechW _).integrableOn
      (ae_of_all _ fun r => sechW_nonneg r)
    apply Filter.Eventually.of_forall
    intro r hr
    refine Ioc_subset_Ioc ?_ ?_ hr
    · simp
    · have h1 : T ≤ (⌈L⌉₊ : ℝ) * (T / L) := by
        calc T = L * (T / L) := by field_simp
          _ ≤ (⌈L⌉₊ : ℝ) * (T / L) := mul_le_mul_of_nonneg_right hNL hw0.le
      have h2 : 2 * T ≤ T + (⌈L⌉₊ : ℝ) * (T / L) := by linarith
      have := pow_le_pow_left₀ (by linarith) h2 2
      linarith
  rw [setIntegral_telescope _ (fun i : ℕ => 1 / 4 + (T + (i : ℝ) * (T / L)) ^ 2) hbmono ⌈L⌉₊]
    at hcover
  have hwin : ∀ i ∈ Finset.range ⌈L⌉₊,
      ∫ r in Ioc (1 / 4 + (T + (i : ℝ) * (T / L)) ^ 2)
        (1 / 4 + (T + ((i + 1 : ℕ) : ℝ) * (T / L)) ^ 2), sechW r ∂(Mo.μ M I a U) ≤
        9 * T ^ 2 / (c₀ * L) * l2 I a := by
    intro i hi
    have hiN : (i : ℝ) + 1 ≤ ⌈L⌉₊ := by exact_mod_cast Finset.mem_range.mp hi
    exact window_i Mo hB hc₀ hlowP hgeoP hCA hM hP hT1 hTτ hL4 hLC hℓ4 hPT hclean hI hε hsign i
      (by linarith)
  calc ∫ r in Ioc (1 / 4 + T ^ 2) (1 / 4 + (2 * T) ^ 2), sechW r ∂(Mo.μ M I a U)
      ≤ ∑ i ∈ Finset.range ⌈L⌉₊, ∫ r in Ioc (1 / 4 + (T + (i : ℝ) * (T / L)) ^ 2)
          (1 / 4 + (T + ((i + 1 : ℕ) : ℝ) * (T / L)) ^ 2), sechW r ∂(Mo.μ M I a U) := hcover
    _ ≤ ∑ i ∈ Finset.range ⌈L⌉₊, 9 * T ^ 2 / (c₀ * L) * l2 I a := Finset.sum_le_sum hwin
    _ = (⌈L⌉₊ : ℝ) * (9 * T ^ 2 / (c₀ * L) * l2 I a) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (2 * L) * (9 * T ^ 2 / (c₀ * L) * l2 I a) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 18 / c₀ * T ^ 2 * l2 I a := by field_simp; ring

lemma oneSign_delta (Mo : SpecModel) (hB : MaassProbeBessel Mo) (δ : ℝ) (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) :
    ∃ C T₀ : ℝ, 0 < C ∧ ∀ (M : ℕ) (P T U ε : ℝ) (I : Finset ℤ) (a : ℤ → ℂ),
      0 < M → 0 < P → T₀ ≤ T → (P + 1) ^ δ ≤ T → 8 * Real.pi * P ≤ M * T ^ (2 - δ) →
      MaassIdx P I → (ε = 1 ∨ ε = -1) → (∀ n ∈ I, ((n.sign : ℤ) : ℝ) = ε) →
      ∫ r in Ioc (1 / 4 + T ^ 2) (1 / 4 + (2 * T) ^ 2), sechW r ∂(Mo.μ M I a U) ≤
        C * T ^ 2 * l2 I a := by
  obtain ⟨c₀, τ₀, hc₀, _, hlow⟩ := chirpProf_lower
  obtain ⟨CA, hCA, hgeo⟩ := chirpGeo_small (⌈2 / δ⌉₊ * ⌈2 / δ⌉₊ + ⌈2 / δ⌉₊)
  set k := ⌈2 / δ⌉₊ with hk
  set X := max 4 (16000 * CA) with hX
  refine ⟨18 / c₀, max (max τ₀ 1) (X ^ (2 / δ)), by positivity, ?_⟩
  intro M P T U ε I a hM hP hT hPT hcl hI hε hsign
  have hT1 : 1 ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  have hTτ : τ₀ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
  have hTX : X ^ (2 / δ) ≤ T := le_trans (le_max_right _ _) hT
  have hT0 : 0 < T := by linarith
  have hX0 : 0 ≤ X := le_trans (by norm_num) (le_max_left _ _)
  have hLX : X ≤ T ^ (δ / 2) := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hX0 _) hTX (by linarith : (0 : ℝ) ≤ δ / 2)
    rwa [← Real.rpow_mul hX0, show 2 / δ * (δ / 2) = 1 by field_simp, Real.rpow_one] at h
  have hL4 : 4 ≤ T ^ (δ / 2) := le_trans (le_max_left _ _) hLX
  have hLC : 16000 * CA ≤ T ^ (δ / 2) := le_trans (le_max_right _ _) hLX
  have hLsq : (T ^ (δ / 2)) ^ 2 = T ^ δ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT0.le]; norm_num
  have hLT : (T ^ (δ / 2)) ^ 2 ≤ T := by
    rw [hLsq]
    calc T ^ δ ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1 hδ1
      _ = T := Real.rpow_one T
  have hclean : 8 * Real.pi * P ≤ M * (T ^ 2 / (T ^ (δ / 2)) ^ 2) := by
    rwa [hLsq, ← Real.rpow_natCast T 2, ← Real.rpow_sub hT0, Nat.cast_ofNat]
  have hδk : 2 ≤ δ * k := by
    have h := Nat.le_ceil (2 / δ)
    rw [← hk, div_le_iff₀ hδ0] at h
    linarith
  have hTLk : T ≤ (T ^ (δ / 2)) ^ k := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT0.le]
    calc T = T ^ (1 : ℝ) := (Real.rpow_one T).symm
      _ ≤ T ^ (δ / 2 * k) := Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
  have hP1 : 1 ≤ P + 1 := by linarith
  have hPk : (P + 1) ^ 2 ≤ T ^ k := by
    calc (P + 1) ^ 2 = (P + 1) ^ (2 : ℝ) := by rw [Real.rpow_two]
      _ ≤ (P + 1) ^ (δ * k) := Real.rpow_le_rpow_of_exponent_le hP1 hδk
      _ = ((P + 1) ^ δ) ^ k := by rw [Real.rpow_mul (by linarith), Real.rpow_natCast]
      _ ≤ T ^ k := pow_le_pow_left₀ (Real.rpow_nonneg (by linarith) _) hPT k
  have hPT' : (P + 1) ^ 2 * T ≤ (T ^ (δ / 2)) ^ (k * k + k) := by
    rw [pow_add, pow_mul]
    have h1 : T ^ k ≤ ((T ^ (δ / 2)) ^ k) ^ k := pow_le_pow_left₀ hT0.le hTLk k
    exact mul_le_mul (hPk.trans h1) hTLk hT0.le (by positivity)
  exact oneSign_core Mo hB hc₀ hlow hgeo hCA hM hP hT1 hTτ hL4 hLC hLT hPT' hclean hI hε hsign

theorem maassClean_of_parts (Mo : SpecModel) (hS : MaassSignSplit Mo) (hB : MaassProbeBessel Mo) :
    MaassClean Mo := by
  intro δ hδ
  have hδ'0 : 0 < min δ 1 := lt_min hδ one_pos
  obtain ⟨C, T₀, hC, hmain⟩ := oneSign_delta Mo hB (min δ 1) hδ'0 (min_le_right _ _)
  refine ⟨4 * C, max T₀ 1, by positivity, ?_⟩
  intro M P T U I a hM hP hT hPT hcl hI
  have hT1 : 1 ≤ T := le_trans (le_max_right _ _) hT
  have hTT₀ : T₀ ≤ T := le_trans (le_max_left _ _) hT
  have hP1 : 1 ≤ P + 1 := by linarith
  have hPT' : (P + 1) ^ (min δ 1) ≤ T :=
    le_trans (Real.rpow_le_rpow_of_exponent_le hP1 (min_le_left _ _)) hPT
  have hcl' : 8 * Real.pi * P ≤ M * T ^ (2 - min δ 1) :=
    le_trans hcl (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hT1 (by linarith [min_le_left δ 1])) (Nat.cast_nonneg M))
  have hpos := hmain M P T U 1 (I.filter (fun n => 0 < n)) a hM hP hTT₀ hPT' hcl'
    (fun n hn => hI n (Finset.mem_filter.mp hn).1) (Or.inl rfl)
    (fun n hn => by rw [Int.sign_eq_one_of_pos (Finset.mem_filter.mp hn).2]; norm_num)
  have hneg := hmain M P T U (-1) (I.filter (fun n => n < 0)) a hM hP hTT₀ hPT' hcl'
    (fun n hn => hI n (Finset.mem_filter.mp hn).1) (Or.inr rfl)
    (fun n hn => by rw [Int.sign_eq_neg_one_of_neg (Finset.mem_filter.mp hn).2]; norm_num)
  have hsplit := signSplit_le Mo hS M I a U (Ioc (1 / 4 + T ^ 2) (1 / 4 + (2 * T) ^ 2))
  have hl2p : l2 (I.filter (fun n => 0 < n)) a ≤ l2 I a := by
    unfold l2
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun n _ _ => sq_nonneg _)
  have hl2n : l2 (I.filter (fun n => n < 0)) a ≤ l2 I a := by
    unfold l2
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun n _ _ => sq_nonneg _)
  have hl2 := l2_nonneg I a
  have hone : 1 ≤ ((P + 1) * T) ^ δ := Real.one_le_rpow (by nlinarith) hδ.le
  have hCT : 0 ≤ C * T ^ 2 := by positivity
  have h4 : 0 ≤ 4 * C * T ^ 2 * l2 I a := by positivity
  calc ∫ r in Ioc (1 / 4 + T ^ 2) (1 / 4 + (2 * T) ^ 2), sechW r ∂(Mo.μ M I a U)
      ≤ 4 * C * T ^ 2 * l2 I a := by
        nlinarith [mul_le_mul_of_nonneg_left hl2p hCT, mul_le_mul_of_nonneg_left hl2n hCT]
    _ ≤ 4 * C * T ^ 2 * ((P + 1) * T) ^ δ * l2 I a := by
        nlinarith [mul_le_mul_of_nonneg_left hone h4]

end BlueMod.FI.Sieve
end

