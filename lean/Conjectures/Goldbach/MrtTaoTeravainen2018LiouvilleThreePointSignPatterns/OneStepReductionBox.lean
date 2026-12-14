import Mathlib
import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.OneStepReductionDiff4

/-!
# Progression and Hyperbola-Box Converters for W-Tricked Sums
-/

namespace MrtTt2018

open scoped BigOperators
open Finset Real

noncomputable section

def F_ap (W b H P : ℕ) (ψ : ZMod P → ℂ) (φ : ZMod P → ℝ) (t : ZMod P) (n : ℕ) : ℂ :=
  if n % W = b ∧ 1 ≤ n / W ∧ n / W ≤ H then
    ψ ((n / W : ℕ) : ZMod P) * eR (φ (((n / W : ℕ) : ZMod P) - t))
  else 0

lemma ap_F_sum_eq_shifted_prog {W H b P : ℕ} [NeZero P] (hW : 1 ≤ W) (hb : b < W)
    (hbcop : Nat.Coprime b W) (ψ : ZMod P → ℂ) (φ : ZMod P → ℝ) (t : ZMod P)
    {r a K' : ℕ} (hr : 1 ≤ r) :
    ∃ (c₀ : ZMod P) (L_ap : ℕ), L_ap ≤ H / r + 1 ∧
      ∑ k ∈ Icc a K', F_ap W b H P ψ φ t (r * k) =
        ∑ m ∈ Icc 1 L_ap, ψ (c₀ + ((r * m : ℕ) : ZMod P)) *
          eR (φ (c₀ + ((r * m : ℕ) : ZMod P) - t)) := by
  by_cases hcop : Nat.Coprime r W
  · have : NeZero W := ⟨by omega⟩
    let u := ZMod.unitOfCoprime r hcop
    let k₀ : ℕ := ((u⁻¹ : (ZMod W)ˣ) * (b : ZMod W)).val
    have hk₀_lt : k₀ < W := ZMod.val_lt _
    have hrk₀_mod : (r * k₀) % W = b := by
      have hz : ((r * k₀ : ℕ) : ZMod W) = (b : ZMod W) := by
        rw [Nat.cast_mul, show (r : ZMod W) = (u : ZMod W) from (ZMod.coe_unitOfCoprime r hcop).symm,
          show (k₀ : ZMod W) = (u⁻¹ : (ZMod W)ˣ) * (b : ZMod W) from ZMod.natCast_zmod_val _,
          ← mul_assoc, Units.mul_inv, one_mul]
      have hmod := (ZMod.natCast_eq_natCast_iff' (r * k₀) b W).mp hz
      rwa [Nat.mod_eq_of_lt hb] at hmod
    have hmod_iff : ∀ k : ℕ, (r * k) % W = b ↔ k % W = k₀ := fun k => by
      constructor
      · intro h
        have hz : (u : ZMod W) * (k : ZMod W) = (b : ZMod W) := by
          rw [ZMod.coe_unitOfCoprime, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff', h, Nat.mod_eq_of_lt hb]
        have hk : (k : ZMod W) = (k₀ : ZMod W) := by
          calc (k : ZMod W) = ((u⁻¹ : (ZMod W)ˣ) : ZMod W) * ((u : ZMod W) * (k : ZMod W)) := by
                rw [← mul_assoc, Units.inv_mul, one_mul]
            _ = (u⁻¹ : (ZMod W)ˣ) * (b : ZMod W) := by rw [hz]
            _ = (k₀ : ZMod W) := (ZMod.natCast_zmod_val _).symm
        have h2 := (ZMod.natCast_eq_natCast_iff' k k₀ W).mp hk
        rwa [Nat.mod_eq_of_lt hk₀_lt] at h2
      · intro h
        have hdm := Nat.div_add_mod k W; rw [h] at hdm
        rw [← hdm, mul_add, ← mul_assoc, mul_comm r W, mul_assoc, Nat.mul_add_mod, hrk₀_mod]
    let q₀ : ℕ := (r * k₀) / W
    have hrk₀_eq : r * k₀ = W * q₀ + b := by
      have := Nat.div_add_mod (r * k₀) W; rw [hrk₀_mod] at this; exact this.symm
    by_cases hvalid : k₀ ≤ K' ∧ q₀ ≤ H
    · let m₁ : ℕ := max (if a ≤ k₀ then 0 else (a - k₀ + W - 1) / W) (if 1 ≤ q₀ then 0 else 1)
      let m₂ : ℕ := min ((K' - k₀) / W) ((H - q₀) / r)
      have hm_iff : ∀ m : ℕ, (a ≤ W * m + k₀ ∧ W * m + k₀ ≤ K' ∧ 1 ≤ r * m + q₀ ∧ r * m + q₀ ≤ H) ↔
          m₁ ≤ m ∧ m ≤ m₂ := fun m => by
        have ha_iff : a ≤ W * m + k₀ ↔ (if a ≤ k₀ then 0 else (a - k₀ + W - 1) / W) ≤ m := by
          split_ifs with hak
          · exact ⟨fun _ => Nat.zero_le _, fun _ => by omega⟩
          · constructor
            · intro h
              refine (Nat.div_le_iff_le_mul_add_pred (by omega : 0 < W)).mpr ?_
              have hmW : m * W = W * m := mul_comm m W
              omega
            · intro h
              have hle := (Nat.div_le_iff_le_mul_add_pred (by omega : 0 < W)).mp h
              have hmW : m * W = W * m := mul_comm m W
              omega
        have hK_iff : W * m + k₀ ≤ K' ↔ m ≤ (K' - k₀) / W := by
          rw [Nat.le_div_iff_mul_le (by omega), mul_comm]; omega
        have h1_iff : 1 ≤ r * m + q₀ ↔ (if 1 ≤ q₀ then 0 else 1) ≤ m := by
          split_ifs with hq
          · exact ⟨fun _ => Nat.zero_le _, fun _ => by omega⟩
          · constructor
            · intro h; by_contra h0; have hm0 : m = 0 := by omega
              rw [hm0, mul_zero, zero_add] at h; omega
            · intro h; nlinarith
        have hH_iff : r * m + q₀ ≤ H ↔ m ≤ (H - q₀) / r := by
          rw [Nat.le_div_iff_mul_le (by omega), mul_comm]; omega
        dsimp only [m₁, m₂]; rw [max_le_iff, le_min_iff, ha_iff, hK_iff, h1_iff, hH_iff]; tauto
      let L_ap : ℕ := if m₁ ≤ m₂ then m₂ + 1 - m₁ else 0
      let c₀ : ZMod P := (q₀ : ZMod P) + (r : ZMod P) * ((m₁ : ZMod P) - 1)
      refine ⟨c₀, L_ap, ?_, ?_⟩
      · dsimp only [L_ap]; split_ifs
        · have hm2 : m₂ ≤ H / r := (min_le_right _ _).trans (Nat.div_le_div_right (Nat.sub_le H q₀))
          exact le_trans (Nat.sub_le _ _) (Nat.add_le_add_right hm2 1)
        · exact Nat.zero_le _
      · rw [show ∑ k ∈ Icc a K', F_ap W b H P ψ φ t (r * k) =
            ∑ k ∈ (Icc a K').filter (fun k => (r * k) % W = b ∧ 1 ≤ (r * k) / W ∧ (r * k) / W ≤ H),
              ψ (((r * k) / W : ℕ) : ZMod P) * eR (φ ((((r * k) / W : ℕ) : ZMod P) - t)) by
          rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun _ _ => rfl]
        have hdiv_eq : ∀ m : ℕ, (r * (W * m + k₀)) / W = r * m + q₀ := fun m => by
          rw [show r * (W * m + k₀) = W * (r * m + q₀) + b by rw [mul_add, hrk₀_eq]; ring,
            Nat.mul_add_div (by omega), Nat.div_eq_of_lt hb, add_zero]
        refine Finset.sum_nbij (fun k => k / W + 1 - m₁) ?_ ?_ ?_ ?_
        · intro k hk
          rcases mem_filter.mp hk with ⟨hkI, hmod, h1, hH'⟩
          have hkW := (hmod_iff k).mp hmod
          have hdm := Nat.div_add_mod k W; rw [hkW] at hdm
          rw [← hdm, hdiv_eq] at h1 hH'
          have hm := (hm_iff (k / W)).mp ⟨by rw [hdm]; exact (mem_Icc.mp hkI).1, by rw [hdm]; exact (mem_Icc.mp hkI).2, h1, hH'⟩
          exact mem_Icc.mpr ⟨by omega, by dsimp [L_ap]; rw [ite_eq_left (hm.1.trans hm.2)]; omega⟩
        · intro k₁ hk₁ k₂ hk₂ hEq
          rcases mem_filter.mp hk₁ with ⟨hk₁I, hm₁, h1₁, hH₁⟩
          rcases mem_filter.mp hk₂ with ⟨hk₂I, hm₂, h1₂, hH₂⟩
          have hW1 := (hmod_iff k₁).mp hm₁; have hW2 := (hmod_iff k₂).mp hm₂
          have hd1 := Nat.div_add_mod k₁ W; rw [hW1] at hd1
          have hd2 := Nat.div_add_mod k₂ W; rw [hW2] at hd2
          rw [← hd1, hdiv_eq] at h1₁ hH₁; rw [← hd2, hdiv_eq] at h1₂ hH₂
          have h1' := (hm_iff (k₁ / W)).mp ⟨by rw [hd1]; exact (mem_Icc.mp hk₁I).1, by rw [hd1]; exact (mem_Icc.mp hk₁I).2, h1₁, hH₁⟩
          have h2' := (hm_iff (k₂ / W)).mp ⟨by rw [hd2]; exact (mem_Icc.mp hk₂I).1, by rw [hd2]; exact (mem_Icc.mp hk₂I).2, h1₂, hH₂⟩
          dsimp only at hEq; have : k₁ / W = k₂ / W := by omega
          rw [← hd1, ← hd2, this]
        · intro m hm
          have hmI := mem_Icc.mp hm
          have hm12 : m₁ ≤ m₂ := by
            by_contra hlt; dsimp [L_ap] at hmI; rw [ite_eq_right hlt] at hmI; omega
          have hm_le : m₁ + m - 1 ≤ m₂ := by dsimp [L_ap] at hmI; rw [ite_eq_left hm12] at hmI; omega
          have hcond := (hm_iff (m₁ + m - 1)).mpr ⟨by omega, hm_le⟩
          refine ⟨W * (m₁ + m - 1) + k₀, mem_filter.mpr ⟨mem_Icc.mpr ⟨hcond.1, hcond.2.1⟩,
            (hmod_iff _).mpr (by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hk₀_lt]),
            by rw [hdiv_eq]; exact hcond.2.2.1, by rw [hdiv_eq]; exact hcond.2.2.2⟩, ?_⟩
          dsimp only; rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hk₀_lt, add_zero]; omega
        · intro k hk
          rcases mem_filter.mp hk with ⟨hkI, hmod, h1, hH'⟩
          have hkW := (hmod_iff k).mp hmod
          have hdm := Nat.div_add_mod k W; rw [hkW] at hdm
          have hdiv : (r * k) / W = r * (k / W) + q₀ := by
            conv_lhs => rw [← hdm]
            exact hdiv_eq (k / W)
          rw [hdiv] at h1 hH' ⊢
          have hm := (hm_iff (k / W)).mp ⟨by rw [hdm]; exact (mem_Icc.mp hkI).1, by rw [hdm]; exact (mem_Icc.mp hkI).2, h1, hH'⟩
          have hcast : ((r * (k / W) + q₀ : ℕ) : ZMod P) = c₀ + ((r * (k / W + 1 - m₁) : ℕ) : ZMod P) := by
            have hsub : ((k / W + 1 - m₁ : ℕ) : ZMod P) = ((k / W : ℕ) : ZMod P) + 1 - (m₁ : ZMod P) := by
              have : m₁ ≤ k / W + 1 := by omega
              rw [Nat.cast_sub this, Nat.cast_add, Nat.cast_one]
            dsimp [c₀]; rw [Nat.cast_mul, hsub]; push_cast; ring
          rw [hcast]
    · refine ⟨0, 0, Nat.zero_le _, ?_⟩
      rw [show Icc 1 0 = ∅ from Finset.Icc_eq_empty (by norm_num), Finset.sum_empty]
      refine Finset.sum_eq_zero fun k hk => ?_
      unfold F_ap; split_ifs with hc
      · exfalso
        have hkW := (hmod_iff k).mp hc.1
        have hdm := Nat.div_add_mod k W; rw [hkW] at hdm
        have hdiv : (r * k) / W = r * (k / W) + q₀ := by
          conv_lhs => rw [← hdm]
          rw [show r * (W * (k / W) + k₀) = W * (r * (k / W) + q₀) + b by rw [mul_add, hrk₀_eq]; ring,
            Nat.mul_add_div (by omega), Nat.div_eq_of_lt hb, add_zero]
        have hkK' := (mem_Icc.mp hk).2
        rw [hdiv] at hc
        exact hvalid ⟨by omega, by omega⟩
      · rfl
  · refine ⟨0, 0, Nat.zero_le _, ?_⟩
    rw [show Icc 1 0 = ∅ from Finset.Icc_eq_empty (by norm_num), Finset.sum_empty]
    refine Finset.sum_eq_zero fun k _ => ?_
    unfold F_ap; split_ifs with hc
    · exfalso
      have hd_dvd : Nat.gcd r W ∣ b := by
        have h1 : Nat.gcd r W ∣ r * k := dvd_mul_of_dvd_left (Nat.gcd_dvd_left r W) k
        have h2 : Nat.gcd r W ∣ W := Nat.gcd_dvd_right r W
        have hdm := Nat.div_add_mod (r * k) W; rw [hc.1] at hdm
        exact (Nat.dvd_add_right (dvd_mul_of_dvd_left h2 _)).mp (hdm ▸ h1)
      have hd1 : Nat.gcd r W ∣ Nat.gcd b W := Nat.dvd_gcd hd_dvd (Nat.gcd_dvd_right r W)
      rw [hbcop.gcd_eq_one, Nat.dvd_one] at hd1; exact hcop hd1
    · rfl

set_option maxHeartbeats 600000 in
lemma hyperbola_box_to_bilMap {W H b N P M_j K_ℓ : ℕ} [NeZero P]
    (hW : 1 ≤ W) (hH : 4 ≤ H) (hb1 : 1 ≤ b) (hb : b < W) (hN : N = W * H + b)
    (h5HP : 5 * H < P) (hMj : 4 * W ≤ M_j) (hKℓ : 4 * W ≤ K_ℓ) (hMK_N : M_j * K_ℓ ≤ N)
    (ψ : ZMod P → ℂ) (φ : ZMod P → ℝ) (t : ZMod P) (hψ_b : ∀ z, ‖ψ z‖ ≤ 1)
    (α β : ℕ → ℂ) (hα : ∀ u ∈ Icc M_j (2 * M_j), ‖α u‖ ≤ 1) (hβ : ∀ v ∈ Icc K_ℓ (2 * K_ℓ), ‖β v‖ ≤ 1)
    {η_box : ℝ} (hη : 0 < η_box)
    (hbd_err : 4 * (W : ℝ) * ((M_j : ℝ) + (K_ℓ : ℝ)) ≤ (η_box / 2) * (H : ℝ))
    (hsum : η_box * (H : ℝ) ≤
      ‖∑ u ∈ Icc M_j (2 * M_j), ∑ v ∈ (Icc K_ℓ (2 * K_ℓ)).filter (fun v => u * v ≤ N),
        α u * β v * F_ap W b H P ψ φ t (u * v)‖) :
    let ψ₁ : ZMod P → ℂ := ψ * intervalInd P 1 H
    ∃ (M_b K_b : ℕ) (c_u c_v c_0 : ZMod P) (α' β' : ℕ → ℂ),
      min (M_j / W) (K_ℓ / W) ≤ M_b ∧ M_b ≤ K_b ∧ M_b ≤ P ∧ K_b ≤ P ∧
      (M_b : ℝ) * (K_b : ℝ) ≤ 2 * (H : ℝ) / (W : ℝ) ∧
      (η_box / (8 * (W : ℝ))) * (H : ℝ) ≤ (W : ℝ) * (M_b : ℝ) * (K_b : ℝ) ∧
      (∀ ℓ ∈ Icc M_b (2 * M_b), ‖α' ℓ‖ ≤ 1) ∧
      (∀ m ∈ Icc K_b (2 * K_b), ‖β' m‖ ≤ 1) ∧
      min 1 (η_box / (4 * (W : ℝ))) * (M_b : ℝ) * (K_b : ℝ) ≤
        ‖∑ ℓ ∈ Icc M_b (2 * M_b), ∑ m ∈ Icc K_b (2 * K_b),
          α' ℓ * β' m * ψ₁ (bilMap W c_u c_v c_0 ℓ m) * eR (φ (bilMap W c_u c_v c_0 ℓ m - t))‖ := by
  classical
  intro ψ₁
  set M₁ := M_j / W; set K₁ := K_ℓ / W
  have hM₁_pos : 4 ≤ M₁ := Nat.le_div_iff_mul_le (by omega) |>.mpr hMj
  have hK₁_pos : 4 ≤ K₁ := Nat.le_div_iff_mul_le (by omega) |>.mpr hKℓ
  have hWposR : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr hW
  have hHposR : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (by omega)
  let pairSet := (Finset.range W ×ˢ Finset.range W).filter (fun p => (p.1 * p.2) % W = b)
  let α_res : ℕ → ℕ → ℂ := fun u₀ ℓ => if W * ℓ + u₀ ∈ Icc M_j (2 * M_j) then α (W * ℓ + u₀) else 0
  let β_res : ℕ → ℕ → ℂ := fun v₀ m => if W * m + v₀ ∈ Icc K_ℓ (2 * K_ℓ) then β (W * m + v₀) else 0
  let boxTerm : ℕ × ℕ → ℕ → ℕ → ℂ := fun p ℓ m =>
    α_res p.1 ℓ * β_res p.2 m *
      ψ₁ (bilMap W (p.2 : ZMod P) (p.1 : ZMod P) (((p.1 * p.2) / W : ℕ) : ZMod P) ℓ m) *
      eR (φ (bilMap W (p.2 : ZMod P) (p.1 : ZMod P) (((p.1 * p.2) / W : ℕ) : ZMod P) ℓ m - t))
  have hterm_le1 : ∀ p ℓ m, ‖boxTerm p ℓ m‖ ≤ 1 := fun p ℓ m => by
    dsimp only [boxTerm, α_res, β_res, ψ₁, Pi.mul_apply, intervalInd]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_eR, mul_one]
    have h1 : ‖if W * ℓ + p.1 ∈ Icc M_j (2 * M_j) then α (W * ℓ + p.1) else 0‖ ≤ 1 := by
      split_ifs with h; exact hα _ h; simp
    have h2 : ‖if W * m + p.2 ∈ Icc K_ℓ (2 * K_ℓ) then β (W * m + p.2) else 0‖ ≤ 1 := by
      split_ifs with h; exact hβ _ h; simp
    have h3 : ‖if 1 ≤ (bilMap W (p.2 : ZMod P) (p.1 : ZMod P) (((p.1 * p.2) / W : ℕ) : ZMod P) ℓ m).val ∧
        (bilMap W (p.2 : ZMod P) (p.1 : ZMod P) (((p.1 * p.2) / W : ℕ) : ZMod P) ℓ m).val ≤ H then (1 : ℂ) else 0‖ ≤ 1 := by
      split_ifs <;> simp
    have h12 : ‖if W * ℓ + p.1 ∈ Icc M_j (2 * M_j) then α (W * ℓ + p.1) else 0‖ *
        ‖if W * m + p.2 ∈ Icc K_ℓ (2 * K_ℓ) then β (W * m + p.2) else 0‖ ≤ (1 : ℝ) :=
      (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have h34 : ‖ψ (bilMap W (p.2 : ZMod P) (p.1 : ZMod P) (((p.1 * p.2) / W : ℕ) : ZMod P) ℓ m)‖ *
        ‖if 1 ≤ (bilMap W (p.2 : ZMod P) (p.1 : ZMod P) (((p.1 * p.2) / W : ℕ) : ZMod P) ℓ m).val ∧
          (bilMap W (p.2 : ZMod P) (p.1 : ZMod P) (((p.1 * p.2) / W : ℕ) : ZMod P) ℓ m).val ≤ H then (1 : ℂ) else 0‖ ≤ (1 : ℝ) :=
      (mul_le_mul (hψ_b _) h3 (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    exact (mul_le_mul h12 h34 (by positivity) zero_le_one).trans_eq (one_mul 1)
  have hfull_eq :
      ∑ u ∈ Icc M_j (2 * M_j), ∑ v ∈ (Icc K_ℓ (2 * K_ℓ)).filter (fun v => u * v ≤ N),
        α u * β v * F_ap W b H P ψ φ t (u * v) =
      ∑ p ∈ pairSet, ∑ ℓ ∈ Icc M₁ (2 * M₁ + 1), ∑ m ∈ Icc K₁ (2 * K₁ + 1), boxTerm p ℓ m := by
    have hlhs :
        ∑ u ∈ Icc M_j (2 * M_j), ∑ v ∈ (Icc K_ℓ (2 * K_ℓ)).filter (fun v => u * v ≤ N),
          α u * β v * F_ap W b H P ψ φ t (u * v) =
        ∑ q ∈ (Icc M_j (2 * M_j) ×ˢ Icc K_ℓ (2 * K_ℓ)).filter (fun q => (q.1 * q.2) % W = b),
          α q.1 * β q.2 * ψ₁ (((q.1 * q.2) / W : ℕ) : ZMod P) * eR (φ ((((q.1 * q.2) / W : ℕ) : ZMod P) - t)) := by
      rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun v hv => ?_
      have huI := mem_Icc.mp hu; have hvI := mem_Icc.mp hv
      have huv_gtW : W < u * v := by nlinarith
      have huv_lt5 : u * v < 5 * W * H := by
        have h1 : u * v ≤ 4 * (M_j * K_ℓ) := by nlinarith
        have h2 : 4 * N < 5 * W * H := by rw [hN]; nlinarith
        omega
      have hdiv_pos : 1 ≤ (u * v) / W := Nat.div_pos huv_gtW.le (by omega)
      have hdiv_ltP : (u * v) / W < P := by
        have hlt5H : (u * v) / W < 5 * H := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by linarith)
        omega
      have hval : (((u * v) / W : ℕ) : ZMod P).val = (u * v) / W := ZMod.val_natCast_of_lt hdiv_ltP
      by_cases hmod : (u * v) % W = b
      · have hle_iff : u * v ≤ N ↔ (u * v) / W ≤ H := by
          have hdm := Nat.div_add_mod (u * v) W; rw [hmod] at hdm; rw [hN]
          constructor
          · intro h; exact Nat.le_of_mul_le_mul_left (by omega : W * ((u * v) / W) ≤ W * H) (by omega)
          · intro h; nlinarith
        rw [ite_eq_left hmod]; unfold F_ap
        by_cases hle : u * v ≤ N
        · rw [ite_eq_left hle, ite_eq_left ⟨hmod, hdiv_pos, hle_iff.mp hle⟩]
          dsimp [ψ₁, Pi.mul_apply, intervalInd]; rw [hval, ite_eq_left ⟨hdiv_pos, hle_iff.mp hle⟩]; ring
        · rw [ite_eq_right hle]
          have hnot : ¬ (1 ≤ (u * v) / W ∧ (u * v) / W ≤ H) := fun h => hle (hle_iff.mpr h.2)
          dsimp [ψ₁, Pi.mul_apply, intervalInd]; rw [hval, ite_eq_right hnot]; simp
      · rw [ite_eq_right hmod]; unfold F_ap
        split_ifs with hle hc
        · exact absurd hc.1 hmod
        · simp
        · rfl
    rw [hlhs]
    have hrhs :
        ∑ p ∈ pairSet, ∑ ℓ ∈ Icc M₁ (2 * M₁ + 1), ∑ m ∈ Icc K₁ (2 * K₁ + 1), boxTerm p ℓ m =
        ∑ x ∈ (pairSet ×ˢ (Icc M₁ (2 * M₁ + 1) ×ˢ Icc K₁ (2 * K₁ + 1))).filter
            (fun x => W * x.2.1 + x.1.1 ∈ Icc M_j (2 * M_j) ∧ W * x.2.2 + x.1.2 ∈ Icc K_ℓ (2 * K_ℓ)),
          boxTerm x.1 x.2.1 x.2.2 := by
      symm
      rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun ℓ _ => Finset.sum_congr rfl fun m _ => ?_
      by_cases hc : W * ℓ + p.1 ∈ Icc M_j (2 * M_j) ∧ W * m + p.2 ∈ Icc K_ℓ (2 * K_ℓ)
      · rw [ite_eq_left hc]
      · rw [ite_eq_right hc]; symm; dsimp [boxTerm, α_res, β_res]
        by_cases h1 : W * ℓ + p.1 ∈ Icc M_j (2 * M_j)
        · have h2 : W * m + p.2 ∉ Icc K_ℓ (2 * K_ℓ) := fun h => hc ⟨h1, h⟩
          rw [ite_eq_right h2]; simp
        · rw [ite_eq_right h1]; simp
    rw [hrhs]
    refine Finset.sum_nbij (fun q => ((q.1 % W, q.2 % W), (q.1 / W, q.2 / W))) ?_ ?_ ?_ ?_
    · intro q hq
      rcases mem_filter.mp hq with ⟨hqP, hmod⟩
      rcases mem_product.mp hqP with ⟨hu, hv⟩
      have huI := mem_Icc.mp hu; have hvI := mem_Icc.mp hv
      have h1_lt : q.1 % W < W := Nat.mod_lt _ (by omega)
      have h2_lt : q.2 % W < W := Nat.mod_lt _ (by omega)
      have hmod' : (q.1 % W * (q.2 % W)) % W = b := by rw [← Nat.mul_mod, hmod]
      have hM1_le : M₁ ≤ q.1 / W := Nat.div_le_div_right huI.1
      have hM1_hi : q.1 / W ≤ 2 * M₁ + 1 := by
        have hdm := Nat.div_add_mod M_j W; have hlt : M_j % W < W := Nat.mod_lt M_j (by omega)
        have : W * (q.1 / W) ≤ 2 * M_j := (Nat.mul_div_le q.1 W).trans huI.2
        have : W * (q.1 / W) < W * (2 * M₁ + 2) := by dsimp [M₁]; nlinarith
        have : q.1 / W < 2 * M₁ + 2 := Nat.lt_of_mul_lt_mul_left this; omega
      have hK1_le : K₁ ≤ q.2 / W := Nat.div_le_div_right hvI.1
      have hK1_hi : q.2 / W ≤ 2 * K₁ + 1 := by
        have hdm := Nat.div_add_mod K_ℓ W; have hlt : K_ℓ % W < W := Nat.mod_lt K_ℓ (by omega)
        have : W * (q.2 / W) ≤ 2 * K_ℓ := (Nat.mul_div_le q.2 W).trans hvI.2
        have : W * (q.2 / W) < W * (2 * K₁ + 2) := by dsimp [K₁]; nlinarith
        have : q.2 / W < 2 * K₁ + 2 := Nat.lt_of_mul_lt_mul_left this; omega
      refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr h1_lt, mem_range.mpr h2_lt⟩, hmod'⟩,
        mem_product.mpr ⟨mem_Icc.mpr ⟨hM1_le, hM1_hi⟩, mem_Icc.mpr ⟨hK1_le, hK1_hi⟩⟩⟩,
        by dsimp only; rw [Nat.div_add_mod, Nat.div_add_mod]; exact ⟨hu, hv⟩⟩
    · intro q₁ _ q₂ _ hEq
      simp only [Prod.mk.injEq] at hEq
      have e1 := Nat.div_add_mod q₁.1 W; have e2 := Nat.div_add_mod q₂.1 W
      have f1 := Nat.div_add_mod q₁.2 W; have f2 := Nat.div_add_mod q₂.2 W
      rw [hEq.2.1, hEq.1.1] at e1; rw [hEq.2.2, hEq.1.2] at f1
      exact Prod.ext (e1.symm.trans e2) (f1.symm.trans f2)
    · intro x hx
      rcases mem_filter.mp hx with ⟨hxP, hu, hv⟩
      rcases mem_product.mp hxP with ⟨hp, _⟩
      rcases mem_filter.mp hp with ⟨hpR, hmod⟩
      rcases mem_product.mp hpR with ⟨h1, h2⟩
      have h1' := mem_range.mp h1; have h2' := mem_range.mp h2
      refine ⟨(W * x.2.1 + x.1.1, W * x.2.2 + x.1.2), mem_filter.mpr ⟨mem_product.mpr ⟨hu, hv⟩, ?_⟩, ?_⟩
      · dsimp only; rw [Nat.mul_mod, Nat.mul_add_mod, Nat.mul_add_mod, ← Nat.mul_mod, hmod]
      · refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> dsimp only
        · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h1']
        · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h2']
        · rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt h1', add_zero]
        · rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt h2', add_zero]
    · intro q hq
      rcases mem_filter.mp hq with ⟨hqP, hmod⟩
      rcases mem_product.mp hqP with ⟨hu, hv⟩
      dsimp only [boxTerm, α_res, β_res]
      rw [Nat.div_add_mod, Nat.div_add_mod, ite_eq_left hu, ite_eq_left hv]
      have hdiv : ((q.1 * q.2) / W : ℕ) = W * (q.1 / W) * (q.2 / W) + (q.2 % W) * (q.1 / W) +
          (q.1 % W) * (q.2 / W) + (q.1 % W * (q.2 % W)) / W := by
        have e1 := Nat.div_add_mod q.1 W; have e2 := Nat.div_add_mod q.2 W
        have e3 := Nat.div_add_mod (q.1 % W * (q.2 % W)) W
        have hmul : q.1 * q.2 = W * (W * (q.1 / W) * (q.2 / W) + (q.2 % W) * (q.1 / W) +
            (q.1 % W) * (q.2 / W) + (q.1 % W * (q.2 % W)) / W) + (q.1 % W * (q.2 % W)) % W := by
          conv_lhs => rw [← e1, ← e2]
          linear_combination -e3
        rw [hmul, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (Nat.mod_lt _ (by omega)), add_zero]
      have hcast : (((q.1 * q.2) / W : ℕ) : ZMod P) =
          bilMap W (q.2 % W : ZMod P) (q.1 % W : ZMod P) (((q.1 % W * (q.2 % W)) / W : ℕ) : ZMod P)
            ((q.1 / W : ℕ) : ℤ) ((q.2 / W : ℕ) : ℤ) := by
        rw [hdiv]; unfold bilMap; simp only [Int.cast_natCast, Nat.cast_add, Nat.cast_mul]
      rw [hcast]
  have hsplit_p : ∀ p ∈ pairSet,
      ‖(∑ ℓ ∈ Icc M₁ (2 * M₁ + 1), ∑ m ∈ Icc K₁ (2 * K₁ + 1), boxTerm p ℓ m) -
       (∑ ℓ ∈ Icc M₁ (2 * M₁), ∑ m ∈ Icc K₁ (2 * K₁), boxTerm p ℓ m)‖ ≤
        4 * ((M₁ : ℝ) + (K₁ : ℝ)) := by
    intro p _
    have hsub1 : ∑ ℓ ∈ Icc M₁ (2 * M₁ + 1), ∑ m ∈ Icc K₁ (2 * K₁ + 1), boxTerm p ℓ m =
        (∑ ℓ ∈ Icc M₁ (2 * M₁), ∑ m ∈ Icc K₁ (2 * K₁), boxTerm p ℓ m) +
        ((∑ ℓ ∈ Icc M₁ (2 * M₁), boxTerm p ℓ (2 * K₁ + 1)) +
         ∑ m ∈ Icc K₁ (2 * K₁ + 1), boxTerm p (2 * M₁ + 1) m) := by
      have hI1 : Icc M₁ (2 * M₁ + 1) = insert (2 * M₁ + 1) (Icc M₁ (2 * M₁)) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      have hI2 : Icc K₁ (2 * K₁ + 1) = insert (2 * K₁ + 1) (Icc K₁ (2 * K₁)) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      rw [hI1, Finset.sum_insert (by simp only [mem_Icc]; omega)]
      have hinner : ∑ ℓ ∈ Icc M₁ (2 * M₁), ∑ m ∈ Icc K₁ (2 * K₁ + 1), boxTerm p ℓ m =
          (∑ ℓ ∈ Icc M₁ (2 * M₁), ∑ m ∈ Icc K₁ (2 * K₁), boxTerm p ℓ m) +
          ∑ ℓ ∈ Icc M₁ (2 * M₁), boxTerm p ℓ (2 * K₁ + 1) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun ℓ _ => by
          rw [hI2, Finset.sum_insert (by simp only [mem_Icc]; omega), add_comm]
      rw [hinner]; ring
    rw [hsub1, add_sub_cancel_left]
    have hb1' : ‖∑ ℓ ∈ Icc M₁ (2 * M₁), boxTerm p ℓ (2 * K₁ + 1)‖ ≤ 2 * (M₁ : ℝ) := by
      calc _ ≤ ∑ _ℓ ∈ Icc M₁ (2 * M₁), (1 : ℝ) := (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => hterm_le1 _ _ _)
        _ = ((Icc M₁ (2 * M₁)).card : ℝ) := by simp
        _ ≤ 2 * (M₁ : ℝ) := by rw [Nat.card_Icc]; exact_mod_cast (by omega : 2 * M₁ + 1 - M₁ ≤ 2 * M₁)
    have hb2' : ‖∑ m ∈ Icc K₁ (2 * K₁ + 1), boxTerm p (2 * M₁ + 1) m‖ ≤ 2 * (K₁ : ℝ) := by
      calc _ ≤ ∑ _m ∈ Icc K₁ (2 * K₁ + 1), (1 : ℝ) := (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => hterm_le1 _ _ _)
        _ = ((Icc K₁ (2 * K₁ + 1)).card : ℝ) := by simp
        _ ≤ 2 * (K₁ : ℝ) := by rw [Nat.card_Icc]; exact_mod_cast (by omega : 2 * K₁ + 1 + 1 - K₁ ≤ 2 * K₁)
    exact (norm_add_le _ _).trans (by linarith)
  have hpair_card : (pairSet.card : ℝ) ≤ (W : ℝ) ^ 2 := by
    have h1 : pairSet.card ≤ W * W := by
      calc pairSet.card ≤ (Finset.range W ×ˢ Finset.range W).card := Finset.card_filter_le _ _
        _ = W * W := by simp
    exact_mod_cast (by rw [sq]; exact h1)
  have hM1K1 : (M₁ : ℝ) + (K₁ : ℝ) ≤ ((M_j : ℝ) + (K_ℓ : ℝ)) / (W : ℝ) := by
    rw [le_div_iff₀ hWposR]
    have h1 : (M₁ : ℝ) * (W : ℝ) ≤ (M_j : ℝ) := by exact_mod_cast (by rw [mul_comm]; exact Nat.mul_div_le M_j W)
    have h2 : (K₁ : ℝ) * (W : ℝ) ≤ (K_ℓ : ℝ) := by exact_mod_cast (by rw [mul_comm]; exact Nat.mul_div_le K_ℓ W)
    linarith
  have hint_lb : (η_box / 2) * (H : ℝ) ≤
      ‖∑ p ∈ pairSet, ∑ ℓ ∈ Icc M₁ (2 * M₁), ∑ m ∈ Icc K₁ (2 * K₁), boxTerm p ℓ m‖ := by
    have hdiff :
        ‖(∑ p ∈ pairSet, ∑ ℓ ∈ Icc M₁ (2 * M₁ + 1), ∑ m ∈ Icc K₁ (2 * K₁ + 1), boxTerm p ℓ m) -
         (∑ p ∈ pairSet, ∑ ℓ ∈ Icc M₁ (2 * M₁), ∑ m ∈ Icc K₁ (2 * K₁), boxTerm p ℓ m)‖ ≤
          (η_box / 2) * (H : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      calc _ ≤ ∑ _p ∈ pairSet, (4 * ((M₁ : ℝ) + (K₁ : ℝ))) :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum hsplit_p)
        _ = (pairSet.card : ℝ) * (4 * ((M₁ : ℝ) + (K₁ : ℝ))) := by simp
        _ ≤ (W : ℝ) ^ 2 * (4 * (((M_j : ℝ) + (K_ℓ : ℝ)) / (W : ℝ))) :=
            mul_le_mul hpair_card (by linarith only [hM1K1]) (by positivity) (by positivity)
        _ = 4 * (W : ℝ) * ((M_j : ℝ) + (K_ℓ : ℝ)) := by field_simp [hWposR.ne']
        _ ≤ (η_box / 2) * (H : ℝ) := hbd_err
    rw [hfull_eq] at hsum
    have htri := norm_sub_norm_le
      (∑ p ∈ pairSet, ∑ ℓ ∈ Icc M₁ (2 * M₁ + 1), ∑ m ∈ Icc K₁ (2 * K₁ + 1), boxTerm p ℓ m)
      (∑ p ∈ pairSet, ∑ ℓ ∈ Icc M₁ (2 * M₁), ∑ m ∈ Icc K₁ (2 * K₁), boxTerm p ℓ m)
    linarith
  have hpair_ne : pairSet.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty, norm_zero] at hint_lb; linarith [mul_pos (half_pos hη) hHposR]
  have hex_p : ∃ p ∈ pairSet, (η_box / (2 * (W : ℝ) ^ 2)) * (H : ℝ) ≤
      ‖∑ ℓ ∈ Icc M₁ (2 * M₁), ∑ m ∈ Icc K₁ (2 * K₁), boxTerm p ℓ m‖ := by
    by_contra hno; push Not at hno
    have hlt : ‖∑ p ∈ pairSet, ∑ ℓ ∈ Icc M₁ (2 * M₁), ∑ m ∈ Icc K₁ (2 * K₁), boxTerm p ℓ m‖ < (η_box / 2) * (H : ℝ) := by
      calc _ ≤ ∑ p ∈ pairSet, ‖∑ ℓ ∈ Icc M₁ (2 * M₁), ∑ m ∈ Icc K₁ (2 * K₁), boxTerm p ℓ m‖ := norm_sum_le _ _
        _ < ∑ _p ∈ pairSet, ((η_box / (2 * (W : ℝ) ^ 2)) * (H : ℝ)) := Finset.sum_lt_sum_of_nonempty hpair_ne hno
        _ = (pairSet.card : ℝ) * ((η_box / (2 * (W : ℝ) ^ 2)) * (H : ℝ)) := by simp
        _ ≤ (W : ℝ) ^ 2 * ((η_box / (2 * (W : ℝ) ^ 2)) * (H : ℝ)) := mul_le_mul_of_nonneg_right hpair_card (by positivity)
        _ = (η_box / 2) * (H : ℝ) := by field_simp [hWposR.ne']
    linarith
  obtain ⟨p, _, hp_lb⟩ := hex_p
  have hMK_prod : (M₁ : ℝ) * (K₁ : ℝ) ≤ 2 * (H : ℝ) / (W : ℝ) := by
    have h1 : (W * M₁) * (W * K₁) ≤ N := (Nat.mul_le_mul (Nat.mul_div_le M_j W) (Nat.mul_div_le K_ℓ W)).trans hMK_N
    have h2 : (W : ℝ) ^ 2 * ((M₁ : ℝ) * (K₁ : ℝ)) ≤ 2 * (W : ℝ) * (H : ℝ) := by
      have hN2 : (N : ℝ) ≤ 2 * (W : ℝ) * (H : ℝ) := by
        rw [hN]; push_cast; have : (b : ℝ) ≤ (W : ℝ) := by exact_mod_cast hb.le
        nlinarith [show (1 : ℝ) ≤ (H : ℝ) by exact_mod_cast (by omega : 1 ≤ H)]
      have h1R : (W : ℝ) ^ 2 * ((M₁ : ℝ) * (K₁ : ℝ)) ≤ (N : ℝ) := by
        have hcast : ((W * M₁ * (W * K₁) : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast h1
        push_cast at hcast; linarith
      exact h1R.trans hN2
    rw [le_div_iff₀ hWposR]
    have := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hWposR.le)
    have hL : (W : ℝ)⁻¹ * ((W : ℝ) ^ 2 * ((M₁ : ℝ) * (K₁ : ℝ))) = (M₁ : ℝ) * (K₁ : ℝ) * (W : ℝ) := by field_simp [hWposR.ne']
    have hR : (W : ℝ)⁻¹ * (2 * (W : ℝ) * (H : ℝ)) = 2 * (H : ℝ) := by field_simp [hWposR.ne']
    linarith
  have hM₁P : M₁ ≤ P := by
    have h1 : (M₁ : ℝ) ≤ 2 * (H : ℝ) := by
      have hK1 : (1 : ℝ) ≤ (K₁ : ℝ) := by exact_mod_cast (by omega : 1 ≤ K₁)
      have hW1 : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW
      have : (M₁ : ℝ) ≤ (M₁ : ℝ) * (K₁ : ℝ) := le_mul_of_one_le_right (Nat.cast_nonneg _) hK1
      exact this.trans (hMK_prod.trans (div_le_self (by positivity) hW1))
    exact (by exact_mod_cast h1 : M₁ ≤ 2 * H).trans (by omega)
  have hK₁P : K₁ ≤ P := by
    have h1 : (K₁ : ℝ) ≤ 2 * (H : ℝ) := by
      have hM1 : (1 : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast (by omega : 1 ≤ M₁)
      have hW1 : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW
      have : (K₁ : ℝ) ≤ (M₁ : ℝ) * (K₁ : ℝ) := le_mul_of_one_le_left (Nat.cast_nonneg _) hM1
      exact this.trans (hMK_prod.trans (div_le_self (by positivity) hW1))
    exact (by exact_mod_cast h1 : K₁ ≤ 2 * H).trans (by omega)
  have hMK_lb : (η_box / (8 * (W : ℝ))) * (H : ℝ) ≤ (W : ℝ) * (M₁ : ℝ) * (K₁ : ℝ) := by
    have htriv : ‖∑ ℓ ∈ Icc M₁ (2 * M₁), ∑ m ∈ Icc K₁ (2 * K₁), boxTerm p ℓ m‖ ≤ 4 * (M₁ : ℝ) * (K₁ : ℝ) := by
      calc _ ≤ ∑ _ℓ ∈ Icc M₁ (2 * M₁), ∑ _m ∈ Icc K₁ (2 * K₁), (1 : ℝ) :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => hterm_le1 _ _ _))
        _ = ((Icc M₁ (2 * M₁)).card : ℝ) * ((Icc K₁ (2 * K₁)).card : ℝ) := by simp
        _ ≤ (2 * (M₁ : ℝ)) * (2 * (K₁ : ℝ)) := mul_le_mul
            (by rw [Nat.card_Icc]; exact_mod_cast (by omega : 2 * M₁ + 1 - M₁ ≤ 2 * M₁))
            (by rw [Nat.card_Icc]; exact_mod_cast (by omega : 2 * K₁ + 1 - K₁ ≤ 2 * K₁)) (by positivity) (by positivity)
        _ = 4 * (M₁ : ℝ) * (K₁ : ℝ) := by ring
    have h1 : (η_box / (2 * (W : ℝ) ^ 2)) * (H : ℝ) ≤ 4 * (M₁ : ℝ) * (K₁ : ℝ) := hp_lb.trans htriv
    have hm := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (W : ℝ) / 4 by positivity)
    have hL : (W : ℝ) / 4 * ((η_box / (2 * (W : ℝ) ^ 2)) * (H : ℝ)) = (η_box / (8 * (W : ℝ))) * (H : ℝ) := by
      field_simp [hWposR.ne']; ring
    linarith
  have hδ_lb : min 1 (η_box / (4 * (W : ℝ))) * (M₁ : ℝ) * (K₁ : ℝ) ≤ (η_box / (2 * (W : ℝ) ^ 2)) * (H : ℝ) := by
    calc min 1 (η_box / (4 * (W : ℝ))) * (M₁ : ℝ) * (K₁ : ℝ)
        ≤ (η_box / (4 * (W : ℝ))) * ((M₁ : ℝ) * (K₁ : ℝ)) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ ≤ (η_box / (4 * (W : ℝ))) * (2 * (H : ℝ) / (W : ℝ)) := mul_le_mul_of_nonneg_left hMK_prod (by positivity)
      _ = (η_box / (2 * (W : ℝ) ^ 2)) * (H : ℝ) := by field_simp [hWposR.ne']; ring
  by_cases hord : M₁ ≤ K₁
  · refine ⟨M₁, K₁, (p.2 : ZMod P), (p.1 : ZMod P), (((p.1 * p.2) / W : ℕ) : ZMod P), α_res p.1, β_res p.2,
      min_le_left _ _, hord, hM₁P, hK₁P, hMK_prod, hMK_lb,
      fun ℓ _ => by dsimp [α_res]; split_ifs with h; exact hα _ h; simp,
      fun m _ => by dsimp [β_res]; split_ifs with h; exact hβ _ h; simp,
      hδ_lb.trans hp_lb⟩
  · push Not at hord
    have hswap : ∑ ℓ ∈ Icc M₁ (2 * M₁), ∑ m ∈ Icc K₁ (2 * K₁), boxTerm p ℓ m =
        ∑ m ∈ Icc K₁ (2 * K₁), ∑ ℓ ∈ Icc M₁ (2 * M₁),
          β_res p.2 m * α_res p.1 ℓ *
            ψ₁ (bilMap W (p.1 : ZMod P) (p.2 : ZMod P) (((p.1 * p.2) / W : ℕ) : ZMod P) m ℓ) *
            eR (φ (bilMap W (p.1 : ZMod P) (p.2 : ZMod P) (((p.1 * p.2) / W : ℕ) : ZMod P) m ℓ - t)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun ℓ _ => ?_
      dsimp only [boxTerm]
      have hbil : bilMap W (p.2 : ZMod P) (p.1 : ZMod P) (((p.1 * p.2) / W : ℕ) : ZMod P) ℓ m =
          bilMap W (p.1 : ZMod P) (p.2 : ZMod P) (((p.1 * p.2) / W : ℕ) : ZMod P) m ℓ := by
        unfold bilMap; ring
      rw [hbil]; ring
    rw [hswap] at hp_lb
    refine ⟨K₁, M₁, (p.1 : ZMod P), (p.2 : ZMod P), (((p.1 * p.2) / W : ℕ) : ZMod P), β_res p.2, α_res p.1,
      min_le_right _ _, hord.le, hK₁P, hM₁P, by linarith only [hMK_prod], by linarith only [hMK_lb],
      fun m _ => by dsimp [β_res]; split_ifs with h; exact hβ _ h; simp,
      fun ℓ _ => by dsimp [α_res]; split_ifs with h; exact hα _ h; simp,
      (le_trans (show min 1 (η_box / (4 * (W : ℝ))) * (K₁ : ℝ) * (M₁ : ℝ) ≤
        (η_box / (2 * (W : ℝ) ^ 2)) * (H : ℝ) by linarith only [hδ_lb]) hp_lb)⟩

end

end MrtTt2018
