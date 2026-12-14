import Mathlib
import Conjectures.Goldbach.BrauerSiegel1947ImaginaryQuadraticClassNumber.LSeriesAndForms

open Filter Topology Finset

namespace BrauerSiegel1947

/-! ### Section 2B: Multiplicativity and Prime-Power Evaluation of `rho` and `sqConvRho` -/

lemma rho_one {d : ℕ} (hd4 : d % 4 = 3) : rho d 1 = 1 := by
  have hset : rootSet d 1 = {1} := by
    ext B
    simp only [rootSet, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨hB, hdvd⟩
      have : B = 0 ∨ B = 1 := by omega
      rcases this with rfl | rfl
      · omega
      · rfl
    · rintro rfl
      exact ⟨by omega, ⟨(d + 1) / 4, by omega⟩⟩
  simp [rho, hset]

lemma rho_odd_eq_zmod {d m : ℕ} [NeZero m] (hd4 : d % 4 = 3) (hm_odd : Odd m) :
    rho d m = (Finset.univ.filter (fun x : ZMod m => x ^ 2 = -((d : ℕ) : ZMod m))).card := by
  have hm_pos : 0 < m := by obtain ⟨k, rfl⟩ := hm_odd; omega
  have hodd_of_dvd : ∀ B : ℕ, (4 * (m : ℤ)) ∣ (B : ℤ) ^ 2 + (d : ℤ) → B % 2 = 1 := by
    intro B ⟨k, hk⟩
    have h4 : (4 : ℤ) ∣ (B : ℤ) ^ 2 + (d : ℤ) := ⟨(m : ℤ) * k, by linarith⟩
    rcases h4 with ⟨t, ht⟩
    have hpar : B % 2 = 0 ∨ B % 2 = 1 := by omega
    rcases hpar with h0 | h1
    · obtain ⟨u, hu⟩ := Nat.dvd_of_mod_eq_zero h0
      have hB : (B : ℤ) = 2 * (u : ℤ) := by exact_mod_cast hu
      rw [hB] at ht
      have h4d : (d : ℤ) = 4 * (t - (u : ℤ) ^ 2) := by linarith
      omega
    · exact h1
  unfold rho rootSet
  refine Finset.card_bij (fun B _ => (B : ZMod m)) ?_ ?_ ?_
  · intro B hB
    simp only [Finset.mem_filter, Finset.mem_range] at hB
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hB.2 with ⟨k, hk⟩
    have hm_dvd : (m : ℤ) ∣ (B : ℤ) ^ 2 + (d : ℤ) := ⟨4 * k, by linarith⟩
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd ((B : ℤ) ^ 2 + (d : ℤ)) m).mpr hm_dvd
    push_cast at hz
    linear_combination hz
  · intro B₁ hB₁ B₂ hB₂ heq
    simp only [Finset.mem_filter, Finset.mem_range] at hB₁ hB₂
    have hodd1 : B₁ % 2 = 1 := hodd_of_dvd B₁ hB₁.2
    have hodd2 : B₂ % 2 = 1 := hodd_of_dvd B₂ hB₂.2
    have hmod_m : B₁ % m = B₂ % m := (ZMod.natCast_eq_natCast_iff _ _ _).mp heq
    have hmod_2 : B₁ % 2 = B₂ % 2 := hodd1.trans hodd2.symm
    have hcop : Nat.Coprime 2 m := Nat.coprime_two_left.mpr hm_odd
    have hmod_2m : B₁ ≡ B₂ [MOD 2 * m] :=
      (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hmod_2, hmod_m⟩
    rw [Nat.ModEq, Nat.mod_eq_of_lt hB₁.1, Nat.mod_eq_of_lt hB₂.1] at hmod_2m
    exact hmod_2m
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    let r := x.val
    have hr_lt : r < m := ZMod.val_lt x
    let B := if r % 2 = 1 then r else r + m
    have hB_lt : B < 2 * m := by dsimp only [B]; split_ifs <;> omega
    have hB_odd : B % 2 = 1 := by
      obtain ⟨k, hk⟩ := hm_odd
      dsimp only [B]; split_ifs <;> omega
    have hB_mod4 : (4 : ℤ) ∣ (B : ℤ) ^ 2 + (d : ℤ) := by
      have hB2 : ∃ t : ℕ, B = 2 * t + 1 := ⟨B / 2, by omega⟩
      rcases hB2 with ⟨t, ht⟩
      have h1 : (B : ℤ) = 2 * (t : ℤ) + 1 := by omega
      have h2 : (B : ℤ) ^ 2 + (d : ℤ) = 4 * ((t : ℤ) ^ 2 + (t : ℤ)) + ((d : ℤ) + 1) := by
        rw [h1]; ring
      have h3 : (4 : ℤ) ∣ (d : ℤ) + 1 := by omega
      rw [h2]
      exact dvd_add ⟨(t : ℤ) ^ 2 + (t : ℤ), by ring⟩ h3
    have hB_modm : (m : ℤ) ∣ (B : ℤ) ^ 2 + (d : ℤ) := by
      have hBx : (B : ZMod m) = x := by
        dsimp only [B]
        split_ifs
        · exact ZMod.natCast_zmod_val x
        · push_cast; rw [ZMod.natCast_self, add_zero]; exact ZMod.natCast_zmod_val x
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd ((B : ℤ) ^ 2 + (d : ℤ)) m).mp (by
        push_cast; rw [hBx, hx]; ring)
    have hcop : IsCoprime (4 : ℤ) (m : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      have h4m : Nat.Coprime 4 m := by
        have h2 := Nat.coprime_two_left.mpr hm_odd
        simpa using h2.pow_left 2
      simpa [Int.gcd, Nat.Coprime] using h4m
    have h4m : (4 * (m : ℤ)) ∣ (B : ℤ) ^ 2 + (d : ℤ) := hcop.mul_dvd hB_mod4 hB_modm
    refine ⟨B, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨hB_lt, h4m⟩
    · dsimp only [B]
      split_ifs
      · exact ZMod.natCast_zmod_val x
      · push_cast; rw [ZMod.natCast_self, add_zero]; exact ZMod.natCast_zmod_val x

lemma rho_mul_of_coprime_odd {d a b : ℕ} (hd4 : d % 4 = 3) (ha : 1 ≤ a) (hb_odd : Odd b)
    (hcop : Nat.Coprime a b) : rho d (a * b) = rho d a * rho d b := by
  have hb_pos : 0 < b := by obtain ⟨k, rfl⟩ := hb_odd; omega
  have : NeZero b := ⟨by omega⟩
  rw [rho_odd_eq_zmod hd4 hb_odd]
  unfold rho rootSet
  rw [← Finset.card_product]
  refine Finset.card_bij (fun B _ => (B % (2 * a), (B : ZMod b))) ?_ ?_ ?_
  · intro B hB
    simp only [Finset.mem_filter, Finset.mem_range] at hB
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range, Finset.mem_univ, true_and]
    rcases hB.2 with ⟨k, hk⟩
    refine ⟨⟨Nat.mod_lt B (by omega), ?_⟩, ?_⟩
    · have h4a : (4 * (a : ℤ)) ∣ (B : ℤ) ^ 2 + (d : ℤ) := ⟨(b : ℤ) * k, by push_cast at hk; linarith⟩
      have hmod_eq : (B : ℤ) = (B % (2 * a) : ℕ) + (2 * (a : ℤ)) * (B / (2 * a) : ℕ) := by
        have := (Nat.div_add_mod B (2 * a)).symm
        exact_mod_cast (by linarith : B = B % (2 * a) + 2 * a * (B / (2 * a)))
      obtain ⟨t, ht⟩ := h4a
      refine ⟨t - (B % (2 * a) : ℕ) * (B / (2 * a) : ℕ) - (a : ℤ) * (B / (2 * a) : ℕ) ^ 2, ?_⟩
      rw [hmod_eq] at ht; linarith
    · have hb_dvd : (b : ℤ) ∣ (B : ℤ) ^ 2 + (d : ℤ) := ⟨4 * (a : ℤ) * k, by push_cast at hk; linarith⟩
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd ((B : ℤ) ^ 2 + (d : ℤ)) b).mpr hb_dvd
      push_cast at hz; linear_combination hz
  · intro B₁ hB₁ B₂ hB₂ heq
    simp only [Finset.mem_filter, Finset.mem_range] at hB₁ hB₂
    simp only [Prod.mk.injEq] at heq
    have hcop2ab : Nat.Coprime (2 * a) b :=
      (Nat.coprime_two_left.mpr hb_odd).mul_left hcop
    have hmod_b : B₁ % b = B₂ % b := (ZMod.natCast_eq_natCast_iff _ _ _).mp heq.2
    have hmod_all : B₁ ≡ B₂ [MOD (2 * a) * b] :=
      (Nat.modEq_and_modEq_iff_modEq_mul hcop2ab).mp ⟨heq.1, hmod_b⟩
    rw [Nat.ModEq, show (2 * a) * b = 2 * (a * b) by ring,
      Nat.mod_eq_of_lt hB₁.1, Nat.mod_eq_of_lt hB₂.1] at hmod_all
    exact hmod_all
  · rintro ⟨B₁, x⟩ hBx
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range, Finset.mem_univ, true_and] at hBx
    rcases hBx with ⟨⟨hB₁_lt, h4a_dvd⟩, hx_sq⟩
    have hcop2ab : Nat.Coprime (2 * a) b :=
      (Nat.coprime_two_left.mpr hb_odd).mul_left hcop
    let crt := Nat.chineseRemainder hcop2ab B₁ x.val
    let B := crt.val % (2 * (a * b))
    have hB_lt : B < 2 * (a * b) := Nat.mod_lt _ (by positivity)
    have hB_mod2a : B % (2 * a) = B₁ := by
      have h1 : B ≡ crt.val [MOD 2 * a] :=
        Nat.ModEq.of_mul_right b (by simpa [mul_assoc] using Nat.mod_modEq crt.val (2 * (a * b)))
      have h2 := h1.trans crt.property.1
      rw [Nat.ModEq, Nat.mod_eq_of_lt hB₁_lt] at h2
      exact h2
    have hB_modb : (B : ZMod b) = x := by
      have h1 : B ≡ crt.val [MOD b] :=
        Nat.ModEq.of_mul_left (2 * a) (by simpa [mul_assoc] using Nat.mod_modEq crt.val (2 * (a * b)))
      have h2 := h1.trans crt.property.2
      rw [← ZMod.natCast_zmod_val x]
      exact (ZMod.natCast_eq_natCast_iff B x.val b).mpr h2
    have h4a' : (4 * (a : ℤ)) ∣ (B : ℤ) ^ 2 + (d : ℤ) := by
      have hmod_eq : (B : ℤ) = (B₁ : ℤ) + (2 * (a : ℤ)) * (B / (2 * a) : ℕ) := by
        have := (Nat.div_add_mod B (2 * a)).symm
        rw [hB_mod2a] at this
        exact_mod_cast (by linarith : B = B₁ + 2 * a * (B / (2 * a)))
      obtain ⟨t, ht⟩ := h4a_dvd
      refine ⟨t + (B₁ : ℤ) * (B / (2 * a) : ℕ) + (a : ℤ) * (B / (2 * a) : ℕ) ^ 2, ?_⟩
      rw [hmod_eq]; linarith
    have hb' : (b : ℤ) ∣ (B : ℤ) ^ 2 + (d : ℤ) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd ((B : ℤ) ^ 2 + (d : ℤ)) b).mp (by
        push_cast; rw [hB_modb, hx_sq]; ring)
    have hcop4ab : IsCoprime (4 * (a : ℤ)) (b : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      have h4b : Nat.Coprime 4 b := by
        simpa using (Nat.coprime_two_left.mpr hb_odd).pow_left 2
      have h4ab : Nat.Coprime (4 * a) b := h4b.mul_left hcop
      have hcast_gcd : Int.gcd (4 * (a : ℤ)) (b : ℤ) = Nat.gcd (4 * a) b := by
        have h1 : (4 * (a : ℤ)) = ((4 * a : ℕ) : ℤ) := by push_cast; rfl
        rw [h1]; exact Int.gcd_natCast_natCast (4 * a) b
      rw [hcast_gcd]
      exact h4ab
    have h4ab_dvd : (4 * ((a * b : ℕ) : ℤ)) ∣ (B : ℤ) ^ 2 + (d : ℤ) := by
      have := hcop4ab.mul_dvd h4a' hb'
      push_cast; simpa [mul_assoc] using this
    refine ⟨B, ?_, Prod.ext hB_mod2a hB_modb⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨hB_lt, h4ab_dvd⟩

lemma rho_mul_coprime {d a b : ℕ} (hd4 : d % 4 = 3) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hcop : Nat.Coprime a b) : rho d (a * b) = rho d a * rho d b := by
  by_cases hb_odd : Odd b
  · exact rho_mul_of_coprime_odd hd4 ha hb_odd hcop
  · have hb_even : Even b := Nat.not_odd_iff_even.mp hb_odd
    have ha_odd : Odd a := by
      rcases Nat.even_or_odd a with ha_even | ha_odd
      · exfalso
        have h2a : 2 ∣ a := even_iff_two_dvd.mp ha_even
        have h2b : 2 ∣ b := even_iff_two_dvd.mp hb_even
        have : 2 ∣ Nat.gcd a b := Nat.dvd_gcd h2a h2b
        rw [hcop.gcd_eq_one] at this; omega
      · exact ha_odd
    rw [mul_comm a b, mul_comm (rho d a) (rho d b)]
    exact rho_mul_of_coprime_odd hd4 hb ha_odd hcop.symm

lemma sqConvRho_mul_coprime {d a b : ℕ} (hd4 : d % 4 = 3) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hcop : Nat.Coprime a b) : sqConvRho d (a * b) = sqConvRho d a * sqConvRho d b := by
  unfold sqConvRho
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_bij (fun g _ => (Nat.gcd g a, Nat.gcd g b)) ?_ ?_ ?_ ?_
  · intro g hg
    simp only [Finset.mem_filter, Nat.mem_divisors] at hg
    simp only [Finset.mem_product, Finset.mem_filter, Nat.mem_divisors]
    rcases hg with ⟨⟨hgd, _⟩, hgg⟩
    have hg1 : Nat.gcd g a * Nat.gcd g a ∣ a := by
      have h1 : Nat.gcd g a * Nat.gcd g a ∣ g * g :=
        mul_dvd_mul (Nat.gcd_dvd_left g a) (Nat.gcd_dvd_left g a)
      have h2 := h1.trans hgg
      have hcop1 : Nat.Coprime (Nat.gcd g a * Nat.gcd g a) b :=
        (hcop.coprime_dvd_left (Nat.gcd_dvd_right g a)).mul_left
          (hcop.coprime_dvd_left (Nat.gcd_dvd_right g a))
      exact hcop1.dvd_of_dvd_mul_right h2
    have hg2 : Nat.gcd g b * Nat.gcd g b ∣ b := by
      have h1 : Nat.gcd g b * Nat.gcd g b ∣ g * g :=
        mul_dvd_mul (Nat.gcd_dvd_left g b) (Nat.gcd_dvd_left g b)
      have h2 := h1.trans hgg
      have hcop2 : Nat.Coprime (Nat.gcd g b * Nat.gcd g b) a :=
        (hcop.symm.coprime_dvd_left (Nat.gcd_dvd_right g b)).mul_left
          (hcop.symm.coprime_dvd_left (Nat.gcd_dvd_right g b))
      exact hcop2.dvd_of_dvd_mul_left h2
    exact ⟨⟨⟨Nat.gcd_dvd_right g a, by omega⟩, hg1⟩, ⟨⟨Nat.gcd_dvd_right g b, by omega⟩, hg2⟩⟩
  · intro g₁ hg₁ g₂ hg₂ heq
    simp only [Finset.mem_filter, Nat.mem_divisors] at hg₁ hg₂
    simp only [Prod.mk.injEq] at heq
    have h1 : g₁ = Nat.gcd g₁ a * Nat.gcd g₁ b := by
      rw [← hcop.gcd_mul g₁, Nat.gcd_eq_left hg₁.1.1]
    have h2 : g₂ = Nat.gcd g₂ a * Nat.gcd g₂ b := by
      rw [← hcop.gcd_mul g₂, Nat.gcd_eq_left hg₂.1.1]
    rw [h1, h2, heq.1, heq.2]
  · rintro ⟨g₁, g₂⟩ hgg
    simp only [Finset.mem_product, Finset.mem_filter, Nat.mem_divisors] at hgg
    rcases hgg with ⟨⟨⟨hg1a, _⟩, hg1sq⟩, ⟨⟨hg2b, _⟩, hg2sq⟩⟩
    have hcop12 : Nat.Coprime g₁ g₂ :=
      (hcop.coprime_dvd_left hg1a).coprime_dvd_right hg2b
    refine ⟨g₁ * g₂, ?_, ?_⟩
    · simp only [Finset.mem_filter, Nat.mem_divisors]
      refine ⟨⟨mul_dvd_mul hg1a hg2b, by positivity⟩, ?_⟩
      have : (g₁ * g₂) * (g₁ * g₂) = (g₁ * g₁) * (g₂ * g₂) := by ring
      rw [this]; exact mul_dvd_mul hg1sq hg2sq
    · ext
      · have h1 : Nat.Coprime g₂ a := hcop.symm.coprime_dvd_left hg2b
        rw [Nat.Coprime.gcd_mul_right_cancel g₁ h1, Nat.gcd_eq_left hg1a]
      · have h2 : Nat.Coprime g₁ b := hcop.coprime_dvd_left hg1a
        rw [Nat.Coprime.gcd_mul_left_cancel g₂ h2, Nat.gcd_eq_left hg2b]
  · intro g hg
    simp only [Finset.mem_filter, Nat.mem_divisors] at hg
    rcases hg with ⟨⟨hgd, _⟩, hgg⟩
    set g₁ := Nat.gcd g a
    set g₂ := Nat.gcd g b
    have hg_eq : g = g₁ * g₂ := by
      rw [← hcop.gcd_mul g, Nat.gcd_eq_left hgd]
    have hg1sq : g₁ * g₁ ∣ a := by
      have h1 : g₁ * g₁ ∣ a * b := (mul_dvd_mul (Nat.gcd_dvd_left g a) (Nat.gcd_dvd_left g a)).trans hgg
      exact ((hcop.coprime_dvd_left (Nat.gcd_dvd_right g a)).mul_left
        (hcop.coprime_dvd_left (Nat.gcd_dvd_right g a))).dvd_of_dvd_mul_right h1
    have hg2sq : g₂ * g₂ ∣ b := by
      have h1 : g₂ * g₂ ∣ a * b := (mul_dvd_mul (Nat.gcd_dvd_left g b) (Nat.gcd_dvd_left g b)).trans hgg
      exact ((hcop.symm.coprime_dvd_left (Nat.gcd_dvd_right g b)).mul_left
        (hcop.symm.coprime_dvd_left (Nat.gcd_dvd_right g b))).dvd_of_dvd_mul_left h1
    have hdiv_eq : a * b / (g * g) = (a / (g₁ * g₁)) * (b / (g₂ * g₂)) := by
      have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hgd (by positivity)
      have h1 : g * g = (g₁ * g₁) * (g₂ * g₂) := by rw [hg_eq]; ring
      apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hg_pos hg_pos)
      rw [Nat.mul_div_cancel' hgg]
      symm
      calc (g * g) * (a / (g₁ * g₁) * (b / (g₂ * g₂)))
          = ((g₁ * g₁) * (a / (g₁ * g₁))) * ((g₂ * g₂) * (b / (g₂ * g₂))) := by rw [h1]; ring
        _ = a * b := by rw [Nat.mul_div_cancel' hg1sq, Nat.mul_div_cancel' hg2sq]
    have ha' : 1 ≤ a / (g₁ * g₁) := Nat.div_pos (Nat.le_of_dvd (by omega) hg1sq)
      (Nat.mul_pos (Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_right g a) (by omega))
        (Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_right g a) (by omega)))
    have hb' : 1 ≤ b / (g₂ * g₂) := Nat.div_pos (Nat.le_of_dvd (by omega) hg2sq)
      (Nat.mul_pos (Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_right g b) (by omega))
        (Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_right g b) (by omega)))
    have hcop' : Nat.Coprime (a / (g₁ * g₁)) (b / (g₂ * g₂)) :=
      (hcop.coprime_dvd_left (Nat.div_dvd_of_dvd hg1sq)).coprime_dvd_right
        (Nat.div_dvd_of_dvd hg2sq)
    rw [hdiv_eq, rho_mul_coprime hd4 ha' hb' hcop']

/-- Hensel lifting for `B^2 ≡ -d (mod 2^(k+2))`: counts solutions `B ∈ [0, 2^(k+1))`. -/
lemma rho_two_pow {d : ℕ} (hd4 : d % 4 = 3) (k : ℕ) (hk : 1 ≤ k) :
    rho d (2 ^ k) = if d % 8 = 7 then 2 else 0 := by
  by_cases hd8 : d % 8 = 7
  · rw [if_pos hd8]
    have hex : ∀ m : ℕ, 1 ≤ m →
        ∃ B₀ : ℕ, B₀ < 2 ^ (m + 1) ∧ B₀ % 2 = 1 ∧ ((2 ^ (m + 2) : ℕ) : ℤ) ∣ (B₀ : ℤ) ^ 2 + (d : ℤ) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base =>
        refine ⟨1, by norm_num, by norm_num, ⟨(d + 1) / 8, by omega⟩⟩
      | succ t ht ih =>
        obtain ⟨B₀, hlt, hodd, q, hq⟩ := ih
        by_cases hq_even : (2 : ℤ) ∣ q
        · obtain ⟨q', rfl⟩ := hq_even
          have hlt_pow : 2 ^ (t + 1) < 2 ^ (t + 2) := Nat.pow_lt_pow_right (by norm_num) (by omega)
          refine ⟨B₀, lt_trans hlt hlt_pow, hodd, ⟨q', ?_⟩⟩
          have hpow : ((2 ^ (t + 1 + 2) : ℕ) : ℤ) = 2 * ((2 ^ (t + 2) : ℕ) : ℤ) := by
            push_cast; ring
          rw [hq, hpow]; ring
        · have hpow_dbl : 2 ^ (t + 2) = 2 ^ (t + 1) + 2 ^ (t + 1) := by ring
          refine ⟨B₀ + 2 ^ (t + 1), by omega, ?_, ?_⟩
          · have : 2 ^ (t + 1) % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self 2 (by omega))
            omega
          · have hq_odd : ∃ q' : ℤ, q = 2 * q' + 1 := ⟨q / 2, by omega⟩
            obtain ⟨q', rfl⟩ := hq_odd
            have hB_odd : ∃ s : ℕ, B₀ = 2 * s + 1 := ⟨B₀ / 2, by omega⟩
            obtain ⟨s, rfl⟩ := hB_odd
            refine ⟨q' + (s : ℤ) + 1 + ((2 ^ (t - 1) : ℕ) : ℤ), ?_⟩
            have hpow_sub : (2 : ℤ) ^ (t + 1 + 2) * (2 : ℤ) ^ (t - 1) = ((2 : ℤ) ^ (t + 1)) ^ 2 := by
              rw [← pow_add, ← pow_mul]
              congr 1; omega
            have hpow_mul : (2 : ℤ) ^ (t + 1 + 2) = 2 * (2 : ℤ) ^ (t + 2) := by ring
            have hpow_mid : 2 * (2 : ℤ) ^ (t + 1) = (2 : ℤ) ^ (t + 2) := by ring
            push_cast at hq ⊢
            calc ((2 * (s : ℤ) + 1) + (2 : ℤ) ^ (t + 1)) ^ 2 + (d : ℤ)
                = ((2 * (s : ℤ) + 1) ^ 2 + (d : ℤ)) + 2 * (2 * (s : ℤ) + 1) * (2 : ℤ) ^ (t + 1) +
                    ((2 : ℤ) ^ (t + 1)) ^ 2 := by ring
              _ = (2 : ℤ) ^ (t + 2) * (2 * q' + 1) + 2 * (2 * (s : ℤ) + 1) * (2 : ℤ) ^ (t + 1) +
                    ((2 : ℤ) ^ (t + 1)) ^ 2 := by rw [hq]
              _ = (2 : ℤ) ^ (t + 1 + 2) * (q' + (s : ℤ) + 1 + (2 : ℤ) ^ (t - 1)) := by
                    linear_combination -hpow_sub + (q' + (s : ℤ) + 1) * hpow_mul - (2 * (s : ℤ) + 1) * hpow_mid
    obtain ⟨B₀, hB₀_lt, hB₀_odd, hB₀_dvd⟩ := hex k hk
    have hB₀_pos : 0 < B₀ := by omega
    let B₁ := 2 ^ (k + 1) - B₀
    have hB₁_lt : B₁ < 2 ^ (k + 1) := by omega
    have hB_ne : B₀ ≠ B₁ := by
      intro heq
      have h2k : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
      have hsum : 2 * B₀ = 2 * 2 ^ k := by
        have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
        omega
      have : B₀ = 2 ^ k := by omega
      have : B₀ % 2 = 0 := by rw [this]; exact Nat.dvd_iff_mod_eq_zero.mp h2k
      omega
    have hset : rootSet d (2 ^ k) = {B₀, B₁} := by
      ext B
      simp only [rootSet, Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
      have h2k1 : 2 * 2 ^ k = 2 ^ (k + 1) := by ring
      have h4k : (4 * ((2 ^ k : ℕ) : ℤ)) = ((2 ^ (k + 2) : ℕ) : ℤ) := by push_cast; ring
      rw [h2k1, h4k]
      constructor
      · rintro ⟨hB_lt, hB_dvd⟩
        have hB_odd : B % 2 = 1 := by
          rcases hB_dvd with ⟨q, hq⟩
          have h2dvd : (2 : ℤ) ∣ (2 : ℤ) ^ (k + 2) := dvd_pow_self 2 (by omega)
          have h2sum : (2 : ℤ) ∣ (B : ℤ) ^ 2 + (d : ℤ) :=
            dvd_trans h2dvd ⟨q, by push_cast at hq; exact hq⟩
          obtain ⟨t, ht⟩ := h2sum
          have : B % 2 = 0 ∨ B % 2 = 1 := by omega
          rcases this with h0 | h1
          · obtain ⟨u, hu⟩ := Nat.dvd_of_mod_eq_zero h0
            have hB : (B : ℤ) = 2 * (u : ℤ) := by exact_mod_cast hu
            rw [hB] at ht
            have : (d : ℤ) = 2 * (t - 2 * (u : ℤ) ^ 2) := by linarith
            omega
          · exact h1
        have hdiff_dvd : ((2 ^ (k + 2) : ℕ) : ℤ) ∣ ((B : ℤ) - (B₀ : ℤ)) * ((B : ℤ) + (B₀ : ℤ)) := by
          have : ((B : ℤ) - (B₀ : ℤ)) * ((B : ℤ) + (B₀ : ℤ)) =
              ((B : ℤ) ^ 2 + (d : ℤ)) - ((B₀ : ℤ) ^ 2 + (d : ℤ)) := by ring
          rw [this]; exact dvd_sub hB_dvd hB₀_dvd
        -- Either (B - B₀) / 2 is odd or (B + B₀) / 2 is odd (their sum is B, which is odd)
        have hsum_even : (2 : ℤ) ∣ (B : ℤ) + (B₀ : ℤ) := by omega
        have hsub_even : (2 : ℤ) ∣ (B : ℤ) - (B₀ : ℤ) := by omega
        obtain ⟨u, hu⟩ := hsub_even
        obtain ⟨v, hv⟩ := hsum_even
        have huv_odd : ¬ (2 : ℤ) ∣ u ∨ ¬ (2 : ℤ) ∣ v := by
          by_contra h
          push Not at h
          obtain ⟨u', rfl⟩ := h.1
          obtain ⟨v', rfl⟩ := h.2
          have : (B : ℤ) = 2 * (u' + v') := by linarith
          omega
        have h2k_uv : ((2 ^ k : ℕ) : ℤ) ∣ u * v := by
          rcases hdiff_dvd with ⟨q, hq⟩
          refine ⟨q, ?_⟩
          have hpow : ((2 ^ (k + 2) : ℕ) : ℤ) = 4 * ((2 ^ k : ℕ) : ℤ) := by push_cast; ring
          rw [hu, hv, hpow] at hq; linarith
        rcases huv_odd with hu_odd | hv_odd
        · have hcop : IsCoprime ((2 ^ k : ℕ) : ℤ) u := by
            have h2u : IsCoprime (2 : ℤ) u :=
              (Int.prime_two.coprime_iff_not_dvd).mpr hu_odd
            simpa using h2u.pow_left
          have hv_dvd : ((2 ^ k : ℕ) : ℤ) ∣ v := hcop.dvd_of_dvd_mul_left h2k_uv
          obtain ⟨w, hw⟩ := hv_dvd
          have hsum_dvd : (B : ℤ) + (B₀ : ℤ) = ((2 ^ (k + 1) : ℕ) : ℤ) * w := by
            have : ((2 ^ (k + 1) : ℕ) : ℤ) = 2 * ((2 ^ k : ℕ) : ℤ) := by push_cast; ring
            rw [hv, hw, this]; ring
          have hw1 : w = 1 := by
            have hlt_sum : (B : ℤ) + (B₀ : ℤ) < 2 * ((2 ^ (k + 1) : ℕ) : ℤ) := by
              have h1 : (B : ℤ) < ((2 ^ (k + 1) : ℕ) : ℤ) := by exact_mod_cast hB_lt
              have h2 : (B₀ : ℤ) < ((2 ^ (k + 1) : ℕ) : ℤ) := by exact_mod_cast hB₀_lt
              linarith
            have hpos_sum : 0 < (B : ℤ) + (B₀ : ℤ) := by omega
            have hpow_pos : (0 : ℤ) < ((2 ^ (k + 1) : ℕ) : ℤ) := by positivity
            nlinarith
          right
          rw [hw1, mul_one] at hsum_dvd
          omega
        · have hcop : IsCoprime ((2 ^ k : ℕ) : ℤ) v := by
            have h2v : IsCoprime (2 : ℤ) v :=
              (Int.prime_two.coprime_iff_not_dvd).mpr hv_odd
            simpa using h2v.pow_left
          have hu_dvd : ((2 ^ k : ℕ) : ℤ) ∣ u := hcop.dvd_of_dvd_mul_right h2k_uv
          obtain ⟨w, hw⟩ := hu_dvd
          have hsub_dvd : (B : ℤ) - (B₀ : ℤ) = ((2 ^ (k + 1) : ℕ) : ℤ) * w := by
            have : ((2 ^ (k + 1) : ℕ) : ℤ) = 2 * ((2 ^ k : ℕ) : ℤ) := by push_cast; ring
            rw [hu, hw, this]; ring
          have hw0 : w = 0 := by
            have h1 : (B : ℤ) < ((2 ^ (k + 1) : ℕ) : ℤ) := by exact_mod_cast hB_lt
            have h2 : (B₀ : ℤ) < ((2 ^ (k + 1) : ℕ) : ℤ) := by exact_mod_cast hB₀_lt
            have hpow_pos : (0 : ℤ) < ((2 ^ (k + 1) : ℕ) : ℤ) := by positivity
            nlinarith
          left
          rw [hw0, mul_zero] at hsub_dvd
          omega
      · rintro (rfl | rfl)
        · exact ⟨hB₀_lt, hB₀_dvd⟩
        · refine ⟨hB₁_lt, ?_⟩
          rcases hB₀_dvd with ⟨q, hq⟩
          refine ⟨q - (B₀ : ℤ) + ((2 ^ k : ℕ) : ℤ), ?_⟩
          have hB₁_cast : (B₁ : ℤ) = ((2 ^ (k + 1) : ℕ) : ℤ) - (B₀ : ℤ) := by
            dsimp only [B₁]; omega
          rw [hB₁_cast]
          have hpow1 : ((2 ^ (k + 2) : ℕ) : ℤ) * ((2 ^ k : ℕ) : ℤ) = ((2 ^ (k + 1) : ℕ) : ℤ) ^ 2 := by
            push_cast; rw [← pow_add, ← pow_mul]; congr 1; omega
          have hpow2 : 2 * ((2 ^ (k + 1) : ℕ) : ℤ) = ((2 ^ (k + 2) : ℕ) : ℤ) := by
            push_cast; ring
          nlinarith
    rw [rho, hset, Finset.card_pair hB_ne]
  · rw [if_neg hd8]
    have hd3 : d % 8 = 3 := by omega
    have hempty : rootSet d (2 ^ k) = ∅ := by
      ext B
      simp only [rootSet, Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
      rintro ⟨_, q, hq⟩
      have h8 : (8 : ℤ) ∣ (B : ℤ) ^ 2 + (d : ℤ) := by
        have h2k : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
        obtain ⟨m, hm⟩ := h2k
        refine ⟨(m : ℤ) * q, ?_⟩
        rw [hm] at hq; push_cast at hq; linarith
      obtain ⟨r, hr⟩ := h8
      have hmod : ((B % 8 : ℕ) : ℤ) ^ 2 + 3 ≡ 0 [ZMOD 8] := by
        have h1 : (B : ℤ) ≡ (B % 8 : ℕ) [ZMOD 8] := by
          simp [Int.ModEq, Int.natCast_emod]
        have h2 : (d : ℤ) ≡ 3 [ZMOD 8] := by
          rw [Int.ModEq]; omega
        have h3 := (h1.pow 2).add h2
        have h4 : (B : ℤ) ^ 2 + (d : ℤ) ≡ 0 [ZMOD 8] := by
          rw [Int.ModEq]; omega
        exact h3.symm.trans h4
      have hlt : B % 8 < 8 := Nat.mod_lt B (by norm_num)
      interval_cases (B % 8) <;> norm_num [Int.ModEq] at hmod
    simp [rho, hempty]

lemma jacobiSym_neg_d_eq {d p : ℕ} (hd4 : d % 4 = 3) (hp_odd : Odd p) :
    jacobiSym (-(d : ℤ)) p = jacobiSym (p : ℤ) d := by
  have hd_odd : Odd d := ⟨d / 2, by omega⟩
  have h1 : jacobiSym (-(d : ℤ)) p = jacobiSym (-1 : ℤ) p * jacobiSym (d : ℤ) p := by
    rw [show -(d : ℤ) = (-1 : ℤ) * (d : ℤ) by ring, jacobiSym.mul_left]
  rw [h1, jacobiSym.at_neg_one hp_odd]
  have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by
    obtain ⟨m, rfl⟩ := hp_odd; omega
  rcases hp4 with hp1 | hp3
  · have hcast : (p : ZMod 4) = 1 := by rw [← ZMod.natCast_mod p 4, hp1]; rfl
    rw [hcast, show ZMod.χ₄ 1 = 1 by decide, one_mul]
    exact (jacobiSym.quadratic_reciprocity_one_mod_four hp1 hd_odd).symm
  · have hcast : (p : ZMod 4) = 3 := by rw [← ZMod.natCast_mod p 4, hp3]; rfl
    rw [hcast, show ZMod.χ₄ 3 = -1 by decide]
    have hrec := jacobiSym.quadratic_reciprocity_three_mod_four hp3 hd4
    rw [hrec]; ring

lemma rho_odd_prime_pow {d p k : ℕ} (hsq : Squarefree d) (hd4 : d % 4 = 3)
    (hp : Nat.Prime p) (hp_odd : Odd p) (hk : 1 ≤ k) :
    rho d (p ^ k) =
      if p ∣ d then (if k = 1 then 1 else 0)
      else if jacobiSym (p : ℤ) d = 1 then 2 else 0 := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  by_cases hpd : p ∣ d
  · rw [if_pos hpd]
    by_cases hk1 : k = 1
    · subst hk1
      rw [if_pos rfl, pow_one]
      have : NeZero p := ⟨hp.ne_zero⟩
      rw [rho_odd_eq_zmod hd4 hp_odd]
      have hd0 : ((d : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff d p).mpr hpd
      have hset : Finset.univ.filter (fun x : ZMod p => x ^ 2 = -((d : ℕ) : ZMod p)) = {0} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hd0, neg_zero]
        exact sq_eq_zero_iff
      rw [hset, Finset.card_singleton]
    · rw [if_neg hk1]
      have hpk_odd : Odd (p ^ k) := hp_odd.pow
      have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
      rw [rho_odd_eq_zmod hd4 hpk_odd]
      have hk2 : 2 ≤ k := by omega
      have hempty : Finset.univ.filter (fun x : ZMod (p ^ k) => x ^ 2 = -((d : ℕ) : ZMod (p ^ k))) = ∅ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hx
        have hdvd_pk : p ^ k ∣ x.val ^ 2 + d := by
          rw [← ZMod.natCast_eq_zero_iff]
          push_cast
          rw [ZMod.natCast_zmod_val, hx]; ring
        have hp2_dvd : p ^ 2 ∣ x.val ^ 2 + d := (pow_dvd_pow p hk2).trans hdvd_pk
        have hp_x2 : p ∣ x.val ^ 2 := by
          have hp_sum : p ∣ x.val ^ 2 + d := (dvd_pow_self p (by norm_num)).trans hp2_dvd
          exact (Nat.dvd_add_left hpd).mp hp_sum
        have hp_x : p ∣ x.val := hp.dvd_of_dvd_pow hp_x2
        have hp2_x2 : p ^ 2 ∣ x.val ^ 2 := pow_dvd_pow_of_dvd hp_x 2
        have hp2_d : p ^ 2 ∣ d := (Nat.dvd_add_right hp2_x2).mp hp2_dvd
        exact hp.ne_one (Nat.isUnit_iff.mp (hsq p (by simpa [sq] using hp2_d)))
      rw [hempty, Finset.card_empty]
  · rw [if_neg hpd]
    have hpk_odd : Odd (p ^ k) := hp_odd.pow
    have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
    rw [rho_odd_eq_zmod hd4 hpk_odd]
    have hcop_pd : Nat.Coprime p d := hp.coprime_iff_not_dvd.mpr hpd
    have hjac_eq := jacobiSym_neg_d_eq hd4 hp_odd
    by_cases hjac1 : jacobiSym (p : ℤ) d = 1
    · rw [if_pos hjac1]
      have hjac_neg : jacobiSym (-(d : ℤ)) p = 1 := hjac_eq.trans hjac1
      obtain ⟨r₀, hr₀⟩ := ZMod.isSquare_of_jacobiSym_eq_one hjac_neg
      have hex_lift : ∀ m : ℕ, 1 ≤ m →
          ∃ B : ℤ, ((p ^ m : ℕ) : ℤ) ∣ B ^ 2 + (d : ℤ) ∧ ¬ (p : ℤ) ∣ B := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base =>
          have hsq_p : (r₀.val : ZMod p) ^ 2 = -((d : ℕ) : ZMod p) := by
            rw [ZMod.natCast_zmod_val, sq, ← hr₀]; push_cast; rfl
          have hdvd_p : (p : ℤ) ∣ (r₀.val : ℤ) ^ 2 + (d : ℤ) := by
            apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
            push_cast; rw [hsq_p]; ring
          have hndvd : ¬ (p : ℤ) ∣ (r₀.val : ℤ) := by
            intro h
            have h1 : (p : ℤ) ∣ (r₀.val : ℤ) ^ 2 := dvd_pow h two_ne_zero
            have h2 : (p : ℤ) ∣ (d : ℤ) := (Int.dvd_add_right h1).mp hdvd_p
            exact hpd (Int.natCast_dvd_natCast.mp h2)
          exact ⟨(r₀.val : ℤ), by simpa using hdvd_p, hndvd⟩
        | succ t ht ih =>
          obtain ⟨B, ⟨q, hq⟩, hndvd⟩ := ih
          have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
          have hp_ge3 : 3 ≤ p := by obtain ⟨m, hm⟩ := hp_odd; have := hp.two_le; omega
          have h2B_ne0 : ((2 * B : ℤ) : ZMod p) ≠ 0 := by
            intro h0
            have hdvd2B : (p : ℤ) ∣ 2 * B := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0
            rcases hp_int.dvd_or_dvd hdvd2B with h2 | hB
            · have : p ∣ 2 := Int.natCast_dvd_natCast.mp h2
              have := Nat.le_of_dvd (by norm_num) this
              omega
            · exact hndvd hB
          let uZ : ZMod p := -((q : ZMod p)) * (((2 * B : ℤ) : ZMod p))⁻¹
          let u : ℤ := (uZ.val : ℤ)
          have hu_congr : (p : ℤ) ∣ q + 2 * B * u := by
            apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
            push_cast
            have hu_val : (u : ZMod p) = uZ := by
              dsimp only [u]; exact_mod_cast ZMod.natCast_zmod_val uZ
            rw [hu_val]
            dsimp only [uZ]
            have hmul : ((2 * B : ℤ) : ZMod p) * (((2 * B : ℤ) : ZMod p))⁻¹ = 1 :=
              mul_inv_cancel₀ h2B_ne0
            push_cast at hmul ⊢
            linear_combination -(q : ZMod p) * hmul
          obtain ⟨w, hw⟩ := hu_congr
          refine ⟨B + u * ((p ^ t : ℕ) : ℤ), ⟨w + u ^ 2 * ((p ^ (t - 1) : ℕ) : ℤ), ?_⟩, ?_⟩
          · have hpow1 : ((p ^ (t + 1) : ℕ) : ℤ) = ((p ^ t : ℕ) : ℤ) * (p : ℤ) := by
              push_cast; ring
            have hpow2 : ((p ^ t : ℕ) : ℤ) ^ 2 = ((p ^ (t + 1) : ℕ) : ℤ) * ((p ^ (t - 1) : ℕ) : ℤ) := by
              push_cast; rw [← pow_add, ← pow_mul]; congr 1; omega
            calc (B + u * ((p ^ t : ℕ) : ℤ)) ^ 2 + (d : ℤ)
                = (B ^ 2 + (d : ℤ)) + 2 * B * u * ((p ^ t : ℕ) : ℤ) + u ^ 2 * ((p ^ t : ℕ) : ℤ) ^ 2 := by ring
              _ = ((p ^ t : ℕ) : ℤ) * (q + 2 * B * u) + u ^ 2 * ((p ^ t : ℕ) : ℤ) ^ 2 := by
                  rw [hq]; ring
              _ = ((p ^ t : ℕ) : ℤ) * ((p : ℤ) * w) + u ^ 2 * (((p ^ (t + 1) : ℕ) : ℤ) * ((p ^ (t - 1) : ℕ) : ℤ)) := by
                  rw [hw, hpow2]
              _ = ((p ^ (t + 1) : ℕ) : ℤ) * (w + u ^ 2 * ((p ^ (t - 1) : ℕ) : ℤ)) := by
                  rw [hpow1]; ring
          · intro hdiv
            have hpt : (p : ℤ) ∣ ((p ^ t : ℕ) : ℤ) := by
              exact_mod_cast dvd_pow_self p (by omega)
            exact hndvd ((Int.dvd_add_left (dvd_mul_of_dvd_right hpt u)).mp hdiv)
      obtain ⟨B, hB_dvd, hB_ndvd⟩ := hex_lift k hk
      have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      have hp_ge3 : 3 ≤ p := by obtain ⟨m, hm⟩ := hp_odd; have := hp.two_le; omega
      let x₀ : ZMod (p ^ k) := (B : ZMod (p ^ k))
      have hx₀_sq : x₀ ^ 2 = -((d : ℕ) : ZMod (p ^ k)) := by
        have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (B ^ 2 + (d : ℤ)) (p ^ k)).mpr hB_dvd
        push_cast at hz; linear_combination hz
      have hx₀_ne_neg : x₀ ≠ -x₀ := by
        intro heq
        have h2x0 : ((2 * B : ℤ) : ZMod (p ^ k)) = 0 := by
          push_cast; linear_combination heq
        have hdvd_pk : ((p ^ k : ℕ) : ℤ) ∣ 2 * B :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ k)).mp h2x0
        have hdvd_p : (p : ℤ) ∣ 2 * B :=
          dvd_trans (by exact_mod_cast dvd_pow_self p (by omega)) hdvd_pk
        rcases hp_int.dvd_or_dvd hdvd_p with h2 | hB
        · have : p ∣ 2 := Int.natCast_dvd_natCast.mp h2
          have := Nat.le_of_dvd (by norm_num) this
          omega
        · exact hB_ndvd hB
      have hset : Finset.univ.filter (fun x : ZMod (p ^ k) => x ^ 2 = -((d : ℕ) : ZMod (p ^ k))) =
          {x₀, -x₀} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hx
          have hdiff : ((x.val : ℤ) - B) * ((x.val : ℤ) + B) ≡ 0 [ZMOD ((p ^ k : ℕ) : ℤ)] := by
            rw [Int.ModEq, Int.zero_emod]
            apply Int.emod_eq_zero_of_dvd
            apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ k)).mp
            push_cast
            rw [ZMod.natCast_zmod_val]
            change (x - x₀) * (x + x₀) = 0
            linear_combination hx - hx₀_sq
          have hdvd_prod : ((p ^ k : ℕ) : ℤ) ∣ ((x.val : ℤ) - B) * ((x.val : ℤ) + B) :=
            Int.dvd_of_emod_eq_zero hdiff
          have hnot_both : ¬ (p : ℤ) ∣ ((x.val : ℤ) - B) ∨ ¬ (p : ℤ) ∣ ((x.val : ℤ) + B) := by
            by_contra h
            push Not at h
            have h2B : (p : ℤ) ∣ 2 * B := by
              have : 2 * B = ((x.val : ℤ) + B) - ((x.val : ℤ) - B) := by ring
              rw [this]; exact dvd_sub h.2 h.1
            rcases hp_int.dvd_or_dvd h2B with h2 | hB
            · have : p ∣ 2 := Int.natCast_dvd_natCast.mp h2
              have := Nat.le_of_dvd (by norm_num) this
              omega
            · exact hB_ndvd hB
          rcases hnot_both with h1 | h2
          · right
            have hcop : IsCoprime ((p ^ k : ℕ) : ℤ) ((x.val : ℤ) - B) := by
              have hp1 : IsCoprime (p : ℤ) ((x.val : ℤ) - B) :=
                hp_int.coprime_iff_not_dvd.mpr h1
              simpa using hp1.pow_left
            have hdvd : ((p ^ k : ℕ) : ℤ) ∣ ((x.val : ℤ) + B) := hcop.dvd_of_dvd_mul_left hdvd_prod
            have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd ((x.val : ℤ) + B) (p ^ k)).mpr hdvd
            push_cast at hz; rw [ZMod.natCast_zmod_val] at hz
            change x + x₀ = 0 at hz; linear_combination hz
          · left
            have hcop : IsCoprime ((p ^ k : ℕ) : ℤ) ((x.val : ℤ) + B) := by
              have hp1 : IsCoprime (p : ℤ) ((x.val : ℤ) + B) :=
                hp_int.coprime_iff_not_dvd.mpr h2
              simpa using hp1.pow_left
            have hdvd : ((p ^ k : ℕ) : ℤ) ∣ ((x.val : ℤ) - B) := hcop.dvd_of_dvd_mul_right hdvd_prod
            have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd ((x.val : ℤ) - B) (p ^ k)).mpr hdvd
            push_cast at hz; rw [ZMod.natCast_zmod_val] at hz
            change x - x₀ = 0 at hz; linear_combination hz
        · rintro (rfl | rfl)
          · exact hx₀_sq
          · rw [neg_sq]; exact hx₀_sq
      rw [hset, Finset.card_pair hx₀_ne_neg]
    · rw [if_neg hjac1]
      have hjac_m1 : jacobiSym (p : ℤ) d = -1 := by
        have hne0 : jacobiSym (p : ℤ) d ≠ 0 := by
          intro h0
          have := (jacobiSym.eq_zero_iff).mp h0
          have hg : ((p : ℤ).gcd d) = 1 := by simpa [Int.gcd, Nat.Coprime] using hcop_pd
          exact this.2 hg
        rcases jacobiSym.trichotomy (p : ℤ) d with h0 | h1 | hm1
        · exact absurd h0 hne0
        · exact absurd h1 hjac1
        · exact hm1
      have hjac_neg : jacobiSym (-(d : ℤ)) p = -1 := hjac_eq.trans hjac_m1
      have hnsq : ¬ IsSquare ((-(d : ℤ) : ℤ) : ZMod p) :=
        ZMod.nonsquare_of_jacobiSym_eq_neg_one hjac_neg
      have hempty : Finset.univ.filter (fun x : ZMod (p ^ k) => x ^ 2 = -((d : ℕ) : ZMod (p ^ k))) = ∅ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hx
        have hdvd_pk : p ^ k ∣ x.val ^ 2 + d := by
          rw [← ZMod.natCast_eq_zero_iff]
          push_cast; rw [ZMod.natCast_zmod_val, hx]; ring
        have hdvd_p : p ∣ x.val ^ 2 + d := (dvd_pow_self p (by omega)).trans hdvd_pk
        apply hnsq
        refine ⟨(x.val : ZMod p), ?_⟩
        have hz : ((x.val ^ 2 + d : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hdvd_p
        push_cast at hz ⊢
        linear_combination -hz
      rw [hempty, Finset.card_empty]

private lemma sum_neg_one_pow_even (m : ℕ) :
    ∑ i ∈ Finset.range (m + m + 1), (-1 : ℝ) ^ i = 1 := by
  induction m with
  | zero => simp
  | succ t ih =>
    rw [show t + 1 + (t + 1) + 1 = (t + t + 1) + 2 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have h1 : (-1 : ℝ) ^ (t + t + 1) = -1 := by
      rw [show t + t + 1 = 2 * t + 1 by omega]; simp [pow_add, pow_mul]
    have h2 : (-1 : ℝ) ^ (t + t + 2) = 1 := by
      rw [show t + t + 2 = 2 * (t + 1) by omega, pow_mul]; norm_num
    linarith

private lemma sum_neg_one_pow_odd (m : ℕ) :
    ∑ i ∈ Finset.range (2 * m + 1 + 1), (-1 : ℝ) ^ i = 0 := by
  induction m with
  | zero => norm_num [Finset.sum_range_succ]
  | succ t ih =>
    rw [show 2 * (t + 1) + 1 + 1 = (2 * t + 1 + 1) + 2 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have h1 : (-1 : ℝ) ^ (2 * t + 1 + 1) = 1 := by
      rw [show 2 * t + 1 + 1 = 2 * (t + 1) by omega, pow_mul]; norm_num
    have h2 : (-1 : ℝ) ^ (2 * t + 1 + 2) = -1 := by
      rw [show 2 * t + 1 + 2 = 2 * (t + 1) + 1 by omega]; simp [pow_add, pow_mul]
    linarith

lemma sqConvRho_prime_pow {d p k : ℕ} (hsq : Squarefree d) (hd4 : d % 4 = 3) (hp : Nat.Prime p) :
    (sqConvRho d (p ^ k) : ℝ) = ∑ m ∈ (p ^ k).divisors, chi d m := by
  -- Express both sides as sums over Finset.range (k + 1)
  have hchi_pow : ∀ i : ℕ, chi d (p ^ i) = chi d p ^ i := by
    intro i
    induction i with
    | zero => simp [chi_one]
    | succ j ih => rw [pow_succ, pow_succ, chi_mul, ih]
  have hrhs : ∑ m ∈ (p ^ k).divisors, chi d m = ∑ i ∈ Finset.range (k + 1), chi d p ^ i := by
    rw [Nat.divisors_prime_pow hp, Finset.sum_map]
    apply Finset.sum_congr rfl
    intro i _
    exact hchi_pow i
  have hlhs_nat : sqConvRho d (p ^ k) = ∑ j ∈ Finset.range (k / 2 + 1), rho d (p ^ (k - 2 * j)) := by
    unfold sqConvRho
    refine Finset.sum_bij (fun g _ => g.factorization p) ?_ ?_ ?_ ?_
    · intro g hg
      simp only [Finset.mem_filter, Nat.mem_divisors] at hg
      rcases hg with ⟨⟨hgd, _⟩, hgg⟩
      obtain ⟨j, hjle, rfl⟩ := (Nat.dvd_prime_pow hp).mp hgd
      have h2j : 2 * j ≤ k := by
        have h1 : p ^ (2 * j) ∣ p ^ k := by simpa [pow_mul, sq, two_mul, pow_add] using hgg
        exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp h1
      rw [Nat.Prime.factorization_pow hp, Finsupp.single_eq_same, Finset.mem_range]
      omega
    · intro g₁ hg₁ g₂ hg₂ heq
      simp only [Finset.mem_filter, Nat.mem_divisors] at hg₁ hg₂
      obtain ⟨j₁, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp hg₁.1.1
      obtain ⟨j₂, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp hg₂.1.1
      rw [Nat.Prime.factorization_pow hp, Nat.Prime.factorization_pow hp,
        Finsupp.single_eq_same, Finsupp.single_eq_same] at heq
      rw [heq]
    · intro j hj
      rw [Finset.mem_range] at hj
      refine ⟨p ^ j, ?_, ?_⟩
      · simp only [Finset.mem_filter, Nat.mem_divisors]
        refine ⟨⟨Nat.pow_dvd_pow p (by omega), pow_ne_zero k hp.ne_zero⟩, ?_⟩
        rw [← pow_add, show j + j = 2 * j by ring]
        exact Nat.pow_dvd_pow p (by omega)
      · rw [Nat.Prime.factorization_pow hp, Finsupp.single_eq_same]
    · intro g hg
      simp only [Finset.mem_filter, Nat.mem_divisors] at hg
      obtain ⟨j, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp hg.1.1
      rw [Nat.Prime.factorization_pow hp, Finsupp.single_eq_same, ← pow_add,
        show j + j = 2 * j by ring]
      have h2j : 2 * j ≤ k := by
        have h1 : p ^ (2 * j) ∣ p ^ k := by
          rw [show 2 * j = j + j by ring, pow_add]; exact hg.2
        exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp h1
      rw [Nat.pow_div h2j hp.pos]
  rw [hlhs_nat, hrhs]
  -- Evaluate by cases on p = 2, p ∣ d, or odd p ∤ d
  by_cases hp2 : p = 2
  · subst hp2
    have hchi2 : chi d 2 = if d % 8 = 7 then 1 else -1 := by
      simp only [chi]
      have hd_odd : Odd d := ⟨d / 2, by omega⟩
      rw [show ((2 : ℕ) : ℤ) = 2 by rfl, jacobiSym.at_two hd_odd]
      have hd8 : d % 8 = 3 ∨ d % 8 = 7 := by omega
      rcases hd8 with h3 | h7
      · rw [if_neg (by omega)]
        have hcast : (d : ZMod 8) = 3 := by rw [← ZMod.natCast_mod d 8, h3]; rfl
        rw [hcast, show ZMod.χ₈ 3 = -1 by decide]; simp
      · rw [if_pos h7]
        have hcast : (d : ZMod 8) = 7 := by rw [← ZMod.natCast_mod d 8, h7]; rfl
        rw [hcast, show ZMod.χ₈ 7 = 1 by decide]; simp
    rw [hchi2]
    by_cases hd8 : d % 8 = 7
    · rw [if_pos hd8]
      simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      have hnat : ∑ j ∈ Finset.range (k / 2 + 1), rho d (2 ^ (k - 2 * j)) = k + 1 := by
        rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · have hdiv : (m + m) / 2 = m := by omega
          rw [hdiv, Finset.sum_range_succ]
          have hlast : rho d (2 ^ (m + m - 2 * m)) = 1 := by
            rw [show m + m - 2 * m = 0 by omega, pow_zero]; exact rho_one hd4
          rw [hlast]
          have hprev : ∑ j ∈ Finset.range m, rho d (2 ^ (m + m - 2 * j)) = ∑ _j ∈ Finset.range m, 2 := by
            apply Finset.sum_congr rfl
            intro j hj
            rw [Finset.mem_range] at hj
            rw [rho_two_pow hd4 _ (by omega), if_pos hd8]
          rw [hprev]; simp; omega
        · have hdiv : (2 * m + 1) / 2 = m := by omega
          rw [hdiv]
          have hall : ∑ j ∈ Finset.range (m + 1), rho d (2 ^ (2 * m + 1 - 2 * j)) =
              ∑ _j ∈ Finset.range (m + 1), 2 := by
            apply Finset.sum_congr rfl
            intro j hj
            rw [Finset.mem_range] at hj
            rw [rho_two_pow hd4 _ (by omega), if_pos hd8]
          rw [hall]; simp; omega
      exact_mod_cast hnat
    · rw [if_neg hd8]
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have hlhs : ∑ j ∈ Finset.range ((m + m) / 2 + 1), rho d (2 ^ (m + m - 2 * j)) = 1 := by
          rw [show (m + m) / 2 = m by omega, Finset.sum_range_succ]
          have hlast : rho d (2 ^ (m + m - 2 * m)) = 1 := by
            rw [show m + m - 2 * m = 0 by omega, pow_zero]; exact rho_one hd4
          have hprev : ∑ j ∈ Finset.range m, rho d (2 ^ (m + m - 2 * j)) = 0 := by
            apply Finset.sum_eq_zero
            intro j hj
            rw [Finset.mem_range] at hj
            rw [rho_two_pow hd4 _ (by omega), if_neg hd8]
          omega
        rw [hlhs, sum_neg_one_pow_even m]; simp
      · have hlhs : ∑ j ∈ Finset.range ((2 * m + 1) / 2 + 1), rho d (2 ^ (2 * m + 1 - 2 * j)) = 0 := by
          apply Finset.sum_eq_zero
          intro j hj
          rw [Finset.mem_range] at hj
          rw [rho_two_pow hd4 _ (by omega), if_neg hd8]
        rw [hlhs, sum_neg_one_pow_odd m]; simp
  · have hp_odd : Odd p := hp.odd_of_ne_two hp2
    by_cases hpd : p ∣ d
    · have hchip : chi d p = 0 := chi_not_coprime_zero (by omega)
        (fun h => hp.ne_one (by have := Nat.dvd_gcd (dvd_refl p) hpd; rw [h.gcd_eq_one] at this; exact Nat.eq_one_of_dvd_one this))
      have hrhs' : ∑ i ∈ Finset.range (k + 1), chi d p ^ i = 1 := by
        rw [Finset.sum_range_succ', hchip, pow_zero]
        have : ∑ i ∈ Finset.range k, (0 : ℝ) ^ (i + 1) = 0 :=
          Finset.sum_eq_zero fun i _ => zero_pow (Nat.succ_ne_zero i)
        linarith
      have hlhs : ∑ j ∈ Finset.range (k / 2 + 1), rho d (p ^ (k - 2 * j)) = 1 := by
        rw [Finset.sum_range_succ]
        have hprev : ∑ j ∈ Finset.range (k / 2), rho d (p ^ (k - 2 * j)) = 0 := by
          apply Finset.sum_eq_zero
          intro j hj
          rw [Finset.mem_range] at hj
          rw [rho_odd_prime_pow hsq hd4 hp hp_odd (by omega), if_pos hpd, if_neg (by omega)]
        have hlast : rho d (p ^ (k - 2 * (k / 2))) = 1 := by
          by_cases hev : k - 2 * (k / 2) = 0
          · rw [hev, pow_zero]; exact rho_one hd4
          · have h1 : k - 2 * (k / 2) = 1 := by omega
            rw [h1, rho_odd_prime_pow hsq hd4 hp hp_odd (by omega), if_pos hpd, if_pos rfl]
        omega
      rw [hlhs, hrhs']; simp
    · have hcop_pd : Nat.Coprime p d := hp.coprime_iff_not_dvd.mpr hpd
      by_cases hjac1 : jacobiSym (p : ℤ) d = 1
      · have hchip : chi d p = 1 := by simp [chi, hjac1]
        rw [hchip]
        simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        have hnat : ∑ j ∈ Finset.range (k / 2 + 1), rho d (p ^ (k - 2 * j)) = k + 1 := by
          rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
          · rw [show (m + m) / 2 = m by omega, Finset.sum_range_succ]
            have hlast : rho d (p ^ (m + m - 2 * m)) = 1 := by
              rw [show m + m - 2 * m = 0 by omega, pow_zero]; exact rho_one hd4
            have hprev : ∑ j ∈ Finset.range m, rho d (p ^ (m + m - 2 * j)) = ∑ _j ∈ Finset.range m, 2 := by
              apply Finset.sum_congr rfl
              intro j hj
              rw [Finset.mem_range] at hj
              rw [rho_odd_prime_pow hsq hd4 hp hp_odd (by omega), if_neg hpd, if_pos hjac1]
            rw [hlast, hprev]; simp; omega
          · rw [show (2 * m + 1) / 2 = m by omega]
            have hall : ∑ j ∈ Finset.range (m + 1), rho d (p ^ (2 * m + 1 - 2 * j)) =
                ∑ _j ∈ Finset.range (m + 1), 2 := by
              apply Finset.sum_congr rfl
              intro j hj
              rw [Finset.mem_range] at hj
              rw [rho_odd_prime_pow hsq hd4 hp hp_odd (by omega), if_neg hpd, if_pos hjac1]
            rw [hall]; simp; omega
        exact_mod_cast hnat
      · have hchip : chi d p = -1 := by
          rcases chi_coprime_pm1 hcop_pd with h1 | hm1
          · exfalso; simp only [chi] at h1; exact hjac1 (by exact_mod_cast h1)
          · exact hm1
        rw [hchip]
        rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · have hlhs : ∑ j ∈ Finset.range ((m + m) / 2 + 1), rho d (p ^ (m + m - 2 * j)) = 1 := by
            rw [show (m + m) / 2 = m by omega, Finset.sum_range_succ]
            have hlast : rho d (p ^ (m + m - 2 * m)) = 1 := by
              rw [show m + m - 2 * m = 0 by omega, pow_zero]; exact rho_one hd4
            have hprev : ∑ j ∈ Finset.range m, rho d (p ^ (m + m - 2 * j)) = 0 := by
              apply Finset.sum_eq_zero
              intro j hj
              rw [Finset.mem_range] at hj
              rw [rho_odd_prime_pow hsq hd4 hp hp_odd (by omega), if_neg hpd, if_neg hjac1]
            omega
          rw [hlhs, sum_neg_one_pow_even m]; simp
        · have hlhs : ∑ j ∈ Finset.range ((2 * m + 1) / 2 + 1), rho d (p ^ (2 * m + 1 - 2 * j)) = 0 := by
            apply Finset.sum_eq_zero
            intro j hj
            rw [Finset.mem_range] at hj
            rw [rho_odd_prime_pow hsq hd4 hp hp_odd (by omega), if_neg hpd, if_neg hjac1]
          rw [hlhs, sum_neg_one_pow_odd m]; simp

lemma divisor_sum_chi_mul_coprime (d : ℕ) {a b : ℕ} (hcop : Nat.Coprime a b) :
    (∑ m ∈ (a * b).divisors, chi d m) =
      (∑ m ∈ a.divisors, chi d m) * (∑ m ∈ b.divisors, chi d m) := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  rw [Nat.divisors_mul]
  refine Finset.sum_bij (fun m _ => (Nat.gcd m a, Nat.gcd m b)) ?_ ?_ ?_ ?_
  · intro m hm
    rw [Finset.mem_mul] at hm
    rcases hm with ⟨u, hu, v, hv, rfl⟩
    rw [Finset.mem_product]
    have hcop_va : Nat.Coprime v a := hcop.symm.coprime_dvd_left (Nat.dvd_of_mem_divisors hv)
    have hcop_ub : Nat.Coprime u b := hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors hu)
    rw [Nat.Coprime.gcd_mul_right_cancel u hcop_va, Nat.gcd_eq_left (Nat.dvd_of_mem_divisors hu),
      Nat.Coprime.gcd_mul_left_cancel v hcop_ub, Nat.gcd_eq_left (Nat.dvd_of_mem_divisors hv)]
    exact ⟨hu, hv⟩
  · intro m₁ hm₁ m₂ hm₂ heq
    rw [Finset.mem_mul] at hm₁ hm₂
    simp only [Prod.mk.injEq] at heq
    have hd1 : m₁ ∣ a * b := by
      rcases hm₁ with ⟨u, hu, v, hv, rfl⟩
      exact mul_dvd_mul (Nat.dvd_of_mem_divisors hu) (Nat.dvd_of_mem_divisors hv)
    have hd2 : m₂ ∣ a * b := by
      rcases hm₂ with ⟨u, hu, v, hv, rfl⟩
      exact mul_dvd_mul (Nat.dvd_of_mem_divisors hu) (Nat.dvd_of_mem_divisors hv)
    have h1 : m₁ = Nat.gcd m₁ a * Nat.gcd m₁ b := by
      rw [← hcop.gcd_mul m₁, Nat.gcd_eq_left hd1]
    have h2 : m₂ = Nat.gcd m₂ a * Nat.gcd m₂ b := by
      rw [← hcop.gcd_mul m₂, Nat.gcd_eq_left hd2]
    rw [h1, h2, heq.1, heq.2]
  · rintro ⟨u, v⟩ huv
    rw [Finset.mem_product] at huv
    refine ⟨u * v, Finset.mem_mul.mpr ⟨u, huv.1, v, huv.2, rfl⟩, ?_⟩
    have hcop_va : Nat.Coprime v a := hcop.symm.coprime_dvd_left (Nat.dvd_of_mem_divisors huv.2)
    have hcop_ub : Nat.Coprime u b := hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors huv.1)
    ext
    · rw [Nat.Coprime.gcd_mul_right_cancel u hcop_va, Nat.gcd_eq_left (Nat.dvd_of_mem_divisors huv.1)]
    · rw [Nat.Coprime.gcd_mul_left_cancel v hcop_ub, Nat.gcd_eq_left (Nat.dvd_of_mem_divisors huv.2)]
  · intro m hm
    rw [Finset.mem_mul] at hm
    rcases hm with ⟨u, hu, v, hv, rfl⟩
    have hcop_va : Nat.Coprime v a := hcop.symm.coprime_dvd_left (Nat.dvd_of_mem_divisors hv)
    have hcop_ub : Nat.Coprime u b := hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors hu)
    rw [Nat.Coprime.gcd_mul_right_cancel u hcop_va, Nat.gcd_eq_left (Nat.dvd_of_mem_divisors hu),
      Nat.Coprime.gcd_mul_left_cancel v hcop_ub, Nat.gcd_eq_left (Nat.dvd_of_mem_divisors hv),
      chi_mul]

lemma sqConvRho_eq_divisor_sum_chi {d : ℕ} (hsq : Squarefree d) (hd4 : d % 4 = 3)
    (n : ℕ) (hn : 1 ≤ n) :
    (sqConvRho d n : ℝ) = ∑ m ∈ n.divisors, chi d m := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one =>
    have h1 : sqConvRho d 1 = 1 := by
      unfold sqConvRho
      have hset : (1 : ℕ).divisors.filter (fun g => g * g ∣ 1) = {1} := by decide
      rw [hset, Finset.sum_singleton, show 1 / (1 * 1) = 1 by rfl, rho_one hd4]
    rw [h1]; simp [chi_one]
  | prime_pow p k hp hk =>
    exact sqConvRho_prime_pow hsq hd4 hp
  | coprime a b ha hb hcop iha ihb =>
    rw [sqConvRho_mul_coprime hd4 (by omega) (by omega) hcop, Nat.cast_mul,
      iha (by omega), ihb (by omega), divisor_sum_chi_mul_coprime d hcop]

lemma sum_allReps_eq_two_mul_divisor_sum_chi {d : ℕ} (hd3 : 3 < d) (hsq : Squarefree d)
    (hd4 : d % 4 = 3) {n : ℕ} (hn : 1 ≤ n) :
    (∑ f ∈ ReducedFormSet d, ((allReps f n).card : ℝ)) = 2 * ∑ m ∈ n.divisors, chi d m := by
  have hnat := sum_allReps_eq_two_mul_sqConvRho hd3 hsq hd4 hn
  have hreal : (∑ f ∈ ReducedFormSet d, ((allReps f n).card : ℝ)) = 2 * (sqConvRho d n : ℝ) := by
    exact_mod_cast hnat
  rw [hreal, sqConvRho_eq_divisor_sum_chi hsq hd4 n hn]

/-! ### Section 3: Lattice point count in an ellipse and Dirichlet's class number formula -/

lemma integral_sqrt_one_sub_sq :
    ∫ t in (0 : ℝ)..1, Real.sqrt (1 - t ^ 2) = Real.pi / 4 := by
  let F : ℝ → ℝ := fun t => (t * Real.sqrt (1 - t ^ 2) + Real.arcsin t) / 2
  have hcont : ContinuousOn F (Set.Icc 0 1) := by
    apply Continuous.continuousOn
    fun_prop
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F (Real.sqrt (1 - t ^ 2)) t := by
    intro t ht
    have h1t : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hsq_pos : 0 < Real.sqrt (1 - t ^ 2) := Real.sqrt_pos.mpr h1t
    have hinner : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-2 * t) t := by
      have h1 : HasDerivAt (fun x : ℝ => (1 : ℝ)) 0 t := hasDerivAt_const t (1 : ℝ)
      have h2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t ^ (2 - 1)) t := hasDerivAt_pow 2 t
      convert h1.sub h2 using 1
      ring
    have hsqrt : HasDerivAt (fun x : ℝ => Real.sqrt (1 - x ^ 2))
        ((-2 * t) / (2 * Real.sqrt (1 - t ^ 2))) t :=
      hinner.sqrt h1t.ne'
    have hprod : HasDerivAt (fun x : ℝ => x * Real.sqrt (1 - x ^ 2))
        (1 * Real.sqrt (1 - t ^ 2) + t * ((-2 * t) / (2 * Real.sqrt (1 - t ^ 2)))) t :=
      (hasDerivAt_id t).mul hsqrt
    have harcsin : HasDerivAt Real.arcsin (1 / Real.sqrt (1 - t ^ 2)) t :=
      Real.hasDerivAt_arcsin (by linarith [ht.1]) (by linarith [ht.2])
    have hsum := (hprod.add harcsin).div_const 2
    convert hsum using 1
    have hsq2 : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt h1t.le
    field_simp [hsq_pos.ne']
    nlinarith [hsq2]
  have hint : IntervalIntegrable (fun t : ℝ => Real.sqrt (1 - t ^ 2)) MeasureTheory.volume 0 1 :=
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num) hcont hderiv hint]
  simp [F, Real.arcsin_one, Real.arcsin_zero]
  ring

lemma card_int_Icc_real (L R : ℝ) (hLR : L ≤ R) :
    |(((Finset.Icc ⌈L⌉ ⌊R⌋).card : ℕ) : ℝ) - (R - L)| ≤ 1 := by
  have hcard : ((Finset.Icc ⌈L⌉ ⌊R⌋).card : ℕ) = (⌊R⌋ + 1 - ⌈L⌉).toNat := Int.card_Icc ⌈L⌉ ⌊R⌋
  by_cases hle : ⌈L⌉ ≤ ⌊R⌋
  · have hcast : (((Finset.Icc ⌈L⌉ ⌊R⌋).card : ℕ) : ℝ) = (⌊R⌋ : ℝ) + 1 - (⌈L⌉ : ℝ) := by
      rw [hcard]
      have hnn : 0 ≤ ⌊R⌋ + 1 - ⌈L⌉ := by omega
      have h1 : ((⌊R⌋ + 1 - ⌈L⌉).toNat : ℤ) = ⌊R⌋ + 1 - ⌈L⌉ := Int.toNat_of_nonneg hnn
      exact_mod_cast h1
    rw [hcast]
    have h1 := Int.floor_le R
    have h2 := Int.lt_floor_add_one R
    have h3 := Int.le_ceil L
    have h4 := Int.ceil_lt_add_one L
    rw [abs_le]
    constructor <;> linarith
  · have hlt : ⌊R⌋ < ⌈L⌉ := by omega
    have hcard0 : (Finset.Icc ⌈L⌉ ⌊R⌋).card = 0 := by
      rw [Finset.card_eq_zero, Finset.Icc_eq_empty (by omega)]
    rw [hcard0, Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg (by linarith)]
    have h1 : (⌊R⌋ : ℝ) + 1 ≤ (⌈L⌉ : ℝ) := by exact_mod_cast (by omega : ⌊R⌋ + 1 ≤ ⌈L⌉)
    have h2 := Int.lt_floor_add_one R
    have h3 := Int.ceil_lt_add_one L
    linarith

lemma riemann_sum_sqrt_bounds (H : ℝ) (hH : 1 ≤ H) :
    Real.pi / 4 - 1 / H ≤
      (1 / H) * ∑ y ∈ Finset.Icc 1 ⌊H⌋₊, Real.sqrt (1 - ((y : ℝ) / H) ^ 2) ∧
    (1 / H) * ∑ y ∈ Finset.Icc 1 ⌊H⌋₊, Real.sqrt (1 - ((y : ℝ) / H) ^ 2) ≤
      Real.pi / 4 := by
  have hH_pos : 0 < H := by linarith
  let M : ℕ := ⌊H⌋₊
  have hM_le : (M : ℝ) ≤ H := Nat.floor_le hH_pos.le
  have hH_lt : H < (M : ℝ) + 1 := Nat.lt_floor_add_one H
  have hg_anti : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 →
      Real.sqrt (1 - y ^ 2) ≤ Real.sqrt (1 - x ^ 2) := by
    intro x y hx hxy hy
    apply Real.sqrt_le_sqrt
    nlinarith
  have hg_cont : Continuous (fun t : ℝ => Real.sqrt (1 - t ^ 2)) := by fun_prop
  -- Compare each step with integral over [(y-1)/H, y/H]
  have hstep_upper : ∀ y ∈ Finset.Icc 1 M,
      (1 / H) * Real.sqrt (1 - ((y : ℝ) / H) ^ 2) ≤
        ∫ t in (((y - 1 : ℕ) : ℝ) / H)..((y : ℝ) / H), Real.sqrt (1 - t ^ 2) := by
    intro y hy
    rw [Finset.mem_Icc] at hy
    have hle : (((y - 1 : ℕ) : ℝ) / H) ≤ (y : ℝ) / H := by
      apply div_le_div_of_nonneg_right _ hH_pos.le
      exact_mod_cast (by omega : y - 1 ≤ y)
    have hlen : (y : ℝ) / H - ((y - 1 : ℕ) : ℝ) / H = 1 / H := by
      have hy1 : ((y - 1 : ℕ) : ℝ) = (y : ℝ) - 1 := by
        rw [Nat.cast_sub hy.1, Nat.cast_one]
      rw [hy1]; ring
    calc (1 / H) * Real.sqrt (1 - ((y : ℝ) / H) ^ 2)
        = ∫ _t in (((y - 1 : ℕ) : ℝ) / H)..((y : ℝ) / H), Real.sqrt (1 - ((y : ℝ) / H) ^ 2) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, hlen]
      _ ≤ ∫ t in (((y - 1 : ℕ) : ℝ) / H)..((y : ℝ) / H), Real.sqrt (1 - t ^ 2) := by
          apply intervalIntegral.integral_mono_on hle
            intervalIntegrable_const
            (hg_cont.intervalIntegrable _ _)
          intro t ht
          have ht0 : 0 ≤ t := le_trans (by positivity) ht.1
          have hyH : (y : ℝ) / H ≤ 1 := by
            rw [div_le_one hH_pos]
            exact le_trans (by exact_mod_cast hy.2) hM_le
          exact hg_anti t ((y : ℝ) / H) ht0 ht.2 hyH
  have hsum_int_upper : ∀ k : ℕ,
      ∑ y ∈ Finset.Icc 1 k, ∫ t in (((y - 1 : ℕ) : ℝ) / H)..((y : ℝ) / H), Real.sqrt (1 - t ^ 2) =
        ∫ t in (0 : ℝ)..((k : ℝ) / H), Real.sqrt (1 - t ^ 2) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ih, add_comm]
      simpa using intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable (0 : ℝ) ((k : ℝ) / H))
        (hg_cont.intervalIntegrable ((k : ℝ) / H) (((k + 1 : ℕ) : ℝ) / H))
  constructor
  · -- Lower bound: compare integral over [(y-1)/H, y/H] with (1/H) * f((y-1)/H)
    have hstep_lower : ∀ y ∈ Finset.Icc 1 M,
        ∫ t in (((y - 1 : ℕ) : ℝ) / H)..((y : ℝ) / H), Real.sqrt (1 - t ^ 2) ≤
          (1 / H) * Real.sqrt (1 - (((y - 1 : ℕ) : ℝ) / H) ^ 2) := by
      intro y hy
      rw [Finset.mem_Icc] at hy
      have hle : (((y - 1 : ℕ) : ℝ) / H) ≤ (y : ℝ) / H := by
        apply div_le_div_of_nonneg_right _ hH_pos.le
        exact_mod_cast (by omega : y - 1 ≤ y)
      have hlen : (y : ℝ) / H - ((y - 1 : ℕ) : ℝ) / H = 1 / H := by
        have hy1 : ((y - 1 : ℕ) : ℝ) = (y : ℝ) - 1 := by
          rw [Nat.cast_sub hy.1, Nat.cast_one]
        rw [hy1]; ring
      calc ∫ t in (((y - 1 : ℕ) : ℝ) / H)..((y : ℝ) / H), Real.sqrt (1 - t ^ 2)
          ≤ ∫ _t in (((y - 1 : ℕ) : ℝ) / H)..((y : ℝ) / H), Real.sqrt (1 - (((y - 1 : ℕ) : ℝ) / H) ^ 2) := by
            apply intervalIntegral.integral_mono_on hle
              (hg_cont.intervalIntegrable _ _)
              intervalIntegrable_const
            intro t ht
            have ht1 : t ≤ 1 := le_trans ht.2 (by
              rw [div_le_one hH_pos]; exact le_trans (by exact_mod_cast hy.2) hM_le)
            exact hg_anti (((y - 1 : ℕ) : ℝ) / H) t (by positivity) ht.1 ht1
        _ = (1 / H) * Real.sqrt (1 - (((y - 1 : ℕ) : ℝ) / H) ^ 2) := by
            rw [intervalIntegral.integral_const, smul_eq_mul, hlen]
    have htail_int : ∫ t in ((M : ℝ) / H)..(1 : ℝ), Real.sqrt (1 - t ^ 2) ≤
        (1 - (M : ℝ) / H) * Real.sqrt (1 - ((M : ℝ) / H) ^ 2) := by
      have hle : (M : ℝ) / H ≤ 1 := (div_le_one hH_pos).mpr hM_le
      calc ∫ t in ((M : ℝ) / H)..(1 : ℝ), Real.sqrt (1 - t ^ 2)
          ≤ ∫ _t in ((M : ℝ) / H)..(1 : ℝ), Real.sqrt (1 - ((M : ℝ) / H) ^ 2) := by
            apply intervalIntegral.integral_mono_on hle
              (hg_cont.intervalIntegrable _ _)
              intervalIntegrable_const
            intro t ht
            exact hg_anti ((M : ℝ) / H) t (by positivity) ht.1 ht.2
        _ = (1 - (M : ℝ) / H) * Real.sqrt (1 - ((M : ℝ) / H) ^ 2) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]
    have htail_le : (1 - (M : ℝ) / H) * Real.sqrt (1 - ((M : ℝ) / H) ^ 2) ≤
        (1 / H) * Real.sqrt (1 - ((M : ℝ) / H) ^ 2) := by
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      have : 1 - (M : ℝ) / H = (H - (M : ℝ)) / H := by field_simp [hH_pos.ne']
      rw [this]
      exact div_le_div_of_nonneg_right (by linarith) hH_pos.le
    have hpi : Real.pi / 4 =
        (∫ t in (0 : ℝ)..((M : ℝ) / H), Real.sqrt (1 - t ^ 2)) +
        (∫ t in ((M : ℝ) / H)..(1 : ℝ), Real.sqrt (1 - t ^ 2)) := by
      rw [← integral_sqrt_one_sub_sq]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable 0 ((M : ℝ) / H))
        (hg_cont.intervalIntegrable ((M : ℝ) / H) 1)).symm
    have hsum_shift :
        (∑ y ∈ Finset.Icc 1 M, Real.sqrt (1 - (((y - 1 : ℕ) : ℝ) / H) ^ 2)) +
          Real.sqrt (1 - ((M : ℝ) / H) ^ 2) =
        1 + ∑ y ∈ Finset.Icc 1 M, Real.sqrt (1 - ((y : ℝ) / H) ^ 2) := by
      have h1 : ∑ y ∈ Finset.Icc 1 M, Real.sqrt (1 - (((y - 1 : ℕ) : ℝ) / H) ^ 2) =
          ∑ j ∈ Finset.range M, Real.sqrt (1 - ((j : ℝ) / H) ^ 2) := by
        refine Finset.sum_bij (fun y _ => y - 1) ?_ ?_ ?_ ?_
        · intro y hy; rw [Finset.mem_Icc] at hy; rw [Finset.mem_range]; omega
        · intro y₁ hy₁ y₂ hy₂ heq; rw [Finset.mem_Icc] at hy₁ hy₂; omega
        · intro j hj; rw [Finset.mem_range] at hj
          exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro _ _; rfl
      have h2 : ∑ y ∈ Finset.Icc 1 M, Real.sqrt (1 - ((y : ℝ) / H) ^ 2) =
          ∑ j ∈ Finset.range M, Real.sqrt (1 - (((j + 1 : ℕ) : ℝ) / H) ^ 2) := by
        refine Finset.sum_bij (fun y _ => y - 1) ?_ ?_ ?_ ?_
        · intro y hy; rw [Finset.mem_Icc] at hy; rw [Finset.mem_range]; omega
        · intro y₁ hy₁ y₂ hy₂ heq; rw [Finset.mem_Icc] at hy₁ hy₂; omega
        · intro j hj; rw [Finset.mem_range] at hj
          exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro y hy; rw [Finset.mem_Icc] at hy; rw [Nat.sub_add_cancel hy.1]
      rw [h1, h2, ← Finset.sum_range_succ, Finset.sum_range_succ']
      simp [add_comm]
    have hsum_le := Finset.sum_le_sum hstep_lower
    rw [hsum_int_upper M, ← Finset.mul_sum] at hsum_le
    have hcomb : Real.pi / 4 ≤
        (1 / H) * ((∑ y ∈ Finset.Icc 1 M, Real.sqrt (1 - (((y - 1 : ℕ) : ℝ) / H) ^ 2)) +
          Real.sqrt (1 - ((M : ℝ) / H) ^ 2)) := by
      linarith
    rw [hsum_shift] at hcomb
    linarith
  · -- Upper bound
    have hsum_le := Finset.sum_le_sum hstep_upper
    rw [← Finset.mul_sum, hsum_int_upper M] at hsum_le
    have hrem_nn : 0 ≤ ∫ t in ((M : ℝ) / H)..(1 : ℝ), Real.sqrt (1 - t ^ 2) :=
      intervalIntegral.integral_nonneg ((div_le_one hH_pos).mpr hM_le) (fun t _ => Real.sqrt_nonneg _)
    have hpi : Real.pi / 4 =
        (∫ t in (0 : ℝ)..((M : ℝ) / H), Real.sqrt (1 - t ^ 2)) +
        (∫ t in ((M : ℝ) / H)..(1 : ℝ), Real.sqrt (1 - t ^ 2)) := by
      rw [← integral_sqrt_one_sub_sq]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable 0 ((M : ℝ) / H))
        (hg_cont.intervalIntegrable ((M : ℝ) / H) 1)).symm
    linarith

lemma tendsto_sum_allReps_div {d : ℕ} (hd_pos : 0 < d) {f : ℤ × ℤ × ℤ} (hf : IsReduced d f) :
    Tendsto (fun X : ℕ => (∑ n ∈ Finset.Icc 1 X, ((allReps f n).card : ℝ)) / (X : ℝ))
      atTop (nhds (2 * Real.pi / Real.sqrt (d : ℝ))) := by
  rcases f with ⟨a, b, c⟩
  have ha_pos : 0 < a := hf.1
  have hdisc : b ^ 2 - 4 * a * c = -(d : ℤ) := hf.2.1
  have ha_real : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_pos
  have hd_real : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have hsqd_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_real
  -- For any X ≥ d, bound |(∑_{n=1}^X (allReps f n).card) / X - 2π/√d| ≤ C / √X
  have hbound : ∀ X : ℕ, d ≤ X →
      |(∑ n ∈ Finset.Icc 1 X, ((allReps (a, b, c) n).card : ℝ)) / (X : ℝ) -
        2 * Real.pi / Real.sqrt (d : ℝ)| ≤
      (2 * Real.sqrt (4 * (a : ℝ) / (d : ℝ)) + 2 / Real.sqrt (a : ℝ) + 6) /
        Real.sqrt (X : ℝ) := by
    intro X hXd
    have hX_pos : 0 < X := by omega
    have hX_real : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX_pos
    have hsqX_pos : 0 < Real.sqrt (X : ℝ) := Real.sqrt_pos.mpr hX_real
    let H : ℝ := Real.sqrt (4 * (a : ℝ) * (X : ℝ) / (d : ℝ))
    have hH_ge1 : 1 ≤ H := by
      dsimp only [H]
      rw [Real.le_sqrt zero_le_one (by positivity)]
      rw [one_pow, le_div_iff₀ hd_real, one_mul]
      have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_pos
      have hXd' : (d : ℝ) ≤ (X : ℝ) := by exact_mod_cast hXd
      nlinarith
    have hH_pos : 0 < H := by linarith
    have hH_sq : H ^ 2 = 4 * (a : ℝ) * (X : ℝ) / (d : ℝ) := Real.sq_sqrt (by positivity)
    let M : ℕ := ⌊H⌋₊
    -- Count all (x, y) ∈ ℤ² with 0 ≤ evalForm (a, b, c) x y ≤ X (note evalForm x y = 0 ↔ x = 0 ∧ y = 0)
    have heval_zero : ∀ x y : ℤ, evalForm (a, b, c) x y = 0 ↔ x = 0 ∧ y = 0 := by
      intro x y
      constructor
      · intro h0
        by_contra hne
        have hxy : x ≠ 0 ∨ y ≠ 0 := by tauto
        have := evalForm_reduced_ge_a hf hxy
        omega
      · rintro ⟨rfl, rfl⟩; simp [evalForm]
    have heval_eq : ∀ x y : ℤ,
        4 * (a : ℝ) * (evalForm (a, b, c) x y : ℝ) =
          (2 * (a : ℝ) * (x : ℝ) + (b : ℝ) * (y : ℝ)) ^ 2 + (d : ℝ) * (y : ℝ) ^ 2 := by
      intro x y
      have hdisc_r : (b : ℝ) ^ 2 - 4 * (a : ℝ) * (c : ℝ) = -(d : ℝ) := by exact_mod_cast hdisc
      simp only [evalForm]; push_cast; nlinarith
    -- For each y ∈ [-M, M], the x's with evalForm (a,b,c) x y ≤ X are precisely Icc ⌈L y⌉ ⌊R y⌋
    let L : ℤ → ℝ := fun y =>
      (-(b : ℝ) * (y : ℝ) - Real.sqrt (4 * (a : ℝ) * (X : ℝ) - (d : ℝ) * (y : ℝ) ^ 2)) / (2 * (a : ℝ))
    let R : ℤ → ℝ := fun y =>
      (-(b : ℝ) * (y : ℝ) + Real.sqrt (4 * (a : ℝ) * (X : ℝ) - (d : ℝ) * (y : ℝ) ^ 2)) / (2 * (a : ℝ))
    have hy_rad_nn : ∀ y : ℤ, |y| ≤ (M : ℤ) → 0 ≤ 4 * (a : ℝ) * (X : ℝ) - (d : ℝ) * (y : ℝ) ^ 2 := by
      intro y hy
      have hy_r : |(y : ℝ)| ≤ H := by
        have h1 : |(y : ℝ)| ≤ (M : ℝ) := by exact_mod_cast hy
        exact h1.trans (Nat.floor_le hH_pos.le)
      have hy2 : (y : ℝ) ^ 2 ≤ H ^ 2 := by
        rw [← sq_abs (y : ℝ)]
        exact pow_le_pow_left₀ (abs_nonneg _) hy_r 2
      rw [hH_sq] at hy2
      have := (le_div_iff₀ hd_real).mp hy2
      linarith
    have hx_iff : ∀ y : ℤ, |y| ≤ (M : ℤ) → ∀ x : ℤ,
        evalForm (a, b, c) x y ≤ (X : ℤ) ↔ x ∈ Finset.Icc ⌈L y⌉ ⌊R y⌋ := by
      intro y hy x
      have hrad := hy_rad_nn y hy
      rw [Finset.mem_Icc, Int.ceil_le, Int.le_floor]
      have hiff1 : evalForm (a, b, c) x y ≤ (X : ℤ) ↔
          (2 * (a : ℝ) * (x : ℝ) + (b : ℝ) * (y : ℝ)) ^ 2 ≤
            4 * (a : ℝ) * (X : ℝ) - (d : ℝ) * (y : ℝ) ^ 2 := by
        constructor
        · intro h
          have hr : (evalForm (a, b, c) x y : ℝ) ≤ (X : ℝ) := by exact_mod_cast h
          have h4a : 4 * (a : ℝ) * (evalForm (a, b, c) x y : ℝ) ≤ 4 * (a : ℝ) * (X : ℝ) := by
            nlinarith
          linarith [heval_eq x y]
        · intro h
          have hr : (evalForm (a, b, c) x y : ℝ) ≤ (X : ℝ) := by nlinarith [heval_eq x y]
          exact_mod_cast hr
      rw [hiff1, ← Real.sq_sqrt hrad, sq_le_sq, abs_of_nonneg (Real.sqrt_nonneg _), abs_le]
      dsimp only [L, R]
      have h2a : (0 : ℝ) < 2 * (a : ℝ) := by positivity
      rw [div_le_iff₀ h2a, le_div_iff₀ h2a]
      constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    -- Total count of nonzero lattice points in ellipse equals (∑_{y ∈ Icc (-M) M} (Icc ⌈L y⌉ ⌊R y⌋).card) - 1
    have htotal : (∑ n ∈ Finset.Icc 1 X, (allReps (a, b, c) n).card) + 1 =
        ∑ y ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (Finset.Icc ⌈L y⌉ ⌊R y⌋).card := by
      let S_lhs : Finset (ℤ × ℤ) :=
        insert (0, 0) ((Finset.Icc 1 X).biUnion (fun n => allReps (a, b, c) n))
      let S_rhs : Finset (ℤ × ℤ) :=
        (Finset.Icc (-(M : ℤ)) (M : ℤ)).sigma (fun y => Finset.Icc ⌈L y⌉ ⌊R y⌋) |>.map
          ⟨fun p => (p.2, p.1), fun ⟨y₁, x₁⟩ ⟨y₂, x₂⟩ h => by
            simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl⟩
      have h0_nmem : (0, 0) ∉ (Finset.Icc 1 X).biUnion (fun n => allReps (a, b, c) n) := by
        simp only [Finset.mem_biUnion, Finset.mem_Icc, not_exists, not_and]
        intro n hn hmem
        have hval := (mem_allReps_iff hf (0, 0)).mp hmem
        simp [evalForm] at hval; omega
      have hdisj : Set.PairwiseDisjoint (↑(Finset.Icc 1 X) : Set ℕ) (fun n => allReps (a, b, c) n) := by
        intro n₁ _ n₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro xy h1 h2
        have v1 := (mem_allReps_iff hf xy).mp h1
        have v2 := (mem_allReps_iff hf xy).mp h2
        exact hne (by omega)
      have hcard_lhs : S_lhs.card = (∑ n ∈ Finset.Icc 1 X, (allReps (a, b, c) n).card) + 1 := by
        dsimp only [S_lhs]
        rw [Finset.card_insert_of_notMem h0_nmem, Finset.card_biUnion hdisj, add_comm]
      have hcard_rhs : S_rhs.card =
          ∑ y ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (Finset.Icc ⌈L y⌉ ⌊R y⌋).card := by
        dsimp only [S_rhs]
        rw [Finset.card_map, Finset.card_sigma]
      rw [← hcard_lhs, ← hcard_rhs]
      congr 1
      ext ⟨x, y⟩
      simp only [S_lhs, S_rhs, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_Icc,
        Finset.mem_map, Finset.mem_sigma, Prod.mk.injEq]
      constructor
      · intro h
        have hleX : evalForm (a, b, c) x y ≤ (X : ℤ) := by
          rcases h with ⟨rfl, rfl⟩ | ⟨n, ⟨_, hnX⟩, hmem⟩
          · simp [evalForm]
          · have hval := (mem_allReps_iff hf (x, y)).mp hmem
            dsimp only at hval
            omega
        have hy_le : |y| ≤ (M : ℤ) := by
          have hr : (d : ℝ) * (y : ℝ) ^ 2 ≤ 4 * (a : ℝ) * (X : ℝ) := by
            have h1 : (evalForm (a, b, c) x y : ℝ) ≤ (X : ℝ) := by exact_mod_cast hleX
            nlinarith [heval_eq x y, sq_nonneg (2 * (a : ℝ) * (x : ℝ) + (b : ℝ) * (y : ℝ))]
          have hy2 : (y : ℝ) ^ 2 ≤ H ^ 2 := by
            rw [hH_sq, le_div_iff₀ hd_real]; linarith
          have hyH : |(y : ℝ)| ≤ H := by
            rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_iff.mpr ⟨hH_pos.le, hy2⟩
          have hy_nat : y.natAbs ≤ M := Nat.le_floor (by
            have hcast : ((y.natAbs : ℕ) : ℝ) = |(y : ℝ)| := by
              rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
            rw [hcast]; exact hyH)
          have h1 : (y.natAbs : ℤ) ≤ (M : ℤ) := by exact_mod_cast hy_nat
          simpa using h1
        refine ⟨⟨y, x⟩, ⟨abs_le.mp hy_le, Finset.mem_Icc.mp ((hx_iff y hy_le x).mp hleX)⟩, rfl⟩
      · rintro ⟨⟨y', x'⟩, ⟨hy_icc, hx_icc⟩, hEq⟩
        have hx' : x' = x := congrArg Prod.fst hEq
        have hy' : y' = y := congrArg Prod.snd hEq
        subst hx'; subst hy'
        have hy_le : |y'| ≤ (M : ℤ) := abs_le.mpr hy_icc
        have hleX : evalForm (a, b, c) x' y' ≤ (X : ℤ) :=
          (hx_iff y' hy_le x').mpr (Finset.mem_Icc.mpr hx_icc)
        by_cases h0 : x' = 0 ∧ y' = 0
        · left; exact h0
        · right
          have hpos : 0 < evalForm (a, b, c) x' y' := by
            have hxy : x' ≠ 0 ∨ y' ≠ 0 := by tauto
            have := evalForm_reduced_ge_a hf hxy
            omega
          refine ⟨(evalForm (a, b, c) x' y').toNat, ⟨by omega, by omega⟩, ?_⟩
          rw [mem_allReps_iff hf]
          exact (Int.toNat_of_nonneg hpos.le).symm
    -- Approximate each slice length R y - L y = √(4aX - d y^2) / a = (√d / a) * H * √(1 - (y/H)^2)
    have hslice_diff : |∑ y ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          ((((Finset.Icc ⌈L y⌉ ⌊R y⌋).card : ℕ) : ℝ) - (R y - L y))| ≤ 2 * H + 1 := by
      calc _ ≤ ∑ y ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
              |(((Finset.Icc ⌈L y⌉ ⌊R y⌋).card : ℕ) : ℝ) - (R y - L y)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _y ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (1 : ℝ) := by
            apply Finset.sum_le_sum
            intro y hy
            have hrad := hy_rad_nn y (abs_le.mpr (Finset.mem_Icc.mp hy))
            have hLR : L y ≤ R y := by
              dsimp only [L, R]
              apply div_le_div_of_nonneg_right _ (by positivity)
              linarith [Real.sqrt_nonneg (4 * (a : ℝ) * (X : ℝ) - (d : ℝ) * (y : ℝ) ^ 2)]
            exact card_int_Icc_real (L y) (R y) hLR
        _ = ((Finset.Icc (-(M : ℤ)) (M : ℤ)).card : ℝ) := by simp
        _ ≤ 2 * H + 1 := by
            rw [Int.card_Icc]
            have hnn : 0 ≤ (M : ℤ) + 1 - -(M : ℤ) := by omega
            have hcast : (((((M : ℤ) + 1 - -(M : ℤ)).toNat : ℕ) : ℝ)) = 2 * (M : ℝ) + 1 := by
              have h1 : (((M : ℤ) + 1 - -(M : ℤ)).toNat : ℤ) = 2 * (M : ℤ) + 1 := by omega
              exact_mod_cast h1
            rw [hcast]
            linarith [Nat.floor_le hH_pos.le]
    have hRL_eq : ∀ y : ℤ, |y| ≤ (M : ℤ) →
        R y - L y = (4 * (X : ℝ) / Real.sqrt (d : ℝ)) * (1 / H) * Real.sqrt (1 - ((y : ℝ) / H) ^ 2) := by
      intro y hy
      have hRL : R y - L y = Real.sqrt (4 * (a : ℝ) * (X : ℝ) - (d : ℝ) * (y : ℝ) ^ 2) / (a : ℝ) := by
        dsimp only [L, R]; ring
      rw [hRL]
      have hdH2 : (d : ℝ) * H ^ 2 = 4 * (a : ℝ) * (X : ℝ) := by
        rw [hH_sq]; field_simp [hd_real.ne']
      have hfac : 4 * (a : ℝ) * (X : ℝ) - (d : ℝ) * (y : ℝ) ^ 2 =
          (d : ℝ) * H ^ 2 * (1 - ((y : ℝ) / H) ^ 2) := by
        rw [← hdH2]; field_simp [hH_pos.ne']
      rw [hfac, Real.sqrt_mul (by positivity), Real.sqrt_mul hd_real.le, Real.sqrt_sq hH_pos.le]
      have hcoeff : Real.sqrt (d : ℝ) * H / (a : ℝ) = (4 * (X : ℝ) / Real.sqrt (d : ℝ)) * (1 / H) := by
        have hsqd2 : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt hd_real.le
        field_simp [ha_real.ne', hsqd_pos.ne', hH_pos.ne']
        nlinarith [hdH2, hsqd2]
      calc Real.sqrt (d : ℝ) * H * Real.sqrt (1 - ((y : ℝ) / H) ^ 2) / (a : ℝ)
          = (Real.sqrt (d : ℝ) * H / (a : ℝ)) * Real.sqrt (1 - ((y : ℝ) / H) ^ 2) := by ring
        _ = (4 * (X : ℝ) / Real.sqrt (d : ℝ)) * (1 / H) * Real.sqrt (1 - ((y : ℝ) / H) ^ 2) := by
            rw [hcoeff]
    -- Split ∑_{y = -M}^M (R y - L y) into y = 0 and twice y ∈ 1..M
    have hsum_RL : ∑ y ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (R y - L y) =
        (R 0 - L 0) + 2 * ∑ y ∈ Finset.Icc 1 M, (R (y : ℤ) - L (y : ℤ)) := by
      have heven : ∀ y : ℤ, R (-y) - L (-y) = R y - L y := by
        intro y; dsimp only [L, R]; simp; ring
      have hsplit1 : Finset.Icc (-(M : ℤ)) (M : ℤ) =
          insert 0 (Finset.Ico (-(M : ℤ)) 0 ∪ Finset.Ioc 0 (M : ℤ)) := by
        ext y; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union,
          Finset.mem_Ico, Finset.mem_Ioc]; omega
      have h0_not : (0 : ℤ) ∉ Finset.Ico (-(M : ℤ)) 0 ∪ Finset.Ioc 0 (M : ℤ) := by
        simp
      have hdisj_pm : Disjoint (Finset.Ico (-(M : ℤ)) 0) (Finset.Ioc 0 (M : ℤ)) := by
        rw [Finset.disjoint_left]; intro y h1 h2; simp at h1 h2; omega
      rw [hsplit1, Finset.sum_insert h0_not, Finset.sum_union hdisj_pm]
      have hneg_eq : ∑ y ∈ Finset.Ico (-(M : ℤ)) 0, (R y - L y) =
          ∑ y ∈ Finset.Ioc 0 (M : ℤ), (R y - L y) := by
        refine Finset.sum_bij (fun y _ => -y) ?_ ?_ ?_ ?_
        · intro y hy; rw [Finset.mem_Ico] at hy; rw [Finset.mem_Ioc]; omega
        · intro y₁ _ y₂ _ heq; omega
        · intro y hy; rw [Finset.mem_Ioc] at hy
          exact ⟨-y, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro y _; exact (heven y).symm
      have hpos_eq : ∑ y ∈ Finset.Ioc 0 (M : ℤ), (R y - L y) =
          ∑ y ∈ Finset.Icc 1 M, (R (y : ℤ) - L (y : ℤ)) := by
        refine Finset.sum_bij (fun y _ => y.toNat) ?_ ?_ ?_ ?_
        · intro y hy; rw [Finset.mem_Ioc] at hy; rw [Finset.mem_Icc]; omega
        · intro y₁ hy₁ y₂ hy₂ heq; rw [Finset.mem_Ioc] at hy₁ hy₂; omega
        · intro y hy; rw [Finset.mem_Icc] at hy
          exact ⟨(y : ℤ), Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by simp⟩
        · intro y hy; rw [Finset.mem_Ioc] at hy
          rw [Int.toNat_of_nonneg (by omega)]
      rw [hneg_eq, hpos_eq]; ring
    have hR0 : R 0 - L 0 = Real.sqrt (4 * (a : ℝ) * (X : ℝ)) / (a : ℝ) := by
      dsimp only [L, R]; simp; ring
    have hR0_le : R 0 - L 0 ≤ 2 * Real.sqrt (X : ℝ) / Real.sqrt (a : ℝ) := by
      rw [hR0, Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      have hsqa : Real.sqrt (a : ℝ) * Real.sqrt (a : ℝ) = (a : ℝ) := Real.mul_self_sqrt ha_real.le
      have hsqa_pos : 0 < Real.sqrt (a : ℝ) := Real.sqrt_pos.mpr ha_real
      rw [div_le_div_iff₀ ha_real hsqa_pos]
      nlinarith [hsqa]
    -- Apply Riemann sum bounds
    have hriem := riemann_sum_sqrt_bounds H hH_ge1
    have hpos_sum_eq : (2 * ∑ y ∈ Finset.Icc 1 M, (R (y : ℤ) - L (y : ℤ))) / (X : ℝ) =
        (8 / Real.sqrt (d : ℝ)) *
          ((1 / H) * ∑ y ∈ Finset.Icc 1 M, Real.sqrt (1 - ((y : ℝ) / H) ^ 2)) := by
      have hcongr : ∑ y ∈ Finset.Icc 1 M, (R (y : ℤ) - L (y : ℤ)) =
          ∑ y ∈ Finset.Icc 1 M,
            (4 * (X : ℝ) / Real.sqrt (d : ℝ)) * (1 / H) * Real.sqrt (1 - ((y : ℝ) / H) ^ 2) := by
        apply Finset.sum_congr rfl
        intro y hy
        rw [Finset.mem_Icc] at hy
        exact hRL_eq (y : ℤ) (by rw [abs_of_nonneg (by omega)]; exact_mod_cast hy.2)
      rw [hcongr, ← Finset.mul_sum]
      field_simp [hX_real.ne', hsqd_pos.ne', hH_pos.ne']
      ring
    have hriem_err : |(2 * ∑ y ∈ Finset.Icc 1 M, (R (y : ℤ) - L (y : ℤ))) / (X : ℝ) -
        2 * Real.pi / Real.sqrt (d : ℝ)| ≤ 8 / (Real.sqrt (d : ℝ) * H) := by
      rw [hpos_sum_eq]
      have h1 : (8 / Real.sqrt (d : ℝ)) * (Real.pi / 4) = 2 * Real.pi / Real.sqrt (d : ℝ) := by ring
      have hlo : (8 / Real.sqrt (d : ℝ)) * (Real.pi / 4 - 1 / H) ≤
          (8 / Real.sqrt (d : ℝ)) * ((1 / H) * ∑ y ∈ Finset.Icc 1 M, Real.sqrt (1 - ((y : ℝ) / H) ^ 2)) :=
        mul_le_mul_of_nonneg_left hriem.1 (by positivity)
      have hhi : (8 / Real.sqrt (d : ℝ)) * ((1 / H) * ∑ y ∈ Finset.Icc 1 M, Real.sqrt (1 - ((y : ℝ) / H) ^ 2)) ≤
          (8 / Real.sqrt (d : ℝ)) * (Real.pi / 4) :=
        mul_le_mul_of_nonneg_left hriem.2 (by positivity)
      have hdiv_eq : (8 / Real.sqrt (d : ℝ)) * (1 / H) = 8 / (Real.sqrt (d : ℝ) * H) := by ring
      rw [abs_le]
      constructor <;> linarith
    -- Combine all error terms and bound via √X
    have htotal_r : (∑ n ∈ Finset.Icc 1 X, ((allReps (a, b, c) n).card : ℝ)) =
        (∑ y ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (((Finset.Icc ⌈L y⌉ ⌊R y⌋).card : ℕ) : ℝ)) - 1 := by
      have h1 : (∑ n ∈ Finset.Icc 1 X, ((allReps (a, b, c) n).card : ℝ)) + 1 =
          ∑ y ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (((Finset.Icc ⌈L y⌉ ⌊R y⌋).card : ℕ) : ℝ) := by
        exact_mod_cast htotal
      linarith
    have hdecomp :
        (∑ n ∈ Finset.Icc 1 X, ((allReps (a, b, c) n).card : ℝ)) / (X : ℝ) -
          2 * Real.pi / Real.sqrt (d : ℝ) =
        ((∑ y ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
            ((((Finset.Icc ⌈L y⌉ ⌊R y⌋).card : ℕ) : ℝ) - (R y - L y))) / (X : ℝ)) +
        ((R 0 - L 0 - 1) / (X : ℝ)) +
        ((2 * ∑ y ∈ Finset.Icc 1 M, (R (y : ℤ) - L (y : ℤ))) / (X : ℝ) -
          2 * Real.pi / Real.sqrt (d : ℝ)) := by
      rw [htotal_r, Finset.sum_sub_distrib, hsum_RL]
      field_simp [hX_real.ne']
      ring
    have hH_eq_mul : H = Real.sqrt (4 * (a : ℝ) / (d : ℝ)) * Real.sqrt (X : ℝ) := by
      dsimp only [H]
      rw [show 4 * (a : ℝ) * (X : ℝ) / (d : ℝ) = (4 * (a : ℝ) / (d : ℝ)) * (X : ℝ) by ring,
        Real.sqrt_mul (by positivity)]
    have hterm1 : |(∑ y ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
            ((((Finset.Icc ⌈L y⌉ ⌊R y⌋).card : ℕ) : ℝ) - (R y - L y))) / (X : ℝ)| ≤
        (2 * Real.sqrt (4 * (a : ℝ) / (d : ℝ)) + 1) / Real.sqrt (X : ℝ) := by
      rw [abs_div, abs_of_pos hX_real]
      have hsqX2 : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) := Real.mul_self_sqrt hX_real.le
      have h1le : 1 ≤ Real.sqrt (X : ℝ) := by
        rw [Real.le_sqrt zero_le_one hX_real.le]; norm_num; exact_mod_cast hX_pos
      calc _ ≤ (2 * H + 1) / (X : ℝ) := div_le_div_of_nonneg_right hslice_diff hX_real.le
        _ ≤ (2 * Real.sqrt (4 * (a : ℝ) / (d : ℝ)) * Real.sqrt (X : ℝ) + Real.sqrt (X : ℝ)) / (X : ℝ) := by
            apply div_le_div_of_nonneg_right _ hX_real.le
            rw [hH_eq_mul]; linarith only [h1le]
        _ = (2 * Real.sqrt (4 * (a : ℝ) / (d : ℝ)) + 1) / Real.sqrt (X : ℝ) := by
            rw [div_eq_div_iff hX_real.ne' hsqX_pos.ne']
            calc (2 * Real.sqrt (4 * (a : ℝ) / (d : ℝ)) * Real.sqrt (X : ℝ) + Real.sqrt (X : ℝ)) * Real.sqrt (X : ℝ)
                = (2 * Real.sqrt (4 * (a : ℝ) / (d : ℝ)) + 1) * (Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ)) := by ring
              _ = (2 * Real.sqrt (4 * (a : ℝ) / (d : ℝ)) + 1) * (X : ℝ) := by rw [hsqX2]
    have hterm2 : |(R 0 - L 0 - 1) / (X : ℝ)| ≤ (2 / Real.sqrt (a : ℝ) + 1) / Real.sqrt (X : ℝ) := by
      rw [abs_div, abs_of_pos hX_real]
      have hsqX2 : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) := Real.mul_self_sqrt hX_real.le
      have h1le : 1 ≤ Real.sqrt (X : ℝ) := by
        rw [Real.le_sqrt zero_le_one hX_real.le]; norm_num; exact_mod_cast hX_pos
      have hR0_nn : 0 ≤ R 0 - L 0 := by rw [hR0]; positivity
      have habs : |R 0 - L 0 - 1| ≤ 2 * Real.sqrt (X : ℝ) / Real.sqrt (a : ℝ) + 1 := by
        calc |R 0 - L 0 - 1| ≤ |R 0 - L 0| + |1| := abs_sub _ _
          _ = (R 0 - L 0) + 1 := by rw [abs_of_nonneg hR0_nn, abs_one]
          _ ≤ 2 * Real.sqrt (X : ℝ) / Real.sqrt (a : ℝ) + 1 := by linarith only [hR0_le]
      calc _ ≤ (2 * Real.sqrt (X : ℝ) / Real.sqrt (a : ℝ) + 1) / (X : ℝ) :=
            div_le_div_of_nonneg_right habs hX_real.le
        _ ≤ (2 * Real.sqrt (X : ℝ) / Real.sqrt (a : ℝ) + Real.sqrt (X : ℝ)) / (X : ℝ) :=
            div_le_div_of_nonneg_right (by linarith only [h1le]) hX_real.le
        _ = (2 / Real.sqrt (a : ℝ) + 1) / Real.sqrt (X : ℝ) := by
            rw [div_eq_div_iff hX_real.ne' hsqX_pos.ne']
            calc (2 * Real.sqrt (X : ℝ) / Real.sqrt (a : ℝ) + Real.sqrt (X : ℝ)) * Real.sqrt (X : ℝ)
                = (2 / Real.sqrt (a : ℝ) + 1) * (Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ)) := by ring
              _ = (2 / Real.sqrt (a : ℝ) + 1) * (X : ℝ) := by rw [hsqX2]
    have hterm3 : 8 / (Real.sqrt (d : ℝ) * H) ≤ 4 / Real.sqrt (X : ℝ) := by
      have hH_ge : 2 * Real.sqrt (X : ℝ) / Real.sqrt (d : ℝ) ≤ H := by
        rw [hH_eq_mul]
        have h1 : 2 / Real.sqrt (d : ℝ) ≤ Real.sqrt (4 * (a : ℝ) / (d : ℝ)) := by
          rw [Real.le_sqrt (by positivity) (by positivity), div_pow, Real.sq_sqrt hd_real.le]
          have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_pos
          apply div_le_div_of_nonneg_right (by linarith only [ha1]) hd_real.le
        calc 2 * Real.sqrt (X : ℝ) / Real.sqrt (d : ℝ)
            = (2 / Real.sqrt (d : ℝ)) * Real.sqrt (X : ℝ) := by ring
          _ ≤ Real.sqrt (4 * (a : ℝ) / (d : ℝ)) * Real.sqrt (X : ℝ) :=
              mul_le_mul_of_nonneg_right h1 hsqX_pos.le
      have hden : 2 * Real.sqrt (X : ℝ) ≤ Real.sqrt (d : ℝ) * H := by
        have hmul := mul_le_mul_of_nonneg_left hH_ge hsqd_pos.le
        have hcancel : Real.sqrt (d : ℝ) * (2 * Real.sqrt (X : ℝ) / Real.sqrt (d : ℝ)) = 2 * Real.sqrt (X : ℝ) := by
          field_simp [hsqd_pos.ne']
        linarith only [hmul, hcancel]
      calc 8 / (Real.sqrt (d : ℝ) * H)
          ≤ 8 / (2 * Real.sqrt (X : ℝ)) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
        _ = 4 / Real.sqrt (X : ℝ) := by ring
    set E1 : ℝ := (∑ y ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
            ((((Finset.Icc ⌈L y⌉ ⌊R y⌋).card : ℕ) : ℝ) - (R y - L y))) / (X : ℝ)
    set E2 : ℝ := (R 0 - L 0 - 1) / (X : ℝ)
    set E3 : ℝ := (2 * ∑ y ∈ Finset.Icc 1 M, (R (y : ℤ) - L (y : ℤ))) / (X : ℝ) -
          2 * Real.pi / Real.sqrt (d : ℝ)
    have htri1 : |E1 + E2 + E3| ≤ |E1 + E2| + |E3| := abs_add_le (E1 + E2) E3
    have htri2 : |E1 + E2| ≤ |E1| + |E2| := abs_add_le E1 E2
    have hdecomp' : (∑ n ∈ Finset.Icc 1 X, ((allReps (a, b, c) n).card : ℝ)) / (X : ℝ) -
        2 * Real.pi / Real.sqrt (d : ℝ) = E1 + E2 + E3 := hdecomp
    rw [hdecomp']
    have hadd_eq :
        (2 * Real.sqrt (4 * (a : ℝ) / (d : ℝ)) + 1) / Real.sqrt (X : ℝ) +
          (2 / Real.sqrt (a : ℝ) + 1) / Real.sqrt (X : ℝ) + 4 / Real.sqrt (X : ℝ) =
        (2 * Real.sqrt (4 * (a : ℝ) / (d : ℝ)) + 2 / Real.sqrt (a : ℝ) + 6) / Real.sqrt (X : ℝ) := by
      ring
    have he1 : |E1| ≤ (2 * Real.sqrt (4 * (a : ℝ) / (d : ℝ)) + 1) / Real.sqrt (X : ℝ) := hterm1
    have he2 : |E2| ≤ (2 / Real.sqrt (a : ℝ) + 1) / Real.sqrt (X : ℝ) := hterm2
    have he3 : |E3| ≤ 4 / Real.sqrt (X : ℝ) := hriem_err.trans hterm3
    linarith
  set C : ℝ := 2 * Real.sqrt (4 * (a : ℝ) / (d : ℝ)) + 2 / Real.sqrt (a : ℝ) + 6
  have hC_tend : Tendsto (fun X : ℕ => C / Real.sqrt (X : ℝ)) atTop (nhds 0) := by
    have h1 : Tendsto (fun X : ℕ => Real.sqrt (X : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun X : ℕ => (Real.sqrt (X : ℝ))⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp h1
    simpa [div_eq_mul_inv] using h2.const_mul C
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hC_tend) ε hε
  refine ⟨max d N₀, fun X hX => ?_⟩
  have hXd : d ≤ X := le_trans (le_max_left _ _) hX
  have hXN : N₀ ≤ X := le_trans (le_max_right _ _) hX
  have h1 := hbound X hXd
  have h2 := hN₀ X hXN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2
  rw [Real.dist_eq]
  exact lt_of_le_of_lt h1 h2

/-- **Dirichlet's Class Number Formula (1839)** for squarefree `d > 3` with `d ≡ 3 (mod 4)`:
`h(-d) = (√d / π) * L(1, χ_d)` with `L(1, χ_d) ≤ 2 + log d`. -/
theorem dirichlet_class_number_formula {d : ℕ} (hd3 : 3 < d) (hsq : Squarefree d) (hd4 : d % 4 = 3) :
    ∃ L : ℝ,
      Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, chi d n / (n : ℝ)) atTop (nhds L) ∧
      L ≤ 2 + Real.log (d : ℝ) ∧
      ((ReducedFormSet d).card : ℝ) = Real.sqrt (d : ℝ) / Real.pi * L := by
  obtain ⟨L, hL_tend, hL_ub⟩ := exists_L_value_and_upper_bound hd4
  refine ⟨L, hL_tend, hL_ub, ?_⟩
  -- Compare limits as X → ∞ of (1/X) * ∑_{n=1}^X ∑_{f ∈ ReducedFormSet d} (allReps f n).card
  have hlhs_tend : Tendsto
      (fun X : ℕ => (∑ f ∈ ReducedFormSet d,
        (∑ n ∈ Finset.Icc 1 X, ((allReps f n).card : ℝ)) / (X : ℝ)))
      atTop (nhds (((ReducedFormSet d).card : ℝ) * (2 * Real.pi / Real.sqrt (d : ℝ)))) := by
    have hfin_sum : ∀ (S : Finset (ℤ × ℤ × ℤ)),
        (∀ f ∈ S, Tendsto (fun X : ℕ => (∑ n ∈ Finset.Icc 1 X, ((allReps f n).card : ℝ)) / (X : ℝ))
          atTop (nhds (2 * Real.pi / Real.sqrt (d : ℝ)))) →
        Tendsto (fun X : ℕ => ∑ f ∈ S, (∑ n ∈ Finset.Icc 1 X, ((allReps f n).card : ℝ)) / (X : ℝ))
          atTop (nhds ((S.card : ℝ) * (2 * Real.pi / Real.sqrt (d : ℝ)))) := by
      intro S
      classical
      induction S using Finset.induction_on with
      | empty => intro _; simp
      | @insert f S hf ih =>
        intro h
        have h1 := h f (Finset.mem_insert_self f S)
        have h2 := ih (fun g hg => h g (Finset.mem_insert_of_mem hg))
        have hadd := h1.add h2
        simp only [Finset.sum_insert hf, Finset.card_insert_of_notMem hf, Nat.cast_add, Nat.cast_one]
        convert hadd using 2
        ring
    exact hfin_sum (ReducedFormSet d)
      (fun f hf => tendsto_sum_allReps_div (by omega : 0 < d) ((mem_ReducedFormSet_iff (by omega) f).mp hf))
  have hrhs_tend : Tendsto
      (fun X : ℕ => 2 * ((∑ n ∈ Finset.Icc 1 X, ∑ m ∈ n.divisors, chi d m) / (X : ℝ)))
      atTop (nhds (2 * L)) :=
    (tendsto_divisor_sum_chi_div hd4 hL_tend).const_mul 2
  have heq_fun : (fun X : ℕ => ∑ f ∈ ReducedFormSet d,
        (∑ n ∈ Finset.Icc 1 X, ((allReps f n).card : ℝ)) / (X : ℝ)) =
      (fun X : ℕ => 2 * ((∑ n ∈ Finset.Icc 1 X, ∑ m ∈ n.divisors, chi d m) / (X : ℝ))) := by
    funext X
    rw [← Finset.sum_div, Finset.sum_comm]
    have hcongr : ∑ n ∈ Finset.Icc 1 X, ∑ f ∈ ReducedFormSet d, ((allReps f n).card : ℝ) =
        ∑ n ∈ Finset.Icc 1 X, 2 * ∑ m ∈ n.divisors, chi d m := by
      apply Finset.sum_congr rfl
      intro n hn
      exact sum_allReps_eq_two_mul_divisor_sum_chi hd3 hsq hd4 (Finset.mem_Icc.mp hn).1
    rw [hcongr, ← Finset.mul_sum, mul_div_assoc]
  rw [heq_fun] at hlhs_tend
  have hlim_eq : ((ReducedFormSet d).card : ℝ) * (2 * Real.pi / Real.sqrt (d : ℝ)) = 2 * L :=
    tendsto_nhds_unique hlhs_tend hrhs_tend
  have hsqd_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < d))
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  field_simp [hsqd_pos.ne', hpi_pos.ne'] at hlim_eq ⊢
  linarith

end BrauerSiegel1947
