import Mathlib
import Conjectures.Goldbach.KcTargetThm16Interval.Minor.Red.Common

/-! Mark-free and coefficient-free lemmas of the minor-arc reduction for Proposition 10.3(i):
roughness and coprimality, diagonal and signed-cofactor excision counts (with 4-to-1 congruence
multiplicity for `M * N₀ ≤ H`), prime-list averaging inequalities, fiber gcd criterion,
Hermitian symmetry of `K_A`, and the bound for the averaged model moment.

Adapted from Conjectures.Goldbach.KcTargetThm26BilinearV2 (Minor/Red/Excision.lean). -/

noncomputable section

open scoped BigOperators
open Finset

namespace KcThm16.MinRed

lemma coprime_of_lt_z_rough {c m : ℕ} {z : ℝ}
    (hc : ∀ p : ℕ, p.Prime → p ∣ c → (p : ℝ) < z)
    (hm : m = 1 ∨ z < (m.minFac : ℝ)) : Nat.Coprime c m := by
  by_contra hnc
  have hgcd_ne1 : Nat.gcd c m ≠ 1 := hnc
  set p := (Nat.gcd c m).minFac
  have hp_pr : p.Prime := Nat.minFac_prime hgcd_ne1
  have hp_dvd_g : p ∣ Nat.gcd c m := Nat.minFac_dvd _
  have hp_dvd_c : p ∣ c := dvd_trans hp_dvd_g (Nat.gcd_dvd_left c m)
  have hp_dvd_m : p ∣ m := dvd_trans hp_dvd_g (Nat.gcd_dvd_right c m)
  have hp_lt : (p : ℝ) < z := hc p hp_pr hp_dvd_c
  rcases hm with rfl | hgt
  · exact hp_pr.ne_one (Nat.dvd_one.mp hp_dvd_m)
  · have hmf : m.minFac ≤ p := Nat.minFac_le_of_dvd hp_pr.two_le hp_dvd_m
    have hmf_r : (m.minFac : ℝ) ≤ (p : ℝ) := by exact_mod_cast hmf
    linarith

open Classical in
lemma diag_bmn_eq_ars_count_le
    {H M N₀ M₁ M₂ N₁ N₂ Y a b : ℕ} (I_M I_N : Finset ℕ)
    (hIM_sub : I_M ⊆ Finset.Ioc M₁ M₂) (hIN_sub : I_N ⊆ Finset.Ioc N₁ N₂)
    (hM1 : M ≤ M₁) (_hM12 : M₁ ≤ M₂) (hM2 : M₂ ≤ 2 * M)
    (hN01 : N₀ ≤ N₁) (_hN12 : N₁ ≤ N₂) (hN2 : N₂ ≤ 2 * N₀)
    (hH1 : 1 ≤ H) (hMN : M * N₀ ≤ H) (hY2 : 2 ≤ Y)
    (haY : Y ≤ a) (hbY : Y ≤ b) (hcop : Nat.Coprime a b)
    (hcop_am : ∀ m ∈ I_M, Nat.Coprime a m) (hcop_br : ∀ r ∈ I_M, Nat.Coprime b r) :
    (∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
      (if b * m * n = a * r * s then (1 : ℝ) else 0)) ≤
      4 * (M : ℝ) * (N₀ : ℝ) / (Y : ℝ) * (Real.log (4 * (H : ℝ)) + 1) ^ 4 := by
  set X' : ℕ := 4 * M * N₀ / Y
  have hYpos : (0 : ℝ) < (Y : ℝ) := by positivity
  have hX'_le : (X' : ℝ) ≤ 4 * (M : ℝ) * (N₀ : ℝ) / (Y : ℝ) := by
    calc (X' : ℝ) ≤ ((4 * M * N₀ : ℕ) : ℝ) / (Y : ℝ) := Nat.cast_div_le
      _ = 4 * (M : ℝ) * (N₀ : ℝ) / (Y : ℝ) := by push_cast; ring
  let Sol := ((I_M ×ˢ I_N) ×ˢ (I_M ×ˢ I_N)).filter (fun x => b * x.1.1 * x.1.2 = a * x.2.1 * x.2.2)
  have hsum_eq :
      (∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
        (if b * m * n = a * r * s then (1 : ℝ) else 0)) = (Sol.card : ℝ) := by
    dsimp only [Sol]
    rw [Finset.card_filter, Nat.cast_sum, Finset.sum_product, Finset.sum_product]
    simp_rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun n _ =>
      Finset.sum_congr rfl fun s _ => by split_ifs <;> simp
  rw [hsum_eq]
  have hSol_card : Sol.card ≤ ∑ k ∈ Finset.Icc 1 X', (k.divisors.card) ^ 2 := by
    have hmap : ∀ x ∈ Sol, x.1.1 * (x.1.2 / a) ∈ Finset.Icc 1 X' := by
      intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxP, heq⟩
      rcases Finset.mem_product.mp hxP with ⟨hx1, _⟩
      rcases Finset.mem_product.mp hx1 with ⟨hm, hn⟩
      have ha_dvd_n : a ∣ x.1.2 :=
        (hcop.mul_right (hcop_am x.1.1 hm)).dvd_of_dvd_mul_left ⟨x.2.1 * x.2.2, by linarith⟩
      have hmI := Finset.mem_Ioc.mp (hIM_sub hm)
      have hnI := Finset.mem_Ioc.mp (hIN_sub hn)
      have hm_pos : 1 ≤ x.1.1 := by omega
      have hm_le : x.1.1 ≤ 2 * M := le_trans hmI.2 hM2
      have hn_pos : 1 ≤ x.1.2 := by omega
      have hn_le : x.1.2 ≤ 2 * N₀ := le_trans hnI.2 hN2
      have ha_pos : 0 < a := by omega
      have hna_pos : 1 ≤ x.1.2 / a := by
        rcases ha_dvd_n with ⟨q, hq⟩
        rw [hq, Nat.mul_div_cancel_left _ ha_pos]
        rcases Nat.eq_zero_or_pos q with rfl | hqpos
        · simp at hq; omega
        · exact hqpos
      have hprod_le : x.1.1 * (x.1.2 / a) ≤ X' := by
        have h1 : Y * (x.1.1 * (x.1.2 / a)) ≤ a * (x.1.1 * (x.1.2 / a)) :=
          Nat.mul_le_mul_right _ haY
        have h2 : a * (x.1.1 * (x.1.2 / a)) = x.1.1 * x.1.2 := by
          calc a * (x.1.1 * (x.1.2 / a)) = x.1.1 * (a * (x.1.2 / a)) := by ring
            _ = x.1.1 * x.1.2 := by rw [Nat.mul_div_cancel' ha_dvd_n]
        have h4 : x.1.1 * x.1.2 ≤ 4 * M * N₀ := by
          calc x.1.1 * x.1.2 ≤ (2 * M) * (2 * N₀) := Nat.mul_le_mul hm_le hn_le
            _ = 4 * M * N₀ := by ring
        exact (Nat.le_div_iff_mul_le (by omega : 0 < Y)).mpr (by rw [mul_comm]; omega)
      exact Finset.mem_Icc.mpr ⟨Nat.mul_pos hm_pos hna_pos, hprod_le⟩
    rw [Finset.card_eq_sum_card_fiberwise (f := fun (x : (ℕ × ℕ) × (ℕ × ℕ)) => x.1.1 * (x.1.2 / a)) hmap]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
    have hdiv_props : ∀ x ∈ Sol.filter (fun x => x.1.1 * (x.1.2 / a) = k),
        a ∣ x.1.2 ∧ b ∣ x.2.2 ∧ x.2.1 * (x.2.2 / b) = k := by
      intro x hx
      have hxS := (Finset.mem_filter.mp hx).1
      have hxk := (Finset.mem_filter.mp hx).2
      rcases Finset.mem_filter.mp hxS with ⟨hxP, heq⟩
      have hm := (Finset.mem_product.mp (Finset.mem_product.mp hxP).1).1
      have hr := (Finset.mem_product.mp (Finset.mem_product.mp hxP).2).1
      have ha_dvd : a ∣ x.1.2 :=
        (hcop.mul_right (hcop_am x.1.1 hm)).dvd_of_dvd_mul_left ⟨x.2.1 * x.2.2, by linarith⟩
      have hb_dvd : b ∣ x.2.2 :=
        (hcop.symm.mul_right (hcop_br x.2.1 hr)).dvd_of_dvd_mul_left ⟨x.1.1 * x.1.2, by linarith⟩
      have hxk2 : x.2.1 * (x.2.2 / b) = k := by
        have hab_pos : 0 < a * b := Nat.mul_pos (by omega) (by omega)
        apply Nat.eq_of_mul_eq_mul_left hab_pos
        calc (a * b) * (x.2.1 * (x.2.2 / b))
            = a * x.2.1 * (b * (x.2.2 / b)) := by ring
          _ = a * x.2.1 * x.2.2 := by rw [Nat.mul_div_cancel' hb_dvd]
          _ = b * x.1.1 * x.1.2 := heq.symm
          _ = b * x.1.1 * (a * (x.1.2 / a)) := by rw [Nat.mul_div_cancel' ha_dvd]
          _ = (a * b) * (x.1.1 * (x.1.2 / a)) := by ring
          _ = (a * b) * k := by rw [hxk]
      exact ⟨ha_dvd, hb_dvd, hxk2⟩
    have hinj : Set.InjOn (fun x : (ℕ × ℕ) × (ℕ × ℕ) => (x.1.1, x.2.1))
        ((Sol.filter (fun x => x.1.1 * (x.1.2 / a) = k) : Finset _) : Set _) := by
      intro x hx y hy hxy
      obtain ⟨hax, hbx, hxk2⟩ := hdiv_props x hx
      obtain ⟨hay, hby, hyk2⟩ := hdiv_props y hy
      have hxk := (Finset.mem_filter.mp hx).2
      have hyk := (Finset.mem_filter.mp hy).2
      dsimp only at hxy
      rcases Prod.mk.inj hxy with ⟨hm_eq, hr_eq⟩
      have hm_pos : 0 < x.1.1 := by
        have hxP := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
        have := (Finset.mem_Ioc.mp (hIM_sub (Finset.mem_product.mp (Finset.mem_product.mp hxP).1).1)).1; omega
      have hr_pos : 0 < x.2.1 := by
        have hxP := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
        have := (Finset.mem_Ioc.mp (hIM_sub (Finset.mem_product.mp (Finset.mem_product.mp hxP).2).1)).1; omega
      have hna_eq : x.1.2 / a = y.1.2 / a :=
        Nat.eq_of_mul_eq_mul_left hm_pos (hxk.trans (hyk.symm.trans (by rw [hm_eq])))
      have hn_eq : x.1.2 = y.1.2 := by
        rw [← Nat.mul_div_cancel' hax, ← Nat.mul_div_cancel' hay, hna_eq]
      have hsb_eq : x.2.2 / b = y.2.2 / b :=
        Nat.eq_of_mul_eq_mul_left hr_pos (hxk2.trans (hyk2.symm.trans (by rw [hr_eq])))
      have hs_eq : x.2.2 = y.2.2 := by
        rw [← Nat.mul_div_cancel' hbx, ← Nat.mul_div_cancel' hby, hsb_eq]
      exact Prod.ext (Prod.ext hm_eq hn_eq) (Prod.ext hr_eq hs_eq)
    have hmaps : ∀ x ∈ Sol.filter (fun x => x.1.1 * (x.1.2 / a) = k),
        (x.1.1, x.2.1) ∈ k.divisors ×ˢ k.divisors := by
      intro x hx
      obtain ⟨_, _, hxk2⟩ := hdiv_props x hx
      have hxk := (Finset.mem_filter.mp hx).2
      exact Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨⟨x.1.2 / a, hxk.symm⟩, hk0⟩,
        Nat.mem_divisors.mpr ⟨⟨x.2.2 / b, hxk2.symm⟩, hk0⟩⟩
    calc (Sol.filter (fun x => x.1.1 * (x.1.2 / a) = k)).card
        ≤ (k.divisors ×ˢ k.divisors).card := Finset.card_le_card_of_injOn _ hmaps hinj
      _ = (k.divisors.card) ^ 2 := by rw [Finset.card_product, sq]
  have htau := sum_tau_sq_le X'
  have hlogX : Real.log (max (X' : ℝ) 1) + 1 ≤ Real.log (4 * (H : ℝ)) + 1 := by
    have hmax_le : max (X' : ℝ) 1 ≤ 4 * (H : ℝ) := by
      refine max_le ?_ (by exact_mod_cast (by omega : 1 ≤ 4 * H))
      have hX_le4H : X' ≤ 4 * H := by
        have h1 : 4 * M * N₀ / Y ≤ 4 * M * N₀ / 2 := Nat.div_le_div_left hY2 (by omega)
        have h4MN : 4 * M * N₀ = 2 * (2 * (M * N₀)) := by ring
        have h2 : 4 * M * N₀ / 2 = 2 * (M * N₀) := by
          rw [h4MN, Nat.mul_div_cancel_left _ (by omega)]
        dsimp only [X']
        omega
      exact_mod_cast hX_le4H
    have hlg := Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hmax_le
    linarith
  have hpow4 : (Real.log (max (X' : ℝ) 1) + 1) ^ 4 ≤ (Real.log (4 * (H : ℝ)) + 1) ^ 4 :=
    pow_le_pow_left₀ (by have : (0 : ℝ) ≤ Real.log (max (X' : ℝ) 1) := Real.log_nonneg (le_max_right _ _); linarith)
      hlogX 4
  calc (Sol.card : ℝ)
      ≤ ∑ k ∈ Finset.Icc 1 X', ((k.divisors.card : ℝ)) ^ 2 := by
          have : (Sol.card : ℝ) ≤ ((∑ k ∈ Finset.Icc 1 X', (k.divisors.card) ^ 2 : ℕ) : ℝ) := by
            exact_mod_cast hSol_card
          simpa [Nat.cast_sum, Nat.cast_pow] using this
    _ ≤ (X' : ℝ) * (Real.log (max (X' : ℝ) 1) + 1) ^ 4 := htau
    _ ≤ (4 * (M : ℝ) * (N₀ : ℝ) / (Y : ℝ)) * (Real.log (4 * (H : ℝ)) + 1) ^ 4 :=
          mul_le_mul hX'_le hpow4 (by positivity) (by positivity)

open Classical in
lemma excision_core_pt {H Y a b m r n s : ℕ} {z V_arc : ℝ}
    {ψ : ℝ → ℝ} (hψ1 : ∀ u, |u| ≤ 4 → ψ u = 1) (hψ0 : ∀ u, 5 ≤ |u| → ψ u = 0)
    (hψ01 : ∀ u, 0 ≤ ψ u ∧ ψ u ≤ 1)
    {M_arc : Set ℝ} (hM_meas : MeasurableSet M_arc) (hM_sub : M_arc ⊆ Set.Icc (0 : ℝ) 1)
    (hV_arc_nn : 0 ≤ V_arc) (hM_vol : MeasureTheory.volume M_arc ≤ ENNReal.ofReal V_arc)
    (hH : 1 ≤ H) (hY2 : 2 ≤ Y)
    (haY : Y ≤ a ∧ a ≤ 4 * Y) (hbY : Y ≤ b ∧ b ≤ 4 * Y)
    (haH : Nat.Coprime a H) (hbH : Nat.Coprime b H)
    (hm_rough : m = 1 ∨ z < (m.minFac : ℝ)) (hmH : Nat.Coprime m H)
    (hr_rough : r = 1 ∨ z < (r.minFac : ℝ)) (hrH : Nat.Coprime r H)
    (hmn : m * n ≤ 4 * H) (hrs : r * s ≤ 4 * H) (h5Yz : 5 * (Y : ℝ) < z) :
    let m_arc : Set ℝ := Set.Icc (0 : ℝ) 1 \ M_arc
    let t : ℤ := (b : ℤ) * m * n - (a : ℤ) * r * s
    let H_maj : ℂ :=
      if (H : ℤ) ∣ t then
        ((ψ ((t : ℝ) / ((H : ℝ) * (Y : ℝ))) : ℝ) : ℂ) *
          MeasureTheory.integral (MeasureTheory.volume.restrict M_arc)
            (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
              (((t / (H : ℤ) - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))
      else 0
    let H_min : ℂ :=
      if (H : ℤ) ∣ t then
        ((ψ ((t : ℝ) / ((H : ℝ) * (Y : ℝ))) : ℝ) : ℂ) *
          MeasureTheory.integral (MeasureTheory.volume.restrict m_arc)
            (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
              (((t / (H : ℤ) - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))
      else 0
    let indQ : ℂ :=
      if ∃ q ∈ Finset.Icc (-(4 * (H : ℤ))) (H : ℤ),
        (H : ℤ) - (m : ℤ) * n = (a : ℤ) * q ∧ (H : ℤ) - (r : ℤ) * s = (b : ℤ) * q
      then 1 else 0
    let indQR : ℝ :=
      if ∃ q ∈ Finset.Icc (-(4 * (H : ℤ))) (H : ℤ),
        (H : ℤ) - (m : ℤ) * n = (a : ℤ) * q ∧ (H : ℤ) - (r : ℤ) * s = (b : ℤ) * q
      then 1 else 0
    let isPrim : Prop := Nat.Coprime a b ∧ Nat.Coprime b s ∧ Nat.Coprime a n ∧ Nat.Coprime m s ∧ Nat.Coprime r n
    ‖indQ - H_maj - (if isPrim then H_min else 0)‖ ≤
      (if ¬ Nat.Coprime a b then indQR else 0) +
      (if ¬ Nat.Coprime a b ∧ (H : ℤ) ∣ t then V_arc else 0) +
      (if ¬ Nat.Coprime b s ∧ (H : ℤ) ∣ t then V_arc else 0) +
      (if ¬ Nat.Coprime a n ∧ (H : ℤ) ∣ t then V_arc else 0) +
      (if Nat.Coprime a b ∧ b * m * n = a * r * s then V_arc else 0) := by
  intro m_arc t H_maj H_min indQ indQR isPrim
  have hY1 : 1 ≤ Y := by omega
  have hnn1 : 0 ≤ (if ¬ Nat.Coprime a b then indQR else 0) := by dsimp only [indQR]; split_ifs <;> linarith
  have hnn2 : 0 ≤ (if ¬ Nat.Coprime a b ∧ (H : ℤ) ∣ t then V_arc else 0) := by split_ifs <;> linarith
  have hnn3 : 0 ≤ (if ¬ Nat.Coprime b s ∧ (H : ℤ) ∣ t then V_arc else 0) := by split_ifs <;> linarith
  have hnn4 : 0 ≤ (if ¬ Nat.Coprime a n ∧ (H : ℤ) ∣ t then V_arc else 0) := by split_ifs <;> linarith
  have hnn5 : 0 ≤ (if Nat.Coprime a b ∧ b * m * n = a * r * s then V_arc else 0) := by split_ifs <;> linarith
  have hmaj_bd : ‖H_maj‖ ≤ if (H : ℤ) ∣ t then V_arc else 0 :=
    norm_H_maj_le hψ01 hV_arc_nn hM_vol t a b
  have hrough_diag : ∀ (p : ℕ), p.Prime → z < (p : ℝ) → Nat.Coprime p H → (p : ℤ) ∣ t →
      H_min ≠ 0 → Nat.Coprime a b →
      ‖indQ - H_maj‖ ≤ (if Nat.Coprime a b ∧ b * m * n = a * r * s then V_arc else 0) := by
    intro p hp_pr hp_gt_z hp_copH hp_dvd_t hHmin0 hcop
    have hHdvd : (H : ℤ) ∣ t := by
      by_contra hnd; exact hHmin0 (by dsimp only [H_min]; simp [hnd])
    have hlt5 : |t| < 5 * (H : ℤ) * (Y : ℤ) := by
      by_contra hge5
      push Not at hge5
      have hge5r : 5 ≤ |(t : ℝ) / ((H : ℝ) * (Y : ℝ))| := by
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (H : ℝ) * (Y : ℝ)),
          le_div_iff₀ (by positivity)]
        have hge5r' : (5 * (H : ℤ) * (Y : ℤ) : ℝ) ≤ (|t| : ℝ) := by exact_mod_cast hge5
        push_cast at hge5r'; linarith only [hge5r']
      have hψz : ψ ((t : ℝ) / ((H : ℝ) * (Y : ℝ))) = 0 := hψ0 _ hge5r
      exact hHmin0 (by dsimp only [H_min]; simp [hHdvd, hψz])
    have hpH_dvd : ((p : ℤ) * (H : ℤ)) ∣ t := hp_copH.isCoprime.mul_dvd hp_dvd_t hHdvd
    have h5Y_lt_p : 5 * (Y : ℤ) < (p : ℤ) := by
      have : (5 * (Y : ℝ)) < (p : ℝ) := h5Yz.trans hp_gt_z
      exact_mod_cast this
    have ht0 : t = 0 := by
      rcases hpH_dvd with ⟨w, hw⟩
      have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp_pr.pos
      have hH_pos : (0 : ℤ) < (H : ℤ) := by omega
      have hpH_pos : (0 : ℤ) < (p : ℤ) * (H : ℤ) := mul_pos hp_pos hH_pos
      have hw0 : w = 0 := by
        rcases lt_trichotomy w 0 with hlt | rfl | hgt
        · have hwle : w ≤ -1 := by omega
          have h1 : (p : ℤ) * (H : ℤ) ≤ -((p : ℤ) * (H : ℤ) * w) := by
            nlinarith only [hpH_pos, hwle]
          have h2 : 5 * (H : ℤ) * (Y : ℤ) < (p : ℤ) * (H : ℤ) := by nlinarith only [h5Y_lt_p, hH_pos]
          have h3 := (abs_lt.mp (hw ▸ hlt5)).1; linarith only [h1, h2, h3]
        · rfl
        · have hwge : 1 ≤ w := by omega
          have h1 : (p : ℤ) * (H : ℤ) ≤ (p : ℤ) * (H : ℤ) * w := by
            nlinarith only [hpH_pos, hwge]
          have h2 : 5 * (H : ℤ) * (Y : ℤ) < (p : ℤ) * (H : ℤ) := by nlinarith only [h5Y_lt_p, hH_pos]
          have h3 := (abs_lt.mp (hw ▸ hlt5)).2; linarith only [h1, h2, h3]
      rw [hw, hw0, mul_zero]
    have hbmneq : b * m * n = a * r * s := by
      have : (b : ℤ) * m * n = (a : ℤ) * r * s := sub_eq_zero.mp ht0
      exact_mod_cast this
    have hind0 : indQ = 0 := by
      dsimp only [indQ]; split_ifs with hex
      · exfalso
        rcases hex with ⟨q, _, h1z, h2z⟩
        have hba0 : (H : ℤ) * ((b : ℤ) - (a : ℤ)) = 0 := by
          linear_combination (b : ℤ) * h1z - (a : ℤ) * h2z + ht0
        have hba : b = a := by
          have hsub0 : (b : ℤ) - (a : ℤ) = 0 := (mul_eq_zero.mp hba0).resolve_left (by omega)
          exact_mod_cast sub_eq_zero.mp hsub0
        rw [hba, Nat.coprime_self] at hcop; omega
      · rfl
    rw [hind0, zero_sub, norm_neg]
    simp only [eq_true hcop, hbmneq, and_self, ↓reduceIte]
    have hmb : ‖H_maj‖ ≤ V_arc := by
      have h1 := hmaj_bd; simp only [hHdvd, ↓reduceIte] at h1; exact h1
    exact hmb
  by_cases hcop : Nat.Coprime a b
  · have hsplit := exact_arc_split_coprime hψ1 hM_meas hM_sub hY1 hH haY hbY hmn hrs hcop
    by_cases hpr : isPrim
    · simp only [hpr, ↓reduceIte]
      have hzero : indQ - H_maj - H_min = 0 := by
        dsimp only [indQ, H_maj, H_min]; rw [hsplit, sub_self]
      rw [hzero, norm_zero]; linarith only [hnn1, hnn2, hnn3, hnn4, hnn5]
    · simp only [hpr, ↓reduceIte, sub_zero]
      have hnot_all : ¬ Nat.Coprime b s ∨ ¬ Nat.Coprime a n ∨ ¬ Nat.Coprime m s ∨ ¬ Nat.Coprime r n := by
        dsimp only [isPrim] at hpr; tauto
      rcases hnot_all with hbs | han | hms | hrn
      · have hind0 : indQ = 0 := by
          dsimp only [indQ]; split_ifs with hex
          · exfalso
            rcases hex with ⟨q, _, _, h2⟩
            set p := (Nat.gcd b s).minFac
            have hp_pr : p.Prime := Nat.minFac_prime hbs
            have hp_b : p ∣ b := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left b s)
            have hp_s : p ∣ s := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right b s)
            have hp_Hz : (p : ℤ) ∣ (H : ℤ) := by
              have hHeq : (H : ℤ) = (r : ℤ) * s + (b : ℤ) * q := by linear_combination h2
              rw [hHeq]
              exact dvd_add (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hp_s) _)
                (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hp_b) _)
            have hp_H : p ∣ H := Int.natCast_dvd_natCast.mp hp_Hz
            exact hp_pr.not_dvd_one (hbH ▸ Nat.dvd_gcd hp_b hp_H)
          · rfl
        rw [hind0, zero_sub, norm_neg]
        have h3 : (if (H : ℤ) ∣ t then V_arc else 0) = (if ¬ Nat.Coprime b s ∧ (H : ℤ) ∣ t then V_arc else 0) := by
          simp only [eq_false hbs, not_false_eq_true, true_and]
        linarith only [hmaj_bd, h3, hnn1, hnn2, hnn4, hnn5]
      · have hind0 : indQ = 0 := by
          dsimp only [indQ]; split_ifs with hex
          · exfalso
            rcases hex with ⟨q, _, h1, _⟩
            set p := (Nat.gcd a n).minFac
            have hp_pr : p.Prime := Nat.minFac_prime han
            have hp_a : p ∣ a := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left a n)
            have hp_n : p ∣ n := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right a n)
            have hp_Hz : (p : ℤ) ∣ (H : ℤ) := by
              have hHeq : (H : ℤ) = (m : ℤ) * n + (a : ℤ) * q := by linear_combination h1
              rw [hHeq]
              exact dvd_add (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hp_n) _)
                (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hp_a) _)
            have hp_H : p ∣ H := Int.natCast_dvd_natCast.mp hp_Hz
            exact hp_pr.not_dvd_one (haH ▸ Nat.dvd_gcd hp_a hp_H)
          · rfl
        rw [hind0, zero_sub, norm_neg]
        have h4 : (if (H : ℤ) ∣ t then V_arc else 0) = (if ¬ Nat.Coprime a n ∧ (H : ℤ) ∣ t then V_arc else 0) := by
          simp only [eq_false han, not_false_eq_true, true_and]
        linarith only [hmaj_bd, h4, hnn1, hnn2, hnn3, hnn5]
      · by_cases hHmin0 : H_min = 0
        · rw [show indQ - H_maj = H_min from hsplit, hHmin0, norm_zero]
          linarith only [hnn1, hnn2, hnn3, hnn4, hnn5]
        · set p := (Nat.gcd m s).minFac
          have hp_pr : p.Prime := Nat.minFac_prime hms
          have hp_m : p ∣ m := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left m s)
          have hp_s : p ∣ s := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right m s)
          have hp_gt : z < (p : ℝ) := by
            rcases hm_rough with rfl | hgt
            · exact absurd (Nat.dvd_one.mp hp_m) hp_pr.ne_one
            · exact lt_of_lt_of_le hgt (by exact_mod_cast Nat.minFac_le_of_dvd hp_pr.two_le hp_m)
          have hp_t : (p : ℤ) ∣ t :=
            dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hp_m) _) _)
              (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hp_s) _)
          have h5 := hrough_diag p hp_pr hp_gt (Nat.Coprime.coprime_dvd_left hp_m hmH) hp_t hHmin0 hcop
          linarith only [h5, hnn1, hnn2, hnn3, hnn4]
      · by_cases hHmin0 : H_min = 0
        · rw [show indQ - H_maj = H_min from hsplit, hHmin0, norm_zero]
          linarith only [hnn1, hnn2, hnn3, hnn4, hnn5]
        · set p := (Nat.gcd r n).minFac
          have hp_pr : p.Prime := Nat.minFac_prime hrn
          have hp_r : p ∣ r := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left r n)
          have hp_n : p ∣ n := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right r n)
          have hp_gt : z < (p : ℝ) := by
            rcases hr_rough with rfl | hgt
            · exact absurd (Nat.dvd_one.mp hp_r) hp_pr.ne_one
            · exact lt_of_lt_of_le hgt (by exact_mod_cast Nat.minFac_le_of_dvd hp_pr.two_le hp_r)
          have hp_t : (p : ℤ) ∣ t :=
            dvd_sub (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hp_n) _)
              (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hp_r) _) _)
          have h5 := hrough_diag p hp_pr hp_gt (Nat.Coprime.coprime_dvd_left hp_r hrH) hp_t hHmin0 hcop
          linarith only [h5, hnn1, hnn2, hnn3, hnn4]
  · have hnotpr : ¬ isPrim := fun h => hcop h.1
    simp only [hnotpr, ↓reduceIte, sub_zero]
    have htri : ‖indQ - H_maj‖ ≤ ‖indQ‖ + ‖H_maj‖ := norm_sub_le _ _
    have hind_norm : ‖indQ‖ = indQR := by dsimp only [indQ, indQR]; split_ifs <;> simp
    have h1 : (if ¬ Nat.Coprime a b then indQR else 0) = indQR := by
      simp only [eq_false hcop, not_false_eq_true, ↓reduceIte]
    have h2 : (if ¬ Nat.Coprime a b ∧ (H : ℤ) ∣ t then V_arc else 0) = (if (H : ℤ) ∣ t then V_arc else 0) := by
      simp only [eq_false hcop, not_false_eq_true, true_and]
    linarith only [htri, hind_norm, hmaj_bd, h1, h2, hnn3, hnn4, hnn5]

open Classical in
lemma excision_B3_per_ab {H k M N₀ a b : ℕ} {T : ℝ}
    (I_M I_N : Finset ℕ) (hb0 : b ≠ 0) (hb_card : b.primeFactors.card = k)
    (hb_primes : ∀ p : ℕ, p.Prime → p ∣ b → Real.exp T < (p : ℝ))
    (hcongr : ∀ p : ℕ, 1 ≤ p →
      (∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
        (if (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s ∧ p ∣ r * s then (1 : ℝ) else 0)) ≤
      16 * ((M : ℝ) * (N₀ : ℝ)) * (p.divisors.card : ℝ) / Real.sqrt (p : ℝ) *
        (Real.log (4 * (H : ℝ)) + 1) ^ 4) :
    (∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
      (if ¬ Nat.Coprime b s ∧ (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s then (1 : ℝ) else 0)) ≤
      32 * (k : ℝ) * ((M : ℝ) * (N₀ : ℝ)) * (Real.log (4 * (H : ℝ)) + 1) ^ 4 * Real.exp (-T / 2) := by
  have hpt : ∀ m ∈ I_M, ∀ r ∈ I_M, ∀ n ∈ I_N, ∀ s ∈ I_N,
      (if ¬ Nat.Coprime b s ∧ (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s then (1 : ℝ) else 0) ≤
        ∑ p ∈ b.primeFactors,
          (if (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s ∧ p ∣ r * s then (1 : ℝ) else 0) := by
    intro m _ r _ n _ s _
    split_ifs with hcond
    · set p := (Nat.gcd b s).minFac
      have hp_pr : p.Prime := Nat.minFac_prime hcond.1
      have hp_dvd : p ∣ Nat.gcd b s := Nat.minFac_dvd _
      have hp_mem : p ∈ b.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp_pr, dvd_trans hp_dvd (Nat.gcd_dvd_left b s), hb0⟩
      have hp_rs : p ∣ r * s := dvd_mul_of_dvd_right (dvd_trans hp_dvd (Nat.gcd_dvd_right b s)) r
      have hp_val : (1 : ℝ) = (if (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s ∧ p ∣ r * s then (1 : ℝ) else 0) := by
        split_ifs with h
        · rfl
        · exact absurd ⟨hcond.2, hp_rs⟩ h
      calc (1 : ℝ)
          = (if (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s ∧ p ∣ r * s then (1 : ℝ) else 0) := hp_val
        _ ≤ ∑ q ∈ b.primeFactors,
              (if (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s ∧ q ∣ r * s then (1 : ℝ) else 0) :=
            Finset.single_le_sum (f := fun q =>
              if (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s ∧ q ∣ r * s then (1 : ℝ) else 0)
              (fun _ _ => by split_ifs <;> linarith) hp_mem
    · exact Finset.sum_nonneg fun _ _ => by split_ifs <;> linarith
  have hswap :
      (∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N, ∑ p ∈ b.primeFactors,
        (if (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s ∧ p ∣ r * s then (1 : ℝ) else 0)) =
      ∑ p ∈ b.primeFactors, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
        (if (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s ∧ p ∣ r * s then (1 : ℝ) else 0) := by
    calc
      (∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N, ∑ p ∈ b.primeFactors,
        (if (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s ∧ p ∣ r * s then (1 : ℝ) else 0))
          = ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ p ∈ b.primeFactors, ∑ s ∈ I_N,
              (if (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s ∧ p ∣ r * s then (1 : ℝ) else 0) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ p ∈ b.primeFactors, ∑ n ∈ I_N, ∑ s ∈ I_N,
            (if (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s ∧ p ∣ r * s then (1 : ℝ) else 0) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ m ∈ I_M, ∑ p ∈ b.primeFactors, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
            (if (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s ∧ p ∣ r * s then (1 : ℝ) else 0) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ p ∈ b.primeFactors, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
            (if (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s ∧ p ∣ r * s then (1 : ℝ) else 0) :=
            Finset.sum_comm
  have hper_p : ∀ p ∈ b.primeFactors,
      (∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
        (if (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s ∧ p ∣ r * s then (1 : ℝ) else 0)) ≤
        32 * ((M : ℝ) * (N₀ : ℝ)) * (Real.log (4 * (H : ℝ)) + 1) ^ 4 * Real.exp (-T / 2) := by
    intro p hp
    have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_gt : Real.exp T < (p : ℝ) := hb_primes p hp_pr (Nat.dvd_of_mem_primeFactors hp)
    have hdiv_card : p.divisors.card = 2 := by rw [hp_pr.divisors, Finset.card_pair hp_pr.ne_one.symm]
    have hsqrt_inv : (2 : ℝ) / Real.sqrt (p : ℝ) ≤ 2 * Real.exp (-T / 2) := by
      have hsqrt_ge : Real.exp (T / 2) ≤ Real.sqrt (p : ℝ) := by
        rw [← Real.sqrt_sq (Real.exp_pos _).le, ← Real.exp_nat_mul]
        refine Real.sqrt_le_sqrt ?_
        have : (2 : ℕ) * (T / 2) = T := by push_cast; ring
        rw [this]; exact hp_gt.le
      have h1 : (2 : ℝ) / Real.sqrt (p : ℝ) ≤ 2 / Real.exp (T / 2) :=
        div_le_div_of_nonneg_left (by norm_num) (Real.exp_pos _) hsqrt_ge
      have h2 : (2 : ℝ) / Real.exp (T / 2) = 2 * Real.exp (-T / 2) := by
        rw [div_eq_mul_inv, ← Real.exp_neg, neg_div]
      linarith
    have hbase := hcongr p hp_pr.one_le
    rw [hdiv_card] at hbase
    have hmul : 16 * ((M : ℝ) * (N₀ : ℝ)) * ((2 : ℕ) : ℝ) / Real.sqrt (p : ℝ) *
        (Real.log (4 * (H : ℝ)) + 1) ^ 4 ≤
        32 * ((M : ℝ) * (N₀ : ℝ)) * (Real.log (4 * (H : ℝ)) + 1) ^ 4 * Real.exp (-T / 2) := by
      push_cast
      have hrew2 : 16 * ((M : ℝ) * (N₀ : ℝ)) * 2 / Real.sqrt (p : ℝ) *
          (Real.log (4 * (H : ℝ)) + 1) ^ 4 =
          (16 * ((M : ℝ) * (N₀ : ℝ)) * (Real.log (4 * (H : ℝ)) + 1) ^ 4) * (2 / Real.sqrt (p : ℝ)) := by ring
      rw [hrew2]
      calc (16 * ((M : ℝ) * (N₀ : ℝ)) * (Real.log (4 * (H : ℝ)) + 1) ^ 4) * (2 / Real.sqrt (p : ℝ))
          ≤ (16 * ((M : ℝ) * (N₀ : ℝ)) * (Real.log (4 * (H : ℝ)) + 1) ^ 4) * (2 * Real.exp (-T / 2)) :=
            mul_le_mul_of_nonneg_left hsqrt_inv (by positivity)
        _ = 32 * ((M : ℝ) * (N₀ : ℝ)) * (Real.log (4 * (H : ℝ)) + 1) ^ 4 * Real.exp (-T / 2) := by ring
    exact hbase.trans hmul
  calc
    (∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
      (if ¬ Nat.Coprime b s ∧ (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s then (1 : ℝ) else 0))
        ≤ ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N, ∑ p ∈ b.primeFactors,
            (if (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s ∧ p ∣ r * s then (1 : ℝ) else 0) :=
          Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun r hr =>
            Finset.sum_le_sum fun n hn => Finset.sum_le_sum fun s hs => hpt m hm r hr n hn s hs
    _ = ∑ p ∈ b.primeFactors, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
          (if (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s ∧ p ∣ r * s then (1 : ℝ) else 0) := hswap
    _ ≤ ∑ _p ∈ b.primeFactors,
          (32 * ((M : ℝ) * (N₀ : ℝ)) * (Real.log (4 * (H : ℝ)) + 1) ^ 4 * Real.exp (-T / 2)) :=
          Finset.sum_le_sum hper_p
    _ = 32 * (k : ℝ) * ((M : ℝ) * (N₀ : ℝ)) * (Real.log (4 * (H : ℝ)) + 1) ^ 4 * Real.exp (-T / 2) := by
          rw [Finset.sum_const, nsmul_eq_mul, hb_card]; ring

open Classical in
lemma excision_abs_part
    {H M N₀ Y : ℕ} {L C_β A₀ V_arc : ℝ}
    {ψ : ℝ → ℝ} (hψ1 : ∀ u, |u| ≤ 4 → ψ u = 1) (hψ01 : ∀ u, 0 ≤ ψ u ∧ ψ u ≤ 1)
    {M_arc : Set ℝ} (hM_meas : MeasurableSet M_arc) (hM_sub : M_arc ⊆ Set.Icc (0 : ℝ) 1)
    (hV_arc_nn : 0 ≤ V_arc) (hM_vol : MeasureTheory.volume M_arc ≤ ENNReal.ofReal V_arc)
    (hV_eq : V_arc = 16 * L ^ (3 * A₀) / (Y : ℝ))
    (hH1 : 1 ≤ H) (hY1 : 1 ≤ Y) (hLpos : 0 < L) (hL3A₀_ge1 : 1 ≤ L ^ (3 * A₀))
    (hlog4H_sq_le4 : (Real.log (4 * (H : ℝ)) + 1) ^ 2 ≤ (Real.log (4 * (H : ℝ)) + 1) ^ 4)
    (A_Y I_M I_N : Finset ℕ)
    (hAY_card : (A_Y.card : ℝ) ≤ 4 * (Y : ℝ))
    (hAY_range : ∀ a ∈ A_Y, Y ≤ a ∧ a ≤ 4 * Y)
    (hmn_le_4H : ∀ m ∈ I_M, ∀ n ∈ I_N, m * n ≤ 4 * H)
    (wt : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℂ) (hwt_bd : ∀ a b m r n s, ‖wt a b m r n s‖ ≤ L ^ (2 * C_β))
    (N_q : ℕ → ℤ → ℝ)
    (hNq_sq_le : ∀ a ∈ A_Y, ∑ q ∈ Finset.Icc (-(4 * (H : ℤ))) (H : ℤ), (N_q a q) ^ 2 ≤
      16 * (M : ℝ) * (N₀ : ℝ) * (Real.log (4 * (H : ℝ)) + 1) ^ 2 / (Y : ℝ))
    (hindQ_sum : ∀ a ∈ A_Y, ∀ b ∈ A_Y,
      (∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
        (if ∃ q ∈ Finset.Icc (-(4 * (H : ℤ))) (H : ℤ),
            (H : ℤ) - (m : ℤ) * n = (a : ℤ) * q ∧ (H : ℤ) - (r : ℤ) * s = (b : ℤ) * q
          then (1 : ℝ) else 0)) =
      ∑ q ∈ Finset.Icc (-(4 * (H : ℤ))) (H : ℤ), N_q a q * N_q b q)
    (hcongr_1 : ∀ a ∈ A_Y, ∀ b ∈ A_Y,
      (∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
        (if (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s ∧ 1 ∣ r * s then (1 : ℝ) else 0)) ≤
      16 * ((M : ℝ) * (N₀ : ℝ)) * (Real.log (4 * (H : ℝ)) + 1) ^ 4)
    (isPrim : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop)
    (hisPrim_cop : ∀ a b m r n s, isPrim a b m r n s → Nat.Coprime a b) :
    let m_arc : Set ℝ := Set.Icc (0 : ℝ) 1 \ M_arc
    let H_min := fun (t : ℤ) (a b : ℕ) =>
      if (H : ℤ) ∣ t then
        ((ψ ((t : ℝ) / ((H : ℝ) * (Y : ℝ))) : ℝ) : ℂ) *
          MeasureTheory.integral (MeasureTheory.volume.restrict m_arc)
            (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
              (((t / (H : ℤ) - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))
      else 0
    (∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
      if isPrim a b m r n s then
        ‖wt a b m r n s * H_min ((b : ℤ) * m * n - (a : ℤ) * r * s) a b‖
      else 0) ≤
      4352 * (M : ℝ) * (N₀ : ℝ) * (Y : ℝ) * L ^ (2 * C_β + 3 * A₀) *
        (Real.log (4 * (H : ℝ)) + 1) ^ 4 := by
  intro m_arc H_min
  have hYpos : (0 : ℝ) < (Y : ℝ) := by positivity
  have hL2β_nn : 0 ≤ L ^ (2 * C_β) := Real.rpow_nonneg hLpos.le _
  have hL2β3A : L ^ (2 * C_β) * L ^ (3 * A₀) = L ^ (2 * C_β + 3 * A₀) := (Real.rpow_add hLpos _ _).symm
  let indQR : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ := fun a b m r n s =>
    if ∃ q ∈ Finset.Icc (-(4 * (H : ℤ))) (H : ℤ),
      (H : ℤ) - (m : ℤ) * n = (a : ℤ) * q ∧ (H : ℤ) - (r : ℤ) * s = (b : ℤ) * q
    then 1 else 0
  have habs_pt : ∀ a ∈ A_Y, ∀ b ∈ A_Y, ∀ m ∈ I_M, ∀ r ∈ I_M, ∀ n ∈ I_N, ∀ s ∈ I_N,
      (if isPrim a b m r n s then
        ‖wt a b m r n s * H_min ((b : ℤ) * m * n - (a : ℤ) * r * s) a b‖ else 0) ≤
      L ^ (2 * C_β) * (indQR a b m r n s +
        (if (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s then V_arc else 0)) := by
    intro a ha b hb m hm r hr n hn s hs
    by_cases hpr : isPrim a b m r n s
    · simp only [hpr, ↓reduceIte, norm_mul]
      have hsplit := exact_arc_split_coprime hψ1 hM_meas hM_sub hY1 hH1
        (hAY_range a ha) (hAY_range b hb) (hmn_le_4H m hm n hn) (hmn_le_4H r hr s hs)
        (hisPrim_cop a b m r n s hpr)
      have hmin_bd : ‖H_min ((b : ℤ) * m * n - (a : ℤ) * r * s) a b‖ ≤
          indQR a b m r n s + (if (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s then V_arc else 0) := by
        have h1 : H_min ((b : ℤ) * m * n - (a : ℤ) * r * s) a b =
            (if ∃ q ∈ Finset.Icc (-(4 * (H : ℤ))) (H : ℤ),
                (H : ℤ) - (m : ℤ) * n = (a : ℤ) * q ∧ (H : ℤ) - (r : ℤ) * s = (b : ℤ) * q
              then (1 : ℂ) else 0) -
            (if (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s then
              ((ψ ((((b : ℤ) * m * n - (a : ℤ) * r * s : ℤ) : ℝ) / ((H : ℝ) * (Y : ℝ))) : ℝ) : ℂ) *
                MeasureTheory.integral (MeasureTheory.volume.restrict M_arc)
                  (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
                    (((((b : ℤ) * m * n - (a : ℤ) * r * s) / (H : ℤ) - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))
            else 0) := hsplit.symm
        rw [h1]
        have htri := norm_sub_le
          (if ∃ q ∈ Finset.Icc (-(4 * (H : ℤ))) (H : ℤ),
              (H : ℤ) - (m : ℤ) * n = (a : ℤ) * q ∧ (H : ℤ) - (r : ℤ) * s = (b : ℤ) * q
            then (1 : ℂ) else 0)
          (if (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s then
            ((ψ ((((b : ℤ) * m * n - (a : ℤ) * r * s : ℤ) : ℝ) / ((H : ℝ) * (Y : ℝ))) : ℝ) : ℂ) *
              MeasureTheory.integral (MeasureTheory.volume.restrict M_arc)
                (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
                  (((((b : ℤ) * m * n - (a : ℤ) * r * s) / (H : ℤ) - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))
          else 0)
        have hind_norm : ‖if ∃ q ∈ Finset.Icc (-(4 * (H : ℤ))) (H : ℤ),
              (H : ℤ) - (m : ℤ) * n = (a : ℤ) * q ∧ (H : ℤ) - (r : ℤ) * s = (b : ℤ) * q
            then (1 : ℂ) else 0‖ = indQR a b m r n s := by dsimp only [indQR]; split_ifs <;> simp
        have hmaj := norm_H_maj_le (H := H) (Y := Y) hψ01 hV_arc_nn hM_vol
          ((b : ℤ) * m * n - (a : ℤ) * r * s) a b
        linarith only [htri, hind_norm, hmaj]
      exact mul_le_mul (hwt_bd a b m r n s) hmin_bd (norm_nonneg _) hL2β_nn
    · simp only [hpr, ↓reduceIte]
      have h1 : 0 ≤ indQR a b m r n s := by dsimp only [indQR]; split_ifs <;> linarith
      have h2 : 0 ≤ (if (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s then V_arc else 0) := by
        split_ifs <;> linarith only [hV_arc_nn]
      exact mul_nonneg hL2β_nn (add_nonneg h1 h2)
  have hA1 :
      (∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N, indQR a b m r n s) ≤
        256 * (M : ℝ) * (N₀ : ℝ) * (Y : ℝ) * (Real.log (4 * (H : ℝ)) + 1) ^ 2 := by
    have hrew : (∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N, indQR a b m r n s) =
        ∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ q ∈ Finset.Icc (-(4 * (H : ℤ))) (H : ℤ), N_q a q * N_q b q :=
      Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => hindQ_sum a ha b hb
    rw [hrew]
    have hamgm : ∀ a ∈ A_Y, ∀ b ∈ A_Y,
        ∑ q ∈ Finset.Icc (-(4 * (H : ℤ))) (H : ℤ), N_q a q * N_q b q ≤
          (1 / 2 : ℝ) * ∑ q ∈ Finset.Icc (-(4 * (H : ℤ))) (H : ℤ), (N_q a q) ^ 2 +
          (1 / 2 : ℝ) * ∑ q ∈ Finset.Icc (-(4 * (H : ℤ))) (H : ℤ), (N_q b q) ^ 2 := fun a _ b _ => by
      calc ∑ q ∈ Finset.Icc (-(4 * (H : ℤ))) (H : ℤ), N_q a q * N_q b q
          ≤ ∑ q ∈ Finset.Icc (-(4 * (H : ℤ))) (H : ℤ),
              ((1 / 2 : ℝ) * (N_q a q) ^ 2 + (1 / 2 : ℝ) * (N_q b q) ^ 2) :=
            Finset.sum_le_sum fun q _ => by nlinarith only [sq_nonneg (N_q a q - N_q b q)]
        _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    calc
      ∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ q ∈ Finset.Icc (-(4 * (H : ℤ))) (H : ℤ), N_q a q * N_q b q
          ≤ ∑ a ∈ A_Y, ∑ b ∈ A_Y,
              ((1 / 2 : ℝ) * ∑ q ∈ Finset.Icc (-(4 * (H : ℤ))) (H : ℤ), (N_q a q) ^ 2 +
               (1 / 2 : ℝ) * ∑ q ∈ Finset.Icc (-(4 * (H : ℤ))) (H : ℤ), (N_q b q) ^ 2) :=
            Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => hamgm a ha b hb
      _ = (A_Y.card : ℝ) * ∑ a ∈ A_Y, ∑ q ∈ Finset.Icc (-(4 * (H : ℤ))) (H : ℤ), (N_q a q) ^ 2 := by
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
            have h1 : ∑ a ∈ A_Y, ∑ _b ∈ A_Y, ∑ q ∈ Finset.Icc (-(4 * (H : ℤ))) (H : ℤ), (N_q a q) ^ 2 =
                (A_Y.card : ℝ) * ∑ a ∈ A_Y, ∑ q ∈ Finset.Icc (-(4 * (H : ℤ))) (H : ℤ), (N_q a q) ^ 2 := by
              simp [Finset.mul_sum]
            have h2 : ∑ _a ∈ A_Y, ∑ b ∈ A_Y, ∑ q ∈ Finset.Icc (-(4 * (H : ℤ))) (H : ℤ), (N_q b q) ^ 2 =
                (A_Y.card : ℝ) * ∑ a ∈ A_Y, ∑ q ∈ Finset.Icc (-(4 * (H : ℤ))) (H : ℤ), (N_q a q) ^ 2 := by simp
            linarith only [h1, h2]
      _ ≤ (4 * (Y : ℝ)) * ((4 * (Y : ℝ)) *
            (16 * (M : ℝ) * (N₀ : ℝ) * (Real.log (4 * (H : ℝ)) + 1) ^ 2 / (Y : ℝ))) := by
            have hsum_a : ∑ a ∈ A_Y, ∑ q ∈ Finset.Icc (-(4 * (H : ℤ))) (H : ℤ), (N_q a q) ^ 2 ≤
                (4 * (Y : ℝ)) * (16 * (M : ℝ) * (N₀ : ℝ) * (Real.log (4 * (H : ℝ)) + 1) ^ 2 / (Y : ℝ)) := by
              calc ∑ a ∈ A_Y, ∑ q ∈ Finset.Icc (-(4 * (H : ℤ))) (H : ℤ), (N_q a q) ^ 2
                  ≤ ∑ _a ∈ A_Y, (16 * (M : ℝ) * (N₀ : ℝ) * (Real.log (4 * (H : ℝ)) + 1) ^ 2 / (Y : ℝ)) :=
                    Finset.sum_le_sum hNq_sq_le
                _ = (A_Y.card : ℝ) * _ := by simp
                _ ≤ (4 * (Y : ℝ)) * _ := mul_le_mul_of_nonneg_right hAY_card
                      (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg M))
                        (Nat.cast_nonneg N₀)) (sq_nonneg _)) hYpos.le)
            exact mul_le_mul hAY_card hsum_a
              (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ = 256 * (M : ℝ) * (N₀ : ℝ) * (Y : ℝ) * (Real.log (4 * (H : ℝ)) + 1) ^ 2 := by
            field_simp [hYpos.ne']; ring
  have hA2 :
      (∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
        (if (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s then V_arc else 0)) ≤
        4096 * (M : ℝ) * (N₀ : ℝ) * (Y : ℝ) * L ^ (3 * A₀) * (Real.log (4 * (H : ℝ)) + 1) ^ 4 := by
    have hper_ab : ∀ a ∈ A_Y, ∀ b ∈ A_Y,
        (∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
          (if (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s then V_arc else 0)) ≤
          V_arc * (16 * ((M : ℝ) * (N₀ : ℝ)) * (Real.log (4 * (H : ℝ)) + 1) ^ 4) := by
      intro a ha b hb
      have hrew : (∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
          (if (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s then V_arc else 0)) =
          V_arc * ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
            (if (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s ∧ 1 ∣ r * s then (1 : ℝ) else 0) := by
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
            simp only [one_dvd, and_true]; split_ifs <;> ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_left (hcongr_1 a ha b hb) hV_arc_nn
    have hfac_nn : 0 ≤ V_arc * (16 * ((M : ℝ) * (N₀ : ℝ)) * (Real.log (4 * (H : ℝ)) + 1) ^ 4) :=
      mul_nonneg hV_arc_nn (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg M) (Nat.cast_nonneg N₀)))
        (pow_nonneg (by have : (0 : ℝ) ≤ Real.log (4 * (H : ℝ)) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 4 * H)); linarith) 4))
    calc
      (∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
        (if (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s then V_arc else 0))
          ≤ ∑ _a ∈ A_Y, ∑ _b ∈ A_Y,
              V_arc * (16 * ((M : ℝ) * (N₀ : ℝ)) * (Real.log (4 * (H : ℝ)) + 1) ^ 4) :=
            Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => hper_ab a ha b hb
      _ = (A_Y.card : ℝ) * ((A_Y.card : ℝ) *
            (V_arc * (16 * ((M : ℝ) * (N₀ : ℝ)) * (Real.log (4 * (H : ℝ)) + 1) ^ 4))) := by simp
      _ ≤ (4 * (Y : ℝ)) * ((4 * (Y : ℝ)) *
            (V_arc * (16 * ((M : ℝ) * (N₀ : ℝ)) * (Real.log (4 * (H : ℝ)) + 1) ^ 4))) := by
            have h1 := mul_le_mul_of_nonneg_right hAY_card hfac_nn
            exact mul_le_mul hAY_card h1 (mul_nonneg (Nat.cast_nonneg _) hfac_nn) (by positivity)
      _ = 4096 * (M : ℝ) * (N₀ : ℝ) * (Y : ℝ) * L ^ (3 * A₀) *
            (Real.log (4 * (H : ℝ)) + 1) ^ 4 := by
            rw [hV_eq]; field_simp [hYpos.ne']; ring
  have hlog4_nn : 0 ≤ (Real.log (4 * (H : ℝ)) + 1) ^ 4 := by
    have : (0 : ℝ) ≤ Real.log (4 * (H : ℝ)) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 4 * H))
    exact pow_nonneg (by linarith) 4
  have hA1' :
      (∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N, indQR a b m r n s) ≤
        256 * (M : ℝ) * (N₀ : ℝ) * (Y : ℝ) * L ^ (3 * A₀) * (Real.log (4 * (H : ℝ)) + 1) ^ 4 := by
    refine hA1.trans ?_
    have h1 : (Real.log (4 * (H : ℝ)) + 1) ^ 2 ≤ L ^ (3 * A₀) * (Real.log (4 * (H : ℝ)) + 1) ^ 4 := by
      calc (Real.log (4 * (H : ℝ)) + 1) ^ 2
          ≤ 1 * (Real.log (4 * (H : ℝ)) + 1) ^ 4 := by linarith only [hlog4H_sq_le4]
        _ ≤ L ^ (3 * A₀) * (Real.log (4 * (H : ℝ)) + 1) ^ 4 :=
              mul_le_mul_of_nonneg_right hL3A₀_ge1 hlog4_nn
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (mul_nonneg (mul_nonneg
      (by norm_num : (0 : ℝ) ≤ 256) (Nat.cast_nonneg M)) (Nat.cast_nonneg N₀)) hYpos.le)
    linarith only [h2]
  have h_nn_term : 0 ≤ (M : ℝ) * (N₀ : ℝ) * (Y : ℝ) * L ^ (3 * A₀) * (Real.log (4 * (H : ℝ)) + 1) ^ 4 :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg M) (Nat.cast_nonneg N₀)) hYpos.le)
      (Real.rpow_nonneg hLpos.le _)) hlog4_nn
  calc
    (∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
      if isPrim a b m r n s then
        ‖wt a b m r n s * H_min ((b : ℤ) * m * n - (a : ℤ) * r * s) a b‖
      else 0)
        ≤ ∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
            L ^ (2 * C_β) * (indQR a b m r n s +
              (if (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s then V_arc else 0)) :=
          Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb =>
            Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun r hr =>
              Finset.sum_le_sum fun n hn => Finset.sum_le_sum fun s hs =>
                habs_pt a ha b hb m hm r hr n hn s hs
    _ = L ^ (2 * C_β) * (
          (∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N, indQR a b m r n s) +
          (∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
            (if (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s then V_arc else 0))) := by
          simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ L ^ (2 * C_β) * (4352 * (M : ℝ) * (N₀ : ℝ) * (Y : ℝ) * L ^ (3 * A₀) *
          (Real.log (4 * (H : ℝ)) + 1) ^ 4) :=
          mul_le_mul_of_nonneg_left (by linarith only [hA1', hA2, h_nn_term]) hL2β_nn
    _ = 4352 * (M : ℝ) * (N₀ : ℝ) * (Y : ℝ) * L ^ (2 * C_β + 3 * A₀) *
          (Real.log (4 * (H : ℝ)) + 1) ^ 4 := by
          calc L ^ (2 * C_β) * (4352 * (M : ℝ) * (N₀ : ℝ) * (Y : ℝ) * L ^ (3 * A₀) *
                  (Real.log (4 * (H : ℝ)) + 1) ^ 4)
              = 4352 * (M : ℝ) * (N₀ : ℝ) * (Y : ℝ) * (L ^ (2 * C_β) * L ^ (3 * A₀)) *
                  (Real.log (4 * (H : ℝ)) + 1) ^ 4 := by ring
            _ = _ := by rw [hL2β3A]

lemma sum6_mul_add5 {α : Type*} (s1 s2 s3 s4 s5 s6 : Finset α) (c : ℝ)
    (f1 f2 f3 f4 f5 : α → α → α → α → α → α → ℝ) :
    (∑ a ∈ s1, ∑ b ∈ s2, ∑ m ∈ s3, ∑ r ∈ s4, ∑ n ∈ s5, ∑ s ∈ s6,
      c * (f1 a b m r n s + f2 a b m r n s + f3 a b m r n s + f4 a b m r n s + f5 a b m r n s)) =
    c * ((∑ a ∈ s1, ∑ b ∈ s2, ∑ m ∈ s3, ∑ r ∈ s4, ∑ n ∈ s5, ∑ s ∈ s6, f1 a b m r n s) +
      (∑ a ∈ s1, ∑ b ∈ s2, ∑ m ∈ s3, ∑ r ∈ s4, ∑ n ∈ s5, ∑ s ∈ s6, f2 a b m r n s) +
      (∑ a ∈ s1, ∑ b ∈ s2, ∑ m ∈ s3, ∑ r ∈ s4, ∑ n ∈ s5, ∑ s ∈ s6, f3 a b m r n s) +
      (∑ a ∈ s1, ∑ b ∈ s2, ∑ m ∈ s3, ∑ r ∈ s4, ∑ n ∈ s5, ∑ s ∈ s6, f4 a b m r n s) +
      (∑ a ∈ s1, ∑ b ∈ s2, ∑ m ∈ s3, ∑ r ∈ s4, ∑ n ∈ s5, ∑ s ∈ s6, f5 a b m r n s)) := by
  simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]

open Classical in
lemma excision_B1_bound {H k M N₀ Y : ℕ} {T : ℝ}
    (hYpos : (0 : ℝ) < (Y : ℝ)) (A_Y I_M I_N : Finset ℕ) (N_q : ℕ → ℤ → ℝ)
    (hAY_card : (A_Y.card : ℝ) ≤ 4 * (Y : ℝ))
    (hcount_div : ∀ a ∈ A_Y,
      ((A_Y.filter (fun b => ¬ Nat.Coprime a b)).card : ℝ) ≤ 4 * (k : ℝ) * (Y : ℝ) * Real.exp (-T))
    (hNq_sq : ∀ a ∈ A_Y, ∑ q ∈ Finset.Icc (-(4 * (H : ℤ))) (H : ℤ), (N_q a q) ^ 2 ≤
      16 * (M : ℝ) * (N₀ : ℝ) * (Real.log (4 * (H : ℝ)) + 1) ^ 2 / (Y : ℝ))
    (hindQ : ∀ a ∈ A_Y, ∀ b ∈ A_Y,
      (∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
        (if ∃ q ∈ Finset.Icc (-(4 * (H : ℤ))) (H : ℤ),
            (H : ℤ) - (m : ℤ) * n = (a : ℤ) * q ∧ (H : ℤ) - (r : ℤ) * s = (b : ℤ) * q
          then (1 : ℝ) else 0)) =
      ∑ q ∈ Finset.Icc (-(4 * (H : ℤ))) (H : ℤ), N_q a q * N_q b q) :
    (∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
      (if ¬ Nat.Coprime a b then
        (if ∃ q ∈ Finset.Icc (-(4 * (H : ℤ))) (H : ℤ),
            (H : ℤ) - (m : ℤ) * n = (a : ℤ) * q ∧ (H : ℤ) - (r : ℤ) * s = (b : ℤ) * q
          then (1 : ℝ) else 0)
      else 0)) ≤
      256 * (k : ℝ) * (M : ℝ) * (N₀ : ℝ) * (Y : ℝ) *
        (Real.log (4 * (H : ℝ)) + 1) ^ 2 * Real.exp (-T) := by
  have hstep1 :
      (∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
        (if ¬ Nat.Coprime a b then
          (if ∃ q ∈ Finset.Icc (-(4 * (H : ℤ))) (H : ℤ),
              (H : ℤ) - (m : ℤ) * n = (a : ℤ) * q ∧ (H : ℤ) - (r : ℤ) * s = (b : ℤ) * q
            then (1 : ℝ) else 0)
        else 0)) =
      ∑ a ∈ A_Y, ∑ b ∈ A_Y,
        (if ¬ Nat.Coprime a b then ∑ q ∈ Finset.Icc (-(4 * (H : ℤ))) (H : ℤ), N_q a q * N_q b q else 0) := by
    refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
    by_cases hcop : Nat.Coprime a b
    · simp only [eq_true hcop, not_true_eq_false, ↓reduceIte, Finset.sum_const_zero]
    · simp only [eq_false hcop, not_false_eq_true, ↓reduceIte]
      exact hindQ a ha b hb
  rw [hstep1]
  have hamgm : ∀ a ∈ A_Y, ∀ b ∈ A_Y,
      (if ¬ Nat.Coprime a b then ∑ q ∈ Finset.Icc (-(4 * (H : ℤ))) (H : ℤ), N_q a q * N_q b q else 0) ≤
        (1 / 2 : ℝ) * (if ¬ Nat.Coprime a b then ∑ q ∈ Finset.Icc (-(4 * (H : ℤ))) (H : ℤ), (N_q a q) ^ 2 else 0) +
        (1 / 2 : ℝ) * (if ¬ Nat.Coprime a b then ∑ q ∈ Finset.Icc (-(4 * (H : ℤ))) (H : ℤ), (N_q b q) ^ 2 else 0) := by
    intro a _ b _
    by_cases hcop : Nat.Coprime a b
    · simp only [eq_true hcop, not_true_eq_false, ↓reduceIte]; linarith
    · simp only [eq_false hcop, not_false_eq_true, ↓reduceIte]
      have hq : ∀ q ∈ Finset.Icc (-(4 * (H : ℤ))) (H : ℤ), N_q a q * N_q b q ≤
          (1 / 2 : ℝ) * (N_q a q) ^ 2 + (1 / 2 : ℝ) * (N_q b q) ^ 2 :=
        fun q _ => by nlinarith only [sq_nonneg (N_q a q - N_q b q)]
      calc ∑ q ∈ Finset.Icc (-(4 * (H : ℤ))) (H : ℤ), N_q a q * N_q b q
          ≤ ∑ q ∈ Finset.Icc (-(4 * (H : ℤ))) (H : ℤ), ((1 / 2 : ℝ) * (N_q a q) ^ 2 + (1 / 2 : ℝ) * (N_q b q) ^ 2) :=
            Finset.sum_le_sum hq
        _ = (1 / 2 : ℝ) * ∑ q ∈ Finset.Icc (-(4 * (H : ℤ))) (H : ℤ), (N_q a q) ^ 2 +
              (1 / 2 : ℝ) * ∑ q ∈ Finset.Icc (-(4 * (H : ℤ))) (H : ℤ), (N_q b q) ^ 2 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hhalf :
      ∑ a ∈ A_Y, ∑ b ∈ A_Y,
        (if ¬ Nat.Coprime a b then ∑ q ∈ Finset.Icc (-(4 * (H : ℤ))) (H : ℤ), (N_q a q) ^ 2 else 0) ≤
      256 * (k : ℝ) * (M : ℝ) * (N₀ : ℝ) * (Y : ℝ) *
        (Real.log (4 * (H : ℝ)) + 1) ^ 2 * Real.exp (-T) := by
    have hper_a : ∀ a ∈ A_Y,
        ∑ b ∈ A_Y, (if ¬ Nat.Coprime a b then ∑ q ∈ Finset.Icc (-(4 * (H : ℤ))) (H : ℤ), (N_q a q) ^ 2 else 0) ≤
          64 * (k : ℝ) * (M : ℝ) * (N₀ : ℝ) *
            (Real.log (4 * (H : ℝ)) + 1) ^ 2 * Real.exp (-T) := by
      intro a ha
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hprod := mul_le_mul (hcount_div a ha) (hNq_sq a ha)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      have heq : (4 * (k : ℝ) * (Y : ℝ) * Real.exp (-T)) *
          (16 * (M : ℝ) * (N₀ : ℝ) * (Real.log (4 * (H : ℝ)) + 1) ^ 2 / (Y : ℝ)) =
          64 * (k : ℝ) * (M : ℝ) * (N₀ : ℝ) * (Real.log (4 * (H : ℝ)) + 1) ^ 2 * Real.exp (-T) := by
        field_simp [hYpos.ne']; ring
      linarith only [hprod, heq]
    calc
      ∑ a ∈ A_Y, ∑ b ∈ A_Y, (if ¬ Nat.Coprime a b then ∑ q ∈ Finset.Icc (-(4 * (H : ℤ))) (H : ℤ), (N_q a q) ^ 2 else 0)
          ≤ ∑ _a ∈ A_Y, (64 * (k : ℝ) * (M : ℝ) * (N₀ : ℝ) *
              (Real.log (4 * (H : ℝ)) + 1) ^ 2 * Real.exp (-T)) := Finset.sum_le_sum hper_a
      _ = (A_Y.card : ℝ) * (64 * (k : ℝ) * (M : ℝ) * (N₀ : ℝ) *
            (Real.log (4 * (H : ℝ)) + 1) ^ 2 * Real.exp (-T)) := by simp
      _ ≤ (4 * (Y : ℝ)) * (64 * (k : ℝ) * (M : ℝ) * (N₀ : ℝ) *
            (Real.log (4 * (H : ℝ)) + 1) ^ 2 * Real.exp (-T)) :=
            mul_le_mul_of_nonneg_right hAY_card (by positivity)
      _ = 256 * (k : ℝ) * (M : ℝ) * (N₀ : ℝ) * (Y : ℝ) *
            (Real.log (4 * (H : ℝ)) + 1) ^ 2 * Real.exp (-T) := by ring
  have hsym :
      ∑ a ∈ A_Y, ∑ b ∈ A_Y, (if ¬ Nat.Coprime a b then ∑ q ∈ Finset.Icc (-(4 * (H : ℤ))) (H : ℤ), (N_q b q) ^ 2 else 0) =
      ∑ a ∈ A_Y, ∑ b ∈ A_Y, (if ¬ Nat.Coprime a b then ∑ q ∈ Finset.Icc (-(4 * (H : ℤ))) (H : ℤ), (N_q a q) ^ 2 else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
    simp only [Nat.coprime_comm]
  calc
    ∑ a ∈ A_Y, ∑ b ∈ A_Y, (if ¬ Nat.Coprime a b then ∑ q ∈ Finset.Icc (-(4 * (H : ℤ))) (H : ℤ), N_q a q * N_q b q else 0)
        ≤ ∑ a ∈ A_Y, ∑ b ∈ A_Y,
            ((1 / 2 : ℝ) * (if ¬ Nat.Coprime a b then ∑ q ∈ Finset.Icc (-(4 * (H : ℤ))) (H : ℤ), (N_q a q) ^ 2 else 0) +
             (1 / 2 : ℝ) * (if ¬ Nat.Coprime a b then ∑ q ∈ Finset.Icc (-(4 * (H : ℤ))) (H : ℤ), (N_q b q) ^ 2 else 0)) :=
          Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => hamgm a ha b hb
    _ = (1 / 2 : ℝ) * (∑ a ∈ A_Y, ∑ b ∈ A_Y, (if ¬ Nat.Coprime a b then ∑ q ∈ Finset.Icc (-(4 * (H : ℤ))) (H : ℤ), (N_q a q) ^ 2 else 0)) +
        (1 / 2 : ℝ) * (∑ a ∈ A_Y, ∑ b ∈ A_Y, (if ¬ Nat.Coprime a b then ∑ q ∈ Finset.Icc (-(4 * (H : ℤ))) (H : ℤ), (N_q b q) ^ 2 else 0)) := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = ∑ a ∈ A_Y, ∑ b ∈ A_Y, (if ¬ Nat.Coprime a b then ∑ q ∈ Finset.Icc (-(4 * (H : ℤ))) (H : ℤ), (N_q a q) ^ 2 else 0) := by
          rw [hsym]; ring
    _ ≤ _ := hhalf

lemma one_sub_prod_le_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1) :
    1 - ∏ i ∈ s, f i ≤ ∑ i ∈ s, (1 - f i) := by
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ha01 := hf a (Finset.mem_insert_self a t)
    have ht01 : ∀ i ∈ t, 0 ≤ f i ∧ f i ≤ 1 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hih := ih ht01
    have hprod_le1 : ∏ i ∈ t, f i ≤ 1 := by
      calc ∏ i ∈ t, f i ≤ ∏ _i ∈ t, (1 : ℝ) :=
            prod_le_prod_nonneg (fun i hi => (ht01 i hi).1) (fun i hi => (ht01 i hi).2)
        _ = 1 := by simp
    have hprod_nn : 0 ≤ ∏ i ∈ t, f i := Finset.prod_nonneg fun i hi => (ht01 i hi).1
    nlinarith only [ha01, hih, hprod_le1, hprod_nn]

lemma pow_sub_pow_le_mul {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (m : ℕ) :
    b ^ m - a ^ m ≤ (m : ℝ) * (b - a) * b ^ (m - 1) := by
  induction m with
  | zero => simp
  | succ r ih =>
    cases r with
    | zero => simp
    | succ q =>
      have hbq_nn : 0 ≤ b ^ (q + 1) := pow_nonneg (ha.trans hab) _
      have ha_pow_le : a ^ (q + 1) ≤ b ^ (q + 1) := pow_le_pow_left₀ ha hab _
      have hstep : b ^ (q + 2) - a ^ (q + 2) =
          b * (b ^ (q + 1) - a ^ (q + 1)) + (b - a) * a ^ (q + 1) := by ring
      have h1 : b * (b ^ (q + 1) - a ^ (q + 1)) ≤ b * (((q + 1 : ℕ) : ℝ) * (b - a) * b ^ q) :=
        mul_le_mul_of_nonneg_left ih (ha.trans hab)
      have h2 : (b - a) * a ^ (q + 1) ≤ (b - a) * b ^ (q + 1) :=
        mul_le_mul_of_nonneg_left ha_pow_le (sub_nonneg.mpr hab)
      have h3 : b * (((q + 1 : ℕ) : ℝ) * (b - a) * b ^ q) + (b - a) * b ^ (q + 1) =
          ((q + 2 : ℕ) : ℝ) * (b - a) * b ^ (q + 1) := by push_cast; ring
      have hsub : q + 1 + 1 - 1 = q + 1 := by omega
      rw [hsub]
      linarith only [hstep, h1, h2, h3]

open Classical in
lemma powersetCard_sum_prod_step (m : ℕ) (A : Finset ℕ) (f : ℕ → ℝ) :
    ((m + 1 : ℕ) : ℝ) * ∑ T ∈ A.powersetCard (m + 1), ∏ x ∈ T, f x =
      ∑ S ∈ A.powersetCard m, (∏ x ∈ S, f x) * ∑ y ∈ A \ S, f y := by
  let Pairs := (A.powersetCard m).sigma (fun S => A \ S)
  have hRHS :
      ∑ S ∈ A.powersetCard m, (∏ x ∈ S, f x) * ∑ y ∈ A \ S, f y =
        ∑ p ∈ Pairs, ∏ x ∈ insert p.2 p.1, f x := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    have hyS : y ∉ S := (Finset.mem_sdiff.mp hy).2
    rw [Finset.prod_insert hyS, mul_comm]
  rw [hRHS]
  have hmaps : ∀ p ∈ Pairs, insert p.2 p.1 ∈ A.powersetCard (m + 1) := by
    intro p hp
    rcases Finset.mem_sigma.mp hp with ⟨hS, hy⟩
    rcases Finset.mem_powersetCard.mp hS with ⟨hSA, hScard⟩
    rcases Finset.mem_sdiff.mp hy with ⟨hyA, hyS⟩
    refine Finset.mem_powersetCard.mpr ⟨Finset.insert_subset hyA hSA, ?_⟩
    rw [Finset.card_insert_of_notMem hyS, hScard]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T hT => ?_
  rcases Finset.mem_powersetCard.mp hT with ⟨hTA, hTcard⟩
  have hconst : ∀ p ∈ Pairs.filter (fun p => insert p.2 p.1 = T),
      (∏ x ∈ insert p.2 p.1, f x) = ∏ x ∈ T, f x := fun p hp => by
    rw [(Finset.mem_filter.mp hp).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hfib_card : (Pairs.filter (fun p => insert p.2 p.1 = T)).card = m + 1 := by
    have hbij : (Pairs.filter (fun p => insert p.2 p.1 = T)).card = T.card := by
      refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
      · intro p hp
        have hEq := (Finset.mem_filter.mp hp).2
        rw [← hEq]; exact Finset.mem_insert_self _ _
      · intro p₁ hp₁ p₂ hp₂ h2
        rcases Finset.mem_filter.mp hp₁ with ⟨hp₁P, hEq₁⟩
        rcases Finset.mem_filter.mp hp₂ with ⟨hp₂P, hEq₂⟩
        have hnot1 : p₁.2 ∉ p₁.1 := (Finset.mem_sdiff.mp (Finset.mem_sigma.mp hp₁P).2).2
        have hnot2 : p₂.2 ∉ p₂.1 := (Finset.mem_sdiff.mp (Finset.mem_sigma.mp hp₂P).2).2
        have h1 : p₁.1 = p₂.1 := by
          calc p₁.1 = (insert p₁.2 p₁.1).erase p₁.2 := (Finset.erase_insert hnot1).symm
            _ = T.erase p₁.2 := by rw [hEq₁]
            _ = T.erase p₂.2 := by rw [h2]
            _ = (insert p₂.2 p₂.1).erase p₂.2 := by rw [hEq₂]
            _ = p₂.1 := Finset.erase_insert hnot2
        exact Sigma.ext h1 (heq_of_eq h2)
      · intro y hy
        refine ⟨⟨T.erase y, y⟩, ?_, rfl⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨?_, ?_⟩, Finset.insert_erase hy⟩
        · refine Finset.mem_powersetCard.mpr ⟨(Finset.erase_subset y T).trans hTA, ?_⟩
          rw [Finset.card_erase_of_mem hy, hTcard]; omega
        · exact Finset.mem_sdiff.mpr ⟨hTA hy, Finset.notMem_erase y T⟩
    rw [hbij, hTcard]
  exact_mod_cast hfib_card.symm

open Classical in
lemma powersetCard_sum_prod_bounds (m : ℕ) {A A' : Finset ℕ} (hsub : A' ⊆ A)
    (f : ℕ → ℝ) {M_f : ℝ} (hM_nn : 0 ≤ M_f) (hf : ∀ x ∈ A, 0 ≤ f x ∧ f x ≤ M_f) :
    let V := ∑ x ∈ A, f x
    let V' := ∑ x ∈ A', f x
    let S_m := (Nat.factorial m : ℝ) * ∑ T ∈ A'.powersetCard m, ∏ x ∈ T, f x
    0 ≤ S_m ∧ S_m ≤ V' ^ m ∧
      V ^ m - S_m ≤ ((m : ℝ) ^ 2 * M_f + (m : ℝ) * (V - V')) * V ^ (m - 1) := by
  intro V V' S_m
  have hf' : ∀ x ∈ A', 0 ≤ f x ∧ f x ≤ M_f := fun x hx => hf x (hsub hx)
  have hV'_nn : 0 ≤ V' := Finset.sum_nonneg fun x hx => (hf' x hx).1
  have hV'_le_V : V' ≤ V :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun x hx _ => (hf x hx).1
  have hV_nn : 0 ≤ V := hV'_nn.trans hV'_le_V
  have hcore : ∀ n : ℕ,
      let S_n := (Nat.factorial n : ℝ) * ∑ T ∈ A'.powersetCard n, ∏ x ∈ T, f x
      0 ≤ S_n ∧ S_n ≤ V' ^ n ∧ V' ^ n - S_n ≤ (n : ℝ) ^ 2 * M_f * V' ^ (n - 1) := by
    intro n
    induction n with
    | zero =>
      dsimp only
      simp [Finset.powersetCard_zero]
    | succ r ih =>
      dsimp only at ih ⊢
      set S_r : ℝ := (Nat.factorial r : ℝ) * ∑ T ∈ A'.powersetCard r, ∏ x ∈ T, f x
      set S_r1 : ℝ := (Nat.factorial (r + 1) : ℝ) * ∑ T ∈ A'.powersetCard (r + 1), ∏ x ∈ T, f x
      have hS_r1_eq : S_r1 = (Nat.factorial r : ℝ) *
          ∑ S ∈ A'.powersetCard r, (∏ x ∈ S, f x) * ∑ y ∈ A' \ S, f y := by
        dsimp only [S_r1]
        rw [Nat.factorial_succ, Nat.cast_mul, mul_comm ((r + 1 : ℕ) : ℝ), mul_assoc,
          powersetCard_sum_prod_step]
      have hS_r1_nn : 0 ≤ S_r1 :=
        mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun T hT =>
          Finset.prod_nonneg fun x hx => (hf' x ((Finset.mem_powersetCard.mp hT).1 hx)).1)
      have hS_r1_le : S_r1 ≤ V' * S_r := by
        rw [hS_r1_eq]
        have hper : ∀ S ∈ A'.powersetCard r,
            (∏ x ∈ S, f x) * ∑ y ∈ A' \ S, f y ≤ (∏ x ∈ S, f x) * V' := fun S hS =>
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun x hx _ => (hf' x hx).1)
            (Finset.prod_nonneg fun x hx => (hf' x ((Finset.mem_powersetCard.mp hS).1 hx)).1)
        calc (Nat.factorial r : ℝ) * ∑ S ∈ A'.powersetCard r, (∏ x ∈ S, f x) * ∑ y ∈ A' \ S, f y
            ≤ (Nat.factorial r : ℝ) * ∑ S ∈ A'.powersetCard r, (∏ x ∈ S, f x) * V' :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum hper) (Nat.cast_nonneg _)
          _ = V' * S_r := by rw [← Finset.sum_mul]; dsimp only [S_r]; ring
      have hS_r1_pow : S_r1 ≤ V' ^ (r + 1) := by
        calc S_r1 ≤ V' * S_r := hS_r1_le
          _ ≤ V' * V' ^ r := mul_le_mul_of_nonneg_left ih.2.1 hV'_nn
          _ = V' ^ (r + 1) := by rw [pow_succ']
      have hS_r1_ge : (V' - (r : ℝ) * M_f) * S_r ≤ S_r1 := by
        rw [hS_r1_eq]
        have hper : ∀ S ∈ A'.powersetCard r,
            (∏ x ∈ S, f x) * (V' - (r : ℝ) * M_f) ≤ (∏ x ∈ S, f x) * ∑ y ∈ A' \ S, f y := by
          intro S hS
          rcases Finset.mem_powersetCard.mp hS with ⟨hSA', hScard⟩
          have hsdiff : ∑ y ∈ A' \ S, f y + ∑ y ∈ S, f y = V' := Finset.sum_sdiff hSA'
          have hS_le : ∑ y ∈ S, f y ≤ (r : ℝ) * M_f := by
            calc ∑ y ∈ S, f y ≤ ∑ _y ∈ S, M_f := Finset.sum_le_sum fun y hy => (hf' y (hSA' hy)).2
              _ = (S.card : ℝ) * M_f := by simp
              _ = (r : ℝ) * M_f := by rw [hScard]
          exact mul_le_mul_of_nonneg_left (by linarith only [hsdiff, hS_le])
            (Finset.prod_nonneg fun x hx => (hf' x (hSA' hx)).1)
        calc (V' - (r : ℝ) * M_f) * S_r
            = (Nat.factorial r : ℝ) * ∑ S ∈ A'.powersetCard r, (∏ x ∈ S, f x) * (V' - (r : ℝ) * M_f) := by
              rw [← Finset.sum_mul]; dsimp only [S_r]; ring
          _ ≤ (Nat.factorial r : ℝ) * ∑ S ∈ A'.powersetCard r, (∏ x ∈ S, f x) * ∑ y ∈ A' \ S, f y :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum hper) (Nat.cast_nonneg _)
      have hdiff_le : V' ^ (r + 1) - S_r1 ≤ ((r + 1 : ℕ) : ℝ) ^ 2 * M_f * V' ^ r := by
        cases r with
        | zero =>
          have hS1_eq : S_r1 = V' := by
            rw [hS_r1_eq]
            simp [Finset.powersetCard_zero, V']
          rw [pow_one, hS1_eq, sub_self]
          positivity
        | succ q =>
          have h1 : V' ^ (q + 2) - S_r1 ≤ V' * (V' ^ (q + 1) - S_r) + ((q + 1 : ℕ) : ℝ) * M_f * S_r := by
            have heq : V' ^ (q + 2) - (V' - ((q + 1 : ℕ) : ℝ) * M_f) * S_r =
                V' * (V' ^ (q + 1) - S_r) + ((q + 1 : ℕ) : ℝ) * M_f * S_r := by ring
            linarith only [hS_r1_ge, heq]
          have h2 : V' * (V' ^ (q + 1) - S_r) ≤ V' * (((q + 1 : ℕ) : ℝ) ^ 2 * M_f * V' ^ q) :=
            mul_le_mul_of_nonneg_left ih.2.2 hV'_nn
          have h3 : ((q + 1 : ℕ) : ℝ) * M_f * S_r ≤ ((q + 1 : ℕ) : ℝ) * M_f * V' ^ (q + 1) :=
            mul_le_mul_of_nonneg_left ih.2.1 (mul_nonneg (Nat.cast_nonneg _) hM_nn)
          have h4 : V' * (((q + 1 : ℕ) : ℝ) ^ 2 * M_f * V' ^ q) +
              ((q + 1 : ℕ) : ℝ) * M_f * V' ^ (q + 1) ≤
              ((q + 2 : ℕ) : ℝ) ^ 2 * M_f * V' ^ (q + 1) := by
            have hcoeff : ((q + 1 : ℕ) : ℝ) ^ 2 + ((q + 1 : ℕ) : ℝ) ≤ ((q + 2 : ℕ) : ℝ) ^ 2 := by
              push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) q]
            have hpow_nn : 0 ≤ M_f * V' ^ (q + 1) := mul_nonneg hM_nn (pow_nonneg hV'_nn _)
            have hmul := mul_le_mul_of_nonneg_right hcoeff hpow_nn
            have hrew : V' * (((q + 1 : ℕ) : ℝ) ^ 2 * M_f * V' ^ q) +
                ((q + 1 : ℕ) : ℝ) * M_f * V' ^ (q + 1) =
                (((q + 1 : ℕ) : ℝ) ^ 2 + ((q + 1 : ℕ) : ℝ)) * (M_f * V' ^ (q + 1)) := by ring
            linarith only [hmul, hrew]
          linarith only [h1, h2, h3, h4]
      exact ⟨hS_r1_nn, hS_r1_pow, by simpa using hdiff_le⟩
  obtain ⟨h0, h1, h2⟩ := hcore m
  refine ⟨h0, h1, ?_⟩
  have hpow_diff := pow_sub_pow_le_mul hV'_nn hV'_le_V m
  have hV'pow_le : V' ^ (m - 1) ≤ V ^ (m - 1) := pow_le_pow_left₀ hV'_nn hV'_le_V _
  have h2' : V' ^ m - S_m ≤ (m : ℝ) ^ 2 * M_f * V ^ (m - 1) :=
    h2.trans (mul_le_mul_of_nonneg_left hV'pow_le (mul_nonneg (sq_nonneg _) hM_nn))
  have hadd : V ^ m - S_m = (V ^ m - V' ^ m) + (V' ^ m - S_m) := by ring
  linarith only [hadd, hpow_diff, h2']

open Classical in
lemma inFiber_gcd_iff_coprime {H x y α : ℕ} (hH : 1 ≤ H) (hxH : Nat.Coprime x H)
    (hdvd : (H : ℤ) ∣ (y : ℤ) - (α : ℤ) * (x : ℤ)) :
    Int.gcd (x : ℤ) (((y : ℤ) - (α : ℤ) * (x : ℤ)) / (H : ℤ)) = 1 ↔ Nat.Coprime x y := by
  have hH0 : (H : ℤ) ≠ 0 := by omega
  rcases hdvd with ⟨z, hz⟩
  have hdiv : ((y : ℤ) - (α : ℤ) * (x : ℤ)) / (H : ℤ) = z := by
    rw [hz, Int.mul_ediv_cancel_left _ hH0]
  rw [hdiv]
  have hy_eq : (y : ℤ) = (α : ℤ) * (x : ℤ) + (H : ℤ) * z := by linarith
  constructor
  · intro hg
    by_contra hnc
    set p := (Nat.gcd x y).minFac
    have hp_pr : p.Prime := Nat.minFac_prime hnc
    have hp_x : p ∣ x := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left x y)
    have hp_y : p ∣ y := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right x y)
    have hp_Hz : (p : ℤ) ∣ (H : ℤ) * z := by
      have : (H : ℤ) * z = (y : ℤ) - (α : ℤ) * (x : ℤ) := by linarith
      rw [this]
      exact dvd_sub (Int.natCast_dvd_natCast.mpr hp_y)
        (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hp_x) _)
    have hp_copH : IsCoprime (p : ℤ) (H : ℤ) := (Nat.Coprime.coprime_dvd_left hp_x hxH).isCoprime
    have hp_z : (p : ℤ) ∣ z := hp_copH.dvd_of_dvd_mul_left hp_Hz
    have hp_g : p ∣ Int.gcd (x : ℤ) z :=
      Int.dvd_gcd (Int.natCast_dvd_natCast.mpr hp_x) hp_z
    rw [hg] at hp_g
    exact hp_pr.not_dvd_one hp_g
  · intro hcop
    by_contra hng
    set p := (Int.gcd (x : ℤ) z).minFac
    have hp_pr : p.Prime := Nat.minFac_prime hng
    have hp_g : p ∣ Int.gcd (x : ℤ) z := Nat.minFac_dvd _
    have hp_x : p ∣ x := by
      have h1 : (p : ℤ) ∣ (x : ℤ) := dvd_trans (Int.natCast_dvd_natCast.mpr hp_g) (Int.gcd_dvd_left _ _)
      exact Int.natCast_dvd_natCast.mp h1
    have hp_z : (p : ℤ) ∣ z := dvd_trans (Int.natCast_dvd_natCast.mpr hp_g) (Int.gcd_dvd_right _ _)
    have hp_y : p ∣ y := by
      have h1 : (p : ℤ) ∣ (y : ℤ) := by
        rw [hy_eq]
        exact dvd_add (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hp_x) _) (dvd_mul_of_dvd_right hp_z _)
      exact Int.natCast_dvd_natCast.mp h1
    exact hp_pr.not_dvd_one (hcop ▸ Nat.dvd_gcd hp_x hp_y)

open Classical in
lemma KA_herm {J k D Y : ℕ} {V : ℝ} {η : ℝ → ℝ}
    (_hD : 1 ≤ D)
    {A_Y : Finset ℕ}
    {H_min : ℤ → ℕ → ℕ → ℂ} (hHmin_symm : ∀ t a b, H_min (-t) b a = star (H_min t a b))
    {goodState : ℕ → ℝ → Prop} [∀ c r, Decidable (goodState c r)] {r_fib : (ℕ × ℕ) → ℝ}
    (u u' : (ℕ × ℕ) × ℕ) :
    let K_T := fun (u u' : (ℕ × ℕ) × ℕ) =>
      let d := Nat.gcd u.2 u'.2
      let b := u.2 / d
      let a := u'.2 / d
      let detv : ℤ := (u.1.1 : ℤ) * (u'.1.2 : ℤ) - (u.1.2 : ℤ) * (u'.1.1 : ℤ)
      if b ∈ A_Y ∧ a ∈ A_Y ∧ D ≤ d ∧ d < 2 * D ∧ (d : ℤ) ∣ detv then
        (((1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) * ((D : ℝ) / (d : ℝ)) *
          η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ))) : ℂ) *
          H_min (detv / (d : ℤ)) a b
      else 0
    let K_A := fun (u u' : (ℕ × ℕ) × ℕ) =>
      if goodState u.2 (r_fib u.1) ∧ goodState u'.2 (r_fib u'.1) then K_T u u' else 0
    K_A u' u = star (K_A u u') := by
  intro K_T K_A
  dsimp only [K_A, K_T]
  by_cases hg : goodState u.2 (r_fib u.1) ∧ goodState u'.2 (r_fib u'.1)
  · simp only [hg.1, hg.2, and_self, ↓reduceIte]
    set d := Nat.gcd u.2 u'.2
    have hd_symm : Nat.gcd u'.2 u.2 = d := Nat.gcd_comm u'.2 u.2
    set detv : ℤ := (u.1.1 : ℤ) * (u'.1.2 : ℤ) - (u.1.2 : ℤ) * (u'.1.1 : ℤ)
    have hdet_symm : (u'.1.1 : ℤ) * (u.1.2 : ℤ) - (u'.1.2 : ℤ) * (u.1.1 : ℤ) = -detv := by
      dsimp only [detv]; ring
    simp only [hd_symm, hdet_symm]
    by_cases hcond : u.2 / d ∈ A_Y ∧ u'.2 / d ∈ A_Y ∧ D ≤ d ∧ d < 2 * D ∧ (d : ℤ) ∣ detv
    · have hneg_dvd : (d : ℤ) ∣ (-detv) := dvd_neg.mpr hcond.2.2.2.2
      simp only [hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2.1, hcond.2.2.2.2, hneg_dvd,
        and_self, ↓reduceIte]
      have hd0 : (d : ℤ) ≠ 0 := by have := hcond.2.2.1; omega
      have hdiv_neg : (-detv) / (d : ℤ) = -(detv / (d : ℤ)) := by
        rcases hcond.2.2.2.2 with ⟨w, hw⟩
        rw [hw, show -((d : ℤ) * w) = (d : ℤ) * (-w) by ring,
          Int.mul_ediv_cancel_left _ hd0, Int.mul_ediv_cancel_left _ hd0]
      rw [hdiv_neg, hHmin_symm (detv / (d : ℤ)) (u'.2 / d) (u.2 / d)]
      simp only [star_mul', star_div₀, star_pow, Complex.star_def, Complex.conj_ofReal]
      ring
    · have hcond' : ¬ (u'.2 / d ∈ A_Y ∧ u.2 / d ∈ A_Y ∧ D ≤ d ∧ d < 2 * D ∧ (d : ℤ) ∣ (-detv)) := by
        intro hc; exact hcond ⟨hc.2.1, hc.1, hc.2.2.1, hc.2.2.2.1, dvd_neg.mp hc.2.2.2.2⟩
      simp only [hcond, hcond', ↓reduceIte, star_zero]
  · have hg' : ¬ (goodState u'.2 (r_fib u'.1) ∧ goodState u.2 (r_fib u.1)) :=
      fun h => hg ⟨h.2, h.1⟩
    simp only [hg, hg', ↓reduceIte, star_zero]

open Classical in
lemma norm_avgM_le {B : ℝ} (_hB : 0 ≤ B) (M_R : ℝ → ℝ → ℝ → ℂ)
    (hMR : ∀ s ∈ Set.Icc (1 : ℝ) 16, ∀ t₀ ∈ Set.Icc (1 : ℝ) 2, ∀ r_tilde ∈ Set.Icc (0 : ℝ) 1,
      ‖M_R s t₀ r_tilde‖ ≤ B) :
    ‖((6 / Real.pi ^ 2 : ℝ) : ℂ) *
      MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Icc (1 : ℝ) 16))
        (fun s : ℝ =>
          MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Icc (1 : ℝ) 2))
            (fun t₀ : ℝ =>
              MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))
                (fun r_tilde : ℝ => M_R s t₀ r_tilde)))‖ ≤ 15 * B := by
  have hpi_le : |6 / Real.pi ^ 2| ≤ 1 := by
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hpi2 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith only [hpi3]
    rw [abs_of_nonneg (div_nonneg (by norm_num) (sq_nonneg _)), div_le_one (by linarith only [hpi2])]
    linarith only [hpi2]
  have hinner1 : ∀ s ∈ Set.Icc (1 : ℝ) 16, ∀ t₀ ∈ Set.Icc (1 : ℝ) 2,
      ‖MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))
        (fun r_tilde : ℝ => M_R s t₀ r_tilde)‖ ≤ B := by
    intro s hs t₀ ht₀
    have h1 := MeasureTheory.norm_integral_le_of_norm_le_const
      (μ := MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) (C := B)
      (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Icc (hMR s hs t₀ ht₀))
    rw [MeasureTheory.Measure.real_def, MeasureTheory.Measure.restrict_apply_univ,
      Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal zero_le_one, mul_one] at h1
    exact h1
  have hinner2 : ∀ s ∈ Set.Icc (1 : ℝ) 16,
      ‖MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Icc (1 : ℝ) 2))
        (fun t₀ : ℝ =>
          MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))
            (fun r_tilde : ℝ => M_R s t₀ r_tilde))‖ ≤ B := by
    intro s hs
    have h1 := MeasureTheory.norm_integral_le_of_norm_le_const
      (μ := MeasureTheory.volume.restrict (Set.Icc (1 : ℝ) 2)) (C := B)
      (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Icc (hinner1 s hs))
    rw [MeasureTheory.Measure.real_def, MeasureTheory.Measure.restrict_apply_univ,
      Real.volume_Icc, show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.toReal_ofReal zero_le_one,
      mul_one] at h1
    exact h1
  have houter :
      ‖MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Icc (1 : ℝ) 16))
        (fun s : ℝ =>
          MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Icc (1 : ℝ) 2))
            (fun t₀ : ℝ =>
              MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))
                (fun r_tilde : ℝ => M_R s t₀ r_tilde)))‖ ≤ 15 * B := by
    have h1 := MeasureTheory.norm_integral_le_of_norm_le_const
      (μ := MeasureTheory.volume.restrict (Set.Icc (1 : ℝ) 16)) (C := B)
      (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Icc hinner2)
    rw [MeasureTheory.Measure.real_def, MeasureTheory.Measure.restrict_apply_univ,
      Real.volume_Icc, show (16 : ℝ) - 1 = 15 by norm_num,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 15), mul_comm] at h1
    exact h1
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc |6 / Real.pi ^ 2| * ‖MeasureTheory.integral _ _‖
      ≤ 1 * (15 * B) := mul_le_mul hpi_le houter (norm_nonneg _) zero_le_one
    _ = 15 * B := one_mul _

end KcThm16.MinRed
