import Mathlib
import Conjectures.Goldbach.KcTargetThm26BilinearV2.Minor.Red.Excision
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Weighted.Defs

/-! Excision for the square over the cofactors of both signs (owner KTw).  Forks of
`exact_arc_split_coprime` (Minor/Red/Common.lean), `diag_bmn_eq_ars_count_le`,
`excision_core_pt`, `excision_B1_bound` and `excision_abs_part` (Minor/Red/Excision.lean) of
KcTargetThm26BilinearV2 (origin/main), following step (2) of the proof of Proposition 10.3(i):
the cofactor condition `∃ q ∈ [1,N], N - mn = aq ∧ N - rs = bq` (natural subtraction) becomes
`CommonCof` (integer cofactors in `[-4N, 4N]`), the cofactor sums run over `[-4N, 4N]`, and
condition (c) `mn < N` becomes `mn ≤ 4N` (for the diagonal count `8 ≤ Y` is assumed instead of
`2 ≤ Y`).  For coprime `a, b` the new condition is still equivalent to the determinant equation
`bmn - ars = (b - a)N`. -/

noncomputable section

open scoped BigOperators
open Finset

namespace KcSec10.W

open KcThm26.MinRed

open Classical in
lemma exact_arc_split_coprime_pm {H Y a b m n r s : ℕ}
    {ψ : ℝ → ℝ} (hψ1 : ∀ u, |u| ≤ 4 → ψ u = 1)
    {M_arc : Set ℝ} (hM_meas : MeasurableSet M_arc) (hM_sub : M_arc ⊆ Set.Icc (0 : ℝ) 1)
    (hY : 1 ≤ Y) (hH : 1 ≤ H)
    (haY : Y ≤ a ∧ a ≤ 4 * Y) (hbY : Y ≤ b ∧ b ≤ 4 * Y)
    (hmn : m * n ≤ 4 * H) (hrs : r * s ≤ 4 * H) (hcop : Nat.Coprime a b) :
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
    (if CommonCof H a b m n r s then (1 : ℂ) else 0) -
        H_maj = H_min := by
  classical
  intro m_arc t H_maj H_min
  -- First show equivalence: (∃ q ∈ Icc 1 H, H - m*n = a*q ∧ H - r*s = b*q) ↔ t = H * (b - a)
  have hiff : CommonCof H a b m n r s ↔ t = (H : ℤ) * ((b : ℤ) - (a : ℤ)) := by
    constructor
    · rintro ⟨q, _, h1z, h2z⟩
      dsimp only [t]
      linear_combination (a : ℤ) * h2z - (b : ℤ) * h1z
    · intro ht
      have heq_z : (b : ℤ) * ((H : ℤ) - (m : ℤ) * n) = (a : ℤ) * ((H : ℤ) - (r : ℤ) * s) := by
        dsimp only [t] at ht; linear_combination -ht
      have hcopz : IsCoprime (a : ℤ) (b : ℤ) := Nat.Coprime.isCoprime hcop
      have ha_dvd : (a : ℤ) ∣ ((H : ℤ) - (m : ℤ) * n) * (b : ℤ) :=
        ⟨(H : ℤ) - (r : ℤ) * s, by linear_combination heq_z⟩
      obtain ⟨q, hq⟩ := hcopz.dvd_of_dvd_mul_right ha_dvd
      have ha_pos : (0 : ℤ) < (a : ℤ) := by exact_mod_cast (by omega : 0 < a)
      have hbq : (H : ℤ) - (r : ℤ) * s = (b : ℤ) * q := by
        have h : (a : ℤ) * ((H : ℤ) - (r : ℤ) * s) = (a : ℤ) * ((b : ℤ) * q) := by
          linear_combination -heq_z + (b : ℤ) * hq
        exact mul_left_cancel₀ ha_pos.ne' h
      have hmn_z : (m : ℤ) * (n : ℤ) ≤ 4 * (H : ℤ) := by exact_mod_cast hmn
      have hmn0 : 0 ≤ (m : ℤ) * (n : ℤ) := by positivity
      have hH0 : (0 : ℤ) ≤ (H : ℤ) := by positivity
      refine ⟨q, Finset.mem_Icc.mpr ⟨?_, ?_⟩, hq, hbq⟩
      · by_contra hlt
        push Not at hlt
        nlinarith
      · by_contra hlt
        push Not at hlt
        nlinarith
  have hdisj : Disjoint M_arc m_arc := disjoint_sdiff_self_right
  have hunion : M_arc ∪ m_arc = Set.Icc (0 : ℝ) 1 := Set.union_sdiff_cancel hM_sub
  have hm_meas : MeasurableSet m_arc := measurableSet_Icc.diff hM_meas
  by_cases hH_dvd : (H : ℤ) ∣ t
  · set k_t : ℤ := t / (H : ℤ) - (b : ℤ) + (a : ℤ)
    have hcont : Continuous (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) * (k_t : ℂ))) := by
      fun_prop
    have hint_Icc : MeasureTheory.IntegrableOn
        (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) * (k_t : ℂ)))
        (Set.Icc (0 : ℝ) 1) MeasureTheory.volume :=
      hcont.continuousOn.integrableOn_Icc
    have hsum_int :
        MeasureTheory.integral (MeasureTheory.volume.restrict M_arc)
            (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) * (k_t : ℂ))) +
          MeasureTheory.integral (MeasureTheory.volume.restrict m_arc)
            (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) * (k_t : ℂ))) =
          if k_t = 0 then 1 else 0 := by
      rw [← MeasureTheory.setIntegral_union hdisj hm_meas (hint_Icc.mono_set hM_sub)
          (hint_Icc.mono_set Set.sdiff_subset), hunion]
      exact fourier_orthogonality_Icc k_t
    have hk0 : k_t = 0 ↔ t = (H : ℤ) * ((b : ℤ) - (a : ℤ)) := by
      rcases hH_dvd with ⟨w, hw⟩
      have hH0 : (H : ℤ) ≠ 0 := by omega
      have hdiv : t / (H : ℤ) = w := by rw [hw, Int.mul_ediv_cancel_left _ hH0]
      have hk_eq : k_t = w - (b : ℤ) + (a : ℤ) := by dsimp only [k_t]; rw [hdiv]
      rw [hk_eq, hw]
      constructor
      · intro h
        have hw_eq : w = (b : ℤ) - (a : ℤ) := by linarith
        rw [hw_eq]
      · intro h
        have hw_eq : w = (b : ℤ) - (a : ℤ) := mul_left_cancel₀ hH0 h
        linarith
    dsimp only [H_maj, H_min]
    simp only [hH_dvd, ↓reduceIte]
    by_cases hkt : k_t = 0
    · have ht_eq : t = (H : ℤ) * ((b : ℤ) - (a : ℤ)) := hk0.mp hkt
      have hcond : CommonCof H a b m n r s := hiff.mpr ht_eq
      simp only [hcond, ↓reduceIte]
      have hψ_eq : ψ ((t : ℝ) / ((H : ℝ) * (Y : ℝ))) = 1 := by
        apply hψ1
        have ht_r : (t : ℝ) = (H : ℝ) * ((b : ℝ) - (a : ℝ)) := by exact_mod_cast ht_eq
        rw [ht_r]
        have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
        have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY
        have hsimp : (H : ℝ) * ((b : ℝ) - (a : ℝ)) / ((H : ℝ) * (Y : ℝ)) =
            ((b : ℝ) - (a : ℝ)) / (Y : ℝ) := by field_simp [hHpos.ne', hYpos.ne']
        rw [hsimp, abs_div, abs_of_pos hYpos, div_le_iff₀ hYpos, abs_le]
        have ha1 : (Y : ℝ) ≤ (a : ℝ) := by exact_mod_cast haY.1
        have ha2 : (a : ℝ) ≤ 4 * (Y : ℝ) := by exact_mod_cast haY.2
        have hb1 : (Y : ℝ) ≤ (b : ℝ) := by exact_mod_cast hbY.1
        have hb2 : (b : ℝ) ≤ 4 * (Y : ℝ) := by exact_mod_cast hbY.2
        constructor <;> linarith
      rw [hψ_eq]
      simp only [Complex.ofReal_one, one_mul]
      simp only [hkt, ↓reduceIte] at hsum_int
      have hkt' : t / (H : ℤ) - (b : ℤ) + (a : ℤ) = 0 := hkt
      rw [hkt']
      linear_combination -hsum_int
    · have hnot : ¬ (CommonCof H a b m n r s) := by
        intro hc; exact hkt (hk0.mpr (hiff.mp hc))
      simp only [hnot, ↓reduceIte]
      simp only [hkt, ↓reduceIte] at hsum_int
      have hmul := congrArg (fun z : ℂ => ((ψ ((t : ℝ) / ((H : ℝ) * (Y : ℝ))) : ℝ) : ℂ) * z) hsum_int
      simp only [mul_add, mul_zero] at hmul
      change (0 : ℂ) - ((ψ ((t : ℝ) / ((H : ℝ) * (Y : ℝ))) : ℝ) : ℂ) *
          MeasureTheory.integral (MeasureTheory.volume.restrict M_arc)
            (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) * (k_t : ℂ))) =
        ((ψ ((t : ℝ) / ((H : ℝ) * (Y : ℝ))) : ℝ) : ℂ) *
          MeasureTheory.integral (MeasureTheory.volume.restrict m_arc)
            (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) * (k_t : ℂ)))
      linear_combination -hmul
  · have hnot : ¬ (CommonCof H a b m n r s) := by
      intro hc
      have ht := hiff.mp hc
      exact hH_dvd ⟨(b : ℤ) - (a : ℤ), ht⟩
    dsimp only [H_maj, H_min]
    simp only [hnot, hH_dvd, ↓reduceIte, sub_zero]

lemma diag_bmn_eq_ars_count_le_pm
    {H M N₀ M₁ M₂ N₁ N₂ Y a b : ℕ} (I_M : Finset ℕ)
    (hIM_sub : I_M ⊆ Finset.Ioc M₁ M₂)
    (hM1 : M ≤ M₁) (hM12 : M₁ ≤ M₂) (hM2 : M₂ ≤ 2 * M)
    (hN01 : N₀ ≤ N₁) (hN12 : N₁ ≤ N₂) (hN2 : N₂ ≤ 2 * N₀)
    (hMN : M₂ * N₂ ≤ 4 * H) (hHpos : 1 ≤ H) (hY8 : 8 ≤ Y)
    (haY : Y ≤ a) (hbY : Y ≤ b) (hcop : Nat.Coprime a b)
    (hcop_am : ∀ m ∈ I_M, Nat.Coprime a m) (hcop_br : ∀ r ∈ I_M, Nat.Coprime b r) :
    let I_N := Finset.Ioc N₁ N₂
    (∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
      (if b * m * n = a * r * s then (1 : ℝ) else 0)) ≤
      4 * (M : ℝ) * (N₀ : ℝ) / (Y : ℝ) * (Real.log (2 * (H : ℝ)) + 1) ^ 4 := by
  intro I_N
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
      have hnI := Finset.mem_Ioc.mp hn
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
  have hlogX : Real.log (max (X' : ℝ) 1) + 1 ≤ Real.log (2 * (H : ℝ)) + 1 := by
    have hmax_le : max (X' : ℝ) 1 ≤ 2 * (H : ℝ) := by
      refine max_le ?_ (by exact_mod_cast (by omega : 1 ≤ 2 * H))
      have hX_le2H : X' ≤ 2 * H := by
        have hMN_le : M * N₀ ≤ 4 * H := (Nat.mul_le_mul hM1 hN01).trans
          ((Nat.mul_le_mul hM12 hN12).trans hMN)
        have h1 : 4 * M * N₀ / Y ≤ 4 * M * N₀ / 8 := Nat.div_le_div_left hY8 (by norm_num)
        have h4MN : 4 * M * N₀ = 4 * (M * N₀) := by ring
        rw [h4MN] at h1
        dsimp only [X']
        rw [h4MN]
        omega
      exact_mod_cast hX_le2H
    have hlg := Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hmax_le
    linarith
  have hpow4 : (Real.log (max (X' : ℝ) 1) + 1) ^ 4 ≤ (Real.log (2 * (H : ℝ)) + 1) ^ 4 :=
    pow_le_pow_left₀ (by have : (0 : ℝ) ≤ Real.log (max (X' : ℝ) 1) := Real.log_nonneg (le_max_right _ _); linarith)
      hlogX 4
  calc (Sol.card : ℝ)
      ≤ ∑ k ∈ Finset.Icc 1 X', ((k.divisors.card : ℝ)) ^ 2 := by
          have : (Sol.card : ℝ) ≤ ((∑ k ∈ Finset.Icc 1 X', (k.divisors.card) ^ 2 : ℕ) : ℝ) := by
            exact_mod_cast hSol_card
          simpa [Nat.cast_sum, Nat.cast_pow] using this
    _ ≤ (X' : ℝ) * (Real.log (max (X' : ℝ) 1) + 1) ^ 4 := htau
    _ ≤ (4 * (M : ℝ) * (N₀ : ℝ) / (Y : ℝ)) * (Real.log (2 * (H : ℝ)) + 1) ^ 4 :=
          mul_le_mul hX'_le hpow4 (by positivity) (by positivity)

open Classical in
lemma excision_core_pt_pm {H Y a b m r n s : ℕ} {z V_arc : ℝ}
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
    let indQ : ℂ := if CommonCof H a b m n r s then 1 else 0
    let indQR : ℝ := if CommonCof H a b m n r s then 1 else 0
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
  · have hsplit := exact_arc_split_coprime_pm hψ1 hM_meas hM_sub hY1 hH haY hbY hmn hrs hcop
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
            have hp_H : p ∣ H := by
              have hz : (p : ℤ) ∣ (H : ℤ) := by
                have hHeq : (H : ℤ) = (r : ℤ) * s + (b : ℤ) * q := by linear_combination h2
                rw [hHeq]
                exact dvd_add (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hp_s) _)
                  (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hp_b) _)
              exact Int.natCast_dvd_natCast.mp hz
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
            have hp_H : p ∣ H := by
              have hz : (p : ℤ) ∣ (H : ℤ) := by
                have hHeq : (H : ℤ) = (m : ℤ) * n + (a : ℤ) * q := by linear_combination h1
                rw [hHeq]
                exact dvd_add (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hp_n) _)
                  (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hp_a) _)
              exact Int.natCast_dvd_natCast.mp hz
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

open Classical in
lemma excision_B1_bound_pm {H k M N₀ Y : ℕ} {T : ℝ}
    (hYpos : (0 : ℝ) < (Y : ℝ)) (A_Y I_M I_N : Finset ℕ) (N_q : ℕ → ℤ → ℝ)
    (hAY_card : (A_Y.card : ℝ) ≤ 4 * (Y : ℝ))
    (hcount_div : ∀ a ∈ A_Y,
      ((A_Y.filter (fun b => ¬ Nat.Coprime a b)).card : ℝ) ≤ 4 * (k : ℝ) * (Y : ℝ) * Real.exp (-T))
    (hNq_sq : ∀ a ∈ A_Y, ∑ q ∈ Finset.Icc (-(4 * (H : ℤ))) (4 * (H : ℤ)), (N_q a q) ^ 2 ≤
      16 * (M : ℝ) * (N₀ : ℝ) * (Real.log (2 * (H : ℝ)) + 1) ^ 2 / (Y : ℝ))
    (hindQ : ∀ a ∈ A_Y, ∀ b ∈ A_Y,
      (∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
        (if CommonCof H a b m n r s then (1 : ℝ) else 0)) =
      ∑ q ∈ Finset.Icc (-(4 * (H : ℤ))) (4 * (H : ℤ)), N_q a q * N_q b q) :
    (∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
      (if ¬ Nat.Coprime a b then
        (if CommonCof H a b m n r s then (1 : ℝ) else 0)
      else 0)) ≤
      256 * (k : ℝ) * (M : ℝ) * (N₀ : ℝ) * (Y : ℝ) *
        (Real.log (2 * (H : ℝ)) + 1) ^ 2 * Real.exp (-T) := by
  have hstep1 :
      (∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
        (if ¬ Nat.Coprime a b then
          (if CommonCof H a b m n r s then (1 : ℝ) else 0)
        else 0)) =
      ∑ a ∈ A_Y, ∑ b ∈ A_Y,
        (if ¬ Nat.Coprime a b then ∑ q ∈ Finset.Icc (-(4 * (H : ℤ))) (4 * (H : ℤ)), N_q a q * N_q b q else 0) := by
    refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
    by_cases hcop : Nat.Coprime a b
    · simp only [eq_true hcop, not_true_eq_false, ↓reduceIte, Finset.sum_const_zero]
    · simp only [eq_false hcop, not_false_eq_true, ↓reduceIte]
      exact hindQ a ha b hb
  rw [hstep1]
  have hamgm : ∀ a ∈ A_Y, ∀ b ∈ A_Y,
      (if ¬ Nat.Coprime a b then ∑ q ∈ Finset.Icc (-(4 * (H : ℤ))) (4 * (H : ℤ)), N_q a q * N_q b q else 0) ≤
        (1 / 2 : ℝ) * (if ¬ Nat.Coprime a b then ∑ q ∈ Finset.Icc (-(4 * (H : ℤ))) (4 * (H : ℤ)), (N_q a q) ^ 2 else 0) +
        (1 / 2 : ℝ) * (if ¬ Nat.Coprime a b then ∑ q ∈ Finset.Icc (-(4 * (H : ℤ))) (4 * (H : ℤ)), (N_q b q) ^ 2 else 0) := by
    intro a _ b _
    by_cases hcop : Nat.Coprime a b
    · simp only [eq_true hcop, not_true_eq_false, ↓reduceIte]; linarith
    · simp only [eq_false hcop, not_false_eq_true, ↓reduceIte]
      have hq : ∀ q ∈ Finset.Icc (-(4 * (H : ℤ))) (4 * (H : ℤ)), N_q a q * N_q b q ≤
          (1 / 2 : ℝ) * (N_q a q) ^ 2 + (1 / 2 : ℝ) * (N_q b q) ^ 2 :=
        fun q _ => by nlinarith only [sq_nonneg (N_q a q - N_q b q)]
      calc ∑ q ∈ Finset.Icc (-(4 * (H : ℤ))) (4 * (H : ℤ)), N_q a q * N_q b q
          ≤ ∑ q ∈ Finset.Icc (-(4 * (H : ℤ))) (4 * (H : ℤ)), ((1 / 2 : ℝ) * (N_q a q) ^ 2 + (1 / 2 : ℝ) * (N_q b q) ^ 2) :=
            Finset.sum_le_sum hq
        _ = (1 / 2 : ℝ) * ∑ q ∈ Finset.Icc (-(4 * (H : ℤ))) (4 * (H : ℤ)), (N_q a q) ^ 2 +
              (1 / 2 : ℝ) * ∑ q ∈ Finset.Icc (-(4 * (H : ℤ))) (4 * (H : ℤ)), (N_q b q) ^ 2 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hhalf :
      ∑ a ∈ A_Y, ∑ b ∈ A_Y,
        (if ¬ Nat.Coprime a b then ∑ q ∈ Finset.Icc (-(4 * (H : ℤ))) (4 * (H : ℤ)), (N_q a q) ^ 2 else 0) ≤
      256 * (k : ℝ) * (M : ℝ) * (N₀ : ℝ) * (Y : ℝ) *
        (Real.log (2 * (H : ℝ)) + 1) ^ 2 * Real.exp (-T) := by
    have hper_a : ∀ a ∈ A_Y,
        ∑ b ∈ A_Y, (if ¬ Nat.Coprime a b then ∑ q ∈ Finset.Icc (-(4 * (H : ℤ))) (4 * (H : ℤ)), (N_q a q) ^ 2 else 0) ≤
          64 * (k : ℝ) * (M : ℝ) * (N₀ : ℝ) *
            (Real.log (2 * (H : ℝ)) + 1) ^ 2 * Real.exp (-T) := by
      intro a ha
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hprod := mul_le_mul (hcount_div a ha) (hNq_sq a ha)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      have heq : (4 * (k : ℝ) * (Y : ℝ) * Real.exp (-T)) *
          (16 * (M : ℝ) * (N₀ : ℝ) * (Real.log (2 * (H : ℝ)) + 1) ^ 2 / (Y : ℝ)) =
          64 * (k : ℝ) * (M : ℝ) * (N₀ : ℝ) * (Real.log (2 * (H : ℝ)) + 1) ^ 2 * Real.exp (-T) := by
        field_simp [hYpos.ne']; ring
      linarith only [hprod, heq]
    calc
      ∑ a ∈ A_Y, ∑ b ∈ A_Y, (if ¬ Nat.Coprime a b then ∑ q ∈ Finset.Icc (-(4 * (H : ℤ))) (4 * (H : ℤ)), (N_q a q) ^ 2 else 0)
          ≤ ∑ _a ∈ A_Y, (64 * (k : ℝ) * (M : ℝ) * (N₀ : ℝ) *
              (Real.log (2 * (H : ℝ)) + 1) ^ 2 * Real.exp (-T)) := Finset.sum_le_sum hper_a
      _ = (A_Y.card : ℝ) * (64 * (k : ℝ) * (M : ℝ) * (N₀ : ℝ) *
            (Real.log (2 * (H : ℝ)) + 1) ^ 2 * Real.exp (-T)) := by simp
      _ ≤ (4 * (Y : ℝ)) * (64 * (k : ℝ) * (M : ℝ) * (N₀ : ℝ) *
            (Real.log (2 * (H : ℝ)) + 1) ^ 2 * Real.exp (-T)) :=
            mul_le_mul_of_nonneg_right hAY_card (by positivity)
      _ = 256 * (k : ℝ) * (M : ℝ) * (N₀ : ℝ) * (Y : ℝ) *
            (Real.log (2 * (H : ℝ)) + 1) ^ 2 * Real.exp (-T) := by ring
  have hsym :
      ∑ a ∈ A_Y, ∑ b ∈ A_Y, (if ¬ Nat.Coprime a b then ∑ q ∈ Finset.Icc (-(4 * (H : ℤ))) (4 * (H : ℤ)), (N_q b q) ^ 2 else 0) =
      ∑ a ∈ A_Y, ∑ b ∈ A_Y, (if ¬ Nat.Coprime a b then ∑ q ∈ Finset.Icc (-(4 * (H : ℤ))) (4 * (H : ℤ)), (N_q a q) ^ 2 else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
    simp only [Nat.coprime_comm]
  calc
    ∑ a ∈ A_Y, ∑ b ∈ A_Y, (if ¬ Nat.Coprime a b then ∑ q ∈ Finset.Icc (-(4 * (H : ℤ))) (4 * (H : ℤ)), N_q a q * N_q b q else 0)
        ≤ ∑ a ∈ A_Y, ∑ b ∈ A_Y,
            ((1 / 2 : ℝ) * (if ¬ Nat.Coprime a b then ∑ q ∈ Finset.Icc (-(4 * (H : ℤ))) (4 * (H : ℤ)), (N_q a q) ^ 2 else 0) +
             (1 / 2 : ℝ) * (if ¬ Nat.Coprime a b then ∑ q ∈ Finset.Icc (-(4 * (H : ℤ))) (4 * (H : ℤ)), (N_q b q) ^ 2 else 0)) :=
          Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => hamgm a ha b hb
    _ = (1 / 2 : ℝ) * (∑ a ∈ A_Y, ∑ b ∈ A_Y, (if ¬ Nat.Coprime a b then ∑ q ∈ Finset.Icc (-(4 * (H : ℤ))) (4 * (H : ℤ)), (N_q a q) ^ 2 else 0)) +
        (1 / 2 : ℝ) * (∑ a ∈ A_Y, ∑ b ∈ A_Y, (if ¬ Nat.Coprime a b then ∑ q ∈ Finset.Icc (-(4 * (H : ℤ))) (4 * (H : ℤ)), (N_q b q) ^ 2 else 0)) := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = ∑ a ∈ A_Y, ∑ b ∈ A_Y, (if ¬ Nat.Coprime a b then ∑ q ∈ Finset.Icc (-(4 * (H : ℤ))) (4 * (H : ℤ)), (N_q a q) ^ 2 else 0) := by
          rw [hsym]; ring
    _ ≤ _ := hhalf

open Classical in


open Classical in
lemma excision_abs_part_pm
    {H M N₀ Y : ℕ} {L C_β A₀ V_arc : ℝ}
    {ψ : ℝ → ℝ} (hψ1 : ∀ u, |u| ≤ 4 → ψ u = 1) (hψ01 : ∀ u, 0 ≤ ψ u ∧ ψ u ≤ 1)
    {M_arc : Set ℝ} (hM_meas : MeasurableSet M_arc) (hM_sub : M_arc ⊆ Set.Icc (0 : ℝ) 1)
    (hV_arc_nn : 0 ≤ V_arc) (hM_vol : MeasureTheory.volume M_arc ≤ ENNReal.ofReal V_arc)
    (hV_eq : V_arc = 16 * L ^ (3 * A₀) / (Y : ℝ))
    (hH1 : 1 ≤ H) (hY1 : 1 ≤ Y) (hLpos : 0 < L) (hL3A₀_ge1 : 1 ≤ L ^ (3 * A₀))
    (hlog2H_sq_le4 : (Real.log (2 * (H : ℝ)) + 1) ^ 2 ≤ (Real.log (2 * (H : ℝ)) + 1) ^ 4)
    (A_Y I_M I_N : Finset ℕ)
    (hAY_card : (A_Y.card : ℝ) ≤ 4 * (Y : ℝ))
    (hAY_range : ∀ a ∈ A_Y, Y ≤ a ∧ a ≤ 4 * Y)
    (hmn_lt_H : ∀ m ∈ I_M, ∀ n ∈ I_N, m * n ≤ 4 * H)
    (wt : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℂ) (hwt_bd : ∀ a b m r n s, ‖wt a b m r n s‖ ≤ L ^ (2 * C_β))
    (N_q : ℕ → ℤ → ℝ)
    (hNq_sq_le : ∀ a ∈ A_Y, ∑ q ∈ Finset.Icc (-(4 * (H : ℤ))) (4 * (H : ℤ)), (N_q a q) ^ 2 ≤
      16 * (M : ℝ) * (N₀ : ℝ) * (Real.log (2 * (H : ℝ)) + 1) ^ 2 / (Y : ℝ))
    (hindQ_sum : ∀ a ∈ A_Y, ∀ b ∈ A_Y,
      (∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
        (if CommonCof H a b m n r s then (1 : ℝ) else 0)) =
      ∑ q ∈ Finset.Icc (-(4 * (H : ℤ))) (4 * (H : ℤ)), N_q a q * N_q b q)
    (hcongr_1 : ∀ a ∈ A_Y, ∀ b ∈ A_Y,
      (∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
        (if (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s ∧ 1 ∣ r * s then (1 : ℝ) else 0)) ≤
      4 * ((M : ℝ) * (N₀ : ℝ)) * (Real.log (2 * (H : ℝ)) + 1) ^ 4)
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
      1536 * (M : ℝ) * (N₀ : ℝ) * (Y : ℝ) * L ^ (2 * C_β + 3 * A₀) *
        (Real.log (2 * (H : ℝ)) + 1) ^ 4 := by
  intro m_arc H_min
  have hYpos : (0 : ℝ) < (Y : ℝ) := by positivity
  have hL2β_nn : 0 ≤ L ^ (2 * C_β) := Real.rpow_nonneg hLpos.le _
  have hL2β3A : L ^ (2 * C_β) * L ^ (3 * A₀) = L ^ (2 * C_β + 3 * A₀) := (Real.rpow_add hLpos _ _).symm
  let indQR : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ := fun a b m r n s =>
    if CommonCof H a b m n r s then 1 else 0
  have habs_pt : ∀ a ∈ A_Y, ∀ b ∈ A_Y, ∀ m ∈ I_M, ∀ r ∈ I_M, ∀ n ∈ I_N, ∀ s ∈ I_N,
      (if isPrim a b m r n s then
        ‖wt a b m r n s * H_min ((b : ℤ) * m * n - (a : ℤ) * r * s) a b‖ else 0) ≤
      L ^ (2 * C_β) * (indQR a b m r n s +
        (if (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s then V_arc else 0)) := by
    intro a ha b hb m hm r hr n hn s hs
    by_cases hpr : isPrim a b m r n s
    · simp only [hpr, ↓reduceIte, norm_mul]
      have hsplit := exact_arc_split_coprime_pm hψ1 hM_meas hM_sub hY1 hH1
        (hAY_range a ha) (hAY_range b hb) (hmn_lt_H m hm n hn) (hmn_lt_H r hr s hs)
        (hisPrim_cop a b m r n s hpr)
      have hmin_bd : ‖H_min ((b : ℤ) * m * n - (a : ℤ) * r * s) a b‖ ≤
          indQR a b m r n s + (if (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s then V_arc else 0) := by
        have h1 : H_min ((b : ℤ) * m * n - (a : ℤ) * r * s) a b =
            (if CommonCof H a b m n r s then (1 : ℂ) else 0) -
            (if (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s then
              ((ψ ((((b : ℤ) * m * n - (a : ℤ) * r * s : ℤ) : ℝ) / ((H : ℝ) * (Y : ℝ))) : ℝ) : ℂ) *
                MeasureTheory.integral (MeasureTheory.volume.restrict M_arc)
                  (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
                    (((((b : ℤ) * m * n - (a : ℤ) * r * s) / (H : ℤ) - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))
            else 0) := hsplit.symm
        rw [h1]
        have htri := norm_sub_le
          (if CommonCof H a b m n r s then (1 : ℂ) else 0)
          (if (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s then
            ((ψ ((((b : ℤ) * m * n - (a : ℤ) * r * s : ℤ) : ℝ) / ((H : ℝ) * (Y : ℝ))) : ℝ) : ℂ) *
              MeasureTheory.integral (MeasureTheory.volume.restrict M_arc)
                (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
                  (((((b : ℤ) * m * n - (a : ℤ) * r * s) / (H : ℤ) - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))
          else 0)
        have hind_norm : ‖if CommonCof H a b m n r s then (1 : ℂ) else 0‖ =
            indQR a b m r n s := by dsimp only [indQR]; split_ifs <;> simp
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
        256 * (M : ℝ) * (N₀ : ℝ) * (Y : ℝ) * (Real.log (2 * (H : ℝ)) + 1) ^ 2 := by
    have hrew : (∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N, indQR a b m r n s) =
        ∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ q ∈ Finset.Icc (-(4 * (H : ℤ))) (4 * (H : ℤ)), N_q a q * N_q b q :=
      Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => hindQ_sum a ha b hb
    rw [hrew]
    have hamgm : ∀ a ∈ A_Y, ∀ b ∈ A_Y,
        ∑ q ∈ Finset.Icc (-(4 * (H : ℤ))) (4 * (H : ℤ)), N_q a q * N_q b q ≤
          (1 / 2 : ℝ) * ∑ q ∈ Finset.Icc (-(4 * (H : ℤ))) (4 * (H : ℤ)), (N_q a q) ^ 2 +
          (1 / 2 : ℝ) * ∑ q ∈ Finset.Icc (-(4 * (H : ℤ))) (4 * (H : ℤ)), (N_q b q) ^ 2 := fun a _ b _ => by
      calc ∑ q ∈ Finset.Icc (-(4 * (H : ℤ))) (4 * (H : ℤ)), N_q a q * N_q b q
          ≤ ∑ q ∈ Finset.Icc (-(4 * (H : ℤ))) (4 * (H : ℤ)), ((1 / 2 : ℝ) * (N_q a q) ^ 2 + (1 / 2 : ℝ) * (N_q b q) ^ 2) :=
            Finset.sum_le_sum fun q _ => by nlinarith only [sq_nonneg (N_q a q - N_q b q)]
        _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    calc
      ∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ q ∈ Finset.Icc (-(4 * (H : ℤ))) (4 * (H : ℤ)), N_q a q * N_q b q
          ≤ ∑ a ∈ A_Y, ∑ b ∈ A_Y,
              ((1 / 2 : ℝ) * ∑ q ∈ Finset.Icc (-(4 * (H : ℤ))) (4 * (H : ℤ)), (N_q a q) ^ 2 +
               (1 / 2 : ℝ) * ∑ q ∈ Finset.Icc (-(4 * (H : ℤ))) (4 * (H : ℤ)), (N_q b q) ^ 2) :=
            Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => hamgm a ha b hb
      _ = (A_Y.card : ℝ) * ∑ a ∈ A_Y, ∑ q ∈ Finset.Icc (-(4 * (H : ℤ))) (4 * (H : ℤ)), (N_q a q) ^ 2 := by
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
            have h1 : ∑ a ∈ A_Y, ∑ _b ∈ A_Y, ∑ q ∈ Finset.Icc (-(4 * (H : ℤ))) (4 * (H : ℤ)), (N_q a q) ^ 2 =
                (A_Y.card : ℝ) * ∑ a ∈ A_Y, ∑ q ∈ Finset.Icc (-(4 * (H : ℤ))) (4 * (H : ℤ)), (N_q a q) ^ 2 := by
              simp [Finset.mul_sum]
            have h2 : ∑ _a ∈ A_Y, ∑ b ∈ A_Y, ∑ q ∈ Finset.Icc (-(4 * (H : ℤ))) (4 * (H : ℤ)), (N_q b q) ^ 2 =
                (A_Y.card : ℝ) * ∑ a ∈ A_Y, ∑ q ∈ Finset.Icc (-(4 * (H : ℤ))) (4 * (H : ℤ)), (N_q a q) ^ 2 := by simp
            linarith only [h1, h2]
      _ ≤ (4 * (Y : ℝ)) * ((4 * (Y : ℝ)) *
            (16 * (M : ℝ) * (N₀ : ℝ) * (Real.log (2 * (H : ℝ)) + 1) ^ 2 / (Y : ℝ))) := by
            have hsum_a : ∑ a ∈ A_Y, ∑ q ∈ Finset.Icc (-(4 * (H : ℤ))) (4 * (H : ℤ)), (N_q a q) ^ 2 ≤
                (4 * (Y : ℝ)) * (16 * (M : ℝ) * (N₀ : ℝ) * (Real.log (2 * (H : ℝ)) + 1) ^ 2 / (Y : ℝ)) := by
              calc ∑ a ∈ A_Y, ∑ q ∈ Finset.Icc (-(4 * (H : ℤ))) (4 * (H : ℤ)), (N_q a q) ^ 2
                  ≤ ∑ _a ∈ A_Y, (16 * (M : ℝ) * (N₀ : ℝ) * (Real.log (2 * (H : ℝ)) + 1) ^ 2 / (Y : ℝ)) :=
                    Finset.sum_le_sum hNq_sq_le
                _ = (A_Y.card : ℝ) * _ := by simp
                _ ≤ (4 * (Y : ℝ)) * _ := mul_le_mul_of_nonneg_right hAY_card
                      (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg M))
                        (Nat.cast_nonneg N₀)) (sq_nonneg _)) hYpos.le)
            exact mul_le_mul hAY_card hsum_a
              (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ = 256 * (M : ℝ) * (N₀ : ℝ) * (Y : ℝ) * (Real.log (2 * (H : ℝ)) + 1) ^ 2 := by
            field_simp [hYpos.ne']; ring
  have hA2 :
      (∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
        (if (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s then V_arc else 0)) ≤
        1024 * (M : ℝ) * (N₀ : ℝ) * (Y : ℝ) * L ^ (3 * A₀) * (Real.log (2 * (H : ℝ)) + 1) ^ 4 := by
    have hper_ab : ∀ a ∈ A_Y, ∀ b ∈ A_Y,
        (∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
          (if (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s then V_arc else 0)) ≤
          V_arc * (4 * ((M : ℝ) * (N₀ : ℝ)) * (Real.log (2 * (H : ℝ)) + 1) ^ 4) := by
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
    have hfac_nn : 0 ≤ V_arc * (4 * ((M : ℝ) * (N₀ : ℝ)) * (Real.log (2 * (H : ℝ)) + 1) ^ 4) :=
      mul_nonneg hV_arc_nn (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg M) (Nat.cast_nonneg N₀)))
        (pow_nonneg (by have : (0 : ℝ) ≤ Real.log (2 * (H : ℝ)) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * H)); linarith) 4))
    calc
      (∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
        (if (H : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s then V_arc else 0))
          ≤ ∑ _a ∈ A_Y, ∑ _b ∈ A_Y,
              V_arc * (4 * ((M : ℝ) * (N₀ : ℝ)) * (Real.log (2 * (H : ℝ)) + 1) ^ 4) :=
            Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => hper_ab a ha b hb
      _ = (A_Y.card : ℝ) * ((A_Y.card : ℝ) *
            (V_arc * (4 * ((M : ℝ) * (N₀ : ℝ)) * (Real.log (2 * (H : ℝ)) + 1) ^ 4))) := by simp
      _ ≤ (4 * (Y : ℝ)) * ((4 * (Y : ℝ)) *
            (V_arc * (4 * ((M : ℝ) * (N₀ : ℝ)) * (Real.log (2 * (H : ℝ)) + 1) ^ 4))) := by
            have h1 := mul_le_mul_of_nonneg_right hAY_card hfac_nn
            exact mul_le_mul hAY_card h1 (mul_nonneg (Nat.cast_nonneg _) hfac_nn) (by positivity)
      _ = 1024 * (M : ℝ) * (N₀ : ℝ) * (Y : ℝ) * L ^ (3 * A₀) *
            (Real.log (2 * (H : ℝ)) + 1) ^ 4 := by
            rw [hV_eq]; field_simp [hYpos.ne']; ring
  have hlog4_nn : 0 ≤ (Real.log (2 * (H : ℝ)) + 1) ^ 4 := by
    have : (0 : ℝ) ≤ Real.log (2 * (H : ℝ)) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * H))
    exact pow_nonneg (by linarith) 4
  have hA1' :
      (∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N, indQR a b m r n s) ≤
        256 * (M : ℝ) * (N₀ : ℝ) * (Y : ℝ) * L ^ (3 * A₀) * (Real.log (2 * (H : ℝ)) + 1) ^ 4 := by
    refine hA1.trans ?_
    have h1 : (Real.log (2 * (H : ℝ)) + 1) ^ 2 ≤ L ^ (3 * A₀) * (Real.log (2 * (H : ℝ)) + 1) ^ 4 := by
      calc (Real.log (2 * (H : ℝ)) + 1) ^ 2
          ≤ 1 * (Real.log (2 * (H : ℝ)) + 1) ^ 4 := by linarith only [hlog2H_sq_le4]
        _ ≤ L ^ (3 * A₀) * (Real.log (2 * (H : ℝ)) + 1) ^ 4 :=
              mul_le_mul_of_nonneg_right hL3A₀_ge1 hlog4_nn
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (mul_nonneg (mul_nonneg
      (by norm_num : (0 : ℝ) ≤ 256) (Nat.cast_nonneg M)) (Nat.cast_nonneg N₀)) hYpos.le)
    linarith only [h2]
  have h_nn_term : 0 ≤ (M : ℝ) * (N₀ : ℝ) * (Y : ℝ) * L ^ (3 * A₀) * (Real.log (2 * (H : ℝ)) + 1) ^ 4 :=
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
    _ ≤ L ^ (2 * C_β) * (1536 * (M : ℝ) * (N₀ : ℝ) * (Y : ℝ) * L ^ (3 * A₀) *
          (Real.log (2 * (H : ℝ)) + 1) ^ 4) :=
          mul_le_mul_of_nonneg_left (by linarith only [hA1', hA2, h_nn_term]) hL2β_nn
    _ = 1536 * (M : ℝ) * (N₀ : ℝ) * (Y : ℝ) * L ^ (2 * C_β + 3 * A₀) *
          (Real.log (2 * (H : ℝ)) + 1) ^ 4 := by
          calc L ^ (2 * C_β) * (1536 * (M : ℝ) * (N₀ : ℝ) * (Y : ℝ) * L ^ (3 * A₀) *
                  (Real.log (2 * (H : ℝ)) + 1) ^ 4)
              = 1536 * (M : ℝ) * (N₀ : ℝ) * (Y : ℝ) * (L ^ (2 * C_β) * L ^ (3 * A₀)) *
                  (Real.log (2 * (H : ℝ)) + 1) ^ 4 := by ring
            _ = _ := by rw [hL2β3A]

end KcSec10.W
