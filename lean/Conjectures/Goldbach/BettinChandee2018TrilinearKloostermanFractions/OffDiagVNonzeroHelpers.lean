import Mathlib
import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions.Common
import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions.IncompleteKloosterman
import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions.OffDiagDefs
import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions.OffDiagSetup

open Finset BigOperators

namespace BettinChandee

namespace OffDiagVNonzero

-- Section 1: Elementary arithmetic, modular inverse, and AP counting helpers

lemma coprime_of_dvds {a b c d : ℕ} (h : Nat.Coprime a b) (hc : c ∣ a) (hd : d ∣ b) :
    Nat.Coprime c d :=
  (h.coprime_dvd_left hc).coprime_dvd_right hd

private lemma eC_div_eq_of_modEq {x y : ℤ} {m : ℕ} (hm : 1 ≤ m) (h : x ≡ y [ZMOD (m : ℤ)]) :
    eC ((x : ℝ) / (m : ℝ)) = eC ((y : ℝ) / (m : ℝ)) := by
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp h.symm
  apply eC_eq_of_int_sub (k := k)
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have hkR : (x : ℝ) - (y : ℝ) = (m : ℝ) * (k : ℝ) := by exact_mod_cast hk
  field_simp [hm0]; linarith only [hkR]

private lemma invVal_cancel_left_mod {a b m : ℕ} (hm : 1 ≤ m)
    (ha : Nat.Coprime a m) (hb : Nat.Coprime b m) :
    invVal b m ≡ a * invVal (a * b) m [MOD m] := by
  have h2 : b * (a * invVal (a * b) m) ≡ 1 [MOD m] := by
    rw [show b * (a * invVal (a * b) m) = (a * b) * invVal (a * b) m by ring]
    exact invVal_mul_modEq hm (ha.mul_left hb)
  exact Nat.ModEq.cancel_left_of_coprime hb.symm ((invVal_mul_modEq hm hb).trans h2.symm)

private lemma invVal_modEq_of_dvd {a d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) (hdm : d ∣ m)
    (ha : Nat.Coprime a m) :
    invVal a d ≡ invVal a m [MOD d] :=
  Nat.ModEq.cancel_left_of_coprime (ha.coprime_dvd_right hdm).symm
    ((invVal_mul_modEq hd (ha.coprime_dvd_right hdm)).trans ((invVal_mul_modEq hm ha).of_dvd hdm).symm)

private lemma coprime_invVal_nz {a m : ℕ} (hm : 1 ≤ m) (ha : Nat.Coprime a m) :
    Nat.Coprime (invVal a m) m := by
  obtain ⟨z, hz⟩ := Nat.modEq_iff_dvd.mp (invVal_mul_modEq hm ha)
  refine Nat.coprime_of_dvd fun p hp hpi hpm => ?_
  have h1 : (p : ℤ) ∣ ((a * invVal a m : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr (dvd_mul_of_dvd_right hpi a)
  have h2 : (p : ℤ) ∣ (m : ℤ) * z := dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hpm) z
  have h3 : (1 : ℤ) = ((a * invVal a m : ℕ) : ℤ) + (m : ℤ) * z := by
    have hz' : (1 : ℤ) - ((a * invVal a m : ℕ) : ℤ) = (m : ℤ) * z := by simpa using hz
    linarith only [hz']
  exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp (by simpa [h3] using dvd_add h1 h2))

lemma mem_Lset_union_one_bounds {L : ℕ} {Lset : Finset ℕ} (hA : IsAmpSet L Lset)
    {x : ℕ} (hx : x ∈ Lset ∪ {1}) : 1 ≤ x ∧ x ≤ 2 * L := by
  have hL := hA.1
  rcases Finset.mem_union.mp hx with hLset | h1
  · exact ⟨isAmpSet_pos hA hLset, (hA.2 x hLset).2.1⟩
  · rw [Finset.mem_singleton.mp h1]; omega

private lemma int_coprime_dvd_of_dvd_mul_int_left {m : ℕ} {a d : ℤ}
    (hcop : Nat.Coprime m a.natAbs) (hdvd : (m : ℤ) ∣ a * d) : (m : ℤ) ∣ d := by
  rw [Int.natCast_dvd] at hdvd ⊢
  rw [Int.natAbs_mul] at hdvd
  exact hcop.dvd_of_dvd_mul_left hdvd

lemma card_linear_congr_le_gcd (M : ℕ) (hM : 1 ≤ M) (a r : ℤ) :
    ((Finset.range M).filter (fun c : ℕ => a * (c : ℤ) ≡ r [ZMOD (M : ℤ)])).card ≤
      Nat.gcd a.natAbs M := by
  set S := (Finset.range M).filter (fun c : ℕ => a * (c : ℤ) ≡ r [ZMOD (M : ℤ)])
  set g := Nat.gcd a.natAbs M
  by_cases hne : S.Nonempty
  · obtain ⟨c₀, hc₀⟩ := hne
    have hc₀_cong := (Finset.mem_filter.mp hc₀).2
    have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_right _ (by omega)
    set q := M / g
    have hqg : q * g = M := Nat.div_mul_cancel (Nat.gcd_dvd_right a.natAbs M)
    have hcop_q : Nat.Coprime q (a.natAbs / g) := (Nat.coprime_div_gcd_div_gcd hg_pos).symm
    have hsub : S ⊆ (Finset.range g).image (fun j => c₀ % q + q * j) := by
      intro c hc
      obtain ⟨hc_lt, hc_cong⟩ := Finset.mem_filter.mp hc
      obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp (hc_cong.trans hc₀_cong.symm).symm
      have hM_dvd : M ∣ a.natAbs * ((c : ℤ) - (c₀ : ℤ)).natAbs := by
        have h1 : (M : ℤ) ∣ a * ((c : ℤ) - (c₀ : ℤ)) := ⟨k, by linarith only [hk]⟩
        simpa only [Int.natAbs_mul] using Int.natCast_dvd.mp h1
      have hq_dvd_mul : q ∣ (a.natAbs / g) * ((c : ℤ) - (c₀ : ℤ)).natAbs := by
        refine (mul_dvd_mul_iff_left (by omega : g ≠ 0)).mp ?_
        rw [mul_comm g q, hqg, ← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]; exact hM_dvd
      have hq_dvd_diff : (q : ℤ) ∣ (c : ℤ) - (c₀ : ℤ) :=
        Int.natCast_dvd.mpr (hcop_q.dvd_of_dvd_mul_left hq_dvd_mul)
      have hc_mod : c ≡ c₀ [MOD q] := Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr
        (by obtain ⟨t, ht⟩ := hq_dvd_diff; exact ⟨-t, by linarith only [ht]⟩))
      refine Finset.mem_image.mpr ⟨c / q, Finset.mem_range.mpr
        (Nat.div_lt_of_lt_mul (hqg ▸ Finset.mem_range.mp hc_lt)), ?_⟩
      have hdiv := Nat.mod_add_div c q; rwa [hc_mod] at hdiv
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _

lemma card_dRange_le (D : ℕ) : (dRange D).card ≤ 2 * D := by
  have hsub : dRange D ⊆ (Finset.Icc 1 D).image (fun n : ℕ => (n : ℤ)) ∪
      (Finset.Icc 1 D).image (fun n : ℕ => -(n : ℤ)) := by
    intro d hd
    obtain ⟨hI, hne⟩ := Finset.mem_filter.mp hd
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hI
    by_cases hpos : 0 < d
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨d.natAbs, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨d.natAbs, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
  calc (dRange D).card
      ≤ _ := Finset.card_le_card hsub
    _ ≤ ((Finset.Icc 1 D).image (fun n : ℕ => (n : ℤ))).card +
        ((Finset.Icc 1 D).image (fun n : ℕ => -(n : ℤ))).card := Finset.card_union_le _ _
    _ ≤ (Finset.Icc 1 D).card + (Finset.Icc 1 D).card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = 2 * D := by simp; omega

lemma card_dRange_linear_congr_le (D g : ℕ) (a r : ℤ) (hcop : Nat.Coprime g a.natAbs) :
    ((dRange D).filter (fun d : ℤ => (g : ℤ) ∣ a * d - r)).card ≤ 2 * D / g + 1 := by
  set S := (dRange D).filter (fun d : ℤ => (g : ℤ) ∣ a * d - r)
  by_cases hne : S.Nonempty
  · obtain ⟨d₀, hd₀⟩ := hne
    have hd₀_I := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hd₀).1).1
    have hd₀_div := (Finset.mem_filter.mp hd₀).2
    set s₀ : ℕ := (d₀ + (D : ℤ)).toNat
    have hs₀_eq : (s₀ : ℤ) = d₀ + (D : ℤ) := Int.toNat_of_nonneg (by omega)
    have hsub : S ⊆ (Finset.range (2 * D / g + 1)).image (fun j : ℕ => ((s₀ % g + g * j : ℕ) : ℤ) - (D : ℤ)) := by
      intro d hd
      have hd_I := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1
      have hg_diff : (g : ℤ) ∣ d - d₀ := int_coprime_dvd_of_dvd_mul_int_left hcop
        (by convert dvd_sub (Finset.mem_filter.mp hd).2 hd₀_div using 1; ring)
      set s : ℕ := (d + (D : ℤ)).toNat
      have hs_eq : (s : ℤ) = d + (D : ℤ) := Int.toNat_of_nonneg (by omega)
      have hs_mod : s ≡ s₀ [MOD g] := Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr
        (by rw [hs_eq, hs₀_eq]; obtain ⟨k, hk⟩ := hg_diff; exact ⟨-k, by linarith only [hk]⟩))
      refine Finset.mem_image.mpr ⟨s / g, Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : s ≤ 2 * D))), ?_⟩
      have hdiv := Nat.mod_add_div s g; rw [hs_mod] at hdiv; rw [hdiv, hs_eq]; ring
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _

lemma card_Lset_linear_congr_le {L : ℕ} {Lset : Finset ℕ} (hA : IsAmpSet L Lset)
    (g : ℕ) (a r : ℤ) (hcop : Nat.Coprime g a.natAbs) :
    (Lset.filter (fun ℓ : ℕ => (g : ℤ) ∣ a * (ℓ : ℤ) - r)).card ≤ 2 * L / g + 1 := by
  set S := Lset.filter (fun ℓ : ℕ => (g : ℤ) ∣ a * (ℓ : ℤ) - r)
  by_cases hne : S.Nonempty
  · obtain ⟨ℓ₀, hℓ₀⟩ := hne
    have hℓ₀_div := (Finset.mem_filter.mp hℓ₀).2
    have hsub : S ⊆ (Finset.range (2 * L / g + 1)).image (fun j : ℕ => ℓ₀ % g + g * j) := by
      intro ℓ hℓ
      have hℓ_le := (hA.2 ℓ (Finset.mem_filter.mp hℓ).1).2.1
      have hg_diff : (g : ℤ) ∣ (ℓ : ℤ) - (ℓ₀ : ℤ) := int_coprime_dvd_of_dvd_mul_int_left hcop
        (by convert dvd_sub (Finset.mem_filter.mp hℓ).2 hℓ₀_div using 1; ring)
      have hℓ_mod : ℓ ≡ ℓ₀ [MOD g] := Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr
        (by obtain ⟨k, hk⟩ := hg_diff; exact ⟨-k, by linarith only [hk]⟩))
      refine Finset.mem_image.mpr ⟨ℓ / g, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hℓ_le)), ?_⟩
      have hdiv := Nat.mod_add_div ℓ g; rwa [hℓ_mod] at hdiv
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _

lemma eq_of_dvd_amp_of_ne_one {L : ℕ} {Lset : Finset ℕ} (hA : IsAmpSet L Lset)
    {p ℓ : ℕ} (hp : p ∈ Lset ∪ {1}) (hp1 : p ≠ 1) (hℓ : ℓ ∈ Lset) (hdvd : p ∣ ℓ) : ℓ = p := by
  have hpL : p ∈ Lset := (Finset.mem_union.mp hp).resolve_right (fun h => hp1 (Finset.mem_singleton.mp h))
  have hp_prime : p.Prime := (hA.2 p hpL).2.2.resolve_left hp1
  rcases (hA.2 ℓ hℓ).2.2 with rfl | hℓ_prime
  · exact absurd (Nat.dvd_one.mp hdvd) hp_prime.ne_one
  · exact ((Nat.prime_dvd_prime_iff_eq hp_prime hℓ_prime).mp hdvd).symm

lemma card_L1_le_one_of_ne_one {L : ℕ} {Lset : Finset ℕ} (hA : IsAmpSet L Lset)
    {p q : ℕ} (hp : p ∈ Lset ∪ {1}) (hq : q ∈ Lset ∪ {1}) (hne : ¬ (p = 1 ∧ q = 1)) :
    (Lset.filter (fun ℓ => p ∣ ℓ ∧ q ∣ ℓ)).card ≤ 1 := by
  by_cases hp1 : p = 1
  · have hq1 : q ≠ 1 := fun h => hne ⟨hp1, h⟩
    refine (Finset.card_le_card (t := {q}) (fun ℓ hℓ => ?_)).trans (by simp)
    exact Finset.mem_singleton.mpr (eq_of_dvd_amp_of_ne_one hA hq hq1 (Finset.mem_filter.mp hℓ).1 (Finset.mem_filter.mp hℓ).2.2)
  · refine (Finset.card_le_card (t := {p}) (fun ℓ hℓ => ?_)).trans (by simp)
    exact Finset.mem_singleton.mpr (eq_of_dvd_amp_of_ne_one hA hp hp1 (Finset.mem_filter.mp hℓ).1 (Finset.mem_filter.mp hℓ).2.1)

lemma log_add_one_le_rpow {x δ : ℝ} (hx : 1 ≤ x) (hδ : 0 < δ) :
    Real.log x + 1 ≤ (1 / δ + 1) * x ^ δ := by
  have hx_pos : 0 < x := by linarith only [hx]
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos δ)
  rw [Real.log_rpow hx_pos] at h1
  have hlog : Real.log x ≤ x ^ δ / δ := (le_div_iff₀ hδ).mpr (by linarith only [h1])
  have hge1 : 1 ≤ x ^ δ := Real.one_le_rpow hx hδ.le
  have hmul : (1 / δ + 1) * x ^ δ = x ^ δ / δ + x ^ δ := by ring
  linarith only [hlog, hge1, hmul]

-- Section 2: Structural and coprimality facts from innerSet / quadSet

lemma mem_innerSet_iff_nz
    {b η L : ℕ} {M N : ℝ} {Lset : Finset ℕ} {ϑ : ℤ}
    {p₁ p₂ q₁ q₂ n₁' n₂' c ℓ₁ ℓ₂ : ℕ} {d : ℤ} :
    (ℓ₁, ℓ₂, d) ∈ innerSet b η L M N Lset ϑ p₁ p₂ q₁ q₂ n₁' n₂' c ↔
      ℓ₁ ∈ Lset ∧ ℓ₂ ∈ Lset ∧ d ∈ dRange (dMax L M N / (q₁ * p₂)) ∧
      p₁ ∣ ℓ₁ ∧ q₁ ∣ ℓ₁ ∧ p₂ ∣ ℓ₂ ∧ q₂ ∣ ℓ₂ ∧
      Nat.Coprime (ℓ₁ * ℓ₂) (b * ϑ.natAbs * n₁' * n₂') ∧
      Nat.Coprime ℓ₁ ℓ₂ ∧
      validM b η M p₁ p₂ q₁ q₂ n₁' n₂' c ℓ₁ ℓ₂ d := by
  classical
  unfold innerSet
  simp only [Finset.mem_filter, Finset.mem_product, and_assoc]

private lemma coprime_of_mul_eq_sub_nz {X Y m : ℕ} {d : ℤ}
    (hcop : Nat.Coprime X Y) (heq : (m : ℤ) * d = (X : ℤ) - (Y : ℤ)) :
    Nat.Coprime m (X * Y) ∧ Nat.Coprime d.natAbs (X * Y) := by
  have haux : ∀ k : ℕ, (k : ℤ) ∣ (X : ℤ) - (Y : ℤ) → Nat.Coprime k (X * Y) := by
    intro k hk; rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
    have hpdiff : (p : ℤ) ∣ (X : ℤ) - (Y : ℤ) :=
      (Int.natCast_dvd_natCast.mpr (hpg.trans (Nat.gcd_dvd_left _ _))).trans hk
    rcases hp.dvd_mul.mp (hpg.trans (Nat.gcd_dvd_right _ _)) with hpX | hpY
    · have hpY : (p : ℤ) ∣ (Y : ℤ) := by
        rw [show (Y : ℤ) = (X : ℤ) - ((X : ℤ) - (Y : ℤ)) by ring]
        exact dvd_sub (Int.natCast_dvd_natCast.mpr hpX) hpdiff
      exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hpX (Int.natCast_dvd_natCast.mp hpY))
    · have hpX : (p : ℤ) ∣ (X : ℤ) := by
        rw [show (X : ℤ) = ((X : ℤ) - (Y : ℤ)) + (Y : ℤ) by ring]
        exact dvd_add hpdiff (Int.natCast_dvd_natCast.mpr hpY)
      exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd (Int.natCast_dvd_natCast.mp hpX) hpY)
  exact ⟨haux m ⟨d, heq.symm⟩, haux d.natAbs ((Int.natAbs_dvd.mpr dvd_rfl).trans ⟨(m : ℤ), by linarith only [heq]⟩)⟩

private lemma coprime_X_Y_of_inner
    {b η L : ℕ} {M N : ℝ} {Lset : Finset ℕ} {ϑ : ℤ}
    {p₁ p₂ q₁ q₂ n₁' n₂' c ℓ₁ ℓ₂ : ℕ} {d : ℤ}
    (hn₂ : n₂' ∈ n2Set b N q₁ q₂ n₁')
    (hu : (ℓ₁, ℓ₂, d) ∈ innerSet b η L M N Lset ϑ p₁ p₂ q₁ q₂ n₁' n₂' c) :
    Nat.Coprime ((ℓ₁ / q₁) * p₁ * n₁') ((ℓ₂ / p₂) * q₂ * n₂') := by
  obtain ⟨_, _, _, hp1, hq1, hp2, hq2, hcop_all, hcop12, _⟩ := mem_innerSet_iff_nz.mp hu
  have h1d : ℓ₁ / q₁ ∣ ℓ₁ := Nat.div_dvd_of_dvd hq1
  have h2d : ℓ₂ / p₂ ∣ ℓ₂ := Nat.div_dvd_of_dvd hp2
  have hl1_n2 : Nat.Coprime ℓ₁ n₂' := coprime_of_dvds hcop_all (dvd_mul_right _ _) (dvd_mul_left _ _)
  have hl2_n1 : Nat.Coprime ℓ₂ n₁' := coprime_of_dvds hcop_all (dvd_mul_left _ _) (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have hn1_n2 : Nat.Coprime n₁' n₂' := ((Finset.mem_filter.mp hn₂).2.coprime_dvd_right (dvd_mul_left _ _)).symm
  have c1 : Nat.Coprime ((ℓ₁ / q₁) * p₁) ((ℓ₂ / p₂) * q₂) :=
    ((coprime_of_dvds hcop12 h1d h2d).mul_right (coprime_of_dvds hcop12 h1d hq2)).mul_left
      ((coprime_of_dvds hcop12 hp1 h2d).mul_right (coprime_of_dvds hcop12 hp1 hq2))
  have c2 : Nat.Coprime ((ℓ₁ / q₁) * p₁) n₂' := (hl1_n2.coprime_dvd_left h1d).mul_left (hl1_n2.coprime_dvd_left hp1)
  have c3 : Nat.Coprime n₁' ((ℓ₂ / p₂) * q₂) := (hl2_n1.symm.coprime_dvd_right h2d).mul_right (hl2_n1.symm.coprime_dvd_right hq2)
  exact (c1.mul_right c2).mul_left (c3.mul_right hn1_n2)

lemma coprime_m_d_of_inner
    {b η L : ℕ} {M N : ℝ} {Lset : Finset ℕ} {ϑ : ℤ}
    {p₁ p₂ q₁ q₂ n₁' n₂' c ℓ₁ ℓ₂ : ℕ} {d : ℤ}
    (hn₂ : n₂' ∈ n2Set b N q₁ q₂ n₁')
    (hu : (ℓ₁, ℓ₂, d) ∈ innerSet b η L M N Lset ϑ p₁ p₂ q₁ q₂ n₁' n₂' c) :
    Nat.Coprime (mNat p₁ p₂ q₁ q₂ n₁' n₂' ℓ₁ ℓ₂ d) (((ℓ₁ / q₁) * p₁ * n₁') * ((ℓ₂ / p₂) * q₂ * n₂')) ∧
    Nat.Coprime d.natAbs (((ℓ₁ / q₁) * p₁ * n₁') * ((ℓ₂ / p₂) * q₂ * n₂')) :=
  coprime_of_mul_eq_sub_nz (coprime_X_Y_of_inner hn₂ hu)
    (validM_mul_eq (mem_innerSet_iff_nz.mp hu).2.2.2.2.2.2.2.2.2)

private lemma coprime_p2_lt2 {L : ℕ} {Lset : Finset ℕ} (hA : IsAmpSet L Lset)
    {p₂ ℓ₂ : ℕ} (hp₂ : p₂ ∈ Lset ∪ {1}) (hℓ₂ : ℓ₂ ∈ Lset) (hdvd : p₂ ∣ ℓ₂) :
    Nat.Coprime p₂ (ℓ₂ / p₂) := by
  by_cases h1 : p₂ = 1
  · rw [h1]; exact Nat.coprime_one_left _
  · rw [eq_of_dvd_amp_of_ne_one hA hp₂ h1 hℓ₂ hdvd, Nat.div_self (mem_Lset_union_one_bounds hA hp₂).1]
    exact Nat.coprime_one_right _

lemma u_ne_u'_of_pred {p₂ q₁ : ℕ} {u u' : ℕ × ℕ × ℤ} {a₁ a₁' a₂ : ℕ}
    (hnot : ¬ (u = u' ∧ a₁ ≠ a₁'))
    (hdel : deltaVal p₂ q₁ u.1 u.2.1 u'.1 u'.2.1 u.2.2 u'.2.2 a₁ a₁' a₂ ≠ 0) : u ≠ u' := by
  intro heq; subst heq
  have ha : a₁ = a₁' := by by_contra hne; exact hnot ⟨rfl, hne⟩
  subst ha; exact hdel (by unfold deltaVal; ring)

lemma c_congr_of_inner
    {b η L : ℕ} {M N : ℝ} {Lset : Finset ℕ} {ϑ : ℤ}
    {p₁ p₂ q₁ q₂ n₁' n₂' c ℓ₁ ℓ₂ ℓ₁' ℓ₂' : ℕ} {d d' : ℤ}
    (hu : (ℓ₁, ℓ₂, d) ∈ innerSet b η L M N Lset ϑ p₁ p₂ q₁ q₂ n₁' n₂' c)
    (hu' : (ℓ₁', ℓ₂', d') ∈ innerSet b η L M N Lset ϑ p₁ p₂ q₁ q₂ n₁' n₂' c) :
    (((ℓ₂' / p₂ : ℕ) : ℤ) * d - ((ℓ₂ / p₂ : ℕ) : ℤ) * d') * (c : ℤ) ≡
      (((ℓ₂' / p₂ : ℕ) : ℤ) * ((ℓ₁ / q₁ : ℕ) : ℤ) - ((ℓ₂ / p₂ : ℕ) : ℤ) * ((ℓ₁' / q₁ : ℕ) : ℤ)) *
        (p₁ : ℤ) * (n₁' : ℤ) [ZMOD ((b * q₁ * p₂ : ℕ) : ℤ)] := by
  have hv := (mem_innerSet_iff_nz.mp hu).2.2.2.2.2.2.2.2.2
  have hv' := (mem_innerSet_iff_nz.mp hu').2.2.2.2.2.2.2.2.2
  set m := mNat p₁ p₂ q₁ q₂ n₁' n₂' ℓ₁ ℓ₂ d; set m' := mNat p₁ p₂ q₁ q₂ n₁' n₂' ℓ₁' ℓ₂' d'
  have h1 : ((ℓ₂' / p₂ : ℕ) : ℤ) * ((m : ℤ) * d) - ((ℓ₂ / p₂ : ℕ) : ℤ) * ((m' : ℤ) * d') =
      ((ℓ₂' / p₂ : ℕ) : ℤ) * ((((ℓ₁ / q₁) * p₁ * n₁' : ℕ) : ℤ) - (((ℓ₂ / p₂) * q₂ * n₂' : ℕ) : ℤ)) -
      ((ℓ₂ / p₂ : ℕ) : ℤ) * ((((ℓ₁' / q₁) * p₁ * n₁' : ℕ) : ℤ) - (((ℓ₂' / p₂) * q₂ * n₂' : ℕ) : ℤ)) := by
    rw [validM_mul_eq hv, validM_mul_eq hv']; rfl
  simp only [Nat.cast_mul] at h1
  have hm_c : (m : ℤ) ≡ (c : ℤ) [ZMOD ((b * q₁ * p₂ : ℕ) : ℤ)] := Int.natCast_modEq_iff.mpr hv.2.2.2.2.2
  have hm'_c : (m' : ℤ) ≡ (c : ℤ) [ZMOD ((b * q₁ * p₂ : ℕ) : ℤ)] := Int.natCast_modEq_iff.mpr hv'.2.2.2.2.2
  have hcomb : ((ℓ₂' / p₂ : ℕ) : ℤ) * d * (m : ℤ) - ((ℓ₂ / p₂ : ℕ) : ℤ) * d' * (m' : ℤ) ≡
      (((ℓ₂' / p₂ : ℕ) : ℤ) * d - ((ℓ₂ / p₂ : ℕ) : ℤ) * d') * (c : ℤ) [ZMOD ((b * q₁ * p₂ : ℕ) : ℤ)] := by
    convert (hm_c.mul_left (((ℓ₂' / p₂ : ℕ) : ℤ) * d)).sub (hm'_c.mul_left (((ℓ₂ / p₂ : ℕ) : ℤ) * d')) using 1; ring
  have helim : ((ℓ₂' / p₂ : ℕ) : ℤ) * d * (m : ℤ) - ((ℓ₂ / p₂ : ℕ) : ℤ) * d' * (m' : ℤ) =
      (((ℓ₂' / p₂ : ℕ) : ℤ) * ((ℓ₁ / q₁ : ℕ) : ℤ) - ((ℓ₂ / p₂ : ℕ) : ℤ) * ((ℓ₁' / q₁ : ℕ) : ℤ)) *
        (p₁ : ℤ) * (n₁' : ℤ) := by linarith only [h1]
  rw [helim] at hcomb; exact hcomb.symm

def uGcd (b p₂ q₁ : ℕ) (u u' : ℕ × ℕ × ℤ) : ℕ :=
  Nat.gcd (((u'.2.1 / p₂ : ℕ) : ℤ) * u.2.2 - ((u.2.1 / p₂ : ℕ) : ℤ) * u'.2.2).natAbs (b * q₁ * p₂)

abbrev ValidPair (b L D₀ p₁ p₂ q₁ : ℕ) (u u' : ℕ × ℕ × ℤ) : Prop :=
  let g := uGcd b p₂ q₁ u u'
  g ≤ 4 * L * D₀ ∧ Nat.Coprime g (u'.2.1 / p₂) ∧
  (g : ℤ) ∣ (((u'.2.1 / p₂ : ℕ) : ℤ) * u.2.2 - ((u.2.1 / p₂ : ℕ) : ℤ) * u'.2.2) ∧
  (p₁ = 1 ∧ q₁ = 1 → (g : ℤ) ∣ (((u'.2.1 / p₂ : ℕ) : ℤ) * (u.1 : ℤ) - ((u.2.1 / p₂ : ℕ) : ℤ) * (u'.1 : ℤ)))

lemma validPair_of_witness
    {b η L : ℕ} {M N : ℝ} {Lset : Finset ℕ} {ϑ : ℤ}
    {p₁ p₂ q₁ q₂ n₁' n₂' c : ℕ} {u u' : ℕ × ℕ × ℤ}
    (hA : IsAmpSet L Lset) (hpq : (p₁, p₂, q₁, q₂) ∈ quadSet b Lset ϑ)
    (hn₁ : n₁' ∈ n1Set b N ϑ p₁ p₂) (hn₂ : n₂' ∈ n2Set b N q₁ q₂ n₁')
    (hu : u ∈ innerSet b η L M N Lset ϑ p₁ p₂ q₁ q₂ n₁' n₂' c)
    (hu' : u' ∈ innerSet b η L M N Lset ϑ p₁ p₂ q₁ q₂ n₁' n₂' c)
    (hcop_ll : Nat.Coprime (u.1 * u'.1) (u.2.1 * u'.2.1)) (hne : u ≠ u') :
    ValidPair b L (dMax L M N / (q₁ * p₂)) p₁ p₂ q₁ u u' := by
  rcases u with ⟨ℓ₁, ℓ₂, d⟩; rcases u' with ⟨ℓ₁', ℓ₂', d'⟩
  set D₀ := dMax L M N / (q₁ * p₂); set lt1 := ℓ₁ / q₁; set lt1' := ℓ₁' / q₁
  set lt2 := ℓ₂ / p₂; set lt2' := ℓ₂' / p₂; set g := uGcd b p₂ q₁ (ℓ₁, ℓ₂, d) (ℓ₁', ℓ₂', d')
  obtain ⟨hℓ1, hℓ2, hdR, hp1, hq1, hp2, _, hcop_all, _, _⟩ := mem_innerSet_iff_nz.mp hu
  obtain ⟨hℓ1', hℓ2', hd'R, hp1', hq1', hp2', _, hcop_all', _, _⟩ := mem_innerSet_iff_nz.mp hu'
  have hqp := Finset.mem_filter.mp hpq
  have hp1_u : p₁ ∈ Lset ∪ {1} := (Finset.mem_product.mp hqp.1).1
  have hp2_u : p₂ ∈ Lset ∪ {1} := (Finset.mem_product.mp (Finset.mem_product.mp hqp.1).2).1
  have hq1_u : q₁ ∈ Lset ∪ {1} := (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp hqp.1).2).2).1
  have hd_le : d.natAbs ≤ D₀ := by have := Finset.mem_Icc.mp (Finset.mem_filter.mp hdR).1; omega
  have hd'_le : d'.natAbs ≤ D₀ := by have := Finset.mem_Icc.mp (Finset.mem_filter.mp hd'R).1; omega
  have hD₀_pos : 1 ≤ D₀ := by have := Int.natAbs_pos.mpr (Finset.mem_filter.mp hdR).2; omega
  have hg_dvd_bqp : g ∣ b * q₁ * p₂ := Nat.gcd_dvd_right _ _
  have hg_dvd_diff : (g : ℤ) ∣ ((lt2' : ℤ) * d - (lt2 : ℤ) * d') := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  have hcop_g_lt2' : Nat.Coprime g lt2' := by
    have h1 : Nat.Coprime b lt2' :=
      (coprime_of_dvds hcop_all' ((Nat.div_dvd_of_dvd hp2').trans (dvd_mul_left _ _))
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)).symm
    have h2 : Nat.Coprime q₁ lt2' :=
      coprime_of_dvds hcop_ll (hq1.trans (dvd_mul_right _ _)) ((Nat.div_dvd_of_dvd hp2').trans (dvd_mul_left _ _))
    exact ((h1.mul_left h2).mul_left (coprime_p2_lt2 hA hp2_u hℓ2' hp2')).coprime_dvd_left hg_dvd_bqp
  have hcop_g_lt2 : Nat.Coprime g lt2 := by
    have h1 : Nat.Coprime b lt2 :=
      (coprime_of_dvds hcop_all ((Nat.div_dvd_of_dvd hp2).trans (dvd_mul_left _ _))
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)).symm
    have h2 : Nat.Coprime q₁ lt2 :=
      coprime_of_dvds hcop_ll (hq1.trans (dvd_mul_right _ _)) ((Nat.div_dvd_of_dvd hp2).trans (dvd_mul_right _ _))
    exact ((h1.mul_left h2).mul_left (coprime_p2_lt2 hA hp2_u hℓ2 hp2)).coprime_dvd_left hg_dvd_bqp
  have hcop_g_n1' : Nat.Coprime g n₁' := by
    have hn1_cop := (Finset.mem_filter.mp hn₁).2.2
    have h1 : Nat.Coprime b n₁' := (hn1_cop.coprime_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)).symm
    have h2 : Nat.Coprime q₁ n₁' := coprime_of_dvds hcop_all (hq1.trans (dvd_mul_right _ _)) (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
    have h3 : Nat.Coprime p₂ n₁' := (hn1_cop.coprime_dvd_right (dvd_mul_left _ _)).symm
    exact ((h1.mul_left h2).mul_left h3).coprime_dvd_left hg_dvd_bqp
  have hg_dvd_p1_ell : (g : ℤ) ∣ ((lt2' : ℤ) * (lt1 : ℤ) - (lt2 : ℤ) * (lt1' : ℤ)) * (p₁ : ℤ) := by
    have h2 := (c_congr_of_inner hu hu').of_dvd (Int.natCast_dvd_natCast.mpr hg_dvd_bqp)
    have h1 : (g : ℤ) ∣ (((lt2' : ℤ) * (lt1 : ℤ) - (lt2 : ℤ) * (lt1' : ℤ)) * (p₁ : ℤ) * (n₁' : ℤ)) :=
      Int.modEq_zero_iff_dvd.mp (h2.symm.trans (Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hg_dvd_diff (c : ℤ))))
    exact int_coprime_dvd_of_dvd_mul_int_left (a := (n₁' : ℤ)) (by simpa using hcop_g_n1') (by convert h1 using 1; ring)
  have hp1q1_dvd : p₁ = 1 ∧ q₁ = 1 → (g : ℤ) ∣ ((lt2' : ℤ) * (ℓ₁ : ℤ) - (lt2 : ℤ) * (ℓ₁' : ℤ)) := by
    rintro ⟨rfl, rfl⟩; simpa [lt1, lt1'] using hg_dvd_p1_ell
  have hg_le : g ≤ 4 * L * D₀ := by
    by_cases hdiff0 : (lt2' : ℤ) * d - (lt2 : ℤ) * d' = 0
    · have hcop_d_lt2 : Nat.Coprime d.natAbs lt2 :=
        (coprime_m_d_of_inner hn₂ hu).2.coprime_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)
      have hcop_d'_lt2' : Nat.Coprime d'.natAbs lt2' :=
        (coprime_m_d_of_inner hn₂ hu').2.coprime_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)
      have heq_mul : (lt2' : ℤ) * d = (lt2 : ℤ) * d' := sub_eq_zero.mp hdiff0
      have heq_abs : lt2' * d.natAbs = lt2 * d'.natAbs := by
        simpa only [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs heq_mul
      have hlt2_eq : lt2 = lt2' := Nat.dvd_antisymm
        (hcop_d_lt2.symm.dvd_of_dvd_mul_right ⟨d'.natAbs, heq_abs⟩)
        (hcop_d'_lt2'.symm.dvd_of_dvd_mul_right ⟨d.natAbs, heq_abs.symm⟩)
      have hℓ2_eq : ℓ₂ = ℓ₂' := by rw [← Nat.mul_div_cancel' hp2, ← Nat.mul_div_cancel' hp2', show ℓ₂ / p₂ = ℓ₂' / p₂ from hlt2_eq]
      have hlt2_pos : 0 < lt2 := Nat.div_pos (Nat.le_of_dvd (isAmpSet_pos hA hℓ2) hp2) (quadSet_pos hA hpq).2.1
      have hd_eq : d = d' := mul_left_cancel₀ (Nat.cast_ne_zero.mpr hlt2_pos.ne') (hlt2_eq ▸ heq_mul)
      have hℓ1_ne : ℓ₁ ≠ ℓ₁' := fun h1 => hne (Prod.ext h1 (Prod.ext hℓ2_eq hd_eq))
      have hp1_eq1 : p₁ = 1 := by by_contra h; exact hℓ1_ne ((eq_of_dvd_amp_of_ne_one hA hp1_u h hℓ1 hp1).trans (eq_of_dvd_amp_of_ne_one hA hp1_u h hℓ1' hp1').symm)
      have hq1_eq1 : q₁ = 1 := by by_contra h; exact hℓ1_ne ((eq_of_dvd_amp_of_ne_one hA hq1_u h hℓ1 hq1).trans (eq_of_dvd_amp_of_ne_one hA hq1_u h hℓ1' hq1').symm)
      have hg_dvd_diff_l : g ∣ ((ℓ₁ : ℤ) - (ℓ₁' : ℤ)).natAbs := by
        have h := hp1q1_dvd ⟨hp1_eq1, hq1_eq1⟩
        rw [← hlt2_eq] at h
        exact Int.natCast_dvd.mp (int_coprime_dvd_of_dvd_mul_int_left (a := (lt2 : ℤ))
          (by rwa [Int.natAbs_natCast]) (by convert h using 1; ring))
      have h1_le := Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hℓ1_ne))) hg_dvd_diff_l
      have := (hA.2 ℓ₁ hℓ1).2.1; have := (hA.2 ℓ₁' hℓ1').2.1
      have h3_le : 2 * L ≤ 4 * L * D₀ := by nlinarith only [hA.1, hD₀_pos]
      omega
    · have habs_le : ((lt2' : ℤ) * d - (lt2 : ℤ) * d').natAbs ≤ lt2' * d.natAbs + lt2 * d'.natAbs := by
        simpa only [Int.natAbs_mul, Int.natAbs_natCast] using Int.natAbs_sub_le ((lt2' : ℤ) * d) ((lt2 : ℤ) * d')
      calc g ≤ ((lt2' : ℤ) * d - (lt2 : ℤ) * d').natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hdiff0) (Nat.gcd_dvd_left _ _)
        _ ≤ lt2' * d.natAbs + lt2 * d'.natAbs := habs_le
        _ ≤ 2 * L * D₀ + 2 * L * D₀ := Nat.add_le_add
            (Nat.mul_le_mul ((Nat.div_le_self _ _).trans (hA.2 ℓ₂' hℓ2').2.1) hd_le)
            (Nat.mul_le_mul ((Nat.div_le_self _ _).trans (hA.2 ℓ₂ hℓ2).2.1) hd'_le)
        _ = 4 * L * D₀ := by ring
  exact ⟨hg_le, hcop_g_lt2', hg_dvd_diff, hp1q1_dvd⟩

private lemma inner_coprime_pack
    {b η L : ℕ} {M N : ℝ} {Lset : Finset ℕ} {ϑ : ℤ}
    {p₁ p₂ q₁ q₂ n₁' n₂' c ℓ₁ ℓ₂ ℓ₁' ℓ₂' : ℕ} {d d' : ℤ}
    (hpq : (p₁, p₂, q₁, q₂) ∈ quadSet b Lset ϑ)
    (hn₁ : n₁' ∈ n1Set b N ϑ p₁ p₂) (hn₂ : n₂' ∈ n2Set b N q₁ q₂ n₁')
    (hu : (ℓ₁, ℓ₂, d) ∈ innerSet b η L M N Lset ϑ p₁ p₂ q₁ q₂ n₁' n₂' c)
    (hu' : (ℓ₁', ℓ₂', d') ∈ innerSet b η L M N Lset ϑ p₁ p₂ q₁ q₂ n₁' n₂' c)
    (hcop_ll : Nat.Coprime (ℓ₁ * ℓ₁') (ℓ₂ * ℓ₂')) :
    let lt1 := ℓ₁ / q₁; let lt1' := ℓ₁' / q₁; let lt2 := ℓ₂ / p₂; let lt2' := ℓ₂' / p₂
    let γ := lt1 * lt1' * q₁ * p₁ * n₁'
    let D_lt := b * p₂ * lt2 * lt2' * q₂
    Nat.Coprime (b * p₂) (p₁ * n₁') ∧ Nat.Coprime (b * q₁) (q₂ * n₂') ∧
    Nat.Coprime γ b ∧ Nat.Coprime γ (q₂ * n₂') ∧ Nat.Coprime (q₂ * n₂') b ∧
    Nat.Coprime γ n₂' ∧ Nat.Coprime D_lt γ ∧ Nat.Coprime ϑ.natAbs γ := by
  dsimp only
  set lt1 := ℓ₁ / q₁; set lt1' := ℓ₁' / q₁; set lt2 := ℓ₂ / p₂; set lt2' := ℓ₂' / p₂
  set γ := lt1 * lt1' * q₁ * p₁ * n₁'; set D_lt := b * p₂ * lt2 * lt2' * q₂
  have hqp := Finset.mem_filter.mp hpq
  have hn1_cop := (Finset.mem_filter.mp hn₁).2.2
  have hn2_cop := (Finset.mem_filter.mp hn₂).2
  obtain ⟨_, _, _, hp1, hq1, hp2, hq2, hcop_all, _, _⟩ := mem_innerSet_iff_nz.mp hu
  obtain ⟨_, _, _, _, hq1', hp2', _, hcop_all', _, _⟩ := mem_innerSet_iff_nz.mp hu'
  have hbp2_p1n1 : Nat.Coprime (b * p₂) (p₁ * n₁') := by
    have h1 : Nat.Coprime b p₁ := coprime_of_dvds hqp.2.2.1 (dvd_mul_right _ _)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)
    have h2 : Nat.Coprime b n₁' := (hn1_cop.coprime_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)).symm
    have h3 : Nat.Coprime p₂ p₁ := (coprime_of_dvds hqp.2.1 (dvd_mul_right _ _) (dvd_mul_right _ _)).symm
    have h4 : Nat.Coprime p₂ n₁' := (hn1_cop.coprime_dvd_right (dvd_mul_left _ _)).symm
    exact (h1.mul_right h2).mul_left (h3.mul_right h4)
  have hbq1_q2n2 : Nat.Coprime (b * q₁) (q₂ * n₂') := by
    have h1 : Nat.Coprime b q₂ := coprime_of_dvds hqp.2.2.1 (dvd_mul_right _ _) (dvd_mul_left _ _)
    have h2 : Nat.Coprime b n₂' := (hn2_cop.coprime_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)).symm
    have h3 : Nat.Coprime q₁ q₂ := coprime_of_dvds hqp.2.1 (dvd_mul_left _ _) (dvd_mul_left _ _)
    have h4 : Nat.Coprime q₁ n₂' := (hn2_cop.coprime_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)).symm
    exact (h1.mul_right h2).mul_left (h3.mul_right h4)
  have hγ_dvd_l : lt1 * lt1' * q₁ * p₁ ∣ ℓ₁ * ℓ₁' * ℓ₁ * ℓ₁ :=
    mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (Nat.div_dvd_of_dvd hq1) (Nat.div_dvd_of_dvd hq1')) hq1) hp1
  have hγ_b : Nat.Coprime γ b := by
    have h1 : Nat.Coprime ℓ₁ b := coprime_of_dvds hcop_all (dvd_mul_right _ _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)
    have h2 : Nat.Coprime ℓ₁' b := coprime_of_dvds hcop_all' (dvd_mul_right _ _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)
    have h3 : Nat.Coprime n₁' b := hn1_cop.coprime_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)
    exact ((((h1.mul_left h2).mul_left h1).mul_left h1).coprime_dvd_left hγ_dvd_l).mul_left h3
  have hγ_l2 : Nat.Coprime γ (ℓ₂ * ℓ₂') := by
    have ha : Nat.Coprime (lt1 * lt1' * q₁ * p₁) (ℓ₂ * ℓ₂') :=
      (((hcop_ll.mul_left (hcop_ll.coprime_dvd_left (dvd_mul_right _ _))).mul_left
        (hcop_ll.coprime_dvd_left (dvd_mul_right _ _)))).coprime_dvd_left hγ_dvd_l
    have hb1 : Nat.Coprime n₁' ℓ₂ := (coprime_of_dvds hcop_all (dvd_mul_left _ _) (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)).symm
    have hb2 : Nat.Coprime n₁' ℓ₂' := (coprime_of_dvds hcop_all' (dvd_mul_left _ _) (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)).symm
    exact ha.mul_left (hb1.mul_right hb2)
  have hγ_n2 : Nat.Coprime γ n₂' := by
    have h1 : Nat.Coprime ℓ₁ n₂' := coprime_of_dvds hcop_all (dvd_mul_right _ _) (dvd_mul_left _ _)
    have h2 : Nat.Coprime ℓ₁' n₂' := coprime_of_dvds hcop_all' (dvd_mul_right _ _) (dvd_mul_left _ _)
    have h3 : Nat.Coprime n₁' n₂' := (hn2_cop.coprime_dvd_right (dvd_mul_left _ _)).symm
    exact ((((h1.mul_left h2).mul_left h1).mul_left h1).coprime_dvd_left hγ_dvd_l).mul_left h3
  have hγ_q2 : Nat.Coprime γ q₂ := hγ_l2.coprime_dvd_right (hq2.trans (dvd_mul_right _ _))
  have hDlt_γ : Nat.Coprime D_lt γ :=
    ((((hγ_b.symm.mul_left (hγ_l2.coprime_dvd_right (hp2.trans (dvd_mul_right _ _))).symm).mul_left
      (hγ_l2.coprime_dvd_right ((Nat.div_dvd_of_dvd hp2).trans (dvd_mul_right _ _))).symm).mul_left
      (hγ_l2.coprime_dvd_right ((Nat.div_dvd_of_dvd hp2').trans (dvd_mul_left _ _))).symm).mul_left hγ_q2.symm)
  have hϑ_γ : Nat.Coprime ϑ.natAbs γ := by
    have h1 : Nat.Coprime ℓ₁ ϑ.natAbs := coprime_of_dvds hcop_all (dvd_mul_right _ _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
    have h2 : Nat.Coprime ℓ₁' ϑ.natAbs := coprime_of_dvds hcop_all' (dvd_mul_right _ _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
    have h3 : Nat.Coprime n₁' ϑ.natAbs := hn1_cop.coprime_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
    exact (((((h1.mul_left h2).mul_left h1).mul_left h1).coprime_dvd_left hγ_dvd_l).mul_left h3).symm
  exact ⟨hbp2_p1n1, hbq1_q2n2, hγ_b, hγ_q2.mul_right hγ_n2, hbq1_q2n2.symm.coprime_dvd_right (dvd_mul_right _ _), hγ_n2, hDlt_γ, hϑ_γ⟩

-- Section 3: Exact n2' interval and congruence characterization

noncomputable def mReal (p₁ p₂ q₁ q₂ n₁' ℓ₁ ℓ₂ : ℕ) (d : ℤ) (x : ℝ) : ℝ :=
  ((((ℓ₁ / q₁) * p₁ * n₁' : ℕ) : ℝ) - (((ℓ₂ / p₂) * q₂ : ℕ) : ℝ) * x) / (d : ℝ)

private lemma mReal_eq_mNat_of_validM
    {b η : ℕ} {M : ℝ} {p₁ p₂ q₁ q₂ n₁' n₂' c ℓ₁ ℓ₂ : ℕ} {d : ℤ}
    (hv : validM b η M p₁ p₂ q₁ q₂ n₁' n₂' c ℓ₁ ℓ₂ d) :
    mReal p₁ p₂ q₁ q₂ n₁' ℓ₁ ℓ₂ d (n₂' : ℝ) = (mNat p₁ p₂ q₁ q₂ n₁' n₂' ℓ₁ ℓ₂ d : ℝ) := by
  have hmul : ((mNat p₁ p₂ q₁ q₂ n₁' n₂' ℓ₁ ℓ₂ d : ℕ) : ℤ) * d =
      (((ℓ₁ / q₁) * p₁ * n₁' : ℕ) : ℤ) - (((ℓ₂ / p₂) * q₂ * n₂' : ℕ) : ℤ) := validM_mul_eq hv
  have hmulR : (mNat p₁ p₂ q₁ q₂ n₁' n₂' ℓ₁ ℓ₂ d : ℝ) * (d : ℝ) =
      (((ℓ₁ / q₁) * p₁ * n₁' : ℕ) : ℝ) - (((ℓ₂ / p₂) * q₂ * n₂' : ℕ) : ℝ) := by exact_mod_cast hmul
  rw [Nat.cast_mul ((ℓ₂ / p₂) * q₂) n₂'] at hmulR
  unfold mReal; rw [div_eq_iff (Int.cast_ne_zero.mpr hv.1)]; linarith only [hmulR]

private lemma mReal_mem_Ioc_of_le_le {p₁ p₂ q₁ q₂ n₁' ℓ₁ ℓ₂ : ℕ} {d : ℤ} {M a x b : ℝ}
    (hax : a ≤ x) (hxb : x ≤ b)
    (ha : M / 2 < mReal p₁ p₂ q₁ q₂ n₁' ℓ₁ ℓ₂ d a ∧ mReal p₁ p₂ q₁ q₂ n₁' ℓ₁ ℓ₂ d a ≤ M)
    (hb : M / 2 < mReal p₁ p₂ q₁ q₂ n₁' ℓ₁ ℓ₂ d b ∧ mReal p₁ p₂ q₁ q₂ n₁' ℓ₁ ℓ₂ d b ≤ M) :
    M / 2 < mReal p₁ p₂ q₁ q₂ n₁' ℓ₁ ℓ₂ d x ∧ mReal p₁ p₂ q₁ q₂ n₁' ℓ₁ ℓ₂ d x ≤ M := by
  unfold mReal at ha hb ⊢
  set C : ℝ := (((ℓ₁ / q₁) * p₁ * n₁' : ℕ) : ℝ); set K : ℝ := (((ℓ₂ / p₂) * q₂ : ℕ) : ℝ)
  have hK : 0 ≤ K := Nat.cast_nonneg _
  rcases lt_trichotomy (d : ℝ) 0 with hd | hd | hd
  · have h1 : (C - K * a) / (d : ℝ) ≤ (C - K * x) / (d : ℝ) := by
      rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_of_nonpos_right (by nlinarith only [hax, hK]) (inv_nonpos.mpr hd.le)
    have h2 : (C - K * x) / (d : ℝ) ≤ (C - K * b) / (d : ℝ) := by
      rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_of_nonpos_right (by nlinarith only [hxb, hK]) (inv_nonpos.mpr hd.le)
    exact ⟨lt_of_lt_of_le ha.1 h1, h2.trans hb.2⟩
  · rw [hd, div_zero] at ha ⊢; exact ha
  · exact ⟨lt_of_lt_of_le hb.1 (div_le_div_of_nonneg_right (by nlinarith only [hxb, hK]) hd.le),
      (div_le_div_of_nonneg_right (by nlinarith only [hax, hK]) hd.le).trans ha.2⟩

private lemma validM_iff_modEq_single
    {b η L : ℕ} {M N : ℝ} {Lset : Finset ℕ} {ϑ : ℤ}
    {p₁ p₂ q₁ q₂ n₁' n₂'₀ c ℓ₁ ℓ₂ : ℕ} {d : ℤ}
    (hM : 1 ≤ M) (hA : IsAmpSet L Lset) (hpq : (p₁, p₂, q₁, q₂) ∈ quadSet b Lset ϑ)
    (hn₂₀ : n₂'₀ ∈ n2Set b N q₁ q₂ n₁') (hc : c ∈ cSet b q₁ p₂)
    (hu₀ : (ℓ₁, ℓ₂, d) ∈ innerSet b η L M N Lset ϑ p₁ p₂ q₁ q₂ n₁' n₂'₀ c)
    {x : ℕ} (hx_real : M / 2 < mReal p₁ p₂ q₁ q₂ n₁' ℓ₁ ℓ₂ d (x : ℝ) ∧
      mReal p₁ p₂ q₁ q₂ n₁' ℓ₁ ℓ₂ d (x : ℝ) ≤ M) :
    validM b η M p₁ p₂ q₁ q₂ n₁' x c ℓ₁ ℓ₂ d ↔
      (x : ℤ) ≡ (n₂'₀ : ℤ) [ZMOD ((b * q₁ * (p₂ / Nat.gcd p₂ q₂) * η * d.natAbs : ℕ) : ℤ)] := by
  set g₂ := Nat.gcd p₂ q₂; set lt2 := ℓ₂ / p₂; set B_c := b * q₁ * p₂
  set k_u := b * q₁ * (p₂ / g₂) * η * d.natAbs
  obtain ⟨_, hp2_pos, _, _⟩ := quadSet_pos hA hpq
  have hg₂_pos : 1 ≤ g₂ := Nat.gcd_pos_of_pos_left q₂ hp2_pos
  have hg₂_p2 : g₂ ∣ p₂ := Nat.gcd_dvd_left p₂ q₂; have hg₂_q2 : g₂ ∣ q₂ := Nat.gcd_dvd_right p₂ q₂
  have hp2_u : p₂ ∈ Lset ∪ {1} := (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp hpq).1).2).1
  obtain ⟨_, hℓ2, _, _, hq1, hp2, hq2, hcop_all, hcop12, hv₀⟩ := mem_innerSet_iff_nz.mp hu₀
  set m₀ := mNat p₁ p₂ q₁ q₂ n₁' n₂'₀ ℓ₁ ℓ₂ d
  have hd_ne : d ≠ 0 := hv₀.1; have hmd₀ : (m₀ : ℤ) * d = mNum p₁ p₂ q₁ q₂ n₁' n₂'₀ ℓ₁ ℓ₂ := validM_mul_eq hv₀
  have hm₀_c : m₀ ≡ c [MOD B_c] := hv₀.2.2.2.2.2; have hη_m₀ : η ∣ m₀ := hv₀.2.2.2.2.1
  have hm₀_cop_Bc : Nat.Coprime m₀ B_c := by unfold Nat.Coprime; rw [hm₀_c.gcd_eq]; exact (Finset.mem_filter.mp hc).2
  have hcop_Bc_η : Nat.Coprime B_c η := (hm₀_cop_Bc.coprime_dvd_left hη_m₀).symm
  obtain ⟨hm₀_cop_XY, hd_cop_XY⟩ := coprime_m_d_of_inner hn₂₀ hu₀
  have hcop_k_q : Nat.Coprime k_u (lt2 * (q₂ / g₂)) := by
    have hlt2q2_dvd : lt2 * (q₂ / g₂) ∣ lt2 * q₂ := Nat.mul_dvd_mul_left lt2 (Nat.div_dvd_of_dvd hg₂_q2)
    have hlt2_l2 : lt2 ∣ ℓ₂ := Nat.div_dvd_of_dvd hp2
    have hb_c : Nat.Coprime b (lt2 * q₂) :=
      (coprime_of_dvds hcop_all (hlt2_l2.trans (dvd_mul_left _ _)) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)).symm.mul_right
        (coprime_of_dvds hcop_all (hq2.trans (dvd_mul_left _ _)) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)).symm
    have hq1_c : Nat.Coprime q₁ (lt2 * q₂) := (coprime_of_dvds hcop12 hq1 hlt2_l2).mul_right (coprime_of_dvds hcop12 hq1 hq2)
    have hp2g_c : Nat.Coprime (p₂ / g₂) (lt2 * (q₂ / g₂)) :=
      ((coprime_p2_lt2 hA hp2_u hℓ2 hp2).coprime_dvd_left (Nat.div_dvd_of_dvd hg₂_p2)).mul_right (Nat.coprime_div_gcd_div_gcd hg₂_pos)
    have hη_c : Nat.Coprime η (lt2 * q₂) := coprime_of_dvds hm₀_cop_XY hη_m₀ (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
    have hd_c : Nat.Coprime d.natAbs (lt2 * q₂) := hd_cop_XY.coprime_dvd_right (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
    exact ((((hb_c.coprime_dvd_right hlt2q2_dvd).mul_left (hq1_c.coprime_dvd_right hlt2q2_dvd)).mul_left hp2g_c).mul_left
      (hη_c.coprime_dvd_right hlt2q2_dvd)).mul_left (hd_c.coprime_dvd_right hlt2q2_dvd)
  have hg2_ku : g₂ * k_u = B_c * η * d.natAbs := by
    calc g₂ * k_u = b * q₁ * (g₂ * (p₂ / g₂)) * η * d.natAbs := by dsimp [k_u]; ring
      _ = B_c * η * d.natAbs := by rw [Nat.mul_div_cancel' hg₂_p2]
  have hg2_lt2q2 : g₂ * (lt2 * (q₂ / g₂)) = lt2 * q₂ := by
    calc g₂ * (lt2 * (q₂ / g₂)) = lt2 * (g₂ * (q₂ / g₂)) := by ring
      _ = lt2 * q₂ := by rw [Nat.mul_div_cancel' hg₂_q2]
  have hnum_diff : mNum p₁ p₂ q₁ q₂ n₁' x ℓ₁ ℓ₂ - mNum p₁ p₂ q₁ q₂ n₁' n₂'₀ ℓ₁ ℓ₂ =
      -((lt2 * q₂ : ℕ) : ℤ) * ((x : ℤ) - (n₂'₀ : ℤ)) := by
    unfold mNum; simp only [Nat.cast_mul]; dsimp [lt2]; ring
  constructor
  · intro hvx
    set mx := mNat p₁ p₂ q₁ q₂ n₁' x ℓ₁ ℓ₂ d
    have hBc_dvd : (B_c : ℤ) ∣ (mx : ℤ) - (m₀ : ℤ) :=
      Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr (hm₀_c.trans hvx.2.2.2.2.2.symm))
    have hη_dvd : (η : ℤ) ∣ (mx : ℤ) - (m₀ : ℤ) :=
      dvd_sub (Int.natCast_dvd_natCast.mpr hvx.2.2.2.2.1) (Int.natCast_dvd_natCast.mpr hη_m₀)
    have hBcη_dvd : ((B_c * η : ℕ) : ℤ) ∣ (mx : ℤ) - (m₀ : ℤ) :=
      Int.natCast_dvd.mpr (hcop_Bc_η.mul_dvd_of_dvd_of_dvd (Int.natCast_dvd.mp hBc_dvd) (Int.natCast_dvd.mp hη_dvd))
    have hmul_dvd : ((B_c * η * d.natAbs : ℕ) : ℤ) ∣ ((lt2 * q₂ : ℕ) : ℤ) * ((x : ℤ) - (n₂'₀ : ℤ)) := by
      have h1 : ((B_c * η * d.natAbs : ℕ) : ℤ) ∣ ((mx : ℤ) - (m₀ : ℤ)) * d := by
        rw [Nat.cast_mul]; exact mul_dvd_mul hBcη_dvd (Int.natAbs_dvd.mpr dvd_rfl)
      exact dvd_neg.mp ((by linarith only [validM_mul_eq hvx, hmd₀, hnum_diff] :
        ((mx : ℤ) - (m₀ : ℤ)) * d = -(((lt2 * q₂ : ℕ) : ℤ) * ((x : ℤ) - (n₂'₀ : ℤ)))) ▸ h1)
    have hku_dvd : (k_u : ℤ) ∣ ((lt2 * (q₂ / g₂) : ℕ) : ℤ) * ((x : ℤ) - (n₂'₀ : ℤ)) := by
      refine (mul_dvd_mul_iff_left (by omega : (g₂ : ℤ) ≠ 0)).mp ?_
      rw [← mul_assoc, ← Nat.cast_mul g₂ k_u, ← Nat.cast_mul g₂ (lt2 * (q₂ / g₂)), hg2_ku, hg2_lt2q2]; exact hmul_dvd
    obtain ⟨t, ht⟩ := int_coprime_dvd_of_dvd_mul_int_left (by rwa [Int.natAbs_natCast]) hku_dvd
    exact Int.modEq_iff_dvd.mpr ⟨-t, by linarith only [ht]⟩
  · intro hcong
    have hku_dvd : (k_u : ℤ) ∣ (x : ℤ) - (n₂'₀ : ℤ) := by
      obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hcong; exact ⟨-t, by linarith only [ht]⟩
    have hprod_dvd : ((B_c * η * d.natAbs : ℕ) : ℤ) ∣ ((lt2 * q₂ : ℕ) : ℤ) * ((x : ℤ) - (n₂'₀ : ℤ)) := by
      rw [← hg2_ku, ← hg2_lt2q2, Nat.cast_mul g₂ k_u, Nat.cast_mul g₂ (lt2 * (q₂ / g₂)), mul_assoc]
      exact mul_dvd_mul_left (g₂ : ℤ) (dvd_mul_of_dvd_right hku_dvd _)
    have hprod_dvd' : ((B_c * η : ℕ) : ℤ) * (d.natAbs : ℤ) ∣ ((lt2 * q₂ : ℕ) : ℤ) * ((x : ℤ) - (n₂'₀ : ℤ)) := by
      rwa [← Nat.cast_mul (B_c * η) d.natAbs]
    obtain ⟨t, ht⟩ := (mul_dvd_mul_left ((B_c * η : ℕ) : ℤ) (Int.dvd_natAbs.mpr dvd_rfl)).trans hprod_dvd'
    set mZ : ℤ := (m₀ : ℤ) - ((B_c * η : ℕ) : ℤ) * t
    have hnum_eq : mNum p₁ p₂ q₁ q₂ n₁' x ℓ₁ ℓ₂ = mZ * d := by
      calc mNum p₁ p₂ q₁ q₂ n₁' x ℓ₁ ℓ₂ = mNum p₁ p₂ q₁ q₂ n₁' n₂'₀ ℓ₁ ℓ₂ - ((lt2 * q₂ : ℕ) : ℤ) * ((x : ℤ) - (n₂'₀ : ℤ)) := by linarith only [hnum_diff]
        _ = (m₀ : ℤ) * d - ((B_c * η : ℕ) : ℤ) * d * t := by rw [← hmd₀, ht]
        _ = mZ * d := by dsimp [mZ]; ring
    have hdiv_eq : mNum p₁ p₂ q₁ q₂ n₁' x ℓ₁ ℓ₂ / d = mZ := by rw [hnum_eq, Int.mul_ediv_cancel _ hd_ne]
    have hmZ_real : (mZ : ℝ) = mReal p₁ p₂ q₁ q₂ n₁' ℓ₁ ℓ₂ d (x : ℝ) := by
      unfold mReal; rw [eq_div_iff (Int.cast_ne_zero.mpr hd_ne)]
      have hR : (mNum p₁ p₂ q₁ q₂ n₁' x ℓ₁ ℓ₂ : ℝ) = (mZ : ℝ) * (d : ℝ) := by exact_mod_cast hnum_eq
      unfold mNum at hR; simp only [Int.cast_sub, Int.cast_natCast] at hR
      rw [Nat.cast_mul ((ℓ₂ / p₂) * q₂) x] at hR; linarith only [hR]
    have hmZ_pos : 0 < mZ := by exact_mod_cast (by rw [hmZ_real]; linarith only [hx_real.1, hM] : (0 : ℝ) < (mZ : ℝ))
    have htoNat_eq : (mZ.toNat : ℤ) = mZ := Int.toNat_of_nonneg hmZ_pos.le
    refine ⟨hd_ne, ⟨mZ, by linarith only [hnum_eq]⟩, hdiv_eq ▸ hmZ_pos, ?_, ?_, ?_⟩
    · rw [hdiv_eq, mem_dyadic_iff (by linarith only [hM])]
      have hR : (mZ.toNat : ℝ) = (mZ : ℝ) := by exact_mod_cast htoNat_eq
      rw [hR, hmZ_real]; exact hx_real
    · rw [hdiv_eq]; refine Int.natCast_dvd_natCast.mp ?_; rw [htoNat_eq]
      exact dvd_sub (Int.natCast_dvd_natCast.mpr hη_m₀)
        (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (dvd_mul_left η B_c)) t)
    · rw [hdiv_eq]; refine (Int.natCast_modEq_iff.mp ?_).trans hm₀_c; rw [htoNat_eq]
      exact Int.modEq_iff_dvd.mpr ⟨(η : ℤ) * t, by dsimp [mZ, B_c]; ring⟩

private lemma lcm_mul_left_nz (a b c : ℕ) : Nat.lcm (a * b) (a * c) = a * Nat.lcm b c := by
  by_cases ha : a = 0
  · subst ha; simp
  · refine Nat.dvd_antisymm
      (Nat.lcm_dvd (Nat.mul_dvd_mul_left a (Nat.dvd_lcm_left b c)) (Nat.mul_dvd_mul_left a (Nat.dvd_lcm_right b c))) ?_
    obtain ⟨k, hk⟩ := (dvd_mul_right a b).trans (Nat.dvd_lcm_left (a * b) (a * c))
    rw [hk]; exact Nat.mul_dvd_mul_left a (Nat.lcm_dvd
      ((mul_dvd_mul_iff_left ha).mp (hk ▸ Nat.dvd_lcm_left _ _))
      ((mul_dvd_mul_iff_left ha).mp (hk ▸ Nat.dvd_lcm_right _ _)))

lemma n2_filter_eq_Icc_modEq
    {b η L : ℕ} {M N : ℝ} {Lset : Finset ℕ} {ϑ : ℤ}
    {p₁ p₂ q₁ q₂ n₁' n₂'₀ c ℓ₁ ℓ₂ ℓ₁' ℓ₂' : ℕ} {d d' : ℤ}
    (hM : 1 ≤ M) (hA : IsAmpSet L Lset) (hpq : (p₁, p₂, q₁, q₂) ∈ quadSet b Lset ϑ)
    (hn₂₀ : n₂'₀ ∈ n2Set b N q₁ q₂ n₁') (hc : c ∈ cSet b q₁ p₂)
    (hu₀ : (ℓ₁, ℓ₂, d) ∈ innerSet b η L M N Lset ϑ p₁ p₂ q₁ q₂ n₁' n₂'₀ c)
    (hu₀' : (ℓ₁', ℓ₂', d') ∈ innerSet b η L M N Lset ϑ p₁ p₂ q₁ q₂ n₁' n₂'₀ c) :
    let lt1 := ℓ₁ / q₁; let lt1' := ℓ₁' / q₁
    let γ := lt1 * lt1' * q₁ * p₁ * n₁'; let δ := b * q₂ * ℓ₂ * ℓ₂'
    let k := b * q₁ * (p₂ / Nat.gcd p₂ q₂) * Nat.lcm d.natAbs d'.natAbs * η
    ∃ lo hi : ℕ, lo ≤ hi ∧ Finset.Icc lo hi ⊆ dyadic (N / ((q₁ * q₂ : ℕ) : ℝ)) ∧
      (∀ x ∈ Finset.Icc lo hi,
        M / 2 < mReal p₁ p₂ q₁ q₂ n₁' ℓ₁ ℓ₂ d (x : ℝ) ∧ mReal p₁ p₂ q₁ q₂ n₁' ℓ₁ ℓ₂ d (x : ℝ) ≤ M ∧
        M / 2 < mReal p₁ p₂ q₁ q₂ n₁' ℓ₁' ℓ₂' d' (x : ℝ) ∧ mReal p₁ p₂ q₁ q₂ n₁' ℓ₁' ℓ₂' d' (x : ℝ) ≤ M) ∧
      (n2Set b N q₁ q₂ n₁').filter (fun n₂' =>
        (ℓ₁, ℓ₂, d) ∈ innerSet b η L M N Lset ϑ p₁ p₂ q₁ q₂ n₁' n₂' c ∧
        (ℓ₁', ℓ₂', d') ∈ innerSet b η L M N Lset ϑ p₁ p₂ q₁ q₂ n₁' n₂' c) =
      (Finset.Icc lo hi).filter (fun x : ℕ => (x : ℤ) ≡ (n₂'₀ : ℤ) [ZMOD (k : ℤ)] ∧ Nat.Coprime x (γ * δ)) := by
  classical
  dsimp only
  set lt1 := ℓ₁ / q₁; set lt1' := ℓ₁' / q₁; set γ := lt1 * lt1' * q₁ * p₁ * n₁'
  set δ := b * q₂ * ℓ₂ * ℓ₂'; set g₂ := Nat.gcd p₂ q₂
  set k := b * q₁ * (p₂ / g₂) * Nat.lcm d.natAbs d'.natAbs * η
  obtain ⟨hℓ1, hℓ2, hdR, hp1, hq1, hp2, hq2, hcop_all, hcop12, hv₀⟩ := mem_innerSet_iff_nz.mp hu₀
  obtain ⟨hℓ1', hℓ2', hd'R, hp1', hq1', hp2', hq2', hcop_all', hcop12', hv₀'⟩ := mem_innerSet_iff_nz.mp hu₀'
  let I_set : Finset ℕ := (dyadic (N / ((q₁ * q₂ : ℕ) : ℝ))).filter (fun x : ℕ =>
    M / 2 < mReal p₁ p₂ q₁ q₂ n₁' ℓ₁ ℓ₂ d (x : ℝ) ∧ mReal p₁ p₂ q₁ q₂ n₁' ℓ₁ ℓ₂ d (x : ℝ) ≤ M ∧
    M / 2 < mReal p₁ p₂ q₁ q₂ n₁' ℓ₁' ℓ₂' d' (x : ℝ) ∧ mReal p₁ p₂ q₁ q₂ n₁' ℓ₁' ℓ₂' d' (x : ℝ) ≤ M)
  have hn₂₀_I : n₂'₀ ∈ I_set := by
    refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn₂₀).1, ?_⟩
    have hm1 : M / 2 < (mNat p₁ p₂ q₁ q₂ n₁' n₂'₀ ℓ₁ ℓ₂ d : ℝ) ∧ (mNat p₁ p₂ q₁ q₂ n₁' n₂'₀ ℓ₁ ℓ₂ d : ℝ) ≤ M :=
      (mem_dyadic_iff (by linarith only [hM])).mp hv₀.2.2.2.1
    have hm2 : M / 2 < (mNat p₁ p₂ q₁ q₂ n₁' n₂'₀ ℓ₁' ℓ₂' d' : ℝ) ∧ (mNat p₁ p₂ q₁ q₂ n₁' n₂'₀ ℓ₁' ℓ₂' d' : ℝ) ≤ M :=
      (mem_dyadic_iff (by linarith only [hM])).mp hv₀'.2.2.2.1
    rw [← mReal_eq_mNat_of_validM hv₀] at hm1; rw [← mReal_eq_mNat_of_validM hv₀'] at hm2
    exact ⟨hm1.1, hm1.2, hm2.1, hm2.2⟩
  have hne : I_set.Nonempty := ⟨n₂'₀, hn₂₀_I⟩
  set lo := I_set.min' hne; set hi := I_set.max' hne
  have hI_eq : I_set = Finset.Icc lo hi := by
    ext x; constructor
    · intro hx; exact Finset.mem_Icc.mpr ⟨I_set.min'_le x hx, I_set.le_max' x hx⟩
    · intro hx; obtain ⟨hlox, hxhi⟩ := Finset.mem_Icc.mp hx
      obtain ⟨hlo_dy, hlo_r1, hlo_r2, hlo_r3, hlo_r4⟩ := Finset.mem_filter.mp (I_set.min'_mem hne)
      obtain ⟨hhi_dy, hhi_r1, hhi_r2, hhi_r3, hhi_r4⟩ := Finset.mem_filter.mp (I_set.max'_mem hne)
      have hx_dy : x ∈ dyadic (N / ((q₁ * q₂ : ℕ) : ℝ)) := by
        unfold dyadic at hlo_dy hhi_dy ⊢; rw [Finset.mem_Ioc] at hlo_dy hhi_dy ⊢
        exact ⟨lt_of_lt_of_le hlo_dy.1 hlox, hxhi.trans hhi_dy.2⟩
      have hr1 := mReal_mem_Ioc_of_le_le (Nat.cast_le.mpr hlox) (Nat.cast_le.mpr hxhi) ⟨hlo_r1, hlo_r2⟩ ⟨hhi_r1, hhi_r2⟩
      have hr2 := mReal_mem_Ioc_of_le_le (Nat.cast_le.mpr hlox) (Nat.cast_le.mpr hxhi) ⟨hlo_r3, hlo_r4⟩ ⟨hhi_r3, hhi_r4⟩
      exact Finset.mem_filter.mpr ⟨hx_dy, hr1.1, hr1.2, hr2.1, hr2.2⟩
  have hcop_iff : ∀ x : ℕ, (Nat.Coprime x (b * q₁ * q₂ * n₁') ∧ Nat.Coprime (ℓ₁ * ℓ₂) x ∧ Nat.Coprime (ℓ₁' * ℓ₂') x) ↔
      Nat.Coprime x (γ * δ) := fun x => by
    constructor
    · rintro ⟨h1, h2, h3⟩
      have hxb := h1.coprime_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)
      have hxq1 := h1.coprime_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
      have hxq2 := h1.coprime_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
      have hxn1 := h1.coprime_dvd_right (dvd_mul_left _ _)
      exact ((((h2.coprime_dvd_left ((Nat.div_dvd_of_dvd hq1).trans (dvd_mul_right _ _))).symm.mul_right
        (h3.coprime_dvd_left ((Nat.div_dvd_of_dvd hq1').trans (dvd_mul_right _ _))).symm).mul_right hxq1).mul_right
        (h2.coprime_dvd_left (hp1.trans (dvd_mul_right _ _))).symm).mul_right hxn1 |>.mul_right
        (((hxb.mul_right hxq2).mul_right (h2.coprime_dvd_left (dvd_mul_left _ _)).symm).mul_right
          (h3.coprime_dvd_left (dvd_mul_left _ _)).symm)
    · intro h
      have hγ := h.coprime_mul_right_right; have hδ := h.coprime_mul_left_right
      have hxq1 := hγ.coprime_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
      have hxl1 : Nat.Coprime x ℓ₁ := by
        rw [← Nat.mul_div_cancel' hq1]
        exact hxq1.mul_right (hγ.coprime_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) _))
      have hxl1' : Nat.Coprime x ℓ₁' := by
        rw [← Nat.mul_div_cancel' hq1']
        exact hxq1.mul_right (hγ.coprime_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _))
      exact ⟨(((hδ.coprime_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)).mul_right hxq1).mul_right
        (hδ.coprime_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _))).mul_right
        (hγ.coprime_dvd_right (dvd_mul_left _ _)),
        (hxl1.mul_right (hδ.coprime_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left _ _) _))).symm,
        (hxl1'.mul_right (hδ.coprime_dvd_right (dvd_mul_left _ _))).symm⟩
  have hk_lcm : k = Nat.lcm (b * q₁ * (p₂ / g₂) * η * d.natAbs) (b * q₁ * (p₂ / g₂) * η * d'.natAbs) := by
    rw [lcm_mul_left_nz]; dsimp [k]; ring
  refine ⟨lo, hi, I_set.min'_le hi (I_set.max'_mem hne), hI_eq ▸ Finset.filter_subset _ _,
    fun x hx => by rw [← hI_eq] at hx; exact (Finset.mem_filter.mp hx).2, ?_⟩
  ext x; simp only [Finset.mem_filter, n2Set, mem_innerSet_iff_nz, ← hI_eq]; constructor
  · rintro ⟨⟨hx_dy, hx_cop⟩, ⟨_, _, _, _, _, _, _, hcop_x, _, hvx⟩, ⟨_, _, _, _, _, _, _, hcop_x', _, hvx'⟩⟩
    have hm1 : M / 2 < (mNat p₁ p₂ q₁ q₂ n₁' x ℓ₁ ℓ₂ d : ℝ) ∧ (mNat p₁ p₂ q₁ q₂ n₁' x ℓ₁ ℓ₂ d : ℝ) ≤ M :=
      (mem_dyadic_iff (by linarith only [hM])).mp hvx.2.2.2.1
    have hm2 : M / 2 < (mNat p₁ p₂ q₁ q₂ n₁' x ℓ₁' ℓ₂' d' : ℝ) ∧ (mNat p₁ p₂ q₁ q₂ n₁' x ℓ₁' ℓ₂' d' : ℝ) ≤ M :=
      (mem_dyadic_iff (by linarith only [hM])).mp hvx'.2.2.2.1
    rw [← mReal_eq_mNat_of_validM hvx] at hm1; rw [← mReal_eq_mNat_of_validM hvx'] at hm2
    have h1 := (validM_iff_modEq_single hM hA hpq hn₂₀ hc hu₀ hm1).mp hvx
    have h2 := (validM_iff_modEq_single hM hA hpq hn₂₀ hc hu₀' hm2).mp hvx'
    refine ⟨Finset.mem_filter.mpr ⟨hx_dy, hm1.1, hm1.2, hm2.1, hm2.2⟩, ?_,
      (hcop_iff x).mp ⟨hx_cop, hcop_x.coprime_mul_left_right, hcop_x'.coprime_mul_left_right⟩⟩
    rw [hk_lcm]
    exact Int.modEq_iff_dvd.mpr (Int.natCast_dvd.mpr (Nat.lcm_dvd
      (Int.natCast_dvd.mp (Int.modEq_iff_dvd.mp h1)) (Int.natCast_dvd.mp (Int.modEq_iff_dvd.mp h2))))
  · rintro ⟨hx_I, hk_mod, hcop_gd⟩
    obtain ⟨hx_dy, hr1, hr2, hr3, hr4⟩ := Finset.mem_filter.mp hx_I
    obtain ⟨hx_cop, hcop_l12, hcop_l12'⟩ := (hcop_iff x).mpr hcop_gd
    have hvx := (validM_iff_modEq_single hM hA hpq hn₂₀ hc hu₀ ⟨hr1, hr2⟩).mpr
      (hk_mod.of_dvd (Int.natCast_dvd_natCast.mpr (hk_lcm ▸ Nat.dvd_lcm_left _ _)))
    have hvx' := (validM_iff_modEq_single hM hA hpq hn₂₀ hc hu₀' ⟨hr3, hr4⟩).mpr
      (hk_mod.of_dvd (Int.natCast_dvd_natCast.mpr (hk_lcm ▸ Nat.dvd_lcm_right _ _)))
    exact ⟨⟨hx_dy, hx_cop⟩,
      ⟨hℓ1, hℓ2, hdR, hp1, hq1, hp2, hq2, hcop_all.coprime_mul_right_right.mul_right hcop_l12, hcop12, hvx⟩,
      ⟨hℓ1', hℓ2', hd'R, hp1', hq1', hp2', hq2', hcop_all'.coprime_mul_right_right.mul_right hcop_l12', hcop12', hvx'⟩⟩

-- Section 4: Exact phase rewriting on n2'

noncomputable def phiSmooth (b p₁ p₂ q₁ q₂ n₁' ℓ₁ ℓ₂ ℓ₁' ℓ₂' a₁ a₁' a₂ : ℕ)
    (d d' ϑ : ℤ) (lam : ℝ) (x : ℕ) : ℝ :=
  let lt1 := ℓ₁ / q₁; let lt1' := ℓ₁' / q₁; let γ := lt1 * lt1' * q₁ * p₁ * n₁'
  (-((ϑ : ℝ) * (a₂ : ℝ) * ((d : ℝ) * (lt1' : ℝ) - (d' : ℝ) * (lt1 : ℝ))) /
      ((b : ℝ) * (γ : ℝ) * (q₂ : ℝ) * (x : ℝ))) +
    lam * ((ϑ : ℝ) * (a₁ : ℝ)) / (mReal p₁ p₂ q₁ q₂ n₁' ℓ₁ ℓ₂ d (x : ℝ) * ((b * (p₁ * p₂ * n₁') : ℕ) : ℝ)) -
    lam * ((ϑ : ℝ) * (a₂ : ℝ)) / (mReal p₁ p₂ q₁ q₂ n₁' ℓ₁ ℓ₂ d (x : ℝ) * ((b * (q₁ * q₂ * x) : ℕ) : ℝ)) -
    lam * ((ϑ : ℝ) * (a₁' : ℝ)) / (mReal p₁ p₂ q₁ q₂ n₁' ℓ₁' ℓ₂' d' (x : ℝ) * ((b * (p₁ * p₂ * n₁') : ℕ) : ℝ)) +
    lam * ((ϑ : ℝ) * (a₂ : ℝ)) / (mReal p₁ p₂ q₁ q₂ n₁' ℓ₁' ℓ₂' d' (x : ℝ) * ((b * (q₁ * q₂ * x) : ℕ) : ℝ))

noncomputable def phaseConst (b p₁ p₂ q₁ q₂ n₁' n₂'₀ c ℓ₁ ℓ₁' a₁ a₁' a₂ : ℕ) (d d' ϑ : ℤ) : ℂ :=
  let lt1 := ℓ₁ / q₁; let lt1' := ℓ₁' / q₁; let γ := lt1 * lt1' * q₁ * p₁ * n₁'
  eC ((((ϑ * (a₁ : ℤ) * (invVal (c * (p₁ * n₁')) (b * p₂) : ℤ) : ℤ) : ℝ) / ((b * p₂ : ℕ) : ℝ)) -
      (((ϑ * (a₁' : ℤ) * (invVal (c * (p₁ * n₁')) (b * p₂) : ℤ) : ℤ) : ℝ) / ((b * p₂ : ℕ) : ℝ)) +
      (((ϑ * (a₂ : ℤ) * (d * (lt1' : ℤ) - d' * (lt1 : ℤ)) *
        (invVal (γ * (q₂ * n₂'₀)) b : ℤ) : ℤ) : ℝ) / (b : ℝ)))

noncomputable def alphaK (b p₁ p₂ q₁ q₂ n₁' ℓ₁ ℓ₂ ℓ₁' ℓ₂' a₁ a₁' a₂ : ℕ) (d d' ϑ : ℤ) : ℤ :=
  let lt1 := ℓ₁ / q₁; let lt1' := ℓ₁' / q₁; let lt2 := ℓ₂ / p₂; let lt2' := ℓ₂' / p₂
  let γ := lt1 * lt1' * q₁ * p₁ * n₁'
  ϑ * deltaVal p₂ q₁ ℓ₁ ℓ₂ ℓ₁' ℓ₂' d d' a₁ a₁' a₂ * (invVal (b * p₂ * lt2 * lt2' * q₂) γ : ℤ)

private lemma eC_phase_p1n1_term
    {b p₁ p₂ q₁ q₂ n₁' n₂' lt1 lt1' lt2 lt2' a : ℕ} {d ϑ : ℤ}
    (hp1n1 : 1 ≤ p₁ * n₁') (hγ_pos : 1 ≤ lt1 * lt1' * q₁ * p₁ * n₁')
    (hcop_Dlt : Nat.Coprime (b * p₂ * lt2 * lt2' * q₂) (lt1 * lt1' * q₁ * p₁ * n₁'))
    (hcop_n2 : Nat.Coprime n₂' (lt1 * lt1' * q₁ * p₁ * n₁')) :
    let γ := lt1 * lt1' * q₁ * p₁ * n₁'; let D_lt := b * p₂ * lt2 * lt2' * q₂
    eC (((ϑ * d * (a : ℤ) * (invVal (b * p₂ * lt2 * q₂ * n₂') (p₁ * n₁') : ℤ) : ℤ) : ℝ) / ((p₁ * n₁' : ℕ) : ℝ)) =
      eC (((ϑ * d * (a : ℤ) * (lt2' : ℤ) * ((lt1 * lt1' * q₁ : ℕ) : ℤ) *
            (invVal D_lt γ : ℤ) * (invVal n₂' γ : ℤ) : ℤ) : ℝ) / (γ : ℝ)) := by
  dsimp only; set γ := lt1 * lt1' * q₁ * p₁ * n₁'; set D_lt := b * p₂ * lt2 * lt2' * q₂; set F := lt1 * lt1' * q₁
  have hγ_eq : γ = F * (p₁ * n₁') := by dsimp [γ, F]; ring
  have hp1n1_dvd : p₁ * n₁' ∣ γ := ⟨F, by rw [hγ_eq, mul_comm]⟩
  have hD_n2_cop : Nat.Coprime (D_lt * n₂') γ := hcop_Dlt.mul_left hcop_n2
  have hD_eq : lt2' * (b * p₂ * lt2 * q₂ * n₂') = D_lt * n₂' := by dsimp [D_lt]; ring
  have hm1 : invVal (b * p₂ * lt2 * q₂ * n₂') (p₁ * n₁') ≡ lt2' * invVal (D_lt * n₂') (p₁ * n₁') [MOD p₁ * n₁'] := by
    rw [← hD_eq]
    exact invVal_cancel_left_mod hp1n1
      (coprime_of_dvds hD_n2_cop ⟨b * p₂ * lt2 * q₂ * n₂', hD_eq.symm⟩ hp1n1_dvd)
      (coprime_of_dvds hD_n2_cop ⟨lt2', by rw [← hD_eq, mul_comm]⟩ hp1n1_dvd)
  have hm_all : invVal (b * p₂ * lt2 * q₂ * n₂') (p₁ * n₁') ≡ lt2' * (invVal D_lt γ * invVal n₂' γ) [MOD p₁ * n₁'] :=
    hm1.trans (((invVal_modEq_of_dvd hp1n1 hγ_pos hp1n1_dvd hD_n2_cop).trans
      ((invVal_mul_mod hγ_pos hcop_Dlt hcop_n2).of_dvd hp1n1_dvd)).mul_left lt2')
  rw [eC_div_eq_of_modEq hp1n1 ((Int.natCast_modEq_iff.mpr hm_all).mul_left (ϑ * d * (a : ℤ)))]
  congr 1
  have hF_pos : 1 ≤ F := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at hγ_eq; omega
  have hF0 : (F : ℝ) ≠ 0 := by positivity
  have hpn0 : ((p₁ * n₁' : ℕ) : ℝ) ≠ 0 := by positivity
  rw [show (γ : ℝ) = (F : ℝ) * ((p₁ * n₁' : ℕ) : ℝ) by exact_mod_cast hγ_eq]
  simp only [Int.cast_mul, Int.cast_natCast, Nat.cast_mul]; field_simp [hF0, hpn0]

private lemma eC_phase_q2n2_rec
    {b p₁ p₂ q₁ q₂ n₁' n₂'₀ n₂' lt1 lt1' lt2 lt2' a₂ : ℕ} {d d' ϑ : ℤ}
    (hb : 1 ≤ b) (hq2n2 : 1 ≤ q₂ * n₂') (hγ_pos : 1 ≤ lt1 * lt1' * q₁ * p₁ * n₁')
    (hcop_γ_q2n2 : Nat.Coprime (lt1 * lt1' * q₁ * p₁ * n₁') (q₂ * n₂'))
    (hcop_γ_b : Nat.Coprime (lt1 * lt1' * q₁ * p₁ * n₁') b)
    (hcop_q2n2_b : Nat.Coprime (q₂ * n₂') b)
    (hcop_γ_n2 : Nat.Coprime (lt1 * lt1' * q₁ * p₁ * n₁') n₂')
    (hcop_Dlt_γ : Nat.Coprime (b * p₂ * lt2 * lt2' * q₂) (lt1 * lt1' * q₁ * p₁ * n₁'))
    (hn2_mod_b : n₂' ≡ n₂'₀ [MOD b]) :
    let γ := lt1 * lt1' * q₁ * p₁ * n₁'; let D_lt := b * p₂ * lt2 * lt2' * q₂
    eC (-(((ϑ * d * (a₂ : ℤ) * (invVal (b * q₁ * lt1 * p₁ * n₁') (q₂ * n₂') : ℤ) : ℤ) : ℝ) / ((q₂ * n₂' : ℕ) : ℝ)) +
        (((ϑ * d' * (a₂ : ℤ) * (invVal (b * q₁ * lt1' * p₁ * n₁') (q₂ * n₂') : ℤ) : ℤ) : ℝ) / ((q₂ * n₂' : ℕ) : ℝ))) =
      eC (((ϑ * (a₂ : ℤ) * (d * (lt1' : ℤ) - d' * (lt1 : ℤ)) *
          ((p₂ * lt2 * lt2' : ℕ) : ℤ) * (invVal D_lt γ : ℤ) * (invVal n₂' γ : ℤ) : ℤ) : ℝ) / (γ : ℝ)) *
      eC (((ϑ * (a₂ : ℤ) * (d * (lt1' : ℤ) - d' * (lt1 : ℤ)) *
          (invVal (γ * (q₂ * n₂'₀)) b : ℤ) : ℤ) : ℝ) / (b : ℝ)) *
      eC (-((ϑ : ℝ) * (a₂ : ℝ) * ((d : ℝ) * (lt1' : ℝ) - (d' : ℝ) * (lt1 : ℝ))) /
          ((b : ℝ) * (γ : ℝ) * (q₂ : ℝ) * (n₂' : ℝ))) := by
  dsimp only; set γ := lt1 * lt1' * q₁ * p₁ * n₁'; set D_lt := b * p₂ * lt2 * lt2' * q₂
  set K_rec : ℤ := ϑ * (a₂ : ℤ) * (d * (lt1' : ℤ) - d' * (lt1 : ℤ))
  have hγb_cop : Nat.Coprime (γ * b) (q₂ * n₂') := hcop_γ_q2n2.mul_left hcop_q2n2_b.symm
  have heq1 : lt1' * (b * q₁ * lt1 * p₁ * n₁') = γ * b := by dsimp [γ]; ring
  have heq2 : lt1 * (b * q₁ * lt1' * p₁ * n₁') = γ * b := by dsimp [γ]; ring
  have hm1 : invVal (b * q₁ * lt1 * p₁ * n₁') (q₂ * n₂') ≡ lt1' * invVal (γ * b) (q₂ * n₂') [MOD q₂ * n₂'] := by
    rw [← heq1]; exact invVal_cancel_left_mod hq2n2
      (hγb_cop.coprime_dvd_left ⟨_, heq1.symm⟩) (hγb_cop.coprime_dvd_left ⟨lt1', by rw [← heq1, mul_comm]⟩)
  have hm2 : invVal (b * q₁ * lt1' * p₁ * n₁') (q₂ * n₂') ≡ lt1 * invVal (γ * b) (q₂ * n₂') [MOD q₂ * n₂'] := by
    rw [← heq2]; exact invVal_cancel_left_mod hq2n2
      (hγb_cop.coprime_dvd_left ⟨_, heq2.symm⟩) (hγb_cop.coprime_dvd_left ⟨lt1, by rw [← heq2, mul_comm]⟩)
  have hcomb_q :
      eC (-(((ϑ * d * (a₂ : ℤ) * (invVal (b * q₁ * lt1 * p₁ * n₁') (q₂ * n₂') : ℤ) : ℤ) : ℝ) / ((q₂ * n₂' : ℕ) : ℝ)) +
          (((ϑ * d' * (a₂ : ℤ) * (invVal (b * q₁ * lt1' * p₁ * n₁') (q₂ * n₂') : ℤ) : ℤ) : ℝ) / ((q₂ * n₂' : ℕ) : ℝ))) =
      eC ((((-K_rec) * (invVal (γ * b) (q₂ * n₂') : ℤ) : ℤ) : ℝ) / ((q₂ * n₂' : ℕ) : ℝ)) := by
    rw [show -(((ϑ * d * (a₂ : ℤ) * (invVal (b * q₁ * lt1 * p₁ * n₁') (q₂ * n₂') : ℤ) : ℤ) : ℝ) / ((q₂ * n₂' : ℕ) : ℝ)) +
        (((ϑ * d' * (a₂ : ℤ) * (invVal (b * q₁ * lt1' * p₁ * n₁') (q₂ * n₂') : ℤ) : ℤ) : ℝ) / ((q₂ * n₂' : ℕ) : ℝ)) =
      ((-(ϑ * d * (a₂ : ℤ) * (invVal (b * q₁ * lt1 * p₁ * n₁') (q₂ * n₂') : ℤ)) +
        ϑ * d' * (a₂ : ℤ) * (invVal (b * q₁ * lt1' * p₁ * n₁') (q₂ * n₂') : ℤ) : ℤ) : ℝ) / ((q₂ * n₂' : ℕ) : ℝ) by push_cast; ring]
    refine eC_div_eq_of_modEq hq2n2 ?_
    convert ((Int.natCast_modEq_iff.mpr hm1).mul_left (ϑ * d * (a₂ : ℤ))).neg.add
      ((Int.natCast_modEq_iff.mpr hm2).mul_left (ϑ * d' * (a₂ : ℤ))) using 1; dsimp [K_rec]; ring
  rw [hcomb_q]
  obtain ⟨z, hz⟩ := reciprocity_three hγ_pos hq2n2 hb hcop_γ_q2n2 hcop_γ_b hcop_q2n2_b
  have hrec : eC ((((-K_rec) * (invVal (γ * b) (q₂ * n₂') : ℤ) : ℤ) : ℝ) / ((q₂ * n₂' : ℕ) : ℝ)) =
      eC (((K_rec * (invVal ((q₂ * n₂') * b) γ : ℤ) : ℤ) : ℝ) / (γ : ℝ)) *
      eC (((K_rec * (invVal (γ * (q₂ * n₂')) b : ℤ) : ℤ) : ℝ) / (b : ℝ)) *
      eC (-(K_rec : ℝ) / ((b : ℝ) * (γ : ℝ) * (q₂ : ℝ) * (n₂' : ℝ))) := by
    rw [← eC_add, ← eC_add]; apply eC_eq_of_int_sub (k := -K_rec * z)
    have hmul := congrArg (fun t => -(K_rec : ℝ) * t) hz
    rw [Nat.cast_mul q₂ n₂'] at hmul ⊢
    simp only [Int.cast_mul, Int.cast_neg, Int.cast_natCast]
    have h1 : -(K_rec : ℝ) * (invVal (γ * b) (q₂ * n₂') : ℝ) / ((q₂ : ℝ) * (n₂' : ℝ)) -
        ((K_rec : ℝ) * (invVal (q₂ * n₂' * b) γ : ℝ) / (γ : ℝ) +
          (K_rec : ℝ) * (invVal (γ * (q₂ * n₂')) b : ℝ) / (b : ℝ) +
          -(K_rec : ℝ) / ((b : ℝ) * (γ : ℝ) * (q₂ : ℝ) * (n₂' : ℝ))) =
        -(K_rec : ℝ) * ((invVal (γ * b) (q₂ * n₂') : ℝ) / ((q₂ : ℝ) * (n₂' : ℝ)) +
          (invVal (q₂ * n₂' * b) γ : ℝ) / (γ : ℝ) + (invVal (γ * (q₂ * n₂')) b : ℝ) / (b : ℝ) -
          1 / ((γ : ℝ) * ((q₂ : ℝ) * (n₂' : ℝ)) * (b : ℝ))) := by ring
    linarith only [hmul, h1]
  rw [hrec, invVal_eq_of_modEq ((hn2_mod_b.mul_left q₂).mul_left γ)]
  have hD_n2_eq : (p₂ * lt2 * lt2') * ((q₂ * n₂') * b) = D_lt * n₂' := by dsimp [D_lt]; ring
  have hD_n2_cop : Nat.Coprime (D_lt * n₂') γ := hcop_Dlt_γ.mul_left hcop_γ_n2.symm
  have hm_γ : invVal ((q₂ * n₂') * b) γ ≡ (p₂ * lt2 * lt2') * (invVal D_lt γ * invVal n₂' γ) [MOD γ] := by
    have h1 : invVal ((q₂ * n₂') * b) γ ≡ (p₂ * lt2 * lt2') * invVal (D_lt * n₂') γ [MOD γ] := by
      rw [← hD_n2_eq]; exact invVal_cancel_left_mod hγ_pos
        (hD_n2_cop.coprime_dvd_left ⟨_, hD_n2_eq.symm⟩) (hD_n2_cop.coprime_dvd_left ⟨_, by rw [← hD_n2_eq, mul_comm]⟩)
    exact h1.trans ((invVal_mul_mod hγ_pos hcop_Dlt_γ hcop_γ_n2.symm).mul_left _)
  have hinv_γ : eC (((K_rec * (invVal ((q₂ * n₂') * b) γ : ℤ) : ℤ) : ℝ) / (γ : ℝ)) =
      eC (((K_rec * ((p₂ * lt2 * lt2' : ℕ) : ℤ) * (invVal D_lt γ : ℤ) * (invVal n₂' γ : ℤ) : ℤ) : ℝ) / (γ : ℝ)) :=
    eC_div_eq_of_modEq hγ_pos (by convert (Int.natCast_modEq_iff.mpr hm_γ).mul_left K_rec using 1; simp only [Nat.cast_mul]; ring)
  rw [hinv_γ]
  have hKcast : (K_rec : ℝ) = (ϑ : ℝ) * (a₂ : ℝ) * ((d : ℝ) * (lt1' : ℝ) - (d' : ℝ) * (lt1 : ℝ)) := by
    dsimp [K_rec]; push_cast; ring
  have h3 : -((K_rec : ℝ)) / ((b : ℝ) * (γ : ℝ) * (q₂ : ℝ) * (n₂' : ℝ)) =
      -((ϑ : ℝ) * (a₂ : ℝ) * ((d : ℝ) * (lt1' : ℝ) - (d' : ℝ) * (lt1 : ℝ))) / ((b : ℝ) * (γ : ℝ) * (q₂ : ℝ) * (n₂' : ℝ)) := by
    rw [hKcast]
  rw [h3]

lemma eC_tb_phase_rewrite
    {b η L : ℕ} {M N lam : ℝ} {Lset : Finset ℕ} {ϑ : ℤ}
    {p₁ p₂ q₁ q₂ n₁' n₂'₀ n₂' c ℓ₁ ℓ₂ ℓ₁' ℓ₂' a₁ a₁' a₂ : ℕ} {d d' : ℤ}
    (hb : 1 ≤ b) (hA : IsAmpSet L Lset) (hpq : (p₁, p₂, q₁, q₂) ∈ quadSet b Lset ϑ)
    (hn₁ : n₁' ∈ n1Set b N ϑ p₁ p₂) (hn₂ : n₂' ∈ n2Set b N q₁ q₂ n₁') (hc : c ∈ cSet b q₁ p₂)
    (hu : (ℓ₁, ℓ₂, d) ∈ innerSet b η L M N Lset ϑ p₁ p₂ q₁ q₂ n₁' n₂' c)
    (hu' : (ℓ₁', ℓ₂', d') ∈ innerSet b η L M N Lset ϑ p₁ p₂ q₁ q₂ n₁' n₂' c)
    (hcop_ll : Nat.Coprime (ℓ₁ * ℓ₁') (ℓ₂ * ℓ₂')) (hn2_mod_b : n₂' ≡ n₂'₀ [MOD b]) :
    let lt1 := ℓ₁ / q₁; let lt1' := ℓ₁' / q₁; let γ := lt1 * lt1' * q₁ * p₁ * n₁'
    eC (phaseDiff b (mNat p₁ p₂ q₁ q₂ n₁' n₂' ℓ₁ ℓ₂ d) (p₁ * p₂ * n₁') (q₁ * q₂ * n₂') a₁ a₂ ϑ lam -
        phaseDiff b (mNat p₁ p₂ q₁ q₂ n₁' n₂' ℓ₁' ℓ₂' d') (p₁ * p₂ * n₁') (q₁ * q₂ * n₂') a₁' a₂ ϑ lam) =
      phaseConst b p₁ p₂ q₁ q₂ n₁' n₂'₀ c ℓ₁ ℓ₁' a₁ a₁' a₂ d d' ϑ *
      eC (((alphaK b p₁ p₂ q₁ q₂ n₁' ℓ₁ ℓ₂ ℓ₁' ℓ₂' a₁ a₁' a₂ d d' ϑ * (invVal n₂' γ : ℤ) : ℤ) : ℝ) / (γ : ℝ)) *
      eC (phiSmooth b p₁ p₂ q₁ q₂ n₁' ℓ₁ ℓ₂ ℓ₁' ℓ₂' a₁ a₁' a₂ d d' ϑ lam n₂') := by
  dsimp only; set lt1 := ℓ₁ / q₁; set lt1' := ℓ₁' / q₁; set lt2 := ℓ₂ / p₂; set lt2' := ℓ₂' / p₂
  set γ := lt1 * lt1' * q₁ * p₁ * n₁'; set D_lt := b * p₂ * lt2 * lt2' * q₂
  obtain ⟨hp1_pos, hp2_pos, hq1_pos, hq2_pos⟩ := quadSet_pos hA hpq
  dsimp only at hp1_pos hp2_pos hq1_pos hq2_pos
  have hn1_pos : 1 ≤ n₁' := dyadic_pos (Finset.mem_filter.mp hn₁).1
  have hn2_pos : 1 ≤ n₂' := dyadic_pos (Finset.mem_filter.mp hn₂).1
  obtain ⟨hℓ1, _, _, _, hq1, _, _, _, _, hv⟩ := mem_innerSet_iff_nz.mp hu
  obtain ⟨hℓ1', _, _, _, hq1', _, _, _, _, hv'⟩ := mem_innerSet_iff_nz.mp hu'
  have hγ_pos : 1 ≤ γ := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
    (Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd (isAmpSet_pos hA hℓ1) hq1) hq1_pos)
      (Nat.div_pos (Nat.le_of_dvd (isAmpSet_pos hA hℓ1') hq1') hq1_pos)) hq1_pos) hp1_pos) hn1_pos
  obtain ⟨hbp2_p1n1, hbq1_q2n2, hγ_b, hγ_q2n2, hq2n2_b, hγ_n2, hDlt_γ, _⟩ :=
    inner_coprime_pack hpq hn₁ hn₂ hu hu' hcop_ll
  have hsplit1 := eC_phaseBC_split (a₁ := a₁) (a₂ := a₂) (ϑ := ϑ) (lam := lam)
    hb hp1_pos hp2_pos hq1_pos hq2_pos hn1_pos hn2_pos hbp2_p1n1 hbq1_q2n2
    (Finset.mem_filter.mp hc).2 (coprime_X_Y_of_inner hn₂ hu) hv
  have hsplit2 := eC_phaseBC_split (a₁ := a₁') (a₂ := a₂) (ϑ := ϑ) (lam := lam)
    hb hp1_pos hp2_pos hq1_pos hq2_pos hn1_pos hn2_pos hbp2_p1n1 hbq1_q2n2
    (Finset.mem_filter.mp hc).2 (coprime_X_Y_of_inner hn₂ hu') hv'
  dsimp only at hsplit1 hsplit2
  have hq2 := eC_phase_q2n2_rec (a₂ := a₂) (d := d) (d' := d') (ϑ := ϑ)
    hb (Nat.mul_pos hq2_pos hn2_pos) hγ_pos hγ_q2n2 hγ_b hq2n2_b hγ_n2 hDlt_γ hn2_mod_b
  have hp1_1 := eC_phase_p1n1_term (a := a₁) (d := d) (ϑ := ϑ)
    (Nat.mul_pos hp1_pos hn1_pos) hγ_pos hDlt_γ hγ_n2.symm
  have hp1_2 := eC_phase_p1n1_term (b := b) (p₁ := p₁) (p₂ := p₂) (q₁ := q₁) (q₂ := q₂)
    (n₁' := n₁') (n₂' := n₂') (lt1 := lt1) (lt1' := lt1') (lt2 := lt2') (lt2' := lt2)
    (a := a₁') (d := d') (ϑ := ϑ) (Nat.mul_pos hp1_pos hn1_pos) hγ_pos
    (by convert hDlt_γ using 1; ring) hγ_n2.symm
  dsimp only at hq2 hp1_1 hp1_2
  rw [show b * p₂ * lt2' * lt2 * q₂ = D_lt by dsimp [D_lt]; ring] at hp1_2
  rw [eC_sub, eC_neg, hsplit1, hsplit2]
  have hdiv_eC : ∀ x₁ y₁ x₂ y₂ : ℝ, eC x₁ * eC y₁ * (eC x₂ * eC y₂)⁻¹ = eC (x₁ - x₂) * eC (y₁ - y₂) := by
    intro x₁ y₁ x₂ y₂; rw [mul_inv, ← eC_neg, ← eC_neg]; calc _ = (eC x₁ * eC (-x₂)) * (eC y₁ * eC (-y₂)) := by ring
      _ = _ := by rw [← eC_sub, ← eC_sub]
  rw [hdiv_eC]
  have hfour : ∀ u₁ u₂ v₁ w₁ u₁' v₁' w₁' : ℝ,
      (u₁ - u₂ - v₁ - w₁) - (u₁' - u₂ - v₁' - w₁') = (u₁ - u₁') + (-v₁) + v₁' + (-w₁ + w₁') := by intros; ring
  rw [hfour, eC_add, eC_add, eC_add, eC_neg, hp1_1, hp1_2, ← eC_neg, hq2]
  have hcombine_γ :
      eC (-(((ϑ * d * (a₁ : ℤ) * (lt2' : ℤ) * ((lt1 * lt1' * q₁ : ℕ) : ℤ) * (invVal D_lt γ : ℤ) * (invVal n₂' γ : ℤ) : ℤ) : ℝ) / (γ : ℝ))) *
      eC (((ϑ * d' * (a₁' : ℤ) * (lt2 : ℤ) * ((lt1 * lt1' * q₁ : ℕ) : ℤ) * (invVal D_lt γ : ℤ) * (invVal n₂' γ : ℤ) : ℤ) : ℝ) / (γ : ℝ)) *
      eC (((ϑ * (a₂ : ℤ) * (d * (lt1' : ℤ) - d' * (lt1 : ℤ)) * ((p₂ * lt2 * lt2' : ℕ) : ℤ) * (invVal D_lt γ : ℤ) * (invVal n₂' γ : ℤ) : ℤ) : ℝ) / (γ : ℝ)) =
      eC (((alphaK b p₁ p₂ q₁ q₂ n₁' ℓ₁ ℓ₂ ℓ₁' ℓ₂' a₁ a₁' a₂ d d' ϑ * (invVal n₂' γ : ℤ) : ℤ) : ℝ) / (γ : ℝ)) := by
    rw [← eC_add, ← eC_add]; congr 1; unfold alphaK deltaVal; dsimp only [lt1, lt1', lt2, lt2', γ, D_lt]
    simp only [Int.cast_mul, Int.cast_sub, Int.cast_natCast, Nat.cast_mul]; ring
  have hcombine_c :
      eC ((((ϑ * (a₁ : ℤ) * (invVal (c * (p₁ * n₁')) (b * p₂) : ℤ) : ℤ) : ℝ) / ((b * p₂ : ℕ) : ℝ)) -
          (((ϑ * (a₁' : ℤ) * (invVal (c * (p₁ * n₁')) (b * p₂) : ℤ) : ℤ) : ℝ) / ((b * p₂ : ℕ) : ℝ))) *
      eC (((ϑ * (a₂ : ℤ) * (d * (lt1' : ℤ) - d' * (lt1 : ℤ)) * (invVal (γ * (q₂ * n₂'₀)) b : ℤ) : ℤ) : ℝ) / (b : ℝ)) =
      phaseConst b p₁ p₂ q₁ q₂ n₁' n₂'₀ c ℓ₁ ℓ₁' a₁ a₁' a₂ d d' ϑ := by rw [← eC_add]; rfl
  have hcombine_phi :
      eC (-((ϑ : ℝ) * (a₂ : ℝ) * ((d : ℝ) * (lt1' : ℝ) - (d' : ℝ) * (lt1 : ℝ))) / ((b : ℝ) * (γ : ℝ) * (q₂ : ℝ) * (n₂' : ℝ))) *
      eC ((lam * ((ϑ : ℝ) * (a₁ : ℝ)) / ((mNat p₁ p₂ q₁ q₂ n₁' n₂' ℓ₁ ℓ₂ d : ℝ) * ((b * (p₁ * p₂ * n₁') : ℕ) : ℝ)) -
           lam * ((ϑ : ℝ) * (a₂ : ℝ)) / ((mNat p₁ p₂ q₁ q₂ n₁' n₂' ℓ₁ ℓ₂ d : ℝ) * ((b * (q₁ * q₂ * n₂') : ℕ) : ℝ))) -
          (lam * ((ϑ : ℝ) * (a₁' : ℝ)) / ((mNat p₁ p₂ q₁ q₂ n₁' n₂' ℓ₁' ℓ₂' d' : ℝ) * ((b * (p₁ * p₂ * n₁') : ℕ) : ℝ)) -
           lam * ((ϑ : ℝ) * (a₂ : ℝ)) / ((mNat p₁ p₂ q₁ q₂ n₁' n₂' ℓ₁' ℓ₂' d' : ℝ) * ((b * (q₁ * q₂ * n₂') : ℕ) : ℝ)))) =
      eC (phiSmooth b p₁ p₂ q₁ q₂ n₁' ℓ₁ ℓ₂ ℓ₁' ℓ₂' a₁ a₁' a₂ d d' ϑ lam n₂') := by
    rw [← eC_add]; congr 1; unfold phiSmooth; dsimp only [lt1, lt1', γ]
    rw [← mReal_eq_mNat_of_validM hv, ← mReal_eq_mNat_of_validM hv']; ring
  rw [← hcombine_c, ← hcombine_γ, ← hcombine_phi]; ring

lemma gcd_alphaK_eq_gcd_deltaVal
    {b η L : ℕ} {M N : ℝ} {Lset : Finset ℕ} {ϑ : ℤ}
    {p₁ p₂ q₁ q₂ n₁' n₂' c ℓ₁ ℓ₂ ℓ₁' ℓ₂' a₁ a₁' a₂ γ₁ : ℕ} {d d' : ℤ}
    (hA : IsAmpSet L Lset) (hpq : (p₁, p₂, q₁, q₂) ∈ quadSet b Lset ϑ)
    (hn₁ : n₁' ∈ n1Set b N ϑ p₁ p₂) (hn₂ : n₂' ∈ n2Set b N q₁ q₂ n₁')
    (hu : (ℓ₁, ℓ₂, d) ∈ innerSet b η L M N Lset ϑ p₁ p₂ q₁ q₂ n₁' n₂' c)
    (hu' : (ℓ₁', ℓ₂', d') ∈ innerSet b η L M N Lset ϑ p₁ p₂ q₁ q₂ n₁' n₂' c)
    (hcop_ll : Nat.Coprime (ℓ₁ * ℓ₁') (ℓ₂ * ℓ₂'))
    (hγ₁_dvd : γ₁ ∣ (ℓ₁ / q₁) * (ℓ₁' / q₁) * q₁ * p₁ * n₁') :
    Nat.gcd (alphaK b p₁ p₂ q₁ q₂ n₁' ℓ₁ ℓ₂ ℓ₁' ℓ₂' a₁ a₁' a₂ d d' ϑ).natAbs γ₁ =
      Nat.gcd (deltaVal p₂ q₁ ℓ₁ ℓ₂ ℓ₁' ℓ₂' d d' a₁ a₁' a₂).natAbs γ₁ := by
  obtain ⟨hp1_pos, _, hq1_pos, _⟩ := quadSet_pos hA hpq
  obtain ⟨hℓ1, _, _, _, hq1, _, _, _, _, _⟩ := mem_innerSet_iff_nz.mp hu
  obtain ⟨hℓ1', _, _, _, hq1', _, _, _, _, _⟩ := mem_innerSet_iff_nz.mp hu'
  have hγ_pos : 1 ≤ (ℓ₁ / q₁) * (ℓ₁' / q₁) * q₁ * p₁ * n₁' :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
      (Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd (isAmpSet_pos hA hℓ1) hq1) hq1_pos)
        (Nat.div_pos (Nat.le_of_dvd (isAmpSet_pos hA hℓ1') hq1') hq1_pos)) hq1_pos) hp1_pos)
      (dyadic_pos (Finset.mem_filter.mp hn₁).1)
  obtain ⟨_, _, _, _, _, _, hDlt_γ, hϑ_γ⟩ := inner_coprime_pack hpq hn₁ hn₂ hu hu' hcop_ll
  have hcop_inv : Nat.Coprime (invVal (b * p₂ * (ℓ₂ / p₂) * (ℓ₂' / p₂) * q₂) ((ℓ₁ / q₁) * (ℓ₁' / q₁) * q₁ * p₁ * n₁')) γ₁ :=
    (coprime_invVal_nz hγ_pos hDlt_γ).coprime_dvd_right hγ₁_dvd
  unfold alphaK; simp only [Int.natAbs_mul, Int.natAbs_natCast]
  rw [hcop_inv.gcd_mul_right_cancel, (hϑ_γ.coprime_dvd_right hγ₁_dvd).gcd_mul_left_cancel]

-- Section 5: Smooth phase total variation bound

private lemma tv_inv_nat_le {lo hi : ℕ} (hlo : 1 ≤ lo) (hle : lo ≤ hi) :
    ∑ x ∈ Finset.Ico lo hi, |(1 : ℝ) / (x : ℝ) - 1 / ((x + 1 : ℕ) : ℝ)| ≤ 1 / (lo : ℝ) := by
  have hanti : ∀ x ∈ Finset.Ico lo hi, (1 : ℝ) / ((x + 1 : ℕ) : ℝ) ≤ 1 / (x : ℝ) := fun x hx =>
    one_div_le_one_div_of_le (by have := (Finset.mem_Ico.mp hx).1; exact_mod_cast (by omega : 0 < x)) (by push_cast; linarith)
  rw [total_variation_antitone_le hle (fun x : ℕ => (1 : ℝ) / (x : ℝ)) hanti]
  linarith only [show (0 : ℝ) ≤ 1 / (hi : ℝ) by positivity]

private lemma tv_inv_mReal_le {p₁ p₂ q₁ q₂ n₁' ℓ₁ ℓ₂ lo hi : ℕ} {d : ℤ} {M : ℝ}
    (hM : 0 < M) (hd : d ≠ 0) (hle : lo ≤ hi)
    (hmem : ∀ x ∈ Finset.Icc lo hi, M / 2 < mReal p₁ p₂ q₁ q₂ n₁' ℓ₁ ℓ₂ d (x : ℝ)) :
    ∑ x ∈ Finset.Ico lo hi,
      |1 / mReal p₁ p₂ q₁ q₂ n₁' ℓ₁ ℓ₂ d (x : ℝ) - 1 / mReal p₁ p₂ q₁ q₂ n₁' ℓ₁ ℓ₂ d ((x + 1 : ℕ) : ℝ)| ≤ 2 / M := by
  set f : ℕ → ℝ := fun x => mReal p₁ p₂ q₁ q₂ n₁' ℓ₁ ℓ₂ d (x : ℝ)
  have hf_pos : ∀ x ∈ Finset.Icc lo hi, 0 < f x := fun x hx => by linarith only [hmem x hx, hM]
  have hf_inv_le : ∀ x ∈ Finset.Icc lo hi, 1 / f x ≤ 2 / M := fun x hx =>
    (div_le_div_iff₀ (hf_pos x hx) hM).mpr (by linarith only [hmem x hx])
  rcases lt_or_gt_of_ne (Int.cast_ne_zero.mpr hd : (d : ℝ) ≠ 0) with hd_neg | hd_pos
  · have hanti : ∀ x ∈ Finset.Ico lo hi, 1 / f (x + 1) ≤ 1 / f x := fun x hx => by
      obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hx
      refine one_div_le_one_div_of_le (hf_pos x (Finset.mem_Icc.mpr ⟨h1, by omega⟩)) ?_
      dsimp [f, mReal]; rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonpos_right (by have : (0 : ℝ) ≤ (((ℓ₂ / p₂) * q₂ : ℕ) : ℝ) := Nat.cast_nonneg _; push_cast; nlinarith only [this]) (inv_nonpos.mpr hd_neg.le)
    rw [total_variation_antitone_le hle (fun x => 1 / f x) hanti]
    have hhi_nn : 0 ≤ 1 / f hi := by have := hf_pos hi (Finset.mem_Icc.mpr ⟨hle, le_rfl⟩); positivity
    linarith only [hf_inv_le lo (Finset.mem_Icc.mpr ⟨le_rfl, hle⟩), hhi_nn]
  · have hmono : ∀ x ∈ Finset.Ico lo hi, 1 / f x ≤ 1 / f (x + 1) := fun x hx => by
      obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hx
      refine one_div_le_one_div_of_le (hf_pos (x + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)) ?_
      dsimp [f, mReal]
      exact div_le_div_of_nonneg_right (by have : (0 : ℝ) ≤ (((ℓ₂ / p₂) * q₂ : ℕ) : ℝ) := Nat.cast_nonneg _; push_cast; nlinarith only [this]) hd_pos.le
    rw [total_variation_monotone_le hle (fun x => 1 / f x) hmono]
    have hlo_nn : 0 ≤ 1 / f lo := by have := hf_pos lo (Finset.mem_Icc.mpr ⟨le_rfl, hle⟩); positivity
    linarith only [hf_inv_le hi (Finset.mem_Icc.mpr ⟨hle, le_rfl⟩), hlo_nn]

private lemma tv_inv_mReal_mul_x_le {p₁ p₂ q₁ q₂ n₁' ℓ₁ ℓ₂ lo hi : ℕ} {d : ℤ} {M : ℝ}
    (hM : 0 < M) (hd : d ≠ 0) (hlo : 1 ≤ lo) (hle : lo ≤ hi)
    (hmem : ∀ x ∈ Finset.Icc lo hi, M / 2 < mReal p₁ p₂ q₁ q₂ n₁' ℓ₁ ℓ₂ d (x : ℝ)) :
    ∑ x ∈ Finset.Ico lo hi,
      |1 / (mReal p₁ p₂ q₁ q₂ n₁' ℓ₁ ℓ₂ d (x : ℝ) * (x : ℝ)) -
        1 / (mReal p₁ p₂ q₁ q₂ n₁' ℓ₁ ℓ₂ d ((x + 1 : ℕ) : ℝ) * ((x + 1 : ℕ) : ℝ))| ≤ 4 / (M * (lo : ℝ)) := by
  set f : ℕ → ℝ := fun x => mReal p₁ p₂ q₁ q₂ n₁' ℓ₁ ℓ₂ d (x : ℝ)
  have hloR : (0 : ℝ) < (lo : ℝ) := by exact_mod_cast hlo
  have hstep : ∀ x ∈ Finset.Ico lo hi,
      |1 / (f x * (x : ℝ)) - 1 / (f (x + 1) * ((x + 1 : ℕ) : ℝ))| ≤
        (1 / (lo : ℝ)) * |1 / f x - 1 / f (x + 1)| + (2 / M) * |(1 : ℝ) / (x : ℝ) - 1 / ((x + 1 : ℕ) : ℝ)| := by
    intro x hx; obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hx
    rw [show 1 / (f x * (x : ℝ)) - 1 / (f (x + 1) * ((x + 1 : ℕ) : ℝ)) =
      (1 / (x : ℝ)) * (1 / f x - 1 / f (x + 1)) + (1 / f (x + 1)) * ((1 : ℝ) / (x : ℝ) - 1 / ((x + 1 : ℕ) : ℝ)) by ring]
    have hf1_pos : 0 < f (x + 1) := by linarith only [hmem (x + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), hM]
    have hf1_le : 1 / f (x + 1) ≤ 2 / M := (div_le_div_iff₀ hf1_pos hM).mpr (by linarith only [hmem (x + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)])
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (x : ℝ)), abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / f (x + 1))]
    exact add_le_add (mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hloR (by exact_mod_cast h1)) (abs_nonneg _))
      (mul_le_mul_of_nonneg_right hf1_le (abs_nonneg _))
  calc _ ≤ _ := Finset.sum_le_sum hstep
    _ = (1 / (lo : ℝ)) * (∑ x ∈ Finset.Ico lo hi, |1 / f x - 1 / f (x + 1)|) +
        (2 / M) * (∑ x ∈ Finset.Ico lo hi, |(1 : ℝ) / (x : ℝ) - 1 / ((x + 1 : ℕ) : ℝ)|) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ (1 / (lo : ℝ)) * (2 / M) + (2 / M) * (1 / (lo : ℝ)) :=
          (add_le_add (mul_le_mul_of_nonneg_left (tv_inv_mReal_le hM hd hle hmem) (by positivity))
            (mul_le_mul_of_nonneg_left (tv_inv_nat_le hlo hle) (by positivity)))
    _ = 4 / (M * (lo : ℝ)) := by ring

lemma tv_phiSmooth_le
    {b L : ℕ} {M N A lam : ℝ} {Lset : Finset ℕ} {ϑ : ℤ}
    {p₁ p₂ q₁ q₂ n₁' ℓ₁ ℓ₂ ℓ₁' ℓ₂' a₁ a₁' a₂ lo hi : ℕ} {d d' : ℤ}
    (hb : 1 ≤ b) (hM : 1 ≤ M) (hN : 1 ≤ N) (hA_ge1 : 1 ≤ A) (hlam : |lam| ≤ 1)
    (hA : IsAmpSet L Lset) (hpq : (p₁, p₂, q₁, q₂) ∈ quadSet b Lset ϑ)
    (hn₁ : n₁' ∈ n1Set b N ϑ p₁ p₂)
    (hℓ₁ : ℓ₁ ∈ Lset) (hℓ₁' : ℓ₁' ∈ Lset) (hq₁ : q₁ ∣ ℓ₁) (hq₁' : q₁ ∣ ℓ₁')
    (hd : d ∈ dRange (dMax L M N / (q₁ * p₂))) (hd' : d' ∈ dRange (dMax L M N / (q₁ * p₂)))
    (ha₁ : a₁ ∈ dyadic A) (ha₁' : a₁' ∈ dyadic A) (ha₂ : a₂ ∈ dyadic A)
    (hle : lo ≤ hi) (hlo_dy : lo ∈ dyadic (N / ((q₁ * q₂ : ℕ) : ℝ)))
    (hm1 : ∀ x ∈ Finset.Icc lo hi, M / 2 < mReal p₁ p₂ q₁ q₂ n₁' ℓ₁ ℓ₂ d (x : ℝ))
    (hm2 : ∀ x ∈ Finset.Icc lo hi, M / 2 < mReal p₁ p₂ q₁ q₂ n₁' ℓ₁' ℓ₂' d' (x : ℝ)) :
    ∑ x ∈ Finset.Ico lo hi,
      |phiSmooth b p₁ p₂ q₁ q₂ n₁' ℓ₁ ℓ₂ ℓ₁' ℓ₂' a₁ a₁' a₂ d d' ϑ lam x -
        phiSmooth b p₁ p₂ q₁ q₂ n₁' ℓ₁ ℓ₂ ℓ₁' ℓ₂' a₁ a₁' a₂ d d' ϑ lam (x + 1)| ≤
      48 * ((|ϑ| : ℤ) : ℝ) * A / ((b : ℝ) * M * N) := by
  set lt1 := ℓ₁ / q₁; set lt1' := ℓ₁' / q₁; set γ := lt1 * lt1' * q₁ * p₁ * n₁'
  obtain ⟨hp1_pos, hp2_pos, hq1_pos, hq2_pos⟩ := quadSet_pos hA hpq
  dsimp only at hp1_pos hp2_pos hq1_pos hq2_pos
  have hn1_pos : 1 ≤ n₁' := dyadic_pos (Finset.mem_filter.mp hn₁).1
  have hlo_pos : 1 ≤ lo := dyadic_pos hlo_dy
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hA.1
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hM_pos : (0 : ℝ) < M := by linarith only [hM]
  have hN_pos : (0 : ℝ) < N := by linarith only [hN]
  have hA_pos : (0 : ℝ) < A := by linarith only [hA_ge1]
  have hloR_pos : (0 : ℝ) < (lo : ℝ) := by exact_mod_cast hlo_pos
  have hp1p2n1_gt : N / 2 < ((p₁ * p₂ * n₁' : ℕ) : ℝ) := by
    have h := dyadic_gt_half (Finset.mem_filter.mp hn₁).1
    have hp12 : (0 : ℝ) < ((p₁ * p₂ : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hp1_pos hp2_pos
    rw [div_div, mul_comm ((p₁ * p₂ : ℕ) : ℝ) 2, ← div_div, div_lt_iff₀ hp12] at h; push_cast at h ⊢; linarith only [h]
  have hq1q2lo_gt : N / 2 < ((q₁ * q₂ * lo : ℕ) : ℝ) := by
    have h := dyadic_gt_half hlo_dy
    have hq12 : (0 : ℝ) < ((q₁ * q₂ : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hq1_pos hq2_pos
    rw [div_div, mul_comm ((q₁ * q₂ : ℕ) : ℝ) 2, ← div_div, div_lt_iff₀ hq12] at h; push_cast at h ⊢; linarith only [h]
  have hϑ_abs : |(ϑ : ℝ)| = ((|ϑ| : ℤ) : ℝ) := by rw [Int.cast_abs]
  set f1 : ℕ → ℝ := fun x => mReal p₁ p₂ q₁ q₂ n₁' ℓ₁ ℓ₂ d (x : ℝ)
  set f2 : ℕ → ℝ := fun x => mReal p₁ p₂ q₁ q₂ n₁' ℓ₁' ℓ₂' d' (x : ℝ)
  set C1 : ℝ := ((ϑ : ℝ) * (a₂ : ℝ) * ((d : ℝ) * (lt1' : ℝ) - (d' : ℝ) * (lt1 : ℝ))) / ((b : ℝ) * (γ : ℝ) * (q₂ : ℝ))
  set C2 : ℝ := lam * ((ϑ : ℝ) * (a₁ : ℝ)) / ((b * (p₁ * p₂ * n₁') : ℕ) : ℝ)
  set C3 : ℝ := lam * ((ϑ : ℝ) * (a₂ : ℝ)) / ((b * (q₁ * q₂) : ℕ) : ℝ)
  set C4 : ℝ := lam * ((ϑ : ℝ) * (a₁' : ℝ)) / ((b * (p₁ * p₂ * n₁') : ℕ) : ℝ)
  have hsplit_diff : ∀ x ∈ Finset.Ico lo hi,
      |phiSmooth b p₁ p₂ q₁ q₂ n₁' ℓ₁ ℓ₂ ℓ₁' ℓ₂' a₁ a₁' a₂ d d' ϑ lam x -
        phiSmooth b p₁ p₂ q₁ q₂ n₁' ℓ₁ ℓ₂ ℓ₁' ℓ₂' a₁ a₁' a₂ d d' ϑ lam (x + 1)| ≤
      |C1| * |(1 : ℝ) / (x : ℝ) - 1 / ((x + 1 : ℕ) : ℝ)| + |C2| * |1 / f1 x - 1 / f1 (x + 1)| +
      |C3| * |1 / (f1 x * (x : ℝ)) - 1 / (f1 (x + 1) * ((x + 1 : ℕ) : ℝ))| +
      |C4| * |1 / f2 x - 1 / f2 (x + 1)| +
      |C3| * |1 / (f2 x * (x : ℝ)) - 1 / (f2 (x + 1) * ((x + 1 : ℕ) : ℝ))| := fun x _ => by
    have hpe : ∀ y : ℕ, phiSmooth b p₁ p₂ q₁ q₂ n₁' ℓ₁ ℓ₂ ℓ₁' ℓ₂' a₁ a₁' a₂ d d' ϑ lam y =
        -C1 * (1 / (y : ℝ)) + C2 * (1 / f1 y) - C3 * (1 / (f1 y * (y : ℝ))) - C4 * (1 / f2 y) + C3 * (1 / (f2 y * (y : ℝ))) := fun y => by
      unfold phiSmooth; dsimp only [C1, C2, C3, C4, f1, f2, lt1, lt1', γ]; simp only [Nat.cast_mul]; ring
    rw [hpe x, hpe (x + 1)]
    rw [show (-C1 * (1 / (x : ℝ)) + C2 * (1 / f1 x) - C3 * (1 / (f1 x * (x : ℝ))) - C4 * (1 / f2 x) + C3 * (1 / (f2 x * (x : ℝ)))) -
      (-C1 * (1 / ((x + 1 : ℕ) : ℝ)) + C2 * (1 / f1 (x + 1)) - C3 * (1 / (f1 (x + 1) * ((x + 1 : ℕ) : ℝ))) - C4 * (1 / f2 (x + 1)) + C3 * (1 / (f2 (x + 1) * ((x + 1 : ℕ) : ℝ)))) =
      (((-C1 * ((1 : ℝ) / (x : ℝ) - 1 / ((x + 1 : ℕ) : ℝ)) + C2 * (1 / f1 x - 1 / f1 (x + 1))) +
        (-C3) * (1 / (f1 x * (x : ℝ)) - 1 / (f1 (x + 1) * ((x + 1 : ℕ) : ℝ)))) +
        (-C4) * (1 / f2 x - 1 / f2 (x + 1))) +
        C3 * (1 / (f2 x * (x : ℝ)) - 1 / (f2 (x + 1) * ((x + 1 : ℕ) : ℝ))) by ring]
    have habs5 : ∀ u₁ u₂ u₃ u₄ u₅ : ℝ, |u₁ + u₂ + u₃ + u₄ + u₅| ≤ |u₁| + |u₂| + |u₃| + |u₄| + |u₅| := fun u₁ u₂ u₃ u₄ u₅ => by
      have h1 := abs_add_le (u₁ + u₂ + u₃ + u₄) u₅; have h2 := abs_add_le (u₁ + u₂ + u₃) u₄
      have h3 := abs_add_le (u₁ + u₂) u₃; have h4 := abs_add_le u₁ u₂; linarith only [h1, h2, h3, h4]
    have hle5 := habs5 (-C1 * ((1 : ℝ) / (x : ℝ) - 1 / ((x + 1 : ℕ) : ℝ))) (C2 * (1 / f1 x - 1 / f1 (x + 1)))
      ((-C3) * (1 / (f1 x * (x : ℝ)) - 1 / (f1 (x + 1) * ((x + 1 : ℕ) : ℝ)))) ((-C4) * (1 / f2 x - 1 / f2 (x + 1)))
      (C3 * (1 / (f2 x * (x : ℝ)) - 1 / (f2 (x + 1) * ((x + 1 : ℕ) : ℝ))))
    simp only [abs_mul, abs_neg] at hle5; exact hle5
  have hterm_rec : ∀ (d₀ : ℤ) (ℓ₀ ℓ₀' : ℕ), d₀ ∈ dRange (dMax L M N / (q₁ * p₂)) →
      ℓ₀ ∈ Lset → q₁ ∣ ℓ₀ → ℓ₀' ∈ Lset → q₁ ∣ ℓ₀' → γ = (ℓ₀' / q₁) * ℓ₀ * p₁ * n₁' →
      |(d₀ : ℝ)| * ((ℓ₀' / q₁ : ℕ) : ℝ) / ((b : ℝ) * (γ : ℝ) * (q₂ : ℝ) * (lo : ℝ)) ≤ 12 / ((b : ℝ) * M * N) := by
    intro d₀ ℓ₀ ℓ₀' hd₀ hℓ₀ hq0 hℓ₀' hq0' hγ_nat
    have hd₀_abs : |(d₀ : ℝ)| * ((q₁ * p₂ : ℕ) : ℝ) ≤ 3 * (L : ℝ) * N / M := by
      have hmul : d₀.natAbs * (q₁ * p₂) ≤ dMax L M N :=
        (Nat.le_div_iff_mul_le (Nat.mul_pos hq1_pos hp2_pos)).mp (by have := Finset.mem_Icc.mp (Finset.mem_filter.mp hd₀).1; omega)
      rw [show |(d₀ : ℝ)| = (d₀.natAbs : ℝ) by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]]
      exact (by exact_mod_cast hmul : (d₀.natAbs : ℝ) * ((q₁ * p₂ : ℕ) : ℝ) ≤ (dMax L M N : ℝ)).trans (Nat.floor_le (by positivity))
    have hℓ₀_ge : (L : ℝ) ≤ (ℓ₀ : ℝ) := by exact_mod_cast (hA.2 ℓ₀ hℓ₀).1
    have hlt0'_pos : (0 : ℝ) < ((ℓ₀' / q₁ : ℕ) : ℝ) := by exact_mod_cast Nat.div_pos (Nat.le_of_dvd (isAmpSet_pos hA hℓ₀') hq0') hq1_pos
    have hγR : (γ : ℝ) = ((ℓ₀' / q₁ : ℕ) : ℝ) * (ℓ₀ : ℝ) * (p₁ : ℝ) * (n₁' : ℝ) := by exact_mod_cast hγ_nat
    have heq_f : |(d₀ : ℝ)| * ((ℓ₀' / q₁ : ℕ) : ℝ) / ((b : ℝ) * (γ : ℝ) * (q₂ : ℝ) * (lo : ℝ)) =
        (|(d₀ : ℝ)| * ((q₁ * p₂ : ℕ) : ℝ)) / ((b : ℝ) * (ℓ₀ : ℝ) * ((p₁ * p₂ * n₁' : ℕ) : ℝ) * ((q₁ * q₂ * lo : ℕ) : ℝ)) := by
      rw [hγR]
      have hℓ₀_ne : (ℓ₀ : ℝ) ≠ 0 := by linarith only [hL_pos, hℓ₀_ge]
      have hp1_ne : (p₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hp2_ne : (p₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hq1_ne : (q₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hq2_ne : (q₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hn1_ne : (n₁' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast; field_simp [hb_pos.ne', hlt0'_pos.ne', hℓ₀_ne, hp1_ne, hp2_ne, hq1_ne, hq2_ne, hn1_ne, hloR_pos.ne']
    rw [heq_f]
    have hden_ge : (b : ℝ) * (L : ℝ) * (N / 2) * (N / 2) ≤ (b : ℝ) * (ℓ₀ : ℝ) * ((p₁ * p₂ * n₁' : ℕ) : ℝ) * ((q₁ * q₂ * lo : ℕ) : ℝ) :=
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hℓ₀_ge hb_pos.le) hp1p2n1_gt.le (by positivity) (by positivity))
        hq1q2lo_gt.le (by positivity) (by positivity)
    calc _ ≤ (3 * (L : ℝ) * N / M) / ((b : ℝ) * (L : ℝ) * (N / 2) * (N / 2)) := div_le_div₀ (by positivity) hd₀_abs (by positivity) hden_ge
      _ = 12 / ((b : ℝ) * M * N) := by field_simp [hb_pos.ne', hL_pos.ne', hM_pos.ne', hN_pos.ne']; ring
  have hC1_bound : |C1| * (1 / (lo : ℝ)) ≤ 24 * ((|ϑ| : ℤ) : ℝ) * A / ((b : ℝ) * M * N) := by
    have ht1 := hterm_rec d ℓ₁ ℓ₁' hd hℓ₁ hq₁ hℓ₁' hq₁' (by calc γ = lt1' * (q₁ * lt1) * p₁ * n₁' := by dsimp [γ]; ring
      _ = lt1' * ℓ₁ * p₁ * n₁' := by rw [Nat.mul_div_cancel' hq₁])
    have ht2 := hterm_rec d' ℓ₁' ℓ₁ hd' hℓ₁' hq₁' hℓ₁ hq₁ (by calc γ = lt1 * (q₁ * lt1') * p₁ * n₁' := by dsimp [γ]; ring
      _ = lt1 * ℓ₁' * p₁ * n₁' := by rw [Nat.mul_div_cancel' hq₁'])
    have habs_diff : |(d : ℝ) * (lt1' : ℝ) - (d' : ℝ) * (lt1 : ℝ)| ≤ |(d : ℝ)| * (lt1' : ℝ) + |(d' : ℝ)| * (lt1 : ℝ) := by
      refine (abs_sub _ _).trans (le_of_eq ?_)
      rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (lt1' : ℝ) from Nat.cast_nonneg _),
        abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (lt1 : ℝ) from Nat.cast_nonneg _)]
    have hC1_eq : |C1| * (1 / (lo : ℝ)) = ((|ϑ| : ℤ) : ℝ) * (a₂ : ℝ) *
        (|(d : ℝ) * (lt1' : ℝ) - (d' : ℝ) * (lt1 : ℝ)| / ((b : ℝ) * (γ : ℝ) * (q₂ : ℝ) * (lo : ℝ))) := by
      dsimp [C1]; rw [abs_div, abs_mul, abs_mul, hϑ_abs,
        abs_of_nonneg (show (0 : ℝ) ≤ (a₂ : ℝ) from Nat.cast_nonneg _),
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (b : ℝ) * (γ : ℝ) * (q₂ : ℝ))]; ring
    rw [hC1_eq]
    have hfrac : |(d : ℝ) * (lt1' : ℝ) - (d' : ℝ) * (lt1 : ℝ)| / ((b : ℝ) * (γ : ℝ) * (q₂ : ℝ) * (lo : ℝ)) ≤ 24 / ((b : ℝ) * M * N) := by
      calc _ ≤ (|(d : ℝ)| * (lt1' : ℝ) + |(d' : ℝ)| * (lt1 : ℝ)) / ((b : ℝ) * (γ : ℝ) * (q₂ : ℝ) * (lo : ℝ)) :=
            div_le_div_of_nonneg_right habs_diff (by positivity)
        _ = _ := add_div _ _ _
        _ ≤ 12 / ((b : ℝ) * M * N) + 12 / ((b : ℝ) * M * N) := add_le_add ht1 ht2
        _ = 24 / ((b : ℝ) * M * N) := by ring
    calc _ ≤ (((|ϑ| : ℤ) : ℝ) * A) * (24 / ((b : ℝ) * M * N)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (dyadic_le hA_pos.le ha₂) (by exact_mod_cast abs_nonneg ϑ)) hfrac (by positivity) (by positivity)
      _ = 24 * ((|ϑ| : ℤ) : ℝ) * A / ((b : ℝ) * M * N) := by ring
  have hC_p1n1 : ∀ a ∈ dyadic A, |lam * ((ϑ : ℝ) * (a : ℝ)) / ((b * (p₁ * p₂ * n₁') : ℕ) : ℝ)| ≤
      2 * ((|ϑ| : ℤ) : ℝ) * A / ((b : ℝ) * N) := fun a ha => by
    rw [abs_div, abs_mul, abs_mul, hϑ_abs,
      abs_of_nonneg (show (0 : ℝ) ≤ (a : ℝ) from Nat.cast_nonneg _),
      abs_of_nonneg (show (0 : ℝ) ≤ ((b * (p₁ * p₂ * n₁') : ℕ) : ℝ) from Nat.cast_nonneg _)]
    have hnum : |lam| * (((|ϑ| : ℤ) : ℝ) * (a : ℝ)) ≤ ((|ϑ| : ℤ) : ℝ) * A := by
      calc _ ≤ 1 * (((|ϑ| : ℤ) : ℝ) * A) := mul_le_mul hlam
            (mul_le_mul_of_nonneg_left (dyadic_le hA_pos.le ha) (by exact_mod_cast abs_nonneg ϑ)) (by positivity) (by norm_num)
        _ = _ := one_mul _
    calc _ ≤ (((|ϑ| : ℤ) : ℝ) * A) / ((b : ℝ) * (N / 2)) :=
          div_le_div₀ (by positivity) hnum (by positivity) (by rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_left hp1p2n1_gt.le hb_pos.le)
      _ = 2 * ((|ϑ| : ℤ) : ℝ) * A / ((b : ℝ) * N) := by ring
  have hC3_bound : |C3| * (4 / (M * (lo : ℝ))) ≤ 8 * ((|ϑ| : ℤ) : ℝ) * A / ((b : ℝ) * M * N) := by
    dsimp [C3]; rw [abs_div, abs_mul, abs_mul, hϑ_abs,
      abs_of_nonneg (show (0 : ℝ) ≤ (a₂ : ℝ) from Nat.cast_nonneg _),
      abs_of_nonneg (show (0 : ℝ) ≤ ((b * (q₁ * q₂) : ℕ) : ℝ) from Nat.cast_nonneg _)]
    have hnum : |lam| * (((|ϑ| : ℤ) : ℝ) * (a₂ : ℝ)) ≤ ((|ϑ| : ℤ) : ℝ) * A := by
      calc _ ≤ 1 * (((|ϑ| : ℤ) : ℝ) * A) := mul_le_mul hlam
            (mul_le_mul_of_nonneg_left (dyadic_le hA_pos.le ha₂) (by exact_mod_cast abs_nonneg ϑ)) (by positivity) (by norm_num)
        _ = _ := one_mul _
    have hden : (b : ℝ) * M * (N / 2) ≤ ((b * (q₁ * q₂) : ℕ) : ℝ) * (M * (lo : ℝ)) := by
      rw [show ((b * (q₁ * q₂) : ℕ) : ℝ) * (M * (lo : ℝ)) = (b : ℝ) * M * ((q₁ * q₂ * lo : ℕ) : ℝ) by push_cast; ring]
      exact mul_le_mul_of_nonneg_left hq1q2lo_gt.le (by positivity)
    calc _ = (4 * (|lam| * (((|ϑ| : ℤ) : ℝ) * (a₂ : ℝ)))) / (((b * (q₁ * q₂) : ℕ) : ℝ) * (M * (lo : ℝ))) := by ring
      _ ≤ (4 * (((|ϑ| : ℤ) : ℝ) * A)) / ((b : ℝ) * M * (N / 2)) := div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnum (by norm_num)) (by positivity) hden
      _ = 8 * ((|ϑ| : ℤ) : ℝ) * A / ((b : ℝ) * M * N) := by ring
  calc _ ≤ _ := Finset.sum_le_sum hsplit_diff
    _ = |C1| * (∑ x ∈ Finset.Ico lo hi, |(1 : ℝ) / (x : ℝ) - 1 / ((x + 1 : ℕ) : ℝ)|) +
        |C2| * (∑ x ∈ Finset.Ico lo hi, |1 / f1 x - 1 / f1 (x + 1)|) +
        |C3| * (∑ x ∈ Finset.Ico lo hi, |1 / (f1 x * (x : ℝ)) - 1 / (f1 (x + 1) * ((x + 1 : ℕ) : ℝ))|) +
        |C4| * (∑ x ∈ Finset.Ico lo hi, |1 / f2 x - 1 / f2 (x + 1)|) +
        |C3| * (∑ x ∈ Finset.Ico lo hi, |1 / (f2 x * (x : ℝ)) - 1 / (f2 (x + 1) * ((x + 1 : ℕ) : ℝ))|) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ |C1| * (1 / (lo : ℝ)) + |C2| * (2 / M) + |C3| * (4 / (M * (lo : ℝ))) + |C4| * (2 / M) + |C3| * (4 / (M * (lo : ℝ))) := by
          gcongr
          · exact tv_inv_nat_le hlo_pos hle
          · exact tv_inv_mReal_le hM_pos (Finset.mem_filter.mp hd).2 hle hm1
          · exact tv_inv_mReal_mul_x_le hM_pos (Finset.mem_filter.mp hd).2 hlo_pos hle hm1
          · exact tv_inv_mReal_le hM_pos (Finset.mem_filter.mp hd').2 hle hm2
          · exact tv_inv_mReal_mul_x_le hM_pos (Finset.mem_filter.mp hd').2 hlo_pos hle hm2
    _ ≤ 24 * ((|ϑ| : ℤ) : ℝ) * A / ((b : ℝ) * M * N) + (2 * ((|ϑ| : ℤ) : ℝ) * A / ((b : ℝ) * N)) * (2 / M) +
        8 * ((|ϑ| : ℤ) : ℝ) * A / ((b : ℝ) * M * N) + (2 * ((|ϑ| : ℤ) : ℝ) * A / ((b : ℝ) * N)) * (2 / M) +
        8 * ((|ϑ| : ℤ) : ℝ) * A / ((b : ℝ) * M * N) := by
          have h2M : (0 : ℝ) ≤ 2 / M := by positivity
          have hC2 := hC_p1n1 a₁ ha₁; have hC4 := hC_p1n1 a₁' ha₁'; gcongr
    _ = 48 * ((|ϑ| : ℤ) : ℝ) * A / ((b : ℝ) * M * N) := by ring


end OffDiagVNonzero

end BettinChandee
