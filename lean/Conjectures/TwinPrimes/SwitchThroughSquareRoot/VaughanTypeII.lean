import Mathlib
import Conjectures.TwinPrimes.SwitchThroughSquareRoot.Common
import Conjectures.TwinPrimes.SwitchThroughSquareRoot.IncompleteKloosterman
import Conjectures.TwinPrimes.SwitchThroughSquareRoot.Range1
import Conjectures.TwinPrimes.SwitchThroughSquareRoot.VaughanTypeI
import Conjectures.TwinPrimes.SwitchThroughSquareRoot.VaughanTypeIIAux

open Finset BigOperators
open scoped ComplexConjugate

namespace SwitchSqrt

/-- Innermost m1 AP sqrt-gcd sum for fixed m2 = g * u in (M2, 2*M2]. -/
private lemma typeII_m1_sqrt_gcd_sum_le
    {kabs b₀ A₁ B₁ D M₁ M₂ m₂ N : ℕ} {T : ℝ}
    (hk : 1 ≤ kabs) (hb₀ : b₀ < kabs) (hcop_b₀ : Nat.Coprime b₀ kabs)
    (hAB₁ : A₁ < B₁) (hlen₁ : B₁ - A₁ ≤ kabs * D)
    (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂) (hm2_gt : M₂ < m₂)
    (hN_pos : 1 ≤ N) (hN_le : N ≤ 4 * B₁ ^ 2)
    (hT_nn : 0 ≤ T)
    (hT : ∀ n : ℕ, 1 ≤ n → n ≤ 4 * B₁ ^ 2 → ((Nat.divisors n).card : ℝ) ≤ T) :
    ∑ m₁ ∈ ((Finset.Ioc M₁ (2 * M₁)).filter (fun m₁ => Nat.Coprime m₁ kabs)).filter
        (fun m₁ => m₁ * m₂ ∈ Finset.Ioc A₁ B₁ ∧ (m₁ * m₂) % kabs = b₀),
      Real.sqrt (Nat.gcd N m₁ : ℝ) ≤
      T * ((D : ℝ) / (M₂ : ℝ) + 4 * Real.sqrt (M₁ : ℝ)) := by
  have hm2_pos : 1 ≤ m₂ := by omega
  by_cases hcop_m2 : Nat.Coprime m₂ kabs
  swap
  · have hempty : ((Finset.Ioc M₁ (2 * M₁)).filter (fun m₁ => Nat.Coprime m₁ kabs)).filter
        (fun m₁ => m₁ * m₂ ∈ Finset.Ioc A₁ B₁ ∧ (m₁ * m₂) % kabs = b₀) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro m₁ _ ⟨_, hmod⟩
      apply hcop_m2
      have hcop_prod : Nat.Coprime (m₁ * m₂) kabs := coprime_of_mod_eq hmod hcop_b₀
      exact (Nat.coprime_mul_iff_left.mp hcop_prod).2
    rw [hempty, Finset.sum_empty]
    positivity
  let : NeZero kabs := ⟨by omega⟩
  let b_m1 : ℕ := ((b₀ : ZMod kabs) * (m₂ : ZMod kabs)⁻¹).val
  have hbm1_lt : b_m1 < kabs := ZMod.val_lt _
  have hu_m2 : IsUnit (m₂ : ZMod kabs) := (ZMod.isUnit_iff_coprime m₂ kabs).mpr hcop_m2
  have hu_b0 : IsUnit (b₀ : ZMod kabs) := (ZMod.isUnit_iff_coprime b₀ kabs).mpr hcop_b₀
  have hcop_bm1 : Nat.Coprime b_m1 kabs := by
    rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
    have hu_inv : IsUnit ((m₂ : ZMod kabs)⁻¹) := by
      have h1 : (m₂ : ZMod kabs)⁻¹ * (m₂ : ZMod kabs) = 1 := by
        rw [mul_comm]; exact ZMod.mul_inv_of_unit _ hu_m2
      exact isUnit_iff_exists_inv.mpr ⟨(m₂ : ZMod kabs), h1⟩
    exact hu_b0.mul hu_inv
  let A_m1 : ℕ := max M₁ (A₁ / m₂)
  let B_m1 : ℕ := min (2 * M₁) (B₁ / m₂)
  have hsub : ((Finset.Ioc M₁ (2 * M₁)).filter (fun m₁ => Nat.Coprime m₁ kabs)).filter
        (fun m₁ => m₁ * m₂ ∈ Finset.Ioc A₁ B₁ ∧ (m₁ * m₂) % kabs = b₀) ⊆
      (Finset.Ioc A_m1 B_m1).filter (fun m₁ => m₁ % kabs = b_m1) := by
    intro m₁ hm₁
    obtain ⟨hm1_s1, hprod, hmod⟩ := Finset.mem_filter.mp hm₁
    have hm1_Ioc := Finset.mem_Ioc.mp (Finset.mem_filter.mp hm1_s1).1
    have hprod_Ioc := Finset.mem_Ioc.mp hprod
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨max_lt hm1_Ioc.1 ?_, le_min hm1_Ioc.2 ?_⟩, ?_⟩
    · exact (Nat.div_lt_iff_lt_mul (by omega)).mpr hprod_Ioc.1
    · exact (Nat.le_div_iff_mul_le (by omega)).mpr hprod_Ioc.2
    · have h1 : ((m₁ * m₂ : ℕ) : ZMod kabs) = (b₀ : ZMod kabs) := by
        rw [ZMod.natCast_eq_natCast_iff', hmod, Nat.mod_eq_of_lt hb₀]
      rw [Nat.cast_mul] at h1
      have h2 := congrArg (· * (m₂ : ZMod kabs)⁻¹) h1
      rw [mul_assoc, ZMod.mul_inv_of_unit _ hu_m2, mul_one] at h2
      have h3 : (m₁ : ZMod kabs) = (b_m1 : ZMod kabs) := by rw [h2, ZMod.natCast_zmod_val]
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hbm1_lt] at h3
      exact h3
  set b₁ : ℕ := apStart A_m1 kabs b_m1
  set L₁ : ℕ := apLen A_m1 B_m1 kabs b_m1
  have hb1_gt : A_m1 < b₁ := apStart_gt A_m1 kabs b_m1
  have hb1_pos : 1 ≤ b₁ := by omega
  have hb1_mod : b₁ % kabs = b_m1 := apStart_mod hk hbm1_lt
  have hcop_b1 : Nat.Coprime b₁ kabs := coprime_of_mod_eq hb1_mod hcop_bm1
  have hle_2M1 : ∀ s ∈ Finset.range L₁, kabs * s + b₁ ≤ 2 * M₁ := by
    intro s hs
    have hmem : kabs * s + b₁ ∈ (Finset.Ioc A_m1 B_m1).filter (fun m₁ => m₁ % kabs = b_m1) := by
      rw [filter_Ioc_mod_eq_image_range A_m1 B_m1 kabs b_m1 hk hbm1_lt]
      exact Finset.mem_image.mpr ⟨s, hs, rfl⟩
    exact (Finset.mem_Ioc.mp (Finset.mem_filter.mp hmem).1).2.trans (min_le_left _ _)
  have hL1_le : L₁ ≤ D / M₂ + 2 := by
    have h1 := apLen_le A_m1 B_m1 kabs b_m1 hk
    have hBA_le : B_m1 - A_m1 ≤ B₁ / m₂ - A₁ / m₂ := by
      have hB : B_m1 ≤ B₁ / m₂ := min_le_right _ _
      have hA : A₁ / m₂ ≤ A_m1 := le_max_right _ _
      omega
    have hsub_div : B₁ / m₂ - A₁ / m₂ ≤ (B₁ - A₁) / m₂ + 1 := by
      have hAB_div : A₁ / m₂ ≤ B₁ / m₂ := Nat.div_le_div_right hAB₁.le
      have ha1 := Nat.div_add_mod A₁ m₂
      have hb1' := Nat.div_add_mod B₁ m₂
      have ha_mod : A₁ % m₂ < m₂ := Nat.mod_lt A₁ (by omega)
      have hdm := Nat.div_add_mod (B₁ - A₁) m₂
      have hd_mod : (B₁ - A₁) % m₂ < m₂ := Nat.mod_lt (B₁ - A₁) (by omega)
      have hmul_lt : m₂ * (B₁ / m₂ - A₁ / m₂) < m₂ * ((B₁ - A₁) / m₂ + 2) := by
        rw [Nat.mul_sub_left_distrib, mul_add]
        have hle_m : m₂ * (A₁ / m₂) ≤ m₂ * (B₁ / m₂) := Nat.mul_le_mul_left m₂ hAB_div
        omega
      have hlt := Nat.lt_of_mul_lt_mul_left hmul_lt
      omega
    have h2 : (B₁ - A₁) / m₂ ≤ (kabs * D) / m₂ := Nat.div_le_div_right hlen₁
    have h3 : B_m1 - A_m1 ≤ (kabs * D) / m₂ + 1 := by omega
    have h4 : ((kabs * D) / m₂ + 1) / kabs ≤ D / m₂ + 1 := by
      have hadd : ((kabs * D) / m₂ + 1) / kabs ≤ ((kabs * D) / m₂) / kabs + 1 := by
        have hdm := Nat.div_add_mod ((kabs * D) / m₂) kabs
        have hlt := Nat.mod_lt ((kabs * D) / m₂) (by omega : 0 < kabs)
        have hmul_lt : ((kabs * D) / m₂ + 1) < kabs * (((kabs * D) / m₂) / kabs + 2) := by
          rw [mul_add]; omega
        have hlt2 := (Nat.div_lt_iff_lt_mul (by omega : 0 < kabs)).mpr (by rw [mul_comm]; exact hmul_lt)
        omega
      have hdiv_eq : ((kabs * D) / m₂) / kabs = D / m₂ := by
        rw [Nat.div_div_eq_div_mul, mul_comm m₂ kabs, Nat.mul_div_mul_left D m₂ (by omega)]
      omega
    have h5 : D / m₂ ≤ D / M₂ := Nat.div_le_div_left hm2_gt.le (by omega)
    have h6 := (Nat.div_le_div_right h3).trans h4
    omega
  have hsum_ap := sum_sqrt_gcd_ap_bounded_le L₁ kabs b₁ N (2 * M₁) hN_pos (by omega) hcop_b1 hb1_pos hle_2M1
  have htau : ((Nat.divisors N).card : ℝ) ≤ T := hT N hN_pos hN_le
  have hL1_R : (L₁ : ℝ) + Real.sqrt ((2 * M₁ : ℕ) : ℝ) ≤ (D : ℝ) / (M₂ : ℝ) + 4 * Real.sqrt (M₁ : ℝ) := by
    have hL1_cast : (L₁ : ℝ) ≤ ((D / M₂ : ℕ) : ℝ) + 2 := by exact_mod_cast hL1_le
    have hdiv : ((D / M₂ : ℕ) : ℝ) ≤ (D : ℝ) / (M₂ : ℝ) := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self D M₂
    have hsq1 : (1 : ℝ) ≤ Real.sqrt (M₁ : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hM₁)
    have hsq2 : Real.sqrt ((2 * M₁ : ℕ) : ℝ) ≤ 2 * Real.sqrt (M₁ : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by norm_num)]
      have h2le : Real.sqrt 2 ≤ 2 := by
        rw [Real.sqrt_le_iff]; norm_num
      exact mul_le_mul_of_nonneg_right h2le (Real.sqrt_nonneg _)
    linarith
  calc ∑ m₁ ∈ ((Finset.Ioc M₁ (2 * M₁)).filter (fun m₁ => Nat.Coprime m₁ kabs)).filter
          (fun m₁ => m₁ * m₂ ∈ Finset.Ioc A₁ B₁ ∧ (m₁ * m₂) % kabs = b₀),
          Real.sqrt (Nat.gcd N m₁ : ℝ)
      ≤ ∑ m₁ ∈ (Finset.Ioc A_m1 B_m1).filter (fun m₁ => m₁ % kabs = b_m1),
          Real.sqrt (Nat.gcd N m₁ : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Real.sqrt_nonneg _)
    _ = ∑ s ∈ Finset.range L₁, Real.sqrt (Nat.gcd N (kabs * s + b₁) : ℝ) := by
        rw [filter_Ioc_mod_eq_image_range A_m1 B_m1 kabs b_m1 hk hbm1_lt,
          Finset.sum_image (fun s₁ _ s₂ _ heq => ap_map_inj hk heq)]
    _ ≤ ((Nat.divisors N).card : ℝ) * ((L₁ : ℝ) + Real.sqrt ((2 * M₁ : ℕ) : ℝ)) := hsum_ap
    _ ≤ T * ((D : ℝ) / (M₂ : ℝ) + 4 * Real.sqrt (M₁ : ℝ)) :=
        mul_le_mul htau hL1_R (by positivity) hT_nn

/-- Case 2b Term B (Weil part) bound for m2 != m2' and A != 0. -/
private lemma typeII_case2b_termB_bound
    {k : ℤ} {b₀ A₁ B₁ D H M₁ M₂ : ℕ} {T : ℝ}
    (hk : 1 ≤ k.natAbs) (hb₀ : b₀ < k.natAbs) (hcop_b₀ : Nat.Coprime b₀ k.natAbs)
    (hAB₁ : A₁ < B₁) (hlen₁ : B₁ - A₁ ≤ k.natAbs * D)
    (hD : 1 ≤ D) (hH : 1 ≤ H) (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂)
    (hH_le_B1 : H ≤ B₁) (hM2_le_B1 : M₂ ≤ B₁) (hB1_ge : 2 ≤ B₁)
    (hT_nn : 0 ≤ T)
    (hT : ∀ n : ℕ, 1 ≤ n → n ≤ 4 * B₁ ^ 2 → ((Nat.divisors n).card : ℝ) ≤ T) :
    let kabs := k.natAbs
    let Hset := (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0)
    let S₁ := (Finset.Ioc M₁ (2 * M₁)).filter (fun m₁ => Nat.Coprime m₁ kabs)
    let M2set (m₁ : ℕ) := (Finset.Ioc M₂ (2 * M₂)).filter (fun m₂ => m₁ * m₂ ∈ Finset.Ioc A₁ B₁ ∧ (m₁ * m₂) % kabs = b₀)
    (∑ m₁ ∈ S₁, ∑ h₁ ∈ Hset, ∑ h₂ ∈ Hset, ∑ m₂ ∈ M2set m₁, ∑ m₂' ∈ M2set m₁,
      if h₁ * (m₂' : ℤ) ≠ h₂ * (m₂ : ℤ) ∧ m₂ ≠ m₂' then
        let g := Nat.gcd m₂ m₂'
        let u := m₂ / g
        let u' := m₂' / g
        let q₀ := m₁ * g * u * u'
        let A := 2 * k * (h₁ * (u' : ℤ) - h₂ * (u : ℤ))
        T * Real.sqrt ((Nat.gcd A.natAbs q₀ : ℝ) * (q₀ : ℝ)) * (4 * Real.log (B₁ : ℝ) + 10)
      else 0) ≤
      128 * T ^ 4 * (4 * Real.log (B₁ : ℝ) + 10) * ((D : ℝ) / (M₁ : ℝ)) * (H : ℝ) ^ 2 * (M₂ : ℝ) *
        Real.sqrt ((B₁ : ℝ) * (M₂ : ℝ)) * ((D : ℝ) / (M₂ : ℝ) + 4 * Real.sqrt (M₁ : ℝ)) := by
  intro kabs Hset S₁ M2set
  have hlogB1_nn : 0 ≤ Real.log (B₁ : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ B₁ by omega))
  have hH_card : (Hset.card : ℝ) ≤ 2 * (H : ℝ) := by
    have hsub : Hset ⊆ (Finset.Icc (-(H : ℤ)) (H : ℤ)).erase 0 := by
      intro h hh
      exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hh).2, (Finset.mem_filter.mp hh).1⟩
    have h0 : (0 : ℤ) ∈ Finset.Icc (-(H : ℤ)) (H : ℤ) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hc : Hset.card ≤ 2 * H := by
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem h0, Int.card_Icc] at h1; omega
    exact_mod_cast hc
  -- For fixed (h1, h2), bound the sum over (m1, m2, m2') of sqrt(gcd(|A|, q0) * q0).
  have hinner_h : ∀ h₁ ∈ Hset, ∀ h₂ ∈ Hset,
      (∑ m₁ ∈ S₁, ∑ m₂ ∈ M2set m₁, ∑ m₂' ∈ M2set m₁,
        if h₁ * (m₂' : ℤ) ≠ h₂ * (m₂ : ℤ) ∧ m₂ ≠ m₂' then
          let g := Nat.gcd m₂ m₂'
          let u := m₂ / g
          let u' := m₂' / g
          let q₀ := m₁ * g * u * u'
          let A := 2 * k * (h₁ * (u' : ℤ) - h₂ * (u : ℤ))
          Real.sqrt ((Nat.gcd A.natAbs q₀ : ℝ) * (q₀ : ℝ))
        else 0) ≤
        32 * T ^ 3 * ((D : ℝ) / (M₁ : ℝ)) * (M₂ : ℝ) *
          Real.sqrt ((B₁ : ℝ) * (M₂ : ℝ)) * ((D : ℝ) / (M₂ : ℝ) + 4 * Real.sqrt (M₁ : ℝ)) := by
    intro h₁ hh₁ h₂ hh₂
    have hh1_ne : h₁ ≠ 0 := (Finset.mem_filter.mp hh₁).2
    have hh2_ne : h₂ ≠ 0 := (Finset.mem_filter.mp hh₂).2
    have hh1_pos : 1 ≤ h₁.natAbs := Int.natAbs_pos.mpr hh1_ne
    have hh2_pos : 1 ≤ h₂.natAbs := Int.natAbs_pos.mpr hh2_ne
    have hh1_abs : h₁.natAbs ≤ H := by
      have := Finset.mem_Icc.mp (Finset.mem_filter.mp hh₁).1; omega
    have hh2_abs : h₂.natAbs ≤ H := by
      have := Finset.mem_Icc.mp (Finset.mem_filter.mp hh₂).1; omega
    let P3 : Finset (ℕ × ℕ × ℕ) :=
      (S₁ ×ˢ ((Finset.Ioc M₂ (2 * M₂)) ×ˢ (Finset.Ioc M₂ (2 * M₂)))).filter (fun x =>
        x.2.1 ∈ M2set x.1 ∧ x.2.2 ∈ M2set x.1 ∧ h₁ * (x.2.2 : ℤ) ≠ h₂ * (x.2.1 : ℤ) ∧ x.2.1 ≠ x.2.2)
    let term (x : ℕ × ℕ × ℕ) : ℝ :=
      let m₁ := x.1
      let m₂ := x.2.1
      let m₂' := x.2.2
      let g := Nat.gcd m₂ m₂'
      let u := m₂ / g
      let u' := m₂' / g
      let q₀ := m₁ * g * u * u'
      let A := 2 * k * (h₁ * (u' : ℤ) - h₂ * (u : ℤ))
      Real.sqrt ((Nat.gcd A.natAbs q₀ : ℝ) * (q₀ : ℝ))
    have hrew : (∑ m₁ ∈ S₁, ∑ m₂ ∈ M2set m₁, ∑ m₂' ∈ M2set m₁,
          if h₁ * (m₂' : ℤ) ≠ h₂ * (m₂ : ℤ) ∧ m₂ ≠ m₂' then
            let g := Nat.gcd m₂ m₂'
            let u := m₂ / g
            let u' := m₂' / g
            let q₀ := m₁ * g * u * u'
            let A := 2 * k * (h₁ * (u' : ℤ) - h₂ * (u : ℤ))
            Real.sqrt ((Nat.gcd A.natAbs q₀ : ℝ) * (q₀ : ℝ))
          else 0) = ∑ x ∈ P3, term x := by
      symm
      dsimp only [P3]
      rw [Finset.sum_filter]
      simp_rw [Finset.sum_product]
      apply Finset.sum_congr rfl; intro m₁ _
      have hsub_m2 : M2set m₁ ⊆ Finset.Ioc M₂ (2 * M₂) := Finset.filter_subset _ _
      rw [← Finset.sum_subset hsub_m2 (by
        intro m₂ _ hm2_not; apply Finset.sum_eq_zero; intro m₂' _; simp [hm2_not])]
      apply Finset.sum_congr rfl; intro m₂ hm₂
      rw [← Finset.sum_subset hsub_m2 (by
        intro m₂' _ hm2'_not; simp [hm2'_not])]
      apply Finset.sum_congr rfl; intro m₂' hm₂'
      simp [hm₂, hm₂', term]
    rw [hrew]
    -- Factorized pointwise bound fB(x) on P3.
    let fB (x : ℕ × ℕ × ℕ) : ℝ :=
      let m₁ := x.1
      let g := Nat.gcd x.2.1 x.2.2
      let u := x.2.1 / g
      let u' := x.2.2 / g
      let N := (h₁ * (u' : ℤ) - h₂ * (u : ℤ)).natAbs
      2 * Real.sqrt ((B₁ : ℝ) * (M₂ : ℝ)) *
        Real.sqrt (Nat.gcd h₁.natAbs u : ℝ) * Real.sqrt (Nat.gcd h₂.natAbs u' : ℝ) *
        (Real.sqrt (Nat.gcd N g : ℝ) / Real.sqrt (g : ℝ)) *
        Real.sqrt (Nat.gcd N m₁ : ℝ)
    have hpt_bd : ∀ x ∈ P3, term x ≤ fB x := by
      intro x hx
      obtain ⟨hx_mem, hm2_in, hm2'_in, _, hne_m⟩ := Finset.mem_filter.mp hx
      have hm1_in : x.1 ∈ S₁ := (Finset.mem_product.mp hx_mem).1
      have hm1_gt : M₁ < x.1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm1_in).1).1
      have hcop_m1 : Nat.Coprime x.1 kabs := (Finset.mem_filter.mp hm1_in).2
      have hm2_lo := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm2_in).1).1
      have hm2_hi := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm2_in).1).2
      have hm2'_lo := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm2'_in).1).1
      have hm2'_hi := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm2'_in).1).2
      have hm1m2_hi : x.1 * x.2.1 ≤ B₁ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm2_in).2.1).2
      have hdec := case2b_decomp hk hb₀ hcop_b₀ hlen₁ hM₁ hm1_gt hcop_m1 hm2_lo hm2_hi hm2'_lo hm2'_hi
        (Finset.mem_filter.mp hm2_in).2.1 (Finset.mem_filter.mp hm2_in).2.2
        (Finset.mem_filter.mp hm2'_in).2.1 (Finset.mem_filter.mp hm2'_in).2.2 hne_m
      obtain ⟨_, _, _, _, hg1, _, _, hu1, _, hu'1, hu'le, hcop_uu', _, _, hm2_eq, hm2'_eq, hcop_q0⟩ := hdec
      set g := Nat.gcd x.2.1 x.2.2
      set u := x.2.1 / g
      set u' := x.2.2 / g
      set q₀ := x.1 * g * u * u'
      set N := (h₁ * (u' : ℤ) - h₂ * (u : ℤ)).natAbs
      have hgcd_A : Nat.gcd (2 * k * (h₁ * (u' : ℤ) - h₂ * (u : ℤ))).natAbs q₀ ≤
          2 * Nat.gcd N x.1 * Nat.gcd N g * Nat.gcd h₁.natAbs u * Nat.gcd h₂.natAbs u' := by
        have habs : (2 * k * (h₁ * (u' : ℤ) - h₂ * (u : ℤ))).natAbs = kabs * (2 * N) := by
          rw [Int.natAbs_mul, Int.natAbs_mul]; norm_num [kabs, N]; ring
        rw [habs, hcop_q0.gcd_mul_left_cancel (2 * N)]
        have h1 : Nat.gcd (2 * N) q₀ ≤ 2 * Nat.gcd N q₀ := by
          rw [Nat.gcd_comm]
          calc Nat.gcd q₀ (2 * N) ≤ Nat.gcd q₀ 2 * Nat.gcd q₀ N := gcd_mul_right_le_mul q₀ 2 N
            _ ≤ 2 * Nat.gcd N q₀ := by
                rw [Nat.gcd_comm q₀ N]
                exact Nat.mul_le_mul_right _ (Nat.gcd_le_right q₀ (by norm_num))
        have h2 : Nat.gcd N q₀ ≤ Nat.gcd N x.1 * Nat.gcd N g * Nat.gcd N u * Nat.gcd N u' :=
          gcd_mul_four_le N x.1 g u u'
        have h3 : Nat.gcd N u ≤ Nat.gcd h₁.natAbs u := gcd_linear_comb_left_le hu1 hcop_uu'
        have h4 : Nat.gcd N u' ≤ Nat.gcd h₂.natAbs u' := gcd_linear_comb_right_le hu'1 hcop_uu'
        have h5 : Nat.gcd N q₀ ≤ Nat.gcd N x.1 * Nat.gcd N g * Nat.gcd h₁.natAbs u * Nat.gcd h₂.natAbs u' := by
          calc Nat.gcd N q₀ ≤ Nat.gcd N x.1 * Nat.gcd N g * Nat.gcd N u * Nat.gcd N u' := h2
            _ ≤ Nat.gcd N x.1 * Nat.gcd N g * Nat.gcd h₁.natAbs u * Nat.gcd h₂.natAbs u' :=
                Nat.mul_le_mul (Nat.mul_le_mul_left _ h3) h4
        calc Nat.gcd (2 * N) q₀ ≤ 2 * Nat.gcd N q₀ := h1
          _ ≤ 2 * (Nat.gcd N x.1 * Nat.gcd N g * Nat.gcd h₁.natAbs u * Nat.gcd h₂.natAbs u') :=
              Nat.mul_le_mul_left 2 h5
          _ = 2 * Nat.gcd N x.1 * Nat.gcd N g * Nat.gcd h₁.natAbs u * Nat.gcd h₂.natAbs u' := by ring
      have hq0_le : (q₀ : ℝ) ≤ (B₁ : ℝ) * (2 * (M₂ : ℝ) / (g : ℝ)) := by
        have hg_posR : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg1
        have h1 : q₀ = (x.1 * x.2.1) * u' := by
          dsimp only [q₀]; rw [hm2_eq]; ring
        have h2 : (u' : ℝ) ≤ 2 * (M₂ : ℝ) / (g : ℝ) := by
          rw [le_div_iff₀ hg_posR]
          have : u' * g ≤ 2 * M₂ := by rw [mul_comm, ← hm2'_eq]; exact hm2'_hi
          exact_mod_cast this
        rw [h1, Nat.cast_mul]
        exact mul_le_mul (by exact_mod_cast hm1m2_hi) h2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hrad_le : (Nat.gcd (2 * k * (h₁ * (u' : ℤ) - h₂ * (u : ℤ))).natAbs q₀ : ℝ) * (q₀ : ℝ) ≤
          (fB x) ^ 2 := by
        have hsq_fB : (fB x) ^ 2 =
            (4 * ((B₁ : ℝ) * (M₂ : ℝ))) *
              ((Nat.gcd h₁.natAbs u : ℝ) * (Nat.gcd h₂.natAbs u' : ℝ) *
                ((Nat.gcd N g : ℝ) / (g : ℝ)) * (Nat.gcd N x.1 : ℝ)) := by
          dsimp only [fB]
          rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, div_pow,
            Real.sq_sqrt (by positivity), Real.sq_sqrt (Nat.cast_nonneg _),
            Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _),
            Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
          ring
        rw [hsq_fB]
        calc (Nat.gcd (2 * k * (h₁ * (u' : ℤ) - h₂ * (u : ℤ))).natAbs q₀ : ℝ) * (q₀ : ℝ)
            ≤ ((2 * Nat.gcd N x.1 * Nat.gcd N g * Nat.gcd h₁.natAbs u * Nat.gcd h₂.natAbs u' : ℕ) : ℝ) *
                ((B₁ : ℝ) * (2 * (M₂ : ℝ) / (g : ℝ))) :=
              mul_le_mul (by exact_mod_cast hgcd_A) hq0_le (Nat.cast_nonneg _) (by positivity)
          _ = (4 * ((B₁ : ℝ) * (M₂ : ℝ))) *
                ((Nat.gcd h₁.natAbs u : ℝ) * (Nat.gcd h₂.natAbs u' : ℝ) *
                  ((Nat.gcd N g : ℝ) / (g : ℝ)) * (Nat.gcd N x.1 : ℝ)) := by
              push_cast; ring
      dsimp only [term]
      rw [Real.sqrt_le_iff]
      exact ⟨by dsimp only [fB]; positivity, hrad_le⟩
    -- Surjection from DomB (dir, t, u, g, m1) to P3.
    let DomB : Finset (Bool × ℕ × ℕ × ℕ × ℕ) :=
      ((Finset.univ : Finset Bool) ×ˢ
        ((Finset.Icc 1 (D / M₁)) ×ˢ
          ((Finset.Icc 1 (2 * M₂)) ×ˢ
            ((Finset.Icc 1 (2 * M₂)) ×ˢ S₁)))).filter (fun z =>
        let dir := z.1
        let t := z.2.1
        let u := z.2.2.1
        let g := z.2.2.2.1
        let m₁ := z.2.2.2.2
        let u' := uPrime dir kabs t u
        1 ≤ u' ∧ u' ≤ 2 * M₂ ∧ (dir = false → kabs * t < u) ∧
          Nat.Coprime u u' ∧ (h₁ * (u' : ℤ) - h₂ * (u : ℤ)) ≠ 0 ∧
          g ≤ D / (M₁ * t) ∧ M₂ < g * u ∧ g * u ≤ 2 * M₂ ∧
          m₁ * (g * u) ∈ Finset.Ioc A₁ B₁ ∧ (m₁ * (g * u)) % kabs = b₀)
    let ΦB (z : Bool × ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
      (z.2.2.2.2, z.2.2.2.1 * z.2.2.1, z.2.2.2.1 * uPrime z.1 kabs z.2.1 z.2.2.1)
    have hP3_sub : P3 ⊆ DomB.image ΦB := by
      intro x hx
      obtain ⟨hx_mem, hm2_in, hm2'_in, hne_lin, hne_m⟩ := Finset.mem_filter.mp hx
      have hm1_in : x.1 ∈ S₁ := (Finset.mem_product.mp hx_mem).1
      have hm1_gt : M₁ < x.1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm1_in).1).1
      have hcop_m1 : Nat.Coprime x.1 kabs := (Finset.mem_filter.mp hm1_in).2
      have hm2_lo := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm2_in).1).1
      have hm2_hi := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm2_in).1).2
      have hm2'_lo := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm2'_in).1).1
      have hm2'_hi := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm2'_in).1).2
      have hdec := case2b_decomp hk hb₀ hcop_b₀ hlen₁ hM₁ hm1_gt hcop_m1 hm2_lo hm2_hi hm2'_lo hm2'_hi
        (Finset.mem_filter.mp hm2_in).2.1 (Finset.mem_filter.mp hm2_in).2.2
        (Finset.mem_filter.mp hm2'_in).2.1 (Finset.mem_filter.mp hm2'_in).2.2 hne_m
      obtain ⟨dir, t, ht1, htle, hg1, hgleD, hgle2M2, hu1, hule, hu'1, hu'le, hcop_uu', hdir_f,
        hu'_eq, hm2_eq, hm2'_eq, _⟩ := hdec
      set g := Nat.gcd x.2.1 x.2.2
      set u := x.2.1 / g
      set u' := x.2.2 / g
      have hN_ne : h₁ * (u' : ℤ) - h₂ * (u : ℤ) ≠ 0 := by
        intro hz; apply hne_lin
        have h1 : h₁ * (u' : ℤ) = h₂ * (u : ℤ) := sub_eq_zero.mp hz
        have h2 : h₁ * ((g * u' : ℕ) : ℤ) = h₂ * ((g * u : ℕ) : ℤ) := by
          push_cast; linear_combination (g : ℤ) * h1
        rw [← hm2_eq, ← hm2'_eq] at h2; exact h2
      refine Finset.mem_image.mpr ⟨(dir, t, u, g, x.1), ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨?_, by rw [← hu'_eq]; exact hu'1,
            by rw [← hu'_eq]; exact hu'le.trans (Nat.div_le_self _ _), hdir_f,
            by rw [← hu'_eq]; exact hcop_uu', by rw [← hu'_eq]; exact hN_ne,
            hgleD, by rw [← hm2_eq]; exact hm2_lo, by rw [← hm2_eq]; exact hm2_hi,
            by rw [← hm2_eq]; exact (Finset.mem_filter.mp hm2_in).2.1,
            by rw [← hm2_eq]; exact (Finset.mem_filter.mp hm2_in).2.2⟩
        exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ht1, htle⟩,
          Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hu1, hule.trans (Nat.div_le_self _ _)⟩,
            Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hg1, hgle2M2⟩, hm1_in⟩⟩⟩⟩
      · dsimp only [ΦB]
        rw [← hu'_eq, ← hm2_eq, ← hm2'_eq]
    have hfB_phi : ∀ z ∈ DomB, fB (ΦB z) =
        let u := z.2.2.1
        let g := z.2.2.2.1
        let m₁ := z.2.2.2.2
        let u' := uPrime z.1 kabs z.2.1 u
        let N := (h₁ * (u' : ℤ) - h₂ * (u : ℤ)).natAbs
        2 * Real.sqrt ((B₁ : ℝ) * (M₂ : ℝ)) *
          Real.sqrt (Nat.gcd h₁.natAbs u : ℝ) * Real.sqrt (Nat.gcd h₂.natAbs u' : ℝ) *
          (Real.sqrt (Nat.gcd N g : ℝ) / Real.sqrt (g : ℝ)) *
          Real.sqrt (Nat.gcd N m₁ : ℝ) := by
      intro z hz
      have hcop := (Finset.mem_filter.mp hz).2.2.2.2.1
      have hg_pos : 0 < z.2.2.2.1 := by
        have h1 := (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).2
        have h2 := (Finset.mem_product.mp h1).2
        have h3 := (Finset.mem_product.mp h2).2
        exact (Finset.mem_Icc.mp (Finset.mem_product.mp h3).1).1
      have hgcd_eq : Nat.gcd (z.2.2.2.1 * z.2.2.1) (z.2.2.2.1 * uPrime z.1 kabs z.2.1 z.2.2.1) = z.2.2.2.1 := by
        rw [Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]
      dsimp only [fB, ΦB]
      rw [hgcd_eq, Nat.mul_div_cancel_left _ hg_pos, Nat.mul_div_cancel_left _ hg_pos]
    let M1factor : ℝ := T * ((D : ℝ) / (M₂ : ℝ) + 4 * Real.sqrt (M₁ : ℝ))
    have hM1fac_nn : 0 ≤ M1factor := by positivity
    -- Bound the sum over DomB layer by layer: m1 -> g -> u -> t -> dir.
    have hDomB_bd : ∑ z ∈ DomB,
          (2 * Real.sqrt ((B₁ : ℝ) * (M₂ : ℝ)) *
            Real.sqrt (Nat.gcd h₁.natAbs z.2.2.1 : ℝ) *
            Real.sqrt (Nat.gcd h₂.natAbs (uPrime z.1 kabs z.2.1 z.2.2.1) : ℝ) *
            (Real.sqrt (Nat.gcd (h₁ * (uPrime z.1 kabs z.2.1 z.2.2.1 : ℤ) - h₂ * (z.2.2.1 : ℤ)).natAbs z.2.2.2.1 : ℝ) /
              Real.sqrt (z.2.2.2.1 : ℝ)) *
            Real.sqrt (Nat.gcd (h₁ * (uPrime z.1 kabs z.2.1 z.2.2.1 : ℤ) - h₂ * (z.2.2.1 : ℤ)).natAbs z.2.2.2.2 : ℝ)) ≤
        32 * T ^ 3 * ((D : ℝ) / (M₁ : ℝ)) * (M₂ : ℝ) *
          Real.sqrt ((B₁ : ℝ) * (M₂ : ℝ)) * ((D : ℝ) / (M₂ : ℝ) + 4 * Real.sqrt (M₁ : ℝ)) := by
      dsimp only [DomB]
      rw [Finset.sum_filter]
      simp_rw [Finset.sum_product]
      -- Layer 1+2 (m1 then g) for fixed (dir, t, u).
      have hlayer_ug : ∀ (dir : Bool), ∀ t ∈ Finset.Icc 1 (D / M₁), ∀ u ∈ Finset.Icc 1 (2 * M₂),
          (∑ g ∈ Finset.Icc 1 (2 * M₂), ∑ m₁ ∈ S₁,
            if 1 ≤ uPrime dir kabs t u ∧ uPrime dir kabs t u ≤ 2 * M₂ ∧ (dir = false → kabs * t < u) ∧
                Nat.Coprime u (uPrime dir kabs t u) ∧ (h₁ * (uPrime dir kabs t u : ℤ) - h₂ * (u : ℤ)) ≠ 0 ∧
                g ≤ D / (M₁ * t) ∧ M₂ < g * u ∧ g * u ≤ 2 * M₂ ∧
                m₁ * (g * u) ∈ Finset.Ioc A₁ B₁ ∧ (m₁ * (g * u)) % kabs = b₀ then
              2 * Real.sqrt ((B₁ : ℝ) * (M₂ : ℝ)) *
                Real.sqrt (Nat.gcd h₁.natAbs u : ℝ) *
                Real.sqrt (Nat.gcd h₂.natAbs (uPrime dir kabs t u) : ℝ) *
                (Real.sqrt (Nat.gcd (h₁ * (uPrime dir kabs t u : ℤ) - h₂ * (u : ℤ)).natAbs g : ℝ) /
                  Real.sqrt (g : ℝ)) *
                Real.sqrt (Nat.gcd (h₁ * (uPrime dir kabs t u : ℤ) - h₂ * (u : ℤ)).natAbs m₁ : ℝ)
            else 0) ≤
          if 1 ≤ uPrime dir kabs t u ∧ uPrime dir kabs t u ≤ 2 * M₂ ∧ (dir = false → kabs * t < u) then
            4 * Real.sqrt ((B₁ : ℝ) * (M₂ : ℝ)) * T * M1factor *
              Real.sqrt ((D : ℝ) / ((M₁ : ℝ) * (t : ℝ))) *
              (Real.sqrt (Nat.gcd h₁.natAbs u : ℝ) * Real.sqrt (Nat.gcd h₂.natAbs (uPrime dir kabs t u) : ℝ))
          else 0 := by
        intro dir t ht u hu
        by_cases hu_ok : 1 ≤ uPrime dir kabs t u ∧ uPrime dir kabs t u ≤ 2 * M₂ ∧ (dir = false → kabs * t < u)
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hu_ok)]
          by_cases hN_ne : (h₁ * (uPrime dir kabs t u : ℤ) - h₂ * (u : ℤ)) ≠ 0
          swap
          · have hz : ∑ g ∈ Finset.Icc 1 (2 * M₂), ∑ m₁ ∈ S₁,
                (if 1 ≤ uPrime dir kabs t u ∧ uPrime dir kabs t u ≤ 2 * M₂ ∧ (dir = false → kabs * t < u) ∧
                    Nat.Coprime u (uPrime dir kabs t u) ∧ (h₁ * (uPrime dir kabs t u : ℤ) - h₂ * (u : ℤ)) ≠ 0 ∧
                    g ≤ D / (M₁ * t) ∧ M₂ < g * u ∧ g * u ≤ 2 * M₂ ∧
                    m₁ * (g * u) ∈ Finset.Ioc A₁ B₁ ∧ (m₁ * (g * u)) % kabs = b₀ then
                  2 * Real.sqrt ((B₁ : ℝ) * (M₂ : ℝ)) *
                    Real.sqrt (Nat.gcd h₁.natAbs u : ℝ) *
                    Real.sqrt (Nat.gcd h₂.natAbs (uPrime dir kabs t u) : ℝ) *
                    (Real.sqrt (Nat.gcd (h₁ * (uPrime dir kabs t u : ℤ) - h₂ * (u : ℤ)).natAbs g : ℝ) /
                      Real.sqrt (g : ℝ)) *
                    Real.sqrt (Nat.gcd (h₁ * (uPrime dir kabs t u : ℤ) - h₂ * (u : ℤ)).natAbs m₁ : ℝ)
                else 0) = 0 := by
              apply Finset.sum_eq_zero; intro g _; apply Finset.sum_eq_zero; intro m₁ _; simp [hN_ne]
            rw [hz]; positivity
          set u' := uPrime dir kabs t u
          set N := (h₁ * (u' : ℤ) - h₂ * (u : ℤ)).natAbs
          have hN_pos : 1 ≤ N := Int.natAbs_pos.mpr hN_ne
          have hN_le : N ≤ 4 * B₁ ^ 2 := by
            have hu_le2 : u ≤ 2 * M₂ := (Finset.mem_Icc.mp hu).2
            have h1 : N ≤ h₁.natAbs * u' + h₂.natAbs * u := by
              dsimp only [N]
              calc (h₁ * (u' : ℤ) - h₂ * (u : ℤ)).natAbs
                  ≤ (h₁ * (u' : ℤ)).natAbs + (h₂ * (u : ℤ)).natAbs := Int.natAbs_sub_le _ _
                _ = h₁.natAbs * u' + h₂.natAbs * u := by simp [Int.natAbs_mul]
            have h2 : h₁.natAbs * u' ≤ B₁ * (2 * B₁) :=
              Nat.mul_le_mul (hh1_abs.trans hH_le_B1) (by omega)
            have h3 : h₂.natAbs * u ≤ B₁ * (2 * B₁) :=
              Nat.mul_le_mul (hh2_abs.trans hH_le_B1) (by omega)
            calc N ≤ B₁ * (2 * B₁) + B₁ * (2 * B₁) := by omega
              _ = 4 * B₁ ^ 2 := by ring
          let C_u : ℝ := 2 * Real.sqrt ((B₁ : ℝ) * (M₂ : ℝ)) *
            Real.sqrt (Nat.gcd h₁.natAbs u : ℝ) * Real.sqrt (Nat.gcd h₂.natAbs u' : ℝ)
          -- Sum over m1 first for each g, then bound g over Icc 1 (D / (M1 * t)).
          have hg_step : ∀ g ∈ Finset.Icc 1 (2 * M₂),
              (∑ m₁ ∈ S₁,
                if 1 ≤ u' ∧ u' ≤ 2 * M₂ ∧ (dir = false → kabs * t < u) ∧
                    Nat.Coprime u u' ∧ (h₁ * (u' : ℤ) - h₂ * (u : ℤ)) ≠ 0 ∧
                    g ≤ D / (M₁ * t) ∧ M₂ < g * u ∧ g * u ≤ 2 * M₂ ∧
                    m₁ * (g * u) ∈ Finset.Ioc A₁ B₁ ∧ (m₁ * (g * u)) % kabs = b₀ then
                  C_u * (Real.sqrt (Nat.gcd N g : ℝ) / Real.sqrt (g : ℝ)) * Real.sqrt (Nat.gcd N m₁ : ℝ)
                else 0) ≤
              if g ≤ D / (M₁ * t) then
                C_u * M1factor * (Real.sqrt (Nat.gcd N g : ℝ) / Real.sqrt (g : ℝ))
              else 0 := by
            intro g _
            by_cases hgt : g ≤ D / (M₁ * t)
            · rw [ite_eq_left_of_eq_true _ _ (eq_true hgt)]
              by_cases hgu : M₂ < g * u
              · calc ∑ m₁ ∈ S₁,
                      (if 1 ≤ u' ∧ u' ≤ 2 * M₂ ∧ (dir = false → kabs * t < u) ∧
                          Nat.Coprime u u' ∧ (h₁ * (u' : ℤ) - h₂ * (u : ℤ)) ≠ 0 ∧
                          g ≤ D / (M₁ * t) ∧ M₂ < g * u ∧ g * u ≤ 2 * M₂ ∧
                          m₁ * (g * u) ∈ Finset.Ioc A₁ B₁ ∧ (m₁ * (g * u)) % kabs = b₀ then
                        C_u * (Real.sqrt (Nat.gcd N g : ℝ) / Real.sqrt (g : ℝ)) * Real.sqrt (Nat.gcd N m₁ : ℝ)
                      else 0)
                    ≤ ∑ m₁ ∈ S₁,
                        (if m₁ * (g * u) ∈ Finset.Ioc A₁ B₁ ∧ (m₁ * (g * u)) % kabs = b₀ then
                          C_u * (Real.sqrt (Nat.gcd N g : ℝ) / Real.sqrt (g : ℝ)) * Real.sqrt (Nat.gcd N m₁ : ℝ)
                        else 0) := by
                      apply Finset.sum_le_sum; intro m₁ _
                      split_ifs <;> try exact le_rfl
                      · exfalso; tauto
                      · positivity
                  _ = C_u * (Real.sqrt (Nat.gcd N g : ℝ) / Real.sqrt (g : ℝ)) *
                        ∑ m₁ ∈ S₁.filter (fun m₁ => m₁ * (g * u) ∈ Finset.Ioc A₁ B₁ ∧ (m₁ * (g * u)) % kabs = b₀),
                          Real.sqrt (Nat.gcd N m₁ : ℝ) := by
                      rw [← Finset.sum_filter, ← Finset.mul_sum]
                  _ ≤ C_u * (Real.sqrt (Nat.gcd N g : ℝ) / Real.sqrt (g : ℝ)) * M1factor :=
                      mul_le_mul_of_nonneg_left
                        (typeII_m1_sqrt_gcd_sum_le hk hb₀ hcop_b₀ hAB₁ hlen₁ hM₁ hM₂ hgu hN_pos hN_le hT_nn hT)
                        (by positivity)
                  _ = C_u * M1factor * (Real.sqrt (Nat.gcd N g : ℝ) / Real.sqrt (g : ℝ)) := by ring
              · have hz : ∑ m₁ ∈ S₁,
                    (if 1 ≤ u' ∧ u' ≤ 2 * M₂ ∧ (dir = false → kabs * t < u) ∧
                        Nat.Coprime u u' ∧ (h₁ * (u' : ℤ) - h₂ * (u : ℤ)) ≠ 0 ∧
                        g ≤ D / (M₁ * t) ∧ M₂ < g * u ∧ g * u ≤ 2 * M₂ ∧
                        m₁ * (g * u) ∈ Finset.Ioc A₁ B₁ ∧ (m₁ * (g * u)) % kabs = b₀ then
                      C_u * (Real.sqrt (Nat.gcd N g : ℝ) / Real.sqrt (g : ℝ)) * Real.sqrt (Nat.gcd N m₁ : ℝ)
                    else 0) = 0 := by
                  apply Finset.sum_eq_zero; intro m₁ _; simp [hgu]
                rw [hz]; positivity
            · rw [ite_eq_right_of_eq_false _ _ (eq_false hgt)]
              apply le_of_eq; apply Finset.sum_eq_zero; intro m₁ _; simp [hgt]
          calc ∑ g ∈ Finset.Icc 1 (2 * M₂), _
              ≤ ∑ g ∈ Finset.Icc 1 (2 * M₂),
                  (if g ≤ D / (M₁ * t) then C_u * M1factor * (Real.sqrt (Nat.gcd N g : ℝ) / Real.sqrt (g : ℝ)) else 0) :=
                Finset.sum_le_sum hg_step
            _ = ∑ g ∈ (Finset.Icc 1 (2 * M₂)).filter (fun g => g ≤ D / (M₁ * t)),
                  C_u * M1factor * (Real.sqrt (Nat.gcd N g : ℝ) / Real.sqrt (g : ℝ)) := by
                rw [Finset.sum_filter]
            _ ≤ ∑ g ∈ Finset.Icc 1 (D / (M₁ * t)),
                  C_u * M1factor * (Real.sqrt (Nat.gcd N g : ℝ) / Real.sqrt (g : ℝ)) := by
                apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
                intro g hg
                exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hg).1).1,
                  (Finset.mem_filter.mp hg).2⟩
            _ = C_u * M1factor * ∑ g ∈ Finset.Icc 1 (D / (M₁ * t)),
                  Real.sqrt (Nat.gcd N g : ℝ) / Real.sqrt (g : ℝ) := by rw [← Finset.mul_sum]
            _ ≤ C_u * M1factor * (2 * ((Nat.divisors N).card : ℝ) * Real.sqrt ((D / (M₁ * t) : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_left (sum_sqrt_gcd_div_sqrt_le N (D / (M₁ * t)) hN_pos) (by positivity)
            _ ≤ C_u * M1factor * (2 * T * Real.sqrt ((D : ℝ) / ((M₁ : ℝ) * (t : ℝ)))) := by
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                apply mul_le_mul (mul_le_mul_of_nonneg_left (hT N hN_pos hN_le) (by norm_num))
                  _ (Real.sqrt_nonneg _) (by positivity)
                apply Real.sqrt_le_sqrt
                have ht_pos : 1 ≤ t := (Finset.mem_Icc.mp ht).1
                rw [le_div_iff₀ (by positivity)]
                exact_mod_cast (by simpa [Nat.cast_mul] using Nat.div_mul_le_self D (M₁ * t))
            _ = 4 * Real.sqrt ((B₁ : ℝ) * (M₂ : ℝ)) * T * M1factor *
                  Real.sqrt ((D : ℝ) / ((M₁ : ℝ) * (t : ℝ))) *
                  (Real.sqrt (Nat.gcd h₁.natAbs u : ℝ) * Real.sqrt (Nat.gcd h₂.natAbs u' : ℝ)) := by
                dsimp only [C_u]; ring
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hu_ok)]
          apply le_of_eq; apply Finset.sum_eq_zero; intro g _; apply Finset.sum_eq_zero; intro m₁ _
          have hnot : ¬ (1 ≤ uPrime dir kabs t u ∧ uPrime dir kabs t u ≤ 2 * M₂ ∧ (dir = false → kabs * t < u) ∧
              Nat.Coprime u (uPrime dir kabs t u) ∧ (h₁ * (uPrime dir kabs t u : ℤ) - h₂ * (u : ℤ)) ≠ 0 ∧
              g ≤ D / (M₁ * t) ∧ M₂ < g * u ∧ g * u ≤ 2 * M₂ ∧
              m₁ * (g * u) ∈ Finset.Ioc A₁ B₁ ∧ (m₁ * (g * u)) % kabs = b₀) := by tauto
          rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
      -- Layer 3 (u sum by CS) for fixed (dir, t).
      have hlayer_u : ∀ (dir : Bool), ∀ t ∈ Finset.Icc 1 (D / M₁),
          (∑ u ∈ Finset.Icc 1 (2 * M₂),
            if 1 ≤ uPrime dir kabs t u ∧ uPrime dir kabs t u ≤ 2 * M₂ ∧ (dir = false → kabs * t < u) then
              4 * Real.sqrt ((B₁ : ℝ) * (M₂ : ℝ)) * T * M1factor *
                Real.sqrt ((D : ℝ) / ((M₁ : ℝ) * (t : ℝ))) *
                (Real.sqrt (Nat.gcd h₁.natAbs u : ℝ) * Real.sqrt (Nat.gcd h₂.natAbs (uPrime dir kabs t u) : ℝ))
            else 0) ≤
          8 * Real.sqrt ((B₁ : ℝ) * (M₂ : ℝ)) * T ^ 2 * M1factor * (M₂ : ℝ) *
            Real.sqrt ((D : ℝ) / (M₁ : ℝ)) * ((1 : ℝ) / Real.sqrt (t : ℝ)) := by
        intro dir t _
        rw [← Finset.sum_filter, ← Finset.mul_sum]
        let Uset := (Finset.Icc 1 (2 * M₂)).filter (fun u =>
          1 ≤ uPrime dir kabs t u ∧ uPrime dir kabs t u ≤ 2 * M₂ ∧ (dir = false → kabs * t < u))
        have hinj : Set.InjOn (uPrime dir kabs t) Uset := by
          intro u₁ hu₁ u₂ hu₂ heq
          cases dir
          · have h1 : kabs * t < u₁ := (Finset.mem_filter.mp hu₁).2.2.2 rfl
            have h2 : kabs * t < u₂ := (Finset.mem_filter.mp hu₂).2.2.2 rfl
            dsimp only [uPrime] at heq; simp only [Bool.false_eq_true, ↓reduceIte] at heq; omega
          · dsimp only [uPrime] at heq; simp only [↓reduceIte] at heq; omega
        have hcs := sum_sqrt_gcd_inj_cs h₁.natAbs h₂.natAbs (2 * M₂) Uset (uPrime dir kabs t)
          hh1_pos hh2_pos (Finset.filter_subset _ _)
          (fun u hu => Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hu).2.1, (Finset.mem_filter.mp hu).2.2.1⟩)
          hinj
        have htau_prod : Real.sqrt (((Nat.divisors h₁.natAbs).card : ℝ) * ((Nat.divisors h₂.natAbs).card : ℝ)) ≤ T := by
          have h1 : ((Nat.divisors h₁.natAbs).card : ℝ) ≤ T :=
            hT h₁.natAbs hh1_pos (by
              have : h₁.natAbs ≤ B₁ := hh1_abs.trans hH_le_B1
              have : B₁ ≤ 4 * B₁ ^ 2 := by nlinarith
              omega)
          have h2 : ((Nat.divisors h₂.natAbs).card : ℝ) ≤ T :=
            hT h₂.natAbs hh2_pos (by
              have : h₂.natAbs ≤ B₁ := hh2_abs.trans hH_le_B1
              have : B₁ ≤ 4 * B₁ ^ 2 := by nlinarith
              omega)
          rw [Real.sqrt_le_iff]
          exact ⟨hT_nn, by rw [sq]; exact mul_le_mul h1 h2 (Nat.cast_nonneg _) hT_nn⟩
        have hcs2 : ∑ u ∈ Uset, Real.sqrt (Nat.gcd h₁.natAbs u : ℝ) *
              Real.sqrt (Nat.gcd h₂.natAbs (uPrime dir kabs t u) : ℝ) ≤ 2 * (M₂ : ℝ) * T := by
          calc _ ≤ ((2 * M₂ : ℕ) : ℝ) * Real.sqrt (((Nat.divisors h₁.natAbs).card : ℝ) *
                  ((Nat.divisors h₂.natAbs).card : ℝ)) := hcs
            _ ≤ (2 * (M₂ : ℝ)) * T := by
                push_cast; exact mul_le_mul_of_nonneg_left htau_prod (by positivity)
        have hsq_split : Real.sqrt ((D : ℝ) / ((M₁ : ℝ) * (t : ℝ))) =
            Real.sqrt ((D : ℝ) / (M₁ : ℝ)) * ((1 : ℝ) / Real.sqrt (t : ℝ)) := by
          rw [div_mul_eq_div_div, Real.sqrt_div (by positivity), div_eq_mul_one_div]
        calc 4 * Real.sqrt ((B₁ : ℝ) * (M₂ : ℝ)) * T * M1factor *
              Real.sqrt ((D : ℝ) / ((M₁ : ℝ) * (t : ℝ))) *
              ∑ u ∈ Uset, Real.sqrt (Nat.gcd h₁.natAbs u : ℝ) *
                Real.sqrt (Nat.gcd h₂.natAbs (uPrime dir kabs t u) : ℝ)
            ≤ 4 * Real.sqrt ((B₁ : ℝ) * (M₂ : ℝ)) * T * M1factor *
              Real.sqrt ((D : ℝ) / ((M₁ : ℝ) * (t : ℝ))) * (2 * (M₂ : ℝ) * T) :=
              mul_le_mul_of_nonneg_left hcs2 (by positivity)
          _ = 8 * Real.sqrt ((B₁ : ℝ) * (M₂ : ℝ)) * T ^ 2 * M1factor * (M₂ : ℝ) *
              Real.sqrt ((D : ℝ) / (M₁ : ℝ)) * ((1 : ℝ) / Real.sqrt (t : ℝ)) := by
              rw [hsq_split]; ring
      -- Layer 4+5 (t sum then dir sum).
      calc ∑ dir : Bool, ∑ t ∈ Finset.Icc 1 (D / M₁), ∑ u ∈ Finset.Icc 1 (2 * M₂),
              ∑ g ∈ Finset.Icc 1 (2 * M₂), ∑ m₁ ∈ S₁, _
          ≤ ∑ dir : Bool, ∑ t ∈ Finset.Icc 1 (D / M₁),
              8 * Real.sqrt ((B₁ : ℝ) * (M₂ : ℝ)) * T ^ 2 * M1factor * (M₂ : ℝ) *
                Real.sqrt ((D : ℝ) / (M₁ : ℝ)) * ((1 : ℝ) / Real.sqrt (t : ℝ)) := by
            apply Finset.sum_le_sum; intro dir _
            apply Finset.sum_le_sum; intro t ht
            exact (Finset.sum_le_sum fun u hu => hlayer_ug dir t ht u hu).trans (hlayer_u dir t ht)
        _ = ∑ _dir : Bool,
              (8 * Real.sqrt ((B₁ : ℝ) * (M₂ : ℝ)) * T ^ 2 * M1factor * (M₂ : ℝ) *
                Real.sqrt ((D : ℝ) / (M₁ : ℝ))) *
              ∑ t ∈ Finset.Icc 1 (D / M₁), (1 : ℝ) / Real.sqrt (t : ℝ) := by
            apply Finset.sum_congr rfl; intro dir _
            rw [← Finset.mul_sum]
        _ ≤ ∑ _dir : Bool,
              (8 * Real.sqrt ((B₁ : ℝ) * (M₂ : ℝ)) * T ^ 2 * M1factor * (M₂ : ℝ) *
                Real.sqrt ((D : ℝ) / (M₁ : ℝ))) * (2 * Real.sqrt ((D : ℝ) / (M₁ : ℝ))) := by
            apply Finset.sum_le_sum; intro _ _
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            calc ∑ t ∈ Finset.Icc 1 (D / M₁), (1 : ℝ) / Real.sqrt (t : ℝ)
                ≤ 2 * Real.sqrt ((D / M₁ : ℕ) : ℝ) := sum_inv_sqrt_Icc_le (D / M₁)
              _ ≤ 2 * Real.sqrt ((D : ℝ) / (M₁ : ℝ)) := by
                  apply mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt _) (by norm_num)
                  rw [le_div_iff₀ (by positivity)]
                  exact_mod_cast Nat.div_mul_le_self D M₁
        _ = 32 * T ^ 3 * ((D : ℝ) / (M₁ : ℝ)) * (M₂ : ℝ) *
              Real.sqrt ((B₁ : ℝ) * (M₂ : ℝ)) * ((D : ℝ) / (M₂ : ℝ) + 4 * Real.sqrt (M₁ : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul]
            have hsq : Real.sqrt ((D : ℝ) / (M₁ : ℝ)) * Real.sqrt ((D : ℝ) / (M₁ : ℝ)) = (D : ℝ) / (M₁ : ℝ) :=
              Real.mul_self_sqrt (by positivity)
            dsimp only [M1factor]
            calc (2 : ℝ) * (8 * Real.sqrt ((B₁ : ℝ) * (M₂ : ℝ)) * T ^ 2 *
                    (T * ((D : ℝ) / (M₂ : ℝ) + 4 * Real.sqrt (M₁ : ℝ))) * (M₂ : ℝ) *
                    Real.sqrt ((D : ℝ) / (M₁ : ℝ)) * (2 * Real.sqrt ((D : ℝ) / (M₁ : ℝ))))
                = 32 * T ^ 3 * (Real.sqrt ((D : ℝ) / (M₁ : ℝ)) * Real.sqrt ((D : ℝ) / (M₁ : ℝ))) *
                    (M₂ : ℝ) * Real.sqrt ((B₁ : ℝ) * (M₂ : ℝ)) *
                    ((D : ℝ) / (M₂ : ℝ) + 4 * Real.sqrt (M₁ : ℝ)) := by ring
              _ = 32 * T ^ 3 * ((D : ℝ) / (M₁ : ℝ)) * (M₂ : ℝ) *
                    Real.sqrt ((B₁ : ℝ) * (M₂ : ℝ)) * ((D : ℝ) / (M₂ : ℝ) + 4 * Real.sqrt (M₁ : ℝ)) := by
                  rw [hsq]
    calc ∑ x ∈ P3, term x
        ≤ ∑ x ∈ P3, fB x := Finset.sum_le_sum hpt_bd
      _ ≤ ∑ x ∈ DomB.image ΦB, fB x :=
          Finset.sum_le_sum_of_subset_of_nonneg hP3_sub (fun _ _ _ => by dsimp only [fB]; positivity)
      _ ≤ ∑ z ∈ DomB, fB (ΦB z) := sum_image_le_sum DomB ΦB fB (fun _ => by dsimp only [fB]; positivity)
      _ = ∑ z ∈ DomB, _ := Finset.sum_congr rfl hfB_phi
      _ ≤ 32 * T ^ 3 * ((D : ℝ) / (M₁ : ℝ)) * (M₂ : ℝ) *
            Real.sqrt ((B₁ : ℝ) * (M₂ : ℝ)) * ((D : ℝ) / (M₂ : ℝ) + 4 * Real.sqrt (M₁ : ℝ)) := hDomB_bd
  -- Pull T * (4*log B1 + 10) out and sum hinner_h over Hset x Hset.
  have hpull : (∑ m₁ ∈ S₁, ∑ h₁ ∈ Hset, ∑ h₂ ∈ Hset, ∑ m₂ ∈ M2set m₁, ∑ m₂' ∈ M2set m₁,
        if h₁ * (m₂' : ℤ) ≠ h₂ * (m₂ : ℤ) ∧ m₂ ≠ m₂' then
          let g := Nat.gcd m₂ m₂'
          let u := m₂ / g
          let u' := m₂' / g
          let q₀ := m₁ * g * u * u'
          let A := 2 * k * (h₁ * (u' : ℤ) - h₂ * (u : ℤ))
          T * Real.sqrt ((Nat.gcd A.natAbs q₀ : ℝ) * (q₀ : ℝ)) * (4 * Real.log (B₁ : ℝ) + 10)
        else 0) =
      (T * (4 * Real.log (B₁ : ℝ) + 10)) *
        ∑ h₁ ∈ Hset, ∑ h₂ ∈ Hset, ∑ m₁ ∈ S₁, ∑ m₂ ∈ M2set m₁, ∑ m₂' ∈ M2set m₁,
          if h₁ * (m₂' : ℤ) ≠ h₂ * (m₂ : ℤ) ∧ m₂ ≠ m₂' then
            let g := Nat.gcd m₂ m₂'
            let u := m₂ / g
            let u' := m₂' / g
            let q₀ := m₁ * g * u * u'
            let A := 2 * k * (h₁ * (u' : ℤ) - h₂ * (u : ℤ))
            Real.sqrt ((Nat.gcd A.natAbs q₀ : ℝ) * (q₀ : ℝ))
          else 0 := by
    have hswap : (∑ m₁ ∈ S₁, ∑ h₁ ∈ Hset, ∑ h₂ ∈ Hset, ∑ m₂ ∈ M2set m₁, ∑ m₂' ∈ M2set m₁,
          if h₁ * (m₂' : ℤ) ≠ h₂ * (m₂ : ℤ) ∧ m₂ ≠ m₂' then
            let g := Nat.gcd m₂ m₂'
            let u := m₂ / g
            let u' := m₂' / g
            let q₀ := m₁ * g * u * u'
            let A := 2 * k * (h₁ * (u' : ℤ) - h₂ * (u : ℤ))
            T * Real.sqrt ((Nat.gcd A.natAbs q₀ : ℝ) * (q₀ : ℝ)) * (4 * Real.log (B₁ : ℝ) + 10)
          else 0) =
        ∑ h₁ ∈ Hset, ∑ h₂ ∈ Hset, ∑ m₁ ∈ S₁, ∑ m₂ ∈ M2set m₁, ∑ m₂' ∈ M2set m₁,
          if h₁ * (m₂' : ℤ) ≠ h₂ * (m₂ : ℤ) ∧ m₂ ≠ m₂' then
            let g := Nat.gcd m₂ m₂'
            let u := m₂ / g
            let u' := m₂' / g
            let q₀ := m₁ * g * u * u'
            let A := 2 * k * (h₁ * (u' : ℤ) - h₂ * (u : ℤ))
            T * Real.sqrt ((Nat.gcd A.natAbs q₀ : ℝ) * (q₀ : ℝ)) * (4 * Real.log (B₁ : ℝ) + 10)
          else 0 := by
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro h₁ _; exact Finset.sum_comm
    rw [hswap]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro h₁ _
    apply Finset.sum_congr rfl; intro h₂ _
    apply Finset.sum_congr rfl; intro m₁ _
    apply Finset.sum_congr rfl; intro m₂ _
    apply Finset.sum_congr rfl; intro m₂' _
    split_ifs <;> ring
  rw [hpull]
  calc (T * (4 * Real.log (B₁ : ℝ) + 10)) * ∑ h₁ ∈ Hset, ∑ h₂ ∈ Hset, _
      ≤ (T * (4 * Real.log (B₁ : ℝ) + 10)) * ∑ _h₁ ∈ Hset, ∑ _h₂ ∈ Hset,
          (32 * T ^ 3 * ((D : ℝ) / (M₁ : ℝ)) * (M₂ : ℝ) *
            Real.sqrt ((B₁ : ℝ) * (M₂ : ℝ)) * ((D : ℝ) / (M₂ : ℝ) + 4 * Real.sqrt (M₁ : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun h₁ hh₁ => Finset.sum_le_sum fun h₂ hh₂ => hinner_h h₁ hh₁ h₂ hh₂)
          (by positivity)
    _ = (T * (4 * Real.log (B₁ : ℝ) + 10)) * ((Hset.card : ℝ) * ((Hset.card : ℝ) *
          (32 * T ^ 3 * ((D : ℝ) / (M₁ : ℝ)) * (M₂ : ℝ) *
            Real.sqrt ((B₁ : ℝ) * (M₂ : ℝ)) * ((D : ℝ) / (M₂ : ℝ) + 4 * Real.sqrt (M₁ : ℝ))))) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (T * (4 * Real.log (B₁ : ℝ) + 10)) * ((2 * (H : ℝ)) * ((2 * (H : ℝ)) *
          (32 * T ^ 3 * ((D : ℝ) / (M₁ : ℝ)) * (M₂ : ℝ) *
            Real.sqrt ((B₁ : ℝ) * (M₂ : ℝ)) * ((D : ℝ) / (M₂ : ℝ) + 4 * Real.sqrt (M₁ : ℝ))))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul hH_card (mul_le_mul_of_nonneg_right hH_card (by positivity))
          (by positivity) (by positivity)
    _ = 128 * T ^ 4 * (4 * Real.log (B₁ : ℝ) + 10) * ((D : ℝ) / (M₁ : ℝ)) * (H : ℝ) ^ 2 * (M₂ : ℝ) *
          Real.sqrt ((B₁ : ℝ) * (M₂ : ℝ)) * ((D : ℝ) / (M₂ : ℝ) + 4 * Real.sqrt (M₁ : ℝ)) := by
        ring

/-- Algebraic combination of the 4 Type II case bounds after multiplying by 2 * M₁ * D. -/
private lemma typeII_combine_bounds
    {B₁ D H M₁ M₂ : ℕ} {T S : ℝ}
    (hB₁ : 1 ≤ B₁) (hD : 1 ≤ D) (hH : 1 ≤ H) (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂)
    (hM2_le_M1 : M₂ ≤ M₁) (hM_prod_hi : M₁ * M₂ ≤ B₁) (hT1 : 1 ≤ T)
    (hS_le : S ≤
      4 * T * (H : ℝ) * (D : ℝ) * ((D : ℝ) + 2 * (M₁ : ℝ)) +
      12 * T * (4 * Real.log (B₁ : ℝ) + 10) * ((D : ℝ) + 2 * (M₁ : ℝ)) * (H : ℝ) ^ 2 *
        Real.sqrt ((H : ℝ) * (B₁ : ℝ)) +
      128 * T ^ 2 * (Real.log (B₁ : ℝ) + 2) * (D : ℝ) ^ 2 * (H : ℝ) ^ 2 * (M₂ : ℝ) / (M₁ : ℝ) +
      128 * T ^ 4 * (4 * Real.log (B₁ : ℝ) + 10) * ((D : ℝ) / (M₁ : ℝ)) * (H : ℝ) ^ 2 * (M₂ : ℝ) *
        Real.sqrt ((B₁ : ℝ) * (M₂ : ℝ)) * ((D : ℝ) / (M₂ : ℝ) + 4 * Real.sqrt (M₁ : ℝ))) :
    (2 * (M₁ : ℝ) * (D : ℝ)) * S ≤
      2000 * T ^ 4 * (4 * Real.log (B₁ : ℝ) + 10) *
        ((M₁ : ℝ) * (D : ℝ) ^ 3 * (H : ℝ) +
         (M₁ : ℝ) ^ 2 * (D : ℝ) ^ 2 * (H : ℝ) +
         (M₁ : ℝ) * (D : ℝ) ^ 2 * (H : ℝ) ^ 2 * Real.sqrt ((H : ℝ) * (B₁ : ℝ)) +
         (M₁ : ℝ) ^ 2 * (D : ℝ) * (H : ℝ) ^ 2 * Real.sqrt ((H : ℝ) * (B₁ : ℝ)) +
         (D : ℝ) ^ 3 * (H : ℝ) ^ 2 * Real.sqrt ((B₁ : ℝ) * Real.sqrt (B₁ : ℝ)) +
         (D : ℝ) ^ 2 * (H : ℝ) ^ 2 * (B₁ : ℝ) * Real.sqrt (B₁ : ℝ)) := by
  have hM2_sq_le : M₂ * M₂ ≤ B₁ := (Nat.mul_le_mul_right M₂ hM2_le_M1).trans hM_prod_hi
  have hM2_le_sqrt : (M₂ : ℝ) ≤ Real.sqrt (B₁ : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg M₂) (Nat.cast_nonneg B₁), sq]
    exact_mod_cast hM2_sq_le
  have hlogB1_nn : 0 ≤ Real.log (B₁ : ℝ) := Real.log_nonneg (by exact_mod_cast hB₁)
  have hT_le_T4 : T ≤ T ^ 4 := by
    have h1 : T ≤ T ^ 2 := by nlinarith
    have h2 : T ^ 2 ≤ T ^ 4 := by nlinarith
    linarith
  have hT2_le_T4 : T ^ 2 ≤ T ^ 4 := by nlinarith
  have hM1_ne : (M₁ : ℝ) ≠ 0 := by positivity
  have hM2_ne : (M₂ : ℝ) ≠ 0 := by positivity
  have h1_le_L : (1 : ℝ) ≤ 4 * Real.log (B₁ : ℝ) + 10 := by linarith
  have hL2_le_L : Real.log (B₁ : ℝ) + 2 ≤ 4 * Real.log (B₁ : ℝ) + 10 := by linarith
  have hterm1 : (2 * (M₁ : ℝ) * (D : ℝ)) * (4 * T * (H : ℝ) * (D : ℝ) * ((D : ℝ) + 2 * (M₁ : ℝ))) ≤
      16 * T ^ 4 * (4 * Real.log (B₁ : ℝ) + 10) *
        ((M₁ : ℝ) * (D : ℝ) ^ 3 * (H : ℝ) + (M₁ : ℝ) ^ 2 * (D : ℝ) ^ 2 * (H : ℝ)) := by
    have h1 : (2 * (M₁ : ℝ) * (D : ℝ)) * (4 * T * (H : ℝ) * (D : ℝ) * ((D : ℝ) + 2 * (M₁ : ℝ))) ≤
        16 * T * ((M₁ : ℝ) * (D : ℝ) ^ 3 * (H : ℝ) + (M₁ : ℝ) ^ 2 * (D : ℝ) ^ 2 * (H : ℝ)) := by
      have hnn : 0 ≤ 8 * T * (M₁ : ℝ) * (D : ℝ) ^ 3 * (H : ℝ) := by positivity
      linarith
    have h2 : 16 * T ≤ 16 * T ^ 4 * (4 * Real.log (B₁ : ℝ) + 10) := by
      have hT4_nn : 0 ≤ 16 * T ^ 4 := by positivity
      calc 16 * T ≤ 16 * T ^ 4 := by linarith
        _ = 16 * T ^ 4 * 1 := by ring
        _ ≤ 16 * T ^ 4 * (4 * Real.log (B₁ : ℝ) + 10) := mul_le_mul_of_nonneg_left h1_le_L hT4_nn
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
  have hterm2a : (2 * (M₁ : ℝ) * (D : ℝ)) *
        (12 * T * (4 * Real.log (B₁ : ℝ) + 10) * ((D : ℝ) + 2 * (M₁ : ℝ)) * (H : ℝ) ^ 2 *
          Real.sqrt ((H : ℝ) * (B₁ : ℝ))) ≤
      48 * T ^ 4 * (4 * Real.log (B₁ : ℝ) + 10) *
        ((M₁ : ℝ) * (D : ℝ) ^ 2 * (H : ℝ) ^ 2 * Real.sqrt ((H : ℝ) * (B₁ : ℝ)) +
         (M₁ : ℝ) ^ 2 * (D : ℝ) * (H : ℝ) ^ 2 * Real.sqrt ((H : ℝ) * (B₁ : ℝ))) := by
    have h1 : (2 * (M₁ : ℝ) * (D : ℝ)) *
          (12 * T * (4 * Real.log (B₁ : ℝ) + 10) * ((D : ℝ) + 2 * (M₁ : ℝ)) * (H : ℝ) ^ 2 *
            Real.sqrt ((H : ℝ) * (B₁ : ℝ))) ≤
        48 * T * (4 * Real.log (B₁ : ℝ) + 10) *
          ((M₁ : ℝ) * (D : ℝ) ^ 2 * (H : ℝ) ^ 2 * Real.sqrt ((H : ℝ) * (B₁ : ℝ)) +
           (M₁ : ℝ) ^ 2 * (D : ℝ) * (H : ℝ) ^ 2 * Real.sqrt ((H : ℝ) * (B₁ : ℝ))) := by
      have hnn : 0 ≤ 24 * T * (4 * Real.log (B₁ : ℝ) + 10) *
          (M₁ : ℝ) * (D : ℝ) ^ 2 * (H : ℝ) ^ 2 * Real.sqrt ((H : ℝ) * (B₁ : ℝ)) := by positivity
      linarith
    have h2 : 48 * T * (4 * Real.log (B₁ : ℝ) + 10) ≤ 48 * T ^ 4 * (4 * Real.log (B₁ : ℝ) + 10) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
  have hsqrt_BM2 : Real.sqrt ((B₁ : ℝ) * (M₂ : ℝ)) ≤ Real.sqrt ((B₁ : ℝ) * Real.sqrt (B₁ : ℝ)) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hM2_le_sqrt (Nat.cast_nonneg B₁))
  have hM2_le_BM2 : (M₂ : ℝ) ≤ Real.sqrt ((B₁ : ℝ) * Real.sqrt (B₁ : ℝ)) := by
    have h1 : (1 : ℝ) ≤ Real.sqrt (B₁ : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hB₁)
    have h2 : Real.sqrt (B₁ : ℝ) ≤ Real.sqrt ((B₁ : ℝ) * Real.sqrt (B₁ : ℝ)) :=
      Real.sqrt_le_sqrt (le_mul_of_one_le_right (Nat.cast_nonneg B₁) h1)
    exact hM2_le_sqrt.trans h2
  have hterm2bA : (2 * (M₁ : ℝ) * (D : ℝ)) *
        (128 * T ^ 2 * (Real.log (B₁ : ℝ) + 2) * (D : ℝ) ^ 2 * (H : ℝ) ^ 2 * (M₂ : ℝ) / (M₁ : ℝ)) ≤
      256 * T ^ 4 * (4 * Real.log (B₁ : ℝ) + 10) *
        ((D : ℝ) ^ 3 * (H : ℝ) ^ 2 * Real.sqrt ((B₁ : ℝ) * Real.sqrt (B₁ : ℝ))) := by
    have heq : (2 * (M₁ : ℝ) * (D : ℝ)) *
          (128 * T ^ 2 * (Real.log (B₁ : ℝ) + 2) * (D : ℝ) ^ 2 * (H : ℝ) ^ 2 * (M₂ : ℝ) / (M₁ : ℝ)) =
        (256 * T ^ 2 * (Real.log (B₁ : ℝ) + 2)) * ((D : ℝ) ^ 3 * (H : ℝ) ^ 2 * (M₂ : ℝ)) := by
      field_simp [hM1_ne]; ring
    rw [heq]
    apply mul_le_mul
    · exact mul_le_mul (by linarith) hL2_le_L (by positivity) (by positivity)
    · exact mul_le_mul_of_nonneg_left hM2_le_BM2 (by positivity)
    · positivity
    · positivity
  have hterm2bB : (2 * (M₁ : ℝ) * (D : ℝ)) *
        (128 * T ^ 4 * (4 * Real.log (B₁ : ℝ) + 10) * ((D : ℝ) / (M₁ : ℝ)) * (H : ℝ) ^ 2 * (M₂ : ℝ) *
          Real.sqrt ((B₁ : ℝ) * (M₂ : ℝ)) * ((D : ℝ) / (M₂ : ℝ) + 4 * Real.sqrt (M₁ : ℝ))) ≤
      1024 * T ^ 4 * (4 * Real.log (B₁ : ℝ) + 10) *
        ((D : ℝ) ^ 3 * (H : ℝ) ^ 2 * Real.sqrt ((B₁ : ℝ) * Real.sqrt (B₁ : ℝ)) +
         (D : ℝ) ^ 2 * (H : ℝ) ^ 2 * (B₁ : ℝ) * Real.sqrt (B₁ : ℝ)) := by
    have hprod_sq : (M₂ : ℝ) * Real.sqrt ((B₁ : ℝ) * (M₂ : ℝ)) * Real.sqrt (M₁ : ℝ) ≤
        (B₁ : ℝ) * Real.sqrt (B₁ : ℝ) := by
      have h1 : Real.sqrt ((B₁ : ℝ) * (M₂ : ℝ)) * Real.sqrt (M₁ : ℝ) =
          Real.sqrt (B₁ : ℝ) * Real.sqrt (((M₁ * M₂ : ℕ) : ℝ)) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg B₁), mul_assoc, ← Real.sqrt_mul (Nat.cast_nonneg M₂),
          Nat.cast_mul, mul_comm (M₂ : ℝ) (M₁ : ℝ)]
      rw [mul_assoc, h1]
      have h2 : Real.sqrt (((M₁ * M₂ : ℕ) : ℝ)) ≤ Real.sqrt (B₁ : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast hM_prod_hi)
      calc (M₂ : ℝ) * (Real.sqrt (B₁ : ℝ) * Real.sqrt (((M₁ * M₂ : ℕ) : ℝ)))
          ≤ Real.sqrt (B₁ : ℝ) * (Real.sqrt (B₁ : ℝ) * Real.sqrt (B₁ : ℝ)) :=
            mul_le_mul hM2_le_sqrt (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _))
              (by positivity) (Real.sqrt_nonneg _)
        _ = (Real.sqrt (B₁ : ℝ) * Real.sqrt (B₁ : ℝ)) * Real.sqrt (B₁ : ℝ) := by ring
        _ = (B₁ : ℝ) * Real.sqrt (B₁ : ℝ) := by rw [Real.mul_self_sqrt (Nat.cast_nonneg B₁)]
    have heq : (2 * (M₁ : ℝ) * (D : ℝ)) *
          (128 * T ^ 4 * (4 * Real.log (B₁ : ℝ) + 10) * ((D : ℝ) / (M₁ : ℝ)) * (H : ℝ) ^ 2 * (M₂ : ℝ) *
            Real.sqrt ((B₁ : ℝ) * (M₂ : ℝ)) * ((D : ℝ) / (M₂ : ℝ) + 4 * Real.sqrt (M₁ : ℝ))) =
        256 * T ^ 4 * (4 * Real.log (B₁ : ℝ) + 10) *
          ((D : ℝ) ^ 3 * (H : ℝ) ^ 2 * Real.sqrt ((B₁ : ℝ) * (M₂ : ℝ)) +
           4 * (D : ℝ) ^ 2 * (H : ℝ) ^ 2 * ((M₂ : ℝ) * Real.sqrt ((B₁ : ℝ) * (M₂ : ℝ)) * Real.sqrt (M₁ : ℝ))) := by
      field_simp [hM1_ne, hM2_ne]; ring
    rw [heq]
    have hinner_le : (D : ℝ) ^ 3 * (H : ℝ) ^ 2 * Real.sqrt ((B₁ : ℝ) * (M₂ : ℝ)) +
          4 * (D : ℝ) ^ 2 * (H : ℝ) ^ 2 * ((M₂ : ℝ) * Real.sqrt ((B₁ : ℝ) * (M₂ : ℝ)) * Real.sqrt (M₁ : ℝ)) ≤
        4 * ((D : ℝ) ^ 3 * (H : ℝ) ^ 2 * Real.sqrt ((B₁ : ℝ) * Real.sqrt (B₁ : ℝ)) +
          (D : ℝ) ^ 2 * (H : ℝ) ^ 2 * (B₁ : ℝ) * Real.sqrt (B₁ : ℝ)) := by
      have ha : (D : ℝ) ^ 3 * (H : ℝ) ^ 2 * Real.sqrt ((B₁ : ℝ) * (M₂ : ℝ)) ≤
          4 * ((D : ℝ) ^ 3 * (H : ℝ) ^ 2 * Real.sqrt ((B₁ : ℝ) * Real.sqrt (B₁ : ℝ))) := by
        have h1 : (D : ℝ) ^ 3 * (H : ℝ) ^ 2 * Real.sqrt ((B₁ : ℝ) * (M₂ : ℝ)) ≤
            (D : ℝ) ^ 3 * (H : ℝ) ^ 2 * Real.sqrt ((B₁ : ℝ) * Real.sqrt (B₁ : ℝ)) :=
          mul_le_mul_of_nonneg_left hsqrt_BM2 (by positivity)
        have hnn : 0 ≤ (D : ℝ) ^ 3 * (H : ℝ) ^ 2 * Real.sqrt ((B₁ : ℝ) * Real.sqrt (B₁ : ℝ)) := by positivity
        linarith
      have hb : 4 * (D : ℝ) ^ 2 * (H : ℝ) ^ 2 * ((M₂ : ℝ) * Real.sqrt ((B₁ : ℝ) * (M₂ : ℝ)) * Real.sqrt (M₁ : ℝ)) ≤
          4 * ((D : ℝ) ^ 2 * (H : ℝ) ^ 2 * (B₁ : ℝ) * Real.sqrt (B₁ : ℝ)) := by
        have h1 := mul_le_mul_of_nonneg_left hprod_sq (by positivity : 0 ≤ 4 * (D : ℝ) ^ 2 * (H : ℝ) ^ 2)
        linarith
      linarith
    calc 256 * T ^ 4 * (4 * Real.log (B₁ : ℝ) + 10) * _
        ≤ 256 * T ^ 4 * (4 * Real.log (B₁ : ℝ) + 10) *
            (4 * ((D : ℝ) ^ 3 * (H : ℝ) ^ 2 * Real.sqrt ((B₁ : ℝ) * Real.sqrt (B₁ : ℝ)) +
              (D : ℝ) ^ 2 * (H : ℝ) ^ 2 * (B₁ : ℝ) * Real.sqrt (B₁ : ℝ))) :=
          mul_le_mul_of_nonneg_left hinner_le (by positivity)
      _ = 1024 * T ^ 4 * (4 * Real.log (B₁ : ℝ) + 10) *
            ((D : ℝ) ^ 3 * (H : ℝ) ^ 2 * Real.sqrt ((B₁ : ℝ) * Real.sqrt (B₁ : ℝ)) +
             (D : ℝ) ^ 2 * (H : ℝ) ^ 2 * (B₁ : ℝ) * Real.sqrt (B₁ : ℝ)) := by ring
  have hmul := mul_le_mul_of_nonneg_left hS_le (by positivity : 0 ≤ 2 * (M₁ : ℝ) * (D : ℝ))
  rw [mul_add, mul_add, mul_add] at hmul
  set S1 := (M₁ : ℝ) * (D : ℝ) ^ 3 * (H : ℝ)
  set S2 := (M₁ : ℝ) ^ 2 * (D : ℝ) ^ 2 * (H : ℝ)
  set S3 := (M₁ : ℝ) * (D : ℝ) ^ 2 * (H : ℝ) ^ 2 * Real.sqrt ((H : ℝ) * (B₁ : ℝ))
  set S4 := (M₁ : ℝ) ^ 2 * (D : ℝ) * (H : ℝ) ^ 2 * Real.sqrt ((H : ℝ) * (B₁ : ℝ))
  set S5 := (D : ℝ) ^ 3 * (H : ℝ) ^ 2 * Real.sqrt ((B₁ : ℝ) * Real.sqrt (B₁ : ℝ))
  set S6 := (D : ℝ) ^ 2 * (H : ℝ) ^ 2 * (B₁ : ℝ) * Real.sqrt (B₁ : ℝ)
  set K := T ^ 4 * (4 * Real.log (B₁ : ℝ) + 10)
  have hK_nn : 0 ≤ K := by positivity
  have hS1 : 0 ≤ S1 := by positivity
  have hS2 : 0 ≤ S2 := by positivity
  have hS3 : 0 ≤ S3 := by positivity
  have hS4 : 0 ≤ S4 := by positivity
  have hS5 : 0 ≤ S5 := by positivity
  have hS6 : 0 ≤ S6 := by positivity
  have hsum_le : 16 * K * (S1 + S2) + 48 * K * (S3 + S4) + 256 * K * S5 + 1024 * K * (S5 + S6) ≤
      2000 * K * (S1 + S2 + S3 + S4 + S5 + S6) := by
    have hdiff : 2000 * K * (S1 + S2 + S3 + S4 + S5 + S6) -
        (16 * K * (S1 + S2) + 48 * K * (S3 + S4) + 256 * K * S5 + 1024 * K * (S5 + S6)) =
        K * (1984 * S1 + 1984 * S2 + 1952 * S3 + 1952 * S4 + 720 * S5 + 976 * S6) := by ring
    have hpos : 0 ≤ K * (1984 * S1 + 1984 * S2 + 1952 * S3 + 1952 * S4 + 720 * S5 + 976 * S6) := by
      positivity
    linarith
  have hstep : (2 * (M₁ : ℝ) * (D : ℝ)) * S ≤
      16 * K * (S1 + S2) + 48 * K * (S3 + S4) + 256 * K * S5 + 1024 * K * (S5 + S6) := by
    linarith
  exact (hstep.trans hsum_le).trans_eq (by dsimp only [K, S1, S2, S3, S4, S5, S6]; ring)

/-- Dyadic Type II trilinear sum bound via Cauchy-Schwarz on (m1, q2), CRT phase combination,
and Weil incomplete Kloosterman bounds (assuming M2 <= M1 and M1 * M2 <= B1). -/
theorem trilinear_typeII_dyadic_bound
    (k : ℤ) (b₀ A₁ B₁ A₂ B₂ D H M₁ M₂ : ℕ) (θ₁ T : ℝ)
    (γ : ℤ → ℂ) (c α β : ℕ → ℂ)
    (hk : 1 ≤ k.natAbs) (hb₀ : b₀ < k.natAbs) (hcop_b₀ : Nat.Coprime b₀ k.natAbs)
    (hAB₁ : A₁ < B₁) (hAB₂ : A₂ < B₂) (hB1_lt : B₁ < 2 * A₂)
    (hdisj : Disjoint (Finset.Ioc A₁ B₁) (Finset.Ioc A₂ B₂))
    (hlen₁ : B₁ - A₁ ≤ k.natAbs * D) (hlen₂ : B₂ - A₂ ≤ k.natAbs * D)
    (hD : 1 ≤ D) (hH : 1 ≤ H) (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂)
    (hM2_le_M1 : M₂ ≤ M₁) (hM_prod_hi : M₁ * M₂ ≤ B₁)
    (hA1_ge : 2 ≤ A₁) (hD_le_A1 : D ≤ A₁) (hH_le_B1 : H ≤ B₁)
    (hT1 : 1 ≤ T)
    (hT : ∀ n : ℕ, 1 ≤ n → n ≤ 4 * B₁ ^ 2 → ((Nat.divisors n).card : ℝ) ≤ T)
    (hγ : ∀ h : ℤ, ‖γ h‖ ≤ 1) (hc : ∀ q₂ : ℕ, ‖c q₂‖ ≤ 1)
    (hα : ∀ m₁ ∈ Finset.Ioc M₁ (2 * M₁), ‖α m₁‖ ≤ 1)
    (hβ : ∀ m₂ ∈ Finset.Ioc M₂ (2 * M₂), ‖β m₂‖ ≤ 1) :
    ‖∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0),
      γ h *
      ∑ m₁ ∈ Finset.Ioc M₁ (2 * M₁),
        α m₁ *
        ∑ m₂ ∈ (Finset.Ioc M₂ (2 * M₂)).filter (fun m₂ => m₁ * m₂ ∈ Finset.Ioc A₁ B₁ ∧ (m₁ * m₂) % k.natAbs = b₀),
          β m₂ * eC (θ₁ * ((m₁ * m₂ : ℕ) : ℝ)) *
          ∑ q₂ ∈ (Finset.Ioc A₂ B₂).filter (fun q₂ => q₂.Prime ∧ q₂ % k.natAbs = b₀),
            c q₂ * kloosPhase (2 * h * k) q₂ (m₁ * m₂)‖ ^ 2 ≤
      2000 * T ^ 4 * (4 * Real.log (B₁ : ℝ) + 10) *
        ((M₁ : ℝ) * (D : ℝ) ^ 3 * (H : ℝ) +
         (M₁ : ℝ) ^ 2 * (D : ℝ) ^ 2 * (H : ℝ) +
         (M₁ : ℝ) * (D : ℝ) ^ 2 * (H : ℝ) ^ 2 * Real.sqrt ((H : ℝ) * (B₁ : ℝ)) +
         (M₁ : ℝ) ^ 2 * (D : ℝ) * (H : ℝ) ^ 2 * Real.sqrt ((H : ℝ) * (B₁ : ℝ)) +
         (D : ℝ) ^ 3 * (H : ℝ) ^ 2 * Real.sqrt ((B₁ : ℝ) * Real.sqrt (B₁ : ℝ)) +
         (D : ℝ) ^ 2 * (H : ℝ) ^ 2 * (B₁ : ℝ) * Real.sqrt (B₁ : ℝ)) := by
  let kabs : ℕ := k.natAbs
  let Hset : Finset ℤ := (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0)
  let S₁ : Finset ℕ := (Finset.Ioc M₁ (2 * M₁)).filter (fun m₁ => Nat.Coprime m₁ kabs)
  let M2set (m₁ : ℕ) : Finset ℕ :=
    (Finset.Ioc M₂ (2 * M₂)).filter (fun m₂ => m₁ * m₂ ∈ Finset.Ioc A₁ B₁ ∧ (m₁ * m₂) % kabs = b₀)
  let Q2set : Finset ℕ := (Finset.Ioc A₂ B₂).filter (fun q₂ => q₂.Prime ∧ q₂ % kabs = b₀)
  let Q2all : Finset ℕ := (Finset.Ioc A₂ B₂).filter (fun q₂ => q₂ % kabs = b₀)
  have hM2_le_B1 : M₂ ≤ B₁ := (Nat.le_mul_of_pos_left M₂ (by omega)).trans hM_prod_hi
  have hM2_sq_le : M₂ * M₂ ≤ B₁ := (Nat.mul_le_mul_right M₂ hM2_le_M1).trans hM_prod_hi
  have hM2_le_sqrt : (M₂ : ℝ) ≤ Real.sqrt (B₁ : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg M₂) (Nat.cast_nonneg B₁), sq]
    exact_mod_cast hM2_sq_le
  have hT_nn : 0 ≤ T := by linarith
  have hlogB1_nn : 0 ≤ Real.log (B₁ : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ B₁ by omega))
  -- Step 1: Rewrite S_II as sum over (m1, q2) in S1 x Q2set of (alpha m1 * c q2) * F(m1, q2),
  -- replacing kloosPhase by kloosPhaseCop (equal since q2 is prime and disjoint from (A1, B1]).
  let F (m₁ q₂ : ℕ) : ℂ :=
    ∑ h ∈ Hset, ∑ m₂ ∈ M2set m₁,
      γ h * β m₂ * eC (θ₁ * ((m₁ * m₂ : ℕ) : ℝ)) * kloosPhaseCop (2 * h * k) q₂ (m₁ * m₂)
  have hS_rew :
      (∑ h ∈ Hset, γ h * ∑ m₁ ∈ Finset.Ioc M₁ (2 * M₁), α m₁ *
        ∑ m₂ ∈ M2set m₁, β m₂ * eC (θ₁ * ((m₁ * m₂ : ℕ) : ℝ)) *
          ∑ q₂ ∈ Q2set, c q₂ * kloosPhase (2 * h * k) q₂ (m₁ * m₂)) =
      ∑ p ∈ S₁ ×ˢ Q2set, (α p.1 * c p.2) * F p.1 p.2 := by
    have hcop_q2 : ∀ m₁ ∈ S₁, ∀ m₂ ∈ M2set m₁, ∀ q₂ ∈ Q2set, Nat.Coprime q₂ (m₁ * m₂) := by
      intro m₁ _ m₂ hm₂ q₂ hq₂
      have hmem1 : m₁ * m₂ ∈ Finset.Ioc A₁ B₁ := (Finset.mem_filter.mp hm₂).2.1
      have hmem2 : q₂ ∈ Finset.Ioc A₂ B₂ := (Finset.mem_filter.mp hq₂).1
      have hq2_pr : q₂.Prime := (Finset.mem_filter.mp hq₂).2.1
      have hq2_gt : A₂ < q₂ := (Finset.mem_Ioc.mp hmem2).1
      have hhi : m₁ * m₂ ≤ B₁ := (Finset.mem_Ioc.mp hmem1).2
      have hlo : A₁ < m₁ * m₂ := (Finset.mem_Ioc.mp hmem1).1
      have hne : m₁ * m₂ ≠ q₂ := fun heq => Finset.disjoint_left.mp hdisj hmem1 (heq ▸ hmem2)
      have hndvd : ¬ q₂ ∣ m₁ * m₂ := by
        rintro ⟨r, hr⟩
        have hr1 : 1 ≤ r := by
          by_contra hr0; have : r = 0 := by omega
          rw [this, mul_zero] at hr; omega
        have hrne1 : r ≠ 1 := fun h1 => hne (by rw [hr, h1, mul_one])
        have hr2 : 2 ≤ r := by omega
        have h2q : 2 * q₂ ≤ m₁ * m₂ := by rw [hr, mul_comm 2 q₂]; exact Nat.mul_le_mul_left q₂ hr2
        omega
      exact hq2_pr.coprime_iff_not_dvd.mpr hndvd
    have hS1_restrict : ∀ m₁ ∈ Finset.Ioc M₁ (2 * M₁), ¬ Nat.Coprime m₁ kabs → M2set m₁ = ∅ := by
      intro m₁ _ hnc
      rw [Finset.filter_eq_empty_iff]
      intro m₂ _ ⟨_, hmod⟩
      apply hnc
      have hcop_prod : Nat.Coprime (m₁ * m₂) kabs := coprime_of_mod_eq hmod hcop_b₀
      exact (Nat.coprime_mul_iff_left.mp hcop_prod).1
    rw [Finset.sum_product]
    -- Push factors inside and swap sums cleanly.
    calc ∑ h ∈ Hset, γ h * ∑ m₁ ∈ Finset.Ioc M₁ (2 * M₁), α m₁ *
            ∑ m₂ ∈ M2set m₁, β m₂ * eC (θ₁ * ((m₁ * m₂ : ℕ) : ℝ)) *
              ∑ q₂ ∈ Q2set, c q₂ * kloosPhase (2 * h * k) q₂ (m₁ * m₂)
        = ∑ h ∈ Hset, ∑ m₁ ∈ S₁, ∑ m₂ ∈ M2set m₁, ∑ q₂ ∈ Q2set,
            (α m₁ * c q₂) * (γ h * β m₂ * eC (θ₁ * ((m₁ * m₂ : ℕ) : ℝ)) *
              kloosPhaseCop (2 * h * k) q₂ (m₁ * m₂)) := by
          apply Finset.sum_congr rfl; intro h _
          rw [Finset.mul_sum]
          rw [← Finset.sum_subset (Finset.filter_subset _ _) (by
            intro m₁ hm₁ hnot
            have hnc : ¬ Nat.Coprime m₁ kabs := fun hc => hnot (Finset.mem_filter.mpr ⟨hm₁, hc⟩)
            rw [hS1_restrict m₁ hm₁ hnc]; simp)]
          apply Finset.sum_congr rfl; intro m₁ hm₁
          simp_rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro m₂ hm₂
          apply Finset.sum_congr rfl; intro q₂ hq₂
          have hc := hcop_q2 m₁ hm₁ m₂ hm₂ q₂ hq₂
          unfold kloosPhaseCop
          rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
          ring
      _ = ∑ m₁ ∈ S₁, ∑ q₂ ∈ Q2set, (α m₁ * c q₂) * F m₁ q₂ := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro m₁ _
          have hswap2 : ∑ h ∈ Hset, ∑ m₂ ∈ M2set m₁, ∑ q₂ ∈ Q2set,
                (α m₁ * c q₂) * (γ h * β m₂ * eC (θ₁ * ((m₁ * m₂ : ℕ) : ℝ)) *
                  kloosPhaseCop (2 * h * k) q₂ (m₁ * m₂)) =
              ∑ q₂ ∈ Q2set, ∑ h ∈ Hset, ∑ m₂ ∈ M2set m₁,
                (α m₁ * c q₂) * (γ h * β m₂ * eC (θ₁ * ((m₁ * m₂ : ℕ) : ℝ)) *
                  kloosPhaseCop (2 * h * k) q₂ (m₁ * m₂)) := by
            trans (∑ h ∈ Hset, ∑ q₂ ∈ Q2set, ∑ m₂ ∈ M2set m₁,
                (α m₁ * c q₂) * (γ h * β m₂ * eC (θ₁ * ((m₁ * m₂ : ℕ) : ℝ)) *
                  kloosPhaseCop (2 * h * k) q₂ (m₁ * m₂)))
            · apply Finset.sum_congr rfl; intro h _; exact Finset.sum_comm
            · exact Finset.sum_comm
          rw [hswap2]
          apply Finset.sum_congr rfl; intro q₂ _
          dsimp only [F]
          simp_rw [Finset.mul_sum]
  rw [hS_rew]
  -- Step 2: Cauchy-Schwarz on S1 x Q2set and extend Q2set to Q2all.
  have hQ2_card : (Q2set.card : ℝ) ≤ 2 * (D : ℝ) := by
    have hsub : Q2set ⊆ Q2all := fun q₂ hq₂ =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq₂).1, (Finset.mem_filter.mp hq₂).2.2⟩
    have h1 : Q2all.card ≤ apLen A₂ B₂ kabs b₀ := by
      dsimp only [Q2all]
      rw [filter_Ioc_mod_eq_image_range A₂ B₂ kabs b₀ hk hb₀]
      exact Finset.card_image_le.trans (by rw [Finset.card_range])
    have h2 : apLen A₂ B₂ kabs b₀ ≤ 2 * D := by
      have ha := apLen_le A₂ B₂ kabs b₀ hk
      have hb : (B₂ - A₂) / kabs ≤ D := by
        calc (B₂ - A₂) / kabs ≤ (kabs * D) / kabs := Nat.div_le_div_right hlen₂
          _ = D := Nat.mul_div_cancel_left D (by omega)
      omega
    exact_mod_cast (Finset.card_le_card hsub).trans (h1.trans h2)
  have hS1_card : (S₁.card : ℝ) ≤ (M₁ : ℝ) := by
    have h1 : S₁.card ≤ (Finset.Ioc M₁ (2 * M₁)).card := Finset.card_filter_le _ _
    rw [Nat.card_Ioc] at h1
    exact_mod_cast (show S₁.card ≤ M₁ by omega)
  have hCS : ‖∑ p ∈ S₁ ×ˢ Q2set, (α p.1 * c p.2) * F p.1 p.2‖ ^ 2 ≤
      (2 * (M₁ : ℝ) * (D : ℝ)) * ∑ m₁ ∈ S₁, ∑ q₂ ∈ Q2all, ‖F m₁ q₂‖ ^ 2 := by
    have h1 : ‖∑ p ∈ S₁ ×ˢ Q2set, (α p.1 * c p.2) * F p.1 p.2‖ ≤
        ∑ p ∈ S₁ ×ˢ Q2set, ‖α p.1 * c p.2‖ * ‖F p.1 p.2‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => by rw [norm_mul])
    have h2 : ‖∑ p ∈ S₁ ×ˢ Q2set, (α p.1 * c p.2) * F p.1 p.2‖ ^ 2 ≤
        (∑ p ∈ S₁ ×ˢ Q2set, ‖α p.1 * c p.2‖ ^ 2) *
          (∑ p ∈ S₁ ×ˢ Q2set, ‖F p.1 p.2‖ ^ 2) :=
      (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
        (Finset.sum_mul_sq_le_sq_mul_sq (S₁ ×ˢ Q2set)
          (fun p => ‖α p.1 * c p.2‖) (fun p => ‖F p.1 p.2‖))
    have hfirst : ∑ p ∈ S₁ ×ˢ Q2set, ‖α p.1 * c p.2‖ ^ 2 ≤ 2 * (M₁ : ℝ) * (D : ℝ) := by
      calc ∑ p ∈ S₁ ×ˢ Q2set, ‖α p.1 * c p.2‖ ^ 2
          ≤ ∑ _p ∈ S₁ ×ˢ Q2set, (1 : ℝ) := by
            apply Finset.sum_le_sum; intro p hp
            have hp1 : p.1 ∈ Finset.Ioc M₁ (2 * M₁) :=
              (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).1
            have hle1 : ‖α p.1 * c p.2‖ ≤ 1 := by
              rw [norm_mul]
              exact (mul_le_of_le_one_left (norm_nonneg _) (hα p.1 hp1)).trans (hc p.2)
            have hsq1 : ‖α p.1 * c p.2‖ ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle1 2
            simpa using hsq1
        _ = (S₁.card : ℝ) * (Q2set.card : ℝ) := by
            rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul, mul_one, Nat.cast_mul]
        _ ≤ (M₁ : ℝ) * (2 * (D : ℝ)) :=
            mul_le_mul hS1_card hQ2_card (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        _ = 2 * (M₁ : ℝ) * (D : ℝ) := by ring
    have hsecond : ∑ p ∈ S₁ ×ˢ Q2set, ‖F p.1 p.2‖ ^ 2 ≤
        ∑ m₁ ∈ S₁, ∑ q₂ ∈ Q2all, ‖F m₁ q₂‖ ^ 2 := by
      rw [Finset.sum_product]
      apply Finset.sum_le_sum; intro m₁ _
      have hsub : Q2set ⊆ Q2all := fun q₂ hq₂ =>
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq₂).1, (Finset.mem_filter.mp hq₂).2.2⟩
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
    exact h2.trans (mul_le_mul hfirst hsecond (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  -- Step 3: Expand ||F(m1, q2)||^2 and combine phases via kloosPhaseCop_mul_conj_crt.
  let Ksum (m₁ : ℕ) (h₁ h₂ : ℤ) (m₂ m₂' : ℕ) : ℝ :=
    ‖∑ q₂ ∈ Q2all, kloosPhaseCop (2 * k * (h₁ * ((m₂' / Nat.gcd m₂ m₂' : ℕ) : ℤ) -
      h₂ * ((m₂ / Nat.gcd m₂ m₂' : ℕ) : ℤ))) q₂
      (m₁ * Nat.gcd m₂ m₂' * (m₂ / Nat.gcd m₂ m₂') * (m₂' / Nat.gcd m₂ m₂'))‖
  have hexpand : ∑ m₁ ∈ S₁, ∑ q₂ ∈ Q2all, ‖F m₁ q₂‖ ^ 2 ≤
      ∑ m₁ ∈ S₁, ∑ h₁ ∈ Hset, ∑ h₂ ∈ Hset, ∑ m₂ ∈ M2set m₁, ∑ m₂' ∈ M2set m₁, Ksum m₁ h₁ h₂ m₂ m₂' := by
    apply Finset.sum_le_sum; intro m₁ hm₁
    have hm1_pos : 1 ≤ m₁ := by
      have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm₁).1).1; omega
    have hre : ∑ q₂ ∈ Q2all, ‖F m₁ q₂‖ ^ 2 =
        (∑ h₁ ∈ Hset, ∑ h₂ ∈ Hset, ∑ m₂ ∈ M2set m₁, ∑ m₂' ∈ M2set m₁,
          (γ h₁ * conj (γ h₂) * β m₂ * conj (β m₂') *
            eC (θ₁ * ((m₁ * m₂ : ℕ) : ℝ)) * conj (eC (θ₁ * ((m₁ * m₂' : ℕ) : ℝ)))) *
          ∑ q₂ ∈ Q2all, kloosPhaseCop (2 * k * (h₁ * ((m₂' / Nat.gcd m₂ m₂' : ℕ) : ℤ) -
            h₂ * ((m₂ / Nat.gcd m₂ m₂' : ℕ) : ℤ))) q₂
            (m₁ * Nat.gcd m₂ m₂' * (m₂ / Nat.gcd m₂ m₂') * (m₂' / Nat.gcd m₂ m₂'))).re := by
      have hsq_re : ∀ q₂ : ℕ, ‖F m₁ q₂‖ ^ 2 = (F m₁ q₂ * conj (F m₁ q₂)).re := by
        intro q₂
        rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      simp_rw [hsq_re, ← Complex.re_sum]
      congr 1
      have hq_exp : ∀ q₂ ∈ Q2all, F m₁ q₂ * conj (F m₁ q₂) =
          ∑ h₁ ∈ Hset, ∑ h₂ ∈ Hset, ∑ m₂ ∈ M2set m₁, ∑ m₂' ∈ M2set m₁,
            (γ h₁ * conj (γ h₂) * β m₂ * conj (β m₂') *
              eC (θ₁ * ((m₁ * m₂ : ℕ) : ℝ)) * conj (eC (θ₁ * ((m₁ * m₂' : ℕ) : ℝ)))) *
            kloosPhaseCop (2 * k * (h₁ * ((m₂' / Nat.gcd m₂ m₂' : ℕ) : ℤ) -
              h₂ * ((m₂ / Nat.gcd m₂ m₂' : ℕ) : ℤ))) q₂
              (m₁ * Nat.gcd m₂ m₂' * (m₂ / Nat.gcd m₂ m₂') * (m₂' / Nat.gcd m₂ m₂')) := by
        intro q₂ _
        dsimp only [F]
        rw [map_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro h₁ _
        rw [Finset.mul_sum]
        have hswap_h : ∑ m₂ ∈ M2set m₁,
              (γ h₁ * β m₂ * eC (θ₁ * ((m₁ * m₂ : ℕ) : ℝ)) * kloosPhaseCop (2 * h₁ * k) q₂ (m₁ * m₂)) *
              ∑ h₂ ∈ Hset, conj (∑ m₂' ∈ M2set m₁,
                γ h₂ * β m₂' * eC (θ₁ * ((m₁ * m₂' : ℕ) : ℝ)) * kloosPhaseCop (2 * h₂ * k) q₂ (m₁ * m₂')) =
            ∑ h₂ ∈ Hset, ∑ m₂ ∈ M2set m₁, ∑ m₂' ∈ M2set m₁,
              (γ h₁ * conj (γ h₂) * β m₂ * conj (β m₂') *
                eC (θ₁ * ((m₁ * m₂ : ℕ) : ℝ)) * conj (eC (θ₁ * ((m₁ * m₂' : ℕ) : ℝ)))) *
              kloosPhaseCop (2 * k * (h₁ * ((m₂' / Nat.gcd m₂ m₂' : ℕ) : ℤ) -
                h₂ * ((m₂ / Nat.gcd m₂ m₂' : ℕ) : ℤ))) q₂
                (m₁ * Nat.gcd m₂ m₂' * (m₂ / Nat.gcd m₂ m₂') * (m₂' / Nat.gcd m₂ m₂')) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro h₂ _
          apply Finset.sum_congr rfl; intro m₂ hm₂
          rw [map_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro m₂' hm₂'
          have hm2_pos : 1 ≤ m₂ := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm₂).1).1; omega
          have hm2'_pos : 1 ≤ m₂' := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm₂').1).1; omega
          have hcrt := kloosPhaseCop_mul_conj_crt (q₂ := q₂) (h₁ := h₁) (h₂ := h₂) (k := k)
            hm1_pos hm2_pos hm2'_pos
          simp only [map_mul]
          rw [← hcrt]
          ring
        rw [← Finset.sum_mul] at hswap_h
        rw [← hswap_h]
        rw [Finset.mul_sum]
      calc ∑ q₂ ∈ Q2all, F m₁ q₂ * conj (F m₁ q₂)
          = ∑ q₂ ∈ Q2all, ∑ h₁ ∈ Hset, ∑ h₂ ∈ Hset, ∑ m₂ ∈ M2set m₁, ∑ m₂' ∈ M2set m₁, _ :=
            Finset.sum_congr rfl hq_exp
        _ = ∑ h₁ ∈ Hset, ∑ h₂ ∈ Hset, ∑ m₂ ∈ M2set m₁, ∑ m₂' ∈ M2set m₁,
              ∑ q₂ ∈ Q2all, _ := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro h₁ _
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro h₂ _
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro m₂ _
            rw [Finset.sum_comm]
        _ = _ := by
            apply Finset.sum_congr rfl; intro h₁ _
            apply Finset.sum_congr rfl; intro h₂ _
            apply Finset.sum_congr rfl; intro m₂ _
            apply Finset.sum_congr rfl; intro m₂' _
            rw [← Finset.mul_sum]
    rw [hre]
    refine (Complex.re_le_norm _).trans ?_
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun h₁ _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun h₂ _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m₂ hm₂ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m₂' hm₂' => ?_)
    rw [norm_mul]
    have hcoef : ‖γ h₁ * conj (γ h₂) * β m₂ * conj (β m₂') *
        eC (θ₁ * ((m₁ * m₂ : ℕ) : ℝ)) * conj (eC (θ₁ * ((m₁ * m₂' : ℕ) : ℝ)))‖ ≤ 1 := by
      simp only [norm_mul, Complex.norm_conj, norm_eC, mul_one]
      have h1 : ‖γ h₁‖ * ‖γ h₂‖ ≤ 1 := (mul_le_of_le_one_left (norm_nonneg _) (hγ h₁)).trans (hγ h₂)
      have h2 : ‖β m₂‖ ≤ 1 := hβ m₂ (Finset.mem_filter.mp hm₂).1
      have h3 : ‖β m₂'‖ ≤ 1 := hβ m₂' (Finset.mem_filter.mp hm₂').1
      have h4 : ‖γ h₁‖ * ‖γ h₂‖ * ‖β m₂‖ ≤ 1 := (mul_le_of_le_one_left (norm_nonneg _) h1).trans h2
      exact (mul_le_of_le_one_left (norm_nonneg _) h4).trans h3
    exact mul_le_of_le_one_left (norm_nonneg _) hcoef
  -- Step 4: Split the 5-fold sum into Case 1, Case 2a, Case 2b (Term A + Term B).
  have hsplit : (∑ m₁ ∈ S₁, ∑ h₁ ∈ Hset, ∑ h₂ ∈ Hset, ∑ m₂ ∈ M2set m₁, ∑ m₂' ∈ M2set m₁,
        Ksum m₁ h₁ h₂ m₂ m₂') ≤
      (∑ m₁ ∈ S₁, ∑ h₁ ∈ Hset, ∑ h₂ ∈ Hset, ∑ m₂ ∈ M2set m₁, ∑ m₂' ∈ M2set m₁,
        if h₁ * (m₂' : ℤ) = h₂ * (m₂ : ℤ) then Ksum m₁ h₁ h₂ m₂ m₂' else 0) +
      (∑ m₁ ∈ S₁, ∑ h₁ ∈ Hset, ∑ h₂ ∈ Hset, ∑ m₂ ∈ M2set m₁, ∑ m₂' ∈ M2set m₁,
        if h₁ * (m₂' : ℤ) ≠ h₂ * (m₂ : ℤ) ∧ m₂ = m₂' then Ksum m₁ h₁ h₂ m₂ m₂' else 0) +
      (∑ m₁ ∈ S₁, ∑ h₁ ∈ Hset, ∑ h₂ ∈ Hset, ∑ m₂ ∈ M2set m₁, ∑ m₂' ∈ M2set m₁,
        if h₁ * (m₂' : ℤ) ≠ h₂ * (m₂ : ℤ) ∧ m₂ ≠ m₂' then
          let g := Nat.gcd m₂ m₂'
          let u := m₂ / g
          let u' := m₂' / g
          let q₀ := m₁ * g * u * u'
          let A := 2 * k * (h₁ * (u' : ℤ) - h₂ * (u : ℤ))
          ((2 * (D : ℝ)) / (q₀ : ℝ)) * T * (Nat.gcd A.natAbs q₀ : ℝ)
        else 0) +
      (∑ m₁ ∈ S₁, ∑ h₁ ∈ Hset, ∑ h₂ ∈ Hset, ∑ m₂ ∈ M2set m₁, ∑ m₂' ∈ M2set m₁,
        if h₁ * (m₂' : ℤ) ≠ h₂ * (m₂ : ℤ) ∧ m₂ ≠ m₂' then
          let g := Nat.gcd m₂ m₂'
          let u := m₂ / g
          let u' := m₂' / g
          let q₀ := m₁ * g * u * u'
          let A := 2 * k * (h₁ * (u' : ℤ) - h₂ * (u : ℤ))
          T * Real.sqrt ((Nat.gcd A.natAbs q₀ : ℝ) * (q₀ : ℝ)) * (4 * Real.log (B₁ : ℝ) + 10)
        else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro m₁ hm₁
    apply Finset.sum_le_sum; intro h₁ _
    apply Finset.sum_le_sum; intro h₂ _
    apply Finset.sum_le_sum; intro m₂ hm₂
    apply Finset.sum_le_sum; intro m₂' hm₂'
    by_cases hlin : h₁ * (m₂' : ℤ) = h₂ * (m₂ : ℤ)
    · simp only [ne_eq, hlin, not_true_eq_false, false_and, ↓reduceIte, add_zero, le_rfl]
    · by_cases heq : m₂ = m₂'
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hlin),
          ite_eq_left_of_eq_true _ _ (eq_true ⟨hlin, heq⟩),
          ite_eq_right_of_eq_false _ _ (eq_false (fun h => h.2 heq)),
          ite_eq_right_of_eq_false _ _ (eq_false (fun h => h.2 heq))]
        linarith
      · simp only [ne_eq, hlin, heq, not_false_eq_true, and_self, and_false, ↓reduceIte, zero_add]
        have hm1_gt : M₁ < m₁ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm₁).1).1
        have hcop_m1 : Nat.Coprime m₁ kabs := (Finset.mem_filter.mp hm₁).2
        have hm2_lo := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm₂).1).1
        have hm2_hi := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm₂).1).2
        have hm2'_lo := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm₂').1).1
        have hm2'_hi := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm₂').1).2
        have hdec := case2b_decomp hk hb₀ hcop_b₀ hlen₁ hM₁ hm1_gt hcop_m1 hm2_lo hm2_hi hm2'_lo hm2'_hi
          (Finset.mem_filter.mp hm₂).2.1 (Finset.mem_filter.mp hm₂).2.2
          (Finset.mem_filter.mp hm₂').2.1 (Finset.mem_filter.mp hm₂').2.2 heq
        obtain ⟨_, _, _, _, _, _, _, _, _, hu'1, hu'le, _, _, _, hm2_eq, _, hcop_q0⟩ := hdec
        set g := Nat.gcd m₂ m₂'
        set u := m₂ / g
        set u' := m₂' / g
        set q₀ := m₁ * g * u * u'
        have hq0_eq : q₀ = (m₁ * m₂) * u' := by dsimp only [q₀]; rw [hm2_eq]; ring
        have hq0_lo : A₁ < q₀ := by
          have h1 : A₁ < m₁ * m₂ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm₂).2.1).1
          rw [hq0_eq]
          exact lt_of_lt_of_le h1 (Nat.le_mul_of_pos_right _ hu'1)
        have hq0_hi : q₀ ≤ 2 * B₁ ^ 2 := by
          have h1 : m₁ * m₂ ≤ B₁ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm₂).2.1).2
          have h2 : u' ≤ 2 * B₁ := (hu'le.trans (Nat.div_le_self _ _)).trans (by omega)
          rw [hq0_eq]
          calc (m₁ * m₂) * u' ≤ B₁ * (2 * B₁) := Nat.mul_le_mul h1 h2
            _ = 2 * B₁ ^ 2 := by ring
        exact typeII_ksum_bound hk hb₀ hAB₂ hlen₂ hD hD_le_A1 hA1_ge hAB₁ hT hq0_lo hq0_hi hcop_q0
          (A := 2 * k * (h₁ * (u' : ℤ) - h₂ * (u : ℤ)))
  -- Step 5: Combine the 4 bounds and multiply by 2 * M1 * D.
  have hb1 := typeII_case1_bound hk hb₀ hAB₁ hlen₁ hlen₂ hD hH hM₁ hM₂ hH_le_B1 hM2_le_B1 hT_nn hT
  have hb2a := typeII_case2a_bound (M₂ := M₂) hk hb₀ hcop_b₀ hAB₁ hAB₂ hlen₁ hlen₂ hD hH hM₁ hD_le_A1 hA1_ge hH_le_B1 hT_nn hT
  have hb2bA := typeII_case2b_termA_bound hk hb₀ hcop_b₀ hlen₁ hD hH hM₁ hM₂ hH_le_B1 hM2_le_B1 (by omega) hT_nn hT
  have hb2bB := typeII_case2b_termB_bound hk hb₀ hcop_b₀ hAB₁ hlen₁ hD hH hM₁ hM₂ hH_le_B1 hM2_le_B1 (by omega) hT_nn hT
  have hinner_tot : ∑ m₁ ∈ S₁, ∑ q₂ ∈ Q2all, ‖F m₁ q₂‖ ^ 2 ≤
      4 * T * (H : ℝ) * (D : ℝ) * ((D : ℝ) + 2 * (M₁ : ℝ)) +
      12 * T * (4 * Real.log (B₁ : ℝ) + 10) * ((D : ℝ) + 2 * (M₁ : ℝ)) * (H : ℝ) ^ 2 *
        Real.sqrt ((H : ℝ) * (B₁ : ℝ)) +
      128 * T ^ 2 * (Real.log (B₁ : ℝ) + 2) * (D : ℝ) ^ 2 * (H : ℝ) ^ 2 * (M₂ : ℝ) / (M₁ : ℝ) +
      128 * T ^ 4 * (4 * Real.log (B₁ : ℝ) + 10) * ((D : ℝ) / (M₁ : ℝ)) * (H : ℝ) ^ 2 * (M₂ : ℝ) *
        Real.sqrt ((B₁ : ℝ) * (M₂ : ℝ)) * ((D : ℝ) / (M₂ : ℝ) + 4 * Real.sqrt (M₁ : ℝ)) := by
    have h1 := hexpand.trans hsplit
    linarith
  exact hCS.trans (typeII_combine_bounds (by omega) hD hH hM₁ hM₂ hM2_le_M1 hM_prod_hi hT1 hinner_tot)

end SwitchSqrt
