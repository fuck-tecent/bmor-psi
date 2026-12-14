import Mathlib
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.Interface
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.PrepLemmas
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.DispersionPrep1
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.DispersionPrep2
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.Dispersion














namespace Conjectures.Goldbach.Maynard11over21

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section



section Dispersion3Prep



def dispersion3CRTResidue (a : ℤ) (q r₁ r₂ n₁ n₂ : ℕ) : ℤ :=
  a * ((((n₁ * r₂ : ℕ) : ZMod (q * r₁))⁻¹).val : ℤ) * (r₂ : ℤ) +
  a * ((((n₂ * q * r₁ : ℕ) : ZMod r₂)⁻¹).val : ℤ) * ((q * r₁ : ℕ) : ℤ)

lemma dispersion3_crt_congruence {a : ℤ} {q r₁ r₂ n₁ n₂ : ℕ}
    (hq : 1 ≤ q) (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂)
    (hr12 : Nat.Coprime r₁ r₂) (hr2q : Nat.Coprime r₂ q)
    (hn1 : Nat.Coprime n₁ (q * r₁)) (hn2 : Nat.Coprime n₂ (q * r₂))
    (hdiff : (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ))) :
    (∀ m : ℕ,
      (((q * r₁ : ℕ) : ℤ) ∣ ((m * n₁ : ℕ) : ℤ) - a ∧
       ((q * r₂ : ℕ) : ℤ) ∣ ((m * n₂ : ℕ) : ℤ) - a) ↔
      (((q * r₁ * r₂ : ℕ) : ℤ) ∣ (m : ℤ) - dispersion3CRTResidue a q r₁ r₂ n₁ n₂)) ∧
    (∀ h : ℤ,
      SwitchSqrt.eC (((h : ℝ) * (dispersion3CRTResidue a q r₁ r₂ n₁ n₂ : ℝ)) /
          ((q * r₁ * r₂ : ℕ) : ℝ)) =
      SwitchSqrt.eC (
        ((a : ℝ) * (h : ℝ) * ((((n₁ * r₂ : ℕ) : ZMod (q * r₁))⁻¹).val : ℝ)) / ((q * r₁ : ℕ) : ℝ) +
        ((a : ℝ) * (h : ℝ) * ((((n₂ * q * r₁ : ℕ) : ZMod r₂)⁻¹).val : ℝ)) / (r₂ : ℝ))) := by
  have : NeZero (q * r₁) := ⟨by positivity⟩
  have : NeZero r₂ := ⟨by positivity⟩
  have hcop_qr1_r2 : Nat.Coprime (q * r₁) r₂ := hr2q.symm.mul_left hr12
  have hcop_n1r2 : Nat.Coprime (n₁ * r₂) (q * r₁) := hn1.mul_left hcop_qr1_r2.symm
  have hcop_n2qr1 : Nat.Coprime (n₂ * q * r₁) r₂ := by
    have hn2_r2 : Nat.Coprime n₂ r₂ := hn2.coprime_dvd_right (dvd_mul_left r₂ q)
    rw [mul_assoc]; exact hn2_r2.mul_left hcop_qr1_r2
  have hu1 : IsUnit (((n₁ * r₂ : ℕ) : ZMod (q * r₁))) := (ZMod.isUnit_iff_coprime _ _).mpr hcop_n1r2
  have hu2 : IsUnit (((n₂ * q * r₁ : ℕ) : ZMod r₂)) := (ZMod.isUnit_iff_coprime _ _).mpr hcop_n2qr1
  have hun1 : IsUnit ((n₁ : ZMod (q * r₁))) := (ZMod.isUnit_iff_coprime _ _).mpr hn1
  have hun2 : IsUnit ((n₂ : ZMod r₂)) :=
    (ZMod.isUnit_iff_coprime _ _).mpr (hn2.coprime_dvd_right (dvd_mul_left r₂ q))
  have hinv1 : (((n₁ * r₂ : ℕ) : ZMod (q * r₁))⁻¹) * ((n₁ * r₂ : ℕ) : ZMod (q * r₁)) = 1 :=
    (mul_comm _ _).trans (ZMod.mul_inv_of_unit _ hu1)
  have hinv2 : (((n₂ * q * r₁ : ℕ) : ZMod r₂)⁻¹) * ((n₂ * q * r₁ : ℕ) : ZMod r₂) = 1 :=
    (mul_comm _ _).trans (ZMod.mul_inv_of_unit _ hu2)
  let b₀ := dispersion3CRTResidue a q r₁ r₂ n₁ n₂

  have hb0_1 : (b₀ : ZMod (q * r₁)) * (n₁ : ZMod (q * r₁)) = (a : ZMod (q * r₁)) := by
    dsimp only [b₀, dispersion3CRTResidue]
    push_cast
    rw [ZMod.natCast_zmod_val, ← Nat.cast_mul q r₁, ZMod.natCast_self, mul_zero, add_zero]
    have hmul : (a : ZMod (q * r₁)) * ((n₁ : ZMod (q * r₁)) * (r₂ : ZMod (q * r₁)))⁻¹ * (r₂ : ZMod (q * r₁)) *
        (n₁ : ZMod (q * r₁)) =
        (a : ZMod (q * r₁)) * (((n₁ * r₂ : ℕ) : ZMod (q * r₁))⁻¹ * ((n₁ * r₂ : ℕ) : ZMod (q * r₁))) := by
      push_cast; ring
    rw [hmul, hinv1, mul_one]
  have hb0_2 : (b₀ : ZMod r₂) * (n₂ : ZMod r₂) = (a : ZMod r₂) := by
    dsimp only [b₀, dispersion3CRTResidue]
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_self, mul_zero, zero_add]
    have hmul : (a : ZMod r₂) * (((n₂ : ZMod r₂) * (q : ZMod r₂) * (r₁ : ZMod r₂))⁻¹) *
        ((q : ZMod r₂) * (r₁ : ZMod r₂)) * (n₂ : ZMod r₂) =
        (a : ZMod r₂) * (((n₂ * q * r₁ : ℕ) : ZMod r₂)⁻¹ * ((n₂ * q * r₁ : ℕ) : ZMod r₂)) := by
      push_cast; ring
    rw [hmul, hinv2, mul_one]
  constructor
  · intro m
    have hcopZ : IsCoprime ((q * r₁ : ℕ) : ℤ) (r₂ : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop_qr1_r2
    have hcop_qr2Z : IsCoprime (q : ℤ) (r₂ : ℤ) := Nat.isCoprime_iff_coprime.mpr hr2q.symm
    constructor
    · rintro ⟨h1, h2⟩
      have hm1 : ((q * r₁ : ℕ) : ℤ) ∣ (m : ℤ) - b₀ := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h1 ⊢
        push_cast at h1 ⊢
        rw [sub_eq_zero] at h1 ⊢
        have heq : ((m : ZMod (q * r₁)) - (b₀ : ZMod (q * r₁))) * (n₁ : ZMod (q * r₁)) = 0 := by
          rw [sub_mul, h1, hb0_1, sub_self]
        exact sub_eq_zero.mp (hun1.mul_left_eq_zero.mp heq)
      have hm2 : (r₂ : ℤ) ∣ (m : ℤ) - b₀ := by
        have h2r : (r₂ : ℤ) ∣ ((m * n₂ : ℕ) : ℤ) - a :=
          (Int.natCast_dvd_natCast.mpr (dvd_mul_left r₂ q)).trans h2
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h2r ⊢
        push_cast at h2r ⊢
        rw [sub_eq_zero] at h2r ⊢
        have heq : ((m : ZMod r₂) - (b₀ : ZMod r₂)) * (n₂ : ZMod r₂) = 0 := by
          rw [sub_mul, h2r, hb0_2, sub_self]
        exact sub_eq_zero.mp (hun2.mul_left_eq_zero.mp heq)
      have hmul_dvd := hcopZ.mul_dvd hm1 hm2
      simpa [Nat.cast_mul] using hmul_dvd
    · intro h3
      have hm1 : ((q * r₁ : ℕ) : ℤ) ∣ (m : ℤ) - b₀ :=
        (Int.natCast_dvd_natCast.mpr (dvd_mul_right (q * r₁) r₂)).trans h3
      have hm2 : (r₂ : ℤ) ∣ (m : ℤ) - b₀ :=
        (Int.natCast_dvd_natCast.mpr (dvd_mul_left r₂ (q * r₁))).trans h3
      have h1 : ((q * r₁ : ℕ) : ℤ) ∣ ((m * n₁ : ℕ) : ℤ) - a := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hm1 ⊢
        push_cast at hm1 ⊢
        rw [sub_eq_zero] at hm1 ⊢
        rw [hm1, hb0_1]
      have h2r : (r₂ : ℤ) ∣ ((m * n₂ : ℕ) : ℤ) - a := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hm2 ⊢
        push_cast at hm2 ⊢
        rw [sub_eq_zero] at hm2 ⊢
        rw [hm2, hb0_2]
      have h2q : (q : ℤ) ∣ ((m * n₂ : ℕ) : ℤ) - a := by
        have h1q : (q : ℤ) ∣ ((m * n₁ : ℕ) : ℤ) - a :=
          (Int.natCast_dvd_natCast.mpr (dvd_mul_right q r₁)).trans h1
        have hmdiff : (q : ℤ) ∣ (m : ℤ) * ((n₁ : ℤ) - (n₂ : ℤ)) := dvd_mul_of_dvd_right hdiff _
        have hsub := dvd_sub h1q hmdiff
        convert hsub using 1; push_cast; ring
      refine ⟨h1, ?_⟩
      simpa [Nat.cast_mul] using hcop_qr2Z.mul_dvd h2q h2r
  · intro h
    congr 1
    dsimp only [dispersion3CRTResidue]
    have hqr1_ne : ((q * r₁ : ℕ) : ℝ) ≠ 0 := by positivity
    have hr2_ne : (r₂ : ℝ) ≠ 0 := by positivity
    have hqr12_eq : ((q * r₁ * r₂ : ℕ) : ℝ) = ((q * r₁ : ℕ) : ℝ) * (r₂ : ℝ) := by push_cast; ring
    rw [hqr12_eq]; push_cast; field_simp [hqr1_ne, hr2_ne]

lemma dispersion3_totient_eq_one {q r₁ r₂ : ℕ} (hq : 1 ≤ q) (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂)
    (hr12 : Nat.Coprime r₁ r₂) (hr2q : Nat.Coprime r₂ q) :
    (((q.totient : ℕ) : ℂ) * (((q * r₁ * r₂).totient : ℕ) : ℂ)) /
      ((((q * r₁).totient : ℕ) : ℂ) * (((q * r₂).totient : ℕ) : ℂ)) = 1 := by
  have hcop1 : Nat.Coprime (q * r₁) r₂ := hr2q.symm.mul_left hr12
  have h1 : (q * r₁ * r₂).totient = (q * r₁).totient * r₂.totient := Nat.totient_mul hcop1
  have h2 : (q * r₂).totient = q.totient * r₂.totient := Nat.totient_mul hr2q.symm
  have hqt : ((q.totient : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hq).ne'
  have hqr1t : (((q * r₁).totient : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (Nat.mul_pos hq hr₁)).ne'
  have hr2t : ((r₂.totient : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hr₂).ne'
  rw [h1, h2]; push_cast; field_simp [hqt, hqr1t, hr2t]



lemma dispersion3_bdh_variance_identity (N : ℝ) (q : ℕ) (hq : 1 ≤ q) (α : ℕ → ℂ) :
    (∑ n₁ ∈ (dyadicIoc N).filter (fun n₁ => Nat.Coprime n₁ q),
      ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ => Nat.Coprime n₂ q ∧ (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ))),
        α n₁ * starRingEnd ℂ (α n₂)) -
    ((1 : ℂ) / (q.totient : ℂ)) *
      (∑ n₁ ∈ (dyadicIoc N).filter (fun n₁ => Nat.Coprime n₁ q),
        ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ => Nat.Coprime n₂ q),
          α n₁ * starRingEnd ℂ (α n₂)) =
    ((∑ b ∈ (Finset.range q).filter (fun b => Nat.Coprime b q),
        ‖∑ n ∈ dyadicIoc N, α n * apWeightC (b : ℤ) q n‖ ^ 2 : ℝ) : ℂ) := by
  let Bset := (Finset.range q).filter (fun b => Nat.Coprime b q)
  have hcardB : (Bset.card : ℂ) = (q.totient : ℂ) := by
    have hnat : Bset.card = q.totient := by
      rw [Nat.totient_eq_card_coprime]
      congr 1; ext b; simp only [Bset, Finset.mem_filter, Nat.coprime_comm]
    exact_mod_cast hnat
  have hqt_ne : (q.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hq).ne'
  let S_b : ℕ → ℂ := fun b => ∑ n ∈ (dyadicIoc N).filter (fun n => n % q = b), α n
  let S_tot : ℂ := ∑ n ∈ (dyadicIoc N).filter (fun n => Nat.Coprime n q), α n
  have hmap : ∀ n ∈ (dyadicIoc N).filter (fun n => Nat.Coprime n q), n % q ∈ Bset := by
    intro n hn
    have hcop := (Finset.mem_filter.mp hn).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt n hq), ?_⟩
    rw [Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec, Nat.gcd_comm]
    exact hcop
  have hfib_eq : ∀ b ∈ Bset,
      ((dyadicIoc N).filter (fun n => Nat.Coprime n q)).filter (fun n => n % q = b) =
        (dyadicIoc N).filter (fun n => n % q = b) := by
    intro b hb
    have hbcop := (Finset.mem_filter.mp hb).2
    ext n; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hn, _⟩, hmod⟩; exact ⟨hn, hmod⟩
    · rintro ⟨hn, hmod⟩
      refine ⟨⟨hn, ?_⟩, hmod⟩
      rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hmod]
      exact hbcop
  have hsum_Sb : (∑ b ∈ Bset, S_b b) = S_tot := by
    dsimp only [S_b, S_tot]
    rw [← Finset.sum_fiberwise_of_maps_to hmap]
    exact Finset.sum_congr rfl fun b hb => Finset.sum_congr (hfib_eq b hb).symm fun _ _ => rfl
  have hap_eq : ∀ b ∈ Bset,
      (∑ n ∈ dyadicIoc N, α n * apWeightC (b : ℤ) q n) = S_b b - S_tot / (q.totient : ℂ) := by
    intro b hb
    have hblt : b < q := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
    have hmod_iff : ∀ n : ℕ, ((q : ℤ) ∣ ((n : ℤ) - (b : ℤ))) ↔ n % q = b := by
      intro n
      rw [← Int.modEq_iff_dvd, Int.ModEq, ← Int.natCast_emod, ← Int.natCast_emod, Nat.mod_eq_of_lt hblt]
      exact ⟨fun h => (by exact_mod_cast h : b = n % q).symm, fun h => by exact_mod_cast h.symm⟩
    have hsplit : (∑ n ∈ dyadicIoc N, α n * apWeightC (b : ℤ) q n) =
        (∑ n ∈ dyadicIoc N, if n % q = b then α n else 0) -
        (∑ n ∈ dyadicIoc N, if Nat.Coprime n q then α n / (q.totient : ℂ) else 0) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro n _
      simp only [apWeightC, apWeightR, hmod_iff]
      split_ifs <;> push_cast <;> ring
    rw [hsplit, ← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_div]

  have hrhs : ((∑ b ∈ Bset, ‖∑ n ∈ dyadicIoc N, α n * apWeightC (b : ℤ) q n‖ ^ 2 : ℝ) : ℂ) =
      (∑ b ∈ Bset, S_b b * starRingEnd ℂ (S_b b)) - ((1 : ℂ) / (q.totient : ℂ)) * (S_tot * starRingEnd ℂ S_tot) := by
    push_cast
    have hnorm_sq : ∀ b ∈ Bset,
        ((‖∑ n ∈ dyadicIoc N, α n * apWeightC (b : ℤ) q n‖ : ℂ) ^ 2) =
          (S_b b - S_tot / (q.totient : ℂ)) * starRingEnd ℂ (S_b b - S_tot / (q.totient : ℂ)) := by
      intro b hb
      rw [hap_eq b hb, ← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    rw [Finset.sum_congr rfl hnorm_sq]
    have hq_conj : starRingEnd ℂ (q.totient : ℂ) = (q.totient : ℂ) := Complex.conj_natCast _
    have hexp : ∀ b ∈ Bset,
        (S_b b - S_tot / (q.totient : ℂ)) * starRingEnd ℂ (S_b b - S_tot / (q.totient : ℂ)) =
        S_b b * starRingEnd ℂ (S_b b) - S_b b * (starRingEnd ℂ S_tot / (q.totient : ℂ)) -
          (S_tot / (q.totient : ℂ)) * starRingEnd ℂ (S_b b) +
          (S_tot * starRingEnd ℂ S_tot) / ((q.totient : ℂ) ^ 2) := by
      intro b _
      rw [map_sub, map_div₀, hq_conj]; ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hcardB, ← map_sum, hsum_Sb]
    field_simp [hqt_ne]; ring

  have hlhs1 : (∑ n₁ ∈ (dyadicIoc N).filter (fun n₁ => Nat.Coprime n₁ q),
      ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ => Nat.Coprime n₂ q ∧ (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ))),
        α n₁ * starRingEnd ℂ (α n₂)) = ∑ b ∈ Bset, S_b b * starRingEnd ℂ (S_b b) := by
    have h1 : (∑ b ∈ Bset, S_b b * starRingEnd ℂ (S_b b)) =
        ∑ b ∈ Bset, ∑ n₁ ∈ (dyadicIoc N).filter (fun n => n % q = b),
          ∑ n₂ ∈ (dyadicIoc N).filter (fun n => n % q = b), α n₁ * starRingEnd ℂ (α n₂) := by
      apply Finset.sum_congr rfl; intro b _
      dsimp only [S_b]
      rw [map_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro n₁ _
      rw [Finset.mul_sum]
    rw [h1, ← Finset.sum_fiberwise_of_maps_to hmap]
    apply Finset.sum_congr rfl; intro b hb
    rw [hfib_eq b hb]
    apply Finset.sum_congr rfl; intro n₁ hn₁
    have hmod1 : n₁ % q = b := (Finset.mem_filter.mp hn₁).2
    have hbcop : Nat.Coprime b q := (Finset.mem_filter.mp hb).2
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext n₂; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hn₂, _, hdvd⟩
      refine ⟨hn₂, ?_⟩
      have heq : ((n₁ % q : ℕ) : ℤ) = ((n₂ % q : ℕ) : ℤ) := by
        rw [Int.natCast_emod, Int.natCast_emod]; exact (Int.modEq_iff_dvd.mpr hdvd).symm
      have : n₁ % q = n₂ % q := by exact_mod_cast heq
      omega
    · rintro ⟨hn₂, hmod2⟩
      refine ⟨hn₂, ?_, ?_⟩
      · rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hmod2]; exact hbcop
      · rw [← Int.modEq_iff_dvd, Int.ModEq, ← Int.natCast_emod, ← Int.natCast_emod, hmod1, hmod2]
  have hlhs2 : (∑ n₁ ∈ (dyadicIoc N).filter (fun n₁ => Nat.Coprime n₁ q),
      ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ => Nat.Coprime n₂ q),
        α n₁ * starRingEnd ℂ (α n₂)) = S_tot * starRingEnd ℂ S_tot := by
    dsimp only [S_tot]; rw [map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro n₁ _; rw [Finset.mul_sum]
  rw [hlhs1, hlhs2, hrhs]


lemma divisorBounded_mono {B₁ B₂ : ℝ} (hB : B₁ ≤ B₂) {f : ℕ → ℂ} (hf : DivisorBounded B₁ f) :
    DivisorBounded B₂ f := fun n hn =>
  (hf n hn).trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast divisors_card_pos_of_pos hn) hB)

lemma siegelWalfiszAt_mono {B₁ B₂ : ℝ} (hB : B₁ ≤ B₂) {C_SW : ℝ → ℝ} {N : ℝ} {α : ℕ → ℂ}
    (hsw : SiegelWalfiszAt B₁ C_SW N α) : SiegelWalfiszAt B₂ C_SW N α := by
  intro A hA d q hd hq b hcop
  have h1 := hsw A hA d q hd hq b hcop
  have htau1_pos : (0 : ℝ) < ((d.divisors.card : ℝ) ^ (max B₁ 1)) := by
    have : (1 : ℝ) ≤ (d.divisors.card : ℝ) := by exact_mod_cast divisors_card_pos_of_pos hd
    exact Real.rpow_pos_of_pos (by linarith) _
  have hnn : 0 ≤ C_SW A * N / (Real.log N) ^ A := by
    have h0 : 0 ≤ C_SW A * N * ((d.divisors.card : ℝ) ^ (max B₁ 1)) / (Real.log N) ^ A :=
      (norm_nonneg _).trans h1
    rw [mul_div_right_comm] at h0
    exact nonneg_of_mul_nonneg_left h0 htau1_pos
  have htau_le : ((d.divisors.card : ℝ) ^ (max B₁ 1)) ≤ ((d.divisors.card : ℝ) ^ (max B₂ 1)) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast divisors_card_pos_of_pos hd) (max_le_max_right 1 hB)
  calc ‖∑ n ∈ (dyadicIoc N).filter (fun n => Nat.Coprime n d), α n * apWeightC b q n‖
      ≤ (C_SW A * N / (Real.log N) ^ A) * ((d.divisors.card : ℝ) ^ (max B₁ 1)) := by
        refine h1.trans_eq ?_; ring
    _ ≤ (C_SW A * N / (Real.log N) ^ A) * ((d.divisors.card : ℝ) ^ (max B₂ 1)) :=
        mul_le_mul_of_nonneg_left htau_le hnn
    _ = C_SW A * N * ((d.divisors.card : ℝ) ^ (max B₂ 1)) / (Real.log N) ^ A := by ring

end Dispersion3Prep



section Dispersion3


lemma card_ap_dyadicIoc_dvd_le {d : ℕ} (hd : 1 ≤ d) (r : ℤ) {N : ℝ} (hN : 0 ≤ N) :
    (((dyadicIoc N).filter (fun n : ℕ => (d : ℤ) ∣ (n : ℤ) - r)).card : ℝ) ≤
      2 * N / (d : ℝ) + 1 := by
  have hsub : (dyadicIoc N).filter (fun n : ℕ => (d : ℤ) ∣ (n : ℤ) - r) ⊆
      (Finset.Icc 1 ⌊2 * N⌋₊).filter (fun n : ℕ => (d : ℤ) ∣ (n : ℤ) - r) :=
    Finset.filter_subset_filter _ (dyadicIoc_subset_Icc_nonneg N)
  have hc : ((dyadicIoc N).filter (fun n : ℕ => (d : ℤ) ∣ (n : ℤ) - r)).card ≤ ⌊2 * N⌋₊ / d + 1 :=
    (Finset.card_le_card hsub).trans (disp_card_ap_Icc_le ⌊2 * N⌋₊ d hd r)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hdiv : ((⌊2 * N⌋₊ / d : ℕ) : ℝ) ≤ 2 * N / (d : ℝ) := by
    rw [le_div_iff₀ hd_pos]
    calc ((⌊2 * N⌋₊ / d : ℕ) : ℝ) * (d : ℝ)
        ≤ (⌊2 * N⌋₊ : ℝ) := by exact_mod_cast Nat.div_mul_le_self ⌊2 * N⌋₊ d
      _ ≤ 2 * N := Nat.floor_le (by linarith)
  have hcR : (((dyadicIoc N).filter (fun n : ℕ => (d : ℤ) ∣ (n : ℤ) - r)).card : ℝ) ≤
      ((⌊2 * N⌋₊ / d : ℕ) : ℝ) + 1 := by exact_mod_cast hc
  linarith


lemma card_ap_dyadicIoc_mul_le {d m : ℕ} (hd : 1 ≤ d) (hcop : Nat.Coprime m d) (a : ℤ)
    {N : ℝ} (hN : 0 ≤ N) :
    (((dyadicIoc N).filter (fun n : ℕ => (d : ℤ) ∣ ((m * n : ℕ) : ℤ) - a)).card : ℝ) ≤
      2 * N / (d : ℝ) + 1 := by
  have heq : (dyadicIoc N).filter (fun n : ℕ => (d : ℤ) ∣ ((m * n : ℕ) : ℤ) - a) =
      (dyadicIoc N).filter
        (fun n : ℕ => (d : ℤ) ∣ (n : ℤ) - a * ((((m : ZMod d)⁻¹).val : ℕ) : ℤ)) := by
    ext n; simp only [Finset.mem_filter]
    refine and_congr_right fun _ => ?_
    rw [mul_comm m n]
    exact dvd_mul_sub_iff_dvd_sub_inv hd hcop
  rw [heq]
  exact card_ap_dyadicIoc_dvd_le hd _ hN


lemma card_ap_window_le {q : ℕ} (hq : 1 ≤ q) (n₁ : ℕ) {Δ N : ℝ} (hΔ : 0 < Δ) :
    (((dyadicIoc N).filter (fun n₂ : ℕ =>
        (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ |(n₁ : ℝ) - (n₂ : ℝ)| < Δ)).card : ℝ) ≤
      2 * Δ / (q : ℝ) + 1 := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  let K : ℕ := ⌊Δ / (q : ℝ)⌋₊
  have hcard_le : ((dyadicIoc N).filter (fun n₂ : ℕ =>
      (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ |(n₁ : ℝ) - (n₂ : ℝ)| < Δ)).card ≤
      (Finset.Icc (-(K : ℤ)) (K : ℤ)).card := by
    refine Finset.card_le_card_of_injOn (fun n₂ : ℕ => ((n₂ : ℤ) - (n₁ : ℤ)) / (q : ℤ)) ?_ ?_
    · intro n₂ hn₂
      obtain ⟨_, hdvd, hlt⟩ := Finset.mem_filter.mp hn₂
      have hdvd' : (q : ℤ) ∣ ((n₂ : ℤ) - (n₁ : ℤ)) := by
        simpa [neg_sub] using dvd_neg.mpr hdvd
      have hmul : (q : ℤ) * (((n₂ : ℤ) - (n₁ : ℤ)) / (q : ℤ)) = (n₂ : ℤ) - (n₁ : ℤ) :=
        Int.mul_ediv_cancel' hdvd'
      have hmulR : (q : ℝ) * ((((n₂ : ℤ) - (n₁ : ℤ)) / (q : ℤ) : ℤ) : ℝ) = (n₂ : ℝ) - (n₁ : ℝ) := by
        exact_mod_cast hmul
      have habs : |((((n₂ : ℤ) - (n₁ : ℤ)) / (q : ℤ) : ℤ) : ℝ)| < Δ / (q : ℝ) := by
        rw [lt_div_iff₀ hq_pos, mul_comm]
        have h1 : (q : ℝ) * |((((n₂ : ℤ) - (n₁ : ℤ)) / (q : ℤ) : ℤ) : ℝ)| = |(n₁ : ℝ) - (n₂ : ℝ)| := by
          rw [← abs_of_pos hq_pos, ← abs_mul, hmulR, abs_sub_comm]
        linarith
      have hnat_le : (((n₂ : ℤ) - (n₁ : ℤ)) / (q : ℤ)).natAbs ≤ K := by
        refine Nat.le_floor ?_
        have hcast : ((((n₂ : ℤ) - (n₁ : ℤ)) / (q : ℤ)).natAbs : ℝ) =
            |((((n₂ : ℤ) - (n₁ : ℤ)) / (q : ℤ) : ℤ) : ℝ)| := by
          set z : ℤ := ((n₂ : ℤ) - (n₁ : ℤ)) / (q : ℤ)
          rcases Int.natAbs_eq z with h | h
          · have hR : (z : ℝ) = (z.natAbs : ℝ) := by conv_lhs => rw [h]; rw [Int.cast_natCast]
            rw [hR, abs_of_nonneg (Nat.cast_nonneg _)]
          · have hR : (z : ℝ) = -(z.natAbs : ℝ) := by conv_lhs => rw [h]; rw [Int.cast_neg, Int.cast_natCast]
            rw [hR, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
        linarith
      simp only [Finset.mem_coe, Finset.mem_Icc]
      omega
    · intro x hx y hy hxy
      dsimp only at hxy
      have hdx : (q : ℤ) ∣ ((x : ℤ) - (n₁ : ℤ)) := by
        simpa [neg_sub] using dvd_neg.mpr (Finset.mem_filter.mp hx).2.1
      have hdy : (q : ℤ) ∣ ((y : ℤ) - (n₁ : ℤ)) := by
        simpa [neg_sub] using dvd_neg.mpr (Finset.mem_filter.mp hy).2.1
      have h1 := Int.mul_ediv_cancel' hdx
      have h2 := Int.mul_ediv_cancel' hdy
      rw [hxy] at h1
      have : (x : ℤ) = (y : ℤ) := by linarith
      exact_mod_cast this
  have hIcc : ((Finset.Icc (-(K : ℤ)) (K : ℤ)).card : ℝ) = 2 * (K : ℝ) + 1 := by
    rw [Int.card_Icc]
    have hnn : 0 ≤ (K : ℤ) + 1 - -(K : ℤ) := by omega
    have hnat : ((K : ℤ) + 1 - -(K : ℤ)).toNat = 2 * K + 1 := by omega
    rw [hnat]; push_cast; ring
  have hK_le : (K : ℝ) ≤ Δ / (q : ℝ) := Nat.floor_le (div_nonneg hΔ.le hq_pos.le)
  have hR : (((dyadicIoc N).filter (fun n₂ : ℕ =>
      (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ |(n₁ : ℝ) - (n₂ : ℝ)| < Δ)).card : ℝ) ≤
      2 * (K : ℝ) + 1 := by
    rw [← hIcc]; exact_mod_cast hcard_le
  have h2 : 2 * (Δ / (q : ℝ)) = 2 * Δ / (q : ℝ) := by ring
  linarith


def dispersion3Good (q r₁ r₂ n₁ n₂ : ℕ) (Δ : ℝ) : Prop :=
  Nat.Coprime r₁ r₂ ∧ Nat.Coprime r₂ q ∧ Nat.Coprime n₁ n₂ ∧ Δ ≤ |(n₁ : ℝ) - (n₂ : ℝ)|


def dispersion3Trunc (a : ℤ) (L : ℝ) (lam : ℕ → ℕ → ℂ) (α : ℕ → ℂ)
    (q r₁ r₂ n₁ n₂ m : ℕ) : Prop :=
  ‖α n₁‖ * ‖α n₂‖ * ‖lam q r₁‖ * ‖lam q r₂‖ ≤ L ∧
  (((((m * n₁ : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) *
    ((((m * n₂ : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ)) ≤ L


noncomputable def h5Dispersion3_dispersionS3Good (a : ℤ) (Q R M N Δ : ℝ)
    (lam : ℕ → ℕ → ℂ) (α : ℕ → ℂ) : ℂ :=
  ∑ q ∈ (Finset.Icc 1 (⌊3 * Q⌋₊ + 1)).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
    ((SwitchSqrt.bumpFun ((q : ℝ) / Q) : ℝ) : ℂ) *
    ∑ r₁ ∈ (dyadicIoc R).filter (fun r₁ : ℕ => Nat.Coprime r₁ a.natAbs),
      ∑ r₂ ∈ (dyadicIoc R).filter (fun r₂ : ℕ =>
          Nat.Coprime r₂ a.natAbs ∧ Nat.Coprime r₁ r₂ ∧ Nat.Coprime r₂ q),
        (lam q r₁ * starRingEnd ℂ (lam q r₂)) *
        ∑ n₁ ∈ (dyadicIoc N).filter (fun n₁ : ℕ => Nat.Coprime n₁ (q * r₁)),
          ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ : ℕ =>
              Nat.Coprime n₂ (q * r₂) ∧ Nat.Coprime n₁ n₂ ∧
              (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ Δ ≤ |(n₁ : ℝ) - (n₂ : ℝ)|),
            α n₁ * starRingEnd ℂ (α n₂) *
            ∑ m ∈ (Finset.Icc 1 (⌊3 * M⌋₊ + 1)).filter
                (fun m : ℕ => ((q * r₁ : ℕ) : ℤ) ∣ ((m * n₁ : ℕ) : ℤ) - a ∧
                          ((q * r₂ : ℕ) : ℤ) ∣ ((m * n₂ : ℕ) : ℤ) - a),
              SwitchSqrt.bumpC ((m : ℝ) / M)


noncomputable def h5Dispersion3_dispersionS3MainGood (a : ℤ) (Q R M N Δ : ℝ)
    (lam : ℕ → ℕ → ℂ) (α : ℕ → ℂ) : ℂ :=
  ((M : ℂ) * SwitchSqrt.bumpHat 0) *
    ∑ q ∈ (Finset.Icc 1 (⌊3 * Q⌋₊ + 1)).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
      ((SwitchSqrt.bumpFun ((q : ℝ) / Q) : ℝ) : ℂ) *
      ∑ r₁ ∈ (dyadicIoc R).filter (fun r₁ : ℕ => Nat.Coprime r₁ a.natAbs),
        ∑ r₂ ∈ (dyadicIoc R).filter (fun r₂ : ℕ =>
            Nat.Coprime r₂ a.natAbs ∧ Nat.Coprime r₁ r₂ ∧ Nat.Coprime r₂ q),
          (lam q r₁ * starRingEnd ℂ (lam q r₂) / ((q * r₁ * r₂ : ℕ) : ℂ)) *
          ∑ n₁ ∈ (dyadicIoc N).filter (fun n₁ : ℕ => Nat.Coprime n₁ (q * r₁)),
            ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ : ℕ =>
                Nat.Coprime n₂ (q * r₂) ∧ Nat.Coprime n₁ n₂ ∧
                (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ Δ ≤ |(n₁ : ℝ) - (n₂ : ℝ)|),
              α n₁ * starRingEnd ℂ (α n₂)



private lemma sum_rect_tau_prod_le {a : ℤ} {x M N : ℝ} (hx : 16 ≤ x) (hM : 1 ≤ M) (hN : 1 ≤ N)
    (hMx : M ≤ x) (hNx : N ≤ x) (hMN_a : 2 * (a.natAbs : ℝ) < M * N)
    (j₁ j₂ : ℕ) :
    (∑ m ∈ Finset.Icc 1 (⌊3 * M⌋₊ + 1), ∑ n ∈ dyadicIoc N,
      if ((m * n : ℕ) : ℤ) ≠ a then
        ((n.divisors.card : ℝ) ^ j₁) * (((((m * n : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ j₂)
      else 0) ≤
      16 * M * N * (8 * Real.log x) ^ (2 ^ (2 * j₁) + 2 ^ (4 * j₂) + 2) := by
  have hx0 : 0 < x := by linarith
  have hM_pos : 0 < M := by linarith
  have hN_pos : 0 < N := by linarith
  have hlogx_gt1 : 1 < Real.log x := by
    have h1 : Real.exp 1 < 16 := by have := Real.exp_one_lt_d9; linarith
    simpa using Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le h1 hx)
  let X_m : ℕ := ⌊3 * M⌋₊ + 1
  have hXm_le : (X_m : ℝ) ≤ 4 * M := by
    dsimp only [X_m]; push_cast
    have := Nat.floor_le (by positivity : 0 ≤ 3 * M)
    linarith
  have hflN1 : 1 ≤ ⌊2 * N⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hlogN := one_add_log_le_four_log hx hflN1 (by linarith [Nat.floor_le (by positivity : 0 ≤ 2 * N)])
  let X_b : ℕ := X_m * ⌊2 * N⌋₊
  let X_max : ℕ := X_b + a.natAbs
  have hXb_pos : 1 ≤ X_b := Nat.mul_pos (by omega) hflN1
  have hXmax1 : 1 ≤ X_max := by omega
  have hXmax_le : (X_max : ℝ) ≤ 9 * M * N := by
    have hXb_le : (X_b : ℝ) ≤ 8 * M * N := by
      dsimp only [X_b]; push_cast
      have h1 := Nat.floor_le (by positivity : 0 ≤ 2 * N)
      nlinarith only [hXm_le, h1, hM_pos, hN_pos]
    dsimp only [X_max]; push_cast; linarith only [hXb_le, hMN_a]
  have hlogXmax : Real.log (X_max : ℝ) + 1 ≤ 8 * Real.log x := by
    have hMN_x2 : M * N ≤ x ^ 2 := by nlinarith only [hMx, hNx, hM_pos, hN_pos]
    have hXmax_x2 : (X_max : ℝ) ≤ 9 * x ^ 2 := by linarith only [hXmax_le, hMN_x2]
    have h9 : Real.log 9 ≤ 3 := by
      have hlt : (9 : ℝ) < Real.exp 3 := by
        have := Real.exp_one_gt_d9
        have h3 : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
          rw [← Real.exp_add, ← Real.exp_add]; norm_num
        nlinarith
      simpa using (Real.log_lt_log (by norm_num) hlt).le
    calc Real.log (X_max : ℝ) + 1
        ≤ Real.log (9 * x ^ 2) + 1 := by linarith [Real.log_le_log (by exact_mod_cast hXmax1) hXmax_x2]
      _ = Real.log 9 + 2 * Real.log x + 1 := by rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; ring
      _ ≤ 8 * Real.log x := by linarith
  rw [← Finset.sum_product']
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 X_m ×ˢ dyadicIoc N)
    (fun mn => ((mn.2.divisors.card : ℝ) ^ j₁))
    (fun mn => if ((mn.1 * mn.2 : ℕ) : ℤ) ≠ a then
      (((((mn.1 * mn.2 : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ j₂) else 0)
  have hlhs_eq : (∑ mn ∈ Finset.Icc 1 X_m ×ˢ dyadicIoc N,
      if ((mn.1 * mn.2 : ℕ) : ℤ) ≠ a then
        ((mn.2.divisors.card : ℝ) ^ j₁) * (((((mn.1 * mn.2 : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ j₂)
      else 0) =
      ∑ mn ∈ Finset.Icc 1 X_m ×ˢ dyadicIoc N,
        ((mn.2.divisors.card : ℝ) ^ j₁) *
        (if ((mn.1 * mn.2 : ℕ) : ℤ) ≠ a then
          (((((mn.1 * mn.2 : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ j₂) else 0) := by
    apply Finset.sum_congr rfl; intro mn _; split_ifs <;> ring
  rw [hlhs_eq]
  have h1 : (∑ mn ∈ Finset.Icc 1 X_m ×ˢ dyadicIoc N, ((mn.2.divisors.card : ℝ) ^ j₁) ^ 2) ≤
      8 * M * N * (8 * Real.log x) ^ (2 ^ (2 * j₁)) := by
    rw [Finset.sum_product]
    simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    have hn_bd : (∑ n ∈ dyadicIoc N, ((n.divisors.card : ℝ) ^ j₁) ^ 2) ≤
        2 * N * (8 * Real.log x) ^ (2 ^ (2 * j₁)) := by
      have hsq : ∀ n : ℕ, ((n.divisors.card : ℝ) ^ j₁) ^ 2 = (n.divisors.card : ℝ) ^ (2 * j₁) := by
        intro n; rw [← pow_mul, mul_comm j₁ 2]
      simp_rw [hsq]
      calc (∑ n ∈ dyadicIoc N, (n.divisors.card : ℝ) ^ (2 * j₁))
          ≤ ∑ n ∈ Finset.Icc 1 ⌊2 * N⌋₊, (n.divisors.card : ℝ) ^ (2 * j₁) :=
            Finset.sum_le_sum_of_subset_of_nonneg (dyadicIoc_subset_Icc hN) (fun _ _ _ => by positivity)
        _ ≤ (⌊2 * N⌋₊ : ℝ) * (Real.log (⌊2 * N⌋₊ : ℝ) + 1) ^ (2 ^ (2 * j₁)) :=
            sum_divisors_pow_le_log (2 * j₁) hflN1
        _ ≤ (2 * N) * (8 * Real.log x) ^ (2 ^ (2 * j₁)) :=
            mul_le_mul (Nat.floor_le (by positivity))
              (pow_le_pow_left₀ (by have := Real.log_nonneg (by exact_mod_cast hflN1 : (1 : ℝ) ≤ (⌊2 * N⌋₊ : ℝ)); linarith)
                (by linarith) _) (by positivity) (by positivity)
    exact (mul_le_mul hXm_le hn_bd (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans_eq (by ring)
  have h2 : (∑ mn ∈ Finset.Icc 1 X_m ×ˢ dyadicIoc N,
      (if ((mn.1 * mn.2 : ℕ) : ℤ) ≠ a then
        (((((mn.1 * mn.2 : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ j₂) else 0) ^ 2) ≤
      18 * M * N * (8 * Real.log x) ^ (2 ^ (4 * j₂) + 2) := by
    rw [Finset.sum_product]
    have hsq_in : (∑ m ∈ Finset.Icc 1 X_m, ∑ n ∈ dyadicIoc N,
        (if ((m * n : ℕ) : ℤ) ≠ a then
          (((((m * n : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ j₂) else 0) ^ 2) =
        ∑ m ∈ Finset.Icc 1 X_m, ∑ n ∈ dyadicIoc N,
          if ((m * n : ℕ) : ℤ) ≠ a then
            (((((m * n : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ (2 * j₂)) else 0 := by
      apply Finset.sum_congr rfl; intro m _
      apply Finset.sum_congr rfl; intro n _
      split_ifs
      · rw [← pow_mul, mul_comm j₂ 2]
      · simp
    rw [hsq_in]
    have hmn_le : ∀ m ∈ Finset.Icc 1 X_m, ∀ n ∈ dyadicIoc N, 1 ≤ m * n ∧ m * n ≤ X_b := by
      intro m hm n hn
      have hmI := Finset.mem_Icc.mp hm
      have hnI := Finset.mem_Icc.mp (dyadicIoc_subset_Icc hN hn)
      exact ⟨Nat.mul_pos hmI.1 hnI.1, Nat.mul_le_mul hmI.2 hnI.2⟩
    have hrect := sum_shift_divisors_rect_le (a := a) hXmax1 le_rfl hmn_le (2 * j₂)
    rw [show 2 * (2 * j₂) = 4 * j₂ by omega] at hrect
    refine hrect.trans ?_
    have hlog_nn : 0 ≤ Real.log (X_max : ℝ) + 1 := by
      have := Real.log_nonneg (by exact_mod_cast hXmax1 : (1 : ℝ) ≤ (X_max : ℝ)); linarith
    exact mul_le_mul (by linarith : 2 * (X_max : ℝ) ≤ 18 * M * N)
      (pow_le_pow_left₀ hlog_nn hlogXmax _) (by positivity) (by positivity)
  have hsq_tot : (∑ mn ∈ Finset.Icc 1 X_m ×ˢ dyadicIoc N,
      ((mn.2.divisors.card : ℝ) ^ j₁) *
      (if ((mn.1 * mn.2 : ℕ) : ℤ) ≠ a then
        (((((mn.1 * mn.2 : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ j₂) else 0)) ^ 2 ≤
      (16 * M * N * (8 * Real.log x) ^ (2 ^ (2 * j₁) + 2 ^ (4 * j₂) + 2)) ^ 2 := by
    have hp := hcs.trans (mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
    have hexp_le : 2 ^ (2 * j₁) + (2 ^ (4 * j₂) + 2) ≤ 2 * (2 ^ (2 * j₁) + 2 ^ (4 * j₂) + 2) := by
      have h : (2 ^ (2 * j₁) + (2 ^ (4 * j₂) + 2)) + (2 ^ (2 * j₁) + (2 ^ (4 * j₂) + 2)) =
          2 * (2 ^ (2 * j₁) + 2 ^ (4 * j₂) + 2) := by ring
      exact (Nat.le_add_right _ _).trans_eq h
    calc _ ≤ (8 * M * N * (8 * Real.log x) ^ (2 ^ (2 * j₁))) *
            (18 * M * N * (8 * Real.log x) ^ (2 ^ (4 * j₂) + 2)) := hp
      _ = 144 * (M * N) ^ 2 * (8 * Real.log x) ^ (2 ^ (2 * j₁) + (2 ^ (4 * j₂) + 2)) := by
          rw [pow_add]; ring
      _ ≤ 256 * (M * N) ^ 2 * (8 * Real.log x) ^ (2 * (2 ^ (2 * j₁) + 2 ^ (4 * j₂) + 2)) := by
          have hpow := pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ 8 * Real.log x) hexp_le
          have hnn : 0 ≤ (M * N) ^ 2 * (8 * Real.log x) ^ (2 * (2 ^ (2 * j₁) + 2 ^ (4 * j₂) + 2)) := by positivity
          have hmul := mul_le_mul_of_nonneg_left hpow (sq_nonneg (M * N))
          linarith only [hmul, hnn]
      _ = (16 * M * N * (8 * Real.log x) ^ (2 ^ (2 * j₁) + 2 ^ (4 * j₂) + 2)) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, ← pow_mul, mul_comm _ 2]; ring
  exact le_of_sq_le_sq hsq_tot (by positivity)

lemma h5Dispersion3_sum_swap_6 {α₁ α₂ α₃ α₄ α₅ α₆ : Type*}
    (s₁ : Finset α₁) (s₂ : Finset α₂) (s₃ : Finset α₃)
    (s₄ : Finset α₄) (s₅ : Finset α₅) (s₆ : Finset α₆)
    (f : α₁ → α₂ → α₃ → α₄ → α₅ → α₆ → ℝ) :
    (∑ a ∈ s₁, ∑ b ∈ s₂, ∑ c ∈ s₃, ∑ d ∈ s₄, ∑ e ∈ s₅, ∑ g ∈ s₆, f a b c d e g) =
    ∑ g ∈ s₆, ∑ d ∈ s₄, ∑ e ∈ s₅, ∑ a ∈ s₁, ∑ b ∈ s₂, ∑ c ∈ s₃, f a b c d e g := by
  have h1 : ∀ a b c, (∑ d ∈ s₄, ∑ e ∈ s₅, ∑ g ∈ s₆, f a b c d e g) =
      ∑ g ∈ s₆, ∑ d ∈ s₄, ∑ e ∈ s₅, f a b c d e g := fun a b c => by
    have ha : ∀ d, (∑ e ∈ s₅, ∑ g ∈ s₆, f a b c d e g) = ∑ g ∈ s₆, ∑ e ∈ s₅, f a b c d e g :=
      fun _ => Finset.sum_comm
    simp_rw [ha]; exact Finset.sum_comm
  simp_rw [h1]
  have h2 : ∀ a b, (∑ c ∈ s₃, ∑ g ∈ s₆, ∑ d ∈ s₄, ∑ e ∈ s₅, f a b c d e g) =
      ∑ g ∈ s₆, ∑ d ∈ s₄, ∑ e ∈ s₅, ∑ c ∈ s₃, f a b c d e g := fun a b => by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro g _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro d _
    exact Finset.sum_comm
  simp_rw [h2]
  have h3 : ∀ a, (∑ b ∈ s₂, ∑ g ∈ s₆, ∑ d ∈ s₄, ∑ e ∈ s₅, ∑ c ∈ s₃, f a b c d e g) =
      ∑ g ∈ s₆, ∑ d ∈ s₄, ∑ e ∈ s₅, ∑ b ∈ s₂, ∑ c ∈ s₃, f a b c d e g := fun a => by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro g _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro d _
    rw [Finset.sum_comm]
  simp_rw [h3]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro g _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro d _
  exact Finset.sum_comm


private noncomputable def d3TruncF (a : ℤ) (kB : ℕ) (L Q M : ℝ) (q r₁ r₂ n₁ n₂ m : ℕ) : ℝ :=
  if M / 2 < (m : ℝ) ∧ Q / 2 < (q : ℝ) ∧ (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧
      ((q * r₁ : ℕ) : ℤ) ∣ ((m * n₁ : ℕ) : ℤ) - a ∧ ((q * r₂ : ℕ) : ℤ) ∣ ((m * n₂ : ℕ) : ℤ) - a
  then (2 / L) *
    (((n₁.divisors.card : ℝ) ^ (2 * kB)) * (((((m * n₁ : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ (2 * kB + 1))) *
    (((n₂.divisors.card : ℝ) ^ (2 * kB)) * (((((m * n₂ : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ (2 * kB + 1)))
  else 0

private lemma d3TruncF_nonneg {a : ℤ} {kB : ℕ} {L Q M : ℝ} (hL : 0 < L)
    (q r₁ r₂ n₁ n₂ m : ℕ) : 0 ≤ d3TruncF a kB L Q M q r₁ r₂ n₁ n₂ m := by
  unfold d3TruncF; split_ifs <;> positivity


private lemma d3_trunc_push
    {a : ℤ} {B₀ L : ℝ} (hB₀ : 1 ≤ B₀) (hL : 0 < L) {kB : ℕ} (hkB : kB = ⌈B₀⌉₊)
    {Q R M N : ℝ} (hQ : (1 : ℝ) / 2 ≤ Q) (hN : 1 ≤ N) (hM : 1 ≤ M)
    (hMN_a : 2 * (a.natAbs : ℝ) < M * N)
    {lam : ℕ → ℕ → ℂ} {α : ℕ → ℂ}
    (hlam : LamDivisorBounded B₀ lam) (hα : DivisorBounded B₀ α)
    (Δ : ℝ) :
    ‖∑ q ∈ (Finset.Icc 1 (⌊3 * Q⌋₊ + 1)).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
      ((SwitchSqrt.bumpFun ((q : ℝ) / Q) : ℝ) : ℂ) *
      ∑ r₁ ∈ (dyadicIoc R).filter (fun r₁ : ℕ => Nat.Coprime r₁ a.natAbs),
        ∑ r₂ ∈ (dyadicIoc R).filter (fun r₂ : ℕ => Nat.Coprime r₂ a.natAbs),
          (lam q r₁ * starRingEnd ℂ (lam q r₂)) *
          ∑ n₁ ∈ (dyadicIoc N).filter (fun n₁ : ℕ => Nat.Coprime n₁ (q * r₁)),
            ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ : ℕ =>
                Nat.Coprime n₂ (q * r₂) ∧ (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ ¬ dispersion3Good q r₁ r₂ n₁ n₂ Δ),
              α n₁ * starRingEnd ℂ (α n₂) *
              ∑ m ∈ (Finset.Icc 1 (⌊3 * M⌋₊ + 1)).filter (fun m : ℕ =>
                  ((q * r₁ : ℕ) : ℤ) ∣ ((m * n₁ : ℕ) : ℤ) - a ∧
                  ((q * r₂ : ℕ) : ℤ) ∣ ((m * n₂ : ℕ) : ℤ) - a ∧
                  ¬ dispersion3Trunc a L lam α q r₁ r₂ n₁ n₂ m),
                SwitchSqrt.bumpC ((m : ℝ) / M)‖ ≤
      ∑ q ∈ (Finset.Icc 1 (⌊3 * Q⌋₊ + 1)).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
        ∑ r₁ ∈ (dyadicIoc R).filter (fun r₁ : ℕ => Nat.Coprime r₁ a.natAbs),
          ∑ r₂ ∈ (dyadicIoc R).filter (fun r₂ : ℕ => Nat.Coprime r₂ a.natAbs),
            ∑ n₁ ∈ dyadicIoc N, ∑ n₂ ∈ dyadicIoc N,
              ∑ m ∈ Finset.Icc 1 (⌊3 * M⌋₊ + 1), d3TruncF a kB L Q M q r₁ r₂ n₁ n₂ m := by
  have hQ_pos : 0 < Q := by linarith
  have hM_pos : 0 < M := by linarith
  have hN_pos : 0 < N := by linarith
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q hq => ?_)
  have hq1 : 1 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
  by_cases hbq : SwitchSqrt.bumpFun ((q : ℝ) / Q) = 0
  · rw [hbq, Complex.ofReal_zero, zero_mul, norm_zero]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => d3TruncF_nonneg hL ..
  · have hqlo : Q / 2 < (q : ℝ) := (bumpFun_ne_zero_bounds hQ_pos hbq).1
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (SwitchSqrt.bumpFun_nonneg _)]
    refine (mul_le_of_le_one_left (norm_nonneg _) (SwitchSqrt.bumpFun_le_one _)).trans ?_
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r₁ hr₁ => ?_)
    have hr₁1 : 1 ≤ r₁ := (Finset.mem_Icc.mp (dyadicIoc_subset_Icc_nonneg R (Finset.mem_filter.mp hr₁).1)).1
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r₂ hr₂ => ?_)
    have hr₂1 : 1 ≤ r₂ := (Finset.mem_Icc.mp (dyadicIoc_subset_Icc_nonneg R (Finset.mem_filter.mp hr₂).1)).1
    rw [norm_mul, norm_mul, starRingEnd_apply, norm_star]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans ?_
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun n₁ hn₁ => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => d3TruncF_nonneg hL ..)
    have hn1_mem : n₁ ∈ dyadicIoc N := (Finset.mem_filter.mp hn₁).1
    have hn1_1 : 1 ≤ n₁ := (Finset.mem_Icc.mp (dyadicIoc_subset_Icc hN hn1_mem)).1
    have hn1_gt : N < (n₁ : ℝ) := by
      have hgt : ⌊N⌋₊ < n₁ := (Finset.mem_Ioc.mp hn1_mem).1
      have h1 : (⌊N⌋₊ : ℝ) + 1 ≤ (n₁ : ℝ) := by exact_mod_cast hgt
      linarith [Nat.lt_floor_add_one N]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans ?_
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun n₂ hn₂ => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
        Finset.sum_nonneg fun _ _ => d3TruncF_nonneg hL ..)
    have hn2_mem : n₂ ∈ dyadicIoc N := (Finset.mem_filter.mp hn₂).1
    have hdiff_q : (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) := (Finset.mem_filter.mp hn₂).2.2.1
    have hn2_1 : 1 ≤ n₂ := (Finset.mem_Icc.mp (dyadicIoc_subset_Icc hN hn2_mem)).1
    have hn2_gt : N < (n₂ : ℝ) := by
      have hgt : ⌊N⌋₊ < n₂ := (Finset.mem_Ioc.mp hn2_mem).1
      have h1 : (⌊N⌋₊ : ℝ) + 1 ≤ (n₂ : ℝ) := by exact_mod_cast hgt
      linarith [Nat.lt_floor_add_one N]
    rw [norm_mul, norm_mul, starRingEnd_apply, norm_star]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine (Finset.sum_le_sum fun m hm => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => d3TruncF_nonneg hL ..)
    obtain ⟨_, hdvd1, hdvd2, hnt⟩ := Finset.mem_filter.mp hm
    by_cases hbm : SwitchSqrt.bumpC ((m : ℝ) / M) = 0
    · rw [hbm, norm_zero, mul_zero, mul_zero]; exact d3TruncF_nonneg hL ..
    · have hmlo : M / 2 < (m : ℝ) := (bumpC_ne_zero_bounds hM_pos hbm).1
      have hb1_pos : 1 ≤ (((m * n₁ : ℕ) : ℤ) - a).natAbs := by
        have hne : ((m * n₁ : ℕ) : ℤ) ≠ a := by
          intro heq
          have h1 : ((m * n₁ : ℕ) : ℝ) = (a : ℝ) := by exact_mod_cast heq
          have h2 : (a : ℝ) ≤ (a.natAbs : ℝ) := by simpa [Int.cast_abs] using le_abs_self (a : ℝ)
          have h3 : M * N / 2 < (m : ℝ) * (n₁ : ℝ) := by nlinarith only [hmlo, hn1_gt, hM_pos, hN_pos]
          push_cast at h1; linarith only [h1, h2, h3, hMN_a]
        have h0 : (((m * n₁ : ℕ) : ℤ) - a).natAbs ≠ 0 := fun hz => hne (sub_eq_zero.mp (Int.natAbs_eq_zero.mp hz))
        omega
      have hb2_pos : 1 ≤ (((m * n₂ : ℕ) : ℤ) - a).natAbs := by
        have hne : ((m * n₂ : ℕ) : ℤ) ≠ a := by
          intro heq
          have h1 : ((m * n₂ : ℕ) : ℝ) = (a : ℝ) := by exact_mod_cast heq
          have h2 : (a : ℝ) ≤ (a.natAbs : ℝ) := by simpa [Int.cast_abs] using le_abs_self (a : ℝ)
          have h3 : M * N / 2 < (m : ℝ) * (n₂ : ℝ) := by nlinarith only [hmlo, hn2_gt, hM_pos, hN_pos]
          push_cast at h1; linarith only [h1, h2, h3, hMN_a]
        have h0 : (((m * n₂ : ℕ) : ℤ) - a).natAbs ≠ 0 := fun hz => hne (sub_eq_zero.mp (Int.natAbs_eq_zero.mp hz))
        omega
      have hbm_le1 : ‖SwitchSqrt.bumpC ((m : ℝ) / M)‖ ≤ 1 := by
        simp only [SwitchSqrt.bumpC, Complex.norm_real, Real.norm_of_nonneg (SwitchSqrt.bumpFun_nonneg _)]
        exact SwitchSqrt.bumpFun_le_one _
      have hcond : M / 2 < (m : ℝ) ∧ Q / 2 < (q : ℝ) ∧ (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧
          ((q * r₁ : ℕ) : ℤ) ∣ ((m * n₁ : ℕ) : ℤ) - a ∧ ((q * r₂ : ℕ) : ℤ) ∣ ((m * n₂ : ℕ) : ℤ) - a :=
        ⟨hmlo, hqlo, hdiff_q, hdvd1, hdvd2⟩
      unfold d3TruncF
      rw [ite_eq_left hcond]
      let b₁ : ℕ := (((m * n₁ : ℕ) : ℤ) - a).natAbs
      let b₂ : ℕ := (((m * n₂ : ℕ) : ℤ) - a).natAbs
      have hτ1_ge1 : (1 : ℝ) ≤ (b₁.divisors.card : ℝ) := by exact_mod_cast divisors_card_pos_of_pos hb1_pos
      have hτ2_ge1 : (1 : ℝ) ≤ (b₂.divisors.card : ℝ) := by exact_mod_cast divisors_card_pos_of_pos hb2_pos
      have hτn1_ge1 : (1 : ℝ) ≤ (n₁.divisors.card : ℝ) := by exact_mod_cast divisors_card_pos_of_pos hn1_1
      have hτn2_ge1 : (1 : ℝ) ≤ (n₂.divisors.card : ℝ) := by exact_mod_cast divisors_card_pos_of_pos hn2_1
      have hα1 : ‖α n₁‖ ≤ (n₁.divisors.card : ℝ) ^ kB :=
        (hα n₁ hn1_1).trans (by rw [hkB]; exact divisors_rpow_le_pow_ceil hn1_1 (by linarith))
      have hα2 : ‖α n₂‖ ≤ (n₂.divisors.card : ℝ) ^ kB :=
        (hα n₂ hn2_1).trans (by rw [hkB]; exact divisors_rpow_le_pow_ceil hn2_1 (by linarith))
      have hqr1_dvd : q * r₁ ∣ b₁ := Int.natCast_dvd.mp hdvd1
      have hqr2_dvd : q * r₂ ∣ b₂ := Int.natCast_dvd.mp hdvd2
      have hl1 : ‖lam q r₁‖ ≤ (b₁.divisors.card : ℝ) ^ kB := by
        have h1 : ‖lam q r₁‖ ≤ ((q * r₁).divisors.card : ℝ) ^ kB :=
          (hlam q r₁ hq1 hr₁1).trans (by rw [hkB]; exact divisors_rpow_le_pow_ceil (Nat.mul_pos hq1 hr₁1) (by linarith))
        have hdiv : (q * r₁).divisors.card ≤ b₁.divisors.card :=
          Finset.card_le_card (Nat.divisors_subset_of_dvd (by omega) hqr1_dvd)
        exact h1.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hdiv) kB)
      have hl2 : ‖lam q r₂‖ ≤ (b₂.divisors.card : ℝ) ^ kB := by
        have h1 : ‖lam q r₂‖ ≤ ((q * r₂).divisors.card : ℝ) ^ kB :=
          (hlam q r₂ hq1 hr₂1).trans (by rw [hkB]; exact divisors_rpow_le_pow_ceil (Nat.mul_pos hq1 hr₂1) (by linarith))
        have hdiv : (q * r₂).divisors.card ≤ b₂.divisors.card :=
          Finset.card_le_card (Nat.divisors_subset_of_dvd (by omega) hqr2_dvd)
        exact h1.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hdiv) kB)
      let P_coef : ℝ := ‖α n₁‖ * ‖α n₂‖ * ‖lam q r₁‖ * ‖lam q r₂‖
      have hP_nn : 0 ≤ P_coef := by positivity
      have hP_le : P_coef ≤
          ((n₁.divisors.card : ℝ) ^ kB * (b₁.divisors.card : ℝ) ^ kB) *
          ((n₂.divisors.card : ℝ) ^ kB * (b₂.divisors.card : ℝ) ^ kB) := by
        have h1 := mul_le_mul hα1 hl1 (norm_nonneg _) (by positivity)
        have h2 := mul_le_mul hα2 hl2 (norm_nonneg _) (by positivity)
        have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
        refine (le_of_eq (by dsimp only [P_coef]; ring)).trans h3
      have hbig : L ≤ P_coef + (b₁.divisors.card : ℝ) * (b₂.divisors.card : ℝ) := by
        dsimp only [dispersion3Trunc] at hnt
        rw [not_and_or, not_le, not_le] at hnt
        rcases hnt with h1 | h2
        · have hnn : 0 ≤ (b₁.divisors.card : ℝ) * (b₂.divisors.card : ℝ) := by positivity
          linarith only [h1, hnn]
        · linarith only [h2, hP_nn]
      have h1_le : 1 ≤ (P_coef + (b₁.divisors.card : ℝ) * (b₂.divisors.card : ℝ)) / L :=
        (one_le_div hL).mpr hbig
      have hA_ge1 : (1 : ℝ) ≤ ((n₁.divisors.card : ℝ) ^ kB * (b₁.divisors.card : ℝ) ^ kB) *
          ((n₂.divisors.card : ℝ) ^ kB * (b₂.divisors.card : ℝ) ^ kB) :=
        one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hτn1_ge1) (one_le_pow₀ hτ1_ge1))
          (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hτn2_ge1) (one_le_pow₀ hτ2_ge1))
      have hB_ge1 : (1 : ℝ) ≤ (b₁.divisors.card : ℝ) * (b₂.divisors.card : ℝ) := by nlinarith only [hτ1_ge1, hτ2_ge1]
      have hprod_ge : P_coef + (b₁.divisors.card : ℝ) * (b₂.divisors.card : ℝ) ≤
          2 * (((n₁.divisors.card : ℝ) ^ kB * (b₁.divisors.card : ℝ) ^ kB) *
            ((n₂.divisors.card : ℝ) ^ kB * (b₂.divisors.card : ℝ) ^ kB)) *
            ((b₁.divisors.card : ℝ) * (b₂.divisors.card : ℝ)) := by
        set U := ((n₁.divisors.card : ℝ) ^ kB * (b₁.divisors.card : ℝ) ^ kB) *
          ((n₂.divisors.card : ℝ) ^ kB * (b₂.divisors.card : ℝ) ^ kB)
        set V := (b₁.divisors.card : ℝ) * (b₂.divisors.card : ℝ)
        nlinarith only [hP_le, hA_ge1, hB_ge1]
      calc ‖lam q r₁‖ * ‖lam q r₂‖ * (‖α n₁‖ * ‖α n₂‖ * ‖SwitchSqrt.bumpC ((m : ℝ) / M)‖)
          ≤ P_coef * 1 := by
            have hle := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hbm_le1 (mul_nonneg (norm_nonneg (α n₁)) (norm_nonneg (α n₂))))
              (mul_nonneg (norm_nonneg (lam q r₁)) (norm_nonneg (lam q r₂)))
            refine hle.trans_eq ?_; dsimp only [P_coef]; ring
        _ ≤ P_coef * ((P_coef + (b₁.divisors.card : ℝ) * (b₂.divisors.card : ℝ)) / L) :=
            mul_le_mul_of_nonneg_left h1_le hP_nn
        _ ≤ (((n₁.divisors.card : ℝ) ^ kB * (b₁.divisors.card : ℝ) ^ kB) *
              ((n₂.divisors.card : ℝ) ^ kB * (b₂.divisors.card : ℝ) ^ kB)) *
            ((2 * (((n₁.divisors.card : ℝ) ^ kB * (b₁.divisors.card : ℝ) ^ kB) *
                ((n₂.divisors.card : ℝ) ^ kB * (b₂.divisors.card : ℝ) ^ kB)) *
              ((b₁.divisors.card : ℝ) * (b₂.divisors.card : ℝ))) / L) :=
            mul_le_mul hP_le (div_le_div_of_nonneg_right hprod_ge hL.le) (by positivity) (by positivity)
        _ = (2 / L) *
              (((n₁.divisors.card : ℝ) ^ (2 * kB)) * ((b₁.divisors.card : ℝ) ^ (2 * kB + 1))) *
              (((n₂.divisors.card : ℝ) ^ (2 * kB)) * ((b₂.divisors.card : ℝ) ^ (2 * kB + 1))) := by
            rw [two_mul kB, pow_succ, pow_succ, pow_add, pow_add, pow_add, pow_add]; ring


private lemma d3_trunc_collapse
    {a : ℤ} {kB : ℕ} {L Q R M N : ℝ} (hL : 0 < L) (hN : 1 ≤ N) (hM : 1 ≤ M)
    (hMN_a : 2 * (a.natAbs : ℝ) < M * N)
    {m n₁ n₂ q : ℕ} (hn₁ : n₁ ∈ dyadicIoc N) (hn₂ : n₂ ∈ dyadicIoc N) :
    (∑ r₁ ∈ (dyadicIoc R).filter (fun r : ℕ => Nat.Coprime r a.natAbs),
      ∑ r₂ ∈ (dyadicIoc R).filter (fun r : ℕ => Nat.Coprime r a.natAbs),
        d3TruncF a kB L Q M q r₁ r₂ n₁ n₂ m) ≤
      (1 / L) *
        (if M / 2 < (m : ℝ) ∧ Q / 2 < (q : ℝ) ∧ (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧
            (q : ℤ) ∣ ((m * n₁ : ℕ) : ℤ) - a ∧ (q : ℤ) ∣ ((m * n₂ : ℕ) : ℤ) - a
         then ((n₁.divisors.card : ℝ) ^ (4 * kB)) * (((((m * n₁ : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ (4 * kB + 4)) +
              ((n₂.divisors.card : ℝ) ^ (4 * kB)) * (((((m * n₂ : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ (4 * kB + 4))
         else 0) := by
  have hM_pos : 0 < M := by linarith
  have hN_pos : 0 < N := by linarith
  let Rset := (dyadicIoc R).filter (fun r : ℕ => Nat.Coprime r a.natAbs)
  by_cases hcond : M / 2 < (m : ℝ) ∧ Q / 2 < (q : ℝ) ∧ (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧
      (q : ℤ) ∣ ((m * n₁ : ℕ) : ℤ) - a ∧ (q : ℤ) ∣ ((m * n₂ : ℕ) : ℤ) - a
  · rw [ite_eq_left hcond]
    have hn1_gt : N < (n₁ : ℝ) := by
      have hgt : ⌊N⌋₊ < n₁ := (Finset.mem_Ioc.mp hn₁).1
      have h1 : (⌊N⌋₊ : ℝ) + 1 ≤ (n₁ : ℝ) := by exact_mod_cast hgt
      linarith [Nat.lt_floor_add_one N]
    have hn2_gt : N < (n₂ : ℝ) := by
      have hgt : ⌊N⌋₊ < n₂ := (Finset.mem_Ioc.mp hn₂).1
      have h1 : (⌊N⌋₊ : ℝ) + 1 ≤ (n₂ : ℝ) := by exact_mod_cast hgt
      linarith [Nat.lt_floor_add_one N]
    let b₁ : ℕ := (((m * n₁ : ℕ) : ℤ) - a).natAbs
    let b₂ : ℕ := (((m * n₂ : ℕ) : ℤ) - a).natAbs
    have hb1_ne : b₁ ≠ 0 := by
      dsimp only [b₁]; intro hz
      have heq : ((m * n₁ : ℕ) : ℤ) = a := sub_eq_zero.mp (Int.natAbs_eq_zero.mp hz)
      have h1 : ((m * n₁ : ℕ) : ℝ) = (a : ℝ) := by exact_mod_cast heq
      have h2 : (a : ℝ) ≤ (a.natAbs : ℝ) := by simpa [Int.cast_abs] using le_abs_self (a : ℝ)
      have h3 : M * N / 2 < (m : ℝ) * (n₁ : ℝ) := by nlinarith only [hcond.1, hn1_gt, hM_pos, hN_pos]
      push_cast at h1; linarith only [h1, h2, h3, hMN_a]
    have hb2_ne : b₂ ≠ 0 := by
      dsimp only [b₂]; intro hz
      have heq : ((m * n₂ : ℕ) : ℤ) = a := sub_eq_zero.mp (Int.natAbs_eq_zero.mp hz)
      have h1 : ((m * n₂ : ℕ) : ℝ) = (a : ℝ) := by exact_mod_cast heq
      have h2 : (a : ℝ) ≤ (a.natAbs : ℝ) := by simpa [Int.cast_abs] using le_abs_self (a : ℝ)
      have h3 : M * N / 2 < (m : ℝ) * (n₂ : ℝ) := by nlinarith only [hcond.1, hn2_gt, hM_pos, hN_pos]
      push_cast at h1; linarith only [h1, h2, h3, hMN_a]
    set W : ℝ := (2 / L) *
      (((n₁.divisors.card : ℝ) ^ (2 * kB)) * ((b₁.divisors.card : ℝ) ^ (2 * kB + 1))) *
      (((n₂.divisors.card : ℝ) ^ (2 * kB)) * ((b₂.divisors.card : ℝ) ^ (2 * kB + 1)))
    have hW_nn : 0 ≤ W := by positivity
    have hsub1 : Rset.filter (fun r₁ : ℕ => r₁ ∣ b₁) ⊆ b₁.divisors := fun r₁ hr₁ =>
      Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hr₁).2, hb1_ne⟩
    have hsub2 : Rset.filter (fun r₂ : ℕ => r₂ ∣ b₂) ⊆ b₂.divisors := fun r₂ hr₂ =>
      Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hr₂).2, hb2_ne⟩
    have hsum_r12 : (∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset, d3TruncF a kB L Q M q r₁ r₂ n₁ n₂ m) ≤
        (b₁.divisors.card : ℝ) * (b₂.divisors.card : ℝ) * W := by
      calc (∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset, d3TruncF a kB L Q M q r₁ r₂ n₁ n₂ m)
          ≤ ∑ r₁ ∈ Rset.filter (fun r₁ : ℕ => r₁ ∣ b₁), ∑ r₂ ∈ Rset.filter (fun r₂ : ℕ => r₂ ∣ b₂), W := by
            conv_rhs => rw [Finset.sum_filter]
            apply Finset.sum_le_sum; intro r₁ _
            by_cases hr1b : r₁ ∣ b₁
            · rw [ite_eq_left hr1b]
              conv_rhs => rw [Finset.sum_filter]
              apply Finset.sum_le_sum; intro r₂ _
              unfold d3TruncF
              by_cases hF : M / 2 < (m : ℝ) ∧ Q / 2 < (q : ℝ) ∧ (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧
                  ((q * r₁ : ℕ) : ℤ) ∣ ((m * n₁ : ℕ) : ℤ) - a ∧ ((q * r₂ : ℕ) : ℤ) ∣ ((m * n₂ : ℕ) : ℤ) - a
              · have hr2b : r₂ ∣ b₂ := Int.natCast_dvd.mp ((Int.natCast_dvd_natCast.mpr (dvd_mul_left r₂ q)).trans hF.2.2.2.2)
                rw [ite_eq_left hF, ite_eq_left hr2b]
              · rw [ite_eq_right hF]
                by_cases hr2b : r₂ ∣ b₂
                · rw [ite_eq_left hr2b]; exact hW_nn
                · rw [ite_eq_right hr2b]
            · rw [ite_eq_right hr1b]
              have hz : (∑ r₂ ∈ Rset, d3TruncF a kB L Q M q r₁ r₂ n₁ n₂ m) = 0 := by
                apply Finset.sum_eq_zero; intro r₂ _
                unfold d3TruncF
                have hnf : ¬ (M / 2 < (m : ℝ) ∧ Q / 2 < (q : ℝ) ∧ (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧
                    ((q * r₁ : ℕ) : ℤ) ∣ ((m * n₁ : ℕ) : ℤ) - a ∧ ((q * r₂ : ℕ) : ℤ) ∣ ((m * n₂ : ℕ) : ℤ) - a) :=
                  fun h => hr1b (Int.natCast_dvd.mp ((Int.natCast_dvd_natCast.mpr (dvd_mul_left r₁ q)).trans h.2.2.2.1))
                rw [ite_eq_right hnf]
              rw [hz]
        _ ≤ ∑ _r₁ ∈ b₁.divisors, ∑ _r₂ ∈ b₂.divisors, W :=
            (Finset.sum_le_sum fun _ _ => Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun _ _ _ => hW_nn)).trans
              (Finset.sum_le_sum_of_subset_of_nonneg hsub1 (fun _ _ _ => Finset.sum_nonneg fun _ _ => hW_nn))
        _ = (b₁.divisors.card : ℝ) * (b₂.divisors.card : ℝ) * W := by
            simp only [Finset.sum_const, nsmul_eq_mul]; ring
    refine hsum_r12.trans ?_
    set u : ℝ := ((n₁.divisors.card : ℝ) ^ (2 * kB)) * ((b₁.divisors.card : ℝ) ^ (2 * kB + 2))
    set v : ℝ := ((n₂.divisors.card : ℝ) ^ (2 * kB)) * ((b₂.divisors.card : ℝ) ^ (2 * kB + 2))
    have ham : 2 * u * v ≤ u ^ 2 + v ^ 2 := by nlinarith only [sq_nonneg (u - v)]
    have hrew_l : (b₁.divisors.card : ℝ) * (b₂.divisors.card : ℝ) * W = (1 / L) * (2 * u * v) := by
      dsimp only [W, u, v]
      rw [show 2 * kB + 2 = (2 * kB + 1) + 1 by omega, pow_succ, pow_succ]; ring
    have hrew_r : u ^ 2 + v ^ 2 =
        ((n₁.divisors.card : ℝ) ^ (4 * kB)) * ((b₁.divisors.card : ℝ) ^ (4 * kB + 4)) +
        ((n₂.divisors.card : ℝ) ^ (4 * kB)) * ((b₂.divisors.card : ℝ) ^ (4 * kB + 4)) := by
      dsimp only [u, v]
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
      congr 2 <;> congr 1 <;> omega
    rw [hrew_l, ← hrew_r]
    exact mul_le_mul_of_nonneg_left ham (by positivity)
  · rw [ite_eq_right hcond, mul_zero]
    have hz : (∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset, d3TruncF a kB L Q M q r₁ r₂ n₁ n₂ m) = 0 := by
      apply Finset.sum_eq_zero; intro r₁ _
      apply Finset.sum_eq_zero; intro r₂ _
      unfold d3TruncF
      have hnf : ¬ (M / 2 < (m : ℝ) ∧ Q / 2 < (q : ℝ) ∧ (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧
          ((q * r₁ : ℕ) : ℤ) ∣ ((m * n₁ : ℕ) : ℤ) - a ∧ ((q * r₂ : ℕ) : ℤ) ∣ ((m * n₂ : ℕ) : ℤ) - a) :=
        fun h => hcond ⟨h.1, h.2.1, h.2.2.1,
          (Int.natCast_dvd_natCast.mpr (dvd_mul_right q r₁)).trans h.2.2.2.1,
          (Int.natCast_dvd_natCast.mpr (dvd_mul_right q r₂)).trans h.2.2.2.2⟩
      rw [ite_eq_right hnf]
    rw [hz]



lemma h5Dispersion3_dispersion3_trunc_tail
    {a : ℤ} {B₀ L : ℝ} (hB₀ : 1 ≤ B₀) (hL : 0 < L) {kB E_tr : ℕ}
    (hkB : kB = ⌈B₀⌉₊)
    (hEtr : E_tr = 2 ^ (8 * kB) + 2 ^ (4 * (4 * kB + 5)) + 2)
    {x Q R M N : ℝ} (hx : 16 ≤ x) (hQ : (1 : ℝ) / 2 ≤ Q) (_hR : (1 : ℝ) / 2 ≤ R)
    (hN : 1 ≤ N) (hM : 1 ≤ M) (_hQx : Q ≤ x) (hNx : N ≤ x) (hMx : M ≤ x) (hQN : Q ≤ N)
    (hMN_a : 2 * (a.natAbs : ℝ) < M * N)
    {lam : ℕ → ℕ → ℂ} {α : ℕ → ℂ}
    (hlam : LamDivisorBounded B₀ lam) (hα : DivisorBounded B₀ α)
    (Δ : ℝ) :
    ‖∑ q ∈ (Finset.Icc 1 (⌊3 * Q⌋₊ + 1)).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
      ((SwitchSqrt.bumpFun ((q : ℝ) / Q) : ℝ) : ℂ) *
      ∑ r₁ ∈ (dyadicIoc R).filter (fun r₁ : ℕ => Nat.Coprime r₁ a.natAbs),
        ∑ r₂ ∈ (dyadicIoc R).filter (fun r₂ : ℕ => Nat.Coprime r₂ a.natAbs),
          (lam q r₁ * starRingEnd ℂ (lam q r₂)) *
          ∑ n₁ ∈ (dyadicIoc N).filter (fun n₁ : ℕ => Nat.Coprime n₁ (q * r₁)),
            ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ : ℕ =>
                Nat.Coprime n₂ (q * r₂) ∧ (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ ¬ dispersion3Good q r₁ r₂ n₁ n₂ Δ),
              α n₁ * starRingEnd ℂ (α n₂) *
              ∑ m ∈ (Finset.Icc 1 (⌊3 * M⌋₊ + 1)).filter (fun m : ℕ =>
                  ((q * r₁ : ℕ) : ℤ) ∣ ((m * n₁ : ℕ) : ℤ) - a ∧
                  ((q * r₂ : ℕ) : ℤ) ∣ ((m * n₂ : ℕ) : ℤ) - a ∧
                  ¬ dispersion3Trunc a L lam α q r₁ r₂ n₁ n₂ m),
                SwitchSqrt.bumpC ((m : ℝ) / M)‖ ≤
      (160 / L) * (M * N ^ 2 / Q) * (8 * Real.log x) ^ E_tr := by
  have hQ_pos : 0 < Q := by linarith
  have hM_pos : 0 < M := by linarith
  have hN_pos : 0 < N := by linarith
  let X_q : ℕ := ⌊3 * Q⌋₊ + 1
  let X_m : ℕ := ⌊3 * M⌋₊ + 1
  let Qset := (Finset.Icc 1 X_q).filter (fun q : ℕ => Nat.Coprime q a.natAbs)
  let Rset := (dyadicIoc R).filter (fun r : ℕ => Nat.Coprime r a.natAbs)
  refine (d3_trunc_push hB₀ hL hkB hQ hN hM hMN_a hlam hα Δ).trans ?_
  rw [h5Dispersion3_sum_swap_6 Qset Rset Rset (dyadicIoc N) (dyadicIoc N) (Finset.Icc 1 X_m) (d3TruncF a kB L Q M)]
  have hcollapse : (∑ m ∈ Finset.Icc 1 X_m, ∑ n₁ ∈ dyadicIoc N, ∑ n₂ ∈ dyadicIoc N,
      ∑ q ∈ Qset, ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset, d3TruncF a kB L Q M q r₁ r₂ n₁ n₂ m) ≤
      (1 / L) * (∑ m ∈ Finset.Icc 1 X_m, ∑ n₁ ∈ dyadicIoc N, ∑ n₂ ∈ dyadicIoc N, ∑ q ∈ Qset,
        if M / 2 < (m : ℝ) ∧ Q / 2 < (q : ℝ) ∧ (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧
            (q : ℤ) ∣ ((m * n₁ : ℕ) : ℤ) - a ∧ (q : ℤ) ∣ ((m * n₂ : ℕ) : ℤ) - a
        then ((n₁.divisors.card : ℝ) ^ (4 * kB)) * (((((m * n₁ : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ (4 * kB + 4)) +
             ((n₂.divisors.card : ℝ) ^ (4 * kB)) * (((((m * n₂ : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ (4 * kB + 4))
        else 0) := by
    rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro m _
    rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro n₁ hn₁
    rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro n₂ hn₂
    rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro q _
    exact d3_trunc_collapse hL hN hM hMN_a hn₁ hn₂
  refine hcollapse.trans ?_

  let G : ℕ → ℕ → ℕ → ℕ → ℝ := fun m n₁ n₂ q =>
    if M / 2 < (m : ℝ) ∧ Q / 2 < (q : ℝ) ∧ (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧
        (q : ℤ) ∣ ((m * n₁ : ℕ) : ℤ) - a ∧ (q : ℤ) ∣ ((m * n₂ : ℕ) : ℤ) - a
    then ((n₁.divisors.card : ℝ) ^ (4 * kB)) * (((((m * n₁ : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ (4 * kB + 4))
    else 0
  have hsym : (∑ m ∈ Finset.Icc 1 X_m, ∑ n₁ ∈ dyadicIoc N, ∑ n₂ ∈ dyadicIoc N, ∑ q ∈ Qset,
        if M / 2 < (m : ℝ) ∧ Q / 2 < (q : ℝ) ∧ (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧
            (q : ℤ) ∣ ((m * n₁ : ℕ) : ℤ) - a ∧ (q : ℤ) ∣ ((m * n₂ : ℕ) : ℤ) - a
        then ((n₁.divisors.card : ℝ) ^ (4 * kB)) * (((((m * n₁ : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ (4 * kB + 4)) +
             ((n₂.divisors.card : ℝ) ^ (4 * kB)) * (((((m * n₂ : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ (4 * kB + 4))
        else 0) =
      2 * (∑ m ∈ Finset.Icc 1 X_m, ∑ n₁ ∈ dyadicIoc N, ∑ n₂ ∈ dyadicIoc N, ∑ q ∈ Qset, G m n₁ n₂ q) := by
    have hsplit : ∀ (m n₁ n₂ q : ℕ),
        (if M / 2 < (m : ℝ) ∧ Q / 2 < (q : ℝ) ∧ (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧
            (q : ℤ) ∣ ((m * n₁ : ℕ) : ℤ) - a ∧ (q : ℤ) ∣ ((m * n₂ : ℕ) : ℤ) - a
         then ((n₁.divisors.card : ℝ) ^ (4 * kB)) * (((((m * n₁ : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ (4 * kB + 4)) +
              ((n₂.divisors.card : ℝ) ^ (4 * kB)) * (((((m * n₂ : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ (4 * kB + 4))
         else 0) = G m n₁ n₂ q + G m n₂ n₁ q := by
      intro m n₁ n₂ q
      dsimp only [G]
      have hiff : (M / 2 < (m : ℝ) ∧ Q / 2 < (q : ℝ) ∧ (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧
            (q : ℤ) ∣ ((m * n₁ : ℕ) : ℤ) - a ∧ (q : ℤ) ∣ ((m * n₂ : ℕ) : ℤ) - a) ↔
          (M / 2 < (m : ℝ) ∧ Q / 2 < (q : ℝ) ∧ (q : ℤ) ∣ ((n₂ : ℤ) - (n₁ : ℤ)) ∧
            (q : ℤ) ∣ ((m * n₂ : ℕ) : ℤ) - a ∧ (q : ℤ) ∣ ((m * n₁ : ℕ) : ℤ) - a) := by
        constructor <;> rintro ⟨h1, h2, h3, h4, h5⟩ <;>
          exact ⟨h1, h2, by simpa [neg_sub] using dvd_neg.mpr h3, h5, h4⟩
      by_cases hc : M / 2 < (m : ℝ) ∧ Q / 2 < (q : ℝ) ∧ (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧
          (q : ℤ) ∣ ((m * n₁ : ℕ) : ℤ) - a ∧ (q : ℤ) ∣ ((m * n₂ : ℕ) : ℤ) - a
      · rw [ite_eq_left hc, ite_eq_left hc, ite_eq_left (hiff.mp hc)]
      · rw [ite_eq_right hc, ite_eq_right hc, ite_eq_right (fun h => hc (hiff.mpr h)), add_zero]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hsw : (∑ m ∈ Finset.Icc 1 X_m, ∑ n₁ ∈ dyadicIoc N, ∑ n₂ ∈ dyadicIoc N, ∑ q ∈ Qset, G m n₂ n₁ q) =
        ∑ m ∈ Finset.Icc 1 X_m, ∑ n₁ ∈ dyadicIoc N, ∑ n₂ ∈ dyadicIoc N, ∑ q ∈ Qset, G m n₁ n₂ q := by
      apply Finset.sum_congr rfl; intro m _
      exact Finset.sum_comm
    rw [hsw, two_mul]
  rw [hsym]

  have hG_bd : (∑ m ∈ Finset.Icc 1 X_m, ∑ n₁ ∈ dyadicIoc N, ∑ n₂ ∈ dyadicIoc N, ∑ q ∈ Qset, G m n₁ n₂ q) ≤
      (5 * N / Q) * ∑ m ∈ Finset.Icc 1 X_m, ∑ n₁ ∈ dyadicIoc N,
        if ((m * n₁ : ℕ) : ℤ) ≠ a then
          ((n₁.divisors.card : ℝ) ^ (4 * kB)) * (((((m * n₁ : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ (4 * kB + 5))
        else 0 := by
    rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro m _
    rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro n₁ hn₁
    rw [Finset.sum_comm]
    by_cases hmlo : M / 2 < (m : ℝ)
    · have hn1_gt : N < (n₁ : ℝ) := by
        have hgt : ⌊N⌋₊ < n₁ := (Finset.mem_Ioc.mp hn₁).1
        have h1 : (⌊N⌋₊ : ℝ) + 1 ≤ (n₁ : ℝ) := by exact_mod_cast hgt
        linarith [Nat.lt_floor_add_one N]
      have hmn_ne : ((m * n₁ : ℕ) : ℤ) ≠ a := by
        intro heq
        have h1 : ((m * n₁ : ℕ) : ℝ) = (a : ℝ) := by exact_mod_cast heq
        have h2 : (a : ℝ) ≤ (a.natAbs : ℝ) := by simpa [Int.cast_abs] using le_abs_self (a : ℝ)
        have h3 : M * N / 2 < (m : ℝ) * (n₁ : ℝ) := by nlinarith only [hmlo, hn1_gt, hM_pos, hN_pos]
        push_cast at h1; linarith only [h1, h2, h3, hMN_a]
      rw [ite_eq_left hmn_ne]
      let b₁ : ℕ := (((m * n₁ : ℕ) : ℤ) - a).natAbs
      have hb1_ne : b₁ ≠ 0 := fun hz => hmn_ne (sub_eq_zero.mp (Int.natAbs_eq_zero.mp hz))
      have hsub_q : Qset.filter (fun q : ℕ => q ∣ b₁) ⊆ b₁.divisors := fun q hq =>
        Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hq).2, hb1_ne⟩
      calc (∑ q ∈ Qset, ∑ n₂ ∈ dyadicIoc N, G m n₁ n₂ q)
          ≤ ∑ q ∈ Qset.filter (fun q : ℕ => q ∣ b₁),
              (5 * N / Q) * (((n₁.divisors.card : ℝ) ^ (4 * kB)) * ((b₁.divisors.card : ℝ) ^ (4 * kB + 4))) := by
            conv_rhs => rw [Finset.sum_filter]
            apply Finset.sum_le_sum; intro q hq
            have hq1 : 1 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
            by_cases hqb : q ∣ b₁
            · rw [ite_eq_left hqb]
              by_cases hqlo : Q / 2 < (q : ℝ)
              · calc (∑ n₂ ∈ dyadicIoc N, G m n₁ n₂ q)
                    ≤ ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ : ℕ => (q : ℤ) ∣ (n₂ : ℤ) - (n₁ : ℤ)),
                        (((n₁.divisors.card : ℝ) ^ (4 * kB)) * ((b₁.divisors.card : ℝ) ^ (4 * kB + 4))) := by
                      conv_rhs => rw [Finset.sum_filter]
                      apply Finset.sum_le_sum; intro n₂ _
                      dsimp only [G]
                      split_ifs with h1 h2
                      · exact le_rfl
                      · exfalso; exact h2 (by simpa [neg_sub] using dvd_neg.mpr h1.2.2.1)
                      · positivity
                      · exact le_rfl
                  _ = (((dyadicIoc N).filter (fun n₂ : ℕ => (q : ℤ) ∣ (n₂ : ℤ) - (n₁ : ℤ))).card : ℝ) *
                        (((n₁.divisors.card : ℝ) ^ (4 * kB)) * ((b₁.divisors.card : ℝ) ^ (4 * kB + 4))) := by
                      rw [Finset.sum_const, nsmul_eq_mul]
                  _ ≤ (5 * N / Q) * (((n₁.divisors.card : ℝ) ^ (4 * kB)) * ((b₁.divisors.card : ℝ) ^ (4 * kB + 4))) := by
                      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                      have hc := card_ap_dyadicIoc_dvd_le hq1 (n₁ : ℤ) hN_pos.le
                      have hdiv : 2 * N / (q : ℝ) ≤ 4 * N / Q := by
                        rw [div_le_div_iff₀ (by exact_mod_cast hq1) hQ_pos]
                        nlinarith only [hqlo, hN_pos]
                      have h1 : (1 : ℝ) ≤ N / Q := (one_le_div hQ_pos).mpr hQN
                      have h5 : 4 * N / Q + N / Q = 5 * N / Q := by ring
                      linarith only [hc, hdiv, h1, h5]
              · have hz : (∑ n₂ ∈ dyadicIoc N, G m n₁ n₂ q) = 0 := by
                  apply Finset.sum_eq_zero; intro n₂ _
                  dsimp only [G]
                  rw [ite_eq_right (fun h => hqlo h.2.1)]
                rw [hz]; positivity
            · rw [ite_eq_right hqb]
              have hz : (∑ n₂ ∈ dyadicIoc N, G m n₁ n₂ q) = 0 := by
                apply Finset.sum_eq_zero; intro n₂ _
                dsimp only [G]
                rw [ite_eq_right (fun h => hqb (Int.natCast_dvd.mp h.2.2.2.1))]
              rw [hz]
        _ ≤ ∑ _q ∈ b₁.divisors,
              (5 * N / Q) * (((n₁.divisors.card : ℝ) ^ (4 * kB)) * ((b₁.divisors.card : ℝ) ^ (4 * kB + 4))) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_q (fun _ _ _ => by positivity)
        _ = (5 * N / Q) * (((n₁.divisors.card : ℝ) ^ (4 * kB)) * ((b₁.divisors.card : ℝ) ^ (4 * kB + 5))) := by
            rw [Finset.sum_const, nsmul_eq_mul, show 4 * kB + 5 = (4 * kB + 4) + 1 by omega, pow_succ]; ring
    · have hz : (∑ q ∈ Qset, ∑ n₂ ∈ dyadicIoc N, G m n₁ n₂ q) = 0 := by
        apply Finset.sum_eq_zero; intro q _
        apply Finset.sum_eq_zero; intro n₂ _
        dsimp only [G]; rw [ite_eq_right (fun h => hmlo h.1)]
      rw [hz]; split_ifs <;> positivity
  have hrect := sum_rect_tau_prod_le hx hM hN hMx hNx hMN_a (4 * kB) (4 * kB + 5)
  have hcomb := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hG_bd zero_le_two) (by positivity : 0 ≤ 1 / L)).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrect (by positivity)) zero_le_two) (by positivity))
  refine hcomb.trans_eq ?_
  rw [hEtr, show 2 * (4 * kB) = 8 * kB by omega]; ring

lemma h5Dispersion3_d3_norm_lam_mul_le {B₀ : ℝ} (hB₀ : 1 ≤ B₀) {lam : ℕ → ℕ → ℂ}
    (hlam : LamDivisorBounded B₀ lam) {q r₁ r₂ : ℕ} (hq1 : 1 ≤ q) (hr₁1 : 1 ≤ r₁) (hr₂1 : 1 ≤ r₂) :
    ‖lam q r₁‖ * ‖lam q r₂‖ ≤
      (q.divisors.card : ℝ) ^ (2 * B₀) * (r₁.divisors.card : ℝ) ^ B₀ * (r₂.divisors.card : ℝ) ^ B₀ := by
  have h1 := (hlam q r₁ hq1 hr₁1).trans
    ((Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast card_divisors_mul_le hq1 hr₁1) (by linarith : (0 : ℝ) ≤ B₀)).trans_eq
      (Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
  have h2 := (hlam q r₂ hq1 hr₂1).trans
    ((Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast card_divisors_mul_le hq1 hr₂1) (by linarith : (0 : ℝ) ≤ B₀)).trans_eq
      (Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
  have hq2B : (q.divisors.card : ℝ) ^ B₀ * (q.divisors.card : ℝ) ^ B₀ = (q.divisors.card : ℝ) ^ (2 * B₀) := by
    rw [← Real.rpow_add (by exact_mod_cast divisors_card_pos_of_pos hq1), two_mul]
  have hnn1 : 0 ≤ (q.divisors.card : ℝ) ^ B₀ * (r₁.divisors.card : ℝ) ^ B₀ :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  refine (mul_le_mul h1 h2 (norm_nonneg _) hnn1).trans_eq ?_
  calc ((q.divisors.card : ℝ) ^ B₀ * (r₁.divisors.card : ℝ) ^ B₀) *
        ((q.divisors.card : ℝ) ^ B₀ * (r₂.divisors.card : ℝ) ^ B₀)
      = ((q.divisors.card : ℝ) ^ B₀ * (q.divisors.card : ℝ) ^ B₀) *
          (r₁.divisors.card : ℝ) ^ B₀ * (r₂.divisors.card : ℝ) ^ B₀ := by ring
    _ = _ := by rw [hq2B]

private lemma d3_mul_three_sums {α₁ α₂ α₃ : Type*} (s₁ : Finset α₁) (s₂ : Finset α₂) (s₃ : Finset α₃)
    (f : α₁ → ℝ) (g : α₂ → ℝ) (h : α₃ → ℝ) (c : ℝ) :
    c * (∑ a ∈ s₁, f a) * (∑ b ∈ s₂, g b) * (∑ d ∈ s₃, h d) =
    ∑ a ∈ s₁, ∑ b ∈ s₂, ∑ d ∈ s₃, f a * g b * h d * c := by
  have h1 : c * (∑ a ∈ s₁, f a) = ∑ a ∈ s₁, c * f a := Finset.mul_sum s₁ f c
  rw [h1, Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro a _
  have h2 : (c * f a) * (∑ b ∈ s₂, g b) = ∑ b ∈ s₂, (c * f a) * g b := Finset.mul_sum s₂ g (c * f a)
  rw [h2, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro b _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro d _; ring



lemma h5Dispersion3_d3_tot_ratio_le {q r₁ r₂ : ℕ} (hq : 1 ≤ q) (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) :
    (((q.totient : ℝ) * ((q * r₁ * r₂).totient : ℝ)) /
      (((q * r₁).totient : ℝ) * ((q * r₂).totient : ℝ) * ((q * r₁ * r₂ : ℕ) : ℝ))) ≤
      1 / ((q : ℝ) * (r₁.totient : ℝ) * (r₂.totient : ℝ)) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hr₁_pos : (0 : ℝ) < (r₁ : ℝ) := by exact_mod_cast hr₁
  have hr₂_pos : (0 : ℝ) < (r₂ : ℝ) := by exact_mod_cast hr₂
  have hqt_pos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hr1t_pos : (0 : ℝ) < (r₁.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hr₁
  have hr2t_pos : (0 : ℝ) < (r₂.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hr₂
  have hqr1t_pos : (0 : ℝ) < ((q * r₁).totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (Nat.mul_pos hq hr₁)
  have hqr2t_pos : (0 : ℝ) < ((q * r₂).totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (Nat.mul_pos hq hr₂)
  have h1 : ((q * r₁ * r₂).totient : ℝ) ≤ ((q * r₁).totient : ℝ) * (r₂ : ℝ) := by
    exact_mod_cast totient_mul_le_mul (q * r₁) r₂
  have h2 : (q.totient : ℝ) * (r₂.totient : ℝ) ≤ ((q * r₂).totient : ℝ) := by
    exact_mod_cast ExceptionalModuli.totient_mul_ge q r₂
  have h3 : (r₁.totient : ℝ) ≤ (r₁ : ℝ) := by exact_mod_cast Nat.totient_le r₁
  have hden1 : (0 : ℝ) < ((q * r₁).totient : ℝ) * ((q * r₂).totient : ℝ) * ((q * r₁ * r₂ : ℕ) : ℝ) := by
    have : (0 : ℝ) < ((q * r₁ * r₂ : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos (Nat.mul_pos hq hr₁) hr₂
    exact mul_pos (mul_pos hqr1t_pos hqr2t_pos) this
  have hden2 : (0 : ℝ) < (q : ℝ) * (r₁.totient : ℝ) * (r₂.totient : ℝ) := mul_pos (mul_pos hq_pos hr1t_pos) hr2t_pos
  rw [div_le_div_iff₀ hden1 hden2, one_mul]
  have hcast : ((q * r₁ * r₂ : ℕ) : ℝ) = (q : ℝ) * (r₁ : ℝ) * (r₂ : ℝ) := by push_cast; ring
  rw [hcast]
  have hstep1 : ((q.totient : ℝ) * ((q * r₁ * r₂).totient : ℝ)) * ((q : ℝ) * (r₁.totient : ℝ) * (r₂.totient : ℝ)) ≤
      ((q.totient : ℝ) * (((q * r₁).totient : ℝ) * (r₂ : ℝ))) * ((q : ℝ) * (r₁ : ℝ) * (r₂.totient : ℝ)) :=
    mul_le_mul (mul_le_mul_of_nonneg_left h1 hqt_pos.le)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hq_pos.le) hr2t_pos.le)
      hden2.le (mul_nonneg hqt_pos.le (mul_nonneg hqr1t_pos.le hr₂_pos.le))
  refine hstep1.trans ?_
  have hrew : ((q.totient : ℝ) * (((q * r₁).totient : ℝ) * (r₂ : ℝ))) * ((q : ℝ) * (r₁ : ℝ) * (r₂.totient : ℝ)) =
      (((q * r₁).totient : ℝ) * ((q : ℝ) * (r₁ : ℝ) * (r₂ : ℝ))) * ((q.totient : ℝ) * (r₂.totient : ℝ)) := by ring
  rw [hrew]
  have hstep2 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hqr1t_pos.le (mul_nonneg (mul_nonneg hq_pos.le hr₁_pos.le) hr₂_pos.le))
  exact hstep2.trans_eq (by ring)


lemma h5Dispersion3_dispersion3_poisson_good
    {a : ℤ} {δ A B₀ C_p A_xp C_xp : ℝ} {kB E_p K_dec : ℕ}
    (hδ : 0 < δ) (hB₀ : 1 ≤ B₀) (hkB : kB = ⌈B₀⌉₊)
    (hEp : E_p = 2 ^ (2 * kB) + 4 * 2 ^ kB + 4)
    (hKdec : K_dec = ⌈(10 : ℝ) / δ⌉₊ + 2)
    (hCp : 0 < C_p)
    (hpois : ∀ (q : ℕ), 1 ≤ q → ∀ (r : ℤ) (M : ℝ), 0 < M →
      ∀ (X_m : ℕ), 3 * M ≤ (X_m : ℝ) → ∀ (H_real : ℝ), 0 < H_real →
      1 ≤ H_real * M / (q : ℝ) →
      ‖(∑ m ∈ (Finset.Icc 1 X_m).filter (fun m : ℕ => (q : ℤ) ∣ (m : ℤ) - r),
          SwitchSqrt.bumpC ((m : ℝ) / M)) -
        ((M / (q : ℝ) : ℝ) : ℂ) *
          (SwitchSqrt.bumpHat 0 +
            ∑ h ∈ (Finset.Icc (-(⌊H_real⌋₊ : ℤ)) (⌊H_real⌋₊ : ℤ)).erase 0,
              SwitchSqrt.bumpHat ((h : ℝ) * M / (q : ℝ)) *
                SwitchSqrt.eC ((h : ℝ) * (r : ℝ) / (q : ℝ)))‖ ≤
      C_p * ((q : ℝ) / (H_real * M)) ^ K_dec)
    (hAxp : A_xp = 2 * A + (E_p : ℝ) + 4) (_hCxp : 0 < C_xp)
    (hxp_dom : ∀ x : ℝ, 16 ≤ x → (Real.log x) ^ A_xp ≤ C_xp * x ^ (1 : ℝ))
    {x Q R M N Δ : ℝ} (hx : 16 ≤ x) (hxd : (10 : ℝ) ≤ x ^ δ)
    (hQ : (1 : ℝ) / 2 ≤ Q) (hR : (1 : ℝ) / 2 ≤ R)
    (hN : 1 ≤ N) (hM : 1 ≤ M) (hQx : Q ≤ x) (hRx : R ≤ x) (hNx : N ≤ x)
    {lam : ℕ → ℕ → ℂ} {α : ℕ → ℂ}
    (hlam : LamDivisorBounded B₀ lam) (hα : DivisorBounded B₀ α) :
    ‖h5Dispersion3_dispersionS3Good a Q R M N Δ lam α -
        (h5Dispersion3_dispersionS3MainGood a Q R M N Δ lam α +
         (M : ℂ) * dispersionE2 a Q R M N Δ ⌊Q * R ^ 2 * x ^ δ / M⌋₊ lam α)‖ ≤
      ((80 * C_p * (10 : ℝ) ^ K_dec * (4 : ℝ) ^ E_p) * C_xp) *
        M * N ^ 2 / (Q * (Real.log x) ^ (2 * A)) := by
  have hx0 : 0 < x := by linarith
  have hQ_pos : 0 < Q := by linarith
  have hR_pos : 0 < R := by linarith
  have hM_pos : 0 < M := by linarith
  have hN_pos : 0 < N := by linarith
  have hlogx_gt1 : 1 < Real.log x := by
    have h1 : Real.exp 1 < 16 := by have := Real.exp_one_lt_d9; linarith
    simpa using Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le h1 hx)
  have hlogx_pos : 0 < Real.log x := by linarith
  let X_q : ℕ := ⌊3 * Q⌋₊ + 1
  let X_m : ℕ := ⌊3 * M⌋₊ + 1
  let Qset := (Finset.Icc 1 X_q).filter (fun q : ℕ => Nat.Coprime q a.natAbs)
  let Rset := (dyadicIoc R).filter (fun r : ℕ => Nat.Coprime r a.natAbs)
  let H₂_real : ℝ := Q * R ^ 2 * x ^ δ / M
  let H₂ : ℕ := ⌊H₂_real⌋₊
  have hH2_pos : 0 < H₂_real := by positivity
  have hXm_ge : 3 * M ≤ (X_m : ℝ) := by
    dsimp only [X_m]; push_cast; exact (Nat.lt_floor_add_one (3 * M)).le
  have hXq1 : 1 ≤ X_q := by omega
  have hXq_le : (X_q : ℝ) ≤ 5 * Q := by
    dsimp only [X_q]; push_cast
    have := Nat.floor_le (by positivity : 0 ≤ 3 * Q)
    linarith
  have hflN1 : 1 ≤ ⌊2 * N⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hflR1 : 1 ≤ ⌊2 * R⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hlogN := one_add_log_le_four_log hx hflN1 (by linarith [Nat.floor_le (by positivity : 0 ≤ 2 * N)])
  have hlogR := one_add_log_le_four_log hx hflR1 (by linarith [Nat.floor_le (by positivity : 0 ≤ 2 * R)])
  have hlogQ := one_add_log_le_four_log hx hXq1 (by linarith)
  have hsum_α : (∑ n ∈ dyadicIoc N, ‖α n‖) ≤ 2 * N * (4 * Real.log x) ^ (2 ^ kB) := by
    have hsub := dyadicIoc_subset_Icc hN
    calc (∑ n ∈ dyadicIoc N, ‖α n‖)
        ≤ ∑ n ∈ Finset.Icc 1 ⌊2 * N⌋₊, ((n.divisors.card : ℝ) ^ B₀) :=
          (Finset.sum_le_sum fun n hn => hα n (Finset.mem_Icc.mp (hsub hn)).1).trans
            (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _))
      _ ≤ (⌊2 * N⌋₊ : ℝ) * (Real.log (⌊2 * N⌋₊ : ℝ) + 1) ^ (2 ^ kB) := by
          rw [hkB]; exact sum_divisors_rpow_le (B := B₀) (by linarith) hflN1
      _ ≤ (2 * N) * (4 * Real.log x) ^ (2 ^ kB) :=
          mul_le_mul (Nat.floor_le (by positivity))
            (pow_le_pow_left₀ (by have := Real.log_nonneg (by exact_mod_cast hflN1 : (1 : ℝ) ≤ (⌊2 * N⌋₊ : ℝ)); linarith)
              (by linarith) _) (by positivity) (by positivity)
  have hsum_r : (∑ r ∈ Rset, ((r.divisors.card : ℝ) ^ B₀)) ≤ 2 * R * (4 * Real.log x) ^ (2 ^ kB) := by
    have hsub : Rset ⊆ Finset.Icc 1 ⌊2 * R⌋₊ := (Finset.filter_subset _ _).trans (dyadicIoc_subset_Icc_nonneg R)
    calc (∑ r ∈ Rset, ((r.divisors.card : ℝ) ^ B₀))
        ≤ ∑ r ∈ Finset.Icc 1 ⌊2 * R⌋₊, ((r.divisors.card : ℝ) ^ B₀) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ ≤ (⌊2 * R⌋₊ : ℝ) * (Real.log (⌊2 * R⌋₊ : ℝ) + 1) ^ (2 ^ kB) := by
          rw [hkB]; exact sum_divisors_rpow_le (B := B₀) (by linarith) hflR1
      _ ≤ (2 * R) * (4 * Real.log x) ^ (2 ^ kB) :=
          mul_le_mul (Nat.floor_le (by positivity))
            (pow_le_pow_left₀ (by have := Real.log_nonneg (by exact_mod_cast hflR1 : (1 : ℝ) ≤ (⌊2 * R⌋₊ : ℝ)); linarith)
              (by linarith) _) (by positivity) (by positivity)
  have hsum_q : (∑ q ∈ Qset, ((q.divisors.card : ℝ) ^ (2 * B₀))) ≤ 5 * Q * (4 * Real.log x) ^ (2 ^ (2 * kB)) := by
    have hceil2 : ⌈2 * B₀⌉₊ ≤ 2 * kB := by
      have : 2 * B₀ ≤ ((2 * kB : ℕ) : ℝ) := by push_cast; rw [hkB]; have := Nat.le_ceil B₀; linarith
      exact Nat.ceil_le.mpr this
    calc (∑ q ∈ Qset, ((q.divisors.card : ℝ) ^ (2 * B₀)))
        ≤ ∑ q ∈ Finset.Icc 1 X_q, ((q.divisors.card : ℝ) ^ (2 * B₀)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ ≤ (X_q : ℝ) * (Real.log (X_q : ℝ) + 1) ^ (2 ^ ⌈2 * B₀⌉₊) :=
          sum_divisors_rpow_le (B := 2 * B₀) (by linarith) hXq1
      _ ≤ (5 * Q) * (4 * Real.log x) ^ (2 ^ (2 * kB)) :=
          mul_le_mul hXq_le
            ((pow_le_pow_left₀ (by have := Real.log_nonneg (by exact_mod_cast hXq1 : (1 : ℝ) ≤ (X_q : ℝ)); linarith)
              (by linarith) _).trans (pow_le_pow_right₀ (by linarith) (Nat.pow_le_pow_right (by decide) hceil2)))
            (by positivity) (by positivity)
  have hdiff3 : h5Dispersion3_dispersionS3Good a Q R M N Δ lam α -
        (h5Dispersion3_dispersionS3MainGood a Q R M N Δ lam α + (M : ℂ) * dispersionE2 a Q R M N Δ H₂ lam α) =
      ∑ q ∈ Qset, ((SwitchSqrt.bumpFun ((q : ℝ) / Q) : ℝ) : ℂ) *
        ∑ r₁ ∈ Rset,
          ∑ r₂ ∈ (dyadicIoc R).filter (fun r₂ : ℕ => Nat.Coprime r₂ a.natAbs ∧ Nat.Coprime r₁ r₂ ∧ Nat.Coprime r₂ q),
            (lam q r₁ * starRingEnd ℂ (lam q r₂)) *
            ∑ n₁ ∈ (dyadicIoc N).filter (fun n₁ : ℕ => Nat.Coprime n₁ (q * r₁)),
              ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ : ℕ =>
                  Nat.Coprime n₂ (q * r₂) ∧ Nat.Coprime n₁ n₂ ∧
                  (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ Δ ≤ |(n₁ : ℝ) - (n₂ : ℝ)|),
                α n₁ * starRingEnd ℂ (α n₂) *
                ((∑ m ∈ (Finset.Icc 1 X_m).filter (fun m : ℕ =>
                    ((q * r₁ : ℕ) : ℤ) ∣ ((m * n₁ : ℕ) : ℤ) - a ∧
                    ((q * r₂ : ℕ) : ℤ) ∣ ((m * n₂ : ℕ) : ℤ) - a),
                    SwitchSqrt.bumpC ((m : ℝ) / M)) -
                  ((M / ((q * r₁ * r₂ : ℕ) : ℝ) : ℝ) : ℂ) *
                    (SwitchSqrt.bumpHat 0 +
                      ∑ h ∈ (Finset.Icc (-(H₂ : ℤ)) (H₂ : ℤ)).erase 0,
                        SwitchSqrt.bumpHat ((h : ℝ) * M / ((q * r₁ * r₂ : ℕ) : ℝ)) *
                          SwitchSqrt.eC (
                            ((a : ℝ) * (h : ℝ) * ((((n₁ * r₂ : ℕ) : ZMod (q * r₁))⁻¹).val : ℝ)) / ((q * r₁ : ℕ) : ℝ) +
                            ((a : ℝ) * (h : ℝ) * ((((n₂ * q * r₁ : ℕ) : ZMod r₂)⁻¹).val : ℝ)) / (r₂ : ℝ)))) := by
    unfold h5Dispersion3_dispersionS3Good h5Dispersion3_dispersionS3MainGood dispersionE2
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro q _
    rw [mul_left_comm ((M : ℂ) * SwitchSqrt.bumpHat 0), mul_left_comm (M : ℂ), ← mul_add, ← mul_sub]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro r₁ _
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro r₂ _
    have hpull : ∀ (c1 c2 c3 : ℂ) (f1 f2 f3 : ℕ → ℂ) (s : Finset ℕ),
        c1 * ∑ n ∈ s, f1 n - (c2 * ∑ n ∈ s, f2 n + c3 * ∑ n ∈ s, f3 n) =
        ∑ n ∈ s, (c1 * f1 n - (c2 * f2 n + c3 * f3 n)) := fun c1 c2 c3 f1 f2 f3 s => by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    rw [← mul_assoc ((M : ℂ) * SwitchSqrt.bumpHat 0), ← mul_assoc (M : ℂ), hpull, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro n₁ _
    rw [hpull, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro n₂ _
    push_cast; ring
  rw [hdiff3]
  have hx_dec : ((10 : ℝ) / x ^ δ) ^ K_dec ≤ (10 : ℝ) ^ K_dec / x ^ 10 := by
    rw [div_pow]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    rw [← Real.rpow_natCast (x ^ δ) K_dec, ← Real.rpow_mul hx0.le, ← Real.rpow_natCast x 10]
    refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
    have hceil : (10 : ℝ) / δ ≤ (⌈(10 : ℝ) / δ⌉₊ : ℝ) := Nat.le_ceil _
    have hK_ge : (10 : ℝ) / δ ≤ (K_dec : ℝ) := by rw [hKdec]; push_cast; linarith
    have := (div_le_iff₀ hδ).mp hK_ge
    push_cast; linarith
  have htri3 : ‖∑ q ∈ Qset, ((SwitchSqrt.bumpFun ((q : ℝ) / Q) : ℝ) : ℂ) *
        ∑ r₁ ∈ Rset,
          ∑ r₂ ∈ (dyadicIoc R).filter (fun r₂ : ℕ => Nat.Coprime r₂ a.natAbs ∧ Nat.Coprime r₁ r₂ ∧ Nat.Coprime r₂ q),
            (lam q r₁ * starRingEnd ℂ (lam q r₂)) *
            ∑ n₁ ∈ (dyadicIoc N).filter (fun n₁ : ℕ => Nat.Coprime n₁ (q * r₁)),
              ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ : ℕ =>
                  Nat.Coprime n₂ (q * r₂) ∧ Nat.Coprime n₁ n₂ ∧
                  (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ Δ ≤ |(n₁ : ℝ) - (n₂ : ℝ)|),
                α n₁ * starRingEnd ℂ (α n₂) *
                ((∑ m ∈ (Finset.Icc 1 X_m).filter (fun m : ℕ =>
                    ((q * r₁ : ℕ) : ℤ) ∣ ((m * n₁ : ℕ) : ℤ) - a ∧
                    ((q * r₂ : ℕ) : ℤ) ∣ ((m * n₂ : ℕ) : ℤ) - a),
                    SwitchSqrt.bumpC ((m : ℝ) / M)) -
                  ((M / ((q * r₁ * r₂ : ℕ) : ℝ) : ℝ) : ℂ) *
                    (SwitchSqrt.bumpHat 0 +
                      ∑ h ∈ (Finset.Icc (-(H₂ : ℤ)) (H₂ : ℤ)).erase 0,
                        SwitchSqrt.bumpHat ((h : ℝ) * M / ((q * r₁ * r₂ : ℕ) : ℝ)) *
                          SwitchSqrt.eC (
                            ((a : ℝ) * (h : ℝ) * ((((n₁ * r₂ : ℕ) : ZMod (q * r₁))⁻¹).val : ℝ)) / ((q * r₁ : ℕ) : ℝ) +
                            ((a : ℝ) * (h : ℝ) * ((((n₂ * q * r₁ : ℕ) : ZMod r₂)⁻¹).val : ℝ)) / (r₂ : ℝ))))‖ ≤
      (C_p * (10 : ℝ) ^ K_dec / x ^ 10) * (∑ n ∈ dyadicIoc N, ‖α n‖) ^ 2 *
        (∑ q ∈ Qset, ((q.divisors.card : ℝ) ^ (2 * B₀))) *
        (∑ r₁ ∈ Rset, ((r₁.divisors.card : ℝ) ^ B₀)) *
        (∑ r₂ ∈ Rset, ((r₂.divisors.card : ℝ) ^ B₀)) := by
    have hfactor_out : (C_p * (10 : ℝ) ^ K_dec / x ^ 10) * (∑ n ∈ dyadicIoc N, ‖α n‖) ^ 2 *
        (∑ q ∈ Qset, ((q.divisors.card : ℝ) ^ (2 * B₀))) *
        (∑ r₁ ∈ Rset, ((r₁.divisors.card : ℝ) ^ B₀)) *
        (∑ r₂ ∈ Rset, ((r₂.divisors.card : ℝ) ^ B₀)) =
        ∑ q ∈ Qset, ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
          ((q.divisors.card : ℝ) ^ (2 * B₀)) * ((r₁.divisors.card : ℝ) ^ B₀) *
          ((r₂.divisors.card : ℝ) ^ B₀) *
          ((∑ n ∈ dyadicIoc N, ‖α n‖) ^ 2 * (C_p * (10 : ℝ) ^ K_dec / x ^ 10)) := by
      have h3 := d3_mul_three_sums Qset Rset Rset
        (fun q => (q.divisors.card : ℝ) ^ (2 * B₀))
        (fun r₁ => (r₁.divisors.card : ℝ) ^ B₀)
        (fun r₂ => (r₂.divisors.card : ℝ) ^ B₀)
        ((∑ n ∈ dyadicIoc N, ‖α n‖) ^ 2 * (C_p * (10 : ℝ) ^ K_dec / x ^ 10))
      rw [← h3]; ring
    rw [hfactor_out]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q hq => ?_)
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
    have hterm_nn : ∀ r₁ r₂ : ℕ, 0 ≤ ((q.divisors.card : ℝ) ^ (2 * B₀)) * ((r₁.divisors.card : ℝ) ^ B₀) *
        ((r₂.divisors.card : ℝ) ^ B₀) * ((∑ n ∈ dyadicIoc N, ‖α n‖) ^ 2 * (C_p * (10 : ℝ) ^ K_dec / x ^ 10)) :=
      fun _ _ => mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        (mul_nonneg (sq_nonneg _) (div_nonneg (mul_nonneg hCp.le (pow_nonneg (by norm_num) K_dec)) (pow_nonneg hx0.le 10)))
    by_cases hbq : SwitchSqrt.bumpFun ((q : ℝ) / Q) = 0
    · rw [hbq, Complex.ofReal_zero, zero_mul, norm_zero]
      exact Finset.sum_nonneg fun r₁ _ => Finset.sum_nonneg fun r₂ _ => hterm_nn r₁ r₂
    · have hqhi : (q : ℝ) < 5 / 2 * Q := (bumpFun_ne_zero_bounds hQ_pos hbq).2
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (SwitchSqrt.bumpFun_nonneg _)]
      refine (mul_le_of_le_one_left (norm_nonneg _) (SwitchSqrt.bumpFun_le_one _)).trans ?_
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r₁ hr₁ => ?_)
      have hr₁I := Finset.mem_Icc.mp (dyadicIoc_subset_Icc_nonneg R (Finset.mem_filter.mp hr₁).1)
      have hr₁_le : (r₁ : ℝ) ≤ 2 * R := (Nat.cast_le.mpr hr₁I.2).trans (Nat.floor_le (by positivity))
      have hsub_r2 : (dyadicIoc R).filter (fun r₂ : ℕ => Nat.Coprime r₂ a.natAbs ∧ Nat.Coprime r₁ r₂ ∧ Nat.Coprime r₂ q) ⊆ Rset := by
        intro r₂ hr₂; obtain ⟨h1, h2, _, _⟩ := Finset.mem_filter.mp hr₂
        exact Finset.mem_filter.mpr ⟨h1, h2⟩
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun r₂ hr₂ => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hsub_r2 (fun r₂ _ _ => hterm_nn r₁ r₂)))
      obtain ⟨hr₂_dy, _, hr12, hr2q⟩ := Finset.mem_filter.mp hr₂
      have hr₂I := Finset.mem_Icc.mp (dyadicIoc_subset_Icc_nonneg R hr₂_dy)
      have hr₂_le : (r₂ : ℝ) ≤ 2 * R := (Nat.cast_le.mpr hr₂I.2).trans (Nat.floor_le (by positivity))
      have hqr12_1 : 1 ≤ q * r₁ * r₂ := Nat.mul_pos (Nat.mul_pos hq1 hr₁I.1) hr₂I.1
      have hqr12_le : ((q * r₁ * r₂ : ℕ) : ℝ) ≤ 10 * Q * R ^ 2 := by
        push_cast
        have h1 : (q : ℝ) * (r₁ : ℝ) ≤ (5 / 2 * Q) * (2 * R) :=
          mul_le_mul hqhi.le hr₁_le (Nat.cast_nonneg _) (by positivity)
        have h2 := mul_le_mul h1 hr₂_le (Nat.cast_nonneg _) (by positivity)
        linarith only [h2]
      have hH2_cond : 1 ≤ H₂_real * M / ((q * r₁ * r₂ : ℕ) : ℝ) := by
        rw [one_le_div (by exact_mod_cast hqr12_1)]
        have hHM : H₂_real * M = Q * R ^ 2 * x ^ δ := by dsimp only [H₂_real]; field_simp [hM_pos.ne']
        rw [hHM]; nlinarith only [hqr12_le, hxd, hQ_pos, hR_pos]
      have hrat_le : ((q * r₁ * r₂ : ℕ) : ℝ) / (H₂_real * M) ≤ 10 / x ^ δ := by
        have hHM : H₂_real * M = Q * R ^ 2 * x ^ δ := by dsimp only [H₂_real]; field_simp [hM_pos.ne']
        rw [hHM, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith only [hqr12_le, hxd, hQ_pos, hR_pos]
      have herr_bd : C_p * (((q * r₁ * r₂ : ℕ) : ℝ) / (H₂_real * M)) ^ K_dec ≤
          C_p * (10 : ℝ) ^ K_dec / x ^ 10 := by
        calc C_p * (((q * r₁ * r₂ : ℕ) : ℝ) / (H₂_real * M)) ^ K_dec
            ≤ C_p * (10 / x ^ δ) ^ K_dec :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hrat_le K_dec) hCp.le
          _ ≤ C_p * ((10 : ℝ) ^ K_dec / x ^ 10) := mul_le_mul_of_nonneg_left hx_dec hCp.le
          _ = C_p * (10 : ℝ) ^ K_dec / x ^ 10 := by ring
      rw [norm_mul, norm_mul, starRingEnd_apply, norm_star]
      have hlam_bd := h5Dispersion3_d3_norm_lam_mul_le hB₀ hlam hq1 hr₁I.1 hr₂I.1
      have hinner_bd : ‖∑ n₁ ∈ (dyadicIoc N).filter (fun n₁ : ℕ => Nat.Coprime n₁ (q * r₁)),
            ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ : ℕ =>
                Nat.Coprime n₂ (q * r₂) ∧ Nat.Coprime n₁ n₂ ∧
                (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ Δ ≤ |(n₁ : ℝ) - (n₂ : ℝ)|),
              α n₁ * starRingEnd ℂ (α n₂) *
              ((∑ m ∈ (Finset.Icc 1 X_m).filter (fun m : ℕ =>
                  ((q * r₁ : ℕ) : ℤ) ∣ ((m * n₁ : ℕ) : ℤ) - a ∧
                  ((q * r₂ : ℕ) : ℤ) ∣ ((m * n₂ : ℕ) : ℤ) - a),
                  SwitchSqrt.bumpC ((m : ℝ) / M)) -
                ((M / ((q * r₁ * r₂ : ℕ) : ℝ) : ℝ) : ℂ) *
                  (SwitchSqrt.bumpHat 0 +
                    ∑ h ∈ (Finset.Icc (-(H₂ : ℤ)) (H₂ : ℤ)).erase 0,
                      SwitchSqrt.bumpHat ((h : ℝ) * M / ((q * r₁ * r₂ : ℕ) : ℝ)) *
                        SwitchSqrt.eC (
                          ((a : ℝ) * (h : ℝ) * ((((n₁ * r₂ : ℕ) : ZMod (q * r₁))⁻¹).val : ℝ)) / ((q * r₁ : ℕ) : ℝ) +
                          ((a : ℝ) * (h : ℝ) * ((((n₂ * q * r₁ : ℕ) : ZMod r₂)⁻¹).val : ℝ)) / (r₂ : ℝ))))‖ ≤
          (∑ n ∈ dyadicIoc N, ‖α n‖) ^ 2 * (C_p * (10 : ℝ) ^ K_dec / x ^ 10) := by
        have hsq : (∑ n ∈ dyadicIoc N, ‖α n‖) ^ 2 * (C_p * (10 : ℝ) ^ K_dec / x ^ 10) =
            ∑ n₁ ∈ dyadicIoc N, ∑ n₂ ∈ dyadicIoc N, ‖α n₁‖ * ‖α n₂‖ * (C_p * (10 : ℝ) ^ K_dec / x ^ 10) := by
          rw [sq, Finset.sum_mul, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro n₁ _
          rw [Finset.mul_sum, Finset.sum_mul]
        rw [hsq]
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n₁ hn₁ => ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
              (div_nonneg (mul_nonneg hCp.le (pow_nonneg (by norm_num) K_dec)) (pow_nonneg hx0.le 10)))))
        have hn1_cop : Nat.Coprime n₁ (q * r₁) := (Finset.mem_filter.mp hn₁).2
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n₂ hn₂ => ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
              (div_nonneg (mul_nonneg hCp.le (pow_nonneg (by norm_num) K_dec)) (pow_nonneg hx0.le 10)))))
        obtain ⟨_, hn2_cop, _, hdiff, _⟩ := Finset.mem_filter.mp hn₂
        have hcrt := dispersion3_crt_congruence (a := a) hq1 hr₁I.1 hr₂I.1 hr12 hr2q hn1_cop hn2_cop hdiff
        have hfilt_eq : (Finset.Icc 1 X_m).filter (fun m : ℕ =>
            ((q * r₁ : ℕ) : ℤ) ∣ ((m * n₁ : ℕ) : ℤ) - a ∧ ((q * r₂ : ℕ) : ℤ) ∣ ((m * n₂ : ℕ) : ℤ) - a) =
            (Finset.Icc 1 X_m).filter (fun m : ℕ =>
              ((q * r₁ * r₂ : ℕ) : ℤ) ∣ (m : ℤ) - dispersion3CRTResidue a q r₁ r₂ n₁ n₂) := by
          ext m; simp only [Finset.mem_filter]; exact and_congr_right fun _ => hcrt.1 m
        have hsum_eC : (∑ h ∈ (Finset.Icc (-(H₂ : ℤ)) (H₂ : ℤ)).erase 0,
              SwitchSqrt.bumpHat ((h : ℝ) * M / ((q * r₁ * r₂ : ℕ) : ℝ)) *
                SwitchSqrt.eC (
                  ((a : ℝ) * (h : ℝ) * ((((n₁ * r₂ : ℕ) : ZMod (q * r₁))⁻¹).val : ℝ)) / ((q * r₁ : ℕ) : ℝ) +
                  ((a : ℝ) * (h : ℝ) * ((((n₂ * q * r₁ : ℕ) : ZMod r₂)⁻¹).val : ℝ)) / (r₂ : ℝ))) =
            ∑ h ∈ (Finset.Icc (-(H₂ : ℤ)) (H₂ : ℤ)).erase 0,
              SwitchSqrt.bumpHat ((h : ℝ) * M / ((q * r₁ * r₂ : ℕ) : ℝ)) *
                SwitchSqrt.eC ((h : ℝ) * (dispersion3CRTResidue a q r₁ r₂ n₁ n₂ : ℝ) / ((q * r₁ * r₂ : ℕ) : ℝ)) := by
          apply Finset.sum_congr rfl; intro h _; rw [hcrt.2 h]
        rw [hfilt_eq, hsum_eC, norm_mul, norm_mul, starRingEnd_apply, norm_star]
        have hp_bd := (hpois (q * r₁ * r₂) hqr12_1 (dispersion3CRTResidue a q r₁ r₂ n₁ n₂) M hM_pos X_m hXm_ge H₂_real hH2_pos hH2_cond).trans herr_bd
        exact mul_le_mul_of_nonneg_left hp_bd (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      have hlam_nn : 0 ≤ (q.divisors.card : ℝ) ^ (2 * B₀) * (r₁.divisors.card : ℝ) ^ B₀ * (r₂.divisors.card : ℝ) ^ B₀ :=
        mul_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
          (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      exact mul_le_mul hlam_bd hinner_bd (norm_nonneg _) hlam_nn
  refine htri3.trans ?_
  have hprod := mul_le_mul (mul_le_mul (mul_le_mul
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) hsum_α 2)
      (by positivity : 0 ≤ C_p * (10 : ℝ) ^ K_dec / x ^ 10))
    hsum_q (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity))
    hsum_r (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity))
    hsum_r (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
  refine hprod.trans ?_
  have hpow_le : ((4 * Real.log x) ^ (2 ^ kB)) ^ 2 * (4 * Real.log x) ^ (2 ^ (2 * kB)) *
      (4 * Real.log x) ^ (2 ^ kB) * (4 * Real.log x) ^ (2 ^ kB) ≤ (4 * Real.log x) ^ E_p := by
    rw [← pow_mul, mul_comm (2 ^ kB) 2, ← pow_add, ← pow_add, ← pow_add]
    have hexp : 2 * 2 ^ kB + 2 ^ (2 * kB) + 2 ^ kB + 2 ^ kB ≤ E_p := by
      rw [hEp]; set a₁ := 2 ^ kB; set a₂ := 2 ^ (2 * kB); omega
    exact pow_le_pow_right₀ (by linarith) hexp
  have hQR_x10 : Q * R ^ 2 / x ^ 10 ≤ M / (Q * x) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : Q ^ 2 * R ^ 2 ≤ x ^ 4 := by
      have hQ2 : Q ^ 2 ≤ x ^ 2 := by nlinarith only [hQx, hQ_pos]
      have hR2 : R ^ 2 ≤ x ^ 2 := by nlinarith only [hRx, hR_pos]
      calc Q ^ 2 * R ^ 2 ≤ x ^ 2 * x ^ 2 := mul_le_mul hQ2 hR2 (sq_nonneg R) (sq_nonneg x)
        _ = x ^ 4 := by ring
    have h2 : x ^ 5 ≤ x ^ 10 := pow_le_pow_right₀ (by linarith) (by decide)
    have h3 : x ^ 10 ≤ M * x ^ 10 := le_mul_of_one_le_left (by positivity) hM
    calc Q * R ^ 2 * (Q * x) = Q ^ 2 * R ^ 2 * x := by ring
      _ ≤ x ^ 4 * x := mul_le_mul_of_nonneg_right h1 hx0.le
      _ = x ^ 5 := by ring
      _ ≤ M * x ^ 10 := h2.trans h3
  have hlog_x : (Real.log x) ^ E_p / x ≤ C_xp / (Real.log x) ^ (2 * A) := by
    rw [div_le_div_iff₀ hx0 (Real.rpow_pos_of_pos hlogx_pos _)]
    calc (Real.log x) ^ E_p * (Real.log x) ^ (2 * A)
        = (Real.log x) ^ ((E_p : ℝ) + 2 * A) := by rw [← Real.rpow_natCast, ← Real.rpow_add hlogx_pos]
      _ ≤ (Real.log x) ^ A_xp := Real.rpow_le_rpow_of_exponent_le hlogx_gt1.le (by rw [hAxp]; linarith)
      _ ≤ C_xp * x ^ (1 : ℝ) := hxp_dom x hx
      _ = C_xp * x := by rw [Real.rpow_one]
  have hrew : (C_p * (10 : ℝ) ^ K_dec / x ^ 10) * (2 * N * (4 * Real.log x) ^ (2 ^ kB)) ^ 2 *
        (5 * Q * (4 * Real.log x) ^ (2 ^ (2 * kB))) * (2 * R * (4 * Real.log x) ^ (2 ^ kB)) *
        (2 * R * (4 * Real.log x) ^ (2 ^ kB)) =
      (80 * C_p * (10 : ℝ) ^ K_dec) * (Q * R ^ 2 / x ^ 10) * N ^ 2 *
        (((4 * Real.log x) ^ (2 ^ kB)) ^ 2 * (4 * Real.log x) ^ (2 ^ (2 * kB)) *
          (4 * Real.log x) ^ (2 ^ kB) * (4 * Real.log x) ^ (2 ^ kB)) := by ring
  rw [hrew]
  calc (80 * C_p * (10 : ℝ) ^ K_dec) * (Q * R ^ 2 / x ^ 10) * N ^ 2 *
          (((4 * Real.log x) ^ (2 ^ kB)) ^ 2 * (4 * Real.log x) ^ (2 ^ (2 * kB)) *
            (4 * Real.log x) ^ (2 ^ kB) * (4 * Real.log x) ^ (2 ^ kB))
      ≤ (80 * C_p * (10 : ℝ) ^ K_dec) * (M / (Q * x)) * N ^ 2 * (4 * Real.log x) ^ E_p :=
        mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQR_x10 (by positivity)) (sq_nonneg N))
          hpow_le (by positivity) (by positivity)
    _ = (80 * C_p * (10 : ℝ) ^ K_dec * (4 : ℝ) ^ E_p) * (M * N ^ 2 / Q) * ((Real.log x) ^ E_p / x) := by
        rw [mul_pow]; ring
    _ ≤ (80 * C_p * (10 : ℝ) ^ K_dec * (4 : ℝ) ^ E_p) * (M * N ^ 2 / Q) * (C_xp / (Real.log x) ^ (2 * A)) :=
        mul_le_mul_of_nonneg_left hlog_x (by positivity)
    _ = ((80 * C_p * (10 : ℝ) ^ K_dec * (4 : ℝ) ^ E_p) * C_xp) * M * N ^ 2 / (Q * (Real.log x) ^ (2 * A)) := by ring


noncomputable def h5Dispersion3_dispersionS3MainAll (a : ℤ) (Q R M N : ℝ)
    (lam : ℕ → ℕ → ℂ) (α : ℕ → ℂ) : ℂ :=
  ((M : ℂ) * SwitchSqrt.bumpHat 0) *
    ∑ q ∈ (Finset.Icc 1 (⌊3 * Q⌋₊ + 1)).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
      ((SwitchSqrt.bumpFun ((q : ℝ) / Q) : ℝ) : ℂ) *
      ∑ r₁ ∈ (dyadicIoc R).filter (fun r₁ : ℕ => Nat.Coprime r₁ a.natAbs),
        ∑ r₂ ∈ (dyadicIoc R).filter (fun r₂ : ℕ => Nat.Coprime r₂ a.natAbs),
          (lam q r₁ * starRingEnd ℂ (lam q r₂) * (((q.totient : ℕ) : ℂ) * (((q * r₁ * r₂).totient : ℕ) : ℂ)) /
            ((((q * r₁).totient : ℕ) : ℂ) * (((q * r₂).totient : ℕ) : ℂ) * ((q * r₁ * r₂ : ℕ) : ℂ))) *
          ∑ n₁ ∈ (dyadicIoc N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q),
            ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ : ℕ => Nat.Coprime n₂ q ∧ (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ))),
              α n₁ * starRingEnd ℂ (α n₂)


noncomputable def h5Dispersion3_dispersionSMTAll (a : ℤ) (Q R M N : ℝ)
    (lam : ℕ → ℕ → ℂ) (α : ℕ → ℂ) : ℂ :=
  ((M : ℂ) * SwitchSqrt.bumpHat 0) *
    ∑ q ∈ (Finset.Icc 1 (⌊3 * Q⌋₊ + 1)).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
      ((SwitchSqrt.bumpFun ((q : ℝ) / Q) : ℝ) : ℂ) *
      ∑ r₁ ∈ (dyadicIoc R).filter (fun r₁ : ℕ => Nat.Coprime r₁ a.natAbs),
        ∑ r₂ ∈ (dyadicIoc R).filter (fun r₂ : ℕ => Nat.Coprime r₂ a.natAbs),
          (lam q r₁ * starRingEnd ℂ (lam q r₂) * (((q * r₁ * r₂).totient : ℕ) : ℂ) /
            ((((q * r₁).totient : ℕ) : ℂ) * (((q * r₂).totient : ℕ) : ℂ) * ((q * r₁ * r₂ : ℕ) : ℂ))) *
          ∑ n₁ ∈ (dyadicIoc N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q),
            ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ : ℕ => Nat.Coprime n₂ q),
              α n₁ * starRingEnd ℂ (α n₂)


lemma h5Dispersion3_dispersion3_main_bdh
    {a : ℤ} {A B₀ C_N C_bdh C_log A_bdh : ℝ} {C_SW : ℝ → ℝ} {kB : ℕ}
    (hB₀ : 1 ≤ B₀) (hCN : 1 ≤ C_N) (hkB : kB = ⌈B₀⌉₊)
    (hAbdh : A_bdh = 2 * A + (2 * 2 ^ kB + 2 : ℝ)) (hAbdh_pos : 0 < A_bdh)
    (hCbdh : 0 < C_bdh) (_hClog : 0 < C_log)
    (hbdh : ∀ (N : ℝ), 16 ≤ N → ∀ (Q_top : ℕ), 1 ≤ Q_top → (Q_top : ℝ) ≤ N / (Real.log N) ^ C_log →
      ∀ (α : ℕ → ℂ), DivisorBounded (2 * B₀) α → SiegelWalfiszAt (2 * B₀) C_SW N α →
        ∑ q ∈ Finset.Icc 1 Q_top, ((q.divisors.card : ℝ) ^ (2 * B₀)) *
          ∑ b ∈ (Finset.range q).filter (fun b => Nat.Coprime b q),
            ‖∑ n ∈ dyadicIoc N, α n * apWeightC (b : ℤ) q n‖ ^ 2 ≤
        C_bdh * N ^ 2 / (Real.log N) ^ A_bdh)
    {x Q R M N : ℝ} (hx : 16 ≤ x) (hQ : (1 : ℝ) / 2 ≤ Q) (hR : (1 : ℝ) / 2 ≤ R)
    (hN16 : 16 ≤ N) (hM : 1 ≤ M) (hRx : R ≤ x) (_hNx : N ≤ x)
    (hlogN_ge : Real.log x ≤ C_N * Real.log N)
    (hXq_bd : ((⌊3 * Q⌋₊ + 1 : ℕ) : ℝ) ≤ N / (Real.log N) ^ C_log)
    {lam : ℕ → ℕ → ℂ} {α : ℕ → ℂ}
    (hlam : LamDivisorBounded B₀ lam) (hα : DivisorBounded B₀ α)
    (hsw : SiegelWalfiszAt B₀ C_SW N α) :
    ‖h5Dispersion3_dispersionS3MainAll a Q R M N lam α - h5Dispersion3_dispersionSMTAll a Q R M N lam α‖ ≤
      (16 * C_bdh * (4 : ℝ) ^ (2 * 2 ^ kB + 2) * C_N ^ A_bdh) *
        M * N ^ 2 / (Q * (Real.log x) ^ (2 * A)) := by
  have hQ_pos : 0 < Q := by linarith
  have hM_pos : 0 < M := by linarith
  have hlogx_gt1 : 1 < Real.log x := by
    have h1 : Real.exp 1 < 16 := by have := Real.exp_one_lt_d9; linarith
    simpa using Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le h1 hx)
  have hlogN_pos : 0 < Real.log N := by
    have h1 : Real.exp 1 < 16 := by have := Real.exp_one_lt_d9; linarith
    have := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le h1 hN16)
    simp only [Real.log_exp] at this; linarith
  let X_q : ℕ := ⌊3 * Q⌋₊ + 1
  let Qset := (Finset.Icc 1 X_q).filter (fun q : ℕ => Nat.Coprime q a.natAbs)
  let Rset := (dyadicIoc R).filter (fun r : ℕ => Nat.Coprime r a.natAbs)
  have hflR1 : 1 ≤ ⌊2 * R⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hlogR := one_add_log_le_four_log hx hflR1 (by linarith [Nat.floor_le (by positivity : 0 ≤ 2 * R)])
  have hsum_r : (∑ r ∈ Rset, ((r.divisors.card : ℝ) ^ B₀) / (r.totient : ℝ)) ≤
      2 * (4 * Real.log x) ^ (2 ^ kB + 1) := by
    have hsub : Rset ⊆ Finset.Icc 1 ⌊2 * R⌋₊ := (Finset.filter_subset _ _).trans (dyadicIoc_subset_Icc_nonneg R)
    calc (∑ r ∈ Rset, ((r.divisors.card : ℝ) ^ B₀) / (r.totient : ℝ))
        ≤ ∑ r ∈ Finset.Icc 1 ⌊2 * R⌋₊, ((r.divisors.card : ℝ) ^ B₀) / (r.totient : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _))
      _ ≤ 2 * (1 + Real.log (⌊2 * R⌋₊ : ℝ)) ^ (2 ^ kB + 1) := by
          rw [hkB]; exact sum_divisors_rpow_div_totient_le (B := B₀) (by linarith) hflR1
      _ ≤ 2 * (4 * Real.log x) ^ (2 ^ kB + 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀
            (by have := Real.log_nonneg (by exact_mod_cast hflR1 : (1 : ℝ) ≤ (⌊2 * R⌋₊ : ℝ)); linarith) hlogR _) (by norm_num)
  have hMbh : ‖(M : ℂ) * SwitchSqrt.bumpHat 0‖ ≤ 2 * M := by
    obtain ⟨c₀, hc0_lo, hc0_hi, hbh⟩ := SwitchSqrt.bumpHat_zero_real
    rw [hbh, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hM_pos.le,
      Real.norm_of_nonneg (by linarith)]
    nlinarith
  have hdiff : h5Dispersion3_dispersionS3MainAll a Q R M N lam α - h5Dispersion3_dispersionSMTAll a Q R M N lam α =
      ((M : ℂ) * SwitchSqrt.bumpHat 0) *
        ∑ q ∈ Qset, ((SwitchSqrt.bumpFun ((q : ℝ) / Q) : ℝ) : ℂ) *
          (∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
            (lam q r₁ * starRingEnd ℂ (lam q r₂) * (((q.totient : ℕ) : ℂ) * (((q * r₁ * r₂).totient : ℕ) : ℂ)) /
              ((((q * r₁).totient : ℕ) : ℂ) * (((q * r₂).totient : ℕ) : ℂ) * ((q * r₁ * r₂ : ℕ) : ℂ)))) *
          ((∑ b ∈ (Finset.range q).filter (fun b => Nat.Coprime b q),
              ‖∑ n ∈ dyadicIoc N, α n * apWeightC (b : ℤ) q n‖ ^ 2 : ℝ) : ℂ) := by
    unfold h5Dispersion3_dispersionS3MainAll h5Dispersion3_dispersionSMTAll
    rw [← mul_sub]; congr 1
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
    have hqt_ne : (q.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hq1).ne'
    rw [mul_assoc, ← mul_sub]; congr 1
    rw [← dispersion3_bdh_variance_identity N q hq1 α, Finset.sum_mul]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro r₁ _
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro r₂ _
    field_simp [hqt_ne]
  rw [hdiff, norm_mul]
  let V : ℕ → ℝ := fun q => ∑ b ∈ (Finset.range q).filter (fun b => Nat.Coprime b q),
    ‖∑ n ∈ dyadicIoc N, α n * apWeightC (b : ℤ) q n‖ ^ 2
  have hV_nn : ∀ q, 0 ≤ V q := fun q => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsum_bd : ‖∑ q ∈ Qset, ((SwitchSqrt.bumpFun ((q : ℝ) / Q) : ℝ) : ℂ) *
        (∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
          (lam q r₁ * starRingEnd ℂ (lam q r₂) * (((q.totient : ℕ) : ℂ) * (((q * r₁ * r₂).totient : ℕ) : ℂ)) /
            ((((q * r₁).totient : ℕ) : ℂ) * (((q * r₂).totient : ℕ) : ℂ) * ((q * r₁ * r₂ : ℕ) : ℂ)))) *
        ((V q : ℝ) : ℂ)‖ ≤
      (2 / Q) * (∑ r ∈ Rset, ((r.divisors.card : ℝ) ^ B₀) / (r.totient : ℝ)) ^ 2 *
        ∑ q ∈ Finset.Icc 1 X_q, ((q.divisors.card : ℝ) ^ (2 * B₀)) * V q := by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun q hq => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun q _ _ => mul_nonneg (mul_nonneg (div_nonneg (by norm_num) hQ_pos.le) (sq_nonneg _))
          (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (hV_nn q)))))
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
    by_cases hbq : SwitchSqrt.bumpFun ((q : ℝ) / Q) = 0
    · rw [hbq, Complex.ofReal_zero, zero_mul, zero_mul, norm_zero]
      exact mul_nonneg (mul_nonneg (div_nonneg (by norm_num) hQ_pos.le) (sq_nonneg _))
        (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (hV_nn q))
    · have hqlo : Q / 2 < (q : ℝ) := (bumpFun_ne_zero_bounds hQ_pos hbq).1
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (SwitchSqrt.bumpFun_nonneg _), Real.norm_of_nonneg (hV_nn q)]
      have hq_inv : (1 : ℝ) / (q : ℝ) ≤ 2 / Q := by
        rw [div_le_div_iff₀ (by exact_mod_cast hq1) hQ_pos]; linarith
      have hr_bd : ‖∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
            (lam q r₁ * starRingEnd ℂ (lam q r₂) * (((q.totient : ℕ) : ℂ) * (((q * r₁ * r₂).totient : ℕ) : ℂ)) /
              ((((q * r₁).totient : ℕ) : ℂ) * (((q * r₂).totient : ℕ) : ℂ) * ((q * r₁ * r₂ : ℕ) : ℂ)))‖ ≤
          (2 / Q) * ((q.divisors.card : ℝ) ^ (2 * B₀)) *
            (∑ r ∈ Rset, ((r.divisors.card : ℝ) ^ B₀) / (r.totient : ℝ)) ^ 2 := by
        have hsq : (2 / Q) * ((q.divisors.card : ℝ) ^ (2 * B₀)) *
            (∑ r ∈ Rset, ((r.divisors.card : ℝ) ^ B₀) / (r.totient : ℝ)) ^ 2 =
            ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
              (2 / Q) * ((q.divisors.card : ℝ) ^ (2 * B₀)) *
              (((r₁.divisors.card : ℝ) ^ B₀) / (r₁.totient : ℝ)) *
              (((r₂.divisors.card : ℝ) ^ B₀) / (r₂.totient : ℝ)) := by
          rw [sq, Finset.sum_mul, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro r₁ _
          rw [Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro r₂ _; ring
        rw [hsq]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r₁ hr₁ => ?_)
        have hr₁1 : 1 ≤ r₁ := (Finset.mem_Icc.mp (dyadicIoc_subset_Icc_nonneg R (Finset.mem_filter.mp hr₁).1)).1
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r₂ hr₂ => ?_)
        have hr₂1 : 1 ≤ r₂ := (Finset.mem_Icc.mp (dyadicIoc_subset_Icc_nonneg R (Finset.mem_filter.mp hr₂).1)).1
        rw [norm_div, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, starRingEnd_apply, norm_star,
          Complex.norm_natCast, Complex.norm_natCast, Complex.norm_natCast, Complex.norm_natCast, Complex.norm_natCast]
        have hlam_bd := h5Dispersion3_d3_norm_lam_mul_le hB₀ hlam hq1 hr₁1 hr₂1
        have htot := h5Dispersion3_d3_tot_ratio_le hq1 hr₁1 hr₂1
        have hrat_nn : 0 ≤ ((q.totient : ℝ) * ((q * r₁ * r₂).totient : ℝ)) /
            (((q * r₁).totient : ℝ) * ((q * r₂).totient : ℝ) * ((q * r₁ * r₂ : ℕ) : ℝ)) := by positivity
        have hlam_nn : 0 ≤ (q.divisors.card : ℝ) ^ (2 * B₀) * (r₁.divisors.card : ℝ) ^ B₀ * (r₂.divisors.card : ℝ) ^ B₀ :=
          mul_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
            (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        calc ‖lam q r₁‖ * ‖lam q r₂‖ * ((q.totient : ℝ) * ((q * r₁ * r₂).totient : ℝ)) /
              (((q * r₁).totient : ℝ) * ((q * r₂).totient : ℝ) * ((q * r₁ * r₂ : ℕ) : ℝ))
            = (‖lam q r₁‖ * ‖lam q r₂‖) * (((q.totient : ℝ) * ((q * r₁ * r₂).totient : ℝ)) /
                (((q * r₁).totient : ℝ) * ((q * r₂).totient : ℝ) * ((q * r₁ * r₂ : ℕ) : ℝ))) := by ring
          _ ≤ ((q.divisors.card : ℝ) ^ (2 * B₀) * (r₁.divisors.card : ℝ) ^ B₀ * (r₂.divisors.card : ℝ) ^ B₀) *
                (1 / ((q : ℝ) * (r₁.totient : ℝ) * (r₂.totient : ℝ))) :=
              mul_le_mul hlam_bd htot hrat_nn hlam_nn
          _ = (1 / (q : ℝ)) * ((q.divisors.card : ℝ) ^ (2 * B₀)) *
                (((r₁.divisors.card : ℝ) ^ B₀) / (r₁.totient : ℝ)) *
                (((r₂.divisors.card : ℝ) ^ B₀) / (r₂.totient : ℝ)) := by ring
          _ ≤ (2 / Q) * ((q.divisors.card : ℝ) ^ (2 * B₀)) *
                (((r₁.divisors.card : ℝ) ^ B₀) / (r₁.totient : ℝ)) *
                (((r₂.divisors.card : ℝ) ^ B₀) / (r₂.totient : ℝ)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq_inv
                (Real.rpow_nonneg (Nat.cast_nonneg _) _))
                (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _)))
                (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _))
      have hstep := mul_le_mul_of_nonneg_right
        ((mul_le_of_le_one_left (norm_nonneg _) (SwitchSqrt.bumpFun_le_one ((q : ℝ) / Q))).trans hr_bd) (hV_nn q)
      exact hstep.trans_eq (by ring)
  have hbdh_app : (∑ q ∈ Finset.Icc 1 X_q, ((q.divisors.card : ℝ) ^ (2 * B₀)) * V q) ≤
      C_bdh * N ^ 2 / (Real.log N) ^ A_bdh :=
    hbdh N hN16 X_q (by omega) hXq_bd α (divisorBounded_mono (by linarith) hα) (siegelWalfiszAt_mono (by linarith) hsw)
  have hlog_conv : (Real.log x) ^ (2 * 2 ^ kB + 2) / (Real.log N) ^ A_bdh ≤
      C_N ^ A_bdh / (Real.log x) ^ (2 * A) := by
    have hlogx_pos : 0 < Real.log x := by linarith
    rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hlogN_pos _) (Real.rpow_pos_of_pos hlogx_pos _)]
    calc (Real.log x) ^ (2 * 2 ^ kB + 2) * (Real.log x) ^ (2 * A)
        = (Real.log x) ^ A_bdh := by
          rw [← Real.rpow_natCast, ← Real.rpow_add hlogx_pos, hAbdh]
          congr 1; push_cast; ring
      _ ≤ (C_N * Real.log N) ^ A_bdh :=
          Real.rpow_le_rpow hlogx_pos.le hlogN_ge hAbdh_pos.le
      _ = C_N ^ A_bdh * (Real.log N) ^ A_bdh :=
          Real.mul_rpow (by linarith) hlogN_pos.le
  have hcomb := mul_le_mul hMbh (hsum_bd.trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _)) hsum_r 2) (by positivity))
    hbdh_app (Finset.sum_nonneg fun _ _ => mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (hV_nn _)) (by positivity)))
    (norm_nonneg _) (by positivity)
  refine hcomb.trans ?_
  have hrew : 2 * M * ((2 / Q) * (2 * (4 * Real.log x) ^ (2 ^ kB + 1)) ^ 2 * (C_bdh * N ^ 2 / (Real.log N) ^ A_bdh)) =
      (16 * C_bdh * (4 : ℝ) ^ (2 * 2 ^ kB + 2)) * (M * N ^ 2 / Q) *
        ((Real.log x) ^ (2 * 2 ^ kB + 2) / (Real.log N) ^ A_bdh) := by
    have h4 : ((4 * Real.log x) ^ (2 ^ kB + 1)) ^ 2 = (4 : ℝ) ^ (2 * 2 ^ kB + 2) * (Real.log x) ^ (2 * 2 ^ kB + 2) := by
      rw [← pow_mul, mul_pow, show (2 ^ kB + 1) * 2 = 2 * 2 ^ kB + 2 by ring]
    rw [mul_pow, h4]; ring
  rw [hrew]
  calc (16 * C_bdh * (4 : ℝ) ^ (2 * 2 ^ kB + 2)) * (M * N ^ 2 / Q) *
          ((Real.log x) ^ (2 * 2 ^ kB + 2) / (Real.log N) ^ A_bdh)
      ≤ (16 * C_bdh * (4 : ℝ) ^ (2 * 2 ^ kB + 2)) * (M * N ^ 2 / Q) * (C_N ^ A_bdh / (Real.log x) ^ (2 * A)) :=
        mul_le_mul_of_nonneg_left hlog_conv (by positivity)
    _ = (16 * C_bdh * (4 : ℝ) ^ (2 * 2 ^ kB + 2) * C_N ^ A_bdh) * M * N ^ 2 / (Q * (Real.log x) ^ (2 * A)) := by ring


end Dispersion3
end
end Conjectures.Goldbach.Maynard11over21
