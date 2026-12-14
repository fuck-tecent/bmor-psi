import Mathlib
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.Interface
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.PrepLemmas
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TripleDivisorFSum
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TripleDivisorCorrelation
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TripleDivisorSmooth



















namespace Conjectures.Goldbach.Maynard11over21.TripleDivisor

open Finset
open scoped BigOperators Classical

noncomputable section




def Fsum0 (q : ℕ) (h₁ h₂ h₃ a : ZMod q) : ℂ :=
  if hq : q = 0 then 0 else
    letI : NeZero q := ⟨hq⟩
    Fsum h₁ h₂ h₃ a

lemma Fsum0_eq {q : ℕ} [NeZero q] (h₁ h₂ h₃ a : ZMod q) :
    Fsum0 q h₁ h₂ h₃ a = Fsum h₁ h₂ h₃ a := by
  unfold Fsum0; simp [NeZero.ne q]


def Kl30 (q : ℕ) (a : ZMod q) : ℂ :=
  if hq : q = 0 then 0 else
    letI : NeZero q := ⟨hq⟩
    Kl3 a

lemma Kl30_eq {q : ℕ} [NeZero q] (a : ZMod q) :
    Kl30 q a = Kl3 a := by
  unfold Kl30; simp [NeZero.ne q]

private lemma complex_sub_add_split (x y z : ℂ) : x - z = (x - (y + z)) + y := by ring
private lemma complex_four_split (a b c d e f : ℂ) :
    (a - b) - f = (a - (c + d)) + (c - b) + (d - e) + (e - f) := by ring
private lemma complex_tele3 (t₁ t₂ t₃ m₁ m₂ m₃ : ℂ) :
    t₁ * t₂ * t₃ - m₁ * m₂ * m₃ = (t₁ - m₁) * t₂ * t₃ + m₁ * (t₂ - m₂) * t₃ + m₁ * m₂ * (t₃ - m₃) := by ring
private lemma complex_tele2 (c t₂ t₃ m₂ m₃ : ℂ) :
    c * t₂ * t₃ - c * m₂ * m₃ = c * ((t₂ - m₂) * t₃ + m₂ * (t₃ - m₃)) := by ring

lemma h5TripleDivisorCompletion_isUnit_intCast_of_coprime' {q : ℕ} [NeZero q] {a : ℤ}
    (ha : Nat.Coprime a.natAbs q) : IsUnit (a : ZMod q) := by
  have hu : IsUnit (a.natAbs : ZMod q) := (ZMod.isUnit_iff_coprime a.natAbs q).mpr ha
  rcases Int.natAbs_eq a with h | h
  · have hcast : (a : ZMod q) = (a.natAbs : ZMod q) := by
      conv_lhs => rw [h]
      exact Int.cast_natCast a.natAbs
    exact hcast ▸ hu
  · have hcast : (a : ZMod q) = -(a.natAbs : ZMod q) := by
      conv_lhs => rw [h]
      simp only [Int.cast_neg, Int.cast_natCast]
    exact hcast ▸ hu.neg

private lemma ramanujanSum_mul_unit {q : ℕ} [NeZero q] (b : ZMod q) (u : (ZMod q)ˣ) :
    ramanujanSum (b * (u : ZMod q)) = ramanujanSum b := by
  unfold ramanujanSum
  have heq : (fun x : (ZMod q)ˣ => eZMod (b * (u : ZMod q) * (x : ZMod q))) =
      (fun x : (ZMod q)ˣ => eZMod (b * ((u * x : (ZMod q)ˣ) : ZMod q))) := by
    ext x; simp only [Units.val_mul, mul_assoc]
  rw [heq]
  exact Equiv.sum_comp (Equiv.mulLeft u) (fun y : (ZMod q)ˣ => eZMod (b * (y : ZMod q)))

private lemma gcd_zmod_intCast_val {q : ℕ} [NeZero q] (h : ℤ) :
    Nat.gcd (h : ZMod q).val q = Int.gcd h q := by
  have hcast_eq : (((h : ZMod q).val : ℕ) : ZMod q) = (h : ZMod q) := ZMod.natCast_zmod_val _
  have hq_dvd : (q : ℤ) ∣ (((h : ZMod q).val : ℕ) : ℤ) - h := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [Int.cast_sub, Int.cast_natCast, hcast_eq, sub_self]
  refine Nat.dvd_antisymm ?_ ?_
  · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
    have hd1 : Nat.gcd (h : ZMod q).val q ∣ (h : ZMod q).val := Nat.gcd_dvd_left _ _
    have hd2 : Nat.gcd (h : ZMod q).val q ∣ q := Nat.gcd_dvd_right _ _
    have hzd1 : ((Nat.gcd (h : ZMod q).val q : ℕ) : ℤ) ∣ (((h : ZMod q).val : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.mpr hd1
    have hzd2 : ((Nat.gcd (h : ZMod q).val q : ℕ) : ℤ) ∣ (((h : ZMod q).val : ℕ) : ℤ) - h :=
      (Int.natCast_dvd_natCast.mpr hd2).trans hq_dvd
    have hzh : ((Nat.gcd (h : ZMod q).val q : ℕ) : ℤ) ∣ h := by
      have := dvd_sub hzd1 hzd2; simpa using this
    exact Int.natCast_dvd.mp hzh
  · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
    have hd1 : Int.gcd h q ∣ h.natAbs := Nat.gcd_dvd_left _ _
    have hd2 : Int.gcd h q ∣ q := Nat.gcd_dvd_right _ _
    have hzh : ((Int.gcd h q : ℕ) : ℤ) ∣ h := Int.natCast_dvd.mpr hd1
    have hzd2 : ((Int.gcd h q : ℕ) : ℤ) ∣ (((h : ZMod q).val : ℕ) : ℤ) - h :=
      (Int.natCast_dvd_natCast.mpr hd2).trans hq_dvd
    have hzv : ((Int.gcd h q : ℕ) : ℤ) ∣ (((h : ZMod q).val : ℕ) : ℤ) := by
      have := dvd_add hzd2 hzh; simpa using this
    exact Int.natCast_dvd_natCast.mp hzv

private lemma norm_ramanujanSum_intCast_mul_unit {q : ℕ} [NeZero q] (h : ℤ) (u : (ZMod q)ˣ) :
    ‖ramanujanSum ((h : ZMod q) * (u : ZMod q))‖ ≤ (Int.gcd h q : ℝ) := by
  rw [ramanujanSum_mul_unit]
  have h1 := norm_ramanujanSum_le_gcd (h : ZMod q)
  rwa [gcd_zmod_intCast_val h] at h1

private lemma sum_gcd_Icc_le {q : ℕ} (hq : 1 ≤ q) (H : ℕ) :
    (∑ k ∈ Finset.Icc 1 H, (Nat.gcd k q : ℝ)) ≤ (H : ℝ) * (q.divisors.card : ℝ) := by
  have hterm (k : ℕ) : (Nat.gcd k q : ℝ) ≤ ∑ d ∈ q.divisors, if d ∣ k then (d : ℝ) else 0 := by
    have hmem : Nat.gcd k q ∈ q.divisors :=
      Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right k q, by omega⟩
    have hle := Finset.single_le_sum (f := fun d => if d ∣ k then (d : ℝ) else 0)
      (fun d _ => by split_ifs; exact Nat.cast_nonneg d; exact le_rfl) hmem
    simpa only [Nat.gcd_dvd_left k q, ↓reduceIte] using hle
  calc
    (∑ k ∈ Finset.Icc 1 H, (Nat.gcd k q : ℝ))
      ≤ ∑ k ∈ Finset.Icc 1 H, ∑ d ∈ q.divisors, if d ∣ k then (d : ℝ) else 0 :=
        sum_le_sum fun k _ => hterm k
    _ = ∑ d ∈ q.divisors, ∑ k ∈ Finset.Icc 1 H, if d ∣ k then (d : ℝ) else 0 := sum_comm
    _ ≤ ∑ _d ∈ q.divisors, (H : ℝ) := by
        refine sum_le_sum fun d hd => ?_
        have hdvd := (Nat.mem_divisors.mp hd).1
        have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (by omega)
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        have hcard : ((Finset.Icc 1 H).filter (fun k => d ∣ k)).card ≤ H / d := by
          have hmaps : ((Finset.Icc 1 H).filter (fun k => d ∣ k)).image (fun k => k / d) ⊆
              Finset.Icc 1 (H / d) := by
            intro t ht
            obtain ⟨k, hk, rfl⟩ := mem_image.mp ht
            obtain ⟨hkI, hdk⟩ := mem_filter.mp hk
            obtain ⟨hk1, hkH⟩ := mem_Icc.mp hkI
            refine mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hdk) hdpos,
              Nat.div_le_div_right hkH⟩
          have hinj : Set.InjOn (fun k => k / d) (((Finset.Icc 1 H).filter (fun k => d ∣ k)) : Set ℕ) := by
            intro x hx y hy h
            dsimp only at h
            rw [← Nat.mul_div_cancel' (mem_filter.mp hx).2,
                ← Nat.mul_div_cancel' (mem_filter.mp hy).2, h]
          rw [← card_image_of_injOn hinj]
          exact (card_le_card hmaps).trans_eq (by simp)
        have hnat : ((Finset.Icc 1 H).filter (fun k => d ∣ k)).card * d ≤ H :=
          (Nat.mul_le_mul_right d hcard).trans (Nat.div_mul_le_self H d)
        exact_mod_cast hnat
    _ = (H : ℝ) * (q.divisors.card : ℝ) := by rw [sum_const, nsmul_eq_mul]; ring


def nzIcc (H : ℕ) : Finset ℤ :=
  (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h => h ≠ 0)

lemma sum_nzIcc_eq_two_signs (H : ℕ) (f : ℤ → ℂ) :
    (∑ h ∈ nzIcc H, f h) =
      ∑ σ ∈ ({(-1 : ℤ), 1} : Finset ℤ), ∑ k ∈ Finset.Icc 1 H, f (σ * (k : ℤ)) := by
  have hpair : ({(-1 : ℤ), 1} : Finset ℤ) = insert (-1 : ℤ) {(1 : ℤ)} := rfl
  rw [hpair, sum_insert (by norm_num), sum_singleton]
  have hpos : nzIcc H = (Finset.Icc 1 H).image (fun k : ℕ => -(k : ℤ)) ∪
      (Finset.Icc 1 H).image (fun k : ℕ => (k : ℤ)) := by
    ext h
    simp only [nzIcc, mem_filter, mem_Icc, mem_union, mem_image]
    constructor
    · rintro ⟨⟨hlo, hhi⟩, hne⟩
      by_cases hlt : h < 0
      · left; exact ⟨h.natAbs, ⟨by omega, by omega⟩, by omega⟩
      · right; exact ⟨h.natAbs, ⟨by omega, by omega⟩, by omega⟩
    · rintro (⟨k, ⟨hk1, hkH⟩, rfl⟩ | ⟨k, ⟨hk1, hkH⟩, rfl⟩) <;> refine ⟨⟨by omega, by omega⟩, by omega⟩
  have hdisj : Disjoint ((Finset.Icc 1 H).image (fun k : ℕ => -(k : ℤ)))
      ((Finset.Icc 1 H).image (fun k : ℕ => (k : ℤ))) := by
    rw [disjoint_left]
    intro h h1 h2
    obtain ⟨k₁, hk1, rfl⟩ := mem_image.mp h1
    obtain ⟨k₂, hk2, heq⟩ := mem_image.mp h2
    have a1 := (mem_Icc.mp hk1).1; have a2 := (mem_Icc.mp hk2).1; omega
  rw [hpos, sum_union hdisj,
    sum_image (f := f) (fun x _ y _ h => by omega),
    sum_image (f := f) (fun x _ y _ h => by omega)]
  refine congrArg₂ (· + ·) (sum_congr rfl fun k _ => by simp) (sum_congr rfl fun k _ => by simp)

private lemma sum_nzIcc_gcd_le {q : ℕ} (hq : 1 ≤ q) (H : ℕ) :
    (∑ h ∈ nzIcc H, (Int.gcd h q : ℝ)) ≤ 2 * (H : ℝ) * (q.divisors.card : ℝ) := by
  have hsplit : (∑ h ∈ nzIcc H, (Int.gcd h q : ℝ)) =
      (∑ k ∈ Finset.Icc 1 H, (Nat.gcd k q : ℝ)) + (∑ k ∈ Finset.Icc 1 H, (Nat.gcd k q : ℝ)) := by
    have hpos : nzIcc H = (Finset.Icc 1 H).image (fun k : ℕ => -(k : ℤ)) ∪
        (Finset.Icc 1 H).image (fun k : ℕ => (k : ℤ)) := by
      ext h
      simp only [nzIcc, mem_filter, mem_Icc, mem_union, mem_image]
      constructor
      · rintro ⟨⟨hlo, hhi⟩, hne⟩
        by_cases hlt : h < 0
        · left; exact ⟨h.natAbs, ⟨by omega, by omega⟩, by omega⟩
        · right; exact ⟨h.natAbs, ⟨by omega, by omega⟩, by omega⟩
      · rintro (⟨k, ⟨hk1, hkH⟩, rfl⟩ | ⟨k, ⟨hk1, hkH⟩, rfl⟩) <;> refine ⟨⟨by omega, by omega⟩, by omega⟩
    have hdisj : Disjoint ((Finset.Icc 1 H).image (fun k : ℕ => -(k : ℤ)))
        ((Finset.Icc 1 H).image (fun k : ℕ => (k : ℤ))) := by
      rw [disjoint_left]
      intro h h1 h2
      obtain ⟨k₁, hk1, rfl⟩ := mem_image.mp h1
      obtain ⟨k₂, hk2, heq⟩ := mem_image.mp h2
      have a1 := (mem_Icc.mp hk1).1; have a2 := (mem_Icc.mp hk2).1; omega
    rw [hpos, sum_union hdisj,
      sum_image (f := fun h : ℤ => (Int.gcd h q : ℝ)) (fun x _ y _ h => by omega),
      sum_image (f := fun h : ℤ => (Int.gcd h q : ℝ)) (fun x _ y _ h => by omega)]
    refine congrArg₂ (· + ·) ?_ ?_ <;> refine sum_congr rfl fun k _ => ?_
    · simp [Int.gcd]
    · simp [Int.gcd]
  rw [hsplit]
  have h1 := sum_gcd_Icc_le hq H
  linarith

private lemma card_nzIcc (H : ℕ) : (nzIcc H).card = 2 * H := by
  have hpos : nzIcc H = (Finset.Icc 1 H).image (fun k : ℕ => -(k : ℤ)) ∪
      (Finset.Icc 1 H).image (fun k : ℕ => (k : ℤ)) := by
    ext h
    simp only [nzIcc, mem_filter, mem_Icc, mem_union, mem_image]
    constructor
    · rintro ⟨⟨hlo, hhi⟩, hne⟩
      by_cases hlt : h < 0
      · left; exact ⟨h.natAbs, ⟨by omega, by omega⟩, by omega⟩
      · right; exact ⟨h.natAbs, ⟨by omega, by omega⟩, by omega⟩
    · rintro (⟨k, ⟨hk1, hkH⟩, rfl⟩ | ⟨k, ⟨hk1, hkH⟩, rfl⟩) <;> refine ⟨⟨by omega, by omega⟩, by omega⟩
  have hdisj : Disjoint ((Finset.Icc 1 H).image (fun k : ℕ => -(k : ℤ)))
      ((Finset.Icc 1 H).image (fun k : ℕ => (k : ℤ))) := by
    rw [disjoint_left]
    intro h h1 h2
    obtain ⟨k₁, hk1, rfl⟩ := mem_image.mp h1
    obtain ⟨k₂, hk2, heq⟩ := mem_image.mp h2
    have a1 := (mem_Icc.mp hk1).1; have a2 := (mem_Icc.mp hk2).1; omega
  rw [hpos, card_union_of_disjoint hdisj,
    card_image_of_injOn (fun x _ y _ h => by omega),
    card_image_of_injOn (fun x _ y _ h => by omega)]
  simp; omega

private lemma norm_trapBumpC_le_one {A B Δ : ℝ} (hAB : A ≤ B) (hΔ : 0 < Δ) (t : ℝ) :
    ‖trapBumpC A B Δ t‖ ≤ 1 := by
  unfold trapBumpC
  rw [Complex.norm_real, Real.norm_of_nonneg (trapBump_nonneg hAB hΔ t)]
  exact trapBump_le_one hAB hΔ t

private lemma norm_trapHat_le {M_sh : ℝ} (hM : ∀ (r Δ : ℝ), 0 < Δ → ∀ ξ, ‖shiftBumpHat r Δ ξ‖ ≤ M_sh)
    {A B Δ : ℝ} (hAB : A ≤ B) (hΔ : 0 < Δ) (ξ : ℝ) :
    ‖trapHat A B Δ ξ‖ ≤ M_sh * (B - A + 4 * Δ) := by
  unfold trapHat
  have hbm1 : 1 ≤ bumpMass := bumpMass_bounds.1
  have hbm_pos : 0 < bumpMass := bumpMass_pos
  have hM_nn : 0 ≤ M_sh := (norm_nonneg _).trans (hM 0 Δ hΔ 0)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := A - 2 * Δ) (b := B + 2 * Δ) (C := M_sh) (fun s _ => hM (s - 3 * Δ / 2) Δ hΔ ξ)
  have hlen : |(B + 2 * Δ) - (A - 2 * Δ)| = B - A + 4 * Δ := by
    rw [abs_of_nonneg (by linarith)]; ring
  rw [hlen] at hint
  have hinv : 1 / bumpMass ≤ 1 := (div_le_one hbm_pos).mpr hbm1
  calc
    (1 / bumpMass) * ‖∫ s in (A - 2 * Δ)..(B + 2 * Δ), shiftBumpHat (s - 3 * Δ / 2) Δ ξ‖
      ≤ 1 * (M_sh * (B - A + 4 * Δ)) :=
        mul_le_mul hinv hint (norm_nonneg _) zero_le_one
    _ = M_sh * (B - A + 4 * Δ) := one_mul _

lemma h5TripleDivisorCompletion_norm_Fsum_le {q : ℕ} [NeZero q] (h₁ h₂ h₃ a : ZMod q) :
    ‖Fsum h₁ h₂ h₃ a‖ ≤ (q : ℝ) ^ 2 := by
  unfold Fsum
  split_ifs with ha
  · unfold Ksum
    calc
      ‖∑ x : (ZMod q)ˣ, ∑ y : (ZMod q)ˣ,
          eZMod (h₁ * (x : ZMod q) + h₂ * (y : ZMod q) +
            h₃ * a * (((x * y)⁻¹ : (ZMod q)ˣ) : ZMod q))‖
        ≤ ∑ _x : (ZMod q)ˣ, ∑ _y : (ZMod q)ˣ, (1 : ℝ) := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun _ _ => ?_)
          refine (norm_sum_le _ _).trans (sum_le_sum fun _ _ => ?_)
          rw [norm_eZMod]
      _ = ((Fintype.card (ZMod q)ˣ : ℕ) : ℝ) ^ 2 := by
          simp only [sum_const, card_univ, nsmul_eq_mul, mul_one, sq]
      _ ≤ (q : ℝ) ^ 2 := by
          rw [ZMod.card_units_eq_totient]
          exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.totient_le q) 2
  · rw [norm_zero]; positivity

private lemma Fsum_eq_double_inv_units {q : ℕ} [NeZero q] (h₁ h₂ h₃ : ZMod q) (a : (ZMod q)ˣ) :
    Fsum h₁ h₂ h₃ (a : ZMod q) =
      ∑ u₃ : (ZMod q)ˣ, ∑ u₂ : (ZMod q)ˣ,
        eZMod ((h₁ * (a : ZMod q) * ((u₃⁻¹ : (ZMod q)ˣ) : ZMod q)) * ((u₂⁻¹ : (ZMod q)ˣ) : ZMod q) +
          h₂ * (u₂ : ZMod q) + h₃ * (u₃ : ZMod q)) := by
  rw [Fsum_eq_triple_units]
  rw [sum_comm]
  have h1 :
      (∑ b₂ : (ZMod q)ˣ, ∑ b₁ : (ZMod q)ˣ, ∑ b₃ : (ZMod q)ˣ,
        if ((b₁ * b₂ * b₃ : (ZMod q)ˣ) : ZMod q) = (a : ZMod q) then
          eZMod (h₁ * (b₁ : ZMod q) + h₂ * (b₂ : ZMod q) + h₃ * (b₃ : ZMod q)) else 0) =
      ∑ b₂ : (ZMod q)ˣ, ∑ b₃ : (ZMod q)ˣ, ∑ b₁ : (ZMod q)ˣ,
        if ((b₁ * b₂ * b₃ : (ZMod q)ˣ) : ZMod q) = (a : ZMod q) then
          eZMod (h₁ * (b₁ : ZMod q) + h₂ * (b₂ : ZMod q) + h₃ * (b₃ : ZMod q)) else 0 :=
    sum_congr rfl fun _ _ => sum_comm
  rw [h1, sum_comm]
  refine sum_congr rfl fun u₃ _ => sum_congr rfl fun u₂ _ => ?_
  let w : (ZMod q)ˣ := a * u₃⁻¹ * u₂⁻¹
  have hw (b₁ : (ZMod q)ˣ) :
      (((b₁ * u₂ * u₃ : (ZMod q)ˣ) : ZMod q) = (a : ZMod q)) ↔ b₁ = w := by
    rw [Units.val_inj]
    constructor
    · intro h
      calc b₁ = (b₁ * u₂ * u₃) * u₃⁻¹ * u₂⁻¹ := by group
        _ = a * u₃⁻¹ * u₂⁻¹ := by rw [h]
    · intro h; subst h; dsimp only [w]; group
  simp_rw [hw]
  rw [sum_ite_eq']
  simp only [mem_univ, ↓reduceIte]
  congr 1
  simp only [w, Units.val_mul]
  ring

lemma h5TripleDivisorCompletion_continuous_shiftBumpHat_s (Δ ξ : ℝ) :
    Continuous (fun s : ℝ => shiftBumpHat (s - 3 * Δ / 2) Δ ξ) := by
  unfold shiftBumpHat SwitchSqrt.eC
  fun_prop

private lemma integral_sum_finset' {ι : Type*} (s : Finset ι) (a b : ℝ) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert k t hkt ih =>
    have hfn : (fun x => ∑ i ∈ insert k t, f i x) = fun x => f k x + ∑ i ∈ t, f i x := by
      ext x; exact sum_insert hkt
    rw [hfn, sum_insert hkt]
    have htk := hf k (mem_insert_self _ _)
    have htt : IntervalIntegrable (fun x => ∑ i ∈ t, f i x) MeasureTheory.volume a b := by
      clear ih hfn hkt htk
      induction t using Finset.induction_on with
      | empty => simp
      | insert j u hju ihu =>
        have hfn' : (fun x => ∑ i ∈ insert j u, f i x) = fun x => f j x + ∑ i ∈ u, f i x := by
          ext x; exact sum_insert hju
        rw [hfn']
        exact (hf j (mem_insert_of_mem (mem_insert_self _ _))).add
          (ihu fun i hi => hf i (by
            rcases mem_insert.mp hi with rfl | h'
            · exact mem_insert_self _ _
            · exact mem_insert_of_mem (mem_insert_of_mem h')))
    rw [intervalIntegral.integral_add htk htt, ih fun i hi => hf i (mem_insert_of_mem hi)]

lemma h5TripleDivisorCompletion_sum_three_integrals_eq {ι : Type*} (I : Finset ι)
    (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ)
    (w₁ w₂ w₃ : ι → ℝ → ℂ) (F : ι → ℂ)
    (hc₁ : ∀ x ∈ I, Continuous (w₁ x))
    (hc₂ : ∀ x ∈ I, Continuous (w₂ x))
    (hc₃ : ∀ x ∈ I, Continuous (w₃ x)) :
    (∑ x ∈ I, (∫ s₁ in a₁..b₁, w₁ x s₁) * (∫ s₂ in a₂..b₂, w₂ x s₂) *
        (∫ s₃ in a₃..b₃, w₃ x s₃) * F x) =
      ∫ s₁ in a₁..b₁, ∫ s₂ in a₂..b₂, ∫ s₃ in a₃..b₃,
        ∑ x ∈ I, w₁ x s₁ * w₂ x s₂ * w₃ x s₃ * F x := by
  have hi3 (s₁ s₂ : ℝ) :
      (∫ s₃ in a₃..b₃, ∑ x ∈ I, w₁ x s₁ * w₂ x s₂ * w₃ x s₃ * F x) =
      ∑ x ∈ I, w₁ x s₁ * w₂ x s₂ * (∫ s₃ in a₃..b₃, w₃ x s₃) * F x := by
    have hsum := integral_sum_finset' I a₃ b₃
      (fun x s₃ => w₁ x s₁ * w₂ x s₂ * w₃ x s₃ * F x)
      (fun x hx => ((continuous_const.mul (hc₃ x hx)).mul continuous_const).intervalIntegrable _ _)
    rw [hsum]
    refine sum_congr rfl fun x _ => ?_
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
  have hi2 (s₁ : ℝ) :
      (∫ s₂ in a₂..b₂, ∑ x ∈ I, w₁ x s₁ * w₂ x s₂ * (∫ s₃ in a₃..b₃, w₃ x s₃) * F x) =
      ∑ x ∈ I, w₁ x s₁ * (∫ s₂ in a₂..b₂, w₂ x s₂) * (∫ s₃ in a₃..b₃, w₃ x s₃) * F x := by
    have hsum := integral_sum_finset' I a₂ b₂
      (fun x s₂ => w₁ x s₁ * w₂ x s₂ * (∫ s₃ in a₃..b₃, w₃ x s₃) * F x)
      (fun x hx => (((continuous_const.mul (hc₂ x hx)).mul continuous_const).mul continuous_const).intervalIntegrable _ _)
    rw [hsum]
    refine sum_congr rfl fun x _ => ?_
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_const_mul]
  have hi1 :
      (∫ s₁ in a₁..b₁, ∑ x ∈ I, w₁ x s₁ * (∫ s₂ in a₂..b₂, w₂ x s₂) *
          (∫ s₃ in a₃..b₃, w₃ x s₃) * F x) =
      ∑ x ∈ I, (∫ s₁ in a₁..b₁, w₁ x s₁) * (∫ s₂ in a₂..b₂, w₂ x s₂) *
          (∫ s₃ in a₃..b₃, w₃ x s₃) * F x := by
    have hsum := integral_sum_finset' I a₁ b₁
      (fun x s₁ => w₁ x s₁ * (∫ s₂ in a₂..b₂, w₂ x s₂) * (∫ s₃ in a₃..b₃, w₃ x s₃) * F x)
      (fun x hx => (((hc₁ x hx).mul continuous_const).mul continuous_const).mul continuous_const |>.intervalIntegrable _ _)
    rw [hsum]
    refine sum_congr rfl fun x _ => ?_
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_mul_const]
  symm
  calc
    (∫ s₁ in a₁..b₁, ∫ s₂ in a₂..b₂, ∫ s₃ in a₃..b₃, ∑ x ∈ I, w₁ x s₁ * w₂ x s₂ * w₃ x s₃ * F x)
      = ∫ s₁ in a₁..b₁, ∫ s₂ in a₂..b₂, ∑ x ∈ I, w₁ x s₁ * w₂ x s₂ * (∫ s₃ in a₃..b₃, w₃ x s₃) * F x := by
          refine intervalIntegral.integral_congr fun s₁ _ => intervalIntegral.integral_congr fun s₂ _ => hi3 s₁ s₂
    _ = ∫ s₁ in a₁..b₁, ∑ x ∈ I, w₁ x s₁ * (∫ s₂ in a₂..b₂, w₂ x s₂) * (∫ s₃ in a₃..b₃, w₃ x s₃) * F x := by
          refine intervalIntegral.integral_congr fun s₁ _ => hi2 s₁
    _ = _ := hi1

lemma h5TripleDivisorCompletion_norm_three_integrals_le {a₁ b₁ a₂ b₂ a₃ b₃ M : ℝ}
    (h1 : a₁ ≤ b₁) (h2 : a₂ ≤ b₂) (h3 : a₃ ≤ b₃) (_hM : 0 ≤ M)
    (G : ℝ → ℝ → ℝ → ℂ)
    (hbd : ∀ s₁ ∈ Set.Icc a₁ b₁, ∀ s₂ ∈ Set.Icc a₂ b₂, ∀ s₃ ∈ Set.Icc a₃ b₃, ‖G s₁ s₂ s₃‖ ≤ M) :
    ‖∫ s₁ in a₁..b₁, ∫ s₂ in a₂..b₂, ∫ s₃ in a₃..b₃, G s₁ s₂ s₃‖ ≤
      (b₁ - a₁) * (b₂ - a₂) * (b₃ - a₃) * M := by
  have hb3 : ∀ s₁ ∈ Set.Icc a₁ b₁, ∀ s₂ ∈ Set.Icc a₂ b₂,
      ‖∫ s₃ in a₃..b₃, G s₁ s₂ s₃‖ ≤ M * (b₃ - a₃) := by
    intro s₁ hs₁ s₂ hs₂
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := a₃) (b := b₃) (C := M)
      (fun s₃ hs₃ => hbd s₁ hs₁ s₂ hs₂ s₃ (by rw [Set.uIoc_of_le h3] at hs₃; exact ⟨hs₃.1.le, hs₃.2⟩))
    rwa [abs_of_nonneg (by linarith)] at h
  have hb2 : ∀ s₁ ∈ Set.Icc a₁ b₁,
      ‖∫ s₂ in a₂..b₂, ∫ s₃ in a₃..b₃, G s₁ s₂ s₃‖ ≤ M * (b₃ - a₃) * (b₂ - a₂) := by
    intro s₁ hs₁
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := a₂) (b := b₂)
      (C := M * (b₃ - a₃))
      (fun s₂ hs₂ => hb3 s₁ hs₁ s₂ (by rw [Set.uIoc_of_le h2] at hs₂; exact ⟨hs₂.1.le, hs₂.2⟩))
    rwa [abs_of_nonneg (by linarith)] at h
  have hb1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := a₁) (b := b₁)
    (C := M * (b₃ - a₃) * (b₂ - a₂))
    (fun s₁ hs₁ => hb2 s₁ (by rw [Set.uIoc_of_le h1] at hs₁; exact ⟨hs₁.1.le, hs₁.2⟩))
  rw [abs_of_nonneg (by linarith)] at hb1
  linarith

lemma h5TripleDivisorCompletion_rescaled_shiftBumpHat_C2 {M_sh : ℝ} (hM_pos : 0 < M_sh)
    {r Δ R : ℝ} (hΔ : 0 < Δ) (hR : 0 < R) (hrR : |r| + Δ ≤ R)
    (hcd : ContDiff ℝ 2 (shiftBumpHat r Δ))
    (hb0 : ∀ ξ, ‖shiftBumpHat r Δ ξ‖ ≤ M_sh)
    (hb1 : ∀ ξ, ‖deriv (shiftBumpHat r Δ) ξ‖ ≤ M_sh * (|r| + Δ))
    (hb2 : ∀ ξ, ‖deriv (deriv (shiftBumpHat r Δ)) ξ‖ ≤ M_sh * (|r| + Δ) ^ 2)
    {σ : ℤ} (hσ : σ = -1 ∨ σ = 1) :
    let w (ξ : ℝ) : ℂ := shiftBumpHat r Δ ((σ : ℝ) * (ξ / R))
    ContDiff ℝ 2 w ∧
    (∀ ξ, ‖w ξ‖ ≤ M_sh) ∧
    (∀ ξ, ‖deriv w ξ‖ ≤ M_sh) ∧
    (∀ ξ, ‖deriv (deriv w) ξ‖ ≤ M_sh) := by
  intro w
  let γ : ℝ := (σ : ℝ) / R
  have hγ_abs : |γ| = 1 / R := by
    dsimp only [γ]
    rw [abs_div, abs_of_pos hR]
    rcases hσ with rfl | rfl <;> norm_num
  have hw_eq : w = fun ξ => shiftBumpHat r Δ (γ * ξ) := by
    ext ξ; dsimp only [w, γ]; congr 1; ring
  have hcd_w : ContDiff ℝ 2 w := by
    rw [hw_eq]; exact hcd.comp (contDiff_const.mul contDiff_id)
  have hcd1 : ContDiff ℝ 1 (deriv (shiftBumpHat r Δ)) := (contDiff_succ_iff_deriv.mp hcd).2.2
  have hd1 (ξ : ℝ) : deriv w ξ = (γ : ℂ) * deriv (shiftBumpHat r Δ) (γ * ξ) := by
    rw [hw_eq]
    have hdiff : HasDerivAt (shiftBumpHat r Δ) (deriv (shiftBumpHat r Δ) (γ * ξ)) (γ * ξ) :=
      ((hcd.differentiable (by norm_num)).differentiableAt).hasDerivAt
    have haff : HasDerivAt (fun x : ℝ => γ * x) γ ξ := by
      simpa only [mul_one] using (hasDerivAt_id' ξ).const_mul γ
    simpa [Function.comp_def, Complex.real_smul] using (hdiff.scomp ξ haff).deriv
  have hd2 (ξ : ℝ) : deriv (deriv w) ξ = (γ : ℂ) ^ 2 * deriv (deriv (shiftBumpHat r Δ)) (γ * ξ) := by
    have hfn : deriv w = fun x => (γ : ℂ) * deriv (shiftBumpHat r Δ) (γ * x) := funext hd1
    rw [hfn]
    have hdiff : HasDerivAt (deriv (shiftBumpHat r Δ))
        (deriv (deriv (shiftBumpHat r Δ)) (γ * ξ)) (γ * ξ) :=
      ((hcd1.differentiable (by norm_num)).differentiableAt).hasDerivAt
    have haff : HasDerivAt (fun x : ℝ => γ * x) γ ξ := by
      simpa only [mul_one] using (hasDerivAt_id' ξ).const_mul γ
    have h1 : HasDerivAt (fun x => deriv (shiftBumpHat r Δ) (γ * x))
        ((γ : ℂ) * deriv (deriv (shiftBumpHat r Δ)) (γ * ξ)) ξ := by
      simpa [Function.comp_def, Complex.real_smul] using hdiff.scomp ξ haff
    rw [(h1.const_mul (γ : ℂ)).deriv]; ring
  refine ⟨hcd_w, fun ξ => hb0 _, fun ξ => ?_, fun ξ => ?_⟩
  · rw [hd1 ξ, norm_mul, Complex.norm_real, Real.norm_eq_abs, hγ_abs]
    calc (1 / R) * ‖deriv (shiftBumpHat r Δ) (γ * ξ)‖
        ≤ (1 / R) * (M_sh * (|r| + Δ)) := mul_le_mul_of_nonneg_left (hb1 _) (by positivity)
      _ ≤ (1 / R) * (M_sh * R) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrR hM_pos.le) (by positivity)
      _ = M_sh := by field_simp [hR.ne']
  · rw [hd2 ξ, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, hγ_abs]
    have hsq : (|r| + Δ) ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (by positivity) hrR 2
    calc (1 / R) ^ 2 * ‖deriv (deriv (shiftBumpHat r Δ)) (γ * ξ)‖
        ≤ (1 / R) ^ 2 * (M_sh * (|r| + Δ) ^ 2) := mul_le_mul_of_nonneg_left (hb2 _) (by positivity)
      _ ≤ (1 / R) ^ 2 * (M_sh * R ^ 2) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq hM_pos.le) (by positivity)
      _ = M_sh := by field_simp [hR.ne']




def smoothTripleSum (a : ℤ) (d Q₀ Q₁ N₁ N₂ N₃ : ℕ)
    (A₁ B₁ Δ₁ A₂ B₂ Δ₂ A₃ B₃ Δ₃ : ℝ)
    (M_fin : Finset ℕ) (c α : ℕ → ℂ) : ℂ :=
  ∑ q ∈ (Finset.Icc Q₀ Q₁).filter (fun q => Nat.Coprime q (a.natAbs * d)), c q *
    ∑ m ∈ M_fin, α m *
      ∑ n₁ ∈ Finset.Icc 1 N₁, ∑ n₂ ∈ Finset.Icc 1 N₂, ∑ n₃ ∈ Finset.Icc 1 N₃,
        trapBumpC A₁ B₁ Δ₁ (n₁ : ℝ) * trapBumpC A₂ B₂ Δ₂ (n₂ : ℝ) * trapBumpC A₃ B₃ Δ₃ (n₃ : ℝ) *
          apWeightC a (q * d) (m * n₁ * n₂ * n₃)


def FsumBox (a : ℤ) (d Q₀ Q' H₁ H₂ H₃ : ℕ) (σ₁ σ₂ σ₃ : ℤ)
    (b₁ b₂ b₃ : ZMod d) (M_fin : Finset ℕ) (c α : ℕ → ℂ) : ℂ :=
  ∑ q ∈ (Finset.Icc Q₀ Q').filter (fun q => Nat.Coprime q (a.natAbs * d)), c q *
    ∑ m ∈ M_fin.filter (fun m => Nat.Coprime m q), α m *
      ∑ k₁ ∈ (Finset.Icc 1 H₁).filter (fun k : ℕ => ((σ₁ * (k : ℤ) : ℤ) : ZMod d) = b₁),
        ∑ k₂ ∈ (Finset.Icc 1 H₂).filter (fun k : ℕ => ((σ₂ * (k : ℤ) : ℤ) : ZMod d) = b₂),
          ∑ k₃ ∈ (Finset.Icc 1 H₃).filter (fun k : ℕ => ((σ₃ * (k : ℤ) : ℤ) : ZMod d) = b₃),
            Fsum0 q ((σ₁ * (k₁ : ℤ) : ℤ) : ZMod q) ((σ₂ * (k₂ : ℤ) : ℤ) : ZMod q)
                 ((σ₃ * (k₃ : ℤ) : ℤ) : ZMod q)
                 ((a : ZMod q) * ((m : ZMod q) * (d : ZMod q) ^ 3)⁻¹)

private lemma inner_step3_err_aux (K_deg : ℕ) {C_p C_inv M_sh : ℝ}
    (hC_inv : 0 < C_inv) (hM_sh : 0 < M_sh)
    (hinv_comp : ∀ (q : ℕ) [NeZero q] (b : ZMod q) (N : ℕ) (A B Δ : ℝ),
      0 < Δ → 4 * Δ ≤ A → A ≤ B → B + 5 * Δ ≤ (N : ℝ) → ∀ M : ℕ, 1 ≤ M →
        ‖(∑ n ∈ (Finset.Icc 1 N).filter (fun n => Nat.Coprime n q), trapBumpC A B Δ (n : ℝ) * eZMod (b * (n : ZMod q)⁻¹)) -
          ((1 / (q : ℝ) : ℝ) : ℂ) *
            (((B - A + 4 * Δ : ℝ) : ℂ) * ramanujanSum b +
             ∑ h ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ)).filter (fun h => h ≠ 0),
               trapHat A B Δ ((h : ℝ) / (q : ℝ)) *
                 ∑ u : (ZMod q)ˣ, eZMod (b * ((u⁻¹ : (ZMod q)ˣ) : ZMod q) + (h : ZMod q) * (u : ZMod q)))‖ ≤
        C_inv * (q : ℝ) * ((B - A + 4 * Δ) / Δ) * ((q : ℝ) / ((M : ℝ) * Δ)) ^ K_deg)
    (hsh0 : ∀ (r Δ : ℝ), 0 < Δ → ∀ ξ : ℝ, ‖shiftBumpHat r Δ ξ‖ ≤ M_sh)
    (a : ℤ) (Q N₂ H₁ H₂ H₃ m : ℕ) [NeZero Q]
    (hH₂ : 1 ≤ H₂) (u_am : (ZMod Q)ˣ) (hu_am : (u_am : ZMod Q) = (a : ZMod Q) * (m : ZMod Q)⁻¹)
    (A₁ B₁ Δ₁ A₂ B₂ Δ₂ A₃ B₃ Δ₃ : ℝ)
    (hΔ₁ : 0 < Δ₁) (hAB₁ : A₁ ≤ B₁)
    (hΔ₂ : 0 < Δ₂) (hA₂ : 4 * Δ₂ ≤ A₂) (hAB₂ : A₂ ≤ B₂) (hBN₂ : B₂ + 5 * Δ₂ ≤ (N₂ : ℝ))
    (hΔ₃ : 0 < Δ₃) (hAB₃ : A₃ ≤ B₃) :
    let L₁ := B₁ - A₁ + 4 * Δ₁
    let L₂ := B₂ - A₂ + 4 * Δ₂
    let L₃ := B₃ - A₃ + 4 * Δ₃
    let I₂ := (Finset.Icc 1 N₂).filter (fun n => Nat.Coprime n Q)
    let S_nz13 : ℂ :=
      ((1 / (Q : ℝ) ^ 2 : ℝ) : ℂ) * ∑ h₁ ∈ nzIcc H₁, ∑ h₃ ∈ nzIcc H₃,
        trapHat A₁ B₁ Δ₁ ((h₁ : ℝ) / (Q : ℝ)) * trapHat A₃ B₃ Δ₃ ((h₃ : ℝ) / (Q : ℝ)) *
          ∑ u₃ : (ZMod Q)ˣ, eZMod ((h₃ : ZMod Q) * (u₃ : ZMod Q)) *
            ∑ n₂ ∈ I₂, trapBumpC A₂ B₂ Δ₂ (n₂ : ℝ) *
              eZMod (((h₁ : ZMod Q) * (u_am : ZMod Q) * ((u₃⁻¹ : (ZMod Q)ˣ) : ZMod Q)) * (n₂ : ZMod Q)⁻¹)
    let S_final : ℂ :=
      ((1 / (Q : ℝ) ^ 3 : ℝ) : ℂ) *
        ∑ h₁ ∈ nzIcc H₁, ∑ h₂ ∈ nzIcc H₂, ∑ h₃ ∈ nzIcc H₃,
          trapHat A₁ B₁ Δ₁ ((h₁ : ℝ) / (Q : ℝ)) *
          trapHat A₂ B₂ Δ₂ ((h₂ : ℝ) / (Q : ℝ)) *
          trapHat A₃ B₃ Δ₃ ((h₃ : ℝ) / (Q : ℝ)) *
          Fsum (h₁ : ZMod Q) (h₂ : ZMod Q) (h₃ : ZMod Q) ((a : ZMod Q) * (m : ZMod Q)⁻¹)
    ‖S_nz13 - S_final‖ ≤
      4 * M_sh ^ 2 * (L₁ * L₂ * L₃ / (Q : ℝ) ^ 3) * (H₁ : ℝ) * (H₃ : ℝ) * (Q.divisors.card : ℝ) ^ 2 +
      4 * M_sh ^ 2 * max C_p C_inv * L₁ * L₃ * (H₁ : ℝ) * (H₃ : ℝ) * (L₂ / Δ₂) *
        ((Q : ℝ) / ((H₂ : ℝ) * Δ₂)) ^ K_deg := by
  intro L₁ L₂ L₃ I₂ S_nz13 S_final
  have hQ1 : 1 ≤ Q := Nat.pos_of_ne_zero (NeZero.ne Q)
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ1
  have hphi_le_Q : (Q.totient : ℝ) ≤ (Q : ℝ) := by exact_mod_cast Nat.totient_le Q
  have hL₁_pos : 0 < L₁ := by dsimp only [L₁]; linarith
  have hL₂_pos : 0 < L₂ := by dsimp only [L₂]; linarith
  have hL₃_pos : 0 < L₃ := by dsimp only [L₃]; linarith
  let S_h2zero : ℂ :=
    ((1 / (Q : ℝ) ^ 2 : ℝ) : ℂ) * ∑ h₁ ∈ nzIcc H₁, ∑ h₃ ∈ nzIcc H₃,
      trapHat A₁ B₁ Δ₁ ((h₁ : ℝ) / (Q : ℝ)) * trapHat A₃ B₃ Δ₃ ((h₃ : ℝ) / (Q : ℝ)) *
        ∑ u₃ : (ZMod Q)ˣ, eZMod ((h₃ : ZMod Q) * (u₃ : ZMod Q)) *
          (((1 / (Q : ℝ) : ℝ) : ℂ) * ((L₂ : ℂ) *
            ramanujanSum ((h₁ : ZMod Q) * (u_am : ZMod Q) * ((u₃⁻¹ : (ZMod Q)ˣ) : ZMod Q))))
  have hfinal_eq : S_final =
      ((1 / (Q : ℝ) ^ 2 : ℝ) : ℂ) * ∑ h₁ ∈ nzIcc H₁, ∑ h₃ ∈ nzIcc H₃,
        trapHat A₁ B₁ Δ₁ ((h₁ : ℝ) / (Q : ℝ)) * trapHat A₃ B₃ Δ₃ ((h₃ : ℝ) / (Q : ℝ)) *
          ∑ u₃ : (ZMod Q)ˣ, eZMod ((h₃ : ZMod Q) * (u₃ : ZMod Q)) *
            (((1 / (Q : ℝ) : ℝ) : ℂ) * ∑ h₂ ∈ nzIcc H₂,
              trapHat A₂ B₂ Δ₂ ((h₂ : ℝ) / (Q : ℝ)) *
                ∑ u₂ : (ZMod Q)ˣ, eZMod (((h₁ : ZMod Q) * (u_am : ZMod Q) * ((u₃⁻¹ : (ZMod Q)ˣ) : ZMod Q)) *
                  ((u₂⁻¹ : (ZMod Q)ˣ) : ZMod Q) + (h₂ : ZMod Q) * (u₂ : ZMod Q))) := by
    dsimp only [S_final]
    have hq3 : ((1 / (Q : ℝ) ^ 3 : ℝ) : ℂ) = ((1 / (Q : ℝ) ^ 2 : ℝ) : ℂ) * ((1 / (Q : ℝ) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hq3, mul_assoc]
    refine congrArg (((1 / (Q : ℝ) ^ 2 : ℝ) : ℂ) * ·) ?_
    rw [mul_sum]
    refine sum_congr rfl fun h₁ _ => ?_
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun h₃ _ => ?_
    have hinner :
        (∑ u₃ : (ZMod Q)ˣ, eZMod ((h₃ : ZMod Q) * (u₃ : ZMod Q)) *
          (((1 / (Q : ℝ) : ℝ) : ℂ) * ∑ h₂ ∈ nzIcc H₂,
            trapHat A₂ B₂ Δ₂ ((h₂ : ℝ) / (Q : ℝ)) *
              ∑ u₂ : (ZMod Q)ˣ, eZMod (((h₁ : ZMod Q) * (u_am : ZMod Q) * ((u₃⁻¹ : (ZMod Q)ˣ) : ZMod Q)) *
                ((u₂⁻¹ : (ZMod Q)ˣ) : ZMod Q) + (h₂ : ZMod Q) * (u₂ : ZMod Q)))) =
        ((1 / (Q : ℝ) : ℝ) : ℂ) * ∑ h₂ ∈ nzIcc H₂,
          trapHat A₂ B₂ Δ₂ ((h₂ : ℝ) / (Q : ℝ)) *
            Fsum (h₁ : ZMod Q) (h₂ : ZMod Q) (h₃ : ZMod Q) ((a : ZMod Q) * (m : ZMod Q)⁻¹) := by
      have hstepA :
          (∑ u₃ : (ZMod Q)ˣ, eZMod ((h₃ : ZMod Q) * (u₃ : ZMod Q)) *
            (((1 / (Q : ℝ) : ℝ) : ℂ) * ∑ h₂ ∈ nzIcc H₂,
              trapHat A₂ B₂ Δ₂ ((h₂ : ℝ) / (Q : ℝ)) *
                ∑ u₂ : (ZMod Q)ˣ, eZMod (((h₁ : ZMod Q) * (u_am : ZMod Q) * ((u₃⁻¹ : (ZMod Q)ˣ) : ZMod Q)) *
                  ((u₂⁻¹ : (ZMod Q)ˣ) : ZMod Q) + (h₂ : ZMod Q) * (u₂ : ZMod Q)))) =
          ∑ u₃ : (ZMod Q)ˣ, ∑ h₂ ∈ nzIcc H₂,
            ((1 / (Q : ℝ) : ℝ) : ℂ) * trapHat A₂ B₂ Δ₂ ((h₂ : ℝ) / (Q : ℝ)) *
              ∑ u₂ : (ZMod Q)ˣ, eZMod (((h₁ : ZMod Q) * (u_am : ZMod Q) * ((u₃⁻¹ : (ZMod Q)ˣ) : ZMod Q)) *
                ((u₂⁻¹ : (ZMod Q)ˣ) : ZMod Q) + (h₂ : ZMod Q) * (u₂ : ZMod Q) + (h₃ : ZMod Q) * (u₃ : ZMod Q)) := by
        refine sum_congr rfl fun u₃ _ => ?_
        rw [mul_sum, mul_sum]
        refine sum_congr rfl fun h₂ _ => ?_
        simp only [mul_sum]
        refine sum_congr rfl fun u₂ _ => ?_
        simp only [eZMod_add]; ring
      rw [hstepA, sum_comm, mul_sum]
      refine sum_congr rfl fun h₂ _ => ?_
      rw [← hu_am, Fsum_eq_double_inv_units]
      simp only [mul_sum]
      refine sum_congr rfl fun u₃ _ => by ring
    rw [hinner]
    simp only [mul_sum]
    refine sum_congr rfl fun h₂ _ => by ring
  have hbd_tail2 : ‖S_nz13 - (S_h2zero + S_final)‖ ≤
      4 * M_sh ^ 2 * max C_p C_inv * L₁ * L₃ * (H₁ : ℝ) * (H₃ : ℝ) * (L₂ / Δ₂) *
        ((Q : ℝ) / ((H₂ : ℝ) * Δ₂)) ^ K_deg := by
    have hcomb : S_nz13 - (S_h2zero + S_final) =
        ((1 / (Q : ℝ) ^ 2 : ℝ) : ℂ) * ∑ h₁ ∈ nzIcc H₁, ∑ h₃ ∈ nzIcc H₃,
          trapHat A₁ B₁ Δ₁ ((h₁ : ℝ) / (Q : ℝ)) * trapHat A₃ B₃ Δ₃ ((h₃ : ℝ) / (Q : ℝ)) *
            ∑ u₃ : (ZMod Q)ˣ, eZMod ((h₃ : ZMod Q) * (u₃ : ZMod Q)) *
              ((∑ n₂ ∈ I₂, trapBumpC A₂ B₂ Δ₂ (n₂ : ℝ) *
                  eZMod (((h₁ : ZMod Q) * (u_am : ZMod Q) * ((u₃⁻¹ : (ZMod Q)ˣ) : ZMod Q)) * (n₂ : ZMod Q)⁻¹)) -
                (((1 / (Q : ℝ) : ℝ) : ℂ) * (((L₂ : ℂ) *
                    ramanujanSum ((h₁ : ZMod Q) * (u_am : ZMod Q) * ((u₃⁻¹ : (ZMod Q)ˣ) : ZMod Q))) +
                  ∑ h₂ ∈ nzIcc H₂, trapHat A₂ B₂ Δ₂ ((h₂ : ℝ) / (Q : ℝ)) *
                    ∑ u₂ : (ZMod Q)ˣ, eZMod (((h₁ : ZMod Q) * (u_am : ZMod Q) * ((u₃⁻¹ : (ZMod Q)ˣ) : ZMod Q)) *
                      ((u₂⁻¹ : (ZMod Q)ˣ) : ZMod Q) + (h₂ : ZMod Q) * (u₂ : ZMod Q))))) := by
      rw [hfinal_eq]; dsimp only [S_nz13, S_h2zero]
      rw [← mul_add, ← mul_sub, ← sum_add_distrib, ← sum_sub_distrib]
      refine congrArg (((1 / (Q : ℝ) ^ 2 : ℝ) : ℂ) * ·) (sum_congr rfl fun h₁ _ => ?_)
      rw [← sum_add_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun h₃ _ => ?_
      rw [← mul_add, ← mul_sub, ← sum_add_distrib, ← sum_sub_distrib]
      refine congrArg (_ * ·) (sum_congr rfl fun u₃ _ => by rw [← mul_add, ← mul_sub, ← mul_add])
    rw [hcomb, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc
      (1 / (Q : ℝ) ^ 2) * ‖∑ h₁ ∈ nzIcc H₁, ∑ h₃ ∈ nzIcc H₃, _‖
        ≤ (1 / (Q : ℝ) ^ 2) * ∑ _h₁ ∈ nzIcc H₁, ∑ _h₃ ∈ nzIcc H₃,
            ((M_sh * L₁) * (M_sh * L₃)) *
              ((Q : ℝ) * (C_inv * (Q : ℝ) * (L₂ / Δ₂) * ((Q : ℝ) / ((H₂ : ℝ) * Δ₂)) ^ K_deg)) := by
          refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun h₁ _ =>
            (norm_sum_le _ _).trans (sum_le_sum fun h₃ _ => ?_))) (by positivity)
          rw [norm_mul, norm_mul]
          refine mul_le_mul
            (mul_le_mul (norm_trapHat_le hsh0 hAB₁ hΔ₁ _) (norm_trapHat_le hsh0 hAB₃ hΔ₃ _)
              (norm_nonneg _) (by positivity)) ?_ (norm_nonneg _) (by positivity)
          calc
            ‖∑ u₃ : (ZMod Q)ˣ, _‖
              ≤ ∑ _u₃ : (ZMod Q)ˣ, (C_inv * (Q : ℝ) * (L₂ / Δ₂) * ((Q : ℝ) / ((H₂ : ℝ) * Δ₂)) ^ K_deg) := by
                refine (norm_sum_le _ _).trans (sum_le_sum fun u₃ _ => ?_)
                rw [norm_mul, norm_eZMod, one_mul]
                exact hinv_comp Q ((h₁ : ZMod Q) * (u_am : ZMod Q) * ((u₃⁻¹ : (ZMod Q)ˣ) : ZMod Q)) N₂
                  A₂ B₂ Δ₂ hΔ₂ hA₂ hAB₂ hBN₂ H₂ hH₂
            _ = ((Fintype.card (ZMod Q)ˣ : ℕ) : ℝ) *
                  (C_inv * (Q : ℝ) * (L₂ / Δ₂) * ((Q : ℝ) / ((H₂ : ℝ) * Δ₂)) ^ K_deg) := by
                rw [sum_const, card_univ, nsmul_eq_mul]
            _ ≤ (Q : ℝ) * (C_inv * (Q : ℝ) * (L₂ / Δ₂) * ((Q : ℝ) / ((H₂ : ℝ) * Δ₂)) ^ K_deg) := by
                rw [ZMod.card_units_eq_totient]
                exact mul_le_mul_of_nonneg_right hphi_le_Q (by positivity)
      _ = 4 * M_sh ^ 2 * C_inv * L₁ * L₃ * (H₁ : ℝ) * (H₃ : ℝ) * (L₂ / Δ₂) *
            ((Q : ℝ) / ((H₂ : ℝ) * Δ₂)) ^ K_deg := by
          simp only [sum_const, card_nzIcc, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
          field_simp [hQpos.ne']
          ring
      _ ≤ 4 * M_sh ^ 2 * max C_p C_inv * L₁ * L₃ * (H₁ : ℝ) * (H₃ : ℝ) * (L₂ / Δ₂) *
            ((Q : ℝ) / ((H₂ : ℝ) * Δ₂)) ^ K_deg := by
          have hle : 4 * M_sh ^ 2 * C_inv ≤ 4 * M_sh ^ 2 * max C_p C_inv :=
            mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle
              hL₁_pos.le) hL₃_pos.le) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (by positivity)) (by positivity)
  have hbd_h2zero : ‖S_h2zero‖ ≤
      4 * M_sh ^ 2 * (L₁ * L₂ * L₃ / (Q : ℝ) ^ 3) * (H₁ : ℝ) * (H₃ : ℝ) * (Q.divisors.card : ℝ) ^ 2 := by
    have hfac (h₁ h₃ : ℤ) :
        (∑ u₃ : (ZMod Q)ˣ, eZMod ((h₃ : ZMod Q) * (u₃ : ZMod Q)) *
          (((1 / (Q : ℝ) : ℝ) : ℂ) * ((L₂ : ℂ) *
            ramanujanSum ((h₁ : ZMod Q) * (u_am : ZMod Q) * ((u₃⁻¹ : (ZMod Q)ˣ) : ZMod Q))))) =
        ((L₂ / (Q : ℝ) : ℝ) : ℂ) * ramanujanSum ((h₁ : ZMod Q) * (u_am : ZMod Q)) *
          ramanujanSum (h₃ : ZMod Q) := by
      have hconst (u₃ : (ZMod Q)ˣ) :
          ramanujanSum ((h₁ : ZMod Q) * (u_am : ZMod Q) * ((u₃⁻¹ : (ZMod Q)ˣ) : ZMod Q)) =
          ramanujanSum ((h₁ : ZMod Q) * (u_am : ZMod Q)) :=
        ramanujanSum_mul_unit _ u₃⁻¹
      simp_rw [hconst]
      rw [show ramanujanSum (h₃ : ZMod Q) = ∑ u₃ : (ZMod Q)ˣ, eZMod ((h₃ : ZMod Q) * (u₃ : ZMod Q)) from rfl, mul_sum]
      refine sum_congr rfl fun u₃ _ => by push_cast; ring
    dsimp only [S_h2zero]
    simp_rw [hfac]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc
      (1 / (Q : ℝ) ^ 2) * ‖∑ h₁ ∈ nzIcc H₁, ∑ h₃ ∈ nzIcc H₃, _‖
        ≤ (1 / (Q : ℝ) ^ 2) * ∑ h₁ ∈ nzIcc H₁, ∑ h₃ ∈ nzIcc H₃,
            ((M_sh * L₁) * (M_sh * L₃)) * ((L₂ / (Q : ℝ)) * (Int.gcd h₁ Q : ℝ) * (Int.gcd h₃ Q : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun h₁ _ =>
            (norm_sum_le _ _).trans (sum_le_sum fun h₃ _ => ?_))) (by positivity)
          rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (by positivity)]
          have hr1 := norm_ramanujanSum_intCast_mul_unit h₁ u_am
          have hr3 : ‖ramanujanSum (h₃ : ZMod Q)‖ ≤ (Int.gcd h₃ Q : ℝ) := by
            have := norm_ramanujanSum_intCast_mul_unit h₃ (1 : (ZMod Q)ˣ); simpa using this
          refine mul_le_mul
            (mul_le_mul (norm_trapHat_le hsh0 hAB₁ hΔ₁ _) (norm_trapHat_le hsh0 hAB₃ hΔ₃ _)
              (norm_nonneg _) (by positivity))
            (mul_le_mul (mul_le_mul_of_nonneg_left hr1 (by positivity)) hr3 (norm_nonneg _) (by positivity))
            (by positivity) (by positivity)
      _ = (M_sh ^ 2 * (L₁ * L₂ * L₃ / (Q : ℝ) ^ 3)) *
            ((∑ h₁ ∈ nzIcc H₁, (Int.gcd h₁ Q : ℝ)) * (∑ h₃ ∈ nzIcc H₃, (Int.gcd h₃ Q : ℝ))) := by
          rw [mul_sum, sum_mul, mul_sum]
          refine sum_congr rfl fun h₁ _ => ?_
          simp only [mul_sum]
          refine sum_congr rfl fun h₃ _ => by ring
      _ ≤ (M_sh ^ 2 * (L₁ * L₂ * L₃ / (Q : ℝ) ^ 3)) *
            ((2 * (H₁ : ℝ) * (Q.divisors.card : ℝ)) * (2 * (H₃ : ℝ) * (Q.divisors.card : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (sum_nzIcc_gcd_le hQ1 H₁) (sum_nzIcc_gcd_le hQ1 H₃)
              (sum_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity)) (by positivity)
      _ = _ := by ring
  rw [complex_sub_add_split S_nz13 S_h2zero S_final]
  exact (norm_add_le _ _).trans (by linarith [hbd_tail2, hbd_h2zero])



theorem inner_triple_completion (K_deg : ℕ) (hK : 1 ≤ K_deg) :
    ∃ C_cop C_K M_sh : ℝ, 0 < C_cop ∧ 0 < C_K ∧ 0 < M_sh ∧
      ∀ (a : ℤ) (Q N₁ N₂ N₃ H₁ H₂ H₃ m : ℕ) [NeZero Q],
        Nat.Coprime Q a.natAbs → Nat.Coprime m Q →
        1 ≤ H₁ → 1 ≤ H₂ → 1 ≤ H₃ →
        ∀ (A₁ B₁ Δ₁ A₂ B₂ Δ₂ A₃ B₃ Δ₃ : ℝ),
          0 < Δ₁ → 4 * Δ₁ ≤ A₁ → A₁ ≤ B₁ → B₁ + 5 * Δ₁ ≤ (N₁ : ℝ) →
          0 < Δ₂ → 4 * Δ₂ ≤ A₂ → A₂ ≤ B₂ → B₂ + 5 * Δ₂ ≤ (N₂ : ℝ) →
          0 < Δ₃ → 4 * Δ₃ ≤ A₃ → A₃ ≤ B₃ → B₃ + 5 * Δ₃ ≤ (N₃ : ℝ) →
          let L₁ := B₁ - A₁ + 4 * Δ₁
          let L₂ := B₂ - A₂ + 4 * Δ₂
          let L₃ := B₃ - A₃ + 4 * Δ₃
          ‖(∑ n₁ ∈ Finset.Icc 1 N₁, ∑ n₂ ∈ Finset.Icc 1 N₂, ∑ n₃ ∈ Finset.Icc 1 N₃,
              trapBumpC A₁ B₁ Δ₁ (n₁ : ℝ) * trapBumpC A₂ B₂ Δ₂ (n₂ : ℝ) * trapBumpC A₃ B₃ Δ₃ (n₃ : ℝ) *
                apWeightC a Q (m * n₁ * n₂ * n₃)) -
            (((1 / (Q : ℝ) ^ 3 : ℝ) : ℂ) *
              ∑ h₁ ∈ nzIcc H₁, ∑ h₂ ∈ nzIcc H₂, ∑ h₃ ∈ nzIcc H₃,
                trapHat A₁ B₁ Δ₁ ((h₁ : ℝ) / (Q : ℝ)) *
                trapHat A₂ B₂ Δ₂ ((h₂ : ℝ) / (Q : ℝ)) *
                trapHat A₃ B₃ Δ₃ ((h₃ : ℝ) / (Q : ℝ)) *
                Fsum (h₁ : ZMod Q) (h₂ : ZMod Q) (h₃ : ZMod Q)
                  ((a : ZMod Q) * (m : ZMod Q)⁻¹))‖ ≤
            2 * C_cop * ((Q.divisors.card : ℝ) / (Q.totient : ℝ)) *
              ((L₁ / Δ₁) * (N₂ : ℝ) * (N₃ : ℝ) + (N₁ : ℝ) * (L₂ / Δ₂) * (N₃ : ℝ) +
               (N₁ : ℝ) * (N₂ : ℝ) * (L₃ / Δ₃)) +
            2 * M_sh * (L₁ * (N₂ : ℝ) * L₃ / (Q : ℝ) ^ 2) * (H₁ : ℝ) * (Q.divisors.card : ℝ) +
            4 * M_sh ^ 2 * (L₁ * L₂ * L₃ / (Q : ℝ) ^ 3) * (H₁ : ℝ) * (H₃ : ℝ) * (Q.divisors.card : ℝ) ^ 2 +
            C_K * (N₂ : ℝ) * (N₃ : ℝ) * (L₁ / Δ₁) * ((Q : ℝ) / ((H₁ : ℝ) * Δ₁)) ^ K_deg +
            2 * M_sh * C_K * L₁ * (N₂ : ℝ) * (H₁ : ℝ) * (L₃ / Δ₃) * ((Q : ℝ) / ((H₃ : ℝ) * Δ₃)) ^ K_deg +
            4 * M_sh ^ 2 * C_K * L₁ * L₃ * (H₁ : ℝ) * (H₃ : ℝ) * (L₂ / Δ₂) * ((Q : ℝ) / ((H₂ : ℝ) * Δ₂)) ^ K_deg := by
  obtain ⟨C_cop, hC_cop, hcop_sum⟩ := trapBump_coprime_sum
  obtain ⟨C_p, hC_p, hpoiss⟩ := trapBump_poisson_ap_trunc K_deg hK
  obtain ⟨C_inv, hC_inv, hinv_comp⟩ := trapBump_inv_completion K_deg hK
  obtain ⟨M_sh, hM_sh, hsh⟩ := shiftBumpHat_C2_bounds
  refine ⟨C_cop, max C_p C_inv, M_sh, hC_cop, lt_of_lt_of_le hC_p (le_max_left _ _), hM_sh, ?_⟩
  intro a Q N₁ N₂ N₃ H₁ H₂ H₃ m _ hQa hmQ hH₁ hH₂ hH₃ A₁ B₁ Δ₁ A₂ B₂ Δ₂ A₃ B₃ Δ₃
    hΔ₁ hA₁ hAB₁ hBN₁ hΔ₂ hA₂ hAB₂ hBN₂ hΔ₃ hA₃ hAB₃ hBN₃ L₁ L₂ L₃
  have hQ1 : 1 ≤ Q := NeZero.pos Q
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ1
  have hphi_pos : (0 : ℝ) < (Q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hQ1)
  have hphi_le_Q : (Q.totient : ℝ) ≤ (Q : ℝ) := by exact_mod_cast Nat.totient_le Q
  have hL₁_pos : 0 < L₁ := by dsimp only [L₁]; linarith
  have hL₂_pos : 0 < L₂ := by dsimp only [L₂]; linarith
  have hL₃_pos : 0 < L₃ := by dsimp only [L₃]; linarith
  have hL₁_le : L₁ ≤ (N₁ : ℝ) := by dsimp only [L₁]; linarith
  have hL₂_le : L₂ ≤ (N₂ : ℝ) := by dsimp only [L₂]; linarith
  have hL₃_le : L₃ ≤ (N₃ : ℝ) := by dsimp only [L₃]; linarith
  have hsh0 : ∀ (r Δ : ℝ), 0 < Δ → ∀ ξ, ‖shiftBumpHat r Δ ξ‖ ≤ M_sh := fun r Δ hΔ => (hsh r Δ hΔ).2.1
  let I₁ := (Finset.Icc 1 N₁).filter (fun n => Nat.Coprime n Q)
  let I₂ := (Finset.Icc 1 N₂).filter (fun n => Nat.Coprime n Q)
  let I₃ := (Finset.Icc 1 N₃).filter (fun n => Nat.Coprime n Q)
  let T₁ : ℂ := ∑ n ∈ I₁, trapBumpC A₁ B₁ Δ₁ (n : ℝ)
  let T₂ : ℂ := ∑ n ∈ I₂, trapBumpC A₂ B₂ Δ₂ (n : ℝ)
  let T₃ : ℂ := ∑ n ∈ I₃, trapBumpC A₃ B₃ Δ₃ (n : ℝ)
  let M₁ : ℂ := (((Q.totient : ℝ) / (Q : ℝ) * L₁ : ℝ) : ℂ)
  let M₂ : ℂ := (((Q.totient : ℝ) / (Q : ℝ) * L₂ : ℝ) : ℂ)
  let M₃ : ℂ := (((Q.totient : ℝ) / (Q : ℝ) * L₃ : ℝ) : ℂ)
  have hT_le : ∀ {N : ℕ} {A B Δ : ℝ}, A ≤ B → 0 < Δ →
      ‖∑ n ∈ (Finset.Icc 1 N).filter (fun n => Nat.Coprime n Q), trapBumpC A B Δ (n : ℝ)‖ ≤ (N : ℝ) := by
    intro N A B Δ hAB hΔ
    calc
      ‖∑ n ∈ (Finset.Icc 1 N).filter (fun n => Nat.Coprime n Q), trapBumpC A B Δ (n : ℝ)‖
        ≤ ∑ n ∈ (Finset.Icc 1 N).filter (fun n => Nat.Coprime n Q), ‖trapBumpC A B Δ (n : ℝ)‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ (Finset.Icc 1 N).filter (fun n => Nat.Coprime n Q), (1 : ℝ) :=
          sum_le_sum fun n _ => norm_trapBumpC_le_one hAB hΔ _
      _ = (((Finset.Icc 1 N).filter (fun n => Nat.Coprime n Q)).card : ℝ) := by simp
      _ ≤ (N : ℝ) := by exact_mod_cast (card_filter_le (Finset.Icc 1 N) _).trans_eq (by simp)
  have hT₁_le : ‖T₁‖ ≤ (N₁ : ℝ) := hT_le hAB₁ hΔ₁
  have hT₂_le : ‖T₂‖ ≤ (N₂ : ℝ) := hT_le hAB₂ hΔ₂
  have hT₃_le : ‖T₃‖ ≤ (N₃ : ℝ) := hT_le hAB₃ hΔ₃
  have hM₁_le : ‖M₁‖ ≤ (N₁ : ℝ) := by
    dsimp only [M₁]; rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h1 : (Q.totient : ℝ) / (Q : ℝ) ≤ 1 := (div_le_one hQpos).mpr hphi_le_Q
    calc (Q.totient : ℝ) / (Q : ℝ) * L₁ ≤ 1 * (N₁ : ℝ) := mul_le_mul h1 hL₁_le hL₁_pos.le zero_le_one
      _ = (N₁ : ℝ) := one_mul _
  have hM₂_le : ‖M₂‖ ≤ (N₂ : ℝ) := by
    dsimp only [M₂]; rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h1 : (Q.totient : ℝ) / (Q : ℝ) ≤ 1 := (div_le_one hQpos).mpr hphi_le_Q
    calc (Q.totient : ℝ) / (Q : ℝ) * L₂ ≤ 1 * (N₂ : ℝ) := mul_le_mul h1 hL₂_le hL₂_pos.le zero_le_one
      _ = (N₂ : ℝ) := one_mul _
  have he1 : ‖T₁ - M₁‖ ≤ C_cop * (Q.divisors.card : ℝ) * (L₁ / Δ₁) := hcop_sum Q N₁ hQ1 A₁ B₁ Δ₁ hΔ₁ hA₁ hAB₁ hBN₁
  have he2 : ‖T₂ - M₂‖ ≤ C_cop * (Q.divisors.card : ℝ) * (L₂ / Δ₂) := hcop_sum Q N₂ hQ1 A₂ B₂ Δ₂ hΔ₂ hA₂ hAB₂ hBN₂
  have he3 : ‖T₃ - M₃‖ ≤ C_cop * (Q.divisors.card : ℝ) * (L₃ / Δ₃) := hcop_sum Q N₃ hQ1 A₃ B₃ Δ₃ hΔ₃ hA₃ hAB₃ hBN₃

  have haU : IsUnit (a : ZMod Q) := h5TripleDivisorCompletion_isUnit_intCast_of_coprime' hQa.symm
  have hmU : IsUnit (m : ZMod Q) := (ZMod.isUnit_iff_coprime m Q).mpr hmQ
  obtain ⟨u_a, hu_a⟩ := haU
  obtain ⟨u_m, hu_m⟩ := hmU
  let u_am : (ZMod Q)ˣ := u_a * u_m⁻¹
  have hu_am : (u_am : ZMod Q) = (a : ZMod Q) * (m : ZMod Q)⁻¹ := by
    dsimp only [u_am]; rw [Units.val_mul, hu_a, ← hu_m, ZMod.inv_coe_unit]

  let r_of (n₂ n₃ : ℕ) : ℕ :=
    ((u_am : ZMod Q) * ((n₂ : ZMod Q) * (n₃ : ZMod Q))⁻¹).val
  let S_cong : ℂ :=
    ∑ n₂ ∈ I₂, ∑ n₃ ∈ I₃, trapBumpC A₂ B₂ Δ₂ (n₂ : ℝ) * trapBumpC A₃ B₃ Δ₃ (n₃ : ℝ) *
      ∑ n₁ ∈ (Finset.Icc 1 N₁).filter (fun n₁ => n₁ % Q = r_of n₂ n₃), trapBumpC A₁ B₁ Δ₁ (n₁ : ℝ)
  have hsplit_ap :
      (∑ n₁ ∈ Finset.Icc 1 N₁, ∑ n₂ ∈ Finset.Icc 1 N₂, ∑ n₃ ∈ Finset.Icc 1 N₃,
        trapBumpC A₁ B₁ Δ₁ (n₁ : ℝ) * trapBumpC A₂ B₂ Δ₂ (n₂ : ℝ) * trapBumpC A₃ B₃ Δ₃ (n₃ : ℝ) *
          apWeightC a Q (m * n₁ * n₂ * n₃)) =
      S_cong - ((1 / (Q.totient : ℝ) : ℝ) : ℂ) * (T₁ * T₂ * T₃) := by
    have hap_sub : ∀ n₁ n₂ n₃ : ℕ,
        trapBumpC A₁ B₁ Δ₁ (n₁ : ℝ) * trapBumpC A₂ B₂ Δ₂ (n₂ : ℝ) * trapBumpC A₃ B₃ Δ₃ (n₃ : ℝ) *
          apWeightC a Q (m * n₁ * n₂ * n₃) =
        (if ((Q : ℤ) ∣ ((m * n₁ * n₂ * n₃ : ℕ) : ℤ) - a) then
          trapBumpC A₁ B₁ Δ₁ (n₁ : ℝ) * trapBumpC A₂ B₂ Δ₂ (n₂ : ℝ) * trapBumpC A₃ B₃ Δ₃ (n₃ : ℝ) else 0) -
        (if Nat.Coprime (m * n₁ * n₂ * n₃) Q then
          ((1 / (Q.totient : ℝ) : ℝ) : ℂ) *
            (trapBumpC A₁ B₁ Δ₁ (n₁ : ℝ) * trapBumpC A₂ B₂ Δ₂ (n₂ : ℝ) * trapBumpC A₃ B₃ Δ₃ (n₃ : ℝ)) else 0) := by
      intro n₁ n₂ n₃; unfold apWeightC apWeightR; split_ifs <;> push_cast <;> ring
    simp_rw [hap_sub, sum_sub_distrib]
    refine congrArg₂ (· - ·) ?_ ?_
    ·
      have hdvd_iff (n₁ n₂ n₃ : ℕ) :
          ((Q : ℤ) ∣ ((m * n₁ * n₂ * n₃ : ℕ) : ℤ) - a) ↔
            Nat.Coprime n₂ Q ∧ Nat.Coprime n₃ Q ∧ n₁ % Q = r_of n₂ n₃ := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast, sub_eq_zero]
        simp only [Nat.cast_mul]
        constructor
        · intro heq
          have hprodU : IsUnit ((m : ZMod Q) * (n₁ : ZMod Q) * (n₂ : ZMod Q) * (n₃ : ZMod Q)) :=
            heq.symm ▸ (hu_a ▸ u_a.isUnit)
          have hn₃U : IsUnit (n₃ : ZMod Q) := (IsUnit.mul_iff.mp hprodU).2
          have hn₂U : IsUnit (n₂ : ZMod Q) := (IsUnit.mul_iff.mp (IsUnit.mul_iff.mp hprodU).1).2
          have hc2 : Nat.Coprime n₂ Q := (ZMod.isUnit_iff_coprime n₂ Q).mp hn₂U
          have hc3 : Nat.Coprime n₃ Q := (ZMod.isUnit_iff_coprime n₃ Q).mp hn₃U
          refine ⟨hc2, hc3, ?_⟩
          obtain ⟨u2, hu2⟩ := hn₂U
          obtain ⟨u3, hu3⟩ := hn₃U
          have hmod : (n₁ : ZMod Q) = (u_am : ZMod Q) * ((n₂ : ZMod Q) * (n₃ : ZMod Q))⁻¹ := by
            rw [hu_am, ← hu2, ← hu3, ← Units.val_mul, ZMod.inv_coe_unit]
            have h1 : (n₁ : ZMod Q) * ((u_m * (u2 * u3) : (ZMod Q)ˣ) : ZMod Q) = (a : ZMod Q) := by
              simp only [Units.val_mul, hu_m, hu2, hu3]; linear_combination heq
            have h2 := congrArg (· * (((u_m * (u2 * u3))⁻¹ : (ZMod Q)ˣ) : ZMod Q)) h1
            simp only [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one] at h2
            rw [h2, mul_inv_rev, Units.val_mul, ← hu_m, ZMod.inv_coe_unit]; ring
          rw [← ZMod.val_natCast (n := Q) n₁, hmod]
        · rintro ⟨hc2, hc3, hmod⟩
          have hn2U : IsUnit (n₂ : ZMod Q) := (ZMod.isUnit_iff_coprime n₂ Q).mpr hc2
          have hn3U : IsUnit (n₃ : ZMod Q) := (ZMod.isUnit_iff_coprime n₃ Q).mpr hc3
          obtain ⟨u2, hu2⟩ := hn2U
          obtain ⟨u3, hu3⟩ := hn3U
          have hn1 : (n₁ : ZMod Q) = (u_am : ZMod Q) * ((n₂ : ZMod Q) * (n₃ : ZMod Q))⁻¹ := by
            rw [← ZMod.natCast_mod n₁ Q, hmod, ZMod.natCast_zmod_val]
          rw [hn1, hu_am, ← hu2, ← hu3, ← hu_m, ← Units.val_mul, ZMod.inv_coe_unit, ZMod.inv_coe_unit]
          have hcan1 : (u_m : ZMod Q) * ((u_m⁻¹ : (ZMod Q)ˣ) : ZMod Q) = 1 := by
            rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
          have hcan2 : ((u2 * u3 : (ZMod Q)ˣ) : ZMod Q) * (((u2 * u3)⁻¹ : (ZMod Q)ˣ) : ZMod Q) = 1 := by
            rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
          calc
            (u_m : ZMod Q) * ((a : ZMod Q) * ((u_m⁻¹ : (ZMod Q)ˣ) : ZMod Q) *
                (((u2 * u3)⁻¹ : (ZMod Q)ˣ) : ZMod Q)) * (u2 : ZMod Q) * (u3 : ZMod Q)
              = (a : ZMod Q) * ((u_m : ZMod Q) * ((u_m⁻¹ : (ZMod Q)ˣ) : ZMod Q)) *
                  (((u2 * u3 : (ZMod Q)ˣ) : ZMod Q) * (((u2 * u3)⁻¹ : (ZMod Q)ˣ) : ZMod Q)) := by
                simp only [Units.val_mul]; ring
            _ = (a : ZMod Q) := by rw [hcan1, hcan2, mul_one, mul_one]
      simp_rw [hdvd_iff]

      have hcomm1 :
          (∑ n₁ ∈ Finset.Icc 1 N₁, ∑ n₂ ∈ Finset.Icc 1 N₂, ∑ n₃ ∈ Finset.Icc 1 N₃,
            if Nat.Coprime n₂ Q ∧ Nat.Coprime n₃ Q ∧ n₁ % Q = r_of n₂ n₃ then
              trapBumpC A₁ B₁ Δ₁ (n₁ : ℝ) * trapBumpC A₂ B₂ Δ₂ (n₂ : ℝ) * trapBumpC A₃ B₃ Δ₃ (n₃ : ℝ) else 0) =
          ∑ n₂ ∈ Finset.Icc 1 N₂, ∑ n₃ ∈ Finset.Icc 1 N₃, ∑ n₁ ∈ Finset.Icc 1 N₁,
            if Nat.Coprime n₂ Q ∧ Nat.Coprime n₃ Q ∧ n₁ % Q = r_of n₂ n₃ then
              trapBumpC A₁ B₁ Δ₁ (n₁ : ℝ) * trapBumpC A₂ B₂ Δ₂ (n₂ : ℝ) * trapBumpC A₃ B₃ Δ₃ (n₃ : ℝ) else 0 := by
        rw [sum_comm]; refine sum_congr rfl fun _ _ => sum_comm
      rw [hcomm1]
      dsimp only [S_cong, I₂, I₃]
      rw [sum_filter]
      refine sum_congr rfl fun n₂ _ => ?_
      by_cases hc2 : Nat.Coprime n₂ Q
      · simp only [eq_true hc2, true_and, ↓reduceIte]
        rw [sum_filter]
        refine sum_congr rfl fun n₃ _ => ?_
        by_cases hc3 : Nat.Coprime n₃ Q
        · simp only [eq_true hc3, true_and, ↓reduceIte, sum_filter, mul_sum]
          refine sum_congr rfl fun n₁ _ => ?_
          by_cases hm1 : n₁ % Q = r_of n₂ n₃
          · simp only [eq_true hm1, ↓reduceIte]; ring
          · simp only [hm1, ↓reduceIte, mul_zero]
        · simp only [hc3, false_and, ↓reduceIte, sum_const_zero]
      · simp only [hc2, false_and, ↓reduceIte, sum_const_zero]
    ·
      have hcop_iff (n₁ n₂ n₃ : ℕ) :
          Nat.Coprime (m * n₁ * n₂ * n₃) Q ↔
            Nat.Coprime n₁ Q ∧ Nat.Coprime n₂ Q ∧ Nat.Coprime n₃ Q := by
        simp only [Nat.coprime_mul_iff_left, and_assoc]
        exact ⟨fun h => h.2, fun h => ⟨hmQ, h⟩⟩
      simp_rw [hcop_iff]
      dsimp only [T₁, T₂, T₃, I₁, I₂, I₃]
      simp_rw [sum_filter]
      have h12 :
          (∑ n₁ ∈ Finset.Icc 1 N₁, if Nat.Coprime n₁ Q then trapBumpC A₁ B₁ Δ₁ (n₁ : ℝ) else 0) *
          (∑ n₂ ∈ Finset.Icc 1 N₂, if Nat.Coprime n₂ Q then trapBumpC A₂ B₂ Δ₂ (n₂ : ℝ) else 0) =
          ∑ n₁ ∈ Finset.Icc 1 N₁, ∑ n₂ ∈ Finset.Icc 1 N₂,
            (if Nat.Coprime n₁ Q then trapBumpC A₁ B₁ Δ₁ (n₁ : ℝ) else 0) *
            (if Nat.Coprime n₂ Q then trapBumpC A₂ B₂ Δ₂ (n₂ : ℝ) else 0) := by
        rw [sum_mul]; exact sum_congr rfl fun _ _ => mul_sum _ _ _
      rw [h12, sum_mul, mul_sum]
      refine sum_congr rfl fun n₁ _ => ?_
      rw [sum_mul, mul_sum]
      refine sum_congr rfl fun n₂ _ => ?_
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun n₃ _ => ?_
      by_cases hc1 : Nat.Coprime n₁ Q
      · by_cases hc2 : Nat.Coprime n₂ Q
        · by_cases hc3 : Nat.Coprime n₃ Q
          · simp only [eq_true hc1, eq_true hc2, eq_true hc3, and_self, ↓reduceIte]
          · simp only [eq_true hc1, eq_true hc2, hc3, and_false, ↓reduceIte, mul_zero]
        · simp only [eq_true hc1, hc2, false_and, and_false, ↓reduceIte, mul_zero, zero_mul]
      · simp only [hc1, false_and, ↓reduceIte, mul_zero, zero_mul]

  let S_main0 : ℂ := ((L₁ / (Q : ℝ) : ℝ) : ℂ) * T₂ * T₃
  let S_nz1 : ℂ :=
    ((1 / (Q : ℝ) : ℝ) : ℂ) * ∑ h₁ ∈ nzIcc H₁, trapHat A₁ B₁ Δ₁ ((h₁ : ℝ) / (Q : ℝ)) *
      ∑ n₂ ∈ I₂, trapBumpC A₂ B₂ Δ₂ (n₂ : ℝ) *
        ∑ n₃ ∈ I₃, trapBumpC A₃ B₃ Δ₃ (n₃ : ℝ) *
          eZMod (((h₁ : ZMod Q) * (u_am : ZMod Q) * (n₂ : ZMod Q)⁻¹) * (n₃ : ZMod Q)⁻¹)
  have hstep1_err : ‖S_cong - (S_main0 + S_nz1)‖ ≤
      max C_p C_inv * (N₂ : ℝ) * (N₃ : ℝ) * (L₁ / Δ₁) * ((Q : ℝ) / ((H₁ : ℝ) * Δ₁)) ^ K_deg := by
    have hsplit_h1 (n₂ n₃ : ℕ) (hn2 : n₂ ∈ I₂) (hn3 : n₃ ∈ I₃) :
        ((1 / (Q : ℝ) : ℝ) : ℂ) * ∑ h₁ ∈ Finset.Icc (-(H₁ : ℤ)) (H₁ : ℤ),
          trapHat A₁ B₁ Δ₁ ((h₁ : ℝ) / (Q : ℝ)) *
            SwitchSqrt.eC (((h₁ : ℝ) * (r_of n₂ n₃ : ℝ)) / (Q : ℝ)) =
        ((L₁ / (Q : ℝ) : ℝ) : ℂ) +
        ((1 / (Q : ℝ) : ℝ) : ℂ) * ∑ h₁ ∈ nzIcc H₁,
          trapHat A₁ B₁ Δ₁ ((h₁ : ℝ) / (Q : ℝ)) *
            eZMod (((h₁ : ZMod Q) * (u_am : ZMod Q) * (n₂ : ZMod Q)⁻¹) * (n₃ : ZMod Q)⁻¹) := by
      have hdecomp : Finset.Icc (-(H₁ : ℤ)) (H₁ : ℤ) = insert 0 (nzIcc H₁) := by
        ext h; simp only [nzIcc, mem_insert, mem_filter, mem_Icc]; omega
      conv_lhs => rw [hdecomp]
      rw [sum_insert (by simp [nzIcc])]
      simp only [Int.cast_zero, zero_div, zero_mul, SwitchSqrt.eC_zero, mul_one, trapHat_zero]
      rw [mul_add]
      refine congrArg₂ (· + ·) (by dsimp only [L₁]; push_cast; ring) ?_
      refine congrArg (((1 / (Q : ℝ) : ℝ) : ℂ) * ·) (sum_congr rfl fun h₁ _ => ?_)
      refine congrArg (trapHat A₁ B₁ Δ₁ ((h₁ : ℝ) / (Q : ℝ)) * ·) ?_
      have harg : ((h₁ : ℝ) * (r_of n₂ n₃ : ℝ)) / (Q : ℝ) =
          (((h₁ * (r_of n₂ n₃ : ℤ) : ℤ) : ℝ) / (Q : ℝ)) := by push_cast; ring
      rw [harg, eC_div_eq_eZMod, Int.cast_mul, Int.cast_natCast]
      dsimp only [r_of]; rw [ZMod.natCast_zmod_val]
      have hc2 := (mem_filter.mp hn2).2
      have hc3 := (mem_filter.mp hn3).2
      obtain ⟨u2, hu2⟩ := (ZMod.isUnit_iff_coprime n₂ Q).mpr hc2
      obtain ⟨u3, hu3⟩ := (ZMod.isUnit_iff_coprime n₃ Q).mpr hc3
      congr 1
      rw [← hu2, ← hu3, ← Units.val_mul, ZMod.inv_coe_unit, ZMod.inv_coe_unit, ZMod.inv_coe_unit]
      simp only [mul_inv_rev, Units.val_mul]
      ring
    have hrhs_eq : S_main0 + S_nz1 =
        ∑ n₂ ∈ I₂, ∑ n₃ ∈ I₃, trapBumpC A₂ B₂ Δ₂ (n₂ : ℝ) * trapBumpC A₃ B₃ Δ₃ (n₃ : ℝ) *
          (((1 / (Q : ℝ) : ℝ) : ℂ) * ∑ h₁ ∈ Finset.Icc (-(H₁ : ℤ)) (H₁ : ℤ),
            trapHat A₁ B₁ Δ₁ ((h₁ : ℝ) / (Q : ℝ)) *
              SwitchSqrt.eC (((h₁ : ℝ) * (r_of n₂ n₃ : ℝ)) / (Q : ℝ))) := by
      have h1 :
          (∑ n₂ ∈ I₂, ∑ n₃ ∈ I₃, trapBumpC A₂ B₂ Δ₂ (n₂ : ℝ) * trapBumpC A₃ B₃ Δ₃ (n₃ : ℝ) *
            (((1 / (Q : ℝ) : ℝ) : ℂ) * ∑ h₁ ∈ Finset.Icc (-(H₁ : ℤ)) (H₁ : ℤ),
              trapHat A₁ B₁ Δ₁ ((h₁ : ℝ) / (Q : ℝ)) *
                SwitchSqrt.eC (((h₁ : ℝ) * (r_of n₂ n₃ : ℝ)) / (Q : ℝ)))) =
          (∑ n₂ ∈ I₂, ∑ n₃ ∈ I₃, trapBumpC A₂ B₂ Δ₂ (n₂ : ℝ) * trapBumpC A₃ B₃ Δ₃ (n₃ : ℝ) *
            ((L₁ / (Q : ℝ) : ℝ) : ℂ)) +
          (∑ n₂ ∈ I₂, ∑ n₃ ∈ I₃, trapBumpC A₂ B₂ Δ₂ (n₂ : ℝ) * trapBumpC A₃ B₃ Δ₃ (n₃ : ℝ) *
            (((1 / (Q : ℝ) : ℝ) : ℂ) * ∑ h₁ ∈ nzIcc H₁,
              trapHat A₁ B₁ Δ₁ ((h₁ : ℝ) / (Q : ℝ)) *
                eZMod (((h₁ : ZMod Q) * (u_am : ZMod Q) * (n₂ : ZMod Q)⁻¹) * (n₃ : ZMod Q)⁻¹))) := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun n₂ hn2 => ?_
        rw [← sum_add_distrib]
        refine sum_congr rfl fun n₃ hn3 => ?_
        rw [hsplit_h1 n₂ n₃ hn2 hn3, mul_add]
      rw [h1]
      refine congrArg₂ (· + ·) ?_ ?_
      · dsimp only [S_main0, T₂, T₃]
        conv_lhs => arg 1; rw [mul_sum]
        rw [sum_mul]
        refine sum_congr rfl fun _ _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun _ _ => by ring
      · dsimp only [S_nz1]
        have hswap1 :
            (∑ n₂ ∈ I₂, ∑ n₃ ∈ I₃, trapBumpC A₂ B₂ Δ₂ (n₂ : ℝ) * trapBumpC A₃ B₃ Δ₃ (n₃ : ℝ) *
              (((1 / (Q : ℝ) : ℝ) : ℂ) * ∑ h₁ ∈ nzIcc H₁,
                trapHat A₁ B₁ Δ₁ ((h₁ : ℝ) / (Q : ℝ)) *
                  eZMod (((h₁ : ZMod Q) * (u_am : ZMod Q) * (n₂ : ZMod Q)⁻¹) * (n₃ : ZMod Q)⁻¹))) =
            ∑ n₂ ∈ I₂, ∑ n₃ ∈ I₃, ∑ h₁ ∈ nzIcc H₁,
              ((1 / (Q : ℝ) : ℝ) : ℂ) * trapHat A₁ B₁ Δ₁ ((h₁ : ℝ) / (Q : ℝ)) *
                trapBumpC A₂ B₂ Δ₂ (n₂ : ℝ) * trapBumpC A₃ B₃ Δ₃ (n₃ : ℝ) *
                  eZMod (((h₁ : ZMod Q) * (u_am : ZMod Q) * (n₂ : ZMod Q)⁻¹) * (n₃ : ZMod Q)⁻¹) := by
          refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
          rw [mul_sum, mul_sum]; refine sum_congr rfl fun _ _ => by ring
        rw [hswap1]
        have hcomm2 :
            (∑ n₂ ∈ I₂, ∑ n₃ ∈ I₃, ∑ h₁ ∈ nzIcc H₁,
              ((1 / (Q : ℝ) : ℝ) : ℂ) * trapHat A₁ B₁ Δ₁ ((h₁ : ℝ) / (Q : ℝ)) *
                trapBumpC A₂ B₂ Δ₂ (n₂ : ℝ) * trapBumpC A₃ B₃ Δ₃ (n₃ : ℝ) *
                  eZMod (((h₁ : ZMod Q) * (u_am : ZMod Q) * (n₂ : ZMod Q)⁻¹) * (n₃ : ZMod Q)⁻¹)) =
            ∑ h₁ ∈ nzIcc H₁, ∑ n₂ ∈ I₂, ∑ n₃ ∈ I₃,
              ((1 / (Q : ℝ) : ℝ) : ℂ) * trapHat A₁ B₁ Δ₁ ((h₁ : ℝ) / (Q : ℝ)) *
                trapBumpC A₂ B₂ Δ₂ (n₂ : ℝ) * trapBumpC A₃ B₃ Δ₃ (n₃ : ℝ) *
                  eZMod (((h₁ : ZMod Q) * (u_am : ZMod Q) * (n₂ : ZMod Q)⁻¹) * (n₃ : ZMod Q)⁻¹) := by
          calc _ = ∑ n₂ ∈ I₂, ∑ h₁ ∈ nzIcc H₁, ∑ n₃ ∈ I₃, _ := sum_congr rfl fun _ _ => sum_comm
            _ = _ := sum_comm
        rw [hcomm2]
        simp only [mul_sum]
        refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    rw [hrhs_eq]
    dsimp only [S_cong]
    rw [← sum_sub_distrib]
    calc
      ‖∑ n₂ ∈ I₂, (∑ n₃ ∈ I₃, trapBumpC A₂ B₂ Δ₂ (n₂ : ℝ) * trapBumpC A₃ B₃ Δ₃ (n₃ : ℝ) *
          ∑ n₁ ∈ (Finset.Icc 1 N₁).filter (fun n₁ => n₁ % Q = r_of n₂ n₃), trapBumpC A₁ B₁ Δ₁ (n₁ : ℝ) -
        ∑ n₃ ∈ I₃, trapBumpC A₂ B₂ Δ₂ (n₂ : ℝ) * trapBumpC A₃ B₃ Δ₃ (n₃ : ℝ) *
          (((1 / (Q : ℝ) : ℝ) : ℂ) * ∑ h₁ ∈ Finset.Icc (-(H₁ : ℤ)) (H₁ : ℤ),
            trapHat A₁ B₁ Δ₁ ((h₁ : ℝ) / (Q : ℝ)) *
              SwitchSqrt.eC (((h₁ : ℝ) * (r_of n₂ n₃ : ℝ)) / (Q : ℝ))))‖
        ≤ ∑ n₂ ∈ I₂, ∑ n₃ ∈ I₃,
            C_p * (L₁ / Δ₁) * ((Q : ℝ) / ((H₁ : ℝ) * Δ₁)) ^ K_deg := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun n₂ _ => ?_)
          rw [← sum_sub_distrib]
          refine (norm_sum_le _ _).trans (sum_le_sum fun n₃ _ => ?_)
          rw [← mul_sub, norm_mul, norm_mul]
          have h1 := norm_trapBumpC_le_one hAB₂ hΔ₂ (n₂ : ℝ)
          have h2 := norm_trapBumpC_le_one hAB₃ hΔ₃ (n₃ : ℝ)
          have h3 := hpoiss Q (r_of n₂ n₃) N₁ hQ1 (ZMod.val_lt _) A₁ B₁ Δ₁ hΔ₁ hA₁ hAB₁ hBN₁ H₁ hH₁
          have h12 : ‖trapBumpC A₂ B₂ Δ₂ (n₂ : ℝ)‖ * ‖trapBumpC A₃ B₃ Δ₃ (n₃ : ℝ)‖ ≤ 1 := by
            calc _ ≤ 1 * 1 := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
              _ = 1 := one_mul 1
          calc _ ≤ 1 * (C_p * (L₁ / Δ₁) * ((Q : ℝ) / ((H₁ : ℝ) * Δ₁)) ^ K_deg) :=
                mul_le_mul h12 h3 (norm_nonneg _) zero_le_one
            _ = _ := one_mul _
      _ = (I₂.card : ℝ) * (I₃.card : ℝ) * (C_p * (L₁ / Δ₁) * ((Q : ℝ) / ((H₁ : ℝ) * Δ₁)) ^ K_deg) := by
          simp only [sum_const, nsmul_eq_mul]; ring
      _ ≤ (N₂ : ℝ) * (N₃ : ℝ) * (max C_p C_inv * (L₁ / Δ₁) * ((Q : ℝ) / ((H₁ : ℝ) * Δ₁)) ^ K_deg) := by
          have hc2 : (I₂.card : ℝ) ≤ (N₂ : ℝ) := by
            exact_mod_cast (card_filter_le (Finset.Icc 1 N₂) _).trans_eq (by simp)
          have hc3 : (I₃.card : ℝ) ≤ (N₃ : ℝ) := by
            exact_mod_cast (card_filter_le (Finset.Icc 1 N₃) _).trans_eq (by simp)
          have hCp_le : C_p * (L₁ / Δ₁) * ((Q : ℝ) / ((H₁ : ℝ) * Δ₁)) ^ K_deg ≤
              max C_p C_inv * (L₁ / Δ₁) * ((Q : ℝ) / ((H₁ : ℝ) * Δ₁)) ^ K_deg :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity)
          exact mul_le_mul (mul_le_mul hc2 hc3 (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hCp_le
            (by positivity) (by positivity)
      _ = _ := by ring

  have hmain_cancel : ‖S_main0 - ((1 / (Q.totient : ℝ) : ℝ) : ℂ) * (T₁ * T₂ * T₃)‖ ≤
      2 * C_cop * ((Q.divisors.card : ℝ) / (Q.totient : ℝ)) *
        ((L₁ / Δ₁) * (N₂ : ℝ) * (N₃ : ℝ) + (N₁ : ℝ) * (L₂ / Δ₂) * (N₃ : ℝ) +
         (N₁ : ℝ) * (N₂ : ℝ) * (L₃ / Δ₃)) := by
    have hMT_eq : ((L₁ / (Q : ℝ) : ℝ) : ℂ) * M₂ * M₃ =
        ((1 / (Q.totient : ℝ) : ℝ) : ℂ) * (M₁ * M₂ * M₃) := by
      dsimp only [M₁, M₂, M₃]; push_cast
      have hphi_c : (Q.totient : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hphi_pos.ne'
      field_simp [hphi_c]
    have hdiff_A :
        ‖((1 / (Q.totient : ℝ) : ℝ) : ℂ) * (T₁ * T₂ * T₃ - M₁ * M₂ * M₃)‖ ≤
        C_cop * ((Q.divisors.card : ℝ) / (Q.totient : ℝ)) *
          ((L₁ / Δ₁) * (N₂ : ℝ) * (N₃ : ℝ) + (N₁ : ℝ) * (L₂ / Δ₂) * (N₃ : ℝ) +
           (N₁ : ℝ) * (N₂ : ℝ) * (L₃ / Δ₃)) := by
      have htele : T₁ * T₂ * T₃ - M₁ * M₂ * M₃ =
          (T₁ - M₁) * T₂ * T₃ + M₁ * (T₂ - M₂) * T₃ + M₁ * M₂ * (T₃ - M₃) := complex_tele3 T₁ T₂ T₃ M₁ M₂ M₃
      rw [htele, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have htri : ‖(T₁ - M₁) * T₂ * T₃ + M₁ * (T₂ - M₂) * T₃ + M₁ * M₂ * (T₃ - M₃)‖ ≤
          ‖T₁ - M₁‖ * ‖T₂‖ * ‖T₃‖ + ‖M₁‖ * ‖T₂ - M₂‖ * ‖T₃‖ + ‖M₁‖ * ‖M₂‖ * ‖T₃ - M₃‖ := by
        calc _ ≤ ‖(T₁ - M₁) * T₂ * T₃ + M₁ * (T₂ - M₂) * T₃‖ + ‖M₁ * M₂ * (T₃ - M₃)‖ := norm_add_le _ _
          _ ≤ ‖(T₁ - M₁) * T₂ * T₃‖ + ‖M₁ * (T₂ - M₂) * T₃‖ + ‖M₁ * M₂ * (T₃ - M₃)‖ := add_le_add (norm_add_le _ _) le_rfl

          _ = _ := by simp only [norm_mul]
      have ht1 : ‖T₁ - M₁‖ * ‖T₂‖ * ‖T₃‖ ≤ C_cop * (Q.divisors.card : ℝ) * ((L₁ / Δ₁) * (N₂ : ℝ) * (N₃ : ℝ)) := by
        calc _ ≤ (C_cop * (Q.divisors.card : ℝ) * (L₁ / Δ₁)) * (N₂ : ℝ) * (N₃ : ℝ) :=
              mul_le_mul (mul_le_mul he1 hT₂_le (norm_nonneg _) (by positivity)) hT₃_le (norm_nonneg _) (by positivity)
          _ = _ := by ring
      have ht2 : ‖M₁‖ * ‖T₂ - M₂‖ * ‖T₃‖ ≤ C_cop * (Q.divisors.card : ℝ) * ((N₁ : ℝ) * (L₂ / Δ₂) * (N₃ : ℝ)) := by
        calc _ ≤ (N₁ : ℝ) * (C_cop * (Q.divisors.card : ℝ) * (L₂ / Δ₂)) * (N₃ : ℝ) :=
              mul_le_mul (mul_le_mul hM₁_le he2 (norm_nonneg _) (Nat.cast_nonneg _)) hT₃_le (norm_nonneg _) (by positivity)
          _ = _ := by ring
      have ht3 : ‖M₁‖ * ‖M₂‖ * ‖T₃ - M₃‖ ≤ C_cop * (Q.divisors.card : ℝ) * ((N₁ : ℝ) * (N₂ : ℝ) * (L₃ / Δ₃)) := by
        calc _ ≤ (N₁ : ℝ) * (N₂ : ℝ) * (C_cop * (Q.divisors.card : ℝ) * (L₃ / Δ₃)) :=
              mul_le_mul (mul_le_mul hM₁_le hM₂_le (norm_nonneg _) (Nat.cast_nonneg _)) he3 (norm_nonneg _) (by positivity)
          _ = _ := by ring
      calc
        (1 / (Q.totient : ℝ)) * ‖(T₁ - M₁) * T₂ * T₃ + M₁ * (T₂ - M₂) * T₃ + M₁ * M₂ * (T₃ - M₃)‖
          ≤ (1 / (Q.totient : ℝ)) * (C_cop * (Q.divisors.card : ℝ) *
              ((L₁ / Δ₁) * (N₂ : ℝ) * (N₃ : ℝ) + (N₁ : ℝ) * (L₂ / Δ₂) * (N₃ : ℝ) +
               (N₁ : ℝ) * (N₂ : ℝ) * (L₃ / Δ₃))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            linarith [htri, ht1, ht2, ht3]
        _ = _ := by ring
    have hdiff_B :
        ‖S_main0 - ((L₁ / (Q : ℝ) : ℝ) : ℂ) * M₂ * M₃‖ ≤
        C_cop * ((Q.divisors.card : ℝ) / (Q.totient : ℝ)) *
          ((L₁ / Δ₁) * (N₂ : ℝ) * (N₃ : ℝ) + (N₁ : ℝ) * (L₂ / Δ₂) * (N₃ : ℝ) +
           (N₁ : ℝ) * (N₂ : ℝ) * (L₃ / Δ₃)) := by
      have htele : S_main0 - ((L₁ / (Q : ℝ) : ℝ) : ℂ) * M₂ * M₃ =
          ((L₁ / (Q : ℝ) : ℝ) : ℂ) * ((T₂ - M₂) * T₃ + M₂ * (T₃ - M₃)) := complex_tele2 _ T₂ T₃ M₂ M₃
      rw [htele, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have htri : ‖(T₂ - M₂) * T₃ + M₂ * (T₃ - M₃)‖ ≤ ‖T₂ - M₂‖ * ‖T₃‖ + ‖M₂‖ * ‖T₃ - M₃‖ := by
        simpa only [norm_mul] using norm_add_le ((T₂ - M₂) * T₃) (M₂ * (T₃ - M₃))
      have hLQ : L₁ / (Q : ℝ) ≤ (N₁ : ℝ) / (Q.totient : ℝ) :=
        div_le_div₀ (Nat.cast_nonneg _) hL₁_le hphi_pos hphi_le_Q
      have ht2 : ‖T₂ - M₂‖ * ‖T₃‖ ≤ C_cop * (Q.divisors.card : ℝ) * ((L₂ / Δ₂) * (N₃ : ℝ)) := by
        calc _ ≤ (C_cop * (Q.divisors.card : ℝ) * (L₂ / Δ₂)) * (N₃ : ℝ) :=
              mul_le_mul he2 hT₃_le (norm_nonneg _) (by positivity)
          _ = _ := by ring
      have ht3 : ‖M₂‖ * ‖T₃ - M₃‖ ≤ C_cop * (Q.divisors.card : ℝ) * ((N₂ : ℝ) * (L₃ / Δ₃)) := by
        calc _ ≤ (N₂ : ℝ) * (C_cop * (Q.divisors.card : ℝ) * (L₃ / Δ₃)) :=
              mul_le_mul hM₂_le he3 (norm_nonneg _) (Nat.cast_nonneg _)
          _ = _ := by ring
      have hnn1 : 0 ≤ (L₁ / Δ₁) * (N₂ : ℝ) * (N₃ : ℝ) := by positivity
      calc
        (L₁ / (Q : ℝ)) * ‖(T₂ - M₂) * T₃ + M₂ * (T₃ - M₃)‖
          ≤ ((N₁ : ℝ) / (Q.totient : ℝ)) * (C_cop * (Q.divisors.card : ℝ) *
              ((L₂ / Δ₂) * (N₃ : ℝ) + (N₂ : ℝ) * (L₃ / Δ₃))) := by
            exact mul_le_mul hLQ (by linarith [htri, ht2, ht3]) (norm_nonneg _) (by positivity)
        _ = C_cop * ((Q.divisors.card : ℝ) / (Q.totient : ℝ)) *
              ((N₁ : ℝ) * (L₂ / Δ₂) * (N₃ : ℝ) + (N₁ : ℝ) * (N₂ : ℝ) * (L₃ / Δ₃)) := by ring
        _ ≤ C_cop * ((Q.divisors.card : ℝ) / (Q.totient : ℝ)) *
              ((L₁ / Δ₁) * (N₂ : ℝ) * (N₃ : ℝ) + (N₁ : ℝ) * (L₂ / Δ₂) * (N₃ : ℝ) +
               (N₁ : ℝ) * (N₂ : ℝ) * (L₃ / Δ₃)) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hsub : S_main0 - ((1 / (Q.totient : ℝ) : ℝ) : ℂ) * (T₁ * T₂ * T₃) =
        (S_main0 - ((L₁ / (Q : ℝ) : ℝ) : ℂ) * M₂ * M₃) -
        ((1 / (Q.totient : ℝ) : ℝ) : ℂ) * (T₁ * T₂ * T₃ - M₁ * M₂ * M₃) := by
      have hring : ∀ s m0 c t m1 : ℂ, m0 = c * m1 → s - c * t = (s - m0) - c * (t - m1) := by
        intro s m0 c t m1 h; rw [h]; ring
      exact hring S_main0 (((L₁ / (Q : ℝ) : ℝ) : ℂ) * M₂ * M₃) ((1 / (Q.totient : ℝ) : ℝ) : ℂ)
        (T₁ * T₂ * T₃) (M₁ * M₂ * M₃) hMT_eq
    rw [hsub]
    exact (norm_sub_le _ _).trans (by linarith [hdiff_A, hdiff_B])

  let S_nz13 : ℂ :=
    ((1 / (Q : ℝ) ^ 2 : ℝ) : ℂ) * ∑ h₁ ∈ nzIcc H₁, ∑ h₃ ∈ nzIcc H₃,
      trapHat A₁ B₁ Δ₁ ((h₁ : ℝ) / (Q : ℝ)) * trapHat A₃ B₃ Δ₃ ((h₃ : ℝ) / (Q : ℝ)) *
        ∑ u₃ : (ZMod Q)ˣ, eZMod ((h₃ : ZMod Q) * (u₃ : ZMod Q)) *
          ∑ n₂ ∈ I₂, trapBumpC A₂ B₂ Δ₂ (n₂ : ℝ) *
            eZMod (((h₁ : ZMod Q) * (u_am : ZMod Q) * ((u₃⁻¹ : (ZMod Q)ˣ) : ZMod Q)) * (n₂ : ZMod Q)⁻¹)
  have hstep2_err : ‖S_nz1 - S_nz13‖ ≤
      2 * M_sh * (L₁ * (N₂ : ℝ) * L₃ / (Q : ℝ) ^ 2) * (H₁ : ℝ) * (Q.divisors.card : ℝ) +
      2 * M_sh * max C_p C_inv * L₁ * (N₂ : ℝ) * (H₁ : ℝ) * (L₃ / Δ₃) * ((Q : ℝ) / ((H₃ : ℝ) * Δ₃)) ^ K_deg := by
    let S_h3zero : ℂ :=
      ((1 / (Q : ℝ) : ℝ) : ℂ) * ∑ h₁ ∈ nzIcc H₁, trapHat A₁ B₁ Δ₁ ((h₁ : ℝ) / (Q : ℝ)) *
        ∑ n₂ ∈ I₂, trapBumpC A₂ B₂ Δ₂ (n₂ : ℝ) *
          (((1 / (Q : ℝ) : ℝ) : ℂ) * ((L₃ : ℂ) * ramanujanSum ((h₁ : ZMod Q) * (u_am : ZMod Q) * (n₂ : ZMod Q)⁻¹)))
    have hnz13_eq : S_nz13 =
        ((1 / (Q : ℝ) : ℝ) : ℂ) * ∑ h₁ ∈ nzIcc H₁, trapHat A₁ B₁ Δ₁ ((h₁ : ℝ) / (Q : ℝ)) *
          ∑ n₂ ∈ I₂, trapBumpC A₂ B₂ Δ₂ (n₂ : ℝ) *
            (((1 / (Q : ℝ) : ℝ) : ℂ) * ∑ h₃ ∈ nzIcc H₃,
              trapHat A₃ B₃ Δ₃ ((h₃ : ℝ) / (Q : ℝ)) *
                ∑ u₃ : (ZMod Q)ˣ, eZMod (((h₁ : ZMod Q) * (u_am : ZMod Q) * (n₂ : ZMod Q)⁻¹) *
                  ((u₃⁻¹ : (ZMod Q)ˣ) : ZMod Q) + (h₃ : ZMod Q) * (u₃ : ZMod Q))) := by
      dsimp only [S_nz13]
      have hq2 : ((1 / (Q : ℝ) ^ 2 : ℝ) : ℂ) = ((1 / (Q : ℝ) : ℝ) : ℂ) * ((1 / (Q : ℝ) : ℝ) : ℂ) := by
        push_cast; ring
      rw [hq2, mul_assoc]
      refine congrArg (((1 / (Q : ℝ) : ℝ) : ℂ) * ·) ?_
      rw [mul_sum]
      refine sum_congr rfl fun h₁ _ => ?_
      have hinner :
          (∑ n₂ ∈ I₂, trapBumpC A₂ B₂ Δ₂ (n₂ : ℝ) *
            (((1 / (Q : ℝ) : ℝ) : ℂ) * ∑ h₃ ∈ nzIcc H₃,
              trapHat A₃ B₃ Δ₃ ((h₃ : ℝ) / (Q : ℝ)) *
                ∑ u₃ : (ZMod Q)ˣ, eZMod (((h₁ : ZMod Q) * (u_am : ZMod Q) * (n₂ : ZMod Q)⁻¹) *
                  ((u₃⁻¹ : (ZMod Q)ˣ) : ZMod Q) + (h₃ : ZMod Q) * (u₃ : ZMod Q)))) =
          ((1 / (Q : ℝ) : ℝ) : ℂ) * ∑ h₃ ∈ nzIcc H₃, trapHat A₃ B₃ Δ₃ ((h₃ : ℝ) / (Q : ℝ)) *
            ∑ u₃ : (ZMod Q)ˣ, eZMod ((h₃ : ZMod Q) * (u₃ : ZMod Q)) *
              ∑ n₂ ∈ I₂, trapBumpC A₂ B₂ Δ₂ (n₂ : ℝ) *
                eZMod (((h₁ : ZMod Q) * (u_am : ZMod Q) * ((u₃⁻¹ : (ZMod Q)ˣ) : ZMod Q)) * (n₂ : ZMod Q)⁻¹) := by
        have hstepA :
            (∑ n₂ ∈ I₂, trapBumpC A₂ B₂ Δ₂ (n₂ : ℝ) *
              (((1 / (Q : ℝ) : ℝ) : ℂ) * ∑ h₃ ∈ nzIcc H₃,
                trapHat A₃ B₃ Δ₃ ((h₃ : ℝ) / (Q : ℝ)) *
                  ∑ u₃ : (ZMod Q)ˣ, eZMod (((h₁ : ZMod Q) * (u_am : ZMod Q) * (n₂ : ZMod Q)⁻¹) *
                    ((u₃⁻¹ : (ZMod Q)ˣ) : ZMod Q) + (h₃ : ZMod Q) * (u₃ : ZMod Q)))) =
            ∑ n₂ ∈ I₂, ∑ h₃ ∈ nzIcc H₃, ∑ u₃ : (ZMod Q)ˣ,
              ((1 / (Q : ℝ) : ℝ) : ℂ) * trapHat A₃ B₃ Δ₃ ((h₃ : ℝ) / (Q : ℝ)) *
                eZMod ((h₃ : ZMod Q) * (u₃ : ZMod Q)) * trapBumpC A₂ B₂ Δ₂ (n₂ : ℝ) *
                  eZMod (((h₁ : ZMod Q) * (u_am : ZMod Q) * ((u₃⁻¹ : (ZMod Q)ˣ) : ZMod Q)) * (n₂ : ZMod Q)⁻¹) := by
          refine sum_congr rfl fun n₂ _ => ?_
          rw [mul_sum, mul_sum]
          refine sum_congr rfl fun h₃ _ => ?_
          rw [mul_sum, mul_sum, mul_sum]
          refine sum_congr rfl fun u₃ _ => ?_
          rw [eZMod_add]
          have harg : (h₁ : ZMod Q) * (u_am : ZMod Q) * (n₂ : ZMod Q)⁻¹ * ((u₃⁻¹ : (ZMod Q)ˣ) : ZMod Q) =
              (h₁ : ZMod Q) * (u_am : ZMod Q) * ((u₃⁻¹ : (ZMod Q)ˣ) : ZMod Q) * (n₂ : ZMod Q)⁻¹ := by ring
          rw [harg]; ring
        rw [hstepA]
        have hcomm :
            (∑ n₂ ∈ I₂, ∑ h₃ ∈ nzIcc H₃, ∑ u₃ : (ZMod Q)ˣ,
              ((1 / (Q : ℝ) : ℝ) : ℂ) * trapHat A₃ B₃ Δ₃ ((h₃ : ℝ) / (Q : ℝ)) *
                eZMod ((h₃ : ZMod Q) * (u₃ : ZMod Q)) * trapBumpC A₂ B₂ Δ₂ (n₂ : ℝ) *
                  eZMod (((h₁ : ZMod Q) * (u_am : ZMod Q) * ((u₃⁻¹ : (ZMod Q)ˣ) : ZMod Q)) * (n₂ : ZMod Q)⁻¹)) =
            ∑ h₃ ∈ nzIcc H₃, ∑ u₃ : (ZMod Q)ˣ, ∑ n₂ ∈ I₂,
              ((1 / (Q : ℝ) : ℝ) : ℂ) * trapHat A₃ B₃ Δ₃ ((h₃ : ℝ) / (Q : ℝ)) *
                eZMod ((h₃ : ZMod Q) * (u₃ : ZMod Q)) * trapBumpC A₂ B₂ Δ₂ (n₂ : ℝ) *
                  eZMod (((h₁ : ZMod Q) * (u_am : ZMod Q) * ((u₃⁻¹ : (ZMod Q)ˣ) : ZMod Q)) * (n₂ : ZMod Q)⁻¹) := by
          rw [sum_comm]; refine sum_congr rfl fun _ _ => sum_comm
        rw [hcomm, mul_sum]
        refine sum_congr rfl fun h₃ _ => ?_
        rw [mul_sum, mul_sum]
        refine sum_congr rfl fun u₃ _ => ?_
        rw [mul_sum, mul_sum, mul_sum]
        refine sum_congr rfl fun n₂ _ => by ring
      rw [hinner]
      simp only [mul_sum]
      refine sum_congr rfl fun h₃ _ => by ring
    have hbd_tail3 : ‖S_nz1 - (S_h3zero + S_nz13)‖ ≤
        2 * M_sh * max C_p C_inv * L₁ * (N₂ : ℝ) * (H₁ : ℝ) * (L₃ / Δ₃) *
          ((Q : ℝ) / ((H₃ : ℝ) * Δ₃)) ^ K_deg := by
      have hcomb : S_nz1 - (S_h3zero + S_nz13) =
          ((1 / (Q : ℝ) : ℝ) : ℂ) * ∑ h₁ ∈ nzIcc H₁, trapHat A₁ B₁ Δ₁ ((h₁ : ℝ) / (Q : ℝ)) *
            ∑ n₂ ∈ I₂, trapBumpC A₂ B₂ Δ₂ (n₂ : ℝ) *
              ((∑ n₃ ∈ I₃, trapBumpC A₃ B₃ Δ₃ (n₃ : ℝ) *
                  eZMod (((h₁ : ZMod Q) * (u_am : ZMod Q) * (n₂ : ZMod Q)⁻¹) * (n₃ : ZMod Q)⁻¹)) -
                (((1 / (Q : ℝ) : ℝ) : ℂ) * (((L₃ : ℂ) * ramanujanSum ((h₁ : ZMod Q) * (u_am : ZMod Q) * (n₂ : ZMod Q)⁻¹)) +
                  ∑ h₃ ∈ nzIcc H₃, trapHat A₃ B₃ Δ₃ ((h₃ : ℝ) / (Q : ℝ)) *
                    ∑ u₃ : (ZMod Q)ˣ, eZMod (((h₁ : ZMod Q) * (u_am : ZMod Q) * (n₂ : ZMod Q)⁻¹) *
                      ((u₃⁻¹ : (ZMod Q)ˣ) : ZMod Q) + (h₃ : ZMod Q) * (u₃ : ZMod Q))))) := by
        rw [hnz13_eq]; dsimp only [S_nz1, S_h3zero]
        rw [← mul_add, ← mul_sub, ← sum_add_distrib, ← sum_sub_distrib]
        refine congrArg (((1 / (Q : ℝ) : ℝ) : ℂ) * ·) (sum_congr rfl fun h₁ _ => ?_)
        rw [← mul_add, ← mul_sub, ← sum_add_distrib, ← sum_sub_distrib]
        refine congrArg (trapHat A₁ B₁ Δ₁ ((h₁ : ℝ) / (Q : ℝ)) * ·) (sum_congr rfl fun n₂ _ => ?_)
        rw [← mul_add, ← mul_sub, ← mul_add]
      rw [hcomb, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      calc
        (1 / (Q : ℝ)) * ‖∑ h₁ ∈ nzIcc H₁, trapHat A₁ B₁ Δ₁ ((h₁ : ℝ) / (Q : ℝ)) *
            ∑ n₂ ∈ I₂, trapBumpC A₂ B₂ Δ₂ (n₂ : ℝ) * _‖
          ≤ (1 / (Q : ℝ)) * ∑ _h₁ ∈ nzIcc H₁, (M_sh * L₁) *
              ((N₂ : ℝ) * (C_inv * (Q : ℝ) * (L₃ / Δ₃) * ((Q : ℝ) / ((H₃ : ℝ) * Δ₃)) ^ K_deg)) := by
            refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun h₁ _ => ?_)) (by positivity)
            rw [norm_mul]
            refine mul_le_mul (norm_trapHat_le hsh0 hAB₁ hΔ₁ _) ?_ (norm_nonneg _) (by positivity)
            calc
              ‖∑ n₂ ∈ I₂, trapBumpC A₂ B₂ Δ₂ (n₂ : ℝ) * _‖
                ≤ ∑ _n₂ ∈ I₂, (C_inv * (Q : ℝ) * (L₃ / Δ₃) * ((Q : ℝ) / ((H₃ : ℝ) * Δ₃)) ^ K_deg) := by
                  refine (norm_sum_le _ _).trans (sum_le_sum fun n₂ _ => ?_)
                  rw [norm_mul]
                  calc _ ≤ 1 * (C_inv * (Q : ℝ) * (L₃ / Δ₃) * ((Q : ℝ) / ((H₃ : ℝ) * Δ₃)) ^ K_deg) :=
                        mul_le_mul (norm_trapBumpC_le_one hAB₂ hΔ₂ _)
                          (hinv_comp Q ((h₁ : ZMod Q) * (u_am : ZMod Q) * (n₂ : ZMod Q)⁻¹) N₃
                            A₃ B₃ Δ₃ hΔ₃ hA₃ hAB₃ hBN₃ H₃ hH₃)
                          (norm_nonneg _) zero_le_one
                    _ = _ := one_mul _
              _ = (I₂.card : ℝ) * (C_inv * (Q : ℝ) * (L₃ / Δ₃) * ((Q : ℝ) / ((H₃ : ℝ) * Δ₃)) ^ K_deg) := by
                  rw [sum_const, nsmul_eq_mul]
              _ ≤ (N₂ : ℝ) * (C_inv * (Q : ℝ) * (L₃ / Δ₃) * ((Q : ℝ) / ((H₃ : ℝ) * Δ₃)) ^ K_deg) := by
                  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                  exact_mod_cast (card_filter_le (Finset.Icc 1 N₂) _).trans_eq (by simp)
        _ = 2 * M_sh * C_inv * L₁ * (N₂ : ℝ) * (H₁ : ℝ) * (L₃ / Δ₃) * ((Q : ℝ) / ((H₃ : ℝ) * Δ₃)) ^ K_deg := by
            rw [sum_const, card_nzIcc, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
            field_simp [hQpos.ne']
        _ ≤ 2 * M_sh * max C_p C_inv * L₁ * (N₂ : ℝ) * (H₁ : ℝ) * (L₃ / Δ₃) *
              ((Q : ℝ) / ((H₃ : ℝ) * Δ₃)) ^ K_deg := by
            have hle : 2 * M_sh * C_inv ≤ 2 * M_sh * max C_p C_inv :=
              mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hL₁_pos.le) (Nat.cast_nonneg _))
              (Nat.cast_nonneg _)) (by positivity)) (by positivity)
    have hbd_h3zero : ‖S_h3zero‖ ≤
        2 * M_sh * (L₁ * (N₂ : ℝ) * L₃ / (Q : ℝ) ^ 2) * (H₁ : ℝ) * (Q.divisors.card : ℝ) := by
      dsimp only [S_h3zero]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      calc
        (1 / (Q : ℝ)) * ‖∑ h₁ ∈ nzIcc H₁, trapHat A₁ B₁ Δ₁ ((h₁ : ℝ) / (Q : ℝ)) * _‖
          ≤ (1 / (Q : ℝ)) * ∑ h₁ ∈ nzIcc H₁, (M_sh * L₁) *
              ((N₂ : ℝ) * ((L₃ / (Q : ℝ)) * (Int.gcd h₁ Q : ℝ))) := by
            refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun h₁ _ => ?_)) (by positivity)
            rw [norm_mul]
            refine mul_le_mul (norm_trapHat_le hsh0 hAB₁ hΔ₁ _) ?_ (norm_nonneg _) (by positivity)
            calc
              ‖∑ n₂ ∈ I₂, _‖ ≤ ∑ _n₂ ∈ I₂, ((L₃ / (Q : ℝ)) * (Int.gcd h₁ Q : ℝ)) := by
                refine (norm_sum_le _ _).trans (sum_le_sum fun n₂ hn2 => ?_)
                have hc2 := (mem_filter.mp hn2).2
                obtain ⟨u2, hu2⟩ := (ZMod.isUnit_iff_coprime n₂ Q).mpr hc2
                have hram : ‖ramanujanSum ((h₁ : ZMod Q) * (u_am : ZMod Q) * (n₂ : ZMod Q)⁻¹)‖ ≤
                    (Int.gcd h₁ Q : ℝ) := by
                  have harg : (h₁ : ZMod Q) * (u_am : ZMod Q) * (n₂ : ZMod Q)⁻¹ =
                      (h₁ : ZMod Q) * ((u_am * u2⁻¹ : (ZMod Q)ˣ) : ZMod Q) := by
                    dsimp only [u_am]
                    rw [← hu2, ZMod.inv_coe_unit]
                    simp only [Units.val_mul, mul_assoc]
                  rw [harg]; exact norm_ramanujanSum_intCast_mul_unit h₁ (u_am * u2⁻¹)
                rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
                  Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hL₃_pos.le]
                calc
                  ‖trapBumpC A₂ B₂ Δ₂ (n₂ : ℝ)‖ * ((1 / (Q : ℝ)) * (L₃ * ‖ramanujanSum _‖))
                    ≤ 1 * ((1 / (Q : ℝ)) * (L₃ * (Int.gcd h₁ Q : ℝ))) :=
                      mul_le_mul (norm_trapBumpC_le_one hAB₂ hΔ₂ _)
                        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hram hL₃_pos.le) (by positivity))
                        (by positivity) zero_le_one
                  _ = (L₃ / (Q : ℝ)) * (Int.gcd h₁ Q : ℝ) := by ring
              _ = (I₂.card : ℝ) * ((L₃ / (Q : ℝ)) * (Int.gcd h₁ Q : ℝ)) := by rw [sum_const, nsmul_eq_mul]
              _ ≤ (N₂ : ℝ) * ((L₃ / (Q : ℝ)) * (Int.gcd h₁ Q : ℝ)) := by
                  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                  exact_mod_cast (card_filter_le (Finset.Icc 1 N₂) _).trans_eq (by simp)
        _ = (M_sh * (L₁ * (N₂ : ℝ) * L₃ / (Q : ℝ) ^ 2)) * ∑ h₁ ∈ nzIcc H₁, (Int.gcd h₁ Q : ℝ) := by
            rw [mul_sum, mul_sum]; refine sum_congr rfl fun _ _ => by ring
        _ ≤ (M_sh * (L₁ * (N₂ : ℝ) * L₃ / (Q : ℝ) ^ 2)) * (2 * (H₁ : ℝ) * (Q.divisors.card : ℝ)) :=
            mul_le_mul_of_nonneg_left (sum_nzIcc_gcd_le hQ1 H₁) (by positivity)
        _ = _ := by ring
    rw [complex_sub_add_split S_nz1 S_h3zero S_nz13]
    exact (norm_add_le _ _).trans (by linarith [hbd_tail3, hbd_h3zero])

  let S_final : ℂ :=
    ((1 / (Q : ℝ) ^ 3 : ℝ) : ℂ) *
      ∑ h₁ ∈ nzIcc H₁, ∑ h₂ ∈ nzIcc H₂, ∑ h₃ ∈ nzIcc H₃,
        trapHat A₁ B₁ Δ₁ ((h₁ : ℝ) / (Q : ℝ)) *
        trapHat A₂ B₂ Δ₂ ((h₂ : ℝ) / (Q : ℝ)) *
        trapHat A₃ B₃ Δ₃ ((h₃ : ℝ) / (Q : ℝ)) *
        Fsum (h₁ : ZMod Q) (h₂ : ZMod Q) (h₃ : ZMod Q) ((a : ZMod Q) * (m : ZMod Q)⁻¹)
  have hstep3_err : ‖S_nz13 - S_final‖ ≤
      4 * M_sh ^ 2 * (L₁ * L₂ * L₃ / (Q : ℝ) ^ 3) * (H₁ : ℝ) * (H₃ : ℝ) * (Q.divisors.card : ℝ) ^ 2 +
      4 * M_sh ^ 2 * max C_p C_inv * L₁ * L₃ * (H₁ : ℝ) * (H₃ : ℝ) * (L₂ / Δ₂) *
        ((Q : ℝ) / ((H₂ : ℝ) * Δ₂)) ^ K_deg :=
    inner_step3_err_aux K_deg (C_p := C_p) hC_inv hM_sh hinv_comp hsh0 a Q N₂ H₁ H₂ H₃ m hH₂
      u_am hu_am A₁ B₁ Δ₁ A₂ B₂ Δ₂ A₃ B₃ Δ₃ hΔ₁ hAB₁ hΔ₂ hA₂ hAB₂ hBN₂ hΔ₃ hAB₃

  rw [hsplit_ap, complex_four_split S_cong (((1 / (Q.totient : ℝ) : ℝ) : ℂ) * (T₁ * T₂ * T₃)) S_main0 S_nz1 S_nz13 S_final]
  have htri4 : ∀ w x y z : ℂ, ‖w + x + y + z‖ ≤ ‖w‖ + ‖x‖ + ‖y‖ + ‖z‖ := fun w x y z =>
    (norm_add_le _ z).trans (add_le_add ((norm_add_le _ y).trans (add_le_add (norm_add_le w x) le_rfl)) le_rfl)
  exact (htri4 _ _ _ _).trans (by linarith [hstep1_err, hmain_cancel, hstep2_err, hstep3_err])

end
end Conjectures.Goldbach.Maynard11over21.TripleDivisor
