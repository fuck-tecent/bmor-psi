import Mathlib
import Conjectures.Goldbach.KcShiftSevenPrimeMultiplier.Contr.GramBaseS

namespace KcThm26.CM.KcShiftSharp.SMP

open Finset ChowlaRUON ChowlaRMC KcThm26.CM KcThm26.CM.KSC

/-- When the shared divisor is fixed, returning primes determine a residue class
for both lattice coordinates modulo their squarefree product. -/
theorem returning_kap_class {Z d C a b : ℕ} {w x y : Point} (hw : Int.gcd w.1 w.2 = 1)
    (hZ : Squarefree Z) (hZC : Nat.Coprime Z C) (hdC : d ∣ C)
    (hx : det w x = (Z : ℤ) * a - C) (hy : det w y = (Z : ℤ) * b - C)
    (hdx : (d : ℤ) ∣ det w x) (hdy : (d : ℤ) ∣ det w y)
    (hline : ∀ p ∈ Z.primeFactors, (p : ℤ) ∣ det x y) :
    (Z : ℤ) ∣ (kap w d x).1 - (kap w d y).1 ∧
      (Z : ℤ) ∣ (kap w d x).2 - (kap w d y).2 := by
  have hall (c : ℤ) (hc : ∀ p ∈ Z.primeFactors, (p : ℤ) ∣ c) : (Z : ℤ) ∣ c := by
    have hz : (Z : ℤ) = ∏ p ∈ Z.primeFactors, (p : ℤ) := by
      rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hZ]
    rw [hz]
    refine Finset.prod_dvd_of_coprime ?_ hc
    intro p hp q hq hpq
    exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hpq).isCoprime
  have hpc (p : ℕ) (hp : p ∈ Z.primeFactors) : ¬ p ∣ C := by
    intro h
    have hdvd := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) h
    rw [hZC.gcd_eq_one] at hdvd
    exact (Nat.prime_of_mem_primeFactors hp).not_dvd_one hdvd
  constructor
  · refine hall _ fun p hp => ?_
    obtain ⟨e, he⟩ := Nat.dvd_of_mem_primeFactors hp
    have heZ : (Z : ℤ) = (p : ℤ) * (e : ℤ) := by exact_mod_cast he
    have hmul : ((kap w d x).1 - (kap w d y).1) * (d : ℤ) =
        (p : ℤ) * ((e : ℤ) * ((a : ℤ) - b)) := by
      change (det w x / (d : ℤ) - det w y / (d : ℤ)) * (d : ℤ) = _
      rw [sub_mul, Int.ediv_mul_cancel hdx, Int.ediv_mul_cancel hdy, hx, hy, heZ]
      ring
    have hpd : ¬ (p : ℤ) ∣ (d : ℤ) := fun h => hpc p hp ((Int.ofNat_dvd.mp h).trans hdC)
    have hm : (p : ℤ) ∣ ((kap w d x).1 - (kap w d y).1) * (d : ℤ) := by
      rw [hmul]
      exact dvd_mul_right _ _
    exact ((Nat.prime_iff_prime_int.mp (Nat.prime_of_mem_primeFactors hp)).dvd_or_dvd hm).resolve_right hpd
  · refine hall _ fun p hp => ?_
    haveI : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
    obtain ⟨e, he⟩ := Nat.dvd_of_mem_primeFactors hp
    have heZ : (Z : ℤ) = (p : ℤ) * (e : ℤ) := by exact_mod_cast he
    have hx' : det w x = (p : ℤ) * (e * a : ℕ) - C := by rw [hx, heZ, Nat.cast_mul, mul_assoc]
    have hy' : det w y = (p : ℤ) * (e * b : ℕ) - C := by rw [hy, heZ, Nat.cast_mul, mul_assoc]
    exact raw_coord_dvd hw (hpc p hp) hx' hy' (hline p hp)

/-- Count the points in one residue class inside a rectangular box in the lattice coordinates. -/
theorem rectangle_class_card {A B q : ℕ} (hq : 1 ≤ q) (T : Finset (ℤ × ℤ))
    (hbox : ∀ v ∈ T, |v.1| ≤ (A : ℤ) ∧ |v.2| ≤ (B : ℤ))
    (hclass : ∀ v ∈ T, ∀ w ∈ T, (q : ℤ) ∣ v.1 - w.1 ∧ (q : ℤ) ∣ v.2 - w.2) :
    (T.card : ℝ) ≤ (1 + 2 * (A : ℝ) / (q : ℝ)) * (1 + 2 * (B : ℝ) / (q : ℝ)) := by
  let X := T.image Prod.fst
  let Y := T.image Prod.snd
  have hX : ∀ x ∈ X, -(A : ℤ) ≤ x ∧ x ≤ (A : ℤ) := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
    exact abs_le.mp (hbox v hv).1
  have hY : ∀ y ∈ Y, -(B : ℤ) ≤ y ∧ y ≤ (B : ℤ) := by
    intro y hy
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    exact abs_le.mp (hbox v hv).2
  have hXclass : ∀ x ∈ X, ∀ y ∈ X, (q : ℤ) ∣ x - y := by
    intro x hx y hy
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
    exact (hclass v hv w hw).1
  have hYclass : ∀ x ∈ Y, ∀ y ∈ Y, (q : ℤ) ∣ x - y := by
    intro x hx y hy
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
    exact (hclass v hv w hw).2
  have hxc := card_Icc_cong_le hq X hX hXclass
  have hyc := card_Icc_cong_le hq Y hY hYclass
  have hA : ((A : ℤ) : ℝ) - ((-(A : ℤ) : ℤ) : ℝ) = 2 * (A : ℝ) := by
    push_cast
    ring
  have hB : ((B : ℤ) : ℝ) - ((-(B : ℤ) : ℤ) : ℝ) = 2 * (B : ℝ) := by
    push_cast
    ring
  rw [hA, max_eq_right (by positivity)] at hxc
  rw [hB, max_eq_right (by positivity)] at hyc
  have hsub : T ⊆ X ×ˢ Y := fun v hv =>
    Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hv, Finset.mem_image_of_mem _ hv⟩
  have hcard : T.card ≤ X.card * Y.card := by
    simpa only [Finset.card_product] using Finset.card_le_card hsub
  calc (T.card : ℝ) ≤ (X.card : ℝ) * (Y.card : ℝ) := by exact_mod_cast hcard
    _ ≤ _ := mul_le_mul hxc hyc (by positivity) (by positivity)

/-- Multiplying the residue-class count by the mass of the new primes gives
the saving for a proper nonempty set of returning marks. -/
theorem rectangle_class_mass {A B Y Z : ℝ} (hY : 1 ≤ Y) (hZ : 0 < Z)
    (hA : A ≤ 10 ^ 12 * Y ^ ((4 : ℝ) / 5))
    (hB : B ≤ 10 ^ 12 * Y ^ ((1 : ℝ) / 2)) (hAB : A * B ≤ 10 ^ 12 * Y)
    {l₁ : ℝ} (hreturn : 1 / Z ≤ Real.exp (-l₁))
    (hbirth : Z / Y ≤ 4 * Real.exp (-l₁)) :
    (1 + 2 * A / Z) * (1 + 2 * B / Z) * (Z / Y) ≤
      (4 * 10 ^ 12 + 4) * (Real.exp (-l₁) + Y ^ (-(1 : ℝ) / 5)) := by
  have hYpos : 0 < Y := zero_lt_one.trans_le hY
  have hB' : B ≤ 10 ^ 12 * Y ^ ((4 : ℝ) / 5) := hB.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hY (by norm_num)) (by norm_num))
  have h₁ : 4 * (A * B) / (Z * Y) ≤ 4 * 10 ^ 12 * Real.exp (-l₁) := by
    calc 4 * (A * B) / (Z * Y) ≤ (4 * (10 ^ 12 * Y)) / (Z * Y) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hAB (by norm_num)) (by positivity)
      _ = (4 * 10 ^ 12) * (1 / Z) := by field_simp [hYpos.ne', hZ.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hreturn (by norm_num)
  have h₂ : (2 * A + 2 * B) / Y ≤ (4 * 10 ^ 12) * Y ^ (-(1 : ℝ) / 5) := by
    calc (2 * A + 2 * B) / Y ≤ ((4 * 10 ^ 12) * Y ^ ((4 : ℝ) / 5)) / Y :=
          div_le_div_of_nonneg_right (by linarith only [hA, hB']) hYpos.le
      _ = (4 * 10 ^ 12) * Y ^ (-(1 : ℝ) / 5) := by
          have hYpow : Y ^ (-(1 : ℝ) / 5) * Y = Y ^ ((4 : ℝ) / 5) := by
            conv_lhs => arg 2; rw [← Real.rpow_one Y]
            rw [← Real.rpow_add hYpos]
            norm_num
          rw [div_eq_iff (ne_of_gt hYpos)]
          linear_combination -(4 * 10 ^ 12 : ℝ) * hYpow
  have he :
      (1 + 2 * A / Z) * (1 + 2 * B / Z) * (Z / Y) =
        4 * (A * B) / (Z * Y) + (2 * A + 2 * B) / Y + Z / Y := by
    field_simp [hYpos.ne', hZ.ne']
    ring
  rw [he]
  linarith only [h₁, h₂, hbirth, Real.rpow_nonneg hYpos.le (-(1 : ℝ) / 5)]

/-- The contribution of one residue class in the reduced lattice box. -/
theorem returning_lattice_count {W : Finset Point} {Y D d Z : ℕ} {s r : ℝ} {w : Point}
    (hW : PosOK W s r) (hY : 1 ≤ Y) (hD : 1 ≤ D) (hDd : D ≤ d) (hZ : 1 ≤ Z)
    (hs : s ∈ Set.Icc (1 : ℝ) 16)
    (hgood : w ∈ wgS W Y d r w)
    (T : Finset Point)
    (hT : ∀ x ∈ T, x ∈ W ∧ (d : ℤ) ∣ det w x ∧ |det w x / (d : ℤ)| ≤ 17280 * (Y : ℤ))
    (hclass : ∀ x ∈ T, ∀ y ∈ T,
      (Z : ℤ) ∣ (kap w d x).1 - (kap w d y).1 ∧
        (Z : ℤ) ∣ (kap w d x).2 - (kap w d y).2)
    {l₁ : ℝ} (hreturn : 1 / (Z : ℝ) ≤ Real.exp (-l₁))
    (hbirth : (Z : ℝ) / (Y : ℝ) ≤ 4 * Real.exp (-l₁)) :
    (T.card : ℝ) * ((Z : ℝ) / (Y : ℝ)) ≤
      (4 * 10 ^ 12 + 4) * (Real.exp (-l₁) + (Y : ℝ) ^ (-(1 : ℝ) / 5)) := by
  obtain ⟨hdio, hinj, hreg⟩ := wbox_kap_coords hW hY hD hDd hs hgood T hT
  obtain ⟨a, b, c, e, hdet, A, B, hA, hB, hAB, hbox⟩ :=
    lattice_box Y hY ((d : ℝ) * rrel r w) hdio
  let f : Point → Point := fun x =>
    (a * (kap w d x).1 + b * (kap w d x).2, c * (kap w d x).1 + e * (kap w d x).2)
  have hf : Set.InjOn f (T : Set Point) := by
    intro x hx y hy he
    exact hinj hx hy (LATOP_unimod_injective hdet he)
  have hbox' (x : Point) (hx : x ∈ T.image f) : |x.1| ≤ (A : ℤ) ∧ |x.2| ≤ (B : ℤ) := by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨h₁, h₂, h₃⟩ := hreg v hv
    exact hbox _ _ h₁ h₂ h₃
  have hclass' : ∀ x ∈ T.image f, ∀ y ∈ T.image f,
      (Z : ℤ) ∣ x.1 - y.1 ∧ (Z : ℤ) ∣ x.2 - y.2 := by
    intro x hx y hy
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨⟨l, hl⟩, ⟨j, hj⟩⟩ := hclass x' hx' y' hy'
    exact ⟨⟨a * l + b * j, by dsimp [f]; linear_combination a * hl + b * hj⟩,
      ⟨c * l + e * j, by dsimp [f]; linear_combination c * hl + e * hj⟩⟩
  have hc := rectangle_class_card hZ (T.image f) hbox' hclass'
  rw [Finset.card_image_of_injOn hf] at hc
  exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans
    (rectangle_class_mass (by exact_mod_cast hY) (by exact_mod_cast hZ) hA hB hAB hreturn hbirth)

end KcThm26.CM.KcShiftSharp.SMP
