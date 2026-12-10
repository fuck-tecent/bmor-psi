import Mathlib
import Conjectures.Goldbach.ChowlaRelativeUnlinkedOperatorNorm

/- Local component RMCGeneric.
Derived from CGandGameEngineLearner/goldbach-proofs.
Original source SHA256 a877ed4db5a45c29cea4d770f07223fc078af8922cc551b8cbed5d499365d717.
Retained original lines and namespaces are unchanged; provenance accompanies this package. -/

namespace ChowlaRMC

noncomputable section

open ChowlaRUON

abbrev Point := ℤ × ℤ

def det (w z : Point) : ℤ := w.1 * z.2 - w.2 * z.1

def coord (w z : Point) : ℤ := det z (wstar w)

def tau (r : ℝ) (w : Point) : ℝ := (w.1 : ℝ) + r * (w.2 : ℝ)

def line (p : ℕ) (w : Point) : Option (ZMod p) :=
  if (w.1 : ZMod p) = 0 then none else some ((w.2 : ZMod p) * (w.1 : ZMod p)⁻¹)

theorem primitive_reduction {p : ℕ} [Fact p.Prime] {w : Point}
    (hw : Int.gcd w.1 w.2 = 1) : (w.1 : ZMod p) = 0 → (w.2 : ZMod p) ≠ 0 := by
  intro hx hy
  have h := congrArg (fun z : ℤ => (z : ZMod p)) (COORDS_det_wstar w hw)
  push_cast at h
  simp [hx, hy] at h

theorem line_eq_iff {p : ℕ} [Fact p.Prime] {w z : Point}
    (hw : Int.gcd w.1 w.2 = 1) (hz : Int.gcd z.1 z.2 = 1) :
    line p w = line p z ↔ (p : ℤ) ∣ det w z := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [det, Int.cast_sub, Int.cast_mul]
  by_cases hx : (w.1 : ZMod p) = 0 <;> by_cases hx' : (z.1 : ZMod p) = 0
  · simp [line, hx, hx']
  · simp [line, hx, hx', primitive_reduction hw hx]
  · simp [line, hx, hx', primitive_reduction hz hx']
  · simp only [line, ite_eq_right hx, ite_eq_right hx', Option.some.injEq, ← div_eq_mul_inv,
      div_eq_div_iff hx hx', sub_eq_zero]
    constructor <;> intro h <;> linear_combination -h

theorem tau_decomp {r : ℝ} {w z : Point} (hw : Int.gcd w.1 w.2 = 1) :
    tau r z = (coord w z : ℝ) * tau r w + (det w z : ℝ) * tau r (wstar w) := by
  obtain ⟨hx, hy⟩ := COORDS_decomp w z (COORDS_det_wstar w hw)
  change z.1 = coord w z * w.1 + det w z * (wstar w).1 at hx
  change z.2 = coord w z * w.2 + det w z * (wstar w).2 at hy
  have hx' := congrArg (fun n : ℤ => (n : ℝ)) hx
  have hy' := congrArg (fun n : ℤ => (n : ℝ)) hy
  push_cast at hx' hy'
  unfold tau
  linear_combination hx' + r * hy'

theorem tau_ratio {s r : ℝ} {w z : Point} (hw : Int.gcd w.1 w.2 = 1)
    (hs : 0 < s) (hwpos : 1 ≤ s * tau r w) (hwle : s * tau r w ≤ 16)
    (hzpos : 1 ≤ s * tau r z) (hzle : s * tau r z ≤ 16) :
    (coord w z : ℝ) + (det w z : ℝ) * rrel r w ∈ Set.Icc (1 / 16 : ℝ) 16 := by
  have hw0 : 0 < tau r w := pos_of_mul_pos_right (by linarith : 0 < s * tau r w) hs.le
  have hρ : rrel r w = tau r (wstar w) / tau r w := by
    simp [rrel, tau, wstar]
  have he : (coord w z : ℝ) + (det w z : ℝ) * rrel r w = (s * tau r z) / (s * tau r w) := by
    rw [hρ, tau_decomp (w := w) (z := z) hw]
    field_simp
  rw [he]
  constructor
  · rw [le_div_iff₀ (by positivity)]
    linarith
  · rw [div_le_iff₀ (by positivity)]
    linarith

theorem det_in_basis {w : Point} (hw : Int.gcd w.1 w.2 = 1) (x y : Point) :
    det x y = coord w x * det w y - det w x * coord w y := by
  unfold coord det
  linear_combination -(x.1 * y.2 - x.2 * y.1) * COORDS_det_wstar w hw

theorem coord_injective {w : Point} (hw : Int.gcd w.1 w.2 = 1) {x y : Point}
    (hh : coord w x = coord w y) (hj : det w x = det w y) : x = y := by
  obtain ⟨hx, hx'⟩ := COORDS_decomp w x (COORDS_det_wstar w hw)
  obtain ⟨hy, hy'⟩ := COORDS_decomp w y (COORDS_det_wstar w hw)
  unfold coord det at hh
  unfold det at hj
  exact Prod.ext (by rw [hx, hh, hj, ← hy]) (by rw [hx', hh, hj, ← hy'])

theorem raw_coord_dvd {p c : ℕ} [Fact p.Prime] {w x y : Point} {U₁ U₂ : ℕ}
    (hw : Int.gcd w.1 w.2 = 1) (hc : ¬ p ∣ c)
    (hx : det w x = (p : ℤ) * U₁ - c) (hy : det w y = (p : ℤ) * U₂ - c)
    (hxy : (p : ℤ) ∣ det x y) : (p : ℤ) ∣ coord w x - coord w y := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hxy ⊢
  rw [det_in_basis hw, hx, hy] at hxy
  push_cast at hxy ⊢
  simp only [ZMod.natCast_self, zero_mul, zero_sub] at hxy
  have hc' : (c : ZMod p) ≠ 0 := by
    simpa only [ne_eq, ZMod.natCast_eq_zero_iff] using hc
  have he : ((coord w x : ZMod p) - (coord w y : ZMod p)) * (c : ZMod p) = 0 := by
    linear_combination -hxy
  exact (mul_eq_zero.mp he).resolve_right hc'

theorem raw_phase_distance {p c U₁ U₂ : ℕ} {h₁ h₂ : ℤ} {ρ : ℝ}
    (hp : 0 < p) (hh : (p : ℤ) ∣ h₁ - h₂)
    (hx : (h₁ : ℝ) + ((p : ℝ) * U₁ - c) * ρ ∈ Set.Icc (1 / 16 : ℝ) 16)
    (hy : (h₂ : ℝ) + ((p : ℝ) * U₂ - c) * ρ ∈ Set.Icc (1 / 16 : ℝ) 16) :
    distInt (((U₁ : ℝ) - U₂) * ρ) < 16 / p := by
  obtain ⟨q, hq⟩ := hh
  have hq' : (h₁ : ℝ) - h₂ = (p : ℝ) * q := by exact_mod_cast hq
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  refine lt_of_le_of_lt (round_le (((U₁ : ℝ) - U₂) * ρ) (-q)) ?_
  rw [Int.cast_neg, lt_div_iff₀ hp', ← abs_of_pos hp', ← abs_mul, abs_lt]
  obtain ⟨hx₁, hx₂⟩ := hx
  obtain ⟨hy₁, hy₂⟩ := hy
  constructor <;> nlinarith

theorem raw_unique_product {p c d₁ d₂ Z₁ Z₂ Tf : ℕ} [Fact p.Prime]
    {w x y : Point} {s r lam : ℝ} (hs : 0 < s)
    (hw : Int.gcd w.1 w.2 = 1) (hws : s * tau r w ∈ Set.Icc (1 : ℝ) 16)
    (hxs : s * tau r x ∈ Set.Icc (1 : ℝ) 16) (hys : s * tau r y ∈ Set.Icc (1 : ℝ) 16)
    (hc : ¬ p ∣ c) (hp : Real.exp lam < p)
    (hx : det w x = (p : ℤ) * (d₁ * Z₁ * Tf : ℕ) - c)
    (hy : det w y = (p : ℤ) * (d₂ * Z₂ * Tf : ℕ) - c)
    (hxy : (p : ℤ) ∣ det x y)
    (hsep : d₁ * Z₁ ≠ d₂ * Z₂ →
      100 * Real.exp (-lam) ≤ distInt ((((d₁ * Z₁ : ℕ) : ℤ) - ((d₂ * Z₂ : ℕ) : ℤ)) *
        (Tf : ℝ) * rrel r w)) : d₁ * Z₁ = d₂ * Z₂ := by
  have pp : Nat.Prime p := Fact.out
  have h₁ := tau_ratio hw hs hws.1 hws.2 hxs.1 hxs.2
  have h₂ := tau_ratio hw hs hws.1 hws.2 hys.1 hys.2
  rw [hx, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast] at h₁
  rw [hy, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast] at h₂
  have hd := raw_phase_distance pp.pos (raw_coord_dvd hw hc hx hy hxy) h₁ h₂
  by_contra hn
  have h := hsep hn
  have he : (((d₁ * Z₁ * Tf : ℕ) : ℝ) - ((d₂ * Z₂ * Tf : ℕ) : ℝ)) * rrel r w =
      ((((d₁ * Z₁ : ℕ) : ℤ) - ((d₂ * Z₂ : ℕ) : ℤ)) : ℝ) * (Tf : ℝ) * rrel r w := by
    push_cast
    ring
  rw [he] at hd
  have hbound : 16 / (p : ℝ) ≤ 100 * Real.exp (-lam) := by
    rw [Real.exp_neg, ← div_eq_mul_inv]
    calc 16 / (p : ℝ) ≤ 16 / Real.exp lam :=
           div_le_div_of_nonneg_left (by norm_num) (Real.exp_pos _) hp.le
      _ ≤ 100 / Real.exp lam := div_le_div_of_nonneg_right (by norm_num) (Real.exp_pos _).le
  exact (not_lt_of_ge h) (hd.trans_le hbound)

theorem horizontal_box_card {p A B : ℕ} (hp : 0 < p) (S : Finset Point)
    (hbox : ∀ w ∈ S, |w.1| ≤ (A : ℤ) ∧ |w.2| ≤ (B : ℤ))
    (hslope : ∀ x ∈ S, ∀ y ∈ S, x.2 = y.2 → (x.1 : ZMod p) = (y.1 : ZMod p)) :
    (S.card : ℝ) ≤ (2 * (A : ℝ) / p + 1) * (2 * (B : ℝ) + 1) := by
  let f (w : Point) : Point := ((w.1 + A) / p, w.2)
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  have hinj : Set.InjOn f (S : Set Point) := by
    intro x hx y hy he
    obtain ⟨hq, hb⟩ := Prod.mk.inj he
    have hmod := (ZMod.intCast_eq_intCast_iff _ _ _).mp (hslope x hx y hy hb)
    have hemod : Int.emod (x.1 + A) p = Int.emod (y.1 + A) p := hmod.add_right (A : ℤ)
    have heq : x.1 + A = y.1 + A := by
      calc x.1 + A = Int.emod (x.1 + A) p + p * ((x.1 + A) / (p : ℤ)) :=
               (Int.emod_add_mul_ediv _ _).symm
        _ = Int.emod (y.1 + A) p + p * ((y.1 + A) / (p : ℤ)) := by rw [hemod, hq]
        _ = y.1 + A := Int.emod_add_mul_ediv _ _
    exact Prod.ext (by omega) hb
  let rect := Finset.Icc (0 : ℤ) ((2 * A / p : ℕ) : ℤ) ×ˢ Finset.Icc (-(B : ℤ)) B
  have hm : Set.MapsTo f (S : Set Point) (rect : Set Point) := by
    intro w hw
    obtain ⟨h₁, h₂⟩ := hbox w hw
    rw [abs_le] at h₁ h₂
    refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨Int.ediv_nonneg (by omega)
      hp'.le, ?_⟩, Finset.mem_Icc.mpr h₂⟩
    change (w.1 + A) / (p : ℤ) ≤ ((2 * A / p : ℕ) : ℤ)
    rw [Int.natCast_ediv, Nat.cast_mul, Nat.cast_ofNat]
    exact Int.ediv_le_ediv hp' (by omega)
  have hcard := Finset.card_le_card_of_injOn f hm hinj
  dsimp only [rect] at hcard
  rw [Finset.card_product, Int.card_Icc, Int.card_Icc] at hcard
  have ha : (((2 * A / p : ℕ) : ℤ) + 1 - 0).toNat = 2 * A / p + 1 := by
    generalize 2 * A / p = n
    omega
  have hb : ((B : ℤ) + 1 - -(B : ℤ)).toNat = 2 * B + 1 := by omega
  rw [ha, hb] at hcard
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp
  have hquot : ((2 * A / p : ℕ) : ℝ) ≤ 2 * (A : ℝ) / p := by
    rw [le_div_iff₀ hpR]
    exact_mod_cast Nat.div_mul_le_self (2 * A) p
  calc (S.card : ℝ) ≤ (((2 * A / p : ℕ) : ℝ) + 1) * (2 * (B : ℝ) + 1) := by
         exact_mod_cast hcard
    _ ≤ _ := by gcongr

theorem line_box_card {p A B : ℕ} [Fact p.Prime] (S : Finset Point)
    (hbox : ∀ w ∈ S, |w.1| ≤ (A : ℤ) ∧ |w.2| ≤ (B : ℤ))
    (hline : ∀ x ∈ S, ∀ y ∈ S, (p : ℤ) ∣ det x y) :
    (S.card : ℝ) ≤ 4 * ((A : ℝ) * B) / p + 2 * A + 2 * B + 1 := by
  classical
  have pp : Nat.Prime p := Fact.out
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast pp.one_le
  have hnum (a b : ℕ) :
      (2 * (a : ℝ) / p + 1) * (2 * (b : ℝ) + 1) ≤
        4 * ((a : ℝ) * b) / p + 2 * a + 2 * b + 1 := by
    have hq : 2 * (a : ℝ) / p ≤ 2 * a := div_le_self (by positivity) hp
    linarith only [show (2 * (a : ℝ) / p + 1) * (2 * (b : ℝ) + 1) =
      4 * ((a : ℝ) * b) / p + 2 * a / p + 2 * b + 1 by ring, hq]
  by_cases hall : ∀ z ∈ S, (z.2 : ZMod p) = 0
  · let T := S.image Prod.swap
    have ht : ∀ w ∈ T, |w.1| ≤ (B : ℤ) ∧ |w.2| ≤ (A : ℤ) := by
      intro w hw
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
      exact (hbox z hz).symm
    have hl : ∀ x ∈ T, ∀ y ∈ T, x.2 = y.2 → (x.1 : ZMod p) = (y.1 : ZMod p) := by
      intro x hx y hy _
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
      exact (hall z hz).trans (hall v hv).symm
    have htcard : T.card = S.card := Finset.card_image_of_injective _ Prod.swap_injective
    have h := (horizontal_box_card pp.pos T ht hl).trans (hnum B A)
    rw [htcard] at h
    convert h using 1
    ring
  · push Not at hall
    obtain ⟨z, hz, hz₂⟩ := hall
    apply le_trans (horizontal_box_card pp.pos S hbox ?_) (hnum A B)
    intro x hx y hy he
    have h₁ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hline x hx z hz)
    have h₂ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hline y hy z hz)
    simp only [det, Int.cast_sub, Int.cast_mul, he] at h₁ h₂
    have hm : ((x.1 : ZMod p) - (y.1 : ZMod p)) * (z.2 : ZMod p) = 0 := by
      linear_combination h₁ - h₂
    exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_right hz₂)

theorem wgood_line_card {H M N₀ Y D d p : ℕ} [Fact p.Prime] {s t₀ r : ℝ} {v : Point}
    (hY : 1 ≤ Y) (hD : 1 ≤ D) (hDd : D ≤ d) (hs : s ∈ Set.Icc (1 : ℝ) 16)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hv : Int.gcd v.1 v.2 = 1) (hpd : ¬ p ∣ d)
    (S : Finset Point) (hS : S ⊆ Wgood H M N₀ Y D d s t₀ r v)
    (hline : ∀ x ∈ S, ∀ y ∈ S, (p : ℤ) ∣ det x y) :
    (S.card : ℝ) ≤ 10 ^ 13 * ((Y : ℝ) / p + (Y : ℝ) ^ ((4 : ℝ) / 5)) := by
  classical
  obtain hEmpty | ⟨zs, hzs⟩ := S.eq_empty_or_nonempty
  · subst S
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity
  obtain ⟨hdio, hinj, hregion, hdet⟩ := Wgood_coords hY hD hDd hs hr hv (hS hzs)
  obtain ⟨a, b, c, e, hmat, A, B, hA, hB, hAB, hrect⟩ := lattice_box Y hY _ hdio
  let f₀ (z : Point) : Point := (a * z.1 + b * z.2, c * z.1 + e * z.2)
  let f := f₀ ∘ kap zs d
  have hfi : Set.InjOn f (S : Set Point) :=
    (LATOP_unimod_injective hmat).comp_injOn (hinj.mono hS)
  have hbox : ∀ z ∈ S.image f, |z.1| ≤ (A : ℤ) ∧ |z.2| ≤ (B : ℤ) := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨h₁, h₂, h₃⟩ := hregion w (hS hw)
    exact hrect _ _ h₁ h₂ h₃
  have hfl : ∀ x ∈ S.image f, ∀ y ∈ S.image f, (p : ℤ) ∣ det x y := by
    intro x hx y hy
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    have hfdet (u t : Point) : det (f₀ u) (f₀ t) = det u t := by
      unfold f₀ det
      dsimp only
      linear_combination (u.1 * t.2 - u.2 * t.1) * hmat
    have hdw := (COORDS_mem (hS hw)).2.2.2.2.2.2.2.1
    have hdz := (COORDS_mem (hS hz)).2.2.2.2.2.2.2.1
    have hdvd : (d : ℤ) ∣ det w z := dvd_det_of_primitive hv hdw hdz
    have heq : det (f w) (f z) * (d : ℤ) = - det w z := by
      change det (f₀ _) (f₀ _) * _ = _
      rw [hfdet, ← show (- det w z) / (d : ℤ) = det (kap zs d w) (kap zs d z) from
        hdet w (hS hw) z (hS hz)]
      exact Int.ediv_mul_cancel (dvd_neg.mpr hdvd)
    have hmod := congrArg (fun n : ℤ => (n : ZMod p)) heq
    have hzero := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hline w hw z hz)
    simp only [Int.cast_mul, Int.cast_natCast, Int.cast_neg, hzero, neg_zero] at hmod
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      ((mul_eq_zero.mp hmod).resolve_right (fun h => hpd ((ZMod.natCast_eq_zero_iff d p).mp h)))
  have h := line_box_card (S.image f) hbox hfl
  rw [Finset.card_image_of_injOn hfi] at h
  have hy : (1 : ℝ) ≤ Y := by exact_mod_cast hY
  have h₁ : (Y : ℝ) ^ ((1 : ℝ) / 2) ≤ (Y : ℝ) ^ ((4 : ℝ) / 5) :=
    Real.rpow_le_rpow_of_exponent_le hy (by norm_num)
  have h₂ : 1 ≤ (Y : ℝ) ^ ((4 : ℝ) / 5) := Real.one_le_rpow hy (by norm_num)
  have h₃ : (A : ℝ) * B / p ≤ 10 ^ 12 * (Y : ℝ) / p :=
    div_le_div_of_nonneg_right hAB (Nat.cast_nonneg _)
  have h₄ := mul_le_mul_of_nonneg_left h₁ (by norm_num : (0 : ℝ) ≤ 10 ^ 12)
  have h₅ : 0 ≤ (Y : ℝ) / p := by positivity
  simp only [div_eq_mul_inv, mul_assoc] at h h₃ h₅ ⊢
  linarith only [h, hA, hB, h₃, h₄, h₅, h₂]

structure ScaleConditions (ε : ℝ) (H k : ℕ) (Jp : Finset ℕ)
    (M N₀ Y D : ℕ) (s t r : ℝ) : Prop where
  evenH : Even H
  intervals : Jp ∈ (Finset.range (BB ε H)).powersetCard k
  spaced : ∀ i ∈ Jp, ∀ j ∈ Jp, i < j → i + 3 ≤ j
  mLow : (H : ℝ) ^ ((1 : ℝ) / 100) ≤ M
  nLow : (H : ℝ) ^ ((1 : ℝ) / 100) ≤ N₀
  mn : M * N₀ < H
  yOne : 1 ≤ Y
  yLow : Real.exp (LL H ^ (ε / 8)) / 4 ≤ Y
  yHigh : (Y : ℝ) ≤ Real.exp (2 * LL H ^ (1 / 2 - ε / 8))
  hLow : (H : ℝ) ≤ (Y : ℝ) * M * N₀
  active : (AY ε H Jp Y).Nonempty
  dOne : 1 ≤ D
  dLow : Real.exp ((JJ ε H : ℝ) * LL H ^ (ε / 8)) / 2 ≤ D
  dHigh : D ≤ (4 * Y) ^ (2 * JJ ε H)
  sRange : s ∈ Set.Icc (1 : ℝ) 16
  tRange : t ∈ Set.Icc (1 : ℝ) 2
  rRange : r ∈ Set.Icc (0 : ℝ) 1

def unlinkKernel (ε A : ℝ) (H : ℕ) (Jp : Finset ℕ) (Y d : ℕ) (η ψ : ℝ → ℝ)
    (u u' : Point × ℕ) : ℂ :=
  if Nat.Coprime u.2 u'.2 then
    ((η (u'.2 / (Y : ℝ)) * η (u.2 / (Y : ℝ)) *
      Real.sqrt (mwt ε H Jp u'.2 * mwt ε H Jp u.2)) : ℂ) *
      Hrel ψ (LL H ^ A) Y ((-det u.1 u'.1) / (d : ℤ)) u'.2 u.2
  else 0

theorem absorb_unlinked {L Y C ε E : ℝ}
    (hL : 1 ≤ L) (hC : 0 < C) (hCL : 18 * C ≤ L) (hε : 0 < ε)
    (hY : 1 ≤ Y) (hYlo : L ^ (10 * (E + 2)) ≤ Y)
    (hYhi : Y ≤ Real.exp (2 * L ^ (1 / 2 - ε / 8))) :
    C * (L ^ (-(E + 2)) + Y ^ (-(1 : ℝ) / 10)) * (Real.log Y + 1) ≤ L ^ (-E) / 3 := by
  have hLpos : 0 < L := by linarith
  have hdec := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hLpos _) hYlo
    (by norm_num : -(1 : ℝ) / 10 ≤ 0)
  rw [← Real.rpow_mul hLpos.le, show 10 * (E + 2) * (-(1 : ℝ) / 10) = -(E + 2) by ring] at hdec
  have hlog := Real.log_le_log (by linarith : 0 < Y) hYhi
  rw [Real.log_exp] at hlog
  have hpow : L ^ (1 / 2 - ε / 8) ≤ L := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le hL (by linarith : 1 / 2 - ε / 8 ≤ 1))
  have hlog' : Real.log Y + 1 ≤ 3 * L := by linarith
  have heq : L ^ (-(E + 2)) * L ^ 2 = L ^ (-E) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hLpos]
    congr 1
    push_cast
    ring
  calc C * (L ^ (-(E + 2)) + Y ^ (-(1 : ℝ) / 10)) * (Real.log Y + 1)
         ≤ C * (L ^ (-(E + 2)) + L ^ (-(E + 2))) * (3 * L) := by
             gcongr
             linarith [Real.log_nonneg hY]
    _ = 18 * C * (L ^ (-(E + 2)) * L / 3) := by ring
    _ ≤ L * (L ^ (-(E + 2)) * L / 3) := by gcongr
    _ = L ^ (-E) / 3 := by rw [← heq]; ring

theorem unlinked_block_contraction {ε E : ℝ} {k : ℕ} (hε : 0 < ε) (hε' : ε < 1)
    (hE : 0 < E) (hk : 1 ≤ k) (η ψ : ℝ → ℝ)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hη₀ : ∀ u, u ≤ 1 ∨ 4 ≤ u → η u = 0)
    (hη₁ : ∀ u, 0 ≤ η u ∧ η u ≤ 1) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ₁ : ∀ u, |u| ≤ 4 → ψ u = 1) (hψ₀ : ∀ u, 5 ≤ |u| → ψ u = 0)
    (hψe : ∀ u, ψ (-u) = ψ u) (hψb : ∀ u, 0 ≤ ψ u ∧ ψ u ≤ 1) :
    ∃ H₀ : ℕ, 4 ≤ H₀ ∧ ∀ {H : ℕ}, H₀ ≤ H → ∀ {Jp M N₀ Y D s t r},
      ScaleConditions ε H k Jp M N₀ Y D s t r →
      ∀ {d}, IsProdCard ε H Jp (JJ ε H) d → D ≤ d → d < 2 * D →
      ∀ {v : Point}, Int.gcd v.1 v.2 = 1 →
        OpBound (Wgood H M N₀ Y D d s t r v ×ˢ Ad ε H Jp Y d)
          (unlinkKernel ε (E + 2) H Jp Y d η ψ) (LL H ^ (-E) / 3) := by
  have hop := ChowlaRUON.bridge.mp Conjectures.Goldbach.ChowlaRelativeUnlinkedOperatorNorm
  obtain ⟨C, hC, N, hN, h⟩ := hop ε hε hε' (E + 2) (by linarith) k hk η hη hη₀ hη₁
    ψ hψ hψ₁ hψ₀ hψe hψb
  obtain ⟨N₁, _, h₁⟩ := params_exist hε hε' (by linarith : 0 < 10 * (E + 2))
  have hL : Filter.Tendsto LL Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N₂, h₂⟩ := Filter.eventually_atTop.mp (hL.eventually_ge_atTop (18 * C))
  refine ⟨max N (max N₁ N₂), hN.trans (le_max_left _ _), ?_⟩
  intro H hH Jp M N₀ Y D s t r hsc d hd hDd hdD v hv
  have hn : N ≤ H := (le_max_left _ _).trans hH
  have hn' := (le_max_right N (max N₁ N₂)).trans hH
  have hpar := h₁ H ((le_max_left _ _).trans hn')
  have hsmall : LL H ^ (10 * (E + 2)) ≤ (Y : ℝ) := by
    linarith [hpar.2.2.2.1, hpar.2.2.2.2, hsc.yLow]
  refine OpBound.mono (N := C * (LL H ^ (-(E + 2)) + (Y : ℝ) ^ (-(1 : ℝ) / 10)) *
    (Real.log (Y : ℝ) + 1)) ?_
    (absorb_unlinked (VJ_one_lt_log_of_four_le (hN.trans hn)).le hC
      (h₂ H ((le_max_right _ _).trans hn')) hε (by exact_mod_cast hsc.yOne) hsmall hsc.yHigh)
  intro x y
  simpa only [unlinkKernel, det, Finset.sum_filter, mul_ite, mul_zero, mul_assoc] using
    h H hn hsc.evenH Jp hsc.intervals hsc.spaced M N₀ Y D hsc.mLow hsc.nLow hsc.mn
      hsc.yOne hsc.yLow hsc.yHigh hsc.hLow hsc.active hsc.dOne hsc.dLow hsc.dHigh
      s hsc.sRange t hsc.tRange r hsc.rRange d hd hDd hdD v hv x y

section LineAverages

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]

def atom (α : Type*) [Fintype α] : ℝ := (Fintype.card α : ℝ)⁻¹

def hit (x y : α) : ℝ := if x = y then 1 else 0

def compatible (x : Option α) (u : α) : ℝ :=
  match x with
  | none => 1
  | some v => hit v u

/-- At an inactive vertex the empty label represents the constant function. A stored line
represents its centered indicator, scaled by the number of projective lines. -/
def lineBasis : Option α → Option α → α → ℝ
  | none, none, _ => 1
  | none, some l, u => (Fintype.card α : ℝ) * hit l u - 1
  | some v, none, u => (Fintype.card α : ℝ) * hit v u
  | some _, some _, _ => 0

def lineStep : Option α → Option α → Option α → Option α → ℝ
  | none, z, none, t => if z = t then 1 else 0
  | none, none, some _, none => atom α
  | none, some l, some v, none => hit l v - atom α
  | some _, none, none, none => 1
  | some v, none, none, some l => hit v l - atom α
  | some v, none, some u, none => hit v u
  | _, _, _, _ => 0

omit [DecidableEq α] in
theorem atom_mul_card : atom α * (Fintype.card α : ℝ) = 1 := by
  have h : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  exact inv_mul_cancel₀ h

omit [Fintype α] [Nonempty α] in
theorem hit_mul (x y u : α) : hit x y * hit y u = hit x u * hit y u := by
  by_cases h : y = u
  · subst u
    rfl
  · simp [hit, h]

omit [Nonempty α] in
theorem sum_hit_left (u : α) : ∑ v : α, hit v u = 1 := by
  simp [hit]

omit [Nonempty α] in
theorem sum_hit_right (u : α) : ∑ v : α, hit u v = 1 := by
  simp [hit]

omit [Nonempty α] in
theorem centered_sum (u : α) : ∑ v : α, ((Fintype.card α : ℝ) * hit v u - 1) = 0 := by
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_hit_left]
  simp

theorem line_step_basis (x z y : Option α) (u : α) :
    ∑ t : Option α, lineStep x z y t * lineBasis y t u =
      lineBasis x z u * compatible y u := by
  have hn := atom_mul_card (α := α)
  cases x <;> cases z <;> cases y
  · simp [lineStep, lineBasis, compatible]
  · simp [lineStep, lineBasis, compatible, Fintype.sum_option, ← mul_assoc, hn]
  · rename_i l
    simp [lineStep, lineBasis, compatible]
  · rename_i l v
    simp only [Fintype.sum_option, lineStep, lineBasis, compatible, zero_mul,
      Finset.sum_const_zero, add_zero]
    linear_combination (Fintype.card α : ℝ) * hit_mul l v u - hit v u * hn
  · rename_i v
    simp only [Fintype.sum_option, lineStep, lineBasis, compatible, mul_one, sub_mul,
      Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp [hit, ite_mul]
  · rename_i v v'
    simp only [Fintype.sum_option, lineStep, lineBasis, compatible, zero_mul,
      Finset.sum_const_zero, add_zero]
    linear_combination (Fintype.card α : ℝ) * hit_mul v v' u
  · simp [lineStep, lineBasis, compatible]
  · simp [lineStep, lineBasis, compatible]

theorem line_basis_mean (x z : Option α) :
    atom α * ∑ u : α, lineBasis x z u = (if z = none then 1 else 0) := by
  cases x <;> cases z <;>
    simp [lineBasis, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_hit_right, atom_mul_card]

def propagate {β σ 𝕜 : Type*} [Fintype σ] [AddCommMonoid 𝕜] [Mul 𝕜]
    (K : β → σ → β → σ → 𝕜) (b : σ → 𝕜) : List β → β → σ → 𝕜
  | [], _, z => b z
  | y :: ys, x, z => ∑ t, K x z y t * propagate K b ys y t

theorem line_propagate (xs : List (Option α)) (x z : Option α) :
    propagate lineStep (fun t => if t = none then 1 else 0) xs x z =
      atom α * ∑ u : α, lineBasis x z u * (xs.map (fun y => compatible y u)).prod := by
  induction xs generalizing x z with
  | nil => simpa [propagate] using (line_basis_mean x z).symm
  | cons y ys ih =>
    simp only [propagate, List.map_cons, List.prod_cons]
    simp_rw [ih]
    calc ∑ t : Option α, lineStep x z y t *
           (atom α * ∑ u : α, lineBasis y t u * (ys.map (fun v => compatible v u)).prod) =
           atom α * ∑ t : Option α, ∑ u : α,
             lineStep x z y t * lineBasis y t u * (ys.map (fun v => compatible v u)).prod := by
             rw [Finset.mul_sum]
             apply Finset.sum_congr rfl
             intro t _
             rw [mul_left_comm, Finset.mul_sum]
             congr 1
             apply Finset.sum_congr rfl
             intro u _
             ring
      _ = atom α * ∑ u : α, lineBasis x z u *
            (compatible y u * (ys.map (fun v => compatible v u)).prod) := by
             rw [Finset.sum_comm]
             congr 1
             apply Finset.sum_congr rfl
             intro u _
             rw [← Finset.sum_mul, line_step_basis, mul_assoc]

def activeWeight (x : Option α) : ℝ := if x.isSome then atom α else 1

theorem line_path_average (x : Option α) (xs : List (Option α)) :
    activeWeight x * propagate lineStep (fun t => if t = none then 1 else 0) xs x none =
      atom α * ∑ u : α, ((x :: xs).map (fun y => compatible y u)).prod := by
  rw [line_propagate]
  simp only [List.map_cons, List.prod_cons]
  cases x with
  | none => simp [activeWeight, lineBasis, compatible]
  | some v =>
    apply congrArg (atom α * ·)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    change atom α * ((Fintype.card α : ℝ) * hit v u * _) = hit v u * _
    rw [← mul_assoc, ← mul_assoc, atom_mul_card, one_mul]

theorem average_eq_indicator (xs : List (Option α)) :
    (atom α * ∑ u : α, (xs.map (fun x => compatible x u)).prod) =
      if ∀ x : α, some x ∈ xs → ∀ y, some y ∈ xs → x = y then
        if ∃ x : α, some x ∈ xs then atom α else 1
      else 0 := by
  classical
  have hprod (u : α) : (xs.map (fun x => compatible x u)).prod =
      if ∀ v : α, some v ∈ xs → v = u then 1 else 0 := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.map_cons, List.prod_cons, ih]
      cases x with
      | none => simp [compatible]
      | some v =>
        have h : (∀ w : α, some w ∈ some v :: xs → w = u) ↔
            v = u ∧ ∀ w : α, some w ∈ xs → w = u := by
          constructor
          · intro h
            exact ⟨h v List.mem_cons_self, fun w hw => h w (List.mem_cons_of_mem _ hw)⟩
          · rintro ⟨hv, h⟩ w hw
            obtain he | ht := List.mem_cons.mp hw
            · exact (Option.some.inj he).trans hv
            · exact h w ht
        simp only [h]
        by_cases hv : v = u <;> simp [compatible, hit, hv]
  rw [Finset.sum_congr rfl (fun u _ => hprod u)]
  by_cases hnon : ∃ x : α, some x ∈ xs
  · obtain ⟨x, hx⟩ := hnon
    by_cases hsame : ∀ v : α, some v ∈ xs → v = x
    · have hg : ∀ v : α, some v ∈ xs → ∀ w, some w ∈ xs → v = w :=
        fun v hv w hw => (hsame v hv).trans (hsame w hw).symm
      rw [ite_eq_left hg]
      rw [ite_eq_left (show ∃ v : α, some v ∈ xs from ⟨x, hx⟩)]
      have heq (u : α) : (∀ v : α, some v ∈ xs → v = u) ↔ u = x := by
        constructor
        · intro h
          exact (h x hx).symm
        · rintro rfl
          exact hsame
      simp [heq]
    · have hg : ¬ ∀ v : α, some v ∈ xs → ∀ w, some w ∈ xs → v = w :=
        fun h => hsame (fun v hv => h v hv x hx)
      have hn (u : α) : ¬ ∀ v : α, some v ∈ xs → v = u :=
        fun h => hsame (fun v hv => (h v hv).trans (h x hx).symm)
      rw [ite_eq_right hg]
      simp [hn]
  · have hn (v : α) : some v ∉ xs := fun hv => hnon ⟨v, hv⟩
    have hg : ∀ v : α, some v ∈ xs → ∀ w, some w ∈ xs → v = w :=
      fun v hv => (hn v hv).elim
    rw [ite_eq_left hg, ite_eq_right hnon]
    simp [hn, atom_mul_card]

end LineAverages

theorem propagate_product {ι : Type*} [Fintype ι] [DecidableEq ι] {β σ : ι → Type*}
    [∀ i, Fintype (σ i)] {𝕜 : Type*} [CommSemiring 𝕜]
    (K : (i : ι) → β i → σ i → β i → σ i → 𝕜) (b : (i : ι) → σ i → 𝕜)
    (xs : List ((i : ι) → β i)) (x : (i : ι) → β i) (z : (i : ι) → σ i) :
    propagate (fun x z y t => ∏ i, K i (x i) (z i) (y i) (t i))
      (fun t => ∏ i, b i (t i)) xs x z =
        ∏ i, propagate (K i) (b i) (xs.map (fun y => y i)) (x i) (z i) := by
  induction xs generalizing x z with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.map_cons, propagate]
    simp_rw [ih, ← Finset.prod_mul_distrib]
    exact (Fintype.prod_sum (fun (i : ι) (t : σ i) => K i (x i) (z i) (y i) t *
      propagate (K i) (b i) (ys.map (fun v => v i)) (y i) t)).symm

theorem prime_line_mass (p : ℕ) [Fact p.Prime] :
    atom (Option (ZMod p)) = 1 / ((p : ℝ) + 1) := by
  simp [atom, Fintype.card_option, ZMod.card, one_div]

def primeFlags {ι : Type*} (P : ι → ℕ) (w : Point) (c : ℕ) :
    (i : ι) → Option (Option (ZMod (P i))) := fun i =>
  if P i ∣ c then some (line (P i) w) else none

theorem prime_line_average {n p : ℕ} [Fact p.Prime] (w : Fin n → Point) (c : Fin n → ℕ)
    (hw : ∀ j, Int.gcd (w j).1 (w j).2 = 1) :
    let xs := List.ofFn (fun j => if p ∣ c j then some (line p (w j)) else none)
    atom (Option (ZMod p)) * ∑ u : Option (ZMod p), (xs.map (fun x => compatible x u)).prod =
      if ∀ j k, p ∣ c j → p ∣ c k → (p : ℤ) ∣ det (w j) (w k) then
        if ∃ j, p ∣ c j then 1 / ((p : ℝ) + 1) else 1
      else 0 := by
  classical
  intro xs
  have hmem (v : Option (ZMod p)) : some v ∈ xs ↔ ∃ j, p ∣ c j ∧ line p (w j) = v := by
    rw [show xs = List.ofFn (fun j => if p ∣ c j then some (line p (w j)) else none) from rfl,
      List.mem_ofFn]
    constructor
    · rintro ⟨j, hj⟩
      by_cases h : p ∣ c j
      · exact ⟨j, h, Option.some.inj (by simpa only [ite_eq_left h] using hj)⟩
      · simp [h] at hj
    · rintro ⟨j, h, rfl⟩
      exact ⟨j, ite_eq_left h⟩
  have hsame : (∀ x, some x ∈ xs → ∀ y, some y ∈ xs → x = y) ↔
      ∀ j k, p ∣ c j → p ∣ c k → (p : ℤ) ∣ det (w j) (w k) := by
    constructor
    · intro h j k hj hk
      exact (line_eq_iff (hw j) (hw k)).mp
        (h _ ((hmem _).mpr ⟨j, hj, rfl⟩) _ ((hmem _).mpr ⟨k, hk, rfl⟩))
    · intro h x hx y hy
      obtain ⟨j, hj, rfl⟩ := (hmem x).mp hx
      obtain ⟨k, hk, rfl⟩ := (hmem y).mp hy
      exact (line_eq_iff (hw j) (hw k)).mpr (h j k hj hk)
  have hlive : (∃ x, some x ∈ xs) ↔ ∃ j, p ∣ c j := by
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨j, hj, _⟩ := (hmem x).mp hx
      exact ⟨j, hj⟩
    · rintro ⟨j, hj⟩
      exact ⟨_, (hmem _).mpr ⟨j, hj, rfl⟩⟩
  rw [average_eq_indicator xs]
  simp only [hsame, hlive, prime_line_mass]

theorem determinant_path_transfer {ι : Type*} [Fintype ι] [DecidableEq ι] (P : ι → ℕ)
    [∀ i, Fact (P i).Prime] {n : ℕ} (w : Fin (n + 1) → Point) (c : Fin (n + 1) → ℕ)
    (hw : ∀ j, Int.gcd (w j).1 (w j).2 = 1) :
    let flags := fun j => primeFlags P (w j) (c j)
    (∏ i, activeWeight (flags 0 i)) *
      propagate (fun x z y t => ∏ i, lineStep (x i) (z i) (y i) (t i))
        (fun t => ∏ i, if t i = none then (1 : ℝ) else 0)
        (List.ofFn (fun j : Fin n => flags j.succ)) (flags 0) (fun _ => none) =
      if ∀ i j k, P i ∣ c j → P i ∣ c k → (P i : ℤ) ∣ det (w j) (w k) then
        ∏ i, if ∃ j, P i ∣ c j then (1 : ℝ) / ((P i : ℝ) + 1) else 1
      else 0 := by
  classical
  intro flags
  rw [propagate_product (fun _ => lineStep) (fun _ t => if t = none then 1 else 0),
    ← Finset.prod_mul_distrib]
  have hlocal (i : ι) :
      activeWeight (flags 0 i) *
        propagate lineStep (fun t => if t = none then 1 else 0)
          ((List.ofFn fun j : Fin n => flags j.succ).map (fun y => y i)) (flags 0 i) none =
        if ∀ j k, P i ∣ c j → P i ∣ c k → (P i : ℤ) ∣ det (w j) (w k) then
          if ∃ j, P i ∣ c j then (1 : ℝ) / ((P i : ℝ) + 1) else 1
        else 0 := by
    rw [line_path_average, List.map_ofFn]
    have hxs : flags 0 i :: List.ofFn (fun j : Fin n => flags j.succ i) =
        List.ofFn (fun j : Fin (n + 1) => flags j i) :=
          (List.ofFn_succ (f := fun j : Fin (n + 1) => flags j i)).symm
    simp only [Function.comp_def]
    rw [hxs]
    exact prime_line_average (p := P i) w c hw
  simp_rw [hlocal]
  by_cases h : ∀ i j k, P i ∣ c j → P i ∣ c k → (P i : ℤ) ∣ det (w j) (w k)
  · rw [ite_eq_left h]
    exact Finset.prod_congr rfl fun i _ => ite_eq_left (h i)
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

def members (ε : ℝ) (H c j : ℕ) := c.primeFactors.filter (inIntP ε H j)

theorem prodcard_members {ε : ℝ} {H c m : ℕ} {Jp : Finset ℕ} (hH : 4 ≤ H)
    (hc : IsProdCard ε H Jp m c) :
    Squarefree c ∧ (∀ j ∈ Jp, members ε H c j ∈ (Pj ε H j).powersetCard m) ∧
      c = ∏ j ∈ Jp, ∏ p ∈ members ε H c j, p := by
  classical
  obtain ⟨S, hS, hprod⟩ := hc
  have hm {j p : ℕ} (hj : j ∈ Jp) (hp : p ∈ S j) : inIntP ε H j p :=
    (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (hS j hj)).1 hp)).2
  have hdis : Set.PairwiseDisjoint (Jp : Set ℕ) S := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro p hpi hpj
    exact ADPARAMS_inInt_disjoint hH hij (hm hi hpi).2.2 (hm hj hpj).2.2
  have he : c = ∏ p ∈ Jp.biUnion S, p := by rw [hprod, Finset.prod_biUnion hdis]
  have hpr : ∀ p ∈ Jp.biUnion S, p.Prime := by
    intro p hp
    obtain ⟨j, hj, h⟩ := Finset.mem_biUnion.mp hp
    exact (hm hj h).1
  obtain ⟨hsq, hpf, _⟩ := ADPARAMS_sqfree_prod (Jp.biUnion S) id hpr (Set.injOn_id _)
  simp only [id_eq, Finset.image_id, ← he] at hsq hpf
  have hs (j : ℕ) (hj : j ∈ Jp) : members ε H c j = S j := by
    ext p
    rw [members, Finset.mem_filter, hpf, Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨i, hi, hpi⟩, hp⟩
      have hij : i = j := by
        by_contra hne
        exact ADPARAMS_inInt_disjoint hH hne (hm hi hpi).2.2 hp.2.2
      simpa only [← hij] using hpi
    · intro hp
      exact ⟨⟨j, hj, hp⟩, hm hj hp⟩
  refine ⟨hsq, fun j hj => hs j hj ▸ hS j hj, ?_⟩
  exact hprod.trans (Finset.prod_congr rfl fun j hj => by rw [hs j hj])

theorem active_divisor_count {ε : ℝ} {H c m Y k : ℕ} {Jp : Finset ℕ}
    (hH : 4 ≤ H) (hslots : Jp.card = k) (hc : IsProdCard ε H Jp m c) :
    ((AY ε H Jp Y).filter (fun b => b ∣ c)).card ≤ m ^ k := by
  classical
  obtain ⟨hsq, hmem, _⟩ := prodcard_members hH hc
  let B := (AY ε H Jp Y).filter (fun b => b ∣ c)
  let f (b : ℕ) : ℕ → ℕ := if hb : IsActiveProd ε H Jp b then hb.choose else fun _ => 1
  have hf (b : ℕ) (hb : b ∈ B) :
      (∀ j ∈ Jp, inIntP ε H j (f b j)) ∧ b = ∏ j ∈ Jp, f b j := by
    have ha : IsActiveProd ε H Jp b := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
    simpa only [f, dite_eq_left ha] using ha.choose_spec
  let g (b : ℕ) (j : ℕ) (_ : j ∈ Jp) := f b j
  have hmap : Set.MapsTo g (B : Set ℕ) (Jp.pi (fun j => members ε H c j) : Set _) := by
    intro b hb
    refine Finset.mem_pi.mpr fun j hj => ?_
    have h := (hf b hb).1 j hj
    have hbc : b ∣ c := (Finset.mem_filter.mp hb).2
    have hp : f b j ∣ b := by
      calc f b j ∣ ∏ j ∈ Jp, f b j := Finset.dvd_prod_of_mem (f b) hj
        _ = b := (hf b hb).2.symm
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨h.1, hp.trans hbc, hsq.ne_zero⟩, h⟩
  have hi : Set.InjOn g (B : Set ℕ) := by
    intro b hb b' hb' he
    exact ((hf b hb).2.trans (Finset.prod_congr rfl
      (fun j hj => congrFun (congrFun he j) hj))).trans (hf b' hb').2.symm
  have h := Finset.card_le_card_of_injOn g hmap hi
  rw [Finset.card_pi] at h
  calc B.card ≤ ∏ j ∈ Jp, (members ε H c j).card := h
    _ = ∏ _j ∈ Jp, m := Finset.prod_congr rfl fun j hj =>
      (Finset.mem_powersetCard.mp (hmem j hj)).2
    _ = m ^ k := by rw [Finset.prod_const, hslots]

def nu (ε : ℝ) (H j p : ℕ) : ℝ := (1 / ((p : ℝ) + 1)) / Vj ε H j

theorem birth_mass_le_one (ε : ℝ) (H j : ℕ) : ∑ p ∈ Pj ε H j, nu ε H j p ≤ 1 := by
  have hV : 0 ≤ Vj ε H j := Finset.sum_nonneg fun _ _ => by positivity
  calc ∑ p ∈ Pj ε H j, nu ε H j p ≤ ∑ p ∈ Pj ε H j, (1 / (p : ℝ)) / Vj ε H j := by
         refine Finset.sum_le_sum fun p hp => div_le_div_of_nonneg_right ?_ hV
         have hpr : p.Prime := (Finset.mem_filter.mp hp).2.1
         exact one_div_le_one_div_of_le (by exact_mod_cast hpr.pos) (by linarith)
    _ = Vj ε H j / Vj ε H j := (Finset.sum_div ..).symm
    _ ≤ 1 := by by_cases h : Vj ε H j = 0 <;> simp [h]

theorem birth_atom_bound {ε : ℝ} {H j p : ℕ} (hv : 1 / 30 ≤ Vj ε H j)
    (hp : p ∈ Pj ε H j) : nu ε H j p ≤ 30 * Real.exp (-(2 ^ j * LL H ^ (ε / 8))) := by
  have he := (Finset.mem_filter.mp hp).2.2.2.1
  have hepos : 0 < Real.exp ((2 : ℝ) ^ j * LL H ^ (ε / 8)) := Real.exp_pos _
  have hvpos : 0 < Vj ε H j := by linarith
  unfold nu
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hvpos]
  calc 1 / ((p : ℝ) + 1) ≤ 1 / Real.exp ((2 : ℝ) ^ j * LL H ^ (ε / 8)) :=
          one_div_le_one_div_of_le hepos (by linarith)
    _ ≤ 30 / Real.exp ((2 : ℝ) ^ j * LL H ^ (ε / 8)) * Vj ε H j := by
          rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hepos]
          linarith

private lemma major_arc_measurable_and_vol (Q : ℕ) (δ : ℝ) (hδ : 0 ≤ δ) :
    let M_arc : Set ℝ :=
      {θ : ℝ | 0 ≤ θ ∧ θ ≤ 1 ∧
        ∃ q ∈ Finset.Icc 1 Q, ∃ j ∈ Finset.Icc (-(q : ℤ)) (2 * (q : ℤ)),
          Int.gcd j q = 1 ∧ |θ - (j : ℝ) / (q : ℝ)| ≤ δ}
    MeasurableSet M_arc ∧
      M_arc ⊆ Set.Icc (0 : ℝ) 1 ∧
      MeasureTheory.volume M_arc ≤ ENNReal.ofReal ((Q : ℝ) * (3 * (Q : ℝ) + 1) * (2 * δ)) := by
  intro M_arc
  have hsub : M_arc ⊆ Set.Icc (0 : ℝ) 1 := fun θ hθ => ⟨hθ.1, hθ.2.1⟩
  let cell := fun (q : ℕ) (j : ℤ) =>
    Set.Icc ((j : ℝ) / (q : ℝ) - δ) ((j : ℝ) / (q : ℝ) + δ)
  have hEq : M_arc = Set.Icc (0 : ℝ) 1 ∩
      ⋃ q ∈ (Finset.Icc 1 Q : Set ℕ),
        ⋃ j ∈ ((Finset.Icc (-(q : ℤ)) (2 * (q : ℤ))).filter (fun j => Int.gcd j q = 1) : Set ℤ),
          cell q j := by
    ext θ
    simp only [M_arc, cell, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Icc, Set.mem_iUnion,
      Finset.mem_coe, Finset.mem_filter, abs_sub_le_iff]
    constructor
    · rintro ⟨h0, h1, q, hq, j, hj, hgcd, hle1, hle2⟩
      exact ⟨⟨h0, h1⟩, q, hq, j, ⟨hj, hgcd⟩, by linarith, by linarith⟩
    · rintro ⟨⟨h0, h1⟩, q, hq, j, ⟨hj, hgcd⟩, hle1, hle2⟩
      exact ⟨h0, h1, q, hq, j, hj, hgcd, by linarith, by linarith⟩
  have hmeas : MeasurableSet M_arc := by
    rw [hEq]
    refine measurableSet_Icc.inter ?_
    refine MeasurableSet.biUnion (Finset.countable_toSet (Finset.Icc 1 Q)) fun q _ => ?_
    refine MeasurableSet.biUnion
      (Finset.countable_toSet ((Finset.Icc (-(q : ℤ)) (2 * (q : ℤ))).filter (fun j => Int.gcd j q = 1)))
      fun j _ => measurableSet_Icc
  have hvol : MeasureTheory.volume M_arc ≤ ENNReal.ofReal ((Q : ℝ) * (3 * (Q : ℝ) + 1) * (2 * δ)) := by
    rw [hEq]
    calc
      MeasureTheory.volume (Set.Icc (0 : ℝ) 1 ∩
          ⋃ q ∈ (Finset.Icc 1 Q : Set ℕ),
            ⋃ j ∈ ((Finset.Icc (-(q : ℤ)) (2 * (q : ℤ))).filter (fun j => Int.gcd j q = 1) : Set ℤ),
              cell q j)
          ≤ MeasureTheory.volume
              (⋃ q ∈ (Finset.Icc 1 Q : Set ℕ),
                ⋃ j ∈ ((Finset.Icc (-(q : ℤ)) (2 * (q : ℤ))).filter (fun j => Int.gcd j q = 1) : Set ℤ),
                  cell q j) :=
            MeasureTheory.measure_mono Set.inter_subset_right
      _ ≤ ∑ q ∈ Finset.Icc 1 Q,
            MeasureTheory.volume
              (⋃ j ∈ ((Finset.Icc (-(q : ℤ)) (2 * (q : ℤ))).filter (fun j => Int.gcd j q = 1) : Set ℤ),
                cell q j) := MeasureTheory.measure_biUnion_finset_le _ _
      _ ≤ ∑ q ∈ Finset.Icc 1 Q,
            ∑ j ∈ (Finset.Icc (-(q : ℤ)) (2 * (q : ℤ))).filter (fun j => Int.gcd j q = 1),
              MeasureTheory.volume (cell q j) :=
            Finset.sum_le_sum fun q _ => MeasureTheory.measure_biUnion_finset_le _ _
      _ = ∑ q ∈ Finset.Icc 1 Q,
            ∑ _j ∈ (Finset.Icc (-(q : ℤ)) (2 * (q : ℤ))).filter (fun j => Int.gcd j q = 1),
              ENNReal.ofReal (2 * δ) := by
            refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun j _ => ?_
            simp only [cell, Real.volume_Icc]
            congr 1; ring
      _ ≤ ∑ _q ∈ Finset.Icc 1 Q, ENNReal.ofReal ((3 * (Q : ℝ) + 1) * (2 * δ)) := by
            refine Finset.sum_le_sum fun q hq => ?_
            rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
            refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (by linarith))
            have hcard : ((Finset.Icc (-(q : ℤ)) (2 * (q : ℤ))).filter (fun j => Int.gcd j q = 1)).card ≤
                3 * Q + 1 := by
              calc
                ((Finset.Icc (-(q : ℤ)) (2 * (q : ℤ))).filter (fun j => Int.gcd j q = 1)).card
                    ≤ (Finset.Icc (-(q : ℤ)) (2 * (q : ℤ))).card := Finset.card_filter_le _ _
                _ = (2 * (q : ℤ) + 1 - -(q : ℤ)).toNat := Int.card_Icc _ _
                _ = 3 * q + 1 := by omega
                _ ≤ 3 * Q + 1 := by have := (Finset.mem_Icc.mp hq).2; omega
            exact_mod_cast hcard
      _ = ENNReal.ofReal ((Q : ℝ) * (3 * (Q : ℝ) + 1) * (2 * δ)) := by
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, show Q + 1 - 1 = Q by omega,
              ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
            congr 1; ring
  exact ⟨hmeas, hsub, hvol⟩

open MeasureTheory in
def majorKernel (ψ : ℝ → ℝ) (P : ℝ) (Y : ℕ) (u : ℤ) (a b : ℕ) : ℂ :=
  (ψ ((u : ℝ) / Y) : ℂ) * ∫ θ in Marc P Y, eZ θ (u - (b : ℤ) + a)

def rawKernel (ψ : ℝ → ℝ) (Y : ℕ) (u : ℤ) (a b : ℕ) : ℂ :=
  if u = (b : ℤ) - a then (ψ ((u : ℝ) / Y) : ℂ) else 0

theorem kernel_split (ψ : ℝ → ℝ) (P : ℝ) (Y : ℕ) (u : ℤ) (a b : ℕ) :
    Hrel ψ P Y u a b = rawKernel ψ Y u a b - majorKernel ψ P Y u a b := by
  have hsub : Marc P Y ⊆ Set.Icc (0 : ℝ) 1 := fun _ h => ⟨h.1, h.2.1⟩
  rw [Hrel_eq, marc, MeasureTheory.setIntegral_sdiff (DIRICHLET_Marc_measurable _ _)
    (PARSEVAL_A_integrable _) hsub, PARSEVAL_A_orth, majorKernel, rawKernel, mul_sub]
  have he : u - (b : ℤ) + a = 0 ↔ u = (b : ℤ) - a := by omega
  by_cases h : u = (b : ℤ) - a <;> simp [he, h]

theorem major_kernel_bound {ψ : ℝ → ℝ} (hψ : ∀ u, 0 ≤ ψ u ∧ ψ u ≤ 1)
    {P : ℝ} (hP : 1 ≤ P) {Y : ℕ} (hY : 1 ≤ Y) (u : ℤ) (a b : ℕ) :
    ‖majorKernel ψ P Y u a b‖ ≤ 16 * P ^ 3 / Y := by
  have hp : 0 ≤ P := by linarith
  have hy : 0 < (Y : ℝ) := by exact_mod_cast hY
  let V := (⌊P⌋₊ : ℝ) * (3 * (⌊P⌋₊ : ℝ) + 1) * (2 * (2 * P / Y))
  have hv : 0 ≤ V := by dsimp only [V]; positivity
  have hvol : MeasureTheory.volume (Marc P Y) ≤ ENNReal.ofReal V :=
    (major_arc_measurable_and_vol ⌊P⌋₊ (2 * P / Y) (by positivity)).2.2
  let : MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict (Marc P Y)) := by
    constructor
    rw [MeasureTheory.Measure.restrict_apply_univ]
    exact hvol.trans_lt ENNReal.ofReal_lt_top
  have hnorm := MeasureTheory.norm_integral_le_of_norm_le_const
    (μ := MeasureTheory.volume.restrict (Marc P Y)) (C := (1 : ℝ))
    (MeasureTheory.ae_of_all _ fun θ => (FOURIER_OP_norm_eZ θ (u - (b : ℤ) + a)).le)
  rw [one_mul, MeasureTheory.Measure.real_def, MeasureTheory.Measure.restrict_apply_univ] at hnorm
  have hv' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol
  rw [ENNReal.toReal_ofReal hv] at hv'
  have hsize : V ≤ 16 * P ^ 3 / Y := by
    have hf := Nat.floor_le hp
    have h₁ : 3 * (⌊P⌋₊ : ℝ) + 1 ≤ 4 * P := by linarith
    calc V ≤ P * (4 * P) * (2 * (2 * P / Y)) := by dsimp [V]; gcongr
      _ = _ := by ring
  rw [majorKernel, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hψ _).1]
  calc ψ ((u : ℝ) / Y) * _ ≤ 1 * V :=
         mul_le_mul (hψ _).2 (hnorm.trans hv') (norm_nonneg _) zero_le_one
    _ ≤ _ := by simpa only [one_mul] using hsize

theorem det_fiber_card {r s : ℝ} {w : Point} {j : ℤ} (hs : 0 < s)
    (hw : Int.gcd w.1 w.2 = 1) (hws : s * tau r w ∈ Set.Icc (1 : ℝ) 16)
    (S : Finset Point) (hS : ∀ z ∈ S, s * tau r z ∈ Set.Icc (1 : ℝ) 16 ∧ det w z = j) :
    S.card ≤ 33 := by
  classical
  obtain he | ⟨x, hx⟩ := S.eq_empty_or_nonempty
  · simp [he]
  let f (z : Point) := coord w z - coord w x
  have hmap : Set.MapsTo f (S : Set Point) (Finset.Icc (-16 : ℤ) 16 : Set ℤ) := by
    intro z hz
    obtain ⟨h₁, he₁⟩ := hS z hz
    obtain ⟨h₂, he₂⟩ := hS x hx
    have ht₁ := tau_ratio hw hs hws.1 hws.2 h₁.1 h₁.2
    have ht₂ := tau_ratio hw hs hws.1 hws.2 h₂.1 h₂.2
    rw [he₁] at ht₁
    rw [he₂] at ht₂
    apply Finset.mem_Icc.mpr
    dsimp only [f]
    constructor
    · exact_mod_cast (show -(16 : ℝ) ≤ (coord w z : ℝ) - coord w x by linarith [ht₁.1, ht₂.2])
    · exact_mod_cast (show (coord w z : ℝ) - coord w x ≤ 16 by linarith [ht₁.2, ht₂.1])
  have hinj : Set.InjOn f (S : Set Point) := by
    intro z hz y hy he
    exact coord_injective hw (sub_left_inj.mp he) ((hS z hz).2.trans (hS y hy).2.symm)
  exact (Finset.card_le_card_of_injOn f hmap hinj).trans (by norm_num [Int.card_Icc])

theorem raw_target_fiber_card {p c Tf : ℕ} [Fact p.Prime]
    {w : Point} {s r lam : ℝ} (hs : 0 < s) (hw : Int.gcd w.1 w.2 = 1)
    (hws : s * tau r w ∈ Set.Icc (1 : ℝ) 16) (hpc : ¬ p ∣ c)
    (hp : Real.exp lam < p) (hp16 : 16 ≤ p) (S : Finset (Point × ℕ))
    (d Z : Point × ℕ → ℕ)
    (ht : ∀ u ∈ S, s * tau r u.1 ∈ Set.Icc (1 : ℝ) 16 ∧
      u.2 = p * (d u * Z u * Tf) ∧ det w u.1 = (u.2 : ℤ) - c)
    (hline : ∀ u ∈ S, ∀ v ∈ S, (p : ℤ) ∣ det u.1 v.1)
    (hsep : ∀ u ∈ S, ∀ v ∈ S, d u * Z u ≠ d v * Z v →
      100 * Real.exp (-lam) ≤ distInt ((((d u * Z u : ℕ) : ℤ) - ((d v * Z v : ℕ) : ℤ)) *
        (Tf : ℝ) * rrel r w)) : S.card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro u hu v hv
  obtain ⟨h₁, hc₁, hj₁⟩ := ht u hu
  obtain ⟨h₂, hc₂, hj₂⟩ := ht v hv
  have hr₁ : det w u.1 = (p : ℤ) * (d u * Z u * Tf : ℕ) - c := by rw [hj₁, hc₁, Nat.cast_mul]
  have hr₂ : det w v.1 = (p : ℤ) * (d v * Z v * Tf : ℕ) - c := by rw [hj₂, hc₂, Nat.cast_mul]
  have he := raw_unique_product hs hw hws h₁ h₂ hpc hp hr₁ hr₂ (hline u hu v hv) (hsep u hu v hv)
  have hc : u.2 = v.2 := by rw [hc₁, hc₂, he]
  have hj : det w u.1 = det w v.1 := by rw [hj₁, hj₂, hc]
  have hd := raw_coord_dvd hw hpc hr₁ hr₂ (hline u hu v hv)
  have hx := tau_ratio hw hs hws.1 hws.2 h₁.1 h₁.2
  have hy := tau_ratio hw hs hws.1 hws.2 h₂.1 h₂.2
  rw [hj] at hx
  have habs : |coord w u.1 - coord w v.1| < 16 := by
    rw [abs_lt]
    constructor
    · exact_mod_cast (show -(16 : ℝ) < (coord w u.1 : ℝ) - coord w v.1 by linarith [hx.1, hy.2])
    · exact_mod_cast (show (coord w u.1 : ℝ) - coord w v.1 < 16 by linarith [hx.2, hy.1])
  have hdiff := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by
    rw [← Int.ofNat_lt, Int.natCast_natAbs, Int.natCast_natAbs, abs_of_nonneg (Int.natCast_nonneg p)]
    exact habs.trans_le (by exact_mod_cast hp16))
  exact Prod.ext (coord_injective hw (sub_eq_zero.mp hdiff) hj) hc

section LineWeights

variable {α : Type*} [Fintype α] [DecidableEq α]

def lineMass (x z : Option α) : ℝ := if x.isSome || z.isSome then atom α else 1

theorem line_balance (x z y t : Option α) :
    lineMass x z * lineStep x z y t = lineMass y t * lineStep y t x z := by
  cases x <;> cases z <;> cases y <;> cases t <;>
    simp [lineMass, lineStep, hit, eq_comm]

theorem centered_abs_sum (v : α) :
    ∑ l : α, |hit v l - atom α| ≤ 2 := by
  let : Nonempty α := ⟨v⟩
  have ha : 0 ≤ atom α := by unfold atom; positivity
  calc ∑ l : α, |hit v l - atom α| ≤ ∑ l : α, (hit v l + atom α) := by
         refine Finset.sum_le_sum fun l _ => ?_
         have hh : 0 ≤ hit v l := by unfold hit; split <;> norm_num
         simpa only [abs_of_nonneg hh, abs_of_nonneg ha] using abs_sub (hit v l) (atom α)
    _ = 2 := by
         rw [Finset.sum_add_distrib, sum_hit_right, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
           mul_comm, atom_mul_card]
         norm_num

theorem centered_abs_le (v l : α) :
    |hit v l - atom α| ≤ 1 := by
  let : Nonempty α := ⟨v⟩
  have hpos : (1 : ℝ) ≤ Fintype.card α := by exact_mod_cast Fintype.card_pos
  have ha : 0 ≤ atom α := by unfold atom; positivity
  have ha' : atom α ≤ 1 := by
    unfold atom
    exact inv_le_one_of_one_le₀ hpos
  have hh : 0 ≤ hit v l ∧ hit v l ≤ 1 := by unfold hit; split <;> norm_num
  rw [abs_le]
  constructor <;> linarith [hh.1, hh.2]

end LineWeights

open Classical in
private lemma prodCard_sum_inv_le {H k m N : ℕ} {ε : ℝ} (hH : 4 ≤ H)
    {Jp : Finset ℕ} (hJp_card : Jp.card = k) :
    let L := Real.log (H : ℝ)
    let inInt := fun j p : ℕ =>
      p.Prime ∧ ¬ p ∣ H ∧
        Real.exp ((2 : ℝ) ^ j * L ^ (ε / 8)) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8)))
    let P_j := fun j : ℕ => (Finset.Icc 1 H).filter (inInt j)
    let V_j := fun j : ℕ => ∑ p ∈ P_j j, (1 : ℝ) / (p : ℝ)
    let V := ∏ j ∈ Jp, V_j j
    let isProdCard := fun (c : ℕ) =>
      ∃ S : ℕ → Finset ℕ, (∀ j ∈ Jp, S j ∈ (P_j j).powersetCard m) ∧
        c = ∏ j ∈ Jp, ∏ p ∈ S j, p
    ((Nat.factorial m : ℝ) ^ k) *
        ∑ c ∈ (Finset.Icc 1 N).filter isProdCard, (1 : ℝ) / (c : ℝ) ≤ V ^ m := by
  intro L inInt P_j V_j V isProdCard
  have hsingle : ∀ j ∈ Jp,
      (Nat.factorial m : ℝ) *
        ∑ S ∈ (P_j j).powersetCard m, (1 : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ) ≤ (V_j j) ^ m := by
    intro j _
    have hgen : ∀ (n : ℕ) (A : Finset ℕ) (f : ℕ → ℝ), (∀ x ∈ A, 0 ≤ f x) →
        (Nat.factorial n : ℝ) * ∑ S ∈ A.powersetCard n, ∏ x ∈ S, f x ≤ (∑ x ∈ A, f x) ^ n := by
      intro n
      induction n with
      | zero =>
        intro A f _
        simp [Finset.powersetCard_zero]
      | succ r ih =>
        intro A f hf
        have hstep :
            ((r + 1 : ℕ) : ℝ) * ∑ S ∈ A.powersetCard (r + 1), ∏ x ∈ S, f x ≤
              (∑ x ∈ A, f x) * ∑ T ∈ A.powersetCard r, ∏ x ∈ T, f x := by
          have h1 : ((r + 1 : ℕ) : ℝ) * ∑ S ∈ A.powersetCard (r + 1), ∏ x ∈ S, f x =
              ∑ S ∈ A.powersetCard (r + 1), ∑ x ∈ S, ∏ y ∈ S, f y := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun S hS => ?_
            rw [Finset.sum_const, nsmul_eq_mul, (Finset.mem_powersetCard.mp hS).2]
          rw [h1]
          have h2 : ∑ S ∈ A.powersetCard (r + 1), ∑ x ∈ S, ∏ y ∈ S, f y =
              ∑ S ∈ A.powersetCard (r + 1), ∑ x ∈ S, f x * ∏ y ∈ S.erase x, f y := by
            refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun x hx => ?_
            rw [Finset.mul_prod_erase S f hx]
          rw [h2]
          let dom := (A.powersetCard (r + 1)).sigma (fun S => S)
          have hsigma : ∑ S ∈ A.powersetCard (r + 1), ∑ x ∈ S, f x * ∏ y ∈ S.erase x, f y =
              ∑ u ∈ dom, f u.2 * ∏ y ∈ u.1.erase u.2, f y :=
            (Finset.sum_sigma (A.powersetCard (r + 1)) (fun S => S)
              (fun u => f u.2 * ∏ y ∈ u.1.erase u.2, f y)).symm
          rw [hsigma]
          have hprod : (∑ x ∈ A, f x) * ∑ T ∈ A.powersetCard r, ∏ y ∈ T, f y =
              ∑ p ∈ A ×ˢ A.powersetCard r, f p.1 * ∏ y ∈ p.2, f y := by
            rw [Finset.sum_product, Finset.sum_mul]
            exact Finset.sum_congr rfl fun x _ => Finset.mul_sum _ _ _
          rw [hprod]
          let g : (Σ _ : Finset ℕ, ℕ) → ℕ × Finset ℕ := fun u => (u.2, u.1.erase u.2)
          have hinj : Set.InjOn g (dom : Set _) := by
            intro u₁ hu₁ u₂ hu₂ heq
            rcases Finset.mem_sigma.mp hu₁ with ⟨_, hx1⟩
            rcases Finset.mem_sigma.mp hu₂ with ⟨_, hx2⟩
            have hfst : u₁.2 = u₂.2 := congrArg Prod.fst heq
            have hsnd : u₁.1.erase u₁.2 = u₂.1.erase u₂.2 := congrArg Prod.snd heq
            have hS : u₁.1 = u₂.1 := by
              calc u₁.1 = insert u₁.2 (u₁.1.erase u₁.2) := (Finset.insert_erase hx1).symm
                _ = insert u₂.2 (u₂.1.erase u₂.2) := by rw [hsnd, hfst]
                _ = u₂.1 := Finset.insert_erase hx2
            cases u₁; cases u₂; simp only at hS hfst; subst hS; subst hfst; rfl
          have hsub : dom.image g ⊆ A ×ˢ A.powersetCard r := by
            intro p hp
            rcases Finset.mem_image.mp hp with ⟨u, hu, rfl⟩
            rcases Finset.mem_sigma.mp hu with ⟨hS, hxS⟩
            rcases Finset.mem_powersetCard.mp hS with ⟨hSA, hScard⟩
            refine Finset.mem_product.mpr ⟨hSA hxS, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩⟩
            · exact Finset.Subset.trans (Finset.erase_subset _ _) hSA
            · rw [Finset.card_erase_of_mem hxS, hScard]; omega
          calc
            ∑ u ∈ dom, f u.2 * ∏ y ∈ u.1.erase u.2, f y
                = ∑ p ∈ dom.image g, f p.1 * ∏ y ∈ p.2, f y :=
                  (Finset.sum_image (f := fun p : ℕ × Finset ℕ => f p.1 * ∏ y ∈ p.2, f y) hinj).symm
            _ ≤ ∑ p ∈ A ×ˢ A.powersetCard r, f p.1 * ∏ y ∈ p.2, f y :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => by
                    rcases Finset.mem_product.mp hp with ⟨hxA, hT⟩
                    exact mul_nonneg (hf p.1 hxA)
                      (Finset.prod_nonneg fun y hy => hf y ((Finset.mem_powersetCard.mp hT).1 hy))
        rw [Nat.factorial_succ, Nat.cast_mul, mul_assoc]
        calc
          ((r + 1 : ℕ) : ℝ) * ((Nat.factorial r : ℝ) * ∑ S ∈ A.powersetCard (r + 1), ∏ x ∈ S, f x)
              = (Nat.factorial r : ℝ) * (((r + 1 : ℕ) : ℝ) * ∑ S ∈ A.powersetCard (r + 1), ∏ x ∈ S, f x) := by ring
          _ ≤ (Nat.factorial r : ℝ) * ((∑ x ∈ A, f x) * ∑ T ∈ A.powersetCard r, ∏ x ∈ T, f x) :=
                mul_le_mul_of_nonneg_left hstep (by positivity)
          _ = (∑ x ∈ A, f x) * ((Nat.factorial r : ℝ) * ∑ T ∈ A.powersetCard r, ∏ x ∈ T, f x) := by ring
          _ ≤ (∑ x ∈ A, f x) * (∑ x ∈ A, f x) ^ r :=
                mul_le_mul_of_nonneg_left (ih A f hf) (Finset.sum_nonneg hf)
          _ = (∑ x ∈ A, f x) ^ (r + 1) := by rw [pow_succ']
    have hres := hgen m (P_j j) (fun p => (1 : ℝ) / (p : ℝ)) (fun _ _ => by positivity)
    convert hres using 2
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Nat.cast_prod, one_div, ← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun p _ => (one_div (p : ℝ)).symm
  let piSet := Jp.pi (fun j => (P_j j).powersetCard m)
  have hsum_c :
      ∑ c ∈ (Finset.Icc 1 N).filter isProdCard, (1 : ℝ) / (c : ℝ) ≤
        ∏ j ∈ Jp, ∑ T ∈ (P_j j).powersetCard m, (1 : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ) := by
    let toPi : ℕ → (j : ℕ) → j ∈ Jp → Finset ℕ :=
      fun c j _ => c.primeFactors.filter (inInt j)
    have hprod_eq : ∀ c ∈ (Finset.Icc 1 N).filter isProdCard,
        toPi c ∈ piSet ∧ c = ∏ j ∈ Jp.attach, ∏ p ∈ toPi c j.1 j.2, p := by
      intro c hc
      obtain ⟨_, hmem, he⟩ := prodcard_members (ε := ε) (Jp := Jp) hH (Finset.mem_filter.mp hc).2
      refine ⟨Finset.mem_pi.mpr hmem, he.trans ?_⟩
      exact (Finset.prod_attach Jp (fun j => ∏ p ∈ members ε H c j, p)).symm
    let valPi : ((j : ℕ) → j ∈ Jp → Finset ℕ) → ℝ :=
      fun S => ∏ j ∈ Jp.attach, (1 : ℝ) / ((∏ p ∈ S j.1 j.2, p : ℕ) : ℝ)
    have hsum_pi :
        ∑ S ∈ piSet, valPi S =
          ∏ j ∈ Jp, ∑ T ∈ (P_j j).powersetCard m, (1 : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ) := by
      simp only [valPi, piSet, Finset.prod_sum]
    have hinj : Set.InjOn toPi (((Finset.Icc 1 N).filter isProdCard : Finset ℕ) : Set ℕ) := by
      intro c₁ hc₁ c₂ hc₂ heq
      rw [(hprod_eq c₁ hc₁).2, (hprod_eq c₂ hc₂).2, heq]
    have hsub_pi : ((Finset.Icc 1 N).filter isProdCard).image toPi ⊆ piSet := by
      intro S hS
      rcases Finset.mem_image.mp hS with ⟨c, hc, rfl⟩
      exact (hprod_eq c hc).1
    calc
      ∑ c ∈ (Finset.Icc 1 N).filter isProdCard, (1 : ℝ) / (c : ℝ)
          = ∑ c ∈ (Finset.Icc 1 N).filter isProdCard, valPi (toPi c) := by
            refine Finset.sum_congr rfl fun c hc => ?_
            have heq := (hprod_eq c hc).2
            conv_lhs => rw [heq]
            simp only [valPi, Nat.cast_prod, one_div, ← Finset.prod_inv_distrib]
      _ = ∑ S ∈ ((Finset.Icc 1 N).filter isProdCard).image toPi, valPi S :=
            (Finset.sum_image (f := valPi) hinj).symm
      _ ≤ ∑ S ∈ piSet, valPi S :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_pi fun _ _ _ =>
              Finset.prod_nonneg fun _ _ => by positivity
      _ = ∏ j ∈ Jp, ∑ T ∈ (P_j j).powersetCard m, (1 : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ) := hsum_pi
  calc
    ((Nat.factorial m : ℝ) ^ k) *
        ∑ c ∈ (Finset.Icc 1 N).filter isProdCard, (1 : ℝ) / (c : ℝ)
        ≤ ((Nat.factorial m : ℝ) ^ k) *
            ∏ j ∈ Jp, ∑ T ∈ (P_j j).powersetCard m, (1 : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hsum_c (by positivity)
    _ = ∏ j ∈ Jp, ((Nat.factorial m : ℝ) *
          ∑ T ∈ (P_j j).powersetCard m, (1 : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, hJp_card]
    _ ≤ ∏ j ∈ Jp, (V_j j) ^ m :=
          Finset.prod_le_prod₀ (fun _ _ => by positivity) hsingle
    _ = V ^ m := by rw [Finset.prod_pow]

open Classical in
theorem initial_mass_le_one {H k m N : ℕ} {ε : ℝ} {Jp : Finset ℕ}
    (hH : 4 ≤ H) (hk : Jp.card = k) (hv : 0 < VV ε H Jp) :
    ∑ c ∈ (Finset.Icc 1 N).filter (IsProdCard ε H Jp m),
      ((m.factorial : ℝ) ^ k / (VV ε H Jp) ^ m) *
        ∏ p ∈ c.primeFactors, (1 : ℝ) / ((p : ℝ) + 1) ≤ 1 := by
  classical
  have h := prodCard_sum_inv_le (H := H) (ε := ε) (m := m) (N := N) hH hk
  change (m.factorial : ℝ) ^ k *
    ∑ c ∈ (Finset.Icc 1 N).filter (IsProdCard ε H Jp m), (1 : ℝ) / c ≤ (VV ε H Jp) ^ m at h
  have hpoint {c : ℕ} (hc : IsProdCard ε H Jp m c) :
      ∏ p ∈ c.primeFactors, (1 : ℝ) / ((p : ℝ) + 1) ≤ (1 : ℝ) / c := by
    have hs := (prodcard_members hH hc).1
    calc ∏ p ∈ c.primeFactors, (1 : ℝ) / ((p : ℝ) + 1)
           ≤ ∏ p ∈ c.primeFactors, (1 : ℝ) / p := by
             refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun p hp => ?_
             exact one_div_le_one_div_of_le (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos)
               (by linarith)
      _ = (1 : ℝ) / c := by
        simp only [one_div, Finset.prod_inv_distrib]
        apply congrArg (fun x : ℝ => x⁻¹)
        exact (Nat.cast_prod (R := ℝ) id c.primeFactors).symm.trans
          (congrArg (fun n : ℕ => (n : ℝ)) (Nat.prod_primeFactors_of_squarefree hs))
  rw [← Finset.mul_sum, div_mul_eq_mul_div, div_le_one (pow_pos hv _)]
  exact (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun _ hc => hpoint (Finset.mem_filter.mp hc).2) (by positivity)).trans h

abbrev Vertex := Point × ℕ

def pathPrimes {n : ℕ} (γ : Fin n → Vertex) : Finset ℕ :=
  Finset.univ.biUnion (fun j => (γ j).2.primeFactors)

def agreeLines {n : ℕ} (γ : Fin n → Vertex) : Prop :=
  ∀ p ∈ pathPrimes γ, ∀ j k, p ∣ (γ j).2 → p ∣ (γ k).2 → (p : ℤ) ∣ det (γ j).1 (γ k).1

def liftDensity {ι : Type*} [Fintype ι] [DecidableEq ι] (P : ι → ℕ)
    [∀ i, Fact (P i).Prime] {n : ℕ} (γ : Fin (n + 1) → Vertex) : ℝ :=
  let flags := fun j => primeFlags P (γ j).1 (γ j).2
  (∏ i, activeWeight (flags 0 i)) *
    propagate (fun x z y t => ∏ i, lineStep (x i) (z i) (y i) (t i))
      (fun t => ∏ i, if t i = none then (1 : ℝ) else 0)
      (List.ofFn (fun j : Fin n => flags j.succ)) (flags 0) (fun _ => none)

open Classical in
/-- Averaging over one line per prime enforces all determinant conditions on its active
vertices, including vertices belonging to different active runs. -/
theorem path_density_eq_frozen {ι : Type*} [Fintype ι] [DecidableEq ι] (P : ι → ℕ)
    [∀ i, Fact (P i).Prime] (hi : Function.Injective P) {n : ℕ} (γ : Fin (n + 1) → Vertex)
    (hw : ∀ j, Int.gcd (γ j).1.1 (γ j).1.2 = 1) (hc : ∀ j, (γ j).2 ≠ 0)
    (hcover : ∀ p ∈ pathPrimes γ, ∃ i, P i = p) :
    liftDensity P γ = if agreeLines γ then
      ∏ p ∈ pathPrimes γ, (1 : ℝ) / ((p : ℝ) + 1) else 0 := by
  classical
  unfold liftDensity
  rw [determinant_path_transfer P (fun j => (γ j).1) (fun j => (γ j).2) hw]
  let T := Finset.univ.filter (fun i => ∃ j, P i ∣ (γ j).2)
  have hmem (i : ι) (j : Fin (n + 1)) (h : P i ∣ (γ j).2) : P i ∈ pathPrimes γ :=
    Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Nat.mem_primeFactors.mpr
      ⟨Fact.out, h, hc j⟩⟩
  have himg : T.image P = pathPrimes γ := by
    ext p
    constructor
    · intro hp
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hi).2
      exact hmem i j hj
    · intro hp
      obtain ⟨i, rfl⟩ := hcover p hp
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hp
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, j, Nat.dvd_of_mem_primeFactors hj⟩, rfl⟩
  have he : (∀ i j k, P i ∣ (γ j).2 → P i ∣ (γ k).2 → (P i : ℤ) ∣ det (γ j).1 (γ k).1) ↔
      agreeLines γ := by
    constructor
    · intro h p hp j k hj hk
      obtain ⟨i, rfl⟩ := hcover p hp
      exact h i j k hj hk
    · intro h i j k hj hk
      exact h (P i) (hmem i j hj) j k hj hk
  by_cases h : agreeLines γ
  · rw [ite_eq_left (he.mpr h), ite_eq_left h, ← himg, Finset.prod_image hi.injOn]
    exact (Finset.prod_filter ..).symm
  · rw [ite_eq_right (fun hg => h (he.mp hg)), ite_eq_right h]

section PathSums

variable {β σ 𝕜 : Type*} [CommSemiring 𝕜]

def edgeProduct (E : β → β → 𝕜) (x : β) : List β → 𝕜
  | [] => 1
  | y :: ys => E x y * edgeProduct E y ys

theorem edgeProduct_fin {n : ℕ} (E : β → β → 𝕜) (γ : Fin (n + 1) → β) :
    edgeProduct E (γ 0) (List.ofFn fun j : Fin n => γ j.succ) =
      ∏ j : Fin n, E (γ j.castSucc) (γ j.succ) := by
  induction n with
  | zero => simp [edgeProduct, List.ofFn_zero]
  | succ m ih =>
    rw [List.ofFn_succ, edgeProduct, Fin.prod_univ_succ]
    exact congrArg (E (γ 0) (γ 1) * ·) (ih (fun j => γ j.succ))

variable [Fintype σ]

theorem propagate_scalar (E : β → β → 𝕜) (K : β → σ → β → σ → 𝕜) (b : σ → 𝕜)
    (xs : List β) (x : β) (z : σ) :
    propagate (fun x z y t => E x y * K x z y t) b xs x z =
      edgeProduct E x xs * propagate K b xs x z := by
  induction xs generalizing x z with
  | nil => simp [propagate, edgeProduct]
  | cons y ys ih =>
    simp only [propagate, edgeProduct]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [ih]
    ring

theorem propagate_hom {𝕜' : Type*} [CommSemiring 𝕜'] (φ : 𝕜 →+* 𝕜')
    (K : β → σ → β → σ → 𝕜) (b : σ → 𝕜) (xs : List β) (x : β) (z : σ) :
    φ (propagate K b xs x z) =
      propagate (fun x z y t => φ (K x z y t)) (fun t => φ (b t)) xs x z := by
  induction xs generalizing x z with
  | nil => rfl
  | cons y ys ih => simp only [propagate, map_sum, map_mul, ih]

theorem propagate_map {δ : Type*} (g : β → δ) (K : δ → σ → δ → σ → 𝕜) (b : σ → 𝕜)
    (xs : List β) (x : β) (z : σ) :
    propagate K b (xs.map g) (g x) z =
      propagate (fun x z y t => K (g x) z (g y) t) b xs x z := by
  induction xs generalizing x z with
  | nil => rfl
  | cons y ys ih => simp only [List.map_cons, propagate, ih]

def kernelIter [Fintype β] (K : β → σ → β → σ → 𝕜) (b : β → σ → 𝕜) : ℕ → β → σ → 𝕜
  | 0, x, z => b x z
  | n + 1, x, z => ∑ y, ∑ t, K x z y t * kernelIter K b n y t

theorem sum_cons {δ : Type*} [Fintype δ] {n : ℕ} (f : (Fin (n + 1) → δ) → 𝕜) :
    ∑ γ, f γ = ∑ x, ∑ ys : Fin n → δ, f (Fin.cons x ys) := by
  classical
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => δ)).sum_comp f, Fintype.sum_prod_type]
  rfl

theorem sum_continuations [Fintype β] (K : β → σ → β → σ → 𝕜) (b : β → σ → 𝕜)
    (n : ℕ) (x : β) (z : σ) :
    ∑ ys : Fin n → β, propagate K (b (Fin.cons (α := fun _ : Fin (n + 1) => β) x ys (Fin.last n)))
        (List.ofFn ys) x z =
      kernelIter K b n x z := by
  induction n generalizing x z with
  | zero => simp [kernelIter, propagate, List.ofFn_zero, Fin.last_zero]
  | succ n ih =>
    rw [sum_cons]
    simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, ← Fin.succ_last, propagate, kernelIter]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.mul_sum, ← ih]

end PathSums


end

end ChowlaRMC

namespace ChowlaRMC

noncomputable section

open ChowlaRUON

section WalkOperators

variable {β σ : Type*} {𝕜 : Type*} [CommSemiring 𝕜]

theorem sum_subtype_paths [DecidableEq β] {n : ℕ} (S : Finset β) (f : (Fin n → β) → 𝕜) :
    ∑ γ ∈ Fintype.piFinset (fun _ : Fin n => S), f γ =
      ∑ γ : Fin n → S, f (fun j => (γ j).1) := by
  classical
  symm
  refine Finset.sum_bij' (fun (γ : Fin n → S) _ j => (γ j).1)
    (fun γ h j => ⟨γ j, Fintype.mem_piFinset.mp h j⟩) ?_ ?_ ?_ ?_ ?_
  · exact fun γ _ => Fintype.mem_piFinset.mpr fun j => (γ j).2
  · exact fun _ _ => Finset.mem_univ _
  · exact fun _ _ => rfl
  · exact fun _ _ => rfl
  · exact fun _ _ => rfl

variable [Fintype σ]

theorem propagate_boundary_scalar (K : β → σ → β → σ → 𝕜) (b : σ → 𝕜)
    (a : 𝕜) (xs : List β) (x : β) (z : σ) :
    propagate K (fun t => a * b t) xs x z = a * propagate K b xs x z := by
  induction xs generalizing x z with
  | nil => rfl
  | cons y ys ih =>
    simp only [propagate, ih]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem sum_walk_operator [Fintype β] (K : β → σ → β → σ → 𝕜)
    (a : β → 𝕜) (b : β → σ → 𝕜) (n : ℕ) (z : σ) :
    ∑ γ : Fin (n + 1) → β, a (γ 0) * propagate K (b (γ (Fin.last n)))
      (List.ofFn (fun j : Fin n => γ j.succ)) (γ 0) z =
        ∑ x, a x * kernelIter K b n x z := by
  rw [sum_cons]
  simp only [Fin.cons_zero, Fin.cons_succ]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.mul_sum, sum_continuations]

theorem restrict_kernelIter [Fintype β] (K : β → σ → β → σ → 𝕜) (size : σ → ℕ) (k : ℕ)
    (hK : ∀ u z v t, K u z v t ≠ 0 → size t ≤ size z + k)
    (b : β → σ → 𝕜) (m n : ℕ) (u : β) (z : σ) (hn : size z + k * n ≤ m) :
    kernelIter K b n u z = kernelIter
      (fun u z v t => if size z ≤ m ∧ size t ≤ m then K u z v t else 0) b n u z := by
  induction n generalizing u z with
  | zero => rfl
  | succ n ih =>
    simp only [kernelIter]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun t _ => ?_
    rw [Nat.mul_succ] at hn
    by_cases h : K u z v t = 0
    · simp [h]
    · have ht := hK u z v t h
      rw [ite_eq_left (show size z ≤ m ∧ size t ≤ m by constructor <;> omega),
        ih v t (by omega)]

end WalkOperators


end

end ChowlaRMC

namespace ChowlaRMC

noncomputable section

section WeightedMatrices

variable {ι : Type*} [Fintype ι]

def energy (μ : ι → ℝ) (x : ι → ℂ) : ℝ := ∑ i, μ i * ‖x i‖ ^ 2

def length₂ (μ : ι → ℝ) (x : ι → ℂ) : ℝ := Real.sqrt (energy μ x)

def pairing (μ : ι → ℝ) (x y : ι → ℂ) : ℂ :=
  ∑ i, (μ i : ℂ) * (star (x i) * y i)

def matVec (K : ι → ι → ℂ) (y : ι → ℂ) (i : ι) : ℂ := ∑ j, K i j * y j

def weightedBound (μ : ι → ℝ) (K : ι → ι → ℂ) (B : ℝ) : Prop :=
  ∀ x y, ‖pairing μ x (matVec K y)‖ ≤ B * length₂ μ x * length₂ μ y

theorem weighted_cs (μ a b : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i) :
    ∑ i, μ i * a i * b i ≤
      Real.sqrt (∑ i, μ i * (a i) ^ 2) * Real.sqrt (∑ i, μ i * (b i) ^ 2) := by
  have he (i : ι) : μ i * a i * b i = (Real.sqrt (μ i) * a i) * (Real.sqrt (μ i) * b i) := by
    linear_combination -(a i * b i) * Real.sq_sqrt (hμ i)
  simp_rw [he]
  simpa only [mul_pow, Real.sq_sqrt (hμ _)] using Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun i => Real.sqrt (μ i) * a i) (fun i => Real.sqrt (μ i) * b i)

theorem pairing_le (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i) (x y : ι → ℂ) :
    ‖pairing μ x y‖ ≤ length₂ μ x * length₂ μ y := by
  calc ‖pairing μ x y‖ ≤ ∑ i, ‖(μ i : ℂ) * (star (x i) * y i)‖ := norm_sum_le _ _
    _ = ∑ i, μ i * ‖x i‖ * ‖y i‖ := by
      exact Finset.sum_congr rfl fun i _ => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hμ i), norm_mul, norm_star,
          mul_assoc]
    _ ≤ _ := weighted_cs μ (fun i => ‖x i‖) (fun i => ‖y i‖) hμ

theorem pairing_self_norm (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i) (x : ι → ℂ) :
    ‖pairing μ x x‖ = length₂ μ x ^ 2 := by
  have hs (i : ι) : star (x i) * x i = ((‖x i‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj', Complex.ofReal_pow]
  have hn : 0 ≤ energy μ x := Finset.sum_nonneg fun i _ => mul_nonneg (hμ i) (sq_nonneg _)
  have he : pairing μ x x = (energy μ x : ℂ) := by
    simp only [pairing, energy, hs, Complex.ofReal_sum, Complex.ofReal_mul]
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn, length₂, Real.sq_sqrt hn]

theorem apply_weighted_bound {μ : ι → ℝ} (hμ : ∀ i, 0 ≤ μ i)
    {K : ι → ι → ℂ} {B : ℝ} (hB : 0 ≤ B) (h : weightedBound μ K B) (y : ι → ℂ) :
    length₂ μ (matVec K y) ≤ B * length₂ μ y := by
  have he := h (matVec K y) y
  rw [pairing_self_norm μ hμ, sq] at he
  by_cases hz : length₂ μ (matVec K y) = 0
  · rw [hz]
    exact mul_nonneg hB (Real.sqrt_nonneg _)
  · have hpos : 0 < length₂ μ (matVec K y) := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hz)
    apply le_of_mul_le_mul_left _ hpos
    linarith only [he, show B * length₂ μ (matVec K y) * length₂ μ y =
      length₂ μ (matVec K y) * (B * length₂ μ y) by ring]

theorem pairing_iterate_bound {μ : ι → ℝ} (hμ : ∀ i, 0 ≤ μ i)
    {K : ι → ι → ℂ} {B : ℝ} (hB : 0 ≤ B) (h : weightedBound μ K B) (b : ι → ℂ) (n : ℕ) :
    ‖pairing μ b ((matVec K)^[n] b)‖ ≤ B ^ n * energy μ b := by
  have hn : length₂ μ ((matVec K)^[n] b) ≤ B ^ n * length₂ μ b := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ']
      rw [mul_assoc]
      exact (apply_weighted_bound hμ hB h _).trans (mul_le_mul_of_nonneg_left ih hB)
  calc ‖pairing μ b ((matVec K)^[n] b)‖ ≤ length₂ μ b * length₂ μ ((matVec K)^[n] b) :=
          pairing_le μ hμ _ _
    _ ≤ length₂ μ b * (B ^ n * length₂ μ b) := mul_le_mul_of_nonneg_left hn (Real.sqrt_nonneg _)
    _ = B ^ n * energy μ b := by
      rw [show length₂ μ b * (B ^ n * length₂ μ b) = B ^ n * length₂ μ b ^ 2 by ring,
        length₂, Real.sq_sqrt (show 0 ≤ energy μ b from Finset.sum_nonneg (fun i _ => mul_nonneg (hμ i) (sq_nonneg _)))]

theorem weighted_schur {μ : ι → ℝ} (hμ : ∀ i, 0 ≤ μ i) (K : ι → ι → ℂ) {R C : ℝ}
    (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hr : ∀ i, ∑ j, ‖K i j‖ ≤ R) (hc : ∀ j, ∑ i, μ i * ‖K i j‖ ≤ C * μ j) :
    weightedBound μ K (Real.sqrt R * Real.sqrt C) := by
  intro x y
  let W (ij : ι × ι) := μ ij.1 * ‖K ij.1 ij.2‖
  have hw (ij) : 0 ≤ W ij := mul_nonneg (hμ _) (norm_nonneg _)
  have hf : ‖pairing μ x (matVec K y)‖ ≤ ∑ ij, W ij * ‖x ij.1‖ * ‖y ij.2‖ := by
    rw [Fintype.sum_prod_type]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    calc ‖(μ i : ℂ) * (star (x i) * matVec K y i)‖ =
            μ i * ‖x i‖ * ‖matVec K y i‖ := by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hμ i), norm_mul,
                norm_star, mul_assoc]
      _ ≤ μ i * ‖x i‖ * ∑ j, ‖K i j * y j‖ := mul_le_mul_of_nonneg_left (norm_sum_le _ _)
            (mul_nonneg (hμ _) (norm_nonneg _))
      _ = _ := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by dsimp only [W]; rw [norm_mul]; ring
  have h₁ : ∑ ij, W ij * ‖x ij.1‖ ^ 2 ≤ R * energy μ x := by
    rw [Fintype.sum_prod_type, energy, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    calc ∑ j, W (i, j) * ‖x i‖ ^ 2 = (∑ j, ‖K i j‖) * (μ i * ‖x i‖ ^ 2) := by
           rw [Finset.sum_mul]
           exact Finset.sum_congr rfl fun j _ => by dsimp only [W]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hr i) (mul_nonneg (hμ i) (sq_nonneg _))
  have h₂ : ∑ ij, W ij * ‖y ij.2‖ ^ 2 ≤ C * energy μ y := by
    rw [Fintype.sum_prod_type, Finset.sum_comm, energy, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    calc ∑ i, W (i, j) * ‖y j‖ ^ 2 = (∑ i, μ i * ‖K i j‖) * ‖y j‖ ^ 2 := by rw [Finset.sum_mul]
      _ ≤ (C * μ j) * ‖y j‖ ^ 2 := mul_le_mul_of_nonneg_right (hc j) (sq_nonneg _)
      _ = _ := mul_assoc _ _ _
  refine (hf.trans (weighted_cs W (fun ij => ‖x ij.1‖) (fun ij => ‖y ij.2‖) hw)).trans ?_
  calc Real.sqrt _ * Real.sqrt _ ≤ Real.sqrt (R * energy μ x) * Real.sqrt (C * energy μ y) :=
         mul_le_mul (Real.sqrt_le_sqrt h₁) (Real.sqrt_le_sqrt h₂) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by rw [Real.sqrt_mul hR, Real.sqrt_mul hC]; unfold length₂; ring

end WeightedMatrices

end

end ChowlaRMC

namespace ChowlaRMC

noncomputable section

open ChowlaRUON

theorem kernelIter_eq_matVec {β σ : Type*} [Fintype β] [Fintype σ]
    (K : β → σ → β → σ → ℂ) (b : β → σ → ℂ) (n : ℕ) (u : β) (z : σ) :
    kernelIter K b n u z =
      (matVec (fun (x y : β × σ) => K x.1 x.2 y.1 y.2))^[n]
        (fun x => b x.1 x.2) (u, z) := by
  induction n generalizing u z with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    simp only [matVec, Fintype.sum_prod_type, kernelIter, ih]


end

end ChowlaRMC

namespace ChowlaRMC

noncomputable section

open ChowlaRUON Classical

def factors (ε : ℝ) (H : ℕ) (I : Finset ℕ) (a : ℕ) : ℕ → ℕ :=
  if h : IsActiveProd ε H I a then h.choose else fun _ => 1

theorem factors_spec {ε : ℝ} {H a : ℕ} {I : Finset ℕ} (h : IsActiveProd ε H I a) :
    (∀ i ∈ I, inIntP ε H i (factors ε H I a i)) ∧ a = ∏ i ∈ I, factors ε H I a i := by
  simpa only [factors, dite_eq_left h] using h.choose_spec

theorem factor_dvd {ε : ℝ} {H a i : ℕ} {I : Finset ℕ} (ha : IsActiveProd ε H I a)
    (hi : i ∈ I) : factors ε H I a i ∣ a := by
  calc factors ε H I a i ∣ ∏ j ∈ I, factors ε H I a j := Finset.dvd_prod_of_mem _ hi
    _ = a := (factors_spec ha).2.symm

theorem factors_inj {ε : ℝ} {H a : ℕ} {I : Finset ℕ} (hH : 4 ≤ H) (ha : IsActiveProd ε H I a) :
    Set.InjOn (factors ε H I a) (I : Set ℕ) := by
  intro i hi j hj hh
  by_contra hne
  have h := ((factors_spec ha).1 i hi).2.2
  rw [hh] at h
  exact ADPARAMS_inInt_disjoint hH hne h ((factors_spec ha).1 j hj).2.2

theorem factors_image {ε : ℝ} {H a : ℕ} {I : Finset ℕ} (hH : 4 ≤ H) (ha : IsActiveProd ε H I a) :
    a.primeFactors = I.image (factors ε H I a) := by
  calc a.primeFactors = (∏ j ∈ I, factors ε H I a j).primeFactors := congrArg Nat.primeFactors (factors_spec ha).2
    _ = _ := (ADPARAMS_sqfree_prod _ _ (fun i hi => ((factors_spec ha).1 i hi).1) (factors_inj hH ha)).2.1

theorem prodcard_quotient {H c b m : ℕ} {ε : ℝ} {I : Finset ℕ} (hH : 4 ≤ H)
    (hc : IsProdCard ε H I (m + 1) c) (hb : IsActiveProd ε H I b) (hbc : b ∣ c) :
    IsProdCard ε H I m (c / b) ∧ Nat.Coprime b (c / b) := by
  obtain ⟨hsq, hmem, hprod⟩ := prodcard_members hH hc
  let f := factors ε H I b
  have hf := factors_spec hb
  let S := members ε H c
  have hfm (i : ℕ) (hi : i ∈ I) : f i ∈ S i := by
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨(hf.1 i hi).1, (factor_dvd hb hi).trans hbc, hsq.ne_zero⟩, hf.1 i hi⟩
  have he : b * (∏ i ∈ I, ∏ p ∈ (S i).erase (f i), p) = c := by
    conv_lhs => lhs; rw [hf.2]
    rw [← Finset.prod_mul_distrib, hprod]
    exact Finset.prod_congr rfl (fun i hi => Finset.mul_prod_erase (S i) id (hfm i hi))
  have hbpos : 0 < b := by
    calc 0 < ∏ i ∈ I, f i := Finset.prod_pos (fun i hi => (hf.1 i hi).1.pos)
      _ = b := hf.2.symm
  have hmul := Nat.mul_div_cancel' hbc
  refine ⟨⟨fun i => (S i).erase (f i), fun i hi => ?_, ?_⟩, ?_⟩
  · obtain ⟨hs, hcard⟩ := Finset.mem_powersetCard.mp (hmem i hi)
    refine Finset.mem_powersetCard.mpr ⟨(Finset.erase_subset _ _).trans hs, ?_⟩
    rw [Finset.card_erase_of_mem (hfm i hi), show (S i).card = m + 1 from hcard]
    omega
  · apply Nat.eq_of_mul_eq_mul_left hbpos
    exact hmul.trans he.symm
  · rw [← hmul] at hsq
    exact (Nat.squarefree_mul_iff.mp hsq).1


end

end ChowlaRMC

namespace ChowlaRMC

noncomputable section

open ChowlaRUON

section LocalRows

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]

def lineRow (x z y : Option α) : ℝ := ∑ t, |lineStep x z y t|

omit [DecidableEq α] [Nonempty α] in
theorem atom_nonneg : 0 ≤ atom α := by unfold atom; positivity

omit [DecidableEq α] in
theorem atom_le_one : atom α ≤ 1 := by
  unfold atom
  exact inv_le_one_of_one_le₀ (by exact_mod_cast Fintype.card_pos)

omit [Nonempty α] in
theorem lineRow_nonneg (x z y : Option α) : 0 ≤ lineRow x z y := Finset.sum_nonneg (fun _ _ => abs_nonneg _)

omit [Nonempty α] in
theorem lineRow_absent (z : Option α) : lineRow none z none = 1 := by
  classical
  simp [lineRow, lineStep, apply_ite abs]

omit [Nonempty α] in
theorem lineRow_birth (v : α) : lineRow none none (some v) = atom α := by
  rw [lineRow, Fintype.sum_option]
  simp [lineStep, abs_of_nonneg (atom_nonneg (α := α))]

omit [Nonempty α] in
theorem lineRow_return (v l : α) :
    lineRow none (some l) (some v) = |hit l v - atom α| := by
  rw [lineRow, Fintype.sum_option]
  simp [lineStep]

omit [Nonempty α] in
theorem lineRow_run (v v' : α) (z : Option α) : lineRow (some v) z (some v') ≤ 1 := by
  cases z <;> rw [lineRow, Fintype.sum_option] <;>
    simp [lineStep, hit, apply_ite abs]
  split <;> norm_num

omit [Nonempty α] in
theorem lineRow_leave (v : α) (z : Option α) : lineRow (some v) z none ≤ 3 := by
  cases z with
  | none =>
    rw [lineRow, Fintype.sum_option]
    simp only [lineStep, abs_one]
    linarith only [centered_abs_sum v]
  | some l =>
    rw [lineRow, Fintype.sum_option]
    simp [lineStep]

omit [Nonempty α] in
theorem lineRow_bounded (x z y : Option α) :
    lineRow x z y ≤
      (if x.isSome ∧ y = none then 3 else 1) *
      (if x = none ∧ y.isSome ∧ z = none then atom α else 1) := by
  cases x with
  | none =>
    cases y with
    | none => simp [lineRow_absent]
    | some v =>
      cases z with
      | none => simp [lineRow_birth]
      | some l => simpa [lineRow_return] using (centered_abs_le l v)
  | some v =>
    cases y with
    | none => simpa using lineRow_leave v z
    | some v' => simpa using lineRow_run v v' z

end LocalRows


end

end ChowlaRMC

namespace ChowlaRMC

noncomputable section

open ChowlaRUON Classical


end

end ChowlaRMC

namespace ChowlaRMC

noncomputable section

open ChowlaRUON Classical

def primeMass (c : ℕ) : ℝ := ∏ p ∈ c.primeFactors, (1 : ℝ) / ((p : ℝ) + 1)

theorem primeMass_pos (c : ℕ) : 0 < primeMass c := Finset.prod_pos (fun _ _ => by positivity)

theorem primeMass_mul {a d : ℕ} (h : Nat.Coprime a d) : primeMass (a * d) = primeMass a * primeMass d := by
  simp only [primeMass, h.primeFactors_mul, Finset.prod_union h.disjoint_primeFactors]

theorem mwt_eq_primeMass (ε : ℝ) (H : ℕ) (Jp : Finset ℕ) (a : ℕ) :
    mwt ε H Jp a = primeMass a / VV ε H Jp := by
  simp only [mwt, primeMass, div_eq_mul_inv, one_mul, Finset.prod_inv_distrib, mul_inv_rev]

theorem det_flip (u v : Point) : det v u = -det u v := by unfold det; ring

theorem det_dvd_symm {u v : Point} {d : ℤ} (h : d ∣ det u v) : d ∣ det v u := by
  rw [det_flip]
  exact dvd_neg.mpr h


end

end ChowlaRMC

namespace ChowlaRMC

noncomputable section

open ChowlaRUON Classical

theorem wgood_full_card {H M N₀ Y D d : ℕ} {s t r : ℝ} {v : Point}
    (hY : 1 ≤ Y) (hD : 1 ≤ D) (hDd : D ≤ d) (hs : s ∈ Set.Icc (1 : ℝ) 16)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hv : Int.gcd v.1 v.2 = 1) (S : Finset Point)
    (hS : S ⊆ Wgood H M N₀ Y D d s t r v) : (S.card : ℝ) ≤ 10 ^ 13 * (Y : ℝ) := by
  obtain he | ⟨z₀, hz₀⟩ := S.eq_empty_or_nonempty
  · simp [he]
  obtain ⟨hdio, hinj, hregion, _⟩ := Wgood_coords hY hD hDd hs hr hv (hS hz₀)
  obtain ⟨a, b, c, e, hmat, A, B, hA, hB, hAB, hrect⟩ := lattice_box Y hY _ hdio
  let f₀ (z : Point) : Point := (a * z.1 + b * z.2, c * z.1 + e * z.2)
  let f := f₀ ∘ kap z₀ d
  have hi : Set.InjOn f (S : Set Point) := (LATOP_unimod_injective hmat).comp_injOn (hinj.mono hS)
  have hm : Set.MapsTo f (S : Set Point)
      ((Finset.Icc (-(A : ℤ)) A ×ˢ Finset.Icc (-(B : ℤ)) B : Finset Point) : Set Point) := by
    intro z hz
    obtain ⟨h₁, h₂, h₃⟩ := hregion z (hS hz)
    have hboxed := hrect _ _ h₁ h₂ h₃
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (abs_le.mp hboxed.1),
      Finset.mem_Icc.mpr (abs_le.mp hboxed.2)⟩
  have hc := Finset.card_le_card_of_injOn f hm hi
  rw [Finset.card_product, Int.card_Icc, Int.card_Icc] at hc
  have hend (n : ℕ) : ((n : ℤ) + 1 - -(n : ℤ)).toNat = 2 * n + 1 := by omega
  rw [hend, hend] at hc
  have hc' : (S.card : ℝ) ≤ (2 * (A : ℝ) + 1) * (2 * (B : ℝ) + 1) := by exact_mod_cast hc
  have hy : (1 : ℝ) ≤ Y := by exact_mod_cast hY
  have ha' : (Y : ℝ) ^ ((1 : ℝ) / 2) ≤ Y := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hy (by norm_num : (1 : ℝ) / 2 ≤ 1)
  have hb' : (Y : ℝ) ^ ((4 : ℝ) / 5) ≤ Y := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hy (by norm_num : (4 : ℝ) / 5 ≤ 1)
  nlinarith only [hc', hA, hB, hAB, ha', hb', hy]

theorem sum_by_fibers {α β : Type*} [DecidableEq β] (S : Finset α) (T : Finset β)
    (f : α → β) (g : α → ℝ) (w : β → ℝ) (hm : ∀ u ∈ S, f u ∈ T)
    (hf : ∀ t ∈ T, ∑ u ∈ S.filter (fun u => f u = t), g u ≤ w t) :
    ∑ u ∈ S, g u ≤ ∑ t ∈ T, w t := by
  rw [← Finset.sum_fiberwise_of_maps_to hm g]
  exact Finset.sum_le_sum hf


end

end ChowlaRMC

namespace ChowlaRMC

noncomputable section

open ChowlaRUON Classical


end

end ChowlaRMC

namespace ChowlaRMC

noncomputable section

open ChowlaRUON Classical


end

end ChowlaRMC

namespace ChowlaRMC

noncomputable section

open ChowlaRUON Classical

theorem sum_const_card_bound {α : Type*} (S : Finset α) (f : α → ℝ) {C N : ℝ}
    (hC : 0 ≤ C) (hN : (S.card : ℝ) ≤ N) (hf : ∀ u ∈ S, f u ≤ C) :
    ∑ u ∈ S, f u ≤ N * C := by
  calc ∑ u ∈ S, f u ≤ ∑ _u ∈ S, C := Finset.sum_le_sum hf
    _ = (S.card : ℝ) * C := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hN hC


end

end ChowlaRMC

namespace ChowlaRMC

noncomputable section

section MatrixOps

variable {ι : Type*} [Fintype ι]

theorem bound_sum {μ : ι → ℝ} {K K' : ι → ι → ℂ} {B B' : ℝ}
    (h : weightedBound μ K B) (h' : weightedBound μ K' B') :
    weightedBound μ (fun u v => K u v + K' u v) (B + B') := by
  intro x y
  have he : pairing μ x (matVec (fun u v => K u v + K' u v) y) =
      pairing μ x (matVec K y) + pairing μ x (matVec K' y) := by
    simp only [pairing, matVec, add_mul, Finset.sum_add_distrib, mul_add]
  rw [he]
  exact (norm_add_le _ _).trans ((add_le_add (h x y) (h' x y)).trans_eq (by ring))

theorem bound_neg {μ : ι → ℝ} {K : ι → ι → ℂ} {B : ℝ} (h : weightedBound μ K B) :
    weightedBound μ (fun u v => -K u v) B := by
  intro x y
  have he : pairing μ x (matVec (fun u v => -K u v) y) = -pairing μ x (matVec K y) := by
    simp only [pairing, matVec, neg_mul, mul_neg, Finset.sum_neg_distrib]
  simpa only [he, norm_neg] using h x y

theorem pairing_double_sum (μ : ι → ℝ) (x y : ι → ℂ) (K : ι → ι → ℂ) :
    pairing μ x (matVec K y) =
      ∑ u, ∑ v, (μ u : ℂ) * (star (x u) * K u v * y v) := by
  unfold pairing matVec
  simp only [Finset.mul_sum, mul_assoc]

theorem bound_transpose {μ : ι → ℝ} {K T : ι → ι → ℂ} {B : ℝ}
    (h : weightedBound μ K B) (hT : ∀ u v, (μ u : ℂ) * T u v = (μ v : ℂ) * star (K v u)) :
    weightedBound μ T B := by
  intro x y
  have he : pairing μ x (matVec T y) = star (pairing μ y (matVec K x)) := by
    rw [pairing_double_sum, pairing_double_sum, star_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [star_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [star_mul', Complex.star_def, Complex.conj_ofReal, RingHomCompTriple.comp_apply]
    have he := hT v u
    simp only [Complex.star_def] at he
    linear_combination (starRingEnd ℂ) (x v) * y u * he
  rw [he, norm_star]
  exact (h y x).trans_eq (by ring)

theorem symmetric_schur {μ : ι → ℝ} (hμ : ∀ i, 0 ≤ μ i) (K : ι → ι → ℂ)
    (hK : ∀ i j, μ i * ‖K i j‖ = μ j * ‖K j i‖)
    (q : ι → ι → Prop) [DecidableRel q] {R C : ℝ} (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hr : ∀ i, ∑ j, (if q i j then ‖K i j‖ else 0) ≤ R)
    (hc : ∀ j, ∑ i, (if q i j then ‖K j i‖ else 0) ≤ C) :
    weightedBound μ (fun i j => if q i j then K i j else 0) (Real.sqrt R * Real.sqrt C) := by
  apply weighted_schur hμ _ hR hC
  · intro i
    simpa only [apply_ite norm, norm_zero] using hr i
  · intro j
    calc ∑ i, μ i * ‖(if q i j then K i j else 0)‖ =
           (∑ i, if q i j then ‖K j i‖ else 0) * μ j := by
             rw [Finset.sum_mul]
             refine Finset.sum_congr rfl fun i _ => ?_
             by_cases h : q i j <;> simp [h, hK, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hc j) (hμ j)

theorem bound_from_blocks {β : Type*} {μ : ι → ℝ} (blocks : Finset β) (K : ι → ι → ℂ)
    {B N : ℝ} (hB : 0 ≤ B) (hN : 0 < N) (x y : ι → ℂ)
    (vals : β → ℂ) (X Y : β → ℝ) (hx : ∀ b ∈ blocks, 0 ≤ X b) (hy : ∀ b ∈ blocks, 0 ≤ Y b)
    (hs : pairing μ x (matVec K y) = (∑ b ∈ blocks, vals b) / (N : ℂ))
    (hv : ∀ b ∈ blocks, ‖vals b‖ ≤ B * Real.sqrt (X b) * Real.sqrt (Y b))
    (hX : ∑ b ∈ blocks, X b ≤ N * energy μ x) (hY : ∑ b ∈ blocks, Y b ≤ N * energy μ y) :
    ‖pairing μ x (matVec K y)‖ ≤ B * length₂ μ x * length₂ μ y := by
  rw [hs, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hN, div_le_iff₀ hN]
  have h₁ := Real.sum_mul_le_sqrt_mul_sqrt blocks (fun b => Real.sqrt (X b)) (fun b => Real.sqrt (Y b))
  have hex (Z : β → ℝ) (hZ : ∀ b ∈ blocks, 0 ≤ Z b) :
      (∑ b ∈ blocks, Real.sqrt (Z b) ^ 2) = ∑ b ∈ blocks, Z b :=
    Finset.sum_congr rfl fun b hb => Real.sq_sqrt (hZ b hb)
  rw [hex X hx, hex Y hy] at h₁
  calc ‖∑ b ∈ blocks, vals b‖ ≤ ∑ b ∈ blocks, ‖vals b‖ := norm_sum_le _ _
    _ ≤ ∑ b ∈ blocks, B * Real.sqrt (X b) * Real.sqrt (Y b) := Finset.sum_le_sum hv
    _ = B * ∑ b ∈ blocks, Real.sqrt (X b) * Real.sqrt (Y b) := by simp only [mul_assoc, Finset.mul_sum]
    _ ≤ B * (Real.sqrt (N * energy μ x) * Real.sqrt (N * energy μ y)) :=
      mul_le_mul_of_nonneg_left (h₁.trans (mul_le_mul (Real.sqrt_le_sqrt hX) (Real.sqrt_le_sqrt hY)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) hB
    _ = _ := by
      rw [Real.sqrt_mul hN.le, Real.sqrt_mul hN.le]
      unfold length₂
      linear_combination B * Real.sqrt (energy μ x) * Real.sqrt (energy μ y) * Real.sq_sqrt hN.le

end MatrixOps

end

end ChowlaRMC

namespace ChowlaRMC

noncomputable section

open ChowlaRUON Classical

theorem op_subset {ι : Type*} {K : ι → ι → ℂ} {S T : Finset ι} {B : ℝ}
    (h : OpBound T K B) (hs : S ⊆ T) : OpBound S K B := by
  intro x y
  let mask := fun (f : ι → ℂ) i => if i ∈ S then f i else 0
  have sums (f : ι → ℂ) : ∑ i ∈ T, ‖mask f i‖ ^ 2 = ∑ i ∈ S, ‖f i‖ ^ 2 := by
    rw [← Finset.sum_subset hs (f := fun i => ‖mask f i‖ ^ 2) (fun i _ hn => by simp [mask, hn])]
    exact Finset.sum_congr rfl (fun i hi => by simp [mask, hi])
  have hxy := h (mask x) (mask y)
  rw [sums, sums] at hxy
  refine le_trans (le_of_eq ?_) hxy
  congr 1
  rw [← Finset.sum_subset hs (f := fun i => ∑ j ∈ T, star (mask x i) * mask y j * K i j)
    (fun i _ hn => by simp [mask, hn])]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.sum_subset hs (f := fun j => star (mask x i) * mask y j * K i j)
    (fun j _ hn => by simp [mask, hn])]
  exact Finset.sum_congr rfl (fun j hj => by simp [mask, hi, hj])

section Cover

variable {ι β : Type*} [Fintype ι] [DecidableEq β]

def allBlocks (slots : ι → Finset β) : Finset β := Finset.univ.biUnion slots

def blockSet (slots : ι → Finset β) (j : β) : Finset ι := Finset.univ.filter (fun i => j ∈ slots i)

theorem mem_blockSet (slots : ι → Finset β) (j : β) (x : ι) : x ∈ blockSet slots j ↔ j ∈ slots x :=
  ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩

theorem cover_total (slots : ι → Finset β) (g : ι → ℝ) (hg : ∀ i, 0 ≤ g i) {N : ℕ}
    (hdeg : ∀ i, (slots i).card ≤ N) :
    ∑ j ∈ allBlocks slots, ∑ i ∈ blockSet slots j, g i ≤ N * ∑ i, g i := by
  simp only [blockSet, Finset.sum_filter]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hs : slots i ⊆ allBlocks slots := fun j hj => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hj⟩
  have he : ∑ j ∈ allBlocks slots, (if j ∈ slots i then g i else 0) = (slots i).card * g i := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hs,
      Finset.sum_const, nsmul_eq_mul]
  rw [he]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hdeg i) (hg i)

theorem cover_bound (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i) (slots : ι → Finset β)
    (K : ι → ι → ℂ) (L : β → ι → ι → ℂ) {N : ℕ} (hN : 0 < N) {B : ℝ} (hB : 0 ≤ B)
    (hdeg : ∀ i, (slots i).card ≤ N)
    (hop : ∀ j ∈ allBlocks slots, OpBound (blockSet slots j) (L j) B)
    (heq : ∀ u v, (N : ℂ) * (μ u : ℂ) * K u v = ∑ j ∈ allBlocks slots,
      if j ∈ slots u ∧ j ∈ slots v then
        (Real.sqrt (μ u) : ℂ) * (Real.sqrt (μ v) : ℂ) * L j u v else 0) :
    weightedBound μ K B := by
  intro x y
  let F (x : ι → ℂ) (i : ι) := (Real.sqrt (μ i) : ℂ) * x i
  let A (x : ι → ℂ) (j : β) := ∑ i ∈ blockSet slots j, ‖F x i‖ ^ 2
  let V (j : β) := ∑ u ∈ blockSet slots j, ∑ v ∈ blockSet slots j, star (F x u) * F y v * L j u v
  have hpt (f : ι → ℂ) (i : ι) : ‖F f i‖ ^ 2 = μ i * ‖f i‖ ^ 2 := by
    dsimp only [F]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (hμ i)]
  have hA (f : ι → ℂ) : ∑ j ∈ allBlocks slots, A f j ≤ (N : ℝ) * energy μ f := by
    unfold A
    simp only [hpt]
    exact cover_total slots _ (fun i => mul_nonneg (hμ i) (sq_nonneg _)) hdeg
  apply bound_from_blocks (allBlocks slots) K hB (by exact_mod_cast hN : (0 : ℝ) < N) x y V (A x) (A y)
    (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)) _ (fun j hj => hop j hj (F x) (F y)) (hA x) (hA y)
  rw [Complex.ofReal_natCast, eq_div_iff (by exact_mod_cast hN.ne' : (N : ℂ) ≠ 0), pairing_double_sum, Finset.sum_mul]
  unfold V blockSet
  simp only [Finset.sum_filter, Finset.sum_mul]
  rw [Finset.sum_comm (s := allBlocks slots)]
  refine Finset.sum_congr rfl fun u _ => ?_
  have swap (j : β) (f : ι → ℂ) :
      (if j ∈ slots u then ∑ v, f v else 0) = ∑ v, if j ∈ slots u then f v else 0 := by
    by_cases h : j ∈ slots u <;> simp [h]
  simp_rw [swap]
  rw [Finset.sum_comm (s := allBlocks slots)]
  refine Finset.sum_congr rfl fun v _ => ?_
  calc (μ u : ℂ) * (star (x u) * K u v * y v) * N =
          (star (x u) * y v) * ((N : ℂ) * (μ u : ℂ) * K u v) := by ring
    _ = _ := by
      rw [heq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hu : j ∈ slots u <;> by_cases hv : j ∈ slots v <;>
        simp [hu, hv, F]
      ring

end Cover

end

end ChowlaRMC

namespace ChowlaRMC

noncomputable section

open ChowlaRUON

theorem eventual_exp_power (s α γ : ℝ) (hα : 0 < α) (hγ : 0 < γ) :
    Filter.Tendsto (fun x : ℝ => x ^ s * Real.exp (-γ * x ^ α)) Filter.atTop (nhds 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (s / α) γ hγ).comp (tendsto_rpow_atTop hα)
  refine h.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with x hx
  change (x ^ α) ^ (s / α) * _ = x ^ s * _
  rw [← Real.rpow_mul hx, show α * (s / α) = s by field_simp]

theorem eventually_drop_exponential {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) (s E : ℝ) (C : ℝ) :
    ∀ᶠ x : ℝ in Filter.atTop, C * x ^ s * Real.exp (-γ * x ^ α) ≤ x ^ (-E) := by
  have ht := (tendsto_const_nhds (x := C)).mul (eventual_exp_power (s + E) α γ hα hγ)
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one), Filter.eventually_gt_atTop (0 : ℝ)] with x h hx
  change C * (x ^ (s + E) * Real.exp (-γ * x ^ α)) < 1 at h
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hx E)
  rw [← Real.rpow_add hx, neg_add_cancel, Real.rpow_zero]
  rw [Real.rpow_add hx] at h
  linarith only [h, show C * x ^ s * Real.exp (-γ * x ^ α) * x ^ E =
    C * (x ^ s * x ^ E * Real.exp (-γ * x ^ α)) by ring]

theorem exists_interval_count {ε E : ℝ} (hε : 0 < ε) : ∃ k : ℕ, 1 ≤ k ∧ E + 4 ≤ ε / 32 * k := by
  obtain ⟨k, hk⟩ := exists_nat_gt ((E + 4) / (ε / 32))
  refine ⟨k + 1, Nat.succ_pos _, ?_⟩
  have hh := (div_lt_iff₀ (by linarith : 0 < ε / 32)).mp hk
  push_cast
  nlinarith

theorem slot_lower {ε : ℝ} {H : ℕ} (hH : 4 ≤ H) (k : ℕ) :
    LL H ^ (ε / 16 * k) ≤ ((JJ ε H : ℝ) + 1) ^ k := by
  have hL : 0 ≤ LL H := zero_le_one.trans (VJ_one_lt_log_of_four_le hH).le
  rw [Real.rpow_mul hL, Real.rpow_natCast]
  exact pow_le_pow_left₀ (Real.rpow_nonneg hL _) (Nat.lt_floor_add_one _).le k


end

end ChowlaRMC

namespace ChowlaRMC

noncomputable section

open ChowlaRUON Classical

theorem change_sign_div {a b : ℤ} (h : b ∣ a) : (-a) / b = -(a / b) := by
  obtain ⟨v, rfl⟩ := h
  by_cases hb : b = 0
  · simp [hb]
  · rw [show -(b * v) = b * (-v) by ring, Int.mul_ediv_cancel_left _ hb, Int.mul_ediv_cancel_left _ hb]

theorem raw_symmetry {ψ : ℝ → ℝ} (hψ : ∀ u, ψ (-u) = ψ u) (Y : ℕ) (u : ℤ) (a b : ℕ) :
    rawKernel ψ Y (-u) b a = star (rawKernel ψ Y u a b) := by
  have he : -u = (a : ℤ) - b ↔ u = (b : ℤ) - a := by omega
  by_cases h : u = (b : ℤ) - a
  · rw [rawKernel, rawKernel, ite_eq_left (he.mpr h), ite_eq_left h, Int.cast_neg, neg_div, hψ]
    exact (Complex.conj_ofReal _).symm
  · rw [rawKernel, rawKernel, ite_eq_right (he.not.mpr h), ite_eq_right h, star_zero]

open MeasureTheory in
theorem major_symmetry {ψ : ℝ → ℝ} (hψ : ∀ u, ψ (-u) = ψ u) (Q : ℝ) (Y : ℕ) (u : ℤ) (a b : ℕ) :
    majorKernel ψ Q Y (-u) b a = star (majorKernel ψ Q Y u a b) := by
  rw [majorKernel, majorKernel, star_mul', Complex.star_def, Complex.conj_ofReal,
    Int.cast_neg, neg_div, hψ, ← integral_conj]
  congr 1
  apply integral_congr_ae (ae_of_all _ (fun θ => ?_))
  unfold eZ
  rw [← Complex.exp_conj, map_mul, map_mul, map_mul, map_mul]
  simp only [Complex.conj_ofReal, Complex.conj_I, map_ofNat, map_intCast]
  congr 1
  push_cast
  ring


end

end ChowlaRMC

namespace ChowlaRMC

noncomputable section

open Classical

theorem schur_offdiag {ι β : Type*} [Fintype ι] (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (K : ι → ι → ℂ) (label : ι → β) (q : ι → ι → Prop) {R C : ℝ}
    (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hK : ∀ i j, μ i * ‖K i j‖ = μ j * ‖K j i‖)
    (hcover : ∀ i j, label i ≠ label j → K i j ≠ 0 → q i j ∨ q j i)
    (hreturn : ∀ i, ∑ j, (if q i j then ‖K i j‖ else 0) ≤ R)
    (hall : ∀ i, ∑ j, ‖K i j‖ ≤ C) :
    weightedBound μ (fun i j => if label i = label j then 0 else K i j)
      (2 * (Real.sqrt R * Real.sqrt C)) := by
  let A := fun i j => label i ≠ label j ∧ q i j
  let B := fun i j => label i ≠ label j ∧ ¬q i j ∧ q j i
  have hA : weightedBound μ (fun i j => if A i j then K i j else 0) (Real.sqrt R * Real.sqrt C) := by
    apply symmetric_schur hμ K hK A hR hC
    · intro i
      refine (Finset.sum_le_sum (fun j _ => ?_)).trans (hreturn i)
      by_cases he : label i = label j <;> by_cases h : q i j <;> simp [A, he, h]
    · intro j
      exact (Finset.sum_le_sum (fun i _ => by split <;> simp)).trans (hall j)
  have hB : weightedBound μ (fun i j => if B i j then K i j else 0) (Real.sqrt C * Real.sqrt R) := by
    apply symmetric_schur hμ K hK B hC hR
    · intro i
      exact (Finset.sum_le_sum (fun j _ => by split <;> simp)).trans (hall i)
    · intro j
      refine (Finset.sum_le_sum (fun i _ => ?_)).trans (hreturn j)
      by_cases h : B i j
      · rw [ite_eq_left h, ite_eq_left h.2.2]
      · rw [ite_eq_right h]
        split <;> simp
  have he (i j : ι) : (if label i = label j then 0 else K i j) =
      (if A i j then K i j else 0) + (if B i j then K i j else 0) := by
    by_cases e : label i = label j
    · simp [A, B, e]
    · by_cases k : K i j = 0
      · simp [k]
      · obtain h | h := hcover i j e k
        · simp [A, B, h, e]
        · by_cases h' : q i j <;> simp [A, B, h, h', e]
  simp only [he, show 2 * (Real.sqrt R * Real.sqrt C) = Real.sqrt R * Real.sqrt C + Real.sqrt C * Real.sqrt R by ring]
  exact bound_sum hA hB

end

end ChowlaRMC

namespace ChowlaRMC

noncomputable section

open ChowlaRUON Classical


end

end ChowlaRMC

namespace ChowlaRMC

noncomputable section

open ChowlaRUON Classical

theorem symmetrize_mass {S a b V : ℝ} (hS : 0 ≤ S) (ha : 0 ≤ a) (hb : 0 ≤ b) (hV : 0 ≤ V) :
    Real.sqrt (S * b) * Real.sqrt (S * a) * Real.sqrt ((a / V) * (b / V)) =
      S * b * a / V := by
  calc Real.sqrt (S * b) * Real.sqrt (S * a) * Real.sqrt ((a / V) * (b / V)) =
          (Real.sqrt S) ^ 2 * (Real.sqrt a) ^ 2 * (Real.sqrt b) ^ 2 * (Real.sqrt V⁻¹) ^ 2 := by
             rw [Real.sqrt_mul hS, Real.sqrt_mul hS, Real.sqrt_mul (div_nonneg ha hV)]
             simp only [div_eq_mul_inv, Real.sqrt_mul ha, Real.sqrt_mul hb]
             ring
    _ = _ := by rw [Real.sq_sqrt hS, Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sq_sqrt (inv_nonneg.mpr hV), div_eq_mul_inv]; ring


end

end ChowlaRMC

namespace ChowlaRMC

noncomputable section

open ChowlaRUON Classical

section BlockTerms

variable {ι β : Type*} [Fintype ι] [DecidableEq β]

def coveredValue (μ : ι → ℝ) (slots : ι → Finset β) (T : β → ι → ι → ℂ)
    (j : β) (u v : ι) : ℂ :=
  if j ∈ slots u ∧ j ∈ slots v then (Real.sqrt (μ u) : ℂ) * (Real.sqrt (μ v) : ℂ) * T j u v else 0

theorem cover_by_values (μ : ι → ℝ) (hμ : ∀ x, 0 ≤ μ x) (slots : ι → Finset β)
    (K : ι → ι → ℂ) (T : β → ι → ι → ℂ) {N : ℕ} (hN : 0 < N) {B : ℝ} (hB : 0 ≤ B)
    (hdeg : ∀ x, (slots x).card ≤ N) (hop : ∀ j, OpBound (blockSet slots j) (T j) B)
    (hval : ∀ x y, (N : ℂ) * (μ x : ℂ) * K x y = ∑ j ∈ allBlocks slots, coveredValue μ slots T j x y) :
    weightedBound μ K B :=
  cover_bound μ hμ slots K T hN hB hdeg (fun j _ => hop j) hval

end BlockTerms


end

end ChowlaRMC

namespace ChowlaRMC

noncomputable section

open ChowlaRUON Classical


end

end ChowlaRMC

namespace ChowlaRMC

noncomputable section

open ChowlaRUON Classical


end

end ChowlaRMC

namespace ChowlaRMC

noncomputable section

open ChowlaRUON Classical


end

end ChowlaRMC

namespace ChowlaRMC

noncomputable section

open ChowlaRUON Classical


end

end ChowlaRMC

namespace ChowlaRMC

noncomputable section

open ChowlaRUON Classical

theorem offdiag_from_rows {ι β : Type*} [Fintype ι] (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (K T : ι → ι → ℂ) (label : ι → β) (q : ι → ι → Prop) {R C : ℝ}
    (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hK : ∀ i j, μ i * ‖K i j‖ = μ j * ‖K j i‖)
    (hcover : ∀ i j, label i ≠ label j → K i j ≠ 0 → q i j ∨ q j i)
    (hreturn : ∀ i, ∑ j, (if q i j then ‖K i j‖ else 0) ≤ R)
    (hall : ∀ i, ∑ j, ‖K i j‖ ≤ C)
    (heq : ∀ i j, label i = label j → T i j = 0)
    (hne : ∀ i j, label i ≠ label j → T i j = K i j) :
    weightedBound μ T (2 * (Real.sqrt R * Real.sqrt C)) := by
  have he : T = fun i j => if label i = label j then 0 else K i j := by
    funext i j
    by_cases hh : label i = label j
    · simpa only [hh, ite_true] using heq i j hh
    · simpa only [hh, ite_false] using hne i j hh
  rw [he]
  exact schur_offdiag μ hμ K label q hR hC hK hcover hreturn hall


end

end ChowlaRMC

namespace ChowlaRMC

noncomputable section

open ChowlaRUON

theorem schur_absorb {L E c R C : ℝ} (hL : 6 ≤ L) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hr : R ≤ L ^ (-2 * E - c - 4)) (hc : C ≤ L ^ c) :
    2 * (Real.sqrt R * Real.sqrt C) ≤ L ^ (-E) / 3 := by
  have hpos : 0 < L := by linarith
  have hm := mul_le_mul hr hc hC (Real.rpow_pos_of_pos hpos _).le
  rw [← Real.rpow_add hpos, show -2 * E - c - 4 + c = -2 * E - 4 by ring] at hm
  have hsq := Real.sqrt_le_sqrt hm
  rw [Real.sqrt_mul hR, Real.sqrt_eq_rpow (L ^ _), ← Real.rpow_mul hpos.le,
    show (-2 * E - 4) * (1 / 2 : ℝ) = -E - 2 by ring] at hsq
  have he : L ^ (-E - 2) * L ^ (2 : ℕ) = L ^ (-E) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hpos]
    norm_num
  have hn : 6 ≤ L ^ 2 := by nlinarith only [hL, sq_nonneg (L - 1)]
  calc 2 * (Real.sqrt R * Real.sqrt C) ≤ 2 * L ^ (-E - 2) := by gcongr
    _ ≤ L ^ (-E - 2) * L ^ 2 / 3 := by
      have := mul_le_mul_of_nonneg_left hn (Real.rpow_pos_of_pos hpos (-E - 2)).le
      linarith
    _ = _ := by rw [he]

theorem small_y_power {L Y E : ℝ} (hL : 0 < L) (hY : L ^ (5 * E) ≤ Y) :
    Y ^ (-(1 : ℝ) / 5) ≤ L ^ (-E) := by
  have h := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hL _) hY (by norm_num : -(1 : ℝ) / 5 ≤ 0)
  rw [← Real.rpow_mul hL.le, show 5 * E * (-(1 : ℝ) / 5) = -E by ring] at h
  exact h

theorem natural_power_bound {L : ℝ} {m k : ℕ} (hL : 2 ≤ L) (hm : (m : ℝ) ≤ L) :
    ((m : ℝ) + 1) ^ k ≤ L ^ (2 * (k : ℝ)) := by
  have hp : 0 ≤ L := by linarith
  have hm' : (m : ℝ) + 1 ≤ L ^ 2 := by nlinarith only [hL, hm, sq_nonneg (L - 1)]
  rw [Real.rpow_mul hp, Real.rpow_natCast, Real.rpow_two]
  exact pow_le_pow_left₀ (by positivity) hm' _

theorem normalize_slot {H k m : ℕ} {ε : ℝ} (hH : 4 ≤ H) (hm : (m : ℝ) ≤ LL H) :
    (m : ℝ) / (((JJ ε H : ℝ) + 1) ^ k) ≤ LL H ^ (1 - ε / 16 * k) := by
  have hp : 0 < LL H := zero_lt_one.trans (VJ_one_lt_log_of_four_le hH)
  have hd := slot_lower (ε := ε) hH k
  calc (m : ℝ) / (((JJ ε H : ℝ) + 1) ^ k) ≤ LL H / (LL H ^ (ε / 16 * k)) :=
          div_le_div₀ hp.le hm (Real.rpow_pos_of_pos hp _) hd
    _ = _ := by rw [Real.rpow_sub hp, Real.rpow_one]

end

end ChowlaRMC

namespace ChowlaRMC

noncomputable section

open ChowlaRUON Classical

theorem rpow_single_sum {L s X Y : ℝ} (hL : 2 ≤ L) (hX : X ≤ L ^ (s - 1)) (hY : Y ≤ L ^ (s - 1)) :
    X + Y ≤ L ^ s := by
  have hp : 0 < L := by linarith
  have he : L ^ (s - 1) * L = L ^ s := by
    simpa only [Real.rpow_one, sub_add_cancel] using (Real.rpow_add hp (s - 1) 1).symm
  calc X + Y ≤ 2 * L ^ (s - 1) := by linarith
    _ ≤ L ^ (s - 1) * L := by rw [mul_comm (L ^ _) L]; exact mul_le_mul_of_nonneg_right hL (Real.rpow_pos_of_pos hp _).le
    _ = _ := he


end

end ChowlaRMC

