import Mathlib
import Conjectures.Goldbach.KcTargetThm26BilinearV2.Minor.Contr.Base
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C1.Banded

/-! H-C1, MinContrShift, part 0: the unlinked operator bound on a position set of arbitrary
radius.  Forked from the verified module Conjectures.Goldbach.ChowlaRelativeUnlinkedOperatorNorm
(sections 4, 5 and 11: reduced_basis_box, lattice_box, lattice_operator, Wgood_coords,
W_theta_operator_bound) and from KcTargetThm26BilinearV2/Minor/Contr/Base.lean (unlinked_main).

Changes: the position box `Wbd D Y` is replaced by an arbitrary finite set `W` of primitive
vectors with `1 ≤ s τ(w) ≤ 16`.  The kernel only links two vectors whose slopes `w₂/τ(w)`
differ by less than `2560 D Y`, so we cut `W` into cells of slope width `4096 D Y`
(KcShiftTII.C1.opBound_banded) and run the lattice argument on two neighbouring cells, where
the lattice coordinate satisfies `|ℓ| ≤ 2097152 Y` (instead of `17280 Y`); the constant
`10 ^ 12` of the reduced basis becomes `10 ^ 13`.  The weight `h(a) conj(h(b))` of
Proposition 6.1 is added at the end. -/

namespace KcThm26.CM.KSC

noncomputable section

open ChowlaRUON ChowlaRMC KcThm26.CM Classical

theorem REDUCE_regionK {Yr x y : ℝ} {ℓ h : ℤ} (α : ℝ) (hYpos : 0 < Yr)
    (hx : x = (ℓ : ℝ) / Yr) (_hy : y = (h : ℝ) + (ℓ : ℝ) * α)
    (hl : |(ℓ : ℝ)| ≤ 2097152 * Yr) (h1 : 1 / 16 ≤ y) (h2 : y ≤ 16) :
    x ^ 2 + y ^ 2 ≤ 2097152 ^ 2 + 256 := by
  have hxa : |x| ≤ 2097152 := by
    rw [hx, abs_div, abs_of_pos hYpos, div_le_iff₀ hYpos]; exact hl
  have hx2 : x ^ 2 ≤ 2097152 ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hxa 2
  have hy2 : y ^ 2 ≤ 256 := by nlinarith
  linarith

/-- Bezout completion + size reduction (Lagrange identity) + Cramer. -/
theorem reduced_basis_boxK (Y : ℕ) (hY : 1 ≤ Y) (α : ℝ) (ℓ₁ h₁ : ℤ) (hcop : Int.gcd ℓ₁ h₁ = 1)
    (hup : ((ℓ₁ : ℝ) / (Y : ℝ)) ^ 2 + ((h₁ : ℝ) + (ℓ₁ : ℝ) * α) ^ 2 ≤ 2 / (Y : ℝ))
    (hlow : (Y : ℝ) ^ (-(8 : ℝ) / 5) ≤
      ((ℓ₁ : ℝ) / (Y : ℝ)) ^ 2 + ((h₁ : ℝ) + (ℓ₁ : ℝ) * α) ^ 2) :
    ∃ a b c e : ℤ, a * e - b * c = 1 ∧ ∃ A' B' : ℕ,
      (A' : ℝ) ≤ 10 ^ 13 * (Y : ℝ) ^ ((4 : ℝ) / 5) ∧
      (B' : ℝ) ≤ 10 ^ 13 * (Y : ℝ) ^ ((1 : ℝ) / 2) ∧
      (A' : ℝ) * (B' : ℝ) ≤ 10 ^ 13 * (Y : ℝ) ∧
      ∀ ℓ h : ℤ, |(ℓ : ℝ)| ≤ 2097152 * (Y : ℝ) → 1 / 16 ≤ (h : ℝ) + (ℓ : ℝ) * α →
        (h : ℝ) + (ℓ : ℝ) * α ≤ 16 →
        |a * ℓ + b * h| ≤ (A' : ℤ) ∧ |c * ℓ + e * h| ≤ (B' : ℤ) := by
  have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY
  obtain ⟨Yr, hYr⟩ : ∃ r : ℝ, r = (Y : ℝ) := ⟨_, rfl⟩
  rw [← hYr] at hup hlow hYpos ⊢
  obtain ⟨u1, hu1⟩ : ∃ r : ℝ, r = (ℓ₁ : ℝ) / Yr := ⟨_, rfl⟩
  obtain ⟨v1, hv1⟩ : ∃ r : ℝ, r = (h₁ : ℝ) + (ℓ₁ : ℝ) * α := ⟨_, rfl⟩
  rw [← hu1, ← hv1] at hup hlow
  obtain ⟨n1, hn1⟩ : ∃ r : ℝ, r = u1 ^ 2 + v1 ^ 2 := ⟨_, rfl⟩
  rw [← hn1] at hup hlow
  have hn1pos : 0 < n1 := lt_of_lt_of_le (Real.rpow_pos_of_pos hYpos _) hlow
  -- Bezout completion
  obtain ⟨ℓ20, hℓ20⟩ : ∃ r : ℤ, r = -(Int.gcdB ℓ₁ h₁) := ⟨_, rfl⟩
  obtain ⟨h20, hh20⟩ : ∃ r : ℤ, r = Int.gcdA ℓ₁ h₁ := ⟨_, rfl⟩
  have hbez : ℓ₁ * h20 - h₁ * ℓ20 = 1 := by
    have := Int.gcd_eq_gcd_ab ℓ₁ h₁
    rw [hcop] at this
    rw [hℓ20, hh20]; push_cast at this; linarith
  -- size reduction
  obtain ⟨s0, hs0⟩ : ∃ r : ℝ, r = ((ℓ20 : ℝ) / Yr) * u1 + ((h20 : ℝ) + (ℓ20 : ℝ) * α) * v1 :=
    ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ r : ℤ, r = round (s0 / n1) := ⟨_, rfl⟩
  obtain ⟨ℓ2, hℓ2⟩ : ∃ r : ℤ, r = ℓ20 - m * ℓ₁ := ⟨_, rfl⟩
  obtain ⟨h2, hh2⟩ : ∃ r : ℤ, r = h20 - m * h₁ := ⟨_, rfl⟩
  have hdet2 : ℓ₁ * h2 - h₁ * ℓ2 = 1 := by rw [hℓ2, hh2]; linear_combination hbez
  obtain ⟨u2, hu2⟩ : ∃ r : ℝ, r = (ℓ2 : ℝ) / Yr := ⟨_, rfl⟩
  obtain ⟨v2, hv2⟩ : ∃ r : ℝ, r = (h2 : ℝ) + (ℓ2 : ℝ) * α := ⟨_, rfl⟩
  obtain ⟨n2, hn2⟩ : ∃ r : ℝ, r = u2 ^ 2 + v2 ^ 2 := ⟨_, rfl⟩
  have hdetR : u1 * v2 - v1 * u2 = 1 / Yr := by
    have h' : ((ℓ₁ * h2 - h₁ * ℓ2 : ℤ) : ℝ) = 1 := by exact_mod_cast hdet2
    push_cast at h'
    rw [hu1, hv1, hu2, hv2]
    field_simp
    linear_combination h'
  have hinner : u1 * u2 + v1 * v2 = s0 - (m : ℝ) * n1 := by
    rw [hu2, hv2, hℓ2, hh2, hs0, hn1, hu1, hv1]; push_cast; ring
  have hround : |u1 * u2 + v1 * v2| ≤ n1 / 2 := by
    rw [hinner]
    have e1 : s0 - (m : ℝ) * n1 = (s0 / n1 - m) * n1 := by field_simp
    rw [e1, abs_mul, abs_of_pos hn1pos, hm]
    have := mul_le_mul_of_nonneg_right (abs_sub_round (s0 / n1)) hn1pos.le
    linarith
  have hYn1 : Yr * n1 ≤ 2 := by rw [le_div_iff₀ hYpos] at hup; linarith
  have hkey : Yr ^ 2 * (n1 * n2) ≤ 2 := by
    rw [hn1, hn2]; rw [hn1] at hround hYn1
    exact REDUCE_key hYpos hdetR hround hYn1
  have hn2nn : 0 ≤ n2 := by rw [hn2]; positivity
  -- rpow facts
  have hp85 : 0 < Yr ^ ((8 : ℝ) / 5) := Real.rpow_pos_of_pos hYpos _
  have hn1p : 1 ≤ n1 * Yr ^ ((8 : ℝ) / 5) := by
    have hE : Yr ^ (-(8 : ℝ) / 5) = (Yr ^ ((8 : ℝ) / 5))⁻¹ := by
      rw [neg_div, Real.rpow_neg hYpos.le]
    rw [hE] at hlow
    have := mul_le_mul_of_nonneg_right hlow hp85.le
    rwa [inv_mul_cancel₀ hp85.ne'] at this
  have h45 : (Yr ^ ((4 : ℝ) / 5)) ^ 2 = Yr ^ ((8 : ℝ) / 5) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hYpos.le]; norm_num
  have h12 : (Yr ^ ((1 : ℝ) / 2)) ^ 2 = Yr := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hYpos.le]; norm_num
  have hY2n2 : Yr ^ 2 * n2 ≤ 2 * Yr ^ ((8 : ℝ) / 5) := by
    have hY2n2nn : 0 ≤ Yr ^ 2 * n2 := by positivity
    calc Yr ^ 2 * n2 ≤ Yr ^ 2 * n2 * (n1 * Yr ^ ((8 : ℝ) / 5)) := le_mul_of_one_le_right hY2n2nn hn1p
      _ = (Yr ^ 2 * (n1 * n2)) * Yr ^ ((8 : ℝ) / 5) := by ring
      _ ≤ 2 * Yr ^ ((8 : ℝ) / 5) := by gcongr
  have hY2n1 : Yr ^ 2 * n1 ≤ 2 * Yr := by
    calc Yr ^ 2 * n1 = Yr * (Yr * n1) := by ring
      _ ≤ Yr * 2 := by gcongr
      _ = 2 * Yr := by ring
  -- the box
  obtain ⟨RA, hRA⟩ : ∃ r : ℝ, r = Yr ^ 2 * (2097152 ^ 2 + 256) * n2 := ⟨_, rfl⟩
  obtain ⟨RB, hRB⟩ : ∃ r : ℝ, r = Yr ^ 2 * (2097152 ^ 2 + 256) * n1 := ⟨_, rfl⟩
  have hRA0 : 0 ≤ RA := by rw [hRA]; positivity
  have hRB0 : 0 ≤ RB := by rw [hRB]; positivity
  refine ⟨h2, -ℓ2, -h₁, ℓ₁, by linear_combination hdet2, ⌊Real.sqrt RA⌋₊, ⌊Real.sqrt RB⌋₊,
    ?_, ?_, ?_, ?_⟩
  · have hA2 := REDUCE_floor_sqrt_sq hRA0
    apply REDUCE_le_of_sq (Nat.cast_nonneg _) (by positivity)
    rw [mul_pow, h45]
    calc ((⌊Real.sqrt RA⌋₊ : ℕ) : ℝ) ^ 2 ≤ RA := hA2
      _ ≤ (10 ^ 13) ^ 2 * Yr ^ ((8 : ℝ) / 5) := by
        rw [hRA]
        calc Yr ^ 2 * (2097152 ^ 2 + 256) * n2 = (2097152 ^ 2 + 256) * (Yr ^ 2 * n2) := by ring
          _ ≤ (2097152 ^ 2 + 256) * (2 * Yr ^ ((8 : ℝ) / 5)) := by gcongr
          _ = ((2097152 ^ 2 + 256) * 2) * Yr ^ ((8 : ℝ) / 5) := by ring
          _ ≤ (10 ^ 13) ^ 2 * Yr ^ ((8 : ℝ) / 5) := by gcongr; norm_num
  · have hB2 := REDUCE_floor_sqrt_sq hRB0
    apply REDUCE_le_of_sq (Nat.cast_nonneg _) (by positivity)
    rw [mul_pow, h12]
    calc ((⌊Real.sqrt RB⌋₊ : ℕ) : ℝ) ^ 2 ≤ RB := hB2
      _ ≤ (10 ^ 13) ^ 2 * Yr := by
        rw [hRB]
        calc Yr ^ 2 * (2097152 ^ 2 + 256) * n1 = (2097152 ^ 2 + 256) * (Yr ^ 2 * n1) := by ring
          _ ≤ (2097152 ^ 2 + 256) * (2 * Yr) := by gcongr
          _ = ((2097152 ^ 2 + 256) * 2) * Yr := by ring
          _ ≤ (10 ^ 13) ^ 2 * Yr := by gcongr; norm_num
  · have hA2 := REDUCE_floor_sqrt_sq hRA0
    have hB2 := REDUCE_floor_sqrt_sq hRB0
    apply REDUCE_le_of_sq (by positivity) (by positivity)
    have hprod : RA * RB ≤ (10 ^ 13 * Yr) ^ 2 := by
      rw [hRA, hRB]
      have : Yr ^ 2 * (2097152 ^ 2 + 256) * n2 * (Yr ^ 2 * (2097152 ^ 2 + 256) * n1) =
          (2097152 ^ 2 + 256) ^ 2 * Yr ^ 2 * (Yr ^ 2 * (n1 * n2)) := by ring
      rw [this]
      have hY2 : 0 ≤ Yr ^ 2 := by positivity
      calc (2097152 ^ 2 + 256) ^ 2 * Yr ^ 2 * (Yr ^ 2 * (n1 * n2))
          ≤ (2097152 ^ 2 + 256) ^ 2 * Yr ^ 2 * 2 := by gcongr
        _ = ((2097152 ^ 2 + 256) ^ 2 * 2) * Yr ^ 2 := by ring
        _ ≤ (10 ^ 13) ^ 2 * Yr ^ 2 := by gcongr; norm_num
        _ = (10 ^ 13 * Yr) ^ 2 := by ring
    calc (((⌊Real.sqrt RA⌋₊ : ℕ) : ℝ) * ((⌊Real.sqrt RB⌋₊ : ℕ) : ℝ)) ^ 2
        = ((⌊Real.sqrt RA⌋₊ : ℕ) : ℝ) ^ 2 * ((⌊Real.sqrt RB⌋₊ : ℕ) : ℝ) ^ 2 := by ring
      _ ≤ RA * RB := mul_le_mul hA2 hB2 (by positivity) hRA0
      _ ≤ (10 ^ 13 * Yr) ^ 2 := hprod
  · intro ℓ h hl hh1 hh2
    obtain ⟨x, hx⟩ : ∃ r : ℝ, r = (ℓ : ℝ) / Yr := ⟨_, rfl⟩
    obtain ⟨y, hy⟩ : ∃ r : ℝ, r = (h : ℝ) + (ℓ : ℝ) * α := ⟨_, rfl⟩
    rw [← hy] at hh1 hh2
    have hreg := REDUCE_regionK α hYpos hx hy hl hh1 hh2
    have hxy0 : 0 ≤ x ^ 2 + y ^ 2 := by positivity
    have hY2 : 0 ≤ Yr ^ 2 := by positivity
    constructor
    · apply REDUCE_floor_sqrt
      have e1 : (((h2 * ℓ + -ℓ2 * h : ℤ)) : ℝ) = Yr * (x * v2 - y * u2) := by
        rw [hx, hy, hu2, hv2]; push_cast; field_simp; ring
      rw [e1, hRA]
      have hcs := REDUCE_det_sq_le x y u2 v2
      rw [← hn2] at hcs
      calc (Yr * (x * v2 - y * u2)) ^ 2 = Yr ^ 2 * (x * v2 - y * u2) ^ 2 := by ring
        _ ≤ Yr ^ 2 * ((x ^ 2 + y ^ 2) * n2) := by gcongr
        _ ≤ Yr ^ 2 * ((2097152 ^ 2 + 256) * n2) := by gcongr
        _ = Yr ^ 2 * (2097152 ^ 2 + 256) * n2 := by ring
    · apply REDUCE_floor_sqrt
      have e1 : (((-h₁ * ℓ + ℓ₁ * h : ℤ)) : ℝ) = Yr * (u1 * y - v1 * x) := by
        rw [hx, hy, hu1, hv1]; push_cast; field_simp; ring
      rw [e1, hRB]
      have hcs := REDUCE_det_sq_le u1 v1 x y
      rw [← hn1] at hcs
      calc (Yr * (u1 * y - v1 * x)) ^ 2 = Yr ^ 2 * (u1 * y - v1 * x) ^ 2 := by ring
        _ ≤ Yr ^ 2 * (n1 * (x ^ 2 + y ^ 2)) := by gcongr
        _ ≤ Yr ^ 2 * (n1 * (2097152 ^ 2 + 256)) := by gcongr
        _ = Yr ^ 2 * (2097152 ^ 2 + 256) * n1 := by ring

theorem lattice_boxK (Y : ℕ) (hY : 1 ≤ Y) (α : ℝ)
    (hdioph : ∀ l ∈ Finset.Icc 1 ⌊(Y : ℝ) ^ ((1 : ℝ) / 5)⌋₊,
      (Y : ℝ) ^ (-(7 : ℝ) / 10) < distInt ((l : ℝ) * α)) :
    ∃ a b c e : ℤ, a * e - b * c = 1 ∧ ∃ A' B' : ℕ,
      (A' : ℝ) ≤ 10 ^ 13 * (Y : ℝ) ^ ((4 : ℝ) / 5) ∧
      (B' : ℝ) ≤ 10 ^ 13 * (Y : ℝ) ^ ((1 : ℝ) / 2) ∧
      (A' : ℝ) * (B' : ℝ) ≤ 10 ^ 13 * (Y : ℝ) ∧
      ∀ ℓ h : ℤ, |(ℓ : ℝ)| ≤ 2097152 * (Y : ℝ) → 1 / 16 ≤ (h : ℝ) + (ℓ : ℝ) * α →
        (h : ℝ) + (ℓ : ℝ) * α ≤ 16 →
        |a * ℓ + b * h| ≤ (A' : ℤ) ∧ |c * ℓ + e * h| ≤ (B' : ℤ) := by
  obtain ⟨ℓ₁, h₁, hcop, hup, hlow⟩ := short_vector Y hY α hdioph
  exact reduced_basis_boxK Y hY α ℓ₁ h₁ hcop hup hlow

/-- LATOP helper: the unimodular map `(p₁, p₂) ↦ (a p₁ + b p₂, c p₁ + e p₂)` is injective. -/

theorem lattice_operatorK (Y : ℕ) (hY : 1 ≤ Y) (α : ℝ)
    (hdioph : ∀ l ∈ Finset.Icc 1 ⌊(Y : ℝ) ^ ((1 : ℝ) / 5)⌋₊,
      (Y : ℝ) ^ (-(7 : ℝ) / 10) < distInt ((l : ℝ) * α))
    (W : Finset (ℤ × ℤ)) (κ : ℤ × ℤ → ℤ × ℤ) (hκ : Set.InjOn κ (W : Set (ℤ × ℤ)))
    (hreg : ∀ w ∈ W, |((κ w).1 : ℝ)| ≤ 2097152 * (Y : ℝ) ∧
      1 / 16 ≤ ((κ w).2 : ℝ) + ((κ w).1 : ℝ) * α ∧ ((κ w).2 : ℝ) + ((κ w).1 : ℝ) * α ≤ 16)
    (n : ℤ × ℤ → ℤ × ℤ → ℤ)
    (hn : ∀ w ∈ W, ∀ w' ∈ W, n w w' = (κ w).1 * (κ w').2 - (κ w).2 * (κ w').1) :
    ∃ A' B' : ℕ,
      (A' : ℝ) ≤ 10 ^ 13 * (Y : ℝ) ^ ((4 : ℝ) / 5) ∧
      (B' : ℝ) ≤ 10 ^ 13 * (Y : ℝ) ^ ((1 : ℝ) / 2) ∧
      (A' : ℝ) * (B' : ℝ) ≤ 10 ^ 13 * (Y : ℝ) ∧
      ∀ ξ : ℝ, OpBound W (fun w w' => eZ ξ (n w w')) (Gbound A' B' ξ) := by
  obtain ⟨a, b, c, e, hdet, A', B', hA, hB, hAB, hbox⟩ := lattice_boxK Y hY α hdioph
  refine ⟨A', B', hA, hB, hAB, fun ξ => ?_⟩
  set μ : ℤ × ℤ → ℤ × ℤ := fun p => (a * p.1 + b * p.2, c * p.1 + e * p.2) with hμ
  have hμinj : Function.Injective μ := LATOP_unimod_injective hdet
  have hf : Set.InjOn (fun w => μ (κ w)) (W : Set (ℤ × ℤ)) := hμinj.comp_injOn hκ
  refine LATOP_opBound_of_injOn W (fun w => μ (κ w)) hf (fun w w' => eZ ξ (n w w'))
    (fun m m' => eZ ξ (m.1 * m'.2 - m.2 * m'.1)) ?_ (Gbound A' B' ξ) ?_
  · intro w hw w' hw'
    simp only [hμ]
    rw [hn w hw w' hw']
    congr 1
    linear_combination (-((κ w).1 * (κ w').2 - (κ w).2 * (κ w').1)) * hdet
  · refine tensor_box_bound A' B' _ ?_ ξ
    intro m hm
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨h1, h2, h3⟩ := hreg w hw
    exact hbox (κ w).1 (κ w).2 h1 h2 h3

/-! ## Positions, residue classes, cells -/

/-- The admissible positions: primitive, with `1 ≤ s τ(w) ≤ 16`. -/
def PosOK (W : Finset Point) (s r : ℝ) : Prop :=
  ∀ w ∈ W, Int.gcd w.1 w.2 = 1 ∧ 1 ≤ s * tau r w ∧ s * tau r w ≤ 16

/-- The analogue of `Wgood`: the positions of `W` in the class of `v` modulo `d`, with the
Diophantine test (G1). -/
def wgS (W : Finset Point) (Y d : ℕ) (r : ℝ) (v : Point) : Finset Point :=
  W.filter (fun w => (d : ℤ) ∣ (w.1 * v.2 - w.2 * v.1) ∧
    ∀ l ∈ Finset.Icc 1 ⌊(Y : ℝ) ^ ((1 : ℝ) / 5)⌋₊,
      (Y : ℝ) ^ (-(7 : ℝ) / 10) < distInt ((l : ℝ) * (d : ℝ) * rrel r w))

theorem mem_wgS {W : Finset Point} {Y d : ℕ} {r : ℝ} {v w : Point} (h : w ∈ wgS W Y d r v) :
    w ∈ W ∧ (d : ℤ) ∣ (w.1 * v.2 - w.2 * v.1) ∧
      ∀ l ∈ Finset.Icc 1 ⌊(Y : ℝ) ^ ((1 : ℝ) / 5)⌋₊,
        (Y : ℝ) ^ (-(7 : ℝ) / 10) < distInt ((l : ℝ) * (d : ℝ) * rrel r w) := by
  unfold wgS at h
  rw [Finset.mem_filter] at h
  exact ⟨h.1, h.2.1, h.2.2⟩

/-- The slope `w₂ / τ(w)`. -/
def slope (r : ℝ) (w : Point) : ℝ := (w.2 : ℝ) / tau r w

/-- The cell of slope width `4096 D Y`. -/
def cellW (D Y : ℕ) (r : ℝ) (w : Point) : ℤ := ⌊slope r w / (4096 * (D : ℝ) * (Y : ℝ))⌋

/-- Real-variable core of the region bound on two neighbouring cells. -/
theorem region_band_real (s τz τs τw w2 z2 ℓ h d D Y : ℝ)
    (hs : 1 ≤ s) (hsz1 : 1 ≤ s * τz) (hsz2 : s * τz ≤ 16)
    (hsw1 : 1 ≤ s * τw) (hsw2 : s * τw ≤ 16)
    (hD : 1 ≤ D) (hDd : D ≤ d) (hY : 1 ≤ Y)
    (hb : |w2 / τw - z2 / τz| ≤ 8192 * D * Y)
    (hdet : ℓ * d = τz * w2 - z2 * τw)
    (hτw : τw = h * τz + ℓ * d * τs) :
    |ℓ| ≤ 2097152 * Y ∧ 1 / 16 ≤ h + ℓ * (d * (τs / τz)) ∧ h + ℓ * (d * (τs / τz)) ≤ 16 := by
  have hs0 : 0 < s := by linarith
  have hτz : 0 < τz := by nlinarith
  have hτw0 : 0 < τw := by nlinarith
  have hd0 : 0 < d := by linarith
  have hτz16 : τz ≤ 16 := by nlinarith
  have hτw16 : τw ≤ 16 := by nlinarith
  have hrat : h + ℓ * (d * (τs / τz)) = τw / τz := by
    rw [hτw]; field_simp
  refine ⟨?_, ?_, ?_⟩
  · have hkey : ℓ * d = τz * τw * (w2 / τw - z2 / τz) := by
      rw [hdet]; field_simp
    have hτ : τz * τw ≤ 256 := by nlinarith
    have h1 : |ℓ * d| ≤ 256 * (8192 * D * Y) := by
      rw [hkey, abs_mul, abs_of_pos (mul_pos hτz hτw0)]
      exact mul_le_mul hτ hb (abs_nonneg _) (by norm_num)
    rw [abs_mul, abs_of_pos hd0] at h1
    have h2 : 256 * (8192 * D * Y) ≤ 2097152 * Y * d := by nlinarith
    exact le_of_mul_le_mul_right (h1.trans h2) hd0
  · rw [hrat, le_div_iff₀ hτz]; nlinarith
  · rw [hrat, div_le_iff₀ hτz]; nlinarith

/-- Lattice coordinates on a set of positions with slopes in a window of width `8192 D Y`. -/
theorem band_coords {W : Finset Point} {Y D d : ℕ} {s r : ℝ} {v : Point}
    (hW : PosOK W s r) (hY : 1 ≤ Y) (hD : 1 ≤ D) (hDd : D ≤ d) (hs : s ∈ Set.Icc (1 : ℝ) 16)
    (hv : Int.gcd v.1 v.2 = 1) (U : Finset Point) (hU : U ⊆ wgS W Y d r v)
    (hband : ∀ w ∈ U, ∀ z ∈ U, |slope r w - slope r z| ≤ 8192 * (D : ℝ) * (Y : ℝ))
    {zs : Point} (hzs : zs ∈ U) :
    (∀ l ∈ Finset.Icc 1 ⌊(Y : ℝ) ^ ((1 : ℝ) / 5)⌋₊,
        (Y : ℝ) ^ (-(7 : ℝ) / 10) < distInt ((l : ℝ) * ((d : ℝ) * rrel r zs))) ∧
    Set.InjOn (kap zs d) (U : Set (ℤ × ℤ)) ∧
    (∀ w ∈ U, |((kap zs d w).1 : ℝ)| ≤ 2097152 * (Y : ℝ) ∧
        1 / 16 ≤ ((kap zs d w).2 : ℝ) + ((kap zs d w).1 : ℝ) * ((d : ℝ) * rrel r zs) ∧
        ((kap zs d w).2 : ℝ) + ((kap zs d w).1 : ℝ) * ((d : ℝ) * rrel r zs) ≤ 16) ∧
    (∀ w ∈ U, ∀ w' ∈ U,
        (-(w.1 * w'.2 - w.2 * w'.1)) / (d : ℤ) =
          (kap zs d w).1 * (kap zs d w').2 - (kap zs d w).2 * (kap zs d w').1) := by
  have hd1 : 1 ≤ d := le_trans hD hDd
  have hdpos : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd1
  have hdne : (d : ℤ) ≠ 0 := hdpos.ne'
  obtain ⟨hzW, hdvz, hdioz⟩ := mem_wgS (hU hzs)
  have hgz := (hW zs hzW).1
  have hD0 := COORDS_det_wstar zs hgz
  have hdvw : ∀ w ∈ U, (d : ℤ) ∣ zs.1 * w.2 - zs.2 * w.1 :=
    fun w hw => dvd_det_of_primitive hv hdvz (mem_wgS (hU hw)).2.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro l hl
    rw [← mul_assoc]
    exact hdioz l hl
  · intro w hw w' hw' heq
    have e1 := congrArg Prod.fst heq
    have e2 := congrArg Prod.snd heq
    simp only [kap] at e1 e2
    have hq : zs.1 * w.2 - zs.2 * w.1 = zs.1 * w'.2 - zs.2 * w'.1 := by
      rw [← Int.ediv_mul_cancel (hdvw w hw), ← Int.ediv_mul_cancel (hdvw w' hw'), e1]
    obtain ⟨a1, a2⟩ := COORDS_decomp zs w hD0
    obtain ⟨b1, b2⟩ := COORDS_decomp zs w' hD0
    refine Prod.ext ?_ ?_
    · linear_combination a1 - b1 + zs.1 * e2 + (wstar zs).1 * hq
    · linear_combination a2 - b2 + zs.2 * e2 + (wstar zs).2 * hq
  · intro w hw
    have hwW := (mem_wgS (hU hw)).1
    obtain ⟨-, hsw1, hsw2⟩ := hW w hwW
    have hb := hband w hw zs hzs
    have hℓ := Int.ediv_mul_cancel (hdvw w hw)
    obtain ⟨a1, a2⟩ := COORDS_decomp zs w hD0
    rw [← hℓ] at a1 a2
    simp only [kap]
    generalize (zs.1 * w.2 - zs.2 * w.1) / (d : ℤ) = ℓ at hℓ a1 a2 ⊢
    generalize w.1 * (wstar zs).2 - w.2 * (wstar zs).1 = h at a1 a2 ⊢
    have a1R : (w.1 : ℝ) = (h : ℝ) * zs.1 + (ℓ : ℝ) * (d : ℝ) * ((wstar zs).1 : ℝ) := by
      exact_mod_cast a1
    have a2R : (w.2 : ℝ) = (h : ℝ) * zs.2 + (ℓ : ℝ) * (d : ℝ) * ((wstar zs).2 : ℝ) := by
      exact_mod_cast a2
    have hℓR : (ℓ : ℝ) * (d : ℝ) = (zs.1 : ℝ) * w.2 - (zs.2 : ℝ) * w.1 := by
      exact_mod_cast hℓ
    have hrrel : rrel r zs = (((wstar zs).1 : ℝ) + r * ((wstar zs).2 : ℝ)) / tau r zs := by
      simp only [rrel, wstar, tau]; push_cast; ring
    rw [hrrel]
    unfold slope at hb
    refine region_band_real s (tau r zs) (((wstar zs).1 : ℝ) + r * ((wstar zs).2 : ℝ))
      (tau r w) (w.2 : ℝ) (zs.2 : ℝ) (ℓ : ℝ) (h : ℝ) (d : ℝ) (D : ℝ) (Y : ℝ)
      hs.1 (hW zs hzW).2.1 (hW zs hzW).2.2 hsw1 hsw2 (by exact_mod_cast hD)
      (by exact_mod_cast hDd) (by exact_mod_cast hY) hb ?_ ?_
    · rw [hℓR]; unfold tau; ring
    · unfold tau; rw [a1R, a2R]; ring
  · intro w hw w' hw'
    have hℓ := Int.ediv_mul_cancel (hdvw w hw)
    have hℓ' := Int.ediv_mul_cancel (hdvw w' hw')
    simp only [kap]
    generalize (zs.1 * w.2 - zs.2 * w.1) / (d : ℤ) = ℓ at hℓ ⊢
    generalize (zs.1 * w'.2 - zs.2 * w'.1) / (d : ℤ) = ℓ' at hℓ' ⊢
    have key : -(w.1 * w'.2 - w.2 * w'.1) = (d : ℤ) *
        (ℓ * (w'.1 * (wstar zs).2 - w'.2 * (wstar zs).1) -
          (w.1 * (wstar zs).2 - w.2 * (wstar zs).1) * ℓ') := by
      linear_combination (w.1 * w'.2 - w.2 * w'.1) * hD0 -
        (w'.1 * (wstar zs).2 - w'.2 * (wstar zs).1) * hℓ +
        (w.1 * (wstar zs).2 - w.2 * (wstar zs).1) * hℓ'
    rw [key, Int.mul_ediv_cancel_left _ hdne]

/-- The minor-arc kernel bound on a set of positions in one slope window (forked from
`ChowlaRUON.W_theta_operator_bound`). -/
theorem band_theta_bound (ψ : ℝ → ℝ) {Kψ : ℝ} (hKψ0 : 0 < Kψ) (hKψ : PsiFourierProp ψ Kψ)
    {W : Finset Point} {Y D d : ℕ} {s r P : ℝ} {v : Point}
    (hW : PosOK W s r) (hY : 1 ≤ Y) (hP : 1 ≤ P) (hPY : 2 * P ≤ (Y : ℝ)) (hD : 1 ≤ D)
    (hDd : D ≤ d) (hs : s ∈ Set.Icc (1 : ℝ) 16) (hv : Int.gcd v.1 v.2 = 1)
    (U : Finset Point) (hU : U ⊆ wgS W Y d r v)
    (hband : ∀ w ∈ U, ∀ z ∈ U, |slope r w - slope r z| ≤ 8192 * (D : ℝ) * (Y : ℝ))
    (θ : ℝ) (hθ : θ ∈ marc P (Y : ℝ)) :
    OpBound U
      (fun w w' => ((ψ ((((-(w.1 * w'.2 - w.2 * w'.1)) / (d : ℤ) : ℤ) : ℝ) / (Y : ℝ)) : ℝ) : ℂ) *
        eZ θ ((-(w.1 * w'.2 - w.2 * w'.1)) / (d : ℤ)))
      (Kψ * (230 * 10 ^ 13 * (Y : ℝ) * (1 / P + (Y : ℝ) ^ (-(1 : ℝ) / 10)) *
        (Real.log (Y : ℝ) + 1))) := by
  have hYr : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
  have hYpos : (0 : ℝ) < (Y : ℝ) := by linarith
  have hPpos : (0 : ℝ) < P := by linarith
  rcases U.eq_empty_or_nonempty with hWe | ⟨zs, hzs⟩
  · exact OpBound.of_empty hWe _ _
  obtain ⟨hdioph, hinj, hreg, hnform⟩ := band_coords hW hY hD hDd hs hv U hU hband hzs
  obtain ⟨A', B', hA', hB', hAB', hop⟩ := lattice_operatorK Y hY ((d : ℝ) * rrel r zs) hdioph
    U (kap zs d) hinj hreg
    (fun w w' => (-(w.1 * w'.2 - w.2 * w'.1)) / (d : ℤ)) hnform
  have hy : 0 ≤ (Y : ℝ) ^ (-(1 : ℝ) / 10) := Real.rpow_nonneg hYpos.le _
  have hl : 0 ≤ Real.log (Y : ℝ) := Real.log_nonneg hYr
  have hinvP : 0 < 1 / P := one_div_pos.mpr hPpos
  have hEnn : 0 ≤ 200 * 10 ^ 13 * (Y : ℝ) * (1 / P + (Y : ℝ) ^ (-(1 : ℝ) / 10)) *
      (Real.log (Y : ℝ) + 1) :=
    mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)
  have hN1 : ∀ ξ : ℝ, |ξ - θ| ≤ (P / 2) / (Y : ℝ) →
      OpBound U (fun w w' => eZ ξ ((-(w.1 * w'.2 - w.2 * w'.1)) / (d : ℤ)))
        (200 * 10 ^ 13 * (Y : ℝ) * (1 / P + (Y : ℝ) ^ (-(1 : ℝ) / 10)) *
          (Real.log (Y : ℝ) + 1)) := by
    intro ξ hξ
    have hv' : |(ξ - θ) * (Y : ℝ)| ≤ P / 2 := by
      rw [abs_mul, abs_of_pos hYpos]
      rw [le_div_iff₀ hYpos] at hξ
      exact hξ
    obtain ⟨q, c, hq1, hq2, hcop, happrox⟩ := minor_arc_dirichlet hP hPY hθ hv'
    have hξeq : θ + (ξ - θ) * (Y : ℝ) / (Y : ℝ) = ξ := by
      rw [mul_div_assoc, div_self hYpos.ne', mul_one]
      ring
    rw [hξeq] at happrox
    exact (hop ξ).mono
      (Gbound_minor (K := 10 ^ 13) (by norm_num) hP hY hA' hB' hAB' hq1 hq2 hcop happrox)
  have hN2 : ∀ ξ : ℝ, OpBound U
      (fun w w' => eZ ξ ((-(w.1 * w'.2 - w.2 * w'.1)) / (d : ℤ))) (15 * 10 ^ 13 * (Y : ℝ)) :=
    fun ξ => (hop ξ).mono (Gbound_trivial (K := 10 ^ 13) (by norm_num) hY hA' hB' hAB' ξ)
  have hmain := hKψ U
    (fun w w' => (-(w.1 * w'.2 - w.2 * w'.1)) / (d : ℤ)) (Y : ℝ) θ (P / 2)
    (200 * 10 ^ 13 * (Y : ℝ) * (1 / P + (Y : ℝ) ^ (-(1 : ℝ) / 10)) * (Real.log (Y : ℝ) + 1))
    (15 * 10 ^ 13 * (Y : ℝ)) hYpos (by linarith) hEnn (by positivity) hN1 hN2
  refine hmain.mono ?_
  refine mul_le_mul_of_nonneg_left ?_ hKψ0.le
  have key : 1 / P ≤ (1 / P + (Y : ℝ) ^ (-(1 : ℝ) / 10)) * (Real.log (Y : ℝ) + 1) := by
    nlinarith [mul_nonneg hinvP.le hl, mul_nonneg hy hl]
  have hdiv : 15 * 10 ^ 13 * (Y : ℝ) / (P / 2) = 30 * 10 ^ 13 * (Y : ℝ) * (1 / P) := by
    field_simp
    ring
  rw [hdiv]
  have hYP := mul_le_mul_of_nonneg_left key (by positivity : (0 : ℝ) ≤ 30 * 10 ^ 13 * (Y : ℝ))
  linarith [hYP]

theorem floor_close {x y : ℝ} (h : |x - y| < 1) : |⌊x⌋ - ⌊y⌋| ≤ 1 := by
  have h1 := Int.floor_le x
  have h2 := Int.lt_floor_add_one x
  have h3 := Int.floor_le y
  have h4 := Int.lt_floor_add_one y
  rcases abs_lt.mp h with ⟨h5, h6⟩
  have e1 : ((⌊x⌋ - ⌊y⌋ : ℤ) : ℝ) < 2 := by push_cast; linarith
  have e2 : (-2 : ℝ) < ((⌊x⌋ - ⌊y⌋ : ℤ) : ℝ) := by push_cast; linarith
  have f1 : ⌊x⌋ - ⌊y⌋ < 2 := by exact_mod_cast e1
  have f2 : -2 < ⌊x⌋ - ⌊y⌋ := by exact_mod_cast e2
  rw [abs_le]; constructor <;> omega

/-- The banded minor-arc kernel bound on all of `wgS`. -/
theorem wg_theta_bound (ψ : ℝ → ℝ) {Kψ : ℝ} (hKψ0 : 0 < Kψ) (hKψ : PsiFourierProp ψ Kψ)
    (hψ0 : ∀ u, 5 ≤ |u| → ψ u = 0)
    {W : Finset Point} {Y D d : ℕ} {s r P : ℝ} {v : Point}
    (hW : PosOK W s r) (hY : 1 ≤ Y) (hP : 1 ≤ P) (hPY : 2 * P ≤ (Y : ℝ)) (hD : 1 ≤ D)
    (hDd : D ≤ d) (hd2 : d < 2 * D) (hs : s ∈ Set.Icc (1 : ℝ) 16) (hv : Int.gcd v.1 v.2 = 1)
    (θ : ℝ) (hθ : θ ∈ marc P (Y : ℝ)) :
    OpBound (wgS W Y d r v)
      (fun w w' => ((ψ ((((-(w.1 * w'.2 - w.2 * w'.1)) / (d : ℤ) : ℤ) : ℝ) / (Y : ℝ)) : ℝ) : ℂ) *
        eZ θ ((-(w.1 * w'.2 - w.2 * w'.1)) / (d : ℤ)))
      (3 * (Kψ * (230 * 10 ^ 13 * (Y : ℝ) * (1 / P + (Y : ℝ) ^ (-(1 : ℝ) / 10)) *
        (Real.log (Y : ℝ) + 1)))) := by
  set S := wgS W Y d r v with hSdef
  have hYr : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
  have hDr : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hB : (0 : ℝ) < 4096 * (D : ℝ) * (Y : ℝ) := by positivity
  have hτpos : ∀ w ∈ S, 1 / 16 ≤ tau r w := by
    intro w hw
    obtain ⟨-, h1, h2⟩ := hW w (mem_wgS hw).1
    have hs0 : 0 < s := by linarith [hs.1]
    have hτ0 : 0 < tau r w := by
      by_contra hc
      push_neg at hc
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hs0.le hc]
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 16)]
    nlinarith [mul_le_mul_of_nonneg_right hs.2 hτ0.le]
  have hy : 0 ≤ (Y : ℝ) ^ (-(1 : ℝ) / 10) := Real.rpow_nonneg (by linarith) _
  have hl : 0 ≤ Real.log (Y : ℝ) := Real.log_nonneg hYr
  have hNnn : 0 ≤ Kψ * (230 * 10 ^ 13 * (Y : ℝ) * (1 / P + (Y : ℝ) ^ (-(1 : ℝ) / 10)) *
      (Real.log (Y : ℝ) + 1)) := by
    have : 0 < 1 / P := one_div_pos.mpr (by linarith)
    positivity
  -- the slope difference is the determinant over `τ τ'`
  have hslope : ∀ w ∈ S, ∀ z ∈ S, slope r w - slope r z =
      -((w.1 * z.2 - w.2 * z.1 : ℤ) : ℝ) / (tau r w * tau r z) := by
    intro w hw z hz
    have h1 := hτpos w hw
    have h2 := hτpos z hz
    have hw0 : tau r w ≠ 0 := by linarith
    have hz0 : tau r z ≠ 0 := by linarith
    unfold slope
    rw [div_sub_div _ _ hw0 hz0]
    congr 1
    unfold tau
    push_cast
    ring
  have hτprod : ∀ w ∈ S, ∀ z ∈ S, 1 / 256 ≤ tau r w * tau r z := by
    intro w hw z hz
    have h1 := hτpos w hw
    have h2 := hτpos z hz
    nlinarith
  have hband : ∀ w ∈ S, ∀ w' ∈ S,
      ((ψ ((((-(w.1 * w'.2 - w.2 * w'.1)) / (d : ℤ) : ℤ) : ℝ) / (Y : ℝ)) : ℝ) : ℂ) *
        eZ θ ((-(w.1 * w'.2 - w.2 * w'.1)) / (d : ℤ)) ≠ 0 →
      |cellW D Y r w - cellW D Y r w'| ≤ 1 := by
    intro w hw w' hw' hne
    have hψne : ψ ((((-(w.1 * w'.2 - w.2 * w'.1)) / (d : ℤ) : ℤ) : ℝ) / (Y : ℝ)) ≠ 0 := by
      intro h0; apply hne; rw [h0]; simp
    have hsmall : |((((-(w.1 * w'.2 - w.2 * w'.1)) / (d : ℤ) : ℤ) : ℝ) / (Y : ℝ))| < 5 := by
      by_contra hc
      exact hψne (hψ0 _ (not_lt.mp hc))
    have hdv : (d : ℤ) ∣ w.1 * w'.2 - w.2 * w'.1 :=
      dvd_det_of_primitive hv (mem_wgS hw).2.1 (mem_wgS hw').2.1
    obtain ⟨n, hn⟩ := hdv
    have hd0 : (0 : ℤ) < d := by exact_mod_cast (lt_of_lt_of_le (by norm_num) (le_trans hD hDd) : 0 < d)
    have hq : (-(w.1 * w'.2 - w.2 * w'.1)) / (d : ℤ) = -n := by
      rw [hn, show -((d : ℤ) * n) = (d : ℤ) * (-n) by ring, Int.mul_ediv_cancel_left _ hd0.ne']
    rw [hq] at hsmall
    have hYpos : (0 : ℝ) < (Y : ℝ) := by linarith
    rw [abs_div, abs_of_pos hYpos, div_lt_iff₀ hYpos] at hsmall
    have hdetR : ((w.1 * w'.2 - w.2 * w'.1 : ℤ) : ℝ) = (d : ℝ) * (n : ℝ) := by
      rw [hn]; push_cast; ring
    have hdR : (d : ℝ) < 2 * (D : ℝ) := by exact_mod_cast hd2
    have hdR0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd0
    have hn' : |(n : ℝ)| < 5 * (Y : ℝ) := by
      have : |((-n : ℤ) : ℝ)| = |(n : ℝ)| := by push_cast; exact abs_neg _
      rw [← this]; exact hsmall
    have hdet : |((w.1 * w'.2 - w.2 * w'.1 : ℤ) : ℝ)| ≤ 10 * (D : ℝ) * (Y : ℝ) := by
      rw [hdetR, abs_mul, abs_of_pos hdR0]
      nlinarith [abs_nonneg (n : ℝ)]
    have hsd : |slope r w - slope r w'| ≤ 2560 * (D : ℝ) * (Y : ℝ) := by
      have hpp : 0 < tau r w * tau r w' := by linarith [hτprod w hw w' hw']
      rw [hslope w hw w' hw', abs_div, abs_neg, abs_of_pos hpp, div_le_iff₀ hpp]
      have hdn := abs_nonneg ((w.1 * w'.2 - w.2 * w'.1 : ℤ) : ℝ)
      nlinarith [hτprod w hw w' hw']
    apply floor_close
    rw [← sub_div, abs_div, abs_of_pos hB, div_lt_one hB]
    nlinarith
  have hloc : ∀ m : ℤ, KcShiftTII.C1.OpBound
      (S.filter (fun w => cellW D Y r w = m ∨ cellW D Y r w = m + 1))
      (fun w w' => ((ψ ((((-(w.1 * w'.2 - w.2 * w'.1)) / (d : ℤ) : ℤ) : ℝ) / (Y : ℝ)) : ℝ) : ℂ) *
        eZ θ ((-(w.1 * w'.2 - w.2 * w'.1)) / (d : ℤ)))
      (Kψ * (230 * 10 ^ 13 * (Y : ℝ) * (1 / P + (Y : ℝ) ^ (-(1 : ℝ) / 10)) *
        (Real.log (Y : ℝ) + 1))) := by
    intro m
    have hrange : ∀ w ∈ S.filter (fun w => cellW D Y r w = m ∨ cellW D Y r w = m + 1),
        (m : ℝ) ≤ slope r w / (4096 * (D : ℝ) * (Y : ℝ)) ∧
          slope r w / (4096 * (D : ℝ) * (Y : ℝ)) < (m : ℝ) + 2 := by
      intro w hw
      have hc := (Finset.mem_filter.mp hw).2
      have h1 := Int.floor_le (slope r w / (4096 * (D : ℝ) * (Y : ℝ)))
      have h2 := Int.lt_floor_add_one (slope r w / (4096 * (D : ℝ) * (Y : ℝ)))
      unfold cellW at hc
      rcases hc with hc | hc <;> rw [hc] at h1 h2 <;> push_cast at h1 h2 <;>
        constructor <;> linarith
    have hU : S.filter (fun w => cellW D Y r w = m ∨ cellW D Y r w = m + 1) ⊆ wgS W Y d r v :=
      Finset.filter_subset _ _
    have hb : ∀ w ∈ S.filter (fun w => cellW D Y r w = m ∨ cellW D Y r w = m + 1),
        ∀ z ∈ S.filter (fun w => cellW D Y r w = m ∨ cellW D Y r w = m + 1),
        |slope r w - slope r z| ≤ 8192 * (D : ℝ) * (Y : ℝ) := by
      intro w hw z hz
      obtain ⟨a1, a2⟩ := hrange w hw
      obtain ⟨b1, b2⟩ := hrange z hz
      have e : slope r w - slope r z =
          (slope r w / (4096 * (D : ℝ) * (Y : ℝ)) - slope r z / (4096 * (D : ℝ) * (Y : ℝ))) *
            (4096 * (D : ℝ) * (Y : ℝ)) := by
        field_simp
      rw [e, abs_mul, abs_of_pos hB]
      have : |slope r w / (4096 * (D : ℝ) * (Y : ℝ)) - slope r z / (4096 * (D : ℝ) * (Y : ℝ))|
          ≤ 2 := by
        rw [abs_le]; constructor <;> linarith
      nlinarith
    exact band_theta_bound ψ hKψ0 hKψ hW hY hP hPY hD hDd hs hv _ hU hb θ hθ
  exact KcShiftTII.C1.opBound_banded S _ _ hNnn (cellW D Y r) hband hloc

end

end KcThm26.CM.KSC
