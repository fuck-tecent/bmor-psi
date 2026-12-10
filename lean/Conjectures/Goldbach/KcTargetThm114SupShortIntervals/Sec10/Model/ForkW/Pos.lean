import Mathlib
import Conjectures.Goldbach.ChowlaRelativeMomentContraction

/-! Section 10, block (a1): the position set of the model as a general predicate `pos`.
The sets `Wgood` of ChowlaRelativeUnlinkedOperatorNorm fix the positions by the row
`1 ≤ t₀ τ(w) - ν₀ w₂ ≤ 2`, which none of their bounds uses; here that row is replaced by
`pos w`. The bounds below are copied from that module and from ChowlaRelativeMomentContraction
(Wgood_coords, W_theta_operator_bound, wgood_line_card, wgood_full_card) with this change. -/

namespace KcThm26.CM.GW

noncomputable section

open ChowlaRUON ChowlaRMC Classical

/-- `Wgood` with the position row replaced by the predicate `pos`. -/
def WgoodP (pos : Point → Prop) (Y D d : ℕ) (s r : ℝ) (v : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (-Wbd D Y) (Wbd D Y)) ×ˢ (Finset.Icc (-Wbd D Y) (Wbd D Y))).filter
    (fun w =>
      Int.gcd w.1 w.2 = 1 ∧
      1 ≤ s * ((w.1 : ℝ) + r * (w.2 : ℝ)) ∧
      s * ((w.1 : ℝ) + r * (w.2 : ℝ)) ≤ 16 ∧
      pos w ∧
      (d : ℤ) ∣ (w.1 * v.2 - w.2 * v.1) ∧
      (∀ l ∈ Finset.Icc 1 ⌊(Y : ℝ) ^ ((1 : ℝ) / 5)⌋₊,
        (Y : ℝ) ^ (-(7 : ℝ) / 10) < distInt ((l : ℝ) * (d : ℝ) * rrel r w)))

/-- The position row of `Wgood`. -/
def tRow (H M N₀ Y D : ℕ) (s t₀ r : ℝ) (w : Point) : Prop :=
  1 ≤ t₀ * ((w.1 : ℝ) + r * (w.2 : ℝ)) -
      ((H : ℝ) / (((D * Y * M : ℕ) : ℝ) * (N₀ : ℝ) * s)) * (w.2 : ℝ) ∧
    t₀ * ((w.1 : ℝ) + r * (w.2 : ℝ)) -
      ((H : ℝ) / (((D * Y * M : ℕ) : ℝ) * (N₀ : ℝ) * s)) * (w.2 : ℝ) ≤ 2

theorem Wgood_eq_P (H M N₀ Y D d : ℕ) (s t₀ r : ℝ) (v : ℤ × ℤ) :
    Wgood H M N₀ Y D d s t₀ r v = WgoodP (tRow H M N₀ Y D s t₀ r) Y D d s r v := by
  ext w
  simp only [Wgood, WgoodP, tRow, Finset.mem_filter, and_assoc]

theorem COORDS_memP {pos : Point → Prop} {Y D d : ℕ} {s r : ℝ} {v w : ℤ × ℤ}
    (hw : w ∈ WgoodP pos Y D d s r v) :
    -Wbd D Y ≤ w.1 ∧ w.1 ≤ Wbd D Y ∧ -Wbd D Y ≤ w.2 ∧ w.2 ≤ Wbd D Y ∧
    Int.gcd w.1 w.2 = 1 ∧ 1 ≤ s * ((w.1 : ℝ) + r * (w.2 : ℝ)) ∧
    s * ((w.1 : ℝ) + r * (w.2 : ℝ)) ≤ 16 ∧ (d : ℤ) ∣ (w.1 * v.2 - w.2 * v.1) ∧
    (∀ l ∈ Finset.Icc 1 ⌊(Y : ℝ) ^ ((1 : ℝ) / 5)⌋₊,
        (Y : ℝ) ^ (-(7 : ℝ) / 10) < distInt ((l : ℝ) * (d : ℝ) * rrel r w)) := by
  unfold WgoodP at hw
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hw
  obtain ⟨⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩, hg, hs1, hs2, -, hdv, hdio⟩ := hw
  exact ⟨a1, a2, b1, b2, hg, hs1, hs2, hdv, hdio⟩

theorem Wgood_coordsP {pos : Point → Prop} {Y D d : ℕ} {s r : ℝ} {v : ℤ × ℤ}
    (hY : 1 ≤ Y) (hD : 1 ≤ D) (hDd : D ≤ d) (hs : s ∈ Set.Icc (1 : ℝ) 16)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hv : Int.gcd v.1 v.2 = 1)
    {zs : ℤ × ℤ} (hzs : zs ∈ WgoodP pos Y D d s r v) :
    (∀ l ∈ Finset.Icc 1 ⌊(Y : ℝ) ^ ((1 : ℝ) / 5)⌋₊,
        (Y : ℝ) ^ (-(7 : ℝ) / 10) < distInt ((l : ℝ) * ((d : ℝ) * rrel r zs))) ∧
    Set.InjOn (kap zs d) (WgoodP pos Y D d s r v : Set (ℤ × ℤ)) ∧
    (∀ w ∈ WgoodP pos Y D d s r v,
        |((kap zs d w).1 : ℝ)| ≤ 17280 * (Y : ℝ) ∧
        1 / 16 ≤ ((kap zs d w).2 : ℝ) + ((kap zs d w).1 : ℝ) * ((d : ℝ) * rrel r zs) ∧
        ((kap zs d w).2 : ℝ) + ((kap zs d w).1 : ℝ) * ((d : ℝ) * rrel r zs) ≤ 16) ∧
    (∀ w ∈ WgoodP pos Y D d s r v, ∀ w' ∈ WgoodP pos Y D d s r v,
        (-(w.1 * w'.2 - w.2 * w'.1)) / (d : ℤ) =
          (kap zs d w).1 * (kap zs d w').2 - (kap zs d w).2 * (kap zs d w').1) := by
  have hd1 : 1 ≤ d := le_trans hD hDd
  have hdpos : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd1
  have hdne : (d : ℤ) ≠ 0 := hdpos.ne'
  obtain ⟨-, -, hz2l, hz2u, hgz, -, -, hdvz, hdioz⟩ := COORDS_memP hzs
  have hD0 := COORDS_det_wstar zs hgz
  have hdvw : ∀ w ∈ WgoodP pos Y D d s r v, (d : ℤ) ∣ zs.1 * w.2 - zs.2 * w.1 :=
    fun w hw => dvd_det_of_primitive hv hdvz (COORDS_memP hw).2.2.2.2.2.2.2.1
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
    obtain ⟨-, -, hw2l, hw2u, -, hsw1, hsw2, -, -⟩ := COORDS_memP hw
    have hℓ := Int.ediv_mul_cancel (hdvw w hw)
    obtain ⟨a1, a2⟩ := COORDS_decomp zs w hD0
    rw [← hℓ] at a1 a2
    simp only [kap]
    generalize (zs.1 * w.2 - zs.2 * w.1) / (d : ℤ) = ℓ at hℓ a1 a2 ⊢
    generalize w.1 * (wstar zs).2 - w.2 * (wstar zs).1 = h at a1 a2 ⊢
    have hWR : ((Wbd D Y : ℤ) : ℝ) = 520 * (D : ℝ) * (Y : ℝ) + 20 := by
      simp only [Wbd]; push_cast; ring
    have habs : ∀ x : ℤ, -Wbd D Y ≤ x → x ≤ Wbd D Y →
        |(x : ℝ)| ≤ 520 * (D : ℝ) * (Y : ℝ) + 20 := by
      intro x hx1 hx2
      rw [← hWR, abs_le]
      constructor
      · have := (Int.cast_le (R := ℝ)).mpr hx1
        push_cast at this
        linarith
      · exact_mod_cast hx2
    have a1R : (w.1 : ℝ) = (h : ℝ) * zs.1 + (ℓ : ℝ) * (d : ℝ) * ((wstar zs).1 : ℝ) := by
      exact_mod_cast a1
    have a2R : (w.2 : ℝ) = (h : ℝ) * zs.2 + (ℓ : ℝ) * (d : ℝ) * ((wstar zs).2 : ℝ) := by
      exact_mod_cast a2
    have hℓR : (ℓ : ℝ) * (d : ℝ) = (zs.1 : ℝ) * w.2 - (zs.2 : ℝ) * w.1 := by
      exact_mod_cast hℓ
    have hrrel : rrel r zs = (((wstar zs).1 : ℝ) + r * ((wstar zs).2 : ℝ)) /
        ((zs.1 : ℝ) + r * (zs.2 : ℝ)) := by
      simp only [rrel, wstar]; push_cast; ring
    rw [hrrel]
    refine COORDS_region_real s ((zs.1 : ℝ) + r * (zs.2 : ℝ))
      (((wstar zs).1 : ℝ) + r * ((wstar zs).2 : ℝ)) ((w.1 : ℝ) + r * (w.2 : ℝ))
      (w.2 : ℝ) (zs.2 : ℝ) (ℓ : ℝ) (h : ℝ) (d : ℝ) (D : ℝ) (Y : ℝ)
      hs.1 ?_ ?_ hsw1 hsw2 (by exact_mod_cast hD) (by exact_mod_cast hDd)
      (by exact_mod_cast hY) (habs _ hw2l hw2u) (habs _ hz2l hz2u) ?_ ?_
    · exact (COORDS_memP hzs).2.2.2.2.2.1
    · exact (COORDS_memP hzs).2.2.2.2.2.2.1
    · rw [hℓR]; ring
    · rw [a1R, a2R]; ring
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

theorem W_theta_operator_boundP (ψ : ℝ → ℝ) {Kψ : ℝ} (hKψ0 : 0 < Kψ)
    (hKψ : PsiFourierProp ψ Kψ)
    {pos : Point → Prop} {Y D d : ℕ} {s r P : ℝ} {v : ℤ × ℤ}
    (hY : 1 ≤ Y) (hP : 1 ≤ P) (hPY : 2 * P ≤ (Y : ℝ)) (hD : 1 ≤ D) (hDd : D ≤ d)
    (hs : s ∈ Set.Icc (1 : ℝ) 16) (hr : r ∈ Set.Icc (0 : ℝ) 1) (hv : Int.gcd v.1 v.2 = 1)
    (θ : ℝ) (hθ : θ ∈ marc P (Y : ℝ)) :
    OpBound (WgoodP pos Y D d s r v)
      (fun w w' => ((ψ ((((-(w.1 * w'.2 - w.2 * w'.1)) / (d : ℤ) : ℤ) : ℝ) / (Y : ℝ)) : ℝ) : ℂ) *
        eZ θ ((-(w.1 * w'.2 - w.2 * w'.1)) / (d : ℤ)))
      (Kψ * (230 * 10 ^ 12 * (Y : ℝ) * (1 / P + (Y : ℝ) ^ (-(1 : ℝ) / 10)) *
        (Real.log (Y : ℝ) + 1))) := by
  have hYr : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
  have hYpos : (0 : ℝ) < (Y : ℝ) := by linarith
  have hPpos : (0 : ℝ) < P := by linarith
  rcases (WgoodP pos Y D d s r v).eq_empty_or_nonempty with hWe | ⟨zs, hzs⟩
  · exact OpBound.of_empty hWe _ _
  obtain ⟨hdioph, hinj, hreg, hnform⟩ := Wgood_coordsP (pos := pos)
    hY hD hDd hs hr hv hzs
  obtain ⟨A', B', hA', hB', hAB', hop⟩ := lattice_operator Y hY ((d : ℝ) * rrel r zs) hdioph
    (WgoodP pos Y D d s r v) (kap zs d) hinj hreg
    (fun w w' => (-(w.1 * w'.2 - w.2 * w'.1)) / (d : ℤ)) hnform
  have hy : 0 ≤ (Y : ℝ) ^ (-(1 : ℝ) / 10) := Real.rpow_nonneg hYpos.le _
  have hl : 0 ≤ Real.log (Y : ℝ) := Real.log_nonneg hYr
  have hinvP : 0 < 1 / P := one_div_pos.mpr hPpos
  have hP0 : P ≠ 0 := hPpos.ne'
  have hEnn : 0 ≤ 200 * 10 ^ 12 * (Y : ℝ) * (1 / P + (Y : ℝ) ^ (-(1 : ℝ) / 10)) *
      (Real.log (Y : ℝ) + 1) :=
    mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)
  have hN1 : ∀ ξ : ℝ, |ξ - θ| ≤ (P / 2) / (Y : ℝ) →
      OpBound (WgoodP pos Y D d s r v)
        (fun w w' => eZ ξ ((-(w.1 * w'.2 - w.2 * w'.1)) / (d : ℤ)))
        (200 * 10 ^ 12 * (Y : ℝ) * (1 / P + (Y : ℝ) ^ (-(1 : ℝ) / 10)) *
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
      (Gbound_minor (K := 10 ^ 12) (by norm_num) hP hY hA' hB' hAB' hq1 hq2 hcop happrox)
  have hN2 : ∀ ξ : ℝ, OpBound (WgoodP pos Y D d s r v)
      (fun w w' => eZ ξ ((-(w.1 * w'.2 - w.2 * w'.1)) / (d : ℤ))) (15 * 10 ^ 12 * (Y : ℝ)) :=
    fun ξ => (hop ξ).mono (Gbound_trivial (K := 10 ^ 12) (by norm_num) hY hA' hB' hAB' ξ)
  have hmain := hKψ (WgoodP pos Y D d s r v)
    (fun w w' => (-(w.1 * w'.2 - w.2 * w'.1)) / (d : ℤ)) (Y : ℝ) θ (P / 2)
    (200 * 10 ^ 12 * (Y : ℝ) * (1 / P + (Y : ℝ) ^ (-(1 : ℝ) / 10)) * (Real.log (Y : ℝ) + 1))
    (15 * 10 ^ 12 * (Y : ℝ)) hYpos (by linarith) hEnn (by positivity) hN1 hN2
  refine hmain.mono ?_
  refine mul_le_mul_of_nonneg_left ?_ hKψ0.le
  have key : 1 / P ≤ (1 / P + (Y : ℝ) ^ (-(1 : ℝ) / 10)) * (Real.log (Y : ℝ) + 1) := by
    nlinarith [mul_nonneg hinvP.le hl, mul_nonneg hy hl]
  have hdiv : 15 * 10 ^ 12 * (Y : ℝ) / (P / 2) = 30 * 10 ^ 12 * (Y : ℝ) * (1 / P) := by
    field_simp
    ring
  rw [hdiv]
  have hYP := mul_le_mul_of_nonneg_left key (by positivity : (0 : ℝ) ≤ 30 * 10 ^ 12 * (Y : ℝ))
  linarith [hYP]

theorem wgood_line_cardP {pos : Point → Prop} {Y D d p : ℕ} [Fact p.Prime] {s r : ℝ} {v : Point}
    (hY : 1 ≤ Y) (hD : 1 ≤ D) (hDd : D ≤ d) (hs : s ∈ Set.Icc (1 : ℝ) 16)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hv : Int.gcd v.1 v.2 = 1) (hpd : ¬ p ∣ d)
    (S : Finset Point) (hS : S ⊆ WgoodP pos Y D d s r v)
    (hline : ∀ x ∈ S, ∀ y ∈ S, (p : ℤ) ∣ det x y) :
    (S.card : ℝ) ≤ 10 ^ 13 * ((Y : ℝ) / p + (Y : ℝ) ^ ((4 : ℝ) / 5)) := by
  classical
  obtain hEmpty | ⟨zs, hzs⟩ := S.eq_empty_or_nonempty
  · subst S
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity
  obtain ⟨hdio, hinj, hregion, hdet⟩ := Wgood_coordsP hY hD hDd hs hr hv (hS hzs)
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
    have hdw := (COORDS_memP (hS hw)).2.2.2.2.2.2.2.1
    have hdz := (COORDS_memP (hS hz)).2.2.2.2.2.2.2.1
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

theorem wgood_full_cardP {pos : Point → Prop} {Y D d : ℕ} {s r : ℝ} {v : Point}
    (hY : 1 ≤ Y) (hD : 1 ≤ D) (hDd : D ≤ d) (hs : s ∈ Set.Icc (1 : ℝ) 16)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hv : Int.gcd v.1 v.2 = 1) (S : Finset Point)
    (hS : S ⊆ WgoodP pos Y D d s r v) : (S.card : ℝ) ≤ 10 ^ 13 * (Y : ℝ) := by
  obtain he | ⟨z₀, hz₀⟩ := S.eq_empty_or_nonempty
  · simp [he]
  obtain ⟨hdio, hinj, hregion, _⟩ := Wgood_coordsP hY hD hDd hs hr hv (hS hz₀)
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


end

end KcThm26.CM.GW
