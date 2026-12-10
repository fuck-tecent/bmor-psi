import Conjectures.Cuts.Task31e1f893f221331ee19710f3
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-! Farey spacing and the gcd split of Rivat–Sargos, §11 (pp. 429–430). -/

namespace RivatSargos2001

noncomputable section

open Finset

/-- The dyadic frequency pairs of a fixed gcd. -/
def fareyFiber (H d : ℕ) : Finset (ℕ × ℕ) :=
  ((Ico H (2*H)) ×ˢ (Ico H (2*H))).filter (fun p => p.1.gcd p.2 = d)

def fareySlope (c : ℝ) (p : ℕ × ℕ) : ℝ := ((p.1 : ℝ) / (p.2 : ℝ)) ^ c

/-- Centered closed cells dominate both conventions for endpoint ownership. -/
def fareyCell (H d : ℕ) (c y L : ℝ) : Finset (ℕ × ℕ) :=
  (fareyFiber H d).filter (fun p => |fareySlope c p - y| ≤ L / 2)

private theorem in_fiber {p : ℕ × ℕ} {H d : ℕ} (hp : p ∈ fareyFiber H d) :
    (H ≤ p.1 ∧ p.1 < 2*H) ∧ (H ≤ p.2 ∧ p.2 < 2*H) ∧ p.1.gcd p.2 = d := by
  simpa [fareyFiber, and_assoc] using hp

private def reduced (d : ℕ) (p : ℕ × ℕ) := (p.1/d,p.2/d)

private theorem factor_coordinates {H d : ℕ} {p : ℕ × ℕ} (hp : p ∈ fareyFiber H d) :
    (reduced d p).1 * d = p.1 ∧ (reduced d p).2 * d = p.2 := by
  obtain ⟨_, _, hg⟩ := in_fiber hp
  exact ⟨Nat.div_mul_cancel (hg ▸ Nat.gcd_dvd_left _ _),
    Nat.div_mul_cancel (hg ▸ Nat.gcd_dvd_right _ _)⟩

private theorem reduced_inj (H d : ℕ) : Set.InjOn (reduced d) (fareyFiber H d) := by
  intro p hp q hq he
  obtain ⟨hp1,hp2⟩ := factor_coordinates hp
  obtain ⟨hq1,hq2⟩ := factor_coordinates hq
  exact Prod.ext (hp1.symm.trans ((congrArg (fun z : ℕ × ℕ => z.1*d) he).trans hq1))
    (hp2.symm.trans ((congrArg (fun z : ℕ × ℕ => z.2*d) he).trans hq2))

private theorem reduced_bounds {H d : ℕ} {p : ℕ × ℕ} (hd : 0 < d)
    (hp : p ∈ fareyFiber H d) :
    (1 ≤ (reduced d p).1 ∧ (reduced d p).1 ≤ 2*H/d) ∧
    (1 ≤ (reduced d p).2 ∧ (reduced d p).2 ≤ 2*H/d) ∧
    (reduced d p).1.Coprime (reduced d p).2 := by
  obtain ⟨⟨h0,h1⟩,⟨h2,h3⟩,hg⟩ := in_fiber hp
  have hp₁ : 0 < p.1 := by omega
  have hp₂ : 0 < p.2 := by omega
  exact ⟨⟨Nat.div_pos (Nat.le_of_dvd hp₁ (hg ▸ Nat.gcd_dvd_left _ _)) hd,
    Nat.div_le_div_right h1.le⟩, ⟨Nat.div_pos (Nat.le_of_dvd hp₂ (hg ▸ Nat.gcd_dvd_right _ _)) hd,
    Nat.div_le_div_right h3.le⟩, hg ▸ Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ hp₁)⟩

private theorem reduce_ratio {H d : ℕ} (hd : 0 < d) {p : ℕ × ℕ} (hp : p ∈ fareyFiber H d) :
    (p.1 : ℝ) / p.2 = ((reduced d p).1 : ℝ) / (reduced d p).2 := by
  obtain ⟨h1,h2⟩ := factor_coordinates hp
  have he1 : ((reduced d p).1 : ℝ) * d = p.1 := by exact_mod_cast h1
  have he2 : ((reduced d p).2 : ℝ) * d = p.2 := by exact_mod_cast h2
  calc
    _ = ((reduced d p).1 * (d : ℝ)) / ((reduced d p).2 * (d : ℝ)) := by rw [he1,he2]
    _ = _ := mul_div_mul_right _ _ (by exact_mod_cast hd.ne')

/-- Distinct pairs of gcd d give distinct reduced fractions with denominator ≤ 2H/d. -/
theorem dyadic_fraction_separation {H d : ℕ} (hH : 0 < H) (hd : 0 < d)
    {p q : ℕ × ℕ} (hp : p ∈ fareyFiber H d) (hq : q ∈ fareyFiber H d) (hne : p ≠ q) :
    (d : ℝ)^2 / (4 * (H : ℝ)^2) ≤ |(p.1 : ℝ)/p.2 - (q.1 : ℝ)/q.2| := by
  have pp := reduced_bounds hd hp
  have qq := reduced_bounds hd hq
  have hneq : reduced d p ≠ reduced d q := fun eq => hne (reduced_inj H d hp hq eq)
  have h := PSScratch.HBSpacing.coprime_frac_sep pp.2.2 qq.2.2 pp.2.1.1 qq.2.1.1
    pp.2.1.2 qq.2.1.2 hneq
  rw [reduce_ratio hd hp, reduce_ratio hd hq]
  refine le_trans ?_ h
  let A := 2 * H / d
  have hA : 1 ≤ A := pp.2.1.1.trans pp.2.1.2
  have hpos : 0 < (A : ℝ) := by exact_mod_cast (by omega : 0 < A)
  have hprod : (A : ℝ) * d ≤ 2 * (H : ℝ) := by exact_mod_cast Nat.div_mul_le_self (2*H) d
  change (d : ℝ)^2 / (4 * (H : ℝ)^2) ≤ 1 / (A : ℝ)^2
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have hsq := pow_le_pow_left₀ (show 0 ≤ (A : ℝ)*d by positivity) hprod 2
  nlinarith only [hsq]

private theorem power_lower_secant {c x y : ℝ} (hc : 1 ≤ c) (hc2 : c ≤ 2)
    (hx : 1/2 ≤ x) (hxy : x ≤ y) : (y-x)/2 ≤ y^c-x^c := by
  have hx0 : 0 < x := by linarith
  have hy0 := hx0.trans_le hxy
  have hpow : (1/2:ℝ) ≤ x^(c-1) := calc
    _ = (1/2:ℝ)^(1:ℝ) := (Real.rpow_one _).symm
    _ ≤ (1/2:ℝ)^(c-1) := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
    _ ≤ _ := Real.rpow_le_rpow (by norm_num) hx (by linarith)
  have hmono := Real.rpow_le_rpow hx0.le hxy (sub_nonneg.mpr hc)
  have hxid : x^c = x^(c-1)*x := by
    simpa using Real.rpow_add_one hx0.ne' (c-1)
  have hyid : y^c = y^(c-1)*y := by
    simpa using Real.rpow_add_one hy0.ne' (c-1)
  rw [hxid,hyid]
  nlinarith only [mul_le_mul_of_nonneg_right hmono hy0.le,
    mul_le_mul_of_nonneg_right hpow (sub_nonneg.mpr hxy)]

private theorem ratio_half {H d : ℕ} {p : ℕ × ℕ} (hp : p ∈ fareyFiber H d) :
    (1/2:ℝ) ≤ (p.1:ℝ)/p.2 := by
  obtain ⟨⟨h1,_⟩,⟨h2,h3⟩,_⟩ := in_fiber hp
  have hq : 0 < (p.2:ℝ) := by exact_mod_cast (by omega : 0 < p.2)
  apply (le_div_iff₀ hq).mpr
  have hnat : p.2 ≤ 2*p.1 := by omega
  have hr : (p.2:ℝ) ≤ 2*(p.1:ℝ) := by exact_mod_cast hnat
  linarith

/-- Actual slopes in the cells are the powers (h₁/h₂)^c. -/
theorem farey_slope_separation {H d : ℕ} (hH : 0 < H) (hd : 0 < d)
    {c : ℝ} (hc : 1 ≤ c) (hc2 : c ≤ 2) {p q : ℕ × ℕ}
    (hp : p ∈ fareyFiber H d) (hq : q ∈ fareyFiber H d) (hne : p ≠ q) :
    (d : ℝ)^2 / (8*(H : ℝ)^2) ≤ |fareySlope c p - fareySlope c q| := by
  have h := dyadic_fraction_separation hH hd hp hq hne
  have hscale : (d:ℝ)^2/(8*(H:ℝ)^2) = ((d:ℝ)^2/(4*(H:ℝ)^2))/2 := by field_simp; ring
  rw [hscale]
  unfold fareySlope
  rcases le_total ((p.1:ℝ)/p.2) ((q.1:ℝ)/q.2) with hle | hle
  · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at h
    have hs := power_lower_secant hc hc2 (ratio_half hp) hle
    have hz := le_abs_self (-(((p.1:ℝ)/p.2)^c - ((q.1:ℝ)/q.2)^c))
    rw [abs_neg] at hz
    linarith only [h,hs,hz]
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at h
    have hs := power_lower_secant hc hc2 (ratio_half hq) hle
    have hz := le_abs_self (((p.1:ℝ)/p.2)^c - ((q.1:ℝ)/q.2)^c)
    linarith only [h,hs,hz]

/-- An interval of width L contains at most 1+8H²L/d² pairs of gcd d. -/
theorem farey_cell_card {H d : ℕ} (hH : 0 < H) (hd : 0 < d)
    {c y L : ℝ} (hc : 1 ≤ c) (hc2 : c ≤ 2) (hL : 0 ≤ L) :
    ((fareyCell H d c y L).card : ℝ) ≤ 1 + 8*(H : ℝ)^2 * L / (d : ℝ)^2 := by
  have h := PSScratch.HBSpacing.card_le_of_separated (fareyCell H d c y L) (fareySlope c)
    (y := y) (V := L/2) (d := (d:ℝ)^2/(8*(H:ℝ)^2)) (by positivity) (by positivity)
    (fun p hp => (Finset.mem_filter.mp hp).2) (fun p hp q hq hne =>
      farey_slope_separation hH hd hc hc2 (Finset.mem_filter.mp hp).1
        (Finset.mem_filter.mp hq).1 hne)
  convert h using 1; field_simp

/-- The crude bound per gcd is independent of the widths or endpoints of the cells. -/
theorem farey_fiber_card {H d : ℕ} (hd : 0 < d) :
    ((fareyFiber H d).card : ℝ) ≤ 4*(H : ℝ)^2/(d : ℝ)^2 := by
  let A := 2*H/d
  have hmap : Set.MapsTo (reduced d) (fareyFiber H d) ↑((Icc 1 A) ×ˢ (Icc 1 A) : Finset (ℕ × ℕ)) := by
    intro p hp
    obtain ⟨h1,h2,_⟩ := reduced_bounds hd hp
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr h1,Finset.mem_Icc.mpr h2⟩
  have hcount := Finset.card_le_card_of_injOn (reduced d) hmap (reduced_inj H d)
  have hcount' : ((fareyFiber H d).card : ℝ) ≤ (A:ℝ)*(A:ℝ) := by
    exact_mod_cast (by simpa [Finset.card_product, Nat.card_Icc] using hcount :
      (fareyFiber H d).card ≤ A*A)
  have hprod : (A:ℝ)*d ≤ 2*(H:ℝ) := by exact_mod_cast Nat.div_mul_le_self (2*H) d
  have hsq := pow_le_pow_left₀ (show 0 ≤ (A:ℝ)*d by positivity) hprod 2
  apply hcount'.trans
  apply (le_div_iff₀ (by positivity)).mpr
  nlinarith only [hsq]

/-- Summing the complete dyadic fibers above any integer cutoff D gives O(H²/D). -/
theorem farey_gcd_tail (H D : ℕ) :
    (∑ d ∈ Icc (D+1) (2*H), ((fareyFiber H d).card : ℝ)) ≤
      8 * (H:ℝ)^2 / (D+1:ℕ) := by
  calc
    _ ≤ ∑ d ∈ Icc (D+1) (2*H), 4*(H:ℝ)^2 * (1/(d:ℝ)^2) := by
      apply Finset.sum_le_sum
      intro d hd
      have hpos : 0 < d := by have hh := (Finset.mem_Icc.mp hd).1; omega
      simpa only [mul_one_div] using farey_fiber_card (H := H) hpos
    _ = (4*(H:ℝ)^2) * ∑ d ∈ Icc (D+1) (2*H), (1/(d:ℝ)^2) := (Finset.mul_sum ..).symm
    _ ≤ (4*(H:ℝ)^2) * (2/(D+1:ℕ)) :=
      mul_le_mul_of_nonneg_left (PSScratch.HBSpacing.sum_inv_sq_tail (D+1) (2*H) (by omega)) (by positivity)
    _ = _ := by ring

/-- The tail for actual dyadic pairs, with any weight bounded above by one.
    Taking the weight of the cell to which the pair is assigned gives the
    large-gcd step of §11 independently of the partition endpoints. -/
theorem farey_weighted_tail (H D : ℕ) (w : ℕ × ℕ → ℝ)
    (hw : ∀ p ∈ ((Ico H (2*H)) ×ˢ (Ico H (2*H)) : Finset (ℕ × ℕ)), w p ≤ 1) :
    (∑ p ∈ (((Ico H (2*H)) ×ˢ (Ico H (2*H)) : Finset (ℕ × ℕ)).filter
      (fun p => D < Nat.gcd p.1 p.2)), w p) ≤ 8*(H:ℝ)^2/(D+1:ℕ) := by
  classical
  let B : Finset (ℕ × ℕ) := Ico H (2*H) ×ˢ Ico H (2*H)
  let g := fun p : ℕ × ℕ => Nat.gcd p.1 p.2
  have hset : B.filter (fun p => D < g p) = B.filter (fun p => g p ∈ Icc (D+1) (2*H)) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hp, hd⟩
      obtain ⟨h1,h2⟩ := Finset.mem_Ico.mp ((Finset.mem_product.mp hp).1)
      exact ⟨hp, by omega, (Nat.gcd_le_left _ (by omega : 0 < p.1)).trans h2.le⟩
    · rintro ⟨hp,hlo,_⟩
      exact ⟨hp, by omega⟩
  have hh : (∑ d ∈ Icc (D+1) (2*H), (fareyFiber H d).card) =
      (B.filter (fun p => D < g p)).card := by
    rw [hset]
    exact Finset.sum_card_fiberwise_eq_card_filter B _ g
  calc
    _ ≤ ∑ _p ∈ B.filter (fun p => D < g p), (1:ℝ) :=
      Finset.sum_le_sum (fun p hp => hw p (Finset.mem_filter.mp hp).1)
    _ = ((B.filter (fun p => D < g p)).card : ℝ) := by simp
    _ = ∑ d ∈ Icc (D+1) (2*H), ((fareyFiber H d).card : ℝ) := by exact_mod_cast hh.symm
    _ ≤ _ := farey_gcd_tail H D

/-- The complementary small-gcd estimate, summed over individually weighted cells. -/
theorem farey_weighted_small {κ : Type*} (s : Finset κ) {H : ℕ} (D : ℕ)
    (hH : 0 < H) {c L : ℝ} (hc : 1 ≤ c) (hc2 : c ≤ 2) (hL : 0 ≤ L)
    (y β : κ → ℝ) (hβ : ∀ k ∈ s, β k ∈ Set.Icc 0 1) :
    (∑ k ∈ s, β k * ∑ d ∈ Icc 1 D, ((fareyCell H d c (y k) L).card : ℝ)) ≤
      (D : ℝ) * s.card + 16*(H : ℝ)^2*L * ∑ k ∈ s, β k := by
  have hcell (k : κ) :
      (∑ d ∈ Icc 1 D, ((fareyCell H d c (y k) L).card : ℝ)) ≤
      D + 16*(H : ℝ)^2*L := by
    calc
      _ ≤ ∑ d ∈ Icc 1 D, (1 + (8*(H : ℝ)^2*L) * (1/(d:ℝ)^2)) := by
        apply Finset.sum_le_sum
        intro d hd
        simpa only [mul_one_div] using
          farey_cell_card (d := d) (y := y k) hH (Finset.mem_Icc.mp hd).1 hc hc2 hL
      _ = (D:ℝ) + (8*(H:ℝ)^2*L) * ∑ d ∈ Icc 1 D, (1/(d:ℝ)^2) := by
        simp [Finset.sum_add_distrib, Finset.mul_sum, Nat.card_Icc]
      _ ≤ (D:ℝ) + (8*(H:ℝ)^2*L)*2 := by
        gcongr
        exact PSScratch.HBSpacing.sum_inv_sq_le_two D
      _ = _ := by ring
  calc
    _ ≤ ∑ k ∈ s, ((D:ℝ) + (16*(H:ℝ)^2*L)*β k) := by
      apply Finset.sum_le_sum
      intro k hk
      have h := mul_le_mul_of_nonneg_left (hcell k) (hβ k hk).1
      have h' := mul_le_mul_of_nonneg_right (hβ k hk).2 (Nat.cast_nonneg D : 0 ≤ (D:ℝ))
      linarith only [h, h']
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp [mul_comm]

end
end RivatSargos2001

/-! The rare-denominator estimate of Rivat–Sargos, §11. -/

namespace RivatSargos2001

open Finset
open scoped Classical
noncomputable section

/-- Every reduced rational of order at most Q in the open cell has denominator
strictly below the allowed lower threshold. -/
def rareDenomCell (Q : ℕ) (x L : ℝ) : Prop :=
  ∀ r : ℚ, r.den ≤ Q → |(r:ℝ)-x| < L/2 → (r.den:ℝ)^2*L < 1

private theorem rat_mul_den (r : ℚ) : (r:ℝ)*(r.den:ℝ) = r.num := by
  rw [Rat.cast_def]
  exact div_mul_cancel₀ _ (by exact_mod_cast r.pos.ne')

theorem reduced_spacing {p q : ℚ} (h : p ≠ q) :
    1 ≤ |(p:ℝ)-(q:ℝ)| * ((p.den:ℝ)*q.den) := by
  have hz : p.num*(q.den:ℤ) ≠ q.num*(p.den:ℤ) := fun he => h (Rat.eq_iff_mul_eq_mul.mpr he)
  have hi := Int.one_le_abs (sub_ne_zero.mpr hz)
  have hr : (1:ℝ) ≤ |(p.num:ℝ)*q.den-(q.num:ℝ)*p.den| := by exact_mod_cast hi
  have he : ((p:ℝ)-(q:ℝ))*((p.den:ℝ)*q.den) = (p.num:ℝ)*q.den-(q.num:ℝ)*p.den := calc
    _ = ((p:ℝ)*p.den)*q.den-((q:ℝ)*q.den)*p.den := by ring
    _ = _ := by rw [rat_mul_den,rat_mul_den]
  rw [← he,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (p.den:ℝ)*q.den)] at hr
  exact hr

/-- Two separated Dirichlet test points in a cell either supply an admissible
denominator, or put the center in a small arc around a low-denominator rational. -/
theorem rare_denom_cover {Q : ℕ} (hQ : 0 < Q) {x L : ℝ} (hL : 0 < L)
    (hbad : rareDenomCell Q x L) :
    ∃ r : ℚ, (r.den:ℝ) ≤ 8/(((Q:ℝ)+1)*L) ∧
      |x-(r:ℝ)| ≤ 3/(((Q:ℝ)+1)*r.den) := by
  let R : ℝ := (Q:ℝ)+1
  have hR : 0 < R := by dsimp [R]; positivity
  obtain ⟨p,hp,hpQ⟩ := Real.exists_rat_abs_sub_le_and_den_le (x-L/4) hQ
  obtain ⟨q,hq,hqQ⟩ := Real.exists_rat_abs_sub_le_and_den_le (x+L/4) hQ
  change |x-L/4-(p:ℝ)| ≤ 1/(R*p.den) at hp
  change |x+L/4-(q:ℝ)| ≤ 1/(R*q.den) at hq
  have lowArc (r : ℚ) (h : L/8 < 1/(R*r.den))
      (ha : |x-(r:ℝ)| ≤ L/4 + 1/(R*r.den)) :
      (r.den:ℝ) ≤ 8/(R*L) ∧ |x-(r:ℝ)| ≤ 3/(R*r.den) := by
    have hden : 0 < (r.den:ℝ) := by exact_mod_cast r.pos
    have hh := (lt_div_iff₀ (mul_pos hR hden)).mp h
    constructor
    · apply (le_div_iff₀ (mul_pos hR hL)).mpr
      linarith only [hh]
    · linarith only [ha,h,show 3/(R*r.den) = 3*(1/(R*r.den)) by ring]
  by_cases a : 1/(R*p.den) ≤ L/8
  · by_cases b : 1/(R*q.den) ≤ L/8
    · obtain ⟨p₁,p₂⟩ := abs_le.mp (hp.trans a)
      obtain ⟨q₁,q₂⟩ := abs_le.mp (hq.trans b)
      have hpnear : |(p:ℝ)-x| < L/2 := abs_lt.mpr ⟨by linarith,by linarith⟩
      have hqnear : |(q:ℝ)-x| < L/2 := abs_lt.mpr ⟨by linarith,by linarith⟩
      have hne : p ≠ q := by rintro rfl; linarith
      have hsmall : |(p:ℝ)-(q:ℝ)| ≤ L := abs_le.mpr ⟨by linarith,by linarith⟩
      have hsep := (reduced_spacing hne).trans
        (mul_le_mul_of_nonneg_right hsmall (by positivity))
      have hd1 := hbad p hpQ hpnear
      have hd2 := hbad q hqQ hqnear
      exfalso
      rcases le_total (p.den:ℝ) (q.den:ℝ) with hd | hd
      · have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg q.den)) hL.le
        linarith only [hh,hsep,hd2]
      · have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg p.den)) hL.le
        linarith only [hh,hsep,hd1]
    · refine ⟨q,lowArc q (lt_of_not_ge b) ?_⟩
      obtain ⟨h1,h2⟩ := abs_le.mp hq
      exact abs_le.mpr ⟨by linarith,by linarith⟩
  · refine ⟨p,lowArc p (lt_of_not_ge a) ?_⟩
    obtain ⟨h1,h2⟩ := abs_le.mp hp
    exact abs_le.mpr ⟨by linarith,by linarith⟩

private theorem real_card_union {ι κ : Type*} [DecidableEq κ] (s : Finset ι) (f : ι → Finset κ) :
    ((s.biUnion f).card:ℝ) ≤ ∑ i ∈ s, ((f i).card:ℝ) := by
  exact_mod_cast (Finset.card_biUnion_le (s := s) (t := f))

/-- Counting the covering arcs on any L-separated set of centers in [-4,4].
The estimate is uniform in the location of each individual center. -/
theorem rare_denom_card {ι : Type*} (s : Finset ι) (x : ι → ℝ) {Q : ℕ}
    (hQ : 0 < Q) {L : ℝ} (hL : 0 < L) (hx : ∀ i ∈ s, |x i| ≤ 4)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → L ≤ |x i - x j|) :
    (((s.filter (fun i => rareDenomCell Q (x i) L)).card : ℕ):ℝ) ≤
      1680/((((Q:ℝ)+1)*L)^2) := by
  classical
  let R : ℝ := (Q:ℝ)+1
  let U : ℝ := 1/(R*L)
  let T := ⌊8*U⌋₊
  let ds := Icc 1 T
  let ns := fun d : ℕ => Icc (-(7*(d:ℤ))) (7*(d:ℤ))
  let A := fun (d : ℕ) (a : ℤ) => s.filter (fun i => |x i - (a:ℝ)/d| ≤ 3/(R*d))
  have hR : 1 ≤ R := by dsimp [R]; linarith [Nat.cast_nonneg (α := ℝ) Q]
  have hRp : 0 < R := by linarith
  have hU : 0 < U := by dsimp [U]; positivity
  have hT : (T:ℝ) ≤ 8*U := Nat.floor_le (by positivity)
  have cover : s.filter (fun i => rareDenomCell Q (x i) L) ⊆ ds.biUnion (fun d => (ns d).biUnion (A d)) := by
    intro i hi
    obtain ⟨hi,hbad⟩ := mem_filter.mp hi
    obtain ⟨r,hd,ha⟩ := rare_denom_cover hQ hL hbad
    have hdp : 1 ≤ (r.den:ℝ) := by exact_mod_cast r.pos
    have hsmall : 3/(R*r.den) ≤ 3 := by
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith only [one_le_mul_of_one_le_of_one_le hR hdp]
    have hball := abs_le.mp (ha.trans hsmall)
    have hc := abs_le.mp (hx i hi)
    have hr : -(7:ℝ) ≤ r ∧ (r:ℝ) ≤ 7 := ⟨by linarith only [hball.2,hc.1],by linarith only [hball.1,hc.2]⟩
    have hn1 := mul_le_mul_of_nonneg_right hr.1 (Nat.cast_nonneg r.den)
    have hn2 := mul_le_mul_of_nonneg_right hr.2 (Nat.cast_nonneg r.den)
    rw [rat_mul_den] at hn1 hn2
    have hrD : r.den ∈ ds := mem_Icc.mpr ⟨r.pos,Nat.le_floor (by change (r.den:ℝ) ≤ 8*(1/(((Q:ℝ)+1)*L)); rwa [mul_one_div])⟩
    have hrN : r.num ∈ ns r.den := mem_Icc.mpr ⟨by exact_mod_cast hn1,by exact_mod_cast hn2⟩
    exact mem_biUnion.mpr ⟨r.den,hrD,mem_biUnion.mpr ⟨r.num,hrN,mem_filter.mpr
      ⟨hi,by simpa only [Rat.cast_def,R] using ha⟩⟩⟩
  have hrow (d : ℕ) (hd : d ∈ ds) :
      (((ns d).biUnion (A d)).card:ℝ) ≤ 15*((d:ℝ)+6*U) := by
    have hd1 : 1 ≤ (d:ℝ) := by exact_mod_cast (mem_Icc.mp hd).1
    have hdp : 0 < (d:ℝ) := by linarith
    have hden : 0 < R*d := mul_pos hRp hdp
    have hcount (a : ℤ) : ((A d a).card:ℝ) ≤ 1+(6*U)/d := by
      have h := PSScratch.HBSpacing.card_le_of_separated (A d a) x
        (y := (a:ℝ)/d) (V := 3/(R*d)) (d := L) (by positivity) hL
        (fun i hi => (mem_filter.mp hi).2)
        (fun i hi j hj => hsep i (mem_filter.mp hi).1 j (mem_filter.mp hj).1)
      convert h using 1
      dsimp [U]
      field_simp
      ring
    have hns : ((ns d).card : ℝ) ≤ 15*d := by
      have hc := Int.card_Icc_of_le (a := -(7*(d:ℤ))) (b := 7*(d:ℤ)) (by omega)
      change ((Icc (-(7*(d:ℤ))) (7*(d:ℤ))).card:ℝ) ≤ 15*d
      have hz : 1 ≤ (d:ℤ) := by exact_mod_cast (mem_Icc.mp hd).1
      exact_mod_cast (show ((Icc (-(7*(d:ℤ))) (7*(d:ℤ))).card:ℤ) ≤ 15*d by rw [hc]; omega)
    calc
      _ ≤ ∑ a ∈ ns d, ((A d a).card:ℝ) := real_card_union _ _
      _ ≤ ∑ _a ∈ ns d, (1+(6*U)/d) := sum_le_sum fun a _ => hcount a
      _ = ((ns d).card:ℝ)*(1+6*U/d) := by simp; ring
      _ ≤ 15*d*(1+6*U/d) := mul_le_mul_of_nonneg_right hns (by positivity)
      _ = _ := by field_simp
  have htot : (∑ d ∈ ds, 15*((d:ℝ)+6*U)) ≤ (T:ℝ)*(15*(8*U+6*U)) := calc
    _ ≤ ∑ _d ∈ ds, 15*(8*U+6*U) := by
      apply sum_le_sum
      intro d hd
      have h : (d:ℝ) ≤ T := by exact_mod_cast (mem_Icc.mp hd).2
      linarith
    _ = _ := by simp [ds,Nat.card_Icc]
  calc
    _ ≤ ((ds.biUnion (fun d => (ns d).biUnion (A d))).card:ℝ) := by exact_mod_cast card_le_card cover
    _ ≤ ∑ d ∈ ds, (((ns d).biUnion (A d)).card:ℝ) := real_card_union _ _
    _ ≤ ∑ d ∈ ds, 15*((d:ℝ)+6*U) := sum_le_sum hrow
    _ ≤ _ := htot.trans <| (mul_le_mul_of_nonneg_right hT (by positivity)).trans_eq (by change 8*(1/(R*L))*(15*(8*(1/(R*L))+6*(1/(R*L)))) = 1680/(R*L)^2; field_simp; ring)

private theorem lower_den (d : ℕ) {L : ℝ} (hL : 0 < L) (h : 1 ≤ (d:ℝ)^2*L) :
    1/Real.sqrt L ≤ d := by
  have hs := Real.sqrt_pos.mpr hL
  apply (div_le_iff₀ hs).mpr
  apply (sq_le_sq₀ zero_le_one (mul_nonneg (Nat.cast_nonneg d) hs.le)).mp
  simpa [mul_pow,Real.sq_sqrt hL.le] using h

/-- The minimum is taken among reduced rationals with denominator between
1/sqrt(L) and 4/L. At a bad center B ≤ bᵢ, every denominator below B is below
the upper cutoff automatically; only the lower cutoff needs testing. -/
theorem rare_minimum_denominators {ι : Type*} (s : Finset ι) (x : ι → ℝ) (b : ι → ℕ)
    {B L : ℝ} (hB : 2 ≤ B) (hL : 0 < L) (hx : ∀ i ∈ s, |x i| ≤ 4)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → L ≤ |x i - x j|)
    (hcap : ∀ i ∈ s, (b i:ℝ) ≤ 4/L)
    (hmin : ∀ i ∈ s, ∀ r : ℚ, |(r:ℝ)-x i| < L/2 →
      1/Real.sqrt L ≤ r.den → (r.den:ℝ) ≤ 4/L → b i ≤ r.den) :
    (((s.filter (fun i => B ≤ (b i:ℝ))).card:ℕ):ℝ) ≤ 1680/(B*L)^2 := by
  classical
  let Q := ⌈B⌉₊ - 1
  have hc := Nat.le_ceil B
  have hc' := Nat.ceil_lt_add_one (show 0 ≤ B by linarith)
  have hnat : 2 ≤ ⌈B⌉₊ := by exact_mod_cast hB.trans hc
  have hQ : 0 < Q := by dsimp [Q]; omega
  have he : Q+1 = ⌈B⌉₊ := by dsimp [Q]; omega
  have he' : (Q:ℝ)+1 = (⌈B⌉₊:ℝ) := by exact_mod_cast he
  have hsub : s.filter (fun i => B ≤ (b i:ℝ)) ⊆ s.filter (fun i => rareDenomCell Q (x i) L) := by
    intro i hi
    obtain ⟨hi,hbi⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨hi,fun r hr hnear => ?_⟩
    have hd : (r.den:ℝ) ≤ Q := by exact_mod_cast hr
    have hrB : (r.den:ℝ) < B := by linarith only [hd,he',hc']
    by_contra! h
    have hm := hmin i hi r hnear (lower_den _ hL h) ((hrB.le.trans hbi).trans (hcap i hi))
    have hm' : (b i:ℝ) ≤ r.den := by exact_mod_cast hm
    linarith only [hrB,hm',hbi]
  calc
    _ ≤ ((s.filter (fun i => rareDenomCell Q (x i) L)).card:ℝ) := by exact_mod_cast card_le_card hsub
    _ ≤ _ := (rare_denom_card s x hQ hL hx hsep).trans (by
      have hcmp : B*L ≤ ((Q:ℝ)+1)*L := mul_le_mul_of_nonneg_right (he' ▸ hc) hL.le
      have hB0 : 0 < B := by linarith
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_left₀ (by positivity) hcmp 2))

/-- For K equal cells spanning total length at least W, this is the
K/(B²L) bound of §11, uniformly in the endpoint ownership of each cell. -/
theorem rare_denominator_cells {K : ℕ} (x : Fin K → ℝ) (b : Fin K → ℕ)
    {B L W : ℝ} (hB : 2 ≤ B) (hL : 0 < L) (hW : 0 < W) (hspan : W ≤ K*L)
    (hx : ∀ i, |x i| ≤ 4) (hsep : ∀ i j, i ≠ j → L ≤ |x i - x j|)
    (hcap : ∀ i, (b i:ℝ) ≤ 4/L)
    (hmin : ∀ i, ∀ r : ℚ, |(r:ℝ)-x i| < L/2 →
      1/Real.sqrt L ≤ r.den → (r.den:ℝ) ≤ 4/L → b i ≤ r.den) :
    (((univ.filter (fun i => B ≤ (b i:ℝ))).card:ℕ):ℝ) ≤
      (1680/W) * ((K:ℝ)/(B^2*L)) := by
  apply (rare_minimum_denominators univ x b hB hL (fun i _ => hx i)
    (fun i _ j _ => hsep i j) (fun i _ => hcap i) (fun i _ => hmin i)).trans
  have hB0 : 0 < B := by linarith
  field_simp
  nlinarith only [hspan]

/-- The paper's two-term bound also covers every real threshold B > 0. -/
theorem rare_denominator_tail {K : ℕ} (x : Fin K → ℝ) (b : Fin K → ℕ)
    {B L W : ℝ} (hB : 0 < B) (hL : 0 < L) (hW : 0 < W) (hspan : W ≤ K*L)
    (hx : ∀ i, |x i| ≤ 4) (hsep : ∀ i j, i ≠ j → L ≤ |x i - x j|)
    (hcap : ∀ i, (b i:ℝ) ≤ 4/L)
    (hmin : ∀ i, ∀ r : ℚ, |(r:ℝ)-x i| < L/2 →
      1/Real.sqrt L ≤ r.den → (r.den:ℝ) ≤ 4/L → b i ≤ r.den) :
    (((univ.filter (fun i => B ≤ (b i:ℝ))).card:ℕ):ℝ) ≤
      max 2 (1680/W) * ((K:ℝ)/(B^2*L) + K/B) := by
  have hk : 0 ≤ (K:ℝ)/(B^2*L) := by positivity
  have hk' : 0 ≤ (K:ℝ)/B := by positivity
  have hsum : 0 ≤ (K:ℝ)/(B^2*L) + K/B := add_nonneg hk hk'
  by_cases h : 2 ≤ B
  · apply (rare_denominator_cells x b h hL hW hspan hx hsep hcap hmin).trans
    exact mul_le_mul (le_max_right ..) (le_add_of_nonneg_right hk') hk
      (le_trans (by norm_num) (le_max_left 2 (1680/W)))
  · have hcnt : (((univ.filter (fun i => B ≤ (b i:ℝ))).card:ℕ):ℝ) ≤ K := by
      exact_mod_cast (by simpa using (card_filter_le (s := (univ : Finset (Fin K))) (p := fun i => B ≤ (b i:ℝ))) :
        (univ.filter (fun i => B ≤ (b i:ℝ))).card ≤ K)
    have hco : (K:ℝ) ≤ 2*((K:ℝ)/B) := by
      rw [← mul_div_assoc]
      apply (le_div_iff₀ hB).mpr
      nlinarith only [mul_le_mul_of_nonneg_left (le_of_not_ge h) (Nat.cast_nonneg (α := ℝ) K)]
    exact hcnt.trans <| hco.trans <| mul_le_mul (le_max_left ..)
      (le_add_of_nonneg_left hk) hk' (le_trans (by norm_num) (le_max_left 2 (1680/W)))

/-- Every open cell of length at most one contains a reduced rational
in the required denominator range. Two interior grid points suffice. -/
theorem exists_admissible_den (x : ℝ) {L : ℝ} (hL : 0 < L) (hL1 : L ≤ 1) :
    ∃ r : ℚ, |(r:ℝ)-x| < L/2 ∧ 1/Real.sqrt L ≤ r.den ∧ (r.den:ℝ) ≤ 4/L := by
  let M := ⌈3/L⌉₊
  have hlo : 3/L ≤ (M:ℝ) := Nat.le_ceil _
  have hMp : 0 < (M:ℝ) := (by positivity : 0 < 3/L).trans_le hlo
  have hMspan := (div_le_iff₀ hL).mp hlo
  have hcap : (M:ℝ) ≤ 4/L := by
    have h := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 3/L)).le
    apply (le_div_iff₀ hL).mpr
    have hh := mul_le_mul_of_nonneg_right h hL.le
    rw [add_mul,div_mul_cancel₀ _ hL.ne',one_mul] at hh
    linarith
  let g := fun n : ℤ => (n:ℚ)/(M:ℚ)
  have gcast (n : ℤ) : ((g n : ℚ):ℝ) = (n:ℝ)/M := by simp [g]
  have gden (n : ℤ) : ((g n).den:ℝ) ≤ 4/L := by
    have hmz : 0 < (M:ℤ) := by exact_mod_cast hMp
    have he : g n = Rat.divInt n (M:ℤ) := by
      simpa only [g,Int.cast_natCast] using (Rat.intCast_div_eq_divInt n (M:ℤ))
    have h : ((g n).den:ℤ) ≤ M := he ▸ Int.le_of_dvd hmz (Rat.den_dvd n (M:ℤ))
    have hn : (g n).den ≤ M := Int.ofNat_le.mp h
    exact (Nat.cast_le.mpr hn).trans hcap
  let z := ⌊(x-L/2)*M⌋
  have hz : (z:ℝ) ≤ (x-L/2)*M := Int.floor_le _
  have hz' : (x-L/2)*M < (z:ℝ)+1 := Int.lt_floor_add_one _
  have inside (j : ℤ) (hlo : 1 ≤ j) (hhi : j ≤ 2) : |(g (z+j):ℝ)-x| < L/2 := by
    rw [gcast,Int.cast_add]
    have hj1 : 1 ≤ (j:ℝ) := by exact_mod_cast hlo
    have hj2 : (j:ℝ) ≤ 2 := by exact_mod_cast hhi
    have ha : x-L/2 < ((z:ℝ)+j)/M := (lt_div_iff₀ hMp).mpr (by linarith only [hz',hj1])
    have hb : ((z:ℝ)+j)/M < x+L/2 := (div_lt_iff₀ hMp).mpr (by linarith only [hz,hj2,hMspan])
    exact abs_lt.mpr ⟨by linarith only [ha],by linarith only [hb]⟩
  let p := g (z+1)
  let q := g (z+2)
  have hp := inside 1 (by decide) (by decide)
  have hq := inside 2 (by decide) (by decide)
  have hne : p ≠ q := by
    intro he
    have hh := congrArg (fun v : ℚ => (v:ℝ)) he
    change (g (z+1):ℝ) = (g (z+2):ℝ) at hh
    simp only [gcast,Int.cast_add,Int.cast_one,Int.cast_ofNat,div_left_inj₀ hMp.ne'] at hh
    linarith
  change |(p:ℝ)-x| < L/2 at hp
  change |(q:ℝ)-x| < L/2 at hq
  by_cases h : 1 ≤ (p.den:ℝ)^2*L
  · exact ⟨p,hp,lower_den _ hL h,gden _⟩
  · refine ⟨q,hq,lower_den _ hL ?_,gden _⟩
    by_contra! hq'
    have h1 := abs_lt.mp hp
    have h2 := abs_lt.mp hq
    have hg : |(p:ℝ)-(q:ℝ)| ≤ L := abs_le.mpr ⟨by linarith,by linarith⟩
    have hh := (reduced_spacing hne).trans (mul_le_mul_of_nonneg_right hg (by positivity))
    rcases le_total (p.den:ℝ) (q.den:ℝ) with hd | hd
    · have hs := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg q.den)) hL.le
      linarith only [hh,hs,hq']
    · have hs := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg p.den)) hL.le
      linarith only [hh,hs,lt_of_not_ge h]

/-- Endpoints can be assigned to adjoining cells in any consistent way. -/
theorem exists_minimum_denominator (x : ℝ) {L : ℝ} (hL : 0 < L) (hL1 : L ≤ 1)
    (J : Set ℝ) (hin : ∀ y, |y-x| < L/2 → y ∈ J) :
    ∃ p : ℚ, (p:ℝ) ∈ J ∧ 1/Real.sqrt L ≤ p.den ∧ (p.den:ℝ) ≤ 4/L ∧
      ∀ r : ℚ, (r:ℝ) ∈ J → 1/Real.sqrt L ≤ r.den → (r.den:ℝ) ≤ 4/L → p.den ≤ r.den := by
  classical
  let P := fun d : ℕ => ∃ r : ℚ, r.den = d ∧ (r:ℝ) ∈ J ∧
    1/Real.sqrt L ≤ r.den ∧ (r.den:ℝ) ≤ 4/L
  obtain ⟨r,hr,hlo,hhi⟩ := exists_admissible_den x hL hL1
  have hex : ∃ d, P d := ⟨r.den,r,rfl,hin _ hr,hlo,hhi⟩
  obtain ⟨p,he,hp,hp1,hp2⟩ := Nat.find_spec hex
  refine ⟨p,hp,hp1,hp2,fun q hq hq1 hq2 => he.trans_le ?_⟩
  exact Nat.find_min' hex ⟨q,rfl,hq,hq1,hq2⟩

/-- On an equally spaced grid the actual cellwise minimum denominators exist
and their upper tail has the claimed density. Here x₀ is the first center. -/
theorem grid_minimum_denominator_tail {K : ℕ} (x₀ L W : ℝ) (J : Fin K → Set ℝ)
    (hL : 0 < L) (hL1 : L ≤ 1) (hW : 0 < W) (hspan : W ≤ K*L)
    (hx : ∀ i : Fin K, |x₀+(i.val:ℝ)*L| ≤ 4)
    (hin : ∀ (i : Fin K) (y : ℝ), |y-(x₀+(i.val:ℝ)*L)| < L/2 → y ∈ J i) :
    ∃ p : Fin K → ℚ,
      (∀ i, ((p i):ℝ) ∈ J i ∧ 1/Real.sqrt L ≤ (p i).den ∧ ((p i).den:ℝ) ≤ 4/L ∧
        ∀ r : ℚ, (r:ℝ) ∈ J i → 1/Real.sqrt L ≤ r.den → (r.den:ℝ) ≤ 4/L → (p i).den ≤ r.den) ∧
      ∀ B : ℝ, 0 < B →
        (((univ.filter (fun i => B ≤ ((p i).den:ℝ))).card:ℕ):ℝ) ≤
          max 2 (1680/W) * ((K:ℝ)/(B^2*L) + K/B) := by
  classical
  let x := fun i : Fin K => x₀+(i.val:ℝ)*L
  choose p hp using fun i : Fin K => exists_minimum_denominator (x i) hL hL1 (J i) (hin i)
  refine ⟨p,hp,fun B hB => rare_denominator_tail x (fun i => (p i).den) hB hL hW hspan
    hx ?_ (fun i => (hp i).2.2.1) (fun i r hr => (hp i).2.2.2 r (hin i r hr))⟩
  intro i j hij
  have hz : (i.val:ℤ) ≠ j.val := by exact_mod_cast (fun h => hij (Fin.ext h))
  have hd : (1:ℝ) ≤ |(i.val:ℝ)-j.val| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hz)
  have he : x i - x j = ((i.val:ℝ)-j.val)*L := by dsimp [x]; ring
  rw [he,abs_mul,abs_of_pos hL]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hd hL.le

end
end RivatSargos2001
