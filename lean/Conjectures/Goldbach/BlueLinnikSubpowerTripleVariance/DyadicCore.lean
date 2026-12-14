import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.BinaryReduction
import Conjectures.Goldbach.LinnikTripleCenteredEnergy
import Conjectures.Goldbach.LinnikK3GrhOutsideL2Mass.SteppedParseval

/- LongPSDDefs -/
section

/-!
Arc and moment conventions for lengths between the two endpoint regimes.
The denominator set and tilt body are those of LinnikTripleCenteredEnergy
by ranko-sama (57de868b029435038cdb1efc946b5e09d7b17258).
-/

namespace GBLin.LongArc
open Finset MeasureTheory
open scoped Classical
open GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix GoldbachLiLiuMixedResidual
open GoldbachLinnikTriple (InGrhBody)

noncomputable section

def Range (N L : ℕ) : Prop :=
  7 * Nat.log 2 N ≤ 25 * L ∧ 10000 * L ≤ 9999 * Nat.log 2 N

def cut (N : ℕ) : ℕ := ⌊(N : ℝ) ^ Goldbach.eW.jw⌋₊

def S (N : ℕ) : ℝ → ℂ := wave N (LinnikFirstInput.clippedWeight (cut N))

def Z (L : ℕ) (t : ℝ) : ℂ := dyadic L t / (L : ℂ)

def rad (N : ℕ) : ℝ := (N : ℝ) ^ (1 / 100000 : ℝ) / (N : ℝ)

def cap (N : ℕ) : ℕ := ⌊(N : ℝ) ^ (49997 / 100000 : ℝ)⌋₊

def Q (N : ℕ) : Finset ℕ := stableArcDenominators (cap N)

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def maj (N : ℕ) : Set ℝ :=
  {t : ℝ | ∃ q ∈ Q N, ∃ a ∈ openNumerators q,
    ‖((t - (a : ℝ) / q : ℝ) : AddCircle (1 : ℝ))‖ ≤ rad N}

def shrink (L : ℕ) : ℝ := 1 - 1 / (L : ℝ) ^ 2

def body (L : ℕ) : Set ℝ :=
  {t : ℝ | InGrhBody ((shrink L : ℂ) * Z L t)}

def good (L : ℕ) : Set ℝ :=
  body L ∩ ((fun t : ℝ => t + 1 / 3) ⁻¹' body L) ∩
    ((fun t : ℝ => t + 2 / 3) ⁻¹' body L)

def int (N L : ℕ) (A : Set ℝ) (f : ℂ → ℝ) : ℝ :=
  (∫ t in Set.Ioc (0 : ℝ) 1 ∩ A, ‖S N t‖ ^ 2 * f (Z L t)) / (2 * (N : ℝ))

def discrete (N L i j : ℕ) : ℝ :=
  (1 / 2 : ℝ) * ∑ q ∈ (Q N).filter Squarefree, ∑ a ∈ openNumerators q,
    (1 / (q.totient : ℝ) ^ 2) * moment i j (Z L ((a : ℝ) / q))

end
end GBLin.LongArc

end

/- LongPSD -/
section

/-!
The three translates are coupled by their zero sum.  We use the integer
strip argument from §4 of LinnikTripleCenteredEnergy.lean by ranko-sama
(57de868b029435038cdb1efc946b5e09d7b17258), with a finer subdivision near
the right endpoint and new quadratic coefficients.
-/

namespace GBLin.LongPSD

open GoldbachLinnikTriple (InGrhBody intHalfspaces ymInt leftStripNodes checkAdj
  inGrhBody_x_bounds ymInt_sound min_div_of_nonneg_local max_div_of_nonneg_local
  convex_cube_corner_le mem_adj_cons_cons psd_three_of_sum_zero)

noncomputable def aW : ℝ := 142 / 1000
noncomputable def bW : ℝ := 99 / 1000

noncomputable def tripleRes (z : ℂ) : ℝ :=
  ‖z‖ ^ 6 - aW * ‖z‖ ^ 2 - bW * (z ^ 2).re

theorem tripleRes_eq_xy (z : ℂ) :
    tripleRes z =
      (z.re ^ 2 + z.im ^ 2) ^ 3 - (241 / 1000 : ℝ) * z.re ^ 2 - (43 / 1000 : ℝ) * z.im ^ 2 := by
  unfold tripleRes aW bW
  have hn : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have h6 : ‖z‖ ^ 6 = (‖z‖ ^ 2) ^ 3 := by ring
  have hre : (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := by
    rw [sq, Complex.mul_re]; ring
  rw [h6, hn, hre]
  ring

theorem tripleRes_abs_le (z : ℂ) (hz : ‖z‖ ≤ 1) : |tripleRes z| ≤ 2 := by
  have h2 : ‖z‖ ^ 2 ≤ 1 := (pow_le_pow_left₀ (norm_nonneg _) hz 2).trans_eq (by norm_num)
  have h6 : ‖z‖ ^ 6 ≤ 1 := (pow_le_pow_left₀ (norm_nonneg _) hz 6).trans_eq (by norm_num)
  have hre : |(z ^ 2).re| ≤ 1 := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_pow]
    exact h2
  have hre' := abs_le.mp hre
  unfold tripleRes aW bW
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg ‖z‖, pow_nonneg (norm_nonneg z) 6]

def gInt (u v : ℤ) : ℤ :=
  (u + v) ^ 3 - 2410000000000000 * u - 430000000000000 * v

def stripG (xlo xhi : ℤ) : ℤ :=
  let ym := ymInt xlo xhi
  let ulo := if 0 < xlo * xhi then min (xlo * xlo) (xhi * xhi) else 0
  let uhi := max (xlo * xlo) (xhi * xhi)
  let vhi := ym * ym
  max (max (gInt ulo 0) (gInt uhi 0)) (max (gInt ulo vhi) (gInt uhi vhi))

def rightStripNodes : List ℤ :=
  [5400, 5942, 6378, 6650, 6826, 6948, 7017, 7072, 7109, 7130, 7146, 7159, 7168, 7173, 7175, 7176]

def cut (hi j : ℤ) : ℤ := -4146 + (hi + 4146) * j / 12

def subcuts (hi : ℤ) : List ℤ :=
  [-4146, cut hi 1, cut hi 2, cut hi 3, cut hi 4, cut hi 5, cut hi 6,
    cut hi 7, cut hi 8, cut hi 9, cut hi 10, cut hi 11, hi]

def leftStripsOk : Bool :=
  checkAdj leftStripNodes (fun xlo xhi => decide (stripG xlo xhi ≤ 0))

def checkRightPair (xlo xhi : ℤ) : Bool :=
  let mg0 := stripG xlo xhi
  if mg0 ≤ 0 then true
  else
    let x1hi := (-xlo) / 2 + 1
    let cuts := subcuts x1hi
    checkAdj cuts (fun a1 b1 =>
      let a2 := max a1 (-xhi - b1)
      let b2 := -xlo - a1
      if b2 < a2 then true
      else
        let al1 := -stripG a1 b1
        let al2 := -stripG a2 b2
        decide (0 < al1 ∧ 0 < al2 ∧ mg0 * (al1 + al2) ≤ al1 * al2))

def rightStripsOk : Bool :=
  checkAdj rightStripNodes checkRightPair

set_option maxHeartbeats 4000000 in
theorem leftStripsOk_true : leftStripsOk = true := by decide

set_option maxHeartbeats 8000000 in
theorem rightStripsOk_true : rightStripsOk = true := by decide

theorem stripG_sound {z : ℂ} (hB : InGrhBody z) {xlo xhi : ℤ}
    (hlo : (xlo : ℝ) / 10000 ≤ z.re) (hhi : z.re ≤ (xhi : ℝ) / 10000) :
    tripleRes z ≤ (stripG xlo xhi : ℝ) / (10 ^ 24 : ℝ) := by
  obtain ⟨hym, hym0⟩ := ymInt_sound hB hlo hhi
  let ym := ymInt xlo xhi
  let ulo : ℤ := if 0 < xlo * xhi then min (xlo * xlo) (xhi * xhi) else 0
  let uhi : ℤ := max (xlo * xlo) (xhi * xhi)
  let vhi : ℤ := ym * ym
  have hulo0 : (0 : ℝ) ≤ (ulo : ℝ) / 10 ^ 8 := by
    dsimp only [ulo]
    split_ifs
    · have : (0 : ℤ) ≤ min (xlo * xlo) (xhi * xhi) := le_min (mul_self_nonneg xlo) (mul_self_nonneg xhi)
      exact div_nonneg (by exact_mod_cast this) (by positivity)
    · simp
  have hu1 : (ulo : ℝ) / 10 ^ 8 ≤ z.re ^ 2 := by
    dsimp only [ulo]
    split_ifs with hpos
    · have hcases : (0 < xlo ∧ 0 < xhi) ∨ (xlo < 0 ∧ xhi < 0) := by
        rcases lt_trichotomy xlo 0 with h1 | rfl | h1
        · right; exact ⟨h1, by nlinarith⟩
        · simp at hpos
        · left; exact ⟨h1, by nlinarith⟩
      rw [Int.cast_min, min_div_of_nonneg_local (by positivity)]
      rcases hcases with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
      · apply min_le_of_left_le
        have h1 : (0 : ℝ) ≤ (xlo : ℝ) / 10000 := by
          have : (0 : ℝ) < xlo := by exact_mod_cast hx1
          positivity
        have hsq := pow_le_pow_left₀ h1 hlo 2
        push_cast; linarith
      · apply min_le_of_right_le
        have h1 : (0 : ℝ) ≤ -(xhi : ℝ) / 10000 := by
          have : (xhi : ℝ) < 0 := by exact_mod_cast hx2
          linarith
        have hsq := pow_le_pow_left₀ h1 (show -(xhi : ℝ) / 10000 ≤ -z.re by linarith) 2
        push_cast; linarith
    · simpa using sq_nonneg z.re
  have hu2 : z.re ^ 2 ≤ (uhi : ℝ) / 10 ^ 8 := by
    dsimp only [uhi]
    rw [Int.cast_max, max_div_of_nonneg_local (by positivity)]
    rcases le_total 0 z.re with h | h
    · apply le_max_of_le_right
      have hsq := pow_le_pow_left₀ h hhi 2
      push_cast; linarith
    · apply le_max_of_le_left
      have hsq := pow_le_pow_left₀ (show 0 ≤ -z.re by linarith) (show -z.re ≤ -(xlo : ℝ) / 10000 by linarith) 2
      push_cast; linarith
  have hv2 : z.im ^ 2 ≤ (vhi : ℝ) / 10 ^ 8 := by
    have hsq := pow_le_pow_left₀ (abs_nonneg z.im) hym 2
    rw [sq_abs] at hsq
    dsimp only [vhi]
    push_cast
    linarith
  have hconv := convex_cube_corner_le (A := 241 / 1000) (B := 43 / 1000)
    hulo0 hu1 hu2 (sq_nonneg z.im) hv2
  rw [tripleRes_eq_xy]
  refine hconv.trans ?_
  have hgcast (a b : ℤ) :
      ((a : ℝ) / 10 ^ 8 + (b : ℝ) / 10 ^ 8) ^ 3 -
        (241 / 1000 : ℝ) * ((a : ℝ) / 10 ^ 8) - (43 / 1000 : ℝ) * ((b : ℝ) / 10 ^ 8) =
        (gInt a b : ℝ) / (10 ^ 24 : ℝ) := by
    unfold gInt
    push_cast
    ring
  have hg0 (a : ℤ) : ((a : ℝ) / 10 ^ 8 + 0) ^ 3 -
      (241 / 1000 : ℝ) * ((a : ℝ) / 10 ^ 8) - (43 / 1000 : ℝ) * 0 =
      (gInt a 0 : ℝ) / (10 ^ 24 : ℝ) := by
    simpa only [Int.cast_zero, zero_div] using hgcast a 0
  rw [hg0 ulo, hg0 uhi, hgcast ulo vhi, hgcast uhi vhi]
  unfold stripG
  dsimp only [ym, ulo, uhi, vhi]
  simp only [Int.cast_max, max_div_of_nonneg_local (by positivity : (0 : ℝ) ≤ 10 ^ 24)]
  exact le_rfl

theorem tripleRes_le_zero_of_left {z : ℂ} (hB : InGrhBody z) (hx : z.re ≤ (5400 / 10000 : ℝ)) :
    tripleRes z ≤ 0 := by
  have hxmin := (inGrhBody_x_bounds hB).1
  obtain ⟨c, d, hc, hd, hok⟩ := mem_adj_cons_cons z.re (u := -4146) (v := -2500)
    (tail := [0, 2500, 3500, 4300, 5000, 5400]) (b := 5400)
    (by decide) (by norm_num; linarith) (by norm_num; linarith) leftStripsOk_true
  have hsg : stripG c d ≤ 0 := of_decide_eq_true hok
  have hst := stripG_sound hB hc hd
  have h0 : (stripG c d : ℝ) / (10 ^ 24 : ℝ) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hsg) (by positivity)
  exact hst.trans h0

theorem tripleRes_orbit_psd_ordered {z₀ z₁ z₂ u₀ u₁ u₂ : ℂ}
    (hB0 : InGrhBody z₀) (hB1 : InGrhBody z₁) (hB2 : InGrhBody z₂)
    (hz : z₀ + z₁ + z₂ = 0) (hu : u₀ + u₁ + u₂ = 0)
    (h0big : (5400 / 10000 : ℝ) ≤ z₀.re) (h12 : z₁.re ≤ z₂.re) :
    tripleRes z₀ * ‖u₀‖ ^ 2 + tripleRes z₁ * ‖u₁‖ ^ 2 + tripleRes z₂ * ‖u₂‖ ^ 2 ≤ 0 := by
  have hx0max := (inGrhBody_x_bounds hB0).2
  have hx1min := (inGrhBody_x_bounds hB1).1
  have hx2min := (inGrhBody_x_bounds hB2).1
  have hxsum : z₀.re + z₁.re + z₂.re = 0 := by
    have h := congrArg Complex.re hz
    simpa only [Complex.add_re, Complex.zero_re] using h
  have hrlast : rightStripNodes.getLast? = some 7176 := by decide
  obtain ⟨xlo, xhi, hxlo, hxhi, hpair⟩ := mem_adj_cons_cons z₀.re
    (u := 5400) (v := 5942)
    (tail := [6378, 6650, 6826, 6948, 7017, 7072, 7109, 7130, 7146, 7159, 7168, 7173, 7175, 7176])
    hrlast h0big hx0max rightStripsOk_true
  unfold checkRightPair at hpair
  dsimp only at hpair
  by_cases hmg : stripG xlo xhi ≤ 0
  · have hr0 : tripleRes z₀ ≤ 0 := (stripG_sound hB0 hxlo hxhi).trans
      (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hmg) (by positivity))
    have hr1 : tripleRes z₁ ≤ 0 := tripleRes_le_zero_of_left hB1 (by linarith)
    have hr2 : tripleRes z₂ ≤ 0 := tripleRes_le_zero_of_left hB2 (by linarith)
    nlinarith [sq_nonneg ‖u₀‖, sq_nonneg ‖u₁‖, sq_nonneg ‖u₂‖]
  · rw [ite_eq_right hmg] at hpair
    set x1hi : ℤ := (-xlo) / 2 + 1
    let cuts := subcuts x1hi
    have hcuts_last : cuts.getLast? = some x1hi := rfl
    have hx1_le : z₁.re ≤ (x1hi : ℝ) / 10000 := by
      have h2x1 : 2 * z₁.re ≤ -(xlo : ℝ) / 10000 := by linarith
      have hint : (-xlo : ℤ) ≤ 2 * ((-xlo) / 2 + 1) := by omega
      have hcast : (-(xlo : ℝ)) ≤ 2 * (x1hi : ℝ) := by exact_mod_cast hint
      linarith
    have hpair' : checkAdj cuts (fun a1 b1 =>
        let a2 := max a1 (-xhi - b1)
        let b2 := -xlo - a1
        if b2 < a2 then true
        else decide (0 < -stripG a1 b1 ∧ 0 < -stripG a2 b2 ∧
          stripG xlo xhi * (-stripG a1 b1 + -stripG a2 b2) ≤ (-stripG a1 b1) * (-stripG a2 b2))) = true := hpair
    obtain ⟨a1, b1, ha1, hb1, hsub_ok⟩ := mem_adj_cons_cons z₁.re
      (u := -4146) (v := cut x1hi 1)
      (tail := [cut x1hi 2, cut x1hi 3, cut x1hi 4, cut x1hi 5, cut x1hi 6, cut x1hi 7,
        cut x1hi 8, cut x1hi 9, cut x1hi 10, cut x1hi 11, x1hi])
      hcuts_last hx1min hx1_le hpair'
    set a2 : ℤ := max a1 (-xhi - b1)
    set b2 : ℤ := -xlo - a1
    have ha2 : (a2 : ℝ) / 10000 ≤ z₂.re := by
      dsimp only [a2]
      rw [Int.cast_max, max_div_of_nonneg_local (by norm_num)]
      refine max_le (ha1.trans h12) ?_
      push_cast; linarith
    have hb2 : z₂.re ≤ (b2 : ℝ) / 10000 := by
      dsimp only [b2]
      push_cast; linarith
    have hab2 : ¬ b2 < a2 := by
      intro hlt
      have hltR : (b2 : ℝ) / 10000 < (a2 : ℝ) / 10000 :=
        div_lt_div_of_pos_right (by exact_mod_cast hlt) (by norm_num)
      linarith
    rw [ite_eq_right hab2] at hsub_ok
    obtain ⟨hal1_pos, hal2_pos, hharm⟩ := of_decide_eq_true hsub_ok
    let S : ℝ := 10 ^ 24
    have hS : 0 < S := by positivity
    let α₀ : ℝ := -tripleRes z₀
    let α₁ : ℝ := -tripleRes z₁
    let α₂ : ℝ := -tripleRes z₂
    let m0 : ℝ := (stripG xlo xhi : ℝ) / S
    let l1 : ℝ := ((-stripG a1 b1 : ℤ) : ℝ) / S
    let l2 : ℝ := ((-stripG a2 b2 : ℤ) : ℝ) / S
    have hα₀ : -m0 ≤ α₀ := by
      have := stripG_sound hB0 hxlo hxhi
      dsimp only [α₀, m0, S]; linarith
    have hα₁ : l1 ≤ α₁ := by
      have := stripG_sound hB1 ha1 hb1
      dsimp only [α₁, l1, S]; push_cast; linarith
    have hα₂ : l2 ≤ α₂ := by
      have := stripG_sound hB2 ha2 hb2
      dsimp only [α₂, l2, S]; push_cast; linarith
    have hl1 : 0 < l1 := div_pos (by exact_mod_cast hal1_pos) hS
    have hl2 : 0 < l2 := div_pos (by exact_mod_cast hal2_pos) hS
    have hm0 : 0 < m0 := div_pos (by exact_mod_cast (lt_of_not_ge hmg)) hS
    have hharmR : m0 * (l1 + l2) ≤ l1 * l2 := by
      dsimp only [m0, l1, l2]
      have hcast : (stripG xlo xhi : ℝ) * (((-stripG a1 b1 : ℤ) : ℝ) + ((-stripG a2 b2 : ℤ) : ℝ)) ≤
          ((-stripG a1 b1 : ℤ) : ℝ) * ((-stripG a2 b2 : ℤ) : ℝ) := by exact_mod_cast hharm
      have hdiv := div_le_div_of_nonneg_right hcast (sq_nonneg S)
      convert hdiv using 1 <;> field_simp [hS.ne']
    have h01 : 0 ≤ α₀ + α₁ := by nlinarith
    have h20 : 0 ≤ α₂ + α₀ := by nlinarith
    have h12' : 0 ≤ α₁ + α₂ := by linarith
    have hdet : 0 ≤ α₀ * α₁ + α₁ * α₂ + α₂ * α₀ := by
      have h1 : (-m0) * (α₁ + α₂) + α₁ * α₂ ≤ α₀ * (α₁ + α₂) + α₁ * α₂ := by nlinarith
      have h2 : 0 ≤ (-m0) * (α₁ + α₂) + α₁ * α₂ := by
        have h1m : m0 < l1 := by nlinarith
        have h2m : m0 < l2 := by nlinarith
        have hmono : (l1 - m0) * (l2 - m0) ≤ (α₁ - m0) * (α₂ - m0) :=
          mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
        nlinarith
      linarith
    have hpsd := psd_three_of_sum_zero hu h01 h12' h20 hdet
    dsimp only [α₀, α₁, α₂] at hpsd
    linarith

theorem tripleRes_orbit_psd {z₀ z₁ z₂ u₀ u₁ u₂ : ℂ}
    (hB0 : InGrhBody z₀) (hB1 : InGrhBody z₁) (hB2 : InGrhBody z₂)
    (hz : z₀ + z₁ + z₂ = 0) (hu : u₀ + u₁ + u₂ = 0) :
    tripleRes z₀ * ‖u₀‖ ^ 2 + tripleRes z₁ * ‖u₁‖ ^ 2 + tripleRes z₂ * ‖u₂‖ ^ 2 ≤ 0 := by
  by_cases h0 : (5400 / 10000 : ℝ) ≤ z₀.re
  · rcases le_total z₁.re z₂.re with h12 | h21
    · exact tripleRes_orbit_psd_ordered hB0 hB1 hB2 hz hu h0 h12
    · have h := tripleRes_orbit_psd_ordered (u₀ := u₀) (u₁ := u₂) (u₂ := u₁) hB0 hB2 hB1
        (by linear_combination hz) (by linear_combination hu) h0 h21
      linarith
  · by_cases h1 : (5400 / 10000 : ℝ) ≤ z₁.re
    · rcases le_total z₀.re z₂.re with h02 | h20
      · have h := tripleRes_orbit_psd_ordered (u₀ := u₁) (u₁ := u₀) (u₂ := u₂) hB1 hB0 hB2
          (by linear_combination hz) (by linear_combination hu) h1 h02
        linarith
      · have h := tripleRes_orbit_psd_ordered (u₀ := u₁) (u₁ := u₂) (u₂ := u₀) hB1 hB2 hB0
          (by linear_combination hz) (by linear_combination hu) h1 h20
        linarith
    · by_cases h2 : (5400 / 10000 : ℝ) ≤ z₂.re
      · rcases le_total z₀.re z₁.re with h01 | h10
        · have h := tripleRes_orbit_psd_ordered (u₀ := u₂) (u₁ := u₀) (u₂ := u₁) hB2 hB0 hB1
            (by linear_combination hz) (by linear_combination hu) h2 h01
          linarith
        · have h := tripleRes_orbit_psd_ordered (u₀ := u₂) (u₁ := u₁) (u₂ := u₀) hB2 hB1 hB0
            (by linear_combination hz) (by linear_combination hu) h2 h10
          linarith
      · have r0 := tripleRes_le_zero_of_left hB0 (le_of_not_ge h0)
        have r1 := tripleRes_le_zero_of_left hB1 (le_of_not_ge h1)
        have r2 := tripleRes_le_zero_of_left hB2 (le_of_not_ge h2)
        nlinarith [sq_nonneg ‖u₀‖, sq_nonneg ‖u₁‖, sq_nonneg ‖u₂‖]

end GBLin.LongPSD

end

/- LongPSDGood -/
section

/-!
Integrate the three translates simultaneously. Adapted from Sections 3–4
of LinnikTripleCenteredEnergy.lean by ranko-sama
(57de868b029435038cdb1efc946b5e09d7b17258). The contracted tilt body
leaves room for using whole cells in the exceptional-set estimate.
-/

namespace GBLin.LongArc

open scoped Classical BigOperators Interval
open MeasureTheory Finset GoldbachLiLiuFourier GoldbachLiLiuTransferArithmetic
open GoldbachLinnikTriple (dyadic_continuous norm_dyadic_div_le wave_continuous
  dyadic_periodic InGrhBody grhTilts inTiltBoth dyadic_orbit_sum_zero clippedWave_orbit_sum_zero)
open LongPSD

theorem S_continuous (N : ℕ) : Continuous (S N) := wave_continuous N _

theorem Z_continuous (L : ℕ) : Continuous (Z L) := (dyadic_continuous L).div_const _

theorem Z_norm_le {L : ℕ} (hL : 0 < L) (t : ℝ) : ‖Z L t‖ ≤ 1 :=
  norm_dyadic_div_le hL t

theorem Z_periodic (L : ℕ) : Function.Periodic (Z L) 1 := by
  intro t
  unfold Z
  rw [dyadic_periodic L t]

theorem S_periodic (N : ℕ) : Function.Periodic (S N) 1 := by
  intro t
  unfold S wave
  apply sum_congr rfl
  intro k _
  have harg : ((2 * Real.pi * ((k : ℝ) * (t + 1)) : ℝ) : ℂ) * Complex.I =
      ((2 * Real.pi * ((k : ℝ) * t) : ℝ) : ℂ) * Complex.I +
        (k : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
  unfold GoldbachLiLiuFourier.phase
  rw [harg, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

theorem body_periodic (L : ℕ) : Function.Periodic (fun t : ℝ => t ∈ body L) 1 := by
  intro t
  simp only [body, Set.mem_ofPred_eq, Z_periodic L t]

theorem good_periodic (L : ℕ) :
    Function.Periodic (fun t : ℝ => t ∈ good L) (1 / 3) := by
  intro t
  have h1 : t + 1 / 3 + 2 / 3 = t + 1 := by ring
  have h2 : t + 1 / 3 + 1 / 3 = t + 2 / 3 := by ring
  have hper : (t + 1 ∈ body L) = (t ∈ body L) := body_periodic L t
  change ((t + 1 / 3 ∈ body L ∧ t + 1 / 3 + 1 / 3 ∈ body L) ∧
      t + 1 / 3 + 2 / 3 ∈ body L) =
    ((t ∈ body L ∧ t + 1 / 3 ∈ body L) ∧ t + 2 / 3 ∈ body L)
  rw [h1, h2, hper]
  exact propext ⟨fun ⟨⟨hq, hr⟩, hp⟩ => ⟨⟨hp, hq⟩, hr⟩, fun ⟨⟨hp, hq⟩, hr⟩ => ⟨⟨hq, hr⟩, hp⟩⟩

theorem body_measurable (L : ℕ) : MeasurableSet (body L) := by
  let z := fun t => (shrink L : ℂ) * Z L t
  have hz : Continuous z := continuous_const.mul (Z_continuous L)
  have hre : Continuous (fun t : ℝ => (z t).re) := Complex.continuous_re.comp hz
  have him : Continuous (fun t : ℝ => (z t).im) := Complex.continuous_im.comp hz
  have hset : body L = ⋂ a ∈ ({a : Tilt | a ∈ grhTilts} : Set Tilt),
      ({t | a.x * (z t).re + a.y * (z t).im ≤ a.t - 69 / 1000} ∩
       {t | a.x * (z t).re - a.y * (z t).im ≤ a.t - 69 / 1000}) := by
    ext t
    simp [body, InGrhBody, inTiltBoth, z]
  rw [hset]
  apply MeasurableSet.biInter (List.finite_toSet grhTilts).countable
  intro a _
  exact (measurableSet_le ((continuous_const.mul hre).add (continuous_const.mul him)).measurable
    measurable_const).inter
    (measurableSet_le ((continuous_const.mul hre).sub (continuous_const.mul him)).measurable
      measurable_const)

theorem good_measurable (L : ℕ) : MeasurableSet (good L) :=
  ((body_measurable L).inter ((body_measurable L).preimage (measurable_id.add_const _))).inter
    ((body_measurable L).preimage (measurable_id.add_const _))

theorem minor_good {N L : ℕ} (hB : 3 ≤ cut N) (A : Set ℝ) (ha : MeasurableSet A)
    (hp : Function.Periodic (fun t => t ∈ A) (1 / 3)) :
    (∫ t in Set.Ioc (0 : ℝ) 1 ∩ (A ∩ good L),
        ‖S N t‖ ^ 2 * tripleRes ((shrink L : ℂ) * Z L t)) ≤ 0 := by
  let M := A ∩ good L
  have hAm : MeasurableSet M := ha.inter (good_measurable L)
  have hAper3 : Function.Periodic (fun t : ℝ => t ∈ M) (1 / 3) := by
    intro t
    simp only [M, Set.mem_inter_iff, hp t, good_periodic L t]
  have hAper1 : Function.Periodic (fun t : ℝ => t ∈ M) 1 := by
    convert hAper3.nat_mul 3 using 1; norm_num
  let F₀ (t : ℝ) := ‖S N t‖ ^ 2 * tripleRes ((shrink L : ℂ) * Z L t)
  have hF₀cont : Continuous F₀ := by
    have hR : Continuous (fun z : ℂ => tripleRes z) := by
      unfold tripleRes; fun_prop
    exact ((S_continuous N).norm.pow 2).mul (hR.comp (continuous_const.mul (Z_continuous L)))
  have hF₀per : Function.Periodic F₀ 1 := by
    intro t
    simp only [F₀, S_periodic N t, Z_periodic L t]
  let F := M.indicator F₀
  have hFper : Function.Periodic F 1 := by
    intro t; simp only [F, Set.indicator_apply, hAper1 t, hF₀per t]
  have hFint (a b : ℝ) : IntervalIntegrable F volume a b :=
    ⟨(hF₀cont.intervalIntegrable a b).1.indicator hAm,
     (hF₀cont.intervalIntegrable a b).2.indicator hAm⟩
  have hGint (a b : ℝ) : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume a b :=
    continuous_const.intervalIntegrable a b
  have hbound := GoldbachLiLiuThreeTranslate.integral_orbit_energy_le hFint hGint hFper
    (fun _ => rfl) (c := (1 : ℝ)) (fun t _ => ?_)
  · rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_indicator hAm,
      intervalIntegral.integral_zero, mul_zero] at hbound
    exact hbound
  · simp only [add_zero, mul_zero]
    have h13 : (t + 1 / 3 ∈ M) = (t ∈ M) := hAper3 t
    have h23 : (t + 2 / 3 ∈ M) = (t ∈ M) := by
      convert (hAper3.nat_mul 2) t using 2; norm_num
    by_cases ht : t ∈ M
    · have ht1 : t + 1 / 3 ∈ M := h13.mpr ht
      have ht2 : t + 2 / 3 ∈ M := h23.mpr ht
      simp only [F, Set.indicator_of_mem ht, Set.indicator_of_mem ht1, Set.indicator_of_mem ht2, F₀]
      have hzsum : (shrink L : ℂ) * Z L t + (shrink L : ℂ) * Z L (t + 1 / 3) +
          (shrink L : ℂ) * Z L (t + 2 / 3) = 0 := by
        unfold Z
        rw [← mul_add, ← mul_add, ← add_div, ← add_div, dyadic_orbit_sum_zero L t, zero_div, mul_zero]
      have husum : S N t + S N (t + 1 / 3) + S N (t + 2 / 3) = 0 :=
        clippedWave_orbit_sum_zero hB t
      have hpsd := tripleRes_orbit_psd ht.2.1.1 ht.2.1.2 ht.2.2 hzsum husum
      linarith
    · have ht1 : t + 1 / 3 ∉ M := fun h => ht (h13.mp h)
      have ht2 : t + 2 / 3 ∉ M := fun h => ht (h23.mp h)
      simp only [F, Set.indicator_of_notMem ht, Set.indicator_of_notMem ht1,
        Set.indicator_of_notMem ht2, add_zero, le_refl]

end GBLin.LongArc

end

/- LongPSDCut -/
section

/-!
The clipped prime sum differs negligibly from the full von Mangoldt sum.
The difference identity and logarithmic saving are adapted from
LinnikTripleCenteredEnergy.lean by ranko-sama
(57de868b029435038cdb1efc946b5e09d7b17258).
-/

namespace GBLin.LongArc
open Finset Filter MeasureTheory GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open LinnikK3Outside.SteppedVariance (sharpSum continuous_sharpSum)
open scoped Topology Interval Classical

theorem cut_tendsto : Tendsto cut atTop atTop :=
  tendsto_nat_floor_atTop.comp
    ((tendsto_rpow_atTop (show 0 < Goldbach.eW.jw by norm_num [Goldbach.eW.jw])).comp
      (tendsto_natCast_atTop_atTop (R := ℝ)))

theorem cut_le {N : ℕ} (hN : 1 ≤ N) : cut N ≤ N := by
  apply Nat.floor_le_of_le
  exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN)
    (show Goldbach.eW.jw ≤ 1 by norm_num [Goldbach.eW.jw])).trans_eq (Real.rpow_one _)

private theorem mass_any : ∀ᶠ N : ℕ in atTop, ∀ B : ℕ,
    (∫ t in Set.Ioc (0:ℝ) 1, ‖wave N (LinnikFirstInput.clippedWeight B) t‖^2)
      ≤ 2 * (N:ℝ) * Real.log N := by
  have htheta : Tendsto (fun N : ℕ => Chebyshev.theta (N : ℝ) / (N : ℝ)) atTop (𝓝 1) :=
    Chebyshev.tendsto_theta_div_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [htheta.eventually_lt_const (show (1:ℝ)<2 by norm_num),
    eventually_ge_atTop 1] with N h hN
  have hn : (0:ℝ) < N := by positivity
  intro B
  have hh := (realCorrelation_eq_primeDifferenceWeight N B 0).trans_le
    ((primeDifference_zero_le N B).trans
      (mul_le_mul_of_nonneg_right ((div_lt_iff₀ hn).mp h).le (Real.log_natCast_nonneg _)))
  simpa [realCorrelation, phase] using hh

theorem full_S_mass : ∀ᶠ N : ℕ in atTop,
    (∫ t in Set.Ioc (0:ℝ) 1, ‖S N t‖^2) ≤ 2 * (N:ℝ) * Real.log N := by
  filter_upwards [mass_any] with N h
  exact h _

theorem Sp_continuous (N : ℕ) : Continuous (Sp N) := by
  unfold Sp ph
  fun_prop

theorem Sp_eq (N : ℕ) : Sp N = wave N (LinnikFirstInput.clippedWeight 0) := by
  ext1 t
  apply sum_congr rfl
  intro p _
  by_cases hp : p.Prime
  · simp [LinnikFirstInput.clippedWeight, pw, hp, hp.pos, ph, phase]
  · simp [LinnikFirstInput.clippedWeight, pw, hp, ph, phase]

theorem Sp_sub_S {N : ℕ} (hn : 1 ≤ N) (t : ℝ) : Sp N t - S N t = Sp (cut N) t := by
  unfold Sp S wave LinnikFirstInput.clippedWeight
  rw [← Finset.sum_sub_distrib]
  have hsub_rng : range (cut N + 1) ⊆ range (N + 1) :=
    Finset.range_mono (Nat.succ_le_succ (cut_le hn))
  rw [← sum_subset hsub_rng]
  · apply sum_congr rfl
    intro p hp
    have hpB := Nat.lt_succ_iff.mp (mem_range.mp hp)
    have hnot : ¬ (cut N < p ∧ Nat.Prime p) := by omega
    simp [hnot]
  · intro p _ hnot
    have hpB : cut N < p := by
      simp only [mem_range] at hnot
      omega
    by_cases hpr : Nat.Prime p <;> simp [pw, hpB, hpr, ph, phase]

private theorem Sp_sub_SΛ {N : ℕ} (hn : 1 ≤ N) :
    (∫ t in Set.Ioc (0:ℝ) 1, ‖Sp N t - (sharpSum N ArithmeticFunction.vonMangoldt) t‖^2) ≤ 2*Real.sqrt N*(Real.log N)^2 := by
  have hh := primePowerRemoval_L2_le hn 0
  have he : windowWeightedSum 0 N ArithmeticFunction.vonMangoldt = (sharpSum N ArithmeticFunction.vonMangoldt) := by
    ext1 t
    unfold sharpSum windowWeightedSum
    rw [show Icc 1 N = Ioc 0 N by ext n; simp only [mem_Ioc,mem_Icc]; omega]
    rfl
  rw [he, ← Sp_eq, intervalIntegral.integral_of_le zero_le_one] at hh
  simpa only [norm_sub_rev ((sharpSum N ArithmeticFunction.vonMangoldt) _) (Sp N _)] using hh

private theorem two_short (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (∫ t in Set.Ioc (0:ℝ) 1, ‖Sp N t - S N t‖ ^ 2)
        ≤ ε * N / (Real.log N)^4 ∧
      (∫ t in Set.Ioc (0:ℝ) 1,
          ‖Sp N t - sharpSum N ArithmeticFunction.vonMangoldt t‖ ^ 2)
        ≤ ε * N / (Real.log N)^4 := by
  have hs : 0 < (1 - Goldbach.eW.jw : ℝ) := by norm_num [Goldbach.eW.jw]
  have hratio : Tendsto (fun N : ℕ =>
      (N : ℝ) ^ Goldbach.eW.jw * Real.log N ^ 6 / N) atTop (𝓝 0) := by
    have hlo := ((isLittleO_log_rpow_rpow_atTop ((6 : ℕ) : ℝ) hs).tendsto_div_nhds_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    apply hlo.congr'
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hn : (0 : ℝ) < N := by positivity
    simp only [Function.comp_apply, Real.rpow_natCast]
    rw [Real.rpow_sub hn, Real.rpow_one]
    field_simp [hn.ne', (Real.rpow_pos_of_pos hn Goldbach.eW.jw).ne']
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 1, hlog.eventually_ge_atTop 1,
      cut_tendsto.eventually_ge_atTop 1, cut_tendsto.eventually mass_any,
      hratio.eventually_lt_const (show 0 < ε / 2 by positivity)] with N hN hl hcut hmass hlim
  have hn : (0:ℝ) < N := by positivity
  change 1 ≤ Real.log N at hl
  have hlogp : 0 < Real.log N := by linarith
  have hh : 2 * (N:ℝ)^Goldbach.eW.jw * Real.log N ^ 2 ≤ ε * N / (Real.log N)^4 := by
    rw [le_div_iff₀ (by positivity)]
    have hx := (div_lt_iff₀ hn).mp hlim
    linarith
  constructor
  · simp_rw [Sp_sub_S hN, Sp_eq (cut N)]
    refine (hmass 0).trans (le_trans ?_ hh)
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by norm_num)
    · exact (Real.log_le_log (by positivity) (show (cut N : ℝ) ≤ N by exact_mod_cast cut_le hN)).trans
        (by nlinarith)
    · exact Real.log_natCast_nonneg _
    · positivity
  · refine (Sp_sub_SΛ hN).trans (le_trans ?_ hh)
    rw [Real.sqrt_eq_rpow]
    gcongr
    · exact_mod_cast hN
    · norm_num [Goldbach.eW.jw]

theorem clip_energy (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (∫ t in Set.Ioc (0:ℝ) 1, ‖Sp N t - S N t‖ ^ 2) ≤ ε * N / (Real.log N)^4 :=
  (two_short ε hε).mono fun _ h => h.1

theorem cut_energy (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (∫ t in Set.Ioc (0:ℝ) 1, ‖S N t - sharpSum N ArithmeticFunction.vonMangoldt t‖ ^ 2)
        ≤ ε * N / (Real.log N)^4 := by
  filter_upwards [two_short (ε / 4) (by positivity)] with N h
  let F := sharpSum N ArithmeticFunction.vonMangoldt
  have cF : Continuous F := continuous_sharpSum _ _
  have hh (A B : ℝ → ℂ) (ha : Continuous A) (hb : Continuous B) :
      IntegrableOn (fun t => ‖A t - B t‖ ^ 2) (Set.Ioc (0:ℝ) 1) :=
    ((ha.sub hb).norm.pow 2).integrableOn_Ioc
  calc
    _ ≤ ∫ t in Set.Ioc (0:ℝ) 1, 2 * ‖Sp N t - S N t‖ ^ 2 + 2 * ‖Sp N t - F t‖ ^ 2 := by
      apply integral_mono (hh _ _ (S_continuous _) cF)
        (((hh _ _ (Sp_continuous _) (S_continuous _)).const_mul _).add
          ((hh _ _ (Sp_continuous _) cF).const_mul _))
      intro t
      have ht := GoldbachLinnikTriple.norm_sq_add_le_weighted 1 zero_lt_one
        (S N t - Sp N t) (Sp N t - F t)
      rw [sub_add_sub_cancel, norm_sub_rev (S N t) (Sp N t)] at ht
      norm_num at ht
      exact ht
    _ ≤ _ := by
      rw [integral_add ((hh _ _ (Sp_continuous _) (S_continuous _)).const_mul _)
        ((hh _ _ (Sp_continuous _) cF).const_mul _), integral_const_mul, integral_const_mul]
      unfold F
      exact (add_le_add (mul_le_mul_of_nonneg_left h.1 (by norm_num : (0:ℝ) ≤ 2))
        (mul_le_mul_of_nonneg_left h.2 (by norm_num : (0:ℝ) ≤ 2))).trans_eq (by ring)

end GBLin.LongArc

end

/- LongPSDMass -/
section

/-!
The stable denominator set contains a slightly shorter initial interval.
We use the squarefree totient asymptotic of
Conjectures.Cuts.Task6fd7a6e0b05b27520b40eae8 and the logarithm
bounds of LinnikTripleCenteredEnergy.lean.
-/

namespace GBLin.LongArc
open Filter Finset GoldbachLiLiuCanonicalPrefix GoldbachLiLiuStableTotientProof
open GoldbachLinnikTriple (natLog_tendsto natLog_real_bounds maxDenominator_bounds_local)
open scoped Classical Topology

theorem range_eventually {P : ℕ → Prop} (hP : ∀ᶠ L : ℕ in atTop, P L) :
    ∀ᶠ N : ℕ in atTop, ∀ L, Range N L → P L := by
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 hP
  filter_upwards [natLog_tendsto.eventually_ge_atTop (25 * L₀)] with N hN
  intro L hr
  apply hL₀
  have := hr.1
  omega

theorem cap_tendsto : Tendsto cap atTop atTop :=
  tendsto_nat_floor_atTop.comp
    ((tendsto_rpow_atTop (show (0 : ℝ) < 49997/100000 by norm_num)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ)))

theorem Q_covers {N q : ℕ} (hq : 1 ≤ q) (h : 3 * q ≤ cap N) : q ∈ Q N :=
  mem_filter.mpr ⟨mem_Icc.mpr ⟨hq, by omega⟩, (maxDenominator_bounds_local q).2.trans h⟩

theorem Q_interval : ∀ᶠ N : ℕ in atTop, Icc 1 ⌊(N : ℝ) ^ (49995 / 100000 : ℝ)⌋₊ ⊆ Q N := by
  have hp : Tendsto (fun N : ℕ => (N:ℝ)^(2/100000:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<2/100000)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hp.eventually_ge_atTop 3, eventually_ge_atTop 1] with N hh hN
  intro q hq
  obtain ⟨hq,hq'⟩ := mem_Icc.mp hq
  apply Q_covers hq
  apply Nat.le_floor
  rw [show (49997 / 100000 : ℝ) = 2 / 100000 + 49995 / 100000 by norm_num,
    Real.rpow_add (by positivity)]
  push_cast
  exact mul_le_mul hh ((Nat.le_floor_iff (by positivity)).mp hq') (by positivity) (by positivity)

private theorem mass_eq (N : ℕ) :
    (∑ q ∈ (Q N).filter Squarefree, 1 / (q.totient : ℝ)) =
    ∑ q ∈ Q N, squarefreeTotientMass q := by
  rw [sum_filter]
  apply sum_congr rfl
  intro q _
  rw [squarefreeTotientMass_apply]
  by_cases h : Squarefree q
  · rw [ite_eq_left h, show (ArithmeticFunction.moebius q : ℝ) ^ 2 = 1 by
      exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree h]
  · rw [ite_eq_right h, ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]
    norm_num

theorem totient_mass_upper : ∀ᶠ N : ℕ in atTop,
    (∑ q ∈ (Q N).filter Squarefree, 1 / (q.totient : ℝ)) ≤ 2 * Real.log N := by
  have h := squarefreeTotientMass_sum_div_log_tendsto.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_gt_atTop 1,
    h.eventually_lt_const (show (1:ℝ)<2 by norm_num)] with N hN h
  have h1 : (1 : ℝ) < N := by exact_mod_cast hN
  simp only [Function.comp_apply, Nat.floor_natCast] at h
  rw [mass_eq]
  refine le_trans ?_ ((div_lt_iff₀ (Real.log_pos h1)).mp h).le
  apply sum_le_sum_of_subset_of_nonneg
  · intro q hq
    obtain ⟨hq,hq'⟩ := mem_Icc.mp (mem_filter.mp hq).1
    exact mem_Icc.mpr ⟨hq, hq'.trans (Nat.floor_le_of_le
      ((Real.rpow_le_rpow_of_exponent_le h1.le
        (by norm_num : (49997/100000 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)))⟩
  · intro q _ _
    rw [squarefreeTotientMass_apply]
    positivity

theorem totient_mass_lower : ∀ᶠ N : ℕ in atTop,
    (4999/10000:ℝ) * (6931/10000) * (Nat.log 2 N:ℝ) ≤
    ∑ q ∈ (Q N).filter Squarefree, 1 / (q.totient : ℝ) := by
  have hp : Tendsto (fun N : ℕ => (N:ℝ)^(49995/100000:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<49995/100000)).comp tendsto_natCast_atTop_atTop
  have h := squarefreeTotientMass_sum_div_log_tendsto.comp hp
  filter_upwards [eventually_gt_atTop 1, Q_interval,
    h.eventually_const_lt (show (99999/100000:ℝ)<1 by norm_num)] with N hN hQ h
  have h1 : (1:ℝ) < N := by exact_mod_cast hN
  have h0 := zero_lt_one.trans h1
  have hlog := Real.log_pos h1
  simp only [Function.comp_apply, Real.log_rpow h0] at h
  have hv := (lt_div_iff₀ (by positivity)).mp h
  rw [mass_eq]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hQ
    (fun q _ _ => by rw [squarefreeTotientMass_apply]; positivity))
  have hnat := (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mp
    (natLog_real_bounds hN.le).2
  have h2 : (6931/10000 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hmul := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) (Nat.log 2 N))
  linarith

end GBLin.LongArc

end

/- LongHeadRows -/
section

/-!
Gram inputs for the short orbit list. The packed counters and the reflection
and normalization steps are adapted from Conjectures.Cuts.Task6fd7a6e0b05b27520b40eae8,
GoldbachLiLiuPackedHead. Here the rows represent the antisymmetric linear term
and the unmixed cube.
-/

namespace GBLin.LongArc.Head
open Finset GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix GoldbachLiLiuPackedHead
open GoldbachLiLiuStationaryHeadArithmetic GoldbachLiLiuMixedHeadArithmetic
open scoped ComplexConjugate

def anti (r : HeadRow) : List ℤ :=
  let a := (packedOrbitCounts r).1
  List.zipWith (fun x y => (x : ℤ) - (y : ℤ)) a (a.headD 0 :: a.tail.reverse)

def cube (r : HeadRow) : List ℤ :=
  (packedOrbitCounts r).2.2.map Int.ofNat

def denA (r : HeadRow) : ℤ := 2 * (rowTotient r)^2 * (r.period : ℤ)^2
def denC (r : HeadRow) : ℤ := (rowTotient r)^2 * (r.period : ℤ)^6

def scoreA (r : HeadRow) : ℤ :=
  rowGramNumerator r (anti r) * 1000000000000 / denA r

def scoreC (r : HeadRow) : ℤ :=
  - (-(rowGramNumerator r (cube r)) * 1000000000000 / denC r)

def scores (l : List HeadRow) : ℤ × ℤ :=
  ((l.map scoreA).sum, (l.map scoreC).sum)

theorem scores_append (l m : List HeadRow) :
    scores (l ++ m) = ((scores l).1 + (scores m).1, (scores l).2 + (scores m).2) := by
  simp [scores]

end GBLin.LongArc.Head

end

/- LongHeadSpectra -/
section

/-!
The Fourier identities here adapt the proofs of mixedCountRow_get,
mixedCountRow_spectrum and normalize_linearGram in GoldbachLiLiuPackedHead,
Conjectures.Cuts.Task6fd7a6e0b05b27520b40eae8. The two transforms are
z - conj z and z cubed.
-/

namespace GBLin.LongArc.Head
open Finset GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix GoldbachLiLiuPackedHead
open GoldbachLiLiuStationaryHeadArithmetic GoldbachLiLiuMixedHeadArithmetic
open scoped ComplexConjugate

theorem index {r : HeadRow} (hr : r ∈ headShort) :
    HeadIndexFacts r ∧ r.period ≤ 36 := by
  exact ⟨headIndexFacts_of_validRow (List.all_eq_true.mp headShort_valid r hr),
    (of_decide_eq_true (List.all_eq_true.mp headShort_range r hr)).2⟩

private theorem reverse_index (a : List ℕ) {q j : ℕ} (hlen : a.length = q) (hj : j < q) :
    (a.headD 0 :: a.tail.reverse)[j]? = a[negativeResidue q j]? := by
  cases j with
  | zero =>
    rw [negativeResidue, Nat.sub_zero, Nat.mod_self, List.getElem?_cons_zero]
    cases a with
    | nil => simp at hlen; omega
    | cons _ _ => rfl
  | succ j =>
    have ht : j < a.tail.length := by simp [List.length_tail, hlen]; omega
    rw [List.getElem?_cons_succ, List.getElem?_reverse ht, List.getElem?_tail,
      negativeResidue, Nat.mod_eq_of_lt (show q - (j+1) < q by omega), List.length_tail, hlen]
    congr 1
    omega

private theorem residues_lt {r : HeadRow} (hq : 0 < r.modulus) :
    ∀ n ∈ orbitResidues r, n < r.modulus := by
  intro n hn
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hn
  exact Nat.mod_lt _ hq

private theorem anti_get {r : HeadRow} (hq : 0 < r.modulus) (hp : r.period ≤ 36)
    {j : ℕ} (hj : j < r.modulus) :
    (anti r)[j]?.getD 0 = ((orbitResidues r).count j : ℤ) -
      ((orbitResidues r).count (negativeResidue r.modulus j) : ℤ) := by
  let a := (List.range r.modulus).map (fun i => (orbitResidues r).count i)
  have get (i : ℕ) (hi : i < r.modulus) : a[i]? = some ((orbitResidues r).count i) := by
    simp [a, List.getElem?_range hi]
  unfold anti
  rw [packedOrbitCounts_eq r hq hp]
  change (List.zipWith (fun x y => (x : ℤ) - (y : ℤ)) a (a.headD 0 :: a.tail.reverse))[j]?.getD 0 = _
  have cv (u : List ℕ) : (u : List ℤ) = u.map Int.ofNat := by
    induction u with
    | nil => rfl
    | cons x l ih =>
      change (x : ℤ) :: (l : List ℤ) = Int.ofNat x :: l.map Int.ofNat
      rw [ih]
      rfl
  change (List.zipWith (· - ·) (a : List ℤ) ((a.headD 0 :: a.tail.reverse : List ℕ) : List ℤ))[j]?.getD 0 = _
  rw [cv a, cv (a.headD 0 :: a.tail.reverse), List.getElem?_zipWith, List.getElem?_map,
    List.getElem?_map (l := a.headD 0 :: a.tail.reverse), reverse_index a (by simp [a]) hj, get j hj,
    get (negativeResidue r.modulus j) (Nat.mod_lt _ hq)]
  rfl

private theorem anti_spectrum {r : HeadRow} (f : HeadIndexFacts r) (hp : r.period ≤ 36)
    (a : ℕ) :
    weightedCharacterSum r.modulus a 1 (fun j => (anti r)[j]?.getD 0) =
      (r.period : ℂ) * (orbitMean r a - conj (orbitMean r a)) := by
  let q := r.modulus
  let O := orbitResidues r
  have hq : 0 < r.modulus := Nat.zero_lt_of_lt f.nontrivial
  have hO : ∀ n ∈ O, n < q := residues_lt hq
  have hn : ∀ j ∈ O.map (negativeResidue q), j < q := by
    intro j hj
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp hj
    exact Nat.mod_lt _ hq
  have hk : (r.period : ℂ) ≠ 0 := by exact_mod_cast f.positivePeriod.ne'
  calc
    _ = ∑ j ∈ range q, ((O.count j : ℂ) - ((O.map (negativeResidue q)).count j : ℂ)) *
          headCharacter q a (j : ℤ) := by
        apply sum_congr rfl
        intro j hj
        dsimp only
        rw [anti_get hq hp (mem_range.mp hj), count_negativeResidue hq O hO (mem_range.mp hj),
          Int.cast_sub, Int.cast_natCast, Int.cast_natCast, one_mul]
    _ = orbitSpectrum q a O - conj (orbitSpectrum q a O) := by
        simp only [sub_mul, sum_sub_distrib]
        rw [count_spectrum_eq a O hO, count_spectrum_eq a _ hn, orbit_spectrum_conj hq a O hO]
    _ = _ := by
        unfold orbitMean
        simp only [map_div₀, map_natCast, O, q]
        field_simp

private theorem cube_spectrum {r : HeadRow} (f : HeadIndexFacts r) (hp : r.period ≤ 36)
    (a : ℕ) :
    weightedCharacterSum r.modulus a 1 (fun j => (cube r)[j]?.getD 0) =
      (r.period : ℂ)^3 * (orbitMean r a)^3 := by
  let q := r.modulus
  let O := orbitResidues r
  let V := words q O O
  let W := words q O V
  have hq : 0 < r.modulus := Nat.zero_lt_of_lt f.nontrivial
  have hk : (r.period : ℂ) ≠ 0 := by exact_mod_cast f.positivePeriod.ne'
  calc
    _ = ∑ j ∈ range q, (W.count j : ℂ) * headCharacter q a (j : ℤ) := by
        apply sum_congr rfl
        intro j hj
        have h : (cube r)[j]?.getD 0 = (W.count j : ℤ) := by
          simp [cube, packedOrbitCounts_eq r hq hp, List.getElem?_range (mem_range.mp hj), W, V, O, q]
        dsimp only
        rw [h, Int.cast_natCast, one_mul]
    _ = orbitSpectrum q a O ^ 3 := by
        rw [count_spectrum_eq a W (word_lt hq O V), orbit_spectrum_convolve hq a O V,
          orbit_spectrum_convolve hq a O O]
        ring
    _ = _ := by
        change orbitSpectrum r.modulus a (orbitResidues r) ^ 3 = _
        rw [orbitMean, div_pow, mul_div_cancel₀ _ (pow_ne_zero 3 hk)]

private theorem real_gram {r : HeadRow} (f : HeadIndexFacts r) (row : List ℤ)
    (hrow : row.length = r.modulus) :
    (rowGramNumerator r row : ℝ) =
      ∑ a ∈ openNumerators r.modulus,
        ‖weightedCharacterSum r.modulus a 1 (fun j => row[j]?.getD 0)‖^2 := by
  have h := gram_raw_fourier r f.squarefree row hrow f.factorsProduct f.distinct f.primes f.factorsSet
  have he := congrArg Complex.reAddGroupHom h
  rw [map_sum] at he
  simpa only [Complex.coe_reAddGroupHom, Complex.ofReal_re, Complex.intCast_re] using he.symm


noncomputable def gap (q : ℕ) : ℝ :=
  ∑ a ∈ openNumerators q, (1 / (q.totient : ℝ)^2) *
    (‖oddOrbitLimit q a‖^2 - (oddOrbitLimit q a ^ 2).re)

theorem gap_nonneg (q : ℕ) : 0 ≤ gap q := by
  unfold gap
  refine sum_nonneg fun a _ => mul_nonneg (by positivity) (sub_nonneg.mpr ?_)
  rw [← norm_pow]
  exact Complex.re_le_norm _

private theorem norm_anti (z : ℂ) : ‖z - conj z‖^2 = 2 * (‖z‖^2 - (z^2).re) := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply,
    Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im, pow_two, Complex.mul_re]
  ring

theorem anti_raw {r : HeadRow} (f : HeadIndexFacts r) (hp : r.period ≤ 36) :
    (rowGramNumerator r (anti r) : ℝ) = gap r.modulus * (denA r : ℝ) := by
  have hq : 0 < r.modulus := Nat.zero_lt_of_lt f.nontrivial
  have hφ : (r.modulus.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hq).ne'
  have hlen : (anti r).length = r.modulus := by
    let x := (packedOrbitCounts r).1
    have hl : x.length = r.modulus := by simp [x, packedOrbitCounts_eq r hq hp]
    have cv (a : List ℕ) : (a : List ℤ).length = a.length := by
      induction a with
      | nil => rfl
      | cons z l ih =>
        change ((z : ℤ) :: (l : List ℤ)).length = _
        rw [List.length_cons, ih, List.length_cons]
    change (List.zipWith (· - ·) (x : List ℤ) ((x.headD 0 :: x.tail.reverse : List ℕ) : List ℤ)).length = _
    rw [List.length_zipWith, cv x, cv (x.headD 0 :: x.tail.reverse), List.length_cons,
      List.length_reverse, List.length_tail, hl]
    omega
  rw [real_gram f _ hlen, gap, sum_mul]
  apply sum_congr rfl
  intro a _
  rw [anti_spectrum f hp a, norm_mul, Complex.norm_natCast, mul_pow, norm_anti,
    orbitMean_eq_oddOrbitLimit r f a, denA, f.totient]
  push_cast
  field_simp

theorem cube_raw {r : HeadRow} (f : HeadIndexFacts r) (hp : r.period ≤ 36) :
    (rowGramNumerator r (cube r) : ℝ) =
      GoldbachLinnikTriple.modulusSixthGram r.modulus * (denC r : ℝ) := by
  have hq : 0 < r.modulus := Nat.zero_lt_of_lt f.nontrivial
  have hφ : (r.modulus.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hq).ne'
  have hlen : (cube r).length = r.modulus := by
    simp [cube, packedOrbitCounts_eq r hq hp]
  rw [real_gram f _ hlen, GoldbachLinnikTriple.modulusSixthGram, sum_mul]
  apply sum_congr rfl
  intro a _
  rw [cube_spectrum f hp a, norm_mul, norm_pow, Complex.norm_natCast, norm_pow,
    orbitMean_eq_oddOrbitLimit r f a, denC, f.totient]
  push_cast
  field_simp

end GBLin.LongArc.Head

end

/- LongHeadNumbers -/
section

/-! Exact integer sums on the shared GoldbachLiLiuMixedHeadArithmetic blocks. -/

namespace GBLin.LongArc.Head
open GoldbachLiLiuMixedHeadArithmetic

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem block1 : scores shortPart1 = (64814814814, 9702624641) := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem block2 : scores shortPart2 = (58593750000, 1988559702) := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem block3 : scores shortPart3 = (19310800844, 374675609) := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem block4 : scores shortPart4 = (6655092592, 55290729) := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem block5 : scores shortPart5 = (7191312903, 71926068) := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem block6 : scores shortPart6 = (2258757513, 55477959) := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem block7 : scores shortPart7 = (4637446470, 75251235) := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem block8 : scores shortPart8 = (3909437841, 29192372) := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem block9 : scores shortPart9 = (1501682526, 3947251) := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem block10 : scores shortPart10 = (2388553385, 72541046) := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem block11 : scores shortPart11 = (880839810, 45906963) := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem block12 : scores shortPart12 = (407163707, 778109) := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem block13 : scores shortPart13 = (1458875036, 10098723) := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem block14 : scores shortPart14 = (870108645, 1273677) := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem block15 : scores shortPart15 = (826073535, 97192372) := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem block16 : scores shortPart16 = (947899548, 13330906) := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem block17 : scores shortPart17 = (757864653, 10298048) := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem block18 : scores shortPart18 = (748481592, 6099583) := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem block19 : scores shortPart19 = (960733658, 27814226) := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem block20 : scores shortPart20 = (183820724, 1610468) := by decide +kernel

theorem score_total : scores headShort = (179303509796, 12643889687) := by
  simp only [headShort, scores_append,
    block1, block2, block3, block4, block5,
    block6, block7, block8, block9, block10,
    block11, block12, block13, block14, block15,
    block16, block17, block18, block19, block20]
  norm_num

end GBLin.LongArc.Head

end

/- LongHead -/
section

/-!
Bounds for the second and sixth orbit moments. The finite index list and
the comparison with the binary mass use GoldbachLiLiuPackedHead and
GoldbachLiLiuFourier in Conjectures.Cuts.Task6fd7a6e0b05b27520b40eae8.
The sixth-moment reduction follows GoldbachLinnikTriple.oddTripleResGram_eq
by ranko-sama (57de868b029435038cdb1efc946b5e09d7b17258).
-/

namespace GBLin.LongArc
open Head Finset Filter GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix GoldbachLiLiuPackedHead
open GoldbachLiLiuStationaryHeadArithmetic GoldbachLiLiuMixedHeadArithmetic
open GoldbachLiLiuMixedResidual GoldbachLinnikTriple
open scoped ComplexConjugate

namespace Head
private theorem scale_lb {m d : ℤ} {x : ℝ} (hd : 0 < d) (h : (m : ℝ) = x * (d : ℝ)) :
    (((m * 1000000000000 / d : ℤ) : ℝ)) ≤ x * 1000000000000 := by
  have he : (↑(m * 1000000000000 / d : ℤ) : ℝ) * d ≤ (m : ℝ) * 1000000000000 := by
    exact_mod_cast Int.ediv_mul_le (m * 1000000000000) hd.ne'
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  apply le_of_mul_le_mul_right _ hd'
  rw [h] at he
  linarith only [he]

private theorem scoreA_le (r : HeadRow) (hr : r ∈ headShort) :
    (scoreA r : ℝ) ≤ gap r.modulus * 1000000000000 := by
  obtain ⟨f, hp⟩ := Head.index hr
  have hq : 0 < r.modulus := Nat.zero_lt_of_lt f.nontrivial
  have hk := f.positivePeriod
  have ht := Nat.totient_pos.mpr hq
  exact scale_lb (by rw [denA, f.totient]; positivity) (anti_raw f hp)

private theorem le_scoreC (r : HeadRow) (hr : r ∈ headShort) :
    modulusSixthGram r.modulus * 1000000000000 ≤ (scoreC r : ℝ) := by
  obtain ⟨f, hp⟩ := Head.index hr
  have hq : 0 < r.modulus := Nat.zero_lt_of_lt f.nontrivial
  have hk := f.positivePeriod
  have ht := Nat.totient_pos.mpr hq
  have hd : 0 < denC r := by rw [denC, f.totient]; positivity
  have he : (↑(-(rowGramNumerator r (cube r))) : ℝ) =
      -modulusSixthGram r.modulus * (denC r : ℝ) := by
    rw [Int.cast_neg, cube_raw f hp, neg_mul]
  have e := scale_lb hd he
  rw [scoreC, Int.cast_neg]
  linarith only [e]

private theorem cert_scale (f : ℕ → ℝ) :
    (∑ q ∈ certificateModuli, f q) * 1000000000000 =
      (headShort.map fun r => f r.modulus * 1000000000000).sum := by
  rw [sum_mul, certificateModuli, List.sum_toFinset _ headShort_distinct, List.map_map]
  rfl

private theorem score_cast (f : HeadRow → ℤ) :
    (headShort.map (fun r => (f r : ℝ))).sum = ((headShort.map f).sum : ℤ) := by
  rw [Int.cast_list_sum, List.map_map]
  rfl

theorem cert_gap : (17930 : ℝ) / 100000 ≤ ∑ q ∈ certificateModuli, gap q := by
  have h : (headShort.map (fun r => (scoreA r : ℝ))).sum ≤
      (headShort.map (fun r => gap r.modulus * 1000000000000)).sum :=
    List.sum_le_sum scoreA_le
  rw [← cert_scale, score_cast] at h
  change ((scores headShort).1 : ℝ) ≤ _ at h
  rw [score_total] at h
  norm_num at h
  linarith only [h]

theorem cert_sixth : (∑ q ∈ certificateModuli, modulusSixthGram q) ≤
    (12643889687 : ℝ) / 1000000000000 := by
  have h : (headShort.map (fun r => modulusSixthGram r.modulus * 1000000000000)).sum ≤
      (headShort.map (fun r => (scoreC r : ℝ))).sum :=
    List.sum_le_sum le_scoreC
  rw [← cert_scale, score_cast] at h
  change _ ≤ ((scores headShort).2 : ℝ) at h
  rw [score_total] at h
  norm_num at h
  linarith only [h]

theorem sub_moduli {H : ℕ} (hh : 1000 ≤ H) :
    certificateModuli ⊆ oddSquarefreeDenominators H := by
  refine certificateModuli_sub.trans ?_
  intro q hq
  obtain ⟨hq, h⟩ := mem_filter.mp hq
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hq).1, (mem_Icc.mp hq).2.trans hh⟩, h⟩

theorem gap_sum (H : ℕ) :
    (∑ q ∈ oddSquarefreeDenominators H, gap q) =
      (∑ q ∈ oddSquarefreeDenominators H, modulusBinaryGram q) - oddGramMoment H 2 0 := by
  simp only [gap, modulusBinaryGram, oddGramMoment, moment, pow_zero, mul_one, mul_sub,
    sum_sub_distrib]

theorem sixth_sum (H : ℕ) :
    oddGramMoment H 3 3 = ∑ q ∈ oddSquarefreeDenominators H, modulusSixthGram q := by
  unfold oddGramMoment modulusSixthGram
  refine sum_congr rfl fun q _ => sum_congr rfl fun a _ => ?_
  have eq (z : ℂ) : moment 3 3 z = ‖z‖ ^ 6 := by
    rw [moment, ← mul_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_pow, Complex.ofReal_re, ← pow_mul]
  rw [eq]

theorem ternary_saving {H : ℕ} (hh : 1000 ≤ H) :
    (25301 : ℝ) / 100000 ≤
      (∑ q ∈ oddSquarefreeDenominators H, modulusBinaryGram q) - oddGramMoment H 3 3 := by
  rw [sixth_sum, ← sum_sub_distrib]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (sub_moduli hh)
    (fun q _ _ => sub_nonneg.mpr (modulusSixthGram_le_binary q)))
  rw [sum_sub_distrib]
  linarith only [certificate_Gram_bounds.1, cert_sixth]

end Head

theorem K20_bound : GoldbachLinnikTriple.K20 ≤ 110745 / 100000 := by
  by_contra! hn
  let ε := (K20 - 110745 / 100000) / 4
  have he : 0 < ε := by unfold ε; linarith only [hn]
  obtain ⟨H₀, h₀⟩ := oddGram_head_close he
  obtain ⟨H₁, h₁⟩ := oddGram_two_zero_head_close he
  let H := max H₀ (max H₁ 1000)
  have hb := (abs_le.mp (h₀ H (le_max_left _ _))).2
  have hc := (abs_le.mp (h₁ H ((le_max_left _ _).trans (le_max_right _ _)))).1
  have hi : 1000 ≤ H := (le_max_right _ _).trans (le_max_right _ _)
  have hh := cert_gap.trans (sum_le_sum_of_subset_of_nonneg (sub_moduli hi)
    (fun q _ _ => gap_nonneg q))
  rw [gap_sum H] at hh
  have hcap := binaryGramLimit_le GoldbachLiLiuRomanoffAggregate.romanoff_cap_128675.le
  unfold ε at hb hc
  linarith only [hn, hb, hc, hh, hcap]

theorem K33_bound (ε : ℝ) (hε : 0 < ε) : ∀ᶠ H : ℕ in atTop,
    GoldbachLiLiuFourier.oddGramMoment H 3 3 ≤ 103374 / 100000 + ε := by
  obtain ⟨H₀, h₀⟩ := oddGram_head_close hε
  filter_upwards [eventually_ge_atTop H₀, eventually_ge_atTop 1000] with H hH hH'
  have hcap := binaryGramLimit_le GoldbachLiLiuRomanoffAggregate.romanoff_cap_128675.le
  have hb := (abs_le.mp (h₀ H hH)).2
  linarith only [hb, hcap, ternary_saving hH']

end GBLin.LongArc

end

/- LongPSDDiscrete -/
section

/-!
Recover the two lower-order major-arc terms, including their diagonal,
and the sixth moment on the stable set. The finite Fourier identity is
adapted from the proof of pairedGramMoment_tendsto in
Conjectures.Cuts.Task6fd7a6e0b05b27520b40eae8. The sixth head comparison
uses the argument of GoldbachLinnikTriple.oddGram_two_zero_head_close
by ranko-sama (57de868b029435038cdb1efc946b5e09d7b17258).
-/

namespace GBLin.LongArc
open Filter Finset GoldbachLiLiuCanonicalPrefix GoldbachLiLiuFourier
open GoldbachLiLiuWeightedCongruence GoldbachLiLiuZeroGap GoldbachLiLiuMixedResidual
open GoldbachLinnikTriple (K20 zeroPairs_two_zero natLog_real_bounds)
open scoped Classical Topology

noncomputable section

def gram (i j : ℕ) : ℝ := Binary13.Products.dO * ∑' d, limitTerm i j d

theorem gram_tendsto (i j : ℕ) (hi : i + 1 ≤ 4) (hj : j ≤ 4) :
    Tendsto (fun L : ℕ => Binary13.Products.dO *
      averageOn L (i+1) j (Iic (4*2^L))) atTop (𝓝 (gram (i+1) j)) :=
  (weighted_coincidence_tendsto i j hi hj).const_mul _

private def diag (N L i j : ℕ) : ℝ :=
  (∑ q ∈ (Q N).filter Squarefree, 1 / (q.totient : ℝ)) *
    (((zeroPairs L i j).card : ℝ) / (L : ℝ) ^ (i+j)) / 2

private theorem discrete_id (N L i j : ℕ) :
    offDiagonalMoment L i j
        (fun h => (∑ q ∈ (Q N).filter Squarefree, ramanujanCoefficient q h).re) =
      2 * discrete N L i j - 2 * diag N L i j := by
  let T := ((Q N).filter Squarefree).sigma openNumerators
  let θ (a : Σ _ : ℕ, ℕ) : ℝ := (a.2:ℝ) / (a.1:ℝ)
  let W (a : Σ _ : ℕ, ℕ) : ℝ := 1 / (a.1.totient:ℝ)^2
  have hC (h : ℤ) : (∑ q ∈ (Q N).filter Squarefree, ramanujanCoefficient q h).re =
      ∑ a ∈ T, W a * (phase ((h:ℝ)*θ a)).re := by
    unfold T
    rw [Finset.sum_sigma, Complex.re_sum]
    apply sum_congr rfl
    intro q hq
    unfold ramanujanCoefficient reducedTwist
    rw [principalBase_norm_sq (mem_filter.mp hq).2, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum, Finset.mul_sum]
    rfl
  have hW : (∑ a ∈ T, W a) =
      ∑ q ∈ (Q N).filter Squarefree, 1 / (q.totient:ℝ) := by
    unfold T
    rw [Finset.sum_sigma]
    apply sum_congr rfl
    intro q hq
    have hq0 : 0 < q := Nat.pos_of_ne_zero (mem_filter.mp hq).2.ne_zero
    have hn : (openNumerators q).card = q.totient := by
      rw [Nat.totient_eq_card_coprime]
      congr 1
      ext a
      simp only [openNumerators, mem_filter, Nat.coprime_comm]
    have ht : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq0
    simp only [W, sum_const, nsmul_eq_mul, hn]
    field_simp
  have hM :
      offDiagonalMoment L i j (fun h => ∑ a ∈ T, W a * (phase ((h:ℝ)*θ a)).re) =
      ∑ a ∈ T, W a * (moment i j (dyadic L (θ a)/(L:ℂ)) -
        ((zeroPairs L i j).card:ℝ)/(L:ℝ)^(i+j)) := by
    simp_rw [← offDiagonalMoment_phase_eq]
    unfold offDiagonalMoment
    rw [Finset.sum_comm, Finset.sum_div]
    apply sum_congr rfl
    intro a _
    rw [← Finset.mul_sum, ← mul_div_assoc]
  simp_rw [hC]
  rw [hM]
  simp_rw [mul_sub]
  rw [sum_sub_distrib, ← sum_mul, hW]
  unfold T
  rw [sum_sigma]
  dsimp only [θ, W, diag, discrete, Z]
  ring

private theorem discrete_close (i j : ℕ) (hi : i+1 ≤ 4) (hj : j ≤ 4)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ L : ℕ, Range N L →
      |discrete N L (i+1) j - (gram (i+1) j + diag N L (i+1) j)| ≤ ε := by
  obtain ⟨H,hH⟩ := averaged_euler_head_eventually i j hi hj hε
  have hG := (Metric.tendsto_nhds.mp (gram_tendsto i j hi hj)) (ε/2) (by positivity)
  filter_upwards [cap_tendsto.eventually_ge_atTop (3 * H), range_eventually hH,
    range_eventually hG] with N hN hE hL
  intro L hr
  have he := hE L hr ((Q N).filter Squarefree) (fun q hq => (mem_filter.mp hq).2)
    (fun q hq hs => mem_filter.mpr ⟨Q_covers (Nat.one_le_iff_ne_zero.mpr hs.ne_zero)
      (le_trans (Nat.mul_le_mul_left _ hq) hN), hs⟩)
  rw [discrete_id, abs_le] at he
  have hg := hL L hr
  rw [Real.dist_eq, abs_lt] at hg
  rw [abs_le]
  constructor <;> linarith

private theorem gram33_le : gram 3 3 ≤ 103374/100000 := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨H₀, hTail⟩ := averaged_euler_head_eventually 2 3 (by decide) (by decide) hε
  obtain ⟨H, hH, hb⟩ :=
    ((eventually_ge_atTop H₀).and (K33_bound (ε/2) (by positivity))).exists
  let T := pairedDenominators H
  have hL := pairedGramMoment_tendsto H (i := 3) (j := 3) (by decide) (by decide) (by decide)
  have hL2 := (gram_tendsto 2 3 (by decide) (by decide)).const_mul 2
  have hLim := (hL.sub hL2).abs
  have hEv : ∀ᶠ L : ℕ in atTop,
      |offDiagonalMoment L 3 3 (fun h => (∑ q ∈ T, ramanujanCoefficient q h).re) -
        2 * (Binary13.Products.dO * averageOn L 3 3 (Iic (4 * 2 ^ L)))| ≤ ε := by
    filter_upwards [hTail] with L ht
    have h := ht T (fun q hq => pairedDenominators_squarefree hq)
      (fun q hq hs => pairedDenominators_cover (hq.trans hH) hs)
    simpa only [mul_assoc] using h
  have h := le_of_tendsto_of_tendsto hLim tendsto_const_nhds hEv
  rw [abs_le] at h
  change -ε ≤ 2 * oddGramMoment H 3 3 - 2 * gram 3 3 ∧ _ at h
  linarith

theorem log_le_of_range {N L : ℕ} (hN : 1 ≤ N) (hL : 1 ≤ L) (hr : Range N L) :
    Real.log N ≤ 5 * L := by
  have h := (natLog_real_bounds hN).1
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 := (div_lt_iff₀ h2).mp (sub_lt_iff_lt_add.mp h)
  have h2' : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have h3 := mul_le_mul_of_nonneg_left h2' (show 0 ≤ (Nat.log 2 N:ℝ)+1 by positivity)
  have h4 : 7 * (Nat.log 2 N:ℝ) ≤ 25 * (L:ℝ) := by exact_mod_cast hr.1
  have h5 : (1:ℝ) ≤ L := by exact_mod_cast hL
  linarith

theorem discrete11 (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ L : ℕ, Range N L →
      binaryGramLimit + (4999/10000:ℝ) * (6931/10000) * (Nat.log 2 N:ℝ) / (2 * L) - ε
        ≤ discrete N L 1 1 := by
  filter_upwards [discrete_close 0 1 (by decide) (by decide) ε hε, totient_mass_lower,
    range_eventually (eventually_ge_atTop 1)] with N hd hm hp
  intro L hr
  have hL := hp L hr
  have hl : (0:ℝ) < L := by positivity
  have hh : |discrete N L 1 1 - (binaryGramLimit + diag N L 1 1)| ≤ ε := hd L hr
  have hx : diag N L 1 1 = (∑ q ∈ (Q N).filter Squarefree, 1 / (q.totient : ℝ)) / (2 * L) := by
    rw [diag, zeroPairs_one_one, one_add_one_eq_two]
    field_simp
  rw [hx, abs_le] at hh
  linarith [div_le_div_of_nonneg_right hm (show (0:ℝ) ≤ 2 * L by positivity)]

theorem discrete20 (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ L : ℕ, Range N L →
      K20 - ε ≤ discrete N L 2 0 := by
  filter_upwards [discrete_close 1 0 (by decide) (by decide) ε hε] with N hd
  intro L hr
  have hh : |discrete N L 2 0 - (K20 + diag N L 2 0)| ≤ ε := hd L hr
  have hx : diag N L 2 0 = 0 := by simp [diag, zeroPairs_two_zero]
  rw [hx, abs_le] at hh
  linarith

private theorem diag33 (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ L : ℕ, Range N L → diag N L 3 3 ≤ ε := by
  have hs := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (2880 / ε)
  filter_upwards [totient_mass_upper, eventually_ge_atTop 1,
    range_eventually (eventually_ge_atTop 1), range_eventually hs] with N hm hN hp hlt
  intro L hr
  have hL := hp L hr
  have h1 : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hl : (0:ℝ) < L := by positivity
  have hh : ((zeroPairs L 3 3).card : ℝ) ≤ 576 * (L : ℝ)^3 := by
    exact_mod_cast zeroPairs_bound (L:=L) (i:=3) (j:=3) (by decide) (by decide)
  have hu : 2880 ≤ (L:ℝ) * ε := (div_le_iff₀ hε).mp (hlt L hr)
  calc
    _ ≤ 10 * (L:ℝ) * (576 * L ^ 3 / (L:ℝ) ^ (3+3:ℕ)) / 2 := by
      unfold diag
      apply div_le_div_of_nonneg_right _ (by norm_num)
      apply mul_le_mul
      · exact hm.trans (by linarith [log_le_of_range hN hL hr])
      · exact div_le_div_of_nonneg_right hh (by positivity)
      · positivity
      · positivity
    _ = 2880 / (L:ℝ)^2 := by norm_num; field_simp; ring
    _ ≤ ε := (div_le_iff₀ (by positivity)).mpr
      (by nlinarith [mul_le_mul_of_nonneg_left (show (L:ℝ) ≤ (L:ℝ)^2 by nlinarith) hε.le])

theorem discrete33 (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ L : ℕ, Range N L →
      discrete N L 3 3 ≤ 103374/100000 + ε := by
  filter_upwards [discrete_close 2 3 (by decide) (by decide) (ε/2) (by positivity),
    diag33 (ε/2) (by positivity)] with N h hd
  intro L hr
  have hh : |discrete N L 3 3 - (gram 3 3 + diag N L 3 3)| ≤ ε/2 := h L hr
  linarith [gram33_le, hd L hr, (abs_le.mp hh).2]

end
end GBLin.LongArc

end
