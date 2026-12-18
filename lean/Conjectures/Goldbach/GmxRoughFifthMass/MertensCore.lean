import Mathlib

/-! Exact platform types, and a common bound for differences with the
anchor 100000. Midrange and tail upper estimates have different errors. -/
noncomputable section
namespace Conjectures.Goldbach.GmxRoughFifthMass.Mertens
open Real

def M0 : ℝ := Real.eulerMascheroniConstant +
  ∑' p : Nat.Primes, (Real.log (1 - 1 / (p.1 : ℝ)) + 1 / (p.1 : ℝ))
def recip (x : ℝ) := ∑ p ∈ (Finset.range (Nat.ceil x)).filter Nat.Prime, (1:ℝ)/(p:ℝ)
def base (x : ℝ) := log (log x) + M0

def MertensMidRangeLower : Prop := ∀ x : ℝ, exp 10 < x → x ≤ (10:ℝ)^12 →
  base x - 2.964e-6 / log x ≤ recip x
def MertensMidRangeUpper : Prop := ∀ x : ℝ, exp 10 < x → x ≤ (10:ℝ)^12 →
  recip x ≤ base x + 2 / (√x * log x)
def MertensTailJs32 : Prop := ∀ x : ℝ, (10:ℝ)^12 < x →
  base x - 2.964e-6 / log x ≤ recip x ∧ recip x ≤ base x + 6.836e-6 / log x

def gap : ℝ := 2/(316*11) + 2.964e-6/11

lemma unified (hl : MertensMidRangeLower) (hu : MertensMidRangeUpper) (ht : MertensTailJs32)
    {x : ℝ} (hx : 100000 ≤ x) :
    -(2.964e-6/11) ≤ recip x - base x ∧ recip x - base x ≤ 2/(316*11) := by
  have h0 : 0 < x := by linarith
  have he : exp 11 ≤ x := by
    rw [show (11:ℝ) = (11:ℕ)* (1:ℝ) by norm_num,exp_nat_mul]
    refine (pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le 11).trans ?_
    norm_num
    linarith
  have hlog := (le_log_iff_exp_le h0).mpr he
  have hsmall : 2.964e-6/log x ≤ 2.964e-6/11 := by gcongr
  rcases le_or_gt x (10^12) with hb|hb
  · have he' : exp 10 < x := lt_of_lt_of_le (exp_lt_exp.mpr (by norm_num)) he
    have hs : (316:ℝ) ≤ √x := (le_sqrt (by norm_num) h0.le).mpr (by linarith)
    have hbig : 2/(√x * log x) ≤ 2/(316*11) := by gcongr
    exact ⟨by linarith [hl x he' hb],by linarith [hu x he' hb]⟩
  · have hbig : 6.836e-6/log x ≤ 6.836e-6/11 := by gcongr
    obtain ⟨h1,h2⟩ := ht x hb
    constructor <;> linarith

theorem difference (hl : MertensMidRangeLower) (hu : MertensMidRangeUpper) (ht : MertensTailJs32)
    {x y : ℝ} (hx : 100000 ≤ x) (hy : 100000 ≤ y) :
    |(recip x - recip y) - (log (log x) - log (log y))| ≤ gap := by
  obtain ⟨h1,h2⟩ := unified hl hu ht hx
  obtain ⟨h3,h4⟩ := unified hl hu ht hy
  unfold base at *
  unfold gap
  rw [abs_le]
  constructor <;> linarith

theorem log_product_piece {p : ℝ} (hp : 3 ≤ p) :
    0 ≤ -log (1-1/(p-1)) - 1/p ∧
    -log (1-1/(p-1)) - 1/p ≤ 2*(1/(p-2)-1/(p-1)) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p-1 := by linarith
  have hp2 : 0 < p-2 := by linarith
  have h : 0 < 1-1/(p-1) := sub_pos.mpr ((div_lt_one hp1).mpr (by linarith))
  have h1 := Real.log_le_sub_one_of_pos h
  have h2 := Real.log_le_sub_one_of_pos (inv_pos.mpr h)
  rw [Real.log_inv] at h2
  have hi : (1-1/(p-1))⁻¹ = 1+1/(p-2) := by
    rw [show 1-1/(p-1) = (p-2)/(p-1) by field_simp; ring]
    field_simp
    ring
  rw [hi] at h2
  constructor
  · linarith [one_div_le_one_div_of_le hp1 (show p-1 ≤ p by linarith)]
  · have hm : 1/(p-2) - 1/p ≤ 2*(1/(p-2)-1/(p-1)) := by
      field_simp
      nlinarith
    linarith

end Conjectures.Goldbach.GmxRoughFifthMass.Mertens
