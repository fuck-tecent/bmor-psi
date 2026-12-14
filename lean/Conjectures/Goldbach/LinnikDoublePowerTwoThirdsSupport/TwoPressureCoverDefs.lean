import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoCostPeriod
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.BinaryPressure

/- TwoPressureDefs -/
section

/-! Integer certificates for the Taylor transfer in GBLin.Pressure, from
BlueLinnikSubpowerTripleVariance.BinaryPressure. The numerical check and
the exponential integral bound are separate, so a single bound can be reused
by multiple detectors. -/

namespace Lin2.Pressure
open Finset MeasureTheory
open scoped ComplexConjugate

noncomputable def Bound (u : ℂ) (q h : ℝ) : Prop :=
  ∀ L : ℕ, (∫ θ in line, Real.exp ((L : ℝ) * (q * (conj u * z L θ).re - h))) ≤ 10

structure Dir where
  x : ℤ
  y : ℤ
  l : ℤ
  deriving DecidableEq, Inhabited

def Dir.ok (u : Dir) : Bool :=
  decide (0 < u.l ∧ u.x * u.x + u.y * u.y = u.l * u.l)

noncomputable def Dir.val (u : Dir) : ℂ :=
  ((u.x : ℂ) + (u.y : ℂ) * Complex.I) / (u.l : ℂ)

structure Row where
  r : ℤ
  h : ℤ
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  deriving DecidableEq, Inhabited

noncomputable def Row.q (w : Row) : ℝ := (w.r : ℝ) / 100
noncomputable def Row.height (w : Row) : ℝ := (w.h : ℝ) / 100000000

abbrev ZI := ℤ × ℤ

def mulZ (x y : ZI) : ZI := (x.1*y.1 - x.2*y.2, x.1*y.2 + x.2*y.1)
def barZ (x : ZI) : ZI := (x.1, -x.2)
def smZ (a : ℤ) (x : ZI) : ZI := (a*x.1, a*x.2)
def powZ (x : ZI) : ℕ → ZI
  | 0 => (1, 0)
  | n+1 => mulZ (powZ x n) x

noncomputable def valZ (x : ZI) : ℂ := (x.1 : ℂ) + (x.2 : ℂ)*Complex.I

def denZ (u : Dir) : ℤ := ((10 : ℕ).factorial : ℤ) * (2*(100*u.l))^10

def betaZ (u : Dir) (r i : ℤ) : ZI :=
  let t : ZI := (r*u.x, -(r*u.y))
  (∑ k ∈ range 10, ∑ j ∈ range (k+1),
    if 2 * (j : ℤ) - k = i then
      smZ ((((10 : ℕ).factorial / k.factorial : ℕ) : ℤ) * k.choose j *
        (2 * (100*u.l))^(10-k)) (mulZ (powZ t j) (barZ (powZ t (k-j))))
    else 0) + if i = 0 then (4 * (2*r*u.l)^10, 0) else 0

def S : ℤ := 100000000
def denH : ℤ := ((6 : ℕ).factorial : ℤ) * S^6
def numH (h : ℤ) : ℤ := ∑ k ∈ range 7, h^k * S^(6-k) *
  (((6 : ℕ).factorial / k.factorial : ℕ) : ℤ)

def Row.vec (w : Row) (i : ℤ) : ZI :=
  if i = 0 then (S, 0) else if i = 1 then (w.a,w.b) else if i = -1 then (w.a,-w.b)
  else if i = 2 then (w.c,w.d) else if i = -2 then (w.c,-w.d) else 0

def transferZ (B v : ℤ → ZI) (i : ℤ) : ZI :=
  ∑ j ∈ Icc (-2 : ℤ) 2,
    mulZ (v j) (if -9 ≤ 2*i-j ∧ 2*i-j ≤ 9 then B (2*i-j) else 0)

def Row.gap (w : Row) (u : Dir) (i : ℤ) : ZI :=
  smZ (numH w.h * denZ u) (w.vec i) +
    smZ (-denH) (transferZ (betaZ u w.r) w.vec i)

def slackZ (v : ℤ → ZI) : ℤ :=
  ∑ j ∈ Icc (-9 : ℤ) 9, if j = 0 then (v j).1 else -(|(v j).1| + |(v j).2|)

def Row.ok (w : Row) (u : Dir) : Bool :=
  u.ok && decide (|w.r| ≤ 133 ∧ 0 ≤ w.h ∧ 10 * slackZ w.vec ≥ S ∧ 0 ≤ slackZ (w.gap u))

theorem Dir.norm_val {u : Dir} (hu : u.ok = true) : ‖u.val‖ = 1 := by
  obtain ⟨hl,he⟩ := of_decide_eq_true hu
  have hm : 0 < (u.l : ℝ) := by exact_mod_cast hl
  rw [Dir.val, norm_div, Complex.norm_intCast, abs_of_pos hm, div_eq_one_iff_eq hm.ne']
  apply (sq_eq_sq₀ (norm_nonneg _) hm.le).mp
  rw [Complex.sq_norm, Complex.normSq_apply, sq]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.intCast_re, Complex.intCast_im, Complex.I_re, Complex.I_im, mul_zero,
    sub_zero, add_zero, zero_add, mul_one]
  exact_mod_cast he

theorem valZ_zero : valZ 0 = 0 := by simp [valZ]

theorem valZ_add (x y : ZI) : valZ (x+y) = valZ x + valZ y := by
  simp only [valZ, Prod.fst_add, Prod.snd_add, Int.cast_add]
  ring

theorem valZ_mulZ (x y : ZI) : valZ (mulZ x y) = valZ x * valZ y := by
  apply Complex.ext <;> simp [mulZ, valZ]

theorem valZ_barZ (x : ZI) : valZ (barZ x) = conj (valZ x) := by
  simp [valZ, barZ]

theorem valZ_smZ (a : ℤ) (x : ZI) : valZ (smZ a x) = (a : ℂ)*valZ x := by
  simp only [valZ, smZ, Int.cast_mul]
  ring

theorem valZ_powZ (x : ZI) (n : ℕ) : valZ (powZ x n) = valZ x ^ n := by
  induction n with
  | zero => simp [powZ, valZ]
  | succ n ih => rw [powZ, valZ_mulZ, ih, pow_succ]

theorem valZ_sum {ι : Type} (s : Finset ι) (f : ι → ZI) :
    valZ (∑ i ∈ s, f i) = ∑ i ∈ s, valZ (f i) :=
  map_sum (⟨⟨valZ, valZ_zero⟩, valZ_add⟩ : ZI →+ ℂ) _ _

end Lin2.Pressure

end

/- TwoPressureCoverDefs -/
section

/-! Rational points on the upper unit semicircle, in angular order. -/

namespace Lin2.Pressure

def net : List Dir :=
  [⟨1, 0, 1⟩,
   ⟨3982839, 524000, 4017161⟩,
   ⟨98265511, 26340000, 101734489⟩,
   ⟨96043879, 39780000, 103956121⟩,
   ⟨92822959, 53580000, 107177041⟩,
   ⟨3538959, 2716000, 4461041⟩,
   ⟨20710959, 20710000, 29289041⟩,
   ⟨75685239, 98620000, 124314761⟩,
   ⟨16665231, 28870000, 33334769⟩,
   ⟨13837719, 33410000, 36162281⟩,
   ⟨41125071, 153460000, 158874929⟩,
   ⟨230871, 1754000, 1769129⟩,
   ⟨0, 1, 1⟩,
   ⟨-230871, 1754000, 1769129⟩,
   ⟨-41125071, 153460000, 158874929⟩,
   ⟨-13837719, 33410000, 36162281⟩,
   ⟨-16665231, 28870000, 33334769⟩,
   ⟨-75685239, 98620000, 124314761⟩,
   ⟨-20710959, 20710000, 29289041⟩,
   ⟨-3538959, 2716000, 4461041⟩,
   ⟨-92822959, 53580000, 107177041⟩,
   ⟨-96043879, 39780000, 103956121⟩,
   ⟨-98265511, 26340000, 101734489⟩,
   ⟨-3982839, 524000, 4017161⟩,
   ⟨-1, 0, 1⟩]

theorem net_length : net.length = 25 := by decide

end Lin2.Pressure

end
