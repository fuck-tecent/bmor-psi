import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuinticDyadicWindows
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticArcCover
import Mathlib.NumberTheory.DiophantineApproximation.Basic

section
namespace KawadaWooley.QuarticShift
open KawadaWooley.Vaughan KawadaWooley.QuarticWeight
noncomputable section

/-- Rational identification for large off-diagonal pairs, with abstract denominator and error cutoffs. -/
theorem lock_shift {s c r b D : ℕ} {θ H U : ℝ} (hs : 0 < s) (hr : 0 < r)
    (hcs : c.Coprime s) (hbr : b.Coprime r) (hH : 0 < H) (hU : 0 < U)
    (hD : (D:ℝ)*|(s:ℝ)*θ-c| ≤ 1/U) (hsU : (s:ℝ)*U ≤ H)
    (hnear : (r:ℝ)*(1+|(D:ℝ)*θ-(b:ℝ)/r| *H) < U) :
    r = s/(D.gcd s) ∧
      w4 r/(1+|(D:ℝ)*θ-(b:ℝ)/r| *H) =
        w4 (s/(D.gcd s))/(1+(D:ℝ)*|θ-(c:ℝ)/s| *H) := by
  let v := |(D:ℝ)*θ-(b:ℝ)/r|
  have hv : 0 ≤ v := abs_nonneg _
  have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have hs' : 0 < (s:ℝ) := Nat.cast_pos.mpr hs
  have he : |(r:ℝ)*D*θ-b| = r*v := by
    change _ = (r:ℝ)*|(D:ℝ)*θ-(b:ℝ)/r|
    rw [show (r:ℝ)*D*θ-b = r*((D:ℝ)*θ-(b:ℝ)/r) by field_simp <;> ring,abs_mul,abs_of_pos hr']
  have hcross : (r:ℝ)*D*|(s:ℝ)*θ-c| + s*|(r:ℝ)*D*θ-b| < 1 := by
    rw [he]
    have hU' : (s:ℝ) ≤ H/U := (le_div_iff₀ hU).mpr hsU
    calc _ ≤ (r:ℝ)*(1/U)+(H/U)*(r*v) := by
               exact add_le_add (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hD hr'.le)
                 (mul_le_mul_of_nonneg_right hU' (by positivity))
         _ = (r:ℝ)*(1+v*H)/U := by ring
         _ < 1 := (div_lt_iff₀ hU).mpr (by simpa using hnear)
  have h := rational_agreement θ hcross
  have hden := rational_denominator hs hcs hbr h
  have he' : (r:ℝ)*D*c=(s:ℝ)*b := by exact_mod_cast h
  have hfrac : (b:ℝ)/r=(D:ℝ)*((c:ℝ)/s) := by field_simp; linarith only [he']
  refine ⟨hden,?_⟩
  rw [hfrac,←mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg D : (0:ℝ) ≤ (D:ℝ)),hden]

end
end KawadaWooley.QuarticShift
end

section
namespace KawadaWooley.QuarticShift
noncomputable section

/-- A reduced nonnegative numerator at an arbitrary real Dirichlet cutoff. -/
theorem approximant {θ J : ℝ} (ht : 0 ≤ θ) (hJ : 1 ≤ J) :
    ∃ c s : ℕ, 0 < s ∧ c.Coprime s ∧ (s:ℝ) ≤ J ∧ |(s:ℝ)*θ-c| ≤ 1/J := by
  have hJ' : 0 < J := zero_lt_one.trans_le hJ
  have hR : 0 < ⌊J⌋₊ := Nat.floor_pos.mpr hJ
  obtain ⟨r,he,hd⟩ := Real.exists_rat_abs_sub_le_and_den_le θ hR
  have hs : 0 < (r.den:ℝ) := Nat.cast_pos.mpr r.pos
  have hval : abs (r:ℝ) = (r.num.natAbs:ℝ)/r.den := by
    rw [Rat.cast_def,abs_div,abs_of_pos hs,Nat.cast_natAbs,Int.cast_abs]
  refine ⟨r.num.natAbs,r.den,r.pos,r.reduced,(Nat.cast_le.mpr hd).trans (Nat.floor_le hJ'.le),?_⟩
  calc |(r.den:ℝ)*θ-r.num.natAbs| = (r.den:ℝ)*abs (θ-abs (r:ℝ)) := by
         rw [hval,←abs_of_pos hs,←abs_mul]
         congr 1
         rw [abs_of_pos hs]
         field_simp
       _ ≤ (r.den:ℝ)*abs (θ-(r:ℝ)) := by
         apply mul_le_mul_of_nonneg_left _ hs.le
         simpa only [abs_of_nonneg ht] using abs_abs_sub_abs_le_abs_sub θ (r:ℝ)
       _ ≤ (r.den:ℝ)*(1/(((⌊J⌋₊:ℕ):ℝ)+1)/r.den) :=
         mul_le_mul_of_nonneg_left (by simpa only [div_div] using he) hs.le
       _ = 1/(((⌊J⌋₊:ℕ):ℝ)+1) := by field_simp
       _ ≤ _ := one_div_le_one_div_of_le hJ' (Nat.lt_floor_add_one J).le

/-- All rows with the same primitive shift can use one and the same approximant. -/
theorem common_shift_fraction {θ J H U Dmax : ℝ} (hθ : 0 ≤ θ) (hJ : 1 ≤ J)
    (hH : 0 < H) (hU : 0 < U) (hh : J*U ≤ H) (hD : Dmax*U ≤ J) :
    ∃ c s : ℕ, 0 < s ∧ c.Coprime s ∧ (s:ℝ) ≤ J ∧ |(s:ℝ)*θ-c| ≤ 1/J ∧
      ∀ D b r : ℕ, (D:ℝ) ≤ Dmax → 0 < r → b.Coprime r →
        (r:ℝ)*(1+|(D:ℝ)*θ-(b:ℝ)/r| *H) < U →
        r=s/(D.gcd s) ∧
        KawadaWooley.QuarticWeight.w4 r/(1+|(D:ℝ)*θ-(b:ℝ)/r| *H) =
          KawadaWooley.QuarticWeight.w4 (s/(D.gcd s))/(1+(D:ℝ)*|θ-(c:ℝ)/s| *H) := by
  obtain ⟨c,s,hs,hc,hsJ,he⟩ := approximant hθ hJ
  refine ⟨c,s,hs,hc,hsJ,he,?_⟩
  intro D b r hd hr hb hn
  apply lock_shift hs hr hc hb hH hU _ ((mul_le_mul_of_nonneg_right hsJ hU.le).trans hh) hn
  have hD' : (D:ℝ)*U ≤ J := (mul_le_mul_of_nonneg_right hd hU.le).trans hD
  calc _ ≤ (D:ℝ)*(1/J) := mul_le_mul_of_nonneg_left he (by positivity)
       _ ≤ 1/U := by
         rw [mul_one_div,div_le_div_iff₀ (zero_lt_one.trans_le hJ) hU,one_mul]
         exact hD'

end
end KawadaWooley.QuarticShift
end
