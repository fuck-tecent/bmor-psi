import Mathlib
import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.Certificate

/-! From a certificate to the signed two-sided sieve.
The hypotheses on the six analytic quantities isolate the enclosure problem. -/
open Finset
noncomputable section
namespace Disc35.Signed
open Cert

/-- The negative part can vanish where the auxiliary weight vanishes. -/
structure Data where
  F : ℝ
  P : ℝ
  N : ℝ
  V : ℝ
  J : ℝ
  hF : 0 ≤ F
  hP : 0 ≤ P
  hN : 0 ≤ N
  hV : 0 ≤ V
  hJ : 0 ≤ J
  sq : N^2 = J*V

def Data.W (a : Data) := a.F + a.P - a.N

theorem cauchy (a b : Data) : 2 * (a.N*b.N) ≤ a.J*b.V + a.V*b.J := by
  have he : (a.N*b.N)^2 = (a.J*b.V)*(a.V*b.J) := by
    rw [mul_pow,a.sq,b.sq]
    ring
  have h := sq_nonneg (a.J*b.V-a.V*b.J)
  have h1 := mul_nonneg a.hJ b.hV
  have h2 := mul_nonneg a.hV b.hJ
  have hb : (2*(a.N*b.N))^2 ≤ (a.J*b.V+a.V*b.J)^2 := by
    rw [mul_pow (2:ℝ),he]
    nlinarith only [h]
  exact le_of_sq_le_sq hb (add_nonneg h1 h2)

theorem pointwise (a b : Data) (h : a.F*b.F = 0) :
    a.F*b.W ≤ a.W*b.P + a.N*b.W + (a.J*b.V + a.V*b.J)/2 := by
  unfold Data.W
  linarith only [h, cauchy a b, mul_nonneg a.hP b.hP, mul_nonneg a.hN b.hF,
    mul_nonneg a.hF b.hN]

structure Bounds (L U D F B J : ℝ) : Prop where
  lowerPrice : (lower:ℝ) ≤ L * (scale*unit:ℝ)
  upperPrice : U * (scale*unit:ℝ) ≤ upper
  auxiliary : D * (scale*unit:ℝ) ≤ auxHi
  source : (good:ℝ) ≤ F * scale
  errorMass : B * scale ≤ bad
  squared : J * scale ≤ penalty
  bnonneg : 0 ≤ B
  jnonneg : 0 ≤ J

variable {L U D F B J : ℝ}

theorem mass_lt (h : Bounds L U D F B J) : B+J < 1804610/1000000 := by
  have ht : 1000000 * ((bad:ℝ) + penalty) < 1804610 * (scale:ℝ) := by
    exact_mod_cast strict_mass.1
  have hs : (0:ℝ) < scale := by norm_num [scale]
  apply lt_of_mul_lt_mul_right _ hs.le
  linarith only [h.errorMass,h.squared,ht]

theorem gap (h : Bounds L U D F B J) : U*B + D*J + 10356/1000000 < L*F := by
  let Q := (scale*unit:ℝ)
  let S := (scale:ℝ)
  have hq : 0 < Q := by norm_num [Q,scale,unit]
  have hs : 0 < S := by norm_num [S,scale]
  have ht : 1000000 * ((upper:ℝ)*bad + (auxHi:ℝ)*penalty) + 10356 * (Q*S) <
      1000000 * ((lower:ℝ)*good) := by
    unfold Q S
    exact_mod_cast strict_signed
  have hu : (U*Q)*(B*S) ≤ (upper:ℝ)*bad :=
    mul_le_mul h.upperPrice h.errorMass (mul_nonneg h.bnonneg hs.le) (by positivity)
  have hd : (D*Q)*(J*S) ≤ (auxHi:ℝ)*penalty :=
    mul_le_mul h.auxiliary h.squared (mul_nonneg h.jnonneg hs.le) (by positivity)
  have hl : (lower:ℝ)*good ≤ (L*Q)*(F*S) :=
    mul_le_mul h.lowerPrice h.source (by positivity) ((Nat.cast_nonneg _).trans h.lowerPrice)
  apply lt_of_mul_lt_mul_right _ (mul_pos hq hs).le
  linarith only [ht,hu,hd,hl]

theorem find_pair {ι : Type*} (s : Finset ι) (a b : ι → Data)
    (h : Bounds L U D F B J) {Z : ℝ} (hz : 0 < Z)
    (hl : Z * (L*F - 1/400) ≤ ∑ i ∈ s, (a i).F*(b i).W)
    (hu : (∑ i ∈ s, ((a i).W*(b i).P + (a i).N*(b i).W)) ≤ Z * (U*B + 1/400))
    (hd : (∑ i ∈ s, ((a i).J*(b i).V + (a i).V*(b i).J)/2) ≤ Z * (D*J + 1/400)) :
    ∃ i ∈ s, 0 < (a i).F ∧ 0 < (b i).F := by
  by_contra! he
  have h0 (i) (hi : i ∈ s) : (a i).F*(b i).F = 0 := by
    rcases (a i).hF.eq_or_lt with ha|ha
    · rw [← ha,zero_mul]
    rw [le_antisymm (he i hi ha) (b i).hF,mul_zero]
  have hh := hl.trans (sum_le_sum (fun i hi => pointwise _ _ (h0 i hi)))
  rw [sum_add_distrib] at hh
  have ht := mul_lt_mul_of_pos_left (gap h) hz
  linarith only [hh,hu,hd,ht,hz]

end Disc35.Signed
end
