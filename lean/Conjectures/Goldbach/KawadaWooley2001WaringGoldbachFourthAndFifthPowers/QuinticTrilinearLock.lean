import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.ShiftApprox
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.PrimePowerGauss

namespace KawadaWooley.QuinticTrilinear
open Vaughan QuinticWeight
noncomputable section

private theorem power_relation {x : ℝ} (hx : 0<x) (k : ℕ) (r : ℝ) :
    (x^k)^r = x^((k:ℝ)*r) := by rw [←Real.rpow_natCast,←Real.rpow_mul hx.le]

/-- First aspect inequality in (3.21), in the exact units required to match every n-row. -/
theorem inner_scales {R N n : ℝ} (hR : 0<R) (hN : 0<N) (hn : 0<n) (hnN : n≤N)
    (hscale : N^15 ≤ R^7) :
    let J := (R/N)^(75/16:ℝ)
    let X := R/n
    let U := X^(5/16:ℝ)
    J*U ≤ X^5 ∧ n^5*U ≤ J := by
  let X := R/n
  have hX : 0<X := div_pos hR hn
  have hbase := div_le_div_of_nonneg_left hR.le hn hnN
  have h := Real.rpow_le_rpow (pow_nonneg hN.le 15) hscale (show (0:ℝ)≤5/16 by norm_num)
  rw [power_relation hN,power_relation hR] at h
  norm_num only [Nat.cast_ofNat] at h
  have hn' := (Real.rpow_le_rpow hn.le hnN (show (0:ℝ)≤75/16 by norm_num)).trans h
  have hpair := mul_le_mul hn' h (Real.rpow_nonneg hN.le _) (Real.rpow_nonneg hR.le _)
  have hn5 : n^5=n^(75/16:ℝ)*n^(5/16:ℝ) := by rw [←Real.rpow_add hn]; norm_num
  constructor
  · apply (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (div_nonneg hR.le hN.le) hbase
      (show (0:ℝ)≤75/16 by norm_num)) (Real.rpow_nonneg hX.le _)).trans_eq
    rw [←Real.rpow_add hX]
    norm_num [X]
  · rw [Real.div_rpow hR.le hn.le,Real.div_rpow hR.le hN.le]
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hN _)).mpr
    have he : n^5*(R^(5/16:ℝ)/n^(5/16:ℝ))*N^(75/16:ℝ)=R^(5/16:ℝ)*(n^(75/16:ℝ)*N^(75/16:ℝ)) := by
      rw [hn5]
      field_simp <;> ring
    rw [he]
    apply (mul_le_mul_of_nonneg_left hpair (Real.rpow_nonneg hR.le (5/16))).trans_eq
    rw [←Real.rpow_add hR,←Real.rpow_add hR]
    norm_num

/-- Second aspect inequality in (3.21) gives the final common denominator against a/q. -/
theorem outer_scales {P M N m : ℝ} (hP : 0<P) (hM : 0<M) (hN : 0<N) (hm : 0< m) (hmM : m≤M)
    (hscale : M^15 ≤ P^7*N) :
    let J := P^(5/2:ℝ)
    let U := (P/(M*N))^(5/16:ℝ)
    J*U ≤ (P/m)^5 ∧ m^5*U ≤ J := by
  let U := (P/(M*N))^(5/16:ℝ)
  have hU := Real.rpow_nonneg (div_nonneg hP.le (mul_nonneg hM.le hN.le)) (5/16:ℝ)
  have h := Real.rpow_le_rpow (pow_nonneg hM.le 15) hscale (show (0:ℝ)≤5/16 by norm_num)
  rw [power_relation hM,Real.mul_rpow (pow_nonneg hP.le _) hN.le,power_relation hP] at h
  norm_num only [Nat.cast_ofNat] at h
  have hM5 : M^5=M^(75/16:ℝ)*M^(5/16:ℝ) := by rw [←Real.rpow_add hM]; norm_num
  have hMU : M^5*U ≤ P^(5/2:ℝ) := by
    dsimp only [U]
    rw [Real.div_rpow hP.le (mul_nonneg hM.le hN.le),Real.mul_rpow hM.le hN.le]
    have he : M^5*(P^(5/16:ℝ)/(M^(5/16:ℝ)*N^(5/16:ℝ))) =
        (M^(75/16:ℝ)*P^(5/16:ℝ))/N^(5/16:ℝ) := by
      rw [hM5]
      field_simp
    rw [he]
    apply (div_le_iff₀ (Real.rpow_pos_of_pos hN _)).mpr
    apply (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hP.le (5/16))).trans_eq
    rw [show (5/2:ℝ)=35/16+5/16 by norm_num,Real.rpow_add hP]
    ring
  have hmu := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm.le hmM 5) hU).trans hMU
  refine ⟨?_,hmu⟩
  rw [div_pow]
  apply (le_div_iff₀ (pow_pos hm 5)).mpr
  calc _ = P^(5/2:ℝ)*(m^5*U) := by ring
       _ ≤ P^(5/2:ℝ)*P^(5/2:ℝ) := mul_le_mul_of_nonneg_left hmu (Real.rpow_nonneg hP.le _)
       _ = P^5 := by rw [←Real.rpow_add hP]; norm_num

/-- Rational identification for the rationally approximated rows, with abstract denominator and error cutoffs. -/
theorem lock_fraction {s c r b D : ℕ} {θ H U : ℝ} (hs : 0 < s) (hr : 0 < r)
    (hcs : c.Coprime s) (hbr : b.Coprime r) (hH : 0 < H) (hU : 0 < U)
    (hD : (D:ℝ)*|(s:ℝ)*θ-c| ≤ 1/U) (hsU : (s:ℝ)*U ≤ H)
    (hnear : (r:ℝ)*(1+|(D:ℝ)*θ-(b:ℝ)/r| *H) < U) :
    r = s/(D.gcd s) ∧
      w5 r/(1+|(D:ℝ)*θ-(b:ℝ)/r| *H) =
        w5 (s/(D.gcd s))/(1+(D:ℝ)*|θ-(c:ℝ)/s| *H) := by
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

/-- Common approximant in (3.27) and the exact inner denominator in (3.28). -/
theorem inner_fraction {R N θ : ℝ} (hR : 1 ≤ R) (hN : 1 ≤ N) (hNR : N≤R) (hθ : 0≤θ)
    (hscale : N^15 ≤ R^7) :
    ∃ c s : ℕ, 0<s ∧ c.Coprime s ∧ (s:ℝ) ≤ (R/N)^(75/16:ℝ) ∧
      |(s:ℝ)*θ-c| ≤ 1/(R/N)^(75/16:ℝ) ∧ ∀ n b r : ℕ, 0<n → (n:ℝ)≤N → 0<r → b.Coprime r →
      let X := R/n
      (r:ℝ)*(1+|(n:ℝ)^5*θ-(b:ℝ)/r| *X^5) < X^(5/16:ℝ) →
      r=s/((n^5).gcd s) ∧ w5 r/(1+|(n:ℝ)^5*θ-(b:ℝ)/r| *X^5)=
        w5 (s/((n^5).gcd s))/(1+|θ-(c:ℝ)/s| *R^5) := by
  let J := (R/N)^(75/16:ℝ)
  have hR0 := zero_lt_one.trans_le hR
  have hN0 := zero_lt_one.trans_le hN
  have hJ : 1 ≤ J := Real.one_le_rpow ((one_le_div hN0).mpr hNR) (by norm_num)
  obtain ⟨c,s,hs,hc,hsJ,he⟩ := QuarticShift.approximant hθ hJ
  refine ⟨c,s,hs,hc,hsJ,he,?_⟩
  intro n b r hn hnN hr hb
  let X := R/n
  let U := X^(5/16:ℝ)
  have hn0 := Nat.cast_pos (α:=ℝ).mpr hn
  have hX : 0<X := div_pos hR0 hn0
  have hU : 0<U := Real.rpow_pos_of_pos hX _
  have hJ0 := zero_lt_one.trans_le hJ
  have hbounds := inner_scales hR0 hN0 hn0 hnN hscale
  dsimp only
  intro hnear
  have hcross : ((n^5:ℕ):ℝ)*|(s:ℝ)*θ-c| ≤ 1/U := by
    rw [Nat.cast_pow]
    apply (mul_le_mul_of_nonneg_left he (pow_nonneg hn0.le 5)).trans
    rw [mul_one_div,div_le_div_iff₀ hJ0 hU,one_mul]
    exact hbounds.2
  have hlock := lock_fraction (D:=n^5) hs hr hc hb (pow_pos hX 5) hU hcross
    ((mul_le_mul_of_nonneg_right hsJ hU.le).trans hbounds.1) (by simpa only [Nat.cast_pow] using hnear)
  have hprod : (n:ℝ)^5*X^5=R^5 := by dsimp [X]; field_simp
  refine ⟨hlock.1,?_⟩
  push_cast at hlock
  convert hlock.2 using 2 <;> nlinarith only [congrArg (fun y => |θ-(c:ℝ)/s| *y) hprod]

/-- The second rational identification in (3.30) and (3.31). -/
theorem outer_fraction {P M N α : ℝ} {m a q c s : ℕ} (hP : 0<P) (hM : 0<M) (hN : 0<N)
    (hm : 0< m) (hmM : (m:ℝ)≤M) (hscale : M^15≤P^7*N)
    (hq : 0<q) (hcq : a.Coprime q) (hqP : (q:ℝ)≤P^(5/2:ℝ))
    (hα : |(q:ℝ)*α-a| ≤ 1/P^(5/2:ℝ)) (hs : 0<s) (hcs : c.Coprime s)
    (hnear : (s:ℝ)*(1+|(m:ℝ)^5*α-(c:ℝ)/s| *(P/m)^5) < (P/(M*N))^(5/16:ℝ)) :
    s=q/((m^5).gcd q) ∧ w5 s/(1+|(m:ℝ)^5*α-(c:ℝ)/s| *(P/m)^5)=
      w5 (q/((m^5).gcd q))/(1+|α-(a:ℝ)/q| *P^5) := by
  let J := P^(5/2:ℝ)
  let U := (P/(M*N))^(5/16:ℝ)
  have hm0 := Nat.cast_pos (α:=ℝ).mpr hm
  have hu : 0<U := Real.rpow_pos_of_pos (div_pos hP (mul_pos hM hN)) _
  have hj : 0<J := Real.rpow_pos_of_pos hP _
  have h := outer_scales hP hM hN hm0 hmM hscale
  have hcross : ((m^5:ℕ):ℝ)*|(q:ℝ)*α-a| ≤ 1/U := by
    rw [Nat.cast_pow]
    apply (mul_le_mul_of_nonneg_left hα (pow_nonneg hm0.le 5)).trans
    rw [mul_one_div,div_le_div_iff₀ hj hu,one_mul]
    exact h.2
  have hlock := lock_fraction (D:=m^5) hq hs hcq hcs (pow_pos (div_pos hP hm0) 5) hu hcross
    ((mul_le_mul_of_nonneg_right hqP hu.le).trans h.1) (by simpa only [Nat.cast_pow] using hnear)
  have hprod : (m:ℝ)^5*(P/m)^5=P^5 := by field_simp
  refine ⟨hlock.1,?_⟩
  push_cast at hlock
  convert hlock.2 using 2 <;> nlinarith only [congrArg (fun y => |α-(a:ℝ)/q| *y) hprod]


end
end KawadaWooley.QuinticTrilinear
