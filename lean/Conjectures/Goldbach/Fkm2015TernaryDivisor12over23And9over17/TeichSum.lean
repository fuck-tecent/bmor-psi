import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.TeichParams
import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.TeichFactor
import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.ShiftTheta

/-!
The six positive coordinates on a Teichmüller orbit give the Laurent sum.
At rank eight the second coefficient carries the s-th power of the parameter.
At rank six that power goes into λ instead. Both give the same total exponent
r+s on the last Laurent monomial.
-/

noncomputable section
namespace Dwork.FKM
open Finset Tr
variable {p m : ℕ} [Fact p.Prime]

theorem Tr.prod_theta6 (hp : 101 < p) (hm : 1 ≤ m) (large : Bool)
    (x : Fin 6 → FqSubfield p 1 m) :
    (∏ i ∈ range m, ev x i (Shift.theta6 p hp large) (Shift.rho_nonneg p)) =
      canonicalAddChar p 1 m (dworkTheta p 1) dworkTheta_one_pow_p (pot large x) := by
  let ψ := canonicalAddChar p 1 m (dworkTheta p 1) dworkTheta_one_pow_p
  simp only [ev, Shift.theta6_eval]
  rw [Finset.prod_comm]
  trans ∏ j : Fin 6, if j = 4 ∧ large = false then 1 else ψ (x j)
  · refine prod_congr rfl fun j _ => ?_
    by_cases hj : j = 4 ∧ large = false
    · simp only [ite_eq_left hj, prod_const_one]
    · simp only [ite_eq_right hj]
      exact Birch.AH.prod_theta p hp hm (x j)
  · change _ = ψ (pot large x)
    cases large <;> simp [pot, Fin.prod_univ_succ, AddChar.map_add_eq_mul, mul_assoc]

private def base (p m : ℕ) [Fact p.Prime] : ZMod p →+* FqSubfield p 1 m where
  toFun := zmodInFq p 1 m
  map_zero' := Subtype.ext (map_zero (algebraMap _ _))
  map_one' := Subtype.ext (map_one (algebraMap _ _))
  map_add' x y := Subtype.ext (map_add (algebraMap _ _) x y)
  map_mul' x y := Subtype.ext (map_mul (algebraMap _ _) x y)

theorem teich_sum (hp : 101 < p) (hm : 1 ≤ m) {large : Bool} {a b c : ZMod p}
    (ha : a ≠ 0) (hc : c ≠ 0) (hb : large = true ↔ b ≠ 0)
    (t : (FqSubfield p 1 m)ˣ) :
    let z := teichLift p (t : FqSubfield p 1 m).1
    (∑ x : Fin 6 → FqSubfield p 1 m, weights x *
        (∏ i ∈ range m, ev x i (Shift.theta6 p hp large) (Shift.rho_nonneg p)) *
        factor large (teichA a * z^(r large))
          (teichB large b * z^(if large then s large else 0))
          (teichL large a b c * z^(if large then 0 else s large)) x) =
       ((p^m-1:ℕ):ℂ_[p])^3 * SAt p m (r large) (s large) a b c t
         (dworkTheta p 1) dworkTheta_one_pow_p := by
  intro z
  let ι := base p m
  let b' := if large then b else 1
  let A := ι a * (t : FqSubfield p 1 m) ^ r large
  let B := ι b' * (t : FqSubfield p 1 m) ^ (if large then s large else 0)
  let l := ι (c / (a * b')) * (t : FqSubfield p 1 m) ^ (if large then 0 else s large)
  have hb' : b' ≠ 0 := by
    dsimp [b']
    split
    · exact hb.mp ‹_›
    · exact one_ne_zero
  have hι {u : ZMod p} (hu : u ≠ 0) : ι u ≠ 0 :=
    fun h => hu (ι.injective (h.trans (map_zero _).symm))
  have hA : A ≠ 0 := mul_ne_zero (hι ha) (pow_ne_zero _ t.ne_zero)
  have hB : B ≠ 0 := mul_ne_zero (hι hb') (pow_ne_zero _ t.ne_zero)
  have hl : l ≠ 0 :=
    mul_ne_zero (hι (div_ne_zero hc (mul_ne_zero ha hb'))) (pow_ne_zero _ t.ne_zero)
  have hd : large = false → B = 1 := by
    intro he
    simp [B, b', he]
  have hA' : teichA a * z^(r large) = liftFq A := by
    unfold A
    rw [liftFq_mul, liftFq_pow]
    rfl
  have hB' : teichB large b * z^(if large then s large else 0) = liftFq B := by
    unfold B
    rw [liftFq_mul, liftFq_pow]
    rfl
  have hl' : teichL large a b c * z^(if large then 0 else s large) = liftFq l := by
    unfold l
    rw [liftFq_mul, liftFq_pow]
    rfl
  have hsecond : (if large then B else 0) = ι b * (t : FqSubfield p 1 m) ^ s large := by
    by_cases h : large = true
    · simp [B, b', h]
    · have he : b = 0 := by
        by_contra hne
        exact h (hb.mpr hne)
      simp [h, he]
  have hlast : l * (A * B) = ι c * (t : FqSubfield p 1 m) ^ (r large + s large) := by
    have he := div_mul_cancel₀ c (mul_ne_zero ha hb')
    calc
      _ = ι (c / (a * b') * (a * b')) * (t : FqSubfield p 1 m) ^ (r large + s large) := by
        unfold A B l
        rw [map_mul, map_mul, pow_add]
        cases large <;> simp only [Bool.false_eq_true, ite_false, ite_true, pow_zero] <;> ring
      _ = _ := by rw [he]
  simp only [hA', hB', hl', prod_theta6 hp hm]
  rw [sum_factor hm hA hB hl hd, hsecond, hlast]
  rfl

theorem teich_trace {u v : ℂ_[p]} (hm : 1 ≤ m)
    (he : ((p^m-1:ℕ):ℂ_[p])^6 * u =
      (1-((p^m:ℕ):ℂ_[p]))^3 * (((p^m-1:ℕ):ℂ_[p])^3 * v)) : u = -v := by
  have hq := Nat.one_lt_pow (Nat.ne_of_gt hm) (Fact.out : p.Prime).one_lt
  have hne : ((p^m-1:ℕ):ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.sub_pos_of_lt hq).ne'
  apply mul_left_cancel₀ (pow_ne_zero 6 hne)
  rw [he, Nat.cast_sub hq.le, Nat.cast_one]
  ring

end Dwork.FKM
