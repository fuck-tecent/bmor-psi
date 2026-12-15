import Conjectures.OddPerfect.RedASoleHubAndWindow.RedAMulti

/-!
Finite Euler products only. The ratio between exponents 3 and 1 is the
inverse abundancy of the new square rows. There is no evaluation of the
infinite zeta function at its pole.
-/
namespace RedAMulti
open Finset RedAOneStep
noncomputable section
variable {j n r s p : ℕ} {Z : Finset ℕ}

def CloseSeed (j n : ℕ) : Prop := j*(2*n-sig n) < n
def mass (Z : Finset ℕ) : ℚ := ∑ p ∈ Z, 1 / (p : ℚ)
def invGain (p : ℕ) : ℚ := (p:ℚ)^2 / (phi p : ℚ)
def zetaFactor (p k : ℕ) : ℚ := (1 - 1 / (p:ℚ)^k)⁻¹
def zetaFinite (Z : Finset ℕ) (k : ℕ) : ℚ := ∏ p ∈ Z, zetaFactor p k

theorem close_bound (d : Seed j n r s) (hd : CloseSeed j n) : 5*r < 6*s := by
  unfold CloseSeed at hd
  have h1 := (Nat.mul_le_mul_right (2*n-sig n) d.hj).trans_lt hd
  have h2 : 5*n < 3*sig n := by omega
  rw [d.balance] at h2
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (n/r))
  nlinarith only [h2,Nat.div_mul_cancel d.hrn]

theorem inv_local (hp : 1 < p) :
    zetaFactor p 3 / zetaFactor p 1 = invGain p := by
  have h : (1:ℚ) < p := by exact_mod_cast hp
  have hp0 : 0 < (p:ℚ) := by linarith
  have hp1 : (p:ℚ)^3-1 ≠ 0 := by
    have ht := mul_pos (sub_pos.mpr h) (show (0:ℚ) < (p:ℚ)^2+p+1 by positivity)
    nlinarith only [ht]
  have hp2 : (p:ℚ)-1 ≠ 0 := by linarith
  unfold zetaFactor invGain phi
  push_cast
  rw [pow_one]
  field_simp
  ring

theorem euler_ratio (f : Fresh n s Z) :
    zetaFinite Z 3 / zetaFinite Z 1 = (squares Z : ℚ) / rows Z := by
  unfold zetaFinite squares rows
  push_cast
  rw [← prod_div_distrib, ← prod_div_distrib]
  exact prod_congr rfl fun p hp => inv_local (f p hp).1.one_lt

theorem inverse_ratio (d : Seed j n r s) (f : Fresh n s Z) (c : Closed n s Z) :
    zetaFinite Z 3 / zetaFinite Z 1 =
      (sig (sqCover s) : ℚ) * s / ((r:ℚ)*sqCover s) := by
  rw [euler_ratio f]
  have hp : (0:ℚ) < rows Z := by exact_mod_cast rows_pos Z
  have hr : (0:ℚ) < r := by exact_mod_cast d.hr.pos
  have hb : (0:ℚ) < sqCover s := by exact_mod_cast cover_pos s
  apply (div_eq_div_iff hp.ne' (mul_pos hr hb).ne').mpr
  have h : squares Z * (r*sqCover s) = sig (sqCover s)*s*rows Z := by
    calc
      _ = (r*residual s*squares Z)*s := by rw [cover_eq d.hs]; ring
      _ = _ := by rw [← normalized d f c]; ring
  exact_mod_cast h

theorem gain_lower (hp : 1 < p) : 1-1/(p:ℚ) ≤ invGain p := by
  unfold invGain phi
  push_cast
  have h : (1:ℚ) < p := by exact_mod_cast hp
  have hh : (0:ℚ) < p := by linarith
  field_simp
  linarith

theorem union_bound (f : Fresh n s Z) :
    1 - mass Z ≤ zetaFinite Z 3 / zetaFinite Z 1 := by
  unfold zetaFinite mass
  rw [← prod_div_distrib]
  induction Z using Finset.induction_on with
  | empty => simp
  | @insert p Z hp ih =>
    have fp := f p (mem_insert_self _ _)
    have hr : Fresh n s Z := fun q hq => f q (mem_insert_of_mem hq)
    have ht : (1:ℚ) < p := by exact_mod_cast fp.1.one_lt
    have hp0 : (0:ℚ) < p := by linarith
    have hinv : (0:ℚ) ≤ 1-1/(p:ℚ) := sub_nonneg.mpr ((div_le_one hp0).mpr ht.le)
    have hm : (0:ℚ) ≤ ∑ q ∈ Z, 1/(q:ℚ) := sum_nonneg fun _ _ => by positivity
    have hu : (0:ℚ) ≤ ∏ q ∈ Z, zetaFactor q 3 / zetaFactor q 1 := by
      apply prod_nonneg
      intro q hq
      rw [inv_local (hr q hq).1.one_lt]
      unfold invGain
      positivity
    rw [prod_insert hp,sum_insert hp,inv_local fp.1.one_lt]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (gain_lower fp.1.one_lt) hu)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih hr) hinv)
    nlinarith only [mul_nonneg (show (0:ℚ) ≤ 1/(p:ℚ) by positivity) hm]

theorem mass_bound (d : Seed j n r s) (hd : CloseSeed j n)
    (hrm : Room j r s) (f : Fresh n s Z) (c : Closed n s Z) :
    1 / (24*(j:ℚ)) < mass Z := by
  have h := union_bound f
  rw [inverse_ratio d f c] at h
  have hj : (0:ℚ) < j := by exact_mod_cast (show 0 < j by have := d.hj; omega)
  have hr : (0:ℚ) < r := by exact_mod_cast d.hr.pos
  have hb : (0:ℚ) < sqCover s := by exact_mod_cast cover_pos s
  have hroom : (20:ℚ)*j*sig (sqCover s)*s + s*sqCover s ≤ 20*j*r*sqCover s := by
    unfold Room at hrm
    exact_mod_cast hrm
  have hc : (5:ℚ)*r < 6*s := by exact_mod_cast close_bound d hd
  have hratio : (sig (sqCover s) : ℚ)*s / ((r:ℚ)*sqCover s) < 1 - 1/(24*(j:ℚ)) := by
    field_simp
    nlinarith only [hroom,mul_lt_mul_of_pos_right hc hb]
  linarith only [h,hratio]

theorem small_prime (d : Seed j n r s) (hd : CloseSeed j n)
    (hrm : Room j r s) (f : Fresh n s Z) (c : Closed n s Z) :
    ∃ p ∈ Z, p < 24*j*Z.card := by
  have h := mass_bound d hd hrm f c
  have hj : (0:ℚ) < j := by exact_mod_cast (show 0 < j by have := d.hj; omega)
  by_contra! bad
  unfold mass at h
  have hne : Z.Nonempty := by
    by_contra he
    rw [not_nonempty_iff_eq_empty.mp he,sum_empty] at h
    exact (not_lt_of_ge (by positivity)) h
  have hcard : (0:ℚ) < Z.card := by exact_mod_cast card_pos.mpr hne
  apply (not_le_of_gt h)
  calc
    _ ≤ ∑ _p ∈ Z, 1/((24:ℚ)*j*Z.card) := by
      refine sum_le_sum fun p hp => one_div_le_one_div_of_le (by positivity) ?_
      exact_mod_cast bad p hp
    _ = _ := by rw [sum_const,nsmul_eq_mul]; field_simp

end
end RedAMulti

