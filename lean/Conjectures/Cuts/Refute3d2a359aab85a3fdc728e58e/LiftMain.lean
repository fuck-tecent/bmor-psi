import Conjectures.Cuts.Refute3d2a359aab85a3fdc728e58e.LiftUpper
import Conjectures.Cuts.Refute3d2a359aab85a3fdc728e58e.LiftParams
import Conjectures.Cuts.Refute3d2a359aab85a3fdc728e58e.LiftAP
import Conjectures.Cuts.Refute3d2a359aab85a3fdc728e58e.LiftBad
import Conjectures.Cuts.Refute3d2a359aab85a3fdc728e58e.LiftPairs

namespace LiftTail
open Finset

private theorem compare {B t X Q F : ℝ} (ht : 6000000 ≤ t) (hx : 1<X)
    (hq : 0<Q) (hf : 0<F) (hb : Q ≤ 16*t*B) (hf' : Q ≤ 2*F) :
    2*(20*X/Real.log X)*(20*X/(F*Real.log X)) <
    B*(X/(10*Q*Real.log X))^2*(t^2/2) := by
  have ht0 : 0<t := by linarith
  have hx0 : 0<X := by linarith
  have hl := Real.log_pos hx
  have hm : Q^2 ≤ 32*t*B*F := by
    nlinarith only [mul_le_mul hb hf' hq.le (hq.le.trans hb)]
  have h : 160000*Q^2 < B*t^2*F := by
    linarith only [mul_le_mul_of_nonneg_left hm ht0.le,
      mul_le_mul_of_nonneg_right ht (sq_nonneg Q),sq_pos_of_pos hq]
  field_simp
  linarith

theorem refute (h : DirichletLZerosOnLine) : ¬ (by
  classical
  exact
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    let S := (Finset.Icc 1 (N-1)).filter fun x => x.Prime ∧ (N-x).Prime
    let M : ℝ := S.card
    let L := Real.log (N:ℝ)
    let R : ℕ → ℕ := fun m => ∏ p ∈ m.primeFactors, p
    let D : ℕ → ℝ := fun m => Real.log ((m:ℝ)/(R m:ℝ))
    let T := S.filter fun x => Real.log L ≤ D (x*(N-x)+1)
    (T.card:ℝ) * Real.sqrt L ≤ M) := by
  classical
  rintro ⟨N₀, claim⟩
  obtain ⟨X₀, ap⟩ := apBounds h
  obtain ⟨t,X,Q,P,ht,hx,xe,q1,qx,hp⟩ :=
    params_of_ap (apBounds h) (N₀+X₀+3) 6000000
  have x3 : 3 ≤ X := by omega
  have xl : (1:ℝ) < X := by exact_mod_cast (show 1<X by omega)
  have qa : Q < X := by
    by_contra! hc
    have c : X^2 ≤ Q^10 := (Nat.pow_le_pow_left hc 2).trans
      (Nat.pow_le_pow_right q1 (by decide))
    nlinarith
  obtain ⟨A,ha⟩ := root hp
  obtain ⟨B,hb⟩ := residues hp ha
  have ax := ap X Q (by omega) q1 qx
  have lo := lower hp ha xe x3 q1 hb ax
  have hi := upper (A := A) x3 q1 qa ax
  have sav : (∑ N ∈ targets X Q A, ((T N).card:ℝ))*((t:ℝ)^2/2) ≤
      ∑ N ∈ targets X Q A, ((S N).card:ℝ) := by
    rw [sum_mul]
    apply sum_le_sum
    intro N hn
    obtain ⟨r,e,_⟩ := mem_filter.mp hn
    obtain ⟨l,_⟩ := mem_Icc.mp r
    have hlog : (t:ℝ)^2/2 ≤ Real.sqrt (Real.log N) := by
      apply Real.le_sqrt_of_sq_le
      refine le_trans ?_ (Real.log_le_log (by linarith : (0:ℝ)<X)
        (by exact_mod_cast (show X ≤ N by omega)))
      rw [xe,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
      push_cast
      linarith only [(show 0 ≤ (t:ℝ)^4 by positivity),mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le
        (show 0 ≤ (t:ℝ)^4 by positivity)]
    exact le_trans (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)) (claim N (by omega) e)
  have num := compare (B := B.card) (t := t) (Q := Q) (F := Nat.totient Q)
    (by exact_mod_cast ht) xl (by exact_mod_cast q1)
    (by exact_mod_cast Nat.totient_pos.mpr q1)
    (by exact_mod_cast hb.1) (by exact_mod_cast totientBound hp)
  exact num.not_ge ((mul_le_mul_of_nonneg_right lo (by positivity)).trans (sav.trans hi))

end LiftTail
