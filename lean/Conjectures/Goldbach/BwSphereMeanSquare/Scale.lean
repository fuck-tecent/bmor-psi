import Conjectures.Goldbach.BwSphereMeanSquare.Draw
import Conjectures.Goldbach.BwSphereMeanSquare.Base
import Conjectures.Goldbach.BwSphereMeanSquare.Box.Compare

namespace Sphere
open Finset Real
noncomputable section
def om (X H : ℝ) :=
  let d := log (H/√X) / log X
  if d = 0 then 0 else d / log (2/d)
def target (b : ℕ) (m : ℤ) (u : ℕ → ℤ) (A : F) := m + ∑ i ∈ A, u i * (b:ℤ)^i
def digits (b h : ℕ) (u : ℕ → ℤ) :=
  ∀ i ∈ spots h, 1 ≤ (u i).natAbs ∧ (u i).natAbs ≤ b-1
def Valid (C X : ℝ) (z : ℤ) := X ≤ (z:ℝ) ∧ (z:ℝ) ≤ C*X ∧ Even z
structure Scale (b : ℕ) (C X H : ℝ) : Prop where
  hb : 2 ≤ b
  hc : (b:ℝ)^2 ≤ C
  hx : 256 ≤ X
  hcx : C^4 ≤ X
  hH : √X ≤ H
  hHX : H ≤ C * X

variable {b : ℕ} {C X H : ℝ}
namespace Scale
variable (v : Scale b C X H)
include v
lemma b2 : 2 ≤ (b:ℝ) := by exact_mod_cast v.hb
lemma c4 : 4 ≤ C := by nlinarith [v.b2,v.hc]
lemma cp : 0 < C := by linarith [v.c4]
lemma xp : 0 < X := by linarith [v.hx]
lemma cx : C ≤ X := (le_self_pow₀ (by linarith [v.c4]) (by decide : (4:ℕ) ≠ 0)).trans v.hcx
lemma h16 : 16 ≤ H := (Real.le_sqrt_of_sq_le (by linarith [v.hx])).trans v.hH
lemma hp : 0 < H := by linarith [v.h16]
lemma lp : 0 < log X := log_pos (by linarith [v.hx])
lemma bl : 0 < log b := log_pos (by linarith [v.b2])
lemma cl : 4 * log C ≤ log X := by
  have hh := log_le_log (pow_pos v.cp 4) v.hcx
  rwa [log_pow,show ((4:ℕ):ℝ) = 4 by norm_num] at hh
lemma lh : log X / 2 ≤ log H := (log_sqrt v.xp.le).symm.le.trans
  (log_le_log (sqrt_pos.mpr v.xp) v.hH)
lemma logUpper {y : ℝ} (hy : 0 < y) (h : y ≤ C * X) : log y ≤ 2 * log X := by
  apply (log_le_log hy h).trans
  rw [log_mul v.cp.ne' v.xp.ne']
  linarith [v.cl,v.lp]
lemma om_bounds : 0 ≤ om X H ∧ om X H ≤ 2 := by
  let d := log (H/√X) / log X
  have hy : log (H/√X) ≤ log X := by
    rw [log_div v.hp.ne' (sqrt_pos.mpr v.xp).ne', log_sqrt v.xp.le]
    have hh := log_le_log v.hp v.hHX
    rw [log_mul v.cp.ne' v.xp.ne'] at hh
    linarith [v.cl,v.lp]
  have hd : d ≤ 1 := (div_le_one v.lp).mpr hy
  have hd0 : 0 ≤ d := div_nonneg (log_nonneg ((one_le_div (sqrt_pos.mpr v.xp)).mpr v.hH)) v.lp.le
  change 0 ≤ (if d = 0 then 0 else d / log (2/d)) ∧ (if d = 0 then 0 else d / log (2/d)) ≤ 2
  split
  · norm_num
  next h =>
    have dp := lt_of_le_of_ne hd0 (Ne.symm h)
    have hl : 1/2 ≤ log (2/d) := (show (1:ℝ)/2 ≤ log 2 by linarith [log_two_gt_d9]).trans
      (log_le_log (by norm_num) ((le_div_iff₀ dp).mpr (by linarith)))
    have hl0 : 0 < log (2/d) := by linarith
    exact ⟨by positivity,(div_le_iff₀ hl0).mpr (by linarith)⟩
lemma bound {h : ℕ} (hl : H/C ≤ (b:ℝ)^h) (hu : (b:ℝ)^h ≤ X) :
    log X ≤ 4*log b*h ∧ (h:ℝ) ≤ 4*log X ∧ (h:ℝ)*log b ≤ log X := by
  have a := log_le_log (div_pos v.hp v.cp) hl
  have d := log_le_log (pow_pos (show 0 < (b:ℝ) by linarith [v.b2]) h) hu
  rw [log_div v.hp.ne' v.cp.ne',log_pow] at a
  rw [log_pow] at d
  have hb' : 1/2 ≤ log b := by linarith [log_le_log (by norm_num) v.b2,log_two_gt_d9]
  exact ⟨by linarith [v.lh,v.cl],by nlinarith [v.lp,Nat.cast_nonneg (α:=ℝ) h],d⟩
lemma low {h : ℕ} (hl : H/C ≤ (b:ℝ)^h) (hu : (b:ℝ)^h ≤ X) :
    ∃ n : ℕ, n ≤ h ∧ h ≤ 4*n ∧ H/C ≤ (b:ℝ)^n ∧ (b:ℝ)^n ≤ H := by
  let l := Nat.log b ⌊H⌋₊
  let n := min h l
  have hn : n ≤ h := min_le_left .. 
  have hpos : 0 < ⌊H⌋₊ := Nat.floor_pos.mpr (by linarith [v.h16])
  have h1 : (b:ℝ)^n ≤ H := by
    apply le_trans _ (Nat.floor_le v.hp.le)
    exact_mod_cast (Nat.pow_le_pow_right (show 0 < b by have := v.hb; omega) (min_le_right h l)).trans
      (Nat.pow_log_le_self b hpos.ne')
  have h2 : H/C ≤ (b:ℝ)^n := by
    rcases min_choice h l with hk|hk
    · rwa [show n = h from hk]
    have ht : H < (b:ℝ)^(l+1) := by
      have hr : ⌊H⌋₊ < b^(l+1) := Nat.lt_pow_succ_log_self v.hb _
      exact (Nat.lt_floor_add_one H).trans_le (by exact_mod_cast hr)
    rw [div_le_iff₀ v.cp,show n = l from hk]
    rw [pow_succ] at ht
    exact ht.le.trans (mul_le_mul_of_nonneg_left (by nlinarith [v.b2,v.hc]) (by positivity))
  have h3 : (b:ℝ)^n ≤ X :=
    (pow_le_pow_right₀ (by linarith [v.b2] : 1 ≤ (b:ℝ)) hn).trans hu
  refine ⟨n,hn,?_,h2,h1⟩
  have hh : (h:ℝ) ≤ 4*(n:ℝ) := by
    apply le_of_mul_le_mul_right _ v.bl
    linarith [(v.bound h2 h3).1,(v.bound hl hu).2.2]
  exact_mod_cast hh

end Scale
lemma Valid.pos {z : ℤ} (hz : Valid C X z) (hx : 0 < X) : 0 < z := by
  exact_mod_cast hx.trans_le hz.1
lemma Valid.abs {z : ℤ} (hz : Valid C X z) (hx : 0 < X) : (z.natAbs:ℝ) = (z:ℝ) := by
  rw [← Int.cast_natCast (R := ℝ), Int.natAbs_of_nonneg (hz.pos hx).le]
lemma Valid.nat {z : ℤ} (hz : Valid C X z) (hx : 0 < X) :
    X ≤ (z.natAbs:ℝ) ∧ (z.natAbs:ℝ) ≤ C*X ∧ Even z.natAbs := by
  rw [hz.abs hx]
  exact ⟨hz.1,hz.2.1,by
    apply even_iff_two_dvd.mpr
    exact Int.natCast_dvd.mp (by simpa using even_iff_two_dvd.mp hz.2.2)⟩
end
end Sphere
