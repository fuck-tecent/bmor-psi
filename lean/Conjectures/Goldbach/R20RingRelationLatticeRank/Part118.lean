import Conjectures.Goldbach.R20RingRelationLatticeRank.Part117

section
namespace PrimeRelations.SignedBridge

open Finset MeasureTheory Real
open scoped Classical

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

theorem integral_on_arc (F : UnitCircle → ℂ) (x w : ℝ) (hw : 0 ≤ w) (small : w < 1/2) :
    (∫ α in Metric.closedBall (x:UnitCircle) w, F α ∂AddCircle.haarAddCircle) =
      ∫ t in x-w..x+w, F (t:UnitCircle) := by
  let B := Metric.closedBall (x:UnitCircle) w
  let J := Set.Ioc (x-1/2) (x+1/2)
  have cut : ((↑) : ℝ → UnitCircle) ⁻¹' B ∩ J = Set.Icc (x-w) (x+w) := by
    have sub : J ⊆ Metric.closedBall x (|(1:ℝ)|/2) := by
      rw [Real.closedBall_eq_Icc,abs_one]; exact Set.Ioc_subset_Icc_self
    change ((↑) : ℝ → UnitCircle) ⁻¹' Metric.closedBall (x:UnitCircle) w ∩ J = _
    rw [AddCircle.coe_real_preimage_closedBall_inter_eq 1 J sub,abs_one,ite_eq_left small,
      Real.closedBall_eq_Icc,Set.inter_eq_left]
    intro t ht
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have base := AddCircle.intervalIntegral_preimage 1 (x-1/2) (B.indicator F)
  rw [AddCircle.volume_eq_smul_haarAddCircle] at base
  simp only [ENNReal.ofReal_one,one_smul] at base
  rw [integral_indicator measurableSet_closedBall,show x-1/2+1=x+1/2 by ring,
    intervalIntegral.integral_of_le (by linarith)] at base
  have eq (t : ℝ) : B.indicator F (t:UnitCircle) =
      ((((↑) : ℝ → UnitCircle) ⁻¹' B).indicator fun v : ℝ => F (v:UnitCircle)) t := by rfl
  simp_rw [eq] at base
  change (∫ t in J, _) = ∫ α in B, F α ∂AddCircle.haarAddCircle at base
  have meas : Measurable ((↑) : ℝ → UnitCircle) := AddCircle.measurable_mk'
  rw [setIntegral_indicator (meas measurableSet_closedBall),
    Set.inter_comm,cut,integral_Icc_eq_integral_Ioc] at base
  rw [intervalIntegral.integral_of_le (by linarith)]
  exact base.symm

theorem integral_on_scaled_arc (F : UnitCircle → ℂ) (x H P : ℝ)
    (hp : 0 < P) (hw : 0 ≤ H) (small : H/P < 1/2) :
    (∫ α in Metric.closedBall (x:UnitCircle) (H/P), F α ∂AddCircle.haarAddCircle) =
      P⁻¹ • ∫ t in -H..H, F ((x+t/P:ℝ):UnitCircle) := by
  rw [integral_on_arc F x (H/P) (div_nonneg hw hp.le) small]
  have eq := intervalIntegral.integral_comp_add_div (fun t : ℝ => F (t:UnitCircle))
    (a:=-H) (b:=H) hp.ne' x
  rw [neg_div,← sub_eq_add_neg] at eq
  rw [eq,smul_smul,inv_mul_cancel₀ hp.ne',one_smul]

theorem center_separation {q r a b : ℕ} (hq : 0 < q) (hr : 0 < r)
    (ha : a<q) (hb : b<r) (ca : a.Coprime q) (cb : b.Coprime r)
    (different : q ≠ r ∨ a ≠ b) :
    1/((q:ℝ)*r) ≤ dist (((a:ℝ)/q:ℝ):UnitCircle) (((b:ℝ)/r:ℝ):UnitCircle) := by
  let y := (a:ℝ)/q-(b:ℝ)/r
  let n := round y
  have qr : (0:ℝ)<q := by exact_mod_cast hq
  have rr : (0:ℝ)<r := by exact_mod_cast hr
  have ab : 0 ≤ (a:ℝ)/q := by positivity
  have bb : 0 ≤ (b:ℝ)/r := by positivity
  have al : (a:ℝ)/q < 1 := by rw [div_lt_one qr]; exact_mod_cast ha
  have bl : (b:ℝ)/r < 1 := by rw [div_lt_one rr]; exact_mod_cast hb
  let k : ℤ := a*r-(b:ℤ)*q-n*(q:ℤ)*r
  have cast : (k:ℝ)=(y-n)*((q:ℝ)*r) := by dsimp only [k,y]; push_cast; field_simp
  have nz : k ≠ 0 := by
    intro zero
    rw [zero,Int.cast_zero] at cast
    have yn : y=n := sub_eq_zero.mp ((mul_eq_zero.mp cast.symm).resolve_right (mul_pos qr rr).ne')
    have nl : (-1:ℝ) < n := by rw [← yn]; dsimp only [y]; linarith
    have nh : (n:ℝ) < 1 := by rw [← yn]; dsimp only [y]; linarith
    have inl : (-1:ℤ) < n := by exact_mod_cast nl
    have inh : n < (1:ℤ) := by exact_mod_cast nh
    have nn : n=0 := by omega
    have cp : a*r=b*q := by
      have eq : (a:ℝ)/q=(b:ℝ)/r := by change (a:ℝ)/q-b/r=_ at yn; rw [nn,Int.cast_zero] at yn; linarith
      exact_mod_cast (div_eq_div_iff qr.ne' rr.ne').mp eq
    have eq : q=r := Nat.dvd_antisymm
      (ca.symm.dvd_of_dvd_mul_left (cp ▸ dvd_mul_left q b))
      (cb.symm.dvd_of_dvd_mul_left (cp.symm ▸ dvd_mul_left r a))
    subst r
    exact different.elim (fun z => z rfl) (fun z => z (Nat.eq_of_mul_eq_mul_right hq cp))
  have z : (1:ℝ) ≤ |(k:ℝ)| := by
    obtain neg | pos := Int.cast_le_neg_one_or_one_le_cast_of_ne_zero ℝ nz
    · exact (by linarith only [neg,neg_le_abs (k:ℝ)])
    · exact pos.trans (le_abs_self _)
  rw [dist_eq_norm,← QuotientAddGroup.mk_sub,AddCircle.norm_eq]
  simp only [inv_one,one_mul,mul_one]
  change 1/((q:ℝ)*r) ≤ |y-n|
  rwa [div_le_iff₀ (mul_pos qr rr),← abs_of_pos (mul_pos qr rr),← abs_mul,← cast]

end PrimeRelations.SignedBridge
end
