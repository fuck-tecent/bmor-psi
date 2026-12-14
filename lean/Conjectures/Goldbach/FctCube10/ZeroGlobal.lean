import Conjectures.Goldbach.FctCube10.ZeroFiber
import Conjectures.Goldbach.FctCube10.ZeroShape
import Conjectures.Goldbach.FctCube10.CleanNormSquare
import Conjectures.Goldbach.FctCube10.CleanDirectNormalize
import Conjectures.Goldbach.FctCube10.ZeroDisk

open NumberField IsDedekindDomain Polynomial
open IsDedekindDomain.HeightOneSpectrum
namespace FctCube10.PureCubic.Five.ZeroSeed.Model.Pure
noncomputable section

theorem norm_quad {P B : ℚ[X]} (hm : P.Monic) (hd : P.natDegree = 2) (h : P ∣ B^2 - g ℚ) :
    IsSquare (Algebra.norm ℚ (aeval γ P)) := by
  have eq : equiv_g (AdjoinRoot.mk (g ℚ) P) = aeval γ P := by
    rw [← AdjoinRoot.aeval_eq]
    change equiv_g.toAlgHom _ = _
    rw [← aeval_algHom_apply,AlgEquiv.coe_toAlgHom,equiv_g_root]
  have hh := FctCube10.Clean.norm_signed_mk_isSquare monic_g degree_g hm hd.le h
  rw [← eq,Algebra.norm_eq_of_algEquiv]
  simpa only [hd,neg_sq,one_pow,one_mul] using hh

private theorem dNorm : N dClass = 1 := by
  rw [dClass,N,Units.ModPow.map_mk,Units.ModPow.mk_eq_one_iff_isSquare]
  exact Shape.norm_D

private def Unram (z : Units.ModPow K 2) : Prop :=
  ∀ w : HeightOneSpectrum (𝓞 K), w.under ℤ ∉ bad → w.valuationOfNeZeroMod 2 z = 1

private theorem dUnram : Unram dClass := by
  intro w hw
  exact valuationOfNeZeroMod_square w dUnit (outside_point w hw)

private theorem away {z : Units.ModPow K 2} (ha : Admissible z) (hu : Unram z)
    {q : HeightOneSpectrum (𝓞 K)} (hq : q.asIdeal = Ideal.span {A^4-A^3+A^2-A+1})
    {w : HeightOneSpectrum (𝓞 K)} (hne : w ≠ q) : w.valuationOfNeZeroMod 2 z = 1 := by
  by_cases hb : w.under ℤ ∈ bad
  · exact even_except z ha.1 w hb
      (fun he => hne (HeightOneSpectrum.ext (he.trans hq.symm)))
  · exact hu w hb

private theorem classify_class {z : Units.ModPow K 2} (ha : Admissible z) (hu : Unram z) :
    z = 1 ∨ dClass*z = 1 := by
  obtain ⟨q,hq⟩ := exists_quartic
  by_cases hz : q.valuationOfNeZeroMod 2 z = 1
  · left
    apply exclude_even z ha
    intro w _
    by_cases he : w = q
    · exact he.symm ▸ hz
    exact away ha hu hq he
  right
  have hd : Admissible dClass := by
    simpa only [mul_one] using admissible_shift admissible_one dNorm
  have hneq : q.valuationOfNeZeroMod 2 dClass ≠ 1 := by
    intro h
    apply D_nontrivial
    apply exclude_even _ hd
    intro w _
    by_cases he : w = q
    · exact he.symm ▸ h
    exact away hd dUnram hq he
  apply exclude_even _ (admissible_shift ha dNorm)
  intro w _
  rw [map_mul]
  by_cases he : w = q
  · subst w
    exact (show ∀ x y : Multiplicative (ZMod 2), x ≠ 1 → y ≠ 1 → x*y=1
      by decide +kernel) _ _ hneq hz
  rw [away hd dUnram hq he,away ha hu hq he,one_mul]

set_option maxHeartbeats 900000 in
theorem square_or_twist {b c : ℚ} {B : ℚ[X]} (hb : B.natDegree ≤ 1)
    (h : Cube10Local.Quad b c ∣ B^2 - g ℚ) :
    IsSquare (aeval γ (Cube10Local.Quad b c)) ∨
      IsSquare ((300-γ) * aeval γ (Cube10Local.Quad b c)) := by
  let P := Cube10Local.Quad b c
  have hm : P.Monic := FctCube10.DirectHalf.quad_monic b c
  have hd : P.natDegree = 2 := FctCube10.DirectHalf.quad_degree b c
  have hp : aeval γ P ≠ 0 := Shape.aeval_small_ne hm.ne_zero (by omega)
  let u : Kˣ := Units.mk0 (aeval γ P) hp
  have hu : (u:K) = aeval γ P := rfl
  have ha : Admissible u := by
    refine ⟨?_,?_,?_⟩
    · rw [N,Units.ModPow.map_mk,Units.ModPow.mk_eq_one_iff_isSquare]
      exact norm_quad hm hd h
    · apply admits_mk u (A:=1) (B:=b) (C:=c) ⟨1,by simp⟩ one_ne_zero
      simp only [hu,P,Cube10Local.Quad,map_one,one_mul,map_add,map_mul,map_pow,aeval_X,aeval_C,
        one_pow,mul_one]
    · rw [dClass,← QuotientGroup.mk_mul]
      obtain ⟨x,y,z,hx,t,ht,he⟩ := Shape.product_shape hm hd hb h
      apply admits_mk (dUnit*u) (B:=y) (C:=z) hx ht
      rw [he,Units.val_mul,hu,mul_comm (aeval γ P)]
      rfl
  have hur : Unram u := by
    intro w hw
    exact valuationOfNeZeroMod_square w u (outside_quad h w hw)
  rcases classify_class ha hur with he|he
  · left
    exact Units.ModPow.mk_eq_one_iff_isSquare.mp he
  · right
    rw [dClass,← QuotientGroup.mk_mul] at he
    exact Units.ModPow.mk_eq_one_iff_isSquare.mp he

end
end FctCube10.PureCubic.Five.ZeroSeed.Model.Pure

namespace FctCube10.PureCubic.Five.ZeroSeed.Model.Halve

set_option maxHeartbeats 700000 in
theorem dichotomy {α δ d e : ℚ}
    (h : FctCube10.DirectHalf.quad (-8*α) (16*(α^2-δ)) ∣
      (FctCube10.DirectHalf.lin (32*(e-d*α)) (8*d))^2-g ℚ) :
    IsSquare ((θ-(α:L))^2-δ) ∨ IsSquare (((θ-(α:L))^2-δ)*((θ-50)^2-625)) := by
  have hb : (FctCube10.DirectHalf.lin (32*(e-d*α)) (8*d)).natDegree ≤ 1 := by
    rw [FctCube10.DirectHalf.lin,add_comm]
    exact natDegree_linear_le
  have hh := Pure.square_or_twist (b:=-8*α) (c:=16*(α^2-δ)) hb h
  have he : aeval γ (Cube10Local.Quad (-8*α) (16*(α^2-δ))) =
      16*((θ-(α:L))^2-δ) := by
    simp only [Cube10Local.Quad,map_add,map_mul,map_pow,map_neg,map_sub,map_ofNat,
      aeval_X,aeval_C,θ]
    change γ^2+ -8*(α:L)*γ+16*((α:L)^2-δ)=_
    ring
  rw [he] at hh
  rcases hh with ⟨y,hy⟩|⟨y,hy⟩
  · left
    exact ⟨y/4,by linear_combination hy/16⟩
  · right
    obtain ⟨t,ht⟩ := Shape.square_R
    refine ⟨y*t/16,?_⟩
    rw [show (θ-50)^2-625 = (300-γ)*(100-γ)/16 from by unfold θ; ring,ht]
    linear_combination (t*t/256)*hy

end FctCube10.PureCubic.Five.ZeroSeed.Model.Halve
