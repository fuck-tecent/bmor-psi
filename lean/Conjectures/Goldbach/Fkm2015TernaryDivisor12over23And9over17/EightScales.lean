import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.SixScales

/-! Reuse the verified Birch rank-six scales. Evaluation at the point one
recovers the two scalar relations. Dividing the large scale by the
coordinate scale raises both parameter exponents by two. -/
noncomputable section
namespace Dwork.FKM.Reduction
open Birch
variable {p : ℕ} [Fact p.Prime]

theorem exists_scales (hp : 101 < p) {a b : ℂ_[p]} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    ∃ γ u d : ℂ_[p], ‖γ‖ * (Birch.rb p).1 = 1 ∧ 1 < ‖u‖ ∧ 1 < ‖u*d‖ ∧ ‖d‖ < 1 ∧
      ‖d‖ ^ 3 = ‖γ‖^2 ∧
      (dworkGamma p ^ 2 * a) • (TateDisk.T (p:=p) (r:=Birch.rb p) ^ 5) =
        (u^2) • ((γ • TateDisk.T)^5) ∧
      (dworkGamma p ^ 2 * b) • (TateDisk.T (p:=p) (r:=Birch.rb p) ^ 3) =
        (u^2*d^3) • ((γ • TateDisk.T)^3) := by
  obtain ⟨γ,u,d,hγ,hu,hv,hd,hx,hy⟩ :=
    Six.exists_scales hp (a := -a) ((norm_neg a).trans ha) hb
  have hg0 : γ ≠ 0 := fun h => by simp [h] at hγ
  have hgp := norm_pos_iff.mpr hg0
  have hgl : ‖γ‖ < 1 := by
    have h := mul_lt_mul_of_pos_left (rb_gt p) hgp
    rwa [hγ, mul_one] at h
  have h1 : ‖(1 : ℂ_[p])‖ ≤ (rb p).1 := (norm_one.le.trans (rb_gt p).le)
  have e₁ := congrArg (TateDisk.eval (r := rb p) 1 h1) hx
  have e₂ := congrArg (TateDisk.eval (r := rb p) 1 h1) hy
  simp only [xVar, yVar, map_smul, map_pow, TateDisk.eval_T, smul_eq_mul, one_pow,
    mul_one, mul_neg, neg_mul, neg_inj] at e₁ e₂
  refine ⟨γ,u/γ,d,hγ,?_,?_,hd,?_,?_,?_⟩
  · rw [norm_div,one_lt_div hgp]
    exact hgl.trans hu
  · rw [div_mul_eq_mul_div, norm_div, one_lt_div hgp]
    exact hgl.trans hv
  · have ex := congrArg norm e₁
    have ey := congrArg norm e₂
    simp only [norm_mul, norm_pow, ha, hb, mul_one] at ex ey
    have hu₀ := zero_lt_one.trans hu
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hu₀.ne') hgp.ne')
    calc
      _ = ‖u‖^2 * ‖d‖^3 * ‖γ‖ := by ring
      _ = ‖u‖^2 * ‖γ‖^3 := ey.symm.trans ex
      _ = _ := by ring
  · rw [smul_pow, smul_smul, e₁]
    congr 1
    field_simp
  · rw [smul_pow, smul_smul, e₂]
    congr 1
    field_simp

end Dwork.FKM.Reduction
