import Mathlib
open Finset
open scoped ComplexConjugate

namespace EvenResidueVariance
/- 单位群上的有限傅里叶等距沿用 76c19848 的 DyadicExceptionLittleOSqrt.lean
中的 unit_transform_sq。下面的中心化与偶特征投影在这一等距上进行。 -/
private theorem unit_transform_sq {q : ℕ} [NeZero q] (f : (ZMod q)ˣ → ℂ) :
    (∑ χ : DirichletCharacter ℂ q, ‖∑ u : (ZMod q)ˣ, χ (u : ZMod q)*f u‖^2) =
      (q.totient : ℝ)*∑ u : (ZMod q)ˣ, ‖f u‖^2 := by
  classical
  let F (χ : DirichletCharacter ℂ q) := ∑ u : (ZMod q)ˣ, χ (u : ZMod q)*f u
  have hc (χ : DirichletCharacter ℂ q) (v : (ZMod q)ˣ) : conj (χ (v : ZMod q)) = χ ((v : ZMod q)⁻¹) := by
    have hn : χ (v : ZMod q) ≠ 0 := fun he => by simpa only [he,norm_zero,zero_ne_one] using χ.unit_norm_eq_one v
    apply mul_left_cancel₀ hn
    rw [←map_mul,ZMod.inv_coe_unit,Units.mul_inv,map_one,Complex.mul_conj,Complex.normSq_eq_norm_sq,χ.unit_norm_eq_one]; norm_num
  have orth (u v : (ZMod q)ˣ) :
      (∑ χ : DirichletCharacter ℂ q, χ (u : ZMod q) * conj (χ (v : ZMod q))) = if u=v then (q.totient : ℂ) else 0 := by
    calc
      _ = ∑ χ : DirichletCharacter ℂ q, χ (v : ZMod q)⁻¹*χ (u : ZMod q) :=
        sum_congr rfl fun χ _ => by rw [hc,mul_comm]
      _ = _ := by rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ v.isUnit]; simp only [Units.val_inj,eq_comm (a := v) (b := u)]
  have hF (χ : DirichletCharacter ℂ q) : F χ*conj (F χ) =
      ∑ u : (ZMod q)ˣ, ∑ v : (ZMod q)ˣ, (χ (u : ZMod q)*conj (χ (v : ZMod q)))*(f u*conj (f v)) := by
    simp only [F,map_sum,map_mul,sum_mul,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl; intro u _; apply sum_congr rfl; intro v _; ring
  have hboth : (∑ χ, F χ*conj (F χ)) = (q.totient : ℂ)*∑ u, f u*conj (f u) := calc
    _ = ∑ u : (ZMod q)ˣ, ∑ v : (ZMod q)ˣ,
        (∑ χ : DirichletCharacter ℂ q, χ (u : ZMod q)*conj (χ (v : ZMod q)))*(f u*conj (f v)) := by
      simp_rw [hF]; rw [sum_comm]
      apply sum_congr rfl; intro u _; rw [sum_comm]; simp only [sum_mul]
    _ = _ := by simp only [orth,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true,mul_sum]
  apply Complex.ofReal_injective
  push_cast
  simpa only [Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_pow,F] using hboth


private theorem constant_mode {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (h : χ ≠ 1) :
    ∑ r : (ZMod q)ˣ, χ (r : ZMod q) = 0 := by
  obtain ⟨b,hb⟩ := MulChar.ne_one_iff.mp h
  have he := Equiv.sum_comp (Equiv.mulLeft b) (fun a : (ZMod q)ˣ => χ (a : ZMod q))
  change (∑ a : (ZMod q)ˣ, χ (↑(b*a) : ZMod q)) = ∑ a : (ZMod q)ˣ, χ (a : ZMod q) at he
  simp only [Units.val_mul,map_mul,←Finset.mul_sum] at he
  exact eq_zero_of_mul_eq_self_left hb he

end EvenResidueVariance
open EvenResidueVariance

theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtEvenResidueVarianceProjection : (by
  classical
  exact
    ∀ (q : ℕ) [NeZero q], 3 ≤ q →
      ∀ A : (ZMod q)ˣ → ℂ,
        let sym := fun r : (ZMod q)ˣ => (A r+A ((-1 : (ZMod q)ˣ)*r))/2
        let mean := (∑ r : (ZMod q)ˣ, A r)/(q.totient : ℂ)
        let evenNonprincipal := Finset.univ.filter (fun χ : DirichletCharacter ℂ q =>
          χ ≠ 1 ∧ χ (-1 : ZMod q) = 1)
        (∑ χ ∈ evenNonprincipal, ‖∑ r : (ZMod q)ˣ, A r*χ (r : ZMod q)‖^2) =
          (q.totient : ℝ)*(∑ r : (ZMod q)ˣ, ‖sym r-mean‖^2)) := by
  classical
  intro q _ _ A sym mean S
  let F (χ : DirichletCharacter ℂ q) := ∑ r : (ZMod q)ˣ, χ (r:ZMod q)*A r
  have reflect (χ : DirichletCharacter ℂ q) :
      (∑ r : (ZMod q)ˣ, χ (r:ZMod q)*A ((-1:(ZMod q)ˣ)*r)) =
        χ (-1:ZMod q)*F χ := by
    have e := Equiv.sum_comp (Equiv.mulLeft (-1:(ZMod q)ˣ))
      (fun r : (ZMod q)ˣ => χ (r:ZMod q)*A ((-1:(ZMod q)ˣ)*r))
    rw [← e]
    simp only [Equiv.coe_mulLeft,← mul_assoc,neg_one_mul,neg_neg,one_mul,Units.val_mul,
      Units.val_neg,Units.val_one,map_mul,F,Finset.mul_sum,mul_assoc]
    apply Finset.sum_congr rfl
    intro r _
    rw [show -(r:ZMod q) = (-1)*(r:ZMod q) by ring,map_mul,mul_assoc]
  have sym_mode (χ : DirichletCharacter ℂ q) :
      (∑ r : (ZMod q)ˣ, χ (r:ZMod q)*sym r) =
      (F χ+χ (-1:ZMod q)*F χ)/2 := by
    simp only [sym,mul_div_assoc',mul_add,← Finset.sum_div,Finset.sum_add_distrib,reflect,F]
  have ht : (q.totient:ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  have mode (χ : DirichletCharacter ℂ q) :
      (∑ r : (ZMod q)ˣ, χ (r:ZMod q)*(sym r-mean)) =
        if χ ≠ 1 ∧ χ (-1:ZMod q)=1 then F χ else 0 := by
    rw [show (∑ r : (ZMod q)ˣ, χ (r:ZMod q)*(sym r-mean)) =
      (∑ r : (ZMod q)ˣ, χ (r:ZMod q)*sym r) -
      (∑ r : (ZMod q)ˣ, χ (r:ZMod q))*mean by simp [mul_sub,Finset.sum_sub_distrib,Finset.sum_mul],
      sym_mode]
    by_cases h : χ=1
    · subst χ
      have hneg : (1 : DirichletCharacter ℂ q) (-1:ZMod q)=1 :=
        MulChar.one_apply (isUnit_one.neg)
      simp [F,hneg,MulChar.one_apply_coe,ZMod.card_units_eq_totient,mean]
      field_simp
      <;> ring
    · rw [constant_mode χ h,zero_mul,sub_zero]
      rcases χ.even_or_odd with he|ho
      · change χ (-1:ZMod q)=1 at he
        rw [if_pos ⟨h,he⟩,he]
        ring
      · change χ (-1:ZMod q)= -1 at ho
        rw [if_neg (by rw [ho];norm_num),ho]
        ring
  rw [← unit_transform_sq (fun r => sym r-mean)]
  simp_rw [mode]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro χ _
  by_cases h : χ ≠ 1 ∧ χ (-1:ZMod q)=1
  · rw [ite_eq_left h,ite_eq_left h]
    simp only [F,mul_comm (A _) (χ _)]
  · simp [h]
