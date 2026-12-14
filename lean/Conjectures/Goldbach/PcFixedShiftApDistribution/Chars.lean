import Conjectures.Goldbach.PcFixedShiftApDistribution.Window

noncomputable section
open Finset ArithmeticFunction
open KcOmegaVeryShortAsymptotic.Basic PCFourier
open scoped Classical ComplexConjugate
namespace PCDist

variable {Q : ℕ} [NeZero Q]

def classes (Q m v : ℕ) := (range Q).filter (fun t => t.Coprime Q ∧ Nat.ModEq m t v)

def gauss (S : Finset ℕ) (a : ℤ) (χ : DirichletCharacter ℂ Q) :=
  ∑ r ∈ S, ee ((a:ℝ) * r / Q) * χ ((r : ZMod Q)⁻¹)

theorem orthChar {r : ℕ} (hr : r < Q) (hc : r.Coprime Q) (n : ℕ) :
    ∑ χ : DirichletCharacter ℂ Q, χ ((r : ZMod Q)⁻¹) * χ (n : ZMod Q) =
      if r = Nat.mod n Q then (Q.totient : ℂ) else 0 := by
  rw [DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) ((ZMod.isUnit_iff_coprime _ _).mpr hc)]
  simp only [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt hr]
  rfl

theorem expand {S : Finset ℕ} (hS : ∀ r ∈ S, r < Q ∧ r.Coprime Q)
    (a : ℤ) (n : ℕ) :
    ∑ χ : DirichletCharacter ℂ Q, gauss S a χ * χ (n : ZMod Q) =
      if Nat.mod n Q ∈ S then ee ((a:ℝ) * n / Q) * Q.totient else 0 := by
  simp only [gauss,sum_mul,mul_assoc]
  rw [sum_comm]
  calc
    _ = ∑ r ∈ S, ee ((a:ℝ) * r / Q) *
          (if r = Nat.mod n Q then (Q.totient : ℂ) else 0) := by
      refine sum_congr rfl fun r hr => ?_
      rw [← mul_sum,orthChar (hS r hr).1 (hS r hr).2]
    _ = _ := by
      simp only [mul_ite,mul_zero,sum_ite_eq']
      let k := n / Q
      have h : (a:ℝ) * n / Q = (a:ℝ) * ↑(Nat.mod n Q) / Q + ↑(a * (↑k : ℤ)) := by
        have hq : (Q:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
        have hj : (↑(Nat.mod n Q):ℝ) + Q * (k:ℝ) = n := by exact_mod_cast Nat.mod_add_div n Q
        push_cast
        field_simp
        linear_combination - (a:ℝ) * hj
      rw [h,ee_add_int]

omit [NeZero Q] in
theorem char_conj {r : ℕ} (hr : r.Coprime Q) (χ : DirichletCharacter ℂ Q) :
    conj (χ ((r : ZMod Q)⁻¹)) = χ (r : ZMod Q) := by
  have hu := (ZMod.isUnit_iff_coprime r Q).mpr hr
  have h : χ (r : ZMod Q) * χ ((r : ZMod Q)⁻¹) = 1 := by
    rw [← map_mul, ZMod.mul_inv_of_unit _ hu,map_one]
  have hn : ‖χ (r : ZMod Q)‖ = 1 := by
    obtain ⟨u,hu⟩ := hu
    rw [← hu, χ.unit_norm_eq_one]
  have he : χ ((r : ZMod Q)⁻¹) = conj (χ (r : ZMod Q)) := by
    apply mul_left_cancel₀ (norm_ne_zero_iff.mp (show ‖χ (r : ZMod Q)‖ ≠ 0 by rw [hn]; exact one_ne_zero))
    rw [h,Complex.mul_conj,Complex.normSq_eq_norm_sq,hn]
    simp
  rw [he,starRingEnd_self_apply]

theorem gauss_energy {S : Finset ℕ} (hS : ∀ r ∈ S, r < Q ∧ r.Coprime Q)
    (a : ℤ) :
    ∑ χ : DirichletCharacter ℂ Q, ‖gauss S a χ‖ ^ 2 = (S.card : ℝ) * Q.totient := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_natCast]
  let G := fun χ : DirichletCharacter ℂ Q => gauss S a χ
  calc
    _ = ∑ χ, ∑ r ∈ S, conj (ee ((a:ℝ)*r/Q)) * (G χ * χ (r : ZMod Q)) := by
      refine sum_congr rfl fun χ _ => ?_
      rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
      change G χ * conj (∑ r ∈ S, ee ((a:ℝ)*r/Q) * χ ((r : ZMod Q)⁻¹)) = _
      rw [map_sum,mul_sum]
      exact sum_congr rfl fun r hr => by rw [map_mul,char_conj (hS r hr).2]; ring
    _ = ∑ _r ∈ S, (Q.totient : ℂ) := by
      rw [sum_comm]
      refine sum_congr rfl fun r hr => ?_
      dsimp only [G]
      rw [← mul_sum,expand hS,show Nat.mod r Q = r from Nat.mod_eq_of_lt (hS r hr).1,
        ite_eq_left hr,← mul_assoc,mul_comm (conj _),Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_ee]
      simp
    _ = _ := by rw [sum_const,nsmul_eq_mul]

theorem gauss_bound {S : Finset ℕ} (hS : ∀ r ∈ S, r < Q ∧ r.Coprime Q)
    {q : ℕ} (_hq : 1 ≤ q) (hs : S.card ≤ q) (a : ℤ)
    (F : DirichletCharacter ℂ Q → ℂ)
    {T : ℝ} (hT : 0 ≤ T) (h : ∀ χ, Real.sqrt q * ‖F χ‖ ≤ T) :
    ‖(1 / (Q.totient : ℂ)) * ∑ χ, gauss S a χ * F χ‖ ≤ T := by
  have hp : 0 < (Q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos _))
  have hsq : (S.card:ℝ) * ∑ χ, ‖F χ‖ ^ 2 ≤ Q.totient * T ^ 2 := by
    rw [mul_sum]
    calc
      _ ≤ ∑ _χ : DirichletCharacter ℂ Q, T ^ 2 := by
        apply sum_le_sum
        intro χ _
        have hh := pow_le_pow_left₀ (by positivity) (h χ) 2
        rw [mul_pow, Real.sq_sqrt (by positivity)] at hh
        exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hs : (S.card:ℝ) ≤ q)
          (sq_nonneg _)).trans hh
      _ = _ := by
        rw [sum_const, card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
          DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ Q]
  rw [norm_mul, norm_div, norm_one, Complex.norm_natCast, one_div, inv_mul_le_iff₀ hp]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul]
  apply le_of_sq_le_sq _ (by positivity)
  refine (sum_mul_sq_le_sq_mul_sq _ (fun χ => ‖gauss S a χ‖) (fun χ => ‖F χ‖)).trans ?_
  rw [gauss_energy hS, mul_pow]
  nlinarith only [mul_le_mul_of_nonneg_left hsq hp.le]

end PCDist
