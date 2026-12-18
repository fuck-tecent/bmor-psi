import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterSingleFactor
import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterFamily
import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.GaussianCount
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

namespace SelectionLeinster

open BigOperators LeinsterLattice

theorem sl_card_binary (d : ℕ) :
    Nat.card (Matrix.SpecialLinearGroup (Fin d) (ZMod 2)) =
      ∏ i : Fin d, (2^d - 2^(i : ℕ)) := by
  rw [Nat.card_congr (sl_f2_gl_equiv (ι := Fin d)).toEquiv]
  simpa only [Fintype.card_fin, ZMod.card] using Matrix.card_GL_field (𝔽 := ZMod 2) d

theorem sl_card_binary_bounds (d : ℕ) :
    (1/4 : ℝ)*2^(d*d) ≤ (Nat.card (Matrix.SpecialLinearGroup (Fin d) (ZMod 2)) : ℝ) ∧
      (Nat.card (Matrix.SpecialLinearGroup (Fin d) (ZMod 2)) : ℝ) ≤ (2:ℝ)^(d*d) := by
  rw [sl_card_binary, ordered_bases_normalized d d le_rfl]
  have hb := normalizedFalling_bounds d d le_rfl
  constructor
  · simpa [mul_comm] using mul_le_mul_of_nonneg_left hb.1
      (show 0 ≤ (2:ℝ)^(d*d) by positivity)
  · simpa only [mul_one] using mul_le_mul_of_nonneg_left hb.2
      (show 0 ≤ (2:ℝ)^(d*d) by positivity)

theorem finite_dual_binary_card (d : ℕ) :
    Nat.card (Module.Dual (ZMod 2) (Fin d → ZMod 2)) = 2^d := by
  letI : Finite (Module.Dual (ZMod 2) (Fin d → ZMod 2)) :=
    Finite.of_injective (fun f => (f : (Fin d → ZMod 2) → ZMod 2)) DFunLike.coe_injective
  letI : Fintype (Module.Dual (ZMod 2) (Fin d → ZMod 2)) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2),
    Subspace.dual_finrank_eq]
  simp

theorem paired_module_binary_card (d l : ℕ) :
    Nat.card (PairedModule (Fin d) (Fin l)) = 2^(2*d*l) := by
  change Nat.card ((Fin l → (Fin d → ZMod 2)) ×
    (Fin l → Module.Dual (ZMod 2) (Fin d → ZMod 2))) = _
  rw [Nat.card_prod, Nat.card_fun, Nat.card_fun,
    Nat.card_fun, finite_dual_binary_card]
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin, ZMod.card]
  rw [← pow_add, ← pow_mul]
  congr 1
  ring

theorem single_factor_card (d l : ℕ) :
    Nat.card (SingleFactor d l) =
      2^(2*d*l) * Nat.card (Matrix.SpecialLinearGroup (Fin d) (ZMod 2)) := by
  rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod]
  exact congrArg (fun a => a * Nat.card (Matrix.SpecialLinearGroup (Fin d) (ZMod 2)))
    (paired_module_binary_card d l)

theorem phi_binary_ge_dim (j d : ℕ) (hj : j ≤ d) :
    (phi j (2^d) : ℝ) ≤ 8*(2:ℝ)^(d*j) := by
  have he : (phi j (2^d) : ℝ) =
      ∑ i ∈ Finset.range (j+1), (Gaussian j i : ℝ)*(2:ℝ)^(d*i) := by
    simp only [phi,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_mul]
  have h (i : ℕ) (hi : i ∈ Finset.range (j+1)) :
      (Gaussian j i : ℝ)*(2:ℝ)^(d*i) ≤
        (4*(2:ℝ)^(d*j))*(1/2:ℝ)^(j-i) := by
    have hij : i ≤ j := by simpa using (Finset.mem_range.mp hi)
    have hp : i*(j-i)+d*i + (j-i) ≤ d*j := by
      by_cases hx : i = j
      · subst i; simp
      · have h1 : i+1 ≤ d := by omega
        have h' := Nat.mul_le_mul_right (j-i) h1
        rw [Nat.add_mul, one_mul] at h'
        have hD : d*j = d*i+d*(j-i) := by nth_rw 1 [← Nat.add_sub_of_le hij]; rw [Nat.mul_add]
        omega
    calc
      _ ≤ (4*(2:ℝ)^(i*(j-i)))*(2:ℝ)^(d*i) :=
        mul_le_mul_of_nonneg_right (Gaussian_bounds j i hij).2 (by positivity)
      _ = 4*(2:ℝ)^(i*(j-i)+d*i) := by rw [pow_add]; ring
      _ ≤ _ := by
        have hp' := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hp
        rw [one_div_pow, mul_one_div]
        apply (le_div_iff₀ (show (0:ℝ) < 2^(j-i) by positivity)).2
        rw [mul_assoc, ← pow_add]
        exact mul_le_mul_of_nonneg_left hp' (by norm_num)
  rw [he]
  calc
    _ ≤ ∑ i ∈ Finset.range (j+1), (4*(2:ℝ)^(d*j))*(1/2:ℝ)^(j-i) := Finset.sum_le_sum h
    _ = (4*(2:ℝ)^(d*j))*∑ i ∈ Finset.range (j+1), (1/2:ℝ)^i := by
      rw [← Finset.mul_sum]
      congr 1
      simpa using Finset.sum_range_reflect (fun i => (1/2:ℝ)^i) (j+1)
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left (half_geometric_sum (j+1))
        (show 0≤4*(2:ℝ)^(d*j) by positivity)
      nlinarith only [hh]

theorem single_factor_card_bounds (d l : ℕ) :
    (1/4 : ℝ)*2^(2*d*l+d*d) ≤ (Nat.card (SingleFactor d l) : ℝ) ∧
      (Nat.card (SingleFactor d l) : ℝ) ≤ (2:ℝ)^(2*d*l+d*d) := by
  rw [single_factor_card]
  push_cast
  rw [pow_add]
  have hd := sl_card_binary_bounds d
  constructor
  · rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hd.1 (by positivity)
  · exact mul_le_mul_of_nonneg_left hd.2 (by positivity)

theorem phi_square_relative (d l : ℕ) (hl : l ≤ d) :
    ((phi l (2^d) : ℝ)^2) / (Nat.card (SingleFactor d l) : ℝ) ≤
      256 / (2:ℝ)^(d*d) := by
  have hcard := (single_factor_card_bounds d l).1
  have hh := pow_le_pow_left₀ (show 0 ≤ (phi l (2^d) : ℝ) by positivity)
    (phi_binary_ge_dim l d hl) 2
  have he : (8*(2:ℝ)^(d*l))^2 = 64*(2:ℝ)^(2*d*l) := by
    rw [mul_pow, ← pow_mul]
    rw [show d*l*2 = 2*d*l by ring]
    norm_num
  rw [he] at hh
  rw [pow_add] at hcard
  have hp : (0:ℝ) < 2^(d*d) := by positivity
  have hcardp : (0:ℝ) < Nat.card (SingleFactor d l) := (by positivity : (0:ℝ)<(1/4:ℝ)*2^(2*d*l)*2^(d*d)) |>.trans_le
    (by simpa only [mul_assoc] using hcard)
  apply (div_le_div_iff₀ hcardp hp).2
  have h1 := mul_le_mul_of_nonneg_right hh hp.le
  have h2 := mul_le_mul_of_nonneg_left hcard (show (0:ℝ) ≤ 256 by norm_num)
  exact h1.trans (by nlinarith only [h2])

theorem phi_le_of_subdim {r l d : ℕ} (hr : r ≤ l) (hd : l ≤ d) :
    (phi r (2^d) : ℝ) ≤ 8*(2:ℝ)^(d*l) := by
  refine (phi_binary_ge_dim r d (hr.trans hd)).trans ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num)
    (Nat.mul_le_mul_left d hr)) (by norm_num)

end SelectionLeinster
