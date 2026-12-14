import Mathlib
import Conjectures.Goldbach.BwSphereMeanSquare.Hyper.Fourth
import Conjectures.Goldbach.BwSphereMeanSquare.Hyper.Cover

namespace SpHG
open Finset SpBW
open scoped Classical
noncomputable section

lemma product_sum (b : ℕ) (u : ℕ → ℤ) (x : ℝ) (A : Finset ℕ) :
    e (((∑ j ∈ A, u j * (b:ℤ)^j : ℤ):ℝ)*x) = ∏ j ∈ A, phases b u x j := by
  induction A using Finset.induction_on with
  | empty => simp [e]
  | @insert i A hi ih =>
    rw [sum_insert hi,Int.cast_add,add_mul,e_add,ih,prod_insert hi]
    rfl

lemma center_norm (n : ℕ) (z : ℕ → ℂ) :
    ‖center n z‖ = ‖∑ j ∈ Icc 1 n, z j‖ / (n:ℝ) := by
  rw [center,norm_mul,norm_inv,Complex.norm_natCast,div_eq_inv_mul]

lemma decay_explicit (n t : ℕ) (hn : 1 ≤ n) (ht : t ≤ n) (z : ℕ → ℂ)
    (hz : ∀ i, ‖z i‖ = 1) (C : ℝ) (hc : 1 ≤ C) :
    ‖sym z (Icc 1 n) t‖ ≤ (Nat.choose n t:ℝ) * (C * Real.exp (-(1/32768:ℝ) *
      ((min t (n-t):ℕ):ℝ) * (1 - ‖center n z‖))) := by
  have he : (Icc 1 n).card = n := by rw [Nat.card_Icc];omega
  have hh := decay (Icc 1 n) z hz t (by omega) (by omega)
  rw [he] at hh
  have hw : ‖center n z‖ ≤ 1 := by
    rw [center_norm,div_le_iff₀ (by positivity : 0 < (n:ℝ)),one_mul]
    simpa only [hz,sum_const,nsmul_eq_mul,mul_one,he] using norm_sum_le (Icc 1 n) z
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine le_trans ?_ (le_mul_of_one_le_left (Real.exp_pos _).le hc)
  rw [Real.exp_le_exp,← center_norm]
  simp only [Nat.cast_min,Nat.cast_sub ht]
  have h1 : 0 ≤ min (t:ℝ) ((n:ℝ)-t) :=
    le_min (by positivity) (sub_nonneg.mpr (by exact_mod_cast ht))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) h1)
    (sub_nonneg.mpr hw)

end
end SpHG

theorem SpTarget.Hyper : (by
  classical
  exact ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ b : ℕ, 2 ≤ b → ∃ C_b C_b' : ℝ, 0 < C_b ∧ 0 < C_b' ∧
    let e : ℝ → ℂ := fun x => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
    ∀ (n t : ℕ) (u : ℕ → ℤ), 1 ≤ n → t ≤ n →
      (∀ j ∈ Finset.Icc 1 n, 1 ≤ (u j).natAbs ∧ (u j).natAbs ≤ b - 1) →
      let a : ℕ → ℤ := fun j => u j * (b : ℤ) ^ j
      let W : ℝ → ℂ := fun α => ((n : ℂ)⁻¹) * ∑ j ∈ Finset.Icc 1 n, e ((a j : ℝ) * α)
      let Phi : ℝ → ℂ := fun α => ((Nat.choose n t : ℂ)⁻¹) *
        ∑ A ∈ (Finset.Icc 1 n).powersetCard t, e (((∑ j ∈ A, a j : ℤ) : ℝ) * α)
      let r : ℕ := min t (n - t)
      (∀ α : ℝ, ‖Phi α‖ ≤ C * Real.exp (-c * (r : ℝ) * (1 - ‖W α‖))) ∧
      (4 ≤ r → ∀ α : ℝ, ‖Phi α‖ ≤ C * (‖W α‖ ^ 4 + ((n : ℝ) ^ 2)⁻¹) * Real.exp (-c * (r : ℝ) * (1 - ‖W α‖))) ∧
      (∀ v : ℝ, 0 < v → v < 1 / 2 →
        MeasureTheory.volume.real {α : ℝ | α ∈ Set.Icc (0 : ℝ) 1 ∧ 1 - v < ‖W α‖} ≤
          C_b * (b : ℝ) ^ (-(n : ℤ)) * Real.exp (C_b' * (n : ℝ) * v * Real.log (2 / v)))) := by
  classical
  obtain ⟨C,hC,hstrong⟩ := SpHG.strong
  refine ⟨C,1/32768,by linarith,by norm_num,?_⟩
  intro b hb
  refine ⟨2*(2*(SpHG.space b:ℝ)+1)*b,6*((SpHG.space b:ℝ)+1),by positivity,by positivity,?_⟩
  intro e n t u hn ht hu a W Phi r
  have hc : 0 < (Nat.choose n t:ℝ) := by exact_mod_cast Nat.choose_pos ht
  have he : (Finset.Icc 1 n).card = n := by rw [Nat.card_Icc];omega
  have hp (x : ℝ) : ‖Phi x‖ = (Nat.choose n t:ℝ)⁻¹ *
      ‖SpBW.sym (SpHG.phases b u x) (Finset.Icc 1 n) t‖ := by
    dsimp only [Phi,a,e]
    rw [norm_mul,norm_inv,Complex.norm_natCast]
    congr 2
    exact Finset.sum_congr rfl (fun A _ => SpHG.product_sum b u x A)
  have hw (x : ℝ) : W x = SpHG.center n (SpHG.phases b u x) := rfl
  have hz (x : ℝ) (i : ℕ) : ‖SpHG.phases b u x i‖ = 1 := SpBW.e_norm _
  refine ⟨?_,?_,?_⟩
  · intro x
    rw [hp,hw, inv_mul_le_iff₀ hc]
    exact SpHG.decay_explicit n t hn ht _ (hz x) C hC
  · intro hr x
    have h := hstrong (Finset.Icc 1 n) _ (hz x) t (by omega) (by rw [he]; exact hr)
    rw [he] at h
    rw [hp, hw, SpHG.center_norm, inv_mul_le_iff₀ hc]
    simpa only [r,Nat.cast_min,Nat.cast_sub ht] using h
  · intro v hv hv'
    exact SpHG.volume_bound b n u hb hn hu v hv hv'
