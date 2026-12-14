import Mathlib

namespace OddPairSuppression
open Complex
noncomputable section

def wave (t : ℝ) := Complex.exp (((2*Real.pi*t:ℝ):ℂ)*Complex.I)

-- The inverse of twice the gap produces an odd number of half turns
-- plus exactly π/d. No primality assumption on the endpoints is needed.
lemma inverse_gap {d m : ℕ} (hd : 3 ≤ d) (ho : Odd d) (hc : d.Coprime m) :
    ∃ a ∈ Finset.Ico 1 d, a.Coprime d ∧ ∃ k : ℕ,
      2*m*a = 1 + d*(2*k+1) := by
  obtain ⟨a,ha,hr⟩ := Nat.exists_mul_mod_eq_one_of_coprime
    ((Nat.coprime_two_left.mpr ho).mul_left hc.symm) (by omega)
  have hn : a ≠ 0 := by
    rintro rfl
    simp at hr
  have hcop : a.Coprime d := by
    apply Nat.coprime_of_mul_modEq_one (2*m)
    rw [mul_comm]
    exact hr.trans (Nat.mod_eq_of_lt (by omega : 1 < d)).symm
  let j := 2*m*a/d
  have he : 1 + d*j = 2*m*a := by
    simpa only [j,hr] using Nat.mod_add_div (2*m*a) d
  have hj : Odd j := by
    by_contra h
    obtain ⟨u,hu⟩ := Nat.not_odd_iff_even.mp h
    rw [hu,mul_add,mul_assoc] at he
    omega
  obtain ⟨k,hk⟩ := hj
  exact ⟨a,Finset.mem_Ico.mpr ⟨by omega,ha⟩,hcop,k,by rw [← hk,he]⟩

lemma chord {x : ℝ} (hx : 0 < x) (hlt : x < Real.pi) :
    0 < ‖Complex.exp (I*x) - 1‖ ∧ ‖Complex.exp (I*x) - 1‖ ≤ x := by
  have hs := Real.sin_pos_of_pos_of_lt_pi (show 0 < x/2 by linarith) (by linarith)
  rw [Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,abs_of_pos (by positivity)]
  exact ⟨by positivity,by linarith [Real.sin_le (show 0 ≤ x/2 by linarith)]⟩

lemma pair_norm (u x : ℝ) (k : ℕ) :
    ‖wave u + wave (u + ((2*k+1:ℝ)*Real.pi+x)/(2*Real.pi))‖ =
      ‖Complex.exp (I*x) - 1‖ := by
  have h : 2*Real.pi*(u + ((2*k+1:ℝ)*Real.pi+x)/(2*Real.pi)) =
      2*Real.pi*u + ((k:ℝ)*(2*Real.pi) + Real.pi + x) := by
    field_simp
  unfold wave
  rw [h]
  push_cast
  rw [add_mul,Complex.exp_add,← mul_one_add]
  rw [norm_mul,← Complex.ofReal_ofNat (n := 2),← Complex.ofReal_mul,← Complex.ofReal_mul,
      norm_exp_ofReal_mul_I,one_mul]
  push_cast
  rw [add_mul,add_mul,mul_assoc (k:ℂ),Complex.exp_add,Complex.exp_add,
    Complex.exp_nat_mul,Complex.exp_two_pi_mul_I,one_pow,one_mul,Complex.exp_pi_mul_I,
    neg_one_mul,mul_comm (x:ℂ),← sub_eq_add_neg,norm_sub_rev]

lemma ordered {p q d : ℕ} (hpq : p ≤ q) (hd : 3 ≤ d) (ho : Odd d)
    (hc : d.Coprime (Nat.dist p q)) :
    ∃ a ∈ Finset.Ico 1 d, a.Coprime d ∧
      0 < ‖wave ((a:ℝ)*p/d) + wave ((a:ℝ)*q/d)‖ ∧
      ‖wave ((a:ℝ)*p/d) + wave ((a:ℝ)*q/d)‖ ≤ Real.pi/d := by
  rw [Nat.dist_eq_sub_of_le hpq] at hc
  obtain ⟨a,ha,had,k,hk⟩ := inverse_gap hd ho hc
  have eq : 2*((q:ℝ)-p)*a = 1 + (d:ℝ)*(2*k+1) := by
    rw [← Nat.cast_sub hpq]
    exact_mod_cast hk
  have hd' : (1:ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hu : (a:ℝ)*q/d = (a:ℝ)*p/d + ((2*k+1:ℝ)*Real.pi+Real.pi/d)/(2*Real.pi) := by
    field_simp
    linear_combination eq
  refine ⟨a,ha,had,?_⟩
  rw [hu,pair_norm]
  exact chord (by positivity) (div_lt_self Real.pi_pos hd')

end
end OddPairSuppression

theorem Conjectures.Goldbach.RedOddDenominatorPairSuppression : (by
  classical
  exact
    let e := fun t : ℝ => Complex.exp (((2*Real.pi*t:ℝ):ℂ)*Complex.I)
    ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → p ≠ q →
      ∀ d : ℕ, 3 ≤ d → Odd d → Nat.Coprime d (Nat.dist p q) →
        ∃ a ∈ Finset.Ico 1 d, Nat.Coprime a d ∧
          let Z := e ((a:ℝ)*p/d) + e ((a:ℝ)*q/d)
          0 < ‖Z‖ ∧ ‖Z‖ ≤ Real.pi / d) := by
  intro e p q _ _ _ d hd ho hc
  rcases le_total p q with h|h
  · exact OddPairSuppression.ordered h hd ho hc
  · rw [Nat.dist_comm] at hc
    obtain ⟨a,ha,had,he⟩ := OddPairSuppression.ordered h hd ho hc
    refine ⟨a,ha,had,?_⟩
    dsimp only
    rw [add_comm]
    exact he
