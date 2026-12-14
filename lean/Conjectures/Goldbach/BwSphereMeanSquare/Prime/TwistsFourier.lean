import Conjectures.Goldbach.BwSphereMeanSquare.Prime.Block

namespace SpBWA
namespace Freq
open SpBW Finset MeasureTheory
open scoped ComplexConjugate
noncomputable section

lemma ortho (d : ℤ) :
    (∫ x in Set.Icc (0:ℝ) 1, e ((d:ℝ)*x)) = if d = 0 then 1 else 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  by_cases hd : d = 0
  · simp [hd,e]
  let z : ℂ := ((2 * Real.pi * d : ℝ) : ℂ) * Complex.I
  have hz : z ≠ 0 := by
    have h : (d : ℝ) ≠ 0 := by exact_mod_cast hd
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) Complex.I_ne_zero
  have he : Complex.exp z = 1 := e_int d
  have hs (x : ℝ) : e ((d:ℝ)*x) = Complex.exp (z * (x:ℂ)) := by
    unfold e z
    push_cast
    congr 1
    ring
  simp_rw [hs]
  rw [integral_exp_mul_complex hz]
  simp [hd,he]

def corr (I : Finset ℕ) (v : ℕ → ℝ) (d : ℤ) : ℝ :=
  ∑ m ∈ I, ∑ n ∈ I, if (m:ℤ) - n = d then v m * v n else 0

def integrand (I : Finset ℕ) (v : ℕ → ℝ) (d : ℤ) (y x : ℝ) : ℂ :=
  ((‖∑ m ∈ I, (v m : ℂ) * e (m * (x-y))‖ ^ 2 : ℝ):ℂ) * e (-(d:ℝ) * x)

lemma cont (I : Finset ℕ) (v : ℕ → ℝ) (d : ℤ) (y : ℝ) :
    Continuous (integrand I v d y) := by
  unfold integrand e
  fun_prop

def pair (v : ℕ → ℝ) (d : ℤ) (y : ℝ) (m n : ℕ) (x : ℝ) :=
  ((v m * v n : ℝ):ℂ) * e (-(((m:ℤ)-n:ℤ):ℝ)*y) * e (((((m:ℤ)-n-d):ℤ):ℝ)*x)

lemma pair_expand (I : Finset ℕ) (v : ℕ → ℝ) (d : ℤ) (y x : ℝ) :
    integrand I v d y x = ∑ m ∈ I, ∑ n ∈ I, pair v d y m n x := by
  have hc (u : ℝ) : conj (e u) = e (-u) := by simp [e,← Complex.exp_conj, map_ofNat]
  rw [integrand, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, sum_mul_sum]
  simp only [sum_mul, map_mul, Complex.conj_ofReal, hc]
  refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
  unfold pair
  push_cast
  have he : (m:ℝ)*(x-y) + -(n*(x-y)) + -(d:ℝ)*x =
      -((m:ℝ)-n)*y + ((m:ℝ)-n-d)*x := by ring
  have h := congrArg e he
  simp only [e_add] at h
  linear_combination (v m:ℂ) * (v n:ℂ) * h

lemma integral_corr (I : Finset ℕ) (v : ℕ → ℝ) (d : ℤ) (y : ℝ) :
    (∫ x in Set.Icc (0:ℝ) 1, integrand I v d y x) = (corr I v d : ℂ) * e (-(d:ℝ)*y) := by
  have hp (m n : ℕ) : Continuous (pair v d y m n) := by unfold pair e; fun_prop
  have hs (m : ℕ) : Continuous (fun x => ∑ n ∈ I, pair v d y m n x) :=
    continuous_finsetSum _ fun n _ => hp m n
  simp_rw [pair_expand]
  rw [integral_finsetSum I (fun m _ => (hs m).integrableOn_Icc),corr,Complex.ofReal_sum,sum_mul]
  refine sum_congr rfl fun m _ => ?_
  rw [integral_finsetSum I (fun n _ => (hp m n).integrableOn_Icc),Complex.ofReal_sum,sum_mul]
  refine sum_congr rfl fun n _ => ?_
  unfold pair
  rw [integral_const_mul, ortho]
  simp only [sub_eq_zero]
  by_cases he : (m:ℤ)-n = d <;> simp [he]

def band (I : Finset ℕ) (d : ℤ) (q : ℕ) (x : ℝ) : ℂ :=
  ((c q ^ 2 : ℝ):ℂ) * ∑ a ∈ R q, integrand I (fun _ => 1) d ((a:ℝ)/q) x

lemma cont_band (I : Finset ℕ) (d : ℤ) (q : ℕ) : Continuous (band I d q) :=
  continuous_const.mul (continuous_finsetSum _ fun _ _ => cont ..)

lemma integral_band (I : Finset ℕ) (d : ℤ) (q : ℕ) :
    (∫ x in Set.Icc (0:ℝ) 1, band I d q x) =
    (corr I (fun _ => 1) d:ℂ) * (((c q ^ 2 : ℝ):ℂ) * ∑ a ∈ R q, e (-(d:ℝ)*((a:ℝ)/q))) := by
  unfold band
  rw [integral_const_mul, integral_finsetSum (R q) (fun a _ =>
    (cont I (fun _ => 1) d ((a:ℝ)/q)).integrableOn_Icc)]
  simp_rw [integral_corr, ← mul_sum]
  ring

lemma expand_A (I : Finset ℕ) (d : ℤ) (H x : ℝ) :
    (A H I x : ℂ) * e (-(d:ℝ)*x) = (H:ℂ)⁻¹ * (integrand I w d 0 x +
      ∑ q ∈ Icc 1 (Q H), band I d q x) := by
  simp only [A, Block.primeExpand, V, band, integrand, sub_zero, Complex.ofReal_one,
    one_mul, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_inv, Complex.ofReal_sum]
  rw [mul_assoc, add_mul, sum_mul]
  congr 2
  apply sum_congr rfl
  intro q _
  rw [mul_assoc, sum_mul]

lemma integral_A (I : Finset ℕ) (d : ℤ) (H : ℝ) :
    (∫ x in Set.Icc (0:ℝ) 1, (A H I x : ℂ) * e (-(d:ℝ)*x)) =
      (H:ℂ)⁻¹ * ((corr I w d:ℂ) + (corr I (fun _ => 1) d:ℂ) *
        ∑ q ∈ Icc 1 (Q H), ((c q ^ 2 : ℝ):ℂ) * ∑ a ∈ R q, e (-(d:ℝ)*((a:ℝ)/q))) := by
  have hs : Continuous (fun x => ∑ q ∈ Icc 1 (Q H), band I d q x) :=
    continuous_finsetSum _ fun _ _ => cont_band ..
  simp_rw [expand_A]
  rw [integral_const_mul, integral_add (cont I w d 0).integrableOn_Icc hs.integrableOn_Icc,
    integral_corr, mul_zero, show e 0 = 1 by simp [e], mul_one,
    integral_finsetSum _ (fun q _ => (cont_band I d q).integrableOn_Icc)]
  simp_rw [integral_band, ← mul_sum]

lemma corr_nonneg (I : Finset ℕ) (v : ℕ → ℝ) (hv : ∀ m, 0 ≤ v m) (d : ℤ) :
    0 ≤ corr I v d := by
  apply sum_nonneg
  intro m _
  apply sum_nonneg
  intro n _
  split
  · exact mul_nonneg (hv _) (hv _)
  · exact le_rfl

lemma count_le (I : Finset ℕ) (d : ℤ) : corr I (fun _ => 1) d ≤ I.card := by
  unfold corr
  apply le_trans _ (show (∑ _m ∈ I, (1:ℝ)) ≤ I.card by simp)
  apply sum_le_sum
  intro m _
  by_cases h : ∃ n ∈ I, (m:ℤ)-n = d
  · obtain ⟨n,hn,he⟩ := h
    rw [sum_eq_single n]
    · simp [he]
    · intro j hj hjn
      exact ite_eq_right (by omega)
    · exact fun h => False.elim (h hn)
  · rw [sum_eq_zero (fun n hn => ite_eq_right (fun he => h ⟨n,hn,he⟩))]
    norm_num

lemma weight_nonneg (m : ℕ) : 0 ≤ w m := by
  unfold w
  split
  next hp => exact Real.log_nonneg (by exact_mod_cast hp.one_le)
  next => exact le_rfl

lemma final_bound {C H L Y : ℝ} {I : Finset ℕ} {d : ℤ}
    (hc : 4 ≤ C) (hh : 0 < H) (hI : (I.card : ℝ) ≤ C * H)
    (hw : corr I w d ≤ H * L * Y)
    (hr : ‖∑ q ∈ Icc 1 (Q H), ((c q ^ 2 : ℝ):ℂ) * ∑ a ∈ R q, e (-(d:ℝ)*((a:ℝ)/q))‖ ≤ L * Y) :
    ‖∫ x in Set.Icc (0:ℝ) 1, (A H I x : ℂ) * e (-(d:ℝ)*x)‖ ≤ ((1+C)*L) * Y := by
  have hc' : 0 < C := by linarith
  rw [integral_A, norm_mul, norm_inv, Complex.norm_of_nonneg hh.le, inv_mul_le_iff₀ hh]
  apply (norm_add_le ..).trans
  rw [Complex.norm_of_nonneg (corr_nonneg _ _ weight_nonneg _), norm_mul,
    Complex.norm_of_nonneg (corr_nonneg I (fun _ => 1) (by intro; norm_num) d)]
  apply (add_le_add hw (mul_le_mul ((count_le I d).trans hI) hr (norm_nonneg _) (by positivity))).trans_eq
  ring

end
end Freq
open Finset SpBW
theorem energyOfBounds (C : ℝ) (hc : 4 ≤ C)
    (energyBounds : ∃ L X₀ : ℝ, 0 < L ∧ 16 ≤ X₀ ∧ ∀ X H : ℝ, X₀ ≤ X → Real.sqrt X ≤ H → H ≤ C * X → ∀ I : Finset ℕ, OK C X H I → ∀ d : ℤ,
       (∑ m ∈ I, ∑ n ∈ I, if (m:ℤ) - n = d then w m * w n else 0) ≤ H * L * (if d = 0 then Real.log X else D d) ∧
       ‖∑ q ∈ Icc 1 (Q H), ((c q ^ 2 : ℝ):ℂ) * ∑ a ∈ R q, e (-(d:ℝ) * ((a:ℝ)/q))‖ ≤ L * (if d = 0 then Real.log X else D d)) :
  ∃ L X₀ : ℝ, 0 < L ∧ 16 ≤ X₀ ∧ ∀ X H : ℝ, X₀ ≤ X → Real.sqrt X ≤ H → H ≤ C * X →
    ∀ I : Finset ℕ, OK C X H I → ∀ d : ℤ,
      ‖MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))
          (fun x => (A H I x : ℂ) * e (-(d : ℝ) * x))‖ ≤ L * (if d = 0 then Real.log X else D d) := by
  obtain ⟨L,X₀,hL,hX₀,h⟩ := energyBounds
  have hc' : 0 < C := by linarith
  refine ⟨(1+C)*L,X₀,by positivity,hX₀,?_⟩
  intro X H hx hs hb I hi d
  have hh : 0 < H := (Real.sqrt_pos.mpr (by linarith : 0 < X)).trans_le hs
  obtain ⟨hw,hr⟩ := h X H hx hs hb I hi d
  obtain ⟨_,_,_,_,_,_,hi⟩ := hi
  exact Freq.final_bound hc hh hi hw hr

end SpBWA
