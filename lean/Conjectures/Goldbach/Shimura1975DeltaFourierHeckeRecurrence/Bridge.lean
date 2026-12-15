import Conjectures.Goldbach.Shimura1975DeltaFourierHeckeRecurrence.Series
import Conjectures.Goldbach.Mordell1917RamanujanTauMultiplicativity

namespace DeltaSquare1975
open MordellReduction

theorem coeff_eq (n : ℕ) (hn : 0 < n) : (tau n : ℂ) = MordellHecke.a n := by
  rw [tau_eq_frozen n hn]
  exact GoldbachMomentShadow.frozenTauFourier n

theorem expansion (z : ℂ) (h : 0 < z.im) :
    HasSum (fun n : ℕ => (tau (n+1) : ℂ) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((n : ℂ)+1) * z))
        (ModularForm.discriminant ⟨z,h⟩) := by
  have H := (hasSum_nat_add_iff' 1).mpr (MordellHecke.atD z h)
  have hz : MordellHecke.a 0 = 0 := by
    unfold MordellHecke.a
    rw [← GoldbachMomentShadow.frozenTauFourier]
    simp
  rw [Finset.sum_range_one,hz,zero_mul,sub_zero,MordellHecke.D,
    UpperHalfPlane.ofComplex_apply_of_im_pos h] at H
  apply H.congr_fun
  intro n
  rw [coeff_eq _ (Nat.succ_pos n),Function.Periodic.qParam,Complex.ofReal_one,div_one,← Complex.exp_nat_mul]
  push_cast
  congr 2
  ring

theorem rec_p (p : ℕ) (hp : p.Prime) (n : ℕ) :
    tau (p^(n+2)) = tau p * tau (p^(n+1)) - (p:ℤ)^11 * tau (p^n) := by
  let : NeZero p := ⟨hp.ne_zero⟩
  have he := MordellHecke.fourierRecurrence hp (p^(n+1))
  rw [if_pos (dvd_pow_self p (Nat.succ_ne_zero n))] at he
  rw [← pow_succ' p (n+1), show p^(n+1)/p=p^n by
    rw [pow_succ',Nat.mul_div_cancel_left _ hp.pos],
    ← coeff_eq _ (pow_pos hp.pos _),← coeff_eq _ hp.pos,← coeff_eq _ (pow_pos hp.pos _),
    ← coeff_eq _ (pow_pos hp.pos _)] at he
  rw [eq_sub_iff_add_eq]
  exact_mod_cast he

theorem initial : tau 1 = 1 := by
  apply Int.cast_injective (α := ℂ)
  rw [coeff_eq 1 one_pos, Int.cast_one]
  exact ModularForm.discriminant_qExpansion_coeff_one

theorem assemble (del : ∀ p : ℕ, p.Prime → (tau p)^2 ≤ 4*(p:ℤ)^11) : (by
  classical
  exact
    (∀ z : ℂ, ∀ h : 0 < z.im,
      HasSum (fun n : ℕ => (tau (n+1) : ℂ) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((n : ℂ)+1) * z))
        (ModularForm.discriminant ⟨z,h⟩)) ∧
    (∀ p : ℕ, Nat.Prime p →
      (∀ r : ℕ, tau (p^(r+2)) = tau p * tau (p^(r+1)) - (p : ℤ)^11 * tau (p^r)) ∧
      (∀ r : ℕ, tau (p^r)^2 ≤ ((r : ℤ)+1)^2 * (p : ℤ)^(11*r)) ∧
      ∀ u : ℂ, ‖u‖ < 1 →
        HasSum (fun r : ℕ => (tau (p^r) : ℂ)^2 / (p : ℂ)^(11*r) * u^r)
          ((1+u) / ((1-u) * (1 - ((tau p : ℂ)^2 / (p : ℂ)^11 - 2)*u + u^2))))) := by
  refine ⟨expansion, fun p hp => ⟨rec_p p hp, ?_, ?_⟩⟩
  · intro n
    have h0 : tau (p^0) = 1 := by rw [pow_zero,initial]
    have hh := bound (fun k => tau (p^k)) ((p:ℤ)^11) h0
      (by simpa only [pow_one] using rec_p p hp) (by have := hp.pos; positivity)
      (by simpa only [pow_one] using del p hp) n
    rwa [← pow_mul] at hh
  · intro u hu
    have h0 : tau (p^0) = 1 := by rw [pow_zero,initial]
    have H : ∀ n : ℕ, tau (p^(n+2)) = tau (p^1) * tau (p^(n+1)) -
        (p:ℤ)^11 * tau (p^n) := by simpa only [pow_one] using rec_p p hp
    have hP : 0 < (p:ℤ)^11 := by have := hp.pos; positivity
    have ht : tau (p^1)^2 ≤ 4*(p:ℤ)^11 := by simpa only [pow_one] using del p hp
    let b (n : ℕ) := (tau (p^n) : ℂ)^2/(p:ℂ)^(11*n)
    have hb : ∀ n : ℕ, ‖b n‖ ≤ ((n:ℝ)+1)^2 := by
      intro n
      simp only [b, norm_div,norm_pow,Complex.norm_natCast,Complex.norm_intCast,sq_abs]
      apply (div_le_iff₀ (by have := hp.pos; positivity)).mpr
      have hh := bound (fun k => tau (p^k)) ((p:ℤ)^11) h0 H hP ht n
      rw [← pow_mul] at hh
      exact_mod_cast hh
    have hm : ∀ n, b (n+2) = (b 1-2)*b (n+1)-b n+2 := by
      intro n
      have h := normalized (fun k => tau (p^k)) ((p:ℤ)^11) h0 H hP n
      simpa only [b,pow_one,mul_one,Int.cast_pow,Int.cast_natCast,pow_mul] using h
    have f := sum_formula b (by simp [b,initial]) hm hb u hu
    simpa only [b,pow_one,mul_one] using f

end DeltaSquare1975
