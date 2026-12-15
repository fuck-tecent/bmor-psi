import Conjectures.Goldbach.Ogp01Maass.CuspGradient

noncomputable section
namespace MaassReduction.Harcos
open Finset DeltaShift

def fourierMass (S : Finset ℕ) (W : ℕ → ℝ) (d b : ℕ) : ℂ :=
  ∑ n ∈ S, (W n:ℂ) * phase d ((n:ℤ)*b)

lemma reduce_mass (S : Finset ℕ) (W : ℕ → ℝ) {d b g : ℕ} (hg : 0 < g)
    (hd : g ∣ d) (hb : g ∣ b) :
    fourierMass S W d b = fourierMass S W (d/g) (b/g) := by
  apply sum_congr rfl
  intro n _
  suffices ((n:ℂ)*b)/d = ((n:ℂ)*↑(b/g : ℕ))/↑(d/g : ℕ) by
    simp only [phase,Int.cast_mul,Int.cast_natCast,this]
  symm
  rw [← mul_div_mul_right _ _ (show (g:ℂ) ≠ 0 by exact_mod_cast hg.ne'),mul_assoc,
    ← Nat.cast_mul (b/g) g, ← Nat.cast_mul (d/g) g,Nat.div_mul_cancel hb,Nat.div_mul_cancel hd]

lemma class_eq (S : Finset ℕ) (W : ℕ → ℝ) {d : ℕ} (hd : 0 < d) (u : (ZMod d)ˣ) :
    (d:ℂ) * ↑(∑ n ∈ S.filter (fun n : ℕ => (n:ZMod d) = u.val), W n) =
    ∑ m ∈ range d, phase d (-(m:ℤ)) * fourierMass S W d (m*(u⁻¹).val.val) := by
  let : NeZero d := ⟨hd.ne'⟩
  simp only [fourierMass,mul_sum]
  rw [sum_comm,sum_filter,Complex.ofReal_sum,mul_sum]
  refine sum_congr rfl fun n _ => ?_
  let v : ℤ := (n:ℤ)*(u⁻¹).val.val-1
  have he : (d:ℤ) ∣ v ↔ (n:ZMod d) = u.val := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [v,Int.cast_sub,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val,Int.cast_one,
      sub_eq_zero]
    constructor
    · intro h
      calc
        _ = (n:ZMod d) * (u⁻¹).val * u.val := by rw [mul_assoc,Units.inv_mul, mul_one]
        _ = _ := by rw [h,one_mul]
    · intro h
      rw [h,Units.mul_inv]
  have he' (m : ℕ) :
      phase d (-(m:ℤ)) * ((W n:ℂ) * phase d ((n:ℤ)*(↑(m*(u⁻¹).val.val:ℕ):ℤ))) =
      (W n:ℂ) * phase d (v*m) := by
    rw [mul_left_comm,← phase_add]
    unfold v
    push_cast
    ring_nf
  simp_rw [he']
  rw [← mul_sum,orthogonality hd]
  simp only [he]
  split <;> simp [mul_comm]

theorem classes_of_fourier (S : Finset ℕ) (W : ℕ → ℝ) {d N : ℕ} {E : ℝ}
    (hd : 0 < d) (hc : d.Coprime N)
    (h : ∀ r : ℕ, 0 < r → r.Coprime N → r ≤ d → ∀ b c : ℕ, b.Coprime r → c.Coprime r →
      ‖fourierMass S W r b - fourierMass S W r c‖ ≤ E) (u v : (ZMod d)ˣ) :
    |(∑ n ∈ S.filter (fun n : ℕ => (n:ZMod d) = u.val), W n) -
     (∑ n ∈ S.filter (fun n : ℕ => (n:ZMod d) = v.val), W n)| ≤ E := by
  apply (mul_le_mul_iff_right₀ (show (0:ℝ) < d by positivity)).mp
  rw [← Real.norm_eq_abs,← Complex.norm_real,← Complex.norm_natCast d,← norm_mul,
    Complex.ofReal_sub,mul_sub,class_eq S W hd,class_eq S W hd,← sum_sub_distrib,
    Complex.norm_natCast]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ E ?_).trans_eq (by
    rw [card_range,nsmul_eq_mul]))
  intro m _
  rw [← mul_sub,norm_mul,phase_norm,one_mul]
  let g := m.gcd d
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hd
  have hdg : g ∣ d := Nat.gcd_dvd_right _ _
  have H (w : (ZMod d)ˣ) : g ∣ m*(w⁻¹).val.val ∧
      (m*(w⁻¹).val.val / g).Coprime (d/g) := by
    have he : (m*(w⁻¹).val.val).gcd d = g :=
      (ZMod.val_coe_unit_coprime (w⁻¹)).gcd_mul_right_cancel m
    rw [← he]
    exact ⟨Nat.gcd_dvd_left _ _, Nat.coprime_div_gcd_div_gcd (he.symm ▸ hg)⟩
  rw [reduce_mass S W hg hdg (H u).1,reduce_mass S W hg hdg (H v).1]
  exact h _ (Nat.div_pos (Nat.le_of_dvd hd hdg) hg)
    (hc.coprime_dvd_left (Nat.div_dvd_of_dvd hdg)) (Nat.div_le_self _ _) _ _ (H u).2 (H v).2

end MaassReduction.Harcos
end
