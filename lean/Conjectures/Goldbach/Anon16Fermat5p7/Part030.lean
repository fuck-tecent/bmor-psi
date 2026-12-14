import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Tactic

section
noncomputable section
namespace Fermat57.Dyadic
open Polynomial IntermediateField
local instance twop : Fact (Nat.Prime 2) := ⟨by decide⟩

variable {L : Type*} [NormedField L] [NormedAlgebra ℚ_[2] L] [Algebra.IsAlgebraic ℚ_[2] L]

theorem dyadic_gap {z : ℚ_[2]} (h : 1 < ‖z‖) : 2 ≤ ‖z‖ := by
  have hz := norm_pos_iff.mp (zero_lt_one.trans h)
  rw [Padic.norm_eq_zpow_neg_valuation hz, Nat.cast_ofNat] at h ⊢
  have hk : (0 : ℤ) < -z.valuation := by
    apply (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp
    simpa using h
  simpa using (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
    (by omega : (1 : ℤ) ≤ -z.valuation))

theorem gap {z : L} (hd : (minpoly ℚ_[2] z).natDegree ≤ 3)
    (h : 1 < ‖z‖) : 2 ≤ ‖z‖^3 := by
  have hn : 0 < (minpoly ℚ_[2] z).natDegree :=
    minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral z)
  have he : ‖z‖^(minpoly ℚ_[2] z).natDegree = ‖(minpoly ℚ_[2] z).coeff 0‖ := by
    rw [NormedAlgebra.norm_eq_spectralNorm ℚ_[2],
      spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow, one_div,
      Real.rpow_inv_natCast_pow (norm_nonneg _) hn.ne']
  refine le_trans ?_ (pow_le_pow_right₀ h.le hd)
  rw [he]
  exact dyadic_gap (he ▸ one_lt_pow₀ h hn.ne')

theorem gap_adjoin {x z : L} (hd : (minpoly ℚ_[2] x).natDegree ≤ 3)
    (hz : z ∈ ℚ_[2]⟮x⟯) (h : 1 < ‖z‖) : 2 ≤ ‖z‖^3 := by
  apply gap _ h
  let E := ℚ_[2]⟮x⟯
  let e : E →ₐ[ℚ_[2]] L := E.val
  have hi : IsIntegral ℚ_[2] x := Algebra.IsIntegral.isIntegral x
  let _ : FiniteDimensional ℚ_[2] E := IntermediateField.adjoin.finiteDimensional hi
  let a : E := ⟨z, hz⟩
  change (minpoly ℚ_[2] (e a)).natDegree ≤ 3
  rw [minpoly.algHom_eq e e.injective]
  refine (minpoly.natDegree_le a).trans ?_
  exact (IntermediateField.adjoin.finrank hi).trans_le hd

omit [Algebra.IsAlgebraic ℚ_[2] L] in
theorem norm_two : ‖(2:L)‖ = (1/2:ℝ) := by
  have h := norm_algebraMap L (2:ℚ_[2])
  have hp : ‖(2:ℚ_[2])‖ = (1/2:ℝ) := by
    simpa only [Nat.cast_ofNat,one_div] using Padic.norm_p (p:=2)
  simpa only [map_ofNat,hp,norm_one,mul_one] using h

omit [Algebra.IsAlgebraic ℚ_[2] L] in
theorem norm_five : ‖(5:L)‖ = 1 := by
  have h := norm_algebraMap L (5:ℚ_[2])
  have hp : ‖(5:ℚ_[2])‖ = 1 := by
    simpa only [Nat.cast_ofNat] using (Padic.norm_natCast_eq_one_iff (p:=2) (n:=5)).mpr (by decide)
  simpa only [map_ofNat,hp,norm_one,mul_one] using h

variable [IsUltrametricDist L]
omit [NormedAlgebra ℚ_[2] L] [Algebra.IsAlgebraic ℚ_[2] L] in
theorem dominant {u v : L} (h : ‖v‖ < ‖u‖) : ‖u + v‖ = ‖u‖ := by
  apply le_antisymm ((IsUltrametricDist.norm_add_le_max u v).trans (max_le le_rfl h.le))
  have hh := IsUltrametricDist.norm_add_le_max (u+v) (-v)
  rw [add_neg_cancel_right,norm_neg] at hh
  exact (le_max_iff.mp hh).resolve_right h.not_ge

theorem separation {x y : L} (hd : (minpoly ℚ_[2] x).natDegree ≤ 3)
    (hy : y ∈ ℚ_[2]⟮x⟯) (hx : 1 < ‖x‖) (he : y^2 = 4*x^7 + 5^9) :
    ‖y‖^2 = (1/4:ℝ)*‖x‖^7 ∧ ‖y/(2*x^3)‖^2 = ‖x‖ ∧
      2 ≤ ‖y/(2*x^3)‖^3 ∧ 4 ≤ ‖y‖^2 := by
  have hi := gap hd hx
  have hn : ‖(4:L)‖ = (1/4:ℝ) := by
    rw [show (4:L) = 2^2 by ring,norm_pow,norm_two]; norm_num
  have hpos : 0 < ‖x‖ := zero_lt_one.trans hx
  have hh : ‖(5:L)^9‖ < ‖(4:L)*x^7‖ := by
    rw [norm_pow,norm_five,one_pow,norm_mul,hn,norm_pow]
    have h4 : 4 ≤ ‖x‖^6 := by
      rw [show (6:ℕ) = 3*2 by decide, pow_mul]
      nlinarith
    rw [show (7:ℕ) = 6+1 by decide, pow_succ]
    nlinarith
  have hY : ‖y‖^2 = (1/4:ℝ) * ‖x‖^7 := by
    rw [← norm_pow, he, dominant hh, norm_mul, hn, norm_pow]
  have hs : ‖y/(2*x^3)‖^2 = ‖x‖ := by
    rw [norm_div,norm_mul,norm_pow,norm_two,div_pow,hY]
    field_simp
    ring
  have hs1 : 1 < ‖y/(2*x^3)‖ := by
    apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
    rw [hs, one_pow]
    exact hx
  have hm : y/(2*x^3) ∈ ℚ_[2]⟮x⟯ :=
    div_mem hy (mul_mem (show (2:L) ∈ ℚ_[2]⟮x⟯ by
      simpa only [map_ofNat] using (ℚ_[2]⟮x⟯).algebraMap_mem (2:ℚ_[2]))
      (pow_mem (IntermediateField.mem_adjoin_simple_self _ _) _))
  have h3 := gap_adjoin hd hm hs1
  refine ⟨hY, hs, h3, ?_⟩
  have hX : 4 ≤ ‖x‖^3 := by
    rw [← hs, ← pow_mul, Nat.mul_comm 2 3, pow_mul]
    nlinarith
  have h6 : 16 ≤ ‖x‖^6 := by
    rw [show (6:ℕ) = 3*2 by decide, pow_mul]
    nlinarith
  rw [hY, show (7:ℕ)=6+1 by decide, pow_succ]
  nlinarith

end Fermat57.Dyadic
end
end

section
noncomputable section
namespace Fermat57.Dyadic
open Polynomial IntermediateField
local instance twoc : Fact (Nat.Prime 2) := ⟨by decide⟩

variable {L : Type*} [NormedField L] [NormedAlgebra ℚ_[2] L]

theorem root_norm {r : L} (hr : 5*r^7 = 2) :
    r ≠ 0 ∧ ‖r‖^7 = 1/2 ∧ ‖r‖ < 1 := by
  have he := congrArg norm hr
  rw [norm_mul,norm_five,one_mul,norm_pow,norm_two] at he
  refine ⟨?_,he,lt_of_pow_lt_pow_left₀ 7 zero_le_one ?_⟩
  · intro h; rw [h,norm_zero] at he; norm_num at he
  · rw [he,one_pow]; norm_num

theorem root_dominates {r s : L} (hr : 5*r^7 = 2) (hs : 2 ≤ ‖s‖^3) :
    ‖(r*s)⁻¹‖ < 1 := by
  have hs1 : 1 < ‖s‖ := lt_of_pow_lt_pow_left₀ 3 (norm_nonneg _) (by rw [one_pow]; linarith)
  have hs6 : 4 ≤ ‖s‖^6 := by
    rw [show (6:ℕ) = 3*2 by decide,pow_mul]
    nlinarith
  have hs7 : 4 ≤ ‖s‖^7 := hs6.trans (pow_le_pow_right₀ hs1.le (by decide : 6 ≤ 7))
  have hlt : 1 < ‖r*s‖ := by
    apply lt_of_pow_lt_pow_left₀ 7 (norm_nonneg _)
    rw [one_pow,norm_mul,mul_pow,(root_norm hr).2.1]
    linarith
  rw [norm_inv]
  exact inv_lt_one_of_one_lt₀ hlt

variable [IsUltrametricDist L]
omit [NormedAlgebra ℚ_[2] L] in
theorem small_diff {u v : L} {b : ℝ} (hu : ‖u‖ ≤ b) (hv : ‖v‖ ≤ b) :
    ‖u - v‖ ≤ b := by
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hu (by rwa [norm_neg]))

omit [NormedAlgebra ℚ_[2] L] in
theorem modtwo_unit {u v : L} (hv : ‖v‖ = 1) (h : ‖u - v^2‖ ≤ 1/2) :
    ‖u‖ = 1 := by
  have hc : ‖u - v^2‖ < ‖v^2‖ := by rw [norm_pow,hv,one_pow]; linarith
  have hd := dominant hc
  rwa [show v^2+(u-v^2)=u by ring, norm_pow, hv, one_pow] at hd

variable [Algebra.IsAlgebraic ℚ_[2] L]

theorem nonintegral_congruence {x y r : L} (hr : 5*r^7 = 2)
    (hd : (minpoly ℚ_[2] x).natDegree ≤ 3) (hy : y ∈ ℚ_[2]⟮x⟯)
    (hx : 1 < ‖x‖) (he : y^2 = 4*x^7 + 5^9) :
    let s := y/(2*x^3)
    let a := (r*s)⁻¹
    let u := (x+5/r^2)/s^2
    s ≠ 0 ∧ ‖a‖ < 1 ∧ ‖1+a‖ = 1 ∧ ‖u‖ = 1 ∧ ‖u-(1+a)^2‖ ≤ 1/2 := by
  let s := y/(2*x^3)
  let a := (r*s)⁻¹
  let u := (x+5/r^2)/s^2
  obtain ⟨_,_,hs3,hy2⟩ := separation hd hy hx he
  have hsn : s ≠ 0 := by
    intro hn
    change 2 ≤ ‖s‖^3 at hs3
    rw [hn,norm_zero] at hs3
    norm_num at hs3
  have hyn : y ≠ 0 := by intro hn; rw [hn,norm_zero] at hy2; norm_num at hy2
  have hxn : x ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hx)
  have hrn := (root_norm hr).1
  have h2 : (2:L) ≠ 0 := norm_pos_iff.mp (by rw [norm_two]; norm_num)
  have ha : ‖a‖ < 1 := root_dominates hr hs3
  have h1a : ‖1+a‖ = 1 := (dominant (by rw [norm_one]; exact ha : ‖a‖ < ‖(1:L)‖)).trans norm_one
  have e1 : x/s^2 = 1-(5:L)^9/y^2 := by
    dsimp [s]
    field_simp
    linear_combination -he
  have e2 : (5/r^2)/s^2 = 5*a^2 := by
    dsimp [a]
    field_simp
  have e : u-(1+a)^2 = 4*a^2 - 2*a - 5^9/y^2 := by
    unfold u
    rw [add_div,e1,e2]
    ring
  have h4 : ‖(4:L)‖ = (1/4:ℝ) := by
    rw [show (4:L)=2^2 by ring, norm_pow, norm_two]; norm_num
  have hu : ‖u-(1+a)^2‖ ≤ 1/2 := by
    rw [e]
    apply small_diff
    · apply small_diff
      · rw [norm_mul,norm_pow,h4]
        nlinarith [norm_nonneg a]
      · rw [norm_mul,norm_two]
        linarith
    · rw [norm_div,norm_pow,norm_pow,norm_five,one_pow]
      exact (div_le_iff₀ (by linarith : 0 < ‖y‖^2)).mpr (by linarith)
  exact ⟨hsn,ha,h1a,modtwo_unit h1a hu,hu⟩

end Fermat57.Dyadic
end
end
