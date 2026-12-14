import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.Reduction.PrimitiveDom
noncomputable section
open Finset Classical
namespace KcShift95.Reduction
open KcShiftTII KcShiftTII.C2Red
set_option maxHeartbeats 3000000 in
lemma dyadic_error_arith {L ι B ell E C A : ℝ} {J k : ℕ}
    (hL : 1 ≤ L) (hi : 0 ≤ ι) (hJ : (J : ℝ) ≤ L^ι)
    (hell : B*Real.log L ≤ ell) (hB : E+2*ι+4*C+3*A+9 ≤ B) :
    30*(k : ℝ)*((J : ℝ)^2+(J : ℝ)*(8*L+6))*Real.exp (-ell)*L^(4*C+3*A+8) ≤
      450*(k : ℝ)*L^(-E) := by
  have hLp : 0 < L := by linarith
  have h1 : (J : ℝ)^2 ≤ L^(2*ι+1) := by
    calc _ ≤ (L^ι)^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hJ 2
      _ = L^(2*ι) := by rw [← Real.rpow_natCast,← Real.rpow_mul hLp.le]; congr 1; norm_num; ring
      _ ≤ L^(2*ι+1) := Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have h2 : (J : ℝ)*(8*L+6) ≤ 14*L^(2*ι+1) := by
    calc _ ≤ (L^ι)*(14*L) := mul_le_mul hJ (by linarith) (by positivity) (by positivity)
      _ = 14*L^(ι+1) := by rw [Real.rpow_add hLp,Real.rpow_one]; ring
      _ ≤ 14*L^(2*ι+1) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hL (by linarith)) (by norm_num)
  have hsum : (J : ℝ)^2+(J : ℝ)*(8*L+6) ≤ 15*L^(2*ι+1) := by linarith
  have hex : Real.exp (-ell) ≤ L^(-B) := by
    rw [Real.rpow_def_of_pos hLp]
    apply Real.exp_le_exp.mpr
    nlinarith
  calc _ ≤ 30*(k : ℝ)*(15*L^(2*ι+1))*L^(-B)*L^(4*C+3*A+8) := by gcongr
    _ = 450*(k : ℝ)*(L^(2*ι+1)*L^(-B)*L^(4*C+3*A+8)) := by ring
    _ ≤ 450*(k : ℝ)*L^(-E) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← Real.rpow_add hLp,← Real.rpow_add hLp]
      exact Real.rpow_le_rpow_of_exponent_le hL (by linarith)

set_option maxHeartbeats 3000000 in
theorem weighted_dyadic (θ ζ ι δ C E ζβ A₀ B₀ : ℝ) (k : ℕ)
    (hθ : 0 < θ) (hθ2 : θ < 1/2) (hθζ : θ < ζ) (hζh : 1/2 ≤ ζ)
    (hi : 0 < ι) (hδ : 0 < δ) (hδ2 : δ ≤ 1/2) (hC : 0 < C) (hA : 0 < A₀)
    (hB2 : 2 ≤ B₀) (hB : E+2*ι+4*C+3*A₀+9 ≤ B₀) (hk : 1 ≤ k)
    (η ψ : ℝ → ℝ) (hη : IsBump η) (hψ : IsCutoff ψ) (N : ℤ) (hN : N ≠ 0) :
    ∃ C' : ℝ, 0 < C' ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
    ∀ (lam : ℕ → ℝ) (M₁ M₂ a b c d : ℕ) (α β : ℕ → ℂ),
      TIIData x N k lam B₀ θ δ C ζ ζβ M₁ M₂ a b c d α β →
    ∀ W : KcSec10.W.TW, ∀ Y : ℕ, 1 ≤ Y → (AY x N k lam Y).Nonempty →
    ‖SminPrimW x N k lam η ψ A₀ ζ W a b c d Y α β-
      ∑ r ∈ DyadicR x ι lam Y, ((Vmass x N k lam^2/((2^r : ℕ) : ℝ) : ℝ) : ℂ)*
        pairTDw x N k lam η ψ A₀ ζ ι W M₁ M₂ a b c d Y α β (2^r)‖ ≤
      C'*Vmass x N k lam^2*((M₁ : ℝ)*(M₂ : ℝ))*(Y : ℝ)*Real.log x^(-E) := by
  obtain ⟨Cabs,hCa,xa,hxa,ha⟩ := primitive_abs_unweighted θ ζ δ C ζβ A₀ B₀ k
    hθ hθ2 hδ hδ2 hC hA hB2 η ψ hη hψ N hN
  obtain ⟨xd,hxd,hd⟩ := weighted_dyadic_abs θ ζ ι δ C ζβ A₀ B₀ k hθ hθ2 hθζ hζh hi hδ hB2 hk η ψ N hN
  have hk0 : (0 : ℝ)<k := by exact_mod_cast (by omega : 0<k)
  refine ⟨450*(k : ℝ)*Cabs,by positivity,
    max (max xa xd) (Real.exp 2),hxa.trans ((le_max_left _ _).trans (le_max_left _ _)),?_⟩
  intro x hx lam M₁ M₂ a b c d α β hD W Y hY hne
  obtain ⟨⟨hxa',hxd'⟩,hxe⟩ := (by simpa only [max_le_iff] using hx)
  have hx0 : 0 < x := (Real.exp_pos 2).trans_le hxe
  have hL : 2 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr hxe
  have hs := (primitive_dom x N k lam η ψ A₀ ζ W a b c d Y α β).trans
    (ha x hxa' lam M₁ M₂ a b c d α β hD (fun _ => 1) (by simp) Y hY hne)
  have hd' := hd x hxd' lam M₁ M₂ a b c d α β hD W Y hY hne
  let err := 30*(k : ℝ)*((Jpar x ι : ℝ)^2+(Jpar x ι : ℝ)*(8*Real.log x+6))*Real.exp (-(lam 1))
  have he0 : 0 ≤ err := by dsimp [err]; positivity
  have he := dyadic_error_arith (k := k) (J := Jpar x ι) (by linarith) hi.le
    (Nat.floor_le (Real.rpow_nonneg (by linarith) ι)) hD.1.1 hB
  refine hd'.trans ((mul_le_mul_of_nonneg_left hs he0).trans ?_)
  calc _ = (Cabs*Vmass x N k lam^2*((M₁ : ℝ)*(M₂ : ℝ))*(Y : ℝ))*
      (err*Real.log x^(4*C+3*A₀+8)) := by ring
    _ ≤ (Cabs*Vmass x N k lam^2*((M₁ : ℝ)*(M₂ : ℝ))*(Y : ℝ))*(450*(k : ℝ)*Real.log x^(-E)) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by ring
end KcShift95.Reduction
