import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.Reduction.MajDiag
import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.Major.Polar
noncomputable section
open Finset
namespace KcShift95.Major
open KcShiftTII KcShift95.Polar
set_option maxHeartbeats 2000000 in
lemma coeffs_mix {x : ℝ} {N : ℤ} {C ζ ζβ : ℝ} {a b c d : ℕ}
    {α α' β β' : ℕ → ℂ}
    (h : Coeffs x N C ζ ζβ a b c d α β)
    (h' : Coeffs x N C ζ ζβ a b c d α' β') (i j : Fin 4) :
    Coeffs x N C ζ ζβ a b c d (mix i α α') (mix j β β') := by
  refine ⟨mix_bound i _ _ _ h.1 h'.1, mix_bound j _ _ _ h.2.1 h'.2.1, ?_, ?_⟩
  · intro m hm
    simp [mix, h.2.2.1 m hm, h'.2.2.1 m hm]
  · intro n hn
    simp [mix, h.2.2.2 n hn, h'.2.2.2 n hn]
set_option maxHeartbeats 2000000 in
lemma cond_mix {x : ℝ} {N : ℤ} {A₀ A₁ : ℝ} {M : ℕ} {α α' : ℕ → ℂ}
    (h : CondMStar x N A₀ A₁ M α) (h' : CondMStar x N A₀ A₁ M α') (i : Fin 4) :
    CondMStar x N A₀ A₁ M (mix i α α') := by
  intro q hq ξ hQ t ht u v hu hv
  have he : (∑ m ∈ Ioc u v, mix i α α' m * ξ (m : ZMod q) * (m : ℂ)^(Complex.I*(t : ℂ))) =
      ((∑ m ∈ Ioc u v, α m * ξ (m : ZMod q) * (m : ℂ)^(Complex.I*(t : ℂ))) +
      unit4 i * (∑ m ∈ Ioc u v, α' m * ξ (m : ZMod q) * (m : ℂ)^(Complex.I*(t : ℂ))))/2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro m hm
    dsimp [mix]
    ring
  rw [he]
  exact mix_bound i (fun _ : Unit => ∑ m ∈ Ioc u v, α m * ξ (m : ZMod q) * (m : ℂ)^(Complex.I*(t : ℂ)))
    (fun _ : Unit => ∑ m ∈ Ioc u v, α' m * ξ (m : ZMod q) * (m : ℂ)^(Complex.I*(t : ℂ))) _
    (fun _ => h q ξ hQ t ht u v hu hv) (fun _ => h' q ξ hQ t ht u v hu hv) ()
set_option maxHeartbeats 2000000 in
abbrev Six := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
set_option maxHeartbeats 2000000 in
def six (A I J : Finset ℕ) : Finset Six := A ×ˢ (A ×ˢ (I ×ˢ (I ×ˢ (J ×ˢ J))))
set_option maxHeartbeats 2000000 in
def ia (z : Six) : ℕ × ℕ := (z.1,z.2.1)
set_option maxHeartbeats 2000000 in
def im (z : Six) : ℕ × ℕ := (z.2.2.1,z.2.2.2.1)
set_option maxHeartbeats 2000000 in
def inn (z : Six) : ℕ × ℕ := (z.2.2.2.2.1,z.2.2.2.2.2)
set_option maxHeartbeats 2000000 in
def kern (x : ℝ) (N : ℤ) (η ψ : ℝ → ℝ) (A₀ : ℝ) (Y : ℕ) (z : Six) : ℂ :=
  ((η ((z.1 : ℝ)/Y)*η ((z.2.1 : ℝ)/Y) : ℝ) : ℂ) *
  Hmaj x N ψ A₀ Y ((z.2.1 : ℤ)*z.2.2.1*z.2.2.2.2.1-(z.1 : ℤ)*z.2.2.2.1*z.2.2.2.2.2) z.1 z.2.1
set_option maxHeartbeats 2000000 in
def Qcross (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (η ψ : ℝ → ℝ) (A₀ : ℝ)
    (h h' : ℕ → ℂ) (I J : Finset ℕ) (α α' β β' : ℕ → ℂ) (Y : ℕ) : ℂ :=
  tri (six (AY x N k lam Y) I J) (kern x N η ψ A₀ Y) ia im inn h h' α α' β β'
set_option maxHeartbeats 2000000 in
lemma Qcross_diag (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (η ψ : ℝ → ℝ) (A₀ : ℝ)
    (h : ℕ → ℂ) (I J : Finset ℕ) (α β : ℕ → ℂ) (Y : ℕ) :
    Qcross x N k lam η ψ A₀ h h I J α α β β Y = QmajY x N k lam η ψ A₀ h I J α β Y := by
  simp only [Qcross, tri, six, Finset.sum_product, QmajY, kern, ia, im, inn]
  apply Finset.sum_congr rfl; intro a ha
  apply Finset.sum_congr rfl; intro b hb
  apply Finset.sum_congr rfl; intro m hm
  apply Finset.sum_congr rfl; intro r hr
  apply Finset.sum_congr rfl; intro n hn
  apply Finset.sum_congr rfl; intro s hs
  ring
set_option maxHeartbeats 2000000 in
/-- Independent left/right coefficients cost only an absolute factor 64. -/
lemma cross_of_diag (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (η ψ : ℝ → ℝ)
    (A₀ A₁ C ζ ζβ R : ℝ) (M a b c d Y : ℕ)
    (hd : ∀ (h α β : ℕ → ℂ), (∀ n, ‖h n‖ ≤ 1) →
      Coeffs x N C ζ ζβ a b c d α β → CondMStar x N A₀ A₁ M α →
      ‖QmajY x N k lam η ψ A₀ h (Ioc a b) (Ioc c d) α β Y‖ ≤ R)
    (h h' α α' β β' : ℕ → ℂ) (hh : ∀ n, ‖h n‖ ≤ 1) (hh' : ∀ n, ‖h' n‖ ≤ 1)
    (hCo : Coeffs x N C ζ ζβ a b c d α β) (hCo' : Coeffs x N C ζ ζβ a b c d α' β')
    (hM : CondMStar x N A₀ A₁ M α) (hM' : CondMStar x N A₀ A₁ M α') :
    ‖Qcross x N k lam η ψ A₀ h h' (Ioc a b) (Ioc c d) α α' β β' Y‖ ≤ 64*R := by
  apply tri_bound
  intro i j l
  change ‖Qcross x N k lam η ψ A₀ (mix i h h') (mix i h h') (Ioc a b) (Ioc c d)
    (mix j α α') (mix j α α') (mix l β β') (mix l β β') Y‖ ≤ R
  rw [Qcross_diag]
  exact hd _ _ _ (mix_bound i _ _ _ hh hh') (coeffs_mix hCo hCo' j l) (cond_mix hM hM' j)
end KcShift95.Major
