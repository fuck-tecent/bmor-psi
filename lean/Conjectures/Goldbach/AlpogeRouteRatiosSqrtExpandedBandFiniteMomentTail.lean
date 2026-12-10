import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedFullWindowMomentLimit
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedMomentVonMangoldt
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedZeroKernelDerivative
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedParityPropagatedWindowError.Shell
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtAnchoredZeroWindow
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtAnchoredHadamardZeroIdentity

/-!
# Expanded-band finite zero-window prime-side moment tail

Generalizes the twice-integrated single-zero Fourier decay bound from `|θ| ≤ 1`
(rate bound `91`) to any expanded angular band `|θ| ≤ K` (`1 ≤ K`) with rate bound
`b = 84 + 7 * K`, then transfers the full-window prime-side moment identity back to
a finite zero window `|γ| ≤ R` while preserving cancellation of `N ^ η`.

Reuses:
- `AlpogeRouteRatiosSqrtConcentratedFullWindowMomentLimit` for the `S -> top` limit of `J`.
- `AlpogeRouteRatiosSqrtConcentratedMomentVonMangoldt` for the full-window prime-side identity.
- `AlpogeRouteRatiosSqrtConcentratedZeroKernelDerivative` (`ZeroKernelProfile`,
  `ZeroKernelMoments`, `ZeroKernelAssembly`) and `AnchoredDecay` for the normalized
  profile derivatives, moments, and twice integration by parts.
- `AlpogeRouteRatiosSqrtConcentratedParityPropagatedWindowError.Shell`,
  `AlpogeRouteRatiosSqrtAnchoredZeroWindow` (`WindowEuler.re_le`,
  `AnchoredWindowGamma.gamma_bound`, `WindowFinite.finite`), and
  `AlpogeRouteRatiosSqrtAnchoredHadamardZeroIdentity` for finite zero-shell summation
  and the Poisson sum bound (building on Levent Alpoge and Claude's public Dirichlet GRH
  formalization `grh-lean`, commit `e8e5b889`, `DirichletCountIdentity.mem_dirZeros_iff`
  and `GammaSolution.digamma_eq_gaussSum`).
-/

namespace ExpandedBandTailAux

private lemma c_norm_band {K θ : ℝ} (hK : 1 ≤ K) (hθ : |θ| ≤ K) :
    ‖AnchoredDecay.c θ‖ ≤ 84 + 7 * K := by
  unfold AnchoredDecay.c
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I]
  norm_num
  nlinarith only [mul_le_mul_of_nonneg_left hθ Real.pi_pos.le, Real.pi_lt_d2, hK]

private lemma fac_le_band {N p d θ b u : ℝ} (hN : 0 < N) (hp : 0 < p)
    (hd : 0 ≤ d) (hd' : d ≤ 5 / 2) (hb : ‖AnchoredDecay.c θ‖ ≤ b) :
    ‖AnchoredDecay.fac N p d θ u‖ ≤ (p + 5 / 2) + b * AnchoredDecay.X N u := by
  apply (norm_add_le _ _).trans
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (AnchoredDecay.x_pos hN u)]
  exact add_le_add (abs_le.mpr ⟨by linarith, by linarith⟩)
    (mul_le_mul_of_nonneg_right hb (AnchoredDecay.x_pos hN u).le)

private lemma first_le_band {N p d θ b u : ℝ} (hN : 0 < N) (hp : 0 < p)
    (hd : 0 ≤ d) (hd' : d ≤ 5 / 2) (hb : ‖AnchoredDecay.c θ‖ ≤ b) (hu : 0 ≤ u) :
    ‖AnchoredDecay.v N p d θ u‖ ≤
      (p + 5 / 2) * AnchoredDecay.E N p u + b * AnchoredDecay.E N (p + 1) u := by
  rw [AnchoredDecay.v, norm_mul, AnchoredDecay.E_step hN]
  have hE : 0 ≤ AnchoredDecay.E N p u := by
    unfold AnchoredDecay.E
    positivity [AnchoredDecay.x_pos hN u]
  apply (mul_le_mul (AnchoredDecay.atom_le hN p d θ u hd hu)
    (fac_le_band hN hp hd hd' hb) (norm_nonneg _) hE).trans_eq
  ring

private noncomputable def majorBand (b N p u : ℝ) : ℝ :=
  (p + 5 / 2) ^ 2 * AnchoredDecay.E N p u +
    ((2 * (p + 5 / 2) + 1) * b) * AnchoredDecay.E N (p + 1) u +
    b ^ 2 * AnchoredDecay.E N (p + 1 + 1) u

private lemma second_le_band {N p d θ b u : ℝ} (hN : 0 < N) (hp : 0 < p)
    (hd : 0 ≤ d) (hd' : d ≤ 5 / 2) (hb : ‖AnchoredDecay.c θ‖ ≤ b) (hu : 0 ≤ u) :
    ‖AnchoredDecay.a N p d θ u‖ ≤ majorBand b N p u := by
  have hF := fac_le_band (u := u) hN hp hd hd' hb
  have hX := AnchoredDecay.x_pos hN u
  have hE : 0 ≤ AnchoredDecay.E N p u := by
    unfold AnchoredDecay.E
    positivity
  have hstep :
      ‖(AnchoredDecay.fac N p d θ u) ^ 2 + AnchoredDecay.c θ * (AnchoredDecay.X N u : ℂ)‖ ≤
        ((p + 5 / 2) + b * AnchoredDecay.X N u) ^ 2 + b * AnchoredDecay.X N u := by
    apply (norm_add_le _ _).trans
    rw [norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hX]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hF 2)
      (mul_le_mul_of_nonneg_right hb hX.le)
  rw [AnchoredDecay.a, norm_mul, majorBand, AnchoredDecay.E_step hN (p + 1),
    AnchoredDecay.E_step hN p]
  apply (mul_le_mul (AnchoredDecay.atom_le hN p d θ u hd hu) hstep (norm_nonneg _) hE).trans_eq
  ring

private lemma majorBand_int {b : ℝ} (hb0 : 0 ≤ b) (N j : ℕ) (hN : 2 ≤ N) :
    MeasureTheory.IntegrableOn (majorBand b (N : ℝ) ((j : ℝ) + 1)) (Set.Ioi (0 : ℝ)) ∧
      (∫ u in Set.Ioi (0 : ℝ), majorBand b (N : ℝ) ((j : ℝ) + 1) u) ≤
        ((j : ℝ) + 1 + 5 / 2) ^ 2 * ZeroKernelMoments.M j +
          (2 * ((j : ℝ) + 1 + 5 / 2) + 1) * b * ZeroKernelMoments.M (j + 1) +
          b ^ 2 * ZeroKernelMoments.M (j + 2) := by
  have c₁ : ((j + 1 : ℕ) : ℝ) + 1 = (j : ℝ) + 1 + 1 := by push_cast; ring
  have c₂ : ((j + 2 : ℕ) : ℝ) + 1 = (j : ℝ) + 1 + 1 + 1 := by push_cast; ring
  have h₀ := ZeroKernelMoments.moments N j hN
  have h₁ := ZeroKernelMoments.moments N (j + 1) hN
  have h₂ := ZeroKernelMoments.moments N (j + 2) hN
  rw [c₁] at h₁
  rw [c₂] at h₂
  let A : ℝ := (j : ℝ) + 1 + 5 / 2
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have i₀ : MeasureTheory.IntegrableOn
      (fun u => A ^ 2 * AnchoredDecay.E (N : ℝ) ((j : ℝ) + 1) u) (Set.Ioi (0 : ℝ)) :=
    h₀.1.const_mul (A ^ 2)
  have i₁ : MeasureTheory.IntegrableOn
      (fun u => (2 * A + 1) * b * AnchoredDecay.E (N : ℝ) ((j : ℝ) + 1 + 1) u) (Set.Ioi (0 : ℝ)) :=
    h₁.1.const_mul ((2 * A + 1) * b)
  have i₂ : MeasureTheory.IntegrableOn
      (fun u => b ^ 2 * AnchoredDecay.E (N : ℝ) ((j : ℝ) + 1 + 1 + 1) u) (Set.Ioi (0 : ℝ)) :=
    h₂.1.const_mul (b ^ 2)
  have i₀₁ : MeasureTheory.IntegrableOn
      (fun u => A ^ 2 * AnchoredDecay.E (N : ℝ) ((j : ℝ) + 1) u +
        (2 * A + 1) * b * AnchoredDecay.E (N : ℝ) ((j : ℝ) + 1 + 1) u) (Set.Ioi (0 : ℝ)) :=
    i₀.add i₁
  refine ⟨i₀₁.add i₂, ?_⟩
  change (∫ u in Set.Ioi (0 : ℝ),
    A ^ 2 * AnchoredDecay.E (N : ℝ) ((j : ℝ) + 1) u +
      (2 * A + 1) * b * AnchoredDecay.E (N : ℝ) ((j : ℝ) + 1 + 1) u +
      b ^ 2 * AnchoredDecay.E (N : ℝ) ((j : ℝ) + 1 + 1 + 1) u) ≤ _
  rw [MeasureTheory.integral_add i₀₁ i₂, MeasureTheory.integral_add i₀ i₁]
  simp only [MeasureTheory.integral_const_mul]
  exact add_le_add
    (add_le_add
      (mul_le_mul_of_nonneg_left h₀.2 (sq_nonneg A))
      (mul_le_mul_of_nonneg_left h₁.2 (by positivity)))
    (mul_le_mul_of_nonneg_left h₂.2 (sq_nonneg b))

private lemma kernel_decay_band {N j : ℕ} {η θ b γ : ℝ} (hN : 2 ≤ N)
    (hη : 0 < η) (hη' : η ≤ 1 / 16) (hb : ‖AnchoredDecay.c θ‖ ≤ b) (hγ : γ ≠ 0) :
    ‖AnchoredDecay.FT γ (ZeroKernelProfile.g (N : ℝ) ((j : ℝ) + 1) (5 / 2 - η) θ)‖ ≤
      ((5 / 2 : ℝ) * (1 / (N : ℝ)) ^ (j + 1) * Real.exp (-84 / (N : ℝ)) +
        2 * (((j : ℝ) + 1 + 5 / 2) ^ 2 * ZeroKernelMoments.M j +
          (2 * ((j : ℝ) + 1 + 5 / 2) + 1) * b * ZeroKernelMoments.M (j + 1) +
          b ^ 2 * ZeroKernelMoments.M (j + 2))) / γ ^ 2 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hp : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hd : 0 ≤ 5 / 2 - η := by linarith
  have hd' : 5 / 2 - η ≤ 5 / 2 := by linarith
  have hb0 : 0 ≤ b := (norm_nonneg _).trans hb
  let p : ℝ := (j : ℝ) + 1
  let d : ℝ := 5 / 2 - η
  let g := ZeroKernelProfile.g (N : ℝ) p d θ
  let v := ZeroKernelProfile.vProfile (N : ℝ) p d θ
  let a := ZeroKernelProfile.aProfile (N : ℝ) p d θ
  have h₀ := ZeroKernelMoments.moments N j hN
  have h₁ := ZeroKernelMoments.moments N (j + 1) hN
  have c₁ : ((j + 1 : ℕ) : ℝ) + 1 = p + 1 := by dsimp only [p]; push_cast; ring
  rw [c₁] at h₁
  have hm := majorBand_int hb0 N j hN
  have hg : MeasureTheory.IntegrableOn g (Set.Ioi (0 : ℝ)) :=
    ZeroKernelAssembly.dominated (ZeroKernelProfile.g_continuous (N : ℝ) p d θ) h₀.1
      (fun u hu => ZeroKernelProfile.g_le hNpos hd hu)
  have hv_dom : MeasureTheory.IntegrableOn
      (fun u => 2 * ((p + 5 / 2) * AnchoredDecay.E (N : ℝ) p u +
        b * AnchoredDecay.E (N : ℝ) (p + 1) u)) (Set.Ioi (0 : ℝ)) :=
    ((h₀.1.const_mul (p + 5 / 2)).add (h₁.1.const_mul b)).const_mul 2
  have hv : MeasureTheory.IntegrableOn v (Set.Ioi (0 : ℝ)) :=
    ZeroKernelAssembly.dominated (ZeroKernelProfile.vProfile_continuous (N : ℝ) p d θ) hv_dom
      (fun u hu => by
        unfold v ZeroKernelProfile.vProfile
        exact (norm_sub_le _ _).trans <|
          (add_le_add (first_le_band hNpos hp le_rfl (by norm_num) hb hu)
            (first_le_band hNpos hp hd hd' hb hu)).trans_eq (by ring))
  have ha_le (u : ℝ) (hu : 0 ≤ u) : ‖a u‖ ≤ 2 * majorBand b (N : ℝ) p u := by
    unfold a ZeroKernelProfile.aProfile
    simpa only [two_mul] using (norm_sub_le _ _).trans
      (add_le_add (second_le_band hNpos hp le_rfl (by norm_num) hb hu)
        (second_le_band hNpos hp hd hd' hb hu))
  have ha : MeasureTheory.IntegrableOn a (Set.Ioi (0 : ℝ)) :=
    ZeroKernelAssembly.dominated (ZeroKernelProfile.aProfile_continuous (N : ℝ) p d θ)
      (hm.1.const_mul 2) ha_le
  have hIBP := AnchoredDecay.twice
    (ZeroKernelProfile.g_deriv (N : ℝ) p d θ)
    (ZeroKernelProfile.vProfile_deriv (N : ℝ) p d θ)
    hg hv ha (ZeroKernelProfile.g_zero (N : ℝ) p d θ) hγ
  refine hIBP.trans (div_le_div_of_nonneg_right ?_ (sq_nonneg γ))
  have hv0 : ‖v 0‖ ≤ (5 / 2 : ℝ) * (1 / (N : ℝ)) ^ (j + 1) * Real.exp (-84 / (N : ℝ)) := by
    have h0' : ‖v 0‖ ≤ (5 / 2 : ℝ) * (1 / (N : ℝ)) ^ p * Real.exp (-84 / (N : ℝ)) :=
      ZeroKernelProfile.vProfile_zero_le hNpos p θ hd hd'
    have hpcast : (1 / (N : ℝ)) ^ p = (1 / (N : ℝ)) ^ (j + 1) := by
      rw [show p = ((j + 1 : ℕ) : ℝ) by dsimp only [p]; push_cast; ring, Real.rpow_natCast]
    rwa [hpcast] at h0'
  have ha_int : (∫ u in Set.Ioi (0 : ℝ), ‖a u‖) ≤
      2 * (((j : ℝ) + 1 + 5 / 2) ^ 2 * ZeroKernelMoments.M j +
        (2 * ((j : ℝ) + 1 + 5 / 2) + 1) * b * ZeroKernelMoments.M (j + 1) +
        b ^ 2 * ZeroKernelMoments.M (j + 2)) := by
    refine (ZeroKernelAssembly.integral_bound (hm.1.const_mul 2) ha_le).trans ?_
    rw [MeasureTheory.integral_const_mul]
    exact mul_le_mul_of_nonneg_left hm.2 (by norm_num)
  exact add_le_add hv0 ha_int

end ExpandedBandTailAux

theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtExpandedBandFiniteMomentTail : (by
  classical
  exact
    let GRH := ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
      0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1/2
    let point := fun (u y : ℝ) => ((1/2+u : ℝ) : ℂ)+(y : ℂ)*Complex.I
    let G := fun z : ℂ => deriv Complex.Gamma z / Complex.Gamma z
    let P := fun (q : ℕ) (χ : DirichletCharacter ℂ q) =>
      if χ (-1 : ZMod q) = 1 then (0 : ℂ) else 1
    let M := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (γ : ℝ) =>
      (analyticOrderAt χ.completedLFunction (point 0 γ)).toNat
    let D := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ) =>
      deriv χ.LFunction z / χ.LFunction z
    let K := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (u y γ : ℝ) =>
      (M q χ γ : ℂ)*((point u y-point 0 γ)⁻¹-(point (5/2) y-point 0 γ)⁻¹)
    let m := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (R γ : ℝ) =>
      if χ.completedLFunction (point 0 γ) = 0 ∧ |γ| ≤ R then M q χ γ else 0
    let Z := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (R u : ℝ) =>
      ∑' γ : ℝ, (m q χ R γ : ℂ)*Complex.exp (((γ*u : ℝ) : ℂ)*Complex.I)
    let B := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (R η u : ℝ) =>
      let a : ℝ := (P q χ).re
      let e := Real.exp (-η*u)-Real.exp (-(5/2)*u)
      let b := (Real.exp (-(1/2+a+η)*u)-Real.exp (-(3+a)*u))/(1-Real.exp (-2*u))
      (e : ℂ)*Z q χ R u+(b : ℂ)
    let T := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (R η y : ℝ) =>
      let a := P q χ
      let s := point η y
      let S := point (5/2) y
      (G ((S+a)/2)-G ((s+a)/2))/2 +
        ∑' γ : ℝ, if χ.completedLFunction (point 0 γ) = 0 ∧ |γ| ≤ R
          then K q χ η y γ else 0
    let sinc : ℝ → ℝ := fun x =>
      if x=1 then 1 else Real.sin (Real.pi*(x-1))/(Real.pi*(x-1))
    let w : ℝ → ℂ := fun x => ((x^64*Real.exp (84*(1-x))*(sinc x)^2 : ℝ) : ℂ)
    let W : ℂ → ℂ → ℂ := fun s t =>
      Complex.Gamma (s+1/2) * Complex.Gamma (t+1/2) /
        Complex.Gamma (s+t+1) * mellin w (s+t+1)
    let J := fun (q N : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
        (j : ℕ) (R η θ : ℝ) =>
      ∫ u : ℝ in Set.Ioi (0 : ℝ),
        let x := Real.exp u/(N : ℝ)
        B q χ R η u *
          ((x^(1+η+(j : ℝ)) : ℝ) : ℂ) *
          Complex.exp ((-84+2*(Real.pi : ℂ)*(θ : ℂ)*Complex.I)*(x : ℂ))
    let K := fun (N j : ℕ) (η θ y : ℝ) =>
      ∫ u : ℝ,
        let x := Real.exp u/(N : ℝ)
        let rate := (84 : ℂ)-2*(Real.pi : ℂ)*(θ : ℂ)*Complex.I
        ((x^(1+η+(j : ℝ)) : ℝ) : ℂ)*Complex.exp (-rate*(x : ℂ))*
          Complex.exp (((y*u : ℝ) : ℂ)*Complex.I)
    let actual := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (η y : ℝ) =>
      D q χ (point η y)-D q χ (point (5/2) y)
    let coeff := fun (q N j : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
        (η θ : ℝ) (n : ℕ) =>
      if n = 0 then 0 else
        let x := (n : ℝ)/(N : ℝ)
        let rate := (84 : ℂ)-2*(Real.pi : ℂ)*(θ : ℂ)*Complex.I
        χ (n : ZMod q)*
          ((((ArithmeticFunction.vonMangoldt n)/(Real.sqrt (n : ℝ)))*
              (1-(n : ℝ)^(η-5/2))*x^(j+1) : ℝ) : ℂ)*
          Complex.exp (-rate*(x : ℂ))
    let gammaMoment := fun j : ℕ => (j.factorial : ℝ)/(84 : ℝ)^(j+1)
    let A := fun j : ℕ => (j : ℝ)+1+5/2
    let Q := fun (b : ℝ) (j : ℕ) =>
      (A j)^2*gammaMoment j+(2*A j+1)*b*gammaMoment (j+1)+b^2*gammaMoment (j+2)
    let tailConstant := fun (b : ℝ) (N j : ℕ) =>
      (5/2 : ℝ)*(1/(N : ℝ))^(j+1)*Real.exp (-84/(N : ℝ))+2*Q b j
    let error := fun (b : ℝ) (q N j : ℕ) (R : ℝ) =>
      tailConstant b N j*(2/R)*(4+Real.log ((q : ℝ)*(2+R))/2)
    GRH → ∀ (q N j : ℕ) [NeZero q], 3 ≤ q → 2 ≤ N →
      ∀ (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ (R η K θ : ℝ), 2 ≤ R → 0 < η → η ≤ 1/16 → 1 ≤ K → |θ| ≤ K →
        ‖(((N : ℝ)^η : ℝ) : ℂ)*J q N χ j R η θ+(∑' n : ℕ, coeff q N j χ η θ n)‖ ≤
          error (84+7*K) q N j R) := by
  classical
  intro GRH point G P M D K₁ m Z B T sinc w W J K₂ actual coeff gammaMoment A Q tailConstant error
    hGRH q N j _ hq hN χ hχ R η K θ hR hη hη' hK hθ
  have hlim : Filter.Tendsto (fun S : ℝ => J q N χ j S η θ) Filter.atTop
      (nhds ((∫ y : ℝ, actual q χ η y * K₂ N j η θ y) / (2 * (Real.pi : ℂ)))) :=
    (Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedFullWindowMomentLimit
      hGRH q N j hq hN χ hχ η θ hη hη').2
  have hvm : ((((N : ℝ) ^ η : ℝ) : ℂ) / (2 * (Real.pi : ℂ))) *
      (∫ y : ℝ, actual q χ η y * K₂ N j η θ y) = -(∑' n : ℕ, coeff q N j χ η θ n) :=
    (Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedMomentVonMangoldt
      hGRH q N j hq hN χ hχ η θ hη hη').2
  have hlim_scaled :
      Filter.Tendsto
        (fun S : ℝ => ‖(((N : ℝ) ^ η : ℝ) : ℂ) * J q N χ j S η θ -
          (((N : ℝ) ^ η : ℝ) : ℂ) * J q N χ j R η θ‖)
        Filter.atTop
        (nhds ‖(((N : ℝ) ^ η : ℝ) : ℂ) * J q N χ j R η θ +
          (∑' n : ℕ, coeff q N j χ η θ n)‖) := by
    have h1 := ((hlim.const_mul (((N : ℝ) ^ η : ℝ) : ℂ)).sub_const
      ((((N : ℝ) ^ η : ℝ) : ℂ) * J q N χ j R η θ)).norm
    have heq :
        ‖(((N : ℝ) ^ η : ℝ) : ℂ) *
            ((∫ y : ℝ, actual q χ η y * K₂ N j η θ y) / (2 * (Real.pi : ℂ))) -
            (((N : ℝ) ^ η : ℝ) : ℂ) * J q N χ j R η θ‖ =
          ‖(((N : ℝ) ^ η : ℝ) : ℂ) * J q N χ j R η θ +
            (∑' n : ℕ, coeff q N j χ η θ n)‖ := by
      have hmul :
          (((N : ℝ) ^ η : ℝ) : ℂ) *
              ((∫ y : ℝ, actual q χ η y * K₂ N j η θ y) / (2 * (Real.pi : ℂ))) =
            -(∑' n : ℕ, coeff q N j χ η θ n) := by
        rw [← hvm]
        ring
      rw [hmul, ← norm_neg]
      congr 1
      ring
    rwa [heq] at h1
  refine le_of_tendsto hlim_scaled ?_
  filter_upwards [Filter.eventually_ge_atTop R] with S hRS
  let zeros : ℝ → Prop := fun γ => χ.completedLFunction (point 0 γ) = 0
  let mult : ℝ → ℕ := M q χ
  have hne : χ ≠ 1 := by
    intro hh
    rw [hh, DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_one] at hχ
    omega
  have hfin : {γ : ℝ | zeros γ ∧ |γ| ≤ S}.Finite := by
    simpa only [sub_zero] using WindowFinite.finite χ hne 0 S
  let V := hfin.toFinset.filter (fun γ => R < |γ|)
  have hV (γ : ℝ) (hγ : γ ∈ V) : R < |γ| := (Finset.mem_filter.mp hγ).2
  have hRpos : 0 < R := by linarith
  let k : ℝ → ℝ := fun γ => (mult γ : ℝ) * R / (R ^ 2 + γ ^ 2)
  have hx := (Conjectures.Goldbach.AlpogeRouteRatiosSqrtAnchoredHadamardZeroIdentity
    hGRH q hq χ hχ R 0 hRpos).2.2
  have hks : Summable k := by simpa only [zero_sub, neg_sq] using hx.1
  have hke : (∑' γ, k γ) =
      (D q χ (point R 0)).re + Real.log ((q : ℝ) / Real.pi) / 2 +
        (G ((point R 0 + P q χ) / 2)).re / 2 := by
    simpa only [zero_sub, neg_sq] using hx.2
  have hk : (∑ γ ∈ V, k γ) ≤ 4 + Real.log ((q : ℝ) * (2 + R)) / 2 := by
    refine (hks.sum_le_tsum V (fun γ _ => by dsimp only [k]; positivity)).trans ?_
    rw [hke]
    have he : (D q χ (point R 0)).re ≤ 2 := by
      apply WindowEuler.re_le
      dsimp only [point]
      norm_num
      linarith
    have hp' : P q χ = 0 ∨ P q χ = 1 := by dsimp only [P]; split <;> simp
    have hg : (G ((point R 0 + P q χ) / 2)).re ≤ Real.log (2 + R) + 3 := by
      simpa only [abs_zero, add_zero] using AnchoredWindowGamma.gamma_bound R 0 (P q χ) hR hp'
    have hq' : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
    have hl := Real.log_le_log (show 0 < (q : ℝ) / Real.pi by positivity)
      (div_le_self hq'.le (by linarith [Real.pi_gt_three]))
    rw [Real.log_mul hq'.ne' (by positivity)]
    linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  let x : ℝ → ℝ := fun u => Real.exp u / (N : ℝ)
  let pp : ℝ := 1 + η + (j : ℝ)
  let e : ℝ → ℝ := fun u => Real.exp (-η * u) - Real.exp (-(5 / 2) * u)
  let rate : ℂ := (84 : ℂ) - 2 * (Real.pi : ℂ) * (θ : ℂ) * Complex.I
  let v : ℝ → ℂ := fun u =>
    Complex.exp ((-84 + 2 * (Real.pi : ℂ) * (θ : ℂ) * Complex.I) * (x u : ℂ))
  let ff : ℝ → ℝ → ℂ := fun U u =>
    (((N : ℝ) ^ η : ℝ) : ℂ) * (B q χ U η u * ((x u ^ pp : ℝ) : ℂ) * v u)
  let packet : ℝ → ℝ → ℂ := fun γ u =>
    (((1 - Real.exp (-(5 / 2 - η) * u)) * (x u) ^ (j + 1) : ℝ) : ℂ) *
      Complex.exp (-rate * (x u : ℂ)) * WindowPropagation.phase (γ * u)
  have hscale (u : ℝ) :
      (N : ℝ) ^ η * (e u * (x u) ^ pp) =
        (1 - Real.exp (-(5 / 2 - η) * u)) * (x u) ^ (j + 1) := by
    have hxpos : 0 < x u := div_pos (Real.exp_pos u) hNpos
    have hpp : pp = ((j + 1 : ℕ) : ℝ) + η := by dsimp only [pp]; push_cast; ring
    have hxpow : (x u) ^ pp = (x u) ^ (j + 1) * (Real.exp (η * u) / (N : ℝ) ^ η) := by
      rw [hpp, Real.rpow_add hxpos, Real.rpow_natCast]
      congr 1
      dsimp only [x]
      rw [Real.div_rpow (Real.exp_pos u).le hNpos.le, ← Real.exp_mul, mul_comm u η]
    have hNη : (N : ℝ) ^ η ≠ 0 := (Real.rpow_pos_of_pos hNpos η).ne'
    rw [hxpow]
    have hmul : (N : ℝ) ^ η * (e u * ((x u) ^ (j + 1) * (Real.exp (η * u) / (N : ℝ) ^ η))) =
        (e u * Real.exp (η * u)) * (x u) ^ (j + 1) := by
      field_simp [hNη]
    rw [hmul]
    congr 1
    dsimp only [e]
    rw [sub_mul, ← Real.exp_add, ← Real.exp_add]
    have h1 : -η * u + η * u = 0 := by ring
    have h2 : -(5 / 2) * u + η * u = -(5 / 2 - η) * u := by ring
    rw [h1, h2, Real.exp_zero]
  have hv_eq (u : ℝ) : v u = Complex.exp (-rate * (x u : ℂ)) := by
    dsimp only [v, rate]
    congr 1
    ring
  have hdiff (u : ℝ) : ff S u - ff R u = ∑ γ ∈ V, (mult γ : ℂ) * packet γ u := by
    have hw : Z q χ S u - Z q χ R u = ∑ γ ∈ V, (mult γ : ℂ) * WindowPropagation.phase (γ * u) :=
      WindowPropagation.shell_difference zeros mult R S hRS hfin u
    have hfactor :
        ff S u - ff R u =
          ((((1 - Real.exp (-(5 / 2 - η) * u)) * (x u) ^ (j + 1) : ℝ) : ℂ) *
            Complex.exp (-rate * (x u : ℂ))) * (Z q χ S u - Z q χ R u) := by
      have hsC :
          (((N : ℝ) ^ η : ℝ) : ℂ) * ((e u : ℂ) * ((x u ^ pp : ℝ) : ℂ)) =
            (((1 - Real.exp (-(5 / 2 - η) * u)) * (x u) ^ (j + 1) : ℝ) : ℂ) := by
        exact_mod_cast hscale u
      dsimp only [ff, B]
      rw [← hv_eq u]
      have hlin :
          (((N : ℝ) ^ η : ℝ) : ℂ) *
              (((e u : ℂ) * Z q χ S u +
                (((Real.exp (-(1 / 2 + (P q χ).re + η) * u) -
                    Real.exp (-(3 + (P q χ).re) * u)) /
                  (1 - Real.exp (-2 * u)) : ℝ) : ℂ)) *
                ((x u ^ pp : ℝ) : ℂ) * v u) -
            (((N : ℝ) ^ η : ℝ) : ℂ) *
              (((e u : ℂ) * Z q χ R u +
                (((Real.exp (-(1 / 2 + (P q χ).re + η) * u) -
                    Real.exp (-(3 + (P q χ).re) * u)) /
                  (1 - Real.exp (-2 * u)) : ℝ) : ℂ)) *
                ((x u ^ pp : ℝ) : ℂ) * v u) =
            ((((N : ℝ) ^ η : ℝ) : ℂ) * ((e u : ℂ) * ((x u ^ pp : ℝ) : ℂ))) * v u *
              (Z q χ S u - Z q χ R u) := by ring
      simpa only [e] using hlin.trans (by rw [hsC])
    rw [hfactor, hw, Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ _ => ?_
    dsimp only [packet]
    ring
  have hg_int :
      MeasureTheory.IntegrableOn
        (ZeroKernelProfile.g (N : ℝ) ((j : ℝ) + 1) (5 / 2 - η) θ) (Set.Ioi (0 : ℝ)) :=
    ZeroKernelAssembly.dominated
      (ZeroKernelProfile.g_continuous (N : ℝ) ((j : ℝ) + 1) (5 / 2 - η) θ)
      (ZeroKernelMoments.moments N j hN).1
      (fun u hu => ZeroKernelProfile.g_le hNpos (by linarith) hu)
  have hb : ‖AnchoredDecay.c θ‖ ≤ 84 + 7 * K := ExpandedBandTailAux.c_norm_band hK hθ
  have hprofile (γ : ℝ) (hγ : γ ∈ V) :
      MeasureTheory.IntegrableOn (packet γ) (Set.Ioi (0 : ℝ)) ∧
        ‖∫ u in Set.Ioi (0 : ℝ), packet γ u‖ ≤ tailConstant (84 + 7 * K) N j / γ ^ 2 := by
    have hγ0 : γ ≠ 0 := by
      intro h0
      have h' := hV γ hγ
      rw [h0, abs_zero] at h'
      linarith
    have hpeq : packet γ = fun u =>
        ZeroKernelProfile.g (N : ℝ) ((j : ℝ) + 1) (5 / 2 - η) θ u * AnchoredDecay.osc γ u := by
      funext u
      dsimp only [packet, x, rate, WindowPropagation.phase, AnchoredDecay.osc]
      rw [ZeroKernelProfile.g_eq hNpos j η θ u]
    refine ⟨?_, ?_⟩
    · rw [hpeq]
      exact AnchoredDecay.osc_int hg_int γ
    · rw [hpeq]
      exact ExpandedBandTailAux.kernel_decay_band hN hη hη' hb hγ0
  have hC : 0 ≤ tailConstant (84 + 7 * K) N j := by
    have hb0 : 0 ≤ 84 + 7 * K := by linarith
    dsimp only [tailConstant, Q, A, gammaMoment]
    positivity
  have hsb := WindowPropagation.shell_bound V mult (ff S) (ff R) packet
    (tailConstant (84 + 7 * K) N j) R (4 + Real.log ((q : ℝ) * (2 + R)) / 2)
    hC hRpos hV hdiff hprofile hk
  simpa only [ff, error, MeasureTheory.integral_const_mul] using hsb
