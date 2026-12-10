import Conjectures.Goldbach.AlpogeRouteRatiosSqrtFiniteZeroLaplaceDensity.Finite
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtFiniteZeroLaplaceDensity.Gamma
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtFiniteZeroLaplaceDensity.Window
open ZeroLaplace Complex Set MeasureTheory
open scoped Classical
theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtFiniteZeroLaplaceDensity : (by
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
    GRH → ∀ (q : ℕ) [NeZero q], 3 ≤ q →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ (R η : ℝ), 0 ≤ R → 0 < η → η ≤ 1/16 →
        MeasureTheory.IntegrableOn (B q χ R η) (Set.Ioi (0 : ℝ)) ∧
        (∫ u : ℝ in Set.Ioi (0 : ℝ), ‖B q χ R η u‖) ≤
          (∑' γ : ℝ, (m q χ R γ : ℝ))/η+5/2 ∧
        ∀ y : ℝ, T q χ R η y =
          ∫ u : ℝ in Set.Ioi (0 : ℝ),
            Complex.exp (-(((y*u : ℝ) : ℂ)*Complex.I))*B q χ R η u) := by
  classical
  intro GRH pt G P M D K m Z B T _ q _ hq χ hp R η hR he he'
  obtain ⟨S,hS⟩ := support_finite hq hp hR
  let f := truncMult χ R
  let a := (parity χ).re
  let b := 1/2+a+η
  let d := 3+a
  have hχa : (a:ℂ)=parity χ := by
    dsimp only [a]
    rcases parity_cases χ with h|h <;> simp [h]
  have ha : 0≤a := by
    dsimp only [a]
    rcases parity_cases χ with h|h <;> simp [h]
  have hb : 1/2≤b := by dsimp only [b]; linarith
  have hb0 : 0<b := by linarith
  have hbd : b≤d := by dsimp only [b,d]; linarith
  have hmax : d-b≤5/2 := by dsimp only [b,d]; linarith
  have he₂ : η≤5/2 := by linarith
  have hm (γ : ℝ) : m q χ R γ = f γ := by
    by_cases hv : χ.completedLFunction (pt 0 γ)=0 ∧ |γ|≤R
    · simp only [m,hv,ite_true,f,truncMult,show valid χ R γ from hv,ite_true]; rfl
    · simp only [m,hv,ite_false,f,truncMult,show ¬ valid χ R γ from hv,ite_false]
  have hZ (u : ℝ) : Z q χ R u = zeros S f u := by
    change (∑' γ : ℝ, (m q χ R γ:ℂ)*wave γ u) = _
    simp_rw [hm]
    apply tsum_eq_sum
    intro γ hn
    rw [show f γ = 0 from hS γ hn]; simp
  have hcount : (∑' γ : ℝ,(m q χ R γ:ℝ)) = total S f := by
    simp_rw [hm]
    apply tsum_eq_sum
    intro γ hn
    exact_mod_cast hS γ hn
  have hB : B q χ R η = fun u => osc S f η u + (density b d u:ℂ) := by
    funext u
    change (gap η u:ℂ)*Z q χ R u + (density b d u:ℂ) = _
    rw [hZ]; rfl
  have hO := osc_intg S f he he₂
  have hD : IntegrableOn (fun u => (density b d u:ℂ)) (Ioi 0) := (density_integrable hb0 hbd hmax).ofReal
  have hsum : IntegrableOn (fun u => osc S f η u+(density b d u:ℂ)) (Ioi 0) := hO.add hD
  rw [hB,hcount]
  refine ⟨hsum,?_,?_⟩
  · calc
      _ ≤ ∫ u in Ioi (0:ℝ), ‖osc S f η u‖+|density b d u| := by
        apply setIntegral_mono_on hsum.norm (hO.norm.add (density_integrable hb0 hbd hmax).abs) measurableSet_Ioi
        intro u _
        simpa only [Pi.add_apply,Complex.norm_real, Real.norm_eq_abs] using norm_add_le (osc S f η u) (density b d u:ℂ)
      _ ≤ _ := by
        rw [integral_add hO.norm (density_integrable hb0 hbd hmax).abs]
        exact add_le_add (osc_L1 S f he he₂) (density_int_norm hb hbd hmax)
  · intro y
    have hz (x γ : ℝ) : pt x y-pt 0 γ = (x:ℂ)+((y-γ:ℝ):ℂ)*I := by
      dsimp only [pt]; push_cast; ring
    have hK (γ : ℝ) : (if χ.completedLFunction (pt 0 γ)=0 ∧ |γ|≤R then K q χ η y γ else 0) =
        (f γ:ℂ)*invDiff η y γ := by
      by_cases hv : χ.completedLFunction (pt 0 γ)=0 ∧ |γ|≤R
      · simp only [hv,ite_true,f,truncMult,show valid χ R γ from hv,ite_true,K,invDiff,hz]
        push_cast; rfl
      · simp [hv,f,truncMult,show ¬ valid χ R γ from hv]
    have hKs : (∑' γ : ℝ, (if χ.completedLFunction (pt 0 γ)=0 ∧ |γ|≤R then K q χ η y γ else 0)) =
        ∑ γ ∈ S, (f γ:ℂ)*invDiff η y γ := by
      simp_rw [hK]
      apply tsum_eq_sum
      intro γ hn
      rw [show f γ=0 from hS γ hn]; simp
    have hzb : (pt η y+P q χ)/2 = zc b y := by
      change (ZeroLaplace.point η y+parity χ)/2 = _
      dsimp only [ZeroLaplace.point,zc,b]; push_cast; rw [hχa]; ring
    have hzd : (pt (5/2) y+P q χ)/2 = zc d y := by
      change (ZeroLaplace.point (5/2) y+parity χ)/2 = _
      dsimp only [ZeroLaplace.point,zc,d]; push_cast; rw [hχa]; ring
    have hphase : AEStronglyMeasurable (phase y) (volume.restrict (Ioi 0)) := by
      apply Measurable.aestronglyMeasurable; unfold phase; fun_prop
    have hbdd : ∀ᵐ u ∂volume.restrict (Ioi (0:ℝ)), ‖phase y u‖ ≤ 1 := .of_forall (fun u => (phase_norm y u).le)
    change (Complex.digamma ((pt (5/2) y+P q χ)/2)-Complex.digamma ((pt η y+P q χ)/2))/2 + _ =
      ∫ u in Ioi (0:ℝ), phase y u * (osc S f η u + (density b d u:ℂ))
    rw [hzb,hzd,hKs]
    simp_rw [mul_add]
    rw [integral_add (hO.bdd_mul hphase hbdd) (hD.bdd_mul hphase hbdd),osc_fourier S f he,gamma_fourier hb0 hbd hmax]
    ring
