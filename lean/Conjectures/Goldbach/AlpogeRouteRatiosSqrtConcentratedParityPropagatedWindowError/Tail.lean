import Mathlib.Analysis.Real.Pi.Bounds
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedParityPropagatedWindowError.Reduction
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedParityPropagatedWindowError.Shell
namespace WindowPropagation
open MeasureTheory Set
noncomputable section
def Profile : Prop := by
  classical
  exact
    let C := fun (N j : ℕ) (η : ℝ) =>
      let p : ℝ := 1+η+(j : ℝ)
      let A : ℝ := p+5/2
      (5/2-η)*(1/(N : ℝ))^p*Real.exp (-84/(N : ℝ)) +
        2*Real.Gamma p/(84 : ℝ)^p*
          (A^2+(2*A+1)*91*p/84+91^2*p*(p+1)/84^2)
    ∀ (N j : ℕ) (η θ γ : ℝ), 2 ≤ N → j ≤ 64 →
      0 < η → η ≤ 1/16 → |θ| ≤ 1 → γ ≠ 0 →
      let f := fun u : ℝ =>
        let x := Real.exp u/(N : ℝ)
        let p : ℝ := 1+η+(j : ℝ)
        (((Real.exp (-η*u)-Real.exp (-(5/2)*u))*x^p : ℝ) : ℂ) *
          Complex.exp ((-84+2*(Real.pi : ℂ)*(θ : ℂ)*Complex.I)*(x : ℂ)) *
          Complex.exp (((γ*u : ℝ) : ℂ)*Complex.I)
      MeasureTheory.IntegrableOn f (Set.Ioi (0 : ℝ)) ∧
      ‖∫ u : ℝ in Set.Ioi (0 : ℝ), f u‖ ≤ C N j η/γ^2
def Hadamard : Prop := (by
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
    GRH → ∀ (q : ℕ) [NeZero q], 3 ≤ q →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ (u y : ℝ), 0 < u →
      let s := point u y
      let S := point (5/2) y
      let a := P q χ
      let Z := fun γ : ℝ => (M q χ γ : ℝ)*u/(u^2+(y-γ)^2)
      Summable (fun γ => ‖K q χ u y γ‖) ∧
      D q χ s-D q χ S =
        (∑' γ : ℝ, K q χ u y γ)+(G ((S+a)/2)-G ((s+a)/2))/2 ∧
      Summable Z ∧
      (∑' γ : ℝ, Z γ) =
        (D q χ s).re + Real.log ((q : ℝ)/Real.pi)/2+(G ((s+a)/2)).re/2)
def EulerBound : Prop := ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ), 2 ≤ z.re →
  (deriv χ.LFunction z / χ.LFunction z).re ≤ 2
def GammaBound : Prop := ∀ (u y : ℝ) (a : ℂ), 2 ≤ u → (a=0 ∨ a=1) →
  let w : ℂ := ((((1/2+u : ℝ):ℂ)+(y:ℂ)*Complex.I)+a)/2
  (deriv Complex.Gamma w / Complex.Gamma w).re ≤ Real.log (2+u+|y|)+3
def FiniteWindow : Prop := ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 → ∀ y U : ℝ,
  {γ : ℝ | χ.completedLFunction (((1/2+(0:ℝ):ℝ):ℂ)+(γ:ℂ)*Complex.I)=0 ∧ |γ-y|≤U}.Finite

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem derive_tail (prof : Profile) (had : Hadamard) (eu : EulerBound)
    (gb : GammaBound) (fin : FiniteWindow) : DirectTail := by
  classical
  unfold DirectTail
  intro GRH point G P M D K m Z B T sinc w W J C grh q N j inst hq hN hj χ hp η θ R S hη hη' hθ hR hRS
  let zeros := fun γ : ℝ => χ.completedLFunction (point 0 γ) = 0
  let n := M q χ
  have hne : χ ≠ 1 := by
    intro hh
    rw [hh,DirichletCharacter.isPrimitive_def,DirichletCharacter.conductor_one] at hp
    omega
  have hfin : {γ : ℝ | zeros γ ∧ |γ| ≤ S}.Finite := by
    simpa only [sub_zero] using fin χ hne 0 S
  let V := hfin.toFinset.filter (fun γ => R < |γ|)
  have hV (γ) (hγ : γ ∈ V) : R < |γ| := (Finset.mem_filter.mp hγ).2
  have hRpos : 0 < R := by linarith
  let k := fun γ : ℝ => (n γ:ℝ)*R/(R^2+γ^2)
  have hx := (had grh q hq χ hp R 0 hRpos).2.2
  have hks : Summable k := by simpa only [zero_sub, neg_sq] using hx.1
  have hke : (∑' γ, k γ) =
    (D q χ (point R 0)).re + Real.log ((q:ℝ)/Real.pi)/2 + (G ((point R 0+P q χ)/2)).re/2 := by
    simpa only [zero_sub, neg_sq] using hx.2
  have hk : (∑ γ ∈ V, k γ) ≤ 4+Real.log ((q:ℝ)*(2+R))/2 := by
    refine (hks.sum_le_tsum V (fun γ _ => by dsimp [k]; positivity)).trans ?_
    rw [hke]
    have he : (D q χ (point R 0)).re ≤ 2 := by
      apply eu
      dsimp [point]; norm_num; linarith
    have hp' : P q χ = 0 ∨ P q χ = 1 := by dsimp [P]; split <;> simp
    have hg : (G ((point R 0 + P q χ)/2)).re ≤ Real.log (2+R)+3 := by
      simpa only [abs_zero,add_zero] using gb R 0 (P q χ) hR hp'
    have hq' : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
    have hl := Real.log_le_log (show 0 < (q:ℝ)/Real.pi by positivity)
      (div_le_self hq'.le (by linarith [Real.pi_gt_three]))
    rw [Real.log_mul hq'.ne' (by positivity)]
    linarith
  let x := fun u : ℝ => Real.exp u/(N:ℝ)
  let pp := 1+η+(j:ℝ)
  let e := fun u : ℝ => Real.exp (-η*u)-Real.exp (-(5/2)*u)
  let v := fun u : ℝ => Complex.exp ((-84+2*(Real.pi:ℂ)*(θ:ℂ)*Complex.I)*(x u:ℂ))
  let ff := fun (U u : ℝ) => B q χ U η u * ((x u^pp:ℝ):ℂ) * v u
  let packet := fun (γ u : ℝ) => ((e u*x u^pp:ℝ):ℂ)*v u*phase (γ*u)
  have hprofile (γ : ℝ) (hγ : γ ∈ V) : IntegrableOn (packet γ) (Ioi 0) ∧
      ‖∫ u in Ioi (0:ℝ), packet γ u‖ ≤ C N j η/γ^2 := by
    apply prof N j η θ γ hN hj hη hη' hθ
    intro h; have h' := hV γ hγ; rw [h,abs_zero] at h'; linarith
  have hC : 0 ≤ C N j η := by
    have h := (prof N j η θ 1 hN hj hη hη' hθ one_ne_zero).2
    simp only [one_pow, div_one] at h
    exact (norm_nonneg _).trans h
  have diff (u : ℝ) : ff S u - ff R u = ∑ γ ∈ V, (n γ:ℂ)*packet γ u := by
    have hw : Z q χ S u - Z q χ R u = ∑ γ ∈ V, (n γ:ℂ)*phase (γ*u) :=
      shell_difference zeros n R S hRS hfin u
    dsimp only [ff,B]
    push_cast
    calc
      _ = ((e u:ℂ)*((x u^pp:ℝ):ℂ)*v u)*(Z q χ S u-Z q χ R u) := by dsimp only [e]; push_cast; ring
      _ = _ := by
        rw [hw, Finset.mul_sum]; apply Finset.sum_congr rfl; intro γ _
        dsimp only [packet]; push_cast; ring
  exact shell_bound V n (ff S) (ff R) packet _ R _ hC hRpos hV diff hprofile hk
end
end WindowPropagation


