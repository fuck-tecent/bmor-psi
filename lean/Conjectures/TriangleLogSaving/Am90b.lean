import Conjectures.TriangleLogSaving.Am90b.FjSolution

/- Independent proof. The observable depends on the phase only through its
coordinates on the unit circle. Convolve with a product of nonnegative
Fejér kernels, estimating exceptional coordinates with the geometric
sum formula. At continuity points the convolutions converge, so bounded
convergence permits averaging along either family of phase maps.
Averaging each Fourier mode retains precisely the corresponding relations.
Factoring the residual integers gives inclusion of the two relation sets. -/
theorem Conjectures.TriangleLogSaving.Am90b : (
open MeasureTheory in
open scoped Classical in
let IsLogGamma (G : ℂ → ℂ) : Prop :=
  G (1/4) = (Real.log ‖Complex.Gamma (1/4)‖:ℂ) ∧
  ∀ w : ℂ, 0 < w.re → DifferentiableAt ℂ G w ∧ Complex.exp (G w) = Complex.Gamma w

let th (G : ℂ → ℂ) : ℂ → ℂ :=
  fun z => (G (1/4+Complex.I*z/2)-G (1/4-Complex.I*z/2))/(2*Complex.I)
  - z*(Real.log Real.pi:ℂ)/2

let Rr (K : ℕ) : ℂ → ℂ := fun z =>
  let y := z/(2*(Real.pi:ℂ))
  let p := y^(1/2:ℂ)-(K:ℂ)
  let C₀ := if p = 1/4 ∨ p = 3/4 then (1/2:ℂ) else
    Complex.cos (2*(Real.pi:ℂ)*(p^2-p-1/16))/Complex.cos (2*(Real.pi:ℂ)*p)
  (-1:ℂ)^(K-1)*y^(-1/4:ℂ)*C₀

∃ G : ℂ → ℂ, IsLogGamma G ∧
∀ (K Q₀ Q R : ℕ) (S : Finset ℕ) (t L : ℝ),
(∀ p ∈ S, Nat.Prime p ∧ p ≤ Q₀) →
Q₀ ≤ Q → Q < R → R^2 ≤ K →
let ell := 2 * Real.sqrt t
2 * Real.pi * (K:ℝ)^2 ≤ t →
t + ell < 2 * Real.pi * ((K:ℝ)+1)^2 →
let h := Real.log (t / (2 * Real.pi)) / 2
let u := L - 2*h
Real.log (2 * Real.pi) - 3/10 ≤ u →
(∀ m : ℕ, 2 ≤ m →
  u ∉ Set.Icc (2*((m:ℝ)-1)*h - 2*(m:ℝ)*Real.log 16)
    (2*((m:ℝ)-1)*h + (m:ℝ)/2)) →
let X := Fin (K+1) → ℝ
let μ : Measure X := volume.restrict (Set.Icc (0:X) (fun _ => 1))
let v := fun n p : ℕ => n.factorization p
let angle := fun (q : ℕ) (x : X) (n : ℕ) =>
  let P := (Finset.range (q+1)).filter Nat.Prime
  let r := n / (∏ p ∈ P, p ^ v n p)
  let b := fun j : ℕ => x (Fin.ofNat (K+1) j)
  2 * Real.pi * ((∑ p ∈ P, (v n p : ℝ) * b p) +
    if r = 1 then 0 else b r)
let twist := fun (d : ℕ → ℕ → ℝ) (n : ℕ) =>
  ∑ p ∈ S, if v n p ≥ 2 then d p (v n p) else 0
let F := fun (a : ℕ → ℝ) (z : ℂ) => Rr K z +
  ∑ n ∈ Finset.Icc 1 K,
    2 * Complex.cos (th G z + (a n : ℂ) - z * (Real.log n : ℂ)) /
      (Real.sqrt n : ℂ)
let roots := fun a => {z : ℂ | t < z.re ∧ z.re < t + ell ∧
  |L * z.im| ≤ 2 ∧ F a z = 0}
let cut := fun y : ℝ => if |y| ≤ 1 then (1:ℝ) else
  if |y| < 2 then Real.cos (Real.pi * (|y|-1)/2)^2 else 0
let w := fun (j : ℕ) (z : ℂ) =>
  let lam := ell / K
  let s := (z.re - (t + ((j:ℝ)+1/2)*lam)) / lam
  let b := if |s| < 1 then Real.cos (Real.pi*s/2)^2 else 0
  ((b * cut (L*z.im) : ℝ) : ℂ) * Complex.exp (Complex.I * L * z)
let off := fun a =>
  ∑ j ∈ Finset.range K,
    let m := fun z => analyticOrderNatAt (F a) z
    let W := ∑ᶠ z ∈ roots a, (m z : ℂ) * w j z
    let D := ∑ᶠ z ∈ roots a, (m z : ℝ) * ‖w j z‖^2
    ‖W‖^2 - D
let obs := fun q d (x : X) => off (angle q x + twist d)
let avg := fun q d => ∫ x, obs q d x ∂μ
let beta := fun d => avg R d - avg Q d
let e := fun u : ℝ => Complex.exp (Complex.I*u)
let I := Finset.Icc 1 K
let row := fun q n j : ℕ =>
 let P := (Finset.range (q+1)).filter Nat.Prime
 let r := n / (∏ p ∈ P, p ^ n.factorization p)
 if j ∈ P then (n.factorization j:ℤ) else if j = r ∧ 1 < r then 1 else 0
let rel := fun (q : ℕ) (k : ℕ → ℤ) => ∀ j ∈ I, (∑ n ∈ I, k n * row q n j) = 0

let O := fun (x : X) => off (fun n => 2*Real.pi*x (Fin.ofNat (K+1) n))
let dot := fun (k : ℕ → ℤ) (a : ℕ → ℝ) => ∑ n ∈ I, (k n:ℝ)*a n
let coeff := fun (k : ℕ → ℤ) => ∫ x : X, (O x:ℂ) *
 e (-2*Real.pi*(∑ n ∈ I, (k n:ℝ)*x (Fin.ofNat (K+1) n))) ∂μ
let loc := fun q d (x : X) (i : Fin (K+1)) =>
 (angle q x i.val + twist d i.val)/(2*Real.pi)
(∀ a : ℕ → ℝ, (roots a).Finite ∧ ∀ z ∈ roots a, AnalyticAt ℂ (F a) z ∧
 0 < analyticOrderNatAt (F a) z) →
Measurable O → (∃ B : ℝ, ∀ x, |O x| ≤ B) →
∀ d, (∀ q ∈ ({Q,R} : Finset ℕ), ∀ b ∈ ({0,d} : Finset (ℕ → ℕ → ℝ)),
  ∀ᵐ x ∂μ, ContinuousAt O (loc q b x)) →
let P := fun N : ℕ =>
 ∑ u : Fin K → Fin (2*N+1),
   let k := fun n : ℕ => if h : n-1 < K then ((u ⟨n-1,h⟩).val:ℤ)-N else 0
   let w := ∏ j ∈ I, (1-|(k j:ℝ)|/((N:ℝ)+1))
   if rel R k ∧ ¬ rel Q k then w*(coeff k * (1-e (dot k (twist d)))).re else 0
Filter.Tendsto P Filter.atTop (nhds (beta 0 - beta d))
) := by
  classical
  intro _ th Rr
  obtain ⟨G,hG⟩ := Phase.gamma_exists
  refine ⟨G,hG,?_⟩
  intro K _Q₀ Q R _S t L _hS _hq hqr hr ell _h1 _h2 _h _u _hu _hmid _X _μ _v _angle twist
    _F _roots _cut w off _obs _avg _beta _e _I _row _rel _O _dot _coeff _loc _hroots hm hb d hc _P
  have hrK : R ≤ K := (show R ≤ R^2 from Nat.le_pow (by decide)).trans hr
  have hinv : Phase.Invariant K off := Phase.field_invariant K t ell L w (Rr K) (th G)
  have hz : twist 0 = 0 := by
    funext n
    simp [twist]
  apply (Phase.twist_limit hinv hm hb hqr.le hrK twist hz d hc).congr'
  apply Filter.Eventually.of_forall
  intro N
  simp only [Phase.project,_P]
  refine Finset.sum_congr rfl ?_
  intro u _
  exact if_congr Iff.rfl rfl rfl
