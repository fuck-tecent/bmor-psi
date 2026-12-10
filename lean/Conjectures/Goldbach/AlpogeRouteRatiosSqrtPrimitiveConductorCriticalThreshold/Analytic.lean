import Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrimitiveConductorCriticalThreshold.Vanishing
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrimitiveConductorCriticalThreshold.InterpolationLoss
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrimitiveConductorCriticalThreshold.Assembly
open MeasureTheory
open scoped Classical
namespace RatiosThreshold.Analytic
noncomputable section

def ζq := fun (q : ℕ) (s : ℂ) => riemannZeta s * ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s))

def Aq := fun (q : ℕ) (a b c d : ℂ) => ∏' p : ℕ, if Nat.Prime p ∧ ¬ p ∣ q then ((1 - (p : ℂ) ^ (-c - d)) * (1 - (p : ℂ) ^ (-a - d) - (p : ℂ) ^ (-b - c) + (p : ℂ) ^ (-c - d))) / ((1 - (p : ℂ) ^ (-a - d)) * (1 - (p : ℂ) ^ (-b - c))) else 1

def Zq := fun (q : ℕ) (a b c d : ℂ) => ζq q (a + b) * ζq q (c + d) / (ζq q (a + d) * ζq q (b + c)) * Aq q a b c d

def prim := fun (q : ℕ) [NeZero q] => Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)

def Me := fun (q : ℕ) [NeZero q] (e : ℕ) => ((prim q).filter (fun χ => χ (-1 : ZMod q) = (-1 : ℂ) ^ e)).card

def Xqe := fun (q e : ℕ) (s : ℂ) => ((q : ℂ) / (Real.pi : ℂ)) ^ (1 / 2 - s) * Complex.Gamma ((1 - s + (e : ℂ)) / 2) / Complex.Gamma ((s + (e : ℂ)) / 2)

def Hq := fun (q : ℕ) [NeZero q] (a b : ℂ) => (Me q 0 : ℂ) * Xqe q 0 a * Xqe q 0 b + (Me q 1 : ℂ) * Xqe q 1 a * Xqe q 1 b

def invq : ℕ → ℂ → ℂ := fun q z => if z=1 then 0 else (ζq q z)⁻¹

def Bq := fun (q : ℕ) (a b s t : ℂ) =>
      ζq q (s+t) * invq q (a+t) * invq q (b+s) * Aq q a b s t

def regularMain := fun (q : ℕ) [NeZero q] (a b s t : ℂ) =>
      ((prim q).card : ℂ) * ζq q (a+b) * Bq q a b s t +
        Hq q a b * ζq q (2-a-b) * Bq q (1-b) (1-a) s t

def GRH := ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
      0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1/2

def R := fun (q : ℕ) [NeZero q] (a b s t : ℂ) =>
      ∑ χ ∈ prim q, χ.LFunction a * (star χ).LFunction b /
        (χ.LFunction s * (star χ).LFunction t)

def E := fun (q : ℕ) [NeZero q] (a b s t : ℂ) => R q a b s t-regularMain q a b s t

def sinc : ℝ → ℝ := fun x =>
      if x=1 then 1 else Real.sin (Real.pi*(x-1))/(Real.pi*(x-1))

def w : ℝ → ℂ := fun x => ((Real.exp (20*(1-x))*(sinc x)^2 : ℝ) : ℂ)

def W : ℂ → ℂ → ℂ := fun s t =>
      Complex.Gamma (s+1/2) * Complex.Gamma (t+1/2) /
      Complex.Gamma (s+t+1) * mellin w (s+t+1)

def signedH := fun (q : ℕ) [NeZero q] (a b : ℂ) =>
      (Me q 0 : ℂ)*Xqe q 0 a*Xqe q 0 b-(Me q 1 : ℂ)*Xqe q 1 a*Xqe q 1 b

def signedR := fun (q : ℕ) [NeZero q] (a b s t : ℂ) =>
      ∑ χ ∈ prim q, χ (-1 : ZMod q) *
        (χ.LFunction a * (star χ).LFunction b / (χ.LFunction s * (star χ).LFunction t))

def F := fun (q : ℕ) [NeZero q] (s t u v : ℂ) =>
      let a := s+u
      let b := t+v
      W s t * (signedR q a b s t -
        ((Me q 0 : ℂ)-(Me q 1 : ℂ))*ζq q (a+b)*Bq q a b s t -
        signedH q a b * ζq q (2-a-b) * Bq q (1-b) (1-a) s t)

def CertifiedIntegral : Prop :=
  GRH → ∀ (η C₀ C₁ B ω ε : ℝ), 0 < η → η ≤ 1/16 → 0 < C₀ → 0 < C₁ →
      0 ≤ B → 0 < ω → ω ≤ 1/2 → 0 < ε → ∀ (q : ℕ) [NeZero q], 3 ≤ q →
      let L := Real.log (2*(q : ℝ))
      let A := C₀*(q : ℝ)^(1-ω+ε)*(1+100*L)^B
      let U := C₁*(q : ℝ)^11*(4+400*L)^10
      let point : ℝ → ℂ := fun y => ((1/2+η : ℝ) : ℂ)+(y : ℂ)*Complex.I
      ∀ Height : ℝ, 0 ≤ Height → Height ≤ 90*L →
      let Box : Set (ℝ × ℝ) := {p | |p.1| ≤ Height ∧ |p.2| ≤ Height}
      (∀ s t : ℂ, s.re = 1/2+η → t.re = 1/2+η → |s.im| ≤ Height → |t.im| ≤ Height →
        ∀ a b : ℂ, a.re = 1/2 → b.re = 1/2 → |a.im| ≤ 100*L → |b.im| ≤ 100*L →
          a+b ≠ 1 → ‖E q a b s t‖ ≤ A) →
      (∀ s t : ℂ, s.re = 1/2+η → t.re = 1/2+η → |s.im| ≤ Height → |t.im| ≤ Height →
        ∀ a b : ℂ, |a.re-1/2| ≤ 1/8 → |b.re-1/2| ≤ 1/8 →
          |a.im| ≤ 100*L → |b.im| ≤ 100*L → a+b ≠ 1 → ‖E q a b s t‖ ≤ U) →
      ∀ ρ : ℝ, 0 < ρ → ρ ≤ η/4 →
        let δ := η+ρ
        let I := A^(1-8*δ)*U^(8*δ)*(max 1 (U/A))^(Real.sqrt 2/Real.cosh (36*Real.pi*L))
        let G := fun p : ℝ × ℝ =>
          ‖deriv (fun v : ℂ => deriv (fun u : ℂ => F q (point p.1) (point p.2) u v) 0) 0‖
        MeasureTheory.IntegrableOn G Box ∧
          (∫ p in Box, G p) ≤ Real.exp 21/η * (64*(q : ℝ)^(-(3/2)*η)+1/8) *
            I/ρ^2 * (16/25) * ((1+Height)^5-1)

def height (q : ℕ) : ℝ := 30*Real.log (2*(q:ℝ))+60
def point (η y : ℝ) : ℂ := ((1/2+η : ℝ):ℂ)+(y:ℂ)*Complex.I
def integral (η : ℝ) (q : ℕ) [NeZero q] : ℝ :=
  ∫ x : ℝ × ℝ in {x | |x.1| ≤ height q ∧ |x.2| ≤ height q},
    ‖deriv (fun v : ℂ => deriv (fun u : ℂ => F q (point η x.1) (point η x.2) u v) 0) 0‖
def boxBound (q : ℕ) [NeZero q] (η A : ℝ) (critical : Bool) : Prop :=
  ∀ z w : ℂ, z.re=1/2+η → w.re=1/2+η → |z.im|≤height q → |w.im|≤height q →
  ∀ a b : ℂ, (if critical then a.re=1/2 else |a.re-1/2|≤1/8) →
  (if critical then b.re=1/2 else |b.re-1/2|≤1/8) →
  |a.im|≤100*Real.log (2*(q:ℝ)) → |b.im|≤100*Real.log (2*(q:ℝ)) →
  a+b≠1 → ‖E q a b z w‖≤A

theorem pointwise_from_strip (certified : CertifiedIntegral) (rh : GRH)
    {η ρ C₀ S B ω ε p k : ℝ} (hη : 0<η) (hη' : η≤1/16) (hρ : 0<ρ) (hρ' : ρ≤η/4)
    (hc : 0<C₀) (hS : C₀≤S) (hB : 0≤B) (hω : 0<ω) (hω' : ω≤1/2) (hε : 0<ε)
    (hp : 0≤p) (hk : 0≤k) (q : ℕ) [NeZero q] (hq : 13≤q) :
    let L := Real.log (2*(q:ℝ))
    let y := 1+100*L
    let d := 1-ω+ε
    let θ := 8*(η+ρ)
    let κ := sideExponent (Real.log 26)
    let A := C₀*(q:ℝ)^d*y^B
    let U := S*(q:ℝ)^p*y^k
    boxBound q η A true → boxBound q η U false →
    integral η q ≤ Real.exp 21/η*(64*(q:ℝ)^(-(3/2)*η)+1/8)*
      (Real.exp ((p+100*k)/2916)*C₀^(1-θ-κ)*S^(θ+κ)*
      (q:ℝ)^((1-θ)*d+θ*p)*y^((1-θ)*B+θ*k))/ρ^2*(16/25)*((1+height q)^5-1) := by
  intro L y d θ κ A U line strip
  have qp : 0 < (q:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hq
  have Lge : Real.log 26 ≤ L := Real.log_le_log (by norm_num) (by exact_mod_cast (show 26≤2*q by omega))
  have Ltwo := log26_ge_two.trans Lge
  have yp : 0<y := by dsimp [y]; linarith
  have sp := hc.trans_le hS
  have up : 0<U := by dsimp [U]; positivity
  let Z := (q:ℝ)^11*(4+400*L)^10
  have zp : 0<Z := by dsimp [Z]; positivity
  have Ueq : U/Z*(q:ℝ)^11*(4+400*L)^10 = U := by dsimp [Z]; field_simp
  have hh : 0 ≤ height q := by change 0 ≤ 30*L+60; linarith
  have hh' : height q ≤ 90*L := by change 30*L+60 ≤ 90*L; linarith
  have rule := certified rh η C₀ (U/Z) B ω ε hη hη' hc (div_pos up zp) hB hω hω' hε q
    (by omega) (height q) hh hh'
  change _ → (_ → _) at rule
  have strip' : boxBound q η (U/Z*(q:ℝ)^11*(4+400*L)^10) false := Ueq.symm ▸ strip
  have out := (rule line strip' ρ hρ hρ').2
  change integral η q ≤ Real.exp 21/η*(64*(q:ℝ)^(-(3/2)*η)+1/8)*
    (A^(1-θ)*(U/Z*(q:ℝ)^11*(4+400*L)^10)^θ*
      (max 1 ((U/Z*(q:ℝ)^11*(4+400*L)^10)/A))^(sideExponent L))/ρ^2*(16/25)*((1+height q)^5-1) at out
  rw [Ueq] at out
  apply out.trans
  have heightpos : 0 ≤ (1+height q)^5-1 := sub_nonneg.mpr (one_le_pow₀ (by linarith))
  have hi := interpolant_bound (q := (q:ℝ)) (by exact_mod_cast hq) hS hc
    (show 0≤d by dsimp [d]; linarith) hB hp hk (θ := θ)
  gcongr
end
end RatiosThreshold.Analytic
