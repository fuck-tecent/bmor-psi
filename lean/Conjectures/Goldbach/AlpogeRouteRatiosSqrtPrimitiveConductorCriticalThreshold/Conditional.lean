import Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrimitiveConductorCriticalThreshold.PerDivisor

namespace RatiosThreshold.Analytic
open MeasureTheory
open scoped Classical
noncomputable section

def FrozenTarget : Prop :=
  GRH → ∀ (η ρ r C₀ B ω ε : ℝ),
      0 < η → η ≤ 1/16 → 0 < ρ → ρ ≤ η/4 →
      1/2 < r → r ≤ 3/2 → 0 < C₀ → 0 ≤ B → 0 < ω → ω ≤ 1/2 → 0 < ε →
    let θ := 8*(η+ρ)
    let A := fun (q : ℕ) (L : ℝ) => C₀*(q : ℝ)^(1-ω+ε)*(1+100*L)^B
    let C := fun η : ℝ =>
      1152*(1+2*72^2)*(120 : ℝ)^28*Real.exp 50*(1+1/(2*η))
    let j := (3/2 : ℝ)*Real.log (r/η)-(r-η)
    let h := 2*(r-η)+5*((3/2)*(r-η)-(r^2-η^2)/2)
    let Danchor := (1+1/(r-1/2))*Real.exp (h+4*j)
    let C₁ := 36*Danchor^2+C η
    let pCoarse := max 6 (9/4+j)
    let kCoarse := max 32 (j+2)
    let s := (1-θ)*(1-ω+ε)+θ*pCoarse
    let b := (1-θ)*B+θ*kCoarse
    let H := fun q : ℕ => 30*Real.log (2*(q : ℝ))+60
    let spectrum := fun y : ℝ => ((1/2+η : ℝ) : ℂ)+(y : ℂ)*Complex.I
    let term := fun (q : ℕ) [NeZero q] =>
      ∫ p : ℝ × ℝ in {p | |p.1| ≤ H q ∧ |p.2| ≤ H q},
        ‖deriv (fun v : ℂ => deriv (fun u : ℂ => F q (spectrum p.1) (spectrum p.2) u v) 0) 0‖
    let X : ℝ := 4000000000000000000
    let κ := Real.sqrt 2/Real.cosh (36*Real.pi*Real.log 26)
    let γ := 1-s-2*η-1/24
    let lossPower := 1-θ-κ
    let a₀ : ℝ := 61/30
    let m := b+5
    let u := max (Real.log (2*X)+a₀) (m/γ)
    let S := (4 : ℝ)^kCoarse*C₁
    let J := Real.exp (21+(pCoarse+100*kCoarse)/2916)/(η*ρ^2) *
      (64*X^(-(3/2)*η)+1/8) * 646 * X^(-(1/24 : ℝ)) *
      S^(θ+κ) * (16/25) * (100 : ℝ)^b * 30^5 *
      Real.exp (γ*(Real.log 2+a₀-u)) * u^m
    0 < γ → 0 < lossPower → C₀ ≤ min S (((3/32)/J)^(1/lossPower)) →
    ∀ N : ℕ, 4000000000000000000 ≤ N →
      let Q := N.divisors.filter (fun q => 13 ≤ q)
      (∀ (q : ℕ) [NeZero q], q ∈ Q →
        let L := Real.log (2*(q : ℝ))
        ∀ z w : ℂ, z.re = 1/2+η → w.re = 1/2+η → |z.im| ≤ H q → |w.im| ≤ H q →
          ∀ a b : ℂ, a.re = 1/2 → b.re = 1/2 → |a.im| ≤ 100*L → |b.im| ≤ 100*L →
            a+b ≠ 1 → ‖E q a b z w‖ ≤ A q L) →
      (N : ℝ)^(2*η)/(N.totient : ℝ) *
        (∑ q ∈ Q, if hq : q = 0 then 0 else @term q ⟨hq⟩) ≤
        3/32

def StripEstimate : Prop :=
  GRH → ∀ (η r : ℝ), 0 < η → η ≤ 1/16 → 1/2 < r → r ≤ 3/2 →
    let j := (3/2 : ℝ)*Real.log (r/η)-(r-η)
    let h := 2*(r-η)+5*((3/2)*(r-η)-(r^2-η^2)/2)
    let D := (1+1/(r-1/2))*Real.exp (h+4*j)
    let C₁ := 36*D^2+1152*(1+2*72^2)*(120 : ℝ)^28*Real.exp 50*(1+1/(2*η))
    let p := max 6 (9/4+j)
    let k := max 32 (j+2)
    ∀ q : ℕ, [h : NeZero q] → 13 ≤ q →
      boxBound q η ((4:ℝ)^k*C₁*(q:ℝ)^p*(1+100*Real.log (2*(q:ℝ)))^k) false

def WeightedMaximum : Prop := ∀ N : ℕ, 0<N → ∀ t : ℝ, 1/2 ≤ t →
  (N:ℝ)/(N.totient:ℝ)*(∑ q ∈ N.divisors.filter (fun q => q % 4≠2), ((q:ℝ)/(N:ℝ))^t)
  ≤ 646*((N:ℝ)/4000000000000000000)^(1/24:ℝ)

def LogMaximum : Prop := ∀ (γ m u₀ : ℝ), 0<γ → 0≤m → 0<u₀ → ∀ x : ℝ, u₀≤x →
  x^m*Real.exp (-γ*x) ≤ (max u₀ (m/γ))^m*Real.exp (-γ*max u₀ (m/γ))

theorem conditional_frozen (strip : StripEstimate) (integrated : CertifiedIntegral)
    (weighted : WeightedMaximum) (maximum : LogMaximum) : FrozenTarget := by
  intro rh η ρ r C₀ B ω ε hη hη' hρ hρ' hr hr' hc hB hω hω' hε
  intro θ A C j h D C₁ p k s b H spectrum term X κ γ loss a₀ m u S J
  intro hγ hl cut N hN Q critical
  have hS := cut.trans (min_le_left ..)
  have small := cut.trans (min_le_right ..)
  have sp : 0<S := hc.trans_le hS
  have htheta : 0≤θ := by dsimp [θ]; positivity
  have htheta' : 0≤1-θ := by dsimp [θ]; linarith
  have pmin : 6≤p := le_max_left .. 
  have kmin : 32≤k := le_max_left ..
  have pp : 0≤p := by linarith
  have kp : 0≤k := by linarith
  have bp : 0≤b := by dsimp [b]; positivity
  have ub : 0<u := by
    apply lt_of_lt_of_le _ (le_max_left ..)
    change 0 < Real.log (2*4000000000000000000)+61/30
    positivity
  have xp : 0 < X := by norm_num [X]
  let Pref := Real.exp (21+(p+100*k)/2916)/(η*ρ^2)*S^(θ+κ)*(16/25)
  have ppref : 0<Pref := by dsimp [Pref]; positivity
  have jp : 0<J := by dsimp [J]; positivity
  obtain ⟨hs,ht⟩ := exponents hη hη' hρ hρ' hω' hε pmin
  let f : ℕ → ℝ := fun q => if hq : q=0 then 0 else @integral η q ⟨hq⟩
  have vanish : ∀ q ∈ N.divisors, q % 4=2 → f q=0 := by
    intro q _ hm
    have hn : q≠0 := by omega
    letI : NeZero q := ⟨hn⟩
    simp [f,hn]
    exact vanishing_integral η q hm
  have bound : ∀ q ∈ N.divisors, 13≤q → q % 4≠2 →
      f q ≤ Pref*C₀^loss*(1+100*Real.log (2*(N:ℝ)))^b*((1+height N)^5-1)*
        (64*(q:ℝ)^(s-(3/2)*η)+(1/8)*(q:ℝ)^s) := by
    intro q hd hq _
    have nz : q≠0 := by omega
    letI : NeZero q := ⟨nz⟩
    have hqQ : q∈Q := Finset.mem_filter.mpr ⟨hd,hq⟩
    have wide := strip rh η r hη hη' hr hr' q hq
    have line := critical q hqQ
    have z := pointwise_from_strip integrated rh hη hη' hρ hρ' hc hS hB hω hω' hε pp kp q hq line wide
    apply uniform_divisor (s:=s) (v:=(3/2)*η) (by omega) (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd))
      ppref.le hc.le bp
    simp [f,nz]
    apply z.trans
    apply le_of_eq
    change Real.exp 21/η*(64*(q:ℝ)^(-(3/2)*η)+1/8)*
      (Real.exp ((p+100*k)/2916)*C₀^loss*S^(θ+κ)*(q:ℝ)^s*(1+100*Real.log (2*(q:ℝ)))^b)/
      ρ^2*(16/25)*((1+height q)^5-1) = _
    dsimp only [Pref]
    rw [Real.exp_add, neg_mul]
    ring
  have hnreal : X ≤ (N:ℝ) := by dsimp [X]; exact_mod_cast hN
  have final := assemble_from_pointwise N X Pref C₀ loss (2*η) s ((3/2)*η) b γ
    (by norm_num [X]) hnreal ppref.le hc.le hl (by positivity) hs ht bp hγ (by rfl)
    f vanish bound (weighted N (by omega)) maximum
  have J_eq : Pref*(64*X^(-((3/2)*η))+1/8)*646*X^(-(1/24:ℝ))*100^b*30^5*
      Real.exp (γ*(Real.log 2+61/30-u))*u^(b+5) = J := by
    dsimp only [Pref,J,m,a₀]
    rw [neg_mul]; ring
  apply final
  · exact J_eq.symm ▸ jp
  · exact J_eq.symm ▸ small

end
end RatiosThreshold.Analytic
