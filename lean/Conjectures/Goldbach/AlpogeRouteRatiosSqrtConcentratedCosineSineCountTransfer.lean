import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedConjugateZeroMultiplicity
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedZeroKernelDerivative
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedCosineSineCountTransfer.Abel
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedCosineSineCountTransfer.Waves
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedCosineSineCountTransfer.Finite
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedCosineSineCountTransfer.Combine

open CountTransfer

set_option maxHeartbeats 1600000 in
theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedCosineSineCountTransfer : (by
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
    let Cmom := fun (q N : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
        (j : ℕ) (R η θ : ℝ) =>
      (J q N χ j R η θ+J q N (star χ) j R η θ)/2
    let Smom := fun (q N : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
        (j : ℕ) (R η θ : ℝ) =>
      (J q N χ j R η θ-J q N (star χ) j R η θ)/(2*Complex.I)
    let momentBase := fun j : ℕ => (j.factorial : ℝ)/(84 : ℝ)^(j+1)
    let A := fun j : ℕ => (j : ℝ)+1+5/2
    let Q := fun j k : ℕ =>
      (A j)^2*momentBase (j+k)+(2*A j+1)*91*momentBase (j+k+1)+91^2*momentBase (j+k+2)
    let simple := fun (N j : ℕ) => Real.log (N : ℝ)*momentBase j+momentBase (j+1)
    let B := fun (N j : ℕ) =>
      (5/2 : ℝ)*(1/(N : ℝ))^(j+1)*Real.exp (-84/(N : ℝ))+2*Q j 0
    let C := fun (N j : ℕ) =>
      2*(Real.log (N : ℝ)*Q j 0+Q j 1+2*(A j*momentBase j+91*momentBase (j+1)))
    let H := fun (N j : ℕ) (η θ γ : ℝ) =>
      ∫ u : ℝ in Set.Ioi (0 : ℝ),
        let x := Real.exp u/(N : ℝ)
        let rate := (84 : ℂ)-2*(Real.pi : ℂ)*(θ : ℂ)*Complex.I
        (((1-Real.exp (-(5/2-η)*u))*x^(j+1) : ℝ) : ℂ)*
          Complex.exp (-rate*(x : ℂ))*Complex.exp (((γ*u : ℝ) : ℂ)*Complex.I)
    let cap := fun (N j : ℕ) (γ : ℝ) =>
      if γ = 0 then momentBase j else min (momentBase j) (B N j/γ^2)
    let rateCap := fun (N j : ℕ) (γ : ℝ) =>
      if γ = 0 then simple N j else min (simple N j) (C N j/γ^2)
    let symCount := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (R t : ℝ) =>
      ∑' γ : ℝ, if |γ| ≤ t then (m q χ R γ : ℝ) else 0
    let asymCount := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (R t : ℝ) =>
      ∑' γ : ℝ, if |γ| ≤ t then
        if 0 < γ then (m q χ R γ : ℝ) else if γ < 0 then -(m q χ R γ : ℝ) else 0
      else 0
    let allowance := fun (N j : ℕ) (R : ℝ) (D : ℝ → ℝ) =>
      abs (D R)*cap N j R+(∫ t in (0 : ℝ)..R, abs (D t)*rateCap N j t)
    GRH → ∀ (q N j : ℕ) [NeZero q], 3 ≤ q → 2 ≤ N →
      ∀ (χ ψ : DirichletCharacter ℂ q), χ.IsPrimitive → ψ.IsPrimitive →
        χ (-1 : ZMod q) = 1 → ψ (-1 : ZMod q) = -1 →
      ∀ (R η θ : ℝ), 0 ≤ R → 0 < η → η ≤ 1/16 → |θ| ≤ 1 →
        let Dcos := fun t : ℝ => symCount q χ R t-symCount q ψ R t
        let Dsin := fun t : ℝ => asymCount q χ R t-asymCount q ψ R t
        let scaled := (((N : ℝ)^η : ℝ) : ℂ)
        ‖scaled*(Cmom q N χ j R η θ-Cmom q N ψ j R η θ)‖ ≤
          allowance N j R Dcos+
            (N : ℝ)^(-1/2 : ℝ)*Real.Gamma ((j : ℝ)+1/2)/(84 : ℝ)^((j : ℝ)+1/2) ∧
        ‖scaled*(Smom q N χ j R η θ-Smom q N ψ j R η θ)‖ ≤ allowance N j R Dsin) := by
  classical
  intro GRH point G P M D K m Z B T sinc w W J Cmom Smom momentBase A Q simple b C H
    cap rateCap symCount asymCount allowance _ q N j _ hq hN χ ψ hχ hψ he ho R η θ hR hη hη' hθ
    Dcos Dsin scaled
  let S := (finite_zeros hq χ hχ R).toFinset ∪ (finite_zeros hq ψ hψ R).toFinset
  have hx : ∀ i ∈ S, |i| ∈ Set.Icc 0 R := by
    intro i hi
    simp only [S, Finset.mem_union,Set.Finite.mem_toFinset,Set.mem_setOf_eq] at hi
    exact ⟨abs_nonneg _,hi.elim And.right And.right⟩
  have hout (ξ : DirichletCharacter ℂ q) (hξ : ξ = χ ∨ ξ = ψ) (i : ℝ) (hi : i ∉ S) :
      m q ξ R i = 0 := by
    simp only [S,Finset.mem_union,Set.Finite.mem_toFinset,Set.mem_setOf_eq,not_or] at hi
    rcases hξ with rfl | rfl
    · exact if_neg hi.1
    · exact if_neg hi.2
  have both (ξ : DirichletCharacter ℂ q) (hp : ξ.IsPrimitive) (hξ : ξ = χ ∨ ξ = ψ)
      (a : ℝ) (ha : 0 ≤ a) (hpa : (P q ξ).re = a) :
      scaled * J q N ξ j R η θ =
        (∑ i ∈ S, (m q ξ R i : ℂ)*H N j η θ i) + rest N j η θ a ∧
      scaled * J q N (star ξ) j R η θ =
        (∑ i ∈ S, (m q ξ R i : ℂ)*H N j η θ (-i)) + rest N j η θ a := by
    have hcj := Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedConjugateZeroMultiplicity
      q hq ξ hp
    have hz (u : ℝ) : Z q ξ R u =
        ∑ i ∈ S, (m q ξ R i : ℂ)*ParityMomentTransport.phase i u := by
      apply tsum_eq_sum
      intro i hi
      rw [hout ξ hξ i hi,Nat.cast_zero,zero_mul]
    have hs (u : ℝ) : Z q (star ξ) R u =
        ∑ i ∈ S, (m q ξ R i : ℂ)*ParityMomentTransport.phase (-i) u := by
      rw [show Z q (star ξ) R u = star (Z q ξ R u) from hcj.2.2.2.2 R u,hz,star_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp [ParityMomentTransport.phase,← Complex.exp_conj]
    have hpa' : (P q (star ξ)).re = a := by
      rw [show P q (star ξ) = P q ξ from hcj.2.1,hpa]
    constructor
    · rw [← hpa]
      exact decompose (j:=j) (θ:=θ) hN hη hη' (hpa.symm ▸ ha) S (m q ξ R) id (Z q ξ R) hz
    · rw [← hpa']
      exact decompose (j:=j) (θ:=θ) hN hη hη' (hpa'.symm ▸ ha) S (m q ξ R) (fun i => -i)
        (Z q (star ξ) R) hs
  obtain ⟨h1,h2⟩ := both χ hχ (.inl rfl) 0 le_rfl (by simp [P,he])
  obtain ⟨h3,h4⟩ := both ψ hψ (.inr rfl) 1 zero_le_one (by norm_num [P,ho])
  have pair := combine S (m q χ R) (m q ψ R) (H N j η θ) _ _ _ _ _ _ scaled h1 h2 h3 h4
  let d := fun i => (m q χ R i : ℝ) - (m q ψ R i : ℝ)
  have dc : Dcos = fun t => ∑ i ∈ S, if |i| ≤ t then d i else 0 := by
    funext t
    dsimp only [Dcos,symCount]
    rw [tsum_eq_sum (s:=S) (fun i hi => by simp [hout χ (.inl rfl) i hi]),
      tsum_eq_sum (s:=S) (fun i hi => by simp [hout ψ (.inr rfl) i hi]),
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : |i| ≤ t <;> simp [h,d]
  have ds : Dsin = fun t => ∑ i ∈ S, if |i| ≤ t then d i * sgn i else 0 := by
    funext t
    dsimp only [Dsin,asymCount]
    rw [tsum_eq_sum (s:=S) (fun i hi => by simp [hout χ (.inl rfl) i hi]),
      tsum_eq_sum (s:=S) (fun i hi => by simp [hout ψ (.inr rfl) i hi]),
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : |i| ≤ t
    · rcases lt_trichotomy i 0 with hi|hi|hi
      · simp [h,d,sgn,hi,not_lt.mpr hi.le,sub_eq_add_neg,add_comm]
      · simp [hi,d,sgn]
      · simp [h,d,sgn,hi]
    · simp [h]
  have hk := Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedZeroKernelDerivative
    N j η θ hN hη hη' hθ
  obtain ⟨hc',hs'⟩ := half_bounds (H N j η θ) (cap N j) (rateCap N j) hk.1 hk.2
    (by intro t; simp [cap]) (by intro t; simp [rateCap])
  have hm : Measurable (rateCap N j) := by
    apply Measurable.ite (measurableSet_singleton (0:ℝ)) measurable_const
    fun_prop
  have ht : ∃ L : ℝ, ∀ t, rateCap N j t ≤ L := by
    refine ⟨simple N j,fun t => ?_⟩
    dsimp only [rateCap]
    split <;> simp
  constructor
  · dsimp only [Cmom]
    rw [pair.1,dc]
    exact (norm_add_le _ _).trans (add_le_add
      (abel hR S (fun i => |i|) d hx _ hc'.1 (cap N j) (rateCap N j) hm ht
        (hc'.2.1 R) hc'.2.2)
      (rest_bound hN hη hη'))
  · dsimp only [Smom]
    rw [pair.2,ds]
    exact abel hR S (fun i => |i|) (fun i => d i * sgn i) hx _ hs'.1
      (cap N j) (rateCap N j) hm ht (hs'.2.1 R) hs'.2.2
