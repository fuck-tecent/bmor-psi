import Mathlib
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedPairedMeanSquareLoss
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedPrincipalMomentLower

/-!
# From a certified matching to a net lower bound

Sum the paired square estimate over the relevant conductors before applying
the budget. Evenness supplies exactly the factor two in the final step.
We use the Goldbach project's paired mean-square loss and stardustlc666's
principal moment lower bound (2d7b8ea4e), both from the imports above.
-/

namespace MeanSquareBridge

private lemma even_totient (N : ℕ) (he : Even N) : 2*N.totient ≤ N := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    obtain ⟨k, rfl⟩ := even_iff_two_dvd.mp he
    by_cases hk : k = 0
    · simp [hk]
    rcases Nat.even_or_odd k with h|h
    · rw [Nat.totient_two_mul_of_even h]
      exact Nat.mul_le_mul_left 2 (ih k (by omega) h)
    · rw [Nat.totient_two_mul_of_odd h]
      exact Nat.mul_le_mul_left 2 (Nat.totient_le k)

private lemma scalar {n φ u v e b m : ℝ} (hn : 0 < n) (hf : 0 < φ)
    (he : 0 ≤ e) (hhalf : 2*φ ≤ n)
    (hm : 19/30 ≤ Real.pi/8 * m)
    (hcost : e*b ≤ 11/20*n) (hsum : 0 ≤ 4*b + u*v) :
    1/6 ≤ Real.pi/8*n/φ*m + u/φ*(e/4)*v := by
  apply (mul_le_mul_iff_left₀ hf).mp
  have hmain := mul_le_mul_of_nonneg_right hm hn.le
  have hsum' := mul_nonneg he hsum
  have hid : (Real.pi/8*n/φ*m + u/φ*(e/4)*v)*φ =
      Real.pi/8*m*n + e/4*(u*v) := by field_simp
  rw [hid]
  linarith only [hhalf, hmain, hcost, hsum']

end MeanSquareBridge

open MeanSquareBridge

theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedMeanSquareNetBridge : (by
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
    let prim := fun (q : ℕ) [NeZero q] =>
      Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)
    let realForm := fun (q N : ℕ) [NeZero q] (R η θ : ℝ) =>
      (1-|θ|) * ∑ χ ∈ prim q, (χ (-1 : ZMod q)).re *
        ∑ j ∈ Finset.range 65,
          let x := Complex.exp (-((Real.pi*θ : ℝ) : ℂ)*Complex.I)*J q N χ j R η θ
          let y := Complex.exp (((Real.pi*θ : ℝ) : ℂ)*Complex.I)*J q N χ (64-j) R η (-θ)
          (Nat.choose 64 j : ℝ)*(‖x+y‖^2-‖x-y‖^2)
    let Pmain := fun N : ℕ =>
      (Real.pi/8)*(N : ℝ)/(N.totient : ℝ)*
        (∫ u : ℝ in Set.Ioi (0 : ℝ), u^2*(w u).re)
    let R := fun (q : ℕ) (η : ℝ) =>
      80*Real.log (2*(q : ℝ))+440+(2 : ℝ)^40*Real.sqrt (2*(q : ℝ))/η^2
    let E := fun (N : ℕ) (η : ℝ) =>
      (N : ℝ)^(2*η)/(N.totient : ℝ)*(Real.exp 84/4)*
        (∑ q ∈ N.divisors.filter (fun q => 3 ≤ q),
          if hq : q = 0 then 0 else
            ∫ θ : ℝ in Set.Icc (-1 : ℝ) 1, @realForm q N ⟨hq⟩ (R q η) η θ)
    let Jn := fun (q N : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
        (j : ℕ) (R η θ : ℝ) =>
      (((N : ℝ)^η : ℝ) : ℂ)*J q N χ j R η θ
    let wj := fun (ρ : ℝ) (j : ℕ) =>
      (Nat.choose 64 j : ℝ)*ρ^(2*(j : ℝ)-64)
    let avg := fun (f : ℝ → ℂ) =>
      ∫ θ : ℝ in Set.Icc (-1 : ℝ) 1, (1-|θ|)*‖f θ‖^2
    let valid := fun (q : ℕ) [NeZero q]
        (pairs : Finset (DirichletCharacter ℂ q × DirichletCharacter ℂ q)) =>
      (∀ v ∈ pairs, ∀ u ∈ pairs, v.1 = u.1 ∨ v.2 = u.2 → v = u) ∧
        (∀ v ∈ pairs, v.1 ∈ prim q ∧ v.2 ∈ prim q ∧
          v.1 (-1 : ZMod q) = 1 ∧ v.2 (-1 : ZMod q) = -1)
    let cost := fun (q N : ℕ) [NeZero q] (η ρ : ℝ)
        (pairs : Finset (DirichletCharacter ℂ q × DirichletCharacter ℂ q)) =>
      let rest := (prim q \ pairs.image Prod.fst) \ pairs.image Prod.snd
      let Jfixed := fun χ j => Jn q N χ j (R q η) η
      let lossD := ∑ v ∈ pairs, ∑ j ∈ Finset.range 65, wj ρ j*
        avg (fun θ => Jfixed v.1 j θ-Jfixed v.2 j θ)
      let lossA := ∑ v ∈ pairs, ∑ j ∈ Finset.range 65, 2*wj ρ j*
        (avg (Jfixed v.1 j)+avg (Jfixed v.2 j))
      let lossU := ∑ χ ∈ rest, ∑ j ∈ Finset.range 65, wj ρ j*avg (Jfixed χ j)
      Real.sqrt (lossD*lossA)+lossU
    let wholeCost := fun (N : ℕ) (η : ℝ) (ρ : ℕ → ℝ)
        (pairs : (q : ℕ) → Finset (DirichletCharacter ℂ q × DirichletCharacter ℂ q)) =>
      Real.exp 84 * ∑ q ∈ N.divisors.filter (fun q => 3 ≤ q),
        if hq : q = 0 then 0 else @cost q N ⟨hq⟩ η (ρ q) (pairs q)
    let certified := fun (N : ℕ) (η : ℝ) (ρ : ℕ → ℝ)
        (pairs : (q : ℕ) → Finset (DirichletCharacter ℂ q × DirichletCharacter ℂ q)) =>
      (∀ q ∈ N.divisors.filter (fun q => 3 ≤ q), 0 < ρ q) ∧
      (∀ (q : ℕ) [NeZero q], q ∈ N.divisors.filter (fun q => 3 ≤ q) → valid q (pairs q)) ∧
      wholeCost N η ρ pairs ≤ (11/20 : ℝ)*(N : ℝ)
    GRH → ∀ (N : ℕ), 4000000000000000000 ≤ N → Even N →
      ∀ η : ℝ, (2 : ℝ)^(-24 : ℝ) ≤ η → η ≤ 1/16 →
      ∀ (ρ : ℕ → ℝ)
        (pairs : (q : ℕ) → Finset (DirichletCharacter ℂ q × DirichletCharacter ℂ q)),
        certified N η ρ pairs → 1/6 ≤ Pmain N+E N η) := by
  classical
  intro GRH point G P M D K m Z B T sinc w W J prim realForm Pmain R E Jn wj avg
    valid cost wholeCost certified grh N hN hEven η hη hη' ρ pairs hc
  obtain ⟨hρ,hvalid,hbudget⟩ := hc
  have hn : 0 < N := by omega
  have hn' : 0 < (N : ℝ) := by exact_mod_cast hn
  have hf : 0 < (N.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hn
  have hhalf : 2*(N.totient : ℝ) ≤ (N : ℝ) := by exact_mod_cast even_totient N hEven
  have heta : 0 < η := lt_of_lt_of_le (by positivity) hη
  have hm : 19/30 ≤ Real.pi/8 * (∫ u : ℝ in Set.Ioi (0 : ℝ), u^2*(w u).re) :=
    Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedPrincipalMomentLower
  let s := N.divisors.filter (fun q => 3 ≤ q)
  let C := fun q : ℕ => if hq : q = 0 then (0:ℝ) else @cost q N ⟨hq⟩ η (ρ q) (pairs q)
  let V := fun q : ℕ => if hq : q = 0 then (0:ℝ) else
    ∫ θ : ℝ in Set.Icc (-1 : ℝ) 1, @realForm q N ⟨hq⟩ (R q η) η θ
  have hlocal (q : ℕ) (hqs : q ∈ s) : 0 ≤ 4*C q + (N : ℝ)^(2*η)*V q := by
    have hq : 3 ≤ q := (Finset.mem_filter.mp hqs).2
    have hne : q ≠ 0 := by omega
    let _ : NeZero q := ⟨hne⟩
    have hr : 0 ≤ R q η := by
      have hq₃ : (3:ℝ) ≤ q := by exact_mod_cast hq
      have hl : 0 ≤ Real.log (2*(q : ℝ)) := Real.log_nonneg (by linarith)
      unfold R
      positivity
    obtain ⟨hu, hp⟩ := hvalid q hqs
    dsimp only [C,V]
    rw [dif_neg hne, dif_neg hne]
    exact Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedPairedMeanSquareLoss
      grh q N hq (by omega) (R q η) η (ρ q) hr heta hη' (hρ q hqs) (pairs q) hu hp
  have hsum := Finset.sum_nonneg hlocal
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  exact scalar hn' hf (Real.exp_pos 84).le hhalf hm hbudget hsum
