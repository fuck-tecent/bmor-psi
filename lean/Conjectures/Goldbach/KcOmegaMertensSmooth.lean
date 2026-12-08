import Conjectures.Goldbach.KcOmegaMertensSmooth.Bounds
import Conjectures.Goldbach.KcOmegaMertensSmooth.MertensInputs

open Finset Real Filter KcSmooth
open scoped BigOperators Topology
noncomputable section

theorem Conjectures.Goldbach.KcOmegaMertensSmooth : (by
  classical
  exact
    ∀ R : ℝ, 0 < R → ∃ K3 : ℝ, 1 ≤ K3 ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      let L : ℝ := Real.log x
      let L2 : ℝ := Real.log L
      let pR : ℕ := sInf {p : ℕ | Nat.Prime p ∧ R < (p:ℝ)}
      let Rp : ℝ := (R + (pR:ℝ)) / 2
      ∀ b : ℤ, b ≠ 0 → (Int.natAbs b : ℝ) ≤ x →
        let varpi : ℕ := if Even b then 0 else 1
        let sb : ℝ := ∑ p ∈ (Int.natAbs b).primeFactors.filter (fun p => 2 < p), 1/(p:ℝ)
        let m : ℝ := L2 - sb
        let tp : ℕ → ℝ := fun p => if p = 2 then (if Odd b then 1/2 else 0) else if 2 < p ∧ ¬ ((p:ℤ) ∣ b) then ((p:ℝ)-1)/((p:ℝ)*((p:ℝ)-2)) else 0
        let rho : ℕ → ℝ := fun d => ∏ p ∈ d.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)
        let rfun : ℕ → ℝ := fun d => if Nat.Coprime d (Int.natAbs b) ∧ Even (b * (d:ℤ)) then rho d else 0
        let rfl : ℕ → ℝ := fun d => (if Squarefree d then 1 else 0) * rfun d
        let Mr : (ℕ → ℝ) → ℕ → Finset ℕ → ℝ := fun w rr S => ∑ d ∈ S, if 1 ≤ d ∧ ArithmeticFunction.cardFactors d = rr then w d / (d:ℝ) else 0
        ∀ r' : ℕ, (r':ℝ) ≤ R * m →
        let r : ℕ := r' + varpi
        let T : ℝ := m^r' / (Nat.factorial r' : ℝ)
        let rng : Finset ℕ := Finset.range (Nat.floor ((3 * x)^(r:ℝ)) + 1)
        let D1 : Finset ℕ := rng.filter (fun e => ∀ p ∈ e.primeFactors, (p:ℝ) ≤ x)
        (Mr rfl r D1 ≤ K3 * T) ∧
        (∀ X1 u : ℝ, x^(1/2:ℝ) ≤ X1 → X1 ≤ 3 * x → 2 ≤ u → u ≤ L^(1/2:ℝ) →
          let D2 : Finset ℕ := rng.filter (fun e => X1^(1 - 1/u) ≤ (e:ℝ) ∧ ∀ p ∈ e.primeFactors, (p:ℝ) ≤ X1^(1/u))
          Mr rfl r D2 ≤ K3 * Real.exp (-u) * T) ∧
        (∀ γ : ℝ, 0 < γ → γ ≤ 1/2 → ∀ V : Finset ℕ, (∀ p ∈ V, Nat.Prime p ∧ Odd p ∧ (p:ℝ) ≤ x ∧ ¬ ((p:ℤ) ∣ b)) → γ * (m + 2) ≤ ∑ p ∈ V, tp p →
          let D3 : Finset ℕ := rng.filter (fun e => (∀ p ∈ e.primeFactors, (p:ℝ) ≤ x) ∧ ∀ p ∈ V, ¬ (p ∣ e))
          Mr rfl r D3 ≤ K3 * Real.exp (-γ * (r':ℝ)) * T) ∧
        ((∀ p : ℕ, Nat.Prime p → (p:ℝ) ≤ R → (p:ℤ) ∣ b) →
          (Mr rfun r D1 ≤ K3 * T) ∧
          (∀ X1 u : ℝ, x^(1/2:ℝ) ≤ X1 → X1 ≤ 3 * x → 2 ≤ u → u ≤ L^(1/2:ℝ) →
            let D2 : Finset ℕ := rng.filter (fun e => X1^(1 - 1/u) ≤ (e:ℝ) ∧ ∀ p ∈ e.primeFactors, (p:ℝ) ≤ X1^(1/u))
            Mr rfun r D2 ≤ K3 * Real.exp (-u) * T) ∧
          (∀ γ : ℝ, 0 < γ → γ ≤ 1 - R / Rp → ∀ V : Finset ℕ, (∀ p ∈ V, Nat.Prime p ∧ Odd p ∧ (p:ℝ) ≤ x ∧ ¬ ((p:ℤ) ∣ b)) → γ * (m + 2) ≤ ∑ p ∈ V, tp p →
            let D3 : Finset ℕ := rng.filter (fun e => (∀ p ∈ e.primeFactors, (p:ℝ) ≤ x) ∧ ∀ p ∈ V, ¬ (p ∣ e))
            Mr rfun r D3 ≤ K3 * Real.exp (-γ * (r':ℝ)) * T))) := by
  classical
  intro R hR
  let P : ℕ := sInf {p : ℕ | Nat.Prime p ∧ R < (p : ℝ)}
  have hP : Nat.Prime P ∧ R < (P : ℝ) := prime_next R
  let U : ℝ := (R+(P : ℝ))/2
  have hU : 0 < U := by dsimp [U]; linarith [hP.2]
  have hRU : R < U := by dsimp [U]; linarith [hP.2]
  have hUP : U < (P : ℝ) := by dsimp [U]; linarith [hP.2]
  obtain ⟨Θ, hΘ, hΘ1, hgap⟩ := rankin_gap U (P : ℝ) hU hUP
  obtain ⟨c1, hc1, hmass⟩ := tp_mertens_upper
  obtain ⟨c2, hc2, hlog⟩ := tp_log_mertens_upper
  obtain ⟨xm, hmlower⟩ := m_uniform_lower
  let C := max c1 c2
  have hC : 1 ≤ C := hc1.trans (le_max_left _ _)
  let K := max 1 (boundConst R U Θ (3*C))
  have hev : ∀ᶠ x : ℝ in atTop, 16 ≤ x ∧ xm ≤ x ∧
      1 ≤ Real.log (Real.log x) ∧
      (∀ p : ℕ, (P : ℝ) ≤ (p : ℝ) → ∀ a : ℝ, 0 ≤ a →
        a ≤ 2/Real.sqrt (Real.log x) → rankin a p ≤ Real.exp 1 →
          rankin a p*U ≤ Θ*(p : ℝ)) := by
    filter_upwards [eventually_ge_atTop (16 : ℝ), eventually_ge_atTop xm,
      (tendsto_log_atTop.comp tendsto_log_atTop).eventually (eventually_ge_atTop (1 : ℝ)),
      tendsto_log_atTop.eventually hgap] with x hx hxm hz hg
    exact ⟨hx, hxm, hz, hg⟩
  obtain ⟨x0, hx0⟩ := Filter.eventually_atTop.1 hev
  refine ⟨K, le_max_left _ _, x0, ?_⟩
  intro x hx
  dsimp only
  intro b hb hbx r' hr
  obtain ⟨hx16, hxm, hz, hg⟩ := hx0 x hx
  have hm : 0 < Real.log (Real.log x)-divisorReciprocal b := by
    have h := hmlower x hxm b hb hbx
    linarith
  let mk (flat : Bool)
      (hsmall : flat = false → ∀ p : ℕ, Nat.Prime p → (p : ℝ) ≤ R → (p : ℤ) ∣ b) : Setup :=
    { flat := flat, b := b, R := R, U := U, Θ := Θ, C := C,
      m := Real.log (Real.log x)-divisorReciprocal b, x := x, P := (P : ℝ),
      hb := hb, hR := hR, hU := hU, hRU := hRU, hΘ := hΘ, hΘ1 := hΘ1,
      hC := hC, hm := hm, hx := hx16,
      hsum := by
        have h := hmass x (by linarith) b hb hbx
        have he : primes x = primeSet x := rfl
        rw [he]
        exact h.trans (by dsimp [C]; linarith [le_max_left c1 c2]),
      hlog := by
        intro y hy
        have h := hlog y hy b
        have he : primes y = primeSet y := rfl
        rw [he]
        exact h.trans (mul_le_mul_of_nonneg_right (le_max_right c1 c2)
          (Real.log_nonneg (by linarith))),
      hmin := by
        intro hf p hp ht
        exact next_le_of_tp (hsmall hf) hp ht,
      hgap := hg }
  let rng := Finset.range (Nat.floor ((3*x)^((r'+vp b : ℕ) : ℝ))+1)
  let DT := mk true (by intro h; cases h)
  have hKT : DT.K ≤ K := by
    change boundConst R U Θ (3*C) ≤ max 1 (boundConst R U Θ (3*C))
    exact le_max_right _ _
  have ht := DT.all_bounds K hKT r' (by simpa [DT, mk, divisorReciprocal, oddDivisors] using hr) rng
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [DT, mk, rng, mr, weight, fwgt, rwgt, rho, vp, divisorReciprocal, oddDivisors] using ht.1
  · simpa [DT, mk, rng, mr, weight, fwgt, rwgt, rho, vp, divisorReciprocal, oddDivisors] using ht.2.1
  · simpa [DT, mk, rng, mr, weight, fwgt, rwgt, rho, tp, vp, divisorReciprocal, oddDivisors] using ht.2.2
  · intro hsmall
    let DF := mk false (fun _ => hsmall)
    have hKF : DF.K ≤ K := by
      change boundConst R U Θ (3*C) ≤ max 1 (boundConst R U Θ (3*C))
      exact le_max_right _ _
    have hf := DF.all_bounds K hKF r' (by simpa [DF, mk, divisorReciprocal, oddDivisors] using hr) rng
    simpa [DF, mk, rng, mr, weight, fwgt, rwgt, rho, tp, vp, U, P,
      divisorReciprocal, oddDivisors] using hf
