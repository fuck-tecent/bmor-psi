import Conjectures.Goldbach.KcTargetThm12Existence.StrongMomentMask

open scoped BigOperators

namespace KcThm26.CM.MomentParams

open Classical ChowlaRMC ChowlaRUON

noncomputable section

theorem c7_explicit_moment (P : CM.MomentParams) (G : Vertex → Prop) (n : ℕ) :
    (∑ γ ∈ (Fintype.piFinset (fun _ : Fin (n + 1) => P.states.filter G)).filter
        (fun γ => (γ ⟨0, Nat.succ_pos _⟩).1 = (1, 0) ∧
          (γ ⟨n, Nat.lt_succ_self _⟩).1 = (1, 0) ∧
          (∀ j : Fin n,
            let u := γ j.castSucc
            let u' := γ j.succ
            let d := Nat.gcd u.2 u'.2
            (u.2 / d) ∈ P.active ∧ (u'.2 / d) ∈ P.active ∧ P.D ≤ d ∧ d < 2 * P.D ∧
              (d : ℤ) ∣ (u.1.1 * u'.1.2 - u.1.2 * u'.1.1)) ∧
          (∀ p : ℕ, p ∈ Finset.univ.biUnion (fun j : Fin (n + 1) => (γ j).2.primeFactors) →
            ∀ j₁ j₂ : Fin (n + 1),
              p ∣ (γ j₁).2 → p ∣ (γ j₂).2 →
                (p : ℤ) ∣ ((γ j₁).1.1 * (γ j₂).1.2 - (γ j₁).1.2 * (γ j₂).1.1))),
        (P.κ : ℂ) *
          (∏ p ∈ Finset.univ.biUnion (fun j : Fin (n + 1) => (γ j).2.primeFactors),
            (((1 : ℝ) / ((p : ℝ) + 1)) : ℂ)) *
          (∏ j : Fin n, P.edge (γ j.castSucc) (γ j.succ))) =
      P.maskedMoment (fun u => G u.val) n := by
  refine Eq.trans ?_ (P.maskedMoment_filtered_states G n).symm
  refine Finset.sum_congr ?_ fun γ _ => rfl
  ext γ
  constructor
  · intro h
    obtain ⟨hγ, hstart, hfinish, hedges, hlines⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨hγ, ⟨hstart, hfinish, hedges⟩, hlines⟩
  · intro h
    obtain ⟨hγ, ⟨hstart, hfinish, hedges⟩, hlines⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨hγ, hstart, hfinish, hedges, hlines⟩

theorem c7_named_moment (P : CM.MomentParams) (G : Vertex → Prop) (n : ℕ)
    (S : Finset Vertex) (A : Finset ℕ) (V κ : ℝ) (H : ℤ → ℕ → ℕ → ℂ)
    (hS : S = P.states.filter G) (hA : A = P.active)
    (hV : V = CM.VV P.lam P.H P.Jp) (hκ : κ = P.κ)
    (hH : H = ChowlaRUON.Hrel P.ψ P.level P.Y) :
    (∑ γ ∈ (Fintype.piFinset (fun _ : Fin (n + 1) => S)).filter
        (fun γ => (γ ⟨0, Nat.succ_pos _⟩).1 = (1, 0) ∧
          (γ ⟨n, Nat.lt_succ_self _⟩).1 = (1, 0) ∧
          (∀ j : Fin n,
            let u := γ j.castSucc
            let u' := γ j.succ
            let d := Nat.gcd u.2 u'.2
            (u.2 / d) ∈ A ∧ (u'.2 / d) ∈ A ∧ P.D ≤ d ∧ d < 2 * P.D ∧
              (d : ℤ) ∣ (u.1.1 * u'.1.2 - u.1.2 * u'.1.1)) ∧
          (∀ p : ℕ, p ∈ Finset.univ.biUnion (fun j : Fin (n + 1) => (γ j).2.primeFactors) →
            ∀ j₁ j₂ : Fin (n + 1),
              p ∣ (γ j₁).2 → p ∣ (γ j₂).2 →
                (p : ℤ) ∣ ((γ j₁).1.1 * (γ j₂).1.2 - (γ j₁).1.2 * (γ j₂).1.1))),
        (κ : ℂ) *
          (∏ p ∈ Finset.univ.biUnion (fun j : Fin (n + 1) => (γ j).2.primeFactors),
            (((1 : ℝ) / ((p : ℝ) + 1)) : ℂ)) *
          (∏ j : Fin n,
            let u := γ j.castSucc
            let u' := γ j.succ
            let d := Nat.gcd u.2 u'.2
            let b := u.2 / d
            let a := u'.2 / d
            let detw : ℤ := u.1.1 * u'.1.2 - u.1.2 * u'.1.1
            (((1 : ℝ) / (((P.Jn + 1 : ℝ) ^ P.k) * V) * ((P.D : ℝ) / (d : ℝ)) *
              P.η ((a : ℝ) / (P.Y : ℝ)) * P.η ((b : ℝ) / (P.Y : ℝ))) : ℂ) *
              H ((-detw) / (d : ℤ)) a b)) = P.maskedMoment (fun u => G u.val) n := by
  subst S A V κ H
  exact P.c7_explicit_moment G n

end

end KcThm26.CM.MomentParams
