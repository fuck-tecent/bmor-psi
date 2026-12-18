import Mathlib
import Conjectures.BenGreen.U4Agreement.Forward
import Conjectures.BenGreen.U4Agreement.Reverse2

theorem Conjectures.BenGreen.U4Agreement : (by
  classical
  exact
    ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
    let success := fun (n m : ℕ) (a : (Fin n → ZMod p) → Fin m → ZMod p) =>
      let V := Fin n → ZMod p
      let ok := fun z : V × (Fin 3 → V) =>
        (List.ofFn z.2).foldr (fun u g x => g (x+u) - g x) a z.1 = 0
      ((Finset.univ.filter ok).card : ℝ) / (p : ℝ)^(4*n)
    let hit := fun (n m : ℕ) (a : (Fin n → ZMod p) → Fin m → ZMod p)
        (Q : Fin m → MvPolynomial (Fin n) (ZMod p)) =>
      ((Finset.univ.filter (fun x => ∀ i, a x i = MvPolynomial.eval x (Q i))).card : ℝ) / (p : ℝ)^n
    let agr := fun d D : ℝ => ∀ (n m : ℕ) (a : (Fin n → ZMod p) → Fin m → ZMod p),
      ∃ Q : Fin m → MvPolynomial (Fin n) (ZMod p), (∀ i, (Q i).totalDegree ≤ 2) ∧ d * (success n m a)^D ≤ hit n m a Q
    let inv := fun c C : ℝ =>
    ∀ n : ℕ,
    let V := Fin n → ZMod p
    let N := (p : ℝ)^n
    ∀ f : V → ℂ, (∀ x, ‖f x‖ ≤ 1) →
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    let D := fun h : Fin (3+1) → V => (List.ofFn h).foldr (fun u g x => g x * star (g (x+u))) f
    δ^(2^(3+1) : ℕ) ≤ ((((p : ℂ)^(n))^(3+2 : ℕ))⁻¹ * ∑ x : V, ∑ h : Fin (3+1) → V, D h x).re →
    ∃ ψ : MvPolynomial (Fin n) (ZMod p), ψ.totalDegree ≤ 3 ∧
    c * δ^C ≤ ‖((p : ℂ)^n)⁻¹ * ∑ x : V, f x * ZMod.stdAddChar (-(MvPolynomial.eval x ψ))‖
    (∀ c C : ℝ, 0 < c → 0 < C → inv c C → agr (c^4) (5*C/4)) ∧
    (∀ A c : ℝ, 1 ≤ A → 0 < c → c ≤ 1 →
    (∀ n : ℕ,
    let V := Fin n → ZMod p
    let N := (p : ℝ)^n
    ∀ f : V → ℂ, (∀ x, ‖f x‖ ≤ 1) →
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    let D := fun h : Fin (2+1) → V => (List.ofFn h).foldr (fun u g x => g x * star (g (x+u))) f
    δ^(2^(2+1) : ℕ) ≤ ((((p : ℂ)^(n))^(2+2 : ℕ))⁻¹ * ∑ x : V, ∑ h : Fin (2+1) → V, D h x).re →
    ∃ ψ : MvPolynomial (Fin n) (ZMod p), ψ.totalDegree ≤ 2 ∧
    c * δ^A ≤ ‖((p : ℂ)^n)⁻¹ * ∑ x : V, f x * ZMod.stdAddChar (-(MvPolynomial.eval x ψ))‖) →
    ∀ d E : ℝ, 0 < d → d ≤ 1 → 0 < E → agr d E →
    ∀ n : ℕ,
    let V := Fin n → ZMod p
    let N := (p : ℝ)^n
    ∀ f : V → ℂ, (∀ x, ‖f x‖ ≤ 1) →
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    let D := fun h : Fin (3+1) → V => (List.ofFn h).foldr (fun u g x => g x * star (g (x+u))) f
    δ^(2^(3+1) : ℕ) ≤ ((((p : ℂ)^(n))^(3+2 : ℕ))⁻¹ * ∑ x : V, ∑ h : Fin (3+1) → V, D h x).re →
    ∃ ψ : MvPolynomial (Fin n) (ZMod p), ψ.totalDegree ≤ 3 ∧
    c * (d * δ^(256*E))^(120*A) ≤ ‖((p : ℂ)^n)⁻¹ * ∑ x : V, f x * ZMod.stdAddChar (-(MvPolynomial.eval x ψ))‖)) := by
  intro p _ hp5
  dsimp only
  refine ⟨?_, ?_⟩
  · intro c C hc hC hinv n m a
    obtain ⟨Q, hQdeg, hQhit⟩ :=
      Conjectures.BenGreen.U4AgreementAux.forward_transfer hp5 c C hc hC hinv n m a
    refine ⟨Q, hQdeg, ?_⟩
    convert hQhit using 2
  · intro A c hA hc0 hc1 hinv2 d E hd0 hd1 hE0 hagr n f hf δ hδ0 hδ1 hU4
    have hagr' : ∀ (n' m' : ℕ) (a : (Fin n' → ZMod p) → Fin m' → ZMod p),
        let V := Fin n' → ZMod p
        let ok := fun z : V × (Fin 3 → V) =>
          (List.ofFn z.2).foldr (fun u g x => g (x + u) - g x) a z.1 = 0
        ∃ Q : Fin m' → MvPolynomial (Fin n') (ZMod p), (∀ i, (Q i).totalDegree ≤ 2) ∧
          d * (((Finset.univ.filter ok).card : ℝ) / (p : ℝ) ^ (4 * n')) ^ E ≤
            ((Finset.univ.filter (fun x => ∀ i, a x i = MvPolynomial.eval x (Q i))).card : ℝ) /
              (p : ℝ) ^ n' := by
      intro n' m' a
      obtain ⟨Q, hQdeg, hQhit⟩ := hagr n' m' a
      refine ⟨Q, hQdeg, ?_⟩
      convert hQhit using 2
    exact Conjectures.BenGreen.U4AgreementAux.reverse_transfer
      hp5 A c hA hc0 hc1
      (fun n' f' hf' δ' hδ0' hδ1' hU3' => hinv2 n' f' hf' δ' hδ0' hδ1' hU3')
      d E hd0 hd1 hE0 hagr' n f hf δ hδ0 hδ1 hU4
