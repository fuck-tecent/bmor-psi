import Conjectures.Goldbach.KcShiftThm115RTupleAverage.DyadicMoment
import Conjectures.Goldbach.KcShiftThm115RTupleAverage.Obstruction
import Conjectures.Goldbach.KcShiftThm115RTupleAverage.Parameters

set_option maxHeartbeats 1200000 in
theorem Conjectures.Goldbach.KcShiftThm115RTupleAverage :
let dq := fun (k : ℕ) (B : ℝ) (Q : ℝ) (a : ℕ) => ∃ f : Fin k → ℕ, (∀ i : Fin k, Nat.Prime (f i)) ∧ (∀ i : Fin k, 2 * (Real.log Q) ^ ((7 : ℝ) ^ (i : ℕ) * B) < (f i : ℝ) ∧ (f i : ℝ) ≤ 4 * (Real.log Q) ^ ((7 : ℝ) ^ (i : ℕ) * B)) ∧ a = ∏ i : Fin k, f i; let dset := fun (k : ℕ) (B : ℝ) (Q : ℝ) => @Finset.filter ℕ (dq k B Q) (Classical.decPred (dq k B Q)) (Finset.range (Nat.ceil (4 ^ k * (Real.log Q) ^ (((7 : ℝ) ^ (k : ℕ) - 1) * B / 6)) + 1)); let piQ := fun (Q : ℝ) => ((Finset.range (Nat.floor Q + 1)).filter Nat.Prime).card; ∀ (r : ℕ) [NeZero r], 1 ≤ r →
  let tup := fun (k : ℕ) (B Q : ℝ) => @Finset.filter (Fin r → ℕ) (fun a => Function.Injective a) (Classical.decPred _) (Fintype.piFinset (fun _ : Fin r => dset k B Q)); let nu := fun (N : ℤ) (a : Fin r → ℕ) (p : ℕ) => ((@Finset.filter ℕ (fun u : ℕ => Nat.Coprime u p ∧ (∏ i : Fin r, ((a i : ℤ) * (u : ℤ) + N)) % (p : ℤ) = 0) (Classical.decPred _) (Finset.range p)).card : ℝ); let Sab := fun (N : ℤ) (a : Fin r → ℕ) => ∏' p : ℕ, if Nat.Prime p then (1 - nu N a p / ((p : ℝ) - 1)) * (1 - 1 / (p : ℝ)) ^ (-(r : ℝ)) else 1; let Psi := fun (Q : ℝ) (N : ℤ) (a : Fin r → ℕ) => (1 / (((piQ (2 * Q) : ℝ) - (piQ Q : ℝ)))) * ∑ q ∈ (Finset.Icc (Nat.floor Q + 1) (Nat.floor (2 * Q))).filter Nat.Prime, if (∀ i : Fin r, Nat.Prime (((a i : ℤ) * (q : ℤ) + N).toNat)) then ∏ i : Fin r, Real.log ((a i : ℝ) * (q : ℝ) + (N : ℝ)) else 0; let cntq := fun (Q : ℝ) (N : ℤ) (a : Fin r → ℕ) => @Finset.filter ℕ (fun q : ℕ => Nat.Prime q ∧ Q < (q : ℝ) ∧ (q : ℝ) ≤ 2 * Q ∧ ∀ i : Fin r, Nat.Prime (((a i : ℤ) * (q : ℤ) + N).toNat)) (Classical.decPred _) (Finset.Icc (Nat.floor Q + 1) (Nat.floor (2 * Q)));   ∀ k : ℕ, 2 * r + 5 ≤ k → ∀ γ : ℝ, 0 < γ → γ < ((k : ℝ) - 4) / 4 - (r : ℝ) / 2 →
    ∃ B₁ : ℝ, 2 ≤ B₁ ∧ ∀ B : ℝ, B₁ ≤ B → ∀ N : ℤ, N ≠ 0 → Even N →
      ∃ C : ℝ, 0 < C ∧ ∃ Q₀ : ℝ, 3 ≤ Q₀ ∧ ∀ Q : ℝ, Q₀ ≤ Q →
        ((1 / ((dset k B Q).card : ℝ) ^ r) * ∑ a ∈ tup k B Q, |Psi Q N a - Sab N a| ≤ C * (Real.log Q) ^ (-γ)) ∧
        (γ ≤ 1 → ∃ E : Finset (Fin r → ℕ), E ⊆ tup k B Q ∧
          ((E.card : ℝ) ≤ C * ((dset k B Q).card : ℝ) ^ r * (Real.log Q) ^ (-(γ / 2))) ∧
          ∀ a ∈ tup k B Q, a ∉ E →
            |(((cntq Q N a).card : ℝ)) - Sab N a * (((piQ (2 * Q) : ℝ) - (piQ Q : ℝ))) / (Real.log Q) ^ r| ≤
              C * (Real.log Q) ^ (-(γ / 2)) * (((piQ (2 * Q) : ℝ) - (piQ Q : ℝ))) / (Real.log Q) ^ r) := by
  classical
  intro dq dset piQ r inst hr tup nu Sab Psi cntq k hk γ hγ hgap
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
  obtain ⟨θ,ζ,ι,ϱ,C,E,hp,hs⟩ := KcShiftTuple.tupleParameters hr hk hγ hgap
  let β := ((2-C-E/2)+(-(↑(n+1:ℕ):ℝ)/2-γ))/2
  have hβ : 2-C-E/2 < β := by dsimp [β]; linarith
  have hgap' : β+(n+1:ℕ)/2 < -γ := by dsimp [β]; linarith
  have hβ0 : β ≤ 0 := by have := Nat.cast_nonneg (α:=ℝ) (n+1); linarith
  let κ := 2*((n:ℝ)+γ+3)
  have hκ : 0 < κ := by dsimp [κ]; positivity
  let B₀ := 2*max 0 (KcShiftSharp.B0parS (1/11) C E ζ ζ ι ϱ k)
  let B₁ := max 2 (max B₀ (20+κ+(k:ℝ)))
  refine ⟨B₁,le_max_left _ _,?_⟩
  intro B hB N hN hne
  have hB2 : 2 ≤ B := (le_max_left _ _).trans hB
  have hB₀ : B₀ ≤ B := (le_max_left _ _).trans ((le_max_right _ _).trans hB)
  have hBd : 20+κ+(k:ℝ) ≤ B := (le_max_right _ _).trans ((le_max_right _ _).trans hB)
  obtain ⟨A,hA,hm⟩ := KcShiftTuple.tuple_average_at_parameters (by omega : 1 ≤ k)
    hp hB2 hB₀ hBd hβ hβ0 hgap' hκ (by dsimp [κ]; linarith)
    (by dsimp [κ]; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) n]) hN hne
  exact KcShiftTuple.count_from_mean (n+1) k hB2 hN hA hm
