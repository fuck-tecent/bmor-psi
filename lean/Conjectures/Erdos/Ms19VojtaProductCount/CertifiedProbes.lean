import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part015Lattice

/-
Adapted from OpenAI, openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
Modified for the published arithmetic libraries and explicit proof terms.
-/

-- Probe Parameters

section

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction

open Real (exp log)

set_option maxHeartbeats 2000000 in

structure ProbeParameters where

  σ : OAI.NumberTheory.ABC.Scale

  s : ℕ
  s_lo : 10 ^ 6 ≤ s
  s_hi : s ≤ σ.S

  K : ℝ
  K_lo : exp (exp (exp σ.S)) ≤ K
  n_lo : exp K ≤ σ.n

  H : ℝ
  H_lo : exp (exp σ.n) ≤ H

  star : Fin σ.N

  prime : Fin σ.N → ℕ
  prime_prime : ∀ i, i ≠ star → (prime i).Prime
  prime_distinct : ∀ i j, i ≠ star → j ≠ star → i ≠ j → prime i ≠ prime j
  prime_lo : ∀ i, i ≠ star → exp (-400 * (σ.n * σ.B)) * H ≤ log (prime i)
  prime_hi : ∀ i, i ≠ star → log (prime i) ≤ exp (-399 * (σ.n * σ.B)) * H

def ProbeParameters.X (P : ProbeParameters) : ℝ := P.σ.n * P.σ.B

def ProbeParameters.prec (P : ProbeParameters) (T : ℕ) : ℕ :=
  ⌊exp (-10 * P.X) * T⌋₊

end OAI.NumberTheory.EffectiveVojta.Obstruction

end
end
end

-- Certified Probes

section

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction

open Filter
open Real (exp log)

structure Inputs (P : ProbeParameters) where
  Axis : Type
  [axisFin : Fintype Axis]
  [axisDec : DecidableEq Axis]
  [axisNe : Nonempty Axis]
  Q : ℕ
  two_le_Q : 2 ≤ Q
  power_two : ∃ l : ℕ, Q = 2 ^ l
  card_le_Q : Fintype.card Axis ≤ Q
  n_mult : Q ^ 2 ∣ P.σ.n
  z : Fin P.σ.N → Axis → ℤ
  small : ∀ x, |(z P.star x : ℝ)| ≤ exp (2 * P.H / P.K)
  tiny : ∀ i, i ≠ P.star → ∀ x, |(z i x : ℝ)| ≤ exp (exp (-390 * P.X) * P.H)
  sim : ∀ i, i ≠ P.star → ∀ x, (P.prime i : ℤ) ^ P.s ∣ z i x - z P.star x

instance projectCertifiedProbesInputs_axisFin : (fun {α : Sort _} (_ : α) => α) @Inputs.axisFin := @Inputs.axisFin
instance projectCertifiedProbesInputs_axisDec : (fun {α : Sort _} (_ : α) => α) @Inputs.axisDec := @Inputs.axisDec
instance projectCertifiedProbesInputs_axisNe : (fun {α : Sort _} (_ : α) => α) @Inputs.axisNe := @Inputs.axisNe

structure Probes (P : ProbeParameters) (T : ℕ) where
  Row : Type
  Col : Type
  [rowFin : Fintype Row]
  [colFin : Fintype Col]
  [rowDec : DecidableEq Row]
  [colDec : DecidableEq Col]
  [rowNe : Nonempty Row]
  [colNe : Nonempty Col]
  aspect : log (Fintype.card Row) ≤ P.σ.n + log (Fintype.card Col)
  probe : Fin P.σ.N → Bool → Matrix Row Col ℤ
  small : ∀ a r c, |(probe P.star a r c : ℝ)| ≤ exp (3 * T * P.H)
  tiny : ∀ i, i ≠ P.star → ∀ a r c,
    |(probe i a r c : ℝ)| ≤ exp (exp (-160 * P.X) * T * P.H)
  gain : ∃ (e : ℝ) (d : ℤ), d ≠ 0 ∧
    (∀ r c, |(probe P.star false r c : ℝ)| ≤ exp e) ∧
    (∀ r c, d ∣ probe P.star true r c) ∧
    e + P.σ.zeta * T * P.H ≤ log |(d : ℝ)|
  sim : ∀ i, i ≠ P.star → ∀ r c, (P.prime i : ℤ) ^ P.prec T ∣
    (probe i false r c - probe i true r c) -
      (probe P.star false r c - probe P.star true r c)

instance projectCertifiedProbesProbes_rowFin : (fun {α : Sort _} (_ : α) => α) @Probes.rowFin := @Probes.rowFin
instance projectCertifiedProbesProbes_colFin : (fun {α : Sort _} (_ : α) => α) @Probes.colFin := @Probes.colFin
instance projectCertifiedProbesProbes_rowDec : (fun {α : Sort _} (_ : α) => α) @Probes.rowDec := @Probes.rowDec
instance projectCertifiedProbesProbes_colDec : (fun {α : Sort _} (_ : α) => α) @Probes.colDec := @Probes.colDec
instance projectCertifiedProbesProbes_rowNe : (fun {α : Sort _} (_ : α) => α) @Probes.rowNe := @Probes.rowNe
instance projectCertifiedProbesProbes_colNe : (fun {α : Sort _} (_ : α) => α) @Probes.colNe := @Probes.colNe

def Inputs.Certified {P : ProbeParameters} (w : Inputs P) {T : ℕ} (d : Probes P T)
    (p : ℕ) [Fact p.Prime] : Prop :=
  OAI.NumberTheory.ABC.HasCert
    (fun i x => (w.z i x : OAI.NumberTheory.ABC.Witt.W p P.s (ZMod p)))
    (fun i a => (d.probe i a).map Int.cast)
    false P.star
    (P.σ.Cstar * T * (p : ℝ) ^ (P.s - 1))
    (P.σ.rho * T * (p : ℝ) ^ (P.s - 1))

def Inputs.GivesProbes {P : ProbeParameters} (w : Inputs P) : Prop :=
  ∃ growth : ℕ, ∃ᶠ T : ℕ in atTop,
    ∃ d : Probes P T,
      Fintype.card d.Row ≤ T ^ growth ∧
      Fintype.card d.Col ≤ T ^ growth ∧
      ∃ᶠ p : ℕ in atTop,
        ∃ _ : Fact p.Prime, w.Certified d p

def ProbeObstruction : Prop :=
  ∀ (P : ProbeParameters) (w : Inputs P), ¬ w.GivesProbes

end OAI.NumberTheory.EffectiveVojta.Obstruction

end
end
end
