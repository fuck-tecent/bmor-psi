import Conjectures.ArxivProblems.UniqueModulus.FormalStepsBridge
import Conjectures.ArxivProblems.UniqueModulus.FormalDomainsBounds
import Conjectures.ArxivProblems.UniqueModulus.FormalReductionBoundary
import Conjectures.ArxivProblems.UniqueModulus.FormalLayersStatement

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Robert Renneson, Fonollosa's minimum-modulus conjecture
for unique multiset sums, github.com/sidequestbob/fonollosa-minimum-modulus
at e6ccf3cfecc7f4f59521d5d495be477a24771944.
Ported to 4.36.0 with explicit parameters, local resource limits,
and regrouped dependencies for this proof.
-/

section
-- Fonollosa
namespace Fonollosa

open Finset Research.Modulus Research.Modulus.SignedRows
open FormalCenters FormalExchange FormalSteps

theorem injective_classification : InjectiveBaseTheorem := by
  intro M A pos hn short valid inj
  let _ : NeZero M := ⟨pos.ne'⟩
  have board : Board A := ⟨valid,fun _ hb _ ha e => inj hb ha e⟩
  change BasicForms A
  by_contra miss
  have noFour := no_four_of_nonbasic board short miss
  have few := (centers_of_no_four board short noFour).2
  obtain ⟨_,_,ne,hc,range⟩ := two_required board hn short miss
  exact FormalDomains.two_centers board short few ne hc range

theorem classification {M : ℕ} {A : Finset (ZMod M)}
    (pos : 0 < M) (hn : 6 ≤ A.card) (short : M < 2^A.card) :
    Valid A ↔ BinaryForm A ∨ EvenException A :=
  classification_iff injective_classification pos hn short

theorem lower_bound : MinimumConjecture :=
  minimum_from_injective injective_classification

theorem min_modulus :
    ∀ n M : ℕ, 2 ≤ n → 0 < M → M < 2^n - 2^(Nat.log 2 n) →
      ∀ A : Finset (ZMod M), A.card = n →
        ¬ (∀ w : ZMod M → ℕ, (∑ a ∈ A, w a) = A.card →
          (∑ a ∈ A, (w a : ZMod M) * a) = (∑ a ∈ A, a) → ∀ a ∈ A, w a = 1) := by
  intro n M hn hm lt A size h
  apply lower_bound n M hn hm lt A size
  intro w length total
  exact h w length (by simpa only [nsmul_eq_mul] using total)

end Fonollosa
end

-- A second multiset is exactly a weight vector violating uniqueness.
theorem Conjectures.ArxivProblems.UniqueModulus : (by
  classical
  exact
    ∀ n N : ℕ, 2 ≤ n → 0 < N → N < 2^n-2^(Nat.log 2 n) → ∀ A : Finset (ZMod N), A.card=n → ∃ f : ZMod N → ℕ, (∑ x ∈ A, f x)=n ∧ (∑ x ∈ A, (f x : ZMod N)*x)=(∑ x ∈ A, x) ∧ ∃ x ∈ A, f x ≠ 1) := by
  intro n N hn hN hlt A hA
  by_contra h
  apply Fonollosa.min_modulus n N hn hN hlt A hA
  intro w hw hsum a ha
  by_contra hwne
  exact h ⟨w, hw.trans hA, hsum, a, ha, hwne⟩
