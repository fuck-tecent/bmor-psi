import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaCertifiedSearch :
    (∀ {I O : Type} [Primcodable I] [Primcodable O]
      (check : I → O → ℕ → Bool),
      Computable (fun p : I × (O × ℕ) => check p.1 p.2.1 p.2.2) →
      ∃ solve : I →. O, Partrec solve ∧ ∀ i : I,
        ((solve i).Dom ↔ ∃ o : O, ∃ n : ℕ, check i o n = true) ∧
        (∀ o : O, o ∈ solve i → ∃ n : ℕ, check i o n = true)) := by
  intro I O _ _ check computableCheck
  let test (i : I) (n : ℕ) : Option O :=
    (Encodable.decode (α := O × ℕ) n).bind fun p =>
      cond (check i p.1 p.2) (some p.1) none
  refine ⟨fun i => Nat.rfindOpt (test i), ?_, ?_⟩
  · apply Partrec.rfindOpt
    apply Computable.bind_decode_iff.mpr
    exact Computable.cond computableCheck (.comp .option_some (.comp .fst .snd)) (.const none)
  · intro i
    have verified (n : ℕ) (o : O) (ho : o ∈ test i n) : ∃ m, check i o m = true := by
      obtain ⟨⟨o', m⟩, _, hm⟩ := Option.mem_bind_iff.mp ho
      cases he : check i o' m with
      | false => simp [he] at hm
      | true =>
        simp [he] at hm
        subst o'
        exact ⟨m, he⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro dom
      obtain ⟨k, o, ho⟩ := Nat.rfindOpt_dom.mp dom
      exact ⟨o, verified k o ho⟩
    · rintro ⟨o, n, hn⟩
      refine Nat.rfindOpt_dom.mpr ⟨Encodable.encode (o, n), o, ?_⟩
      simp [test, Encodable.encodek, hn]
    · intro o ho
      obtain ⟨k, hk⟩ := Nat.rfindOpt_spec ho
      exact verified k o hk
