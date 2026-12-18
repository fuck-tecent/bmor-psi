import Conjectures.Cuts.Refute4998dbfc9fb34e7526642050.Part052

/-
Erdős 322, official accepted source credited to Sam.
https://conjectures.io/results/fb5a0508-d2f1-4611-a899-306847407acd
Original SHA256: 1cb189b322b02f17c23662ac9448652742a8fff1d645ade122416f0227431af2
Reused OpenAI math portions: Apache-2.0, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
Original author and license notices retained in the accepted-source archive.
-/

theorem Conjectures.Cuts.Refute4998dbfc9fb34e7526642050 : ¬ (let representationCount (k n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin k → Fin (n + 1))).filter
    (fun a ↦ (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ k = n)).card;
∀ k : ℕ, 3 ≤ k → ∃ c > (0 : ℝ),
      {n : ℕ | (n : ℝ) ^ c < representationCount k n}.Infinite) := by
  intro h
  obtain ⟨c,hc,hi⟩ := h 4 (by decide)
  exact hi (quartic_subpower c hc)
