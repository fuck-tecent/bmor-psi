import Mathlib

private theorem terminal_result {α : Type} (step : α → Option α) (a b c : α)
    {i j : ℕ} (hij : i ≤ j) (hb : (flip bind step)^[i] (some a) = some b)
    (hc : (flip bind step)^[j] (some a) = some c) (stop : step b = none) : b = c := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hij
  rw [show j = d + i by omega, Function.iterate_add_apply, hb] at hc
  cases d with
  | zero => exact Option.some.inj hc
  | succ d =>
    rw [Function.iterate_succ_apply] at hc
    change (flip bind step)^[d] (step b) = some c at hc
    have fixed : Function.IsFixedPt (flip bind step) (none : Option α) := rfl
    rw [stop, fixed.iterate d] at hc
    contradiction

private theorem same_answer (m : Turing.FinTM2) (input : List (m.Γ m.k₀))
    {a b : List (m.Γ m.k₁)} {t u : ℕ}
    (h : Turing.TM2OutputsInTime m input (some a) t)
    (k : Turing.TM2OutputsInTime m input (some b) u) : a = b := by
  have eq : Turing.haltList m a = Turing.haltList m b := by
    rcases le_total h.steps k.steps with hl | hl
    · exact terminal_result m.step _ _ _ hl h.evals_in_steps k.evals_in_steps rfl
    · exact (terminal_result m.step _ _ _ hl k.evals_in_steps h.evals_in_steps rfl).symm
  simpa [Turing.haltList] using congrArg (fun s : m.Cfg => s.stk m.k₁) eq

theorem Conjectures.PrimeCertificateComplexity.CertifiedMachineComparison : (by
  classical
  exact
    let Bits := List Bool
    let pairIn := fun (n : ℕ) (c : Bits) =>
      n.bits.map (Sum.inl : Bool → Bool ⊕ Bool) ++ c.map Sum.inr
    let run := fun (m : Turing.TM2ComputableAux (Bool ⊕ Bool) Bool)
        (n : ℕ) (c out : Bits) (t : ℕ) =>
      Nonempty (Turing.TM2OutputsInTime m.tm ((pairIn n c).map m.inputAlphabet.invFun)
        (some (out.map m.outputAlphabet.invFun)) t)
    let exactRun := fun (m : Turing.TM2ComputableAux (Bool ⊕ Bool) Bool)
        (n : ℕ) (c out : Bits) (t : ℕ) =>
      ∃ h : Turing.TM2OutputsInTime m.tm ((pairIn n c).map m.inputAlphabet.invFun)
        (some (out.map m.outputAlphabet.invFun)) t, h.steps = t
    ∀ (gen ver : Turing.TM2ComputableAux (Bool ⊕ Bool) Bool)
      (cert : ℕ → Bits) (accept : ℕ → Bits → Bool) (g : ℕ → ℕ) (v : ℕ → Bits → ℕ)
      (miller fastGen fastVer : ℕ → ℝ) (limit : ℕ → ℕ) (b₀ : ℕ),
     (∀ n c, run ver n c [accept n c] (v n c)) →
     (∀ n c, accept n c = true → n.Prime) →
     (∀ p : ℕ, p.Prime → run gen p [] (cert p) (g p) ∧
       (cert p).length ≤ limit p.size ∧ accept p (cert p)=true) →
     (∀ p : ℕ, p.Prime → b₀ ≤ p.size →
       (g p : ℝ) < miller p.size ∧ (g p : ℝ) < fastGen p.size) →
     (∀ n : ℕ, ∀ c : Bits, b₀ ≤ n.size → c.length ≤ limit n.size →
       (v n c : ℝ) < fastVer n.size) →
     ∃ (tg : ℕ → ℕ) (tv : ℕ → Bits → ℕ),
     (∀ n c, exactRun ver n c [accept n c] (tv n c)) ∧
     (∀ n c t, run ver n c [true] t → n.Prime) ∧
     (∀ p : ℕ, p.Prime → exactRun gen p [] (cert p) (tg p) ∧
       (cert p).length ≤ limit p.size ∧ run ver p (cert p) [true] (tv p (cert p))) ∧
     (∀ p : ℕ, p.Prime → b₀ ≤ p.size →
       (tg p : ℝ) < miller p.size ∧ (tg p : ℝ) < fastGen p.size) ∧
     (∀ n : ℕ, ∀ c : Bits, b₀ ≤ n.size → c.length ≤ limit n.size →
       (tv n c : ℝ) < fastVer n.size)) := by
  classical
  intro Bits pairIn run exactRun gen ver cert accept g v miller fastGen fastVer limit b₀ hv sound hg hgen hver
  let tv := fun n c => (Classical.choice (hv n c)).steps
  let tg := fun p => if hp : p.Prime then (Classical.choice (hg p hp).1).steps else 0
  refine ⟨tg, tv, ?_, ?_, ?_, ?_, ?_⟩
  · intro n c
    exact ⟨⟨(Classical.choice (hv n c)).toEvalsTo, le_rfl⟩, rfl⟩
  · rintro n c t ⟨h⟩
    have e := same_answer ver.tm _ (Classical.choice (hv n c)) h
    exact sound n c (ver.outputAlphabet.symm.injective (List.cons.inj e).1)
  · intro p hp
    obtain ⟨_, hlen, hyes⟩ := hg p hp
    refine ⟨?_, hlen, ?_⟩
    · simp only [tg, dif_pos hp]
      exact ⟨⟨(Classical.choice (hg p hp).1).toEvalsTo, le_rfl⟩, rfl⟩
    · rw [← hyes]
      exact ⟨⟨(Classical.choice (hv p (cert p))).toEvalsTo, le_rfl⟩⟩
  · intro p hp hb
    have hle : tg p ≤ g p := by simpa [tg, hp] using (Classical.choice (hg p hp).1).steps_le_m
    have hreal : (tg p : ℝ) ≤ g p := by exact_mod_cast hle
    exact ⟨hreal.trans_lt (hgen p hp hb).1, hreal.trans_lt (hgen p hp hb).2⟩
  · intro n c hb hc
    have hle : tv n c ≤ v n c := (Classical.choice (hv n c)).steps_le_m
    exact lt_of_le_of_lt (by exact_mod_cast hle) (hver n c hb hc)
