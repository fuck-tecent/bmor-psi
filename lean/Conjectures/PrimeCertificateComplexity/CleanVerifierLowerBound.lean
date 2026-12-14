import Mathlib

private def popBound {K Λ σ : Type} {Γ : K → Type} : Turing.TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ next => popBound next
  | .peek _ _ next => popBound next
  | .pop _ _ next => popBound next + 1
  | .load _ next => popBound next
  | .branch _ left right => max (popBound left) (popBound right)
  | .goto _ => 0
  | .halt => 0

private theorem stackLength_le_stepAux {K Λ σ : Type} {Γ : K → Type} [DecidableEq K]
    (i : K) (s : Turing.TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) :
    (S i).length ≤ ((Turing.TM2.stepAux s v S).stk i).length + popBound s := by
  induction s generalizing v S with
  | push k f next ih =>
    rw [Turing.TM2.stepAux, popBound]
    have h := ih v (Function.update S k (f v :: S k))
    by_cases e : i = k
    · subst i
      simp only [Function.update_self, List.length_cons] at h
      omega
    · simpa only [Function.update_of_ne e] using h
  | peek k f next ih =>
    simpa only [Turing.TM2.stepAux, popBound] using ih (f v (S k).head?) S
  | pop k f next ih =>
    rw [Turing.TM2.stepAux, popBound]
    have h := ih (f v (S k).head?) (Function.update S k (S k).tail)
    by_cases e : i = k
    · subst i
      simp only [Function.update_self, List.length_tail] at h
      omega
    · simp only [Function.update_of_ne e] at h
      omega
  | load f next ih =>
    simpa only [Turing.TM2.stepAux, popBound] using ih (f v) S
  | branch f left right ihLeft ihRight =>
    rw [Turing.TM2.stepAux, popBound]
    cases h : f v
    · simp only [Bool.cond_false]
      exact (ihRight v S).trans (Nat.add_le_add_left (le_max_right _ _) _)
    · simp only [Bool.cond_true]
      exact (ihLeft v S).trans (Nat.add_le_add_left (le_max_left _ _) _)
  | goto f => simp [Turing.TM2.stepAux, popBound]
  | halt => simp [Turing.TM2.stepAux, popBound]

theorem Conjectures.PrimeCertificateComplexity.CleanVerifierLowerBound : (by
  classical
  exact
    ∀ m : Turing.TM2ComputableAux (Bool ⊕ Bool) Bool, ∃ d : ℕ, 0 < d ∧
     ∀ (n : ℕ) (c : List Bool) (ans : Bool) (t : ℕ),
       let enc := (n.bits.map (Sum.inl : Bool → Bool ⊕ Bool)) ++
         (c.map (Sum.inr : Bool → Bool ⊕ Bool))
       Nonempty (Turing.TM2OutputsInTime m.tm (enc.map m.inputAlphabet.invFun)
         (some ([ans].map m.outputAlphabet.invFun)) t) →
       n.bits.length + c.length ≤ d*t+1) := by
  classical
  intro m
  let tm := m.tm
  let _ : Fintype tm.Λ := tm.ΛFin
  let d := (Finset.univ.sup (fun l : tm.Λ => popBound (tm.m l))) + 1
  have hd : 0 < d := Nat.succ_pos _
  have hone (a b : tm.Cfg) (h : tm.step a = some b) :
      (a.stk tm.k₀).length ≤ (b.stk tm.k₀).length + d := by
    rcases a with ⟨label, v, S⟩
    cases label with
    | none => simp [Turing.FinTM2.step, Turing.TM2.step] at h
    | some l =>
      have he : Turing.TM2.stepAux (tm.m l) v S = b := Option.some.inj h
      have hle : popBound (tm.m l) ≤ d := by
        have hl := Finset.le_sup (s := Finset.univ)
          (f := fun x : tm.Λ => popBound (tm.m x)) (Finset.mem_univ l)
        exact hl.trans (Nat.le_succ _)
      change (S tm.k₀).length ≤ (b.stk tm.k₀).length + d
      have hb := stackLength_le_stepAux tm.k₀ (tm.m l) v S
      rw [he] at hb
      exact hb.trans (Nat.add_le_add_left hle _)
  have hnone (s : ℕ) : (flip bind tm.step)^[s] none = none := by
    induction s with
    | zero => rfl
    | succ s ih =>
      rw [Function.iterate_succ_apply']
      exact congrArg (flip bind tm.step) ih
  have hlength (s : ℕ) (a b : tm.Cfg)
      (h : (flip bind tm.step)^[s] (some a) = some b) :
      (a.stk tm.k₀).length ≤ (b.stk tm.k₀).length + d * s := by
    induction s generalizing a with
    | zero =>
      have he : a = b := Option.some.inj h
      simp [he]
    | succ s ih =>
      rw [Function.iterate_succ_apply] at h
      change (flip bind tm.step)^[s] (tm.step a) = some b at h
      cases hnext : tm.step a with
      | none =>
        rw [hnext, hnone] at h
        contradiction
      | some next =>
        rw [hnext] at h
        have h₁ := hone a next hnext
        have h₂ := ih next h
        rw [Nat.mul_succ]
        omega
  refine ⟨d, hd, ?_⟩
  intro n c ans t
  dsimp only
  rintro ⟨run⟩
  let input := ((n.bits.map (Sum.inl : Bool → Bool ⊕ Bool)) ++
    c.map Sum.inr).map m.inputAlphabet.invFun
  let output := [ans].map m.outputAlphabet.invFun
  have hrun : (flip bind tm.step)^[run.steps] (some (Turing.initList tm input)) =
      some (Turing.haltList tm output) := run.evals_in_steps
  have hmain := hlength run.steps _ _ hrun
  have hin : ((Turing.initList tm input).stk tm.k₀).length = n.bits.length + c.length := by
    simp [Turing.initList, input]
  have hhalt (i : tm.K) : ((Turing.haltList tm output).stk i).length ≤ 1 := by
    by_cases hi : i = tm.k₁
    · subst i
      simp [Turing.haltList, output]
    · simp [Turing.haltList, hi]
  have htime : d * run.steps ≤ d * t := Nat.mul_le_mul_left d run.steps_le_m
  rw [hin] at hmain
  have hout := hhalt tm.k₀
  omega
