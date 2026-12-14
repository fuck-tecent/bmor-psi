import Conjectures.Goldbach.ErdosFuchs1956AdditiveRepresentationOscillation

theorem Conjectures.Goldbach.ErdosFuchs1956AdditiveRepresentationFluctuation : (letI := Classical.propDecidable;
∀ (a : ℕ → ℕ) (c : ℝ),
  StrictMono a → 0 < c →
  ¬ (∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ, 3 ≤ N0 ∧ ∀ N : ℕ, N0 ≤ N →
    let r : ℕ := ((Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter (fun ij => a ij.1 + a ij.2 ≤ N)).card;
    |(r : ℝ) - c * (N : ℝ)| ≤ ε * ((N : ℝ) ^ ((1 : ℝ) / 4)) / Real.sqrt (Real.log (N : ℝ)))) := by
  classical
  intro a c ha hc hsmall
  let A : Set ℕ := Set.range a
  have hinj : Function.Injective a := ha.injective
  have hge : ∀ i : ℕ, i ≤ a i := by
    intro i
    induction i with
    | zero => exact Nat.zero_le (a 0)
    | succ i _ =>
      have hlt : a i < a (i + 1) := ha (Nat.lt_succ_self i)
      have hstep : a i + 1 ≤ a (i + 1) := Nat.succ_le_of_lt hlt
      omega
  have hcard_any : ∀ (N : ℕ)
      (dL : DecidablePred (fun ij : ℕ × ℕ => a ij.1 + a ij.2 ≤ N))
      (dR : DecidablePred (fun ab : ℕ × ℕ => ab.1 ∈ A ∧ ab.2 ∈ A ∧ ab.1 + ab.2 ≤ N)),
      (@Finset.filter (ℕ × ℕ) (fun ij : ℕ × ℕ => a ij.1 + a ij.2 ≤ N) dL
          (Finset.range (N + 1) ×ˢ Finset.range (N + 1))).card =
      (@Finset.filter (ℕ × ℕ) (fun ab : ℕ × ℕ => ab.1 ∈ A ∧ ab.2 ∈ A ∧ ab.1 + ab.2 ≤ N) dR
          (Finset.Icc 0 N ×ˢ Finset.Icc 0 N)).card := by
    intro N dL dR
    apply Finset.card_bij (fun ij _ => (a ij.1, a ij.2))
    · intro ij hij
      have hf := Finset.mem_filter.mp hij
      have hsum : a ij.1 + a ij.2 ≤ N := hf.2
      apply Finset.mem_filter.mpr
      constructor
      · apply Finset.mem_product.mpr
        constructor
        · exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩
        · exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩
      · exact ⟨⟨ij.1, rfl⟩, ⟨ij.2, rfl⟩, hsum⟩
    · intro x _ y _ hxy
      have h1 : a x.1 = a y.1 := congrArg Prod.fst hxy
      have h2 : a x.2 = a y.2 := congrArg Prod.snd hxy
      exact Prod.ext (hinj h1) (hinj h2)
    · intro ab hab
      have hf := Finset.mem_filter.mp hab
      rcases hf.2 with ⟨hA1, hA2, hsum⟩
      rcases hA1 with ⟨i, hi⟩
      rcases hA2 with ⟨j, hj⟩
      have hiN : i ≤ N := by
        have h1 : i ≤ a i := hge i
        rw [hi] at h1
        omega
      have hjN : j ≤ N := by
        have h1 : j ≤ a j := hge j
        rw [hj] at h1
        omega
      refine ⟨(i, j), ?_, Prod.ext hi hj⟩
      apply Finset.mem_filter.mpr
      constructor
      · apply Finset.mem_product.mpr
        exact ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
      · rw [hi, hj]
        exact hsum
  have hclsL : ∀ N : ℕ,
      DecidablePred (fun ij : ℕ × ℕ => a ij.1 + a ij.2 ≤ N) :=
    fun N ij => Classical.propDecidable (a ij.1 + a ij.2 ≤ N)
  have hclsR : ∀ N : ℕ,
      DecidablePred (fun ab : ℕ × ℕ => ab.1 ∈ A ∧ ab.2 ∈ A ∧ ab.1 + ab.2 ≤ N) :=
    fun N ab => Classical.propDecidable (ab.1 ∈ A ∧ ab.2 ∈ A ∧ ab.1 + ab.2 ≤ N)
  have hcard_cls : ∀ (N : ℕ)
      (dL : DecidablePred (fun ij : ℕ × ℕ => a ij.1 + a ij.2 ≤ N)),
      (@Finset.filter (ℕ × ℕ) (fun ij : ℕ × ℕ => a ij.1 + a ij.2 ≤ N) dL
          (Finset.range (N + 1) ×ˢ Finset.range (N + 1))).card =
      (@Finset.filter (ℕ × ℕ) (fun ab : ℕ × ℕ => ab.1 ∈ A ∧ ab.2 ∈ A ∧ ab.1 + ab.2 ≤ N)
          (hclsR N) (Finset.Icc 0 N ×ˢ Finset.Icc 0 N)).card :=
    fun N dL => hcard_any N dL (hclsR N)
  have hbridgeR : ∀ (N : ℕ)
      (dR : DecidablePred (fun ab : ℕ × ℕ => ab.1 ∈ A ∧ ab.2 ∈ A ∧ ab.1 + ab.2 ≤ N)),
      (@Finset.filter (ℕ × ℕ) (fun ab : ℕ × ℕ => ab.1 ∈ A ∧ ab.2 ∈ A ∧ ab.1 + ab.2 ≤ N) dR
          (Finset.Icc 0 N ×ˢ Finset.Icc 0 N)).card =
      (@Finset.filter (ℕ × ℕ) (fun ab : ℕ × ℕ => ab.1 ∈ A ∧ ab.2 ∈ A ∧ ab.1 + ab.2 ≤ N)
          (hclsR N) (Finset.Icc 0 N ×ˢ Finset.Icc 0 N)).card :=
    fun N dR =>
      (hcard_any N (hclsL N) dR).symm.trans (hcard_any N (hclsL N) (hclsR N))
  rcases Conjectures.Goldbach.ErdosFuchs1956AdditiveRepresentationOscillation A c hc with
    ⟨ε0, hε0, hosc⟩
  let ε : ℝ := ε0 / 2
  have hεpos : 0 < ε := half_pos hε0
  rcases hsmall ε hεpos with ⟨N0, hN03, hall⟩
  rcases hosc N0 with ⟨N, hNge, _hN2, hge⟩
  have hN3 : 3 ≤ N := by omega
  have hNreal3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
  have hlogpos : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hsqrtpos : 0 < Real.sqrt (Real.log (N : ℝ)) := Real.sqrt_pos.mpr hlogpos
  have hNpos : 0 < N := by omega
  have hNpowpos : 0 < (N : ℝ) ^ ((1 : ℝ) / 4) :=
    Real.rpow_pos_of_pos (by exact_mod_cast hNpos) ((1 : ℝ) / 4)
  have hSpos : 0 < (N : ℝ) ^ ((1 : ℝ) / 4) / Real.sqrt (Real.log (N : ℝ)) :=
    div_pos hNpowpos hsqrtpos
  have hle0 := hall N hNge
  dsimp only at hle0
  rw [hcard_cls N] at hle0
  rw [hbridgeR N] at hge
  have hfac : ∀ t : ℝ,
      t * ((N : ℝ) ^ ((1 : ℝ) / 4)) / Real.sqrt (Real.log (N : ℝ)) =
        t * ((N : ℝ) ^ ((1 : ℝ) / 4) / Real.sqrt (Real.log (N : ℝ))) :=
    fun t => mul_div_assoc t _ _
  rw [hfac ε] at hle0
  rw [hfac ε0] at hge
  have hchain : ε0 * ((N : ℝ) ^ ((1 : ℝ) / 4) / Real.sqrt (Real.log (N : ℝ))) ≤
      ε * ((N : ℝ) ^ ((1 : ℝ) / 4) / Real.sqrt (Real.log (N : ℝ))) :=
    le_trans hge hle0
  have hεlt : ε < ε0 := half_lt_self hε0
  have hstrict : ε * ((N : ℝ) ^ ((1 : ℝ) / 4) / Real.sqrt (Real.log (N : ℝ))) <
      ε0 * ((N : ℝ) ^ ((1 : ℝ) / 4) / Real.sqrt (Real.log (N : ℝ))) :=
    mul_lt_mul_of_pos_right hεlt hSpos
  linarith
