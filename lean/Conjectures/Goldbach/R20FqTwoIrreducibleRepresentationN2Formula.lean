import Mathlib

namespace Conjectures.Goldbach.R20FqTwoIrreducibleRepresentationN2FormulaAux

private lemma irreducible_iff_no_root_of_natDegree_two {K : Type} [Field K]
    {G : Polynomial K} (hdeg : G.natDegree = 2) :
    Irreducible G ↔ ∀ r : K, G.eval r ≠ 0 := by
  have hG0 : G ≠ 0 := by
    intro h
    rw [h, Polynomial.natDegree_zero] at hdeg
    omega
  constructor
  · intro hIrr r hr
    rcases Polynomial.dvd_iff_isRoot.mpr hr with ⟨H, hGH⟩
    have hXdeg : (Polynomial.X - Polynomial.C r).natDegree = 1 :=
      Polynomial.natDegree_X_sub_C r
    have hX0 : Polynomial.X - Polynomial.C r ≠ 0 := Polynomial.X_sub_C_ne_zero r
    have hH0 : H ≠ 0 := by
      intro h
      rw [h, mul_zero] at hGH
      exact hG0 hGH
    have hHdeg : H.natDegree = 1 := by
      have hmul := Polynomial.natDegree_mul hX0 hH0
      rw [← hGH, hdeg, hXdeg] at hmul
      omega
    rcases hIrr.isUnit_or_isUnit hGH with hU | hU
    · have := Polynomial.natDegree_eq_zero_of_isUnit hU
      omega
    · have := Polynomial.natDegree_eq_zero_of_isUnit hU
      omega
  · intro hno
    refine ⟨?_, ?_⟩
    · intro hU
      have := Polynomial.natDegree_eq_zero_of_isUnit hU
      omega
    · intro P Q hPQ
      have hP0 : P ≠ 0 := by
        intro h; rw [h, zero_mul] at hPQ; exact hG0 hPQ
      have hQ0 : Q ≠ 0 := by
        intro h; rw [h, mul_zero] at hPQ; exact hG0 hPQ
      have hsum : P.natDegree + Q.natDegree = 2 := by
        rw [← Polynomial.natDegree_mul hP0 hQ0, ← hPQ, hdeg]
      by_cases hP : P.natDegree = 0
      · left
        rw [Polynomial.eq_C_of_natDegree_eq_zero hP]
        have hPc : P.coeff 0 ≠ 0 := by
          intro h0
          apply hP0
          rw [Polynomial.eq_C_of_natDegree_eq_zero hP, h0, map_zero]
        exact (Ne.isUnit hPc).map Polynomial.C
      · by_cases hQ : Q.natDegree = 0
        · right
          rw [Polynomial.eq_C_of_natDegree_eq_zero hQ]
          have hQc : Q.coeff 0 ≠ 0 := by
            intro h0
            apply hQ0
            rw [Polynomial.eq_C_of_natDegree_eq_zero hQ, h0, map_zero]
          exact (Ne.isUnit hQc).map Polynomial.C
        · exfalso
          have hP1 : P.natDegree = 1 := by omega
          have hPeq : P = Polynomial.C (P.coeff 1) * Polynomial.X + Polynomial.C (P.coeff 0) :=
            Polynomial.eq_X_add_C_of_natDegree_le_one (by omega)
          have hlc : P.coeff 1 ≠ 0 := by
            rw [← hP1]
            exact Polynomial.leadingCoeff_ne_zero.mpr hP0
          let r : K := -(P.coeff 0) * (P.coeff 1)⁻¹
          have hPr : P.eval r = 0 := by
            rw [hPeq]
            simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
              Polynomial.eval_X, r]
            field_simp [hlc]
            ring
          have hGr : G.eval r = 0 := by
            rw [hPQ, Polynomial.eval_mul, hPr, zero_mul]
          exact hno r hGr

private lemma card_nonsquares_zmod {q : ℕ} [Fact q.Prime] (hq_odd : Odd q) :
    ((Finset.univ : Finset (ZMod q)).filter (fun d => ¬ ∃ y : ZMod q, y ^ 2 = d)).card =
      (q - 1) / 2 := by
  have hp : q.Prime := Fact.out
  have hq_ge : 3 ≤ q := by
    rcases hq_odd with ⟨k, hk⟩
    have := hp.two_le
    omega
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h
    have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h)
    have hle : q ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  let U : Finset (ZMod q) := Finset.univ.erase 0
  let S₀ : Finset (ZMod q) := U.image (fun y => y ^ 2)
  let S : Finset (ZMod q) := (Finset.univ : Finset (ZMod q)).image (fun y => y ^ 2)
  have hUcard : U.card = q - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  have hfiber : ∀ d ∈ S₀, (U.filter (fun y => y ^ 2 = d)).card = 2 := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨y, hyU, rfl⟩
    have hy0 : y ≠ 0 := (Finset.mem_erase.mp hyU).1
    have hne : y ≠ -y := by
      intro h
      have h2y : (2 : ZMod q) * y = 0 := by linear_combination h
      rcases mul_eq_zero.mp h2y with h2 | hy
      · exact h2ne h2
      · exact hy0 hy
    have hset : U.filter (fun z => z ^ 2 = y ^ 2) = {y, -y} := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
        Finset.mem_insert, Finset.mem_singleton, U]
      constructor
      · intro ⟨_, hz⟩
        exact sq_eq_sq_iff_eq_or_eq_neg.mp hz
      · rintro (rfl | rfl)
        · exact ⟨hy0, rfl⟩
        · exact ⟨neg_ne_zero.mpr hy0, neg_sq y⟩
    rw [hset, Finset.card_pair hne]
  have h2S₀ : 2 * S₀.card = q - 1 := by
    have hsum := Finset.card_eq_sum_card_fiberwise (f := fun y : ZMod q => y ^ 2) (s := U) (t := S₀)
      (fun y hy => Finset.mem_image_of_mem _ hy)
    rw [hUcard] at hsum
    have hsum2 : (∑ d ∈ S₀, (U.filter (fun y => y ^ 2 = d)).card) = 2 * S₀.card := by
      rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, mul_comm]
    omega
  have h0not : (0 : ZMod q) ∉ S₀ := by
    intro h
    rcases Finset.mem_image.mp h with ⟨y, hyU, hy2⟩
    have hy0 : y ≠ 0 := (Finset.mem_erase.mp hyU).1
    exact hy0 (sq_eq_zero_iff.mp hy2)
  have hS_eq : S = insert 0 S₀ := by
    ext d
    simp only [S, S₀, U, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_erase, and_true]
    constructor
    · rintro ⟨y, rfl⟩
      by_cases hy : y = 0
      · left; simp [hy]
      · right; exact ⟨y, hy, rfl⟩
    · rintro (rfl | ⟨y, _, rfl⟩)
      · exact ⟨0, by simp⟩
      · exact ⟨y, rfl⟩
  have hScard : S.card = S₀.card + 1 := by
    rw [hS_eq, Finset.card_insert_of_notMem h0not]
  have hfilt : (Finset.univ : Finset (ZMod q)).filter (fun d => ¬ ∃ y : ZMod q, y ^ 2 = d) =
      Finset.univ \ S := by
    ext d
    simp [S]
  rw [hfilt, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, ZMod.card, hScard]
  rcases hq_odd with ⟨k, hk⟩
  omega

end Conjectures.Goldbach.R20FqTwoIrreducibleRepresentationN2FormulaAux

theorem Conjectures.Goldbach.R20FqTwoIrreducibleRepresentationN2Formula : (by
    classical
    exact ∀ (q : ℕ) [Fact (Nat.Prime q)], Odd q →
      ∀ (F : Polynomial (ZMod q)), F.Monic → F.natDegree = 2 →
        (Finset.univ.filter (fun c : Fin 1 → ZMod q =>
          let F1 := Polynomial.C (c 0) + (Polynomial.X : Polynomial (ZMod q))
          Irreducible F1 ∧ Irreducible (F - F1))).card = (q - 1) / 2) := by
  classical
  intro q _ hq_odd F hMonic hdeg
  have hp : q.Prime := Fact.out
  have hq_ge : 3 ≤ q := by
    rcases hq_odd with ⟨k, hk⟩
    have := hp.two_le
    omega
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h
    have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h)
    have hle : q ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  have h4ne : (4 : ZMod q) ≠ 0 := by
    have h4 : (4 : ZMod q) = 2 * 2 := by ring
    rw [h4]
    exact mul_ne_zero h2ne h2ne
  set a : ZMod q := F.coeff 1
  set b : ZMod q := F.coeff 0
  have hFeq : F = Polynomial.X ^ 2 + Polynomial.C a * Polynomial.X + Polynomial.C b := by
    ext n
    rcases n with _ | _ | _ | n
    · simp [b]
    · simp [a]
    · have h2 : F.coeff 2 = 1 := by
        rw [← hdeg]
        exact hMonic.leadingCoeff
      simp [h2]
    · have hgt : F.natDegree < n + 3 := by omega
      have h0 : F.coeff (n + 3) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hgt
      rw [h0]
      simp [Polynomial.coeff_X_pow]
  have hF1_irr : ∀ c₀ : ZMod q, Irreducible (Polynomial.C c₀ + (Polynomial.X : Polynomial (ZMod q))) := by
    intro c₀
    have hdeg1 : (Polynomial.C c₀ + (Polynomial.X : Polynomial (ZMod q))).degree = 1 := by
      rw [add_comm]
      exact Polynomial.degree_X_add_C c₀
    exact Polynomial.irreducible_of_degree_eq_one hdeg1
  have hG_deg : ∀ c₀ : ZMod q,
      (F - (Polynomial.C c₀ + (Polynomial.X : Polynomial (ZMod q)))).natDegree = 2 := by
    intro c₀
    have hGeq : F - (Polynomial.C c₀ + Polynomial.X) =
        Polynomial.X ^ 2 + Polynomial.C (a - 1) * Polynomial.X + Polynomial.C (b - c₀) := by
      rw [hFeq, map_sub, map_sub, map_one]
      ring
    rw [hGeq]
    have h1 : (Polynomial.C (a - 1) * Polynomial.X + Polynomial.C (b - c₀) : Polynomial (ZMod q)).natDegree ≤ 1 := by
      calc (Polynomial.C (a - 1) * Polynomial.X + Polynomial.C (b - c₀)).natDegree
          ≤ max (Polynomial.C (a - 1) * Polynomial.X).natDegree (Polynomial.C (b - c₀)).natDegree :=
            Polynomial.natDegree_add_le _ _
        _ ≤ max 1 0 := by
            apply max_le_max
            · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
            · simp
        _ = 1 := by decide
    have h2 : (Polynomial.X ^ 2 : Polynomial (ZMod q)).natDegree = 2 := Polynomial.natDegree_X_pow 2
    rw [add_assoc]
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega)]
    exact h2
  have hG_irr_iff : ∀ c₀ : ZMod q,
      Irreducible (F - (Polynomial.C c₀ + (Polynomial.X : Polynomial (ZMod q)))) ↔
        ¬ ∃ y : ZMod q, y ^ 2 = (a - 1) ^ 2 - 4 * (b - c₀) := by
    intro c₀
    rw [Conjectures.Goldbach.R20FqTwoIrreducibleRepresentationN2FormulaAux.irreducible_iff_no_root_of_natDegree_two (hG_deg c₀)]
    have hGeq : F - (Polynomial.C c₀ + Polynomial.X) =
        Polynomial.X ^ 2 + Polynomial.C (a - 1) * Polynomial.X + Polynomial.C (b - c₀) := by
      rw [hFeq, map_sub, map_sub, map_one]
      ring
    constructor
    · intro hno ⟨y, hy⟩
      let r : ZMod q := (y - (a - 1)) * (2 : ZMod q)⁻¹
      apply hno r
      rw [hGeq]
      simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X]
      have h2r : 2 * r + (a - 1) = y := by
        dsimp only [r]
        field_simp [h2ne]
        ring
      have h4eq : 4 * (r ^ 2 + (a - 1) * r + (b - c₀)) = (2 * r + (a - 1)) ^ 2 - ((a - 1) ^ 2 - 4 * (b - c₀)) := by
        ring
      have h4z : 4 * (r ^ 2 + (a - 1) * r + (b - c₀)) = 0 := by
        rw [h4eq, h2r, hy, sub_self]
      exact (mul_eq_zero.mp h4z).resolve_left h4ne
    · intro hno r hr
      apply hno
      refine ⟨2 * r + (a - 1), ?_⟩
      rw [hGeq] at hr
      simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X] at hr
      have h4eq : (2 * r + (a - 1)) ^ 2 - ((a - 1) ^ 2 - 4 * (b - c₀)) =
          4 * (r ^ 2 + (a - 1) * r + (b - c₀)) := by ring
      rw [hr, mul_zero] at h4eq
      exact sub_eq_zero.mp h4eq
  let φ : (Fin 1 → ZMod q) → ZMod q := fun c => (a - 1) ^ 2 - 4 * (b - c 0)
  let ψ : ZMod q → (Fin 1 → ZMod q) := fun d _ => b - ((a - 1) ^ 2 - d) * (4 : ZMod q)⁻¹
  have hcard_eq :
      (Finset.univ.filter (fun c : Fin 1 → ZMod q =>
        let F1 := Polynomial.C (c 0) + (Polynomial.X : Polynomial (ZMod q))
        Irreducible F1 ∧ Irreducible (F - F1))).card =
      ((Finset.univ : Finset (ZMod q)).filter (fun d => ¬ ∃ y : ZMod q, y ^ 2 = d)).card := by
    refine Finset.card_bij (fun c _ => φ c) ?_ ?_ ?_
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      exact (hG_irr_iff (c 0)).mp hc.2
    · intro c₁ _ c₂ _ hφ
      funext i
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      have h4 : 4 * (c₁ 0 - c₂ 0) = 0 := by
        dsimp only [φ] at hφ
        linear_combination hφ
      have hsub : c₁ 0 - c₂ 0 = 0 := (mul_eq_zero.mp h4).resolve_left h4ne
      exact sub_eq_zero.mp hsub
    · intro d hd
      refine ⟨ψ d, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
        refine ⟨hF1_irr (ψ d 0), (hG_irr_iff (ψ d 0)).mpr ?_⟩
        have hφψ : (a - 1) ^ 2 - 4 * (b - ψ d 0) = d := by
          dsimp only [ψ]
          field_simp [h4ne]
          ring
        rwa [hφψ]
      · dsimp only [φ, ψ]
        field_simp [h4ne]
        ring
  rw [hcard_eq]
  exact Conjectures.Goldbach.R20FqTwoIrreducibleRepresentationN2FormulaAux.card_nonsquares_zmod hq_odd
