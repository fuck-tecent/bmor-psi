import Conjectures.Goldbach.AlreadFourTerm.Geometry.LocalHeightData

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0
Proof by Levent Alpöge, an anonymous collaborator and Claude.
https://github.com/AndrewVSutherland/alpoge-anon-claude
本文件由 project-12 原始证明移植到 Lean4 v4.36.0，重新组织模块与依赖。
完整许可及原作声明见 AlreadFourTerm.lean。
-/

/- P.M01668 · PolynomialValueRadicals.ReduceFinMkHWW -/
section
noncomputable section
namespace Arithmetic.LevelSeven.Field
open Classical MvPolynomial Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Arithmetic.LevelSeven.DegreeBounds IntermediateField NumberField Height Module
open IsDedekindDomain TwoAdicEighthPowers
namespace w384804
abbrev w487446 := Fin 3 ⊕ (Fin 4 × Fin 7 × Fin 7)
abbrev v115311 (n: ℕ) := w487446 ⊕ (w487446 × Fin n) ⊕ Fin 3
abbrev w647678 := w487446 ⊕ Fin 3 ⊕ (Fin 4 × Fin 7 × Fin 3)
def w907179 {n: ℕ}: v115311 n → Prop :=
  Sum.elim (fun _ => False) (Sum.elim (fun _ => True) (fun t => t = 2))
def w952269 {k: Type} [CommRing k] (P: MvPolynomial (Fin 2) k): Polynomial k :=
  aeval ![Polynomial.X, 0] P
def w309146 (n: ℕ) (c: Fin 4 → Fin 3 → ℤ) (f: Polynomial ℤ) (k: Type) [CommRing k]
    (P: v115311 n → MvPolynomial (Fin 2) k) (e: w647678): MvPolynomial (Fin 2) k :=
  let F: MvPolynomial (Fin 2) k := Polynomial.aeval (X 0) f
  let φ := F^(2*n^2)
  let π := P (.inl (.inl 0))
  let g := P (.inl (.inl 1))
  let h := P (.inl (.inl 2))
  let E := fun i a j => P (.inl (.inr (i, a, j)))
  let A := P (.inr (.inr 0))
  let U := P (.inr (.inr 1))
  let R := P (.inr (.inr 2))
  Sum.elim (fun w => P (.inl w)^n +
      ∑ j: Fin n, P (.inr (.inl (w, j)))*P (.inl w)^(j: ℕ)*φ^(n - (j: ℕ)))
    (Sum.elim (fun t => ![U*A - R, π^n - F*g*φ^(n - 1), ∑ i, ∑ a, E i a 0 - φ - F*h] t)
      (fun x => ![if x.2.1 = 0 then 0 else
          E x.1 x.2.1 0*natDegreeNeEval c 1 (X 0) (X 1) x.1*φ - π*E x.1 x.2.1 1 - F*E x.1 x.2.1 2*φ,
        if x.2.1 = 0 then 0 else
          E x.1 x.2.1 0*π^(x.2.1: ℕ) -
            (natDegreeNeEval c 1 (X 0) (X 1) x.1*E x.1 x.2.1 3+F^7*E x.1 x.2.1 4)*φ^(x.2.1: ℕ),
        (E x.1 x.2.1 0*A - F^v258725 n*E x.1 x.2.1 6)*φ^(v258725 n / v490912 x.2.1) -
          π^(v258725 n / v490912 x.2.1)*E x.1 x.2.1 5] x.2.2)) e
abbrev w889322 (n r: ℕ) := (Fin r × (v115311 n ⊕ w647678)) ⊕ Fin r
abbrev w213913 {n r: ℕ} (j: Fin r): w889322 n r := .inl (j, .inl (.inr (.inr 2)))
def w628822 (n: ℕ) (c: Fin 4 → Fin 3 → ℤ) (f: Polynomial ℤ) (k: Type) [Field k]
    (D: MvPolynomial (Fin 2) k) (Q: k → Prop) (P: v115311 n → MvPolynomial (Fin 2) k): Prop :=
  (∀ s, v364617 n k Q (P s)) ∧ (∀ s, w907179 s → ∀ m ∈ (P s).support, m 1 = 0) ∧
    (w952269 (P (.inr (.inr 2)))).Monic ∧
    (P (.inr (.inr 0))).totalDegree+2*v258725 n < v258725 n*f.natDegree ∧
    ∀ e, D ∣ w309146 n c f k P e
abbrev v973332 {τ K0: Type} [CommRing K0] (hL0: τ → MvPolynomial (Fin 2) K0) := Σ t: τ, (hL0 t).support
def w707062 {τ K0: Type} [CommRing K0] (hL0: τ → MvPolynomial (Fin 2) K0) (t: τ) :
    MvPolynomial (Fin 2) (MvPolynomial (v973332 hL0) ℤ) :=
  ∑ m: (hL0 t).support, monomial (m: Fin 2 →₀ ℕ) (X ⟨t, m⟩)
def v514491 {τ: Type} (hL0: τ → MvPolynomial (Fin 2) ℂ): v973332 hL0 → ℂ :=
  fun v => (hL0 v.1).coeff v.2
def w865183 (n r: ℕ) (Ψ: MvPolynomial (Fin 2) ℤ) (c: Fin 4 → Fin 3 → ℤ) (f: Polynomial ℤ)
    (hL0: w889322 n r → MvPolynomial (Fin 2) ℂ): Set (MvPolynomial (v973332 hL0) ℤ) :=
  {p | ∃ (j: Fin r) (e: w647678) (m: Fin 2 →₀ ℕ), p =
      (w309146 n c f _ (fun s => w707062 hL0 (.inl (j, .inl s))) e -
        w707062 hL0 (.inr j)*w707062 hL0 (.inl (j, .inr e))).coeff m} ∪
  {p | ∃ (j: Fin r) (m: (hL0 (w213913 j)).support),
      (m: Fin 2 →₀ ℕ) = Finsupp.single 0 (w952269 (hL0 (w213913 j))).natDegree ∧ p = X ⟨w213913 j, m⟩ - 1} ∪
  {p | ∃ m: Fin 2 →₀ ℕ, p =
      (∏ j, w707062 hL0 (.inr j) - map (Int.castRingHom (MvPolynomial (v973332 hL0) ℤ)) Ψ).coeff m}
def w225675 {σ: Type} (Q: MvPolynomial (Fin 2) (MvPolynomial σ ℤ)): ℕ :=
  ∑ m ∈ Q.support, ∑ a ∈ (Q.coeff m).support, ((Q.coeff m).coeff a).natAbs
def w525959 {σ: Type} (Q: MvPolynomial (Fin 2) (MvPolynomial σ ℤ)): ℕ :=
  Q.support.sup fun m => (Q.coeff m).totalDegree
def w154632 (n: ℕ): ℕ := 3*v258725 n*w354734 n
def w461455 (n M: ℕ): ℕ := 4*M*2^n*(6*n^2+1)*(w123713 n+1)
theorem w481379 {n: ℕ} {Ψ: MvPolynomial (Fin 2) ℤ} {c: Fin 4 → Fin 3 → ℤ} {k: Type}
    [Field k] {s: Fin 4 → k} {b x y: k} (h: Arithmetic.LevelSeven.Field.Frame n Ψ c s b x y): 1 ≤ n := by
  by_contra hn
  have h0: Ψ.totalDegree = 0 := by have := h.size.1.1; omega
  have hirr := h.w403806
  rw [totalDegree_eq_zero_iff_eq_C] at h0
  rw [h0, map_C] at hirr
  rcases eq_or_ne ((Int.castRingHom ℚ) (Ψ.coeff 0)) 0 with hq | hq
  · rw [hq, C_0] at hirr; exact not_irreducible_zero hirr
  · exact hirr.not_isUnit ((isUnit_iff_ne_zero.mpr hq).map C)
theorem w797177 {k: Type} [CommSemiring k] (P: MvPolynomial (Fin 2) k) :
    P.support.card ≤ (P.totalDegree+1)^2 := by
  have hsub: P.support ⊆
      ((Finset.range (P.totalDegree+1)) ×ˢ (Finset.range (P.totalDegree+1))).image
      (fun x => Finsupp.single 0 x.1+Finsupp.single 1 x.2) := by
    intro m hm
    have hd := le_totalDegree hm
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at hd
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range]
    refine ⟨(m 0, m 1), ⟨by omega, by omega⟩, ?_⟩
    ext i; fin_cases i <;> simp
  calc P.support.card ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_image_le
    _ = _ := by rw [Finset.card_product, Finset.card_range]; ring
theorem v111333 {k: Type} [Field k] (Ψ P: MvPolynomial (Fin 2) k) (h: Ψ ∣ P) :
    ∃ C, P = Ψ*C ∧ C.totalDegree ≤ P.totalDegree := by
  obtain ⟨C, rfl⟩ := h
  by_cases hΨ: Ψ = 0
  · exact ⟨0, by simp [hΨ], by simp⟩
  by_cases hC: C = 0
  · exact ⟨0, by simp [hC], by simp⟩
  exact ⟨C, rfl, by rw [totalDegree_mul_of_isDomain hΨ hC]; omega⟩
theorem w416930 {n: ℕ} {c: Fin 4 → Fin 3 → ℤ} {f: Polynomial ℤ}
    {k: Type} [Field k] {D: MvPolynomial (Fin 2) k} {Q Q' : k → Prop}
    {P: v115311 n → MvPolynomial (Fin 2) k}
    (h: w628822 n c f k D Q P) (hQ: ∀ q, Q q → Q' q): w628822 n c f k D Q' P :=
  ⟨fun s => ⟨(h.1 s).1, fun m => hQ _ ((h.1 s).2 m)⟩, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
theorem w610254 (n: ℕ) (c: Fin 4 → Fin 3 → ℤ) (f: Polynomial ℤ) (k k' : Type) [CommRing k]
    [CommRing k'] (φ: k →+* k') (P: v115311 n → MvPolynomial (Fin 2) k) (e: w647678) :
    map φ (w309146 n c f k P e) = w309146 n c f k' (fun s => map φ (P s)) e := by
  have hF: map φ (Polynomial.aeval (X 0: MvPolynomial (Fin 2) k) f) =
      Polynomial.aeval (X 0: MvPolynomial (Fin 2) k') f := by
    rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range, map_sum]
    simp [zsmul_eq_mul]
  rcases e with w | t | ⟨i, a, t⟩
  · simp [w309146, hF, map_sum]
  · fin_cases t <;> simp [w309146, hF, map_sum]
  · fin_cases t <;> simp [w309146, hF, natDegreeNeEval] <;> split_ifs <;> simp [hF]
theorem w222376 {k: Type} [CommRing k] (p: Polynomial k) :
    ∀ m ∈ (Polynomial.aeval (X 0: MvPolynomial (Fin 2) k) p).support, m 1 = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    intro m hm
    rw [map_add] at hm
    rcases Finset.mem_union.mp (support_add hm) with h | h
    · exact hp m h
    · exact hq m h
  | monomial i a =>
    intro m hm
    rw [Polynomial.aeval_monomial, algebraMap_eq, X_pow_eq_monomial, C_mul_monomial,
      mul_one] at hm
    have := support_monomial_subset hm
    rw [Finset.mem_singleton] at this
    simp [this]
theorem w585129 {k: Type} [CommRing k] (p: Polynomial k) :
    w952269 (Polynomial.aeval (X 0: MvPolynomial (Fin 2) k) p) = p := by
  unfold w952269
  rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
  simp
theorem w220787 (n: ℕ) (c: Fin 4 → Fin 3 → ℤ) (f: Polynomial ℤ)
    (k: Type) [Field k] (D: MvPolynomial (Fin 2) k) (Q: k → Prop)
    (h: Arithmetic.LevelSeven.Field.v692232 n c f D Q): ∃ P, w628822 n c f k D Q P := by
  obtain ⟨π, g, h, A, U, r, E, hW, hE, hA, hU, hL5, hr, w496814, h1, h2, h3, h4⟩ := h
  let W: w487446 → MvPolynomial (Fin 2) k := Sum.elim ![π, g, h] (fun x => E x.1 x.2.1 x.2.2)
  have hL26: ∀ w, Arithmetic.LevelSeven.Field.w112121 n f D Q (W w) := by
    rintro (t | ⟨i, a, j⟩)
    · fin_cases t
      · exact hW π (by simp)
      · exact hW g (by simp)
      · exact hW h (by simp)
    · exact hE i a j
  have hWW' : ∀ w, ∃ r: Fin n → Polynomial k,
      (∀ j, v364617 n k Q (Polynomial.aeval (X 0) (r j))) ∧ D ∣
        W w^n + ∑ j, Polynomial.aeval (X 0) (r j)*W w^(j: ℕ) *
          (DegreeBounds.up f k^(2*n^2))^(n - j) := fun w => (hL26 w).2
  choose rr w801930 w452676 using hWW'
  let P: v115311 n → MvPolynomial (Fin 2) k := Sum.elim W
    (Sum.elim (fun x => Polynomial.aeval (X 0) (rr x.1 x.2)) ![A, U, Polynomial.aeval (X 0) r])
  refine ⟨P, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (w | x | t)
    · exact (hL26 w).1
    · exact w801930 x.1 x.2
    · fin_cases t
      · exact hA
      · exact hU
      · exact w496814
  · rintro (w | x | t) hs m hm
    · exact hs.elim
    · exact w222376 _ m hm
    · have ht: t = 2 := hs
      subst ht
      exact w222376 r m hm
  · show (w952269 (Polynomial.aeval (X 0) r)).Monic
    rw [w585129]
    exact hr
  · exact hL5
  · rintro (w | t | ⟨i, a, t⟩)
    · exact w452676 w
    · fin_cases t
      · exact h1
      · exact h2
      · exact h3
    · fin_cases t
      · by_cases ha: a = 0
        · simp [w309146, ha]
        · simpa [w309146, ha, P, W, DegreeBounds.up] using ((h4 i a).1 ha).1
      · by_cases ha: a = 0
        · simp [w309146, ha]
        · simpa [w309146, ha, P, W, DegreeBounds.up] using ((h4 i a).1 ha).2
      · exact (h4 i a).2
theorem w809179 {k: Type} [CommRing k] (P: MvPolynomial (Fin 2) k)
    (hP: ∀ m ∈ P.support, m 1 = 0): Polynomial.aeval (X 0) (w952269 P) = P := by
  have hc: (Polynomial.aeval (X 0: MvPolynomial (Fin 2) k)).comp
      (aeval ![Polynomial.X, 0]: MvPolynomial (Fin 2) k →ₐ[k] Polynomial k) =
      aeval ![X 0, 0] := by
    rw [MvPolynomial.comp_aeval]
    congr 1
    funext i
    fin_cases i <;> simp
  have h1: Polynomial.aeval (X 0) (w952269 P) = aeval ![(X 0: MvPolynomial (Fin 2) k), 0] P := by
    rw [w952269, ← hc]; rfl
  rw [h1]
  calc aeval ![(X 0: MvPolynomial (Fin 2) k), 0] P
        = aeval ![X 0, 0] (∑ m ∈ P.support, monomial m (P.coeff m)) := by
        rw [← P.as_sum]
    _ = ∑ m ∈ P.support, monomial m (P.coeff m) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [aeval_monomial, monomial_eq, Finsupp.prod_fintype _ _ (by simp),
          Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two, Fin.prod_univ_two, hP m hm]
        simp [algebraMap_eq]
    _ = P := P.as_sum.symm
theorem w435416 (n: ℕ) (c: Fin 4 → Fin 3 → ℤ) (f: Polynomial ℤ)
    (k: Type) [Field k] (D: MvPolynomial (Fin 2) k) (Q: k → Prop)
    (P: v115311 n → MvPolynomial (Fin 2) k)
    (h: w628822 n c f k D Q P): Arithmetic.LevelSeven.Field.v692232 n c f D Q := by
  obtain ⟨hL12, hL31, w817078, w498103, w512847⟩ := h
  have hL28: ∀ w j, Polynomial.aeval (X 0) (w952269 (P (.inr (.inl (w, j))))) =
      P (.inr (.inl (w, j))) := fun w j => w809179 _ (hL31 _ (by simp [w907179]))
  have hL29: Polynomial.aeval (X 0) (w952269 (P (.inr (.inr 2)))) = P (.inr (.inr 2)) :=
    w809179 _ (hL31 _ (by simp [w907179]))
  have hW: ∀ w: w487446, Arithmetic.LevelSeven.Field.w112121 n f D Q (P (.inl w)) := by
    intro w
    refine ⟨hL12 _, fun j => w952269 (P (.inr (.inl (w, j)))), fun j => ?_, ?_⟩
    · rw [hL28]; exact hL12 _
    · have := w512847 (.inl w)
      simp only [w309146, Sum.elim_inl] at this
      simp only [hL28, DegreeBounds.up]
      exact this
  refine ⟨P (.inl (.inl 0)), P (.inl (.inl 1)), P (.inl (.inl 2)), P (.inr (.inr 0)),
    P (.inr (.inr 1)), w952269 (P (.inr (.inr 2))), fun i a j => P (.inl (.inr (i, a, j))), ?_⟩
  dsimp only
  refine ⟨?_, fun i a j => hW _, hL12 _, hL12 _, w498103, w817078, ?_, ?_, ?_, ?_, ?_⟩
  · intro hL54 hPp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hPp
    rcases hPp with rfl | rfl | rfl <;> exact hW _
  · rw [hL29]; exact hL12 _
  · have := w512847 (.inr (.inl 0)); simpa [w309146, hL29, DegreeBounds.up] using this
  · have := w512847 (.inr (.inl 1)); simpa [w309146, DegreeBounds.up] using this
  · have := w512847 (.inr (.inl 2)); simpa [w309146, DegreeBounds.up] using this
  · intro i a
    refine ⟨fun ha => ⟨?_, ?_⟩, ?_⟩
    · have := w512847 (.inr (.inr (i, a, 0))); simpa [w309146, ha, DegreeBounds.up] using this
    · have := w512847 (.inr (.inr (i, a, 1))); simpa [w309146, ha, DegreeBounds.up] using this
    · have := w512847 (.inr (.inr (i, a, 2))); simpa [w309146, DegreeBounds.up] using this
theorem w679051 {k: Type} [CommRing k] {p q: MvPolynomial (Fin 2) k} {a: ℕ}
    (hp: p.totalDegree ≤ a) (hq: q.totalDegree ≤ a): (p+q).totalDegree ≤ a :=
  (totalDegree_add p q).trans (max_le hp hq)
theorem w591232 {k: Type} [CommRing k] {p q: MvPolynomial (Fin 2) k} {a: ℕ}
    (hp: p.totalDegree ≤ a) (hq: q.totalDegree ≤ a): (p - q).totalDegree ≤ a :=
  (totalDegree_sub p q).trans (max_le hp hq)
theorem w925372 {k: Type} [CommRing k] {p q: MvPolynomial (Fin 2) k} {a b: ℕ}
    (hp: p.totalDegree ≤ a) (hq: q.totalDegree ≤ b): (p*q).totalDegree ≤ a+b :=
  (totalDegree_mul p q).trans (Nat.add_le_add hp hq)
theorem w915302 {k: Type} [CommRing k] {p: MvPolynomial (Fin 2) k} {a: ℕ}
    (hp: p.totalDegree ≤ a) (m: ℕ): (p^m).totalDegree ≤ m*a :=
  (totalDegree_pow p m).trans (Nat.mul_le_mul_left m hp)
theorem w612480 {k: Type} [CommRing k] (s: Fin 2) :
    (X s: MvPolynomial (Fin 2) k).totalDegree ≤ 1 := by
  show (monomial (Finsupp.single s 1) (1: k)).totalDegree ≤ 1
  exact (totalDegree_monomial_le _ _).trans (by simp)
theorem w811941 {k: Type} [CommRing k] (z: ℤ) :
    ((z: MvPolynomial (Fin 2) k)).totalDegree = 0 := by
  rw [← map_intCast (C: k →+* MvPolynomial (Fin 2) k) z, totalDegree_C]
theorem w786009 {k: Type} [CommRing k] (f: Polynomial ℤ) :
    (Polynomial.aeval (X 0: MvPolynomial (Fin 2) k) f).totalDegree ≤ f.natDegree := by
  rw [Polynomial.aeval_eq_sum_range]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  rw [zsmul_eq_mul]
  refine (w925372 (w811941 (k := k) (f.coeff i)).le
    (w915302 (w612480 (k := k) 0) i)).trans ?_
  have := Finset.mem_range.mp hi
  omega
theorem w569656 {k: Type} [CommRing k] (c: Fin 4 → Fin 3 → ℤ) (i: Fin 4) :
    (natDegreeNeEval c 1 (X 0) (X 1) i: MvPolynomial (Fin 2) k).totalDegree ≤ 1 := by
  unfold natDegreeNeEval
  refine w679051 (w679051 ?_ ?_) ?_
  · rw [mul_one, w811941]; omega
  · exact (w925372 (w811941 (k := k) _).le (w612480 0)).trans (by omega)
  · exact (w925372 (w811941 (k := k) _).le (w612480 1)).trans (by omega)
theorem w624879 (n: ℕ) (c: Fin 4 → Fin 3 → ℤ) (f: Polynomial ℤ) (k: Type) [CommRing k]
    (P: v115311 n → MvPolynomial (Fin 2) k) (hP: ∀ s, (P s).totalDegree ≤ w354734 n)
    (hf: f.natDegree ≤ 6*n^2) (hn: 1 ≤ n) (e: w647678) :
    (w309146 n c f k P e).totalDegree ≤ w154632 n := by
  have h4: 12*n^4 ≤ w354734 n := by
    have hL51: n^4 ≤ n^7 := Nat.pow_le_pow_right hn (by norm_num)
    have hL56: (9: ℕ)^2 ≤ 9^7 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
    unfold w354734
    rw [mul_pow]
    nlinarith
  have hN: n+14 ≤ v258725 n := by unfold v258725; nlinarith
  have hn2: n^2 ≤ n^4 := Nat.pow_le_pow_right hn (by norm_num)
  unfold w154632
  set d := w354734 n
  have hL19: 1 ≤ d := by nlinarith [Nat.one_le_pow 4 n hn]
  have hF: (Polynomial.aeval (X 0: MvPolynomial (Fin 2) k) f).totalDegree ≤ d :=
    (w786009 f).trans (by nlinarith)
  have hφ: ((Polynomial.aeval (X 0: MvPolynomial (Fin 2) k) f)^(2*n^2)).totalDegree ≤ d :=
    (totalDegree_pow _ _).trans (by
      have := w786009 (k := k) f
      calc 2*n^2*_ ≤ 2*n^2*(6*n^2) := Nat.mul_le_mul_left _ (this.trans hf)
        _ = 12*n^4 := by ring
        _ ≤ d := h4)
  have hl: ∀ i, (natDegreeNeEval c 1 (X 0) (X 1) i: MvPolynomial (Fin 2) k).totalDegree ≤ d :=
    fun i => (w569656 c i).trans hL19
  have hL50: v258725 n*d ≤ 3*v258725 n*d := by nlinarith
  rcases e with w | t | ⟨i, a, t⟩
  · simp only [w309146, Sum.elim_inl]
    refine w679051 ((w915302 (hP _) n).trans (by nlinarith)) ?_
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
    refine (w925372 (w925372 (hP _) (w915302 (hP _) _))
      (w915302 hφ _)).trans ?_
    have hj: (j: ℕ)+(n - (j: ℕ)) = n := by have := j.2; omega
    calc d+(j: ℕ)*d+(n - (j: ℕ))*d = d+((j: ℕ)+(n - (j: ℕ)))*d := by ring
      _ = d+n*d := by rw [hj]
      _ ≤ 3*v258725 n*d := by nlinarith
  · fin_cases t <;> simp only [w309146, Sum.elim_inr, Sum.elim_inl] <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    · exact (w591232 (w925372 (hP _) (hP _)) ((hP _).trans (by omega))).trans
        (by nlinarith)
    · have h1 := w925372 (w925372 hF (hP (.inl (.inl 1))))
        (w915302 hφ (n - 1))
      have h2: (n - 1)*d+d = n*d := by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hn]
      refine (w591232 ((w915302 (hP _) n).trans (Nat.le_add_right _ d))
        (h1.trans (by omega))).trans (by nlinarith)
    · refine w591232 (w591232 ?_ (hφ.trans (by nlinarith)))
        ((w925372 hF (hP _)).trans (by nlinarith))
      exact (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ =>
        (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a _ => (hP _).trans (by nlinarith)))
  · have hm: v258725 n / v490912 a ≤ v258725 n := Nat.div_le_self _ _
    have hm' : v258725 n / v490912 a*d ≤ v258725 n*d := Nat.mul_le_mul_right _ hm
    have ha: (a: ℕ) ≤ 6 := by have := a.2; omega
    have ha' : (a: ℕ)*d ≤ 6*d := Nat.mul_le_mul_right _ ha
    fin_cases t <;> simp only [w309146, Sum.elim_inr] <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;>
      try split_ifs
    · rw [totalDegree_zero]; omega
    · refine w591232 (w591232 ?_ ?_) ?_
      · exact (w925372 (w925372 (hP _) (hl _)) hφ).trans (by nlinarith)
      · exact (w925372 (hP _) (hP _)).trans (by nlinarith)
      · exact (w925372 (w925372 hF (hP _)) hφ).trans (by nlinarith)
    · rw [totalDegree_zero]; omega
    · refine w591232 ?_ ?_
      · exact (w925372 (hP _) (w915302 (hP _) _)).trans (by nlinarith)
      · refine (w925372 (w679051 (a := 8*d) ?_ ?_) (w915302 hφ _)).trans
          (by nlinarith)
        · exact (w925372 (hl _) (hP _)).trans (by omega)
        · exact (w925372 (w915302 hF 7) (hP _)).trans (by omega)
    · refine w591232 ?_ ?_
      · refine (w925372 (w591232 (a := v258725 n*d+d) ?_ ?_)
          (w915302 hφ _)).trans (by nlinarith)
        · exact (w925372 (hP _) (hP _)).trans (by nlinarith)
        · exact w925372 (w915302 hF _) (hP _)
      · exact (w925372 (w915302 (hP _) _) (hP _)).trans (by nlinarith)
theorem w839404 {τ R: Type} [CommRing R] (N: R → ℕ) (hL4: N 0 = 0)
    (p: MvPolynomial τ R) (s: Finset (τ →₀ ℕ)) (hs: p.support ⊆ s) :
    ∑ m ∈ p.support, N (p.coeff m) = ∑ m ∈ s, N (p.coeff m) := by
  apply Finset.sum_subset hs
  intro m _ hm
  rw [notMem_support_iff.mp hm, hL4]
theorem w509430 {τ R: Type} [CommRing R] (N: R → ℕ) (hL4: N 0 = 0)
    (hL18: ∀ a b, N (a+b) ≤ N a+N b) (p q: MvPolynomial τ R) :
    ∑ m ∈ (p+q).support, N ((p+q).coeff m) ≤
      ∑ m ∈ p.support, N (p.coeff m) + ∑ m ∈ q.support, N (q.coeff m) := by
  rw [w839404 N hL4 (p+q) _ support_add,
    w839404 N hL4 p (p.support ∪ q.support) Finset.subset_union_left,
    w839404 N hL4 q (p.support ∪ q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by rw [MvPolynomial.coeff_add]; exact hL18 _ _
theorem w155569 {τ R: Type} [CommRing R] (N: R → ℕ) (hneg: ∀ a, N (-a) = N a)
    (p: MvPolynomial τ R) :
    ∑ m ∈ (-p).support, N ((-p).coeff m) = ∑ m ∈ p.support, N (p.coeff m) := by
  rw [support_neg]
  exact Finset.sum_congr rfl fun m _ => by rw [coeff_neg, hneg]
theorem w668073 {τ R: Type} [CommRing R] (N: R → ℕ) (hL4: N 0 = 0)
    (hmul: ∀ a b, N (a*b) ≤ N a*N b) (i: τ →₀ ℕ) (c: R) (q: MvPolynomial τ R) :
    ∑ m ∈ (monomial i c*q).support, N ((monomial i c*q).coeff m) ≤
      N c * ∑ m ∈ q.support, N (q.coeff m) := by
  have hs: (monomial i c*q).support ⊆ q.support.image (fun j => i+j) := by
    intro m hm
    rw [MvPolynomial.mem_support_iff, coeff_monomial_mul'] at hm
    split_ifs at hm with h
    · rw [Finset.mem_image]
      refine ⟨m - i, ?_, add_tsub_cancel_of_le h⟩
      rw [MvPolynomial.mem_support_iff]
      intro h0
      rw [h0, mul_zero] at hm
      exact hm rfl
    · exact absurd rfl hm
  rw [w839404 N hL4 _ _ hs,
    Finset.sum_image (fun a _ b _ h => add_left_cancel h), Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => by rw [coeff_monomial_mul]; exact hmul _ _
theorem w673833 {τ R: Type} [CommRing R] (N: R → ℕ) (hL4: N 0 = 0)
    (hL18: ∀ a b, N (a+b) ≤ N a+N b) (hmul: ∀ a b, N (a*b) ≤ N a*N b)
    (p q: MvPolynomial τ R) :
    ∑ m ∈ (p*q).support, N ((p*q).coeff m) ≤
      (∑ m ∈ p.support, N (p.coeff m)) * ∑ m ∈ q.support, N (q.coeff m) := by
  have hsum := Finset.le_sum_of_subadditive (fun r: MvPolynomial τ R =>
      ∑ m ∈ r.support, N (r.coeff m)) (by simp) (w509430 N hL4 hL18) p.support
    (fun i => monomial i (p.coeff i)*q)
  have hp: p*q = ∑ i ∈ p.support, monomial i (p.coeff i)*q := by
    conv_lhs => rw [as_sum p]
    rw [Finset.sum_mul]
  rw [hp]
  refine hsum.trans ?_
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => w668073 N hL4 hmul i _ q
theorem w767293 {σ: Type} (P: MvPolynomial (Fin 2) (MvPolynomial σ ℤ))
    (m: Fin 2 →₀ ℕ): (P.coeff m).totalDegree ≤ w525959 P := by
  by_cases hm: m ∈ P.support
  · exact Finset.le_sup (f := fun m => (P.coeff m).totalDegree) hm
  · rw [notMem_support_iff.mp hm, totalDegree_zero]
    exact Nat.zero_le _
theorem w367361 {σ: Type} (P Q: MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) :
    w225675 (P+Q) ≤ w225675 P+w225675 Q ∧ w225675 (P*Q) ≤ w225675 P*w225675 Q ∧ w225675 (-P) = w225675 P ∧
      w525959 (P+Q) ≤ max (w525959 P) (w525959 Q) ∧ w525959 (P*Q) ≤ w525959 P+w525959 Q ∧
        w525959 (-P) = w525959 P := by
  have ha: ∀ r s: MvPolynomial σ ℤ, ∑ a ∈ (r+s).support, ((r+s).coeff a).natAbs ≤
      ∑ a ∈ r.support, (r.coeff a).natAbs + ∑ a ∈ s.support, (s.coeff a).natAbs :=
    w509430 Int.natAbs Int.natAbs_zero Int.natAbs_add_le
  have hm: ∀ r s: MvPolynomial σ ℤ, ∑ a ∈ (r*s).support, ((r*s).coeff a).natAbs ≤
      (∑ a ∈ r.support, (r.coeff a).natAbs) * ∑ a ∈ s.support, (s.coeff a).natAbs :=
    w673833 Int.natAbs Int.natAbs_zero Int.natAbs_add_le
      (fun a b => (Int.natAbs_mul a b).le)
  have h0: ∑ a ∈ (0: MvPolynomial σ ℤ).support,
      ((0: MvPolynomial σ ℤ).coeff a).natAbs = 0 := by
    simp
  refine ⟨w509430 (fun r: MvPolynomial σ ℤ => ∑ a ∈ r.support, (r.coeff a).natAbs)
      h0 ha P Q,
    w673833 (fun r: MvPolynomial σ ℤ => ∑ a ∈ r.support, (r.coeff a).natAbs) h0 ha hm P Q,
    w155569 (fun r: MvPolynomial σ ℤ => ∑ a ∈ r.support, (r.coeff a).natAbs)
      (fun r => w155569 Int.natAbs Int.natAbs_neg r) P, ?_, ?_, ?_⟩
  · refine Finset.sup_le fun m _ => ?_
    rw [MvPolynomial.coeff_add]
    exact (totalDegree_add _ _).trans
      (max_le_max (w767293 P m) (w767293 Q m))
  · refine Finset.sup_le fun m _ => ?_
    rw [coeff_mul]
    exact (totalDegree_finsetSum _ _).trans (Finset.sup_le fun x _ => (totalDegree_mul _ _).trans
      (add_le_add (w767293 P x.1) (w767293 Q x.2)))
  · unfold w525959
    rw [support_neg]
    simp only [coeff_neg, totalDegree_neg]
theorem w437905 {σ: Type} (m: Fin 2 →₀ ℕ) (z: ℤ) :
    w225675 (monomial m (C z): MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) ≤ z.natAbs ∧
      w525959 (monomial m (C z): MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) = 0 := by
  by_cases hz: z = 0
  · subst hz
    simp [w225675, w525959]
  · have hL30: (C z: MvPolynomial σ ℤ) ≠ 0 := by simpa using hz
    refine ⟨le_of_eq ?_, ?_⟩
    · simp only [w225675, support_monomial, hL30, Finset.sum_singleton, coeff_monomial, ↓reduceIte]
      simp only [C_apply, support_monomial, hz, Finset.sum_singleton, coeff_monomial, ↓reduceIte]
    · simp only [w525959, support_monomial, hL30, Finset.sup_singleton, coeff_monomial, ↓reduceIte,
        totalDegree_C]
theorem w854151 {σ: Type} (m: Fin 2 →₀ ℕ) (z: ℤ) :
    ((z: MvPolynomial (Fin 2) (MvPolynomial σ ℤ))*monomial m 1) = monomial m (C z) := by
  rw [← map_intCast (C: MvPolynomial σ ℤ →+* MvPolynomial (Fin 2) (MvPolynomial σ ℤ)),
    ← map_intCast (C: ℤ →+* MvPolynomial σ ℤ), Int.cast_id, C_mul_monomial, mul_one]
theorem w586151 {σ ι: Type} (s: Finset ι)
    (g: ι → MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) (hg: ∀ i ∈ s, w525959 (g i) = 0) :
    w225675 (∑ i ∈ s, g i) ≤ ∑ i ∈ s, w225675 (g i) ∧ w525959 (∑ i ∈ s, g i) = 0 := by
  induction s using Finset.induction_on with
  | empty => simp [w225675, w525959]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ih' := ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))
    have hD := w367361 (g a) (∑ i ∈ s, g i)
    have hga := hg a (Finset.mem_insert_self a s)
    refine ⟨hD.1.trans (Nat.add_le_add_left ih'.1 _), Nat.le_zero.mp ?_⟩
    calc w525959 (g a + ∑ i ∈ s, g i) ≤ max (w525959 (g a)) (w525959 (∑ i ∈ s, g i)) := hD.2.2.2.1
      _ = 0 := by rw [hga, ih'.2]; rfl
theorem w027253 (n: ℕ) (c: Fin 4 → Fin 3 → ℤ) (f: Polynomial ℤ) (σ: Type)
    (hc: ∀ i j, (c i j).natAbs ≤ 2^n) (hf1: f.natDegree ≤ 6*n^2)
    (hf2: ∀ i, |f.coeff i| ≤ (w123713 n: ℤ)) :
    w225675 (Polynomial.aeval (X 0) f: MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) ≤
            (6*n^2+1)*w123713 n ∧
      w525959 (Polynomial.aeval (X 0) f: MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) = 0 ∧
      (∀ i, w225675 (natDegreeNeEval c 1 (X 0) (X 1) i: MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) ≤ 3*2^n ∧
        w525959 (natDegreeNeEval c 1 (X 0) (X 1) i: MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) = 0) ∧
      ∀ (P: MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) (k: ℕ),
        w225675 (P^k) ≤ w225675 P^k ∧ w525959 (P^k) ≤ k*w525959 P := by
  have hL3: ∀ (P: MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) (k: ℕ),
      w225675 (P^k) ≤ w225675 P^k ∧ w525959 (P^k) ≤ k*w525959 P := by
    intro P k
    induction k with
    | zero =>
      have h1 := w437905 (σ := σ) 0 1
      rw [← C_apply, map_one] at h1
      simp only [pow_zero, zero_mul]
      exact ⟨by simpa using h1.1, h1.2.le⟩
    | succ k ih =>
      have hD := w367361 (P^k) P
      rw [pow_succ, pow_succ]
      refine ⟨hD.2.1.trans (Nat.mul_le_mul_right _ ih.1), hD.2.2.2.2.1.trans ?_⟩
      rw [Nat.succ_mul]
      exact Nat.add_le_add_right ih.2 _
  have hL8: ∀ (z: ℤ) (m: Fin 2 →₀ ℕ),
      w225675 ((z: MvPolynomial (Fin 2) (MvPolynomial σ ℤ))*monomial m 1) ≤ z.natAbs ∧
        w525959 ((z: MvPolynomial (Fin 2) (MvPolynomial σ ℤ))*monomial m 1) = 0 := by
    intro z m
    rw [w854151]
    exact w437905 m z
  refine ⟨?_, ?_, ?_, hL3⟩
  · rw [Polynomial.aeval_eq_sum_range]
    simp only [zsmul_eq_mul, X_pow_eq_monomial]
    have hs := w586151 (Finset.range (f.natDegree+1))
      (fun i => ((f.coeff i: ℤ): MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) *
        monomial (Finsupp.single 0 i) 1) (fun i _ => (hL8 _ _).2)
    refine hs.1.trans ?_
    calc ∑ i ∈ Finset.range (f.natDegree+1), w225675 (((f.coeff i: ℤ) :
          MvPolynomial (Fin 2) (MvPolynomial σ ℤ))*monomial (Finsupp.single 0 i) 1)
        ≤ ∑ _i ∈ Finset.range (f.natDegree+1), w123713 n := by
          refine Finset.sum_le_sum fun i _ => (hL8 _ _).1.trans ?_
          have h3: ((f.coeff i).natAbs: ℤ) ≤ (w123713 n: ℤ) := by
            rw [Int.natCast_natAbs]; exact hf2 i
          exact_mod_cast h3
      _ = (f.natDegree+1)*w123713 n := by simp
      _ ≤ (6*n^2+1)*w123713 n := Nat.mul_le_mul_right _ (by omega)
  · rw [Polynomial.aeval_eq_sum_range]
    simp only [zsmul_eq_mul, X_pow_eq_monomial]
    exact (w586151 _ _ (fun i _ => (hL8 _ _).2)).2
  · intro i
    have e: (natDegreeNeEval c 1 (X 0) (X 1) i: MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) =
        ∑ j: Fin 3, ((c i j: ℤ): MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) *
          monomial (![0, Finsupp.single 0 1, Finsupp.single 1 1] j) 1 := by
      simp [natDegreeNeEval, Fin.sum_univ_three, X, ← C_apply]
    rw [e]
    have hs := w586151 (Finset.univ: Finset (Fin 3))
      (fun j => ((c i j: ℤ): MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) *
        monomial (![0, Finsupp.single 0 1, Finsupp.single 1 1] j) 1) (fun j _ => (hL8 _ _).2)
    refine ⟨hs.1.trans ?_, hs.2⟩
    calc ∑ j: Fin 3, w225675 (((c i j: ℤ): MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) *
          monomial (![0, Finsupp.single 0 1, Finsupp.single 1 1] j) 1)
        ≤ ∑ _j: Fin 3, 2^n := Finset.sum_le_sum fun j _ => (hL8 _ _).1.trans (hc i j)
      _ = 3*2^n := by simp
theorem w949943 {σ: Type} {Y j j' d d' : ℕ} {P Q: MvPolynomial (Fin 2) (MvPolynomial σ ℤ)}
    (hP: w225675 P ≤ Y^j ∧ w525959 P ≤ d) (hQ: w225675 Q ≤ Y^j' ∧ w525959 Q ≤ d') :
    w225675 (P*Q) ≤ Y^(j+j') ∧ w525959 (P*Q) ≤ d+d' := by
  obtain ⟨-, h2, -, -, h5, -⟩ := w367361 P Q
  refine ⟨h2.trans ?_, h5.trans (Nat.add_le_add hP.2 hQ.2)⟩
  rw [pow_add]
  exact Nat.mul_le_mul hP.1 hQ.1
theorem w918821 {σ: Type} {Y j d: ℕ} {P: MvPolynomial (Fin 2) (MvPolynomial σ ℤ)} (k: ℕ)
    (hL3: w225675 (P^k) ≤ w225675 P^k ∧ w525959 (P^k) ≤ k*w525959 P)
    (hP: w225675 P ≤ Y^j ∧ w525959 P ≤ d): w225675 (P^k) ≤ Y^(k*j) ∧ w525959 (P^k) ≤ k*d := by
  refine ⟨hL3.1.trans ?_, hL3.2.trans (Nat.mul_le_mul_left k hP.2)⟩
  rw [Nat.mul_comm k j, pow_mul]
  exact Nat.pow_le_pow_left hP.1 k
theorem w665719 {σ: Type} {Y j d D V: ℕ} {P: MvPolynomial (Fin 2) (MvPolynomial σ ℤ)}
    (hY: 1 ≤ Y) (hP: w225675 P ≤ Y^j ∧ w525959 P ≤ d) (hj: j ≤ D) (hd: d ≤ V) :
    w225675 P ≤ 1*Y^D ∧ w525959 P ≤ V :=
  ⟨by rw [one_mul]; exact hP.1.trans (Nat.pow_le_pow_right hY hj), hP.2.trans hd⟩
theorem w515740 {σ: Type} {Z V a b: ℕ} {P Q: MvPolynomial (Fin 2) (MvPolynomial σ ℤ)}
    (hP: w225675 P ≤ a*Z ∧ w525959 P ≤ V) (hQ: w225675 Q ≤ b*Z ∧ w525959 Q ≤ V) :
    w225675 (P+Q) ≤ (a+b)*Z ∧ w525959 (P+Q) ≤ V := by
  obtain ⟨h1, -, -, h4, -, -⟩ := w367361 P Q
  refine ⟨h1.trans ?_, h4.trans (max_le hP.2 hQ.2)⟩
  rw [add_mul]
  exact Nat.add_le_add hP.1 hQ.1
theorem w834743 {σ: Type} {Z V a b: ℕ} {P Q: MvPolynomial (Fin 2) (MvPolynomial σ ℤ)}
    (hP: w225675 P ≤ a*Z ∧ w525959 P ≤ V) (hQ: w225675 Q ≤ b*Z ∧ w525959 Q ≤ V) :
    w225675 (P - Q) ≤ (a+b)*Z ∧ w525959 (P - Q) ≤ V := by
  obtain ⟨-, -, h3, -, -, hL15⟩ := w367361 Q Q
  rw [sub_eq_add_neg]
  exact w515740 hP ⟨by rw [h3]; exact hQ.1, by rw [hL15]; exact hQ.2⟩
theorem w200437 {σ ι: Type} {Z V a: ℕ} (s: Finset ι)
    (g: ι → MvPolynomial (Fin 2) (MvPolynomial σ ℤ))
    (h: ∀ i ∈ s, w225675 (g i) ≤ a*Z ∧ w525959 (g i) ≤ V) :
    w225675 (∑ i ∈ s, g i) ≤ (s.card*a)*Z ∧ w525959 (∑ i ∈ s, g i) ≤ V := by
  induction s using Finset.induction_on with
  | empty => simp [w225675, w525959]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, Nat.add_mul, Nat.add_comm,
      Nat.one_mul]
    exact w515740 (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
theorem w551046 {σ: Type} {Z V a b: ℕ} {P: MvPolynomial (Fin 2) (MvPolynomial σ ℤ)}
    (hP: w225675 P ≤ a*Z ∧ w525959 P ≤ V) (hab: a ≤ b): w225675 P ≤ b*Z ∧ w525959 P ≤ V :=
  ⟨hP.1.trans (Nat.mul_le_mul_right Z hab), hP.2⟩
theorem w994516 (n: ℕ) (hn: 1 ≤ n): v258725 n+2+v258725 n*(2*n^2) ≤ w354734 n := by
  have h1: 1 ≤ n^2 := Nat.one_le_pow _ _ hn
  have h2: n ≤ n^2 := by nlinarith
  have h3: n^4 ≤ n^7 := Nat.pow_le_pow_right hn (by norm_num)
  have h4: 1 ≤ n^4 := Nat.one_le_pow _ _ hn
  have h5: n^2*n^2 = n^4 := by ring
  have hL15: w354734 n = 4782969*n^7 := by unfold w354734; ring
  have h7: v258725 n ≤ 252*n^2 := by unfold v258725; nlinarith
  have w376869: v258725 n*(2*n^2+1) ≤ 252*n^2*(3*n^2) :=
    Nat.mul_le_mul h7 (by omega)
  rw [hL15]
  nlinarith
theorem w898853 (n: ℕ) (c: Fin 4 → Fin 3 → ℤ) (f: Polynomial ℤ) {σ: Type}
    (T: v115311 n → MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) (M: ℕ) (hM: 1 ≤ M)
    (hT: ∀ s, w225675 (T s) ≤ M ∧ w525959 (T s) ≤ 1) (hn: 1 ≤ n) (hc: ∀ i j, (c i j).natAbs ≤ 2^n)
    (hf1: f.natDegree ≤ 6*n^2) (hf2: ∀ i, |f.coeff i| ≤ (w123713 n: ℤ)) (e: w647678) :
    w225675 (w309146 n c f _ T e) ≤ (n+90)*w461455 n M^w354734 n ∧ w525959 (w309146 n c f _ T e) ≤ v258725 n+1 := by
  obtain ⟨hF, hF0, hL32, hL3⟩ := w027253 n c f σ hc hf1 hf2
  have hL11: w461455 n M = 4*M*2^n*(6*n^2+1)*(w123713 n+1) := rfl
  have h2n: 1 ≤ 2^n := Nat.one_le_two_pow
  have hL7: M ≤ w461455 n M := by
    rw [hL11, show 4*M*2^n*(6*n^2+1)*(w123713 n+1) =
      M*(4*2^n*(6*n^2+1)*(w123713 n+1)) by ring]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have hL2: 1 ≤ w461455 n M := hM.trans hL7
  have hL49: (6*n^2+1)*w123713 n ≤ w461455 n M := by
    rw [hL11, show 4*M*2^n*(6*n^2+1)*(w123713 n+1) =
      (6*n^2+1)*(w123713 n+1)*(4*M*2^n) by ring]
    calc (6*n^2+1)*w123713 n ≤ (6*n^2+1)*(w123713 n+1) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := Nat.le_mul_of_pos_right _ (by positivity)
  have hL36: 3*2^n ≤ w461455 n M := by
    rw [hL11, show 4*M*2^n*(6*n^2+1)*(w123713 n+1) =
      4*2^n*(M*(6*n^2+1)*(w123713 n+1)) by ring]
    calc 3*2^n ≤ 4*2^n := by omega
      _ ≤ _ := Nat.le_mul_of_pos_right _ (by positivity)
  have hN1: n ≤ v258725 n := by unfold v258725; nlinarith
  have hL55: 7 ≤ v258725 n := by unfold v258725; nlinarith
  have hL40 := w994516 n hn
  set F: MvPolynomial (Fin 2) (MvPolynomial σ ℤ) := Polynomial.aeval (X 0) f with w517647
  have hL1: ∀ s, w225675 (T s) ≤ w461455 n M^1 ∧ w525959 (T s) ≤ 1 :=
    fun s => ⟨by rw [pow_one]; exact (hT s).1.trans hL7, (hT s).2⟩
  have hL9: w225675 F ≤ w461455 n M^1 ∧ w525959 F ≤ 0 := ⟨by rw [pow_one]; exact hF.trans hL49, hF0.le⟩
  have bL: ∀ i, w225675 (natDegreeNeEval c 1 (X 0) (X 1) i: MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) ≤
      w461455 n M^1 ∧ w525959 (natDegreeNeEval c 1 (X 0) (X 1) i: MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) ≤ 0 :=
    fun i => ⟨by rw [pow_one]; exact (hL32 i).1.trans hL36, (hL32 i).2.le⟩
  have hL6: ∀ k ≤ v258725 n, w225675 ((F^(2*n^2))^k) ≤ w461455 n M^(v258725 n*(2*n^2)) ∧
      w525959 ((F^(2*n^2))^k) ≤ 0 := by
    intro k hk
    have h := w918821 k (hL3 _ _) (w918821 (2*n^2) (hL3 _ _) hL9)
    refine ⟨h.1.trans (Nat.pow_le_pow_right hL2 ?_), by simpa using h.2⟩
    rw [Nat.mul_one]
    exact Nat.mul_le_mul_right _ hk
  have hL16: w225675 (F^(2*n^2)) ≤ w461455 n M^(v258725 n*(2*n^2)) ∧
      w525959 (F^(2*n^2)) ≤ 0 := by
    simpa using hL6 1 (by omega)
  generalize v258725 n*(2*n^2) = C at hL6 hL16 hL40
  rcases e with w | t | ⟨i, a, t⟩
  · simp only [w309146, Sum.elim_inl]
    refine w551046 (w515740
      (w665719 hL2 (w918821 n (hL3 _ _) (hL1 _)) (by omega) (by omega))
      (w200437 _ _ fun j _ => w665719 hL2 (w949943 (w949943 (hL1 _)
        (w918821 j (hL3 _ _) (hL1 _))) (hL6 (n - j) (by omega))) ?_ ?_)) ?_
    · have := j.isLt; omega
    · have := j.isLt; omega
    · simp; omega
  · have hS: ∀ {P: MvPolynomial (Fin 2) (MvPolynomial σ ℤ)} {b: ℕ},
        w225675 P ≤ b*w461455 n M^w354734 n ∧ w525959 P ≤ v258725 n+1 → b ≤ n+90 →
        w225675 P ≤ (n+90)*w461455 n M^w354734 n ∧ w525959 P ≤ v258725 n+1 := fun h hb => w551046 h hb
    fin_cases t <;>
      simp only [w309146, Sum.elim_inl, Sum.elim_inr, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
    · exact hS (w834743 (w665719 hL2 (w949943 (hL1 _) (hL1 _)) (by omega)
        (by omega)) (w665719 hL2 (hL1 _) (by omega) (by omega))) (by omega)
    · exact hS (w834743
        (w665719 hL2 (w918821 n (hL3 _ _) (hL1 _)) (by omega) (by omega))
        (w665719 hL2 (w949943 (w949943 hL9 (hL1 _)) (hL6 (n - 1) (by omega)))
          (by omega) (by omega))) (by omega)
    · refine hS (w834743 (w834743
        (w200437 _ _ fun i _ => w200437 _ _ fun a _ =>
          w665719 hL2 (hL1 _) (by omega) (by omega))
        (w665719 hL2 hL16 (by omega) (by omega)))
        (w665719 hL2 (w949943 hL9 (hL1 _)) (by omega) (by omega))) ?_
      simp only [Finset.card_univ, Fintype.card_fin]
      omega
  · have hS: ∀ {P: MvPolynomial (Fin 2) (MvPolynomial σ ℤ)} {b: ℕ},
        w225675 P ≤ b*w461455 n M^w354734 n ∧ w525959 P ≤ v258725 n+1 → b ≤ n+90 →
        w225675 P ≤ (n+90)*w461455 n M^w354734 n ∧ w525959 P ≤ v258725 n+1 := fun h hb => w551046 h hb
    have h0: w225675 (0: MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) = 0 ∧
        w525959 (0: MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) = 0 := by simp [w225675, w525959]
    have ha := a.isLt
    have hq := Nat.div_le_self (v258725 n) (v490912 a)
    fin_cases t <;>
      simp only [w309146, Sum.elim_inr, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
    · split_ifs
      · rw [h0.1, h0.2]; omega
      · exact hS (w834743 (w834743
          (w665719 hL2 (w949943 (w949943 (hL1 _) (bL _)) hL16) (by omega)
            (by omega))
          (w665719 hL2 (w949943 (hL1 _) (hL1 _)) (by omega) (by omega)))
          (w665719 hL2 (w949943 (w949943 hL9 (hL1 _)) hL16) (by omega)
            (by omega))) (by omega)
    · split_ifs
      · rw [h0.1, h0.2]; omega
      · rw [add_mul]
        exact hS (w834743
          (w665719 hL2 (w949943 (hL1 _) (w918821 _ (hL3 _ _) (hL1 _)))
            (by omega) (by omega))
          (w515740
            (w665719 hL2 (w949943 (w949943 (bL _) (hL1 _)) (hL6 _ (by omega)))
              (by omega) (by omega))
            (w665719 hL2 (w949943 (w949943 (w918821 7 (hL3 _ _) hL9)
              (hL1 _)) (hL6 _ (by omega))) (by omega) (by omega)))) (by omega)
    · rw [sub_mul]
      generalize v258725 n / v490912 a = q at hq ⊢
      exact hS (w834743 (w834743
        (w665719 hL2 (w949943 (w949943 (hL1 _) (hL1 _)) (hL6 q hq)) (by omega)
          (by omega))
        (w665719 hL2 (w949943 (w949943 (w918821 _ (hL3 _ _) hL9)
          (hL1 _)) (hL6 q hq)) (by omega) (by omega)))
        (w665719 hL2 (w949943 (w918821 q (hL3 _ _) (hL1 _)) (hL1 _)) (by omega)
          (by omega))) (by omega)
theorem w390304 (n: ℕ): 9*n ≤ 16^n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h1: 1 ≤ 16^k := Nat.one_le_pow _ _ (by norm_num)
    rw [pow_succ]
    omega
theorem w633698 (n: ℕ) (hn: 1 ≤ n): w154632 n+1 ≤ (9*n)^11 := by
  have h7: 1 ≤ (9*n)^7 := Nat.one_le_pow _ _ (by omega)
  have h4: 3*v258725 n+1 ≤ (9*n)^4 := by
    unfold v258725
    have a: n ≤ n^2 := by nlinarith
    have b: n^2 ≤ n^4 := Nat.pow_le_pow_right hn (by norm_num)
    have c: 1 ≤ n^2 := by nlinarith
    rw [mul_pow]
    norm_num
    omega
  calc w154632 n+1 ≤ (3*v258725 n+1)*(9*n)^7 := by
        unfold w154632 w354734
        rw [add_mul, one_mul]
        omega
    _ ≤ (9*n)^4*(9*n)^7 := Nat.mul_le_mul_right _ h4
    _ = (9*n)^11 := by rw [← pow_add]
theorem w769300 (n: ℕ) (hn: 1 ≤ n): (w154632 n+1)^2 ≤ 2^(88*n) := by
  calc (w154632 n+1)^2 ≤ ((9*n)^11)^2 :=
        Nat.pow_le_pow_left (w633698 n hn) 2
    _ ≤ ((16^n)^11)^2 := Nat.pow_le_pow_left (Nat.pow_le_pow_left (w390304 n) 11) 2
    _ = 2^(88*n) := by
        rw [← pow_mul, ← pow_mul, show (16: ℕ) = 2^4 by norm_num, ← pow_mul]
        congr 1
        ring
theorem w396247 (n: ℕ) (hn: 1 ≤ n): w461455 n ((w154632 n+1)^2) ≤ 2^(200*n^2) := by
  have hL15: 6*n^2+1 ≤ 2^(8*n) := by
    calc 6*n^2+1 ≤ (9*n)^2 := by nlinarith
      _ ≤ (16^n)^2 := Nat.pow_le_pow_left (w390304 n) 2
      _ = 2^(8*n) := by
          rw [← pow_mul, show (16: ℕ) = 2^4 by norm_num, ← pow_mul]
          congr 1
          ring
  have hH: w123713 n+1 ≤ 2^((5*n+5)^2+1) := by
    unfold w123713
    have: 1 ≤ 2^(5*n+5)^2 := Nat.one_le_two_pow
    rw [pow_succ (2: ℕ) ((5*n+5)^2)]
    omega
  have hE: 2+88*n+n+8*n+((5*n+5)^2+1) ≤ 200*n^2 := by nlinarith
  calc w461455 n ((w154632 n+1)^2)
        ≤ 2^2*2^(88*n)*2^n*2^(8*n)*2^((5*n+5)^2+1) := by
          unfold w461455
          exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
            (by norm_num) (w769300 n hn)) le_rfl) hL15) hH
    _ = 2^(2+88*n+n+8*n+((5*n+5)^2+1)) := by simp only [pow_add]
    _ ≤ 2^(200*n^2) := Nat.pow_le_pow_right (by norm_num) hE
theorem w939775 (n: ℕ) (hn: 1 ≤ n): n+91+200*n^2*w354734 n ≤ w354734 n^4 := by
  have hq: 1 ≤ w354734 n := Nat.one_le_pow _ _ (by omega)
  have h2: 1 ≤ n^2 := Nat.one_le_pow _ _ (by omega)
  have a: n ≤ n^2 := by nlinarith
  have b: n^2 ≤ n^4 := Nat.pow_le_pow_right hn (by norm_num)
  have hL42: 292*n^2 ≤ w354734 n := by
    unfold w354734
    calc 292*n^2 ≤ 9^7*n^2 := Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ 9^7*n^7 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (by norm_num))
      _ = (9*n)^7 := by rw [mul_pow]
  have hq3: 1 ≤ w354734 n^2 := Nat.one_le_pow _ _ (by omega)
  calc n+91+200*n^2*w354734 n ≤ 292*n^2*w354734 n := by nlinarith
    _ ≤ w354734 n*w354734 n := Nat.mul_le_mul_right _ hL42
    _ ≤ w354734 n*w354734 n*w354734 n^2 := Nat.le_mul_of_pos_right _ (by omega)
    _ = w354734 n^4 := by ring
theorem w378792 (n: ℕ) (hn: 1 ≤ n) :
    (n+91)*w461455 n ((w154632 n+1)^2)^w354734 n ≤ 2^(w354734 n^4) := by
  calc (n+91)*w461455 n ((w154632 n+1)^2)^w354734 n ≤ 2^(n+91)*(2^(200*n^2))^w354734 n :=
        Nat.mul_le_mul (Nat.lt_two_pow_self).le (Nat.pow_le_pow_left (w396247 n hn) _)
    _ = 2^(n+91+200*n^2*w354734 n) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2^(w354734 n^4) := Nat.pow_le_pow_right (by norm_num) (w939775 n hn)
theorem w426727 (n: ℕ) (hn: 1 ≤ n) :
    (((n+91)*w461455 n ((w154632 n+1)^2)^w354734 n: ℕ): ℝ) ≤ Real.exp ((w354734 n^4: ℕ): ℝ) := by
  have h2: (2: ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1: ℝ)
    linarith
  calc (((n+91)*w461455 n ((w154632 n+1)^2)^w354734 n: ℕ): ℝ)
        ≤ ((2^(w354734 n^4): ℕ): ℝ) := Nat.cast_le.mpr (w378792 n hn)
    _ = (2: ℝ)^(w354734 n^4) := by rw [Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ Real.exp 1^(w354734 n^4) := pow_le_pow_left₀ (by norm_num) h2 _
    _ = Real.exp ((w354734 n^4: ℕ): ℝ) := Real.exp_one_pow _
theorem w243245 {σ: Type} (m: Fin 2 →₀ ℕ) (v: σ) :
    w225675 (monomial m (X v: MvPolynomial σ ℤ)) ≤ 1 ∧
      w525959 (monomial m (X v: MvPolynomial σ ℤ)) ≤ 1 := by
  have hX: (X v: MvPolynomial σ ℤ) ≠ 0 := X_ne_zero v
  refine ⟨?_, ?_⟩
  · simp [w225675, support_monomial, hX, support_X, coeff_X]
  · simp [w525959, support_monomial, hX, totalDegree_X]
theorem w750041 {τ K0: Type} [CommRing K0] (hL0: τ → MvPolynomial (Fin 2) K0) (t: τ) :
    w225675 (w707062 hL0 t) ≤ (hL0 t).support.card ∧ w525959 (w707062 hL0 t) ≤ 1 := by
  have h0: w225675 (0: MvPolynomial (Fin 2) (MvPolynomial (v973332 hL0) ℤ)) ≤ 0 := by simp [w225675]
  unfold w707062
  refine ⟨?_, ?_⟩
  · calc _ ≤ ∑ m: (hL0 t).support,
            w225675 (monomial (m: Fin 2 →₀ ℕ) (X ⟨t, m⟩ : MvPolynomial (v973332 hL0) ℤ)) :=
          Finset.le_sum_of_subadditive w225675 h0 (fun P Q => (w367361 P Q).1) _ _
      _ ≤ ∑ _m: (hL0 t).support, 1 := Finset.sum_le_sum fun m _ => (w243245 _ _).1
      _ = (hL0 t).support.card := by simp
  · exact Finset.sum_induction _ (fun Q => w525959 Q ≤ 1)
      (fun P Q hP hQ => ((w367361 P Q).2.2.2.1).trans (max_le hP hQ)) (by simp [w525959])
      (fun m _ => (w243245 _ _).2)
theorem w983632 {σ: Type} (Ψ: MvPolynomial (Fin 2) ℤ) :
    w225675 (map (Int.castRingHom (MvPolynomial σ ℤ)) Ψ) ≤ ∑ a ∈ Ψ.support, (Ψ.coeff a).natAbs ∧
      w525959 (map (Int.castRingHom (MvPolynomial σ ℤ)) Ψ) = 0 := by
  have hc: ∀ m, (map (Int.castRingHom (MvPolynomial σ ℤ)) Ψ).coeff m = C (Ψ.coeff m) := by
    intro m
    rw [coeff_map]
    exact DFunLike.congr_fun (RingHom.ext_int _ _) _
  have hL45: ∀ z: ℤ, ∑ a ∈ (C z: MvPolynomial σ ℤ).support,
      ((C z: MvPolynomial σ ℤ).coeff a).natAbs = z.natAbs := by
    intro z
    by_cases hz: z = 0
    · simp [hz]
    · rw [support_C, if_neg hz, Finset.sum_singleton, coeff_C, if_pos rfl]
  refine ⟨?_, ?_⟩
  · unfold w225675
    calc _ = ∑ m ∈ (map (Int.castRingHom (MvPolynomial σ ℤ)) Ψ).support, (Ψ.coeff m).natAbs :=
          Finset.sum_congr rfl fun m _ => by rw [hc, hL45]
      _ ≤ _ := Finset.sum_le_sum_of_subset (support_map_subset _ _)
  · unfold w525959
    exact le_antisymm (Finset.sup_le fun m _ => by rw [hc, totalDegree_C]) (Nat.zero_le _)
theorem w540681 {σ: Type} (Q: MvPolynomial (Fin 2) (MvPolynomial σ ℤ))
    (m: Fin 2 →₀ ℕ) :
    (∑ a ∈ (Q.coeff m).support, |((Q.coeff m).coeff a: ℝ)|) ≤ w225675 Q ∧
      (Q.coeff m).totalDegree ≤ w525959 Q := by
  by_cases hm: m ∈ Q.support
  · refine ⟨?_, Finset.le_sup (f := fun m => (Q.coeff m).totalDegree) hm⟩
    have h1: (∑ a ∈ (Q.coeff m).support, |((Q.coeff m).coeff a: ℝ)|) =
        ((∑ a ∈ (Q.coeff m).support, ((Q.coeff m).coeff a).natAbs: ℕ): ℝ) := by
      rw [Nat.cast_sum]
      exact Finset.sum_congr rfl fun a _ => by rw [Nat.cast_natAbs, Int.cast_abs]
    rw [h1]
    exact_mod_cast Finset.single_le_sum
      (f := fun m => ∑ a ∈ (Q.coeff m).support, ((Q.coeff m).coeff a).natAbs)
      (fun _ _ => Nat.zero_le _) hm
  · rw [MvPolynomial.notMem_support_iff] at hm
    simp [hm]
theorem w205589 (n: ℕ) (hn: 1 ≤ n): v258725 n+1 ≤ w354734 n^4 := by
  have h2: n ≤ n^2 := by nlinarith
  have h3: n^2 ≤ n^3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h1: v258725 n+1 ≤ (9*n)^3 := by
    unfold v258725
    nlinarith
  calc v258725 n+1 ≤ (9*n)^3 := h1
    _ ≤ (9*n)^28 := Nat.pow_le_pow_right (by omega) (by norm_num)
    _ = w354734 n^4 := by unfold w354734; ring
theorem w331890 {σ ι: Type} (s: Finset ι) (P: ι → MvPolynomial (Fin 2) (MvPolynomial σ ℤ))
    (M: ℕ) (hP: ∀ i, w225675 (P i) ≤ M ∧ w525959 (P i) ≤ 1) :
    w225675 (∏ i ∈ s, P i) ≤ M^s.card ∧ w525959 (∏ i ∈ s, P i) ≤ s.card := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨?_, ?_⟩
    · simp [w225675]
    · simp [w525959]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    refine ⟨((w367361 _ _).2.1).trans ?_, ((w367361 _ _).2.2.2.2.1).trans ?_⟩
    · rw [pow_succ]
      calc w225675 (P a)*w225675 (∏ i ∈ s, P i) ≤ M*M^s.card := Nat.mul_le_mul (hP a).1 ih.1
        _ = M^s.card*M := by ring
    · have := (hP a).2; have := ih.2; omega
theorem w949104 (n r: ℕ) (Ψ: MvPolynomial (Fin 2) ℤ) (c: Fin 4 → Fin 3 → ℤ)
    (f: Polynomial ℤ) (hL0: w889322 n r → MvPolynomial (Fin 2) ℂ)
    (hL5: ∀ t, (hL0 t).totalDegree ≤ w154632 n)
    (hn: 1 ≤ n) (hr: r ≤ n) (hΨ: v992012 n Ψ) (hc: ∀ i j, (c i j).natAbs ≤ 2^n)
    (hf1: f.natDegree ≤ 6*n^2) (hf2: ∀ i, |f.coeff i| ≤ (w123713 n: ℤ)) :
    ∀ p ∈ w865183 n r Ψ c f hL0, v686540 (w354734 n^4) ((w354734 n^4: ℕ): ℝ) p := by
  intro p hp
  have hM1: 1 ≤ (w154632 n+1)^2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hTm: ∀ t, w225675 (w707062 hL0 t) ≤ (w154632 n+1)^2 ∧ w525959 (w707062 hL0 t) ≤ 1 := fun t =>
    ⟨(w750041 hL0 t).1.trans ((w797177 _).trans
      (Nat.pow_le_pow_left (Nat.succ_le_succ (hL5 t)) 2)), (w750041 hL0 t).2⟩
  have hL38: 1 ≤ w354734 n^4 := by have := w205589 n hn; omega
  have hL44: 2 ≤ w354734 n := by
    unfold w354734
    calc 2 ≤ 9*n := by omega
      _ ≤ (9*n)^7 := Nat.le_self_pow (by norm_num) _
  have hL48: n ≤ w354734 n := by
    unfold w354734
    calc n ≤ 9*n := by omega
      _ ≤ (9*n)^7 := Nat.le_self_pow (by norm_num) _
  set M := (w154632 n+1)^2 with w357003
  set Y := w461455 n M with hL11
  have hL7: M ≤ Y := by
    have hL21: Y = M*(4*2^n*(6*n^2+1)*(w123713 n+1)) := by
      rw [hL11]; unfold w461455; ring
    rw [hL21]; exact Nat.le_mul_of_pos_right _ (by positivity)
  have hL2: 1 ≤ Y := hM1.trans hL7
  have hL37: 2^n ≤ Y := by
    have hL21: Y = 2^n*(4*M*(6*n^2+1)*(w123713 n+1)) := by
      rw [hL11]; unfold w461455; ring
    rw [hL21]; exact Nat.le_mul_of_pos_right _ (by positivity)
  have hL39: Y ≤ Y^w354734 n := Nat.le_self_pow (by omega) _
  have hL52: M*M ≤ Y^w354734 n := by
    calc M*M ≤ Y*Y := Nat.mul_le_mul hL7 hL7
      _ = Y^2 := by ring
      _ ≤ Y^w354734 n := Nat.pow_le_pow_right hL2 hL44
  have hfin: ∀ Q: MvPolynomial (Fin 2) (MvPolynomial (v973332 hL0) ℤ),
      w225675 Q ≤ (n+91)*Y^w354734 n → w525959 Q ≤ v258725 n+1 → ∀ m,
        v686540 (w354734 n^4) ((w354734 n^4: ℕ): ℝ) (Q.coeff m) := by
    intro Q hL17 hL24 m
    obtain ⟨hc1, hL34⟩ := w540681 Q m
    refine ⟨hL34.trans (hL24.trans (w205589 n hn)), hc1.trans ?_⟩
    calc (w225675 Q: ℝ) ≤ (((n+91)*Y^w354734 n: ℕ): ℝ) := by exact_mod_cast hL17
      _ ≤ _ := w426727 n hn
  rcases hp with (⟨j, e, m, rfl⟩ | ⟨j, m, -, rfl⟩) | ⟨m, rfl⟩
  · obtain ⟨hS1, hS2⟩ := w898853 n c f (fun s => w707062 hL0 (.inl (j, .inl s))) _ hM1
      (fun s => hTm _) hn hc hf1 hf2 e
    have hR1: w225675 (w707062 hL0 (.inr j)*w707062 hL0 (.inl (j, .inr e))) ≤ M*M :=
      ((w367361 _ _).2.1).trans (Nat.mul_le_mul (hTm _).1 (hTm _).1)
    have hL35: w525959 (w707062 hL0 (.inr j)*w707062 hL0 (.inl (j, .inr e))) ≤ 2 :=
      ((w367361 _ _).2.2.2.2.1).trans
        (by have := (hTm (.inr j)).2; have := (hTm (.inl (j, .inr e))).2; omega)
    generalize w707062 hL0 (.inr j)*w707062 hL0 (.inl (j, .inr e)) = R at hR1 hL35 ⊢
    generalize w309146 n c f _ (fun s => w707062 hL0 (.inl (j, .inl s))) e = S at hS1 hS2 ⊢
    refine hfin _ ?_ ?_ m
    · rw [sub_eq_add_neg]
      have h1 := (w367361 S (-R)).1
      rw [(w367361 R R).2.2.1] at h1
      nlinarith
    · rw [sub_eq_add_neg]
      refine ((w367361 S (-R)).2.2.2.1).trans (max_le hS2 ?_)
      rw [(w367361 R R).2.2.2.2.2]
      have: 1 ≤ v258725 n := by unfold v258725; omega
      omega
  · refine ⟨(totalDegree_sub _ _).trans ?_, ?_⟩
    · rw [totalDegree_X, totalDegree_one]; omega
    · have hL14: (Finsupp.single (⟨w213913 j, m⟩ : v973332 hL0) 1) ≠ 0 :=
        Finsupp.single_ne_zero.mpr one_ne_zero
      have hsub: (X ⟨w213913 j, m⟩ - 1: MvPolynomial (v973332 hL0) ℤ).support ⊆
          {Finsupp.single ⟨w213913 j, m⟩ 1, 0} := by
        intro a ha
        rw [MvPolynomial.mem_support_iff, coeff_sub, coeff_X, coeff_one] at ha
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_contra h
        push_neg at h
        rw [if_neg (Ne.symm h.1), if_neg (Ne.symm h.2)] at ha
        simp at ha
      calc _ ≤ ∑ a ∈ ({Finsupp.single ⟨w213913 j, m⟩ 1, 0}: Finset (v973332 hL0 →₀ ℕ)),
            |((X ⟨w213913 j, m⟩ - 1: MvPolynomial (v973332 hL0) ℤ).coeff a: ℝ)| :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)
        _ = 2 := by
            rw [Finset.sum_pair hL14]
            simp [coeff_X, coeff_one, hL14, hL14.symm]
            norm_num
        _ ≤ _ := by
            have := Real.add_one_le_exp ((w354734 n^4: ℕ): ℝ)
            have h1: (1: ℝ) ≤ ((w354734 n^4: ℕ): ℝ) := by exact_mod_cast hL38
            linarith
  · obtain ⟨hP1, hP2⟩ := w331890 Finset.univ (fun j => w707062 hL0 (.inr j)) M (fun j => hTm _)
    obtain ⟨hL17, hL24⟩ := w983632 (σ := v973332 hL0) Ψ
    rw [Finset.card_univ, Fintype.card_fin] at hP1 hP2
    generalize ∏ j, w707062 hL0 (.inr j) = R at hP1 hP2 ⊢
    generalize map (Int.castRingHom (MvPolynomial (v973332 hL0) ℤ)) Ψ = T at hL17 hL24 ⊢
    have hMr: M^r ≤ Y^w354734 n :=
      (Nat.pow_le_pow_left hL7 r).trans (Nat.pow_le_pow_right hL2 (hr.trans hL48))
    have hT: w225675 T ≤ Y^w354734 n := (hL17.trans hΨ.2).trans (hL37.trans hL39)
    refine hfin _ ?_ ?_ m
    · rw [sub_eq_add_neg]
      have h1 := (w367361 R (-T)).1
      rw [(w367361 T T).2.2.1] at h1
      nlinarith
    · rw [sub_eq_add_neg]
      refine ((w367361 R (-T)).2.2.2.1).trans (max_le ?_ ?_)
      · have: r ≤ v258725 n := by unfold v258725; nlinarith
        omega
      · rw [(w367361 T T).2.2.2.2.2]
        omega
theorem w518879 (n r: ℕ) (hL0: w889322 n r → MvPolynomial (Fin 2) ℂ)
    (hL5: ∀ t, (hL0 t).totalDegree ≤ w154632 n) (hn: 1 ≤ n) (hr: r ≤ n) :
    Fintype.card (v973332 hL0) ≤ w354734 n^4 := by
  have hcard: Fintype.card (v973332 hL0) = ∑ t, (hL0 t).support.card := by
    simp [v973332, Fintype.card_sigma, Fintype.card_coe]
  have hS: Fintype.card (w889322 n r) = r*(199*n+489) := by
    simp [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring
  have hm: 1 ≤ 9*n := by omega
  have h4: 252*(n^2+n+1)+1 ≤ (9*n)^4 := by
    have h1: n ≤ n^2 := by nlinarith
    have h2: n^2 ≤ n^4 := by nlinarith
    have: (9*n)^4 = 6561*n^4 := by ring
    omega
  have hD: w154632 n+1 ≤ (9*n)^11 := by
    unfold w154632 v258725 w354734
    calc 3*(84*(n^2+n+1))*(9*n)^7+1
        ≤ (252*(n^2+n+1)+1)*(9*n)^7 := by
          have: 1 ≤ (9*n)^7 := Nat.one_le_pow _ _ hm
          nlinarith
      _ ≤ (9*n)^4*(9*n)^7 := Nat.mul_le_mul_right _ h4
      _ = (9*n)^11 := by ring
  have h3: r*(199*n+489) ≤ (9*n)^4 := by
    have h1: n ≤ n^2 := by nlinarith
    have h2: n^2 ≤ n^4 := by nlinarith
    have h5: r*(199*n+489) ≤ n*(199*n+489) := Nat.mul_le_mul_right _ hr
    have: (9*n)^4 = 6561*n^4 := by ring
    nlinarith
  rw [hcard]
  calc ∑ t, (hL0 t).support.card ≤ ∑ _t: w889322 n r, (w154632 n+1)^2 := by
        refine Finset.sum_le_sum fun t _ => (w797177 _).trans ?_
        exact Nat.pow_le_pow_left (by have := hL5 t; omega) 2
    _ = r*(199*n+489)*(w154632 n+1)^2 := by
        rw [Finset.sum_const, Finset.card_univ, hS, smul_eq_mul]
    _ ≤ (9*n)^4*((9*n)^11)^2 :=
        Nat.mul_le_mul h3 (Nat.pow_le_pow_left hD 2)
    _ = (9*n)^26 := by ring
    _ ≤ (9*n)^28 := Nat.pow_le_pow_right hm (by norm_num)
    _ = w354734 n^4 := by unfold w354734; ring
theorem w861620 {k: Type} [CommRing k] (P: MvPolynomial (Fin 2) k)
    (h: ∀ m ∈ P.support, m 1 = 0) (d: ℕ) :
    P.coeff (Finsupp.single 0 d) = (w952269 P).coeff d := by
  rw [w952269, aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single (Finsupp.single 0 d)]
  · simp [Fin.prod_univ_two, Polynomial.coeff_C_mul]
  · intro m hm hL14
    have h1 := h m hm
    simp only [Fin.prod_univ_two, h1, pow_zero, mul_one, Matrix.cons_val_zero]
    rw [Polynomial.algebraMap_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs with hd
    · exact absurd (by ext i; fin_cases i <;> simp [hd, h1]) hL14
    · simp
  · intro hnot
    rw [MvPolynomial.notMem_support_iff] at hnot
    simp [hnot]
theorem w609880 {τ K0: Type} [CommRing K0] (hL0: τ → MvPolynomial (Fin 2) K0)
    (φ: MvPolynomial (v973332 hL0) ℤ →+* K0) (hφ: ∀ v: v973332 hL0, φ (X v) = (hL0 v.1).coeff v.2)
    (t: τ): map φ (w707062 hL0 t) = hL0 t := by
  rw [w707062, map_sum]
  conv_rhs => rw [(hL0 t).as_sum, ← Finset.sum_coe_sort]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_monomial, hφ]
theorem w485188 (n r: ℕ) (Ψ: MvPolynomial (Fin 2) ℤ) (c: Fin 4 → Fin 3 → ℤ)
    (f: Polynomial ℤ) (hL0: w889322 n r → MvPolynomial (Fin 2) ℂ)
    (hP: ∀ j, w628822 n c f ℂ (hL0 (.inr j)) (fun _ => True) (fun s => hL0 (.inl (j, .inl s))))
    (hC: ∀ j e, w309146 n c f ℂ (fun s => hL0 (.inl (j, .inl s))) e =
      hL0 (.inr j)*hL0 (.inl (j, .inr e)))
    (hL10: ∏ j, hL0 (.inr j) = map (Int.castRingHom ℂ) Ψ) :
    v915932 (w865183 n r Ψ c f hL0) (v514491 hL0) := by
  have hφ: ∀ v: v973332 hL0, (aeval (R := ℤ) (v514491 hL0)).toRingHom (X v) = (hL0 v.1).coeff v.2 :=
    fun v => by simp [v514491]
  have hT := w609880 hL0 _ hφ
  have hint: ((aeval (R := ℤ) (v514491 hL0)).toRingHom).comp
      (Int.castRingHom (MvPolynomial (v973332 hL0) ℤ)) = Int.castRingHom ℂ := RingHom.ext_int _ _
  intro p hp
  rcases hp with (⟨j, e, m, rfl⟩ | ⟨j, m, hm, rfl⟩) | ⟨m, rfl⟩
  · change (aeval (R := ℤ) (v514491 hL0)).toRingHom _ = 0
    rw [← coeff_map, map_sub, map_mul, w610254]
    simp only [hT]
    rw [hC, sub_self]
    simp
  · have hL20: (w952269 (hL0 (w213913 j))).Monic := (hP j).2.2.1
    have hsupp: ∀ m ∈ (hL0 (w213913 j)).support, m 1 = 0 :=
      (hP j).2.1 (.inr (.inr 2)) (by simp [w907179])
    have key: (hL0 (w213913 j)).coeff (Finsupp.single 0 (w952269 (hL0 (w213913 j))).natDegree) = 1 := by
      rw [w861620 _ hsupp]; exact hL20.coeff_natDegree
    simp only [map_sub, aeval_X, map_one, v514491]
    rw [hm, key, sub_self]
  · change (aeval (R := ℤ) (v514491 hL0)).toRingHom _ = 0
    rw [← coeff_map, map_sub, map_prod]
    simp only [hT]
    rw [MvPolynomial.map_map, hint, hL10, sub_self]
    simp
theorem w898266 {τ K0: Type} [CommRing K0] (hL0: τ → MvPolynomial (Fin 2) K0) (t: τ)
    {F: Type} [Field F]
    (u: v973332 hL0 → F) (m: Fin 2 →₀ ℕ) :
    (map (aeval u).toRingHom (w707062 hL0 t)).coeff m =
      if h: m ∈ (hL0 t).support then u ⟨t, ⟨m, h⟩⟩ else 0 := by
  rw [coeff_map, w707062, coeff_sum, map_sum]
  simp only [coeff_monomial]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨m, h⟩]
    · simp
    · intro b _ hb
      rw [if_neg (fun hL23 => hb (Subtype.ext hL23)), map_zero]
    · simp
  · refine Finset.sum_eq_zero fun b _ => ?_
    rw [if_neg (show ¬ ((b: Fin 2 →₀ ℕ) = m) from fun hL23 => h (hL23 ▸ b.2)), map_zero]
theorem w518210 {τ K0: Type} [CommRing K0] (hL0: τ → MvPolynomial (Fin 2) K0) (t: τ)
    {F: Type} [Field F]
    (u: v973332 hL0 → F): (map (aeval u).toRingHom (w707062 hL0 t)).support ⊆ (hL0 t).support := by
  intro m hm
  rw [MvPolynomial.mem_support_iff, w898266] at hm
  by_contra h
  rw [dif_neg h] at hm
  exact hm rfl
theorem w104739 {k: Type} [CommRing k] (P: MvPolynomial (Fin 2) k)
    (hP: ∀ m ∈ P.support, m 1 = 0) (i: ℕ) :
    (w952269 P).coeff i = P.coeff (Finsupp.single 0 i) := by
  have hm: ∀ m ∈ P.support, m = Finsupp.single 0 (m 0) := by
    intro m hm'
    ext j
    fin_cases j <;> simp [hP m hm']
  have hL8: ∀ m ∈ P.support, (aeval ![Polynomial.X, 0] (monomial m (P.coeff m))).coeff i =
      if m = Finsupp.single 0 i then P.coeff m else 0 := by
    intro m hm'
    rw [hm m hm', aeval_monomial, Finsupp.prod_single_index (by simp)]
    simp only [Matrix.cons_val_zero, Polynomial.algebraMap_eq]
    rw [Polynomial.coeff_C_mul_X_pow]
    by_cases hi: i = m 0
    · subst hi; simp
    · rw [if_neg hi, if_neg]
      intro he
      exact hi (by simpa using (congrArg (fun x => x 0) he).symm)
  conv_lhs => rw [w952269, P.as_sum, map_sum]
  rw [Polynomial.finsetSum_coeff, Finset.sum_congr rfl hL8, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (MvPolynomial.notMem_support_iff.mp h).symm
theorem w042114 {τ K0: Type} [CommRing K0] (hL0: τ → MvPolynomial (Fin 2) K0) (t: τ)
    {F: Type} [Field F]
    (u: v973332 hL0 → F): (map (aeval u).toRingHom (w707062 hL0 t)).totalDegree ≤ (hL0 t).totalDegree :=
  Finset.sup_mono (w518210 hL0 t u)
theorem w043061 (n r: ℕ) (Ψ: MvPolynomial (Fin 2) ℤ) (c: Fin 4 → Fin 3 → ℤ)
    (f: Polynomial ℤ) (hL0: w889322 n r → MvPolynomial (Fin 2) ℂ)
    (hP: ∀ j, w628822 n c f ℂ (hL0 (.inr j)) (fun _ => True) (fun s => hL0 (.inl (j, .inl s))))
    (F: Type) [Field F] (u: v973332 hL0 → F) (hu: v915932 (w865183 n r Ψ c f hL0) u) :
    ∏ j, map (aeval u).toRingHom (w707062 hL0 (.inr j)) = map (Int.castRingHom F) Ψ ∧
    ∀ j, w628822 n c f F (map (aeval u).toRingHom (w707062 hL0 (.inr j)))
      (fun q => q = 0 ∨ ∃ v, q = u v)
      (fun s => map (aeval u).toRingHom (w707062 hL0 (.inl (j, .inl s)))) := by
  have hint: ((aeval (R := ℤ) u).toRingHom).comp
      (Int.castRingHom (MvPolynomial (v973332 hL0) ℤ)) = Int.castRingHom F := RingHom.ext_int _ _
  refine ⟨?_, fun j => ?_⟩
  · have hL13: map (aeval u).toRingHom
        (∏ j, w707062 hL0 (.inr j) - map (Int.castRingHom (MvPolynomial (v973332 hL0) ℤ)) Ψ) = 0 := by
      ext m
      rw [coeff_map]
      refine (hu _ (Or.inr ⟨m, rfl⟩)).trans ?_
      simp
    rw [map_sub, sub_eq_zero, map_prod, MvPolynomial.map_map, hint] at hL13
    exact hL13
  refine ⟨fun s => ?_, fun s hs m hm => ?_, ?_, ?_, fun e => ?_⟩
  · refine ⟨(w042114 hL0 _ u).trans ((hP j).1 s).1, fun m => ?_⟩
    rw [w898266]
    split_ifs
    · exact Or.inr ⟨_, rfl⟩
    · exact Or.inl rfl
  · exact (hP j).2.1 s hs m (w518210 hL0 _ u hm)
  · have huni: ∀ m ∈ (hL0 (w213913 j)).support, m 1 = 0 := (hP j).2.1 (.inr (.inr 2)) rfl
    have hL20: (w952269 (hL0 (w213913 j))).Monic := (hP j).2.2.1
    have hL19: (hL0 (w213913 j)).coeff (Finsupp.single 0 (w952269 (hL0 (w213913 j))).natDegree) = 1 := by
      rw [← w104739 _ huni]
      exact hL20.coeff_natDegree
    have hmem: Finsupp.single 0 (w952269 (hL0 (w213913 j))).natDegree ∈ (hL0 (w213913 j)).support := by
      rw [MvPolynomial.mem_support_iff, hL19]
      exact one_ne_zero
    have hu1: u ⟨w213913 j, ⟨_, hmem⟩⟩ = 1 := by
      have := hu _ (Or.inl (Or.inr ⟨j, ⟨_, hmem⟩, rfl, rfl⟩))
      simpa [sub_eq_zero] using this
    have hL27: ∀ m ∈ (map (aeval u).toRingHom (w707062 hL0 (w213913 j))).support, m 1 = 0 :=
      fun m hm => huni m (w518210 hL0 _ u hm)
    apply Polynomial.monic_of_natDegree_le_of_coeff_eq_one (w952269 (hL0 (w213913 j))).natDegree
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro i hi
      change (w952269 (map (aeval u).toRingHom (w707062 hL0 (w213913 j)))).coeff i = 0
      rw [w104739 _ hL27, w898266, dif_neg]
      intro hmi
      have h0: (w952269 (hL0 (w213913 j))).coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hi
      rw [w104739 _ huni] at h0
      exact (MvPolynomial.mem_support_iff.mp hmi) h0
    · change (w952269 (map (aeval u).toRingHom (w707062 hL0 (w213913 j)))).coeff _ = 1
      rw [w104739 _ hL27, w898266, dif_pos hmem]
      exact hu1
  · have hle: (map (aeval u).toRingHom (w707062 hL0 (.inl (j, .inl (.inr (.inr 0)))))).totalDegree ≤
        (hL0 (.inl (j, .inl (.inr (.inr 0))))).totalDegree :=
      w042114 hL0 _ u
    have hlt := (hP j).2.2.2.1
    simp only at hlt ⊢
    omega
  · have hL13: map (aeval u).toRingHom
        (w309146 n c f (MvPolynomial (v973332 hL0) ℤ) (fun s => w707062 hL0 (.inl (j, .inl s))) e -
          w707062 hL0 (.inr j)*w707062 hL0 (.inl (j, .inr e))) = 0 := by
      ext m
      rw [coeff_map]
      refine (hu _ (Or.inl (Or.inl ⟨j, e, m, rfl⟩))).trans ?_
      simp
    rw [map_sub, sub_eq_zero, w610254, map_mul] at hL13
    rw [hL13]
    exact dvd_mul_right _ _
theorem w998022 {σ: Type} [Fintype σ] (I: Set (MvPolynomial σ ℤ)) (u: σ → ℂ)
    (hu: v915932 I u): ∃ w: σ → AlgebraicClosure ℚ, v915932 I w := by
  let J: Ideal (MvPolynomial σ ℚ) := Ideal.span (map (algebraMap ℤ ℚ) '' I)
  have hL25: J ≠ ⊤ := by
    intro hL25
    have hle: J ≤ RingHom.ker (aeval (R := ℚ) u).toRingHom := by
      rw [Ideal.span_le]
      rintro _ ⟨p, hp, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        aeval_map_algebraMap]
      exact hu p hp
    have h1: (1: MvPolynomial σ ℚ) ∈ RingHom.ker (aeval (R := ℚ) u).toRingHom :=
      hle (hL25 ▸ Submodule.mem_top)
    rw [RingHom.mem_ker, map_one] at h1
    exact one_ne_zero h1
  obtain ⟨M, hM, w112325⟩ := Ideal.exists_le_maximal J hL25
  obtain ⟨x, hx⟩ := eq_vanishingIdeal_singleton_of_isMaximal (AlgebraicClosure ℚ) hM
  refine ⟨x, fun p hp => ?_⟩
  have hL33: map (algebraMap ℤ ℚ) p ∈ M := w112325 (Ideal.subset_span ⟨p, hp, rfl⟩)
  rw [hx] at hL33
  have h2 := hL33 x rfl
  rwa [aeval_map_algebraMap] at h2
theorem w107540 {k: Type} [Field k] {a b: MvPolynomial (Fin 2) k} (h: a ∣ b) (hb: b ≠ 0) :
    a.totalDegree ≤ b.totalDegree := by
  obtain ⟨c, rfl⟩ := h
  have ha: a ≠ 0 := left_ne_zero_of_mul hb
  have hc: c ≠ 0 := right_ne_zero_of_mul hb
  rw [totalDegree_mul_of_isDomain ha hc]; omega
theorem heightOfSplit (n r: ℕ) (Ψ: MvPolynomial (Fin 2) ℤ) (c: Fin 4 → Fin 3 → ℤ) (f: Polynomial ℤ)
    (hn: 1 ≤ n) (hr: r ≤ n) (hΨ: v992012 n Ψ) (hc: ∀ i j, (c i j).natAbs ≤ 2^n)
    (hL22: Ψ ≠ 0) (hf1: f.natDegree ≤ 6*n^2) (hf2: ∀ i, |f.coeff i| ≤ (w123713 n: ℤ))
    (Φ: Fin r → MvPolynomial (Fin 2) ℂ) (hL10: ∏ j, Φ j = map (Int.castRingHom ℂ) Ψ)
    (P: Fin r → v115311 n → MvPolynomial (Fin 2) ℂ)
    (hP: ∀ j, w628822 n c f ℂ (Φ j) (fun _ => True) (P j)) :
    ∃ (σ: Type) (_: Fintype σ) (I: Set (MvPolynomial σ ℤ)), Fintype.card σ ≤ w354734 n^4 ∧
      (∀ p ∈ I, v686540 (w354734 n^4) ((w354734 n^4: ℕ): ℝ) p) ∧
      (∃ u: σ → AlgebraicClosure ℚ, v915932 I u) ∧
      ∀ (F: Type) [Field F] (u: σ → F), v915932 I u →
        ∃ (Φ' : Fin r → MvPolynomial (Fin 2) F) (P' : Fin r → v115311 n → MvPolynomial (Fin 2) F),
          ∏ j, Φ' j = map (Int.castRingHom F) Ψ ∧
          ∀ j, w628822 n c f F (Φ' j) (fun q => q = 0 ∨ ∃ v, q = u v) (P' j) := by
  have hD: w354734 n ≤ w154632 n := by
    have h1: 1 ≤ v258725 n := by unfold v258725; omega
    unfold w154632; nlinarith
  have hL53: n ≤ w354734 n := by
    unfold w354734
    calc n ≤ 9*n := by omega
      _ ≤ (9*n)^7 := Nat.le_self_pow (by norm_num) _
  have hL46: map (Int.castRingHom ℂ) Ψ ≠ 0 := by
    intro h0
    apply hL22
    apply map_injective (Int.castRingHom ℂ) Int.cast_injective
    rw [h0, map_zero]
  have hL47: ∀ j, (Φ j).totalDegree ≤ w154632 n := by
    intro j
    have h1: Φ j ∣ map (Int.castRingHom ℂ) Ψ :=
      hL10 ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    have h2 := w107540 h1 hL46
    have h3: (map (Int.castRingHom ℂ) Ψ).totalDegree ≤ Ψ.totalDegree :=
      Finset.sup_mono (support_map_subset _ _)
    have h4 := hΨ.1
    omega
  have hL41: ∀ j e, ∃ C, w309146 n c f ℂ (P j) e = Φ j*C ∧ C.totalDegree ≤ w154632 n := by
    intro j e
    obtain ⟨C, h1, h2⟩ := v111333 _ _ ((hP j).2.2.2.2 e)
    exact ⟨C, h1, h2.trans (w624879 n c f ℂ (P j) (fun s => ((hP j).1 s).1) hf1 hn e)⟩
  choose C w821773 w221389 using hL41
  let hL0: w889322 n r → MvPolynomial (Fin 2) ℂ :=
    Sum.elim (fun x => Sum.elim (P x.1) (C x.1) x.2) Φ
  have hL5: ∀ t, (hL0 t).totalDegree ≤ w154632 n := by
    rintro (⟨j, s | e⟩ | j)
    · exact (((hP j).1 s).1).trans hD
    · exact w221389 j e
    · exact hL47 j
  refine ⟨v973332 hL0, inferInstance, w865183 n r Ψ c f hL0, w518879 n r hL0 hL5 hn hr,
    w949104 n r Ψ c f hL0 hL5 hn hr hΨ hc hf1 hf2,
    w998022 _ (v514491 hL0) (w485188 n r Ψ c f hL0 hP w821773 hL10), fun F _ u hu => ?_⟩
  obtain ⟨h1, h2⟩ := w043061 n r Ψ c f hL0 hP F u hu
  exact ⟨_, _, h1, h2⟩
end w384804
theorem w384804: v472481 := by
  intro F _ _ n Ψ c s b x y hF G f hG hf w093256
  have hn := w384804.w481379 hF
  have hL22: Ψ ≠ 0 := by
    intro h0
    have hirr := hF.w403806
    rw [h0, map_zero] at hirr
    exact not_irreducible_zero hirr
  obtain ⟨r, hr, Φ, hL10, hL43⟩ := w093256
  have hA: ∀ j, ∃ P, w384804.w628822 n c f ℂ (Φ j) (fun _ => True) P :=
    fun j => w384804.w220787 n c f ℂ (Φ j) _ (hL43 j)
  choose P hP using hA
  obtain ⟨σ, hσ, I, hcard, w240261, hz, w266882⟩ :=
    w384804.heightOfSplit n r Ψ c f hn hr hF.size.1 hF.size.2 hL22 hf.2.1 hf.2.2 Φ hL10 P hP
  obtain ⟨E, w400209, w238992, u, ⟨hL5, hdisc⟩, hu, hh⟩ :=
    hG (w354734 n^4) ((w354734 n^4: ℕ): ℝ) σ I hcard (by positivity) w240261 hz
  obtain ⟨Φ', P', w689457, hP'⟩ := w266882 E u hu
  refine ⟨E, w400209, w238992, ⟨?_, ?_⟩, r, hr, Φ', w689457, fun j =>
    w384804.w435416 n c f E (Φ' j) _ (P' j) (w384804.w416930 (hP' j) ?_)⟩
  · unfold w771071; exact hL5.trans (Nat.le_mul_of_pos_right _ (by omega))
  · refine hdisc.trans (le_of_eq ?_); unfold w771071; push_cast; ring
  · rintro q (rfl | ⟨v, rfl⟩)
    · rw [logHeight₁_zero]; positivity
    · exact (hh v).trans (le_of_eq (by unfold w771071; push_cast; ring))
end Arithmetic.LevelSeven.Field
end
end

/- P.M04591 · PolynomialValueRadicals.ExpLeY -/
section
noncomputable section
namespace Arithmetic.LevelSeven.Field
open Classical MvPolynomial Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Arithmetic.LevelSeven.DegreeBounds IntermediateField NumberField Height Module
open IsDedekindDomain TwoAdicEighthPowers
namespace w321270
def w691968 (Ψ: MvPolynomial (Fin 2) ℤ): Polynomial (Polynomial ℤ) :=
  MvPolynomial.aeval ![Polynomial.C Polynomial.X, Polynomial.X] Ψ
def w913682 (Ψ: MvPolynomial (Fin 2) ℤ): Polynomial ℤ :=
  (w691968 Ψ).resultant (Polynomial.derivative (w691968 Ψ))
def w671616 (Ψ: MvPolynomial (Fin 2) ℤ) (c: Fin 4 → Fin 3 → ℤ) (i: Fin 4): Polynomial ℤ :=
  if c i 2 = 0 then Polynomial.C (c i 0)+Polynomial.C (c i 1)*Polynomial.X
  else ∑ m ∈ Ψ.support, Polynomial.C (Ψ.coeff m)*Polynomial.X^(m 0) *
    (-(Polynomial.C (c i 0)+Polynomial.C (c i 1)*Polynomial.X))^(m 1) *
    Polynomial.C (c i 2)^(Ψ.totalDegree - m 1)
def polynomialInProof_46 (Ψ: MvPolynomial (Fin 2) ℤ) (c: Fin 4 → Fin 3 → ℤ): Polynomial ℤ :=
  w913682 Ψ * ∏ i, w671616 Ψ c i
def expLeY (p: Polynomial ℤ): ℤ := ∑ i ∈ p.support, |p.coeff i|
theorem w271042 (p: Polynomial ℤ): 0 ≤ expLeY p :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _
theorem w188039 (p: Polynomial ℤ) (s: Finset ℕ) (h: p.support ⊆ s) :
    expLeY p = ∑ i ∈ s, |p.coeff i| :=
  Finset.sum_subset h fun i _ hi => by rw [Polynomial.notMem_support_iff.mp hi, abs_zero]
theorem w195403 (p q: Polynomial ℤ): expLeY (p+q) ≤ expLeY p+expLeY q := by
  rw [w188039 (p+q) _ Polynomial.support_add,
    w188039 p (p.support ∪ q.support) Finset.subset_union_left,
    w188039 q (p.support ∪ q.support) Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by rw [Polynomial.coeff_add]; exact abs_add_le _ _
theorem w455110 (n: ℕ) (a: ℤ): expLeY (Polynomial.monomial n a) = |a| := by
  by_cases ha: a = 0
  · subst ha; simp [expLeY]
  · simp [expLeY, Polynomial.support_monomial n ha]
theorem w043888 {ι: Type*} (s: Finset ι) (g: ι → Polynomial ℤ) :
    expLeY (∑ i ∈ s, g i) ≤ ∑ i ∈ s, expLeY (g i) :=
  Finset.le_sum_of_subadditive expLeY (by simp [expLeY]) w195403 s g
theorem w964272 (p q: Polynomial ℤ) :
    expLeY (p+q) ≤ expLeY p+expLeY q ∧ expLeY (p*q) ≤ expLeY p*expLeY q ∧ expLeY (-p) = expLeY p := by
  refine ⟨w195403 p q, ?_, ?_⟩
  · rw [Polynomial.mul_eq_sum_sum]
    refine (w043888 _ _).trans ?_
    simp_rw [Polynomial.sum_def]
    refine (Finset.sum_le_sum fun i _ => w043888 _ _).trans ?_
    simp_rw [w455110, abs_mul]
    rw [expLeY, expLeY, Finset.sum_mul_sum]
  · simp [expLeY, Polynomial.support_neg, Polynomial.coeff_neg, abs_neg]
theorem w113547 {ι: Type} (s: Finset ι) (f: ι → Polynomial ℤ) :
    expLeY (∑ i ∈ s, f i) ≤ ∑ i ∈ s, expLeY (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [expLeY]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have := (w964272 (f a) (∑ i ∈ s, f i)).1
    linarith
theorem w152953 {ι: Type} (s: Finset ι) (f: ι → Polynomial ℤ) (B: ℤ)
    (h: ∀ i ∈ s, expLeY (f i) ≤ B): expLeY (∏ i ∈ s, f i) ≤ B^s.card := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, pow_zero]
    rw [expLeY, ← Polynomial.C_1, Polynomial.support_C one_ne_zero]
    simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ]
    have h1 := (w964272 (f a) (∏ i ∈ s, f i)).2.1
    have ha' := h a (Finset.mem_insert_self a s)
    have ih' := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have h0 := w271042 (f a)
    have h2 := w271042 (∏ i ∈ s, f i)
    have hB: 0 ≤ B := h0.trans ha'
    calc expLeY (f a * ∏ i ∈ s, f i) ≤ expLeY (f a)*expLeY (∏ i ∈ s, f i) := h1
      _ ≤ B*B^s.card := mul_le_mul ha' ih' h2 hB
      _ = B^s.card*B := mul_comm _ _
theorem w414524 (u: ℤˣ) (p: Polynomial ℤ): expLeY (u • p) = expLeY p := by
  rcases Int.units_eq_one_or u with hu | hu <;> subst hu
  · simp
  · rw [Units.neg_smul, one_smul]
    exact (w964272 p p).2.2
theorem w727562 (k B e: ℕ) (M: Matrix (Fin k) (Fin k) (Polynomial ℤ))
    (h: ∀ i j, expLeY (M i j) ≤ B ∧ (M i j).natDegree ≤ e) :
    expLeY M.det ≤ ((k.factorial*B^k: ℕ): ℤ) ∧ M.det.natDegree ≤ k*e := by
  constructor
  · rw [Matrix.det_apply]
    refine (w113547 _ _).trans ?_
    have hL17: ∀ σ: Equiv.Perm (Fin k),
        expLeY (Equiv.Perm.sign σ • ∏ i, M (σ i) i) ≤ (B: ℤ)^k := by
      intro σ
      rw [w414524]
      have := w152953 Finset.univ (fun i => M (σ i) i) (B: ℤ)
        (fun i _ => (h (σ i) i).1)
      simpa using this
    refine (Finset.sum_le_sum fun σ _ => hL17 σ).trans ?_
    simp [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  · rw [Matrix.det_apply]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
    refine (Polynomial.natDegree_smul_le _ _).trans ?_
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => (h (σ i) i).2).trans ?_
    simp
theorem w753180 (f H: Polynomial ℤ) (hd: f ∣ H) (hH: H ≠ 0) (i: ℕ) :
    |f.coeff i| ≤ 2^f.natDegree*expLeY H := by
  obtain ⟨q, rfl⟩ := hd
  have hq: q ≠ 0 := right_ne_zero_of_mul hH
  have hinj: Function.Injective (Int.castRingHom ℂ) := RingHom.injective_int _
  have h1 := Polynomial.norm_coeff_le_choose_mul_mahlerMeasure_of_one_le_mahlerMeasure i
    (f.map (Int.castRingHom ℂ)) (q.map (Int.castRingHom ℂ))
    (Polynomial.one_le_mahlerMeasure_of_ne_zero hq)
  rw [← Polynomial.map_mul, Polynomial.natDegree_map_eq_of_injective hinj,
    Polynomial.coeff_map] at h1
  have h2 := Polynomial.mahlerMeasure_le_sum_norm_coeff ((f*q).map (Int.castRingHom ℂ))
  have h3: ((f*q).map (Int.castRingHom ℂ)).sum (fun _ a => ‖a‖) =
      ((expLeY (f*q): ℤ): ℝ) := by
    rw [Polynomial.sum_def, Polynomial.support_map_of_injective _ hinj, expLeY]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.coeff_map, eq_intCast, Complex.norm_intCast]
  have hch: ((f.natDegree.choose i: ℕ): ℝ) ≤ 2^f.natDegree := by
    exact_mod_cast Nat.choose_le_two_pow _ _
  have hL24 := Polynomial.mahlerMeasure_nonneg ((f*q).map (Int.castRingHom ℂ))
  have hc: ‖(Int.castRingHom ℂ) (f.coeff i)‖ = ((|f.coeff i| : ℤ): ℝ) := by
    rw [eq_intCast, Complex.norm_intCast, Int.cast_abs]
  have key: ((|f.coeff i| : ℤ): ℝ) ≤ ((2^f.natDegree*expLeY (f*q): ℤ): ℝ) := by
    calc ((|f.coeff i| : ℤ): ℝ) = ‖(Int.castRingHom ℂ) (f.coeff i)‖ := hc.symm
      _ ≤ _ := h1
      _ ≤ 2^f.natDegree*((f*q).map (Int.castRingHom ℂ)).mahlerMeasure :=
        mul_le_mul_of_nonneg_right hch hL24
      _ ≤ 2^f.natDegree*((expLeY (f*q): ℤ): ℝ) :=
        mul_le_mul_of_nonneg_left (h2.trans h3.le) (by positivity)
      _ = ((2^f.natDegree*expLeY (f*q): ℤ): ℝ) := by push_cast; ring
  exact_mod_cast key
theorem w766581 (H: Polynomial ℤ) (hH: H ≠ 0): ∃ f: Polynomial ℤ,
    (f.map (Int.castRingHom ℚ)).Separable ∧ f ∣ H ∧
      ∀ x: ℂ, Polynomial.aeval x H = 0 → Polynomial.aeval x f = 0 := by
  have e: algebraMap ℤ ℚ = Int.castRingHom ℚ := RingHom.ext_int _ _
  have hL7: H.map (Int.castRingHom ℚ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (RingHom.injective_int (Int.castRingHom ℚ))).mpr hH
  have hrs: (UniqueFactorizationMonoid.radical (H.map (Int.castRingHom ℚ))).Separable :=
    PerfectField.separable_iff_squarefree.mpr UniqueFactorizationMonoid.squarefree_radical
  have hL8: UniqueFactorizationMonoid.radical (H.map (Int.castRingHom ℚ)) ∣
      H.map (Int.castRingHom ℚ) := UniqueFactorizationMonoid.radical_dvd_self
  obtain ⟨b, hb, hg⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ)
    (UniqueFactorizationMonoid.radical (H.map (Int.castRingHom ℚ)))
  have hL5: (b: ℚ) ≠ 0 := by exact_mod_cast nonZeroDivisors.ne_zero hb
  have hL4: (IsLocalization.integerNormalization (nonZeroDivisors ℤ)
      (UniqueFactorizationMonoid.radical (H.map (Int.castRingHom ℚ)))).map (Int.castRingHom ℚ) =
      Polynomial.C (b: ℚ)*UniqueFactorizationMonoid.radical (H.map (Int.castRingHom ℚ)) := by
    rw [e] at hg
    rw [hg, Algebra.smul_def, Polynomial.algebraMap_apply, e]
    rfl
  have hr0: UniqueFactorizationMonoid.radical (H.map (Int.castRingHom ℚ)) ≠ 0 := by
    intro h0
    rw [h0, zero_dvd_iff] at hL8
    exact hL7 hL8
  have hg0: IsLocalization.integerNormalization (nonZeroDivisors ℤ)
      (UniqueFactorizationMonoid.radical (H.map (Int.castRingHom ℚ))) ≠ 0 := by
    intro h0
    rw [h0, Polynomial.map_zero] at hL4
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr hL5) hr0 hL4.symm
  refine ⟨(IsLocalization.integerNormalization (nonZeroDivisors ℤ)
    (UniqueFactorizationMonoid.radical (H.map (Int.castRingHom ℚ)))).primPart, ?_, ?_, ?_⟩
  · refine Polynomial.Separable.of_dvd ?_ (Polynomial.map_dvd _ (Polynomial.primPart_dvd _))
    rw [hL4]
    exact Polynomial.Separable.unit_mul (Polynomial.isUnit_C.mpr (IsUnit.mk0 _ hL5)) hrs
  · refine (Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _
      (Polynomial.isPrimitive_primPart _)).mpr ?_
    have hu: Polynomial.C (b: ℚ)*H.map (Int.castRingHom ℚ) ∣ H.map (Int.castRingHom ℚ) :=
      ⟨Polynomial.C (b: ℚ)⁻¹, by
        rw [mul_right_comm, ← Polynomial.C_mul, mul_inv_cancel₀ hL5, Polynomial.C_1, one_mul]⟩
    refine ((Polynomial.map_dvd _ (Polynomial.primPart_dvd _)).trans ?_).trans hu
    rw [hL4]
    exact mul_dvd_mul_left _ hL8
  · intro x hx
    have hxq: Polynomial.aeval x (H.map (Int.castRingHom ℚ)) = 0 := by
      rw [← e, Polynomial.aeval_map_algebraMap]
      exact hx
    have hint: IsIntegral ℚ x := (show IsAlgebraic ℚ x from ⟨_, hL7, hxq⟩).isIntegral
    have hm: minpoly ℚ x ∣ UniqueFactorizationMonoid.radical (H.map (Int.castRingHom ℚ)) :=
      (UniqueFactorizationMonoid.dvd_radical_iff_of_irreducible (minpoly.irreducible hint)
        hL7).mpr (minpoly.dvd ℚ x hxq)
    have hrx: Polynomial.aeval x
        (UniqueFactorizationMonoid.radical (H.map (Int.castRingHom ℚ))) = 0 := by
      obtain ⟨q, hq⟩ := hm
      rw [hq, map_mul, minpoly.aeval, zero_mul]
    have hgx := IsLocalization.integerNormalization_aeval_eq_zero (nonZeroDivisors ℤ) _ hrx
    rw [Polynomial.eq_C_content_mul_primPart (IsLocalization.integerNormalization
      (nonZeroDivisors ℤ) (UniqueFactorizationMonoid.radical (H.map (Int.castRingHom ℚ)))),
      map_mul, Polynomial.aeval_C] at hgx
    have hc0 := (Polynomial.content_eq_zero_iff).not.mpr hg0
    rcases mul_eq_zero.mp hgx with h | h
    · exact absurd (by simpa using h) hc0
    · exact h
theorem w173964 (K: Type) [CommRing K] (Φ: MvPolynomial (Fin 2) ℤ) (x y: K) :
    MvPolynomial.aeval ![x, y] Φ =
        (w691968 Φ).eval₂ (Polynomial.eval₂RingHom (Int.castRingHom K) x) y ∧
      w691968 (pderiv 1 Φ) = Polynomial.derivative (w691968 Φ) := by
  refine ⟨?_, ?_⟩
  · induction Φ using MvPolynomial.induction_on with
    | C a =>
      simp only [w691968, eq_intCast]
      rw [map_intCast, map_intCast]
      exact (map_intCast
        (Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (Int.castRingHom K) x) y) a).symm
    | add p q hp hq => simp only [map_add, w691968, Polynomial.eval₂_add] at *; rw [hp, hq]
    | mul_X p i hp =>
      simp only [map_mul, w691968, Polynomial.eval₂_mul] at *
      rw [hp]
      fin_cases i <;> simp
  · induction Φ using MvPolynomial.induction_on with
    | C a => simp [w691968]
    | add p q hp hq => simp only [map_add, w691968] at *; rw [hp, hq]
    | mul_X p i hp =>
      rw [Derivation.leibniz]
      simp only [map_add, map_mul, smul_eq_mul, w691968, Polynomial.derivative_mul] at *
      rw [hp]
      fin_cases i <;> simp [pderiv_X] <;> ring
theorem w054120 (P: MvPolynomial (Fin 2) ℤ) (k: ℕ) :
    (w691968 P).coeff k = ∑ m ∈ P.support,
      if m 1 = k then Polynomial.monomial (m 0) (P.coeff m) else 0 := by
  conv_lhs => rw [w691968, P.as_sum, map_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, eq_intCast]
  rw [← Polynomial.C_eq_intCast, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul,
    Polynomial.coeff_C_mul_X_pow, ← Polynomial.C_eq_intCast, Int.cast_id,
    Polynomial.C_mul_X_pow_eq_monomial]
  simp only [eq_comm]
theorem w113006 (P: MvPolynomial (Fin 2) ℤ) (k: ℕ) :
    (MvPolynomial.aeval ![(1: Polynomial ℚ), Polynomial.X] P).coeff k =
      ∑ m ∈ P.support, if m 1 = k then (P.coeff m: ℚ) else 0 := by
  conv_lhs => rw [P.as_sum, map_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, one_mul, eq_intCast]
  rw [← Polynomial.C_eq_intCast, Polynomial.coeff_C_mul_X_pow]
  simp only [eq_comm]
theorem w216317 (P: MvPolynomial (Fin 2) ℤ) (m: Fin 2 →₀ ℕ) (hm: m ∈ P.support) :
    m 0+m 1 ≤ P.totalDegree := by
  have := MvPolynomial.le_totalDegree hm
  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at this
theorem w724651 (m: Fin 2 →₀ ℕ) (D: ℕ) (h1: m 1 = D) (h: m 0+m 1 ≤ D) :
    m = Finsupp.single 1 D := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Finsupp.single_apply, Fin.one_eq_zero_iff]
    simp
    omega
  · simp [h1]
theorem w399844 (n: ℕ) (Ψ: MvPolynomial (Fin 2) ℤ) (c: Fin 4 → Fin 3 → ℤ) {κ: Type} [Field κ]
    (s: Fin 4 → κ) (b x₀ y₀: κ) (h: Arithmetic.LevelSeven.Field.Frame n Ψ c s b x₀ y₀) :
    1 ≤ Ψ.totalDegree ∧ Ψ.totalDegree ≤ n ∧ (w691968 Ψ).natDegree = Ψ.totalDegree ∧
      Ψ.coeff (Finsupp.single 1 Ψ.totalDegree) ≠ 0 ∧
      (w691968 Ψ).leadingCoeff = Polynomial.C (Ψ.coeff (Finsupp.single 1 Ψ.totalDegree)) := by
  have hirr := h.w403806
  have hinf := h.inf.1
  have hD1: 1 ≤ Ψ.totalDegree := by
    rcases Nat.eq_zero_or_pos Ψ.totalDegree with h0 | h0
    · exfalso
      have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
      rw [hC, MvPolynomial.map_C] at hirr
      by_cases hq: (Int.castRingHom ℚ) (Ψ.coeff 0) = 0
      · rw [hq, map_zero] at hirr
        exact hirr.ne_zero rfl
      · exact hirr.not_isUnit ((Ne.isUnit hq).map MvPolynomial.C)
    · exact h0
  have htop: (top Ψ).coeff Ψ.totalDegree = (Ψ.coeff (Finsupp.single 1 Ψ.totalDegree): ℚ) := by
    unfold top
    rw [w113006, Finset.sum_eq_single (Finsupp.single 1 Ψ.totalDegree)]
    · rw [if_pos (by simp), MvPolynomial.coeff_homogeneousComponent, if_pos (by simp)]
    · intro m hm hL1
      rw [if_neg]
      intro h1
      apply hL1
      apply w724651 m _ h1
      apply w216317
      rw [MvPolynomial.mem_support_iff] at hm ⊢
      rw [MvPolynomial.coeff_homogeneousComponent] at hm
      intro h0
      apply hm
      simp [h0]
    · intro hnot
      rw [MvPolynomial.notMem_support_iff.mp hnot]
      simp
  have hL15: (Ψ.coeff (Finsupp.single 1 Ψ.totalDegree): ℚ) ≠ 0 := by
    rw [← htop]
    have hL1: top Ψ ≠ 0 := by
      intro h0
      rw [h0, Polynomial.natDegree_zero] at hinf
      omega
    have := Polynomial.leadingCoeff_ne_zero.mpr hL1
    rwa [Polynomial.leadingCoeff, hinf] at this
  have hc: Ψ.coeff (Finsupp.single 1 Ψ.totalDegree) ≠ 0 := by exact_mod_cast hL15
  have hL11: (w691968 Ψ).coeff Ψ.totalDegree =
      Polynomial.C (Ψ.coeff (Finsupp.single 1 Ψ.totalDegree)) := by
    rw [w054120, Finset.sum_eq_single (Finsupp.single 1 Ψ.totalDegree)]
    · rw [if_pos (by simp)]
      simp
    · intro m hm hL1
      rw [if_neg]
      intro h1
      exact hL1 (w724651 m _ h1 (w216317 Ψ m hm))
    · intro hnot
      rw [MvPolynomial.notMem_support_iff.mp hnot]
      simp
  have hyk: ∀ k, Ψ.totalDegree < k → (w691968 Ψ).coeff k = 0 := by
    intro k hk
    rw [w054120]
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [if_neg]
    have := w216317 Ψ m hm
    omega
  have hL9: (w691968 Ψ).natDegree = Ψ.totalDegree := by
    apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hyk
    · rw [hL11]
      exact Polynomial.C_ne_zero.mpr hc
  refine ⟨hD1, h.size.1.1, hL9, hc, ?_⟩
  rw [Polynomial.leadingCoeff, hL9, hL11]
theorem w964943 (Ψ: MvPolynomial (Fin 2) ℤ) (c: Fin 4 → Fin 3 → ℤ) (i: Fin 4)
    (x y: ℂ) (hΨ: MvPolynomial.aeval ![x, y] Ψ = 0) (hl: natDegreeNeEval c 1 x y i = 0) :
    Polynomial.aeval x (w671616 Ψ c i) = 0 := by
  have hl' : ((c i 0: ℤ): ℂ)+(c i 1: ℂ)*x +
      (c i 2: ℂ)*y = 0 := by
    simpa [natDegreeNeEval] using hl
  unfold w671616
  split_ifs with h2
  · simp only [map_add, map_mul, Polynomial.aeval_X, eq_intCast, map_intCast]
    simpa [h2] using hl'
  · have hy: -((c i 0: ℂ)+(c i 1: ℂ)*x) =
        (c i 2: ℂ)*y := by linear_combination -hl'
    rw [map_sum]
    have key: ∀ m ∈ Ψ.support, Polynomial.aeval x (Polynomial.C (Ψ.coeff m) *
        Polynomial.X^(m 0)*(-(Polynomial.C (c i 0)+Polynomial.C (c i 1)*Polynomial.X)) ^
          (m 1)*Polynomial.C (c i 2)^(Ψ.totalDegree - m 1)) =
        (c i 2: ℂ)^Ψ.totalDegree *
          ((Ψ.coeff m: ℂ)*(x^(m 0)*y^(m 1))) := by
      intro m hm
      have hle: m 1 ≤ Ψ.totalDegree := by
        have := MvPolynomial.le_totalDegree hm
        rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at this
        omega
      simp only [map_mul, map_pow, map_neg, map_add, Polynomial.aeval_X, eq_intCast,
        map_intCast]
      rw [hy, mul_pow]
      conv_rhs => rw [← Nat.sub_add_cancel hle, pow_add]
      ring
    rw [Finset.sum_congr rfl key, ← Finset.mul_sum]
    have he: MvPolynomial.aeval ![x, y] Ψ = ∑ m ∈ Ψ.support,
        (Ψ.coeff m: ℂ)*(x^(m 0)*y^(m 1)) := by
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
      simp [Fin.prod_univ_two]
    rw [← he, hΨ, mul_zero]
theorem w111746: ∃ e: MvPolynomial (Fin 2) ℚ ≃+* Polynomial (Polynomial ℚ),
    ∀ p, e p = (MvPolynomial.aeval ![Polynomial.C Polynomial.X, Polynomial.X] :
      MvPolynomial (Fin 2) ℚ →ₐ[ℚ] Polynomial (Polynomial ℚ)) p := by
  let f: MvPolynomial (Fin 2) ℚ →+* Polynomial (Polynomial ℚ) :=
    (MvPolynomial.aeval ![Polynomial.C Polynomial.X, Polynomial.X] :
      MvPolynomial (Fin 2) ℚ →ₐ[ℚ] Polynomial (Polynomial ℚ)).toRingHom
  let g: Polynomial (Polynomial ℚ) →+* MvPolynomial (Fin 2) ℚ :=
    Polynomial.eval₂RingHom (Polynomial.eval₂RingHom MvPolynomial.C (X 0)) (X 1)
  have hgf: g.comp f = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [f, g, Polynomial.eval₂_C]
    · intro i; fin_cases i <;> simp [f, g]
  have hfg: f.comp g = RingHom.id _ := by
    apply Polynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext'
      · exact RingHom.ext_rat _ _
      · simp [f, g]
    · simp [f, g]
  exact ⟨RingEquiv.ofRingHom f g hfg hgf, fun p => rfl⟩
theorem w066617 (n: ℕ) (Ψ: MvPolynomial (Fin 2) ℤ) (c: Fin 4 → Fin 3 → ℤ) {κ: Type} [Field κ]
    (s: Fin 4 → κ) (b x₀ y₀: κ) (h: Arithmetic.LevelSeven.Field.Frame n Ψ c s b x₀ y₀): w913682 Ψ ≠ 0 := by
  obtain ⟨-, -, -, hc0, hlc⟩ := w399844 n Ψ c s b x₀ y₀ h
  obtain ⟨e, he⟩ := w111746
  let φ: Polynomial ℤ →+* Polynomial ℚ := Polynomial.mapRingHom (Int.castRingHom ℚ)
  have hφ: Function.Injective φ := Polynomial.map_injective _ Int.cast_injective
  have hPQ: (w691968 Ψ).map φ = e (MvPolynomial.map (Int.castRingHom ℚ) Ψ) := by
    rw [he]
    have key: (Polynomial.mapRingHom φ).comp
        (MvPolynomial.aeval ![Polynomial.C Polynomial.X, Polynomial.X] :
          MvPolynomial (Fin 2) ℤ →ₐ[ℤ] Polynomial (Polynomial ℤ)).toRingHom =
        (MvPolynomial.aeval ![Polynomial.C Polynomial.X, Polynomial.X] :
          MvPolynomial (Fin 2) ℚ →ₐ[ℚ] Polynomial (Polynomial ℚ)).toRingHom.comp
          (MvPolynomial.map (Int.castRingHom ℚ)) := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp [φ]
      · intro i; fin_cases i <;> simp [φ]
    exact congrArg (fun F => F Ψ) key
  have hirr: Irreducible ((w691968 Ψ).map φ) := by
    rw [hPQ]; exact (MulEquiv.irreducible_iff e).2 h.w403806
  have hprim: ((w691968 Ψ).map φ).IsPrimitive := by
    rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
    intro r hr
    have h1 := (Polynomial.C_dvd_iff_dvd_coeff r _).1 hr ((w691968 Ψ).map φ).natDegree
    rw [Polynomial.coeff_natDegree, Polynomial.leadingCoeff_map_of_injective hφ, hlc] at h1
    refine isUnit_of_dvd_unit h1 ?_
    simp only [φ, Polynomial.coe_mapRingHom, Polynomial.map_C]
    have hq: ((Ψ.coeff (Finsupp.single 1 Ψ.totalDegree): ℤ): ℚ) ≠ 0 := Int.cast_ne_zero.2 hc0
    exact Polynomial.isUnit_C.2 hq.isUnit
  have hL13 := (hprim.irreducible_iff_irreducible_map_fraction_map (K := RatFunc ℚ)).1 hirr
  let ι: Polynomial ℤ →+* RatFunc ℚ := (algebraMap (Polynomial ℚ) (RatFunc ℚ)).comp φ
  have hι: Function.Injective ι :=
    (IsFractionRing.injective (Polynomial ℚ) (RatFunc ℚ)).comp hφ
  rw [Polynomial.map_map] at hL13
  have hsep: ((w691968 Ψ).map ι).Separable := hL13.separable
  have hL1 := Polynomial.resultant_ne_zero _ _ hsep
  rw [Polynomial.derivative_map, Polynomial.natDegree_map_eq_of_injective hι,
    Polynomial.natDegree_map_eq_of_injective hι, Polynomial.resultant_map_map] at hL1
  intro h0
  apply hL1
  unfold w913682 at h0
  rw [h0, map_zero]
theorem w890137 (u v: ℤ) (a b k: ℕ) (hk: a+b ≤ k) :
    (Polynomial.X^a*(Polynomial.C u*Polynomial.X+Polynomial.C v)^b).coeff k =
      if a+b = k then u^b else 0 := by
  rw [Polynomial.coeff_X_pow_mul', if_pos (by omega)]
  have hd: (Polynomial.C u*Polynomial.X+Polynomial.C v).natDegree ≤ 1 :=
    Polynomial.natDegree_linear_le
  split_ifs with h
  · have e: k - a = b*1 := by omega
    rw [e, Polynomial.coeff_pow_of_natDegree_le hd, Polynomial.coeff_add,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
    simp
  · apply Polynomial.coeff_eq_zero_of_natDegree_lt
    calc _ ≤ b*1 := Polynomial.natDegree_pow_le_of_le b hd
      _ < k - a := by omega
theorem w713867 (Ψ: MvPolynomial (Fin 2) ℤ) (m: Fin 2 →₀ ℕ) (hm: m ∈ Ψ.support) :
    m 0+m 1 ≤ Ψ.totalDegree := by
  have := MvPolynomial.le_totalDegree hm
  simpa [Finsupp.sum_fintype, Fin.sum_univ_two] using this
theorem w131006 (Ψ: MvPolynomial (Fin 2) ℤ) (c: Fin 4 → Fin 3 → ℤ) (i: Fin 4)
    (hL0: c i 2 ≠ 0) :
    (w671616 Ψ c i).coeff Ψ.totalDegree = ∑ m ∈ Ψ.support,
      Ψ.coeff m*c i 2^(Ψ.totalDegree - m 1) *
        (if m 0+m 1 = Ψ.totalDegree then (-c i 1)^m 1 else 0) := by
  unfold w671616
  rw [if_neg hL0, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun m hm => ?_
  have e: Polynomial.C (Ψ.coeff m)*Polynomial.X^(m 0) *
      (-(Polynomial.C (c i 0)+Polynomial.C (c i 1)*Polynomial.X))^(m 1) *
      Polynomial.C (c i 2)^(Ψ.totalDegree - m 1) =
      Polynomial.C (Ψ.coeff m*c i 2^(Ψ.totalDegree - m 1)) *
        (Polynomial.X^(m 0) *
          (Polynomial.C (-c i 1)*Polynomial.X+Polynomial.C (-c i 0))^(m 1)) := by
    simp only [map_mul, map_pow, map_neg]; ring
  rw [e, Polynomial.coeff_C_mul, w890137 _ _ _ _ _ (w713867 Ψ m hm)]
theorem w840903 (Ψ: MvPolynomial (Fin 2) ℤ) (c: Fin 4 → Fin 3 → ℤ) (i: Fin 4)
    (hL0: c i 2 ≠ 0) :
    (((w671616 Ψ c i).coeff Ψ.totalDegree: ℤ): ℚ) =
      (c i 2: ℚ)^Ψ.totalDegree*(top Ψ).eval (-(c i 1: ℚ) / c i 2) := by
  have hL10: (c i 2: ℚ) ≠ 0 := by exact_mod_cast hL0
  rw [w131006 Ψ c i hL0]
  unfold top
  rw [homogeneousComponent_apply, map_sum, Polynomial.eval_finsetSum, Finset.sum_filter,
    Finset.mul_sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hle := w713867 Ψ m hm
  have hL2: m.degree = m 0+m 1 := by rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]
  rw [hL2, aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  split_ifs with w413249
  · obtain ⟨k, hk⟩ : ∃ k, Ψ.totalDegree = k+m 1 := ⟨Ψ.totalDegree - m 1, by omega⟩
    simp
    rw [hk, Nat.add_sub_cancel, pow_add, div_pow]
    field_simp
  · simp
theorem w115953 (n: ℕ) (Ψ: MvPolynomial (Fin 2) ℤ) (c: Fin 4 → Fin 3 → ℤ) {κ: Type} [Field κ]
    (s: Fin 4 → κ) (b x₀ y₀: κ) (h: Arithmetic.LevelSeven.Field.Frame n Ψ c s b x₀ y₀) (i: Fin 4) :
    w671616 Ψ c i ≠ 0 := by
  obtain ⟨hD1, -, -, -, -⟩ := w399844 n Ψ c s b x₀ y₀ h
  have hcop := h.inf.2.2 i
  have htop := h.inf.1
  by_cases hL0: c i 2 = 0
  · have hc1: c i 1 ≠ 0 := by
      intro hc1
      have h0: natDegreeNeEval c (0: Polynomial ℚ) 1 Polynomial.X i = 0 := by
        simp [natDegreeNeEval, hc1, hL0]
      rw [h0, isCoprime_zero_right] at hcop
      have := Polynomial.natDegree_eq_zero_of_isUnit hcop
      omega
    unfold w671616
    rw [if_pos hL0]
    intro h0
    have := congrArg (fun p : Polynomial ℤ => p.coeff 1) h0
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C] at this
    simp at this
    exact hc1 this
  · have hL10: (c i 2: ℚ) ≠ 0 := by exact_mod_cast hL0
    have hL3: (natDegreeNeEval c (0: Polynomial ℚ) 1 Polynomial.X i).eval (-(c i 1: ℚ) / c i 2) = 0 := by
      simp [natDegreeNeEval]
      field_simp
      ring
    have hL23: (top Ψ).eval (-(c i 1: ℚ) / c i 2) ≠ 0 := by
      obtain ⟨u, v, huv⟩ := hcop
      intro h0
      have := congrArg (Polynomial.eval   (-(c i 1: ℚ) / c i 2)) huv
      simp only [Polynomial.eval_add, Polynomial.eval_mul, h0, hL3, mul_zero, add_zero,
        Polynomial.eval_one] at this
      exact zero_ne_one this
    have hL12 := w840903 Ψ c i         hL0
    intro h0
    rw [h0, Polynomial.coeff_zero, Int.cast_zero] at hL12
    exact (mul_ne_zero (pow_ne_zero _ hL10) hL23) hL12.symm
theorem w833592 (p: Polynomial ℤ) (S: Finset ℕ) (hS: p.support ⊆ S) :
    expLeY p = ∑ i ∈ S, |p.coeff i| := by
  unfold expLeY
  refine Finset.sum_subset hS fun i _ hi => ?_
  rw [Polynomial.notMem_support_iff.mp hi, abs_zero]
theorem w036349 (k: ℕ) (a: ℤ): expLeY (Polynomial.monomial k a) = |a| := by
  rw [w833592 _ {k} (Polynomial.support_monomial_subset k a)]
  simp
theorem w360784 (Ψ: MvPolynomial (Fin 2) ℤ) :
    w691968 Ψ = ∑ m ∈ Ψ.support,
      Polynomial.C (Polynomial.monomial (m 0) (Ψ.coeff m))*Polynomial.X^(m 1) := by
  unfold w691968
  conv_lhs => rw [Ψ.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _),
    Fin.prod_univ_two, ← Polynomial.C_mul_X_pow_eq_monomial]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_mul, map_pow]
  rw [← mul_assoc]
  congr 2
theorem w109700 (Ψ: MvPolynomial (Fin 2) ℤ) (j: ℕ) :
    (w691968 Ψ).coeff j = ∑ m ∈ Ψ.support,
      if j = m 1 then Polynomial.monomial (m 0) (Ψ.coeff m) else 0 := by
  rw [w360784, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
theorem w402791 (n: ℕ) (Ψ: MvPolynomial (Fin 2) ℤ) (hb: v992012 n Ψ)
    (j: ℕ): expLeY ((w691968 Ψ).coeff j) ≤ 2^n ∧ ((w691968 Ψ).coeff j).natDegree ≤ n := by
  rw [w109700]
  constructor
  · refine (Finset.le_sum_of_subadditive expLeY (by simp [expLeY]) (fun p q => (w964272 p q).1)
      _ _).trans ?_
    calc ∑ m ∈ Ψ.support,
          expLeY (if j = m 1 then Polynomial.monomial (m 0) (Ψ.coeff m) else 0)
        ≤ ∑ m ∈ Ψ.support, ((Ψ.coeff m).natAbs: ℤ) := Finset.sum_le_sum fun m _ => by
          split_ifs
          · rw [w036349, Int.abs_eq_natAbs]
          · simp [expLeY]
      _ ≤ 2^n := by exact_mod_cast hb.2
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
    split_ifs
    · refine (Polynomial.natDegree_monomial_le _).trans (le_trans ?_ hb.1)
      have := MvPolynomial.le_totalDegree hm
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at this
      omega
    · simp
theorem w465932 (n: ℕ) (Ψ: MvPolynomial (Fin 2) ℤ) (hb: v992012 n Ψ)
    (hd: (w691968 Ψ).natDegree ≤ n) (j: ℕ) :
    expLeY ((Polynomial.derivative (w691968 Ψ)).coeff j) ≤ ((n*2^n: ℕ): ℤ) ∧
      ((Polynomial.derivative (w691968 Ψ)).coeff j).natDegree ≤ n := by
  rw [Polynomial.coeff_derivative]
  obtain ⟨h1, h2⟩ := w402791 n Ψ hb (j+1)
  by_cases hj: j+1 ≤ n
  · have e: ((j: Polynomial ℤ)+1) = Polynomial.monomial 0 ((j+1: ℕ): ℤ) := by
      rw [Polynomial.monomial_zero_left]; simp
    rw [e]
    constructor
    · refine ((w964272 _ _).2.1).trans ?_
      rw [w036349, abs_of_nonneg (by positivity)]
      have: ((j+1: ℕ): ℤ) ≤ n := by exact_mod_cast hj
      push_cast
      nlinarith [w271042 ((w691968 Ψ).coeff (j+1))]
    · rw [Polynomial.monomial_zero_left]
      exact (Polynomial.natDegree_mul_C_le _ _).trans h2
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
    simp [expLeY]
theorem w341412 (f g: Polynomial (Polynomial ℤ)) (m k: ℕ)
    (i j: Fin (m+k)) :
    Polynomial.sylvester f g m k i j = 0 ∨ (∃ t, Polynomial.sylvester f g m k i j = f.coeff t) ∨
      ∃ t, Polynomial.sylvester f g m k i j = g.coeff t := by
  unfold Polynomial.sylvester
  rw [Matrix.of_apply]
  induction j using Fin.addCases with
  | left j₁ =>
    rw [Fin.addCases_left]
    split_ifs
    · exact Or.inr (Or.inr ⟨_, rfl⟩)
    · exact Or.inl rfl
  | right j₁ =>
    rw [Fin.addCases_right]
    split_ifs
    · exact Or.inr (Or.inl ⟨_, rfl⟩)
    · exact Or.inl rfl
theorem w504277 (n k: ℕ) (hn: 1 ≤ n) (hk: k ≤ 2*n) :
    k.factorial*(n*2^n)^k ≤ 2^(6*n^2+2*n) := by
  have hn2: n ≤ 2^n := (Nat.lt_pow_self (by norm_num)).le
  have h1: k.factorial ≤ (2*n)^(2*n) :=
    (Nat.factorial_le_pow k).trans
      ((Nat.pow_le_pow_left hk k).trans (Nat.pow_le_pow_right (by omega) hk))
  have h2: (n*2^n)^k ≤ (n*2^n)^(2*n) :=
    Nat.pow_le_pow_right (by positivity) hk
  have h3: (2*n)^(2*n) ≤ (2^(n+1))^(2*n) :=
    Nat.pow_le_pow_left (by rw [pow_succ]; omega) _
  have h4: (n*2^n)^(2*n) ≤ (2^n*2^n)^(2*n) :=
    Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hn2) _
  calc k.factorial*(n*2^n)^k
      ≤ (2^(n+1))^(2*n)*(2^n*2^n)^(2*n) :=
        Nat.mul_le_mul (h1.trans h3) (h2.trans h4)
    _ = 2^(6*n^2+2*n) := by
        rw [← pow_add, ← pow_mul, ← pow_mul, ← pow_add]
        congr 1
        ring
theorem w961178 (n: ℕ) (Ψ: MvPolynomial (Fin 2) ℤ) (c: Fin 4 → Fin 3 → ℤ) {κ: Type} [Field κ]
    (s: Fin 4 → κ) (b x₀ y₀: κ) (h: Arithmetic.LevelSeven.Field.Frame n Ψ c s b x₀ y₀) :
    (w913682 Ψ).natDegree ≤ 2*n^2 ∧ expLeY (w913682 Ψ) ≤ 2^(6*n^2+2*n) := by
  obtain ⟨hD1, w547519, hL2, -, -⟩ := w399844 n Ψ c s b x₀ y₀ h
  have hb := h.size.1
  have hn: 1 ≤ n := hD1.trans w547519
  have hL21: (w691968 Ψ).natDegree ≤ n := hL2 ▸ w547519
  have hL27 := Polynomial.natDegree_derivative_le (w691968 Ψ)
  have hL14: ∀ i j, expLeY (Polynomial.sylvester (w691968 Ψ) (Polynomial.derivative (w691968 Ψ))
      (w691968 Ψ).natDegree (Polynomial.derivative (w691968 Ψ)).natDegree i j) ≤ n*2^n ∧
      (Polynomial.sylvester (w691968 Ψ) (Polynomial.derivative (w691968 Ψ))
      (w691968 Ψ).natDegree (Polynomial.derivative (w691968 Ψ)).natDegree i j).natDegree ≤ n := by
    intro i j
    rcases w341412 (w691968 Ψ) (Polynomial.derivative (w691968 Ψ)) _ _ i j
      with e | ⟨t, e⟩ | ⟨t, e⟩ <;> rw [e]
    · simp [expLeY]
    · obtain ⟨h1, h2⟩ := w402791 n Ψ hb t
      refine ⟨h1.trans ?_, h2⟩
      exact_mod_cast Nat.le_mul_of_pos_left _ hn
    · exact_mod_cast w465932 n Ψ hb hL21 t
  obtain ⟨hL20, w263493⟩ := w727562 _ (n*2^n) n _ hL14
  have hk: (w691968 Ψ).natDegree+(Polynomial.derivative (w691968 Ψ)).natDegree ≤ 2*n := by
    omega
  unfold w913682 Polynomial.resultant
  constructor
  · refine w263493.trans ?_
    calc _ ≤ 2*n*n := Nat.mul_le_mul_right _ hk
      _ = 2*n^2 := by ring
  · refine hL20.trans ?_
    exact_mod_cast w504277 n _ hn hk
theorem w932211 (p: Polynomial ℤ) (t: Finset ℕ) (ht: p.support ⊆ t) :
    expLeY p = ∑ j ∈ t, |p.coeff j| := by
  unfold expLeY
  refine Finset.sum_subset ht fun x _ hx => ?_
  rw [Polynomial.notMem_support_iff.mp hx, abs_zero]
theorem w389574 (a: ℤ): expLeY (Polynomial.C a) = |a| := by
  rw [w932211 _ {0} (Polynomial.support_C_subset a)]
  simp
theorem w642176 (k: ℕ): expLeY ((Polynomial.X: Polynomial ℤ)^k) = 1 := by
  rw [w932211 _ {k} (Polynomial.support_X_pow k).le]
  simp
theorem w340482 (p q: Polynomial ℤ) (B C: ℤ) (hp: expLeY p ≤ B) (hq: expLeY q ≤ C) :
    expLeY (p*q) ≤ B*C :=
  (w964272 p q).2.1.trans (mul_le_mul hp hq (w271042 q) ((w271042 p).trans hp))
theorem w756579 (p: Polynomial ℤ) (k: ℕ): expLeY (p^k) ≤ expLeY p^k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, ← Polynomial.C_1, w389574, abs_one]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact w340482 _ _ _ _ ih le_rfl
theorem w128276 (n D m: ℕ) (hm: m ≤ D) (hD: D ≤ n) :
    (n+1)*m+n*(D - m) ≤ n^2+n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  have: n*(m+k) ≤ n*n := Nat.mul_le_mul_left n hD
  rw [Nat.add_sub_cancel_left]
  nlinarith
theorem w701467 (n: ℕ) (Ψ: MvPolynomial (Fin 2) ℤ) (c: Fin 4 → Fin 3 → ℤ) {κ: Type} [Field κ]
    (s: Fin 4 → κ) (b x₀ y₀: κ) (h: Arithmetic.LevelSeven.Field.Frame n Ψ c s b x₀ y₀) (i: Fin 4) :
    (w671616 Ψ c i).natDegree ≤ n ∧ expLeY (w671616 Ψ c i) ≤ 2^(n^2+2*n) := by
  obtain ⟨hD1, w547519, -, -, -⟩ := w399844 n Ψ c s b x₀ y₀ h
  have hc: ∀ j, |c i j| ≤ 2^n := fun j => by
    have := h.size.2 i j
    rw [Int.abs_eq_natAbs]
    exact_mod_cast this
  have hL3: expLeY (Polynomial.C (c i 0)+Polynomial.C (c i 1)*Polynomial.X) ≤ 2^(n+1) := by
    calc _ ≤ expLeY (Polynomial.C (c i 0))+expLeY (Polynomial.C (c i 1)*Polynomial.X) :=
          (w964272 _ _).1
      _ ≤ 2^n+2^n*1 := by
          refine add_le_add ((w389574 _).le.trans (hc 0)) (w340482 _ _ _ _
            ((w389574 _).le.trans (hc 1)) ?_)
          rw [← pow_one (Polynomial.X: Polynomial ℤ), w642176]
      _ = 2^(n+1) := by ring
  have hdl: (Polynomial.C (c i 0)+Polynomial.C (c i 1)*Polynomial.X).natDegree ≤ 1 := by
    rw [add_comm]
    exact Polynomial.natDegree_linear_le
  unfold w671616
  split_ifs with h2
  · refine ⟨hdl.trans hD1 |>.trans w547519, hL3.trans ?_⟩
    exact pow_le_pow_right₀ (by norm_num) (by nlinarith)
  · refine ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_, ?_⟩
    · have hm' := MvPolynomial.le_totalDegree hm
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hm'
      refine Polynomial.natDegree_mul_le.trans ?_
      rw [← Polynomial.C_pow, Polynomial.natDegree_C, add_zero]
      refine Polynomial.natDegree_mul_le.trans ?_
      refine (add_le_add (Polynomial.natDegree_mul_le.trans (add_le_add
        (Polynomial.natDegree_C _).le (Polynomial.natDegree_X_pow_le _)))
        (Polynomial.natDegree_pow_le)).trans ?_
      rw [Polynomial.natDegree_neg]
      have := Nat.mul_le_mul_left (m 1) hdl
      omega
    · have hL18: ∑ m ∈ Ψ.support, |Ψ.coeff m| ≤ 2^n := by
        have := h.size.1.2
        simp only [Int.abs_eq_natAbs]
        exact_mod_cast this
      calc _ ≤ ∑ m ∈ Ψ.support, expLeY (Polynomial.C (Ψ.coeff m)*Polynomial.X^(m 0) *
              (-(Polynomial.C (c i 0)+Polynomial.C (c i 1)*Polynomial.X))^(m 1) *
              Polynomial.C (c i 2)^(Ψ.totalDegree - m 1)) :=
            Finset.le_sum_of_subadditive expLeY (by simp [expLeY]) (fun p q => (w964272 p q).1) _ _
        _ ≤ ∑ m ∈ Ψ.support, |Ψ.coeff m| * 2^(n^2+n) := Finset.sum_le_sum fun m hm => ?_
        _ = (∑ m ∈ Ψ.support, |Ψ.coeff m|)*2^(n^2+n) := (Finset.sum_mul _ _ _).symm
        _ ≤ 2^n*2^(n^2+n) := mul_le_mul_of_nonneg_right hL18 (by positivity)
        _ = 2^(n^2+2*n) := by rw [← pow_add]; ring_nf
      have hm' := MvPolynomial.le_totalDegree hm
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hm'
      have hL: expLeY (-(Polynomial.C (c i 0)+Polynomial.C (c i 1)*Polynomial.X)) ≤
          2^(n+1) := by
        rw [(w964272 _ 0).2.2]
        exact hL3
      have ht := w340482 _ _ _ _ (w340482 _ _ _ _
        (w340482 _ _ _ _ (w389574 (Ψ.coeff m)).le (w642176 (m 0)).le)
        ((w756579 _ (m 1)).trans (pow_le_pow_left₀ (w271042 _) hL (m 1))))
        ((w756579 _ (Ψ.totalDegree - m 1)).trans
          (pow_le_pow_left₀ (w271042 _) ((w389574 _).le.trans (hc 2)) _))
      refine ht.trans ?_
      rw [mul_one, mul_assoc, ← pow_mul, ← pow_mul, ← pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num)
        (by have := w128276 n Ψ.totalDegree (m 1) (by omega) w547519; linarith))
        (abs_nonneg _)
theorem w937108 {K: Type} [CommRing K] (φ: Polynomial ℤ →+* K) (y: K)
    (P Q: Polynomial (Polynomial ℤ)) (hP0: P.natDegree ≠ 0) (hP: P.eval₂ φ y = 0)
    (hQ: Q.eval₂ φ y = 0): φ (P.resultant Q) = 0 := by
  obtain ⟨p, q, -, -, hpq⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant
    (m := P.natDegree) (n := Q.natDegree) P Q le_rfl le_rfl (Or.inl hP0)
  have := congrArg (Polynomial.eval₂ φ y) hpq
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, hP, hQ, zero_mul, add_zero,
    Polynomial.eval₂_C] at this
  exact this.symm
theorem w084394 (n: ℕ) (Ψ: MvPolynomial (Fin 2) ℤ) (c: Fin 4 → Fin 3 → ℤ)
    {κ: Type} [Field κ] (s: Fin 4 → κ) (b x₀ y₀: κ)
    (h: Arithmetic.LevelSeven.Field.Frame n Ψ c s b x₀ y₀) (x y: ℂ)
    (hΨ: MvPolynomial.aeval ![x, y] Ψ = 0)
    (hc: MvPolynomial.aeval ![x, y] (pderiv 1 Ψ) = 0 ∨ ∃ i, natDegreeNeEval c 1 x y i = 0) :
    Polynomial.aeval x (polynomialInProof_46 Ψ c) = 0 := by
  obtain ⟨hD1, -, hL2, -, -⟩ := w399844 n Ψ c s b x₀ y₀ h
  unfold polynomialInProof_46
  rw [map_mul]
  rcases hc with hc | ⟨i, hi⟩
  · have e1 := (w173964 _ Ψ x y).1
    have e2 := (w173964 _ (pderiv 1 Ψ) x y).1
    rw [(w173964 _ Ψ x y).2] at e2
    have h1 := w937108 (Polynomial.eval₂RingHom (Int.castRingHom (ℂ)) x) y
      (w691968 Ψ) (Polynomial.derivative (w691968 Ψ)) (by rw [hL2]; omega) (by rw [← e1]; exact hΨ)
      (by rw [← e2]; exact hc)
    have h2: Polynomial.aeval x (w913682 Ψ) = 0 := by
      have e: algebraMap ℤ (ℂ) = Int.castRingHom _ := RingHom.ext_int _ _
      rw [Polynomial.aeval_def, e]; exact h1
    rw [h2, zero_mul]
  · rw [map_prod, Finset.prod_eq_zero (Finset.mem_univ i) (w964943 Ψ c i x y hΨ hi), mul_zero]
theorem w309704 (n: ℕ) (Ψ: MvPolynomial (Fin 2) ℤ) (c: Fin 4 → Fin 3 → ℤ) {κ: Type} [Field κ]
    (s: Fin 4 → κ) (b x₀ y₀: κ) (h: Arithmetic.LevelSeven.Field.Frame n Ψ c s b x₀ y₀) :
    (polynomialInProof_46 Ψ c).natDegree ≤ 2*n^2+4*n ∧ expLeY (polynomialInProof_46 Ψ c) ≤ 2^(10*n^2+10*n) := by
  obtain ⟨hd, hl⟩ := w961178 n Ψ c s b x₀ y₀ h
  have hk := fun i => w701467 n Ψ c s b x₀ y₀ h i
  have m := fun p q => (w964272 p q).2.1
  unfold polynomialInProof_46
  rw [Fin.prod_univ_four]
  constructor
  · have e0 := Polynomial.natDegree_mul_le (p := w913682 Ψ)
      (q := w671616 Ψ c 0*w671616 Ψ c 1*w671616 Ψ c 2*w671616 Ψ c 3)
    have e1 := Polynomial.natDegree_mul_le
      (p := w671616 Ψ c 0*w671616 Ψ c 1*w671616 Ψ c 2) (q := w671616 Ψ c 3)
    have e2 := Polynomial.natDegree_mul_le
      (p := w671616 Ψ c 0*w671616 Ψ c 1) (q := w671616 Ψ c 2)
    have w694113 := Polynomial.natDegree_mul_le (p := w671616 Ψ c 0) (q := w671616 Ψ c 1)
    have := (hk 0).1; have := (hk 1).1; have := (hk 2).1; have := (hk 3).1
    omega
  · have hL19 := (m _ _).trans (mul_le_mul (hk 0).2 (hk 1).2 (w271042 _) (by positivity))
    have hL16 := (m _ _).trans (mul_le_mul hL19 (hk 2).2 (w271042 _) (by positivity))
    have hL25 := (m _ _).trans (mul_le_mul hL16 (hk 3).2 (w271042 _) (by positivity))
    refine ((m _ _).trans (mul_le_mul hl hL25 (w271042 _) (by positivity))).trans (le_of_eq ?_)
    simp only [← pow_add]
    ring_nf
end w321270
theorem w321270: v782116 := by
  intro F _ _ n Ψ c s b x₀ y₀ h
  obtain ⟨hD1, w547519, -, -, -⟩ := w321270.w399844 n Ψ c s b x₀ y₀ h
  have hL6: w321270.polynomialInProof_46 Ψ c ≠ 0 := by
    unfold w321270.polynomialInProof_46
    refine mul_ne_zero (w321270.w066617 n Ψ c s b x₀ y₀ h) ?_
    exact Finset.prod_ne_zero_iff.mpr fun i _ => w321270.w115953 n Ψ c s b x₀ y₀ h i
  obtain ⟨hL2, w239942⟩ := w321270.w309704 n Ψ c s b x₀ y₀ h
  obtain ⟨f, hsep, hdvd, w432456⟩ := w321270.w766581 _ hL6
  have hL22: f.natDegree ≤ 2*n^2+4*n :=
    (Polynomial.natDegree_le_of_dvd hdvd hL6).trans hL2
  have hn: 1 ≤ n := hD1.trans w547519
  refine ⟨f, ⟨hsep, ?_, ?_⟩, ?_⟩
  · nlinarith
  · intro i
    have h1 := w321270.w753180 f _ hdvd hL6 i
    have h2: (2: ℤ)^f.natDegree ≤ 2^(2*n^2+4*n) :=
      pow_le_pow_right₀ (by norm_num) hL22
    calc |f.coeff i| ≤ 2^f.natDegree*w321270.expLeY (w321270.polynomialInProof_46 Ψ c) := h1
      _ ≤ 2^(2*n^2+4*n)*2^(10*n^2+10*n) :=
        mul_le_mul h2 w239942 (w321270.w271042 _) (by positivity)
      _ = 2^(12*n^2+14*n) := by rw [← pow_add]; ring_nf
      _ ≤ 2^((5*n+5)^2) := pow_le_pow_right₀ (by norm_num) (by nlinarith)
      _ = ((w123713 n: ℕ): ℤ) := by simp [w123713]
  · intro x y hΨ hc
    have e: algebraMap ℤ ℂ = Int.castRingHom ℂ := RingHom.ext_int _ _
    have hL26: MvPolynomial.aeval ![x, y] Ψ = 0 := by
      rw [MvPolynomial.aeval_def, e, ← MvPolynomial.eval_map]; exact hΨ
    have hc' : MvPolynomial.aeval ![x, y] (pderiv 1 Ψ) = 0 ∨ ∃ i, natDegreeNeEval c 1 x y i = 0 := by
      rcases hc with hc | hc
      · left
        rw [MvPolynomial.aeval_def, e, ← MvPolynomial.eval_map, ← MvPolynomial.pderiv_map]
        exact hc
      · exact Or.inr hc
    exact w432456 x (w321270.w084394 n Ψ c s b x₀ y₀ h x y hL26 hc')
end Arithmetic.LevelSeven.Field
end
end
