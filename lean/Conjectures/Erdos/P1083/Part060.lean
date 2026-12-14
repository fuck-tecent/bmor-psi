import Mathlib
import Conjectures.Erdos.P1083.Part058

-- Adapted and regrouped for 4.36.0 for the distance exponent problem.
-- Portions from distinct-distances-lean4, Copyright 2026 Yao Xu, and openai/math.
-- Apache License, Version 2.0. See LICENSE and the notices in P1083.

-- DistinctDistances.TrackC.Incidence
noncomputable section
open scoped BigOperators
open Classical
namespace DistinctDistances.TrackC
theorem aux608_linearPolynomial_irreducible (p : Poly 3) (hp : p.totalDegree = 1) :
    Irreducible p := by
  have hp0 : p ≠ 0 := by
    intro h
    rw [h, MvPolynomial.totalDegree_zero] at hp
    omega
  rw [irreducible_iff]
  refine ⟨?_, ?_⟩
  · intro hunit
    have hdeg := (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp hunit).2
    omega
  · intro a b hab
    by_cases ha : IsUnit a
    · exact Or.inl ha
    by_cases hb : IsUnit b
    · exact Or.inr hb
    have ha0 : a ≠ 0 := by
      intro hz
      subst a
      simp at hab
      exact hp0 hab
    have hb0 : b ≠ 0 := by
      intro hz
      subst b
      simp at hab
      exact hp0 hab
    have hpos (q : Poly 3) (hq0 : q ≠ 0) (hqunit : ¬ IsUnit q) :
        1 ≤ q.totalDegree := by
      by_contra h
      have hdeg0 : q.totalDegree = 0 := by omega
      have hcoeff0 : q.coeff 0 ≠ 0 := by
        intro hc
        apply hq0
        rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg0, hc]
        simp
      have hqUnit : IsUnit q := by
        apply (MvPolynomial.isUnit_iff_eq_C_of_isReduced).2
        exact ⟨q.coeff 0, isUnit_iff_ne_zero.mpr hcoeff0,
          MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg0⟩
      exact hqunit hqUnit
    have hadeg := hpos a ha0 ha
    have hbdeg := hpos b hb0 hb
    have hdegprod : a.totalDegree + b.totalDegree = 1 := by
      calc
        a.totalDegree + b.totalDegree = (a * b).totalDegree :=
          (MvPolynomial.totalDegree_mul_of_isDomain ha0 hb0).symm
        _ = p.totalDegree := congrArg MvPolynomial.totalDegree hab.symm
        _ = 1 := hp
    omega
theorem aux608_multiset_card_le_sum_nat {α : Type*} (s : Multiset α) (f : α → ℕ)
    (hf : ∀ a ∈ s, 1 ≤ f a) : s.card ≤ (s.map f).sum := by
  classical
  revert hf
  induction s using Multiset.induction_on with
  | empty => intro; simp
  | @cons a s ih =>
    intro hf
    have htail : ∀ b ∈ s, 1 ≤ f b := by
      intro b hb
      exact hf b (by simp [hb])
    have hhead := hf a (by simp)
    have hrec := ih htail
    simp only [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons]
    omega
theorem aux608_multiset_totalDegree_prod_eq_sum (s : Multiset (Poly 3))
    (hs : ∀ p ∈ s, p ≠ 0) :
    s.prod.totalDegree = (s.map fun p => p.totalDegree).sum := by
  classical
  revert hs
  induction s using Multiset.induction_on with
  | empty => intro; simp
  | @cons p s ih =>
    intro hs
    have hp : p ≠ 0 := hs p (by simp)
    have hs' : ∀ q ∈ s, q ≠ 0 := by
      intro q hq
      exact hs q (by simp [hq])
    have hsprod : s.prod ≠ 0 := Multiset.prod_ne_zero (by
      intro hzero
      exact hs' 0 hzero rfl)
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons,
      MvPolynomial.totalDegree_mul_of_isDomain hp hsprod, ih hs']
private noncomputable instance polyThreeStrongNormalization : StrongNormalizationMonoid (Poly 3) :=
  UniqueFactorizationMonoid.strongNormalizationMonoid
theorem aux608_normalizedFactors_card_le_totalDegree (f : Poly 3) (hf : f ≠ 0) :
    (UniqueFactorizationMonoid.normalizedFactors f).toFinset.card ≤ f.totalDegree := by
  classical
  let nf := UniqueFactorizationMonoid.normalizedFactors f
  have hfactorPos (q : Poly 3) (hq : q ∈ nf) : 1 ≤ q.totalDegree := by
    have hqIrred : Irreducible q := UniqueFactorizationMonoid.irreducible_of_normalized_factor q hq
    have hq0 : q ≠ 0 := by
      intro hz
      exact (UniqueFactorizationMonoid.zero_notMem_normalizedFactors f)
        (by simpa [nf, hz] using hq)
    by_contra hlt
    have hdeg0 : q.totalDegree = 0 := by omega
    have hcoeff0 : q.coeff 0 ≠ 0 := by
      intro hc
      apply hq0
      rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg0, hc]
      simp
    have hqUnit : IsUnit q := by
      apply MvPolynomial.isUnit_iff_eq_C_of_isReduced.mpr
      exact ⟨q.coeff 0, isUnit_iff_ne_zero.mpr hcoeff0,
        MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg0⟩
    exact hqIrred.not_isUnit hqUnit
  have hcard : nf.card ≤ (nf.map fun q => q.totalDegree).sum :=
    aux608_multiset_card_le_sum_nat nf (fun q => q.totalDegree) hfactorPos
  have hprodNe : nf.prod ≠ 0 := Multiset.prod_ne_zero (by
    intro hzero
    exact (UniqueFactorizationMonoid.zero_notMem_normalizedFactors f) (by simpa [nf, hzero]))
  have hprodDeg := aux608_multiset_totalDegree_prod_eq_sum nf (by
    intro q hq hq0
    exact (UniqueFactorizationMonoid.zero_notMem_normalizedFactors f)
      (by simpa [nf, hq0] using hq))
  have hAssoc : Associated nf.prod f := by
    simpa [nf] using UniqueFactorizationMonoid.prod_normalizedFactors hf
  have hdegEq : nf.prod.totalDegree = f.totalDegree := by
    apply le_antisymm
    · exact MvPolynomial.totalDegree_le_of_dvd_of_isDomain hAssoc.dvd hf
    · exact MvPolynomial.totalDegree_le_of_dvd_of_isDomain hAssoc.symm.dvd hprodNe
  calc
    nf.toFinset.card ≤ nf.card := Multiset.toFinset_card_le _
    _ ≤ (nf.map fun q => q.totalDegree).sum := hcard
    _ = nf.prod.totalDegree := hprodDeg.symm
    _ = f.totalDegree := hdegEq
theorem aux608_partition_cells_cover_sample (S : Finset (E 3)) (f : Poly 3)
    (cells : Finset (Set (E 3)))
    (hdisj : ∀ R ∈ cells, ∀ R' ∈ cells, R ≠ R' → Disjoint R R')
    (hunion : (⋃ R ∈ cells, R) = (zeroSet f)ᶜ) :
    (S.filter (fun x => x ∉ zeroSet f)).card ≤
      ∑ R ∈ cells, (pointsIn S R).card := by
  classical
  let X₀ := S.filter (fun x => x ∉ zeroSet f)
  have hpairs : (cells : Set (Set (E 3))).PairwiseDisjoint (fun R => pointsIn S R) := by
    intro R hR R' hR' hne
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    have hxR : x ∈ R := (Finset.mem_filter.mp hx).2
    have hxR' : x ∈ R' := (Finset.mem_filter.mp hx').2
    exact (Set.disjoint_left.mp (hdisj R hR R' hR' hne) hxR) hxR'
  have hcover : (X₀ : Set (E 3)) ⊆ (cells.biUnion (pointsIn S) : Set (E 3)) := by
    intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxS, hxnot⟩
    have hxComp : x ∈ (zeroSet f)ᶜ := by simpa using hxnot
    have hxUnion : x ∈ ⋃ R ∈ cells, R := by rw [hunion]; exact hxComp
    rcases Set.mem_iUnion.mp hxUnion with ⟨R, hxUnion⟩
    rcases Set.mem_iUnion.mp hxUnion with ⟨hR, hxR⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨R, hR, ?_⟩
    exact Finset.mem_filter.mpr ⟨hxS, hxR⟩
  calc
    X₀.card ≤ (cells.biUnion (pointsIn S)).card := Finset.card_le_card hcover
    _ = ∑ R ∈ cells, (pointsIn S R).card := Finset.card_biUnion hpairs
theorem aux608_exists_le_real_average_plus_one {α : Type*} (H : Finset α)
    (g : α → ℕ) (hH : H.Nonempty) (T : ℝ)
    (hT : (∑ a ∈ H, (g a : ℝ)) ≤ T) :
    ∃ a ∈ H, (g a : ℝ) ≤ T / H.card + 1 := by
  by_contra h
  have hstrict : ∀ a ∈ H, T / H.card + 1 < (g a : ℝ) := by
    intro a ha
    exact lt_of_not_ge (by intro hge; exact h ⟨a, ha, hge⟩)
  have hsum := Finset.sum_lt_sum_of_nonempty hH hstrict
  have hconst : (∑ _a ∈ H, (T / H.card + 1)) = T + H.card := by
    calc
      _ = (H.card : ℝ) * (T / H.card + 1) := by simp <;> ring
      _ = T + H.card := by
        have hpos : (H.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hH.card_pos)
        field_simp [hpos]
        <;> ring
  rw [hconst] at hsum
  have hcardpos : (0 : ℝ) < H.card := Nat.cast_pos.mpr hH.card_pos
  linarith
theorem aux608_polynomial_zero_residual_bound (g : Poly 3) (S : Finset (E 3))
    (L : Finset (Line 3)) (k : ℕ) (hk : 3 ≤ k)
    (hmult : ∀ x ∈ S, k ≤ lineMultiplicity L x) :
    let Lz := L.filter (fun l => onPolynomial g l)
    let Lout := L.filter (fun l => ¬ onPolynomial g l)
    ((S.filter (fun x => x ∈ zeroSet g ∧ lineMultiplicity Lz x < 3)).card * (k - 2)) ≤
      L.card * g.totalDegree := by
  classical
  let Lz := L.filter (fun l => onPolynomial g l)
  let Lout := L.filter (fun l => ¬ onPolynomial g l)
  let Sbad := S.filter (fun x => x ∈ zeroSet g ∧ lineMultiplicity Lz x < 3)
  have hsplit (x : E 3) : lineMultiplicity L x =
      lineMultiplicity Lz x + lineMultiplicity Lout x := by
    unfold lineMultiplicity
    have h := (L.filter (fun l => x ∈ l.1)).card_filter_add_card_filter_not
      (fun l => onPolynomial g l)
    simpa [Lz, Lout, Finset.filter_filter, and_assoc, and_left_comm, and_comm] using h.symm
  have hbadMult (x : E 3) (hx : x ∈ Sbad) :
      k - 2 ≤ lineMultiplicity Lout x := by
    rcases Finset.mem_filter.mp hx with ⟨hxS, ⟨hxzero, hLzlt⟩⟩
    have htotal := hmult x hxS
    rw [hsplit] at htotal
    omega
  have hTbound (l : Line 3) (hl : l ∈ Lout) :
      (S.filter (fun x => x ∈ l.1 ∧ evalR g x = 0)).card ≤ g.totalDegree := by
    let T := S.filter (fun x => x ∈ l.1 ∧ evalR g x = 0)
    by_contra h
    have hdegree : g.totalDegree < T.card := Nat.lt_of_not_ge h
    have hTmem : ∀ x ∈ T, x ∈ l.1 ∧ evalR g x = 0 := by
      intro x hx
      simpa [T] using (Finset.mem_filter.mp hx).2
    have hpoly := polynomial_line_zeros 3 g l T hTmem hdegree
    exact (Finset.mem_filter.mp hl).2 hpoly
  have hcountLower : Sbad.card * (k - 2) ≤ ∑ x ∈ Sbad, lineMultiplicity Lout x := by
    calc
      Sbad.card * (k - 2) = ∑ x ∈ Sbad, (k - 2) := by simp
      _ ≤ ∑ x ∈ Sbad, lineMultiplicity Lout x := by
        apply Finset.sum_le_sum
        intro x hx
        exact hbadMult x hx
  have hcountEq : (∑ x ∈ Sbad, lineMultiplicity Lout x) =
      ∑ l ∈ Lout, (Sbad.filter (fun x => x ∈ l.1)).card := by
    unfold lineMultiplicity
    simpa only [Finset.bipartiteAbove, Finset.bipartiteBelow] using
      (Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (s := Lout) (t := Sbad) (r := fun l x => x ∈ l.1)).symm
  have hcountUpper :
      (∑ l ∈ Lout, (Sbad.filter (fun x => x ∈ l.1)).card) ≤
        L.card * g.totalDegree := by
    calc
      _ ≤ ∑ l ∈ Lout, g.totalDegree := by
        apply Finset.sum_le_sum
        intro l hl
        have hsub : Sbad.filter (fun x => x ∈ l.1) ⊆
            S.filter (fun x => x ∈ l.1 ∧ evalR g x = 0) := by
          intro x hx
          rcases Finset.mem_filter.mp hx with ⟨hxSbad, hxl⟩
          rcases Finset.mem_filter.mp hxSbad with ⟨hxS, ⟨hxzero, _⟩⟩
          exact Finset.mem_filter.mpr ⟨hxS, hxl, hxzero⟩
        exact (Finset.card_le_card hsub).trans (hTbound l hl)
      _ = Lout.card * g.totalDegree := by simp
      _ ≤ L.card * g.totalDegree := by
        exact Nat.mul_le_mul_right _ (Finset.card_le_card (Finset.filter_subset _ _))
  dsimp [Lz, Lout, Sbad]
  calc
    _ ≤ ∑ x ∈ Sbad, lineMultiplicity Lout x := hcountLower
    _ = ∑ l ∈ Lout, (Sbad.filter (fun x => x ∈ l.1)).card := hcountEq
    _ ≤ L.card * g.totalDegree := hcountUpper
theorem aux608_ci_partition_3d_interface : ∃ P : ℝ, 0 < P ∧ 1 ≤ P ∧
    ∀ (S : Finset (E 3)) (r : ℕ), 1 ≤ r →
      ∃ (f : Poly 3) (cells : Finset (Set (E 3))),
        f ≠ 0 ∧ (f.totalDegree : ℝ) ≤ P * r ∧
        (cells.card : ℝ) ≤ P * (r : ℝ) ^ 3 ∧
        (∀ R ∈ cells, ((pointsIn S R).card : ℝ) ≤ P * S.card / (r : ℝ) ^ 3) ∧
        (∀ R ∈ cells, ∀ R' ∈ cells, R ≠ R' → Disjoint R R') ∧
        (⋃ R ∈ cells, R) = (zeroSet f)ᶜ ∧
        (∀ l : Line 3, ¬ onPolynomial f l →
          (cells.filter (fun R => (R ∩ (l.1 : Set (E 3))).Nonempty)).card ≤
            f.totalDegree + 1) := by
  obtain ⟨C, hCpos, hC⟩ := ci_partition
  let P := C + 1
  have hPpos : 0 < P := by dsimp [P]; linarith
  have hPge : 1 ≤ P := by dsimp [P]; linarith
  refine ⟨P, hPpos, hPge, ?_⟩
  intro S r hr
  obtain ⟨f, cells, hf, hdeg, hcard, hocc, hdisj, hunion, hcross⟩ := hC S r hr
  refine ⟨f, cells, hf, ?_, ?_, ?_, hdisj, hunion, hcross⟩
  · have hr0 : 0 ≤ (r : ℝ) := Nat.cast_nonneg _
    dsimp [P]
    nlinarith [hdeg]
  · have hr0 : 0 ≤ (r : ℝ) := Nat.cast_nonneg _
    dsimp [P]
    nlinarith [hcard]
  · intro R hR
    have h := hocc R hR
    have hratio : 0 ≤ (S.card : ℝ) / (r : ℝ) ^ 3 := by positivity
    have hCstep : C ≤ C + 1 := le_add_of_nonneg_right (by norm_num)
    dsimp [P]
    calc
      ((pointsIn S R).card : ℝ) ≤ C * S.card / (r : ℝ) ^ 3 := h.2
      _ = C * ((S.card : ℝ) / (r : ℝ) ^ 3) := by ring
      _ ≤ (C + 1) * ((S.card : ℝ) / (r : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_right hCstep hratio
      _ = (C + 1) * S.card / (r : ℝ) ^ 3 := by ring
set_option maxHeartbeats 500000 in
theorem aux608_no_large_partition_solution {L s k r theta K A : ℝ}
    (hL : 0 < L) (hs : 0 < s) (hk : 0 < k) (hk1 : 1 ≤ k) (hr : 0 < r)
    (htheta : 0 < theta) (hA : 0 < A) (hAone : 1 ≤ A)
    (hK : 0 ≤ K)
    (hpow : (L ^ ((3 : ℝ) / 2) / k ^ 2) ^ 2 = L ^ 3 / k ^ 4)
    (hQlow : theta * L ^ 2 / (s * k ^ 3) ≤ r)
    (hQhigh : r ≤ 2 * theta * L ^ 2 / (s * k ^ 3))
    (hLarge : A * (L ^ ((3 : ℝ) / 2) / k ^ 2 + L / k) < s)
    (hKtheta : K / theta ≤ 1 / 4)
    (hKA : 2 * K * theta / A ≤ 1 / 4)
    (hKA4 : 8 * K * theta ^ 3 / A ^ 4 ≤ 1 / 4)
    (hcell : s ≤ K * (L ^ 2 / (r * k ^ 3) + L * r / k + r ^ 3 / k)) : False := by
  let u : ℝ := L ^ ((3 : ℝ) / 2) / k ^ 2
  have hu : 0 < u := by dsimp [u]; positivity
  have huSmall : u < s / A := by
    dsimp [u]
    have hmain : A * (L ^ ((3 : ℝ) / 2) / k ^ 2) < s := by
      have hnonneg : 0 ≤ L / k := div_nonneg hL.le hk.le
      have hlinear : 0 ≤ A * (L / k) := mul_nonneg hA.le hnonneg
      linarith [hLarge]
    exact (lt_div_iff₀ hA).2 (by simpa [mul_comm] using hmain)
  have hqcross : theta * L ^ 2 ≤ r * s * k ^ 3 := by
    have h := (div_le_iff₀ (mul_pos hs (pow_pos hk 3))).mp hQlow
    nlinarith [h]
  have hterm1 : L ^ 2 / (r * k ^ 3) ≤ s / theta := by
    apply (div_le_div_iff₀ (mul_pos hr (pow_pos hk 3)) htheta).2
    nlinarith [hqcross]
  have hterm2a : L * r / k ≤ 2 * theta * L ^ 3 / (s * k ^ 4) := by
    apply (div_le_iff₀ hk).2
    calc
      L * r ≤ L * (2 * theta * L ^ 2 / (s * k ^ 3)) :=
        mul_le_mul_of_nonneg_left hQhigh hL.le
      _ = (2 * theta * L ^ 3 / (s * k ^ 4)) * k := by
        field_simp [ne_of_gt hs, ne_of_gt hk]
        <;> ring
  have hu2 : u ^ 2 ≤ s ^ 2 / A ^ 2 :=
    calc
      u ^ 2 ≤ (s / A) ^ 2 := pow_le_pow_left₀ hu.le huSmall.le 2
      _ = s ^ 2 / A ^ 2 := by ring
  have hterm2b : L ^ 3 / (s * k ^ 4) ≤ s / A ^ 2 := by
    have hrewrite : L ^ 3 / (s * k ^ 4) = u ^ 2 / s := by
      calc
        L ^ 3 / (s * k ^ 4) = (L ^ 3 / k ^ 4) / s := by
          field_simp [ne_of_gt hs, ne_of_gt hk]
          <;> ring
        _ = u ^ 2 / s := by rw [← hpow]
    rw [hrewrite]
    calc
      u ^ 2 / s ≤ (s ^ 2 / A ^ 2) / s := div_le_div_of_nonneg_right hu2 hs.le
      _ = s / A ^ 2 := by field_simp [ne_of_gt hs] <;> ring
  have hterm2 : L * r / k ≤ 2 * theta * s / A ^ 2 := by
    calc
      L * r / k ≤ 2 * theta * L ^ 3 / (s * k ^ 4) := hterm2a
      _ = 2 * theta * (L ^ 3 / (s * k ^ 4)) := by ring
      _ ≤ 2 * theta * (s / A ^ 2) :=
        mul_le_mul_of_nonneg_left hterm2b (by positivity : 0 ≤ 2 * theta)
      _ = 2 * theta * s / A ^ 2 := by ring
  have hterm3a : r ^ 3 / k ≤ (2 * theta * L ^ 2 / (s * k ^ 3)) ^ 3 / k := by
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hr.le hQhigh 3) hk.le
  have hu4 : u ^ 4 ≤ s ^ 4 / A ^ 4 := by
    calc
      u ^ 4 ≤ (s / A) ^ 4 := pow_le_pow_left₀ hu.le huSmall.le 4
      _ = s ^ 4 / A ^ 4 := by ring
  have hterm3b : (2 * theta * L ^ 2 / (s * k ^ 3)) ^ 3 / k =
      8 * theta ^ 3 * u ^ 4 / (s ^ 3 * k ^ 2) := by
    have hpow4 : u ^ 4 = L ^ 6 / k ^ 8 := by
      calc
        u ^ 4 = (u ^ 2) ^ 2 := by ring
        _ = (L ^ 3 / k ^ 4) ^ 2 := by rw [hpow]
        _ = L ^ 6 / k ^ 8 := by rw [div_pow]; ring
    rw [div_pow, hpow4]
    field_simp [ne_of_gt hs, ne_of_gt hk]
    <;> ring
  have hterm3c : u ^ 4 / (s ^ 3 * k ^ 2) ≤ s / A ^ 4 := by
    have hkSq : 1 ≤ k ^ 2 := by nlinarith [sq_nonneg (k - 1)]
    have hden : s ^ 3 ≤ s ^ 3 * k ^ 2 := by nlinarith [pow_pos hs 3, hkSq]
    calc
      u ^ 4 / (s ^ 3 * k ^ 2) ≤ u ^ 4 / s ^ 3 := by
        apply (div_le_div_iff₀ (by positivity) (by positivity)).2
        exact mul_le_mul_of_nonneg_left hden (by positivity)
      _ ≤ (s ^ 4 / A ^ 4) / s ^ 3 := div_le_div_of_nonneg_right hu4 (by positivity)
      _ = s / A ^ 4 := by field_simp [ne_of_gt hs] <;> ring
  have hterm3 : r ^ 3 / k ≤ 8 * theta ^ 3 * s / A ^ 4 := by
    calc
      r ^ 3 / k ≤ (2 * theta * L ^ 2 / (s * k ^ 3)) ^ 3 / k := hterm3a
      _ = 8 * theta ^ 3 * u ^ 4 / (s ^ 3 * k ^ 2) := hterm3b
      _ = (8 * theta ^ 3) * (u ^ 4 / (s ^ 3 * k ^ 2)) := by ring
      _ ≤ (8 * theta ^ 3) * (s / A ^ 4) :=
        mul_le_mul_of_nonneg_left hterm3c (by positivity : 0 ≤ 8 * theta ^ 3)
      _ = 8 * theta ^ 3 * s / A ^ 4 := by ring
  have hsum : s ≤ K * (s / theta + 2 * theta * s / A ^ 2 + 8 * theta ^ 3 * s / A ^ 4) := by
    calc
      s ≤ K * (L ^ 2 / (r * k ^ 3) + L * r / k + r ^ 3 / k) := hcell
      _ ≤ K * (s / theta + 2 * theta * s / A ^ 2 + 8 * theta ^ 3 * s / A ^ 4) := by
        gcongr
  have hfrac1 : K * (s / theta) ≤ s / 4 := by
    calc
      K * (s / theta) = (K / theta) * s := by ring
      _ ≤ (1 / 4) * s := mul_le_mul_of_nonneg_right hKtheta hs.le
      _ = s / 4 := by ring
  have hfrac2 : K * (2 * theta * s / A ^ 2) ≤ s / 4 := by
    have hInv : 1 / A ^ 2 ≤ 1 / A := by
      apply (div_le_div_iff₀ (by positivity) hA).2
      have hprod := mul_nonneg (le_of_lt hA) (sub_nonneg.mpr hAone)
      nlinarith [hprod]
    have hInvScaled : 2 * K * theta / A ^ 2 ≤ 2 * K * theta / A := by
      calc
        2 * K * theta / A ^ 2 = (2 * K * theta) * (1 / A ^ 2) := by ring
        _ ≤ (2 * K * theta) * (1 / A) :=
          mul_le_mul_of_nonneg_left hInv (by positivity : 0 ≤ 2 * K * theta)
        _ = 2 * K * theta / A := by ring
    calc
      K * (2 * theta * s / A ^ 2) = (2 * K * theta / A ^ 2) * s := by ring
      _ ≤ (2 * K * theta / A) * s :=
        mul_le_mul_of_nonneg_right hInvScaled hs.le
      _ ≤ (1 / 4) * s := mul_le_mul_of_nonneg_right hKA hs.le
      _ = s / 4 := by ring
  have hfrac3 : K * (8 * theta ^ 3 * s / A ^ 4) ≤ s / 4 := by
    calc
      K * (8 * theta ^ 3 * s / A ^ 4) = (8 * K * theta ^ 3 / A ^ 4) * s := by ring
      _ ≤ (1 / 4) * s := mul_le_mul_of_nonneg_right hKA4 hs.le
      _ = s / 4 := by ring
  have hcontra : s ≤ 3 * s / 4 := by
    calc
      s ≤ K * (s / theta) + K * (2 * theta * s / A ^ 2) +
          K * (8 * theta ^ 3 * s / A ^ 4) := by
        calc
          s ≤ K * (s / theta + 2 * theta * s / A ^ 2 + 8 * theta ^ 3 * s / A ^ 4) := hsum
          _ = _ := by ring
      _ ≤ s / 4 + s / 4 + s / 4 := add_le_add (add_le_add hfrac1 hfrac2) hfrac3
      _ = 3 * s / 4 := by ring
  linarith
theorem ci_st_rich_projective : ∃ C : ℝ, 0 < C ∧
    ∀ (d : ℕ) (X : Finset (PFlat ℝ (d + 1) 1))
      (L : Finset (PFlat ℝ (d + 1) 2)) (k : ℕ), 2 ≤ k →
      FiniteCardBound {x : PFlat ℝ (d + 1) 1 | k ≤ (L.filter (fun l => x.1 ≤ l.1)).card}
        (C * ((L.card : ℝ) ^ 2 / (k : ℝ) ^ 3 + (L.card : ℝ) / k)) ∧
      FiniteCardBound {l : PFlat ℝ (d + 1) 2 | k ≤ (X.filter (fun x => x.1 ≤ l.1)).card}
        (C * ((X.card : ℝ) ^ 2 / (k : ℝ) ^ 3 + (X.card : ℝ) / k)) := by
  classical
  obtain ⟨C₀, hC₀pos, hC₀⟩ := ci_st_projective
  refine ⟨72 * C₀ ^ 3 + 4 * C₀ + 1, by positivity, ?_⟩
  intro d X L k hk
  constructor
  · obtain ⟨T, hcover, hTcard⟩ := aux608_projective_rich_points_pair_cover L k hk
    let Rset : Set (PFlat ℝ (d + 1) 1) :=
      {x | k ≤ (L.filter (fun l => x.1 ≤ l.1)).card}
    have hR : Rset.Finite := (Finset.finite_toSet T).subset hcover
    let R := hR.toFinset
    have hRcard : Rset.ncard = R.card := by
      simpa [R] using Set.ncard_eq_toFinset_card Rset hR
    have hRsub : R ⊆ T := by
      intro x hx
      exact hcover (hR.mem_toFinset.mp hx)
    have hRpair : R.card ≤ L.card ^ 2 := (Finset.card_le_card hRsub).trans hTcard
    have hLowerNat : R.card * k ≤ projectiveIncidences d R L := by
      change R.card * k ≤ ∑ x ∈ R, (L.filter (fun l => x.1 ≤ l.1)).card
      calc
        R.card * k = ∑ x ∈ R, k := by simp
        _ ≤ ∑ x ∈ R, (L.filter (fun l => x.1 ≤ l.1)).card := by
          apply Finset.sum_le_sum
          intro x hx
          have hxR := hR.mem_toFinset.mp hx
          simpa [Rset] using hxR
    have hLower : (R.card : ℝ) * (k : ℝ) ≤
        (projectiveIncidences d R L : ℝ) := by exact_mod_cast hLowerNat
    have hpair : (R.card : ℝ) ≤ (L.card : ℝ) ^ 2 := by exact_mod_cast hRpair
    have hIncRaw := hLower.trans (hC₀ d R L)
    have hInc : (k : ℝ) * (R.card : ℝ) ≤ C₀ *
        ((R.card : ℝ) ^ ((2 : ℝ) / 3) * (L.card : ℝ) ^ ((2 : ℝ) / 3) +
          R.card + L.card) := by
      simpa [mul_comm] using hIncRaw
    have hnum := aux608_rich_real_bound (s := (R.card : ℝ)) (n := (L.card : ℝ))
      (k := (k : ℝ)) (C := C₀) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (by exact_mod_cast hk) hC₀pos hpair hInc
    refine ⟨hR, ?_⟩
    rw [hRcard]
    exact hnum
  · obtain ⟨T, hcover, hTcard⟩ := aux608_projective_rich_lines_pair_cover X k hk
    let Rset : Set (PFlat ℝ (d + 1) 2) :=
      {l | k ≤ (X.filter (fun x => x.1 ≤ l.1)).card}
    have hR : Rset.Finite := (Finset.finite_toSet T).subset hcover
    let R := hR.toFinset
    have hRcard : Rset.ncard = R.card := by
      simpa [R] using Set.ncard_eq_toFinset_card Rset hR
    have hRsub : R ⊆ T := by
      intro l hl
      exact hcover (hR.mem_toFinset.mp hl)
    have hRpair : R.card ≤ X.card ^ 2 := (Finset.card_le_card hRsub).trans hTcard
    have hcount : (∑ l ∈ R, (X.filter (fun x => x.1 ≤ l.1)).card) =
        projectiveIncidences d X R := by
      unfold projectiveIncidences
      simpa only [Finset.bipartiteAbove, Finset.bipartiteBelow] using
        (Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
          (s := R) (t := X) (r := fun l x => x.1 ≤ l.1))
    have hLowerNat : R.card * k ≤ projectiveIncidences d X R := by
      rw [← hcount]
      calc
        R.card * k = ∑ l ∈ R, k := by simp
        _ ≤ ∑ l ∈ R, (X.filter (fun x => x.1 ≤ l.1)).card := by
          apply Finset.sum_le_sum
          intro l hl
          have hlR := hR.mem_toFinset.mp hl
          simpa [Rset] using hlR
    have hLower : (R.card : ℝ) * (k : ℝ) ≤
        (projectiveIncidences d X R : ℝ) := by exact_mod_cast hLowerNat
    have hpair : (R.card : ℝ) ≤ (X.card : ℝ) ^ 2 := by exact_mod_cast hRpair
    have hIncRaw := hLower.trans (hC₀ d X R)
    have hInc : (k : ℝ) * (R.card : ℝ) ≤ C₀ *
        ((R.card : ℝ) ^ ((2 : ℝ) / 3) * (X.card : ℝ) ^ ((2 : ℝ) / 3) +
          R.card + X.card) := by
      simpa [mul_comm, add_comm, add_left_comm, add_assoc] using hIncRaw
    have hnum := aux608_rich_real_bound (s := (R.card : ℝ)) (n := (X.card : ℝ))
      (k := (k : ℝ)) (C := C₀) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (by exact_mod_cast hk) hC₀pos hpair hInc
    refine ⟨hR, ?_⟩
    rw [hRcard]
    exact hnum
set_option maxHeartbeats 50000000 in
theorem rich_lines_uniform : ∃ C : ℝ, 0 < C ∧
    ∀ (L : Finset (Line 3)) (S : Finset (E 3)) (B : ℝ) (k : ℕ),
      L.Nonempty → 0 ≤ B → planeCap L B → 3 ≤ k →
      (∀ x ∈ S, k ≤ lineMultiplicity L x ∧ lineMultiplicity L x ≤ 2 * k) →
      (L.card : ℝ) / 100 ≤
        ((L.filter (fun l => (S.card : ℝ) * k / (100 * (L.card : ℝ)) ≤
          (pointsOn S l).card)).card : ℝ) →
      (S.card : ℝ) ≤ C *
        ((L.card : ℝ) ^ ((3 : ℝ) / 2) / (k : ℝ) ^ 2 +
          (L.card : ℝ) * B / (k : ℝ) ^ 3 + (L.card : ℝ) / k) := by
  classical
  obtain ⟨Cr, hCrpos, hCr⟩ := ci_st_rich
  obtain ⟨P, hPpos, hPge, hPartition⟩ := aux608_ci_partition_3d_interface
  let eps : ℝ := 1 / 1000000
  let cH : ℝ := eps / (2 * P)
  let Ccross : ℝ := 2 * P / cH + 1
  let K : ℝ := (2 * P * Cr / eps) * (2 * Ccross ^ 2 + Ccross + 3)
  let theta : ℝ := 4 * K + 4 * Cr + 1
  let ACr : ℝ := 2 * Cr + 1
  let Atheta : ℝ := 2 * theta / 3 + 1
  let AK : ℝ := 8 * K * theta + 1
  let AK4 : ℝ := 32 * K * theta ^ 3 + 1
  let Ares : ℝ := 6 * P * theta / eps + 1
  let A : ℝ := max ACr (max Atheta (max AK (max AK4 Ares)))
  let Cout : ℝ := 800 * P * theta + 1
  let Cfinal : ℝ := A + Cout + 1
  have heps : 0 < eps := by norm_num [eps]
  have hCfinal : 0 < Cfinal := by positivity
  refine ⟨Cfinal, hCfinal, ?_⟩
  intro L S B k hL hB hplane hk hmult huniform
  let s : ℝ := S.card
  let lcnt : ℝ := L.card
  let kr : ℝ := k
  let target : ℝ := lcnt ^ ((3 : ℝ) / 2) / kr ^ 2 + lcnt / kr
  let targetFinal : ℝ := lcnt ^ ((3 : ℝ) / 2) / kr ^ 2 +
    lcnt * B / kr ^ 3 + lcnt / kr
  have hsnonneg : 0 ≤ s := by positivity
  have hLpos : 0 < lcnt := by
    dsimp [lcnt]
    exact_mod_cast hL.card_pos
  have hkpos : 0 < kr := by
    dsimp [kr]
    exact_mod_cast (show 0 < k by omega)
  have htargetNonneg : 0 ≤ target := by positivity
  by_cases hsmall : s ≤ A * target
  · have hCoutnonneg : 0 ≤ Cout := by dsimp [Cout]; positivity
    have hAgeC : A ≤ Cfinal := by dsimp [Cfinal]; linarith only [hCoutnonneg]
    have htargetLe : target ≤ targetFinal := by
      dsimp [target, targetFinal]
      have hmid : 0 ≤ lcnt * B / kr ^ 3 :=
        div_nonneg (mul_nonneg hLpos.le hB) (by positivity)
      linarith only [hmid]
    have hmulC := mul_le_mul_of_nonneg_right hAgeC htargetNonneg
    have hmulTarget := mul_le_mul_of_nonneg_left htargetLe hCfinal.le
    change (S.card : ℝ) ≤ Cfinal *
      ((L.card : ℝ) ^ ((3 : ℝ) / 2) / (k : ℝ) ^ 2 +
        (L.card : ℝ) * B / (k : ℝ) ^ 3 + (L.card : ℝ) / k)
    exact hsmall.trans (hmulC.trans hmulTarget)
  · have hLarge : A * target < s := lt_of_not_ge hsmall
    have hSsubset : (S : Set (E 3)) ⊆ richPoints L k := by
      intro x hx
      simpa [richPoints] using (hmult x hx).1
    have hRbound := (hCr 3 S L k (by omega)).1
    have hN := Set.ncard_le_ncard hSsubset hRbound.1
    rw [Set.ncard_coe_finset] at hN
    have hSbound : s ≤ Cr * (lcnt ^ 2 / kr ^ 3 + lcnt / kr) := by
      have hNreal : (S.card : ℝ) ≤ (richPoints L k).ncard := by exact_mod_cast hN
      simpa [s, lcnt, kr] using hNreal.trans hRbound.2
    have hApos : 0 < A := by
      dsimp [A]
      positivity
    have hKpos : 0 < K := by dsimp [K, Ccross, cH]; positivity
    have hACr : 2 * Cr ≤ A := by
      have hfirst : 2 * Cr ≤ ACr := le_add_of_nonneg_right zero_le_one
      exact hfirst.trans (le_max_left _ _)
    have hlinLower : lcnt / kr ≤ target := by
      dsimp [target]
      exact le_add_of_nonneg_left (by positivity)
    have hAline : A * (lcnt / kr) ≤ A * target :=
      mul_le_mul_of_nonneg_left hlinLower hApos.le
    have hlin : lcnt / kr ≤ s / A := by
      apply (le_div_iff₀ hApos).2
      rw [mul_comm]; exact (hAline.trans_lt hLarge).le
    have hCrLine : Cr * (lcnt / kr) ≤ s / 2 := by
      have hratio : Cr / A ≤ 1 / 2 := by
        apply (div_le_iff₀ hApos).2
        linarith only [hACr]
      calc
        Cr * (lcnt / kr) ≤ Cr * (s / A) := mul_le_mul_of_nonneg_left hlin hCrpos.le
        _ = (Cr / A) * s := by ring
        _ ≤ (1 / 2) * s := mul_le_mul_of_nonneg_right hratio hsnonneg
        _ = s / 2 := by ring
    have hSbound' : s ≤ Cr * lcnt ^ 2 / kr ^ 3 + Cr * (lcnt / kr) := by
      calc
        s ≤ Cr * (lcnt ^ 2 / kr ^ 3 + lcnt / kr) := hSbound
        _ = Cr * lcnt ^ 2 / kr ^ 3 + Cr * (lcnt / kr) := by ring
    have hcrude : s ≤ 2 * Cr * lcnt ^ 2 / kr ^ 3 := by
      rw [show 2 * Cr * lcnt ^ 2 / kr ^ 3 = Cr * lcnt ^ 2 / kr ^ 3 * 2 by ring]
      linarith only [hSbound', hCrLine]
    have hACrude : 2 * Cr ≤ A := hACr
    let Q : ℝ := theta * lcnt ^ 2 / (s * kr ^ 3)
    have hspos : 0 < s := by
      by_contra h
      have hs0 : s = 0 := le_antisymm (le_of_not_gt h) hsnonneg
      rw [hs0] at hLarge
      have hAnontarget : 0 ≤ A * target := mul_nonneg hApos.le htargetNonneg
      exact (not_lt_of_ge hAnontarget) hLarge
    have hQpos : 0 < Q := by positivity
    have hdenBound : s * kr ^ 3 ≤ 2 * Cr * lcnt ^ 2 := by
      have hmul := (le_div_iff₀ (pow_pos hkpos 3)).mp hcrude
      field_simp [ne_of_gt hkpos] at hmul
      exact hmul
    have hthetaCr : 2 * Cr ≤ theta := by
      change 2 * Cr ≤ 4 * K + 4 * Cr + 1
      linarith only [hKpos, hCrpos]
    have hQge : 1 ≤ Q := by
      apply (le_div_iff₀ (mul_pos hspos (pow_pos hkpos 3))).2
      have hthetaNum := mul_le_mul_of_nonneg_right hthetaCr (sq_nonneg lcnt)
      simpa only [one_mul] using hdenBound.trans hthetaNum
    let r : ℕ := ⌈Q⌉₊
    have hQr : Q ≤ (r : ℝ) := by dsimp [r]; exact Nat.le_ceil _
    have hRlt : (r : ℝ) < Q + 1 := by
      dsimp [r]
      exact Nat.ceil_lt_add_one hQpos.le
    have hRupper : (r : ℝ) ≤ 2 * Q := by linarith only [hRlt, hQge]
    have hr1 : 1 ≤ r := by exact_mod_cast hQge.trans hQr
    have hrpos : 0 < (r : ℝ) := by positivity
    obtain ⟨f, cells, hf, hdeg, hcells, hocc, hdisj, hunion, hcross⟩ :=
      hPartition S r hr1
    have hdegreeP : (f.totalDegree : ℝ) ≤ P * (r : ℝ) := hdeg
    have hcellCount : (cells.card : ℝ) ≤ P * (r : ℝ) ^ 3 := hcells
    have hcellOccupancy (R : Set (E 3)) (hR : R ∈ cells) :
        ((pointsIn S R).card : ℝ) ≤ P * s / (r : ℝ) ^ 3 := by
      simpa [s] using hocc R hR
    have hOutside :
        ((S.filter (fun x => x ∉ zeroSet f)).card : ℝ) ≤ eps * s := by
      by_contra hnot
      have hOutLarge : eps * s < (S.filter (fun x => x ∉ zeroSet f)).card := lt_of_not_ge hnot
      have hSumNat := aux608_partition_cells_cover_sample S f cells hdisj hunion
      have hSum : ((S.filter (fun x => x ∉ zeroSet f)).card : ℝ) ≤
          ∑ R ∈ cells, ((pointsIn S R).card : ℝ) := by exact_mod_cast hSumNat
      have hTotal : eps * s < ∑ R ∈ cells, ((pointsIn S R).card : ℝ) := hOutLarge.trans_le hSum
      let tau : ℝ := eps * s / (2 * P * (r : ℝ) ^ 3)
      let H : Finset (Set (E 3)) := cells.filter (fun R => tau ≤ (pointsIn S R).card)
      have htauPos : 0 < tau := by dsimp [tau]; positivity
      have hsplit : (∑ R ∈ cells, ((pointsIn S R).card : ℝ)) =
          (∑ R ∈ H, ((pointsIn S R).card : ℝ)) +
            ∑ R ∈ cells.filter (fun R => ¬ tau ≤ (pointsIn S R).card),
              ((pointsIn S R).card : ℝ) := by
        symm
        simpa [H] using
          (Finset.sum_filter_add_sum_filter_not cells
            (fun R => tau ≤ (pointsIn S R).card)
            (fun R => ((pointsIn S R).card : ℝ)))
      have hLight :
          (∑ R ∈ cells.filter (fun R => ¬ tau ≤ (pointsIn S R).card),
            ((pointsIn S R).card : ℝ)) ≤ eps * s / 2 := by
        calc
          _ ≤ ∑ R ∈ cells.filter (fun R => ¬ tau ≤ (pointsIn S R).card), tau := by
            apply Finset.sum_le_sum
            intro R hR
            exact le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hR).2)
          _ = ((cells.filter (fun R => ¬ tau ≤ (pointsIn S R).card)).card : ℝ) * tau := by simp
          _ ≤ (cells.card : ℝ) * tau := by
            have hfilterCard :
                (cells.filter (fun R => ¬ tau ≤ (pointsIn S R).card)).card ≤ cells.card :=
              Finset.card_le_card (Finset.filter_subset _ _)
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hfilterCard) htauPos.le
          _ ≤ P * (r : ℝ) ^ 3 * tau :=
            mul_le_mul_of_nonneg_right hcellCount htauPos.le
          _ = eps * s / 2 := by
            dsimp [tau]
            field_simp [ne_of_gt hPpos, ne_of_gt hspos]
            <;> ring
      have hHeavyLower : eps * s / 2 < ∑ R ∈ H, ((pointsIn S R).card : ℝ) := by
        rw [hsplit] at hTotal
        have hsumBound :
            (∑ R ∈ H, ((pointsIn S R).card : ℝ)) +
                ∑ R ∈ cells.filter (fun R => ¬ tau ≤ (pointsIn S R).card),
                  ((pointsIn S R).card : ℝ) ≤
              (∑ R ∈ H, ((pointsIn S R).card : ℝ)) + eps * s / 2 :=
          (add_le_add) le_rfl hLight
        have hstrict := hTotal.trans_le hsumBound
        linarith only [hstrict]
      have hHeavyUpper :
          (∑ R ∈ H, ((pointsIn S R).card : ℝ)) ≤
            (H.card : ℝ) * (P * s / (r : ℝ) ^ 3) := by
        calc
          _ ≤ ∑ R ∈ H, P * s / (r : ℝ) ^ 3 := by
            apply Finset.sum_le_sum
            intro R hR
            exact hcellOccupancy R (Finset.mem_filter.mp hR).1
          _ = (H.card : ℝ) * (P * s / (r : ℝ) ^ 3) := by simp
      have hdenPos : 0 < P * s / (r : ℝ) ^ 3 := by positivity
      have hHLower : cH * (r : ℝ) ^ 3 < (H.card : ℝ) := by
        have hratio := (div_lt_iff₀ hdenPos).2 (hHeavyLower.trans_le hHeavyUpper)
        have hEq : (eps * s / 2) / (P * s / (r : ℝ) ^ 3) = cH * (r : ℝ) ^ 3 := by
          dsimp [cH, tau]
          field_simp [ne_of_gt hspos, ne_of_gt hPpos, ne_of_gt hrpos, ne_of_gt heps]
          <;> ring
        rw [hEq] at hratio
        exact hratio
      have hHpos : 0 < (H.card : ℝ) := by
        have hcHpos : 0 < cH := by dsimp [cH]; positivity
        exact lt_trans (mul_pos hcHpos (pow_pos hrpos 3)) hHLower
      have hHnonempty : H.Nonempty := by
        exact Finset.card_pos.mp (Nat.cast_pos.mp hHpos)
      let q (R : Set (E 3)) :=
        (L.filter (fun l => (R ∩ (l.1 : Set (E 3))).Nonempty)).card
      have hCrossCount : (∑ R ∈ H, q R) =
          ∑ l ∈ L, (H.filter (fun R => (R ∩ (l.1 : Set (E 3))).Nonempty)).card := by
        simpa only [Finset.bipartiteAbove, Finset.bipartiteBelow] using
          (Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
            (s := H) (t := L)
            (r := fun R l => (R ∩ (l.1 : Set (E 3))).Nonempty))
      have hlineCrossBound (l : Line 3) :
          ((H.filter (fun R => (R ∩ (l.1 : Set (E 3))).Nonempty)).card : ℝ) ≤
            (f.totalDegree : ℝ) + 1 := by
        by_cases hcont : onPolynomial f l
        · have hEmpty : H.filter (fun R => (R ∩ (l.1 : Set (E 3))).Nonempty) = ∅ := by
            ext R
            constructor
            · intro hmem
              rcases Finset.mem_filter.mp hmem with ⟨hRH, hcrossR⟩
              rcases hcrossR with ⟨x, hx⟩
              have hxUnion : x ∈ ⋃ R ∈ cells, R := by
                simp only [Set.mem_iUnion]
                exact ⟨R, (Finset.mem_filter.mp hRH).1, hx.1⟩
              have hxComp : x ∈ (zeroSet f)ᶜ := by rw [← hunion]; exact hxUnion
              have hxEvalNe : evalR f x ≠ 0 := by simpa [zeroSet] using hxComp
              exact False.elim (hxEvalNe (hcont x hx.2))
            · intro hfalse
              simp at hfalse
          rw [hEmpty]
          simpa using (show (0 : ℝ) ≤ (f.totalDegree : ℝ) + 1 by positivity)
        · have hsubset :
              H.filter (fun R => (R ∩ (l.1 : Set (E 3))).Nonempty) ⊆
                cells.filter (fun R => (R ∩ (l.1 : Set (E 3))).Nonempty) := by
            intro R hR
            rcases Finset.mem_filter.mp hR with ⟨hRH, hcrossR⟩
            exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hRH).1, hcrossR⟩
          have hnat :
              (H.filter (fun R => (R ∩ (l.1 : Set (E 3))).Nonempty)).card ≤ f.totalDegree + 1 := by
            calc
              _ ≤ (cells.filter (fun R => (R ∩ (l.1 : Set (E 3))).Nonempty)).card :=
                Finset.card_le_card hsubset
              _ ≤ f.totalDegree + 1 := hcross l hcont
          exact_mod_cast hnat
      have hcrossSum :
          (∑ l ∈ L, ((H.filter (fun R => (R ∩ (l.1 : Set (E 3))).Nonempty)).card : ℝ)) ≤
            2 * P * lcnt * (r : ℝ) := by
        calc
          _ ≤ ∑ l ∈ L, ((f.totalDegree : ℝ) + 1) := by
            apply Finset.sum_le_sum
            intro l hl
            exact hlineCrossBound l
          _ = lcnt * ((f.totalDegree : ℝ) + 1) := by simp [lcnt] <;> ring
          _ ≤ lcnt * (P * (r : ℝ) + 1) := by
            apply mul_le_mul_of_nonneg_left _ hLpos.le
            exact add_le_add hdegreeP le_rfl
          _ ≤ 2 * P * lcnt * (r : ℝ) := by
            have hrCast : 1 ≤ (r : ℝ) := by exact_mod_cast hr1
            have hPr : 1 ≤ P * (r : ℝ) := by nlinarith only [hPge, hrCast]
            calc
              lcnt * (P * (r : ℝ) + 1) ≤ lcnt * (2 * P * (r : ℝ)) :=
                mul_le_mul_of_nonneg_left (by nlinarith only [hPr]) hLpos.le
              _ = 2 * P * lcnt * (r : ℝ) := by ring
      have hqSum : (∑ R ∈ H, (q R : ℝ)) ≤ 2 * P * lcnt * (r : ℝ) := by
        have hCountReal : (∑ R ∈ H, (q R : ℝ)) =
            ∑ l ∈ L, ((H.filter (fun R => (R ∩ (l.1 : Set (E 3))).Nonempty)).card : ℝ) := by
          exact_mod_cast hCrossCount
        rw [hCountReal]
        exact hcrossSum
      obtain ⟨R, hR, hqAverage⟩ := aux608_exists_le_real_average_plus_one
        H q hHnonempty (2 * P * lcnt * (r : ℝ)) hqSum
      have hcHpos : 0 < cH := by dsimp [cH]; positivity
      have hAvg : (2 * P * lcnt * (r : ℝ)) / (H.card : ℝ) ≤
          (2 * P / cH) * (lcnt / (r : ℝ) ^ 2) := by
        have hdenCmp : cH * (r : ℝ) ^ 3 ≤ (H.card : ℝ) := hHLower.le
        have hAvg1 : (2 * P * lcnt * (r : ℝ)) / (H.card : ℝ) ≤
            (2 * P * lcnt * (r : ℝ)) / (cH * (r : ℝ) ^ 3) := by
          apply (div_le_div_iff₀ hHpos (mul_pos hcHpos (pow_pos hrpos 3))).2
          exact mul_le_mul_of_nonneg_left hdenCmp (by positivity)
        have hAvg2 : (2 * P * lcnt * (r : ℝ)) / (cH * (r : ℝ) ^ 3) =
            (2 * P / cH) * (lcnt / (r : ℝ) ^ 2) := by
          field_simp [ne_of_gt hcHpos, ne_of_gt hrpos]
          <;> ring
        exact hAvg1.trans_eq hAvg2
      have hCcrossCoeff : 2 * P / cH ≤ Ccross := le_add_of_nonneg_right zero_le_one
      have hLoverrNonneg : 0 ≤ lcnt / (r : ℝ) ^ 2 := by positivity
      have hscaledCoeff := mul_le_mul_of_nonneg_right hCcrossCoeff hLoverrNonneg
      have hqBound : (q R : ℝ) ≤ Ccross * (lcnt / (r : ℝ) ^ 2) + 1 := by
        calc
          (q R : ℝ) ≤ (2 * P * lcnt * (r : ℝ)) / (H.card : ℝ) + 1 := hqAverage
          _ ≤ (2 * P / cH) * (lcnt / (r : ℝ) ^ 2) + 1 := add_le_add hAvg le_rfl
          _ ≤ Ccross * (lcnt / (r : ℝ) ^ 2) + 1 := add_le_add hscaledCoeff le_rfl
      let Lc : Finset (Line 3) :=
        L.filter (fun l => (R ∩ (l.1 : Set (E 3))).Nonempty)
      let Xc : Finset (E 3) := pointsIn S R
      have hcellMult : ∀ x ∈ Xc, k ≤ lineMultiplicity Lc x := by
        intro x hx
        change x ∈ S.filter (fun x => x ∈ R) at hx
        rcases Finset.mem_filter.mp hx with ⟨hxS, hxR⟩
        have hbase := (hmult x hxS).1
        have hsubset : L.filter (fun l => x ∈ l.1) ⊆ Lc.filter (fun l => x ∈ l.1) := by
          intro l hl
          rcases Finset.mem_filter.mp hl with ⟨hlL, hxl⟩
          have hmemLc : l ∈ Lc := by
            dsimp [Lc]
            exact Finset.mem_filter.mpr ⟨hlL, ⟨x, ⟨hxR, hxl⟩⟩⟩
          exact Finset.mem_filter.mpr ⟨hmemLc, hxl⟩
        have hcard : lineMultiplicity L x ≤ lineMultiplicity Lc x := by
          change (L.filter (fun l => x ∈ l.1)).card ≤
            (Lc.filter (fun l => x ∈ l.1)).card
          exact Finset.card_le_card hsubset
        exact hbase.trans hcard
      have hcellIncidenceBound := (hCr 3 Xc Lc k (by omega)).1
      have hcellRichSubset : (Xc : Set (E 3)) ⊆ richPoints Lc k := by
        intro x hx
        simpa [richPoints] using hcellMult x hx
      have hcellCardNat := Set.ncard_le_ncard hcellRichSubset hcellIncidenceBound.1
      rw [Set.ncard_coe_finset] at hcellCardNat
      have hcellCardReal : (Xc.card : ℝ) ≤ (richPoints Lc k).ncard := by
        exact_mod_cast hcellCardNat
      have hcellRichBound : (Xc.card : ℝ) ≤
          Cr * ((Lc.card : ℝ) ^ 2 / (k : ℝ) ^ 3 + (Lc.card : ℝ) / k) :=
        hcellCardReal.trans hcellIncidenceBound.2
      let m : ℝ := Lc.card
      let n : ℝ := Xc.card
      have hnLower : eps * s / (2 * P * (r : ℝ) ^ 3) ≤ n := by
        have h := (Finset.mem_filter.mp hR).2
        simpa [n] using h
      have hmUpper : m ≤ Ccross * (lcnt / (r : ℝ) ^ 2) + 1 := by
        simpa [m, Lc, q] using hqBound
      let a : ℝ := Ccross * (lcnt / (r : ℝ) ^ 2)
      have ha : 0 ≤ a := by dsimp [a]; positivity
      have hmnonneg : 0 ≤ m := by
        change (0 : ℝ) ≤ (Lc.card : ℝ)
        exact_mod_cast (Nat.zero_le Lc.card)
      have hmSq : m ^ 2 ≤ 2 * Ccross ^ 2 * lcnt ^ 2 / (r : ℝ) ^ 4 + 2 := by
        have hmA : m ≤ a + 1 := by simpa [a] using hmUpper
        have hmSq' : m ^ 2 ≤ (a + 1) ^ 2 :=
          (sq_le_sq₀ hmnonneg (by positivity)).2 hmA
        have hAIdentity : a ^ 2 = Ccross ^ 2 * lcnt ^ 2 / (r : ℝ) ^ 4 := by
          dsimp [a]
          ring
        have hquad : (a + 1) ^ 2 ≤ 2 * a ^ 2 + 2 := by
          calc
            (a + 1) ^ 2 = 2 * a ^ 2 + 2 - (a - 1) ^ 2 := by ring
            _ ≤ 2 * a ^ 2 + 2 := sub_le_self _ (sq_nonneg (a - 1))
        calc
          m ^ 2 ≤ (a + 1) ^ 2 := hmSq'
          _ ≤ 2 * a ^ 2 + 2 := hquad
          _ = 2 * Ccross ^ 2 * lcnt ^ 2 / (r : ℝ) ^ 4 + 2 := by
            calc
              2 * a ^ 2 + 2 = 2 * (Ccross ^ 2 * lcnt ^ 2 / (r : ℝ) ^ 4) + 2 :=
                congrArg (fun z : ℝ => 2 * z + 2) hAIdentity
              _ = 2 * Ccross ^ 2 * lcnt ^ 2 / (r : ℝ) ^ 4 + 2 := by ring
      have hmDiv : m / kr ≤ Ccross * lcnt / ((r : ℝ) ^ 2 * kr) + 1 / kr := by
        have hmDiv' := div_le_div_of_nonneg_right hmUpper hkpos.le
        calc
          m / kr ≤ (Ccross * (lcnt / (r : ℝ) ^ 2) + 1) / kr := hmDiv'
          _ = Ccross * lcnt / ((r : ℝ) ^ 2 * kr) + 1 / kr := by
            field_simp [ne_of_gt hkpos, ne_of_gt hrpos]
            <;> ring
      have hkNatOne : 1 ≤ k := by omega
      have hkrone : 1 ≤ kr := by
        dsimp [kr]
        exact_mod_cast hkNatOne
      have hkrCube : kr ≤ kr ^ 3 := by
        calc
          kr = kr * 1 := by ring
          _ ≤ kr * kr ^ 2 := mul_le_mul_of_nonneg_left (one_le_pow₀ hkrone) hkpos.le
          _ = kr ^ 3 := by ring
      have hInvCube : 1 / kr ^ 3 ≤ 1 / kr := by
        apply (div_le_div_iff₀ (pow_pos hkpos 3) hkpos).2
        simpa only [one_mul] using hkrCube
      have hTwoInvCube : 2 / kr ^ 3 ≤ 2 / kr := by
        calc
          2 / kr ^ 3 = 2 * (1 / kr ^ 3) := by ring
          _ ≤ 2 * (1 / kr) := mul_le_mul_of_nonneg_left hInvCube (by norm_num)
          _ = 2 / kr := by ring
      have hsmallTerms : 2 / kr ^ 3 + 1 / kr ≤ 3 / kr := by
        calc
          2 / kr ^ 3 + 1 / kr ≤ 2 / kr + 1 / kr := add_le_add hTwoInvCube le_rfl
          _ = 3 / kr := by ring
      have hcellSumBound : m ^ 2 / kr ^ 3 + m / kr ≤
          2 * Ccross ^ 2 * lcnt ^ 2 / ((r : ℝ) ^ 4 * kr ^ 3) +
            Ccross * lcnt / ((r : ℝ) ^ 2 * kr) + 3 / kr := by
        calc
          _ ≤ (2 * Ccross ^ 2 * lcnt ^ 2 / (r : ℝ) ^ 4 + 2) / kr ^ 3 +
                (Ccross * lcnt / ((r : ℝ) ^ 2 * kr) + 1 / kr) := by
              have hsqDiv : m ^ 2 / kr ^ 3 ≤
                  (2 * Ccross ^ 2 * lcnt ^ 2 / (r : ℝ) ^ 4 + 2) / kr ^ 3 :=
                div_le_div_of_nonneg_right hmSq (show 0 ≤ kr ^ 3 by positivity)
              exact add_le_add hsqDiv hmDiv
          _ = 2 * Ccross ^ 2 * lcnt ^ 2 / ((r : ℝ) ^ 4 * kr ^ 3) +
                Ccross * lcnt / ((r : ℝ) ^ 2 * kr) + (2 / kr ^ 3 + 1 / kr) := by
              field_simp [ne_of_gt hkpos, ne_of_gt hrpos]
              <;> ring
          _ ≤ 2 * Ccross ^ 2 * lcnt ^ 2 / ((r : ℝ) ^ 4 * kr ^ 3) +
                Ccross * lcnt / ((r : ℝ) ^ 2 * kr) + 3 / kr := by
              exact add_le_add le_rfl hsmallTerms
      have hcellRichBound' : n ≤ Cr * (m ^ 2 / kr ^ 3 + m / kr) := by
        simpa only [n, m, kr] using hcellRichBound
      have hcellRichBound'' : n ≤ Cr *
          (2 * Ccross ^ 2 * lcnt ^ 2 / ((r : ℝ) ^ 4 * kr ^ 3) +
            Ccross * lcnt / ((r : ℝ) ^ 2 * kr) + 3 / kr) := by
        calc
          n ≤ Cr * (m ^ 2 / kr ^ 3 + m / kr) := hcellRichBound'
          _ ≤ Cr * (2 * Ccross ^ 2 * lcnt ^ 2 / ((r : ℝ) ^ 4 * kr ^ 3) +
                Ccross * lcnt / ((r : ℝ) ^ 2 * kr) + 3 / kr) :=
            mul_le_mul_of_nonneg_left hcellSumBound hCrpos.le
      have hscalePos : 0 < 2 * P * (r : ℝ) ^ 3 / eps := by positivity
      have hscaledLower : eps * s ≤ n * (2 * P * (r : ℝ) ^ 3) :=
        (div_le_iff₀ (mul_pos (mul_pos (by norm_num) hPpos) (pow_pos hrpos 3))).mp hnLower
      have hscaled : s ≤ (2 * P * (r : ℝ) ^ 3 / eps) * n := by
        have hscaleEq : (2 * P * (r : ℝ) ^ 3 / eps) * n =
            (2 * P * (r : ℝ) ^ 3 * n) / eps := by ring
        rw [hscaleEq]
        apply (le_div_iff₀ heps).2
        calc
          s * eps = eps * s := by ring
          _ ≤ n * (2 * P * (r : ℝ) ^ 3) := hscaledLower
          _ = 2 * P * (r : ℝ) ^ 3 * n := by ring
      have hscaleUpper : s ≤ (2 * P * (r : ℝ) ^ 3 / eps) *
          (Cr * (2 * Ccross ^ 2 * lcnt ^ 2 / ((r : ℝ) ^ 4 * kr ^ 3) +
            Ccross * lcnt / ((r : ℝ) ^ 2 * kr) + 3 / kr)) := by
        exact hscaled.trans (mul_le_mul_of_nonneg_left hcellRichBound'' hscalePos.le)
      let hcoeff : ℝ := 2 * P * Cr / eps
      have hscaleA : (2 * P * (r : ℝ) ^ 3 / eps) *
          (Cr * (2 * Ccross ^ 2 * lcnt ^ 2 / ((r : ℝ) ^ 4 * kr ^ 3))) =
          hcoeff * (2 * Ccross ^ 2 * lcnt ^ 2 / ((r : ℝ) * kr ^ 3)) := by
        dsimp [hcoeff]
        field_simp [ne_of_gt heps, ne_of_gt hrpos, ne_of_gt hkpos]
        <;> ring
      have hscaleB : (2 * P * (r : ℝ) ^ 3 / eps) *
          (Cr * (Ccross * lcnt / ((r : ℝ) ^ 2 * kr))) =
          hcoeff * (Ccross * lcnt * (r : ℝ) / kr) := by
        dsimp [hcoeff]
        field_simp [ne_of_gt heps, ne_of_gt hrpos, ne_of_gt hkpos]
        <;> ring
      have hscaleC : (2 * P * (r : ℝ) ^ 3 / eps) * (Cr * (3 / kr)) =
          hcoeff * (3 * (r : ℝ) ^ 3 / kr) := by
        dsimp [hcoeff]
        field_simp [ne_of_gt heps, ne_of_gt hrpos, ne_of_gt hkpos]
        <;> ring
      have hscaleRewrite : (2 * P * (r : ℝ) ^ 3 / eps) *
          (Cr * (2 * Ccross ^ 2 * lcnt ^ 2 / ((r : ℝ) ^ 4 * kr ^ 3) +
            Ccross * lcnt / ((r : ℝ) ^ 2 * kr) + 3 / kr)) =
          hcoeff * (2 * Ccross ^ 2 * lcnt ^ 2 / ((r : ℝ) * kr ^ 3) +
            Ccross * lcnt * (r : ℝ) / kr + 3 * (r : ℝ) ^ 3 / kr) := by
        calc
          _ = (2 * P * (r : ℝ) ^ 3 / eps) * (Cr *
                (2 * Ccross ^ 2 * lcnt ^ 2 / ((r : ℝ) ^ 4 * kr ^ 3))) +
              (2 * P * (r : ℝ) ^ 3 / eps) * (Cr *
                (Ccross * lcnt / ((r : ℝ) ^ 2 * kr))) +
              (2 * P * (r : ℝ) ^ 3 / eps) * (Cr * (3 / kr)) := by ring
          _ = hcoeff * (2 * Ccross ^ 2 * lcnt ^ 2 / ((r : ℝ) * kr ^ 3)) +
              hcoeff * (Ccross * lcnt * (r : ℝ) / kr) +
              hcoeff * (3 * (r : ℝ) ^ 3 / kr) := by rw [hscaleA, hscaleB, hscaleC]
          _ = _ := by ring
      let aTerm : ℝ := lcnt ^ 2 / ((r : ℝ) * kr ^ 3)
      let bTerm : ℝ := lcnt * (r : ℝ) / kr
      let cTerm : ℝ := (r : ℝ) ^ 3 / kr
      have haTerm : 0 ≤ aTerm := by
        dsimp [aTerm]
        exact div_nonneg (sq_nonneg lcnt) (mul_nonneg hrpos.le (pow_nonneg hkpos.le 3))
      have hbTerm : 0 ≤ bTerm := by
        dsimp [bTerm]
        exact div_nonneg (mul_nonneg hLpos.le hrpos.le) hkpos.le
      have hcTerm : 0 ≤ cTerm := by
        dsimp [cTerm]
        exact div_nonneg (pow_nonneg hrpos.le 3) hkpos.le
      have hsumCoef : 2 * Ccross ^ 2 * aTerm + Ccross * bTerm + 3 * cTerm ≤
          (2 * Ccross ^ 2 + Ccross + 3) * (aTerm + bTerm + cTerm) := by
        have hCcrossNonneg : 0 ≤ Ccross := by positivity
        have hcoefA : 2 * Ccross ^ 2 ≤ 2 * Ccross ^ 2 + Ccross + 3 := by
          calc
            2 * Ccross ^ 2 ≤ 2 * Ccross ^ 2 + (Ccross + 3) :=
              le_add_of_nonneg_right (add_nonneg hCcrossNonneg (by norm_num))
            _ = 2 * Ccross ^ 2 + Ccross + 3 := by ring
        have hcoefB : Ccross ≤ 2 * Ccross ^ 2 + Ccross + 3 := by
          calc
            Ccross ≤ Ccross + (2 * Ccross ^ 2 + 3) :=
              le_add_of_nonneg_right (add_nonneg (mul_nonneg (by norm_num) (sq_nonneg Ccross))
                (by norm_num))
            _ = 2 * Ccross ^ 2 + Ccross + 3 := by ring
        have hcoefC : 3 ≤ 2 * Ccross ^ 2 + Ccross + 3 := by
          calc
            3 ≤ 3 + (2 * Ccross ^ 2 + Ccross) :=
              le_add_of_nonneg_right
                (add_nonneg (mul_nonneg (by norm_num) (sq_nonneg Ccross)) hCcrossNonneg)
            _ = 2 * Ccross ^ 2 + Ccross + 3 := by ring
        calc
          _ ≤ (2 * Ccross ^ 2 + Ccross + 3) * aTerm +
              (2 * Ccross ^ 2 + Ccross + 3) * bTerm +
              (2 * Ccross ^ 2 + Ccross + 3) * cTerm := by
            exact add_le_add
              (add_le_add
                (mul_le_mul_of_nonneg_right hcoefA haTerm)
                (mul_le_mul_of_nonneg_right hcoefB hbTerm))
              (mul_le_mul_of_nonneg_right hcoefC hcTerm)
          _ = (2 * Ccross ^ 2 + Ccross + 3) * (aTerm + bTerm + cTerm) := by ring
      have hcellTerms : s ≤ K * (aTerm + bTerm + cTerm) := by
        have hsumEq :
            2 * Ccross ^ 2 * lcnt ^ 2 / ((r : ℝ) * kr ^ 3) +
              Ccross * lcnt * (r : ℝ) / kr + 3 * (r : ℝ) ^ 3 / kr =
            2 * Ccross ^ 2 * aTerm + Ccross * bTerm + 3 * cTerm := by
          dsimp [aTerm, bTerm, cTerm]
          ring
        have hscaleUpper' : s ≤ hcoeff *
            (2 * Ccross ^ 2 * lcnt ^ 2 / ((r : ℝ) * kr ^ 3) +
              Ccross * lcnt * (r : ℝ) / kr + 3 * (r : ℝ) ^ 3 / kr) :=
          hscaleUpper.trans_eq hscaleRewrite
        calc
          s ≤ hcoeff * (2 * Ccross ^ 2 * aTerm + Ccross * bTerm + 3 * cTerm) := by
            calc
              s ≤ hcoeff * (2 * Ccross ^ 2 * lcnt ^ 2 / ((r : ℝ) * kr ^ 3) +
                    Ccross * lcnt * (r : ℝ) / kr + 3 * (r : ℝ) ^ 3 / kr) := hscaleUpper'
              _ = hcoeff * (2 * Ccross ^ 2 * aTerm + Ccross * bTerm + 3 * cTerm) := by
                rw [hsumEq]
          _ ≤ hcoeff * ((2 * Ccross ^ 2 + Ccross + 3) *
              (aTerm + bTerm + cTerm)) :=
            mul_le_mul_of_nonneg_left hsumCoef (by positivity)
          _ = K * (aTerm + bTerm + cTerm) := by dsimp [K, hcoeff]; ring
      have hcell : s ≤ K *
          (lcnt ^ 2 / ((r : ℝ) * kr ^ 3) + lcnt * (r : ℝ) / kr + (r : ℝ) ^ 3 / kr) := by
        change s ≤ K * (aTerm + bTerm + cTerm)
        exact hcellTerms
      have hpow : (lcnt ^ ((3 : ℝ) / 2) / kr ^ 2) ^ 2 = lcnt ^ 3 / kr ^ 4 := by
        have hpowL : (lcnt ^ ((3 : ℝ) / 2)) ^ 2 = lcnt ^ 3 := by
          rw [← Real.rpow_mul_natCast hLpos.le ((3 : ℝ) / 2) 2]
          norm_num [Real.rpow_natCast]
        rw [div_pow, hpowL]
        ring
      have hthetaPos : 0 < theta := by dsimp [theta]; positivity
      have hAK4le : AK4 ≤ A := by
        calc
          AK4 ≤ max AK4 Ares := le_max_left _ _
          _ ≤ max AK (max AK4 Ares) := le_max_right _ _
          _ ≤ max Atheta (max AK (max AK4 Ares)) := le_max_right _ _
          _ ≤ A := le_max_right _ _
      have hAK4one : 1 ≤ AK4 := by
        change 1 ≤ 32 * K * theta ^ 3 + 1
        have hterm : 0 ≤ 32 * K * theta ^ 3 :=
          mul_nonneg (mul_nonneg (by norm_num) hKpos.le) (pow_nonneg hthetaPos.le 3)
        calc
          1 ≤ 1 + 32 * K * theta ^ 3 := le_add_of_nonneg_right hterm
          _ = 32 * K * theta ^ 3 + 1 := by ring
      have hAone : 1 ≤ A := hAK4one.trans hAK4le
      have hAKle : AK ≤ A := by
        calc
          AK ≤ max AK (max AK4 Ares) := le_max_left _ _
          _ ≤ max Atheta (max AK (max AK4 Ares)) := le_max_right _ _
          _ ≤ A := le_max_right _ _
      have hA8 : 8 * K * theta ≤ A := by dsimp [AK] at hAKle; linarith only [hAKle]
      have hAres : 6 * P * theta / eps ≤ A := by
        have hAresle : Ares ≤ A := by
          calc
            Ares ≤ max AK4 Ares := le_max_right _ _
            _ ≤ max AK (max AK4 Ares) := le_max_right _ _
            _ ≤ max Atheta (max AK (max AK4 Ares)) := le_max_right _ _
            _ ≤ A := le_max_right _ _
        dsimp [Ares] at hAresle
        linarith only [hAresle]
      have hThetaGe : 4 * K ≤ theta := by
        change 4 * K ≤ 4 * K + 4 * Cr + 1
        calc
          4 * K ≤ 4 * K + (4 * Cr + 1) :=
            le_add_of_nonneg_right (by positivity : 0 ≤ 4 * Cr + 1)
          _ = 4 * K + 4 * Cr + 1 := by ring
      have hKover4 : K ≤ theta / 4 := by
        apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).2
        simpa [mul_comm] using hThetaGe
      have hKtheta : K / theta ≤ 1 / 4 := by
        rw [div_le_iff₀ hthetaPos]
        calc
          K ≤ theta / 4 := hKover4
          _ = 1 / 4 * theta := by ring
      have hKA : 2 * K * theta / A ≤ 1 / 4 := by
        have hdiv : (8 * K * theta) / A ≤ 1 := (div_le_one hApos).2 hA8
        calc
          2 * K * theta / A = ((8 * K * theta) / A) / 4 := by ring
          _ ≤ 1 / 4 := div_le_div_of_nonneg_right hdiv (by norm_num : 0 ≤ (4 : ℝ))
      have hAK4plus : 32 * K * theta ^ 3 + 1 ≤ A := by
        simpa only [AK4] using hAK4le
      have hA4succ : 32 * K * theta ^ 3 ≤ 32 * K * theta ^ 3 + 1 := by
        have h01 : (0 : ℝ) ≤ 1 := by norm_num
        simpa using (add_le_add_left h01 (32 * K * theta ^ 3))
      have hA4base : 32 * K * theta ^ 3 ≤ A := hA4succ.trans hAK4plus
      have hA3 : 1 ≤ A ^ 3 := one_le_pow₀ hAone
      have hA4pow : A ≤ A ^ 4 := by
        calc
          A = A * 1 := by ring
          _ ≤ A * A ^ 3 := mul_le_mul_of_nonneg_left hA3 hApos.le
          _ = A ^ 4 := by ring
      have hA4 : 32 * K * theta ^ 3 ≤ A ^ 4 := hA4base.trans hA4pow
      have hKA4 : 8 * K * theta ^ 3 / A ^ 4 ≤ 1 / 4 := by
        apply (div_le_iff₀ (pow_pos hApos 4)).2
        calc
          8 * K * theta ^ 3 = (32 * K * theta ^ 3) / 4 := by ring
          _ ≤ A ^ 4 / 4 := div_le_div_of_nonneg_right hA4 (by norm_num : 0 ≤ (4 : ℝ))
          _ = (1 / 4) * A ^ 4 := by ring
      have hkge1 : 1 ≤ kr := by
        change (1 : ℝ) ≤ (k : ℝ)
        exact_mod_cast (show 1 ≤ k by omega)
      have hQr' : theta * lcnt ^ 2 / (s * kr ^ 3) ≤ (r : ℝ) := by
        simpa only [Q] using hQr
      have hRupper' : (r : ℝ) ≤ 2 * theta * lcnt ^ 2 / (s * kr ^ 3) := by
        calc
          (r : ℝ) ≤ 2 * Q := hRupper
          _ = 2 * theta * lcnt ^ 2 / (s * kr ^ 3) := by dsimp [Q]; ring
      have hLarge' : A * (lcnt ^ ((3 : ℝ) / 2) / kr ^ 2 + lcnt / kr) < s := by
        simpa [target] using hLarge
      exact False.elim (aux608_no_large_partition_solution hLpos hspos hkpos
        hkge1 hrpos hthetaPos hApos hAone (le_of_lt hKpos) hpow hQr' hRupper' hLarge'
        hKtheta hKA hKA4 hcell)
    obtain ⟨g, hg, hgsq, hgdeg, hgzero⟩ := squarefree_part f hf
    have hD : (g.totalDegree : ℝ) ≤ P * (r : ℝ) := by
      have hdeg' : (g.totalDegree : ℝ) ≤ (f.totalDegree : ℝ) := by exact_mod_cast hgdeg
      exact hdeg'.trans hdegreeP
    have hOutsideG : ((S.filter (fun x => x ∉ zeroSet g)).card : ℝ) ≤ eps * s := by
      simpa [hgzero] using hOutside
    let Lz : Finset (Line 3) := L.filter (fun l => onPolynomial g l)
    let Lout : Finset (Line 3) := L.filter (fun l => ¬ onPolynomial g l)
    let Sstar : Finset (E 3) := S.filter (fun x => x ∈ zeroSet g ∧ 3 ≤ lineMultiplicity Lz x)
    let SbadZ : Finset (E 3) := S.filter (fun x => x ∈ zeroSet g ∧ lineMultiplicity Lz x < 3)
    let SoutG : Finset (E 3) := S.filter (fun x => x ∉ zeroSet g)
    have hresidual := aux608_polynomial_zero_residual_bound g S L k hk
      (fun x hx => (hmult x hx).1)
    have hresidualNat : SbadZ.card * (k - 2) ≤ L.card * g.totalDegree := by
      simpa [Lz, Lout, SbadZ] using hresidual
    have hkCast : (3 : ℝ) ≤ kr := by
      change (3 : ℝ) ≤ (k : ℝ)
      exact_mod_cast hk
    have hkmCast : ((k - 2 : ℕ) : ℝ) = kr - 2 := by
      dsimp [kr]
      rw [Nat.cast_sub (by omega)]
      norm_num
    have hkmThird : kr / 3 ≤ ((k - 2 : ℕ) : ℝ) := by
      rw [hkmCast]
      linarith only [hkCast]
    have hresidualReal : (SbadZ.card : ℝ) * ((k - 2 : ℕ) : ℝ) ≤
        lcnt * (g.totalDegree : ℝ) := by
      change (SbadZ.card : ℝ) * ((k - 2 : ℕ) : ℝ) ≤ (L.card : ℝ) * (g.totalDegree : ℝ)
      exact_mod_cast hresidualNat
    have hbadMultBound : (SbadZ.card : ℝ) ≤
        3 * lcnt * (g.totalDegree : ℝ) / kr := by
      have hmul := mul_le_mul_of_nonneg_left hkmThird (Nat.cast_nonneg SbadZ.card)
      have hcount : (SbadZ.card : ℝ) * kr ≤ 3 * lcnt * (g.totalDegree : ℝ) := by
        have h := hmul.trans hresidualReal
        nlinarith only [h]
      exact (le_div_iff₀ hkpos).2 hcount
    have hSbadSubset :
        S.filter (fun x => x ∉ Sstar) ⊆ SbadZ ∪ SoutG := by
      intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxS, hxNotStar⟩
      by_cases hxZero : x ∈ zeroSet g
      · have hLzlt : lineMultiplicity Lz x < 3 := by
          by_contra hnot
          have hthree : 3 ≤ lineMultiplicity Lz x := le_of_not_gt hnot
          exact hxNotStar (Finset.mem_filter.mpr ⟨hxS, ⟨hxZero, hthree⟩⟩)
        exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hxS, ⟨hxZero, hLzlt⟩⟩))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hxS, hxZero⟩))
    have hSbadCard : (S.filter (fun x => x ∉ Sstar)).card ≤ SbadZ.card + SoutG.card := by
      calc
        _ ≤ (SbadZ ∪ SoutG).card := Finset.card_le_card hSbadSubset
        _ ≤ SbadZ.card + SoutG.card := Finset.card_union_le _ _
    have hSbadReal : ((S.filter (fun x => x ∉ Sstar)).card : ℝ) ≤
        (SbadZ.card : ℝ) + (SoutG.card : ℝ) := by exact_mod_cast hSbadCard
    have hSoutBound : (SoutG.card : ℝ) ≤ eps * s := by
      simpa [SoutG] using hOutsideG
    have hRupperFinal : (r : ℝ) ≤ 2 * theta * lcnt ^ 2 / (s * kr ^ 3) := by
      calc
        (r : ℝ) ≤ 2 * Q := hRupper
        _ = 2 * theta * lcnt ^ 2 / (s * kr ^ 3) := by dsimp [Q]; ring
    have hDsmall : (g.totalDegree : ℝ) ≤ 2 * P * theta * lcnt ^ 2 / (s * kr ^ 3) := by
      calc
        (g.totalDegree : ℝ) ≤ P * (r : ℝ) := hD
        _ ≤ P * (2 * theta * lcnt ^ 2 / (s * kr ^ 3)) :=
          mul_le_mul_of_nonneg_left hRupperFinal hPpos.le
        _ = 2 * P * theta * lcnt ^ 2 / (s * kr ^ 3) := by ring
    have hpow : (lcnt ^ ((3 : ℝ) / 2) / kr ^ 2) ^ 2 = lcnt ^ 3 / kr ^ 4 := by
      have hpowL : (lcnt ^ ((3 : ℝ) / 2)) ^ 2 = lcnt ^ 3 := by
        rw [← Real.rpow_mul_natCast hLpos.le ((3 : ℝ) / 2) 2]
        norm_num [Real.rpow_natCast]
      rw [div_pow, hpowL]
      ring
    let u : ℝ := lcnt ^ ((3 : ℝ) / 2) / kr ^ 2
    have hu : 0 < u := by dsimp [u]; positivity
    have hmainLarge : A * u < s := by
      have htargetLower : u ≤ target := by
        dsimp [u, target]
        exact le_add_of_nonneg_right (div_nonneg hLpos.le hkpos.le)
      have hmul := mul_le_mul_of_nonneg_left htargetLower hApos.le
      exact hmul.trans_lt hLarge

    have huSmall : u < s / A := (lt_div_iff₀ hApos).2 (by simpa [mul_comm] using hmainLarge)
    have hu2 : u ^ 2 ≤ s ^ 2 / A ^ 2 := by
      calc
        u ^ 2 ≤ (s / A) ^ 2 := pow_le_pow_left₀ hu.le huSmall.le 2
        _ = s ^ 2 / A ^ 2 := by ring
    have hRatioPow : lcnt ^ 3 / (s * kr ^ 4) = u ^ 2 / s := by
      dsimp [u]
      calc
        lcnt ^ 3 / (s * kr ^ 4) = (lcnt ^ 3 / kr ^ 4) / s := by
          field_simp [ne_of_gt hspos, ne_of_gt hkpos]
          <;> ring
        _ = (lcnt ^ ((3 : ℝ) / 2) / kr ^ 2) ^ 2 / s := by rw [← hpow]
    have hRatioBound : lcnt ^ 3 / (s * kr ^ 4) ≤ s / A ^ 2 := by
      rw [hRatioPow]
      calc
        u ^ 2 / s ≤ (s ^ 2 / A ^ 2) / s := div_le_div_of_nonneg_right hu2 hspos.le
        _ = s / A ^ 2 := by field_simp [ne_of_gt hspos] <;> ring
    have hbadDegreeBound : (SbadZ.card : ℝ) ≤
        6 * P * theta * lcnt ^ 3 / (s * kr ^ 4) := by
      have hmul := mul_le_mul_of_nonneg_left hDsmall (by positivity : 0 ≤ 3 * lcnt)
      calc
        (SbadZ.card : ℝ) ≤ 3 * lcnt * (g.totalDegree : ℝ) / kr := hbadMultBound
        _ ≤ 3 * lcnt * (2 * P * theta * lcnt ^ 2 / (s * kr ^ 3)) / kr := by
          exact div_le_div_of_nonneg_right hmul hkpos.le
        _ = 6 * P * theta * lcnt ^ 3 / (s * kr ^ 4) := by
          field_simp [ne_of_gt hspos, ne_of_gt hkpos]
          <;> ring
    have hAresle : 6 * P * theta / eps ≤ A := by
      have hAresBound : Ares ≤ A := by
        calc
          Ares ≤ max AK4 Ares := le_max_right _ _
          _ ≤ max AK (max AK4 Ares) := le_max_right _ _
          _ ≤ max Atheta (max AK (max AK4 Ares)) := le_max_right _ _
          _ ≤ A := le_max_right _ _
      dsimp [Ares] at hAresBound
      linarith only [hAresBound]
    have hAone : 1 ≤ A := by
      have hACrOne : 1 ≤ ACr := by dsimp [ACr]; linarith only [hCrpos]
      exact hACrOne.trans (le_max_left _ _)
    have h6Ptheta : 6 * P * theta ≤ eps * A := by
      have h := (div_le_iff₀ heps).mp hAresle
      simpa [mul_comm] using h
    have hA2 : A ≤ A ^ 2 := by
      calc
        A = A * 1 := by ring
        _ ≤ A * A := mul_le_mul_of_nonneg_left hAone hApos.le
        _ = A ^ 2 := by ring
    have hRatioCoeff : 6 * P * theta / A ^ 2 ≤ eps := by
      apply (div_le_iff₀ (sq_pos_of_pos hApos)).2
      exact le_trans h6Ptheta (mul_le_mul_of_nonneg_left hA2 heps.le)
    have hbadFinal : (SbadZ.card : ℝ) ≤ eps * s := by
      calc
        (SbadZ.card : ℝ) ≤ 6 * P * theta * lcnt ^ 3 / (s * kr ^ 4) := hbadDegreeBound
        _ = (6 * P * theta) * (lcnt ^ 3 / (s * kr ^ 4)) := by ring
        _ ≤ (6 * P * theta) * (s / A ^ 2) :=
          mul_le_mul_of_nonneg_left hRatioBound (by positivity)
        _ = (6 * P * theta / A ^ 2) * s := by ring
        _ ≤ eps * s := mul_le_mul_of_nonneg_right hRatioCoeff hspos.le
    let SnotStar : Finset (E 3) := S.filter (fun x => x ∉ Sstar)
    have hSnotStarBound : (SnotStar.card : ℝ) ≤ 2 * eps * s := by
      have h : (SnotStar.card : ℝ) ≤ (SbadZ.card : ℝ) + (SoutG.card : ℝ) := by
        simpa [SnotStar] using hSbadReal
      calc
        (SnotStar.card : ℝ) ≤ (SbadZ.card : ℝ) + (SoutG.card : ℝ) := h
        _ ≤ eps * s + eps * s := add_le_add hbadFinal hSoutBound
        _ = 2 * eps * s := by ring
    let Lbase : Finset (Line 3) := L.filter
      (fun l => s * kr / (100 * lcnt) ≤ (pointsOn S l).card)
    have hbase : lcnt / 100 ≤ (Lbase.card : ℝ) := by
      simpa [Lbase, s, kr, lcnt] using huniform
    let tau : ℝ := s * kr / (200 * lcnt)
    have htauPos : 0 < tau := by dsimp [tau]; positivity
    let Rline (l : Line 3) : Finset (E 3) :=
      (pointsOn S l).filter (fun x => x ∉ Sstar)
    have hRline (l : Line 3) : Rline l = SnotStar.filter (fun x => x ∈ l.1) := by
      ext x
      simp [Rline, SnotStar, pointsOn, Finset.filter_filter,
        and_assoc, and_left_comm, and_comm]
    have hcountEq : (∑ l ∈ Lbase, (Rline l).card) =
        ∑ x ∈ SnotStar, (Lbase.filter (fun l => x ∈ l.1)).card := by
      simp_rw [hRline]
      simpa only [Finset.bipartiteAbove, Finset.bipartiteBelow] using
        (Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
          (s := Lbase) (t := SnotStar) (r := fun l x => x ∈ l.1))
    have hsumNat : (∑ l ∈ Lbase, (Rline l).card) ≤ SnotStar.card * (2 * k) := by
      rw [hcountEq]
      calc
        _ ≤ ∑ x ∈ SnotStar, (2 * k) := by
          apply Finset.sum_le_sum
          intro x hx
          have hxS : x ∈ S := (Finset.mem_filter.mp hx).1
          have hsub : Lbase.filter (fun l => x ∈ l.1) ⊆ L.filter (fun l => x ∈ l.1) := by
            intro l hl
            rcases Finset.mem_filter.mp hl with ⟨hlbase, hxl⟩
            exact Finset.mem_filter.mpr ⟨(Finset.filter_subset _ _) hlbase, hxl⟩
          have hcard := Finset.card_le_card hsub
          have hupper := (hmult x hxS).2
          unfold lineMultiplicity at hupper
          omega
        _ = SnotStar.card * (2 * k) := by simp
    have hsumTotal : (∑ l ∈ Lbase, ((Rline l).card : ℝ)) ≤ 4 * eps * kr * s := by
      have hsumCast : (∑ l ∈ Lbase, ((Rline l).card : ℝ)) ≤
          (SnotStar.card : ℝ) * (2 * kr) := by
        have hcast : (((∑ l ∈ Lbase, (Rline l).card) : ℕ) : ℝ) ≤
            ((SnotStar.card * (2 * k) : ℕ) : ℝ) := by exact_mod_cast hsumNat
        have hcast' : (∑ l ∈ Lbase, ((Rline l).card : ℝ)) ≤
            (SnotStar.card : ℝ) * (2 * kr) := by
          simpa only [Nat.cast_sum, Nat.cast_mul, Nat.cast_ofNat, kr] using hcast
        exact hcast'
      calc
        _ ≤ (SnotStar.card : ℝ) * (2 * kr) := hsumCast
        _ ≤ (2 * eps * s) * (2 * kr) :=
          mul_le_mul_of_nonneg_right hSnotStarBound (by positivity)
        _ = 4 * eps * kr * s := by ring
    let Lbad : Finset (Line 3) := Lbase.filter (fun l => tau ≤ (Rline l).card)
    let Lgood : Finset (Line 3) := Lbase.filter (fun l => ¬ tau ≤ (Rline l).card)
    have hsumSplit : (∑ l ∈ Lbase, ((Rline l).card : ℝ)) =
        (∑ l ∈ Lbad, ((Rline l).card : ℝ)) +
          ∑ l ∈ Lgood, ((Rline l).card : ℝ) := by
      simpa [Lbad, Lgood] using
        (Finset.sum_filter_add_sum_filter_not Lbase
          (fun l => tau ≤ (Rline l).card) (fun l => ((Rline l).card : ℝ))).symm
    have hsumBadLower : (Lbad.card : ℝ) * tau ≤
        ∑ l ∈ Lbase, ((Rline l).card : ℝ) := by
      calc
        (Lbad.card : ℝ) * tau = ∑ l ∈ Lbad, tau := by simp [mul_comm]
        _ ≤ ∑ l ∈ Lbad, ((Rline l).card : ℝ) := by
          apply Finset.sum_le_sum
          intro l hl
          exact (Finset.mem_filter.mp hl).2
        _ ≤ ∑ l ∈ Lbase, ((Rline l).card : ℝ) := by
          rw [hsumSplit]
          exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
    have hbadBound : (Lbad.card : ℝ) ≤ 800 * eps * lcnt := by
      have hratio : (Lbad.card : ℝ) * (s * kr) / (200 * lcnt) ≤
          4 * eps * kr * s := by
        calc
          _ = (Lbad.card : ℝ) * tau := by dsimp [tau]; ring
          _ ≤ ∑ l ∈ Lbase, ((Rline l).card : ℝ) := hsumBadLower
          _ ≤ 4 * eps * kr * s := hsumTotal
      have hmultiplied := (div_le_iff₀ (by positivity : 0 < 200 * lcnt)).mp hratio
      have hmulBound : (Lbad.card : ℝ) * (s * kr) ≤
          (800 * eps * lcnt) * (s * kr) := by
        calc
          _ ≤ (4 * eps * kr * s) * (200 * lcnt) := hmultiplied
          _ = (800 * eps * lcnt) * (s * kr) := by ring
      have hpos : 0 < s * kr := mul_pos hspos hkpos
      have hquot := (div_le_div_iff₀ hpos hpos).2 hmulBound
      have hcancel : (Lbad.card : ℝ) ≤ 800 * eps * lcnt := by
        field_simp [ne_of_gt hpos] at hquot
        exact hquot
      exact hcancel
    have hbaseSplit : Lbase.card = Lbad.card + Lgood.card := by
      simpa [Lbad, Lgood] using
        (Lbase.card_filter_add_card_filter_not (fun l => tau ≤ (Rline l).card)).symm
    have hgoodBound : lcnt / 200 ≤ (Lgood.card : ℝ) := by
      have hsplitReal : (Lbase.card : ℝ) = (Lbad.card : ℝ) + (Lgood.card : ℝ) := by
        exact_mod_cast hbaseSplit
      have hrough : lcnt / 100 - 800 * eps * lcnt ≤ (Lgood.card : ℝ) := by
        have hbase' := hbase
        rw [hsplitReal] at hbase'
        rw [sub_le_iff_le_add]
        calc
          lcnt / 100 ≤ (Lbad.card : ℝ) + (Lgood.card : ℝ) := hbase'
          _ ≤ 800 * eps * lcnt + (Lgood.card : ℝ) :=
            (add_le_add) hbadBound (le_refl _)
          _ = (Lgood.card : ℝ) + 800 * eps * lcnt := by ring
      have hcoeff : (1 : ℝ) / 200 ≤ 1 / 100 - 800 * eps := by norm_num [eps]
      have hscaled := mul_le_mul_of_nonneg_right hcoeff hLpos.le
      calc
        lcnt / 200 ≤ (1 / 100 - 800 * eps) * lcnt := by nlinarith only [hscaled]
        _ = lcnt / 100 - 800 * eps * lcnt := by ring
        _ ≤ (Lgood.card : ℝ) := hrough
    have hStarOnGood (l : Line 3) (hl : l ∈ Lgood) :
        tau ≤ (((pointsOn S l).filter (fun x => x ∈ Sstar)).card : ℝ) := by
      have hlbase : l ∈ Lbase := (Finset.filter_subset _ _) hl
      have hlarge := (Finset.mem_filter.mp hlbase).2
      have hlarge' : 2 * tau ≤ (pointsOn S l).card := by
        have heq : 2 * tau = s * kr / (100 * lcnt) := by dsimp [tau]; ring
        rw [heq]
        exact hlarge
      have hsmall : ((Rline l).card : ℝ) < tau := by
        have h := (Finset.mem_filter.mp hl).2
        exact lt_of_not_ge h
      have hsplitNat :
          ((pointsOn S l).filter (fun x => x ∈ Sstar)).card +
            (Rline l).card = (pointsOn S l).card := by
        have h := (pointsOn S l).card_filter_add_card_filter_not (fun x => x ∈ Sstar)
        simpa [Rline, Finset.filter_filter, and_assoc, and_left_comm, and_comm] using h
      have hsplitReal :
          (((pointsOn S l).filter (fun x => x ∈ Sstar)).card : ℝ) +
            (Rline l).card = (pointsOn S l).card := by exact_mod_cast hsplitNat
      linarith only [hlarge', hsmall, hsplitReal]
    have hRatioCritical : lcnt ^ 3 / (s ^ 2 * kr ^ 4) ≤ 1 / A ^ 2 := by
      calc
        lcnt ^ 3 / (s ^ 2 * kr ^ 4) = (lcnt ^ 3 / (s * kr ^ 4)) / s := by
          field_simp [ne_of_gt hspos, ne_of_gt hkpos]
          <;> ring
        _ ≤ (s / A ^ 2) / s := div_le_div_of_nonneg_right hRatioBound hspos.le
        _ = 1 / A ^ 2 := by field_simp [ne_of_gt hspos] <;> ring
    have hthetaPos : 0 < theta := by dsimp [theta]; positivity
    have hPthetaPos : 0 < P * theta := mul_pos hPpos hthetaPos
    have hAcritical : 2400 * P * theta < A := by
      have hcoeff : (2400 : ℝ) < 6 / eps := by norm_num [eps]
      have hmul := mul_lt_mul_of_pos_right hcoeff hPthetaPos
      have hscale : 2400 * P * theta < 6 * P * theta / eps := by
        calc
          2400 * P * theta = 2400 * (P * theta) := by ring
          _ < (6 / eps) * (P * theta) := hmul
          _ = 6 * P * theta / eps := by ring
      exact hscale.trans_le hAresle
    have hAcriticalSq : 2400 * P * theta < A ^ 2 := hAcritical.trans_le hA2
    have hcriticalCoeff : 2400 * P * theta / A ^ 2 < 1 := by
      apply (div_lt_iff₀ (sq_pos_of_pos hApos)).2
      simpa only [one_mul] using hAcriticalSq
    have hcriticalRatio :
        (2400 * P * theta) * (lcnt ^ 3 / (s ^ 2 * kr ^ 4)) < 1 := by
      calc
        _ ≤ (2400 * P * theta) * (1 / A ^ 2) :=
          mul_le_mul_of_nonneg_left hRatioCritical (by positivity)
        _ = 2400 * P * theta / A ^ 2 := by ring
        _ < 1 := hcriticalCoeff
    have hcriticalCross : 2400 * P * theta * lcnt ^ 3 < s ^ 2 * kr ^ 4 := by
      have hratio : (2400 * P * theta * lcnt ^ 3) / (s ^ 2 * kr ^ 4) < 1 := by
        convert hcriticalRatio using 1 <;> ring
      have h := (div_lt_iff₀ (by positivity : 0 < s ^ 2 * kr ^ 4)).mp hratio
      simpa using h
    have hDthree : 3 * (g.totalDegree : ℝ) ≤
        6 * P * theta * lcnt ^ 2 / (s * kr ^ 3) := by
      calc
        _ ≤ 3 * (2 * P * theta * lcnt ^ 2 / (s * kr ^ 3)) :=
          mul_le_mul_of_nonneg_left hDsmall (by positivity)
        _ = 6 * P * theta * lcnt ^ 2 / (s * kr ^ 3) := by ring
    have hDthreshold : 3 * (g.totalDegree : ℝ) < tau / 2 := by
      have hupper : 6 * P * theta * lcnt ^ 2 / (s * kr ^ 3) <
          s * kr / (400 * lcnt) := by
        apply (div_lt_div_iff₀ (mul_pos hspos (pow_pos hkpos 3))
          (mul_pos (by norm_num) hLpos)).2
        calc
          (6 * P * theta * lcnt ^ 2) * (400 * lcnt) =
              2400 * P * theta * lcnt ^ 3 := by ring
          _ < s ^ 2 * kr ^ 4 := hcriticalCross
          _ = (s * kr) * (s * kr ^ 3) := by ring
      have htauHalf : tau / 2 = s * kr / (400 * lcnt) := by dsimp [tau]; ring
      rw [htauHalf]
      exact hDthree.trans_lt hupper
    have h6DltTau : 6 * (g.totalDegree : ℝ) < tau := by
      linarith only [hDthreshold]
    have hOutcome (l : Line 3) (hl : l ∈ Lgood) :
        criticalLine g l ∨ flatLine g l := by
      let T := (pointsOn S l).filter (fun x => x ∈ Sstar)
      have hTcard : tau ≤ (T.card : ℝ) := by simpa [T] using hStarOnGood l hl
      have hTlargeReal : 6 * (g.totalDegree : ℝ) < (T.card : ℝ) :=
        h6DltTau.trans_le hTcard
      have hTlarge : 6 * g.totalDegree < T.card := by exact_mod_cast hTlargeReal
      have hTline : ∀ x ∈ T, x ∈ l.1 := by
        intro x hx
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
      have hclass (x : E 3) (hx : x ∈ T) :
          criticalPoint g x ∨ flatPoint g x := by
        have hxstar : x ∈ Sstar := (Finset.mem_filter.mp hx).2
        rcases Finset.mem_filter.mp hxstar with ⟨_, ⟨_, hthree⟩⟩
        let Lx := Lz.filter (fun m => x ∈ m.1)
        have hLx : 3 ≤ Lx.card := by simpa [Lx, lineMultiplicity] using hthree
        obtain ⟨M, hMsub, hMcard⟩ := Finset.exists_subset_card_eq hLx
        obtain ⟨m₁, m₂, m₃, h12, h13, h23, hMeq⟩ := Finset.card_eq_three.mp hMcard
        have hm₁ : m₁ ∈ M := by rw [hMeq]; simp
        have hm₂ : m₂ ∈ M := by rw [hMeq]; simp
        have hm₃ : m₃ ∈ M := by rw [hMeq]; simp
        have hmem₁ : m₁ ∈ Lx := hMsub hm₁
        have hmem₂ : m₂ ∈ Lx := hMsub hm₂
        have hmem₃ : m₃ ∈ Lx := hMsub hm₃
        rcases Finset.mem_filter.mp hmem₁ with ⟨hm₁z, hx₁⟩
        rcases Finset.mem_filter.mp hmem₂ with ⟨hm₂z, hx₂⟩
        rcases Finset.mem_filter.mp hmem₃ with ⟨hm₃z, hx₃⟩
        have hpoly₁ : onPolynomial g m₁ := (Finset.mem_filter.mp hm₁z).2
        have hpoly₂ : onPolynomial g m₂ := (Finset.mem_filter.mp hm₂z).2
        have hpoly₃ : onPolynomial g m₃ := (Finset.mem_filter.mp hm₃z).2
        exact three_lines_critical_or_flat g x m₁ m₂ m₃ h12 h13 h23
          hpoly₁ hpoly₂ hpoly₃ hx₁ hx₂ hx₃
      let Tcrit := T.filter (fun x => criticalPoint g x)
      let Tflat := T.filter (fun x => flatPoint g x)
      have hcover : T ⊆ Tcrit ∪ Tflat := by
        intro x hx
        rcases hclass x hx with hc | hf
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hx, hc⟩))
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hx, hf⟩))
      have hTcardSplit : T.card ≤ Tcrit.card + Tflat.card := by
        calc
          T.card ≤ (Tcrit ∪ Tflat).card := Finset.card_le_card hcover
          _ ≤ Tcrit.card + Tflat.card := Finset.card_union_le _ _
      have hTcrit (x : E 3) (hx : x ∈ Tcrit) : criticalPoint g x :=
        (Finset.mem_filter.mp hx).2
      have hTflat (x : E 3) (hx : x ∈ Tflat) : flatPoint g x :=
        (Finset.mem_filter.mp hx).2
      have hmanyCrit := (many_critical_flat_points g l Tcrit
        (by intro x hx; exact hTline x (Finset.mem_filter.mp hx).1)).1
      have hmanyFlat := (many_critical_flat_points g l Tflat
        (by intro x hx; exact hTline x (Finset.mem_filter.mp hx).1)).2
      by_cases hcrit : g.totalDegree < Tcrit.card
      · exact Or.inl (hmanyCrit hcrit hTcrit)
      · have hcritLe : Tcrit.card ≤ g.totalDegree := Nat.le_of_not_lt hcrit
        have hflat : 3 * g.totalDegree < Tflat.card := by omega
        exact Or.inr (hmanyFlat hflat hTflat)
    let Lcritical := Lgood.filter (fun l => criticalLine g l)
    let Lflat := Lgood.filter (fun l => flatLine g l ∧ ¬ inPlaneComponent g l)
    let Lplane := Lgood.filter (fun l => inPlaneComponent g l)
    have hcoverGood : Lgood ⊆ Lcritical ∪ Lflat ∪ Lplane := by
      intro l hl
      rcases hOutcome l hl with hc | hf
      · apply Finset.mem_union.mpr
        left
        apply Finset.mem_union.mpr
        left
        exact Finset.mem_filter.mpr ⟨hl, hc⟩
      · by_cases hp : inPlaneComponent g l
        · apply Finset.mem_union.mpr
          right
          exact Finset.mem_filter.mpr ⟨hl, hp⟩
        · apply Finset.mem_union.mpr
          left
          apply Finset.mem_union.mpr
          right
          exact Finset.mem_filter.mpr ⟨hl, hf, hp⟩
    have hcoverGoodCard : Lgood.card ≤ Lcritical.card + Lflat.card + Lplane.card := by
      calc
        Lgood.card ≤ (Lcritical ∪ Lflat ∪ Lplane).card := Finset.card_le_card hcoverGood
        _ ≤ (Lcritical ∪ Lflat).card + Lplane.card := Finset.card_union_le _ _
        _ ≤ Lcritical.card + Lflat.card + Lplane.card := by
          have h := Finset.card_union_le Lcritical Lflat
          omega
    obtain ⟨hcritFinite, hcritBound⟩ := critical_line_bound g hg hgsq
    have hcriticalCard : (Lcritical.card : ℝ) ≤
        (g.totalDegree : ℝ) * (g.totalDegree - 1 : ℕ) := by
      have hsub : (Lcritical : Set (Line 3)) ⊆ {l | criticalLine g l} := by
        intro l hl
        exact (Finset.mem_filter.mp hl).2
      have hN := Set.ncard_le_ncard hsub hcritFinite
      rw [Set.ncard_coe_finset] at hN
      have hcard : (Lcritical.card : ℝ) ≤
          ({l | criticalLine g l}.ncard : ℝ) := by exact_mod_cast hN
      exact hcard.trans hcritBound
    obtain ⟨hflatFinite, hflatBound⟩ := flat_line_bound g hg hgsq
    have hflatCard : (Lflat.card : ℝ) ≤ 3 * (g.totalDegree : ℝ) ^ 2 := by
      have hsub : (Lflat : Set (Line 3)) ⊆
          {l | flatLine g l ∧ ¬ inPlaneComponent g l} := by
        intro l hl
        exact (Finset.mem_filter.mp hl).2
      have hN := Set.ncard_le_ncard hsub hflatFinite
      rw [Set.ncard_coe_finset] at hN
      have hcard : (Lflat.card : ℝ) ≤
          ({l | flatLine g l ∧ ¬ inPlaneComponent g l}.ncard : ℝ) := by exact_mod_cast hN
      exact hcard.trans hflatBound
    have hDminus : ((g.totalDegree - 1 : ℕ) : ℝ) ≤ (g.totalDegree : ℝ) := by
      exact_mod_cast (Nat.sub_le (g.totalDegree) 1)
    have hcriticalSq : (Lcritical.card : ℝ) ≤ (g.totalDegree : ℝ) ^ 2 := by
      have hdegree := mul_le_mul_of_nonneg_left hDminus (by positivity : 0 ≤ (g.totalDegree : ℝ))
      calc
        (Lcritical.card : ℝ) ≤
            (g.totalDegree : ℝ) * (g.totalDegree - 1 : ℕ) := hcriticalCard
        _ ≤ (g.totalDegree : ℝ) ^ 2 := by simpa [pow_two] using hdegree
    have hkOne : 1 ≤ kr := by
      dsimp [kr]
      exact_mod_cast (show 1 ≤ k by omega)
    have hkrSq : kr ≤ kr ^ 2 := by
      calc
        kr = kr * 1 := (mul_one kr).symm
        _ ≤ kr * kr := mul_le_mul_of_nonneg_left hkOne (by positivity : 0 ≤ kr)
        _ = kr ^ 2 := by rw [pow_two]
    have hkSq : 1 ≤ kr ^ 2 := by
      calc
        1 ≤ kr := hkOne
        _ ≤ kr ^ 2 := hkrSq
    have hkPow : kr ^ 4 ≤ kr ^ 6 := by
      calc
        kr ^ 4 = kr ^ 4 * 1 := by ring
        _ ≤ kr ^ 4 * kr ^ 2 := mul_le_mul_of_nonneg_left hkSq (by positivity)
        _ = kr ^ 6 := by ring
    have hdenPow : s ^ 2 * kr ^ 4 ≤ s ^ 2 * kr ^ 6 :=
      mul_le_mul_of_nonneg_left hkPow (sq_nonneg s)
    have hRatioDegreeSmall : lcnt ^ 3 / (s ^ 2 * kr ^ 6) ≤ 1 / A ^ 2 := by
      calc
        lcnt ^ 3 / (s ^ 2 * kr ^ 6) ≤ lcnt ^ 3 / (s ^ 2 * kr ^ 4) := by
          apply (div_le_div_iff₀
            (mul_pos (sq_pos_of_pos hspos) (pow_pos hkpos 6))
            (mul_pos (sq_pos_of_pos hspos) (pow_pos hkpos 4))).2
          exact mul_le_mul_of_nonneg_left hdenPow (pow_nonneg hLpos.le 3)
        _ ≤ 1 / A ^ 2 := hRatioCritical
    have hDsq : (g.totalDegree : ℝ) ^ 2 ≤
        (2 * P * theta * lcnt ^ 2 / (s * kr ^ 3)) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hDsmall 2
    have hDsqEq :
        (2 * P * theta * lcnt ^ 2 / (s * kr ^ 3)) ^ 2 =
          4 * P ^ 2 * theta ^ 2 * lcnt * (lcnt ^ 3 / (s ^ 2 * kr ^ 6)) := by
      field_simp [ne_of_gt hspos, ne_of_gt hkpos]
      <;> ring
    have hA80 : 80 * P * theta ≤ A := by
      have hAcritical' : 2400 * (P * theta) < A := by
        calc
          2400 * (P * theta) = 2400 * P * theta := by ring
          _ < A := hAcritical
      have hA80Strict : 80 * P * theta < A := by
        calc
          80 * P * theta = 80 * (P * theta) := by ring
          _ ≤ 2400 * (P * theta) :=
            mul_le_mul_of_nonneg_right (by norm_num) hPthetaPos.le
          _ < A := hAcritical'
      exact hA80Strict.le
    have hA80nonneg : 0 ≤ 80 * P * theta := by
      calc
        0 ≤ 80 * (P * theta) := mul_nonneg (by norm_num) hPthetaPos.le
        _ = 80 * P * theta := by ring
    have hA80sq : (80 * P * theta) ^ 2 ≤ A ^ 2 :=
      pow_le_pow_left₀ hA80nonneg hA80 2
    have hdegreeCoeff : 4 * P ^ 2 * theta ^ 2 / A ^ 2 ≤ 1 / 1600 := by
      apply (div_le_iff₀ (sq_pos_of_pos hApos)).2
      calc
        4 * P ^ 2 * theta ^ 2 = (80 * P * theta) ^ 2 / 1600 := by ring
        _ ≤ A ^ 2 / 1600 :=
          div_le_div_of_nonneg_right hA80sq (by norm_num : 0 ≤ (1600 : ℝ))
        _ = (1 / 1600) * A ^ 2 := by ring
    have hDsqFinal : (g.totalDegree : ℝ) ^ 2 ≤ lcnt / 1600 := by
      calc
        (g.totalDegree : ℝ) ^ 2 ≤
            (2 * P * theta * lcnt ^ 2 / (s * kr ^ 3)) ^ 2 := hDsq
        _ = 4 * P ^ 2 * theta ^ 2 * lcnt * (lcnt ^ 3 / (s ^ 2 * kr ^ 6)) := hDsqEq
        _ ≤ 4 * P ^ 2 * theta ^ 2 * lcnt * (1 / A ^ 2) :=
          mul_le_mul_of_nonneg_left hRatioDegreeSmall (by positivity)
        _ = lcnt * (4 * P ^ 2 * theta ^ 2 / A ^ 2) := by ring
        _ ≤ lcnt * (1 / 1600) :=
          mul_le_mul_of_nonneg_left hdegreeCoeff hLpos.le
        _ = lcnt / 1600 := by ring
    have hExceptional : (Lcritical.card : ℝ) + (Lflat.card : ℝ) ≤ lcnt / 400 := by
      calc
        (Lcritical.card : ℝ) + (Lflat.card : ℝ) ≤
            (g.totalDegree : ℝ) ^ 2 + 3 * (g.totalDegree : ℝ) ^ 2 :=
          (add_le_add) hcriticalSq hflatCard
        _ = 4 * (g.totalDegree : ℝ) ^ 2 := by ring
        _ ≤ 4 * (lcnt / 1600) :=
          mul_le_mul_of_nonneg_left hDsqFinal (by norm_num)
        _ = lcnt / 400 := by ring
    have hgoodCardReal : (Lgood.card : ℝ) ≤
        (Lcritical.card : ℝ) + (Lflat.card : ℝ) + (Lplane.card : ℝ) := by
      exact_mod_cast hcoverGoodCard
    have hplaneLower : lcnt / 400 ≤ (Lplane.card : ℝ) := by
      linarith only [hgoodBound, hgoodCardReal, hExceptional]
    let factorSet : Finset (Poly 3) :=
      (UniqueFactorizationMonoid.normalizedFactors g).toFinset
    let linearFactors : Finset (Poly 3) := factorSet.filter (fun q => q.totalDegree = 1)
    have hfactorCount : (linearFactors.card : ℝ) ≤ (g.totalDegree : ℝ) := by
      have hnat : linearFactors.card ≤ factorSet.card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      have hnat' := hnat.trans (aux608_normalizedFactors_card_le_totalDegree g hg)
      exact_mod_cast hnat'
    let Hdefault : Plane 3 := Classical.choose
      (aux608_exists_plane_for_linear_polynomial (MvPolynomial.X (0 : Fin 3)) (by simp))
    let Hlinear : Poly 3 → Plane 3 := fun q =>
      if hq : q.totalDegree = 1 then Classical.choose (aux608_exists_plane_for_linear_polynomial q hq)
      else Hdefault
    have hHlinear (q : Poly 3) (hq : q ∈ linearFactors) (l : Line 3)
        (hl : onPolynomial q l) : l.1 ≤ (Hlinear q).1 := by
      have hqdegree := (Finset.mem_filter.mp hq).2
      simpa [Hlinear, hqdegree] using
        (Classical.choose_spec (aux608_exists_plane_for_linear_polynomial q hqdegree) l hl)
    let PlaneLines : Poly 3 → Finset (Line 3) := fun q =>
      Lplane.filter (fun l => l.1 ≤ (Hlinear q).1)
    have hLplaneSubset : Lplane ⊆ L := by
      exact Finset.Subset.trans (Finset.filter_subset _ _)
        (Finset.Subset.trans (Finset.filter_subset _ _)
          (Finset.filter_subset _ _))
    have hcapPlane (q : Poly 3) (hq : q ∈ linearFactors) :
        ((PlaneLines q).card : ℝ) ≤ B := by
      have hsub : PlaneLines q ⊆ L.filter (fun l => l.1 ≤ (Hlinear q).1) := by
        intro l hl
        rcases Finset.mem_filter.mp hl with ⟨hlplane, hcontained⟩
        exact Finset.mem_filter.mpr ⟨hLplaneSubset hlplane, hcontained⟩
      have hcard : ((PlaneLines q).card : ℝ) ≤
          ((L.filter (fun l => l.1 ≤ (Hlinear q).1)).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub)
      exact hcard.trans (hplane (Hlinear q))
    let PlaneFactorLines : Finset (Line 3) := linearFactors.biUnion PlaneLines
    have hplaneFactorCover : Lplane ⊆ PlaneFactorLines := by
      intro l hl
      rcases Finset.mem_filter.mp hl with ⟨hlgood, hcomponent⟩
      rcases hcomponent with ⟨p, hpdegree, hpdvd, hpon⟩
      have hp0 : p ≠ 0 := by
        intro hpzero
        simp [hpzero] at hpdegree
      have hpirr := aux608_linearPolynomial_irreducible p hpdegree
      obtain ⟨q, hqmem, hAssoc⟩ :=
        UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hg hpirr hpdvd
      have hq0 : q ≠ 0 := by
        intro hqzero
        exact (UniqueFactorizationMonoid.zero_notMem_normalizedFactors g)
          (by simpa [hqzero] using hqmem)
      have hpdegLe : p.totalDegree ≤ q.totalDegree :=
        MvPolynomial.totalDegree_le_of_dvd_of_isDomain hAssoc.dvd hq0
      have hqdegLe : q.totalDegree ≤ p.totalDegree :=
        MvPolynomial.totalDegree_le_of_dvd_of_isDomain hAssoc.symm.dvd hp0
      have hqdegree : q.totalDegree = 1 := by
        have heq : q.totalDegree = p.totalDegree := Nat.le_antisymm hqdegLe hpdegLe
        rw [heq, hpdegree]
      have hqfactor : q ∈ linearFactors := by
        exact Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hqmem, hqdegree⟩
      have hqon : onPolynomial q l := by
        obtain ⟨t, ht⟩ := hAssoc.dvd
        intro x hx
        rw [ht]
        have hpx : MvPolynomial.eval x p = 0 := by
          simpa [evalR] using hpon x hx
        simp only [evalR, MvPolynomial.eval_mul]
        rw [hpx]
        simp
      have hcontained := hHlinear q hqfactor l hqon
      apply Finset.mem_biUnion.mpr
      refine ⟨q, hqfactor, ?_⟩
      exact Finset.mem_filter.mpr ⟨hl, hcontained⟩
    have hplaneFactorNat : Lplane.card ≤ PlaneFactorLines.card :=
      Finset.card_le_card hplaneFactorCover
    have hplaneFactorSum : PlaneFactorLines.card ≤
        ∑ q ∈ linearFactors, (PlaneLines q).card := by
      exact Finset.card_biUnion_le
    have hplaneFactorCount : (Lplane.card : ℝ) ≤
        (g.totalDegree : ℝ) * B := by
      have hcast : ((Lplane.card : ℕ) : ℝ) ≤
          ((∑ q ∈ linearFactors, (PlaneLines q).card : ℕ) : ℝ) := by
        exact_mod_cast hplaneFactorNat.trans hplaneFactorSum
      have hcast' : (Lplane.card : ℝ) ≤
          ∑ q ∈ linearFactors, ((PlaneLines q).card : ℝ) := by
        simpa only [Nat.cast_sum] using hcast
      have hsumCap : (∑ q ∈ linearFactors, ((PlaneLines q).card : ℝ)) ≤
          (linearFactors.card : ℝ) * B := by
        calc
          _ ≤ ∑ q ∈ linearFactors, B := by
            apply Finset.sum_le_sum
            intro q hq
            exact hcapPlane q hq
          _ = (linearFactors.card : ℝ) * B := by simp [mul_comm]
      exact hcast'.trans (hsumCap.trans (mul_le_mul_of_nonneg_right hfactorCount hB))
    have hplaneDegreeBound : (Lplane.card : ℝ) ≤
        2 * P * theta * lcnt ^ 2 * B / (s * kr ^ 3) := by
      calc
        (Lplane.card : ℝ) ≤ (g.totalDegree : ℝ) * B := hplaneFactorCount
        _ ≤ (2 * P * theta * lcnt ^ 2 / (s * kr ^ 3)) * B :=
          mul_le_mul_of_nonneg_right hDsmall hB
        _ = 2 * P * theta * lcnt ^ 2 * B / (s * kr ^ 3) := by ring
    have hplaneMiddle : lcnt / 400 ≤
        (2 * P * theta * lcnt ^ 2 * B) / (s * kr ^ 3) :=
      hplaneLower.trans hplaneDegreeBound
    have hplaneMul := (le_div_iff₀ (mul_pos hspos (pow_pos hkpos 3))).mp hplaneMiddle
    have hplaneCancelDiv : s * kr ^ 3 ≤
        (2 * P * theta * lcnt ^ 2 * B) / (lcnt / 400) := by
      apply (le_div_iff₀ (div_pos hLpos (by norm_num))).2
      calc
        (s * kr ^ 3) * (lcnt / 400) = (lcnt / 400) * (s * kr ^ 3) := by ring
        _ ≤ 2 * P * theta * lcnt ^ 2 * B := hplaneMul
    have hratioCancel :
        (2 * P * theta * lcnt ^ 2 * B) / (lcnt / 400) = 800 * P * theta * lcnt * B := by
      field_simp [ne_of_gt hLpos]
      <;> ring
    have hplaneProduct : s * kr ^ 3 ≤ 800 * P * theta * lcnt * B := by
      rw [hratioCancel] at hplaneCancelDiv
      exact hplaneCancelDiv
    have hmiddleBound : s ≤ 800 * P * theta * lcnt * B / kr ^ 3 :=
      (le_div_iff₀ (pow_pos hkpos 3)).2 hplaneProduct
    have hmiddleNonneg : 0 ≤ lcnt * B / kr ^ 3 := by positivity
    have hCoutBound : 800 * P * theta ≤ Cout := by
      dsimp [Cout]
      exact le_add_of_nonneg_right zero_le_one
    have hlargeConclusion : s ≤ Cout * (lcnt * B / kr ^ 3) := by
      calc
        s ≤ 800 * P * theta * lcnt * B / kr ^ 3 := by
          simpa [mul_div_assoc, mul_assoc] using hmiddleBound
        _ = (800 * P * theta) * (lcnt * B / kr ^ 3) := by ring
        _ ≤ Cout * (lcnt * B / kr ^ 3) :=
          mul_le_mul_of_nonneg_right hCoutBound hmiddleNonneg
    have hCoutLe : Cout ≤ Cfinal := by dsimp [Cfinal]; linarith only [hApos]
    have hmidLe : lcnt * B / kr ^ 3 ≤ targetFinal := by
      have hother : 0 ≤ lcnt ^ ((3 : ℝ) / 2) / kr ^ 2 + lcnt / kr := by
        simpa [target] using htargetNonneg
      dsimp [targetFinal]
      linarith only [hother]
    have hlargeFinal : s ≤ Cfinal * targetFinal := by
      calc
        s ≤ Cout * (lcnt * B / kr ^ 3) := hlargeConclusion
        _ ≤ Cfinal * (lcnt * B / kr ^ 3) :=
          mul_le_mul_of_nonneg_right hCoutLe hmiddleNonneg
        _ ≤ Cfinal * targetFinal :=
          mul_le_mul_of_nonneg_left hmidLe (by positivity)
    simpa [s, lcnt, kr, targetFinal] using hlargeFinal
theorem ci_rich_lines : ∃ C : ℝ, 0 < C ∧
    ∀ (L : Finset (Line 3)) (B : ℝ) (k : ℕ),
      0 ≤ B → planeCap L B → 3 ≤ k →
      FiniteCardBound (richPoints L k) (C *
        ((L.card : ℝ) ^ ((3 : ℝ) / 2) / (k : ℝ) ^ 2 +
          (L.card : ℝ) * B / (k : ℝ) ^ 3 + (L.card : ℝ) / k)) := by
  obtain ⟨C,hC,hUniform⟩ := rich_lines_uniform
  have hU := rich_line_uniformity_remove C hC (by simpa only [richLineBudget] using hUniform)
  refine ⟨2*C,by positivity,?_⟩
  intro L B k hB hcap hk
  simpa only [richLineBudget] using rich_line_tail_bound C hC L B hB
    (fun S j hj hS => hU L S B j hB hcap hj hS) k hk
end DistinctDistances.TrackC
end

-- DistinctDistances.Bridges.CIncidence
noncomputable section
namespace DistinctDistances.Bridges
open scoped BigOperators Classical
noncomputable section
theorem flat_nonempty_of_positive_rank {d k : ℕ}
    (H : AffineSubspace ℝ (TrackC.E d)) (hk : 0 < k)
    (hH : Module.finrank ℝ H.direction = k) : (H : Set (TrackC.E d)).Nonempty := by
  apply (AffineSubspace.nonempty_iff_ne_bot H).mpr
  intro he
  rw [he, AffineSubspace.direction_bot] at hH
  have hzero : Module.finrank ℝ (⊥ : Submodule ℝ (TrackC.E d)) = 0 := by simp
  rw [hzero] at hH
  omega
theorem ci_st_affine : ∃ C : ℝ, 0 < C ∧
    ∀ (d : ℕ) (Q : Finset (TrackC.E d))
      (L : Finset (AffineSubspace ℝ (TrackC.E d))),
      (∀ l ∈ L, Module.finrank ℝ l.direction = 1) →
      (((Q ×ˢ L).filter (fun x => x.1 ∈ x.2)).card : ℝ) ≤
        C * (((Q.card : ℝ) * L.card) ^ ((2 : ℝ) / 3) + Q.card + L.card) := by
  obtain ⟨C, hC, h⟩ := TrackC.ci_st
  refine ⟨C, hC, ?_⟩
  intro d Q L hL
  let pack : {F // F ∈ L} → TrackC.Line d := fun F =>
    ⟨F.val, flat_nonempty_of_positive_rank F.val (by norm_num) (hL F.val F.property),
      hL F.val F.property⟩
  let L' : Finset (TrackC.Line d) := L.attach.image pack
  have hpack : Function.Injective pack := by
    intro F G he
    apply Subtype.ext
    exact congrArg (fun H : TrackC.Line d => H.val) he
  have hcard : L'.card = L.card := by
    dsimp [L']
    rw [Finset.card_image_of_injective _ hpack, Finset.card_attach]
  have hcount (x : TrackC.E d) :
      TrackC.lineMultiplicity L' x = (L.filter (fun l => x ∈ l)).card := by
    unfold TrackC.lineMultiplicity
    symm
    apply Finset.card_bij (fun l hl => pack ⟨l, (Finset.mem_filter.mp hl).1⟩)
    · intro l hl
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨⟨l, (Finset.mem_filter.mp hl).1⟩,
          Finset.mem_attach _ _, rfl⟩, (Finset.mem_filter.mp hl).2⟩
    · intro l hl l' hl' he
      exact congrArg (fun H : TrackC.Line d => H.val) he
    · intro l hl
      obtain ⟨G, hG, he⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hl).1
      refine ⟨G.val, Finset.mem_filter.mpr ⟨G.property, ?_⟩, he⟩
      simpa only [← he] using (Finset.mem_filter.mp hl).2
  have hinc : TrackC.incidences Q L' =
      ((Q ×ˢ L).filter (fun x => x.1 ∈ x.2)).card := by
    simp only [TrackC.incidences, hcount, Finset.card_eq_sum_ones,
      Finset.sum_filter, Finset.sum_product]
  have hbound := h d Q L'
  rw [hinc, hcard, ← Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)] at hbound
  exact hbound
theorem ci_st_rich_real (m : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ (Q : Finset (TrackC.E m)) (L : Finset (AffineSubspace ℝ (TrackC.E m))) (t : ℝ),
      2 ≤ t → (∀ l ∈ L, Module.finrank ℝ l.direction = 1 ∧
        t ≤ ((Q.filter (· ∈ l)).card : ℝ)) →
      (L.card : ℝ) ≤ C * ((Q.card : ℝ) ^ 2 / t ^ 3 + Q.card / t) := by
  obtain ⟨C, hC, h⟩ := TrackC.ci_st_rich
  refine ⟨C, hC, ?_⟩
  intro Q L t ht hL
  let k : ℕ := ⌈t⌉₊
  have htpos : 0 < t := by linarith
  have htk : t ≤ (k : ℝ) := Nat.le_ceil t
  have hk2 : 2 ≤ k := by exact_mod_cast (ht.trans htk)
  obtain ⟨hf, hb⟩ := (h m Q ∅ k hk2).2
  let pack : {F // F ∈ L} → TrackC.Line m := fun F =>
    ⟨F.val, flat_nonempty_of_positive_rank F.val (by norm_num) (hL F.val F.property).1,
      (hL F.val F.property).1⟩
  let L' : Finset (TrackC.Line m) := L.attach.image pack
  have hpack : Function.Injective pack := by
    intro F G he
    apply Subtype.ext
    exact congrArg (fun H : TrackC.Line m => H.val) he
  have hcard : L'.card = L.card := by
    dsimp [L']
    rw [Finset.card_image_of_injective _ hpack, Finset.card_attach]
  have hsub : L' ⊆ hf.toFinset := by
    intro F hF
    obtain ⟨G, hG, rfl⟩ := Finset.mem_image.mp hF
    apply hf.mem_toFinset.mpr
    change (k : ℝ) ≤ (TrackC.pointsOn Q (pack G)).card
    have hocc : ⌈t⌉₊ ≤ (Q.filter (· ∈ G.val)).card :=
      Nat.ceil_le.mpr (hL G.val G.property).2
    exact_mod_cast hocc
  have hcardbound : (L.card : ℝ) ≤ ((TrackC.richLines Q k).ncard : ℝ) := by
    rw [Set.ncard_eq_toFinset_card _ hf, ← hcard]
    exact_mod_cast Finset.card_le_card hsub
  apply hcardbound.trans
  apply hb.trans
  apply mul_le_mul_of_nonneg_left _ hC.le
  apply add_le_add
  · exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (pow_le_pow_left₀ htpos.le htk 3)
  · exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) htpos htk
end
end DistinctDistances.Bridges
end

-- DistinctDistances.TrackD.Inputs
noncomputable section
namespace DistinctDistances
namespace TrackD
open scoped BigOperators
open scoped Classical
noncomputable section
def IsRealLine {m : ℕ} (ℓ : AffineSubspace ℝ (Pt m)) : Prop :=
  Module.finrank ℝ ℓ.direction = 1
def IsRealPlane {m : ℕ} (H : AffineSubspace ℝ (Pt m)) : Prop :=
  Module.finrank ℝ H.direction = 2
def occ {m : ℕ} (Q : Finset (Pt m)) (F : AffineSubspace ℝ (Pt m)) : ℕ :=
  (Q.filter (· ∈ F)).card
def STIncidence (m : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (Q : Finset (Pt m)) (L : Finset (AffineSubspace ℝ (Pt m))),
    (∀ ℓ ∈ L, IsRealLine ℓ) →
      (((Q ×ˢ L).filter (fun x => x.1 ∈ x.2)).card : ℝ) ≤
        C * (((Q.card : ℝ) * L.card) ^ ((2 : ℝ) / 3) + Q.card + L.card)
def STRichLines (m : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (Q : Finset (Pt m)) (L : Finset (AffineSubspace ℝ (Pt m))) (t : ℝ),
    2 ≤ t → (∀ ℓ ∈ L, IsRealLine ℓ ∧ t ≤ occ Q ℓ) →
      (L.card : ℝ) ≤ C * ((Q.card : ℝ) ^ 2 / t ^ 3 + Q.card / t)
def CurveSampleBound (d : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (P : Finset (Pt d)) (Y : AffineVariety d), IsCurve Y →
    (massOn P Y.points : ℝ) ≤ C * (Y.degree : ℝ) * cfgM P
theorem ci_st_incidence (m : ℕ) : STIncidence m := by
  obtain ⟨C, hC, h⟩ := Bridges.ci_st_affine
  exact ⟨C, hC, h m⟩
theorem ci_st_rich (m : ℕ) : STRichLines m := by
  exact Bridges.ci_st_rich_real m
theorem poly_separators_curve (d : ℕ) : CurveSampleBound d := by
  exact Bridges.curve_sample_bound d
end
end TrackD
end DistinctDistances
end

-- DistinctDistances.TrackD.GeoSliceLinear
noncomputable section
namespace DistinctDistances.TrackD.GeoSlice
open scoped Classical
open Finset
noncomputable section
variable {d m : ℕ}
theorem affine_nonempty (F : AffineSubspace ℝ (Pt d)) (hF : F.direction ≠ ⊥) :
    (F : Set (Pt d)).Nonempty := by
  by_contra hn
  apply hF
  apply AffineSubspace.direction_eq_bot_iff.mpr
  rw [Set.not_nonempty_iff_eq_empty.mp hn]
  exact Set.subsingleton_empty
theorem intersection_rank_lt (F G : AffineSubspace ℝ (Pt d)) (r : ℕ) (hr : 0 < r)
    (hF : Module.finrank ℝ F.direction = r) (hG : Module.finrank ℝ G.direction = r)
    (hFG : F ≠ G) : Module.finrank ℝ (F ⊓ G).direction < r := by
  by_cases hne : ((F ⊓ G) : Set (Pt d)).Nonempty
  · have hleF : (F ⊓ G).direction ≤ F.direction := AffineSubspace.direction_le inf_le_left
    have hleG : (F ⊓ G).direction ≤ G.direction := AffineSubspace.direction_le inf_le_right
    have hle := Submodule.finrank_mono hleF
    rw [hF] at hle
    by_contra! hn
    have he : Module.finrank ℝ (F ⊓ G).direction = r := le_antisymm hle hn
    have heF := Submodule.eq_of_le_of_finrank_eq hleF (he.trans hF.symm)
    have heG := Submodule.eq_of_le_of_finrank_eq hleG (he.trans hG.symm)
    have hIF := AffineSubspace.eq_of_direction_eq_of_nonempty_of_le heF hne inf_le_left
    have hIG := AffineSubspace.eq_of_direction_eq_of_nonempty_of_le heG hne inf_le_right
    exact hFG (hIF.symm.trans hIG)
  · have hs : ((F ⊓ G) : Set (Pt d)).Subsingleton := by
      rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact Set.subsingleton_empty
    rw [AffineSubspace.direction_eq_bot_iff.mpr hs, finrank_bot]
    exact hr
theorem line_intersection_subsingleton (F G : AffineSubspace ℝ (Pt d))
    (hF : IsRealLine F) (hG : IsRealLine G) (hFG : F ≠ G) :
    ((F ⊓ G) : Set (Pt d)).Subsingleton := by
  have hr := intersection_rank_lt F G 1 (by omega) hF hG hFG
  have hd : (F ⊓ G).direction = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  exact AffineSubspace.direction_eq_bot_iff.mp hd
theorem finite_functional (S : Finset (Submodule ℝ (Pt d))) :
    ∃ φ : Module.Dual ℝ (Pt d), ∀ W ∈ S, W ≠ ⊥ → ∃ v ∈ W, φ v ≠ 0 := by
  let T := S.filter (· ≠ ⊥)
  have hex : ∀ W : T, ∃ v ∈ (W.val : Submodule ℝ (Pt d)), v ≠ 0 := by
    intro W
    exact (Submodule.ne_bot_iff W.val).mp (mem_filter.mp W.property).2
  let v : T → Pt d := fun W => (hex W).choose
  have hv : ∀ W : T, v W ≠ 0 := fun W => (hex W).choose_spec.2
  obtain ⟨φ, hφ⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ) v hv
  refine ⟨φ, ?_⟩
  intro W hW hW0
  let w : T := ⟨W, mem_filter.mpr ⟨hW, hW0⟩⟩
  exact ⟨v w, (hex w).choose_spec.1, hφ w⟩
theorem inf_ker_rank (φ : Module.Dual ℝ (Pt d)) (W : Submodule ℝ (Pt d))
    (hw : ∃ v ∈ W, φ v ≠ 0) :
    Module.finrank ℝ ↥(W ⊓ LinearMap.ker φ) + 1 = Module.finrank ℝ W := by
  have hf : φ.domRestrict W ≠ 0 := by
    intro he
    obtain ⟨v, hv, hφ⟩ := hw
    have hz := congrArg (fun f : W →ₗ[ℝ] ℝ => f ⟨v,hv⟩) he
    exact hφ hz
  have hr := Module.Dual.finrank_ker_add_one_of_ne_zero hf
  have he : Module.finrank ℝ ↥(W ⊓ LinearMap.ker φ) =
      Module.finrank ℝ (LinearMap.ker (φ.domRestrict W)) := by
    change Module.finrank ℝ ↥(W ⊓ LinearMap.ker φ) =
      Module.finrank ℝ ((LinearMap.ker φ).comap W.subtype)
    rw [← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]
  rw [he]
  exact hr
theorem inf_ker_bot (φ : Module.Dual ℝ (Pt d)) (W : Submodule ℝ (Pt d))
    (hr : Module.finrank ℝ W ≤ 1) (hw : W ≠ ⊥ → ∃ v ∈ W, φ v ≠ 0) :
    W ⊓ LinearMap.ker φ = ⊥ := by
  by_cases hW : W = ⊥
  · simp [hW]
  · apply Submodule.finrank_eq_zero.mp
    have h := inf_ker_rank φ W (hw hW)
    omega
def level (φ : Module.Dual ℝ (Pt d)) (t : ℝ) (u : Pt d) : AffineSubspace ℝ (Pt d) :=
  AffineSubspace.mk' (t • u) (LinearMap.ker φ)
theorem level_mem (φ : Module.Dual ℝ (Pt d)) (t : ℝ) (u : Pt d) (hu : φ u = 1) (x : Pt d) :
    x ∈ level φ t u ↔ φ x = t := by
  simp only [level, AffineSubspace.mem_mk', vsub_eq_sub, LinearMap.mem_ker,
    map_sub, map_smul, smul_eq_mul, hu, mul_one, sub_eq_zero]
theorem level_direction (φ : Module.Dual ℝ (Pt d)) (t : ℝ) (u : Pt d) :
    (level φ t u).direction = LinearMap.ker φ := AffineSubspace.direction_mk' _ _
theorem slice_nonempty (φ : Module.Dual ℝ (Pt d)) (t : ℝ) (u : Pt d) (hu : φ u = 1)
    (F : AffineSubspace ℝ (Pt d)) (hF : (F : Set (Pt d)).Nonempty)
    (hw : ∃ v ∈ F.direction, φ v ≠ 0) : ((F ⊓ level φ t u) : Set (Pt d)).Nonempty := by
  obtain ⟨a, ha⟩ := hF
  obtain ⟨v, hv, hφ⟩ := hw
  refine ⟨((t-φ a)/φ v) • v + a, ?_⟩
  apply (AffineSubspace.mem_inf_iff _ _ _).mpr
  refine ⟨AffineSubspace.vadd_mem_of_mem_direction (F.direction.smul_mem _ hv) ha, ?_⟩
  rw [level_mem φ t u hu]
  simp only [map_add, map_smul, smul_eq_mul]
  field_simp
  ring
theorem slice_direction (φ : Module.Dual ℝ (Pt d)) (t : ℝ) (u : Pt d)
    (F : AffineSubspace ℝ (Pt d)) (hne : ((F ⊓ level φ t u) : Set (Pt d)).Nonempty) :
    (F ⊓ level φ t u).direction = F.direction ⊓ LinearMap.ker φ := by
  obtain ⟨a, ha⟩ := hne
  rw [AffineSubspace.direction_inf_of_mem_inf ha, level_direction]
def projection (φ : Module.Dual ℝ (Pt d)) (u : Pt d) (hu : φ u = 1) :
    Pt d →ₗ[ℝ] LinearMap.ker φ where
  toFun x := ⟨x - φ x • u, by simp [LinearMap.mem_ker, hu]⟩
  map_add' x y := by
    apply Subtype.ext
    simp only [map_add, add_smul, Submodule.coe_add]
    abel
  map_smul' s x := by
    apply Subtype.ext
    simp only [map_smul, smul_eq_mul, Submodule.coe_smul, smul_sub, smul_smul, RingHom.id_apply]
def coords (φ : Module.Dual ℝ (Pt d)) (u : Pt d) (hu : φ u = 1)
    (e : LinearMap.ker φ ≃ₗ[ℝ] Pt m) : Pt d →ₗ[ℝ] Pt m :=
  e.toLinearMap.comp (projection φ u hu)
theorem coords_injective_level (φ : Module.Dual ℝ (Pt d)) (t : ℝ) (u : Pt d) (hu : φ u = 1)
    (e : LinearMap.ker φ ≃ₗ[ℝ] Pt m) :
    Set.InjOn (coords φ u hu e) (level φ t u : Set (Pt d)) := by
  intro x hx y hy h
  have he := congrArg Subtype.val (e.injective h)
  change x-φ x • u = y-φ y • u at he
  rw [(level_mem φ t u hu x).mp hx, (level_mem φ t u hu y).mp hy] at he
  exact (sub_left_inj).mp he
theorem coords_injective_ker (φ : Module.Dual ℝ (Pt d)) (u : Pt d) (hu : φ u = 1)
    (e : LinearMap.ker φ ≃ₗ[ℝ] Pt m) :
    Set.InjOn (coords φ u hu e) (LinearMap.ker φ : Set (Pt d)) := by
  intro x hx y hy h
  have he := congrArg Subtype.val (e.injective h)
  change x-φ x • u = y-φ y • u at he
  rw [LinearMap.mem_ker.mp hx, LinearMap.mem_ker.mp hy] at he
  simpa using he
theorem rank_map (f : Pt d →ₗ[ℝ] Pt m) (W : Submodule ℝ (Pt d))
    (hf : Set.InjOn f (W : Set (Pt d))) :
    Module.finrank ℝ (W.map f) = Module.finrank ℝ W := by
  have hi : Function.Injective (f.domRestrict W) := by
    intro x y he
    exact Subtype.ext (hf x.property y.property he)
  have he : LinearMap.range (f.domRestrict W) = W.map f := by
    ext y
    simp only [LinearMap.mem_range, Submodule.mem_map]
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨x.val, x.property, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x,hx⟩, rfl⟩
  rw [← he]
  exact LinearMap.finrank_range_of_inj hi
theorem map_injective_on_level (φ : Module.Dual ℝ (Pt d)) (t : ℝ) (u : Pt d) (hu : φ u = 1)
    (e : LinearMap.ker φ ≃ₗ[ℝ] Pt m) (F G : AffineSubspace ℝ (Pt d))
    (hF : F ≤ level φ t u) (hG : G ≤ level φ t u)
    (h : F.map (coords φ u hu e).toAffineMap = G.map (coords φ u hu e).toAffineMap) : F = G := by
  have hi := coords_injective_level φ t u hu e
  apply le_antisymm
  · intro x hx
    have hm : coords φ u hu e x ∈ G.map (coords φ u hu e).toAffineMap :=
      h ▸ AffineSubspace.mem_map_of_mem (coords φ u hu e).toAffineMap hx
    obtain ⟨y, hy, he⟩ := AffineSubspace.mem_map.mp hm
    have he' : y = x := hi (hG hy) (hF hx) he
    exact he' ▸ hy
  · intro x hx
    have hm : coords φ u hu e x ∈ F.map (coords φ u hu e).toAffineMap :=
      h.symm ▸ AffineSubspace.mem_map_of_mem (coords φ u hu e).toAffineMap hx
    obtain ⟨y, hy, he⟩ := AffineSubspace.mem_map.mp hm
    have he' : y = x := hi (hF hy) (hG hx) he
    exact he' ▸ hy
end
end DistinctDistances.TrackD.GeoSlice
end

-- DistinctDistances.TrackD.GeoSliceArrangement
noncomputable section
namespace DistinctDistances.TrackD.GeoSlice
open scoped Classical
open Finset
noncomputable section
variable {d : ℕ}
theorem direction_ne_bot_of_rank (F : AffineSubspace ℝ (Pt d)) (r : ℕ)
    (hr : 0 < r) (hF : Module.finrank ℝ F.direction = r) : F.direction ≠ ⊥ := by
  intro he
  rw [he, finrank_bot] at hF
  omega
theorem good_functional (L H : Finset (AffineSubspace ℝ (Pt d))) :
    ∃ φ : Module.Dual ℝ (Pt d),
      (∀ F ∈ L, F.direction ≠ ⊥ → ∃ v ∈ F.direction, φ v ≠ 0) ∧
      (∀ F ∈ H, F.direction ≠ ⊥ → ∃ v ∈ F.direction, φ v ≠ 0) ∧
      (∀ F ∈ H, ∀ G ∈ H, F ≠ G → (F ⊓ G).direction ≠ ⊥ →
        ∃ v ∈ (F ⊓ G).direction, φ v ≠ 0) := by
  let S := (L.image AffineSubspace.direction ∪ H.image AffineSubspace.direction) ∪
    (((H ×ˢ H).filter (fun FG => FG.1 ≠ FG.2)).image (fun FG => (FG.1 ⊓ FG.2).direction))
  obtain ⟨φ, hφ⟩ := finite_functional S
  refine ⟨φ, ?_, ?_, ?_⟩
  · intro F hF
    apply hφ
    exact mem_union_left _ (mem_union_left _ (mem_image_of_mem _ hF))
  · intro F hF
    apply hφ
    exact mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hF))
  · intro F hF G hG hFG
    apply hφ
    exact mem_union_right _ (mem_image.mpr ⟨(F,G), mem_filter.mpr
      ⟨mem_product.mpr ⟨hF,hG⟩,hFG⟩, rfl⟩)
def point (F : AffineSubspace ℝ (Pt d)) : Pt d :=
  if h : (F : Set (Pt d)).Nonempty then h.choose else 0
theorem point_mem (F : AffineSubspace ℝ (Pt d)) (h : (F : Set (Pt d)).Nonempty) : point F ∈ F := by
  simp only [point, dif_pos h]
  exact h.choose_spec
def badOffsets (φ : Module.Dual ℝ (Pt d)) (L : Finset (AffineSubspace ℝ (Pt d))) : Finset ℝ :=
  ((L ×ˢ L).filter (fun FG => FG.1 ≠ FG.2 ∧
    ((FG.1 ⊓ FG.2) : Set (Pt d)).Nonempty)).image (fun FG => φ (point (FG.1 ⊓ FG.2)))
theorem offset_avoids_intersection (φ : Module.Dual ℝ (Pt d)) (t : ℝ)
    (L : Finset (AffineSubspace ℝ (Pt d))) (hL : ∀ F ∈ L, IsRealLine F)
    (ht : t ∉ badOffsets φ L) (F G : AffineSubspace ℝ (Pt d)) (hF : F ∈ L) (hG : G ∈ L)
    (hFG : F ≠ G) (x : Pt d) (hxF : x ∈ F) (hxG : x ∈ G) : φ x ≠ t := by
  intro he
  have hx : x ∈ F ⊓ G := ⟨hxF,hxG⟩
  have hne : ((F ⊓ G) : Set (Pt d)).Nonempty := ⟨x,hx⟩
  have hpoint : point (F ⊓ G) = x :=
    line_intersection_subsingleton F G (hL F hF) (hL G hG) hFG (point_mem (F ⊓ G) hne) hx
  apply ht
  exact mem_image.mpr ⟨(F,G), mem_filter.mpr ⟨mem_product.mpr ⟨hF,hG⟩,hFG,hne⟩,
    by rw [hpoint, he]⟩
theorem slice_point_mem (φ : Module.Dual ℝ (Pt d)) (t : ℝ) (u : Pt d) (hu : φ u = 1)
    (F : AffineSubspace ℝ (Pt d)) (hF : IsRealLine F)
    (hw : ∃ v ∈ F.direction, φ v ≠ 0) :
    point (F ⊓ level φ t u) ∈ F ∧ point (F ⊓ level φ t u) ∈ level φ t u := by
  have hne := slice_nonempty φ t u hu F
    (affine_nonempty F (direction_ne_bot_of_rank F 1 (by omega) hF)) hw
  exact point_mem (F ⊓ level φ t u) hne
theorem slice_points_injective (φ : Module.Dual ℝ (Pt d)) (t : ℝ) (u : Pt d) (hu : φ u = 1)
    (L : Finset (AffineSubspace ℝ (Pt d))) (hL : ∀ F ∈ L, IsRealLine F)
    (hw : ∀ F ∈ L, ∃ v ∈ F.direction, φ v ≠ 0) (ht : t ∉ badOffsets φ L) :
    Set.InjOn (fun F => point (F ⊓ level φ t u)) (L : Set (AffineSubspace ℝ (Pt d))) := by
  intro F hF G hG he
  change point (F ⊓ level φ t u) = point (G ⊓ level φ t u) at he
  by_contra hFG
  have hpF := slice_point_mem φ t u hu F (hL F hF) (hw F hF)
  have hpG := slice_point_mem φ t u hu G (hL G hG) (hw G hG)
  have hz := offset_avoids_intersection φ t L hL ht F G hF hG hFG
    (point (F ⊓ level φ t u)) hpF.1 (he.symm ▸ hpG.1)
  exact hz ((level_mem φ t u hu _).mp hpF.2)
theorem slice_plane_rank (φ : Module.Dual ℝ (Pt d)) (t : ℝ) (u : Pt d) (hu : φ u = 1)
    (F : AffineSubspace ℝ (Pt d)) (hF : IsRealPlane F)
    (hw : ∃ v ∈ F.direction, φ v ≠ 0) : IsRealLine (F ⊓ level φ t u) := by
  have hne := slice_nonempty φ t u hu F
    (affine_nonempty F (direction_ne_bot_of_rank F 2 (by omega) hF)) hw
  unfold IsRealLine
  rw [slice_direction φ t u F hne]
  have hr := inf_ker_rank φ F.direction hw
  change Module.finrank ℝ F.direction = 2 at hF
  omega
theorem slice_planes_injective (φ : Module.Dual ℝ (Pt d)) (t : ℝ) (u : Pt d) (hu : φ u = 1)
    (H : Finset (AffineSubspace ℝ (Pt d))) (hH : ∀ F ∈ H, IsRealPlane F)
    (hw : ∀ F ∈ H, ∃ v ∈ F.direction, φ v ≠ 0)
    (hi : ∀ F ∈ H, ∀ G ∈ H, F ≠ G → (F ⊓ G).direction ≠ ⊥ →
      ∃ v ∈ (F ⊓ G).direction, φ v ≠ 0) :
    Set.InjOn (fun F => F ⊓ level φ t u) (H : Set (AffineSubspace ℝ (Pt d))) := by
  intro F hF G hG he
  change F ⊓ level φ t u = G ⊓ level φ t u at he
  by_contra hFG
  have hr := intersection_rank_lt F G 2 (by omega) (hH F hF) (hH G hG) hFG
  have hk := inf_ker_bot φ (F ⊓ G).direction (by omega) (hi F hF G hG hFG)
  have hle : F ⊓ level φ t u ≤ F ⊓ G := le_inf inf_le_left (by rw [he]; exact inf_le_left)
  have hd : (F ⊓ level φ t u).direction ≤ (F ⊓ G).direction ⊓ LinearMap.ker φ := by
    refine le_inf (AffineSubspace.direction_le hle) ?_
    have h := AffineSubspace.direction_le (show F ⊓ level φ t u ≤ level φ t u from inf_le_right)
    rwa [level_direction] at h
  rw [hk] at hd
  have hzero : (F ⊓ level φ t u).direction = ⊥ := eq_bot_iff.mpr hd
  have hrank := slice_plane_rank φ t u hu F (hH F hF) (hw F hF)
  unfold IsRealLine at hrank
  rw [hzero, finrank_bot] at hrank
  omega
end
end DistinctDistances.TrackD.GeoSlice
end

-- DistinctDistances.TrackD.GeoLinePlaneGeometry
noncomputable section
namespace DistinctDistances.TrackD.GeoLinePlane
open scoped BigOperators Classical
open Finset
noncomputable section
variable {d : ℕ}
theorem card_two {α : Type*} [DecidableEq α] (s : Finset α)
    (h : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, x ≠ y → z = x ∨ z = y) : s.card ≤ 2 := by
  by_contra! hn
  obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := two_lt_card_iff.mp hn
  exact (h x hx y hy z hz hxy).elim (fun he => hxz he.symm) (fun he => hyz he.symm)
theorem line_params (ℓ : AffineSubspace ℝ (Pt d)) (hℓ : IsRealLine ℓ)
    (a : Pt d) (ha : a ∈ ℓ) :
    ∃ v : Pt d, v ≠ 0 ∧ ∀ x : Pt d, x ∈ ℓ ↔ ∃ t : ℝ, x = a + t • v := by
  obtain ⟨e⟩ := Module.nonempty_linearEquiv_of_finrank_eq_one
    (R := ℝ) (M := ℓ.direction) hℓ
  let w : ℓ.direction := e 1
  have hw : w ≠ 0 := by
    intro hz
    exact one_ne_zero (e.injective (hz.trans e.map_zero.symm))
  refine ⟨w.val, fun hz => hw (Subtype.ext hz), ?_⟩
  intro x
  rw [← AffineSubspace.vsub_right_mem_direction_iff_mem ha x]
  change (x - a ∈ ℓ.direction) ↔ ∃ t : ℝ, x = a + t • w.val
  constructor
  · intro hx
    let u : ℓ.direction := ⟨x-a, hx⟩
    have ht : e.symm u • w = u := by
      dsimp only [w]
      rw [← e.map_smul, smul_eq_mul, mul_one, e.apply_symm_apply]
    refine ⟨e.symm u, ?_⟩
    have he := congrArg Subtype.val ht
    change e.symm u • w.val = x-a at he
    rw [he]; abel
  · rintro ⟨t, rfl⟩
    rw [add_sub_cancel_left]
    exact ℓ.direction.smul_mem t w.property
theorem line_nonempty (ℓ : AffineSubspace ℝ (Pt d)) (hℓ : IsRealLine ℓ) :
    (ℓ : Set (Pt d)).Nonempty := by
  by_contra hn
  have hs : (ℓ : Set (Pt d)).Subsingleton := by
    rw [Set.not_nonempty_iff_eq_empty.mp hn]; exact Set.subsingleton_empty
  have he := AffineSubspace.direction_eq_bot_iff.mpr hs
  unfold IsRealLine at hℓ
  rw [he, finrank_bot] at hℓ
  omega
theorem line_distance_fiber (s : Finset (Pt d)) (ℓ : AffineSubspace ℝ (Pt d))
    (hℓ : IsRealLine ℓ) (hs : ∀ x ∈ s, x ∈ ℓ) (c : Pt d) (r : ℝ) :
    (s.filter (fun x => dist x c = r)).card ≤ 2 := by
  apply card_two
  intro x hx y hy z hz hxy
  obtain ⟨hxS, hxD⟩ := mem_filter.mp hx
  obtain ⟨hyS, hyD⟩ := mem_filter.mp hy
  obtain ⟨hzS, hzD⟩ := mem_filter.mp hz
  obtain ⟨v, hv, hp⟩ := line_params ℓ hℓ x (hs x hxS)
  obtain ⟨t, rfl⟩ := (hp y).mp (hs y hyS)
  obtain ⟨u, rfl⟩ := (hp z).mp (hs z hzS)
  have ht : t ≠ 0 := by intro he; simp [he] at hxy
  have hd (k : ℝ) : dist (x+k • v) c = dist x c ↔
      k = 0 ∨ k = -2 * inner ℝ v (x-c) / inner ℝ v v := by
    simpa only [vadd_eq_add, vsub_eq_sub, add_comm] using
      EuclideanGeometry.dist_smul_vadd_eq_dist x c hv k
  have ht' := ((hd t).mp (hyD.trans hxD.symm)).resolve_left ht
  rcases (hd u).mp (hzD.trans hxD.symm) with hu | hu
  · left; simp [hu]
  · right; rw [hu, ht']
theorem plane_distance_fiber (s : Finset (Pt d)) (H : AffineSubspace ℝ (Pt d))
    (hH : IsRealPlane H) (hs : ∀ x ∈ s, x ∈ H) (a b : Pt d)
    (ha : a ∈ H) (hb : b ∈ H) (hab : a ≠ b) (r t : ℝ) :
    (s.filter (fun x => dist x a = r ∧ dist x b = t)).card ≤ 2 := by
  apply card_two
  intro x hx y hy z hz hxy
  obtain ⟨hxS, hxD, hxE⟩ := mem_filter.mp hx
  obtain ⟨hyS, hyD, hyE⟩ := mem_filter.mp hy
  obtain ⟨hzS, hzD, hzE⟩ := mem_filter.mp hz
  exact EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_mem_of_finrank_eq_two
    hH ha hb (hs x hxS) (hs y hyS) (hs z hzS) hab hxy hxD hyD hzD hxE hyE hzE
def distances (P : Finset (Pt d)) : Finset ℝ := insert 0 (distanceSet P)
theorem mem_distances (P : Finset (Pt d)) {x y : Pt d} (hx : x ∈ P) (hy : y ∈ P) :
    dist x y ∈ distances P := by
  by_cases h : x = y
  · simp [distances, h]
  · exact mem_insert_of_mem (mem_image.mpr ⟨(x,y), mem_offDiag.mpr ⟨hx, hy, h⟩, rfl⟩)
theorem distances_card (P : Finset (Pt d)) : (distances P).card = distinctDistances P + 1 := by
  apply card_insert_of_notMem
  rintro h
  obtain ⟨⟨x,y⟩, hxy, he⟩ := mem_image.mp h
  exact (mem_offDiag.mp hxy).2.2 (dist_eq_zero.mp he)
theorem distances_card_real (P : Finset (Pt d)) : ((distances P).card : ℝ) = cfgM P := by
  rw [distances_card, Nat.cast_add, Nat.cast_one]; rfl
theorem line_card (P : Finset (Pt d)) (ℓ : AffineSubspace ℝ (Pt d)) (hℓ : IsRealLine ℓ) :
    (occ P ℓ : ℝ) ≤ 2 * cfgM P := by
  let A := P.filter (· ∈ ℓ)
  by_cases hA : A.Nonempty
  · obtain ⟨a, ha⟩ := hA
    have hn : A.card ≤ 2 * (distances P).card :=
      card_le_mul_card_image_of_maps_to
        (fun x hx => mem_distances P (mem_filter.mp hx).1 (mem_filter.mp ha).1) 2
        (fun r _ => line_distance_fiber A ℓ hℓ (fun x hx => (mem_filter.mp hx).2) a r)
    have hr : (A.card : ℝ) ≤ 2 * ((distances P).card : ℝ) := by exact_mod_cast hn
    change (A.card : ℝ) ≤ _
    simpa only [distances_card_real] using hr
  · have he : A = ∅ := not_nonempty_iff_eq_empty.mp hA
    change (A.card : ℝ) ≤ _
    rw [he, card_empty, Nat.cast_zero]
    have hM : 0 ≤ cfgM P := by unfold cfgM; positivity
    positivity
theorem plane_card (P : Finset (Pt d)) (H : AffineSubspace ℝ (Pt d)) (hH : IsRealPlane H) :
    (occ P H : ℝ) ≤ 2 * cfgM P ^ 2 := by
  let Q := P.filter (· ∈ H)
  by_cases hQ : Q.card ≤ 1
  · have hM : 1 ≤ cfgM P := by
      unfold cfgM
      have := Nat.cast_nonneg (α := ℝ) (distinctDistances P)
      linarith
    have hn : (Q.card : ℝ) ≤ 1 := by exact_mod_cast hQ
    change (Q.card : ℝ) ≤ _
    nlinarith
  · obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (lt_of_not_ge hQ)
    have hn : Q.card ≤ 2 * ((distances P) ×ˢ (distances P)).card := by
      apply card_le_mul_card_image_of_maps_to (f := fun x => (dist x a, dist x b))
        (fun x hx => mem_product.mpr ⟨mem_distances P (mem_filter.mp hx).1 (mem_filter.mp ha).1,
          mem_distances P (mem_filter.mp hx).1 (mem_filter.mp hb).1⟩) 2
      intro rt _
      rcases rt with ⟨r,t⟩
      simpa only [Prod.mk.injEq] using plane_distance_fiber Q H hH
        (fun x hx => (mem_filter.mp hx).2) a b (mem_filter.mp ha).2 (mem_filter.mp hb).2
        hab r t
    rw [card_product] at hn
    have hr : (Q.card : ℝ) ≤ 2 * ((distances P).card : ℝ) ^ 2 := by
      exact_mod_cast (by simpa only [pow_two] using hn)
    change (Q.card : ℝ) ≤ _
    simpa only [distances_card_real] using hr
def vec (u v : ℝ) : Pt 2 := WithLp.toLp 2 ![u,v]
def lift (a v x : Pt d) : Pt 2 := vec (inner ℝ v (x-a)) (dist x a ^ 2)
theorem dist_param (a v x : Pt d) (t : ℝ) :
    dist x (a+t • v) ^ 2 = dist x a ^ 2 - 2*t*inner ℝ v (x-a) + t^2*‖v‖^2 := by
  have he : x-(a+t • v) = (x-a)-t • v := by abel
  rw [dist_eq_norm, he, norm_sub_sq_real, dist_eq_norm, inner_smul_right,
    real_inner_comm (x-a) v, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring
def liftedLine (t k : ℝ) : AffineSubspace ℝ (Pt 2) :=
  AffineSubspace.mk' (vec 0 k) (ℝ ∙ vec 1 (2*t))
theorem liftedLine_mem (t k : ℝ) (z : Pt 2) :
    z ∈ liftedLine t k ↔ z 1 - 2*t*z 0 = k := by
  simp only [liftedLine, AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨s, hs⟩
    have h0 := congrArg (fun z : Pt 2 => z 0) hs
    have h1 := congrArg (fun z : Pt 2 => z 1) hs
    simp [vec] at h0 h1
    rw [h0] at h1
    nlinarith
  · intro hz
    refine ⟨z 0, ?_⟩
    ext i
    fin_cases i <;> simp [vec] <;> linarith
theorem liftedLine_line (t k : ℝ) : IsRealLine (liftedLine t k) := by
  unfold IsRealLine liftedLine
  rw [AffineSubspace.direction_mk']
  apply finrank_span_singleton
  intro hz
  have h := congrArg (fun z : Pt 2 => z 0) hz
  simp [vec] at h
theorem liftedLine_injective {t k u l : ℝ} (h : liftedLine t k = liftedLine u l) : t = u ∧ k = l := by
  have h0 : vec 0 k ∈ liftedLine u l := by
    rw [← h]; exact AffineSubspace.self_mem_mk' _ _
  have h1 : vec 1 (k+2*t) ∈ liftedLine u l := by
    rw [← h, liftedLine_mem]; simp [vec]
  rw [liftedLine_mem] at h0 h1
  simp [vec] at h0 h1
  constructor <;> linarith
theorem lift_incidence (a v x : Pt d) (t : ℝ) :
    lift a v x ∈ liftedLine t (dist x (a+t • v)^2-t^2*‖v‖^2) := by
  rw [liftedLine_mem, dist_param]
  simp [lift, vec]
theorem lift_eq_dist (a v x y : Pt d) (h : lift a v x = lift a v y) (t : ℝ) :
    dist x (a+t • v) = dist y (a+t • v) := by
  have h0 := congrArg (fun z : Pt 2 => z 0) h
  have h1 := congrArg (fun z : Pt 2 => z 1) h
  change inner ℝ v (x-a) = inner ℝ v (y-a) at h0
  change dist x a ^ 2 = dist y a ^ 2 at h1
  have he : dist x (a+t • v)^2 = dist y (a+t • v)^2 := by rw [dist_param, dist_param, h0, h1]
  nlinarith [dist_nonneg (x := x) (y := a+t • v), dist_nonneg (x := y) (y := a+t • v)]
theorem lift_fiber (Q : Finset (Pt d)) (H : AffineSubspace ℝ (Pt d)) (hH : IsRealPlane H)
    (hQ : ∀ x ∈ Q, x ∈ H) (a v : Pt d) (ha : a ∈ H) (hb : a+v ∈ H) (hv : v ≠ 0)
    (z : Pt 2) : (Q.filter (fun x => lift a v x = z)).card ≤ 2 := by
  apply card_two
  intro x hx y hy w hw hxy
  obtain ⟨hxQ, hxZ⟩ := mem_filter.mp hx
  obtain ⟨hyQ, hyZ⟩ := mem_filter.mp hy
  obtain ⟨hwQ, hwZ⟩ := mem_filter.mp hw
  have hya := lift_eq_dist a v y x (hyZ.trans hxZ.symm) 0
  have hwa := lift_eq_dist a v w x (hwZ.trans hxZ.symm) 0
  have hyb := lift_eq_dist a v y x (hyZ.trans hxZ.symm) 1
  have hwb := lift_eq_dist a v w x (hwZ.trans hxZ.symm) 1
  simp only [zero_smul, add_zero, one_smul] at hya hwa hyb hwb
  exact EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_mem_of_finrank_eq_two
    hH ha hb (hQ x hxQ) (hQ y hyQ) (hQ w hwQ)
    (by intro he; apply hv; have := add_left_cancel (he.symm.trans (add_zero a).symm); exact this)
    hxy rfl hya hwa rfl hyb hwb
end
end DistinctDistances.TrackD.GeoLinePlane
end

-- DistinctDistances.TrackD.GeoSlice
noncomputable section
namespace DistinctDistances.TrackD.GeoSlice
open scoped Classical
open Finset
noncomputable section
theorem slice_incidence (d : ℕ) (hd : 3 ≤ d) (hST : STIncidence (d-1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L H : Finset (AffineSubspace ℝ (Pt d))),
      (∀ F ∈ L, IsRealLine F) → (∀ F ∈ H, IsRealPlane F) →
      (((L ×ˢ H).filter (fun FG => FG.1 ≤ FG.2)).card : ℝ) ≤
        C * (((L.card : ℝ)*H.card)^((2 : ℝ)/3)+L.card+H.card) := by
  obtain ⟨C, hC, hST⟩ := hST
  refine ⟨C, hC, ?_⟩
  intro L H hL hH
  by_cases hLne : L.Nonempty
  swap
  · have hLe : L = ∅ := not_nonempty_iff_eq_empty.mp hLne
    have hzero : ((L ×ˢ H).filter (fun FG => FG.1 ≤ FG.2)).card = 0 := by simp [hLe]
    rw [hzero, Nat.cast_zero]
    positivity
  obtain ⟨F₀, hF₀⟩ := hLne
  obtain ⟨φ, hφL, hφH, hφI⟩ := good_functional L H
  have hLT : ∀ F ∈ L, ∃ v ∈ F.direction, φ v ≠ 0 := by
    intro F hF
    exact hφL F hF (direction_ne_bot_of_rank F 1 (by omega) (hL F hF))
  have hHT : ∀ F ∈ H, ∃ v ∈ F.direction, φ v ≠ 0 := by
    intro F hF
    exact hφH F hF (direction_ne_bot_of_rank F 2 (by omega) (hH F hF))
  have hφ : φ ≠ 0 := by
    intro he
    obtain ⟨v, -, hv⟩ := hLT F₀ hF₀
    apply hv
    rw [he]; rfl
  obtain ⟨u, hu⟩ := LinearMap.surjective hφ (1 : ℝ)
  obtain ⟨t, ht⟩ := (badOffsets φ L).exists_notMem
  have hdim := Module.Dual.finrank_ker_add_one_of_ne_zero hφ
  have hedim : Module.finrank ℝ (LinearMap.ker φ) = Module.finrank ℝ (Pt (d-1)) := by
    simp only [Pt, finrank_euclideanSpace, Fintype.card_fin] at hdim ⊢
    omega
  obtain ⟨e⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq hedim
  let g := coords φ u hu e
  let a : AffineSubspace ℝ (Pt d) → Pt (d-1) := fun F => g (point (F ⊓ level φ t u))
  let b : AffineSubspace ℝ (Pt d) → AffineSubspace ℝ (Pt (d-1)) :=
    fun F => (F ⊓ level φ t u).map g.toAffineMap
  have hpoints := slice_points_injective φ t u hu L hL hLT ht
  have hplanes := slice_planes_injective φ t u hu H hH hHT hφI
  have hglevel := coords_injective_level φ t u hu e
  have ha : Set.InjOn a (L : Set (AffineSubspace ℝ (Pt d))) := by
    intro F hF G hG he
    apply hpoints hF hG
    exact hglevel (slice_point_mem φ t u hu F (hL F hF) (hLT F hF)).2
      (slice_point_mem φ t u hu G (hL G hG) (hLT G hG)).2 he
  have hb : Set.InjOn b (H : Set (AffineSubspace ℝ (Pt d))) := by
    intro F hF G hG he
    apply hplanes hF hG
    exact map_injective_on_level φ t u hu e (F ⊓ level φ t u) (G ⊓ level φ t u)
      inf_le_right inf_le_right he
  have hline : ∀ F ∈ H, IsRealLine (b F) := by
    intro F hF
    have hr := slice_plane_rank φ t u hu F (hH F hF) (hHT F hF)
    have hW : (F ⊓ level φ t u).direction ≤ LinearMap.ker φ := by
      have h := AffineSubspace.direction_le (show F ⊓ level φ t u ≤ level φ t u from inf_le_right)
      rwa [level_direction] at h
    have hi : Set.InjOn g ((F ⊓ level φ t u).direction : Set (Pt d)) :=
      (coords_injective_ker φ u hu e).mono hW
    unfold IsRealLine
    dsimp only [b]
    rw [AffineSubspace.map_direction, LinearMap.toAffineMap_linear, rank_map g _ hi]
    exact hr
  let Q := L.image a
  let T := H.image b
  let I := (Q ×ˢ T).filter (fun z => z.1 ∈ z.2)
  let S := (L ×ˢ H).filter (fun FG => FG.1 ≤ FG.2)
  let f : AffineSubspace ℝ (Pt d) × AffineSubspace ℝ (Pt d) →
      Pt (d-1) × AffineSubspace ℝ (Pt (d-1)) := fun FG => (a FG.1,b FG.2)
  have hf : Set.MapsTo f (S : Set _) (I : Set _) := by
    intro FG hFG
    obtain ⟨hFG, hle⟩ := mem_filter.mp hFG
    obtain ⟨hF, hG⟩ := mem_product.mp hFG
    apply mem_filter.mpr
    refine ⟨mem_product.mpr ⟨mem_image_of_mem _ hF,mem_image_of_mem _ hG⟩, ?_⟩
    have hp := slice_point_mem φ t u hu FG.1 (hL FG.1 hF) (hLT FG.1 hF)
    exact AffineSubspace.mem_map_of_mem g.toAffineMap ⟨hle hp.1,hp.2⟩
  have hfi : Set.InjOn f (S : Set _) := by
    intro FG hFG F'G' hF'G' he
    have hFG' := mem_product.mp (mem_filter.mp hFG).1
    have hF'G'' := mem_product.mp (mem_filter.mp hF'G').1
    exact Prod.ext (ha hFG'.1 hF'G''.1 (congrArg Prod.fst he))
      (hb hFG'.2 hF'G''.2 (congrArg Prod.snd he))
  have hcount := card_le_card_of_injOn f hf hfi
  have hcount' : (S.card : ℝ) ≤ I.card := by exact_mod_cast hcount
  have hinc := hST Q T (by
    intro F hF
    obtain ⟨G, hG, rfl⟩ := mem_image.mp hF
    exact hline G hG)
  have hQcard : Q.card = L.card := card_image_of_injOn ha
  have hTcard : T.card = H.card := card_image_of_injOn hb
  rw [hQcard,hTcard] at hinc
  exact hcount'.trans hinc
end
end DistinctDistances.TrackD.GeoSlice
end
