import Conjectures.Goldbach.BenderTwoIrreducibles.Core

open scoped BigOperators

namespace BenderTrack4

open BenderCore

private lemma p4_monic_add_C {F : Type*} [CommRing F] [Nontrivial F]
    {P : Polynomial F} {m : ℕ} (hM : P.Monic) (hD : P.natDegree = m) (hm : 1 ≤ m) (c : F) :
    (P + Polynomial.C c).Monic ∧ (P + Polynomial.C c).natDegree = m := by
  have hle : (P + Polynomial.C c).natDegree ≤ m := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr ?_
    intro k hk
    have hkm : P.natDegree < k := by omega
    have hk0 : k ≠ 0 := by omega
    rw [Polynomial.coeff_add, Polynomial.coeff_eq_zero_of_natDegree_lt hkm, zero_add]
    simp [Polynomial.coeff_C, hk0]
  have hcm : (P + Polynomial.C c).coeff m = 1 := by
    have hm0 : m ≠ 0 := by omega
    have hCm : (Polynomial.C c : Polynomial F).coeff m = 0 := by simp [Polynomial.coeff_C, hm0]
    rw [Polynomial.coeff_add, hCm, add_zero, ← hD]
    exact hM.leadingCoeff
  have hge : m ≤ (P + Polynomial.C c).natDegree := by
    refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [hcm]
    exact one_ne_zero
  have hdeg : (P + Polynomial.C c).natDegree = m := le_antisymm hle hge
  refine ⟨?_, hdeg⟩
  rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, hcm]

private lemma p4_monic_sub_C {F : Type*} [CommRing F] [Nontrivial F]
    {P : Polynomial F} {m : ℕ} (hM : P.Monic) (hD : P.natDegree = m) (hm : 1 ≤ m) (c : F) :
    (P - Polynomial.C c).Monic ∧ (P - Polynomial.C c).natDegree = m := by
  have hEq : P - Polynomial.C c = P + Polynomial.C (-c) := by
    rw [sub_eq_add_neg, map_neg]
  rw [hEq]
  exact p4_monic_add_C hM hD hm (-c)

private lemma p4_isUnit_of_natDegree_zero {F : Type*} [Field F]
    {u : Polynomial F} (hu0 : u ≠ 0) (hd : u.natDegree = 0) : IsUnit u := by
  have hEq : u = Polynomial.C (u.coeff 0) := by
    ext k
    cases k with
    | zero => simp
    | succ k =>
      rw [Polynomial.coeff_C_succ]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hc0 : u.coeff 0 ≠ 0 := by
    intro h
    apply hu0
    rw [hEq, h, map_zero]
  rw [hEq]
  exact Polynomial.isUnit_C.mpr (IsUnit.mk0 (u.coeff 0) hc0)

private lemma p4_exists_root_of_natDegree_one {F : Type*} [Field F]
    {u : Polynomial F} (hd : u.natDegree = 1) : ∃ x : F, u.eval x = 0 := by
  have hEq : u = Polynomial.C (u.coeff 1) * Polynomial.X + Polynomial.C (u.coeff 0) := by
    ext k
    cases k with
    | zero => simp
    | succ k =>
      cases k with
      | zero => simp
      | succ k =>
        have hgt : u.natDegree < k + 2 := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
        simp
  have hc1 : u.coeff 1 ≠ 0 := by
    intro h
    have hle : u.natDegree ≤ 0 := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr ?_
      intro k hk
      cases k with
      | zero => omega
      | succ k =>
        cases k with
        | zero => exact h
        | succ k => exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    omega
  refine ⟨-(u.coeff 0 / u.coeff 1), ?_⟩
  have hcalc : u.eval (-(u.coeff 0 / u.coeff 1)) =
      u.coeff 1 * (-(u.coeff 0 / u.coeff 1)) + u.coeff 0 := by
    conv_lhs => rw [hEq]
    simp
  rw [hcalc, mul_neg, mul_div_cancel₀ _ hc1, neg_add_cancel]

private lemma p4_irreducible_of_natDegree_one {F : Type*} [Field F]
    {h : Polynomial F} (hd : h.natDegree = 1) : Irreducible h := by
  have hne : h ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hd
    omega
  have hnu : ¬ IsUnit h := by
    intro hu
    have hz := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  refine Irreducible.mk hnu ?_
  intro a b hab
  have ha0 : a ≠ 0 := by
    intro h0
    apply hne
    rw [hab, h0, zero_mul]
  have hb0 : b ≠ 0 := by
    intro h0
    apply hne
    rw [hab, h0, mul_zero]
  have hsum : a.natDegree + b.natDegree = 1 := by
    rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hd]
  rcases Nat.eq_zero_or_pos a.natDegree with haz | hap
  · exact Or.inl (p4_isUnit_of_natDegree_zero ha0 haz)
  · have hbz : b.natDegree = 0 := by omega
    exact Or.inr (p4_isUnit_of_natDegree_zero hb0 hbz)

private lemma p4_irreducible_of_natDegree_two_no_root {F : Type*} [Field F]
    {g : Polynomial F} (hd : g.natDegree = 2) (hno : ∀ x : F, g.eval x ≠ 0) :
    Irreducible g := by
  have hne : g ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hd
    omega
  have hnu : ¬ IsUnit g := by
    intro hu
    have hz := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  refine Irreducible.mk hnu ?_
  intro a b hab
  have ha0 : a ≠ 0 := by
    intro h0
    apply hne
    rw [hab, h0, zero_mul]
  have hb0 : b ≠ 0 := by
    intro h0
    apply hne
    rw [hab, h0, mul_zero]
  have hsum : a.natDegree + b.natDegree = 2 := by
    rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hd]
  by_cases haz : a.natDegree = 0
  · exact Or.inl (p4_isUnit_of_natDegree_zero ha0 haz)
  · by_cases hbz : b.natDegree = 0
    · exact Or.inr (p4_isUnit_of_natDegree_zero hb0 hbz)
    · have ha1 : a.natDegree = 1 := by omega
      rcases p4_exists_root_of_natDegree_one ha1 with ⟨x, hx⟩
      exfalso
      apply hno x
      rw [hab, Polynomial.eval_mul, hx, zero_mul]

private lemma p4_monic_deg_two_sub_X {F : Type*} [CommRing F] [Nontrivial F]
    {f : Polynomial F} (hM : f.Monic) (hD : f.natDegree = 2) :
    (f - Polynomial.X).Monic ∧ (f - Polynomial.X).natDegree = 2 := by
  have hle : (f - Polynomial.X).natDegree ≤ 2 := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr ?_
    intro k hk
    have hkf : f.natDegree < k := by omega
    have hk1 : (1 : ℕ) ≠ k := by omega
    rw [Polynomial.coeff_sub, Polynomial.coeff_eq_zero_of_natDegree_lt hkf]
    simp [Polynomial.coeff_X, hk1]
  have hc2 : (f - Polynomial.X).coeff 2 = 1 := by
    have hX2 : (Polynomial.X : Polynomial F).coeff 2 = 0 := by simp [Polynomial.coeff_X]
    rw [Polynomial.coeff_sub, hX2, sub_zero, ← hD]
    exact hM.leadingCoeff
  have hge : 2 ≤ (f - Polynomial.X).natDegree := by
    refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [hc2]
    exact one_ne_zero
  have hdeg : (f - Polynomial.X).natDegree = 2 := le_antisymm hle hge
  refine ⟨?_, hdeg⟩
  rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, hc2]

private lemma p4_eval_monic_deg_two {F : Type*} [CommRing F]
    {p : Polynomial F} (hM : p.Monic) (hD : p.natDegree = 2) (x : F) :
    p.eval x = x ^ 2 + p.coeff 1 * x + p.coeff 0 := by
  have hEq : p = Polynomial.X ^ 2 + Polynomial.C (p.coeff 1) * Polynomial.X +
      Polynomial.C (p.coeff 0) := by
    ext k
    cases k with
    | zero => simp [pow_two]
    | succ k =>
      cases k with
      | zero => simp [pow_two]
      | succ k =>
        cases k with
        | zero =>
          have hc2 : p.coeff 2 = 1 := by
            rw [← hD]
            exact hM.leadingCoeff
          simp [hc2, pow_two]
        | succ k =>
          have hgt : p.natDegree < k + 3 := by omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
          simp [Polynomial.coeff_X_pow]
  conv_lhs => rw [hEq]
  simp

/-- Degree 2 special case of Bender decomposition (`Q = 2`). -/
theorem bender_deg_two :
    ∃ Q : ℕ, ∀ (q : ℕ) [Fact q.Prime], Q < q → q ≠ 2 →
      ∀ f : Polynomial (ZMod q), f.Monic → f.natDegree = 2 →
        ∃ g h : Polynomial (ZMod q), g.Monic ∧ h.Monic ∧ g.natDegree = 2 ∧
          h.natDegree = 2 - 1 ∧ Irreducible g ∧ Irreducible h ∧ f = g + h := by
  refine ⟨2, ?_⟩
  intro q hqPrime hQq hq2 f hfM hfD
  let f0 : Polynomial (ZMod q) := f - Polynomial.X
  have hf0 : f0.Monic ∧ f0.natDegree = 2 := p4_monic_deg_two_sub_X hfM hfD
  let φ : ZMod q → ZMod q := fun x => f0.eval x
  have hnotInj : ¬ Function.Injective φ := by
    intro hinj
    by_cases hb : f0.coeff 1 = 0
    · have heq : φ 1 = φ (-1) := by
        dsimp [φ]
        rw [p4_eval_monic_deg_two hf0.1 hf0.2 1, p4_eval_monic_deg_two hf0.1 hf0.2 (-1), hb]
        ring
      have h1 : (1 : ZMod q) = -1 := hinj heq
      have h20 : ((2 : ℕ) : ZMod q) = 0 := by
        have hsum : (1 : ZMod q) + 1 = 0 := by
          calc (1 : ZMod q) + 1 = 1 + (-1) := congrArg ((1 : ZMod q) + ·) h1
          _ = 0 := add_neg_cancel 1
        exact_mod_cast hsum
      have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h20
      have hle : q ≤ 2 := Nat.le_of_dvd (by decide) hdvd
      omega
    · have heq : φ 0 = φ (-f0.coeff 1) := by
        dsimp [φ]
        rw [p4_eval_monic_deg_two hf0.1 hf0.2 0, p4_eval_monic_deg_two hf0.1 hf0.2 (-f0.coeff 1)]
        ring
      have h0 : (0 : ZMod q) = -f0.coeff 1 := hinj heq
      apply hb
      calc f0.coeff 1 = -(-f0.coeff 1) := (neg_neg _).symm
      _ = -0 := by rw [← h0]
      _ = 0 := neg_zero
  have hnotSurj : ¬ Function.Surjective φ := by
    intro hsurj
    exact hnotInj (Finite.injective_iff_surjective.mpr hsurj)
  have hex : ∃ c : ZMod q, ∀ x : ZMod q, φ x ≠ c := by
    by_contra hno
    apply hnotSurj
    intro c
    by_contra hc_all
    exact hno ⟨c, fun x hx => hc_all ⟨x, hx⟩⟩
  rcases hex with ⟨c, hc⟩
  let g : Polynomial (ZMod q) := f0 - Polynomial.C c
  let h : Polynomial (ZMod q) := Polynomial.X + Polynomial.C c
  have hg : g.Monic ∧ g.natDegree = 2 := p4_monic_sub_C hf0.1 hf0.2 (by decide) c
  have hhM : h.Monic := Polynomial.monic_X_add_C c
  have hhD : h.natDegree = 1 := Polynomial.natDegree_X_add_C c
  have hgNoRoot : ∀ x : ZMod q, g.eval x ≠ 0 := by
    intro x
    dsimp [g]
    rw [Polynomial.eval_sub, Polynomial.eval_C]
    exact sub_ne_zero.mpr (hc x)
  refine ⟨g, h, hg.1, hhM, hg.2, hhD,
    p4_irreducible_of_natDegree_two_no_root hg.2 hgNoRoot,
    p4_irreducible_of_natDegree_one hhD, ?_⟩
  dsimp [g, h, f0]
  ring

private lemma p4_charP_algClosure (q : ℕ) [Fact q.Prime] :
    CharP (AlgebraicClosure (ZMod q)) q := by
  let ι := algebraMap (ZMod q) (AlgebraicClosure (ZMod q))
  refine ⟨fun m => ?_⟩
  rw [← map_natCast ι, map_eq_zero_iff ι ι.injective, CharP.cast_eq_zero_iff (ZMod q) q m]

private lemma p4_eval_map_pow_q (q : ℕ) [Fact q.Prime]
    (A : Polynomial (ZMod q)) (x : AlgebraicClosure (ZMod q)) :
    ((A.map (algebraMap (ZMod q) (AlgebraicClosure (ZMod q)))).eval x) ^ q =
      (A.map (algebraMap (ZMod q) (AlgebraicClosure (ZMod q)))).eval (x ^ q) := by
  have : CharP (AlgebraicClosure (ZMod q)) q := p4_charP_algClosure q
  let K := AlgebraicClosure (ZMod q)
  let ι := algebraMap (ZMod q) K
  let F : K →+* K := frobenius K q
  have hFcomp : F.comp ι = ι := by
    ext c
    change (ι c) ^ q = ι c
    rw [← map_pow, ZMod.pow_card]
  calc ((A.map ι).eval x) ^ q = F ((A.map ι).eval x) := rfl
    _ = F (A.eval₂ ι x) := by rw [Polynomial.eval_map]
    _ = A.eval₂ (F.comp ι) (F x) := Polynomial.hom_eval₂ A ι F x
    _ = A.eval₂ ι (x ^ q) := by rw [hFcomp]; rfl
    _ = (A.map ι).eval (x ^ q) := by rw [← Polynomial.eval_map]

private lemma p4_frob_pow_inj (q : ℕ) [Fact q.Prime]
    {x y : AlgebraicClosure (ZMod q)} (h : x ^ q = y ^ q) : x = y := by
  have : CharP (AlgebraicClosure (ZMod q)) q := p4_charP_algClosure q
  let F : AlgebraicClosure (ZMod q) →+* AlgebraicClosure (ZMod q) :=
    frobenius (AlgebraicClosure (ZMod q)) q
  have hsub : (x - y) ^ q = 0 := by
    change F (x - y) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr h
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub)

private lemma p4_eval_prod_X_sub_C {K : Type*} [CommRing K] {m : ℕ}
    (ρ : Fin m → K) (x : K) :
    (Finset.prod Finset.univ (fun i : Fin m => Polynomial.X - Polynomial.C (ρ i))).eval x =
      Finset.prod Finset.univ (fun i : Fin m => x - ρ i) := by
  rw [Polynomial.eval_prod]
  refine Finset.prod_congr rfl ?_
  intro i _
  simp

/-- Single-cycle Frobenius action on distinct roots implies irreducibility over `ZMod q`. -/
theorem irreducible_of_frob_cycle
    (q : ℕ) [Fact q.Prime]
    (m : ℕ) (hm : 1 ≤ m)
    (P : Polynomial (ZMod q)) (hMonic : P.Monic) (hDeg : P.natDegree = m)
    (ρ : Fin m → AlgebraicClosure (ZMod q)) (hInj : Function.Injective ρ)
    (hSplit : P.map (algebraMap (ZMod q) (AlgebraicClosure (ZMod q))) =
      Finset.prod Finset.univ (fun i : Fin m => Polynomial.X - Polynomial.C (ρ i)))
    (σ : Equiv.Perm (Fin m))
    (hCycle : ∀ i j : Fin m, ∃ k : ℕ, (σ ^ k) i = j)
    (hFrob : ∀ i : Fin m, (ρ i) ^ q = ρ (σ i)) :
    Irreducible P := by
  classical
  let K := AlgebraicClosure (ZMod q)
  let ι := algebraMap (ZMod q) K
  have hP0 : P ≠ 0 := hMonic.ne_zero
  have hnu : ¬ IsUnit P := by
    intro hu
    have hz := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  have hallRoots : ∀ (A : Polynomial (ZMod q)) (i₀ : Fin m),
      (A.map ι).eval (ρ i₀) = 0 → ∀ j : Fin m, (A.map ι).eval (ρ j) = 0 := by
    intro A i₀ h0 j
    have hpow : ∀ k : ℕ, (A.map ι).eval (ρ ((σ ^ k) i₀)) = 0 := by
      intro k
      induction k with
      | zero => simpa using h0
      | succ k ih =>
        have hstep : (A.map ι).eval ((ρ ((σ ^ k) i₀)) ^ q) = 0 := by
          rw [← p4_eval_map_pow_q q A (ρ ((σ ^ k) i₀)), ih,
            zero_pow (Nat.Prime.ne_zero Fact.out)]
        rw [hFrob] at hstep
        have hperm : σ ((σ ^ k) i₀) = (σ ^ (k + 1)) i₀ := by
          rw [pow_succ', Equiv.Perm.mul_apply]
        rwa [hperm] at hstep
    rcases hCycle i₀ j with ⟨k, hk⟩
    rw [← hk]
    exact hpow k
  have hdegBound : ∀ (A : Polynomial (ZMod q)), A ≠ 0 →
      (∀ j : Fin m, (A.map ι).eval (ρ j) = 0) → m ≤ A.natDegree := by
    intro A hA0 hall
    have hAm0 : A.map ι ≠ 0 := Polynomial.map_ne_zero hA0
    let S : Finset K := Finset.univ.image ρ
    have hScard : S.card = m := by
      rw [Finset.card_image_of_injective _ hInj, Finset.card_fin]
    have hSsub : S ⊆ (A.map ι).roots.toFinset := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
      rw [Multiset.mem_toFinset]
      exact (Polynomial.mem_roots hAm0).mpr (hall j)
    have h1 : S.card ≤ (A.map ι).roots.toFinset.card := Finset.card_le_card hSsub
    have h2 : (A.map ι).roots.toFinset.card ≤ (A.map ι).roots.card :=
      Multiset.toFinset_card_le _
    have h3 : (A.map ι).roots.card ≤ (A.map ι).natDegree := Polynomial.card_roots' (A.map ι)
    have h4 : (A.map ι).natDegree ≤ A.natDegree := Polynomial.natDegree_map_le
    omega
  refine Irreducible.mk hnu ?_
  intro A B hAB
  have hA0 : A ≠ 0 := by
    intro h0
    apply hP0
    rw [hAB, h0, zero_mul]
  have hB0 : B ≠ 0 := by
    intro h0
    apply hP0
    rw [hAB, h0, mul_zero]
  have hsum : A.natDegree + B.natDegree = m := by
    rw [← Polynomial.natDegree_mul hA0 hB0, ← hAB, hDeg]
  let i₀ : Fin m := ⟨0, hm⟩
  have hPi0 : (P.map ι).eval (ρ i₀) = 0 := by
    rw [hSplit, p4_eval_prod_X_sub_C]
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (sub_self (ρ i₀))
  have hABi0 : (A.map ι).eval (ρ i₀) * (B.map ι).eval (ρ i₀) = 0 := by
    rw [← Polynomial.eval_mul, ← Polynomial.map_mul, ← hAB]
    exact hPi0
  rcases mul_eq_zero.mp hABi0 with hAi0 | hBi0
  · have hmA : m ≤ A.natDegree := hdegBound A hA0 (hallRoots A i₀ hAi0)
    have hBz : B.natDegree = 0 := by omega
    exact Or.inr (p4_isUnit_of_natDegree_zero hB0 hBz)
  · have hmB : m ≤ B.natDegree := hdegBound B hB0 (hallRoots B i₀ hBi0)
    have hAz : A.natDegree = 0 := by omega
    exact Or.inl (p4_isUnit_of_natDegree_zero hA0 hAz)

private lemma p4_exists_root_tuple_algClosed {K : Type*} [Field K] [IsAlgClosed K] :
    ∀ (m : ℕ) (Q : Polynomial K), Q.Monic → Q.natDegree = m → Q.Separable →
      ∃ ρ : Fin m → K, Function.Injective ρ ∧
        Q = Finset.prod Finset.univ (fun i : Fin m => Polynomial.X - Polynomial.C (ρ i))
  | 0, Q, hQM, hQD, _ => by
      refine ⟨Fin.elim0, fun i => Fin.elim0 i, ?_⟩
      simpa using Polynomial.eq_one_of_monic_natDegree_zero hQM hQD
  | m + 1, Q, hQM, hQD, hQSep => by
      have hQdeg_ne : Q.degree ≠ 0 := by
        rw [Polynomial.degree_eq_natDegree hQM.ne_zero, hQD]
        exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      rcases IsAlgClosed.exists_root Q hQdeg_ne with ⟨r, hr⟩
      have hdvd : (Polynomial.X - Polynomial.C r) ∣ Q := Polynomial.dvd_iff_isRoot.mpr hr
      rcases hdvd with ⟨Q₁, hQEq⟩
      have hXr0 : Polynomial.X - Polynomial.C r ≠ 0 := Polynomial.X_sub_C_ne_zero r
      have hQ₁0 : Q₁ ≠ 0 := by
        intro h0
        apply hQM.ne_zero
        rw [hQEq, h0, mul_zero]
      have hQ₁M : Q₁.Monic := by
        have hlc : ((Polynomial.X - Polynomial.C r) * Q₁).leadingCoeff = 1 := by
          rw [← hQEq]
          exact hQM.leadingCoeff
        rw [Polynomial.leadingCoeff_mul, (Polynomial.monic_X_sub_C r).leadingCoeff, one_mul] at hlc
        exact hlc
      have hQ₁D : Q₁.natDegree = m := by
        have hmulD : Q.natDegree = (Polynomial.X - Polynomial.C r).natDegree + Q₁.natDegree := by
          rw [hQEq, Polynomial.natDegree_mul hXr0 hQ₁0]
        rw [hQD, Polynomial.natDegree_X_sub_C] at hmulD
        omega
      rcases hQSep with ⟨a, b, hab⟩
      have hderiv : Polynomial.derivative Q =
          Q₁ + (Polynomial.X - Polynomial.C r) * Polynomial.derivative Q₁ := by
        rw [hQEq, Polynomial.derivative_mul, Polynomial.derivative_sub,
          Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, one_mul]
      have hrQ₁ : Q₁.eval r ≠ 0 := by
        intro h0
        have hev := congrArg (Polynomial.eval r) hab
        rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul,
          hr.eq_zero, mul_zero, zero_add, hderiv, Polynomial.eval_add,
          Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C, sub_self, zero_mul, h0, zero_add, mul_zero,
          Polynomial.eval_one] at hev
        exact zero_ne_one hev
      have hQ₁Sep : Q₁.Separable := by
        refine ⟨a * (Polynomial.X - Polynomial.C r) + b,
          b * (Polynomial.X - Polynomial.C r), ?_⟩
        calc (a * (Polynomial.X - Polynomial.C r) + b) * Q₁ +
              (b * (Polynomial.X - Polynomial.C r)) * Polynomial.derivative Q₁
            = a * ((Polynomial.X - Polynomial.C r) * Q₁) +
              b * (Q₁ + (Polynomial.X - Polynomial.C r) * Polynomial.derivative Q₁) := by ring
          _ = a * Q + b * Polynomial.derivative Q := by rw [← hQEq, ← hderiv]
          _ = 1 := hab
      rcases p4_exists_root_tuple_algClosed m Q₁ hQ₁M hQ₁D hQ₁Sep with ⟨ρ₁, hInj₁, hProd₁⟩
      have hr_ne : ∀ i : Fin m, r ≠ ρ₁ i := by
        intro i hEq
        apply hrQ₁
        rw [hProd₁, p4_eval_prod_X_sub_C]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_eq_zero.mpr hEq)
      let ρ : Fin (m + 1) → K := Fin.cons r ρ₁
      have hInj : Function.Injective ρ := by
        intro i
        refine Fin.cases ?_ ?_ i
        · intro j
          refine Fin.cases ?_ ?_ j
          · intro _
            rfl
          · intro j' hij
            exfalso
            exact hr_ne j' (by simpa [ρ] using hij)
        · intro i' j
          refine Fin.cases ?_ ?_ j
          · intro hij
            exfalso
            exact hr_ne i' (by simpa [ρ] using hij.symm)
          · intro j' hij
            have heq' : ρ₁ i' = ρ₁ j' := by simpa [ρ] using hij
            rw [hInj₁ heq']
      refine ⟨ρ, hInj, ?_⟩
      rw [Fin.prod_univ_succ]
      change Q = (Polynomial.X - Polynomial.C r) *
        Finset.prod Finset.univ (fun i : Fin m => Polynomial.X - Polynomial.C (ρ₁ i))
      rw [← hProd₁, ← hQEq]

private lemma p4_exists_frob_perm (q : ℕ) [Fact q.Prime] {m : ℕ}
    (P : Polynomial (ZMod q))
    (ρ₀ : Fin m → AlgebraicClosure (ZMod q)) (hInj₀ : Function.Injective ρ₀)
    (hSplit₀ : P.map (algebraMap (ZMod q) (AlgebraicClosure (ZMod q))) =
      Finset.prod Finset.univ (fun i : Fin m => Polynomial.X - Polynomial.C (ρ₀ i))) :
    ∃ σ₀ : Equiv.Perm (Fin m), ∀ i : Fin m, (ρ₀ i) ^ q = ρ₀ (σ₀ i) := by
  classical
  let K := AlgebraicClosure (ZMod q)
  let ι := algebraMap (ZMod q) K
  have hex : ∀ i : Fin m, ∃ j : Fin m, (ρ₀ i) ^ q = ρ₀ j := by
    intro i
    have hroot : (P.map ι).eval (ρ₀ i) = 0 := by
      rw [hSplit₀, p4_eval_prod_X_sub_C]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self (ρ₀ i))
    have hrootq : (P.map ι).eval ((ρ₀ i) ^ q) = 0 := by
      rw [← p4_eval_map_pow_q q P (ρ₀ i), hroot, zero_pow (Nat.Prime.ne_zero Fact.out)]
    rw [hSplit₀, p4_eval_prod_X_sub_C] at hrootq
    rcases Finset.prod_eq_zero_iff.mp hrootq with ⟨j, _, hj⟩
    exact ⟨j, sub_eq_zero.mp hj⟩
  let fn : Fin m → Fin m := fun i => Classical.choose (hex i)
  have hfn : ∀ i : Fin m, (ρ₀ i) ^ q = ρ₀ (fn i) :=
    fun i => Classical.choose_spec (hex i)
  have hfn_inj : Function.Injective fn := by
    intro i₁ i₂ h12
    have hpow : (ρ₀ i₁) ^ q = (ρ₀ i₂) ^ q := by
      rw [hfn i₁, hfn i₂, h12]
    exact hInj₀ (p4_frob_pow_inj q hpow)
  have hfn_bij : Function.Bijective fn := Finite.injective_iff_bijective.mp hfn_inj
  exact ⟨Equiv.ofBijective fn hfn_bij, hfn⟩

private lemma p4_root_tuple_eq_perm {K : Type*} [Field K] {m : ℕ}
    {ρ₀ ρ : Fin m → K} (_hInj₀ : Function.Injective ρ₀) (hInj : Function.Injective ρ)
    (hEq : Finset.prod Finset.univ (fun i : Fin m => Polynomial.X - Polynomial.C (ρ i)) =
      Finset.prod Finset.univ (fun i : Fin m => Polynomial.X - Polynomial.C (ρ₀ i))) :
    ∃ π : Equiv.Perm (Fin m), ρ = ρ₀ ∘ π := by
  classical
  have hex : ∀ i : Fin m, ∃ j : Fin m, ρ i = ρ₀ j := by
    intro i
    have hev := congrArg (Polynomial.eval (ρ i)) hEq
    rw [p4_eval_prod_X_sub_C, p4_eval_prod_X_sub_C] at hev
    have h0 : Finset.prod Finset.univ (fun j : Fin m => ρ i - ρ j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (sub_self (ρ i))
    rw [h0] at hev
    rcases Finset.prod_eq_zero_iff.mp hev.symm with ⟨j, _, hj⟩
    exact ⟨j, sub_eq_zero.mp hj⟩
  let fn : Fin m → Fin m := fun i => Classical.choose (hex i)
  have hfn : ∀ i : Fin m, ρ i = ρ₀ (fn i) := fun i => Classical.choose_spec (hex i)
  have hfn_inj : Function.Injective fn := by
    intro i₁ i₂ h12
    apply hInj
    rw [hfn i₁, hfn i₂, h12]
  have hfn_bij : Function.Bijective fn := Finite.injective_iff_bijective.mp hfn_inj
  refine ⟨Equiv.ofBijective fn hfn_bij, ?_⟩
  funext i
  exact hfn i

/-- Sum of `frobPatternCount` over all `n! * (n-1)!` patterns at any separable fiber. -/
theorem frobPatternCount_sum
    (n q : ℕ) [Fact q.Prime]
    (G H : Polynomial (ZMod q)) (t : ZMod q)
    (hGt_monic : (G - Polynomial.C t).Monic) (hGt_deg : (G - Polynomial.C t).natDegree = n)
    (hHt_monic : (H + Polynomial.C t).Monic) (hHt_deg : (H + Polynomial.C t).natDegree = n - 1)
    (hGt_sep : (G - Polynomial.C t).Separable) (hHt_sep : (H + Polynomial.C t).Separable) :
    Finset.sum Finset.univ (fun γ => frobPatternCount n q G H t γ) =
      Nat.factorial n * Nat.factorial (n - 1) := by
  classical
  let K := AlgebraicClosure (ZMod q)
  let ι := algebraMap (ZMod q) K
  have hGtM_K : ((G - Polynomial.C t).map ι).Monic := hGt_monic.map ι
  have hGtD_K : ((G - Polynomial.C t).map ι).natDegree = n := by
    rw [hGt_monic.natDegree_map ι, hGt_deg]
  have hGtS_K : ((G - Polynomial.C t).map ι).Separable := hGt_sep.map
  have hHtM_K : ((H + Polynomial.C t).map ι).Monic := hHt_monic.map ι
  have hHtD_K : ((H + Polynomial.C t).map ι).natDegree = n - 1 := by
    rw [hHt_monic.natDegree_map ι, hHt_deg]
  have hHtS_K : ((H + Polynomial.C t).map ι).Separable := hHt_sep.map
  rcases p4_exists_root_tuple_algClosed n ((G - Polynomial.C t).map ι) hGtM_K hGtD_K hGtS_K with
    ⟨ρG₀, hInjG₀, hSplitG₀⟩
  rcases p4_exists_root_tuple_algClosed (n - 1) ((H + Polynomial.C t).map ι) hHtM_K hHtD_K hHtS_K with
    ⟨ρH₀, hInjH₀, hSplitH₀⟩
  rcases p4_exists_frob_perm q (G - Polynomial.C t) ρG₀ hInjG₀ hSplitG₀ with ⟨σ₀, hσ₀⟩
  rcases p4_exists_frob_perm q (H + Polynomial.C t) ρH₀ hInjH₀ hSplitH₀ with ⟨τ₀, hτ₀⟩
  let Γ := Equiv.Perm (Fin n) × Equiv.Perm (Fin (n - 1))
  let Φ : Γ → Γ := fun π => (π.1⁻¹ * σ₀ * π.1, π.2⁻¹ * τ₀ * π.2)
  have hcard_each : ∀ γ : Γ,
      frobPatternCount n q G H t γ = (Finset.univ.filter (fun π : Γ => Φ π = γ)).card := by
    intro γ
    let toTuple : {π : Γ // Φ π = γ} →
        {p : (Fin n → K) × (Fin (n - 1) → K) // IsFrobPattern G H t γ p.1 p.2} :=
      fun ⟨π, hπ⟩ => ⟨(ρG₀ ∘ π.1, ρH₀ ∘ π.2), by
        have hγ1 : π.1⁻¹ * σ₀ * π.1 = γ.1 := congrArg Prod.fst hπ
        have hγ2 : π.2⁻¹ * τ₀ * π.2 = γ.2 := congrArg Prod.snd hπ
        refine ⟨hInjG₀.comp π.1.injective, hInjH₀.comp π.2.injective, ?_, ?_, ?_, ?_⟩
        · rw [hSplitG₀]
          exact (Equiv.prod_comp π.1 (fun i => Polynomial.X - Polynomial.C (ρG₀ i))).symm
        · rw [hSplitH₀]
          exact (Equiv.prod_comp π.2 (fun j => Polynomial.X - Polynomial.C (ρH₀ j))).symm
        · intro i
          change (ρG₀ (π.1 i)) ^ q = ρG₀ (π.1 (γ.1 i))
          rw [hσ₀ (π.1 i), ← hγ1]
          simp [Equiv.Perm.mul_apply]
        · intro j
          change (ρH₀ (π.2 j)) ^ q = ρH₀ (π.2 (γ.2 j))
          rw [hτ₀ (π.2 j), ← hγ2]
          simp [Equiv.Perm.mul_apply]⟩
    have hbij : Function.Bijective toTuple := by
      refine ⟨?_, ?_⟩
      · intro ⟨π₁, hπ₁⟩ ⟨π₂, hπ₂⟩ heq
        have h1 : ρG₀ ∘ π₁.1 = ρG₀ ∘ π₂.1 := congrArg (fun x => x.1.1) heq
        have h2 : ρH₀ ∘ π₁.2 = ρH₀ ∘ π₂.2 := congrArg (fun x => x.1.2) heq
        apply Subtype.ext
        apply Prod.ext
        · exact Equiv.ext (fun i => hInjG₀ (congrFun h1 i))
        · exact Equiv.ext (fun j => hInjH₀ (congrFun h2 j))
      · intro ⟨⟨ρG, ρH⟩, hP⟩
        rcases hP with ⟨hInjG, hInjH, hSpG, hSpH, hFG, hFH⟩
        rcases p4_root_tuple_eq_perm hInjG₀ hInjG (hSpG.symm.trans hSplitG₀) with ⟨πG, rfl⟩
        rcases p4_root_tuple_eq_perm hInjH₀ hInjH (hSpH.symm.trans hSplitH₀) with ⟨πH, rfl⟩
        have hFG' : πG⁻¹ * σ₀ * πG = γ.1 := by
          refine Equiv.ext (fun i => ?_)
          have hi := hFG i
          change (ρG₀ (πG i)) ^ q = ρG₀ (πG (γ.1 i)) at hi
          rw [hσ₀ (πG i)] at hi
          have hinj_i : σ₀ (πG i) = πG (γ.1 i) := hInjG₀ hi
          calc (πG⁻¹ * σ₀ * πG) i = πG⁻¹ (σ₀ (πG i)) := by simp [Equiv.Perm.mul_apply]
            _ = πG⁻¹ (πG (γ.1 i)) := by rw [hinj_i]
            _ = γ.1 i := by simp
        have hFH' : πH⁻¹ * τ₀ * πH = γ.2 := by
          refine Equiv.ext (fun j => ?_)
          have hj := hFH j
          change (ρH₀ (πH j)) ^ q = ρH₀ (πH (γ.2 j)) at hj
          rw [hτ₀ (πH j)] at hj
          have hinj_j : τ₀ (πH j) = πH (γ.2 j) := hInjH₀ hj
          calc (πH⁻¹ * τ₀ * πH) j = πH⁻¹ (τ₀ (πH j)) := by simp [Equiv.Perm.mul_apply]
            _ = πH⁻¹ (πH (γ.2 j)) := by rw [hinj_j]
            _ = γ.2 j := by simp
        have hΦ : Φ (πG, πH) = γ := Prod.ext hFG' hFH'
        refine ⟨⟨(πG, πH), hΦ⟩, ?_⟩
        rfl
    have hcongr : Nat.card {π : Γ // Φ π = γ} =
        Nat.card {p : (Fin n → K) × (Fin (n - 1) → K) // IsFrobPattern G H t γ p.1 p.2} :=
      Nat.card_congr (Equiv.ofBijective toTuple hbij)
    change Nat.card {p : (Fin n → K) × (Fin (n - 1) → K) // IsFrobPattern G H t γ p.1 p.2} = _
    rw [← hcongr, Nat.card_eq_fintype_card, Fintype.card_subtype]
  calc Finset.sum Finset.univ (fun γ : Γ => frobPatternCount n q G H t γ)
      = Finset.sum Finset.univ (fun γ : Γ => (Finset.univ.filter (fun π : Γ => Φ π = γ)).card) := by
          refine Finset.sum_congr rfl ?_
          intro γ _
          exact hcard_each γ
    _ = (Finset.univ : Finset Γ).card := by
          exact (Finset.card_eq_sum_card_fiberwise (f := Φ) (s := Finset.univ) (t := Finset.univ)
            (fun π _ => Finset.mem_univ (Φ π))).symm
    _ = Fintype.card Γ := Finset.card_univ
    _ = Fintype.card (Equiv.Perm (Fin n)) * Fintype.card (Equiv.Perm (Fin (n - 1))) :=
          Fintype.card_prod _ _
    _ = Nat.factorial n * Nat.factorial (n - 1) := by
          rw [Fintype.card_perm, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]

private def p4_cyclicPerm (m : ℕ) [NeZero m] (hm : 2 ≤ m) : Equiv.Perm (Fin m) :=
  Equiv.addRight ⟨1, hm⟩

private lemma p4_cyclicPerm_trans (m : ℕ) [NeZero m] (hm : 2 ≤ m) :
    ∀ i j : Fin m, ∃ k : ℕ, ((p4_cyclicPerm m hm) ^ k) i = j := by
  let one : Fin m := ⟨1, hm⟩
  have hpow : ∀ (k : ℕ) (i : Fin m), ((p4_cyclicPerm m hm) ^ k) i = i + k • one := by
    intro k
    induction k with
    | zero =>
      intro i
      rw [zero_nsmul, add_zero]
      rfl
    | succ k ih =>
      intro i
      rw [pow_succ', Equiv.Perm.mul_apply, ih i]
      dsimp [p4_cyclicPerm]
      change (i + k • one) + one = i + (k + 1) • one
      rw [add_nsmul, one_nsmul, add_assoc]
  have hval : ∀ d : ℕ, d < m → (d • one).val = d := by
    intro d
    induction d with
    | zero =>
      intro _
      rw [zero_nsmul]
      exact Fin.val_zero m
    | succ d ih =>
      intro hlt
      rw [add_nsmul, one_nsmul, Fin.val_add, ih (by omega)]
      exact Nat.mod_eq_of_lt hlt
  intro i j
  refine ⟨(j - i).val, ?_⟩
  have hnsmul : (j - i).val • one = j - i := by
    apply Fin.ext
    exact hval (j - i).val (j - i).isLt
  rw [hpow (j - i).val i, hnsmul, add_sub_cancel]

private lemma p4_sum_fiber_le_pair_card {α : Type*} [Fintype α] [DecidableEq α]
    (R : α → α → Prop) [DecidablePred (fun p : α × α => R p.1 p.2)]
    [∀ x, DecidablePred (R x)] (S : Finset α) :
    Finset.sum S (fun x => ((Finset.univ : Finset α).filter (fun y => R x y)).card) ≤
      ((Finset.univ : Finset (α × α)).filter (fun p => R p.1 p.2)).card := by
  have hle : Finset.sum S (fun x => ((Finset.univ : Finset α).filter (fun y => R x y)).card) ≤
      Finset.sum (Finset.univ : Finset α)
        (fun x => ((Finset.univ : Finset α).filter (fun y => R x y)).card) :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ S)
  let T : Finset (α × α) := (Finset.univ : Finset (α × α)).filter (fun p => R p.1 p.2)
  have hfib : ∀ x : α, ((Finset.univ : Finset α).filter (fun y => R x y)).card =
      (T.filter (fun p => p.1 = x)).card := by
    intro x
    have himg : ((Finset.univ : Finset α).filter (fun y => R x y)).image (fun y => (x, y)) =
        T.filter (fun p => p.1 = x) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, T, Prod.mk.injEq]
      constructor
      · rintro ⟨y, hy, rfl, rfl⟩
        exact ⟨hy, rfl⟩
      · rintro ⟨hab, rfl⟩
        exact ⟨b, hab, rfl, rfl⟩
    have hinj : Function.Injective (fun y : α => (x, y)) := by
      intro y₁ y₂ h
      exact (Prod.mk.injEq x y₁ x y₂).mp h |>.2
    rw [← himg, Finset.card_image_of_injective _ hinj]
  have heq : Finset.sum (Finset.univ : Finset α)
        (fun x => ((Finset.univ : Finset α).filter (fun y => R x y)).card) = T.card := by
    calc Finset.sum (Finset.univ : Finset α)
          (fun x => ((Finset.univ : Finset α).filter (fun y => R x y)).card)
        = Finset.sum (Finset.univ : Finset α) (fun x => (T.filter (fun p => p.1 = x)).card) := by
            refine Finset.sum_congr rfl ?_
            intro x _
            exact hfib x
      _ = T.card :=
            (Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := T) (t := Finset.univ)
              (fun p _ => Finset.mem_univ p.1)).symm
  exact hle.trans (le_of_eq heq)

/-- Final assembly of `Conjectures.Goldbach.BenderTwoIrreducibles` from Tracks 1, 2, and 3. -/
theorem assembly_from_tracks
    (hStepanov :
      ∀ (d : ℕ), 1 ≤ d →
        ∀ (q : ℕ) [Fact q.Prime], (404 * d ^ 3) ^ 2 ≤ q →
          ∀ (F : Polynomial (Polynomial (ZMod q))),
            F.Monic → F.natDegree = d → totalDeg F ≤ d →
            Irreducible (liftBiv F) →
            (((Finset.univ : Finset (ZMod q × ZMod q)).filter
                (fun p => evalBiv F p.1 p.2 = 0)).card : ℝ) ≤
              (q : ℝ) + ((8 * d ^ 2 * (10 * d + 11) + d ^ 3 + 1 : ℕ) : ℝ) * Real.sqrt (q : ℝ))
    (hPencil :
      ∀ (n : ℕ), 3 ≤ n →
        ∀ (q : ℕ) [Fact q.Prime], max n ((4 * n - 7) * (4 * n - 4)) < q →
          ∀ (f : Polynomial (ZMod q)), f.Monic → f.natDegree = n →
            ∃ (G H : Polynomial (ZMod q)) (BadGH : Finset (ZMod q)),
              G.Monic ∧ G.natDegree = n ∧
              H.Monic ∧ H.natDegree = n - 1 ∧
              G + H = f ∧
              BadGH.card ≤ 2 * n - 3 ∧
              (∀ t : ZMod q, t ∉ BadGH →
                (G - Polynomial.C t).Separable ∧ (H + Polynomial.C t).Separable) ∧
              TransitiveRootTuple n q G H)
    (hMoore :
      ∀ (n : ℕ), 3 ≤ n →
        ∀ (q : ℕ) [Fact q.Prime],
          Nat.factorial n * Nat.factorial (n - 1) *
            (Nat.factorial n * Nat.factorial (n - 1) - 1) / 2 < q →
          ∀ (G H : Polynomial (ZMod q)),
            G.Monic → G.natDegree = n →
            H.Monic → H.natDegree = n - 1 →
            TransitiveRootTuple n q G H →
            ∀ (γ : Equiv.Perm (Fin n) × Equiv.Perm (Fin (n - 1))),
              let d := Nat.factorial n * Nat.factorial (n - 1)
              ∃ (P : Polynomial (Polynomial (ZMod q))) (BadP : Finset (ZMod q)),
                P.Monic ∧ P.natDegree = d ∧ totalDeg P ≤ d ∧
                Irreducible (liftBiv P) ∧
                BadP.card ≤ d * (d - 1) ∧
                ∀ t : ZMod q, t ∉ BadP →
                  (G - Polynomial.C t).Separable → (H + Polynomial.C t).Separable →
                  frobPatternCount n q G H t γ ≤
                    ((Finset.univ : Finset (ZMod q)).filter (fun y => evalBiv P t y = 0)).card) :
    (by
      classical
      exact ∀ n : ℕ, 2 ≤ n → ∃ Q : ℕ, ∀ (q : ℕ) [Fact q.Prime], Q < q → q ≠ 2 →
        ∀ f : Polynomial (ZMod q), f.Monic → f.natDegree = n →
          ∃ g h : Polynomial (ZMod q), g.Monic ∧ h.Monic ∧ g.natDegree = n ∧
            h.natDegree = n - 1 ∧ Irreducible g ∧ Irreducible h ∧ f = g + h) := by
  classical
  intro n hn
  by_cases hn2 : n = 2
  · subst hn2
    exact bender_deg_two
  · have hn3 : 3 ≤ n := by omega
    let d : ℕ := Nat.factorial n * Nat.factorial (n - 1)
    let Kd : ℕ := 8 * d ^ 2 * (10 * d + 11) + d ^ 3 + 1
    let Bn : ℕ := 2 * n + d ^ 2 * (d - 1)
    let Q : ℕ := max n (max ((4 * n - 7) * (4 * n - 4))
      (max (d * (d - 1) / 2) (max ((404 * d ^ 3) ^ 2)
        (max (2 * d * Bn) ((2 * d * Kd) ^ 2)))))
    refine ⟨Q, ?_⟩
    intro q hqPrime hQq hq2 f hfM hfD
    have hd_pos : 1 ≤ d := Nat.mul_pos (Nat.factorial_pos n) (Nat.factorial_pos (n - 1))
    have hq_n : n < q := lt_of_le_of_lt (le_max_left _ _) hQq
    have hq_r1 : max ((4 * n - 7) * (4 * n - 4))
        (max (d * (d - 1) / 2) (max ((404 * d ^ 3) ^ 2)
          (max (2 * d * Bn) ((2 * d * Kd) ^ 2)))) < q :=
      lt_of_le_of_lt (le_max_right _ _) hQq
    have hq_4n : (4 * n - 7) * (4 * n - 4) < q := lt_of_le_of_lt (le_max_left _ _) hq_r1
    have hq_r2 : max (d * (d - 1) / 2) (max ((404 * d ^ 3) ^ 2)
        (max (2 * d * Bn) ((2 * d * Kd) ^ 2))) < q :=
      lt_of_le_of_lt (le_max_right _ _) hq_r1
    have hq_moore : d * (d - 1) / 2 < q := lt_of_le_of_lt (le_max_left _ _) hq_r2
    have hq_r3 : max ((404 * d ^ 3) ^ 2) (max (2 * d * Bn) ((2 * d * Kd) ^ 2)) < q :=
      lt_of_le_of_lt (le_max_right _ _) hq_r2
    have hq_step : (404 * d ^ 3) ^ 2 ≤ q := le_of_lt (lt_of_le_of_lt (le_max_left _ _) hq_r3)
    have hq_r4 : max (2 * d * Bn) ((2 * d * Kd) ^ 2) < q :=
      lt_of_le_of_lt (le_max_right _ _) hq_r3
    have hq_Bn : 2 * d * Bn < q := lt_of_le_of_lt (le_max_left _ _) hq_r4
    have hq_Kd : (2 * d * Kd) ^ 2 < q := lt_of_le_of_lt (le_max_right _ _) hq_r4
    have hq_pencil : max n ((4 * n - 7) * (4 * n - 4)) < q := max_lt hq_n hq_4n
    rcases hPencil n hn3 q hq_pencil f hfM hfD with
      ⟨G, H, BadGH, hGM, hGD, hHM, hHD, hGHf, hBadGH_card, hSepGH, hTrans⟩
    let Γ := Equiv.Perm (Fin n) × Equiv.Perm (Fin (n - 1))
    have hcardΓ : (Finset.univ : Finset Γ).card = d := by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_perm, Fintype.card_perm,
        Fintype.card_fin, Fintype.card_fin]
    have hexP := fun γ : Γ => hMoore n hn3 q hq_moore G H hGM hGD hHM hHD hTrans γ
    let P : Γ → Polynomial (Polynomial (ZMod q)) := fun γ => Classical.choose (hexP γ)
    let BadP : Γ → Finset (ZMod q) := fun γ => Classical.choose (Classical.choose_spec (hexP γ))
    have hPspec : ∀ γ : Γ,
        (P γ).Monic ∧ (P γ).natDegree = d ∧ totalDeg (P γ) ≤ d ∧
        Irreducible (liftBiv (P γ)) ∧
        (BadP γ).card ≤ d * (d - 1) ∧
        ∀ t : ZMod q, t ∉ BadP γ →
          (G - Polynomial.C t).Separable → (H + Polynomial.C t).Separable →
          frobPatternCount n q G H t γ ≤
            ((Finset.univ : Finset (ZMod q)).filter (fun y => evalBiv (P γ) t y = 0)).card :=
      fun γ => Classical.choose_spec (Classical.choose_spec (hexP γ))
    let Bad : Finset (ZMod q) := BadGH ∪ Finset.univ.biUnion BadP
    have hBad_card : Bad.card ≤ Bn := by
      have hbi : (Finset.univ.biUnion BadP).card ≤ d ^ 2 * (d - 1) := by
        calc (Finset.univ.biUnion BadP).card
            ≤ Finset.sum (Finset.univ : Finset Γ) (fun γ => (BadP γ).card) :=
                Finset.card_biUnion_le
          _ ≤ Finset.sum (Finset.univ : Finset Γ) (fun _ => d * (d - 1)) :=
                Finset.sum_le_sum (fun γ _ => (hPspec γ).2.2.2.2.1)
          _ = (Finset.univ : Finset Γ).card * (d * (d - 1)) := by
                rw [Finset.sum_const, smul_eq_mul]
          _ = d * (d * (d - 1)) := by rw [hcardΓ]
          _ = d ^ 2 * (d - 1) := by ring
      have hun : Bad.card ≤ BadGH.card + (Finset.univ.biUnion BadP).card :=
        Finset.card_union_le _ _
      have h2n : BadGH.card ≤ 2 * n := by omega
      dsimp [Bn]
      omega
    let Good : Finset (ZMod q) := Finset.univ \ Bad
    have hBn_le_q : Bn ≤ q := by
      have h1 : Bn ≤ 2 * d * Bn := Nat.le_mul_of_pos_left Bn (by omega)
      omega
    have hGood_card : q - Bn ≤ Good.card := by
      have huniv : Good ∪ Bad = Finset.univ :=
        Finset.sdiff_union_of_subset (Finset.subset_univ Bad)
      have hdisj : Disjoint Good Bad := Finset.disjoint_sdiff.symm
      have hsum_card : Good.card + Bad.card = q := by
        rw [← Finset.card_union_of_disjoint hdisj, huniv, Finset.card_univ, ZMod.card]
      omega
    let M : Γ → ℕ := fun γ => Finset.sum Good (fun t => frobPatternCount n q G H t γ)
    have hsumM : Finset.sum (Finset.univ : Finset Γ) M = Good.card * d := by
      dsimp [M]
      rw [Finset.sum_comm]
      have hinner : ∀ t ∈ Good,
          Finset.sum (Finset.univ : Finset Γ) (fun γ => frobPatternCount n q G H t γ) = d := by
        intro t ht
        have htNotBad : t ∉ Bad := (Finset.mem_sdiff.mp ht).2
        have htNotGH : t ∉ BadGH := fun h => htNotBad (Finset.mem_union_left _ h)
        have hSep := hSepGH t htNotGH
        have hGt := p4_monic_sub_C hGM hGD (by omega) t
        have hHt := p4_monic_add_C hHM hHD (by omega) t
        exact frobPatternCount_sum n q G H t hGt.1 hGt.2 hHt.1 hHt.2 hSep.1 hSep.2
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]
    have hubM : ∀ γ : Γ, (M γ : ℝ) ≤ (q : ℝ) + (Kd : ℝ) * Real.sqrt (q : ℝ) := by
      intro γ
      have hle1 : M γ ≤ Finset.sum Good (fun t =>
          ((Finset.univ : Finset (ZMod q)).filter (fun y => evalBiv (P γ) t y = 0)).card) := by
        refine Finset.sum_le_sum ?_
        intro t ht
        have htNotBad : t ∉ Bad := (Finset.mem_sdiff.mp ht).2
        have htNotGH : t ∉ BadGH := fun h => htNotBad (Finset.mem_union_left _ h)
        have htNotP : t ∉ BadP γ := fun h =>
          htNotBad (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨γ, Finset.mem_univ γ, h⟩))
        have hSep := hSepGH t htNotGH
        exact (hPspec γ).2.2.2.2.2 t htNotP hSep.1 hSep.2
      have hle2 : Finset.sum Good (fun t =>
          ((Finset.univ : Finset (ZMod q)).filter (fun y => evalBiv (P γ) t y = 0)).card) ≤
          ((Finset.univ : Finset (ZMod q × ZMod q)).filter
            (fun p => evalBiv (P γ) p.1 p.2 = 0)).card :=
        p4_sum_fiber_le_pair_card (fun t y => evalBiv (P γ) t y = 0) Good
      have hle_nat : (M γ : ℝ) ≤
          (((Finset.univ : Finset (ZMod q × ZMod q)).filter
            (fun p => evalBiv (P γ) p.1 p.2 = 0)).card : ℝ) := by
        exact_mod_cast (hle1.trans hle2)
      have hsp := hPspec γ
      exact hle_nat.trans (hStepanov d hd_pos q hq_step (P γ) hsp.1 hsp.2.1 hsp.2.2.1 hsp.2.2.2.1)
    let γ₀ : Γ := (@p4_cyclicPerm n ⟨by omega⟩ (by omega),
      @p4_cyclicPerm (n - 1) ⟨by omega⟩ (by omega))
    have hMγ0_pos_real : (0 : ℝ) < (M γ₀ : ℝ) := by
      have hsplit : Finset.sum (Finset.univ : Finset Γ) (fun γ => (M γ : ℝ)) =
          (M γ₀ : ℝ) + Finset.sum (Finset.univ.erase γ₀) (fun γ => (M γ : ℝ)) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ γ₀)]
      have herase_card : (Finset.univ.erase γ₀).card = d - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ γ₀), hcardΓ]
      have herase_ub : Finset.sum (Finset.univ.erase γ₀) (fun γ => (M γ : ℝ)) ≤
          ((d : ℝ) - 1) * ((q : ℝ) + (Kd : ℝ) * Real.sqrt (q : ℝ)) := by
        calc Finset.sum (Finset.univ.erase γ₀) (fun γ => (M γ : ℝ))
            ≤ Finset.sum (Finset.univ.erase γ₀)
                (fun _ => (q : ℝ) + (Kd : ℝ) * Real.sqrt (q : ℝ)) :=
                Finset.sum_le_sum (fun γ _ => hubM γ)
          _ = ((Finset.univ.erase γ₀).card : ℝ) *
                ((q : ℝ) + (Kd : ℝ) * Real.sqrt (q : ℝ)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
          _ = ((d : ℝ) - 1) * ((q : ℝ) + (Kd : ℝ) * Real.sqrt (q : ℝ)) := by
                rw [herase_card, Nat.cast_sub hd_pos, Nat.cast_one]
      have hlhs : ((q : ℝ) - (Bn : ℝ)) * (d : ℝ) ≤
          Finset.sum (Finset.univ : Finset Γ) (fun γ => (M γ : ℝ)) := by
        have h1 : (q - Bn) * d ≤ Finset.sum (Finset.univ : Finset Γ) M := by
          rw [hsumM]
          exact Nat.mul_le_mul_right d hGood_card
        have h2 : (((q - Bn) * d : ℕ) : ℝ) ≤
            ((Finset.sum (Finset.univ : Finset Γ) M : ℕ) : ℝ) := by
          exact_mod_cast h1
        rw [Nat.cast_mul, Nat.cast_sub hBn_le_q, Nat.cast_sum] at h2
        exact h2
      have hBn_real : 2 * (d : ℝ) * (Bn : ℝ) < (q : ℝ) := by
        exact_mod_cast hq_Bn
      have hKd_sq_real : (2 * (d : ℝ) * (Kd : ℝ)) ^ 2 < (q : ℝ) := by
        exact_mod_cast hq_Kd
      have hq_nonneg : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
      have hsqrt_pos : (0 : ℝ) < Real.sqrt (q : ℝ) :=
        Real.sqrt_pos.mpr (by exact_mod_cast (Fact.out : q.Prime).pos)
      have hsqrt_sq : Real.sqrt (q : ℝ) * Real.sqrt (q : ℝ) = (q : ℝ) :=
        Real.mul_self_sqrt hq_nonneg
      have hKd_nonneg : (0 : ℝ) ≤ 2 * (d : ℝ) * (Kd : ℝ) := by positivity
      have hKd_lt_sqrt : 2 * (d : ℝ) * (Kd : ℝ) < Real.sqrt (q : ℝ) := by
        nlinarith
      have hKd_real : 2 * (d : ℝ) * (Kd : ℝ) * Real.sqrt (q : ℝ) < (q : ℝ) := by
        nlinarith
      have hKd_sqrt_nonneg : (0 : ℝ) ≤ (Kd : ℝ) * Real.sqrt (q : ℝ) := by positivity
      nlinarith
    have hMγ0_ne : M γ₀ ≠ 0 := by
      have hpos_nat : 0 < M γ₀ := by exact_mod_cast hMγ0_pos_real
      omega
    rcases Finset.exists_ne_zero_of_sum_ne_zero hMγ0_ne with ⟨t, htGood, hcnt_ne⟩
    have hnonempty : Nonempty
        {p : (Fin n → AlgebraicClosure (ZMod q)) × (Fin (n - 1) → AlgebraicClosure (ZMod q)) //
          IsFrobPattern G H t γ₀ p.1 p.2} := by
      by_contra hempty
      rw [not_nonempty_iff] at hempty
      apply hcnt_ne
      change Nat.card _ = 0
      simp
    rcases hnonempty with ⟨⟨ρG, ρH⟩, hInjG, hInjH, hSpG, hSpH, hFG, hFH⟩
    let g : Polynomial (ZMod q) := G - Polynomial.C t
    let h : Polynomial (ZMod q) := H + Polynomial.C t
    have hg := p4_monic_sub_C hGM hGD (by omega) t
    have hh := p4_monic_add_C hHM hHD (by omega) t
    have hg_irred : Irreducible g :=
      irreducible_of_frob_cycle q n (by omega) g hg.1 hg.2 ρG hInjG hSpG γ₀.1
        (@p4_cyclicPerm_trans n ⟨by omega⟩ (by omega)) hFG
    have hh_irred : Irreducible h :=
      irreducible_of_frob_cycle q (n - 1) (by omega) h hh.1 hh.2 ρH hInjH hSpH γ₀.2
        (@p4_cyclicPerm_trans (n - 1) ⟨by omega⟩ (by omega)) hFH
    refine ⟨g, h, hg.1, hh.1, hg.2, hh.2, hg_irred, hh_irred, ?_⟩
    dsimp [g, h]
    rw [← hGHf]
    ring

end BenderTrack4
