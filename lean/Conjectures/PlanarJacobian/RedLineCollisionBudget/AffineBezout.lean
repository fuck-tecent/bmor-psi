import Mathlib

noncomputable section

namespace Conjectures.PlanarJacobian.RedLineCollisionBudgetBezout

open MvPolynomial

private lemma fin2_or (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases i with ⟨n, hn⟩
  rcases n with _ | _ | n
  · exact Or.inl rfl
  · exact Or.inr rfl
  · omega

/-- Ring homomorphism `ℂ[X, Y] →+* (ℂ[U])[V]` sending `X ↦ U` and `Y ↦ V`. -/
def toPoly2Hom : MvPolynomial (Fin 2) ℂ →+* Polynomial (Polynomial ℂ) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C)
    ![Polynomial.C Polynomial.X, Polynomial.X]

/-- Inverse ring homomorphism `(ℂ[U])[V] →+* ℂ[X, Y]` sending `U ↦ X` and `V ↦ Y`. -/
def ofPoly2Hom : Polynomial (Polynomial ℂ) →+* MvPolynomial (Fin 2) ℂ :=
  Polynomial.eval₂RingHom
    (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0))
    (MvPolynomial.X 1)

private lemma toPoly2Hom_C (a : ℂ) :
    toPoly2Hom (MvPolynomial.C a) = Polynomial.C (Polynomial.C a) := by
  simp [toPoly2Hom]

private lemma toPoly2Hom_X0 :
    toPoly2Hom (MvPolynomial.X 0) = Polynomial.C Polynomial.X := by
  simp [toPoly2Hom]

private lemma toPoly2Hom_X1 :
    toPoly2Hom (MvPolynomial.X 1) = Polynomial.X := by
  simp [toPoly2Hom]

private lemma ofPoly2Hom_C (p : Polynomial ℂ) :
    ofPoly2Hom (Polynomial.C p) = Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0) p := by
  simp [ofPoly2Hom]

private lemma ofPoly2Hom_X : ofPoly2Hom Polynomial.X = MvPolynomial.X 1 := by
  simp [ofPoly2Hom]

lemma toPoly2Hom_eval₂_X0 (p : Polynomial ℂ) :
    toPoly2Hom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0) p) = Polynomial.C p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial k a =>
    rw [Polynomial.C_mul_X_pow_eq_monomial.symm, map_mul, map_pow,
      Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X,
      map_mul, map_pow, toPoly2Hom_C, toPoly2Hom_X0,
      Polynomial.C_mul, Polynomial.C_pow]

private lemma ofPoly2Hom_toPoly2Hom (P : MvPolynomial (Fin 2) ℂ) :
    ofPoly2Hom (toPoly2Hom P) = P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [toPoly2Hom_C, ofPoly2Hom_C, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp]
    apply congrArg (p * ·)
    rcases fin2_or i with rfl | rfl
    · rw [toPoly2Hom_X0, ofPoly2Hom_C, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    · rw [toPoly2Hom_X1, ofPoly2Hom_X]

private lemma toPoly2Hom_ofPoly2Hom (F : Polynomial (Polynomial ℂ)) :
    toPoly2Hom (ofPoly2Hom F) = F := by
  induction F using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial k p =>
    rw [Polynomial.C_mul_X_pow_eq_monomial.symm, map_mul, map_pow,
      ofPoly2Hom_C, ofPoly2Hom_X, map_mul, map_pow, toPoly2Hom_eval₂_X0, toPoly2Hom_X1]

/-- Ring equivalence `ℂ[X, Y] ≃+* (ℂ[U])[V]`. -/
def toPoly2 : MvPolynomial (Fin 2) ℂ ≃+* Polynomial (Polynomial ℂ) :=
  { toFun := toPoly2Hom
    invFun := ofPoly2Hom
    left_inv := ofPoly2Hom_toPoly2Hom
    right_inv := toPoly2Hom_ofPoly2Hom
    map_mul' := toPoly2Hom.map_mul, map_add' := toPoly2Hom.map_add }

/-- Shear endomorphism `X ↦ X + c Y, Y ↦ Y`. -/
def shearHom (c : ℂ) : MvPolynomial (Fin 2) ℂ →+* MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    ![MvPolynomial.X 0 + MvPolynomial.C c * MvPolynomial.X 1, MvPolynomial.X 1]

private lemma shearHom_C (c a : ℂ) : shearHom c (MvPolynomial.C a) = MvPolynomial.C a := by
  simp [shearHom]

private lemma shearHom_X0 (c : ℂ) :
    shearHom c (MvPolynomial.X 0) = MvPolynomial.X 0 + MvPolynomial.C c * MvPolynomial.X 1 := by
  simp [shearHom]

private lemma shearHom_X1 (c : ℂ) : shearHom c (MvPolynomial.X 1) = MvPolynomial.X 1 := by
  simp [shearHom]

private lemma shearHom_comp (c₁ c₂ : ℂ) (P : MvPolynomial (Fin 2) ℂ) :
    shearHom c₁ (shearHom c₂ P) = shearHom (c₁ + c₂) P := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [shearHom_C, shearHom_C, shearHom_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp]
    apply congrArg (shearHom (c₁ + c₂) p * ·)
    rcases fin2_or i with rfl | rfl
    · rw [shearHom_X0, map_add, map_mul, shearHom_X0, shearHom_C, shearHom_X1, shearHom_X0, map_add]
      ring
    · rw [shearHom_X1, shearHom_X1, shearHom_X1]

private lemma shearHom_zero (P : MvPolynomial (Fin 2) ℂ) : shearHom 0 P = P := by
  induction P using MvPolynomial.induction_on with
  | C a => exact shearHom_C 0 a
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, hp]
    apply congrArg (p * ·)
    rcases fin2_or i with rfl | rfl
    · rw [shearHom_X0, map_zero, zero_mul, add_zero]
    · exact shearHom_X1 0

/-- Shear ring automorphism of `ℂ[X, Y]`. -/
def shearAut (c : ℂ) : MvPolynomial (Fin 2) ℂ ≃+* MvPolynomial (Fin 2) ℂ :=
  { toFun := shearHom c
    invFun := shearHom (-c)
    left_inv := fun P => by rw [shearHom_comp, neg_add_cancel, shearHom_zero]
    right_inv := fun P => by rw [shearHom_comp, add_neg_cancel, shearHom_zero]
    map_mul' := (shearHom c).map_mul, map_add' := (shearHom c).map_add }

/-- Combined shear and bivariate-to-iterated-polynomial ring equivalence `ℂ[X, Y] ≃+* (ℂ[U])[V]`. -/
def shearPoly (c : ℂ) : MvPolynomial (Fin 2) ℂ ≃+* Polynomial (Polynomial ℂ) :=
  (shearAut c).trans toPoly2

private lemma eval_toPoly2Hom (P : MvPolynomial (Fin 2) ℂ) (u v : ℂ) :
    ((toPoly2Hom P).map (Polynomial.evalRingHom u)).eval v =
      MvPolynomial.eval ![u, v] P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [toPoly2Hom_C, Polynomial.map_C, Polynomial.eval_C, Polynomial.coe_evalRingHom,
      Polynomial.eval_C, MvPolynomial.eval_C]
  | add p q hp hq => simp only [map_add, Polynomial.map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.map_mul, Polynomial.eval_mul, map_mul, hp]
    apply congrArg (MvPolynomial.eval ![u, v] p * ·)
    rcases fin2_or i with rfl | rfl
    · rw [toPoly2Hom_X0, Polynomial.map_C, Polynomial.eval_C, Polynomial.coe_evalRingHom,
        Polynomial.eval_X, MvPolynomial.eval_X, Matrix.cons_val_zero]
    · rw [toPoly2Hom_X1, Polynomial.map_X, Polynomial.eval_X, MvPolynomial.eval_X]
      rfl

private lemma eval_shearHom (c : ℂ) (P : MvPolynomial (Fin 2) ℂ) (u v : ℂ) :
    MvPolynomial.eval ![u, v] (shearHom c P) = MvPolynomial.eval ![u + c * v, v] P := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [shearHom_C, MvPolynomial.eval_C, MvPolynomial.eval_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp]
    apply congrArg (MvPolynomial.eval ![u + c * v, v] p * ·)
    rcases fin2_or i with rfl | rfl
    · rw [shearHom_X0, map_add, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C,
        MvPolynomial.eval_X, MvPolynomial.eval_X]
      rfl
    · rw [shearHom_X1, MvPolynomial.eval_X, MvPolynomial.eval_X]
      rfl

private lemma eval_shearPoly (c : ℂ) (P : MvPolynomial (Fin 2) ℂ) (u v : ℂ) :
    ((shearPoly c P).map (Polynomial.evalRingHom u)).eval v =
      MvPolynomial.eval ![u + c * v, v] P := by
  change ((toPoly2Hom (shearHom c P)).map (Polynomial.evalRingHom u)).eval v = _
  rw [eval_toPoly2Hom, eval_shearHom]

/-- Top-degree homogeneous form of `P` evaluated at `(T, 1)`. -/
def topPoly (P : MvPolynomial (Fin 2) ℂ) (m : ℕ) : Polynomial ℂ :=
  ∑ i ∈ Finset.range (m + 1),
    Polynomial.C (P.coeff (Finsupp.single 0 i + Finsupp.single 1 (m - i))) * Polynomial.X ^ i

private lemma finsupp_fin2_eq (e : Fin 2 →₀ ℕ) :
    e = Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1) := by
  ext i
  rcases fin2_or i with rfl | rfl <;> simp

private lemma finsupp_fin2_sum (e : Fin 2 →₀ ℕ) :
    e.sum (fun _ k => k) = e 0 + e 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]

private lemma coeff_finset_sum_poly {R : Type*} [Semiring R] {ι : Type*}
    (s : Finset ι) (f : ι → Polynomial R) (r : ℕ) :
    (∑ i ∈ s, f i).coeff r = ∑ i ∈ s, (f i).coeff r := by
  simp

private lemma coeff_topPoly (P : MvPolynomial (Fin 2) ℂ) (m i : ℕ) (hi : i ≤ m) :
    (topPoly P m).coeff i = P.coeff (Finsupp.single 0 i + Finsupp.single 1 (m - i)) := by
  unfold topPoly
  rw [coeff_finset_sum_poly, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Ne.symm hji]
  · intro hi'
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)) hi'

private lemma topPoly_ne_zero (P : MvPolynomial (Fin 2) ℂ) (m : ℕ)
    (hm : 1 ≤ m) (hPm : P.totalDegree = m) : topPoly P m ≠ 0 := by
  have hP0 : P ≠ 0 := by
    intro h0; rw [h0, MvPolynomial.totalDegree_zero] at hPm; omega
  have hne : P.support.Nonempty := MvPolynomial.support_nonempty.mpr hP0
  obtain ⟨e, he, hsup⟩ := Finset.exists_mem_eq_sup P.support hne (fun s => s.sum fun _ k => k)
  have hsum : e 0 + e 1 = m := by
    rw [← finsupp_fin2_sum, ← hsup]
    exact hPm
  have hi : e 0 ≤ m := by omega
  have he_eq : e = Finsupp.single 0 (e 0) + Finsupp.single 1 (m - e 0) := by
    conv_lhs => rw [finsupp_fin2_eq e]
    congr 2; omega
  intro htop
  have hc := coeff_topPoly P m (e 0) hi
  rw [htop, Polynomial.coeff_zero, ← he_eq] at hc
  exact (MvPolynomial.mem_support_iff.mp he) hc.symm

private lemma shearPoly_monomial (c : ℂ) (e : Fin 2 →₀ ℕ) (a : ℂ) :
    shearPoly c (MvPolynomial.monomial e a) =
      ∑ k ∈ Finset.range (e 0 + 1),
        Polynomial.C
          (Polynomial.C (a * c ^ k * (Nat.choose (e 0) k : ℂ)) *
            Polynomial.X ^ (e 0 - k)) *
          Polynomial.X ^ (k + e 1) := by
  have hmon : MvPolynomial.monomial e a =
      MvPolynomial.C a * MvPolynomial.X 0 ^ (e 0) * MvPolynomial.X 1 ^ (e 1) := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.monomial_mul_monomial, mul_one,
      ← finsupp_fin2_eq e]
  rw [hmon, map_mul, map_mul, map_pow, map_pow]
  have hC : shearPoly c (MvPolynomial.C a) = Polynomial.C (Polynomial.C a) := by
    change toPoly2Hom (shearHom c (MvPolynomial.C a)) = _
    rw [shearHom_C, toPoly2Hom_C]
  have hX0 : shearPoly c (MvPolynomial.X 0) =
      Polynomial.C (Polynomial.C c) * Polynomial.X + Polynomial.C Polynomial.X := by
    change toPoly2Hom (shearHom c (MvPolynomial.X 0)) = _
    rw [shearHom_X0, map_add, map_mul, toPoly2Hom_X0, toPoly2Hom_C, toPoly2Hom_X1, add_comm]
  have hX1 : shearPoly c (MvPolynomial.X 1) = Polynomial.X := by
    change toPoly2Hom (shearHom c (MvPolynomial.X 1)) = _
    rw [shearHom_X1, toPoly2Hom_X1]
  rw [hC, hX0, hX1, add_pow, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  have hnat : ((Nat.choose (e 0) k : ℕ) : Polynomial (Polynomial ℂ)) =
      Polynomial.C (Polynomial.C (Nat.choose (e 0) k : ℂ)) := by
    simp
  rw [mul_pow, ← Polynomial.C_pow, ← Polynomial.C_pow, ← Polynomial.C_pow,
    pow_add, hnat, Polynomial.C_mul, Polynomial.C_mul, Polynomial.C_mul,
    Polynomial.C_mul, Polynomial.C_mul]
  ring

private lemma shearPoly_coeff_gt (c : ℂ) (P : MvPolynomial (Fin 2) ℂ) (m : ℕ)
    (hPm : P.totalDegree ≤ m) {r : ℕ} (hr : m < r) :
    (shearPoly c P).coeff r = 0 := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum, coeff_finset_sum_poly]
  apply Finset.sum_eq_zero
  intro e he
  have hsum : e 0 + e 1 ≤ m := by
    rw [← finsupp_fin2_sum]
    exact (MvPolynomial.le_totalDegree he).trans hPm
  rw [shearPoly_monomial, coeff_finset_sum_poly]
  apply Finset.sum_eq_zero
  intro k hk
  have hk_le : k ≤ e 0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Polynomial.coeff_C_mul_X_pow]
  have hne : r ≠ k + e 1 := by omega
  simp only [hne, ↓reduceIte]

private lemma shearPoly_coeff_natDegree_le (c : ℂ) (P : MvPolynomial (Fin 2) ℂ) (m r : ℕ)
    (hPm : P.totalDegree ≤ m) :
    ((shearPoly c P).coeff r).natDegree ≤ m - r := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum, coeff_finset_sum_poly]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun e he => ?_⟩
  have hsum : e 0 + e 1 ≤ m := by
    rw [← finsupp_fin2_sum]
    exact (MvPolynomial.le_totalDegree he).trans hPm
  dsimp only [Function.comp_apply]
  rw [shearPoly_monomial, coeff_finset_sum_poly]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun k hk => ?_⟩
  have hk_le : k ≤ e 0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  dsimp only [Function.comp_apply]
  rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs with hkr
  · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [Polynomial.natDegree_X_pow]
    omega
  · simp

private lemma shearPoly_coeff_top (c : ℂ) (P : MvPolynomial (Fin 2) ℂ) (m : ℕ)
    (hPm : P.totalDegree ≤ m) :
    (shearPoly c P).coeff m = Polynomial.C ((topPoly P m).eval c) := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum, coeff_finset_sum_poly]
  have hterm : ∀ e ∈ P.support,
      (shearPoly c (MvPolynomial.monomial e (P.coeff e))).coeff m =
        if e 0 + e 1 = m then Polynomial.C (P.coeff e * c ^ (e 0)) else 0 := by
    intro e he
    have hsum : e 0 + e 1 ≤ m := by
      rw [← finsupp_fin2_sum]
      exact (MvPolynomial.le_totalDegree he).trans hPm
    rw [shearPoly_monomial, coeff_finset_sum_poly]
    by_cases htop : e 0 + e 1 = m
    · simp only [htop, ↓reduceIte]
      rw [Finset.sum_eq_single (e 0)]
      · rw [Polynomial.coeff_C_mul_X_pow]
        simp [htop.symm]
      · intro k hk hne
        have hk_le : k ≤ e 0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [Polynomial.coeff_C_mul_X_pow]
        have hne' : m ≠ k + e 1 := by omega
        simp only [hne', ↓reduceIte]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hnot
    · simp only [htop, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro k hk
      have hk_le : k ≤ e 0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [Polynomial.coeff_C_mul_X_pow]
      have hne' : m ≠ k + e 1 := by omega
      simp only [hne', ↓reduceIte]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  unfold topPoly
  have hev_top : (∑ i ∈ Finset.range (m + 1),
      Polynomial.C (P.coeff (Finsupp.single 0 i + Finsupp.single 1 (m - i))) *
        Polynomial.X ^ i).eval c =
      ∑ i ∈ Finset.range (m + 1),
        P.coeff (Finsupp.single 0 i + Finsupp.single 1 (m - i)) * c ^ i := by
    change Polynomial.evalRingHom c (∑ i ∈ Finset.range (m + 1), _) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp
  rw [hev_top, map_sum]
  let idx : ℕ → (Fin 2 →₀ ℕ) := fun i => Finsupp.single 0 i + Finsupp.single 1 (m - i)
  have hidx_inj : Set.InjOn idx ↑(Finset.range (m + 1)) := by
    intro i _ j _ hij
    have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) hij
    simpa [idx] using h0
  rw [show (∑ i ∈ Finset.range (m + 1), Polynomial.C (P.coeff (idx i) * c ^ i)) =
      ∑ e ∈ (Finset.range (m + 1)).image idx, Polynomial.C (P.coeff e * c ^ (e 0)) from by
    rw [Finset.sum_image hidx_inj]
    apply Finset.sum_congr rfl
    intro i _
    have h0 : idx i 0 = i := by simp [idx]
    rw [h0]]
  apply Finset.sum_subset
  · intro e he
    simp only [Finset.mem_filter] at he
    rw [Finset.mem_image]
    refine ⟨e 0, Finset.mem_range.mpr (by omega), ?_⟩
    dsimp [idx]
    conv_rhs => rw [finsupp_fin2_eq e]
    congr 2; omega
  · intro e he hnot
    simp only [Finset.mem_filter, not_and] at hnot
    rw [Finset.mem_image] at he
    obtain ⟨i, hi, rfl⟩ := he
    have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hsum : idx i 0 + idx i 1 = m := by simp [idx]; omega
    have hns : idx i ∉ P.support := fun hs => hnot hs hsum
    have hcz : P.coeff (idx i) = 0 := MvPolynomial.notMem_support_iff.mp hns
    simp [hcz]

private lemma shearPoly_natDegree_and_lc (c : ℂ) (P : MvPolynomial (Fin 2) ℂ) (m : ℕ)
    (hPm : P.totalDegree ≤ m) (htop : (topPoly P m).eval c ≠ 0) :
    (shearPoly c P).natDegree = m ∧
      (shearPoly c P).leadingCoeff = Polynomial.C ((topPoly P m).eval c) := by
  have hcm : (shearPoly c P).coeff m ≠ 0 := by
    rw [shearPoly_coeff_top c P m hPm]
    exact Polynomial.C_ne_zero.mpr htop
  have hle : (shearPoly c P).natDegree ≤ m := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro r hr
    exact shearPoly_coeff_gt c P m hPm hr
  have hge : m ≤ (shearPoly c P).natDegree := Polynomial.le_natDegree_of_ne_zero hcm
  have hdeg : (shearPoly c P).natDegree = m := le_antisymm hle hge
  refine ⟨hdeg, ?_⟩
  rw [Polynomial.leadingCoeff, hdeg, shearPoly_coeff_top c P m hPm]

private lemma isPrimitive_of_leadingCoeff_C (F : Polynomial (Polynomial ℂ)) (α : ℂ) (hα : α ≠ 0)
    (hlc : F.leadingCoeff = Polynomial.C α) : F.IsPrimitive := by
  rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
  intro r hr
  rcases hr with ⟨G, hG⟩
  have hcoeff : F.coeff F.natDegree = r * G.coeff F.natDegree := by
    rw [hG, Polynomial.coeff_C_mul]
  have hdiv : r ∣ Polynomial.C α := ⟨G.coeff F.natDegree, by rw [← hlc]; exact hcoeff⟩
  have hu : IsUnit (Polynomial.C α) := (Units.mk0 α hα).map Polynomial.C.toMonoidHom |>.isUnit
  exact isUnit_of_dvd_unit hdiv hu

lemma irreducible_map_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) {x : R} : Irreducible (e x) ↔ Irreducible x := by
  constructor
  · intro hx
    refine ⟨fun hu => hx.not_isUnit (hu.map e.toRingHom), fun a b hab => ?_⟩
    have hmul : e x = e a * e b := by rw [← map_mul, hab]
    rcases hx.isUnit_or_isUnit hmul with ha | hb
    · left; simpa using ha.map e.symm.toRingHom
    · right; simpa using hb.map e.symm.toRingHom
  · intro hx
    refine ⟨fun hu => hx.not_isUnit (by simpa using hu.map e.symm.toRingHom), fun a b hab => ?_⟩
    have hmul : x = e.symm a * e.symm b := by
      apply e.injective; simp [hab]
    rcases hx.isUnit_or_isUnit hmul with ha | hb
    · left; simpa using ha.map e.toRingHom
    · right; simpa using hb.map e.toRingHom

private lemma clear_denom_ratFunc (F : Polynomial (RatFunc ℂ)) :
    ∃ (d : Polynomial ℂ) (F₀ : Polynomial (Polynomial ℂ)),
      d ≠ 0 ∧ F₀.map (algebraMap (Polynomial ℂ) (RatFunc ℂ)) =
        Polynomial.C (algebraMap (Polynomial ℂ) (RatFunc ℂ) d) * F := by
  induction F using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨d₁, p₀, hd₁, hp₀⟩ := hp
    obtain ⟨d₂, q₀, hd₂, hq₀⟩ := hq
    refine ⟨d₁ * d₂, Polynomial.C d₂ * p₀ + Polynomial.C d₁ * q₀, mul_ne_zero hd₁ hd₂, ?_⟩
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_C, hp₀, hq₀, map_mul, Polynomial.C_mul]
    ring
  | monomial k r =>
    obtain ⟨⟨a, b⟩, hb⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial ℂ)) r
    have hb0 : (b : Polynomial ℂ) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp b.property
    have hspec : algebraMap (Polynomial ℂ) (RatFunc ℂ) (b : Polynomial ℂ) * r =
        algebraMap (Polynomial ℂ) (RatFunc ℂ) a := by
      rw [← hb]; exact IsLocalization.mk'_spec' (RatFunc ℂ) a b
    refine ⟨(b : Polynomial ℂ), Polynomial.C a * Polynomial.X ^ k, hb0, ?_⟩
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.C_mul_X_pow_eq_monomial.symm, ← mul_assoc, ← Polynomial.C_mul, hspec]

private lemma isCoprime_map_ratFunc (F G : Polynomial (Polynomial ℂ))
    (hFp : F.IsPrimitive) (_hGp : G.IsPrimitive)
    (hcop : ∀ H : Polynomial (Polynomial ℂ), Irreducible H → H ∣ F → H ∣ G → False) :
    IsCoprime
      (F.map (algebraMap (Polynomial ℂ) (RatFunc ℂ)))
      (G.map (algebraMap (Polynomial ℂ) (RatFunc ℂ))) := by
  classical
  let ι := algebraMap (Polynomial ℂ) (RatFunc ℂ)
  have hι_inj : Function.Injective ι := IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ)
  let FK := F.map ι
  let GK := G.map ι
  have hFK_ne : FK ≠ 0 := by
    intro h0
    have hF0 : F = 0 := Polynomial.map_injective ι hι_inj (by simpa [FK] using h0)
    exact hFp.ne_zero hF0
  let D := EuclideanDomain.gcd FK GK
  have hD_ne : D ≠ 0 := by
    intro h0
    exact hFK_ne (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
  by_cases hD0 : D.natDegree = 0
  · have hD_unit : IsUnit D := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hD0]
      have hc0 : D.coeff 0 ≠ 0 := by
        intro hz
        apply hD_ne
        rw [Polynomial.eq_C_of_natDegree_eq_zero hD0, hz, map_zero]
      exact (Units.mk0 (D.coeff 0) hc0).map Polynomial.C.toMonoidHom |>.isUnit
    rcases hD_unit with ⟨u, hu⟩
    refine ⟨(u⁻¹ : (Polynomial (RatFunc ℂ))ˣ) * EuclideanDomain.gcdA FK GK,
      (u⁻¹ : (Polynomial (RatFunc ℂ))ˣ) * EuclideanDomain.gcdB FK GK, ?_⟩
    have hbez := EuclideanDomain.gcd_eq_gcd_ab FK GK
    calc
      (↑u⁻¹ * EuclideanDomain.gcdA FK GK) * FK + (↑u⁻¹ * EuclideanDomain.gcdB FK GK) * GK
          = ↑u⁻¹ * (FK * EuclideanDomain.gcdA FK GK + GK * EuclideanDomain.gcdB FK GK) := by ring
      _ = ↑u⁻¹ * D := by rw [← hbez]
      _ = ↑u⁻¹ * ↑u := by rw [hu]
      _ = 1 := u.inv_val
  · exfalso
    have hD_pos : 1 ≤ D.natDegree := Nat.one_le_iff_ne_zero.mpr hD0
    obtain ⟨d, D₁, hd_ne, hD₁_map⟩ := clear_denom_ratFunc D
    have hιd_ne : ι d ≠ 0 := fun hz => hd_ne (hι_inj (by simpa using hz))
    have hD₁_ne : D₁ ≠ 0 := by
      intro h0
      rw [h0, Polynomial.map_zero] at hD₁_map
      have hC0 : Polynomial.C (ι d) ≠ 0 := Polynomial.C_ne_zero.mpr hιd_ne
      exact mul_ne_zero hC0 hD_ne hD₁_map.symm
    have hD₁_deg : D₁.natDegree = D.natDegree := by
      rw [← Polynomial.natDegree_map_eq_of_injective hι_inj, hD₁_map,
        Polynomial.natDegree_C_mul hιd_ne]
    let H := D₁.primPart
    have hHp : H.IsPrimitive := Polynomial.isPrimitive_primPart D₁
    have hH_eq : D₁ = Polynomial.C D₁.content * H := Polynomial.eq_C_content_mul_primPart D₁
    have hcont_ne : D₁.content ≠ 0 := by
      intro hz; apply hD₁_ne; rw [hH_eq, hz, map_zero, zero_mul]
    have hH_deg : H.natDegree = D.natDegree := by
      rw [← hD₁_deg]
      conv_rhs => rw [hH_eq]
      exact (Polynomial.natDegree_C_mul hcont_ne).symm
    have hH_dvd_D : H.map ι ∣ D := by
      refine ⟨Polynomial.C ((ι d)⁻¹ * ι D₁.content), ?_⟩
      have hmap : D₁.map ι = Polynomial.C (ι D₁.content) * H.map ι := by
        conv_lhs => rw [hH_eq]
        rw [Polynomial.map_mul, Polynomial.map_C]
      rw [hmap] at hD₁_map
      have h1 : Polynomial.C (ι d) * D = Polynomial.C (ι D₁.content) * H.map ι := hD₁_map.symm
      calc
        D = Polynomial.C ((ι d)⁻¹) * (Polynomial.C (ι d) * D) := by
            rw [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hιd_ne, map_one, one_mul]
        _ = Polynomial.C ((ι d)⁻¹) * (Polynomial.C (ι D₁.content) * H.map ι) := by rw [h1]
        _ = H.map ι * Polynomial.C ((ι d)⁻¹ * ι D₁.content) := by
            rw [Polynomial.C_mul]; ring
    have hH_dvd_F : H ∣ F :=
      (hHp.dvd_iff_fraction_map_dvd_fraction_map (K := RatFunc ℂ)).mpr
        (hH_dvd_D.trans (EuclideanDomain.gcd_dvd_left FK GK))
    have hH_dvd_G : H ∣ G :=
      (hHp.dvd_iff_fraction_map_dvd_fraction_map (K := RatFunc ℂ)).mpr
        (hH_dvd_D.trans (EuclideanDomain.gcd_dvd_right FK GK))
    have hH_not_unit : ¬ IsUnit H := by
      intro hu
      have := Polynomial.natDegree_eq_zero_of_isUnit hu
      omega
    obtain ⟨π, hπ_irr, hπ_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hH_not_unit hHp.ne_zero
    exact hcop π hπ_irr (hπ_dvd.trans hH_dvd_F) (hπ_dvd.trans hH_dvd_G)

private lemma common_zeros_finite (P Q : MvPolynomial (Fin 2) ℂ) (m n : ℕ)
    (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hPm : P.totalDegree = m) (hQn : Q.totalDegree = n)
    (hcop : ∀ H : MvPolynomial (Fin 2) ℂ, Irreducible H → H ∣ P → H ∣ Q → False) :
    {z : ℂ × ℂ | MvPolynomial.eval ![z.1, z.2] P = 0 ∧
      MvPolynomial.eval ![z.1, z.2] Q = 0}.Finite := by
  classical
  let Bad0 : Finset ℂ := (topPoly P m).roots.toFinset ∪ (topPoly Q n).roots.toFinset
  obtain ⟨c₀, hc₀⟩ := Infinite.exists_notMem_finset Bad0
  have htopP_ne := topPoly_ne_zero P m hm hPm
  have htopQ_ne := topPoly_ne_zero Q n hn hQn
  have hcP : (topPoly P m).eval c₀ ≠ 0 := by
    intro hz
    apply hc₀
    exact Finset.mem_union_left _ (Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots htopP_ne).mpr hz))
  have hcQ : (topPoly Q n).eval c₀ ≠ 0 := by
    intro hz
    apply hc₀
    exact Finset.mem_union_right _ (Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots htopQ_ne).mpr hz))
  let F := shearPoly c₀ P
  let G := shearPoly c₀ Q
  obtain ⟨hFm, hFlc⟩ := shearPoly_natDegree_and_lc c₀ P m (le_of_eq hPm) hcP
  obtain ⟨hGn, hGlc⟩ := shearPoly_natDegree_and_lc c₀ Q n (le_of_eq hQn) hcQ
  have hFp : F.IsPrimitive := isPrimitive_of_leadingCoeff_C F _ hcP hFlc
  have hGp : G.IsPrimitive := isPrimitive_of_leadingCoeff_C G _ hcQ hGlc
  have hFG_cop : ∀ H : Polynomial (Polynomial ℂ), Irreducible H → H ∣ F → H ∣ G → False := by
    intro H hHirr hHF hHG
    let e := (shearPoly c₀).symm
    have hHirr' : Irreducible (e H) := (irreducible_map_ringEquiv e).mpr hHirr
    have hHP : e H ∣ P := by
      have h1 : e H ∣ e F := map_dvd e.toRingHom hHF
      simpa [e, F] using h1
    have hHQ : e H ∣ Q := by
      have h1 : e H ∣ e G := map_dvd e.toRingHom hHG
      simpa [e, G] using h1
    exact hcop (e H) hHirr' hHP hHQ
  have hcopK := isCoprime_map_ratFunc F G hFp hGp hFG_cop
  rcases hcopK with ⟨UK, VK, hUV⟩
  obtain ⟨d₁, U₀, hd₁, hU₀⟩ := clear_denom_ratFunc UK
  obtain ⟨d₂, V₀, hd₂, hV₀⟩ := clear_denom_ratFunc VK
  let r : Polynomial ℂ := d₁ * d₂
  have hr_ne : r ≠ 0 := mul_ne_zero hd₁ hd₂
  let U := Polynomial.C d₂ * U₀
  let V := Polynomial.C d₁ * V₀
  have hbez : U * F + V * G = Polynomial.C r := by
    let ι := algebraMap (Polynomial ℂ) (RatFunc ℂ)
    have hι_inj : Function.Injective ι := IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ)
    apply Polynomial.map_injective ι hι_inj
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C, Polynomial.map_C,
      hU₀, hV₀]
    have h1 :
        Polynomial.C (ι d₂) * (Polynomial.C (ι d₁) * UK) * F.map ι +
          Polynomial.C (ι d₁) * (Polynomial.C (ι d₂) * VK) * G.map ι =
        Polynomial.C (ι r) * (UK * F.map ι + VK * G.map ι) := by
      simp only [r, map_mul]; ring
    rw [h1, hUV, mul_one]
  let Sfin : Finset (ℂ × ℂ) :=
    r.roots.toFinset.biUnion fun u =>
      (F.map (Polynomial.evalRingHom u)).roots.toFinset.image fun v => (u + c₀ * v, v)
  refine Set.Finite.subset Sfin.finite_toSet ?_
  intro z hz
  rcases z with ⟨s, t⟩
  rcases hz with ⟨hPs, hQs⟩
  let u := s - c₀ * t
  have hu_eq : u + c₀ * t = s := by dsimp [u]; ring
  have hFu : (F.map (Polynomial.evalRingHom u)).eval t = 0 := by
    dsimp [F]; rw [eval_shearPoly, hu_eq]; exact hPs
  have hGu : (G.map (Polynomial.evalRingHom u)).eval t = 0 := by
    dsimp [G]; rw [eval_shearPoly, hu_eq]; exact hQs
  have hru : r.eval u = 0 := by
    have hmap := congrArg (fun H : Polynomial (Polynomial ℂ) =>
      (H.map (Polynomial.evalRingHom u)).eval t) hbez
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      hFu, hGu, mul_zero, add_zero, Polynomial.coe_evalRingHom] at hmap
    exact hmap.symm
  have hFu_ne : F.map (Polynomial.evalRingHom u) ≠ 0 := by
    intro h0
    have hcm := congrArg (fun p : Polynomial ℂ => p.coeff m) h0
    rw [Polynomial.coeff_map, Polynomial.coeff_zero, ← hFm, ← Polynomial.leadingCoeff, hFlc] at hcm
    simp at hcm
    exact hcP hcm
  rw [Finset.mem_coe, Finset.mem_biUnion]
  refine ⟨u, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hr_ne).mpr hru), ?_⟩
  rw [Finset.mem_image]
  exact ⟨t, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hFu_ne).mpr hFu),
    Prod.ext hu_eq rfl⟩

/-- Sylvester matrix of `F` (degree ≤ `m`) and `G` (degree ≤ `n`) over any `CommRing R`. -/
def sylvesterMat {R : Type*} [CommRing R]
    (F G : Polynomial R) (m n : ℕ) : Matrix (Fin (m + n)) (Fin (m + n)) R :=
  Matrix.of fun i j =>
    if i.val < n then
      if i.val ≤ j.val then F.coeff (j.val - i.val) else 0
    else
      if i.val - n ≤ j.val then G.coeff (j.val - (i.val - n)) else 0

private lemma sylvesterMat_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (F G : Polynomial R) (m n : ℕ) :
    (sylvesterMat F G m n).map φ = sylvesterMat (F.map φ) (G.map φ) m n := by
  ext i j
  simp only [Matrix.map_apply, sylvesterMat, Matrix.of_apply]
  split_ifs <;> simp [Polynomial.coeff_map]

private lemma sum_shift_poly_eval {R : Type*} [CommRing R] (p : Polynomial R)
    (d N r : ℕ) (hdeg : p.natDegree ≤ d) (hr : r + d < N) (v : R) :
    (∑ j : Fin N, (if r ≤ j.val then p.coeff (j.val - r) else 0) * v ^ j.val) =
      v ^ r * p.eval v := by
  classical
  rw [Fin.sum_univ_eq_sum_range (fun j => (if r ≤ j then p.coeff (j - r) else 0) * v ^ j) N,
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Finset.mul_sum]
  have himg : (∑ k ∈ Finset.range (d + 1), v ^ r * (p.coeff k * v ^ k)) =
      ∑ j ∈ (Finset.range (d + 1)).image (fun k => r + k),
        (if r ≤ j then p.coeff (j - r) else 0) * v ^ j := by
    rw [Finset.sum_image (fun a _ b _ h => Nat.add_left_cancel h)]
    apply Finset.sum_congr rfl
    intro k _
    have hle : r ≤ r + k := Nat.le_add_right r k
    simp only [hle, ↓reduceIte, Nat.add_sub_cancel_left, pow_add]
    ring
  rw [himg]
  symm
  apply Finset.sum_subset
  · intro j hj
    rcases Finset.mem_image.mp hj with ⟨k, hk, rfl⟩
    have hk' := Finset.mem_range.mp hk
    exact Finset.mem_range.mpr (by omega)
  · intro j _ hnot
    by_cases hle : r ≤ j
    · simp only [hle, ↓reduceIte]
      have hgt : d < j - r := by
        by_contra hle'
        apply hnot
        exact Finset.mem_image.mpr ⟨j - r, Finset.mem_range.mpr (by omega), by omega⟩
      have hcz : p.coeff (j - r) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      simp [hcz]
    · simp only [hle, ↓reduceIte, zero_mul]

private lemma sylvesterMat_det_eval_eq_zero (F G : Polynomial (Polynomial ℂ)) (m n : ℕ)
    (hm : 1 ≤ m) (hFdeg : F.natDegree ≤ m) (hGdeg : G.natDegree ≤ n) (u v : ℂ)
    (hFu : (F.map (Polynomial.evalRingHom u)).eval v = 0)
    (hGu : (G.map (Polynomial.evalRingHom u)).eval v = 0) :
    (sylvesterMat F G m n).det.eval u = 0 := by
  let ev := Polynomial.evalRingHom u
  have hmap_det : ((sylvesterMat F G m n).det).eval u =
      ((sylvesterMat F G m n).map ev).det := by
    simpa [ev] using RingHom.map_det ev (sylvesterMat F G m n)
  rw [hmap_det, sylvesterMat_map]
  let F_u := F.map ev
  let G_u := G.map ev
  have hFu_deg : F_u.natDegree ≤ m := Polynomial.natDegree_map_le.trans hFdeg
  have hGu_deg : G_u.natDegree ≤ n := Polynomial.natDegree_map_le.trans hGdeg
  let w : Fin (m + n) → ℂ := fun j => v ^ j.val
  have hw_ne : w ≠ 0 := by
    intro h0
    have h00 := congrFun h0 ⟨0, by omega⟩
    simp [w] at h00
  have hmul : (sylvesterMat F_u G_u m n).mulVec w = 0 := by
    funext i
    simp only [Matrix.mulVec, dotProduct, sylvesterMat, Matrix.of_apply, Pi.zero_apply, w]
    by_cases hi : i.val < n
    · simp only [hi, ↓reduceIte]
      rw [sum_shift_poly_eval F_u m (m + n) i.val hFu_deg (by omega) v, hFu, mul_zero]
    · simp only [hi, ↓reduceIte]
      rw [sum_shift_poly_eval G_u n (m + n) (i.val - n) hGu_deg (by omega) v, hGu, mul_zero]
  exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨w, hw_ne, hmul⟩

private lemma poly_from_vec_coeff {K : Type*} [Field K] {N : ℕ} (v : Fin N → K) (k : ℕ) :
    (∑ i : Fin N, Polynomial.C (v i) * Polynomial.X ^ i.val).coeff k =
      if h : k < N then v ⟨k, h⟩ else 0 := by
  rw [coeff_finset_sum_poly]
  split_ifs with hk
  · rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro i _ hne
      have hne' : i.val ≠ k := fun h => hne (Fin.ext h)
      simp [Ne.symm hne']
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · apply Finset.sum_eq_zero
    intro i _
    have hne' : k ≠ i.val := by omega
    simp [hne']

private lemma poly_from_vec_natDegree_lt {K : Type*} [Field K] {N : ℕ} (hN : 1 ≤ N)
    (v : Fin N → K) :
    (∑ i : Fin N, Polynomial.C (v i) * Polynomial.X ^ i.val).natDegree < N := by
  refine lt_of_le_of_lt ?_ (Nat.sub_lt hN Nat.zero_lt_one)
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [poly_from_vec_coeff]
  have hnot : ¬ k < N := by omega
  simp only [hnot, ↓reduceDIte]

private lemma coeff_poly_from_vec_mul {K : Type*} [Field K] {N : ℕ}
    (v : Fin N → K) (F : Polynomial K) (j : ℕ) :
    ((∑ r : Fin N, Polynomial.C (v r) * Polynomial.X ^ r.val) * F).coeff j =
      ∑ r : Fin N, (if r.val ≤ j then F.coeff (j - r.val) else 0) * v r := by
  rw [Finset.sum_mul, coeff_finset_sum_poly]
  apply Finset.sum_congr rfl
  intro r _
  rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
  split_ifs <;> ring

private lemma sylvesterMat_det_ne_zero (F G : Polynomial (Polynomial ℂ)) (m n : ℕ)
    (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hFm : F.natDegree = m) (hGn : G.natDegree = n)
    (hcop : IsCoprime
      (F.map (algebraMap (Polynomial ℂ) (RatFunc ℂ)))
      (G.map (algebraMap (Polynomial ℂ) (RatFunc ℂ)))) :
    (sylvesterMat F G m n).det ≠ 0 := by
  classical
  let ι := algebraMap (Polynomial ℂ) (RatFunc ℂ)
  have hι_inj : Function.Injective ι := IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ)
  let FK := F.map ι
  let GK := G.map ι
  have hFK_deg : FK.natDegree = m := by
    rw [Polynomial.natDegree_map_eq_of_injective hι_inj, hFm]
  have hGK_deg : GK.natDegree = n := by
    rw [Polynomial.natDegree_map_eq_of_injective hι_inj, hGn]
  have hGK_ne : GK ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hGK_deg; omega
  intro hdet0
  have hdetK : (sylvesterMat FK GK m n).transpose.det = 0 := by
    rw [Matrix.det_transpose, ← sylvesterMat_map]
    have hmd : ((sylvesterMat F G m n).map ι).det = ι (sylvesterMat F G m n).det :=
      (RingHom.map_det ι (sylvesterMat F G m n)).symm
    rw [hmd, hdet0, map_zero]
  obtain ⟨vec, hvec_ne, hvec_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetK
  let vA : Fin n → RatFunc ℂ := fun r => vec ⟨r.val, by omega⟩
  let vB : Fin m → RatFunc ℂ := fun s => vec ⟨n + s.val, by omega⟩
  let A : Polynomial (RatFunc ℂ) := ∑ r : Fin n, Polynomial.C (vA r) * Polynomial.X ^ r.val
  let B : Polynomial (RatFunc ℂ) := ∑ s : Fin m, Polynomial.C (vB s) * Polynomial.X ^ s.val
  have hA_deg : A.natDegree < n := poly_from_vec_natDegree_lt hn vA
  have hB_deg : B.natDegree < m := poly_from_vec_natDegree_lt hm vB
  have hAB_ne : A ≠ 0 ∨ B ≠ 0 := by
    by_contra hboth
    push Not at hboth
    apply hvec_ne
    funext i
    by_cases hi : i.val < n
    · have hc := congrArg (fun p : Polynomial (RatFunc ℂ) => p.coeff i.val) hboth.1
      rw [poly_from_vec_coeff] at hc
      simp only [hi, ↓reduceDIte, Polynomial.coeff_zero] at hc
      simpa [vA] using hc
    · have hsub : i.val - n < m := by omega
      have hc := congrArg (fun p : Polynomial (RatFunc ℂ) => p.coeff (i.val - n)) hboth.2
      rw [poly_from_vec_coeff] at hc
      simp only [hsub, ↓reduceDIte, Polynomial.coeff_zero] at hc
      have heq : (⟨n + (i.val - n), by omega⟩ : Fin (m + n)) = i :=
        Fin.ext (show n + (i.val - n) = i.val by omega)
      simpa [vB, heq] using hc
  have hcomb : A * FK + B * GK = 0 := by
    ext j
    rw [Polynomial.coeff_add, Polynomial.coeff_zero]
    by_cases hj : j < m + n
    · have hrow := congrFun hvec_mul ⟨j, hj⟩
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, sylvesterMat,
        Matrix.of_apply, Pi.zero_apply] at hrow
      have hsplit : (∑ i : Fin (m + n),
            (if i.val < n then
              if i.val ≤ j then FK.coeff (j - i.val) else 0
            else
              if i.val - n ≤ j then GK.coeff (j - (i.val - n)) else 0) * vec i) =
          (∑ r : Fin n, (if r.val ≤ j then FK.coeff (j - r.val) else 0) * vA r) +
          (∑ s : Fin m, (if s.val ≤ j then GK.coeff (j - s.val) else 0) * vB s) := by
        let g : ℕ → RatFunc ℂ := fun i =>
          if h : i < m + n then
            (if i < n then
              if i ≤ j then FK.coeff (j - i) else 0
            else
              if i - n ≤ j then GK.coeff (j - (i - n)) else 0) * vec ⟨i, h⟩
          else 0
        have hlhs : (∑ i : Fin (m + n),
              (if i.val < n then
                if i.val ≤ j then FK.coeff (j - i.val) else 0
              else
                if i.val - n ≤ j then GK.coeff (j - (i.val - n)) else 0) * vec i) =
            ∑ i ∈ Finset.range (m + n), g i := by
          rw [← Fin.sum_univ_eq_sum_range g (m + n)]
          apply Finset.sum_congr rfl
          intro i _
          simp only [g, i.isLt, ↓reduceDIte, Fin.eta]
        rw [hlhs, show m + n = n + m by omega, Finset.sum_range_add]
        congr 1
        · rw [← Fin.sum_univ_eq_sum_range g n]
          apply Finset.sum_congr rfl
          intro r _
          have hr1 : r.val < m + n := by omega
          have hr2 : r.val < n := r.isLt
          simp only [g, hr1, ↓reduceDIte, hr2, ↓reduceIte, vA]
        · rw [← Fin.sum_univ_eq_sum_range (fun s => g (n + s)) m]
          apply Finset.sum_congr rfl
          intro s _
          have hs1 : n + s.val < m + n := by omega
          have hs2 : ¬ (n + s.val < n) := by omega
          simp only [g, hs1, ↓reduceDIte, hs2, ↓reduceIte, Nat.add_sub_cancel_left, vB]
      rw [coeff_poly_from_vec_mul, coeff_poly_from_vec_mul, ← hsplit]
      exact hrow
    · have hAF0 : (A * FK).coeff j = 0 := by
        apply Polynomial.coeff_eq_zero_of_natDegree_lt
        exact lt_of_le_of_lt Polynomial.natDegree_mul_le (by omega)
      have hBG0 : (B * GK).coeff j = 0 := by
        apply Polynomial.coeff_eq_zero_of_natDegree_lt
        exact lt_of_le_of_lt Polynomial.natDegree_mul_le (by omega)
      rw [hAF0, hBG0, add_zero]
  have hG_dvd_AF : GK ∣ A * FK := ⟨-B, by linear_combination hcomb⟩
  have hG_dvd_A : GK ∣ A := hcop.symm.dvd_of_dvd_mul_right hG_dvd_AF
  by_cases hA0 : A = 0
  · rw [hA0, zero_mul, zero_add] at hcomb
    have hB0 : B = 0 := (mul_eq_zero.mp hcomb).resolve_right hGK_ne
    exact hAB_ne.elim (fun h => h hA0) (fun h => h hB0)
  · have hle := Polynomial.natDegree_le_of_dvd hG_dvd_A hA0
    omega

private lemma natDegree_units_int_smul (u : ℤˣ) (p : Polynomial ℂ) :
    (u • p).natDegree = p.natDegree := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · simp [Polynomial.natDegree_neg]

private lemma sylvesterMat_det_natDegree_le (F G : Polynomial (Polynomial ℂ)) (m n : ℕ)
    (hFgt : ∀ r, m < r → F.coeff r = 0)
    (hGgt : ∀ r, n < r → G.coeff r = 0)
    (hFdeg : ∀ r, (F.coeff r).natDegree ≤ m - r)
    (hGdeg : ∀ r, (G.coeff r).natDegree ≤ n - r) :
    (sylvesterMat F G m n).det.natDegree ≤ m * n := by
  let M := sylvesterMat F G m n
  change M.det.natDegree ≤ m * n
  rw [Matrix.det_apply]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun σ _ => ?_⟩
  dsimp only [Function.comp_apply]
  rw [natDegree_units_int_smul]
  by_cases hprod0 : (∏ i : Fin (m + n), M (σ i) i) = 0
  · rw [hprod0, Polynomial.natDegree_zero]; exact Nat.zero_le _
  · have hfac_ne : ∀ i : Fin (m + n), M (σ i) i ≠ 0 := by
      intro i hi
      exact hprod0 (Finset.prod_eq_zero (Finset.mem_univ i) hi)
    let rowWt : Fin (m + n) → ℕ := fun i => (if i.val < n then m else 0) + i.val
    have hpt : ∀ i : Fin (m + n), (M (σ i) i).natDegree + i.val ≤ rowWt (σ i) := by
      intro i
      have hne := hfac_ne i
      dsimp only [M, sylvesterMat, Matrix.of_apply, rowWt] at hne ⊢
      by_cases hlt : (σ i).val < n
      · simp only [hlt, ↓reduceIte] at hne ⊢
        by_cases hle : (σ i).val ≤ i.val
        · simp only [hle, ↓reduceIte] at hne ⊢
          have hsub_le : i.val - (σ i).val ≤ m := by
            by_contra hgt
            exact hne (hFgt _ (by omega))
          have hd := hFdeg (i.val - (σ i).val)
          omega
        · simp only [hle, ↓reduceIte] at hne
          exact (hne rfl).elim
      · simp only [hlt, ↓reduceIte] at hne ⊢
        by_cases hle : (σ i).val - n ≤ i.val
        · simp only [hle, ↓reduceIte] at hne ⊢
          have hsub_le : i.val - ((σ i).val - n) ≤ n := by
            by_contra hgt
            exact hne (hGgt _ (by omega))
          have hd := hGdeg (i.val - ((σ i).val - n))
          omega
        · simp only [hle, ↓reduceIte] at hne
          exact (hne rfl).elim
    have hsum_le : (∑ i : Fin (m + n), (M (σ i) i).natDegree) +
        ∑ i : Fin (m + n), i.val ≤ ∑ i : Fin (m + n), rowWt (σ i) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => hpt i
    have hsum_wt : (∑ i : Fin (m + n), rowWt (σ i)) =
        m * n + ∑ i : Fin (m + n), i.val := by
      rw [Equiv.sum_comp σ rowWt]
      dsimp only [rowWt]
      rw [Finset.sum_add_distrib]
      congr 1
      rw [Fin.sum_univ_eq_sum_range (fun x => if x < n then m else 0) (m + n),
        show m + n = n + m by omega, Finset.sum_range_add]
      have h1 : (∑ x ∈ Finset.range n, if x < n then m else 0) = m * n := by
        have hc : ∀ x ∈ Finset.range n, (if x < n then m else 0) = m := fun x hx => by
          have hx' := Finset.mem_range.mp hx
          simp only [hx', ↓reduceIte]
        rw [Finset.sum_congr rfl hc]
        simp [mul_comm]
      have h2 : (∑ x ∈ Finset.range m, if n + x < n then m else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro x _
        have hnot : ¬ (n + x < n) := by omega
        simp only [hnot, ↓reduceIte]
      rw [h1, h2, add_zero]
    have hdeg_sum : (∑ i : Fin (m + n), (M (σ i) i).natDegree) ≤ m * n := by
      omega
    exact (Polynomial.natDegree_prod_le _ _).trans hdeg_sum

/-- Affine Bézout bound for two coprime bivariate complex polynomials of total degrees `m, n ≥ 1`. -/
theorem affine_bezout_card (P Q : MvPolynomial (Fin 2) ℂ) (m n : ℕ)
    (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hPm : P.totalDegree = m) (hQn : Q.totalDegree = n)
    (hcop : ∀ H : MvPolynomial (Fin 2) ℂ, Irreducible H → H ∣ P → H ∣ Q → False) :
    let Z : Set (ℂ × ℂ) :=
      {z | MvPolynomial.eval ![z.1, z.2] P = 0 ∧ MvPolynomial.eval ![z.1, z.2] Q = 0}
    Z.Finite ∧ Z.ncard ≤ m * n := by
  classical
  dsimp only
  set Z : Set (ℂ × ℂ) :=
    {z | MvPolynomial.eval ![z.1, z.2] P = 0 ∧ MvPolynomial.eval ![z.1, z.2] Q = 0}
  have hZfin : Z.Finite := common_zeros_finite P Q m n hm hn hPm hQn hcop
  refine ⟨hZfin, ?_⟩
  let Zfin : Finset (ℂ × ℂ) := hZfin.toFinset
  let Bad : Finset ℂ :=
    (topPoly P m).roots.toFinset ∪
    (topPoly Q n).roots.toFinset ∪
    (Zfin ×ˢ Zfin).image (fun p => (p.1.1 - p.2.1) / (p.1.2 - p.2.2))
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset Bad
  have htopP_ne := topPoly_ne_zero P m hm hPm
  have htopQ_ne := topPoly_ne_zero Q n hn hQn
  have hcP : (topPoly P m).eval c ≠ 0 := by
    intro hz
    apply hc
    exact Finset.mem_union_left _ (Finset.mem_union_left _
      (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots htopP_ne).mpr hz)))
  have hcQ : (topPoly Q n).eval c ≠ 0 := by
    intro hz
    apply hc
    exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots htopQ_ne).mpr hz)))
  let F := shearPoly c P
  let G := shearPoly c Q
  obtain ⟨hFm, hFlc⟩ := shearPoly_natDegree_and_lc c P m (le_of_eq hPm) hcP
  obtain ⟨hGn, hGlc⟩ := shearPoly_natDegree_and_lc c Q n (le_of_eq hQn) hcQ
  have hFp : F.IsPrimitive := isPrimitive_of_leadingCoeff_C F _ hcP hFlc
  have hGp : G.IsPrimitive := isPrimitive_of_leadingCoeff_C G _ hcQ hGlc
  have hFG_cop : ∀ H : Polynomial (Polynomial ℂ), Irreducible H → H ∣ F → H ∣ G → False := by
    intro H hHirr hHF hHG
    let e := (shearPoly c).symm
    have hHirr' : Irreducible (e H) := (irreducible_map_ringEquiv e).mpr hHirr
    have hHP : e H ∣ P := by
      have h1 : e H ∣ e F := map_dvd e.toRingHom hHF
      simpa [e, F] using h1
    have hHQ : e H ∣ Q := by
      have h1 : e H ∣ e G := map_dvd e.toRingHom hHG
      simpa [e, G] using h1
    exact hcop (e H) hHirr' hHP hHQ
  have hcopK := isCoprime_map_ratFunc F G hFp hGp hFG_cop
  let R : Polynomial ℂ := (sylvesterMat F G m n).det
  have hR_ne : R ≠ 0 := sylvesterMat_det_ne_zero F G m n hm hn hFm hGn hcopK
  have hR_deg : R.natDegree ≤ m * n :=
    sylvesterMat_det_natDegree_le F G m n
      (fun r hr => shearPoly_coeff_gt c P m (le_of_eq hPm) hr)
      (fun r hr => shearPoly_coeff_gt c Q n (le_of_eq hQn) hr)
      (fun r => shearPoly_coeff_natDegree_le c P m r (le_of_eq hPm))
      (fun r => shearPoly_coeff_natDegree_le c Q n r (le_of_eq hQn))
  let proj : ℂ × ℂ → ℂ := fun z => z.1 - c * z.2
  have hinj : Set.InjOn proj ↑Zfin := by
    intro z₁ hz₁ z₂ hz₂ hproj
    dsimp only [proj] at hproj
    by_cases h2 : z₁.2 = z₂.2
    · have h1 : z₁.1 = z₂.1 := by linear_combination hproj + c * h2
      exact Prod.ext h1 h2
    · exfalso
      have hsub_ne : z₁.2 - z₂.2 ≠ 0 := sub_ne_zero.mpr h2
      have hc_eq : (z₁.1 - z₂.1) / (z₁.2 - z₂.2) = c := by
        rw [div_eq_iff hsub_ne]
        linear_combination hproj
      apply hc
      refine Finset.mem_union_right _ (Finset.mem_image.mpr ?_)
      exact ⟨(z₁, z₂), Finset.mem_product.mpr ⟨Finset.mem_coe.mp hz₁, Finset.mem_coe.mp hz₂⟩, hc_eq⟩
  have hmaps : Zfin.image proj ⊆ R.roots.toFinset := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨⟨s, t⟩, hst, rfl⟩
    have hstZ : (s, t) ∈ Z := hZfin.mem_toFinset.mp hst
    have hu_eq : (s - c * t) + c * t = s := by ring
    have hFu : (F.map (Polynomial.evalRingHom (s - c * t))).eval t = 0 := by
      dsimp [F]; rw [eval_shearPoly, hu_eq]; exact hstZ.1
    have hGu : (G.map (Polynomial.evalRingHom (s - c * t))).eval t = 0 := by
      dsimp [G]; rw [eval_shearPoly, hu_eq]; exact hstZ.2
    have hRu : R.eval (s - c * t) = 0 :=
      sylvesterMat_det_eval_eq_zero F G m n hm (le_of_eq hFm) (le_of_eq hGn)
        (s - c * t) t hFu hGu
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hR_ne).mpr hRu)
  have hcard1 : Z.ncard = Zfin.card := Set.ncard_eq_toFinset_card Z hZfin
  have hcard2 : Zfin.card = (Zfin.image proj).card := (Finset.card_image_of_injOn hinj).symm
  have hcard3 : (Zfin.image proj).card ≤ R.roots.toFinset.card := Finset.card_le_card hmaps
  have hcard4 : R.roots.toFinset.card ≤ R.roots.card := Multiset.toFinset_card_le R.roots
  have hcard5 : R.roots.card ≤ R.natDegree := Polynomial.card_roots' R
  omega

end Conjectures.PlanarJacobian.RedLineCollisionBudgetBezout

end
