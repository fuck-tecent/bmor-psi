import Conjectures.Goldbach.AlreadFourTerm.Abc.VanishingBounds
import Conjectures.Goldbach.AlreadFourTerm.Higher.CharacteristicReduction
import Conjectures.Goldbach.AlreadFourTerm.Higher.DegreeTransfer
import Conjectures.Goldbach.AlreadFourTerm.Higher.Elimination
import Conjectures.Goldbach.AlreadFourTerm.Higher.FunctionFields
import Conjectures.Goldbach.AlreadFourTerm.Higher.GrowthCalculus
import Conjectures.Goldbach.AlreadFourTerm.Higher.HeightCovers
import Conjectures.Goldbach.AlreadFourTerm.Higher.PositiveCharacteristic


/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0
Proof by Levent Alpöge, an anonymous collaborator and Claude.
https://github.com/AndrewVSutherland/alpoge-anon-claude
本文件由 project-12 原始证明移植到 v4.36.0，重新组织模块与依赖。
完整许可及原作声明见 AlreadFourTerm.lean。
-/

/- P.M02903 -/
section
noncomputable section
namespace Arithmetic.V.w618655.CardAbs
open MvPolynomial Finset Arithmetic.submoduleMatrix.w930355

private theorem w657288 {τ K : Type} [CommRing K] (y : τ → K) (x : K) (H : MvPolynomial (Option τ) ℤ) :
    aeval (fun o : Option τ => o.elim x y) H =
      ∑ i ∈ range ((optionEquivLeft ℤ τ H).natDegree + 1), aeval y ((optionEquivLeft ℤ τ H).coeff i) * x ^ i := by
  have h : aeval (fun o : Option τ => o.elim x y) H =
      Polynomial.eval₂ (aeval y).toRingHom x (optionEquivLeft ℤ τ H) := by
    induction H using MvPolynomial.induction_on with
    | C a => rw [optionEquivLeft_C, Polynomial.eval₂_C]; simp
    | add p q hp hq => simp [hp, hq, Polynomial.eval₂_add]
    | mul_X p o hp =>
      cases o with
      | none => simp [hp, Polynomial.eval₂_mul]
      | some i => simp [hp, Polynomial.eval₂_mul, optionEquivLeft_X_some]
  rw [h, Polynomial.eval₂_eq_sum_range]
  rfl

private theorem rEqZero_5 {τ K : Type} [Field K] [CharZero K] {y : τ → K} (hy : AlgebraicIndependent ℚ y)
    {P : MvPolynomial τ ℤ} (hP : aeval y P = 0) : P = 0 := by
  have h := hy.eq_zero_of_aeval_eq_zero (map (algebraMap ℤ ℚ) P) (by rw [aeval_map_algebraMap]; exact hP)
  exact map_injective _ (algebraMap ℤ ℚ).injective_int (by simpa using h)

private theorem w510550 {τ : Type} (H : MvPolynomial (Option τ) ℤ) (i : ℕ) :
    w526300 ((optionEquivLeft ℤ τ H).coeff i) ≤ w526300 H := by
  classical
  unfold w526300
  have hinj : Set.InjOn (fun m : τ →₀ ℕ => m.optionElim i) ((optionEquivLeft ℤ τ H).coeff i).support := by
    intro m _ m' _ h
    ext x
    simpa using congrArg (fun f : Option τ →₀ ℕ => f (some x)) h
  calc ∑ m ∈ ((optionEquivLeft ℤ τ H).coeff i).support, (((optionEquivLeft ℤ τ H).coeff i).coeff m).natAbs
      = ∑ s ∈ ((optionEquivLeft ℤ τ H).coeff i).support.image (fun m => m.optionElim i), (H.coeff s).natAbs := by
        rw [sum_image hinj]
        exact sum_congr rfl fun m _ => by rw [optionEquivLeft_coeff_coeff]
    _ ≤ ∑ s ∈ H.support, (H.coeff s).natAbs := by
        refine sum_le_sum_of_subset (fun s hs => ?_)
        obtain ⟨m, hm, rfl⟩ := mem_image.1 hs
        exact (mem_support_coeff_optionEquivLeft ℤ).1 hm

private theorem w345065 {τ K : Type} [Field K] [CharZero K] {y : τ → K} (hy : AlgebraicIndependent ℚ y)
    {g : ℕ} {x : K} (hx : w854558 g y x) : ∃ (d : ℕ) (p : ℕ → MvPolynomial τ ℤ), 0 < d ∧ d ≤ g ∧
      (∀ i, (p i).totalDegree ≤ g ∧ w526300 (p i) ≤ 2 ^ g) ∧ aeval y (p d) ≠ 0 ∧
      ∑ i ∈ range (d + 1), aeval y (p i) * x ^ i = 0 := by
  obtain ⟨H, hH0, ⟨hdegAux, hl1Aux⟩, htRank⟩ := hx
  set W := optionEquivLeft ℤ τ H with hW
  have hPolyGtMap : W ≠ 0 := by simpa [hW] using hH0
  have hlead : aeval y W.leadingCoeff ≠ 0 := fun h =>
    hPolyGtMap (Polynomial.leadingCoeff_eq_zero.1 (rEqZero_5 hy h))
  have hsum := w657288 y x H
  rw [htRank] at hsum
  refine ⟨W.natDegree, W.coeff, ?_, ?_, fun i => ⟨?_, ?_⟩, hlead, hsum.symm⟩
  · rcases Nat.eq_zero_or_pos W.natDegree with h | h
    · exfalso
      rw [h] at hsum
      simp only [zero_add, range_one, sum_singleton, pow_zero, mul_one] at hsum
      exact hlead (by rw [Polynomial.leadingCoeff, h]; exact hsum.symm)
    · exact h
  · rw [hW, natDegree_optionEquivLeft]
    exact (degreeOf_le_totalDegree _ _).trans hdegAux
  · exact (totalDegree_coeff_optionEquivLeft_le ℤ τ _ _).trans hdegAux
  · exact (w510550 H i).trans hl1Aux

private theorem w294053 {τ : Type} (P Q : MvPolynomial τ ℤ) : w526300 (P - Q) ≤ w526300 P + w526300 Q := by
  rw [sub_eq_add_neg]
  exact (w187810 _ _).trans (by rw [w423254])

private theorem w319761 {τ K : Type} [CommRing K] (y : τ → K) (x : K) {g d : ℕ} (p : ℕ → MvPolynomial τ ℤ)
    (hd : 0 < d) (hp : ∀ i, (p i).totalDegree ≤ g ∧ w526300 (p i) ≤ 2 ^ g)
    (hrel : ∑ i ∈ range (d + 1), aeval y (p i) * x ^ i = 0) (k : ℕ) :
    ∃ c : ℕ → MvPolynomial τ ℤ, (∀ j, (c j).totalDegree ≤ k * g ∧ w526300 (c j) ≤ 2 ^ ((g + 1) * k)) ∧
      aeval y (p d) ^ k * x ^ k = ∑ j ∈ range d, aeval y (c j) * x ^ j := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  have w881007 : ∑ j ∈ range (e + 1), aeval y (p j) * x ^ j = -(aeval y (p (e + 1)) * x ^ (e + 1)) := by
    rw [sum_range_succ] at hrel
    linear_combination hrel
  induction k with
  | zero =>
    refine ⟨fun j => if j = 0 then 1 else 0, fun j => ?_, ?_⟩
    · dsimp only
      split_ifs <;> simp [w775602, w802252]
    · rw [sum_range_succ']
      simp
  | succ k ih =>
    obtain ⟨c, hc, heq⟩ := ih
    set a := p (e + 1)
    refine ⟨fun j => (if j = 0 then 0 else a * c (j - 1)) - c e * p j, fun j => ⟨?_, ?_⟩, ?_⟩
    · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
      · split_ifs
        · simp
        · refine (totalDegree_mul _ _).trans ?_
          have := (hp (e + 1)).1
          have := (hc (j - 1)).1
          nlinarith
      · refine (totalDegree_mul _ _).trans ?_
        have := (hp j).1
        have := (hc e).1
        nlinarith
    · refine (w294053 _ _).trans ?_
      have h1 : w526300 (if j = 0 then 0 else a * c (j - 1)) ≤ 2 ^ g * 2 ^ ((g + 1) * k) := by
        split_ifs
        · simp [w802252]
        · exact (w748342 _ _).trans (Nat.mul_le_mul (hp (e + 1)).2 (hc (j - 1)).2)
      have h2 : w526300 (c e * p j) ≤ 2 ^ ((g + 1) * k) * 2 ^ g :=
        (w748342 _ _).trans (Nat.mul_le_mul (hc e).2 (hp j).2)
      have h3 : 2 ^ ((g + 1) * (k + 1)) = 2 * (2 ^ g * 2 ^ ((g + 1) * k)) := by
        rw [show (g + 1) * (k + 1) = (g + 1) * k + g + 1 by ring, pow_succ, pow_add]
        ring
      rw [h3]
      linarith
    · have h1 : ∀ j, aeval y ((if j = 0 then 0 else a * c (j - 1)) - c e * p j) * x ^ j =
          (if j = 0 then 0 else aeval y a * aeval y (c (j - 1)) * x ^ j) - aeval y (c e) * (aeval y (p j) * x ^ j) := by
        intro j
        split_ifs <;> simp [map_sub, map_mul] <;> ring
      rw [sum_congr rfl (fun j _ => h1 j), sum_sub_distrib, ← mul_sum, w881007, sum_range_succ']
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, add_zero]
      calc aeval y a ^ (k + 1) * x ^ (k + 1) = aeval y a * x * (aeval y a ^ k * x ^ k) := by ring
        _ = aeval y a * x * ∑ j ∈ range (e + 1), aeval y (c j) * x ^ j := by rw [heq]
        _ = ∑ j ∈ range e, aeval y a * aeval y (c j) * x ^ (j + 1) -
              aeval y (c e) * -(aeval y a * x ^ (e + 1)) := by
          rw [sum_range_succ, mul_add, mul_sum]
          rw [show aeval y (c e) * -(aeval y a * x ^ (e + 1)) = -(aeval y a * x * (aeval y (c e) * x ^ e)) by ring]
          rw [sub_neg_eq_add]
          congr 1
          exact sum_congr rfl fun j _ => by ring

private theorem w188520 {τ K : Type} [Field K] [CharZero K] {y : τ → K} (hy : AlgebraicIndependent ℚ y)
    {g : ℕ} {x : K} (hx : w854558 g y x) (D : ℕ) : ∃ (a : MvPolynomial τ ℤ) (f : ℕ → ℕ → MvPolynomial τ ℤ),
      aeval y a ≠ 0 ∧ (∀ k j, (f k j).totalDegree ≤ (g + 1) * D ∧ w526300 (f k j) ≤ 2 ^ ((g + 1) * D)) ∧
      ∀ k ≤ D, aeval y a ^ D * x ^ k = ∑ j : Fin g, aeval y (f k j) * x ^ (j : ℕ) := by
  classical
  obtain ⟨d, p, hd, torsionPoints, hp, ha, hrel⟩ := w345065 hy hx
  choose c hc heq using w319761 y x p hd hp hrel
  refine ⟨p d, fun k j => if k ≤ D ∧ j < d then p d ^ (D - k) * c k j else 0, ha, fun k j => ?_, fun k hk => ?_⟩
  · dsimp only
    split_ifs with h
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h.1
      rw [Nat.add_sub_cancel_left]
      constructor
      · refine (totalDegree_mul _ _).trans ?_
        have h1 := totalDegree_pow (p d) r
        have h2 := (hp d).1
        have h3 := (hc k j).1
        have h4 : r * (p d).totalDegree ≤ r * g := Nat.mul_le_mul_left r h2
        nlinarith
      · refine (w748342 _ _).trans ?_
        have h1 : w526300 (p d ^ r) ≤ 2 ^ (g * r) :=
          (w473754 _ _).trans ((Nat.pow_le_pow_left (hp d).2 r).trans (by rw [← pow_mul]))
        calc w526300 (p d ^ r) * w526300 (c k j) ≤ 2 ^ (g * r) * 2 ^ ((g + 1) * k) := Nat.mul_le_mul h1 (hc k j).2
          _ = 2 ^ (g * r + (g + 1) * k) := by rw [pow_add]
          _ ≤ 2 ^ ((g + 1) * (k + r)) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    · simp [w802252]
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [Fin.sum_univ_eq_sum_range (fun j => aeval y (if k ≤ k + r ∧ j < d then p d ^ (k + r - k) * c k j else 0) * x ^ j)]
    rw [← sum_subset (range_subset_range.2 torsionPoints) (fun j _ hj => by
      simp only [show ¬(k ≤ k + r ∧ j < d) from fun h => hj (mem_range.2 h.2), ↓reduceIte, map_zero, zero_mul])]
    rw [Nat.add_sub_cancel_left, pow_add, mul_comm (aeval y (p d) ^ k), mul_assoc, heq k, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have hjd := mem_range.1 hj
    simp only [Nat.le_add_right, hjd, and_self, ↓reduceIte, map_mul, map_pow, mul_assoc]

local instance {m n : Type} [Fintype m] [Fintype n] : SeminormedAddCommGroup (Matrix m n ℤ) := Matrix.seminormedAddCommGroup
private theorem actEqY {ρ β : Type} [Fintype ρ] [Fintype β] (M : Matrix ρ β ℤ) (S : ℕ)
    (hM : ∀ i j, (M i j).natAbs ≤ 2 ^ S) (h0 : 0 < Fintype.card ρ) (h2 : 2 * Fintype.card ρ ≤ Fintype.card β) :
    ∃ t : β → ℤ, t ≠ 0 ∧ M.mulVec t = 0 ∧ ∀ j, (t j).natAbs ≤ Fintype.card β * 2 ^ S := by
  obtain ⟨t, ht0Aux, w245137, hn⟩ := Int.Matrix.exists_ne_zero_int_vec_norm_le M (by omega) h0
  refine ⟨t, ht0Aux, w245137, fun j => ?_⟩
  have hS : (1 : ℝ) ≤ 2 ^ S := one_le_pow₀ (by norm_num)
  have hA : ‖M‖ ≤ 2 ^ S := (Matrix.norm_le_iff (by positivity)).2 fun i j => by
    have h : ((M i j).natAbs : ℝ) ≤ 2 ^ S := by exact_mod_cast hM i j
    rwa [Nat.cast_natAbs, Int.cast_abs, ← Int.norm_eq_abs] at h
  have hn1 : (1 : ℝ) ≤ Fintype.card β := by exact_mod_cast (by omega : 1 ≤ Fintype.card β)
  have hbase : (1 : ℝ) ≤ Fintype.card β * max 1 ‖M‖ := one_le_mul_of_one_le_of_one_le hn1 (le_max_left _ _)
  have h2' : (2 : ℝ) * Fintype.card ρ ≤ Fintype.card β := by exact_mod_cast h2
  have hexpAux : (Fintype.card ρ : ℝ) / ((Fintype.card β : ℝ) - Fintype.card ρ) ≤ 1 :=
    div_le_one_of_le₀ (by linarith) (by linarith)
  have ht : ‖t‖ ≤ Fintype.card β * 2 ^ S := hn.trans ((Real.rpow_le_rpow_of_exponent_le hbase hexpAux).trans
    (by rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_left (max_le hS hA) (by positivity)))
  have w271128 : |((t j : ℤ) : ℝ)| ≤ Fintype.card β * 2 ^ S := by
    have := (norm_le_pi_norm t j).trans ht
    rwa [Int.norm_eq_abs] at this
  have h : ((t j).natAbs : ℝ) ≤ Fintype.card β * 2 ^ S := by rw [Nat.cast_natAbs, Int.cast_abs]; exact w271128
  exact_mod_cast h

private theorem w775949 {τ : Type} (P : MvPolynomial τ ℤ) (s : τ →₀ ℕ) : (P.coeff s).natAbs ≤ w526300 P := by
  by_cases hs : s ∈ P.support
  · exact single_le_sum (f := fun a => (P.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hs
  · rw [notMem_support_iff.1 hs]
    exact Nat.zero_le _

private theorem w175908 {g m n D : ℕ} (hg : 1 ≤ g) (hm : m ≤ g) (hn : n < m)
    (hD : D = 2 * g ^ g * (g * (g + 1)) ^ g) : 2 * (g ^ m * (m * ((g + 1) * D) + 1) ^ n) ≤ (D + 1) ^ m := by
  have hgg : 1 ≤ g * (g + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hB : m * ((g + 1) * D) + 1 ≤ g * (g + 1) * (D + 1) := by
    have := Nat.mul_le_mul_right ((g + 1) * D) hm
    nlinarith
  calc 2 * (g ^ m * (m * ((g + 1) * D) + 1) ^ n)
      ≤ 2 * (g ^ g * ((g * (g + 1)) ^ g * (D + 1) ^ n)) := by
        refine Nat.mul_le_mul_left 2 (Nat.mul_le_mul (Nat.pow_le_pow_right hg hm) ?_)
        calc (m * ((g + 1) * D) + 1) ^ n ≤ (g * (g + 1) * (D + 1)) ^ n := Nat.pow_le_pow_left hB n
          _ = (g * (g + 1)) ^ n * (D + 1) ^ n := mul_pow _ _ _
          _ ≤ (g * (g + 1)) ^ g * (D + 1) ^ n :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hgg (by omega))
    _ = D * (D + 1) ^ n := by rw [hD]; ring
    _ ≤ (D + 1) ^ (n + 1) := by rw [pow_succ]; nlinarith [Nat.zero_le ((D + 1) ^ n)]
    _ ≤ (D + 1) ^ m := Nat.pow_le_pow_right (by omega) hn

private theorem cardLePow {G : ℕ → ℕ} (hG : ValH G) {g D : ℕ} (hD : D = 2 * g ^ g * (g * (g + 1)) ^ g) :
    g * (g + 3) * D ≤ G (G g) := by
  have h1 : (g + 2) ^ (g + 2) ≤ G g := hG.2 g
  have h2 : (G g + 2) ^ (G g + 2) ≤ G (G g) := hG.2 (G g)
  have hpos : 1 ≤ (g + 2) ^ (g + 2) := Nat.one_le_pow _ _ (by omega)
  have h3 : g * (g + 3) * D ≤ ((g + 2) ^ (g + 2)) ^ 3 := by
    rw [hD]
    calc g * (g + 3) * (2 * g ^ g * (g * (g + 1)) ^ g) = (2 * g * (g + 3)) * g ^ g * (g * (g + 1)) ^ g := by ring
      _ ≤ (g + 2) ^ 3 * (g + 2) ^ g * ((g + 2) ^ 2) ^ g := by
        refine Nat.mul_le_mul (Nat.mul_le_mul ?_ (Nat.pow_le_pow_left (by omega) g)) (Nat.pow_le_pow_left ?_ g)
        · have : (g + 2) ^ 3 = g ^ 3 + 6 * g ^ 2 + 12 * g + 8 := by ring
          nlinarith [Nat.zero_le (g ^ 3)]
        · nlinarith
      _ = (g + 2) ^ (3 * g + 3) := by rw [← pow_mul, ← pow_add, ← pow_add]; ring_nf
      _ ≤ (g + 2) ^ (3 * (g + 2)) := Nat.pow_le_pow_right (by omega) (by omega)
      _ = ((g + 2) ^ (g + 2)) ^ 3 := by rw [← pow_mul, mul_comm]
  calc g * (g + 3) * D ≤ ((g + 2) ^ (g + 2)) ^ 3 := h3
    _ ≤ (G g + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    _ ≤ (G g + 2) ^ (G g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G (G g) := h2

private theorem w607200 {G : ℕ → ℕ} (hG : ValH G) (g : ℕ) : G (G g) ≤ G^[99] g := by
  have hle : ∀ b, b ≤ G b := fun b => (Nat.le_add_right b 2).trans
    ((Nat.le_self_pow (by omega : b + 2 ≠ 0) (b + 2)).trans (hG.2 b))
  have : ∀ k, G^[2] g ≤ G^[2 + k] g := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact ih.trans (by rw [← add_assoc, Function.iterate_succ_apply']; exact hle _)
  exact this 97

theorem arithmeticBddDegree : LiftCountCond := by
  intro G G' hL E g ι _ z hF hlt
  classical
  obtain ⟨hτ, hι, hz⟩ := hF
  have hg : 1 ≤ g := by omega
  set m := Fintype.card ι with hm
  set n := Fintype.card E.τ with hn
  set D := 2 * g ^ g * (g * (g + 1)) ^ g with hD
  choose a f ha hf heq using fun l => w188520 E.indep (hz l) D
  set B := m * ((g + 1) * D) with hB
  set Q : (ι → Fin (D + 1)) → (ι → Fin g) → MvPolynomial E.τ ℤ := fun α β => ∏ l, f l (α l) (β l) with hQ
  have w382668 : ∀ α β, (Q α β).totalDegree ≤ B := fun α β =>
    (totalDegree_finsetProd _ _).trans ((sum_le_sum fun l _ => (hf l _ _).1).trans (by simp [hB, hm]))
  have w012183 : ∀ α β, w526300 (Q α β) ≤ 2 ^ B := fun α β =>
    (w192587 _ _).trans ((prod_le_prod fun l _ => (hf l _ _).2).trans
      (by rw [prod_const, card_univ, ← pow_mul, mul_comm]))
  have hkeyAux : ∀ α : ι → Fin (D + 1), (∏ l, aeval E.y (a l)) ^ D * ∏ l, z l ^ (α l : ℕ) =
      ∑ β : ι → Fin g, aeval E.y (Q α β) * ∏ l, z l ^ (β l : ℕ) := by
    intro α
    rw [← prod_pow, ← prod_mul_distrib,
      prod_congr rfl fun l _ => heq l (α l) (Nat.lt_succ_iff.1 (α l).2), prod_univ_sum, Fintype.piFinset_univ]
    refine sum_congr rfl fun β _ => ?_
    rw [prod_mul_distrib, hQ, map_prod]
  set mono : (E.τ → Fin (B + 1)) → (E.τ →₀ ℕ) := fun γ => Finsupp.equivFunOnFinite.symm fun i => (γ i : ℕ)
    with hmono
  set M : Matrix ((ι → Fin g) × (E.τ → Fin (B + 1))) (ι → Fin (D + 1)) ℤ := fun r α => (Q α r.1).coeff (mono r.2)
    with hM
  have hrows : Fintype.card ((ι → Fin g) × (E.τ → Fin (B + 1))) = g ^ m * (B + 1) ^ n := by
    simp [Fintype.card_prod, hm, hn]
  have hcols : Fintype.card (ι → Fin (D + 1)) = (D + 1) ^ m := by simp [hm]
  have h2 := w175908 hg hι hlt hD
  obtain ⟨t, ht0Aux, w245137, htbAux⟩ := actEqY M B (fun r α => (w775949 _ _).trans (w012183 _ _))
    (by rw [hrows]; positivity) (by rw [hrows, hcols]; exact h2)
  rw [hcols] at htbAux
  have hR : ∀ β, ∑ α, C (t α) * Q α β = 0 := by
    intro β
    ext s
    rw [coeff_sum]
    simp only [coeff_C_mul]
    show _ = (0 : ℤ)
    by_cases hs : ∀ i, s i ≤ B
    · set γ : E.τ → Fin (B + 1) := fun i => ⟨s i, Nat.lt_succ_of_le (hs i)⟩
      have hγ : mono γ = s := by ext i; simp [hmono, γ]
      have h := congrFun w245137 (β, γ)
      simp only [Matrix.mulVec, dotProduct, hM, hγ, Pi.zero_apply] at h
      rw [← h]
      exact sum_congr rfl fun α _ => mul_comm _ _
    · obtain ⟨i, hi⟩ : ∃ i, B < s i := by simpa using hs
      refine sum_eq_zero fun α _ => ?_
      rw [coeff_eq_zero_of_totalDegree_lt ((w382668 α β).trans_lt (hi.trans_le (w673611 s i))), mul_zero]
  set mono' : (ι → Fin (D + 1)) → (ι →₀ ℕ) := fun α => Finsupp.equivFunOnFinite.symm fun l => (α l : ℕ) with w464507
  have hinj : Function.Injective mono' := by
    intro α α' h
    funext l
    exact Fin.ext (by simpa [w464507] using congrArg (fun s : ι →₀ ℕ => s l) h)
  set H : MvPolynomial ι ℤ := ∑ α, monomial (mono' α) (t α) with hH
  have htRank : aeval z H = ∑ α, (t α : E.K) * ∏ l, z l ^ (α l : ℕ) := by
    rw [hH, map_sum]
    refine sum_congr rfl fun α _ => ?_
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun l => pow_zero _)]
    simp [w464507]
  have hA0Aux : (∏ l, aeval E.y (a l)) ^ D ≠ 0 := pow_ne_zero _ (prod_ne_zero_iff.2 fun l _ => ha l)
  have hzeroA : aeval z H = 0 := by
    refine (mul_right_inj' hA0Aux).1 ?_
    rw [mul_zero, htRank, mul_sum]
    calc ∑ α, (∏ l, aeval E.y (a l)) ^ D * ((t α : E.K) * ∏ l, z l ^ (α l : ℕ))
        = ∑ α, (t α : E.K) * ∑ β : ι → Fin g, aeval E.y (Q α β) * ∏ l, z l ^ (β l : ℕ) :=
          sum_congr rfl fun α _ => by rw [← hkeyAux α]; ring
      _ = ∑ β : ι → Fin g, aeval E.y (∑ α, C (t α) * Q α β) * ∏ l, z l ^ (β l : ℕ) := by
          simp only [mul_sum, map_sum, map_mul, sum_mul]
          rw [sum_comm]
          exact sum_congr rfl fun β _ => sum_congr rfl fun α _ => by rw [aeval_C, algebraMap_int_eq, eq_intCast]; ring
      _ = 0 := sum_eq_zero fun β _ => by rw [hR β, map_zero, zero_mul]
  obtain ⟨α₀, hα₀⟩ := Function.ne_iff.1 ht0Aux
  have hH0 : H ≠ 0 := by
    intro h
    apply hα₀
    have hc : H.coeff (mono' α₀) = 0 := by rw [h]; rfl
    rw [hH, coeff_sum, sum_eq_single α₀ (fun α _ hα => by
      rw [coeff_monomial]; exact ite_eq_right_iff.2 fun e => absurd (hinj e) hα) (fun h => absurd (mem_univ _) h),
      coeff_monomial] at hc
    simpa using hc
  have hsize : g * (g + 3) * D ≤ G' g := (cardLePow hL.1 hD).trans ((w607200 hL.1 g).trans (hL.2 g))
  have hdegAux : H.totalDegree ≤ G' g := by
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun α _ => (w652168 _ _).trans ?_)
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    calc ∑ l, mono' α l ≤ ∑ _l : ι, D := sum_le_sum fun l _ => by simpa [w464507] using Nat.lt_succ_iff.1 (α l).2
      _ = m * D := by simp [hm]
      _ ≤ g * (g + 3) * D := Nat.mul_le_mul_right D (by nlinarith)
      _ ≤ G' g := hsize
  have hl1Aux : w526300 H ≤ 2 ^ G' g := by
    have hD2Aux : (D + 1) ^ m ≤ 2 ^ (D * m) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left (Nat.lt_two_pow_self) m
    calc w526300 H ≤ ∑ α, w526300 (monomial (mono' α) (t α)) := w856059 _ _
      _ = ∑ α, (t α).natAbs := sum_congr rfl fun α _ => w289370 _ _
      _ ≤ ∑ _α : ι → Fin (D + 1), (D + 1) ^ m * 2 ^ B := sum_le_sum fun α _ => htbAux α
      _ = (D + 1) ^ m * ((D + 1) ^ m * 2 ^ B) := by rw [sum_const, card_univ, hcols, smul_eq_mul]
      _ ≤ 2 ^ (D * m) * (2 ^ (D * m) * 2 ^ B) := Nat.mul_le_mul hD2Aux (Nat.mul_le_mul_right _ hD2Aux)
      _ = 2 ^ (m * D * (g + 3)) := by rw [← pow_add, ← pow_add, hB]; ring_nf
      _ ≤ 2 ^ G' g := Nat.pow_le_pow_right (by norm_num) ((Nat.mul_le_mul_right _
          (Nat.mul_le_mul_right D hι)).trans (le_of_eq_of_le (by ring) hsize))
  exact ⟨H, hH0, ⟨hdegAux, hl1Aux⟩, hzeroA⟩

end Arithmetic.V.w618655.CardAbs
end
end

/- P.M65150 -/
section
noncomputable section
namespace Arithmetic.V.v748001
open APF Arithmetic.V Polynomial

namespace w547424

section Algebra
variable {S : Type} [CommRing S]

theorem w297617 {d w b t β w296653 : S} {K : ℕ} (hD : IsUnit (d * w ^ K * b * t))
    (h : d * w ^ K * b * t * β = w ^ K * b * t * w296653) : d * β = w296653 :=
  hD.mul_left_cancel (by linear_combination d * h)

theorem w656938 {d w b t u Z c P : S} {K j : ℕ} (w706711 : j ≤ K) (hD : IsUnit (d * w ^ K * b * t))
    (hu : u * w = 1) (h : d * w ^ K * b * t * Z = w ^ (K - j) * b * t * c * P) : d * Z = c * P * u ^ j := by
  have hK : w ^ (K - j) * w ^ j = w ^ K := pow_sub_mul_pow w w706711
  have hq : (u * w) ^ j = 1 := by rw [hu, one_pow]
  exact hD.mul_left_cancel (by
    linear_combination d * h - (d * b * t * c * P * w ^ (K - j)) * hq + (d * b * t * c * P * u ^ j) * hK)

theorem w875268 {d w b' w296653 t u Z c P : S} {K j : ℕ} (w706711 : j ≤ K)
    (hD : IsUnit (d * w ^ K * (b' * w296653) * t)) (hu : u * w = 1)
    (h : d * w ^ K * (b' * w296653) * t * Z = d * w ^ (K - j) * b' * t * c * P) : w296653 * Z = c * P * u ^ j := by
  have hK : w ^ (K - j) * w ^ j = w ^ K := pow_sub_mul_pow w w706711
  have hq : (u * w) ^ j = 1 := by rw [hu, one_pow]
  exact hD.mul_left_cancel (by
    linear_combination w296653 * h - (d * b' * w296653 * t * c * P * w ^ (K - j)) * hq + (d * b' * w296653 * t * c * P * u ^ j) * hK)

theorem w669178 {d w b t u Z g : S} {K e : ℕ} (w185869 : e ≤ K) (hD : IsUnit (d * w ^ K * b * t))
    (hu : u * w = 1) (h : d * w ^ K * b * t * Z = d * w ^ (K - e) * b * t * g) : Z = g * u ^ e := by
  have hK : w ^ (K - e) * w ^ e = w ^ K := pow_sub_mul_pow w w185869
  have hq : (u * w) ^ e = 1 := by rw [hu, one_pow]
  exact hD.mul_left_cancel (by
    linear_combination h - (d * b * t * g * w ^ (K - e)) * hq + (d * b * t * g * u ^ e) * hK)

theorem w477695 {d w b t u Z : S} {K N m : ℕ} (hD : IsUnit (d * w ^ K * b * t)) (hu : u * w = 1)
    (h : d * w ^ K * b * t * Z = d * w ^ K * b * (w ^ N) ^ m) : t * (u ^ N) ^ m * Z = 1 := by
  have hq : ((u * w) ^ N) ^ m = 1 := by rw [hu, one_pow, one_pow]
  exact hD.mul_left_cancel (by linear_combination (t * (u ^ N) ^ m) * h + (d * w ^ K * b * t) * hq)

theorem w655923 {a c u : S} {e : ℕ} (he : 0 < e) :
    a * c ^ (e - 1) * u ^ e = a * (c * u) ^ (e - 1) * u := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  ring

theorem w501665 {g w u : S} {e j N : ℕ} (hu : u * w = 1) (hN : e + j = N) :
    g * u ^ e = g * w ^ j * u ^ N := by
  subst hN
  have hq : (u * w) ^ j = 1 := by rw [hu, one_pow]
  linear_combination (-(g * u ^ e)) * hq

theorem w869664 (a : ℕ → S) (w s : S) (m : ℕ) (hs : s * w = 1) :
    (∑ k ∈ Finset.range (m + 1), a k * w ^ (m - k)) * s ^ m = ∑ k ∈ Finset.range (m + 1), a k * s ^ k := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h1 : s ^ (m - k) * s ^ k = s ^ m := pow_sub_mul_pow s hk'
  have h2 : (s * w) ^ (m - k) = 1 := by rw [hs, one_pow]
  linear_combination (-(a k * w ^ (m - k))) * h1 + (a k * s ^ k) * h2

theorem mvP7 {ι A B : Type} [CommRing A] [CommRing B] [Algebra ℤ A] [Algebra ℤ B] (φ : A →+* B)
    (g : ι → A) (τ : MvPolynomial ι ℤ) : φ (MvPolynomial.aeval g τ) = MvPolynomial.aeval (φ ∘ g) τ := by
  have : φ.comp (MvPolynomial.aeval g).toRingHom = (MvPolynomial.aeval (φ ∘ g)).toRingHom :=
    MvPolynomial.ringHom_ext (fun r : ℤ => by simp) (fun i => by simp)
  exact RingHom.congr_fun this τ

end Algebra

def mvPId12 (γ σ ν : Type) : MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ →+* MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ :=
  (MvPolynomial.rename (Sum.map id (Sum.map id some))).toRingHom

variable {γ σ ν : Type}

def w309995 (a : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ :=
  a.eval₂ (mvPId12 γ σ ν) (MvPolynomial.X (.inr (.inr none)))

theorem w591856 {S : Type} [CommRing S] (c : γ → S) (x : σ ⊕ Option ν → S) :
    (w021680 c x).comp (mvPId12 γ σ ν) = w021680 c (x ∘ Sum.map id some) :=
  MvPolynomial.ringHom_ext (fun r => by simp [w021680, mvPId12])
    (fun i => by rcases i with g | l <;> simp [w021680, mvPId12])

theorem w611489 {S : Type} [CommRing S] (c : γ → S) (x : σ ⊕ Option ν → S)
    (a : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) :
    w021680 c x (w309995 a) = (a.map (w021680 c (x ∘ Sum.map id some))).eval (x (.inr none)) := by
  rw [w309995, hom_eval₂, w591856, eval_map]
  congr 1
  simp [w021680]

theorem w402711 {ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (a : MvPolynomial (γ ⊕ ι) ℤ) :
    w930919 c x 0 (C a) = w021680 c x a :=
  eval₂_C _ _

variable {ζ φ : Type} (𝒜 : v748001 γ (σ ⊕ ν) ζ φ) (M : ℕ) (τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ)

def w231151 : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ := w309995 (derivative 𝒜.W)

def eeA : ℕ := 𝒜.W.natDegree + M + 1

def w478263 (j : Fin 𝒜.W.natDegree) : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ :=
  (-1) ^ (𝒜.W.natDegree - j) * w309995 (hasseDeriv (𝒜.W.natDegree - j) 𝒜.W) *
    w309995 𝒜.W ^ (𝒜.W.natDegree - j - 1)

def w730358 : (MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ)[X] :=
  MvPolynomial.aeval (fun j => C (w478263 𝒜 j * w231151 𝒜 ^ (j : ℕ)) * X) τ

def w350342 : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ :=
  ∑ k ∈ Finset.range ((w730358 𝒜 τ).natDegree + 1),
    (w730358 𝒜 τ).coeff k * (w231151 𝒜 ^ 𝒜.W.natDegree) ^ ((w730358 𝒜 τ).natDegree - k)

theorem w248348 {S : Type} [CommRing S] (c : γ → S) (x : σ ⊕ Option ν → S) {u : S}
    (hu : u * w021680 c x (w231151 𝒜) = 1) :
    w021680 c x (w350342 𝒜 τ) * (u ^ 𝒜.W.natDegree) ^ (w730358 𝒜 τ).natDegree =
      MvPolynomial.aeval (fun j => w021680 c x (w478263 𝒜 j * w231151 𝒜 ^ (j : ℕ)) * u ^ 𝒜.W.natDegree) τ := by
  have hs : u ^ 𝒜.W.natDegree * w021680 c x (w231151 𝒜) ^ 𝒜.W.natDegree = 1 := by rw [← mul_pow, hu, one_pow]
  have h1 := mvP7 (eval₂RingHom (w021680 c x) (u ^ 𝒜.W.natDegree))
    (fun j => C (w478263 𝒜 j * w231151 𝒜 ^ (j : ℕ)) * X) τ
  simp only [coe_eval₂RingHom] at h1
  calc w021680 c x (w350342 𝒜 τ) * (u ^ 𝒜.W.natDegree) ^ (w730358 𝒜 τ).natDegree
      = ∑ k ∈ Finset.range ((w730358 𝒜 τ).natDegree + 1),
          w021680 c x ((w730358 𝒜 τ).coeff k) * (u ^ 𝒜.W.natDegree) ^ k := by
        rw [w350342, map_sum]
        simp only [map_mul, map_pow]
        exact w869664 _ _ _ _ hs
    _ = (w730358 𝒜 τ).eval₂ (w021680 c x) (u ^ 𝒜.W.natDegree) := (eval₂_eq_sum_range _ _).symm
    _ = _ := by
        rw [w730358, h1]
        refine congrArg (MvPolynomial.aeval · τ) (funext fun j => ?_)
        simp only [Function.comp_apply, eval₂_mul, eval₂_C, eval₂_X]

variable [Fintype φ]

def w681160 : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ := ∏ f, w309995 (𝒜.β f)

def v198511 : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ :=
  mvPId12 γ σ ν 𝒜.D * w231151 𝒜 ^ eeA 𝒜 M * w681160 𝒜 * w350342 𝒜 τ

def ackBd (f : φ) : Base 𝒜.W.natDegree M ζ → MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ
  | .inl j => mvPId12 γ σ ν 𝒜.D * w231151 𝒜 ^ (eeA 𝒜 M - (𝒜.W.natDegree - j)) * w681160 𝒜 * w350342 𝒜 τ *
      w478263 𝒜 j
  | .inr (.inl (some i, j)) => w231151 𝒜 ^ (eeA 𝒜 M - j) * w681160 𝒜 * w350342 𝒜 τ *
      w309995 (hasseDeriv j (𝒜.z f i)) * (-w309995 𝒜.W) ^ (j : ℕ)
  | .inr (.inl (none, j)) => mvPId12 γ σ ν 𝒜.D * w231151 𝒜 ^ (eeA 𝒜 M - j) *
      (∏ g ∈ @Finset.erase _ (Classical.decEq φ) Finset.univ f, w309995 (𝒜.β g)) * w350342 𝒜 τ *
      w309995 (hasseDeriv j (𝒜.β f)) * (-w309995 𝒜.W) ^ (j : ℕ)
  | .inr (.inr ()) => mvPId12 γ σ ν 𝒜.D * w231151 𝒜 ^ eeA 𝒜 M * w681160 𝒜 *
      (w231151 𝒜 ^ 𝒜.W.natDegree) ^ (w730358 𝒜 τ).natDegree

def algMap : v748001 γ (σ ⊕ Option ν) (Base 𝒜.W.natDegree M ζ) φ where
  D := v198511 𝒜 M τ
  W := X
  z f w := C (ackBd 𝒜 M τ f w)
  β f := C (w231151 𝒜 ^ eeA 𝒜 M * w681160 𝒜 * w350342 𝒜 τ * w309995 (𝒜.β f))
  monic := monic_X

theorem w159858 : v696127 𝒜 M τ (algMap 𝒜 M τ) where
  trivial := rfl
  values := by
    intro S _ c x hD
    dsimp only
    have hD' : IsUnit (w021680 c x (v198511 𝒜 M τ)) := hD
    simp only [v198511, map_mul, map_pow] at hD'
    have w627317 := isUnit_of_mul_isUnit_left hD'
    have hDistBound_9 := isUnit_of_mul_isUnit_left w627317
    have hb := isUnit_of_mul_isUnit_right w627317
    have hd := isUnit_of_mul_isUnit_left hDistBound_9
    have hw := (isUnit_pow_iff (by unfold eeA; omega : eeA 𝒜 M ≠ 0)).mp (isUnit_of_mul_isUnit_right hDistBound_9)
    obtain ⟨u, hu⟩ := hw.exists_left_inv
    have htRank : ∀ a, (a.map (w021680 c (x ∘ Sum.map id some))).eval (x (.inr none)) = w021680 c x (w309995 a) :=
      fun a => (w611489 c x a).symm
    have hχ : ∀ q, w021680 c (x ∘ Sum.map id some) q = w021680 c x (mvPId12 γ σ ν q) :=
      fun q => (RingHom.congr_fun (w591856 c x) q).symm
    refine ⟨u, ?_, ?_, fun f => ?_⟩
    · rw [derivative_map, htRank]
      exact hu
    · rw [hχ]
      exact hd
    have hbf : IsUnit (w021680 c x (w309995 (𝒜.β f))) :=
      isUnit_of_dvd_unit (map_dvd _ (Finset.dvd_prod_of_mem (fun g => w309995 (𝒜.β g)) (Finset.mem_univ f))) hb
    refine ⟨by rw [htRank]; exact hbf, fun β hβ => ?_, fun Z hZImpl => ?_⟩
    · have h : w021680 c x (v198511 𝒜 M τ) * β =
          w930919 c x 0 (C (w231151 𝒜 ^ eeA 𝒜 M * w681160 𝒜 * w350342 𝒜 τ * w309995 (𝒜.β f))) := hβ
      rw [w402711] at h
      simp only [v198511, map_mul, map_pow] at h
      rw [hχ, htRank]
      exact w297617 hD' h
    have h : ∀ w, w021680 c x (v198511 𝒜 M τ) * Z w = w021680 c x (ackBd 𝒜 M τ f w) := fun w => by
      have h' : w021680 c x (v198511 𝒜 M τ) * Z w = w930919 c x 0 (C (ackBd 𝒜 M τ f w)) := hZImpl w
      rwa [w402711] at h'
    have hY : ∀ j : Fin 𝒜.W.natDegree,
        Z (.inl j) = w021680 c x (w478263 𝒜 j) * u ^ (𝒜.W.natDegree - j) := by
      intro j
      have hj := h (.inl j)
      simp only [ackBd, v198511, map_mul, map_pow] at hj
      exact w669178 (by unfold eeA; omega) hD' hu hj
    refine ⟨fun j => ?_, fun i j => ?_, fun j => ?_, ?_⟩
    · have w525050 := j.isLt
      rw [hY j]
      simp only [hasseDeriv_map, htRank, w478263, map_mul, map_pow, map_neg, map_one]
      exact w655923 (by omega)
    · have w493926 := j.isLt
      have hj := h (.inr (.inl (some i, j)))
      simp only [ackBd, v198511, map_mul, map_pow, map_neg] at hj
      simp only [hasseDeriv_map, htRank, hχ]
      rw [← neg_mul, mul_pow, ← mul_assoc]
      exact w656938 (by unfold eeA; omega) hD' hu hj
    · have w493926 := j.isLt
      have hsplit : w021680 c x (w681160 𝒜) =
          w021680 c x (∏ g ∈ @Finset.erase _ (Classical.decEq φ) Finset.univ f, w309995 (𝒜.β g)) *
            w021680 c x (w309995 (𝒜.β f)) := by
        let _ : DecidableEq φ := Classical.decEq φ
        rw [w681160, ← Finset.prod_erase_mul Finset.univ (fun g => w309995 (𝒜.β g)) (Finset.mem_univ f), map_mul]
      have hj := h (.inr (.inl (none, j)))
      simp only [ackBd, v198511, map_mul, map_pow, map_neg] at hj
      rw [hsplit] at hj
      have hD2Aux := hD'
      rw [hsplit] at hD2Aux
      simp only [hasseDeriv_map, htRank]
      rw [← neg_mul, mul_pow, ← mul_assoc]
      exact w875268 (by unfold eeA; omega) hD2Aux hu hj
    · have hj := h (.inr (.inr ()))
      simp only [ackBd, v198511, map_mul, map_pow] at hj
      have hτ : MvPolynomial.aeval (fun j => Z (.inl j)) τ =
          w021680 c x (w350342 𝒜 τ) * (u ^ 𝒜.W.natDegree) ^ (w730358 𝒜 τ).natDegree := by
        rw [w248348 𝒜 τ c x hu]
        refine congrArg (MvPolynomial.aeval · τ) (funext fun j => ?_)
        have w525050 := j.isLt
        rw [hY j, map_mul, map_pow]
        exact w501665 hu (by omega)
      rw [hτ]
      exact w477695 hD' hu hj
  ne_zero := by
    intro F _ c x
    dsimp only
    intro hD0 hW hW' hβ hτ
    show w021680 c x (v198511 𝒜 M τ) ≠ 0
    have hw : w021680 c x (w231151 𝒜) ≠ 0 := by
      rw [w231151, w611489, ← derivative_map]
      exact hW'
    have hAlgebraMapCoeff : w021680 c x (w309995 𝒜.W) = 0 := by
      rw [w611489]
      exact hW
    obtain ⟨u, hu⟩ : ∃ u, u * w021680 c x (w231151 𝒜) = 1 := ⟨_, inv_mul_cancel₀ hw⟩
    have hd1Aux : w309995 (derivative 𝒜.W) = w231151 𝒜 := rfl
    have hY : ∀ j : Fin 𝒜.W.natDegree, w021680 c x (w478263 𝒜 j * w231151 𝒜 ^ (j : ℕ)) * u ^ 𝒜.W.natDegree =
        if (j : ℕ) + 1 = 𝒜.W.natDegree then -1 else 0 := by
      intro j
      have w525050 := j.isLt
      split_ifs with hj
      · have h1 : 𝒜.W.natDegree - (j : ℕ) = 1 := by omega
        have hp : u ^ 𝒜.W.natDegree = u ^ (j : ℕ) * u := by
          rw [← pow_succ]
          congr 1
          omega
        have hq : (u * w021680 c x (w231151 𝒜)) ^ ((j : ℕ) + 1) = 1 := by rw [hu, one_pow]
        simp only [w478263, h1, Nat.sub_self, pow_zero, pow_one, hasseDeriv_one, hd1Aux, map_mul, map_pow, map_neg,
          map_one, mul_one]
        linear_combination (-(w021680 c x (w231151 𝒜) * w021680 c x (w231151 𝒜) ^ (j : ℕ))) * hp - hq
      · have h1 : 𝒜.W.natDegree - (j : ℕ) - 1 ≠ 0 := by omega
        simp only [w478263, map_mul, map_pow, hAlgebraMapCoeff, zero_pow h1, mul_zero, zero_mul]
    have ht : w021680 c x (w350342 𝒜 τ) ≠ 0 := by
      intro h0
      have h2 := w248348 𝒜 τ c x hu
      rw [h0, zero_mul] at h2
      apply hτ
      calc _ = MvPolynomial.aeval
            (fun j => w021680 c x (w478263 𝒜 j * w231151 𝒜 ^ (j : ℕ)) * u ^ 𝒜.W.natDegree) τ := by
            refine congrArg (MvPolynomial.aeval · τ) (funext fun j => ?_)
            exact (hY j).symm
        _ = 0 := h2.symm
    have hb : w021680 c x (w681160 𝒜) ≠ 0 := by
      rw [w681160, map_prod]
      exact Finset.prod_ne_zero_iff.mpr fun f _ => by rw [w611489]; exact hβ f
    have hd : w021680 c x (mvPId12 γ σ ν 𝒜.D) ≠ 0 := by
      rw [← RingHom.comp_apply, w591856]
      exact hD0
    simp only [v198511, map_mul, map_pow]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hd (pow_ne_zero _ hw)) hb) ht

end w547424

theorem w454296 : v304901 := fun _ _ _ _ _ _ _ 𝒜 M τ => ⟨w547424.algMap 𝒜 M τ, w547424.w159858 𝒜 M τ⟩

end Arithmetic.V.v748001
end
end

/- P.M56388 -/
section
noncomputable section
namespace Arithmetic.V.v748001
open APF Arithmetic.V Polynomial NumberField

theorem w148878 {S : Type} [CommRing S] (m : ℕ) (j : Fin (m + 1)) :
    ((X - C 1) * X ^ m : S[X]).coeff j = if (j : ℕ) + 1 = m + 1 then -1 else 0 := by
  have hj := j.isLt
  rw [sub_mul, coeff_sub, ← pow_succ', coeff_X_pow, coeff_C_mul, coeff_X_pow]
  by_cases h : (j : ℕ) = m
  · simp [h]
  · have h' : (j : ℕ) ≠ m + 1 := by omega
    simp [h, h']

theorem w750178 {N E : ℕ} (hN : 0 < N) (hE : 0 < E) {τ : MvPolynomial (Fin N) ℤ}
    (hτ : w754724 E τ) (S : Type) [CommRing S] :
    MvPolynomial.aeval (fun j : Fin N => if (j : ℕ) + 1 = N then (-1 : S) else 0) τ = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  let ε : Fin (m + 1) → S := fun i => if i = 0 then 1 else 0
  have hP : ∏ i, (X - C (ε i)) = (X - C 1) * X ^ m := by
    rw [Fin.prod_univ_succ]
    simp [ε, Fin.succ_ne_zero]
  have hc : (fun j : Fin (m + 1) => if (j : ℕ) + 1 = m + 1 then (-1 : S) else 0) =
      fun j => (∏ i, (X - C (ε i))).coeff j := by
    funext j
    rw [hP, w148878]
  have h0 : expBd ε 0 = 1 := by
    rw [expBd, hP]
    simp [ε, derivative_mul]
  have hs : ∀ i : Fin m, expBd ε i.succ = 0 := fun i => by
    simp [expBd, ε, Fin.succ_ne_zero]
  rw [hc, hτ S ε, Fin.sum_univ_succ, h0]
  simp [hs, zero_pow hE.ne']

theorem w038942 {F ι : Type} [Field F] [NumberField F] (w : FinitePlace F) {y : F} {z : ι → F}
    (hz : ∀ i, w (z i) ≤ 1) (hy : y = 0 ∨ y = 1 ∨ y = -1 ∨ ∃ i, y = z i) : w y ≤ 1 := by
  rcases hy with rfl | rfl | rfl | ⟨i, rfl⟩
  · simp
  · simp
  · simp
  · exact hz i

theorem w050175 {F ι : Type} [Field F] [NumberField F] (v : InfinitePlace F) {y : F} {z : ι → F}
    (hz : ∀ i, v (z i) ≤ 1) (hy : y = 0 ∨ y = 1 ∨ y = -1 ∨ ∃ i, y = z i) : v y ≤ 1 := by
  rcases hy with rfl | rfl | rfl | ⟨i, rfl⟩
  · simp
  · simp
  · rw [← InfinitePlace.norm_embedding_eq]
    simp
  · exact hz i

theorem w922612 : w418316 := by
  intro γ σ ν ζ φ 𝒜 I M E τ ℬ d e δ C hE etaleLam hτ hℬ hB r hr
  obtain ⟨ρ, hρ, hB⟩ := hB r hr
  refine ⟨ρ, hρ, fun F _ _ hd J c t ϑ a b hD hc hcJ htJ hValuePos_4 hDne hW hβ hzf hzi hδ => ?_⟩
  let t' : σ ⊕ Option ν → F := Sum.elim (fun l => t (.inl l)) fun o => o.elim ϑ fun l => t (.inr l)
  have ht't : t' ∘ Sum.map id some = t := by
    funext l
    cases l <;> rfl
  have w074644 : (𝒜.W.map (w021680 c t)).eval ϑ = 0 := by
    rw [eval_map]
    exact hW
  have hW' : (derivative (𝒜.W.map (w021680 c t))).eval ϑ ≠ 0 := by
    rw [derivative_map, eval_map]
    exact etaleLam F c t ϑ hc hDne hW
  have hN : 0 < 𝒜.W.natDegree := by
    rcases Nat.eq_zero_or_pos 𝒜.W.natDegree with h | h
    · have h1 := (Polynomial.Monic.natDegree_eq_zero 𝒜.monic).1 h
      rw [w930919, h1, eval₂_one] at hW
      exact absurd hW one_ne_zero
    · exact h
  have hτ1 := w750178 hN hE hτ F
  have hBD : w021680 c t' ℬ.D ≠ 0 := by
    have h := hℬ.ne_zero F c t'
    dsimp only at h
    rw [ht't] at h
    refine h hDne w074644 hW' (fun f => ?_) (by rw [hτ1]; exact one_ne_zero)
    rw [eval_map]
    exact hβ f
  have hvAux := hℬ.values F c t' (isUnit_iff_ne_zero.2 hBD)
  dsimp only at hvAux
  rw [ht't] at hvAux
  simp only [show t' (.inr none) = ϑ from rfl] at hvAux
  obtain ⟨u, hu, -, hvAux⟩ := hvAux
  have hη : (𝒜.W.map (w021680 c t)).eval ϑ * u = 0 := by rw [w074644, zero_mul]
  have hAD : w021680 c t 𝒜.D ≠ 0 := hDne
  have w168702 : ∀ f, w930919 c t' 0 (ℬ.β f) / w021680 c t' ℬ.D = w930919 c t ϑ (𝒜.β f) / w021680 c t 𝒜.D := by
    intro f
    obtain ⟨-, w932615, -⟩ := hvAux f
    have h := w932615 (w930919 c t' 0 (ℬ.β f) / w021680 c t' ℬ.D) (mul_div_cancel₀ _ hBD)
    rw [eq_div_iff hAD, mul_comm, h, eval_map]
    rfl
  have key : ∀ f (Z : Base 𝒜.W.natDegree M ζ → F), (∀ w, w021680 c t' ℬ.D * Z w = w930919 c t' 0 (ℬ.z f w)) →
      ∀ w, Z w = 0 ∨ Z w = 1 ∨ Z w = -1 ∨ ∃ i, Z w = w930919 c t ϑ (𝒜.z f i) / w021680 c t 𝒜.D := by
    intro f Z hZImpl
    obtain ⟨w522971, -, w013873⟩ := hvAux f
    obtain ⟨h1, h2, h3, h4⟩ := w013873 Z hZImpl
    simp only [hη, neg_zero] at h1 h2 h3
    have w759853 : ((𝒜.β f).map (w021680 c t)).eval ϑ ≠ 0 := w522971.ne_zero
    have hinl : ∀ j : Fin 𝒜.W.natDegree, Z (.inl j) = if (j : ℕ) + 1 = 𝒜.W.natDegree then -1 else 0 := by
      intro j
      have hj := j.isLt
      rw [h1 j]
      split_ifs with h
      · have e1 : 𝒜.W.natDegree - (j : ℕ) = 1 := by omega
        have e0 : 𝒜.W.natDegree - (j : ℕ) - 1 = 0 := by omega
        rw [e0, e1, hasseDeriv_one, pow_zero, pow_one, mul_one]
        linear_combination -hu
      · rw [zero_pow (by omega), mul_zero, zero_mul]
    intro w
    rcases w with j | ⟨_ | i, j⟩ | ⟨⟩
    · rw [hinl]
      split_ifs
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inl rfl
    · have h := h3 j
      by_cases hj : (j : ℕ) = 0
      · rw [hj, hasseDeriv_zero, LinearMap.id_apply, pow_zero, mul_one] at h
        exact Or.inr (Or.inl (mul_left_cancel₀ w759853 (h.trans (mul_one _).symm)))
      · rw [zero_pow hj, mul_zero] at h
        exact Or.inl ((mul_eq_zero.1 h).resolve_left w759853)
    · have h := h2 i j
      by_cases hj : (j : ℕ) = 0
      · rw [hj, hasseDeriv_zero, LinearMap.id_apply, pow_zero, mul_one] at h
        refine Or.inr (Or.inr (Or.inr ⟨i, ?_⟩))
        rw [eq_div_iff hAD, mul_comm, h, eval_map]
        rfl
      · rw [zero_pow hj, mul_zero] at h
        exact Or.inl ((mul_eq_zero.1 h).resolve_left hAD)
    · rw [show (fun j => Z (.inl j)) = _ from funext hinl, hτ1, one_mul] at h4
      exact Or.inr (Or.inl h4)
  have hZImpl : ∀ f w, w021680 c t' ℬ.D * (w930919 c t' 0 (ℬ.z f w) / w021680 c t' ℬ.D) = w930919 c t' 0 (ℬ.z f w) :=
    fun f w => by field_simp
  have hRkE : AbcStatement.ht (0 : F) ≤ C * J := by
    have h0 : AbcStatement.ht (0 : F) = 0 := by simp [AbcStatement.ht, Height.logHeight₁_zero]
    have hn : 0 ≤ AbcStatement.ht ϑ := div_nonneg (Height.zero_le_logHeight₁ ϑ) (Nat.cast_nonneg _)
    rw [h0]
    exact hn.trans hValuePos_4
  refine hB F hd J c t' 0 a b hD hc hcJ ?_ hRkE hBD ?_ ?_ ?_ ?_ ?_
  · rintro (l | _ | l)
    exacts [htJ _, hValuePos_4, htJ _]
  · rw [w930919, hℬ.trivial, eval₂_X]
  · intro f h0
    have h := w168702 f
    rw [h0, zero_div] at h
    exact div_ne_zero (hβ f) hAD h.symm
  · intro w i
    exact w038942 w (hzf w) (key (b w) _ (hZImpl (b w)) i)
  · intro v i
    exact w050175 v (hzi v) (key (a v) _ (hZImpl (a v)) i)
  · rw [show (fun f => w930919 c t' 0 (ℬ.β f) / w021680 c t' ℬ.D) = _ from funext w168702]
    exact hδ

end Arithmetic.V.v748001
end
end

/- P.M24940 -/
section
noncomputable section
namespace Arithmetic.V.v748001
open APF APF.PPM.WCP MvPolynomial

theorem w810217 {ι : Type} {dep : ι → ℕ} (p : ℕ) (w : inrE dep) (e : ℕ) :
    idlEqP p (1 : ι → ℝ) (Finsupp.single w e) = e * natBd p w := by
  simp [idlEqP, Finsupp.weight_apply, Finsupp.sum_single_index]

theorem w893224 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι S : Type} [CommRing S] [Algebra K S]
    {dep : ι → ℕ} (z : ι → WittVector p S) (w : inrE dep) (e : ℕ) (a : ProjH dep) :
    ev K dep z (monomial (Finsupp.single w e + a) 1) = (z w.1.1).coeff w.1.2 ^ e * ev K dep z (monomial a 1) := by
  rw [show monomial (Finsupp.single w e + a) (1 : K) = monomial (Finsupp.single w e) 1 * monomial a 1 by
    rw [monomial_mul_monomial, one_mul], map_mul, ← X_pow_eq_monomial, map_pow]
  simp only [ev, aeval_X]

theorem w628448 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {η S : Type} [CommRing S]
    [Algebra K S] (x : η → WittVector p S) (u : S) (a : ProjH fun _ : Option η => n) :
    ev K _ (fun o : Option η => o.elim (WittVector.teichmuller p u) x) (monomial a 1) = 0 ∨
      ∃ (m : ℕ) (b : ProjH fun _ : η => n),
        ev K _ (fun o : Option η => o.elim (WittVector.teichmuller p u) x) (monomial a 1) =
          u ^ m * ev K _ x (monomial b 1) ∧
        idlEqP p 1 a = m * ((p : ℝ) / p ^ n) + idlEqP p 1 b := by
  induction a using Finsupp.induction
  · exact Or.inr ⟨0, 0, by simp, by simp [idlEqP]⟩
  next w e a _ he ih =>
    rw [w893224, mLeAdd, w810217]
    rcases ih with h | ⟨m, b, h, hd⟩
    · exact Or.inl (by rw [h, mul_zero])
    obtain ⟨⟨o, j⟩, hj⟩ := w
    have hj' : j < n := hj
    cases o with
    | none =>
      rcases Nat.eq_zero_or_pos j with rfl | hpos
      · refine Or.inr ⟨e + m, b, ?_, ?_⟩
        · show (WittVector.teichmuller p u).coeff 0 ^ e *
              ev K _ (fun o : Option η => o.elim (WittVector.teichmuller p u) x) (monomial a 1) =
            u ^ (e + m) * ev K _ x (monomial b 1)
          rw [h, WittVector.teichmuller_coeff_zero]
          ring
        · show (e : ℝ) * natBd (dep := fun _ : Option η => n) p ⟨(none, 0), hj'⟩ + idlEqP p 1 a =
            ((e + m : ℕ) : ℝ) * ((p : ℝ) / p ^ n) + idlEqP p 1 b
          rw [hd]
          simp only [natBd, zero_add, pow_one]
          push_cast
          ring
      · left
        show (WittVector.teichmuller p u).coeff j ^ e *
            ev K _ (fun o : Option η => o.elim (WittVector.teichmuller p u) x) (monomial a 1) = 0
        rw [WittVector.teichmuller_coeff_pos (p := p) u j hpos, zero_pow he, zero_mul]
    | some l =>
      refine Or.inr ⟨m, Finsupp.single (@id (inrE fun _ : η => n) ⟨(l, j), hj'⟩) e + b, ?_, ?_⟩
      · calc _ = (x l).coeff j ^ e * (u ^ m * ev K _ x (monomial b 1)) :=
              congrArg (fun t => (x l).coeff j ^ e * t) h
          _ = u ^ m * ((x l).coeff j ^ e * ev K _ x (monomial b 1)) := by ring
          _ = _ := congrArg (fun t => u ^ m * t) (w893224 p K x ⟨(l, j), hj'⟩ e b).symm
      · rw [mLeAdd, w810217, hd]
        simp only [natBd, id]
        ring

theorem w135057 : w823928 := by
  intro p _ K _ _ n η S _ _ x v u c k hn hvu hvAux y hy
  obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 hy
  obtain ⟨P, hP, w403388⟩ := Submodule.mem_map.1 (hvAux 0 hn)
  rw [AlgHom.toLinearMap_apply, WittVector.teichmuller_coeff_zero] at w403388
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hq : (0 : ℝ) < (p : ℝ) / p ^ n := div_pos hp (pow_pos hp n)
  have hLogBd45 : ((k * p ^ (n - 1) : ℕ) : ℝ) * ((p : ℝ) / p ^ n) = k := by
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    push_cast
    rw [pow_succ]
    field_simp
  rw [AlgHom.toLinearMap_apply, ← Q.support_sum_monomial_coeff, map_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hdegAux : idlEqP p 1 a ≤ k := (depIffSupp.1 hQ) a ha
  rw [show monomial a (Q.coeff a) = Q.coeff a • monomial a (1 : K) by rw [smul_monomial, smul_eq_mul, mul_one],
    map_smul, mul_smul_comm]
  refine Submodule.smul_mem _ _ ?_
  rcases w628448 p K n x u a with h | ⟨m, b, h, hd⟩
  · rw [h, mul_zero]
    exact Submodule.zero_mem _
  have hb : 0 ≤ idlEqP p 1 b := degNonneg (fun _ => zero_le_one) b
  have hmqAux : 0 ≤ (m : ℝ) * ((p : ℝ) / p ^ n) := mul_nonneg (Nat.cast_nonneg m) hq.le
  have hm : m ≤ k * p ^ (n - 1) := by
    have : (m : ℝ) * ((p : ℝ) / p ^ n) ≤ ((k * p ^ (n - 1) : ℕ) : ℝ) * ((p : ℝ) / p ^ n) := by
      rw [hLogBd45]
      linarith
    exact_mod_cast le_of_mul_le_mul_right this hq
  rw [h, show v ^ (k * p ^ (n - 1)) * (u ^ m * ev K _ x (monomial b 1)) =
      v ^ (k * p ^ (n - 1) - m) * ev K _ x (monomial b 1) by
    conv_lhs => rw [← Nat.sub_add_cancel hm, pow_add]
    rw [mul_assoc, ← mul_assoc (v ^ m), ← mul_pow, hvu, one_pow, one_mul]]
  have hmonAux : monomial b (1 : K) ∈ smDep p (fun _ : η => n) K 1 (idlEqP p 1 b) := depIffSupp.2 fun a' ha' => by
    rw [Finset.mem_singleton.1 (support_monomial_subset ha')]
  refine Submodule.mem_map.2 ⟨P ^ (k * p ^ (n - 1) - m) * monomial b 1, depIffSupp.2 fun a' ha' => ?_, by
    rw [AlgHom.toLinearMap_apply, map_mul, map_pow, w403388]⟩
  refine (depIffSupp.1 (mulDep (powDep hP (k * p ^ (n - 1) - m)) hmonAux) a' ha').trans ?_
  have e1 : (c : ℝ) * (p : ℝ) ^ (0 + 1) / p ^ n = c * ((p : ℝ) / p ^ n) := by
    rw [zero_add, pow_one, mul_div_assoc]
  have e2 : (((k * p ^ (n - 1) : ℕ) : ℝ) - m) * (c * ((p : ℝ) / p ^ n)) =
      c * k - c * (m * ((p : ℝ) / p ^ n)) := by
    rw [← hLogBd45]
    ring
  have e3A : (((c + 1) * k : ℕ) : ℝ) = c * k + k := by
    push_cast
    ring
  rw [e1, Nat.cast_sub hm, e2, e3A]
  nlinarith [mul_nonneg (Nat.cast_nonneg c : (0 : ℝ) ≤ c) hmqAux]

end Arithmetic.V.v748001
end
end

/- P.M61282 -/
section
noncomputable section
namespace Arithmetic.V.v748001
open Polynomial

namespace w156565

variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω]

theorem w778340 (g : (WittVector p Ω)[X]) (x : WittVector p Ω) :
    (g.eval x).coeff 0 = (g.map WittVector.constantCoeff).eval (x.coeff 0) := by
  rw [Polynomial.eval_map]
  exact (Polynomial.eval₂_hom WittVector.constantCoeff x).symm

theorem w223989 [CharP Ω p] [PerfectRing Ω p] (g : (WittVector p Ω)[X]) (hg : g.Monic) (a : Ω)
    (ha : (g.map WittVector.constantCoeff).eval a = 0)
    (hd : (derivative (g.map WittVector.constantCoeff)).eval a ≠ 0) :
    ∃ θ : WittVector p Ω, g.eval θ = 0 ∧ θ.coeff 0 = a := by
  have := Arithmetic.VerschiebungFrobeniusExistsEqPowTheory.completeSpace p (k := Ω)
  have := IsAdicComplete.henselianRing (WittVector p Ω) (Ideal.span {(p : WittVector p Ω)})
  have h1 : ∀ z : WittVector p Ω, z ∈ Ideal.span {(p : WittVector p Ω)} ↔ z.coeff 0 = 0 := by
    intro z
    rw [Ideal.mem_span_singleton, ← pow_one (p : WittVector p Ω), Arithmetic.VerschiebungFrobeniusExistsEqPowTheory.wittVectorIffCoeff_2]
    exact ⟨fun h => h 0 Nat.one_pos, fun h i hi => by rw [Nat.lt_one_iff.mp hi]; exact h⟩
  obtain ⟨θ, hθ, w047094⟩ := HenselianRing.is_henselian g hg (WittVector.teichmuller p a) (by
      rw [h1, w778340, WittVector.teichmuller_coeff_zero]; exact ha) (by
      refine IsUnit.map _ (WittVector.isUnit_of_coeff_zero_ne_zero (p := p) (k := Ω) _ ?_)
      rw [w778340, WittVector.teichmuller_coeff_zero, ← Polynomial.derivative_map]; exact hd)
  refine ⟨θ, hθ, ?_⟩
  have e : WittVector.constantCoeff (θ - WittVector.teichmuller p a) = 0 := (h1 _).1 w047094
  rw [map_sub, sub_eq_zero] at e
  exact e.trans (WittVector.teichmuller_coeff_zero p a)

end w156565

theorem w759709 : w156565 := by
  classical
  intro p _ Ω _ _ _ W hW hsep
  set w := W.map WittVector.constantCoeff
  have w642418 : w.natDegree = W.natDegree := hW.natDegree_map _
  have hcard : w.roots.toFinset.card = W.natDegree := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep), IsAlgClosed.card_roots_eq_natDegree,
      w642418]
  let e : Fin W.natDegree ≃ w.roots.toFinset := (Finset.equivFinOfCardEq hcard).symm
  have oneLeExpExp : ∀ i, ∃ θ : WittVector p Ω, W.eval θ = 0 ∧ θ.coeff 0 = (e i : Ω) := by
    intro i
    have hm : (e i : Ω) ∈ w.roots := Multiset.mem_toFinset.1 (e i).2
    have ha : w.eval (e i : Ω) = 0 := (Polynomial.mem_roots (hW.map _).ne_zero).1 hm
    refine w156565.w223989 W hW _ ha ?_
    have h2 := hsep.aeval_derivative_ne_zero (x := (e i : Ω)) (by rwa [Polynomial.coe_aeval_eq_eval])
    rwa [Polynomial.coe_aeval_eq_eval] at h2
  choose Θ hΘ w423507 using oneLeExpExp
  have hinj : Function.Injective fun i => (Θ i).coeff 0 := by
    intro i j hij
    simp only [w423507] at hij
    exact e.injective (Subtype.ext hij)
  refine ⟨Θ, ?_, hinj⟩
  have w344578 : Function.Injective Θ := fun i j h => hinj (congrArg (fun t => t.coeff 0) h)
  have hle : Finset.univ.val.map Θ ≤ W.roots :=
    (Multiset.le_iff_subset (Multiset.Nodup.map w344578 Finset.univ.nodup)).2 fun t ht => by
      obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 ht
      exact (Polynomial.mem_roots hW.ne_zero).2 (hΘ i)
  have heq : Finset.univ.val.map Θ = W.roots :=
    Multiset.eq_of_le_of_card_le hle (by simpa using Polynomial.card_roots' W)
  have w117508 : Multiset.card W.roots = W.natDegree := by rw [← heq]; simp
  conv_lhs => rw [← Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hW w117508]
  rw [← heq, Multiset.map_map]
  rfl

end Arithmetic.V.v748001
end
end

/- P.M02223 -/
section
noncomputable section
namespace Arithmetic.V.v621234
open APF APF.PPM.WCP MvPolynomial Arithmetic.V.v756704
open Arithmetic.submoduleMatrix.Core (BinGauss)

section degree
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K]

theorem qMemDep {x y : ℝ} {Q : psIdl K dep} (hQ : Q ∈ smDep p dep K 1 x) (h : x ≤ y) : Q ∈ smDep p dep K 1 y :=
  depIffSupp.2 fun b hb => (depIffSupp.1 hQ b hb).trans h

theorem w256765 {Q : psIdl K dep} {k : ℕ} (hQ : Q ∈ smDep p dep K 1 k) (a : ℕ) :
    Q ^ a ∈ smDep p dep K 1 ((a * k : ℕ) : ℝ) := by
  have h := powDep hQ a
  push_cast
  exact h

end degree

theorem keyMvP2 {γ Φ B : Type} {s : ℕ} (𝓜 : BinGauss γ s Φ B) (κ : v943885 Φ B s) {l E p n : ℕ} [Fact p.Prime]
    {c : γ → WittVector p (ResGeo.PFC p)} {Q : psIdl (ResGeo.PFC p) fun _ : Fin s => n}
    {R : psIdl (ResGeo.PFC p) fun _ : TowerConstsAux Φ s => n} (h : κ.FpDual 𝓜 l E p n c Q R) (a : ℕ) :
    v943885.FpDual 𝓜 { κ with N := a * κ.N } (a * l) (a * E) p n c (Q ^ a) (R ^ a) := by
  intro S _ _ T Θ v u c' hdl hW hvAux
  have key := h S T Θ v u hdl hW hvAux
  have hg : v943885.mvP4 𝓜 { κ with N := a * κ.N } (a * l) (a * E) v u = v943885.mvP4 𝓜 κ l E v u ^ a := by
    show v (𝓜.primrecGtUnpair2 κ.frame) ^ (a * l) * v κ.top ^ (a * E) * (((u κ.side)⁻¹ ^ (a * κ.N) : (WittVector p S)ˣ) :
        WittVector p S) = (v (𝓜.primrecGtUnpair2 κ.frame) ^ l * v κ.top ^ E * (((u κ.side)⁻¹ ^ κ.N : (WittVector p S)ˣ) :
        WittVector p S)) ^ a
    rw [mul_pow, mul_pow, ← Units.val_pow_eq_pow_val, ← pow_mul', ← pow_mul', ← pow_mul']
  have hc : ∀ x : WittVector p S, (x ^ a).coeff 0 = x.coeff 0 ^ a := fun x => map_pow WittVector.constantCoeff x a
  have ht : v943885.tower 𝓜 { κ with N := a * κ.N } v u = v943885.tower 𝓜 κ v u := rfl
  rw [map_pow, map_pow, key, hg, ht, hc]
  ring

theorem w662396 : w824582 := by
  intro taylor elim γ Φ B _ s 𝓜 I hM hC n hn
  obtain ⟨D', hD'⟩ := taylor γ Φ B s 𝓜 I hM hC n (2 * (s + 1) * n) hn
  refine ⟨D', fun k a => ?_⟩
  obtain ⟨e₀, he₀⟩ := elim s n (a * k) hn
  refine ⟨max e₀ (a * k + D'), fun p _ hp c hc Q₀ w686030 hk => ?_⟩
  obtain ⟨m, J, A, h, hh, hdegAux, hEq34, w817069⟩ := he₀ p (lt_of_le_of_lt (le_max_left _ _) hp) (ResGeo.PFC p)
    (Q₀ ^ a) (pow_ne_zero a w686030) (w256765 hk a)
  refine ⟨m, fun i => D p _ (J i) (Q₀ ^ a), A, h, hh, hdegAux.trans (le_max_left _ _), hEq34, fun i =>
    ⟨qMemDep (w817069 i).2 (by exact_mod_cast le_max_left _ _), ?_⟩⟩
  intro κ l E R₀ hR₀ hF
  obtain ⟨R', hR', hF'⟩ := hD' p c hc { κ with N := a * κ.N } (a * l) (a * E) (a * k) (Q₀ ^ a) (R₀ ^ a)
    (w256765 hR₀ a) (keyMvP2 𝓜 κ hF a) (J i) (w817069 i).1
  exact ⟨R', qMemDep hR' (by exact_mod_cast le_max_right _ _), hF'⟩

end Arithmetic.V.v621234
end
end

/- P.M35972 -/
section
noncomputable section
namespace Arithmetic.V.v621234
open APF.PPM.WCP MvPolynomial

section w109966
variable {σ S : Type} [CommRing S]

def w739323 (Φ : WVD.MulSubgroups S) (w : (σ →₀ ℕ) →+ ℤ) : WVD.MulSubgroups (MvPolynomial σ S) := {
  F x :=
    { carrier := {P | ∀ J, P.coeff J ∈ Φ.F (x + w J)}, add_mem' := fun {a b} ha hb J => add_mem (ha J) (hb J)
      zero_mem' := fun J => zero_mem _
      neg_mem' := fun {a} ha J => by rw [coeff_neg]; exact neg_mem (ha J) }
  one J := by
    classical
    show (1 : MvPolynomial σ S).coeff J ∈ Φ.F (0 + w J)
    rw [coeff_one]
    split_ifs with h
    · subst h; simpa using Φ.one
    · exact zero_mem _
  mul {x y a b} ha hb J := by
    classical
    show (a * b).coeff J ∈ Φ.F (x + y + w J)
    rw [coeff_mul]
    refine sum_mem fun e he => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at he
    have hxy : x + y + w J = x + w e.1 + (y + w e.2) := by rw [← he, map_add]; ring
    rw [hxy]
    exact Φ.mul (ha e.1) (hb e.2) }

theorem w024321 {Φ : WVD.MulSubgroups S} {w : (σ →₀ ℕ) →+ ℤ} {x : ℤ} {P : MvPolynomial σ S} :
    P ∈ (w739323 Φ w).F x ↔ ∀ J, P.coeff J ∈ Φ.F (x + w J) := Iff.rfl

theorem w405972 {Φ : WVD.MulSubgroups S} (hΦ : Monotone Φ.F) (w : (σ →₀ ℕ) →+ ℤ) :
    Monotone (w739323 Φ w).F := fun x y h P hP J =>
  hΦ (by linarith) ((w024321.1 hP) J)

variable (S) in
def w619721 : WVD.MulSubgroups S where
  F x := if 0 ≤ x then ⊤ else ⊥
  one := by simp
  mul {x y a b} ha hb := by
    by_cases hx : 0 ≤ x
    · by_cases hy : 0 ≤ y
      · simp [add_nonneg hx hy]
      · simp only [hy, ite_false, AddSubgroup.mem_bot] at hb
        rw [hb, mul_zero]; exact zero_mem _
    · simp only [hx, ite_false, AddSubgroup.mem_bot] at ha
      rw [ha, zero_mul]; exact zero_mem _

theorem w574209 {x : ℤ} {a : S} : a ∈ (w619721 S).F x ↔ 0 ≤ x ∨ a = 0 := by
  show a ∈ (if 0 ≤ x then ⊤ else ⊥ : AddSubgroup S) ↔ _
  split_ifs with h <;> simp [h]

theorem w339088 : Monotone (w619721 S).F := fun x y h a ha => by
  rw [w574209] at ha ⊢
  rcases ha with ha | ha
  · exact Or.inl (ha.trans h)
  · exact Or.inr ha

end w109966

section sm82
variable {p : ℕ} [Fact p.Prime] {σ R : Type} [CommRing R] {F : WVD.MulSubgroups R} {m : ℕ}

theorem finsuppGtPow (z : σ → WittVector p R) (γ : σ → ℤ) (hz : ∀ v, WVD.AnalyticAtH F (γ v) m (z v))
    (d : σ →₀ ℕ) : WVD.AnalyticAtH F (Finsupp.weight γ d) m (d.prod fun v e => z v ^ e) := by
  induction d using Finsupp.induction with
  | zero => simpa using (WVD.AnalyticAtH.ackMem : WVD.AnalyticAtH F 0 m (1 : WittVector p R))
  | single_add v k b _ _ ih =>
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (h := fun v e => z v ^ e) (pow_zero _), map_add, Finsupp.weight_single,
      nsmul_eq_mul]
    exact ((hz v).pow k).mul ih

theorem w267478 {z z' : WittVector p R} {γ δ : ℤ} (hz : WVD.AnalyticAtH F γ m z)
    (hz' : WVD.AnalyticAtH F γ m z') (hd : WVD.AnalyticAtH F (δ + γ) m (z - z')) (k : ℕ) :
    WVD.AnalyticAtH F (δ + k * γ) m (z ^ k - z' ^ k) := by
  rcases k with _ | k
  · simp only [pow_zero, sub_self]; exact WVD.AnalyticAtH.aevalIff
  rw [← geom_sum₂_mul]
  refine ((WVD.AnalyticAtH.mprA (γ := k * γ) fun i hi => ?_).mul hd).ofeqA (by push_cast; ring)
  have hi : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  refine ((hz.pow i).mul (hz'.pow (k + 1 - 1 - i))).ofeqA ?_
  rw [Nat.add_sub_cancel, Nat.cast_sub hi]; ring

theorem w739643 (z z' : σ → WittVector p R) (γ : σ → ℤ) (δ : ℤ)
    (hz : ∀ v, WVD.AnalyticAtH F (γ v) m (z v)) (hz' : ∀ v, WVD.AnalyticAtH F (γ v) m (z' v))
    (hd : ∀ v, WVD.AnalyticAtH F (δ + γ v) m (z v - z' v)) (d : σ →₀ ℕ) :
    WVD.AnalyticAtH F (δ + Finsupp.weight γ d) m ((d.prod fun v e => z v ^ e) - d.prod fun v e => z' v ^ e) := by
  induction d using Finsupp.induction with
  | zero => simp only [Finsupp.prod_zero_index, sub_self]; exact WVD.AnalyticAtH.aevalIff
  | single_add v k b _ _ ih =>
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (h := fun v e => z v ^ e) (pow_zero _),
      Finsupp.prod_single_index (h := fun v e => z' v ^ e) (pow_zero _), map_add,
      Finsupp.weight_single, nsmul_eq_mul,
      show ∀ a a' c c' : WittVector p R, a * c - a' * c' = a * (c - c') + (a - a') * c' from
        fun _ _ _ _ => by ring]
    exact ((((hz v).pow k).mul ih).ofeqA (by ring)).add
      (((w267478 (hz v) (hz' v) (hd v) k).mul (finsuppGtPow z' γ hz' b)).ofeqA (by ring))

end sm82

section weights
variable {κ : Type} {dep : κ → ℕ}

def w724118 (p : ℕ) (dep : κ → ℕ) : ProjH dep →+ ℤ := Finsupp.weight fun v : inrE dep => (p : ℤ) ^ v.1.2

theorem w537448 (p : ℕ) [Fintype κ] [DecidableEq κ] (J : ProjH dep) :
    w724118 p dep J = ∑ l, (domDeg p J l : ℤ) := by
  induction J using Finsupp.induction_linear with
  | zero => simp [domDeg]
  | add a b ha hb =>
    rw [map_add, ha, hb, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [domDeg, map_add, Nat.cast_add]
  | single v k =>
    rw [w724118, Finsupp.weight_single, Finset.sum_eq_single v.1.1]
    · simp [domDeg, Finsupp.weight_single]
    · intro l _ hl
      simp [domDeg, Finsupp.weight_single, Ne.symm hl]
    · simp

theorem w868523 {p : ℕ} [Fact p.Prime] [Fintype κ] [DecidableEq κ] {m : ℕ}
    (J : ProjH fun _ : κ => m + 1) : idlEqP p 1 J = (w724118 p _ J : ℝ) / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [depE, w537448]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Pi.one_apply, one_mul]
  rw [pow_succ, mul_div_mul_right _ _ hp]

theorem w934666 {ν : Type} [Fintype ν] [Fintype κ] (a b : ℤ) (d : ν ⊕ κ →₀ ℕ) :
    Finsupp.weight (Sum.elim (fun _ : ν => a) fun _ : κ => b) d =
      a * ∑ l, (d (.inl l) : ℤ) + b * ∑ k, (d (.inr k) : ℤ) := by
  rw [Finsupp.weight_eq_sum, Fintype.sum_sum_type, Finset.mul_sum, Finset.mul_sum]
  simp only [Sum.elim_inl, Sum.elim_inr, nsmul_eq_mul, mul_comm]

end weights

section points
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

theorem w319913 {σ : Type} (Φ : WVD.MulSubgroups S) (w : (σ →₀ ℕ) →+ ℤ) {γ : ℤ} {m : ℕ} {a : WittVector p S}
    (ha : WVD.AnalyticAtH Φ γ m a) :
    WVD.AnalyticAtH (w739323 Φ w) γ m (WittVector.map (C : S →+* MvPolynomial σ S) a) := by
  classical
  intro j hj
  rw [WittVector.map_coeff, w024321]
  intro J
  rw [coeff_C]
  split_ifs with hJA
  · subst hJA; simpa using ha j hj
  · exact zero_mem _

omit [Fact p.Prime] in
theorem w499176 {m : ℕ} (a : WittVector p S) : WVD.AnalyticAtH (w619721 S) 0 m a := fun j _ => by
  rw [w574209]; left; simp

omit [Fact p.Prime] in
theorem w300543 {σ : Type} {Φ : WVD.MulSubgroups S} {w : (σ →₀ ℕ) →+ ℤ} {x : ℤ} (v : σ)
    (h1 : x + w (Finsupp.single v 1) = 0) : (X v : MvPolynomial σ S) ∈ (w739323 Φ w).F x := by
  classical
  rw [w024321]
  intro J
  rw [coeff_X]
  split_ifs with hJA
  · subst hJA; rw [h1]; exact Φ.one
  · exact zero_mem _

omit [Fact p.Prime] in
theorem w907937 {κ : Type} {dep : κ → ℕ} (Φ : WVD.MulSubgroups S) (k : ℤ) (v : inrE dep) :
    (X v : psIdl S dep) ∈ (w739323 Φ (k • w724118 p dep)).F (-k * (p : ℤ) ^ v.1.2) :=
  w300543 v (by simp [w724118, Finsupp.weight_single])

omit [Fact p.Prime] in
theorem depAevalEq {κ : Type} {dep : κ → ℕ} (Φ : WVD.MulSubgroups S) (k : ℤ) (m : ℕ) (l : κ) :
    WVD.AnalyticAtH (w739323 Φ (k • w724118 p dep)) (-k) m (aevalId p dep S l) := by
  intro j _
  show (if h : j < dep l then (X (⟨(l, j), h⟩ : inrE dep) : MvPolynomial (inrE dep) S) else 0) ∈
    (w739323 Φ (k • w724118 p dep)).F (-k * (p : ℤ) ^ j)
  split_ifs with h
  · exact w907937 Φ k ⟨(l, j), h⟩
  · exact zero_mem _

end points

section w946426
variable {ν κ : Type} [Fintype ν] [Fintype κ]

theorem w578946 {d : ν ⊕ κ →₀ ℕ} (h : (∃ k, d (.inr k) ≠ 0) ∨ 2 ≤ ∑ l, d (.inl l)) :
    2 ≤ ∑ l, (d (.inl l) : ℤ) + 2 * ∑ k, (d (.inr k) : ℤ) ∧
      1 ≤ ∑ l, (d (.inl l) : ℤ) + ∑ k, (d (.inr k) : ℤ) := by
  have hA : 0 ≤ ∑ l, (d (.inl l) : ℤ) := Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
  have hB : 0 ≤ ∑ k, (d (.inr k) : ℤ) := Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
  rcases h with ⟨k, hk⟩ | h
  · have h1 : (1 : ℤ) ≤ d (.inr k) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
    have h2 : (d (.inr k) : ℤ) ≤ ∑ k, (d (.inr k) : ℤ) :=
      Finset.single_le_sum (f := fun k => (d (.inr k) : ℤ)) (fun _ _ => Int.natCast_nonneg _)
        (Finset.mem_univ k)
    constructor <;> linarith
  · have h2 : (2 : ℤ) ≤ ∑ l, (d (.inl l) : ℤ) := by exact_mod_cast h
    constructor <;> linarith

theorem w526613 {d : ν ⊕ κ →₀ ℕ} (h : (∃ k, d (.inr k) ≠ 0) ∨ 2 ≤ ∑ l, d (.inl l))
    (hl : ∃ l, d (.inl l) ≠ 0) : 2 ≤ ∑ l, (d (.inl l) : ℤ) + ∑ k, (d (.inr k) : ℤ) := by
  have hA : 0 ≤ ∑ l, (d (.inl l) : ℤ) := Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
  have hB : 0 ≤ ∑ k, (d (.inr k) : ℤ) := Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
  obtain ⟨l, hl⟩ := hl
  have h1 : (1 : ℤ) ≤ d (.inl l) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hl
  have h2 : (d (.inl l) : ℤ) ≤ ∑ l, (d (.inl l) : ℤ) :=
    Finset.single_le_sum (f := fun l => (d (.inl l) : ℤ)) (fun _ _ => Int.natCast_nonneg _) (Finset.mem_univ l)
  rcases h with ⟨k, hk⟩ | h
  · have h3 : (1 : ℤ) ≤ d (.inr k) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
    have h4 : (d (.inr k) : ℤ) ≤ ∑ k, (d (.inr k) : ℤ) :=
      Finset.single_le_sum (f := fun k => (d (.inr k) : ℤ)) (fun _ _ => Int.natCast_nonneg _)
        (Finset.mem_univ k)
    linarith
  · have h3 : (2 : ℤ) ≤ ∑ l, (d (.inl l) : ℤ) := by exact_mod_cast h
    linarith

end w946426

section iteration
variable {p : ℕ} [Fact p.Prime] {S ν κ : Type} [CommRing S]

def w169431 (m : ℕ) (N : ν → MvPolynomial (ν ⊕ κ) (WittVector p S))
    (η : Pt p ν (psIdl S fun _ : κ => m + 1)) (i : ν) : WittVector p (psIdl S fun _ : κ => m + 1) :=
  eval₂ (WittVector.map C) (Sum.elim η (aevalId p _ S)) (N i)

theorem w709213 [Fintype ν] [Fintype κ] {Φ : WVD.MulSubgroups S} (hΦ : Monotone Φ.F) {m c : ℕ}
    {N : ν → MvPolynomial (ν ⊕ κ) (WittVector p S)} (hN : ∀ i a, WVD.AnalyticAtH Φ c m ((N i).coeff a))
    (hsupp : ∀ i, ∀ a ∈ (N i).support, (∃ k, a (.inr k) ≠ 0) ∨ 2 ≤ ∑ l, a (.inl l))
    {η : Pt p ν (psIdl S fun _ : κ => m + 1)}
    (hΨ : ∀ i, WVD.AnalyticAtH (w739323 Φ ((2 * c : ℤ) • w724118 p fun _ : κ => m + 1)) (-c) m (η i))
    (hΓ : ∀ i, WVD.AnalyticAtH (w739323 (w619721 S) (w724118 p fun _ : κ => m + 1)) (-1) m (η i)) (i : ν) :
    WVD.AnalyticAtH (w739323 Φ ((2 * c : ℤ) • w724118 p fun _ : κ => m + 1)) (-c) m (w169431 m N η i) ∧
      WVD.AnalyticAtH (w739323 (w619721 S) (w724118 p fun _ : κ => m + 1)) (-1) m (w169431 m N η i) := by
  rw [w169431, eval₂_eq]
  constructor
  · have hz : ∀ v, WVD.AnalyticAtH (w739323 Φ ((2 * c : ℤ) • w724118 p fun _ : κ => m + 1))
        (Sum.elim (fun _ : ν => -(c : ℤ)) (fun _ : κ => -(2 * c : ℤ)) v) m (Sum.elim η (aevalId p _ S) v) := by
      rintro (l | l)
      · exact hΨ l
      · exact depAevalEq Φ (2 * c) m l
    refine WVD.AnalyticAtH.mprA fun d hd => ?_
    refine ((w319913 Φ _ (hN i d)).mul (finsuppGtPow _ _ hz d)).mono (w405972 hΦ _) ?_
    rw [w934666]
    have h2 := (w578946 (hsupp i d hd)).1
    nlinarith [mul_le_mul_of_nonneg_left h2 (Int.natCast_nonneg c)]
  · have hz : ∀ v, WVD.AnalyticAtH (w739323 (w619721 S) (w724118 p fun _ : κ => m + 1))
        (Sum.elim (fun _ : ν => (-1 : ℤ)) (fun _ : κ => -1) v) m (Sum.elim η (aevalId p _ S) v) := by
      rintro (l | l)
      · exact hΓ l
      · simpa using depAevalEq (w619721 S) 1 m l
    refine WVD.AnalyticAtH.mprA fun d hd => ?_
    refine ((w319913 (w619721 S) _ (w499176 (m := m) ((N i).coeff d))).mul
      (finsuppGtPow _ _ hz d)).mono (w405972 w339088 _) ?_
    rw [w934666]
    have h1 := (w578946 (hsupp i d hd)).2
    linarith

theorem w548087 [Fintype ν] [Fintype κ] {m : ℕ} {N : ν → MvPolynomial (ν ⊕ κ) (WittVector p S)}
    (hsupp : ∀ i, ∀ a ∈ (N i).support, (∃ k, a (.inr k) ≠ 0) ∨ 2 ≤ ∑ l, a (.inl l))
    {η η' : Pt p ν (psIdl S fun _ : κ => m + 1)} {r : ℕ}
    (hη : ∀ i, WVD.AnalyticAtH (w739323 (w619721 S) (w724118 p fun _ : κ => m + 1)) (-1) m (η i))
    (existsCongr : ∀ i, WVD.AnalyticAtH (w739323 (w619721 S) (w724118 p fun _ : κ => m + 1)) (-1) m (η' i))
    (hd : ∀ i, WVD.AnalyticAtH (w739323 (w619721 S) (w724118 p fun _ : κ => m + 1)) (-(r : ℤ) - 1) m
      (η i - η' i)) (i : ν) :
    WVD.AnalyticAtH (w739323 (w619721 S) (w724118 p fun _ : κ => m + 1)) (-(r : ℤ) - 2) m
      (w169431 m N η i - w169431 m N η' i) := by
  rw [w169431, w169431, eval₂_eq, eval₂_eq, ← Finset.sum_sub_distrib]
  refine WVD.AnalyticAtH.mprA fun d hd' => ?_
  rw [← mul_sub]
  by_cases hA : ∀ l, d (.inl l) = 0
  · have he : (∏ v ∈ d.support, Sum.elim η (aevalId p _ S) v ^ d v) =
        ∏ v ∈ d.support, Sum.elim η' (aevalId p _ S) v ^ d v := by
      refine Finset.prod_congr rfl fun v hvAux => ?_
      rcases v with l | l
      · exact absurd (hA l) (Finsupp.mem_support_iff.mp hvAux)
      · rfl
    rw [he, sub_self, mul_zero]
    exact WVD.AnalyticAtH.aevalIff
  · push Not at hA
    have hz : ∀ ζ : Pt p ν (psIdl S fun _ : κ => m + 1),
        (∀ i, WVD.AnalyticAtH (w739323 (w619721 S) (w724118 p fun _ : κ => m + 1)) (-1) m (ζ i)) →
        ∀ v, WVD.AnalyticAtH (w739323 (w619721 S) (w724118 p fun _ : κ => m + 1))
          (Sum.elim (fun _ : ν => (-1 : ℤ)) (fun _ : κ => -1) v) m (Sum.elim ζ (aevalId p _ S) v) := by
      intro ζ hζ v
      rcases v with l | l
      · exact hζ l
      · simpa using depAevalEq (w619721 S) 1 m l
    have hRangeNotMem : ∀ v, WVD.AnalyticAtH (w739323 (w619721 S) (w724118 p fun _ : κ => m + 1))
        (-(r : ℤ) + Sum.elim (fun _ : ν => (-1 : ℤ)) (fun _ : κ => -1) v) m
        (Sum.elim η (aevalId p _ S) v - Sum.elim η' (aevalId p _ S) v) := by
      rintro (l | l)
      · exact (hd l).ofeqA (by simp only [Sum.elim_inl]; ring)
      · simp only [Sum.elim_inr, sub_self]
        exact WVD.AnalyticAtH.aevalIff
    refine ((w319913 (w619721 S) _ (w499176 (m := m) ((N i).coeff d))).mul
      (w739643 _ _ _ _ (hz η hη) (hz η' existsCongr) hRangeNotMem d)).mono (w405972 w339088 _) ?_
    rw [w934666]
    have h2 := w526613 (hsupp i d hd') hA
    linarith

end iteration

theorem v572614 : v519249 := by
  intro p _ S ν κ _ _ _ _ Φ m c t N hΦ hN hsupp
  have e : ∀ n, (w169431 m N)^[n + 1] 0 = w169431 m N ((w169431 m N)^[n] 0) :=
    fun n => Function.iterate_succ_apply' _ _ _
  have good : ∀ r i,
      WVD.AnalyticAtH (w739323 Φ ((2 * c : ℤ) • w724118 p fun _ : κ => m + 1)) (-c) m
        ((w169431 m N)^[r] 0 i) ∧
      WVD.AnalyticAtH (w739323 (w619721 S) (w724118 p fun _ : κ => m + 1)) (-1) m
        ((w169431 m N)^[r] 0 i) := by
    intro r
    induction r with
    | zero => intro i; exact ⟨WVD.AnalyticAtH.aevalIff, WVD.AnalyticAtH.aevalIff⟩
    | succ r ih =>
      intro i
      rw [e r]
      exact w709213 hΦ hN hsupp (fun i => (ih i).1) (fun i => (ih i).2) i
  have diff : ∀ r : ℕ, ∀ i, WVD.AnalyticAtH (w739323 (w619721 S) (w724118 p fun _ : κ => m + 1)) (-(r : ℤ) - 1) m
      ((w169431 m N)^[r + 1] 0 i - (w169431 m N)^[r] 0 i) := by
    intro r
    induction r with
    | zero => intro i; simpa using (good 1 i).2
    | succ r ih =>
      intro i
      have h := w548087 hsupp (fun i => (good (r + 1) i).2) (fun i => (good r i).2) ih i
      rw [← e (r + 1), ← e r] at h
      exact h.ofeqA (by push_cast; ring)
  have hp1 : (1 : ℤ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hpmAux : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m
  refine ⟨(w169431 m N)^[t * p ^ m] 0, fun i j hj => ⟨?_, ?_, ?_⟩⟩
  · have h := w024321.1 ((good (t * p ^ m) i).2 j hj)
    rw [smDep3, mem_restrictSupport_iff]
    intro J hJA
    rcases w574209.1 (h J) with h0 | h0
    · show (p : ℝ) ^ j / (p : ℝ) ^ m ≤ idlEqP p 1 J
      rw [w868523, div_le_div_iff_of_pos_right hpmAux]
      have h1 : (p : ℤ) ^ j ≤ w724118 p (fun _ : κ => m + 1) J := by linarith
      exact_mod_cast h1
    · exact absurd h0 (mem_support_iff.mp hJA)
  · intro J
    refine hΦ ?_ (w024321.1 ((good (t * p ^ m) i).1 j hj) J)
    rw [AddMonoidHom.smul_apply, smul_eq_mul, w537448]
    have h0 : (0 : ℤ) ≤ c * p ^ j := by positivity
    linarith
  · have e' : eval₂ (WittVector.map C) (Sum.elim ((w169431 m N)^[t * p ^ m] 0)
        (aevalId p (fun _ : κ => m + 1) S)) (N i) = (w169431 m N)^[t * p ^ m + 1] 0 i := by
      rw [e]; rfl
    rw [e', ← neg_sub]
    have h := w024321.1 ((diff (t * p ^ m) i).exAlgClos j hj)
    rw [smDep3, mem_restrictSupport_iff]
    intro J hJA
    rcases w574209.1 (h J) with h0 | h0
    · show (t : ℝ) ≤ idlEqP p 1 J
      rw [w868523, le_div_iff₀ hpmAux]
      have h1 : (1 : ℤ) ≤ (p : ℤ) ^ j := one_le_pow₀ hp1
      have h2 : ((t * p ^ m : ℕ) : ℤ) + 1 ≤ (((t * p ^ m : ℕ) : ℤ) + 1) * (p : ℤ) ^ j :=
        le_mul_of_one_le_right (by positivity) h1
      have h3 : ((t * p ^ m : ℕ) : ℤ) ≤ w724118 p (fun _ : κ => m + 1) J := by nlinarith
      push_cast at h3
      exact_mod_cast h3
    · exact absurd h0 (mem_support_iff.mp hJA)

end Arithmetic.V.v621234
end
end

/- P.M60047 -/
section
noncomputable section
namespace Arithmetic.V.v748001
open APF APF.PPM.WCP

variable {p : ℕ} [Fact p.Prime]

private theorem wittIffCoeff {S : Type} [CommRing S] {n : ℕ} {a b : WittVector p S} :
    WittVector.truncate n a = WittVector.truncate n b ↔ ∀ j < n, a.coeff j = b.coeff j := by
  constructor
  · intro h j hj
    have h' := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) h
    simpa only [WittVector.coeff_truncate] using h'
  · intro h
    apply TruncatedWittVector.ext
    intro i
    simpa only [WittVector.coeff_truncate] using h i i.2

private theorem w377777 {γ ι A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (c : γ → WittVector p A)
    (x : ι → WittVector p A) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    WittVector.map f (w021680 c x P) =
      w021680 (fun g => WittVector.map f (c g)) (fun l => WittVector.map f (x l)) P := by
  have h : (WittVector.map f).comp (w021680 c x) =
      w021680 (fun g => WittVector.map f (c g)) (fun l => WittVector.map f (x l)) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [w021680]
    · intro v
      cases v <;> simp [w021680]
  exact RingHom.congr_fun h P

private theorem w644509 {γ ι S : Type} [CommRing S] (n : ℕ) (c : γ → WittVector p S)
    {x x' : ι → WittVector p S} (h : ∀ l, WittVector.truncate n (x l) = WittVector.truncate n (x' l))
    (P : MvPolynomial (γ ⊕ ι) ℤ) :
    WittVector.truncate n (w021680 c x P) = WittVector.truncate n (w021680 c x' P) := by
  have e : (WittVector.truncate n).comp (w021680 c x) = (WittVector.truncate n).comp (w021680 c x') := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [w021680]
    · intro v
      cases v <;> simp [w021680, h]
  exact RingHom.congr_fun e P

private theorem w965479 {S : Type} [Field S] [CharP S p] (n : ℕ) {d d' a a' b b' : WittVector p S}
    (hd : d.coeff 0 ≠ 0) (hdd : WittVector.truncate n d = WittVector.truncate n d')
    (hb : WittVector.truncate n b = WittVector.truncate n b') (h : d * a = b) (h' : d' * a' = b') :
    WittVector.truncate n a = WittVector.truncate n a' := by
  have hu : IsUnit (WittVector.truncate n d) := (WittVector.isUnit_of_coeff_zero_ne_zero d hd).map _
  apply hu.mul_left_cancel
  rw [← map_mul, h, hb, ← h', map_mul, hdd]

private theorem w093886 {K B C : Type} [CommRing K] [CommRing B] [CommRing C] [Algebra K B] [Algebra K C]
    (f : B →ₐ[K] C) (w : WittVector p K) :
    WittVector.map (f : B →+* C) (WittVector.map (algebraMap K B) w) = WittVector.map (algebraMap K C) w := by
  apply WittVector.ext
  intro j
  simp [WittVector.map_coeff]

private theorem w256933 {γ ι K B C : Type} [CommRing K] [CommRing B] [CommRing C] [Algebra K B] [Algebra K C]
    (f : B →ₐ[K] C) (c : γ → WittVector p K) (x : ι → WittVector p B) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    WittVector.map (f : B →+* C) (w021680 (fun g => WittVector.map (algebraMap K B) (c g)) x P) =
      w021680 (fun g => WittVector.map (algebraMap K C) (c g)) (fun l => WittVector.map (f : B →+* C) (x l)) P := by
  rw [w377777]
  simp only [w093886]

private theorem w053244 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : w930919 c x 0 a = w021680 c x (a.coeff 0) := by
  rw [w930919, Polynomial.eval₂_at_zero]

private theorem evalId5L {ι K S : Type} [CommRing K] [CommRing S] [Algebra K S] (dep : ι → ℕ) {z z' : Pt p ι S}
    (h : ∀ l, ∀ j < dep l, (z l).coeff j = (z' l).coeff j) (Q : psIdl K dep) : ev K dep z Q = ev K dep z' Q := by
  have e : (fun v : inrE dep => (z v.1.1).coeff v.1.2) = fun v => (z' v.1.1).coeff v.1.2 :=
    funext fun v => h v.1.1 v.1.2 v.2
  simp only [ev, e]

private theorem aevalEq_11 {ι K B C : Type} [CommRing K] [CommRing B] [CommRing C] [Algebra K B] [Algebra K C]
    (dep : ι → ℕ) (f : B →ₐ[K] C) (z : Pt p ι B) (Q : psIdl K dep) :
    ev K dep (Pt.map (f : B →+* C) z) Q = f (ev K dep z Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [ev]
  | add P Q hP hQ => rw [map_add, map_add, map_add, hP, hQ]
  | mul_X P v hP =>
    rw [map_mul, map_mul, map_mul, hP]
    simp [ev, Pt.map, WittVector.map_coeff]

private theorem depEqCoeff {ι K S : Type} [CommRing K] [CommRing S] [Algebra K S] (dep : ι → ℕ) (z : Pt p ι S) (v : inrE dep) :
    ev K dep z (MvPolynomial.X v) = (z v.1.1).coeff v.1.2 :=
  MvPolynomial.aeval_X _ _

private theorem depEqQ {ι K : Type} [CommRing K] (dep : ι → ℕ) (Q : psIdl K dep) : ev K dep (aevalId p dep K) Q = Q := by
  have h : (fun v : inrE dep => (aevalId p dep K v.1.1).coeff v.1.2) = MvPolynomial.X := by
    funext v
    simp [aevalId, v.2]
    try rfl
  simp only [ev, h, MvPolynomial.aeval_X_left_apply]

private theorem w133835 {γ ι : Type} (n : ℕ) (c : γ → WittVector p (ResGeo.PFC p)) {S : Type}
    [CommRing S] [Algebra (ResGeo.PFC p) S] (x : Pt p ι S) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    WittVector.truncate n (w021680 (fun g => WittVector.map (algebraMap (ResGeo.PFC p) S) (c g)) x P) =
      WittVector.truncate n (WittVector.map (ev (ResGeo.PFC p) (fun _ : ι => n) x : _ →+* S)
        (w021680 (fun g => WittVector.map (algebraMap (ResGeo.PFC p) (psIdl (ResGeo.PFC p) fun _ : ι => n)) (c g))
          (aevalId p (fun _ : ι => n) (ResGeo.PFC p)) P)) := by
  rw [w256933]
  apply w644509
  intro l
  rw [wittIffCoeff]
  intro j hj
  simp [WittVector.map_coeff, aevalId, hj]
  exact (depEqCoeff (K := ResGeo.PFC p) (fun _ : ι => n) x ⟨(l, j), hj⟩).symm

theorem v452367 : w895891 := by
  intro γ σ ν ζ φ 𝒜 p _ n c f Q₀ k hn hW H
  classical
  obtain ⟨logDetGt, hdU⟩ : ∃ d : psIdl (ResGeo.PFC p) (fun _ : σ ⊕ ν => n),
      (w021680 (fun g => WittVector.map (algebraMap (ResGeo.PFC p) (psIdl (ResGeo.PFC p) fun _ : σ ⊕ ν => n)) (c g))
        (aevalId p (fun _ : σ ⊕ ν => n) (ResGeo.PFC p)) 𝒜.D).coeff 0 = d := ⟨_, rfl⟩
  have hD0 : ∀ (S : Type) [CommRing S] [Algebra (ResGeo.PFC p) S] (x : Pt p (σ ⊕ ν) S),
      (w021680 (fun g => WittVector.map (algebraMap (ResGeo.PFC p) S) (c g)) x 𝒜.D).coeff 0 =
        ev (ResGeo.PFC p) (fun _ : σ ⊕ ν => n) x logDetGt := by
    intro S _ _ x
    rw [wittIffCoeff.1 (w133835 n c x 𝒜.D) 0 hn, WittVector.map_coeff, hdU]
    rfl
  have hΘ : ∀ (S : Type) [CommRing S] (c' : γ → WittVector p S) (x : Pt p (σ ⊕ ν) S) (Θ : WittVector p S),
      w930919 c' x Θ 𝒜.W = 0 → Θ = 0 := by
    intro S _ c' x Θ h
    rwa [hW, w930919, Polynomial.eval₂_X] at h
  by_cases h0 : logDetGt = 0
  · refine ⟨0, Submodule.zero_mem _, ?_⟩
    intro S _ _ _ x Θ β Z
    dsimp only
    intro hD
    exact absurd (by rw [hD0 S x, h0, map_zero]) hD
  have hpowA := powers_le_nonZeroDivisors_of_noZeroDivisors h0
  haveI : IsDomain (Localization.Away logDetGt) := IsLocalization.isDomain_localization hpowA
  haveI : CharP (Localization.Away logDetGt) p :=
    charP_of_injective_algebraMap (algebraMap (ResGeo.PFC p) (Localization.Away logDetGt)).injective p
  let i₀ := IsScalarTower.toAlgHom (ResGeo.PFC p) (psIdl (ResGeo.PFC p) fun _ : σ ⊕ ν => n) (Localization.Away logDetGt)
  have hi₀ : Function.Injective i₀ := by
    simpa [i₀, IsScalarTower.coe_toAlgHom'] using IsLocalization.injective (Localization.Away logDetGt) hpowA
  let x₀ : Pt p (σ ⊕ ν) (Localization.Away logDetGt) := Pt.map (i₀ : _ →+* _) (aevalId p (fun _ : σ ⊕ ν => n) (ResGeo.PFC p))
  let c₀ := fun g => WittVector.map (algebraMap (ResGeo.PFC p) (Localization.Away logDetGt)) (c g)
  have w385000 : (w021680 c₀ x₀ 𝒜.D).coeff 0 = i₀ logDetGt := by
    have e := congrArg (fun w => WittVector.coeff w 0)
      (w256933 i₀ c (aevalId p (fun _ : σ ⊕ ν => n) (ResGeo.PFC p)) 𝒜.D)
    simp only [WittVector.map_coeff] at e
    rw [hdU] at e
    exact e.symm
  have hu : IsUnit (i₀ logDetGt) := by
    exact IsLocalization.Away.algebraMap_isUnit (S := Localization.Away logDetGt) logDetGt
  let u := WittVector.mkUnit (a := hu.unit) (A := w021680 c₀ x₀ 𝒜.D) (by rw [w385000, IsUnit.unit_spec])
  have hu' : (u : WittVector p (Localization.Away logDetGt)) = w021680 c₀ x₀ 𝒜.D := WittVector.coe_mkUnit _
  let Z₀ : Pt p ζ (Localization.Away logDetGt) := fun i => ↑u⁻¹ * w021680 c₀ x₀ ((𝒜.z f i).coeff 0)
  let β₀ : WittVector p (Localization.Away logDetGt) := ↑u⁻¹ * w021680 c₀ x₀ ((𝒜.β f).coeff 0)
  have dependsOnAux_13 : ∀ i, w021680 c₀ x₀ 𝒜.D * Z₀ i = w021680 c₀ x₀ ((𝒜.z f i).coeff 0) := fun i => by
    rw [← hu', Units.mul_inv_cancel_left]
  have hβ₀ : w021680 c₀ x₀ 𝒜.D * β₀ = w021680 c₀ x₀ ((𝒜.β f).coeff 0) := by
    rw [← hu', Units.mul_inv_cancel_left]
  let Ω₀ := AlgebraicClosure (FractionRing (Localization.Away logDetGt))
  let ι₀ : Localization.Away logDetGt →+* Ω₀ := (algebraMap (FractionRing (Localization.Away logDetGt)) Ω₀).comp
    (algebraMap (Localization.Away logDetGt) (FractionRing (Localization.Away logDetGt)))
  have w990036 : Function.Injective ι₀ := (algebraMap (FractionRing (Localization.Away logDetGt)) Ω₀).injective.comp
    (IsFractionRing.injective (Localization.Away logDetGt) (FractionRing (Localization.Away logDetGt)))
  letI alg : Algebra (ResGeo.PFC p) Ω₀ := (ι₀.comp (algebraMap (ResGeo.PFC p) (Localization.Away logDetGt))).toAlgebra
  let j₀ : Localization.Away logDetGt →ₐ[ResGeo.PFC p] Ω₀ := { ι₀ with commutes' := fun _ => rfl }
  have hMulLeAdd : Function.Injective j₀ := w990036
  have w339904 : ∀ P, w021680 (fun g => WittVector.map (algebraMap (ResGeo.PFC p) Ω₀) (c g))
      (Pt.map (j₀ : _ →+* Ω₀) x₀) P = WittVector.map (j₀ : _ →+* Ω₀) (w021680 c₀ x₀ P) :=
    fun P => (w256933 j₀ c x₀ P).symm
  have htRank : ∀ Q, ev (ResGeo.PFC p) (fun _ : σ ⊕ ν => n) (Pt.map (j₀ : _ →+* Ω₀) x₀) Q = j₀ (i₀ Q) := by
    intro Q
    rw [aevalEq_11]
    show j₀ (ev _ _ (Pt.map (i₀ : _ →+* _) (aevalId p (fun _ : σ ⊕ ν => n) (ResGeo.PFC p))) Q) = _
    rw [aevalEq_11, depEqQ]
  have hinj : Function.Injective (ev (ResGeo.PFC p) (fun _ : σ ⊕ ν => n) (Pt.map (j₀ : _ →+* Ω₀) x₀)) :=
    fun a b hab => hi₀ (hMulLeAdd ((htRank a).symm.trans (hab.trans (htRank b))))
  have w838659 : (w021680 (fun g => WittVector.map (algebraMap (ResGeo.PFC p) Ω₀) (c g)) (Pt.map (j₀ : _ →+* Ω₀) x₀)
      𝒜.D).coeff 0 ≠ 0 := by
    rw [w339904, WittVector.map_coeff, w385000]
    intro h
    exact hu.ne_zero (hMulLeAdd (h.trans (map_zero j₀).symm))
  obtain ⟨y, hy, hQ⟩ := @H Ω₀ _ _ alg (Pt.map (j₀ : _ →+* Ω₀) x₀) (WittVector.map (j₀ : _ →+* Ω₀) β₀)
    (Pt.map (j₀ : _ →+* Ω₀) Z₀) hinj w838659
    (fun i => by (rw [w053244, w339904, w339904, ← dependsOnAux_13 i, map_mul]) <;> rfl)
    (by (rw [w053244, w339904, w339904, ← hβ₀, ← map_mul]) <;> rfl)
  unfold w714333 at hy
  obtain ⟨R, hR, rfl⟩ := Submodule.mem_map.1 hy
  have hE : ev (ResGeo.PFC p) _ (fun l => x₀ (.inl l)) Q₀ =
      β₀.coeff 0 ^ p ^ (n - 1) * ev (ResGeo.PFC p) (fun _ : ζ => n) Z₀ R := by
    apply hMulLeAdd
    have e₁ := aevalEq_11 (fun _ : σ => n) j₀ (fun l => x₀ (.inl l)) Q₀
    have e₂ := aevalEq_11 (fun _ : ζ => n) j₀ Z₀ R
    rw [map_mul, map_pow, ← e₁, ← e₂]
    exact hQ
  refine ⟨R, hR, ?_⟩
  intro S _ _ _ x Θ β Z
  dsimp only
  intro hD w981598 hZImpl hβ
  obtain rfl := hΘ S _ x Θ w981598
  haveI : CharP S p := charP_of_injective_algebraMap (algebraMap (ResGeo.PFC p) S).injective p
  let w112993 := ev (ResGeo.PFC p) (fun _ : σ ⊕ ν => n) x
  have hφ : w112993 logDetGt ≠ 0 := fun h => hD ((hD0 S x).trans h)
  let ψ : Localization.Away logDetGt →+* S := IsLocalization.lift (M := Submonoid.powers logDetGt) (g := (w112993 : _ →+* S))
    fun t => by
      obtain ⟨m, hm⟩ := (Submonoid.mem_powers_iff _ _).1 t.2
      rw [← hm, map_pow]
      exact (Ne.isUnit hφ).pow m
  have hψ : ∀ a, ψ (algebraMap _ (Localization.Away logDetGt) a) = w112993 a := fun a => IsLocalization.lift_eq _ a
  have w363611 : ∀ r, ψ (algebraMap (ResGeo.PFC p) (Localization.Away logDetGt) r) = algebraMap (ResGeo.PFC p) S r := by
    intro r
    rw [IsScalarTower.algebraMap_apply (ResGeo.PFC p) (psIdl (ResGeo.PFC p) fun _ : σ ⊕ ν => n), hψ]
    exact w112993.commutes r
  let w663671 : Localization.Away logDetGt →ₐ[ResGeo.PFC p] S := { ψ with commutes' := w363611 }
  have hx : ∀ l, WittVector.truncate n (x l) = WittVector.truncate n (Pt.map (w663671 : _ →+* S) x₀ l) := by
    intro l
    rw [wittIffCoeff]
    intro j hj
    have hu : (aevalId p (fun _ : σ ⊕ ν => n) (ResGeo.PFC p) l).coeff j = MvPolynomial.X ⟨(l, j), hj⟩ := by
      simp [aevalId, hj]
    show _ = w663671 (i₀ ((aevalId p (fun _ : σ ⊕ ν => n) (ResGeo.PFC p) l).coeff j))
    rw [hu]
    exact ((hψ (MvPolynomial.X ⟨(l, j), hj⟩)).trans
      (depEqCoeff (K := ResGeo.PFC p) (fun _ : σ ⊕ ν => n) x ⟨(l, j), hj⟩)).symm
  have w390249 : ∀ P, w021680 (fun g => WittVector.map (algebraMap (ResGeo.PFC p) S) (c g))
      (Pt.map (w663671 : _ →+* S) x₀) P = WittVector.map (w663671 : _ →+* S) (w021680 c₀ x₀ P) :=
    fun P => (w256933 w663671 c x₀ P).symm
  have htrAux : ∀ P, WittVector.truncate n (w021680 (fun g => WittVector.map (algebraMap (ResGeo.PFC p) S) (c g)) x P) =
      WittVector.truncate n (WittVector.map (w663671 : _ →+* S) (w021680 c₀ x₀ P)) := by
    intro P
    rw [← w390249]
    exact w644509 n _ hx P
  have hZS : ∀ i, WittVector.truncate n (Z i) = WittVector.truncate n (WittVector.map (w663671 : _ →+* S) (Z₀ i)) := by
    intro i
    have h' : WittVector.map (w663671 : _ →+* S) (w021680 c₀ x₀ 𝒜.D) * WittVector.map (w663671 : _ →+* S) (Z₀ i) =
        WittVector.map (w663671 : _ →+* S) (w021680 c₀ x₀ ((𝒜.z f i).coeff 0)) := by
      rw [← map_mul, dependsOnAux_13 i]
    exact w965479 n hD (htrAux 𝒜.D) (htrAux _) ((hZImpl i).trans (w053244 _ _ _)) h'
  have w236181 : WittVector.truncate n β = WittVector.truncate n (WittVector.map (w663671 : _ →+* S) β₀) := by
    have h' : WittVector.map (w663671 : _ →+* S) (w021680 c₀ x₀ 𝒜.D) * WittVector.map (w663671 : _ →+* S) β₀ =
        WittVector.map (w663671 : _ →+* S) (w021680 c₀ x₀ ((𝒜.β f).coeff 0)) := by
      rw [← map_mul, hβ₀]
    exact w965479 n hD (htrAux 𝒜.D) (htrAux _) (hβ.trans (w053244 _ _ _)) h'
  have e := congrArg w663671 hE
  rw [map_mul, map_pow, ← aevalEq_11 (fun _ : σ => n) w663671, ← aevalEq_11 (fun _ : ζ => n) w663671] at e
  rw [wittIffCoeff.1 w236181 0 hn,
    evalId5L (K := ResGeo.PFC p) _ (fun l j hj => wittIffCoeff.1 (hx (.inl l)) j hj),
    evalId5L (K := ResGeo.PFC p) _ (fun i j hj => wittIffCoeff.1 (hZS i) j hj)]
  exact e

end Arithmetic.V.v748001
end
end

/- P.M85256 -/
section
noncomputable section
namespace Arithmetic.V.v621234
open APF APF.PPM.WCP MvPolynomial
open Arithmetic.submoduleMatrix.v542217 (MatCoeffCarrier v483322 v462320)

theorem w895729 : w046125 := by
  intro hGGIndepHspanHsize p _ K ζ _ _ _ n k R hn hR
  obtain ⟨R', hdegAux, -, htRank⟩ := (hGGIndepHspanHsize p K n).2.2.2.2 k R hn hR
  refine ⟨R', hdegAux, ?_⟩
  let u : Pt p (Option ζ) (MatCoeffCarrier K n (Option ζ)) := aevalId p (fun _ : Option ζ => n) K
  let Y : Pt p ζ (MatCoeffCarrier K n (Option ζ)) := fun w => u (some w)
  let x' : Pt p (Option ζ) (MatCoeffCarrier K n (Option ζ)) := fun o => o.elim 1 Y * u none
  have hxn : x' none = u none := one_mul _
  have hu0 : (u none).coeff 0 = X (⟨(none, 0), hn⟩ : inrE fun _ : Option ζ => n) := by
    simp [u, aevalId, WittVector.coeff_mk, hn]
    rfl
  have key : ev K _ x' R' = ((u none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ Y R := by
    letI : Algebra K (FractionRing (MatCoeffCarrier K n (Option ζ))) :=
      ((algebraMap (MatCoeffCarrier K n (Option ζ)) (FractionRing (MatCoeffCarrier K n (Option ζ)))).comp
        (algebraMap K (MatCoeffCarrier K n (Option ζ)))).toAlgebra
    let φ : MatCoeffCarrier K n (Option ζ) →ₐ[K] FractionRing (MatCoeffCarrier K n (Option ζ)) :=
      { algebraMap (MatCoeffCarrier K n (Option ζ)) (FractionRing (MatCoeffCarrier K n (Option ζ))) with commutes' := fun _ => rfl }
    have hφ : Function.Injective φ := fun a b h =>
      IsFractionRing.injective (MatCoeffCarrier K n (Option ζ)) (FractionRing (MatCoeffCarrier K n (Option ζ))) h
    have e0 :
        (Pt.map (φ : MatCoeffCarrier K n (Option ζ) →+* FractionRing (MatCoeffCarrier K n (Option ζ))) x' none).coeff 0 =
          φ ((u none).coeff 0) := by
      show (WittVector.map (φ : MatCoeffCarrier K n (Option ζ) →+* FractionRing (MatCoeffCarrier K n (Option ζ))) (x' none)).coeff 0 = _
      rw [WittVector.map_coeff, hxn]
      rfl
    have h0 : (Pt.map (φ : MatCoeffCarrier K n (Option ζ) →+* FractionRing (MatCoeffCarrier K n (Option ζ))) x' none).coeff 0 ≠ 0 := by
      rw [e0, hu0]
      exact fun h => X_ne_zero _ (hφ (h.trans (map_zero φ).symm))
    have hx : ∀ w, Pt.map (φ : MatCoeffCarrier K n (Option ζ) →+* FractionRing (MatCoeffCarrier K n (Option ζ))) x' (some w) =
        Pt.map (φ : MatCoeffCarrier K n (Option ζ) →+* FractionRing (MatCoeffCarrier K n (Option ζ))) x' none *
          Pt.map (φ : MatCoeffCarrier K n (Option ζ) →+* FractionRing (MatCoeffCarrier K n (Option ζ))) Y w := by
      intro w
      show WittVector.map (φ : MatCoeffCarrier K n (Option ζ) →+* FractionRing (MatCoeffCarrier K n (Option ζ))) (Y w * u none) =
        WittVector.map (φ : MatCoeffCarrier K n (Option ζ) →+* FractionRing (MatCoeffCarrier K n (Option ζ))) (x' none) *
          WittVector.map (φ : MatCoeffCarrier K n (Option ζ) →+* FractionRing (MatCoeffCarrier K n (Option ζ))) (Y w)
      rw [hxn, map_mul, mul_comm]
    apply hφ
    rw [sfE, htRank _ _ _ h0 hx, e0, map_mul, map_pow, map_pow, sfE]
  intro S _ _ x y
  let z : Pt p (Option ζ) S := fun o => o.elim x y
  let ψ := ev K (fun _ : Option ζ => n) z
  have hu : ∀ o, WittVector.truncate n (WittVector.map (ψ : MatCoeffCarrier K n (Option ζ) →+* S) (u o)) =
      WittVector.truncate n (z o) :=
    fun o => by exact wittVecE2 (K := K) (S := S) (dep := fun _ : Option ζ => n) z o
  have h1 := congrArg ψ key
  rw [sfE, map_mul, map_pow, map_pow, sfE] at h1
  have e1 : ev K _ (Pt.map (ψ : MatCoeffCarrier K n (Option ζ) →+* S) x') R' =
      ev K _ (fun o : Option ζ => o.elim 1 y * x) R' := by
    refine congrArg (fun f : MatCoeffCarrier K n (Option ζ) →ₐ[K] S => f R') (evalId5L fun o => ?_)
    cases o with
    | none =>
      show WittVector.truncate n (WittVector.map (ψ : MatCoeffCarrier K n (Option ζ) →+* S) (x' none)) =
        WittVector.truncate n (1 * x)
      rw [hxn, one_mul]
      exact hu none
    | some w =>
      show WittVector.truncate n (WittVector.map (ψ : MatCoeffCarrier K n (Option ζ) →+* S) (u (some w) * u none)) =
        WittVector.truncate n (y w * x)
      rw [map_mul, map_mul, map_mul, hu (some w), hu none]
      rfl
  have e2 : ev K _ (Pt.map (ψ : MatCoeffCarrier K n (Option ζ) →+* S) Y) R = ev K _ y R :=
    congrArg (fun f : MatCoeffCarrier K n ζ →ₐ[K] S => f R) (evalId5L fun w => hu (some w))
  have e3A : ψ ((u none).coeff 0) = x.coeff 0 := by
    rw [hu0]
    exact depEqCoeff z _
  rw [e1, e2, e3A] at h1
  exact h1

end Arithmetic.V.v621234
end
end

/- P.M77909 -/
section
noncomputable section
namespace Arithmetic.V.w618655.v633830
open MvPolynomial

namespace CutWt

private lemma w209902 {σ : Type} (m : σ →₀ ℕ) (i : σ) :
    ((m + Finsupp.single i 1).sum fun _ e => e) = (m.sum fun _ e => e) + 1 := by
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]

private lemma w861601 {σ R : Type} [CommSemiring R] (p : MvPolynomial σ R) (i : σ)
    (h : pderiv i p ≠ 0) : (pderiv i p).totalDegree + 1 ≤ p.totalDegree := by
  have key : ∀ m ∈ (pderiv i p).support, (m.sum fun _ e => e) + 1 ≤ p.totalDegree := by
    intro m hm
    rw [mem_support_iff, coeff_pderiv] at hm
    rw [← w209902]
    exact le_totalDegree (mem_support_iff.2 (left_ne_zero_of_mul hm))
  obtain ⟨m, hm⟩ : (pderiv i p).support.Nonempty := by
    rwa [Finset.nonempty_iff_ne_empty, Ne, support_eq_empty]
  have hpos : 1 ≤ p.totalDegree := le_trans (Nat.le_add_left 1 _) (key m hm)
  have hle : (pderiv i p).totalDegree ≤ p.totalDegree - 1 :=
    Finset.sup_le fun m hm => by have := key m hm; omega
  omega

private lemma w416635 {σ F : Type} [Field F] [CharZero F] (p : MvPolynomial σ F)
    (h : p.totalDegree ≠ 0) : ∃ i, pderiv i p ≠ 0 := by
  classical
  have hNeA : ¬ ∀ m ∈ p.support, (m.sum fun _ e => e) = 0 :=
    fun H => h (Finset.sup_eq_bot_iff _ _ |>.2 H)
  push Not at hNeA
  obtain ⟨m, hm, hm0⟩ := hNeA
  obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
    by_contra! H
    exact hm0 (Finset.sum_eq_zero fun i _ => H i)
  refine ⟨i, fun h0 => ?_⟩
  have hc := congrArg (fun q : MvPolynomial σ F => q.coeff (m - Finsupp.single i 1)) h0
  rw [coeff_pderiv,
    tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi))] at hc
  exact mul_ne_zero (mem_support_iff.1 hm) (Nat.cast_add_one_ne_zero _) (hc.trans (by simp))

private lemma w277010 {σ F : Type} [Field F] (y : σ → F) (p : MvPolynomial σ F) (hp : p ≠ 0)
    (hy : eval y p = 0) : p.totalDegree ≠ 0 := by
  intro h0
  rw [totalDegree_eq_zero_iff_eq_C] at h0
  rw [h0, eval_C] at hy
  exact hp (by rw [h0, hy, C_0])

private lemma evalEqTotalDeg {σ F : Type} [Field F] [CharZero F] (y : σ → F) (n : ℕ) :
    ∀ p : MvPolynomial σ F, p.totalDegree ≤ n → p ≠ 0 → eval y p = 0 →
      ∃ (ℓ : List σ) (j : σ), ℓ.length + 1 ≤ p.totalDegree ∧ eval y (ℓ.foldr (fun i P => pderiv i P) p) = 0 ∧
        eval y (pderiv j (ℓ.foldr (fun i P => pderiv i P) p)) ≠ 0 := by
  induction n with
  | zero =>
    intro p hn hp hy
    exact absurd (Nat.le_zero.1 hn) (w277010 y p hp hy)
  | succ n ih =>
    intro p hn hp hy
    have hdegAux := w277010 y p hp hy
    by_cases hj : ∃ j, eval y (pderiv j p) ≠ 0
    · obtain ⟨j, hj⟩ := hj
      exact ⟨[], j, by simpa using Nat.one_le_iff_ne_zero.2 hdegAux, hy, hj⟩
    · push Not at hj
      obtain ⟨i, hi⟩ := w416635 p hdegAux
      have hlt := w861601 p i hi
      obtain ⟨ℓ, j, hl, h1, h2⟩ := ih (pderiv i p) (by omega) hi (hj i)
      refine ⟨ℓ ++ [i], j, ?_, ?_, ?_⟩
      · simp only [List.length_append, List.length_singleton]; omega
      · simpa [List.foldr_append] using h1
      · simpa [List.foldr_append] using h2

private lemma w421553 {σ R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (ℓ : List σ)
    (p : MvPolynomial σ R) :
    map φ (ℓ.foldr (fun i P => pderiv i P) p) = ℓ.foldr (fun i P => pderiv i P) (map φ p) := by
  induction ℓ with
  | nil => rfl
  | cons i ℓ ih => rw [List.foldr_cons, List.foldr_cons, ← ih, pderiv_map]

private lemma w851258 {ι R F : Type} [CommRing R] [CommRing F] [Algebra R F] [DecidableEq ι]
    {T : Finset ι} (P : MvPolynomial T R) (x : ι → F) (l : ι) :
    aeval x (pderiv l (rename Subtype.val P)) =
      if h : l ∈ T then aeval (fun t : T => x t) (pderiv ⟨l, h⟩ P) else 0 := by
  split_ifs with h
  · rw [show pderiv l (rename Subtype.val P) = rename Subtype.val (pderiv ⟨l, h⟩ P) from
      pderiv_rename Subtype.val_injective ⟨l, h⟩ P, aeval_rename]
    rfl
  · rw [pderiv_eq_zero_of_notMem_vars, map_zero]
    intro hvAux
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 (vars_rename _ _ hvAux)
    exact h t.2

end CutWt

open CutWt in
theorem evRange : CutWt := by
  intro ι R F _ _ _ _ _ _ T ρ x μ hρ hμ hx
  have hy : eval (fun t : T => x t) (map (algebraMap R F) μ) = 0 := by rwa [eval_map, ← aeval_def]
  obtain ⟨ℓ, j, hl, h1, h2⟩ := evalEqTotalDeg (fun t : T => x t) _ (map (algebraMap R F) μ) le_rfl hμ hy
  refine ⟨ℓ, j, ?_, ?_⟩
  · have : (map (algebraMap R F) μ).totalDegree ≤ μ.totalDegree := Finset.sup_mono (support_map_subset _ μ)
    omega
  have hP : aeval (fun t : T => x t) (ℓ.foldr (fun i P => pderiv i P) μ) = 0 := by
    rw [aeval_def, ← eval_map, w421553]
    exact h1
  have hdP : aeval (fun t : T => x t) (pderiv j (ℓ.foldr (fun i P => pderiv i P) μ)) ≠ 0 := by
    rw [aeval_def, ← eval_map, ← pderiv_map, w421553]
    exact h2
  obtain ⟨algMap148, algMap151⟩ := hρ
  constructor
  · intro i hi
    by_cases hij : i = j
    · rw [hij, Function.update_self, aeval_rename]
      exact hP
    · rw [Function.update_of_ne hij]
      exact algMap148 i fun h => hi (Finset.mem_erase.2 ⟨hij, h⟩)
  · intro v hvAux hsum
    have w361038 : v j = 0 := by
      have hj := hsum j (Finset.notMem_erase _ _)
      rw [Function.update_self, Finset.sum_eq_single (j : ι)] at hj
      · simp only [w851258, j.2, ↓reduceDIte] at hj
        exact (mul_eq_zero.1 hj).resolve_right hdP
      · intro l _ hl
        rw [w851258]
        split_ifs with hLogBound_42
        · rw [hvAux l (Finset.mem_erase.2 ⟨hl, hLogBound_42⟩), zero_mul]
        · rw [mul_zero]
      · exact fun h => absurd (Finset.mem_univ _) h
    have w674706 : ∀ l ∈ T, v l = 0 := fun l hl => by
      by_cases hlj : l = j
      · rw [hlj]
        exact w361038
      · exact hvAux l (Finset.mem_erase.2 ⟨hlj, hl⟩)
    refine algMap151 v w674706 fun i hi => ?_
    have hij : i ≠ j := fun h => hi (h ▸ j.2)
    have := hsum i fun h => hi (Finset.mem_of_mem_erase h)
    rwa [Function.update_of_ne hij] at this

end Arithmetic.V.w618655.v633830
end
end

/- P.M61978 -/
section
noncomputable section
namespace Arithmetic.V.w618655
open AbcStatement NumberField Height MvPolynomial Module Filter

private theorem w692499 {σ : Type} (H : MvPolynomial σ ℤ) :
    ∀ᶠ g in atTop, BddDegA g H := by
  filter_upwards [eventually_ge_atTop H.totalDegree,
    eventually_ge_atTop (∑ a ∈ H.support, (H.coeff a).natAbs)] with g h₁ h₂
  exact ⟨h₁, h₂.trans Nat.lt_two_pow_self.le⟩

private theorem w998951 (σ : Type) [Finite σ] (e : ℕ) :
    {H : MvPolynomial σ ℤ | BddDegA e H}.Finite := by
  classical
  let mon : (σ → Fin (e + 1)) → σ →₀ ℕ := fun v => Finsupp.equivFunOnFinite.symm fun i => v i
  have hmonAux : ∀ H : MvPolynomial σ ℤ, BddDegA e H → ∀ a ∈ H.support, ∃ v, mon v = a :=
    fun H hH a ha => ⟨fun i => ⟨a i, Nat.lt_succ_of_le
      ((Finsupp.le_degree i a).trans ((le_totalDegree ha).trans hH.1))⟩,
      Finsupp.ext fun i => by simp [mon]⟩
  have hcoeff : ∀ H : MvPolynomial σ ℤ, BddDegA e H → ∀ a, (H.coeff a).natAbs ≤ 2 ^ e :=
    fun H hH a => by
    by_cases ha : a ∈ H.support
    · exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) ha).trans hH.2
    · simp [notMem_support_iff.1 ha]
  refine Set.Finite.of_injOn (f := fun H v => H.coeff (mon v))
    (t := Set.univ.pi fun _ => Set.Icc (-(2 ^ e : ℤ)) (2 ^ e)) (fun H hH v _ => ?_)
    (fun H hH H' hHAux h => ?_) (Set.Finite.pi fun _ => Set.finite_Icc _ _)
  · have := hcoeff H hH (mon v)
    exact abs_le.1 (by rw [Int.abs_eq_natAbs]; exact_mod_cast this)
  · ext a
    by_cases ha : a ∈ H.support
    · obtain ⟨v, rfl⟩ := hmonAux H hH a ha
      exact congrFun h v
    by_cases ha' : a ∈ H'.support
    · obtain ⟨v, rfl⟩ := hmonAux H' hHAux a ha'
      exact congrFun h v
    rw [notMem_support_iff.1 ha, notMem_support_iff.1 ha']

private theorem aevalDistinct_4 {K ι : Type} [Field K] [CharZero K] {x : ι → K}
    (hx : IntermediateField.adjoin ℚ (Set.range x) = ⊤) (y : K) :
    ∃ a b : MvPolynomial ι ℤ, aeval x b ≠ 0 ∧ aeval x b * y = aeval x a := by
  have hle : IntermediateField.adjoin ℚ (Set.range x) ≤
      (Subfield.closure (Set.range x)).toIntermediateField
        fun q => by rw [eq_ratCast]; exact SubfieldClass.ratCast_mem _ q :=
    IntermediateField.adjoin_le_iff.2 Subfield.subset_closure
  obtain ⟨r, hr, s, hs, rfl⟩ :=
    Subfield.mem_closure_iff.1 (hle (hx ▸ IntermediateField.mem_top (x := y)))
  have aevalEqEvalEval : ∀ w ∈ Subring.closure (Set.range x), ∃ a : MvPolynomial ι ℤ, aeval x a = w :=
    fun w hw => by
    have : w ∈ Algebra.adjoin ℤ (Set.range x) := by rw [Algebra.adjoin_int]; exact hw
    rwa [Algebra.adjoin_range_eq_range_aeval] at this
  obtain ⟨a, rfl⟩ := aevalEqEvalEval r hr
  obtain ⟨b, rfl⟩ := aevalEqEvalEval s hs
  by_cases hb : aeval x b = 0
  · exact ⟨0, 1, by simp, by simp [hb]⟩
  · exact ⟨a, b, hb, mul_div_cancel₀ _ hb⟩

private theorem w387302 {K ι : Type} [Field K] [CharZero K] {x : ι → K}
    (hx : IntermediateField.adjoin ℚ (Set.range x) = ⊤) {N : ℕ} (f : Fin N → K) :
    ∃ (b : MvPolynomial ι ℤ) (p : Fin N → MvPolynomial ι ℤ), aeval x b ≠ 0 ∧
      ∀ i, aeval x b * f i = aeval x (p i) := by
  classical
  choose a b hb hab using fun i => aevalDistinct_4 hx (f i)
  refine ⟨∏ i, b i, fun i => a i * ∏ j ∈ Finset.univ.erase i, b j, ?_, fun i => ?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun i _ => hb i
  · rw [map_prod, map_mul, map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← hab i]
    ring

private theorem w909998 {K ι : Type} [Field K] [CharZero K]
    (D : Derivation ℚ K K) {z : ι → K} (hz : ∀ i, D (z i) = 0) {y : K}
    (hy : IsAlgebraic (IntermediateField.adjoin ℚ (Set.range z)) y) : D y = 0 := by
  set L := IntermediateField.adjoin ℚ (Set.range z)
  have hL : ∀ c : L, D (c : K) = 0 := fun ⟨c, hc⟩ => by
    induction hc using IntermediateField.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact hz i
    | algebraMap q => exact D.map_algebraMap q
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | inv x _ hx => rw [Derivation.leibniz_inv, hx, smul_zero]
    | mul x y _ _ hx hy => rw [Derivation.leibniz, hx, hy, smul_zero, smul_zero, add_zero]
  have key : ∀ p : Polynomial L,
      D (Polynomial.aeval y p) = Polynomial.aeval y (Polynomial.derivative p) * D y := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, hp, hq, Polynomial.derivative_add, map_add, add_mul]
    | monomial n c =>
      rw [Polynomial.aeval_monomial, Derivation.leibniz, Derivation.leibniz_pow,
        IntermediateField.algebraMap_apply, hL c, Polynomial.derivative_monomial,
        Polynomial.aeval_monomial]
      simp only [smul_eq_mul, mul_zero, add_zero, map_mul, map_natCast,
        IntermediateField.algebraMap_apply]
      ring
  have h := key (minpoly L y)
  rw [minpoly.aeval, map_zero] at h
  exact (mul_eq_zero.1 h.symm).resolve_left
    ((minpoly.irreducible hy.isIntegral).separable.aeval_derivative_ne_zero (minpoly.aeval L y))

private theorem w131308 {K ι : Type} [Field K] [CharZero K] {z : ι → K} {y : K}
    (hy : IsAlgebraic (Algebra.adjoin ℚ (Set.range z)) y) :
    ∃ H : MvPolynomial (Option ι) ℤ, H ≠ 0 ∧ aeval (fun o : Option ι => o.elim y z) H = 0 := by
  have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  by_contra hNeA
  have hZImpl : AlgebraicIndependent ℤ fun o : Option ι => o.elim y z :=
    algebraicIndependent_iff.2 fun H hH => by_contra fun h0 => hNeA ⟨H, h0, hH⟩
  exact (AlgebraicIndependent.option_iff.1 (hZImpl.extendScalars ℚ)).2 hy

private theorem w965116 {K ι : Type} [Field K] [CharZero K] {x : ι → K}
    (hx : IntermediateField.adjoin ℚ (Set.range x) = ⊤) :
    Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range x)) K := by
  refine ⟨fun y => ?_⟩
  obtain ⟨r, hr, s, hs, rfl⟩ :=
    IntermediateField.mem_adjoin_iff_div.1 (hx ▸ IntermediateField.mem_top (x := y))
  by_cases hs0 : s = 0
  · rw [hs0, div_zero]
    exact isAlgebraic_zero
  refine ⟨Polynomial.C ⟨s, hs⟩ * Polynomial.X - Polynomial.C ⟨r, hr⟩, fun h => hs0 ?_, ?_⟩
  · have := congrArg (fun P => P.coeff 1) h
    simpa using congrArg Subtype.val this
  · simp [mul_div_cancel₀ _ hs0]

private theorem w657225 (P : Pair) :
    ∃ T : Fin P.n → Fin (P.M + 1), AlgebraicIndependent ℚ (P.x ∘ T) ∧
      ∀ y : P.K, IsAlgebraic (Algebra.adjoin ℚ (Set.range (P.x ∘ T))) y := by
  classical
  have := w965116 P.w501751
  obtain ⟨t, htsAux, hT⟩ := exists_isTranscendenceBasis_subset (R := ℚ) (Set.range P.x)
  have : Finite t := ((Set.finite_range P.x).subset htsAux).to_subtype
  have := Fintype.ofFinite t
  have hcard : Nat.card t = P.n := by
    refine le_antisymm (not_lt.1 fun h => ?_) ?_
    · let emb : Fin (P.n + 1) → t := fun i => (Finite.equivFin t).symm (Fin.castLE h i)
      have hembAux : Function.Injective emb := fun i j hij =>
        Fin.castLE_injective h ((Finite.equivFin t).symm.injective hij)
      exact w159965.w084953 P.evalEqPoly _ (hT.1.comp emb hembAux)
    · let ev : Derivation ℚ P.K P.K →ₗ[P.K] t → P.K :=
        { toFun := fun D u => D u, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      have hinj : Function.Injective ev := by
        rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
        intro D hD
        ext y
        exact w909998 D (fun u => congrFun hD u)
          (hT.isAlgebraic_field.isAlgebraic y)
      have := Module.Finite.of_basis P.evalEqPoly
      have := LinearMap.finrank_le_finrank_of_injective hinj
      rwa [Module.finrank_eq_card_basis P.evalEqPoly, Fintype.card_fin, Module.finrank_fintype_fun_eq_card,
        ← Nat.card_eq_fintype_card] at this
  choose idx hidx using fun u : t => htsAux u.2
  let e := (Finite.equivFinOfCardEq hcard).symm
  have hxTAux : P.x ∘ (idx ∘ e) = Subtype.val ∘ e := funext fun i => hidx (e i)
  refine ⟨idx ∘ e, ?_, fun y => ?_⟩
  · rw [hxTAux]
    exact hT.1.comp e e.injective
  · rw [hxTAux, e.surjective.range_comp]
    exact hT.isAlgebraic.isAlgebraic y

theorem w099913 : w826507 := by
  intro e coeffEqSupp hV P m k N f hf ε hε
  classical
  obtain ⟨T, hind, halg⟩ := w657225 P
  let 𝒞 := (MatrixLinearIndependentCondition.w770600 P m k N f hf).some
  obtain ⟨b, p, hb, hp⟩ := w387302 P.w501751 f
  have hquot : ∀ w : P.K, ∀ᶠ g in atTop, w913216 g P.x w := fun w => by
    obtain ⟨a, a', ha', ha⟩ := aevalDistinct_4 P.w501751 w
    exact ((w692499 a).and (w692499 a')).mono
      fun g h => ⟨a, a', h.1, h.2, ha', ha⟩
  have hrel : ∀ l, ∀ᶠ g in atTop, w854558 g (P.x ∘ T) (P.x l) := fun l => by
    obtain ⟨H, hH0, hH⟩ := w131308 (halg (P.x l))
    exact (w692499 H).mono fun g h => ⟨H, hH0, h, hH⟩
  have hε' : ∀ᶠ g : ℕ in atTop, 1 / (g + 1 : ℝ) ≤ ε :=
    (eventually_ge_atTop ⌈ε⁻¹⌉₊).mono fun g hg => by
      rw [one_div]
      refine inv_le_of_inv_le₀ hε ?_
      have : (⌈ε⁻¹⌉₊ : ℝ) ≤ g := by exact_mod_cast hg
      linarith [Nat.le_ceil ε⁻¹]
  obtain ⟨g, ⟨⟨hM, hrel, w676923⟩, hC, hsr, hc, hu⟩, hpg, w475632⟩ : ∃ g, ((P.M + P.r ≤ g ∧
      (∀ l, w854558 g (P.x ∘ T) (P.x l)) ∧ ∀ j, BddDegA g (P.g j)) ∧
      (m + k + N + 𝒞.msLeVolume + 𝒞.algMapIff + 𝒞.den ≤ g ∧
        (∀ t, BddDegA g (𝒞.s t) ∧ BddDegA g (𝒞.r t)) ∧ (∀ t i a, BddDegA g (𝒞.c t i a)) ∧
        ∀ t a l i, w913216 g P.x (𝒞.u t a l i))) ∧
      (∀ i, BddDegA g (p i)) ∧ 1 / (g + 1 : ℝ) ≤ ε :=
    ((((eventually_ge_atTop _).and ((eventually_all.2 hrel).and
      (eventually_all.2 fun j => w692499 (P.g j)))).and ((eventually_ge_atTop _).and
      ((eventually_all.2 fun t => (w692499 _).and (w692499 _)).and
      ((eventually_all.2 fun t => eventually_all.2 fun i => eventually_all.2 fun a =>
        w692499 _).and
      (eventually_all.2 fun t => eventually_all.2 fun a => eventually_all.2 fun l =>
        eventually_all.2 fun i => hquot _))))).and
      ((eventually_all.2 fun i => w692499 (p i)).and hε')).exists
  have hS := w998951 (Fin P.n) (e g)
  let gen : Set P.K := Set.range P.x ∪ Set.range f ∪
    insert (aeval P.x b)⁻¹ ((fun H => (aeval P.x (rename T H))⁻¹) '' {H | BddDegA (e g) H})
  have hgen : gen.Finite :=
    ((Set.finite_range _).union (Set.finite_range _)).union ((hS.image _).insert _)
  let U : P.w743066 f := ⟨Algebra.adjoin ℚ gen, ⟨hgen.toFinset, by rw [hgen.coe_toFinset]⟩,
    fun i => Algebra.subset_adjoin (by simp [gen]), fun i => Algebra.subset_adjoin (by simp [gen])⟩
  refine ⟨U, fun d => ⟨coeffEqSupp g d, fun F _ _ hd φ => ?_⟩⟩
  subst hd
  let z : Fin (P.M + 1) → U.A := fun i => ⟨P.x i, U.w548865 i⟩
  let y : Fin (P.M + 1) → F := fun i => φ (z i)
  have hvalAux : ∀ Q : MvPolynomial (Fin (P.M + 1)) ℤ, ((aeval z Q : U.A) : P.K) = aeval P.x Q :=
    fun Q => comp_aeval_apply (f := z) (U.A.val.restrictScalars ℤ) Q
  have hφ : ∀ Q : MvPolynomial (Fin (P.M + 1)) ℤ, φ (aeval z Q) = aeval y Q :=
    fun Q => comp_aeval_apply (f := z) (φ.restrictScalars ℤ) Q
  have hunit : ∀ Q : MvPolynomial (Fin (P.M + 1)) ℤ, (aeval P.x Q)⁻¹ ∈ U.A →
      aeval P.x Q ≠ 0 → aeval y Q ≠ 0 := fun Q hmem hNeA h => by
    have h1 : (⟨_, hmem⟩ : U.A) * aeval z Q = 1 :=
      Subtype.ext (by simp [hvalAux, inv_mul_cancel₀ hNeA])
    have h2 := congrArg φ h1
    rw [map_mul, hφ, h, mul_zero, map_one] at h2
    exact zero_ne_one h2
  have hspec : w440010 P.x y := fun Q hQ => by
    rw [← hφ, show aeval z Q = 0 from Subtype.ext (by rw [hvalAux, hQ]; rfl), map_zero]
  rcases hV g P T m k N f 𝒞 p (aeval P.x b) ⟨hM, hind, hrel, w676923⟩ ⟨hC, hsr, hc, hu⟩ hpg hp F y
    hspec with ⟨H, hH0, w783283, hH⟩ | hineq
  · refine absurd (by rwa [aeval_rename]) (hunit (rename T H) (Algebra.subset_adjoin ?_) ?_)
    · exact Or.inr (Or.inr ⟨H, w783283, rfl⟩)
    · rw [aeval_rename]
      have hZImpl := hind.restrictScalars (algebraMap ℤ ℚ).injective_int
      exact fun h => hH0 (hZImpl.eq_zero_of_aeval_eq_zero H h)
  · have hb' : aeval y b ≠ 0 := hunit b (Algebra.subset_adjoin (Or.inr (Or.inl rfl))) hb
    have hfunAux : (fun i => aeval y (p i)) = aeval y b • fun i => φ ⟨f i, U.w339672 i⟩ :=
      funext fun i => by
        rw [Pi.smul_apply, smul_eq_mul, ← hφ, ← hφ, ← map_mul]
        congr 1
        exact Subtype.ext (by rw [hvalAux, MulMemClass.coe_mul, hvalAux, hp])
    rw [hfunAux, logHeight_smul_eq_logHeight _ hb'] at hineq
    have h0 : 0 ≤ logHeight y / finrank ℚ F :=
      div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
    refine hineq.trans ?_
    gcongr

end Arithmetic.V.w618655
end
end

/- P.M45003 -/
section
noncomputable section
namespace Arithmetic.V.w618655.Field
open MvPolynomial

namespace w975875

theorem w524220 {ι τ : Type} (s : Finset τ) (b : τ → MvPolynomial ι ℤ) (e : ℕ)
    (hb : ∀ t ∈ s, BddDegA e (b t)) : BddDegA (s.card * e) (∏ t ∈ s, b t) := by
  refine ⟨(totalDegree_finsetProd s b).trans ?_, ?_⟩
  · have h := Finset.sum_le_card_nsmul s (fun t => (b t).totalDegree) e fun t ht => (hb t ht).1
    simpa using h
  · have h₁ := Arithmetic.submoduleMatrix.w930355.w192587 s b
    have h₂ : ∏ t ∈ s, Arithmetic.submoduleMatrix.w930355.w526300 (b t) ≤ ∏ _t ∈ s, 2 ^ e :=
      Finset.prod_le_prod fun t ht => (hb t ht).2
    rw [Finset.prod_const, ← pow_mul, mul_comm e] at h₂
    exact h₁.trans h₂

theorem w586498 {ι : Type} {e e' : ℕ} {P : MvPolynomial ι ℤ} (h : e ≤ e') (hP : BddDegA e P) :
    BddDegA e' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem w016201 {G : ℕ → ℕ} (hG : ValH G) (n b : ℕ) : b ≤ G^[n] b := by
  induction n generalizing b with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    refine le_trans ?_ (ih (G b))
    calc b ≤ b + 2 := Nat.le_add_right b 2
      _ ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
      _ ≤ G b := hG.2 b

theorem w597477 {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) : g * G g ≤ G' g := by
  have hg : g ≤ G g := w016201 hL.1 1 g
  have h₂ : g * G g ≤ G^[2] g := by
    calc g * G g ≤ G g * G g := Nat.mul_le_mul_right _ hg
      _ ≤ (G g + 2) ^ (G g + 2) := by
        rw [← pow_two]
        exact (Nat.pow_le_pow_left (Nat.le_add_right _ 2) 2).trans
          (Nat.pow_le_pow_right (by omega) (Nat.le_add_left 2 _))
      _ ≤ G (G g) := hL.1.2 _
      _ = G^[2] g := rfl
  calc g * G g ≤ G^[2] g := h₂
    _ ≤ G^[97] (G^[2] g) := w016201 hL.1 97 _
    _ = G^[99] g := (Function.iterate_add_apply G 97 2 g).symm
    _ ≤ G' g := hL.2 g

theorem mvPId10 {K F ι : Type} [Field K] [Field F] (w : ι → K) (w' : ι → F) (hw : w440010 w w') :
    ∃ z : PtA K F, (∀ (x : K) (a b : MvPolynomial ι ℤ), aeval w' b ≠ 0 → aeval w b * x = aeval w a → x ∈ z.A) ∧
      ∀ l, w l ∈ z.A ∧ z.val (w l) = w' l := by
  let M₀ : Submonoid (MvPolynomial ι ℤ) :=
    { carrier := {p | aeval w' p ≠ 0}
      mul_mem' := fun {p q} hp hq => by
        simp only [Set.mem_ofPred_eq, map_mul] at hp hq ⊢
        exact mul_ne_zero hp hq
      one_mem' := by simp }
  have w140021 : ∀ s : M₀, aeval w' (s : MvPolynomial ι ℤ) ≠ 0 := fun s => s.2
  let ψ : Localization M₀ →+* K := IsLocalization.lift (M := M₀) (S := Localization M₀)
    (g := (aeval w).toRingHom) fun s => Ne.isUnit fun h => w140021 s (hw _ h)
  let ψ' : Localization M₀ →+* F := IsLocalization.lift (M := M₀) (S := Localization M₀)
    (g := (aeval w').toRingHom) fun s => Ne.isUnit (w140021 s)
  have hψ : ∀ p, ψ (algebraMap (MvPolynomial ι ℤ) (Localization M₀) p) = aeval w p :=
    fun p => IsLocalization.lift_eq _ _
  have hψ' : ∀ p, ψ' (algebraMap (MvPolynomial ι ℤ) (Localization M₀) p) = aeval w' p :=
    fun p => IsLocalization.lift_eq _ _
  have hkerAux : ∀ x ∈ RingHom.ker ψ, ψ' x = 0 := by
    intro x hx
    rw [RingHom.mem_ker] at hx
    obtain ⟨⟨p, s⟩, e⟩ := IsLocalization.surj M₀ x
    dsimp only at e
    have e₁ := congrArg ψ e
    have e₂ := congrArg ψ' e
    rw [map_mul, hψ, hψ, hx, zero_mul] at e₁
    rw [map_mul, hψ', hψ', hw p e₁.symm] at e₂
    exact (mul_eq_zero.mp e₂).resolve_right (w140021 s)
  let φ : ψ.range →+* F :=
    (Ideal.Quotient.lift (RingHom.ker ψ) ψ' hkerAux).comp (RingHom.quotientKerEquivRange ψ).symm.toRingHom
  have hvalAux : ∀ x, (PtA.mk ψ.range φ).val (ψ x) = ψ' x := by
    intro x
    unfold PtA.val
    split_ifs with hm
    · have e : (RingHom.quotientKerEquivRange ψ).symm ⟨ψ x, hm⟩ = Ideal.Quotient.mk (RingHom.ker ψ) x := by
        rw [RingEquiv.symm_apply_eq]
        exact Subtype.ext rfl
      simp only [φ, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, e,
        Ideal.Quotient.lift_mk]
    · exact absurd (RingHom.mem_range_self ψ x) hm
  refine ⟨PtA.mk ψ.range φ, ?_, fun l => ⟨?_, ?_⟩⟩
  · intro x a b hb hab
    have hbw : aeval w b ≠ 0 := fun h => hb (hw b h)
    show x ∈ ψ.range
    have e := congrArg ψ (IsLocalization.mk'_spec (Localization M₀) a (⟨b, hb⟩ : M₀))
    rw [map_mul, hψ, hψ] at e
    refine RingHom.mem_range.mpr ⟨_, mul_right_cancel₀ hbw (e.trans ?_)⟩
    rw [← hab, mul_comm]
  · show w l ∈ ψ.range
    exact RingHom.mem_range.mpr ⟨algebraMap (MvPolynomial ι ℤ) (Localization M₀) (X l), by rw [hψ, aeval_X]⟩
  · have e := hvalAux (algebraMap (MvPolynomial ι ℤ) (Localization M₀) (X l))
    rwa [hψ, hψ', aeval_X, aeval_X] at e

end w975875

open w975875 in
theorem w164784 : w975875 := by
  intro G G' hL hS E g ι _ w 𝒢 hw hgen h𝒢
  have hq : ∀ f : 𝒢, ∃ a b : MvPolynomial ι ℤ, BddDegA (G g) a ∧ BddDegA (G g) b ∧ aeval w b ≠ 0 ∧
      aeval w b * (f : E.K) = aeval w a := fun f =>
    hS.2.2.2.2.1 E g ι w f hw (h𝒢.2 f f.2) (by rw [hgen]; exact IntermediateField.mem_top)
  choose a b hab using hq
  refine ⟨∏ f, b f, ?_, ?_, ?_⟩
  · refine w586498 ?_ (w524220 Finset.univ b (G g) fun f _ => (hab f).2.1)
    rw [Finset.card_univ, Fintype.card_coe]
    exact (Nat.mul_le_mul_right _ h𝒢.1).trans (w597477 hL g)
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun f _ => (hab f).2.2.1
  · intro F _ w' hspImpl hh
    rw [map_prod, Finset.prod_ne_zero_iff] at hh
    obtain ⟨z, hz, hl⟩ := mvPId10 w w' hspImpl
    exact ⟨z, fun f hf => hz f (a ⟨f, hf⟩) (b ⟨f, hf⟩) (hh _ (Finset.mem_univ _)) (hab ⟨f, hf⟩).2.2.2, hl⟩

end Arithmetic.V.w618655.Field
end
end

/- P.M41676 -/
section
noncomputable section
namespace Arithmetic.V.w618655.Field
open MvPolynomial
open Fintype (card)

namespace w701165

theorem w586498 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : BddDegA g P) :
    BddDegA g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem w968506 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : w854558 g y x) : w854558 g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, w586498 h hb, hz⟩

theorem w499395 {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) : G (g + 1) ≤ G' g := by
  obtain ⟨⟨hmono, hbig⟩, hle⟩ := hG
  have w547274 : ∀ b, b + 1 ≤ G b := fun b =>
    ((Nat.le_succ (b + 1)).trans (Nat.le_self_pow (by omega) (b + 2))).trans (hbig b)
  have hidAux : id ≤ G := fun b => (Nat.le_succ b).trans (w547274 b)
  calc G (g + 1) ≤ G (G g) := hmono (w547274 g)
    _ = G^[2] g := rfl
    _ ≤ G^[97] (G^[2] g) := by exact Function.id_le_iterate_of_id_le hidAux 97 (G^[2] g)
    _ = G^[99] g := by rw [← Function.iterate_add_apply]
    _ ≤ G' g := hle g

theorem w936188 {K σ : Type} [Field K] [CharZero K] [Fintype σ] (D : Derivation ℚ K K) (x : σ → K)
    (P : MvPolynomial σ ℤ) : D (aeval x P) = ∑ j, aeval x (pderiv j P) * D (x j) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have : D (a : K) = 0 := by
      rw [show (a : K) = algebraMap ℚ K (a : ℚ) by simp]
      exact D.map_algebraMap _
    simp [this]
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    classical
    have aux : ∑ j, aeval x (pderiv j (X i : MvPolynomial σ ℤ)) * D (x j) = D (x i) := by
      simp [pderiv_X, Pi.single_apply]
    have hsum : ∑ j, aeval x (pderiv j (p * X i)) * D (x j) = x i * ∑ j, aeval x (pderiv j p) * D (x j) +
        aeval x p * ∑ j, aeval x (pderiv j (X i : MvPolynomial σ ℤ)) * D (x j) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Derivation.leibniz]
      simp only [smul_eq_mul, map_add, map_mul, aeval_X]
      ring
    rw [hsum, aux, ← hp, map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring

theorem w110889 {K : Type} [Field K] [CharZero K] {s : ℕ} (D : Fin s → Derivation ℚ K K)
    {u : Fin s → K} (hu : w693344 D u ≠ 0) (i : Fin s) : u i ≠ 0 := fun h0 =>
  hu (Matrix.det_eq_zero_of_column_eq_zero i fun a => by simp [h0])

end w701165

open w701165 in
theorem w223224 : w701165 := by
  intro G G' hG hL g X τ γ ι _ _ _ y c w hS η η' i₀ htLeRk hη existsCongr heq
  let E : w198150 := ⟨X.K, τ, y, hS.indep⟩
  set z : Option (Fin X.s) → X.K := fun o => o.elim (η' i₀) η with hz
  have hcard := hS.card_le
  have hc : E.FamA (g + 1) c :=
    ⟨by change card τ ≤ g + 1; omega, by omega, fun j => w968506 (Nat.le_succ g) (hS.size.1 j)⟩
  have w191572 : E.FamA (g + 1) z := by
    refine ⟨by change card τ ≤ g + 1; omega, by simp; omega, fun o => ?_⟩
    cases o with
    | none => exact w968506 (Nat.le_succ g) (htLeRk i₀).2
    | some i => exact w968506 (Nat.le_succ g) (htLeRk i).1
  have hDepPos_3 : ¬ AlgebraicIndependent X.κ z := by
    intro hind
    have h1 := hind.lift_cardinalMk_le_trdeg
    have h2 := X.basis.lift_cardinalMk_eq_trdeg
    simp only [Cardinal.lift_id, Cardinal.mk_fintype, Fintype.card_option, Fintype.card_fin] at h1 h2
    rw [← h2] at h1
    norm_cast at h1
    omega
  rw [hS.base] at hDepPos_3
  obtain ⟨P, hPb, hP0, j, hj⟩ := hL.2.2.2.1 E (g + 1) γ (Option (Fin X.s)) c z hc w191572 hDepPos_3
  have htRank : ∀ Q, w021680 c z Q = aeval (Sum.elim c z) Q := fun Q => by
    simp [w021680, aeval_eq_eval₂Hom, algebraMap_int_eq]
  have hc0 : ∀ a k, X.D a (c k) = 0 := fun a k =>
    X.vertical a (c k) (hS.base ▸ IntermediateField.subset_adjoin ℚ _ ⟨k, rfl⟩)
  have chain : ∀ a, ∑ k, aeval (Sum.elim c z) (pderiv (.inr k) P) * X.D a (z k) = 0 := fun a => by
    have := w936188 (X.D a) (Sum.elim c z) P
    rw [hP0, map_zero, Fintype.sum_sum_type] at this
    simpa [hc0] using this.symm
  obtain ⟨hidAux, hzeroA⟩ := w972680.w887317 X.D η η' i₀ hη existsCongr heq _ chain
  have hnone : aeval (Sum.elim c z) (pderiv (.inr none) P) ≠ 0 := fun h0 => hj (hzeroA h0 j)
  have hsome : aeval (Sum.elim c z) (pderiv (.inr (some i₀)) P) ≠ 0 := by
    intro h0
    rw [h0, mul_zero, neg_zero] at hidAux
    exact hnone ((mul_eq_zero.mp hidAux).resolve_left (mul_ne_zero existsCongr (w110889 X.D existsCongr i₀)))
  refine ⟨P, w586498 (w499395 hG g) hPb, ?_, ?_, ?_, ?_⟩
  · rw [htRank]; exact hP0
  · rw [htRank]; exact hnone
  · rw [htRank]; exact hsome
  · rw [htRank, htRank]; exact hidAux


end Arithmetic.V.w618655.Field
end
end

/- P.M55359 -/
section

end

/- P.M12021 -/
section

end

/- P.M78062 -/
section

end

/- P.M10165 -/
section

end

/- P.M40754 -/
section
noncomputable section
namespace Arithmetic.V.w618655.w798481
open w313156 Arithmetic.V.valAuxL

private theorem w499395 {G G' : ℕ → ℕ} (hG : Lift G G') (b : ℕ) : G b ≤ G' b := by
  have hidAux : id ≤ G := fun c =>
    (Nat.lt_pow_self (by omega : 1 < c + 2)).le.trans (hG.1.2 c) |>.trans' (by simp)
  calc G b ≤ G^[98] (G b) := Function.id_le_iterate_of_id_le hidAux 98 (G b)
    _ = G^[99] b := (Function.iterate_succ_apply G 98 b).symm
    _ ≤ G' b := hG.2 b

theorem w785298 : w787850 := by
  intro comapBdL G G' hG hN n σ ν B _ _ _ _ _ _ β ρ hcard finsuppSingle_53 F _ _ x v h0 hdetAux hSpanGtWithLp htan
  let S : JetSystem :=
    { σ := σ, ν := ν, B := B, β := β, ρ := ρ, homogeneous := fun i => (finsuppSingle_53 i).1 }
  have hS : S.NumRk5 (1 / (n + 1)) (G n) fun d => (G (n + d) : ℝ) :=
    comapBdL S _ _ _ (by positivity) ((Nat.one_le_pow _ _ (by omega)).trans (hG.1.2 n))
      (fun _ => by positivity) fun lead hlead => hN S lead n hlead hcard finsuppSingle_53
  exact hS.mono (C' := fun d => (G' (n + d) : ℝ)) (w499395 hG n)
    (fun d => by exact_mod_cast w499395 hG (n + d)) F x v ⟨h0, hdetAux, hSpanGtWithLp, htan⟩

end Arithmetic.V.w618655.w798481
end
end
