import Mathlib
import Conjectures.BenGreen.U4Separated.MeanRank

namespace BenGreenU4SeparatedMain

noncomputable section

open Finset BigOperators BenGreenU4SeparatedAux
open scoped Matrix

/-! ### Part 5: Character sums, degree-2 polynomial decomposition, and Gauss sums -/

section FourierAndPoly

variable {p : ℕ} [Fact p.Prime]

private lemma stdAddChar_norm (a : ZMod p) : ‖(ZMod.stdAddChar a : ℂ)‖ = 1 := by
  simp [ZMod.stdAddChar_apply]

private lemma stdAddChar_star (a : ZMod p) :
    star (ZMod.stdAddChar a : ℂ) = (ZMod.stdAddChar (-a) : ℂ) := by
  have h1 : (ZMod.stdAddChar a : ℂ)⁻¹ = star (ZMod.stdAddChar a : ℂ) :=
    Complex.inv_eq_conj (stdAddChar_norm a)
  rw [← h1, AddChar.map_neg_eq_inv]

private lemma sum_stdAddChar_dotVec {m : ℕ} (v : Vec (ZMod p) m) :
    (∑ x : Vec (ZMod p) m, (ZMod.stdAddChar (dotVec x v) : ℂ)) =
      if v = 0 then ((p : ℂ) ^ m) else 0 := by
  classical
  split_ifs with hv
  · subst hv
    simp [dotVec, AddChar.map_zero_eq_one, ZMod.card]
  · obtain ⟨k, hk⟩ := Function.ne_iff.mp hv
    let u : Vec (ZMod p) m := Pi.single k 1
    have hu : (ZMod.stdAddChar (dotVec u v) : ℂ) ≠ 1 := by
      rw [← (ZMod.stdAddChar (N := p)).map_zero_eq_one]
      apply ZMod.injective_stdAddChar.ne
      simpa [dotVec, u, Pi.single_apply] using hk
    have hshift :
        (∑ x : Vec (ZMod p) m, (ZMod.stdAddChar (dotVec x v) : ℂ)) =
          (ZMod.stdAddChar (dotVec u v) : ℂ) *
            (∑ x : Vec (ZMod p) m, (ZMod.stdAddChar (dotVec x v) : ℂ)) := by
      rw [Finset.mul_sum]
      refine Eq.trans (Fintype.sum_equiv (Equiv.addLeft u) _ _ (fun _ => rfl)).symm ?_
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [dotVec_add_left, AddChar.map_add_eq_mul]
    have hmul : ((ZMod.stdAddChar (dotVec u v) : ℂ) - 1) *
        (∑ x : Vec (ZMod p) m, (ZMod.stdAddChar (dotVec x v) : ℂ)) = 0 := by
      linear_combination -hshift
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hu)

open Classical in
private lemma sum_stdAddChar_submodule {m : ℕ} (W : Submodule (ZMod p) (Vec (ZMod p) m))
    (v : Vec (ZMod p) m) :
    (∑ w : ↥W, (ZMod.stdAddChar (dotVec w.1 v) : ℂ)) =
      if v ∈ orth W then (Fintype.card ↥W : ℂ) else 0 := by
  classical
  split_ifs with hv
  · have h1 : ∀ w : ↥W, (ZMod.stdAddChar (dotVec w.1 v) : ℂ) = 1 := fun w => by
      have : dotVec w.1 v = 0 := hv w.1 w.2
      rw [this, AddChar.map_zero_eq_one]
    simp [h1]
  · have hex : ∃ w0 : ↥W, dotVec w0.1 v ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hv (fun w hw => hall ⟨w, hw⟩)
    obtain ⟨w0, hw0⟩ := hex
    have hu : (ZMod.stdAddChar (dotVec w0.1 v) : ℂ) ≠ 1 := by
      rw [← (ZMod.stdAddChar (N := p)).map_zero_eq_one]
      exact ZMod.injective_stdAddChar.ne hw0
    have hshift :
        (∑ w : ↥W, (ZMod.stdAddChar (dotVec w.1 v) : ℂ)) =
          (ZMod.stdAddChar (dotVec w0.1 v) : ℂ) *
            (∑ w : ↥W, (ZMod.stdAddChar (dotVec w.1 v) : ℂ)) := by
      rw [Finset.mul_sum]
      refine Eq.trans (Fintype.sum_equiv (Equiv.addLeft w0) _ _ (fun _ => rfl)).symm ?_
      refine Finset.sum_congr rfl fun w _ => ?_
      simp [dotVec_add_left, AddChar.map_add_eq_mul]
    have hmul : ((ZMod.stdAddChar (dotVec w0.1 v) : ℂ) - 1) *
        (∑ w : ↥W, (ZMod.stdAddChar (dotVec w.1 v) : ℂ)) = 0 := by
      linear_combination -hshift
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hu)

open Classical in
private lemma card_submodule_eq_pow_finrank {m : ℕ}
    (W : Submodule (ZMod p) (Vec (ZMod p) m)) :
    Fintype.card ↥W = p ^ Module.finrank (ZMod p) ↥W := by
  classical
  let b := Module.finBasis (ZMod p) ↥W
  rw [Fintype.card_congr b.equivFun.toEquiv, Fintype.card_fun, ZMod.card, Fintype.card_fin]

open Classical in
private lemma gauss_sum_norm (hp : 5 ≤ p) {m : ℕ}
    (T2 : Vec (ZMod p) m →ₗ[ZMod p] Vec (ZMod p) m)
    (hsym : ∀ u v, dotVec u (T2 v) = dotVec v (T2 u)) (v : Vec (ZMod p) m) :
    ‖((p : ℂ) ^ m)⁻¹ * ∑ y : Vec (ZMod p) m,
        (ZMod.stdAddChar (dotVec y v - dotVec y (T2 y)) : ℂ)‖ =
      if v ∈ LinearMap.range T2 then
        Real.sqrt (((p : ℝ) ^ Module.finrank (ZMod p) ↥(LinearMap.range T2))⁻¹)
      else 0 := by
  classical
  let S : ℂ := ∑ y : Vec (ZMod p) m, (ZMod.stdAddChar (dotVec y v - dotVec y (T2 y)) : ℂ)
  let A : Mat (ZMod p) m := LinearMap.toMatrix' T2
  have hAT2 : A.mulVecLin = T2 := by
    apply LinearMap.ext; intro x; ext r
    change (Matrix.toLin' (LinearMap.toMatrix' T2)) x r = T2 x r
    rw [Matrix.toLin'_toMatrix']
  have hAsym : Aᵀ = A := by
    ext r c
    have h1 : ∀ a b : Fin m, A a b = dotVec (Pi.single a 1) (T2 (Pi.single b 1)) := fun a b => by
      have hmul := congr_fun (LinearMap.congr_fun hAT2 (Pi.single b 1)) a
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hmul
      simp only [dotVec, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, hmul]
    rw [Matrix.transpose_apply, h1 c r, h1 r c, hsym]
  have horth_ker : orth (LinearMap.ker T2) = LinearMap.range T2 := by
    rw [← hAT2, ← range_transpose_eq_orth_ker A, hAsym]
  have hS_sq : S * star S =
      ((p : ℂ) ^ m) * (if v ∈ LinearMap.range T2 then (Fintype.card ↥(LinearMap.ker T2) : ℂ) else 0) := by
    have hmul : S * star S =
        ∑ z : Vec (ZMod p) m, ∑ y : Vec (ZMod p) m,
          (ZMod.stdAddChar (dotVec (y - z) v - dotVec y (T2 y) + dotVec z (T2 z)) : ℂ) := by
      dsimp only [S]
      rw [star_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => ?_
      rw [stdAddChar_star, ← AddChar.map_add_eq_mul]
      congr 1
      have hsub : dotVec (y - z) v = dotVec y v - dotVec z v := by
        rw [sub_eq_add_neg, dotVec_add_left]
        have : dotVec (-z) v = -dotVec z v := by
          simpa using dotVec_smul_left (-1 : ZMod p) z v
        rw [this, sub_eq_add_neg]
      rw [hsub]; ring
    rw [hmul]
    have hshift :
        (∑ z : Vec (ZMod p) m, ∑ y : Vec (ZMod p) m,
          (ZMod.stdAddChar (dotVec (y - z) v - dotVec y (T2 y) + dotVec z (T2 z)) : ℂ)) =
        ∑ w : Vec (ZMod p) m, (ZMod.stdAddChar (dotVec w v - dotVec w (T2 w)) : ℂ) *
          ∑ z : Vec (ZMod p) m, (ZMod.stdAddChar (dotVec z (-(2 : ZMod p) • T2 w)) : ℂ) := by
      trans ∑ z : Vec (ZMod p) m, ∑ w : Vec (ZMod p) m,
          (ZMod.stdAddChar (dotVec w v - dotVec w (T2 w)) : ℂ) *
          (ZMod.stdAddChar (dotVec z (-(2 : ZMod p) • T2 w)) : ℂ)
      · refine Finset.sum_congr rfl fun z _ => ?_
        refine Eq.trans (Fintype.sum_equiv (Equiv.addLeft z) _ _ (fun _ => rfl)).symm ?_
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [← AddChar.map_add_eq_mul]
        congr 1
        change dotVec (z + w - z) v - dotVec (z + w) (T2 (z + w)) + dotVec z (T2 z) =
          dotVec w v - dotVec w (T2 w) + dotVec z (-(2 : ZMod p) • T2 w)
        rw [add_sub_cancel_left, map_add, dotVec_add_left, dotVec_add_right, dotVec_add_right,
          hsym w z, dotVec_smul_right]
        ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ => by rw [← Finset.mul_sum]
    rw [hshift]
    have hinner : ∀ w : Vec (ZMod p) m,
        (∑ z : Vec (ZMod p) m, (ZMod.stdAddChar (dotVec z (-(2 : ZMod p) • T2 w)) : ℂ)) =
          if w ∈ LinearMap.ker T2 then ((p : ℂ) ^ m) else 0 := fun w => by
      rw [sum_stdAddChar_dotVec]
      congr 1
      simp only [LinearMap.mem_ker, smul_eq_zero, neg_eq_zero, two_ne_zero_zmod hp, false_or]
    simp_rw [hinner]
    have hfilt : (∑ w : Vec (ZMod p) m,
        (ZMod.stdAddChar (dotVec w v - dotVec w (T2 w)) : ℂ) *
          if w ∈ LinearMap.ker T2 then ((p : ℂ) ^ m) else 0) =
        ((p : ℂ) ^ m) * ∑ w : ↥(LinearMap.ker T2), (ZMod.stdAddChar (dotVec w.1 v) : ℂ) := by
      rw [Finset.mul_sum]
      trans ∑ w ∈ (Finset.univ : Finset (Vec (ZMod p) m)).filter (fun w => w ∈ LinearMap.ker T2),
          ((p : ℂ) ^ m) * (ZMod.stdAddChar (dotVec w v) : ℂ)
      · rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun w _ => ?_
        split_ifs with hw
        · have hzw : T2 w = 0 := hw
          rw [hzw, show dotVec w 0 = 0 by simp [dotVec], sub_zero, mul_comm]
        · ring
      · symm
        refine Finset.sum_nbij (fun w : ↥(LinearMap.ker T2) => w.1) ?_ ?_ ?_ ?_
        · intro w _; simp
        · intro w1 _ w2 _ h; exact Subtype.ext h
        · intro w hw
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hw
          exact ⟨⟨w, hw⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
        · intro w _; rfl
    rw [hfilt, sum_stdAddChar_submodule, horth_ker]
  -- Compute norm from norm^2
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.Prime.ne_zero Fact.out)
  have hnorm_sq : ‖((p : ℂ) ^ m)⁻¹ * S‖ ^ 2 =
      if v ∈ LinearMap.range T2 then
        ((p : ℝ) ^ Module.finrank (ZMod p) ↥(LinearMap.range T2))⁻¹
      else 0 := by
    have hre : ((((p : ℂ) ^ m)⁻¹ * S) * star (((p : ℂ) ^ m)⁻¹ * S)).re =
        ‖((p : ℂ) ^ m)⁻¹ * S‖ ^ 2 := by
      rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [← hre]
    have hstar_p : star (((p : ℂ) ^ m)⁻¹) = ((p : ℂ) ^ m)⁻¹ := by simp
    have hprod : (((p : ℂ) ^ m)⁻¹ * S) * star (((p : ℂ) ^ m)⁻¹ * S) =
        (((p : ℂ) ^ m)⁻¹ * ((p : ℂ) ^ m)⁻¹) * (S * star S) := by
      rw [star_mul, hstar_p]; ring
    rw [hprod, hS_sq]
    split_ifs with hv
    · rw [card_submodule_eq_pow_finrank]
      have hdim := LinearMap.finrank_range_add_finrank_ker T2
      rw [Module.finrank_fin_fun] at hdim
      have hpow : ((p : ℂ) ^ m) =
          ((p : ℂ) ^ Module.finrank (ZMod p) ↥(LinearMap.range T2)) *
          ((p : ℂ) ^ Module.finrank (ZMod p) ↥(LinearMap.ker T2)) := by
        rw [← pow_add, hdim]
      have hpc0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.Prime.ne_zero Fact.out)
      have hsimp : (((p : ℂ) ^ m)⁻¹ * ((p : ℂ) ^ m)⁻¹) *
          ((p : ℂ) ^ m * ((p ^ Module.finrank (ZMod p) ↥(LinearMap.ker T2) : ℕ) : ℂ)) =
          (((p : ℝ) ^ Module.finrank (ZMod p) ↥(LinearMap.range T2))⁻¹ : ℝ) := by
        push_cast
        rw [hpow]
        field_simp [hpc0]
      rw [hsimp, Complex.ofReal_re]
    · simp
  have hnonneg : 0 ≤ ‖((p : ℂ) ^ m)⁻¹ * S‖ := norm_nonneg _
  rw [← Real.sqrt_sq hnonneg, hnorm_sq]
  split_ifs <;> simp

/-! Degree-2 MvPolynomial decomposition on `Fin (n + m) → ZMod p` -/

private lemma finsupp_sum_eq_zero {α : Type*} (s : α →₀ ℕ)
    (hs : s.sum (fun _ k => k) = 0) : s = 0 := by
  ext a
  simp only [Finsupp.zero_apply]
  by_contra h
  have hmem : a ∈ s.support := Finsupp.mem_support_iff.mpr h
  have hle : s a ≤ s.sum (fun _ k => k) :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
  omega

private lemma finsupp_sum_eq_one {α : Type*} [DecidableEq α] (s : α →₀ ℕ)
    (hs : s.sum (fun _ k => k) = 1) : ∃ a : α, s = Finsupp.single a 1 := by
  have hne : s.support.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    unfold Finsupp.sum at hs
    rw [hempty, Finset.sum_empty] at hs
    omega
  obtain ⟨a, ha⟩ := hne
  have ha_pos : 1 ≤ s a := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ha)
  have hsplit : s a + ∑ b ∈ s.support.erase a, s b = 1 := by
    have := Finset.add_sum_erase s.support (fun b => s b) ha
    rw [show (∑ x ∈ s.support, s x) = 1 from hs] at this
    exact this
  have hsa : s a = 1 := by omega
  have hrest : ∑ b ∈ s.support.erase a, s b = 0 := by omega
  refine ⟨a, ?_⟩
  ext b
  by_cases hba : b = a
  · subst hba; simp [hsa]
  · rw [Finsupp.single_apply, ite_eq_right_iff.mpr (fun h => (hba h.symm).elim)]
    by_cases hb : b ∈ s.support
    · exact (Finset.sum_eq_zero_iff.mp hrest) b (Finset.mem_erase.mpr ⟨hba, hb⟩)
    · exact Finsupp.notMem_support_iff.mp hb

private lemma finsupp_sum_eq_two {α : Type*} [DecidableEq α] (s : α →₀ ℕ)
    (hs : s.sum (fun _ k => k) = 2) :
    ∃ a b : α, s = Finsupp.single a 1 + Finsupp.single b 1 := by
  have hne : s.support.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    unfold Finsupp.sum at hs
    rw [hempty, Finset.sum_empty] at hs
    omega
  obtain ⟨a, ha⟩ := hne
  have ha_pos : 1 ≤ s a := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ha)
  let s' : α →₀ ℕ := s - Finsupp.single a 1
  have hs_eq : s = Finsupp.single a 1 + s' := by
    ext x
    by_cases hxa : x = a
    · subst hxa
      simp only [s', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
      omega
    · simp [s', Ne.symm hxa]
  have hs'_sum : s'.sum (fun _ k => k) = 1 := by
    have hsum_add : (Finsupp.single a 1 + s').sum (fun _ k => k) =
        (Finsupp.single a 1).sum (fun _ k => k) + s'.sum (fun _ k => k) :=
      Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
    rw [← hs_eq, hs, Finsupp.sum_single_index rfl] at hsum_add
    omega
  obtain ⟨b, hb⟩ := finsupp_sum_eq_one s' hs'_sum
  exact ⟨a, b, by rw [hs_eq, hb]⟩

private def IsQuadDecomp {n m : ℕ}
    (g : (Fin n → ZMod p) → (Fin m → ZMod p) → ZMod p) : Prop :=
  ∃ (Q1 : (Fin n → ZMod p) → ZMod p)
    (b : Fin m → ZMod p)
    (L : (Fin n → ZMod p) →ₗ[ZMod p] (Fin m → ZMod p))
    (T2 : (Fin m → ZMod p) →ₗ[ZMod p] (Fin m → ZMod p)),
    (∀ u v, dotVec u (T2 v) = dotVec v (T2 u)) ∧
    ∀ x y, g x y = Q1 x + dotVec y (b + L x) + dotVec y (T2 y)

private lemma isQuadDecomp_zero {n m : ℕ} :
    IsQuadDecomp (p := p) (n := n) (m := m) (fun _ _ => 0) :=
  ⟨fun _ => 0, 0, 0, 0, fun _ _ => by simp [dotVec], fun _ _ => by simp [dotVec]⟩

private lemma isQuadDecomp_add {n m : ℕ}
    {g1 g2 : (Fin n → ZMod p) → (Fin m → ZMod p) → ZMod p}
    (h1 : IsQuadDecomp g1) (h2 : IsQuadDecomp g2) :
    IsQuadDecomp (fun x y => g1 x y + g2 x y) := by
  rcases h1 with ⟨Q1, b1, L1, T1, hT1, hg1⟩
  rcases h2 with ⟨Q2, b2, L2, T2, hT2, hg2⟩
  refine ⟨fun x => Q1 x + Q2 x, b1 + b2, L1 + L2, T1 + T2, ?_, ?_⟩
  · intro u v
    simp only [LinearMap.add_apply, dotVec_add_right, hT1 u v, hT2 u v]
  · intro x y
    dsimp only
    rw [hg1 x y, hg2 x y]
    simp only [LinearMap.add_apply, dotVec_add_right]
    ring

private lemma isQuadDecomp_smul {n m : ℕ} (c : ZMod p)
    {g : (Fin n → ZMod p) → (Fin m → ZMod p) → ZMod p}
    (h : IsQuadDecomp g) :
    IsQuadDecomp (fun x y => c * g x y) := by
  rcases h with ⟨Q1, b, L, T2, hT2, hg⟩
  refine ⟨fun x => c * Q1 x, c • b, c • L, c • T2, ?_, ?_⟩
  · intro u v
    simp only [LinearMap.smul_apply, dotVec_smul_right, hT2 u v]
  · intro x y
    dsimp only
    rw [hg x y]
    simp only [LinearMap.smul_apply, ← smul_add, dotVec_smul_right]
    ring

private lemma isQuadDecomp_coord {n m : ℕ} (a : Fin (n + m)) :
    IsQuadDecomp (p := p) (fun (x : Fin n → ZMod p) (y : Fin m → ZMod p) => Fin.addCases x y a) := by
  refine Fin.addCases ?_ ?_ a
  · intro i
    refine ⟨fun x => x i, 0, 0, 0, fun _ _ => by simp [dotVec], fun x y => ?_⟩
    simp [Fin.addCases_left, dotVec]
  · intro j
    refine ⟨fun _ => 0, Pi.single j 1, 0, 0, fun _ _ => by simp [dotVec], fun x y => ?_⟩
    simp [Fin.addCases_right, dotVec, Pi.single_apply]

private lemma isQuadDecomp_mul_coord (hp : 5 ≤ p) {n m : ℕ} (a b : Fin (n + m)) :
    IsQuadDecomp (p := p) (fun (x : Fin n → ZMod p) (y : Fin m → ZMod p) =>
      Fin.addCases x y a * Fin.addCases x y b) := by
  let c2 : ZMod p := (2 : ZMod p)⁻¹
  have h2mul : (2 : ZMod p) * c2 = 1 := mul_inv_cancel₀ (two_ne_zero_zmod hp)
  refine Fin.addCases (fun i => ?_) (fun j => ?_) a
  · refine Fin.addCases (fun i' => ?_) (fun j' => ?_) b
    · refine ⟨fun x => x i * x i', 0, 0, 0, fun _ _ => by simp [dotVec], fun x y => ?_⟩
      simp [Fin.addCases_left, dotVec]
    · let L : (Fin n → ZMod p) →ₗ[ZMod p] (Fin m → ZMod p) :=
        { toFun := fun x => x i • Pi.single j' (1 : ZMod p)
          map_add' := fun x1 x2 => by ext k; simp [add_mul]
          map_smul' := fun r x => by ext k; simp [mul_assoc] }
      refine ⟨fun _ => 0, 0, L, 0, fun _ _ => by simp [dotVec], fun x y => ?_⟩
      simp [Fin.addCases_left, Fin.addCases_right, L, dotVec, Pi.single_apply, mul_comm]
  · refine Fin.addCases (fun i' => ?_) (fun j' => ?_) b
    · let L : (Fin n → ZMod p) →ₗ[ZMod p] (Fin m → ZMod p) :=
        { toFun := fun x => x i' • Pi.single j (1 : ZMod p)
          map_add' := fun x1 x2 => by ext k; simp [add_mul]
          map_smul' := fun r x => by ext k; simp [mul_assoc] }
      refine ⟨fun _ => 0, 0, L, 0, fun _ _ => by simp [dotVec], fun x y => ?_⟩
      simp [Fin.addCases_left, Fin.addCases_right, L, dotVec, Pi.single_apply]
    · let T2 : (Fin m → ZMod p) →ₗ[ZMod p] (Fin m → ZMod p) :=
        { toFun := fun u => c2 • (u j' • Pi.single j 1 + u j • Pi.single j' 1)
          map_add' := fun u1 u2 => by
            ext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
          map_smul' := fun r u => by
            ext k; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, RingHom.id_apply]; ring }
      refine ⟨fun _ => 0, 0, 0, T2, ?_, ?_⟩
      · intro u v
        simp only [T2, LinearMap.coe_mk, AddHom.coe_mk, dotVec_smul_right, dotVec_add_right]
        have hdot : ∀ (w : Fin m → ZMod p) (idx : Fin m), dotVec w (Pi.single idx 1) = w idx := by
          intro w idx; simp [dotVec, Pi.single_apply]
        rw [hdot, hdot, hdot, hdot]; ring
      · intro x y
        simp only [Fin.addCases_right, T2, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply,
          zero_add, add_zero, dotVec_smul_right, dotVec_add_right]
        have hdot : ∀ (w : Fin m → ZMod p) (idx : Fin m), dotVec w (Pi.single idx 1) = w idx := by
          intro w idx; simp [dotVec, Pi.single_apply]
        rw [show dotVec y 0 = 0 by simp [dotVec], zero_add, hdot, hdot]
        have h2 : c2 * (y j' * y j + y j * y j') = ((2 : ZMod p) * c2) * (y j * y j') := by ring
        rw [h2, h2mul, one_mul]

private lemma mvpoly_deg2_decomp (hp : 5 ≤ p) {n m : ℕ}
    (ψ : MvPolynomial (Fin (n + m)) (ZMod p)) (hdeg : ψ.totalDegree ≤ 2) :
    IsQuadDecomp (p := p) (fun (x : Fin n → ZMod p) (y : Fin m → ZMod p) =>
      MvPolynomial.eval (Fin.addCases x y) ψ) := by
  classical
  have hsum : ∀ x y, MvPolynomial.eval (Fin.addCases x y) ψ =
      ∑ s ∈ ψ.support, MvPolynomial.eval (Fin.addCases x y) (MvPolynomial.monomial s (ψ.coeff s)) := by
    intro x y
    conv_lhs => rw [ψ.as_sum]
    rw [map_sum]
  have hgen : ∀ S : Finset (Fin (n + m) →₀ ℕ),
      (∀ s ∈ S, s.sum (fun _ k => k) ≤ 2) →
      IsQuadDecomp (p := p) (fun (x : Fin n → ZMod p) (y : Fin m → ZMod p) =>
        ∑ s ∈ S, MvPolynomial.eval (Fin.addCases x y) (MvPolynomial.monomial s (ψ.coeff s))) := by
    intro S hS
    induction S using Finset.induction_on with
    | empty => simpa using isQuadDecomp_zero
    | insert s S hs ih =>
      have hterm : IsQuadDecomp (p := p) (fun (x : Fin n → ZMod p) (y : Fin m → ZMod p) =>
          MvPolynomial.eval (Fin.addCases x y) (MvPolynomial.monomial s (ψ.coeff s))) := by
        have hle := hS s (Finset.mem_insert_self s S)
        have hcases : s.sum (fun _ k => k) = 0 ∨ s.sum (fun _ k => k) = 1 ∨
            s.sum (fun _ k => k) = 2 := by omega
        rcases hcases with h0 | h1 | h2
        · have hs0 := finsupp_sum_eq_zero s h0
          subst hs0
          refine ⟨fun _ => ψ.coeff 0, 0, 0, 0, fun _ _ => by simp [dotVec], fun x y => ?_⟩
          simp [dotVec]
        · obtain ⟨a, rfl⟩ := finsupp_sum_eq_one s h1
          have heval : ∀ x y, MvPolynomial.eval (Fin.addCases x y)
              (MvPolynomial.monomial (Finsupp.single a 1) (ψ.coeff (Finsupp.single a 1))) =
              ψ.coeff (Finsupp.single a 1) * Fin.addCases x y a := by
            intro x y
            simp [MvPolynomial.eval_monomial, Finsupp.prod_single_index]
          simp_rw [heval]
          exact isQuadDecomp_smul _ (isQuadDecomp_coord a)
        · obtain ⟨a, b, rfl⟩ := finsupp_sum_eq_two s h2
          have heval : ∀ x y, MvPolynomial.eval (Fin.addCases x y)
              (MvPolynomial.monomial (Finsupp.single a 1 + Finsupp.single b 1)
                (ψ.coeff (Finsupp.single a 1 + Finsupp.single b 1))) =
              ψ.coeff (Finsupp.single a 1 + Finsupp.single b 1) *
                (Fin.addCases x y a * Fin.addCases x y b) := by
            intro x y
            have hm : MvPolynomial.monomial (Finsupp.single a 1 + Finsupp.single b 1)
                (ψ.coeff (Finsupp.single a 1 + Finsupp.single b 1)) =
                MvPolynomial.C (ψ.coeff (Finsupp.single a 1 + Finsupp.single b 1)) *
                (MvPolynomial.monomial (Finsupp.single a 1) 1 *
                  MvPolynomial.monomial (Finsupp.single b 1) 1) := by
              rw [MvPolynomial.monomial_mul_monomial, MvPolynomial.C_mul_monomial, mul_one, mul_one]
            rw [hm, map_mul, map_mul, MvPolynomial.eval_C,
              MvPolynomial.eval_monomial, MvPolynomial.eval_monomial,
              Finsupp.prod_single_index, Finsupp.prod_single_index] <;> simp
          simp_rw [heval]
          exact isQuadDecomp_smul _ (isQuadDecomp_mul_coord hp a b)
      have hrest := ih (fun t ht => hS t (Finset.mem_insert_of_mem ht))
      have hadd := isQuadDecomp_add hterm hrest
      simpa only [Finset.sum_insert hs] using hadd
  have hsup : ∀ s ∈ ψ.support, s.sum (fun _ k => k) ≤ 2 := fun s hs =>
    le_trans (Finset.le_sup (f := fun s => s.sum (fun _ k => k)) hs) hdeg
  have hres := hgen ψ.support hsup
  simpa only [← hsum] using hres

end FourierAndPoly

/-! ### Part 6: Exact-defect covering from the given $U^3$ inverse theorem -/

section ExactDefectCover

variable {p : ℕ} [Fact p.Prime]

private def U3Hyp (p : ℕ) [Fact p.Prime] (A c : ℝ) : Prop :=
  ∀ n : ℕ,
    let V := Fin n → ZMod p
    ∀ f : V → ℂ, (∀ x, ‖f x‖ ≤ 1) →
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    let D := fun h : Fin (2+1) → V => (List.ofFn h).foldr (fun u g x => g x * star (g (x+u))) f
    δ^(2^(2+1) : ℕ) ≤ ((((p : ℂ)^(n))^(2+2 : ℕ))⁻¹ * ∑ x : V, ∑ h : Fin (2+1) → V, D h x).re →
    ∃ ψ : MvPolynomial (Fin n) (ZMod p), ψ.totalDegree ≤ 2 ∧
    c * δ^A ≤ ‖((p : ℂ)^n)⁻¹ * ∑ x : V, f x * ZMod.stdAddChar (-(MvPolynomial.eval x ψ))‖

private lemma u3_cube_unfold {α : Type*} [AddCommGroup α] (f : α → ℂ)
    (h : Fin (2 + 1) → α) (x : α) :
    (List.ofFn h).foldr (fun u g x => g x * star (g (x + u))) f x =
      f x * star (f (x + h 2)) * (star (f (x + h 1)) * f (x + h 1 + h 2)) *
      (star (f (x + h 0)) * f (x + h 0 + h 2) * (f (x + h 0 + h 1) * star (f (x + h 0 + h 1 + h 2)))) := by
  simp only [List.ofFn_succ, List.ofFn_zero, List.foldr_cons, List.foldr_nil,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, star_mul', star_star]

private lemma finset_sq_sum_ge {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ a ∈ s, f a) ^ 2 ≤ (s.card : ℝ) * ∑ a ∈ s, (f a) ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) f
  simpa using h

private lemma finset_pow4_sum_ge {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf : ∀ a ∈ s, 0 ≤ f a) :
    (∑ a ∈ s, f a) ^ 4 ≤ (s.card : ℝ) ^ 3 * ∑ a ∈ s, (f a) ^ 4 := by
  have h1 := finset_sq_sum_ge s f
  have h2 := finset_sq_sum_ge s (fun a => (f a) ^ 2)
  have hsum_nonneg : 0 ≤ ∑ a ∈ s, f a := Finset.sum_nonneg hf
  have hsq : ((∑ a ∈ s, f a) ^ 2) ^ 2 ≤ ((s.card : ℝ) * ∑ a ∈ s, (f a) ^ 2) ^ 2 :=
    pow_le_pow_left₀ (sq_nonneg _) h1 2
  have hsq' : (∑ a ∈ s, (f a) ^ 2) ^ 2 ≤ (s.card : ℝ) * ∑ a ∈ s, (f a) ^ 4 := by
    simpa only [← pow_mul] using h2
  have hcard : (0 : ℝ) ≤ (s.card : ℝ) ^ 2 := sq_nonneg _
  calc (∑ a ∈ s, f a) ^ 4 = ((∑ a ∈ s, f a) ^ 2) ^ 2 := by ring
    _ ≤ ((s.card : ℝ) * ∑ a ∈ s, (f a) ^ 2) ^ 2 := hsq
    _ = (s.card : ℝ) ^ 2 * (∑ a ∈ s, (f a) ^ 2) ^ 2 := by ring
    _ ≤ (s.card : ℝ) ^ 2 * ((s.card : ℝ) * ∑ a ∈ s, (f a) ^ 4) :=
        mul_le_mul_of_nonneg_left hsq' hcard
    _ = (s.card : ℝ) ^ 3 * ∑ a ∈ s, (f a) ^ 4 := by ring

private lemma ruzsa_disjoint_translates {V : Type*} [AddCommGroup V] [Fintype V]
    (A0 : Finset V) {ε : ℝ} (hε : 0 < ε)
    (hA0 : ε * (Fintype.card V : ℝ) ≤ (A0.card : ℝ)) :
    ∃ T : Finset V, (T.card : ℝ) ≤ ε⁻¹ ∧
      ∀ x : V, ∃ t ∈ T, ∃ a1 ∈ A0, ∃ a2 ∈ A0, x + a1 = t + a2 := by
  classical
  have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hA0_pos : (0 : ℝ) < (A0.card : ℝ) := lt_of_lt_of_le (mul_pos hε hVpos) hA0
  have hA0_ne : A0.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hA0_pos)
  let ok : Finset V → Prop := fun T =>
    ∀ t1 ∈ T, ∀ t2 ∈ T, t1 ≠ t2 → Disjoint (A0.image (t1 + ·)) (A0.image (t2 + ·))
  let fam : Finset (Finset V) := (Finset.univ : Finset (Finset V)).filter ok
  have hempty_mem : (∅ : Finset V) ∈ fam := by simp [fam, ok]
  obtain ⟨T, hTmem, hTmax⟩ := Finset.exists_max_image fam Finset.card ⟨∅, hempty_mem⟩
  have hTok : ok T := (Finset.mem_filter.mp hTmem).2
  refine ⟨T, ?_, ?_⟩
  · have hdisj : Set.PairwiseDisjoint (T : Set V) (fun t => A0.image (t + ·)) :=
      fun t1 ht1 t2 ht2 hne => hTok t1 ht1 t2 ht2 hne
    have hcard_union : (T.biUnion (fun t => A0.image (t + ·))).card = T.card * A0.card := by
      rw [Finset.card_biUnion hdisj]
      have htr : ∀ t ∈ T, (A0.image (t + ·)).card = A0.card := fun t _ =>
        Finset.card_image_of_injective A0 (add_right_injective t)
      rw [Finset.sum_congr rfl htr, Finset.sum_const, smul_eq_mul]
    have hle_V : (T.card : ℝ) * (A0.card : ℝ) ≤ (Fintype.card V : ℝ) := by
      have h1 : T.card * A0.card ≤ Fintype.card V := by
        rw [← hcard_union]
        exact Finset.card_le_univ _
      exact_mod_cast h1
    have h1 : (T.card : ℝ) * (ε * (Fintype.card V : ℝ)) ≤ (Fintype.card V : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_left hA0 (Nat.cast_nonneg _)) hle_V
    have h2 : (T.card : ℝ) * ε ≤ 1 := by nlinarith
    rw [← one_div]
    exact (le_div_iff₀ hε).mpr h2
  · intro x
    by_cases hxT : x ∈ T
    · obtain ⟨a, ha⟩ := hA0_ne
      exact ⟨x, hxT, a, ha, a, ha, rfl⟩
    · have hnotok : ¬ ok (insert x T) := by
        intro hok'
        have hmem' : insert x T ∈ fam := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hok'⟩
        have hle := hTmax (insert x T) hmem'
        rw [Finset.card_insert_of_notMem hxT] at hle
        omega
      have hex : ∃ t ∈ T, ¬ Disjoint (A0.image (x + ·)) (A0.image (t + ·)) := by
        by_contra hnone
        push Not at hnone
        apply hnotok
        intro t1 ht1 t2 ht2 hne
        rcases Finset.mem_insert.mp ht1 with rfl | ht1'
        · rcases Finset.mem_insert.mp ht2 with rfl | ht2'
          · exact (hne rfl).elim
          · exact hnone t2 ht2'
        · rcases Finset.mem_insert.mp ht2 with rfl | ht2'
          · exact (hnone t1 ht1').symm
          · exact hTok t1 ht1' t2 ht2' hne
      obtain ⟨t, htT, hnd⟩ := hex
      rw [Finset.not_disjoint_iff] at hnd
      rcases hnd with ⟨z, hz1, hz2⟩
      rcases Finset.mem_image.mp hz1 with ⟨a1, ha1, rfl⟩
      rcases Finset.mem_image.mp hz2 with ⟨a2, ha2, hEq⟩
      exact ⟨t, htT, a1, ha1, a2, ha2, hEq.symm⟩

private lemma mul_ite_four {α : Type*} [CommRing α] {P0 P1 P2 P3 : Prop}
    {d0 : Decidable P0} {d1 : Decidable P1} {d2 : Decidable P2} {d3 : Decidable P3}
    {dAll : Decidable (P0 ∧ P1 ∧ P2 ∧ P3)} (c : α) :
    ((@ite _ P0 d0 c 0) * (@ite _ P1 d1 c 0) * (@ite _ P2 d2 c 0)) * (@ite _ P3 d3 c 0) =
    @ite _ (P0 ∧ P1 ∧ P2 ∧ P3) dAll (c ^ 4) 0 := by
  by_cases h0 : P0 <;> by_cases h1 : P1 <;> by_cases h2 : P2 <;> by_cases h3 : P3 <;>
    simp [h0, h1, h2, h3, pow_succ, mul_assoc]

private def splitVecEquiv {p n m : ℕ} :
    (Fin (n + m) → ZMod p) ≃ ((Fin n → ZMod p) × (Fin m → ZMod p)) where
  toFun u := (fun k => u (Fin.castAdd m k), fun k => u (Fin.natAdd n k))
  invFun xy := Fin.addCases xy.1 xy.2
  left_inv u := by
    ext k
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simp [Fin.addCases_left]
    · simp [Fin.addCases_right]
  right_inv := fun ⟨x, y⟩ => by
    ext k <;> simp [Fin.addCases_left, Fin.addCases_right]

private def goodQuad {p n m : ℕ}
    (B : (Fin n → ZMod p) → (Fin m → ZMod p))
    (q : (Fin n → ZMod p) × (Fin n → ZMod p) × (Fin n → ZMod p) × (Fin n → ZMod p)) : Prop :=
  let W := fun x y => B x + B y - B (x + y)
  let x := q.1; let a1 := q.2.1; let a2 := q.2.2.1; let a3 := q.2.2.2
  W x a3 = W (x + a2) a3 ∧
  W (x + a1) a3 = W (x + a1 + a2) a3 ∧
  W (x + a2) a3 = W (x + a1 + a2) a3 ∧
  W (x + a3) a2 = W (x + a1 + a3) a2

private def cubeZero {p n m : ℕ}
    (B : (Fin n → ZMod p) → (Fin m → ZMod p))
    (q : (Fin n → ZMod p) × (Fin n → ZMod p) × (Fin n → ZMod p) × (Fin n → ZMod p)) : Prop :=
  let x := q.1; let a1 := q.2.1; let a2 := q.2.2.1; let a3 := q.2.2.2
  (B x - B (x + a1) - B (x + a2) - B (x + a3) +
    B (x + a1 + a2) + B (x + a1 + a3) + B (x + a2 + a3) - B (x + a1 + a2 + a3) = 0) ∧
  (-B (x + a1) + B (x + a1 + a2) + B (x + a1 + a3) - B (x + a1 + a2 + a3) = 0) ∧
  (-B (x + a2) + B (x + a1 + a2) + B (x + a2 + a3) - B (x + a1 + a2 + a3) = 0) ∧
  (-B (x + a3) + B (x + a1 + a3) + B (x + a2 + a3) - B (x + a1 + a2 + a3) = 0)

private lemma d3_eval_cube {n m : ℕ}
    (B : (Fin n → ZMod p) → (Fin m → ZMod p))
    (x a1 a2 a3 : Fin n → ZMod p) (y y1 y2 y3 : Fin m → ZMod p) :
    let f : (Fin (n + m) → ZMod p) → ℂ := fun u =>
      let xy := splitVecEquiv u
      (ZMod.stdAddChar (dotVec xy.2 (B xy.1)) : ℂ)
    let D3f := fun h : Fin (2 + 1) → (Fin (n + m) → ZMod p) =>
      (List.ofFn h).foldr (fun u g x => g x * star (g (x + u))) f
    let A0 := B x - B (x + a1) - B (x + a2) - B (x + a3) +
      B (x + a1 + a2) + B (x + a1 + a3) + B (x + a2 + a3) - B (x + a1 + a2 + a3)
    let A1 := -B (x + a1) + B (x + a1 + a2) + B (x + a1 + a3) - B (x + a1 + a2 + a3)
    let A2 := -B (x + a2) + B (x + a1 + a2) + B (x + a2 + a3) - B (x + a1 + a2 + a3)
    let A3 := -B (x + a3) + B (x + a1 + a3) + B (x + a2 + a3) - B (x + a1 + a2 + a3)
    D3f ![Fin.addCases a1 y1, Fin.addCases a2 y2, Fin.addCases a3 y3] (Fin.addCases x y) =
      (ZMod.stdAddChar (dotVec y A0) : ℂ) *
      (ZMod.stdAddChar (dotVec y1 A1) : ℂ) *
      (ZMod.stdAddChar (dotVec y2 A2) : ℂ) *
      (ZMod.stdAddChar (dotVec y3 A3) : ℂ) := by
  intro f D3f A0 A1 A2 A3
  have hsplit_add : ∀ (x1 x2 : Fin n → ZMod p) (y1 y2 : Fin m → ZMod p),
      (Fin.addCases x1 y1 : Fin (n + m) → ZMod p) + (Fin.addCases x2 y2 : Fin (n + m) → ZMod p) =
      (Fin.addCases (x1 + x2) (y1 + y2) : Fin (n + m) → ZMod p) := by
    intro x1 x2 y1 y2; ext k
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k <;>
      simp [Fin.addCases_left, Fin.addCases_right]
  have hsu : ∀ (u : Fin n → ZMod p) (v : Fin m → ZMod p),
      splitVecEquiv (Fin.addCases u v) = (u, v) :=
    fun u v => splitVecEquiv.right_inv (u, v)
  dsimp only [D3f]
  rw [u3_cube_unfold]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hsplit_add, f, hsu,
    stdAddChar_star]
  simp only [← AddChar.map_add_eq_mul]
  congr 1
  have hdot_add_l : ∀ (u1 u2 v : Fin m → ZMod p),
      dotVec (u1 + u2) v = dotVec u1 v + dotVec u2 v := dotVec_add_left
  have hdot_add_r : ∀ (u v1 v2 : Fin m → ZMod p),
      dotVec u (v1 + v2) = dotVec u v1 + dotVec u v2 := dotVec_add_right
  have hdot_sub : ∀ (u v1 v2 : Fin m → ZMod p),
      dotVec u (v1 - v2) = dotVec u v1 - dotVec u v2 := by
    intro u v1 v2
    rw [sub_eq_add_neg, hdot_add_r]
    have : dotVec u (-v2) = -dotVec u v2 := by simpa using dotVec_smul_right (-1 : ZMod p) u v2
    rw [this, sub_eq_add_neg]
  have hdot_neg : ∀ (u v : Fin m → ZMod p), dotVec u (-v) = -dotVec u v := by
    intro u v; simpa using dotVec_smul_right (-1 : ZMod p) u v
  simp only [A0, A1, A2, A3, hdot_add_l, hdot_add_r, hdot_sub, hdot_neg]
  ring

private lemma cubeZero_of_goodQuad {n m : ℕ}
    (B : (Fin n → ZMod p) → (Fin m → ZMod p))
    (q : (Fin n → ZMod p) × (Fin n → ZMod p) × (Fin n → ZMod p) × (Fin n → ZMod p))
    (hg : goodQuad B q) : cubeZero B q := by
  rcases q with ⟨x, a1, a2, a3⟩
  dsimp only [goodQuad] at hg
  rcases hg with ⟨hg1, hg2, hg3, hg4⟩
  let W : (Fin n → ZMod p) → (Fin n → ZMod p) → (Fin m → ZMod p) :=
    fun u v => B u + B v - B (u + v)
  change W x a3 = W (x + a2) a3 at hg1
  change W (x + a1) a3 = W (x + a1 + a2) a3 at hg2
  change W (x + a2) a3 = W (x + a1 + a2) a3 at hg3
  change W (x + a3) a2 = W (x + a1 + a3) a2 at hg4
  have h2diff : ∀ u a b : Fin n → ZMod p,
      B (u + a + b) - B (u + a) - B (u + b) + B u = W u b - W (u + a) b := by
    intro u a b; dsimp only [W]; abel
  have heq1 : -B (x + a1) + B (x + a1 + a2) + B (x + a1 + a3) - B (x + a1 + a2 + a3) = 0 := by
    have h := h2diff (x + a1) a2 a3
    have : B (x + a1 + a2 + a3) - B (x + a1 + a2) - B (x + a1 + a3) + B (x + a1) = 0 := by
      rw [h, hg2, sub_self]
    calc -B (x + a1) + B (x + a1 + a2) + B (x + a1 + a3) - B (x + a1 + a2 + a3)
        = -(B (x + a1 + a2 + a3) - B (x + a1 + a2) - B (x + a1 + a3) + B (x + a1)) := by abel
      _ = 0 := by rw [this, neg_zero]
  have heq2 : -B (x + a2) + B (x + a1 + a2) + B (x + a2 + a3) - B (x + a1 + a2 + a3) = 0 := by
    have h := h2diff (x + a2) a1 a3
    have ha : x + a2 + a1 = x + a1 + a2 := by abel
    rw [ha] at h
    have : B (x + a1 + a2 + a3) - B (x + a1 + a2) - B (x + a2 + a3) + B (x + a2) = 0 := by
      rw [h, hg3, sub_self]
    calc -B (x + a2) + B (x + a1 + a2) + B (x + a2 + a3) - B (x + a1 + a2 + a3)
        = -(B (x + a1 + a2 + a3) - B (x + a1 + a2) - B (x + a2 + a3) + B (x + a2)) := by abel
      _ = 0 := by rw [this, neg_zero]
  have heq3 : -B (x + a3) + B (x + a1 + a3) + B (x + a2 + a3) - B (x + a1 + a2 + a3) = 0 := by
    have h := h2diff (x + a3) a1 a2
    have ha : x + a3 + a1 = x + a1 + a3 := by abel
    have hb : x + a3 + a2 = x + a2 + a3 := by abel
    have hab : x + a1 + a3 + a2 = x + a1 + a2 + a3 := by abel
    rw [ha, hb, hab] at h
    have : B (x + a1 + a2 + a3) - B (x + a1 + a3) - B (x + a2 + a3) + B (x + a3) = 0 := by
      rw [h, hg4, sub_self]
    calc -B (x + a3) + B (x + a1 + a3) + B (x + a2 + a3) - B (x + a1 + a2 + a3)
        = -(B (x + a1 + a2 + a3) - B (x + a1 + a3) - B (x + a2 + a3) + B (x + a3)) := by abel
      _ = 0 := by rw [this, neg_zero]
  have heq0 : B x - B (x + a1) - B (x + a2) - B (x + a3) +
      B (x + a1 + a2) + B (x + a1 + a3) + B (x + a2 + a3) - B (x + a1 + a2 + a3) = 0 := by
    have h := h2diff x a2 a3
    have h0' : B (x + a2 + a3) - B (x + a2) - B (x + a3) + B x = 0 := by
      rw [h, hg1, sub_self]
    calc B x - B (x + a1) - B (x + a2) - B (x + a3) +
          B (x + a1 + a2) + B (x + a1 + a3) + B (x + a2 + a3) - B (x + a1 + a2 + a3)
        = (B (x + a2 + a3) - B (x + a2) - B (x + a3) + B x) +
          (-B (x + a1) + B (x + a1 + a2) + B (x + a1 + a3) - B (x + a1 + a2 + a3)) := by abel
      _ = 0 + 0 := by rw [h0', heq1]
      _ = 0 := add_zero 0
  exact ⟨heq0, heq1, heq2, heq3⟩

open Classical in
private lemma u3_ge_good_density {n m : ℕ}
    (B : (Fin n → ZMod p) → (Fin m → ZMod p)) :
    let f : (Fin (n + m) → ZMod p) → ℂ := fun u =>
      let xy := splitVecEquiv u
      (ZMod.stdAddChar (dotVec xy.2 (B xy.1)) : ℂ)
    let D3f := fun h : Fin (2 + 1) → (Fin (n + m) → ZMod p) =>
      (List.ofFn h).foldr (fun u g x => g x * star (g (x + u))) f
    (((Finset.univ : Finset ((Fin n → ZMod p) × (Fin n → ZMod p) × (Fin n → ZMod p) ×
      (Fin n → ZMod p))).filter (goodQuad B)).card : ℝ) / ((p : ℝ) ^ n) ^ 4 ≤
      ((((p : ℂ) ^ (n + m)) ^ (2 + 2 : ℕ))⁻¹ *
        ∑ u : Fin (n + m) → ZMod p, ∑ h : Fin (2 + 1) → (Fin (n + m) → ZMod p), D3f h u).re := by
  intro f D3f
  let V := Fin n → ZMod p
  let Y := Fin m → ZMod p
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.Prime.pos Fact.out)
  let splitU := splitVecEquiv (p := p) (n := n) (m := m)
  let packH : (V × V × V) × (Y × Y × Y) ≃ (Fin (2 + 1) → (Fin (n + m) → ZMod p)) :=
    { toFun := fun ⟨⟨a1, a2, a3⟩, ⟨y1, y2, y3⟩⟩ =>
        ![Fin.addCases a1 y1, Fin.addCases a2 y2, Fin.addCases a3 y3]
      invFun := fun h =>
        (((splitU (h 0)).1, (splitU (h 1)).1, (splitU (h 2)).1),
         ((splitU (h 0)).2, (splitU (h 1)).2, (splitU (h 2)).2))
      left_inv := fun ⟨⟨a1, a2, a3⟩, ⟨y1, y2, y3⟩⟩ => by
        ext k <;> simp [splitU, splitVecEquiv, Fin.addCases_left, Fin.addCases_right]
      right_inv := fun h => by
        ext idx k
        fin_cases idx <;> exact congr_fun (splitU.left_inv (h _)) k }
  have hsum_eq :
      ∑ u : Fin (n + m) → ZMod p, ∑ h : Fin (2 + 1) → (Fin (n + m) → ZMod p), D3f h u =
      ∑ q : V × V × V × V, if cubeZero B q then ((p : ℂ) ^ m) ^ 4 else 0 := by
    trans ∑ xy : V × Y, ∑ ab : (V × V × V) × (Y × Y × Y), D3f (packH ab) (Fin.addCases xy.1 xy.2)
    · refine Eq.trans (Fintype.sum_equiv splitU.symm _ _ (fun _ => rfl)).symm ?_
      refine Finset.sum_congr rfl fun xy _ => (Fintype.sum_equiv packH _ _ (fun _ => rfl)).symm
    · simp_rw [Fintype.sum_prod_type]
      trans ∑ x : V, ∑ a1 : V, ∑ a2 : V, ∑ a3 : V,
          ∑ y : Y, ∑ y1 : Y, ∑ y2 : Y, ∑ y3 : Y,
            D3f (packH ((a1, a2, a3), (y1, y2, y3))) (Fin.addCases x y)
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a1 _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a2 _ => ?_
        rw [Finset.sum_comm]
      · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a1 _ =>
          Finset.sum_congr rfl fun a2 _ => Finset.sum_congr rfl fun a3 _ => ?_
        have hinner : ∀ y y1 y2 y3 : Y,
            D3f (packH ((a1, a2, a3), (y1, y2, y3))) (Fin.addCases x y) =
            (ZMod.stdAddChar (dotVec y (B x - B (x + a1) - B (x + a2) - B (x + a3) +
              B (x + a1 + a2) + B (x + a1 + a3) + B (x + a2 + a3) - B (x + a1 + a2 + a3))) : ℂ) *
            (ZMod.stdAddChar (dotVec y1 (-B (x + a1) + B (x + a1 + a2) + B (x + a1 + a3) -
              B (x + a1 + a2 + a3))) : ℂ) *
            (ZMod.stdAddChar (dotVec y2 (-B (x + a2) + B (x + a1 + a2) + B (x + a2 + a3) -
              B (x + a1 + a2 + a3))) : ℂ) *
            (ZMod.stdAddChar (dotVec y3 (-B (x + a3) + B (x + a1 + a3) + B (x + a2 + a3) -
              B (x + a1 + a2 + a3))) : ℂ) := fun y y1 y2 y3 =>
          d3_eval_cube B x a1 a2 a3 y y1 y2 y3
        simp_rw [hinner]
        simp only [← Finset.mul_sum, ← Finset.sum_mul]
        rw [sum_stdAddChar_dotVec, sum_stdAddChar_dotVec, sum_stdAddChar_dotVec,
          sum_stdAddChar_dotVec]
        dsimp only [cubeZero]
        exact mul_ite_four ((p : ℂ) ^ m)
  rw [hsum_eq]
  have hre_term : ∀ q : V × V × V × V,
      ((if cubeZero B q then ((p : ℂ) ^ m) ^ 4 else 0) : ℂ) =
      (((if cubeZero B q then ((p : ℝ) ^ m) ^ 4 else 0) : ℝ) : ℂ) := fun q => by
    split_ifs <;> simp
  simp_rw [hre_term, ← Complex.ofReal_sum]
  have hcoeff : (((p : ℂ) ^ (n + m)) ^ (2 + 2 : ℕ))⁻¹ =
      (((((p : ℝ) ^ (n + m)) ^ (4 : ℕ))⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [hcoeff, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hge_sum :
      ((((Finset.univ : Finset (V × V × V × V)).filter (goodQuad B)).card : ℝ) *
        ((p : ℝ) ^ m) ^ 4) ≤
      ∑ q : V × V × V × V, if cubeZero B q then ((p : ℝ) ^ m) ^ 4 else 0 := by
    rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
    refine Finset.sum_le_sum fun q _ => ?_
    split_ifs with hg hA'
    · exact le_rfl
    · exact (hA' (cubeZero_of_goodQuad B q hg)).elim
    · positivity
    · exact le_rfl
  have hdiv : ((((p : ℝ) ^ (n + m)) ^ (4 : ℕ))⁻¹) *
      ((((Finset.univ : Finset (V × V × V × V)).filter (goodQuad B)).card : ℝ) *
        ((p : ℝ) ^ m) ^ 4) =
      (((Finset.univ : Finset (V × V × V × V)).filter (goodQuad B)).card : ℝ) /
        ((p : ℝ) ^ n) ^ 4 := by
    rw [pow_add, mul_pow]
    have hpne : (p : ℝ) ≠ 0 := ne_of_gt hp_pos
    field_simp [hpne]
  rw [← hdiv]
  exact mul_le_mul_of_nonneg_left hge_sum (by positivity)

open Classical in
private lemma good_card_lower {n m : ℕ}
    (B : (Fin n → ZMod p) → (Fin m → ZMod p))
    (D' : Finset (Fin m → ZMod p)) (hD'ne : D'.Nonempty)
    (hBW : ∀ x y, B x + B y - B (x + y) ∈ D') :
    (((p : ℝ) ^ n) ^ 4) / (D'.card : ℝ) ^ 4 ≤
      (((Finset.univ : Finset ((Fin n → ZMod p) × (Fin n → ZMod p) × (Fin n → ZMod p) ×
        (Fin n → ZMod p))).filter (goodQuad B)).card : ℝ) := by
  let V := Fin n → ZMod p
  let Y := Fin m → ZMod p
  let W : V → V → Y := fun x y => B x + B y - B (x + y)
  have hWD' : ∀ x y, W x y ∈ D' := hBW
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.Prime.pos Fact.out)
  have hD'pos : (0 : ℝ) < (D'.card : ℝ) := Nat.cast_pos.mpr hD'ne.card_pos
  let good := goodQuad B
  let Nv : ℝ := (p : ℝ) ^ n
  have hVcard : (Fintype.card V : ℝ) = Nv := by
    simp [V, Nv, ZMod.card]
  have hgood_fib : ∀ a3 : V,
      Nv ^ 3 / (D'.card : ℝ) ^ 4 ≤
        (((Finset.univ : Finset (V × V × V)).filter
          (fun t => good (t.1, t.2.1, t.2.2, a3))).card : ℝ) := by
    intro a3
    let Sd : Y → Finset V := fun d => Finset.univ.filter (fun u => W u a3 = d)
    let Tad : V → Y → Finset V := fun a2 d =>
      (Sd d).filter (fun x => x + a2 ∈ Sd d)
    -- Step 1: For fixed (a2, d), collisions of x ↦ W (x + a3) a2 on Tad a2 d
    have hcoll : ∀ a2 : V, ∀ d ∈ D',
        ((Tad a2 d).card : ℝ) ^ 2 / (D'.card : ℝ) ≤
          ((((Tad a2 d) ×ˢ (Tad a2 d)).filter
            (fun p2 => W (p2.1 + a3) a2 = W (p2.2 + a3) a2)).card : ℝ) := by
      intro a2 d _
      let fiber : Y → Finset V := fun e => (Tad a2 d).filter (fun x => W (x + a3) a2 = e)
      have hpart : ∑ e ∈ D', (fiber e).card = (Tad a2 d).card := by
        rw [← Finset.card_biUnion]
        · congr 1
          ext x
          simp only [Finset.mem_biUnion, fiber, Finset.mem_filter]
          exact ⟨fun ⟨_, _, hx, _⟩ => hx, fun hx => ⟨W (x + a3) a2, hWD' _ _, hx, rfl⟩⟩
        · intro e1 _ e2 _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          exact hne ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2)
      have hsq_eq : ∑ e ∈ D', ((fiber e).card) ^ 2 =
          (((Tad a2 d) ×ˢ (Tad a2 d)).filter
            (fun p2 => W (p2.1 + a3) a2 = W (p2.2 + a3) a2)).card := by
        trans (D'.biUnion (fun e => fiber e ×ˢ fiber e)).card
        · rw [Finset.card_biUnion]
          · refine Finset.sum_congr rfl fun e _ => by rw [Finset.card_product, sq]
          · intro e1 _ e2 _ hne
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            rintro ⟨x1, x2⟩ h1 h2
            rw [Finset.mem_product] at h1 h2
            exact hne ((Finset.mem_filter.mp h1.1).2.symm.trans (Finset.mem_filter.mp h2.1).2)
        · congr 1
          ext ⟨x1, x2⟩
          simp only [Finset.mem_biUnion, Finset.mem_product, fiber, Finset.mem_filter]
          constructor
          · rintro ⟨e, _, ⟨hx1, he1⟩, ⟨hx2, he2⟩⟩
            exact ⟨⟨hx1, hx2⟩, he1.trans he2.symm⟩
          · rintro ⟨⟨hx1, hx2⟩, hEq⟩
            exact ⟨W (x1 + a3) a2, hWD' _ _, ⟨hx1, rfl⟩, ⟨hx2, hEq.symm⟩⟩
      have hcs := finset_sq_sum_ge D' (fun e => ((fiber e).card : ℝ))
      have hpartR : ∑ e ∈ D', ((fiber e).card : ℝ) = ((Tad a2 d).card : ℝ) := by
        exact_mod_cast hpart
      have hsqR : ∑ e ∈ D', ((fiber e).card : ℝ) ^ 2 =
          ((((Tad a2 d) ×ˢ (Tad a2 d)).filter
            (fun p2 => W (p2.1 + a3) a2 = W (p2.2 + a3) a2)).card : ℝ) := by
        exact_mod_cast hsq_eq
      rw [hpartR, hsqR] at hcs
      exact (div_le_iff₀ hD'pos).mpr (by linarith)
    -- Step 2: Sum over d ∈ D' and a2 ∈ V embeds injectively into good triples
    have hemb :
        ∑ a2 : V, ∑ d ∈ D',
          ((((Tad a2 d) ×ˢ (Tad a2 d)).filter
            (fun p2 => W (p2.1 + a3) a2 = W (p2.2 + a3) a2)).card : ℝ) ≤
        (((Finset.univ : Finset (V × V × V)).filter
          (fun t => good (t.1, t.2.1, t.2.2, a3))).card : ℝ) := by
      have hnat :
          ∑ a2 : V, ∑ d ∈ D',
            (((Tad a2 d) ×ˢ (Tad a2 d)).filter
              (fun p2 => W (p2.1 + a3) a2 = W (p2.2 + a3) a2)).card ≤
          ((Finset.univ : Finset (V × V × V)).filter
            (fun t => good (t.1, t.2.1, t.2.2, a3))).card := by
        let piece : V → Y → Finset (V × V × V) := fun a2 d =>
          (((Tad a2 d) ×ˢ (Tad a2 d)).filter
            (fun p2 => W (p2.1 + a3) a2 = W (p2.2 + a3) a2)).image
            (fun p2 => (p2.1, p2.2 - p2.1, a2))
        have hcard_piece : ∀ a2 d, (piece a2 d).card =
            (((Tad a2 d) ×ˢ (Tad a2 d)).filter
              (fun p2 => W (p2.1 + a3) a2 = W (p2.2 + a3) a2)).card := fun a2 d => by
          apply Finset.card_image_of_injective
          rintro ⟨x1, y1⟩ ⟨x2, y2⟩ h
          simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, hsub, _⟩ := h
          have : y1 = y2 := sub_left_injective hsub
          subst this; rfl
        have hsub_good :
            (Finset.univ.biUnion fun a2 : V => D'.biUnion fun d => piece a2 d) ⊆
            (Finset.univ : Finset (V × V × V)).filter
              (fun t => good (t.1, t.2.1, t.2.2, a3)) := by
          intro t ht
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, piece, Finset.mem_image,
            Finset.mem_filter, Finset.mem_product, Tad, Sd] at ht
          rcases ht with ⟨a2, d, _, ⟨x1, x2⟩, ⟨⟨⟨hx1, hx1a2⟩, ⟨hx2, hx2a2⟩⟩, hcol⟩, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, good, goodQuad]
          have hadd1 : x1 + (x2 - x1) = x2 := by abel
          rw [hadd1]
          exact ⟨hx1.trans hx1a2.symm, hx2.trans hx2a2.symm, hx1a2.trans hx2a2.symm, hcol⟩
        have hdisj_a2 : Set.PairwiseDisjoint (Finset.univ : Finset V)
            (fun a2 => D'.biUnion fun d => piece a2 d) := by
          intro a2 _ a2' _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro t ht1 ht2
          simp only [Finset.mem_biUnion, piece, Finset.mem_image] at ht1 ht2
          rcases ht1 with ⟨_, _, _, _, rfl⟩
          rcases ht2 with ⟨_, _, _, _, hEq⟩
          exact hne (congr_arg (fun z : V × V × V => z.2.2) hEq).symm
        have hdisj_d : ∀ a2 : V, Set.PairwiseDisjoint (D' : Set Y) (fun d => piece a2 d) := by
          intro a2 d1 _ d2 _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro t ht1 ht2
          simp only [piece, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Tad, Sd,
            Finset.mem_univ, true_and] at ht1 ht2
          rcases ht1 with ⟨⟨x1, _⟩, ⟨⟨⟨hd1, _⟩, _⟩, _⟩, rfl⟩
          rcases ht2 with ⟨⟨x1', _⟩, ⟨⟨⟨hd2, _⟩, _⟩, _⟩, hEq⟩
          have hx : x1' = x1 := congr_arg Prod.fst hEq
          subst hx
          exact hne (hd1.symm.trans hd2)
        calc ∑ a2 : V, ∑ d ∈ D',
              (((Tad a2 d) ×ˢ (Tad a2 d)).filter
                (fun p2 => W (p2.1 + a3) a2 = W (p2.2 + a3) a2)).card
            = ∑ a2 : V, ∑ d ∈ D', (piece a2 d).card := by
              refine Finset.sum_congr rfl fun a2 _ => Finset.sum_congr rfl fun d _ =>
                (hcard_piece a2 d).symm
          _ = (Finset.univ.biUnion fun a2 : V => D'.biUnion fun d => piece a2 d).card := by
              rw [Finset.card_biUnion hdisj_a2]
              refine Finset.sum_congr rfl fun a2 _ => (Finset.card_biUnion (hdisj_d a2)).symm
          _ ≤ _ := Finset.card_le_card hsub_good
      exact_mod_cast hnat
    -- Step 3: ∑ a2, |Tad a2 d| = |Sd d|^2, then Cauchy-Schwarz in a2 and Hölder-4 in d
    have hTad_sum : ∀ d : Y, ∑ a2 : V, ((Tad a2 d).card : ℝ) = ((Sd d).card : ℝ) ^ 2 := by
      intro d
      have hnat : ∑ a2 : V, (Tad a2 d).card = (Sd d).card * (Sd d).card := by
        trans ((Sd d) ×ˢ (Sd d)).card
        · trans (Finset.univ.biUnion fun a2 : V => (Tad a2 d).image (fun x => (x, x + a2))).card
          · rw [Finset.card_biUnion]
            · refine Finset.sum_congr rfl fun a2 _ => ?_
              symm
              apply Finset.card_image_of_injective
              intro x1 x2 h; exact congr_arg Prod.fst h
            · intro a2 _ a2' _ hne
              dsimp only [Function.onFun]
              rw [Finset.disjoint_left]
              rintro ⟨x, y⟩ h1 h2
              rcases Finset.mem_image.mp h1 with ⟨x1, _, h1'⟩
              rcases Finset.mem_image.mp h2 with ⟨x2, _, h2'⟩
              simp only [Prod.mk.injEq] at h1' h2'
              have : a2 = a2' := by
                have := h1'.2.trans h2'.2.symm
                rw [h1'.1, ← h2'.1] at this
                exact add_left_cancel this
              exact hne this
          · congr 1
            ext ⟨x, y⟩
            simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
              Tad, Finset.mem_filter, Finset.mem_product]
            constructor
            · rintro ⟨a2, x1, ⟨hx1, hx1a2⟩, hEq⟩
              simp only [Prod.mk.injEq] at hEq
              rw [← hEq.1, ← hEq.2]; exact ⟨hx1, hx1a2⟩
            · rintro ⟨hx, hy⟩
              refine ⟨y - x, x, ⟨hx, by simpa [add_sub_cancel] using hy⟩, ?_⟩
              simp
        · exact Finset.card_product (Sd d) (Sd d)
      have hnatR : ∑ a2 : V, ((Tad a2 d).card : ℝ) = ((Sd d).card : ℝ) * ((Sd d).card : ℝ) := by
        exact_mod_cast hnat
      linarith [sq ((Sd d).card : ℝ)]
    have hSd_sum : ∑ d ∈ D', ((Sd d).card : ℝ) = Nv := by
      have hnat : ∑ d ∈ D', (Sd d).card = Fintype.card V := by
        rw [← Finset.card_biUnion]
        · trans (Finset.univ : Finset V).card
          · congr 1
            ext u
            simp only [Finset.mem_biUnion, Sd, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun _ => trivial, fun _ => ⟨W u a3, hWD' u a3, rfl⟩⟩
          · exact Finset.card_univ
        · intro d1 _ d2 _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro u h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      have hnatR : ∑ d ∈ D', ((Sd d).card : ℝ) = (Fintype.card V : ℝ) := by exact_mod_cast hnat
      rw [hnatR, hVcard]
    have hcs_a2 : ∀ d ∈ D', ((Sd d).card : ℝ) ^ 4 / Nv ≤
        ∑ a2 : V, ((Tad a2 d).card : ℝ) ^ 2 := by
      intro d _
      have hcs := finset_sq_sum_ge (Finset.univ : Finset V) (fun a2 => ((Tad a2 d).card : ℝ))
      rw [hTad_sum d, Finset.card_univ, hVcard] at hcs
      have hNv_pos : 0 < Nv := by positivity
      rw [div_le_iff₀ hNv_pos]
      nlinarith [sq (((Sd d).card : ℝ) ^ 2)]
    have hpow4 := finset_pow4_sum_ge D' (fun d => ((Sd d).card : ℝ)) (fun _ _ => Nat.cast_nonneg _)
    rw [hSd_sum] at hpow4
    have hchain : Nv ^ 3 / (D'.card : ℝ) ^ 4 ≤
        ∑ a2 : V, ∑ d ∈ D', ((Tad a2 d).card : ℝ) ^ 2 / (D'.card : ℝ) := by
      rw [Finset.sum_comm]
      have h1 : (∑ d ∈ D', ((Sd d).card : ℝ) ^ 4) / (Nv * (D'.card : ℝ)) ≤
          ∑ d ∈ D', ∑ a2 : V, ((Tad a2 d).card : ℝ) ^ 2 / (D'.card : ℝ) := by
        simp_rw [← Finset.sum_div]
        rw [← div_div, div_le_div_iff_of_pos_right hD'pos, Finset.sum_div]
        exact Finset.sum_le_sum fun d hd => hcs_a2 d hd
      have hNv_pos : 0 < Nv := by positivity
      have h2 : Nv ^ 3 / (D'.card : ℝ) ^ 4 ≤
          (∑ d ∈ D', ((Sd d).card : ℝ) ^ 4) / (Nv * (D'.card : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [hpow4]
      exact le_trans h2 h1
    calc Nv ^ 3 / (D'.card : ℝ) ^ 4
        ≤ ∑ a2 : V, ∑ d ∈ D', ((Tad a2 d).card : ℝ) ^ 2 / (D'.card : ℝ) := hchain
      _ ≤ ∑ a2 : V, ∑ d ∈ D',
            ((((Tad a2 d) ×ˢ (Tad a2 d)).filter
              (fun p2 => W (p2.1 + a3) a2 = W (p2.2 + a3) a2)).card : ℝ) :=
          Finset.sum_le_sum fun a2 _ => Finset.sum_le_sum fun d hd => hcoll a2 d hd
      _ ≤ _ := hemb
  -- Sum hgood_fib over a3 ∈ V
  have hcard_split :
      (((Finset.univ : Finset (V × V × V × V)).filter good).card : ℝ) =
      ∑ a3 : V, (((Finset.univ : Finset (V × V × V)).filter
        (fun t => good (t.1, t.2.1, t.2.2, a3))).card : ℝ) := by
    have hnat :
        ((Finset.univ : Finset (V × V × V × V)).filter good).card =
        ∑ a3 : V, ((Finset.univ : Finset (V × V × V)).filter
          (fun t => good (t.1, t.2.1, t.2.2, a3))).card := by
      let e : (V × V × V × V) ≃ (V × (V × V × V)) :=
        { toFun := fun ⟨x, a1, a2, a3⟩ => ⟨a3, x, a1, a2⟩
          invFun := fun ⟨a3, x, a1, a2⟩ => ⟨x, a1, a2, a3⟩
          left_inv := fun ⟨_, _, _, _⟩ => rfl
          right_inv := fun ⟨_, _, _, _⟩ => rfl }
      trans (Finset.univ.biUnion fun a3 : V =>
          ((Finset.univ : Finset (V × V × V)).filter
            (fun t => good (t.1, t.2.1, t.2.2, a3))).image (fun t => (a3, t))).card
      · refine Finset.card_bij (fun q _ => e q) ?_ ?_ ?_
        · intro ⟨x, a1, a2, a3⟩ hq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_filter]
          exact ⟨a3, (x, a1, a2), hq, rfl⟩
        · intro q1 _ q2 _ h; exact e.injective h
        · rintro ⟨a3, x, a1, a2⟩ h
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_filter] at h
          rcases h with ⟨a3', ⟨x', a1', a2'⟩, hg, hEq⟩
          simp only [Prod.mk.injEq] at hEq
          rcases hEq with ⟨rfl, rfl, rfl, rfl⟩
          exact ⟨(x', a1', a2', a3'), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩, rfl⟩
      · rw [Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun a3 _ =>
            Finset.card_image_of_injective _ (fun _ _ h => congr_arg Prod.snd h)
        · intro a3 _ a3' _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro z h1 h2
          rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨_, _, hEq⟩
          exact hne (congr_arg Prod.fst hEq).symm
    exact_mod_cast hnat
  rw [hcard_split]
  calc Nv ^ 4 / (D'.card : ℝ) ^ 4
      = ∑ _a3 : V, (Nv ^ 3 / (D'.card : ℝ) ^ 4) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hVcard]; ring
    _ ≤ ∑ a3 : V, (((Finset.univ : Finset (V × V × V)).filter
          (fun t => good (t.1, t.2.1, t.2.2, a3))).card : ℝ) :=
        Finset.sum_le_sum fun a3 _ => hgood_fib a3

private lemma exact_defect_u3_lower {n m : ℕ}
    (B : (Fin n → ZMod p) → (Fin m → ZMod p))
    (D' : Finset (Fin m → ZMod p)) (hD'ne : D'.Nonempty)
    (hBW : ∀ x y, B x + B y - B (x + y) ∈ D') :
    let f : (Fin (n + m) → ZMod p) → ℂ := fun u =>
      let xy := splitVecEquiv u
      (ZMod.stdAddChar (dotVec xy.2 (B xy.1)) : ℂ)
    let D3f := fun h : Fin (2 + 1) → (Fin (n + m) → ZMod p) =>
      (List.ofFn h).foldr (fun u g x => g x * star (g (x + u))) f
    (D'.card : ℝ)⁻¹ ^ 4 ≤
      ((((p : ℂ) ^ (n + m)) ^ (2 + 2 : ℕ))⁻¹ *
        ∑ u : Fin (n + m) → ZMod p, ∑ h : Fin (2 + 1) → (Fin (n + m) → ZMod p), D3f h u).re := by
  classical
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.Prime.pos Fact.out)
  have hgood_card := good_card_lower B D' hD'ne hBW
  have hsum_U3 := u3_ge_good_density B
  have hgood_div : (D'.card : ℝ)⁻¹ ^ 4 ≤
      (((Finset.univ : Finset ((Fin n → ZMod p) × (Fin n → ZMod p) × (Fin n → ZMod p) ×
        (Fin n → ZMod p))).filter (goodQuad B)).card : ℝ) / ((p : ℝ) ^ n) ^ 4 := by
    have hNv4 : (0 : ℝ) < ((p : ℝ) ^ n) ^ 4 := by positivity
    rw [le_div_iff₀ hNv4]
    have : (D'.card : ℝ)⁻¹ ^ 4 * ((p : ℝ) ^ n) ^ 4 = ((p : ℝ) ^ n) ^ 4 / (D'.card : ℝ) ^ 4 := by
      rw [inv_pow, div_eq_inv_mul]
    rw [this]
    exact hgood_card
  exact le_trans hgood_div hsum_U3

private lemma exact_defect_cover (hp : 5 ≤ p) {A c : ℝ} (_hA : 1 ≤ A) (hc0 : 0 < c)
    (hU3 : U3Hyp p A c) {n m : ℕ}
    (B : (Fin n → ZMod p) → (Fin m → ZMod p))
    (D' : Finset (Fin m → ZMod p)) (hD'ne : D'.Nonempty)
    (q' : ℝ) (hq' : 0 ≤ q') (hD'card : (D'.card : ℝ) ≤ (p : ℝ) ^ q')
    (hBW : ∀ x y, B x + B y - B (x + y) ∈ D') :
    ∃ (L : (Fin n → ZMod p) →ₗ[ZMod p] (Fin m → ZMod p))
      (b : Fin m → ZMod p)
      (S0 : Finset (Fin m → ZMod p)),
      (S0.card : ℝ) ≤ c⁻¹ ^ 3 * (p : ℝ) ^ ((3 * A / 2 + 2) * q') ∧
      ∀ x, B x - (b + L x) ∈ S0 := by
  classical
  let V := Fin n → ZMod p
  let Y := Fin m → ZMod p
  let W : V → V → Y := fun x y => B x + B y - B (x + y)
  have hWD' : ∀ x y, W x y ∈ D' := hBW
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 1 ≤ p by omega)
  have hD'pos : (0 : ℝ) < (D'.card : ℝ) := Nat.cast_pos.mpr hD'ne.card_pos
  let splitU := splitVecEquiv (p := p) (n := n) (m := m)
  let f : (Fin (n + m) → ZMod p) → ℂ := fun u =>
    let xy := splitU u
    (ZMod.stdAddChar (dotVec xy.2 (B xy.1)) : ℂ)
  have hf_le : ∀ u, ‖f u‖ ≤ 1 := fun u => by simp [f]
  let D3f := fun h : Fin (2 + 1) → (Fin (n + m) → ZMod p) =>
    (List.ofFn h).foldr (fun u g x => g x * star (g (x + u))) f
  let δ : ℝ := (p : ℝ) ^ (-(q' / 2))
  have hδ0 : 0 < δ := Real.rpow_pos_of_pos hp_pos _
  have hδ1 : δ ≤ 1 := by
    dsimp only [δ]
    exact Real.rpow_le_one_of_one_le_of_nonpos hp_ge1 (by linarith)
  have hδ_u3 : δ ^ (2 ^ (2 + 1) : ℕ) ≤
      ((((p : ℂ) ^ (n + m)) ^ (2 + 2 : ℕ))⁻¹ *
        ∑ u : Fin (n + m) → ZMod p, ∑ h : Fin (2 + 1) → (Fin (n + m) → ZMod p), D3f h u).re := by
    have hpow : δ ^ (2 ^ (2 + 1) : ℕ) = ((p : ℝ) ^ q')⁻¹ ^ 4 := by
      dsimp only [δ]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hp_pos),
        ← Real.rpow_neg (le_of_lt hp_pos), ← Real.rpow_natCast,
        ← Real.rpow_mul (le_of_lt hp_pos)]
      congr 1; norm_num; ring
    have hD'inv : ((p : ℝ) ^ q')⁻¹ ^ 4 ≤ (D'.card : ℝ)⁻¹ ^ 4 :=
      pow_le_pow_left₀ (by positivity) ((inv_le_inv₀ (by positivity) hD'pos).mpr hD'card) 4
    have hu3_low := exact_defect_u3_lower B D' hD'ne hBW
    exact le_trans (by rw [hpow]; exact hD'inv) hu3_low
  obtain ⟨ψ, hψdeg, hψcorr⟩ := hU3 (n + m) f hf_le δ hδ0 hδ1 hδ_u3
  obtain ⟨Q1, b, L, T2, hT2sym, hψeq⟩ := mvpoly_deg2_decomp hp ψ hψdeg
  -- Bound the correlation by Gauss sums
  let U : Submodule (ZMod p) Y := LinearMap.range T2
  let r : ℕ := Module.finrank (ZMod p) ↥U
  let A0 : Finset V := Finset.univ.filter (fun x : V => B x - (b + L x) ∈ U)
  let ε : ℝ := c * δ ^ A
  have hε0 : 0 < ε := mul_pos hc0 (Real.rpow_pos_of_pos hδ0 A)
  have hcorr_bound : ε ≤
      ((A0.card : ℝ) / (p : ℝ) ^ n) * Real.sqrt (((p : ℝ) ^ r)⁻¹) := by
    have hrew : ((p : ℂ) ^ (n + m))⁻¹ *
        ∑ u : Fin (n + m) → ZMod p, f u * (ZMod.stdAddChar (-(MvPolynomial.eval u ψ)) : ℂ) =
        ((p : ℂ) ^ n)⁻¹ * ∑ x : V, (ZMod.stdAddChar (-Q1 x) : ℂ) *
          (((p : ℂ) ^ m)⁻¹ * ∑ y : Y,
            (ZMod.stdAddChar (dotVec y (B x - (b + L x)) - dotVec y (T2 y)) : ℂ)) := by
      have hsum_split :
          ∑ u : Fin (n + m) → ZMod p, f u * (ZMod.stdAddChar (-(MvPolynomial.eval u ψ)) : ℂ) =
          ∑ x : V, ∑ y : Y,
            (ZMod.stdAddChar (-Q1 x) : ℂ) *
            (ZMod.stdAddChar (dotVec y (B x - (b + L x)) - dotVec y (T2 y)) : ℂ) := by
        refine Eq.trans (Fintype.sum_equiv splitU.symm _ _ (fun _ => rfl)).symm ?_
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        have hsu : splitU (Fin.addCases x y) = (x, y) := splitU.right_inv (x, y)
        have hψxy : MvPolynomial.eval (Fin.addCases x y) ψ =
            Q1 x + dotVec y (b + L x) + dotVec y (T2 y) := hψeq x y
        change (ZMod.stdAddChar (dotVec (splitU (Fin.addCases x y)).2 (B (splitU (Fin.addCases x y)).1)) : ℂ) *
            (ZMod.stdAddChar (-(MvPolynomial.eval (Fin.addCases x y) ψ)) : ℂ) = _
        rw [hsu, hψxy, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
        congr 1
        have hdot_sub : dotVec y (B x - (b + L x)) = dotVec y (B x) - dotVec y (b + L x) := by
          rw [sub_eq_add_neg, dotVec_add_right]
          have : dotVec y (-(b + L x)) = -dotVec y (b + L x) := by
            rw [← neg_one_smul (ZMod p) (b + L x), dotVec_smul_right]; ring
          rw [this, sub_eq_add_neg]
        rw [hdot_sub]; ring
      rw [hsum_split, pow_add, mul_inv]
      simp_rw [← Finset.mul_sum]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hrew, norm_mul, norm_inv, norm_pow, Complex.norm_natCast] at hψcorr
    have htri : ‖∑ x : V, (ZMod.stdAddChar (-Q1 x) : ℂ) *
        (((p : ℂ) ^ m)⁻¹ * ∑ y : Y,
          (ZMod.stdAddChar (dotVec y (B x - (b + L x)) - dotVec y (T2 y)) : ℂ))‖ ≤
        ∑ x : V, if B x - (b + L x) ∈ U then Real.sqrt (((p : ℝ) ^ r)⁻¹) else 0 := by
      refine le_trans (norm_sum_le _ _) ?_
      refine Finset.sum_le_sum fun x _ => ?_
      rw [norm_mul, stdAddChar_norm, one_mul, gauss_sum_norm hp T2 hT2sym]
    have hsum_A0 : (∑ x : V, if B x - (b + L x) ∈ U then Real.sqrt (((p : ℝ) ^ r)⁻¹) else 0) =
        (A0.card : ℝ) * Real.sqrt (((p : ℝ) ^ r)⁻¹) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    calc ε ≤ ((p : ℝ) ^ n)⁻¹ * ((A0.card : ℝ) * Real.sqrt (((p : ℝ) ^ r)⁻¹)) := by
          rw [← hsum_A0]
          exact le_trans hψcorr (mul_le_mul_of_nonneg_left htri (by positivity))
      _ = ((A0.card : ℝ) / (p : ℝ) ^ n) * Real.sqrt (((p : ℝ) ^ r)⁻¹) := by ring
  -- Deduce bounds on |U| = p^r and |A0|
  have hA0_le : (A0.card : ℝ) / (p : ℝ) ^ n ≤ 1 := by
    rw [div_le_one (by positivity)]
    have h1 : A0.card ≤ Fintype.card V := Finset.card_le_univ A0
    have h2 : (Fintype.card V : ℝ) = (p : ℝ) ^ n := by simp [V, ZMod.card]
    rw [← h2]; exact_mod_cast h1
  have hsqrt_le : Real.sqrt (((p : ℝ) ^ r)⁻¹) ≤ 1 := by
    rw [Real.sqrt_le_one]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hp_ge1)
  have hA0_ge : ε * (Fintype.card V : ℝ) ≤ (A0.card : ℝ) := by
    have h1 : ε ≤ (A0.card : ℝ) / (p : ℝ) ^ n := by
      calc ε ≤ ((A0.card : ℝ) / (p : ℝ) ^ n) * Real.sqrt (((p : ℝ) ^ r)⁻¹) := hcorr_bound
        _ ≤ ((A0.card : ℝ) / (p : ℝ) ^ n) * 1 :=
            mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
        _ = (A0.card : ℝ) / (p : ℝ) ^ n := mul_one _
    have hVcard : (Fintype.card V : ℝ) = (p : ℝ) ^ n := by simp [V, ZMod.card]
    rw [hVcard]
    exact (le_div_iff₀ (by positivity)).mp h1
  have hU_card_bound : ((p : ℝ) ^ r) ≤ ε⁻¹ ^ 2 := by
    have h1 : ε ≤ Real.sqrt (((p : ℝ) ^ r)⁻¹) := by
      calc ε ≤ ((A0.card : ℝ) / (p : ℝ) ^ n) * Real.sqrt (((p : ℝ) ^ r)⁻¹) := hcorr_bound
        _ ≤ 1 * Real.sqrt (((p : ℝ) ^ r)⁻¹) :=
            mul_le_mul_of_nonneg_right hA0_le (Real.sqrt_nonneg _)
        _ = Real.sqrt (((p : ℝ) ^ r)⁻¹) := one_mul _
    have h2 : ε ^ 2 ≤ ((p : ℝ) ^ r)⁻¹ := by
      have := pow_le_pow_left₀ (le_of_lt hε0) h1 2
      rwa [Real.sq_sqrt (by positivity)] at this
    have hmul : ((p : ℝ) ^ r) * ε ^ 2 ≤ 1 := by
      have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ r)
      rwa [mul_inv_cancel₀ (by positivity)] at this
    rw [inv_pow, ← one_div]
    exact (le_div_iff₀ (by positivity)).mpr hmul
  -- Apply Ruzsa covering to A0
  obtain ⟨T, hTcard, hTcov⟩ := ruzsa_disjoint_translates A0 hε0 hA0_ge
  let g : V → Y := fun x => B x - (b + L x)
  let Ufin : Finset Y := (Finset.univ : Finset ↥U).image Subtype.val
  have hUfin_card : (Ufin.card : ℝ) ≤ ε⁻¹ ^ 2 := by
    have h1 : Ufin.card = Fintype.card ↥U := by
      rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ]
    have h2 : Fintype.card ↥U = p ^ r := by
      convert card_submodule_eq_pow_finrank (p := p) (m := m) U
    rw [h1, h2]
    exact_mod_cast hU_card_bound
  let S0 : Finset Y :=
    ((T.image g) ×ˢ Ufin ×ˢ D' ×ˢ D').image
      (fun z => z.1 + z.2.1 + z.2.2.1 - z.2.2.2)
  refine ⟨L, b, S0, ?_, ?_⟩
  · have hS0_le : (S0.card : ℝ) ≤ (T.card : ℝ) * (Ufin.card : ℝ) * (D'.card : ℝ) * (D'.card : ℝ) := by
      have hnat : S0.card ≤ T.card * Ufin.card * D'.card * D'.card := by
        calc S0.card ≤ ((T.image g) ×ˢ Ufin ×ˢ D' ×ˢ D').card := Finset.card_image_le
          _ = (T.image g).card * (Ufin.card * (D'.card * D'.card)) := by
              simp only [Finset.card_product]
          _ ≤ T.card * (Ufin.card * (D'.card * D'.card)) :=
              Nat.mul_le_mul_right _ Finset.card_image_le
          _ = T.card * Ufin.card * D'.card * D'.card := by ring
      exact_mod_cast hnat
    have hε_inv3 : ε⁻¹ * ε⁻¹ ^ 2 = c⁻¹ ^ 3 * (p : ℝ) ^ ((3 * A / 2) * q') := by
      have hε_inv : ε⁻¹ = c⁻¹ * (p : ℝ) ^ (A * (q' / 2)) := by
        dsimp only [ε, δ]
        rw [mul_inv, ← Real.rpow_mul (le_of_lt hp_pos), ← Real.rpow_neg (le_of_lt hp_pos)]
        congr 2; ring
      rw [hε_inv, mul_pow, ← Real.rpow_natCast ((p : ℝ) ^ (A * (q' / 2))),
        ← Real.rpow_mul (le_of_lt hp_pos)]
      calc c⁻¹ * (p : ℝ) ^ (A * (q' / 2)) * (c⁻¹ ^ 2 * (p : ℝ) ^ (A * (q' / 2) * (2 : ℕ)))
          = (c⁻¹ * c⁻¹ ^ 2) * ((p : ℝ) ^ (A * (q' / 2)) *
              (p : ℝ) ^ (A * (q' / 2) * (2 : ℕ))) := by ring
        _ = c⁻¹ ^ 3 * (p : ℝ) ^ ((3 * A / 2) * q') := by
            rw [← Real.rpow_add hp_pos]
            congr 1
            · ring
            · congr 1; push_cast; ring
    calc (S0.card : ℝ)
        ≤ (T.card : ℝ) * (Ufin.card : ℝ) * (D'.card : ℝ) * (D'.card : ℝ) := hS0_le
      _ ≤ ε⁻¹ * ε⁻¹ ^ 2 * (p : ℝ) ^ q' * (p : ℝ) ^ q' := by
          gcongr
      _ = c⁻¹ ^ 3 * (p : ℝ) ^ ((3 * A / 2) * q') * (p : ℝ) ^ q' * (p : ℝ) ^ q' := by
          rw [hε_inv3]
      _ = c⁻¹ ^ 3 * (p : ℝ) ^ ((3 * A / 2 + 2) * q') := by
          rw [mul_assoc, mul_assoc, ← Real.rpow_add hp_pos, ← Real.rpow_add hp_pos]
          congr 2; ring
  · intro x
    obtain ⟨t, htT, a1, ha1, a2, ha2, hEq⟩ := hTcov x
    have ha1U : g a1 ∈ U := (Finset.mem_filter.mp ha1).2
    have ha2U : g a2 ∈ U := (Finset.mem_filter.mp ha2).2
    have hdiffU : g a2 - g a1 ∈ Ufin := by
      refine Finset.mem_image.mpr ⟨⟨g a2 - g a1, Submodule.sub_mem U ha2U ha1U⟩,
        Finset.mem_univ _, rfl⟩
    have hgx : g x = g t + (g a2 - g a1) + W x a1 - W t a2 := by
      have h1 : g x + g a1 - g (x + a1) = W x a1 - b := by
        dsimp only [g, W]; rw [map_add]; abel
      have h2 : g t + g a2 - g (t + a2) = W t a2 - b := by
        dsimp only [g, W]; rw [map_add]; abel
      rw [hEq] at h1
      calc g x = (g x + g a1 - g (t + a2)) - (g t + g a2 - g (t + a2)) + g t + (g a2 - g a1) := by
            abel
        _ = (W x a1 - b) - (W t a2 - b) + g t + (g a2 - g a1) := by rw [h1, h2]
        _ = g t + (g a2 - g a1) + W x a1 - W t a2 := by abel
    rw [show B x - (b + L x) = g x from rfl, hgx]
    refine Finset.mem_image.mpr ⟨(g t, g a2 - g a1, W x a1, W t a2), ?_, rfl⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem g htT,
      Finset.mem_product.mpr ⟨hdiffU, Finset.mem_product.mpr ⟨hWD' x a1, hWD' t a2⟩⟩⟩

end ExactDefectCover

/-! ### Part 7: Twisted abelian group extension and full `U4Separated` theorem -/

section TwistedAndMain

structure Twist {V M : Type*} (Ztilde : V → V → M) where
  x : V
  g : M

private def twistEquiv {V M : Type*} (Ztilde : V → V → M) : Twist Ztilde ≃ V × M where
  toFun t := (t.x, t.g)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def twistAdd {V M : Type*} [Add V] [Add M] (Ztilde : V → V → M)
    (a b : Twist Ztilde) : Twist Ztilde :=
  ⟨a.x + b.x, a.g + b.g + Ztilde a.x b.x⟩

private def twistZero {V M : Type*} [Zero V] [Zero M] (Ztilde : V → V → M) : Twist Ztilde :=
  ⟨0, 0⟩

private def twistNeg {V M : Type*} [Neg V] [AddGroup M] (Ztilde : V → V → M)
    (a : Twist Ztilde) : Twist Ztilde :=
  ⟨-a.x, -a.g - Ztilde a.x (-a.x)⟩

private def K_sep : ℝ := max 30 (3 + 6 * K_rank)

private lemma K_sep_pos : 0 < K_sep := by
  unfold K_sep; exact lt_of_lt_of_le (by norm_num) (le_max_left _ _)

private def finJoin {α : Type*} {m n : ℕ} (f : Fin m → α) (g : Fin n → α) : Fin (m + n) → α :=
  fun k => if h : k.1 < m then f ⟨k.1, h⟩ else g ⟨k.1 - m, by omega⟩

private lemma finJoin_mem {α : Type*} {m n : ℕ} {P : α → Prop} {f : Fin m → α} {g : Fin n → α}
    (hf : ∀ k, P (f k)) (hg : ∀ k, P (g k)) (k : Fin (m + n)) : P (finJoin f g k) := by
  unfold finJoin; split_ifs with h
  · exact hf _
  · exact hg _

private lemma sum_finJoin_zsmul {M : Type*} [AddCommGroup M] {m n : ℕ}
    (w1 : Fin m → ℤ) (w2 : Fin n → ℤ) (a1 : Fin m → M) (a2 : Fin n → M) :
    ∑ k : Fin (m + n), finJoin w1 w2 k • finJoin a1 a2 k =
      (∑ k : Fin m, w1 k • a1 k) + (∑ k : Fin n, w2 k • a2 k) := by
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    simp only [finJoin, Fin.val_castAdd, k.2, ↓reduceDIte, Fin.eta]
  · refine Finset.sum_congr rfl fun k _ => ?_
    have hlt : ¬ (m + k.1 < m) := by omega
    simp only [finJoin, Fin.val_natAdd, hlt, ↓reduceDIte]
    have hk : (⟨m + k.1 - m, by omega⟩ : Fin n) = k := by ext; simp
    rw [hk]

private lemma separated_to_cocycle {p : ℕ} [Fact p.Prime] {n i j : ℕ}
    (C : (Fin n → ZMod p) → Matrix (Fin i) (Fin j) (ZMod p))
    (D : Finset (Matrix (Fin i) (Fin j) (ZMod p))) (R : ℝ)
    (hR : 0 ≤ R)
    (Z : (Fin n → ZMod p) → (Fin n → ZMod p) → Matrix (Fin i) (Fin j) (ZMod p))
    (hZD : ∀ x y, Z x y ∈ D)
    (hZerr : ∑ x, ∑ y, ((C x + C y - C (x + y) - Z x y).rank : ℝ) ≤ R * ((p : ℝ) ^ n) ^ 2)
    (hsep : ∀ m : ℕ, m ≤ 24 →
      ∀ (a : Fin m → Matrix (Fin i) (Fin j) (ZMod p)) (w : Fin m → ℤ),
        (∀ h, a h ∈ D) → (∀ h, w h = 1 ∨ w h = -1) →
        let z := ∑ h, w h • a h
        z = 0 ∨ 24 * R < (z.rank : ℝ)) :
    ∃ (Ctilde : (Fin n → ZMod p) → Matrix (Fin i) (Fin j) (ZMod p))
      (D3 : Finset (Matrix (Fin i) (Fin j) (ZMod p)))
      (d_off : (Fin n → ZMod p) → Matrix (Fin i) (Fin j) (ZMod p))
      (Ztilde : (Fin n → ZMod p) → (Fin n → ZMod p) → Matrix (Fin i) (Fin j) (ZMod p))
      (D6 : Finset (Matrix (Fin i) (Fin j) (ZMod p))),
      (D3.card : ℝ) ≤ (D.card : ℝ) ^ 3 ∧
      (∀ x, d_off x ∈ D3) ∧
      (∑ x, ((C x - Ctilde x - d_off x).rank : ℝ) ≤ 3 * R * (p : ℝ) ^ n) ∧
      (D6.card : ℝ) ≤ (D.card : ℝ) ^ 6 ∧
      (∀ x y, Ztilde x y ∈ D6) ∧
      (∀ x y, ((Ctilde x + Ctilde y - Ctilde (x + y) - Ztilde x y).rank : ℝ) ≤ 6 * R) ∧
      (∀ x, Ztilde x 0 = 0) ∧
      (∀ y, Ztilde 0 y = 0) ∧
      (∀ x y, Ztilde x y = Ztilde y x) ∧
      (∀ x y z, Ztilde x y + Ztilde (x + y) z = Ztilde x (y + z) + Ztilde y z) := by
  classical
  let V := Fin n → ZMod p
  let M := Matrix (Fin i) (Fin j) (ZMod p)
  let N : ℝ := (p : ℝ) ^ n
  let rk : M → ℝ := fun a => (a.rank : ℝ)
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.Prime.pos Fact.out)
  have hNpos : 0 < N := by positivity
  have hVcard : (Fintype.card V : ℝ) = N := by simp [V, N, ZMod.card]
  have : Nonempty V := Fintype.card_pos_iff.mp Fintype.card_pos
  let E : V → V → M := fun x y => C x + C y - C (x + y) - Z x y
  let φ : V → ℝ := fun v => ∑ t : V, rk (E v t)
  have hφ_sum : ∑ v : V, φ v ≤ R * N ^ 2 := hZerr
  have hu_ex : ∀ x : V, ∃ u : V, φ (x + u) + φ u ≤ 2 * R * N := fun x => by
    apply exists_le_avg (f := fun u : V => φ (x + u) + φ u) (A := 2 * R * N)
    rw [Finset.sum_add_distrib]
    have hsh : ∑ u : V, φ (x + u) = ∑ u : V, φ u :=
      Fintype.sum_equiv (Equiv.addLeft x) (fun u => φ (x + u)) φ (fun _ => rfl)
    rw [hsh, hVcard]
    nlinarith [hφ_sum]
  choose ux hux using hu_ex
  let Ctilde : V → M := fun x => C (x + ux x) - C (ux x)
  have hCtilde0 : Ctilde 0 = 0 := by simp [Ctilde]
  let D3 : Finset M := (D ×ˢ D ×ˢ D).image (fun t => t.1 + t.2.1 - t.2.2)
  have hD3_card : (D3.card : ℝ) ≤ (D.card : ℝ) ^ 3 := by
    have hnat : D3.card ≤ D.card ^ 3 := by
      calc D3.card ≤ (D ×ˢ D ×ˢ D).card := Finset.card_image_le
        _ = D.card * (D.card * D.card) := by simp [Finset.card_product]
        _ = D.card ^ 3 := by ring
    exact_mod_cast hnat
  have hdoff_ex : ∀ x : V, ∃ d : M, d ∈ D3 ∧ rk (C x - Ctilde x - d) * N ≤ φ x + 2 * R * N := by
    intro x
    have havg : ∑ w : V, rk (C x - Ctilde x - (Z x w + Z (ux x) (x + w) - Z (x + ux x) w)) ≤
        ((φ x + 2 * R * N) / N) * (Fintype.card V : ℝ) := by
      rw [hVcard, div_mul_cancel₀ _ (ne_of_gt hNpos)]
      have hpt : ∀ w : V,
          rk (C x - Ctilde x - (Z x w + Z (ux x) (x + w) - Z (x + ux x) w)) ≤
            rk (E x w) + rk (E (ux x) (x + w)) + rk (E (x + ux x) w) := by
        intro w
        have hid : C x - Ctilde x - (Z x w + Z (ux x) (x + w) - Z (x + ux x) w) =
            E x w + E (ux x) (x + w) - E (x + ux x) w := by
          dsimp only [Ctilde, E]
          have h1 : ux x + (x + w) = x + ux x + w := by abel
          rw [h1]; abel
        rw [hid]
        have ha1 := rank_sub_le (E x w + E (ux x) (x + w)) (E (x + ux x) w)
        have ha2 := rank_add_le (E x w) (E (ux x) (x + w))
        have hnat : (E x w + E (ux x) (x + w) - E (x + ux x) w).rank ≤
            (E x w).rank + (E (ux x) (x + w)).rank + (E (x + ux x) w).rank := by omega
        dsimp only [rk]
        exact_mod_cast hnat
      calc ∑ w : V, rk (C x - Ctilde x - (Z x w + Z (ux x) (x + w) - Z (x + ux x) w))
          ≤ ∑ w : V, (rk (E x w) + rk (E (ux x) (x + w)) + rk (E (x + ux x) w)) :=
            Finset.sum_le_sum fun w _ => hpt w
        _ = φ x + (∑ w : V, rk (E (ux x) (x + w))) + φ (x + ux x) := by
            simp only [Finset.sum_add_distrib, φ]
        _ = φ x + φ (ux x) + φ (x + ux x) := by
            congr 1; congr 1
            exact Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun _ => rfl)
        _ ≤ φ x + 2 * R * N := by linarith [hux x]
    obtain ⟨wx, hwx⟩ := exists_le_avg _ havg
    refine ⟨Z x wx + Z (ux x) (x + wx) - Z (x + ux x) wx, ?_, ?_⟩
    · refine Finset.mem_image.mpr ⟨(Z x wx, Z (ux x) (x + wx), Z (x + ux x) wx), ?_, rfl⟩
      exact Finset.mem_product.mpr ⟨hZD _ _, Finset.mem_product.mpr ⟨hZD _ _, hZD _ _⟩⟩
    · exact (le_div_iff₀ hNpos).mp hwx
  choose d_off hd_off_mem hd_off_err using hdoff_ex
  have hd_off_sum : ∑ x : V, rk (C x - Ctilde x - d_off x) ≤ 3 * R * N := by
    have hmul : (∑ x : V, rk (C x - Ctilde x - d_off x)) * N ≤ 3 * R * N ^ 2 := by
      rw [Finset.sum_mul]
      calc ∑ x : V, rk (C x - Ctilde x - d_off x) * N
          ≤ ∑ x : V, (φ x + 2 * R * N) := Finset.sum_le_sum fun x _ => hd_off_err x
        _ = (∑ x : V, φ x) + N * (2 * R * N) := by
            simp [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hVcard]
        _ ≤ R * N ^ 2 + N * (2 * R * N) := by linarith [hφ_sum]
        _ = 3 * R * N ^ 2 := by ring
    nlinarith
  let w6 : Fin 6 → ℤ := ![1, 1, 1, -1, -1, -1]
  have hw6 : ∀ h : Fin 6, w6 h = 1 ∨ w6 h = -1 := by
    intro h; fin_cases h <;> simp [w6]
  have hZtilde_ex : ∀ x y : V, ∃ a6 : Fin 6 → M,
      (∀ h, a6 h ∈ D) ∧
      rk (Ctilde x + Ctilde y - Ctilde (x + y) - ∑ h : Fin 6, w6 h • a6 h) ≤ 6 * R := by
    intro x y
    let a := x + ux x
    let b := ux x
    let c' := y + ux y
    let d := ux y
    let e := x + y + ux (x + y)
    let f' := ux (x + y)
    let a6Of : V → Fin 6 → M := fun w =>
      ![Z a w, Z c' (a + w), Z f' (a + c' + w), Z b w, Z d (b + w), Z e (b + d + w)]
    have havg : ∑ w : V,
        rk (Ctilde x + Ctilde y - Ctilde (x + y) - ∑ h : Fin 6, w6 h • a6Of w h) ≤
        (6 * R) * (Fintype.card V : ℝ) := by
      rw [hVcard]
      have hpt : ∀ w : V,
          rk (Ctilde x + Ctilde y - Ctilde (x + y) - ∑ h : Fin 6, w6 h • a6Of w h) ≤
            rk (E a w) + rk (E c' (a + w)) + rk (E f' (a + c' + w)) +
            rk (E b w) + rk (E d (b + w)) + rk (E e (b + d + w)) := by
        intro w
        have hsum6 : ∑ h : Fin 6, w6 h • a6Of w h =
            Z a w + Z c' (a + w) + Z f' (a + c' + w) - Z b w - Z d (b + w) - Z e (b + d + w) := by
          simp only [Fin.sum_univ_six, w6, a6Of, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val, one_zsmul, neg_smul]
          abel
        have hid : Ctilde x + Ctilde y - Ctilde (x + y) - ∑ h : Fin 6, w6 h • a6Of w h =
            E a w + E c' (a + w) + E f' (a + c' + w) - E b w - E d (b + w) - E e (b + d + w) := by
          rw [hsum6]
          dsimp only [Ctilde, E]
          have hbal : a + c' + f' + w = b + d + e + w := by dsimp only [a, b, c', d, e, f']; abel
          have h1 : c' + (a + w) = a + c' + w := by abel
          have h2 : f' + (a + c' + w) = a + c' + f' + w := by abel
          have h3 : d + (b + w) = b + d + w := by abel
          have h4 : e + (b + d + w) = b + d + e + w := by abel
          rw [h1, h2, h3, h4, hbal]
          dsimp only [a, b, c', d, e, f']
          abel
        rw [hid]
        have r1 := rank_sub_le (E a w + E c' (a + w) + E f' (a + c' + w) - E b w - E d (b + w))
          (E e (b + d + w))
        have r2 := rank_sub_le (E a w + E c' (a + w) + E f' (a + c' + w) - E b w) (E d (b + w))
        have r3 := rank_sub_le (E a w + E c' (a + w) + E f' (a + c' + w)) (E b w)
        have r4 := rank_add_le (E a w + E c' (a + w)) (E f' (a + c' + w))
        have r5 := rank_add_le (E a w) (E c' (a + w))
        have hnat : (E a w + E c' (a + w) + E f' (a + c' + w) - E b w - E d (b + w) -
            E e (b + d + w)).rank ≤
            (E a w).rank + (E c' (a + w)).rank + (E f' (a + c' + w)).rank +
            (E b w).rank + (E d (b + w)).rank + (E e (b + d + w)).rank := by omega
        dsimp only [rk]
        exact_mod_cast hnat
      calc ∑ w : V, rk (Ctilde x + Ctilde y - Ctilde (x + y) - ∑ h : Fin 6, w6 h • a6Of w h)
          ≤ ∑ w : V, (rk (E a w) + rk (E c' (a + w)) + rk (E f' (a + c' + w)) +
              rk (E b w) + rk (E d (b + w)) + rk (E e (b + d + w))) :=
            Finset.sum_le_sum fun w _ => hpt w
        _ = φ a + φ c' + φ f' + φ b + φ d + φ e := by
            simp only [Finset.sum_add_distrib, φ]
            have s1 : ∑ w : V, rk (E c' (a + w)) = ∑ w : V, rk (E c' w) :=
              Fintype.sum_equiv (Equiv.addLeft a) _ _ (fun _ => rfl)
            have s2 : ∑ w : V, rk (E f' (a + c' + w)) = ∑ w : V, rk (E f' w) :=
              Fintype.sum_equiv (Equiv.addLeft (a + c')) _ _ (fun _ => rfl)
            have s3 : ∑ w : V, rk (E d (b + w)) = ∑ w : V, rk (E d w) :=
              Fintype.sum_equiv (Equiv.addLeft b) _ _ (fun _ => rfl)
            have s4 : ∑ w : V, rk (E e (b + d + w)) = ∑ w : V, rk (E e w) :=
              Fintype.sum_equiv (Equiv.addLeft (b + d)) _ _ (fun _ => rfl)
            rw [s1, s2, s3, s4]
        _ ≤ 6 * R * N := by
            dsimp only [a, b, c', d, e, f']
            linarith [hux x, hux y, hux (x + y)]
    obtain ⟨w, hw⟩ := exists_le_avg _ havg
    refine ⟨a6Of w, fun h => ?_, hw⟩
    fin_cases h <;> exact hZD _ _
  choose a6 ha6_mem ha6_err using hZtilde_ex
  let Ztilde : V → V → M := fun x y => ∑ h : Fin 6, w6 h • a6 x y h
  let Etilde : V → V → M := fun x y => Ctilde x + Ctilde y - Ctilde (x + y) - Ztilde x y
  have hEtilde_rk : ∀ x y, rk (Etilde x y) ≤ 6 * R := ha6_err
  let D6 : Finset M :=
    (Fintype.piFinset (fun _ : Fin 6 => D)).image (fun a => ∑ h : Fin 6, w6 h • a h)
  have hZtilde_D6 : ∀ x y, Ztilde x y ∈ D6 := fun x y =>
    Finset.mem_image.mpr ⟨a6 x y, Fintype.mem_piFinset.mpr (ha6_mem x y), rfl⟩
  have hD6_card : (D6.card : ℝ) ≤ (D.card : ℝ) ^ 6 := by
    have hnat : D6.card ≤ D.card ^ 6 := by
      calc D6.card ≤ (Fintype.piFinset (fun _ : Fin 6 => D)).card := Finset.card_image_le
        _ = D.card ^ 6 := by simp [Fintype.card_piFinset]
    exact_mod_cast hnat
  have hsep_zero : ∀ {m : ℕ}, m ≤ 24 → ∀ (a : Fin m → M) (w : Fin m → ℤ),
      (∀ h, a h ∈ D) → (∀ h, w h = 1 ∨ w h = -1) →
      rk (∑ h, w h • a h) ≤ 24 * R → (∑ h, w h • a h) = 0 := by
    intro m hm a w ha hw hrk
    rcases hsep m hm a w ha hw with hz | hgt
    · exact hz
    · linarith
  have hZ00 : Ztilde 0 0 = 0 := by
    apply hsep_zero (by omega : 6 ≤ 24) (a6 0 0) w6 (ha6_mem 0 0) hw6
    have h1 : Etilde 0 0 = -Ztilde 0 0 := by
      dsimp only [Etilde]; rw [add_zero, hCtilde0]; abel
    have h2 : rk (Ztilde 0 0) = rk (Etilde 0 0) := by
      rw [h1]; dsimp only [rk]; rw [rank_neg]
    linarith [hEtilde_rk 0 0]
  have hw6_neg : ∀ h : Fin 6, (-w6 h) = 1 ∨ (-w6 h) = -1 := fun h => by
    rcases hw6 h with h1 | h1 <;> simp [h1]
  have hZsym : ∀ x y, Ztilde x y = Ztilde y x := by
    intro x y
    let a12 : Fin (6 + 6) → M := finJoin (a6 x y) (a6 y x)
    let w12 : Fin (6 + 6) → ℤ := finJoin w6 (fun h => -w6 h)
    have hsum12 : ∑ h : Fin (6 + 6), w12 h • a12 h = Ztilde x y - Ztilde y x := by
      dsimp only [a12, w12]
      rw [sum_finJoin_zsmul]
      simp only [neg_smul, Finset.sum_neg_distrib]
      dsimp only [Ztilde]; abel
    have hzero12 : ∑ h : Fin (6 + 6), w12 h • a12 h = 0 := by
      apply hsep_zero (by omega : 6 + 6 ≤ 24) a12 w12
      · exact finJoin_mem (ha6_mem x y) (ha6_mem y x)
      · exact finJoin_mem (P := fun z : ℤ => z = 1 ∨ z = -1) hw6 hw6_neg
      · rw [hsum12]
        have hid : Ztilde x y - Ztilde y x = Etilde y x - Etilde x y := by
          dsimp only [Etilde]; rw [add_comm (Ctilde y), add_comm y x]; abel
        rw [hid]
        have hle : rk (Etilde y x - Etilde x y) ≤ rk (Etilde y x) + rk (Etilde x y) := by
          dsimp only [rk]; exact_mod_cast rank_sub_le (Etilde y x) (Etilde x y)
        linarith [hEtilde_rk y x, hEtilde_rk x y]
    rw [hsum12] at hzero12
    exact sub_eq_zero.mp hzero12
  have hZcoc : ∀ x y z, Ztilde x y + Ztilde (x + y) z = Ztilde x (y + z) + Ztilde y z := by
    intro x y z
    let a12a : Fin (6 + 6) → M := finJoin (a6 x y) (a6 (x + y) z)
    let w12a : Fin (6 + 6) → ℤ := finJoin w6 w6
    let a12b : Fin (6 + 6) → M := finJoin (a6 x (y + z)) (a6 y z)
    let w12b : Fin (6 + 6) → ℤ := finJoin (fun h => -w6 h) (fun h => -w6 h)
    let a24 : Fin ((6 + 6) + (6 + 6)) → M := finJoin a12a a12b
    let w24 : Fin ((6 + 6) + (6 + 6)) → ℤ := finJoin w12a w12b
    have hsum24 : ∑ h : Fin ((6 + 6) + (6 + 6)), w24 h • a24 h =
        Ztilde x y + Ztilde (x + y) z - Ztilde x (y + z) - Ztilde y z := by
      dsimp only [a24, w24, a12a, w12a, a12b, w12b]
      rw [sum_finJoin_zsmul, sum_finJoin_zsmul, sum_finJoin_zsmul]
      simp only [neg_smul, Finset.sum_neg_distrib]
      dsimp only [Ztilde]; abel
    have hzero24 : ∑ h : Fin ((6 + 6) + (6 + 6)), w24 h • a24 h = 0 := by
      apply hsep_zero (by omega : (6 + 6) + (6 + 6) ≤ 24) a24 w24
      · exact finJoin_mem (finJoin_mem (ha6_mem x y) (ha6_mem (x + y) z))
          (finJoin_mem (ha6_mem x (y + z)) (ha6_mem y z))
      · exact finJoin_mem (P := fun z : ℤ => z = 1 ∨ z = -1)
          (finJoin_mem (P := fun z : ℤ => z = 1 ∨ z = -1) hw6 hw6)
          (finJoin_mem (P := fun z : ℤ => z = 1 ∨ z = -1) hw6_neg hw6_neg)
      · rw [hsum24]
        have hid : Ztilde x y + Ztilde (x + y) z - Ztilde x (y + z) - Ztilde y z =
            Etilde x (y + z) + Etilde y z - Etilde x y - Etilde (x + y) z := by
          dsimp only [Etilde]; rw [add_assoc x y z]; abel
        rw [hid]
        have r1 := rank_sub_le (Etilde x (y + z) + Etilde y z - Etilde x y) (Etilde (x + y) z)
        have r2 := rank_sub_le (Etilde x (y + z) + Etilde y z) (Etilde x y)
        have r3 := rank_add_le (Etilde x (y + z)) (Etilde y z)
        have hnat : (Etilde x (y + z) + Etilde y z - Etilde x y - Etilde (x + y) z).rank ≤
            (Etilde x (y + z)).rank + (Etilde y z).rank + (Etilde x y).rank +
            (Etilde (x + y) z).rank := by omega
        have hle : rk (Etilde x (y + z) + Etilde y z - Etilde x y - Etilde (x + y) z) ≤
            rk (Etilde x (y + z)) + rk (Etilde y z) + rk (Etilde x y) + rk (Etilde (x + y) z) := by
          dsimp only [rk]; exact_mod_cast hnat
        linarith [hEtilde_rk x (y + z), hEtilde_rk y z, hEtilde_rk x y, hEtilde_rk (x + y) z]
    rw [hsum24] at hzero24
    have : Ztilde x y + Ztilde (x + y) z - (Ztilde x (y + z) + Ztilde y z) = 0 := by
      rw [sub_add_eq_sub_sub]; exact hzero24
    exact sub_eq_zero.mp this
  have hZ0r : ∀ x, Ztilde x 0 = 0 := fun x => by
    have h := hZcoc x 0 0
    rw [add_zero, add_zero, hZ00, add_zero] at h
    have h' := congrArg (· - Ztilde x 0) h
    simpa using h'
  have hZ0l : ∀ y, Ztilde 0 y = 0 := fun y => by rw [hZsym, hZ0r]
  exact ⟨Ctilde, D3, d_off, Ztilde, D6, hD3_card, hd_off_mem, hd_off_sum, hD6_card,
    hZtilde_D6, hEtilde_rk, hZ0r, hZ0l, hZsym, hZcoc⟩

private lemma cocycle_to_almost_hom {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) {n i j : ℕ}
    (Ctilde : (Fin n → ZMod p) → Matrix (Fin i) (Fin j) (ZMod p))
    (Ztilde : (Fin n → ZMod p) → (Fin n → ZMod p) → Matrix (Fin i) (Fin j) (ZMod p))
    (D6 : Finset (Matrix (Fin i) (Fin j) (ZMod p))) (R : ℝ)
    (hZtilde_D6 : ∀ x y, Ztilde x y ∈ D6)
    (hEtilde_rk : ∀ x y, ((Ctilde x + Ctilde y - Ctilde (x + y) - Ztilde x y).rank : ℝ) ≤ 6 * R)
    (hZ0r : ∀ x, Ztilde x 0 = 0) (hZ0l : ∀ y, Ztilde 0 y = 0)
    (hZsym : ∀ x y, Ztilde x y = Ztilde y x)
    (hZcoc : ∀ x y z, Ztilde x y + Ztilde (x + y) z = Ztilde x (y + z) + Ztilde y z) :
    ∃ (B : (Fin n → ZMod p) → Matrix (Fin i) (Fin j) (ZMod p))
      (b0 : Matrix (Fin i) (Fin j) (ZMod p))
      (D6' : Finset (Matrix (Fin i) (Fin j) (ZMod p))),
      D6'.Nonempty ∧
      D6'.card ≤ D6.card ∧
      (∀ x y, B x + B y - B (x + y) ∈ D6') ∧
      (∑ x, ((Ctilde x - B x - b0).rank : ℝ) ≤ 6 * K_rank * R * (p : ℝ) ^ n) := by
  classical
  let V := Fin n → ZMod p
  let M := Matrix (Fin i) (Fin j) (ZMod p)
  let N : ℝ := (p : ℝ) ^ n
  let rk : M → ℝ := fun a => (a.rank : ℝ)
  have hVcard : (Fintype.card V : ℝ) = N := by simp [V, N, ZMod.card]
  have : Nonempty M := ⟨0⟩
  let _ : Fintype (Twist Ztilde) := Fintype.ofEquiv (V × M) (twistEquiv Ztilde).symm
  let _ : Add (Twist Ztilde) := ⟨twistAdd Ztilde⟩
  let _ : Zero (Twist Ztilde) := ⟨twistZero Ztilde⟩
  let _ : Neg (Twist Ztilde) := ⟨twistNeg Ztilde⟩
  let _ : AddCommGroup (Twist Ztilde) :=
    { add := twistAdd Ztilde
      zero := twistZero Ztilde
      neg := twistNeg Ztilde
      nsmul := nsmulRec
      zsmul := zsmulRec
      nsmul_zero := fun _ => rfl
      nsmul_succ := fun _ _ => rfl
      zsmul_zero' := fun _ => rfl
      zsmul_succ' := fun _ _ => rfl
      zsmul_neg' := fun _ _ => rfl, add_assoc := fun ⟨x1, g1⟩ ⟨x2, g2⟩ ⟨x3, g3⟩ => by
        change Twist.mk ((x1 + x2) + x3) ((g1 + g2 + Ztilde x1 x2) + g3 + Ztilde (x1 + x2) x3) =
          Twist.mk (x1 + (x2 + x3)) (g1 + (g2 + g3 + Ztilde x2 x3) + Ztilde x1 (x2 + x3))
        refine congrArg₂ Twist.mk (add_assoc x1 x2 x3) ?_
        calc (g1 + g2 + Ztilde x1 x2) + g3 + Ztilde (x1 + x2) x3
            = g1 + g2 + g3 + (Ztilde x1 x2 + Ztilde (x1 + x2) x3) := by abel
          _ = g1 + g2 + g3 + (Ztilde x1 (x2 + x3) + Ztilde x2 x3) := by rw [hZcoc]
          _ = g1 + (g2 + g3 + Ztilde x2 x3) + Ztilde x1 (x2 + x3) := by abel
      zero_add := fun ⟨x, g⟩ => by
        change Twist.mk (0 + x) (0 + g + Ztilde 0 x) = Twist.mk x g
        simp [hZ0l], add_zero := fun ⟨x, g⟩ => by
        change Twist.mk (x + 0) (g + 0 + Ztilde x 0) = Twist.mk x g
        simp [hZ0r], add_comm := fun ⟨x1, g1⟩ ⟨x2, g2⟩ => by
        change Twist.mk (x1 + x2) (g1 + g2 + Ztilde x1 x2) =
          Twist.mk (x2 + x1) (g2 + g1 + Ztilde x2 x1)
        refine congrArg₂ Twist.mk (add_comm x1 x2) ?_
        rw [hZsym x1 x2]; abel
      neg_add_cancel := fun ⟨x, g⟩ => by
        change Twist.mk (-x + x) (-g - Ztilde x (-x) + g + Ztilde (-x) x) = Twist.mk 0 0
        refine congrArg₂ Twist.mk (neg_add_cancel x) ?_
        rw [hZsym (-x) x]; abel }
  let Ftw : Twist Ztilde → M := fun t => Ctilde t.x + t.g
  have hFtw_cob : ∀ a b : Twist Ztilde,
      cob Ftw a b = Ctilde a.x + Ctilde b.x - Ctilde (a.x + b.x) - Ztilde a.x b.x := fun a b => by
    dsimp only [cob, Ftw]
    change (Ctilde a.x + a.g) + (Ctilde b.x + b.g) -
      (Ctilde (a.x + b.x) + (a.g + b.g + Ztilde a.x b.x)) = _
    abel
  obtain ⟨Φ, hΦ⟩ := mean_rank_stability hp Ftw
  have hTw_card : (Fintype.card (Twist Ztilde) : ℝ) = N * (Fintype.card M : ℝ) := by
    have hnat : Fintype.card (Twist Ztilde) = Fintype.card V * Fintype.card M := by
      rw [Fintype.card_congr (twistEquiv Ztilde), Fintype.card_prod]
    rw [hnat, Nat.cast_mul, hVcard]
  have hFtw_def : ∑ a : Twist Ztilde, ∑ b : Twist Ztilde, rk (cob Ftw a b) ≤
      6 * R * (Fintype.card (Twist Ztilde) : ℝ) ^ 2 := by
    calc ∑ a : Twist Ztilde, ∑ b : Twist Ztilde, rk (cob Ftw a b)
        ≤ ∑ _a : Twist Ztilde, ∑ _b : Twist Ztilde, (6 * R) :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => by
            rw [hFtw_cob]; exact hEtilde_rk a.x b.x
      _ = 6 * R * (Fintype.card (Twist Ztilde) : ℝ) ^ 2 := by
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hΦ_err : ∑ t : Twist Ztilde, rk (Ftw t - Φ t) ≤
      6 * K_rank * R * (Fintype.card (Twist Ztilde) : ℝ) := by
    have hTpos : (0 : ℝ) < (Fintype.card (Twist Ztilde) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    have hKpos := le_of_lt K_rank_pos
    have h1 : (Fintype.card (Twist Ztilde) : ℝ) * ∑ t : Twist Ztilde, rk (Ftw t - Φ t) ≤
        K_rank * (6 * R * (Fintype.card (Twist Ztilde) : ℝ) ^ 2) :=
      le_trans hΦ (mul_le_mul_of_nonneg_left hFtw_def hKpos)
    nlinarith
  let B : V → M := fun x => Φ ⟨x, 0⟩
  let T : M → M := fun g => Φ ⟨0, g⟩
  have hΦ_split : ∀ (x : V) (g : M), Φ ⟨x, g⟩ = B x + T g := fun x g => by
    have hadd : (⟨x, g⟩ : Twist Ztilde) = ⟨x, 0⟩ + ⟨0, g⟩ := by
      change (⟨x, g⟩ : Twist Ztilde) = ⟨x + 0, 0 + g + Ztilde x 0⟩
      simp [hZ0r]
    rw [hadd, map_add]
  have hB_def : ∀ x y : V, B x + B y - B (x + y) = T (Ztilde x y) := fun x y => by
    have hadd : (⟨x, 0⟩ : Twist Ztilde) + ⟨y, 0⟩ = ⟨x + y, 0⟩ + ⟨0, Ztilde x y⟩ := by
      change (⟨x + y, 0 + 0 + Ztilde x y⟩ : Twist Ztilde) =
        ⟨x + y + 0, 0 + Ztilde x y + Ztilde (x + y) 0⟩
      simp [hZ0r]
    have hmap := congr_arg Φ hadd
    rw [map_add, map_add] at hmap
    dsimp only [B, T]
    calc Φ ⟨x, 0⟩ + Φ ⟨y, 0⟩ - Φ ⟨x + y, 0⟩
        = (Φ ⟨x + y, 0⟩ + Φ ⟨0, Ztilde x y⟩) - Φ ⟨x + y, 0⟩ := by rw [hmap]
      _ = Φ ⟨0, Ztilde x y⟩ := by abel
  have hg0_ex : ∃ g0 : M, ∑ x : V, rk (Ctilde x - B x + (g0 - T g0)) ≤ 6 * K_rank * R * N := by
    apply exists_le_avg (f := fun g : M => ∑ x : V, rk (Ctilde x - B x + (g - T g)))
      (A := 6 * K_rank * R * N)
    have hsum_eq : ∑ g : M, ∑ x : V, rk (Ctilde x - B x + (g - T g)) =
        ∑ t : Twist Ztilde, rk (Ftw t - Φ t) := by
      rw [Finset.sum_comm]
      trans ∑ p : V × M, rk (Ctilde p.1 - B p.1 + (p.2 - T p.2))
      · exact (Fintype.sum_prod_type (fun p : V × M => rk (Ctilde p.1 - B p.1 + (p.2 - T p.2)))).symm
      · refine Fintype.sum_equiv (twistEquiv Ztilde).symm _ _ fun ⟨x, g⟩ => ?_
        dsimp only [twistEquiv, Equiv.coe_fn_symm_mk, Ftw]
        rw [hΦ_split]
        congr 2; abel
    rw [hsum_eq]
    rw [hTw_card] at hΦ_err
    linarith
  obtain ⟨g0, hg0⟩ := hg0_ex
  let b0 : M := -(g0 - T g0)
  have hCtilde_B : ∑ x : V, rk (Ctilde x - B x - b0) ≤ 6 * K_rank * R * N := by
    have : ∀ x, Ctilde x - B x - b0 = Ctilde x - B x + (g0 - T g0) := fun x => by
      dsimp only [b0]; abel
    simp_rw [this]; exact hg0
  refine ⟨B, b0, D6.image T, ⟨T (Ztilde 0 0), Finset.mem_image_of_mem T (hZtilde_D6 0 0)⟩,
    Finset.card_image_le, ?_, hCtilde_B⟩
  intro x y
  rw [hB_def x y]
  exact Finset.mem_image_of_mem T (hZtilde_D6 x y)

lemma u4_separated_main :
    ∃ K : ℝ, 0 < K ∧
    ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
    ∀ A c : ℝ, 1 ≤ A → 0 < c → c ≤ 1 →
    U3Hyp p A c →
    ∀ n : ℕ,
    let V := Fin n → ZMod p
    let N := (p : ℝ)^n
    ∀ i j : ℕ,
    let M := Matrix (Fin i) (Fin j) (ZMod p)
    let rk := fun a : M => (Matrix.rank a : ℝ)
    ∀ (C : V → M) (D : Finset M) (q R : ℝ), D.Nonempty → 0 ≤ q → 0 ≤ R →
    (D.card : ℝ) ≤ (p : ℝ)^q →
    (∃ Z : V → V → M, (∀ x y, Z x y ∈ D) ∧
     (∑ x, ∑ y, rk (C x + C y - C (x + y) - Z x y)) ≤ R * N^2) →
    (∀ m : ℕ, m ≤ 24 → ∀ (a : Fin m → M) (w : Fin m → ℤ),
      (∀ h, a h ∈ D) → (∀ h, w h = 1 ∨ w h = -1) →
      let z := ∑ h, w h • a h
      z = 0 ∨ 24 * R < rk z) →
    ∃ (L : V →ₗ[ZMod p] M) (b : M) (S : Finset M) (u : V → M),
      (S.card : ℝ) ≤ (p : ℝ)^(K * (A * (1+q) + Real.log (1/c) / Real.log p)) ∧
      (∀ x, u x ∈ S) ∧ (∑ x, rk (C x - (b + L x) - u x)) ≤ K * R * N := by
  classical
  refine ⟨K_sep, K_sep_pos, ?_⟩
  intro p _ hp A c hA hc0 hc1 hU3 n V N i j M rk C D q R _hDne hq hR hDcard hZex hsep
  rcases hZex with ⟨Z, hZD, hZerr⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (show 1 < p by omega)
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos hp_gt1
  have hNpos : 0 < N := by positivity
  obtain ⟨Ctilde, D3, d_off, Ztilde, D6, hD3_card, hd_off_mem, hd_off_sum,
    hD6_card, hZtilde_D6, hEtilde_rk, hZ0r, hZ0l, hZsym, hZcoc⟩ :=
    separated_to_cocycle C D R hR Z hZD hZerr hsep
  obtain ⟨B, b0, D6', hD6'ne, hD6'le, hB_D6', hCtilde_B⟩ :=
    cocycle_to_almost_hom hp Ctilde Ztilde D6 R hZtilde_D6 hEtilde_rk hZ0r hZ0l hZsym hZcoc
  let eM : M ≃ₗ[ZMod p] (Fin (i * j) → ZMod p) :=
    { toFun := fun A k => A (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun v r c => v (finProdFinEquiv (r, c))
      left_inv := fun A => by ext r c; simp
      right_inv := fun v => by ext k; exact congrArg v (finProdFinEquiv.apply_symm_apply k) }
  let D' : Finset (Fin (i * j) → ZMod p) := D6'.image eM
  have hD'ne : D'.Nonempty := hD6'ne.image eM
  have hD'card : (D'.card : ℝ) ≤ (p : ℝ) ^ (6 * q) := by
    have h1 : (D'.card : ℝ) ≤ (D.card : ℝ) ^ 6 := by
      have hnat : D'.card ≤ D6.card := le_trans Finset.card_image_le hD6'le
      exact le_trans (by exact_mod_cast hnat) hD6_card
    calc (D'.card : ℝ) ≤ (D.card : ℝ) ^ 6 := h1
      _ ≤ ((p : ℝ) ^ q) ^ 6 := pow_le_pow_left₀ (Nat.cast_nonneg _) hDcard 6
      _ = (p : ℝ) ^ (6 * q) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hp_pos)]
          congr 1; push_cast; ring
  have hBeM_def : ∀ x y : V, eM (B x) + eM (B y) - eM (B (x + y)) ∈ D' := fun x y => by
    rw [← map_add, ← map_sub]
    exact Finset.mem_image_of_mem eM (hB_D6' x y)
  obtain ⟨Lvec, bvec, S0vec, hS0card, hS0cov⟩ :=
    exact_defect_cover hp hA hc0 hU3 (fun x => eM (B x)) D' hD'ne (6 * q) (by linarith)
      hD'card hBeM_def
  let L : V →ₗ[ZMod p] M := eM.symm.toLinearMap.comp Lvec
  let b : M := eM.symm bvec + b0
  let S0 : Finset M := S0vec.image eM.symm
  let S : Finset M := (S0 ×ˢ D3).image (fun z => z.1 + z.2)
  let u : V → M := fun x => (B x - (eM.symm bvec + L x)) + d_off x
  refine ⟨L, b, S, u, ?_, ?_, ?_⟩
  · have hS_le : (S.card : ℝ) ≤ (S0vec.card : ℝ) * (D3.card : ℝ) := by
      have hnat : S.card ≤ S0vec.card * D3.card := by
        calc S.card ≤ (S0 ×ˢ D3).card := Finset.card_image_le
          _ = S0.card * D3.card := Finset.card_product _ _
          _ ≤ S0vec.card * D3.card := Nat.mul_le_mul_right _ Finset.card_image_le
      exact_mod_cast hnat
    have hD3_p : (D3.card : ℝ) ≤ (p : ℝ) ^ (3 * q) := by
      calc (D3.card : ℝ) ≤ (D.card : ℝ) ^ 3 := hD3_card
        _ ≤ ((p : ℝ) ^ q) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hDcard 3
        _ = (p : ℝ) ^ (3 * q) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hp_pos)]
            congr 1; push_cast; ring
    have hc_rpow : c⁻¹ ^ 3 = (p : ℝ) ^ (3 * (Real.log (1 / c) / Real.log (p : ℝ))) := by
      have hc1_eq : c⁻¹ = 1 / c := (one_div c).symm
      rw [hc1_eq, ← Real.rpow_natCast]
      have h1c_pos : 0 < 1 / c := by positivity
      rw [Real.rpow_def_of_pos h1c_pos, Real.rpow_def_of_pos hp_pos]
      congr 1
      have hne : Real.log (p : ℝ) ≠ 0 := ne_of_gt hlogp_pos
      push_cast; field_simp [hne]
    have hprod : c⁻¹ ^ 3 * (p : ℝ) ^ ((3 * A / 2 + 2) * (6 * q)) * (p : ℝ) ^ (3 * q) =
        (p : ℝ) ^ (9 * A * q + 15 * q + 3 * (Real.log (1 / c) / Real.log (p : ℝ))) := by
      rw [hc_rpow, ← Real.rpow_add hp_pos, ← Real.rpow_add hp_pos]
      congr 1; ring
    have hexp_le : 9 * A * q + 15 * q + 3 * (Real.log (1 / c) / Real.log (p : ℝ)) ≤
        K_sep * (A * (1 + q) + Real.log (1 / c) / Real.log (p : ℝ)) := by
      have hlog_nonneg : 0 ≤ Real.log (1 / c) / Real.log (p : ℝ) := by
        apply div_nonneg
        · exact Real.log_nonneg ((one_le_div hc0).mpr hc1)
        · exact le_of_lt hlogp_pos
      have hK30 : (30 : ℝ) ≤ K_sep := le_max_left _ _
      have hAq : 15 * q ≤ 15 * A * q := by nlinarith
      have h1 : 9 * A * q + 15 * q ≤ 30 * (A * (1 + q)) := by nlinarith
      have h2 : 30 * (A * (1 + q) + Real.log (1 / c) / Real.log (p : ℝ)) ≤
          K_sep * (A * (1 + q) + Real.log (1 / c) / Real.log (p : ℝ)) :=
        mul_le_mul_of_nonneg_right hK30 (by positivity)
      linarith
    calc (S.card : ℝ)
        ≤ (S0vec.card : ℝ) * (D3.card : ℝ) := hS_le
      _ ≤ (c⁻¹ ^ 3 * (p : ℝ) ^ ((3 * A / 2 + 2) * (6 * q))) * (p : ℝ) ^ (3 * q) :=
          mul_le_mul hS0card hD3_p (Nat.cast_nonneg _) (by positivity)
      _ = (p : ℝ) ^ (9 * A * q + 15 * q + 3 * (Real.log (1 / c) / Real.log (p : ℝ))) := hprod
      _ ≤ (p : ℝ) ^ (K_sep * (A * (1 + q) + Real.log (1 / c) / Real.log (p : ℝ))) :=
          Real.rpow_le_rpow_of_exponent_le (le_of_lt hp_gt1) hexp_le
  · intro x
    have hxS0 : B x - (eM.symm bvec + L x) ∈ S0 := by
      refine Finset.mem_image.mpr ⟨eM (B x) - (bvec + Lvec x), hS0cov x, ?_⟩
      simp [L]
    exact Finset.mem_image.mpr ⟨(B x - (eM.symm bvec + L x), d_off x),
      Finset.mem_product.mpr ⟨hxS0, hd_off_mem x⟩, rfl⟩
  · have hpt : ∀ x : V,
        rk (C x - (b + L x) - u x) ≤
          rk (C x - Ctilde x - d_off x) + rk (Ctilde x - B x - b0) := fun x => by
      have hid : C x - (b + L x) - u x = (C x - Ctilde x - d_off x) + (Ctilde x - B x - b0) := by
        dsimp only [b, u]; abel
      rw [hid]
      dsimp only [rk]
      exact_mod_cast rank_add_le _ _
    have hK_ge : 3 + 6 * K_rank ≤ K_sep := le_max_right _ _
    have hRN : 0 ≤ R * N := mul_nonneg hR (le_of_lt hNpos)
    calc ∑ x : V, rk (C x - (b + L x) - u x)
        ≤ ∑ x : V, (rk (C x - Ctilde x - d_off x) + rk (Ctilde x - B x - b0)) :=
          Finset.sum_le_sum fun x _ => hpt x
      _ = (∑ x : V, rk (C x - Ctilde x - d_off x)) + (∑ x : V, rk (Ctilde x - B x - b0)) :=
          Finset.sum_add_distrib
      _ ≤ 3 * R * N + 6 * K_rank * R * N := add_le_add hd_off_sum hCtilde_B
      _ = (3 + 6 * K_rank) * (R * N) := by ring
      _ ≤ K_sep * (R * N) := mul_le_mul_of_nonneg_right hK_ge hRN
      _ = K_sep * R * N := by ring

end TwistedAndMain

end
end BenGreenU4SeparatedMain

theorem Conjectures.BenGreen.U4Separated : (by
  classical
  exact
    ∃ K : ℝ, 0 < K ∧
    ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
    ∀ A c : ℝ, 1 ≤ A → 0 < c → c ≤ 1 →
    (∀ n : ℕ,
    let V := Fin n → ZMod p
    let _N := (p : ℝ)^n
    ∀ f : V → ℂ, (∀ x, ‖f x‖ ≤ 1) →
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    let D := fun h : Fin (2+1) → V => (List.ofFn h).foldr (fun u g x => g x * star (g (x+u))) f
    δ^(2^(2+1) : ℕ) ≤ ((((p : ℂ)^(n))^(2+2 : ℕ))⁻¹ * ∑ x : V, ∑ h : Fin (2+1) → V, D h x).re →
    ∃ ψ : MvPolynomial (Fin n) (ZMod p), ψ.totalDegree ≤ 2 ∧
    c * δ^A ≤ ‖((p : ℂ)^n)⁻¹ * ∑ x : V, f x * ZMod.stdAddChar (-(MvPolynomial.eval x ψ))‖) →
    ∀ n : ℕ,
    let V := Fin n → ZMod p
    let N := (p : ℝ)^n
    ∀ i j : ℕ,
    let M := Matrix (Fin i) (Fin j) (ZMod p)
    let rk := fun a : M => (Matrix.rank a : ℝ)
    ∀ (C : V → M) (D : Finset M) (q R : ℝ), D.Nonempty → 0 ≤ q → 0 ≤ R →
    (D.card : ℝ) ≤ (p : ℝ)^q →
    (∃ Z : V → V → M, (∀ x y, Z x y ∈ D) ∧
     (∑ x, ∑ y, rk (C x + C y - C (x + y) - Z x y)) ≤ R * N^2) →
    (∀ m : ℕ, m ≤ 24 → ∀ (a : Fin m → M) (w : Fin m → ℤ),
      (∀ h, a h ∈ D) → (∀ h, w h = 1 ∨ w h = -1) →
      let z := ∑ h, w h • a h
      z = 0 ∨ 24 * R < rk z) →
    ∃ (L : V →ₗ[ZMod p] M) (b : M) (S : Finset M) (u : V → M),
      (S.card : ℝ) ≤ (p : ℝ)^(K * (A * (1+q) + Real.log (1/c) / Real.log p)) ∧
      (∀ x, u x ∈ S) ∧ (∑ x, rk (C x - (b + L x) - u x)) ≤ K * R * N) :=
  BenGreenU4SeparatedMain.u4_separated_main
