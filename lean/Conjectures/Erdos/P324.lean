import Conjectures.Erdos.P324.CurveEstimates

/-
Erdős 324. A Sidon polynomial for the positive translate of the natural numbers.

The collision argument and the arithmetic and cancellation lemmas are
adapted from Max Guillabert, CRX, December 2026, with Codex and Claude.
https://github.com/max-otc/crx-erdos-324/tree/88814f819446d016ece51f2f0fff2574a54f7877
https://github.com/max-otc/crx-erdos-324/blob/88814f819446d016ece51f2f0fff2574a54f7877/README.md
https://github.com/max-otc/crx-erdos-324/blob/88814f819446d016ece51f2f0fff2574a54f7877/LICENSE
Earlier contributions include Cornelissen, Poonen and the reduction by
D. Adkins, and work discussed in the repository above.
The target formulation is from the Formal Conjectures Authors.

The arithmetic, linear forms and function field developments are from
OpenAI math, Apache License, Version 2.0
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI
https://github.com/max-otc/crx-erdos-324/blob/88814f819446d016ece51f2f0fff2574a54f7877/OAI/PATCHES.md
Shared arithmetic code also uses the 4.36.0 port at
https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/4c30c74f242f249bc362662202547678ec81e5d3/lean/Conjectures/Goldbach/OaiDec12B01AbcVariantsLtConstantMul
https://www.apache.org/licenses/LICENSE-2.0
Distributed on an AS IS basis, without warranties or conditions of any kind.

This version uses a direct specialization to the four-term estimate
needed for Sidon powers. Start with the exceptional polynomial at
coefficient two. Enlarge the coefficient past its total degree and
handle the irreducible factors by induction. A component through a
point with no cancelling pair has at least three marks, so the
sufficient degree condition holds regardless of its genus. This avoids
the minimality and effective classification of the exceptional locus.
The proof is regrouped and adapted to 4.36.0 with explicit instances,
elementary homogeneous scaling and ordinary arithmetic arguments.
-/

-- FourPowers
noncomputable section
section
open scoped Polynomial
open Height
namespace Erdos324
def FourPowerBound : Prop :=
  ∃ B C : ℝ, ∀ (n : ℕ), n ≠ 0 → ∀ y : Fin 4 → ℚ, (∀ i, y i ≠ 0) →
    ∑ i, (y i) ^ n = 0 → (∀ i : Fin 4, i ≠ 0 → y 0 ^ n + y i ^ n ≠ 0) →
      n * logHeight y ≤ B * logHeight y + C
lemma log_two_le_logHeight (y : Fin 4 → ℤ) (hy : Function.Injective y) :
    Real.log 2 ≤ logHeight (((↑) : ℤ → ℚ) ∘ y) := by
  obtain ⟨y', hy', hg'⟩ := Finset.extract_gcd y Finset.univ_nonempty
  have hy'' : ∀ i, y i = Finset.univ.gcd y * y' i := fun i => hy' i (Finset.mem_univ i)
  have hg0 : Finset.univ.gcd y ≠ 0 := by
    intro h
    have h01 : y 0 = y 1 := by rw [hy'' 0, hy'' 1, h, zero_mul, zero_mul]
    exact absurd (hy h01) (by decide)
  have hsmul : ((↑) : ℤ → ℚ) ∘ y = ((Finset.univ.gcd y : ℤ) : ℚ) • (((↑) : ℤ → ℚ) ∘ y') := by
    funext i
    simp [hy'' i]
  have hinj : Function.Injective y' := by
    intro i j hij
    apply hy
    rw [hy'' i, hy'' j, hij]
  rw [hsmul, logHeight_eq_log_mulHeight, mulHeight_smul_eq_mulHeight _ (by exact_mod_cast hg0),
    Rat.mulHeight_eq_max_abs_of_gcd_eq_one hg']
  have h2 : (2 : ℤ) ≤ ⨆ i, |y' i| := by
    by_contra hlt
    push Not at hlt
    have hb : ∀ i, |y' i| ≤ 1 := fun i =>
      Int.lt_add_one_iff.mp (lt_of_le_of_lt (le_ciSup (f := fun i => |y' i|) (Set.finite_range _).bddAbove i) hlt)
    have n01 : y' 0 ≠ y' 1 := fun h => absurd (hinj h) (by decide)
    have n02 : y' 0 ≠ y' 2 := fun h => absurd (hinj h) (by decide)
    have n03 : y' 0 ≠ y' 3 := fun h => absurd (hinj h) (by decide)
    have n12 : y' 1 ≠ y' 2 := fun h => absurd (hinj h) (by decide)
    have n13 : y' 1 ≠ y' 3 := fun h => absurd (hinj h) (by decide)
    have n23 : y' 2 ≠ y' 3 := fun h => absurd (hinj h) (by decide)
    have b0 := abs_le.mp (hb 0)
    have b1 := abs_le.mp (hb 1)
    have b2 := abs_le.mp (hb 2)
    have b3 := abs_le.mp (hb 3)
    omega
  exact Real.log_le_log (by norm_num) (by exact_mod_cast h2)
theorem of_four_power_bound (h : FourPowerBound) :
    ∃ f : ℤ[X], {(a, b) : ℕ × ℕ | a < b}.InjOn fun (a, b) => f.eval (a : ℤ) + f.eval (b : ℤ) := by
  obtain ⟨B, C, hB⟩ := h
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨k, hk⟩ := exists_nat_gt (max B (B + C / Real.log 2))
  let n := 2 * k + 1
  have hn : n ≠ 0 := by unfold n; omega
  have ho : Odd n := ⟨k, rfl⟩
  have hkn : (k : ℝ) ≤ n := by exact_mod_cast (show k ≤ n by unfold n; omega)
  have hbn := (max_lt_iff.mp hk).1.trans_le hkn
  have hcn : C < ((n : ℝ) - B) * Real.log 2 := by
    rw [← div_lt_iff₀ hl]
    linarith [(max_lt_iff.mp hk).2]
  refine ⟨(Polynomial.X + 1) ^ n, ?_⟩
  rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd heq
  change a < b at hab
  change c < d at hcd
  simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one] at heq
  by_contra hne
  have hnat : (a + 1) ^ n + (b + 1) ^ n = (c + 1) ^ n + (d + 1) ^ n := by exact_mod_cast heq
  have hpow : Function.Injective (fun m : ℕ => m ^ n) := Nat.pow_left_injective hn
  have hac : (a + 1) ^ n ≠ (c + 1) ^ n := by
    intro he
    have := hpow he
    have := hpow (show (b+1)^n = (d+1)^n by omega)
    exact hne (Prod.ext (show a = c by omega) (show b = d by omega))
  have had : (a + 1) ^ n ≠ (d + 1) ^ n := by
    intro he
    have := hpow he
    have := hpow (show (b+1)^n = (c+1)^n by omega)
    omega
  let y : Fin 4 → ℚ := ![a + 1, b + 1, -(c + 1), -(d + 1)]
  have hy : ∀ i, y i ≠ 0 := by
    intro i
    fin_cases i
    · exact ne_of_gt (show (0 : ℚ) < a + 1 by positivity)
    · exact ne_of_gt (show (0 : ℚ) < b + 1 by positivity)
    · exact neg_ne_zero.mpr (ne_of_gt (show (0 : ℚ) < c + 1 by positivity))
    · exact neg_ne_zero.mpr (ne_of_gt (show (0 : ℚ) < d + 1 by positivity))
  have hsum : ∑ i, y i ^ n = 0 := by
    rw [Fin.sum_univ_four]
    simp only [y, Matrix.cons_val, ho.neg_pow]
    have hh : ((a:ℚ)+1)^n + ((b:ℚ)+1)^n = ((c:ℚ)+1)^n + ((d:ℚ)+1)^n := by exact_mod_cast hnat
    linarith
  have hoff : ∀ i : Fin 4, i ≠ 0 → y 0 ^ n + y i ^ n ≠ 0 := by
    intro i hi
    fin_cases i
    · exact (hi rfl).elim
    · change ((a:ℚ)+1)^n + ((b:ℚ)+1)^n ≠ 0
      positivity
    · change ((a:ℚ)+1)^n + (-((c:ℚ)+1))^n ≠ 0
      rw [ho.neg_pow, ← sub_eq_add_neg, sub_ne_zero]
      exact_mod_cast hac
    · change ((a:ℚ)+1)^n + (-((d:ℚ)+1))^n ≠ 0
      rw [ho.neg_pow, ← sub_eq_add_neg, sub_ne_zero]
      exact_mod_cast had
  let z : Fin 4 → ℤ := ![a + 1, b + 1, -(c + 1), -(d + 1)]
  have hiz : Function.Injective z := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [z] at hij ⊢ <;> omega
  have hlow := log_two_le_logHeight _ hiz
  have he : ((↑) : ℤ → ℚ) ∘ z = y := by funext i; fin_cases i <;> simp [z, y]
  rw [he] at hlow
  have hh := hB n hn y hy hsum hoff
  nlinarith [mul_le_mul_of_nonneg_left hlow (sub_nonneg.mpr hbn.le)]
end Erdos324
end
end

-- FourOffLines
noncomputable section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.Four
open MvPolynomial
local instance localDivisorTheory : DivisorTheory := FunctionField.divisorTheory
variable {F : Type} [Field F] [Algebra K F] [IsCurve F]
private lemma zero_at_other {P Q : Place F} {x : F}
    (hs : ∀ R : Place F, R.ord x ≠ 0 → R = P ∨ R = Q)
    (hx : Q.ord x < 0) : 0 < P.ord x := by
  obtain ⟨R, hr⟩ := (Q.nonconstant_of_ord_ne hx.ne).exists_zero
  rcases hs R hr.ne' with rfl | rfl
  · exact hr
  · exact (not_lt_of_ge hr.le hx).elim
private lemma pair_order {P Q : Place F} {x y z : F}
    (hsupp : ∀ R : Place F, R.ord y ≠ 0 → R = P ∨ R = Q)
    (hz : ∀ R : Place F, R.ord z ≠ 0 → R = P ∨ R = Q)
    (h : 1 + z = -(x + y)) (hne : 1 + z ≠ 0)
    (hx : 0 < P.ord x) : 0 ≤ Q.ord y := by
  by_contra! hy
  have sy : 0 < P.ord y := zero_at_other hsupp hy
  have nz : x + y ≠ 0 := by rw [h, neg_ne_zero] at hne; exact hne
  have hs : 0 < P.ord (1 + z) := by
    rw [h, P.ord_neg]
    exact (lt_min hx sy).trans_le (P.min_ord_le nz)
  have hzero : P.ord z = 0 := by
    have h1 : 1 + z - 1 ≠ 0 := by
      intro he
      have := sub_eq_zero.mp he
      rw [this, P.ord_one] at hs
      omega
    have ht := P.min_ord_sub_le h1
    rw [add_sub_cancel_left, P.ord_one] at ht
    have hu := P.min_ord_le hne
    rw [P.ord_one] at hu
    by_contra hne'
    have hh := P.ord_add_of_lt (one_ne_zero : (1 : F) ≠ 0)
      (show P.ord 1 < P.ord z by rw [P.ord_one]; omega)
    rw [hh, P.ord_one] at hs
    omega
  obtain ⟨R, hr⟩ := (P.nonconstant_of_ord_ne hs.ne').exists_pole
  have hb := R.min_ord_le hne
  rw [R.ord_one] at hb
  have hn : R.ord z < 0 := by omega
  rcases hz R hn.ne with hR | hR
  · rw [hR, hzero] at hn
    omega
  · rw [hR] at hn
    have := zero_at_other hz hn
    omega
private lemma three_units {x y z : F}
    (hm : ∀ P Q : Place F, 0 < P.ord x → Q.ord x < 0 →
      ∀ R : Place F, R.ord y ≠ 0 ∨ R.ord z ≠ 0 → R = P ∨ R = Q)
    (h : 1 + x + y + z = 0) (hy : 1 + y ≠ 0) (hz : 1 + z ≠ 0) :
    ¬Nonconstant x := by
  intro hx
  obtain ⟨P, hp⟩ := hx.exists_zero
  obtain ⟨Q, hq⟩ := hx.exists_pole
  have sy := fun R hR => hm P Q hp hq R (Or.inl hR)
  have sz := fun R hR => hm P Q hp hq R (Or.inr hR)
  have qy := pair_order sy sz (show 1 + z = -(x + y) by linear_combination h) hz hp
  have qz := pair_order sz sy (show 1 + y = -(x + z) by linear_combination h) hy hp
  have nz : 1 + y + z ≠ 0 := by
    rw [show 1 + y + z = -x by linear_combination h]
    exact neg_ne_zero.mpr hx.ne_zero
  have h1 := Q.min_ord_le hy
  rw [Q.ord_one] at h1
  have h2 := Q.min_ord_le nz
  rw [show 1 + y + z = -x by linear_combination h, Q.ord_neg] at h2
  omega
private lemma curve_cancel (s : Curve) (h : s.r ≤ 2) :
    ∃ i : Fin 4, i ≠ 0 ∧ 1 + s.f i = 0 := by
  by_contra! hoff
  have h0 : s.f 0 = 1 := rfl
  have hm (i : Fin 4) (P : Place s.Fn) (hp : P.ord (s.f i) ≠ 0) : P ∈ marks s.f :=
    ⟨i, 0, by rwa [h0, P.ord_one]⟩
  have aux (i j k : Fin 4) (P Q : Place s.Fn) (hp : 0 < P.ord (s.f i))
      (hq : Q.ord (s.f i) < 0) (R : Place s.Fn)
      (hr : R.ord (s.f j) ≠ 0 ∨ R.ord (s.f k) ≠ 0) : R = P ∨ R = Q := by
    have hn : P ≠ Q := by rintro rfl; omega
    have sub : ({P, Q} : Set (Place s.Fn)) ⊆ marks s.f :=
      Set.insert_subset (hm i P hp.ne') (Set.singleton_subset_iff.mpr (hm i Q hq.ne))
    have he := Set.eq_of_subset_of_ncard_le sub
      (by rw [Set.ncard_pair hn]; exact h) (marks_finite s.f)
    have hr' : R ∈ marks s.f := hr.elim (hm j R) (hm k R)
    rw [← he] at hr'
    exact hr'
  have hs : 1 + s.f 1 + s.f 2 + s.f 3 = 0 := by simp [Curve.f, coords] <;> ring
  have h1 := three_units (aux 1 2 3) hs (hoff 2 (by decide)) (hoff 3 (by decide))
  have h2 := three_units (aux 2 1 3) (by linear_combination hs)
    (hoff 1 (by decide)) (hoff 3 (by decide))
  have ht : (⊥ : IntermediateField K s.Fn) = ⊤ := by
    apply s.eq_top
    intro i
    fin_cases i
    · exact not_nonconstant_iff.mp h1
    · exact not_nonconstant_iff.mp h2
  obtain ⟨t, ht'⟩ := exists_nonconstant s.Fn
  exact ht' (show t ∈ (⊥ : IntermediateField K s.Fn) by rw [ht]; trivial)
lemma point_cancel (s : Curve) (h : s.r ≤ 2) {x : Fin 2 → K}
    (hx : x ∈ locus s.poly) : ∃ i : Fin 4, i ≠ 0 ∧ 1 + coords x i = 0 := by
  obtain ⟨i, hi, he⟩ := curve_cancel s h
  have hd : s.poly ∣ (1 + coords X i : Poly) := by
    rw [← s.aeval_ker, map_add, map_one, map_coords,
      show aeval s.χ ∘ X = s.χ from funext (aeval_X _)]
    exact he
  have hz := (locus_subset_of_dvd hd hx).2
  rw [map_add, map_one, map_coords, show eval x ∘ X = x from funext fun _ => eval_X ..] at hz
  exact ⟨i, hi, hz⟩
end OAI.NumberTheory.Vojta.Unbounded.Four
end
end
end

-- FourArithmetic
noncomputable section
section
namespace OAI.NumberTheory.Vojta.Unbounded
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry
private lemma gap_step {v : Place ℚ} {x y : ℚ}
    (hx : x ≠ 0) (h : v.abv x < v.abv y) :
    Real.log (v.abv x) + ArithmeticJacobian.step v ≤ Real.log (v.abv y) := by
  have hx' := v.abv.pos hx
  cases v with
  | inf v => exact (add_zero _).trans_le (Real.log_le_log hx' h.le)
  | fin v =>
    simp only [Place.abv_fin] at hx' h ⊢
    have hdiv : v.step ≤ v.abv (y / x) := by
      rw [← not_lt, v.abv_lt_step_iff, not_le, map_div₀, one_lt_div hx']
      exact h
    rw [map_div₀, le_div_iff₀' hx'] at hdiv
    rw [ArithmeticJacobian.step_eq_log, ← Real.log_mul hx'.ne' v.step_pos.ne']
    exact Real.log_le_log (mul_pos hx' v.step_pos) hdiv
open LinearForms in
lemma rad_bound (a : Fin 4 → ℚ) (ha : ∀ i, a i ≠ 0) :
    radical a ≤ 4 * Height.logHeight a := by
  have hh : (Fintype.card (Fin 4) : ℝ) * projectiveHeight a = 4 * Height.logHeight a := by
    rw [← tupleHeight_eq]
    simp [tupleHeight]
  rw [← hh]
  refine (hasMean_localRad ha).le (hasMean_sum_lam a) fun v => ?_
  have nonneg := lam_nonneg ha v
  by_cases h : ∀ i j, v.abv (a i) = v.abv (a j)
  · rw [localRad_eq_zero h]
    exact Finset.sum_nonneg (fun i _ => nonneg i)
  rw [localRad_eq_step h]
  push Not at h
  obtain ⟨i, j, hne⟩ := h
  have aux (k l : Fin 4) (hlt : v.abv (a k) < v.abv (a l)) :
      ArithmeticJacobian.step v ≤ ∑ t, lam a v t := by
    refine le_trans ?_ (Finset.single_le_sum (f := lam a v) (fun t _ => nonneg t)
      (Finset.mem_univ k))
    unfold lam
    have hh' := (gap_step (ha k) hlt).trans
      (Real.log_le_log (v.abv.pos (ha l)) (v.le_abvMax (Set.finite_range a) l))
    linarith
  exact hne.lt_or_gt.elim (aux i j) (aux j i)
lemma rad_pow {ι : Type} (x : ι → ℚ) {n : ℕ} (hn : n ≠ 0) :
    radical (x ^ n) = radical x := by
  classical
  apply finsum_congr
  intro v
  refine if_congr ?_ rfl rfl
  refine forall₂_congr fun i j => ?_
  rw [Pi.pow_apply, Pi.pow_apply, map_pow, map_pow]
  exact pow_left_inj₀ zero_le zero_le hn
namespace Four
lemma normalized_bound (c C : ℝ) (hc : 1 < c) (E : Num) [NumberField E]
    (hu : ∀ x : Fin 2 → K, U x → (∀ i : Fin 4, i ≠ 0 → 1 + coords x i ≠ 0) →
      (∀ i, coords x i ∈ E) → hgt (coords x) ≤ c * rad E (coords x) + C)
    (a : Fin 4 → ℚ) (ha : ∀ i, a i ≠ 0) (hs : ∑ i, a i = 0)
    (hoff : ∀ i : Fin 4, i ≠ 0 → a 0 + a i ≠ 0) :
    Height.logHeight a ≤ c * radical a + C := by
  let b := (a 0)⁻¹ • a
  have h0 : (a 0)⁻¹ ≠ 0 := inv_ne_zero (ha 0)
  have hb0 : b 0 = 1 := inv_mul_cancel₀ (ha 0)
  have hb (i) : b i ≠ 0 := mul_ne_zero h0 (ha i)
  have hb3 : b 3 = -1 - b 1 - b 2 := by
    have hsum : ∑ i, b i = 0 := by
      simp only [b, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hs, mul_zero]
    rw [Fin.sum_univ_four, hb0] at hsum
    linear_combination hsum
  let j := algebraMap ℚ K
  let x : Fin 2 → K := ![j (b 1), j (b 2)]
  have he (i) : coords x i = j (b i) := by
    fin_cases i <;> simp [coords, x, hb0, hb3]
  have hx : U x := fun i => by rw [he]; exact (map_ne_zero _).mpr (hb i)
  have hf : ∀ i : Fin 4, i ≠ 0 → 1 + coords x i ≠ 0 := by
    intro i hi
    rw [he, ← map_one j, ← map_add, map_ne_zero, ← hb0]
    change (a 0)⁻¹ * a 0 + (a 0)⁻¹ * a i ≠ 0
    rw [← mul_add]
    exact mul_ne_zero h0 (hoff i hi)
  let t := algebraMap ℚ E
  have ht (i) : coords x i = (t (b i) : E) := by
    rw [he]
    exact (IsScalarTower.algebraMap_apply ℚ E K (b i))
  have hm (i) : coords x i ∈ E := by rw [ht]; exact (t (b i)).property
  have eq : (fun i => (⟨coords x i, hm i⟩ : E)) = fun i => t (b i) :=
    funext fun i => Subtype.ext (ht i)
  have bound := hu x hx hf hm
  rw [hgt_eq hm, rad_eq hm, eq, tupleHeight_map, tupleHeight_smul a h0] at bound
  have hr := radical_map_le t hb
  rw [radical_smul a h0] at hr
  have heq : tupleHeight a = Height.logHeight a := by simp [tupleHeight]
  rw [heq] at bound
  exact bound.trans (add_le_add (mul_le_mul_of_nonneg_left hr (by linarith)) le_rfl)
end Four
end OAI.NumberTheory.Vojta.Unbounded
end
end

-- One enlarged coefficient suffices on the complement of pair cancellations.
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.Four
open MvPolynomial

def noPair : Set (Fin 2 → K) :=
  {x | ∀ i : Fin 4, i ≠ 0 → 1 + coords x i ≠ 0}

section
variable [FunctionFieldTheory] {c : ℝ} {p q : Poly}

-- If an irreducible component meets the required set, it has at least
-- three marks. This makes the degree test strict for every genus.
private lemma sidonComponent (up : Sufficiency) (hc : 0 < c)
    (hp : p ≠ 0) (hd : (p.totalDegree : ℝ) < c)
    (hq : Irreducible q) (hqp : q ∣ p) :
    Estimate c (locus q ∩ noPair) := by
  rcases (locus q ∩ noPair).eq_empty_or_nonempty with hem | ⟨x,hx,hno⟩
  · rw [hem]
    exact .empty
  obtain ⟨s, hs⟩ := exists_curve hq ⟨x,hx⟩
  have hsub : locus q ⊆ locus s.poly := locus_subset_of_dvd hs.dvd
  have hm : (s.m : ℝ) < c := by
    have he : s.m ≤ p.totalDegree :=
      totalDegree_le_of_dvd_of_isDomain (hs.symm.dvd.trans hqp) hp
    exact (Nat.cast_le.mpr he).trans_lt hd
  have hr : 3 ≤ s.r := by
    by_contra! h
    obtain ⟨i, hi, hz⟩ := point_cancel s (by omega) (hsub hx)
    exact hno i hi hz
  have costSlope : 1 ≤ 2 * (genus s.Fn : ℝ) - 2 + (marks s.f).ncard := by
    have h3 : (3 : ℝ) ≤ (marks s.f).ncard := by
      change (3 : ℝ) ≤ (s.r : ℝ)
      exact_mod_cast hr
    linarith only [h3, Nat.cast_nonneg (α := ℝ) (genus s.Fn)]
  intro u hu
  obtain ⟨C,hC⟩ := up s.Fn s.f s.f_ne_zero s.f_generate c hc
    (Or.inr (by
      rw [s.deg_lineDiv, Int.cast_natCast]
      exact hm.trans_le (le_mul_of_one_le_right hc.le costSlope))) u hu
  refine ⟨C, fun E _ z _ hz hmem => ?_⟩
  obtain ⟨v,hv⟩ := s.exists_lift (hsub hz.1)
  rw [← hv] at hmem ⊢
  exact hC v E hmem

private lemma sidonFactors (up : Sufficiency) (hc : 0 < c) (hp : p ≠ 0)
    (hd : (p.totalDegree : ℝ) < c) (hq : q ≠ 0) (hqp : q ∣ p) :
    Estimate c (locus q ∩ noPair) := by
  induction q using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hq rfl).elim
  | unit q hu =>
    exact Estimate.empty.subset fun x hx => ((hu.map (eval x)).ne_zero hx.1.2).elim
  | mul q r hq' hr ih =>
    have left := sidonComponent up hc hp hd hr ((dvd_mul_right _ _).trans hqp)
    have right := ih hq' ((dvd_mul_left _ _).trans hqp)
    apply (left.union right).subset
    rintro x ⟨⟨hx, he⟩, hn⟩
    rw [map_mul, mul_eq_zero] at he
    exact he.imp (fun e => ⟨⟨hx,e⟩,hn⟩) (fun e => ⟨⟨hx,e⟩,hn⟩)
end

theorem sidonEstimate : ∃ c : ℝ, 1 < c ∧ Estimate c noPair := by
  haveI := functionFieldTheory
  haveI := heightMachine
  have tri : Triple := triple (absoluteTriple_of_computableExceptionalDegree
    (computableExceptionalDegree_of_forms LinearForms.uniformFormsBound (n := 2) le_rfl))
  have init := initial (computableExceptionalDegree_of_forms LinearForms.uniformFormsBound
    (n := 3) (by decide))
  obtain ⟨p, hp, _, hi⟩ := init.2 1 le_rfl 2 (by norm_num)
  let c : ℝ := p.totalDegree + 3
  have hc : 2 ≤ c := by unfold c; linarith only [Nat.cast_nonneg (α := ℝ) p.totalDegree]
  have hc' : 1 < c := lt_of_lt_of_le (by norm_num) hc
  have awayBound : Estimate c (locus p)ᶜ := by
    intro u hu
    obtain ⟨C,hC⟩ := hi u hu
    refine ⟨C, fun E _ x hx hn hmem => ?_⟩
    exact (hC E x hx hn hmem).trans
      (add_le_add (mul_le_mul_of_nonneg_right hc (rad_nonneg E _)) le_rfl)
  have alongBound := sidonFactors (suff tri) (zero_lt_one.trans hc') hp
    (show (p.totalDegree : ℝ) < c by unfold c; linarith) hp (dvd_refl p)
  refine ⟨c,hc',(awayBound.union alongBound).subset ?_⟩
  intro x hx
  by_cases h : x ∈ locus p
  · exact Or.inr ⟨h,hx⟩
  · exact Or.inl h

theorem sidonPowerBound : Erdos324.FourPowerBound := by
  obtain ⟨c, hc, he⟩ := sidonEstimate
  obtain ⟨C, hu⟩ := he 1 zero_lt_one
  let E : Num := ⊥
  let : NumberField E := NumberField.of_module_finite ℚ E
  refine ⟨c * 4, C * cost 1 E, ?_⟩
  intro n hn y hy hs hoff
  have hh := normalized_bound c (C * cost 1 E) hc E
    (fun x hU hf hm => hu E x hU hf hm) (y ^ n)
    (fun i => pow_ne_zero n (hy i)) hs hoff
  rw [Height.logHeight_pow, rad_pow y hn] at hh
  rw [mul_assoc]
  exact hh.trans (add_le_add (mul_le_mul_of_nonneg_left (rad_bound y hy) (by linarith)) le_rfl)

end OAI.NumberTheory.Vojta.Unbounded.Four
end

-- Sidon polynomial on ordered natural pairs
theorem Conjectures.Erdos.P324 :
(
letI := Classical.propDecidable;
open scoped Polynomial in
∃ f : ℤ[X], {(a, b) : ℕ × ℕ | a < b}.InjOn fun (a, b) => f.eval (a : ℤ) + f.eval (b : ℤ)
) := by
  classical
  exact Erdos324.of_four_power_bound OAI.NumberTheory.Vojta.Unbounded.Four.sidonPowerBound
