import Conjectures.Erdos.P269.Part09
noncomputable section
/- Inlined local module QuantLogWordMatrix. -/
section


/-! The finite row matrix and its full-rank criterion. -/

namespace Erdos269Proof

open Matrix Module MvPolynomial StrongSix.Thm1

/-- A sampling time and an invariant derivative word of length at most `J`. -/
abbrev QuantLogWordRow (ι : Type*) (S J : ℕ) := Fin (S + 1) × (Σ j : Fin (J + 1), Fin j → ι)

def QuantLogWordRow.word {ι : Type*} {S J : ℕ} (r : QuantLogWordRow ι S J) : List ι := List.ofFn r.2.2

theorem QuantLogWordRow.word_length_le {ι : Type*} {S J : ℕ} (r : QuantLogWordRow ι S J) :
    r.word.length ≤ J := by
  simpa only [QuantLogWordRow.word, List.length_ofFn] using Nat.le_of_lt_succ r.2.1.isLt

noncomputable def quantLogWordEvaluation {K : Type*} [Field K] {d₀ d₁ S J : ℕ} {ι : Type*}
    (node : ℕ → GPt K d₀ d₁) (directions : ι → LieG K d₀ d₁) (r : QuantLogWordRow ι S J) :
    MvPolynomial (Var d₀ d₁) K →ₗ[K] K :=
  (MvPolynomial.aeval (node r.1).coords).toLinearMap.comp (quantLogInvDersLinear (r.word.map directions))

theorem quantLogWordEvaluation_apply {K : Type*} [Field K] {d₀ d₁ S J : ℕ} {ι : Type*}
    (node : ℕ → GPt K d₀ d₁) (directions : ι → LieG K d₀ d₁) (r : QuantLogWordRow ι S J)
    (P : MvPolynomial (Var d₀ d₁) K) :
    quantLogWordEvaluation node directions r P = eval (node r.1).coords (invDers (r.word.map directions) P) := by
  simp only [quantLogWordEvaluation, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    MvPolynomial.aeval_eq_eval, quantLogInvDersLinear_apply]

noncomputable def quantLogWordMatrix {K : Type*} [Field K] {d₀ d₁ S J : ℕ} {ι κ : Type*}
    (node : ℕ → GPt K d₀ d₁) (directions : ι → LieG K d₀ d₁)
    (family : κ → MvPolynomial (Var d₀ d₁) K) (scale : QuantLogWordRow ι S J → K) :
    Matrix (QuantLogWordRow ι S J) κ K :=
  fun r j => scale r * quantLogWordEvaluation node directions r (family j)

private theorem matrix_kernel_or_nonzero_minor {K ρ κ : Type*} [Field K] [Fintype ρ] [Fintype κ]
    [DecidableEq κ] (A : Matrix ρ κ K) :
    (∃ c : κ → K, c ≠ 0 ∧ A.mulVec c = 0) ∨ ∃ f : κ → ρ, (A.submatrix f id).det ≠ 0 := by
  classical
  by_cases hc : LinearIndependent K A.col
  · right
    have hrank : finrank K (Submodule.span K (Set.range A.row)) = Fintype.card κ := by
      rw [← Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_cols]
      exact finrank_span_eq_card hc
    obtain ⟨b, hb, hspan, hli⟩ := exists_linearIndependent K (Set.range A.row)
    let : Fintype b := ((Set.finite_range _).subset hb).fintype
    have hcard : Fintype.card b = Fintype.card κ := by
      rw [← hrank, ← hspan, ← finrank_span_eq_card hli, Subtype.range_coe]
    let e : κ ≃ b := Fintype.equivOfCardEq hcard.symm
    have hpre : ∀ x : b, ∃ r, A.row r = x := fun x => hb x.2
    choose sel hsel using hpre
    refine ⟨sel ∘ e, ?_⟩
    have hrow : (A.submatrix (sel ∘ e) id).row = fun j => ((e j : b) : κ → K) := by
      funext j
      exact hsel (e j)
    have hli' : LinearIndependent K (A.submatrix (sel ∘ e) id).row := by
      rw [hrow]
      exact hli.comp e e.injective
    exact ((A.submatrix _ _).isUnit_iff_isUnit_det.mp (Matrix.linearIndependent_rows_iff_isUnit.mp hli')).ne_zero
  · left
    obtain ⟨c, hsum, j, hj⟩ := Fintype.not_linearIndependent_iff.mp hc
    refine ⟨c, fun hz => hj (congrFun hz j), ?_⟩
    funext i
    simpa [Matrix.mulVec, dotProduct, Matrix.col, Finset.sum_apply, mul_comm] using congrFun hsum i

theorem quantLog_nonzero_minor_of_word_interpolation {K : Type*} [Field K] {d₀ d₁ S J D₀ D₁ : ℕ}
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (node : ℕ → GPt K d₀ d₁) (W : Submodule K (LieG K d₀ d₁))
    (directions : ι → LieG K d₀ d₁) (hW : W = Submodule.span K (Set.range directions))
    (family : κ → MvPolynomial (Var d₀ d₁) K) (hlin : LinearIndependent K family)
    (hdeg : ∀ j, BidegLE (family j) D₀ D₁) (scale : QuantLogWordRow ι S J → K)
    (hscale : ∀ r, scale r ≠ 0)
    (hno : ∀ P : MvPolynomial (Var d₀ d₁) K, P ≠ 0 → BidegLE P D₀ D₁ →
      (∀ s ≤ S, VanishesAlong W P (J + 1) (node s)) → False) :
    ∃ f : κ → QuantLogWordRow ι S J,
      ((quantLogWordMatrix node directions family scale).submatrix f id).det ≠ 0 := by
  classical
  let A := quantLogWordMatrix node directions family scale
  rcases matrix_kernel_or_nonzero_minor A with ⟨c, hcz, hkernel⟩ | h
  · exfalso
    let P : MvPolynomial (Var d₀ d₁) K := ∑ j, c j • family j
    have hP : P ≠ 0 := fun hz => hcz (funext (Fintype.linearIndependent_iff.mp hlin c hz))
    have hPD : BidegLE P D₀ D₁ := BidegLE.sum _ fun j _ => (hdeg j).smul (c j)
    refine hno P hP hPD fun s hs => quantLog_vanishesAlong_of_words W directions hW P _ _ ?_
    intro word hlen
    let r : QuantLogWordRow ι S J := (⟨s, Nat.lt_succ_of_le hs⟩, ⟨⟨word.length, hlen⟩, word.get⟩)
    have hr : r.word = word := List.ofFn_get word
    have hh : (A.mulVec c) r = scale r * quantLogWordEvaluation node directions r P := by
      simp only [P, map_sum, map_smul, smul_eq_mul, Finset.mul_sum, Matrix.mulVec, dotProduct,
        A, quantLogWordMatrix]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hkernel, Pi.zero_apply] at hh
    have hzero := (mul_eq_zero.mp hh.symm).resolve_left (hscale r)
    simpa only [quantLogWordEvaluation_apply, hr] using hzero
  · exact h



end Erdos269Proof

end

/- Inlined local module QuantLogFixedWordMinor. -/
section



/-! Nonzero interpolation minors outside the finite exceptional set. -/

namespace Erdos269Proof

open Matrix MvPolynomial StrongSix.Thm1

theorem quantLog_fixed_base_nonzero_word_minor {n K₀ k D S T : ℕ}
    (hk : 0 < k) (hK : 0 < K₀ * k) (hS : k ≤ S) (hD : 0 < D) (hT : 0 < T)
    (hlarge : n ^ n * quantLogMultiplicityConstant n * D ^ n < S + 1)
    (hTn : n ^ n * quantLogMultiplicityConstant n * (K₀ * k) * D ^ n < T ^ n * S)
    (hTr : ∀ r ≤ n, n ^ n * quantLogMultiplicityConstant n * (K₀ * k) * D ^ r < T ^ (r + 1) * S)
    (α : Fin n → ℂˣ) (hα : ∀ x : Fin n → ℤ, (∏ i, α i ^ x i) = 1 → x = 0)
    (a : Fin n → ℚ) (ha : a ≠ 0)
    (havoid : ∀ U ∈ quantLogExceptionalCharacters n ((2 * n) ^ n * (quantLogMultiplicityConstant n * K₀ * D ^ n)),
      a ∉ U)
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (directions : ι → LieG ℂ 1 n) (hW : quantLogLie a = Submodule.span ℂ (Set.range directions))
    (family : κ → MvPolynomial (Var 1 n) ℂ) (hlin : LinearIndependent ℂ family)
    (hdeg : ∀ j, BidegLE (family j) (K₀ * k) D)
    (scale : QuantLogWordRow ι ((1 + n) * S) ((1 + n) * T) → ℂ) (hscale : ∀ r, scale r ≠ 0) :
    ∃ f : κ → QuantLogWordRow ι ((1 + n) * S) ((1 + n) * T),
      ((quantLogWordMatrix (quantLogOrbitPoint α) directions family scale).submatrix f id).det ≠ 0 := by
  refine quantLog_nonzero_minor_of_word_interpolation (quantLogOrbitPoint α) (quantLogLie a)
    directions hW family hlin hdeg scale hscale fun P hP hPD hvan => ?_
  obtain ⟨U, hU, haU⟩ := quantLog_multiplicity_exception hk hK hS hD hT hlarge hTn hTr
    α hα a ha P hP hPD hvan
  exact havoid U hU haU



end Erdos269Proof

end

/- Inlined local module QuantLogExceptionalCoordinates. -/
section


/-! Uniform integral coordinates in each proper rational exceptional space. -/

namespace Erdos269Proof

open Finset Matrix Module

theorem quantLog_proper_integral_coordinates {n : ℕ} (U : Submodule ℚ (Fin n → ℚ))
    (hU : U ≠ ⊤) :
    ∃ r < n, ∃ b : Fin r → Fin n → ℤ, ∃ C : ℕ, 0 < C ∧ LinearIndependent ℤ b ∧
      ∀ x : Fin n → ℤ, (fun i => (x i : ℚ)) ∈ U → ∃ c : Fin r → ℤ,
        (∑ j, c j • b j) = x ∧ ∀ B : ℕ, (∀ i, (x i).natAbs ≤ B) → ∀ j, (c j).natAbs ≤ C * B := by
  classical
  obtain ⟨d, A, hdim, hA, hker, _⟩ := rational_character_quotient_rank_coordinates U
  let F := A.mulVecLin
  let Z := F.ker
  let r := finrank ℤ Z
  have hsurj : Function.Surjective F := hA
  have hZ : n = d + r := by
    have h := congrArg Cardinal.toNat (LinearMap.rank_eq_of_surjective hsurj)
    rw [Cardinal.toNat_add (Module.rank_lt_aleph0 _ _) (Module.rank_lt_aleph0 _ _)] at h
    change finrank ℤ (Fin n → ℤ) = finrank ℤ (Fin d → ℤ) + r at h
    simpa only [Module.finrank_fin_fun] using h
  have hr : r < n := by
    have hlt := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hU)
    rw [finrank_top, Module.finrank_fin_fun] at hlt
    omega
  let basis := Module.finBasis ℤ Z
  let b : Fin r → Fin n → ℤ := fun i => (basis i).val
  have hb : LinearIndependent ℤ b := basis.linearIndependent.map' Z.subtype Z.ker_subtype
  obtain ⟨g, hg⟩ := F.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hsurj)
  let P : (Fin n → ℤ) →ₗ[ℤ] Fin n → ℤ := LinearMap.id - g.comp F
  let R : (Fin n → ℤ) →ₗ[ℤ] Z := P.codRestrict Z fun x => by
    change F (x - g (F x)) = 0
    have h : F (g (F x)) = F x := congrArg (fun f : (Fin d → ℤ) →ₗ[ℤ] Fin d → ℤ => f (F x)) hg
    rw [map_sub, h, sub_self]
  let coeff := basis.equivFun.toLinearMap.comp R
  let M := LinearMap.toMatrix' coeff
  let C := 1 + ∑ j, ∑ i, (M j i).natAbs
  refine ⟨r, hr, b, C, by dsimp [C]; omega, hb, fun x hx => ?_⟩
  have hxZ : x ∈ Z := by
    rw [← hker] at hx
    change (A.map (Int.castRingHom ℚ)).mulVecLin (fun i => (x i : ℚ)) = 0 at hx
    change A *ᵥ x = 0
    funext i
    have h := (Int.castRingHom ℚ).map_mulVec A x i
    change ((A *ᵥ x) i : ℚ) = ((A.map (Int.castRingHom ℚ)).mulVecLin (fun j => (x j : ℚ))) i at h
    rw [hx, Pi.zero_apply] at h
    exact Int.cast_eq_zero.mp h
  have hRx : R x = ⟨x, hxZ⟩ := by
    apply Subtype.ext
    change x - g (F x) = x
    rw [show F x = 0 from hxZ, map_zero, sub_zero]
  refine ⟨coeff x, ?_, fun B hB j => ?_⟩
  · calc
      (∑ j, coeff x j • b j) = Z.subtype (∑ j, basis.equivFun (R x) j • basis j) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [map_smul]; rfl
      _ = Z.subtype (R x) := congrArg Z.subtype (basis.sum_equivFun (R x))
      _ = x := congrArg Z.subtype hRx
  · have hrow : coeff x j = ∑ i, M j i * x i := by
      rw [← LinearMap.toMatrix'_mulVec coeff x]
      rfl
    rw [hrow]
    calc
      (∑ i, M j i * x i).natAbs ≤ ∑ i, (M j i * x i).natAbs := Int.natAbs_sum_le _ _
      _ ≤ ∑ i, (M j i).natAbs * B := by
        apply Finset.sum_le_sum
        intro i _
        rw [Int.natAbs_mul]
        exact Nat.mul_le_mul_left _ (hB i)
      _ = (∑ i, (M j i).natAbs) * B := (Finset.sum_mul _ _ _).symm
      _ ≤ C * B := Nat.mul_le_mul_right _ (by
        have h := Finset.single_le_sum (f := fun l => ∑ i, (M l i).natAbs)
          (fun l _ => Nat.zero_le _) (Finset.mem_univ j)
        dsimp only [C]
        omega)



end Erdos269Proof

end

/- Inlined local module QuantLogForms. -/
section


/-! Integer prime-logarithm forms and their elementary height bound. -/

namespace Erdos269Proof

noncomputable def primeLogForm {ι : Type*} [Fintype ι] (p : ι → ℕ) (a : ι → ℤ) : ℝ :=
  ∑ i, (a i : ℝ) * Real.log (p i)

def PrimeLogSeparation {ι : Type*} [Fintype ι] (p : ι → ℕ) (c κ : ℝ) : Prop :=
  ∀ B : ℝ, 1 ≤ B → ∀ a : ι → ℤ, (∀ i, |(a i : ℝ)| ≤ B) →
    (∃ i, a i ≠ 0) → c * B ^ (-κ) ≤ |primeLogForm p a|

theorem primeLogForm_ne_zero {ι : Type*} [Fintype ι] {p : ι → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) {a : ι → ℤ}
    (ha : ∃ i, a i ≠ 0) : primeLogForm p a ≠ 0 := by
  rintro h
  obtain ⟨i, hi⟩ := ha
  exact hi (prime_log_int_relation p hp hinj a h i)

private theorem log_nat_power_product {ι : Type*} [Fintype ι] {p : ι → ℕ}
    (hp : ∀ i, 0 < p i) (e : ι → ℕ) :
    Real.log ((∏ i, p i ^ e i : ℕ) : ℝ) = ∑ i, (e i : ℝ) * Real.log (p i) := by
  push_cast
  rw [Real.log_prod (fun i _ => pow_ne_zero _ (by exact_mod_cast (hp i).ne'))]
  simp_rw [Real.log_pow]

theorem primeLogForm_eq_log_sub {ι : Type*} [Fintype ι] {p : ι → ℕ}
    (hp : ∀ i, 0 < p i) (a : ι → ℤ) :
    primeLogForm p a =
      Real.log ((∏ i, p i ^ (a i).toNat : ℕ) : ℝ) -
        Real.log ((∏ i, p i ^ (-a i).toNat : ℕ) : ℝ) := by
  have hcast (i : ι) : (a i : ℝ) = ((a i).toNat : ℝ) - ((-a i).toNat : ℝ) := by
    exact_mod_cast (show a i = ((a i).toNat : ℤ) - ((-a i).toNat : ℤ) by omega)
  rw [log_nat_power_product hp, log_nat_power_product hp, primeLogForm]
  simp_rw [hcast, sub_mul, Finset.sum_sub_distrib]

theorem exp_primeLogForm {ι : Type*} [Fintype ι] {p : ι → ℕ}
    (hp : ∀ i, 0 < p i) (a : ι → ℤ) :
    Real.exp (primeLogForm p a) = ∏ i, (p i : ℝ) ^ a i := by
  rw [primeLogForm, Real.exp_sum]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [mul_comm, Real.exp_mul, Real.exp_log (by exact_mod_cast hp i), Real.rpow_intCast]

private theorem one_div_le_log_sub_of_nat_lt {x y : ℕ} (hx : 0 < x) (hxy : x < y) :
    1 / (y : ℝ) ≤ Real.log (y : ℝ) - Real.log (x : ℝ) := by
  have hxR : (0 : ℝ) < x := by exact_mod_cast hx
  have hyR : (0 : ℝ) < y := by exact_mod_cast (hx.trans hxy)
  have hgap : (x : ℝ) + 1 ≤ y := by exact_mod_cast (Nat.succ_le_of_lt hxy)
  have hlog := Real.log_le_sub_one_of_pos (div_pos hxR hyR)
  rw [Real.log_div hxR.ne' hyR.ne'] at hlog
  have hdiv := (div_le_div_iff_of_pos_right hyR).mpr (show 1 ≤ (y : ℝ) - x by linarith)
  rw [sub_div, div_self hyR.ne'] at hdiv
  linarith

theorem one_div_max_le_abs_log_sub_of_nat_ne {x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hxy : x ≠ y) :
    1 / (max (x : ℝ) (y : ℝ)) ≤ |Real.log (x : ℝ) - Real.log (y : ℝ)| := by
  rcases lt_or_gt_of_ne hxy with hlt | hlt
  · rw [max_eq_right (by exact_mod_cast hlt.le), abs_sub_comm]
    exact (one_div_le_log_sub_of_nat_lt hx hlt).trans (le_abs_self _)
  · rw [max_eq_left (by exact_mod_cast hlt.le)]
    exact (one_div_le_log_sub_of_nat_lt hy hlt).trans (le_abs_self _)

theorem primeLogForm_exponential_lower_bound {ι : Type*} [Fintype ι] {p : ι → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) {B : ℝ} {a : ι → ℤ}
    (hB : ∀ i, |(a i : ℝ)| ≤ B) (ha : ∃ i, a i ≠ 0) :
    Real.exp (-(B * ∑ i, Real.log (p i))) ≤ |primeLogForm p a| := by
  let x : ℕ := ∏ i, p i ^ (a i).toNat
  let y : ℕ := ∏ i, p i ^ (-a i).toNat
  have hlog := primeLogForm_eq_log_sub (fun i => (hp i).pos) a
  change primeLogForm p a = Real.log (x : ℝ) - Real.log (y : ℝ) at hlog
  have hxy : x ≠ y := by
    intro h
    rw [h, sub_self] at hlog
    exact primeLogForm_ne_zero hp hinj ha hlog
  have hprod (e : ι → ℕ) (he : ∀ i, (e i : ℝ) ≤ B) :
      (∏ i, p i ^ e i : ℕ) ≤ Real.exp (B * ∑ i, Real.log (p i)) := by
    have hpos : (0 : ℝ) < (∏ i, p i ^ e i : ℕ) := by
      exact_mod_cast Finset.prod_pos (fun i _ => pow_pos (hp i).pos (e i))
    rw [← Real.exp_log hpos, Real.exp_le_exp, log_nat_power_product (fun i => (hp i).pos),
      Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ =>
      mul_le_mul_of_nonneg_right (he i) (Real.log_nonneg (by exact_mod_cast (hp i).one_lt.le)))
  have he (i : ι) : ((a i).toNat : ℝ) ≤ B := by
    have h : (a i).toNat ≤ (a i).natAbs := by omega
    have h' : ((a i).toNat : ℝ) ≤ (a i).natAbs := Nat.cast_le.mpr h
    exact (by simpa only [Nat.cast_natAbs, Int.cast_abs] using h' :
      ((a i).toNat : ℝ) ≤ |(a i : ℝ)|).trans (hB i)
  have hf (i : ι) : ((-a i).toNat : ℝ) ≤ B := by
    have h : (-a i).toNat ≤ (a i).natAbs := by omega
    have h' : ((-a i).toNat : ℝ) ≤ (a i).natAbs := Nat.cast_le.mpr h
    exact (by simpa only [Nat.cast_natAbs, Int.cast_abs] using h' :
      ((-a i).toNat : ℝ) ≤ |(a i : ℝ)|).trans (hB i)
  have hx : 0 < x := Finset.prod_pos (fun i _ => pow_pos (hp i).pos _)
  have hy : 0 < y := Finset.prod_pos (fun i _ => pow_pos (hp i).pos _)
  have hmax : max (x : ℝ) (y : ℝ) ≤ Real.exp (B * ∑ i, Real.log (p i)) :=
    max_le (hprod _ he) (hprod _ hf)
  have hxR : (0 : ℝ) < x := by exact_mod_cast hx
  rw [hlog, Real.exp_neg, ← one_div]
  exact (one_div_le_one_div_of_le (hxR.trans_le (le_max_left _ _)) hmax).trans
    (one_div_max_le_abs_log_sub_of_nat_ne hx hy hxy)

end Erdos269Proof

end

/- Inlined local module QuantLogRationalBases. -/
section



/-! Fixed positive rational bases and reduction of an exceptional space to lower rank. -/

namespace Erdos269Proof

open Finset

noncomputable def quantLogRationalForm {n : ℕ} (α : Fin n → ℚ) (x : Fin n → ℤ) : ℝ :=
  ∑ i, (x i : ℝ) * Real.log (α i : ℝ)

def QuantLogRationalIndependent {n : ℕ} (α : Fin n → ℚ) : Prop :=
  (∀ i, 0 < α i) ∧ ∀ x : Fin n → ℤ, quantLogRationalForm α x = 0 → x = 0

def QuantLogRationalSeparation {n : ℕ} (α : Fin n → ℚ) (c κ : ℝ) : Prop :=
  ∀ B : ℝ, 1 ≤ B → ∀ x : Fin n → ℤ, (∀ i, |(x i : ℝ)| ≤ B) →
    x ≠ 0 → c * B ^ (-κ) ≤ |quantLogRationalForm α x|

theorem quantLogRationalForm_eq_log_prod {n : ℕ} (α : Fin n → ℚ)
    (hα : ∀ i, 0 < α i) (x : Fin n → ℤ) :
    quantLogRationalForm α x = Real.log (((∏ i, α i ^ x i : ℚ) : ℝ)) := by
  rw [Rat.cast_prod, Real.log_prod]
  · simp only [quantLogRationalForm, Rat.cast_zpow, Real.log_zpow]
  · intro i _
    exact_mod_cast (zpow_pos (hα i) (x i)).ne'

noncomputable def quantLogRationalUnits {n : ℕ} (α : Fin n → ℚ) (hα : ∀ i, 0 < α i) : Fin n → ℂˣ :=
  fun i => Units.mk0 (α i : ℂ) (Rat.cast_ne_zero.mpr (hα i).ne')

theorem quantLogRationalUnits_independent {n : ℕ} (α : Fin n → ℚ)
    (hα : QuantLogRationalIndependent α) :
    ∀ x : Fin n → ℤ, (∏ i, quantLogRationalUnits α hα.1 i ^ x i) = 1 → x = 0 := by
  intro x hx
  have hz := congrArg (fun u : ℂˣ => (u : ℂ)) hx
  have hprod : (∏ i, α i ^ x i : ℚ) = 1 := by
    apply Rat.cast_injective (α := ℂ)
    simpa only [quantLogRationalUnits, Units.coe_prod, Units.val_zpow_eq_zpow_val, Units.val_mk0,
      Units.val_one, Rat.cast_prod, Rat.cast_zpow, Rat.cast_one] using hz
  exact hα.2 x (by rw [quantLogRationalForm_eq_log_prod α hα.1, hprod, Rat.cast_one, Real.log_one])

theorem quantLogRationalForm_recombine {n r : ℕ} (α : Fin n → ℚ)
    (hα : ∀ i, 0 < α i) (b : Fin r → Fin n → ℤ) (c : Fin r → ℤ) :
    quantLogRationalForm (fun j => ∏ i, α i ^ b j i) c =
      quantLogRationalForm α (∑ j, c j • b j) := by
  unfold quantLogRationalForm
  simp only [← quantLogRationalForm_eq_log_prod α hα, quantLogRationalForm, Finset.mul_sum,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem quantLogRationalRecombined_independent {n r : ℕ} (α : Fin n → ℚ)
    (hα : QuantLogRationalIndependent α) (b : Fin r → Fin n → ℤ) (hb : LinearIndependent ℤ b) :
    QuantLogRationalIndependent (fun j => ∏ i, α i ^ b j i) := by
  refine ⟨fun j => Finset.prod_pos (fun i _ => zpow_pos (hα.1 i) _), fun c hc => ?_⟩
  rw [quantLogRationalForm_recombine α hα.1 b] at hc
  exact funext (Fintype.linearIndependent_iff.mp hb c (hα.2 _ hc))

theorem quantLogRationalSeparation_on_proper {n : ℕ} (α : Fin n → ℚ)
    (hα : QuantLogRationalIndependent α) (U : Submodule ℚ (Fin n → ℚ)) (hU : U ≠ ⊤)
    (hLower : ∀ r < n, ∀ β : Fin r → ℚ, QuantLogRationalIndependent β →
      ∃ c κ : ℝ, 0 < c ∧ 0 < κ ∧ QuantLogRationalSeparation β c κ) :
    ∃ c κ : ℝ, 0 < c ∧ 0 < κ ∧ ∀ B : ℝ, 1 ≤ B → ∀ x : Fin n → ℤ,
      (∀ i, |(x i : ℝ)| ≤ B) → x ≠ 0 → (fun i => (x i : ℚ)) ∈ U →
      c * B ^ (-κ) ≤ |quantLogRationalForm α x| := by
  obtain ⟨r, hr, b, C, hC, hb, hcoord⟩ := quantLog_proper_integral_coordinates U hU
  let β : Fin r → ℚ := fun j => ∏ i, α i ^ b j i
  obtain ⟨c, κ, hc, hκ, hsep⟩ := hLower r hr β (quantLogRationalRecombined_independent α hα b hb)
  have hCpos : (0 : ℝ) < C := by exact_mod_cast hC
  refine ⟨c * (C : ℝ) ^ (-κ), κ, by positivity, hκ, fun B hB x hx hx0 hxU => ?_⟩
  obtain ⟨y, hy, hyBd⟩ := hcoord x hxU
  have hC1 : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have hCB : 1 ≤ (C : ℝ) * B := (one_le_mul_of_one_le_of_one_le hC1 hB)
  have hy0 : y ≠ 0 := by rintro rfl; simp at hy; exact hx0 hy.symm
  have hbound (j : Fin r) : |(y j : ℝ)| ≤ (C : ℝ) * B := by
    have hxNat i : (x i).natAbs ≤ ⌊B⌋₊ := Nat.le_floor (by simpa using hx i)
    have ht : ((y j).natAbs : ℝ) ≤ ((C * ⌊B⌋₊ : ℕ) : ℝ) := by exact_mod_cast hyBd _ hxNat j
    have hf : (⌊B⌋₊ : ℝ) ≤ B := Nat.floor_le (by linarith)
    have he := ht.trans (by push_cast; exact mul_le_mul_of_nonneg_left hf hCpos.le)
    simpa using he
  have h := hsep _ hCB y hbound hy0
  rw [Real.mul_rpow hCpos.le (by linarith), ← mul_assoc] at h
  change _ ≤ |quantLogRationalForm (fun j => ∏ i, α i ^ b j i) y| at h
  rwa [quantLogRationalForm_recombine α hα.1 b, hy] at h

theorem quantLogRationalSeparation_on_finite_exceptional {n : ℕ} (α : Fin n → ℚ)
    (hα : QuantLogRationalIndependent α) (E : Set (Submodule ℚ (Fin n → ℚ)))
    (hE : E.Finite) (hproper : ∀ U ∈ E, U ≠ ⊤)
    (hLower : ∀ r < n, ∀ β : Fin r → ℚ, QuantLogRationalIndependent β →
      ∃ c κ : ℝ, 0 < c ∧ 0 < κ ∧ QuantLogRationalSeparation β c κ) :
    ∃ c κ : ℝ, 0 < c ∧ 0 < κ ∧ ∀ B : ℝ, 1 ≤ B → ∀ x : Fin n → ℤ,
      (∀ i, |(x i : ℝ)| ≤ B) → x ≠ 0 → (∃ U ∈ E, (fun i => (x i : ℚ)) ∈ U) →
      c * B ^ (-κ) ≤ |quantLogRationalForm α x| := by
  classical
  induction E, hE using Set.Finite.induction_on with
  | empty => exact ⟨1, 1, by norm_num, by norm_num, fun _ _ _ _ _ ⟨U, hU, _⟩ => hU.elim⟩
  | @insert U E _ _ ih =>
    obtain ⟨c, κ, hc, hκ, hU⟩ := quantLogRationalSeparation_on_proper α hα U
      (hproper U (Set.mem_insert _ _)) hLower
    obtain ⟨c', κ', hc', hκ', hE⟩ := ih fun V hV => hproper V (Set.mem_insert_of_mem _ hV)
    refine ⟨min c c', max κ κ', lt_min hc hc', hκ.trans_le (le_max_left _ _), fun B hB x hx hx0 hmem => ?_⟩
    obtain ⟨V, hV, hxV⟩ := hmem
    rcases Set.mem_insert_iff.mp hV with rfl | hV
    · exact (mul_le_mul (min_le_left _ _) (Real.rpow_le_rpow_of_exponent_le hB (neg_le_neg (le_max_left _ _)))
        (by positivity) hc.le).trans (hU B hB x hx hx0 hxV)
    · exact (mul_le_mul (min_le_right _ _) (Real.rpow_le_rpow_of_exponent_le hB (neg_le_neg (le_max_right _ _)))
        (by positivity) hc'.le).trans (hE B hB x hx hx0 ⟨V, hV, hxV⟩)



end Erdos269Proof

end

/- Inlined local module QuantLogColumnDirections. -/
section


/-! The letters of an invariant jet, their directions, and their multiplicities. -/

namespace Erdos269Proof

open StrongSix.Thm1

abbrev QuantLogColumnLetter {n : ℕ} (pivot : Fin n) := Unit ⊕ {i : Fin n // i ≠ pivot}

noncomputable def quantLogColumnDirection {n : ℕ} (a : Fin n → ℤ) (pivot : Fin n) :
    QuantLogColumnLetter pivot → LieG ℂ 1 n
  | .inl _ => (1, 0)
  | .inr i =>
      (0, Pi.single i.val 1 - ((a i.val : ℂ) / (a pivot : ℂ)) • Pi.single pivot 1)

theorem quantLogColumnDirection_toric_pairing {n : ℕ}
    (a : Fin n → ℤ) (pivot : Fin n) (i : {i : Fin n // i ≠ pivot}) (b : Fin n → ℂ) :
    (∑ j, b j * (quantLogColumnDirection a pivot (.inr i)).2 j) =
      b i.val - ((a i.val : ℂ) / (a pivot : ℂ)) * b pivot := by
  let r := (a i.val : ℂ) / (a pivot : ℂ)
  have hsum (k : Fin n) : ∑ j, b j * (Pi.single k (1 : ℂ) : Fin n → ℂ) j = b k := by
    simp [Pi.single_apply]
  change (∑ j, b j * ((Pi.single i.val (1 : ℂ) : Fin n → ℂ) j -
    r * (Pi.single pivot (1 : ℂ) : Fin n → ℂ) j)) = _
  calc
    _ = (∑ j, b j * (Pi.single i.val (1 : ℂ) : Fin n → ℂ) j) -
        r * ∑ j, b j * (Pi.single pivot (1 : ℂ) : Fin n → ℂ) j := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    _ = _ := by rw [hsum, hsum]

def quantLogColumnAddCount {n : ℕ} {pivot : Fin n}
    (word : List (QuantLogColumnLetter pivot)) : ℕ := word.count (.inl ())

def quantLogColumnToricCount {n : ℕ} (pivot : Fin n)
    (word : List (QuantLogColumnLetter pivot)) (i : Fin n) : ℕ :=
  if h : i ≠ pivot then word.count (.inr ⟨i, h⟩) else 0

theorem quantLogColumnAddCount_nil {n : ℕ} (pivot : Fin n) :
    quantLogColumnAddCount ([] : List (QuantLogColumnLetter pivot)) = 0 := rfl

theorem quantLogColumnToricCount_nil {n : ℕ} (pivot i : Fin n) :
    quantLogColumnToricCount pivot [] i = 0 := by
  by_cases hi : i ≠ pivot <;> simp [quantLogColumnToricCount, hi]

theorem quantLogColumnAddCount_additive_cons {n : ℕ} {pivot : Fin n} (u : Unit)
    (word : List (QuantLogColumnLetter pivot)) :
    quantLogColumnAddCount (.inl u :: word) = quantLogColumnAddCount word + 1 := by
  cases u
  simp [quantLogColumnAddCount]

theorem quantLogColumnAddCount_toric_cons {n : ℕ} {pivot : Fin n}
    (i : {i : Fin n // i ≠ pivot}) (word : List (QuantLogColumnLetter pivot)) :
    quantLogColumnAddCount (.inr i :: word) = quantLogColumnAddCount word := by
  simp [quantLogColumnAddCount]

theorem quantLogColumnToricCount_additive_cons {n : ℕ} (pivot i : Fin n) (u : Unit)
    (word : List (QuantLogColumnLetter pivot)) :
    quantLogColumnToricCount pivot (.inl u :: word) i = quantLogColumnToricCount pivot word i := by
  by_cases hi : i ≠ pivot <;> simp [quantLogColumnToricCount, hi]

theorem quantLogColumnToricCount_toric_cons {n : ℕ} (pivot j : Fin n)
    (i : {i : Fin n // i ≠ pivot}) (word : List (QuantLogColumnLetter pivot)) :
    quantLogColumnToricCount pivot (.inr i :: word) j =
      quantLogColumnToricCount pivot word j + if j = i.val then 1 else 0 := by
  by_cases hj : j = pivot
  · subst j
    simp [quantLogColumnToricCount, Ne.symm i.property]
  · by_cases hji : j = i.val
    · subst j
      simp [quantLogColumnToricCount, i.property]
    · have hne : i ≠ (⟨j, hj⟩ : {i : Fin n // i ≠ pivot}) :=
        fun h => hji (congrArg Subtype.val h).symm
      simp [quantLogColumnToricCount, hj, hji, hne]

theorem quantLogColumnWord_count_length {n : ℕ} (pivot : Fin n)
    (word : List (QuantLogColumnLetter pivot)) :
    quantLogColumnAddCount word + ∑ i, quantLogColumnToricCount pivot word i = word.length := by
  induction word with
  | nil => simp [quantLogColumnAddCount_nil, quantLogColumnToricCount_nil]
  | cons letter word ih =>
    rcases letter with u | i
    · simp only [quantLogColumnAddCount_additive_cons, quantLogColumnToricCount_additive_cons,
        List.length_cons]
      omega
    · simp only [quantLogColumnAddCount_toric_cons, quantLogColumnToricCount_toric_cons,
        Finset.sum_add_distrib, List.length_cons]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      omega

end Erdos269Proof

end

/- Inlined local module QuantLogColumnSpan. -/
section



/-! The additive and pivot-complement directions span the prescribed Lie algebra. -/

namespace Erdos269Proof

open StrongSix.Thm1

theorem quantLogColumnDirection_span {n : ℕ}
    (a : Fin n → ℤ) (pivot : Fin n) (ha : a pivot ≠ 0) :
    Submodule.span ℂ (Set.range (quantLogColumnDirection a pivot)) =
      quantLogLie (fun i => (a i : ℚ)) := by
  classical
  have hp : (a pivot : ℂ) ≠ 0 := by exact_mod_cast ha
  let dir := quantLogColumnDirection a pivot
  let W := quantLogLie (fun i => (a i : ℚ))
  let A := Submodule.span ℂ (Set.range dir)
  have hW (w : LieG ℂ 1 n) : w ∈ W ↔ ∑ i, (a i : ℂ) * w.2 i = 0 := by
    simpa only [Rat.cast_intCast] using quantLogLie_toric_condition (fun i => (a i : ℚ)) w
  have hle : A ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u | i, rfl⟩
    · exact (hW _).mpr (by simp [dir, quantLogColumnDirection])
    · apply (hW _).mpr
      change ∑ j, (a j : ℂ) * (quantLogColumnDirection a pivot (.inr i)).2 j = 0
      rw [quantLogColumnDirection_toric_pairing]
      field_simp [hp]
      simp
  refine le_antisymm hle ?_
  intro w hw
  let w' := w.1 0 • dir (.inl ()) +
    ∑ i : {i : Fin n // i ≠ pivot}, w.2 i.val • dir (.inr i)
  have hw' : w' ∈ A := by
    exact A.add_mem
      (A.smul_mem _ (Submodule.subset_span (Set.mem_range_self _)))
      (A.sum_mem fun i _ => A.smul_mem _ (Submodule.subset_span (Set.mem_range_self _)))
  have h₀ : w'.1 = w.1 := by
    funext j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    simp [w', dir, quantLogColumnDirection, Prod.fst_sum]
  have h₁ (j : Fin n) (hj : j ≠ pivot) : w'.2 j = w.2 j := by
    simp only [w', Prod.snd_add, Prod.smul_snd, Prod.snd_sum, Finset.sum_apply,
      Pi.add_apply, Pi.smul_apply, dir, quantLogColumnDirection, Pi.zero_apply,
      smul_zero, zero_add, Pi.sub_apply, Pi.single_eq_of_ne hj, sub_zero]
    rw [Finset.sum_eq_single (⟨j, hj⟩ : {i : Fin n // i ≠ pivot})]
    · simp
    · intro i _ hi
      have hne : j ≠ i.val := fun h => hi (Subtype.ext h.symm)
      simp [Pi.single_eq_of_ne hne]
    · simp
  have he₁ := (hW w').mp (hle hw')
  have he₂ := (hW w).mp hw
  have hsum : (∑ j ∈ Finset.univ.erase pivot, (a j : ℂ) * w'.2 j) =
      ∑ j ∈ Finset.univ.erase pivot, (a j : ℂ) * w.2 j := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [h₁ j (Finset.mem_erase.mp hj).1]
  rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ pivot), hsum] at he₁
  rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ pivot)] at he₂
  have hPivot : w'.2 pivot = w.2 pivot :=
    (mul_right_inj' hp).mp (add_left_cancel (he₁.trans he₂.symm))
  have hwEq : w' = w := Prod.ext h₀ (funext fun j => by
    by_cases hj : j = pivot
    · simpa only [hj] using hPivot
    · exact h₁ j hj)
  exact hwEq ▸ hw'

end Erdos269Proof

end

/- Inlined local module QuantLogFeldman. -/
section


/-! Exponential denominator bounds for translated binomial polynomial jets. -/

namespace Erdos269Proof

open Polynomial Finset

private theorem rat_poly_smeval_descPochhammer (x : ℚ[X]) (k : ℕ) :
    (descPochhammer ℤ k).smeval x = ∏ j ∈ range k, (x - (j : ℚ[X])) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [descPochhammer_succ_right, smeval_mul, ih, prod_range_succ]
    simp [smeval_sub, smeval_natCast]

private theorem int_poly_map_choose_scaled_X {H D k : ℕ} (hk : k ≤ H)
    (hD : ∀ d, 1 ≤ d → d ≤ H → d ∣ D) :
    ∃ P : ℤ[X], P.map (Int.castRingHom ℚ) = Ring.choose ((D : ℚ[X]) * X) k := by
  cases k with
  | zero => exact ⟨1, by simp⟩
  | succ k =>
    let A (j : ℕ) : ℕ := D / (j + 1)
    have hmul (j : ℕ) (hj : j ≤ k) : A j * (j + 1) = D :=
      Nat.div_mul_cancel (hD (j + 1) (by omega) (by omega))
    have hmulQ (j : ℕ) (hj : j ≤ k) : (A j : ℚ[X]) * (j + 1) = (D : ℚ[X]) := by
      exact_mod_cast hmul j hj
    let P : ℤ[X] := (A k : ℤ[X]) * X * ∏ j ∈ range k, ((A j : ℤ[X]) * X - 1)
    refine ⟨P, ?_⟩
    have hfactor : (∏ j ∈ range k, ((D : ℚ[X]) * X - ((j : ℚ[X]) + 1))) =
        (k.factorial : ℚ[X]) * ∏ j ∈ range k, ((A j : ℚ[X]) * X - 1) := by
      rw [← prod_range_add_one_eq_factorial, Nat.cast_prod, ← prod_mul_distrib]
      apply prod_congr rfl
      intro j hj
      have h := hmulQ j (mem_range.mp hj).le
      push_cast
      calc
        (D : ℚ[X]) * X - ((j : ℚ[X]) + 1) =
            ((A j : ℚ[X]) * ((j : ℚ[X]) + 1)) * X - ((j : ℚ[X]) + 1) := by rw [h]
        _ = ((j : ℚ[X]) + 1) * ((A j : ℚ[X]) * X - 1) := by ring
    apply (mul_right_inj' (by exact_mod_cast Nat.factorial_ne_zero (k + 1) :
      ((k + 1).factorial : ℚ[X]) ≠ 0)).mp
    have hchoose : ((k + 1).factorial : ℚ[X]) * Ring.choose ((D : ℚ[X]) * X) (k + 1) =
        ∏ j ∈ range (k + 1), ((D : ℚ[X]) * X - (j : ℚ[X])) := by
      rw [← nsmul_eq_mul, ← Ring.descPochhammer_eq_factorial_smul_choose,
        rat_poly_smeval_descPochhammer]
    rw [hchoose, prod_range_succ']
    simp only [Nat.cast_zero, sub_zero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, P,
      Polynomial.map_mul, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_one, Polynomial.map_natCast]
    rw [hfactor, ← hmulQ k le_rfl]
    ring

private theorem int_poly_map_choose_scaled_X_add {H D k : ℕ} (hk : k ≤ H)
    (hD : ∀ d, 1 ≤ d → d ≤ H → d ∣ D) (z : ℤ) :
    ∃ P : ℤ[X], P.map (Int.castRingHom ℚ) =
      Ring.choose ((D : ℚ[X]) * X + (z : ℚ[X])) k := by
  rw [Ring.add_choose_eq k (Commute.all _ _)]
  classical
  have hterm (j : ℕ × ℕ) (hj : j ∈ antidiagonal k) : ∃ P : ℤ[X],
      P.map (Int.castRingHom ℚ) =
        Ring.choose ((D : ℚ[X]) * X) j.1 * Ring.choose (z : ℚ[X]) j.2 := by
    obtain ⟨Q, hQ⟩ := int_poly_map_choose_scaled_X
      ((HasAntidiagonal.antidiagonal.fst_le hj).trans hk) hD
    refine ⟨Q * ((Ring.choose z j.2 : ℤ) : ℤ[X]), ?_⟩
    rw [Polynomial.map_mul, hQ, Polynomial.map_intCast]
    congr 1
    exact Ring.map_choose (Int.castRingHom ℚ[X]) z j.2
  choose P hP using hterm
  let Q : ℕ × ℕ → ℤ[X] := fun j => if h : j ∈ antidiagonal k then P j h else 0
  refine ⟨∑ j ∈ antidiagonal k, Q j, ?_⟩
  rw [Polynomial.map_sum]
  exact sum_congr rfl (fun j hj => by simpa only [Q, dite_eq_left hj] using hP j hj)

set_option maxHeartbeats 1000000 in
/-- `D^m` clears the `m`th Taylor coefficient of any product of binomial
polynomials of degrees at most `H`, uniformly at all integer arguments. -/
theorem binomial_product_taylor_denominator {α : Type*} (s : Finset α) (k : α → ℕ)
    {H D : ℕ} (hk : ∀ i ∈ s, k i ≤ H) (hD : ∀ d, 1 ≤ d → d ≤ H → d ∣ D)
    (z : ℤ) (m : ℕ) : ∃ a : ℤ,
    (a : ℚ) = (D : ℚ) ^ m * ((taylor (z : ℚ)) (∏ i ∈ s, Ring.choose (X : ℚ[X]) (k i))).coeff m := by
  classical
  have hfactor i (hi : i ∈ s) := int_poly_map_choose_scaled_X_add (hk i hi) hD z
  choose P hP using hfactor
  let Q : α → ℤ[X] := fun i => if h : i ∈ s then P i h else 0
  let T : ℤ[X] := ∏ i ∈ s, Q i
  have hT : T.map (Int.castRingHom ℚ) =
      ∏ i ∈ s, Ring.choose ((D : ℚ[X]) * X + (z : ℚ[X])) (k i) := by
    rw [Polynomial.map_prod]
    exact prod_congr rfl (fun i hi => by simpa only [Q, dite_eq_left hi] using hP i hi)
  let R : ℚ[X] := ∏ i ∈ s, Ring.choose (X : ℚ[X]) (k i)
  have hcomp : ((taylor (z : ℚ)) R).comp (C (D : ℚ) * X) = T.map (Int.castRingHom ℚ) := by
    rw [hT, taylor_apply, comp_assoc]
    rw [← coe_compRingHom_apply R]
    dsimp only [R]
    rw [map_prod]
    apply prod_congr rfl
    intro i _
    rw [Ring.map_choose]
    simp only [coe_compRingHom_apply, add_comp, X_comp, C_comp]
    rw [C_eq_natCast, C_eq_intCast]
  have hcoeff := congrArg (fun p : ℚ[X] => p.coeff m) hcomp
  rw [comp_C_mul_X_coeff, coeff_map] at hcoeff
  exact ⟨T.coeff m, by simpa [mul_comm] using hcoeff.symm⟩

/-- A common exponential denominator for all normalized derivatives through
order `M` of products of binomial polynomials, as in the Feldman basis. -/
theorem binomial_product_common_taylor_denominator (H M : ℕ) :
    ∃ d : ℕ, 0 < d ∧ (d : ℝ) ≤ Real.exp ((Real.log 4 + 4) * H * M) ∧
      ∀ (α : Type) (s : Finset α) (k : α → ℕ), (∀ i ∈ s, k i ≤ H) →
        ∀ (z : ℤ) (m : ℕ), m ≤ M → ∃ a : ℤ,
          (a : ℚ) = (d : ℚ) * ((taylor (z : ℚ)) (∏ i ∈ s, Ring.choose (X : ℚ[X]) (k i))).coeff m := by
  refine ⟨Nat.lcmUpto H ^ M, pow_pos (Nat.lcmUpto_pos H) _, ?_, ?_⟩
  · have h := Chebyshev.psi_le_const_mul_self (x := H) (Nat.cast_nonneg H)
    rw [Chebyshev.psi_eq_log_lcmUpto] at h
    have hlcm : (0 : ℝ) < Nat.lcmUpto H := by exact_mod_cast Nat.lcmUpto_pos H
    rw [← Real.log_le_iff_le_exp (by exact_mod_cast pow_pos (Nat.lcmUpto_pos H) M),
      Nat.cast_pow, Real.log_pow]
    simpa only [mul_comm (M : ℝ)] using (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg M))
  · intro α s k hk z m hm
    have hD d (hd : 1 ≤ d) (hle : d ≤ H) : d ∣ Nat.lcmUpto H :=
      Finset.dvd_lcm (s := Icc 1 H) (f := id) (mem_Icc.mpr ⟨hd, hle⟩)
    obtain ⟨a, ha⟩ := binomial_product_taylor_denominator s k hk hD z m
    refine ⟨(Nat.lcmUpto H : ℤ) ^ (M - m) * a, ?_⟩
    push_cast
    rw [ha, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hm]

end Erdos269Proof

end

/- Inlined local module QuantLogAdditiveGrowth. -/
section


/-! Growth of additive Feldman polynomials and their normalized derivatives. -/

namespace Erdos269Proof

open Polynomial Finset

noncomputable def quantLogAdditivePolynomial (H k : ℕ) : ℂ[X] :=
  (Ring.choose (X : ℂ[X]) H) ^ (k / H) * Ring.choose (X : ℂ[X]) (k % H)

private theorem additive_smeval_descPochhammer (x : ℂ[X]) (n : ℕ) :
    (descPochhammer ℤ n).smeval x = ∏ j ∈ range n, (x - (j : ℂ[X])) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [descPochhammer_succ_right, smeval_mul, ih, prod_range_succ]
    simp [smeval_sub, smeval_natCast]

theorem quantLogBinomial_factorization (n : ℕ) :
    C (n.factorial : ℂ) * Ring.choose (X : ℂ[X]) n =
      ∏ j ∈ range n, ((X : ℂ[X]) - C (j : ℂ)) := by
  simp only [C_eq_natCast]
  rw [← nsmul_eq_mul, ← Ring.descPochhammer_eq_factorial_smul_choose,
    additive_smeval_descPochhammer]

theorem quantLogBinomial_eval_factorial_bound (n : ℕ) {B : ℝ} {w : ℂ}
    (hw : ‖w‖ ≤ B) :
    ‖(Ring.choose (X : ℂ[X]) n).eval w‖ ≤
      (B + (n : ℝ)) ^ n / (n.factorial : ℝ) := by
  have heval : (n.factorial : ℂ) * (Ring.choose (X : ℂ[X]) n).eval w =
      ∏ j ∈ range n, (w - (j : ℂ)) := by
    have h := congrArg (eval w) (quantLogBinomial_factorization n)
    simpa only [eval_mul, eval_C, eval_prod, eval_sub, eval_X] using h
  apply (le_div_iff₀ (by exact_mod_cast Nat.factorial_pos n)).mpr
  calc
    _ = ‖(n.factorial : ℂ) * (Ring.choose (X : ℂ[X]) n).eval w‖ := by
      rw [norm_mul, Complex.norm_natCast, mul_comm]
    _ = ∏ j ∈ range n, ‖w - (j : ℂ)‖ := by rw [heval, norm_prod]
    _ ≤ ∏ _j ∈ range n, (B + (n : ℝ)) := by
      apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro j hj
      have hjn : (j : ℝ) ≤ n := by exact_mod_cast (Finset.mem_range.mp hj).le
      exact (norm_sub_le _ _).trans (by
        simpa only [Complex.norm_natCast] using add_le_add hw hjn)
    _ = _ := by simp

theorem quantLogBinomial_eval_log_growth {n : ℕ} (hn : 0 < n)
    {B : ℝ} {w : ℂ} (hw : ‖w‖ ≤ B) :
    ‖(Ring.choose (X : ℂ[X]) n).eval w‖ ≤
      Real.exp ((n : ℝ) * (1 + Real.log (1 + B / n))) := by
  have hB : 0 ≤ B := (norm_nonneg w).trans hw
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hratio : 0 < 1 + B / (n : ℝ) := by positivity
  refine (quantLogBinomial_eval_factorial_bound n hw).trans ?_
  calc
    (B + (n : ℝ)) ^ n / (n.factorial : ℝ) =
        ((n : ℝ) ^ n / (n.factorial : ℝ)) * (1 + B / n) ^ n := by
      rw [div_mul_eq_mul_div, ← mul_pow]
      congr 2
      field_simp
      ring
    _ ≤ Real.exp n * (1 + B / (n : ℝ)) ^ n :=
      mul_le_mul_of_nonneg_right (Real.pow_div_factorial_le_exp (n : ℝ) hnR.le n) (by positivity)
    _ = _ := by
      rw [show (1 + B / (n : ℝ)) ^ n =
          Real.exp ((n : ℝ) * Real.log (1 + B / n)) by
            rw [Real.exp_nat_mul, Real.exp_log hratio],
        ← Real.exp_add]
      congr 1
      ring

theorem quantLogBinomial_eval_short_growth (n : ℕ) {B : ℝ} {w : ℂ}
    (hw : ‖w‖ ≤ B) :
    ‖(Ring.choose (X : ℂ[X]) n).eval w‖ ≤ Real.exp ((n : ℝ) + B) := by
  have hB : 0 ≤ B := (norm_nonneg w).trans hw
  by_cases hn : n = 0
  · subst n
    simp only [Ring.choose_zero_right, eval_one, norm_one, Nat.cast_zero, zero_add]
    exact Real.one_le_exp hB
  · have hnR : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    refine (quantLogBinomial_eval_log_growth (Nat.pos_of_ne_zero hn) hw).trans ?_
    apply Real.exp_le_exp.mpr
    have hlog := Real.log_le_sub_one_of_pos (show 0 < 1 + B / (n : ℝ) by positivity)
    have hmul := mul_le_mul_of_nonneg_left hlog hnR.le
    rw [show (n : ℝ) * ((1 + B / (n : ℝ)) - 1) = B by field_simp; ring] at hmul
    linarith

theorem quantLogAdditivePolynomial_eval_growth {H k : ℕ} (hH : 0 < H)
    {B : ℝ} {w : ℂ} (hw : ‖w‖ ≤ B) :
    ‖(quantLogAdditivePolynomial H k).eval w‖ ≤
      Real.exp ((k : ℝ) * (1 + Real.log (1 + B / H)) + B) := by
  let A := 1 + Real.log (1 + B / (H : ℝ))
  have hB : 0 ≤ B := (norm_nonneg w).trans hw
  have hA : 1 ≤ A := by
    have hlog : 0 ≤ Real.log (1 + B / (H : ℝ)) :=
      Real.log_nonneg (le_add_of_nonneg_right (div_nonneg hB (Nat.cast_nonneg _)))
    dsimp [A]
    linarith
  have hHblock := quantLogBinomial_eval_log_growth hH hw
  have htail := quantLogBinomial_eval_short_growth (k % H) hw
  have hsplit : ((k / H : ℕ) : ℝ) * (H : ℝ) + ((k % H : ℕ) : ℝ) = (k : ℝ) := by
    exact_mod_cast (show (k / H) * H + k % H = k by
      rw [mul_comm (k / H), add_comm]; exact Nat.mod_add_div k H)
  simp only [quantLogAdditivePolynomial, eval_mul, eval_pow, norm_mul, norm_pow]
  change _ ≤ Real.exp ((k : ℝ) * A + B)
  calc
    _ ≤ Real.exp ((H : ℝ) * A) ^ (k / H) * Real.exp ((↑(k % H) : ℝ) + B) :=
      mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hHblock _) htail
        (norm_nonneg _) (by positivity)
    _ = Real.exp (((k / H : ℕ) : ℝ) * ((H : ℝ) * A) + (((k % H : ℕ) : ℝ) + B)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have hrem := mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg (α := ℝ) (k % H))
      rw [mul_one] at hrem
      rw [← hsplit, add_mul]
      linarith

private theorem additive_iteratedDeriv_eval (p : ℂ[X]) (m : ℕ) :
    iteratedDeriv m (fun w : ℂ => p.eval w) =
      fun w => (((Polynomial.derivative : ℂ[X] → ℂ[X])^[m]) p).eval w := by
  induction m generalizing p with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ', Function.iterate_succ_apply]
    rw [show deriv (fun w : ℂ => p.eval w) = fun w => p.derivative.eval w by
      funext w
      exact p.deriv]
    exact ih p.derivative

theorem quantLog_taylor_coeff_eq_normalized_derivative (p : ℂ[X]) (m : ℕ) (z : ℂ) :
    ((Polynomial.taylor z) p).coeff m =
      iteratedDeriv m (fun w : ℂ => p.eval w) z / (m.factorial : ℂ) := by
  rw [additive_iteratedDeriv_eval, ← Polynomial.factorial_smul_hasseDeriv,
    Polynomial.taylor_coeff]
  rw [LinearMap.smul_apply]
  change (hasseDeriv m p).eval z =
    (m.factorial • hasseDeriv m p).eval z / (m.factorial : ℂ)
  rw [eval_smul, nsmul_eq_mul]
  have hm : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  field_simp [hm]

theorem quantLogAdditivePolynomial_taylor_coeff_bound {H : ℕ} (hH : 0 < H)
    (k m : ℕ) {R : ℝ} {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖((Polynomial.taylor z) (quantLogAdditivePolynomial H k)).coeff m‖ ≤
      Real.exp ((k : ℝ) * (1 + Real.log (1 + (R + 1) / H)) + R + 1) := by
  let p := quantLogAdditivePolynomial H k
  let bound := Real.exp ((k : ℝ) * (1 + Real.log (1 + (R + 1) / H)) + R + 1)
  have hSphere (w : ℂ) (hw : w ∈ Metric.sphere z 1) : ‖p.eval w‖ ≤ bound := by
    have hd : ‖w - z‖ = 1 := mem_sphere_iff_norm.mp hw
    have hrad : ‖w‖ ≤ R + 1 := by
      rw [← sub_add_cancel w z]
      exact (norm_add_le _ _).trans (by linarith)
    have h := quantLogAdditivePolynomial_eval_growth (k := k) hH hrad
    simpa only [p, bound, add_assoc] using h
  have hCauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m
    (show (0 : ℝ) < 1 by norm_num) p.differentiable.diffContOnCl hSphere
  change ‖((Polynomial.taylor z) p).coeff m‖ ≤ bound
  rw [quantLog_taylor_coeff_eq_normalized_derivative, norm_div, Complex.norm_natCast]
  apply (div_le_iff₀ (show 0 < (m.factorial : ℝ) by exact_mod_cast Nat.factorial_pos m)).mpr
  simpa only [one_pow, div_one, mul_comm bound] using hCauchy

theorem quantLogAdditivePolynomial_normalized_derivative_bound {H : ℕ} (hH : 0 < H)
    (k m : ℕ) {R : ℝ} {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖iteratedDeriv m (fun w : ℂ => (quantLogAdditivePolynomial H k).eval w) z /
      (m.factorial : ℂ)‖ ≤
      Real.exp ((k : ℝ) * (1 + Real.log (1 + (R + 1) / H)) + R + 1) := by
  rw [← quantLog_taylor_coeff_eq_normalized_derivative]
  exact quantLogAdditivePolynomial_taylor_coeff_bound hH k m hz

end Erdos269Proof

end

/- Inlined local module QuantLogAdditiveGrowthBasis. -/
section


/-! Degree, leading coefficients, and rational denominators of additive blocks. -/

namespace Erdos269Proof

open Polynomial Finset

theorem quantLogBinomial_natDegree (n : ℕ) :
    (Ring.choose (X : ℂ[X]) n).natDegree = n := by
  have h := congrArg natDegree (quantLogBinomial_factorization n)
  rw [natDegree_C_mul (by exact_mod_cast Nat.factorial_ne_zero n),
    natDegree_prod_of_monic (range n) (fun j : ℕ => (X : ℂ[X]) - C (j : ℂ))
      (fun j _ => monic_X_sub_C (j : ℂ))] at h
  simpa only [natDegree_X_sub_C, sum_const, card_range, nsmul_eq_mul, Nat.cast_id,
    mul_one] using h

theorem quantLogBinomial_leadingCoeff (n : ℕ) :
    (Ring.choose (X : ℂ[X]) n).leadingCoeff = (n.factorial : ℂ)⁻¹ := by
  have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have h := congrArg leadingCoeff (quantLogBinomial_factorization n)
  have hm : (∏ j ∈ range n, ((X : ℂ[X]) - C (j : ℂ))).Monic :=
    monic_prod_X_sub_C (fun j : ℕ => (j : ℂ)) (range n)
  rw [leadingCoeff_mul, leadingCoeff_C, hm.leadingCoeff] at h
  apply (mul_right_inj' hn).mp
  rwa [mul_inv_cancel₀ hn]

theorem quantLogAdditivePolynomial_leadingCoeff (H k : ℕ) :
    (quantLogAdditivePolynomial H k).leadingCoeff =
      ((H.factorial : ℂ)⁻¹) ^ (k / H) * (((k % H).factorial : ℂ)⁻¹) := by
  rw [quantLogAdditivePolynomial, leadingCoeff_mul, leadingCoeff_pow,
    quantLogBinomial_leadingCoeff, quantLogBinomial_leadingCoeff]

theorem quantLogAdditivePolynomial_leadingCoeff_ne_zero (H k : ℕ) :
    (quantLogAdditivePolynomial H k).leadingCoeff ≠ 0 := by
  rw [quantLogAdditivePolynomial_leadingCoeff]
  exact mul_ne_zero
    (pow_ne_zero _ (inv_ne_zero (by exact_mod_cast Nat.factorial_ne_zero H)))
    (inv_ne_zero (by exact_mod_cast Nat.factorial_ne_zero (k % H)))

theorem quantLogAdditivePolynomial_natDegree (H k : ℕ) :
    (quantLogAdditivePolynomial H k).natDegree = k := by
  have hchoose : ∀ n, Ring.choose (X : ℂ[X]) n ≠ 0 := by
    intro n
    apply leadingCoeff_ne_zero.mp
    rw [quantLogBinomial_leadingCoeff]
    exact inv_ne_zero (by exact_mod_cast Nat.factorial_ne_zero n)
  rw [quantLogAdditivePolynomial, natDegree_mul (pow_ne_zero _ (hchoose H)) (hchoose _),
    natDegree_pow, quantLogBinomial_natDegree, quantLogBinomial_natDegree]
  rw [add_comm, mul_comm (k / H)]
  exact Nat.mod_add_div k H

noncomputable def quantLogAdditiveRationalPolynomial (H k : ℕ) : ℚ[X] :=
  (Ring.choose (X : ℚ[X]) H) ^ (k / H) * Ring.choose (X : ℚ[X]) (k % H)

theorem quantLogAdditiveRationalPolynomial_map (H k : ℕ) :
    (quantLogAdditiveRationalPolynomial H k).map (algebraMap ℚ ℂ) =
      quantLogAdditivePolynomial H k := by
  have hchoose (n : ℕ) :
      (Ring.choose (X : ℚ[X]) n).map (algebraMap ℚ ℂ) = Ring.choose (X : ℂ[X]) n := by
    change (Polynomial.mapRingHom (algebraMap ℚ ℂ)) (Ring.choose (X : ℚ[X]) n) =
      Ring.choose (X : ℂ[X]) n
    rw [Ring.map_choose]
    simp
  simp only [quantLogAdditiveRationalPolynomial, quantLogAdditivePolynomial, Polynomial.map_mul,
    Polynomial.map_pow, hchoose]

theorem quantLogAdditiveRationalPolynomial_natDegree (H k : ℕ) :
    (quantLogAdditiveRationalPolynomial H k).natDegree = k := by
  rw [← natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective,
    quantLogAdditiveRationalPolynomial_map, quantLogAdditivePolynomial_natDegree]

theorem quantLogAdditiveRationalPolynomial_leadingCoeff_ne_zero (H k : ℕ) :
    (quantLogAdditiveRationalPolynomial H k).leadingCoeff ≠ 0 := by
  apply leadingCoeff_ne_zero.mpr
  intro h
  have hc := congrArg (Polynomial.map (algebraMap ℚ ℂ)) h
  rw [quantLogAdditiveRationalPolynomial_map, Polynomial.map_zero] at hc
  exact (leadingCoeff_ne_zero.mp (quantLogAdditivePolynomial_leadingCoeff_ne_zero H k)) hc

theorem quantLogAdditiveRationalPolynomial_cast_taylor_coeff (H k m : ℕ) (z : ℚ) :
    ((((taylor z) (quantLogAdditiveRationalPolynomial H k)).coeff m : ℚ) : ℂ) =
      ((taylor (z : ℂ)) (quantLogAdditivePolynomial H k)).coeff m := by
  change (algebraMap ℚ ℂ) (((taylor z) (quantLogAdditiveRationalPolynomial H k)).coeff m) = _
  rw [← Polynomial.coeff_map, Polynomial.map_taylor, quantLogAdditiveRationalPolynomial_map,
    eq_ratCast (algebraMap ℚ ℂ) z]

noncomputable def quantLogAdditiveRationalSequence (H : ℕ) : Polynomial.Sequence ℚ where
  elems' := quantLogAdditiveRationalPolynomial H
  degree_eq' k := by
    rw [degree_eq_natDegree (leadingCoeff_ne_zero.mp
      (quantLogAdditiveRationalPolynomial_leadingCoeff_ne_zero H k)),
      quantLogAdditiveRationalPolynomial_natDegree]

theorem quantLogAdditiveRationalPolynomial_span_degreeLE (H K : ℕ) :
    Submodule.span ℚ (quantLogAdditiveRationalPolynomial H '' Set.Iic K) =
      Polynomial.degreeLE ℚ K := by
  exact (quantLogAdditiveRationalSequence H).span_degreeLE
    (fun i _ => isUnit_iff_ne_zero.mpr
      (quantLogAdditiveRationalPolynomial_leadingCoeff_ne_zero H i))

theorem quantLogAdditiveRationalPolynomial_common_taylor_denominator {H : ℕ}
    (hH : 0 < H) (M : ℕ) :
    ∃ d : ℕ, 0 < d ∧ (d : ℝ) ≤ Real.exp ((Real.log 4 + 4) * H * M) ∧
      ∀ (k : ℕ) (z : ℤ) (m : ℕ), m ≤ M → ∃ a : ℤ,
        (a : ℚ) = (d : ℚ) * ((taylor (z : ℚ)) (quantLogAdditiveRationalPolynomial H k)).coeff m := by
  obtain ⟨d, hd, hbound, hclear⟩ := binomial_product_common_taylor_denominator H M
  refine ⟨d, hd, hbound, ?_⟩
  intro k z m hm
  let q := k / H
  let degrees (j : ℕ) := if j < q then H else k % H
  have hdegrees : ∀ j ∈ range (q + 1), degrees j ≤ H := by
    intro j _
    by_cases hj : j < q
    · simp only [degrees, hj, ite_true, le_refl]
    · simpa only [degrees, hj, ite_false] using (Nat.mod_lt k hH).le
  have hprod : (∏ j ∈ range (q + 1), Ring.choose (X : ℚ[X]) (degrees j)) =
      quantLogAdditiveRationalPolynomial H k := by
    rw [prod_range_succ]
    have heq : (∏ j ∈ range q, Ring.choose (X : ℚ[X]) (degrees j)) =
        (Ring.choose (X : ℚ[X]) H) ^ q := by
      calc
        _ = ∏ _j ∈ range q, Ring.choose (X : ℚ[X]) H := by
          apply prod_congr rfl
          intro j hj
          rw [show degrees j = H by simp only [degrees, mem_range.mp hj, ite_true]]
        _ = _ := by simp
    rw [heq]
    simp only [degrees, lt_irrefl, ite_false, quantLogAdditiveRationalPolynomial, q]
  obtain ⟨a, ha⟩ := hclear ℕ (range (q + 1)) degrees hdegrees z m hm
  exact ⟨a, by simpa only [hprod] using ha⟩

end Erdos269Proof

end

/- Inlined local module QuantLogPerturbation. -/
section


/-! The analytic perturbation of prime-power interpolation nodes onto a character hyperplane. -/

namespace Erdos269Proof

open Complex

noncomputable def logHyperplaneProjection {ι : Type*} [Fintype ι] [DecidableEq ι]
    (logs : ι → ℂ) (a : ι → ℤ) (j : ι) : ι → ℂ :=
  fun i => logs i - if i = j then (∑ k, (a k : ℂ) * logs k) / (a j : ℂ) else 0

theorem logHyperplaneProjection_pairing {ι : Type*} [Fintype ι] [DecidableEq ι]
    (logs : ι → ℂ) (a b : ι → ℤ) (j : ι) :
    ∑ i, (b i : ℂ) * logHyperplaneProjection logs a j i =
      (∑ i, (b i : ℂ) * logs i) - (b j : ℂ) * ((∑ k, (a k : ℂ) * logs k) / (a j : ℂ)) := by
  simp [logHyperplaneProjection, mul_sub, Finset.sum_sub_distrib, mul_ite]

theorem logHyperplaneProjection_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    (logs : ι → ℂ) {a : ι → ℤ} {j : ι} (ha : a j ≠ 0) :
    ∑ i, (a i : ℂ) * logHyperplaneProjection logs a j i = 0 := by
  rw [logHyperplaneProjection_pairing, mul_div_cancel₀ _ (Int.cast_ne_zero.mpr ha), sub_self]

theorem norm_exp_sub_exp_le {u v : ℂ} (h : ‖v‖ ≤ 1) :
    ‖Complex.exp (u + v) - Complex.exp u‖ ≤ 2 * ‖v‖ * ‖Complex.exp u‖ := by
  rw [Complex.exp_add, show Complex.exp u * Complex.exp v - Complex.exp u =
    Complex.exp u * (Complex.exp v - 1) by ring, norm_mul, mul_comm (2 * ‖v‖)]
  exact mul_le_mul_of_nonneg_left (Complex.norm_exp_sub_one_le h) (norm_nonneg _)

theorem logHyperplaneProjection_exp_perturbation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (logs : ι → ℂ) (a b : ι → ℤ) (j : ι) (z : ℂ)
    (hsmall : ‖z * (b j : ℂ) * ((∑ k, (a k : ℂ) * logs k) / (a j : ℂ))‖ ≤ 1) :
    ‖Complex.exp (z * ∑ i, (b i : ℂ) * logHyperplaneProjection logs a j i) -
        Complex.exp (z * ∑ i, (b i : ℂ) * logs i)‖ ≤
      2 * ‖z * (b j : ℂ) * ((∑ k, (a k : ℂ) * logs k) / (a j : ℂ))‖ *
        ‖Complex.exp (z * ∑ i, (b i : ℂ) * logs i)‖ := by
  let u : ℂ := z * ∑ i, (b i : ℂ) * logs i
  let v : ℂ := z * (b j : ℂ) * ((∑ k, (a k : ℂ) * logs k) / (a j : ℂ))
  have harg : z * ∑ i, (b i : ℂ) * logHyperplaneProjection logs a j i = u + -v := by
    rw [logHyperplaneProjection_pairing]
    dsimp [u, v]
    ring
  rw [harg]
  simpa only [norm_neg] using norm_exp_sub_exp_le
    (u := u) (v := -v) (by simpa only [norm_neg] using hsmall)

theorem exp_primeLogForm_complex {ι : Type*} [Fintype ι] {p : ι → ℕ}
    (hp : ∀ i, 0 < p i) (a : ι → ℤ) :
    Complex.exp (∑ i, (a i : ℂ) * (Real.log (p i) : ℂ)) = ∏ i, (p i : ℂ) ^ a i := by
  rw [Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  rw [Complex.exp_int_mul]
  simp only [← Complex.ofReal_exp, Real.exp_log (show (0 : ℝ) < p i by exact_mod_cast hp i),
    Complex.ofReal_natCast]

end Erdos269Proof

end

/- Inlined local module QuantLogLineJets. -/
section
/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/


/-! Line and divided-difference lemmas from `StrongSix/Thm1/Lines.lean` and `StrongSix/Thm1/Taylor.lean`, scoped locally to keep the pinned interpolation proof independent of the full upstream build. -/

/-!
# Iterated derivatives along a line

Let `f : E → ℂ` be analytic (`ContDiff ℂ ω f`), `w : Fin t → E` and `ζ ∈ E`. For
`g z = D^t f (z • ζ) (w)` we show

  `iteratedDeriv k g z = D^{t+k} f (z • ζ) (w, ζ, …, ζ)`        (`iteratedDeriv_line`).

The proof peels one direction off an iterated derivative, using symmetry of iterated
derivatives of analytic functions (`peel`).
-/

open Function
open scoped ContDiff

namespace Erdos269Proof.QuantLogLineJets

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Moving the last argument to the front. -/
theorem comp_finRotate_symm {α : Type*} {k : ℕ} (m : Fin (k + 1) → α) :
    m ∘ (finRotate (k + 1)).symm = Fin.cons (m (Fin.last k)) (Fin.init m) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · have : (finRotate (k + 1)).symm 0 = Fin.last k := by
      rw [Equiv.symm_apply_eq, finRotate_last]
    simp [this]
  · have : (finRotate (k + 1)).symm j.succ = j.castSucc := by
      rw [Equiv.symm_apply_eq]
      ext
      rw [show j.castSucc = (⟨(j : ℕ), by omega⟩ : Fin (k + 1)) from rfl, finRotate_of_lt j.isLt]
      simp
    simp [this, Fin.init]

/-- **Peeling the last direction.** -/
theorem peel {f : E → ℂ} (hf : ContDiff ℂ ω f) (k : ℕ) (x : E) (m : Fin (k + 1) → E) :
    iteratedFDeriv ℂ (k + 1) f x m =
      fderiv ℂ (fun y => iteratedFDeriv ℂ k f y (Fin.init m)) x (m (Fin.last k)) := by
  have hd : DifferentiableAt ℂ (iteratedFDeriv ℂ k f) x :=
    (hf.differentiable_iteratedFDeriv (by exact_mod_cast WithTop.coe_lt_top _)) x
  rw [← hf.contDiffAt.iteratedFDeriv_comp_perm m (finRotate (k + 1)).symm, comp_finRotate_symm,
    hd.iteratedFDeriv_succ_apply_left']
  simp

/-- `w` followed by `k` copies of `ζ`. -/
def ext {t : ℕ} (w : Fin t → E) (ζ : E) : (k : ℕ) → Fin (t + k) → E
  | 0 => w
  | k + 1 => Fin.snoc (α := fun _ => E) (ext w ζ k) ζ

theorem differentiable_iteratedFDeriv_apply {f : E → ℂ} (hf : ContDiff ℂ ω f) (k : ℕ)
    (v : Fin k → E) : Differentiable ℂ (fun y => iteratedFDeriv ℂ k f y v) := fun x =>
  ((hf.differentiable_iteratedFDeriv (by exact_mod_cast WithTop.coe_lt_top _)) x).continuousMultilinear_apply_const v

theorem hasDerivAt_line {f : E → ℂ} (hf : ContDiff ℂ ω f) {t : ℕ} (w : Fin t → E) (ζ : E)
    (k : ℕ) (z : ℂ) :
    HasDerivAt (fun z : ℂ => iteratedFDeriv ℂ (t + k) f (z • ζ) (ext w ζ k))
      (iteratedFDeriv ℂ (t + k + 1) f (z • ζ) (ext w ζ (k + 1))) z := by
  have hH := differentiable_iteratedFDeriv_apply hf (t + k) (ext w ζ k)
  have hline : HasDerivAt (fun z : ℂ => z • ζ) ζ z := by
    simpa using (hasDerivAt_id z).smul_const ζ
  have := (hH (z • ζ)).hasFDerivAt.comp_hasDerivAt z hline
  refine this.congr_deriv ?_
  rw [peel hf]
  simp [ext, Fin.init_snoc, Fin.snoc_last]

/-- **Iterated derivatives along a line.** -/
theorem iteratedDeriv_line {f : E → ℂ} (hf : ContDiff ℂ ω f) {t : ℕ} (w : Fin t → E) (ζ : E)
    (k : ℕ) :
    iteratedDeriv k (fun z : ℂ => iteratedFDeriv ℂ t f (z • ζ) w) =
      fun z => iteratedFDeriv ℂ (t + k) f (z • ζ) (ext w ζ k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext z
    exact (hasDerivAt_line hf w ζ k z).deriv

theorem differentiable_line {f : E → ℂ} (hf : ContDiff ℂ ω f) {t : ℕ} (w : Fin t → E) (ζ : E) :
    Differentiable ℂ (fun z : ℂ => iteratedFDeriv ℂ t f (z • ζ) w) := fun z => by
  exact (hasDerivAt_line hf w ζ 0 z).differentiableAt

end Erdos269Proof.QuantLogLineJets

/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/

/-!
# One-variable Taylor data via iterated `dslope`

For `g : ℂ → ℂ` put `tc k g = ((swap dslope 0)^[k] g) 0`. Then:

* `taylor_split`: for every `K` and `z` (no hypothesis on `g`),
  `g z = Σ_{k<K} tc k g · z^k + z^K · ((swap dslope 0)^[K] g) z`;
* `tc_mul_factorial`: for `g` entire, `tc k g · k! = iteratedDeriv k g 0`;
* `differentiable_iterate_dslope`: the remainder is entire when `g` is.
-/

open Complex Finset Function

namespace Erdos269Proof.QuantLogLineJets

/-- The `k`-th Taylor coefficient of `g` at `0`, computed by iterated `dslope`. -/
noncomputable def tc (k : ℕ) (g : ℂ → ℂ) : ℂ := (swap dslope (0 : ℂ))^[k] g 0

theorem tc_zero (g : ℂ → ℂ) : tc 0 g = g 0 := rfl

theorem tc_succ (k : ℕ) (g : ℂ → ℂ) : tc (k + 1) g = tc k (dslope g 0) := by
  simp only [tc, iterate_succ_apply, swap]

theorem differentiable_dslope {g : ℂ → ℂ} (hg : Differentiable ℂ g) :
    Differentiable ℂ (dslope g 0) := by
  have := (differentiableOn_dslope (s := Set.univ) (f := g) (c := 0) Filter.univ_mem).mpr
    hg.differentiableOn
  exact fun w => (this w trivial).differentiableAt Filter.univ_mem

theorem differentiable_iterate_dslope {g : ℂ → ℂ} (hg : Differentiable ℂ g) (K : ℕ) :
    Differentiable ℂ ((swap dslope (0 : ℂ))^[K] g) := by
  induction K generalizing g with
  | zero => exact hg
  | succ K ih =>
    rw [iterate_succ_apply]
    exact ih (differentiable_dslope hg)

/-- `g z = g 0 + z · (dslope g 0) z`. -/
theorem eq_add_mul_dslope (g : ℂ → ℂ) (z : ℂ) : g z = g 0 + z * dslope g 0 z := by
  have h := sub_smul_dslope g 0 z
  rw [sub_zero, smul_eq_mul] at h
  rw [h]; ring

/-- **Exact Taylor split.** -/
theorem taylor_split (g : ℂ → ℂ) (K : ℕ) (z : ℂ) :
    g z = ∑ k ∈ range K, tc k g * z ^ k + z ^ K * (swap dslope (0 : ℂ))^[K] g z := by
  induction K generalizing g with
  | zero => simp
  | succ K ih =>
    rw [ih g, sum_range_succ, iterate_succ_apply']
    have h := eq_add_mul_dslope ((swap dslope (0 : ℂ))^[K] g) z
    rw [h]
    simp only [tc, swap]
    ring

/-- `iteratedDeriv (k+1) (z ↦ z · u z) w = (k+1) · iteratedDeriv k u w + w · iteratedDeriv (k+1) u w`. -/
theorem iteratedDeriv_id_mul {u : ℂ → ℂ} (hu : Differentiable ℂ u) (k : ℕ) :
    iteratedDeriv (k + 1) (fun z => z * u z) =
      fun w => (k + 1 : ℂ) * iteratedDeriv k u w + w * iteratedDeriv (k + 1) u w := by
  have hc : ContDiff ℂ ⊤ u := hu.contDiff
  have hd : ∀ m : ℕ, Differentiable ℂ (iteratedDeriv m u) := fun m =>
    hc.differentiable_iteratedDeriv m (WithTop.coe_lt_top _)
  induction k with
  | zero =>
    rw [zero_add, iteratedDeriv_one]
    funext w
    have : HasDerivAt (fun z => z * u z) (1 * u w + w * deriv u w) w :=
      (hasDerivAt_id w).mul (hu w).hasDerivAt
    rw [this.deriv, iteratedDeriv_zero, iteratedDeriv_one]
    push_cast; ring
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext w
    have h1 : HasDerivAt (fun w => (k + 1 : ℂ) * iteratedDeriv k u w + w * iteratedDeriv (k + 1) u w)
        ((k + 1 : ℂ) * deriv (iteratedDeriv k u) w +
          (1 * iteratedDeriv (k + 1) u w + w * deriv (iteratedDeriv (k + 1) u) w)) w :=
      (((hd k) w).hasDerivAt.const_mul _).add ((hasDerivAt_id w).mul ((hd (k + 1)) w).hasDerivAt)
    rw [h1.deriv, ← iteratedDeriv_succ, ← iteratedDeriv_succ]
    push_cast; ring

/-- **Taylor coefficients.** For `g` entire, `tc k g · k! = iteratedDeriv k g 0`. -/
theorem tc_mul_factorial {g : ℂ → ℂ} (hg : Differentiable ℂ g) (k : ℕ) :
    tc k g * k.factorial = iteratedDeriv k g 0 := by
  induction k generalizing g with
  | zero => simp [tc_zero]
  | succ k ih =>
    have hh := differentiable_dslope hg
    rw [tc_succ]
    have hgeq : g = fun z => g 0 + z * dslope g 0 z := funext (eq_add_mul_dslope g)
    have hderiv : iteratedDeriv (k + 1) g = iteratedDeriv (k + 1) (fun z => z * dslope g 0 z) := by
      conv_lhs => rw [hgeq]
      rw [iteratedDeriv_succ', iteratedDeriv_succ']
      congr 1
      funext w
      have h1 : HasDerivAt (fun z => g 0 + z * dslope g 0 z) (1 * dslope g 0 w + w * deriv (dslope g 0) w) w :=
        ((hasDerivAt_id w).mul (hh w).hasDerivAt).const_add _
      have h2 : HasDerivAt (fun z => z * dslope g 0 z) (1 * dslope g 0 w + w * deriv (dslope g 0) w) w :=
        (hasDerivAt_id w).mul (hh w).hasDerivAt
      rw [h1.deriv, h2.deriv]
    rw [hderiv, iteratedDeriv_id_mul hh k]
    simp only [zero_mul, add_zero]
    rw [← ih hh, Nat.factorial_succ]
    push_cast; ring

end Erdos269Proof.QuantLogLineJets


end

/- Inlined local module QuantLogJetSpan. -/
section


/-! The space of low Taylor rows for jets along a fixed line. -/

namespace Erdos269Proof

open Finset Module

private def jetCutCount {r m : ℕ} (u : Fin m → Fin (r + 1)) (j : Fin r) : ℕ :=
  (univ.filter fun i => j.castSucc < u i).card

private theorem jetCutCount_sort {r m : ℕ} (u : Fin m → Fin (r + 1)) (j : Fin r) :
    jetCutCount (u ∘ Tuple.sort u) j = jetCutCount u j := by
  apply Finset.card_equiv (Tuple.sort u)
  simp

private theorem monotone_eq_of_jetCutCount {r m : ℕ} {u v : Fin m → Fin (r + 1)}
    (hu : Monotone u) (hv : Monotone v) (h : ∀ j, jetCutCount u j = jetCutCount v j) : u = v := by
  have hcard (j : Fin r) : (univ.filter fun i => u i ≤ j.castSucc).card =
      (univ.filter fun i => v i ≤ j.castSucc).card := by
    have card_eq (w : Fin m → Fin (r + 1)) :
        jetCutCount w j + (univ.filter fun i => w i ≤ j.castSucc).card = m := by
      simpa only [jetCutCount, not_lt, card_univ, Fintype.card_fin] using
        (card_filter_add_card_filter_not (s := (univ : Finset (Fin m))) (fun i => j.castSucc < w i))
    have hp := card_eq u
    have hq := card_eq v
    have hc := h j
    omega
  have hle {f g : Fin m → Fin (r + 1)} (hf : Monotone f) (hg : Monotone g)
      (he : ∀ j : Fin r, (univ.filter fun i => f i ≤ j.castSucc).card =
        (univ.filter fun i => g i ≤ j.castSucc).card) (i : Fin m) : f i ≤ g i := by
    by_contra! hlt
    have hgi : (g i : ℕ) < r := by
      have := (f i).isLt
      have : (g i : ℕ) < (f i : ℕ) := hlt
      omega
    let j : Fin r := ⟨(g i : ℕ), hgi⟩
    have hj : j.castSucc = g i := Fin.ext rfl
    have hh : (i : ℕ) < (univ.filter fun k => g k ≤ j.castSucc).card :=
      (Tuple.lt_card_le_iff_apply_le_of_monotone hg).mpr (by rw [hj])
    rw [← he j] at hh
    exact (not_le_of_gt hlt) (by rw [← hj]; exact (Tuple.lt_card_le_iff_apply_le_of_monotone hf).mp hh)
  funext i
  exact le_antisymm (hle hu hv hcard i) (hle hv hu (fun j => (hcard j).symm) i)

private theorem jetCutCount_le_of_tail_zero {r t k : ℕ} (u : Fin (t + k) → Fin (r + 1))
    (ht : ∀ i : Fin k, u (Fin.natAdd t i) = 0) (j : Fin r) : jetCutCount u j ≤ t := by
  have hcut : (∑ i : Fin (t + k), if j.castSucc < u i then (1 : ℕ) else 0) = jetCutCount u j := by
    simpa only [jetCutCount, Nat.cast_id] using
      (Finset.sum_boole (R := ℕ) (fun i : Fin (t + k) => j.castSucc < u i) univ)
  rw [← hcut, Fin.sum_univ_add]
  have hzero : (∑ i : Fin k, if j.castSucc < u (Fin.natAdd t i) then (1 : ℕ) else 0) = 0 := by
    simp [ht]
  rw [hzero, add_zero]
  have hhead := Finset.sum_boole (R := ℕ) (fun i : Fin t => j.castSucc < u (Fin.castAdd k i)) univ
  rw [Nat.cast_id] at hhead
  rw [hhead]
  exact (card_filter_le _ _).trans (by simp)

/-- Row coefficients from at most `T` arbitrary directions followed by fewer
than `M` copies of one line direction share one span. The generators are
indexed by total order and the transverse multiplicities of symmetric words. -/
theorem low_directional_jet_rows_span {E α : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {r : ℕ} (T M : ℕ) (direction : Fin (r + 1) → E)
    (F : (m : ℕ) → α → ContinuousMultilinearMap ℂ (fun _ : Fin m => E) ℂ)
    (hsym : ∀ m c (v : Fin m → E) (σ : Equiv.Perm (Fin m)), F m c (v ∘ σ) = F m c v) :
    ∃ V : Submodule ℂ (α → ℂ), Module.Finite ℂ V ∧ finrank ℂ V ≤ (T + M) * (T + 1) ^ r ∧
      ∀ t ≤ T, ∀ k < M, ∀ (coeff : Fin t → Fin (r + 1) → ℂ) (s : ℂ),
        (fun c => F (t + k) c (Fin.append (fun i => ∑ j, coeff i j • direction j)
          (fun _ => s • direction 0))) ∈ V := by
  classical
  let Tag := Fin (T + M) × (Fin r → Fin (T + 1))
  let Candidate (a : Tag) := {w : Fin a.1.val → Fin (r + 1) //
    Monotone w ∧ ∀ j, jetCutCount w j = (a.2 j).val}
  let row (a : Tag) : α → ℂ := if h : Nonempty (Candidate a) then
    fun c => F a.1.val c (direction ∘ (Classical.choice h).val) else 0
  let V := Submodule.span ℂ (Set.range row)
  refine ⟨V, Module.Finite.span_of_finite _ (Set.finite_range row), ?_, ?_⟩
  · have h := finrank_range_le_card (R := ℂ) row
    simpa [V, Tag, Set.finrank, Fintype.card_fun] using h
  intro t ht k hk coeff s
  let C : Fin (t + k) → Fin (r + 1) → ℂ := Fin.append coeff (fun _ => Pi.single 0 s)
  have hdir : Fin.append (fun i => ∑ j, coeff i j • direction j) (fun _ : Fin k => s • direction 0) =
      fun i => ∑ j, C i j • direction j := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp [C]
    · simp [C, Pi.single_apply, ite_smul]
  have hrow : (fun c => F (t + k) c (fun i => ∑ j, C i j • direction j)) =
      ∑ u : Fin (t + k) → Fin (r + 1), (∏ i, C i (u i)) •
        fun c => F (t + k) c (direction ∘ u) := by
    funext c
    rw [(F (t + k) c).map_sum]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    apply sum_congr rfl
    intro u _
    rw [(F (t + k) c).map_smul_univ]
    rfl
  rw [hdir, hrow]
  apply Submodule.sum_mem
  intro u _
  by_cases hall : ∀ i : Fin k, u (Fin.natAdd t i) = 0
  · have hb (j : Fin r) : jetCutCount (u ∘ Tuple.sort u) j ≤ T := by
      rw [jetCutCount_sort]
      exact (jetCutCount_le_of_tail_zero u hall j).trans ht
    let a : Tag := (⟨t + k, by omega⟩, fun j => ⟨jetCutCount (u ∘ Tuple.sort u) j, by have := hb j; omega⟩)
    have h : Nonempty (Candidate a) := ⟨⟨u ∘ Tuple.sort u, Tuple.monotone_sort u, fun _ => rfl⟩⟩
    have hchosen : (Classical.choice h).val = u ∘ Tuple.sort u :=
      monotone_eq_of_jetCutCount (Classical.choice h).property.1 (Tuple.monotone_sort u)
        (Classical.choice h).property.2
    apply Submodule.smul_mem
    apply Submodule.subset_span
    refine ⟨a, ?_⟩
    rw [show row a = (fun c => F a.1.val c (direction ∘ (Classical.choice h).val)) by
      exact dite_eq_left h, hchosen]
    funext c
    exact hsym _ _ (direction ∘ u) (Tuple.sort u)
  · obtain ⟨i, hi⟩ := not_forall.mp hall
    have hzero : (∏ a, C a (u a)) = 0 :=
      prod_eq_zero (mem_univ (Fin.natAdd t i)) (by simp [C, hi])
    rw [hzero, zero_smul]
    exact V.zero_mem

end Erdos269Proof

end

/- Inlined local module QuantLogDirectionalRank. -/
section


/-! An interpolation determinant vanishes to high order when its low Taylor rows have small span. -/

namespace Erdos269Proof

open Finset Matrix Module

theorem interpolation_det_card_rows_mem {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (hdet : A.det ≠ 0) (V : Submodule ℂ (Fin N → ℂ)) (s : Finset (Fin N))
    (hmem : ∀ i ∈ s, A i ∈ V) : s.card ≤ finrank ℂ V := by
  classical
  let rows : s → V := fun i => ⟨A i, hmem i i.property⟩
  have hlin : LinearIndependent ℂ rows := by
    apply LinearIndependent.of_comp V.subtype
    exact (Matrix.linearIndependent_rows_of_det_ne_zero hdet).comp Subtype.val Subtype.val_injective
  simpa only [Fintype.card_coe] using hlin.fintype_card_le_finrank

private theorem differentiable_det_entries {N : ℕ} {f : Fin N → Fin N → ℂ → ℂ}
    (hf : ∀ i j, Differentiable ℂ (f i j)) :
    Differentiable ℂ (fun z => (Matrix.of fun i j => f i j z).det) := by
  simp only [Matrix.det_apply', Matrix.of_apply]
  fun_prop

/-- If every low Taylor row lies in a subspace of dimension `d`, a square
determinant has a factor `z^(M * (N - d))`. The rowwise Taylor decomposition
may be supplied from any analytic model of the entries. -/
theorem interpolation_det_factor_of_low_row_span {N M : ℕ}
    (entry low high : Fin N → Fin N → ℂ → ℂ)
    (hlow : ∀ i j, Differentiable ℂ (low i j))
    (hhigh : ∀ i j, Differentiable ℂ (high i j))
    (hsplit : ∀ i j z, entry i j z = low i j z + z ^ M * high i j z)
    (V : Submodule ℂ (Fin N → ℂ)) (hV : ∀ i z, (fun j => low i j z) ∈ V) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ ∀ z,
      (Matrix.of fun i j => entry i j z).det = z ^ (M * (N - finrank ℂ V)) * f z := by
  classical
  let K := M * (N - finrank ℂ V)
  let splitRow (tag : Fin N → Bool) (z : ℂ) (i j : Fin N) : ℂ :=
    if tag i then high i j z else low i j z
  let splitMatrix (tag : Fin N → Bool) (z : ℂ) : Matrix (Fin N) (Fin N) ℂ :=
    Matrix.of (splitRow tag z)
  let highCount (tag : Fin N → Bool) := (univ.filter fun i => tag i = true).card
  let weight (tag : Fin N → Bool) := M * highCount tag
  have hweight (tag : Fin N → Bool) : (∑ i, if tag i then M else 0) = weight tag := by
    rw [← sum_filter]
    simp [weight, highCount, Nat.mul_comm]
  have hdet0 (tag : Fin N → Bool) (z : ℂ) (ht : weight tag < K) : (splitMatrix tag z).det = 0 := by
    by_contra hdet
    let lowRows : Finset (Fin N) := univ.filter fun i => ¬ tag i = true
    have hmem (i : Fin N) (hi : i ∈ lowRows) : splitMatrix tag z i ∈ V := by
      have htag : ¬ tag i = true := (mem_filter.mp hi).2
      change splitRow tag z i ∈ V
      simpa only [splitRow, ite_eq_right htag] using hV i z
    have hcard := interpolation_det_card_rows_mem (splitMatrix tag z) hdet V lowRows hmem
    have hsum : highCount tag + lowRows.card = N := by
      simpa only [highCount, lowRows, card_univ, Fintype.card_fin] using
        (card_filter_add_card_filter_not (s := (univ : Finset (Fin N))) (fun i => tag i = true))
    have hlarge : N - finrank ℂ V ≤ highCount tag := by omega
    exact (not_le_of_gt ht) (Nat.mul_le_mul_left M hlarge)
  let f (z : ℂ) : ℂ := ∑ tag : Fin N → Bool,
    if K ≤ weight tag then z ^ (weight tag - K) * (splitMatrix tag z).det else 0
  refine ⟨f, ?_, ?_⟩
  · apply Differentiable.fun_sum
    intro tag _
    split_ifs
    · apply (differentiable_pow _).mul
      apply differentiable_det_entries
      intro i j
      by_cases ht : tag i = true
      · simpa only [splitRow, ite_eq_left ht] using hhigh i j
      · simpa only [splitRow, ite_eq_right ht] using hlow i j
    · exact differentiable_const _
  · intro z
    have hexp : (Matrix.of fun i j => entry i j z).det =
        ∑ tag : Fin N → Bool, z ^ weight tag * (splitMatrix tag z).det := by
      let row (i : Fin N) (b : Bool) : Fin N → ℂ :=
        fun j => if b then z ^ M * high i j z else low i j z
      have hrow : (fun i j => entry i j z) = fun i => ∑ b : Bool, row i b := by
        funext i j
        simp [row, hsplit, add_comm]
      change detRowAlternating (fun i j => entry i j z) = _
      rw [hrow]
      have hx := (detRowAlternating (R := ℂ) (n := Fin N)).toMultilinearMap.map_sum_finset
        (g := row) (A := fun _ => univ)
      simp only [AlternatingMap.coe_multilinearMap, Fintype.piFinset_univ] at hx
      rw [hx]
      apply sum_congr rfl
      intro tag _
      have hform : (fun i => row i (tag i)) =
          (fun i => z ^ (if tag i then M else 0) • splitRow tag z i) := by
        funext i j
        by_cases hb : tag i = true <;> simp [row, splitRow, hb]
      rw [hform, (detRowAlternating (R := ℂ) (n := Fin N)).map_smul_univ, smul_eq_mul,
        prod_pow_eq_pow_sum, hweight]
      rfl
    rw [hexp]
    change _ = z ^ K * f z
    rw [show f z = ∑ tag : Fin N → Bool,
      if K ≤ weight tag then z ^ (weight tag - K) * (splitMatrix tag z).det else 0 from rfl,
      mul_sum]
    apply sum_congr rfl
    intro tag _
    split_ifs with ht
    · rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' ht]
    · rw [hdet0 tag z (lt_of_not_ge ht), mul_zero, mul_zero]

theorem interpolation_det_bound_of_low_row_span {N M : ℕ}
    (entry low high : Fin N → Fin N → ℂ → ℂ)
    (hlow : ∀ i j, Differentiable ℂ (low i j))
    (hhigh : ∀ i j, Differentiable ℂ (high i j))
    (hsplit : ∀ i j z, entry i j z = low i j z + z ^ M * high i j z)
    (V : Submodule ℂ (Fin N → ℂ)) (hV : ∀ i z, (fun j => low i j z) ∈ V)
    {R B : ℝ} (hR : 1 ≤ R) (hbound : ∀ z : ℂ, ‖z‖ = R →
      ‖(Matrix.of fun i j => entry i j z).det‖ ≤ B) :
    ‖(Matrix.of fun i j => entry i j 1).det‖ ≤ B / R ^ (M * (N - finrank ℂ V)) := by
  obtain ⟨f, hf, hfactor⟩ := interpolation_det_factor_of_low_row_span entry low high
    hlow hhigh hsplit V hV
  let K := M * (N - finrank ℂ V)
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  have hsphere (z : ℂ) (hz : ‖z‖ = R) : ‖f z‖ ≤ B / R ^ K := by
    apply (le_div_iff₀ (pow_pos hRpos K)).mpr
    have h := hbound z hz
    rw [hfactor z, norm_mul, norm_pow, hz] at h
    simpa only [K, mul_comm] using h
  have hinside : ‖f 1‖ ≤ B / R ^ K := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := Metric.ball 0 R)
      Metric.isBounded_ball hf.diffContOnCl (fun z hz => hsphere z ?_) ?_
    · rw [frontier_ball 0 hRpos.ne'] at hz
      simpa using hz
    · rw [closure_ball 0 hRpos.ne']
      simpa using hR
  simpa only [hfactor 1, one_pow, one_mul] using hinside

end Erdos269Proof

end

/- Inlined local module QuantLogTaylorRows. -/
section




/-! Directional Taylor expansion for the fixed-line interpolation determinant. -/

namespace Erdos269Proof

open Finset Module
open scoped ContDiff

namespace QuantLogLineJets

private theorem ext_eq_append {E : Type*} {t : ℕ} (w : Fin t → E) (v : E) (k : ℕ) :
    ext w v k = Fin.append w (fun _ : Fin k => v) := by
  induction k with
  | zero =>
    rw [ext, Fin.append_right_nil w (fun _ : Fin 0 => v) rfl]
    rfl
  | succ k ih =>
    rw [ext, ih, Fin.snoc_eq_append, Fin.append_assoc]
    have htail : Fin.append (fun _ : Fin k => v) (Fin.cons v Fin.elim0) =
        fun _ : Fin (k + 1) => v := by
      funext i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simp
      · have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
        rw [hi]
        simp
    rw [htail]
    rfl

private theorem line_taylor_coefficient {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} (hf : ContDiff ℂ ω f) {t : ℕ} (w : Fin t → E) (v : E) (k : ℕ) :
    tc k (fun z : ℂ => iteratedFDeriv ℂ t f (z • v) w) =
      (k.factorial : ℂ)⁻¹ * iteratedFDeriv ℂ (t + k) f 0 (Fin.append w (fun _ => v)) := by
  have h := tc_mul_factorial (differentiable_line hf w v) k
  rw [iteratedDeriv_line hf w v k] at h
  simp only [zero_smul, ext_eq_append] at h
  have hk : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  calc
    _ = (k.factorial : ℂ)⁻¹ * (tc k (fun z : ℂ => iteratedFDeriv ℂ t f (z • v) w) * k.factorial) := by
      field_simp
    _ = _ := by rw [h]

end QuantLogLineJets

open QuantLogLineJets

noncomputable def fixedLineJetEntry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {N r : ℕ} (f : Fin N → E → ℂ) (direction : Fin (r + 1) → E)
    (order : Fin N → ℕ) (coeff : (i : Fin N) → Fin (order i) → Fin (r + 1) → ℂ)
    (point : Fin N → ℂ) (i c : Fin N) (z : ℂ) : ℂ :=
  iteratedFDeriv ℂ (order i) (f c) (z • (point i • direction 0))
    (fun a => ∑ j, coeff i a j • direction j)

/-- The Taylor rows of jets with orders at most `T` on a fixed line lie in a
space of dimension at most `(T + M) * (T + 1)^r` through order `M - 1`. -/
theorem fixed_line_jet_taylor_row_span {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {N r : ℕ} (T M : ℕ) (f : Fin N → E → ℂ) (hf : ∀ c, ContDiff ℂ ω (f c))
    (direction : Fin (r + 1) → E) (order : Fin N → ℕ) (horder : ∀ i, order i ≤ T)
    (coeff : (i : Fin N) → Fin (order i) → Fin (r + 1) → ℂ) (point : Fin N → ℂ) :
    ∃ V : Submodule ℂ (Fin N → ℂ), finrank ℂ V ≤ (T + M) * (T + 1)^r ∧
      ∀ i k, k < M →
        (fun c => tc k (fixedLineJetEntry f direction order coeff point i c)) ∈ V := by
  obtain ⟨V, _, hdim, hrow⟩ := low_directional_jet_rows_span T M direction
    (fun m c => iteratedFDeriv ℂ m (f c) 0)
    (fun _ c w σ => (hf c).contDiffAt.iteratedFDeriv_comp_perm w σ)
  refine ⟨V, hdim, fun i k hk => ?_⟩
  have hfactor : (fun c => tc k (fixedLineJetEntry f direction order coeff point i c)) =
      (k.factorial : ℂ)⁻¹ • fun c => iteratedFDeriv ℂ (order i + k) (f c) 0
        (Fin.append (fun a => ∑ j, coeff i a j • direction j) (fun _ => point i • direction 0)) := by
    funext c
    exact QuantLogLineJets.line_taylor_coefficient (hf c) _ _ k
  rw [hfactor]
  exact V.smul_mem _ (hrow _ (horder i) _ hk (coeff i) (point i))

theorem fixed_line_jet_determinant_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {N r : ℕ} (T M : ℕ) (f : Fin N → E → ℂ) (hf : ∀ c, ContDiff ℂ ω (f c))
    (direction : Fin (r + 1) → E) (order : Fin N → ℕ) (horder : ∀ i, order i ≤ T)
    (coeff : (i : Fin N) → Fin (order i) → Fin (r + 1) → ℂ) (point : Fin N → ℂ)
    {R B : ℝ} (hR : 1 ≤ R) (hB : 0 ≤ B)
    (hbound : ∀ z : ℂ, ‖z‖ = R →
      ‖(Matrix.of fun i j => fixedLineJetEntry f direction order coeff point i j z).det‖ ≤ B) :
    ‖(Matrix.of fun i j => fixedLineJetEntry f direction order coeff point i j 1).det‖ ≤
      B / R ^ (M * (N - (T + M) * (T + 1)^r)) := by
  obtain ⟨V, hdim, hspan⟩ := fixed_line_jet_taylor_row_span T M f hf direction order horder coeff point
  let entry := fixedLineJetEntry f direction order coeff point
  let low (i j : Fin N) (z : ℂ) : ℂ := ∑ k ∈ range M, tc k (entry i j) * z ^ k
  let high (i j : Fin N) := (Function.swap dslope (0 : ℂ))^[M] (entry i j)
  have hlow (i j : Fin N) : Differentiable ℂ (low i j) := by
    dsimp [low]
    fun_prop
  have hhigh (i j : Fin N) : Differentiable ℂ (high i j) :=
    differentiable_iterate_dslope (differentiable_line (hf j) _ _) M
  have hlowrow (i : Fin N) (z : ℂ) : (fun j => low i j z) ∈ V := by
    have h : (fun j => low i j z) = ∑ k ∈ range M, (z ^ k) • fun j => tc k (entry i j) := by
      funext j
      simp [low, mul_comm]
    rw [h]
    exact V.sum_mem (fun k hk => V.smul_mem _ (hspan i k (mem_range.mp hk)))
  have hsplit (i j : Fin N) (z : ℂ) : entry i j z = low i j z + z ^ M * high i j z :=
    taylor_split (entry i j) M z
  have h := interpolation_det_bound_of_low_row_span entry low high hlow hhigh hsplit V hlowrow hR hbound
  refine h.trans (div_le_div_of_nonneg_left hB (pow_pos (zero_lt_one.trans_le hR) _) ?_)
  exact pow_le_pow_right₀ hR (Nat.mul_le_mul_left M (Nat.sub_le_sub_left hdim N))

end Erdos269Proof

end

/- Inlined local module QuantLogScaledJetSplit. -/
section


/-! Normalized jet rows retain the same directional Taylor span. -/

namespace Erdos269Proof

open Finset Module QuantLogLineJets
open scoped ContDiff

theorem fixed_line_jet_split_with_row_scaling {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {N r : ℕ}
    (T M : ℕ) (f : Fin N → E → ℂ) (hf : ∀ j, ContDiff ℂ ω (f j))
    (direction : Fin (r + 1) → E) (order : Fin N → ℕ) (horder : ∀ i, order i ≤ T)
    (coeff : (i : Fin N) → Fin (order i) → Fin (r + 1) → ℂ) (point scale : Fin N → ℂ) :
    ∃ (V : Submodule ℂ (Fin N → ℂ)) (low high : Fin N → Fin N → ℂ → ℂ),
      finrank ℂ V ≤ (T + M) * (T + 1) ^ r ∧
      (∀ i j, Differentiable ℂ (low i j)) ∧ (∀ i j, Differentiable ℂ (high i j)) ∧
      (∀ i z, (fun j => low i j z) ∈ V) ∧
      ∀ i j z, scale i * fixedLineJetEntry f direction order coeff point i j z =
        low i j z + z ^ M * high i j z := by
  obtain ⟨V, hdim, hspan⟩ := fixed_line_jet_taylor_row_span T M f hf direction order horder coeff point
  let entry := fixedLineJetEntry f direction order coeff point
  let low (i j : Fin N) (z : ℂ) := scale i * ∑ k ∈ range M, tc k (entry i j) * z ^ k
  let high (i j : Fin N) (z : ℂ) := scale i * (Function.swap dslope (0 : ℂ))^[M] (entry i j) z
  refine ⟨V, low, high, hdim, ?_, ?_, ?_, ?_⟩
  · intro i j
    dsimp only [low]
    fun_prop
  · intro i j
    exact (differentiable_iterate_dslope (differentiable_line (hf j) _ _) M).const_mul _
  · intro i z
    have h : (fun j => low i j z) = (scale i) •
        ∑ k ∈ range M, z ^ k • fun j => tc k (entry i j) := by
      funext j
      simp [low, mul_comm]
    rw [h]
    exact V.smul_mem _ (V.sum_mem fun k hk => V.smul_mem _ (hspan i k (mem_range.mp hk)))
  · intro i j z
    change scale i * entry i j z = _
    rw [taylor_split (entry i j) M z]
    dsimp only [low, high]
    ring

end Erdos269Proof

end

/- Inlined local module QuantLogNormalizedJet. -/
section




/-! Normalized fixed-base interpolation entries in exponential coordinates. -/

namespace Erdos269Proof

open Polynomial Finset

noncomputable def quantLogToricJetFactor {n : ℕ}
    (a : Fin n → ℤ) (pivot : Fin n) (ell nu : Fin n → ℕ) : ℚ :=
  ∏ i ∈ univ.erase pivot,
    ((ell i : ℚ) - (ell pivot : ℚ) * (a i : ℚ) / (a pivot : ℚ)) ^ nu i

noncomputable def quantLogFixedLogs {n : ℕ} (alpha : Fin n → ℚ) : Fin n → ℂ :=
  fun i => (Real.log (alpha i : ℝ) : ℂ)

noncomputable def quantLogFixedDefect {n : ℕ} (alpha : Fin n → ℚ) (a : Fin n → ℤ) : ℂ :=
  ∑ i, (a i : ℂ) * quantLogFixedLogs alpha i

noncomputable def quantLogJetArithmetic {n : ℕ}
    (alpha : Fin n → ℚ) (a : Fin n → ℤ) (pivot : Fin n)
    (H k m s : ℕ) (ell nu : Fin n → ℕ) : ℚ :=
  ((taylor (s : ℚ)) (quantLogAdditiveRationalPolynomial H k)).coeff m *
    quantLogToricJetFactor a pivot ell nu * ∏ i, alpha i ^ (s * ell i)

noncomputable def quantLogJetEntire {n : ℕ}
    (logs : Fin n → ℂ) (a : Fin n → ℤ) (pivot : Fin n)
    (H k m s : ℕ) (ell nu : Fin n → ℕ) (z : ℂ) : ℂ :=
  ((taylor ((s : ℂ) * z)) (quantLogAdditivePolynomial H k)).coeff m *
    (quantLogToricJetFactor a pivot ell nu : ℂ) *
    Complex.exp ((s : ℂ) * z * ∑ i, (ell i : ℂ) * logs i)

noncomputable def quantLogJetCorrected {n : ℕ}
    (alpha : Fin n → ℚ) (a : Fin n → ℤ) (pivot : Fin n)
    (H k m s : ℕ) (ell nu : Fin n → ℕ) : ℂ → ℂ :=
  quantLogJetEntire (logHyperplaneProjection (quantLogFixedLogs alpha) a pivot)
    a pivot H k m s ell nu

theorem quantLogJetEntire_differentiable {n : ℕ}
    (logs : Fin n → ℂ) (a : Fin n → ℤ) (pivot : Fin n)
    (H k m s : ℕ) (ell nu : Fin n → ℕ) :
    Differentiable ℂ (quantLogJetEntire logs a pivot H k m s ell nu) := by
  unfold quantLogJetEntire
  simp only [Polynomial.taylor_coeff]
  fun_prop

theorem quantLogJetCorrected_differentiable {n : ℕ}
    (alpha : Fin n → ℚ) (a : Fin n → ℤ) (pivot : Fin n)
    (H k m s : ℕ) (ell nu : Fin n → ℕ) :
    Differentiable ℂ (quantLogJetCorrected alpha a pivot H k m s ell nu) :=
  quantLogJetEntire_differentiable _ _ _ _ _ _ _ _ _

theorem quantLog_exp_fixed_logs {n : ℕ} (alpha : Fin n → ℚ) (ha : ∀ i, 0 < alpha i)
    (s : ℕ) (ell : Fin n → ℕ) :
    Complex.exp ((s : ℂ) * ∑ i, (ell i : ℂ) * quantLogFixedLogs alpha i) =
      ((∏ i, alpha i ^ (s * ell i) : ℚ) : ℂ) := by
  rw [Finset.mul_sum, Complex.exp_sum, Rat.cast_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [show (s : ℂ) * ((ell i : ℂ) * quantLogFixedLogs alpha i) =
      ((s * ell i : ℕ) : ℂ) * quantLogFixedLogs alpha i by push_cast; ring, Complex.exp_nat_mul]
  simp only [quantLogFixedLogs, ← Complex.ofReal_exp, Real.exp_log (show (0 : ℝ) < alpha i by
    exact_mod_cast ha i), Complex.ofReal_ratCast, Rat.cast_pow]

theorem quantLogJetArithmetic_eq_entire_one {n : ℕ} (alpha : Fin n → ℚ)
    (ha : ∀ i, 0 < alpha i) (a : Fin n → ℤ) (pivot : Fin n)
    (H k m s : ℕ) (ell nu : Fin n → ℕ) :
    (quantLogJetArithmetic alpha a pivot H k m s ell nu : ℂ) =
      quantLogJetEntire (quantLogFixedLogs alpha) a pivot H k m s ell nu 1 := by
  unfold quantLogJetArithmetic quantLogJetEntire
  simp only [Rat.cast_mul, mul_one, quantLog_exp_fixed_logs alpha ha]
  rw [quantLogAdditiveRationalPolynomial_cast_taylor_coeff]
  norm_cast

theorem quantLogJetEntire_normalized_additive_derivative {n : ℕ}
    (logs : Fin n → ℂ) (a : Fin n → ℤ) (pivot : Fin n)
    (H k m s : ℕ) (ell nu : Fin n → ℕ) (z : ℂ) :
    quantLogJetEntire logs a pivot H k m s ell nu z =
      (iteratedDeriv m (fun w : ℂ => (quantLogAdditivePolynomial H k).eval w)
        ((s : ℂ) * z) / (m.factorial : ℂ)) *
      (quantLogToricJetFactor a pivot ell nu : ℂ) *
      Complex.exp ((s : ℂ) * z * ∑ i, (ell i : ℂ) * logs i) := by
  rw [quantLogJetEntire, quantLog_taylor_coeff_eq_normalized_derivative]

theorem quantLog_projected_ell_pairing {n : ℕ} (logs : Fin n → ℂ)
    (a : Fin n → ℤ) (pivot : Fin n) (ell : Fin n → ℕ) :
    ∑ i, (ell i : ℂ) * logHyperplaneProjection logs a pivot i =
      (∑ i, (ell i : ℂ) * logs i) - (ell pivot : ℂ) * ((∑ i, (a i : ℂ) * logs i) / (a pivot : ℂ)) := by
  simpa only [Int.cast_natCast] using
    logHyperplaneProjection_pairing logs a (fun i => (ell i : ℤ)) pivot

end Erdos269Proof

end

/- Inlined local module QuantLogColumnPolynomial. -/
section



/-! The additive-polynomial and toric-monomial columns of the interpolation matrix. -/

namespace Erdos269Proof

open StrongSix.Thm1 MvPolynomial

noncomputable def quantLogColumnOfPolynomial {n : ℕ} (p : Polynomial ℂ) (ell : Fin n → ℕ) :
    MvPolynomial (Var 1 n) ℂ :=
  Polynomial.aeval (X (Sum.inl 0)) p * ∏ i, X (Sum.inr i) ^ ell i

noncomputable def quantLogColumn {n : ℕ} (H k : ℕ) (ell : Fin n → ℕ) :
    MvPolynomial (Var 1 n) ℂ :=
  quantLogColumnOfPolynomial (quantLogAdditivePolynomial H k) ell

noncomputable def quantLogColumnFamily (n K L H : ℕ)
    (col : Fin (K + 1) × (Fin n → Fin (L + 1))) : MvPolynomial (Var 1 n) ℂ :=
  quantLogColumn H col.1.val (fun i => (col.2 i).val)

noncomputable def quantLogColumnMonomial {n : ℕ} (j : ℕ) (ell : Fin n → ℕ) : Var 1 n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Sum.elim (fun _ => j) ell)

theorem quantLogColumnMonomial_inl {n : ℕ} (j : ℕ) (ell : Fin n → ℕ) (i : Fin 1) :
    quantLogColumnMonomial j ell (Sum.inl i) = j := rfl

theorem quantLogColumnMonomial_inr {n : ℕ} (j : ℕ) (ell : Fin n → ℕ) (i : Fin n) :
    quantLogColumnMonomial j ell (Sum.inr i) = ell i := rfl

theorem quantLogColumnMonomial_eq_iff {n : ℕ} {j j' : ℕ} {ell ell' : Fin n → ℕ} :
    quantLogColumnMonomial j ell = quantLogColumnMonomial j' ell' ↔ j = j' ∧ ell = ell' := by
  constructor
  · intro h
    refine ⟨congrArg (fun m : Var 1 n →₀ ℕ => m (Sum.inl 0)) h, ?_⟩
    funext i
    exact congrArg (fun m : Var 1 n →₀ ℕ => m (Sum.inr i)) h
  · rintro ⟨rfl, rfl⟩
    rfl

theorem quantLogColumnOfPolynomial_monomial {n : ℕ} (j : ℕ) (c : ℂ) (ell : Fin n → ℕ) :
    quantLogColumnOfPolynomial (Polynomial.monomial j c) ell =
      monomial (quantLogColumnMonomial j ell) c := by
  classical
  rw [quantLogColumnOfPolynomial, Polynomial.C_mul_X_pow_eq_monomial.symm,
    map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow, monomial_eq]
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_sum_type]
  simp only [quantLogColumnMonomial_inl, quantLogColumnMonomial_inr, Fin.prod_univ_one]
  rw [MvPolynomial.algebraMap_eq, mul_assoc]

theorem quantLogColumnOfPolynomial_sum {n : ℕ} (p : Polynomial ℂ) (ell : Fin n → ℕ) :
    quantLogColumnOfPolynomial p ell =
      ∑ j ∈ p.support, monomial (quantLogColumnMonomial j ell) (p.coeff j) := by
  conv_lhs => rw [p.as_sum_support_C_mul_X_pow]
  simp only [quantLogColumnOfPolynomial, map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  simpa only [quantLogColumnOfPolynomial, Polynomial.C_mul_X_pow_eq_monomial] using
    quantLogColumnOfPolynomial_monomial j (p.coeff j) ell

theorem quantLogColumnOfPolynomial_coeff {n : ℕ} (p : Polynomial ℂ)
    (ell ell' : Fin n → ℕ) (j : ℕ) :
    (quantLogColumnOfPolynomial p ell).coeff (quantLogColumnMonomial j ell') =
      if ell = ell' then p.coeff j else 0 := by
  classical
  rw [quantLogColumnOfPolynomial_sum, coeff_sum]
  simp only [coeff_monomial, quantLogColumnMonomial_eq_iff]
  by_cases h : ell = ell'
  · subst ell'
    simp only [and_true, ite_true]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      simp [hi]
    · intro hj
      simp [Polynomial.notMem_support_iff.mp hj]
  · simp [h]

theorem quantLogColumn_bidegLE {n : ℕ} (H k : ℕ) (ell : Fin n → ℕ) :
    BidegLE (quantLogColumn H k ell) k (∑ i, ell i) := by
  classical
  intro m hm
  let j := m (Sum.inl 0)
  let ell' := fun i => m (Sum.inr i)
  have hmono : quantLogColumnMonomial j ell' = m := by
    ext i
    rcases i with i | i
    · have hi : i = 0 := Subsingleton.elim _ _
      rw [hi]
      rfl
    · rfl
  have hc := mem_support_iff.mp hm
  rw [quantLogColumn, ← hmono, quantLogColumnOfPolynomial_coeff] at hc
  split_ifs at hc with h
  · rw [← hmono, ← h]
    simp only [quantLogColumnMonomial_inl, quantLogColumnMonomial_inr, Fin.sum_univ_one, le_refl,
      and_true]
    simpa only [quantLogAdditivePolynomial_natDegree] using Polynomial.le_natDegree_of_ne_zero hc
  · exact (hc rfl).elim

theorem quantLogColumnFamily_bidegLE (n K L H : ℕ)
    (col : Fin (K + 1) × (Fin n → Fin (L + 1))) :
    BidegLE (quantLogColumnFamily n K L H col) K (n * L) := by
  intro m hm
  obtain ⟨h₁, h₂⟩ := quantLogColumn_bidegLE H col.1.val (fun i => (col.2 i).val) m hm
  refine ⟨h₁.trans (Nat.le_of_lt_succ col.1.isLt), h₂.trans ?_⟩
  calc
    (∑ i, (col.2 i).val) ≤ ∑ _ : Fin n, L :=
      Finset.sum_le_sum (fun i _ => Nat.le_of_lt_succ (col.2 i).isLt)
    _ = n * L := by simp

private noncomputable def quantLogAdditiveComplexSequence (H : ℕ) : Polynomial.Sequence ℂ where
  elems' := quantLogAdditivePolynomial H
  degree_eq' k := by
    rw [Polynomial.degree_eq_natDegree (Polynomial.leadingCoeff_ne_zero.mp
      (quantLogAdditivePolynomial_leadingCoeff_ne_zero H k)), quantLogAdditivePolynomial_natDegree]

theorem quantLogColumnFamily_linearIndependent (n K L H : ℕ) :
    LinearIndependent ℂ (quantLogColumnFamily n K L H) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hzero col
  have hLI : LinearIndependent ℂ (fun k : Fin (K + 1) => quantLogAdditivePolynomial H k.val) :=
    (quantLogAdditiveComplexSequence H).linearIndependent.comp _ Fin.val_injective
  suffices hpoly : (∑ k : Fin (K + 1), c (k, col.2) • quantLogAdditivePolynomial H k.val) = 0 by
    exact Fintype.linearIndependent_iff.mp hLI _ hpoly col.1
  ext j
  have hcoeff := congrArg (fun p : MvPolynomial (Var 1 n) ℂ =>
    p.coeff (quantLogColumnMonomial j (fun i => (col.2 i).val))) hzero
  rw [Fintype.sum_prod_type, coeff_sum, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcoeff
  have hslice (k : Fin (K + 1)) :
      (∑ ell : Fin n → Fin (L + 1), c (k, ell) • quantLogColumnFamily n K L H (k, ell)).coeff
        (quantLogColumnMonomial j (fun i => (col.2 i).val)) =
        c (k, col.2) * (quantLogAdditivePolynomial H k.val).coeff j := by
    simp only [coeff_sum, coeff_smul, smul_eq_mul, quantLogColumnFamily, quantLogColumn,
      quantLogColumnOfPolynomial_coeff]
    rw [Finset.sum_eq_single col.2]
    · simp
    · intro ell _ hne
      have hne' : (fun i => (ell i).val) ≠ fun i => (col.2 i).val := by
        intro h
        exact hne (funext fun i => Fin.ext (congrFun h i))
      simp [hne']
    · simp
  simp only [hslice] at hcoeff
  simpa only [Polynomial.finsetSum_coeff, Polynomial.coeff_smul, smul_eq_mul,
    Polynomial.coeff_zero] using hcoeff

end Erdos269Proof

end

/- Inlined local module QuantLogColumnDerivative. -/
section



/-! Ordinary invariant derivatives of the mixed additive and toric columns. -/

namespace Erdos269Proof

open StrongSix.Thm1 MvPolynomial

theorem quantLogColumnOfPolynomial_add {n : ℕ} (p q : Polynomial ℂ) (ell : Fin n → ℕ) :
    quantLogColumnOfPolynomial (p + q) ell =
      quantLogColumnOfPolynomial p ell + quantLogColumnOfPolynomial q ell := by
  simp only [quantLogColumnOfPolynomial, map_add, add_mul]

theorem quantLogColumn_additive_pderiv {n : ℕ} (p : Polynomial ℂ) (ell : Fin n → ℕ) :
    pderiv (Sum.inl 0) (quantLogColumnOfPolynomial p ell) =
      quantLogColumnOfPolynomial p.derivative ell := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      simp only [quantLogColumnOfPolynomial_add, map_add, hp, hq]
  | monomial j c =>
      have hexp : quantLogColumnMonomial j ell - Finsupp.single (Sum.inl 0) 1 =
          quantLogColumnMonomial (j - 1) ell := by
        classical
        apply Finsupp.ext
        intro x
        rcases x with i | i
        · have hi : i = 0 := Subsingleton.elim _ _
          subst i
          simp [Finsupp.tsub_apply, quantLogColumnMonomial_inl]
        · simp [Finsupp.tsub_apply, Finsupp.single_apply, quantLogColumnMonomial_inr]
      rw [Polynomial.derivative_monomial, quantLogColumnOfPolynomial_monomial,
        quantLogColumnOfPolynomial_monomial, pderiv_monomial, quantLogColumnMonomial_inl, hexp]

theorem quantLogColumn_toric_pderiv {n : ℕ} (p : Polynomial ℂ) (ell : Fin n → ℕ) (i : Fin n) :
    X (Sum.inr i) * pderiv (Sum.inr i) (quantLogColumnOfPolynomial p ell) =
      (ell i : ℂ) • quantLogColumnOfPolynomial p ell := by
  rw [quantLogColumnOfPolynomial_sum]
  simp only [map_sum, Finset.mul_sum, X_mul_pderiv_monomial, quantLogColumnMonomial_inr]
  rw [Nat.cast_smul_eq_nsmul, Finset.smul_sum]

theorem quantLogColumn_invDer_smul {n : ℕ} (w : LieG ℂ 1 n)
    (c : ℂ) (p : MvPolynomial (Var 1 n) ℂ) :
    invDer w (c • p) = c • invDer w p := by
  simp only [invDer, Derivation.map_smul, smul_add, Finset.smul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    exact smul_comm _ _ _
  · apply Finset.sum_congr rfl
    intro i _
    rw [mul_smul_comm]
    exact smul_comm _ _ _

theorem quantLogColumn_invDer {n : ℕ} (w : LieG ℂ 1 n) (p : Polynomial ℂ) (ell : Fin n → ℕ) :
    invDer w (quantLogColumnOfPolynomial p ell) =
      w.1 0 • quantLogColumnOfPolynomial p.derivative ell +
        (∑ i, w.2 i * (ell i : ℂ)) • quantLogColumnOfPolynomial p ell := by
  simp only [invDer, Fin.sum_univ_one, quantLogColumn_additive_pderiv,
    quantLogColumn_toric_pderiv, smul_smul, Finset.sum_smul]

theorem quantLogColumn_invDer_additive {n : ℕ}
    (a : Fin n → ℤ) (pivot : Fin n) (p : Polynomial ℂ) (ell : Fin n → ℕ) (u : Unit) :
    invDer (quantLogColumnDirection a pivot (.inl u)) (quantLogColumnOfPolynomial p ell) =
      quantLogColumnOfPolynomial p.derivative ell := by
  rw [quantLogColumn_invDer]
  simp [quantLogColumnDirection]

theorem quantLogColumn_invDer_toric {n : ℕ}
    (a : Fin n → ℤ) (pivot : Fin n) (p : Polynomial ℂ) (ell : Fin n → ℕ)
    (i : {i : Fin n // i ≠ pivot}) :
    invDer (quantLogColumnDirection a pivot (.inr i)) (quantLogColumnOfPolynomial p ell) =
      (((ell i.val : ℚ) - (ell pivot : ℚ) * (a i.val : ℚ) / (a pivot : ℚ) : ℚ) : ℂ) •
        quantLogColumnOfPolynomial p ell := by
  rw [quantLogColumn_invDer]
  have hf : (quantLogColumnDirection a pivot (.inr i)).1 0 = 0 := rfl
  rw [hf, zero_smul, zero_add]
  have hp := quantLogColumnDirection_toric_pairing a pivot i (fun j => (ell j : ℂ))
  simp_rw [mul_comm ((quantLogColumnDirection _ _ _).2 _) (_ : ℂ)]
  rw [hp]
  push_cast
  ring

end Erdos269Proof

end

/- Inlined local module QuantLogColumnOrbit. -/
section



/-! The ordinary word derivatives at the interpolation orbit agree with the rational jets. -/

namespace Erdos269Proof

open StrongSix.Thm1

private theorem quantLogToricJetFactor_nil {n : ℕ}
    (a : Fin n → ℤ) (pivot : Fin n) (ell : Fin n → ℕ) :
    quantLogToricJetFactor a pivot ell (quantLogColumnToricCount pivot []) = 1 := by
  simp [quantLogToricJetFactor, quantLogColumnToricCount_nil]

private theorem quantLogToricJetFactor_additive_cons {n : ℕ}
    (a : Fin n → ℤ) (pivot : Fin n) (ell : Fin n → ℕ) (u : Unit)
    (word : List (QuantLogColumnLetter pivot)) :
    quantLogToricJetFactor a pivot ell (quantLogColumnToricCount pivot (.inl u :: word)) =
      quantLogToricJetFactor a pivot ell (quantLogColumnToricCount pivot word) := by
  exact congrArg (quantLogToricJetFactor a pivot ell)
    (funext fun i => quantLogColumnToricCount_additive_cons pivot i u word)

private theorem quantLogToricJetFactor_toric_cons {n : ℕ}
    (a : Fin n → ℤ) (pivot : Fin n) (ell : Fin n → ℕ)
    (i : {i : Fin n // i ≠ pivot}) (word : List (QuantLogColumnLetter pivot)) :
    quantLogToricJetFactor a pivot ell (quantLogColumnToricCount pivot (.inr i :: word)) =
      quantLogToricJetFactor a pivot ell (quantLogColumnToricCount pivot word) *
        ((ell i.val : ℚ) - (ell pivot : ℚ) * (a i.val : ℚ) / (a pivot : ℚ)) := by
  let q (j : Fin n) : ℚ := (ell j : ℚ) - (ell pivot : ℚ) * (a j : ℚ) / (a pivot : ℚ)
  have hsingle : ∏ j ∈ Finset.univ.erase pivot, q j ^ (if j = i.val then 1 else 0) = q i.val := by
    rw [Finset.prod_eq_single i.val]
    · simp
    · intro j _ hji
      simp [hji]
    · exact fun h => False.elim (h (Finset.mem_erase.mpr ⟨i.property, Finset.mem_univ _⟩))
  unfold quantLogToricJetFactor
  change (∏ j ∈ Finset.univ.erase pivot, q j ^ quantLogColumnToricCount pivot (.inr i :: word) j) =
    (∏ j ∈ Finset.univ.erase pivot, q j ^ quantLogColumnToricCount pivot word j) * q i.val
  simp only [quantLogColumnToricCount_toric_cons, pow_add, Finset.prod_mul_distrib, hsingle]

theorem quantLogColumn_invDers {n : ℕ}
    (a : Fin n → ℤ) (pivot : Fin n) (p : Polynomial ℂ) (ell : Fin n → ℕ)
    (word : List (QuantLogColumnLetter pivot)) :
    invDers (word.map (quantLogColumnDirection a pivot)) (quantLogColumnOfPolynomial p ell) =
      (quantLogToricJetFactor a pivot ell (quantLogColumnToricCount pivot word) : ℂ) •
        quantLogColumnOfPolynomial ((Polynomial.derivative^[quantLogColumnAddCount word]) p) ell := by
  induction word with
  | nil =>
      simp [invDers, quantLogToricJetFactor_nil, quantLogColumnAddCount_nil]
  | cons letter word ih =>
    change invDer (quantLogColumnDirection a pivot letter)
      (invDers (word.map _) (quantLogColumnOfPolynomial p ell)) = _
    rw [ih, quantLogColumn_invDer_smul]
    rcases letter with u | i
    · rw [quantLogColumn_invDer_additive, quantLogToricJetFactor_additive_cons,
        quantLogColumnAddCount_additive_cons, Function.iterate_succ_apply']
    · rw [quantLogColumn_invDer_toric, quantLogToricJetFactor_toric_cons,
        quantLogColumnAddCount_toric_cons, Rat.cast_mul, smul_smul]

theorem quantLogColumnOfPolynomial_eval {n : ℕ}
    (p : Polynomial ℂ) (ell : Fin n → ℕ) (x : Var 1 n → ℂ) :
    MvPolynomial.eval x (quantLogColumnOfPolynomial p ell) =
      p.eval (x (Sum.inl 0)) * ∏ i, x (Sum.inr i) ^ ell i := by
  rw [← MvPolynomial.aeval_eq_eval]
  have hadd : MvPolynomial.aeval x
      (Polynomial.aeval (MvPolynomial.X (Sum.inl 0) : MvPolynomial (Var 1 n) ℂ) p) =
      p.eval (x (Sum.inl 0)) := by
    rw [← AlgHom.comp_apply, ← Polynomial.aeval_algHom, MvPolynomial.aeval_X] <;> rfl
  simp only [quantLogColumnOfPolynomial, map_mul, hadd, MvPolynomial.aeval_X, map_prod, map_pow]

theorem quantLogColumnFamily_invDers_orbit {n K L H : ℕ}
    (alpha : Fin n → ℚ) (hα : ∀ i, alpha i ≠ 0)
    (a : Fin n → ℤ) (pivot : Fin n)
    (col : Fin (K + 1) × (Fin n → Fin (L + 1))) (s : ℕ)
    (word : List (QuantLogColumnLetter pivot)) :
    let m := quantLogColumnAddCount word
    let nu := quantLogColumnToricCount pivot word
    let ell := fun i => (col.2 i).val
    MvPolynomial.eval (quantLogOrbitPoint
      (fun i => Units.mk0 (alpha i : ℂ) (by exact_mod_cast hα i)) s).coords
      (invDers (word.map (quantLogColumnDirection a pivot)) (quantLogColumnFamily n K L H col)) =
      (m.factorial : ℂ) * (quantLogJetArithmetic alpha a pivot H col.1.val m s ell nu : ℂ) := by
  let m := quantLogColumnAddCount word
  let nu := quantLogColumnToricCount pivot word
  let ell := fun i => (col.2 i).val
  let p := quantLogAdditivePolynomial H col.1.val
  let g := quantLogOrbitPoint (fun i => Units.mk0 (alpha i : ℂ) (by exact_mod_cast hα i)) s
  change MvPolynomial.eval g.coords
    (invDers (word.map (quantLogColumnDirection a pivot)) (quantLogColumnOfPolynomial p ell)) =
    (m.factorial : ℂ) * (quantLogJetArithmetic alpha a pivot H col.1.val m s ell nu : ℂ)
  have hsmul (c : ℂ) (q : MvPolynomial (Var 1 n) ℂ) :
      MvPolynomial.eval g.coords (c • q) = c * MvPolynomial.eval g.coords q := by
    change MvPolynomial.aeval g.coords (c • q) = c * MvPolynomial.aeval g.coords q
    rw [map_smul, smul_eq_mul]
  rw [quantLogColumn_invDers, hsmul, quantLogColumnOfPolynomial_eval]
  have hadd : g.coords (Sum.inl 0) = (s : ℂ) := rfl
  have htor (i : Fin n) : g.coords (Sum.inr i) = (alpha i : ℂ) ^ s := by
    change ((Units.mk0 (alpha i : ℂ) (by exact_mod_cast hα i) ^ s : ℂˣ) : ℂ) = _
    rw [Units.val_pow_eq_pow_val, Units.val_mk0]
  rw [hadd]
  simp only [htor, ← pow_mul]
  have hd : ((Polynomial.derivative^[m]) p).eval (s : ℂ) =
      (m.factorial : ℂ) * ((Polynomial.taylor (s : ℂ)) p).coeff m := by
    rw [← Polynomial.factorial_smul_hasseDeriv, Polynomial.taylor_coeff]
    simp [nsmul_eq_mul]
  change (quantLogToricJetFactor a pivot ell nu : ℂ) *
      (((Polynomial.derivative^[m]) p).eval (s : ℂ) * ∏ i, (alpha i : ℂ) ^ (s * ell i)) = _
  rw [hd, quantLogJetArithmetic]
  simp only [Rat.cast_mul, Rat.cast_prod, Rat.cast_pow,
    quantLogAdditiveRationalPolynomial_cast_taylor_coeff, Rat.cast_natCast]
  change _ = (m.factorial : ℂ) *
    (((Polynomial.taylor (s : ℂ)) p).coeff m * (quantLogToricJetFactor a pivot ell nu : ℂ) *
      ∏ i, (alpha i : ℂ) ^ (s * ell i))
  ring

end Erdos269Proof

end

/- Inlined local module QuantLogNormalizedJetDirections. -/
section


/-! Realizing the normalized entries as directional jets in exponential coordinates. -/

namespace Erdos269Proof

open Polynomial Finset
open scoped ContDiff

abbrev QuantLogJetSpace (n : ℕ) := ℂ × (Fin n → ℂ)

noncomputable def quantLogJetWeight {n : ℕ} (ell : Fin n → ℕ) :
    QuantLogJetSpace n →L[ℂ] ℂ :=
  ∑ i, ((ell i : ℂ) • (ContinuousLinearMap.proj i).comp
    (ContinuousLinearMap.snd ℂ ℂ (Fin n → ℂ)))

theorem quantLogJetWeight_apply {n : ℕ} (ell : Fin n → ℕ) (x : QuantLogJetSpace n) :
    quantLogJetWeight ell x = ∑ i, (ell i : ℂ) * x.2 i := by
  simp [quantLogJetWeight]

noncomputable def quantLogJetChart {n : ℕ} (p : ℂ[X]) (ell : Fin n → ℕ)
    (x : QuantLogJetSpace n) : ℂ :=
  p.eval x.1 * Complex.exp (quantLogJetWeight ell x)

theorem quantLogJetChart_contDiff {n : ℕ} (p : ℂ[X]) (ell : Fin n → ℕ) :
    ContDiff ℂ ω (quantLogJetChart p ell) := by
  have hp : ContDiff ℂ ω (fun y : ℂ => p.eval y) := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simpa using hp.add hq
    | monomial k c =>
      simpa using (contDiff_const (c := c)).mul (contDiff_id.pow k)
  exact (hp.comp contDiff_fst).mul (quantLogJetWeight ell).contDiff.cexp

theorem quantLogJetChart_fderiv_apply {n : ℕ} (p : ℂ[X]) (ell : Fin n → ℕ)
    (x v : QuantLogJetSpace n) :
    fderiv ℂ (quantLogJetChart p ell) x v =
      (p.derivative.eval x.1 * v.1 + p.eval x.1 * quantLogJetWeight ell v) *
        Complex.exp (quantLogJetWeight ell x) := by
  have hp := (p.hasFDerivAt x.1).comp x
    (ContinuousLinearMap.fst ℂ ℂ (Fin n → ℂ)).hasFDerivAt
  have h := hp.mul ((quantLogJetWeight ell).hasFDerivAt (x := x)).cexp
  have he := congrArg (fun D : QuantLogJetSpace n →L[ℂ] ℂ => D v) h.fderiv
  change fderiv ℂ (quantLogJetChart p ell) x v = _ at he
  rw [he]
  simp
  ring

def quantLogJetAddDir {n : ℕ} : QuantLogJetSpace n := (1, 0)

noncomputable def quantLogJetTorDir {n : ℕ}
    (a : Fin n → ℤ) (pivot i : Fin n) : QuantLogJetSpace n :=
  (0, fun j => (if j = i then 1 else 0) -
    ((a i : ℂ) / (a pivot : ℂ)) * (if j = pivot then 1 else 0))

theorem quantLogJetWeight_addDir {n : ℕ} (ell : Fin n → ℕ) :
    quantLogJetWeight ell (quantLogJetAddDir : QuantLogJetSpace n) = 0 := by
  simp [quantLogJetWeight_apply, quantLogJetAddDir]

theorem quantLogJetWeight_torDir {n : ℕ} (ell : Fin n → ℕ) (a : Fin n → ℤ) (pivot i : Fin n) :
    quantLogJetWeight ell (quantLogJetTorDir a pivot i) =
      (ell i : ℂ) - (ell pivot : ℂ) * (a i : ℂ) / (a pivot : ℂ) := by
  rw [quantLogJetWeight_apply]
  simp [quantLogJetTorDir, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_div_assoc]

private theorem quantLogJet_iterated_cons {n : ℕ} {f : QuantLogJetSpace n → ℂ}
    (hf : ContDiff ℂ ω f) (x v : QuantLogJetSpace n) (l : List (QuantLogJetSpace n)) :
    iteratedFDeriv ℂ (v :: l).length f x (v :: l).get =
      fderiv ℂ (fun y => iteratedFDeriv ℂ l.length f y l.get) x v := by
  have h : DifferentiableAt ℂ (iteratedFDeriv ℂ l.length f) x :=
    (hf.differentiable_iteratedFDeriv (by exact_mod_cast WithTop.coe_lt_top _)) x
  rw [show iteratedFDeriv ℂ (v :: l).length f x (v :: l).get =
    fderiv ℂ (fun y => iteratedFDeriv ℂ l.length f y (Fin.tail (v :: l).get)) x
      ((v :: l).get 0) from h.iteratedFDeriv_succ_apply_left']
  have ht : Fin.tail (v :: l).get = l.get := by
    funext j
    exact List.get_cons_succ'
  rw [ht, List.get_cons_zero]

theorem quantLogJetChart_add_iterated {n : ℕ} (p : ℂ[X]) (ell : Fin n → ℕ) (m : ℕ)
    (x : QuantLogJetSpace n) :
    let l : List (QuantLogJetSpace n) := List.replicate m quantLogJetAddDir
    iteratedFDeriv ℂ l.length (quantLogJetChart p ell) x l.get =
      quantLogJetChart (((Polynomial.derivative : ℂ[X] → ℂ[X])^[m]) p) ell x := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    dsimp only
    rw [List.replicate_succ, quantLogJet_iterated_cons (quantLogJetChart_contDiff p ell)]
    simp_rw [ih]
    rw [quantLogJetChart_fderiv_apply, quantLogJetWeight_addDir]
    simp [quantLogJetAddDir, quantLogJetChart, Function.iterate_succ_apply']

theorem quantLogJetChart_tor_iterated {n : ℕ} (p : ℂ[X]) (ell : Fin n → ℕ)
    (a : Fin n → ℤ) (pivot : Fin n) (m : ℕ) (tor : List (Fin n)) (x : QuantLogJetSpace n) :
    let l := tor.map (quantLogJetTorDir a pivot) ++ List.replicate m quantLogJetAddDir
    iteratedFDeriv ℂ l.length (quantLogJetChart p ell) x l.get =
      (tor.map (fun i => quantLogJetWeight ell (quantLogJetTorDir a pivot i))).prod *
        quantLogJetChart (((Polynomial.derivative : ℂ[X] → ℂ[X])^[m]) p) ell x := by
  induction tor generalizing x with
  | nil =>
    change iteratedFDeriv ℂ (List.replicate m (quantLogJetAddDir : QuantLogJetSpace n)).length
      (quantLogJetChart p ell) x (List.replicate m quantLogJetAddDir).get =
        1 * quantLogJetChart (((Polynomial.derivative : ℂ[X] → ℂ[X])^[m]) p) ell x
    simpa only [one_mul] using quantLogJetChart_add_iterated p ell m x
  | cons i rest ih =>
    dsimp only
    rw [List.map_cons, List.cons_append, quantLogJet_iterated_cons (quantLogJetChart_contDiff p ell)]
    simp_rw [ih]
    rw [fderiv_const_mul ((quantLogJetChart_contDiff _ _).differentiable (by simp) _)]
    simp only [smul_apply, smul_eq_mul, List.map_cons, List.prod_cons]
    rw [quantLogJetChart_fderiv_apply]
    simp only [quantLogJetTorDir, mul_zero, zero_add, quantLogJetChart]
    ring

noncomputable def quantLogToricJetIndices {n : ℕ} (pivot : Fin n) (nu : Fin n → ℕ) :
    List (Fin n) :=
  (univ.erase pivot).toList.flatMap (fun i => List.replicate (nu i) i)

theorem quantLogToricJetIndices_length {n : ℕ} (pivot : Fin n) (nu : Fin n → ℕ) :
    (quantLogToricJetIndices pivot nu).length = ∑ i ∈ univ.erase pivot, nu i := by
  rw [quantLogToricJetIndices, List.length_flatMap]
  simp only [List.length_replicate, Finset.sum_map_toList]

private theorem quantLogProd_flatMap_replicate {A : Type*} (s : List A) (nu : A → ℕ)
    (weight : A → ℂ) :
    ((s.flatMap (fun i => List.replicate (nu i) i)).map weight).prod =
    (s.map (fun i => weight i ^ nu i)).prod := by
  induction s with
  | nil => simp
  | cons i rest ih =>
    simp only [List.flatMap_cons, List.map_append, List.prod_append, List.map_replicate,
      List.prod_replicate, ih, List.map_cons, List.prod_cons]

theorem quantLogToricJetIndices_prod {n : ℕ} (a : Fin n → ℤ) (pivot : Fin n)
    (ell nu : Fin n → ℕ) :
    ((quantLogToricJetIndices pivot nu).map
      (fun i => quantLogJetWeight ell (quantLogJetTorDir a pivot i))).prod =
      (quantLogToricJetFactor a pivot ell nu : ℂ) := by
  rw [quantLogToricJetIndices, quantLogProd_flatMap_replicate, Finset.prod_map_toList]
  simp only [quantLogJetWeight_torDir, quantLogToricJetFactor]
  push_cast
  rfl

noncomputable def quantLogJetDirectionList {n : ℕ} (a : Fin n → ℤ) (pivot : Fin n)
    (m : ℕ) (nu : Fin n → ℕ) : List (QuantLogJetSpace n) :=
  (quantLogToricJetIndices pivot nu).map (quantLogJetTorDir a pivot) ++
    List.replicate m quantLogJetAddDir

theorem quantLogJetDirectionList_length {n : ℕ} (a : Fin n → ℤ) (pivot : Fin n)
    (m : ℕ) (nu : Fin n → ℕ) :
    (quantLogJetDirectionList a pivot m nu).length = m + ∑ i ∈ univ.erase pivot, nu i := by
  simp [quantLogJetDirectionList, quantLogToricJetIndices_length, add_comm]

theorem quantLogJetEntire_eq_scaled_iteratedFDeriv {n : ℕ}
    (logs : Fin n → ℂ) (a : Fin n → ℤ) (pivot : Fin n)
    (H k m s : ℕ) (ell nu : Fin n → ℕ) (z : ℂ) :
    let l := quantLogJetDirectionList a pivot m nu
    quantLogJetEntire logs a pivot H k m s ell nu z =
      (m.factorial : ℂ)⁻¹ * iteratedFDeriv ℂ l.length
        (quantLogJetChart (quantLogAdditivePolynomial H k) ell)
        (z • ((s : ℂ) • ((1 : ℂ), logs))) l.get := by
  dsimp only
  unfold quantLogJetDirectionList
  rw [quantLogJetChart_tor_iterated, quantLogToricJetIndices_prod]
  have hpoint : z • ((s : ℂ) • ((1 : ℂ), logs)) = ((s : ℂ) * z) • ((1 : ℂ), logs) := by
    rw [smul_smul, mul_comm]
  have hweight : quantLogJetWeight ell ((1 : ℂ), logs) = ∑ i, (ell i : ℂ) * logs i :=
    quantLogJetWeight_apply _ _
  have hpivot : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  rw [hpoint, quantLogJetEntire, quantLogJetChart, map_smul, smul_eq_mul, hweight]
  simp only [Prod.smul_fst, smul_eq_mul, mul_one]
  rw [← Polynomial.factorial_smul_hasseDeriv, LinearMap.smul_apply,
    Polynomial.eval_smul, Polynomial.taylor_coeff, nsmul_eq_mul]
  field_simp

theorem quantLogJetCorrected_eq_scaled_iteratedFDeriv {n : ℕ}
    (alpha : Fin n → ℚ) (a : Fin n → ℤ) (pivot : Fin n)
    (H k m s : ℕ) (ell nu : Fin n → ℕ) (z : ℂ) :
    let l := quantLogJetDirectionList a pivot m nu
    quantLogJetCorrected alpha a pivot H k m s ell nu z =
      (m.factorial : ℂ)⁻¹ * iteratedFDeriv ℂ l.length
        (quantLogJetChart (quantLogAdditivePolynomial H k) ell)
        (z • ((s : ℂ) • ((1 : ℂ), logHyperplaneProjection (quantLogFixedLogs alpha) a pivot))) l.get :=
  quantLogJetEntire_eq_scaled_iteratedFDeriv _ _ _ _ _ _ _ _ _ _

end Erdos269Proof

end

/- Inlined local module QuantLogNormalizedJetLineBasis. -/
section


/-! A line-first coordinate system for the projected interpolation jets. -/

namespace Erdos269Proof

open Finset

theorem quantLogJetTorDir_annihilates {n : ℕ} (a : Fin n → ℤ) (pivot i : Fin n)
    (hap : a pivot ≠ 0) :
    ∑ j, (a j : ℂ) * (quantLogJetTorDir a pivot i).2 j = 0 := by
  have ha : (a pivot : ℂ) ≠ 0 := by exact_mod_cast hap
  simp [quantLogJetTorDir, mul_sub, Finset.sum_sub_distrib, mul_ite]
  field_simp
  simp

theorem quantLogJetDirectionList_annihilates {n : ℕ} (a : Fin n → ℤ) (pivot : Fin n)
    (hap : a pivot ≠ 0) (m : ℕ) (nu : Fin n → ℕ)
    {v : QuantLogJetSpace n} (hv : v ∈ quantLogJetDirectionList a pivot m nu) :
    ∑ j, (a j : ℂ) * v.2 j = 0 := by
  unfold quantLogJetDirectionList at hv
  rcases List.mem_append.mp hv with h | h
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
    exact quantLogJetTorDir_annihilates a pivot i hap
  · have he : v = quantLogJetAddDir := (List.mem_replicate.mp h).2
    simp [he, quantLogJetAddDir]

theorem quantLogJetTorDir_reconstruct {n : ℕ} (a : Fin n → ℤ) (pivot : Fin n)
    (hap : a pivot ≠ 0) (y : Fin n → ℂ) (hy : ∑ i, (a i : ℂ) * y i = 0) :
    (∑ i ∈ univ.erase pivot, y i • quantLogJetTorDir a pivot i) = ((0 : ℂ), y) := by
  classical
  have ha : (a pivot : ℂ) ≠ 0 := by exact_mod_cast hap
  apply Prod.ext
  · simp only [Prod.fst_sum, Prod.smul_fst, quantLogJetTorDir, smul_eq_mul, mul_zero,
      Finset.sum_const_zero]
  · funext j
    simp only [Prod.snd_sum, Prod.smul_snd, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      quantLogJetTorDir]
    by_cases h : j = pivot
    · subst j
      have hsum : (∑ i ∈ univ.erase pivot, (a i : ℂ) * y i) + (a pivot : ℂ) * y pivot = 0 :=
        (Finset.sum_erase_add _ _ (Finset.mem_univ pivot)).trans hy
      calc
        _ = -(∑ i ∈ univ.erase pivot, (a i : ℂ) * y i) / (a pivot : ℂ) := by
          rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro i hi
          have hi' := (Finset.mem_erase.mp hi).1
          simp only [ite_true, hi'.symm, ite_false, mul_one, zero_sub]
          ring
        _ = y pivot := by
          apply (div_eq_iff ha).mpr
          linear_combination -hsum
    · rw [Finset.sum_eq_single j]
      · simp [h]
      · intro i hi he
        simp [h, he.symm]
      · simp [h]

noncomputable def quantLogJetLineDirections {n : ℕ} (a : Fin (n + 1) → ℤ)
    (pivot : Fin (n + 1)) (logs : Fin (n + 1) → ℂ) :
    Fin (n + 1) → QuantLogJetSpace (n + 1) :=
  Fin.cons ((1 : ℂ), logs) (fun i => quantLogJetTorDir a pivot (pivot.succAbove i))

noncomputable def quantLogJetLineCoefficients {n : ℕ}
    (pivot : Fin (n + 1)) (logs : Fin (n + 1) → ℂ)
    (v : QuantLogJetSpace (n + 1)) : Fin (n + 1) → ℂ :=
  Fin.cons v.1 (fun i => v.2 (pivot.succAbove i) - v.1 * logs (pivot.succAbove i))

theorem quantLogJetLineCoefficients_reconstruct {n : ℕ}
    (a : Fin (n + 1) → ℤ) (pivot : Fin (n + 1)) (hap : a pivot ≠ 0)
    (logs : Fin (n + 1) → ℂ) (hlogs : ∑ i, (a i : ℂ) * logs i = 0)
    (v : QuantLogJetSpace (n + 1)) (hv : ∑ i, (a i : ℂ) * v.2 i = 0) :
    (∑ j, quantLogJetLineCoefficients pivot logs v j • quantLogJetLineDirections a pivot logs j) = v := by
  classical
  let y : Fin (n + 1) → ℂ := fun i => v.2 i - v.1 * logs i
  have hy : ∑ i, (a i : ℂ) * y i = 0 := by
    have he : (∑ i, (a i : ℂ) * y i) = (∑ i, (a i : ℂ) * v.2 i) -
        v.1 * ∑ i, (a i : ℂ) * logs i := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      dsimp [y]
      ring
    rw [he, hv, hlogs, mul_zero, sub_zero]
  rw [Fin.sum_univ_succ]
  simp only [quantLogJetLineDirections, quantLogJetLineCoefficients, Fin.cons_zero, Fin.cons_succ]
  have hreindex : (∑ i : Fin n, y (pivot.succAbove i) •
      quantLogJetTorDir a pivot (pivot.succAbove i)) =
      ∑ i ∈ univ.erase pivot, y i • quantLogJetTorDir a pivot i := by
    have h := (Finset.sum_image (s := (Finset.univ : Finset (Fin n))) (g := pivot.succAbove)
      (f := fun i => y i • quantLogJetTorDir a pivot i)
      (fun i _ j _ he => Fin.succAbove_right_injective he)).symm
    simpa only [Fin.image_succAbove_univ, Finset.compl_singleton] using h
  change v.1 • ((1 : ℂ), logs) +
    (∑ i : Fin n, y (pivot.succAbove i) • quantLogJetTorDir a pivot (pivot.succAbove i)) = v
  rw [hreindex, quantLogJetTorDir_reconstruct a pivot hap y hy]
  apply Prod.ext
  · simp
  · funext i
    simp [y, sub_eq_add_neg]

end Erdos269Proof

end

/- Inlined local module QuantLogNormalizedJetSplit. -/
section


/-! The normalized corrected matrix has the required low-dimensional Taylor rows. -/

namespace Erdos269Proof

open Module

theorem quantLogJet_corrected_low_high_split {n N : ℕ}
    (alpha : Fin (n + 1) → ℚ) (a : Fin (n + 1) → ℤ)
    (pivot : Fin (n + 1)) (hap : a pivot ≠ 0) (H J M : ℕ)
    (k : Fin N → ℕ) (ell : Fin N → Fin (n + 1) → ℕ)
    (m s : Fin N → ℕ) (nu : Fin N → Fin (n + 1) → ℕ)
    (horder : ∀ i, m i + ∑ j ∈ Finset.univ.erase pivot, nu i j ≤ J) :
    ∃ (V : Submodule ℂ (Fin N → ℂ)) (low high : Fin N → Fin N → ℂ → ℂ),
      finrank ℂ V ≤ (J + M) * (J + 1) ^ n ∧
      (∀ i j, Differentiable ℂ (low i j)) ∧ (∀ i j, Differentiable ℂ (high i j)) ∧
      (∀ i z, (fun j => low i j z) ∈ V) ∧
      ∀ i j z, quantLogJetCorrected alpha a pivot H (k j) (m i) (s i) (ell j) (nu i) z =
        low i j z + z ^ M * high i j z := by
  let logs := logHyperplaneProjection (quantLogFixedLogs alpha) a pivot
  let w (i : Fin N) := quantLogJetDirectionList a pivot (m i) (nu i)
  let f (j : Fin N) := quantLogJetChart (quantLogAdditivePolynomial H (k j)) (ell j)
  let direction := quantLogJetLineDirections a pivot logs
  let order (i : Fin N) := (w i).length
  let coeff (i : Fin N) (b : Fin (order i)) :=
    quantLogJetLineCoefficients pivot logs ((w i).get b)
  let point (i : Fin N) : ℂ := s i
  let scale (i : Fin N) := ((m i).factorial : ℂ)⁻¹
  have hlogs : ∑ i, (a i : ℂ) * logs i = 0 :=
    logHyperplaneProjection_mem (quantLogFixedLogs alpha) hap
  have hcoeff (i : Fin N) (b : Fin (order i)) :
      (∑ j, coeff i b j • direction j) = (w i).get b :=
    quantLogJetLineCoefficients_reconstruct a pivot hap logs hlogs _ (by
      apply quantLogJetDirectionList_annihilates a pivot hap (m i) (nu i)
      exact List.get_mem _ _)
  have horders (i : Fin N) : order i ≤ J := by
    simpa only [order, w, quantLogJetDirectionList_length] using horder i
  obtain ⟨V, low, high, hd, hlo, hhi, hV, he⟩ :=
    fixed_line_jet_split_with_row_scaling J M f (fun _ => quantLogJetChart_contDiff _ _)
      direction order horders coeff point scale
  refine ⟨V, low, high, hd, hlo, hhi, hV, fun i j z => ?_⟩
  have hEq : quantLogJetCorrected alpha a pivot H (k j) (m i) (s i) (ell j) (nu i) z =
      scale i * fixedLineJetEntry f direction order coeff point i j z := by
    unfold fixedLineJetEntry
    simp only [hcoeff]
    exact quantLogJetCorrected_eq_scaled_iteratedFDeriv alpha a pivot H (k j) (m i) (s i)
      (ell j) (nu i) z
  exact hEq.trans (he i j z)

end Erdos269Proof

end

/- Inlined local module QuantLogNormalizedJetDenominator. -/
section


/-! A single explicit integer denominator for the normalized arithmetic entries. -/

namespace Erdos269Proof

open Polynomial Finset

theorem quantLogAdditiveJet_lcm_clears {H : ℕ} (hH : 0 < H)
    (k m J : ℕ) (hm : m ≤ J) (s : ℤ) :
    ∃ c : ℤ, (c : ℚ) = (Nat.lcmUpto H : ℚ) ^ J *
      ((taylor (s : ℚ)) (quantLogAdditiveRationalPolynomial H k)).coeff m := by
  let q := k / H
  let degree (i : ℕ) := if i < q then H else k % H
  have hdegree : ∀ i ∈ range (q + 1), degree i ≤ H := by
    intro i _
    by_cases hi : i < q
    · simp [degree, hi]
    · simpa [degree, hi] using (Nat.mod_lt k hH).le
  have heq : (∏ i ∈ range (q + 1), Ring.choose (X : ℚ[X]) (degree i)) =
      quantLogAdditiveRationalPolynomial H k := by
    rw [prod_range_succ]
    have h₁ : (∏ i ∈ range q, Ring.choose (X : ℚ[X]) (degree i)) =
        (Ring.choose (X : ℚ[X]) H) ^ q := by
      calc
        _ = ∏ _i ∈ range q, Ring.choose (X : ℚ[X]) H := by
          apply prod_congr rfl
          intro i hi
          simp [degree, mem_range.mp hi]
        _ = _ := by simp
    rw [h₁]
    simp [degree, quantLogAdditiveRationalPolynomial, q]
  have hden (d : ℕ) (hd : 1 ≤ d) (hD : d ≤ H) : d ∣ Nat.lcmUpto H :=
    Finset.dvd_lcm (s := Icc 1 H) (f := id) (mem_Icc.mpr ⟨hd, hD⟩)
  obtain ⟨v, hv⟩ := binomial_product_taylor_denominator (range (q + 1)) degree hdegree hden s m
  refine ⟨(Nat.lcmUpto H : ℤ) ^ (J - m) * v, ?_⟩
  push_cast
  rw [hv, heq, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hm]

private theorem quantLogToric_factor_clears {x y a : ℤ} {l : ℕ} (ha : a ≠ 0) :
    ∃ c : ℤ, (c : ℚ) = (a.natAbs : ℚ) * ((l : ℚ) - (x : ℚ) * (y : ℚ) / a) := by
  have haQ : (a : ℚ) ≠ 0 := by exact_mod_cast ha
  by_cases hsign : 0 ≤ a
  · refine ⟨a * l - x * y, ?_⟩
    have h : (a.natAbs : ℚ) = (a : ℚ) := by rw [← Int.cast_natCast, Int.natAbs_of_nonneg hsign]
    rw [h]
    push_cast
    field_simp
  · refine ⟨-(a * l - x * y), ?_⟩
    have h : (a.natAbs : ℚ) = -(a : ℚ) := by
      have hh : (a.natAbs : ℤ) = -a := by
        simpa using Int.natAbs_of_nonneg (show 0 ≤ -a by omega)
      rw [← Int.cast_natCast, hh, Int.cast_neg]
    rw [h]
    push_cast
    field_simp

theorem quantLogToricJet_pivot_clears {n : ℕ}
    (a : Fin n → ℤ) (pivot : Fin n) (hap : a pivot ≠ 0)
    (ell nu : Fin n → ℕ) (J : ℕ) (hnu : ∑ i ∈ univ.erase pivot, nu i ≤ J) :
    ∃ c : ℤ, (c : ℚ) = ((a pivot).natAbs : ℚ) ^ J * quantLogToricJetFactor a pivot ell nu := by
  classical
  let L (i : Fin n) : ℚ := (ell i : ℚ) - (ell pivot : ℚ) * (a i : ℚ) / (a pivot : ℚ)
  have hfac (i : Fin n) : ∃ c : ℤ, (c : ℚ) = ((a pivot).natAbs : ℚ) * L i := by
    simpa only [L, Int.cast_natCast] using
      (quantLogToric_factor_clears (x := (ell pivot : ℤ)) (y := a i) (l := ell i) hap)
  choose c hc using hfac
  let N := ∑ i ∈ univ.erase pivot, nu i
  refine ⟨((a pivot).natAbs : ℤ) ^ (J - N) * ∏ i ∈ univ.erase pivot, c i ^ nu i, ?_⟩
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_prod, Int.cast_natCast]
  simp_rw [hc, mul_pow]
  rw [prod_mul_distrib, prod_pow_eq_pow_sum, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hnu]
  rfl

private theorem quantLogRat_power_clears (x : ℚ) (e U : ℕ) (he : e ≤ U) :
    ∃ c : ℤ, (c : ℚ) = (x.den : ℚ) ^ U * x ^ e := by
  have hden : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
  have h : (x.num : ℚ) = (x.den : ℚ) * x := calc
    _ = ((x.num : ℚ) / (x.den : ℚ)) * (x.den : ℚ) := (div_mul_cancel₀ _ hden).symm
    _ = _ := by rw [Rat.num_div_den, mul_comm]
  refine ⟨(x.den : ℤ) ^ (U - e) * x.num ^ e, ?_⟩
  push_cast
  rw [h, mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel he]

noncomputable def quantLogJetDenominator {n : ℕ} (alpha : Fin n → ℚ)
    (a : Fin n → ℤ) (pivot : Fin n) (H J U : ℕ) : ℕ :=
  Nat.lcmUpto H ^ J * (a pivot).natAbs ^ J * ∏ i, (alpha i).den ^ U

theorem quantLogJetDenominator_pos {n : ℕ} (alpha : Fin n → ℚ) (a : Fin n → ℤ)
    (pivot : Fin n) (hap : a pivot ≠ 0) (H J U : ℕ) :
    0 < quantLogJetDenominator alpha a pivot H J U := by
  unfold quantLogJetDenominator
  exact mul_pos (mul_pos (pow_pos (Nat.lcmUpto_pos H) _) (pow_pos (Int.natAbs_pos.mpr hap) _))
    (Finset.prod_pos (fun i _ => pow_pos (alpha i).den_pos _))

theorem quantLogJetDenominator_clears {n H : ℕ} (hH : 0 < H)
    (alpha : Fin n → ℚ) (a : Fin n → ℤ) (pivot : Fin n) (hap : a pivot ≠ 0)
    (k m s J U : ℕ) (ell nu : Fin n → ℕ)
    (horder : m + ∑ i ∈ univ.erase pivot, nu i ≤ J) (hell : ∀ i, s * ell i ≤ U) :
    ∃ c : ℤ, (c : ℂ) = (quantLogJetDenominator alpha a pivot H J U : ℂ) *
      (quantLogJetArithmetic alpha a pivot H k m s ell nu : ℂ) := by
  obtain ⟨u, hu⟩ := quantLogAdditiveJet_lcm_clears hH k m J (by omega) s
  obtain ⟨v, hv⟩ := quantLogToricJet_pivot_clears a pivot hap ell nu J (by omega)
  have hfac (i : Fin n) : ∃ c : ℤ, (c : ℚ) = ((alpha i).den : ℚ) ^ U * alpha i ^ (s * ell i) :=
    quantLogRat_power_clears (alpha i) (s * ell i) U (hell i)
  choose c hc using hfac
  have hprod : ((∏ i, c i : ℤ) : ℚ) =
      (∏ i, ((alpha i).den : ℚ) ^ U) * ∏ i, alpha i ^ (s * ell i) := by
    rw [Int.cast_prod]
    simp_rw [hc, Finset.prod_mul_distrib]
  refine ⟨u * v * ∏ i, c i, ?_⟩
  have hQ : ((u * v * ∏ i, c i : ℤ) : ℚ) = (quantLogJetDenominator alpha a pivot H J U : ℚ) *
      quantLogJetArithmetic alpha a pivot H k m s ell nu := by
    simp only [Int.cast_mul, hu, hv, hprod, quantLogJetDenominator, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_prod, quantLogJetArithmetic, Int.cast_natCast]
    ring
  exact_mod_cast hQ

theorem quantLogJetDenominator_common {n H S L T : ℕ} (hH : 0 < H)
    (alpha : Fin n → ℚ) (a : Fin n → ℤ) (pivot : Fin n) (hap : a pivot ≠ 0)
    (k m s : ℕ) (ell nu : Fin n → ℕ) (hs : s ≤ (n + 1) * S)
    (horder : m + ∑ i ∈ univ.erase pivot, nu i ≤ (n + 1) * T) (hell : ∀ i, ell i ≤ L) :
    ∃ c : ℤ, (c : ℂ) =
      (quantLogJetDenominator alpha a pivot H ((n + 1) * T) (((n + 1) * S) * L) : ℂ) *
        (quantLogJetArithmetic alpha a pivot H k m s ell nu : ℂ) :=
  quantLogJetDenominator_clears hH alpha a pivot hap k m s _ _ ell nu horder
    (fun i => Nat.mul_le_mul hs (hell i))

end Erdos269Proof

end
