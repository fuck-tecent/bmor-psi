import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SparseCoverageContradiction
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteLogBlockMass
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FallingFactorialError

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/PolynomialCellVariation.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical


theorem exists_rootCell_partition (S : Finset ℝ) (N : ℕ) (u : ℕ → ℝ)
    (hu : Monotone u) :
    ∃ (a K : (S → Ordering) → ℕ) (e : Fin N ≃ Σ i, Fin (K i)),
      (∀ i (j : Fin (K i)), (e.symm ⟨i, j⟩).val = a i + j.val) ∧
      (∀ i (j : Fin (K i)), rootCellCode S (u (a i + j.val)) = i) := by
  apply exists_finite_interval_partition N (fun j => rootCellCode S (u j))
  intro x y z _ _ hxz hzy he
  exact rootCellCode_convex S (hu hxz) (hu hzy) he


theorem discreteVariation_polynomial_cell (P : Polynomial ℝ) (S : Finset ℝ)
    (hroots : ∀ r ∈ P.derivative.roots, r ∈ S)
    (u : ℕ → ℝ) (hu : Monotone u) (N : ℕ)
    (hcode : rootCellCode S (u 0) = rootCellCode S (u (N - 1)))
    (Φ : ℝ → ℂ) (lo hi B D : ℝ) (hlohi : lo ≤ hi) (hD : 0 ≤ D)
    (hbound : ∀ x, ‖Φ x‖ ≤ B)
    (hlip : ∀ x y, ‖Φ x - Φ y‖ ≤ D * |x - y|)
    (hlo : Φ lo = 0) (hhi : Φ hi = 0)
    (hout : ∀ x, x < lo ∨ hi < x → Φ x = 0) :
    discreteVariation (fun j => Φ (P.eval (u j))) N ≤ B + D * (hi - lo) := by
  have hrange (j : ℕ) (hj : j ≤ N - 1) : u j ∈ Set.Icc (u 0) (u (N - 1)) :=
    ⟨hu (Nat.zero_le _), hu hj⟩
  rcases polynomial_monotoneOn_of_root_cell P S hroots hcode with hmono | hanti
  · apply discreteVariation_comp_compact_monotone Φ _ lo hi B D N hlohi hD
      hbound hlip hlo hhi hout
    intro j hj
    exact hmono (hrange j hj.le) (hrange (j + 1) (by omega)) (hu (by omega))
  · apply discreteVariation_comp_compact_antitone Φ _ lo hi B D N hlohi hD
      hbound hlip hlo hhi hout
    intro j hj
    exact hanti (hrange j hj.le) (hrange (j + 1) (by omega)) (hu (by omega))

theorem discreteVariation_polynomial_product_cell (n : ℕ) (P : Fin n → Polynomial ℝ)
    (S : Finset ℝ) (hroots : ∀ i r, r ∈ (P i).derivative.roots → r ∈ S)
    (u : ℕ → ℝ) (hu : Monotone u) (N : ℕ)
    (hcode : rootCellCode S (u 0) = rootCellCode S (u (N - 1)))
    (Φ : Fin n → ℝ → ℂ) (lo hi B D : Fin n → ℝ)
    (hlohi : ∀ i, lo i ≤ hi i) (hB : ∀ i, 0 ≤ B i) (hD : ∀ i, 0 ≤ D i)
    (hbound : ∀ i x, ‖Φ i x‖ ≤ B i)
    (hlip : ∀ i x y, ‖Φ i x - Φ i y‖ ≤ D i * |x - y|)
    (hlo : ∀ i, Φ i (lo i) = 0) (hhi : ∀ i, Φ i (hi i) = 0)
    (hout : ∀ i x, x < lo i ∨ hi i < x → Φ i x = 0) :
    discreteVariation (fun j => ∏ i, Φ i ((P i).eval (u j))) N ≤
      ∏ i, (2 * B i + D i * (hi i - lo i)) := by
  have hb (i : Fin n) : 0 ≤ B i + D i * (hi i - lo i) :=
    (add_nonneg) (hB i) (mul_nonneg (hD i) (sub_nonneg.mpr (hlohi i)))
  have hv (i : Fin n) := discreteVariation_polynomial_cell (P i) S (hroots i) u hu N
    hcode (Φ i) (lo i) (hi i) (B i) (D i) (hlohi i) (hD i) (hbound i) (hlip i)
    (hlo i) (hhi i) (hout i)
  have ht := discreteVariation_prod n (fun i j => Φ i ((P i).eval (u j))) B
    (fun i => B i + D i * (hi i - lo i)) N hB hb (fun i j => hbound i _) hv
  convert ht using 1
  congr 1
  funext i
  ring

theorem polynomial_nonneg_iff_of_root_cell (P : Polynomial ℝ) (S : Finset ℝ)
    (hroots : ∀ r ∈ P.roots, r ∈ S) {x y : ℝ}
    (hcode : rootCellCode S x = rootCellCode S y) :
    0 ≤ P.eval x ↔ 0 ≤ P.eval y := by
  by_cases hp : P = 0
  · simp [hp]
  have hordered (a b : ℝ) (hab : a < b)
      (hc : rootCellCode S a = rootCellCode S b) : 0 ≤ P.eval a ↔ 0 ≤ P.eval b := by
    have hn (z : ℝ) (hz : z ∈ Set.Icc a b) : P.eval z ≠ 0 := by
      intro he
      have hm : z ∈ P.roots := (Polynomial.mem_roots hp).mpr he
      exact rootCellCode_no_root_between S hab hc z (hroots z hm) hz
    constructor
    · intro ha
      by_contra hb
      have hb' : P.eval b < 0 := lt_of_not_ge hb
      obtain ⟨z, hz, he⟩ := intermediate_value_Icc' hab.le P.continuous.continuousOn
        (show (0 : ℝ) ∈ Set.Icc (P.eval b) (P.eval a) from ⟨hb'.le, ha⟩)
      exact hn z hz he
    · intro hb
      by_contra ha
      have ha' : P.eval a < 0 := lt_of_not_ge ha
      obtain ⟨z, hz, he⟩ := intermediate_value_Icc hab.le P.continuous.continuousOn
        (show (0 : ℝ) ∈ Set.Icc (P.eval a) (P.eval b) from ⟨ha'.le, hb⟩)
      exact hn z hz he
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · exact hordered x y hxy hcode
  · rfl
  · exact (hordered y x hyx hcode.symm).symm

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/PolynomialCellSupports.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical

noncomputable def polynomialSupportCode {I : Type*} (P : I → Polynomial ℝ) (x : ℝ) : I → Bool :=
  fun i => decide (0 ≤ (P i).eval x)

theorem polynomialSupportCode_of_rootCell {I : Type*} (P : I → Polynomial ℝ)
    (S : Finset ℝ) (hroots : ∀ i r, r ∈ (P i).roots → r ∈ S) {x y : ℝ}
    (hxy : rootCellCode S x = rootCellCode S y) :
    polynomialSupportCode P x = polynomialSupportCode P y := by
  funext i
  exact congrArg (fun p : Prop => decide p)
    (propext (polynomial_nonneg_iff_of_root_cell (P i) S (hroots i) hxy))


noncomputable def polynomialRootCellFlag {I : Type*} (P : I → Polynomial ℝ)
    (S : Finset ℝ) (keep : (I → Bool) → Bool) (c : S → Ordering) : ℂ :=
  if ∃ x : ℝ, rootCellCode S x = c ∧ keep (polynomialSupportCode P x) = true then 1 else 0

theorem polynomialRootCellFlag_norm {I : Type*} (P : I → Polynomial ℝ)
    (S : Finset ℝ) (keep : (I → Bool) → Bool) (c : S → Ordering) :
    ‖polynomialRootCellFlag P S keep c‖ ≤ 1 := by
  unfold polynomialRootCellFlag
  split_ifs <;> norm_num

theorem polynomialRootCellFlag_value {I : Type*} (P : I → Polynomial ℝ)
    (S : Finset ℝ) (hroots : ∀ i r, r ∈ (P i).roots → r ∈ S)
    (keep : (I → Bool) → Bool) (x : ℝ) :
    polynomialRootCellFlag P S keep (rootCellCode S x) =
      if keep (polynomialSupportCode P x) = true then 1 else 0 := by
  have he : (∃ y : ℝ, rootCellCode S y = rootCellCode S x ∧
      keep (polynomialSupportCode P y) = true) ↔ keep (polynomialSupportCode P x) = true := by
    constructor
    · rintro ⟨y, hy, hk⟩
      rw [polynomialSupportCode_of_rootCell P S hroots hy] at hk
      exact hk
    · intro hk
      exact ⟨x, rfl, hk⟩
  simp only [polynomialRootCellFlag, he]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/PolynomialCircleEstimate.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem sum_zmod_val {N : ℕ} [NeZero N] {E : Type*} [AddCommMonoid E]
    (f : ℕ → E) : (∑ j : ZMod N, f j.val) = ∑ j ∈ Finset.range N, f j := by
  cases N with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => exact Fin.sum_univ_eq_sum_range f (n + 1)

noncomputable def finitePolynomial {E : Type*} [AddCommMonoid E] [Module ℂ E]
    (c : ℕ → E) (N : ℕ) (u : ℂ) : E := ∑ i ∈ Finset.range N, u ^ i • c i

theorem cyclicPolynomial_eq_finitePolynomial {N : ℕ} [NeZero N]
    {E : Type*} [AddCommGroup E] [Module ℂ E] (c : ℕ → E) (r : ℝ) (z : ZMod N) :
    cyclicPolynomial (fun i : ZMod N => c i.val) r z =
      finitePolynomial c N ((r : ℂ) * ZMod.stdAddChar z) := by
  have hc (i : ZMod N) : ZMod.stdAddChar (i * z) = ZMod.stdAddChar z ^ i.val := by
    calc
      _ = ZMod.stdAddChar ((i.val : ZMod N) * z) := by rw [ZMod.natCast_zmod_val]
      _ = _ := by rw [← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]
  unfold cyclicPolynomial finitePolynomial
  calc
    _ = ∑ i : ZMod N, (((r : ℂ) * ZMod.stdAddChar z) ^ i.val) • c i.val := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hc, smul_smul, mul_pow, Complex.ofReal_pow, mul_comm]
    _ = _ := sum_zmod_val (N := N) (fun i => (((r : ℂ) * ZMod.stdAddChar z) ^ i) • c i)

noncomputable def finitePolynomial₂ {E : Type*} [AddCommMonoid E] [Module ℂ E]
    (c : ℕ → ℕ → E) (N : ℕ) (u v : ℂ) : E :=
  finitePolynomial (fun i => finitePolynomial (c i) N v) N u

theorem finitePolynomial₂_coefficient_norm_le {N : ℕ} [NeZero N]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (c : ℕ → ℕ → E) (r M : ℝ) (hr : 0 < r)
    (hM : ∀ u v : ℂ, ‖u‖ = r → ‖v‖ = r → ‖finitePolynomial₂ c N u v‖ ≤ M)
    (i j : ℕ) (hi : i < N) (hj : j < N) :
    ‖c i j‖ ≤ M / r ^ i / r ^ j := by
  have hn (z : ZMod N) : ‖(r : ℂ) * ZMod.stdAddChar z‖ = r := by
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
      ZMod.stdAddChar_apply, Circle.norm_coe, mul_one]
  have hgrid (z w : ZMod N) :
      ‖cyclicPolynomial (fun i : ZMod N =>
        cyclicPolynomial (fun j : ZMod N => c i.val j.val) r w) r z‖ ≤ M := by
    simp_rw [cyclicPolynomial_eq_finitePolynomial]
    rw [cyclicPolynomial_eq_finitePolynomial
      (fun i => finitePolynomial (c i) N ((r : ℂ) * ZMod.stdAddChar w)) r z]
    exact hM _ _ (hn z) (hn w)
  have hh := cyclicPolynomial_two_coefficient_norm_le
    (fun i j : ZMod N => c i.val j.val) r M hr hgrid (i : ZMod N) (j : ZMod N)
  simpa only [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] using hh

theorem finitePolynomial₂_truncation_error {N : ℕ} [NeZero N]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (c : ℕ → ℕ → E) (r M : ℝ) (hr : 1 < r) (hM0 : 0 ≤ M)
    (hM : ∀ u v : ℂ, ‖u‖ = r → ‖v‖ = r → ‖finitePolynomial₂ c N u v‖ ≤ M)
    (K : ℕ) :
    ‖finitePolynomial₂ c N 1 1 - rectangularPolynomialSum c N K‖ ≤
      2 * M * r⁻¹ ^ (K + 1) / (1 - r⁻¹) ^ 2 := by
  have hr0 : 0 < r := lt_trans zero_lt_one hr
  have hc (i : ℕ) (hi : i < N) (j : ℕ) (hj : j < N) :
      ‖c i j‖ ≤ M * r⁻¹ ^ i * r⁻¹ ^ j := by
    simpa only [div_eq_mul_inv, inv_pow] using
      finitePolynomial₂_coefficient_norm_le c r M hr0 hM i j hi hj
  simpa only [finitePolynomial₂, finitePolynomial, one_pow, one_smul] using
    rectangularPolynomialSum_error c N K M r⁻¹ hM0 (inv_nonneg.mpr hr0.le)
      ((inv_lt_one₀ hr0).mpr hr) hc

theorem finitePolynomial₂_coefficient_unique {N : ℕ} [NeZero N]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (c d : ℕ → ℕ → E)
    (h : ∀ u v, finitePolynomial₂ c N u v = finitePolynomial₂ d N u v)
    (i j : ℕ) (hi : i < N) (hj : j < N) : c i j = d i j := by
  have hz (u v : ℂ) : finitePolynomial₂ (fun i j => c i j - d i j) N u v = 0 := by
    simp only [finitePolynomial₂, finitePolynomial, smul_sub, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (h u v)
  have hc := finitePolynomial₂_coefficient_norm_le (fun i j => c i j - d i j)
    1 0 (by norm_num) (by intro u v _ _; rw [hz]; simp) i j hi hj
  have he : c i j - d i j = 0 := norm_le_zero_iff.mp (by simpa using hc)
  exact sub_eq_zero.mp he

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/SparseConductorCutoff.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter
open scoped Classical BigOperators

noncomputable def sparseTruncationDegree (C L : ℝ) : ℕ := ⌈C * L⌉₊

noncomputable def sparseConductorCutoff (C L : ℝ) : ℕ :=
  ⌈Real.exp (2 * (sparseTruncationDegree C L : ℝ) * Real.exp ((9 / 10 : ℝ) * L))⌉₊

theorem sparseConductorCutoff_pos (C L : ℝ) : 0 < sparseConductorCutoff C L :=
  Nat.ceil_pos.mpr (Real.exp_pos _)

theorem sparseConductorCutoff_log_lower (C L : ℝ) :
    2 * (sparseTruncationDegree C L : ℝ) * Real.exp ((9 / 10 : ℝ) * L) ≤
      Real.log (sparseConductorCutoff C L) := by
  have hh := Nat.le_ceil (Real.exp
    (2 * (sparseTruncationDegree C L : ℝ) * Real.exp ((9 / 10 : ℝ) * L)))
  have hp := Real.log_le_log (Real.exp_pos _) hh
  simpa only [Real.log_exp, sparseConductorCutoff] using hp

theorem sparseConductorCutoff_log_upper (C L : ℝ) (hC : 0 ≤ C) (hL : 1 ≤ L) :
    Real.log (sparseConductorCutoff C L) ≤ (2 * C + 3) * L * Real.exp ((9 / 10 : ℝ) * L) := by
  let S := 2 * (sparseTruncationDegree C L : ℝ) * Real.exp ((9 / 10 : ℝ) * L)
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have he : 1 ≤ Real.exp S := Real.one_le_exp hS
  have hc := Nat.ceil_lt_add_one (Real.exp_nonneg S)
  have hc' : (sparseConductorCutoff C L : ℝ) ≤ 2 * Real.exp S := by
    dsimp [sparseConductorCutoff]
    change (⌈Real.exp S⌉₊ : ℝ) ≤ _
    linarith
  have hp : 0 < (sparseConductorCutoff C L : ℝ) := by
    exact_mod_cast sparseConductorCutoff_pos C L
  have hlog := Real.log_le_log hp hc'
  rw [Real.log_mul (by norm_num) (Real.exp_ne_zero _), Real.log_exp] at hlog
  have hk : (sparseTruncationDegree C L : ℝ) ≤ C * L + 1 :=
    (Nat.ceil_lt_add_one (mul_nonneg hC (by linarith))).le
  have hEL : 1 ≤ Real.exp ((9 / 10 : ℝ) * L) := Real.one_le_exp (by positivity)
  have h2 : Real.log (2 : ℝ) ≤ 1 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at hh ⊢
    exact hh
  dsimp [S] at hlog
  have hmul := mul_le_mul_of_nonneg_right hk (Real.exp_nonneg ((9 / 10 : ℝ) * L))
  nlinarith

theorem eventual_sparseConductorCutoff (C : ℝ) (hC : 0 < C) :
    ∀ᶠ L : ℝ in atTop, 101 ≤ sparseConductorCutoff C L ∧
      L ^ 2 ≤ Real.log (sparseConductorCutoff C L) ∧
      Real.log (sparseConductorCutoff C L) ≤
        (2 * C + 3) * L * Real.exp ((9 / 10 : ℝ) * L) := by
  have hsmall := ((isLittleO_pow_exp_pos_mul_atTop 1
    (show (0 : ℝ) < 9 / 10 by norm_num))).bound (show 0 < 2 * C by positivity)
  filter_upwards [hsmall, eventually_ge_atTop (11 : ℝ)] with L hs hL
  have hL0 : 0 ≤ L := by linarith
  have hs' : L ≤ 2 * C * Real.exp ((9 / 10 : ℝ) * L) := by
    simpa only [pow_one, Real.norm_eq_abs, abs_of_nonneg hL0,
      abs_of_pos (Real.exp_pos _)] using hs
  have hk : C * L ≤ (sparseTruncationDegree C L : ℝ) := Nat.le_ceil _
  have hlower : L ^ 2 ≤ Real.log (sparseConductorCutoff C L) := by
    have hmul := mul_le_mul_of_nonneg_right hs' hL0
    have hmul' := mul_le_mul_of_nonneg_right hk (Real.exp_nonneg ((9 / 10 : ℝ) * L))
    have hh := sparseConductorCutoff_log_lower C L
    nlinarith
  have hpos : 0 < (sparseConductorCutoff C L : ℝ) := by
    exact_mod_cast sparseConductorCutoff_pos C L
  have hnum : (101 : ℝ) ≤ sparseConductorCutoff C L := by
    have hh := Real.log_le_self hpos.le
    nlinarith
  exact ⟨by exact_mod_cast hnum, hlower, sparseConductorCutoff_log_upper C L hC.le (by linarith)⟩

theorem sparse_product_le_conductor_cutoff {ι : Type*} (S : Finset ι) (p : ι → ℕ)
    (C L : ℝ) (hp : ∀ i ∈ S, 0 < p i)
    (hlog : ∀ i ∈ S, Real.log (p i) ≤ Real.exp ((9 / 10 : ℝ) * L))
    (hcard : S.card ≤ 2 * sparseTruncationDegree C L) :
    ∏ i ∈ S, p i ≤ sparseConductorCutoff C L := by
  have hprod : (0 : ℝ) < ∏ i ∈ S, (p i : ℝ) :=
    Finset.prod_pos (fun i hi => by exact_mod_cast hp i hi)
  have hsum : (∑ i ∈ S, Real.log (p i)) ≤
      2 * (sparseTruncationDegree C L : ℝ) * Real.exp ((9 / 10 : ℝ) * L) := by
    calc
      _ ≤ ∑ _i ∈ S, Real.exp ((9 / 10 : ℝ) * L) := Finset.sum_le_sum hlog
      _ = (S.card : ℝ) * Real.exp ((9 / 10 : ℝ) * L) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Real.exp_nonneg _)
  have he : (∏ i ∈ S, (p i : ℝ)) ≤ Real.exp
      (2 * (sparseTruncationDegree C L : ℝ) * Real.exp ((9 / 10 : ℝ) * L)) := by
    apply (Real.log_le_iff_le_exp hprod).mp
    rw [Real.log_prod (fun i hi => (by exact_mod_cast (hp i hi).ne' : (p i : ℝ) ≠ 0))]
    exact hsum
  have hh : (∏ i ∈ S, (p i : ℝ)) ≤ (sparseConductorCutoff C L : ℝ) :=
    he.trans (Nat.le_ceil _)
  exact_mod_cast hh

end Ostmann

end OAI

end
