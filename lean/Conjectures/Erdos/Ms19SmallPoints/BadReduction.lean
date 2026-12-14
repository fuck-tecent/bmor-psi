import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

open scoped Matrix NumberField Classical

namespace Ms19SmallPointsProof

abbrev Co (K : Type) (d : ℕ) := Fin 2 × Fin (d + 1) → K

noncomputable def polK {K : Type} [Field K] {d : ℕ} (F : Co K d) (i : Fin 2) : Polynomial K :=
  ∑ j : Fin (d + 1), Polynomial.C (F (i, j)) * Polynomial.X ^ j.val

lemma coeffPolK {K : Type} [Field K] {d : ℕ} (F : Co K d) (i : Fin 2) (j : ℕ) (h : j ≤ d) :
    (polK F i).coeff j = F (i, ⟨j, by omega⟩) := by
  rw [polK, Polynomial.finsetSum_coeff, Finset.sum_eq_single (⟨j, by omega⟩ : Fin (d + 1))]
  · simp
  · intro k _ hk
    rw [Polynomial.coeff_C_mul_X_pow]
    have hne : j ≠ k.val := fun e => hk (Fin.ext e.symm)
    simp [hne]
  · simp

lemma degPolK {K : Type} [Field K] {d : ℕ} (F : Co K d) (i : Fin 2) :
    (polK F i).natDegree ≤ d := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [polK, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [Polynomial.coeff_C_mul_X_pow]
  have hne : n ≠ k.val := by have := k.isLt; omega
  simp [hne]

noncomputable def sylvMat {K : Type} [Field K] {d : ℕ} (F : Co K d) : Matrix (Fin (d + d)) (Fin (d + d)) K :=
  (Polynomial.sylvester (polK F 0) (polK F 1) d d)ᵀ

noncomputable def sylvRow {K : Type} [Field K] {d : ℕ} (F : Co K d) (i : Fin 2) (j : Fin d) (k : Fin (d + d)) : K :=
  if k.val ∈ Set.Icc j.val (j.val + d) then (polK F i).coeff (k.val - j.val) else 0

lemma sylvRow_val {K : Type} [Field K] {d : ℕ} (F : Co K d) (i : Fin 2) (j : Fin d)
    (k : Fin (d + d)) : sylvRow F i j k = 0 ∨ ∃ t, sylvRow F i j k = F t := by
  unfold sylvRow
  split_ifs with h
  · rw [Set.mem_Icc] at h
    right
    rw [coeffPolK F i (k.val - j.val) (by omega)]
    exact ⟨_, rfl⟩
  · exact Or.inl rfl

lemma sylvMat_val {K : Type} [Field K] {d : ℕ} (F : Co K d) (r k : Fin (d + d)) :
    sylvMat F r k = 0 ∨ ∃ t, sylvMat F r k = F t := by
  induction r using Fin.addCases with
  | left j =>
    simpa only [sylvMat, Matrix.transpose_apply, Polynomial.sylvester, Matrix.of_apply,
      Fin.addCases_left, sylvRow] using sylvRow_val F 1 j k
  | right j =>
    simpa only [sylvMat, Matrix.transpose_apply, Polynomial.sylvester, Matrix.of_apply,
      Fin.addCases_right, sylvRow] using sylvRow_val F 0 j k

def monK {K : Type} [Field K] (v : Fin 2 → K) (n j : ℕ) : K :=
  v 0 ^ j * v 1 ^ (n - j)

def vecK {K : Type} [Field K] (v : Fin 2 → K) (d : ℕ) (k : Fin (d + d)) : K :=
  monK v (d + d - 1) k.val

def liftK {K : Type} [Field K] : Option K → Fin 2 → K :=
  fun x => Option.elim x ![1, 0] (fun z => ![z, 1])

noncomputable def projK {K : Type} [Field K] : (Fin 2 → K) → Option K :=
  fun v => if v 1 = 0 then (none : Option K) else some (v 0 / v 1)

def evalK {K : Type} [Field K] {d : ℕ} (F : Co K d) (v : Fin 2 → K) (i : Fin 2) : K :=
  ∑ j : Fin (d + 1), F (i, j) * v 0 ^ j.val * v 1 ^ (d - j.val)

def goodK {K : Type} [Field K] {d : ℕ} (F : Co K d) : Prop :=
  ∀ x y : AlgebraicClosure K, x ≠ 0 ∨ y ≠ 0 →
    ∃ i : Fin 2, (∑ j : Fin (d + 1), algebraMap K (AlgebraicClosure K) (F (i, j)) *
      x ^ j.val * y ^ (d - j.val)) ≠ 0

lemma sylvRow_dot {K : Type} [Field K] {d : ℕ} (F : Co K d) (v : Fin 2 → K) (i : Fin 2)
    (j : Fin d) :
    sylvRow F i j ⬝ᵥ vecK v d = evalK F v i * monK v (d - 1) j.val := by
  let e : Fin (d + 1) → Fin (d + d) := fun l => ⟨j.val + l.val, by omega⟩
  have he : Function.Injective e := fun a b h =>
    Fin.ext (Nat.add_left_cancel (congrArg Fin.val h : j.val + a.val = j.val + b.val))
  rw [dotProduct, evalK, Finset.sum_mul]
  symm
  refine Fintype.sum_of_injective e he _ _ ?_ ?_
  · intro k hk
    have hn : k.val ∉ Set.Icc j.val (j.val + d) := by
      rw [Set.mem_Icc]
      intro h
      exact hk ⟨⟨k.val - j.val, by omega⟩, Fin.ext (by dsimp [e]; omega)⟩
    simp [sylvRow, hn]
  · intro l
    have hmem : (e l).val ∈ Set.Icc j.val (j.val + d) := by
      rw [Set.mem_Icc]; dsimp [e]; omega
    have hsub : (e l).val - j.val = l.val := by dsimp [e]; omega
    simp only [sylvRow, hmem, ↓reduceIte, hsub, coeffPolK F i l.val (by omega), Fin.eta, vecK, monK]
    have hpow : d + d - 1 - (j.val + l.val) = (d - l.val) + (d - 1 - j.val) := by
      have := l.isLt; have := j.isLt; omega
    dsimp [e]
    rw [hpow, pow_add, pow_add]
    ring

lemma sylvMat_imageval {K : Type} [Field K] {d : ℕ} (F : Co K d) (v : Fin 2 → K)
    (r : Fin (d + d)) :
    ∃ p : Fin 2 × Fin d, (sylvMat F *ᵥ vecK v d) r = evalK F v p.1 * monK v (d - 1) p.2.val := by
  induction r using Fin.addCases with
  | left j =>
    refine ⟨(1, j), ?_⟩
    simpa only [sylvMat, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Polynomial.sylvester,
      Matrix.of_apply, Fin.addCases_left, sylvRow] using sylvRow_dot F v 1 j
  | right j =>
    refine ⟨(0, j), ?_⟩
    simpa only [sylvMat, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Polynomial.sylvester,
      Matrix.of_apply, Fin.addCases_right, sylvRow] using sylvRow_dot F v 0 j

private lemma resLeftK {K : Type} [Field K] {d : ℕ} (f g : Polynomial K) (hc : IsCoprime f g)
    (hf : f.natDegree ≤ d) (hg : g.natDegree ≤ d) (h : f.coeff d ≠ 0) :
    Polynomial.resultant f g d d ≠ 0 := by
  have hfd : f.natDegree = d := le_antisymm hf (Polynomial.le_natDegree_of_ne_zero h)
  have e := Polynomial.resultant_add_right_deg f g d g.natDegree (d - g.natDegree) le_rfl
  rw [Nat.add_sub_of_le hg] at e
  rw [e]
  exact mul_ne_zero (pow_ne_zero _ h) (by rw [← hfd]; exact Polynomial.resultant_ne_zero _ _ hc)

lemma sylvMat_detGood {K : Type} [Field K] {d : ℕ} (F : Co K d) (h : goodK F) :
    (sylvMat F).det ≠ 0 := by
  have hc : IsCoprime (polK F 0) (polK F 1) := by
    apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed K (AlgebraicClosure K) _ _).mpr
    intro a
    obtain ⟨i, hi⟩ := h a 1 (Or.inr one_ne_zero)
    fin_cases i
    · left; simpa [polK] using hi
    · right; simpa [polK] using hi
  obtain ⟨i, hi⟩ := h 1 0 (Or.inl one_ne_zero)
  rw [Finset.sum_eq_single (Fin.last d)] at hi
  · have hi' : (polK F i).coeff d ≠ 0 := by
      rw [coeffPolK _ _ _ le_rfl]
      intro h0
      apply hi
      simp [Fin.last, h0]
    rw [sylvMat, Matrix.det_transpose]
    change Polynomial.resultant (polK F 0) (polK F 1) d d ≠ 0
    fin_cases i
    · exact resLeftK _ _ hc (degPolK ..) (degPolK ..) hi'
    · rw [Polynomial.resultant_comm]
      exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
        (resLeftK _ _ hc.symm (degPolK ..) (degPolK ..) hi')
  · intro j _ hj
    have hn : d - j.val ≠ 0 := by
      have : j.val ≠ d := fun he => hj (Fin.ext he)
      omega
    rw [zero_pow hn, mul_zero]
  · simp

noncomputable def actK {K : Type} [Field K] {d : ℕ} (F : Co K d) (x : Option K) : Option K :=
  projK (evalK F (liftK x))

lemma liftK_ne_zero {K : Type} [Field K] (x : Option K) : liftK x ≠ 0 := by
  cases x with
  | none =>
    intro h
    have := congrFun h 0
    simp [liftK] at this
  | some z =>
    intro h
    have := congrFun h 1
    simp [liftK] at this

lemma projK_liftK {K : Type} [Field K] (x : Option K) : projK (liftK x) = x := by
  cases x <;> simp [projK, liftK]

lemma projK_smul {K : Type} [Field K] {c : K} (hc : c ≠ 0) (v : Fin 2 → K) :
    projK (c • v) = projK v := by
  unfold projK
  simp only [Pi.smul_apply, smul_eq_mul, mul_eq_zero, hc, false_or]
  split_ifs
  · rfl
  · congr 1
    exact mul_div_mul_left (v 0) (v 1) hc

lemma evalK_ne_zero {K : Type} [Field K] {d : ℕ} {F : Co K d} (hF : goodK F)
    {v : Fin 2 → K} (hv : v ≠ 0) : evalK F v ≠ 0 := by
  have hxy : algebraMap K (AlgebraicClosure K) (v 0) ≠ 0 ∨
      algebraMap K (AlgebraicClosure K) (v 1) ≠ 0 := by
    by_contra h
    push Not at h
    apply hv
    funext i
    fin_cases i
    · exact (map_eq_zero_iff (algebraMap K (AlgebraicClosure K)) (algebraMap K _).injective).mp h.1
    · exact (map_eq_zero_iff (algebraMap K (AlgebraicClosure K)) (algebraMap K _).injective).mp h.2
  obtain ⟨i, hi⟩ := hF (algebraMap K (AlgebraicClosure K) (v 0))
    (algebraMap K (AlgebraicClosure K) (v 1)) hxy
  intro h0
  apply hi
  have h0i : evalK F v i = 0 := congrFun h0 i
  have hmap := congrArg (algebraMap K (AlgebraicClosure K)) h0i
  simpa [evalK, map_sum, map_mul, map_pow] using hmap

lemma goodK_ne_zero {K : Type} [Field K] {d : ℕ} {F : Co K d} (hF : goodK F) : F ≠ 0 := by
  intro h0
  have := evalK_ne_zero hF (liftK_ne_zero (none : Option K))
  apply this
  funext i
  simp [evalK, h0]

lemma liftK_projK_exists_smul {K : Type} [Field K] {v : Fin 2 → K} (hv : v ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ v = c • liftK (projK v) := by
  by_cases h1 : v 1 = 0
  · have h0 : v 0 ≠ 0 := by
      intro h0
      apply hv
      funext i
      fin_cases i
      · exact h0
      · exact h1
    refine ⟨v 0, h0, ?_⟩
    funext i
    fin_cases i <;> simp [projK, liftK, h1]
  · refine ⟨v 1, h1, ?_⟩
    funext i
    fin_cases i
    · simp [projK, liftK, h1, mul_div_cancel₀ _ h1]
    · simp [projK, liftK, h1]

section Places
variable {K : Type} [Field K] [NumberField K]

noncomputable def supFin {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : NumberField.FinitePlace K) (x : ι → K) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => w (x i))

noncomputable def supInf {ι : Type*} [Fintype ι] [Nonempty ι]
    (v : NumberField.InfinitePlace K) (x : ι → K) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => v (x i))

lemma le_supFin {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : NumberField.FinitePlace K) (x : ι → K) (i : ι) :
    w (x i) ≤ supFin w x :=
  Finset.le_sup' (f := fun j => w (x j)) (Finset.mem_univ i)

omit [NumberField K] in
lemma le_supInf {ι : Type*} [Fintype ι] [Nonempty ι]
    (v : NumberField.InfinitePlace K) (x : ι → K) (i : ι) :
    v (x i) ≤ supInf v x :=
  Finset.le_sup' (f := fun j => v (x j)) (Finset.mem_univ i)

lemma supFin_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : NumberField.FinitePlace K) (x : ι → K) {B : ℝ} (h : ∀ i, w (x i) ≤ B) :
    supFin w x ≤ B :=
  Finset.sup'_le _ _ fun i _ => h i

omit [NumberField K] in
lemma supInf_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (v : NumberField.InfinitePlace K) (x : ι → K) {B : ℝ} (h : ∀ i, v (x i) ≤ B) :
    supInf v x ≤ B :=
  Finset.sup'_le _ _ fun i _ => h i

lemma supFin_nonneg {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : NumberField.FinitePlace K) (x : ι → K) : 0 ≤ supFin w x := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact (w.1.nonneg (x i)).trans (le_supFin w x i)

omit [NumberField K] in
lemma supInf_nonneg {ι : Type*} [Fintype ι] [Nonempty ι]
    (v : NumberField.InfinitePlace K) (x : ι → K) : 0 ≤ supInf v x := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact (v.1.nonneg (x i)).trans (le_supInf v x i)

lemma supFin_pos {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : NumberField.FinitePlace K) {x : ι → K} (hx : x ≠ 0) : 0 < supFin w x := by
  have ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext h)
  exact (NumberField.FinitePlace.pos_iff.mpr hi).trans_le (le_supFin w x i)

omit [NumberField K] in
lemma supInf_pos {ι : Type*} [Fintype ι] [Nonempty ι]
    (v : NumberField.InfinitePlace K) {x : ι → K} (hx : x ≠ 0) : 0 < supInf v x := by
  have ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext h)
  exact (v.pos_iff.mpr hi).trans_le (le_supInf v x i)

lemma supFin_eq_iSup {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : NumberField.FinitePlace K) (x : ι → K) :
    supFin w x = ⨆ i, w (x i) := by
  apply le_antisymm
  · exact supFin_le w x fun i => le_ciSup (f := fun j => w (x j)) (Set.finite_range _).bddAbove i
  · exact ciSup_le (le_supFin w x)

omit [NumberField K] in
lemma supInf_eq_iSup {ι : Type*} [Fintype ι] [Nonempty ι]
    (v : NumberField.InfinitePlace K) (x : ι → K) :
    supInf v x = ⨆ i, v (x i) := by
  apply le_antisymm
  · exact supInf_le v x fun i => le_ciSup (f := fun j => v (x j)) (Set.finite_range _).bddAbove i
  · exact ciSup_le (le_supInf v x)

lemma exists_eq_supFin {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : NumberField.FinitePlace K) (x : ι → K) :
    ∃ i : ι, w (x i) = supFin w x := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j => w (x j))
  exact ⟨i, hi.symm⟩

lemma finitePlace_sum_le {α : Type*} (w : NumberField.FinitePlace K)
    (s : Finset α) (f : α → K) {B : ℝ} (hB : 0 ≤ B) (hf : ∀ i ∈ s, w (f i) ≤ B) :
    w (∑ i ∈ s, f i) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (w.add_le _ _).trans (max_le (hf a (Finset.mem_insert_self a s)) ?_)
    exact ih fun i hi => hf i (Finset.mem_insert_of_mem hi)

lemma finitePlace_det_le {n : ℕ} (w : NumberField.FinitePlace K)
    (M : Matrix (Fin n) (Fin n) K) {B : ℝ} (hB : 0 ≤ B)
    (hM : ∀ i j, w (M i j) ≤ B) :
    w M.det ≤ B ^ n := by
  rw [Matrix.det_apply]
  refine finitePlace_sum_le w Finset.univ _ (pow_nonneg hB n) fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul, map_mul]
  have hs : w ((Equiv.Perm.sign σ : ℤ) : K) ≤ 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h, map_neg_eq_map]
  have hp : w (∏ i : Fin n, M (σ i) i) ≤ B ^ n := by
    rw [map_prod]
    calc
      ∏ i : Fin n, w (M (σ i) i) ≤ ∏ _i : Fin n, B :=
        Finset.prod_le_prod₀ (fun i _ => w.1.nonneg _) (fun i _ => hM (σ i) i)
      _ = B ^ n := by simp
  calc
    w ((Equiv.Perm.sign σ : ℤ) : K) * w (∏ i : Fin n, M (σ i) i)
      ≤ 1 * B ^ n := mul_le_mul hs hp (w.1.nonneg _) zero_le_one
    _ = B ^ n := one_mul _

omit [NumberField K] in
lemma infinitePlace_det_le {n : ℕ} (v : NumberField.InfinitePlace K)
    (M : Matrix (Fin n) (Fin n) K) {B : ℝ} (_hB : 0 ≤ B)
    (hM : ∀ i j, v (M i j) ≤ B) :
    v M.det ≤ (n.factorial : ℝ) * B ^ n := by
  rw [Matrix.det_apply]
  calc
    v (∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • ∏ i : Fin n, M (σ i) i)
      ≤ ∑ σ : Equiv.Perm (Fin n), v (Equiv.Perm.sign σ • ∏ i : Fin n, M (σ i) i) :=
        AbsoluteValue.sum_le v.1 _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), B ^ n := by
        refine Finset.sum_le_sum fun σ _ => ?_
        rw [Units.smul_def, zsmul_eq_mul, map_mul]
        have hs : v ((Equiv.Perm.sign σ : ℤ) : K) = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
          · simp [h]
          · simp only [h, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
            exact (v.1.map_neg 1).trans v.1.map_one
        rw [hs, one_mul, map_prod]
        calc
          ∏ i : Fin n, v (M (σ i) i) ≤ ∏ _i : Fin n, B :=
            Finset.prod_le_prod₀ (fun i _ => v.1.nonneg _) (fun i _ => hM (σ i) i)
          _ = B ^ n := by simp
    _ = (n.factorial : ℝ) * B ^ n := by
        simp [Fintype.card_perm]

lemma finitePlace_lt_one_le_inv_absNorm (w : NumberField.FinitePlace K) {x : K}
    (hx : w x < 1) :
    w x ≤ (w.maximalIdeal.asIdeal.absNorm : ℝ)⁻¹ := by
  by_cases hx0 : x = 0
  · rw [hx0, map_zero]
    positivity
  rcases IsFractionRing.div_surjective (𝓞 K) x with ⟨a, b, hb, rfl⟩
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have ha0 : a ≠ 0 := by
    intro ha
    apply hx0
    simp [ha]
  have ha_eq := NumberField.FinitePlace.apply_mul_absNorm_pow_eq_one w ha0
  have hb_eq := NumberField.FinitePlace.apply_mul_absNorm_pow_eq_one w hb0
  let N : ℝ := (w.maximalIdeal.asIdeal.absNorm : ℝ)
  have hN1 : (1 : ℝ) < N := by
    dsimp [N]
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  have hN0 : 0 < N := by linarith
  let ma : ℕ := multiplicity w.maximalIdeal.asIdeal (Ideal.span {a})
  let mb : ℕ := multiplicity w.maximalIdeal.asIdeal (Ideal.span {b})
  have hwa : w (a : K) = (N ^ ma)⁻¹ := eq_inv_of_mul_eq_one_left ha_eq
  have hwb : w (b : K) = (N ^ mb)⁻¹ := eq_inv_of_mul_eq_one_left hb_eq
  have hdiv : w (algebraMap (𝓞 K) K a / algebraMap (𝓞 K) K b) = N ^ mb / N ^ ma := by
    rw [map_div₀]
    change w (a : K) / w (b : K) = N ^ mb / N ^ ma
    rw [hwa, hwb, inv_div_inv]
  rw [hdiv] at hx ⊢
  have hlt : N ^ mb < N ^ ma := (div_lt_one (pow_pos hN0 ma)).mp hx
  have hmlt : mb < ma := by
    by_contra hge
    push Not at hge
    have : N ^ ma ≤ N ^ mb := pow_le_pow_right₀ hN1.le hge
    linarith
  have hmle : mb + 1 ≤ ma := hmlt
  have hpow : N ^ (mb + 1) ≤ N ^ ma := pow_le_pow_right₀ hN1.le hmle
  rw [pow_succ] at hpow
  rw [div_le_iff₀ (pow_pos hN0 ma)]
  calc
    N ^ mb = N⁻¹ * (N ^ mb * N) := by field_simp
    _ ≤ N⁻¹ * N ^ ma := mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr hN0.le)

lemma log_absNorm_le_neg_log_of_lt_one (w : NumberField.FinitePlace K) {x : K}
    (hx0 : x ≠ 0) (hx : w x < 1) :
    Real.log (w.maximalIdeal.asIdeal.absNorm : ℝ) ≤ -Real.log (w x) := by
  have hle := finitePlace_lt_one_le_inv_absNorm w hx
  have hpos : 0 < w x := NumberField.FinitePlace.pos_iff.mpr hx0
  have hlog := Real.log_le_log hpos hle
  rw [Real.log_inv] at hlog
  linarith

def valRing (w : NumberField.FinitePlace K) : Subring K :=
  { carrier := {x : K | w x ≤ 1}
    mul_mem' := fun {a b} ha hb => by
      change w (a * b) ≤ 1
      rw [map_mul]
      have ha' : w a ≤ 1 := ha; have hb' : w b ≤ 1 := hb
      have ha0 : 0 ≤ w a := w.1.nonneg a; have hb0 : 0 ≤ w b := w.1.nonneg b; nlinarith
    one_mem' := by change w 1 ≤ 1; simp
    zero_mem' := by change w 0 ≤ 1; simp
    neg_mem' := fun {a} ha => by change w (-a) ≤ 1; simpa using ha, add_mem' := fun {a b} ha hb => (w.add_le a b).trans (max_le ha hb) }

def valMaxIdeal (w : NumberField.FinitePlace K) : Ideal (valRing w) :=
  { carrier := {x : valRing w | w x.val < 1}
    smul_mem' := fun c {x} hx => by
      change w (c.val * x.val) < 1
      rw [map_mul]
      have hc : w c.val ≤ 1 := c.2
      have hx' : w x.val < 1 := hx
      have hc0 : 0 ≤ w c.val := w.1.nonneg c.val; have hx0 : 0 ≤ w x.val := w.1.nonneg x.val; nlinarith
    zero_mem' := by change w 0 < 1; simp, add_mem' := fun {a b} ha hb => (w.add_le a.val b.val).trans_lt (max_lt ha hb) }

lemma valMaxIdeal_isMaximal (w : NumberField.FinitePlace K) :
    (valMaxIdeal w).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨?_, ?_⟩
  · change ¬ (w 1 < 1)
    simp
  · intro J x hJ hn hx
    have hxle : w x.val ≤ 1 := x.2
    have hxeq : w x.val = 1 := le_antisymm hxle (not_lt.mp hn)
    have hx0 : x.val ≠ 0 := fun h => by rw [h, map_zero] at hxeq; norm_num at hxeq
    have hinv : w (x.val⁻¹) ≤ 1 := by rw [map_inv₀, hxeq, inv_one]
    let y : valRing w := ⟨x.val⁻¹, hinv⟩
    have hxy : y * x = 1 := Subtype.ext (inv_mul_cancel₀ hx0)
    rw [← hxy]
    exact J.mul_mem_left y hx

noncomputable abbrev resField (w : NumberField.FinitePlace K) : Type :=
  valRing w ⧸ valMaxIdeal w

noncomputable instance resField_field (w : NumberField.FinitePlace K) : Field (resField w) :=
  @Ideal.Quotient.field (valRing w) _ (valMaxIdeal w) (valMaxIdeal_isMaximal w)

noncomputable def resMk (w : NumberField.FinitePlace K) : valRing w →+* resField w :=
  Ideal.Quotient.mk (valMaxIdeal w)

lemma resMk_eq_zero_iff (w : NumberField.FinitePlace K) (x : valRing w) :
    resMk w x = 0 ↔ w x.val < 1 :=
  Ideal.Quotient.eq_zero_iff_mem

lemma resMk_ne_zero_iff (w : NumberField.FinitePlace K) (x : valRing w) :
    resMk w x ≠ 0 ↔ w x.val = 1 := by
  rw [ne_eq, resMk_eq_zero_iff]
  constructor
  · intro h
    exact le_antisymm x.2 (not_lt.mp h)
  · intro h
    linarith

lemma hasFiniteMulSupport_supFin {ι : Type*} [Fintype ι] [Nonempty ι]
    {x : ι → K} (hx : x ≠ 0) :
    (fun w : NumberField.FinitePlace K => supFin w x).HasFiniteMulSupport := by
  have ⟨i0, hi0⟩ : ∃ i0, x i0 ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext h)
  have hfin : (⋃ i : ι, {w : NumberField.FinitePlace K | w (x i) ≠ 1 ∧ x i ≠ 0}).Finite := by
    refine Set.finite_iUnion fun i => ?_
    by_cases hi : x i = 0
    · simp [hi]
    · exact (NumberField.FinitePlace.hasFiniteMulSupport hi).subset fun w hw => hw.1
  refine hfin.subset ?_
  intro w hw
  simp only [Function.mem_mulSupport] at hw
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
  obtain ⟨j, hj⟩ := exists_eq_supFin w x
  by_cases hj0 : x j = 0
  · exfalso
    have hpos := supFin_pos w hx
    rw [← hj, hj0, map_zero] at hpos
    linarith
  · exact ⟨j, by rw [hj]; exact hw, hj0⟩

lemma logHeight_eq_sum_sup {ι : Type*} [Fintype ι] [Nonempty ι]
    {x : ι → K} (hx : x ≠ 0) (S : Finset (NumberField.FinitePlace K))
    (hS : ∀ w : NumberField.FinitePlace K, supFin w x ≠ 1 → w ∈ S) :
    Height.logHeight x =
      (∑ v : NumberField.InfinitePlace K, (v.mult : ℝ) * Real.log (supInf v x)) +
      ∑ w ∈ S, Real.log (supFin w x) := by
  rw [Height.logHeight, NumberField.mulHeight_eq hx]
  have hinf_pos : 0 < ∏ v : NumberField.InfinitePlace K, (⨆ i, v (x i)) ^ v.mult := by
    refine Finset.prod_pos fun v _ => pow_pos ?_ _
    rw [← supInf_eq_iSup]
    exact supInf_pos v hx
  have hfin_eq : (∏ᶠ w : NumberField.FinitePlace K, ⨆ i, w (x i)) =
      ∏ w ∈ S, supFin w x := by
    have heq : (fun w : NumberField.FinitePlace K => ⨆ i, w (x i)) =
        fun w => supFin w x := funext fun w => (supFin_eq_iSup w x).symm
    rw [heq]
    exact finprod_eq_prod_of_mulSupport_subset _ (fun w hw => hS w hw)
  have hfin_pos : 0 < ∏ w ∈ S, supFin w x :=
    Finset.prod_pos fun w _ => supFin_pos w hx
  rw [hfin_eq, Real.log_mul hinf_pos.ne' hfin_pos.ne']
  congr 1
  · rw [Real.log_prod fun v _ => (pow_pos (by rw [← supInf_eq_iSup]; exact supInf_pos v hx) _).ne']
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Real.log_pow, ← supInf_eq_iSup]
  · rw [Real.log_prod fun w _ => (supFin_pos w hx).ne']

lemma product_formula_log {x : K} (hx : x ≠ 0) (S : Finset (NumberField.FinitePlace K))
    (hS : ∀ w : NumberField.FinitePlace K, w x ≠ 1 → w ∈ S) :
    (∑ v : NumberField.InfinitePlace K, (v.mult : ℝ) * Real.log (v x)) +
      ∑ w ∈ S, Real.log (w x) = 0 := by
  have hpf := NumberField.prod_abs_eq_one hx
  have hfin : (∏ᶠ w : NumberField.FinitePlace K, w x) = ∏ w ∈ S, w x :=
    finprod_eq_prod_of_mulSupport_subset _ fun w hw => hS w hw
  rw [hfin] at hpf
  have hinf_pos : 0 < ∏ v : NumberField.InfinitePlace K, v x ^ v.mult :=
    Finset.prod_pos fun v _ => pow_pos (v.pos_iff.mpr hx) _
  have hfin_pos : 0 < ∏ w ∈ S, w x :=
    Finset.prod_pos fun w _ => NumberField.FinitePlace.pos_iff.mpr hx
  have hlog := congrArg Real.log hpf
  rw [Real.log_one, Real.log_mul hinf_pos.ne' hfin_pos.ne',
    Real.log_prod fun v _ => (pow_pos (v.pos_iff.mpr hx) _).ne',
    Real.log_prod fun w _ => (NumberField.FinitePlace.pos_iff.mpr hx).ne'] at hlog
  simpa only [Real.log_pow] using hlog

section BadPlaces
variable {d : ℕ} (F : Co K d)

noncomputable def resVal : K := (sylvMat F).det

omit [NumberField K] in
lemma resVal_ne_zero (hF : goodK F) : resVal F ≠ 0 :=
  sylvMat_detGood F hF

lemma w_resVal_le (w : NumberField.FinitePlace K) :
    w (resVal F) ≤ supFin w F ^ (2 * d) := by
  have h := finitePlace_det_le w (sylvMat F) (supFin_nonneg w F) (fun r k => by
    rcases sylvMat_val F r k with h0 | ⟨t, ht⟩
    · rw [h0, map_zero]; exact supFin_nonneg w F
    · rw [ht]; exact le_supFin w F t)
  simpa [resVal, two_mul] using h

omit [NumberField K] in
lemma inf_resVal_le (v : NumberField.InfinitePlace K) :
    v (resVal F) ≤ ((2 * d).factorial : ℝ) * supInf v F ^ (2 * d) := by
  have h := infinitePlace_det_le v (sylvMat F) (supInf_nonneg v F) (fun r k => by
    rcases sylvMat_val F r k with h0 | ⟨t, ht⟩
    · rw [h0, map_zero]; exact supInf_nonneg v F
    · rw [ht]; exact le_supInf v F t)
  simpa [resVal, two_mul] using h

lemma badPlaces_finite (hF : goodK F) :
    {w : NumberField.FinitePlace K | w (resVal F) < supFin w F ^ (2 * d)}.Finite := by
  have h1 := NumberField.FinitePlace.hasFiniteMulSupport (resVal_ne_zero F hF)
  have h2 := hasFiniteMulSupport_supFin (goodK_ne_zero hF)
  refine (h1.union h2).subset ?_
  intro w hw
  by_contra hnot
  simp only [Set.mem_union, Function.mem_mulSupport, not_or, not_not] at hnot
  have : w (resVal F) = supFin w F ^ (2 * d) := by rw [hnot.1, hnot.2, one_pow]
  exact (ne_of_lt hw) this

noncomputable def badPlaces (hF : goodK F) : Finset (NumberField.FinitePlace K) :=
  (badPlaces_finite F hF).toFinset

lemma mem_badPlaces (hF : goodK F) (w : NumberField.FinitePlace K) :
    w ∈ badPlaces F hF ↔ w (resVal F) < supFin w F ^ (2 * d) :=
  Set.Finite.mem_toFinset _

lemma notMem_badPlaces_eq (hF : goodK F) {w : NumberField.FinitePlace K}
    (hw : w ∉ badPlaces F hF) :
    w (resVal F) = supFin w F ^ (2 * d) := by
  rw [mem_badPlaces] at hw
  exact le_antisymm (w_resVal_le F w) (not_lt.mp hw)

lemma badPlaces_sum_bound (hF : goodK F) :
    (∑ w ∈ badPlaces F hF, Real.log (w.maximalIdeal.asIdeal.absNorm : ℝ)) /
        (Module.finrank ℚ K : ℝ) ≤
      2 * (d : ℝ) * (Height.logHeight F / (Module.finrank ℚ K : ℝ)) +
        Real.log ((2 * d).factorial : ℝ) := by
  have hres0 : resVal F ≠ 0 := resVal_ne_zero F hF
  have hF0 : F ≠ 0 := goodK_ne_zero hF
  let S : Finset (NumberField.FinitePlace K) :=
    badPlaces F hF ∪ (NumberField.FinitePlace.hasFiniteMulSupport hres0).toFinset ∪
      (hasFiniteMulSupport_supFin hF0).toFinset
  have hS_res : ∀ w : NumberField.FinitePlace K, w (resVal F) ≠ 1 → w ∈ S := fun w hw =>
    Finset.mem_union_left _ (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).mpr hw))
  have hS_F : ∀ w : NumberField.FinitePlace K, supFin w F ≠ 1 → w ∈ S := fun w hw =>
    Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).mpr hw)
  have hbad_sub : badPlaces F hF ⊆ S :=
    (Finset.subset_union_left).trans Finset.subset_union_left
  have hterm : ∀ w ∈ S, 0 ≤ (2 * d : ℝ) * Real.log (supFin w F) - Real.log (w (resVal F)) := by
    intro w _
    have hpos1 : 0 < w (resVal F) := NumberField.FinitePlace.pos_iff.mpr hres0
    have hpos2 : 0 < supFin w F := supFin_pos w hF0
    have hle := Real.log_le_log hpos1 (w_resVal_le F w)
    rw [Real.log_pow] at hle
    push_cast at hle
    linarith
  have hbad_le : ∀ w ∈ badPlaces F hF,
      Real.log (w.maximalIdeal.asIdeal.absNorm : ℝ) ≤
        (2 * d : ℝ) * Real.log (supFin w F) - Real.log (w (resVal F)) := by
    intro w hw
    rw [mem_badPlaces] at hw
    obtain ⟨p0, hp0⟩ := exists_eq_supFin w F
    have hc0 : F p0 ≠ 0 := by
      intro h0
      have hpos := supFin_pos w hF0
      rw [← hp0, h0, map_zero] at hpos
      linarith
    let x : K := resVal F / (F p0) ^ (2 * d)
    have hx0 : x ≠ 0 := div_ne_zero hres0 (pow_ne_zero _ hc0)
    have hwx : w x = w (resVal F) / supFin w F ^ (2 * d) := by
      simp [x, map_div₀, map_pow, hp0]
    have hlt1 : w x < 1 := by
      rw [hwx]
      exact (div_lt_one (pow_pos (supFin_pos w hF0) _)).mpr hw
    have hlog := log_absNorm_le_neg_log_of_lt_one w hx0 hlt1
    rw [hwx, Real.log_div (NumberField.FinitePlace.pos_iff.mpr hres0).ne'
      (pow_pos (supFin_pos w hF0) _).ne', Real.log_pow] at hlog
    push_cast at hlog
    linarith
  have hsum_bad :
      ∑ w ∈ badPlaces F hF, Real.log (w.maximalIdeal.asIdeal.absNorm : ℝ) ≤
        (2 * d : ℝ) * (∑ w ∈ S, Real.log (supFin w F)) - ∑ w ∈ S, Real.log (w (resVal F)) := by
    calc
      ∑ w ∈ badPlaces F hF, Real.log (w.maximalIdeal.asIdeal.absNorm : ℝ)
        ≤ ∑ w ∈ badPlaces F hF, ((2 * d : ℝ) * Real.log (supFin w F) - Real.log (w (resVal F))) :=
          Finset.sum_le_sum hbad_le
      _ ≤ ∑ w ∈ S, ((2 * d : ℝ) * Real.log (supFin w F) - Real.log (w (resVal F))) :=
          Finset.sum_le_sum_of_subset_of_nonneg hbad_sub (fun w hw _ => hterm w hw)
      _ = (2 * d : ℝ) * (∑ w ∈ S, Real.log (supFin w F)) - ∑ w ∈ S, Real.log (w (resVal F)) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hpf := product_formula_log hres0 S hS_res
  have hht := logHeight_eq_sum_sup hF0 S hS_F
  have hinf_bound :
      ∑ v : NumberField.InfinitePlace K, (v.mult : ℝ) * Real.log (v (resVal F)) ≤
        (Module.finrank ℚ K : ℝ) * Real.log ((2 * d).factorial : ℝ) +
          (2 * d : ℝ) * ∑ v : NumberField.InfinitePlace K, (v.mult : ℝ) * Real.log (supInf v F) := by
    have hfact_pos : (0 : ℝ) < ((2 * d).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_pos (2 * d)
    calc
      ∑ v : NumberField.InfinitePlace K, (v.mult : ℝ) * Real.log (v (resVal F))
        ≤ ∑ v : NumberField.InfinitePlace K,
            (v.mult : ℝ) * (Real.log ((2 * d).factorial : ℝ) + (2 * d : ℝ) * Real.log (supInf v F)) := by
          refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          have hle := Real.log_le_log (v.pos_iff.mpr hres0) (inf_resVal_le F v)
          rw [Real.log_mul hfact_pos.ne' (pow_pos (supInf_pos v hF0) _).ne', Real.log_pow] at hle
          push_cast at hle
          exact hle
      _ = (∑ v : NumberField.InfinitePlace K, (v.mult : ℝ)) * Real.log ((2 * d).factorial : ℝ) +
            (2 * d : ℝ) * ∑ v : NumberField.InfinitePlace K, (v.mult : ℝ) * Real.log (supInf v F) := by
          have h1 : ∑ v : NumberField.InfinitePlace K,
              (v.mult : ℝ) * (Real.log ((2 * d).factorial : ℝ) + (2 * d : ℝ) * Real.log (supInf v F)) =
              (∑ v : NumberField.InfinitePlace K, (v.mult : ℝ) * Real.log ((2 * d).factorial : ℝ)) +
              (∑ v : NumberField.InfinitePlace K, (2 * d : ℝ) * ((v.mult : ℝ) * Real.log (supInf v F))) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun v _ => by ring
          rw [h1, ← Finset.sum_mul, ← Finset.mul_sum]
      _ = (Module.finrank ℚ K : ℝ) * Real.log ((2 * d).factorial : ℝ) +
            (2 * d : ℝ) * ∑ v : NumberField.InfinitePlace K, (v.mult : ℝ) * Real.log (supInf v F) := by
          have hsum_mult : (∑ v : NumberField.InfinitePlace K, (v.mult : ℝ)) =
              (Module.finrank ℚ K : ℝ) := by
            exact_mod_cast NumberField.InfinitePlace.sum_mult_eq (K := K)
          rw [hsum_mult]
  have hfin_pos : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  have hcomb :
      ∑ w ∈ badPlaces F hF, Real.log (w.maximalIdeal.asIdeal.absNorm : ℝ) ≤
        2 * (d : ℝ) * Height.logHeight F +
          (Module.finrank ℚ K : ℝ) * Real.log ((2 * d).factorial : ℝ) := by
    rw [hht]; linarith
  rw [div_le_iff₀ hfin_pos]
  calc
    ∑ w ∈ badPlaces F hF, Real.log (w.maximalIdeal.asIdeal.absNorm : ℝ)
      ≤ 2 * (d : ℝ) * Height.logHeight F +
          (Module.finrank ℚ K : ℝ) * Real.log ((2 * d).factorial : ℝ) := hcomb
    _ = (2 * (d : ℝ) * (Height.logHeight F / (Module.finrank ℚ K : ℝ)) +
          Real.log ((2 * d).factorial : ℝ)) * (Module.finrank ℚ K : ℝ) := by
        field_simp

lemma evalK_supFin_le (w : NumberField.FinitePlace K) (v : Fin 2 → K) :
    supFin w (evalK F v) ≤ supFin w F * supFin w v ^ d := by
  refine supFin_le w (evalK F v) fun i => ?_
  unfold evalK
  refine finitePlace_sum_le w Finset.univ _
    (mul_nonneg (supFin_nonneg w F) (pow_nonneg (supFin_nonneg w v) d)) fun j _ => ?_
  rw [map_mul, map_mul, map_pow, map_pow]
  have h1 : w (F (i, j)) ≤ supFin w F := le_supFin w F (i, j)
  have h2 : w (v 0) ^ j.val * w (v 1) ^ (d - j.val) ≤ supFin w v ^ d := by
    have hj : j.val + (d - j.val) = d := by omega
    conv_rhs => rw [← hj, pow_add]
    exact mul_le_mul (pow_le_pow_left₀ (w.1.nonneg _) (le_supFin w v 0) _)
      (pow_le_pow_left₀ (w.1.nonneg _) (le_supFin w v 1) _)
      (pow_nonneg (w.1.nonneg _) _) (pow_nonneg (supFin_nonneg w v) _)
  rw [mul_assoc]
  exact mul_le_mul h1 h2 (mul_nonneg (pow_nonneg (w.1.nonneg _) _) (pow_nonneg (w.1.nonneg _) _))
    (supFin_nonneg w F)

lemma good_place_eval_norm (hd : 2 ≤ d) (hF : goodK F) {w : NumberField.FinitePlace K}
    (hw : w ∉ badPlaces F hF) (v : Fin 2 → K) :
    supFin w (evalK F v) = supFin w F * supFin w v ^ d := by
  apply le_antisymm (evalK_supFin_le F w v)
  by_cases hv : v = 0
  · subst hv
    have hs : supFin w (0 : Fin 2 → K) = 0 := by
      apply le_antisymm (supFin_le w 0 fun _ => by simp) (supFin_nonneg w 0)
    rw [hs, zero_pow (by omega), mul_zero]
    exact supFin_nonneg w _
  have hres_eq : w (resVal F) = supFin w F ^ (2 * d) := notMem_badPlaces_eq F hF hw
  have hF_pos : 0 < supFin w F := supFin_pos w (goodK_ne_zero hF)
  have hv_pos : 0 < supFin w v := supFin_pos w hv
  let M := sylvMat F
  have hident : resVal F • vecK v d = M.adjugate *ᵥ (M *ᵥ vecK v d) := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    rfl
  have hadj : ∀ r c : Fin (d + d), w (M.adjugate r c) ≤ supFin w F ^ (2 * d - 1) := by
    intro r c
    rw [Matrix.adjugate_apply, Matrix.det_apply]
    refine finitePlace_sum_le w Finset.univ _ (pow_nonneg hF_pos.le _) fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul, map_mul]
    have hs : w ((Equiv.Perm.sign σ : ℤ) : K) ≤ 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h, map_neg_eq_map]
    have hprod : w (∏ i : Fin (d + d), (M.updateRow c (Pi.single r 1)) (σ i) i) ≤
        supFin w F ^ (2 * d - 1) := by
      rw [map_prod]
      have hcard : (Finset.univ.erase (σ.symm c)).card = 2 * d - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        omega
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (σ.symm c))]
      have hmid : w ((M.updateRow c (Pi.single r 1)) (σ (σ.symm c)) (σ.symm c)) ≤ 1 := by
        simp only [Equiv.apply_symm_apply, Matrix.updateRow_self, Pi.single_apply]
        split_ifs <;> simp
      have hrest :
          ∏ i ∈ Finset.univ.erase (σ.symm c), w ((M.updateRow c (Pi.single r 1)) (σ i) i) ≤
            supFin w F ^ (2 * d - 1) := by
        calc
          ∏ i ∈ Finset.univ.erase (σ.symm c), w ((M.updateRow c (Pi.single r 1)) (σ i) i)
            ≤ ∏ _i ∈ Finset.univ.erase (σ.symm c), supFin w F := by
              refine Finset.prod_le_prod₀ (fun i _ => w.1.nonneg _) fun i hi => ?_
              have hne : σ i ≠ c := fun he => (Finset.mem_erase.mp hi).1 (by rw [← he, Equiv.symm_apply_apply])
              rw [Matrix.updateRow_ne hne]
              change w (sylvMat F (σ i) i) ≤ supFin w F
              rcases sylvMat_val F (σ i) i with h0 | ⟨t, ht⟩
              · rw [h0, map_zero]; exact hF_pos.le
              · rw [ht]; exact le_supFin w F t
          _ = supFin w F ^ (2 * d - 1) := by rw [Finset.prod_const, hcard]
      calc
        w ((M.updateRow c (Pi.single r 1)) (σ (σ.symm c)) (σ.symm c)) *
            ∏ i ∈ Finset.univ.erase (σ.symm c), w ((M.updateRow c (Pi.single r 1)) (σ i) i)
          ≤ 1 * supFin w F ^ (2 * d - 1) :=
            mul_le_mul hmid hrest (Finset.prod_nonneg fun _ _ => w.1.nonneg _) zero_le_one
        _ = supFin w F ^ (2 * d - 1) := one_mul _
    calc
      w ((Equiv.Perm.sign σ : ℤ) : K) *
          w (∏ i : Fin (d + d), (M.updateRow c (Pi.single r 1)) (σ i) i)
        ≤ 1 * supFin w F ^ (2 * d - 1) := mul_le_mul hs hprod (w.1.nonneg _) zero_le_one
      _ = supFin w F ^ (2 * d - 1) := one_mul _
  have himg : ∀ c : Fin (d + d),
      w ((M *ᵥ vecK v d) c) ≤ supFin w (evalK F v) * supFin w v ^ (d - 1) := by
    intro c
    obtain ⟨p, hp⟩ := sylvMat_imageval F v c
    rw [hp, map_mul]
    have h1 : w (evalK F v p.1) ≤ supFin w (evalK F v) := le_supFin w (evalK F v) p.1
    have h2 : w (monK v (d - 1) p.2.val) ≤ supFin w v ^ (d - 1) := by
      unfold monK
      rw [map_mul, map_pow, map_pow]
      have hadd : p.2.val + (d - 1 - p.2.val) = d - 1 := by have := p.2.isLt; omega
      conv_rhs => rw [← hadd, pow_add]
      exact mul_le_mul (pow_le_pow_left₀ (w.1.nonneg _) (le_supFin w v 0) _)
        (pow_le_pow_left₀ (w.1.nonneg _) (le_supFin w v 1) _)
        (pow_nonneg (w.1.nonneg _) _) (pow_nonneg hv_pos.le _)
    exact mul_le_mul h1 h2 (w.1.nonneg _) (supFin_nonneg w _)
  have hcoord : ∀ r : Fin (d + d),
      w (resVal F) * w (vecK v d r) ≤
        supFin w F ^ (2 * d - 1) * (supFin w (evalK F v) * supFin w v ^ (d - 1)) := by
    intro r
    have hre := congrFun hident r
    simp only [Pi.smul_apply, smul_eq_mul] at hre
    rw [← map_mul, hre, Matrix.mulVec, dotProduct]
    refine finitePlace_sum_le w Finset.univ _
      (mul_nonneg (pow_nonneg hF_pos.le _) (mul_nonneg (supFin_nonneg w _) (pow_nonneg hv_pos.le _)))
      fun c _ => ?_
    rw [map_mul]
    exact mul_le_mul (hadj r c) (himg c) (w.1.nonneg _) (pow_nonneg hF_pos.le _)
  have h0 := hcoord ⟨d + d - 1, by omega⟩
  have h1 := hcoord ⟨0, by omega⟩
  have hv0 : vecK v d ⟨d + d - 1, by omega⟩ = v 0 ^ (2 * d - 1) := by
    simp [vecK, monK, two_mul]
  have hv1 : vecK v d ⟨0, by omega⟩ = v 1 ^ (2 * d - 1) := by
    simp [vecK, monK, two_mul]
  rw [hv0, map_pow] at h0
  rw [hv1, map_pow] at h1
  have hsup_pow : supFin w v ^ (2 * d - 1) = max (w (v 0) ^ (2 * d - 1)) (w (v 1) ^ (2 * d - 1)) := by
    have hpair : supFin w v = max (w (v 0)) (w (v 1)) := by
      apply le_antisymm
      · refine supFin_le w v fun i => ?_
        fin_cases i
        · exact le_max_left _ _
        · exact le_max_right _ _
      · exact max_le (le_supFin w v 0) (le_supFin w v 1)
    rw [hpair]
    have h0nn : 0 ≤ w (v 0) := w.1.nonneg (v 0)
    have h1nn : 0 ≤ w (v 1) := w.1.nonneg (v 1)
    rcases le_total (w (v 0)) (w (v 1)) with h | h
    · rw [max_eq_right h, max_eq_right (pow_le_pow_left₀ h0nn h _)]
    · rw [max_eq_left h, max_eq_left (pow_le_pow_left₀ h1nn h _)]
  have hmax : w (resVal F) * supFin w v ^ (2 * d - 1) ≤
      supFin w F ^ (2 * d - 1) * (supFin w (evalK F v) * supFin w v ^ (d - 1)) := by
    have hrnn : 0 ≤ w (resVal F) := w.1.nonneg (resVal F)
    rw [hsup_pow, mul_max_of_nonneg _ _ hrnn]
    exact max_le h0 h1
  rw [hres_eq] at hmax
  have hfac_pos : 0 < supFin w F ^ (2 * d - 1) * supFin w v ^ (d - 1) :=
    mul_pos (pow_pos hF_pos _) (pow_pos hv_pos _)
  have he1 : 2 * d = (2 * d - 1) + 1 := by omega
  have he2 : 2 * d - 1 = (d - 1) + d := by omega
  have hrew : supFin w F ^ (2 * d) * supFin w v ^ (2 * d - 1) =
      (supFin w F ^ (2 * d - 1) * supFin w v ^ (d - 1)) * (supFin w F * supFin w v ^ d) := by
    calc
      supFin w F ^ (2 * d) * supFin w v ^ (2 * d - 1)
        = (supFin w F ^ (2 * d - 1) * supFin w F) * (supFin w v ^ (d - 1) * supFin w v ^ d) := by
          conv_lhs => arg 1; rw [he1, pow_add, pow_one]
          conv_lhs => arg 2; rw [he2, pow_add]
      _ = (supFin w F ^ (2 * d - 1) * supFin w v ^ (d - 1)) * (supFin w F * supFin w v ^ d) := by ring
  have hrew2 : supFin w F ^ (2 * d - 1) * (supFin w (evalK F v) * supFin w v ^ (d - 1)) =
      (supFin w F ^ (2 * d - 1) * supFin w v ^ (d - 1)) * supFin w (evalK F v) := by
    ring
  rw [hrew, hrew2] at hmax
  exact le_of_mul_le_mul_left hmax hfac_pos

lemma good_place_reduction_good (hd : 2 ≤ d) (hF : goodK F) {w : NumberField.FinitePlace K}
    (hw : w ∉ badPlaces F hF) {c : K} (hc : w c = supFin w F) :
    let Ftilde : Co (valRing w) d := fun p =>
      ⟨c⁻¹ * F p, by
        change w (c⁻¹ * F p) ≤ 1
        rw [map_mul, map_inv₀, hc]
        have hpos : 0 < supFin w F := supFin_pos w (goodK_ne_zero hF)
        exact (inv_mul_le_iff₀ hpos).mpr (by simpa using le_supFin w F p)⟩
    let Fbar : Co (resField w) d := fun p => resMk w (Ftilde p)
    goodK Fbar := by
  intro Ftilde Fbar
  have hc0 : c ≠ 0 := by
    intro h0
    have hpos := supFin_pos w (goodK_ne_zero hF)
    rw [← hc, h0, map_zero] at hpos
    linarith
  let Mt : Matrix (Fin (d + d)) (Fin (d + d)) (valRing w) :=
    Matrix.of fun r k =>
      ⟨c⁻¹ * sylvMat F r k, by
        change w (c⁻¹ * sylvMat F r k) ≤ 1
        rw [map_mul, map_inv₀, hc]
        have hpos : 0 < supFin w F := supFin_pos w (goodK_ne_zero hF)
        refine (inv_mul_le_iff₀ hpos).mpr ?_
        rw [mul_one]
        rcases sylvMat_val F r k with h0 | ⟨t, ht⟩
        · rw [h0, map_zero]; exact hpos.le
        · rw [ht]; exact le_supFin w F t⟩
  have hMt_map : Mt.map (resMk w) = sylvMat Fbar := by
    ext r k
    simp only [Matrix.map_apply, Mt, Matrix.of_apply]
    induction r using Fin.addCases with
    | left j =>
      simp only [sylvMat, Matrix.transpose_apply, Polynomial.sylvester,
        Matrix.of_apply, Fin.addCases_left]
      by_cases hmem : k.val ∈ Set.Icc j.val (j.val + d)
      · simp only [hmem, ↓reduceIte]
        rw [Set.mem_Icc] at hmem
        rw [coeffPolK Fbar 1 (k.val - j.val) (by omega)]
        exact congrArg (resMk w) (Subtype.ext (by simp [Ftilde, coeffPolK F 1 (k.val - j.val) (by omega)]))
      · simp only [hmem, ↓reduceIte, mul_zero]
        exact map_zero (resMk w)
    | right j =>
      simp only [sylvMat, Matrix.transpose_apply, Polynomial.sylvester,
        Matrix.of_apply, Fin.addCases_right]
      by_cases hmem : k.val ∈ Set.Icc j.val (j.val + d)
      · simp only [hmem, ↓reduceIte]
        rw [Set.mem_Icc] at hmem
        rw [coeffPolK Fbar 0 (k.val - j.val) (by omega)]
        exact congrArg (resMk w) (Subtype.ext (by simp [Ftilde, coeffPolK F 0 (k.val - j.val) (by omega)]))
      · simp only [hmem, ↓reduceIte, mul_zero]
        exact map_zero (resMk w)
  have hMt_val : (Mt.det : K) = (c⁻¹) ^ (2 * d) * resVal F := by
    have hval_map : (valRing w).subtype.mapMatrix Mt = c⁻¹ • sylvMat F := by
      ext r k; rfl
    have hdet := RingHom.map_det (valRing w).subtype Mt
    rw [hval_map, Matrix.det_smul, Fintype.card_fin] at hdet
    simpa [resVal, two_mul] using hdet
  have hdet_bar : (sylvMat Fbar).det ≠ 0 := by
    rw [← hMt_map]
    change ((resMk w).mapMatrix Mt).det ≠ 0
    rw [← RingHom.map_det (resMk w) Mt, resMk_ne_zero_iff, hMt_val,
      map_mul, map_pow, map_inv₀, hc, notMem_badPlaces_eq F hF hw]
    have hpos : 0 < supFin w F := supFin_pos w (goodK_ne_zero hF)
    rw [← mul_pow, inv_mul_cancel₀ hpos.ne', one_pow]
  intro x y hxy
  by_contra hall
  push Not at hall
  let L := AlgebraicClosure (resField w)
  let emb := algebraMap (resField w) L
  let FL : Co L d := fun p => emb (Fbar p)
  have hout0 : ∀ i : Fin 2, evalK FL ![x, y] i = 0 := by
    intro i
    simpa [evalK, FL] using hall i
  have hmv : sylvMat FL *ᵥ vecK ![x, y] d = 0 := by
    funext r
    obtain ⟨p, hp⟩ := sylvMat_imageval FL ![x, y] r
    rw [hp, hout0 p.1, zero_mul]
    rfl
  have hmatL : sylvMat FL = (sylvMat Fbar).map emb := by
    ext r k
    simp only [Matrix.map_apply]
    induction r using Fin.addCases with
    | left j =>
      simp only [sylvMat, Matrix.transpose_apply, Polynomial.sylvester,
        Matrix.of_apply, Fin.addCases_left]
      by_cases hmem : k.val ∈ Set.Icc j.val (j.val + d)
      · simp only [hmem, ↓reduceIte]
        rw [Set.mem_Icc] at hmem
        rw [coeffPolK FL 1 (k.val - j.val) (by omega),
          coeffPolK Fbar 1 (k.val - j.val) (by omega)]
      · simp [hmem]
    | right j =>
      simp only [sylvMat, Matrix.transpose_apply, Polynomial.sylvester,
        Matrix.of_apply, Fin.addCases_right]
      by_cases hmem : k.val ∈ Set.Icc j.val (j.val + d)
      · simp only [hmem, ↓reduceIte]
        rw [Set.mem_Icc] at hmem
        rw [coeffPolK FL 0 (k.val - j.val) (by omega),
          coeffPolK Fbar 0 (k.val - j.val) (by omega)]
      · simp [hmem]
  have hdetL : (sylvMat FL).det ≠ 0 := by
    rw [hmatL]
    change (emb.mapMatrix (sylvMat Fbar)).det ≠ 0
    rw [← RingHom.map_det emb (sylvMat Fbar)]
    exact (map_ne_zero emb).mpr hdet_bar
  have hvec0 : vecK ![x, y] d = 0 := by
    have h1 := congrArg ((sylvMat FL).adjugate *ᵥ ·) hmv
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
      Matrix.one_mulVec, Matrix.mulVec_zero] at h1
    funext r
    have hr := congrFun h1 r
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hr
    exact (mul_eq_zero.mp hr).resolve_left hdetL
  rcases hxy with hx0 | hy0
  · have := congrFun hvec0 ⟨d + d - 1, by omega⟩
    simp only [vecK, monK, Matrix.cons_val_zero,
      Matrix.cons_val_one, Nat.sub_self, pow_zero, mul_one, Pi.zero_apply] at this
    exact pow_ne_zero _ hx0 this
  · have := congrFun hvec0 ⟨0, by omega⟩
    simp only [vecK, monK, Matrix.cons_val_zero,
      Matrix.cons_val_one, pow_zero, one_mul, Nat.sub_zero, Pi.zero_apply] at this
    exact pow_ne_zero _ hy0 this

end BadPlaces
end Places

end Ms19SmallPointsProof
