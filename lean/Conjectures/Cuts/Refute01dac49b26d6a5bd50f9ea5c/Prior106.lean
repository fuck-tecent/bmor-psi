import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.RingTheory.MvPolynomial.Ideal
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior004
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior016
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior029
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior040
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior001
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior030
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior099
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior104
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior105

-- Adaptation of OpenAI math commit 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.

-- OpenAI math · OAI.NumberTheory.Transcendence.Arith.AlgHeight.Operations
section
section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open Real Emb
variable {K ι κ : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]

@[simp] lemma projectiveHeight_zero : projectiveHeight (0 : ι → K) = 0 := by
  rw [← mean_logs (x := (0 : ι → K)) Set.finite_range_const]
  simp only [logs_zero]
  exact map_zero (mean K)

@[simp] lemma affineHeight_zero : affineHeight (0 : ι → K) = 0 := by
  rw [← mean_logsAff (x := (0 : ι → K)) Set.finite_range_const]
  simp only [logsAff_zero]
  exact map_zero (mean K)

@[simp] lemma height_zero : height (0 : K) = 0 := affineHeight_zero

section Reindex

variable {x : ι → K} {y : κ → K}

lemma projectiveHeight_mono (hy : (Set.range y).Finite) (h : Set.range x ⊆ Set.range y) :
    projectiveHeight x ≤ projectiveHeight y := by
  by_cases h0 : x = 0
  · rw [h0, projectiveHeight_zero]
    exact projectiveHeight_nonneg _
  · rw [← mean_logs hy]
    refine projectiveHeight_le (hy.subset h) h0 (light_logs hy) fun v i ↦ ?_
    obtain ⟨j, e⟩ := h (Set.mem_range_self i)
    rw [← e]
    exact v.abv_le_exp_logs hy j

lemma projectiveHeight_congr (h : Set.range x = Set.range y) :
    projectiveHeight x = projectiveHeight y := by
  by_cases hx : (Set.range x).Finite
  · exact le_antisymm (projectiveHeight_mono (h ▸ hx) h.le) (projectiveHeight_mono hx h.ge)
  · rw [projectiveHeight_junk (fun hx' ↦ hx hx'.1),
      projectiveHeight_junk (fun hy ↦ hx (h.symm ▸ hy.1))]

lemma affineHeight_mono (hy : (Set.range y).Finite) (h : Set.range x ⊆ Set.range y) :
    affineHeight x ≤ affineHeight y := by
  apply projectiveHeight_mono (finiteRange_option hy 1)
  rw [Option.range_elim, Option.range_elim]
  exact Set.insert_subset_insert h

lemma affineHeight_congr (h : Set.range x = Set.range y) :
    affineHeight x = affineHeight y := by
  apply projectiveHeight_congr
  rw [Option.range_elim, Option.range_elim, h]

lemma affineHeight_comp_le (hx : (Set.range x).Finite) (f : κ → ι) :
    affineHeight (fun i ↦ x (f i)) ≤ affineHeight x :=
  affineHeight_mono hx (Set.range_comp_subset_range _ _)

lemma affineHeight_comp_surjective (x : ι → K) {f : κ → ι} (hf : Function.Surjective f) :
    affineHeight (fun i ↦ x (f i)) = affineHeight x := by
  apply affineHeight_congr
  rw [← Function.comp_def, Set.range_comp, hf.range_eq, Set.image_univ]

lemma affineHeight_const [Nonempty ι] (a : K) :
    affineHeight (fun _ : ι ↦ a) = height a := by
  unfold height
  exact affineHeight_congr (by simp)

lemma affineHeight_const_le (a : K) : affineHeight (fun _ : ι ↦ a) ≤ height a :=
  affineHeight_comp_le Set.finite_range_const (fun _ ↦ ())

lemma height_le_affineHeight (hx : (Set.range x).Finite) (i : ι) :
    height (x i) ≤ affineHeight x :=
  affineHeight_comp_le hx (fun _ ↦ i)

lemma projectiveHeight_le_affineHeight (x : ι → K) :
    projectiveHeight x ≤ affineHeight x := by
  by_cases hx : (Set.range x).Finite
  · exact projectiveHeight_mono (finiteRange_option hx 1)
      (by rw [Option.range_elim]; exact Set.subset_insert _ _)
  · rw [projectiveHeight_junk (fun h ↦ hx h.1)]
    exact affineHeight_nonneg _

lemma affineHeight_of_one (h : 1 ∈ Set.range x) :
    affineHeight x = projectiveHeight x := by
  apply projectiveHeight_congr
  rw [Option.range_elim, Set.insert_eq_of_mem h]

lemma projectiveHeight_const (a : K) : projectiveHeight (fun _ : ι ↦ a) = 0 := by
  cases isEmpty_or_nonempty ι with
  | inl _ =>
    rw [show (fun _ : ι ↦ a) = 0 from Subsingleton.elim _ _, projectiveHeight_zero]
  | inr _ =>
    rw [← mean_logs Set.finite_range_const]
    simp_rw [logs_const]
    exact product_formula a

@[simp] lemma height_one : height (1 : K) = 0 :=
  (affineHeight_of_one ⟨(), rfl⟩).trans (projectiveHeight_const 1)

@[simp] lemma affineHeight_one : affineHeight (1 : ι → K) = 0 :=
  le_antisymm ((affineHeight_const_le 1).trans_eq height_one) (affineHeight_nonneg _)

end Reindex

section Scaling

variable {x : ι → K}

lemma projectiveHeight_mul_le (hx : (Set.range x).Finite) (a : K) :
    projectiveHeight (fun i ↦ a * x i) ≤ projectiveHeight x := by
  by_cases h : (fun i ↦ a * x i) = 0
  · rw [h, projectiveHeight_zero]
    exact projectiveHeight_nonneg x
  have hb := projectiveHeight_le (finiteRange_map hx (a * ·)) h
    ((light_log a).add (light_logs hx))
    (fun v i ↦ v.abv_mul_le (le_exp_log _) (v.abv_le_exp_logs hx i))
  rwa [mean_add, product_formula, zero_add, mean_logs hx] at hb

lemma projectiveHeight_mul (hx : (Set.range x).Finite) {a : K} (ha : a ≠ 0) :
    projectiveHeight (fun i ↦ a * x i) = projectiveHeight x := by
  refine le_antisymm (projectiveHeight_mul_le hx a) ?_
  simpa only [inv_mul_cancel_left₀ ha] using projectiveHeight_mul_le
    (finiteRange_map hx (a * ·)) a⁻¹

lemma affineHeight_ratios (hx : (Set.range x).Finite) {i : ι} (h : x i ≠ 0) :
    affineHeight (fun j ↦ x j / x i) = projectiveHeight x := by
  rw [affineHeight_of_one ⟨i, div_self h⟩]
  simp_rw [div_eq_inv_mul]
  exact projectiveHeight_mul hx (inv_ne_zero h)

end Scaling

section Powers

@[simp] lemma height_inv (a : K) : height a⁻¹ = height a := by
  let x : Unit → K := fun _ ↦ a
  let b := jointRep x ()
  have := numberField_jointField (Set.finite_range x)
  rw [show a = algebraMap (jointField x) K b from rfl, ← map_inv₀,
    height_map, height_map, height_eq, height_eq, Height.logHeight₁_inv]

lemma height_pow (a : K) (n : ℕ) : height (a ^ n) = n * height a := by
  let x : Unit → K := fun _ ↦ a
  let b := jointRep x ()
  have := numberField_jointField (Set.finite_range x)
  rw [show a = algebraMap (jointField x) K b from rfl, ← map_pow,
    height_map, height_map, height_eq, height_eq, Height.logHeight₁_pow, mul_div_assoc]

lemma height_eq_zero_of_pow_eq_one {a : K} {n : ℕ} (hn : n ≠ 0) (ha : a ^ n = 1) :
    height a = 0 := by
  have h := height_pow a n
  rw [ha, height_one] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (by exact_mod_cast hn)

end Powers

namespace Emb

structure Budget (f : Emb K → ℝ) (a : ℝ) : Prop where
  light : Emb.light f
  nonneg (v) : 0 ≤ f v
  cost : mean K f ≤ a

namespace Budget

variable {f g : Emb K → ℝ} {a b : ℝ}

lemma mono (hf : Budget f a) (h : a ≤ b) : Budget f b :=
  ⟨hf.light, hf.nonneg, hf.cost.trans h⟩

lemma add (hf : Budget f a) (hg : Budget g b) :
    Budget (fun v ↦ f v + g v) (a + b) :=
  ⟨hf.light.add hg.light, fun v ↦ add_nonneg (hf.nonneg v) (hg.nonneg v),
    (mean_add f g).trans_le (add_le_add hf.cost hg.cost)⟩

lemma mul (hf : Budget f a) (hb : 0 ≤ b) :
    Budget (fun v ↦ b * f v) (b * a) :=
  ⟨hf.light.const_mul b, fun v ↦ mul_nonneg hb (hf.nonneg v),
    (mean_const_mul b f).trans_le (mul_le_mul_of_nonneg_left hf.cost hb)⟩

lemma sum {s : Finset ι} {f : ι → Emb K → ℝ} {a : ι → ℝ} (hf : ∀ i ∈ s, Budget (f i) (a i)) :
    Budget (fun v ↦ ∑ i ∈ s, f i v) (∑ i ∈ s, a i) :=
  ⟨light_sum (fun i hi ↦ (hf i hi).light), fun v ↦ Finset.sum_nonneg
    (fun i hi ↦ (hf i hi).nonneg v),
    (mean_sum s f).trans_le (Finset.sum_le_sum fun i hi ↦ (hf i hi).cost)⟩

lemma aff (hf : Budget f a) {x : ι → K}
    (h : ∀ (v : Emb K) i, v.abv (x i) ≤ exp (f v)) :
    affineHeight x ≤ a :=
  (affineHeight_le' hf.light hf.nonneg h).trans hf.cost

end Budget

lemma budget_arch {a : ℝ} (ha : 0 ≤ a) : Budget (fun v : Emb K ↦ v.arch a) a :=
  ⟨light_arch _, fun v ↦ v.arch_nonneg ha, (mean_arch _).le⟩

lemma budget_logsAff {x : ι → K} (hx : (Set.range x).Finite) :
    Budget (fun v ↦ v.logsAff x) (affineHeight x) :=
  ⟨light_logsAff hx, fun v ↦ v.logsAff_nonneg hx, (mean_logsAff hx).le⟩

end Emb

section Arithmetic

variable {x y : ι → K}

lemma affineHeight_sumElim_le {y : κ → K} (hx : (Set.range x).Finite) (hy : (Set.range y).Finite) :
    affineHeight (Sum.elim x y) ≤ affineHeight x + affineHeight y := by
  refine ((budget_logsAff hx).add (budget_logsAff hy)).aff ?_
  rintro v (i | i)
  · exact (v.abv_le_exp_logsAff hx i).trans (exp_le_exp.mpr (le_add_of_nonneg_right
      (v.logsAff_nonneg hy)))
  · exact (v.abv_le_exp_logsAff hy i).trans (exp_le_exp.mpr (le_add_of_nonneg_left
      (v.logsAff_nonneg hx)))

lemma affineHeight_mul_le (hx : (Set.range x).Finite) (hy : (Set.range y).Finite) :
    affineHeight (fun i ↦ x i * y i) ≤ affineHeight x + affineHeight y :=
  ((budget_logsAff hx).add (budget_logsAff hy)).aff fun v i ↦
    v.abv_mul_le (v.abv_le_exp_logsAff hx i) (v.abv_le_exp_logsAff hy i)

lemma affineHeight_add_le (hx : (Set.range x).Finite) (hy : (Set.range y).Finite) :
    affineHeight (fun i ↦ x i + y i) ≤ log 2 + (affineHeight x + affineHeight y) :=
  ((budget_arch (log_nonneg (by norm_num : (1 : ℝ) ≤ 2))).add
    ((budget_logsAff hx).add (budget_logsAff hy))).aff fun v i ↦
    v.abv_add_le ((v.abv_le_exp_logsAff hx i).trans (exp_le_exp.mpr (le_add_of_nonneg_right
      (v.logsAff_nonneg hy))))
      ((v.abv_le_exp_logsAff hy i).trans (exp_le_exp.mpr (le_add_of_nonneg_left
        (v.logsAff_nonneg hx))))

lemma affineHeight_neg (hx : (Set.range x).Finite) :
    affineHeight (fun i ↦ -x i) = affineHeight x := by
  have h {z : ι → K} (hz : (Set.range z).Finite) :
      affineHeight (fun i ↦ -z i) ≤ affineHeight z := by
    refine (budget_logsAff hz).aff fun v i ↦ ?_
    rw [v.abv.map_neg]
    exact v.abv_le_exp_logsAff hz i
  exact le_antisymm (h hx) (by simpa using h (finiteRange_map hx (- ·)))

lemma affineHeight_sub_le (hx : (Set.range x).Finite) (hy : (Set.range y).Finite) :
    affineHeight (fun i ↦ x i - y i) ≤ log 2 + (affineHeight x + affineHeight y) := by
  simp_rw [sub_eq_add_neg]
  rw [← affineHeight_neg hy]
  exact affineHeight_add_le hx (finiteRange_map hy _)

lemma height_mul_le (a b : K) : height (a * b) ≤ height a + height b :=
  affineHeight_mul_le Set.finite_range_const Set.finite_range_const

lemma height_div_le (a b : K) : height (a / b) ≤ height a + height b := by
  rw [div_eq_mul_inv, ← height_inv b]
  exact height_mul_le a _

lemma height_add_le (a b : K) :
    height (a + b) ≤ log 2 + (height a + height b) :=
  affineHeight_add_le Set.finite_range_const Set.finite_range_const

@[simp] lemma height_neg (a : K) : height (-a) = height a :=
  affineHeight_neg Set.finite_range_const

lemma height_sub_le (a b : K) :
    height (a - b) ≤ log 2 + (height a + height b) :=
  affineHeight_sub_le Set.finite_range_const Set.finite_range_const

lemma affineHeight_pow_le (hx : (Set.range x).Finite) (n : ℕ) :
    affineHeight (fun i ↦ x i ^ n) ≤ n * affineHeight x :=
  ((budget_logsAff hx).mul (Nat.cast_nonneg n)).aff fun v i ↦
    v.abv_pow_le (v.abv_le_exp_logsAff hx i) _

lemma affineHeight_prod_le {s : Finset κ} {x : κ → ι → K}
    (hx : ∀ j ∈ s, (Set.range (x j)).Finite) :
    affineHeight (fun i ↦ ∏ j ∈ s, x j i) ≤ ∑ j ∈ s, affineHeight (x j) :=
  (Budget.sum (fun j hj ↦ budget_logsAff (hx j hj))).aff fun v i ↦
    v.abv_prod_le fun j hj ↦ v.abv_le_exp_logsAff (hx j hj) i

lemma affineHeight_sum_le {s : Finset κ} {x : κ → ι → K}
    (hx : ∀ j ∈ s, (Set.range (x j)).Finite) :
    affineHeight (fun i ↦ ∑ j ∈ s, x j i) ≤ log s.card + ∑ j ∈ s, affineHeight (x j) :=
  ((budget_arch (log_natCast_nonneg s.card)).add
    (Budget.sum (fun j hj ↦ budget_logsAff (hx j hj)))).aff fun v i ↦
    v.abv_sum_le fun j hj ↦
      (v.abv_le_exp_logsAff (hx j hj) i).trans (exp_le_exp.mpr (Finset.single_le_sum
        (f := fun k ↦ v.logsAff (x k)) (fun k hk ↦ v.logsAff_nonneg (hx k hk)) hj))

lemma height_prod_le (s : Finset ι) (x : ι → K) :
    height (∏ i ∈ s, x i) ≤ ∑ i ∈ s, height (x i) :=
  affineHeight_prod_le (fun _ _ ↦ Set.finite_range_const)

lemma height_sum_le (s : Finset ι) (x : ι → K) :
    height (∑ i ∈ s, x i) ≤ log s.card + ∑ i ∈ s, height (x i) :=
  affineHeight_sum_le (fun _ _ ↦ Set.finite_range_const)

lemma affineHeight_sum_le_joint {x : ι → κ → K}
    (hx : (Set.range (Function.uncurry x)).Finite) (s : Finset κ) :
    affineHeight (fun i ↦ ∑ j ∈ s, x i j) ≤ log s.card + affineHeight (Function.uncurry x) :=
  ((budget_arch (log_natCast_nonneg s.card)).add (budget_logsAff hx)).aff fun v i ↦
    v.abv_sum_le (fun j _ ↦ v.abv_le_exp_logsAff hx (i, j))

lemma height_sum_le_joint (hx : (Set.range x).Finite) (s : Finset ι) :
    height (∑ i ∈ s, x i) ≤ log s.card + affineHeight x :=
  ((budget_arch (log_natCast_nonneg s.card)).add (budget_logsAff hx)).aff fun v _ ↦
    v.abv_sum_le (fun i _ ↦ v.abv_le_exp_logsAff hx i)

lemma affineHeight_le_sum_of_cover {J : κ → Type*} {y : ∀ j, J j → K}
    {s : Finset κ} (hy : ∀ j ∈ s, (Set.range (y j)).Finite)
    (h : ∀ i, ∃ j ∈ s, x i ∈ Set.range (y j)) :
    affineHeight x ≤ ∑ j ∈ s, affineHeight (y j) := by
  refine (Budget.sum (fun j hj ↦ budget_logsAff (hy j hj))).aff fun v i ↦ ?_
  obtain ⟨j, hj, k, hk⟩ := h i
  rw [← hk]
  exact (v.abv_le_exp_logsAff (hy j hj) k).trans (exp_le_exp.mpr (Finset.single_le_sum
    (f := fun l ↦ v.logsAff (y l)) (fun l hl ↦ v.logsAff_nonneg (hy l hl)) hj))

lemma affineHeight_sigma_le [Fintype κ] {J : κ → Type*} {x : (Σ j, J j) → K}
    (hx : (Set.range x).Finite) :
    affineHeight x ≤ ∑ j, affineHeight (fun i ↦ x ⟨j, i⟩) :=
  affineHeight_le_sum_of_cover (fun j _ ↦ finiteRange_comp hx (Sigma.mk j))
    (fun i ↦ ⟨_, Finset.mem_univ _, i.2, rfl⟩)

lemma affineHeight_le_sum [Fintype ι] (x : ι → K) :
    affineHeight x ≤ ∑ i, height (x i) :=
  affineHeight_le_sum_of_cover (fun _ _ ↦ Set.finite_range_const)
    (fun i ↦ ⟨i, Finset.mem_univ _, (), rfl⟩)

end Arithmetic

section

variable (v : Emb K)

lemma Emb.le_abv {a : K} (ha : a ≠ 0) :
    exp (-((minpoly ℚ a).natDegree * height a)) ≤ v.abv a := by
  rw [exp_neg, inv_le_comm₀ (exp_pos _) (v.abv.pos ha), ← map_inv₀, ← height_inv a]
  refine (v.abv_le _).trans (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) (height_nonneg _)))
  rw [← jointDegree_const (ι := Unit), ← jointDegree_const (ι := Unit)]
  exact jointDegree_mono Set.finite_range_const fun i ↦ inv_mem (mem_jointField _ i)

lemma Emb.abs_log_abv_le (a : K) :
    |log (v.abv a)| ≤ (minpoly ℚ a).natDegree * height a := by
  by_cases h : a = 0
  · simp [h]
  · rw [abs_le, le_log_iff_exp_le (v.abv.pos h), log_le_iff_le_exp (v.abv.pos h)]
    exact ⟨v.le_abv h, v.abv_le a⟩

lemma Emb.le_abv_affineHeight {x : ι → K} (hx : (Set.range x).Finite) {i : ι} (hi : x i ≠ 0) :
    exp (-(jointDegree x * affineHeight x)) ≤ v.abv (x i) :=
  (exp_le_exp.mpr (neg_le_neg (mul_le_mul (Nat.cast_le.mpr
    (minpoly_degree_le_jointDegree hx i)) (height_le_affineHeight hx i)
      (height_nonneg _) (Nat.cast_nonneg _)))).trans (v.le_abv hi)

lemma le_norm_map (f : K →+* ℂ) {a : K} (ha : a ≠ 0) :
    exp (-((minpoly ℚ a).natDegree * height a)) ≤ ‖f a‖ :=
  Emb.le_abv ⟨none, f⟩ ha

lemma abs_log_norm_map_le (f : K →+* ℂ) (a : K) :
    |log ‖f a‖| ≤ (minpoly ℚ a).natDegree * height a :=
  Emb.abs_log_abv_le ⟨none, f⟩ a

end

lemma affineHeight_le_of_integral {x : ι → K} {a : ℝ} (ha : 0 ≤ a)
    (hint : ∀ i, IsIntegral ℤ (x i))
    (h : ∀ (σ : K →+* ℂ) (i), ‖σ (x i)‖ ≤ exp a) :
    affineHeight x ≤ a := by
  refine (budget_arch ha).aff ?_
  rintro ⟨_ | p, σ⟩ i
  · rw [arch, ite_eq_left rfl]
    exact h σ i
  · have ne : (Emb.mk (some p) σ).base ≠ none := Option.some_ne_none _
    rw [arch, ite_eq_right ne, exp_zero]
    exact (Emb.isIntegral_iff _).mp (hint i) _ ne

lemma affineHeight_le_of_denom {x : ι → K} (hx : (Set.range x).Finite) {a : ℝ} (ha : 0 ≤ a)
    {d : K} (hd : d ≠ 0) (hdint : IsIntegral ℤ d)
    (hdarch : ∀ σ : K →+* ℂ, ‖σ d‖ ≤ exp a)
    (hint : ∀ i, IsIntegral ℤ (d * x i))
    (h : ∀ (σ : K →+* ℂ) i, ‖σ (d * x i)‖ ≤ exp a) :
    affineHeight x ≤ a := by
  rw [affineHeight, ← projectiveHeight_mul (finiteRange_option hx 1) hd]
  refine (projectiveHeight_le_affineHeight _).trans (affineHeight_le_of_integral ha ?_ ?_)
  · rintro (_|i)
    · simpa using hdint
    · exact hint i
  · rintro σ (_|i)
    · simpa using hdarch σ
    · exact h σ i

end OAI.NumberTheory.Transcendence.Arith
end
end
end

-- OpenAI math · OAI.NumberTheory.Transcendence.Arith.AlgHeight.Roots
section
section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open Real Polynomial

section Normed

variable {K : Type*} [NormedField K] {P : K[X]} {x : K}

lemma norm_root_le (hp : P ≠ 0) (hx : P.IsRoot x) {a : ℝ}
    (h : ∀ i, ‖P.coeff i‖ ≤ a * ‖P.leadingCoeff‖) :
    ‖x‖ ≤ 2 * a := by
  have hl : 0 < ‖P.leadingCoeff‖ := norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr hp)
  have ha : 1 ≤ a := (mul_le_mul_iff_left₀ hl).mp (by
    rw [one_mul]; exact h P.natDegree)
  have hc : ‖x‖ < (P.cauchyBound : ℝ) := hx.norm_lt_cauchyBound hp
  refine hc.le.trans ?_
  rw [cauchyBound, NNReal.coe_add, NNReal.coe_div, NNReal.coe_one, two_mul]
  refine add_le_add ((div_le_iff₀ hl).mpr ?_) ha
  have hnn := mul_nonneg (zero_le_one.trans ha) hl.le
  exact (NNReal.coe_le_coe (r₂ := ⟨_, hnn⟩)).mpr
    (Finset.sup_le (fun i _ ↦ h i))

private lemma log_norm_root_le (hp : P ≠ 0) (hx : P.IsRoot x) (hx0 : x ≠ 0) {a : ℝ}
    (h : ∀ i, P.coeff i ≠ 0 → |log ‖P.coeff i‖| ≤ a) :
    log ‖x‖ ≤ 2 * a + log 2 := by
  rw [log_le_iff_le_exp (norm_pos_iff.mpr hx0), add_comm, exp_add, exp_log (by norm_num)]
  refine norm_root_le hp hx fun i ↦ ?_
  have hl := leadingCoeff_ne_zero.mpr hp
  rw [← exp_log (norm_pos_iff.mpr hl), ← exp_add]
  by_cases hi : P.coeff i = 0
  · simp [hi, (exp_pos _).le]
  · rw [← log_le_iff_le_exp (norm_pos_iff.mpr hi)]
    refine (abs_le.mp (h i hi)).2.trans ?_
    have h' : -a ≤ log ‖P.leadingCoeff‖ := (abs_le.mp (h _ hl)).1
    linarith

lemma abs_log_norm_root_le (hp : P ≠ 0) (hx : P.IsRoot x) (hx0 : x ≠ 0) {a : ℝ}
    (h : ∀ i, P.coeff i ≠ 0 → |log ‖P.coeff i‖| ≤ a) :
    |log ‖x‖| ≤ 2 * a + log 2 := by
  refine abs_le.mpr ⟨?_, log_norm_root_le hp hx hx0 h⟩
  rw [neg_le, ← log_inv, ← norm_inv]
  refine log_norm_root_le (mt reverse_eq_zero.mp hp) ?_ (inv_ne_zero hx0) ?_
  · let := invertibleOfNonzero hx0
    rw [← invOf_eq_inv]
    exact (eval₂_reverse_eq_zero_iff (RingHom.id K) x P).mpr hx
  · simp_rw [coeff_reverse]
    exact fun i ↦ h _

end Normed

variable {K ι : Type*} [Field K] {P : K[X]}

lemma abv_root_le (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v)
    (hp : P ≠ 0) {x : K} (hx : P.IsRoot x) {a : ℝ}
    (h : ∀ i, v (P.coeff i) ≤ a * v P.leadingCoeff) :
    v x ≤ a := by
  have hl := v.pos (leadingCoeff_ne_zero.mpr hp)
  have ha : 1 ≤ a := (mul_le_mul_iff_left₀ hl).mp (by
    rw [one_mul]; exact h P.natDegree)
  by_contra! hxgt
  have hxone := ha.trans hxgt.le
  have hxpos := zero_lt_one.trans_le hxone
  have he : v (P.eval x) = v (P.leadingCoeff * x ^ P.natDegree) := by
    rw [eval_eq_sum_range]
    refine hv.apply_sum_eq_of_lt _ v.map_neg
      (k := P.natDegree) (by simp) ?_
    intro i hi hne
    simp only [map_mul, map_pow]
    calc
      _ < (v x * v P.leadingCoeff) * v x ^ i :=
        (mul_lt_mul_iff_left₀ (pow_pos hxpos _)).mpr
          ((h i).trans_lt ((mul_lt_mul_iff_left₀ hl).mpr hxgt))
      _ = v P.leadingCoeff * v x ^ (i + 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hxone (by rw [Finset.mem_range] at hi; omega)) hl.le
  rw [show P.eval x = 0 from hx, map_zero, map_mul, map_pow] at he
  exact (mul_pos hl (pow_pos hxpos _)).ne he

lemma Emb.abv_root_le (v : Emb K) (hp : P ≠ 0) {x : K} (hx : P.IsRoot x)
    {a : ℝ} (h : ∀ i, v.abv (P.coeff i) ≤ exp a * v.abv P.leadingCoeff) :
    v.abv x ≤ exp (v.arch (log 2) + a) := by
  unfold Emb.arch
  split
  · rw [exp_add, exp_log (by norm_num), ← v.norm_hom]
    refine norm_root_le (P := P.map v.hom) (by simpa using hp) (hx.map v.hom) (fun i ↦ ?_)
    rw [coeff_map, leadingCoeff_map]
    exact h i
  · rename_i hv
    rw [zero_add]
    exact Arith.abv_root_le _ (v.isNonarchimedean hv) hp hx h

variable [CharZero K]

section Height
open Emb
variable [Algebra.IsAlgebraic ℚ K]

lemma affineHeight_roots_le (hp : P ≠ 0) {x : ι → K} (hx : ∀ i, P.IsRoot (x i)) :
    affineHeight x ≤ log 2 + projectiveHeight P.coeff := by
  have hl := leadingCoeff_ne_zero.mpr hp
  have h := finiteRange_map P.finite_range_coeff (· / P.leadingCoeff)
  rw [← affineHeight_ratios P.finite_range_coeff (i := P.natDegree) hl]
  refine ((budget_arch (log_nonneg (by norm_num : (1 : ℝ) ≤ 2))).add (budget_logsAff h)).aff
    (fun v i ↦ v.abv_root_le hp (hx i) (fun j ↦ ?_))
  rw [← div_le_iff₀ (v.abv.pos hl), ← map_div₀]
  exact v.abv_le_exp_logsAff h j

lemma height_root_le (hp : P ≠ 0) {x : K} (hx : P.IsRoot x) :
    height x ≤ log 2 + projectiveHeight P.coeff :=
  affineHeight_roots_le hp (fun _ ↦ hx)

end Height

open IntermediateField

private lemma via_field (E F : Type*) [Field E] [Field F] [CharZero E] [CharZero F]
    [Algebra E F] : Module.finrank ℚ E * Module.finrank E F = Module.finrank ℚ F :=
  Module.finrank_mul_finrank ℚ E F

lemma exists_numberField_root (E : IntermediateField ℚ K) [NumberField E]
    (h : ∀ i, P.coeff i ∈ E) (hp : P ≠ 0) {x : K} (hx : P.IsRoot x) :
    ∃ F : IntermediateField ℚ K, NumberField F ∧ E ≤ F ∧ x ∈ F ∧
      Module.finrank ℚ F ≤ Module.finrank ℚ E * P.natDegree := by
  obtain ⟨Q, rfl⟩ : ∃ Q : Polynomial E, Q.map (algebraMap E K) = P :=
    (Polynomial.mem_lifts _).mp ((Polynomial.lifts_iff_coeff_lifts _).mpr
      fun i ↦ ⟨⟨_, h i⟩, rfl⟩)
  have hQ : Q ≠ 0 := by simpa using hp
  have hx' : aeval x Q = 0 := by rw [aeval_def, ← eval_map]; exact hx
  have hxalg : IsAlgebraic E x := ⟨Q, hQ, hx'⟩
  let F := E⟮x⟯
  have : FiniteDimensional E F := adjoin.finiteDimensional hxalg.isIntegral
  have : NumberField F := NumberField.of_module_finite E F
  refine ⟨F.restrictScalars ℚ, this,
    fun y hy ↦ F.algebraMap_mem (⟨y, hy⟩ : E), mem_adjoin_simple_self E x, ?_⟩
  change Module.finrank ℚ F ≤ _
  refine (via_field E F).ge.trans ?_
  rw [natDegree_map,
    show Module.finrank E F = _ from adjoin.finrank hxalg.isIntegral]
  exact Nat.mul_le_mul_left _ (natDegree_le_of_dvd (minpoly.dvd _ _ hx') hQ)

lemma root_bounds (hp : P ≠ 0) (h : ∀ i, IsAlgebraic ℚ (P.coeff i))
    {x : K} (hx : P.IsRoot x) :
    IsAlgebraic ℚ x ∧
      (minpoly ℚ x).natDegree ≤ jointDegree P.coeff * P.natDegree ∧
      height x ≤ log 2 + projectiveHeight P.coeff := by
  have hE := jointDegree_pos_iff.mp ((jointDegree_pos_iff_of_finite P.finite_range_coeff).mpr h)
  obtain ⟨F, _, hF, hxF, hd⟩ := exists_numberField_root _ (mem_jointField P.coeff) hp hx
  let y : F := ⟨x, hxF⟩
  have hy := (Algebra.IsAlgebraic.isAlgebraic y).algHom F.val
  refine ⟨hy, ?_, ?_⟩
  · rw [← jointDegree_const_of_isAlgebraic (ι := Unit) (show IsAlgebraic ℚ x from hy)]
    exact (jointDegree_le_of_mem F (fun _ ↦ hxF)).trans hd
  · obtain ⟨Q, hQ⟩ : ∃ Q : Polynomial F, Q.map (algebraMap F K) = P :=
      (Polynomial.mem_lifts _).mp ((Polynomial.lifts_iff_coeff_lifts _).mpr
        fun i ↦ ⟨⟨_, hF (mem_jointField P.coeff i)⟩, rfl⟩)
    have he : Q.IsRoot y := by
      unfold Polynomial.IsRoot
      apply (algebraMap F K).injective
      rw [map_zero, ← eval_map_apply, hQ]
      exact hx
    have hc : P.coeff = fun i ↦ algebraMap F K (Q.coeff i) := by
      rw [← hQ]
      exact funext fun _ ↦ coeff_map ..
    have hQne : Q ≠ 0 := by
      rw [← hQ] at hp
      simpa using hp
    rw [show x = algebraMap F K y from rfl, height_map, hc, projectiveHeight_map]
    exact height_root_le hQne he

lemma minpoly_degree_root_le [Algebra.IsAlgebraic ℚ K] (hp : P ≠ 0)
    {x : K} (hx : P.IsRoot x) :
    (minpoly ℚ x).natDegree ≤ jointDegree P.coeff * P.natDegree :=
  (root_bounds hp (fun _ ↦ Algebra.IsAlgebraic.isAlgebraic _) hx).2.1

section

variable [Algebra.IsAlgebraic ℚ K]
open Emb

lemma affineHeight_coeff_one : affineHeight (1 : K[X]).coeff = 0 := by
  refine le_antisymm ((budget_arch (le_refl (0 : ℝ))).aff ?_) (affineHeight_nonneg _)
  rintro v (_|n) <;> simp [coeff_one]

lemma affineHeight_coeff_mul_X_sub_C_le (P : K[X]) (x : K) :
    affineHeight (P * (X - C x)).coeff ≤ log 2 + (affineHeight P.coeff + height x) := by
  have hp := P.finite_range_coeff
  have hx := Set.finite_range (fun _ : Unit ↦ x)
  refine ((budget_arch (log_nonneg (by norm_num : (1 : ℝ) ≤ 2))).add
    ((budget_logsAff hp).add (budget_logsAff hx))).aff fun v i ↦ ?_
  rw [mul_sub, coeff_sub, coeff_mul_C]
  refine v.abv_sub_le ?_ (v.abv_mul_le (v.abv_le_exp_logsAff hp i) (v.abv_le_exp_logsAff hx ()))
  cases i with
  | zero =>
    rw [coeff_mul_X_zero, map_zero]
    exact (exp_pos _).le
  | succ j =>
    rw [coeff_mul_X]
    exact (v.abv_le_exp_logsAff hp j).trans
      (exp_le_exp.mpr (le_add_of_nonneg_right (v.logsAff_nonneg hx)))

lemma affineHeight_coeff_prod_X_sub_C_le (s : Multiset K) :
    affineHeight ((s.map (fun x ↦ X - C x)).prod).coeff ≤
      s.card * log 2 + (s.map height).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [affineHeight_coeff_one]
  | cons x s ih =>
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons,
      Multiset.card_cons, Nat.cast_add, Nat.cast_one, mul_comm (X - C x)]
    exact (affineHeight_coeff_mul_X_sub_C_le _ x).trans (by linarith)

lemma affineHeight_coeff_le_of_splits (hs : P.Splits) (hm : P.Monic) :
    affineHeight P.coeff ≤ P.natDegree * log 2 + (P.roots.map height).sum := by
  rw [hs.natDegree_eq_card_roots]
  conv_lhs => rw [hs.eq_prod_roots_of_monic hm]
  exact affineHeight_coeff_prod_X_sub_C_le _

end

lemma affineHeight_coeff_map {L : Type*} [Field L] [CharZero L]
    (f : K →+* L) (P : K[X]) :
    affineHeight (P.map f).coeff = affineHeight P.coeff := by
  rw [show (P.map f).coeff = fun i ↦ f (P.coeff i) from funext (fun _ ↦ coeff_map ..)]
  exact affineHeight_map ..

lemma affineHeight_minpoly_le [Normal ℚ K] (x : K) :
    affineHeight (minpoly ℚ x).coeff ≤
      (minpoly ℚ x).natDegree * (log 2 + height x) := by
  have hx := (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).isIntegral
  let P := (minpoly ℚ x).map (algebraMap ℚ K)
  have hs : P.Splits := Normal.splits' x
  have he : P.roots.map height = P.roots.map (fun _ ↦ height x) := by
    refine Multiset.map_congr rfl fun y hy ↦ ?_
    obtain ⟨g, hg⟩ := ((isConjRoot_iff_mem_minpoly_aroots hx).mpr hy).exists_algEquiv
    exact (height_map g y).symm.trans (congrArg height hg)
  rw [← affineHeight_coeff_map (algebraMap ℚ K), ← natDegree_map (algebraMap ℚ K)]
  refine (affineHeight_coeff_le_of_splits hs ((minpoly.monic hx).map _)).trans_eq ?_
  change _ = (P.natDegree : ℝ) * _
  rw [he, hs.natDegree_eq_card_roots, mul_add]
  simp

lemma finrank_iSup_le {F L : Type*} [Field F] [Field L] [Algebra F L]
    (s : Finset ι) (f : ι → IntermediateField F L) :
    Module.finrank F ↥(⨆ i ∈ s, f i) ≤ ∏ i ∈ s, Module.finrank F (f i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    have he : ⨆ i ∈ (∅ : Finset ι), f i = ⊥ :=
      bot_unique (iSup₂_le fun i hi ↦ (Finset.notMem_empty i hi).elim)
    rw [he]
    simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.iSup_insert]
    exact (finrank_sup_le _ _).trans (Nat.mul_le_mul_left _ ih)

lemma jointDegree_le_prod_of_mem {κ : Type*} {x : κ → K} (s : Finset ι)
    (f : ι → IntermediateField ℚ K) (hf : ∀ i ∈ s, NumberField (f i))
    (h : ∀ j, x j ∈ ⨆ i ∈ s, f i) :
    jointDegree x ≤ ∏ i ∈ s, Module.finrank ℚ (f i) := by
  have : NumberField ↥(⨆ i ∈ s, f i) := by
    have : FiniteDimensional ℚ ↥(⨆ i ∈ s, f i) :=
      finiteDimensional_iSup_of_finset' (fun i hi ↦ by have := hf i hi; infer_instance)
    exact NumberField.of_module_finite ℚ _
  exact (jointDegree_le_of_mem _ h).trans (finrank_iSup_le _ _)

variable [Algebra.IsAlgebraic ℚ K]

lemma jointDegree_le_prod [Fintype ι] (x : ι → K) :
    jointDegree x ≤ ∏ i, (minpoly ℚ (x i)).natDegree := by
  simp_rw [← jointDegree_const (ι := Unit), jointDegree_eq]
  refine jointDegree_le_prod_of_mem _ _
    (fun _ _ ↦ numberField_jointField Set.finite_range_const) (fun j ↦ ?_)
  exact (le_iSup₂ (f := fun i _ ↦ jointField (fun _ : Unit ↦ x i))
    j (Finset.mem_univ j)) (mem_jointField _ ())

lemma jointDegree_sigma_le [Fintype ι] {J : ι → Type*} {x : (Σ i, J i) → K}
    (hx : (Set.range x).Finite) :
    jointDegree x ≤ ∏ i, jointDegree (fun j ↦ x ⟨i, j⟩) := by
  refine jointDegree_le_prod_of_mem _ (fun i ↦ jointField (fun j ↦ x ⟨i, j⟩))
    (fun i _ ↦ numberField_jointField (finiteRange_comp hx (Sigma.mk i))) ?_
  rintro ⟨i, j⟩
  exact (le_iSup₂ (f := fun i _ ↦ jointField (fun j ↦ x ⟨i, j⟩))
    i (Finset.mem_univ i)) (mem_jointField _ j)

end OAI.NumberTheory.Transcendence.Arith
end
end
end

-- OpenAI math · OAI.NumberTheory.Transcendence.Arith.AlgHeight.Int
section
section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open Real NumberField

variable {ι : Type*}

private theorem logHeight_intCast {F : Type*} [Field F] [NumberField F]
    (x : ι → ℤ) (i : ι) (hi : x i = 1) :
    Height.logHeight (fun j => (x j : F)) =
      Module.finrank ℚ F * log (⨆ j, ‖x j‖) := by
  have hx : (fun j => (x j : F)) ≠ 0 := by intro h; simpa [hi] using congrFun h i
  have : Nonempty ι := ⟨i⟩
  have hna (v : FinitePlace F) : (⨆ j, v (x j : F)) = 1 := by
    have hv : IsNonarchimedean (v ·) := FinitePlace.add_le v
    have hb (j : ι) : v (x j : F) ≤ 1 := hv.apply_intCast_le_one (map_zero_le v 1) (map_one v) (map_neg_eq_map v)
    refine le_antisymm (ciSup_le hb) ?_
    have H : BddAbove (Set.range (fun j => v (x j : F))) :=
      ⟨1, by rintro _ ⟨j, rfl⟩; exact hb j⟩
    simpa [hi] using le_ciSup H i
  rw [Height.logHeight_eq_log_mulHeight, NumberField.mulHeight_eq hx]
  rw [finprod_eq_one_of_forall_eq_one hna, mul_one]
  simp only [InfinitePlace.map_intCast, Finset.prod_pow_eq_pow_sum,
    InfinitePlace.sum_mult_eq, Real.log_pow]

variable (K : Type*) [Field K] [CharZero K]

private lemma adjoin_intCast (x : ι → ℤ) :
    IntermediateField.adjoin ℚ (Set.range fun j => (x j : K)) = ⊥ := by
  rw [eq_bot_iff, IntermediateField.adjoin_le_iff]
  rintro _ ⟨j, rfl⟩
  exact IntermediateField.intCast_mem _ _

theorem jointDegree_intCast (x : ι → ℤ) : jointDegree (fun j => (x j : K)) = 1 := by
  rw [jointDegree, adjoin_intCast, IntermediateField.finrank_bot]

theorem projectiveHeight_intCast_of_one {x : ι → ℤ} (hx : (Set.range x).Finite)
    (i : ι) (hi : x i = 1) :
    projectiveHeight (fun j => (x j : K)) = log (⨆ j, ‖x j‖) := by
  let F := IntermediateField.adjoin ℚ (Set.range fun j => (x j : K))
  have fd : FiniteDimensional ℚ F := by unfold F; rw [adjoin_intCast]; infer_instance
  have : NumberField F := @NumberField.mk _ _ _ fd
  rw [projectiveHeight]
  have hx' : (Set.range fun j => (x j : K)).Finite := by
    simpa [← Set.range_comp] using! hx.image (Int.cast : ℤ → K)
  rw [dite_eq_left ⟨hx', this⟩, jointDegree_intCast]
  change Height.logHeight (fun j => (x j : F)) / _ = _
  have hf : Module.finrank ℚ F = 1 := jointDegree_intCast K x
  rw [logHeight_intCast x i hi, hf, Nat.cast_one, div_one, one_mul]

theorem affineHeight_intCast {x : ι → ℤ} (hx : (Set.range x).Finite) :
    affineHeight (fun i => (x i : K)) = log (max 1 (⨆ i, ‖x i‖)) := by
  let y (i : Option ι) := i.elim 1 x
  have hy : (Set.range y).Finite :=
    (hx.insert 1).subset (by rintro _ ⟨(_|i), rfl⟩; exact .inl rfl; exact .inr ⟨_, rfl⟩)
  rw [affineHeight, show (fun i : Option ι => i.elim 1 (fun j => (x j : K))) =
    (fun i => (y i : K)) by ext (_|i) <;> simp [y]]
  rw [projectiveHeight_intCast_of_one K hy none rfl]
  congr 1
  have hx' : BddAbove (Set.range fun i => ‖x i‖) := by
    simpa only [← Set.range_comp] using! (hx.image norm).bddAbove
  have hy' : BddAbove (Set.range fun i => ‖y i‖) := by
    simpa only [← Set.range_comp] using! (hy.image norm).bddAbove
  have h1 : (1 : ℝ) ≤ ⨆ i, ‖y i‖ := by simpa [y] using le_ciSup hy' none
  refine le_antisymm (ciSup_le ?_)
    (max_le h1 (Real.iSup_le (fun i => le_ciSup hy' (some i)) (zero_le_one.trans h1)))
  rintro (_|i)
  · simp [y]
  exact (le_ciSup hx' i).trans (le_max_right ..)

theorem affineHeight_intCast_le {x : ι → ℤ} {H : ℝ} (hH : 0 ≤ H)
    (hx : ∀ i, ‖x i‖ ≤ exp H) : affineHeight (fun i => (x i : K)) ≤ H := by
  have hf : (Set.range x).Finite :=
    (isCompact_closedBall (0 : ℤ) (exp H)).finite_of_discrete.subset (by
      rintro _ ⟨i, rfl⟩; simpa using hx i)
  rw [affineHeight_intCast K hf, Real.log_le_iff_le_exp (by positivity)]
  exact max_le (Real.one_le_exp hH) (Real.iSup_le hx (exp_pos _).le)

theorem height_intCast (x : ℤ) :
    height (x : K) = log (max 1 ‖x‖) := by
  simpa [height] using affineHeight_intCast K (Set.finite_range (fun _ : Unit => x))

end OAI.NumberTheory.Transcendence.Arith
end
end
end

-- OpenAI math · OAI.NumberTheory.Transcendence.Arith.AlgHeight.Mv
section
section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open MvPolynomial Real

variable {ι κ τ : Type*}

lemma finiteRange_mvCoeff {R : Type*} [CommSemiring R] (f : MvPolynomial ι R) :
    (Set.range f.coeff).Finite :=
  (AddMonoidAlgebra.coeff f).finite_range

lemma totalDegree_map_of_injective {R S : Type*} [CommSemiring R] [CommSemiring S]
    {σ : R →+* S} (hσ : Function.Injective σ) (f : MvPolynomial ι R) :
    (map σ f).totalDegree = f.totalDegree := by
  rw [totalDegree, totalDegree, support_map_of_injective _ hσ]

variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]

structure MvSize (d e h : ℝ) (f : MvPolynomial ι K) : Prop where
  deg : f.totalDegree ≤ d
  extDeg : jointDegree f.coeff ≤ e
  height : affineHeight f.coeff ≤ h

lemma mvSize_iff {d e h : ℝ} {f : MvPolynomial ι K} : MvSize d e h f ↔
    f.totalDegree ≤ d ∧ jointDegree f.coeff ≤ e ∧ affineHeight f.coeff ≤ h :=
  ⟨fun a => ⟨a.deg, a.extDeg, a.height⟩, fun a => ⟨a.1, a.2.1, a.2.2⟩⟩

lemma MvSize.mono {d e h d' e' h' : ℝ} {f : MvPolynomial ι K}
    (hf : MvSize d e h f) (hd : d ≤ d') (he : e ≤ e') (hh : h ≤ h') :

    MvSize d' e' h' f :=
  ⟨hf.deg.trans hd, hf.extDeg.trans he, hf.height.trans hh⟩

variable [Algebra.IsAlgebraic ℚ K]

lemma affineHeight_le_allow_zero {x : κ → K} {y : ι → K} (hx : (Set.range x).Finite)
    (h : ∀ i, y i ∈ insert 0 (Set.range x)) :
    affineHeight y ≤ affineHeight x := by
  refine (Emb.budget_logsAff hx).aff ?_
  intro v i
  rcases h i with h | ⟨j, h⟩
  · rw [h, map_zero]; exact (exp_pos _).le
  · rw [← h]
    exact v.abv_le_exp_logsAff hx j

lemma jointDegree_le_allow_zero {x : κ → K} {y : ι → K} (hx : (Set.range x).Finite)
    (h : ∀ i, y i ∈ insert 0 (Set.range x)) :
    jointDegree y ≤ jointDegree x := by
  refine jointDegree_mono hx fun i ↦ ?_
  rcases h i with h | ⟨j, h⟩
  · rw [h]
    exact zero_mem _
  · rw [← h]
    exact mem_jointField x j

namespace MvSize

variable {d e h : ℝ} {f : MvPolynomial ι K}

lemma select (hf : MvSize d e h f) {g : MvPolynomial κ K}
    (hd : g.totalDegree ≤ d) (hs : ∀ i, coeff i g ∈ insert 0 (Set.range f.coeff)) :
    MvSize d e h g :=
  ⟨hd, (Nat.cast_le.mpr (jointDegree_le_allow_zero (finiteRange_mvCoeff f) hs)).trans hf.extDeg,
    (affineHeight_le_allow_zero (finiteRange_mvCoeff f) hs).trans hf.height⟩

lemma rename (hf : MvSize d e h f) {s : ι → κ} (hs : Function.Injective s) :
    MvSize d e h (rename s f) := by
  refine hf.select ((Nat.cast_le.mpr (totalDegree_rename_le s f)).trans hf.deg) ?_
  intro i
  by_cases hi : i ∈ Set.range (Finsupp.mapDomain s)
  · obtain ⟨j, rfl⟩ := hi
    exact .inr ⟨_, (coeff_rename_mapDomain _ hs ..).symm⟩
  · exact .inl (coeff_rename_eq_zero s f i (fun j h ↦ (hi ⟨j, h⟩).elim))

lemma optionCoeff {f : MvPolynomial (Option ι) K} (hf : MvSize d e h f) (j : ℕ) :
    MvSize d e h ((optionEquivLeft K ι f).coeff j) :=
  hf.select ((Nat.cast_le.mpr (totalDegree_coeff_optionEquivLeft_le ..)).trans hf.deg)
    (fun _ ↦ .inr ⟨_, (optionEquivLeft_coeff_coeff ..).symm⟩)

lemma var (i : ι) : MvSize 1 1 0 (X i : MvPolynomial ι K) := by
  classical
  let y : Unit → K := 1
  have h (j : ι →₀ ℕ) : AddMonoidAlgebra.coeff (X i : MvPolynomial ι K) j ∈ insert 0 (Set.range y) := by
    rw [coeff_X]
    split
    · exact .inr ⟨(), rfl⟩
    · exact .inl rfl
  exact ⟨by simp, (Nat.cast_le.mpr (jointDegree_le_allow_zero (Set.finite_range y) h)).trans
    (by simp [y]),
    (affineHeight_le_allow_zero (Set.finite_range y) h).trans (by simp [y])⟩

end MvSize

lemma jointDegree_sub_le {x y : ι → K} (hx : (Set.range x).Finite) (hy : (Set.range y).Finite) :
    jointDegree (fun i ↦ x i - y i) ≤ jointDegree x * jointDegree y := by
  refine le_trans (jointDegree_mono (finiteRange_sumElim hx hy) ?_) (jointDegree_sumElim_le ..)
  intro i
  exact sub_mem (mem_jointField (Sum.elim x y) (.inl i)) (mem_jointField (Sum.elim x y) (.inr i))

lemma MvSize.sub {d e e' h h' : ℝ} {f g : MvPolynomial ι K}
    (hf : MvSize d e h f) (hg : MvSize d e' h' g) :
    MvSize d (e * e') (log 2 + (h + h')) (f - g) := by
  have p := finiteRange_mvCoeff f
  have q := finiteRange_mvCoeff g
  have he : 0 ≤ e := (Nat.cast_nonneg _).trans hf.extDeg
  constructor
  · refine (Nat.cast_le.mpr (totalDegree_sub ..)).trans ?_
    rw [Nat.cast_max]
    exact max_le hf.deg hg.deg
  · change (jointDegree (fun i => AddMonoidAlgebra.coeff (f - g) i) : ℝ) ≤ _
    simp_rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]
    refine (Nat.cast_le.mpr (jointDegree_sub_le p q)).trans ?_
    rw [Nat.cast_mul]
    exact mul_le_mul hf.extDeg hg.extDeg (Nat.cast_nonneg _) he
  · change affineHeight (fun i => AddMonoidAlgebra.coeff (f - g) i) ≤ _
    simp_rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]
    exact (affineHeight_sub_le p q).trans (add_le_add le_rfl (add_le_add hf.height hg.height))

omit [Algebra.IsAlgebraic ℚ K] in
lemma mvSize_map_iff {d e h : ℝ} {f : MvPolynomial ι K}
    (σ : K →+* L) : MvSize d e h (map σ f) ↔ MvSize d e h f := by
  have h : (fun x => (map σ f).coeff x) = σ ∘ fun x => f.coeff x := funext (coeff_map σ f)
  simp_rw [mvSize_iff, totalDegree_map_of_injective σ.injective, h, Function.comp_def,
    jointDegree_map, affineHeight_map]

lemma card_support_exp [Finite ι] {R : Type*} [CommSemiring R] {d : ℝ} {f : MvPolynomial ι R}
    (hd : f.totalDegree ≤ d) :
    f.support.card ≤ exp (Nat.card ι * d) := by
  cases nonempty_fintype ι
  rw [exp_nat_mul, Nat.card_eq_fintype_card]
  refine (Nat.cast_le.mpr f.card_support_le).trans ?_
  push_cast
  exact pow_le_pow_left₀ (by positivity)
    ((add_le_add hd le_rfl).trans (add_one_le_exp d)) _

lemma cast_totalDegree_prod_le {R : Type*} [CommSemiring R] {d : ℝ}
    {s : Finset κ} {f : κ → MvPolynomial ι R} (hd : ∀ j ∈ s, (f j).totalDegree ≤ d) :
    (∏ j ∈ s, f j).totalDegree ≤ s.card * d := by
  refine (Nat.cast_le.mpr (totalDegree_finsetProd ..)).trans ?_
  rw [Nat.cast_sum, ← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ hd

namespace Emb

omit [CharZero K] [Algebra.IsAlgebraic ℚ K]

lemma abv_mvCoeff_mul_le (v : Emb K) {f g : MvPolynomial ι K} {c a b : ℝ}
    (hc : f.support.card ≤ exp c)
    (hf : ∀ i, v.abv (coeff i f) ≤ exp a)
    (hg : ∀ i, v.abv (coeff i g) ≤ exp b)
    (i : ι →₀ ℕ) :
    v.abv (coeff i (f * g)) ≤ exp (v.arch c + (a + b)) := by
  classical
  rw [f.as_sum, Finset.sum_mul, coeff_sum_apply]
  refine v.abv_sum_le_of_card hc fun j _ ↦ ?_
  change v.abv (AddMonoidAlgebra.coeff (monomial j (f.coeff j) * g) i) ≤ _
  rw [coeff_monomial_mul']
  split
  · exact v.abv_mul_le (hf _) (hg _)
  · rw [map_zero]
    exact (exp_pos _).le

lemma abv_mvCoeff_prod_le (v : Emb K) {s : Finset κ} {f : κ → MvPolynomial ι K}
    {c a : κ → ℝ}
    (hc : ∀ j ∈ s, (f j).support.card ≤ exp (c j))
    (hf : ∀ j ∈ s, ∀ i, v.abv (coeff i (f j)) ≤ exp (a j))
    (i : ι →₀ ℕ) :
    v.abv (coeff i (∏ j ∈ s, f j)) ≤ exp (∑ j ∈ s, (v.arch (c j) + a j)) := by
  classical
  induction s using Finset.induction_on generalizing i with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, exp_zero, coeff_one_apply]
    split <;> simp
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, add_assoc]
    rw [Finset.forall_mem_insert] at hc hf
    exact v.abv_mvCoeff_mul_le hc.1 hf.1 (ih hc.2 hf.2) i

end Emb

lemma affineHeight_mvCoeff_prod_le {s : Finset κ} {f : κ → MvPolynomial ι K}
    {c : κ → ℝ}
    (hc : ∀ j ∈ s, 0 ≤ c j)
    (hs : ∀ j ∈ s, (f j).support.card ≤ exp (c j)) :
    affineHeight (∏ j ∈ s, f j).coeff ≤ ∑ j ∈ s, (c j + affineHeight (f j).coeff) :=
  (Emb.Budget.sum fun j hj ↦
    (Emb.budget_arch (hc j hj)).add (Emb.budget_logsAff (finiteRange_mvCoeff (f j)))).aff
      fun v ↦ v.abv_mvCoeff_prod_le hs
        (fun j _ ↦ v.abv_le_exp_logsAff (finiteRange_mvCoeff (f j)))

lemma affineHeight_mvCoeff_prod_le' [Finite ι] {s : Finset κ} {f : κ → MvPolynomial ι K}
    {d h : ℝ} (hd : ∀ j ∈ s, (f j).totalDegree ≤ d)
    (hh : ∀ j ∈ s, affineHeight (f j).coeff ≤ h) :
    affineHeight (∏ j ∈ s, f j).coeff ≤ s.card * (Nat.card ι * d + h) := by
  refine (affineHeight_mvCoeff_prod_le (fun j hj ↦ mul_nonneg (Nat.cast_nonneg _)
    ((Nat.cast_nonneg _).trans (hd j hj))) (fun j hj ↦ card_support_exp (hd j hj))).trans ?_
  conv_rhs => rw [← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ (fun j hj ↦ add_le_add le_rfl (hh j hj))

section

variable [Fintype κ] [DecidableEq κ]

lemma cast_totalDegree_det_le {R : Type*} [CommRing R]
    {A : Matrix κ κ (MvPolynomial ι R)} {d : ℝ} (hd : ∀ i j, (A i j).totalDegree ≤ d) :
    A.det.totalDegree ≤ Fintype.card κ * d := by
  rw [Matrix.det_apply]
  refine (Nat.cast_le.mpr (totalDegree_finsetSum ..)).trans ?_
  obtain ⟨σ, _, he⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun σ : Equiv.Perm κ ↦ totalDegree (σ.sign • ∏ i, A (σ i) i))
  rw [he]
  have hb := cast_totalDegree_prod_le (s := Finset.univ) (fun i _ ↦ hd (σ i) i)
  rcases Int.units_eq_one_or σ.sign with h | h <;> simpa [h] using hb

omit [CharZero K] [Algebra.IsAlgebraic ℚ K] in
lemma Emb.abv_mvCoeff_det_le (v : Emb K) {A : Matrix κ κ (MvPolynomial ι K)} {c a : ℝ}
    (hc : ∀ i j, (A i j).support.card ≤ exp c)
    (ha : ∀ i j m, v.abv (coeff m (A i j)) ≤ exp a)
    (m : ι →₀ ℕ) :
    v.abv (coeff m A.det) ≤ exp
      (v.arch ((Fintype.card κ : ℝ) ^ 2) + Fintype.card κ * (v.arch c + a)) := by
  have hb : Fintype.card (Equiv.Perm κ) ≤ exp ((Fintype.card κ : ℝ)^2) := by
    rw [Fintype.card_perm, sq, exp_nat_mul]
    refine (Nat.cast_le.mpr (Nat.factorial_le_pow _)).trans ?_
    rw [Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _)
      ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)) _
  rw [Matrix.det_apply, coeff_sum_apply]
  refine v.abv_sum_le_of_card (by simpa using hb) fun σ _ ↦ ?_
  have hp := v.abv_mvCoeff_prod_le (s := Finset.univ)
    (fun j _ ↦ hc (σ j) j) (fun j _ ↦ ha (σ j) j) m
  rcases Int.units_eq_one_or σ.sign with h | h <;> simpa [h, v.abv.map_neg, mul_add] using hp

lemma mvSize_det [Finite ι] {A : Matrix κ κ (MvPolynomial ι K)} {x : τ → K}
    (hx : (Set.range x).Finite) {d : ℝ} (hd : 0 ≤ d)
    (hdA : ∀ i j, (A i j).totalDegree ≤ d)
    (hxA : ∀ i j m, coeff m (A i j) ∈ insert 0 (Set.range x)) :
    MvSize (Fintype.card κ * d) (jointDegree x)
      ((Fintype.card κ : ℝ)^2 + Fintype.card κ * (Nat.card ι * d + affineHeight x)) A.det := by
  refine ⟨cast_totalDegree_det_le hdA, Nat.cast_le.mpr (jointDegree_mono hx ?_), ?_⟩
  · let S := coeffsSubring ι (jointField x).toSubalgebra.toSubring
    change A.det ∈ S
    rw [Matrix.det_apply']
    refine S.sum_mem fun σ _ ↦ S.mul_mem (intCast_mem S _) (S.prod_mem ?_)
    intro j _ m
    rcases hxA (σ j) j m with h | ⟨k, h⟩
    · rw [h]; exact zero_mem _
    · rw [← h]; exact mem_jointField x k
  · refine ((Emb.budget_arch (sq_nonneg (Fintype.card κ : ℝ))).add
      (((Emb.budget_arch (mul_nonneg (Nat.cast_nonneg _) hd)).add
        (Emb.budget_logsAff hx)).mul (Nat.cast_nonneg _))).aff ?_
    intro v
    refine v.abv_mvCoeff_det_le (fun i j ↦ card_support_exp (hdA i j)) fun i j m ↦ ?_
    rcases hxA i j m with h | ⟨k, h⟩
    · rw [h, map_zero]; exact (exp_pos _).le
    · rw [← h]; exact v.abv_le_exp_logsAff hx k

end

lemma mvSize_individual [Finite ι] {d e N : ℕ} {b : ℝ}
    {f : MvPolynomial ι K}
    (hN : (d + 1) ^ Nat.card ι ≤ N)
    (hd : f.totalDegree ≤ d)
    (hb : ∀ i, (minpoly ℚ (coeff i f)).natDegree ≤ e ∧ height (coeff i f) ≤ b) :
    MvSize d (((e^N : ℕ) : ℝ)) (N * b) f := by
  classical
  have he : 1 ≤ e := le_trans (minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral _)) (hb 0).1
  have hb' : 0 ≤ b := (height_nonneg _).trans (hb 0).2
  let x : f.support → K := fun i ↦ coeff i f
  have hx (i) : coeff i f ∈ insert 0 (Set.range x) := by
    by_cases hi : coeff i f = 0
    · exact .inl hi
    · exact .inr ⟨⟨i, mem_support_iff.mpr hi⟩, rfl⟩
  have hcard : Fintype.card f.support ≤ N := by
    cases nonempty_fintype ι
    refine le_trans ?_ hN
    rw [Fintype.card_coe, Nat.card_eq_fintype_card]
    exact f.card_support_le.trans (Nat.pow_le_pow_left (Nat.succ_le_succ hd) _)
  refine ⟨Nat.cast_le.mpr hd, Nat.cast_le.mpr ?_, ?_⟩
  · refine (jointDegree_le_allow_zero (Set.finite_range x) hx).trans
      ((jointDegree_le_prod x).trans ?_)
    refine le_trans ?_ (Nat.pow_le_pow_right he hcard)
    rw [← Finset.card_univ, ← Finset.prod_const]
    exact Finset.prod_le_prod (fun i _ ↦ (hb i).1)
  · refine (affineHeight_le_allow_zero (Set.finite_range x) hx).trans
      ((affineHeight_le_sum x).trans ?_)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hb')
    rw [← Finset.card_univ, ← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ (fun i _ ↦ (hb i).2)

section

variable [Finite ι]

lemma norm_aeval_le {R S : Type*} [SeminormedCommRing R] [SeminormedCommRing S] [Algebra R S]
    (h : ∀ a, ‖algebraMap R S a‖ ≤ ‖a‖) (x : ι → S) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {d b : ℝ} {f : MvPolynomial ι R},
      f.totalDegree ≤ d → (∀ i, ‖coeff i f‖ ≤ exp b) →
        ‖aeval x f‖ ≤ exp (A * d + b) := by
  obtain ⟨B, hB⟩ := (Set.finite_range (fun i ↦ ‖x i‖)).bddAbove
  let c := max B 0
  have hc : 0 ≤ c := le_max_right ..
  have hx (i) : ‖x i‖ ≤ exp c :=
    (hB (Set.mem_range_self i)).trans ((le_max_left ..).trans
      ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp c)))
  refine ⟨Nat.card ι + c, by positivity, fun {d b f} hd hf ↦ ?_⟩
  refine (norm_eval₂Hom_le_pow h (one_le_exp hc) hx f).trans ?_
  rw [add_mul, add_right_comm (_ * d) _ b, exp_add]
  refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
  · rw [norm_eq_sum, exp_add]
    refine (Finset.sum_le_card_nsmul _ _ _ (fun i _ ↦ hf i)).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (card_support_exp hd) (exp_pos _).le
  · rw [← exp_nat_mul, mul_comm c, exp_le_exp]
    exact mul_le_mul_of_nonneg_right hd hc

lemma norm_aeval_int_le {S : Type*} [NormedField S] (x : ι → S) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {d b : ℝ} {f : MvPolynomial ι ℤ},
      f.totalDegree ≤ d → (∀ i, ‖coeff i f‖ ≤ exp b) →
        ‖aeval x f‖ ≤ exp (A * d + b) :=
  norm_aeval_le (fun a ↦ by simpa using norm_zsmul_le a (1 : S)) x

lemma norm_aeval_qbar_le (x : ι → ℂ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {d e h : ℝ} {f : MvPolynomial ι qbar},
      MvSize d e h f → ‖aeval x f‖ ≤ exp (A * d + e * h) := by
  obtain ⟨A, hA, hb⟩ := norm_aeval_le (R := qbar) (S := ℂ) (fun _ ↦ le_rfl) x
  refine ⟨A, hA, fun {d e h f} hf ↦ hb hf.deg fun i ↦ ?_⟩
  refine le_trans (Emb.abv_le_affineHeight ⟨none, algebraMap qbar ℂ⟩
    (finiteRange_mvCoeff f) i) ?_
  exact exp_le_exp.mpr (mul_le_mul hf.extDeg hf.height (affineHeight_nonneg _)
    ((Nat.cast_nonneg _).trans hf.extDeg))

end

structure IntMvSize (d h : ℝ) (f : MvPolynomial ι ℤ) : Prop where
  deg : f.totalDegree ≤ d
  coeff (i) : ‖MvPolynomial.coeff i f‖ ≤ exp h

namespace IntMvSize

lemma mono {d h d' h' : ℝ} {f : MvPolynomial ι ℤ}
    (hf : IntMvSize d h f) (hd : d ≤ d') (hh : h ≤ h') : IntMvSize d' h' f :=
  ⟨hf.deg.trans hd, fun i ↦ (hf.coeff i).trans (exp_le_exp.mpr hh)⟩

lemma optionCoeff {d h : ℝ} {f : MvPolynomial (Option ι) ℤ}
    (hf : IntMvSize d h f) (j : ℕ) :
    IntMvSize d h ((optionEquivLeft ℤ ι f).coeff j) := by
  refine ⟨(Nat.cast_le.mpr (totalDegree_coeff_optionEquivLeft_le ..)).trans hf.deg, fun i ↦ ?_⟩
  change ‖AddMonoidAlgebra.coeff ((optionEquivLeft ℤ ι f).coeff j) i‖ ≤ _
  rw [optionEquivLeft_coeff_coeff]
  exact hf.coeff _

lemma mvSize (K : Type*) [Field K] [CharZero K] {d h : ℝ} {f : MvPolynomial ι ℤ}
    (hf : IntMvSize d h f) (hh : 0 ≤ h) :
    MvSize d 1 h (map (Int.castRingHom K) f) := by
  constructor
  · rw [totalDegree_map_of_injective (σ := Int.castRingHom K) Int.cast_injective]
    exact hf.deg
  · simp_rw [coeff_map, Int.coe_castRingHom, jointDegree_intCast]
    exact (Nat.cast_one).le
  · simp_rw [coeff_map]
    exact affineHeight_intCast_le K hh hf.coeff

end IntMvSize

lemma intMvSize_clear {f : MvPolynomial ι ℚ} {d h : ℝ}
    (hd : f.totalDegree ≤ d) (hh : affineHeight f.coeff ≤ h) :
    ∃ D : ℕ, 0 < D ∧ D ≤ exp h ∧
      ∃ g : MvPolynomial ι ℤ, IntMvSize d h g ∧ map (Int.castRingHom ℚ) g = C (D : ℚ) * f := by
  have hf := finiteRange_mvCoeff f
  rw [affineHeight_eq hf, Module.finrank_self, Nat.cast_one, div_one] at hh
  obtain ⟨D, hD, hb, hi⟩ := Place.exists_denominator' (finiteRange_option hf 1)
    (fun v ↦ v.one_le_abvMax_elim hf)
  let w : NumberField.InfinitePlace ℚ := Classical.ofNonempty
  have hb' := (hb w).trans (exp_le_exp.mpr hh)
  have hm : C (D : ℚ) * f ∈ (map (Int.castRingHom ℚ)).range := by
    rw [range_map_eq_coeffsSubring]
    intro i
    rw [coeff_C_mul_apply]
    exact IsIntegrallyClosed.isIntegral_iff.mp (hi (some i))
  obtain ⟨g, hg⟩ := hm
  refine ⟨D, hD, (le_mul_of_one_le_right (Nat.cast_nonneg _)
      ((Place.inf w).one_le_abvMax_elim hf)).trans hb', g, ⟨?_, fun i ↦ ?_⟩, hg⟩
  · rw [← totalDegree_map_of_injective (σ := Int.castRingHom ℚ) Int.cast_injective g, hg]
    refine (Nat.cast_le.mpr (totalDegree_mul ..)).trans ?_
    rwa [totalDegree_C, zero_add]
  · have he : ((coeff i g : ℤ) : ℚ) = D * coeff i f := by
      change Int.castRingHom ℚ (coeff i g) = _
      rw [← coeff_map_apply, hg, coeff_C_mul_apply]
    rw [← w.map_intCast, he, map_mul, w.map_natCast]
    have hb'' := (Place.inf w).le_abvMax (finiteRange_option hf 1) (some i)
    rw [Place.abv_inf] at hb''
    exact (mul_le_mul_of_nonneg_left hb'' (Nat.cast_nonneg _)).trans hb'

end OAI.NumberTheory.Transcendence.Arith
end
end
end

-- OpenAI math · OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.SmallGenerators
section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding

open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction
open scoped Matrix

variable {ι κ : Type*} {m : ℕ}

def evalMat {R : Type*} [CommMonoid R] (idx : κ → Mon ι m)
    (z : κ → ι → R) : Matrix κ κ R :=
  Matrix.of fun i j => monoEval (idx j).val (z i)

variable [Finite ι] [Fintype κ] [DecidableEq κ]

lemma exists_evalMat {K : Type*} [Field K] [Infinite K]
    (h : Fintype.card κ ≤ Fintype.card (Mon ι m)) :
    ∃ (idx : κ → Mon ι m) (z : κ → ι → K), (evalMat idx z).det ≠ 0 := by
  classical
  obtain ⟨x, _, b, hb⟩ := exists_basis_evalVec (d := m)
    (s := (Set.univ : Set (ι → K))) (by rw [Set.image_univ, span_evalVec])
  let A := Matrix.of fun i => evalVec m (x i)
  have hA : IsUnit A := by
    apply Matrix.linearIndependent_rows_iff_isUnit.mp
    exact (show b = A.row from funext hb) ▸ b.linearIndependent
  rw [← A.rank_of_isUnit hA] at h
  obtain ⟨rows, cols, hdet⟩ := A.exists_submatrix_det_ne_zero h
  exact ⟨cols, x ∘ rows, hdet⟩

lemma grid {K : Type*} [Field K] [CharZero K] (f : MvPolynomial ι K) (hf : f ≠ 0) :
    ∃ x : ι → ℕ, (∀ i, x i ≤ f.totalDegree) ∧ eval (fun i => (x i : K)) f ≠ 0 := by
  by_contra! h
  let g := (Finset.range (f.totalDegree + 1)).map (⟨_, Nat.cast_injective⟩ : ℕ ↪ K)
  refine hf (eq_zero_of_eval_zero_at_prod_finset f (fun _ => g) ?_ ?_)
  · simpa [g] using degreeOf_le_totalDegree f
  · intro x hx
    choose y hy he using fun i => Finset.mem_map.mp (hx i)
    rw [← funext he]
    exact h y (fun i => by simpa using hy i)

lemma specialize_evalMat {K : Type*} [Field K] [CharZero K]
    (h : Fintype.card κ ≤ Fintype.card (Mon ι m)) (A : Matrix κ κ K) (hA : IsUnit A) :
    ∃ (idx : κ → Mon ι m) (x : ι × κ → ℕ), (∀ i, x i ≤ Fintype.card κ * m) ∧
      IsUnit (evalMat idx fun i t => ∑ j, A i j * x (t, j)) := by
  obtain ⟨idx, z, hz⟩ := exists_evalMat (K := K) h
  let coords i (t : ι) := ∑ j, C (A i j) * X (t, j)
  have deg i t : (coords i t).totalDegree ≤ 1 :=
    totalDegree_finsetSum_le fun _ _ => (totalDegree_mul ..).trans (by simp)
  let f := (evalMat idx coords).det
  have degf : f.totalDegree ≤ Fintype.card κ * m := by
    have entry (i j : κ) : ((evalMat idx coords i j).totalDegree : ℝ) ≤ m := by
      apply Nat.cast_le.mpr
      refine (totalDegree_monoEval_le (deg i) _).trans ?_
      rw [mul_one]
      exact (idx j).le
    exact_mod_cast OAI.NumberTheory.Transcendence.Arith.cast_totalDegree_det_le entry
  have ev (x : ι × κ → K) :
      eval x f = (evalMat idx fun i t => ∑ j, A i j * x (t, j)).det := by
    unfold f
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [evalMat, map_monoEval, coords]
  have ne : f ≠ 0 := by
    intro hf

    choose y hy using fun t => Matrix.mulVec_surjective_iff_isUnit.mpr hA (fun i => z i t)
    have he : (fun i t => ∑ j, A i j * y t j) = z :=
      funext fun i => funext fun t => congrFun (hy t) i
    apply hz
    rw [← he, ← ev (fun p => y p.1 p.2), hf, map_zero]
  obtain ⟨x, hx, hf⟩ := grid f ne
  refine ⟨idx, x, fun i => (hx i).trans degf, (Matrix.isUnit_iff_isUnit_det _).mpr ?_⟩
  rw [ev] at hf
  exact isUnit_iff_ne_zero.mpr hf

open NumberField

variable (L : Type*) [Field L] [NumberField L]

lemma generators (h : (Module.finrank ℚ L) ≤ Fintype.card (Mon ι m)) :
    ∃ b : ι → 𝓞 L,
      (∀ t, ∀ v : InfinitePlace L, v (b t : L) ≤ (Module.finrank ℚ L) * (64 * rootDiscr L * ((Module.finrank ℚ L) * (m : ℝ)))) ∧
      ∃ (σ : Fin (Module.finrank ℚ L) → (𝓞 L →+* ℂ)) (idx : Fin (Module.finrank ℚ L) → Mon ι m),
        IsUnit (evalMat idx fun i t => σ i (b t)) := by
  obtain ⟨ω, hω⟩ := OAI.NumberTheory.Transcendence.Exponential.RR.K.SpanCost.small_basis L
  let e : Fin (Module.finrank ℚ L) ≃ (L →ₐ[ℚ] ℂ) := Fintype.equivOfCardEq (by rw [AlgHom.card, Fintype.card_fin])
  let A := (Algebra.embeddingsMatrixReindex ℚ ℂ ω e)ᵀ
  have hA : IsUnit A := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_transpose,
      ← pow_ne_zero_iff two_ne_zero, ← Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two,
      map_ne_zero]
    exact Algebra.discr_not_zero_of_basis ℚ ω
  obtain ⟨idx, x, hx, heval⟩ := specialize_evalMat (ι := ι) (m := m) (by simpa using h) A hA
  let ω' : Fin (Module.finrank ℚ L) → 𝓞 L := fun j => ⟨ω j, (hω j).1⟩
  let b (t : ι) := ∑ j, ω' j * x (t, j)
  have hb t : algebraMap (𝓞 L) L (b t) = ∑ j, ω j * x (t, j) := by
    simp only [b, map_sum, map_mul, map_natCast]
    rfl
  refine ⟨b, ?_, fun i => (e i).toRingHom.comp (algebraMap (𝓞 L) L), idx, ?_⟩
  · intro t v
    change v (algebraMap _ _ _) ≤ _
    rw [hb]
    refine (v.val.sum_le ..).trans ?_
    have step j : v (ω j * x (t, j)) ≤ 64 * rootDiscr L * ((Module.finrank ℚ L) * (m : ℝ)) := by
      rw [map_mul, InfinitePlace.map_natCast]
      refine mul_le_mul_of_nonneg_left ?_ (apply_nonneg v _) |>.trans
        (mul_le_mul_of_nonneg_right ((hω j).2 v) (by positivity))
      exact_mod_cast show x (t, j) ≤ (Module.finrank ℚ L) * m by simpa using hx (t, j)
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using!
      Finset.sum_le_sum (s := Finset.univ) (fun j _ => step j)
  · simp only [RingHom.comp_apply, hb, map_sum, map_mul, map_natCast]
    exact heval

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding
end
end

-- OpenAI math · OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.TaylorCoefficients
section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding

open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction
open scoped Matrix

variable {ι κ ν : Type*} {R S : Type*} [CommRing R] [CommRing S] {m s : ℕ}

abbrev trunc (s : ℕ) :=
  Ideal.Quotient.mk (idealOfVars ι R ^ s)

lemma trunc_eq_iff (hs : 0 < s) (p q : MvPolynomial ι R) :
    trunc s p = trunc s q ↔ coeffVec (s - 1) p = coeffVec (s - 1) q := by
  rw [Ideal.Quotient.eq, mem_pow_idealOfVars_iff']
  simp only [coeff_sub, sub_eq_zero]
  constructor
  · exact fun h => funext fun α => h _ (lt_of_le_of_lt α.le (by omega))
  · exact fun h α hα => congrFun h ⟨α, by omega⟩

lemma trunc_pow {p : MvPolynomial ι R} (hp : constantCoeff p = 0) (s : ℕ) :
    trunc s (p ^ s) = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem]
  refine Ideal.pow_mem_pow ?_ _
  rw [← pow_one (idealOfVars ι R), mem_pow_idealOfVars_iff']
  intro α h
  have : α = 0 := by simpa [Finsupp.degree_eq_zero_iff] using h
  subst α
  exact hp

section

variable [Fintype κ] (idx : κ → Mon ι m)

def sparse (x : κ → R) : MvPolynomial ι R :=
  ∑ j, monomial (idx j).val (x j)

lemma deg_sparse (x : κ → R) : (sparse idx x).totalDegree ≤ m :=
  totalDegree_finsetSum_le fun j _ => (totalDegree_monomial_le ..).trans (idx j).le

lemma map_sparse (f : R →+* S) (x : κ → R) :
    map f (sparse idx x) = sparse idx (f ∘ x) := by simp [sparse]

lemma eval_sparse (x : κ → R) (z : κ → ι → R) (i : κ) :
    eval (z i) (sparse idx x) = (evalMat idx z *ᵥ x) i := by
  rw [sparse, map_sum]
  exact Finset.sum_congr rfl fun j _ => eval_monomial.trans (mul_comm ..)

end

variable {idx : κ → Mon ι m}

section

variable [Fintype κ] [DecidableEq κ] {z : κ → ι → R}

lemma exists_indicator (hz : IsUnit (evalMat idx z)) (s : ℕ) (j : κ) :
    ∃ p : MvPolynomial ι R, p.totalDegree ≤ s * (s * m) ∧
      ∀ i, trunc s (translate (z i) p) = if i = j then 1 else 0 := by
  obtain ⟨x, hx⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hz
    (fun i => if i = j then 1 else 0)
  let e := sparse idx x
  refine ⟨1 - (1 - e ^ s) ^ s, ?_, ?_⟩
  · have bound (q : MvPolynomial ι R) (n) (h : q.totalDegree ≤ n) :
        (1 - q ^ s).totalDegree ≤ s * n :=
      (totalDegree_sub ..).trans (max_le (by simp)
        ((totalDegree_pow ..).trans (Nat.mul_le_mul_left _ h)))
    exact bound _ _ (bound _ _ (deg_sparse ..))
  · intro i
    have he : constantCoeff (translate (z i) e) = if i = j then 1 else 0 := by
      rw [constantCoeff_translate, eval_sparse, hx]
    simp only [map_sub (translate (z i)), map_one (translate (z i)), map_pow (translate (z i))]
    rw [map_sub, map_one]
    split_ifs at he ⊢
    · rw [trunc_pow, sub_zero]
      rw [map_sub, map_one, map_pow, he, one_pow, sub_self]
    · rw [map_pow, map_sub, map_one, trunc_pow he, sub_zero, one_pow, sub_self]

lemma interpolate [Finite ι] (hz : IsUnit (evalMat idx z)) (hs : 0 < s)
    (y : κ → Mon ι (s - 1) → R) :
    ∃ p : MvPolynomial ι R, p.totalDegree ≤ s * (s * m) + s ∧
      ∀ i, coeffVec (s - 1) (translate (z i) p) = y i := by
  choose e de he using exists_indicator hz s
  refine ⟨∑ j, e j * translate (-z j) (fromCoeffs (y j)), ?_, fun i => ?_⟩
  · refine totalDegree_finsetSum_le fun j _ => (totalDegree_mul ..).trans
      (add_le_add (de j) ((totalDegree_translate_le ..).trans ?_))
    exact (totalDegree_fromCoeffs _).trans (Nat.sub_le ..)
  · refine Eq.trans ?_ (coeffVec_fromCoeffs _)
    rw [← trunc_eq_iff hs]
    simp [he, translate_translate]

end

def jetMat (s : ℕ) (q : ν → Mon ι m) (z : κ → ι → R) :
    Matrix (κ × Mon ι (s - 1)) ν R :=
  Matrix.of fun i j => coeffVec _ (translate (z i.1) (monomial (q j).val 1)) i.2

lemma jetMat_sparse [Fintype ν] (s : ℕ) (q : ν → Mon ι m) (x : ν → R)
    (z : κ → ι → R) (i : κ) (α : Mon ι (s - 1)) :
    coeffVec _ (translate (z i) (sparse q x)) α = (jetMat s q z *ᵥ x) (i, α) := by
  rw [sparse, map_sum, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show monomial (q j).val (x j) = x j • monomial (q j).val (1 : R)
      by simp [smul_monomial],
    map_smul, map_smul, Pi.smul_apply, smul_eq_mul]
  exact mul_comm ..

variable {K : Type*} [Field K]

lemma jetMat_minor [Fintype κ] [DecidableEq κ] [Finite ι] [DecidableEq ι]
    {z : κ → ι → K} (hz : IsUnit (evalMat idx z)) (hs : 0 < s) :
    ∃ q : κ × Mon ι (s - 1) → Mon ι (s * (s * m) + s), IsUnit (jetMat s q z) := by
  let M := s * (s * m) + s
  let A := jetMat (m := M) s id z
  have surj : Function.Surjective A.mulVec := by
    intro y
    obtain ⟨p, dp, hp⟩ := interpolate hz hs (fun i α => y (i, α))
    refine ⟨coeffVec M p, ?_⟩
    funext ⟨i, α⟩
    have he : sparse id (coeffVec M p) = p := fromCoeffs_coeffVec dp
    unfold A
    rw [← jetMat_sparse, he, hp]
  have hrank : A.rank = Fintype.card (κ × Mon ι (s - 1)) := by
    change Function.Surjective A.mulVecLin at surj
    rw [Matrix.rank, LinearMap.range_eq_top.mpr surj]
    simp
  obtain ⟨q, hq⟩ := A.exists_independent_cols hrank.ge
  exact ⟨q, Matrix.linearIndependent_cols_iff_isUnit.mp hq⟩

def expandAt (b : ι → R) : MvPolynomial ι ℤ →+* MvPolynomial ι R :=
  (translate b).toRingHom.comp (map (Int.castRingHom R))

lemma expandAt_apply (b : ι → R) (p : MvPolynomial ι ℤ) :
    expandAt b p = translate b (map (Int.castRingHom R) p) := rfl

lemma map_expandAt (f : R →+* S) (b : ι → R) (p : MvPolynomial ι ℤ) :
    map f (expandAt b p) = expandAt (f ∘ b) p := by
  rw [expandAt_apply, expandAt_apply, map_translate, map_map,
    RingHom.ext_int (f.comp _) (Int.castRingHom S)]

def jetAt (s : ℕ) (b : ι → R) :
    MvPolynomial ι ℤ →+ (Mon ι (s - 1) → R) :=
  (coeffVec _).toAddMonoidHom.comp (expandAt b).toAddMonoidHom

lemma jetAt_apply (s : ℕ) (b : ι → R) (p : MvPolynomial ι ℤ) :
    jetAt s b p = coeffVec (s - 1) (expandAt b p) := rfl

variable [CharZero K] [Fintype κ] [DecidableEq κ] {b : ι → R} {σ : κ → R →+* K}

lemma inj_via_matrix (A : Matrix κ κ K) (hA : IsUnit A) (x y : κ → ℤ)
    (h : A *ᵥ (Int.castRingHom K ∘ x) = A *ᵥ (Int.castRingHom K ∘ y)) :
    x = y := by
  funext i
  exact Int.cast_injective (α := K) (congrFun (Matrix.mulVec_injective_iff_isUnit.mpr hA h) i)

lemma injective_value_sparse (hz : IsUnit (evalMat idx fun i => σ i ∘ b)) :
    Function.Injective (fun x => constantCoeff (expandAt b (sparse idx x))) := by
  intro x y h
  apply inj_via_matrix _ hz
  funext i
  rw [← eval_sparse, ← eval_sparse]
  have hh := congrArg (σ i) h
  simp only [← constantCoeff_map, map_expandAt] at hh
  simpa only [expandAt_apply, constantCoeff_translate, map_sparse] using hh

lemma injective_jet_sparse [Finite ι] (hz : IsUnit (evalMat idx fun i => σ i ∘ b))
    (hs : 0 < s) :
    ∃ q : κ × Mon ι (s - 1) → Mon ι (s * (s * m) + s),
      Function.Injective (fun x => jetAt s b (sparse q x)) := by
  classical
  obtain ⟨q, hq⟩ := jetMat_minor hz hs
  refine ⟨q, fun x y h => inj_via_matrix _ hq x y ?_⟩
  funext ⟨i, α⟩
  rw [← jetMat_sparse, ← jetMat_sparse]
  have hh := congrArg (σ i) (congrFun h α)
  simp only [jetAt_apply, coeffVec_apply, ← coeff_map, map_expandAt] at hh
  simpa only [expandAt_apply, map_sparse, coeffVec_apply] using hh

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding
end
end

-- OpenAI math · OAI.NumberTheory.Transcendence.Packing
section
section
namespace OAI.NumberTheory.Transcendence.Packing

open MeasureTheory MeasureTheory.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {α : Type*} {r R : ℝ}

theorem card_le (hr : 0 < r) (hR : 0 ≤ R) (s : Finset α) (f : α → E) (c : E)
    (hb : ∀ x ∈ s, dist (f x) c ≤ R)
    (hs : (s : Set α).Pairwise fun x y => r ≤ dist (f x) (f y)) :
    (s.card : ℝ) ≤ (1 + 2 * R / r) ^ Module.finrank ℝ E := by
  borelize E
  let μ : Measure E := addHaar
  have : ProperSpace E := FiniteDimensional.proper_real E
  have vol (x : E) (t : ℝ) (ht : 0 < t) :
      μ.real (Metric.ball x t) = t ^ Module.finrank ℝ E * μ.real (Metric.ball 0 1) := by
    simp [Measure.real, μ.addHaar_ball_of_pos x ht, ENNReal.toReal_ofReal (pow_nonneg ht.le _)]
  have sub : ⋃ x ∈ s, Metric.ball (f x) (r / 2) ⊆ Metric.ball c (r / 2 + R) :=
    Set.iUnion₂_subset fun x hx y hy =>
      (dist_triangle y (f x) c).trans_lt (add_lt_add_of_lt_of_le hy (hb x hx))
  have h := measureReal_mono (μ := μ) sub
  have disj : (s : Set α).PairwiseDisjoint (fun x => Metric.ball (f x) (r / 2)) :=
    fun _ hx _ hy hn => Metric.ball_disjoint_ball (by rw [add_halves]; exact hs hx hy hn)
  rw [measureReal_biUnion_finset disj (fun _ _ => measurableSet_ball),
    vol _ _ (by positivity)] at h
  simp_rw [fun x => vol x (r/2) (by positivity)] at h
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc] at h
  have hv : 0 < μ.real (Metric.ball 0 1) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos μ _ zero_lt_one).ne' (by finiteness)
  rw [show r / 2 + R = (1 + 2 * R / r) * (r / 2) by field_simp, mul_pow] at h
  exact le_of_mul_le_mul_right (le_of_mul_le_mul_right h hv) (by positivity)

theorem ncard_le (hr : 0 < r) (hR : 0 ≤ R) (s : Set α) (f : α → E) (c : E)
    (hb : ∀ x ∈ s, dist (f x) c ≤ R)
    (hs : s.Pairwise fun x y => r ≤ dist (f x) (f y)) :
    s.Finite ∧ (s.ncard : ℝ) ≤ (1 + 2 * R / r) ^ Module.finrank ℝ E := by
  have h (t : Finset α) (ht : (t : Set α) ⊆ s) := card_le hr hR t f c
    (fun x hx => hb x (ht hx)) (hs.mono ht)
  rcases s.finite_or_infinite with hfin | hinf
  · refine ⟨hfin, ?_⟩
    simpa [Set.ncard_eq_toFinset_card s hfin] using h hfin.toFinset (by simp)
  · obtain ⟨n, hn⟩ := exists_nat_gt ((1 + 2 * R / r) ^ Module.finrank ℝ E)
    obtain ⟨t, ht, rfl⟩ := hinf.exists_subset_card_eq n
    exact False.elim ((h _ ht).not_gt hn)

theorem exists_net (hr : 0 < r) (hR : 0 ≤ R) (s : Set α) (f : α → E) (c : E)
    (hb : ∀ x ∈ s, dist (f x) c ≤ R) :
    ∃ t : Finset α, (t : Set α) ⊆ s ∧
      (t.card : ℝ) ≤ (1 + 2 * R / r) ^ Module.finrank ℝ E ∧
      ∀ x ∈ s, ∃ y ∈ t, dist (f x) (f y) < r := by
  classical
  let pack := {t : Finset α | (t : Set α) ⊆ s ∧
    (t : Set α).Pairwise (fun x y => r ≤ dist (f x) (f y))}
  have bound (t) (ht : t ∈ pack) :=
    card_le hr hR t f c (fun x hx => hb x (ht.1 hx)) ht.2
  have b : BddAbove (Finset.card '' pack) :=
    ⟨_, Set.forall_mem_image.mpr fun t ht => Nat.le_floor (bound t ht)⟩
  obtain ⟨t, ht, eq⟩ := Nat.sSup_mem (Set.Nonempty.image _ ⟨∅, by simp [pack]⟩) b
  refine ⟨t, ht.1, bound t ht, ?_⟩
  intro x hx
  by_contra! h
  have hx' : x ∉ t := fun hm => hr.not_ge (by simpa using h x hm)
  have ins : insert x t ∈ pack := by
    simp only [pack, Set.mem_ofPred_eq, Finset.coe_insert, Set.pairwise_insert]
    exact ⟨Set.insert_subset hx ht.1, ht.2, fun y hy _ => ⟨h y hy, by rw [dist_comm]; exact h y hy⟩⟩
  have := le_csSup b (Set.mem_image_of_mem Finset.card ins)
  rw [← eq, Finset.card_insert_of_notMem hx'] at this
  exact Nat.not_succ_le_self _ this

end OAI.NumberTheory.Transcendence.Packing
end
end
