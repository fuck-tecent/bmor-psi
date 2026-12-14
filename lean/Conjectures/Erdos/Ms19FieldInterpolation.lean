import Mathlib.NumberTheory.Height.NumberField
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

open scoped BigOperators Matrix

namespace Conjectures.Erdos.Ms19FieldInterpolationAux

lemma absVal_sum_le {K : Type*} [Field K] {α : Type*} (v : AbsoluteValue K ℝ)
    (t : Finset α) (g : α → K) :
    v (∑ a ∈ t, g a) ≤ ∑ a ∈ t, v (g a) := by
  classical
  refine Finset.induction_on t ?_ ?_
  · simp
  · intro a s ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (v.add_le _ _).trans (add_le_add le_rfl ih)

lemma absVal_sum_le_nonarch {K : Type*} [Field K] {α : Type*} (v : AbsoluteValue K ℝ)
    (hna : ∀ x y : K, v (x + y) ≤ max (v x) (v y))
    (t : Finset α) (g : α → K) (B : ℝ) (hB : 0 ≤ B) (hg : ∀ a ∈ t, v (g a) ≤ B) :
    v (∑ a ∈ t, g a) ≤ B := by
  classical
  refine Finset.induction_on t ?_ ?_ hg
  · intro _; simpa using hB
  · intro a s ha ih hgas
    rw [Finset.sum_insert ha]
    refine (hna _ _).trans (max_le (hgas a (Finset.mem_insert_self a s)) ?_)
    exact ih (fun b hb => hgas b (Finset.mem_insert_of_mem hb))

lemma absVal_int_unit_eq_one {K : Type*} [Field K] (v : AbsoluteValue K ℝ) (u : ℤˣ) :
    v ((u : ℤ) : K) = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · simp

lemma absVal_det_le_arch {K : Type*} [Field K] {n : ℕ} (v : AbsoluteValue K ℝ)
    (M : Matrix (Fin n) (Fin n) K) (B : Fin n → ℝ) (_hB : ∀ i, 0 ≤ B i)
    (hM : ∀ i j, v (M i j) ≤ B i) :
    v M.det ≤ (n.factorial : ℝ) * ∏ i : Fin n, B i := by
  rw [← Matrix.det_transpose, Matrix.det_apply']
  refine (absVal_sum_le v Finset.univ _).trans ?_
  calc
    (∑ σ : Equiv.Perm (Fin n),
        v (((Equiv.Perm.sign σ : ℤ) : K) * ∏ i : Fin n, Mᵀ (σ i) i))
      ≤ ∑ _σ : Equiv.Perm (Fin n), ∏ i : Fin n, B i := by
        refine Finset.sum_le_sum fun σ _ => ?_
        rw [map_mul, absVal_int_unit_eq_one, one_mul, map_prod]
        exact Finset.prod_le_prod₀ (fun i _ => v.nonneg _) (fun i _ => hM i (σ i))
    _ = (n.factorial : ℝ) * ∏ i : Fin n, B i := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

lemma absVal_det_le_nonarch {K : Type*} [Field K] {n : ℕ} (v : AbsoluteValue K ℝ)
    (hna : ∀ x y : K, v (x + y) ≤ max (v x) (v y))
    (M : Matrix (Fin n) (Fin n) K) (B : Fin n → ℝ) (hB : ∀ i, 0 ≤ B i)
    (hM : ∀ i j, v (M i j) ≤ B i) :
    v M.det ≤ ∏ i : Fin n, B i := by
  rw [← Matrix.det_transpose, Matrix.det_apply']
  refine absVal_sum_le_nonarch v hna Finset.univ _ (∏ i : Fin n, B i)
    (Finset.prod_nonneg fun i _ => hB i) ?_
  intro σ _
  rw [map_mul, absVal_int_unit_eq_one, one_mul, map_prod]
  exact Finset.prod_le_prod₀ (fun i _ => v.nonneg _) (fun i _ => hM i (σ i))

lemma hasFiniteMulSupport_iSup_finitePlace {K : Type*} [Field K] [NumberField K]
    {ι : Type*} [Fintype ι] {x : ι → K} (hx : x ≠ 0) :
    (fun v : NumberField.FinitePlace K => ⨆ i : ι, v (x i)).HasFiniteMulSupport := by
  classical
  obtain ⟨i₀, hi₀⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
  have : Nonempty ι := ⟨i₀⟩
  let T : Finset ι := Finset.univ.filter fun i => x i ≠ 0
  have hfin : (⋃ i ∈ (T : Set ι),
      Function.mulSupport (fun v : NumberField.FinitePlace K => v (x i))).Finite := by
    refine T.finite_toSet.biUnion fun i hi => ?_
    have hxi : x i ≠ 0 := (Finset.mem_filter.mp hi).2
    exact NumberField.FinitePlace.hasFiniteMulSupport hxi
  refine hfin.subset ?_
  intro v hv
  by_contra hnot
  simp only [Set.mem_iUnion, Finset.mem_coe, Function.mem_mulSupport, not_exists, not_not] at hnot
  have h1 : (⨆ i : ι, v (x i)) = 1 := by
    refine le_antisymm ?_ ?_
    · refine ciSup_le fun i => ?_
      by_cases hxi : x i = 0
      · rw [hxi, map_zero]; exact zero_le_one
      · have hiT : i ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi⟩
        exact le_of_eq (hnot i hiT)
    · have hi0T : i₀ ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩
      exact (le_of_eq (hnot i₀ hi0T).symm).trans (Finite.le_ciSup_of_le i₀ le_rfl)
  exact hv h1

lemma hasFiniteMulSupport_pow {α : Type*} {f : α → ℝ} (hf : f.HasFiniteMulSupport) (d : ℕ) :
    (fun x => f x ^ d).HasFiniteMulSupport := by
  refine hf.subset ?_
  intro x hx hfx
  exact hx (by dsimp only; rw [hfx, one_pow])

lemma finprod_pow_eq {α : Type*} {f : α → ℝ} (hf : f.HasFiniteMulSupport) (d : ℕ) :
    (∏ᶠ x : α, f x ^ d) = (∏ᶠ x : α, f x) ^ d := by
  induction d with
  | zero => simp
  | succ k ih =>
    simp only [pow_succ]
    rw [finprod_mul_distrib (hasFiniteMulSupport_pow hf k) hf, ih]

lemma hasFiniteMulSupport_finset_prod {α β : Type*} (s : Finset β) (F : β → α → ℝ)
    (hF : ∀ i ∈ s, (F i).HasFiniteMulSupport) :
    (fun x => ∏ i ∈ s, F i x).HasFiniteMulSupport := by
  classical
  refine Finset.induction_on s ?_ ?_ hF
  · intro _; simp [Function.HasFiniteMulSupport]
  · intro a t ha ih hFat
    have haF : (F a).HasFiniteMulSupport := hFat a (Finset.mem_insert_self a t)
    have htF : (fun x => ∏ i ∈ t, F i x).HasFiniteMulSupport :=
      ih (fun i hi => hFat i (Finset.mem_insert_of_mem hi))
    have hsub : Function.mulSupport (fun x => ∏ i ∈ insert a t, F i x) ⊆
        Function.mulSupport (F a) ∪ Function.mulSupport (fun x => ∏ i ∈ t, F i x) := by
      intro x hx
      by_contra hnot
      simp only [Set.mem_union, Function.mem_mulSupport, not_or, not_not] at hnot
      apply hx
      dsimp only
      rw [Finset.prod_insert ha, hnot.1, hnot.2, one_mul]
    exact (haF.union htF).subset hsub

lemma finprod_finset_prod_eq {α β : Type*} (s : Finset β) (F : β → α → ℝ)
    (hF : ∀ i ∈ s, (F i).HasFiniteMulSupport) :
    (∏ᶠ x : α, ∏ i ∈ s, F i x) = ∏ i ∈ s, ∏ᶠ x : α, F i x := by
  classical
  refine Finset.induction_on s ?_ ?_ hF
  · intro _; simp
  · intro a t ha ih hFat
    have haF : (F a).HasFiniteMulSupport := hFat a (Finset.mem_insert_self a t)
    have htF : (fun x => ∏ i ∈ t, F i x).HasFiniteMulSupport :=
      hasFiniteMulSupport_finset_prod t F (fun i hi => hFat i (Finset.mem_insert_of_mem hi))
    have hrew : (fun x => ∏ i ∈ insert a t, F i x) = fun x => F a x * ∏ i ∈ t, F i x := by
      funext x; exact Finset.prod_insert ha
    rw [hrew, finprod_mul_distrib haF htF, Finset.prod_insert ha,
      ih (fun i hi => hFat i (Finset.mem_insert_of_mem hi))]

lemma signed_minors_collinear {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin (n + 1)) K) (x : Fin (n + 1) → K) (hx : x ≠ 0)
    (hker : ∀ y : Fin (n + 1) → K, A *ᵥ y = 0 → ∃ c : K, y = c • x) :
    ∃ c : K, c ≠ 0 ∧
      (fun j : Fin (n + 1) => (-1 : K) ^ j.val * (A.submatrix id j.succAbove).det) = c • x := by
  let b : Fin (n + 1) → K := fun j => (-1 : K) ^ j.val * (A.submatrix id j.succAbove).det
  let B (t : Fin (n + 1) → K) : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
    Matrix.of fun i j => Fin.cases (motive := fun _ => K) (t j) (fun l => A l j) i
  have hB0 (t : Fin (n + 1) → K) (j : Fin (n + 1)) : B t 0 j = t j := by
    simp only [B, Matrix.of_apply, Fin.cases_zero]
  have hBs (t : Fin (n + 1) → K) (i : Fin n) (j : Fin (n + 1)) : B t i.succ j = A i j := by
    simp only [B, Matrix.of_apply, Fin.cases_succ]
  have hexpB (t : Fin (n + 1) → K) : (B t).det = ∑ j : Fin (n + 1), t j * b j := by
    rw [Matrix.det_succ_row_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsub : (B t).submatrix Fin.succ j.succAbove = A.submatrix id j.succAbove := by
      ext i l
      exact hBs t i (j.succAbove l)
    rw [hsub, hB0]
    dsimp only [b]
    ring
  have hAb : A *ᵥ b = 0 := by
    funext i
    change (∑ j : Fin (n + 1), A i j * b j) = 0
    rw [← hexpB (A i)]
    refine Matrix.det_zero_of_row_eq (Fin.succ_ne_zero i) ?_
    funext j
    rw [hBs, hB0]
  obtain ⟨c, hc⟩ := hker b hAb
  obtain ⟨k, hxk⟩ : ∃ k, x k ≠ 0 := Function.ne_iff.mp hx
  have hbk : b k ≠ 0 := by
    intro hbk0
    classical
    let t : Fin (n + 1) → K := fun j => if j = k then 1 else 0
    have hdet0 : (B t).det = 0 := by
      rw [hexpB]
      simp [t, ite_mul, hbk0]
    obtain ⟨y, hy0, hBy⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have hyk : y k = 0 := by
      have h0 := congrFun hBy 0
      change (∑ j : Fin (n + 1), B t 0 j * y j) = 0 at h0
      simp only [hB0] at h0
      simpa [t, ite_mul] using h0
    have hAy : A *ᵥ y = 0 := by
      funext i
      have hi := congrFun hBy i.succ
      change (∑ j : Fin (n + 1), B t i.succ j * y j) = 0 at hi
      simp only [hBs] at hi
      exact hi
    obtain ⟨r, hr⟩ := hker y hAy
    have hrk : r * x k = 0 := by
      have := congrFun hr k
      simp only [Pi.smul_apply, smul_eq_mul] at this
      rw [← this, hyk]
    have hr0 : r = 0 := (mul_eq_zero.mp hrk).resolve_right hxk
    exact hy0 (by rw [hr, hr0, zero_smul])
  have hc0 : c ≠ 0 := by
    intro h0
    apply hbk
    have := congrFun hc k
    simp only [h0, zero_smul, Pi.zero_apply] at this
    exact this
  exact ⟨c, hc0, hc⟩

end Conjectures.Erdos.Ms19FieldInterpolationAux

theorem Conjectures.Erdos.Ms19FieldInterpolation : (by
  classical
  exact
  ∀ d : ℕ, 2 ≤ d →
  ∀ (K : Type) [Field K] [NumberField K],
  let C := Fin 2 × Fin (d+1) → K
  let lift : Option K → Fin 2 → K := fun x => Option.elim x ![1,0] (fun z => ![z,1])
  let proj := fun v : Fin 2 → K => if v 1 = 0 then (none : Option K) else some (v 0 / v 1)
  let eval := fun (A : C) (v : Fin 2 → K) (i : Fin 2) =>
    ∑ j : Fin (d+1), A (i,j) * v 0 ^ j.val * v 1 ^ (d-j.val)
  let good := fun A : C => ∀ x y : AlgebraicClosure K, x ≠ 0 ∨ y ≠ 0 →
    ∃ i : Fin 2, (∑ j : Fin (d+1), algebraMap K (AlgebraicClosure K) (A (i,j)) *
      x ^ j.val * y ^ (d-j.val)) ≠ 0
  let act := fun (A : C) (x : Option K) => proj (eval A (lift x))
  let h := fun x : Option K => Height.logHeight (lift x) / (Module.finrank ℚ K : ℝ)
  let ht := fun A : C => Height.logHeight A / (Module.finrank ℚ K : ℝ)
  ∀ F : C, good F →
  let f := act F
  ∀ S : Finset (Option K), S.card = 2*d+1 →
    ht F ≤ (∑ x ∈ S, ((d : ℝ) * h x + h (f x))) +
      Real.log ((2*d+1).factorial : ℝ)) := by
  classical
  intro d hd K _ _ C lift proj eval good act h ht F hF f S hS
  let polyA (G : C) (i : Fin 2) : Polynomial K :=
    ∑ j : Fin (d + 1), Polynomial.C (G (i, j)) * Polynomial.X ^ j.val
  have hpolyA_coeff : ∀ (G : C) (i : Fin 2) (k : ℕ),
      (polyA G i).coeff k = if hk : k < d + 1 then G (i, ⟨k, hk⟩) else 0 := by
    intro G i k
    simp only [polyA, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    by_cases hk : k < d + 1
    · simp only [hk, dite_true]
      rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin (d + 1))]
      · simp
      · intro j _ hj
        have hne : k ≠ j.val := fun h1 => hj (Fin.ext h1.symm)
        simp [hne]
      · intro h1; exact (h1 (Finset.mem_univ _)).elim
    · simp only [hk, dite_false]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hne : k ≠ j.val := by have := j.isLt; omega
      simp [hne]
  have hpolyA_deg : ∀ (G : C) (i : Fin 2), (polyA G i).natDegree ≤ d := by
    intro G i
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [hpolyA_coeff]
    have hnot : ¬ (k < d + 1) := by omega
    simp [hnot]
  have hpolyA_eval : ∀ (G : C) (i : Fin 2) (z : K),
      (polyA G i).eval z = eval G (lift (some z)) i := by
    intro G i z
    simp only [polyA, eval, lift, Option.elim_some, Matrix.cons_val_zero, Matrix.cons_val_one,
      one_pow, mul_one, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
  have heval_none : ∀ (G : C) (i : Fin 2),
      eval G (lift none) i = G (i, ⟨d, Nat.lt_succ_self d⟩) := by
    intro G i
    simp only [eval, lift, Option.elim_none, Matrix.cons_val_zero, Matrix.cons_val_one,
      one_pow, mul_one]
    rw [Finset.sum_eq_single (⟨d, Nat.lt_succ_self d⟩ : Fin (d + 1))]
    · simp
    · intro j _ hj
      have hpos : 0 < d - j.val := by
        have := j.isLt
        have hne : j.val ≠ d := fun h1 => hj (Fin.ext h1)
        omega
      rw [zero_pow (Nat.pos_iff_ne_zero.mp hpos), mul_zero]
    · intro h1; exact (h1 (Finset.mem_univ _)).elim
  have htop_ne : F (0, ⟨d, Nat.lt_succ_self d⟩) ≠ 0 ∨ F (1, ⟨d, Nat.lt_succ_self d⟩) ≠ 0 := by
    by_contra hboth
    push Not at hboth
    rcases hF 1 0 (Or.inl one_ne_zero) with ⟨i, hi⟩
    apply hi
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hjd : j.val = d
    · have hj : j = ⟨d, Nat.lt_succ_self d⟩ := Fin.ext hjd
      rw [hj]
      fin_cases i
      · change algebraMap K (AlgebraicClosure K) (F (0, ⟨d, Nat.lt_succ_self d⟩)) * _ * _ = 0
        rw [hboth.1, map_zero, zero_mul, zero_mul]
      · change algebraMap K (AlgebraicClosure K) (F (1, ⟨d, Nat.lt_succ_self d⟩)) * _ * _ = 0
        rw [hboth.2, map_zero, zero_mul, zero_mul]
    · have hpos : 0 < d - j.val := by have := j.isLt; omega
      rw [zero_pow (Nat.pos_iff_ne_zero.mp hpos), mul_zero]
  have hF_ne_zero : F ≠ 0 := by
    intro h0
    rcases htop_ne with htop | htop <;> exact htop (by rw [h0]; rfl)
  have hcoprime : IsCoprime (polyA F 0) (polyA F 1) := by
    let g : Polynomial K := EuclideanDomain.gcd (polyA F 0) (polyA F 1)
    have hg_ne_zero : g ≠ 0 := by
      intro hg0
      have h0 : polyA F 0 = 0 := zero_dvd_iff.mp (hg0 ▸ EuclideanDomain.gcd_dvd_left _ _)
      have h1 : polyA F 1 = 0 := zero_dvd_iff.mp (hg0 ▸ EuclideanDomain.gcd_dvd_right _ _)
      rcases htop_ne with htop | htop
      · apply htop
        have hc := congrArg (fun P : Polynomial K => P.coeff d) h0
        simpa only [hpolyA_coeff, Nat.lt_succ_self, dite_true, Polynomial.coeff_zero] using hc
      · apply htop
        have hc := congrArg (fun P : Polynomial K => P.coeff d) h1
        simpa only [hpolyA_coeff, Nat.lt_succ_self, dite_true, Polynomial.coeff_zero] using hc
    have hg_deg0 : g.natDegree = 0 := by
      by_contra hdeg
      let φ := algebraMap K (AlgebraicClosure K)
      have hmap_deg : (g.map φ).natDegree = g.natDegree :=
        Polynomial.natDegree_map_eq_of_injective φ.injective g
      have hdeg_ne : (g.map φ).degree ≠ 0 := by
        intro h0
        have hnd : (g.map φ).natDegree = 0 :=
          Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
        omega
      rcases IsAlgClosed.exists_root (g.map φ) hdeg_ne with ⟨r, hr⟩
      have hroot_of_dvd : ∀ i : Fin 2, g ∣ polyA F i →
          (∑ j : Fin (d + 1), φ (F (i, j)) * r ^ j.val * (1 : AlgebraicClosure K) ^ (d - j.val)) = 0 := by
        intro i hdvd
        rcases hdvd with ⟨q, hq⟩
        have hmap_q : (polyA F i).map φ = g.map φ * q.map φ := by
          rw [hq, Polynomial.map_mul]
        have heval0 : ((polyA F i).map φ).eval r = 0 := by
          rw [hmap_q, Polynomial.eval_mul, Polynomial.IsRoot.eq_zero hr, zero_mul]
        simpa only [polyA, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
          Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_finsetSum, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one] using heval0
      rcases hF r 1 (Or.inr one_ne_zero) with ⟨i, hi⟩
      fin_cases i
      · exact hi (hroot_of_dvd 0 (EuclideanDomain.gcd_dvd_left _ _))
      · exact hi (hroot_of_dvd 1 (EuclideanDomain.gcd_dvd_right _ _))
    have hg_unit : IsUnit g := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hg_deg0]
      have hc0 : g.coeff 0 ≠ 0 := by
        intro h0
        apply hg_ne_zero
        rw [Polynomial.eq_C_of_natDegree_eq_zero hg_deg0, h0, map_zero]
      exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0)
    rcases hg_unit with ⟨u, hu⟩
    have hbez := EuclideanDomain.gcd_eq_gcd_ab (polyA F 0) (polyA F 1)
    refine ⟨EuclideanDomain.gcdA (polyA F 0) (polyA F 1) * (u⁻¹ : (Polynomial K)ˣ),
      EuclideanDomain.gcdB (polyA F 0) (polyA F 1) * (u⁻¹ : (Polynomial K)ˣ), ?_⟩
    have h1 : (polyA F 0 * EuclideanDomain.gcdA (polyA F 0) (polyA F 1) +
        polyA F 1 * EuclideanDomain.gcdB (polyA F 0) (polyA F 1)) * (u⁻¹ : (Polynomial K)ˣ) = 1 := by
      dsimp only [g] at hu
      rw [← hbez, ← hu]
      exact Units.mul_inv u
    calc
      EuclideanDomain.gcdA (polyA F 0) (polyA F 1) * ↑u⁻¹ * polyA F 0 +
          EuclideanDomain.gcdB (polyA F 0) (polyA F 1) * ↑u⁻¹ * polyA F 1
        = (polyA F 0 * EuclideanDomain.gcdA (polyA F 0) (polyA F 1) +
            polyA F 1 * EuclideanDomain.gcdB (polyA F 0) (polyA F 1)) * ↑u⁻¹ := by ring
      _ = 1 := h1
  have hrigid : ∀ G : C, polyA F 0 * polyA G 1 = polyA F 1 * polyA G 0 → ∃ c : K, G = c • F := by
    intro G hcross
    rcases hcoprime with ⟨U, V, hUV⟩
    let T : Polynomial K := U * polyA G 0 + V * polyA G 1
    have hT0 : T * polyA F 0 = polyA G 0 := by
      dsimp only [T]
      calc (U * polyA G 0 + V * polyA G 1) * polyA F 0
          = (U * polyA F 0 + V * polyA F 1) * polyA G 0 +
              V * (polyA F 0 * polyA G 1 - polyA F 1 * polyA G 0) := by ring
        _ = 1 * polyA G 0 + V * 0 := by rw [hUV, hcross, sub_self]
        _ = polyA G 0 := by ring
    have hT1 : T * polyA F 1 = polyA G 1 := by
      dsimp only [T]
      calc (U * polyA G 0 + V * polyA G 1) * polyA F 1
          = (U * polyA F 0 + V * polyA F 1) * polyA G 1 -
              U * (polyA F 0 * polyA G 1 - polyA F 1 * polyA G 0) := by ring
        _ = 1 * polyA G 1 - U * 0 := by rw [hUV, hcross, sub_self]
        _ = polyA G 1 := by ring
    have hTdeg : T.natDegree = 0 := by
      by_cases hT0' : T = 0
      · simp [hT0']
      have aux : ∀ i : Fin 2, F (i, ⟨d, Nat.lt_succ_self d⟩) ≠ 0 →
          T * polyA F i = polyA G i → T.natDegree = 0 := by
        intro i hFi hTi
        have hcd : (polyA F i).coeff d ≠ 0 := by
          simpa only [hpolyA_coeff, Nat.lt_succ_self, dite_true] using hFi
        have hPne : polyA F i ≠ 0 := fun h0 => hcd (by rw [h0, Polynomial.coeff_zero])
        have hPdeg : (polyA F i).natDegree = d :=
          Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (hpolyA_deg F i) hcd
        have hle := hpolyA_deg G i
        rw [← hTi, Polynomial.natDegree_mul hT0' hPne, hPdeg] at hle
        omega
      rcases htop_ne with h0 | h1
      · exact aux 0 h0 hT0
      · exact aux 1 h1 hT1
    rw [Polynomial.eq_C_of_natDegree_eq_zero hTdeg] at hT0 hT1
    refine ⟨T.coeff 0, ?_⟩
    funext ⟨i, j⟩
    fin_cases i
    · have hc := congrArg (fun P : Polynomial K => P.coeff j.val) hT0
      simp only [Polynomial.coeff_C_mul, hpolyA_coeff, j.isLt, dite_true] at hc
      exact hc.symm
    · have hc := congrArg (fun P : Polynomial K => P.coeff j.val) hT1
      simp only [Polynomial.coeff_C_mul, hpolyA_coeff, j.isLt, dite_true] at hc
      exact hc.symm
  let s : ℕ := 2 * d + 1
  have hS_card : Fintype.card S = s := by rw [Fintype.card_coe, hS]
  let eS : Fin s ≃ S := (Fintype.equivFinOfCardEq hS_card).symm
  let pts : Fin s → Option K := fun i => (eS i).1
  have hpts_inj : Function.Injective pts := by
    intro i j hij
    exact eS.injective (Subtype.ext hij)
  let u : Fin s → K := fun i => lift (pts i) 0
  let v : Fin s → K := fun i => lift (pts i) 1
  let w : Fin s → K := fun i => lift (f (pts i)) 0
  let z : Fin s → K := fun i => lift (f (pts i)) 1
  have hwz : ∀ i : Fin s, w i ≠ 0 ∨ z i ≠ 0 := by
    intro i
    cases hfx : f (pts i) with
    | none => left; simp [w, hfx, lift]
    | some y₀ => right; simp [z, hfx, lift]
  have hact_eq : ∀ i : Fin s, z i * eval F (lift (pts i)) 0 = w i * eval F (lift (pts i)) 1 := by
    intro i
    cases hfx : f (pts i) with
    | none =>
      simp only [w, z, hfx, lift, Option.elim_none, Matrix.cons_val_zero, Matrix.cons_val_one,
        zero_mul, one_mul]
      simp only [f, act, proj] at hfx
      split_ifs at hfx with h1
      exact h1.symm
    | some y₀ =>
      simp only [w, z, hfx, lift, Option.elim_some, Matrix.cons_val_zero, Matrix.cons_val_one,
        one_mul]
      simp only [f, act, proj] at hfx
      split_ifs at hfx with h1
      have hdiv : eval F (lift (pts i)) 0 / eval F (lift (pts i)) 1 = y₀ := Option.some.inj hfx
      rw [div_eq_iff h1] at hdiv
      change eval F (lift (pts i)) 0 = y₀ * eval F (lift (pts i)) 1
      exact hdiv
  let eC : Fin (s + 1) ≃ Fin 2 × Fin (d + 1) :=
    { toFun := fun k =>
        if hk : k.val < d + 1 then (0, ⟨k.val, hk⟩)
        else (1, ⟨k.val - (d + 1), by have := k.isLt; omega⟩)
      invFun := fun p =>
        if p.1 = 0 then ⟨p.2.val, by have := p.2.isLt; omega⟩
        else ⟨d + 1 + p.2.val, by have := p.2.isLt; omega⟩
      left_inv := fun k => by
        by_cases hk : k.val < d + 1
        · simp only [hk, dite_true, ↓reduceIte]
        · simp only [hk, dite_false]
          have h10 : (1 : Fin 2) ≠ 0 := by decide
          simp only [h10, ↓reduceIte]
          apply Fin.ext
          dsimp only
          omega
      right_inv := fun ⟨idx, j⟩ => by
        by_cases h0 : idx = 0
        · subst h0
          simp only [↓reduceIte, j.isLt, dite_true]
        · have h1 : idx = 1 := Fin.ext (by
            have hlt := idx.isLt
            have hne : idx.val ≠ 0 := fun hv => h0 (Fin.ext hv)
            omega)
          subst h1
          have h10 : (1 : Fin 2) ≠ 0 := by decide
          simp only [h10, ↓reduceIte]
          have hnot : ¬ (d + 1 + j.val < d + 1) := by omega
          simp only [hnot, dite_false]
          ext
          · rfl
          · dsimp only; omega }
  let A : Matrix (Fin s) (Fin (s + 1)) K :=
    Matrix.of fun i k =>
      let p := eC k
      (if p.1 = 0 then z i else -w i) * u i ^ p.2.val * v i ^ (d - p.2.val)
  have hmulVec_eq : ∀ (G : C) (i : Fin s),
      (A *ᵥ (G ∘ eC)) i = z i * eval G (lift (pts i)) 0 - w i * eval G (lift (pts i)) 1 := by
    intro G i
    change (∑ k : Fin (s + 1), A i k * G (eC k)) = _
    simp only [A, Matrix.of_apply]
    rw [Equiv.sum_comp eC (fun p : Fin 2 × Fin (d + 1) =>
      (if p.1 = 0 then z i else -w i) * u i ^ p.2.val * v i ^ (d - p.2.val) * G p)]
    rw [Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff, eval, u, v,
      Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => by ring
    · refine Finset.sum_congr rfl fun j _ => by ring
  have hker : ∀ y : Fin (s + 1) → K, A *ᵥ y = 0 → ∃ c : K, y = c • (F ∘ eC) := by
    intro y hy
    let G : C := y ∘ eC.symm
    have hyG : y = G ∘ eC := by
      funext k; simp [G]
    have hGe : ∀ i : Fin s, z i * eval G (lift (pts i)) 0 = w i * eval G (lift (pts i)) 1 := by
      intro i
      have hi := congrFun hy i
      rw [hyG, hmulVec_eq] at hi
      exact sub_eq_zero.mp hi
    have hcross_pt : ∀ i : Fin s,
        eval F (lift (pts i)) 0 * eval G (lift (pts i)) 1 =
          eval F (lift (pts i)) 1 * eval G (lift (pts i)) 0 := by
      intro i
      rcases hwz i with hwi | hzi
      · apply mul_left_cancel₀ hwi
        calc w i * (eval F (lift (pts i)) 0 * eval G (lift (pts i)) 1)
            = eval F (lift (pts i)) 0 * (w i * eval G (lift (pts i)) 1) := by ring
          _ = eval F (lift (pts i)) 0 * (z i * eval G (lift (pts i)) 0) := by rw [← hGe i]
          _ = (z i * eval F (lift (pts i)) 0) * eval G (lift (pts i)) 0 := by ring
          _ = (w i * eval F (lift (pts i)) 1) * eval G (lift (pts i)) 0 := by rw [hact_eq i]
          _ = w i * (eval F (lift (pts i)) 1 * eval G (lift (pts i)) 0) := by ring
      · apply mul_left_cancel₀ hzi
        calc z i * (eval F (lift (pts i)) 0 * eval G (lift (pts i)) 1)
            = (z i * eval F (lift (pts i)) 0) * eval G (lift (pts i)) 1 := by ring
          _ = (w i * eval F (lift (pts i)) 1) * eval G (lift (pts i)) 1 := by rw [hact_eq i]
          _ = eval F (lift (pts i)) 1 * (w i * eval G (lift (pts i)) 1) := by ring
          _ = eval F (lift (pts i)) 1 * (z i * eval G (lift (pts i)) 0) := by rw [← hGe i]
          _ = z i * (eval F (lift (pts i)) 1 * eval G (lift (pts i)) 0) := by ring
    let P : Polynomial K := polyA F 0 * polyA G 1 - polyA F 1 * polyA G 0
    have hP_deg : P.natDegree ≤ 2 * d := by
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · exact Polynomial.natDegree_mul_le.trans (by have := hpolyA_deg F 0; have := hpolyA_deg G 1; omega)
      · exact Polynomial.natDegree_mul_le.trans (by have := hpolyA_deg F 1; have := hpolyA_deg G 0; omega)
    have hP_eval_some : ∀ x : K, some x ∈ S → P.eval x = 0 := by
      intro x hxS
      let i : Fin s := eS.symm ⟨some x, hxS⟩
      have hpi : pts i = some x := by simp [pts, i]
      have hc := hcross_pt i
      rw [hpi] at hc
      simp only [P, Polynomial.eval_sub, Polynomial.eval_mul, hpolyA_eval, hc, sub_self]
    have hP0 : P = 0 := by
      by_contra hPne
      let Saff : Finset K := S.biUnion fun x => Option.elim x ∅ (fun r => {r})
      have hSaff_sub : Saff ⊆ P.roots.toFinset := by
        intro r hr
        rcases Finset.mem_biUnion.mp hr with ⟨x, hxS, hxr⟩
        cases x with
        | none => simp at hxr
        | some r' =>
          simp only [Option.elim_some, Finset.mem_singleton] at hxr
          subst hxr
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot]
          exact hP_eval_some r hxS
      have hSaff_le : Saff.card ≤ P.natDegree := by
        calc Saff.card ≤ P.roots.toFinset.card := Finset.card_le_card hSaff_sub
          _ ≤ P.roots.card := Multiset.toFinset_card_le P.roots
          _ ≤ P.natDegree := Polynomial.card_roots' P
      have hSaff_card : (S.erase none).card = Saff.card := by
        refine Finset.card_bij
          (fun x hx => match x, (Finset.mem_erase.mp hx).1 with | some r, _ => r) ?_ ?_ ?_
        · intro x hx
          cases x with
          | none => exact ((Finset.mem_erase.mp hx).1 rfl).elim
          | some r => exact Finset.mem_biUnion.mpr ⟨some r, (Finset.mem_erase.mp hx).2, by simp⟩
        · intro x₁ hx₁ x₂ hx₂ heq
          cases x₁ with
          | none => exact ((Finset.mem_erase.mp hx₁).1 rfl).elim
          | some r₁ =>
            cases x₂ with
            | none => exact ((Finset.mem_erase.mp hx₂).1 rfl).elim
            | some r₂ => exact congrArg some heq
        · intro r hr
          rcases Finset.mem_biUnion.mp hr with ⟨x, hxS, hxr⟩
          cases x with
          | none => simp at hxr
          | some r' =>
            simp only [Option.elim_some, Finset.mem_singleton] at hxr
            subst hxr
            exact ⟨some r, Finset.mem_erase.mpr ⟨Option.some_ne_none r, hxS⟩, rfl⟩
      by_cases hnone : none ∈ S
      · let i0 : Fin s := eS.symm ⟨none, hnone⟩
        have hpi0 : pts i0 = none := by simp [pts, i0]
        have hc0 := hcross_pt i0
        rw [hpi0, heval_none, heval_none, heval_none, heval_none] at hc0
        have hP_top : P.coeff (2 * d) = 0 := by
          dsimp only [P]
          rw [two_mul, Polynomial.coeff_sub,
            Polynomial.coeff_mul_add_eq_of_natDegree_le (hpolyA_deg F 0) (hpolyA_deg G 1),
            Polynomial.coeff_mul_add_eq_of_natDegree_le (hpolyA_deg F 1) (hpolyA_deg G 0)]
          simp only [hpolyA_coeff, Nat.lt_succ_self, dite_true, hc0, sub_self]
        have hdeg_ne : P.natDegree ≠ 2 * d := by
          intro hdeg
          rw [← hdeg, Polynomial.coeff_natDegree] at hP_top
          exact hPne (Polynomial.leadingCoeff_eq_zero.mp hP_top)
        have hcard_eq : S.card = (S.erase none).card + 1 := (Finset.card_erase_add_one hnone).symm
        omega
      · have hcard_eq : S.card = (S.erase none).card := by rw [Finset.erase_eq_of_notMem hnone]
        omega
    obtain ⟨c, hc⟩ := hrigid G (sub_eq_zero.mp hP0)
    refine ⟨c, ?_⟩
    rw [hyG, hc]
    rfl
  have hFeC_ne : F ∘ eC ≠ 0 := by
    obtain ⟨p, hp⟩ : ∃ p, F p ≠ 0 := Function.ne_iff.mp hF_ne_zero
    exact Function.ne_iff.mpr ⟨eC.symm p, by simp [hp]⟩
  obtain ⟨c, hc0, hbc⟩ :=
    Conjectures.Erdos.Ms19FieldInterpolationAux.signed_minors_collinear A (F ∘ eC) hFeC_ne hker
  let b : Fin (s + 1) → K := fun k => (-1 : K) ^ k.val * (A.submatrix id k.succAbove).det
  have hb_eq : b = c • (F ∘ eC) := hbc
  have hb_ne : b ≠ 0 := by
    rw [hb_eq]
    intro h0
    obtain ⟨k, hk⟩ : ∃ k, (F ∘ eC) k ≠ 0 := Function.ne_iff.mp hFeC_ne
    have hck := congrFun h0 k
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hck
    exact (mul_eq_zero.mp hck).elim hc0 hk
  have hmulH_eq : Height.mulHeight F = Height.mulHeight b := by
    rw [hb_eq, Height.mulHeight_smul_eq_mulHeight _ hc0, Height.mulHeight_comp_equiv]
  have hlift_ne : ∀ x : Option K, lift x ≠ 0 := by
    intro x h0
    cases x with
    | none =>
      have := congrFun h0 0
      simp [lift] at this
    | some z₀ =>
      have := congrFun h0 1
      simp [lift] at this
  have hEntry_bound : ∀ (av : AbsoluteValue K ℝ) (i : Fin s) (k : Fin (s + 1)),
      av (A i k) ≤ (⨆ a : Fin 2, av (lift (pts i) a)) ^ d *
        (⨆ a : Fin 2, av (lift (f (pts i)) a)) := by
    intro av i k
    let U : ℝ := ⨆ a : Fin 2, av (lift (pts i) a)
    let W : ℝ := ⨆ a : Fin 2, av (lift (f (pts i)) a)
    have hU0 : av (u i) ≤ U := Finite.le_ciSup_of_le (0 : Fin 2) le_rfl
    have hU1 : av (v i) ≤ U := Finite.le_ciSup_of_le (1 : Fin 2) le_rfl
    have hW0 : av (w i) ≤ W := Finite.le_ciSup_of_le (0 : Fin 2) le_rfl
    have hW1 : av (z i) ≤ W := Finite.le_ciSup_of_le (1 : Fin 2) le_rfl
    have hU_nn : 0 ≤ U := (av.nonneg _).trans hU0
    have hW_nn : 0 ≤ W := (av.nonneg _).trans hW0
    have hcoeff_le : av (if (eC k).1 = 0 then z i else -w i) ≤ W := by
      split_ifs
      · exact hW1
      · rw [map_neg_eq_map]; exact hW0
    change av ((if (eC k).1 = 0 then z i else -w i) * u i ^ (eC k).2.val *
      v i ^ (d - (eC k).2.val)) ≤ U ^ d * W
    rw [map_mul, map_mul, map_pow, map_pow]
    have hpow : av (u i) ^ (eC k).2.val * av (v i) ^ (d - (eC k).2.val) ≤ U ^ d := by
      calc av (u i) ^ (eC k).2.val * av (v i) ^ (d - (eC k).2.val)
          ≤ U ^ (eC k).2.val * U ^ (d - (eC k).2.val) :=
            mul_le_mul (pow_le_pow_left₀ (av.nonneg _) hU0 _)
              (pow_le_pow_left₀ (av.nonneg _) hU1 _) (pow_nonneg (av.nonneg _) _)
              (pow_nonneg hU_nn _)
        _ = U ^ ((eC k).2.val + (d - (eC k).2.val)) := (pow_add U _ _).symm
        _ = U ^ d := by
            have hj : (eC k).2.val ≤ d := Nat.le_of_lt_succ (eC k).2.isLt
            rw [Nat.add_sub_of_le hj]
    calc av (if (eC k).1 = 0 then z i else -w i) * av (u i) ^ (eC k).2.val *
          av (v i) ^ (d - (eC k).2.val)
        = (av (u i) ^ (eC k).2.val * av (v i) ^ (d - (eC k).2.val)) *
            av (if (eC k).1 = 0 then z i else -w i) := by ring
      _ ≤ U ^ d * W :=
          mul_le_mul hpow hcoeff_le (av.nonneg _) (pow_nonneg hU_nn _)
  have hb_absVal_eq : ∀ (av : AbsoluteValue K ℝ) (k : Fin (s + 1)),
      av (b k) = av (A.submatrix id k.succAbove).det := by
    intro av k
    change av ((-1 : K) ^ k.val * (A.submatrix id k.succAbove).det) = _
    rw [map_mul, map_pow, map_neg_eq_map, map_one, one_pow, one_mul]
  have hArch_place : ∀ wv : NumberField.InfinitePlace K,
      (⨆ k : Fin (s + 1), wv (b k)) ≤
        (s.factorial : ℝ) * ∏ i : Fin s,
          ((⨆ a : Fin 2, wv (lift (pts i) a)) ^ d * (⨆ a : Fin 2, wv (lift (f (pts i)) a))) := by
    intro wv
    refine ciSup_le fun k => ?_
    rw [NumberField.InfinitePlace.coe_apply, hb_absVal_eq]
    refine Conjectures.Erdos.Ms19FieldInterpolationAux.absVal_det_le_arch wv.val
      (A.submatrix id k.succAbove)
      (fun i => (⨆ a : Fin 2, wv.val (lift (pts i) a)) ^ d *
        (⨆ a : Fin 2, wv.val (lift (f (pts i)) a)))
      (fun i => mul_nonneg (pow_nonneg (Real.iSup_nonneg_of_nonnegHomClass wv.val _) d)
        (Real.iSup_nonneg_of_nonnegHomClass wv.val _))
      (fun i j => hEntry_bound wv.val i (k.succAbove j))
  have hFin_place : ∀ wv : NumberField.FinitePlace K,
      (⨆ k : Fin (s + 1), wv (b k)) ≤
        ∏ i : Fin s,
          ((⨆ a : Fin 2, wv (lift (pts i) a)) ^ d * (⨆ a : Fin 2, wv (lift (f (pts i)) a))) := by
    intro wv
    refine ciSup_le fun k => ?_
    rw [NumberField.FinitePlace.coe_apply, hb_absVal_eq]
    refine Conjectures.Erdos.Ms19FieldInterpolationAux.absVal_det_le_nonarch wv.val
      (fun x y => NumberField.FinitePlace.add_le wv x y)
      (A.submatrix id k.succAbove)
      (fun i => (⨆ a : Fin 2, wv.val (lift (pts i) a)) ^ d *
        (⨆ a : Fin 2, wv.val (lift (f (pts i)) a)))
      (fun i => mul_nonneg (pow_nonneg (Real.iSup_nonneg_of_nonnegHomClass wv.val _) d)
        (Real.iSup_nonneg_of_nonnegHomClass wv.val _))
      (fun i j => hEntry_bound wv.val i (k.succAbove j))
  have hArch_prod :
      (∏ wv : NumberField.InfinitePlace K, (⨆ k : Fin (s + 1), wv (b k)) ^ wv.mult) ≤
        (s.factorial : ℝ) ^ (Module.finrank ℚ K) *
        ∏ i : Fin s,
          ((∏ wv : NumberField.InfinitePlace K, (⨆ a : Fin 2, wv (lift (pts i) a)) ^ wv.mult) ^ d *
           (∏ wv : NumberField.InfinitePlace K, (⨆ a : Fin 2, wv (lift (f (pts i)) a)) ^ wv.mult)) := by
    calc (∏ wv : NumberField.InfinitePlace K, (⨆ k : Fin (s + 1), wv (b k)) ^ wv.mult)
        ≤ ∏ wv : NumberField.InfinitePlace K,
            ((s.factorial : ℝ) * ∏ i : Fin s,
              ((⨆ a : Fin 2, wv (lift (pts i) a)) ^ d *
               (⨆ a : Fin 2, wv (lift (f (pts i)) a)))) ^ wv.mult := by
          refine Finset.prod_le_prod₀ (fun wv _ => pow_nonneg
            (Real.iSup_nonneg_of_nonnegHomClass wv.val _) _) (fun wv _ => ?_)
          exact pow_le_pow_left₀ (Real.iSup_nonneg_of_nonnegHomClass wv.val _)
            (hArch_place wv) wv.mult
      _ = (∏ wv : NumberField.InfinitePlace K, (s.factorial : ℝ) ^ wv.mult) *
          (∏ wv : NumberField.InfinitePlace K, ∏ i : Fin s,
            (((⨆ a : Fin 2, wv (lift (pts i) a)) ^ d) ^ wv.mult *
             (⨆ a : Fin 2, wv (lift (f (pts i)) a)) ^ wv.mult)) := by
          simp only [mul_pow, Finset.prod_pow, Finset.prod_mul_distrib]
      _ = (s.factorial : ℝ) ^ (Module.finrank ℚ K) *
          ∏ i : Fin s,
            ((∏ wv : NumberField.InfinitePlace K, (⨆ a : Fin 2, wv (lift (pts i) a)) ^ wv.mult) ^ d *
             (∏ wv : NumberField.InfinitePlace K, (⨆ a : Fin 2, wv (lift (f (pts i)) a)) ^ wv.mult)) := by
          congr 1
          · rw [Finset.prod_pow_eq_pow_sum, NumberField.InfinitePlace.sum_mult_eq]
          · rw [Finset.prod_comm]
            refine Finset.prod_congr rfl fun i _ => ?_
            rw [Finset.prod_mul_distrib]
            congr 1
            rw [← Finset.prod_pow]
            refine Finset.prod_congr rfl fun wv _ => ?_
            rw [← pow_mul, ← pow_mul, mul_comm]
  have hFin_supp_term : ∀ i : Fin s,
      (fun wv : NumberField.FinitePlace K =>
        (⨆ a : Fin 2, wv (lift (pts i) a)) ^ d *
        (⨆ a : Fin 2, wv (lift (f (pts i)) a))).HasFiniteMulSupport := by
    intro i
    have h1 := Conjectures.Erdos.Ms19FieldInterpolationAux.hasFiniteMulSupport_pow
      (Conjectures.Erdos.Ms19FieldInterpolationAux.hasFiniteMulSupport_iSup_finitePlace
        (hlift_ne (pts i))) d
    have h2 := Conjectures.Erdos.Ms19FieldInterpolationAux.hasFiniteMulSupport_iSup_finitePlace
      (hlift_ne (f (pts i)))
    have hsub : Function.mulSupport (fun wv : NumberField.FinitePlace K =>
        (⨆ a : Fin 2, wv (lift (pts i) a)) ^ d * (⨆ a : Fin 2, wv (lift (f (pts i)) a))) ⊆
        Function.mulSupport (fun wv : NumberField.FinitePlace K =>
          (⨆ a : Fin 2, wv (lift (pts i) a)) ^ d) ∪
        Function.mulSupport (fun wv : NumberField.FinitePlace K =>
          ⨆ a : Fin 2, wv (lift (f (pts i)) a)) := by
      intro wv hwv
      by_contra hnot
      simp only [Set.mem_union, Function.mem_mulSupport, not_or, not_not] at hnot
      exact hwv (by dsimp only; rw [hnot.1, hnot.2, one_mul])
    exact (h1.union h2).subset hsub
  have hFin_prod :
      (∏ᶠ wv : NumberField.FinitePlace K, ⨆ k : Fin (s + 1), wv (b k)) ≤
        ∏ i : Fin s,
          ((∏ᶠ wv : NumberField.FinitePlace K, ⨆ a : Fin 2, wv (lift (pts i) a)) ^ d *
           (∏ᶠ wv : NumberField.FinitePlace K, ⨆ a : Fin 2, wv (lift (f (pts i)) a))) := by
    have hLHS_supp := Conjectures.Erdos.Ms19FieldInterpolationAux.hasFiniteMulSupport_iSup_finitePlace hb_ne
    have hRHS_supp := Conjectures.Erdos.Ms19FieldInterpolationAux.hasFiniteMulSupport_finset_prod
      Finset.univ (fun i (wv : NumberField.FinitePlace K) =>
        (⨆ a : Fin 2, wv (lift (pts i) a)) ^ d * (⨆ a : Fin 2, wv (lift (f (pts i)) a)))
      (fun i _ => hFin_supp_term i)
    calc (∏ᶠ wv : NumberField.FinitePlace K, ⨆ k : Fin (s + 1), wv (b k))
        ≤ ∏ᶠ wv : NumberField.FinitePlace K, ∏ i : Fin s,
            ((⨆ a : Fin 2, wv (lift (pts i) a)) ^ d *
             (⨆ a : Fin 2, wv (lift (f (pts i)) a))) :=
          finprod_le_finprod₀ hLHS_supp
            (fun wv => Real.iSup_nonneg_of_nonnegHomClass wv.val _)
            hRHS_supp hFin_place
      _ = ∏ i : Fin s, ∏ᶠ wv : NumberField.FinitePlace K,
            ((⨆ a : Fin 2, wv (lift (pts i) a)) ^ d *
             (⨆ a : Fin 2, wv (lift (f (pts i)) a))) :=
          Conjectures.Erdos.Ms19FieldInterpolationAux.finprod_finset_prod_eq Finset.univ _
            (fun i _ => hFin_supp_term i)
      _ = ∏ i : Fin s,
            ((∏ᶠ wv : NumberField.FinitePlace K, ⨆ a : Fin 2, wv (lift (pts i) a)) ^ d *
             (∏ᶠ wv : NumberField.FinitePlace K, ⨆ a : Fin 2, wv (lift (f (pts i)) a))) := by
          refine Finset.prod_congr rfl fun i _ => ?_
          have h1 := Conjectures.Erdos.Ms19FieldInterpolationAux.hasFiniteMulSupport_iSup_finitePlace
            (hlift_ne (pts i))
          have h2 := Conjectures.Erdos.Ms19FieldInterpolationAux.hasFiniteMulSupport_iSup_finitePlace
            (hlift_ne (f (pts i)))
          rw [finprod_mul_distrib
            (Conjectures.Erdos.Ms19FieldInterpolationAux.hasFiniteMulSupport_pow h1 d) h2,
            Conjectures.Erdos.Ms19FieldInterpolationAux.finprod_pow_eq h1 d]
  have hmul_bound : Height.mulHeight F ≤
      (s.factorial : ℝ) ^ (Module.finrank ℚ K) *
      ∏ i : Fin s,
        (Height.mulHeight (lift (pts i)) ^ d * Height.mulHeight (lift (f (pts i)))) := by
    rw [hmulH_eq, NumberField.mulHeight_eq hb_ne]
    have hA_nn : 0 ≤ ∏ wv : NumberField.InfinitePlace K, (⨆ k : Fin (s + 1), wv (b k)) ^ wv.mult :=
      Finset.prod_nonneg fun wv _ => pow_nonneg (Real.iSup_nonneg_of_nonnegHomClass wv.val _) _
    have hF_nn : 0 ≤ ∏ᶠ wv : NumberField.FinitePlace K, ⨆ k : Fin (s + 1), wv (b k) :=
      finprod_nonneg fun wv => Real.iSup_nonneg_of_nonnegHomClass wv.val _
    have hRHS_A_nn : 0 ≤ (s.factorial : ℝ) ^ (Module.finrank ℚ K) *
        ∏ i : Fin s,
          ((∏ wv : NumberField.InfinitePlace K, (⨆ a : Fin 2, wv (lift (pts i) a)) ^ wv.mult) ^ d *
           (∏ wv : NumberField.InfinitePlace K, (⨆ a : Fin 2, wv (lift (f (pts i)) a)) ^ wv.mult)) :=
      hA_nn.trans hArch_prod
    calc (∏ wv : NumberField.InfinitePlace K, (⨆ k : Fin (s + 1), wv (b k)) ^ wv.mult) *
          (∏ᶠ wv : NumberField.FinitePlace K, ⨆ k : Fin (s + 1), wv (b k))
        ≤ ((s.factorial : ℝ) ^ (Module.finrank ℚ K) *
            ∏ i : Fin s,
              ((∏ wv : NumberField.InfinitePlace K, (⨆ a : Fin 2, wv (lift (pts i) a)) ^ wv.mult) ^ d *
               (∏ wv : NumberField.InfinitePlace K, (⨆ a : Fin 2, wv (lift (f (pts i)) a)) ^ wv.mult))) *
          (∏ i : Fin s,
            ((∏ᶠ wv : NumberField.FinitePlace K, ⨆ a : Fin 2, wv (lift (pts i) a)) ^ d *
             (∏ᶠ wv : NumberField.FinitePlace K, ⨆ a : Fin 2, wv (lift (f (pts i)) a)))) :=
          mul_le_mul hArch_prod hFin_prod hF_nn hRHS_A_nn
      _ = (s.factorial : ℝ) ^ (Module.finrank ℚ K) *
          ∏ i : Fin s,
            (Height.mulHeight (lift (pts i)) ^ d * Height.mulHeight (lift (f (pts i)))) := by
          rw [mul_assoc, ← Finset.prod_mul_distrib]
          congr 1
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [NumberField.mulHeight_eq (hlift_ne (pts i)),
            NumberField.mulHeight_eq (hlift_ne (f (pts i))), mul_pow]
          ring
  have hlog_bound : Height.logHeight F ≤
      (∑ i : Fin s, ((d : ℝ) * Height.logHeight (lift (pts i)) +
        Height.logHeight (lift (f (pts i))))) +
      (Module.finrank ℚ K : ℝ) * Real.log (s.factorial : ℝ) := by
    have hfact_pos : (0 : ℝ) < (s.factorial : ℝ) := by positivity
    have hprod_pos : (0 : ℝ) < ∏ i : Fin s,
        (Height.mulHeight (lift (pts i)) ^ d * Height.mulHeight (lift (f (pts i)))) :=
      Finset.prod_pos fun i _ => mul_pos (pow_pos (Height.mulHeight_pos _) d)
        (Height.mulHeight_pos _)
    have hlog := Real.log_le_log (Height.mulHeight_pos F) hmul_bound
    rw [Real.log_mul (pow_ne_zero _ hfact_pos.ne') hprod_pos.ne', Real.log_pow,
      Real.log_prod (fun i _ => (mul_pos (pow_pos (Height.mulHeight_pos _) d)
        (Height.mulHeight_pos _)).ne')] at hlog
    have hsum_eq : (∑ i : Fin s,
        Real.log (Height.mulHeight (lift (pts i)) ^ d * Height.mulHeight (lift (f (pts i))))) =
        ∑ i : Fin s, ((d : ℝ) * Height.logHeight (lift (pts i)) +
          Height.logHeight (lift (f (pts i)))) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Real.log_mul (pow_ne_zero _ (Height.mulHeight_pos _).ne') (Height.mulHeight_pos _).ne',
        Real.log_pow]
      rfl
    rw [hsum_eq] at hlog
    change Real.log (Height.mulHeight F) ≤ _
    linarith
  have hfinrank_pos : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  have hsum_reindex : (∑ i : Fin s, ((d : ℝ) * Height.logHeight (lift (pts i)) +
      Height.logHeight (lift (f (pts i))))) =
      ∑ x ∈ S, ((d : ℝ) * Height.logHeight (lift x) + Height.logHeight (lift (f x))) := by
    rw [← Finset.sum_attach S]
    exact Equiv.sum_comp eS (fun x : S => (d : ℝ) * Height.logHeight (lift x.1) +
      Height.logHeight (lift (f x.1)))
  rw [hsum_reindex] at hlog_bound
  dsimp only [ht, h]
  rw [div_le_iff₀ hfinrank_pos]
  calc Height.logHeight F
      ≤ (∑ x ∈ S, ((d : ℝ) * Height.logHeight (lift x) + Height.logHeight (lift (f x)))) +
          (Module.finrank ℚ K : ℝ) * Real.log (s.factorial : ℝ) := hlog_bound
    _ = ((∑ x ∈ S, ((d : ℝ) * (Height.logHeight (lift x) / (Module.finrank ℚ K : ℝ)) +
          Height.logHeight (lift (f x)) / (Module.finrank ℚ K : ℝ))) +
          Real.log (s.factorial : ℝ)) * (Module.finrank ℚ K : ℝ) := by
        rw [add_mul, Finset.sum_mul, mul_comm (Real.log _)]
        congr 1
        refine Finset.sum_congr rfl fun x _ => ?_
        field_simp [hfinrank_pos.ne']
