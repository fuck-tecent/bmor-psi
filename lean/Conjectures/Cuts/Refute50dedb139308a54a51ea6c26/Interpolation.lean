import Conjectures.Cuts.Refute50dedb139308a54a51ea6c26.LogarithmicGap

section
/- A zero estimate for the product of the additive and multiplicative groups.
Translating the polynomial in its first coordinate preserves every column's
leading coefficient. The leading coefficient matrix is a scaled Vandermonde. -/
open Finset Polynomial Matrix
namespace LaurentTwoLog
variable {F : Type*} [Field F] {L : ℕ}

private theorem ZeroEstimate_coeff_det_columns (A : Matrix (Fin L) (Fin L) F[X])
    (d : Fin L → ℕ) (hn : ∀ i j, A i j ≠ 0)
    (hd : ∀ i j, (A i j).natDegree = d j) :
    A.det.coeff (∑ j, d j) = (Matrix.of fun i j => (A i j).leadingCoeff).det := by
  classical
  rw [Matrix.det_apply, finsetSum_coeff, Matrix.det_apply]
  apply Finset.sum_congr rfl
  intro g _
  rw [Polynomial.coeff_smul]
  congr 1
  have h : (∏ j, A (g j) j).natDegree = ∑ j, d j := by
    rw [natDegree_prod]
    · simp only [hd]
    · exact fun j _ => hn _ _
  rw [← h, ← leadingCoeff, leadingCoeff_prod]
  rfl

private theorem ZeroEstimate_degree_det_columns (A : Matrix (Fin L) (Fin L) F[X])
    (d : Fin L → ℕ) (hd : ∀ i j, (A i j).natDegree ≤ d j) :
    A.det.natDegree ≤ ∑ j, d j := by
  classical
  rw [Matrix.det_apply]
  apply natDegree_sum_le_of_forall_le
  intro g _
  exact (natDegree_smul_le _ _).trans ((natDegree_prod_le _ _).trans
    (Finset.sum_le_sum fun j _ => hd _ j))

/- A polynomial of initial degrees at most d and less than L cannot vanish
on every sum of two sets of points in Ga × Gm when the first set has L
distinct multiplicative coordinates and the second has more than Ld
distinct additive coordinates. -/
theorem additive_multiplicative_zero_estimate {ι : Type*} [Fintype ι]
    (d : ℕ) (x y : Fin L → F) (t u : ι → F)
    (hy : Function.Injective y) (hy0 : ∀ i, y i ≠ 0)
    (ht : Function.Injective t) (hu : ∀ j, u j ≠ 0)
    (hcard : L*d < Fintype.card ι)
    (p : Fin L → F[X]) (hdeg : ∀ j, (p j).natDegree ≤ d)
    (hvan : ∀ i k, ∑ j, (p j).eval (t k+x i) * (y i*u k)^j.val = 0) :
    ∀ j, p j = 0 := by
  classical
  by_contra! hn
  obtain ⟨z,hz⟩ := hn
  let q (j : Fin L) : F[X] := if p j = 0 then 1 else p j
  have hq (j) : q j ≠ 0 := by simp [q]; split <;> simp_all
  have hqd (j) : (q j).natDegree ≤ d := by
    by_cases h : p j = 0 <;> simp [q,h,hdeg]
  let A : Matrix (Fin L) (Fin L) F[X] := Matrix.of fun i j =>
    C (y i ^ j.val) * taylor (x i) (q j)
  have ha (i j) : A i j ≠ 0 := by
    change C _ * _ ≠ 0
    simp [hy0,hq]
  have hdegA (i j) : (A i j).natDegree = (q j).natDegree := by
    change (C _ * _).natDegree = _
    rw [natDegree_C_mul (pow_ne_zero _ (hy0 i))]
    exact natDegree_taylor _ _
  have hnz : A.det ≠ 0 := by
    intro he
    have hc := ZeroEstimate_coeff_det_columns A (fun j => (q j).natDegree) ha hdegA
    rw [he] at hc
    have hmat : (Matrix.of fun i j => (A i j).leadingCoeff) =
        Matrix.of (fun i j => (q j).leadingCoeff * Matrix.vandermonde y i j) := by
      ext i j
      simp [A, leadingCoeff_mul, mul_comm, Matrix.vandermonde_apply]
    rw [hmat, Matrix.det_mul_row (fun j => (q j).leadingCoeff) (Matrix.vandermonde y)] at hc
    have hprod : (∏ j, (q j).leadingCoeff) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ => leadingCoeff_ne_zero.mpr (hq j))
    exact (mul_ne_zero hprod (Matrix.det_vandermonde_ne_zero_iff.mpr hy)) (by simpa using hc.symm)
  apply hnz
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero A.det ht
  · intro k
    change (evalRingHom (t k)) A.det = 0
    rw [RingHom.map_det]
    by_contra h
    let w (j : Fin L) := if p j = 0 then (0 : F) else (u k)^j.val
    have hw : (A.map (evalRingHom (t k))).mulVec w = 0 := by
      funext i
      change ∑ j : Fin L, (evalRingHom (t k)) (A i j) * w j = (0 : F)
      rw [← hvan i k]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : p j = 0
      · simp [A,w,q,hj]
      · simp [A,w,q,hj,taylor_eval,mul_pow,mul_comm,mul_left_comm,mul_assoc]
    have zero := congrFun (Matrix.eq_zero_of_mulVec_eq_zero h hw) z
    simp [w,hz,hu] at zero
  · refine lt_of_le_of_lt ((ZeroEstimate_degree_det_columns A _ (fun i j => (hdegA i j).le)).trans ?_) hcard
    calc
      ∑ j, (q j).natDegree ≤ ∑ _j : Fin L, d := Finset.sum_le_sum fun j _ => hqd j
      _ = L*d := by simp

end LaurentTwoLog
end

section
open Finset Polynomial Matrix
namespace LaurentTwoLog

/- Express the Newton binomial basis over the rationals. -/
private noncomputable def BinomialRank_newtonCombination {K : ℕ} (c : Fin K → ℚ) : ℚ[X] :=
  ∑ j, C (c j / (j.val.factorial : ℚ)) * descPochhammer ℚ j.val

private theorem BinomialRank_newton_degree {K : ℕ} (c : Fin K → ℚ) :
    (BinomialRank_newtonCombination c).natDegree ≤ K-1 := by
  apply natDegree_sum_le_of_forall_le
  intro j _
  exact (natDegree_C_mul_le _ _).trans ((descPochhammer_natDegree ℚ j.val).le.trans (by omega))

private theorem BinomialRank_newton_eval {K : ℕ} (c : Fin K → ℚ) (n : ℕ) :
    (BinomialRank_newtonCombination c).eval (n : ℚ) = ∑ j, c j * (n.choose j.val : ℚ) := by
  simp only [BinomialRank_newtonCombination, eval_finsetSum, eval_mul, eval_C, Nat.cast_choose_eq_descPochhammer_div]
  apply Finset.sum_congr rfl
  intro j _
  ring

/- At 0,1,... the matrix of binomial coefficients is triangular with diagonal one. -/
private theorem BinomialRank_newton_injective {K : ℕ} (c : Fin K → ℚ) (h : BinomialRank_newtonCombination c = 0) :
    ∀ j, c j = 0 := by
  suffices hs : ∀ n, ∀ hn : n < K, c ⟨n,hn⟩ = 0 from fun j => hs j.val j.isLt
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    let z : Fin K := ⟨n,hn⟩
    have he := BinomialRank_newton_eval c n
    rw [h,eval_zero] at he
    have hs : (∑ j : Fin K, c j * (n.choose j.val : ℚ)) =
        c z * (n.choose z.val : ℚ) := by
      apply Finset.sum_eq_single z
      · intro j _ hne
        have hne' : j.val ≠ n := fun hj => hne (Fin.ext hj)
        rcases lt_or_gt_of_ne hne' with hj|hj
        · simp [ih j.val hj j.isLt]
        · simp [Nat.choose_eq_zero_of_lt hj]
      · simp
    rw [hs] at he
    simpa [z] using he.symm

/- Coefficient-vector form of the LMN rank estimate. The selected grids may
have arbitrary shapes. The first has distinct powers, the second distinct
linear arguments. Over their sum the binomial interpolation rows are independent. -/
theorem binomial_grid_coefficients {ι : Type*} [Fintype ι] {L K : ℕ}
    (x : Fin L → ℕ) (y : Fin L → ℚ) (t : ι → ℕ) (u : ι → ℚ)
    (hy : Function.Injective y) (hy0 : ∀ i, y i ≠ 0)
    (ht : Function.Injective t) (hu : ∀ j, u j ≠ 0)
    (hcard : L*(K-1) < Fintype.card ι) (c : Fin L → Fin K → ℚ)
    (h : ∀ i k, ∑ l, ∑ j, c l j * ((t k + x i).choose j.val : ℚ) *
                            (y i * u k)^l.val = 0) : ∀ l j, c l j = 0 := by
  have ht' : Function.Injective (fun k => (t k : ℚ)) :=
    ((Nat.cast_injective (R := ℚ)).comp ht)
  have hp := additive_multiplicative_zero_estimate (K-1) (fun i => (x i : ℚ)) y
    (fun k => (t k : ℚ)) u hy hy0 ht' hu hcard (fun l => BinomialRank_newtonCombination (c l))
    (fun l => BinomialRank_newton_degree _) (by
      intro i k
      simpa only [← Nat.cast_add, BinomialRank_newton_eval, Finset.sum_mul] using h i k)
  exact fun l => BinomialRank_newton_injective _ (hp l)

end LaurentTwoLog
end

section
open Matrix Set Submodule Module
namespace LaurentTwoLog

/- A full-row-rank matrix contains a nonsingular square minor using every row. -/
theorem select_nonsingular_minor {F m n : Type*} [Field F] [Fintype m] [DecidableEq m]
    [Fintype n] (A : Matrix m n F) (h : LinearIndependent F A.row) :
    ∃ g : m → n, Function.Injective g ∧ (A.submatrix id g).det ≠ 0 := by
  classical
  have hd : finrank F (span F (range A.col)) = Fintype.card m :=
    (rank_eq_finrank_span_cols A).symm.trans h.rank_matrix
  obtain ⟨f,hf,_,hli⟩ := exists_fun_fin_finrank_span_eq F (range A.col)
  let e := (Fintype.equivFin m).trans (finCongr hd.symm)
  choose i hi using hf
  let g (j : m) := i (e j)
  have hcol : (A.submatrix id g).col = f ∘ e := by
    funext j
    exact hi (e j)
  have hi' : LinearIndependent F (A.submatrix id g).col := by
    rw [hcol]
    exact hli.comp _ e.injective
  refine ⟨g,?_,?_⟩
  · intro j k eq
    apply hi'.injective
    funext a
    change A a (g j) = A a (g k)
    rw [eq]
  · have hu := Matrix.mulVec_injective_iff_isUnit.mp (Matrix.mulVec_injective_iff.mpr hi')
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero

end LaurentTwoLog
end

section
/-
# Lowest possible degree in Laurent's interpolation determinant

Formalizes the identical-row cancellation in the proof of Lemma 4 (M. Laurent,
Acta Arithmetica 133 (2008), pp. 332–333). The row function is arbitrary,
so the result applies to each row-scaled monomial in the Taylor expansion.
-/

namespace LaurentTwoLog

/- A set of (v) distinct nonnegative degrees has total at least `v.choose 2`. -/
theorem choose_card_le_sum (s : Finset ℕ) : s.card.choose 2 ≤ ∑ i ∈ s, i := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have hn : a ∉ s := fun h => (ha a h).false
    have hc : s.card ≤ a := by
      simpa using Finset.card_le_card (show s ⊆ Finset.range a from
        fun i hi => Finset.mem_range.mpr (ha i hi))
    rw [Finset.card_insert_of_notMem hn, Finset.sum_insert hn, Nat.choose_succ_succ,
      Nat.choose_one_right]
    simp only [show Nat.succ 1 = 2 from rfl]
    omega

/- If the scaled interpolation coefficient is nonzero, within each group of
rows with the same exponent label the Taylor degrees must be distinct. -/
theorem taylor_degree_of_det_ne_zero
    {ι κ R : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [CommRing R] (label : ι → κ) (degree : ι → ℕ)
    (scale : ι → R) (row : κ → ℕ → ι → R)
    (hd : (Matrix.of (fun i j => scale i * row (label i) (degree i) j)).det ≠ 0) :
    (∑ k, ((Finset.univ.filter (fun i => label i = k)).card.choose 2)) ≤ ∑ i, degree i := by
  classical
  let M : Matrix ι ι R := Matrix.of fun i j => row (label i) (degree i) j
  have hM : M.det ≠ 0 := by
    intro h
    exact hd (by rw [show (Matrix.of (fun i j => scale i * row (label i) (degree i) j)).det =
       (∏ i, scale i) * M.det from Matrix.det_mul_column scale M, h, mul_zero])
  rw [← Finset.sum_fiberwise Finset.univ label degree]
  apply Finset.sum_le_sum
  intro k _
  let S := Finset.univ.filter fun i => label i = k
  change S.card.choose 2 ≤ ∑ i ∈ S, degree i
  have hinj : Set.InjOn degree (S : Set ι) := by
    intro i hi j hj he
    by_contra hne
    have hlabel : label i = label j :=
      (Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm
    exact hM (Matrix.det_zero_of_row_eq hne (by
      funext u
      change row (label i) (degree i) u = row (label j) (degree j) u
      rw [hlabel,he]))
  have h := choose_card_le_sum (S.image degree)
  rwa [Finset.card_image_of_injOn hinj, Finset.sum_image hinj] at h

end LaurentTwoLog
end

section
/-
# The integer arithmetic in Laurent's interpolation minor

Common powers of the two integer bases divide each signed permutation term of
the minor. This includes the actual matrix in Laurent's 2008 proof by taking
the scalar coefficient to be the integral binomial factor.
-/

namespace LaurentTwoLog

/- The lower exponent bounds may be proved separately, without any
coprimality assumption on the two bases. -/
theorem pow_mul_pow_dvd_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ℤ) (e f : ℕ) (u v : ι → ι → ℕ) (c : ι → ι → ℤ)
    (he : ∀ π : Equiv.Perm ι, e ≤ ∑ i, u (π i) i)
    (hf : ∀ π : Equiv.Perm ι, f ≤ ∑ i, v (π i) i) :
    a ^ e * b ^ f ∣ (Matrix.of fun i j => c i j * (a ^ u i j * b ^ v i j)).det := by
  classical
  rw [Matrix.det_apply']
  apply Finset.dvd_sum
  intro π _
  apply dvd_mul_of_dvd_right
  simp only [Matrix.of_apply, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  exact dvd_mul_of_dvd_right (mul_dvd_mul (pow_dvd_pow a (he π)) (pow_dvd_pow b (hf π))) _

/- Absolute arithmetic lower bound for an actual nonzero binomial interpolation
minor of positive natural integer bases (including `2` and an odd integer). -/
theorem integer_minor_lower {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b b₁ b₂ e f : ℕ) (l k r s : ι → ℕ)
    (he : ∀ π : Equiv.Perm ι, e ≤ ∑ i, l (π i) * r i)
    (hf : ∀ π : Equiv.Perm ι, f ≤ ∑ i, l (π i) * s i)
    (h : (Matrix.of fun i j =>
         (((r j*b₂+s j*b₁).choose (k i) : ℕ) : ℤ) *
         ((a : ℤ) ^ (l i*r j) * (b : ℤ) ^ (l i*s j))).det ≠ 0) :
    (a : ℤ)^e * (b : ℤ)^f ≤ |(Matrix.of fun i j =>
         (((r j*b₂+s j*b₁).choose (k i) : ℕ) : ℤ) *
         ((a : ℤ) ^ (l i*r j) * (b : ℤ) ^ (l i*s j))).det| :=
  Int.le_abs_of_dvd h (pow_mul_pow_dvd_det _ _ _ _ _ _ _ he hf)

end LaurentTwoLog
end

section
/- # The centered exponent bound for Laurent's integer minor -/
open Finset
namespace LaurentTwoLog

/- Distinct labels with at most `K` occurrences per value have a lower bound
on their first LaurentExponent_moment, allowing initial occupation at the last value. -/
private theorem LaurentExponent_moment_aux (K : ℝ) (c : ℕ → ℝ) (hn : ∀ j, 0 ≤ c j)
    (hc : ∀ j, c j ≤ K) (L : ℕ) :
    (∑ j ∈ range L, c j)^2 ≤ K * (∑ j ∈ range L, c j) +
      2*K*(∑ j ∈ range L, (j:ℝ)*c j) := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hb : (∑ j ∈ range L, c j) ≤ (L:ℝ)*K := by
      calc
        _ ≤ ∑ _j ∈ range L, K := sum_le_sum (fun j _ => hc j)
        _ = _ := by simp
    simp only [sum_range_succ] at *
    nlinarith [mul_nonneg (sub_nonneg.mpr hb) (hn L),
      mul_nonneg (sub_nonneg.mpr (hc L)) (hn L)]

private theorem LaurentExponent_moment {ι : Type*} [DecidableEq ι] (U : Finset ι)
    (l : ι → ℕ) (K L : ℕ) (hl : ∀ i ∈ U, l i < L)
    (hK : ∀ j, (U.filter fun i => l i = j).card ≤ K) :
    (U.card:ℝ)^2 ≤ (K:ℝ)*U.card+2*K*(∑ i ∈ U, (l i:ℝ)) := by
  classical
  let c (j : ℕ) : ℝ := (U.filter fun i => l i = j).card
  have htotal : ∑ j ∈ range L, c j = (U.card:ℝ) := by
    dsimp [c]
    exact_mod_cast card_eq_sum_card_fiberwise (s := U) (t := range L) (f := l)
      (fun i hi => mem_range.mpr (hl i hi)) |>.symm
  have hfirst : ∑ j ∈ range L, (j:ℝ)*c j = ∑ i ∈ U, (l i:ℝ) := by
    rw [← sum_fiberwise_of_maps_to (s := U) (t := range L) (g := l)
      (fun i hi => mem_range.mpr (hl i hi)) (fun i => (l i : ℝ))]
    apply sum_congr rfl
    intro j _
    calc
      _ = ∑ _i ∈ U.filter (fun i => l i = j), (j:ℝ) := by simp [c,mul_comm]
      _ = _ := sum_congr rfl (fun i hi => by rw [(mem_filter.mp hi).2])
  have hh := LaurentExponent_moment_aux (K:ℝ) c (fun _ => Nat.cast_nonneg _) (fun j => by dsimp [c]; exact_mod_cast hK j) L
  rwa [htotal,hfirst] at hh

private theorem LaurentExponent_cubic_step (u v N S : ℝ) (hlo : 0 ≤ u-v) (hhi : u-v ≤ S) :
    2*((u-N/2)^3-(v-N/2)^3) ≤ 3*S*((u-N/2)^2+(v-N/2)^2) := by
  calc
    _ ≤ 3*(u-v)*((u-N/2)^2+(v-N/2)^2) := by
      nlinarith [mul_nonneg hlo (sq_nonneg (u-v))]
    _ ≤ _ := by gcongr

private theorem LaurentExponent_sum_step (f : ℕ → ℝ) (R : ℕ) :
    (∑ t ∈ range R, (f t-f (t+1))) = f 0-f R := by
  induction R with
  | zero => simp
  | succ R ih => rw [sum_range_succ, ih]; ring

/- The correction N³/(12S) follows by telescoping a cubic along the counts of
columns above successive levels, whose downward jumps are at most S. -/
private theorem LaurentExponent_tail_variance (u : ℕ → ℝ) (N S : ℝ) (R : ℕ)
    (hs : 0 < S) (h0 : u 0 = N) (hR : u R = 0)
    (hlo : ∀ t < R, 0 ≤ u t-u (t+1)) (hhi : ∀ t < R, u t-u (t+1) ≤ S) :
    (∑ t ∈ range R, (N*u (t+1)-(u (t+1))^2)) ≤
      (R:ℝ)*N^2/4 - N^3/(12*S) := by
  let P (t : ℕ) := N*u t - (u t)^2
  let F (t : ℕ) := (u t-N/2)^3
  have hsum := sum_le_sum (s := range R) (fun t ht => LaurentExponent_cubic_step (u t) (u (t+1)) N S
    (hlo t (mem_range.mp ht)) (hhi t (mem_range.mp ht)))
  have he : ∀ t, (u t-N/2)^2+(u (t+1)-N/2)^2 = N^2/2-(P t+P (t+1)) := by
    intro t; dsimp [P]; ring
  change ∑ t ∈ range R, 2*(F t-F (t+1)) ≤ _ at hsum
  simp_rw [he] at hsum
  rw [← mul_sum, LaurentExponent_sum_step, ← mul_sum, sum_sub_distrib, sum_add_distrib] at hsum
  have hbal := LaurentExponent_sum_step P R
  rw [sum_sub_distrib] at hbal
  have hP₀ : P 0 = 0 := by dsimp [P]; rw [h0]; ring
  have hPR : P R = 0 := by dsimp [P]; rw [hR]; ring
  rw [hP₀,hPR,sub_self,sub_eq_zero] at hbal
  rw [hbal] at hsum
  simp only [sum_const, card_range, nsmul_eq_mul, F, h0, hR] at hsum
  change (∑ t ∈ range R, P (t+1)) ≤ _
  field_simp [ne_of_gt hs] at *
  nlinarith

private theorem LaurentExponent_layer_sum {ι : Type*} [Fintype ι] (r : ι → ℕ)
    (R : ℕ) (hr : ∀ i, r i ≤ R) (w : ι → ℝ) :
    (∑ t ∈ range R, ∑ i ∈ univ.filter (fun i => t < r i), w i) =
        ∑ i, (r i:ℝ)*w i := by
  classical
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← sum_filter]
  have hset : (range R).filter (fun t => t < r i) = range (r i) := by
    ext t
    simp only [mem_filter, mem_range, and_iff_right_iff_imp]
    exact fun h => h.trans_le (hr i)
  simp [hset]

/- The sharp one-coordinate exponent estimate in Laurent's arithmetic bound.
The labels represent the (L) row levels, each appearing at most (K) times.
The column coordinates repeat at most (S) times in an (R)-wide grid. -/
theorem centered_exponent {ι : Type*} [Fintype ι] [DecidableEq ι]
    (l r : ι → ℕ) (K L R S : ℕ) (hcard : Fintype.card ι = K*L)
    (hK : 0 < K) (hS : 0 < S) (hl : ∀ i, l i < L) (hr : ∀ i, r i < R)
    (hrow : ∀ j, (univ.filter fun i => l i = j).card ≤ K)
    (hcol : ∀ j, (univ.filter fun i => r i = j).card ≤ S) :
    ((L:ℝ)-1)/2 * (∑ i, (r i:ℝ)) -
      ((L:ℝ)*R*(Fintype.card ι)/8 - (L:ℝ)*(Fintype.card ι)^2/(24*S)) ≤
      ∑ i, (l i:ℝ)*(r i:ℝ) := by
  classical
  let N : ℝ := Fintype.card ι
  let U (t : ℕ) := univ.filter fun i => t ≤ r i
  let u (t : ℕ) : ℝ := (U t).card
  let W (t : ℕ) : ℝ := ∑ i ∈ U t, (l i:ℝ)
  have hKL : N = (K:ℝ)*L := by dsimp [N]; exact_mod_cast hcard
  have h0 : u 0 = N := by simp [u,U,N]
  have hR : u R = 0 := by
    have he : U R = ∅ := filter_eq_empty_iff.mpr (fun i _ => (hr i).not_ge)
    simp [u,he]
  have hlo (t : ℕ) : 0 ≤ u t-u (t+1) := by
    apply sub_nonneg.mpr
    change ((U (t+1)).card:ℝ) ≤ (U t).card
    exact_mod_cast card_le_card (show U (t+1) ⊆ U t from fun i hi =>
      mem_filter.mpr ⟨mem_univ i, Nat.le_trans (Nat.le_succ _) (mem_filter.mp hi).2⟩)
  have hhi (t : ℕ) : u t-u (t+1) ≤ S := by
    have hh : U t ⊆ U (t+1) ∪ (univ.filter fun i => r i = t) := by
      intro i hi
      have h := (mem_filter.mp hi).2
      rcases eq_or_lt_of_le h with h|h
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ i,h.symm⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ i,h⟩)
    have hc := (card_le_card hh).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (hcol t) _))
    apply sub_le_iff_le_add.mpr
    change ((U t).card:ℝ) ≤ (S:ℝ)+(U (t+1)).card
    exact_mod_cast hc.trans_eq (Nat.add_comm _ _)
  have hbound (t : ℕ) :
         (K:ℝ)*((L:ℝ)-1)*u (t+1) - (2*K)*W (t+1) ≤ N*u (t+1)-(u (t+1))^2 := by
    have h := LaurentExponent_moment (U (t+1)) l K L (fun i _ => hl i)
      (fun j => (card_le_card (show (U (t+1)).filter (fun i => l i = j) ⊆
             univ.filter (fun i => l i = j) from
        fun i hi => mem_filter.mpr ⟨mem_univ i, (mem_filter.mp hi).2⟩)).trans (hrow j))
    change (u (t+1))^2 ≤ _ + _ * W (t+1) at h
    rw [hKL]
    change (u (t+1))^2 ≤ (K:ℝ)*u (t+1)+2*K*W (t+1) at h
    linarith only [h]
  have hm := sum_le_sum (s := range R) (fun t _ => hbound t)
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum] at hm
  have hv := LaurentExponent_tail_variance u N S R (by exact_mod_cast hS) h0 hR
    (fun t _ => hlo t) (fun t _ => hhi t)
  have hall := hm.trans hv
  have hi : (∑ t ∈ range R, u (t+1)) = ∑ i, (r i:ℝ) := by
    simpa [u,U] using LaurentExponent_layer_sum r R (fun i => (hr i).le) (fun _ => (1:ℝ))
  have hw : (∑ t ∈ range R, W (t+1)) = ∑ i, (l i:ℝ)*(r i:ℝ) := by
    simpa [W,U,mul_comm] using LaurentExponent_layer_sum r R (fun i => (hr i).le) (fun i => (l i:ℝ))
  rw [hi,hw] at hall
  change ((L:ℝ)-1)/2 * _ - ((L:ℝ)*R*N/8-(L:ℝ)*N^2/(24*S)) ≤ _
  have hid : 2*(K:ℝ)*((L:ℝ)*R*N/8-(L:ℝ)*N^2/(24*S)) =
      (R:ℝ)*N^2/4-N^3/(12*S) := by
    rw [hKL]
    ring
  rw [← hid] at hall
  apply le_of_mul_le_mul_left (a := 2*(K:ℝ)) _ (by positivity)
  linarith only [hall]

end LaurentTwoLog
end

section
/- # The arithmetic lower bound in Laurent 2008, Lemma 1, for integer bases -/

open Finset
namespace LaurentTwoLog

/- Laurent's unnormalized binomial interpolation minor. -/
def integerMinor {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b b₁ b₂ : ℕ) (l k r s : ι → ℕ) : ℤ :=
  (Matrix.of fun i j => (((r j*b₂+s j*b₁).choose (k i) : ℕ) : ℤ) *
         ((a:ℤ)^(l i*r j)*(b:ℤ)^(l i*s j))).det

/- `M-G` for one coordinate, equal to the central exponent minus Laurent's
grid correction `(1/4 - N/(12*R*S))*L*R*N/2`. -/
noncomputable def lowerExponent {ι : Type*} [Fintype ι] (L R S : ℕ) (r : ι → ℕ) : ℝ :=
  ((L:ℝ)-1)/2*(∑ i, (r i:ℝ)) -
    ((L:ℝ)*R*(Fintype.card ι)/8-(L:ℝ)*(Fintype.card ι)^2/(24*S))

private theorem LaurentIntegerLower_exponent_for_perm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (l r : ι → ℕ) (K L R S : ℕ) (hcard : Fintype.card ι = K*L)
    (hK : 0 < K) (hS : 0 < S) (hl : ∀ i, l i < L) (hr : ∀ i, r i < R)
    (hrow : ∀ j, (univ.filter fun i => l i = j).card ≤ K)
    (hcol : ∀ j, (univ.filter fun i => r i = j).card ≤ S)
    (π : Equiv.Perm ι) :
    ⌈lowerExponent L R S r⌉₊ ≤ ∑ i, l (π i)*r i := by
  classical
  have hp (j : ℕ) : (univ.filter fun i => l (π i)=j).card ≤ K := by
    have hh : (univ.filter (fun i => l (π i)=j)).image π = univ.filter (fun i => l i=j) := by
      ext x
      constructor
      · intro hx
        obtain ⟨z, hz, rfl⟩ := mem_image.mp hx
        exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).2⟩
      · intro hx
        apply mem_image.mpr
        refine ⟨π.symm x, mem_filter.mpr ⟨mem_univ _, ?_⟩, π.apply_symm_apply x⟩
        simpa using (mem_filter.mp hx).2
    have eq := congrArg Finset.card hh
    rw [card_image_of_injective _ π.injective] at eq
    exact eq.trans_le (hrow j)
  have h := centered_exponent (fun i => l (π i)) r K L R S hcard hK hS
      (fun i => hl (π i)) hr hp hcol
  apply Nat.ceil_le.mpr
  push_cast
  exact h

/- The full centered arithmetic lower bound for a nonzero binomial
interpolation minor with positive integer bases. Row multiplicities and the
two column-coordinate multiplicities are the ones supplied by Laurent's grid. -/
theorem integer_log_minor_lower {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b b₁ b₂ K L R S : ℕ) (l k r s : ι → ℕ)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hcard : Fintype.card ι = K*L)
    (hK : 0 < K) (hR : 0 < R) (hS : 0 < S)
    (hl : ∀ i, l i < L) (hr : ∀ i, r i < R) (hs : ∀ i, s i < S)
    (hrow : ∀ j, (univ.filter fun i => l i = j).card ≤ K)
    (hrcol : ∀ j, (univ.filter fun i => r i = j).card ≤ S)
    (hscol : ∀ j, (univ.filter fun i => s i = j).card ≤ R)
    (hdet : integerMinor a b b₁ b₂ l k r s ≠ 0) :
    lowerExponent L R S r * Real.log a + lowerExponent L S R s * Real.log b ≤
      Real.log |(integerMinor a b b₁ b₂ l k r s : ℝ)| := by
  let E := lowerExponent L R S r
  let F := lowerExponent L S R s
  have hd := integer_minor_lower a b b₁ b₂ ⌈E⌉₊ ⌈F⌉₊ l k r s
    (LaurentIntegerLower_exponent_for_perm l r K L R S hcard hK hS hl hr hrow hrcol)
    (LaurentIntegerLower_exponent_for_perm l s K L S R hcard hK hR hl hs hrow hscol) hdet
  change (a:ℤ)^⌈E⌉₊*(b:ℤ)^⌈F⌉₊ ≤ |integerMinor a b b₁ b₂ l k r s| at hd
  have hd' : (a:ℝ)^⌈E⌉₊*(b:ℝ)^⌈F⌉₊ ≤ |(integerMinor a b b₁ b₂ l k r s : ℝ)| := by
    exact_mod_cast hd
  have ha' : (1:ℝ) ≤ a := by exact_mod_cast ha
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb
  have ha₀ : (0:ℝ) < a := by linarith
  have hb₀ : (0:ℝ) < b := by linarith
  have hlog := Real.log_le_log (by positivity) hd'
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlog
  exact (add_le_add
    (mul_le_mul_of_nonneg_right (Nat.le_ceil E) (Real.log_nonneg ha'))
    (mul_le_mul_of_nonneg_right (Nat.le_ceil F) (Real.log_nonneg hb'))).trans hlog

theorem grid_fiber {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R S : ℕ} (P : ι → Fin R × Fin S) (hP : Function.Injective P) (j : ℕ) :
    (univ.filter fun i => (P i).1.val = j).card ≤ S := by
  classical
  let U := univ.filter fun i => (P i).1.val = j
  have hinj : Set.InjOn (fun i => (P i).2) (U : Set ι) := by
    intro x hx y hy e
    apply hP
    apply Prod.ext _ e
    exact Fin.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  change U.card ≤ S
  rw [← card_image_of_injOn hinj]
  simpa using (card_le_card (subset_univ (U.image fun i => (P i).2)))

/- Laurent's exact integer-base arithmetic lemma for a square minor cut from
the rectangular interpolation matrix. Distinct selected column pairs give
both coordinate caps. A bijection numbers all rows of the `L × K` grid. -/
theorem integer_grid_log_minor_lower {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b b₁ b₂ K L R S : ℕ) (row : ι ≃ Fin L × Fin K) (col : ι ↪ Fin R × Fin S)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hK : 0 < K) (hR : 0 < R) (hS : 0 < S)
    (hdet : integerMinor a b b₁ b₂ (fun i => (row i).1) (fun i => (row i).2)
      (fun i => (col i).1) (fun i => (col i).2) ≠ 0) :
    lowerExponent L R S (fun i => (col i).1) * Real.log a +
      lowerExponent L S R (fun i => (col i).2) * Real.log b ≤
        Real.log |(integerMinor a b b₁ b₂ (fun i => (row i).1) (fun i => (row i).2)
          (fun i => (col i).1) (fun i => (col i).2) : ℝ)| := by
  have hcard : Fintype.card ι = K*L := by
    simpa [Nat.mul_comm] using Fintype.card_congr row
  exact integer_log_minor_lower a b b₁ b₂ K L R S _ _ _ _ ha hb hcard hK hR hS
    (fun i => (row i).1.isLt) (fun i => (col i).1.isLt) (fun i => (col i).2.isLt)
    (grid_fiber row row.injective) (grid_fiber col col.injective)
    (grid_fiber (fun i => (col i).swap) (Prod.swap_injective.comp col.injective)) hdet

end LaurentTwoLog
end

section
/- # Existence of Laurent's integer interpolation minor
The two image-cardinality conditions are precisely those in Theorem 1.
All grid columns occur in the original rectangle, and every row occurs exactly once. -/
open Finset Matrix
namespace LaurentTwoLog
private abbrev InterpolationRank_Rect (r s : ℕ) := Fin r × Fin s

private theorem InterpolationRank_representatives {I A : Type*} [Fintype I] [DecidableEq A] (f : I → A)
    (v : (Finset.univ.image f : Finset A)) : ∃ i, f i = v.val := by
  simpa using (Finset.mem_image.mp v.property)

theorem integer_interpolation_minor (a b b₁ b₂ K L R₁ R₂ S₁ S₂ : ℕ)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (h₁ : L ≤ (univ.image (fun z : InterpolationRank_Rect R₁ S₁ => a^z.1.val*b^z.2.val)).card)
    (h₂ : L*(K-1) < (univ.image (fun z : InterpolationRank_Rect R₂ S₂ => z.1.val*b₂+z.2.val*b₁)).card) :
    ∃ col : InterpolationRank_Rect L K ↪ InterpolationRank_Rect (R₁+R₂-1) (S₁+S₂-1),
      integerMinor a b b₁ b₂ (fun i : InterpolationRank_Rect L K => i.1.val) (fun i => i.2.val)
        (fun i => (col i).1.val) (fun i => (col i).2.val) ≠ 0 := by
  classical
  let powerCoord (r s : ℕ) := a^r*b^s
  let addCoord (r s : ℕ) := r*b₂+s*b₁
  let y₁ (z : InterpolationRank_Rect R₁ S₁) := powerCoord z.1.val z.2.val
  let x₂ (z : InterpolationRank_Rect R₂ S₂) := addCoord z.1.val z.2.val
  let Y := univ.image y₁
  let T := univ.image x₂
  obtain ⟨e⟩ : Nonempty (Fin L ↪ Y) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Y,y₁,powerCoord] using h₁)
  choose first hfirst using InterpolationRank_representatives y₁
  choose second hsecond using InterpolationRank_representatives x₂
  let f (i : Fin L) : InterpolationRank_Rect R₁ S₁ := first (e i)
  let g (k : T) : InterpolationRank_Rect R₂ S₂ := second k
  let x (i : Fin L) := addCoord (f i).1.val (f i).2.val
  let y (i : Fin L) : ℚ := powerCoord (f i).1.val (f i).2.val
  let t (k : T) := addCoord (g k).1.val (g k).2.val
  let u (k : T) : ℚ := powerCoord (g k).1.val (g k).2.val
  let A : Matrix (InterpolationRank_Rect L K) (InterpolationRank_Rect (R₁+R₂-1) (S₁+S₂-1)) ℚ := Matrix.of fun i z =>
    ((addCoord z.1.val z.2.val).choose i.2.val : ℚ) *
      (powerCoord z.1.val z.2.val : ℚ)^i.1.val
  have hy (i : Fin L) : y i = ((e i).val : ℚ) := congrArg Nat.cast (hfirst (e i))
  have ht (k : T) : t k = k.val := hsecond k
  have hA : LinearIndependent ℚ A.row := by
    apply Fintype.linearIndependent_iff.mpr
    intro c h i
    have hz := binomial_grid_coefficients x y t u
      (fun i j h => e.injective (Subtype.ext (Nat.cast_injective (R := ℚ) (by simpa only [hy] using h))))
      (fun i => by simp [y,powerCoord,ha,hb]) (fun i j h => Subtype.ext (by simpa [ht] using h))
      (fun k => by simp [u,powerCoord,ha,hb]) (by simpa [T,x₂,addCoord] using h₂)
      (fun l j => c (l,j)) (by
        intro i k
        let z : InterpolationRank_Rect (R₁+R₂-1) (S₁+S₂-1) :=
          (⟨(f i).1.val + (g k).1.val, by have := (f i).1.isLt; have := (g k).1.isLt; omega⟩,
           ⟨(f i).2.val + (g k).2.val, by have := (f i).2.isLt; have := (g k).2.isLt; omega⟩)
        have hsum := congrFun h z
        simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
          Matrix.row_apply, A, Matrix.of_apply, Fintype.sum_prod_type] at hsum
        have hx : addCoord z.1.val z.2.val = t k + x i := by dsimp [z,t,x,addCoord]; ring
        have hv : (powerCoord z.1.val z.2.val : ℚ) = y i * u k := by
          dsimp [z,y,u,powerCoord]; push_cast; simp only [pow_add]; ring
        simpa only [hx,hv,mul_assoc] using hsum)
    exact hz i.1 i.2
  obtain ⟨col,hinj,hnz⟩ := select_nonsingular_minor A hA
  refine ⟨⟨col,hinj⟩,?_⟩
  intro he
  apply hnz
  have he' := congrArg (Int.castRingHom ℚ) he
  simp only [integerMinor, RingHom.map_det, map_zero] at he'
  convert he' using 1
  congr 1
  ext i j
  simp [A,addCoord,powerCoord,mul_pow,← pow_mul,submatrix_apply, mul_comm]

end LaurentTwoLog
end
