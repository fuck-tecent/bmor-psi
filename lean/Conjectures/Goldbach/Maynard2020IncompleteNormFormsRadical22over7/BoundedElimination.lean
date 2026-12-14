import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.TypeIIGeometry
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.MinorElimination
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.MinorParameterModel

/- Adapted for the range 3*k < n from Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.BoundedElimination (goldbach-proofs, commit 2089407, Apache-2.0). -/

namespace MaynardSylvester

open Finset Polynomial

variable {R K ι : Type*} [CommRing R] [Field K] {d : ℕ}

noncomputable def coeffMatrix (d : ℕ) (f : ι → R[X]) :
    Matrix (Fin (2*d)) (ι × Fin d) R :=
  Matrix.of fun r c => (f c.1 * X ^ c.2.val).coeff r.val

theorem coeffMatrix_apply (d : ℕ) (f : ι → R[X]) (r : Fin (2*d)) (c : ι × Fin d) :
    coeffMatrix d f r c = (f c.1 * X ^ c.2.val).coeff r.val := rfl

variable [Fintype ι]

theorem bounded_representation (hd : 0 < d) (f : ι → K[X])
    (hf : ∀ i, (f i).natDegree ≤ d) (hmax : ∃ i, (f i).natDegree = d)
    (hspan : Ideal.span (Set.range f) = ⊤) (g : K[X]) (hg : g.natDegree < 2*d) :
    ∃ u : ι → K[X], (∀ i, (u i).natDegree < d) ∧ ∑ i, u i * f i = g := by
  classical
  obtain ⟨i₀,he⟩ := hmax
  have hf₀ : f i₀ ≠ 0 := by
    intro hz
    rw [hz,natDegree_zero] at he
    omega
  obtain ⟨a,ha⟩ := Ideal.mem_span_range_iff_exists_fun.mp
    (show g ∈ Ideal.span (Set.range f) by rw [hspan]; exact Submodule.mem_top)
  let r : ι → K[X] := fun i => a i % f i₀
  let q := ∑ i, (a i / f i₀) * f i
  let s := ∑ i, r i * f i
  have hr (i : ι) : (r i).natDegree < d :=
    (natDegree_mod_lt (a i) (he.trans_ne hd.ne')).trans_eq he
  have hs : s.natDegree ≤ 2*d-1 := by
    apply natDegree_sum_le_of_forall_le
    intro i _
    exact natDegree_mul_le.trans (by have := hr i; have := hf i; omega)
  have hre : s + q * f i₀ = g := by
    dsimp only [s,q,r]
    rw [Finset.sum_mul, ← sum_add_distrib, ← ha]
    apply sum_congr rfl
    intro i _
    rw [mul_right_comm (a i / f i₀) (f i), ← add_mul, EuclideanDomain.mod_add_div']
  have hq : q.natDegree < d := by
    by_cases hzero : q = 0
    · simpa only [hzero,natDegree_zero] using hd
    have hdiff : g - s = q * f i₀ := by rw [← hre, add_sub_cancel_left]
    have hdeg := natDegree_sub_le g s
    rw [hdiff,natDegree_mul hzero hf₀,he] at hdeg
    omega
  refine ⟨fun i => r i + if i = i₀ then q else 0, fun i => ?_, ?_⟩
  · apply (natDegree_add_le _ _).trans_lt
    refine max_lt (hr i) ?_
    split
    · exact hq
    · simpa using hd
  · simp only [add_mul,ite_mul,zero_mul,sum_add_distrib,sum_ite_eq',mem_univ,↓reduceIte]
    exact hre

theorem coeffMatrix_mulVec (f u : ι → R[X]) (hu : ∀ i, (u i).natDegree < d) (r : Fin (2*d)) :
    (coeffMatrix d f).mulVec (fun c => (u c.1).coeff c.2.val) r =
      (∑ i, u i * f i).coeff r.val := by
  classical
  rw [Matrix.mulVec_apply,dotProduct,Fintype.sum_prod_type,finsetSum_coeff]
  apply sum_congr rfl
  intro i _
  have hrep : u i = ∑ j : Fin d, C ((u i).coeff j.val) * X ^ j.val := by
    exact ((u i).as_sum_range_C_mul_X_pow' (hu i)).trans
      (Fin.sum_univ_eq_sum_range (fun j => C ((u i).coeff j) * X ^ j) d).symm
  conv_rhs => rw [hrep,Finset.sum_mul,finsetSum_coeff]
  apply sum_congr rfl
  intro j _
  rw [Matrix.row_apply, coeffMatrix_apply, mul_assoc, coeff_C_mul, mul_comm (X ^ j.val), mul_comm]

theorem mulVec_surjective (hd : 0 < d) (f : ι → K[X])
    (hf : ∀ i, (f i).natDegree ≤ d) (hmax : ∃ i, (f i).natDegree = d)
    (hspan : Ideal.span (Set.range f) = ⊤) :
    Function.Surjective (coeffMatrix d f).mulVec := by
  intro y
  let g := (degreeLTEquiv K (2*d)).symm y
  have hg : g.val.natDegree < 2*d := by
    by_cases hz : g.val = 0
    · rw [hz,natDegree_zero]
      omega
    exact (natDegree_lt_iff_degree_lt hz).mpr (mem_degreeLT.mp g.property)
  obtain ⟨u,hu,he⟩ := bounded_representation hd f hf hmax hspan g.val hg
  refine ⟨fun c => (u c.1).coeff c.2.val,?_⟩
  funext r
  rw [coeffMatrix_mulVec f u hu,he]
  exact congrFun ((degreeLTEquiv K (2*d)).apply_symm_apply y) r

theorem independent_rows (hd : 0 < d) (f : ι → K[X])
    (hf : ∀ i, (f i).natDegree ≤ d) (hmax : ∃ i, (f i).natDegree = d)
    (hspan : Ideal.span (Set.range f) = ⊤) :
    LinearIndependent K (coeffMatrix d f).row := by
  have hr := Matrix.mulVec_surjective_iff_rank_eq_card.mp (mulVec_surjective hd f hf hmax hspan)
  rw [Matrix.rank_eq_finrank_span_row] at hr
  exact linearIndependent_iff_card_eq_finrank_span.mpr hr.symm

theorem exists_minor (hd : 0 < d) (f : ι → K[X])
    (hf : ∀ i, (f i).natDegree ≤ d) (hmax : ∃ i, (f i).natDegree = d)
    (hspan : Ideal.span (Set.range f) = ⊤) :
    ∃ c : Fin (2*d) ↪ (ι × Fin d), ((coeffMatrix d f).submatrix id c).det ≠ 0 :=
  (MaynardTypeIIGeometry.independent_rows_iff_minor _).mp (independent_rows hd f hf hmax hspan)

end MaynardSylvester

namespace MaynardSylvester

open Finset Polynomial

variable {σ ι : Type*}

theorem det_totalDegree_le {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α (MvPolynomial σ ℤ)) {d : ℕ} (ha : ∀ i j, (A i j).totalDegree ≤ d) :
    A.det.totalDegree ≤ Fintype.card α * d := by
  classical
  rw [Matrix.det_apply]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro π _
  rw [Units.smul_def]
  apply (MvPolynomial.totalDegree_smul_le (π.sign : ℤ) _).trans
  apply (MvPolynomial.totalDegree_finsetProd univ (fun i => A (π i) i)).trans
  simpa only [sum_const, card_univ, smul_eq_mul] using
    (sum_le_sum (s := univ) (fun i _ => ha (π i) i))

theorem det_eval_abs_le {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α (MvPolynomial σ ℤ)) (y : σ → ℤ) {H : ℤ}
    (ha : ∀ i j, |MvPolynomial.eval y (A i j)| ≤ H) :
    |MvPolynomial.eval y A.det| ≤ ((Fintype.card α).factorial : ℤ) * H ^ Fintype.card α := by
  let B := (MvPolynomial.eval y).mapMatrix A
  have hb (i j : α) : (AbsoluteValue.abs : AbsoluteValue ℤ ℤ) (B i j) ≤ H := ha i j
  rw [RingHom.map_det]
  simpa only [AbsoluteValue.abs_apply, nsmul_eq_mul] using Matrix.det_le hb

noncomputable def interpolationConstant (d : ℕ) : ℝ :=
  1 + ∑ j ∈ range (d+1), ∑ i ∈ range (d+1),
    |(Lagrange.basis (range (d+1)) (fun i : ℕ => (i : ℝ)) i).coeff j|

theorem interpolationConstant_pos (d : ℕ) : 0 < interpolationConstant d := by
  unfold interpolationConstant
  positivity

theorem coeff_le_of_samples {d : ℕ} (P : ℝ[X]) (hd : P.natDegree ≤ d) {H : ℝ} (hH : 0 ≤ H)
    (h : ∀ t : ℕ, t ≤ d → |P.eval (t:ℝ)| ≤ H) (j : ℕ) :
    |P.coeff j| ≤ interpolationConstant d * H := by
  classical
  by_cases hj : d < j
  · rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt hj),abs_zero]
    exact mul_nonneg (interpolationConstant_pos d).le hH
  let S := range (d+1)
  let v := fun t : ℕ => (t:ℝ)
  have hinj : Set.InjOn v S := (Nat.cast_injective (R:=ℝ)).injOn
  have hdeg : P.degree < (S.card:WithBot ℕ) := by
    apply lt_of_le_of_lt degree_le_natDegree
    rw [show S = range (d+1) from rfl, card_range]
    exact_mod_cast Nat.lt_succ_of_le hd
  let M := fun k : ℕ => ∑ i ∈ S, |(Lagrange.basis S v i).coeff k|
  have hM : M j ≤ interpolationConstant d := by
    have hMj := single_le_sum (f := M)
      (fun _ _ => sum_nonneg (fun _ _ => abs_nonneg _)) (show j ∈ S from mem_range.mpr (by omega))
    exact hMj.trans (le_add_of_nonneg_left zero_le_one)
  have he : P.coeff j = ∑ i ∈ S, P.eval (v i) * (Lagrange.basis S v i).coeff j := by
    have hh := congrArg (fun Q : ℝ[X] => Q.coeff j) (Lagrange.eq_interpolate hinj hdeg)
    simpa only [Lagrange.interpolate_apply,finsetSum_coeff,coeff_C_mul] using hh
  rw [he]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ i ∈ S, |(Lagrange.basis S v i).coeff j| * H := by
      apply sum_le_sum
      intro i hi
      rw [abs_mul,mul_comm]
      exact mul_le_mul_of_nonneg_left (h i (Nat.le_of_lt_succ (mem_range.mp hi))) (abs_nonneg _)
    _ = M j * H := (sum_mul S _ H).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hM hH

theorem integer_coeff_le_of_samples {d : ℕ} (P : ℤ[X]) (hd : P.natDegree ≤ d) {H : ℤ}
    (hH : 0 ≤ H) (h : ∀ t : ℕ, t ≤ d → |P.eval (t:ℤ)| ≤ H) (j : ℕ) :
    |P.coeff j| ≤ (⌈interpolationConstant d⌉₊:ℤ) * H := by
  let φ := Int.castRingHom ℝ
  have hh (t : ℕ) (ht : t ≤ d) : |(P.map φ).eval (t:ℝ)| ≤ (H:ℝ) := by
    have he : (P.map φ).eval (t:ℝ) = ((P.eval (t:ℤ):ℤ):ℝ) := by
      simpa only [φ,Int.coe_castRingHom,Int.cast_natCast] using
        (eval_map_apply (p:=P) φ (t:ℤ))
    rw [he]
    exact_mod_cast h t ht
  have hHr : (0:ℝ) ≤ H := by exact_mod_cast hH
  have hb := (coeff_le_of_samples (P.map φ) (natDegree_map_le.trans hd) hHr hh j).trans
    (mul_le_mul_of_nonneg_right (Nat.le_ceil _) hHr)
  rw [coeff_map] at hb
  change |((P.coeff j:ℤ):ℝ)| ≤ _ at hb
  exact_mod_cast hb

theorem specialized_coeff_le_of_samples {d : ℕ} (F : Polynomial (MvPolynomial σ ℤ))
    (y : σ → ℤ) (hd : F.natDegree ≤ d) {H : ℤ} (hH : 0 ≤ H)
    (h : ∀ t : ℕ, t ≤ d → |F.eval₂ (MvPolynomial.eval y) (t:ℤ)| ≤ H) (j : ℕ) :
    |MvPolynomial.eval y (F.coeff j)| ≤ (⌈interpolationConstant d⌉₊:ℤ) * H := by
  rw [← coeff_map]
  apply integer_coeff_le_of_samples _ (natDegree_map_le.trans hd) hH
  intro t ht
  rw [eval_map]
  exact h t ht

theorem minor_totalDegree_le (d : ℕ) (f : ι → Polynomial (MvPolynomial σ ℤ))
    (cols : Fin (2*d) → ι × Fin d) (hf : ∀ i j, ((f i).coeff j).totalDegree ≤ d) :
    ((coeffMatrix d f).submatrix id cols).det.totalDegree ≤ 2*d^2 := by
  have heq : 2*d^2 = Fintype.card (Fin (2*d)) * d := by rw [Fintype.card_fin]; ring
  rw [heq]
  apply det_totalDegree_le
  intro r c
  rw [Matrix.submatrix_apply, coeffMatrix_apply, coeff_mul_X_pow']
  split
  · exact hf _ _
  · simp

theorem minor_eval_abs_le (d : ℕ) (f : ι → Polynomial (MvPolynomial σ ℤ))
    (cols : Fin (2*d) → ι × Fin d) (y : σ → ℤ) {H : ℤ} (hH : 0 ≤ H)
    (hf : ∀ i j, |MvPolynomial.eval y ((f i).coeff j)| ≤ H) :
    |MvPolynomial.eval y ((coeffMatrix d f).submatrix id cols).det| ≤
      ((2*d).factorial:ℤ) * H^(2*d) := by
  have hentry (r c : Fin (2*d)) :
      |MvPolynomial.eval y (((coeffMatrix d f).submatrix id cols) r c)| ≤ H := by
    rw [Matrix.submatrix_apply, coeffMatrix_apply, coeff_mul_X_pow']
    split
    · exact hf _ _
    · simpa only [map_zero, abs_zero] using hH
  simpa only [Fintype.card_fin] using det_eval_abs_le _ y hentry

theorem minor_eval_abs_le_of_samples (d : ℕ) (f : ι → Polynomial (MvPolynomial σ ℤ))
    (cols : Fin (2*d) → ι × Fin d) (y : σ → ℤ) (hd : ∀ i, (f i).natDegree ≤ d)
    {H : ℤ} (hH : 0 ≤ H)
    (hf : ∀ i (t : ℕ), t ≤ d → |(f i).eval₂ (MvPolynomial.eval y) (t:ℤ)| ≤ H) :
    |MvPolynomial.eval y ((coeffMatrix d f).submatrix id cols).det| ≤
      ((2*d).factorial:ℤ) * ((⌈interpolationConstant d⌉₊:ℤ)*H)^(2*d) :=
  minor_eval_abs_le d f cols y (mul_nonneg (Nat.cast_nonneg _) hH)
    (fun i => specialized_coeff_le_of_samples (f i) y (hd i) hH (hf i))

theorem minor_eval_natAbs_le_of_samples (d : ℕ) (f : ι → Polynomial (MvPolynomial σ ℤ))
    (cols : Fin (2*d) → ι × Fin d) (y : σ → ℤ) (hd : ∀ i, (f i).natDegree ≤ d)
    {H : ℕ} (hf : ∀ i (t : ℕ), t ≤ d → ((f i).eval₂ (MvPolynomial.eval y) (t:ℤ)).natAbs ≤ H) :
    (MvPolynomial.eval y ((coeffMatrix d f).submatrix id cols).det).natAbs ≤
      (2*d).factorial * (⌈interpolationConstant d⌉₊*H)^(2*d) := by
  have hsample (i : ι) (t : ℕ) (ht : t ≤ d) :
      |(f i).eval₂ (MvPolynomial.eval y) (t:ℤ)| ≤ (H:ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast hf i t ht
  apply (Nat.cast_le (α:=ℤ)).mp
  simpa only [Int.natCast_natAbs,Nat.cast_mul,Nat.cast_pow] using
    minor_eval_abs_le_of_samples d f cols y hd (Nat.cast_nonneg _) hsample

end MaynardSylvester

namespace MaynardSylvester

open Polynomial Finset MaynardElimination

variable {R S ι : Type*} [CommRing R] [CommRing S] {d : ℕ}

theorem map_coeffMatrix (φ : R →+* S) (f : ι → R[X]) :
    (coeffMatrix d f).map φ = coeffMatrix d (fun i => (f i).map φ) := by
  ext r j
  simp only [Matrix.map_apply, coeffMatrix_apply, ← coeff_map, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X]

theorem minor_nonzero [Fintype ι] [IsDomain R] [NormalizedGCDMonoid R]
    (hd : 0 < d) (f : ι → R[X]) (hf : ∀ i, (f i).natDegree ≤ d)
    (hmax : ∃ i, (f i).natDegree = d)
    (hcommon : ∀ g : R[X], (∀ i, g ∣ f i) → g.natDegree = 0) :
    ∃ c : Fin (2*d) ↪ ι × Fin d, ((coeffMatrix d f).submatrix id c).det ≠ 0 := by
  classical
  let K := FractionRing R
  let φ := algebraMap R K
  have hi : Function.Injective φ := IsFractionRing.injective R K
  have hspan := span_top_over_fraction_field (K:=K) f hcommon
  obtain ⟨c,hc⟩ := exists_minor hd (fun i => (f i).map φ)
    (fun i => (natDegree_map_eq_of_injective hi (f i)).trans_le (hf i))
    (hmax.imp fun i h => (natDegree_map_eq_of_injective hi (f i)).trans h) hspan
  refine ⟨c,fun h => hc ?_⟩
  have hh := congrArg φ h
  rw [RingHom.map_det, map_zero] at hh
  rw [← map_coeffMatrix]
  exact hh

private theorem eval_column (φ : R →+* S) (t : S) (f : ι → R[X]) (hf : ∀ i, (f i).natDegree ≤ d)
    (c : ι × Fin d) :
    (∑ r : Fin (2*d), t^r.val * φ (coeffMatrix d f r c)) = (f c.1).eval₂ φ t * t^c.2.val := by
  have hdeg : (f c.1 * X ^ c.2.val).natDegree < 2*d :=
    (natDegree_mul_le ..).trans_lt
      ((Nat.add_le_add (hf c.1) (natDegree_X_pow_le _)).trans_lt (by omega))
  have he := eval₂_eq_sum_range' φ hdeg t
  rw [eval₂_mul,eval₂_pow,eval₂_X] at he
  rw [he, ← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun i _ => mul_comm _ _

theorem common_dvd_minor (hd : 0 < d) (f : ι → R[X]) (hf : ∀ i, (f i).natDegree ≤ d)
    (c : Fin (2*d) → ι × Fin d) (φ : R →+* S) (t a : S) (ha : ∀ i, a ∣ (f i).eval₂ φ t) :
    a ∣ φ ((coeffMatrix d f).submatrix id c).det := by
  classical
  let M := ((coeffMatrix d f).submatrix id c).map φ
  let u := fun i : Fin (2*d) => t^i.val
  have hu (j : Fin (2*d)) : a ∣ Matrix.vecMul u M j := by
    change a ∣ ∑ r : Fin (2*d), t^r.val * φ (coeffMatrix d f r (c j))
    rw [eval_column φ t f hf]
    exact dvd_mul_of_dvd_left (ha _) _
  let o : Fin (2*d) := ⟨0,by omega⟩
  have h : a ∣ Matrix.vecMul (Matrix.vecMul u M) M.adjugate o := by
    change a ∣ ∑ j, Matrix.vecMul u M j * M.adjugate j o
    exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_left (hu j) _
  rw [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one,
    Pi.smul_apply, smul_eq_mul, show u o = 1 from pow_zero _, mul_one] at h
  rw [RingHom.map_det]
  exact h

open MaynardMinorModel

theorem bounded_minor_certificate {n k m θ : ℕ} (hkn : k ≤ n) (hk : 0<k)
    (hm : 2*k < m) (hθ : 0 < θ) (v : Fin m → Fin n → ℤ) (hv : LinearIndependent ℤ v)
    (j : Params m) (w : Params m → ℤ) (hw : w j ≠ 0)
    (hmax : ∃ i, MvPolynomial.eval w (forms hkn θ v i) ≠ 0) :
    let f := fun i => linePolynomial j w (forms hkn θ v i)
    ∃ G : MvPolynomial {a // a ≠ j} ℤ, G ≠ 0 ∧ G.totalDegree ≤ 2*(2*k)^2 ∧
      (∀ (y : {a // a ≠ j} → ℤ) (t D : ℤ),
        (∀ i, D ∣ (f i).eval₂ (MvPolynomial.eval y) t) → D ∣ MvPolynomial.eval y G) ∧
      ∀ (y : {a // a ≠ j} → ℤ) (H : ℕ),
        (∀ i (t : ℕ), t ≤ 2*k → ((f i).eval₂ (MvPolynomial.eval y) (t:ℤ)).natAbs ≤ H) →
        (MvPolynomial.eval y G).natAbs ≤
          (2*(2*k)).factorial * (⌈interpolationConstant (2*k)⌉₊ * H)^(2*(2*k)) := by
  classical
  intro f
  let := Classical.arbitrary (NormalizedGCDMonoid (MvPolynomial {a // a ≠ j} ℤ))
  have hh (i : Cols k n) : (forms hkn θ v i).IsHomogeneous (2*k) :=
    minor_homogeneous hkn (θ:ℤ) v i
  have hd (i) : (f i).natDegree ≤ 2*k := linePolynomial_degree_le j w (hh i)
  have hm' : ∃ i, (f i).natDegree = 2*k := hmax.imp fun i h => linePolynomial_degree j w (hh i) h
  have hc : ∀ g, (∀ i, g ∣ f i) → g.natDegree = 0 :=
    minor_line_common_degree_zero hkn hm (by omega) (θ:ℤ) (by omega) v hv j w hw
  obtain ⟨c,hc⟩ := minor_nonzero (by omega : 0<2*k) f hd hm' hc
  refine ⟨_,hc,minor_totalDegree_le _ f c (fun i t =>
    (linePolynomial_coeff_degree j w (hh i) t).trans (Nat.sub_le ..)),?_,?_⟩
  · intro y t D h
    exact common_dvd_minor (by omega : 0<2*k) f hd c (MvPolynomial.eval y) t D h
  · intro y H h
    exact minor_eval_natAbs_le_of_samples _ f c y hd h

end MaynardSylvester
