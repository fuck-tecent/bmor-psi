import Mathlib
namespace BK
open Module NumberField Polynomial
open scoped NumberField

lemma irred (r : ℕ) (hp : r.Prime) (hr : 7 ≤ r) : Irreducible ((X : ℚ[X]) ^ r - C 5) := by
  apply irreducible_X_pow_sub_C_of_prime hp
  intro q hq
  have hq' := congrArg Rat.num hq
  rw [Rat.num_pow] at hq'
  norm_num at hq'
  have hn := congrArg Int.natAbs hq'
  norm_num [Int.natAbs_pow] at hn
  have hb : 2 ≤ q.num.natAbs := by
    by_contra! hh
    interval_cases h : q.num.natAbs <;> simp [hp.ne_zero] at hn
  have hbad : 2^7 ≤ q.num.natAbs ^ r := by gcongr; omega
  norm_num [hn] at hbad

lemma mindvd {E : Type} [Field E] [Algebra ℚ E] [FiniteDimensional ℚ E]
    (x : E) : (minpoly ℚ x).natDegree ∣ finrank ℚ E := by
  rw [← IntermediateField.adjoin.finrank (IsIntegral.of_finite ℚ x),
    ← finrank_mul_finrank ℚ (IntermediateField.adjoin ℚ {x}) E]
  exact dvd_mul_right _ _

lemma low1 {E : Type} [Field E] [Algebra ℚ E] [FiniteDimensional ℚ E]
    {r : ℕ} (hp : r.Prime) (hr : 7 ≤ r) (a b : Bool)
    {z x u t : E} (hz : IsPrimitiveRoot z r) (hx : x^r = 5)
    (hu : IsPrimitiveRoot u (if a then 3 else 1)) (ht : IsPrimitiveRoot t (if b then 5 else 1)) :
    r * (r-1) * (if a then 2 else 1) * (if b then 4 else 1) ≤ finrank ℚ E := by
  let A : ℕ := if a then 3 else 1
  let B : ℕ := if b then 5 else 1
  let T : ℕ := if a then 2 else 1
  let S : ℕ := if b then 4 else 1
  have hat : A.totient = T := by cases a <;> decide
  have hbt : B.totient = S := by cases b <;> decide
  have ha : 0 < A := by cases a <;> decide
  have hb : 0 < B := by cases b <;> decide
  have small (n : ℕ) (hn : 0 < n ∧ n ≤ 5) : r.Coprime n :=
    hp.coprime_iff_not_dvd.mpr fun h => by have := Nat.le_of_dvd hn.1 h; omega
  have ca : r.Coprime A := small _ (by cases a <;> decide)
  have cb : (r*A).Coprime B := (small B (by cases b <;> decide)).mul_left
    (by cases a <;> cases b <;> decide)
  have cr : r.Coprime (r-1) := hp.coprime_iff_not_dvd.mpr fun h => by
    have := Nat.le_of_dvd (by omega : 0 < r-1) h
    omega
  have cop : r.Coprime ((r-1)*T*S) :=
    (cr.mul_right (small T (by cases a <;> decide))).mul_right (small S (by cases b <;> decide))
  have h1 := hz.pow_mul_pow_lcm hu hp.ne_zero ha.ne'
  rw [ca.lcm_eq_mul] at h1
  have h2 := h1.pow_mul_pow_lcm ht (Nat.mul_pos hp.pos ha).ne' hb.ne'
  rw [cb.lcm_eq_mul] at h2
  have hm : 0 < r*A*B := Nat.mul_pos (Nat.mul_pos hp.pos ha) hb
  have : NeZero ((r*A*B : ℕ) : ℚ) := ⟨by exact_mod_cast hm.ne'⟩
  have hcyc : (r-1)*T*S ∣ finrank ℚ E := by
    rw [← hat, ← hbt, ← Nat.totient_prime hp, ← Nat.totient_mul ca, ← Nat.totient_mul cb,
        ← natDegree_cyclotomic _ ℚ,
        h2.minpoly_eq_cyclotomic_of_irreducible (cyclotomic.irreducible_rat hm)]
    exact mindvd _
  have hxd := mindvd x
  rw [← minpoly.eq_of_irreducible_of_monic (irred r hp hr)
    (by simp [hx]) (monic_X_pow_sub_C 5 hp.ne_zero), natDegree_X_pow_sub_C] at hxd
  simpa only [← mul_assoc] using Nat.le_of_dvd (finrank_pos : 0 < finrank ℚ E)
    (cop.mul_dvd_of_dvd_of_dvd hxd hcyc)

lemma lower {F : Type} [Field F] [NumberField F] [Algebra F ℂ]
    {r : ℕ} (hp : r.Prime) (hr : 7 ≤ r) (a b : Bool)
    {z x u v : F} {w : ℂ} (hz : IsPrimitiveRoot z r) (hx : x^r = 5)
    (hu : IsPrimitiveRoot u (if a then 3 else 1)) (hw : IsPrimitiveRoot w 5)
    (hv : algebraMap F ℂ v = if b then 1+2*(w+w⁻¹) else 1) :
    r * (r-1) * (if a then 2 else 1) * (if b then 2 else 1) ≤ finrank ℚ F := by
  cases b
  · exact low1 hp hr a false hz hx hu (t := 1) (by simp)
  simp only [ite_true] at hv ⊢
  let s := (v - 1) / 2
  have hs : algebraMap F ℂ s = w+w⁻¹ := by
    simp only [s, map_div₀, map_sub, map_one, map_ofNat, hv]
    ring
  let q : F[X] := X^2 - C s * X + 1
  have hdeg : q.natDegree = 2 := by dsimp [q]; compute_degree <;> norm_num
  have hmon : q.Monic := by
    change q.coeff q.natDegree = 1
    rw [hdeg]
    simp [q, coeff_X_pow, coeff_one]
  have he : aeval w q = 0 := by
    simp only [q, map_add, map_sub, map_mul, map_pow, map_one, aeval_X, aeval_C, hs]
    rw [show w^2 - (w+w⁻¹)*w + 1 = 1 - w*w⁻¹ by ring, mul_inv_cancel₀ (hw.ne_zero (by decide)), sub_self]
  have ht : IsIntegral F w := ⟨q,hmon,he⟩
  let E := IntermediateField.adjoin F ({w} : Set ℂ)
  let : FiniteDimensional F E := IntermediateField.adjoin.finiteDimensional ht
  let : FiniteDimensional ℚ E := FiniteDimensional.trans ℚ F E
  have hEd : finrank F E ≤ 2 := by
    rw [show finrank F E = (minpoly F w).natDegree from IntermediateField.adjoin.finrank ht, ← hdeg]
    exact natDegree_le_of_dvd (minpoly.dvd F w he) hmon.ne_zero
  let t : E := ⟨w, IntermediateField.subset_adjoin F _ (Set.mem_singleton w)⟩
  have hte : IsPrimitiveRoot t 5 :=
    ⟨Subtype.ext hw.pow_eq_one, fun n hn => hw.dvd_of_pow_eq_one n (congrArg Subtype.val hn)⟩
  have hd := low1 hp hr a true (hz.map_of_injective (algebraMap F E).injective)
    (x := algebraMap F E x) (by rw [← map_pow, hx, map_ofNat])
    (hu.map_of_injective (algebraMap F E).injective) hte
  rw [← finrank_mul_finrank ℚ F E] at hd
  have h := hd.trans (Nat.mul_le_mul_left (finrank ℚ F) hEd)
  simp only [ite_true] at h
  omega

lemma rootmem {E : Type} [Field E] [Algebra ℚ E] [CharZero E]
    (T : Subalgebra ℚ E) {n m : ℕ} [NeZero n] [NeZero m] (d : ℚ)
    {z x u v y : E} (hz : IsPrimitiveRoot z n) (hx : x ^ n = 5)
    (hu : IsPrimitiveRoot u m) (hv : v ^ 2 = algebraMap ℚ E d)
    (hzT : z ∈ T) (hxT : x ∈ T) (huT : u ∈ T) (hvT : v ∈ T)
    (hy : (((y ^ n - 1) * (y ^ n - 5)) * (y ^ m - 1)) *
      (y ^ 2 - algebraMap ℚ E d) = 0) : y ∈ T := by
  simp only [mul_eq_zero, sub_eq_zero] at hy
  rcases hy with ((h | h) | h) | h
  · obtain ⟨i, _, hi⟩ := hz.eq_pow_of_pow_eq_one h
    exact hi ▸ T.pow_mem hzT i
  · have hx0 : x ≠ 0 := by
      intro hh
      rw [hh, zero_pow (NeZero.ne n)] at hx
      norm_num at hx
    have hq : (y / x) ^ n = 1 := by rw [div_pow, h, hx]; norm_num
    obtain ⟨i, _, hi⟩ := hz.eq_pow_of_pow_eq_one hq
    rw [(div_eq_iff hx0).mp hi.symm]
    exact T.mul_mem (T.pow_mem hzT _) hxT
  · obtain ⟨i, _, hi⟩ := hu.eq_pow_of_pow_eq_one h
    exact hi ▸ T.pow_mem huT i
  · rcases eq_or_eq_neg_of_sq_eq_sq _ _ (h.trans hv.symm) with h | h
    · exact h.symm ▸ hvT
    · rw [h]; exact T.neg_mem hvT

lemma fifth {E : Type} [Field E] (w : E) (hw : IsPrimitiveRoot w 5) :
    (1 + 2 * (w + w⁻¹)) ^ 2 = 5 := by
  have hw0 := hw.ne_zero (by decide)
  have hw1 := hw.ne_one (by decide)
  have hmul : (w - 1) * (w^4 + w^3 + w^2 + w + 1) = 0 := by
    linear_combination hw.pow_eq_one
  have hsum := (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hw1)
  field_simp
  linear_combination 4 * hsum

theorem build (r : ℕ) (hr : r.Prime) (hr7 : 7 ≤ r) (a b : Bool) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsGalois ℚ K) (z x u v : K),
      IsPrimitiveRoot z r ∧ x ^ r = 5 ∧
      IsPrimitiveRoot u (if a then 3 else 1 : ℕ) ∧ v ^ 2 = (if b then 5 else 1) ∧
      Algebra.adjoin ℚ ({z,x,u,v} : Set K) = ⊤ ∧
      r * (r-1) * (if a then 2 else 1) * (if b then 2 else 1) ≤ finrank ℚ K := by
  classical
  let m : ℕ := if a then 3 else 1
  let d : ℚ := if b then 5 else 1
  have hm : m ≠ 0 := by cases a <;> norm_num [m]
  let : NeZero m := ⟨hm⟩
  let : NeZero r := ⟨hr.ne_zero⟩
  obtain ⟨z, hz⟩ : ∃ z : ℂ, IsPrimitiveRoot z r := ⟨_, Complex.isPrimitiveRoot_exp r hr.ne_zero⟩
  obtain ⟨u, hu⟩ : ∃ u : ℂ, IsPrimitiveRoot u m := ⟨_, Complex.isPrimitiveRoot_exp m hm⟩
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (5 : ℂ) hr.pos
  obtain ⟨w, hw⟩ : ∃ w : ℂ, IsPrimitiveRoot w 5 := ⟨_, Complex.isPrimitiveRoot_exp 5 (by decide)⟩
  let v := if b then 1 + 2 * (w + w⁻¹) else 1
  have hv : v ^ 2 = algebraMap ℚ ℂ d := by cases b <;> simp [d, v, fifth w hw]
  let P : ℚ[X] := (X ^ r - C 1) * (X ^ r - C 5) * (X ^ m - C 1) * (X ^ 2 - C d)
  have hP : P ≠ 0 :=
    (((monic_X_pow_sub_C 1 hr.ne_zero).mul (monic_X_pow_sub_C 5 hr.ne_zero)).mul
      (monic_X_pow_sub_C 1 hm) |>.mul (monic_X_pow_sub_C d (by decide : 2 ≠ 0))).ne_zero
  let s : Set ℂ := {z,x,u,v}
  let F := IntermediateField.adjoin ℚ s
  have hzF : z ∈ F := IntermediateField.subset_adjoin ℚ s (by simp [s])
  have hxF : x ∈ F := IntermediateField.subset_adjoin ℚ s (by simp [s])
  have huF : u ∈ F := IntermediateField.subset_adjoin ℚ s (by simp [s])
  have hvF : v ∈ F := IntermediateField.subset_adjoin ℚ s (by simp [s])
  have eqF : IntermediateField.adjoin ℚ (P.rootSet ℂ) = F := by
    apply le_antisymm
    · apply IntermediateField.adjoin_le_iff.mpr
      intro y hy
      apply rootmem F.toSubalgebra d hz hx hu hv hzF hxF huF hvF
      simpa [P] using (mem_rootSet.mp hy).2
    · apply IntermediateField.adjoin_le_iff.mpr
      intro y hy
      apply IntermediateField.subset_adjoin
      rw [mem_rootSet_of_ne hP]
      simp only [s, Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl | rfl <;> simp [P, hz.pow_eq_one, hx, hu.pow_eq_one, hv]
  let : IsSplittingField ℚ F P := by
    rw [← eqF]
    exact IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  let : FiniteDimensional ℚ F := IsSplittingField.finiteDimensional F P
  let : Normal ℚ F := Normal.of_isSplittingField P
  let : IsGalois ℚ F := ⟨⟩
  let : NumberField F := ⟨⟩
  let z' : F := ⟨z,hzF⟩
  let x' : F := ⟨x,hxF⟩
  let u' : F := ⟨u,huF⟩
  let v' : F := ⟨v,hvF⟩
  have hz' : IsPrimitiveRoot z' r :=
    ⟨Subtype.ext hz.pow_eq_one, fun j hj => hz.dvd_of_pow_eq_one j (congrArg Subtype.val hj)⟩
  have hu' : IsPrimitiveRoot u' m :=
    ⟨Subtype.ext hu.pow_eq_one, fun j hj => hu.dvd_of_pow_eq_one j (congrArg Subtype.val hj)⟩
  have hx' : x' ^ r = 5 := Subtype.ext hx
  have hv' : v' ^ 2 = algebraMap ℚ F d := Subtype.ext hv
  have hg : Algebra.adjoin ℚ ({z',x',u',v'} : Set F) = ⊤ := by
    apply top_unique
    rw [← IsSplittingField.adjoin_rootSet (K := ℚ) (L := F) P]
    apply Algebra.adjoin_le
    intro y hy
    let T := Algebra.adjoin ℚ ({z',x',u',v'} : Set F)
    have hzT : z' ∈ T := Algebra.subset_adjoin (by simp)
    have hxT : x' ∈ T := Algebra.subset_adjoin (by simp)
    have huT : u' ∈ T := Algebra.subset_adjoin (by simp)
    have hvT : v' ∈ T := Algebra.subset_adjoin (by simp)
    apply rootmem T d hz' hx' hu' hv' hzT hxT huT hvT
    simpa [P] using (mem_rootSet.mp hy).2
  refine ⟨F, inferInstance, inferInstance, inferInstance, z', x', u', v', hz', hx', hu', ?_, hg, lower hr hr7 a b hz' hx' hu' (v := v') hw rfl⟩
  cases b <;> simpa [d] using hv'

open scoped Matrix Pointwise
lemma bound (K : Type) [Field K] [NumberField K]
    (s : Module.Free.ChooseBasisIndex ℤ (𝓞 K) → K)
    (hs : LinearIndependent ℚ s) (hi : ∀ i, IsIntegral ℤ (s i))
    (hb : ∀ (σ : K →ₐ[ℚ] ℂ) i, ‖σ (s i)‖ ≤ 25) :
    |(NumberField.discr K : ℝ)| ≤
      ((finrank ℚ K : ℝ) * 25) ^ (2 * finrank ℚ K) := by
  classical
  let I := Module.Free.ChooseBasisIndex ℤ (𝓞 K)
  let n := finrank ℚ K
  have hcard : Fintype.card I = n := (finrank_eq_card_basis (integralBasis K)).symm
  let P : Matrix I I ℤ := fun i j => (RingOfIntegers.basis K).repr ⟨s i, hi i⟩ j
  let Q : Matrix I I ℚ := P.map (algebraMap ℤ ℚ)
  let B := integralBasis K
  have hv : Q.map (algebraMap ℚ K) *ᵥ (B : I → K) = s := by
    funext i
    change (∑ j, algebraMap ℚ K (algebraMap ℤ ℚ (P i j)) * B j) = s i
    calc
      _ = ∑ j, B.repr (s i) j • B j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Algebra.smul_def]
        exact congrArg (fun c : ℚ => algebraMap ℚ K c * B j)
          (integralBasis_repr_apply K ⟨s i, hi i⟩ j).symm
      _ = _ := B.sum_repr (s i)
  have hc : Algebra.discr ℚ s = (P.det : ℚ) ^ 2 * (NumberField.discr K : ℚ) := by
    rw [NumberField.coe_discr, ← hv, Algebra.discr_of_matrix_mulVec]
    have he : Q.det = (P.det : ℚ) := by
      exact ((algebraMap ℤ ℚ).map_det P).symm
    rw [he]
  let S : Module.Basis I ℚ K := Module.Basis.mk hs
    (hs.span_eq_top_of_card_eq_finrank hcard).ge
  have hS : (S : I → K) = s := Module.Basis.coe_mk _ _
  have hd : Algebra.discr ℚ s ≠ 0 := by
    rw [← hS]
    exact Algebra.discr_not_zero_of_basis ℚ S
  have hp : P.det ≠ 0 := by
    intro h
    exact hd (by rw [hc, h]; simp)
  have hpabs : (1 : ℤ) ≤ |P.det| := by
    rcases le_total 0 P.det with h | h
    · rw [abs_of_nonneg h]; omega
    · rw [abs_of_nonpos h]; omega
  have hpR : (1 : ℝ) ≤ |(P.det : ℝ)| := by exact_mod_cast hpabs
  have hp2 : (1 : ℝ) ≤ (P.det : ℝ) ^ 2 := by
    simpa using one_le_pow₀ hpR (n := 2)
  have hcR : (Algebra.discr ℚ s : ℝ) = (P.det : ℝ)^2 * (NumberField.discr K : ℝ) := by
    rw [hc]; push_cast; rfl
  let e : I ≃ (K →ₐ[ℚ] ℂ) := Fintype.equivOfCardEq
    (hcard.trans (AlgHom.card ℚ K ℂ).symm)
  let A := Algebra.embeddingsMatrixReindex ℚ ℂ s e
  have hA : ∀ i j, ‖A i j‖ ≤ 25 := fun i j => hb (e j) i
  have hdet : ‖A.det‖ ≤ ((n : ℝ) * 25) ^ n := by
    refine (Matrix.det_le (A := A) (abv := NormedField.toAbsoluteValue ℂ) hA).trans ?_
    rw [hcard, nsmul_eq_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le_pow n) (by positivity)
  calc
    |(NumberField.discr K : ℝ)| ≤ (P.det : ℝ)^2 * |(NumberField.discr K : ℝ)| :=
      le_mul_of_one_le_left (abs_nonneg _) hp2
    _ = |(Algebra.discr ℚ s : ℝ)| := by
      rw [hcR, abs_mul, abs_of_nonneg (sq_nonneg (P.det : ℝ))]
    _ = ‖algebraMap ℚ ℂ (Algebra.discr ℚ s)‖ := by
      change _ = ‖((Algebra.discr ℚ s : ℚ) : ℂ)‖
      rw [← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]
    _ = ‖A.det‖^2 := by
      rw [Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ s e, norm_pow]
    _ ≤ _ := by
      rw [mul_comm 2, pow_mul]
      exact pow_le_pow_left₀ (norm_nonneg _) hdet 2

variable {K : Type} [Field K] [NumberField K]
def Good (s : Set K) (d : ℕ) (B : ℝ) : Prop :=
  ∃ w : Fin d → K, Submodule.span ℚ (Set.range w) = (Algebra.adjoin ℚ s).toSubmodule ∧
    (∀ i, IsIntegral ℤ (w i)) ∧ ∀ (σ : K →ₐ[ℚ] ℂ) i, ‖σ (w i)‖ ≤ B

lemma join {s t : Set K} {d e : ℕ} {B C : ℝ} (h : Good s d B) (h' : Good t e C) :
    Good (s ∪ t) (d*e) (B*C) := by
  obtain ⟨w,hw,iw,bw⟩ := h
  obtain ⟨y,hy,iy,by'⟩ := h'
  let E := finProdFinEquiv (m := d) (n := e)
  refine ⟨fun i => w (E.symm i).1 * y (E.symm i).2, ?_, fun i => (iw _).mul (iy _), ?_⟩
  · rw [Algebra.adjoin_union, ← Subalgebra.mul_toSubmodule, ← hw, ← hy, Submodule.span_mul_span]
    congr 1
    ext a
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨_, ⟨_,rfl⟩, _, ⟨_,rfl⟩, rfl⟩
    · rintro ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩
      exact ⟨E (i,j), by simp⟩
  · intro σ i
    rw [map_mul, norm_mul]
    exact mul_le_mul (bw σ _) (by' σ _) (norm_nonneg _) ((norm_nonneg _).trans (bw σ (E.symm i).1))

lemma good1 {x : K} {f : ℚ[X]} {d : ℕ} {B : ℝ}
    (h : f.Monic) (hx : aeval x f = 0) (hd : f.natDegree = d)
    (hi : IsIntegral ℤ x) (hb : ∀ (σ : K →ₐ[ℚ] ℂ) i, i < d → ‖σ x‖ ^ i ≤ B) :
    Good {x} d B := by
  classical
  refine ⟨fun i => x ^ i.val, ?_, fun i => hi.pow _, fun σ i => ?_⟩
  · rw [← Submodule.span_range_natDegree_eq_adjoin h hx, hd]
    congr 1
    ext a
    simp [Fin.exists_iff]
  · rw [map_pow, norm_pow]
    exact hb _ _ i.isLt

lemma goodRoot {n : ℕ} (hn : 0 < n) {x : K} (h : IsPrimitiveRoot x n) :
    Good {x} n.totient 1 := by
  have : NeZero (n : ℚ) := ⟨by exact_mod_cast hn.ne'⟩
  refine good1 (cyclotomic.monic n ℚ) ?_ (natDegree_cyclotomic n ℚ) (h.isIntegral hn) ?_
  · rw [h.minpoly_eq_cyclotomic_of_irreducible (cyclotomic.irreducible_rat hn), minpoly.aeval]
  · intro σ i _
    have h1 : ‖σ x‖ ^ n = 1 := by rw [← norm_pow, ← map_pow, h.pow_eq_one, map_one, norm_one]
    exact pow_le_one₀ (norm_nonneg _) (le_of_not_gt fun h2 => (one_lt_pow₀ h2 hn.ne').ne' h1)

omit [NumberField K] in
lemma int5 {n : ℕ} (hn : 0 < n) {x : K} (h : x^n = 5) : IsIntegral ℤ x := by
  apply IsIntegral.of_pow hn
  rw [h]
  exact_mod_cast (isIntegral_natCast (R := ℤ) (B := K) 5)

lemma goodFive {n : ℕ} (hn : 0 < n) {x : K} (h : x^n = 5) : Good {x} n 5 := by
  refine good1 (monic_X_pow_sub_C 5 hn.ne') (by simp [h]) (natDegree_X_pow_sub_C _) (int5 hn h) ?_
  intro σ i hi
  by_cases h1 : ‖σ x‖ ≤ 1
  · exact (pow_le_one₀ (norm_nonneg _) h1).trans (by norm_num)
  apply (pow_le_pow_right₀ (le_of_not_ge h1) hi.le).trans
  rw [← norm_pow, ← map_pow, h, map_ofNat]
  norm_num

lemma goodPair (r : ℕ) (hr : r.Prime) (a b : Bool) (z x u v : K)
    (hz : IsPrimitiveRoot z r) (hx : x^r = 5)
    (hu : IsPrimitiveRoot u (if a then 3 else 1)) (hv : v^2 = if b then 5 else 1) :
    Good {z,x,u,v} (r * (r-1) * (if a then 2 else 1) * (if b then 2 else 1)) 25 := by
  have gu : Good {u} (if a then 2 else 1) 1 := by
    cases a
    · exact goodRoot (by decide) hu
    · exact goodRoot (by decide) hu
  have gv : Good {v} (if b then 2 else 1) 5 := by
    cases b
    · simp only [Bool.false_eq_true, ite_false] at hv ⊢
      have h : v = 1 ∨ v = -1 := eq_or_eq_neg_of_sq_eq_sq _ _ (hv.trans (one_pow 2).symm)
      rcases h with rfl | rfl
      · refine good1 (monic_X_sub_C (1 : ℚ)) (by simp) (natDegree_X_sub_C _) isIntegral_one ?_
        intro σ i hi
        norm_num
      · refine good1 (monic_X_sub_C (-1 : ℚ)) (by simp) (natDegree_X_sub_C _) isIntegral_one.neg ?_
        intro σ i hi
        norm_num
    · exact goodFive (by decide) hv
  have g := join (join (join (goodRoot hr.pos hz) (goodFive hr.pos hx)) gu) gv
  rw [Nat.totient_prime hr, mul_comm (r-1) r] at g
  norm_num [Set.union_singleton] at g
  convert g using 1
  ext
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff ]
  tauto
  cases a <;> cases b <;> simp

lemma degreeDiscr {s : Set K} {d : ℕ} (g : Good s d 25)
    (gen : Algebra.adjoin ℚ s = ⊤) (hl : d ≤ finrank ℚ K) :
    finrank ℚ K = d ∧ |(NumberField.discr K : ℝ)| ≤
      ((finrank ℚ K : ℝ) * 25) ^ (2 * finrank ℚ K) := by
  classical
  obtain ⟨w,hw,iw,bw⟩ := g
  rw [gen] at hw
  have ht : ⊤ ≤ Submodule.span ℚ (Set.range w) := hw.ge
  have li := linearIndependent_of_top_le_span_of_card_le_finrank ht (by simpa)
  let B := Module.Basis.mk li ht
  have hd : finrank ℚ K = d := (finrank_eq_card_basis B).trans (Fintype.card_fin d)
  refine ⟨hd, ?_⟩
  let e : Module.Free.ChooseBasisIndex ℤ (𝓞 K) ≃ Fin d :=
    Fintype.equivOfCardEq ((finrank_eq_card_basis (integralBasis K)).symm.trans
      (hd.trans (Fintype.card_fin d).symm))
  exact bound K (w ∘ e) (li.comp e e.injective) (fun i => iw _) (fun σ i => bw σ _)

lemma logD {r : ℕ} (hr : 7 ≤ r) (a b : Bool) (K : Type) [Field K] [NumberField K]
    (he : finrank ℚ K = r * (r-1) * (if a then 2 else 1) * (if b then 2 else 1))
    (hd : |(NumberField.discr K : ℝ)| ≤ ((finrank ℚ K : ℝ) * 25) ^ (2 * finrank ℚ K)) :
    Real.log |(NumberField.discr K : ℝ)| / finrank ℚ K ≤ 6 * Real.log (5 * (r : ℝ)) := by
  have hn : (0 : ℝ) < finrank ℚ K := by exact_mod_cast (finrank_pos : 0 < finrank ℚ K)
  have hr' : (7 : ℝ) ≤ r := by exact_mod_cast hr
  have hu : finrank ℚ K ≤ r*r*2*2 := by
    rw [he]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left r (Nat.sub_le r 1))
      (by cases a <;> decide)) (by cases b <;> decide)
  have hb : (finrank ℚ K : ℝ) * 25 ≤ (5 * (r : ℝ)) ^ 3 := by
    have hu' : (finrank ℚ K : ℝ) ≤ (r:ℝ)*r*2*2 := by exact_mod_cast hu
    nlinarith [mul_nonneg (sq_nonneg (r : ℝ)) (sub_nonneg.mpr hr')]
  have h0 := NumberField.discr_ne_zero K
  have hl := Real.log_le_log (show 0 < |(NumberField.discr K : ℝ)| by positivity) hd
  have hl' := Real.log_le_log (by positivity) hb
  rw [Real.log_pow] at hl hl'
  rw [div_le_iff₀ hn]
  push_cast at hl hl'
  nlinarith [mul_le_mul_of_nonneg_left hl' hn.le]

open Ideal

def SplitP (K : Type) [Field K] [NumberField K] (p : ℕ) : Prop :=
  ∃ J : Fin (finrank ℚ K) → Ideal (𝓞 K),
    Function.Injective J ∧ ∀ i, (J i).IsPrime ∧ (J i).absNorm = p

abbrev baseP (p : ℕ) := Ideal.span {(p : ℤ)}

lemma primeP {p : ℕ} (hp : p.Prime) : (baseP p).IsPrime :=
  (Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero : (p:ℤ) ≠ 0)).mpr
    (Nat.prime_iff_prime_int.mp hp)

omit [NumberField K] in
lemma overP {p : ℕ} (hp : p.Prime) (P : Ideal (𝓞 K)) [P.IsPrime] (hm : (p : 𝓞 K) ∈ P) :
    P.LiesOver (baseP p) := by
  rw [liesOver_iff]
  have hmax := (primeP hp).isMaximal (by simp [baseP, hp.ne_zero])
  apply hmax.eq_of_le (Ideal.IsPrime.under ℤ P).ne_top
  rw [baseP, Ideal.span_singleton_le_iff_mem, Ideal.mem_under, map_natCast]
  exact hm

lemma existsP (K : Type) [Field K] [NumberField K] {p : ℕ} (hp : p.Prime) :
    ∃ P : Ideal (𝓞 K), P.IsPrime ∧ (p : 𝓞 K) ∈ P := by
  have := primeP hp
  obtain ⟨P,_,hP,he⟩ := Ideal.exists_ideal_over_prime_of_isIntegral
    (baseP p) (⊥ : Ideal (𝓞 K)) (by rw [Ideal.under_bot]; exact bot_le)
  refine ⟨P,hP,?_⟩
  have hh : (p : ℤ) ∈ P.under ℤ := he.symm ▸ Ideal.subset_span (Set.mem_singleton _)
  simpa [Ideal.mem_under] using hh

lemma numP [IsGalois ℚ K] {p : ℕ} (hp : p.Prime)
    (cnt : finrank ℚ K ≤ ((baseP p).primesOver (𝓞 K)).ncard)
    (P : Ideal (𝓞 K)) [P.IsPrime] [P.LiesOver (baseP p)] :
    P.absNorm = p ∧ P.ramificationIdx ℤ = 1 := by
  let : MulSemiringAction Gal(K/ℚ) (𝓞 K) := IsIntegralClosure.MulSemiringAction ℤ ℚ K (𝓞 K)
  have : IsGaloisGroup Gal(K/ℚ) ℤ (𝓞 K) := IsGaloisGroup.of_isFractionRing _ _ _ ℚ K
  have := primeP hp
  have h := ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn (baseP p) (𝓞 K) Gal(K/ℚ)
  rw [IsGalois.card_aut_eq_finrank, ramificationIdxIn_eq_ramificationIdx (baseP p) P Gal(K/ℚ),
    inertiaDegIn_eq_inertiaDeg (baseP p) P Gal(K/ℚ)] at h
  have hn : 0 < finrank ℚ K := finrank_pos
  have h1 : P.ramificationIdx ℤ * P.inertiaDeg ℤ = 1 := by
    have hpos := hn.trans_le cnt
    have hle := Nat.le_of_mul_le_mul_left
      (show ((baseP p).primesOver (𝓞 K)).ncard * (P.ramificationIdx ℤ * P.inertiaDeg ℤ) ≤
        ((baseP p).primesOver (𝓞 K)).ncard * 1 by rw [h, mul_one]; exact cnt) hpos
    have hne : P.ramificationIdx ℤ * P.inertiaDeg ℤ ≠ 0 := by
      intro hz
      rw [hz,mul_zero] at h
      omega
    omega
  have he : P.ramificationIdx ℤ = 1 := Nat.eq_one_of_dvd_one ⟨_,h1.symm⟩
  rw [he,one_mul] at h1
  refine ⟨?_,he⟩
  rw [← Ideal.natAbs_pow_inertiaDeg (p : ℤ) P, h1, pow_one, Int.natAbs_natCast]

lemma splitOfInj [IsGalois ℚ K] {p : ℕ} (hp : p.Prime)
    (J : Gal(K/ℚ) → Ideal (𝓞 K)) (hj : Function.Injective J)
    (h : ∀ σ, (J σ).IsPrime ∧ (p : 𝓞 K) ∈ J σ) : SplitP K p := by
  have hm : Set.range J ⊆ (baseP p).primesOver (𝓞 K) := by
    rintro _ ⟨σ,rfl⟩
    have := (h σ).1
    exact ⟨this,overP hp _ (h σ).2⟩
  have cnt := Set.ncard_le_ncard hm (Algebra.QuasiFinite.finite_primesOver _)
  rw [Set.ncard_range_of_injective hj, IsGalois.card_aut_eq_finrank] at cnt
  let e : Fin (finrank ℚ K) ≃ Gal(K/ℚ) := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, Fintype.card_eq_nat_card, IsGalois.card_aut_eq_finrank])
  refine ⟨J ∘ e, hj.comp e.injective, fun i => ?_⟩
  have := (h (e i)).1
  have := overP hp _ (h (e i)).2
  exact ⟨(h _).1,(numP hp cnt (J (e i))).1⟩

lemma ofSplit [IsGalois ℚ K] {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) (hs : SplitP K p) :
    NumberField.Units.torsionOrder K ∣ p-1 ∧ Nonempty (𝓞 K →+* ZMod p) := by
  obtain ⟨J,hJ,h⟩ := hs
  have hm : Set.range J ⊆ (baseP p).primesOver (𝓞 K) := by
    rintro _ ⟨i,rfl⟩
    have := (h i).1
    exact ⟨this,overP hp _ (by rw [← (h i).2]; exact (J i).absNorm_mem)⟩
  have cnt := Set.ncard_le_ncard hm (Algebra.QuasiFinite.finite_primesOver _)
  rw [Set.ncard_range_of_injective hJ, Nat.card_fin] at cnt
  let i : Fin (finrank ℚ K) := ⟨0,finrank_pos⟩
  let P := J i
  have hP : P.IsPrime := (h i).1
  have ho : P.LiesOver (baseP p) := (hm ⟨i,rfl⟩).2
  have ⟨hn,he⟩ := numP hp cnt P
  constructor
  · have hu : Algebra.IsUnramifiedAt ℤ P := Ideal.ramificationIdx_eq_one_iff.mp he
    have hh : (P.under ℤ).absNorm ≠ 2 := by
      rw [← (liesOver_iff _ _).mp ho, baseP, Ideal.absNorm_span_natCast]
      simpa using (show p ≠ 2 by omega)
    rw [← hn]
    exact NumberField.torsionOrder_dvd_absNorm_sub_one' hu hh
  · have hc : Nat.card ((𝓞 K) ⧸ P) = p := by
      rw [Ideal.absNorm_apply, Submodule.cardQuot_apply] at hn
      exact hn
    have : Finite ((𝓞 K) ⧸ P) := Nat.finite_of_card_ne_zero (hc.trans_ne hp.ne_zero)
    let := Fintype.ofFinite ((𝓞 K) ⧸ P)
    let e := ZMod.ringEquivOfPrime ((𝓞 K) ⧸ P) hp
      (by rw [Fintype.card_eq_nat_card]; exact hc)
    exact ⟨e.symm.toRingHom.comp (Ideal.Quotient.mk P)⟩

lemma torsionDvd {m : ℕ} (hm : 0 < m) {z : K} (hz : IsPrimitiveRoot z m) :
    m ∣ NumberField.Units.torsionOrder K := by
  have : NeZero m := ⟨hm.ne'⟩
  have h := hz.toInteger_isPrimitiveRoot
  obtain ⟨y,hy⟩ := h.isUnit hm.ne'
  have hy' : y ^ m = 1 := (mem_rootsOfUnity _ _).mp
    ((mem_rootsOfUnity' _ _).mpr (by rw [hy, h.pow_eq_one]))
  have ht : y ∈ NumberField.Units.torsion K :=
    (CommGroup.mem_torsion y).mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨m,hm,hy'⟩)
  apply h.dvd_of_pow_eq_one
  rw [← hy]
  exact (mem_rootsOfUnity' _ _).mp (by rw [NumberField.Units.rootsOfUnity_eq_torsion]; exact ht)

lemma smallCast {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : 0 < n) (hl : n < p) :
    (n : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun h => hl.not_ge (Nat.le_of_dvd hn h)

lemma squares5 : ∀ y : ZMod 5, IsSquare y ↔ y.val = 0 ∨ y.val = 1 ∨ y.val = 4 := by
  simp only [isSquare_iff_exists_sq]
  decide

lemma fiveMod {p : ℕ} [hp : Fact p.Prime] (h7 : 7 ≤ p) :
    IsSquare (5 : ZMod p) ↔ p % 5 = 1 ∨ p % 5 = 4 := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have h5 : (↑(5 : ℕ) : ZMod p) ≠ 0 := smallCast (by decide) (by omega)
  have hp5 : (p : ZMod 5) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff,hp.out.dvd_iff_eq (by decide)]
    omega
  have eq : IsSquare (↑(5 : ℕ) : ZMod p) ↔ IsSquare (p : ZMod 5) := by
    rw [← legendreSym.eq_one_iff' p h5, ← legendreSym.eq_one_iff' 5 hp5,
      legendreSym.quadratic_reciprocity_one_mod_four (by decide : 5 % 4 = 1) (by omega : p ≠ 2)]
  norm_num only [Nat.cast_ofNat] at eq
  rw [eq]
  rw [squares5, ZMod.val_natCast]
  have hn := (ZMod.natCast_eq_zero_iff p 5).not.mp hp5
  omega

omit [NumberField K] in
lemma integralPow {n c : ℕ} (hn : 0 < n) {y : K} (hy : y^n = ↑c) :
    ∃ t : 𝓞 K, (t : K) = y ∧ t^n = ↑c := by
  have hi : IsIntegral ℤ y := IsIntegral.of_pow hn (by rw [hy]; exact isIntegral_natCast c)
  let t : 𝓞 K := ⟨y,hi⟩
  refine ⟨t,rfl,?_⟩
  apply RingOfIntegers.coe_injective
  rw [map_pow,map_natCast]
  exact hy

omit [NumberField K] in
lemma reduce5 {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : 0 < n) {y : K}
    (hy : y^n = 5) (f : 𝓞 K →+* ZMod p) : ∃ w : ZMod p, w^n = 5 := by
  obtain ⟨t,_,ht⟩ := integralPow (c := 5) hn (y := y) (by simpa)
  exact ⟨f t,by rw [← map_pow,ht,map_natCast]; norm_num⟩

lemma forward [IsGalois ℚ K] {r p : ℕ} (hr : r.Prime) (hp : p.Prime) (hp7 : 7 ≤ p)
    (a b : Bool) {z x u v : K} (hz : IsPrimitiveRoot z r) (hx : x^r = 5)
    (hu : IsPrimitiveRoot u (if a then 3 else 1)) (hv : v^2 = if b then 5 else 1)
    (hs : SplitP K p) :
    r ∣ p-1 ∧ (5 : ZMod p) ^ ((p-1)/r) = 1 ∧
      (a = true → p % 3 = 1) ∧ (b = true → p % 5 = 1 ∨ p % 5 = 4) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨ht,⟨f⟩⟩ := ofSplit hp hp7 hs
  have hd := (torsionDvd hr.pos hz).trans ht
  refine ⟨hd,?_,?_,?_⟩
  · obtain ⟨w, hw⟩ := reduce5 hr.pos hx f
    have hw0 : w ≠ 0 := by
      intro he
      rw [he, zero_pow hr.ne_zero] at hw
      exact smallCast (n := 5) (p := p) (by decide) (by omega) (by simpa using hw.symm)
    rw [← hw, ← pow_mul, Nat.mul_div_cancel' hd, ZMod.pow_card_sub_one_eq_one hw0]
  · intro ha
    rw [ite_eq_left ha] at hu
    have := (torsionDvd (by decide) hu).trans ht
    omega
  · intro hb
    rw [ite_eq_left hb] at hv
    rw [← fiveMod hp7, isSquare_iff_exists_sq]
    obtain ⟨w,hw⟩ := reduce5 (by decide) hv f
    exact ⟨w,hw.symm⟩

lemma uniqueRoot {A F : Type} [CommRing A] [IsDomain A] [Field F] (f : A →+* F)
    {n : ℕ} {x y : A} (hn : (n : F) ≠ 0) (hx : f x ≠ 0)
    (he : x^n = y^n) (hxy : f x = f y) : x = y := by
  by_contra h
  have hs := geom_sum₂_mul x y n
  rw [he,sub_self] at hs
  have hh := congrArg f ((mul_eq_zero.mp hs).resolve_right (sub_ne_zero.mpr h))
  simp only [map_sum,map_mul,map_pow,← hxy,geom_sum₂_self,map_zero] at hh
  exact mul_ne_zero hn (pow_ne_zero _ hx) hh

lemma fixedPow {F : Type} [Field F] {p : ℕ} [Fact p.Prime] [CharP F p]
    (n c : ℕ) {w : F} (hw : w^n = ↑c) (hd : n ∣ p-1)
    (h : (c : ZMod p)^((p-1)/n) = 1) : w^(p-1) = 1 := by
  have h' := congrArg (ZMod.castHom (dvd_refl p) F) h
  rw [map_pow, map_natCast, map_one, ← hw, ← pow_mul, Nat.mul_div_cancel' hd] at h'
  exact h'

lemma eqRestrict {A F : Type} [CommRing A] [IsDomain A] [Field F]
    {p : ℕ} [hp : Fact p.Prime] [CharP F p]
    (f : A →+* F) (σ τ : A ≃ₐ[ℤ] A)
    (hk : (RingHom.ker f).comap σ = (RingHom.ker f).comap τ)
    (y : A) (n c : ℕ) (hy : y^n = ↑c) (hn : 0 < n) (hd : n ∣ p-1)
    (h : (c : ZMod p)^((p-1)/n) = 1) : σ y = τ y := by
  have hp1 := hp.out.one_lt
  have hne : (n : F) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff F p]
    exact fun hnp => by have := Nat.le_of_dvd hn hnp; have := Nat.le_of_dvd (by omega) hd; omega
  have hpow : f (σ y) ^ (p-1) = 1 := fixedPow n c
    (by rw [← map_pow, ← map_pow, hy, map_natCast, map_natCast]) hd h
  have hnz : f (σ y) ≠ 0 := by
    intro hh
    rw [hh,zero_pow (by omega)] at hpow
    exact zero_ne_one hpow
  refine uniqueRoot f hne hnz (by rw [← map_pow, ← map_pow, hy, map_natCast, map_natCast]) ?_
  have hm : f (σ y) ∈ (⊥ : Subfield F) := by
    rw [Subfield.mem_bot_iff_pow_eq_self F p]
    calc
      _ = f (σ y) ^ (p-1+1) := by rw [Nat.sub_add_cancel hp.out.pos]
      _ = _ := by rw [pow_succ,hpow,one_mul]
  obtain ⟨k,hk'⟩ := (mem_bot_iff_intCast p F).mp hm
  have hmem : y - ↑k ∈ (RingHom.ker f).comap σ := by
    rw [Ideal.mem_comap, RingHom.mem_ker, map_sub, map_intCast, map_sub, map_intCast,hk', sub_self]
  rw [hk, Ideal.mem_comap, RingHom.mem_ker, map_sub, map_intCast, map_sub, map_intCast,
    hk',sub_eq_zero] at hmem
  exact hmem.symm

lemma galEq {F : Type} [Field F] {p : ℕ} [Fact p.Prime] [CharP F p]
    (f : 𝓞 K →+* F) (σ τ : Gal(K/ℚ))
    (hk : (RingHom.ker f).comap (galRestrict ℤ ℚ K (𝓞 K) σ) =
      (RingHom.ker f).comap (galRestrict ℤ ℚ K (𝓞 K) τ))
    (y : K) (n c : ℕ) (hy : y^n = ↑c) (hn : 0 < n) (hd : n ∣ p-1)
    (h : (c : ZMod p)^((p-1)/n) = 1) : σ y = τ y := by
  obtain ⟨t,ht,he⟩ := integralPow hn hy
  have h' := eqRestrict f _ _ hk t n c he hn hd h
  have g := congrArg (algebraMap (𝓞 K) K) h'
  rw [algebraMap_galRestrict_apply,algebraMap_galRestrict_apply] at g
  exact ht ▸ g

lemma reverseMap [IsGalois ℚ K] {F : Type} [Field F]
    {r p : ℕ} (hr : r.Prime) (hp : p.Prime) (hp7 : 7 ≤ p)
    [CharP F p] (f : 𝓞 K →+* F)
    (a b : Bool) {z x u v : K} (hz : IsPrimitiveRoot z r) (hx : x^r = 5)
    (hu : IsPrimitiveRoot u (if a then 3 else 1)) (hv : v^2 = if b then 5 else 1)
    (gen : Algebra.adjoin ℚ ({z,x,u,v} : Set K) = ⊤)
    (hd : r ∣ p-1) (h5 : (5 : ZMod p) ^ ((p-1)/r) = 1)
    (ha : a = true → p % 3 = 1) (hb : b = true → p % 5 = 1 ∨ p % 5 = 4) :
    SplitP K p := by
  have : Fact p.Prime := ⟨hp⟩
  let J := fun σ : Gal(K/ℚ) => (RingHom.ker f).comap (galRestrict ℤ ℚ K (𝓞 K) σ)
  apply splitOfInj hp J
  · intro σ τ h
    have ge := galEq (p := p) f σ τ h
    have g1 : σ z = τ z := ge z r 1 (by simp [hz.pow_eq_one]) hr.pos hd (by simp)
    have g2 : σ x = τ x := ge x r 5 (by simpa) hr.pos hd (by simpa)
    have g3 : σ u = τ u := by
      have hm : (if a then 3 else 1) ∣ p-1 := by
        cases a
        · simp
        · have h3 := ha rfl
          simp only [ite_true]
          omega
      exact ge u _ 1 (by simp [hu.pow_eq_one]) (by cases a <;> decide) hm (by simp)
    have g4 : σ v = τ v := by
      have odd := Nat.two_mul_div_two_add_one_of_odd (hp.odd_of_ne_two (by omega))
      have h2 : 2 ∣ p-1 := by omega
      cases b
      · exact ge v 2 1 (by simpa using hv) (by decide) h2 (by simp)
      · have hne : (5 : ZMod p) ≠ 0 := by
          simpa using (smallCast (p := p) (n := 5) (by decide) (by omega))
        have hh := (ZMod.euler_criterion p hne).mp ((fiveMod hp7).mpr (hb rfl))
        exact ge v 2 5 (by simpa using hv) (by decide) h2
          (by rw [show (p-1)/2 = p/2 by omega]; simpa)
    have he : σ.toAlgHom = τ.toAlgHom := by
      apply AlgHom.ext_of_adjoin_eq_top gen
      intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl|rfl|rfl|rfl
      · exact g1
      · exact g2
      · exact g3
      · exact g4
    exact AlgEquiv.ext fun y => DFunLike.congr_fun he y
  · intro σ
    have := RingHom.ker_isPrime f
    refine ⟨Ideal.comap_isPrime _ _,?_⟩
    dsimp only [J]
    rw [Ideal.mem_comap,RingHom.mem_ker,map_natCast,map_natCast,CharP.cast_eq_zero F p]

lemma reverseP [IsGalois ℚ K] {r p : ℕ} (hr : r.Prime) (hp : p.Prime) (hp7 : 7 ≤ p)
    (a b : Bool) {z x u v : K} (hz : IsPrimitiveRoot z r) (hx : x^r = 5)
    (hu : IsPrimitiveRoot u (if a then 3 else 1)) (hv : v^2 = if b then 5 else 1)
    (gen : Algebra.adjoin ℚ ({z,x,u,v} : Set K) = ⊤)
    (hd : r ∣ p-1) (h5 : (5 : ZMod p) ^ ((p-1)/r) = 1)
    (ha : a = true → p % 3 = 1) (hb : b = true → p % 5 = 1 ∨ p % 5 = 4) :
    SplitP K p := by
  obtain ⟨P,hP,hm⟩ := existsP K hp
  have hne : P ≠ ⊥ := by
    intro h
    rw [h, Ideal.mem_bot, Nat.cast_eq_zero] at hm
    exact hp.ne_zero hm
  have := hP.isMaximal hne
  let := Ideal.Quotient.field P
  have : CharP ((𝓞 K) ⧸ P) p := (CharP.charP_iff_prime_eq_zero hp).mpr (by
    rw [← map_natCast (Ideal.Quotient.mk P), Ideal.Quotient.eq_zero_iff_mem]
    exact hm)
  exact reverseMap hr hp hp7 (Ideal.Quotient.mk P) a b hz hx hu hv gen hd h5 ha hb

end BK

theorem Conjectures.Erdos.Beal55KummerRealization : (by
  classical
  exact
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ, r.Prime → 7 ≤ r → ∀ a b : Bool,
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsGalois ℚ K),
    let n := Module.finrank ℚ K
    let split := fun p : ℕ => ∃ J : Fin n → Ideal (NumberField.RingOfIntegers K),
      Function.Injective J ∧ ∀ i, (J i).IsPrime ∧ (J i).absNorm = p
    n = r * (r-1) * (if a then 2 else 1) * (if b then 2 else 1) ∧
    Real.log |(NumberField.discr K : ℝ)| / n ≤ C * Real.log (5 * (r : ℝ)) ∧
    ∀ p : ℕ, p.Prime → 7 ≤ p →
      (split p ↔ r ∣ p-1 ∧ (5 : ZMod p) ^ ((p-1)/r) = 1 ∧
        (a = true → p % 3 = 1) ∧ (b = true → p % 5 = 1 ∨ p % 5 = 4))) := by
  classical
  refine ⟨6, by norm_num, ?_⟩
  intro r hr hr7 a b
  obtain ⟨K, kf, kn, kg, z, x, u, v, hz, hx, hu, hv, gen, hl⟩ := BK.build r hr hr7 a b
  obtain ⟨he,hd⟩ := BK.degreeDiscr (BK.goodPair r hr a b z x u v hz hx hu hv) gen hl
  refine ⟨K,kf,kn,kg,he,BK.logD hr7 a b K he hd,?_⟩
  intro p hp hp7
  constructor
  · exact BK.forward hr hp hp7 a b hz hx hu hv
  · rintro ⟨h1,h2,h3,h4⟩
    exact BK.reverseP hr hp hp7 a b hz hx hu hv gen h1 h2 h3 h4
