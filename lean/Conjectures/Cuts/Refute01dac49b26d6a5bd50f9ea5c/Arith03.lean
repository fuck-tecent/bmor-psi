import Mathlib.Algebra.AlgebraicCard
import Mathlib.LinearAlgebra.Vandermonde
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Arith01
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Arith02
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior106

-- Section Jac11
section
-- Adaptation of OpenAI math commit 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.

-- OpenAI math · OAI.NumberTheory.Transcendence.Exponential.Displacement.Interpolation
section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Displacement

open Matrix Function

section confluent

open Polynomial
variable {e : ℕ}

private theorem double_root_vanish {p : ℂ[X]} {y : Fin e → ℂ}
    (inj : Injective y) (deg : p.degree < (↑(2 * e : ℕ) : WithBot ℕ))
    (root : ∀ i, p.IsRoot (y i) ∧ (derivative p).IsRoot (y i)) :
    p = 0 := by
  classical
  by_contra hp
  have hd : p.roots.card < 2 * e := WithBot.coe_lt_coe.mp ((card_roots hp).trans_lt deg)
  let s := Finset.univ.map (⟨y, inj⟩ : Fin e ↪ ℂ)
  apply hd.not_ge
  calc
    _ = ∑ _x ∈ s, 2 := by simp [s, Nat.mul_comm]
    _ ≤ ∑ x ∈ s, p.roots.count x := by
      apply Finset.sum_le_sum
      intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hx
      rw [count_roots]
      exact (one_lt_rootMultiplicity_iff_isRoot hp).mpr (root i)
    _ ≤ ∑ x ∈ s ∪ p.roots.toFinset, p.roots.count x :=
      Finset.sum_le_sum_of_subset Finset.subset_union_left
    _ = _ := Multiset.sum_count_eq_card (fun _ h =>
      Finset.subset_union_right (Multiset.mem_toFinset.mpr h))

private theorem confluent_vanish {v : Fin (2 * e) → ℂ} {y : Fin e → ℂ}
    (inj : Injective y) (ne : ∀ i, y i ≠ 0)
    (h : ∀ i, ∑ a, v a * y i ^ a.val = 0)
    (h' : ∀ i, ∑ a, v a * (-(a.val : ℂ)) * y i ^ a.val = 0) :
    v = 0 := by
  let p := ∑ a, monomial a.val (v a)
  have hp : p = 0 := by
    apply double_root_vanish inj
    · simpa only [C_mul_X_pow_eq_monomial] using degree_sum_fin_lt v
    intro i
    unfold p Polynomial.IsRoot
    simp only [eval_finsetSum, map_sum, derivative_monomial, eval_monomial]
    refine ⟨h i, ?_⟩
    apply mul_right_cancel₀ (neg_ne_zero.mpr (ne i))
    rw [zero_mul, Finset.sum_mul, ← h' i]
    apply Finset.sum_congr rfl
    intro a _
    cases a.val with
    | zero => simp
    | succ n => simp only [Nat.succ_sub_one, pow_succ, mul_assoc, mul_neg, neg_mul]
  funext i
  have hc := congrArg (fun q : ℂ[X] => q.coeff i.val) hp
  simpa [p, finsetSum_coeff, Finsupp.single_apply, Fin.val_inj] using hc

private theorem frame_bijective
    {i₀ : Fin e} {c v : Matrix (Fin e) (Fin e) ℂ} {y : Fin e → ℂ}
    (inj : Injective y) (ne : ∀ i, y i ≠ 0) (hv : ∀ i, v i i₀ = 1)
    (hc : SemiconjBy v c (diagonal y)) :
    Bijective (bFrame i₀ c).mulVec := by
  suffices h : Injective (bFrame i₀ c).mulVecLin by
    refine ⟨h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp h⟩
    simp [two_mul]
  rw [injective_iff_map_eq_zero]
  intro u hu
  have eigen (i k) : y i ^ k = ∑ j, v i j * (c ^ k) j i₀ := by
    rw [← Matrix.mul_apply, (hc.pow_right k).eq, diagonal_pow, diagonal_mul, hv,
      mul_one, Pi.pow_apply]
  have reduce (z : Fin (2 * e) → ℂ)
      (hz : ∀ j, ∑ a, z a * (c ^ a.val) j i₀ = 0) (i) :
      ∑ a, z a * y i ^ a.val = 0 := by
    simp_rw [eigen, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero (fun j _ => ?_)
    simp_rw [mul_left_comm _ (v i j), ← Finset.mul_sum, hz, mul_zero]
  apply confluent_vanish inj ne (reduce u ?_) (reduce _ ?_)
  · intro j
    convert! congrFun hu (.inl j) using 1
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  · intro j
    convert! congrFun hu (.inr j) using 1
    exact Finset.sum_congr rfl fun _ _ => (mul_assoc ..).trans (mul_comm ..)

end confluent

open MvPolynomial

section denominators

section
variable {R E κ : Type*} [CommRing R] [Field E] [Finite κ]

theorem clear_of_closure (f : R →+* E) {z : κ → E}
    (hz : ∀ i, z i ∈ Subfield.closure (Set.range f)) :
    ∃ d, f d ≠ 0 ∧ ∃ c : κ → R, ∀ i, f d * z i = f (c i) := by
  classical
  let := Fintype.ofFinite κ
  have hle : Subring.closure (Set.range f) ≤ f.range :=
    Subring.closure_le.mpr Set.Subset.rfl
  have one (i : κ) : ∃ d, f d ≠ 0 ∧ ∃ c, f d * z i = f c := by
    obtain ⟨x, hx, y, hy, he⟩ := Subfield.mem_closure_iff.mp (hz i)
    obtain ⟨c, rfl⟩ := hle hx
    obtain ⟨d, rfl⟩ := hle hy
    by_cases hd : f d = 0
    · exact ⟨1, by simp, 0, by simp [← he, hd]⟩
    exact ⟨d, hd, c, by rw [← he, mul_div_cancel₀ _ hd]⟩
  choose d hd c hc using one
  refine ⟨∏ i, d i, ?_, fun i => (∏ j ∈ Finset.univ.erase i, d j) * c i, fun i => ?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hd i
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), map_mul, map_mul, mul_assoc, hc]

variable {ν : Type*}

private theorem clear_of_adjoin_aux {K : Type*} [Field K] [Algebra K E] [Algebra R E]
    {x : ν → E} {z : κ → E}
    (hz : ∀ i, z i ∈ IntermediateField.adjoin K (Set.range x))
    (hk : ∀ S : Subfield E, (∀ a : R, algebraMap R E a ∈ S) →
      ∀ a, algebraMap K E a ∈ S) :
    ∃ d : MvPolynomial ν R, aeval x d ≠ 0 ∧
      ∃ c : κ → MvPolynomial ν R, ∀ i, aeval x d * z i = aeval x (c i) := by
  let f := aeval (R := R) x
  let S := Subfield.closure (Set.range f)
  have hR (a) : algebraMap R E a ∈ S :=
    Subfield.subset_closure ⟨_, f.commutes a⟩
  have le : IntermediateField.adjoin K (Set.range x) ≤ S.toIntermediateField (hk S hR) := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact Subfield.subset_closure ⟨X i, aeval_X x i⟩
  exact clear_of_closure f.toRingHom (z := z) fun i => le (hz i)

theorem clear_of_adjoin {K : Type*} [Field K] [Algebra K E]
    {x : ν → E} {z : κ → E}
    (hz : ∀ i, z i ∈ IntermediateField.adjoin K (Set.range x)) :
    ∃ d : MvPolynomial ν K, aeval x d ≠ 0 ∧
      ∃ c : κ → MvPolynomial ν K, ∀ i, aeval x d * z i = aeval x (c i) :=
  clear_of_adjoin_aux hz (fun _ => id)

theorem clear_of_rat_adjoin [CharZero E]
    {x : ν → E} {z : κ → E}
    (hz : ∀ i, z i ∈ IntermediateField.adjoin ℚ (Set.range x)) :
    ∃ d : MvPolynomial ν ℤ, aeval x d ≠ 0 ∧
      ∃ c : κ → MvPolynomial ν ℤ, ∀ i, aeval x d * z i = aeval x (c i) :=
  clear_of_adjoin_aux hz (fun S _ a => SubfieldClass.ratCast_mem S a)

end
end denominators

variable {ι ν : Type} [Fintype ι] [DecidableEq ι] [Fintype ν]
  {G : Subgroup (GL ι ℂ)} {x : Coord ι ν → ℂ} {y : ℂ}

namespace Seed

variable (s : Seed G x y)

private theorem to_auto (i : Fin s.e) :
    ∃ τ : ℂ ≃ₐ[(argField x)] ℂ, τ y = s.Y i ∧ τ s.w = s.W i := by
  simpa only [Set.mem_range, Prod.mk.injEq] using s.orbit.subset (Set.mem_range_self i)

private theorem from_auto (τ : ℂ ≃ₐ[(argField x)] ℂ) :
    ∃ i, s.Y i = τ y ∧ s.W i = τ s.w := by
  simpa only [Set.mem_range, Prod.mk.injEq] using s.orbit.symm.subset (Set.mem_range_self τ)

private theorem base : ∃ i, s.Y i = y ∧ s.W i = s.w := s.from_auto 1

private theorem vdet : (vandermonde s.W).det ≠ 0 :=
  det_vandermonde_ne_zero_iff.mpr s.injW

private theorem vunit : IsUnit (vandermonde s.W) :=
  (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr s.vdet)

private theorem linearIndependent :
    LinearIndependent (argField x) (fun i : Fin s.e => s.w ^ i.val) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  suffices h : (fun j => (g j : ℂ)) = 0 from Subtype.ext (congrFun h i)
  apply mulVec_injective_iff_isUnit.mpr s.vunit
  rw [mulVec_zero]
  ext k
  change ∑ j, s.W k ^ j.val * (g j : ℂ) = 0
  obtain ⟨τ, -, hk⟩ := s.to_auto k
  have h := congrArg τ hg
  simp only [map_sum, map_mul, AlgEquiv.commutes, map_pow, map_zero, hk, Algebra.smul_def] at h
  rw [← h]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem interpolate
    (f : ℂ → ℂ → ℂ) (hf : ∀ a b, ∀ τ : ℂ ≃ₐ[(argField x)] ℂ, τ (f a b) = f (τ a) (τ b)) :
    ∃ v : Fin s.e → ℂ, (∀ i, v i ∈ (argField x)) ∧
      ∀ k, f (s.Y k) (s.W k) = ∑ i, v i * s.W k ^ i.val := by
  obtain ⟨v, hv⟩ := mulVec_surjective_iff_isUnit.mpr s.vunit (fun k => f (s.Y k) (s.W k))
  have hv' (k) : ∑ i, s.W k ^ i.val * v i = f (s.Y k) (s.W k) := congrFun hv k
  refine ⟨v, ?_, fun k => by rw [← hv']; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _⟩

  intro i
  apply (Fields.fixed_iff_mem (argField x) _).mp
  intro τ
  suffices τ ∘ v = v from congrFun this i
  apply mulVec_injective_iff_isUnit.mpr s.vunit
  rw [hv]
  funext k
  obtain ⟨σ, hy, hw⟩ := s.to_auto k
  obtain ⟨j, hy', hw'⟩ := s.from_auto (τ.symm * σ)
  have h := congrArg τ (hv' j)
  simp only [map_sum, map_mul, map_pow, hf, hy', hw', AlgEquiv.mul_apply,
    AlgEquiv.apply_symm_apply, hy, hw] at h
  exact h

private theorem interpolate_clear {κ : Type} [Finite κ]
    (f : κ → ℂ → ℂ → ℂ)
    (hf : ∀ j a b, ∀ τ : ℂ ≃ₐ[(argField x)] ℂ, τ (f j a b) = f j (τ a) (τ b)) :
    ∃ d : MvPolynomial (Coord ι ν) ℤ, aeval x d ≠ 0 ∧
      ∃ u : κ → Fin s.e → MvPolynomial (Coord ι ν) ℤ,
      ∀ j k, aeval x d * f j (s.Y k) (s.W k) =
        ∑ i, aeval x (u j i) * s.W k ^ i.val := by
  choose v hv hv' using fun j => s.interpolate (f j) (hf j)
  obtain ⟨d, hd, u, hu⟩ := clear_of_rat_adjoin (z := uncurry v)
    (x := x) (fun ji => hv ji.1 ji.2)
  refine ⟨d, hd, curry u, fun j k => ?_⟩
  rw [hv', Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [curry_apply, ← hu, mul_assoc]

  rfl

private theorem no_extra {d : ℂ} {u : Fin s.e → ℂ}
    (hd : d ≠ 0)
    (hu : ∀ k, d * s.W k ^ s.e = ∑ i, u i * s.W k ^ i.val)
    {w : ℂ} (nw : w ∉ Set.range s.W) :
    d * w ^ s.e ≠ ∑ i, u i * w ^ i.val := by
  intro hw
  have inj := Fin.snoc_injective_iff.mpr ⟨s.injW, nw⟩
  have eq : (Fin.snoc u (-d) : Fin _ → ℂ) = 0 := by
    apply eq_zero_of_forall_index_sum_mul_pow_eq_zero inj
    intro j
    rw [Fin.sum_univ_castSucc]
    induction j using Fin.lastCases <;> simp [← hu, ← hw]
  exact hd (by simpa using congrFun eq (Fin.last _))

variable {d : MvPolynomial (Coord ι ν) ℤ}

private theorem moves
    {u : Fin s.e → MvPolynomial (Coord ι ν) ℤ}
    (hd : aeval x d ≠ 0)
    (hu : ∀ k, aeval x d * s.W k ^ s.e = ∑ i, aeval x (u i) * s.W k ^ i.val) :
    ∃ i, ∃ g ∈ G,
      aeval x (u i) * aeval (translate x g.val) d ≠
      aeval (translate x g.val) (u i) * aeval x d := by
  obtain ⟨g, hg, σ, hσ, nw⟩ := s.moving
  by_contra! h
  have hmap (p : MvPolynomial (Coord ι ν) ℤ) :
      aeval (translate x g.val) p = σ (aeval x p) := by
    rw [← hσ]
    exact (DFunLike.congr_fun (comp_aeval x (σ.restrictScalars ℤ).toAlgHom) p).symm

  apply s.no_extra (u := fun i => aeval x (u i)) hd hu nw
  obtain ⟨k, -, hk⟩ := s.base
  have eq := congrArg σ (hu k)
  simp only [hk, map_mul, map_pow, map_sum] at eq
  apply mul_left_cancel₀ ((map_ne_zero σ).mpr hd)
  rw [mul_left_comm, eq, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := h i g hg
  simp only [hmap] at hi
  rw [← mul_assoc, ← mul_assoc, mul_comm (aeval x d), ← hi,
    mul_comm (aeval x (u i))]

private theorem det_frame (hy : y ≠ 0)
    {c : Matrix (Fin s.e) (Fin s.e) (MvPolynomial (Coord ι ν) ℤ)}
    (hd : aeval x d ≠ 0)
    (hc : ∀ k j, aeval x d * s.Y k * s.W k ^ j.val =
      ∑ i, aeval x (c i j) * s.W k ^ i.val) :
    c.det ≠ 0 ∧ Bijective (bFrame ⟨0, s.pos⟩ (c.map (aeval x))).mulVec := by
  let f := fun k => aeval x d * s.Y k
  have ne (k) : f k ≠ 0 := by
    obtain ⟨τ, hk, -⟩ := s.to_auto k
    unfold f
    rw [← hk]
    exact mul_ne_zero hd ((map_ne_zero τ).mpr hy)

  have h : vandermonde s.W * c.map (aeval x) = diagonal f * vandermonde s.W := by
    ext k j
    rw [diagonal_mul, vandermonde_apply]
    unfold f
    rw [hc, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  constructor
  · have hdet := congrArg det h
    have hmap : aeval x c.det = (c.map (aeval x)).det := (aeval x).map_det c
    intro hz
    rw [det_mul, det_mul, ← hmap, hz, map_zero, mul_zero, det_diagonal] at hdet
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => ne i) s.vdet hdet.symm
  · refine frame_bijective ?_ ne ?_ h
    · exact fun _ _ e => s.injY (mul_left_cancel₀ hd e)
    · exact fun _ => pow_zero _

include s in

theorem witness (hx : AlgebraicIndependent ℚ x) (hy : y ≠ 0) :
    Nonempty (Witness G x y) := by
  let f (j : Option (Fin s.e)) (y w : ℂ) : ℂ :=
    j.elim (w ^ s.e) fun i => y * w ^ i.val
  obtain ⟨d, hd, u, hu⟩ := s.interpolate_clear f (by
    rintro (_|i) a b τ <;> simp [f])
  let c := Matrix.of fun i j => u (some j) i

  have hc (k j) : aeval x d * s.Y k * s.W k ^ j.val =
      ∑ i, aeval x (c i j) * s.W k ^ i.val := by
    rw [mul_assoc]
    exact hu (some j) k
  obtain ⟨det_ne, frame⟩ := s.det_frame (c := c) hy hd hc
  obtain ⟨k, hyk, hwk⟩ := s.base
  exact ⟨{
    D := s.D
    L := s.L
    w := s.w
    e := s.e
    d := d
    u := u none
    c := c
    indep := hx
    y_ne := hy
    D_x := s.D_x
    equivariance := s.equivariance
    w_eq := s.w_eq
    e_pos := s.pos
    d_ne := hd
    linearIndependent := s.linearIndependent
    w_pow := by rw [← hwk]; exact hu none k
    y_mul := by
      intro j
      have h := hc k j
      rw [hyk, hwk] at h
      exact h
    moves := s.moves hd (hu none)
    det_ne := det_ne
    frame := frame
  }⟩

end Seed

section

open Groups IntermediateField

variable {K : IntermediateField ℚ ℂ}

theorem ai_qbar_iff {I : Type} {a : I → ℂ} :
    AlgebraicIndependent qbar a ↔ AlgebraicIndependent ℚ a := by
  rw [qbar, ← acl_bot, ai_acl_iff, ai_bot]

theorem translate_indep (hx : AlgebraicIndependent K x)
    {g : GL ι ℂ} (hg : ∀ i j, g i j ∈ K) :
    AlgebraicIndependent K (translate x g.val) := by
  let z := translate x g.val
  let L := K.adjoinSet (Set.range z)
  have hK : K ≤ L := le_adjoinSet ..
  have hz (c) : z c ∈ L := subset_adjoinSet _ _ (Set.mem_range_self c)
  have hg' : ∀ i j, (g⁻¹) i j ∈ K := by
    rwa [← matrixField_le_iff, matrixField_inv, matrixField_le_iff]
  have he : translate z (g⁻¹).val = x := by
    rw [show z = translate x g.val from rfl, ← translate_mul, Units.mul_inv, translate_one]
  apply hx.replace_finite
  intro c
  suffices h : x c ∈ L from mem_acl.mp (le_acl _ h)
  rw [← he]
  rcases c with (⟨i,j⟩|c)
  · rw [translate_inl]
    exact sum_mem fun _ _ => mul_mem (hz _) (hK (hg' _ _))
  · exact hz (.inr c)

theorem exists_translate_auto (hx : AlgebraicIndependent K x)
    {g : GL ι ℂ} (hg : ∀ i j, g i j ∈ K) :
    ∃ σ : ℂ ≃ₐ[K] ℂ, σ ∘ x = translate x g.val := by
  obtain ⟨σ, hσ⟩ := Fields.exists_auto_ai hx (translate_indep hx hg)
  exact ⟨σ, funext hσ⟩

theorem lift_of_no_witness (hx : AlgebraicIndependent ℚ x) (hx' : IsUnit (block x))
    {s : Set ℂ} (hs : s.Finite) (hs' : ∀ y ∈ s, IsAlgebraic (argField x) y)
    (h : ∀ y ∈ s, ∀ (m : ℕ), 0 < m → ∀ a, SameLine a (y ^ m) → Witness G x a → False) :
    ∃ n : ℕ, 0 < n ∧ ∀ (g : GL ι ℂ), g ∈ G → (∀ i j, g i j ∈ qbar) →
      ∃ σ : ℂ ≃ₐ[qbar] ℂ, σ ∘ x = translate x (g ^ n).val ∧
        ∀ y ∈ s, SameLine (σ y) y := by
  let := hs.fintype
  choose n hn hp using fun y : s =>
    period_of_no_seed (G := G) hx hx' (hs' y y.prop) (fun m hm a ha hl seed =>
      h y y.prop m hm a hl (seed.witness hx ha).some)
  refine ⟨∏ y, n y, Finset.prod_pos fun i _ => hn i, fun g hg hg' => ?_⟩
  obtain ⟨σ, hσ⟩ := exists_translate_auto (ai_qbar_iff.mpr hx) hg'
  refine ⟨_, (pow_translate hg' hσ _).1, fun y hy => ?_⟩
  exact (hp ⟨y,hy⟩ g hg hg' σ hσ).pow_apply_of_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_univ _))

open Cardinal

theorem countable_field_adjoin (F : Type) [Field F] [Countable F] [Algebra F ℂ]
    {s : Set ℂ} (hs : s.Countable) :
    Countable (adjoin F s) :=
  mk_le_aleph0_iff.mp ((cardinalMk_adjoin_le F s).trans
    (sup_le (sup_le mk_le_aleph0 hs.le_aleph0) le_rfl))

theorem exists_indep_in (F : Type) [Field F] [Countable F] [Algebra F ℂ]
    (I : Type) [Countable I] {s : Set ℂ} (hs : ¬ s.Countable) :
    ∃ a : I → ℂ, (∀ i, a i ∈ s) ∧ AlgebraicIndependent F a := by
  obtain ⟨t, sub, ind, span⟩ := exists_basis_subset F s
  have ht : ¬ t.Countable := by
    intro ht
    have := countable_field_adjoin F ht
    exact hs ((Algebraic.countable (adjoin F t) ℂ).mono fun z hz => mem_acl.mp (span hz))
  have lt : ℵ₀ < #t := by
    rwa [← not_le, mk_le_aleph0_iff, Set.countable_coe_iff]
  obtain ⟨e⟩ : Nonempty (I ↪ t) := show #I ≤ #t from mk_le_aleph0.trans lt.le
  exact ⟨_, fun i => sub (e i).prop, ind.comp e e.injective⟩

theorem isUnit_of_indep {F : Type*} [Field F] [Algebra F ℂ] {a : Matrix ι ι ℂ}
    (ha : AlgebraicIndependent F (fun ij : ι × ι => a ij.1 ij.2)) :
    IsUnit a := by
  let m : Matrix ι ι (MvPolynomial (ι × ι) F) := .of (fun i j => X (i,j))
  have eval (b : Matrix ι ι ℂ) :
      aeval (fun ij : ι × ι => b ij.1 ij.2) m.det = b.det := by
    rw [AlgHom.map_det]
    congr 1
    exact Matrix.ext fun i j => aeval_X _ (i,j)
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro h
  have hm : m.det = 0 := ha (by rw [eval, h, map_zero])
  simpa [hm] using eval 1

private abbrev entries (p : GL ι ℂ) (ij : ι × ι) : ℂ := p ij.1 ij.2

private theorem exists_pad (p : GL ι ℂ) {s : Set ℂ} (hs : ¬ s.Countable) :
    ∃ M : GL ι ℂ, (∀ i j, M i j ∈ s) ∧ AlgebraicIndependent ℚ (entries (M*p)) := by
  have : Countable (matrixField ℚ p) :=
    countable_field_adjoin ℚ (Set.countable_range _)
  obtain ⟨a, mem, ha⟩ := exists_indep_in (matrixField ℚ p) (Coord ι Empty) hs
  have u : IsUnit (block a) := isUnit_of_indep (ha.comp Sum.inl Sum.inl_injective)
  refine ⟨u.unit, fun i j => mem (.inl (i,j)), ?_⟩
  exact ai_bot.mp (((translate_indep ha (matrixField_mem ℚ p)).comp
    Sum.inl Sum.inl_injective).mono_base bot_le)

private theorem finite_basis_for
    (K : IntermediateField ℚ ℂ) (S : Set ℂ) {s : Set ℂ}
    (fin : s.Finite) (span : s ⊆ (K.adjoinSet S).acl) :
    ∃ t ⊆ S, t.Finite ∧ AlgebraicIndependent K ((↑) : t → ℂ) ∧
      s ⊆ (K.adjoinSet t).acl := by
  obtain ⟨b, sub, ind, basis⟩ := K.exists_basis_subset' S
  have e : (K.adjoinSet S).acl ≤ (K.adjoinSet b).acl :=
    acl_le_acl.mpr (adjoinSet_le_iff.mpr
      ⟨(le_adjoinSet _ _).trans (le_acl _), basis⟩)
  have h (z) (hz : z ∈ s) : z ∈ (K.adjoinSet (Set.range ((↑) : b → ℂ))).acl := by
    rw [Subtype.range_coe]
    exact e (span hz)
  choose f hf using fun z : s => mem_acl_adjoinSet_range.mp (h z z.prop)

  let t := ⋃ z, Subtype.val '' (f z : Set b)
  have ht : t ⊆ b := by
    apply Set.iUnion_subset
    rintro z _ ⟨a, -, rfl⟩
    exact a.prop
  have := fin.to_subtype
  refine ⟨t, ht.trans sub, Set.finite_iUnion (fun z => (f z).finite_toSet.image _),
    ind.mono ht, fun z hz => ?_⟩
  let i : s := ⟨z,hz⟩
  have sub' : Subtype.val '' (f i : Set b) ⊆ t :=
    Set.subset_iUnion (fun j => Subtype.val '' (f j : Set b)) i
  exact acl_mono (adjoinSet_mono (K := K) le_rfl sub') (hf i)

variable {S : IntermediateField qbar ℂ} {M p : GL ι ℂ} {s : Set ℂ}

private theorem field_le_padded (hm : ∀ i j, M i j ∈ S) :
    (S ⊔ matrixField qbar p).restrictScalars ℚ ≤
      (matrixField ℚ (M*p)).adjoinSet S := by
  rw [← restrictScalars_sup, sup_le_iff]
  refine ⟨fun _ h => subset_adjoinSet _ _ h, ?_⟩
  have hp : matrixField ℚ p ≤ (matrixField ℚ (M*p)).adjoinSet S := by
    nth_rw 1 [← inv_mul_cancel_left M p]
    refine matrixField_mul_le ?_ (le_adjoinSet _ _)
    rw [matrixField_inv]
    exact matrixField_le_iff.mpr fun i j => subset_adjoinSet _ _ (hm i j)
  refine (restrictScalars_adjoin ℚ qbar (Set.range (entries p))).le.trans (adjoin_le_iff.mpr ?_)
  exact Set.union_subset (fun a ha => subset_adjoinSet _ _ (S.algebraMap_mem ⟨a,ha⟩))
    (adjoin_le_iff.mp hp)

private theorem lift_indep_block {s : Set ℂ} (ind : AlgebraicIndependent ℚ (entries p))
    (fin : s.Finite) (alg : s ⊆ ((matrixField ℚ p).adjoinSet S).acl)
    (h : ∀ {ν : Type} [Fintype ν] (z : ν → ℂ), (∀ i, z i ∈ S) →
      ∀ y ∈ s, ∀ (m : ℕ), 0 < m → ∀ a, SameLine a (y ^ m) →
      Witness G (glueCoords p.val z) a → False) :
    ∃ n : ℕ, 0 < n ∧ ∀ (g : GL ι ℂ), g ∈ G → (∀ i j, g i j ∈ qbar) →
      ∃ σ : ℂ ≃ₐ[qbar] ℂ, GeneralLinearGroup.map σ.toAlgHom.toRingHom p = p * g ^ n ∧
        ∀ y ∈ s, SameLine (σ y) y := by
  obtain ⟨t, sub, ft, it, span⟩ := finite_basis_for (matrixField ℚ p) S fin alg
  let := ft.fintype
  let z : t → ℂ := Subtype.val
  let x := glueCoords p.val z
  have ix : AlgebraicIndependent ℚ x :=
    ai_sum_iff.mpr ⟨ind, it⟩
  have le : (matrixField ℚ p).adjoinSet t ≤ argField x := by
    rw [adjoinSet_le_iff, matrixField_le_iff]
    exact ⟨fun i j => subset_adjoin _ _ ⟨Sum.inl (i,j), rfl⟩,
      fun a ha => subset_adjoin _ _ ⟨Sum.inr ⟨a,ha⟩, rfl⟩⟩

  obtain ⟨n, hn, lift⟩ := lift_of_no_witness (G := G) ix p.isUnit fin
    (fun _ hy => mem_acl.mp (acl_mono le (span hy))) (h z fun i => sub i.prop)
  refine ⟨n, hn, fun g hg hg' => ?_⟩
  obtain ⟨σ, hσ, lines⟩ := lift g hg hg'
  exact ⟨σ, Units.ext (congrArg block hσ), lines⟩

theorem lift_matrix_of_no_witness
    (hS : ¬ (S : Set ℂ).Countable)
    (hy : IsAlgebraic ↥(S ⊔ matrixField qbar p) y)
    (h : ∀ M : GL ι ℂ, (∀ i j, M i j ∈ S) →
      ∀ {ν : Type} [Fintype ν] (z : ν → ℂ), (∀ i, z i ∈ S) →
      ∀ c ∈ S, ∀ m : ℕ, Witness G (glueCoords (M*p).val z) (c * y ^ m) → False)
    (fin : s.Finite) (small : s ⊆ S) :
    ∃ n : ℕ, 0 < n ∧ ∀ (g : GL ι ℂ), g ∈ G → (∀ i j, g i j ∈ qbar) →
      ∃ σ : ℂ ≃ₐ[qbar] ℂ, GeneralLinearGroup.map σ.toAlgHom.toRingHom p = p * g ^ n ∧
        SameLine (σ y) y ∧ ∀ a ∈ s, σ a = a := by
  obtain ⟨M, hm, ind⟩ := exists_pad p hS
  let t := s ∪ Set.range (entries M)
  let u := t ∪ (· + 1) '' t
  have ft := fin.union (Set.finite_range (entries M))
  have fu : (insert y u).Finite := (ft.union (ft.image _)).insert _
  have st : t ⊆ S := Set.union_subset small (Set.range_subset_iff.mpr fun i => hm i.1 i.2)
  have su : u ⊆ S := Set.union_subset st (Set.image_subset_iff.mpr
    fun _ ha => add_mem (st ha) (one_mem _))
  have alg : insert y u ⊆ ((matrixField ℚ (M*p)).adjoinSet S).acl := by
    rintro _ (rfl|ha)
    · exact acl_mono (field_le_padded hm) (mem_acl.mpr hy)
    · exact le_acl _ (subset_adjoinSet _ _ (su ha))
  obtain ⟨n, hn, lift⟩ := lift_indep_block (G := G) ind fu alg (by
    intro ν _ z hz b hb m _ a ha
    obtain ⟨c, hc, -, rfl⟩ := ha
    have cs : c ∈ S := S.algebraMap_mem ⟨c,hc⟩
    rcases hb with (rfl|hb)
    · exact h M hm z hz c cs m
    · simpa only [pow_zero, mul_one] using
        h M hm z hz _ (mul_mem cs (pow_mem (su hb) m)) 0)

  refine ⟨n, hn, fun g hg hg' => ?_⟩
  obtain ⟨σ, hp, lines⟩ := lift g hg hg'
  have fixed (a) (ha : a ∈ t) : σ a = a :=
    SameLine.eq_of_add_one σ (lines _ (.inr (.inl ha)))
      (lines _ (.inr (.inr ⟨_,ha,rfl⟩)))
  refine ⟨σ, ?_, lines _ (.inl rfl), fun a ha => fixed a (.inl ha)⟩
  have hM : GeneralLinearGroup.map σ.toAlgHom.toRingHom M = M :=
    Units.ext (Matrix.ext fun i j => fixed (M i j) (.inr ⟨(i,j), rfl⟩))
  rwa [map_mul, hM, mul_assoc, mul_right_inj] at hp

end

end OAI.NumberTheory.Transcendence.Exponential.Displacement
end
end

-- OpenAI math · OAI.NumberTheory.Vojta.Geometry.Boundary.IntegralBound
section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Boundary

open OAI.NumberTheory.Transcendence.Arith Filter
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open MvPolynomial

variable {I : Type} [Fintype I] [DecidableEq I]

section

variable {K : Type} [Field K] [CharZero K]

def diffMatrix (D : I → Derivation ℚ K K) (y : I → K) : Matrix I I K :=
  Matrix.of fun i j => D i (y j)

variable {D : I → Derivation ℚ K K} {x y : I → K}

lemma det_diffMatrix (h : jac D y ≠ 0) :
    (diffMatrix D y).det = (∏ i, y i) * jac D y := by
  rw [jac, ← Matrix.det_mul_row]
  congr 1
  ext i j
  exact (mul_div_cancel₀ _ (ne_zero_of_jac h j)).symm

lemma det_diffMatrix_ne (h : jac D y ≠ 0) : (diffMatrix D y).det ≠ 0 := by
  rw [det_diffMatrix h]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => ne_zero_of_jac h i) h

lemma independent (h : jac D y ≠ 0) : AlgebraicIndependent ℤ y := by
  suffices hy : AlgebraicIndependent ℚ y from hy.restrictScalars (Int.cast_injective)
  rw [OAI.NumberTheory.Transcendence.Fields.ai_iff_li_differential]
  let L := LinearMap.pi fun i => (D i).liftKaehlerDifferential
  apply LinearIndependent.of_comp L
  have he : L ∘ ((KaehlerDifferential.D ℚ K) ∘ y) = (diffMatrix D y).col :=
    funext fun _ => funext fun i => (D i).liftKaehlerDifferential_comp_D _
  rw [he]
  exact Matrix.linearIndependent_cols_of_det_ne_zero (det_diffMatrix_ne h)

omit [DecidableEq I] in

lemma chain_rule (δ : Derivation ℚ K K) (x : I → K) (p : MvPolynomial I ℤ) :
    δ (aeval x p) = ∑ j, aeval x (pderiv j p) * δ (x j) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, map_add, hp, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp [Pi.single_apply, apply_ite]

variable {Z : MvPolynomial I ℤ} {N : I → MvPolynomial I ℤ}

omit [DecidableEq I] in
lemma chain_step (δ : Derivation ℚ K K) (z : K) (P : MvPolynomial I ℤ)
    (he : aeval x P = aeval x Z * z) :
    (∑ k, aeval x (Z * pderiv k P - P * pderiv k Z) * δ (x k)) =
      (aeval x Z)^2 * δ z := by
  simp only [map_sub, map_mul, sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← chain_rule]
  rw [he, δ.leibniz, smul_eq_mul, smul_eq_mul]
  ring

lemma eval_clearedJac (hx : jac D x ≠ 0) (hy : jac D y ≠ 0)
    (h : ∀ i, aeval x (N i) = aeval x Z * y i) :
    aeval x (Jacobian.clearedJacobian Z N) =
      ((aeval x Z ^ 2) ^ Fintype.card I / (diffMatrix D x).det) * jac D y * ∏ i, y i := by
  let J := (aeval x).mapMatrix (Matrix.of fun i j =>
    Z * pderiv j (N i) - N i * pderiv j Z)
  have he : J * (diffMatrix D x).transpose =
      (aeval x Z ^ 2) • (diffMatrix D y).transpose := by
    ext i j
    rw [Matrix.mul_apply]
    exact chain_step (D j) _ _ (h i)
  have he' := congrArg Matrix.det he
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul, Matrix.det_transpose,
    det_diffMatrix hy] at he'
  rw [Jacobian.clearedJacobian, AlgHom.map_det, div_mul_eq_mul_div, div_mul_eq_mul_div,
    eq_div_iff (det_diffMatrix_ne hx)]
  exact he'.trans (by ring)

end

namespace Menu

variable {A S : Type} {μ : Scale S} (M : Menu μ I A)

def x : I → μ.K := fun i => μ.q (M.y M.base i)

def specialize (P : MvPolynomial I ℤ) (s : S) : ℚ := aeval (M.values s M.base) P

lemma q_specialize (P : MvPolynomial I ℤ) :
    μ.q (M.specialize P) = aeval M.x P := by
  have he : M.specialize P = aeval (M.y M.base) P := funext fun s =>
    (comp_aeval_apply _ ((Pi.evalRingHom (fun _ => ℚ) s).toIntAlgHom) P).symm
  rw [he]
  exact comp_aeval_apply _ μ.q.toIntAlgHom P

lemma specializes_ne {P : MvPolynomial I ℤ} (h : P ≠ 0) :
    ∀ᶠ s in μ.l, M.specialize P s ≠ 0 := by
  have hi : AlgebraicIndependent ℤ M.x := independent (M.jac_ne M.base)
  rw [← Scale.q_ne_zero, M.q_specialize, ← map_zero (aeval (R := ℤ) M.x)]
  exact fun he => h (hi he)

lemma cast_eval {t : I → ℤ} {s : S} (h : ∀ i, (t i : ℚ) = M.y M.base i s)
    (P : MvPolynomial I ℤ) : (eval t P : ℚ) = M.specialize P s := by
  have he : (fun i => (t i : ℚ)) = M.values s M.base := funext h
  rw [← aeval_eq_eval, specialize, ← he]
  exact comp_aeval_apply _ (algebraMap ℤ ℚ).toIntAlgHom P

open OAI.NumberTheory.Transcendence.Exponential.Displacement (clear_of_rat_adjoin)

lemma presentation [Fintype A] :
    ∃ (Z : MvPolynomial I ℤ) (N : A → I → MvPolynomial I ℤ) (r : S → ℚ),
      Z ≠ 0 ∧ (∀ a i, N a i ≠ 0) ∧ (∀ a, Jacobian.clearedJacobian Z (N a) ≠ 0) ∧
      ∀ᶠ s in μ.l,
        (∀ a i, M.specialize (N a i) s = M.specialize Z s * M.y a i s) ∧
        (∀ a, M.specialize (Jacobian.clearedJacobian Z (N a)) s =
          r s * M.j a s * ∏ i, M.y a i s) := by
  obtain ⟨Z, hZ, N', he⟩ := clear_of_rat_adjoin
    (x := M.x) (z := fun p : A × I => μ.q (M.y p.1 p.2))
    (fun p => M.generates p.1 p.2)
  let N a i := N' (a, i)
  have hN (a i) :
      aeval M.x (N a i) = aeval M.x Z * μ.q (M.y a i) := (he (a, i)).symm
  have hx : jac M.D M.x ≠ 0 := M.jac_ne M.base
  obtain ⟨r, hr⟩ := μ.q_surjective
    ((aeval M.x Z ^ 2) ^ Fintype.card I / (diffMatrix M.D M.x).det)
  have hr0 : μ.q r ≠ 0 := by
    rw [hr]
    exact div_ne_zero (pow_ne_zero _ (pow_ne_zero _ hZ)) (det_diffMatrix_ne hx)
  have hdet (a) :
      aeval M.x (Jacobian.clearedJacobian Z (N a)) = μ.q r * μ.q (M.j a) * ∏ i, μ.q (M.y a i) := by
    rw [hr, M.jacobian]
    exact eval_clearedJac hx (M.jac_ne a) (hN a)
  have nz {P : MvPolynomial I ℤ} (h : aeval M.x P ≠ 0) : P ≠ 0 := by
    rintro rfl
    exact h (map_zero _)
  refine ⟨Z, N, r, nz hZ, fun a i => nz ?_, fun a => nz ?_, eventually_and.mpr ⟨?_, ?_⟩⟩
  · rw [hN]
    exact mul_ne_zero hZ (M.y_ne a i)
  · rw [hdet]
    exact mul_ne_zero (mul_ne_zero hr0 (M.j_ne a))
      (Finset.prod_ne_zero_iff.mpr fun i _ => M.y_ne a i)
  · refine eventually_all.mpr fun a => eventually_all.mpr fun i =>
      (Scale.q_eq (y := M.specialize Z * M.y a i)).mp ?_
    rw [map_mul, M.q_specialize, M.q_specialize, hN]
  · refine eventually_all.mpr fun a => ?_
    have h : μ.q (M.specialize (Jacobian.clearedJacobian Z (N a))) = μ.q (r * M.j a * ∏ i, M.y a i) := by
      rw [map_mul, map_mul, map_prod, M.q_specialize, hdet]
    simpa only [Pi.mul_apply, Finset.prod_apply] using Scale.q_eq.mp h

omit [DecidableEq I] in
lemma local_identity (v : Place ℚ) {z j r : ℚ} {y : I → ℚ} {t : I → ℤ}
    (ht : ∀ i, (t i : ℚ) = y i)
    (hz : z ≠ 0) (he : z = r * j * ∏ i, y i) :
    Real.log (v.abv z) - arch v (∑ i, Real.log |(t i : ℝ)|) =
    logv v r + (logv v j - full v y) := by
  rw [he, mul_ne_zero_iff] at hz
  obtain ⟨hr, hj⟩ := mul_ne_zero_iff.mp hz.1
  have hy i : y i ≠ 0 := Finset.prod_ne_zero_iff.mp hz.2 i (Finset.mem_univ i)
  rw [← logv, he, logv_mul _ hz.1 hz.2, logv_mul _ hr hj, logv_prod _ _ hy]
  cases v with
  | inf v =>
    simp_rw [← ht, logv_intCast]
    rw [full, arch_eq rfl, add_sub_cancel_right, sub_zero]
  | fin v =>
    have hn i : logv (.fin v) (y i) ≤ 0 := (isIntegral_iff _).mp
      (IsIntegrallyClosed.isIntegral_iff.mpr ⟨_, ht i⟩) v
    rw [arch_eq_zero (Place.not_isInf_fin v), sub_zero, full]
    simp only [abs_of_nonpos (hn _), Finset.sum_neg_distrib, sub_neg_eq_add, add_assoc]

theorem bound_integral [Nonempty I] [Fintype A] [Nontrivial A]
    (hInt : Jacobian.IntegerJacobianBound) (hM : M.Integral) : M.Bound full := by
  classical
  intro c ε hε
  obtain ⟨B, hB, hB'⟩ := Scale.big_bound M.total_big
  obtain ⟨Z, N, r, hZ, hN, hd, he⟩ := M.presentation
  obtain ⟨P, H₀, hP, h⟩ := hInt I A Z N hZ hN hd _ (div_pos hε hB)
  have hH₀ : ∀ᶠ s in μ.l, H₀ ≤ B * μ.H s :=
    (μ.tends.const_mul_atTop hB).eventually (eventually_ge_atTop H₀)
  filter_upwards [hM, M.eventually_ne, he, hB', hH₀, M.specializes_ne hP,
    M.specializes_ne hZ, eventually_all.mpr (fun a => M.specializes_ne (hd a))]
    with s hi hy he' htotal hH hP' hZ' hd'
  choose t ht using fun a i => exists_int (hi a i)
  let x := t M.base
  have ht0 a i : t a i ≠ 0 :=
    Int.cast_ne_zero.mp (by rw [ht]; exact hy a i)
  have htH a i : |(t a i : ℝ)| ≤ Real.exp (B * μ.H s) := by
    apply (abs_le_exp_height _).trans
    rw [ht]
    exact Real.exp_le_exp.mpr ((M.height_le_total ..).trans htotal)
  have hcast (Q) : (eval x Q : ℚ) = M.specialize Q s := M.cast_eval (ht M.base) Q
  have nz {Q} (hQ : M.specialize Q s ≠ 0) : eval x Q ≠ 0 := by
    rwa [← hcast, Int.cast_ne_zero] at hQ
  have heval a i : eval x (N a i) = eval x Z * t a i := by
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_mul, hcast, hcast, ht, he'.1]
  have loc (v : Place ℚ) :
      Real.log (v.abv (eval x (Jacobian.clearedJacobian Z (N (c s v))))) -
        arch v (∑ i, Real.log |(t (c s v) i : ℝ)|) =
      logv v (r s) + M.gain full s (c s) v := by
    rw [hcast]
    exact local_identity v (ht _) (hd' _) (he'.2 _)
  have est := h x t (nz hP') (ht0 _) ht0 (nz hZ') (fun a => nz (hd' a)) heval
    _ hH (htH _) htH (c s)
  rw [funext loc, ((hasMean_logv _).add (M.light_gain_full _ _).hasMean).eq,
    zero_add, ← mul_assoc, div_mul_cancel₀ _ hB.ne'] at est
  exact est

end Menu

end OAI.NumberTheory.Vojta.Geometry.Boundary
end
end

-- OpenAI math · OAI.NumberTheory.Vojta.Geometry.Boundary.AuxiliaryCoordinates
section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Boundary
open OAI.NumberTheory.Transcendence.Arith Filter Asymptotics

variable {S : Type} {μ : Scale S}

variable (μ) in
def noise (a : ℝ) (s : S) : ℕ := ⌊Real.exp a * μ.H s⌋₊ + 1

lemma noise_little (μ : Scale S) (a : ℝ) :
    (fun s => height (noise μ a s : ℚ)) =o[μ.l] μ.H := by
  have hlog : (fun s => Real.log (μ.H s)) =o[μ.l] μ.H :=
    Real.isLittleO_log_id_atTop.comp_tendsto μ.tends
  refine IsBigO.trans_isLittleO (isBigO_iff.mpr ⟨2, ?_⟩) hlog
  filter_upwards [μ.tends.eventually (eventually_ge_atTop (Real.exp a + 1))] with s hs
  have h1 : 1 ≤ μ.H s := (le_add_of_nonneg_left (Real.exp_pos a).le).trans hs
  have h0 : 0 < μ.H s := zero_lt_one.trans_le h1
  have hn : (noise μ a s : ℝ) ≤ μ.H s ^ 2 := by
    rw [noise, Nat.cast_add, Nat.cast_one]
    calc
      _ ≤ Real.exp a * μ.H s + μ.H s := add_le_add (Nat.floor_le (by positivity)) h1
      _ ≤ _ := by
        rw [← add_one_mul, sq]
        gcongr
  rw [Real.norm_of_nonneg (height_nonneg _), Real.norm_of_nonneg (Real.log_nonneg h1),
    ← Int.cast_natCast, height_intCast, Int.norm_eq_abs, Int.cast_natCast,
    abs_of_nonneg (Nat.cast_nonneg _), ← Real.log_rpow h0, Real.rpow_two]
  exact Real.log_le_log (by positivity) (max_le (one_le_pow₀ h1) hn)

lemma noise_uncountable (μ : Scale S) :
    ¬ (Set.range fun a => μ.q (fun s => noise μ a s)).Countable := by
  suffices h : Function.Injective (fun a => μ.q (fun s => noise μ a s)) by
    intro hc
    exact Set.not_countable_univ (by simpa using hc.preimage h)
  apply Function.Injective.of_lt_imp_ne
  intro a b hab he
  have he' := Scale.q_eq.mp he
  have hpos : 0 < Real.exp b - Real.exp a := sub_pos.mpr (Real.exp_lt_exp.mpr hab)
  obtain ⟨s, heq, h0, h⟩ := (he'.and (μ.nonneg.and
    ((μ.tends.const_mul_atTop hpos).eventually (eventually_ge_atTop 1)))).exists
  have heq' : ⌊Real.exp a * μ.H s⌋₊ = ⌊Real.exp b * μ.H s⌋₊ :=
    Nat.add_right_cancel (Nat.cast_injective heq)
  have hl := Nat.lt_floor_add_one (Real.exp b * μ.H s)
  rw [← heq'] at hl
  rw [sub_mul] at h
  exact lt_irrefl _ (lt_of_lt_of_le hl
    ((add_le_add (Nat.floor_le (by positivity)) h).trans (add_sub_cancel _ _).le))

section

open Cardinal IntermediateField

variable {E : Type} [Field E]

theorem countable_field_adjoin (F : Type) [Field F] [Countable F] [Algebra F E]
    {s : Set E} (hs : s.Countable) :
    Countable (adjoin F s) :=
  mk_le_aleph0_iff.mp ((cardinalMk_adjoin_le F s).trans
    (sup_le (sup_le mk_le_aleph0 hs.le_aleph0) le_rfl))

theorem exists_indep_in (F : Type) [Field F] [Countable F] [Algebra F E]
    (I : Type) [Countable I] {s : Set E} (hs : ¬ s.Countable) :
    ∃ a : I → E, (∀ i, a i ∈ s) ∧ AlgebraicIndependent F a := by
  obtain ⟨t, sub, ind, span⟩ := exists_basis_subset F s
  have ht : ¬ t.Countable := by
    intro ht
    have := countable_field_adjoin F ht
    exact hs ((Algebraic.countable (adjoin F t) E).mono fun z hz => mem_acl.mp (span hz))
  have lt : ℵ₀ < #t := by
    rwa [← not_le, mk_le_aleph0_iff, Set.countable_coe_iff]
  obtain ⟨e⟩ : Nonempty (I ↪ t) := show #I ≤ #t from mk_le_aleph0.trans lt.le
  exact ⟨_, fun i => sub (e i).prop, ind.comp e e.injective⟩

end

variable {I A J : Type} [Fintype I] [DecidableEq I]

section

variable {K : Type} [Field K] [Algebra ℚ K]

lemma ld_mul (D : Derivation ℚ K K) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    ld D (x * y) = ld D x + ld D y := by
  unfold ld
  rw [D.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

lemma ld_zpow (D : Derivation ℚ K K) {x : K} (hx : x ≠ 0) (n : ℤ) :
    ld D (x ^ n) = ld D x * n := by
  unfold ld
  rw [D.leibniz_zpow, zsmul_eq_mul, smul_eq_mul, zpow_sub₀ hx, zpow_one]
  field_simp

lemma jac_expand [Fintype J] [DecidableEq J]
    (D : I → Derivation ℚ K K) {E : J → Derivation ℚ K K}
    {y : I → K} {z : J → K} (hy : ∀ i, y i ≠ 0) (hz : ∀ j, z j ≠ 0)
    (hzero : ∀ j i, ld (E j) (y i) = 0)
    (hid : ∀ j k, ld (E j) (z k) = if j = k then 1 else 0)
    (key : I → J) (n : I → ℤ) :
    jac (Sum.elim D E)
        (Sum.elim (fun i => y i * z (key i) ^ n i) z) = jac D y := by
  let A := Matrix.of fun i k => ld (D i) (y k)
  let B := Matrix.of fun i j => ld (D i) (z j)
  let C := Matrix.of fun j i => if j = key i then (n i : K) else 0
  let z' (i) := y i * z (key i) ^ n i
  have hld (δ : Derivation ℚ K K) i :
      ld δ (z' i) = ld δ (y i) + ld δ (z (key i)) * n i := by
    rw [ld_mul _ (hy _) (zpow_ne_zero _ (hz _)), ld_zpow _ (hz _)]
  have he :
      (Matrix.of fun a b => ld (Sum.elim D E a) (Sum.elim z' z b)) =
        Matrix.fromBlocks (A + B * C) B C 1 := by
    ext (i|j) (k|k)
    · simp [hld, Matrix.mul_apply, A, B, C, mul_ite]
    · rfl
    · simp [hld, hzero, hid, C, ite_mul]
    · simp [hid, Matrix.one_apply]
  rw [jac, he, Matrix.det_fromBlocks_one₂₂, add_sub_cancel_right]
  rfl

end

namespace Menu

variable {M : Menu μ I A}

section

variable [DecidableEq J]

structure GoodAux (M : Menu μ I A) (t : J → S → ℚ) (E : J → Derivation ℚ μ.K μ.K) :
    Prop where
  ne (j) : μ.q (t j) ≠ 0
  moderate (j) : μ.Moderate (t j)
  zero (j) {x} : x ∈ M.ground → ld (E j) x = 0
  identity (j k) : ld (E j) (μ.q (t k)) = if j = k then 1 else 0

lemma exists_aux [Finite J] (M : Menu μ I A) (r : J → S → ℚ)
    (hr : ∀ j, μ.Moderate (r j)) (hr0 : ∀ j s, r j s ≠ 0) :
    ∃ (u : J → S → ℚ), ∃ E,
      (∀ j, (fun s => height (u j s)) =o[μ.l] μ.H) ∧
      (∀ j s, IsIntegral ℤ (u j s)) ∧ GoodAux M (r * u) E := by
  let U := Set.range (fun i => μ.q (M.y M.base i)) ∪ Set.range (fun j => μ.q (r j))
  let F := IntermediateField.adjoin ℚ U
  have hF : M.ground ≤ F := IntermediateField.adjoin.mono _ _ _ Set.subset_union_left
  have : Countable F := countable_field_adjoin ℚ
    ((Set.countable_range _).union (Set.countable_range _))
  obtain ⟨x, hx, hi⟩ := exists_indep_in F J (noise_uncountable μ)
  choose a ha using hx
  let u (j) (s) : ℚ := noise μ (a j) s

  have hx0 j : x j ≠ 0 := hi.ne_zero j
  choose d hd using fun j =>
    OAI.NumberTheory.Transcendence.Fields.exists_derivation hi (fun k => if j = k then x k else 0)
  let E j := (d j).restrictScalars ℚ
  have hz j {z} (hz : z ∈ F) : ld (E j) z = 0 := by
    have hdz : E j z = 0 := (d j).map_algebraMap ⟨z, hz⟩
    rw [ld, hdz, zero_div]
  have hu j : (fun s => height (u j s)) =o[μ.l] μ.H := noise_little _ _
  have he j : μ.q ((r * u) j) = μ.q (r j) * x j := by
    rw [← ha j]
    exact map_mul μ.q (r j) (u j)
  have hr' j : μ.q (r j) ≠ 0 := Scale.q_ne_zero.mpr (.of_forall (hr0 j))
  refine ⟨u, E, hu, fun _ _ => isIntegral_natCast _,
    ⟨fun j => ?_, fun j => (hr j).mul (hu j).isBigO, fun j _ h => hz j (hF h), fun j k => ?_⟩⟩
  · rw [he]; exact mul_ne_zero (hr' j) (hx0 j)
  · have hm : μ.q (r k) ∈ F :=
      IntermediateField.subset_adjoin _ _ (Or.inr ⟨k, rfl⟩)
    have hed : E j (x k) = _ := hd j k
    rw [he, ld_mul _ (hr' k) (hx0 k), hz j hm, zero_add, ld, hed]
    split
    · exact div_self (hx0 k)
    · exact zero_div _

end

section

structure Expansion (M : Menu μ I A) (J B : Type) where
  key : A × B → I → J
  n : A × B → I → ℤ
  w : A × B → J → S → ℚ
  w_ne (p j) : μ.q (w p j) ≠ 0
  w_mem (p j) : μ.q (w p j) ∈ M.ground
  w_mod (p j) : μ.Moderate (w p j)

variable {B : Type}

def Expansion.z (e : Expansion M J B) (t : J → S → ℚ) (p : A × B) (j : J) : S → ℚ :=
  e.w p j * t j

def Expansion.coords (e : Expansion M J B) (t : J → S → ℚ) (p : A × B) :
    I ⊕ J → S → ℚ :=
  Sum.elim (fun i => M.y p.1 i * e.z t p (e.key p i) ^ e.n p i) (e.z t p)

end

namespace Expansion

variable {B : Type} (e : Expansion M J B)

lemma coords_left (t p i) :
    μ.q (e.coords t p (.inl i)) =
      μ.q (M.y p.1 i) * μ.q (e.z t p (e.key p i)) ^ e.n p i := by
  rw [coords, Sum.elim_inl, map_mul, Scale.q_zpow]

section

variable [DecidableEq J] {t : J → S → ℚ} {E : J → Derivation ℚ μ.K μ.K}

lemma z_ne (ht : GoodAux M t E) (p j) : μ.q (e.z t p j) ≠ 0 := by
  rw [z, map_mul]
  exact mul_ne_zero (e.w_ne _ _) (ht.ne j)

lemma generates (ht : GoodAux M t E) (b : B) (p k) :
    μ.q (e.coords t p k) ∈ IntermediateField.adjoin ℚ
      (Set.range fun k' => μ.q (e.coords t (M.base, b) k')) := by
  let a := (M.base, b)
  let F := IntermediateField.adjoin ℚ (Set.range fun k' => μ.q (e.coords t a k'))
  have mem k' : μ.q (e.coords t a k') ∈ F := IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩
  have hz j : μ.q (e.z t a j) ∈ F := mem (.inr j)
  have hF : M.ground ≤ F := by
    rw [ground, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    have h := F.div_mem (mem (.inl i)) (zpow_mem (hz (e.key a i)) (e.n a i))
    rw [coords_left, mul_div_cancel_right₀ _ (zpow_ne_zero _ (e.z_ne ht a _))] at h
    exact h

  have ht' j : μ.q (t j) ∈ F := by
    have h := F.div_mem (hz j) (hF (e.w_mem a j))
    rw [z, map_mul, mul_div_cancel_left₀ _ (e.w_ne a j)] at h
    exact h
  have hz' j : μ.q (e.z t p j) ∈ F := by
    rw [z, map_mul]
    exact F.mul_mem (hF (e.w_mem p j)) (ht' j)
  cases k with
  | inr j => exact hz' j
  | inl i =>
    rw [coords_left]
    exact F.mul_mem (hF (M.y_mem _ _)) (zpow_mem (hz' _) _)

def expand [Fintype J] [Nonempty B] (ht : GoodAux M t E) : Menu μ (I ⊕ J) (A × B) where
  D := Sum.elim M.D E
  y := e.coords t
  j p := M.j p.1
  base := (M.base, Classical.ofNonempty)
  generates := e.generates ht _
  moderate p k := by
    have hz j : μ.Moderate (e.z t p j) := (e.w_mod p j).mul (ht.moderate j)
    cases k with
    | inr j => exact hz j
    | inl i => exact (M.moderate _ _).mul ((hz _).zpow _)
  j_ne p := M.j_ne p.1

  jacobian p := by
    let z' j := μ.q (e.z t p j)
    have he : (fun k => μ.q (e.coords t p k)) =
        Sum.elim (fun i => μ.q (M.y p.1 i) * z' (e.key p i) ^ e.n p i) z' := by
      funext k
      cases k with
      | inl i => exact e.coords_left t p i
      | inr => rfl
    rw [M.jacobian, he]
    symm
    apply jac_expand _ (M.y_ne _) (e.z_ne ht p)
    · exact fun j i => ht.zero j (M.y_mem _ i)
    · intro j k
      rw [z, map_mul, ld_mul _ (e.w_ne _ _) (ht.ne _),
        ht.zero j (e.w_mem p k), zero_add, ht.identity]

end

def factor (u : J → S → ℚ) (s : S) (p : A × B) : I ⊕ J → ℚ :=
  Sum.elim (fun i => u (e.key p i) s ^ e.n p i) (fun j => u j s)

lemma coords_mul (r u : J → S → ℚ) (p k s) :
    e.coords (r * u) p k s = e.coords r p k s * e.factor u s p k := by
  cases k with
  | inr j => exact (mul_assoc (e.w p j s) _ _).symm
  | inl i =>
    simp only [coords, factor, Sum.elim_inl, z, Pi.mul_apply, Pi.pow_apply]
    rw [← mul_assoc (e.w _ _ _), mul_zpow, mul_assoc]

variable {u : J → S → ℚ}

lemma factor_integral (hu : ∀ j s, IsIntegral ℤ (u j s)) (hn : ∀ p i, 0 ≤ e.n p i) (s p k) :
    IsIntegral ℤ (e.factor u s p k) := by
  cases k with
  | inr j => exact hu j s
  | inl i =>
    rw [factor, Sum.elim_inl, ← Int.toNat_of_nonneg (hn p i), zpow_natCast]
    exact (hu _ s).pow _

lemma factor_little (hu : ∀ j, (fun s => height (u j s)) =o[μ.l] μ.H) (p k) :
    (fun s => height (e.factor u s p k)) =o[μ.l] μ.H := by
  cases k with
  | inr j => exact hu j
  | inl i =>
    have hz (x : ℚ) (n : ℤ) : height (x ^ n) = n.natAbs * height x := by
      cases n with
      | ofNat n => exact height_pow x n
      | negSucc n => exact (height_inv _).trans (height_pow x n.succ)
    simp only [factor, Sum.elim_inl, hz]
    exact (hu _).const_mul_left _

variable [Fintype J]

lemma full_subadd (r u : J → S → ℚ) (s p v) :
    full v (fun k => e.coords (r * u) p k s) ≤
      full v (fun k => e.coords r p k s) + full v (e.factor u s p) := by
  have h (x y : ℚ) : |logv v (x * y)| ≤ |logv v x| + |logv v y| := by
    by_cases h : x * y = 0
    · simp only [h, logv, map_zero, Real.log_zero, abs_zero]; positivity
    have h := mul_ne_zero_iff.mp h
    rw [logv_mul v h.1 h.2]
    exact abs_add_le _ _
  cases v with
  | inf => simp [full]
  | fin =>
    simp only [full, coords_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun _ _ => h _ _)

open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height

private lemma choose_place {B : Type} [Nonempty B] {P : S → Place ℚ → B → Prop}
    (h : ∀ᶠ s in μ.l, ∀ v, ∃ b, P s v b) :
    ∃ b : S → Place ℚ → B, ∀ᶠ s in μ.l, ∀ v, P s v (b s v) :=
  ⟨fun s v => Classical.epsilon (P s v),
    h.mono (fun _ hs v => Classical.epsilon_spec (hs v))⟩

theorem transfer [Fintype A] [Fintype B] [Nonempty B] [DecidableEq J]
    (integral : Prop)
    (hstep : ∀ M' : Menu μ (I ⊕ J) (A × B), (integral → M'.Integral) → M'.Bound full)
    (r : J → S → ℚ) (hr : ∀ j, μ.Moderate (r j)) (hr0 : ∀ j s, r j s ≠ 0)
    (hi : integral → (∀ p i, 0 ≤ e.n p i) ∧ ∀ p k s, IsIntegral ℤ (e.coords r p k s))
    (c : S → Place ℚ → A) {cost : Place ℚ → (I → ℚ) → ℝ}
    (hc : ∀ᶠ s in μ.l, Light (M.gain cost s (c s))) (δ : ℝ) (hδ : 0 ≤ δ)
    (hloc : ∀ᶠ s in μ.l, ∀ v, ∃ b, full v (fun k => e.coords r (c s v, b) k s) ≤
      cost v (M.values s (c s v)) + δ * full v (M.values s (c s v)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in μ.l, mean (M.gain cost s (c s)) ≤ ε * μ.H s + δ * M.total s := by
  obtain ⟨b, hb⟩ := choose_place hloc
  let c' s v := (c s v, b s v)
  obtain ⟨u, E, hu, hui, ht⟩ := M.exists_aux r hr hr0
  let M' := e.expand ht
  have hbound : M'.Bound full := by
    apply hstep
    intro h
    refine .of_forall fun s p k => ?_
    change IsIntegral ℤ (e.coords (r * u) p k s)
    rw [e.coords_mul]
    exact ((hi h).2 p k s).mul (e.factor_integral hui (hi h).1 s p k)
  have hlittle :
      (fun s => ∑ p, ∑ k, 2 * height (e.factor u s p k)) =o[μ.l] μ.H :=
    .fun_sum fun p _ => .fun_sum fun k _ => (e.factor_little hu p k).const_mul_left _
  filter_upwards [hc, hb, hbound c' (half_pos hε), Scale.little_bound hlittle (half_pos hε)]
    with s hL hb' hM' hsmall

  have hnoise := (mean_full_le (e.factor u s) (c' s)).trans hsmall
  have hfull := mean_full_le (M.values s) (c s)
  have hm := ((M'.light_gain_full s (c' s)).hasMean.add
    (light_choice (c' s) (fun p => light_full (e.factor u s p))).hasMean).add
    ((light_choice (c s) (fun a => light_full (M.values s a))).hasMean.const_mul δ)
  conv_rhs => lhs; rw [← add_halves ε, add_mul]
  refine (hL.hasMean.le hm (fun v => ?_)).trans
    (add_le_add (add_le_add hM' hnoise) (mul_le_mul_of_nonneg_left hfull hδ))
  have h : full v (M'.values s (c' s v)) ≤ cost v (M.values s (c s v)) +
      δ * full v (M.values s (c s v)) + full v (e.factor u s (c' s v)) :=
    (e.full_subadd r u s _ v).trans (add_le_add_left (hb' v) _)
  unfold gain
  rw [show M'.j (c' s v) = M.j (c s v) from rfl]
  linarith only [h]

end Expansion
end Menu
end OAI.NumberTheory.Vojta.Geometry.Boundary
end
end

-- OpenAI math · OAI.NumberTheory.Vojta.Geometry.Boundary.TruncatedCosts
section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Boundary.Menu

open OAI.NumberTheory.Transcendence.Arith Filter
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height

variable {S I A : Type} [Fintype I] [DecidableEq I] {μ : Scale S} (M : Menu μ I A)

namespace Denominator

variable [DecidableEq A]

def expand : M.Expansion (A × I) (A × I → Bool) where
  key p i := (p.1, i)
  n _ _ := 1
  w p j := if j.1 ≠ p.1 ∧ p.2 j then M.y j.1 j.2 else 1
  w_ne p j := by
    split
    · exact M.y_ne _ _
    · rw [map_one]; exact one_ne_zero
  w_mem p j := by
    split
    · exact M.y_mem _ _
    · rw [map_one]; exact M.ground.one_mem
  w_mod p j := by
    split
    · exact M.moderate _ _
    · exact Scale.moderate_one

variable (r : A × I → S → ℚ)

lemma right (p j s) :
    (expand M).coords r p (.inr j) s =
      if j.1 ≠ p.1 ∧ p.2 j then M.y j.1 j.2 s * r j s else r j s := by
  change ((if j.1 ≠ p.1 ∧ p.2 j then M.y j.1 j.2 else 1) * r j) s = _
  split
  · rfl
  · rw [one_mul]

lemma own (p i s) : (expand M).coords r p (.inr (p.1, i)) s = r (p.1, i) s := by
  simp [right]

lemma left (p i s) :
    (expand M).coords r p (.inl i) s = M.y p.1 i s * r (p.1, i) s := by
  change (M.y p.1 i * (expand M).coords r p (.inr (p.1, i)) ^ (1 : ℤ)) s = _
  rw [zpow_one, Pi.mul_apply, own]

lemma pair (v : Place ℚ) {x d : ℚ} (hx : x ≠ 0) (hd : d ≠ 0)
    (he : logv v d = -max (logv v x) 0) :
    |logv v (x * d)| + |logv v d| = |logv v x| := by
  rw [logv_mul v hx hd, he]
  rcases le_total (logv v x) 0 with h | h
  · rw [max_eq_right h, neg_zero, add_zero, abs_zero, add_zero]
  · rw [max_eq_left h, add_neg_cancel, abs_zero, zero_add, abs_neg]

lemma choice [Fintype A] {s : S} (hy : ∀ a i, M.y a i s ≠ 0) (hr : ∀ j, r j s ≠ 0)
    (he : ∀ j (v : FinPlace ℚ), logv (.fin v) (r j s) =
      -max (logv (.fin v) (M.y j.1 j.2 s)) 0)
    (v : Place ℚ) (a : A) :
    ∃ b, full v (fun k => (expand M).coords r (a, b) k s) = full v (M.values s a) := by
  cases v with
  | inf => exact ⟨default, rfl⟩
  | fin w =>
    let v := Place.fin w
    let b (j : A × I) := decide (0 ≤ logv v (M.y j.1 j.2 s))
    have hz (j : A × I) (hj : j.1 ≠ a) :
        logv v ((expand M).coords r (a, b) (.inr j) s) = 0 := by
      rw [right]
      dsimp only
      by_cases h : 0 ≤ logv v (M.y j.1 j.2 s)
      · rw [ite_eq_left ⟨hj, decide_eq_true h⟩, logv_mul v (hy _ _) (hr _), he, max_eq_left h, add_neg_cancel]
      · rw [ite_eq_right (fun he' => h (of_decide_eq_true he'.2)), he,
          max_eq_right (not_le.mp h).le, neg_zero]

    use b
    rw [full, full, Fintype.sum_sum_type, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [left, own]
      exact pair v (hy _ _) (hr _) (he (a, i) w)
    · intro a' _ ha'
      exact Finset.sum_eq_zero fun i _ => abs_eq_zero.mpr (hz (a', i) ha')

end Denominator

open Denominator in
theorem bound_full [Nonempty I] [Fintype A] [Nontrivial A]
    (hInt : Jacobian.IntegerJacobianBound) : M.Bound full := by
  classical
  intro c ε hε
  choose r hr0 hi hh hnum he using fun (j : A × I) s => exists_den (M.y j.1 j.2 s)
  have hr j : μ.Moderate (r j) :=
    Scale.moderate_of_le (M.moderate j.1 j.2) (hh j)
  have hint p k s : IsIntegral ℤ ((expand M).coords r p k s) := by
    cases k with
    | inl i =>
      rw [left]
      exact hnum (p.1, i) s
    | inr j =>
      rw [right]
      split
      · exact hnum j s
      · exact hi j s
  simpa only [zero_mul, add_zero] using
    (expand M).transfer True (fun M' hi' => M'.bound_integral hInt (hi' trivial)) r hr hr0
      (fun _ => ⟨fun _ _ => zero_le_one, hint⟩) c
      (.of_forall (fun s => M.light_gain_full s _)) 0 le_rfl (by
        filter_upwards [M.eventually_ne] with s hy v
        obtain ⟨b, hb⟩ := choice M r hy (fun j => hr0 j s) (fun j => he j s) v (c s v)
        exact ⟨b, by rw [zero_mul, add_zero, hb]⟩)
      hε

namespace Truncate

variable {N : ℤ}

lemma shift (hN : 0 < N) {d m : ℤ} (hd : |d| ≤ m) :
    ∃ n : Set.Icc (-N) N, (|d + n.val * ⌈(m : ℝ) / N⌉| : ℤ) ≤ (m : ℝ) / N := by
  rcases ((abs_nonneg d).trans hd).eq_or_lt with h | hm
  · subst m
    have hd' : d = 0 := abs_nonpos_iff.mp hd
    exact ⟨⟨0, neg_nonpos.mpr hN.le, hN.le⟩, by simp [hd']⟩
  let k := ⌈(m : ℝ) / N⌉
  have hk : 0 < k := Int.ceil_pos.mpr (by positivity)
  have hmk : m ≤ N * k := by
    have h : (m : ℝ) ≤ N * (k : ℝ) :=
      (div_le_iff₀' (by positivity : 0 < (N : ℝ))).mp (Int.le_ceil _)
    exact_mod_cast h
  refine ⟨⟨-(d / k), neg_le_neg ?_, neg_le.mp ?_⟩, ?_⟩
  · exact Int.ediv_le_of_le_mul hk ((abs_le.mp hd).2.trans hmk)
  · exact Int.le_ediv_of_mul_le hk (by rw [neg_mul]; exact (neg_le_neg hmk).trans (abs_le.mp hd).1)
  · apply le_of_lt
    rw [← Int.lt_ceil]
    change |d + -(d / k) * k| < k
    rw [neg_mul, ← sub_eq_add_neg, ← eq_sub_of_add_eq (Int.emod_add_ediv_mul _ _),
      abs_of_nonneg (Int.emod_nonneg _ hk.ne')]
    exact Int.emod_lt_of_pos _ hk

section

omit [DecidableEq I]

variable (v : FinPlace ℚ) (y : I → ℚ)

def mass : ℤ := ∑ i, |ord v (y i)|

lemma mass_nonneg : 0 ≤ mass v y := Finset.sum_nonneg (fun _ _ => abs_nonneg _)

lemma full_mass : full (.fin v) y = mass v y * step v := by
  simp only [full, logv_fin, abs_neg, abs_mul, abs_of_pos (step_pos v),
    mass, Int.cast_sum, Int.cast_abs, Finset.sum_mul]

def k (N : ℤ) (v : FinPlace ℚ) (y : I → ℚ) : ℤ := ⌈(mass v y : ℝ) / N⌉

def fee (N : ℤ) (v : Place ℚ) (y : I → ℚ) : ℝ :=
  match v with
  | .inf _ => 0
  | .fin v => k N v y * step v

lemma fee_nonneg (hN : 0 < N) (v : Place ℚ) (y : I → ℚ) : 0 ≤ fee N v y := by
  cases v with
  | inf => exact le_rfl
  | fin v =>
    have hm := mass_nonneg v y
    have hk : 0 ≤ k N v y := Int.ceil_nonneg (by positivity)
    rw [fee]
    exact mul_nonneg (by positivity) (step_pos v).le

lemma fee_le_full (hN : 0 < N) (v : Place ℚ) (y : I → ℚ) : fee N v y ≤ full v y := by
  cases v with
  | inf => exact le_rfl
  | fin v =>
    have hm := mass_nonneg v y
    have hk : k N v y ≤ mass v y :=
      Int.ceil_le.mpr (div_le_self (by positivity)
        (by exact_mod_cast (show 1 ≤ N from hN)))
    rw [fee, full_mass]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (step_pos v).le

lemma fee_le_charge_add :
    fee N (.fin v) y ≤ charge (.fin v) y + full (.fin v) y / N := by
  rw [charge]
  split
  · rename_i h
    have hf : full (.fin v) y = 0 := by simp [full, logv, h]
    have hm : mass v y = 0 := by
      simpa [full_mass, (step_pos v).ne'] using hf
    simp [fee, k, hm, hf]
  · rw [fee, full_mass]
    refine (mul_le_mul_of_nonneg_right (Int.ceil_lt_add_one _).le (step_pos v).le).trans ?_
    rw [add_mul, one_mul, div_mul_eq_mul_div, add_comm]; exact le_rfl

lemma exists_shift (hN : 0 < N) {d : ℚ} (hd : d ≠ 0)
    (he : logv (.fin v) d = - fee N (.fin v) y) (i : I) (hi : y i ≠ 0) :
    ∃ n : Set.Icc (-N) N, |logv (.fin v) (y i * d ^ n.val)| ≤ full (.fin v) y / N := by
  have hm : |ord v (y i)| ≤ mass v y :=
    Finset.single_le_sum (f := fun i => |ord v (y i)|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  obtain ⟨n, hn⟩ := shift hN hm
  use n
  push_cast at hn
  rw [logv_mul _ hi (zpow_ne_zero _ hd), logv_zpow, he, logv_fin, fee, mul_neg,
    ← mul_assoc, ← neg_add, abs_neg, ← add_mul, abs_mul, abs_of_pos (step_pos v),
    full_mass, ← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right hn (step_pos v).le

end

def expand (N : ℤ) : M.Expansion Unit (I → Set.Icc (-N) N) where
  key _ _ := ()
  n p i := p.2 i
  w _ _ := 1
  w_ne _ _ := by rw [map_one]; exact one_ne_zero
  w_mem _ _ := by rw [map_one]; exact M.ground.one_mem
  w_mod _ _ := Scale.moderate_one

lemma choice (hN : 0 < N) {r : S → ℚ} {s : S} {a : A} (hy : ∀ i, M.y a i s ≠ 0)
    (hr : r s ≠ 0) (v : Place ℚ)
    (he : ∀ w : FinPlace ℚ, v = .fin w → logv v (r s) = - fee N v (M.values s a)) :
    ∃ b, full v (fun k => (expand M N).coords (fun _ => r) (a, b) k s) ≤
      charge v (M.values s a) + ((Fintype.card I + 1 : ℝ)/N) * full v (M.values s a) := by
  cases v with
  | inf =>
    refine ⟨fun _ => ⟨0, neg_nonpos.mpr hN.le, hN.le⟩, ?_⟩
    simp [full, charge]
  | fin w =>
    let v := Place.fin w
    let y := M.values s a
    choose b hb using fun i => exists_shift w y hN hr (he w rfl) i (hy i)
    use b
    have hb' :
        (∑ i, |logv v (y i * r s ^ (b i).val)|) ≤ Fintype.card I * (full v y / N) := by
      simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
        Finset.sum_le_sum (s := Finset.univ) (fun i _ => hb i)

    have hd : |logv v (r s)| ≤ charge v y + full v y / N := by
      rw [he w rfl, abs_neg, abs_of_nonneg (fee_nonneg hN ..)]
      exact fee_le_charge_add _ _
    rw [full, Fintype.sum_sum_type]
    simp only [expand, Expansion.coords, Expansion.z, Sum.elim_inl, Sum.elim_inr, one_mul,
      Pi.mul_apply, Pi.pow_apply, Pi.one_apply, Fintype.sum_unique]
    refine (add_le_add hb' hd).trans ?_
    change _ ≤ charge v y + _ * full v y
    exact le_of_eq (by ring)

lemma auxiliary [Fintype A] (hN : 0 < N) (s : S) (c : Place ℚ → A) :
    ∃ d : ℚ, d ≠ 0 ∧ height d ≤ M.total s ∧
      ∀ v : FinPlace ℚ, logv (.fin v) d = - fee N (.fin v) (M.values s (c (.fin v))) := by
  let f v := fee N v (M.values s (c v))
  have hf0 v : 0 ≤ f v := fee_nonneg hN _ _
  have hf v : f v ≤ full v (M.values s (c v)) := fee_le_full hN _ _
  have hL := light_choice c (fun a => light_full (M.values s a))
  have hl : Light f := light_squeeze light_zero hL hf0 hf
  obtain ⟨d, hd, -, hh, he⟩ := exists_prescribed hl hf0
    (fun v => ⟨k N v (M.values s (c (.fin v))), rfl⟩)
  exact ⟨d, hd, (hh.trans (hl.hasMean.le hL.hasMean hf)).trans (mean_full_le _ c), he⟩

end Truncate

open Truncate

theorem bound_charge [Fintype A] [Nontrivial A]
    (hInt : Jacobian.IntegerJacobianBound) : M.Bound charge := by
  intro c ε hε

  obtain ⟨C, hC, htot⟩ := Scale.big_bound M.total_big
  obtain ⟨N, h⟩ := exists_int_gt (((Fintype.card I : ℝ) + 1) * C / (ε / 2))
  have hN' : 0 < (N : ℝ) := lt_trans (by positivity) h
  have hN : 0 < N := by exact_mod_cast hN'
  let δ := ((Fintype.card I : ℝ) + 1) / N
  have hδ : δ * C ≤ ε / 2 := by
    unfold δ
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀' hN').mpr ((div_le_iff₀ (half_pos hε)).mp h.le)
  have hδ0 : 0 ≤ δ := by unfold δ; positivity

  choose r hr0 hh he using fun s => auxiliary M hN s (c s)
  have hr := Scale.moderate_of_le M.total_big hh
  have hL : ∀ᶠ s in μ.l, Light (M.gain charge s (c s)) :=
    M.eventually_ne.mono fun _ hy => M.light_gain_charge hy _
  have : Nonempty (Set.Icc (-N) N) := ⟨⟨0, neg_nonpos.mpr hN.le, hN.le⟩⟩

  have hbound := (expand M N).transfer False (fun M' _ => M'.bound_full hInt)
    (fun _ => r) (fun _ => hr) (fun _ => hr0) False.elim c hL δ hδ0 (by
      filter_upwards [M.eventually_ne] with s hy v
      exact choice M hN (hy _) (hr0 s) v (by rintro w rfl; exact he s w)) (half_pos hε)
  filter_upwards [hbound, htot, μ.nonneg] with s hb hs h0
  have hloss : δ * M.total s ≤ ε / 2 * μ.H s := by
    refine (mul_le_mul_of_nonneg_left hs hδ0).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hδ h0
  exact hb.trans ((add_le_add le_rfl hloss).trans (by rw [← add_mul, add_halves]))

end OAI.NumberTheory.Vojta.Geometry.Boundary.Menu

namespace OAI.NumberTheory.Vojta.Geometry.Boundary

open Filter OAI.NumberTheory.Transcendence.Arith

variable {S E I : Type} {μ : Scale S}
    [Field E] [Algebra ℚ E] [Fintype I] [DecidableEq I]

lemma det_ne (b : Module.Basis I E Ω[E⁄ℚ]) {x : I → E} (hx : AlgebraicIndependent ℚ x) :
    b.det (fun i => dlog ℚ (x i)) ≠ 0 := by
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap ℚ E).injective
  have h : LinearIndependent E (fun i => dlog ℚ (x i)) :=
    (OAI.NumberTheory.Transcendence.Fields.ai_iff_li_differential.mp hx).units_smul
      (fun i => Units.mk0 _ (inv_ne_zero (hx.ne_zero i)))
  rw [b.det_apply, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_cols_iff_isUnit]
  exact h.map' b.equivFun.toLinearMap b.equivFun.ker

lemma det_directions (φ : E →+* μ.K) (b : Module.Basis I E Ω[E⁄ℚ]) :
    ∃ D : I → Derivation ℚ μ.K μ.K, ∀ y : I → E,
      φ (b.det (fun i => dlog ℚ (y i))) = jac D (fun i => φ (y i)) := by
  let := φ.toAlgebra
  have : IsScalarTower ℚ E μ.K := .of_algebraMap_eq' (Subsingleton.elim _ _)
  let d i := (b.coord i).compDer (KaehlerDifferential.D ℚ E)
  have h : AlgebraicIndependent E (0 : Empty → μ.K) := algebraicIndependent_empty_type
  choose D hd _ using fun i =>
    OAI.NumberTheory.Transcendence.FieldDerivation.extend_derivation h (d i) 0
  refine ⟨D, fun y => ?_⟩
  rw [b.det_apply, φ.map_det, jac]
  congr 1
  ext i j
  change φ (b.coord i (dlog ℚ (y j))) = D i (φ (y j)) / φ (y j)
  have he : D i (φ (y j)) = φ (b.coord i (KaehlerDifferential.D ℚ E (y j))) :=
    hd i (y j)
  rw [dlog, map_smul, smul_eq_mul, map_mul, map_inv₀, he, div_eq_inv_mul]

lemma Menu.Bound.uniform {A : Type} [Nonempty A] {M : Menu μ I A}
    {cost} (hb : M.Bound cost) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in μ.l, ∀ c, Gauge.mean (M.gain cost s c) ≤ ε * μ.H s := by
  let P s c := Gauge.mean (M.gain cost s c) ≤ ε * μ.H s
  let c s := Classical.epsilon (fun d => ¬ P s d)
  filter_upwards [hb c hε] with s hs d
  by_contra hd
  exact Classical.epsilon_spec (p := fun d => ¬ P s d) ⟨d, hd⟩ hs

omit [Fintype I] [DecidableEq I] in
lemma generated (φ : E →+* μ.K) {x : I → E}
    (hx : IntermediateField.adjoin ℚ (Set.range x) = ⊤) (z : E) :
    φ z ∈ IntermediateField.adjoin ℚ (Set.range fun i => φ (x i)) := by
  let F := IntermediateField.adjoin ℚ (Set.range fun i => φ (x i))
  have h : ⊤ ≤ F.comap φ.toRatAlgHom := by
    rw [← hx, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    change φ (x i) ∈ F
    exact IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩
  exact h (show z ∈ (⊤ : IntermediateField ℚ E) from trivial)

theorem rational (hInt : Jacobian.IntegerJacobianBound) : RationalLogJacobianBound := by
  intro S u H hH E _ _ φ ev hφ hmod I _ _ x hx hgen b A _ _ y j hj hj0 ε hε
  have heq : j = _ := funext hj
  subst j
  let μ : Scale S := ⟨u, H, hH⟩
  let f : E →+* μ.K := φ
  have hf z : μ.q (ev z) = f z := (hφ z).symm
  obtain ⟨D, hd⟩ := det_directions f b
  let y' (a : Option A) := a.elim x y
  let M : Menu μ I (Option A) := {
    D := D
    y := fun a i => ev (y' a i)
    j := fun a => ev (b.det (fun i => dlog ℚ (y' a i)))
    jacobian a := by simp only [hf]; exact hd (y' a)
    j_ne a := by
      rw [hf]
      apply (map_ne_zero _).mpr
      cases a with
      | none => exact det_ne b hx
      | some a => exact hj0 a
    moderate _ _ := Scale.moderate_of_bound (hmod _)
    base := none
    generates a i := by simp only [hf]; exact generated f hgen _
  }
  filter_upwards [(M.bound_charge hInt).uniform hε] with s hs c
  have h := hs (fun v => some (c v))
  simp only [Gauge.mean_place, Place.rat_weight, one_mul] at h
  exact h

end OAI.NumberTheory.Vojta.Geometry.Boundary
end
end
end
