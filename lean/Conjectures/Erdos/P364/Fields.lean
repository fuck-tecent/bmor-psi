import Conjectures.Erdos.P364.Coordinate
import Conjectures.Erdos.P364.Height
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.NumberTheory.Real.Irrational

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, specialize the EMW inequality and prove step-one bounds.
-/

/- Moduli.lean -/
section
namespace BealWork.Cover
open Real BealWork.Triples
open scoped ComplexConjugate
variable {i z : ℂ} {n : ℕ}

lemma modulus_pow {x : ℝ} (hx : 0 < x) : modulus x ^ 6 = major x := by
  unfold modulus rawHeight
  rw [← Real.exp_nat_mul,show (↑(6:ℕ):ℝ) * (2*(log (major x)/12)) = log (major x) by
    norm_num; ring,Real.exp_log (major_pos hx)]

lemma modulus_pos (x : ℝ) : 0 < modulus x := exp_pos _

lemma modulus_gt {x : ℝ} (h : 1 < x) : 1 < modulus x := by
  have h1 : 1 < major x := lt_of_lt_of_le h (le_add_of_nonneg_right (sqrt_nonneg _))
  apply lt_of_pow_lt_pow_left₀ 6 (modulus_pos x).le
  rw [one_pow,modulus_pow (by linarith)]
  exact h1

lemma imag_cases (hi : i^2 = -1) : i = Complex.I ∨ i = -Complex.I :=
  sq_eq_sq_iff_eq_or_eq_neg.mp (hi.trans Complex.I_sq.symm)

lemma imag_norm (hi : i^2 = -1) : ‖i‖ = 1 := by
  rcases imag_cases hi with rfl|rfl <;> simp

lemma imag_conj (hi : i^2 = -1) : conj i = -i := by
  rcases imag_cases hi with rfl|rfl <;> simp

lemma Point.six (h : Point i n z) :
    z^6 = i*(major n : ℂ) ∨ z^6 * (i*(major n : ℂ)) = -1 := by
  let v : ℝ := √((n:ℝ)^2-1)
  have hn : 1 < (n:ℝ) := by exact_mod_cast h.large
  have he : (v:ℂ)^2 = (n:ℂ)^2-1 := by
    have hv : v^2 = (n:ℝ)^2-1 := Real.sq_sqrt (by nlinarith)
    exact_mod_cast hv
  have hf : (z^6 - i*((n:ℂ)+v))*(z^6-i*((n:ℂ)-v)) = 0 := by
    linear_combination h.eqn + ((n:ℂ)^2-(v:ℂ)^2)*h.imag_sq + he
  have hm : (major n : ℂ) = (n:ℂ) + v := by unfold major; push_cast; rfl
  rw [hm]
  rcases mul_eq_zero.mp hf with a|a
  · exact Or.inl (sub_eq_zero.mp a)
  right
  rw [sub_eq_zero.mp a]
  linear_combination ((n:ℂ)^2-(v:ℂ)^2)*h.imag_sq + he

theorem Point.norm_or_inv (h : Point i n z) :
    ‖z‖ = modulus n ∨ ‖z‖ = (modulus n)⁻¹ := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by have := h.large; omega)
  have hm := major_pos hn
  have hnrm : ‖i*(major n : ℂ)‖ = major n := by
    rw [norm_mul,imag_norm h.imag_sq,one_mul,Complex.norm_real,Real.norm_of_nonneg hm.le]
  have hp := modulus_pos (n:ℝ)
  rcases h.six with he|he
  · left
    apply (pow_left_inj₀ (norm_nonneg z) hp.le (by decide : 6 ≠ 0)).mp
    rw [← norm_pow,he,hnrm,modulus_pow hn]
  right
  apply (pow_left_inj₀ (norm_nonneg z) (inv_nonneg.mpr hp.le) (by decide : 6 ≠ 0)).mp
  rw [inv_pow,modulus_pow hn,← norm_pow]
  have ht := congrArg norm he
  rw [norm_mul,hnrm,norm_neg,norm_one] at ht
  exact eq_inv_of_mul_eq_one_left ht

lemma Point.norm_ne (h : Point i n z) : ‖z‖ ≠ 1 := by
  have hM := modulus_gt (by exact_mod_cast h.large : 1 < (n:ℝ))
  rcases h.norm_or_inv with e|e
  · exact e ▸ hM.ne'
  rw [e]
  exact (inv_lt_one_of_one_lt₀ hM).ne

lemma Point.conj_inv (h : Point i n z) : Point i n (conj z)⁻¹ := by
  have g := (h.map (starRingEnd ℂ)).invert
  rw [imag_conj h.imag_sq,neg_neg] at g
  exact g

lemma Point.cayley_conj (h : Point i n z) : conj (cayley i z) = cayley i (conj z)⁻¹ := by
  rw [cayley_map,imag_conj h.imag_sq,cayley_neg,cayley_inv _ (by simpa using h.ne)]

theorem Point.nonreal (h : Point i n z) : conj (cayley i z) ≠ cayley i z := by
  intro he
  rw [h.cayley_conj] at he
  have ht := congrArg norm (h.cayley_inj h.conj_inv he.symm)
  rw [norm_inv,Complex.norm_conj] at ht
  have hpos := norm_pos_iff.mpr h.ne
  have hs : ‖z‖^2 = 1 := by
    calc
      _ = ‖z‖*‖z‖⁻¹ := by rw [sq,← ht]
      _ = 1 := mul_inv_cancel₀ hpos.ne'
  exact h.norm_ne (by nlinarith)

lemma modulus_log (x : ℝ) : log (modulus x) = 2*rawHeight x := log_exp _

lemma Point.split_log (h : Point i n z) :
    log (‖z‖^2+1)/2 = log ‖z‖/2 + splitHeight n := by
  have hm := modulus_pos (n:ℝ)
  have h1 : exp (-4*rawHeight n) = (modulus n ^ 2)⁻¹ := by
    rw [show -4 * rawHeight n = -(↑(2:ℕ)*(2*rawHeight n)) by norm_num; ring,
      exp_neg,exp_nat_mul]
    rfl
  rw [splitHeight,h1]
  rcases h.norm_or_inv with he|he
  · rw [he,show modulus n ^ 2 + 1 = modulus n ^ 2 * (1+(modulus n ^ 2)⁻¹) by
      rw [mul_add,mul_one,mul_inv_cancel₀ (by positivity)],
      log_mul (by positivity) (by positivity),log_pow,modulus_log]
    norm_num
    ring
  · rw [he,inv_pow,log_inv,modulus_log,add_comm _ (1:ℝ)]
    ring

end BealWork.Cover
end

/- PointField.lean -/
section
namespace BealWork.Cover
open IntermediateField NumberField
open scoped IntermediateField ComplexConjugate

noncomputable section
abbrev Ω := AlgebraicClosure ℚ

def baseField (s : Ω) : IntermediateField ℚ Ω := ℚ⟮s⟯
def pointField (s i z : Ω) : IntermediateField ℚ Ω := adjoin ℚ {s,cayley i z}

variable {s i z : Ω} {n : ℕ}

lemma base_mem (s : Ω) : s ∈ baseField s := mem_adjoin_simple_self ℚ s
lemma sqrt_mem (s i z : Ω) : s ∈ pointField s i z := subset_adjoin _ _ (by simp)
lemma coord_mem (s i z : Ω) : cayley i z ∈ pointField s i z := subset_adjoin _ _ (by simp)
lemma tower_le (s i z : Ω) : baseField s ≤ pointField s i z :=
  adjoin_simple_le_iff.mpr (sqrt_mem s i z)

lemma chart_mem (s : Ω) (h : Point i n z) : chart s i z ∈ pointField s i z := by
  rw [h.chart_eq]
  exact (pointField s i z).div_mem
    ((pointField s i z).add_mem (sqrt_mem _ _ _) (coord_mem _ _ _)) (by norm_num)

theorem generated (s : Ω) (h : Point i n z) :
    pointField s i z = adjoin ℚ {s,chart s i z} := by
  apply le_antisymm
  · apply adjoin_le_iff.mpr
    let F := adjoin ℚ ({s,chart s i z} : Set Ω)
    have hs : s ∈ F := subset_adjoin _ _ (by simp)
    have hc : chart s i z ∈ F := subset_adjoin _ _ (by simp)
    have he : cayley i z = 2*chart s i z-s := by rw [h.chart_eq]; ring
    intro x hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl
    · exact hs
    rw [he]
    exact F.sub_mem (F.mul_mem (by norm_num) hc) hs
  · apply adjoin_le_iff.mpr
    intro x hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl
    · exact sqrt_mem _ _ _
    exact chart_mem s h

instance numberBase (s : Ω) : NumberField (baseField s) := by
  let : Algebra.IsIntegral ℚ Ω := Algebra.IsAlgebraic.isIntegral
  unfold baseField
  exact NumberField.mk

instance numberPoint (s i z : Ω) : NumberField (pointField s i z) := by
  let : Algebra.IsIntegral ℚ Ω := Algebra.IsAlgebraic.isIntegral
  unfold pointField
  exact NumberField.mk

lemma sqrt_cases (a : Axis s i) (σ : Ω →ₐ[ℚ] Ω) : σ s = s ∨ σ s = -s :=
  sq_eq_sq_iff_eq_or_eq_neg.mp ((a.map σ.toRingHom).real_sq.trans a.real_sq.symm)

theorem normal_base (a : Axis s i) : Normal ℚ (baseField s) := by
  refine normal_iff_forall_map_le.mpr fun σ => map_le_iff_le_comap.mpr ?_
  apply adjoin_simple_le_iff.mpr
  change σ s ∈ baseField s
  rcases sqrt_cases a σ with e|e <;> rw [e]
  · exact base_mem _
  exact (baseField s).neg_mem (base_mem _)

theorem point_galois (a : Axis s i) (h : Point i n z) : IsGalois ℚ (pointField s i z) := by
  have hn : Normal ℚ (pointField s i z) := by
    refine normal_iff_forall_map_le.mpr fun σ => map_le_iff_le_comap.mpr ?_
    apply adjoin_le_iff.mpr
    intro x hx
    change σ x ∈ pointField s i z
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl
    · rcases sqrt_cases a σ with e|e <;> rw [e]
      · exact sqrt_mem _ _ _
      exact (pointField _ i z).neg_mem (sqrt_mem _ _ _)
    obtain ⟨y,hy,eq⟩ := h.conjugate σ.toRingHom a.imag_sq
    rw [show σ (cayley i z) = cayley i y from eq]
    exact h.cayley_mem a (sqrt_mem _ _ _) (coord_mem _ _ _) hy
  exact IsGalois.mk

lemma extend_embedding {L : Type*} [Field L] [IsAlgClosed L]
    (E : IntermediateField ℚ Ω) (σ : E →+* L) :
    ∃ τ : Ω →+* L, ∀ x : E, τ x.val = σ x := by
  let : Algebra E L := σ.toAlgebra
  let : Algebra.IsAlgebraic E Ω := Algebra.IsAlgebraic.tower_top (K := ℚ) E
  let τ : Ω →ₐ[E] L := IsAlgClosed.lift
  exact ⟨τ.toRingHom,fun x => τ.commutes x⟩

lemma coord_image {L : Type*} [Field L] [CharZero L] [IsAlgClosed L]
    (s : Ω) (h : Point i n z) (σ : pointField s i z →+* L) {j : L} (hj : j^2 = -1) :
    ∃ y : L, Point j n y ∧ σ ⟨cayley i z,coord_mem s i z⟩ = cayley j y := by
  obtain ⟨τ,ht⟩ := extend_embedding _ σ
  rw [← ht]
  exact h.conjugate τ hj

theorem point_totally_complex (s : Ω) (h : Point i n z) :
    IsTotallyComplex (pointField s i z) := by
  constructor
  intro v
  rw [InfinitePlace.isComplex_iff,ComplexEmbedding.isReal_iff]
  intro hr
  obtain ⟨w,hw,he⟩ := coord_image s h v.embedding Complex.I_sq
  apply hw.nonreal
  rw [← he]
  exact DFunLike.congr_fun hr _

end
end BealWork.Cover
end

/- FieldBase.lean -/
section
namespace BealWork.Cover
open IntermediateField NumberField Polynomial
open scoped IntermediateField ComplexConjugate
noncomputable section

variable {K : Type*} [Field K] [CharZero K] {s i z : Ω} {n : ℕ}

lemma rat_sq_three (b : ℚ) : b^2 ≠ 3 := by
  intro he
  have hr : (b:ℝ)^2 = 3 := by exact_mod_cast he
  have hi : Irrational (√(3:ℝ)) := by simpa using Nat.prime_three.irrational_sqrt
  have hx : √(3:ℝ) = |(b:ℝ)| := by rw [← hr,Real.sqrt_sq_eq_abs]
  apply hi
  exact ⟨|b|,by rw [Rat.cast_abs,hx]⟩

lemma sqrt_minpoly (t : K) (h : t^2 = 3) : minpoly ℚ t = X^2 - C 3 := by
  symm
  apply minpoly.eq_of_irreducible_of_monic
  · exact irreducible_X_pow_sub_C_of_prime Nat.prime_two rat_sq_three
  · simp [h]
  exact monic_X_pow_sub_C _ (by decide)

lemma sqrt_degree (t : K) (h : t^2 = 3) :
    Module.finrank ℚ ℚ⟮t⟯ = 2 := by
  have ht : IsIntegral ℚ t := ⟨X^2-C 3,monic_X_pow_sub_C _ (by decide),by simp [h]⟩
  rw [adjoin.finrank ht,sqrt_minpoly _ h,natDegree_X_pow_sub_C]

lemma real_square {w : ℂ} (h : w^2 = 3) : conj w = w := by
  have hs : ((√(3:ℝ):ℝ):ℂ)^2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (h.trans hs.symm) with he|he <;> simp [he]

lemma sqrt_totally_real (t : K) (h : t^2 = 3) : IsTotallyReal ℚ⟮t⟯ := by
  constructor
  intro v
  rw [InfinitePlace.isReal_iff,ComplexEmbedding.isReal_iff]
  have he : (ComplexEmbedding.conjugate v.embedding).toRatAlgHom = v.embedding.toRatAlgHom := by
    apply adjoin_algHom_ext
    intro x hx
    obtain rfl : x = t := hx
    apply real_square
    let u : ℚ⟮x⟯ := ⟨x,mem_adjoin_simple_self _ _⟩
    have hu : u^2 = 3 := Subtype.ext h
    simpa [map_ofNat] using congrArg v.embedding hu
  exact congrArg AlgHom.toRingHom he

abbrev realEntry (s i z : Ω) : pointField s i z := ⟨s,sqrt_mem _ _ _⟩
abbrev coordEntry (s i z : Ω) : pointField s i z := ⟨cayley i z,coord_mem _ _ _⟩
abbrev subBase (s i z : Ω) : IntermediateField ℚ (pointField s i z) :=
  ℚ⟮realEntry s i z⟯

lemma entry_sq (a : Axis s i) (z : Ω) : realEntry s i z ^ 2 = 3 := Subtype.ext a.real_sq

instance subBase_number (s i z : Ω) : NumberField (subBase s i z) := NumberField.mk

lemma subBase_degree (a : Axis s i) (z : Ω) : Module.finrank ℚ (subBase s i z) = 2 :=
  sqrt_degree _ (entry_sq a z)

lemma subBase_real (a : Axis s i) (z : Ω) : IsTotallyReal (subBase s i z) :=
  sqrt_totally_real _ (entry_sq a z)

lemma relative_galois (a : Axis s i) (h : Point i n z) :
    IsGalois (subBase s i z) (pointField s i z) := by
  have := point_galois a h
  exact IsGalois.tower_top_of_isGalois ℚ _ _

def degree (s i z : Ω) := Module.finrank (subBase s i z) (pointField s i z)

lemma degree_even (a : Axis s i) (h : Point i n z) : Even (degree s i z) := by
  let E := pointField s i z
  let F := subBase s i z
  have := relative_galois a h
  have := subBase_real a z
  have := point_totally_complex s h
  let w : InfinitePlace E := Classical.arbitrary _
  have hu : ¬ InfinitePlace.IsUnramified F w := InfinitePlace.not_isUnramified_iff.mpr
    ⟨IsTotallyComplex.isComplex _,IsTotallyReal.isReal _⟩
  exact InfinitePlace.even_finrank_of_not_isUnramified hu

lemma degree_pos (s i z : Ω) : 0 < degree s i z := Module.finrank_pos

lemma degree_ge_two (a : Axis s i) (h : Point i n z) : 2 ≤ degree s i z := by
  obtain ⟨k,hk⟩ := degree_even a h
  have := degree_pos s i z
  omega

end
end BealWork.Cover
end

/- AlgebraicRows.lean -/
section
namespace BealWork.Cover
open NumberField IntermediateField
noncomputable section

section
variable {K : Type*} [Field K] [CharZero K] {s i z : K} {n : ℕ}

omit [CharZero K] in
lemma int_sqrt (hs : s^2 = 3) : IsIntegral ℤ s := by
  apply IsIntegral.of_pow (by decide : 0 < 2)
  rw [hs]
  simpa using (isIntegral_natCast (R := ℤ) (B := K) 3)

omit [CharZero K] in
lemma int_imag (hi : i^2 = -1) : IsIntegral ℤ i := by
  apply IsIntegral.of_pow (by decide : 0 < 2)
  rw [hi]
  exact isIntegral_one.neg

lemma Axis.phase_int (a : Axis s i) : IsIntegral ℤ (phase s i) := by
  apply IsIntegral.of_pow (by decide : 0 < 12)
  rw [a.phase_twelve]
  exact isIntegral_one

lemma Axis.phase_bar_int (a : Axis s i) : IsIntegral ℤ (phase s (-i)) :=
  Axis.phase_int ⟨a.real_sq,by rw [neg_sq,a.imag_sq]⟩

omit [CharZero K] in
lemma Point.int (h : Point i n z) : IsIntegral ℤ z := by
  have he : (z^6-i*(n:K))^2 = 1-(n:K)^2 := by
    linear_combination h.eqn + (n:K)^2 * h.imag_sq
  have hn : IsIntegral ℤ (n:K) := isIntegral_natCast _
  have hx : IsIntegral ℤ (z^6-i*(n:K)) := by
    apply IsIntegral.of_pow (by decide : 0 < 2)
    rw [he]
    exact isIntegral_one.sub (hn.pow _)
  apply IsIntegral.of_pow (by decide : 0 < 6)
  exact sub_add_cancel (z^6) (i*(n:K)) ▸ hx.add ((int_imag h.imag_sq).mul hn)

lemma Point.inv_int (h : Point i n z) : IsIntegral ℤ z⁻¹ := h.invert.int

lemma Point.unit (h : Point i n z) : IsUnit (⟨z,h.int⟩ : 𝓞 K) := by
  apply IsUnit.of_mul_eq_one (⟨z⁻¹,h.inv_int⟩ : 𝓞 K)
  exact RingOfIntegers.ext (mul_inv_cancel₀ h.ne)

end

variable {s i z : Ω} {n : ℕ}

def sqrtBase (s i z : Ω) : subBase s i z :=
  ⟨realEntry s i z,mem_adjoin_simple_self _ _⟩

lemma sqrtBase_sq (a : Axis s i) (z : Ω) : sqrtBase s i z ^ 2 = 3 :=
  Subtype.ext (entry_sq a z)

def intSqrt (a : Axis s i) (z : Ω) : 𝓞 (subBase s i z) :=
  ⟨sqrtBase s i z,int_sqrt (sqrtBase_sq a z)⟩

lemma intSqrt_sq (a : Axis s i) (z : Ω) : intSqrt a z ^ 2 = 3 := by
  apply RingOfIntegers.ext
  rw [RingOfIntegers.coe_eq_algebraMap,RingOfIntegers.coe_eq_algebraMap,map_pow,map_ofNat]
  exact sqrtBase_sq a z

def target (a : Axis s i) (z : Ω) (j : ℕ) := flag (intSqrt a z) j

lemma target_det (a : Axis s i) (z : Ω) (j : ℕ) : (target a z j).det = 1 :=
  flag_det (intSqrt_sq a z) j

lemma target_primitive (a : Axis s i) (z : Ω) (j : ℕ) :
    IsCoprime (target a z j).x (target a z j).y :=
  BasisRow.primitive (target_det a z j)

lemma target_unit (a : Axis s i) (z : Ω) (j : ℕ) :
    IsUnit ((target a z j).form (intSqrt a z)) :=
  flag_form_unit (intSqrt_sq a z) j

def targetMap (s i z : Ω) :=
  (algebraMap (subBase s i z) (pointField s i z)).comp
    (algebraMap (𝓞 (subBase s i z)) (subBase s i z))

lemma target_map (a : Axis s i) (z : Ω) (j : ℕ) :
    (target a z j).map (targetMap s i z) = flag (realEntry s i z) j :=
  map_flag (intSqrt a z) (targetMap s i z) j

end
end BealWork.Cover
end

/- Discriminant.lean -/
section
namespace BealWork.Cover
open NumberField Module Polynomial Real
noncomputable section

variable {K : Type*} [Field K] [NumberField K]

lemma root_trace {t : 𝓞 K} (ht : t^2 = 3) : Algebra.trace ℤ _ t = 0 := by
  have he : (t:K)^2 = 3 := by
    rw [RingOfIntegers.coe_eq_algebraMap,← map_pow,ht,map_ofNat]
  apply (Int.cast_injective (α := ℚ))
  rw [Algebra.coe_trace_int,trace_eq_finrank_mul_minpoly_nextCoeff,sqrt_minpoly _ he]
  simp [nextCoeff,coeff_X_pow]

lemma pair_discr {t : 𝓞 K} (ht : t^2 = 3) (hk : finrank ℚ K = 2) :
    Algebra.discr ℤ ![1,t] = 12 := by
  have h1 : Algebra.trace ℤ (𝓞 K) 1 = 2 := by
    simpa [RingOfIntegers.rank,hk] using Algebra.trace_algebraMap (S := 𝓞 K) (1:ℤ)
  have h3 : Algebra.trace ℤ (𝓞 K) 3 = 6 := by
    have h := Algebra.trace_algebraMap (S := 𝓞 K) (3:ℤ)
    rw [map_ofNat,RingOfIntegers.rank,hk] at h
    norm_num at h
    exact h
  rw [Algebra.discr_def,Matrix.det_fin_two]
  simp [Algebra.traceMatrix_apply,Algebra.traceForm_apply,h1,h3,root_trace ht,← sq,ht]

lemma discr_dvd_twelve {t : 𝓞 K} (ht : t^2 = 3) (hk : finrank ℚ K = 2) :
    NumberField.discr K ∣ 12 := by
  let b := Module.finBasisOfFinrankEq ℤ (𝓞 K) ((RingOfIntegers.rank K).trans hk)
  have he := Algebra.discr_of_matrix_vecMul b (b.toMatrix ![1,t])
  rw [Module.Basis.toMatrix_map_vecMul,pair_discr ht hk,NumberField.discr_eq_discr] at he
  exact ⟨_,he.trans (mul_comm ..)⟩

def logDiscr (K : Type*) [Field K] [NumberField K] :=
  log ((NumberField.discr K).natAbs:ℝ) / finrank ℚ K

theorem base_discr {s i : Ω} (a : Axis s i) (z : Ω) :
    2*logDiscr (subBase s i z) ≤ log 12 := by
  let F := subBase s i z
  have hd : (NumberField.discr F).natAbs ≤ 12 :=
    Int.natAbs_le_of_dvd_ne_zero (discr_dvd_twelve (intSqrt_sq a z) (subBase_degree a z))
      (by decide : (12:ℤ) ≠ 0)
  have hp : 0 < ((NumberField.discr F).natAbs:ℝ) :=
    by exact_mod_cast (Int.natAbs_pos.mpr (NumberField.discr_ne_zero F))
  rw [logDiscr,subBase_degree a]
  rw [Nat.cast_ofNat,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact Real.log_le_log hp (by exact_mod_cast hd)

end
end BealWork.Cover
end

/- OrbitDegree.lean -/
section
namespace BealWork.Cover
open IntermediateField NumberField
open scoped IntermediateField
noncomputable section

variable {s i z w : Ω} {n : ℕ}

lemma field_independent (a : Axis s i) (h : Point i n z) (g : Point i n w) :
    pointField s i z = pointField s i w := by
  have hle : ∀ v t, Point i n v → Point i n t → pointField s i v ≤ pointField s i t := by
    intro v t hv ht
    apply adjoin_le_iff.mpr
    intro x hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl
    · exact sqrt_mem _ _ _
    exact ht.cayley_mem a (sqrt_mem _ _ _) (coord_mem _ _ _) hv
  exact le_antisymm (hle _ _ h g) (hle _ _ g h)

abbrev GroupE (s i z : Ω) := Gal((pointField s i z)/(subBase s i z))

abbrev Directions (s i z : Ω) (n : ℕ) :=
  {r : pointField s i z // ∃ w : Ω, Point i n w ∧ r.val = cayley i w}

def directionsEquiv (a : Axis s i) (h : Point i n z) :
    {w : Ω // Point i n w} ≃ Directions s i z n :=
  Equiv.ofBijective
    (fun w => ⟨⟨cayley i w.val,h.cayley_mem a (sqrt_mem _ _ _) (coord_mem _ _ _) w.2⟩,
      w.val,w.2,rfl⟩) <| by
    constructor
    · intro u v he
      exact Subtype.ext (u.2.cayley_inj v.2 (congrArg (fun x : Directions s i z n => x.1.val) he))
    rintro ⟨x,w,hw,he⟩
    exact ⟨⟨w,hw⟩,Subtype.ext (Subtype.ext he.symm)⟩

lemma directions_card (a : Axis s i) (h : Point i n z) :
    Nat.card (Directions s i z n) = 12 := by
  rw [← Nat.card_congr (directionsEquiv a h),h.card a]

lemma direction_mapped (g : GroupE s i z) (x : Directions s i z n) :
    ∃ w : Ω, Point i n w ∧ (g x.val).val = cayley i w := by
  obtain ⟨w,hw,he⟩ := x.2
  let σ := ((pointField s i z).val.toRingHom).comp g.toRingEquiv.toRingHom
  obtain ⟨τ,hτ⟩ := extend_embedding (pointField s i z) σ
  change ∃ y : Ω, Point i n y ∧ σ x.val = cayley i y
  rw [← hτ,he]
  exact hw.conjugate τ hw.imag_sq

def act (g : GroupE s i z) (x : Directions s i z n) : Directions s i z n :=
  ⟨g x.val,direction_mapped g x⟩

lemma real_fixed (g : GroupE s i z) : g (realEntry s i z) = realEntry s i z :=
  g.commutes ⟨realEntry s i z,mem_adjoin_simple_self _ _⟩

theorem embedding_inj (a : Axis s i) (h : Point i n z) {x : pointField s i z}
    (g : Point i n w) (he : x.val = cayley i w) :
    Function.Injective (fun τ : GroupE s i z => τ x) := by
  intro u v huv
  have hE : pointField s i z = adjoin ℚ {s,cayley i w} := field_independent a h g
  have hu : u.toAlgHom.restrictScalars ℚ = v.toAlgHom.restrictScalars ℚ := by
    apply algHom_ext_of_eq_adjoin ℚ hE
    intro y hy
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hy
    rcases hy with e|e
    · subst y
      exact (real_fixed u).trans (real_fixed v).symm
    · subst y
      have hx : ∀ h' : cayley i w ∈ pointField s i z,
          (⟨cayley i w,h'⟩ : pointField s i z) = x := fun _ => Subtype.ext he.symm
      rw [hx]
      exact huv
  apply AlgEquiv.ext
  intro y
  exact DFunLike.congr_fun hu y

theorem degree_dvd_twelve (a : Axis s i) (h : Point i n z) : degree s i z ∣ 12 := by
  have := relative_galois a h
  have hx := directions_card a h
  have : Finite (Directions s i z n) := Nat.finite_of_card_ne_zero (by rw [hx]; decide)
  rw [degree,← IsGalois.card_aut_eq_finrank,← hx]
  apply card_dvd_of_free (act (s := s) (i := i) (z := z) (n := n))
  · exact fun x => rfl
  · exact fun _ _ _ => rfl
  intro x g f he
  obtain ⟨w,hw,hw'⟩ := x.2
  apply embedding_inj a h hw hw'
  exact congrArg (fun r : Directions s i z n => r.val) he

theorem degree_bounds (a : Axis s i) (h : Point i n z) :
    2 ≤ degree s i z ∧ degree s i z ≤ 12 ∧ degree s i z ∣ 24 := by
  have hd := degree_dvd_twelve a h
  exact ⟨degree_ge_two a h,Nat.le_of_dvd (by norm_num) hd,hd.trans (by decide)⟩

theorem relative_inj (a : Axis s i) (h : Point i n z) :
    Function.Injective (fun τ : GroupE s i z => τ (coordEntry s i z)) :=
  embedding_inj a h h rfl

end
end BealWork.Cover
end

/- ComplexOrbit.lean -/
section
namespace BealWork.Cover
open NumberField
open scoped ComplexConjugate
noncomputable section

variable {s i z : Ω} {n : ℕ}
variable (a : Axis s i) (h : Point i n z) (σ : pointField s i z →+* ℂ)

def through (τ : GroupE s i z) : pointField s i z →+* ℂ :=
  σ.comp τ.toRingEquiv.toRingHom

def ratio (h : Point i n z) (σ : pointField s i z →+* ℂ) (τ : GroupE s i z) : ℂ :=
  (coord_image s h (through σ τ) Complex.I_sq).choose

lemma ratio_point (τ : GroupE s i z) : Point Complex.I n (ratio h σ τ) :=
  (coord_image s h (through σ τ) Complex.I_sq).choose_spec.1

lemma ratio_eq (τ : GroupE s i z) :
    σ (τ (coordEntry s i z)) = cayley Complex.I (ratio h σ τ) :=
  (coord_image s h (through σ τ) Complex.I_sq).choose_spec.2

include a in
lemma complex_axis : Axis (σ (realEntry s i z)) Complex.I := by
  refine ⟨?_,Complex.I_sq⟩
  rw [← map_pow,entry_sq a,map_ofNat]

include a in
lemma ratio_inj : Function.Injective (ratio h σ) := by
  intro τ ν he
  apply relative_inj a h
  apply σ.injective
  rw [ratio_eq h,ratio_eq h,he]

include a h in
lemma degree_card : Nat.card (GroupE s i z) = degree s i z := by
  have := relative_galois a h
  exact IsGalois.card_aut_eq_finrank _ _

include a in
lemma ratio_conjugation :
    ∃ e : Equiv.Perm (GroupE s i z), ∀ τ, ratio h σ (e τ) = (conj (ratio h σ τ))⁻¹ := by
  have := relative_galois a h
  have := subBase_real a z
  let f := algebraMap (subBase s i z) (pointField s i z)
  have hr : σ.comp f = (ComplexEmbedding.conjugate σ).comp f :=
    (ComplexEmbedding.isReal_iff.mp (IsTotallyReal.complexEmbedding_isReal (σ.comp f))).symm
  obtain ⟨g,hg⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq σ _ hr
  refine ⟨Equiv.mulLeft g.symm,fun τ => ?_⟩
  apply (ratio_point h σ _).cayley_inj (ratio_point h σ τ).conj_inv
  rw [← (ratio_point h σ τ).cayley_conj,← ratio_eq,← ratio_eq]
  exact DFunLike.congr_fun hg (τ (coordEntry s i z))

def fullRatio (h : Point i n z) (σ : pointField s i z →+* ℂ) (τ : GroupE s i z) :
    {t : ℂ // Point Complex.I n t} := ⟨ratio h σ τ,ratio_point h σ τ⟩

include a in
lemma ratio_bij (hd : degree s i z = 12) : Function.Bijective (fullRatio h σ) := by
  have hc := (ratio_point h σ 1).card (complex_axis a σ)
  have : Finite {t : ℂ // Point Complex.I n t} :=
    Nat.finite_of_card_ne_zero (by rw [hc]; decide)
  refine (Nat.bijective_iff_injective_and_card _).mpr ⟨?_,by rw [hc,degree_card a h,hd]⟩
  exact fun _ _ he => ratio_inj a h σ (congrArg Subtype.val he)

include a in
lemma ratio_rotation (hd : degree s i z = 12) :
    ∃ (r : ℂ) (e : Equiv.Perm (GroupE s i z)), r ≠ 1 ∧ ‖r‖ = 1 ∧
      ∀ τ, ratio h σ (e τ) = r * ratio h σ τ := by
  let b := complex_axis a σ
  let r := turn (σ (realEntry s i z)) Complex.I 1
  have hr : r^6 = 1 := b.turn_pow 1
  have hr0 : r ≠ 0 := by intro e; simp [e] at hr
  have hr1 : r ≠ 1 := by
    intro e
    have : (1 : Fin 6) = 0 := b.turn_inj (e.trans (by simp [turn]))
    exact (by decide : (1 : Fin 6) ≠ 0) this
  have hr2 : ‖r‖ = 1 := by
    apply pow_left_inj₀ (norm_nonneg _) zero_le_one (by decide : 6 ≠ 0) |>.mp
    rw [← norm_pow,hr,norm_one,one_pow]
  let d := Equiv.ofBijective _ (ratio_bij a h σ hd)
  let f := fun τ => d.symm ⟨r * ratio h σ τ, (ratio_point h σ τ).turn b 1⟩
  have hf : ∀ τ, ratio h σ (f τ) = r * ratio h σ τ :=
    fun τ => congrArg Subtype.val (d.apply_symm_apply ⟨r * ratio h σ τ,(ratio_point h σ τ).turn b 1⟩)
  have hi : Function.Injective f := by
    intro x y he
    apply ratio_inj a h σ
    exact mul_left_cancel₀ hr0 (by rw [← hf,← hf,he])
  exact ⟨r,Equiv.ofBijective f (hi.bijective_of_nat_card_le le_rfl),hr1,hr2,hf⟩

end
end BealWork.Cover
end

/- SplitRows.lean -/
section
namespace BealWork.Cover
open scoped ComplexConjugate
noncomputable section

variable {K : Type*} [Field K] [CharZero K] {s i z : K}

def fstSplit (s i x y : K) := (y-phase s (-i)*x)/i
def sndSplit (s i x y : K) := (phase s i*x-y)/i
def quad {A : Type*} [CommRing A] (s x y : A) := x^2-s*x*y+y^2

lemma fst_split_row (a : Axis s i) (x y : K) :
    fstSplit s i (x+y) (phase s i*x+phase s (-i)*y) = x := by
  unfold fstSplit phase
  field_simp [imag_ne_zero a.imag_sq]
  ring

lemma snd_split_row (a : Axis s i) (x y : K) :
    sndSplit s i (x+y) (phase s i*x+phase s (-i)*y) = y := by
  unfold sndSplit phase
  field_simp [imag_ne_zero a.imag_sq]
  ring

lemma split_sum (a : Axis s i) (x y : K) :
    fstSplit s i x y + sndSplit s i x y = x := by
  unfold fstSplit sndSplit phase
  field_simp [imag_ne_zero a.imag_sq]
  ring

lemma split_mix (a : Axis s i) (x y : K) :
    phase s i * fstSplit s i x y + phase s (-i) * sndSplit s i x y = y := by
  unfold fstSplit sndSplit phase
  field_simp [imag_ne_zero a.imag_sq]
  ring

lemma split_mul (a : Axis s i) (x y : K) :
    fstSplit s i x y * sndSplit s i x y = quad s x y := by
  rw [fstSplit,sndSplit,div_mul_div_comm,← sq,a.imag_sq,div_neg,div_one,quad]
  linear_combination x^2 * a.phase_pair - (x*y) * a.phase_sum

lemma quad_row (a : Axis s i) (x y : K) :
    quad s (x+y) (phase s i*x+phase s (-i)*y) = x*y := by
  rw [← split_mul a,fst_split_row a,snd_split_row a]

lemma split_det (a : Axis s i) (x y u v : K) :
    x*v - y*u =
      -i * (fstSplit s i x y * sndSplit s i u v - sndSplit s i x y * fstSplit s i u v) := by
  unfold fstSplit sndSplit phase
  field_simp [imag_ne_zero a.imag_sq]
  ring

lemma split_flag_ratio (a : Axis s i) {t : K} {b : BasisRow K}
    (ht : Represents s i t b) :
    fstSplit s i b.x b.y = t * sndSplit s i b.x b.y := by
  unfold Represents at ht
  unfold fstSplit sndSplit
  field_simp [imag_ne_zero a.imag_sq]
  linear_combination ht

def energy (s x y : ℂ) :=
  ‖fstSplit s Complex.I x y‖^2 + ‖sndSplit s Complex.I x y‖^2

lemma split_reals {s x y : ℂ} (hs : s^2 = 3) (hx : conj x = x) (hy : conj y = y) :
    conj (fstSplit s Complex.I x y) = sndSplit s Complex.I x y := by
  simp [fstSplit,sndSplit,phase,real_square hs,hx,hy,map_ofNat]
  ring

lemma energy_reals {s x y : ℂ} (hs : s^2 = 3) (hx : conj x = x) (hy : conj y = y) :
    energy s x y = 2 * ‖quad s x y‖ := by
  have a : Axis s Complex.I := ⟨hs,Complex.I_sq⟩
  rw [energy,← split_mul a,← split_reals hs hx hy,norm_mul,RCLike.norm_conj]
  ring

lemma energy_scaled {s : ℂ} (a : Axis s Complex.I) (c t : ℂ) :
    energy s (c*(t+1)) (c*(phase s Complex.I*t+phase s (-Complex.I))) =
      ‖c‖^2*(‖t‖^2+1) := by
  rw [mul_add c t,mul_one,
    show c*(phase s Complex.I*t + phase s (-Complex.I)) =
      phase s Complex.I*(c*t)+phase s (-Complex.I)*c by ring,
    energy,fst_split_row a,snd_split_row a,norm_mul]
  ring

end
end BealWork.Cover
end
