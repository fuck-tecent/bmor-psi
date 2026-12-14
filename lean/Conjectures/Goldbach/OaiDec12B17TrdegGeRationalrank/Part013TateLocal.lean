import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part104TateJet
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Shared.TateShift
section

/-!
# Shifting restricted power series
-/

section
noncomputable section
open Filter
open scoped Topology

namespace PowerSeries.Tate

variable {K : Type*} [NormedField K] [IsUltrametricDist K] {r : ℝ}

instance : IsDomain (Tate K r) := Function.Injective.isDomain forget forget_injective

@[simp] lemma var_ne_zero : (var : Tate K r) ≠ 0 := by
  intro h
  simpa using congrArg forget h

variable [hr : Fact (0 < r)]

/-- Drop initial coefficients. -/
def shift (n : ℕ) : Tate K r →ₗ[K] Tate K r where
  toFun f := ⟨mk (fun i => coeff (i+n) (forget f)), by
    change IsRestricted r (mk _)
    apply (PowerSeries.isRestricted_iff' r _).mpr
    have hf := (PowerSeries.isRestricted_iff' r _).mp f.restricted
    have h := (hf.comp (tendsto_add_atTop_nat n)).div_const (r^n)
    simpa [Function.comp_def, pow_add, ← mul_assoc, hr.out.ne'] using h⟩
  map_add' f g := by
    apply forget_injective
    change mk (fun i => coeff (i+n) (forget (f + g))) = mk (fun i => coeff (i+n) (forget f)) +
      mk (fun i => coeff (i+n) (forget g))
    ext; simp
  map_smul' c f := by
    apply forget_injective
    change mk (fun i => coeff (i+n) (forget (c • f))) = c • mk (fun i => coeff (i+n) (forget f))
    ext; simp

@[simp] theorem coeff_shift (f : Tate K r) (n i : ℕ) :
    coeff i (forget (shift n f)) = coeff (i+n) (forget f) :=
  coeff_mk i (fun i => coeff (i+n) (forget f))

lemma norm_shift_le (f : Tate K r) (n : ℕ) :
    ‖shift n f‖ ≤ (r^n)⁻¹ * ‖f‖ := by
  refine norm_le_iff.mpr fun i => ?_
  rw [coeff_shift, ← div_eq_inv_mul, le_div_iff₀ (pow_pos hr.out n), mul_assoc, ← pow_add]
  exact f.coeff_le _

lemma continuous_shift (n : ℕ) :
    Continuous (shift n : Tate K r → Tate K r) :=
  ((shift n).mkContinuous _ (fun f => norm_shift_le f n)).continuous

@[simp] theorem shift_mul_var_pow (f : Tate K r) (n : ℕ) :
    shift n (f * var^n) = f := by
  apply Tate.ext; intro i
  rw [coeff_shift, map_mul, map_pow, forget_var, coeff_mul_X_pow]

theorem sum_add_shift_mul_var_pow (f : Tate K r) (n : ℕ) :
    (∑ i ∈ Finset.range n, coeff i (forget f) • var^i) + shift n f * var^n = f := by
  apply Tate.ext; intro i
  simp only [map_add, map_sum, map_smul, map_pow, forget_var, map_mul, coeff_mul_X_pow',
    coeff_shift, coeff_X_pow]
  by_cases h : i < n
  · simp [h, not_le.mpr h]
  · simp [h, not_lt.mp h, Nat.sub_add_cancel (not_lt.mp h)]

theorem constant_add_shift_mul_var (f : Tate K r) :
    algebraMap K (Tate K r) (constantCoeff (forget f)) + shift 1 f * var = f := by
  simpa [Algebra.smul_def] using f.sum_add_shift_mul_var_pow 1

variable [CompleteSpace K]

theorem norm_eval_sub_le (f : Tate K r) {a b : K} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) :
    ‖eval ha f - eval hb f‖ ≤ (r⁻¹ * ‖f‖) * ‖a - b‖ := by
  have hab : ‖a-b‖ ≤ r := by
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le ha (by simpa))
  have eq := congrArg (eval hab) (constant_add_shift_mul_var (translate hb f))
  rw [map_add, constantCoeff_translate, AlgHom.commutes, Algebra.algebraMap_self,
    RingHom.id_apply, map_mul, eval_var, eval_translate] at eq

  have eq' : eval ha f - eval hb f = eval hab (shift 1 (translate hb f)) * (a-b) := by
    rw [sub_eq_iff_eq_add', eq]; simp
  rw [eq', norm_mul]
  refine mul_le_mul_of_nonneg_right ((norm_eval_le _ _).trans ((norm_shift_le _ _).trans ?_))
    (norm_nonneg _)
  rw [pow_one]
  exact mul_le_mul_of_nonneg_left (norm_translate_le _ _) (inv_nonneg.mpr hr.out.le)

theorem continuous_eval_arg (f : Tate K r) :
    Continuous (fun a : {a : K // ‖a‖ ≤ r} => eval a.2 f) := by
  have hc : 0 ≤ r⁻¹ * ‖f‖ := by have := hr.out; positivity
  exact (LipschitzWith.of_dist_le_mul (K := ⟨_,hc⟩) fun a b => by
    rw [Subtype.dist_eq, dist_eq_norm, dist_eq_norm]; exact f.norm_eval_sub_le ..).continuous

end PowerSeries.Tate

end
end
end

-- OAI.NumberTheory.Transcendence.Shared.TatePrincipal
section

/-!
# The univariate Tate algebra at radius one is principal

Short proof using the distance to a principal ideal, and a
minimal largest index above a threshold.
-/

section

namespace PowerSeries.Tate

open Filter Topology

variable {K : Type*} [NormedField K] [IsUltrametricDist K]
  {f g : Tate K 1} {i j : ℕ}

def Highest (f : Tate K 1) (i : ℕ) : Prop :=
  ‖coeff i (forget f)‖ = ‖f‖ ∧
    ∀ j, i < j → ‖coeff j (forget f)‖ < ‖f‖

lemma coeff_norm_le (f : Tate K 1) (i : ℕ) : ‖coeff i (forget f)‖ ≤ ‖f‖ := by
  simpa using coeff_le f i

lemma finite_above (f : Tate K 1) {a : ℝ} (ha : 0 < a) :
    {i | a ≤ ‖coeff i (forget f)‖}.Finite := by
  have h : Tendsto (fun i => ‖coeff i (forget f)‖) cofinite (𝓝 0) := by
    simpa [Nat.cofinite_eq_atTop] using
      (PowerSeries.isRestricted_iff' 1 _).mp f.restricted
  simpa [mem_cofinite] using h.eventually (gt_mem_nhds ha)

lemma exists_eq_coeff_norm (f : Tate K 1) : ∃ i, ‖coeff i (forget f)‖ = ‖f‖ := by
  by_cases h : f = 0
  · exact ⟨0, by simp [h]⟩
  have : ∃ i, coeff i (forget f) ≠ 0 := by
    by_contra! hh
    exact h (by apply Tate.ext; intro i; simp [hh])
  obtain ⟨i, hi⟩ := this
  obtain ⟨j, hj, le⟩ := Set.exists_max_image _ (fun j => ‖coeff j (forget f)‖)
    (finite_above f (norm_pos_iff.mpr hi)) ⟨i, by simp⟩
  exact ⟨j, (f.coeff_norm_le j).antisymm (norm_le_iff.mpr (by
    intro k
    rw [one_pow, mul_one]
    exact (le_or_gt _ _).elim (le k) fun p => p.le.trans hj))⟩

lemma exists_highest (hf : f ≠ 0) : ∃ i, Highest f i := by
  obtain ⟨i, hi⟩ := exists_eq_coeff_norm f
  obtain ⟨j, hj, le⟩ := Set.exists_max_image _ id
    (finite_above f (norm_pos_iff.mpr hf)) ⟨i, hi.ge⟩
  exact ⟨j, (f.coeff_norm_le j).antisymm hj, fun k hk => lt_of_not_ge (fun e => hk.not_ge (le k e))⟩

lemma Highest.pos (hi : Highest f i) : 0 < ‖f‖ :=
  (norm_nonneg _).trans_lt (hi.2 _ (Nat.lt_succ_self i))

lemma Highest.shift_lt (hi : Highest f i) : ‖shift (i+1) f‖ < ‖f‖ := by
  obtain ⟨k, hk⟩ := exists_eq_coeff_norm (shift (i+1) f)
  rw [← hk, coeff_shift]
  exact hi.2 _ (by omega)

lemma Highest.coeff_norm_mul (hi : Highest f i) (hj : Highest g j) :
    ‖coeff (i+j) (forget (f*g))‖ = ‖f‖ * ‖g‖ := by
  rw [map_mul, coeff_mul]
  rw [IsNonarchimedean.apply_sum_eq_of_lt
    (hna := IsUltrametricDist.isNonarchimedean_norm (R := K))
    (f_neg := fun a : K => norm_neg a)
    (hk := Finset.HasAntidiagonal.mem_antidiagonal.mpr (show (i,j).1 + (i,j).2 = i+j from rfl))]
  · rw [norm_mul, hi.1, hj.1]
  rintro ⟨a,b⟩ hab ne
  simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hab
  rw [norm_mul, norm_mul, hi.1, hj.1]
  by_cases h : i < a
  · exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (hi.2 a h)
      (g.coeff_norm_le b) (norm_nonneg _) hj.pos
  have : j < b := by
    simp only [Ne, Prod.mk.injEq] at ne
    omega
  rw [mul_comm, mul_comm ‖f‖]
  exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (hj.2 b this)
    (f.coeff_norm_le a) (norm_nonneg _) hi.pos

instance : NormMulClass (Tate K 1) where
  norm_mul f g := by
    by_cases hf : f = 0
    · simp [hf]
    by_cases hg : g = 0
    · simp [hg]
    obtain ⟨i, hi⟩ := exists_highest hf
    obtain ⟨j, hj⟩ := exists_highest hg
    refine (norm_mul_le ..).antisymm ?_
    rw [← hi.coeff_norm_mul hj]
    exact coeff_norm_le ..

lemma highest_of_isUnit (hf : IsUnit f) : Highest f 0 := by
  obtain ⟨g, hg⟩ := isUnit_iff_exists_inv.mp hf
  obtain ⟨i, hi⟩ := exists_highest hf.ne_zero
  obtain ⟨j, hj⟩ := exists_highest (right_ne_zero_of_mul_eq_one hg)
  have : i = 0 := by
    by_contra ne
    have h := hi.coeff_norm_mul hj
    rw [← norm_mul, hg, map_one, coeff_one, ite_eq_right (by omega), norm_zero, norm_one] at h
    exact zero_ne_one h
  exact this ▸ hi

lemma unit_approx (hf : IsUnit f) :
    ∃ a : K, ‖f - algebraMap K _ a‖ < ‖a‖ := by
  have h := highest_of_isUnit hf
  refine ⟨constantCoeff (forget f), ?_⟩
  rw [← coeff_zero_eq_constantCoeff_apply, h.1, coeff_zero_eq_constantCoeff_apply,
    sub_eq_of_eq_add' (constant_add_shift_mul_var f).symm, norm_mul, norm_var, mul_one]
  exact h.shift_lt

lemma var_dvd : var ∣ f ↔ constantCoeff (forget f) = 0 := by
  constructor
  · rintro ⟨g, rfl⟩
    simp
  intro h
  have e := (constant_add_shift_mul_var f).symm
  rw [h, map_zero, zero_add] at e
  exact dvd_of_mul_left_eq _ e.symm

lemma prime_var : Prime (var : Tate K 1) := by
  refine ⟨var_ne_zero, fun h => ?_, fun a b => ?_⟩
  · simpa using (var_dvd.mp (h.dvd : var ∣ (1 : Tate K 1)))
  rw [var_dvd, var_dvd, var_dvd, map_mul, map_mul, mul_eq_zero]
  exact id

lemma Highest.lower_tail (hi : Highest f i) (b r : ℝ) (hr : 0 < r)
    (gap : ‖shift (i+1) f‖ < r * ‖f‖) (hb : 0 < b)
    (g : Tate K 1) (hg : ‖g‖ < b / r) :
    ∃ h, ∀ j ≥ i, ‖coeff j (forget (g - f*h))‖ < b := by
  obtain ⟨m, hm⟩ := (finite_above g hb).bddAbove
  suffices ∀ (n : ℕ) (g : Tate K 1), ‖g‖ < b / r →
      (∀ j ≥ i + n, ‖coeff j (forget g)‖ < b) →
      ∃ h, ∀ j ≥ i, ‖coeff j (forget (g - f*h))‖ < b from
    this (m+1) g hg fun j hj => lt_of_not_ge (fun e => by have := hm e; omega)
  intro n
  induction n with
  | zero =>
    intro g _ t
    exact ⟨0, by simpa⟩
  | succ n ih =>
    intro g hg t
    let a := coeff (i+n) (forget g) / coeff i (forget f)
    have nz : coeff i (forget f) ≠ 0 := norm_pos_iff.mp (hi.1.symm ▸ hi.pos)
    have bound : ‖a‖ * ‖f‖ < b / r := by
      unfold a
      rw [norm_div, hi.1, div_mul_cancel₀ _ hi.pos.ne']
      exact (g.coeff_norm_le _).trans_lt hg
    have small : ‖a‖ * ‖shift (i+1) f‖ < b := by
      refine (mul_le_mul_of_nonneg_left gap.le (norm_nonneg a)).trans_lt ?_
      rwa [mul_comm r, ← mul_assoc, ← lt_div_iff₀ hr]
    obtain ⟨h, hh⟩ := ih (g - f*(a • var^n)) (by
      rw [sub_eq_add_neg]
      refine (norm_add_le_max ..).trans_lt (max_lt hg ?_)
      simpa [norm_smul, norm_pow, norm_mul] using bound) (by
        rintro j hj
        rw [mul_smul_comm, map_sub, map_sub, map_smul, map_smul, map_mul, map_pow, forget_var,
          coeff_mul_X_pow', ite_eq_left (by omega), smul_eq_mul]
        rcases hj.eq_or_lt with rfl|hj
        · dsimp only [a]
          rw [Nat.add_sub_cancel, div_mul_cancel₀ _ nz, sub_self, norm_zero]
          exact hb
        rw [sub_eq_add_neg]
        refine (IsUltrametricDist.norm_add_le_max ..).trans_lt
          (max_lt (t j (by omega)) ?_)
        rw [norm_neg, norm_mul]
        refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) small
        have := (shift (i+1) f).coeff_norm_le (j-n-(i+1))
        rwa [coeff_shift, Nat.sub_add_cancel (by omega)] at this)
    exact ⟨a • var^n + h, by rwa [mul_add, ← sub_sub]⟩

variable [CompleteSpace K]

lemma Highest.closed (hi : Highest f i) : IsClosed (Set.range (f * ·)) := by
  refine (AntilipschitzWith.of_le_mul_dist (K := NNReal.mk ‖f‖⁻¹ (by positivity)) ?_).isClosed_range
    (LipschitzWith.of_dist_le_mul (K := NNReal.mk ‖f‖ (by positivity)) ?_).uniformContinuous
  · intro x y
    rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, NNReal.coe_mk, inv_mul_cancel_left₀ hi.pos.ne']
  · intro x y
    rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, NNReal.coe_mk]

lemma Highest.smaller (hi : Highest f i) (h : ¬ f ∣ g) :
    ∃ c j, Highest (g - f*c) j ∧ j < i := by
  let b := Metric.infDist g (Set.range (f * ·))
  have hb : 0 < b := (hi.closed.notMem_iff_infDist_pos (Set.range_nonempty _)).mp
    (fun ⟨_,e⟩ => h ⟨_,e.symm⟩)
  obtain ⟨r, gap, r1⟩ := exists_between ((div_lt_one hi.pos).mpr hi.shift_lt)
  have rp : 0 < r := lt_of_le_of_lt (by positivity) gap
  have lt : b < b / r := (lt_div_iff₀ rp).mpr (mul_lt_of_lt_one_right hb r1)
  obtain ⟨_, ⟨u, rfl⟩, hu⟩ := (Metric.infDist_lt_iff (Set.range_nonempty _)).mp lt
  rw [dist_eq_norm] at hu
  obtain ⟨v, hv⟩ := hi.lower_tail b r rp ((div_lt_iff₀ hi.pos).mp gap) hb _ hu
  rw [sub_sub, ← mul_add] at hv
  have low : b ≤ ‖g - f*(u+v)‖ := by
    rw [← dist_eq_norm]
    exact Metric.infDist_le_dist_of_mem ⟨_,rfl⟩
  obtain ⟨j, hj⟩ := exists_highest (norm_pos_iff.mp (hb.trans_le low))
  exact ⟨u+v, j, hj, lt_of_not_ge (fun e => (hv j e).not_ge (hj.1.symm ▸ low))⟩

instance : IsPrincipalIdealRing (Tate K 1) := by
  classical
  refine ⟨fun I => ?_⟩
  by_cases h : I = ⊥
  · rw [h]
    infer_instance
  have ex : ∃ i, ∃ f ∈ I, Highest f i := by
    obtain ⟨f, hf, ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    obtain ⟨i, hi⟩ := exists_highest ne
    exact ⟨i, f, hf, hi⟩
  obtain ⟨f, hf, hi⟩ := Nat.find_spec ex
  refine ⟨f, le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem _ _).mpr hf)⟩
  intro g hg
  apply Ideal.mem_span_singleton.mpr
  by_contra nd
  obtain ⟨c, j, hj, lt⟩ := hi.smaller nd
  exact Nat.find_min ex lt ⟨_, I.sub_mem hg (I.mul_mem_right _ hf), hj⟩

end PowerSeries.Tate

end
end

-- OAI.NumberTheory.Transcendence.Shared.TateLocal
section

/-!
# A local ring in the Tate algebra

The subring of elements congruent modulo norm < 1 to a constant of
norm ≤ 1 is henselian local. Also, over algebraically closed base, units
of the Tate algebra are ℓ-divisible for |ℓ| = 1.
-/

section

open IsLocalRing

namespace OAI.NumberTheory.Transcendence

open Polynomial

lemma henselian_of_bounded {R : Type*} [NormedCommRing R] [CompleteSpace R]
    [IsLocalRing R] (h : ∀ x : R, ‖x‖ ≤ 1) (hm : ∀ x ∈ maximalIdeal R, ‖x‖ < 1) :
    HenselianLocalRing R := by
  constructor
  intro f _ a ha hd
  obtain ⟨u,hu⟩ := isUnit_iff_exists_inv.mp hd
  let r := f.eval a
  obtain ⟨g,hg⟩ := (f.map C).exists_mul_sq_add_linear_part_eq_eval_add (C a) (C r * X)
  have comp (p q : R[X]) : (p.map C).eval q = p.comp q := eval_map _ _
  rw [derivative_map, comp, comp, comp] at hg
  let p := C (-u) * g * X^2
  let F (x : R) := r * p.eval x - u
  have c : ContractingWith ‖r‖₊ F := by
    refine ⟨hm r ha, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    obtain ⟨z,hz⟩ := p.sub_dvd_eval_sub x y
    unfold F
    rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_right, ← mul_sub, hz]
    exact (norm_mul_le ..).trans (mul_le_mul_of_nonneg_left
      ((norm_mul_le ..).trans (mul_le_of_le_one_right (norm_nonneg _) (h z))) (norm_nonneg _))
  obtain ⟨x,hx,_⟩ := c.exists_fixedPoint 0 (edist_ne_top _ _)
  refine ⟨a+r*x, ?_, by simpa using (maximalIdeal R).mul_mem_right x ha⟩
  apply_fun eval x at hg
  simp only [eval_add, eval_mul, eval_pow, eval_comp, eval_C, eval_X] at hg
  simp only [Function.IsFixedPt, F, p, eval_mul, eval_C, eval_pow, eval_X] at hx
  change f.eval _ = 0
  rw [← hg]
  linear_combination - r * (derivative f).eval a * hx - (r + (r*x)^2 * g.eval x) * hu

end OAI.NumberTheory.Transcendence

namespace PowerSeries.Tate

variable (K : Type*) [NormedField K] [IsUltrametricDist K]

/-- Integral with constant reduction. -/
def localRing : Subring (Tate K 1) := {
  carrier := {f | ‖f‖ ≤ 1 ∧ ∃ a : K, ‖a‖ ≤ 1 ∧ ‖f - (algebraMap K (Tate K 1)) a‖ < 1}
  zero_mem' := ⟨by simp, 0, by simp⟩
  one_mem' := ⟨by simp, 1, by simp⟩
  neg_mem' := by
    rintro f ⟨hf,a,ha,h⟩
    exact ⟨by simpa, -a, by simpa, by rwa [map_neg, ← neg_sub', norm_neg]⟩
  , add_mem' := by
    rintro f g ⟨hf,a,ha,h⟩ ⟨hg,b,hb,k⟩
    exact ⟨(norm_add_le_max ..).trans (max_le hf hg), a+b,
      (IsUltrametricDist.norm_add_le_max ..).trans (max_le ha hb), by
        rw [map_add, add_sub_add_comm]
        exact (norm_add_le_max ..).trans_lt (max_lt h k)⟩
  mul_mem' := by
    rintro f g ⟨hf,a,ha,h⟩ ⟨hg,b,hb,k⟩
    refine ⟨by rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hg).trans hf, a*b,
      by rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hb).trans ha, ?_⟩
    rw [map_mul, show f*g - (algebraMap K (Tate K 1)) a * (algebraMap K (Tate K 1)) b = (f - (algebraMap K (Tate K 1)) a)*g + (g - (algebraMap K (Tate K 1)) b)*(algebraMap K (Tate K 1)) a by ring]
    refine (norm_add_le_max ..).trans_lt (max_lt ?_ ?_)
    · rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hg).trans_lt h
    · rw [norm_mul, norm_algebraMap']
      exact (mul_le_of_le_one_right (norm_nonneg _) ha).trans_lt k }

variable {K}

lemma mem_localRing {f : Tate K 1} {a : K} (ha : ‖a‖ ≤ 1) (h : ‖f - (algebraMap K (Tate K 1)) a‖ < 1) :
    f ∈ localRing K :=
  ⟨by
    rw [← sub_add_cancel f ((algebraMap K (Tate K 1)) a)]
    exact (norm_add_le_max ..).trans (max_le h.le (by simpa)), a, ha, h⟩

lemma small_mem {f : Tate K 1} (h : ‖f‖ < 1) : f ∈ localRing K :=
  mem_localRing (a := 0) (by simp) (by simpa)

lemma const_mem {a : K} (ha : ‖a‖ ≤ 1) : (algebraMap K (Tate K 1)) a ∈ localRing K :=
  mem_localRing ha (by simp)

lemma local_bound (x : localRing K) : ‖x‖ ≤ 1 := x.property.1

variable [CompleteSpace K]

instance : CompleteSpace (localRing K) :=
  @IsClosed.completeSpace_coe _ _ _ _ ((localRing K).toAddSubgroup.isClosed_of_isOpen (by
    refine Metric.isOpen_iff.mpr fun f hf => ⟨1, one_pos, fun g hg => ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hg
    rw [← sub_add_cancel g f]
    exact (localRing K).add_mem (small_mem hg) hf))

omit [CompleteSpace K] in
lemma normalize_diff {f : Tate K 1} {a : K} (h : ‖f - (algebraMap K (Tate K 1)) a‖ < ‖a‖) :
    ‖f * (algebraMap K (Tate K 1)) a⁻¹ - 1‖ < 1 := by
  have pos := (norm_nonneg _).trans_lt h
  rw [← map_one (algebraMap K (Tate K 1)), ← mul_inv_cancel₀ (norm_pos_iff.mp pos), map_mul,
    ← sub_mul, norm_mul, norm_algebraMap', norm_inv, ← div_eq_mul_inv]
  exact (div_lt_one pos).mpr h

lemma local_nonunit (x : localRing K) : ¬ IsUnit x ↔ ‖x‖ < 1 := by
  constructor
  · contrapose!
    intro hx
    obtain ⟨a,ha,h⟩ := x.property.2
    have an : ‖a‖ = 1 := by
      by_contra ne
      exact hx.not_gt (show ‖x.val‖ < 1 by
        rw [← sub_add_cancel x.val ((algebraMap K (Tate K 1)) a)]
        exact (norm_add_le_max ..).trans_lt (max_lt h (by simpa using ha.lt_of_ne ne)))
    let y : localRing K := ⟨(algebraMap K (Tate K 1)) a⁻¹, const_mem (by simp [an])⟩
    have lt : ‖1 - x*y‖ < 1 := by
      rw [norm_sub_rev]
      exact normalize_diff (an.symm ▸ h)
    have := isUnit_one_sub_of_norm_lt_one lt
    rw [sub_sub_cancel, IsUnit.mul_iff] at this
    exact this.1
  · intro hx u
    obtain ⟨y,hy⟩ := isUnit_iff_exists_inv.mp u
    have := (norm_mul_le x y).trans (mul_le_of_le_one_right (norm_nonneg _) (local_bound y))
    rw [hy, norm_one] at this
    exact hx.not_ge this

instance : IsLocalRing (localRing K) :=
  .of_nonunits_add fun a b ha hb => (local_nonunit _).mpr <|
    (norm_add_le_max a.val b.val).trans_lt (max_lt
      ((local_nonunit _).mp ha) ((local_nonunit _).mp hb))

lemma local_maximal (x : localRing K) : x ∈ maximalIdeal (localRing K) ↔ ‖x‖ < 1 :=
  local_nonunit x

instance : HenselianLocalRing (localRing K) :=
  OAI.NumberTheory.Transcendence.henselian_of_bounded local_bound (fun x => (local_maximal x).mp)

lemma unit_divisible (ℓ : ℕ) (n : ‖(ℓ : K)‖ = 1) (roots : ∀ a : K, ∃ b, b^ℓ = a)
    {f : Tate K 1} (hf : IsUnit f) : ∃ g, g^ℓ = f := by
  obtain ⟨a,ha⟩ := unit_approx hf
  have h := normalize_diff ha
  let x : localRing K := ⟨f * (algebraMap K (Tate K 1)) a⁻¹, mem_localRing (a := 1) (by simp) (by rwa [map_one])⟩
  have unit : IsUnit (ℓ : localRing K) := by
    by_contra no
    have this := (local_nonunit _).mp no
    change ‖(ℓ : localRing K).val‖ < 1 at this
    rw [Subring.coe_natCast] at this
    rw [← map_natCast (algebraMap K (Tate K 1)), norm_algebraMap', n] at this
    exact lt_irrefl _ this
  have ne : ℓ ≠ 0 := by rintro rfl; simp at n
  obtain ⟨y,hy,_⟩ := HenselianLocalRing.is_henselian _
    (Polynomial.monic_X_pow_sub_C x ne) 1 (by
      simp
      rw [local_nonunit, norm_sub_rev]
      exact h) (by simpa [Polynomial.derivative_X_pow])
  have eq : y^ℓ = x := by simpa [Polynomial.IsRoot, sub_eq_zero] using hy
  have eq' : y.val^ℓ = f * (algebraMap K (Tate K 1)) a⁻¹ := congrArg Subtype.val eq
  obtain ⟨b,hb⟩ := roots a
  refine ⟨y.val * (algebraMap K (Tate K 1)) b, ?_⟩
  have nz := norm_pos_iff.mp ((norm_nonneg _).trans_lt ha)
  rw [mul_pow, eq', ← map_pow, hb, mul_assoc, ← map_mul, inv_mul_cancel₀ nz, map_one, mul_one]

end PowerSeries.Tate

namespace PowerSeries.Tate

variable {K : Type*} [NormedField K] [IsUltrametricDist K]
    {σ : K →+* K} (hs : ∀ a, ‖σ a‖ = ‖a‖)

noncomputable def twist (hs : ∀ a, ‖σ a‖ = ‖a‖) : Tate K 1 →+* Tate K 1 where
  toFun f := ⟨map σ (forget f), by
    change PowerSeries.IsRestricted 1 (map σ (forget f))
    rw [PowerSeries.isRestricted_iff']
    have h := (PowerSeries.isRestricted_iff' 1 _).mp f.restricted
    simpa only [PowerSeries.coeff_map, hs] using h⟩
  map_one' := forget_injective (map_one (map σ))
  map_mul' f g := forget_injective (map_mul (map σ) (forget f) (forget g))
  map_zero' := forget_injective (map_zero (map σ))
  map_add' f g := forget_injective (map_add (map σ) (forget f) (forget g))

lemma forget_twist (f : Tate K 1) : forget (twist hs f) = map σ (forget f) := rfl

lemma norm_twist (f : Tate K 1) : ‖twist hs f‖ = ‖f‖ := by
  simp [norm_eq, forget_twist, hs]

lemma twist_const (a : K) : twist hs ((algebraMap K (Tate K 1)) a) = (algebraMap K (Tate K 1)) (σ a) :=
  forget_injective (by simp [forget_twist])

lemma twist_var : twist hs var = var :=
  forget_injective (by simp [forget_twist])

lemma twist_local {f : Tate K 1} (h : f ∈ localRing K) : twist hs f ∈ localRing K := by
  obtain ⟨a,ha,h⟩ := h.2
  exact mem_localRing (a := σ a) (by rwa [hs]) (by rwa [← twist_const hs, ← map_sub, norm_twist])

lemma twist_eval {A : Type*} [NormedRing A] [NormOneClass A] [NormedAlgebra K A]
    [IsUltrametricDist A] [CompleteSpace A]
    (τ : A →+* A) (n : ∀ a, ‖τ a‖ = ‖a‖)
    (comm : ∀ a, τ (algebraMap K A a) = algebraMap K A (σ a))
    {x : A} (hx : ‖x‖ ≤ 1) (fixed : τ x = x) (f : Tate K 1) :
    eval hx (twist hs f) = τ (eval hx f) := by
  induction f using induction with
  | closed =>
    have c₁ := (AddMonoidHomClass.isometry_of_norm τ n).continuous
    have c₂ := (AddMonoidHomClass.isometry_of_norm _ (norm_twist hs)).continuous
    exact isClosed_eq ((continuous_eval _).comp c₂) (c₁.comp (continuous_eval _))
  | power => simp [Algebra.smul_def, twist_const, twist_var, comm, fixed]
  | add _ _ e d => rw [map_add, map_add, map_add, map_add, e, d]

end PowerSeries.Tate

end
end
