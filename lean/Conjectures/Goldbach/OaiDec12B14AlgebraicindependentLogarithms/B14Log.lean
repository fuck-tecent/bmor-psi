import Mathlib
-- OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0 (see LICENSE).
-- Modified for version 4.36.0. Merged, pruned and adapted for B14.
-- Adapted for the Goldbach module layout and strict checks.

-- PadicLogarithms.Log.Def
section
/-!
# Definition of the p-adic logarithm

The separate theory files prove existence and uniqueness for the defining property
(`OAI.NumberTheory.Transcendence.PadicLogarithms.LogCorrect`) and develop the API of the logarithm.
-/

section

noncomputable section

namespace PadicComplex

/-- Specification of the normalized p-adic logarithm: additive on nonzero products,
given by the usual series near 1, and killing p. Junk value 0 at 0. -/
structure IsLog (p : ℕ) {K : Type*} [NormedField K] (f : K → K) : Prop where
  at_zero : f 0 = 0
  mul {x y : K} : x ≠ 0 → y ≠ 0 → f (x * y) = f x + f y
  at_p : f p = 0
  series {x : K} : ‖x‖ < 1 →
    HasSum (fun n : ℕ => (-1) ^ n * x ^ (n+1) / ((n : K) + 1)) (f (1+x))

/-- The normalized p-adic logarithm on `ℂ_[p]`. -/
def log {p : ℕ} [Fact p.Prime] : ℂ_[p] → ℂ_[p] :=
  Classical.epsilon (IsLog p)

end PadicComplex

/-- The normalized p-adic logarithm on `ℚ_[p]`. -/
def Padic.log {p : ℕ} [Fact p.Prime] : ℚ_[p] → ℚ_[p] :=
  Classical.epsilon (PadicComplex.IsLog p)

namespace OAI.NumberTheory.Transcendence.PadicLogarithms

/-- Both logarithms are uniquely characterized by their defining property. -/
def LogCorrect : Prop :=
  ∀ (p : ℕ) [Fact p.Prime],
    (∀ f : ℂ_[p] → ℂ_[p], PadicComplex.IsLog p f ↔ f = PadicComplex.log) ∧
    (∀ f : ℚ_[p] → ℚ_[p], PadicComplex.IsLog p f ↔ f = Padic.log)

end OAI.NumberTheory.Transcendence.PadicLogarithms
end
end
end

-- PadicLogarithms.Log.Series
section
/-!
# The local logarithm via a limit of powers

On the open unit disc around 1 the logarithm series equals the limit
of (x^(p^n) - 1) / p^n as n tends to infinity. We prove this directly
by the binomial formula and dominated convergence. This also makes
the homomorphism property transparent.
-/

noncomputable section
namespace PadicComplex

open Topology Filter

namespace LogTheory
variable (p : ℕ) [hp : Fact p.Prime] (K : Type*) [NormedField K]
  [NormedAlgebra ℚ_[p] K]
include p

lemma norm_p : ‖(p : K)‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap', Padic.norm_p]

lemma norm_p_lt_one : ‖(p : K)‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap']
  exact Padic.norm_p_lt_one

lemma norm_natCast {n : ℕ} (hn : 0 < n) :
    ‖(n : K)‖ = ((p : ℝ) ^ multiplicity p n)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap',
    Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr hn.ne'),
    Padic.valuation_natCast, zpow_neg, zpow_natCast]

lemma inv_norm_natCast_le (n : ℕ) :
    ‖(n : K)‖⁻¹ ≤ (n : ℝ) := by
  obtain rfl | hn := Nat.eq_zero_or_pos n
  · simp
  rw [norm_natCast p K hn, inv_inv]
  exact_mod_cast Nat.le_of_dvd hn (pow_multiplicity_dvd p n)

lemma tendsto_pow_p : Tendsto (fun n : ℕ => (p : K)^n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_norm_lt_one (norm_p_lt_one p K)

variable {K}

omit p in
private lemma summable_bound {x : K} (h : ‖x‖ < 1) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) * ‖x‖^(n+1)) := by
  have := summable_pow_mul_geometric_of_norm_lt_one 1
    (show ‖‖x‖‖ < 1 from by simpa)
  simpa using (summable_nat_add_iff 1).mpr this

private lemma norm_term_le {c : K} (hc : ‖c‖ ≤ 1) (x : K) (n : ℕ) :
    ‖c * x ^ (n+1) / ((n : K) + 1)‖ ≤ ((n : ℝ) + 1) * ‖x‖^(n+1) := by
  rw [norm_div, norm_mul, norm_pow, div_eq_inv_mul]
  nth_rw 2 [← one_mul (‖x‖^(n+1))]
  gcongr
  simpa using inv_norm_natCast_le p K (n+1)

private lemma sum_series [CompleteSpace K] {x : K} (h : ‖x‖ < 1) :
    Summable (fun n : ℕ => (-1)^n * x^(n+1) / ((n : K) + 1)) :=
  (summable_bound h).of_norm_bounded fun n => norm_term_le p (by simp) x n

variable [CharZero K]

omit p in
private lemma choose_shift {m : ℕ} (hm : 0 < m) (k : ℕ) :
    (m.choose (k+1) : K) = m * ((m-1).choose k : K) / ((k : K) + 1) := by
  cases m with
  | zero => cases hm
  | succ m =>
    rw [Nat.succ_sub_one]
    apply (eq_div_iff (show (k : K) + 1 ≠ 0 by exact_mod_cast k.succ_ne_zero)).mpr
    exact_mod_cast (Nat.add_one_mul_choose_eq m k).symm

private lemma choose_limit (k : ℕ) :
    Tendsto (fun n => ((p^n-1).choose k : K)) atTop (𝓝 ((-1)^k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_neg_one, ← zero_sub]
    have little := ((tendsto_pow_p p K).mul ih).div_const ((k : K)+1)
    rw [zero_mul, zero_div] at little
    refine (little.sub ih).congr fun n => ?_
    have hp' : 0 < p^n := pow_pos hp.out.pos n
    rw [← Nat.cast_pow, ← choose_shift hp', Nat.choose_succ_right _ _ hp', Nat.cast_add, add_sub_cancel_left]

omit p in
private lemma tsum_choose {m : ℕ} (hm : 0 < m) (x : K) :
    (∑' k : ℕ, ((m-1).choose k : K) * x^(k+1) / ((k : K) + 1)) =
    ((1+x)^m - 1) / m := by
  rw [tsum_eq_sum (s := Finset.range m)]
  · rw [add_comm 1 x, add_pow, Finset.sum_range_succ']
    simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one]
    rw [add_sub_cancel_right, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [choose_shift hm]
    have : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    field_simp
  · intro k hk
    rw [Finset.mem_range] at hk
    simp [Nat.choose_eq_zero_of_lt (show m-1 < k by omega)]

variable [CompleteSpace K] [IsUltrametricDist K]

private lemma limit_series {x : K} (h : ‖x‖ < 1) :
    Tendsto (fun n : ℕ => ((1+x) ^ (p^n) - 1) / (p : K)^n) atTop
      (𝓝 (∑' k : ℕ, (-1)^k * x^(k+1) / ((k : K)+1))) := by
  refine (tendsto_tsum_of_dominated_convergence (summable_bound h)
    (fun k => ((choose_limit p k).mul_const (x^(k+1))).div_const ((k : K)+1))
    (Eventually.of_forall fun n k =>
      norm_term_le p (IsUltrametricDist.norm_natCast_le_one _ _) x k)).congr ?_
  intro n
  rw [tsum_choose (pow_pos hp.out.pos n), Nat.cast_pow]
/-- The logarithm series, used for arguments close to 1. -/
def localLog {L : Type*} [NormedField L] (x : L) : L :=
  ∑' k : ℕ, (-1)^k * (x-1)^(k+1) / ((k : L)+1)

omit [CharZero K] [IsUltrametricDist K] in
lemma hasSum_localLog {x : K} (h : ‖x‖ < 1) :
    HasSum (fun k : ℕ => (-1)^k * x^(k+1) / ((k : K)+1)) (localLog (1+x)) := by
  rw [localLog, add_sub_cancel_left]
  exact (sum_series p h).hasSum

lemma tendsto_localLog {x : K} (h : ‖x-1‖ < 1) :
    Tendsto (fun n : ℕ => (x ^ (p^n) - 1) / (p : K)^n) atTop (𝓝 (localLog x)) := by
  simpa only [localLog, add_sub_cancel] using limit_series p h

section
omit p [CharZero K] [CompleteSpace K]
open IsUltrametricDist

lemma norm_eq_of_sub_lt {x y : K} (h : ‖x-y‖ < ‖y‖) : ‖x‖ = ‖y‖ := by
  simpa only [sub_add_cancel, max_eq_right h.le] using norm_add_eq_max_of_norm_ne_norm h.ne

lemma close_norm {x : K} (hx : ‖x-1‖ < 1) : ‖x‖ = 1 := by
  simpa using norm_eq_of_sub_lt (x := x) (y := 1) (by simpa using hx)

lemma close_ne {x : K} (hx : ‖x-1‖ < 1) : x ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [close_norm hx]; exact one_ne_zero)

lemma close_mul {r : ℝ} (hr : r ≤ 1) {x y : K} (hx : ‖x-1‖ < r) (hy : ‖y-1‖ < r) :
    ‖x*y-1‖ < r := by
  rw [show x*y-1 = (x-1)*y + (y-1) by ring]
  refine (norm_add_le_max ..).trans_lt (max_lt ?_ hy)
  rwa [norm_mul, close_norm (hy.trans_le hr), mul_one]

lemma close_inv {r : ℝ} (hr : r ≤ 1) {x : K} (hx : ‖x-1‖ < r) : ‖x⁻¹-1‖ < r := by
  have hne := close_ne (hx.trans_le hr)
  rwa [show x⁻¹-1 = -(x-1)/x by field_simp; ring, norm_div, norm_neg, close_norm (hx.trans_le hr),
    div_one]
end

lemma tendsto_pow_pow {x : K} (hx : ‖x-1‖ < 1) :
    Tendsto (fun n : ℕ => x ^ (p^n)) atTop (𝓝 1) := by
  have h := ((tendsto_localLog p hx).mul (tendsto_pow_p p K)).add_const 1
  rw [mul_zero, zero_add] at h
  refine h.congr fun n => ?_
  rw [div_mul_cancel₀ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)), sub_add_cancel]

lemma localLog_mul {x y : K} (hx : ‖x-1‖ < 1) (hy : ‖y-1‖ < 1) :
    localLog (x*y) = localLog x + localLog y := by
  have h := ((tendsto_localLog p hx).mul (tendsto_pow_pow p hy)).add (tendsto_localLog p hy)
  rw [mul_one] at h
  refine tendsto_nhds_unique (tendsto_localLog p (close_mul le_rfl hx hy)) (h.congr fun n => ?_)
  rw [mul_pow]
  ring

end LogTheory
end PadicComplex
end
end

-- PadicLogarithms.Log.Approximation
section
/-!
# Approaching one by balanced powers

Any nonzero Cp element has a positive power that, rebalanced by a
power of p, lies as close as desired to one. By density and the
ultra inequality, it suffices to treat elements of finite extensions,
where the claim follows from compactness of the shell of norms from
one to p.
-/

namespace PadicComplex
namespace LogTheory

/-- Approximation by balanced powers. -/
def Approximation (p : ℕ) (K : Type*) [NormedField K] : Prop :=
  ∀ (r : ℝ), 0 < r → ∀ (x : K), x ≠ 0 →
    ∃ n : ℕ, 0 < n ∧ ∃ z : ℤ, ‖x ^ n * (p : K) ^ z - 1‖ < r

variable (p : ℕ) [hp : Fact p.Prime] {K : Type*} [NormedField K]

section Compact
variable [NormedAlgebra ℚ_[p] K]

private lemma shell (x : K) (hx : x ≠ 0) :
    ∃ z : ℤ, ‖x * (p : K) ^ z‖ ∈ Set.Icc 1 (p : ℝ) := by
  have h : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  obtain ⟨z, lo, hi⟩ := exists_mem_Ico_zpow (norm_pos_iff.mpr hx) h
  refine ⟨z, ?_⟩
  rw [norm_mul, norm_zpow, norm_p, inv_zpow, ← div_eq_mul_inv]
  have : 0 < (p : ℝ) := zero_lt_one.trans h
  have hz : 0 < (p : ℝ)^z := by positivity
  rw [zpow_add₀ this.ne', zpow_one, mul_comm] at hi
  exact ⟨(one_le_div hz).mpr lo, (div_le_iff₀ hz).mpr hi.le⟩

lemma approximation_of_proper [ProperSpace K] : Approximation p K := by
  intro r hr x hx
  choose z hz using fun n : ℕ => shell p (x^n) (pow_ne_zero _ hx)
  let u (n : ℕ) := x ^ n * (p : K) ^ z n
  obtain ⟨a, -, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : K) (p : ℝ)).tendsto_subseq
    (x := u) (fun n => by rw [Metric.mem_closedBall, dist_zero_right]; exact (hz n).2)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.mp hlim.cauchySeq r hr
  have hlt := hφ (Nat.lt_succ_self N)
  refine ⟨_, Nat.sub_pos_of_lt hlt, z (φ (N+1)) - z (φ N), ?_⟩
  have lo : 1 ≤ ‖u (φ N)‖ := (hz _).1
  have hne := norm_pos_iff.mp (zero_lt_one.trans_le lo)
  have hpne : (p : K) ≠ 0 := by
    apply norm_pos_iff.mp
    rw [norm_p]
    have := hp.out.pos
    positivity
  rw [pow_sub₀ x hx hlt.le, ← div_eq_mul_inv, zpow_sub₀ hpne, div_mul_div_comm]
  change ‖u _ / u _ - 1‖ < r
  rw [div_sub_one hne, norm_div, ← dist_eq_norm]
  exact (div_le_self dist_nonneg lo).trans_lt (hN (N+1) (Nat.le_succ _))
end Compact

lemma close_pow [IsUltrametricDist K] {r : ℝ} (hr : r ≤ 1)
    {x : K} (hx : ‖x-1‖ < r) (n : ℕ) : ‖x^n-1‖ < r := by
  induction n with
  | zero => simpa using (norm_nonneg _).trans_lt hx
  | succ n ih => rw [pow_succ]; exact close_mul hr ih hx

open IntermediateField in
lemma approximation_of_algebraic [NormedAlgebra ℚ_[p] K] [Algebra.IsAlgebraic ℚ_[p] K] :
    Approximation p K := by
  intro r hr x hx
  let L := ℚ_[p]⟮x⟯
  let y : L := AdjoinSimple.gen ℚ_[p] x
  have : FiniteDimensional ℚ_[p] L :=
    adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  have := FiniteDimensional.proper ℚ_[p] L
  have hy : y ≠ 0 := fun h => hx (congrArg L.val h)
  obtain ⟨n, hn, z, hz⟩ := approximation_of_proper p r hr y hy
  refine ⟨n, hn, z, ?_⟩
  change ‖L.val _‖ < r at hz
  rw [map_sub, map_mul, map_pow, map_zpow₀, map_natCast, map_one] at hz
  exact hz

lemma approximation_padics : Approximation p ℚ_[p] :=
  approximation_of_proper p

lemma approximation_cp : Approximation p ℂ_[p] := by
  intro r hr x hx
  let ε := min r 1
  have hpos : 0 < ε := lt_min hr zero_lt_one
  have hle : ε ≤ 1 := min_le_right _ _
  have hx' := norm_pos_iff.mpr hx
  let f := algebraMap (PadicAlgCl p) ℂ_[p]
  have hd : DenseRange f := UniformSpace.Completion.denseRange_coe
  obtain ⟨y, hy⟩ := hd.exists_dist_lt x (mul_pos hpos hx')
  have h1 : ‖f y / x - 1‖ < ε := by
    rwa [div_sub_one hx, norm_div, div_lt_iff₀ hx', ← dist_eq_norm, dist_comm]
  have hfy : f y ≠ 0 := (div_ne_zero_iff.mp (close_ne (h1.trans_le hle))).1
  obtain ⟨n, hn, z, hz⟩ := approximation_of_algebraic p ε hpos y
    (fun h => hfy (by rw [h, map_zero]))
  have h2 : ‖f y ^ n * (p : ℂ_[p]) ^ z - 1‖ < ε := by
    have : ‖f (y ^ n * (p : PadicAlgCl p) ^ z - 1)‖ < ε := by
      change ‖((_ : PadicAlgCl p) : ℂ_[p])‖ < ε
      rwa [norm_extends]
    rwa [map_sub, map_mul, map_pow, map_zpow₀, map_natCast, map_one] at this
  have h := close_mul hle (close_pow hle (close_inv hle h1) n) h2
  rw [inv_div, ← mul_assoc, ← mul_pow, div_mul_cancel₀ _ hfy] at h
  exact ⟨n, hn, z, h.trans_le (min_le_left ..)⟩

end LogTheory

/-- After a positive power and multiplication by an integral power of p,
a nonzero Cp element is as close to 1 as desired. -/
lemma exists_power_close {p : ℕ} [Fact p.Prime]
    {x : ℂ_[p]} (hx : x ≠ 0) {r : ℝ} (hr : 0 < r) :
    ∃ n : ℕ, 0 < n ∧ ∃ z : ℤ, ‖x ^ n * (p : ℂ_[p]) ^ z - 1‖ < r :=
  LogTheory.approximation_cp p r hr x hx

end PadicComplex
end

-- PadicLogarithms.Log.Basic
section
/-!
# Existence and uniqueness of the logarithm

The local logarithm extends by Baer's criterion; uniqueness in Cp
uses approximation by balanced powers.
-/

noncomputable section
namespace PadicComplex
open LogTheory

variable {K : Type*} [NormedField K]

section Extension
variable [IsUltrametricDist K]

private def small (K : Type*) [NormedField K] [IsUltrametricDist K] : Subgroup Kˣ where
  carrier := {x | ‖(x : K) - 1‖ < 1}
  mul_mem' := close_mul le_rfl
  inv_mem' {x} hx := by
    show ‖((x⁻¹ : Kˣ) : K) - 1‖ < 1
    rw [Units.val_inv_eq_inv_val]
    exact close_inv le_rfl hx
  one_mem' := by show ‖(1 : K) - 1‖ < 1; simp

private theorem injective_small (t : Kˣ) (ht : ‖(t : K)‖ < 1) :
    Function.Injective
      ((QuotientGroup.mk' (Subgroup.zpowers t)).comp (small K).subtype) := by
  rw [injective_iff_map_eq_one]
  intro x hx
  obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp
    ((QuotientGroup.eq_one_iff (N := Subgroup.zpowers t) x.val).mp hx)
  have heq : ‖(x.val : K)‖ = 1 := close_norm x.property
  rw [← hz, Units.val_zpow_eq_zpow_val, norm_zpow] at heq
  have : z = 0 := by
    apply (zpow_right_strictAnti₀ (norm_pos_iff.mpr t.ne_zero) ht).injective
    exact heq.trans (zpow_zero _).symm
  apply Subtype.ext
  rw [← hz, this, zpow_zero]
  rfl


/-- Existence in a complete extension. -/
theorem exists_log (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    [CharZero K] [CompleteSpace K] : ∃ f : K → K, IsLog p f := by
  classical
  have hpne : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  let t := Units.mk0 (p : K) hpne
  let q := QuotientGroup.mk' (Subgroup.zpowers t)
  let g : Additive (small K) →+ K := AddMonoidHom.mk'
    (fun x => localLog (x.toMul.val : K))
    (fun x y => localLog_mul p x.toMul.property y.toMul.property)
  obtain ⟨h, hh⟩ := (Module.Baer.of_divisible K).extension_property_addMonoidHom
    (M := Additive (small K)) (N := Additive (Kˣ ⧸ Subgroup.zpowers t))
    (MonoidHom.toAdditive (q.comp (small K).subtype))
    (by exact injective_small t (norm_p_lt_one p K)) g
  refine ⟨(fun x => if hx : x ≠ 0 then h (.ofMul (q (Units.mk0 x hx))) else 0), ?_⟩
  constructor
  · simp
  · intro x y hx hy
    rw [dite_eq_left hx, dite_eq_left hy, dite_eq_left (mul_ne_zero hx hy), Units.mk0_mul, map_mul,
      ← map_add]
    rfl
  · have : q t = 1 := (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_zpowers _)
    rw [dite_eq_left hpne, this]
    exact h.map_zero
  · intro x hx
    have h' : ‖1+x-1‖ < 1 := by simpa
    rw [dite_eq_left (close_ne h')]
    have he := DFunLike.congr_fun hh (.ofMul ⟨Units.mk0 _ (close_ne h'), h'⟩)
    change h (.ofMul (q (Units.mk0 _ (close_ne h')))) = localLog (1+x) at he
    rw [he]
    exact hasSum_localLog p hx

end Extension

namespace IsLog

variable {p : ℕ} {f : K → K} (hf : IsLog p f)
include hf

lemma one : f 1 = 0 := by
  simpa using (hf.mul (one_ne_zero : (1 : K) ≠ 0) one_ne_zero)

lemma pow (x : K) (n : ℕ) : f (x^n) = n * f x := by
  induction n with
  | zero => simp [hf.one]
  | succ n ih =>
    by_cases hx : x = 0
    · simp [hx, hf.at_zero]
    rw [pow_succ, hf.mul (pow_ne_zero _ hx) hx, ih, Nat.cast_succ, add_mul, one_mul]

lemma inv (x : K) : f x⁻¹ = -f x := by
  by_cases hx : x = 0
  · simp [hx, hf.at_zero]
  rw [eq_neg_iff_add_eq_zero, ← hf.mul (inv_ne_zero hx) hx, inv_mul_cancel₀ hx, hf.one]

lemma zpow (x : K) (z : ℤ) : f (x^z) = z * f x := by
  cases z using Int.rec with
  | ofNat n => simp [hf.pow]
  | negSucc n => simp [hf.inv, hf.pow]; ring

variable [hp : Fact p.Prime] [CharZero K]

lemma balanced {x : K} (hx : x ≠ 0) (n : ℕ) (z : ℤ) :
    f (x ^ n * (p : K) ^ z) = n * f x := by
  have hpne : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  rw [hf.mul (pow_ne_zero _ hx) (zpow_ne_zero _ hpne), hf.pow, hf.zpow, hf.at_p, mul_zero, add_zero]

/-- Functoriality and uniqueness when the source has approximation. -/
lemma map {L : Type*} [NormedField L] [CharZero L] {g : L → L}
    (hg : IsLog p g) (hap : Approximation p K) (i : K →+* L) (hi : Isometry i) (x : K) :
    i (f x) = g (i x) := by
  have small {y : K} (hy : ‖y-1‖ < 1) : i (f y) = g (i y) := by
    have h := (hf.series hy).map i hi.continuous
    rw [add_sub_cancel] at h
    simp only [Function.comp_def, map_div₀, map_add, map_mul, map_pow, map_natCast, map_neg,
      map_one] at h
    refine h.unique ?_
    have hy' : ‖i (y-1)‖ < 1 := by rwa [hi.norm_map_of_map_zero (map_zero i)]
    have := hg.series hy'
    rwa [show 1 + i (y-1) = i y by rw [map_sub, map_one, add_sub_cancel]] at this
  by_cases hx : x = 0
  · rw [hx, hf.at_zero, map_zero, hg.at_zero]
  obtain ⟨n, hn, z, hz⟩ := hap 1 zero_lt_one x hx
  have h := small hz
  rw [hf.balanced hx, map_mul, map_mul, map_pow, map_zpow₀, map_natCast, map_natCast,
    hg.balanced ((map_ne_zero i).mpr hx)] at h
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn.ne') h

lemma unique (hap : Approximation p K) {g} (hg : IsLog p g) : f = g :=
  funext (hf.map hg hap (.id K) isometry_id)

end IsLog

variable {p : ℕ} [Fact p.Prime]

variable (p) in
lemma isLog : IsLog p (log : ℂ_[p] → ℂ_[p]) :=
  Classical.epsilon_spec (PadicComplex.exists_log p)

lemma log_zero : log (0 : ℂ_[p]) = 0 := (isLog p).at_zero

lemma log_one : log (1 : ℂ_[p]) = 0 := (isLog p).one

lemma log_p : log (p : ℂ_[p]) = 0 := (isLog p).at_p

lemma log_mul {x y : ℂ_[p]} (hx : x ≠ 0) (hy : y ≠ 0) : log (x*y) = log x + log y :=
  (isLog p).mul hx hy

lemma log_inv (x : ℂ_[p]) : log x⁻¹ = -log x := (isLog p).inv x

lemma log_pow (x : ℂ_[p]) (n : ℕ) : log (x^n) = n * log x := (isLog p).pow x n

lemma log_zpow (x : ℂ_[p]) (z : ℤ) : log (x^z) = z * log x := (isLog p).zpow x z

lemma hasSum_log {x : ℂ_[p]} (h : ‖x‖ < 1) :
    HasSum (fun n : ℕ => (-1)^n * x^(n+1)/((n : ℂ_[p])+1)) (log (1+x)) :=
  (isLog p).series h
end PadicComplex

namespace Padic
open PadicComplex (IsLog)

variable {p : ℕ} [Fact p.Prime]

variable (p) in
lemma isLog : IsLog p (log : ℚ_[p] → ℚ_[p]) :=
  Classical.epsilon_spec (PadicComplex.exists_log p)

lemma log_zero : log (0 : ℚ_[p]) = 0 := (isLog p).at_zero

lemma log_one : log (1 : ℚ_[p]) = 0 := (isLog p).one

lemma log_p : log (p : ℚ_[p]) = 0 := (isLog p).at_p

lemma log_mul {x y : ℚ_[p]} (hx : x ≠ 0) (hy : y ≠ 0) : log (x*y) = log x + log y :=
  (isLog p).mul hx hy

lemma log_inv (x : ℚ_[p]) : log x⁻¹ = -log x := (isLog p).inv x

lemma log_pow (x : ℚ_[p]) (n : ℕ) : log (x^n) = n * log x := (isLog p).pow x n

lemma log_zpow (x : ℚ_[p]) (z : ℤ) : log (x^z) = z * log x := (isLog p).zpow x z

lemma hasSum_log {x : ℚ_[p]} (h : ‖x‖ < 1) :
    HasSum (fun n : ℕ => (-1)^n * x^(n+1)/((n : ℚ_[p])+1)) (log (1+x)) :=
  (isLog p).series h
end Padic

open PadicComplex PadicComplex.LogTheory

/-- Compatibility of the Qp and Cp logarithms. -/
lemma PadicComplex.log_algebraMap {p : ℕ} [Fact p.Prime] (x : ℚ_[p]) :
    log (algebraMap ℚ_[p] ℂ_[p] x) = algebraMap ℚ_[p] ℂ_[p] (Padic.log x) := by
  symm
  refine (Padic.isLog p).map (isLog p) (approximation_padics p) _ ?_ x
  refine Isometry.of_dist_eq fun _ _ => ?_
  rw [dist_eq_norm, ← map_sub, norm_algebraMap', dist_eq_norm]

namespace OAI.NumberTheory.Transcendence.PadicLogarithms

theorem logCorrect : LogCorrect := by
  intro p _
  constructor
  · exact fun f => ⟨fun h => h.unique (approximation_cp p) (isLog p), by rintro rfl; exact isLog p⟩
  · exact fun f => ⟨fun h => h.unique (approximation_padics p) (Padic.isLog p),
      by rintro rfl; exact Padic.isLog p⟩

end OAI.NumberTheory.Transcendence.PadicLogarithms
end
end

theorem PadicComplex.log_eq_b14 {p : ℕ} [Fact p.Prime] :
    PadicComplex.log = Classical.epsilon (fun f : ℂ_[p] → ℂ_[p] =>
      f 0 = 0 ∧ (∀ {x y : ℂ_[p]}, x ≠ 0 → y ≠ 0 → f (x*y) = f x + f y) ∧ f p = 0 ∧
      ∀ {x : ℂ_[p]}, ‖x‖ < 1 → HasSum (fun n : ℕ => (-1)^n * x^(n+1) / ((n : ℂ_[p])+1)) (f (1+x))) := by
  unfold PadicComplex.log
  congr 1
  funext f
  apply propext
  exact ⟨fun h => ⟨h.at_zero, @h.mul, h.at_p, @h.series⟩,
    fun h => ⟨h.1, @h.2.1, h.2.2.1, @h.2.2.2⟩⟩
