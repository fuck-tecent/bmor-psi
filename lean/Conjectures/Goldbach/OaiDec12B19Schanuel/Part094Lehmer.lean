import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part035Reindex
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part044SpanMap
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part053CoeffsSubring
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part060Orbit
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part061Horizontal
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part078Fixed
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.FieldTheory.Relrank
import Mathlib.NumberTheory.Bertrand
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.Localization.NumDen
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Topology.Algebra.MvPolynomial
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part032Specialization
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part076Bounds
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part088Index

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Schanuel.Orbit.Estimates
section

/-!
# Effective Kummer and cyclotomic orbits

The affine argument in the appendix of *Schanuel's conjecture and the field
differentials of periods* (`sec:Affine`) uses orbits on approximating sheets.
This interface supplies elementary estimates specialized to Kummer systems,
in place of invoking the general orbit theorem (`thm:Norbit`). It builds
on Kummer theory already used in `OAI.NumberTheory.Transcendence.PadicLogarithms.Kummer` (for number fields,
without estimates).

* Input: independent coordinates `A`, sheet field `F` finite over `ℚ(A)`, Kummer
  parameters `y` of low complexity.
* Output: a multiplicatively independent subtuple indexed by `J`,
  a small symbolic description of every other Kummer parameter in terms of the
  basis ones, and uniform Kummer+cyclotomic openness at powers of two for
  the basis parameters.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Orbit

/-- Conclusion for the given field, tuple and proposed basis. -/
structure Chart {I : Type}
    (F : IntermediateField ℚ ℂ) (y : I → ℂ) (J : Finset I) (R : ℕ) : Prop where
  /-- Multiplicative independence on the basis. -/
  independent : ∀ e : J → ℤ, ∏ j : J, y j ^ e j = 1 → e = 0
  /-- Every parameter belongs to the division hull, with small exponents. -/
  express : ∀ i, ∃ d : ℕ, 0 < d ∧ d ≤ R ∧
    ∃ e : J → ℤ, (∀ j, (e j).natAbs ≤ R) ∧ y i ^ d = ∏ j : J, y j ^ e j
  /-- Galois over `F` realizes all shifts and scalings trivial modulo a small
  power of two. -/
  galois : ∃ b : ℕ, 2 ^ b ≤ R ∧ ∀ n : ℕ, ∀ z : J → ℂ,
    (∀ j, z j ^ (2 ^ n : ℕ) = y j) →
    ∀ c : ℕ, c ≡ 1 [MOD 2 ^ b] → ∀ ζ : J → ℂ, (∀ j, ζ j ^ (2 ^ n : ℕ) = 1) →
    ∃ σ : Gal(ℂ/F), (∀ ξ : ℂ, ξ ^ (2 ^ n : ℕ) = 1 → σ ξ = ξ ^ c) ∧
      ∀ j, σ (z j) = z j * ζ j ^ (2 ^ b : ℕ)

/-- Estimates polynomial in the complexity bound. -/
class Estimates : Prop where
  exists_chart (m : ℕ) (I : Type) [Fintype I] :
    ∃ C : ℕ, ∀ (H : ℕ) (A : Fin m → ℂ) (F : IntermediateField ℚ ℂ)
      (y : I → ℂ),
    2 ≤ H →
    AlgebraicIndependent ℚ A →
    IntermediateField.adjoin ℚ (Set.range A) ≤ F →
    (IntermediateField.adjoin ℚ (Set.range A)).relrank F ≤ H →
    (∀ i, y i ∈ F) → (∀ i, y i ≠ 0) → (∀ i, PolynomialGap.SizedRoot A H (y i)) →
    ∃ J, Chart F y J (H ^ C)

end OAI.NumberTheory.Transcendence.Schanuel.Orbit

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Orbit.Separation
section

/-!
# Shortening relations and bounding radical denominators

For low-complexity parameters in a field of low degree over a rational function
field, no nontorsion member can be expressed in very small fractional powers:
see `Separation`. Here we give two consequences by simultaneous approximation
of the vector of exponents.

* Short relations, hence an effective basis theorem for the Kummer parameters.
* Small denominator for a radical in the field, needed for Galois openness.
-/

section

namespace OAI.NumberTheory.Transcendence.Schanuel.Orbit

variable {I : Type} [Fintype I]

/-- Parameters in a field have good separation: if an element of the field is
(up to torsion) given by very small fractional powers, then it's torsion of small
order. -/
structure Separated (F : IntermediateField ℚ ℂ) (y : I → ℂ) (R : ℕ) : Prop where
  pos : 0 < R
  mem : ∀ i, y i ∈ F
  nz : ∀ i, y i ≠ 0
  tiny {x : ℂ} {n : ℕ} (hx : x ∈ F) (hn : 0 < n)
    (e : I → ℤ) (he : x ^ n = ∏ i, y i ^ e i) (hb : ∀ i, (e i).natAbs * R < n) :
    ∃ t : ℕ, 0 < t ∧ t ≤ R ∧ x ^ t = 1

/-- Separation estimate. -/
def Separation : Prop :=
  ∀ m s : ℕ, ∃ C : ℕ, ∀ (H : ℕ) (A : Fin m → ℂ) (F : IntermediateField ℚ ℂ),
    2 ≤ H →
    AlgebraicIndependent ℚ A →
    IntermediateField.adjoin ℚ (Set.range A) ≤ F →
    (IntermediateField.adjoin ℚ (Set.range A)).relrank F ≤ H →
    ∀ {I : Type} [Fintype I], Fintype.card I ≤ s →
    ∀ y : I → ℂ, (∀ i, y i ∈ F) → (∀ i, y i ≠ 0) →
      (∀ i, PolynomialGap.SizedRoot A H (y i)) → Separated F y (H ^ C)

/-- Multiplicative independence in product symbol. -/
def Free (y : I → ℂ) : Prop :=
  ∀ e : I → ℤ, ∏ i, y i ^ e i = 1 → e = 0

/-- Round after multiplying by an integer multiplier at most `R ^ #I`. -/
private theorem round_vec {n R : ℕ} (hn : 0 < n) (hR : 0 < R) (e : I → ℤ) :
    ∃ t : ℕ, 0 < t ∧ t ≤ R ^ Fintype.card I ∧ ∃ b : I → ℤ,
      ∀ i, (e i * t - b i * n).natAbs * R < n := by
  classical
  have : NeZero R := ⟨hR.ne'⟩
  let T := Fin (R ^ Fintype.card I + 1)
  let u (a : T) (i : I) : ℤ := e i * a.val * R
  let f (a : T) (i : I) : ZMod R := ↑(u a i / n)
  obtain ⟨a, a', ha, hf⟩ : ∃ a a' : T, a.val < a'.val ∧ f a = f a' := by
    obtain ⟨a, a', h, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp [T])
    rcases lt_or_gt_of_ne h with h | h
    · exact ⟨a, a', h, hf⟩
    · exact ⟨a', a, h, hf.symm⟩
  choose b hb using fun i => Int.modEq_iff_dvd.mp
    ((ZMod.intCast_eq_intCast_iff ..).mp (congrFun hf i))
  refine ⟨a'.val - a.val, Nat.sub_pos_of_lt ha, (Nat.sub_le ..).trans
    (Nat.le_of_lt_succ a'.isLt), b, fun i => ?_⟩
  rw [Nat.cast_sub ha.le]
  have eq : (e i * (a'.val - (a.val : ℤ)) - b i * n) * R =
      u a' i % n - u a i % n := by
    rw [Int.emod_def, Int.emod_def]
    unfold u at *
    linear_combination n * hb i
  suffices (u a' i % n - u a i % n).natAbs < n by
    rwa [← eq, Int.natAbs_mul, Int.natAbs_natCast] at this
  have nn : 0 < (n : ℤ) := by positivity
  have h1 (x : ℤ) := Int.emod_nonneg x nn.ne'
  have h2 (x : ℤ) := Int.emod_lt_of_pos x nn
  have := h1 (u a i)
  have := h1 (u a' i)
  have := h2 (u a i)
  have := h2 (u a' i)
  omega

variable {F : IntermediateField ℚ ℂ} {y : I → ℂ} {R : ℕ}

/-- Reduce relation data over denominator `n` to data over a controlled
denominator. -/
private theorem shorten (h : Separated F y R) {x : ℂ} (hx : x ∈ F)
    {n : ℕ} (hn : 0 < n) (e : I → ℤ) (he : x ^ n = ∏ i, y i ^ e i) :
    ∃ t : ℕ, 0 < t ∧ t ≤ R ^ (Fintype.card I + 1) ∧
      ∃ b : I → ℤ, x ^ t = ∏ i, y i ^ b i ∧
        ∀ i, (e i * t - b i * n).natAbs < n := by
  obtain ⟨t, ht, ht', b, hb⟩ := round_vec hn h.pos e
  let z := ∏ i, y i ^ b i
  have nz : z ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (h.nz i)
  have hz : z ∈ F := prod_mem fun i _ => zpow_mem (h.mem i) _
  have eq : (x ^ t / z) ^ n = ∏ i, y i ^ (e i * t - b i * n) := by
    rw [div_pow, pow_right_comm, he]
    simp only [zpow_sub₀ (h.nz _), zpow_mul, zpow_natCast, Finset.prod_div_distrib,
      Finset.prod_pow, z]
  obtain ⟨r, hr, hr', eq'⟩ := h.tiny (F.div_mem (F.pow_mem hx t) hz) hn _ eq hb
  rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ nz)] at eq'
  refine ⟨t * r, by positivity, by rw [pow_succ]; exact Nat.mul_le_mul ht' hr',
    fun i => b i * r, ?_, fun i => ?_⟩
  · simpa only [pow_mul, zpow_mul, zpow_natCast, Finset.prod_pow] using eq'
  · rw [Nat.cast_mul, ← mul_assoc, mul_right_comm (b i), ← sub_mul,
      Int.natAbs_mul, Int.natAbs_natCast]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hr') (hb i)

/-- Denominator bound for extracting from a multiplicatively independent tuple. -/
theorem Separated.denominator (h : Separated F y R) (hf : Free y)
    {x : ℂ} (hx : x ∈ F) {n : ℕ} (hn : 0 < n) (e : I → ℕ)
    (he : x ^ n = ∏ i, y i ^ e i) :
    ∃ t : ℕ, 0 < t ∧ t ≤ R ^ (Fintype.card I + 1) ∧ ∀ i, n ∣ e i * t := by
  obtain ⟨t, ht, ht', b, hb, -⟩ := shorten h hx hn (fun i => ↑(e i)) (by simpa using he)
  refine ⟨t, ht, ht', fun i => ?_⟩
  have eq : (fun i => ↑(e i) * (t : ℤ) - b i * n) = 0 := by
    apply hf
    simp only [zpow_sub₀ (h.nz _), zpow_mul, zpow_natCast, Finset.prod_div_distrib,
      Finset.prod_pow]
    have nz : ∏ i, y i ^ b i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ =>
      zpow_ne_zero _ (h.nz i)
    rw [← he, pow_right_comm, hb, div_self (pow_ne_zero _ nz)]
  have := sub_eq_zero.mp (congrFun eq i)
  rw [← Int.natCast_dvd_natCast, Nat.cast_mul, this]
  exact dvd_mul_left ..

/-- If there is a nontrivial relation there is a short one. -/
theorem Separated.short_relation (h : Separated F y R) (hf : ¬ Free y) :
    ∃ e : I → ℤ, ∏ i, y i ^ e i = 1 ∧ e ≠ 0 ∧
      ∀ i, (e i).natAbs ≤ R ^ (Fintype.card I + 1) := by
  unfold Free at hf
  push Not at hf
  obtain ⟨e, he, he'⟩ := hf
  obtain ⟨j, hj⟩ : ∃ i, e i ≠ 0 := not_forall.mp (fun h => he' (funext h))
  obtain ⟨i, -, hi⟩ := Finset.univ.exists_max_image (fun i => (e i).natAbs)
    ⟨j, Finset.mem_univ _⟩
  let n := (e i).natAbs
  have hn : 0 < n := (Int.natAbs_pos.mpr hj).trans_le (hi j (Finset.mem_univ _))
  obtain ⟨t, ht, ht', b, hb, hb'⟩ := shorten h (one_mem F) hn e (by rw [he, one_pow])
  refine ⟨b, by rw [← hb, one_pow], ?_, fun k => le_trans ?_ ht'⟩
  · rintro rfl
    have := hb' i
    rw [Pi.zero_apply, zero_mul, sub_zero, Int.natAbs_mul, Int.natAbs_natCast] at this
    exact this.not_ge (Nat.le_mul_of_pos_right _ ht)
  · apply Nat.le_of_lt_succ
    apply lt_of_mul_lt_mul_right (a := n) _ hn.le
    have h := Int.natAbs_sub_le (e k * t) (e k * t - b k * n)
    rw [sub_sub_cancel, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast,
      Int.natAbs_natCast] at h
    refine lt_of_le_of_lt h ?_
    rw [Nat.succ_mul, mul_comm t]
    exact add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ (hi k (Finset.mem_univ _))) (hb' k)

/-- A multiplicatively independent subtuple whose division hull
contains all parameters, with bounded coefficients. -/
theorem exists_basis (h : ∀ J : Finset I, Separated F (fun i : J => y i) R) :
    ∃ J : Finset I, Free (fun i : J => y i) ∧
      ∀ i, ∃ d : ℕ, 0 < d ∧ d ≤ R ^ (Fintype.card I + 1) ∧
        ∃ e : J → ℤ, (∀ j, (e j).natAbs ≤ R ^ (Fintype.card I + 1)) ∧
          y i ^ d = ∏ j : J, y j ^ e j := by
  classical
  let B := Finset.univ.filter fun J : Finset I => Free (fun i : J => y i)
  have hb (J : Finset I) : J ∈ B ↔ Free (fun i : J => y i) := by simp [B]
  have h0 : ∅ ∈ B := (hb _).mpr fun _ _ => Subsingleton.elim _ _
  obtain ⟨J, hJ, hm⟩ := B.exists_max_image Finset.card ⟨_, h0⟩
  have hf := (hb _).mp hJ
  refine ⟨J, hf, fun i => ?_⟩
  by_cases hi : i ∈ J
  · have h1 : 1 ≤ R ^ (Fintype.card I + 1) := Nat.one_le_pow _ _ (h J).pos
    refine ⟨1, Nat.one_pos, h1, fun j => if j = ⟨i, hi⟩ then 1 else 0, fun j => ?_, ?_⟩
    · beta_reduce
      split
      · exact h1
      · exact Nat.zero_le _
    · simp [apply_ite]
  · let K := insert i J
    have hk : ¬ Free (fun j : K => y j) := fun h' =>
      have hlt : J.card < K.card := by simp [K, hi]
      hlt.not_ge (hm K ((hb _).mpr h'))
    obtain ⟨e, he, he0, he'⟩ := (h K).short_relation hk
    have he'' (j : K) : (e j).natAbs ≤ R ^ (Fintype.card I + 1) :=
      (he' j).trans (Nat.pow_le_pow_right (h K).pos
        (Nat.succ_le_succ (Fintype.card_subtype_le _)))
    let a : K := ⟨i, Finset.mem_insert_self ..⟩
    let f (j : J) : K := ⟨j, Finset.mem_insert_of_mem j.property⟩
    have ha : a ∉ J.attach.image f := by
      intro ha
      obtain ⟨j, -, hj⟩ := Finset.mem_image.mp ha
      have : j.val = i := congrArg Subtype.val hj
      exact hi (this ▸ j.property)
    have hf' : Function.Injective f :=
      fun _ _ hj => Subtype.ext (congrArg (fun j : K => j.val) hj)
    rw [Finset.univ_eq_attach, show K.attach = insert a (J.attach.image f)
      from J.attach_insert i, Finset.prod_insert ha, Finset.prod_image hf'.injOn,
      ← Finset.univ_eq_attach] at he
    change y i ^ e a * ∏ j : J, y j ^ e (f j) = 1 at he
    have nea : e a ≠ 0 := by
      intro h0
      rw [h0, zpow_zero, one_mul] at he
      apply he0
      funext j
      rcases Finset.mem_insert.mp j.property with h | h
      · rw [show j = a from Subtype.ext h]
        exact h0
      · exact congrFun (hf (fun j => e (f j)) he) ⟨j, h⟩
    refine ⟨(e a).natAbs, Int.natAbs_pos.mpr nea, he'' _, ?_⟩
    rcases nea.lt_or_gt with h | h
    · refine ⟨fun j => e (f j), fun j => he'' _, ?_⟩
      rw [← zpow_natCast, Int.natCast_natAbs, abs_of_neg h, zpow_neg]
      exact (eq_inv_of_mul_eq_one_right he).symm
    · refine ⟨fun j => -e (f j), ?_, ?_⟩
      · simpa only [Int.natAbs_neg] using fun j => he'' (f j)
      · rw [← zpow_natCast, Int.natCast_natAbs, abs_of_pos h]
        simp only [zpow_neg, Finset.prod_inv_distrib]
        exact eq_inv_of_mul_eq_one_left he

end OAI.NumberTheory.Transcendence.Schanuel.Orbit

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Orbit.LogPlane
section

/-!
# The affine plane

Here we stay at the sheet center. Take the basis obtained by the
arithmetic argument and write the remaining logarithms via linear
combinations. Include the period coordinate `τ` to account for
torsion and lift ambiguities. With a bounded common denominator
`p` we get integer linear expressions giving `p` times the log vector.

The resulting matrix `W` will encode a plane for `SheetOrbit`.
Here we obtain the `loop` property: for translations along the
columns, the finite-level exponential lifts transport to the
translated lifts by Galois.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Orbit

open Complex

variable {ι : Type}

/-- Presentation of a logarithmic plane, at one point.
Here the loop is phrased in the forward direction. -/
structure Plan (F : IntermediateField ℚ ℂ) (L : Option ι → ℂ) (J : Finset ι)
    (R : ℕ) where
  p : ℕ
  pos : 0 < p
  even : Even p
  bound : p ≤ R
  W : Matrix (Option ι) (Option (↥J)) ℤ
  height (i j) : (W i j).natAbs ≤ R
  pivot (j) : W (col J j) j = p
  offdiag {j j'} : j ≠ j' → W (col J j) j' = 0
  logs (i) : (p : ℂ) * L i = ∑ j, (W i j : ℂ) * L (col J j)
  shift (u : Option (↥J) → ℤ) (d : ℕ) :
    ∃ σ : Gal(ℂ/F), ∀ i, σ (exp (L i / 2 ^ d)) =
      exp ((L i + (tatePeriod) * (W.mulVec u i : ℂ)) / 2 ^ d)

theorem norm_int (n : ℤ) : ‖(n : ℂ)‖ = (n.natAbs : ℝ) := by simp

theorem tau_lb : 1 ≤ ‖(tatePeriod)‖ := by
  simp [tatePeriod, abs_of_pos Real.pi_pos]
  linarith [Real.two_le_pi]

variable {F : IntermediateField ℚ ℂ} {L : Option ι → ℂ} {J : Finset ι} {H : ℕ}

/-- Construct one row. -/
private theorem row [DecidableEq ι]
    (chart : Chart F (fun i => exp (L (some i))) J H) (period : L none = (tatePeriod))
    (hL : ∀ i, ‖L i‖ ≤ H) (hJ : J.card ≤ H) (hH : 2 ≤ H) (i : Option ι) :
    ∃ (d : ℕ) (v : (Option J) → ℤ), 0 < d ∧ d ≤ H ∧ (∀ j, (v j).natAbs ≤ H ^ 4) ∧
      (d : ℂ) * L i = ∑ j, (v j : ℂ) * L (col J j) ∧
      (∀ j, col J j = i → ∀ k, v k = if k = j then (d : ℤ) else 0) := by
  have h1 : 1 ≤ H := by omega
  have h4 : H ≤ H ^ 4 := Nat.le_self_pow (by decide) H
  by_cases hi : i ∈ Set.range (col J)
  · obtain ⟨j, rfl⟩ := hi
    refine ⟨1, fun k => if k = j then 1 else 0, Nat.one_pos, h1, fun k => ?_, ?_, ?_⟩
    · beta_reduce
      split
      · exact h1.trans h4
      · exact Nat.zero_le _
    · simp [-Fintype.sum_option, apply_ite]
    · intro k hk
      obtain rfl := Option.map_injective Subtype.val_injective hk
      exact fun _ => rfl
  rcases i with _ | i
  · exact (hi ⟨none, rfl⟩).elim
  obtain ⟨d, hd, hd', e, he, eq⟩ := chart.express i
  simp only [← exp_nat_mul, ← exp_int_mul, ← exp_sum] at eq
  obtain ⟨m, hm⟩ := exp_eq_exp_iff_exists_int.mp eq
  refine ⟨d, fun j => j.elim m e, hd, hd', ?_, ?_, fun j hj => (hi ⟨j, hj⟩).elim⟩
  · rintro (_ | j)
    · rw [← Nat.cast_le (α := ℝ), Nat.cast_pow, ← norm_int]
      apply le_trans (le_mul_of_one_le_right (norm_nonneg _) tau_lb)
      rw [← norm_mul]
      erw [← sub_eq_iff_eq_add'.mpr hm]
      refine (norm_sub_le ..).trans ?_
      calc
        _ ≤ H * (H : ℝ) + ∑ _ : ↥J, H * (H : ℝ) := by
          refine add_le_add ?_ (norm_sum_le_of_le _ fun j _ => ?_)
          · rw [norm_mul, norm_natCast]
            exact mul_le_mul (by exact_mod_cast hd') (hL _) (norm_nonneg _) (by positivity)
          · rw [norm_mul, norm_int]
            exact mul_le_mul (by exact_mod_cast he j) (hL _) (norm_nonneg _) (by positivity)
        _ ≤ _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
          rw [← one_add_mul, show 4 = 2 + 2 from rfl, pow_add, sq]
          gcongr
          exact_mod_cast (by nlinarith : 1 + J.card ≤ H * H)
    · exact (he j).trans h4
  · rw [Fintype.sum_option, show col J none = none from rfl, period, hm, add_comm]
    rfl

private theorem power_lift (z : ℂ) (v : ℤ) (n : ℕ) :
    exp ((z + (tatePeriod) * v) / 2 ^ n) ^ (2 ^ n : ℕ) = exp z := by
  rw [← exp_nat_mul, Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel₀ _ (pow_ne_zero _ (by norm_num)),
    exp_add, mul_comm (tatePeriod), exp_int_mul, exp_tatePeriod, one_zpow, mul_one]

private theorem positive_lift (u : ℤ) (n : ℕ) :
    ∃ (t : ℕ) (w : ℤ), u = t + 2 ^ n * w :=
  ⟨(u % (2 ^ n)).toNat, u / (2 ^ n), by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity)), Int.emod_def, sub_add_cancel]⟩

private def PivotShift (F : IntermediateField ℚ ℂ) (L : Option ι → ℂ) (J : Finset ι)
    (p : ℕ) : Prop :=
  ∀ (u : Option J → ℤ) (n : ℕ), ∃ σ : Gal(ℂ/F), ∀ j,
    σ (exp (L (col J j) / 2 ^ n)) =
      exp ((L (col J j) + p * (tatePeriod) * (u j : ℂ)) / 2 ^ n)

private theorem pivot_shift (chart : Chart F (fun i => exp (L (some i))) J H) (period : L none = (tatePeriod)) :
    ∃ h : ℕ, 0 < h ∧ h ≤ H ∧ ∀ p, h ∣ p → PivotShift F L J p := by
  obtain ⟨b, hb, gal⟩ := chart.galois
  refine ⟨_, by positivity, hb, ?_⟩
  rintro _ ⟨q, rfl⟩ u n
  obtain ⟨t, w, he⟩ := positive_lift (u none) n
  have pow (z : ℂ) : exp (z / 2 ^ n) ^ (2 ^ n : ℕ) = exp z := by
    simpa using power_lift z 0 n
  obtain ⟨σ, hc, hz⟩ := gal n (fun j => exp (L (some j) / 2 ^ n)) (fun _ => pow _)
    (1 + (2 ^ b * q) * t)
    ((Nat.modEq_iff_dvd' (Nat.le_add_right ..)).mpr
      (by rw [Nat.add_sub_cancel_left, mul_assoc]; exact dvd_mul_right ..)).symm
    (fun j => exp ((0 + (tatePeriod) * ((q * u (some j) : ℤ) : ℂ)) / 2 ^ n))
    (fun j => (power_lift ..).trans exp_zero)
  refine ⟨σ, ?_⟩
  rintro (_ | j)
  · rw [show col J none = none from rfl, period, he, hc _ ((pow _).trans exp_tatePeriod),
      ← exp_nat_mul]
    refine (exp_eq_exp_iff_exists_int.mpr ⟨2 ^ b * q * w, ?_⟩).symm
    push_cast
    unfold tatePeriod
    field_simp
    ring
  · rw [show col J (some j) = some j.val from rfl, hz j, ← exp_nat_mul, ← exp_add]
    congr 1
    push_cast
    ring

private theorem full_shift (mem : ∀ i, exp (L i) ∈ F) {p : ℕ}
    (pos : 0 < p) (pivot : PivotShift F L J p)
    (W : Matrix (Option ι) (Option J) ℤ)
    (logs : ∀ i, (p : ℂ) * L i = ∑ j, (W i j : ℂ) * L (col J j))
    (u : (Option J) → ℤ) (d : ℕ) :
    ∃ σ : Gal(ℂ/F), ∀ i, σ (exp (L i / 2 ^ d)) =
      exp ((L i + (tatePeriod) * (W.mulVec u i : ℂ)) / 2 ^ d) := by
  -- Cut off the exact 2-part of p by passing to higher level.
  obtain ⟨k, m, odd, eq⟩ := Nat.exists_eq_two_pow_mul_odd pos.ne'
  obtain ⟨σ, hσ⟩ := pivot u (k + d)
  refine ⟨σ, fun i => ?_⟩
  have gc : Nat.gcd (2 ^ d) m = 1 := odd.coprime_two_left.pow_left _
  rw [← div_eq_one_iff_eq (exp_ne_zero _)]
  conv_lhs => rw [← pow_one (_ / _)]; rhs; rw [← gc]
  refine pow_gcd_eq_one.mpr ⟨?_, ?_⟩
  · have plain : exp (L i / 2 ^ d) ^ (2 ^ d : ℕ) = exp (L i) := by
      simpa using power_lift (L i) 0 d
    rw [div_pow, ← map_pow, power_lift, plain, div_eq_one_iff_eq (exp_ne_zero _)]
    exact σ.commutes ⟨_, mem i⟩
  · have prod {z : ℂ} {v : (Option J) → ℂ} (h : (p : ℂ) * z = ∑ j, (W i j : ℂ) * v j) :
        exp (z / 2 ^ d) ^ m = ∏ j, exp (v j / 2 ^ (k + d)) ^ (W i j) := by
      rw [← exp_nat_mul]
      simp only [← exp_int_mul, ← exp_sum, div_eq_mul_inv, ← mul_assoc,
        ← Finset.sum_mul, ← h, eq, pow_add]
      push_cast
      field_simp
    rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ (exp_ne_zero _)),
      ← map_pow, prod (logs i), map_prod]
    simp only [map_zpow₀, hσ]
    refine (prod ?_).symm
    simp only [mul_add, Finset.sum_add_distrib, ← logs, Matrix.mulVec, dotProduct,
      Int.cast_sum, Int.cast_mul, Finset.mul_sum]
    exact congrArg (_ + ·) (Finset.sum_congr rfl (fun _ _ => by ring))

theorem Chart.weaken {y : ι → ℂ} (chart : Chart F y J H) {H' : ℕ} (le : H ≤ H') :
    Chart F y J H' where
  independent := chart.independent
  express i := by
    obtain ⟨d, hd, hd', e, he, eq⟩ := chart.express i
    exact ⟨d, hd, hd'.trans le, e, fun j => (he j).trans le, eq⟩
  galois := by
    obtain ⟨b, hb, h⟩ := chart.galois
    exact ⟨b, hb.trans le, h⟩

/-- From an orbit chart to a logarithmic plane. -/
theorem plan [Fintype ι] (chart : Chart F (fun i => exp (L (some i))) J H) (period : L none = (tatePeriod))
    (mem : ∀ i, exp (L i) ∈ F) (hL : ∀ i, ‖L i‖ ≤ H)
    (hJ : J.card ≤ H) (hH : 2 ≤ H) :
    Nonempty (Plan F L J (H ^ (2 + Fintype.card (Option ι) + 4))) := by
  classical
  choose d v pos hd hv logs diag using row chart period hL hJ hH
  obtain ⟨h, hh, hh', hs⟩ := pivot_shift chart period
  let p := 2 * h * ∏ i, d i
  have shift : PivotShift F L J p := hs p (dvd_mul_of_dvd_left (dvd_mul_left ..) _)
  have pp : 0 < p := Nat.mul_pos (by positivity) (Finset.prod_pos fun i _ => pos i)
  have even : Even p := (even_two.mul_right h).mul_right _
  have pb : p ≤ H ^ (2 + Fintype.card (Option ι)) := by
    rw [pow_add, sq, ← Finset.card_univ]
    exact Nat.mul_le_mul (Nat.mul_le_mul hH hh') (Finset.prod_le_pow_card _ _ _ fun i _ => hd i)
  choose q hq using fun i => show d i ∣ p from
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem d (Finset.mem_univ i)) _
  have pe (i) : p = q i * d i := (hq i).trans (Nat.mul_comm ..)
  let W := Matrix.of fun i j => (q i : ℤ) * v i j
  have logW (i) : (p : ℂ) * L i = ∑ j, (W i j : ℂ) * L (col J j) := by
    rw [pe i, Nat.cast_mul, mul_assoc, logs, Finset.mul_sum]
    simp only [W, Matrix.of_apply, Int.cast_mul, Int.cast_natCast, mul_assoc]
  refine ⟨p, pp, even, ?_, W, ?_, ?_, ?_, logW, full_shift mem pp shift W logW⟩
  · exact pb.trans (Nat.pow_le_pow_right (by positivity) (by omega))
  · intro i j
    have le : q i ≤ p := by rw [pe i]; exact Nat.le_mul_of_pos_right _ (pos i)
    unfold W
    rw [Matrix.of_apply, Int.natAbs_mul, Int.natAbs_natCast, pow_add]
    exact Nat.mul_le_mul (le.trans pb) (hv i j)
  · intro j
    unfold W
    rw [Matrix.of_apply, diag _ j rfl, ite_eq_left rfl, ← Nat.cast_mul, ← pe]
  · intro j j' ne
    unfold W
    rw [Matrix.of_apply, diag _ j rfl, ite_eq_right (Ne.symm ne), mul_zero]

end OAI.NumberTheory.Transcendence.Schanuel.Orbit

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Orbit.Kummer
section

-- For the private Kummer and character helpers.

/-!
# Kummer openness with polynomial bounds

We reuse the central-element argument and the duality calculation
of `OAI.NumberTheory.Transcendence.PadicLogarithms.Kummer` (including adapting portions of code
from there). Here we only need 2-power levels. We sharpen the cyclotomic
image bound and the cost of combining the two shifts; in place of Northcott
we use `Separation` and a pigeonhole argument in the exponents.

* `cyclo`: over the rational function field we get the full action, by
  homogeneity of the algebraically closed field. Lift the principal-unit
  generator 5 and take a small positive power returning to the finite
  extension by pigeonhole.
* `pure_shift`: one cyclotomic action (close scalar) suffices to
  descend the characters testing the Kummer image.
* `joint`: first realize the cyclotomic action by a large power,
  then correct by a pure shift.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Orbit

open IntermediateField

variable {m : ℕ} {A : Fin m → ℂ}

private theorem primitive_move (hA : AlgebraicIndependent ℚ A)
    {n : ℕ} (hn : 0 < n) {x y : ℂ} (hx : IsPrimitiveRoot x n) (hy : IsPrimitiveRoot y n) :
    ∃ σ : Gal(ℂ/(adjoin ℚ (Set.range A))), σ x = y := by
  have hxy : IsConjRoot ℚ x y := by
    rw [isConjRoot_def, ← Polynomial.cyclotomic_eq_minpoly_rat hx hn,
      ← Polynomial.cyclotomic_eq_minpoly_rat hy hn]
  have ix : IsIntegral ℚ x := (hx.isIntegral hn).tower_top
  obtain ⟨σ, hσ⟩ := Fields.exists_extend_adjoin (Set.finite_singleton x)
    ((algHomAdjoinIntegralEquiv ℚ ix).symm
      ⟨y, (isConjRoot_iff_mem_minpoly_aroots ix).mp hxy⟩)
  have eq : σ x = y := (hσ (AdjoinSimple.gen ℚ x)).trans
    (algHomAdjoinIntegralEquiv_symm_apply_gen ..)
  let E := algebraicClosure ℚ ℂ
  have mem : y ∈ E := mem_algebraicClosure_iff.mpr (hxy.isIntegral ix).isAlgebraic
  have : Algebra.IsAlgebraic ℚ E := algebraicClosure.isAlgebraic ℚ ℂ
  obtain ⟨τ, hτ⟩ := Fields.exists_auto_ai
    ((hA.map σ.toAlgHom.injective.injOn).extendScalars E) (hA.extendScalars E)
  let ρ := σ.trans (τ.restrictScalars ℚ)
  have fix : ρ.toAlgHom.comp ((adjoin ℚ (Set.range A))).val = ((adjoin ℚ (Set.range A))).val :=
    adjoin_algHom_ext _ (by rintro _ ⟨i, rfl⟩; exact hτ i)
  refine ⟨{ ρ.toRingEquiv with commutes' := DFunLike.congr_fun fix }, ?_⟩
  change τ (σ x) = y
  rw [eq]
  exact τ.commutes ⟨_, mem⟩

theorem le_two_mul_totient_sq (n : ℕ) : n ≤ 2 * n.totient ^ 2 := by
  have odd (k : ℕ) (hk : Odd k) : k ≤ k.totient ^ 2 := by
    induction k using Nat.recOnMul with
    | zero => simp
    | one => simp
    | prime p hp =>
      rw [Nat.totient_prime hp]
      have h2 := hp.two_le
      have h3 : 3 ≤ p := by obtain ⟨_, rfl⟩ := hk; omega
      nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ p), show 2 ≤ p-1 by omega]
    | mul a b ha hb =>
      obtain ⟨oa, ob⟩ := Nat.odd_mul.mp hk
      apply (Nat.mul_le_mul (ha oa) (hb ob)).trans
      rw [← mul_pow]
      exact Nat.pow_le_pow_left (Nat.totient_super_multiplicative ..) _
  obtain rfl | hn := eq_or_ne n 0
  · simp
  obtain ⟨k, m, om, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn
  rw [Nat.totient_mul (om.coprime_two_left.pow_left k), mul_pow, ← mul_assoc]
  apply Nat.mul_le_mul _ (odd m om)
  cases k with
  | zero => simp
  | succ k =>
    rw [Nat.totient_prime_pow_succ Nat.prime_two, show 2 - 1 = 1 from rfl,
      mul_one, pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)

variable {F : IntermediateField ℚ ℂ} {H : ℕ}

theorem collision {L : IntermediateField ℚ ℂ} (le : L ≤ F) (rk : L.relrank F ≤ H)
    {ι : Type} [Fintype ι] (hi : H < Fintype.card ι) (σ : ι → Gal(ℂ/L)) :
    ∃ i j : ι, i ≠ j ∧ ∀ x ∈ F, σ i x = σ j x := by
  let E := extendScalars le
  rw [relrank_eq_rank_of_le le] at rk
  have : Module.Finite L E := Module.rank_lt_aleph0_iff.mp
    (lt_of_le_of_lt rk Cardinal.natCast_lt_aleph0)
  have bm : Fintype.card (E →ₐ[L] ℂ) ≤ H := by
    rw [AlgHom.card, ← Nat.cast_le (α := Cardinal), Module.finrank_eq_rank]
    exact rk
  obtain ⟨i, j, ne, h⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i => (σ i).toAlgHom.comp E.val) (bm.trans_lt hi)
  exact ⟨i, j, ne, fun x hx => DFunLike.congr_fun h ⟨x, hx⟩⟩

theorem order_bound (hA : AlgebraicIndependent ℚ A)
    (le : (adjoin ℚ (Set.range A)) ≤ F) (rk : ((adjoin ℚ (Set.range A))).relrank F ≤ H) {x : ℂ} (hx : x ∈ F)
    (ht : IsOfFinOrder x) : orderOf x ≤ 2 * H ^ 2 := by
  apply (le_two_mul_totient_sq _).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  have hp := IsPrimitiveRoot.orderOf x
  rw [← hp.card_primitiveRoots, ← Fintype.card_coe]
  by_contra! h
  choose σ hσ using fun y : primitiveRoots (orderOf x) ℂ =>
    primitive_move hA ht.orderOf_pos hp ((mem_primitiveRoots ht.orderOf_pos).mp y.property)
  obtain ⟨i, j, ne, he⟩ := collision le rk h σ
  exact ne (Subtype.ext (by rw [← hσ, ← hσ, he x hx]))

/-! ## Principal units modulo powers of two -/

theorem exists_pow_five {c : ℕ} (hc : c ≡ 1 [MOD 4]) (n : ℕ) :
    ∃ k : ℕ, 5 ^ k ≡ c [MOD 2 ^ (n + 2)] := by
  let M := 2 ^ (n + 2)
  let idx (x : ℕ) : Fin (2 ^ n) := ⟨x % M / 4, by
    rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 4)]
    exact (Nat.mod_lt x (by unfold M; positivity)).trans_le (le_of_eq (pow_add ..))⟩
  have key {x y : ℕ} (hx : x ≡ 1 [MOD 4]) (hy : y ≡ 1 [MOD 4])
      (e : idx x = idx y) : x ≡ y [MOD M] := by
    have d : 4 ∣ M := pow_dvd_pow 2 (Nat.le_add_left 2 n)
    unfold Nat.ModEq at hx hy ⊢
    have := Nat.mod_mod_of_dvd x d
    have := Nat.mod_mod_of_dvd y d
    have eq : x % M / 4 = y % M / 4 := congrArg Fin.val e
    omega
  have h (i : ℕ) : 5 ^ i ≡ 1 [MOD 4] := by
    simpa using (show 5 ≡ 1 [MOD 4] from rfl).pow i
  have inj : Function.Injective (fun i : Fin (2 ^ n) => idx (5 ^ i.val)) := by
    intro i j e
    have eq := (ZMod.natCast_eq_natCast_iff ..).mpr (key (h _) (h _) e)
    unfold M at eq
    push_cast at eq
    apply Fin.ext
    refine pow_injOn_Iio_orderOf ?_ ?_ eq <;>
      rw [Set.mem_Iio, ZMod.orderOf_five] <;> exact Fin.isLt _
  obtain ⟨i, e⟩ := Finite.surjective_of_injective inj (idx c)
  exact ⟨i.val, key (h _) hc e⟩

theorem small_gcd {t b : ℕ} (ht : 0 < t) (hle : t ≤ 2 ^ b) (n : ℕ) :
    t.gcd (2 ^ n) ∣ 2 ^ b := by
  obtain ⟨j, -, eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (Nat.gcd_dvd_right t (2 ^ n))
  rw [eq]
  apply pow_dvd_pow
  rw [← Nat.pow_le_pow_iff_right (by decide : 1 < 2), ← eq]
  exact (Nat.le_of_dvd ht (Nat.gcd_dvd_left ..)).trans hle

/-- A power of the standard generator (with small positive exponent)
still generates all sufficiently deep principal units. -/
theorem power_generator {t b c : ℕ} (ht : 0 < t) (hle : t ≤ 2 ^ b)
    (hc : c ≡ 1 [MOD 2 ^ (b + 2)]) (n : ℕ) :
    ∃ j : ℕ, 5 ^ (t * j) ≡ c [MOD 2 ^ n] := by
  let d := n + b + 1
  have hd : b < d := by dsimp [d]; omega
  obtain ⟨k, hk⟩ := exists_pow_five (hc.of_dvd (pow_dvd_pow 2 (Nat.le_add_left ..))) d
  have hkb := (hk.of_dvd (pow_dvd_pow 2 (Nat.add_le_add_right hd.le 2))).trans hc
  have dvd : 2 ^ b ∣ k := by
    rw [← ZMod.orderOf_five, orderOf_dvd_iff_pow_eq_one]
    simpa using (ZMod.natCast_eq_natCast_iff ..).mpr hkb
  have sg := small_gcd ht hle d
  have hlt := (Nat.le_of_dvd (pow_pos (by decide) _) sg).trans_lt
    (Nat.pow_lt_pow_right (by decide) hd)
  obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_gcd hlt
  obtain ⟨s, hs⟩ := sg.trans dvd
  have eq : t * (m * s) ≡ k [MOD 2 ^ d] := by
    rw [hs, ← mul_assoc]
    exact Nat.ModEq.mul_right _ (hm.trans (Nat.mod_eq_of_lt hlt).symm)
  refine ⟨m * s, Nat.ModEq.of_dvd
    (pow_dvd_pow 2 (show n ≤ d + 2 by dsimp [d]; omega)) (.trans ?_ hk)⟩
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  have one := pow_orderOf_eq_one (5 : ZMod (2 ^ (d + 2)))
  rw [ZMod.orderOf_five] at one
  unfold Nat.ModEq at eq
  rw [pow_eq_pow_mod _ one, eq, ← pow_eq_pow_mod k one]

/-! ## Cyclotomic shift -/

def ExpChar (n c : ℕ) (σ : Gal(ℂ/F)) : Prop :=
  ∀ ξ : ℂ, ξ ^ (2 ^ n : ℕ) = 1 → σ ξ = ξ ^ c

lemma ExpChar.pow {n c : ℕ} {σ : Gal(ℂ/F)} (h : ExpChar n c σ) (j : ℕ) :
    ExpChar n (c ^ j) (σ ^ j) := by
  intro ξ hξ
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, AlgEquiv.mul_apply, h _ hξ, map_pow, ih, ← pow_mul, pow_succ]

theorem cyclo (hA : AlgebraicIndependent ℚ A)
    (le : (adjoin ℚ (Set.range A)) ≤ F) (rk : ((adjoin ℚ (Set.range A))).relrank F ≤ H) {d : ℕ} (hd : H ≤ 2 ^ d)
    (n b : ℕ) {c : ℕ} (hc : c ≡ 1 [MOD 2 ^ (d + b + 2)]) :
    ∃ σ : Gal(ℂ/F), ExpChar n c (σ ^ (2 ^ b : ℕ)) := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ (2 ^ n)
  obtain ⟨σ, hσ⟩ := primitive_move hA (by positivity) hζ
    (hζ.pow_of_coprime 5 ((by decide : Nat.Coprime 5 2).pow_right _))
  have five : ExpChar n 5 σ := by
    intro ξ hξ
    obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hξ
    rw [map_pow, hσ, pow_right_comm]
  obtain ⟨i, j, hij, he⟩ : ∃ i j : Fin (H + 1), i.val < j.val ∧
      ∀ x ∈ F, (σ ^ i.val) x = (σ ^ j.val) x := by
    obtain ⟨i, j, ne, h⟩ := collision le rk (by simp)
      (fun i : Fin (H + 1) => σ ^ i.val)
    rcases ne.lt_or_gt with hij | hji
    · exact ⟨i, j, hij, h⟩
    · exact ⟨j, i, hji, fun x hx => (h x hx).symm⟩
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hij.le
  rw [ht, pow_add] at he
  have fix (x : F) : (σ ^ t) x.val = x.val := by
    have e := he x.val x.property
    rw [AlgEquiv.mul_apply] at e
    exact (σ ^ i.val).injective e.symm
  let τ : Gal(ℂ/F) := { (σ ^ t).toRingEquiv with commutes' := fix }
  have hτ : ExpChar n (5 ^ t) τ := fun ξ hξ => five.pow t ξ hξ
  have tpos : 0 < t := by omega
  have bound : t * 2 ^ b ≤ 2 ^ (d + b) := by
    rw [pow_add]
    exact Nat.mul_le_mul_right _ (by omega)
  obtain ⟨s, hs⟩ := power_generator (by positivity) bound hc n
  unfold Nat.ModEq at hs
  refine ⟨τ ^ s, fun ξ hξ => ?_⟩
  rw [pow_right_comm, ((hτ.pow (2 ^ b)).pow s) _ hξ, ← pow_mul, ← pow_mul,
    ← mul_assoc, pow_eq_pow_mod _ hξ, hs, ← pow_eq_pow_mod _ hξ]

/-! ## Kummer shift -/

lemma pow_invariant {n : ℕ} {x : ℂ} (hx : x ^ n ∈ F) (σ : Gal(ℂ/F)) :
    σ x ^ n = x ^ n := by
  rw [← map_pow]
  exact σ.commutes ⟨_, hx⟩

lemma pow_iter (b : ℕ) (σ : Gal(ℂ/F)) {x : ℂ} (hx : x ^ (2 ^ b : ℕ) ∈ F) :
    (σ ^ (2 ^ b : ℕ)) x = x := by
  induction b generalizing x with
  | zero =>
    rw [pow_zero, pow_one] at *
    exact σ.commutes ⟨_, hx⟩
  | succ b ih =>
    rw [pow_succ', pow_mul] at hx
    have h := ih hx
    rw [map_pow] at h
    rw [pow_succ, pow_mul, pow_two, AlgEquiv.mul_apply]
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ h with e | e
    · rw [e, e]
    · rw [e, map_neg, e, neg_neg]

lemma shift_iter (b : ℕ) (σ : Gal(ℂ/F)) {n : ℕ} {z : ℂ} (hz : z ^ n ∈ F) (nz : z ≠ 0) :
    ∃ ξ : ℂ, ξ ^ n = 1 ∧ (σ ^ (2 ^ b : ℕ)) z = z * ξ ^ (2 ^ b : ℕ) := by
  obtain ⟨x, rfl⟩ := IsAlgClosed.exists_pow_nat_eq z (by positivity : 0 < 2 ^ b)
  rw [pow_right_comm] at hz
  have hx : x ≠ 0 := by
    rintro rfl
    exact nz (zero_pow (by positivity))
  refine ⟨(σ ^ (2 ^ b : ℕ)) x / x, ?_, ?_⟩
  · rw [div_pow, ← map_pow, pow_iter b σ hz, div_self (pow_ne_zero _ hx)]
  · rw [div_pow, ← map_pow, mul_div_cancel₀ _ nz]

-- The private helpers from OAI.NumberTheory.Transcendence.PadicLogarithms.Kummer,
-- adapted as in OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part061Horizontal.
private lemma root_character {ι : Type*} [Fintype ι] (L : Type*) [Field L] [CharZero L] [IsAlgClosed L] {n : ℕ} [NeZero n]
    (φ : (ι → rootsOfUnity n L) →* L) :
    ∃ e : ι → ℕ, (∀ i, e i < n) ∧ ∀ y, φ y = ∏ i, ((y i).val : L) ^ e i := by
  classical
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot L n
  let z := rootsOfUnity.mkOfPowEq ζ hζ.pow_eq_one
  have zn : z ^ n = 1 :=
    rootsOfUnity.coe_injective ((rootsOfUnity.coe_pow z n).trans hζ.pow_eq_one)
  have hn (i : ι) : φ (Pi.mulSingle i z) ^ n = 1 := by
    rw [← map_pow, ← Pi.mulSingle_pow, zn, Pi.mulSingle_one, map_one]
  choose e he he' using fun i => hζ.eq_pow_of_pow_eq_one (hn i)
  refine ⟨e, he, fun y => ?_⟩
  calc
    _ = φ (∏ i : ι, Pi.mulSingle i (y i)) := by
      congr 1
      funext i
      rw [Finset.prod_apply, Finset.prod_pi_mulSingle, ite_eq_left (Finset.mem_univ _)]
    _ = _ := by
      rw [map_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      obtain ⟨k, -, hk⟩ := hζ.eq_pow_of_pow_eq_one ((mem_rootsOfUnity' _ _).mp (y i).2)
      have h : z ^ k = y i :=
        rootsOfUnity.coe_injective ((rootsOfUnity.coe_pow z k).trans hk)
      rw [← h, Pi.mulSingle_pow, map_pow, ← he', rootsOfUnity.coe_pow, pow_right_comm]
      rfl

/-- Subgroup fixing all roots of unity. -/
private def rootFix (F L : Type*) [Field F] [Field L] [Algebra F L] : Subgroup Gal(L/F) where
  carrier := {σ | ∀ n : ℕ, 0 < n → ∀ z : L, z ^ n = 1 → σ z = z}
  one_mem' := fun _ _ _ _ => rfl
  mul_mem' {σ τ} h k n hn z hz := by rw [AlgEquiv.mul_apply, k n hn z hz, h n hn z hz]
  inv_mem' {σ} h n hn z hz := σ.symm_apply_eq.mpr (h n hn z hz).symm

private lemma rootFix_commute {F : Type*} [Field F] (L : Type*) [Field L] [Algebra F L] (y : L) (h : ∀ σ : rootFix F L, σ.val y = y)
    (σ τ : Gal(L/F)) : τ (σ y) = σ (τ y) := by
  have hm : (σ * τ).symm * (τ * σ) ∈ rootFix F L := by
    intro n hn z hz
    rw [AlgEquiv.mul_apply, AlgEquiv.symm_apply_eq, AlgEquiv.mul_apply, AlgEquiv.mul_apply]
    have : NeZero n := ⟨hn.ne'⟩
    obtain ⟨a, ha⟩ : ∃ a : ℕ, σ z = z ^ a :=
      map_rootsOfUnity_eq_pow_self σ (rootsOfUnity.mkOfPowEq z hz)
    obtain ⟨b, hb⟩ : ∃ b : ℕ, τ z = z ^ b :=
      map_rootsOfUnity_eq_pow_self τ (rootsOfUnity.mkOfPowEq z hz)
    rw [ha, hb, map_pow, map_pow, ha, hb, pow_right_comm]
  exact (σ * τ).symm_apply_eq.mp (h ⟨_, hm⟩)

private lemma kummer_hom {ι F : Type*} [Field F] (L : Type*) [Field L] [Algebra F L] (a : ι → F) (b : ι → L) {n : ℕ} [NeZero n] (hb : ∀ i, b i ≠ 0)
    (hb' : ∀ i, b i ^ n = algebraMap F L (a i)) :
    ∃ κ : rootFix F L →* (ι → rootsOfUnity n L),
      ∀ σ i, ((κ σ i).val : L) = σ.val (b i) / b i := by
  have h (σ : rootFix F L) (i : ι) : (σ.val (b i) / b i) ^ n = 1 := by
    have hfix : (σ.val (b i)) ^ n = b i ^ n := by rw [← map_pow, hb', σ.val.commutes]
    rw [div_pow, hfix, div_self (pow_ne_zero _ (hb _))]
  refine ⟨{ toFun := fun σ i => rootsOfUnity.mkOfPowEq _ (h σ i)
            map_one' := ?_
            map_mul' := ?_ }, fun _ _ => rfl⟩
  · exact funext fun i => rootsOfUnity.coe_injective (div_self (hb i))
  · intro σ τ
    funext i
    apply rootsOfUnity.coe_injective
    change σ.val (τ.val (b i)) / b i = (σ.val (b i) / b i) * (τ.val (b i) / b i)
    rw [mul_comm, ← σ.property n (NeZero.pos n) _ (h τ i), map_div₀,
      div_mul_div_cancel₀ (by simp [hb])]


/-- Descent in the abelian extension, as in `OAI.NumberTheory.Transcendence.PadicLogarithms.Kummer.descend_power`. -/
lemma descend {n B : ℕ} {σ : Gal(ℂ/F)} (hσ : ExpChar n (B + 1) σ)
    {y : ℂ} (hy : y ≠ 0) (hyn : y ^ (2 ^ n : ℕ) ∈ F)
    (h : ∀ τ : rootFix F ℂ, τ.val y = y) :
    ∃ x ∈ F, x ^ (2 ^ n : ℕ) = (y ^ (2 ^ n : ℕ)) ^ B := by
  refine ⟨y ^ (B + 1) / σ y, (Fields.fixed_iff_mem F _).mp ?_, ?_⟩
  · intro τ
    have hroot : (τ y / y) ^ (2 ^ n : ℕ) = 1 := by
      rw [div_pow, pow_invariant hyn, div_self (pow_ne_zero _ hy)]
    have he := hσ _ hroot
    rw [map_div₀, div_pow, div_eq_div_iff (by simp [hy]) (by simp [hy])] at he
    rw [map_div₀, map_pow, rootFix_commute ℂ y h σ τ,
      div_eq_div_iff (by simp [hy]) (by simp [hy]), ← he]
    exact mul_comm _ _
  · rw [div_pow, pow_right_comm y, pow_invariant hyn, pow_succ,
      mul_div_cancel_right₀ _ (pow_ne_zero _ hy)]

variable {ι : Type} [Fintype ι] {a : ι → ℂ} {R : ℕ}

/-- Pure Kummer shifts. Duality proof adapted from `OAI.NumberTheory.Transcendence.PadicLogarithms.Kummer.kummer`. -/
theorem pure_shift (sep : Separated F a R) (hi : Free a) {N B s : ℕ}
    {σ₀ : Gal(ℂ/F)} (hc : ExpChar N (B + 1) σ₀)
    (hs : B * R ^ (Fintype.card ι + 1) ≤ 2 ^ s)
    (hB : 0 < B) :
    let D := 2 ^ s
    let n := 2 ^ N
    ∀ b : ι → ℂ, (∀ i, b i ^ n = a i) →
      ∀ y : ι → ℂ, (∀ i, y i ^ n = 1) →
        ∃ σ : Gal(ℂ/F), (∀ i, σ (b i) = b i * y i ^ D) ∧
          (∀ m : ℕ, 0 < m → ∀ z : ℂ, z ^ m = 1 → σ z = z) := by
  intro D n b hb y hy
  have hn : 0 < n := by dsimp [n]; positivity
  have ha := sep.nz
  let a' (i : ι) : F := ⟨_, sep.mem i⟩
  have : NeZero n := ⟨hn.ne'⟩
  have hb0 (i : ι) : b i ≠ 0 := by
    intro h
    simpa [h, zero_pow hn.ne', ha] using (hb i).symm
  obtain ⟨κ, hκ⟩ := kummer_hom ℂ a' b hb0 hb
  let v : ι → rootsOfUnity n ℂ := fun i => rootsOfUnity.mkOfPowEq _ (hy i)
  suffices v ^ D ∈ κ.range by
    obtain ⟨σ, hσ⟩ := this
    refine ⟨σ.val, fun i => ?_, σ.property⟩
    rw [mul_comm, ← div_eq_iff (hb0 i), ← hκ, hσ, Pi.pow_apply, rootsOfUnity.coe_pow]
    rfl
  -- Dualize the range problem.
  apply (CommGroup.forall_monoidHom_apply_eq_one_iff ℂ _ _).mp
  intro φ hφ
  obtain ⟨e, he, he'⟩ := root_character ℂ ((Units.coeHom ℂ).comp φ)
  change ∀ z, (φ z : ℂ) = ∏ i, ((z i).val : ℂ) ^ e i at he'
  -- The radical with these exponents is fixed over the cyclotomic tower.
  let u := ∏ i, b i ^ e i
  have hu : u ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hb0 i)
  have hun : u ^ n = ∏ i, a i ^ e i := by
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun i _ => by rw [pow_right_comm, hb]
  have hum : u ^ n ∈ F := by
    rw [hun]
    exact prod_mem fun i _ => pow_mem (sep.mem i) _
  have fixed (σ : rootFix F ℂ) : σ.val u = u := by
    have h := (he' (κ σ)).symm
    simp only [hκ, div_pow, ← map_pow, Finset.prod_div_distrib, ← map_prod] at h
    rw [hφ (κ σ) ⟨_, rfl⟩] at h
    exact (div_eq_one_iff_eq hu).mp h
  obtain ⟨x, hx, hx'⟩ := descend hc hu hum fixed
  have hx'' : x ^ n = ∏ i, a i ^ (e i * B) := by
    simp only [pow_mul, Finset.prod_pow]
    rw [← hun]
    exact hx'
  obtain ⟨t, ht, ht', hden⟩ := sep.denominator hi hx hn _ hx''
  -- Descending and using the denominator bound forces n ∣ D * e i.
  apply Units.ext
  rw [he', Units.val_one]
  apply Finset.prod_eq_one
  intro i _
  obtain ⟨k, hk⟩ : n ∣ e i * D := by
    apply dvd_trans _ (mul_dvd_mul_left _ (small_gcd (Nat.mul_pos hB ht)
      ((Nat.mul_le_mul_left _ ht').trans hs) N))
    rw [← Nat.gcd_mul_left]
    exact Nat.dvd_gcd (by rw [← mul_assoc]; exact hden i) (dvd_mul_left ..)
  rw [Pi.pow_apply, rootsOfUnity.coe_pow, ← pow_mul, mul_comm, hk, pow_mul]
  change ((y i) ^ n) ^ k = 1
  rw [hy, one_pow]

/-- Joint shift. First choose the cyclotomic action, by a large
power (to control low bits of the Kummer shifts). Then adjust by a
pure shift. -/
theorem joint (hA : AlgebraicIndependent ℚ A)
    (le : (adjoin ℚ (Set.range A)) ≤ F) (rk : ((adjoin ℚ (Set.range A))).relrank F ≤ H)
    (sep : Separated F a R) (hi : Free a)
    {d s : ℕ} (hd : H ≤ 2 ^ d)
    (hs : 2 ^ (d + 2) * R ^ (Fintype.card ι + 1) ≤ 2 ^ s)
    (n : ℕ) (z : ι → ℂ) (hz : ∀ i, z i ^ (2 ^ n : ℕ) = a i)
    (c : ℕ) (hc : c ≡ 1 [MOD 2 ^ (d + s + 2)])
    (y : ι → ℂ) (hy : ∀ i, y i ^ (2 ^ n : ℕ) = 1) :
    ∃ σ : Gal(ℂ/F), ExpChar n c σ ∧
      ∀ i, σ (z i) = z i * y i ^ (2 ^ (d + s + 2) : ℕ) := by
  obtain ⟨σ₀, h₀⟩ := cyclo hA le rk hd n 0 (c := 2 ^ (d + 2) + 1)
    (by simp [Nat.ModEq])
  obtain ⟨σ, hσ⟩ := cyclo hA le rk hd n s hc
  let τ := σ ^ (2 ^ s : ℕ)
  have hzm (i) : z i ^ (2 ^ n : ℕ) ∈ F := by rw [hz]; exact sep.mem i
  have nz (i) : z i ≠ 0 := by
    intro h
    exact sep.nz i (by rw [← hz, h, zero_pow (by positivity)])
  choose ξ hξ hτ using fun i => shift_iter s σ (hzm i) (nz i)
  obtain ⟨ρ, hρ, hfix⟩ := pure_shift sep hi h₀ hs (by positivity) (fun i => τ (z i))
    (fun i => (pow_invariant (hzm i) τ).trans (hz i))
    (fun i => y i ^ (2 ^ (d + 2) : ℕ) / ξ i)
    (fun i => by rw [div_pow, hξ, div_one, pow_right_comm, hy, one_pow])
  refine ⟨ρ * τ, fun x hx => ?_, fun i => ?_⟩
  · rw [AlgEquiv.mul_apply, hfix (2 ^ n) (by positivity)]
    · exact hσ _ hx
    · rw [← map_pow, hx, map_one]
  · have h : ξ i ≠ 0 := by
      intro e
      simpa [e, zero_pow (by positivity : (2 ^ n : ℕ) ≠ 0)] using hξ i
    rw [AlgEquiv.mul_apply, hρ]
    unfold τ
    rw [hτ, div_pow, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero _ h), ← pow_mul,
      ← pow_add, add_right_comm]

private lemma round_up (x : ℕ) (hx : 1 ≤ x) : ∃ n : ℕ, x ≤ 2 ^ n ∧ 2 ^ n ≤ x * 2 := by
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near hx (by decide : 1 < 2)
  exact ⟨n + 1, hn'.le, by rw [pow_succ]; exact Nat.mul_le_mul_right _ hn⟩

theorem Estimates.of_estimates (gap : Separation) : Estimates := by
  constructor
  intro m I _
  let k := Fintype.card I
  obtain ⟨C, hc⟩ := gap m k
  refine ⟨4 + (4 + C * (k + 1) + 1), ?_⟩
  intro H A F y hH hA le rk ym yn ys
  have sep (J : Finset I) : Separated F (fun i : J => y i) (H ^ C) :=
    hc H A F hH hA le rk (Fintype.card_subtype_le _) _
      (fun i => ym i) (fun i => yn i) (fun i => ys i)
  obtain ⟨J, hi, he⟩ := exists_basis sep
  refine ⟨J, hi, fun i => ?_, ?_⟩
  · obtain ⟨d, hd, hd', e, he', eq⟩ := he i
    have h : (H ^ C) ^ (k + 1) ≤ H ^ (4 + (4 + C * (k + 1) + 1)) := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    exact ⟨d, hd, hd'.trans h, e, fun j => (he' j).trans h, eq⟩
  · have hpos : 0 < H := by omega
    obtain ⟨d, hd, hd'⟩ := round_up H hpos
    have h4 : 2 ^ (d + 2) ≤ H ^ 4 := by
      rw [pow_add, show 4 = 2 + 2 from rfl, pow_add]
      exact Nat.mul_le_mul (hd'.trans (by rw [sq]; gcongr)) (by gcongr)
    obtain ⟨s, hs, hs'⟩ := round_up (2 ^ (d + 2) * (H ^ C) ^ (Fintype.card (↥J) + 1))
      (by apply Nat.succ_le_of_lt; positivity)
    refine ⟨d + s + 2, ?_, joint hA le rk (sep J) hi hd hs⟩
    rw [add_right_comm, pow_add, pow_add H]
    apply Nat.mul_le_mul h4
    apply hs'.trans
    rw [pow_succ H, pow_add H, pow_mul]
    exact Nat.mul_le_mul (Nat.mul_le_mul h4 (Nat.pow_le_pow_right (by positivity)
      (Nat.succ_le_succ (Fintype.card_subtype_le _)))) hH

end OAI.NumberTheory.Transcendence.Schanuel.Orbit

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Orbit.Comparison
section

/-!
# Installing the affine plane on a sheet

* Across the sheet we have analytic logarithms. Their rational
  relations propagate from the center by analytic branch transport.
* The plane has low complexity. By the favorable-scale gap it
  contains not just the logarithm vector but also the corresponding
  vector of substitute values.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Orbit

open PolynomialGap Filter Metric Complex MvPolynomial

variable {t : Type} [Fintype t] {m : ℕ} {x : t → ℂ} {idx : Fin m → t}
  (S : Family x idx)

private abbrev cost (n : ℕ) := amp (S.k n) S.ξ

private abbrev err (n : ℕ) := Real.exp (-amp (S.k n) (1 + S.ξ / 2))

private lemma one_cost (n : ℕ) : 1 ≤ cost S n :=
  Real.one_le_rpow (Nat.one_le_cast.mpr ((by decide : 1 ≤ 2).trans (S.k_large n))) S.hξ.1.le

private lemma fine (n : ℕ) {A} (hA : A ∈ ball (x ∘ idx) (S.r n)) (i) :
    dist (S.w n A i) (x i) ≤ Real.exp (-amp (S.k n) (1 + S.ξ)) :=
  (dist_le_pi_dist _ _ i).trans ((S.sheet n).close _ hA)

private lemma weak (n : ℕ) :
    Real.exp (-amp (S.k n) (1 + S.ξ)) ≤ err S n :=
  Real.exp_le_exp.mpr (neg_le_neg (amp_mono
    ((by decide : 1 ≤ 2).trans (S.k_large n)) (by linarith [S.hξ.1])))

/-- Any small integral relation on (x ∘ idx) close-by tuple also holds on the sheet. -/
private def Grips (n : ℕ) : Prop :=
  ∀ (A) (_ : A ∈ ball (x ∘ idx) (S.r n)) (J : Type) [Fintype J]
    (slot : J → t) (b : J → ℂ)
    (_ : ∀ i, dist (b i) (x (slot i)) ≤ err S n)
    (v : J → ℤ) (_ : ∑ i, ‖v i‖ ≤ cost S n)
    (c : ℤ) (_ : ‖c‖ ≤ 1),
    ∑ i, (v i : ℂ) * b i = c →
    ∑ i, (v i : ℂ) * S.w n A (slot i) = c

private lemma leap (c r s u : ℝ) (hu : u < s) (hr : r < s) :
    ∀ᶠ k in atTop,
      c * amp k u * Real.exp (-amp k s) < Real.exp (-amp k r) := by
  filter_upwards [amp_lt (2*c) _ _ hu, amp_lt 2 _ _ hr] with k h₁ h₂
  rw [← lt_div_iff₀ (Real.exp_pos _), ← Real.exp_sub]
  exact lt_of_lt_of_le (by linarith) (Real.add_one_le_exp _)

private lemma eventually_grips : ∀ᶠ n in atTop, Grips S n := by
  classical
  have lo := S.hξ.1
  have hi := S.hξ.2
  filter_upwards [S.scales.eventually
    (leap 2 (1-S.ξ) (1+S.ξ/2) S.ξ (by linarith) (by linarith))] with n hn
  intro A hA J _ slot b hb v hv c hc eq
  let P := ∑ i, C (v i) * X (slot i) - C c
  have deg : P.totalDegree ≤ 1 := (totalDegree_sub ..).trans <| max_le
    (totalDegree_finsetSum_le fun i _ => (totalDegree_mul ..).trans (by rw [totalDegree_C]; simp))
    (by rw [totalDegree_C]; norm_num)
  have coeff (j) : ‖P.coeff j‖ ≤ Real.exp (cost S n) := by
    change ‖(AddMonoidAlgebra.coeff P) j‖ ≤ _
    unfold P
    erw [MvPolynomial.coeff_sub, coeff_sum, coeff_C]
    refine (norm_sub_le ..).trans (le_trans (add_le_add
      ((norm_sum_le_of_le _ fun i _ => ?_).trans hv) ?_) (Real.add_one_le_exp _))
    · erw [coeff_C_mul, coeff_X]
      split <;> simp
    · split
      · exact hc
      · simp
  have gap := (S.sheet n).gap P
    (le_trans (by exact_mod_cast deg) (one_cost S n)) coeff A hA
  simp only [P, map_sub, map_sum, map_mul, aeval_X, map_intCast, eq_intCast] at gap
  by_contra ne
  apply (gap (sub_ne_zero.mpr ne)).not_gt
  apply lt_of_le_of_lt _ hn
  rw [← eq, ← Finset.sum_sub_distrib, mul_comm 2, mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_right hv (by positivity))
  rw [Finset.sum_mul]
  refine norm_sum_le_of_le _ (fun i _ => ?_)
  rw [← mul_sub, norm_mul, ← dist_eq_norm_sub, two_mul]
  rw [show ‖(v i : ℂ)‖ = ‖v i‖ by simp [Int.norm_eq_abs]]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (dist_triangle_right ..).trans (add_le_add ((fine S _ hA _).trans (weak S _)) (hb i))

private lemma err_one (n : ℕ) : err S n ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr amp_nonneg)

variable {ι : Type}

private structure Logs (z y : Option ι → t) (n : ℕ) where
  L : (Fin m → ℂ) → Option ι → ℂ
  analytic (i) : AnalyticOnNhd ℂ (fun A => L A i) (ball (x ∘ idx) (S.r n))
  ex {A} : A ∈ ball (x ∘ idx) (S.r n) → ∀ i, exp (L A i) = S.w n A (y i)
  close {A} : A ∈ ball (x ∘ idx) (S.r n) → ∀ i, dist (L A i) (x (z i)) ≤ err S n
  period {A} : A ∈ ball (x ∘ idx) (S.r n) → L A none = (tatePeriod)

private lemma logarithms [Fintype ι] (z y : Option ι → t)
    (period : x (z none) = (tatePeriod)) (ex : ∀ i, exp (x (z i)) = x (y i)) :
    ∀ᶠ n in atTop, Nonempty (Logs S z y n) := by
  have hbd (i) : ∀ᶠ n in atTop,
      2 * ‖(x (y i))⁻¹‖ * Real.exp (-amp (S.k n) (1 + S.ξ)) ≤ err S n := by
    have lo := S.hξ.1
    filter_upwards [S.scales.eventually (leap (2 * ‖(x (y i))⁻¹‖)
      (1 + S.ξ/2) (1 + S.ξ) 0 (by linarith) (by linarith))] with n h
    simpa only [err, amp, Real.rpow_zero, mul_one] using h.le
  filter_upwards [eventually_all.mpr hbd, eventually_grips S] with n bd grip
  let q A i := (x (y i))⁻¹ * (S.w n A (y i) - x (y i))
  have small {A} (hA : A ∈ ball (x ∘ idx) (S.r n)) (i) : 2 * ‖q A i‖ ≤ err S n := by
    unfold q
    rw [norm_mul, ← mul_assoc, ← dist_eq_norm_sub]
    exact le_trans (mul_le_mul_of_nonneg_left (fine S _ hA _) (by positivity)) (bd i)
  have half {A} (hA : A ∈ ball (x ∘ idx) (S.r n)) (i) : ‖q A i‖ ≤ 1 / 2 := by
    linarith [(small hA i).trans (err_one S n)]
  have slit {A} (hA : A ∈ ball (x ∘ idx) (S.r n)) (i) :=
    mem_slitPlane_of_norm_lt_one ((half hA i).trans_lt (by norm_num))
  refine ⟨fun A i => x (z i) + log (1 + q A i), ?_, ?_, ?_, ?_⟩
  · intro i A hA
    exact analyticAt_const.add ((analyticAt_const.add (analyticAt_const.mul
      ((analytic_slot _ _ hA).sub analyticAt_const))).clog (slit hA i))
  · intro A hA i
    have hy : x (y i) ≠ 0 := ex i ▸ exp_ne_zero _
    rw [exp_add, ex, exp_log (slitPlane_ne_zero (slit hA i)), mul_add]
    unfold q
    rw [mul_inv_cancel_left₀ hy]
    simp
  · intro A hA i
    rw [dist_eq_norm_sub, add_sub_cancel_left]
    exact (norm_log_one_add_half_le_self (half hA i)).trans
      ((mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _)).trans (small hA i))
  · intro A hA
    have h₁ : x (y none) = 1 := by rw [← ex, period, exp_tatePeriod]
    have h₂ : S.w n A (y none) = 1 := by
      simpa using grip A hA Unit (fun _ => y none) (fun _ => 1)
        (fun _ => by rw [h₁, dist_self]; exact (Real.exp_pos _).le) (fun _ => 1)
        (by simpa using one_cost S n) 1 (by simp) (by simp)
    simp [q, h₁, h₂, period]

private lemma vanishes (v : ℂ) (h : ∀ d : ℕ, exp (v / 2 ^ d) = 1) : v = 0 := by
  obtain ⟨d, hd⟩ := pow_unbounded_of_one_lt ‖v‖ (by norm_num : (1:ℝ) < 2)
  have small : ‖v / 2 ^ d‖ < 1 := by simpa [div_lt_one (by positivity : (0:ℝ) < 2 ^ d)]
  have hi := abs_lt.mp ((abs_im_le_norm _).trans_lt
    (small.trans (by linarith [Real.two_le_pi] : 1 < Real.pi)))
  have e := log_exp hi.1 hi.2.le
  rw [h, log_one] at e
  exact (div_eq_zero_iff.mp e.symm).resolve_right (pow_ne_zero _ (by norm_num))

variable [Fintype ι] {S} {z y : Option ι → t} {n : ℕ}

/-- Propagate (x ∘ idx) relation by transport of the finite-level lifts in (x ∘ idx)
putative counterexample with independent base coordinates. -/
private lemma propagate (L : Logs S z y n) {J : Type} [Fintype J]
    (i : J → Option ι) (v : J → ℤ)
    (h : ∑ j, (v j : ℂ) * L.L (x ∘ idx) (i j) = 0) {A} (hA : A ∈ ball (x ∘ idx) (S.r n)) :
    ∑ j, (v j : ℂ) * L.L A (i j) = 0 := by
  have han : ContinuousAt (fun B => ∑ j, (v j : ℂ) * L.L B (i j)) A :=
    tendsto_finsetSum _ (fun _ _ => continuousAt_const.mul
      (L.analytic _ _ hA).continuousAt)
  by_contra hn
  obtain ⟨B, ⟨hB, ne⟩, ai⟩ := (mem_closure_iff_nhds.mp (dense A))
    _ (inter_mem (isOpen_ball.mem_nhds hA) (han.eventually_ne hn))
  refine ne (vanishes _ (fun d => ?_))
  obtain ⟨σ, _, eq⟩ := transport L.L y L.analytic (fun _ => L.ex) d hB ai
  have prod (D) :
      exp ((∑ j, (v j : ℂ) * L.L D (i j)) / 2 ^ d) =
        ∏ j, exp (L.L D (i j) / 2 ^ d) ^ v j := by
    simp only [Finset.sum_div, mul_div_assoc, exp_sum, exp_int_mul]
  rw [prod]
  simp_rw [← eq, ← map_zpow₀, ← map_prod, ← prod, h]
  simp

open IntermediateField

private theorem install (grip : Grips S n) (L : Logs S z y n)
    {F : IntermediateField ℚ ℂ} (mem : ∀ i, S.w n (x ∘ idx) i ∈ F)
    {J : Finset ι} {R : ℕ} (p : Plan F (L.L (x ∘ idx)) J R)
    (size : ((Fintype.card ι : ℝ) + 2) * R ≤ cost S n) :
    Nonempty (SheetOrbit S z y n R) := by
  let rel i (f : Option ι → ℂ) :=
    (p.p : ℂ) * f i = ∑ j, (p.W i j : ℂ) * f (col J j)
  have both {A} (hA : A ∈ ball (x ∘ idx) (S.r n)) (i) :
      rel i (L.L A) ∧ rel i (S.w n A ∘ z) := by
    let slot (j : Option (Option J)) := j.elim i (col J)
    let v (j : Option (Option J)) := j.elim (p.p : ℤ) (fun k => -p.W i k)
    have iff (f) : rel i f ↔ ∑ j, (v j : ℂ) * f (slot j) = 0 := by
      rw [Fintype.sum_option]
      simp only [slot, v, Option.elim_none, Option.elim_some, Int.cast_natCast, Int.cast_neg,
        neg_mul, Finset.sum_neg_distrib, ← sub_eq_add_neg, sub_eq_zero]
      rfl
    have h := propagate L slot v ((iff _).mp (p.logs i)) hA
    refine ⟨(iff _).mpr h, (iff _).mpr ?_⟩
    rw [← Int.cast_zero]
    apply grip A hA _ (z ∘ slot) (L.L A ∘ slot) (fun _ => L.close hA _) v _ 0
      (by simp) (h.trans (Int.cast_zero).symm)
    have bound (j) : ‖v j‖ ≤ (R : ℝ) := by
      rcases j with _ | j
      · simpa [v] using p.bound
      · simpa [v, Int.norm_eq_abs] using (Nat.cast_le (α := ℝ)).mpr (p.height i j)
    refine le_trans ((Finset.sum_le_card_nsmul _ _ _ fun j _ => bound j).trans ?_) size
    simp only [Finset.card_univ, Fintype.card_option, Fintype.card_coe, nsmul_eq_mul]
    gcongr
    exact_mod_cast Nat.add_le_add_right J.card_le_univ 2
  refine ⟨J, p.p, p.pos, p.even, p.bound, p.W, p.height, p.pivot, p.offdiag, L.L,
    L.analytic, L.ex, L.period, L.close, fun h i => (both h i).1, fun h i => (both h i).2, ?_⟩
  intro u d
  obtain ⟨σ, hσ⟩ := p.shift u d
  exact ⟨σ.symm.restrictScalars ℚ, fun i => σ.symm.commutes ⟨_, mem i⟩,
    fun i => σ.symm_apply_eq.mpr (hσ i).symm⟩

/-- Every fixed polynomial cost fits within the favorable-scale gap. -/
private theorem subpower_cost (S : Family x idx) (d : ℕ) (u : ℝ) :
    ∀ᶠ n in atTop, u * (((2 * S.H n)^d : ℕ) : ℝ) ≤ cost S n := by
  -- As in Approximation.ScalePacket, here using amp arithmetic.
  let v := S.ξ / (1 + d)
  have hv : 0 < v := div_pos S.hξ.1 (by positivity)
  filter_upwards [S.subpower v hv, S.scales.eventually (amp_large (u * 2^d) v hv)] with n hn h
  rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, mul_pow, ← mul_assoc]
  apply (mul_le_mul h (pow_le_pow_left₀ (by positivity) hn d) (by positivity) amp_nonneg).trans
  change _ * amp _ v ^ d ≤ amp (S.k n) S.ξ
  rw [amp_pow, amp_mul ((by decide : 1 ≤ 2).trans (S.k_large n)),
    ← mul_one_add, div_mul_cancel₀ _ (by positivity)]

private theorem landing (est : Estimates) (S : Family x idx) (z y : Option ι → t)
    (period : x (z none) = (tatePeriod)) (he : ∀ i, exp (x (z i)) = x (y i)) :
    ∃ C : ℕ, ∀ᶠ n in atTop, Nonempty (SheetOrbit S z y n ((2 * S.H n) ^ C)) := by
  obtain ⟨d₀, hd₀⟩ := exists_nat_gt (1 + ‖x‖)
  let d := 1 + Fintype.card t + Fintype.card ι + d₀
  obtain ⟨c, hc⟩ := est.exists_chart m ι
  let D := d * (c + 1) * (2 + Fintype.card (Option ι) + 4)
  refine ⟨D, ?_⟩
  filter_upwards [logarithms S z y period he, eventually_grips S,
    subpower_cost S D (Fintype.card ι + 2)] with n h grip size
  obtain ⟨L⟩ := h
  let F := adjoin ℚ (Set.range (x ∘ idx) ∪ Set.range (S.w n (x ∘ idx)))
  have mem (i) : S.w n (x ∘ idx) i ∈ F := subset_adjoin _ _ (Or.inr ⟨i, rfl⟩)
  have ha : (x ∘ idx) ∈ ball (x ∘ idx) (S.r n) := mem_ball_self (S.sheet n).radius
  have exmem (i) : exp (L.L (x ∘ idx) i) ∈ F := by rw [L.ex ha]; apply mem
  have root := (S.sheet n).sizedRoot ha
  let H := (2 * S.H n)^d
  have pos := S.hH n
  have dbl : 2 ≤ 2 * S.H n := by omega
  have self : 2 * S.H n ≤ H := Nat.le_self_pow (by omega) _
  have rank : (adjoin ℚ (Set.range (x ∘ idx))).relrank F ≤ H :=
    (root_relrank _ root S.indep).trans (by
      rw [← Nat.cast_pow, Nat.cast_le]
      unfold H
      gcongr <;> omega)
  have yroot (i) : SizedRoot (x ∘ idx) H (exp (L.L (x ∘ idx) i)) := by
    rw [L.ex ha]
    exact (root _).mono (by omega)
  obtain ⟨J, chart⟩ := hc H (x ∘ idx) F (fun i => exp (L.L (x ∘ idx) (some i))) (by omega)
    S.indep (adjoin.mono _ _ _ Set.subset_union_left) rank
    (fun _ => exmem _) (fun _ => exp_ne_zero _) (fun _ => yroot _)
  have sq : H ≤ H^(c+1) := Nat.le_self_pow (by omega) _
  have big : d ≤ H := (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left dbl d)
  have bound (i) : ‖L.L (x ∘ idx) i‖ ≤ ((H^(c+1) : ℕ) : ℝ) := by
    apply le_trans (norm_le_norm_add_norm_sub' _ (x (z i)))
    refine le_trans ?_ (hd₀.le.trans (Nat.cast_le.mpr (by omega)))
    rw [← dist_eq_norm_sub, add_comm]
    exact add_le_add ((L.close ha i).trans (err_one S n)) (norm_le_pi_norm x _)
  obtain ⟨p⟩ := plan (chart.weaken (by exact pow_le_pow_right₀ (by omega) (Nat.le_succ c)))
    (L.period ha) exmem bound (J.card_le_univ.trans (by omega)) (by omega)
  unfold D at size ⊢
  rw [pow_mul, pow_mul] at size ⊢
  exact install grip L mem p size

theorem SheetOrbits.of_estimates : Estimates → SheetOrbits :=
  fun he => ⟨fun S => landing he S⟩

end OAI.NumberTheory.Transcendence.Schanuel.Orbit

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Orbit.IntegerBounds
section

-- We use the private large-box integer-polynomial lemmas.

/-!
# Detecting small integers by a large-box test

We work over an integral polynomial ring `ℤ[A]` inside `ℂ`, and
use integrality and an upper bound in a box on images under
automorphisms of `ℂ`. We give a rigidity lemma for elements of
the fraction field: under strong enough bounds (on numerator
and denominator) we get an ordinary integer, with no loss.
The box estimates use outer degree bounds for integral polynomials.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Orbit

open MvPolynomial IntermediateField

variable {m : ℕ}

variable {A : Fin m → ℂ} {R : ℝ}

/-- Algebra structure evaluating at `A`. -/
abbrev action (A : Fin m → ℂ) : Algebra (MvPolynomial (Fin m) ℤ) ℂ :=
  (aeval A).toRingHom.toAlgebra

/-- The integral closure in `ℂ` of the ring of integer polynomials at `A`. -/
def solids (A : Fin m → ℂ) : Subring ℂ :=
  let _ := action A
  (integralClosure (MvPolynomial (Fin m) ℤ) ℂ).toSubring

theorem solid_poly (P : (MvPolynomial (Fin m) ℤ)) : aeval A P ∈ solids A := by
  let _ := action A
  exact (integralClosure (MvPolynomial (Fin m) ℤ) ℂ).algebraMap_mem _

/-- The joint integrality and archimedean test. -/
structure Stone (A : Fin m → ℂ) (R : ℝ) (x : ℂ) (B : ℝ) : Prop where
  solid : x ∈ solids A
  test (σ : Gal(ℂ/ℚ)) (h : ∀ i, ‖σ (A i)‖ ≤ 2 * R) : ‖σ x‖ ≤ B

variable {x : ℂ} {B : ℝ}

theorem Stone.weaken (h : Stone A R x B) {B' : ℝ} (hB : B ≤ B') :
    Stone A R x B' :=
  ⟨h.solid, fun σ hs => (h.test σ hs).trans hB⟩

theorem Stone.pow (h : Stone A R x B) (n : ℕ) :
    Stone A R (x ^ n) (B ^ n) where
  solid := pow_mem h.solid _
  test σ hs := by
    rw [map_pow, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (h.test σ hs) _

theorem stone_of_pow {n : ℕ} (hn : 0 < n) (hB : 0 ≤ B)
    (h : Stone A R (x ^ n) (B ^ n)) : Stone A R x B where
  solid := by
    let _ := action A
    exact IsIntegral.of_pow hn h.solid
  test σ hs := by
    have := h.test σ hs
    rw [map_pow, norm_pow] at this
    exact le_of_pow_le_pow_left₀ hn.ne' hB this

theorem stone_sum {ι : Type} (s : Finset ι) {x : ι → ℂ} {b : ι → ℝ}
    (h : ∀ i ∈ s, Stone A R (x i) (b i)) :
    Stone A R (∑ i ∈ s, x i) (∑ i ∈ s, b i) where
  solid := sum_mem fun i hi => (h i hi).solid
  test σ hs := by
    rw [map_sum]
    exact (norm_sum_le ..).trans (Finset.sum_le_sum fun i hi => (h i hi).test σ hs)

theorem stone_prod {ι : Type} (s : Finset ι) {x : ι → ℂ} {b : ι → ℝ}
    (h : ∀ i ∈ s, Stone A R (x i) (b i)) :
    Stone A R (∏ i ∈ s, x i) (∏ i ∈ s, b i) where
  solid := prod_mem fun i hi => (h i hi).solid
  test σ hs := by
    rw [map_prod, norm_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      fun i hi => (h i hi).test σ hs

theorem aeval_mem (P : (MvPolynomial (Fin m) ℤ)) : aeval A P ∈ (adjoin ℚ (Set.range A)) := by
  induction P using MvPolynomial.induction_on with
  | C n =>
    rw [aeval_C, eq_intCast]
    exact intCast_mem _ _
  | add _ _ hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X _ i hp =>
    rw [map_mul, aeval_X]
    exact mul_mem hp (subset_adjoin _ _ (Set.mem_range_self i))

theorem arch_poly (σ : Gal(ℂ/ℚ)) (P : (MvPolynomial (Fin m) ℤ)) :
    σ (aeval A P) = aeval (σ ∘ A) P :=
  comp_aeval_apply _ (σ.toAlgHom.restrictScalars ℤ) _

theorem Stone.move (h : Stone A R x B) (τ : Gal(ℂ/(adjoin ℚ (Set.range A)))) :
    Stone A R (τ x) B where
  solid := by
    let _ := action A
    let f : ℂ →ₐ[(MvPolynomial (Fin m) ℤ)] ℂ :=
      { τ.toAlgHom.toRingHom with
        commutes' := fun P => τ.commutes ⟨_, aeval_mem P⟩ }
    exact (isIntegral_algHom_iff f f.injective).mpr h.solid
  test σ hs := h.test ((τ.restrictScalars ℚ).trans σ) (by
    intro i
    change ‖σ (τ (A i))‖ ≤ _
    have hi : τ (A i) = A i :=
      τ.commutes ⟨_, subset_adjoin _ _ (Set.mem_range_self i)⟩
    rw [hi]
    exact hs i)

/-! ### Fractions -/

theorem box_inj (hA : AlgebraicIndependent ℚ A) :
    Function.Injective (aeval A : (MvPolynomial (Fin m) ℤ) →ₐ[ℤ] ℂ) :=
  hA.restrictScalars (FaithfulSMul.algebraMap_injective ℤ ℚ)

private theorem fraction (hA : AlgebraicIndependent ℚ A) (hx : x ∈ (adjoin ℚ (Set.range A))) :
    (∃ P Q : (MvPolynomial (Fin m) ℤ), IsRelPrime P Q ∧ Q ≠ 0 ∧ x * aeval A Q = aeval A P) ∧
    (x ∈ solids A → ∃ P : (MvPolynomial (Fin m) ℤ), aeval A P = x) := by
  let _ := action A
  have hi : Function.Injective (algebraMap (MvPolynomial (Fin m) ℤ) ℂ) := box_inj hA
  let f : FractionRing (MvPolynomial (Fin m) ℤ) →ₐ[(MvPolynomial (Fin m) ℤ)] ℂ :=
    { IsFractionRing.lift hi with commutes' := IsFractionRing.lift_algebraMap hi }
  let F : IntermediateField ℚ ℂ := f.toRingHom.fieldRange.toIntermediateField
    (fun q => by rw [eq_ratCast]; exact SubfieldClass.ratCast_mem _ _)
  have h : (adjoin ℚ (Set.range A)) ≤ F := by
    rw [adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact ⟨_, (f.commutes (X i)).trans (aeval_X A i)⟩
  obtain ⟨y, rfl⟩ : ∃ y, f y = x := h hx
  constructor
  · obtain ⟨P, Q, hp, hy⟩ := IsFractionRing.exists_reduced_fraction (MvPolynomial (Fin m) ℤ) y
    refine ⟨P, Q, hp, mem_nonZeroDivisors_iff_ne_zero.mp Q.property, ?_⟩
    have hmul := congrArg f (IsLocalization.mk'_spec (FractionRing (MvPolynomial (Fin m) ℤ)) P Q)
    rw [hy, map_mul, f.commutes, f.commutes] at hmul
    exact hmul
  · intro hy
    have : IsIntegral (MvPolynomial (Fin m) ℤ) y := (isIntegral_algHom_iff f f.injective).mp hy
    obtain ⟨P, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral this
    exact ⟨P, (f.commutes P).symm⟩

open OAI.NumberTheory.Transcendence.PeriodRelations.Specialization.Polydisc Metric Real in
private theorem outer (hA : AlgebraicIndependent ℚ A) (hR : 0 < R) (hB : 0 < B)
    {P : (MvPolynomial (Fin m) ℤ)} (ne : P ≠ 0)
    (test : ∀ σ : Gal(ℂ/ℚ), (∀ i, ‖σ (A i)‖ ≤ 2 * R) → ‖σ (aeval A P)‖ ≤ B) :
    R ^ P.totalDegree ≤ B := by
  rw [← logb_le_logb (b := 2) (by norm_num) (by positivity) hB, logb_pow, mul_comm]
  apply PolynomialGap.outer_degree _ ne
  intro x hx
  rw [rpow_logb zero_lt_two (by norm_num) hB]
  change ‖aeval x P‖ ≤ B
  -- Compare PolynomialGap.point
  have cont : Continuous (fun z : Fin m → ℂ => ‖aeval z P‖) := by
    simpa only [eval_map] using! (map (algebraMap ℤ ℂ) P).continuous_eval.norm
  have op : IsOpen (ball 0 (2 * R) ∩ {z : Fin m → ℂ | B < ‖aeval z P‖}) :=
    isOpen_ball.inter (isOpen_lt continuous_const cont)
  have hd : dist x 0 ≤ R :=
    (dist_pi_le_iff hR.le).mpr fun i => by
      rw [dist_eq_norm, ← rpow_logb zero_lt_two (by norm_num) hR]
      exact hx i
  by_contra! hb
  have h2 : 0 < 2 * R := by positivity
  obtain ⟨y, ⟨hy, hb⟩, ind⟩ := PolynomialGap.dense.inter_open_nonempty _ op
    ⟨x, Metric.mem_ball.mpr (hd.trans_lt (by linarith only [hR] : R < 2 * R)), hb⟩
  obtain ⟨σ, hσ⟩ := Fields.exists_auto_ai hA ind
  obtain rfl : σ ∘ A = y := funext hσ
  change B < ‖aeval (σ ∘ A) P‖ at hb
  rw [← arch_poly] at hb
  exact hb.not_ge (test σ fun i => by
    simpa using (dist_pi_le_iff h2.le).mp (mem_ball.mp hy).le i)

private theorem tdPow {P : (MvPolynomial (Fin m) ℤ)} (hp : P ≠ 0) (n : ℕ) :
    (P ^ n).totalDegree = n * P.totalDegree := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, totalDegree_mul_of_isDomain (pow_ne_zero _ hp) hp, ih, Nat.succ_mul]

/-- A high-power divisor of a small polynomial must be a small integer. -/
private theorem divisor (hA : AlgebraicIndependent ℚ A) (hR : 1 ≤ R)
    (hB : 0 < B) (small : B < R) {n : ℕ} (hn : 0 < n)
    {P D : (MvPolynomial (Fin m) ℤ)} (dvd : P ^ n ∣ D)
    {y : ℂ} (ne : y ≠ 0) (h : Stone A R y B) (hd : aeval A D = y ^ n) :
    ∃ c : ℤ, aeval A P = c ∧ c ≠ 0 ∧ |(c : ℝ)| ≤ B := by
  have dn : D ≠ 0 := by
    rintro rfl
    rw [map_zero] at hd
    exact pow_ne_zero _ ne hd.symm
  have htest : Stone A R (aeval A D) (B ^ n) := hd.symm ▸ h.pow n
  have hr : 0 < R := by positivity
  have dl : D.totalDegree < n := by
    by_contra! ge
    exact (pow_lt_pow_left₀ small hB.le hn.ne').not_ge
      ((pow_le_pow_right₀ hR ge).trans (outer hA hr (by positivity) dn htest.test))
  obtain ⟨U, rfl⟩ := dvd
  have ⟨pn, un⟩ := mul_ne_zero_iff.mp dn
  have hp : P ≠ 0 := fun h => pn (by rw [h, zero_pow hn.ne'])
  rw [totalDegree_mul_of_isDomain pn un, tdPow hp] at dl
  have deg : P.totalDegree = 0 := by
    by_contra h
    have := Nat.le_mul_of_pos_right n (Nat.pos_of_ne_zero h)
    omega
  obtain ⟨c, rfl⟩ : ∃ c, P = C c := ⟨_, totalDegree_eq_zero_iff_eq_C.mp deg⟩
  have hc : c ≠ 0 := fun h => hp (by rw [h, map_zero])
  refine ⟨c, by simp, hc, ?_⟩
  have hcp : 0 < |(c : ℝ)| ^ n := by positivity
  have hu : R ^ U.totalDegree ≤ B ^ n / |(c : ℝ)| ^ n := by
    refine outer hA hr (by positivity) un fun σ hs => (le_div_iff₀' hcp).mpr ?_
    simpa [aeval_C] using htest.test σ hs
  have := (le_div_iff₀ hcp).mp ((one_le_pow₀ hR).trans hu)
  rw [one_mul] at this
  exact le_of_pow_le_pow_left₀ hn.ne' hB.le this

/-- A small quotient lying in the rational function field, with very small
denominator which becomes rational over the coordinates upon taking a power,
is a small integer. -/
theorem window (hA : AlgebraicIndependent ℚ A) (hR : 2 ≤ R)
    (hB : 0 < B) (small : B < R) (hx : x ∈ (adjoin ℚ (Set.range A)))
    {δ : ℂ} (ne : δ ≠ 0) {n : ℕ} (hn : 0 < n) (mem : δ ^ n ∈ (adjoin ℚ (Set.range A)))
    (little : Stone A R δ (3 / 2)) (h : Stone A R (δ * x) B) :
    ∃ c : ℤ, x = c ∧ |(c : ℝ)| ≤ B := by
  by_cases z : x = 0
  · exact ⟨0, by simp [z], by simpa using hB.le⟩
  obtain ⟨P, Q, rel, -, hp⟩ := (fraction hA hx).1
  obtain ⟨D, hd⟩ := (fraction hA mem).2 (little.pow n).solid
  have mem' : (δ * x) ^ n ∈ (adjoin ℚ (Set.range A)) := by rw [mul_pow]; exact mul_mem mem (pow_mem hx n)
  obtain ⟨N, hN⟩ := (fraction hA mem').2 (h.pow n).solid
  have eq : P ^ n * D = Q ^ n * N := by
    apply box_inj hA
    rw [map_mul, map_pow, map_mul, map_pow, hd, hN, ← hp]
    ring
  have rel' : IsRelPrime (P ^ n) (Q ^ n) := rel.pow
  have dvd : P ^ n ∣ N := rel'.dvd_of_dvd_mul_left (by rw [← eq]; exact dvd_mul_right ..)
  have dvd' : Q ^ n ∣ D := rel'.symm.dvd_of_dvd_mul_left (by rw [eq]; exact dvd_mul_right ..)
  have hr : 1 ≤ R := by linarith
  obtain ⟨p, hp', -, bp⟩ := divisor hA hr hB small hn dvd (mul_ne_zero ne z) h hN
  obtain ⟨q, hq, nz, bq⟩ := divisor hA hr (by norm_num) (by linarith) hn dvd' ne little hd
  have b : |q| < 2 := by exact_mod_cast bq.trans_lt (show (3 / 2 : ℝ) < 2 by norm_num)
  rw [hp', hq] at hp
  rw [abs_lt] at b
  rcases (by omega : q = 1 ∨ q = -1) with rfl | rfl
  · exact ⟨p, by simpa using hp, bp⟩
  · exact ⟨-p, by simpa using congrArg Neg.neg hp, by simpa using bp⟩

end OAI.NumberTheory.Transcendence.Schanuel.Orbit

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Orbit.Lehmer
section

/-!
# An elementary Lehmer-type estimate

Over `ℚ(A)` with independent parameters, let `x` be nonzero
in a field extension of degree at most `H`. We'll see `x` must
have finite order under the following hypothesis.

There is a nonzero denominator `δ`, itself a radical over `ℚ(A)`.
Not only are `δ` and `δ * x` integral (over `ℤ[A]`), but through
a large range of powers they remain small (≤ 3/2) when tested by
automorphisms moving `A` into a box of radius comparable to `H`.

For these powers, we show that the trace of `x ^ j` (sum of the
powers of all conjugates of `x`) is an integer of size at most
`2 * H`, using `window`. By Frobenius the traces at `j` and `j * p`
for a suitable prime `p` are equal modulo `p` (here the denominator
needs care; again we use `window`). Since small, they are equal.
Interpolation then finishes the argument.

See `torsion`. We then bound the order by `order_bound`.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Orbit

open IntermediateField Finset

variable {s : Finset ℂ} {m H p n : ℕ}

/-- If the power sums agree on `s` and its image (with multiplicities),
through enough degrees, then the map lands in `s`. -/
private theorem permutes (f : ℂ → ℂ)
    (h : ∀ k ≤ 2 * s.card, ∑ v ∈ s, v ^ k = ∑ v ∈ s, f v ^ k) :
    ∀ v ∈ s, f v ∈ s := by
  classical
  have interp (t : Finset ℂ) (k : ℕ) (hk : k + t.card ≤ 2 * s.card) :
      ∑ v ∈ s, v ^ k * ∏ z ∈ t, (v - z) =
        ∑ v ∈ s, f v ^ k * ∏ z ∈ t, (f v - z) := by
    induction t using Finset.induction_on generalizing k with
    | empty => simpa using h k (by simpa using hk)
    | @insert z t hz ih =>
      rw [card_insert_of_notMem hz] at hk
      have eq (a b : ℂ) :
          a ^ k * ((a - z) * b) = a ^ (k + 1) * b - z * (a ^ k * b) := by ring
      simp only [prod_insert hz, eq, sum_sub_distrib, ← Finset.mul_sum]
      rw [ih (k + 1) (by omega), ih k (by omega)]
  have sub : s ⊆ s.image f := by
    intro v hv
    by_contra hnot
    let t := s.erase v ∪ s.image f
    have ht := interp t 0 (by
      rw [zero_add, two_mul]
      exact (card_union_le ..).trans (Nat.add_le_add (card_erase_le ..) card_image_le))
    simp only [pow_zero, one_mul] at ht
    have zero (w : ℂ) (hw : w ∈ t) : ∏ z ∈ t, (w - z) = 0 :=
      prod_eq_zero hw (sub_self _)
    rw [sum_eq_single_of_mem v hv (fun w hw hne =>
      zero _ (mem_union_left _ (mem_erase.mpr ⟨hne, hw⟩))),
      sum_eq_zero (fun w hw => zero _ (mem_union_right _ (mem_image_of_mem _ hw)))] at ht
    obtain ⟨z, hz, h⟩ := prod_eq_zero_iff.mp ht
    obtain rfl := sub_eq_zero.mp h
    exact (show v ∉ t by simp [t, hnot]) hz
  intro v hv
  exact (eq_of_subset_of_card_le sub card_image_le).symm ▸ mem_image_of_mem f hv

private theorem torsion_of_trace {x : ℂ} (hx : x ∈ s) (nz : x ≠ 0) (hp : 1 < p)
    (h : ∀ k ≤ 2 * s.card, ∑ v ∈ s, v ^ k = ∑ v ∈ s, v ^ (k * p)) :
    IsOfFinOrder x := by
  have powmem (k : ℕ) : x ^ (p ^ k) ∈ s := by
    induction k with
    | zero => simpa
    | succ k ih =>
      rw [pow_succ, pow_mul]
      refine permutes (· ^ p) (fun k hk => ?_) _ ih
      simp only [h k hk, pow_mul']
  obtain ⟨i, j, hij, heq⟩ := s.finite_toSet.exists_lt_map_eq_of_forall_mem powmem
  have lt := pow_right_strictMono₀ hp hij
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨_, Nat.sub_pos_of_lt lt, ?_⟩
  rw [pow_sub₀ _ nz lt.le, heq, mul_inv_cancel₀ (pow_ne_zero _ nz)]

/-- Frobenius calculation in a subring. -/
private theorem frob_sum (S : Subring ℂ) (hp : p.Prime)
    {f : ℂ → ℂ} (hf : ∀ v ∈ s, f v ∈ S) :
    ((∑ v ∈ s, f v) ^ p - ∑ v ∈ s, f v ^ p) / p ∈ S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hp.ne_zero]
  | @insert v s hv ih =>
    have hs (w : ℂ) (hw : w ∈ s) := hf w (mem_insert_of_mem hw)
    let a : S := ⟨_, hf v (mem_insert_self ..)⟩
    let b : S := ⟨_, sum_mem hs⟩
    obtain ⟨r, hr⟩ := (Commute.all a b).exists_add_pow_prime_eq hp
    have := congrArg S.subtype hr
    simp only [map_add, map_mul, map_pow, map_natCast] at this
    rw [sum_insert hv, sum_insert hv]
    change (((a : ℂ) + b) ^ p - ((a : ℂ) ^ p + ∑ v ∈ s, f v ^ p)) / p ∈ S
    have hdiv (x y z t : ℂ) :
        (x + y + p * t - (x + z)) / p = (y - z) / p + t := by
      have : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
      field_simp; ring
    simp only [Subring.coe_subtype, mul_assoc] at this
    rw [this, hdiv]
    exact add_mem (ih hs) (mul_mem a.property (mul_mem b.property r.property))

private theorem fixed_difference (S : Subring ℂ) (hp : p.Prime) (k : ℕ)
    {d : ℂ} (hd : d ∈ S) (hf : ∀ v ∈ s, d * v ^ k ∈ S)
    {a b : ℤ} (ha : ∑ v ∈ s, v ^ k = a) (hb : ∑ v ∈ s, v ^ (k * p) = b) :
    d ^ p * (((a : ℂ) - b) / p) ∈ S := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨c, hc⟩ : (p : ℤ) ∣ a ^ p - a := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp
  have e : ((a : ℂ) ^ p - a) / p = c := by
    rw [div_eq_iff (by exact_mod_cast hp.ne_zero), mul_comm]
    exact_mod_cast hc
  have h := frob_sum S hp hf
  simp only [mul_pow, ← pow_mul, ← Finset.mul_sum, ha, hb, ← mul_sub,
    mul_div_assoc] at h
  rw [show (a : ℂ) - b = (a ^ p - b) - (a ^ p - a) by ring, sub_div, mul_sub, e]
  exact sub_mem h (mul_mem (pow_mem hd _) (intCast_mem ..))

variable {A : Fin m → ℂ} {δ x : ℂ} {F : IntermediateField ℚ ℂ}

private theorem conjugates (le : (adjoin ℚ (Set.range A)) ≤ F) (rk : ((adjoin ℚ (Set.range A))).relrank F ≤ H) (hx : x ∈ F) :
    ∃ s : Finset ℂ, s.card ≤ H ∧ ∀ v, v ∈ s ↔ ∃ σ : Gal(ℂ/(adjoin ℚ (Set.range A))), σ x = v := by
  let S := Set.range fun σ : Gal(ℂ/(adjoin ℚ (Set.range A))) => σ x
  have bd (s : Finset ℂ) (hs : (s : Set ℂ) ⊆ S) : s.card ≤ H := by
    by_contra! h
    rw [← Fintype.card_coe] at h
    choose σ hσ using fun v : s => hs v.property
    obtain ⟨i, j, ne, eq⟩ := collision le rk h σ
    exact ne (Subtype.ext (by rw [← hσ, ← hσ]; exact eq x hx))
  have sf : S.Finite := by
    by_contra hi
    obtain ⟨s, hs, cs⟩ := Set.Infinite.exists_subset_card_eq hi (H + 1)
    exact (Nat.not_succ_le_self _) (cs ▸ bd s hs)
  exact ⟨sf.toFinset, bd _ (by simp), fun v => sf.mem_toFinset⟩

private theorem orbit_trace (hs : ∀ v, v ∈ s ↔ ∃ σ : Gal(ℂ/(adjoin ℚ (Set.range A))), σ x = v) (j : ℕ) :
    ∑ v ∈ s, v ^ j ∈ (adjoin ℚ (Set.range A)) := by
  classical
  apply (Fields.fixed_iff_mem ..).mp
  intro σ
  have sub : s.image (σ : ℂ → ℂ) ⊆ s := by
    intro v hv
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
    obtain ⟨τ, rfl⟩ := (hs w).mp hw
    exact (hs _).mpr ⟨τ.trans σ, rfl⟩
  conv_rhs =>
    rw [← eq_of_subset_of_card_le sub (by rw [card_image_of_injective _ σ.injective]),
      sum_image σ.injective.injOn]
  simp

/-- An arithmetic rigidity consequence of `window`. -/
private theorem difference_eq (hH : 2 ≤ H) (hA : AlgebraicIndependent ℚ A)
    (hn : 0 < n) (ne : δ ≠ 0) (mem : δ ^ n ∈ (adjoin ℚ (Set.range A)))
    (little : Stone A ((8 * (H : ℝ))) δ (3 / 2))
    {a b : ℤ} (sa : |(a : ℝ)| ≤ 2 * H) (sb : |(b : ℝ)| ≤ 2 * H) (hp : 8 * H < p)
    (solid : δ * (((a : ℂ) - b) / p) ∈ solids A) :
    (a : ℂ) = b := by
  have h2 : 2 ≤ ((8 * (H : ℝ))) := by
    have : 2 ≤ (H : ℝ) := by exact_mod_cast hH
    linarith
  have hp' : ((8 * (H : ℝ))) < p := by exact_mod_cast hp
  have pp : 0 < (p : ℝ) := by linarith
  have small : Stone A ((8 * (H : ℝ))) (δ * (((a : ℂ) - b) / p)) (3 / 4) := by
    refine ⟨solid, fun σ hs => ?_⟩
    rw [map_mul, norm_mul, map_div₀, map_sub, map_intCast, map_intCast, map_natCast,
      norm_div, Complex.norm_natCast]
    rw [show (3 : ℝ) / 4 = 3 / 2 * (1 / 2) by norm_num]
    refine mul_le_mul (little.test σ hs) ?_ (by positivity) (by norm_num)
    rw [div_le_iff₀ pp]
    apply (norm_sub_le ..).trans
    simpa using (add_le_add sa sb).trans (by linarith : _ ≤ 1 / 2 * (p : ℝ))
  obtain ⟨c, eq, bd⟩ := window (B := 3 / 4) (x := ((a : ℂ) - b) / p) hA h2 (by norm_num) (by linarith)
    (((adjoin ℚ (Set.range A))).div_mem (sub_mem (intCast_mem ..) (intCast_mem ..)) (IntermediateField.natCast_mem ..))
    ne hn mem little small
  have c1 : |c| < 1 := by exact_mod_cast bd.trans_lt (by norm_num : (3 : ℝ) / 4 < 1)
  rw [abs_lt] at c1
  rw [div_eq_iff (by exact_mod_cast pp.ne'), show c = 0 by omega, Int.cast_zero,
    zero_mul] at eq
  exact sub_eq_zero.mp eq

/-- Lehmer-type estimate using tests in one large box. -/
theorem torsion (hH : 2 ≤ H) (hA : AlgebraicIndependent ℚ A)
    (le : (adjoin ℚ (Set.range A)) ≤ F) (rk : ((adjoin ℚ (Set.range A))).relrank F ≤ H) (hx : x ∈ F) (nz : x ≠ 0)
    (hn : 0 < n) (ne : δ ≠ 0) (mem : δ ^ n ∈ (adjoin ℚ (Set.range A)))
    (little : ∀ j ≤ ((32 * H ^ 2)), Stone A ((8 * (H : ℝ))) (δ ^ j) (3 / 2))
    (small : ∀ j ≤ ((32 * H ^ 2)), Stone A ((8 * (H : ℝ))) ((δ * x) ^ j) (3 / 2)) :
    IsOfFinOrder x := by
  have pos : 0 < H := by omega
  have rh : 2 ≤ (H : ℝ) := by exact_mod_cast hH
  have mem' (j : ℕ) : (δ ^ j) ^ n ∈ (adjoin ℚ (Set.range A)) := by rw [pow_right_comm]; exact pow_mem mem j
  obtain ⟨s, cs, hs⟩ := conjugates le rk hx
  have conj (j : ℕ) (hj : j ≤ ((32 * H ^ 2))) (v : ℂ) (hv : v ∈ s) :
      Stone A ((8 * (H : ℝ))) (δ ^ j * v ^ j) (3 / 2) := by
    obtain ⟨τ, rfl⟩ := (hs v).mp hv
    apply stone_of_pow hn (by norm_num)
    have h := ((small j hj).pow n).move τ
    have fix : τ ((δ ^ j) ^ n) = (δ ^ j) ^ n := τ.commutes ⟨_, mem' j⟩
    rwa [mul_pow, mul_pow, map_mul, fix, map_pow, map_pow, ← mul_pow] at h
  have trace_int (j : ℕ) (hj : j ≤ ((32 * H ^ 2))) :
      ∃ a : ℤ, ∑ v ∈ s, v ^ j = a ∧ |(a : ℝ)| ≤ 2 * H := by
    apply window hA (by linarith) (by positivity) (by linarith) (orbit_trace hs j)
      (pow_ne_zero _ ne) hn (mem' j) (little j hj)
    rw [Finset.mul_sum]
    refine (stone_sum s (conj j hj)).weaken ?_
    rw [sum_const, nsmul_eq_mul]
    have : (s.card : ℝ) ≤ H := by exact_mod_cast cs
    linarith
  obtain ⟨p, prime, hp, hp'⟩ := Nat.exists_prime_lt_and_le_two_mul (8 * H) (by positivity)
  refine torsion_of_trace ((hs x).mpr ⟨1, rfl⟩) nz prime.one_lt fun k hk => ?_
  have hkp : k * p ≤ ((32 * H ^ 2)) := by
    apply (Nat.mul_le_mul (hk.trans (Nat.mul_le_mul_left _ cs)) hp').trans
    exact le_of_eq (by ring)
  have hk' : k ≤ ((32 * H ^ 2)) := (Nat.le_mul_of_pos_right k prime.pos).trans hkp
  obtain ⟨a, ha, sa⟩ := trace_int _ hk'
  obtain ⟨b, hb, sb⟩ := trace_int _ hkp
  rw [ha, hb]
  apply difference_eq hH hA hn (pow_ne_zero _ ne) (mem' _) (little _ hkp) sa sb hp
  rw [pow_mul]
  exact fixed_difference _ prime k (little _ hk').solid
    (fun v hv => (conj k hk' v hv).solid) ha hb

end OAI.NumberTheory.Transcendence.Schanuel.Orbit

/-!
## Large-box bounds from small equations

We verify the hypotheses of `torsion` upon extracting a radical with
sufficiently small fractional exponents, by elementary polynomial estimates.
-/

namespace OAI.NumberTheory.Transcendence.Schanuel.Orbit

open MvPolynomial IntermediateField Real
open Arith Arith.Elim

variable {m H : ℕ} {A : Fin m → ℂ} {z : ℂ}

-- Compare Arith.norm_aeval_le.
private theorem polynomial {P : (MvPolynomial (Fin m) ℤ)} (hp : IntMvSize H H P) :
    Stone A ((8 * (H : ℝ))) (aeval A P) (exp ((m + 16 * H) * H + H)) where
  solid := solid_poly _
  test σ hs := by
    rw [arch_poly]
    have hc : 0 ≤ 16 * (H : ℝ) := by positivity
    have hx (i : Fin m) : ‖(σ ∘ A) i‖ ≤ exp (16 * H) :=
      (hs i).trans (by linarith [add_one_le_exp (16 * H)])
    have hi (a : ℤ) : ‖algebraMap ℤ ℂ a‖ ≤ ‖a‖ := by simpa using norm_zsmul_le a (1 : ℂ)
    refine (norm_eval₂Hom_le_pow hi (one_le_exp hc) hx P).trans ?_
    rw [add_mul, add_right_comm, exp_add]
    refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
    · rw [norm_eq_sum, exp_add]
      refine (Finset.sum_le_card_nsmul _ _ _ (fun i _ => hp.coeff i)).trans ?_
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by simpa using card_support_exp hp.deg) (exp_pos _).le
    · rw [← exp_nat_mul, mul_comm (16 * _), exp_le_exp]
      exact mul_le_mul_of_nonneg_right hp.deg hc

private def Paid (A : Fin m → ℂ) (H : ℕ) (z : ℂ) (b : ℕ) : Prop :=
  ∃ d : ℂ, d ≠ 0 ∧ d ∈ adjoin ℚ (Set.range A) ∧
    Stone A (8 * H) d (exp b) ∧ Stone A (8 * H) (d * z) (exp b)

private theorem paid_pow {b : ℕ} (h : Paid A H z b) (k : ℕ) :
    Paid A H (z ^ k) (k * b) := by
  obtain ⟨d, ne, mem, hd, hz⟩ := h
  refine ⟨d ^ k, pow_ne_zero _ ne, pow_mem mem _, ?_⟩
  rw [Nat.cast_mul, exp_nat_mul, ← mul_pow]
  exact ⟨hd.pow k, hz.pow k⟩

private theorem paid_prod {I : Type} [Fintype I] {z : I → ℂ} {b : I → ℕ}
    (h : ∀ i, Paid A H (z i) (b i)) : Paid A H (∏ i, z i) (∑ i, b i) := by
  unfold Paid at h
  choose d ne mem hd hz using h
  refine ⟨∏ i, d i, Finset.prod_ne_zero_iff.mpr fun i _ => ne i,
    prod_mem fun i _ => mem i, ?_⟩
  rw [Nat.cast_sum, exp_sum, ← Finset.prod_mul_distrib]
  exact ⟨stone_prod _ fun i _ => hd i, stone_prod _ fun i _ => hz i⟩

private theorem paid_root (hH : 2 ≤ H) (hA : AlgebraicIndependent ℚ A)
    {P : Polynomial (MvPolynomial (Fin m) ℤ)} (ne : P ≠ 0) (coeffs : ∀ j, IntMvSize H H (P.coeff j))
    (hz : P.eval₂ (AlgHom.toRingHom (aeval A : (MvPolynomial (Fin m) ℤ) →ₐ[ℤ] ℂ)) z = 0) : Paid A H z (((m + 18) * H ^ 2 : ℕ)) := by
  let B := exp ((m + 16 * H) * H + H)
  have bpos : 0 < B := exp_pos _
  have save : 2 * B ≤ exp (((m + 18) * H ^ 2 : ℕ)) := by
    apply (mul_le_mul_of_nonneg_right (show 2 ≤ exp 1 by linarith [add_one_le_exp 1])
      bpos.le).trans
    unfold B
    rw [← exp_add, exp_le_exp]
    have h : (2 : ℝ) ≤ H := by exact_mod_cast hH
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m)
      (show 0 ≤ (H : ℝ) ^ 2 - H by nlinarith)]
  let d := (AlgHom.toRingHom (aeval A : (MvPolynomial (Fin m) ℤ) →ₐ[ℤ] ℂ)) P.leadingCoeff
  have hd : d ≠ 0 := (map_ne_zero_iff _ (box_inj hA)).mpr
    (Polynomial.leadingCoeff_ne_zero.mpr ne)
  have ds : Stone A ((8 * (H : ℝ))) d B := polynomial (coeffs P.natDegree)
  refine ⟨d, hd, aeval_mem _, ds.weaken (by linarith),
    ((AlgHom.toRingHom (aeval A : (MvPolynomial (Fin m) ℤ) →ₐ[ℤ] ℂ))).isIntegralElem_leadingCoeff_mul P z hz, fun σ hs => ?_⟩
  let g := σ.toAlgHom.toRingHom
  let Q := (P.map (AlgHom.toRingHom (aeval A : (MvPolynomial (Fin m) ℤ) →ₐ[ℤ] ℂ))).map g
  have lc : Q.leadingCoeff = σ d := by
    unfold Q
    rw [Polynomial.leadingCoeff_map_of_injective g.injective,
      Polynomial.leadingCoeff_map_of_injective (show Function.Injective (AlgHom.toRingHom (aeval A : (MvPolynomial (Fin m) ℤ) →ₐ[ℤ] ℂ)) from box_inj hA)]
    rfl
  have qn : Q ≠ 0 := Polynomial.leadingCoeff_ne_zero.mp (lc.symm ▸ (map_ne_zero σ).mpr hd)
  have pos : 0 < ‖σ d‖ := norm_pos_iff.mpr ((map_ne_zero σ).mpr hd)
  rw [map_mul, norm_mul]
  refine le_trans ((le_div_iff₀' pos).mp ?_) save
  rw [mul_div_assoc]
  have root : (P.map (AlgHom.toRingHom (aeval A : (MvPolynomial (Fin m) ℤ) →ₐ[ℤ] ℂ))).IsRoot z := by rwa [Polynomial.IsRoot, Polynomial.eval_map]
  refine norm_root_le qn (root.map g) fun i => ?_
  rw [lc, div_mul_cancel₀ _ pos.ne']
  unfold Q
  rw [Polynomial.coeff_map, Polynomial.coeff_map]
  exact (polynomial (coeffs i)).test σ hs

private theorem paid_zpow (hH : 2 ≤ H) (hA : AlgebraicIndependent ℚ A)
    (nz : z ≠ 0) (hz : PolynomialGap.SizedRoot A H z) (e : ℤ) :
    Paid A H (z ^ e) (e.natAbs * (((m + 18) * H ^ 2 : ℕ))) := by
  obtain ⟨P, hd, hc, pn, ev⟩ := hz
  let Q := optionEquivLeft ℤ _ P
  have ne : Q ≠ 0 := by simpa [Q] using pn
  have coeffs (j) : IntMvSize H H (Q.coeff j) :=
    IntMvSize.optionCoeff ⟨by exact_mod_cast hd, hc⟩ _
  have root : Q.eval₂ (AlgHom.toRingHom (aeval A : (MvPolynomial (Fin m) ℤ) →ₐ[ℤ] ℂ)) z = 0 := by
    rw [← Polynomial.eval_map]
    unfold Q
    rwa [← atTuple_eq_map, eval_atTuple]
  cases e with
  | ofNat k => exact paid_pow (paid_root hH hA ne coeffs root) k
  | negSucc k =>
    rw [zpow_negSucc, ← inv_pow]
    refine paid_pow (paid_root hH hA (mt Polynomial.reverse_eq_zero.mp ne)
      (fun j => by rw [Polynomial.coeff_reverse]; exact coeffs _) ?_) (k + 1)
    let _ := invertibleOfNonzero nz
    rw [← invOf_eq_inv]
    exact (Polynomial.eval₂_reverse_eq_zero_iff (AlgHom.toRingHom (aeval A : (MvPolynomial (Fin m) ℤ) →ₐ[ℤ] ℂ)) z Q).mpr root

private theorem cheap {b n : ℕ} (hn : 0 < n)
    (hz : Stone A ((8 * (H : ℝ))) (z ^ n) (exp b)) (hb : 3 * ((32 * H ^ 2)) * b ≤ n) (j : ℕ) (hj : j ≤ ((32 * H ^ 2))) :
    Stone A ((8 * (H : ℝ))) (z ^ j) (3 / 2) := by
  apply stone_of_pow hn (by norm_num)
  rw [pow_right_comm]
  apply (hz.pow j).weaken
  have loglb : (1 : ℝ) / 3 ≤ log (3 / 2) := by
    have := log_le_sub_one_of_pos (show 0 < (3 / 2 : ℝ)⁻¹ by norm_num)
    rw [log_inv] at this
    norm_num at this ⊢
    linarith
  have hj' : 3 * j * (b : ℝ) ≤ n := by
    exact_mod_cast (Nat.mul_le_mul_right b (Nat.mul_le_mul_left 3 hj)).trans hb
  rw [← exp_nat_mul, ← le_log_iff_exp_le (by positivity), log_pow]
  exact le_trans (by linarith) (mul_le_mul_of_nonneg_left loglb (Nat.cast_nonneg n))

private theorem small_sum {I : Type} [Fintype I] {s C n : ℕ} (hH : 2 ≤ H)
    (hc : (s + 1) * 3 * 32 * (m + 18) ≤ 2 ^ C)
    (hs : Fintype.card I ≤ s) {e : I → ℤ}
    (he : ∀ i, (e i).natAbs * H ^ (C + 4) < n) :
    3 * ((32 * H ^ 2)) * ∑ i, (e i).natAbs * (((m + 18) * H ^ 2 : ℕ)) ≤ n := by
  have bd : (s + 1) * (3 * ((32 * H ^ 2))) * (((m + 18) * H ^ 2 : ℕ)) ≤ H ^ (C + 4) := by
    rw [pow_add]
    exact le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_right (H ^ 4)
      (hc.trans (Nat.pow_le_pow_left hH C)))
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos s)
  rw [← mul_assoc, Finset.mul_sum]
  calc
    _ ≤ ∑ _ : I, n := Finset.sum_le_sum fun i _ => by
      rw [mul_left_comm _ (e i).natAbs]
      exact (Nat.mul_le_mul_left _ bd).trans (he i).le
    _ ≤ _ := by simpa using Nat.mul_le_mul_right n (Nat.le_succ_of_le hs)

theorem Separation.of_estimates : Separation := by
  intro m s
  obtain ⟨C, hc⟩ := pow_unbounded_of_one_lt ((s + 1) * 3 * 32 * (m + 18))
    (by decide : 1 < 2)
  refine ⟨C + 4, fun H A F hH hA le rk I _ hs y ym yn ys =>
    ⟨by positivity, ym, yn, ?_⟩⟩
  intro x n hx hn e he hb
  have nz : x ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.ne'] at he
    exact (Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (yn i)) he.symm
  obtain ⟨d, ne, mem, hd, hd'⟩ :=
    paid_prod fun i => paid_zpow hH hA (yn i) (ys i) (e i)
  obtain ⟨δ, rfl⟩ := IsAlgClosed.exists_pow_nat_eq d hn
  rw [← he, ← mul_pow] at hd'
  have dn : δ ≠ 0 := fun h => ne (by rw [h, zero_pow hn.ne'])
  have low := small_sum hH hc.le hs hb
  have fin := torsion hH hA le rk hx nz hn dn mem (cheap hn hd low) (cheap hn hd' low)
  refine ⟨_, fin.orderOf_pos, (order_bound hA le rk hx fin).trans ?_, pow_orderOf_eq_one x⟩
  exact (Nat.mul_le_mul_right _ hH).trans
    ((pow_succ' H 2).symm.le.trans (Nat.pow_le_pow_right (by omega) (by omega)))

end OAI.NumberTheory.Transcendence.Schanuel.Orbit

end
end
