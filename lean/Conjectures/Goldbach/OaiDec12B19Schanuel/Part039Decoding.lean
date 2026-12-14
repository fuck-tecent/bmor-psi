import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part021ThetaNorm
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part033TailLimit
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part036Transfer

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.Analysis.FiniteMean
section

/-!
# Finite complex means and mean squares

The uniform mean and mean square are independent of the choice of a
`Fintype` instance. Centering a vector subtracts the squared norm of its
mean from the mean square. On a product, adding two vectors in disjoint
coordinates adds their mean squares when the second vector has mean zero.
-/

section
noncomputable section

namespace OAI.Analysis.FiniteMean

open scoped BigOperators RealInnerProductSpace

variable {X Y : Type*}

def mean (q : X → ℂ) : ℂ :=
  (Nat.card X : ℂ)⁻¹ * ∑' x, q x

def meanSq (q : X → ℂ) : ℝ :=
  (Nat.card X : ℝ)⁻¹ * ∑' x, ‖q x‖ ^ 2

theorem mean_eq [Fintype X] (q : X → ℂ) :
    mean q = 𝔼 x, q x := by
  simp [mean, tsum_fintype, Finset.expect, NNRat.smul_def, Nat.card_eq_fintype_card]

theorem meanSq_eq [Fintype X] (q : X → ℂ) :
    meanSq q = 𝔼 x, ‖q x‖ ^ 2 := by
  simp [meanSq, tsum_fintype, Finset.expect, NNRat.smul_def, Nat.card_eq_fintype_card]

theorem mean_equiv (e : X ≃ Y) (q : Y → ℂ) :
    mean (fun x => q (e x)) = mean q := by
  rw [mean, mean, Nat.card_congr e, e.tsum_eq q]

theorem meanSq_equiv (e : X ≃ Y) (q : Y → ℂ) :
    meanSq (fun x => q (e x)) = meanSq q := by
  rw [meanSq, meanSq, Nat.card_congr e, e.tsum_eq (fun y => ‖q y‖ ^ 2)]

theorem meanSq_nonneg (q : X → ℂ) : 0 ≤ meanSq q := by
  unfold meanSq
  positivity

theorem mean_zero : mean (fun _ : X => 0) = 0 := by simp [mean]
theorem meanSq_zero : meanSq (fun _ : X => 0) = 0 := by simp [meanSq]

theorem mean_neg (q : X → ℂ) : mean (fun x => -q x) = -mean q := by
  rw [mean, mean, tsum_neg, mul_neg]

theorem meanSq_neg (q : X → ℂ) : meanSq (fun x => -q x) = meanSq q := by simp [meanSq]

theorem mean_mul (a : ℂ) (q : X → ℂ) :
    mean (fun x => a * q x) = a * mean q := by
  rw [mean, mean, tsum_mul_left, mul_left_comm]

theorem meanSq_mul (a : ℂ) (q : X → ℂ) :
    meanSq (fun x => a * q x) = ‖a‖ ^ 2 * meanSq q := by
  simp only [meanSq, norm_mul, mul_pow, tsum_mul_left]
  ring

variable [Finite X] [Finite Y]

theorem analytic_mean {s : Set ℂ} {q : ℂ → X → ℂ}
    (h : ∀ i, AnalyticOnNhd ℂ (fun z => q z i) s) :
    AnalyticOnNhd ℂ (fun z => mean (q z)) s := by
  let := Fintype.ofFinite X
  simp only [mean, tsum_fintype]
  exact analyticOnNhd_const.mul (Finset.analyticOnNhd_fun_sum _ fun i _ => h i)

theorem continuous_meanSq {T : Type*} [TopologicalSpace T] {q : T → X → ℂ}
    (h : ∀ i, Continuous (fun z => q z i)) :
    Continuous (fun z => meanSq (q z)) := by
  let := Fintype.ofFinite X
  simp only [meanSq, tsum_fintype]
  fun_prop

theorem mean_add (p q : X → ℂ) :
    mean (fun x => p x + q x) = mean p + mean q := by
  let := Fintype.ofFinite X
  simp only [mean_eq, Finset.expect_add_distrib]

theorem mean_sub (p q : X → ℂ) :
    mean (fun x => p x - q x) = mean p - mean q := by
  simp only [sub_eq_add_neg, mean_add, mean_neg]

theorem meanSq_add (p q : X → ℂ) :
    meanSq (fun x => p x + q x) ≤ 2 * (meanSq p + meanSq q) := by
  let := Fintype.ofFinite X
  rw [meanSq_eq, meanSq_eq, meanSq_eq, ← Finset.expect_add_distrib, Finset.mul_expect]
  apply Finset.expect_le_expect
  intro x _
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le ..) 2).trans ?_
  nlinarith [sq_nonneg (‖p x‖ - ‖q x‖)]

theorem meanSq_sub (p q : X → ℂ) :
    meanSq (fun x => p x - q x) ≤ 2 * (meanSq p + meanSq q) := by
  simpa only [meanSq_neg, sub_eq_add_neg] using meanSq_add p (fun x => -q x)

theorem mean_prod (q : X × Y → ℂ) :
    mean q = mean (fun x => mean (fun y => q (x,y))) := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  simp only [mean_eq]
  rw [← Finset.univ_product_univ, Finset.expect_product]

variable [Nonempty X]

theorem mean_const (a : ℂ) : mean (fun _ : X => a) = a := by
  let := Fintype.ofFinite X
  rw [mean_eq, Fintype.expect_const]

theorem meanSq_const (a : ℂ) : meanSq (fun _ : X => a) = ‖a‖ ^ 2 := by
  let := Fintype.ofFinite X
  rw [meanSq_eq, Fintype.expect_const]

theorem meanSq_le {q : X → ℂ} {C : ℝ} (h : ∀ x, ‖q x‖ ≤ C) :
    meanSq q ≤ C ^ 2 := by
  let := Fintype.ofFinite X
  rw [meanSq_eq]
  exact Finset.expect_le Finset.univ_nonempty fun x _ =>
    pow_le_pow_left₀ (norm_nonneg _) (h x) _

theorem meanSq_const_add (a : ℂ) (q : X → ℂ) :
    meanSq (fun x => a + q x) = ‖a‖ ^ 2 + 2 * ⟪a, mean q⟫ + meanSq q := by
  let := Fintype.ofFinite X
  have inner_mean : 𝔼 x, ⟪a, q x⟫ = ⟪a, mean q⟫ := by
    rw [mean_eq]
    exact (map_expect ((innerₛₗ ℝ a).restrictScalars NNRat) q _).symm
  rw [meanSq_eq, meanSq_eq]
  simp only [norm_add_sq_real, Finset.expect_add_distrib, ← Finset.mul_expect,
    inner_mean, Fintype.expect_const]

theorem mean_center (q : X → ℂ) : mean (fun x => q x - mean q) = 0 := by
  rw [mean_sub, mean_const, sub_self]

theorem meanSq_center (q : X → ℂ) :
    ‖mean q‖ ^ 2 + meanSq (fun x => q x - mean q) = meanSq q := by
  simpa [mean_center] using (meanSq_const_add (mean q) (fun x => q x - mean q)).symm

theorem meanSq_center_le (q : X → ℂ) : meanSq (fun x => q x - mean q) ≤ meanSq q :=
  (le_add_of_nonneg_left (sq_nonneg _)).trans_eq (meanSq_center q)

variable [Nonempty Y]

theorem mean_prod_add (p : X → ℂ) (q : Y → ℂ) :
    mean (fun xy : X × Y => p xy.1 + q xy.2) = mean p + mean q := by
  rw [mean_prod]
  simp only [mean_add, mean_const]

theorem meanSq_prod_add (p : X → ℂ) {q : Y → ℂ} (h : mean q = 0) :
    meanSq (fun xy : X × Y => p xy.1 + q xy.2) = meanSq p + meanSq q := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  rw [meanSq_eq, ← Finset.univ_product_univ, Finset.expect_product]
  have inner_sum x : 𝔼 y, ‖p x + q y‖ ^ 2 = ‖p x‖ ^ 2 + meanSq q := by
    simpa only [h, inner_zero_right, mul_zero, add_zero, meanSq_eq]
      using meanSq_const_add (p x) q
  simp only [inner_sum, Finset.expect_add_distrib, Fintype.expect_const, ← meanSq_eq]

end OAI.Analysis.FiniteMean

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Chart
section

/-!
# Register charts and triangular maps (§D6)

A chart is simply an equivalence from a label set to a product. Good charts express
an exact sequence of abelian groups (with chosen section).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Function

variable {X Q K Y R L : Type}

/-- Product chart. -/
def zipChart (e : X ≃ Q × K) (d : Y ≃ R × L) : X × Y ≃ (Q × R) × (K × L) :=
  (e.prodCongr d).trans (Equiv.prodProdProdComm ..)

@[simp] lemma zipChart_apply (e : X ≃ Q × K) (d : Y ≃ R × L) (p : X × Y) :
    zipChart e d p = (((e p.1).1, (d p.2).1), (e p.1).2, (d p.2).2) := rfl

@[simp] lemma zipChart_symm_apply (e : X ≃ Q × K) (d : Y ≃ R × L) (p : (Q × R) × (K × L)) :
    (zipChart e d).symm p = (e.symm (p.1.1, p.2.1), d.symm (p.1.2, p.2.2)) := rfl

/-- Trivial charts: concentrated in quotient degree or kernel degree. -/
def allQ (X : Type) : X ≃ X × Unit := (Equiv.prodPUnit X).symm
def allK (X : Type) : X ≃ Unit × X := (Equiv.uniqueProd X Unit).symm

@[simp] lemma allQ_apply (x : X) : allQ X x = (x, ()) := rfl
@[simp] lemma allK_apply (x : X) : allK X x = ((), x) := rfl
@[simp] lemma allQ_symm_apply (p : X × Unit) : (allQ X).symm p = p.1 := rfl
@[simp] lemma allK_symm_apply (p : Unit × X) : (allK X).symm p = p.2 := rfl

section

variable [AddCommGroup X]

/-- Chart for the comparator: inputs ordered like (target, source) in $D$. -/
def diffChart (X : Type) [AddCommGroup X] : X × X ≃ X × X :=
  (Equiv.prodComm _ _).trans ((shear id).trans (Equiv.prodComm _ _))

@[simp] lemma diffChart_apply (p : X × X) : diffChart X p = (p.1 - p.2, p.2) := rfl
@[simp] lemma diffChart_symm_apply (p : X × X) :
    (diffChart X).symm p = (p.1 + p.2, p.2) := rfl

end

def Triangular [Add L] (e : X ≃ Q × K) (d : Y ≃ R × L)
    (f : X → Y) (g : Q → R) (h : K → L) : Prop :=
  ∃ α : Q → L, ∀ q k, d (f (e.symm (q, k))) = (g q, h k + α q)

variable [AddCommGroup X] [AddCommGroup Q] [AddCommGroup K]

/-- Good chart: the first coordinate gives a quotient homomorphism and the second
records the kernel coordinate (relative to a section preserving zero). -/
structure GoodChart (e : X ≃ Q × K) : Prop where
  zero : e 0 = 0
  add (x y : X) : (e (x + y)).1 = (e x).1 + (e y).1
  translate (x : X) (k : K) : (e (x + e.symm (0, k))).2 = (e x).2 + k

namespace GoodChart

variable {e : X ≃ Q × K} (g : GoodChart e)

/-- The quotient map. -/
def proj (g : GoodChart e) : X →+ Q where
  toFun x := (e x).1
  map_zero' := by rw [g.zero]; rfl
  map_add' := g.add

lemma proj_apply (x : X) : g.proj x = (e x).1 := rfl

@[simp] lemma proj_symm (p : Q × K) : g.proj (e.symm p) = p.1 := by
  rw [proj_apply, Equiv.apply_symm_apply]

lemma surjective : Surjective g.proj :=
  fun q => ⟨e.symm (q,0), by simp⟩

include g in
lemma add_symm (q : Q) (a b : K) :
    e.symm (q, a) + e.symm (0, b) = e.symm (q, a+b) := by
  apply e.injective
  simp only [Equiv.apply_symm_apply]
  apply Prod.ext
  · simp [g.add]
  · simp [g.translate]

include g in
lemma split (q : Q) (k : K) :
    e.symm (q, k) = e.symm (q, 0) + e.symm (0, k) := by
  rw [g.add_symm, zero_add]

include g in
lemma symm_zero : e.symm 0 = 0 := by
  apply e.injective
  simp [g.zero]

/-- The subgroup injection. -/
def incl (g : GoodChart e) : K →+ X where
  toFun k := e.symm (0, k)
  map_zero' := g.symm_zero
  map_add' a b := (g.add_symm 0 a b).symm

lemma incl_apply (k : K) : g.incl k = e.symm (0,k) := rfl

@[simp] lemma apply_incl (k : K) : e (g.incl k) = (0,k) :=
  e.apply_symm_apply _

lemma injective : Injective g.incl :=
  fun _ _ h => congrArg Prod.snd (e.symm.injective h)

lemma exact : Exact g.incl g.proj := by
  intro x
  constructor
  · intro h
    exact ⟨(e x).2, e.injective (by simp only [apply_incl]; exact Prod.ext h.symm rfl)⟩
  · rintro ⟨k,rfl⟩
    simp [incl_apply]

include g in
/-- Subtraction in chart coordinates has a correction depending on quotient coordinates
only. -/
lemma sub : ∃ c : Q → Q → K, ∀ q k r l,
    e (e.symm (q,k) - e.symm (r,l)) = (q-r, k-l + c q r) := by
  refine ⟨fun q r => (e (e.symm (q,0) - e.symm (r,0))).2, fun q k r l => Prod.ext ?_ ?_⟩
  · simp [← g.proj_apply]
  · rw [g.split q k, g.split r l, add_sub_add_comm,
      ← g.incl_apply, ← g.incl_apply, ← map_sub g.incl, g.incl_apply, g.translate]
    exact add_comm _ _

lemma of_addEquiv (e : X ≃+ Q × K) : GoodChart e.toEquiv where
  zero := e.map_zero
  add x y := by simp
  translate x k := by simp

lemma refl : GoodChart (Equiv.refl (Q × K)) :=
  by exact of_addEquiv (AddEquiv.refl (Q × K))

lemma allQ : GoodChart (allQ X) where
  zero := rfl
  add _ _ := rfl
  translate _ _ := rfl

lemma allK : GoodChart (allK X) where
  zero := rfl
  add _ _ := rfl
  translate _ _ := rfl

lemma diff : GoodChart (diffChart X) where
  zero := by simp
  add x y := by simp [add_sub_add_comm]
  translate _ _ := rfl

variable [AddCommGroup Y] [AddCommGroup R] [AddCommGroup L] {d : Y ≃ R × L}

include g in
lemma zip (h : GoodChart d) : GoodChart (zipChart e d) where
  zero := by simp [g.zero, h.zero]
  add x y := by simp [g.add, h.add]
  translate x k := by simp [g.translate, h.translate]; rfl

lemma triangular (h : GoodChart d)
    (f : X →+ Y) (q : Q → R) (k : K → L)
    (hq : ∀ x, h.proj (f x) = q (g.proj x))
    (hk : ∀ i, f (g.incl i) = h.incl (k i)) :
    Triangular e d f q k := by
  refine ⟨fun r => (d (f (e.symm (r,0)))).2, fun r i => Prod.ext ?_ ?_⟩
  · simp [← h.proj_apply, hq]
  · rw [g.split, map_add, ← g.incl_apply, hk, h.incl_apply, h.translate]
    exact add_comm _ _

end GoodChart

/-- A short exact sequence can be put in good-chart coordinates. -/
theorem exists_goodChart_of_exact (i : K →+ X) (p : X →+ Q) (hi : Injective i)
    (hp : Surjective p) (he : Exact i p) :
    ∃ (e : X ≃ Q × K) (g : GoodChart e), g.incl = i ∧ g.proj = p := by
  obtain ⟨s, section_eq⟩ := hp.hasRightInverse
  let t q := s q - s 0
  have t0 : t 0 = 0 := sub_self _
  have pt q : p (t q) = q := by
    rw [map_sub, section_eq, section_eq, sub_zero]
  let f (b : Q × K) := t b.1 + i b.2
  have proj b : p (f b) = b.1 := by rw [map_add, pt, he.apply_apply_eq_zero, add_zero]
  have inj : Injective f := by
    rintro ⟨q,k⟩ ⟨r,l⟩ h
    have h' := congrArg p h
    rw [proj, proj] at h'
    change q = r at h'
    subst r
    exact Prod.ext rfl (hi (add_left_cancel h))
  have surj : Surjective f := by
    intro x
    have : p (x - t (p x)) = 0 := by rw [map_sub, pt, sub_self]
    obtain ⟨k,hk⟩ := (he _).mp this
    exact ⟨(p x,k), by simp [f, hk]⟩
  let e := (Equiv.ofBijective f ⟨inj, surj⟩).symm
  have proj' x : (e x).1 = p x := by
    rw [← proj]
    exact congrArg p (e.symm_apply_apply x)
  have inc k : e.symm (0,k) = i k := by
    change t 0 + i k = _
    rw [t0, zero_add]
  have add k q l : e.symm (q,l) + e.symm (0,k) = e.symm (q,l+k) := by
    rw [inc]
    change t q + i l + i k = t q + i (l+k)
    rw [map_add, add_assoc]
  have g : GoodChart e := {
    zero := by
      apply e.symm.injective
      rw [e.symm_apply_apply]
      exact ((inc 0).trans i.map_zero).symm
    add x y := by rw [proj', proj', proj', map_add]
    translate x k := by
      obtain ⟨⟨q,l⟩,rfl⟩ := e.symm.surjective x
      rw [add, e.apply_symm_apply, e.apply_symm_apply]
  }
  exact ⟨e, g, DFunLike.ext _ _ inc, DFunLike.ext _ _ proj'⟩

end OAI.NumberTheory.Transcendence.Schanuel

namespace OAI.NumberTheory.Transcendence.Schanuel

variable {X Y : Type} [AddCommGroup Y]

/-- Read an output plus a fresh coordinate. -/
def mixQuot (f : X → Y) : X × Y ≃ Y × X :=
  (byKey (fun x => Equiv.addLeft (f x))).trans (Equiv.prodComm ..)

@[simp] lemma mixQuot_apply (f : X → Y) (p : X × Y) :
    mixQuot f p = (f p.1 + p.2, p.1) := rfl

@[simp] lemma mixQuot_symm_apply (f : X → Y) (p : Y × X) :
    (mixQuot f).symm p = (p.2, -f p.2 + p.1) := rfl

end OAI.NumberTheory.Transcendence.Schanuel

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Register.Digits
section

/-!
# Cyclic groups for dyadic digital registers

Bits n is `ZMod (2^n)`. Bits.chart is the low-quotient/high-subgroup chart;
we use unsigned representatives. Line n uses two copies (complex); ComplexDigits n ι is indexed by ι.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel

abbrev Bits (n : ℕ) := ZMod (2^n)
abbrev Line (n : ℕ) := Bits n × Bits n
abbrev Chip (n : ℕ) (ι : Type) := ι → Bits n
abbrev ComplexDigits (n : ℕ) (ι : Type) := ι → Line n

namespace Bits

variable {n m : ℕ}

def frac (x : Bits n) : ℝ := x.val / (2:ℝ)^n

lemma frac_nonneg (x : Bits n) : 0 ≤ x.frac := by unfold frac; positivity

lemma frac_lt_one (x : Bits n) : x.frac < 1 :=
  (div_lt_one (by positivity)).2 (by exact_mod_cast ZMod.val_lt x)

lemma frac_mem (x : Bits n) : x.frac ∈ Set.Ico (0:ℝ) 1 :=
  ⟨frac_nonneg x, frac_lt_one x⟩

@[simp] lemma frac_zero : (0 : Bits n).frac = 0 := by simp [frac]

/-- The carry is 0 or 1. -/
lemma val_carry (x y : Bits n) :
    (x + y).val = x.val + y.val ∨ (x + y).val + 2^n = x.val + y.val := by
  rcases lt_or_ge (x.val + y.val) (2^n) with h | h
  · exact .inl (ZMod.val_add_of_lt h)
  · right; rw [ZMod.val_add_of_le h, Nat.sub_add_cancel h]

lemma frac_add (x y : Bits n) :
    (x + y).frac = x.frac + y.frac ∨ (x + y).frac + 1 = x.frac + y.frac := by
  simp only [frac, ← add_div]
  rcases val_carry x y with h | h
  · exact .inl (by rw [h, Nat.cast_add])
  right
  rw [div_add_one (by positivity)]
  congr 1
  exact_mod_cast h

lemma width_eq : width (Bits n) = n * Real.log 2 := by
  simp [width, Bits, Real.log_pow]

/-- Quotient by the high digits. -/
def low (h : m ≤ n) : Bits n →+* Bits m :=
  ZMod.castHom (pow_dvd_pow _ h) _

lemma low_apply (h : m ≤ n) (x : Bits n) : low h x = (x.val : Bits m) :=
  ZMod.cast_eq_val x

lemma low_val (h : m ≤ n) (x : Bits n) : (low h x).val = x.val % 2^m := by
  rw [low_apply, ZMod.val_natCast]

@[simp] lemma low_self (x : Bits n) : low (le_refl n) x = x := by simp [low_apply]

@[simp] lemma low_comp {p} (h₁ : m ≤ n) (h₂ : p ≤ m) (x : Bits n) :
    low h₂ (low h₁ x) = low (h₂.trans h₁) x := by
  rw [low_apply h₁, map_natCast, low_apply]

/-- Embed as high digits. -/
def high (h : m ≤ n) : Bits m →+ Bits n where
  toFun x := ↑(2^(n-m)*x.val)
  map_zero' := by simp
  map_add' x y := by
    rcases val_carry x y with h' | h'
    · rw [h', mul_add, Nat.cast_add]
    rw [← Nat.cast_add, ← mul_add, ← h', mul_add, ← pow_add,
      Nat.sub_add_cancel h, Nat.cast_add, ZMod.natCast_self (2 ^ n), add_zero]

lemma high_apply (h : m ≤ n) (x : Bits m) :
    high h x = ↑(2^(n-m)*x.val) := rfl

lemma high_val (h : m ≤ n) (x : Bits m) :
    (high h x).val = 2^(n-m)*x.val :=
  ZMod.val_natCast_of_lt (calc
    _ < 2^(n-m)*2^m := Nat.mul_lt_mul_of_pos_left (ZMod.val_lt x) (by positivity)
    _ = 2^n := by rw [← pow_add, Nat.sub_add_cancel h])

@[simp] lemma high_self (x : Bits n) : high (le_refl n) x = x := by simp [high_apply]

@[simp] lemma high_comp {p} (h₁ : m ≤ n) (h₂ : p ≤ m) (x : Bits p) :
    high h₁ (high h₂ x) = high (h₂.trans h₁) x := by
  rw [high_apply h₁, high_val, ← mul_assoc, ← pow_add,
    show n-m + (m-p) = n-p by omega, high_apply]

lemma frac_high (h : m ≤ n) (x : Bits m) : (high h x).frac = x.frac := by
  unfold frac
  rw [high_val, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_sub₀ (2:ℝ) (by norm_num) h]
  field_simp

lemma high_intCast (h : m ≤ n) (z : ℤ) :
    high h z = 2^(n-m) * z := by
  suffices high h 1 = 2^(n-m) by
    rw [← zsmul_one, map_zsmul, this, zsmul_eq_mul, mul_comm]
  rcases m with _ | m
  · rw [Nat.sub_zero, high_apply]
    have : (2: Bits n)^n = 0 := by exact_mod_cast ZMod.natCast_self (2^n)
    simp [this]
  · rw [high_apply, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (one_lt_pow₀ (by decide) (by omega))]
    simp

/-- Extract m bits starting at exponent a (truncate above if necessary). Does not
in general preserve addition, due to carry. -/
def cut (a m : ℕ) (x : Bits n) : Bits m := ↑(x.val / 2^a)

/-- Insert bits starting at exponent a. -/
def place (a n : ℕ) (x : Bits m) : Bits n := ↑(2^a*x.val)

lemma cut_val (a m : ℕ) (x : Bits n) :
    (cut a m x).val = x.val / 2^a % 2^m :=
  ZMod.val_natCast ..

lemma cut_top_val {a} (h : n ≤ a+m) (x : Bits n) :
    (cut a m x).val = x.val / 2^a :=
  ZMod.val_natCast_of_lt (by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
    exact (ZMod.val_lt x).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))

lemma cut_zero_eq_low (h : m ≤ n) (x : Bits n) :
    cut 0 m x = low h x := by simp [cut, low_apply]

@[simp] lemma cut_zero (a : ℕ) : cut a m (0 : Bits n) = 0 := by simp [cut]
@[simp] lemma cut_self (x : Bits n) : cut 0 n x = x := by simp [cut]
@[simp] lemma place_zero (a : ℕ) : place a m (0 : Bits n) = 0 := by simp [place]
@[simp] lemma place_self (x : Bits n) : place 0 n x = x := by simp [place]

lemma cut_cut (a b : ℕ) (x : Bits n) {p} (h : b + p ≤ m) :
    cut b p (cut a m x) = cut (a+b) p x := by
  apply ZMod.val_injective
  rw [cut_val, cut_val, cut_val, pow_add, ← Nat.div_div_eq_div_mul,
    show 2^m = 2^b*2^(m-b) by rw [← pow_add, Nat.add_sub_of_le (by omega)],
    Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (by omega))]

lemma place_val {a : ℕ} (h : a + m ≤ n) (x : Bits m) :
    (place a n x).val = 2^a*x.val :=
  ZMod.val_natCast_of_lt (calc
    _ < 2^a*2^m := Nat.mul_lt_mul_of_pos_left (ZMod.val_lt x) (by positivity)
    _ ≤ 2^n := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) h)

lemma place_eq_high {a} (h : n = a + m) (x : Bits m) :
    place a n x = high (by omega) x := by
  rw [high_apply, place, show n-m = a by omega]

lemma place_place {a p} (h : a + n ≤ m) (x : Bits n) (b : ℕ) :
    place b p (place a m x) = place (b+a) p x := by
  rw [place, place_val h, ← mul_assoc, ← pow_add, place]

lemma cut_place {a} (h : a + m ≤ n) (x : Bits m) :
    cut a m (place a n x) = x := by
  rw [cut, place_val h, Nat.mul_div_cancel_left _ (by positivity), ZMod.natCast_zmod_val]

section chart

variable (a b : ℕ) (h : n = a + b)

private lemma joint_val (h : n = a + b) (x : Bits a) (y : Bits b) :
    (↑(x.val + 2^a*y.val) : Bits n).val = x.val + 2^a*y.val :=
  ZMod.val_natCast_of_lt (calc
    _ < 2^a + 2^a*y.val := Nat.add_lt_add_right (ZMod.val_lt x) _
    _ = 2^a*y.val.succ := by rw [Nat.mul_succ, add_comm]
    _ ≤ 2^a*2^b := Nat.mul_le_mul_left _ (ZMod.val_lt y)
    _ = 2^n := by rw [← pow_add,h])

/-- Low bits first. -/
def chart : Bits n ≃ Bits a × Bits b where
  toFun x := (low (by omega) x, cut a b x)
  invFun p := ↑(p.1.val + 2^a*p.2.val)
  left_inv x := by
    simp only
    rw [low_val, cut_top_val h.le, Nat.mod_add_div, ZMod.natCast_zmod_val]
  right_inv p := by
    simp only
    apply Prod.ext <;> apply ZMod.val_injective
    · simp only
      rw [low_val, joint_val _ _ h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _)]
    · simp only
      rw [cut_top_val h.le, joint_val _ _ h, Nat.add_mul_div_left _ _ (by positivity),
        Nat.div_eq_of_lt (ZMod.val_lt _), zero_add]

lemma chart_apply (x : Bits n) :
    chart a b h x = (low (by omega) x, cut a b x) := rfl

lemma chart_symm_val (p : Bits a × Bits b) :
    ((chart a b h).symm p).val = p.1.val + 2^a*p.2.val :=
  joint_val _ _ h ..

lemma chart_symm_frac (p : Bits a × Bits b) :
    ((chart a b h).symm p).frac = p.1.frac / 2^b + p.2.frac := by
  subst n
  simp only [frac, chart_symm_val]
  push_cast
  rw [pow_add]
  field_simp

lemma chart_symm_apply (p : Bits a × Bits b) :
    (chart a b h).symm p = place 0 n p.1 + high (by omega) p.2 := by
  change (↑(p.1.val + 2^a*p.2.val) : Bits n) = _
  rw [Nat.cast_add, high_apply, show n-b = a by omega, place, pow_zero, one_mul]

theorem goodChart : GoodChart (chart a b h) where
  zero := by simp [chart_apply]
  add _ _ := map_add _ _ _
  translate x k := by
    obtain ⟨⟨q,s⟩,rfl⟩ := (chart a b h).symm.surjective x
    have : (chart a b h).symm (q,s) + (chart a b h).symm (0,k) =
        (chart a b h).symm (q,s+k) := by simp [chart_symm_apply, add_assoc]
    rw [this, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

lemma good_proj : (goodChart a b h).proj =
    (low (by omega)).toAddMonoidHom := rfl

lemma good_incl : (goodChart a b h).incl = high (by omega) :=
  DFunLike.ext _ _ fun k => by rw [GoodChart.incl_apply]; simp [chart_symm_apply]

end chart

end Bits

/-! ### Parallel application -/

def piChart {ι : Type} {X Q K : ι → Type} (e : ∀ i, X i ≃ Q i × K i) :
    (∀ i, X i) ≃ (∀ i, Q i) × (∀ i, K i) :=
  (Equiv.piCongrRight e).trans (Equiv.arrowProdEquivProdArrow ι Q K)

section
variable {ι : Type} {X Q K : ι → Type} (e : ∀ i, X i ≃ Q i × K i)

lemma piChart_apply (x) :
    piChart e x = (fun i ↦ (e i (x i)).1, fun i ↦ (e i (x i)).2) := rfl

lemma piChart_symm_apply (p) :
    (piChart e).symm p = fun i ↦ (e i).symm (p.1 i, p.2 i) := rfl

lemma good_piChart [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Q i)]
    [∀ i, AddCommGroup (K i)] (g : ∀ i, GoodChart (e i)) :
    GoodChart (piChart e) where
  zero := Prod.ext
      (funext fun i ↦ congrArg Prod.fst (g i).zero)
      (funext fun i ↦ congrArg Prod.snd (g i).zero)
  add x y := funext fun i ↦ (g i).add (x i) (y i)
  translate x k := funext fun i ↦ (g i).translate (x i) (k i)

end

namespace Line

variable {n : ℕ} (a b : ℕ) (h : n = a + b)

def chart : Line n ≃ Line a × Line b :=
  zipChart (Bits.chart a b h) (Bits.chart a b h)

theorem goodChart : GoodChart (chart a b h) :=
  (Bits.goodChart ..).zip (Bits.goodChart ..)

def cut (a m : ℕ) (x : Line n) : Line m := (x.1.cut a m, x.2.cut a m)

/-- Real display coordinates. -/
def frac (x : Line n) : ℂ := ⟨x.1.frac, x.2.frac⟩

lemma width_eq : width (Line n) = 2*n*Real.log 2 := by
  rw [Line, width_prod, Bits.width_eq]
  ring

end Line

private lemma width_arrow (X ι : Type) [Alphabet X] [Finite ι] :
    width (ι → X) = Nat.card ι * width X := by
  simp [width, Nat.card_fun, Real.log_pow]

namespace Chip

variable {n : ℕ} (a b : ℕ) (h : n = a + b) (ι : Type)

def chart : Chip n ι ≃ Chip a ι × Chip b ι := piChart fun _ ↦ Bits.chart a b h

theorem goodChart : GoodChart (chart a b h ι) := good_piChart _ fun _ ↦ Bits.goodChart ..

lemma width_eq [Finite ι] : width (Chip n ι) = Nat.card ι * (n*Real.log 2) := by
  rw [Chip, width_arrow, Bits.width_eq]

end Chip

namespace ComplexDigits

variable {n : ℕ} (a b : ℕ) (h : n = a + b) (ι : Type)

def chart : ComplexDigits n ι ≃ ComplexDigits a ι × ComplexDigits b ι := piChart fun _ ↦ Line.chart a b h

theorem goodChart : GoodChart (chart a b h ι) := good_piChart _ fun _ ↦ Line.goodChart ..

lemma width_eq [Finite ι] : width (ComplexDigits n ι) = Nat.card ι * (2*n*Real.log 2) := by
  rw [ComplexDigits, width_arrow, Line.width_eq]

variable {ι}

def cut (a m : ℕ) (x : ComplexDigits n ι) : ComplexDigits m ι := fun i ↦ (x i).cut a m

/-- Two real coordinates in each slot. -/
def bits (n : ℕ) (ι : Type) : ComplexDigits n ι ≃+ Chip n (ι ⊕ ι) where
  toFun x := Sum.elim (fun i ↦ (x i).1) (fun i ↦ (x i).2)
  invFun x i := (x (.inl i), x (.inr i))
  left_inv _ := rfl
  right_inv _ := funext fun | .inl _ => rfl | .inr _ => rfl
  map_add' _ _ := funext fun | .inl _ => rfl | .inr _ => rfl

lemma bits_apply (x : ComplexDigits n ι) :
    bits n ι x = Sum.elim (fun i ↦ (x i).1) (fun i ↦ (x i).2) := rfl

lemma bits_symm_apply (x : Chip n (ι ⊕ ι)) (i : ι) :
    (bits n ι).symm x i = (x (.inl i), x (.inr i)) := rfl

end ComplexDigits

end OAI.NumberTheory.Transcendence.Schanuel

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.PhaseTest.GridEntropy
section

/-!
# Entropy of square-grid quantization

Moment bounds control the entropy of a quantized complex random variable.
They also bound the entropy cost of refining a statistic when possible
values are separated on each fiber.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.PhaseTest

open OAI.NumberTheory.Transcendence.MixedTate.Interpolation Real

variable {Ω : Type*}

theorem H_int (μ : Law Ω) (f : Ω → ℤ) {t : ℝ} (ht : 0 < t) :
    μ.H f ≤ log (1 + 2 / (exp t - 1)) + t * μ.avg (fun x => |(f x : ℝ)|) := by
  let q (i : ℤ) := exp (-t * |(i : ℝ)|)
  let c := 1 + 2 / (exp t - 1)
  have ht' : 1 < exp t := one_lt_exp_iff.mpr ht
  have hden : 0 < exp t - 1 := sub_pos.mpr ht'
  have hc : 0 < c := by dsimp [c]; positivity
  have hm : exp (-t) < 1 := exp_lt_one_iff.mpr (by linarith)
  have hq : HasSum q c := by
    have h := hasSum_geometric_of_lt_one (exp_pos _).le hm
    convert h.int_rec (h.mul_right (exp (-t))) using 1
    · ext (n | n)
      · simp [q, mul_comm (-t), ← exp_nat_mul]
      · change q (-(n.succ : ℤ)) = exp (-t) ^ n * exp (-t)
        rw [← pow_succ]
        unfold q
        rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (by positivity),
          mul_comm, exp_nat_mul]
    · dsimp [c]
      rw [exp_neg]
      field_simp
      ring
  have b := (μ.map f).gibbs (fun i => q i / c) (fun i _ => div_pos (exp_pos _) hc) (by
    simp only [div_eq_mul_inv]
    rw [← Finset.sum_mul, ← div_eq_mul_inv, div_le_one hc]
    exact (hq.summable.sum_le_tsum _ fun i _ => (exp_pos _).le).trans_eq hq.tsum_eq)
  rw [Law.avg_map] at b
  refine b.trans_eq ?_
  calc
    _ = μ.avg (fun x => log c + t * |(f x : ℝ)|) := by
      apply Law.avg_congr
      intro x _
      unfold q
      rw [log_div (exp_pos _).ne' hc.ne', log_exp]
      ring
    _ = _ := by rw [Law.avg_add, Law.avg_const, Law.avg_const_mul]

theorem H_int_scale (μ : Law Ω) (f : Ω → ℤ) {R : ℝ} (hR : 1 ≤ R) :
    μ.H f ≤ log R + 2 + μ.avg (fun x => |(f x : ℝ)|) / R := by
  have hr : 0 < R := by positivity
  refine (H_int μ f (inv_pos.mpr hr)).trans ?_
  rw [← div_eq_inv_mul]
  gcongr
  have h : R⁻¹ ≤ exp R⁻¹ - 1 := by linarith [add_one_le_exp R⁻¹]
  calc
    _ ≤ log (R * 3) := by
      have : 0 < exp R⁻¹ - 1 := (inv_pos.mpr hr).trans_le h
      apply log_le_log (by positivity)
      have : 2 / (exp R⁻¹ - 1) ≤ 2 * R := by
        rw [← div_inv_eq_mul]
        gcongr
      linarith
    _ ≤ _ := by
      rw [log_mul hr.ne' (by norm_num : (3:ℝ) ≠ 0)]
      linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]

theorem H_floor (μ : Law Ω) (f : Ω → ℝ) {R : ℝ} (hR : 1 ≤ R) :
    μ.H (fun x => ⌊f x⌋) ≤ log R + 4 + (R^2)⁻¹ * μ.avg (fun x => f x ^ 2) := by
  refine (H_int_scale μ _ hR).trans ?_
  have h : μ.avg (fun x => R⁻¹ * |(⌊f x⌋ : ℝ)|) ≤
      μ.avg (fun x => 2 + (R^2)⁻¹ * f x ^ 2) := by
    have : 0 < R := by positivity
    apply μ.avg_mono
    intro x _
    rw [inv_mul_le_iff₀ this]
    rw [abs_le]
    constructor
    · apply le_trans _ (show f x - 1 ≤ (⌊f x⌋ : ℝ) from by
        linarith [Int.lt_floor_add_one (f x)])
      field_simp
      nlinarith [sq_nonneg (f x + R / 2)]
    · apply (Int.floor_le (f x)).trans
      field_simp
      nlinarith [sq_nonneg (f x - R / 2)]
  rw [Law.avg_add, Law.avg_const, Law.avg_const_mul, Law.avg_const_mul,
    ← div_eq_inv_mul] at h
  linarith

/-- Square grid with cell diameter at most `r`. -/
def cell (r : ℝ) (z : ℂ) : ℤ × ℤ :=
  (⌊2 / r * z.re⌋, ⌊2 / r * z.im⌋)

theorem cell_diam {r : ℝ} (hr : 0 < r) {z w : ℂ}
    (h : cell r z = cell r w) : dist z w < r := by
  have aux (x y : ℝ) (hxy : ⌊2 / r * x⌋ = ⌊2 / r * y⌋) :
      x - y < r / 2 := by
    have := Int.lt_floor_add_one (2 / r * x)
    rw [hxy] at this
    have : 2 / r * x < 2 / r * y + 1 :=
      this.trans_le (by gcongr; exact Int.floor_le _)
    field_simp at this
    linarith
  simp only [cell, Prod.mk.injEq] at h
  rw [dist_eq_norm]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans_lt
  rw [Complex.sub_re, Complex.sub_im]
  nth_rw 1 [show r = r / 2 + r / 2 by ring]
  exact add_lt_add (abs_sub_lt_iff.mpr ⟨aux _ _ h.1, aux _ _ h.1.symm⟩)
    (abs_sub_lt_iff.mpr ⟨aux _ _ h.2, aux _ _ h.2.symm⟩)

theorem H_cell (μ : Law Ω) (f : Ω → ℂ) (r : ℝ) {R : ℝ} (hR : 1 ≤ R) :
    μ.H (fun x => cell r (f x)) ≤
      2 * log R + 8 + 4 / (R^2 * r^2) * μ.avg (fun x => ‖f x‖ ^ 2) := by
  refine (μ.H_pair_le (fun x => ⌊2 / r * (f x).re⌋)
    (fun x => ⌊2 / r * (f x).im⌋)).trans ?_
  refine (add_le_add (H_floor μ _ hR) (H_floor μ _ hR)).trans ?_
  have hsum :
      μ.avg (fun x => (2 / r * (f x).re)^2) + μ.avg (fun x => (2 / r * (f x).im)^2) =
      4 / r ^ 2 * μ.avg (fun x => ‖f x‖ ^ 2) := by
    rw [← Law.avg_add, ← Law.avg_const_mul]
    apply Law.avg_congr
    intro x _
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  apply le_of_eq
  linear_combination (R^2)⁻¹ * hsum

/-- Separated possible values conditional on a statistic. -/
def FiberSeparated {S : Type*} (s : Ω → S) (d : Ω → ℂ) (r : ℝ) : Prop :=
  ∀ x y, s x = s y → d x ≠ d y → r ≤ dist (d x) (d y)

theorem H_fiberSeparated {S : Type*} (μ : Law Ω) {s : Ω → S} {d : Ω → ℂ} {r : ℝ}
    (hr : 0 < r) (hd : FiberSeparated s d r) {R : ℝ} (hR : 1 ≤ R) :
    μ.H (Law.pair s d) ≤ μ.H s +
      (2 * log R + 8 + 4 / (R^2 * r^2) * μ.avg (fun x => ‖d x‖ ^ 2)) := by
  refine le_trans ?_ (add_le_add le_rfl (H_cell μ d r hR))
  refine le_trans (Law.H_mono ?_) (μ.H_pair_le _ _)
  intro x _ y _ h
  simp only [Law.pair_apply, Prod.mk.injEq] at h ⊢
  exact ⟨h.1, of_not_not (fun hn =>
    (cell_diam hr h.2).not_ge (hd _ _ h.1 hn))⟩

end OAI.NumberTheory.Transcendence.Schanuel.PhaseTest

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Register.Coordinates
section

/-!
# Coordinates and real transformations on a tuple of complex digits

`ComplexDigits` combinators for organizing complex slots into groups.
`Chip.round` (real) and `ComplexDigits.round` (complex): apply a matrix in
unsigned representatives, then floor and wrap. `ComplexDigits.real` converts to real coordinates.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel

namespace ComplexDigits

section

variable (n : ℕ) (ι κ : Type)

def binary : ComplexDigits n (ι ⊕ κ) ≃+ ComplexDigits n ι × ComplexDigits n κ where
  toEquiv := Equiv.sumArrowEquivProdArrow ..
  map_add' _ _ := rfl

def curry : ComplexDigits n (ι × κ) ≃+ (ι → ComplexDigits n κ) where
  toEquiv := Equiv.curry ..
  map_add' _ _ := rfl

def unit : ComplexDigits n Unit ≃+ Line n :=
  AddEquiv.piUnique _

def singles : ComplexDigits n ι ≃+ (ι → ComplexDigits n Unit) :=
  AddEquiv.arrowCongr (Equiv.refl ι) (unit n).symm

variable {ι κ}

def reindex (e : ι ≃ κ) : ComplexDigits n ι ≃+ ComplexDigits n κ :=
  AddEquiv.arrowCongr e (.refl _)

def sigma (α : ι → Type) : ComplexDigits n (Sigma α) ≃+ (∀ i, ComplexDigits n (α i)) where
  toEquiv := Equiv.piCurry fun _ _ ↦ Line n
  map_add' _ _ := rfl

end

variable {n : ℕ} {ι κ : Type} {α : ι → Type}

lemma binary_apply (x : ComplexDigits n (ι ⊕ κ)) :
    binary n ι κ x = (fun i ↦ x (.inl i), fun j ↦ x (.inr j)) := rfl

lemma binary_symm_apply (x : ComplexDigits n ι × ComplexDigits n κ) :
    (binary n ι κ).symm x = Sum.elim x.1 x.2 := rfl

@[simp] lemma binary_apply_fst (x : ComplexDigits n (ι ⊕ κ)) (i) :
    (binary n ι κ x).1 i = x (.inl i) := rfl
@[simp] lemma binary_apply_snd (x : ComplexDigits n (ι ⊕ κ)) (j) :
    (binary n ι κ x).2 j = x (.inr j) := rfl

@[simp] lemma binary_symm_apply_inl (x : ComplexDigits n ι × ComplexDigits n κ) (i) :
    (binary n ι κ).symm x (.inl i) = x.1 i := rfl
@[simp] lemma binary_symm_apply_inr (x : ComplexDigits n ι × ComplexDigits n κ) (j) :
    (binary n ι κ).symm x (.inr j) = x.2 j := rfl

@[simp] lemma curry_apply (x : ComplexDigits n (ι × κ)) (i) (j) :
    curry n ι κ x i j = x (i,j) := rfl
@[simp] lemma curry_symm_apply (x : ι → ComplexDigits n κ) (p) :
    (curry n ι κ).symm x p = x p.1 p.2 := rfl

@[simp] lemma unit_apply (x : ComplexDigits n Unit) :
    unit n x = x () := rfl
@[simp] lemma unit_symm_apply (x : Line n) (u) :
    (unit n).symm x u = x := rfl

@[simp] lemma singles_apply (x : ComplexDigits n ι) (i) (u) :
    singles n ι x i u = x i := rfl
@[simp] lemma singles_symm_apply (x : ι → ComplexDigits n Unit) (i) :
    (singles n ι).symm x i = x i () := rfl

@[simp] lemma reindex_apply (e : ι ≃ κ) (x : ComplexDigits n ι) (j) :
    reindex n e x j = x (e.symm j) := rfl
@[simp] lemma reindex_symm_apply (e : ι ≃ κ) (x : ComplexDigits n κ) (i) :
    (reindex n e).symm x i = x (e i) := rfl

@[simp] lemma reindex_refl : reindex n (Equiv.refl ι) = AddEquiv.refl _ := rfl

lemma reindex_trans {β} (e : ι ≃ κ) (g : κ ≃ β) :
    reindex n (e.trans g) = (reindex n e).trans (reindex n g) := rfl

lemma reindex_symm (e : ι ≃ κ) : reindex n e.symm = (reindex n e).symm := rfl

@[simp] lemma sigma_apply (x : ComplexDigits n (Sigma α)) (i) (j) :
    sigma n α x i j = x ⟨i,j⟩ := rfl
@[simp] lemma sigma_symm_apply (x : ∀ i, ComplexDigits n (α i)) (p) :
    (sigma n α).symm x p = x p.1 p.2 := rfl

end ComplexDigits

/-! ## Floor and wrap -/

open Matrix

namespace Bits

def rd (n : ℕ) (x : ℝ) : Bits n := ↑⌊x⌋

@[simp] lemma rd_intCast (n : ℕ) (x : ℤ) : rd n x = x := by simp [rd]
@[simp] lemma rd_natCast (n : ℕ) (x : ℕ) : rd n x = x := by simp [rd]
@[simp] lemma rd_zero (n : ℕ) : rd n 0 = 0 := by simp [rd]

variable {n : ℕ}

lemma rd_val (x : Bits n) : rd n x.val = x := by rw [rd_natCast, ZMod.natCast_zmod_val]

end Bits

namespace Chip

variable {n : ℕ} {ι κ : Type}

def value (x : Chip n ι) : ι → ℝ := fun i ↦ (x i).val

@[simp] lemma value_zero : value (0 : Chip n ι) = 0 := by ext; simp [value]

def rd (n : ℕ) (x : ι → ℝ) : Chip n ι := fun i ↦ Bits.rd _ (x i)

@[simp] lemma rd_value (x : Chip n ι) : rd n (value x) = x := funext fun _ ↦ Bits.rd_val _

@[simp] lemma rd_zero (n : ℕ) : rd n (0 : ι → ℝ) = 0 :=
  funext fun _ ↦ Bits.rd_zero _

variable [Fintype κ]

/-- Matrix action on complex digit tuples in real coordinates, with floor then wrap. -/
def round (M : Matrix ι κ ℝ) (x : Chip n κ) : Chip n ι :=
  rd n (M *ᵥ value x)

lemma round_apply (M : Matrix ι κ ℝ) (x : Chip n κ) (i : ι) :
    round M x i = Bits.rd _ (∑ j, M i j * (x j).val) := rfl

@[simp] lemma round_zero (M : Matrix ι κ ℝ) :
    round M (0 : Chip n κ) = 0 := by simp [round]

@[simp] lemma round_zero_matrix (x : Chip n κ) :
    round (0 : Matrix ι κ ℝ) x = 0 := by simp [round]

@[simp] lemma round_one [DecidableEq κ] (x : Chip n κ) :
    round (1 : Matrix κ κ ℝ) x = x := by simp [round]

end Chip

namespace Line

variable {n : ℕ}

def value (x : Line n) : ℂ := ⟨x.1.val, x.2.val⟩

lemma value_re (x : Line n) : (value x).re = x.1.val := rfl
lemma value_im (x : Line n) : (value x).im = x.2.val := rfl

lemma frac_eq (x : Line n) :
    x.frac = (2 ^ n : ℝ)⁻¹ • x.value := by
  apply Complex.ext
  · rw [Complex.smul_re, value_re, smul_eq_mul, ← div_eq_inv_mul]
    rfl
  · rw [Complex.smul_im, value_im, smul_eq_mul, ← div_eq_inv_mul]
    rfl

def rd (n : ℕ) (x : ℂ) : Line n := (Bits.rd _ x.re, Bits.rd _ x.im)

@[simp] lemma rd_value (x : Line n) : rd n (value x) = x :=
  Prod.ext (Bits.rd_val _) (Bits.rd_val _)

@[simp] lemma value_zero : value (0 : Line n) = 0 := by apply Complex.ext <;> simp [value]
@[simp] lemma rd_zero (n : ℕ) : rd n 0 = 0 := by ext <;> simp [rd]

end Line

namespace ComplexDigits

variable {n : ℕ} {ι κ : Type}

def value (x : ComplexDigits n ι) : ι → ℂ := fun i ↦ (x i).value
def rd (n : ℕ) (x : ι → ℂ) : ComplexDigits n ι := fun i ↦ Line.rd n (x i)

@[simp] lemma rd_value (x : ComplexDigits n ι) : rd n (value x) = x := funext fun _ ↦ Line.rd_value _

@[simp] lemma value_zero : value (0 : ComplexDigits n ι) = 0 := funext fun _ ↦ Line.value_zero

@[simp] lemma rd_zero (n : ℕ) : rd n (0 : ι → ℂ) = 0 := funext fun _ ↦ Line.rd_zero _

section

variable [Fintype κ]

/-- Apply complex matrix on labels; floor, then wrap.
Uses unsigned representatives. In general **not additive**. -/
def round (M : Matrix ι κ ℂ) (x : ComplexDigits n κ) : ComplexDigits n ι :=
  rd n (M *ᵥ value x)

lemma round_apply (M : Matrix ι κ ℂ) (x : ComplexDigits n κ) (i : ι) :
    round M x i = Line.rd _ (∑ j, M i j * (x j).value) := rfl

@[simp] lemma round_zero (M : Matrix ι κ ℂ) :
    round M (0 : ComplexDigits n κ) = 0 := by simp [round]

@[simp] lemma round_zero_matrix (x : ComplexDigits n κ) :
    round (0 : Matrix ι κ ℂ) x = 0 := by simp [round]

@[simp] lemma round_one [DecidableEq κ] (x : ComplexDigits n κ) :
    round (1 : Matrix κ κ ℂ) x = x := by simp [round]

end

/-! ### Real coordinates -/

def real (M : Matrix ι κ ℂ) : Matrix (ι ⊕ ι) (κ ⊕ κ) ℝ :=
  fromBlocks (M.map Complex.re) (-M.map Complex.im) (M.map Complex.im) (M.map Complex.re)

/-- Reify complex coordinates. -/
def parts (ι : Type) : (ι → ℂ) ≃ₗ[ℝ] (ι ⊕ ι → ℝ) where
  toFun x := Sum.elim (fun i ↦ (x i).re) (fun i ↦ (x i).im)
  invFun y := fun i ↦ ⟨y (.inl i), y (.inr i)⟩
  left_inv _ := rfl
  right_inv _ := funext fun | .inl _ => rfl | .inr _ => rfl
  map_add' _ _ := funext fun | .inl _ => rfl | .inr _ => rfl
  map_smul' c x := funext fun
    | .inl i => Complex.smul_re c (x i)
    | .inr i => Complex.smul_im c (x i)

@[simp] lemma parts_inl (x : ι → ℂ) (i : ι) : parts ι x (.inl i) = (x i).re := rfl
@[simp] lemma parts_inr (x : ι → ℂ) (i : ι) : parts ι x (.inr i) = (x i).im := rfl

lemma parts_symm (y : ι ⊕ ι → ℝ) (i : ι) :
    (parts ι).symm y i = ⟨y (.inl i), y (.inr i)⟩ := rfl

lemma parts_value (x : ComplexDigits n ι) :
    parts ι (value x) = Chip.value (bits n ι x) :=
  funext fun | .inl _ => rfl | .inr _ => rfl

lemma bits_rd (n) (x : ι → ℂ) :
    bits n ι (rd n x) = Chip.rd n (parts ι x) :=
  funext fun | .inl _ => rfl | .inr _ => rfl

lemma parts_mulVec [Fintype κ] (M : Matrix ι κ ℂ) (x : κ → ℂ) :
    parts ι (M *ᵥ x) = real M *ᵥ parts κ x := by
  ext (_ | _) <;>
    simp [real, mulVec, dotProduct, Finset.sum_add_distrib,
      sub_eq_add_neg, add_comm]

lemma bits_round [Fintype κ] (M : Matrix ι κ ℂ) (x : ComplexDigits n κ) :
    bits n ι (round M x) = Chip.round (real M) (bits n κ x) := by
  rw [round, bits_rd, parts_mulVec, parts_value]
  rfl

@[simp] lemma real_zero : real (0 : Matrix ι κ ℂ) = 0 := by
  ext (_ | _) (_ | _) <;> simp [real]

lemma real_add (M N : Matrix ι κ ℂ) : real (M + N) = real M + real N := by
  ext (_ | _) (_ | _) <;> simp [real, add_comm]

@[simp] lemma real_one [DecidableEq ι] : real (1 : Matrix ι ι ℂ) = 1 := by
  ext (i | i) (j | j) <;> by_cases h : i = j <;> simp [real, Matrix.one_apply, h]

lemma real_mul {τ} [Fintype κ] (M : Matrix ι κ ℂ) (N : Matrix κ τ ℂ) :
    real (M * N) = real M * real N := by
  rw [real, real, real, fromBlocks_multiply]
  congr 1
  all_goals
    ext
    simp [Matrix.mul_apply, sub_eq_add_neg, Finset.sum_add_distrib, add_comm]

end ComplexDigits

/-! ### Complex conjugation -/

def Line.bar (n : ℕ) : Line n ≃+ Line n :=
  (.prodCongr (.refl _) (AddEquiv.neg _))

def ComplexDigits.bar (n : ℕ) (ι : Type) : ComplexDigits n ι ≃+ ComplexDigits n ι :=
  AddEquiv.arrowCongr (Equiv.refl ι) (Line.bar n)

lemma Line.bar_apply {n} (x : Line n) : bar n x = (x.1,-x.2) := rfl

lemma ComplexDigits.bar_apply {n} {ι} (x : ComplexDigits n ι) (i) : bar n ι x i = Line.bar n (x i) := rfl

@[simp] lemma Line.bar_symm {n} : (bar n).symm = bar n := rfl

@[simp] lemma ComplexDigits.bar_symm {n} {ι} : (bar n ι).symm = bar n ι := rfl

@[simp] lemma Line.bar_bar {n} (x : Line n) : bar n (bar n x) = x :=
  (bar n).symm_apply_apply x

@[simp] lemma ComplexDigits.bar_bar {n} {ι} (x : ComplexDigits n ι) : bar n ι (bar n ι x) = x :=
  (bar n ι).symm_apply_apply x

end OAI.NumberTheory.Transcendence.Schanuel

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.PhaseTest.Disk
section

/-!
# Analytic disk perturbations

A perturbation vanishes at the origin and has bounded mean square on the
circle. Centering the second summand gives an additive bound for products
of label spaces. Elliptic disk estimates also give a continuous loop whose
values lie in geodesically convex hulls of separated approximations.
-/

section
noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.PhaseTest

open OAI.Analysis.FiniteMean

open Real Metric CAT MeasureTheory

structure DiskPerturbation (X : Type*) (B : ℝ) where
  d : ℂ → X → ℂ
  hol (i : X) : AnalyticOnNhd ℂ (fun z => d z i) (closedBall 0 1)
  zero (i : X) : d 0 i = 0
  budget : ∫ z : Circle, meanSq (d z) ∂circleMeasure ≤ B

variable {X Y : Type*} {B B' : ℝ}

namespace DiskPerturbation

variable (s : DiskPerturbation X B)

def zeroPerturbation (X : Type*) : DiskPerturbation X 0 where
  d _ _ := 0
  hol _ := analyticOnNhd_const
  zero _ := rfl
  budget := by simp [meanSq_zero]

theorem cont (i : X) : Continuous (fun z : Circle => s.d z i) :=
  (s.hol i).continuousOn.comp_continuous continuous_subtype_val
    fun z => sphere_subset_closedBall z.property

theorem continuous_boundaryMeanSq [Finite X] : Continuous (fun z : Circle => meanSq (s.d z)) :=
  continuous_meanSq s.cont

include s in
theorem nonneg : 0 ≤ B :=
  le_trans (integral_nonneg (fun _ => meanSq_nonneg _)) s.budget

def mono (h : B ≤ B') : DiskPerturbation X B' :=
  ⟨s.d, s.hol, s.zero, s.budget.trans h⟩

def equiv (e : Y ≃ X) : DiskPerturbation Y B where
  d z i := s.d z (e i)
  hol _ := s.hol _
  zero _ := s.zero _
  budget := by simp only [meanSq_equiv]; exact s.budget

def scale (a : ℂ) : DiskPerturbation X (‖a‖ ^ 2 * B) where
  d z i := a * s.d z i
  hol i := analyticOnNhd_const.mul (s.hol i)
  zero i := by rw [s.zero, mul_zero]
  budget := by
    simp only [meanSq_mul, integral_const_mul]
    exact mul_le_mul_of_nonneg_left s.budget (sq_nonneg _)

variable [Finite X] [Nonempty X]

def center : DiskPerturbation X B where
  d z i := s.d z i - mean (s.d z)
  hol i := (s.hol i).sub (analytic_mean s.hol)
  zero i := by rw [show s.d 0 = _ from funext s.zero, mean_zero, sub_self]
  budget := by
    have c : Continuous (fun z : Circle => mean (s.d z)) :=
      (analytic_mean s.hol).continuousOn.comp_continuous continuous_subtype_val
        fun z => sphere_subset_closedBall z.property
    refine le_trans ?_ s.budget
    refine integral_mono ?_ (loop_integrable s.continuous_boundaryMeanSq) (fun z => meanSq_center_le _)
    exact loop_integrable (continuous_meanSq fun i => (s.cont i).sub c)

variable [Finite Y] [Nonempty Y]

def prod (t : DiskPerturbation Y B') : DiskPerturbation (X × Y) (B+B') where
  d z i := s.d z i.1 + t.center.d z i.2
  hol _ := (s.hol _).add (t.center.hol _)
  zero _ := by rw [s.zero, t.center.zero, add_zero]
  budget := by
    have mc z : mean (t.center.d z) = 0 := mean_center _
    simp_rw [meanSq_prod_add _ (mc _)]
    rw [integral_add (loop_integrable s.continuous_boundaryMeanSq) (loop_integrable t.center.continuous_boundaryMeanSq)]
    exact add_le_add s.budget t.center.budget

end DiskPerturbation

theorem integral_meanSq_le [Finite X] [Nonempty X] (p : Circle → X → ℂ)
    (cp : ∀ i, Continuous (fun z => p z i))
    (h : ∀ i, ∫ z, ‖p z i‖ ^ 2 ∂circleMeasure ≤ B) :
    ∫ z, meanSq (p z) ∂circleMeasure ≤ B := by
  let := Fintype.ofFinite X
  simp_rw [meanSq_eq, Finset.expect_eq_sum_div_card]
  rw [integral_div, integral_finsetSum, ← Finset.expect_eq_sum_div_card]
  · exact Finset.expect_le Finset.univ_nonempty fun i _ => h i
  · exact fun i _ => loop_integrable ((cp i).norm.pow _)

open EllipticTwist DiskExit
open scoped UpperHalfPlane

/-- Subtract the value at the center of an analytic disk. -/
def perturbation [Finite X] [Nonempty X] {τ : ℍ} {r ε : ℝ} {p : X → ℂ}
    (P : SimultaneousExit X τ r p B ε) : DiskPerturbation X B where
  d z i := P.d z i - p i
  hol i := (P.hol i).sub analyticOnNhd_const
  zero i := by rw [P.zero, sub_self]
  budget := integral_meanSq_le _
    (fun i => (P.continuous_d i).sub continuous_const) P.moment

/-- Diameter for very fine readings. -/
def phaseRadius (k : ℝ) : ℝ := exp (-4 * k)

theorem phaseRadius_pos (k) : 0 < phaseRadius k := exp_pos _

theorem phaseRadius_le_one {k : ℝ} (hk : 1 ≤ k) : phaseRadius k ≤ 1 :=
  exp_le_one_iff.mpr (by linarith)

/-- Continuous loop with separated approximations on a square grid.
Scaling for k and an extra factor R: spacing ≍ 1/(√k R), budget
≲ 1/R², tolerance ≤ phaseRadius/R. -/
structure LatticeLoop (k R B ε : ℝ) (p : X → ℂ) {Y : Type*} [MetricSpace Y] [Space Y]
    (hit : (X → ℂ) → Y) (miss : Y) where
  perturbation : DiskPerturbation X B
  loop : C(Circle, Y)
  q : Circle → ℝ
  nonneg (z : Circle) : 0 ≤ q z
  cont : Continuous q
  small : ∫ z, q z ∂circleMeasure ≤ ε
  mem (z : Circle) (s : Set Y) (hc : Geoconvex s)
    (hh : ∀ d : X → ℂ,
      (∀ i j, d i ≠ d j → (1/2)/(√k * R) ≤ dist (d i) (d j)) →
      (∀ i, dist (p i + perturbation.d z i) (d i) ≤ phaseRadius k / R) →
      hit d ∈ s)
    (hm : 1/4 < q z → miss ∈ s) : loop z ∈ s

universe u v

theorem exists_latticeLoop (ell : Elliptic) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {k R ε : ℝ}, 1 ≤ k → 1 ≤ R → 0 < ε →
      ∀ {X : Type u} [Finite X] [Nonempty X] (p : X → ℂ)
      {Y : Type v} [MetricSpace Y] [Space Y]
      (hit : (X → ℂ) → Y) (miss : Y),
        Nonempty (LatticeLoop k R (C / R^2) ε p hit miss) := by
  obtain ⟨C, c, h⟩ := ell
  refine ⟨C * 9, by positivity, ?_⟩
  intro k R ε hk hR he X _ _ p Y _ _ hit miss
  have k0 : 0 < k := by positivity
  have R0 : 0 < R := by positivity
  let a := √k * R
  have ha : 0 < a := by dsimp [a]; positivity
  let b := (a : ℂ)⁻¹
  have nb : ‖b‖ = a⁻¹ := by simp [b, abs_of_pos ha]
  let τ := UpperHalfPlane.I
  have im : τ.im = 1 := rfl
  have hτ : 1/2 ≤ τ.im := by rw [im]; norm_num
  let r := exp (-(8 * k))
  have hr : 0 < r := exp_pos _
  have r1 : r ≤ 1/8 := by
    dsimp [r]
    rw [exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp (8*k)])
  have r2 : 2 * r ≤ phaseRadius k := by
    rw [← le_div_iff₀ hr, phaseRadius, ← exp_sub]
    linarith [add_one_le_exp (-4*k - -(8*k))]
  have hd : Disks (lat τ) r (C * (9*k)) := by
    refine (h τ hτ r hr).mono ?_
    rw [im, mul_one, show log r = _ from log_exp _, abs_neg, abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left (by linarith) c.le
  obtain ⟨P⟩ := hd.cast hτ hr r1 (fun i => a * p i) he
  have eq : ‖b‖ ^ 2 * (C * (9*k)) = C * 9 / R ^ 2 := by
    rw [nb, inv_pow, mul_pow √k, sq_sqrt k0.le]
    field_simp
  let d (n : X → IntRow) (i : X) := b * lat τ (n i)
  refine ⟨⟨((perturbation P).scale b).mono eq.le, P.loop (fun n => hit (d n)) miss,
    P.q, P.nonneg, P.continuous_q, P.small, ?_⟩⟩
  have db (u v : ℂ) : dist (b * u) (b * v) = a⁻¹ * dist u v := by
    rw [dist_eq_norm, ← mul_sub, norm_mul, nb, dist_eq_norm]
  intro z s hc hh hm
  refine P.loop_mem hc (fun hz => hh _ ?_ ?_) hm
  · intro i j ne
    unfold d at *
    have hn : P.n z i ≠ P.n z j := fun e => ne (by rw [e])
    rw [db, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (lat_sep hτ hn) (inv_pos.mpr ha).le
  · intro i
    change dist (p i + b * (P.d z i - a * p i)) (b * _) ≤ _
    have hba : b * a = 1 := inv_mul_cancel₀ (by exact_mod_cast ha.ne')
    rw [mul_sub, ← mul_assoc b, hba, one_mul, add_sub_cancel, db]
    have : R ≤ a := le_mul_of_one_le_left R0.le (by simpa using sqrt_le_sqrt hk)
    rw [← div_eq_inv_mul]
    exact div_le_div₀ (phaseRadius_pos k).le ((P.near z hz i).le.trans r2) R0 this

/-! ## Budget arithmetic -/

structure CircleIntegralBound (f : Circle → ℝ) (B : ℝ) : Prop where
  cont : Continuous f
  le : ∫ z, f z ∂circleMeasure ≤ B

namespace CircleIntegralBound

variable {f g : Circle → ℝ}

theorem mono (h : CircleIntegralBound f B) (le : B ≤ B') : CircleIntegralBound f B' :=
  ⟨h.cont, h.le.trans le⟩

theorem smaller (h : CircleIntegralBound f B) (cg : Continuous g) (le : ∀ z, g z ≤ f z) :
    CircleIntegralBound g B :=
  ⟨cg, (integral_mono (loop_integrable cg) (loop_integrable h.cont) le).trans h.le⟩

theorem const (a : ℝ) : CircleIntegralBound (fun _ => a) a :=
  ⟨continuous_const, by simp⟩

theorem add (h : CircleIntegralBound f B) (k : CircleIntegralBound g B') :
    CircleIntegralBound (fun z => f z + g z) (B + B') :=
  ⟨h.cont.add k.cont, by
    rw [integral_add (loop_integrable h.cont) (loop_integrable k.cont)]
    exact add_le_add h.le k.le⟩

theorem mul (h : CircleIntegralBound f B) {a : ℝ} (ha : 0 ≤ a) :
    CircleIntegralBound (fun z => a * f z) (a * B) :=
  ⟨continuous_const.mul h.cont, by
    rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left h.le ha⟩

/-- L² contraction. -/
theorem sq (h : CircleIntegralBound f B) (cg : Continuous g) (le : ∀ z, g z ^ 2 ≤ f z)
    {a : ℝ} (ha : 0 ≤ a) (bd : a ≤ ∫ z, g z ∂circleMeasure) :
    a ^ 2 ≤ B := by
  have low : CircleIntegralBound (fun z => 2 * a * g z + -(a^2)) B := by
    refine h.smaller (by fun_prop) fun z => le_trans ?_ (le z)
    nlinarith [sq_nonneg (g z - a)]
  have := low.le
  have cp : Continuous (fun z => 2 * a * g z) := by fun_prop
  rw [integral_add (loop_integrable cp) (integrable_const _),
    integral_const_mul, integral_const] at this
  simp only [probReal_univ, one_smul] at this
  nlinarith

theorem sq_center [MetricSpace X] [WSpace X] (h : CircleIntegralBound f B)
    (l : C(Circle, X)) (x : X) (le : ∀ z, dist (l z) x ^ 2 ≤ f z) :
    dist (wCenter l) x ^ 2 ≤ B :=
  h.sq (l.continuous.dist continuous_const) le dist_nonneg (wCenter_dist_le l x)

end CircleIntegralBound

theorem DiskPerturbation.integral_bound [Finite X] (s : DiskPerturbation X B) :
    CircleIntegralBound (fun z : Circle => meanSq (s.d z)) B :=
  ⟨s.continuous_boundaryMeanSq, s.budget⟩

theorem DiskPerturbation.add_integral_bound [Finite X] (s : DiskPerturbation X B) (p : X → ℂ) :
    CircleIntegralBound (fun z : Circle => meanSq (fun i => p i + s.d z i)) (2 * (meanSq p + B)) :=
  (((CircleIntegralBound.const (meanSq p)).add s.integral_bound).mul zero_le_two).smaller
    (continuous_meanSq fun i => continuous_const.add (s.cont i))
    (fun _ => meanSq_add _ _)

end OAI.NumberTheory.Transcendence.Schanuel.PhaseTest

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.PhaseTest.Decoding
section

/-!
# Decoding by analytic disks

A vector can be decoded at a state when the state belongs to every
geodesically convex set containing the readings that approximate the
vector in mean square. We allow an analytic perturbation on a disk and
take the center of the resulting loop of states. We prove stability under
products and existence with logarithmic bounds on length and squared distance.
-/

section
noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.PhaseTest

open OAI.Analysis.FiniteMean

open Circuit CAT Real
open scoped Alphabet

variable {X Y S S' : Type}

/-! ## Entropy to refine a statistic -/

section Packing

open OAI.NumberTheory.Transcendence.MixedTate.Interpolation

variable [Alphabet X]

theorem meanSq_unif (q : X → ℂ) :
    meanSq q = (unif X).avg (fun i => ‖q i‖ ^ 2) := by
  let := Fintype.ofFinite X
  rw [unif_eq, Law.avg_uniform, meanSq, tsum_fintype, Nat.card_eq_fintype_card]
  rfl

theorem meanSq_cmp (q d : X → ℂ) :
    meanSq d ≤ 2 * (meanSq q + meanSq (fun i => q i - d i)) := by
  simpa using meanSq_sub q (fun i => q i - d i)

variable {s : X → S} {d q : X → ℂ} {r R : ℝ}

theorem FiberSeparated.shannon_le (h : FiberSeparated s d r) (hr : 0 < r) (hR : 1 ≤ R) :
    shannon (fun i => (s i, d i)) ≤ shannon s +
      (2 * log R + 8 + 4 / (R^2 * r^2) * meanSq d) := by
  rw [meanSq_unif]
  exact H_fiberSeparated _ hr h hR

theorem FiberSeparated.shannon_le_of_near (h : FiberSeparated s d ((1/2) / R)) (hR : 1 ≤ R)
    (near : meanSq (fun i => q i - d i) ≤ 4) :
    shannon (fun i => (s i, d i)) ≤ shannon s +
      (2 * log R + 136 + 32 * meanSq q) := by
  refine (h.shannon_le (by positivity) hR).trans ?_
  have he : 4 / (R^2 * ((1/2)/R)^2) = 16 := by field_simp; norm_num
  rw [he]
  linarith [meanSq_cmp q d]

theorem FiberSeparated.resolve (h : FiberSeparated s d (1/2)) (hr : 0 < r) (hr1 : r ≤ 1)
    (near : meanSq (fun i => q i - d i) ≤ 4 * r^2) :
    ∃ (T : Type) (t : X → T) (p : X → ℂ), Refines t s ∧ Refines t p ∧
      (∀ i, ‖q i - p i‖ ≤ r) ∧ shannon t ≤ shannon s + (160 + 32 * meanSq q) := by
  let f i := q i - d i
  let g i := cell r (f i)
  let t i := ((s i, d i), g i)
  refine ⟨_, t, q ∘ Function.invFun t ∘ t, .trans .fst .fst,
    .of_comp (g := q ∘ Function.invFun t), ?_, ?_⟩
  · intro i
    let j := Function.invFun t (t i)
    have : t i = t j := (Function.invFun_eq ⟨i, rfl⟩).symm
    simp only [t, Prod.mk.injEq] at this
    have : dist (q i) (q j) < r := by
      simpa only [f, this.1.2, dist_sub_right] using cell_diam hr this.2
    exact (dist_eq_norm ..).symm.trans_le this.le
  · have gbd : shannon g ≤ 24 := by
      refine (H_cell (unif X) f r le_rfl).trans ?_
      rw [log_one, ← meanSq_unif]
      change meanSq f ≤ _ at near
      field_simp
      linarith
    refine (shannon_pair_le _ _).trans ?_
    have hd := FiberSeparated.shannon_le_of_near (s := s) (d := d) (q := q) (R := 1) (by rwa [div_one]) le_rfl
      (near.trans (by nlinarith))
    rw [log_one] at hd
    linarith

end Packing

/-! ## Decoding predicate -/

variable {A : StateSpace} [Alphabet X] [Alphabet Y]

/-- `x` lies in the geodesically convex hull of readings refining `s` and decoding
`q` up to mean square error `ρ`. -/
def Decodes (x : A X) (s : X → S) (q : X → ℂ) (ρ : ℝ) : Prop :=
  ∀ c : Set (A X), Geoconvex c →
  (∀ (T : Type) (t : X → T) (d : X → ℂ), Refines t s → Refines t d →
    meanSq (fun i => q i - d i) ≤ ρ → A.read t 1 ∈ c) →
    x ∈ c

/-- `x` is the center of a loop decoding `p` plus an analytic perturbation.
`B` bounds its mean square on the circle. The decoding error is at most `ρ` in mean square. -/
def DiskDecodable (x : A X) (s : X → S) (p : X → ℂ) (B ρ : ℝ) : Prop :=
  ∃ (v : DiskPerturbation X B) (u : C(Circle, A X)), x = wCenter u ∧
    ∀ z : Circle, Decodes (u z) s (fun i => p i + v.d z i) ρ

namespace DiskDecodable

variable {x : A X} {y : A Y} {s : X → S} {p : X → ℂ} {B ρ B' ρ' : ℝ}

theorem nonneg (h : DiskDecodable x s p B ρ) : 0 ≤ B :=
  h.choose.nonneg

theorem mem (h : DiskDecodable x s p B ρ) {c : Set (A X)} (gc : Geoconvex c) (wc : WClosed c)
    (r : ∀ (T : Type) (t : X → T), Refines t s → A.read t 1 ∈ c) :
    x ∈ c := by
  obtain ⟨_, u, rfl, hu⟩ := h
  exact wc u fun z => hu z c gc fun T t _ h _ _ => r T t h

theorem read (A : StateSpace) (h : Refines s p) :
    DiskDecodable (A.read s 1) s p 0 0 := by
  refine ⟨DiskPerturbation.zeroPerturbation X, .const _ _, (wCenter_const _).symm,
    fun _ _ _ g => g _ s p (.refl _) h ?_⟩
  simp [DiskPerturbation.zeroPerturbation, meanSq_zero]

theorem mono (h : DiskDecodable x s p B ρ) (b : B ≤ B') (r : ρ ≤ ρ') :
    DiskDecodable x s p B' ρ' := by
  obtain ⟨v, u, h, hu⟩ := h
  exact ⟨v.mono b, u, h, fun z c gc g => hu z c gc fun _ _ _ r₁ r₂ m =>
    g _ _ _ r₁ r₂ (m.trans r)⟩

theorem coarsen (h : DiskDecodable x s p B ρ) {s' : X → S'} (r : Refines s s') :
    DiskDecodable x s' p B ρ := by
  obtain ⟨v, u, h, hu⟩ := h
  exact ⟨v, u, h, fun z c gc g => hu z c gc fun _ _ _ r₁ r₂ =>
    g _ _ _ (r₁.trans r) r₂⟩

theorem scale (h : DiskDecodable x s p B ρ) (a : ℂ) :
    DiskDecodable x s (fun i => a * p i) (‖a‖^2 * B) (‖a‖^2 * ρ) := by
  obtain ⟨v, u, h, hu⟩ := h
  refine ⟨v.scale a, u, h, fun z c gc g => hu z c gc fun _ _ d r₁ r₂ m =>
    g _ _ (fun i => a * d i) r₁ (r₂.trans (.of_comp (g := (a * ·)))) ?_⟩
  simpa only [DiskPerturbation.scale, ← mul_add, ← mul_sub, meanSq_mul]
    using mul_le_mul_of_nonneg_left m (sq_nonneg ‖a‖)

private lemma preim {U V : Type*} [MetricSpace U] [MetricSpace V] [Space U] [Space V]
    {f : U → V} (hf : Isometry f) {c : Set V} (gc : Geoconvex c) :
    Geoconvex {u | f u ∈ c} := by
  intro u hu v hv t
  exact Set.mem_ofPred.mpr ((hf.map_chord u v t).symm ▸ gc hu hv t)

set_option maxHeartbeats 700000 in
theorem reindex (h : DiskDecodable x s p B ρ) (e : X ≃ Y) :
    DiskDecodable (run e x) (s ∘ e.symm) (p ∘ e.symm) B ρ := by
  obtain ⟨v, u, rfl, hu⟩ := h
  have w := PreservesInterpolation.wMap_run (X := A) e
  let U : C(Circle, A Y) := ⟨_, w.continuous.comp u.continuous⟩
  refine ⟨v.equiv e.symm, U, w.map u U (fun _ => rfl), ?_⟩
  intro z c gc g
  apply hu z {a | run e a ∈ c} (preim (isometry_run (X := A) e) gc)
  intro T t d r₁ r₂ m
  change run e (A.read t 1) ∈ c
  rw [A.run_read _ _ zero_le_one]
  refine g T (t ∘ e.symm) (d ∘ e.symm) (r₁.comp _) (r₂.comp _) ?_
  exact (meanSq_equiv e.symm (fun i => p i + v.d z i - d i)).trans_le m






set_option maxHeartbeats 700000 in
theorem prod (h : DiskDecodable x s p B ρ) {s' : Y → S'} {p' : Y → ℂ} (h' : DiskDecodable y s' p' B' ρ') :
    DiskDecodable (show A (X × Y) from Wiring.pack x y) (Prod.map s s') (fun i : X × Y => p i.1 + p' i.2) (B+B') (ρ+ρ') := by
  obtain ⟨v, u, rfl, hu⟩ := h
  obtain ⟨v', u', rfl, hu'⟩ := h'
  have w := PreservesInterpolation.wMap_pack (X := A) (A := X) (B := Y)
  refine ⟨v.prod v', ⟨_, w.continuous.comp (u.continuous.prodMk u'.continuous)⟩,
    w.map u u' _ (fun _ => rfl), fun z c gc g =>
      hu z _ (preim (isometry_pack_right (u' z)) gc) fun _ t d s₁ r₁ m =>
      hu' z _ (preim (isometry_pack_left (A.read t 1)) gc) fun _ t' d' s₂ r₂ m' =>
        Set.mem_ofPred.mpr ?_⟩
  let f i := p i + v.d z i - d i
  let f' i := p' i + v'.d z i - d' i
  rw [← A.read_pair _ _ zero_le_one]
  refine g _ _ (fun i => d i.1 + d' i.2 + (mean f' - mean (v'.d z))) ?_ ?_ ?_
  · intro i j e; exact Prod.ext (s₁ (congrArg Prod.fst e)) (s₂ (congrArg Prod.snd e))
  · intro i j e
    dsimp only
    rw [r₁ (congrArg Prod.fst e), r₂ (congrArg Prod.snd e)]
  · calc
      _ = meanSq (fun i : X × Y => f i.1 + (f' i.2 - mean f')) := by
        apply congrArg meanSq
        funext i
        dsimp only [DiskPerturbation.prod, DiskPerturbation.center, f, f']
        ring
      _ ≤ _ := by
        rw [meanSq_prod_add _ (mean_center f')]
        exact add_le_add m ((meanSq_center_le f').trans m')

end DiskDecodable

/-! ## Attainment -/

private theorem length_center (u : C(Circle, A X)) :
    A.length (wCenter u) = ∫ z, A.length (u z) ∂circleMeasure := by
  simp only [A.length_def, MeasureTheory.integral_neg,
    Line.bus_wCenter _ (fun _ => A.parallel (u _))]

theorem DiskDecodable.dist_sq {x : A X} {s : X → S} {p : X → ℂ} {B ρ}
    (h : DiskDecodable x s p B ρ) :
    dist x (A.read s 1) ^ 2 ≤ A.length x - shannon s := by
  refine h.mem (c := {x | dist x (A.read s 1) ^ 2 ≤ A.length x - shannon s}) ?_ ?_ ?_
  · intro a ha b hb t
    simp only [Set.mem_ofPred, dist_comm _ (A.read s 1), StateSpace.length_chord] at *
    have h₀ := t.prop.1
    have h₁ := sub_nonneg.mpr t.prop.2
    refine (cn a b t _).trans ((sub_le_self _ (by positivity)).trans ?_)
    linear_combination (1-(t:ℝ))*ha + (t:ℝ)*hb
  · intro u hu
    have l : CircleIntegralBound (fun z => A.length (u z)) (A.length (wCenter u)) :=
      ⟨A.continuous_length.comp u.continuous, (length_center u).symm.le⟩
    simpa only [Set.mem_ofPred, sub_eq_add_neg] using
      (l.add (.const (-shannon s))).sq_center u (A.read s 1) hu
  · intro T t rt
    rw [Set.mem_ofPred, A.dist_read_of_refines rt zero_le_one, A.length_read t zero_le_one,
      one_pow, one_mul, one_mul]

theorem exists_diskDecodable (ell : DiskExit.Elliptic) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (A : StateSpace) {k R : ℝ}, 1 ≤ k → 1 ≤ R →
      ∀ {X S : Type} [Alphabet X] (s : X → S) (p : X → ℂ),
        ∃ x : A X, DiskDecodable x s p (C / R^2) ((phaseRadius k / R)^2) ∧
        A.length x ≤ shannon s + log k + 2 * log R + 137 + 64 * (meanSq p + C / R^2) := by
  obtain ⟨C, c, h⟩ := exists_latticeLoop.{0,1} ell
  refine ⟨C, c, ?_⟩
  intro A k R hk hR X S _ s p
  have w := width_nonneg X
  let ε := (4 * width X + 1)⁻¹
  have e : 0 < ε := by unfold ε; positivity
  obtain ⟨F⟩ := h hk hR e p
    (fun d => A.read (fun i => (s i, d i)) 1)
    (A.read (@id X) 1)
  refine ⟨wCenter F.loop, ⟨F.perturbation, F.loop, rfl, fun z c gc g =>
    F.mem z c gc (fun d _ near => g _ _ d .fst .snd (meanSq_le fun i =>
      (dist_eq_norm ..).symm.trans_le (near i))) fun _ =>
      g _ _ (fun i => p i + F.perturbation.d z i) .id .id ?_⟩, ?_⟩
  · simp only [sub_self, meanSq_zero]; exact sq_nonneg _
  rw [length_center]
  let b := shannon s + (2 * log (√k * R) + 136)
  have q : CircleIntegralBound F.q ε := ⟨F.cont, F.small⟩
  have a := ((CircleIntegralBound.const b).add ((F.perturbation.add_integral_bound p).mul (a := 32) (by norm_num))).add
    (q.mul (a := 4 * width X) (by positivity))
  refine ((a.smaller (A.continuous_length.comp F.loop.continuous) ?_).le).trans ?_
  swap
  · unfold b
    have e1 : 4 * width X * ε ≤ 1 := by unfold ε; field_simp; linarith
    rw [log_mul (by positivity) (by positivity), log_sqrt (by positivity)]
    linarith
  intro z
  have hc (B : ℝ) : Geoconvex {x : A X | A.length x ≤ B} := by
    intro a ha b hb t
    rw [Set.mem_ofPred, A.length_chord]
    exact (add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr t.prop.2))
      (mul_le_mul_of_nonneg_left hb t.prop.1)).trans_eq (by ring)
  have r : 1 ≤ √k * R := one_le_mul_of_one_le_of_one_le (by simpa using sqrt_le_sqrt hk) hR
  refine F.mem z _ (hc _) ?_ ?_
  · intro d sep near
    rw [Set.mem_ofPred, A.length_read _ zero_le_one, one_mul]
    have t : phaseRadius k / R ≤ 1 :=
      (div_le_one (by positivity)).mpr ((phaseRadius_le_one hk).trans hR)
    rw [add_assoc (shannon s)]
    refine le_add_of_le_of_nonneg ?_ (mul_nonneg (by positivity) (F.nonneg z))
    refine FiberSeparated.shannon_le_of_near (fun i j _ => sep i j) r ?_
    refine (meanSq_le (C := 1) fun i =>
      (dist_eq_norm ..).symm.trans_le ((near i).trans t)).trans ?_
    norm_num
  · intro hz
    rw [Set.mem_ofPred, A.length_read _ zero_le_one, one_mul, shannon_id]
    have hb : 0 ≤ b := by unfold b; linarith [shannon_nonneg s, log_nonneg r]
    exact le_add_of_nonneg_of_le (add_nonneg hb (mul_nonneg (by positivity) (meanSq_nonneg _)))
      (by nlinarith only [w, hz])

end OAI.NumberTheory.Transcendence.Schanuel.PhaseTest

end
end
end
