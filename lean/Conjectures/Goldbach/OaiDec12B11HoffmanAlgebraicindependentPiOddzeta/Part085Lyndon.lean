import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part023PowBound
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part033TWordsExp
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part076Words

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Defs
section

/-!
# Multiple zeta values and target statements

Here indices are in the **increasing** convention, so the condition ≥ 2 is on the
last entry. Hoffman words are encoded by `List Bool`, with `false` for 3 and
`true` for 2. Thus the Bool order agrees with the alphabet order 3 < 2 specified
for Lyndon words. See paper 2, `thm:headline`, `thm:mzv-generators`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman

/-- Empty or positive entries with last entry ≥ 2. -/
def Admissible (s : List ℕ) : Prop :=
  (∀ k ∈ s, 0 < k) ∧ ∀ k, s.getLast? = some k → 2 ≤ k

/-- Defining summand. Values of `m` are shifted up by one. -/
def mzvTerm (s : List ℕ) (m : {m : Fin s.length → ℕ // StrictMono m}) : ℝ :=
  ∏ i : Fin s.length, 1 / ((m.val i : ℝ) + 1) ^ (s.get i)

/-- Multiple zeta value. Used on admissible inputs. -/
def mzv (s : List ℕ) : ℝ := ∑' m, mzvTerm s m

/-- Letter in the alphabet 3 < 2. -/
def digit (b : Bool) : ℕ := if b then 2 else 3

def digits (w : List Bool) : List ℕ := w.map digit

/-- Hoffman-word weight. -/
def weight (w : List Bool) : ℕ := (digits w).sum

/-- The Hoffman family, including weight zero. -/
def hoffman (w : List Bool) : ℂ := mzv (digits w)

/-- Nonempty, lexicographically smaller than each proper nonempty suffix. -/
def Lyndon (w : List Bool) : Prop :=
  w ≠ [] ∧ ∀ v, v ≠ [] → v ≠ w → v <:+ w → w < v

/-- Lyndon words with at least two threes. -/
abbrev Multi := {w : List Bool // Lyndon w ∧ 2 ≤ w.count false}

/-- The family S in `thm:mzv-generators`. -/
def genS : ℕ ⊕ Multi → ℂ
  | .inl n => riemannZeta (2 * n + 3)
  | .inr w => hoffman w.1

/-- π² together with S. -/
def generators : Option (ℕ ⊕ Multi) → ℂ
  | none => (Real.pi : ℂ) ^ 2
  | some j => genS j

def generatorsWeight : Option (ℕ ⊕ Multi) → ℕ
  | none => 2
  | some (.inl n) => 2 * n + 3
  | some (.inr w) => weight w.1

variable (E : Type*) [Field E] [Algebra E ℂ]

/-- Span in a given weight. -/
def mzvSpace (n : ℕ) : Submodule E ℂ :=
  Submodule.span E {z | ∃ s, Admissible s ∧ s.sum = n ∧ (mzv s : ℂ) = z}

/-- E-algebra of multiple zeta values. -/
def mzvAlgebra : Subalgebra E ℂ :=
  Algebra.adjoin E {z | ∃ s, Admissible s ∧ (mzv s : ℂ) = z}

def HoffmanBasisOver : Prop :=
  LinearIndependent E hoffman ∧
  (mzvAlgebra E).toSubmodule = Submodule.span E (Set.range hoffman) ∧
  ∀ n,
    mzvSpace E n = Submodule.span E (hoffman '' {w | weight w = n}) ∧
    (Module.finrank E (mzvSpace E n) : ℚ) =
      PowerSeries.coeff n
        ((1 - PowerSeries.X ^ 2 - PowerSeries.X ^ 3 : PowerSeries ℚ)⁻¹)

def FreeGeneratorsOver : Prop :=
  AlgebraicIndependent E generators ∧
  mzvAlgebra E = Algebra.adjoin E (Set.range generators) ∧
  ∀ n, mzvSpace E n =
    Submodule.span E
      ((fun d : Option (ℕ ⊕ Multi) →₀ ℕ => d.prod (fun i k => generators i ^ k)) ''
        {d | d.sum (fun i k => generatorsWeight i * k) = n})

/-! ## Targets -/

/-- First assertion of `thm:headline`. -/
def PiOddIndependent : Prop :=
  AlgebraicIndependent qbar
    (fun
      | (none : Option ℕ) => (Real.pi : ℂ)
      | some n => riemannZeta (2 * n + 3))

/-- The Hoffman basis assertion of `thm:headline`, also recording weight dimensions.
Linear independence here is over all weights simultaneously. -/
def HoffmanBasis : Prop :=
  HoffmanBasisOver ℚ ∧ HoffmanBasisOver qbar

/-- The polynomial-algebra assertions over ℚ and over qbar in
`thm:mzv-generators`. The monomial description in each weight is included as well. -/
def FreeGenerators : Prop :=
  FreeGeneratorsOver ℚ ∧ FreeGeneratorsOver qbar

def MZVTranscendence : Prop :=
  ∀ s, Admissible s → s ≠ [] → Transcendental qbar (mzv s : ℂ)

/-- Series convergence, including conventions in depths 0 and 1. -/
def MZVSeries : Prop :=
  (∀ s, Admissible s → Summable (mzvTerm s)) ∧
  mzv [] = 1 ∧
  ∀ n : ℕ, 2 ≤ n → (mzv [n] : ℂ) = riemannZeta n

end OAI.NumberTheory.Transcendence.MixedTate.Hoffman

end
end
end

-- OAI.NumberTheory.Transcendence.MixedTate.Hoffman.KZ
section

/-!
# Analytic input for the Hoffman argument

The two-letter alphabet here indexes the two forms `dt/t` (false) and
`dt/(t-1)` (true). Words in iterated integrals run in **reverse**
chronological order. (They should not be confused with the other use of
Bool, in *indices* for the Hoffman family.)

`IsKZ` collects the properties of KZ endpoint integrals used here;
`Realization` links them to multiple zeta values.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman

open OAI.NumberTheory.Transcendence.Curves Filter Topology

/-- The regularized limit at 1 (from the left). -/
def RegAt (f : ℝ → ℂ) (z : ℂ) : Prop :=
  ∃ p : Polynomial ℂ, p.eval 0 = z ∧
    Tendsto (fun t => f t - p.eval (Real.log (1 - t) : ℂ)) (𝓝[<] 1) (𝓝 0)

/-- Properties of the single-variable family used to identify KZ values. -/
structure IsKZPath (A : Words ℂ Bool) (F : List Bool → ℝ → ℂ) : Prop where
  nil {t : ℝ} (ht : t ∈ Set.Ioo 0 1) : F [] t = 1
  deriv (b : Bool) (w : List Bool) {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    HasDerivAt (F (b :: w)) (F w t / (t - (if b then 1 else 0 : ℂ))) t
  at_zero (w : List Bool) (hw : w.getLast? = some true) :
    Tendsto (F w) (𝓝[>] 0) (𝓝 0)
  regularize (w : List Bool) : RegAt (F w) (A w)

def dual (w : List Bool) : List Bool := w.reverse.map Bool.not

/-- Properties used of the analytic associator. -/
structure IsKZ (A : Words ℂ Bool) : Prop extends IsShuffle A where
  letter (b : Bool) : A [b] = 0
  duality (w : List Bool) : A w = (-1) ^ w.length * A (dual w)
  path : ∃ F, IsKZPath A F

/-- Symbol of an index (entries are positive). -/
def code (s : List ℕ) : List Bool :=
  s.reverse.flatMap (fun k => List.replicate (k - 1) false ++ [true])

/-- Assembly node: coefficient formula. -/
def Realization : Prop :=
  ∀ A, IsKZ A → ∀ s, Admissible s →
    A (code s) = (-1) ^ s.length * (mzv s : ℂ)

end OAI.NumberTheory.Transcendence.MixedTate.Hoffman

end
end
end

-- OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor
section

/-!
# Arithmetic input for the Hoffman argument

We need a certain cocycle and transport of rational relations. The
intended source is absolute Galois acting on a path torsor, at the
prime 2. Think of the straight path δ : 0 → 1 with tangential ends
in the thrice punctured line. Use categorical composition form, so
the **rightmost** path is traversed first. Loops based at 0 live in
a noncommutative power-series algebra via Magnus coordinates: the loop
around 0 goes to 1 + X, the loop around 1 (transported via δ) goes
to 1 + Y. The action is recorded by h(σ) for the difference loop
δ⁻¹ σ(δ), and by φ(σ) for the endomorphism on loops based at 0.

Here we isolate the properties used in deducing independence.
Explicit formulas for φ are only needed for a few cyclotomic characters.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman

open OAI.NumberTheory.Transcendence.Curves Series

/-- Period of a positive loop. -/
def period : ℂ := 2 * Real.pi * Complex.I

/-- Tuple of word periods together with one extra number. -/
def tuple (A : Words ℂ Bool) (z : ℂ) : Option (List Bool) → ℂ
  | none => z
  | some w => A w

/-- Cocycle with transport property. -/
structure Actor (A : Words ℂ Bool) (Γ : Type*) [Group Γ] [TopologicalSpace Γ] where
  kz : IsKZ A
  compact : CompactSpace Γ
  ι : (ℤ_[2]) →+* ℂ
  injective : Function.Injective ι

  /-- Cyclotomic character -/
  χ : Γ →* (ℤ_[2])
  /-- Complex conjugation -/
  c : Γ
  g : Γ
  χ_c : χ c = -1
  χ_g : χ g = 5
  continuous_χ : Continuous χ

  h : Γ → Words (ℤ_[2]) Bool
  φ : Γ → Words (ℤ_[2]) Bool →ₐ[(ℤ_[2])] Words (ℤ_[2]) Bool
  continuous_h (w : List Bool) : Continuous fun s => h s w
  aug_h (s : Γ) : aug (h s) = 1
  h_one : h 1 = 1
  h_mul (s t : Γ) : h (s * t) = h s * φ s (h t)
  h_c : h c = 1

  aug_φ (s : Γ) (a) : aug (φ s a) = aug a
  φ_ker {s : Γ} (hs : χ s = 1) :
    φ s (1 + X false) = 1 + X false ∧
    h s * φ s (1 + X true) = (1 + X true) * h s
  φ_g :
    φ g (1 + X false) = (1 + X false) ^ 5 ∧
    h g * φ g (1 + X true) = (1 + X true) ^ 5 * h g
  φ_c (b : Bool) : (1 + X b) * φ c (1 + X b) = 1

  /-- From loops to their iterated-integral series -/
  ψ : Words ℂ Bool →ₐ[ℂ] Words ℂ Bool
  aug_ψ (a) : aug (ψ a) = aug a
  ψ_X : ψ (1 + X false) = exp (period • X false)
  ψ_Y : A * ψ (1 + X true) = exp (period • X true) * A

  transfer (s : Γ) (p : MvPolynomial (Option (List Bool)) ℚ) :
    MvPolynomial.aeval (tuple A period) p = 0 →
    MvPolynomial.aeval (tuple (A * ψ (Series.map ι (h s))) (ι (χ s) * period)) p = 0

/-- Assembly node: existence of the cocycle with the required properties. -/
def ActorAssembly : Prop :=
  ∃ (A : Words ℂ Bool) (Γ : Type) (_ : Group Γ) (_ : TopologicalSpace Γ),
    Nonempty (Actor A Γ)

end OAI.NumberTheory.Transcendence.MixedTate.Hoffman

end
end
end

-- OAI.NumberTheory.Transcendence.MixedTate.Hoffman.PolylogCoeff
section

/-!
# An elementary three-letter polylogarithm, via series

Preparations for the confluence argument based on Minoru Hirose,
*Confluence relations, Hoffman basis over ℤ_(2), and the
Deligne–Drinfeld conjecture*, arXiv:2610.23719. We will only need
confluence for certain words and give a direct proof with series.

Our polylogarithms are functions of a parameter t, with the three
letters corresponding to poles at 0, 1 and 1/t (the third letter
comes in many colors for combinatorial purposes). We use the power
series in the **endpoint** variable; here we give definitions,
bounds and continuity, including the asymptotic needed when the last
two poles merge. The differential formula comes later.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman

/-! ## Index encoding -/

variable {s : List ℕ}

@[simp] theorem code_nil : code [] = [] := rfl

theorem code_append (s t : List ℕ) : code (s ++ t) = code t ++ code s := by
  simp [code]

theorem code_singleton (k : ℕ) :
    code [k] = List.replicate (k-1) false ++ [true] := by
  simp [code]

@[simp] theorem code_count_true (s : List ℕ) : (code s).count true = s.length := by
  induction s using List.reverseRecOn with
  | nil => simp
  | append_singleton s k ih => simp [code_append, code_singleton, ih, List.count_replicate]

theorem code_length (hs : ∀ k ∈ s, 0 < k) : (code s).length = s.sum := by
  induction s using List.reverseRecOn with
  | nil => simp
  | append_singleton s k ih =>
    rw [code_append, code_singleton]
    simp [or_imp, forall_and] at hs
    simp
    rw [ih hs.1]
    omega

theorem code_end (s : List ℕ) : (code s).getLast? ≠ some false := by
  cases s with
  | nil => simp
  | cons k s =>
    rw [show k :: s = [k] ++ s from rfl, code_append, code_singleton, ← List.append_assoc]
    simp

theorem Admissible.code_head (hs : Admissible s) :
    (code s).head? ≠ some true := by
  cases s using List.reverseRecOn with
  | nil => simp
  | append_singleton s k =>
    have := hs.2 k (by simp)
    rw [code_append, code_singleton, show k-1 = (k-2)+1 by omega, List.replicate_succ]
    simp

namespace Confluence

/-! ## Alphabet -/

inductive Letter
  | X
  | Y
  | Z (i : ℕ)
deriving DecidableEq

open Letter

abbrev W := List Letter

def merge : Letter → Bool
  | X => false
  | _ => true

def pureLetter : Bool → Letter
  | false => X
  | true => Y

def aux : Bool → Letter
  | false => X
  | true => Z 0

@[simp] theorem merge_aux (b : Bool) : merge (aux b) = b := by cases b <;> rfl
@[simp] theorem merge_false (a : Letter) : merge a = false ↔ a = X := by
  cases a <;> simp [merge]

def EndOK (w : W) : Prop := w.getLast? ≠ some X

structure Legal (w : W) : Prop where
  ok : EndOK w
  first : w.head? ≠ some Y

/-- The first run (until X) has no Y. -/
def Safe : W → Prop
  | [] => True
  | X :: _ => True
  | Y :: _ => False
  | Z _ :: w => Safe w

def IsPure (w : W) : Prop := ∀ i, Z i ∉ w

variable {w : W} {a : Letter} {v : List Bool}

@[simp] theorem legal_nil : Legal [] := ⟨by simp [EndOK], by simp⟩

theorem endOK_cons :
    EndOK (a :: w) ↔ EndOK w ∧ (w = [] → a ≠ X) := by
  cases w <;> simp [EndOK]

theorem legal_cons :
    Legal (a :: w) ↔ EndOK (a :: w) ∧ a ≠ Y := by
  exact ⟨fun h => ⟨h.ok, by simpa using h.first⟩,
    fun h => ⟨h.1, by simpa using h.2⟩⟩

theorem legal_aux (hv : v.getLast? ≠ some false) : Legal (v.map aux) := by
  constructor
  · rw [EndOK, List.getLast?_map]
    rcases h : v.getLast? with _|(_|_) <;> simp_all [aux]
  · rw [List.head?_map]
    simp [Option.map_eq_some_iff, aux]

theorem endOK_merge : (w.map merge).getLast? ≠ some false ↔ EndOK w := by
  simp [EndOK, Option.map_eq_some_iff]

theorem merge_head :
    (w.map merge).head? ≠ some true ↔ w.head?.getD X = X := by
  rw [List.head?_map]
  cases w.head? <;> simp

/-! ## Coefficients -/

open Finset

/-- Inverse pole (only for nonzero pole). -/
def r (a : Letter) (t : ℝ) : ℝ := if a = Y then 1 else t

def f (t : ℝ) : W → ℕ → ℝ
  | [] => fun n => if n = 0 then 1 else 0
  | a :: w => fun n =>
      if a = X then f t w n / n
      else -(∑ m ∈ range n, r a t ^ (n-m) * f t w m) / n

@[simp] theorem f_nil (t : ℝ) (n : ℕ) : f t [] n = if n = 0 then 1 else 0 := rfl

@[simp] theorem f_X (t : ℝ) (w : W) (n : ℕ) :
    f t (X :: w) n = f t w n / n := rfl

theorem f_cons {a : Letter} (ha : a ≠ X) (t : ℝ) (w : W) (n : ℕ) :
    f t (a :: w) n =
      -(∑ m ∈ range n, r a t ^ (n-m) * f t w m) / n := by
  exact ite_eq_right ha

@[simp] theorem f_zero (t : ℝ) (w : W) : f t w 0 = if w = [] then 1 else 0 := by
  cases w <;> rw [f] <;> simp

theorem differentiable_f (w : W) (n : ℕ) :
    Differentiable ℝ (fun t => f t w n) := by
  induction w generalizing n with
  | nil => exact differentiable_const _
  | cons a w ih =>
    by_cases ha : a = X
    · subst a; exact (ih n).div_const _
    simp_rw [f_cons ha]
    refine .div_const (.neg (.fun_sum (fun m _ => .mul (.pow ?_ _) (ih m)))) _
    unfold r
    by_cases a = Y <;> simp [*]

/-! ## Bounds -/

variable {t : ℝ} {n : ℕ}

/-- A convenient majorant, the inverse square root shape being preserved by averaging. -/
def major (d n : ℕ) : ℝ := (4:ℝ)^d / Real.sqrt (n + 1)

theorem major_pos (d n : ℕ) : 0 < major d n := by unfold major; positivity

theorem major_succ (d n : ℕ) : major d n ≤ major (d+1) n := by
  unfold major; gcongr <;> simp

theorem summable_major (d : ℕ) : Summable (fun n => major d n / n) := by
  refine ((Real.summable_one_div_nat_rpow.mpr
    (show 1 < (1:ℝ)/2 + 1 by norm_num)).mul_left ((4:ℝ)^d)).of_nonneg_of_le
      (fun n => div_nonneg (major_pos d n).le (by positivity)) ?_
  intro n
  rcases n.eq_zero_or_pos with rfl|hn
  · simp; positivity
  unfold major
  rw [Real.rpow_add (by positivity), Real.rpow_one, ← Real.sqrt_eq_rpow, mul_one_div,
    div_div]
  gcongr
  simp

open Real (sqrt) in
theorem avg_major (d n : ℕ) :
    (∑ m ∈ range n, major d m) / n ≤ major (d+1) n := by
  have hsum (k : ℕ) : (∑ m ∈ range k, major d m) ≤ (4:ℝ)^d * (2 * sqrt k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ]
      apply (add_le_add_left ih _).trans
      rw [major, div_eq_mul_inv, ← mul_add, Nat.cast_succ]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← le_sub_iff_add_le', inv_eq_one_div, div_le_iff₀ (by positivity)]
      nlinarith [Real.sq_sqrt (show 0 ≤ (k:ℝ) by positivity),
        Real.sq_sqrt (show 0 ≤ (k:ℝ)+1 by positivity)]
  rcases n.eq_zero_or_pos with rfl|hn
  · simpa using (major_pos (d+1) 0).le
  rw [div_le_iff₀ (by positivity)]
  apply (hsum n).trans
  rw [major, pow_succ, mul_div_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith [Real.sq_sqrt (show 0 ≤ (n:ℝ) by positivity),
    Real.sq_sqrt (show 0 ≤ (n:ℝ)+1 by positivity),
    show (1:ℝ) ≤ n by exact_mod_cast hn]

theorem div_nat_le {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : x / n ≤ x := by
  cases n with
  | zero => simpa
  | succ n => exact div_le_self hx (by simp)

private theorem avg_bound {g : ℕ → ℝ} {d : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ m < n, |g m| ≤ major d m * c) :
    |-(∑ m ∈ range n, g m) / n| ≤ major (d+1) n * c := by
  rw [abs_div, abs_neg, Nat.abs_cast]
  apply le_trans _ (mul_le_mul_of_nonneg_right (avg_major d n) hc)
  rw [div_mul_eq_mul_div, sum_mul]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun m hm => h m (mem_range.mp hm))

theorem r_mem (ht : t ∈ Set.Icc 0 1) (a : Letter) :
    t ≤ r a t ∧ r a t ≤ 1 := by unfold r; split <;> simp [ht.2]

theorem abs_f_le (ht : t ∈ Set.Icc 0 1) (w : W) (n : ℕ) :
    |f t w n| ≤ major w.length n := by
  induction w generalizing n with
  | nil => cases n <;> simp [major]
  | cons a w ih =>
    by_cases h : a = X
    · subst a
      rw [f_X, abs_div, Nat.abs_cast]
      exact (div_nat_le (abs_nonneg _) n).trans ((ih n).trans (major_succ ..))
    rw [f_cons h, ← mul_one (major _ _)]
    refine avg_bound zero_le_one fun m _ => ?_
    obtain ⟨h₁,h₂⟩ := r_mem ht a
    rw [abs_mul, abs_pow, abs_of_nonneg (ht.1.trans h₁), mul_one]
    exact le_trans (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀
      (ht.1.trans h₁) h₂)) (ih _)

/-! ## Convergence -/

open Filter Topology

theorem tendsto_major (d : ℕ) : Tendsto (major d) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop))

open Real (sqrt) in
private theorem major_backward (d m k : ℕ) :
    major d m ≤ major d (m+k) * (k+1) := by
  unfold major
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Nat.cast_add, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  ring_nf
  nlinarith [show 0 ≤ (m:ℝ) * k^2 by positivity]

/-- A is a compact parameter interval bound, which can extend to 1 for
words not beginning with a nonzero pole letter. -/
def Usable (w : W) (A : ℝ) : Prop :=
  A ∈ Set.Ico (0:ℝ) 1 ∨ (A = 1 ∧ w.head?.getD X = X)

theorem Legal.bound (hw : Legal w) {A : ℝ} (hA : Usable w A) :
    ∃ C : ℝ, ∀ t ∈ Set.Icc 0 A, ∀ n, n * |f t w n| ≤ major w.length n * C := by
  have ha : A ≤ 1 := hA.elim (fun h => h.2.le) fun h => h.1.le
  cases w with
  | nil => exact ⟨0, fun t _ n => by cases n <;> simp⟩
  | cons x w =>
    cases x with
    | Y => exact False.elim (hw.first rfl)
    | X =>
      refine ⟨1, fun t ht n => ?_⟩
      rw [f_X, abs_div, Nat.abs_cast, mul_one]
      rcases n.eq_zero_or_pos with rfl|hn
      · simpa using (major_pos _ _).le
      rw [mul_div_cancel₀ _ (by positivity)]
      exact (abs_f_le ⟨ht.1,ht.2.trans ha⟩ _ _).trans (major_succ ..)
    | Z i =>
      have ⟨ha₀,ha₁⟩ : A ∈ Set.Ico (0:ℝ) 1 := by
        simpa [Usable] using hA
      let g (k : ℕ) : ℝ := (k+1) * A^k
      have gs : Summable g := by
        have hz : ‖A‖ < 1 := by rwa [Real.norm_of_nonneg ha₀]
        simpa [g, add_mul] using (summable_pow_mul_geometric_of_norm_lt_one 1 hz).add
          (summable_geometric_of_norm_lt_one hz)
      refine ⟨∑' k, g k, fun t ht n => ?_⟩
      rw [f_cons (by simp), abs_div, abs_neg, Nat.abs_cast,
        show r (Z i) t = t from rfl]
      have s : (∑ m ∈ range n, g (n-m)) ≤ ∑' k, g k := by
        rw [← sum_image]
        · exact gs.sum_le_tsum _ (fun k _ => by unfold g; positivity)
        · intro k hk m hm h
          simp only [mem_coe, mem_range] at hk hm
          omega
      apply le_trans _ (mul_le_mul_of_nonneg_left s (major_pos ..).le)
      rcases n.eq_zero_or_pos with rfl|hn
      · simp
      rw [mul_div_cancel₀ _ (by positivity), mul_sum]
      refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun m hm => ?_)
      rw [abs_mul, abs_pow, abs_of_nonneg ht.1, mul_comm]
      unfold g
      rw [← mul_assoc]
      have hmaj := major_backward (Z i :: w).length m (n-m)
      rw [Nat.add_sub_of_le (mem_range.mp hm).le] at hmaj
      exact mul_le_mul (((abs_f_le ⟨ht.1,ht.2.trans ha⟩ _ _).trans (major_succ ..)).trans hmaj)
        (pow_le_pow_left₀ ht.1 ht.2 _) (pow_nonneg ht.1 _) (le_trans (major_pos ..).le hmaj)

/-- Three-letter polylogarithm (for legal w and usable parameter t). -/
def G (w : W) (t : ℝ) : ℝ := ∑' n, f t w n

@[simp] theorem G_nil (t : ℝ) : G [] t = 1 := by simp [G]

variable {A : ℝ}

theorem Legal.majorized (hw : Legal w) (hA : Usable w A) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ n, ∀ t ∈ Set.Icc 0 A, ‖f t w n‖ ≤ u n := by
  obtain ⟨C, h⟩ := hw.bound hA
  refine ⟨fun n => if n = 0 then 1 else major w.length n / n * C, ?_, ?_⟩
  · refine (summable_congr_atTop ?_).mpr ((summable_major w.length).mul_right C)
    filter_upwards [eventually_ne_atTop 0] with n hn using ite_eq_right hn
  intro n t ht
  rcases n.eq_zero_or_pos with rfl|hn
  · simp; split <;> simp
  dsimp only
  rw [ite_eq_right hn.ne', div_mul_eq_mul_div, le_div_iff₀' (by positivity), Real.norm_eq_abs]
  exact h t ht n

theorem Legal.summable (hw : Legal w) (ht : Usable w t) :
    Summable (f t w) := by
  obtain ⟨_, hu, h⟩ := hw.majorized ht
  have h0 : 0 ≤ t := ht.elim (fun x => x.1) (fun x => by simp [x.1])
  exact hu.of_norm_bounded (fun n => h n t ⟨h0, le_rfl⟩)

theorem Legal.uniform (hw : Legal w) (hA : Usable w A) :
    TendstoUniformlyOn (fun k t => ∑ n ∈ range k, f t w n) (G w)
      atTop (Set.Icc 0 A) := by
  obtain ⟨_, hu, h⟩ := hw.majorized hA
  exact tendstoUniformlyOn_tsum_nat hu h

theorem Legal.decay (hw : Legal w) (hA : Usable w A) :
    TendstoUniformlyOn (fun n t => n * f t w n) (fun _ => 0)
      atTop (Set.Icc 0 A) := by
  obtain ⟨C, h⟩ := hw.bound hA
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [((tendsto_major w.length).mul_const C).eventually
    (gt_mem_nhds (by simpa using hε))] with n hn t ht
  rw [dist_zero_left, norm_mul, Real.norm_natCast, Real.norm_eq_abs]
  exact (h t ht n).trans_lt hn

theorem Legal.continuousOn (hw : Legal w) (hA : Usable w A) :
    ContinuousOn (G w) (Set.Icc 0 A) := by
  refine (hw.uniform hA).continuousOn (Eventually.frequently
    (Eventually.of_forall fun k => Continuous.continuousOn ?_))
  exact continuous_finsetSum _ (fun n _ => (differentiable_f w n).continuous)

theorem Legal.at_zero (hw : Legal w) :
    Tendsto (G w) (𝓝[>] 0) (𝓝 (G w 0)) := by
  exact (hw.continuousOn (A := 1/2) (.inl (by constructor <;> norm_num))
    0 ⟨le_rfl, by norm_num⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGT (by norm_num))

theorem Legal.at_one (hw : Legal w) (h : w.head?.getD X = X) :
    Tendsto (G w) (𝓝[<] 1) (𝓝 (G w 1)) := by
  exact (hw.continuousOn (.inr ⟨rfl, h⟩) 1 ⟨zero_le_one, le_rfl⟩).mono_of_mem_nhdsWithin
    (Icc_mem_nhdsLT zero_lt_one)

/-! ## Merger at 1 -/

def merged (w : W) : W := (w.map merge).map aux

@[simp] theorem merged_nil : merged [] = [] := rfl

theorem merged_X (w : W) : merged (X :: w) = X :: merged w := rfl
theorem merged_cons (ha : a ≠ X) (w : W) :
    merged (a :: w) = Z 0 :: merged w := by cases a <;> first | rfl | contradiction

theorem Legal.merged (hw : Legal w) : Legal (merged w) :=
  legal_aux (endOK_merge.mpr hw.ok)

theorem f_diff_le (ht : t ∈ Set.Icc 0 1) (w : W) (n : ℕ) :
    |f t w n - f t (merged w) n| ≤ major w.length n * (1 - t^n) := by
  have h (k : ℕ) : 0 ≤ 1 - t^k := sub_nonneg.mpr (pow_le_one₀ ht.1 ht.2)
  induction w generalizing n with
  | nil =>
    rw [merged_nil, sub_self, abs_zero]
    exact mul_nonneg (major_pos ..).le (h n)
  | cons a w ih =>
    by_cases ha : a = X
    · subst a
      rw [merged_X, f_X, f_X, ← sub_div, abs_div, Nat.abs_cast]
      exact le_trans (div_nat_le (abs_nonneg _) n) <| (ih n).trans
        (mul_le_mul_of_nonneg_right (major_succ ..) (h n))
    rw [merged_cons ha, f_cons ha, f_cons (by simp), ← sub_div, neg_sub_neg, ← neg_sub,
        ← sum_sub_distrib, show r (Z 0) t = t by rfl]
    refine avg_bound (h n) fun m hm => ?_
    have ⟨h₁,h₂⟩ := r_mem ht a
    calc
      _ ≤ |r a t ^ (n-m) * f t w m - t ^ (n-m) * f t w m| +
          |t ^ (n-m) * f t w m - t ^ (n-m) * f t (merged w) m| := abs_sub_le ..
      _ ≤ (1 - t ^ (n-m)) * major w.length m + t ^ (n-m) * (major w.length m * (1-t^m)) := by
        have hpow := pow_nonneg ht.1 (n-m)
        rw [← sub_mul, ← mul_sub, abs_mul, abs_mul,
          abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ ht.1 h₁ _)), abs_of_nonneg hpow]
        gcongr
        · exact h _
        · exact pow_le_one₀ (ht.1.trans h₁) h₂
        · exact abs_f_le ht w m
        · exact ih m
      _ = _ := by
        have : t^(n-m) * t^m = t^n := by rw [← pow_add, Nat.sub_add_cancel hm.le]
        rw [← this]; ring

private theorem geom_aux (ht : t ∈ Set.Icc 0 1) {m : ℕ} (hm : m ≤ n) :
    t^(n-m) * ((1-t^m)/m) ≤ (1-t^n)/n := by
  rcases m.eq_zero_or_pos with rfl|h
  · simp
    exact div_nonneg (sub_nonneg.mpr (pow_le_one₀ ht.1 ht.2)) (by positivity)
  have bound (k : ℕ) : 1 - t^k ≤ k*(1-t) := by
    induction k with
    | zero => simp
    | succ k ih =>
      push_cast
      rw [pow_succ]
      nlinarith [ht.2, sub_nonneg.mpr (pow_le_one₀ ht.1 ht.2 (n := k))]
  induction n, hm using Nat.le_induction with
  | base => simp
  | succ n hm ih =>
    have hn := lt_of_lt_of_le h hm
    rw [Nat.succ_sub hm, pow_succ', mul_assoc]
    apply (mul_le_mul_of_nonneg_left ih ht.1).trans
    rw [← mul_div_assoc, pow_succ, div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    nlinarith [bound n, ht.2, sub_nonneg.mpr (pow_le_one₀ ht.1 ht.2 (n := n))]

theorem Safe.f_diff_le_div (hw : Safe w) (ht : t ∈ Set.Icc 0 1) (n : ℕ) :
    |f t w n - f t (merged w) n| ≤ major w.length n * ((1 - t^n) / n) := by
  have h (m : ℕ) : 0 ≤ (1-t^m) / m :=
    div_nonneg (sub_nonneg.mpr (pow_le_one₀ ht.1 ht.2)) (by positivity)
  induction w generalizing n with
  | nil =>
    rw [merged_nil, sub_self, abs_zero]
    exact mul_nonneg (major_pos ..).le (h n)
  | cons a w ih =>
    cases a with
    | Y => exact False.elim hw
    | X =>
      rw [merged_X, f_X, f_X, ← sub_div, abs_div, Nat.abs_cast]
      apply le_trans _ (mul_le_mul_of_nonneg_right (major_succ ..) (h n))
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (f_diff_le ht w n) (by positivity)
    | Z i =>
      rw [merged_cons (by simp), f_cons (by simp), f_cons (by simp), ← sub_div,
          neg_sub_neg, ← neg_sub, ← sum_sub_distrib]
      refine avg_bound (h n) fun m hm => ?_
      simp only [r, reduceCtorEq, ↓reduceIte]
      rw [← mul_sub, abs_mul, abs_pow, abs_of_nonneg ht.1]
      apply (mul_le_mul_of_nonneg_left (ih hw m) (pow_nonneg ht.1 _)).trans
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (geom_aux ht hm.le) (major_pos ..).le

theorem f_one_merged (w : W) (n : ℕ) : f 1 (merged w) n = f 1 w n := by
  symm; simpa [sub_eq_zero] using f_diff_le (t := 1) ⟨zero_le_one, le_rfl⟩ w n

theorem Safe.merger (h : Safe w) (hw : Legal w) :
    Tendsto (fun t => G w t - G (merged w) t) (𝓝[<] 1) (𝓝 0) := by
  have hc : ContinuousOn (fun t => ∑' n, (f t w n - f t (merged w) n)) (Set.Icc 0 1) := by
    refine continuousOn_tsum (fun n => ((differentiable_f w n).continuous.sub
      (differentiable_f (merged w) n).continuous).continuousOn)
      (summable_major w.length) ?_
    intro n t ht
    exact (h.f_diff_le_div ht n).trans (by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (major_pos ..).le
        (sub_le_self _ (pow_nonneg ht.1 _))) (by positivity))
  have hlim := (hc 1 ⟨zero_le_one, le_rfl⟩).mono_of_mem_nhdsWithin
    (Icc_mem_nhdsLT zero_lt_one)
  simp only [ContinuousWithinAt, f_one_merged, sub_self, tsum_zero] at hlim
  apply hlim.congr'
  filter_upwards [Ico_mem_nhdsLT zero_lt_one] with t ht
  exact (hw.summable (.inl ht)).tsum_sub (hw.merged.summable (.inl ht))

theorem IsPure.f_invariant (hp : IsPure w) (t : ℝ) (n : ℕ) : f t w n = f 1 w n := by
  induction w generalizing n with
  | nil => simp
  | cons a w ih =>
    have hp' : IsPure w := fun i hi => hp i (by simp [hi])
    cases a with
    | X => simp [ih hp']
    | Y => simp [f_cons, r, ih hp']
    | Z i => exact (hp i (by simp)).elim

theorem f_at_zero (hp : ¬ IsPure w) (n : ℕ) : f 0 w n = 0 := by
  unfold IsPure at hp
  obtain ⟨i,hi⟩ := not_forall_not.mp hp
  clear hp
  induction w generalizing n with
  | nil => simp at hi
  | cons a w ih =>
    cases a with
    | X => simp at hi; simp [ih _ hi]
    | Y => simp at hi; simp [f_cons, ih _ hi]
    | Z j =>
      rw [f_cons (by simp), sum_eq_zero]
      · simp
      · intro m hm
        have h := mem_range.mp hm
        simp [r, zero_pow (show n-m ≠ 0 by omega)]

theorem G_at_zero (hp : ¬ IsPure w) : G w 0 = 0 := by simp [G, f_at_zero hp]

end Confluence

end OAI.NumberTheory.Transcendence.MixedTate.Hoffman

end
end
end

-- OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Deletion
section

/-!
# Deletion operators

Preparations for the confluence argument based on Minoru Hirose,
*Confluence relations, Hoffman basis over ℤ_(2), and the
Deligne–Drinfeld conjecture*, arXiv:2610.23719.

Here we set up the algebraic differential operators for words, which
delete one letter at a time with a coefficient depending on the two
neighbors. We check their commutation laws locally (via an expansion
at the first two letters useful also later for the doubling argument).
We define the kernel condition: after applying any sequence of certain
deletions and projecting away all auxiliary letters, coefficients are
even. We'll show the kernel condition is stable under more operators,
corresponding roughly to Lemma 12 of Hirose's paper. We show it is stable
under doubling on legal words as well.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman

namespace Confluence
open Letter

/-- Integral polynomials in the letters (we don't need multiplication). -/
abbrev Poly := W →₀ ℤ

def word (w : W) : Poly := Finsupp.single w 1

@[simp] theorem word_apply (v w : W) : word v w = if v = w then 1 else 0 :=
  Finsupp.single_apply

variable {P Q : Poly} {w : W} {a b l : Letter}

section
variable {M : Type*} [AddCommGroup M]

/-- Linear extension. -/
def extend (f : W → M) : Poly →+ M := (Finsupp.linearCombination ℤ f).toAddMonoidHom

@[simp] theorem extend_word (f : W → M) (w : W) : extend f (word w) = f w := by
  simp [extend, word]

end

/-- Polynomial supported on the indicated words. -/
def On (p : W → Prop) (P : Poly) : Prop := ∀ ⦃w⦄, P w ≠ 0 → p w

namespace On

variable {p q : W → Prop}

theorem mono (hp : On p P) (h : ∀ w, p w → q w) : On q P :=
  fun _ hw => h _ (hp hw)

theorem and (hp : On p P) (hq : On q P) : On (fun w => p w ∧ q w) P :=
  fun _ hw => ⟨hp hw, hq hw⟩

theorem zero : On p 0 := fun _ hw => (hw rfl).elim

theorem single (hw : p w) : On p (word w) := by
  intro v hv
  simp at hv
  exact hv ▸ hw

theorem add (hp : On p P) (hq : On p Q) : On p (P + Q) := by
  intro w hw
  by_cases h : P w = 0
  · exact hq (by simpa [h] using hw)
  · exact hp h

theorem neg (hp : On p P) : On p (-P) :=
  fun _ hw => hp (by simpa using hw)

theorem sub (hp : On p P) (hq : On p Q) : On p (P - Q) := by
  rw [sub_eq_add_neg]; exact hp.add hq.neg

theorem smul (hp : On p P) (k : ℤ) : On p (k • P) :=
  fun _ hw => hp (fun h => hw (by simp [h]))

theorem sum {ι : Type*} {s : Finset ι} {f : ι → Poly} (h : ∀ i ∈ s, On p (f i)) :
    On p (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

theorem induct (h : On p P)
    {motive : Poly → Prop}
    (zero : motive 0)
    (word : ∀ w, p w → motive (word w))
    (add : ∀ P Q, motive P → motive Q → motive (P+Q))
    (neg : ∀ P, motive P → motive (-P)) : motive P := by
  let H : AddSubgroup Poly :=
    ⟨⟨⟨{P | motive P}, add _ _⟩, zero⟩, neg _⟩
  change P ∈ H
  rw [← P.sum_single, Finsupp.sum]
  refine H.sum_mem fun w hw => ?_
  replace hw := word w (h (Finsupp.mem_support_iff.mp hw))
  simpa [Confluence.word] using H.zsmul_mem (show Confluence.word w ∈ H from hw) (P w)

theorem map (h : On p P) {f : Poly →+ Poly} (hf : ∀ w, p w → On q (f (word w))) :
    On q (f P) := by
  refine h.induct (motive := fun P => On q (f P)) ?_ hf ?_ ?_
  · rw [map_zero]; exact zero
  · exact fun _ _ hp hq => by rw [map_add]; exact hp.add hq
  · exact fun _ hp => by rw [map_neg]; exact hp.neg

end On

theorem poly_induction {motive : Poly → Prop}
    (zero : motive 0) (word : ∀ w, motive (word w))
    (add : ∀ P Q, motive P → motive Q → motive (P+Q))
    (neg : ∀ P, motive P → motive (-P))
    (P : Poly) : motive P :=
  (show On (fun _ => True) P from fun _ _ => trivial).induct zero (fun w _ => word w) add neg

def cons (a : Letter) := extend (fun w => word (a :: w))

@[simp] theorem cons_word (a : Letter) (w : W) : cons a (word w) = word (a :: w) :=
  extend_word ..

/-! ## Deletion -/

abbrev Weight := Letter → Letter → ℤ

def head (w : W) : Letter := w.head?.getD X

@[simp] theorem head_nil : head [] = X := rfl
@[simp] theorem head_cons (a : Letter) (w : W) : head (a :: w) = a := rfl

def delAux (p : Weight) : W → Letter → Poly
  | [] => fun _ => 0
  | a :: w => fun l =>
      cons a (delAux p w a) + (p a l - p a (head w)) • word w

/-- Delete a letter a with coefficient p(a,left) − p(a,right),
where the left boundary is l, right boundary X. -/
def del (p : Weight) (l : Letter) : Poly →+ Poly :=
  extend fun w => delAux p w l

variable {p q : Weight}

@[simp] theorem del_nil (p : Weight) (l : Letter) : del p l (word []) = 0 := by
  rw [del, extend_word]; rfl

theorem del_cons (p : Weight) (l a : Letter) (w : W) :
    del p l (word (a :: w)) =
      cons a (del p a (word w)) + (p a l - p a (head w)) • word w := by
  simp only [del, extend_word]
  rfl

theorem del_add (p q : Weight) (l : Letter) (P : Poly) :
    del (p + q) l P = del p l P + del q l P := by
  induction P using poly_induction with
  | zero => simp
  | add _ _ hp hq => rw [map_add, map_add, map_add, hp, hq, add_add_add_comm]
  | neg _ hp => rw [map_neg, map_neg, map_neg, hp, neg_add]
  | word w =>
    induction w generalizing l with
    | nil => simp
    | cons a w ih =>
      rw [del_cons, del_cons, del_cons, ih, map_add]
      simp only [Pi.add_apply]
      rw [add_sub_add_comm, add_smul, add_add_add_comm]

def prev (l : Letter) (u : W) : Letter := u.getLast?.getD l

@[simp] theorem prev_nil : prev l [] = l := rfl
@[simp] theorem prev_cons : prev l (a :: w) = prev a w := by
  cases w <;> simp [prev]
  rw [List.getLast?_eq_some_getLast (by simp)]
  rfl

def Cut (p : Weight) (l : Letter) (w w' : W) : Prop :=
  ∃ u a v, w = u ++ a :: v ∧ w' = u ++ v ∧ p a (prev l u) ≠ p a (head v)

theorem on_del (p : Weight) (l : Letter) (w : W) :
    On (Cut p l w) (del p l (word w)) := by
  induction w generalizing l with
  | nil => rw [del_nil]; exact .zero
  | cons a w ih =>
    rw [del_cons]
    refine On.add ((ih a).map ?_) ?_
    · rintro _ ⟨u,b,v,rfl,rfl,h⟩
      rw [cons_word]
      exact .single ⟨a :: u, b, v, rfl, rfl, by simpa⟩
    · by_cases h : p a l = p a (head w)
      · rw [h, sub_self, zero_smul]; exact .zero
      · exact On.smul (.single ⟨[], a, w, rfl, rfl, h⟩) _

namespace Cut

variable {w' : W}

theorem sublist (h : Cut p l w w') : List.Sublist w' w := by
  obtain ⟨u,a,v,rfl,rfl,_⟩ := h
  exact (List.Sublist.refl u).append (List.sublist_cons_of_sublist a (List.Sublist.refl v))

theorem length (h : Cut p l w w') : w.length = w'.length + 1 := by
  obtain ⟨u,a,v,rfl,rfl,_⟩ := h
  simp; omega

theorem head_ok (h : Cut p l w w') (hw : w.head? ≠ some l) :
    w'.head? ≠ some l := by
  obtain ⟨u,a,v,rfl,rfl,h⟩ := h
  cases u with
  | nil =>
    simp at h ⊢
    intro hv
    simp [head,hv] at h
  | cons => simpa using hw

theorem end_ok (h : Cut p l w w') (hw : EndOK w) :
    EndOK w' := by
  obtain ⟨u,a,v,rfl,rfl,h⟩ := h
  cases v with
  | nil =>
    rw [List.append_nil]
    intro hu
    simp [prev,hu] at h
  | cons => simpa [EndOK] using hw

theorem cons_end_ok (h : Cut p l w w') (hw : EndOK w) :
    EndOK (l :: w') := by
  refine endOK_cons.mpr ⟨h.end_ok hw, ?_⟩
  rintro rfl rfl
  obtain ⟨u,a,v,_,he,h⟩ := h
  obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp he.symm
  simp at h

theorem legal (h : Cut p Y w w') (hw : Legal w) :
    Legal w' := ⟨h.end_ok hw.ok, h.head_ok hw.first⟩

end Cut

/-! ## Pure projection -/

open scoped Classical in
def proj : Poly →+ Poly :=
  extend fun w => if IsPure w then word w else 0

theorem IsPure.proj_eq (hp : IsPure w) : proj (word w) = word w := by
  rw [proj, extend_word, ite_eq_left hp]

theorem proj_eq_zero (hp : ¬ IsPure w) : proj (word w) = 0 := by
  rw [proj, extend_word, ite_eq_right hp]

theorem On.proj_zero (h : On (fun w => ¬ IsPure w) P) : proj P = 0 := by
  refine h.induct (motive := fun P => proj P = 0) (map_zero _) (fun w hw => proj_eq_zero hw) ?_ ?_
  · intro _ _ hp hq; rw [map_add,hp,hq,zero_add]
  · intro _ hp; rw [map_neg,hp,neg_zero]

def Base (a : Letter) : Prop := a = X ∨ a = Y

theorem IsPure.base (hp : IsPure w) (ha : a ∈ w) : Base a := by
  cases a
  · left; rfl
  · right; rfl
  · exact False.elim (hp _ ha)

/-- Projection vanishes when comparing neighbors X and Y gives no change. -/
theorem proj_del_zero (hp : ∀ a, p a X = p a Y) (P : Poly) :
    proj (del p Y P) = 0 := by
  induction P using poly_induction with
  | zero => simp
  | add _ _ h g => rw [map_add,map_add,h,g,zero_add]
  | neg _ h => rw [map_neg,map_neg,h,neg_zero]
  | word w =>
    refine ((on_del p Y w).mono ?_).proj_zero
    rintro _ ⟨u, a, v, -, rfl, h⟩ hpure
    have hb : Base (prev Y u) := by
      rw [prev]
      cases h : u.getLast? with
      | none => right; rfl
      | some => exact hpure.base (List.mem_append_left v (List.mem_of_getLast? h))
    have hb' : Base (head v) := by
      cases v
      · left; rfl
      · exact hpure.base (by simp)
    apply h
    rcases hb with e|e <;> rcases hb' with e'|e' <;> simp [e, e', hp]

private theorem diag_aux (hp : ∀ a b, a ≠ b → p a b = 0)
    (hw : EndOK (a :: w)) (l : Letter) :
    del p l (word (a :: w)) = (p a l) • word w := by
  induction w generalizing a l with
  | nil =>
    have h := (endOK_cons.mp hw).2 rfl
    simp [del_cons, hp a X h]
  | cons b w ih =>
    rw [del_cons, ih (endOK_cons.mp hw).1, map_zsmul, cons_word, head_cons]
    by_cases h : a = b
    · subst b
      rw [← add_smul]
      congr 1
      abel
    · rw [hp _ _ h, hp _ _ (Ne.symm h), zero_smul, zero_add, sub_zero]

/-- The diagonal of the kernel doesn't matter on legal words. -/
theorem On.del_congr (h : On Legal P) (hp : ∀ a b, a ≠ b → p a b = q a b) :
    del p Y P = del q Y P := by
  refine h.induct (motive := fun P => del p Y P = del q Y P) (by simp) ?_ ?_ ?_
  · intro w hw
    cases w with
    | nil => simp
    | cons a w =>
      have hdiag : ∀ a b, a ≠ b → (p - q) a b = 0 :=
        fun a b hab => sub_eq_zero.mpr (hp a b hab)
      conv_lhs => rw [← sub_add_cancel p q, del_add]
      rw [diag_aux hdiag hw.ok, hdiag a Y (legal_cons.mp hw).2, zero_smul, zero_add]
  · intro _ _ h g; rw [map_add,map_add,h,g]
  · intro _ h; rw [map_neg,map_neg,h]

/-- Unordered pair kernel. -/
def pair (a b : Letter) : Weight :=
  fun i j => if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then 1 else 0

theorem pair_comm (a b : Letter) : pair a b = pair b a := by
  funext i j
  simp [pair, or_comm]

abbrev D (a b : Letter) : Poly →+ Poly := del (pair a b) Y

theorem D_comm (a b : Letter) : D a b = D b a := by unfold D; rw [pair_comm]

theorem On.proj_YX (h : On Legal P) : proj (D Y X P) = 0 := by
  let p : Weight := fun a b => if (a = X ∨ a = Y) ∧ (b = X ∨ b = Y) then 1 else 0
  rw [D, h.del_congr (q := p)]
  · exact proj_del_zero (by simp [p]) P
  · intro a b ne
    cases a <;> cases b <;> first | rfl | contradiction

theorem On.del_legal (h : On Legal P) (p : Weight) : On Legal (del p Y P) :=
  h.map fun w hw => (on_del p Y w).mono (fun _ hc => hc.legal hw)

/-! ## Local second derivative and commutation -/

/-- Corner scalar in the second derivative. -/
def corner (p q : Weight) (l a b : Letter) : ℤ :=
  (q a l - q a b) * (p b l - p b a)

theorem del_cons_cons (p : Weight) (l a b : Letter) (P : Poly) :
    del p l (cons a (cons b P)) =
      cons a (del p a (cons b P)) + (p a l - p a b) • cons b P := by
  induction P using poly_induction with
  | zero => simp
  | add _ _ h g => simp only [map_add, h, g, smul_add]; rw [add_add_add_comm]
  | neg _ h => simp only [map_neg, h, smul_neg, neg_add]
  | word w => rw [cons_word, cons_word, del_cons, head_cons]

theorem del_del_cons (p q : Weight) (l a b : Letter) (w : W) :
    del p l (del q l (word (a :: b :: w))) =
      cons a (del p a (del q a (word (b :: w)))) +
        (p a l - p a b) • del q a (word (b :: w)) +
        (q a l - q a b) • del p a (word (b :: w)) +
        (corner p q l a b + corner q p (head w) a b) • word w := by
  rw [del_cons, del_cons, map_add, map_add, map_zsmul]
  simp only [map_add, map_zsmul, cons_word, del_cons_cons, head_cons, del_cons, corner]
  module

theorem del_commute (h : ∀ l a b, corner p q l a b = corner q p l a b)
    (l : Letter) (P : Poly) :
    del p l (del q l P) = del q l (del p l P) := by
  induction P using poly_induction with
  | zero => simp
  | add _ _ hp hq => simp only [map_add, hp, hq]
  | neg _ hp => simp only [map_neg, hp]
  | word w =>
    induction w generalizing l with
    | nil => simp
    | cons a w ih =>
      cases w with
      | nil => simp [del_cons]
      | cons b w =>
        rw [del_del_cons, del_del_cons, ih, h l, h (head w)]
        abel

theorem pair_symm (a b i j : Letter) : pair a b i j = pair a b j i := by
  simp [pair, and_comm, or_comm]

private theorem pair_corner_aux {i j : Letter}
    (hs : ∀ x y, q x y = q y x)
    (h : ∀ k, k ≠ i → k ≠ j → q k i = q k j)
    (l a b : Letter) :
    corner (pair i j) q l a b = corner q (pair i j) l a b := by
  unfold corner
  by_cases e : a = b
  · subst b; exact mul_comm ..
  by_cases e' : a = l
  · subst l; simp
  by_cases e'' : b = l
  · subst l; simp
  rw [hs b a, pair_symm _ _ b a]
  have kill (k x y : Letter) (kx : k ≠ x) (ky : k ≠ y) :
      pair i j x y * (q k y - q k x) = 0 := by
    unfold pair
    split
    · next he =>
        rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · rw [h _ kx ky, sub_self, mul_zero]
        · rw [h _ ky kx, sub_self, mul_zero]
    · rw [zero_mul]
  have h₁ := kill a b l e e'
  have h₂ := kill b a l (Ne.symm e) e''
  have h₃ := kill l a b (Ne.symm e') (Ne.symm e'')
  rw [hs b a] at h₂
  rw [hs l b, hs l a] at h₃
  linear_combination h₁ - h₂ + h₃

theorem D_triangle (i j k : Letter) (P : Poly) :
    D i j (D k i P + D k j P) = D k i (D i j P) + D k j (D i j P) := by
  unfold D
  rw [← del_add, ← del_add]
  apply del_commute
  refine pair_corner_aux (fun a b => ?_) (fun l h₁ h₂ => ?_)
  · simp only [Pi.add_apply]
    rw [pair_symm _ _ a b, pair_symm _ _ a b]
  · by_cases i = j
    · subst j; rfl
    · rename_i h
      simp [pair, h, Ne.symm h, h₁, h₂]

theorem D_disjoint {i j k l : Letter} (ik : i ≠ k) (il : i ≠ l)
    (jk : j ≠ k) (jl : j ≠ l) (P : Poly) :
    D i j (D k l P) = D k l (D i j P) := by
  apply del_commute
  refine pair_corner_aux (pair_symm _ _) ?_
  simp [pair, ik, il, jk, jl]

/-! ## Kernel

Fix an axis label (X or Y in applications). The kernel imposes that the
projection is even, and likewise after any succession of deletions using
pairs through the axis. -/

def level (a : Letter) : ℕ → AddSubgroup Poly
  | 0 => ⊤
  | n+1 =>
    let G := level a n
    { carrier := {P | Even (proj P) ∧ ∀ b, b ≠ a → D a b P ∈ G}
      zero_mem' := ⟨by simp, fun b _ => by rw [map_zero]; exact G.zero_mem⟩
      , add_mem' := by
        rintro _ _ ⟨hp,h⟩ ⟨hq,g⟩
        exact ⟨by rw [map_add]; exact hp.add hq,
          fun b ne => by rw [map_add]; exact G.add_mem (h b ne) (g b ne)⟩
      neg_mem' := by
        rintro _ ⟨hp,h⟩
        exact ⟨by rw [map_neg]; exact hp.neg,
          fun b ne => by rw [map_neg]; exact G.neg_mem (h b ne)⟩ }

/-- Test to all orders. -/
def kernel (a : Letter) : AddSubgroup Poly := ⨅ n, level a n

variable {n : ℕ}

theorem level_succ :
    P ∈ level a (n+1) ↔ Even (proj P) ∧ ∀ b, b ≠ a → D a b P ∈ level a n := by
  rw [level]; rfl

theorem level_zero : P ∈ level a 0 := by rw [level]; trivial

theorem mem_kernel : P ∈ kernel a ↔ ∀ n, P ∈ level a n :=
  AddSubgroup.mem_iInf

theorem kernel_proj (h : P ∈ kernel a) : Even (proj P) :=
  (level_succ.mp (mem_kernel.mp h 1)).1

theorem kernel_D (h : P ∈ kernel a) (hne : b ≠ a) : D a b P ∈ kernel a :=
  mem_kernel.mpr fun n => (level_succ.mp (mem_kernel.mp h (n+1))).2 b hne

theorem kernel_intro (hp : Even (proj P)) (h : ∀ b, b ≠ a → D a b P ∈ kernel a) :
    P ∈ kernel a := by
  refine mem_kernel.mpr ?_
  rintro (_|n)
  · exact level_zero
  · exact level_succ.mpr ⟨hp, fun b ne => mem_kernel.mp (h b ne) n⟩

theorem level_of_even (hp : Even P) : P ∈ level a n := by
  induction n generalizing P with
  | zero => exact level_zero
  | succ n ih => exact level_succ.mpr ⟨hp.map _, fun b _ => ih (hp.map _)⟩

private theorem kernel_overlap {i j : Letter} (hi : i ≠ a) (hj : j ≠ a)
    (h : P ∈ kernel a) (ih : D i j (D a i P) ∈ level a n) :
    D a i (D i j P) ∈ level a n := by
  have he := D_triangle a i j P
  rw [D_comm j a, D_comm j i, map_add] at he
  rw [eq_sub_of_add_eq' he]
  exact (level a n).sub_mem ((level a n).add_mem
    (mem_kernel.mp (kernel_D (kernel_D h hi) hj) n) ih)
    (mem_kernel.mp (kernel_D (kernel_D h hj) hi) n)

private theorem kernel_other {i j : Letter} (hi : i ≠ a) (hj : j ≠ a)
    (hp : ∀ P, P ∈ kernel a → Even (proj (D i j P))) (h : P ∈ kernel a) :
    D i j P ∈ kernel a := by
  refine mem_kernel.mpr fun m => ?_
  induction m generalizing P with
  | zero => exact level_zero
  | succ n ih =>
    refine level_succ.mpr ⟨hp P h, fun k hk => ?_⟩
    have hind := ih (kernel_D h hk)
    by_cases hki : k = i
    · subst k; exact kernel_overlap hi hj h hind
    by_cases hkj : k = j
    · subst k
      rw [D_comm i j] at hind ⊢
      exact kernel_overlap hj hi h hind
    rw [D_disjoint hi.symm hj.symm hki hkj]
    exact hind

private theorem kernel_exchange (hab : a = X ∧ b = Y ∨ a = Y ∧ b = X) :
    kernel a ≤ kernel b := by
  have hb : b ≠ a := by rcases hab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
  have aux (i : ℕ) (P) (h : P ∈ kernel a) : D b (Z i) P ∈ kernel a := by
    have hi : Z i ≠ a := by rcases hab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
    refine kernel_other hb hi ?_ h
    intro Q hQ
    have e : proj (D b (Z i) Q) + proj (D a (Z i) Q) = 0 := by
      rw [← map_add, D, D, ← del_add]
      exact proj_del_zero (fun c => by
        rcases hab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [pair]) Q
    rw [eq_neg_of_add_eq_zero_left e]
    exact (kernel_proj (kernel_D hQ hi)).neg
  intro P h
  refine mem_kernel.mpr fun m => ?_
  induction m generalizing P with
  | zero => exact level_zero
  | succ n ih =>
    refine level_succ.mpr ⟨kernel_proj h, fun k hk => ih ?_⟩
    by_cases e : k = a
    · rw [e, D_comm]
      exact kernel_D h hb
    have : ∃ i, k = Z i := by
      rcases hab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      cases k <;> first | contradiction | exact ⟨_,rfl⟩
    obtain ⟨i,rfl⟩ := this
    exact aux i P h

theorem kernel_eq : kernel X = kernel Y :=
  le_antisymm (kernel_exchange (.inl ⟨rfl,rfl⟩)) (kernel_exchange (.inr ⟨rfl,rfl⟩))

/-! ## Doubling

Insert X before each letter. We verify that the kernel test survives
doubling (on legal inputs). The local congruence is Hirose's Lemma 10
[cf. (4.2)], here derived by a corner computation.
-/

def twice : W → W
  | [] => []
  | a :: w => X :: a :: twice w

@[simp] theorem length_twice (w : W) : (twice w).length = 2 * w.length := by
  induction w <;> simp [twice, *, Nat.mul_add]

@[simp] theorem head_twice (w : W) : head (twice w) = X := by cases w <;> rfl

@[simp] theorem twice_nil : twice w = [] ↔ w = [] := by cases w <;> simp [twice]

@[simp] theorem twice_pure (w : W) : IsPure (twice w) ↔ IsPure w := by
  have pure (a : Letter) (v : W) : IsPure (a :: v) ↔ (∀ i, Z i ≠ a) ∧ IsPure v := by
    simp [IsPure, forall_and]
  induction w with
  | nil => rfl
  | cons => simp [twice, *]

theorem Legal.twice_legal (h : Legal w) : Legal (twice w) := by
  refine ⟨?_, by cases w <;> simp [twice]⟩
  suffices EndOK (twice w) ↔ EndOK w from this.mpr h.ok
  clear h
  induction w with
  | nil => rfl
  | cons => simp [twice, endOK_cons, *]

def doubleOp : Poly →+ Poly := extend fun w => word (twice w)

@[simp] theorem double_word (w : W) : doubleOp (word w) = word (twice w) :=
  extend_word ..

theorem On.double_legal (h : On Legal P) : On Legal (doubleOp P) :=
  h.map fun w hw => by rw [double_word]; exact .single hw.twice_legal

theorem double_cons (a : Letter) (P : Poly) :
    doubleOp (cons a P) = cons X (cons a (doubleOp P)) := by
  induction P using poly_induction <;> simp [*, twice]

theorem double_proj (P : Poly) :
    proj (doubleOp P) = doubleOp (proj P) := by
  induction P using poly_induction with
  | word w =>
    by_cases h : IsPure w
    · rw [double_word, h.proj_eq, double_word]; exact ((twice_pure w).mpr h).proj_eq
    · rw [double_word, proj_eq_zero h, map_zero]
      exact proj_eq_zero (by simpa using h)
  | _ => simp [*]

private theorem del_twice_zero (i : ℕ) (l : Letter) (w : W) :
    del (pair Y (Z i)) l (word (twice w)) = 0 := by
  induction w generalizing l with
  | nil => exact del_nil ..
  | cons a w ih =>
    rw [twice, del_cons, del_cons, ih, head_twice, sub_self]
    simp [pair]

theorem D_double_zero (i : ℕ) (P : Poly) :
    D Y (Z i) (doubleOp P) = 0 := by
  induction P using poly_induction with
  | word w => rw [double_word]; exact del_twice_zero ..
  | _ => simp [*]

private theorem cons_inner (p q : Weight) (a : Letter) (w : W) :
    cons X (del p X (del q X (word (a :: twice w)))) =
      cons X (cons a (del p a (del q a (word (twice w))))) +
        corner p q (head w) X a • word (twice w) := by
  cases w with
  | nil =>
    simp [twice, del_cons, corner]
  | cons b w =>
    rw [twice, del_del_cons]
    simp [corner, mul_comm]

/-- Off-diagonal this is the pair weight; we adjust one diagonal value. -/
private def adjusted (i : Letter) : Weight :=
  fun a b => pair Y i a (if a = Y ∧ b = Y then X else b)

private theorem corner_adjusted (i : Letter) (l a : Letter) :
    corner (pair Y i) (pair Y X) l X a =
      (if a = Y then adjusted i a X - adjusted i a l
        else adjusted i a l - adjusted i a X) := by
  by_cases ha : a = Y <;> by_cases hl : l = Y <;>
    simp [corner, ha, hl, adjusted, pair]

private theorem even_cross {i : Letter} (hi : i ≠ Y) (l a : Letter) (w : W) :
    Even ((pair Y i X l - pair Y i X a) • del (pair Y X) X (word (a :: twice w)) +
      (pair Y X X l - pair Y X X a) • del (pair Y i) X (word (a :: twice w))) := by
  cases i with
  | Y => contradiction
  | X => exact ⟨_, rfl⟩
  | Z i =>
    rw [del_cons (pair Y (Z i)), del_twice_zero, head_twice, sub_self]
    simp [pair]

private theorem even_corner (i l a b : Letter) :
    Even (corner (pair Y i) (pair Y X) l X a +
      corner (pair Y i) (pair Y X) b X a -
      (adjusted i a l - adjusted i a b)) := by
  rw [corner_adjusted, corner_adjusted]
  split
  · exact ⟨adjusted i a X - adjusted i a l, by ring⟩
  · exact ⟨adjusted i a b - adjusted i a X, by ring⟩

private theorem double_seq {i : Letter} (hi : i ≠ Y) (l : Letter) (w : W) :
    Even (del (pair Y i) l (del (pair Y X) l (word (twice w))) -
      doubleOp (del (adjusted i) l (word w))) := by
  induction w generalizing l with
  | nil => simp [twice]
  | cons a w ih =>
    rw [twice, del_del_cons, cons_inner, head_twice]
    rw [del_cons (adjusted i), map_add, double_cons, map_zsmul, double_word,
      show corner (pair Y X) (pair Y i) X X a = 0 by simp [corner], add_zero]
    have hsmul {k : ℤ} (hk : Even k) : Even (k • word (twice w)) := by
      obtain ⟨_, rfl⟩ := hk
      exact ⟨_, add_smul ..⟩
    have even_of {A B : Poly} (h : Even B) (he : A = B) : Even A := he.symm ▸ h
    refine even_of (((((ih a).map (cons a)).map (cons X)).add (even_cross hi l a w)).add
      (hsmul (even_corner i l a (head w)))) ?_
    simp only [map_sub, sub_smul, add_smul]
    abel

theorem On.double_twice {i : Letter} (hi : i ≠ Y) (h : On Legal P) :
    Even (D Y i (D Y X (doubleOp P)) - doubleOp (D Y i P)) := by
  have hc : D Y i P = del (adjusted i) Y P :=
    h.del_congr (by
      intro a b hab
      have h' : ¬ (a = Y ∧ b = Y) := fun he => hab (he.1.trans he.2.symm)
      rw [adjusted, ite_eq_right h'])
  rw [hc]
  clear hc h
  induction P using poly_induction with
  | zero => simp
  | word w => rw [double_word]; exact double_seq hi Y w
  | add _ _ h g =>
    simp only [map_add]
    rw [add_sub_add_comm]
    exact h.add g
  | neg _ h =>
    simp only [map_neg, neg_sub_neg]
    simpa only [neg_sub] using h.neg

/-- Doubling preserves the kernel (on legal polynomials). -/
theorem kernel_double (h : On Legal P) (hk : P ∈ kernel Y) :
    doubleOp P ∈ kernel Y := by
  refine mem_kernel.mpr fun n => ?_
  suffices doubleOp P ∈ level Y n ∧ D Y X (doubleOp P) ∈ level Y n from this.1
  induction n generalizing P with
  | zero => exact ⟨level_zero, level_zero⟩
  | succ n ih =>
    constructor
    · refine level_succ.mpr ⟨?_, fun i hi => ?_⟩
      · rw [double_proj]; exact (kernel_proj hk).map _
      · cases i with
        | Y => contradiction
        | X => exact (ih h hk).2
        | Z i => rw [D_double_zero]; exact (level Y n).zero_mem
    · refine level_succ.mpr ⟨?_, fun i hi => ?_⟩
      · rw [h.double_legal.proj_YX]; exact Even.zero
      · rw [← sub_add_cancel (D Y i (D Y X (doubleOp P))) (doubleOp (D Y i P))]
        exact (level Y n).add_mem (level_of_even (h.double_twice hi))
          (ih (h.del_legal _) (kernel_D hk hi)).1

end Confluence

end OAI.NumberTheory.Transcendence.MixedTate.Hoffman

end
end
end

-- OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Lyndon
section

/-!
# Lyndon factorization and the Hoffman weights

We need existence of descending factorization (to compare dimensions), not
uniqueness. Also we need a Lyndon-bracketing split respecting whether the
word has one or multiple threes. We give the resulting dimension
comparison in a reusable form: if the weight spaces defined by Hoffman
spans are multiplicative, and a family of numerical values indexed by
Lyndon words is algebraically independent up to a given weight, we
can express every Hoffman value up to that weight by a homogeneous
polynomial. With independence in all weights this also gives the
linear independence of the whole Hoffman family at once.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman

variable {u v w : List Bool}

@[simp] theorem digit_false : digit false = 3 := rfl
@[simp] theorem digit_true : digit true = 2 := rfl

theorem digit_ge (b : Bool) : 2 ≤ digit b := by cases b <;> simp

@[simp] theorem digits_nil : digits [] = [] := rfl
@[simp] theorem digits_cons (b : Bool) (w : List Bool) :
    digits (b :: w) = digit b :: digits w := rfl
@[simp] theorem digits_append (u v : List Bool) :
    digits (u ++ v) = digits u ++ digits v := List.map_append
@[simp] theorem digits_length (w : List Bool) : (digits w).length = w.length :=
  by simp [digits]

theorem admissible_digits (w : List Bool) : Admissible (digits w) := by
  have ge : ∀ n ∈ digits w, 2 ≤ n := by
    intro n h
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp h
    exact digit_ge _
  exact ⟨fun n hn => lt_of_lt_of_le (by decide) (ge n hn),
    fun n hn => ge n (List.mem_of_getLast? hn)⟩

@[simp] theorem weight_nil : weight [] = 0 := rfl
@[simp] theorem weight_cons (b : Bool) (w : List Bool) :
    weight (b :: w) = digit b + weight w := by simp [weight]
@[simp] theorem weight_append (u v : List Bool) : weight (u ++ v) = weight u + weight v := by
  simp [weight]

theorem weight_formula (w : List Bool) :
    weight w = 2 * w.length + w.count false := by
  induction w with
  | nil => simp
  | cons b w ih =>
    cases b <;> simp [ih] <;> omega

theorem length_le_weight (w : List Bool) : w.length ≤ weight w := by
  rw [weight_formula]; omega

theorem weight_ge_two (h : w ≠ []) : 2 ≤ weight w := by
  have := List.length_pos_iff.mpr h
  rw [weight_formula]; omega

theorem not_prefix_of_wt (hw : weight u = weight v) (hne : u ≠ v) :
    ¬ u <+: v := by
  rintro ⟨s,rfl⟩
  have : s = [] := by
    by_contra hn
    rw [weight_append] at hw
    exact absurd (weight_ge_two hn) (by omega)
  subst s; simp at hne

theorem lt_after_prefix (u : List Bool) :
    u ++ v < u ++ w ↔ v < w := by
  induction u with
  | nil => simp
  | cons _ _ ih => simp [ih]

theorem lt_append_left_of_not_prefix (h : u < v) (hp : ¬ u <+: v) (w : List Bool) :
    u ++ w < v := by
  induction u generalizing v with
  | nil => simp at hp
  | cons a u ih =>
    cases v with
    | nil => exact (asymm (List.nil_lt_cons a u) h).elim
    | cons b v =>
      rw [List.cons_append, List.cons_lt_cons_iff]
      rcases List.cons_lt_cons_iff.mp h with h | ⟨rfl,h'⟩
      · left; exact h
      · right
        refine ⟨rfl, ih h' ?_⟩
        simpa using hp

theorem Lyndon.append_lt (hv : Lyndon v) (hu : u ≠ []) (h : u < v) :
    u ++ v < v := by
  by_cases hp : u <+: v
  · obtain ⟨s,rfl⟩ := hp
    have hs : s ≠ [] := by rintro rfl; simp at h
    rw [lt_after_prefix]
    refine hv.2 s hs ?_ (List.suffix_append _ _)
    simpa using hu
  exact lt_append_left_of_not_prefix h hp v

/-- A least nonempty suffix. -/
private theorem least_suffix (base : List Bool) (hb : base ≠ []) :
    ∃ v, v <:+ base ∧ Lyndon v ∧ ∀ u, u <:+ base → u ≠ [] → v ≤ u := by
  let S := base.tails.toFinset.erase []
  have mem (v) : v ∈ S ↔ v ≠ [] ∧ v <:+ base := by simp [S]
  let v := S.min' (by exact ⟨base, (mem _).mpr ⟨hb, List.suffix_refl _⟩⟩)
  have hv := (mem v).mp (Finset.min'_mem _ _)
  have least (u) (hs : u <:+ base) (hu : u ≠ []) : v ≤ u :=
    Finset.min'_le _ _ ((mem u).mpr ⟨hu, hs⟩)
  exact ⟨v, hv.2, ⟨hv.1, fun u hn hne hs =>
    lt_of_le_of_ne (least u (hs.trans hv.2) hn) hne.symm⟩, least⟩

theorem le_append (u v : List Bool) : u ≤ u ++ v := by
  cases v with
  | nil => simp
  | cons a v =>
    have := (lt_after_prefix u).mpr (List.nil_lt_cons a v)
    simpa using this.le

abbrev Ly := {w : List Bool // Lyndon w}

/-- Descending factorization, also tracking a lower bound on factors. -/
private theorem exists_desc_aux (w : List Bool) (t : List Bool)
    (ht : ∀ v, v <:+ w → v ≠ [] → t ≤ v) :
    ∃ ws : List Ly, ws.Pairwise (· ≥ ·) ∧ (∀ x ∈ ws, t ≤ x.1) ∧
      ws.flatMap Subtype.val = w := by
  by_cases hw : w = []
  · exact ⟨[], by simp [hw]⟩
  obtain ⟨v, hsv, hv, least⟩ := least_suffix w hw
  have tv := ht v hsv hv.1
  obtain ⟨p,hp⟩ := hsv
  have hleast (u) (hs : u <:+ p) (hu : u ≠ []) : v ≤ u := by
    by_contra! hl
    exact not_lt_of_ge
      (least (u ++ v) (by rw [← hp]; obtain ⟨a,rfl⟩ := hs; exact ⟨a,(List.append_assoc ..).symm⟩)
        (List.append_ne_nil_of_right_ne_nil _ hv.1))
      (hv.append_lt hu hl)
  have dec : p.length < w.length := by
    rw [← hp]
    simpa using List.length_pos_iff.mpr hv.1
  obtain ⟨ws, hsorted, lower, rfl⟩ := exists_desc_aux p v hleast
  refine ⟨ws ++ [⟨v,hv⟩], ?_, ?_, by simpa using hp⟩
  · refine List.pairwise_append.mpr ⟨hsorted, by simp, ?_⟩
    intro a ha b hb
    obtain rfl := List.mem_singleton.mp hb
    exact lower a ha
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact tv.trans (lower x hx)
    obtain rfl := List.mem_singleton.mp hx
    exact tv
termination_by w.length

theorem exists_desc (w : List Bool) :
    ∃ ws : List Ly, ws.Pairwise (· ≥ ·) ∧ ws.flatMap Subtype.val = w := by
  obtain ⟨ws, hws, -, hflat⟩ := exists_desc_aux w [] (fun v _ _ => le_append [] v)
  exact ⟨ws, hws, hflat⟩

theorem Lyndon_singleton (b : Bool) : Lyndon [b] := by
  refine ⟨by simp, ?_⟩
  intro v hn hne hs
  exact False.elim (hne (hs.eq_of_length_le (List.length_pos_iff.mpr hn)))

theorem Lyndon.starts_three (hw : Lyndon w) (hn : w ≠ [true]) :
    ∃ u, w = false :: u := by
  rcases w with _ | ⟨(_|_),u⟩
  · exact (hw.1 rfl).elim
  · exact ⟨_,rfl⟩
  have hu : u ≠ [] := by rintro rfl; exact hn rfl
  obtain ⟨v,b,rfl⟩ : ∃ (v : List Bool) (b : Bool), u = v ++ [b] := by
    exact ⟨u.dropLast, u.getLast hu, (List.dropLast_append_getLast hu).symm⟩
  have h := hw.2 [b] (by simp) (by simp)
    (by exact ⟨true :: v,rfl⟩)
  rw [List.cons_lt_cons_iff] at h
  rcases h with h | ⟨_,h⟩
  · cases b <;> contradiction
  exact (not_lt_of_ge (le_append [] _) h).elim

theorem Lyndon.has_three (hw : Lyndon w) (hn : w ≠ [true]) :
    0 < w.count false := by
  obtain ⟨u,rfl⟩ := hw.starts_three hn
  simp

/-- Split a multi-three Lyndon word, retaining a three on each side.
Use the least suffix of the tail as right factor. -/
theorem Lyndon.split (hw : Lyndon w) (h : 2 ≤ w.count false) :
    ∃ u v, w = u ++ v ∧ Lyndon u ∧ Lyndon v ∧ u ≠ [true] ∧ v ≠ [true] ∧
      u ++ v < v ++ u := by
  obtain ⟨s,rfl⟩ := hw.starts_three (by rintro rfl; simp at h)
  have fm : false ∈ s := List.count_pos_iff.mp (by simpa using h)
  obtain ⟨v,hvs,hv,least⟩ := least_suffix s (List.ne_nil_of_mem fm)
  have nev : v ≠ false :: s := fun he => by
    have := hvs.length_le
    simp [he] at this
  have hlt := hw.2 v hv.1 nev (hvs.trans (List.suffix_cons ..))
  have vt : v ≠ [true] := by
    rintro rfl
    obtain ⟨p,t,e⟩ := List.append_of_mem fm
    exact not_lt_of_ge (least (false :: t) ⟨p,e.symm⟩ (by simp))
      (List.cons_lt_cons_iff.mpr (.inl (by decide)))
  obtain ⟨r,rfl⟩ := hvs
  let u := false :: r
  refine ⟨u,v,rfl,?_,hv,by simp [u],vt,hlt.trans_le (le_append v u)⟩
  refine ⟨by simp [u], ?_⟩
  intro b bn bne hbs
  by_contra! bu
  have bv : b < v := lt_of_le_of_lt (bu.trans (le_append u v)) hlt
  have hbs' : b <:+ r := by
    rcases hbs with ⟨(_ | ⟨a,p⟩),hbs⟩
    · exact (bne hbs).elim
    exact ⟨p,(List.cons.inj hbs).2⟩
  have sf : b ++ v <:+ r ++ v := by
    obtain ⟨p,e⟩ := hbs'
    rw [← e]
    exact ⟨p,(List.append_assoc ..).symm⟩
  exact not_lt_of_ge (least _ sf (List.append_ne_nil_of_right_ne_nil _ hv.1))
    (hv.append_lt bn bv)

/-- The Lyndon word `3` followed by `k` twos. -/
def singleThree (k : ℕ) : List Bool :=
  false :: List.replicate k true

theorem singleThree_succ (k : ℕ) :
    singleThree (k+1) = singleThree k ++ [true] := by
  rw [singleThree, List.replicate_succ']
  rfl

@[simp] theorem singleThree_count (k : ℕ) :
    (singleThree k).count false = 1 := by
  simp [singleThree, List.count_replicate]

@[simp] theorem singleThree_weight (k : ℕ) :
    weight (singleThree k) = 2 * k + 3 := by
  rw [weight_formula, singleThree_count, singleThree, List.length_cons, List.length_replicate]
  omega

theorem singleThree_injective : Function.Injective singleThree := by
  intro k l h
  simpa using congrArg weight h

theorem singleThree_lyndon (k : ℕ) : Lyndon (singleThree k) := by
  refine ⟨by simp [singleThree], ?_⟩
  rintro (_|⟨b,v⟩) hn hne h
  · exact (hn rfl).elim
  have sf : b :: v <:+ List.replicate k true := by
    rcases h with ⟨(_ | ⟨a,p⟩),he⟩
    · exact (hne he).elim
    exact ⟨p,(List.cons.inj he).2⟩
  have bt : b = true := (List.mem_replicate.mp (sf.subset (by simp : b ∈ b :: v))).2
  rw [bt, singleThree]
  exact List.cons_lt_cons_iff.mpr (.inl (by decide))

theorem Lyndon.cases (hw : Lyndon w) :
    w = [true] ∨ (∃ k, w = singleThree k) ∨ 2 ≤ w.count false := by
  by_cases he : w = [true]
  · left; exact he
  right
  obtain ⟨t,rfl⟩ := hw.starts_three he
  by_cases fm : false ∈ t
  · right; simpa using List.count_pos_iff.mpr fm
  left
  refine ⟨t.length, ?_⟩
  rw [singleThree, List.cons.injEq]
  refine ⟨rfl, List.eq_replicate_length.mpr ?_⟩
  rintro (_|_) h
  · exact (fm h).elim
  · rfl

def twoLetter : Ly := ⟨[true], Lyndon_singleton true⟩

def oneThree (k : ℕ) : Ly := ⟨singleThree k, singleThree_lyndon k⟩

def Multi.ly (w : Multi) : Ly := ⟨w.1, w.2.1⟩

def generatorLy : Option (ℕ ⊕ Multi) → Ly
  | none => twoLetter
  | some (.inl k) => oneThree k
  | some (.inr w) => w.ly

theorem weight_generatorLy (g : Option (ℕ ⊕ Multi)) :
    weight (generatorLy g).1 = generatorsWeight g := by
  rcases g with _ | (k | w)
  · rfl
  · exact singleThree_weight _
  · rfl

theorem oneThree_ne_two (k : ℕ) : oneThree k ≠ twoLetter := by
  simp [oneThree, singleThree, twoLetter]

theorem Multi.ne_two (w : Multi) : w.ly ≠ twoLetter := by
  intro h
  have ge : 2 ≤ w.ly.1.count false := w.2.2
  simp [h, twoLetter] at ge

theorem Multi.ne_oneThree (w : Multi) (k : ℕ) : w.ly ≠ oneThree k := by
  intro h
  have ge : 2 ≤ w.ly.1.count false := w.2.2
  simp [h, oneThree] at ge

theorem generatorLy_bijective : Function.Bijective generatorLy := by
  constructor
  · rintro (_ | (k | w)) (_ | (l | v)) h
    · rfl
    · exact (oneThree_ne_two l h.symm).elim
    · exact (v.ne_two h.symm).elim
    · exact (oneThree_ne_two k h).elim
    · have h' : singleThree k = singleThree l := congrArg Subtype.val h
      rw [singleThree_injective h']
    · exact (v.ne_oneThree k h.symm).elim
    · exact (w.ne_two h).elim
    · exact (w.ne_oneThree l h).elim
    · have h' : w.val = v.val := congrArg (fun l : Ly => l.val) h
      rw [Subtype.ext h']
  · rintro ⟨w,hw⟩
    rcases hw.cases with rfl | ⟨k,rfl⟩ | h
    · exact ⟨none, rfl⟩
    · exact ⟨some (.inl k), rfl⟩
    · exact ⟨some (.inr ⟨w,hw,h⟩), rfl⟩

def lyEquiv : Option (ℕ ⊕ Multi) ≃ Ly :=
  Equiv.ofBijective generatorLy generatorLy_bijective

theorem length_eq_finite (α : Type*) [Finite α] (n : ℕ) :
    {l : List α | l.length = n}.Finite := by
  let := Fintype.ofFinite α
  rw [Set.finite_coe_iff.symm]
  exact (inferInstance : Finite (List.Vector α n))

theorem length_le_finite (α : Type*) [Finite α] (n : ℕ) :
    {l : List α | l.length ≤ n}.Finite :=
  ((Set.finite_le_nat n).biUnion (fun i _ => length_eq_finite α i)).subset
    (fun l h => Set.mem_iUnion₂_of_mem (i := l.length) (j := h) rfl)

theorem weight_le_finite (n : ℕ) : {w | weight w ≤ n}.Finite :=
  (length_le_finite Bool n).subset (fun w h => (length_le_weight w).trans h)

abbrev HWords (n : ℕ) := {w : List Bool // weight w = n}

instance (n : ℕ) : Finite (HWords n) :=
  Set.finite_coe_iff.mpr ((weight_le_finite n).subset
    (show {w | weight w = n} ⊆ _ from fun _ h => Eq.le h))

open PowerSeries in
theorem card_hwords (n : ℕ) :
    (Nat.card (HWords n) : ℚ) = coeff n ((1 - X ^ 2 - X ^ 3 : PowerSeries ℚ)⁻¹) := by
  let S (n : ℕ) := {w | weight w = n}
  rw [show Nat.card (HWords n) = (S n).ncard from Nat.card_coe_set_eq (S n)]
  let P := ((1 - X ^ 2 - X ^ 3 : PowerSeries ℚ)⁻¹)
  change _ = coeff n P
  induction n using Nat.strong_induction_on with
  | ind n ih =>
  have hp : (1 - X^2 - X^3) * P = 1 := PowerSeries.mul_inv_cancel _ (by simp)
  replace hp := congrArg (coeff n) hp
  rw [sub_mul, sub_mul, one_mul, map_sub, map_sub, coeff_X_pow_mul',
      coeff_X_pow_mul', coeff_one] at hp
  by_cases hn : n = 0
  · subst n
    have : S 0 = {[]} := by
      ext w; cases w with
      | nil => simp [S]
      | cons a w =>
        have := weight_ge_two (by simp : a :: w ≠ [])
        simp only [S, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        exact iff_of_false (by omega) (by simp)
    rw [this, Set.ncard_singleton]
    simpa using hp.symm
  rw [ite_eq_right hn] at hp
  let T (b : Bool) := List.cons b '' {w | digit b + weight w = n}
  have tfin (b) : (T b).Finite :=
    (((weight_le_finite n).subset (show {w | digit b + weight w = n} ⊆ _ by
      simp only [Set.subset_def, Set.mem_ofPred_eq]
      omega))).image _
  have card (b) : ((T b).ncard : ℚ) =
      if digit b ≤ n then coeff (n - digit b) P else 0 := by
    rw [show (T b).ncard = {w | digit b + weight w = n}.ncard from
      Set.InjOn.ncard_image (fun _ _ _ _ h => (List.cons.inj h).2)]
    split
    · rw [show {w | digit b + weight w = n} = S (n - digit b) from
        Set.ext (by simp only [S,Set.mem_ofPred_eq]; omega)]
      exact ih _ (by have := digit_ge b; omega)
    rw [show {w | digit b + weight w = n} = ∅ from Set.ext (by intro; simp; omega)]
    simp
  have union : S n = T true ∪ T false := by
    ext w
    rcases w with (_ | ⟨(_|_),w⟩) <;> simp [T, S, Ne.symm hn]
  have disj : Disjoint (T true) (T false) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨w,_,rfl⟩ ⟨w',_,h⟩
    cases h
  rw [union, Set.ncard_union_eq disj (tfin _) (tfin _), Nat.cast_add, card, card,
      digit_true, digit_false]
  linear_combination -hp

section count

variable {I : Type*} {n : ℕ}

abbrev Exponents (d : I → ℕ) (n : ℕ) :=
  {a : I →₀ ℕ // Finsupp.weight d a = n}

private theorem liftWords
    (π : I → Ly) (hsurj : ∀ x : Ly, weight x.1 ≤ n → ∃ i, π i = x)
    (ws : List Ly) (hn : weight (ws.flatMap Subtype.val) ≤ n) :
    ∃ is : List I, is.map π = ws := by
  induction ws with
  | nil => exact ⟨[], rfl⟩
  | cons w ws ih =>
    rw [List.flatMap_cons, weight_append] at hn
    obtain ⟨i, rfl⟩ := hsurj w (by omega)
    obtain ⟨is,rfl⟩ := ih (by omega)
    exact ⟨i :: is, rfl⟩

/-- There are at least as many monomials in Lyndon-indexed variables as
Hoffman words of equal weight. Only variables up to that weight are needed. -/
theorem count_lower (d : I → ℕ)
    (π : I → Ly) (hw : ∀ i, weight (π i).1 = d i)
    (hsurj : ∀ x : Ly, weight x.1 ≤ n → ∃ i, π i = x) :
    Nonempty (HWords n ↪ Exponents d n) := by
  classical
  have decomp (w : HWords n) : ∃ is : List I,
      (is.map π).Pairwise (· ≥ ·) ∧ (is.map π).flatMap Subtype.val = w.1 := by
    obtain ⟨ws, sorted, e⟩ := exists_desc w.1
    obtain ⟨is,rfl⟩ := liftWords π hsurj ws (by rw [e, w.2])
    exact ⟨is, sorted, e⟩
  choose dec sorted flat using decomp
  have degree (is : List I) :
      Finsupp.weight d (Multiset.toFinsupp is) =
        weight ((is.map π).flatMap Subtype.val) := by
    induction is with
    | nil => simp
    | cons i is ih =>
      rw [show (↑(i :: is) : Multiset I) = {i} + (is : Multiset I) by rfl,
        map_add, map_add, ih, List.map_cons, List.flatMap_cons, weight_append, hw]
      simp [Finsupp.weight_single]
  refine ⟨⟨fun w => ⟨Multiset.toFinsupp (dec w), by rw [degree, flat, w.2]⟩, ?_⟩⟩
  intro u v h
  have e : (dec u : Multiset I) = ↑(dec v) :=
    Multiset.toFinsupp.injective (congrArg Subtype.val h)
  have perm := (Multiset.coe_eq_coe.mp e).map π
  have map_eq := perm.eq_of_pairwise' (sorted u) (sorted v)
  exact Subtype.ext (by rw [← flat u, ← flat v, map_eq])

end count

section hilbert

variable {I : Type*} {E : Type*} [Field E] [Algebra E ℂ]

def monomial (g : I → ℂ) (a : I →₀ ℕ) : ℂ :=
  a.prod (fun i k => g i ^ k)

theorem monomials_independent {g : I → ℂ} (hai : AlgebraicIndependent E g) :
    LinearIndependent E (monomial g) := by
  rw [show monomial g =
      (MvPolynomial.aeval (R:=E) g).toLinearMap ∘ (MvPolynomial.basisMonomials I E)
    by funext a; simp [monomial, MvPolynomial.coe_basisMonomials, MvPolynomial.aeval_monomial]]
  exact (MvPolynomial.basisMonomials I E).linearIndependent.map' _
    (LinearMap.ker_eq_bot.mpr hai)

def hoffSpan (E : Type*) [Field E] [Algebra E ℂ] (n : ℕ) :=
  Submodule.span E (Set.range (fun w : HWords n => hoffman w.val))

theorem mem_hoffSpan (w : List Bool) :
    hoffman w ∈ hoffSpan E (weight w) :=
  Submodule.subset_span (Set.mem_range.mpr ⟨⟨w,rfl⟩,rfl⟩)

/-- Multiplicativity of the weight spaces. -/
structure HoffMul (E : Type*) [Field E] [Algebra E ℂ] : Prop where
  one : 1 ∈ hoffSpan E 0
  mul {m n : ℕ} {x y : ℂ} : x ∈ hoffSpan E m → y ∈ hoffSpan E n →
    x*y ∈ hoffSpan E (m+n)

variable {d : I → ℕ} {g : I → ℂ}

theorem HoffMul.monomial_mem (hm : HoffMul E)
    (hg : ∀ i, g i ∈ hoffSpan E (d i)) (a : I →₀ ℕ) :
    monomial g a ∈ hoffSpan E (Finsupp.weight d a) := by
  induction a using Finsupp.induction_linear with
  | zero => simpa [monomial] using hm.one
  | add x y hx hy =>
      rw [map_add, monomial, Finsupp.prod_add_index' (by simp) (by simp [pow_add])]
      exact hm.mul hx hy
  | single i n =>
      have he : g i ^ n ∈ hoffSpan E (n * d i) := by
        induction n with
        | zero => simpa using hm.one
        | succ n ih => simpa [pow_succ, Nat.succ_mul] using hm.mul ih (hg i)
      simpa [monomial, Finsupp.weight_single] using he

private theorem same_count {J : Type*} [Finite J] (x y : J → ℂ)
    (hle : Submodule.span E (Set.range x) ≤ Submodule.span E (Set.range y))
    (hli : LinearIndependent E x) :
    LinearIndependent E y ∧ Submodule.span E (Set.range x) = Submodule.span E (Set.range y) := by
  let := Fintype.ofFinite J
  let := Module.Finite.span_of_finite E (Set.finite_range y)
  have hj := linearIndependent_iff_card_eq_finrank_span.mp hli
  have hy : LinearIndependent E y := linearIndependent_iff_card_le_finrank_span.mpr
    (hj.trans_le (Submodule.finrank_mono hle))
  have hy' := linearIndependent_iff_card_eq_finrank_span.mp hy
  exact ⟨hy, Submodule.eq_of_le_of_finrank_le hle (hy'.symm.trans hj).le⟩

/-- Equality in a given weight by counting. The hypothesis need not give
generators of weight any higher. -/
theorem span_monomials (hm : HoffMul E) (n : ℕ)
    (hg : ∀ i, g i ∈ hoffSpan E (d i))
    (hai : AlgebraicIndependent E g)
    (π : I → Ly) (hw : ∀ i, weight (π i).1 = d i)
    (hsurj : ∀ x : Ly, weight x.1 ≤ n → ∃ i, π i = x) :
    hoffSpan E n = Submodule.span E
      (Set.range (fun a : Exponents d n => monomial g a.1)) := by
  obtain ⟨e⟩ := count_lower d π hw hsurj
  have mem (a : Exponents d n) : monomial g a.1 ∈ hoffSpan E n := by
    simpa only [a.2] using hm.monomial_mem hg a.1
  apply le_antisymm
  · have h := same_count (E := E)
      (fun w : HWords n => monomial g (e w).1)
      (fun w => hoffman w.1)
      (Submodule.span_le.mpr (Set.range_subset_iff.mpr (fun w => mem (e w))))
      ((monomials_independent hai).comp _ (Subtype.val_injective.comp e.injective))
    rw [hoffSpan, ← h.2]
    exact Submodule.span_mono (Set.range_subset_iff.mpr (fun w => ⟨e w,rfl⟩))
  exact Submodule.span_le.mpr (Set.range_subset_iff.mpr mem)

/-- Linear independence via counting with all weights at once. -/
theorem hoffman_independent (hm : HoffMul E)
    (hg : ∀ i, g i ∈ hoffSpan E (d i))
    (hai : AlgebraicIndependent E g)
    (π : I → Ly) (hw : ∀ i, weight (π i).1 = d i)
    (hsurj : Function.Surjective π) :
    LinearIndependent E hoffman := by
  let e (m) := Classical.choice (count_lower (n:=m) d π hw (fun x _ => hsurj x))
  let k (w) := (e (weight w) ⟨w, rfl⟩).1
  have kw (w) : Finsupp.weight d (k w) = weight w := (e _ ⟨w,rfl⟩).2
  have ke (w) (n) (h : weight w = n) : k w = (e n ⟨w,h⟩).1 := by subst n; rfl
  have kinj : Function.Injective k := by
    intro u v h
    have huv : weight u = weight v := by rw [← kw u, ← kw v, h]
    rw [ke u _ huv, ke v _ rfl] at h
    have : (⟨u,huv⟩ : HWords _) = ⟨v,rfl⟩ :=
      (e _).injective (Subtype.ext h)
    exact congrArg Subtype.val this
  let S (n) := {w | weight w ≤ n}
  have hs : Monotone S := fun _ _ h _ hx => le_trans hx h
  rw [← linearIndepOn_univ_iff, show Set.univ = ⋃ n, S n by
    ext; simp [S]; exact ⟨_,le_rfl⟩]
  apply linearIndepOn_iUnion_of_directed hs.directed_le
  intro n
  let : Finite (S n) := Set.finite_coe_iff.mpr (weight_le_finite n)
  have mem (w : S n) : monomial g (k w.1) ∈
      Submodule.span E (Set.range (fun v : S n => hoffman v.1)) := by
    have := hm.monomial_mem hg (k w.1)
    rw [kw] at this
    refine Submodule.span_mono (Set.range_subset_iff.mpr ?_) this
    intro v
    exact ⟨⟨v.1, v.2.trans_le w.2⟩, rfl⟩
  exact (same_count _ _
    (Submodule.span_le.mpr (Set.range_subset_iff.mpr mem))
    ((monomials_independent hai).comp _ (kinj.comp Subtype.val_injective))).1

theorem prod_span_mem {S T : Set ℂ} {U : Submodule E ℂ}
    (h : ∀ x ∈ S, ∀ y ∈ T, x*y ∈ U)
    {x y : ℂ} (hx : x ∈ Submodule.span E S) (hy : y ∈ Submodule.span E T) :
    x*y ∈ U := by
  induction hx, hy using Submodule.span_induction₂ with
  | mem_mem => exact h _ ‹_› _ ‹_›
  | zero_left | zero_right => simp
  | add_left => rw [add_mul]; exact U.add_mem ‹_› ‹_›
  | add_right => rw [mul_add]; exact U.add_mem ‹_› ‹_›
  | smul_left => rw [smul_mul_assoc]; exact U.smul_mem _ ‹_›
  | smul_right => rw [mul_smul_comm]; exact U.smul_mem _ ‹_›

theorem hoffman_mem_alg (w : List Bool) : hoffman w ∈ mzvAlgebra E :=
  Algebra.subset_adjoin (show hoffman w ∈
    {z | ∃ s, Admissible s ∧ (mzv s : ℂ) = z} from
    ⟨digits w, admissible_digits _, rfl⟩)

theorem mzv_mem_space (s : List ℕ) (hs : Admissible s) :
    (mzv s : ℂ) ∈ mzvSpace E s.sum :=
  Submodule.subset_span (by exact ⟨s,hs,rfl,rfl⟩)

structure HoffSpans (E : Type*) [Field E] [Algebra E ℂ] : Prop extends HoffMul E where
  space (n : ℕ) : mzvSpace E n = hoffSpan E n
  gen (i) : generators i ∈ hoffSpan E (generatorsWeight i)

theorem HoffSpans.algebra (hs : HoffSpans E) :
    (mzvAlgebra E).toSubmodule = Submodule.span E (Set.range hoffman) := by
  let B := Submodule.span E (Set.range hoffman)
  have sub (n : ℕ) : hoffSpan E n ≤ B :=
    Submodule.span_mono (Set.range_subset_iff.mpr (fun _ => Set.mem_range_self _))
  apply le_antisymm
  · intro z hz
    change z ∈ Algebra.adjoin E _ at hz
    induction hz using Algebra.adjoin_induction with
    | mem z hz =>
      obtain ⟨s,had,rfl⟩ := hz
      exact sub s.sum ((hs.space _).le (mzv_mem_space _ had))
    | algebraMap c =>
      simpa [Algebra.smul_def] using B.smul_mem c (sub 0 hs.one)
    | add _ _ _ _ h k => exact B.add_mem h k
    | mul _ _ _ _ h k =>
      apply prod_span_mem _ h k
      rintro _ ⟨w,rfl⟩ _ ⟨v,rfl⟩
      exact sub _ (hs.mul (mem_hoffSpan w) (mem_hoffSpan v))
  · refine Submodule.span_le.mpr (Set.range_subset_iff.mpr ?_)
    intro w
    exact hoffman_mem_alg w

theorem HoffSpans.basis (hs : HoffSpans E) (hai : AlgebraicIndependent E generators) :
    HoffmanBasisOver E := by
  have li := hoffman_independent hs.toHoffMul hs.gen hai generatorLy weight_generatorLy
    generatorLy_bijective.surjective
  refine ⟨li, hs.algebra, fun n => ?_⟩
  rw [hs.space]
  constructor
  · unfold hoffSpan
    congr 1
    ext z
    constructor
    · rintro ⟨⟨w,h⟩, rfl⟩
      exact ⟨w,h,rfl⟩
    rintro ⟨w,h,rfl⟩
    exact ⟨⟨w,h⟩,rfl⟩
  · let := Fintype.ofFinite (HWords n)
    have lin : LinearIndependent E (fun w : HWords n => hoffman w.1) :=
      li.comp _ Subtype.val_injective
    have dim : Module.finrank E (hoffSpan E n) = Fintype.card (HWords n) :=
      (linearIndependent_iff_card_eq_finrank_span.mp lin).symm
    rw [dim, ← Nat.card_eq_fintype_card]
    exact card_hwords n

theorem HoffSpans.free (hs : HoffSpans E) (hai : AlgebraicIndependent E generators) :
    FreeGeneratorsOver E := by
  have sp (n) := span_monomials hs.toHoffMul n hs.gen hai generatorLy weight_generatorLy
    (fun x _ => generatorLy_bijective.surjective x)
  refine ⟨hai, ?_, fun n => ?_⟩
  · apply le_antisymm
    · refine Algebra.adjoin_le ?_
      rintro _ ⟨s,had,rfl⟩
      let B := Algebra.adjoin E (Set.range generators)
      have sub : mzvSpace E s.sum ≤ B.toSubmodule := by
        rw [hs.space, sp]
        refine Submodule.span_le.mpr (Set.range_subset_iff.mpr ?_)
        intro a
        exact B.prod_mem (fun i _ => B.pow_mem (Algebra.subset_adjoin (Set.mem_range_self _)) _)
      exact sub (mzv_mem_space s had)
    · refine Algebra.adjoin_le (Set.range_subset_iff.mpr ?_)
      intro i
      have sub : hoffSpan E (generatorsWeight i) ≤ (mzvAlgebra E).toSubmodule :=
        Submodule.span_le.mpr (Set.range_subset_iff.mpr (fun w => hoffman_mem_alg w.1))
      exact sub (hs.gen i)
  · rw [hs.space, sp]
    congr 1
    ext z
    constructor
    · rintro ⟨⟨a,h⟩,rfl⟩
      refine ⟨a, ?_, rfl⟩
      simpa [Finsupp.weight_apply, mul_comm] using h
    · rintro ⟨a,h,rfl⟩
      refine ⟨⟨a,?_⟩,rfl⟩
      simpa [Finsupp.weight_apply, mul_comm] using h

end hilbert

end OAI.NumberTheory.Transcendence.MixedTate.Hoffman

end
end
end
