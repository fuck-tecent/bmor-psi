import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Finsupp.Weight
import Mathlib.NumberTheory.Harmonic.Bounds
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior008
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior009
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior010
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior011
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior002
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior007
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior030
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior031
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior104

-- Adaptation of OpenAI math commit 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.

-- OpenAI math · OAI.NumberTheory.Vojta.Geometry.JetCounting.TypicalMonomials
section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Count

open MvPolynomial

variable (k : Type) [Field k] {R : Type} [CommRing R] [Algebra k R]

def cost (S : Finset R) (t : ℝ) : Submodule k R :=
  if 0 ≤ t then (Submodule.span k (insert 1 (S : Set R))) ^ ⌊t⌋₊ else ⊥

abbrev Exps (I : Type) (m : ℕ) := I × Fin m →₀ ℕ

variable {I : Type} {m : ℕ}

open Classical in
def rowWt (p : ℕ) (i : I) : Exps I m →+ ℝ :=
  Finsupp.weight fun s => if s.1 = i then (p : ℝ) ^ (s.2.val + 1) else 0

def shiftEn (p : ℕ) : Exps I m →+ ℝ :=
  Finsupp.weight fun s => (2 * (s.2.val : ℝ) + 1) * (p : ℝ) ^ (s.2.val + 1)

variable [Fintype I]

def dev (p : ℕ) (D : ℝ) (e : Exps I m) : ℝ :=
  ∑ i : I, |rowWt p i e - D|

structure Move (S : Finset R) (p : ℕ) (D H : ℝ)
    (t : Module.End R (MvPolynomial (I × Fin m) R)) : Prop where
  inj : Function.Injective t
  energy (e f : Exps I m) (hf : f ∈ (t (monomial e 1)).support) :
    shiftEn p f ≤ shiftEn p e
  coeff_mem (e f : Exps I m) :
    (t (monomial e 1)).coeff f ∈ cost k S
      (H * (dev p D e + dev p D f + (shiftEn p e - shiftEn p f)))

structure Typical (S : Finset R) (p : ℕ) (D δ : ℝ)
    (g : MvPolynomial (I × Fin m) R) : Prop where
  wt (e : Exps I m) (he : e ∈ g.support) (i : I) : |rowWt p i e - D| ≤ δ * D
  coeff_mem (e : Exps I m) : g.coeff e ∈ cost k S (δ * D)

def AtScale (I : Type) [Fintype I] (m p : ℕ) (D : ℝ) (L : ℕ) (H δ : ℝ) : Prop :=
  ∀ (k : Type) [Field k] {R : Type} [CommRing R] [Nontrivial R] [Algebra k R]
    (S : Finset R) (_ : S.card ≤ L) {A : Type} [Fintype A] (_ : Fintype.card A ≤ L)
    (path : A → List (Module.End R (MvPolynomial (I × Fin m) R)))
    (_ : ∀ a, (path a).length ≤ L)
    (_ : ∀ a t, t ∈ path a → Move k S p D H t),
    ∃ f : MvPolynomial (I × Fin m) R, f ≠ 0 ∧ Typical k S p D δ f ∧
      ∀ a, ∃ g, Typical k S p D δ g ∧ (path a).prod g = f

def LongJets : Prop :=
  ∀ (I : Type) [Fintype I] (L : ℕ) (H : ℝ) (_ : 0 ≤ H) (δ : ℝ) (_ : 0 < δ),
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      ∃ T₀ : ℕ, ∀ T p : ℕ, T₀ ≤ T → 0 < p →
        AtScale I m p (T * (p : ℝ)^m) L H δ

end OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
end
end
end

-- OpenAI math · OAI.NumberTheory.Vojta.Geometry.JetCounting.Deviation
section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Count

variable {I : Type} [Fintype I] {m : ℕ}

def err (p : ℕ) (D E : ℝ) (e : Exps I m) : ℝ :=
  dev p D e + (E - shiftEn p e)

def good (g : Finset (Exps I m)) (p : ℕ) (D E τ : ℝ) : Finset (Exps I m) :=
  g.filter fun e => err p D E e ≤ τ * D

def Concentrated (I : Type) [Fintype I] (m p : ℕ) (D b τ a c : ℝ) : Prop :=
  ∃ E : ℝ, ∃ g : Finset (Exps I m), (∀ e, e ∈ g ↔ shiftEn p e ≤ E) ∧
    a * ∑ e ∈ g, Real.exp (b * (err p D E e / D)) < c * (good g p D E τ).card

def Concentration : Prop :=
  ∀ (I : Type) [Fintype I] (b τ a c : ℝ), 0 ≤ b → 0 < τ → 0 ≤ a → a < c →
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      ∃ T₀ : ℕ, ∀ T p : ℕ, T₀ ≤ T → 0 < p →
        Concentrated I m p (T * (p : ℝ)^m) b τ a c

end OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
end
end
end

-- OpenAI math · OAI.NumberTheory.Vojta.Geometry.JetCounting.ExponentialMoment
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
open Real

lemma hasSum_pair {ι κ : Type} {f : ι → ℝ} {g : κ → ℝ} {u v : ℝ}
    (hf : HasSum f u) (hg : HasSum g v) :
    HasSum (fun x : ι × κ => f x.1 * g x.2) (u * v) :=
  hf.mul hg (summable_mul_of_summable_norm hf.summable.abs hg.summable.abs)

lemma hasSum_table {ι κ : Type} [Fintype ι] {f : ι → κ → ℝ} {a : ι → ℝ}
    (h : ∀ i, HasSum (f i) (a i)) :
    HasSum (fun x : ι → κ => ∏ i, f i (x i)) (∏ i, a i) := by
  classical
  induction hn : Fintype.card ι using Nat.strong_induction_on generalizing ι with
  | ind n ih =>
    rcases isEmpty_or_nonempty ι with _ | ⟨⟨i⟩⟩
    · simp
    simp_rw [Fintype.prod_eq_mul_prod_subtype_ne (α := ι) _ i]
    have z := ih _ (hn ▸ Fintype.card_subtype_lt (x := i) (not_not.mpr rfl))
      (fun j : {j // j ≠ i} => h j) rfl
    have hh := (Equiv.piSplitAt i (fun _ => κ)).hasSum_iff.mpr (hasSum_pair (h i) z)
    exact hh

def Tilt {α : Type} (f g : α → ℝ) (c : ℝ) : Prop :=
  ∃ x y : ℝ, 0 < x ∧ HasSum (fun a => exp (f a)) x ∧
    HasSum (fun a => exp (f a + g a)) y ∧ y ≤ c * x

namespace Tilt

variable {α β : Type} {f g : α → ℝ} {c : ℝ}

lemma mono {d : ℝ} (h : Tilt f g c) (hle : c ≤ d) : Tilt f g d := by
  obtain ⟨_, _, hx, hx', hy', h⟩ := h
  exact ⟨_, _, hx, hx', hy', h.trans (by gcongr)⟩

lemma pair {f' g' : β → ℝ} {c' : ℝ} (h : Tilt f g c) (h' : Tilt f' g' c') :
    Tilt (fun a : α × β => f a.1 + f' a.2) (fun a => g a.1 + g' a.2) (c * c') := by
  obtain ⟨x, y, hx, hx', hy', h⟩ := h
  obtain ⟨u, v, hu, hu', hv', h'⟩ := h'
  refine ⟨_, _, mul_pos hx hu, ?_, (hasSum_pair hy' hv').congr_fun ?_, ?_⟩
  · simp_rw [exp_add]
    exact (hasSum_pair hx' hu' :)
  · intro a
    rw [add_add_add_comm, exp_add]
  · rw [mul_mul_mul_comm]
    exact mul_le_mul h h' (hv'.nonneg fun _ => (exp_pos _).le)
      ((hy'.nonneg fun _ => (exp_pos _).le).trans h)

lemma table {ι : Type} [Fintype ι] {f g : ι → α → ℝ} {c : ι → ℝ}
    (h : ∀ i, Tilt (f i) (g i) (c i)) :
    Tilt (fun x : ι → α => ∑ i, f i (x i)) (fun x => ∑ i, g i (x i)) (∏ i, c i) := by
  choose x y hx hx' hy' h using h
  refine ⟨∏ i, x i, ∏ i, y i, Finset.prod_pos fun i _ => hx i, ?_, ?_, ?_⟩
  · simp_rw [exp_sum]
    exact (hasSum_table hx' :)
  · simp_rw [← Finset.sum_add_distrib, exp_sum]
    exact (hasSum_table hy' :)
  · rw [← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun i _ => (hy' i).nonneg fun _ => (exp_pos _).le)
      fun i _ => h i

lemma equiv (e : β ≃ α) {f' g' : β → ℝ} (h : Tilt f g c)
    (hf : ∀ b, f' b = f (e b)) (hg : ∀ b, g' b = g (e b)) : Tilt f' g' c := by
  obtain ⟨_, _, hx, hx', hy', h⟩ := h
  refine ⟨_, _, hx, ?_, ?_, h⟩
  · simp_rw [hf]
    exact (e.hasSum_iff.mpr hx' :)
  · simp_rw [hf, hg]
    exact (e.hasSum_iff.mpr hy' :)

lemma either {g₁ g₂ : α → ℝ} (h₁ : Tilt f g₁ c) (h₂ : Tilt f g₂ c)
    (hg : ∀ a, g a = g₁ a ∨ g a = g₂ a) : Tilt f g (2 * c) := by
  obtain ⟨x, y, hx, hx', hy', h⟩ := h₁
  obtain ⟨u, v, _, hu', hv', h'⟩ := h₂
  obtain rfl := hx'.unique hu'
  have he : ∀ a, exp (f a + g a) ≤ exp (f a + g₁ a) + exp (f a + g₂ a) := by
    intro a
    rcases hg a with he|he
    · rw [he]; exact le_add_of_nonneg_right (exp_pos _).le
    · rw [he]; exact le_add_of_nonneg_left (exp_pos _).le
  have hs := hy'.add hv'
  have ht := Summable.of_nonneg_of_le (fun _ => (exp_pos _).le) he hs.summable
  refine ⟨_, _, hx, hx', ht.hasSum, (ht.tsum_le_tsum he hs.summable).trans ?_⟩
  rw [hs.tsum_eq, mul_assoc, two_mul]
  exact add_le_add h h'

end Tilt

def Z (a : ℝ) : ℝ := (1 - exp (-a))⁻¹

lemma base_pos {a : ℝ} (ha : 0 < a) : 0 < 1 - exp (-a) :=
  sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos ha))

lemma Z_pos {a : ℝ} (ha : 0 < a) : 0 < Z a := inv_pos.mpr (base_pos ha)

lemma hasSum_Z {a : ℝ} (ha : 0 < a) : HasSum (fun n : ℕ => exp (-(n * a))) (Z a) := by
  simp_rw [← mul_neg, exp_nat_mul]
  exact hasSum_geometric_of_lt_one (exp_pos _).le (sub_pos.mp (base_pos ha))

lemma Z_lo {a : ℝ} (ha : 0 < a) : 1/a ≤ Z a := by
  simpa only [Z, one_div] using one_div_le_one_div_of_le (base_pos ha)
    (show 1 - exp (-a) ≤ a by linarith [add_one_le_exp (-a)])

lemma Z_hi {a : ℝ} (ha : 0 < a) : Z a ≤ exp a / a := by
  rw [Z, inv_eq_one_div, div_le_div_iff₀ (base_pos ha) ha, one_mul,
    mul_sub, mul_one, ← exp_add, add_neg_cancel, exp_zero]
  exact le_sub_iff_add_le.mpr (add_one_le_exp a)

lemma tilt_correction (t : ℝ) (ht : t ≤ 1/2) :
    1 / (1 - t) ≤ exp (t + 2*t^2) := by
  apply le_trans _ (add_one_le_exp _)
  rw [div_le_iff₀ (by linarith : 0 < 1 - t)]
  have : 0 ≤ t^2 * (1 - 2*t) := mul_nonneg (sq_nonneg _) (by linarith)
  linarith

lemma tilt_slot {a t : ℝ} (ha : 0 < a) (ht : |t| ≤ 1/2) :
    Tilt (fun n : ℕ => -(n*a)) (fun n => t*(n*a-1)) (exp (2*t^2 + 2*a)) := by
  rw [abs_le] at ht
  have ht' : 0 < 1 - t := by linarith
  have ha' := mul_pos ha ht'
  refine ⟨_, _, Z_pos ha, hasSum_Z ha, ((hasSum_Z ha').mul_left (exp (-t))).congr_fun ?_, ?_⟩
  · intro n
    rw [← exp_add]
    congr 1
    ring
  calc
    _ ≤ exp (-t) * (exp (a*(1-t)) / (a*(1-t))) := by gcongr; exact Z_hi ha'
    _ = exp (-t) * (exp (a*(1-t)) * (1/a) * (1/(1-t))) := by
      rw [div_mul_eq_div_div, mul_one_div, mul_one_div]
    _ ≤ exp (-t) * (exp (a*2) * Z a * exp (t + 2*t^2)) := by
      have := Z_pos ha
      gcongr
      · linarith
      · exact Z_lo ha
      · exact tilt_correction t ht.2
    _ = exp (2*t^2 + 2*a) * Z a := by
      rw [show 2*t^2 + 2*a = -t + (a*2 + (t + 2*t^2)) by ring, exp_add (-t), exp_add (a*2)]
      ring

lemma Z_half {a : ℝ} (ha : 0 < a) : Z (a/2) ≤ 2 * Z a := by
  rw [Z, Z, inv_eq_one_div, ← div_eq_mul_inv,
    div_le_div_iff₀ (base_pos (by positivity)) (base_pos ha)]
  rw [show -a = -(a/2) + -(a/2) by ring, exp_add]
  linarith [sq_nonneg (1 - exp (-(a/2)))]

lemma tilt_slack {a : ℝ} (ha : 0 < a) :
    Tilt (fun n : ℕ => -(n*a)) (fun n => n*a/2) 2 := by
  refine ⟨_, _, Z_pos ha, hasSum_Z ha, (hasSum_Z (half_pos ha)).congr_fun ?_, Z_half ha⟩
  intro n; congr 1; ring

variable {I : Type} [Fintype I] {m : ℕ}

def oddH (m : ℕ) : ℝ := ∑ j : Fin m, 1 / (2*(j.val : ℝ) + 1)

def signRate (s : ℝ) (j : Fin m) : ℝ := s / (2*(j.val : ℝ) + 1)
def factor (q : ℝ) (p : ℕ) (j : Fin m) : ℝ :=
  q * (2*(j.val : ℝ) + 1) * (p : ℝ)^(j.val+1)

lemma signRate_le {s : ℝ} (hs : |s| ≤ 1/2) (j : Fin m) : |signRate s j| ≤ 1/2 := by
  rw [signRate, abs_div]
  apply le_trans _ hs
  exact div_le_self (abs_nonneg _) ((le_add_of_nonneg_left (by positivity)).trans (le_abs_self _))

lemma signRate_sq {s : ℝ} (hs : |s| ≤ 1/2) (j : Fin m) :
    2 * signRate s j ^ 2 ≤ 1 / (j.val + 1 : ℝ) - 1 / (j.val + 2 : ℝ) := by
  rw [signRate, div_pow, ← mul_div_assoc]
  have hs' : 2 * s^2 ≤ 1/2 := by nlinarith [sq_abs s, abs_nonneg s]
  apply le_trans (div_le_div_of_nonneg_right hs' (sq_nonneg _))
  field_simp
  have : 0 ≤ (j.val : ℝ) := by positivity
  nlinarith

lemma signRate_sum {s : ℝ} (hs : |s| ≤ 1/2) :
    ∑ j : Fin m, 2 * signRate s j ^ 2 ≤ 1 := by
  let f : ℕ → ℝ := fun j => 1 / (j + 1 : ℝ)
  calc
    _ ≤ ∑ j : Fin m, (f j.val - f (j.val+1)) := Finset.sum_le_sum fun j _ => by
          simpa [f, add_assoc, one_add_one_eq_two] using signRate_sq hs j
    _ ≤ _ := by
      rw [Fin.sum_univ_eq_sum_range (fun j => f j - f (j+1)), Finset.sum_range_sub']
      exact (sub_le_self _ (by unfold f; positivity)).trans (by simp [f])

variable {p : ℕ} {q : ℝ}

lemma factor_pos (hp : 0 < p) (hq : 0 < q) (j : Fin m) : 0 < factor q p j := by
  unfold factor; positivity

lemma factor_sum (hp : 0 < p) (hq : 0 < q)
    (small : q * m^2 * (p : ℝ)^m ≤ 1) : ∑ j : Fin m, 2 * factor q p j ≤ 4 := by
  have hp' : 1 ≤ (p : ℝ) := by exact_mod_cast hp
  calc
    _ ≤ ∑ _j : Fin m, 2 * (q * (2*m) * (p : ℝ)^m) := Finset.sum_le_sum fun j _ => by
      have : (j.val : ℝ) + 1 ≤ m := by exact_mod_cast j.isLt
      unfold factor
      gcongr
      · linarith
      · exact j.isLt
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      linarith

def rowBase (q : ℝ) (p : ℕ) (x : Fin m → ℕ) : ℝ := ∑ j, -(x j * factor q p j)

def rowVal (p : ℕ) (x : Fin m → ℕ) : ℝ := ∑ j, x j * (p : ℝ)^(j.val+1)

lemma tilt_signed {D s : ℝ} (hp : 0 < p) (hq : 0 < q)
    (small : q * m^2 * (p : ℝ)^m ≤ 1) (hD : q * D = oddH m) (hs : |s| ≤ 1/2) :
    Tilt (rowBase (m := m) q p) (fun x => s * (q * (rowVal p x - D))) (exp 5) := by
  have h := Tilt.table fun j : Fin m => tilt_slot (factor_pos hp hq j) (signRate_le hs j)
  refine (Tilt.equiv (Equiv.refl _) h (fun _ => rfl) ?_).mono ?_
  · intro x
    rw [Equiv.refl_apply, mul_sub q, hD, rowVal, oddH, Finset.mul_sum,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold factor signRate
    field_simp
  · rw [← exp_sum, Finset.sum_add_distrib]
    exact exp_le_exp.mpr
      ((add_le_add (signRate_sum hs) (factor_sum hp hq small)).trans (by norm_num))

lemma tilt_row {D : ℝ} (hp : 0 < p) (hq : 0 < q)
    (small : q * m^2 * (p : ℝ)^m ≤ 1) (hD : q * D = oddH m) :
    Tilt (rowBase (m := m) q p) (fun x => q/2 * |rowVal p x - D|) (2 * exp 5) := by
  refine Tilt.either
    (tilt_signed hp hq small hD (s := 1/2) (by norm_num))
    (tilt_signed hp hq small hD (s := -1/2) (by norm_num)) ?_
  intro x
  rcases abs_choice (rowVal p x - D) with h|h
  · left; rw [h]; ring
  · right; rw [h]; ring

def tableEquiv : Exps I m ≃ (I → Fin m → ℕ) :=
  Finsupp.equivFunOnFinite.trans (Equiv.curry _ _ _)

lemma row_as_val (i : I) (e : Exps I m) : rowWt p i e = rowVal p (tableEquiv e i) := by
  classical
  rw [rowWt, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp),
    Fintype.sum_prod_type, Finset.sum_eq_single i]
  · simp only [ite_eq_left, nsmul_eq_mul]
    rfl
  · intro i' _ hi; simp [hi]
  · simp

lemma tilt_exps {D : ℝ} (hp : 0 < p) (hq : 0 < q)
    (small : q * m^2 * (p : ℝ)^m ≤ 1) (hD : q * D = oddH m) :
    Tilt (fun e : Exps I m => -q * shiftEn p e) (fun e => q/2 * dev p D e)
      ((2 * exp 5)^Fintype.card I) := by
  have h := Tilt.table fun _ : I => tilt_row hp hq small hD
  rw [Finset.prod_const, Finset.card_univ] at h
  apply Tilt.equiv tableEquiv h
  · intro e
    rw [shiftEn, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp),
      Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [rowBase, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show tableEquiv e i j = e (i, j) from rfl, nsmul_eq_mul, factor]
    ring
  · intro e
    simp only [dev, Finset.mul_sum, row_as_val]

def natEnergy (p : ℕ) (e : Exps I m) : ℕ :=
  ∑ s, e s * ((2 * s.2.val + 1) * p^(s.2.val+1))

lemma cast_natEnergy (p : ℕ) (e : Exps I m) : (natEnergy p e : ℝ) = shiftEn p e := by
  rw [shiftEn, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [natEnergy]

def total (p : ℕ) (x : Exps I m × ℕ) : ℕ := natEnergy p x.1 + x.2

def bound (I : Type) [Fintype I] : ℝ := (2 * exp 5)^Fintype.card I * 2

lemma tilt_total {D : ℝ} (hp : 0 < p) (hq : 0 < q)
    (small : q * m^2 * (p : ℝ)^m ≤ 1) (hD : q * D = oddH m) :
    Tilt (fun x : Exps I m × ℕ => -q * total p x)
      (fun x => q/2 * err p D (total p x) x.1) (bound I) := by
  have h := Tilt.pair (tilt_exps (I := I) hp hq small hD) (tilt_slack hq)
  apply Tilt.equiv (Equiv.refl _) h
  · intro x; rw [Equiv.refl_apply, total, Nat.cast_add, cast_natEnergy]; ring
  · intro x; rw [Equiv.refl_apply, total, Nat.cast_add, cast_natEnergy, err]; ring

end OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
end
end

-- OpenAI math · OAI.NumberTheory.Vojta.Geometry.JetCounting.SimplexConcentration
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
open Real

lemma positive_fiber {α β : Type} (g : α → β) {f : α → ℝ} {x : ℝ}
    (h : HasSum f x) (hx : 0 < x) :
    ∃ b, 0 < ∑' a : {a // g a = b}, f a := by
  by_contra! hn
  exact hx.not_ge ((h.tsum_fiberwise g).nonpos hn)

lemma condition {α β : Type} (w : α → β) (f : β → ℝ) (g : α → ℝ) {c : ℝ}
    (h : Tilt (fun a => f (w a)) g c) :
    ∃ b, ∃ _ : Fintype {a // w a = b},
      0 < ∑ a : {a // w a = b}, (c + 1 - exp (g a)) := by
  obtain ⟨x, y, hx, hx', hy', h⟩ := h
  obtain ⟨b, hb⟩ := positive_fiber w ((hx'.mul_left (c+1)).sub hy') (by linarith)
  have : Finite {a // w a = b} := by
    by_contra! hinf
    apply exp_ne_zero (f b)
    rw [← summable_const_iff (β := {a // w a = b})]
    refine (hx'.summable.subtype (fun a => w a = b)).congr fun a => ?_
    exact congrArg (fun y => exp (f y)) a.property
  let := Fintype.ofFinite {a // w a = b}
  refine ⟨b, inferInstance, (mul_pos_iff_of_pos_left (exp_pos (f b))).mp ?_⟩
  rw [Finset.mul_sum]
  rw [tsum_fintype] at hb
  apply lt_of_lt_of_eq hb
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [a.property, exp_add]
  ring

variable {I : Type} [Fintype I] {m p : ℕ} {D q : ℝ}

def proj (t : ℕ) : {x : Exps I m × ℕ // total p x = t} ↪ Exps I m where
  toFun x := x.val.1
  inj' := by
    rintro ⟨⟨e, n⟩, hn⟩ ⟨⟨f, l⟩, hl⟩ (hef : e = f)
    subst f
    have : n = l := Nat.add_left_cancel (hn.trans hl.symm)
    subst l
    rfl

lemma moment_grid (I : Type) [Fintype I] (hp : 0 < p) (hq : 0 < q)
    (small : q * m^2 * (p : ℝ)^m ≤ 1) (hD : q * D = oddH m) :
    ∃ E : ℝ, ∃ g : Finset (Exps I m),
      (∀ e, e ∈ g ↔ shiftEn p e ≤ E) ∧
      0 < ∑ e ∈ g, (bound I + 1 - exp (q/2 * err p D E e)) := by
  obtain ⟨t, inst, h⟩ := condition (total p) (fun t => -q * t) _
    (tilt_total (I := I) hp hq small hD)
  refine ⟨t, Finset.univ.map (proj (p := p) t), ?_, ?_⟩
  · intro e
    rw [Finset.mem_map, ← cast_natEnergy, Nat.cast_le]
    constructor
    · rintro ⟨⟨⟨e, n⟩, h⟩, _, rfl⟩
      exact (Nat.le_add_right _ n).trans h.le
    · rintro h
      obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le h
      exact ⟨⟨(e, n), hn.symm⟩, Finset.mem_univ _, rfl⟩
  · rw [Finset.sum_map]
    apply lt_of_lt_of_eq h
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [x.property]
    rfl

variable {a b c τ θ B : ℝ}

lemma charge {x z : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hcost : (a+c) * θ * B ≤ c - a) (hx : x ≤ θ * z) (y : ℝ) (hy : 1 ≤ y + θ * exp z) :
    (a+c) * θ * (B - exp z) ≤ c * y - a * exp x := by
  have hexp : exp x ≤ 1 + θ * exp z := by
    apply (exp_le_exp.mpr hx).trans
    have h := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ z)
      (sub_nonneg.mpr hθ') hθ.le (sub_add_cancel _ _)
    simp only [smul_eq_mul, mul_zero, zero_add, exp_zero, mul_one] at h
    exact h.trans (add_le_add_left (sub_le_self _ hθ.le) _)
  have h₁ := mul_le_mul_of_nonneg_left hy hc.le
  have h₂ := mul_le_mul_of_nonneg_left hexp ha
  linarith

lemma charge_err {r : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hcost : (a+c) * θ * B ≤ c - a) (hq : 0 < q) (hD : 0 < D)
    (hb : b ≤ θ * (q*D) / 2) (hτ : 1 ≤ θ * (q*D) / 2 * τ) (hr : 0 ≤ r) :
    (a+c) * θ * (B - exp (q/2 * r)) ≤
      c * (if r ≤ τ*D then 1 else 0) - a * exp (b * (r / D)) := by
  apply charge ha hc hθ hθ' hcost
  · calc
      _ ≤ θ * (q*D) / 2 * (r / D) := by gcongr
      _ = _ := by field_simp
  · split
    · exact le_add_of_nonneg_right (by positivity)
    · next hr =>
      rw [zero_add]
      calc
        _ ≤ θ * (q/2 * (τ*D)) := hτ.trans_eq (by ring)
        _ ≤ θ * (q/2 * r) := by gcongr; exact le_of_not_ge hr
        _ ≤ _ := by
          gcongr
          exact (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)

lemma concentrated_of_rate (ha : 0 ≤ a) (hc : 0 < c) (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hcost : (a+c) * θ * (bound I + 1) ≤ c - a)
    (hp : 0 < p) (hq : 0 < q) (hD : 0 < D)
    (small : q * m^2 * (p : ℝ)^m ≤ 1) (rate : q * D = oddH m)
    (hb : b ≤ θ * oddH m / 2) (hτ : 1 ≤ θ * oddH m / 2 * τ) :
    Concentrated I m p D b τ a c := by
  obtain ⟨E, g, hg, hpos⟩ := moment_grid I hp hq small rate
  refine ⟨E, g, hg, ?_⟩
  have count : ((good g p D E τ).card : ℝ) =
      ∑ e ∈ g, if err p D E e ≤ τ * D then (1 : ℝ) else 0 := by
    rw [good, ← Finset.sum_filter]
    simp
  rw [count, ← sub_pos, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply lt_of_lt_of_le (mul_pos (show 0 < (a+c)*θ by positivity) hpos)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun e he => ?_
  rw [← rate] at hb hτ
  apply charge_err ha hc hθ hθ' hcost hq hD hb hτ
  exact add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (sub_nonneg.mpr ((hg e).mp he))

open Filter

lemma grows : Tendsto oddH atTop atTop := by
  refine tendsto_atTop_mono ?_ (tendsto_sum_range_one_div_nat_succ_atTop.const_mul_atTop
    (show (0 : ℝ) < 1/2 by norm_num))
  intro n
  rw [Finset.mul_sum, oddH, Fin.sum_univ_eq_sum_range (fun j => 1 / (2*(j : ℝ)+1))]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [div_mul_div_comm, one_mul]
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

lemma exists_theta (ha : 0 ≤ a) (hac : a < c) (hB : 0 < B) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ (a+c) * θ * B ≤ c - a := by
  have : 0 < a+c := by linarith
  have : 0 < c-a := by linarith
  refine ⟨min 1 ((c - a) / ((a+c)*B)), by positivity, min_le_left _ _, ?_⟩
  rw [mul_comm (a+c), mul_assoc, ← le_div_iff₀ (by positivity)]
  exact min_le_right _ _

theorem concentration : Concentration := by
  intro I _ b τ a c _ hτ ha hac
  obtain ⟨θ, hθ, hθ', hcost⟩ :=
    exists_theta ha hac (show 0 < bound I + 1 by unfold bound; positivity)
  have hb : Tendsto (fun m => θ * oddH m / 2) atTop atTop := by
    simp only [div_eq_mul_inv]
    exact (grows.const_mul_atTop hθ).atTop_mul_const (by positivity)
  apply eventually_atTop.mp
  filter_upwards [grows.eventually (eventually_gt_atTop 0),
    hb.eventually (eventually_ge_atTop b),
    (hb.atTop_mul_const hτ).eventually (eventually_ge_atTop 1)] with m hm hm₁ hm₂
  obtain ⟨T₀, hT₀⟩ := exists_nat_gt (oddH m * m^2)
  refine ⟨T₀, fun T p hT hp => ?_⟩
  have hT' := hT₀.trans_le (Nat.cast_le.mpr hT)
  have : 0 < (T : ℝ) := lt_of_le_of_lt (by positivity) hT'
  have hD : 0 < T * (p : ℝ)^m := by positivity
  refine concentrated_of_rate ha (ha.trans_lt hac) hθ hθ' hcost hp (div_pos hm hD) hD
    ?_ (div_mul_cancel₀ _ hD.ne') hm₁ hm₂
  field_simp
  exact hT'.le

end OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
end
end

-- OpenAI math · OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount.Concentration
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
open OAI.NumberTheory.ABC.Witt MvPolynomial

open OAI.NumberTheory.Vojta.Geometry.Jacobian.Count

lemma slots_ge (n k Q : ℕ) : 10 ^ 6 ≤ slots n k Q := by
  unfold slots
  apply le_trans (show 10^6 ≤ 3^20 from by norm_num)
  gcongr
  · norm_num

variable {α : Type} [Fintype α] {m p k B Q : ℕ}

lemma exp_le_three : Real.exp 1 ≤ 3 :=
  Real.exp_one_lt_d9.le.trans (by norm_num)

lemma bound_le : bound α + 1 ≤ coarse (Fintype.card α) := by
  have h := Real.exp_nat_mul 1 5
  rw [mul_one, Nat.cast_ofNat] at h
  unfold bound coarse
  rw [h]
  push_cast
  gcongr
  calc
    _ ≤ 2 * (3 : ℝ)^5 := by gcongr; exact exp_le_three
    _ ≤ _ := by norm_num

lemma le_oddH (n : ℕ) : 1/2 * n ≤ oddH (3 ^ n) := by
  have h : 1 ≤ Real.log 3 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    exact exp_le_three
  calc
    _ ≤ 1/2 * Real.log ↑(3 ^ n : ℕ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
      gcongr
      exact le_mul_of_one_le_right (by positivity) h
    _ ≤ 1/2 * harmonic (3 ^ n) := by
      gcongr
      simpa only [Nat.floor_natCast] using log_le_harmonic_floor ↑(3 ^ n : ℕ) (by positivity)
    _ ≤ _ := by
      unfold harmonic
      push_cast
      rw [Finset.mul_sum, oddH, Fin.sum_univ_eq_sum_range (fun j => 1 / (2*(j : ℝ)+1))]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← one_div, div_mul_div_comm, one_mul]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)

lemma oddH_le : oddH m ≤ m := by
  calc
    _ ≤ ∑ _ : Fin m, (1 : ℝ) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [div_le_one (by positivity)]
      exact le_add_of_nonneg_left (by positivity)
    _ = _ := by simp

lemma concentrate_aux (hp : 0 < p) (hk : 0 < k) {R : ℝ} (hR : 1 ≤ R)
    (hc : (2*Q+1) * (bound α + 1) ≤ R)
    (hm : (2 : ℝ) * k * R ≤ oddH m)
    (hB : (m : ℝ) ^ 3 * (p : ℝ) ^ m ≤ B) :
    Concentrated α m p (k * (B : ℝ)) 0 (1 / k) Q (Q + 1) := by
  have : 0 < R := zero_lt_one.trans_le hR
  have hH : 0 < oddH m := lt_of_lt_of_le (by positivity) hm
  have : (0 : ℝ) < m := hH.trans_le oddH_le
  have : (0 : ℝ) < B := lt_of_lt_of_le (by positivity) hB
  have hD : 0 < k * (B : ℝ) := by positivity
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  refine concentrated_of_rate (θ := 1/R) (by positivity) (by positivity) (by positivity)
    ((div_le_one (by positivity)).mpr hR) ?_ hp (div_pos hH hD) hD ?_
    (div_mul_cancel₀ _ hD.ne') (by positivity) ?_
  · field_simp
    linarith
  · field_simp
    calc
      _ ≤ (m : ℝ) * m^2 * (p : ℝ)^m := by gcongr; exact oddH_le
      _ = (m : ℝ)^3 * (p : ℝ)^m := by ring
      _ ≤ _ := hB.trans (le_mul_of_one_le_left (by positivity) hk1)
  · field_simp
    linarith

lemma concentrate (hp : 0 < p) (hk : 0 < k) (hm : m = slots (Fintype.card α) k Q)
    (hB : m ^ 3 * p ^ m ≤ B) :
    Concentrated α m p (k * (B : ℝ)) 0 (1 / k) Q (Q + 1) := by
  refine concentrate_aux hp hk (R := (2*(Q : ℝ)+1) * coarse (Fintype.card α)) ?_ ?_ ?_
    (by exact_mod_cast hB)
  · unfold coarse
    push_cast
    apply one_le_mul_of_one_le_of_one_le
    all_goals exact le_add_of_nonneg_left (by positivity)
  · exact mul_le_mul_of_nonneg_left bound_le (by positivity)
  · rw [hm, slots]
    refine le_trans ?_ (le_oddH _)
    push_cast
    linarith

lemma grid (hp : 0 < p) (hk : 0 < k) (hm : m = slots (Fintype.card α) k Q)
    (hB : m ^ 3 * p ^ m ≤ B) :
    ∃ cut : ℝ, ∃ ok bad : Finset (Exps α m),
      Q * bad.card < ok.card ∧
      (∀ e, shiftEn p e ≤ cut ↔ e ∈ ok ∨ e ∈ bad) ∧
      ∀ e ∈ ok, ∀ i : α, |rowWt p i e - k * B| ≤ B := by
  classical
  obtain ⟨cut, g, hg, hc⟩ := concentrate hp hk hm hB
  let ok := good g p (k * (B : ℝ)) cut (1 / k)
  have sub : ok ⊆ g := Finset.filter_subset _ _
  refine ⟨cut, ok, g \ ok, ?_, ?_, ?_⟩
  · have : Q * g.card < (Q + 1) * ok.card := by
      simp only [zero_mul, Real.exp_zero, Finset.sum_const, nsmul_eq_mul, mul_one] at hc
      rwa [← Nat.cast_lt (α := ℝ), Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    rwa [← Finset.card_sdiff_add_card_eq_card sub, mul_add, add_mul, one_mul, add_comm (Q * ok.card), Nat.add_lt_add_iff_right] at this
  · intro e
    rw [← hg, ← Finset.mem_union, Finset.union_sdiff_of_subset sub]
  · intro e he i
    obtain ⟨heg, he⟩ := Finset.mem_filter.mp he
    rw [err, one_div, inv_mul_cancel_left₀ (by positivity : (k:ℝ) ≠ 0)] at he
    apply le_trans _ ((le_add_of_nonneg_right (sub_nonneg.mpr ((hg e).mp heg))).trans he)
    unfold dev
    apply Finset.single_le_sum (f := fun j => |rowWt p j e - k * B|) (fun _ _ => abs_nonneg _)
    exact Finset.mem_univ i

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
end
end

-- OpenAI math · OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount.Exponents
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
open OAI.NumberTheory.ABC.Witt MvPolynomial

open OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
open Finsupp (weight)

variable {α : Type} [Fintype α] {p m B : ℕ}

def above (e : Exps α (m+1)) : Exps α m :=
  Finsupp.equivFunOnFinite.symm (fun a => e (a.1,a.2.succ))

def plug (x : Exps α m × (α → Fin B)) : Exps α (m+1) :=
  Finsupp.equivFunOnFinite.symm fun a =>
    Fin.cases (x.2 a.1).val (fun j => x.1 (a.1,j)) a.2

lemma above_plug (x : Exps α m × (α → Fin B)) : above (plug x) = x.1 := by
  ext ⟨i,j⟩
  simp [plug, above]

lemma base_plug (x : Exps α m × (α → Fin B)) (i : α) :
    plug x (i,0) = (x.2 i).val := by
  simp [plug]

lemma plug_inj : Function.Injective (plug (α:=α) (m:=m) (B:=B)) := by
  intro x y h
  refine Prod.ext ?_ (funext fun i => Fin.ext ?_)
  · rw [← above_plug, ← above_plug y, h]
  · rw [← base_plug, ← base_plug, h]

section

lemma box (s : Finset (Exps α m)) (B : ℕ) :
    ∃ t : Finset (Exps α (m+1)), t.card = s.card * B ^ Fintype.card α ∧
      ∀ e, e ∈ t ↔ above e ∈ s ∧ ∀ i, e (i,0) < B := by
  classical
  refine ⟨(s ×ˢ Finset.univ).image (plug (B:=B)), ?_, fun e => ?_⟩
  · rw [Finset.card_image_of_injective _ plug_inj, Finset.card_product, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin]
  rw [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [above_plug]
    refine ⟨(Finset.mem_product.mp hx).1, fun i => ?_⟩
    rw [base_plug]
    exact (x.2 i).isLt
  · rintro ⟨he, hb⟩
    refine ⟨(above e, fun i => ⟨_, hb i⟩),
      Finset.mem_product.mpr ⟨he, Finset.mem_univ _⟩, ?_⟩
    ext ⟨i,j⟩
    cases j using Fin.cases <;> simp [plug, above]

def en {s : ℕ} (p : ℕ) (a : α × Fin s) : ℝ :=
  ↑(2 * a.2.val - 1 : ℕ) * wt p a

lemma en_above (e : Exps α (m+1)) :
    weight (en p) e = shiftEn p (above e) := by
  have h (j : ℕ) : 2 * (j + 1) - 1 = 2*j+1 := by omega
  simp [shiftEn, Finsupp.weight_apply, Finsupp.sum_fintype, Fintype.sum_prod_type,
    Fin.sum_univ_succ, en, wt, above, h]

lemma scaledWt_above (v : α → ℝ) (e : Exps α (m+1)) :
    weight (scaledWt p v) e =
      ∑ i, v i * (e (i,0) + rowWt p i (above e)) := by
  classical
  simp [rowWt, Finsupp.weight_apply, Finsupp.sum_fintype, Fintype.sum_prod_type,
    Fin.sum_univ_succ, scaledWt, wt, above]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm _ (v i), mul_add, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl (fun _ _ => mul_left_comm ..)

lemma wt_above (e : Exps α (m+1)) :
    weight (wt p) e = ∑ i, (e (i,0) + rowWt p i (above e)) := by
  have : scaledWt (s:=m+1) p (fun _ : α => 1) = wt p := by
    funext a
    rw [scaledWt, one_mul]
  rw [← this, scaledWt_above]
  simp only [one_mul]

end

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
end
end

-- OpenAI math · OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount.SimultaneousTests
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
open OAI.NumberTheory.ABC.Witt MvPolynomial

open OAI.NumberTheory.Vojta.Geometry.Jacobian.Count

variable {α K : Type} [Fintype α] [Field K] {m p k B L : ℕ}

def RegularRows (p : ℕ) (center tol : ℝ) (f : WP α (m+1) K) : Prop :=
  OnSupp (fun e => ∀ i, |rowWt p i (above e) - center| ≤ tol) f

theorem count {ι : Type} [Fintype ι] {D D' : ℝ} (hp : 0 < p) (hk : 0 < k)
    (hm : m = slots (Fintype.card α) k (Fintype.card ι * L ^ Fintype.card α))
    (hB0 : 0 < B) (hB : m ^ 3 * p ^ m ≤ B)
    (hD : (Fintype.card α : ℝ) * (k + 2) * B ≤ D) (hD' : D' < L * B)
    (test : ι → WP α (m+1) K →ₐ[K] WP α (m+1) K)
    (hwt : ∀ i {f}, Deg (wt p) D f → Deg (wt p) D' (test i f))
    (hen : ∀ i {d f}, Deg (en p) d f → Deg (en p) d (test i f)) :
    ∃ f, f ≠ 0 ∧ Deg (wt p) D f ∧ ∀ i, RegularRows p (k * B) B (test i f) := by
  obtain ⟨cut, ok, bad, hc, hcut, hok⟩ := grid hp hk hm hB
  obtain ⟨U, hcu, hu⟩ := box ok B
  obtain ⟨V, hcv, hv⟩ := box bad (L * B)
  have hcard : Fintype.card (ι × V) < U.card := by
    rw [Fintype.card_prod, Fintype.card_coe, hcv, hcu, mul_pow,
      ← mul_assoc bad.card, ← mul_assoc, mul_comm bad.card, ← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right hc (by positivity)
  let ℓ : ι × V → WP α (m+1) K →ₗ[K] K := fun (i, e) =>
    (lcoeff K e.val).comp (test i).toLinearMap
  obtain ⟨f, hf, hsupp, hkill⟩ := OAI.NumberTheory.ABC.Count.solve hcard ℓ
  have hfwt : Deg (wt p) D f := by
    intro e he
    obtain ⟨he', hb⟩ := (hu e).mp (hsupp he)
    rw [wt_above]
    calc
      _ ≤ ∑ _ : α, ((k:ℝ) + 2) * B := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h : (e (i,0) : ℝ) < B := Nat.cast_lt.mpr (hb i)
        linarith only [h, (abs_le.mp (hok _ he' i)).2]
      _ ≤ D := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
        exact hD
  have hfen : Deg (en p) cut f := by
    intro e he
    rw [en_above, hcut]
    exact Or.inl ((hu e).mp (hsupp he)).1
  refine ⟨f, hf, hfwt, fun i e he => ?_⟩
  have he' : Finsupp.weight (en p) e ≤ cut := hen i hfen e he
  rw [en_above, hcut] at he'
  rcases he' with h|h
  · exact hok _ h
  · have hev : e ∈ V := by
      refine (hv e).mpr ⟨h, fun j => ?_⟩
      have h' := ((nsmul_le_weight (wt_nonneg p) e (j,0)).trans
        (hwt i hfwt e he)).trans_lt hD'
      rw [wt, Fin.val_zero, pow_zero, nsmul_eq_mul, mul_one] at h'
      exact_mod_cast h'
    exact (mem_support_iff.mp he (hkill (i,⟨e,hev⟩))).elim

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
end
end

-- OpenAI math · OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount.Divisibility
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
open OAI.NumberTheory.ABC.Witt MvPolynomial

variable {p s : ℕ} [Fact p.Prime] [NeZero s] {α σ R : Type} [CommRing R]

variable [DecidableEq α]

variable (p) in

def share (i : α) (r : α → ℕ) : WP α s R →ₐ[R] WP α s R :=
  waeval (p := p) fun j => wx i ^ r j * (if j = i then 1 else wx j)

def baseWt (i : α) (a : α × Fin s) : ℝ :=
  if a = (i, 0) then 1 else 0

variable {w : σ → ℝ} {i : α} {r : α → ℕ}
  {f : WP α s R} {d : ℝ}

lemma low_of_share (hf : Low (baseWt i) d (share p i r f)) (hw : ∀ a, 0 ≤ w a)
    (G : W p s (MvPolynomial σ R)) (hG : Low w 1 (W.base G))
    (x : α → W p s (MvPolynomial σ R))
    (hi : x i = G ^ r i) (hdiv : ∀ j, G ^ r j ∣ x j) :
    Low w d (waeval x f) := by
  choose Y hY using hdiv
  let z := fun j => if j = i then G else Y j
  rw [show waeval x f = waeval z (share p i r f) by
    rw [share, algHom_waeval]
    refine waeval_congr (fun j => ?_) f
    rw [map_mul, map_pow, map_waeval_wx]
    by_cases hj : j = i
    · subst j; simpa [z] using hi
    · simpa [hj, z] using hY j]
  refine hf.waeval fun j a => ?_
  unfold baseWt
  split
  · rename_i h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    simpa only [z, ↓reduceIte, W.base_apply] using hG
  · exact Low.any hw

inductive Var (α : Type)
  | g
  | y (j : α)
  | δ (j : α)

open Var

def pack {A : Type} (G : A) (Y Δ : α → A) : Var α → A
  | g => G
  | y j => Y j
  | δ j => Δ j

def charge (p k : ℕ) : Var α × Fin s → ℝ
  | (g, a) => if a = 0 then 1 else 0
  | (y _, _) => 0
  | (δ _, a) => k * (p : ℝ) ^ a.val

variable {k : ℕ}

omit [Fact p.Prime] [DecidableEq α] in
lemma charge_nonneg (v : Var α × Fin s) : 0 ≤ charge p k v := by
  unfold charge; split
  · split <;> positivity
  · exact le_rfl
  · positivity

omit [DecidableEq α] in
lemma low_g :
    Low (charge p k) 1 (W.base (wx (p := p) (s := s) (R := R) (g (α := α)))) := by
  rw [base_wx]; exact Low.X (by simp [charge])

omit [DecidableEq α] in
lemma low_specialize {q : WP (Var α) s R} (hq : Low (charge p k) d q)
    (hw : ∀ a, 0 ≤ w a)
    (G : W p s (MvPolynomial σ R)) (Y Δ : α → W p s (MvPolynomial σ R))
    (hG : Low w 1 (W.base G)) (hΔ : ∀ j, WLow w k (Δ j)) :
    Low w d (waeval (pack G Y Δ) q) := by
  refine hq.waeval ?_
  rintro (_ | j | j) a
  · change Low w (if a = 0 then 1 else 0) (G.slot a)
    split
    · subst a; exact hG
    · exact Low.any hw
  · exact Low.any hw
  · exact hΔ _ _

open OAI.NumberTheory.ABC.Vanishing

def slide (p : ℕ) (i : α) (r : α → ℕ) : Var α × Fin s → ℕ
  | (y j, a) => if j = i ∧ a = 0 then r j - 1 else r j * p ^ a.val
  | _ => 0

variable [CharP R p]

lemma slide_root (hi : ¬ p ∣ r i) :
    let Y' : α → W p s (WP (Var α) s R) :=
      fun j => W.map (Shear.send (y i, 0) (slide p i r)) (wx (y j))
    ∃ v, Y' i = v ^ r i ∧ ∀ j, v ^ r j ∣ Y' j := by
  intro Y'
  let U : W p s (WP (Var α) s R) :=
    W.mk fun a => if a = 0 then 1 else X (y i, a)
  have hU : W.base U = 1 := by simp [W.base_apply, U]
  obtain ⟨u, hu⟩ := Stability.root hi U hU
  have hri : 0 < r i := Nat.pos_of_ne_zero (fun h => hi (h ▸ dvd_zero p))
  have hu' : IsUnit u := by
    have : IsUnit (u ^ r i) := by rw [hu, W.isUnit_iff, hU]; exact isUnit_one
    exact isUnit_of_dvd_unit (dvd_pow_self u hri.ne') this
  let x : W p s (WP (Var α) s R) := W.teich (X (y i, 0))
  have he : Y' i = (x * u) ^ r i := by
    rw [mul_pow, hu]
    refine W.ext fun a => ?_
    rw [show x ^ r i = W.teich ((X (y i, 0)) ^ r i) from (map_pow _ _ _).symm,
      W.slot_teich_mul]
    by_cases ha : a = 0
    · subst a; simp [Y', slide, U, ← pow_succ, Nat.sub_add_cancel hri]
    · simp [Y', slide, U, ha, pow_mul]
  refine ⟨_, he, fun j => ?_⟩
  by_cases hj : j = i
  · subst j; exact he.symm.dvd
  rw [mul_pow]
  have ey : Y' j = x ^ r j * wx (y j) := by
    refine W.ext fun a => ?_
    rw [show x ^ r j = W.teich ((X (y i, 0)) ^ r j) from (map_pow _ _ _).symm,
      W.slot_teich_mul]
    simp [Y', slide, hj, pow_mul]
  rw [ey]
  exact mul_dvd_mul_left _ ((hu'.pow _).dvd)

lemma low_free_formal (hi : ¬ p ∣ r i) (hf : Low (baseWt i) d (share p i r f)) :
    Low (charge p 0) d
      (waeval (fun j => wx (p := p) (R := R) g ^ r j * wx (y j)) f) := by

  apply Stability.low_of_shear (r := slide p i r) (b := (y i, 0)) (v := charge p 0)
  · intro z; rw [show charge p 0 (y i, (0 : Fin s)) = 0 from rfl, mul_zero, add_zero]
  obtain ⟨v, hv, hd⟩ := slide_root (s := s) (R := R) hi
  rw [algHom_waeval]
  simp only [map_mul, map_pow,
    Stability.map_wx_same (r := slide p i r) _ g (fun _ => rfl)]
  refine low_of_share hf charge_nonneg (wx g * v) ?_ _ ?_ ?_
  · rw [map_mul]
    exact low_g.mul_right charge_nonneg
  · rw [mul_pow, ← hv]
  · intro j
    rw [mul_pow]
    exact mul_dvd_mul_left _ (hd j)

lemma low_free (hi : ¬ p ∣ r i) (hf : Low (baseWt i) d (share p i r f))
    (hw : ∀ a, 0 ≤ w a)
    (G : W p s (MvPolynomial σ R)) (hG : Low w 1 (W.base G))
    (x : α → W p s (MvPolynomial σ R)) (hdiv : ∀ j, G ^ r j ∣ x j) :
    Low w d (waeval x f) := by
  choose Y hY using hdiv
  have h := low_specialize (low_free_formal hi hf) hw G Y 0 hG (fun _ => WLow.zero)
  rw [funext hY]
  simpa only [algHom_waeval, map_mul, map_pow, map_waeval_wx, pack] using h

def shrink (p k : ℕ) : Var α × Fin s → ℕ
  | (δ _, a) => k * p ^ a.val
  | _ => 0

lemma low_translated_formal (hi : ¬ p ∣ r i) (hf : Low (baseWt i) d (share p i r f))
    (hk : ∀ j, s + r j ≤ k + 1) :
    Low (charge p k) d
      (waeval (fun j => wx (p := p) (R := R) g ^ r j * wx (y j) + wx (δ j)) f) := by

  apply Stability.low_of_shear (r := shrink p k) (b := (g, 0)) (v := charge p 0)
  · rintro ⟨(_ | j | j), a⟩ <;> simp [shrink, charge]
  rw [algHom_waeval]
  refine low_free hi hf charge_nonneg _ low_g _ fun j => ?_
  rw [map_add, map_mul, map_pow, Stability.map_wx_same _ g (fun _ => rfl)]
  refine dvd_add (dvd_mul_right _ _) ?_
  let G := wx (p := p) (s := s) (R := R) (g (α := α))
  calc
    _ ∣ W.teich (W.base G) ^ k := Stability.dvd_teich_power _ (hk j)
    _ ∣ _ := by
      refine ⟨wx (δ j), W.ext fun a => ?_⟩
      rw [← map_pow, W.slot_teich_mul]
      simp [shrink, G, pow_mul]

theorem stability (hi : ¬ p ∣ r i) (hf : Low (baseWt i) d (share p i r f))
    (hk : ∀ j, s + r j ≤ k + 1) (hw : ∀ a, 0 ≤ w a)
    {G : W p s (MvPolynomial σ R)} {Y Δ : α → W p s (MvPolynomial σ R)}
    (hG : Low w 1 (W.base G)) (hΔ : ∀ j, WLow w k (Δ j)) :
    Low w d (waeval (fun j => G ^ r j * Y j + Δ j) f) := by
  have h := low_specialize (low_translated_formal hi hf hk) hw G Y Δ hG hΔ
  simpa only [algHom_waeval, map_add, map_mul, map_pow, map_waeval_wx, pack] using h

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
end
end

-- OpenAI math · OAI.NumberTheory.Vojta.Geometry.WittDifferential
section
section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.WittDifferential
open MvPolynomial OAI.NumberTheory.ABC.Witt

variable {p s : ℕ} [Fact p.Prime] [NeZero s]
variable {R A : Type*} [CommRing R] [CommRing A] {σ : Type*}

omit [NeZero s] in
theorem witt_mem (S : Subring R) (x : W p s R) :
    x ∈ (W.map S.subtype).range ↔ ∀ j, x.slot j ∈ S := by
  constructor
  · rintro ⟨y, rfl⟩ j; exact (y.slot j).property
  · intro h
    exact ⟨.mk fun j => ⟨x.slot j, h j⟩, rfl⟩

section
variable [CharP R p]

private theorem slot_mul_starts {j : Fin s} (x y : W p s R) (hx : x.Starts j.val) :
    (x*y).slot j = W.base y ^ (p ^ j.val) * x.slot j := by
  have hy : W.Starts 1 (y - W.teich (W.base y)) := W.starts_one_iff.mpr (by simp)
  have hs := hx.mul hy
  rw [← W.slot_teich_mul,
    show x*y = W.teich (W.base y) * x + x*(y-W.teich (W.base y)) by ring,
    W.slot_add_of_starts _ _ (hs.mono (Nat.le_succ _)), hs _ (Nat.lt_succ_self _), add_zero]

private theorem symbol_aux [Fintype σ] (φ : A →+* W p s R) (j : Fin s) (hj : 0 < j.val)
    (x y : σ → W p s R) (h : ∀ i, (x i - y i).Starts j.val) (f : MvPolynomial σ A) :
    (eval₂Hom φ x f - eval₂Hom φ y f).Starts j.val ∧
      (eval₂Hom φ x f - eval₂Hom φ y f).slot j =
      ∑ i, iterateFrobenius R p j.val (W.base (eval₂Hom φ x (pderiv i f))) *
        (x i - y i).slot j := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a => simp [W.Starts.zero]
  | add f g hf hg =>
    rw [map_add, map_add, add_sub_add_comm]
    refine ⟨hf.1.add hg.1, ?_⟩
    rw [W.slot_add_of_starts _ _ hg.1, hf.2, hg.2]
    simp only [map_add, add_mul, Finset.sum_add_distrib]
  | mul_X f k hf =>
    have hxy : W.base (x k) = W.base (y k) :=
      sub_eq_zero.mp (by rw [← map_sub]; exact h k 0 hj)
    rw [map_mul, map_mul, eval₂Hom_X', eval₂Hom_X',
      show eval₂Hom φ x f * x k - eval₂Hom φ y f * y k =
        (eval₂Hom φ x f - eval₂Hom φ y f) * y k + (x k-y k) * eval₂Hom φ x f by ring]
    refine ⟨(hf.1.mul_right _).add ((h k).mul_right _), ?_⟩
    rw [W.slot_add_of_starts _ _ ((h k).mul_right _), slot_mul_starts _ _ hf.1,
      slot_mul_starts _ _ (h k), hf.2, Finset.mul_sum]
    simp only [pderiv_mul, pderiv_X, map_add, map_mul, eval₂Hom_X', add_mul, Finset.sum_add_distrib]

    congr 1
    · rw [← hxy]
      exact Finset.sum_congr rfl fun _ _ => by rw [← iterateFrobenius_def]; ring
    · rw [Finset.sum_eq_single k]
      · simp [iterateFrobenius_def]
      · intro i _ ne; simp [Ne.symm ne]
      · simp

def cut (j : Fin s) (x : W p s R) : W p s R :=
  W.mk (fun k => if k.val < j.val then x.slot k else 0)

theorem symbol_cut [Fintype σ] (φ : A →+* W p s R) (j : Fin s) (hj : 0 < j.val)
    (x : σ → W p s R) (f : MvPolynomial σ A) :
    (eval₂Hom φ (fun i => cut j (x i)) f).slot j =
    (eval₂Hom φ x f).slot j -
      ∑ i, iterateFrobenius R p j.val (W.base (eval₂Hom φ x (pderiv i f))) * (x i).slot j := by
  have hsplit (i : σ) : x i - cut j (x i) =
      W.mk (fun k => if k.val < j.val then 0 else (x i).slot k) := by
    rw [sub_eq_iff_eq_add]
    apply W.ext
    intro k
    rw [W.slot_add_of_disjoint]
    · by_cases h : k < j <;> simp [cut, h]
    · intro l
      by_cases h : l < j <;> simp [cut, h]
  have hs := symbol_aux φ j hj x (fun i => cut j (x i)) (fun i => by
    rw [hsplit]
    exact fun k hk => ite_eq_left hk) f
  rw [eq_sub_iff_add_eq]
  calc
    _ = (eval₂Hom φ (fun i => cut j (x i)) f).slot j +
        (eval₂Hom φ x f - eval₂Hom φ (fun i => cut j (x i)) f).slot j := by
      simp only [hs.2, hsplit, lt_self_iff_false, ↓reduceIte]
    _ = _ := by rw [← W.slot_add_of_starts _ _ hs.1, add_sub_cancel]

end
end OAI.NumberTheory.Vojta.Geometry.WittDifferential
end
end
end

-- OpenAI math · OAI.NumberTheory.Vojta.Geometry.WittTransition.Filtration
section
section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Jacobian
open MvPolynomial OAI.NumberTheory.ABC.Witt

structure EnergyFiltration (R : Type*) [CommRing R] where
  has : ℝ → R → Prop
  zero {d} : has d 0
  weaken {d e x} : has d x → d ≤ e → has e x
  add {d x y} : has d x → has d y → has d (x + y)
  neg {d x} : has d x → has d (-x)
  one : has 0 1
  mul {d e x y} : has d x → has e y → has (d + e) (x * y)

namespace EnergyFiltration
variable {R A σ ι : Type*} [CommRing R] [CommRing A] (F : EnergyFiltration R) {d e : ℝ}

lemma sub {x y} (hx : F.has d x) (hy : F.has d y) : F.has d (x - y) :=
  sub_eq_add_neg x y ▸ F.add hx (F.neg hy)

lemma pow {x} (hx : F.has d x) (n : ℕ) : F.has (n * d) (x ^ n) := by
  induction n with
  | zero => simpa using F.one
  | succ n ih => rw [pow_succ, Nat.cast_succ, add_mul, one_mul]; exact F.mul ih hx

lemma sum {x : ι → R} {s : Finset ι} (h : ∀ i ∈ s, F.has d (x i)) :
    F.has d (∑ i ∈ s, x i) :=
  Finset.sum_induction _ _ (fun _ _ => F.add) F.zero h

lemma prod {x : ι → R} {d : ι → ℝ} {s : Finset ι} (h : ∀ i ∈ s, F.has (d i) (x i)) :
    F.has (∑ i ∈ s, d i) (∏ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using F.one
  | @insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at h
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact F.mul h.1 (ih h.2)

lemma powerProduct {x : σ → R} {w : σ → ℝ}
    (h : ∀ i, F.has (w i) (x i)) (m : σ →₀ ℕ) :
    F.has (Finsupp.weight w m) (∏ i ∈ m.support, x i ^ m i) := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  exact F.prod (fun i _ => by rw [nsmul_eq_mul]; exact F.pow (h i) _)

lemma eval₂_of_degree (φ : A →+* R) (hc : ∀ a, F.has 0 (φ a)) {x : σ → R}
    (hd : 0 ≤ d) (hx : ∀ i, F.has d (x i)) {f : MvPolynomial σ A} (he : f.totalDegree ≤ e) :
    F.has (e * d) (eval₂Hom φ x f) := by
  change F.has _ (eval₂ ..)
  rw [eval₂_eq]
  refine F.sum fun m hm => F.weaken (F.mul (hc _) (F.powerProduct hx m)) ?_
  simpa [Finsupp.weight_apply, Finsupp.sum, ← Finset.sum_mul] using
    mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (le_totalDegree hm)).trans he) hd

def poly (w : σ → ℝ) : EnergyFiltration (MvPolynomial σ R) where
  has d f := ∀ m, F.has (d - Finsupp.weight w m) (f.coeff m)
  zero _ := by rw [coeff_zero_apply]; exact F.zero
  weaken h le m := F.weaken (h m) (by gcongr)
  add h g m := by rw [coeff_add_apply]; exact F.add (h m) (g m)
  neg h m := by rw [coeff_neg_apply]; exact F.neg (h m)
  one m := by
    classical
    rw [coeff_one_apply]
    split
    · subst m; simpa using F.one
    · exact F.zero
  mul h g m := by
    classical
    rw [coeff_mul_apply]
    refine F.sum ?_
    rintro ⟨a, b⟩ hab
    obtain rfl : a+b = m := Finset.mem_antidiagonal.mp hab
    exact F.weaken (F.mul (h a) (g b)) (by rw [map_add]; linarith)

lemma poly_C (w : σ → ℝ) {x} (h : F.has d x) : (F.poly w).has d (C x) := by
  classical
  intro m
  rw [coeff_C_apply]
  split
  · subst m; simpa using h
  · exact F.zero

lemma poly_X (w : σ → ℝ) (i : σ) : (F.poly w).has (w i) (X i) := by
  classical
  intro m
  rw [coeff_X_apply]
  split
  · subst m; simpa [Finsupp.weight_apply] using F.one
  · exact F.zero

section
open AddMonoidAlgebra

private lemma single_rees (x : R) :
    (∀ a, F.has a ((single d x).coeff a)) ↔ F.has d x := by
  simp only [coeff_single]
  constructor
  · intro h; simpa using h d
  · intro h a
    rw [Finsupp.single_apply]
    split
    · subst a; exact h
    · exact F.zero

private def rees : Subring (AddMonoidAlgebra R ℝ) :=
  { carrier := {x | ∀ a, F.has a (x.coeff a)}
    zero_mem' := fun _ => F.zero
    one_mem' := (F.single_rees (d := 0) 1).mpr F.one, add_mem' hx hy a := F.add (hx a) (hy a)
    neg_mem' hx a := F.neg (hx a)
    mul_mem' hx hy a := by
      rw [coeff_mul_apply_left]
      unfold Finsupp.sum
      refine F.sum fun b _ => ?_
      simpa using F.mul (hx b) (hy (-b+a)) }

variable {p s : ℕ} [Fact p.Prime]

private theorem witt_rees {x : W p s R} :
    (∀ j : Fin s, F.has (d * p ^ j.val) (x.slot j)) ↔
    W.teich (single d (1 : R)) * W.map (singleZeroRingHom (M := ℝ)) x ∈
      (W.map F.rees.subtype).range := by
  rw [WittDifferential.witt_mem]
  refine forall_congr' fun j => ?_
  rw [W.slot_teich_mul, single_pow, one_pow, W.slot_map]
  change _ ↔ single _ 1 * single 0 _ ∈ _
  rw [single_mul_single, add_zero, one_mul, nsmul_eq_mul, Nat.cast_pow, mul_comm _ d]
  exact (F.single_rees _).symm

end

structure Allowance where
  val : ℕ → ℝ
  nn : 0 ≤ val 0
  mono : Monotone val
  supadd : ∀ i j, val i + val j ≤ val (i+j)

lemma Allowance.nonneg (a : Allowance) (i : ℕ) :
    0 ≤ a.val i := a.nn.trans (a.mono i.zero_le)

variable {p s : ℕ} [Fact p.Prime]

open AddMonoidAlgebra in
private theorem witt_allowance {x : W p s R} (a : Allowance) :
    (∀ j : Fin s, F.has ((d + a.val j.val) * p ^ j.val) (x.slot j)) ↔
    ∀ i : Fin s, W.teich (single (d + a.val i.val) (1 : R)) *
      W.map (singleZeroRingHom (M := ℝ)) (W.trunc (t := i.val + 1) i.isLt x) ∈
        (W.map F.rees.subtype).range := by
  simp only [← witt_rees, W.slot_trunc]
  constructor
  · intro h i j
    refine F.weaken (h _) ?_
    rw [Fin.val_castLE]
    have : a.val j.val ≤ a.val i.val := a.mono (Nat.le_of_lt_succ j.isLt)
    gcongr
  · intro h j; exact h j (Fin.last _)

private theorem witt_sum {a : Allowance} {x : ι → W p s R} {u : Finset ι}
    (h : ∀ b ∈ u, ∀ j : Fin s, F.has ((d + a.val j.val) * p ^ j.val) ((x b).slot j)) :
    ∀ j : Fin s, F.has ((d + a.val j.val) * p ^ j.val) ((∑ b ∈ u, x b).slot j) := by
  simp only [witt_allowance] at h ⊢
  intro i
  rw [map_sum, map_sum, Finset.mul_sum]
  exact sum_mem fun b hb => h b hb i

variable [CharP R p]

def witt (a : Allowance) : EnergyFiltration (W p s R) where
  has d x := ∀ j : Fin s, F.has ((d + a.val j.val) * p ^ j.val) (x.slot j)
  zero j := by rw [W.slot_zero]; exact F.zero
  weaken h le j := F.weaken (h j) (by gcongr)
  add hx hy := by
    simp only [witt_allowance] at hx hy ⊢
    intro i; rw [map_add, map_add, mul_add]; exact add_mem (hx i) (hy i)
  neg hx := by
    simp only [witt_allowance] at hx ⊢
    intro i; rw [map_neg, map_neg, mul_neg]; exact neg_mem (hx i)
  one j := by
    rw [← map_one W.teich, W.slot_teich]
    split
    · exact F.weaken F.one (by have := a.nonneg j.val; positivity)
    · exact F.zero
  mul {d e x y} hx hy := by
    rw [← W.sum_single x, ← W.sum_single y, Finset.sum_mul]
    refine F.witt_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine F.witt_sum fun j _ k => ?_
    rw [W.single_mul_single, W.slot_single]
    split
    · rename_i hk
      refine F.weaken (F.mul (F.pow (hx i) (p ^ j.val)) (F.pow (hy j) (p ^ i.val))) ?_
      rw [hk, pow_add]
      push_cast
      linarith only [mul_nonneg (sub_nonneg.mpr (a.supadd i.val j.val))
        (show 0 ≤ (p : ℝ)^i.val * p^j.val by positivity)]
    · exact F.zero

end EnergyFiltration
end OAI.NumberTheory.Vojta.Geometry.Jacobian
end
end
end

-- OpenAI math · OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount.Substitution
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
open OAI.NumberTheory.ABC.Witt MvPolynomial

open OAI.NumberTheory.Vojta.Geometry.Jacobian

variable {α R : Type} {s p E : ℕ} [Fact p.Prime] [CommRing R]
  {d : ℝ} {f : WP α s R}

section
variable [CharP R p]

def degFil (w : α → ℝ) : EnergyFiltration (MvPolynomial α R) where
  has := Deg w
  zero := Deg.zero
  weaken := Deg.mono
  add := Deg.add
  neg := Deg.neg
  one := Deg.one le_rfl
  mul := Deg.mul

def allowance : EnergyFiltration.Allowance where
  val j := ↑(2 * j - 1 : ℕ)
  nn := by norm_num
  mono := by intro i j h; rw [Nat.cast_le]; omega
  supadd := by intro i j; rw [← Nat.cast_add, Nat.cast_le]; omega

def F : EnergyFiltration (W p s (WP α s R)) :=
  (degFil (en p)).witt allowance

lemma F_wx (i : α) : (F (R:=R) (p:=p) (s:=s)).has 0 (wx i) := by
  intro j
  rw [slot_wx, zero_add]
  exact Deg.X le_rfl

lemma F_waeval (hf : Deg (en p) d f)
    {x : α → W p s (WP α s R)} (hx : ∀ i, F.has 0 (x i)) :
    Deg (en p) d (waeval x f) := by
  refine hf.waeval fun i j => ?_
  have h := hx i j
  rw [zero_add] at h
  exact h

lemma en_pull [Fintype α] (m : Matrix α α (W p s R))
    (hf : Deg (en p) d f) : Deg (en p) d (pull m f) := by
  refine F_waeval hf fun i => F.sum fun j _ => ?_
  dsimp only
  rw [← zero_add (0 : ℝ), Matrix.map_apply]
  refine F.mul ?_ (F_wx j)
  intro h
  rw [W.slot_map, zero_add]
  exact Deg.C (mul_nonneg (allowance.nonneg _) (by positivity))

lemma en_share [DecidableEq α] (i : α) (r : α → ℕ)
    (hf : Deg (en p) d f) : Deg (en p) d (share p i r f) := by
  refine F_waeval hf fun j => ?_
  rw [← zero_add (0 : ℝ)]
  apply F.mul
  · simpa only [mul_zero] using F.pow (F_wx (p:=p) (s:=s) (R:=R) i) (r j)
  · split
    · exact F.one
    · exact F_wx j

end

variable [DecidableEq α]

lemma wt_share (i : α) {r : α → ℕ} (hr : ∀ j, r j ≤ E)
    (hf : Deg (wt p) d f) : Deg (wt p) ((E + 1)*d) (share p i r f) := by
  have h : Deg (scaledWt p (fun _ => E + 1)) ((E + 1)*d) f :=
    hf.scaled (by positivity)
  refine h.waeval_scaled fun j => WDeg.mul ((WDeg.wx.pow _).mono ?_) ?_
  · rw [mul_one]
    exact Nat.cast_le.mpr (hr j)
  · split
    · exact WDeg.one.mono zero_le_one
    · exact WDeg.wx

lemma low_share (i : α) {r : α → ℕ}
    (hf : Low (scaledWt p (fun j => r j)) d f) :
    Low (scaledWt p (fun j => if j = i then 1 else 0)) d (share p i r f) := by
  let v : α → ℝ := fun j => if j = i then 1 else 0
  refine hf.waeval_scaled fun j => ?_
  rw [← add_zero ((r j : ℕ) : ℝ)]
  apply WLow.mul
  · have : (r j : ℝ) = r j * v i := by simp [v]
    rw [this]
    exact WLow.wx_scaled.pow _
  · split
    · exact WLow.one
    · rename_i hj
      have : v j = 0 := ite_eq_right hj
      change WLow (scaledWt p v) 0 (wx (R:=R) (s:=s) (p:=p) j)
      rw [← this]
      exact WLow.wx_scaled

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
end
end

-- OpenAI math · OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount.InitialPolynomial
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
open OAI.NumberTheory.ABC.Witt MvPolynomial

open OAI.NumberTheory.Vojta.Geometry.Jacobian.Count

variable {α β K : Type} [Fintype α] [Field K] {m p E : ℕ}
  {c tol : ℝ} {f : WP α (m+1) K}

lemma regular_low (hf : RegularRows p c tol f) (r : α → ℕ) :
    Low (scaledWt p (fun j => r j)) (↑(∑ j, r j) * (c - tol)) f := by
  intro e he
  rw [scaledWt_above, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  linarith only [(abs_le.mp (hf e he j)).1, (Nat.cast_nonneg (e (j,0)) : (0:ℝ) ≤ _)]

variable [DecidableEq α] [Fact p.Prime]

lemma regular_share (hf : RegularRows p c tol f)
    {i : α} {r : α → ℕ} (h : RegularRows p c tol (share p i r f)) :
    Low (baseWt i) (↑(∑ j, r j) * (c - tol) - (c + tol)) (share p i r f) := by
  intro e he
  have h' := low_share i (regular_low hf r) e he
  simp only [scaledWt_above, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] at h'
  simp [baseWt, Finsupp.weight_apply, Finsupp.sum_fintype]
  rw [Nat.cast_sum] at h'
  linarith only [h', (abs_le.mp (h e he i)).2]

def Margin (n s E ρ D c tol : ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t →
    ((t - 1) / n - t / E + (E + s) * ρ) * D ≤ t * (c - tol) - (c + tol)

variable (M : β → (Matrix α α (W p (m+1) K))ˣ)
  {ρ D : ℝ}

lemma target_regular [CharP K p] (hp : E < p)
    (margin : Margin (Fintype.card α) ↑(m+1) E ρ D c tol) (hc : 0 ≤ c + tol)
    (hw : Deg (wt p) D f)
    (hf : ∀ b, RegularRows p c tol (pull (M b).val f))
    (hs : ∀ b i (r : α → ℕ), (∀ j, r j ≤ E) →
      RegularRows p c tol (share p i r (pull (M b).val f))) :
    IsTarget E M ρ D f := by
  refine ⟨hw, ?_⟩
  intro b r hr σ w hw G Y Δ hG hΔ
  refine Low.mono ?_ (margin _ (Nat.cast_nonneg _))
  by_cases h : ∀ i, r i = 0
  · refine (Low.any hw).mono ?_
    simp [h]
    linarith only [hc]
  push Not at h
  obtain ⟨i, hi⟩ := h
  have hi' : ¬ p ∣ r i := fun hd =>
    hp.not_ge ((Nat.le_of_dvd (Nat.pos_of_ne_zero hi) hd).trans (hr i))
  refine stability (k:=E+(m+1)) hi' (regular_share (hf b) (hs b i r hr)) ?_ hw hG ?_
  · intro j; have := hr j; omega
  · rw [Nat.cast_add]
    exact hΔ

def test : β × Option (α × (α → Fin (E+1))) →
    WP α (m+1) K →ₐ[K] WP α (m+1) K
  | (b, none) => pull (M b).val
  | (b, some (i,r)) => (share p i (fun j => r j)).comp (pull (M b).val)

theorem initial [Fintype β] [CharP K p] {k B L : ℕ} (hp : E < p) (hk : 0 < k)
    (hm : m = slots (Fintype.card α) k
      (tests (Fintype.card α) (Fintype.card β) E * L ^ Fintype.card α))
    (hB0 : 0 < B) (hB : m ^ 3 * p ^ m ≤ B)
    (hD : (Fintype.card α : ℝ) * (k + 2) * B ≤ D) (hL : (E + 1)*D < L * B)
    (margin : Margin (Fintype.card α) ↑(m+1) E ρ D (k * B) B) :
    ∃ f, f ≠ 0 ∧ IsTarget E M ρ D f := by
  refine Exists.elim (count (Nat.zero_le E |>.trans_lt hp) hk ?_ hB0 hB hD hL
    (test (E:=E) M) ?_ ?_) ?_
  · rw [Fintype.card_prod, Fintype.card_option, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fin]
    exact hm
  · rintro ⟨b, _|⟨i,r⟩⟩ f h
    · apply (deg_pull (M b).val h).mono
      exact le_mul_of_one_le_left (le_trans (by positivity) hD) (by simp)
    · rw [test, AlgHom.comp_apply]
      exact wt_share i (fun j => Nat.le_of_lt_succ (r j).isLt) (deg_pull (M b).val h)
  · rintro ⟨b, _|⟨i,r⟩⟩ d f h
    · exact en_pull (M b).val h
    · rw [test, AlgHom.comp_apply]
      exact en_share i (fun j => r j) (en_pull (M b).val h)
  · rintro f ⟨hf, hfwt, ht⟩
    refine ⟨f, hf, target_regular M hp margin (by positivity) hfwt
      (fun b => ht (b, none)) (fun b i r hr => ?_)⟩
    simpa only [test, AlgHom.comp_apply] using
      ht (b, some (i, fun j => ⟨r j, Nat.lt_succ_of_le (hr j)⟩))

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
end
end

-- OpenAI math · OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount.Extraction
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
open OAI.NumberTheory.ABC.Witt MvPolynomial
open OAI.NumberTheory.ABC.Vanishing

variable {p s : ℕ} [Fact p.Prime] {α β R : Type} [Fintype α] [CommRing R]
variable {f : WP α s R}

lemma pull_extract {σ : Type} (c : Matrix α α (W p s R)) (u : W p s (MvPolynomial σ R))
    {δ η : α → W p s (MvPolynomial σ R)} (h : (c.map (W.map C)).mulVec η = δ)
    (m : σ →₀ ℕ) (f : WP α s R) :
    pull c (extract u δ m f) = extract u η m (pull c f) := by
  conv_lhs => rw [pull, waeval_extract_poly]
  rw [extract, waeval_pull, ← h]
  refine congrArg (coeffL m) (waeval_congr (fun i => ?_) f)
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul,
    W.algHom_map_C, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [mul_left_comm, ← mul_add]

variable [DecidableEq α] [NeZero s]
  {E : ℕ} {M : β → (Matrix α α (W p s R))ˣ} {ρ D : ℝ}

lemma extract_target (hf : IsTarget E M (2 * ρ) D f)
    (u : W p s (WP α s R))
    {m : α × Fin s →₀ ℕ} (hm : Finsupp.weight (wt p) m ≤ ρ * D) :
    IsTarget E M ρ D (extract u wx m f) := by
  refine ⟨deg_extract hf.deg u wx m, ?_⟩
  intro b r hr σ w hw G Y Δ hG hΔ t

  let η : α → W p s (WP α s R) :=
    ((M b)⁻¹.val.map (W.map C)).mulVec wx
  have hη : ((M b).val.map (W.map C)).mulVec η = wx := by
    unfold η
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, Units.mul_inv,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]
  let v : α × Fin s → ℝ := (E + (s : ℝ)) • wt p
  have ηlow (i) : WLow v (E + s) (η i) := by
    rw [← zero_add (E + (s : ℝ))]
    refine WLow.sum fun j _ => WLow.map_C.mul ?_
    exact fun _ => Low.X le_rfl

  have nn : ∀ i, 0 ≤ Sum.elim v w i := by
    rintro (i | i)
    · exact mul_nonneg (by positivity : 0 ≤ E + (s : ℝ)) (wt_nonneg p i)
    · exact hw i
  let L := W.map (p := p) (s := s) (rename (R := R) (Sum.inl (α := α × Fin s) (β := σ)))
  let N := W.map (p := p) (s := s) (rename (R := R) (Sum.inr (α := α × Fin s) (β := σ)))
  have hNG : Low (Sum.elim v w) 1 (W.base (N G)) :=
    hG.rename fun _ => le_rfl
  have hpert (i) :
      WLow (Sum.elim v w) (E + s) (L u * N (Δ i) + L (η i)) := by
    refine WLow.add ?_ (fun j => (ηlow i j).rename fun _ => le_rfl)
    rw [← zero_add (E + (s : ℝ))]
    exact (WLow.any nn).mul (fun j => (hΔ i j).rename fun _ => le_rfl)
  have hstep := hf.order b r hr nn (N G) (fun i => L u * N (Y i)) _ hNG hpert

  rw [pull_extract _ u hη, waeval_extract_poly,
    show (fun i => L u * N (G ^ r i * Y i + Δ i) + L (η i)) =
      (fun i => N G ^ r i * (L u * N (Y i)) + (L u * N (Δ i) + L (η i))) by
        funext i; rw [map_add, map_mul, map_pow, mul_add, add_assoc, mul_left_comm]]
  refine (hstep.coeffL m).mono ?_
  rw [weight_smul]
  linarith only [mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ E + (s : ℝ))]

lemma IsTarget.extract (hf : IsTarget E M (2 * ρ) D f)
    {x : α → W p s R} (u : W p s R)
    (hx : ¬ Low (wt p) (ρ * D) (shift (fun i => u * x i) f)) :
    ∃ g, IsTarget E M ρ D g ∧ waeval x g ≠ 0 := by
  unfold Low OnSupp at hx
  push Not at hx
  obtain ⟨m, hm, hwt⟩ := hx
  refine ⟨_, extract_target hf (W.map C u) hwt.le, ?_⟩
  simpa only [waeval_extract, shift, map_mul] using mem_support_iff.mp hm

lemma IsTarget.pow (hf : IsTarget E M ρ D f) (k : ℕ) :
    IsTarget E M ρ (k * D) (f ^ k) := by
  refine ⟨hf.deg.pow _, ?_⟩
  intro b r hr σ w hw G Y Δ hG hΔ t
  rw [map_pow, map_pow, mul_left_comm]
  exact (hf.order b r hr hw G Y Δ hG hΔ).pow _

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
end
end

-- OpenAI math · OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount.ExceptionalPolynomial
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
open OAI.NumberTheory.ABC.Witt MvPolynomial

lemma homogeneous_avoid {α K : Type} [Nonempty α] [Field K]
    {q : MvPolynomial α K} (hne : q ≠ 0) {d : ℕ}
    (hd : q.totalDegree ≤ d) (hcard : d < Cardinal.mk K) :
    ∃ g : MvPolynomial α K, g ≠ 0 ∧ g.IsHomogeneous d ∧
      ∀ x : α → K, eval x g ≠ 0 → ∃ c : K, eval (c • x) q ≠ 0 := by
  obtain ⟨i, hi, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((sum_homogeneousComponent q).trans_ne hne)
  have hid : i ≤ d := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hd
  obtain ⟨a⟩ := ‹Nonempty α›
  refine ⟨homogeneousComponent i q * X a ^ (d - i),
    mul_ne_zero hn (pow_ne_zero _ (X_ne_zero _)), ?_, ?_⟩
  · simpa only [Nat.add_sub_of_le hid] using
      (homogeneousComponent_isHomogeneous i q).mul (isHomogeneous_X_pow a (d - i))
  intro x hx
  let p := ∑ n ∈ Finset.range (q.totalDegree + 1),
    Polynomial.monomial n (eval x (homogeneousComponent n q))
  have hp : p.coeff i ≠ 0 := by
    rw [map_mul] at hx
    simpa only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply,
      Finset.sum_ite_eq', ite_eq_left hi] using left_ne_zero_of_mul hx
  have hpd : p.natDegree ≤ d :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun n hn =>
      (Polynomial.natDegree_monomial_le _).trans
        ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)).trans hd)
  obtain ⟨c, hc⟩ := p.exists_eval_ne_zero_of_natDegree_lt_card
    (fun h => hp (by rw [h, Polynomial.coeff_zero]))
    ((Nat.cast_le.mpr hpd).trans_lt hcard)
  refine ⟨c, ne_of_eq_of_ne ?_ hc⟩
  conv_lhs => rw [← sum_homogeneousComponent q, map_sum]
  unfold p
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.eval_monomial,
    OAI.NumberTheory.ABC.Curve.eval_smul (homogeneousComponent_isHomogeneous j q), mul_comm]

open OAI.NumberTheory.ABC.Zero

lemma IsTarget.project {α β : Type} [Nonempty α] [Fintype α] [DecidableEq α]
    {E T₀ p s : ℕ} [Fact p.Prime] [NeZero s]
    {M : β → (Matrix α α (W p s (ZMod p)))ˣ}
    (hT : 0 < T₀) (hp : (rise (Fintype.card α))^[s - 1] T₀ < p)
    {f : WP α s (ZMod p)} (hn : f ≠ 0)
    (hf : IsTarget E M (2 * (1 / T₀)) (T₀ * (p : ℝ) ^ (s - 1)) f) :
    ∃ g : MvPolynomial α (ZMod p), g ≠ 0 ∧
      g.IsHomogeneous ((rise (Fintype.card α))^[s - 1] T₀) ∧
      Avoids E T₀ M (1 / T₀) g := by
  let S := {z | Low (wt p) ((p : ℝ) ^ (s - 1)) (shift (p := p) z f)}
  obtain ⟨q, hq, hd, hz⟩ := OAI.NumberTheory.ABC.Zero.project (S := S) (s - 1) T₀
    (Nat.sub_lt (NeZero.pos s) zero_lt_one) hp ⟨hn, hf.deg, fun _ h => h⟩
  obtain ⟨g, hg, hgd, hv⟩ := homogeneous_avoid hq hd
    (by rw [Cardinal.mk_fintype, ZMod.card, Nat.cast_lt]; exact hp)
  refine ⟨g, hg, hgd, fun x hx => ?_⟩
  obtain ⟨c, hc⟩ := hv _ hx
  have hm : (fun i => W.teich c * x i) ∉ S := fun h => hc (by
    have eq : c • (W.base ∘ x) = fun i => (W.teich c * x i).slot 0 := by
      funext i; rw [← W.base_apply, map_mul]
      simp [W.base_apply]
    rw [eq]; exact hz _ h)
  obtain ⟨f', htarget, hne⟩ := hf.extract (x := x) (W.teich c) (by
    rw [one_div, inv_mul_cancel_left₀ (by positivity)]; exact hm)
  rintro _ ⟨k, rfl⟩
  rw [Nat.cast_mul, mul_comm (T₀ : ℝ), mul_assoc]
  exact ⟨f' ^ k, htarget.pow _, by rw [map_pow]; exact pow_ne_zero _ hne⟩

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
end
end

-- OpenAI math · OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount.WittPolynomial
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
open OAI.NumberTheory.ABC.Witt MvPolynomial

open OAI.NumberTheory.ABC.Zero Filter

lemma unit_ge {n : ℕ} (hn : 0 < n) (E m : ℕ) :
    10*E ≤ unitScale n E m := by
  unfold unitScale buffer
  exact ((Nat.le_add_right _ 2).trans (Nat.le_mul_of_pos_left _ hn)).trans
    (Nat.le_mul_of_pos_right _ (by positivity))

lemma margin {n E A s P : ℝ} (hn : 1 ≤ n) (he : 0 < E)
    (ha : 0 < A) (hp : 0 < P) (hw : 2*(E+s) ≤ A) :
    let T := n * (10*E + 2) * A
    Margin n s E (2*(1/T)) (T*P) (10*E*(A*P)) (A*P) := by
  intro T t ht
  have : 0 < n := zero_lt_one.trans_le hn
  have h : 3 ≤ n * (10*E + 2) / E :=
    (le_div_iff₀ he).mpr (le_trans (by linarith : 3*E ≤ 10*E + 2)
      (le_mul_of_one_le_left (by positivity) hn))
  calc
    _ = (t-1)*(10*E + 2)*A*P - (n * (10*E + 2) / E)*t*A*P + 2*(E+s)*P := by
      dsimp only [T]; field_simp
    _ ≤ (t-1)*(10*E + 2)*A*P - 3*t*A*P + A*P := by gcongr
    _ = _ := by ring

lemma start {α β : Type} [Fintype α] [DecidableEq α] [Nonempty α] [Fintype β]
    {E m p : ℕ} [Fact p.Prime] (he : 0 < E) (hp : E < p)
    (hm : m = number (Fintype.card α) (Fintype.card β) E)
    (M : β → (Matrix α α (W p (m+1) (ZMod p)))ˣ) :
    let T := unitScale (Fintype.card α) E m
    ∃ f, f ≠ 0 ∧ IsTarget E M (2*(1/T)) (T * (p:ℝ)^m) f := by
  have : 0 < p := he.trans hp
  have : 0 < buffer E m := by unfold buffer; positivity
  dsimp only
  refine initial (k:=10*E) (L:=dilation (Fintype.card α) E)
    (B:=buffer E m * p ^ m) M hp (by positivity) hm (by positivity) ?_ ?_ ?_ ?_
  · exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  · unfold unitScale
    push_cast
    exact (mul_assoc ..).ge
  · unfold dilation unitScale
    push_cast
    conv_rhs => rw [add_mul, one_mul]
    refine lt_of_eq_of_lt ?_ (lt_add_of_pos_right _ (by positivity))
    ring
  · unfold unitScale
    push_cast
    apply margin (by exact_mod_cast (Fintype.card_pos (α:=α))) (by positivity)
      (by positivity) (by positivity)
    unfold buffer
    push_cast
    exact le_add_of_nonneg_right (by positivity)

theorem wittPolynomialBound : WittPolynomialBound exceptionalDegree := by
  intro α β _ _ _ _
  let n := Fintype.card α
  let b := Fintype.card β
  have hn : 0 < n := Fintype.card_pos
  refine ⟨(primrec_exceptionalDegree (.const n) (.const b) .id).to_comp, fun E he => ?_⟩
  have he' : 0 < E := (Nat.mul_pos (by decide) hn).trans_le he
  let m := number n b E
  let T := unitScale n E m
  have hm : 10^6 ≤ m := slots_ge _ _ _
  have hu := unit_ge hn E m
  have hT : 0 < T := lt_of_lt_of_le (by positivity) hu
  refine ⟨m+1, T, 1/T, Nat.le_succ_of_le hm, hT, by positivity,
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hu), ?_⟩
  intro _
  filter_upwards [eventually_gt_atTop E, eventually_gt_atTop (exceptionalDegree n b E)] with p hp hp'
  intro _ M
  obtain ⟨f, hn, hf⟩ := start he' hp rfl M
  unfold exceptionalDegree at hp' ⊢
  exact IsTarget.project hT hp' hn hf

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
end
end
