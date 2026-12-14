import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part015Lattice
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part080Minkowski
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part099ProbesMain
import Conjectures.Goldbach.AlpogeResearchHeightExceptionCount.Part082LocalLosses
import Conjectures.Goldbach.AlpogeResearchHeightExceptionCount.Part084Factorization

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.Digits
section

/-!
# Number field digits

Round integral approximations to successively scaled values.
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.Encode

open NumberField Real OAI.NumberTheory.Transcendence.Arith.Gauge
open OAI.NumberTheory.ABC.Rational.Probes.Digits

variable {K : Type} [Field K] [NumberField K] {h : ℝ}

lemma integral_near (x : K) :
    ∃ q : 𝓞 K, ∀ v : InfinitePlace K, v ((q : K) - x) ≤ exp (fieldLoss K - 2) := by
  obtain ⟨s, hs, H⟩ := many_integral_near_inf (fun _ => x) le_rfl
  obtain ⟨q, hq⟩ := Finset.card_pos.mp (Nat.cast_pos.mp ((exp_pos _).trans hs))
  refine ⟨⟨q, (H q hq).1⟩, fun v => ((H q hq).2 v).trans ?_⟩
  rw [exp_le_exp, fieldLoss]
  have : 0 ≤ |log (discr K)| / Module.finrank ℚ K := by positivity
  linarith

private lemma base_cost (hh : 0 ≤ h) : 1 + (base h : ℝ) ≤ exp (h + 2) := by
  rw [exp_add]
  linear_combination base_le h + 2 * (one_le_exp hh) + exp h * (add_one_le_exp 2)

lemma base_bound (hh : 0 ≤ h) (v : InfinitePlace K) :
    v (base h : K) ≤ exp (h + fieldLoss K) := by
  rw [v.map_natCast]
  apply le_trans (le_add_of_nonneg_left zero_le_one)
  exact (base_cost hh).trans (exp_le_exp.mpr (by linarith [fieldLoss_ge K]))

/-- Length `n`, using base ⌈exp h⌉. Digits outside that range are
irrelevant (but still small). -/
lemma to_digits {n : ℕ} (hn : 0 < n) (hh : 0 ≤ h)
    (y : 𝓞 K) (hy : ∀ v : InfinitePlace K, v (y : K) ≤ exp (n * h)) :
    ∃ d : ℕ → 𝓞 K, (∑ i : Fin n, d i * (base h : 𝓞 K) ^ i.val) = y ∧
      ∀ i (v : InfinitePlace K), v (d i : K) ≤ exp (h + fieldLoss K) := by
  let t (i : ℕ) := (y : K) / (base h : K) ^ i
  have neg (v : InfinitePlace K) (x : K) : v (-x) = v x := v.1.map_neg x
  have hb : exp h ≤ (base h : ℝ) := Nat.le_ceil _
  have hb' := (exp_pos h).trans_le hb
  have round_scaled (i : ℕ) : ∃ q : 𝓞 K, (i = 0 → q = y) ∧ (i = n → q = 0) ∧
      ∀ v : InfinitePlace K, v ((q : K) - t i) ≤ exp (fieldLoss K - 2) := by
    rcases eq_or_ne i 0 with rfl | hi
    · exact ⟨y, fun _ => rfl, by omega, by simp [t, exp_nonneg]⟩
    by_cases hin : i = n
    · subst i
      refine ⟨0, by omega, fun _ => rfl, fun v => le_trans (b := 1) ?_
        (one_le_exp (by linarith [fieldLoss_ge K]))⟩
      simpa [t, neg, div_le_one (pow_pos hb' n)] using
        (hy v).trans (show exp (n * h) ≤ (base h : ℝ) ^ n by rw [exp_nat_mul]; gcongr)
    · obtain ⟨q, hq⟩ := integral_near (t i)
      exact ⟨q, by omega, by omega, hq⟩
  choose q q0 qn hq using round_scaled
  refine ⟨fun i => q i - base h * q (i + 1), ?_, fun i v => ?_⟩
  · rw [Fin.sum_univ_eq_sum_range (fun i => (q i - base h * q (i + 1)) * (base h : 𝓞 K) ^ i)]
    apply Eq.trans _ (Eq.trans (Finset.sum_range_sub' (fun i => q i * (base h : 𝓞 K) ^ i) n)
      (by simp [q0 0 rfl, qn n rfl]))
    exact Finset.sum_congr rfl (fun i _ => by ring)
  · push_cast
    apply le_trans (v.1.sub_le _ (t i) _)
    change v _ + v _ ≤ _
    have ht : t i = base h * t (i + 1) := by
      have : (base h : K) ≠ 0 := by exact_mod_cast hb'.ne'
      dsimp [t]
      rw [pow_succ, div_mul_eq_div_div, mul_div_cancel₀ _ this]
    apply le_trans (add_le_add (hq i v) le_rfl)
    rw [ht, ← mul_sub, map_mul, v.map_natCast, ← neg_sub (q (i + 1) : K), neg]
    apply le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hq (i + 1) v) hb'.le))
    rw [show h + fieldLoss K = (h + 2) + (fieldLoss K - 2) by ring, exp_add]
    linear_combination exp (fieldLoss K - 2) * base_cost hh

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.Encode

end
end
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.Padding
section

/-!
# Slack for padding
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan

def slack (E k : ℕ) (H : ℝ) : ℝ := H / k / E

variable {E k : ℕ} {H i j : ℝ}

lemma pad_nonneg (hH : 0 ≤ H) (hi : 0 ≤ i) : 0 ≤ pad E k H i := by
  unfold pad
  positivity

lemma slack_nonneg (hH : 0 ≤ H) : 0 ≤ slack E k H := by
  unfold slack
  positivity

lemma pad_step (hH : 0 ≤ H) (hij : i + 1 ≤ j) :
    pad E k H i + slack E k H ≤ pad E k H j := by
  have h := slack_nonneg (E := E) (k := k) hH
  unfold pad slack at *
  linear_combination H / k / E * hij

lemma le_slack {x : ℝ} (hE : 0 < E) (hk : 0 < k) (hx : E * k * x ≤ H) :
    x ≤ slack E k H := by
  rw [slack, le_div_iff₀ (by positivity), le_div_iff₀ (by positivity)]
  linear_combination hx

lemma pad_small (hH : 0 ≤ H) (hE : 3 ≤ E) :
    pad E k H 3 ≤ 2 * H / k := by
  rw [pad, mul_div_assoc 2]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have : (3 : ℝ) / E ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hE) (by positivity)
  linarith

lemma pad_max (hH : 0 ≤ H) (hE : 4 ≤ E) (hk : E ≤ k) :
    ((k : ℝ) + 1) * pad E k H 4 ≤ (1 + 6 / E) * H := by
  have hE' : (4 : ℝ) ≤ E := by exact_mod_cast hE
  have hk' : (E : ℝ) ≤ k := by exact_mod_cast hk
  have : (0 : ℝ) < k := by linarith
  unfold pad
  field_simp
  linear_combination H * hE' + 2 * H * hk'

lemma room (hH : 0 < H) (hE : 0 < E) {R : ℝ}
    (h : ((E : ℝ) + 1) * R ≤ k) :
    H / pad E k H 1 + R ≤ k := by
  unfold pad
  field_simp
  linear_combination h

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan

end
end
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.Construction
section

/-!
# Finding a plan

Common integer polynomials for digit recovery depending only on
lengths. `Factored.m` gives the budget to determine lengths. We
slightly pad the amount per digit to absorb rounding in the total
degree budget.
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.Encode

open Fintype (card)
open Real NumberField MvPolynomial
open OAI.NumberTheory.Transcendence.Arith Gauge
open OAI.NumberTheory.ABC.Rational.Probes.Digits

variable {α β γ τ K : Type} [Fintype τ] {E k : ℕ}

abbrev Axis (τ : Type) (k : ℕ) := Option (τ × Fin k)

/-- Allowed lengths (one per factor). -/
abbrev Lengths (k : ℕ) (r : τ → γ → ℕ) :=
  {len : τ → Fin (k + 1) // (∀ e, 0 < (len e).val) ∧ (∀ j, ∑ e, r e j * (len e).val ≤ k)}

variable {r : τ → γ → ℕ}

def make (idx : β → α → γ) (hr : ∀ e j, r e j ≤ E)
    (len : Lengths k r) : ProbePlan idx τ (Axis τ k) E k where
  mult := r
  mult_le := hr
  len e := (len.val e).val
  len_pos := len.prop.1
  budget := len.prop.2
  g e := poly none fun i : Fin (len.val e).val =>
    some (e, i.castLE (Nat.le_of_lt_succ (len.val e).isLt))
  deg _ := degree ..

variable [Fintype γ] [Field K] [NumberField K]
    {a : γ → K} {C H : ℝ}

private lemma choose_lengths (A : Factored E C a r) (hr : ∀ e j, r e j ≤ E)
    (huse : ∀ e, ∃ j, 0 < r e j) (hE : 0 < E) (hk : 0 < k)
    (hroom : (E + 1) * (card τ * E) ≤ k) (hH : 0 < H) (hHt : projectiveHeight a = H) :
    ∃ L : Lengths k r, ∀ e, A.m e ≤ (L.val e).val * pad E k H 1 := by
  have hpad : 0 < pad E k H 1 := by unfold pad; positivity
  let len (e) := ⌊A.m e / pad E k H 1⌋₊ + 1
  have budget (j) : ∑ e, r e j * len e ≤ k := by
    rw [← Nat.cast_le (α := ℝ), Nat.cast_sum]
    calc
      _ ≤ ∑ e, (r e j * A.m e / pad E k H 1 + E) := by
        refine Finset.sum_le_sum fun e _ => ?_
        rw [Nat.cast_mul, Nat.cast_add_one, mul_add, mul_one, mul_div_assoc]
        exact add_le_add (mul_le_mul_of_nonneg_left
          (Nat.floor_le (div_nonneg (A.nonneg e) hpad.le)) (by positivity))
          (Nat.cast_le.mpr (hr e j))
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_div, A.budget, hHt, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul]
        exact room hH hE (by exact_mod_cast hroom)
  have hlen (e) : len e < k + 1 := by
    obtain ⟨j, hj⟩ := huse e
    apply Nat.lt_succ_of_le
    refine (Nat.le_mul_of_pos_left _ hj).trans (le_trans ?_ (budget j))
    exact Finset.single_le_sum (f := fun e => r e j * len e) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ e)
  refine ⟨⟨fun e => ⟨len e, hlen e⟩, fun _ => Nat.succ_pos _, budget⟩, fun e => ?_⟩
  change _ ≤ (len e : ℝ) * _
  rw [← div_le_iff₀ hpad, Nat.cast_add_one]
  exact (Nat.lt_floor_add_one _).le

/-- Digit encoding from a suitable factorization. The plan
belongs to the finite range of `make idx hr`. -/
lemma digits (idx : β → α → γ) (A : Factored E C a r) (hr : ∀ e j, r e j ≤ E)
    (huse : ∀ e, ∃ j, 0 < r e j) (hE : 0 < E) (hk : 0 < k)
    (hroom : (E + 1) * (card τ * E) ≤ k) (hH : 0 < H) (hHt : projectiveHeight a = H)
    (hC : 1 ≤ C) (hslack : C * fieldLoss K ≤ slack E k H) :
    ∃ F ∈ Set.range (make (k := k) idx hr), ∃ z : Axis τ k → 𝓞 K,
      (∃ c : K, c ≠ 0 ∧ ∀ j, (F.val z j).val = c * a j) ∧ F.Matches a H z := by
  obtain ⟨L, hL⟩ := choose_lengths A hr huse hE hk hroom hH hHt
  let F := make idx hr L
  let y (e) : 𝓞 K := ⟨A.g e, A.integral e⟩
  have hlen (e) : A.m e + C * fieldLoss K ≤ F.len e * pad E k H 2 := by
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (pad_step hH.le (i := 1) (by norm_num)) (by positivity))
    rw [mul_add]
    exact add_le_add (hL e) (hslack.trans (le_mul_of_one_le_left (slack_nonneg hH.le)
      (Nat.one_le_cast.mpr (F.len_pos _))))
  have hy (e) (v : InfinitePlace K) : v (y e : K) ≤ exp (F.len e * pad E k H 2) := by
    obtain ⟨D, hD, h⟩ := A.factors (.inf v)
    refine (h e).trans (exp_le_exp.mpr ?_)
    rw [arch_eq (Place.isInf_inf _)]
    exact (sub_le_self _ (hD.nonneg e)).trans (hlen e)
  have hh : 0 ≤ pad E k H 2 := pad_nonneg hH.le (by norm_num)
  choose d hd hsmall using fun e => to_digits (F.len_pos e) hh (y e) (hy e)
  let z : Axis τ k → 𝓞 K := fun
    | none => base (pad E k H 2)
    | some (e, i) => d e i
  have hzy (e) : aeval z (F.g e) = y e := by
    simp [F, make, poly, z]
    exact hd e
  refine ⟨F, Set.mem_range_self _, z, ?_, ⟨?_, ?_⟩⟩
  · obtain ⟨c, hc, hc'⟩ := A.exact
    exact ⟨c, hc, fun j => by
      simp only [val, ProbePlan.a, map_prod, map_pow, hzy]
      exact hc' j⟩
  · have hbound : exp (pad E k H 2 + fieldLoss K) ≤ exp (pad E k H 3) := by
      rw [exp_le_exp]
      apply le_trans _ (pad_step hH.le (i := 2) (by norm_num))
      exact add_le_add le_rfl (le_trans (le_mul_of_one_le_left
        (by linarith [fieldLoss_ge K]) hC) hslack)
    rintro (_|⟨e, i⟩) v
    · simpa [z] using (base_bound hh v).trans hbound
    · exact (hsmall e i v).trans hbound
  · intro v
    obtain ⟨D, hD, h⟩ := A.factors v
    refine ⟨D, hD, fun e => ?_⟩
    rw [hzy]
    refine (h e).trans ?_
    gcongr
    exact Gauge.arch_mono v (hlen e)

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.Encode

end
end
end
