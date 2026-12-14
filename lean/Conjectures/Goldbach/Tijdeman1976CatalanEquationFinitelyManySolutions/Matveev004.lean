import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.GeomSum
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.PosLog
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Bitwise
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/- Adapted from Javier Cobos del Álamo and the lean-matveev-theorem contributors.
Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0
E. M. Matveev, An explicit lower bound for a homogeneous rational linear form
in the logarithms of algebraic numbers II (2000). Proof modules regrouped.
https://github.com/jcobosmeta/lean-matveev-theorem/tree/4ecdc9f1dc6bac40a7f61ca41f620b176704e550
-/

/- Matveev.Liouville -/
section
open NumberField Height Real

namespace Matveev

variable {K : Type*} [Field K] [NumberField K]

theorem log_norm_le_logHeight₁ (σ : K →+* ℂ) (x : K) : log ‖σ x‖ ≤ logHeight₁ x := by
  set w := InfinitePlace.mk σ
  have hw : w x = ‖σ x‖ := InfinitePlace.apply σ x
  calc log ‖σ x‖ ≤ log⁺ (w x) := by rw [← hw]; exact le_max_right _ _
    _ ≤ w.mult * log⁺ (w x) := le_mul_of_one_le_left posLog_nonneg InfinitePlace.one_le_mult
    _ ≤ ∑ v : InfinitePlace K, v.mult * log⁺ (v x) :=
        Finset.single_le_sum (f := fun v : InfinitePlace K ↦ (v.mult : ℝ) * log⁺ (v x))
          (fun v _ ↦ mul_nonneg (Nat.cast_nonneg _) posLog_nonneg) (Finset.mem_univ w)
    _ ≤ (∑ v : InfinitePlace K, v.mult * log⁺ (v x)) + ∑ᶠ v : FinitePlace K, log⁺ (v x) :=
        le_add_of_nonneg_right (finsum_nonneg fun _ ↦ posLog_nonneg)
    _ = logHeight₁ x := (NumberField.logHeight₁_eq x).symm

theorem neg_logHeight₁_le_log_norm (σ : K →+* ℂ) (x : K) :
    -logHeight₁ x ≤ log ‖σ x‖ := by
  have h := log_norm_le_logHeight₁ σ x⁻¹
  rw [map_inv₀, norm_inv, log_inv, logHeight₁_inv] at h
  linarith

theorem logHeight₁_prod_zpow_le {ι : Type*} (s : Finset ι) (α : ι → K) (b : ι → ℤ) :
    logHeight₁ (∏ i ∈ s, α i ^ b i) ≤ ∑ i ∈ s, (b i).natAbs * logHeight₁ (α i) := by
  refine (logHeight₁_prod_le s _).trans (le_of_eq ?_)
  exact Finset.sum_congr rfl fun i _ ↦ logHeight₁_zpow (α i) (b i)

theorem trivial_lower_bound (σ : K →+* ℂ) {ι : Type*} (s : Finset ι) (α : ι → K) (b : ι → ℤ) :
    -(Module.finrank ℚ K * log 2 + ∑ i ∈ s, (b i).natAbs * logHeight₁ (α i))
      ≤ log ‖σ (∏ i ∈ s, α i ^ b i) - 1‖ := by
  set P := ∏ i ∈ s, α i ^ b i
  have hL := neg_logHeight₁_le_log_norm σ (P - 1)
  rw [map_sub, map_one] at hL
  have hadd : logHeight₁ (P - 1) ≤ totalWeight K * log 2 + logHeight₁ P := by
    have := logHeight₁_add_le P (-1)
    rwa [logHeight₁_neg, logHeight₁_one, add_zero, ← sub_eq_add_neg] at this
  rw [NumberField.totalWeight_eq_finrank] at hadd
  have hP := logHeight₁_prod_zpow_le s α b
  linarith

end Matveev
end

/- Matveev.MatveevConstants -/
section
open Real

namespace Matveev

noncomputable def chi {K : Type*} [Field K] (σ : K →+* ℂ) : ℕ := by
  classical exact if ∀ x, (σ x).im = 0 then 1 else 2

noncomputable def C1 (m χ : ℕ) : ℝ :=
  (1 / (χ : ℝ)) * (exp 1 * m / 2) ^ χ * 30 ^ (m + 3) * (m : ℝ) ^ (3.5 : ℝ)

noncomputable def Cn (m χ : ℕ) : ℝ :=
  16 / ((m.factorial : ℝ) * χ) * exp 1 ^ m * (2 * m + 1 + 2 * χ) * (m + 2) *
    (4 * ((m : ℝ) + 1)) ^ (m + 1) * (exp 1 * m / 2) ^ χ

noncomputable def C0 (m : ℕ) (D : ℝ) : ℝ :=
  log (exp (4.4 * m + 7) * (m : ℝ) ^ (5.5 : ℝ) * D ^ 2 * log (exp 1 * D))

noncomputable def W0 (B D : ℝ) : ℝ := log (1.5 * exp 1 * B * D * log (exp 1 * D))

noncomputable def Crel (n r : ℕ) (D : ℝ) : ℝ :=
  4 * √(n : ℝ) * √(((n : ℝ) * (D ^ 3 * log (exp 1 * D) ^ 2)) ^ r)

noncomputable def xi0 (ν χ : ℕ) : ℝ :=
  if ν = 0 then 1 else if ν = 1 then 1.5 else 3.1 ^ ν * (ν : ℝ) ^ χ / χ

lemma chi_eq_one_or_two {K : Type*} [Field K] (σ : K →+* ℂ) : chi σ = 1 ∨ chi σ = 2 := by
  unfold chi
  split_ifs <;> simp

lemma chi_eq_one {K : Type*} [Field K] {σ : K →+* ℂ} (h : ∀ x, (σ x).im = 0) : chi σ = 1 := by
  unfold chi
  simp [h]

lemma C1_nonneg (m χ : ℕ) : 0 ≤ C1 m χ := by unfold C1; positivity

lemma Cn_nonneg (m χ : ℕ) : 0 ≤ Cn m χ := by unfold Cn; positivity

end Matveev
end

/- Matveev.OrderOfVanishing -/
section
namespace Matveev

theorem natCast_le_analyticOrderAt_iff_iteratedDeriv {f : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (n : ℕ) :
    (n : ℕ∞) ≤ analyticOrderAt f z ↔ ∀ k < n, iteratedDeriv k f z = 0 :=
  natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hf

theorem natCast_le_analyticOrderAt_of_iteratedDeriv {f : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) {n : ℕ} (h : ∀ k < n, iteratedDeriv k f z = 0) :
    (n : ℕ∞) ≤ analyticOrderAt f z :=
  (natCast_le_analyticOrderAt_iff_iteratedDeriv hf n).mpr h

theorem natCast_le_analyticOrderAt_iff_iteratedDeriv' {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (z : ℂ) (n : ℕ) :
    (n : ℕ∞) ≤ analyticOrderAt f z ↔ ∀ k < n, iteratedDeriv k f z = 0 :=
  natCast_le_analyticOrderAt_iff_iteratedDeriv (hf.analyticAt z) n

theorem natCast_le_analyticOrderAt_of_iteratedDeriv' {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) {z : ℂ} {n : ℕ} (h : ∀ k < n, iteratedDeriv k f z = 0) :
    (n : ℕ∞) ≤ analyticOrderAt f z :=
  (natCast_le_analyticOrderAt_iff_iteratedDeriv' hf z n).mpr h

theorem natCast_le_analyticOrderAt_on {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {s : Set ℂ} {m : ℂ → ℕ} (h : ∀ z ∈ s, ∀ k < m z, iteratedDeriv k f z = 0) :
    ∀ z ∈ s, (m z : ℕ∞) ≤ analyticOrderAt f z := fun z hz ↦
  natCast_le_analyticOrderAt_of_iteratedDeriv' hf (h z hz)

end Matveev
end

/- Matveev.PackedCheck -/
section
open Finset

namespace Matveev

namespace PackedCheck

def pack (B M : ℕ) (f : ℕ → ℕ) : ℕ := ∑ n ∈ range M, f n * B ^ n

lemma pack_lt {B M : ℕ} (_hB : 0 < B) {f : ℕ → ℕ} (hf : ∀ n < M, f n < B) : pack B M f < B ^ M := by
  induction M with
  | zero => simp [pack]
  | succ M ih =>
    have h1 := ih fun n hn ↦ hf n (by omega)
    have h2 := hf M (by omega)
    unfold pack at h1 ⊢
    rw [sum_range_succ, pow_succ]
    calc _ < B ^ M + f M * B ^ M := by omega
      _ = (f M + 1) * B ^ M := by ring
      _ ≤ B * B ^ M := Nat.mul_le_mul_right _ h2
      _ = B ^ M * B := mul_comm _ _

lemma pack_div_mod {B M : ℕ} (hB : 0 < B) {f : ℕ → ℕ} (hf : ∀ n < M, f n < B) {n : ℕ} (hn : n < M) :
    pack B M f / B ^ n % B = f n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hn
  have hlow : pack B n f < B ^ n := pack_lt hB fun i hi ↦ hf i (by omega)
  have hsplit : pack B (n + k + 1) f =
      pack B n f + B ^ n * (f n + B * ∑ i ∈ range k, f (n + 1 + i) * B ^ i) := by
    unfold pack
    rw [show n + k + 1 = n + (k + 1) by ring, sum_range_add, sum_range_succ', mul_add, mul_sum,
      mul_sum]
    simp only [add_zero]
    rw [add_comm (∑ i ∈ range k, _), mul_comm (f n)]
    congr 2
    refine sum_congr rfl fun i _ ↦ ?_
    rw [show n + (i + 1) = n + 1 + i by ring]
    ring
  rw [hsplit, Nat.add_mul_div_left _ _ (pow_pos hB n), Nat.div_eq_of_lt hlow, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf n hn)]

lemma le_of_land_eq {w M : ℕ} {f : ℕ → ℕ} (hf : ∀ n < M, f n < 2 ^ (w + 1))
    (h : pack (2 ^ (w + 1)) M f &&& pack (2 ^ (w + 1)) M (fun _ ↦ 2 ^ w) =
      pack (2 ^ (w + 1)) M fun _ ↦ 2 ^ w) {n : ℕ} (hn : n < M) : 2 ^ w ≤ f n := by
  have key : ∀ g : ℕ → ℕ, (∀ n < M, g n < 2 ^ (w + 1)) →
      (pack (2 ^ (w + 1)) M g).testBit ((w + 1) * n + w) = (g n).testBit w := by
    intro g hg
    have h1 := pack_div_mod (pow_pos two_pos (w + 1)) hg hn
    rw [← pow_mul] at h1
    rw [← h1, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
    simp [add_comm]
  have hH : (2 : ℕ) ^ w < 2 ^ (w + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have e := congrArg (fun x ↦ x.testBit ((w + 1) * n + w)) h
  simp only [Nat.testBit_land] at e
  rw [key f hf, key _ fun _ _ ↦ hH, Nat.testBit_two_pow_self, Bool.and_true] at e
  exact Nat.ge_two_pow_of_testBit e

lemma floor_geom (B : ℤ) {d : ℕ} (hd : 0 < d) (q : ℕ) :
    (B - 1) * ∑ n ∈ range (d * q), (((n / d : ℕ) : ℤ) + 1) * B ^ n =
      q * B ^ (d * q) - ∑ j ∈ range q, B ^ (d * j) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hblock : ∑ i ∈ range d, (((d * q + i) / d : ℕ) + 1 : ℤ) * B ^ (d * q + i) =
        (q + 1) * B ^ (d * q) * ∑ i ∈ range d, B ^ i := by
      rw [mul_sum]
      refine sum_congr rfl fun i hi ↦ ?_
      rw [Nat.mul_add_div hd, Nat.div_eq_of_lt (mem_range.mp hi), add_zero, pow_add]
      ring
    rw [Nat.mul_succ, sum_range_add, mul_add, ih, sum_range_succ, hblock]
    have hg : (B - 1) * ∑ i ∈ range d, B ^ i = B ^ d - 1 := by
      rw [mul_comm]; exact geom_sum_mul B d
    have : (B - 1) * ((q + 1) * B ^ (d * q) * ∑ i ∈ range d, B ^ i) =
        (q + 1) * B ^ (d * q) * (B ^ d - 1) := by rw [← hg]; ring
    rw [this, pow_add]
    push_cast
    ring

def E (l : List (ℕ × ℤ)) (n : ℕ) : ℤ := (l.map fun t ↦ t.2 * ((n / t.1 : ℕ) : ℤ)).sum

lemma abs_E_le {l : List (ℕ × ℤ)} {M : ℕ} (hM : 0 < M) (hl : ∀ t ∈ l, 0 < t.1 ∧ t.1 ∣ M)
    (hbal : (l.map fun t ↦ t.2 * ((M / t.1 : ℕ) : ℤ)).sum = 0) (n : ℕ) :
    |E l n| ≤ (l.map fun t ↦ |t.2|).sum := by
  have key : ∀ l : List (ℕ × ℤ), (∀ t ∈ l, 0 < t.1 ∧ t.1 ∣ M) →
      |E l n * M - n * (l.map fun t ↦ t.2 * ((M / t.1 : ℕ) : ℤ)).sum| ≤
        (l.map fun t ↦ |t.2|).sum * M := by
    intro l
    induction l with
    | nil => simp [E]
    | cons t l ih =>
      intro hl
      have h1 := ih fun s hs ↦ hl s (List.mem_cons_of_mem _ hs)
      obtain ⟨hd, q, hq⟩ := hl t List.mem_cons_self
      have hMd : M / t.1 = q := by rw [hq]; exact Nat.mul_div_cancel_left q hd
      simp only [E, List.map_cons, List.sum_cons] at h1 ⊢
      have hdm : ((n : ℕ) : ℤ) = t.1 * ((n / t.1 : ℕ) : ℤ) + ((n % t.1 : ℕ) : ℤ) := by
        exact_mod_cast (Nat.div_add_mod n t.1).symm
      have hr0 : (0 : ℤ) ≤ ((n % t.1 : ℕ) : ℤ) := Int.natCast_nonneg _
      have hrd : ((n % t.1 : ℕ) : ℤ) ≤ t.1 := by exact_mod_cast (Nat.mod_lt n hd).le
      have hMq : (M : ℤ) = t.1 * q := by exact_mod_cast hq
      have h2 : |t.2 * ((n / t.1 : ℕ) : ℤ) * M - n * (t.2 * ((M / t.1 : ℕ) : ℤ))| ≤ |t.2| * M := by
        have e : t.2 * ((n / t.1 : ℕ) : ℤ) * M - n * (t.2 * ((M / t.1 : ℕ) : ℤ)) =
            t.2 * -(((n % t.1 : ℕ) : ℤ) * q) := by
          rw [hMd, hMq]
          linear_combination (-(t.2 * (q : ℤ))) * hdm
        rw [e, abs_mul, abs_neg, abs_of_nonneg (mul_nonneg hr0 (Int.natCast_nonneg q)), hMq]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hrd (Int.natCast_nonneg q)) (abs_nonneg _)
      have h3 := abs_add_le
        (t.2 * ((n / t.1 : ℕ) : ℤ) * M - n * (t.2 * ((M / t.1 : ℕ) : ℤ)))
        ((l.map fun t ↦ t.2 * ((n / t.1 : ℕ) : ℤ)).sum * M -
          n * (l.map fun t ↦ t.2 * ((M / t.1 : ℕ) : ℤ)).sum)
      refine (le_of_eq (congrArg abs ?_)).trans (h3.trans ((add_le_add h2 h1).trans (le_of_eq ?_)))
      · ring
      · ring
  have h := key l hl
  rw [hbal, mul_zero, sub_zero, abs_mul, Nat.abs_cast] at h
  exact le_of_mul_le_mul_right h (by exact_mod_cast hM)

lemma E_geom (B : ℤ) {M : ℕ} {l : List (ℕ × ℤ)} (hl : ∀ t ∈ l, 0 < t.1 ∧ t.1 ∣ M) :
    (B - 1) * ∑ n ∈ range M, (E l n + (l.map Prod.snd).sum) * B ^ n =
      B ^ M * (l.map fun t ↦ t.2 * ((M / t.1 : ℕ) : ℤ)).sum -
        (l.map fun t ↦ t.2 * ∑ j ∈ range (M / t.1), B ^ (t.1 * j)).sum := by
  induction l with
  | nil => simp [E]
  | cons t l ih =>
    have h1 := ih fun s hs ↦ hl s (List.mem_cons_of_mem _ hs)
    obtain ⟨hd, q, hq⟩ := hl t List.mem_cons_self
    have hMd : M / t.1 = q := by rw [hq]; exact Nat.mul_div_cancel_left q hd
    have h2 := floor_geom B hd q
    rw [← hq] at h2
    have hs : ∑ n ∈ range M, (E (t :: l) n + ((t :: l).map Prod.snd).sum) * B ^ n =
        t.2 * ∑ n ∈ range M, (((n / t.1 : ℕ) : ℤ) + 1) * B ^ n +
          ∑ n ∈ range M, (E l n + (l.map Prod.snd).sum) * B ^ n := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun n _ ↦ ?_
      simp only [E, List.map_cons, List.sum_cons]
      ring
    rw [hs, mul_add, h1, mul_left_comm, h2]
    simp only [List.map_cons, List.sum_cons, hMd]
    ring

theorem packed_sound {w M : ℕ} (hM : 0 < M) {l : List (ℕ × ℤ)}
    (hl : ∀ t ∈ l, 0 < t.1 ∧ t.1 ∣ M)
    (hbal : (l.map fun t ↦ t.2 * ((M / t.1 : ℕ) : ℤ)).sum = 0) {c : ℕ} (b : ℕ → ℕ)
    (hb : ∀ n, b n ≤ c) (hsize : (l.map fun t ↦ |t.2|).sum + c < 2 ^ w) {X : ℕ}
    (hX : ((2 : ℤ) ^ (w + 1) - 1) * (X + pack (2 ^ (w + 1)) M b) =
      ((2 : ℤ) ^ (w + 1) - 1) * (pack (2 ^ (w + 1)) M fun _ ↦ 2 ^ w) -
        (l.map Prod.snd).sum * (((2 : ℤ) ^ (w + 1)) ^ M - 1) -
        (l.map fun t ↦ t.2 * ∑ j ∈ range (M / t.1), ((2 : ℤ) ^ (w + 1)) ^ (t.1 * j)).sum)
    (hland : X &&& pack (2 ^ (w + 1)) M (fun _ ↦ 2 ^ w) = pack (2 ^ (w + 1)) M fun _ ↦ 2 ^ w)
    {n : ℕ} (hn : n < M) : (b n : ℤ) ≤ E l n := by
  set B : ℤ := (2 : ℤ) ^ (w + 1) with hB
  have hE := fun n ↦ abs_E_le hM hl hbal n
  
  have hpos : ∀ n, 0 ≤ E l n + 2 ^ w - b n := fun n ↦ by
    have h1 := (abs_le.mp (hE n)).1
    have h2 : (b n : ℤ) ≤ c := by exact_mod_cast hb n
    linarith
  set f : ℕ → ℕ := fun n ↦ (E l n + 2 ^ w - b n).toNat with hf
  have hfZ : ∀ n, (f n : ℤ) = E l n + 2 ^ w - b n := fun n ↦ Int.toNat_of_nonneg (hpos n)
  have hflt : ∀ n < M, f n < 2 ^ (w + 1) := fun n _ ↦ by
    have h1 := (abs_le.mp (hE n)).2
    have h2 : (0 : ℤ) ≤ b n := Int.natCast_nonneg _
    have h3 : (0 : ℤ) ≤ c := Int.natCast_nonneg _
    have h4 : (f n : ℤ) < 2 ^ (w + 1) := by rw [hfZ, pow_succ]; linarith
    exact_mod_cast h4
  have hB1 : B - 1 ≠ 0 := by
    have : (2 : ℤ) ^ 1 ≤ B := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hgeom : (B - 1) * ∑ n ∈ range M, B ^ n = B ^ M - 1 := by
    rw [mul_comm]; exact geom_sum_mul B M
  have hcast : ∀ g : ℕ → ℕ, ((pack (2 ^ (w + 1)) M g : ℕ) : ℤ) =
      ∑ n ∈ range M, (g n : ℤ) * B ^ n := fun g ↦ by simp [pack, hB]
  have hXf : X = pack (2 ^ (w + 1)) M f := by
    have hg := E_geom B hl
    rw [hbal, mul_zero, zero_sub] at hg
    have h1 : (X : ℤ) + (pack (2 ^ (w + 1)) M b : ℕ) =
        ((pack (2 ^ (w + 1)) M f : ℕ) : ℤ) + (pack (2 ^ (w + 1)) M b : ℕ) := by
      apply mul_left_cancel₀ hB1
      rw [hX, hcast f, hcast b, hcast, ← sum_add_distrib]
      have e : ∑ n ∈ range M, ((f n : ℤ) * B ^ n + (b n : ℤ) * B ^ n) =
          ∑ n ∈ range M, (E l n + (l.map Prod.snd).sum) * B ^ n +
            (∑ n ∈ range M, ((2 ^ w : ℕ) : ℤ) * B ^ n -
              (l.map Prod.snd).sum * ∑ n ∈ range M, B ^ n) := by
        rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
        refine sum_congr rfl fun n _ ↦ ?_
        rw [hfZ]; push_cast; ring
      rw [e, mul_add, hg]
      linear_combination (l.map Prod.snd).sum * hgeom
    exact_mod_cast add_right_cancel h1
  rw [hXf] at hland
  have h := le_of_land_eq hflt hland hn
  have h' : (2 : ℤ) ^ w ≤ f n := by exact_mod_cast h
  rw [hfZ] at h'
  linarith

end PackedCheck

end Matveev
end
