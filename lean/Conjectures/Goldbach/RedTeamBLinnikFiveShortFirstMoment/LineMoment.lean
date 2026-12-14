import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.LineEnergy
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.APDiag

/-!
Comparison of a prime average with the translated Selberg majorants.
The diagonal loses a single logarithm and has multiplicity equal to the
number of retained exponents. We keep that multiplicity in the estimate.
-/
noncomputable section
open Finset Filter GBLin GBLin.Fiber GBLin.ShiftSel
open scoped BigOperators Classical ContDiff
namespace Five.Line

variable {M T l R : ℕ} [NeZero T] {I : Finset ℕ}
  {r : ℕ → ℕ} {v : ℕ → ZMod T} {u : ℝ → ℝ}

def row (u : ℝ → ℝ) (M T R : ℕ) [NeZero T] (r : ℕ → ℕ)
    (v : ℕ → ZMod T) (i : ℕ) (t : ZMod T) : ℝ :=
  normW M * F u R ((r i:ℤ) + M*(t + v i).val)

theorem majorizes (h : Family M T l I r v)
    (hR : R ≤ cutoffR (M*T)) (hG : 0.28566 * Real.log ((M*T:ℕ):ℝ) ≤ G u R 2)
    (hG' : G u R 2 ≤ G u R 1) (hG1 : 1 ≤ G u R 2) (t : ZMod T) :
    0 ≤ buffer M T I r v t ∧
    buffer M T I r v t ≤ 3.501 * (𝔼 i ∈ I, row u M T R r v i t) := by
  have hW : 0 ≤ normW M := by unfold normW; positivity
  constructor
  · refine expect_nonneg fun i _ => ?_
    unfold primeSite primeAt
    split_ifs
    · exact mul_nonneg hW (pw_nonneg _)
    · exact le_rfl
  rw [mul_expect]
  refine expect_le_expect fun i hi => ?_
  let x := r i + M*(t+v i).val
  have hx : x ≤ M*T := by
    have ht := Nat.mul_le_mul_left M (show (t+v i).val+1 ≤ T from (t+v i).val_lt)
    rw [Nat.mul_succ] at ht
    have hri := h.rlt i hi
    unfold x
    omega
  have hcast : (x:ℤ) = (r i:ℤ) + M*(t+v i).val := by unfold x; push_cast; rfl
  unfold primeSite primeAt row
  rw [← hcast, mul_left_comm]
  have hn := mul_nonneg hW (mul_nonneg (by norm_num : (0:ℝ) ≤ 3.501) (F_nonneg u R x))
  split_ifs with hp
  · refine mul_le_mul_of_nonneg_left ?_ hW
    change pw x ≤ _
    rw [pw]
    split_ifs with hprime
    · exact prime_pointwise u hG hG' hG1 hprime (hR.trans_lt hp) hx
    · exact mul_nonneg (by norm_num) (F_nonneg u R x)
  · exact hn

theorem avg_row_lower (h : Family M T l I r v) {b : ℝ}
    (hm : ∀ s : ℕ, 0 < s → s < M → s.Coprime M →
      b ≤ 𝔼 t : ZMod T, normW M * F u R ((s:ℤ)+M*t.val)) :
    b ≤ 𝔼 t : ZMod T, 𝔼 i ∈ I, row u M T R r v i t := by
  rw [expect_comm, ← expect_const h.nonempty b]
  refine expect_le_expect fun i hi => ?_
  rw [Fintype.expect_equiv (Equiv.addRight (v i)) (row u M T R r v i) (fun t : ZMod T =>
    normW M * F u R ((r i:ℤ) + M*t.val)) (fun _ => rfl)]
  exact hm _ (h.rpos i hi) (h.rlt i hi) (h.unit i hi)

theorem row_sq (h : Family M T l I r v) (hM : 0 < M) {C : ℝ}
    (hd : ∀ s : ℕ, s.Coprime M →
      (∑ n ∈ Icc 1 (M*T), if (n : ZMod M) = (s : ZMod M) then (F u R (n:ℤ))^2 else 0)
        ≤ C * ((M*T:ℕ):ℝ) * Real.log ((M*T:ℕ):ℝ) / (M.totient:ℝ))
    (i : ℕ) (hi : i ∈ I) :
    (𝔼 t : ZMod T, row u M T R r v i t ^ 2) ≤
      C * normW M * Real.log ((M*T:ℕ):ℝ) := by
  have ht := NeZero.pos T
  have hphi := Nat.totient_pos.mpr hM
  have hb := (line_diagonal M T (r i) (h.rpos _ hi) (h.rlt _ hi) (F u R) (v i)).trans
    (hd (r i) (h.unit i hi))
  simp only [Fintype.expect_eq_sum_div_card, ZMod.card, row, mul_pow, ← mul_sum]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb (sq_nonneg (normW M)))
    (Nat.cast_nonneg T)).trans_eq ?_
  unfold normW
  rw [Nat.cast_mul]
  field_simp


theorem mean_sq {ε : ℝ} (hI : I.Nonempty)
    (f : ℕ → ZMod T → ℝ) (loss : ℕ → ℕ → ℝ)
    (hd : ∀ i ∈ I, (𝔼 t, f i t ^ 2) ≤ ε * I.card)
    (ho : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      (𝔼 t, f i t * f j t) ≤ 1 + ε + loss i j)
    (hl : (∑ i ∈ I, ∑ j ∈ I, if i = j then 0 else loss i j) ≤ ε * (I.card:ℝ)^2)
    (he : 0 ≤ ε) :
    (𝔼 t, (𝔼 i ∈ I, f i t)^2) ≤ 1 + 3*ε := by
  have hc : (0:ℝ) < I.card := by exact_mod_cast card_pos.mpr hI
  have hsq : (𝔼 t, (𝔼 i ∈ I, f i t)^2) =
        𝔼 i ∈ I, 𝔼 j ∈ I, 𝔼 t, f i t * f j t := by
    simp only [sq, expect_mul]
    simp only [mul_expect]
    rw [expect_comm]
    refine expect_congr rfl fun i _ => ?_
    rw [expect_comm]
  rw [hsq]
  let b (i j : ℕ) := (1 + ε) + (if i = j then ε * (I.card:ℝ) else 0)
    + (if i = j then 0 else loss i j)
  have hle : (𝔼 i ∈ I, 𝔼 j ∈ I, 𝔼 t, f i t * f j t) ≤ 𝔼 i ∈ I, 𝔼 j ∈ I, b i j := by
    refine expect_le_expect fun i hi => expect_le_expect fun j hj => ?_
    by_cases hij : i = j
    · subst j
      simp only [b, ↓reduceIte, add_zero, ← sq]
      exact (hd i hi).trans (le_add_of_nonneg_left (by positivity))
    · simpa only [b, hij, ↓reduceIte, add_zero] using ho i hi j hj hij
  apply hle.trans
  have heq (i : ℕ) (hi : i ∈ I) : (𝔼 j ∈ I, if i = j then ε*(I.card:ℝ) else 0) = ε := by
    rw [expect_eq_sum_div_card, sum_ite_eq, ite_eq_left hi]
    field_simp
  simp only [b, expect_add_distrib, expect_const hI]
  have hd' : (𝔼 i ∈ I, 𝔼 j ∈ I, if i = j then ε*(I.card:ℝ) else 0) = ε :=
    (expect_congr rfl heq).trans (expect_const hI ε)
  rw [hd']
  have hx : (𝔼 i ∈ I, 𝔼 j ∈ I, if i = j then (0:ℝ) else loss i j) ≤ ε := by
    simp only [expect_eq_sum_div_card, ← sum_div]
    rw [div_le_iff₀ hc, div_le_iff₀ hc]
    linarith
  linarith

end Five.Line
