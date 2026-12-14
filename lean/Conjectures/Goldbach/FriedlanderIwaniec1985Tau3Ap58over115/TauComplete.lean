import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.TauHarmonic
import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.TauBoxFourier

/-!
The second moment of the third dual sum after merging the first two
coordinates. See D. R. Heath-Brown, *The divisor function d₃(n) in
arithmetic progressions*, Acta Arith. 47 (1986), §4, pp. 42–43.
Completion is exact for every interval length, including lengths
exceeding the modulus. All sums retain the unit conditions.
-/

noncomputable section

open Finset
open scoped ComplexConjugate
namespace Dwork.Tau.Dual

variable {M q : ℕ} [NeZero M] {B W : ℝ}

private lemma complete_units (I : Finset ℕ) (f : ZMod M → ℂ)
    (hf : ∀ x, ¬ IsUnit x → f x = 0) :
    (∑ h ∈ I, f h) = (M : ℂ)⁻¹ * ∑ k : ZMod M, coef I k *
      ∑ j : (ZMod M)ˣ, phase (k * (j : ZMod M)) * f j := by
  rw [← sum_unit_masses I f hf]
  simp only [inversion, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => ?_
  rw [mul_comm (j : ZMod M)]
  ring

open scoped Classical in
def kernel (t x : ZMod M) : ℂ := if IsUnit x then K3 (t * x) else 0

lemma kernel_unit (t : ZMod M) {x : ZMod M} (hx : IsUnit x) :
    kernel t x = K3 (t * x) := by simp [kernel,hx]

def corr (H : ℕ) (t s : ZMod M) : ℂ :=
  ∑ h ∈ Icc 1 H, kernel t h * conj (kernel s h)

lemma corr_norm_comm (H : ℕ) (t s : ZMod M) : ‖corr H t s‖ = ‖corr H s t‖ := by
  rw [← Complex.norm_conj (corr H t s)]
  apply congrArg (fun x : ℂ => ‖x‖)
  simp only [corr, map_sum, map_mul, starRingEnd_self_apply, mul_comm]

lemma corr_eq (H : ℕ) (t s : ZMod M) :
    corr H t s = (M : ℂ)⁻¹ * ∑ k : ZMod M, coef (Ioc 0 H) k * S k t s := by
  have hI : Icc 1 H = Ioc 0 H := Icc_succ_left_eq_Ioc 0 H
  rw [corr, hI, complete_units _ (fun x => kernel t x * conj (kernel s x))
    (fun x hx => by simp [kernel,hx])]
  apply congrArg (fun x : ℂ => (M : ℂ)⁻¹ * x)
  refine sum_congr rfl fun k _ => ?_
  apply congrArg (fun x : ℂ => coef (Ioc 0 H) k * x)
  refine sum_congr rfl fun j _ => ?_
  rw [kernel_unit _ j.isUnit, kernel_unit _ j.isUnit, mul_assoc]

lemma corr_self (hb : Budget q B) (hm : 2 ≤ M) (hmq : M ≤ q)
    (H : ℕ) {t : ZMod M} (ht : IsUnit t) :
    ‖corr H t t‖ ≤ (H : ℝ) * (B * M) ^ 2 := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _h ∈ Icc 1 H, (B * M) ^ 2 := by
      refine sum_le_sum fun h _ => ?_
      rw [norm_mul, Complex.norm_conj, ← sq]
      by_cases hunit : IsUnit (h : ZMod M)
      · rw [kernel_unit _ hunit]
        exact pow_le_pow_left₀ (norm_nonneg _) ((hb.cubic M hm hmq).point _ (ht.mul hunit)) _
      · simpa [kernel,hunit] using sq_nonneg (B * M)
    _ = _ := by rw [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]

lemma corr_bound (hb : Budget q B) (hm : 2 ≤ M) (hmq : M ≤ q)
    (H : ℕ) {t s : ZMod M} (ht : IsUnit t) (hs : IsUnit s) :
    ‖corr H t s‖ ≤ B ^ 2 * (H * (M : ℝ) + (M : ℝ) ^ (5 / 2 : ℝ)) *
      ((t - s).val.gcd M : ℝ) := by
  let d := ((t - s).val.gcd M : ℝ)
  let A (k : ZMod M) := coef (Ioc 0 H) k * S k t s
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hB := hb.nonneg
  have hM : (0 : ℝ) < M := by exact_mod_cast NeZero.pos M
  have h0 : ‖A 0‖ ≤ (H : ℝ) * (B * (M : ℝ) ^ 2 * d) := by
    dsimp only [A]
    rw [norm_mul, coef_zero, Complex.norm_natCast, Nat.card_Ioc, Nat.sub_zero]
    exact mul_le_mul_of_nonneg_left ((hb.cubic M hm hmq).zero t s ht hs) (by positivity)
  have h1 : ‖∑ k ∈ (univ : Finset (ZMod M)).erase 0, A k‖ ≤
      B * M * (B * (M : ℝ) ^ (5 / 2 : ℝ) * d) := by
    refine (norm_sum_le _ _).trans <| le_trans ?_
      (mul_le_mul_of_nonneg_right (hb.comp M hm hmq H) (by positivity))
    rw [sum_mul]
    refine sum_le_sum fun k hk => ?_
    dsimp only [A]
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_left ((hb.cubic M hm hmq).nonzero k t s
      (mem_erase.mp hk).1 ht hs) (norm_nonneg _)).trans ?_
    dsimp only [d]
    exact le_of_eq (by ring)
  rw [corr_eq, norm_mul, norm_inv, Complex.norm_natCast]
  change (M : ℝ)⁻¹ * ‖∑ k : ZMod M, A k‖ ≤ _
  rw [← add_sum_erase _ _ (mem_univ (0 : ZMod M))]
  refine (mul_le_mul_of_nonneg_left
    ((norm_add_le _ _).trans <| add_le_add h0 h1) (by positivity : 0 ≤ (M : ℝ)⁻¹)).trans ?_
  calc
    _ = (B * H * M + B ^ 2 * (M : ℝ) ^ (5 / 2 : ℝ)) * d := by field_simp
    _ ≤ (B ^ 2 * H * M + B ^ 2 * (M : ℝ) ^ (5 / 2 : ℝ)) * d := by
      have hb2 : B ≤ B ^ 2 := by simpa using hb.pow_mono (by decide : 1 ≤ 2)
      gcongr
    _ = _ := by dsimp only [d]; ring

lemma gcd_freq {z : ZMod M} (hz : IsUnit z) {i j : ℕ} (hij : i ≤ j) :
    (z * j - z * i).val.gcd M = (j - i).gcd M := by
  have hz' : z.val.Coprime M := (ZMod.isUnit_iff_coprime _ _).mp (by simpa)
  rw [← mul_sub, ← Nat.cast_sub hij, ZMod.val_mul, ← Nat.gcd_rec, Nat.gcd_comm M,
      hz'.gcd_mul_left_cancel, ZMod.val_natCast, ← Nat.gcd_rec, Nat.gcd_comm]

/-- The third dual sum, with the unit mask put inside the kernel. -/
def row (q : ℕ) (z : ZMod M) (f : ℕ → ℂ) (h : ℕ) : ℂ :=
  ∑ t ∈ Icc 1 q, f t * kernel (z * (t : ZMod M)) h

private def gram (H : ℕ) (z : ZMod M) (f : ℕ → ℂ) (i j : ℕ) : ℝ :=
  ‖f i‖ * ‖f j‖ * ‖corr H (z * (i : ZMod M)) (z * (j : ZMod M))‖

private lemma row_gram (H q : ℕ) (z : ZMod M) (f : ℕ → ℂ) :
    (∑ h ∈ Icc 1 H, ‖row q z f h‖ ^ 2) ≤
      ∑ i ∈ Icc 1 q, ∑ j ∈ Icc 1 q, gram H z f i j := by
  have hid :
      ((∑ h ∈ Icc 1 H, ‖row q z f h‖ ^ 2 : ℝ) : ℂ) =
      ∑ i ∈ Icc 1 q, ∑ j ∈ Icc 1 q, f i * conj (f j) * corr H (z * (i : ZMod M)) (z * (j : ZMod M)) := by
    simp only [Complex.ofReal_sum, Complex.sq_norm, ← Complex.mul_conj, row, map_sum, map_mul]
    simp only [sum_mul_sum]
    simp only [corr, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun h _ => ?_
    ring
  rw [← Complex.norm_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _), hid]
  refine (norm_sum_le _ _).trans <| sum_le_sum fun i _ => (norm_sum_le _ _).trans ?_
  exact sum_le_sum fun j _ => by simp only [norm_mul, Complex.norm_conj, gram]; exact le_rfl


private lemma symmetric_split (T : Finset ℕ) (G : ℕ → ℕ → ℝ)
    (hs : ∀ i j, G i j = G j i) :
    (∑ i ∈ T, ∑ j ∈ T, G i j) =
      (∑ i ∈ T, G i i) + 2 * ∑ i ∈ T, ∑ j ∈ T with i < j, G i j := by
  have hl : (∑ i ∈ T, ∑ j ∈ T with j < i, G i j) =
      ∑ i ∈ T, ∑ j ∈ T with i < j, G i j := by
    simp only [sum_filter]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hs j i]
  rw [two_mul, ← hl]
  nth_rw 2 [hl]
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [show G i i = ∑ j ∈ T, if i = j then G i j else 0 by rw [sum_ite_eq, ite_eq_left hi]]
  simp only [sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h|h|h
  · simp [h, h.ne, h.not_gt]
  · simp [h]
  · simp [h, h.ne', h.not_gt]

variable {z : ZMod M} {f : ℕ → ℂ}

private lemma diag_le (hb : Budget q B) (hm : 2 ≤ M) (hmq : M ≤ q)
    (hz : IsUnit z) (hf : Envelope q M W f) (hW : 0 ≤ W) (H : ℕ) :
    (∑ i ∈ Icc 1 q, gram H z f i i) ≤ B ^ 3 * H * M * W := by
  have hM : (0 : ℝ) < M := by exact_mod_cast NeZero.pos M
  calc
    _ ≤ ∑ i ∈ Icc 1 q, ‖f i‖ ^ 2 * ((H : ℝ) * (B*M)^2) := by
      refine sum_le_sum fun i hi => ?_
      by_cases hi0 : f i = 0
      · simp [gram, hi0]
      have hiu := (ZMod.isUnit_iff_coprime i M).mpr (hf.cop i hi hi0)
      rw [gram, ← sq]
      exact mul_le_mul_of_nonneg_left (corr_self hb hm hmq H (hz.mul hiu)) (sq_nonneg _)
    _ ≤ (W / M * B) * ((H : ℝ) * (B*M)^2) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (hf.mass_sq hb hW) (by positivity)
    _ = _ := by field_simp

private lemma higher_le (hb : Budget q B) (hm : 2 ≤ M) (hmq : M ≤ q)
    (hz : IsUnit z) (hf : Envelope q M W f) (H : ℕ) :
    (∑ i ∈ Icc 1 q, ∑ j ∈ Icc 1 q with i < j, gram H z f i j) ≤
      B ^ 5 * (H * (M : ℝ) + (M : ℝ) ^ (5 / 2 : ℝ)) := by
  let A := B ^ 2 * (H * (M : ℝ) + (M : ℝ) ^ (5 / 2 : ℝ))
  have hA : 0 ≤ A := by dsimp [A]; positivity
  calc
    _ ≤ ∑ i ∈ Icc 1 q, ‖f i‖ * B ^ 2 * A := by
      refine sum_le_sum fun i hi => ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hf.higher hb (NeZero.pos M) hmq i) (norm_nonneg _)) hA)
      rw [mul_sum, sum_mul]
      refine sum_le_sum fun j hj => ?_
      obtain ⟨hj,hij⟩ := mem_filter.mp hj
      by_cases hi0 : f i = 0
      · simp [gram,hi0]
      by_cases hj0 : f j = 0
      · simp [gram,hj0]
      have hiu := (ZMod.isUnit_iff_coprime i M).mpr (hf.cop i hi hi0)
      have hju := (ZMod.isUnit_iff_coprime j M).mpr (hf.cop j hj hj0)
      have hcorr := corr_bound hb hm hmq H (hz.mul hju) (hz.mul hiu)
      rw [gcd_freq hz hij.le] at hcorr
      rw [gram, corr_norm_comm]
      exact (mul_le_mul_of_nonneg_left hcorr (by positivity)).trans_eq (by dsimp [A]; ring)
    _ ≤ B * B ^ 2 * A := by
      rw [← sum_mul, ← sum_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hf.mass hb) (sq_nonneg _)) hA
    _ = _ := by dsimp [A]; ring

/-- Uniform second moment in the product interval. -/
theorem initial_bound (hb : Budget q B) (hm : 2 ≤ M) (hmq : M ≤ q)
    (hz : IsUnit z) (hf : Envelope q M W f) (hW : 1 ≤ W) (H : ℕ) :
    (∑ h ∈ Icc 1 H, ‖row q z f h‖ ^ 2) ≤
      3 * B ^ 5 * M * W * H + 3 * B ^ 5 * (M : ℝ) ^ (5 / 2 : ℝ) := by
  have hB := hb.nonneg
  have hw : 0 ≤ W := zero_le_one.trans hW
  have hs (i j : ℕ) : gram H z f i j = gram H z f j i := by
    rw [gram, gram, corr_norm_comm, mul_comm ‖f i‖]
  refine (row_gram H q z f).trans ?_
  rw [symmetric_split _ _ hs]
  refine (add_le_add (diag_le hb hm hmq hz hf hw H)
    (mul_le_mul_of_nonneg_left (higher_le hb hm hmq hz hf H)
      (by norm_num : (0:ℝ) ≤ 2))).trans ?_
  have ht : B ^ 3 * H * M * W ≤ B ^ 5 * H * M * W :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hb.pow_mono (by decide : 3 ≤ 5))
        (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) hw
  have hl := mul_le_mul_of_nonneg_left hW
    (by positivity : 0 ≤ B ^ 5 * H * M)
  have hp : 0 ≤ B ^ 5 * (M : ℝ) ^ (5 / 2 : ℝ) := by positivity
  linarith

end Dwork.Tau.Dual
