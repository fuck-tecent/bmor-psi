import Mathlib
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle002
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle010
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle015
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle016
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle023
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle030

section
section
open Finset
open scoped BigOperators ComplexConjugate

namespace SmoothPred.Farey


def Reduced (Q : ℕ) (p : ℕ × ℕ) : Prop :=
  0 < p.2 ∧ p.2 ≤ Q ∧ p.1 < p.2 ∧ p.2.Coprime p.1

noncomputable def frac (p : ℕ × ℕ) : ℝ := (p.1 : ℝ) / p.2

private theorem frac_bounds {Q : ℕ} {p : ℕ × ℕ} (hp : Reduced Q p) :
    0 ≤ frac p ∧ frac p < 1 := by
  have hd : (0:ℝ) < p.2 := by exact_mod_cast hp.1
  exact ⟨div_nonneg (Nat.cast_nonneg _) hd.le,
    (div_lt_one hd).mpr (by exact_mod_cast hp.2.2.1)⟩

theorem frac_injective {Q : ℕ} {p q : ℕ × ℕ} (hp : Reduced Q p) (hq : Reduced Q q)
    (h : frac p = frac q) : p = q := by
  have hdp : (0:ℝ) < p.2 := by exact_mod_cast hp.1
  have hdq : (0:ℝ) < q.2 := by exact_mod_cast hq.1
  have hmul : p.1 * q.2 = q.1 * p.2 := by
    exact_mod_cast (div_eq_div_iff hdp.ne' hdq.ne').mp h
  have hd1 : p.2 ∣ q.2 := by
    refine hp.2.2.2.dvd_of_dvd_mul_left ?_
    rw [hmul]
    exact dvd_mul_left ..
  have hd2 : q.2 ∣ p.2 := by
    refine hq.2.2.2.dvd_of_dvd_mul_left ?_
    rw [← hmul]
    exact dvd_mul_left ..
  have hd := Nat.dvd_antisymm hd1 hd2
  rw [← hd] at hmul
  exact Prod.ext (Nat.eq_of_mul_eq_mul_right hp.1 hmul) hd



theorem farey_spacing {Q : ℕ} {p q : ℕ × ℕ} (hp : Reduced Q p) (hq : Reduced Q q)
    (hne : p ≠ q) (k : ℤ) :
    1 / (Q:ℝ)^2 ≤ |frac p - frac q - k| := by
  have hdp : (0:ℝ) < p.2 := by exact_mod_cast hp.1
  have hdq : (0:ℝ) < q.2 := by exact_mod_cast hq.1
  let d : ℝ := (p.2:ℝ)*q.2
  have hdpq : 0 < d := mul_pos hdp hdq
  have hQ : (0:ℝ) < Q := hdp.trans_le (by exact_mod_cast hp.2.1)
  let n : ℤ := (p.1:ℤ)*q.2 - (q.1:ℤ)*p.2 - k*(p.2:ℤ)*q.2
  have hnum : (n:ℝ) = (frac p - frac q - (k:ℝ))*d := by
    simp only [n, d, frac, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    field_simp
  have h0 : n ≠ 0 := by
    intro hz
    rw [hz, Int.cast_zero, eq_comm, mul_eq_zero, or_iff_left hdpq.ne'] at hnum
    have hp' := frac_bounds hp
    have hq' := frac_bounds hq
    have hk1 : (-1:ℤ) < k := by exact_mod_cast (show (-1:ℝ) < k by linarith [hp'.1,hq'.2])
    have hk2 : k < 1 := by exact_mod_cast (show (k:ℝ) < 1 by linarith [hp'.2,hq'.1])
    have hk : k = 0 := by omega
    rw [hk, Int.cast_zero, sub_zero] at hnum
    exact hne (frac_injective hp hq (sub_eq_zero.mp hnum))
  have hn : (1:ℝ) ≤ |(n:ℝ)| := by exact_mod_cast Int.one_le_abs h0
  have hupper : d ≤ (Q:ℝ)^2 := by
    rw [pow_two]
    exact mul_le_mul (by exact_mod_cast hp.2.1) (by exact_mod_cast hq.2.1) hdq.le hQ.le
  calc
    _ ≤ 1 / d := one_div_le_one_div_of_le hdpq hupper
    _ ≤ _ := by rwa [div_le_iff₀ hdpq, ← abs_of_pos hdpq, ← abs_mul, ← hnum]

private noncomputable def bin (M : ℕ) (x : ℝ) : ℕ :=
  ⌊(M:ℝ) * |x|⌋.toNat

private theorem bin_bounds (M : ℕ) (x : ℝ) :
    (bin M x : ℝ) ≤ (M:ℝ) * |x| ∧ (M:ℝ) * |x| < (bin M x : ℝ) + 1 := by
  have hn : 0 ≤ (M:ℝ)*|x| := mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
  have hc : ((bin M x : ℕ) : ℤ) = ⌊(M:ℝ)*|x|⌋ :=
    Int.toNat_of_nonneg (Int.floor_nonneg.mpr hn)
  have hc' : (bin M x : ℝ) = (⌊(M:ℝ)*|x|⌋ : ℝ) := by exact_mod_cast hc
  rw [hc']
  exact ⟨Int.floor_le _, Int.lt_floor_add_one _⟩

private noncomputable def signedBin (M : ℕ) (x : ℝ) : Bool × ℕ :=
  (decide (0 ≤ x), bin M x)



theorem separated_reciprocal_sum {J : Type*} (S : Finset J) (M : ℕ) (hM : 0 < M) (x : J → ℝ)
    (hx : ∀ j ∈ S, 1 ≤ (M:ℝ) * |x j| ∧ |x j| ≤ 1)
    (hsep : ∀ j ∈ S, ∀ k ∈ S, j ≠ k → 1 ≤ (M:ℝ) * |x j - x k|) :
    (∑ j ∈ S, 1 / (2 * |x j|)) ≤ (M:ℝ) * ∑ b ∈ Icc 1 M, 1 / (b:ℝ) := by
  classical
  let box := (univ : Finset Bool) ×ˢ Icc 1 M
  let f (j : J) := signedBin M (x j)
  have hmp : (0:ℝ) < M := by exact_mod_cast hM
  have hinj : Set.InjOn f ↑S := by
    intro j hj k hk heq
    by_contra hne
    have hbb : bin M (x j) = bin M (x k) := congrArg Prod.snd heq
    have hsgn : decide (0 ≤ x j) = decide (0 ≤ x k) := congrArg Prod.fst heq
    have hsgn' : 0 ≤ x j ↔ 0 ≤ x k := by
      constructor
      · intro hj0
        exact of_decide_eq_true (hsgn.symm.trans (decide_eq_true hj0))
      · intro hk0
        exact of_decide_eq_true (hsgn.trans (decide_eq_true hk0))
    have habs : |x j - x k| = |(|x j| - |x k|)| := by
      by_cases h : 0 ≤ x j
      · rw [abs_of_nonneg h, abs_of_nonneg (hsgn'.mp h)]
      · have hk0 : x k ≤ 0 := le_of_not_ge (fun hh => h (hsgn'.mpr hh))
        rw [abs_of_nonpos (le_of_not_ge h), abs_of_nonpos hk0,
          show -x j - -x k = -(x j - x k) by ring, abs_neg]
    have hb1 := bin_bounds M (x j)
    have hb2 := bin_bounds M (x k)
    have hc' : (bin M (x j) : ℝ) = (bin M (x k) : ℝ) := by rw [hbb]
    have hdiff : |((M:ℝ)*|x j| - (M:ℝ)*|x k|)| < 1 := by
      exact abs_lt.mpr ⟨by linarith [hb1.1,hb2.2],by linarith [hb1.2,hb2.1]⟩
    rw [← mul_sub, abs_mul, abs_of_pos hmp, ← habs] at hdiff
    exact (not_lt_of_ge (hsep j hj k hk hne)) hdiff
  have hbnd : ∀ j ∈ S, 1 ≤ bin M (x j) ∧ bin M (x j) ≤ M := by
    intro j hj
    have hh := bin_bounds M (x j)
    have h1 : 1 ≤ bin M (x j) := by
      by_contra! h
      have hz : bin M (x j) = 0 := by omega
      rw [hz, Nat.cast_zero, zero_add] at hh
      exact (not_lt_of_ge (hx j hj).1) hh.2
    have h2 : (bin M (x j) : ℝ) ≤ M := by
      apply hh.1.trans
      simpa using mul_le_mul_of_nonneg_left (hx j hj).2 hmp.le
    exact ⟨h1, by exact_mod_cast h2⟩
  have hmaps : S.image f ⊆ box := by
    intro y hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact mem_product.mpr ⟨mem_univ _, mem_Icc.mpr (hbnd j hj)⟩
  have hsum :=
    sum_le_sum_of_injOn (f := fun j => 1/(2 * |x j|)) (g := fun b : Bool × ℕ => (M:ℝ)/(2*(b.2:ℝ)))
      f hinj hmaps ?_ ?_
  · apply hsum.trans_eq
    rw [sum_product]
    have hh : (∑ b ∈ Icc 1 M, (M:ℝ)/(2*(b:ℝ))) =
        (M:ℝ)/2 * ∑ b ∈ Icc 1 M, 1/(b:ℝ) := by
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by rw [mul_one_div, div_div]
    simp only [hh, sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  · intro j hj
    have hb : 0 < (bin M (x j) : ℝ) := by
      exact_mod_cast (show 0 < bin M (x j) by have := (hbnd j hj).1; omega)
    have hx' : 0 < |x j| := by
      by_contra! hz
      have h := mul_nonpos_of_nonneg_of_nonpos hmp.le hz
      linarith [(hx j hj).1]
    change 1/(2*|x j|) ≤ (M:ℝ)/(2*(bin M (x j):ℝ))
    rw [div_le_div_iff₀ (mul_pos two_pos hx') (mul_pos two_pos hb)]
    linarith [(bin_bounds M (x j)).1]
  · intro b _ _
    exact div_nonneg hmp.le (mul_nonneg zero_le_two (Nat.cast_nonneg _))



noncomputable def gram (s H : ℕ) (p q : ℕ × ℕ) : ℂ :=
  ∑ n ∈ range H, D5.e (frac p * (s+n:ℕ)) * conj (D5.e (frac q * (s+n:ℕ)))

private theorem gram_formula (s H : ℕ) (p q : ℕ × ℕ) :
    gram s H p q =
      ∑ n ∈ range H, D5.e ((frac p-frac q)*n + (frac p-frac q)*s) := by
  unfold gram
  refine sum_congr rfl fun n _ => ?_
  rw [← D5.e_sub]
  congr 1
  push_cast
  ring

theorem gram_diagonal (s H : ℕ) (p : ℕ × ℕ) : ‖gram s H p p‖ = (H:ℝ) := by
  rw [gram_formula]
  simp [D5.e]

theorem gram_norm_symm (s H : ℕ) (p q : ℕ × ℕ) : ‖gram s H p q‖ = ‖gram s H q p‖ := by
  have hg : conj (gram s H p q) = gram s H q p := by
    unfold gram
    rw [map_sum]
    simp only [map_mul, Complex.conj_conj]
    exact sum_congr rfl fun _ _ => mul_comm ..
  rw [← hg, Complex.norm_conj]



theorem gram_row_bound (S : Finset (ℕ × ℕ)) (Q s H : ℕ) (hQ : 0 < Q)
    (hS : ∀ q ∈ S, Reduced Q q) (p : ℕ × ℕ) (hp : p ∈ S) :
    (∑ q ∈ S, ‖gram s H p q‖) ≤ (H:ℝ) + (Q:ℝ)^2 * (1 + 2 * Real.log Q) := by
  let t (q : ℕ × ℕ) := frac p - frac q
  let x (q : ℕ × ℕ) := t q - (round (t q) : ℝ)
  have hpos : (0:ℝ) < Q := by exact_mod_cast hQ
  have Mpos : (0:ℝ) < (Q:ℝ)^2 := pow_pos hpos _
  have hx (j : ℕ × ℕ) (hj : j ∈ S.erase p) :
      1 ≤ ((Q^2 : ℕ):ℝ) * |x j| ∧ |x j| ≤ 1 := by
    have hjp := mem_erase.mp hj
    have hs := farey_spacing (hS p hp) (hS j hjp.2) (Ne.symm hjp.1) (round (t j))
    constructor
    · rw [Nat.cast_pow, mul_comm, ← div_le_iff₀ Mpos]
      exact hs
    · exact (abs_sub_round (t j)).trans (by norm_num)
  have hsep (j : ℕ × ℕ) (hj : j ∈ S.erase p) (k : ℕ × ℕ) (hk : k ∈ S.erase p)
      (hne : j ≠ k) : 1 ≤ ((Q^2 : ℕ):ℝ) * |x j-x k| := by
    have hs := farey_spacing (hS k (mem_erase.mp hk).2) (hS j (mem_erase.mp hj).2)
      (Ne.symm hne) (round (t j) - round (t k))
    rw [Nat.cast_pow, mul_comm, ← div_le_iff₀ Mpos]
    convert hs using 2
    simp only [x,t,Int.cast_sub]
    ring
  have hoff := separated_reciprocal_sum (S.erase p) (Q^2) (pow_pos hQ _) x hx hsep
  have hlog : (∑ j ∈ Icc 1 (Q^2), 1 / (j:ℝ)) ≤ 1 + 2 * Real.log Q := by
    have h := D8.harmonic_bound (Q^2)
    rw [Nat.cast_pow, Real.log_pow] at h
    simpa using h
  have hterm (j : ℕ × ℕ) (hj : j ∈ S.erase p) : ‖gram s H p j‖ ≤ 1/(2*|x j|) := by
    rw [gram_formula]
    apply (D5.linear_interval H (t j) ((t j)*s)).trans
    have hx' : |x j| ≠ 0 := by
      intro h
      have hb := (hx j hj).1
      rw [h, mul_zero] at hb
      norm_num at hb
    change D5.kernel H (t j) ≤ _
    rw [D5.kernel, ite_eq_right (show D5.angleDist (t j) ≠ 0 from hx')]
    exact min_le_right _ _
  calc
    _ = (∑ q ∈ S.erase p, ‖gram s H p q‖) + H := by
      rw [← sum_erase_add S (fun q => ‖gram s H p q‖) hp, gram_diagonal]
    _ ≤ (∑ q ∈ S.erase p, 1/(2*|x q|)) + H :=
      (add_le_add) (sum_le_sum hterm) le_rfl
    _ ≤ (Q:ℝ)^2 * (∑ b ∈ Icc 1 (Q^2), 1/(b:ℝ)) + H := by
      exact add_le_add (by simpa only [Nat.cast_pow] using hoff) le_rfl
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left hlog (sq_nonneg (Q:ℝ))]

private theorem schur_quadratic {J : Type*} (S : Finset J) (G : J → J → ℝ)
    (c : J → ℝ) (B : ℝ) (hG : ∀ p ∈ S, ∀ q ∈ S, 0 ≤ G p q)
    (hsymm : ∀ p ∈ S, ∀ q ∈ S, G p q = G q p)
    (hrow : ∀ p ∈ S, (∑ q ∈ S, G p q) ≤ B) :
    (∑ p ∈ S, ∑ q ∈ S, c p * c q * G p q) ≤ B * ∑ p ∈ S, (c p)^2 := by
  have hlocal :
      (∑ p ∈ S, ∑ q ∈ S, 2 * (c p * c q * G p q)) ≤
        ∑ p ∈ S, ∑ q ∈ S, ((c p)^2 + (c q)^2) * G p q :=
    sum_le_sum (fun p hp => sum_le_sum fun q hq => by
      have hloc : 2 * c p * c q ≤ (c p)^2 + (c q)^2 := by nlinarith [sq_nonneg (c p-c q)]
      rw [show 2 * (c p * c q * G p q) = (2 * c p * c q) * G p q by ring]
      exact mul_le_mul_of_nonneg_right hloc (hG p hp q hq))
  have hswap :
      (∑ p ∈ S, ∑ q ∈ S, (c q)^2 * G p q) = ∑ p ∈ S, ∑ q ∈ S, (c p)^2 * G p q := by
    rw [sum_comm]
    exact sum_congr rfl fun p hp => sum_congr rfl fun q hq => by rw [hsymm p hp q hq]
  simp_rw [← mul_sum, add_mul, sum_add_distrib, hswap] at hlocal
  have h : (∑ p ∈ S, ∑ q ∈ S, c p*c q*G p q) ≤
      ∑ p ∈ S, ∑ q ∈ S, (c p)^2*G p q := by linarith
  refine h.trans ?_
  simp only [← mul_sum]
  conv_rhs => rw [mul_sum]
  exact sum_le_sum fun p hp => by
    rw [mul_comm B]
    exact mul_le_mul_of_nonneg_left (hrow p hp) (sq_nonneg _)

private theorem norm_sum_mul_sq {J : Type*} (S : Finset J) (a b : J → ℂ) :
    ‖∑ j ∈ S, a j * b j‖^2 ≤ (∑ j ∈ S, ‖a j‖^2) * (∑ j ∈ S, ‖b j‖^2) := by
  have h := norm_sum_le S (fun j => a j * b j)
  simp only [Complex.norm_mul] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    (sum_mul_sq_le_sq_mul_sq S (fun j => ‖a j‖) (fun j => ‖b j‖))

private theorem norm_sq_to_complex (z : ℂ) : ((‖z‖^2 : ℝ) : ℂ) = z * conj z := by
  rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj]

private theorem finite_gram_expansion (S : Finset (ℕ × ℕ)) (s H : ℕ) (c : ℕ × ℕ → ℂ) :
    ((∑ n ∈ range H, ‖∑ p ∈ S, c p * D5.e (frac p * (s+n:ℕ))‖^2 : ℝ) : ℂ) =
      ∑ p ∈ S, ∑ q ∈ S, (c p * conj (c q)) * gram s H p q := by
  rw [Complex.ofReal_sum]
  have hlocal (n : ℕ) :
      ((‖∑ p ∈ S, c p * D5.e (frac p*(s+n:ℕ))‖^2 : ℝ):ℂ) =
        ∑ p ∈ S, ∑ q ∈ S, (c p * conj (c q)) *
          (D5.e (frac p*(s+n:ℕ)) * conj (D5.e (frac q*(s+n:ℕ)))) := by
    rw [norm_sq_to_complex]
    simp only [map_sum, map_mul, sum_mul]
    simp only [mul_sum]
    exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring
  simp only [hlocal, gram, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun p _ => sum_comm


theorem farey_primal_energy (S : Finset (ℕ × ℕ)) (Q s H : ℕ) (hQ : 0 < Q)
    (hS : ∀ q ∈ S, Reduced Q q) (c : ℕ × ℕ → ℂ) :
    (∑ n ∈ range H, ‖∑ p ∈ S, c p * D5.e (frac p * (s+n:ℕ))‖^2) ≤
      ((H:ℝ)+(Q:ℝ)^2*(1+2*Real.log Q)) * ∑ p ∈ S, ‖c p‖^2 := by
  have hz := congrArg Complex.re (finite_gram_expansion S s H c)
  simp only [Complex.ofReal_re, Complex.re_sum] at hz
  rw [hz]
  refine le_trans ?_ (schur_quadratic S (fun p q => ‖gram s H p q‖)
    (fun p => ‖c p‖) _ (fun _ _ _ _ => norm_nonneg _)
    (fun p _ q _ => gram_norm_symm s H p q) (fun p hp => gram_row_bound S Q s H hQ hS p hp))
  exact sum_le_sum fun p _ => sum_le_sum fun q _ => by
    simpa only [Complex.norm_mul, Complex.norm_conj] using
      (Complex.re_le_norm ((c p * conj (c q)) * gram s H p q))



theorem farey_dual_energy (S : Finset (ℕ × ℕ)) (Q s H : ℕ) (hQ : 0 < Q)
    (hS : ∀ q ∈ S, Reduced Q q) (w : ℕ → ℂ) :
    (∑ p ∈ S, ‖∑ n ∈ range H, w n * D5.e (frac p * (s+n:ℕ))‖^2) ≤
      ((H:ℝ)+(Q:ℝ)^2*(1+2*Real.log Q)) * ∑ n ∈ range H, ‖w n‖^2 := by
  let y (p : ℕ × ℕ) := ∑ n ∈ range H, w n * D5.e (frac p * (s+n:ℕ))
  let Y := ∑ p ∈ S, ‖y p‖^2
  let W := ∑ n ∈ range H, ‖w n‖^2
  let B := (H:ℝ)+(Q:ℝ)^2*(1+2*Real.log Q)
  have hY : (0:ℝ) ≤ Y := sum_nonneg fun _ _ => sq_nonneg _
  have hW : (0:ℝ) ≤ W := sum_nonneg fun _ _ => sq_nonneg _
  have hB : (0:ℝ) ≤ B := add_nonneg (by positivity)
    (mul_nonneg (sq_nonneg _) (by linarith [Real.log_natCast_nonneg Q]))
  have hyEq : (Y:ℂ) =
      ∑ n ∈ range H, w n * (∑ p ∈ S, conj (y p) * D5.e (frac p * (s+n:ℕ))) := by
    simp only [Y, Complex.ofReal_sum, norm_sq_to_complex, mul_sum]
    rw [sum_comm (s := range H) (t := S)]
    refine sum_congr rfl fun p _ => ?_
    conv_lhs => arg 1; unfold y
    rw [sum_mul]
    exact sum_congr rfl fun n _ => by ring
  have hcs := norm_sum_mul_sq (range H) w (fun n =>
    ∑ p ∈ S, conj (y p) * D5.e (frac p * (s+n:ℕ)))
  rw [← hyEq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hY] at hcs
  have hpr := farey_primal_energy S Q s H hQ hS (fun p => conj (y p))
  simp only [Complex.norm_conj] at hpr
  change Y ≤ B*W
  by_cases hz : Y = 0
  · rw [hz]; exact mul_nonneg hB hW
  have hy : 0 < Y := lt_of_le_of_ne hY (Ne.symm hz)
  have habs : Y^2 ≤ W*(B*Y) :=
    hcs.trans (mul_le_mul_of_nonneg_left hpr hW)
  refine (mul_le_mul_iff_of_pos_right hy).mp ?_
  calc
    Y * Y = Y^2 := by ring
    _ ≤ _ := habs
    _ = _ := by ring




theorem farey_bilinear_energy (S : Finset (ℕ × ℕ)) (Q s H : ℕ) (hQ : 0 < Q)
    (hS : ∀ q ∈ S, Reduced Q q) (c : ℕ × ℕ → ℂ) (w : ℕ → ℂ) :
    ‖∑ p ∈ S, c p * (∑ n ∈ range H, w n * D5.e (frac p * (s+n:ℕ)))‖^2 ≤
      (∑ p ∈ S, ‖c p‖^2) * (((H:ℝ)+(Q:ℝ)^2*(1+2*Real.log Q)) *
        ∑ n ∈ range H, ‖w n‖^2) :=
  (norm_sum_mul_sq S c _).trans
    (mul_le_mul_of_nonneg_left (farey_dual_energy S Q s H hQ hS w)
      (sum_nonneg fun _ _ => sq_nonneg _))




theorem farey_dual_energy_pointwise (S : Finset (ℕ × ℕ)) (Q s H : ℕ) (hQ : 0 < Q)
    (hS : ∀ q ∈ S, Reduced Q q) (w : ℕ → ℂ) (C : ℝ)
    (hw : ∀ n < H, ‖w n‖ ≤ C)
    (hcut : (Q:ℝ)^2*(1+2*Real.log Q) ≤ H) :
    (∑ p ∈ S, ‖∑ n ∈ range H, w n * D5.e (frac p * (s+n:ℕ))‖^2) ≤
      2 * (H:ℝ)^2 * C^2 := by
  have hEn : (∑ n ∈ range H, ‖w n‖^2) ≤ (H:ℝ) * C^2 := by
    calc
      _ ≤ ∑ _n ∈ range H, C^2 :=
        sum_le_sum fun n hn => pow_le_pow_left₀ (norm_nonneg _) (hw n (mem_range.mp hn)) _
      _ = _ := by simp [nsmul_eq_mul]
  have hB : (0:ℝ) ≤ (H:ℝ)+(Q:ℝ)^2*(1+2*Real.log Q) :=
    (add_nonneg) (by positivity)
      (mul_nonneg (sq_nonneg _) (by linarith [Real.log_natCast_nonneg Q]))
  apply (farey_dual_energy S Q s H hQ hS w).trans
  calc
    _ ≤ ((H:ℝ)+(Q:ℝ)^2*(1+2*Real.log Q)) * ((H:ℝ) * C^2) :=
      mul_le_mul_of_nonneg_left hEn hB
    _ ≤ 2*(H:ℝ) * ((H:ℝ)*C^2) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring

end SmoothPred.Farey
end


section
open Finset
open scoped BigOperators

namespace SmoothPred.DivisorEnvelope


def tau (j n : ℕ) : ℕ := (ArithmeticFunction.zeta ^ j) n

theorem tau_zero_arg (j : ℕ) : tau j 0 = 0 := (ArithmeticFunction.zeta ^ j).map_zero

theorem tau_zero_index (n : ℕ) : tau 0 n = if n=1 then 1 else 0 := by
  rw [tau, pow_zero, ArithmeticFunction.one_apply]

theorem tau_succ (j n : ℕ) : tau (j+1) n = ∑ a ∈ n.divisors, tau j a := by
  rw [tau, pow_succ, ArithmeticFunction.mul_zeta_apply]; rfl

theorem tau_add (j k n : ℕ) :
    tau (j+k) n = ∑ a ∈ n.divisors, tau j a * tau k (n/a) := by
  rw [tau, pow_add, ArithmeticFunction.mul_apply]
  exact Nat.sum_divisorsAntidiagonal (fun a b => tau j a * tau k b)

theorem tau_one_arg (j : ℕ) : tau j 1 = 1 := by
  induction j with
  | zero => simp [tau_zero_index]
  | succ j ih => rw [tau_succ, Nat.divisors_one, sum_singleton, ih]

private theorem split_divisor {d m a : ℕ} (hd : 0 < d) (ha : a ∣ d*m) :
    a/(a.gcd d) ∣ m := by
  let g := a.gcd d
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hd
  have hx : g * (a/g) = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have hy : g * (d/g) = d := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  apply (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_left (m := d/g)
  obtain ⟨k,hk⟩ := ha
  refine ⟨k,Nat.eq_of_mul_eq_mul_left hg ?_⟩
  calc
    g * (d/g*m) = d*m := by rw [← mul_assoc,hy]
    _ = a*k := hk
    _ = g * (a/g*k) := by rw [← mul_assoc,hx]



theorem tau_submultiplicative (j d m : ℕ) : tau j (d*m) ≤ tau j d * tau j m := by
  induction j generalizing d m with
  | zero =>
    simp only [tau_zero_index]
    by_cases h : d*m=1
    · have hd0 : d ∣ 1 := h ▸ dvd_mul_right d m
      have hm0 : m ∣ 1 := h ▸ dvd_mul_left m d
      have hd := Nat.dvd_one.mp hd0
      have hm := Nat.dvd_one.mp hm0
      simp [hd,hm]
    · simp [h]
  | succ j ih =>
    by_cases hd : d=0
    · simp [hd,tau_zero_arg]
    by_cases hm : m=0
    · simp [hm,tau_zero_arg]
    rw [tau_succ,tau_succ,tau_succ, sum_mul]
    simp_rw [mul_sum]
    rw [← sum_product d.divisors m.divisors (fun z : ℕ×ℕ => tau j z.1 * tau j z.2)]
    let f (a : ℕ) := (a.gcd d, a/(a.gcd d))
    have hm' : Set.MapsTo f ↑((d*m).divisors) ↑(d.divisors ×ˢ m.divisors) := by
      intro a ha
      have had := (Nat.mem_divisors.mp ha).1
      exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,hd⟩,
        Nat.mem_divisors.mpr ⟨split_divisor (Nat.pos_of_ne_zero hd) had,hm⟩⟩
    have hf : Set.InjOn f ↑((d*m).divisors) := by
      intro a _ b _ he
      have ha : (f a).1 * (f a).2 = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
      have hb : (f b).1 * (f b).2 = b := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
      rw [← ha, ← hb, he]
    refine sum_le_sum_of_injOn f hf ?_ ?_ (fun _ _ _ => Nat.zero_le _)
    · intro b hb
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
      exact hm' ha
    · intro a ha
      have h : (f a).1 * (f a).2 = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
      calc
        tau j a = tau j ((f a).1 * (f a).2) := congrArg (tau j) h.symm
        _ ≤ _ := ih _ _


theorem tau_product_le (j k n : ℕ) : tau j n * tau k n ≤ tau (j*k) n := by
  induction k generalizing n with
  | zero => by_cases h : n=1 <;> simp [tau_zero_index, h,tau_one_arg]
  | succ k ih =>
    rw [tau_succ, mul_sum, Nat.mul_succ, tau_add]
    refine sum_le_sum fun a ha => ?_
    have hdiv := (Nat.mem_divisors.mp ha).1
    have hsep : tau j n ≤ tau j a * tau j (n/a) := by
      conv_lhs => rw [← Nat.mul_div_cancel' hdiv]
      exact tau_submultiplicative j a (n/a)
    calc
      _ ≤ (tau j a * tau j (n/a))*tau k a := Nat.mul_le_mul_right _ hsep
      _ = (tau j a * tau k a)*tau j (n/a) := by ring
      _ ≤ tau (j*k) a * tau j (n/a) := Nat.mul_le_mul_right _ (ih a)



noncomputable def harmonic (N : ℕ) : ℝ := ∑ a ∈ Icc 1 N, (1:ℝ)/a

noncomputable def tauHarmonic (j N : ℕ) : ℝ := ∑ n ∈ Icc 1 N, (tau j n:ℝ)/n

private theorem harmonic_nonneg (N : ℕ) : 0 ≤ harmonic N :=
  sum_nonneg fun _ _ => by positivity

private theorem harmonic_mono {M N : ℕ} (h : M ≤ N) : harmonic M ≤ harmonic N := by
  apply sum_le_sum_of_subset_of_nonneg
  · exact Icc_subset_Icc le_rfl h
  · intro _ _ _; positivity

private theorem tauHarmonic_succ (j N : ℕ) :
    tauHarmonic (j+1) N =
      ∑ a ∈ Icc 1 N, (1/(a:ℝ))* (∑ b ∈ Icc 1 (N/a), (tau j b:ℝ)/b) := by
  let s : Finset (Σ _ : ℕ, ℕ) := (Icc 1 N).sigma fun n => n.divisors
  let t : Finset (Σ _ : ℕ, ℕ) := (Icc 1 N).sigma fun a => Icc 1 (N/a)
  have hswap : (∑ z ∈ s, (tau j z.2:ℝ)/z.1) =
      ∑ z ∈ t, (1/(z.1:ℝ))*((tau j z.2:ℝ)/z.2) := by
    refine sum_bij (fun z _ => ⟨z.1/z.2,z.2⟩) ?_ ?_ ?_ ?_
    · rintro ⟨n,b⟩ hz
      obtain ⟨hn,hb⟩ := mem_sigma.mp hz
      obtain ⟨hnb,hnN⟩ := mem_Icc.mp hn
      have hbD := (Nat.mem_divisors.mp hb).1
      have hb0 : 0 < b := Nat.pos_of_ne_zero (by intro h; exact (Nat.mem_divisors.mp hb).2 (by simpa [h] using hbD))
      have hq : 0 < n/b := Nat.div_pos (Nat.le_of_dvd hnb hbD) hb0
      refine mem_sigma.mpr ⟨mem_Icc.mpr ⟨hq,(Nat.div_le_self ..).trans hnN⟩,
        mem_Icc.mpr ⟨hb0, (Nat.le_div_iff_mul_le hq).mpr ?_⟩⟩
      rwa [Nat.mul_div_cancel' hbD]
    · rintro ⟨n,b⟩ hz ⟨m,c⟩ hw he
      have hbcd : b = c := congrArg (fun z : Σ _ : ℕ, ℕ => z.2) he
      have hmod := congrArg Sigma.fst he
      change n/b = m/c at hmod
      have hn := Nat.mul_div_cancel' (Nat.mem_divisors.mp (mem_sigma.mp hz).2).1
      have hm := Nat.mul_div_cancel' (Nat.mem_divisors.mp (mem_sigma.mp hw).2).1
      change b * (n/b) = n at hn
      change c * (m/c) = m at hm
      have hn' : n = m := by rw [← hn, hmod, hbcd, hm]
      rw [hn',hbcd]
    · rintro ⟨a,b⟩ hz
      obtain ⟨ha,hb⟩ := mem_sigma.mp hz
      obtain ⟨ha1,haN⟩ := mem_Icc.mp ha
      obtain ⟨hb1,hbN⟩ := mem_Icc.mp hb
      have hab : 0 < b*a := Nat.mul_pos hb1 ha1
      have habN := (Nat.le_div_iff_mul_le ha1).mp hbN
      refine ⟨⟨b*a,b⟩,mem_sigma.mpr ⟨mem_Icc.mpr ⟨hab,habN⟩,
        Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,hab.ne'⟩⟩, ?_⟩
      simp [Nat.mul_div_cancel_left _ hb1]
    · rintro ⟨n,b⟩ hz
      have hnb := (mem_Icc.mp (mem_sigma.mp hz).1).1
      have hdvd := (Nat.mem_divisors.mp (mem_sigma.mp hz).2).1
      have hb : 0 < (b:ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero (by intro h; exact (Nat.ne_of_gt (show 0 < n from hnb)) (by simpa [h] using hdvd))
      have ha : 0 < ((n/b:ℕ):ℝ) := by
        exact_mod_cast Nat.div_pos (Nat.le_of_dvd hnb hdvd)
          (by exact_mod_cast hb : 0 < b)
      change (tau j b:ℝ)/n = (1/((n/b:ℕ):ℝ))*((tau j b:ℝ)/b)
      have hmul : (n:ℝ) = (b:ℝ)*((n/b:ℕ):ℝ) := by
        exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
      rw [hmul]
      field_simp
  unfold tauHarmonic
  simp_rw [tau_succ, Nat.cast_sum, sum_div]
  simpa only [s,t,sum_sigma,mul_sum] using hswap

theorem tau_harmonic_bound (j N : ℕ) : tauHarmonic j N ≤ (harmonic N)^j := by
  induction j generalizing N with
  | zero =>
    by_cases hN : 1 ≤ N
    · simp [tauHarmonic, tau_zero_index, hN, ite_div]
    · have h : N=0 := by omega
      simp [h,tauHarmonic]
  | succ j ih =>
    rw [tauHarmonic_succ, pow_succ]
    conv_rhs => arg 2; unfold harmonic
    rw [mul_sum]
    refine sum_le_sum fun a ha => ?_
    have hMon := pow_le_pow_left₀ (harmonic_nonneg (N/a))
      (harmonic_mono (Nat.div_le_self N a)) j
    rw [mul_comm ((harmonic N)^j)]
    exact mul_le_mul_of_nonneg_left ((ih _).trans hMon) (by positivity)

theorem tau_square_harmonic_bound (j N : ℕ) :
    (∑ n ∈ Icc 1 N, (tau j n:ℝ)^2/n) ≤ (harmonic N)^(j*j) := by
  refine le_trans ?_ (tau_harmonic_bound (j*j) N)
  exact sum_le_sum fun n _ => div_le_div_of_nonneg_right
    (by exact_mod_cast (show (tau j n)^2 ≤ tau (j*j) n by rw [pow_two]; exact tau_product_le j j n))
    (by positivity)

end SmoothPred.DivisorEnvelope

namespace SmoothPred.L5LargeDenominator
open DivisorEnvelope



noncomputable def groupedCoeff (S : Finset ℕ) (Q : ℕ) (ξ W : ℕ → ℂ)
    (p : ℕ×ℕ) : ℂ :=
  ∑ a ∈ S with a.Coprime p.2,
    (ξ a * L5Coeff.regroupedWeight Q p.2 a W) *
      Complex.exp (2 * (Real.pi:ℂ) * Complex.I * (p.1:ℂ) *
        (((a:ZMod p.2)⁻¹).val:ℂ) / (p.2:ℂ))

private theorem groupedCoeff_at_modulus {d : ℕ} [NeZero d] (S : Finset ℕ) (Q : ℕ)
    (ξ W : ℕ → ℂ) {p : ℕ×ℕ} (hp : p.2=d) :
    groupedCoeff S Q ξ W p =
      L5Coeff.residueCoefficient (S.filter fun a => a.Coprime d)
        (fun a => (a:ZMod d)⁻¹) (fun a => ξ a * L5Coeff.regroupedWeight Q d a W)
        (p.1:ZMod d) := by
  rw [L5Coeff.residueCoefficient_eq_exp]
  cases p with
  | mk k e =>
    change e=d at hp
    subst e
    rfl



theorem groupedCoeff_fiber_energy (S : Finset ℕ) (P : Finset (ℕ×ℕ))
    (Q d L A j : ℕ) (hd : 0 < d)
    (hS : S ⊆ Ico L (L+A)) (hP : ∀ p ∈ P, Farey.Reduced Q p)
    (ξ W : ℕ → ℂ) (hξ : ∀ a ∈ S, ‖ξ a‖ ≤ 1) (C : ℝ) (hC : 0 ≤ C)
    (hW : ∀ y ∈ Icc 1 Q, ‖W y‖ ≤ C*(tau j y:ℝ)) :
    (∑ p ∈ P with p.2=d, ‖groupedCoeff S Q ξ W p‖^2) ≤
      (C*(DivisorEnvelope.harmonic Q)^j)^2*(tau j d:ℝ)^2 *
        ((A:ℝ)/d + (A:ℝ)^2/(d:ℝ)^2) := by
  let _ : NeZero d := ⟨hd.ne'⟩
  let U := S.filter fun a => a.Coprime d
  let r (a : ℕ) : ZMod d := (a:ZMod d)⁻¹
  let c (a : ℕ) := ξ a * L5Coeff.regroupedWeight Q d a W
  have hf : Set.InjOn (fun p : ℕ×ℕ => (p.1:ZMod d)) ↑(P.filter fun p => p.2=d) := by
    intro p hp q hq he
    obtain ⟨hpP,hpd⟩ := mem_filter.mp hp
    obtain ⟨hqP,hqd⟩ := mem_filter.mp hq
    have hp1 := (hP p hpP).2.2.1
    have hq1 := (hP q hqP).2.2.1
    rw [hpd] at hp1
    rw [hqd] at hq1
    have hh := (ZMod.natCast_eq_natCast_iff p.1 q.1 d).mp he
    change p.1  %  d = q.1  %  d at hh
    rw [Nat.mod_eq_of_lt hp1, Nat.mod_eq_of_lt hq1] at hh
    exact Prod.ext hh (hpd.trans hqd.symm)
  refine (sum_le_sum_of_injOn
    (g := fun k : ZMod d => ‖L5Coeff.residueCoefficient U r c k‖^2)
    (t := univ) (fun p => (p.1:ZMod d)) hf (subset_univ _) ?_ (fun _ _ _ => sq_nonneg _)).trans ?_
  · intro p hp
    rw [groupedCoeff_at_modulus S Q ξ W (mem_filter.mp hp).2]
  · refine L5Coeff.regrouped_inverse_coefficient_energy U univ
      (fun a ha => hS (mem_filter.mp ha).1) (fun a ha => (mem_filter.mp ha).2)
      ξ W (fun a ha => hξ a (mem_filter.mp ha).1) (fun n => (tau j n:ℝ))
      C ((DivisorEnvelope.harmonic Q)^j) hC (fun _ => by positivity) hW ?_ ?_
    · intro d m; exact_mod_cast tau_submultiplicative j d m
    · exact (tau_harmonic_bound j (Q/d)).trans
        (pow_le_pow_left₀ (harmonic_nonneg (Q/d)) (harmonic_mono (Nat.div_le_self ..)) j)



theorem groupedCoeff_large_energy (S : Finset ℕ) (P : Finset (ℕ×ℕ))
    (Q R L A j : ℕ) (hR : 0 < R)
    (hS : S ⊆ Ico L (L+A)) (hP : ∀ p ∈ P, Farey.Reduced Q p)
    (hcut : ∀ p ∈ P, R < p.2)
    (ξ W : ℕ → ℂ) (hξ : ∀ a ∈ S, ‖ξ a‖ ≤ 1) (C : ℝ) (hC : 0 ≤ C)
    (hW : ∀ y ∈ Icc 1 Q, ‖W y‖ ≤ C*(tau j y:ℝ)) :
    (∑ p ∈ P, ‖groupedCoeff S Q ξ W p‖^2) ≤
      (C*(DivisorEnvelope.harmonic Q)^j)^2*((A:ℝ)+(A:ℝ)^2/R) * (DivisorEnvelope.harmonic Q)^(j*j) := by
  let E (d : ℕ) := ∑ p ∈ P with p.2=d, ‖groupedCoeff S Q ξ W p‖^2
  have hmaps : ∀ p ∈ P, p.2 ∈ Ioc R Q := fun p hp =>
    mem_Ioc.mpr ⟨hcut p hp,(hP p hp).2.1⟩
  rw [← sum_fiberwise_of_maps_to hmaps (fun p => ‖groupedCoeff S Q ξ W p‖^2)]
  change (∑ d ∈ Ioc R Q, E d) ≤ _
  refine (L5Coeff.coefficient_energy_tail (Ioc R Q) R hR
    (fun d hd => (mem_Ioc.mp hd).1) A (C*(DivisorEnvelope.harmonic Q)^j) (by positivity)
    (fun d => (tau j d:ℝ)) E ?_).trans ?_
  · intro d hd
    exact groupedCoeff_fiber_energy S P Q d L A j (hR.trans (mem_Ioc.mp hd).1)
      hS hP ξ W hξ C hC hW
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (sum_le_sum_of_subset_of_nonneg (t := Icc 1 Q) ?_ (fun _ _ _ => by positivity)).trans
      (tau_square_harmonic_bound j Q)
    exact fun d hd => mem_Icc.mpr ⟨hR.trans (mem_Ioc.mp hd).1, (mem_Ioc.mp hd).2⟩




theorem l5_large_denominator (S : Finset ℕ) (P : Finset (ℕ×ℕ))
    (Q R L A j s H : ℕ) (hQ : 0 < Q) (hR : 0 < R)
    (hS : S ⊆ Ico L (L+A)) (hP : ∀ p ∈ P, Farey.Reduced Q p)
    (hcut : ∀ p ∈ P, R < p.2)
    (ξ W : ℕ → ℂ) (hξ : ∀ a ∈ S, ‖ξ a‖ ≤ 1) (C : ℝ) (hC : 0 ≤ C)
    (hW : ∀ y ∈ Icc 1 Q, ‖W y‖ ≤ C*(tau j y:ℝ)) (w : ℕ → ℂ) :
    ‖∑ p ∈ P, groupedCoeff S Q ξ W p *
      (∑ n ∈ range H, w n * D5.e (Farey.frac p * (s+n:ℕ)))‖^2 ≤
      ((C*(DivisorEnvelope.harmonic Q)^j)^2*((A:ℝ)+(A:ℝ)^2/R) * (DivisorEnvelope.harmonic Q)^(j*j)) *
        (((H:ℝ)+(Q:ℝ)^2*(1+2*Real.log Q)) * ∑ n ∈ range H, ‖w n‖^2) := by
  refine (Farey.farey_bilinear_energy P Q s H hQ hP (groupedCoeff S Q ξ W) w).trans ?_
  apply mul_le_mul_of_nonneg_right (groupedCoeff_large_energy S P Q R L A j hR hS hP hcut ξ W hξ C hC hW)
  refine mul_nonneg ?_ (sum_nonneg fun _ _ => sq_nonneg _)
  exact add_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (by linarith [Real.log_natCast_nonneg Q]))



theorem l5_large_denominator_pointwise (S : Finset ℕ) (P : Finset (ℕ×ℕ))
    (Q R L A j s H : ℕ) (hQ : 0 < Q) (hR : 0 < R)
    (hS : S ⊆ Ico L (L+A)) (hP : ∀ p ∈ P, Farey.Reduced Q p)
    (hcut : ∀ p ∈ P, R < p.2)
    (ξ W : ℕ → ℂ) (hξ : ∀ a ∈ S, ‖ξ a‖ ≤ 1) (C : ℝ) (hC : 0 ≤ C)
    (hW : ∀ y ∈ Icc 1 Q, ‖W y‖ ≤ C*(tau j y:ℝ)) (w : ℕ → ℂ) (D : ℝ)
    (hw : ∀ n < H, ‖w n‖ ≤ D) (hH : (Q:ℝ)^2*(1+2*Real.log Q) ≤ H) :
    ‖∑ p ∈ P, groupedCoeff S Q ξ W p *
      (∑ n ∈ range H, w n * D5.e (Farey.frac p * (s+n:ℕ)))‖^2 ≤
      ((C*(DivisorEnvelope.harmonic Q)^j)^2*((A:ℝ)+(A:ℝ)^2/R) * (DivisorEnvelope.harmonic Q)^(j*j)) *
        (2 * (H:ℝ)^2 * D^2) := by
  refine (l5_large_denominator S P Q R L A j s H hQ hR hS hP hcut ξ W hξ C hC hW w).trans ?_
  have hpos : (0:ℝ) ≤ DivisorEnvelope.harmonic Q := harmonic_nonneg _
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hEn : (∑ n ∈ range H, ‖w n‖^2) ≤ (H:ℝ)*D^2 := by
    calc
      _ ≤ ∑ _n ∈ range H, D^2 :=
        sum_le_sum fun n hn => pow_le_pow_left₀ (norm_nonneg _) (hw n (mem_range.mp hn)) _
      _ = _ := by simp [nsmul_eq_mul]
  have hB : (0:ℝ) ≤ (H:ℝ)+(Q:ℝ)^2*(1+2*Real.log Q) :=
    (add_nonneg) (by positivity) (mul_nonneg (sq_nonneg _) (by linarith [Real.log_natCast_nonneg Q]))
  calc
    _ ≤ ((H:ℝ)+(Q:ℝ)^2*(1+2*Real.log Q))*((H:ℝ)*D^2) :=
      mul_le_mul_of_nonneg_left hEn hB
    _ ≤ (2*(H:ℝ))*((H:ℝ)*D^2) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring

end SmoothPred.L5LargeDenominator
end


section
open Finset
open scoped BigOperators

namespace SmoothPred.L5Indicator


noncomputable def phase (d k z : ℕ) : ℂ :=
  Complex.exp (2 * (Real.pi:ℂ) * Complex.I * (k:ℂ)*(z:ℂ)/(d:ℂ))

def numerators (d : ℕ) : Finset ℕ := (range d).filter fun k => k.Coprime d

def inverseRepresentative (a d : ℕ) : ℕ := ((a:ZMod d)⁻¹).val

theorem phase_eq_char {d : ℕ} [NeZero d] (k z : ℕ) :
    phase d k z = ZMod.stdAddChar ((k:ZMod d)*(z:ZMod d)) := by
  have he : (k:ZMod d)*(z:ZMod d) = ((((k*z):ℕ):ℤ):ZMod d) := by push_cast; rfl
  rw [phase, he, ZMod.stdAddChar_coe]
  push_cast
  ring_nf

theorem phase_argument_add (d k x y : ℕ) :
    phase d k (x+y) = phase d k x * phase d k y := by
  rw [phase,phase,phase,← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem sum_char_mul {y : ℕ} [NeZero y] (z : ZMod y) :
    (∑ k : ZMod y, ZMod.stdAddChar (k*z)) = if z=0 then (y:ℂ) else 0 := by
  by_cases h : z=0
  · simp [h, ZMod.card, nsmul_eq_mul]
  · rw [ite_eq_right h]
    have hswap : (∑ k : ZMod y, ZMod.stdAddChar (k*z)) =
        ∑ k : ZMod y, ZMod.stdAddChar (z*k) := by simp only [mul_comm _ z]
    rw [hswap]
    exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar y h)

private theorem sum_residue_range {y : ℕ} [NeZero y] (F : ZMod y → ℂ) :
    (∑ k ∈ range y, F k) = ∑ k : ZMod y, F k := by
  refine sum_bij (fun k _ => (k:ZMod y)) (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro k hk l hl he
    have hh := congrArg ZMod.val he
    rwa [ZMod.val_natCast_of_lt (mem_range.mp hk), ZMod.val_natCast_of_lt (mem_range.mp hl)] at hh
  · intro k _
    exact ⟨k.val, mem_range.mpr k.val_lt, ZMod.natCast_zmod_val k⟩


theorem coprime_of_dvd_mul_add_one {a h y : ℕ} (hd : y ∣ a*h+1) : a.Coprime y := by
  apply Nat.coprime_iff_gcd_eq_one.mpr
  apply Nat.dvd_one.mp
  have h₁ : a.gcd y ∣ a*h := dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
  have h₂ : a.gcd y ∣ a*h+1 := (Nat.gcd_dvd_right _ _).trans hd
  simpa using Nat.dvd_sub h₂ h₁

private theorem inverse_congruence_iff {a h y : ℕ} (hcop : a.Coprime y) :
    y ∣ a*h+1 ↔ (h:ZMod y)+(a:ZMod y)⁻¹=0 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  have hu := ZMod.coe_mul_inv_eq_one a hcop
  constructor
  · intro hh
    calc
      _ = (a:ZMod y)⁻¹ * ((a:ZMod y)*(h:ZMod y)+1) := by
        rw [mul_add, ← mul_assoc, mul_comm _ (a:ZMod y), hu, one_mul, mul_one]
      _ = _ := by rw [hh, mul_zero]
  · intro hh
    calc
      _ = (a:ZMod y)*((h:ZMod y)+(a:ZMod y)⁻¹) := by rw [mul_add,hu]
      _ = _ := by rw [hh,mul_zero]


theorem additive_indicator_full {a h y : ℕ} (hy : 0 < y) (hc : a.Coprime y) :
    (if y ∣ a*h+1 then (1:ℂ) else 0) =
      (∑ k ∈ range y, phase y k (h+inverseRepresentative a y)) / (y:ℂ) := by
  let _ : NeZero y := ⟨hy.ne'⟩
  have hz : ((h + inverseRepresentative a y : ℕ):ZMod y) =
      (h:ZMod y)+(a:ZMod y)⁻¹ := by simp [inverseRepresentative]
  simp_rw [phase_eq_char, hz]
  rw [sum_residue_range (fun k : ZMod y => ZMod.stdAddChar (k*((h:ZMod y)+(a:ZMod y)⁻¹))),
    sum_char_mul]
  by_cases h0 : y ∣ a*h+1
  · have hh := (inverse_congruence_iff hc).mp h0
    simp [h0, hh, show (y:ℂ) ≠ 0 by exact_mod_cast hy.ne']
  · have hh : (h:ZMod y)+(a:ZMod y)⁻¹ ≠ 0 := fun z => h0 ((inverse_congruence_iff hc).mpr z)
    simp [h0,hh]

private theorem inv_reduces {d y a : ℕ} [NeZero y] [NeZero d]
    (hd : d ∣ y) (hc : a.Coprime y) :
    ((inverseRepresentative a y:ℕ):ZMod d) = (a:ZMod d)⁻¹ := by
  let f : ZMod y →+* ZMod d := ZMod.castHom hd (ZMod d)
  have hx := congrArg f (ZMod.coe_mul_inv_eq_one a hc)
  have hz := congrArg f (ZMod.natCast_zmod_val ((a:ZMod y)⁻¹))
  simp only [map_mul, map_natCast, map_one] at hx
  simp only [map_natCast] at hz
  have hy := ZMod.coe_mul_inv_eq_one a (Nat.Coprime.coprime_dvd_right hd hc)
  calc
    _ = f ((a:ZMod y)⁻¹) := hz
    _ = (f ((a:ZMod y)⁻¹)) * ((a:ZMod d)*(a:ZMod d)⁻¹) := by rw [hy,mul_one]
    _ = ((a:ZMod d)*f ((a:ZMod y)⁻¹)) * (a:ZMod d)⁻¹ := by ring
    _ = _ := by rw [hx,one_mul]



theorem phase_inverse_reduces {d y a : ℕ} (hd : 0 < d) (hy : 0 < y)
    (hdy : d ∣ y) (hc : a.Coprime y) (k h : ℕ) :
    phase d k (h+inverseRepresentative a y) =
      phase d k (h+inverseRepresentative a d) := by
  let _ : NeZero d := ⟨hd.ne'⟩
  let _ : NeZero y := ⟨hy.ne'⟩
  rw [phase_eq_char, phase_eq_char, Nat.cast_add, Nat.cast_add, inv_reduces hdy hc]
  simp [inverseRepresentative]

private theorem sum_divisor_numerators {M : Type*} [AddCommMonoid M]
    {y : ℕ} (hy : 0 < y) (G : ℕ → M) :
    (∑ k ∈ range y, G k) =
      ∑ d ∈ y.divisors, ∑ l ∈ numerators d, G ((y/d)*l) := by
  let s : Finset (Σ _ : ℕ, ℕ) := y.divisors.sigma numerators
  let f (p : Σ _ : ℕ, ℕ) := (y/p.1)*p.2
  have hs : (∑ p ∈ s, G (f p)) = ∑ k ∈ range y, G k := by
    refine sum_bij (fun p _ => f p) ?_ ?_ ?_ (fun _ _ => rfl)
    · rintro ⟨d,k⟩ hp
      obtain ⟨hd,hk⟩ := mem_sigma.mp hp
      obtain ⟨hdy,_⟩ := Nat.mem_divisors.mp hd
      have hd0 : 0 < d := by
        apply Nat.pos_of_ne_zero
        intro hz
        exact hy.ne' (by simpa [hz] using hdy)
      have hgd : 0 < y/d := Nat.div_pos (Nat.le_of_dvd hy hdy) hd0
      have hkD : k < d := mem_range.mp (mem_filter.mp hk).1
      change f ⟨d,k⟩ ∈ range y
      apply mem_range.mpr
      change y/d*k < y
      calc _ < y/d*d := Nat.mul_lt_mul_of_pos_left hkD hgd
           _ = y := Nat.div_mul_cancel hdy
    · rintro ⟨d,k⟩ hp ⟨e,l⟩ hq h
      obtain ⟨hd,hk⟩ := mem_sigma.mp hp
      obtain ⟨he,hl⟩ := mem_sigma.mp hq
      have hdv := (Nat.mem_divisors.mp hd).1
      have hev := (Nat.mem_divisors.mp he).1
      have hdy : (y/d)*d=y := Nat.div_mul_cancel hdv
      have hey : (y/e)*e=y := Nat.div_mul_cancel hev
      have hgp : 0 < y/d := by
        have hdy0 : 0 < (y/d)*d := hdy.symm ▸ hy
        exact Nat.pos_of_ne_zero fun hz => by simp [hz] at hdy0
      have hgd : (y/d*k).gcd y = y/d := by
        conv_lhs => arg 2; rw [← hdy]
        rw [Nat.gcd_mul_left, (mem_filter.mp hk).2.gcd_eq_one, mul_one]
      have hge : (y/e*l).gcd y = y/e := by
        conv_lhs => arg 2; rw [← hey]
        rw [Nat.gcd_mul_left, (mem_filter.mp hl).2.gcd_eq_one, mul_one]
      change y/d*k=y/e*l at h
      have hgl : y/d=y/e := hgd.symm.trans ((congrArg (fun x : ℕ => x.gcd y) h).trans hge)
      have hde : d=e := Nat.eq_of_mul_eq_mul_left hgp (by rw [hdy,hgl,hey])
      have hkl : k=l := Nat.eq_of_mul_eq_mul_left hgp (by rw [hgl] at h ⊢; exact h)
      rw [hde,hkl]
    · intro k hk
      have hkY := mem_range.mp hk
      let g := k.gcd y
      let d := y/g
      let l := k/g
      have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hy
      have hdy : g*d=y := Nat.mul_div_cancel' (Nat.gcd_dvd_right k y)
      have hlk : g*l=k := Nat.mul_div_cancel' (Nat.gcd_dvd_left k y)
      have hd0 : 0 < d := by
        apply Nat.pos_of_ne_zero
        intro hz
        exact hy.ne' (by simpa [hz] using hdy.symm)
      have hdl : l < d := by
        by_contra! he
        have hh := Nat.mul_le_mul_left g he
        rw [hdy,hlk] at hh
        omega
      have hdv : d ∣ y := by rw [← hdy]; exact dvd_mul_left _ _
      have hq : y/d=g := by rw [← hdy, mul_comm, Nat.mul_div_cancel_left _ hd0]
      refine ⟨⟨d,l⟩, mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨hdv,hy.ne'⟩,
        mem_filter.mpr ⟨mem_range.mpr hdl, Nat.coprime_div_gcd_div_gcd hg⟩⟩, ?_⟩
      change y/d*l=k
      rw [hq,hlk]
  simpa only [s,f,sum_sigma] using hs.symm

private theorem phase_scale {y d : ℕ} (hy : 0 < y) (hd : d ∣ y) (k z : ℕ) :
    phase y ((y/d)*k) z = phase d k z := by
  have hq : (y:ℂ) = ((y/d:ℕ):ℂ)*(d:ℂ) := by exact_mod_cast (Nat.div_mul_cancel hd).symm
  have hy0 : (y:ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have hq0 : ((y/d:ℕ):ℂ) ≠ 0 := by intro h; rw [hq,h,zero_mul] at hy0; exact hy0 rfl
  have hd0 : (d:ℂ) ≠ 0 := by intro h; rw [hq,h,mul_zero] at hy0; exact hy0 rfl
  unfold phase
  rw [Nat.cast_mul]
  congr 1
  rw [hq]
  field_simp




theorem additive_indicator_reduced {a h y : ℕ} (hy : 0 < y) (hc : a.Coprime y) :
    (if y ∣ a*h+1 then (1:ℂ) else 0) =
      (∑ d ∈ y.divisors, ∑ k ∈ numerators d, phase d k (h+inverseRepresentative a d)) / (y:ℂ) := by
  calc
    _ = (∑ k ∈ range y, phase y k (h+inverseRepresentative a y)) / (y:ℂ) :=
      additive_indicator_full hy hc
    _ = (∑ d ∈ y.divisors, ∑ k ∈ numerators d, phase y ((y/d)*k) (h+inverseRepresentative a y))/(y:ℂ) :=
      congrArg (fun x : ℂ => x/(y:ℂ)) (sum_divisor_numerators hy (fun k => phase y k (h+inverseRepresentative a y)))
    _ = _ := by
      apply congrArg (fun x : ℂ => x/(y:ℂ))
      refine sum_congr rfl fun d hd => sum_congr rfl fun k _ => ?_
      have hdy := (Nat.mem_divisors.mp hd).1
      have hd0 : 0 < d := by
        apply Nat.pos_of_ne_zero
        intro hz
        exact hy.ne' (by simpa [hz] using hdy)
      exact (phase_scale hy hdy k _).trans (phase_inverse_reduces hd0 hy hdy hc k h)

private theorem divisors_eq_filter {y Q : ℕ} (hy : 0 < y) (hQ : y ≤ Q) :
    y.divisors = (Icc 1 Q).filter fun d => d ∣ y := by
  ext d
  simp only [Nat.mem_divisors, mem_filter, mem_Icc]
  constructor
  · rintro ⟨hd,_⟩
    have hd0 : 0 < d := by
      apply Nat.pos_of_ne_zero
      intro hz
      exact hy.ne' (by simpa [hz] using hd)
    exact ⟨⟨hd0,(Nat.le_of_dvd hy hd).trans hQ⟩,hd⟩
  · exact fun hh => ⟨hh.2,hy.ne'⟩



theorem weighted_indicator_reduced (a h Q : ℕ) (W : ℕ → ℂ) :
    (∑ y ∈ Icc 1 Q, W y * (if y ∣ a*h+1 then (1:ℂ) else 0)) =
      ∑ d ∈ Icc 1 Q, L5Coeff.regroupedWeight Q d a W *
        (∑ k ∈ numerators d, phase d k (h+inverseRepresentative a d)) := by
  let V (d : ℕ) := ∑ k ∈ numerators d, phase d k (h+inverseRepresentative a d)
  calc
    _ = ∑ y ∈ Icc 1 Q with a.Coprime y, W y*(if y ∣ a*h+1 then (1:ℂ) else 0) := by
      rw [sum_filter]
      refine sum_congr rfl fun y _ => ?_
      by_cases hc : a.Coprime y
      · simp [hc]
      · have hn : ¬ y ∣ a*h+1 := fun h => hc (coprime_of_dvd_mul_add_one h)
        simp [hc,hn]
    _ = ∑ y ∈ Icc 1 Q with a.Coprime y, (W y/(y:ℂ)) *
        (∑ d ∈ Icc 1 Q with d ∣ y, V d) := by
      refine sum_congr rfl fun y hy => ?_
      obtain ⟨hy0,hyQ⟩ := mem_Icc.mp (mem_filter.mp hy).1
      rw [additive_indicator_reduced hy0 (mem_filter.mp hy).2, divisors_eq_filter hy0 hyQ]
      simp only [V,div_eq_mul_inv]
      ring
    _ = _ := L5Coeff.weighted_denominator_regroup Q a W V

private theorem weight_zero_of_noncoprime {Q d a : ℕ} (W : ℕ → ℂ) (ha : ¬ a.Coprime d) :
    L5Coeff.regroupedWeight Q d a W = 0 := by
  unfold L5Coeff.regroupedWeight
  refine sum_eq_zero fun y hy => False.elim ?_
  obtain ⟨_,hd,hc⟩ := mem_filter.mp hy
  exact ha (Nat.Coprime.coprime_dvd_right hd hc)




theorem weighted_indicator_bilinear (S T : Finset ℕ) (Q : ℕ)
    (ξ W w : ℕ → ℂ) :
    (∑ a ∈ S, ∑ h ∈ T, ξ a * w h *
      (∑ y ∈ Icc 1 Q, W y * (if y ∣ a*h+1 then (1:ℂ) else 0))) =
      ∑ d ∈ Icc 1 Q, ∑ k ∈ numerators d,
        (∑ a ∈ S with a.Coprime d, ξ a * L5Coeff.regroupedWeight Q d a W *
          phase d k (inverseRepresentative a d)) *
        (∑ h ∈ T, w h * phase d k h) := by
  let P : Finset (Σ _ : ℕ, ℕ) := (Icc 1 Q).sigma numerators
  let x (p : Σ _ : ℕ, ℕ) (a : ℕ) :=
    ξ a * L5Coeff.regroupedWeight Q p.1 a W * phase p.1 p.2 (inverseRepresentative a p.1)
  let v (p : Σ _ : ℕ, ℕ) (h : ℕ) := w h * phase p.1 p.2 h
  calc
    _ = ∑ a ∈ S, ∑ h ∈ T, ∑ p ∈ P, x p a * v p h := by
      refine sum_congr rfl fun a _ => sum_congr rfl fun h _ => ?_
      rw [weighted_indicator_reduced]
      simp only [P,sum_sigma,mul_sum]
      refine sum_congr rfl fun d _ => sum_congr rfl fun k _ => ?_
      simp only [x,v]
      rw [phase_argument_add]
      ring
    _ = ∑ p ∈ P, ∑ a ∈ S, ∑ h ∈ T, x p a * v p h := by
      conv_lhs => enter [2,a]; rw [sum_comm (s := T) (t := P)]
      rw [sum_comm (s := S) (t := P)]
    _ = ∑ p ∈ P, (∑ a ∈ S with a.Coprime p.1, x p a) * (∑ h ∈ T, v p h) := by
      refine sum_congr rfl fun p _ => ?_
      simp only [← mul_sum]
      rw [← sum_mul]
      congr 1
      rw [sum_filter]
      exact sum_congr rfl fun a _ => by
        by_cases ha : a.Coprime p.1
        · simp [ha]
        · simp [ha,x,weight_zero_of_noncoprime W ha]
    _ = _ := by simp only [P,sum_sigma,x,v]

end SmoothPred.L5Indicator
end

end


section
namespace SmoothPred

noncomputable section

open scoped BigOperators


theorem addPhase_rational_mul_eq_residue {r m s : ℕ} (hr : 0 < r)
    (hs : m % r = s) (b : ℤ) (n : ℕ) :
    addPhase ((b : ℝ) / (r : ℝ) * (m : ℝ) * (n : ℝ)) =
      addPhase ((b : ℝ) / (r : ℝ) * (s : ℝ) * (n : ℝ)) := by
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hr)
  have hm : (m : ℝ) = (s : ℝ) + (r : ℝ) * ((m / r : ℕ) : ℝ) := by
    have hmNat := Nat.mod_add_div m r
    rw [hs] at hmNat
    exact_mod_cast hmNat.symm
  calc
    _ = addPhase ((b : ℝ) / (r : ℝ) * ((s : ℝ) + (r : ℝ) * ((m / r : ℕ) : ℝ)) *
        (n : ℝ)) := by rw [← hm]
    _ = addPhase ((b : ℝ) / (r : ℝ) * (s : ℝ) * (n : ℝ) +
        ((b * ((m / r : ℕ) : ℤ) * (n : ℤ) : ℤ) : ℝ)) := by
      congr 1
      simp only [Int.cast_mul, Int.cast_natCast]
      field_simp [hr']
    _ = _ := addPhase_add_int _ _

theorem addPhase_major_mul_eq_residue {r m s : ℕ} (hr : 0 < r)
    (hs : m % r = s) (b : ℤ) (δ : ℝ) (n : ℕ) :
    addPhase (((b : ℝ) / (r : ℝ) + δ) * (m : ℝ) * (n : ℝ)) =
      addPhase ((b : ℝ) / (r : ℝ) * (s : ℝ) * (n : ℝ)) *
        addPhase (δ * (m : ℝ) * (n : ℝ)) := by
  rw [add_mul, add_mul, addPhase_add, addPhase_rational_mul_eq_residue hr hs]


def majorResidueTwist (b : ℤ) (r s : ℕ) (β : ℕ → ℂ) (n : ℕ) : ℂ :=
  β n * addPhase ((b : ℝ) / (r : ℝ) * (s : ℝ) * (n : ℝ))

@[simp] theorem norm_majorResidueTwist (b : ℤ) (r s : ℕ) (β : ℕ → ℂ) (n : ℕ) :
    ‖majorResidueTwist b r s β n‖ = ‖β n‖ := by
  simp [majorResidueTwist]

theorem majorResidueTwist_eq_zero {b : ℤ} {r s n : ℕ} {β : ℕ → ℂ} (hn : β n = 0) :
    majorResidueTwist b r s β n = 0 := by
  simp [majorResidueTwist, hn]


theorem sum_major_mul_eq_sum_residue {r : ℕ} (hr : 0 < r) (b : ℤ) (δ : ℝ)
    (M N : Finset ℕ) (α β : ℕ → ℂ) (F : ℕ → ℕ → ℂ) :
    (∑ m ∈ M, α m * ∑ n ∈ N,
      β n * F m n * addPhase (((b : ℝ) / (r : ℝ) + δ) * (m : ℝ) * (n : ℝ))) =
      ∑ s ∈ Finset.range r, ∑ m ∈ M.filter (fun m => m % r = s),
        α m * ∑ n ∈ N,
          majorResidueTwist b r s β n * F m n * addPhase (δ * (m : ℝ) * (n : ℝ)) := by
  classical
  calc
    _ = ∑ s ∈ Finset.range r, ∑ m ∈ M.filter (fun m => m % r = s),
        α m * ∑ n ∈ N,
          β n * F m n * addPhase (((b : ℝ) / (r : ℝ) + δ) * (m : ℝ) * (n : ℝ)) :=
      (Finset.sum_fiberwise_of_maps_to (s := M) (t := Finset.range r) (g := fun m => m % r)
        (fun m _ => Finset.mem_range.mpr (Nat.mod_lt m hr)) _).symm
    _ = _ := by
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun m hm => ?_
      apply congrArg (fun z : ℂ => α m * z)
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [addPhase_major_mul_eq_residue hr (Finset.mem_filter.mp hm).2, majorResidueTwist]
      ring


theorem norm_sum_major_mul_le_sum_residue {r : ℕ} (hr : 0 < r) (b : ℤ) (δ : ℝ)
    (M N : Finset ℕ) (α β : ℕ → ℂ) (F : ℕ → ℕ → ℂ) (B : ℕ → ℝ)
    (hB : ∀ s ∈ Finset.range r,
      ‖∑ m ∈ M.filter (fun m => m % r = s), α m * ∑ n ∈ N,
        majorResidueTwist b r s β n * F m n * addPhase (δ * (m : ℝ) * (n : ℝ))‖ ≤ B s) :
    ‖∑ m ∈ M, α m * ∑ n ∈ N,
      β n * F m n * addPhase (((b : ℝ) / (r : ℝ) + δ) * (m : ℝ) * (n : ℝ))‖ ≤
      ∑ s ∈ Finset.range r, B s := by
  rw [sum_major_mul_eq_sum_residue hr]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum hB)


theorem norm_sum_major_mul_le_card_mul {r : ℕ} (hr : 0 < r) (b : ℤ) (δ : ℝ)
    (M N : Finset ℕ) (α β : ℕ → ℂ) (F : ℕ → ℕ → ℂ) (B : ℝ)
    (hB : ∀ s ∈ Finset.range r,
      ‖∑ m ∈ M.filter (fun m => m % r = s), α m * ∑ n ∈ N,
        majorResidueTwist b r s β n * F m n * addPhase (δ * (m : ℝ) * (n : ℝ))‖ ≤ B) :
    ‖∑ m ∈ M, α m * ∑ n ∈ N,
      β n * F m n * addPhase (((b : ℝ) / (r : ℝ) + δ) * (m : ℝ) * (n : ℝ))‖ ≤
      (r : ℝ) * B := by
  simpa [Finset.sum_const, nsmul_eq_mul] using
    norm_sum_major_mul_le_sum_residue hr b δ M N α β F (fun _ => B) hB


theorem addPhase_major_marked_mul {r A s q m n : ℕ} (hr : 0 < r)
    (hs : A % r = s) (hprod : m * n = A * q + 1) (b : ℤ) (δ : ℝ) :
    addPhase (((b : ℝ) / (r : ℝ) + δ) * ((m * n : ℕ) : ℝ)) =
      addPhase ((b : ℝ) / (r : ℝ)) *
        addPhase ((b : ℝ) / (r : ℝ) * (s : ℝ) * (q : ℝ)) *
          addPhase (δ * ((m * n : ℕ) : ℝ)) := by
  rw [add_mul, addPhase_add]
  congr 1
  calc
    _ = addPhase ((b : ℝ) / (r : ℝ) +
        (b : ℝ) / (r : ℝ) * (A : ℝ) * (q : ℝ)) := by
      congr 1
      rw [hprod]
      push_cast
      ring
    _ = _ := by rw [addPhase_add, addPhase_rational_mul_eq_residue hr hs]

end

end SmoothPred

end


section
namespace SmoothPred.L5Box
open Filter Finset L5Indicator L5LargeDenominator DivisorEnvelope
open scoped BigOperators Classical

def pairs (Q : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 Q).biUnion (fun d => (numerators d).image (fun k => (k,d)))

theorem pairs_reduced {Q : ℕ} {p : ℕ × ℕ} (hp : p ∈ pairs Q) : Farey.Reduced Q p := by
  obtain ⟨d,hd,he⟩ := mem_biUnion.mp hp
  obtain ⟨k,hk,rfl⟩ := mem_image.mp he
  exact ⟨(mem_Icc.mp hd).1,(mem_Icc.mp hd).2,
    mem_range.mp (mem_filter.mp hk).1,(mem_filter.mp hk).2.symm⟩

theorem pairs_sum (Q : ℕ) (f : ℕ × ℕ → ℂ) :
    ∑ p ∈ pairs Q, f p = ∑ d ∈ Icc 1 Q, ∑ k ∈ numerators d, f (k,d) := by
  unfold pairs
  rw [sum_biUnion]
  · exact sum_congr rfl fun d _ => sum_image fun _ _ _ _ he => (Prod.mk.inj he).1
  · intro a _ b _ hab
    apply disjoint_left.mpr
    intro p hp hq
    obtain ⟨k,_,rfl⟩ := mem_image.mp hp
    obtain ⟨l,_,he⟩ := mem_image.mp hq
    exact hab (Prod.mk.inj he).2.symm

theorem small_pairs_card (Q D : ℕ) :
    ((pairs Q).filter fun p => p.2 ≤ D).card ≤ D^2 := by
  have hs : ((pairs Q).filter fun p => p.2 ≤ D) ⊆ range D ×ˢ Icc 1 D := by
    intro p hp
    obtain ⟨hp,hD⟩ := mem_filter.mp hp
    have h := pairs_reduced hp
    exact mem_product.mpr ⟨mem_range.mpr (h.2.2.1.trans_le hD),mem_Icc.mpr ⟨h.1,hD⟩⟩
  refine (card_le_card hs).trans ?_
  rw [card_product, card_range, Nat.card_Icc, pow_two]
  simp

theorem phase_D5 (d k n : ℕ) :
    phase d k n = D5.e (Farey.frac (k,d) * n) := by
  unfold phase D5.e Farey.frac
  congr 1
  push_cast
  ring

theorem phase_periodic (d k n : ℕ) (hd : 0 < d) :
    phase d k (n % d) = phase d k n := by
  have : NeZero d := ⟨hd.ne'⟩
  rw [phase_eq_char, phase_eq_char, ZMod.natCast_mod]

theorem phase_norm (d k n : ℕ) : ‖phase d k n‖ = 1 := by rw [phase_D5, D5.e_norm]

noncomputable def packet (S : Finset ℕ) (Q L R : ℕ) (ξ W w : ℕ → ℂ)
    (p : ℕ × ℕ) : ℂ :=
  groupedCoeff S Q ξ W p * ∑ h ∈ Ioc L R, w h * phase p.2 p.1 h

theorem box_decomp (S : Finset ℕ) (Q L R : ℕ) (ξ W w : ℕ → ℂ) :
    (∑ a ∈ S, ∑ h ∈ Ioc L R, ξ a * w h *
      (∑ y ∈ Icc 1 Q, W y * (if y ∣ a*h+1 then (1:ℂ) else 0))) =
    ∑ p ∈ pairs Q, packet S Q L R ξ W w p := by
  rw [weighted_indicator_bilinear, pairs_sum]
  rfl

theorem groupedCoeff_crude (S : Finset ℕ) (Q j : ℕ) (ξ W : ℕ → ℂ)
    (hξ : ∀ a ∈ S, ‖ξ a‖ ≤ 1) (C : ℝ) (hC : 0 ≤ C)
    (hW : ∀ y ∈ Icc 1 Q, ‖W y‖ ≤ C*(tau j y:ℝ)) (p : ℕ × ℕ) :
    ‖groupedCoeff S Q ξ W p‖ ≤ (S.card:ℝ) * (C*(DivisorEnvelope.harmonic Q)^j) := by
  have hh : 0 ≤ DivisorEnvelope.harmonic Q := sum_nonneg fun _ _ => by positivity
  have hb (a : ℕ) : ‖L5Coeff.regroupedWeight Q p.2 a W‖ ≤ C * DivisorEnvelope.harmonic Q ^ j := by
    refine (norm_sum_le _ _).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (tau_harmonic_bound j Q) hC)
    unfold tauHarmonic
    rw [mul_sum]
    refine le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun i _ _ => norm_nonneg (W i / (i:ℂ)))) ?_
    apply sum_le_sum
    intro y hy
    rw [norm_div, Complex.norm_natCast, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hW y hy) (by positivity)
  unfold groupedCoeff
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (sum_le_card_nsmul _ _ (C*DivisorEnvelope.harmonic Q ^ j) ?_) ?_
  · intro a ha
    change ‖ξ a * L5Coeff.regroupedWeight Q p.2 a W * phase p.2 p.1 (inverseRepresentative a p.2)‖ ≤ _
    rw [norm_mul, phase_norm, mul_one, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hξ a (mem_filter.mp ha).1)).trans (hb a)
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le _ _)) (by positivity)

theorem packet_shift (p : ℕ × ℕ) (w : ℕ → ℂ) (L R H : ℕ) (hRH : R ≤ H) :
    (∑ h ∈ Ioc L R, w h * phase p.2 p.1 h) =
      ∑ n ∈ range H, (if n+1 ∈ Ioc L R then w (n+1) else 0) *
        D5.e (Farey.frac p * (1+n:ℕ)) := by
  have hi : Ioc L R ⊆ Ico 1 (H+1) := by
    intro n hn
    have := mem_Ioc.mp hn
    exact mem_Ico.mpr ⟨by omega, by omega⟩
  have hi' : ((Ico 1 (H+1)).filter (fun n => n ∈ Ioc L R)) = Ioc L R :=
    by ext n; simp only [mem_filter]; exact and_iff_right_of_imp (fun hn => hi hn)
  conv_lhs => rw [← hi', sum_filter, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  apply sum_congr rfl
  intro n hn
  rw [Nat.add_comm 1, phase_D5]
  by_cases he : n+1 ∈ Ioc L R <;> simp only [he, ite_true, ite_false, zero_mul]

theorem large_packets (S : Finset ℕ) (Q D A j L R H : ℕ) (hQ : 0 < Q) (hD : 0 < D)
    (hS : S ⊆ Ico A (A+A)) (hRH : R ≤ H)
    (ξ W w : ℕ → ℂ) (hξ : ∀ a ∈ S, ‖ξ a‖ ≤ 1) (C : ℝ) (hC : 0 ≤ C)
    (hW : ∀ y ∈ Icc 1 Q, ‖W y‖ ≤ C*(tau j y:ℝ)) (U : ℝ) (hU : 0 ≤ U)
    (hw : ∀ h ∈ Ioc L R, ‖w h‖ ≤ U) (hH : (Q:ℝ)^2*(1+2*Real.log Q) ≤ H) :
    ‖∑ p ∈ (pairs Q).filter (fun p => ¬ p.2 ≤ D), packet S Q L R ξ W w p‖^2 ≤
      ((C*(DivisorEnvelope.harmonic Q)^j)^2*((A:ℝ)+(A:ℝ)^2/D) * (DivisorEnvelope.harmonic Q)^(j*j)) *
        (2 * (H:ℝ)^2 * U^2) := by
  let W' (n : ℕ) := if n+1 ∈ Ioc L R then w (n+1) else 0
  have hw' (n : ℕ) (_ : n < H) : ‖W' n‖ ≤ U := by
    unfold W'
    split
    · exact hw _ ‹_›
    · simpa using hU
  have hP (p : ℕ × ℕ) (hp : p ∈ (pairs Q).filter (fun p => ¬ p.2 ≤ D)) :=
    pairs_reduced (mem_filter.mp hp).1
  have h := l5_large_denominator_pointwise S _ Q D A A j 1 H hQ hD hS hP
    (fun p hp => lt_of_not_ge (mem_filter.mp hp).2) ξ W hξ C hC hW W' U hw' hH
  have heq : (∑ p ∈ (pairs Q).filter (fun p => ¬ p.2 ≤ D), packet S Q L R ξ W w p) =
      ∑ p ∈ (pairs Q).filter (fun p => ¬ p.2 ≤ D), groupedCoeff S Q ξ W p *
      (∑ n ∈ range H, W' n * D5.e (Farey.frac p * (1+n:ℕ))) :=
    sum_congr rfl (fun p _ => congrArg (fun z => groupedCoeff S Q ξ W p * z)
      (packet_shift p w L R H hRH))
  rw [heq]
  exact h
end SmoothPred.L5Box

end


section
namespace SmoothPred.L5Box
open Filter Finset L5Indicator L5LargeDenominator DivisorEnvelope
open scoped BigOperators Classical

theorem small_packets (S : Finset ℕ) (Q D A j L R : ℕ)
    (hS : S ⊆ Ico A (A+A)) (ξ W w : ℕ → ℂ) (hξ : ∀ a ∈ S, ‖ξ a‖ ≤ 1)
    (C : ℝ) (hC : 0 ≤ C) (hW : ∀ y ∈ Icc 1 Q, ‖W y‖ ≤ C*(tau j y:ℝ))
    (U : ℝ) (hU : 0 ≤ U)
    (hw : ∀ d : ℕ, 0 < d → d ≤ D → ∀ k : ℕ, ‖∑ h ∈ Ioc L R, w h * phase d k h‖ ≤ U) :
    ‖∑ p ∈ (pairs Q).filter (fun p => p.2 ≤ D), packet S Q L R ξ W w p‖ ≤
      (D:ℝ)^2 * ((A:ℝ) * (C*DivisorEnvelope.harmonic Q^j) * U) := by
  have hh : 0 ≤ DivisorEnvelope.harmonic Q := sum_nonneg fun _ _ => by positivity
  have hA : S.card ≤ A := by simpa using (card_le_card hS)
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_card_nsmul _ _ ((A:ℝ) * (C*DivisorEnvelope.harmonic Q^j) * U) ?_).trans ?_
  · intro p hp
    obtain ⟨hp,hD⟩ := mem_filter.mp hp
    unfold packet
    rw [norm_mul]
    apply mul_le_mul _ (hw _ (pairs_reduced hp).1 hD _) (norm_nonneg _) (by positivity)
    exact (groupedCoeff_crude S Q j ξ W hξ C hC hW p).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hA) (by positivity))
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast small_pairs_card Q D) (by positivity)

noncomputable def cost (W : ℕ → ℂ) (L R : ℕ) : ℝ :=
   ‖W R‖ + ∑ h ∈ Ioc L (R-1), ‖W (h+1) - W h‖

theorem cost_nonneg (W : ℕ → ℂ) (L R : ℕ) : 0 ≤ cost W L R := by unfold cost; positivity

noncomputable def longWeight (Y : ℕ) (η v : ℝ) (B : ℕ → Finset ℕ)
    (I T : Finset ℕ) (m : ℕ) (θ g : ℕ → ℂ) (h : ℕ) :=
  g h * (θ (h % m) * markedMellinWeight Y η v B I T h)

theorem eventually_longWeight_packets {κ η P : ℝ} (hκ : 0 < κ) (hκ₁ : κ < 1)
    (hη : 0 < η) (hP : 0 ≤ P) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop, ∀ (Y : ℕ), x ≤ Y →
      ∀ (I T : Finset ℕ), I ⊆ range N → T ⊆ I →
      ∀ (L R H m D : ℕ), L < R → R ≤ H → H ≤ Y → (Y:ℝ)^(1-η/5) ≤ H →
      0 < m → (m*D)^2 ≤ Y → ∀ v : ℝ, |v| ≤ (Y:ℝ)^(η/5) →
      ∀ θ : ℕ → ℂ, (∀ a ∈ range m, ‖θ a‖ ≤ 1) → ∀ g : ℕ → ℂ,
      ∀ d : ℕ, 0 < d → d ≤ D → ∀ k : ℕ,
      ‖∑ h ∈ Ioc L R, longWeight Y η v (localBands κ x) I T m θ g h * phase d k h‖ ≤
        ((m:ℝ)*D) * (C * ((H:ℝ) / Real.log (x:ℝ) ^ P)) * cost g L R := by
  obtain ⟨C,hC,hc⟩ := eventually_lowMellin_periodic_abel hκ hκ₁ hη hP N
  refine ⟨C,hC,?_⟩
  filter_upwards [hc, eventually_gt_atTop (1:ℕ)] with x hx hx1 Y hxY I T hI hT
    L R H m D hLR hRH hHY hH hm hmY v hv θ hθ g d hd hdD k
  have hlog : 0 < Real.log (x:ℝ) := Real.log_pos (by exact_mod_cast hx1)
  let θ' (a : ℕ) := θ (a % m) * phase d k (a % d)
  have hθ' (a : ℕ) (_ : a ∈ range (m*d)) : ‖θ' a‖ ≤ 1 := by
    unfold θ'
    rw [norm_mul, phase_norm, mul_one]
    exact hθ _ (mem_range.mpr (Nat.mod_lt a hm))
  have hmd : (m*d)^2 ≤ Y := (Nat.pow_le_pow_left (Nat.mul_le_mul_left m hdD) 2).trans hmY
  have hp := hx Y hxY I T hI hT L R H (m*d) hLR hRH hHY hH (Nat.mul_pos hm hd)
    hmd v hv θ' hθ' g
  refine le_trans (le_of_eq (congrArg norm (sum_congr rfl ?_))) (hp.trans ?_)
  · intro h _
    unfold longWeight θ'
    rw [Nat.mod_mul_right_mod, Nat.mod_mul_left_mod, phase_periodic d k h hd]
    ring
  · unfold cost
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast Nat.mul_le_mul_left m hdD

end SmoothPred.L5Box

end


section
namespace SmoothPred.L5Box
open Filter Finset L5Indicator L5LargeDenominator DivisorEnvelope
open scoped BigOperators Classical

def cutoffPower (j P : ℕ) := 6 + 2*j + j*j + 2*P
def packetPower (j P : ℕ) := 3*cutoffPower j P + 3 + j + P

theorem large_budget {B A H D U z : ℝ} {j P : ℕ}
    (hB : 1 ≤ B) (hA : 0 ≤ A) (hH : 0 ≤ H) (hD : B^cutoffPower j P ≤ D)
    (hDA : D ≤ A) (hU : 0 ≤ U) (hUB : U ≤ B)
    (hz : z^2 ≤ ((B*U^j)^2*(A+A^2/D)*U^(j*j)) * (2*H^2*(B*B)^2)) :
    z ≤ 2 * (A * H / B^P) := by
  have hb := zero_lt_one.trans_le hB
  have hd := (pow_pos hb _).trans_le hD
  have ha : A ≤ A^2/D := by
    rw [le_div_iff₀ hd, pow_two]
    exact mul_le_mul_of_nonneg_left hDA hA
  have hh : 0 ≤ 2*(A*H/B^P) := by positivity
  have hstep : z^2 ≤ ((B*B^j)^2*(2*(A^2/D))*B^(j*j)) * (2*H^2*(B*B)^2) := by
    refine hz.trans ?_
    gcongr
    linarith only [ha]
  apply le_of_sq_le_sq _ hh
  refine hstep.trans ?_
  calc
    _ = (4*A^2*H^2*B^cutoffPower j P)/(D*(B^P)^2) := by
      unfold cutoffPower
      rw [pow_add, pow_add, pow_add, mul_comm 2 j, pow_mul, mul_comm 2 P, pow_mul]
      field_simp
      ring
    _ ≤ (4*A^2*H^2*D)/(D*(B^P)^2) := by gcongr
    _ = _ := by field_simp; ring

theorem small_budget {B A H D U m V C : ℝ} {j P : ℕ}
    (hB : 1 ≤ B) (hA : 0 ≤ A) (hH : 0 ≤ H) (hD : 0 ≤ D)
    (hd : D ≤ 2 * B^cutoffPower j P) (hU : 0 ≤ U) (hUB : U ≤ B)
    (hm : 0 ≤ m) (hmB : m ≤ B) (hV : 0 ≤ V) (hVB : V ≤ B) (hC : 0 ≤ C) :
    D^2 * (A * (B*U^j) * (m*D*(C*(H/B^packetPower j P))*V)) ≤
      (8*C) * (A * H / B^P) := by
  have hb := zero_lt_one.trans_le hB
  calc
    _ ≤ (2*B^cutoffPower j P)^2 *
      (A * (B*B^j) * (B*(2*B^cutoffPower j P)*(C*(H/B^packetPower j P))*B)) := by gcongr
    _ = _ := by
      unfold packetPower
      rw [pow_add, pow_add, pow_add, mul_comm 3 (cutoffPower j P), pow_mul]
      field_simp
      ring

theorem marked_weight_norm (Y : ℕ) (η v : ℝ) (B : ℕ → Finset ℕ)
    (I T : Finset ℕ) (m : ℕ) (θ g : ℕ → ℂ) {h : ℕ} {U : ℝ}
    (hm : 0 < m) (hh : 1 ≤ h) (hY : h ≤ Y)
    (hθ : ∀ a ∈ range m, ‖θ a‖ ≤ 1) (hg : ‖g h‖ ≤ U) (hc : 1 + |CI Y η| ≤ U) :
    ‖longWeight Y η v B I T m θ g h‖ ≤ U*U := by
  have hu := (norm_nonneg _).trans hg
  unfold longWeight
  rw [norm_mul, norm_mul]
  apply mul_le_mul hg _ (by positivity) hu
  refine (mul_le_of_le_one_left (norm_nonneg _) (hθ _ (mem_range.mpr (Nat.mod_lt h hm)))).trans ?_
  unfold markedMellinWeight
  rw [norm_mul, norm_mul, L5.mellinPhase_norm, one_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, mul_comm, ← abs_mul]
  exact (abs_markingWeight_mul_centered_le B I T hh hY η).trans hc

theorem eventually_box_scalars {s : ℝ} (hs : 2 ≤ s) (j P : ℕ) (η : ℝ) :
    ∀ᶠ x : ℕ in atTop, ∀ Y : ℕ, x ≤ Y →
      let B := Real.log (x:ℝ) ^ s
      1 ≤ B ∧ 1 + |CI Y η| ≤ B ∧ (B * (2*B^cutoffPower j P))^2 ≤ (Y:ℝ) ∧
      ∀ Q : ℕ, Q ≤ x → DivisorEnvelope.harmonic Q ≤ B := by
  obtain ⟨C, _, hC⟩ := center_factor_bounded η
  have hs0 : 0 < s := by linarith
  let d := cutoffPower j P
  have ht : Tendsto (fun x : ℕ => Real.log (x:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsmall := (isLittleO_log_rpow_rpow_atTop ((s+s*(d:ℝ))*((2:ℕ):ℝ))
    (show (0:ℝ)<1 by norm_num)).bound (show (0:ℝ)<1/4 by norm_num)
  filter_upwards [eventually_ge_atTop (4:ℕ), ht.eventually_ge_atTop 2,
    (tendsto_rpow_atTop hs0 |>.comp ht).eventually_ge_atTop C,
    tendsto_natCast_atTop_atTop.eventually hsmall] with x hx hl hc hp Y hxY
  let L := Real.log (x:ℝ)
  have hl' : 2 ≤ L := hl
  have h0 : 0 < L := by linarith
  have h1 : 1 ≤ L := by linarith
  refine ⟨Real.one_le_rpow h1 hs0.le, (hC Y (hx.trans hxY)).trans hc, ?_, ?_⟩
  · change ‖L^((s+s*(d:ℝ))*((2:ℕ):ℝ))‖ ≤ 1/4 * ‖(x:ℝ)^(1:ℝ)‖ at hp
    rw [Real.norm_of_nonneg (Real.rpow_nonneg h0.le _), Real.rpow_one,
      Real.norm_of_nonneg (Nat.cast_nonneg _), Real.rpow_mul_natCast h0.le,
      Real.rpow_add h0, Real.rpow_mul_natCast h0.le] at hp
    change (L^s * (2*(L^s)^d))^2 ≤ (Y:ℝ)
    have hxy : (x:ℝ) ≤ Y := by exact_mod_cast hxY
    linarith only [hp,hxy]
  · intro Q hQ
    have hlog : Real.log Q ≤ L := by
      rcases Nat.eq_zero_or_pos Q with rfl|hq
      · simpa using h0.le
      exact Real.log_le_log (by positivity) (by exact_mod_cast hQ)
    refine (D8.harmonic_bound Q).trans (le_trans ?_ (Real.rpow_le_rpow_of_exponent_le h1 hs))
    rw [Real.rpow_two]
    nlinarith only [hlog,hl']

end SmoothPred.L5Box

end


section
namespace SmoothPred.L5Box
open Filter Finset L5Indicator L5LargeDenominator DivisorEnvelope
open scoped BigOperators Classical

noncomputable def typeIBox (S : Finset ℕ) (Q L R : ℕ) (ξ W w : ℕ → ℂ) : ℂ :=
  ∑ a ∈ S, ∑ h ∈ Ioc L R, ξ a * w h *
      (∑ y ∈ Icc 1 Q, W y * (if y ∣ a*h+1 then (1:ℂ) else 0))

theorem box_from_packets (S : Finset ℕ) (Q A j P L R H m : ℕ)
    (hQ : 0 < Q) (hS : S ⊆ Ico A (A+A)) (hRH : R ≤ H)
    (ξ W w : ℕ → ℂ) (hξ : ∀ a ∈ S, ‖ξ a‖ ≤ 1) (B C : ℝ) (hB : 1 ≤ B) (hC : 0 ≤ C)
    (hW : ∀ y ∈ Icc 1 Q, ‖W y‖ ≤ B*(tau j y:ℝ)) (hw : ∀ h ∈ Ioc L R, ‖w h‖ ≤ B*B)
    (hH : (Q:ℝ)^2*(1+2*Real.log Q) ≤ H) (hh : DivisorEnvelope.harmonic Q ≤ B)
    (hm : (m:ℝ) ≤ B) (hA : 2*B^cutoffPower j P ≤ A)
    (hpacket : ∀ D : ℕ, (D:ℝ) ≤ 2*B^cutoffPower j P →
      ∀ d : ℕ, 0 < d → d ≤ D → ∀ k : ℕ,
      ‖∑ h ∈ Ioc L R, w h * phase d k h‖ ≤
        ((m:ℝ)*D) * (C * ((H:ℝ) / B^packetPower j P)) * B) :
    ‖typeIBox S Q L R ξ W w‖ ≤ (8*C+2) * ((A:ℝ)*H/B^P) := by
  let D := ⌈B^cutoffPower j P⌉₊
  have hb := zero_lt_one.trans_le hB
  have hd : B^cutoffPower j P ≤ (D:ℝ) := Nat.le_ceil _
  have hD : 0 < D := Nat.ceil_pos.mpr (by positivity)
  have hd' : (D:ℝ) ≤ 2*B^cutoffPower j P := by
    have hh' := Nat.ceil_lt_add_one (show 0 ≤ B^cutoffPower j P by positivity)
    unfold D
    linarith only [hh',one_le_pow₀ hB (n := cutoffPower j P)]
  have hh0 : 0 ≤ DivisorEnvelope.harmonic Q := sum_nonneg fun _ _ => by positivity
  unfold typeIBox
  rw [box_decomp, ← sum_filter_add_sum_filter_not (pairs Q) (fun p => p.2 ≤ D), add_mul (8*C) 2]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (small_packets S Q D A j L R hS ξ W w hξ B hb.le hW _ (by positivity)
      (hpacket D hd')).trans (small_budget hB (by positivity) (by positivity) (by positivity)
        hd' hh0 hh (by positivity) hm hb.le le_rfl hC)
  · exact large_budget hB (by positivity) (by positivity) hd (hd'.trans hA) hh0 hh
      (large_packets S Q D A j L R H hQ hD hS hRH ξ W w hξ B hb.le hW
        (B*B) (by positivity) hw hH)



theorem eventually_actual_typeI_box {κ η s : ℝ} (hκ : 0 < κ) (hκ₁ : κ < 1)
    (hη : 0 < η) (hs : 2 ≤ s) (N j P : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ x : ℕ in atTop, ∀ (Y : ℕ), x ≤ Y →
      let B := Real.log (x:ℝ)^s
      ∀ (I T : Finset ℕ), I ⊆ range N → T ⊆ I →
      ∀ (L R H m A Q : ℕ), L < R → R ≤ H → H ≤ Y → (Y:ℝ)^(1-η/5) ≤ H →
      0 < m → (m:ℝ) ≤ B → 2*B^cutoffPower j P ≤ A →
      0 < Q → Q ≤ x → (Q:ℝ)^2*(1+2*Real.log Q) ≤ H →
      ∀ v : ℝ, |v| ≤ (Y:ℝ)^(η/5) →
      ∀ (S : Finset ℕ), S ⊆ Ico A (A+A) → ∀ (ξ W θ g : ℕ → ℂ),
      (∀ a ∈ S, ‖ξ a‖ ≤ 1) → (∀ y ∈ Icc 1 Q, ‖W y‖ ≤ B*(tau j y:ℝ)) →
      (∀ a ∈ range m, ‖θ a‖ ≤ 1) → (∀ h ∈ Ioc L R, ‖g h‖ ≤ B) → cost g L R ≤ B →
      ‖typeIBox S Q L R ξ W (longWeight Y η v (localBands κ x) I T m θ g)‖ ≤
        K * ((A:ℝ)*H/B^P) := by
  have hs0 : 0 < s := by linarith
  obtain ⟨C,hC,hc⟩ := eventually_longWeight_packets hκ hκ₁ hη
    (show 0 ≤ s*(packetPower j P : ℝ) by positivity) N
  refine ⟨8*C+2, by positivity, ?_⟩
  filter_upwards [hc, eventually_box_scalars hs j P η, eventually_gt_atTop (1:ℕ)]
    with x hx hb hx1 Y hxY
  let B := Real.log (x:ℝ)^s
  obtain ⟨hB,hCI,hY,hh⟩ := hb Y hxY
  have hl : 0 < Real.log (x:ℝ) := Real.log_pos (by exact_mod_cast hx1)
  have hb0 : 0 < B := zero_lt_one.trans_le hB
  intro B' I T hI hT L R H m A Q hLR hRH hHY hH hm hmB hA hQ hQx hQH v hv S hS
    ξ W θ g hξ hW hθ hg hcost
  refine box_from_packets S Q A j P L R H m hQ hS hRH ξ W _ hξ B C hB hC.le hW ?_
    hQH (hh Q hQx) hmB hA ?_
  · intro h hmem
    obtain ⟨hL,hR⟩ := mem_Ioc.mp hmem
    exact marked_weight_norm Y η v (localBands κ x) I T m θ g hm
      (Nat.zero_lt_of_lt hL) (hR.trans (hRH.trans hHY)) hθ (hg h hmem) hCI
  intro D hD d hd hdD k
  have hmD : (m*D)^2 ≤ Y := by
    have h1 : (m:ℝ)*D ≤ B*(2*B^cutoffPower j P) := mul_le_mul hmB hD (by positivity) hb0.le
    exact_mod_cast ((pow_le_pow_left₀ (by positivity) h1 2).trans hY)
  have h := hx Y hxY I T hI hT L R H m D hLR hRH hHY hH hm hmD v hv θ hθ g d hd hdD k
  rw [Real.rpow_mul_natCast hl.le] at h
  exact h.trans (mul_le_mul_of_nonneg_left hcost (by positivity))

end SmoothPred.L5Box

end


section
namespace SmoothPred.L5Box
open Filter Finset
open scoped BigOperators Classical ComplexConjugate

theorem rescale_left (S : Finset ℕ) (f : ℕ → ℂ) (K : ℝ)
    (h : ∀ ξ : ℕ → ℂ, (∀ a ∈ S, ‖ξ a‖ ≤ 1) → ‖∑ a ∈ S, ξ a * f a‖ ≤ K)
    (W : ℕ → ℂ) (B : ℝ) (hB : 0 < B) (hw : ∀ a ∈ S, ‖W a‖ ≤ B) :
    ‖∑ a ∈ S, W a * f a‖ ≤ B*K := by
  let ξ (a : ℕ) := (B:ℂ)⁻¹ * W a
  have hξ (a : ℕ) (ha : a ∈ S) : ‖ξ a‖ ≤ 1 := by
    unfold ξ
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hB,
      ← div_eq_inv_mul]
    exact (div_le_one hB).mpr (hw a ha)
  have hh := h ξ hξ
  unfold ξ at hh
  simp only [mul_assoc, ← mul_sum, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hB] at hh
  exact (inv_mul_le_iff₀ hB).mp hh

noncomputable def rayWeight (Q : ℕ) [NeZero Q] (k : ZMod Q) :=
  if k = 0 then (1:ℝ) else 1/(2*min (k.val:ℝ) ((Q:ℝ)-k.val))

theorem rayWeight_pos (Q : ℕ) [NeZero Q] (k : ZMod Q) : 0 < rayWeight Q k := by
  unfold rayWeight
  split
  · exact zero_lt_one
  · rename_i hk
    have hk0 : (0:ℝ) < k.val := by exact_mod_cast ZMod.val_pos.mpr hk
    have hk1 : (k.val:ℝ) < Q := by exact_mod_cast k.val_lt
    exact one_div_pos.mpr (mul_pos zero_lt_two (lt_min hk0 (sub_pos.mpr hk1)))

theorem rayWeight_sum (Q : ℕ) [NeZero Q] :
    ∑ k : ZMod Q, rayWeight Q k ≤ 2 + Real.log Q := by
  have he (k : ZMod Q) : ‖(rayWeight Q k : ℂ)‖ = rayWeight Q k := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (rayWeight_pos Q k)]
  simpa only [he] using cyclic_cost (fun k : ZMod Q => (rayWeight Q k : ℂ))
    (fun k => (he k).le)



theorem row_cut (S : Finset ℕ) (H : ℕ) (f : ℕ → ℕ → ℂ) (K : ℝ) (hK : 0 ≤ K)
    (hb : ∀ ξ w : ℕ → ℂ, (∀ a ∈ S, ‖ξ a‖ ≤ 1) → (∀ h, ‖w h‖ ≤ 1) →
      ‖∑ a ∈ S, ξ a * ∑ h ∈ Ioc 0 H, w h * f a h‖ ≤ K)
    (L R : ℕ → ℕ) (hR : ∀ a ∈ S, R a ≤ H)
    (ξ : ℕ → ℂ) (hξ : ∀ a ∈ S, ‖ξ a‖ ≤ 1) :
    ‖∑ a ∈ S, ξ a * ∑ h ∈ Ioc (L a) (R a), f a h‖ ≤
      (2+Real.log (H+1:ℕ))*K := by
  let Q := H+1
  have : NeZero Q := ⟨Nat.succ_ne_zero H⟩
  let c (a : ℕ) := cyclicFourierCoeff Q (cyclicIntegerInterval Q ((L a:ℤ)+1) (R a:ℤ))
  let χ (k : ZMod Q) (h : ℕ) := ZMod.stdAddChar ((h:ZMod Q)*k)
  have hc (a : ℕ) (ha : a ∈ S) :
      ξ a * (∑ h ∈ Ioc (L a) (R a), f a h) =
        ∑ k : ZMod Q, (ξ a * c a k) * ∑ h ∈ Ioc 0 H, χ k h * f a h := by
    have hi : (Ioc 0 H).filter (fun h => L a < h ∧ h ≤ R a) = Ioc (L a) (R a) := by
      ext h
      have := hR a ha
      simp only [mem_filter, mem_Ioc]; omega
    conv_lhs => rw [← hi, sum_filter, mul_sum]
    simp_rw [mul_sum]
    rw [sum_comm (s := univ)]
    apply sum_congr rfl
    intro h hh
    have hv : (h:ZMod Q).val = h := ZMod.val_natCast_of_lt (Nat.lt_succ_of_le (mem_Ioc.mp hh).2)
    have hd := cyclicIntegerInterval_fourier Q ((L a:ℤ)+1) (R a:ℤ) (h:ZMod Q)
    unfold cyclicIntegerInterval at hd
    simp only [hv, show ((L a:ℤ)+1 ≤ (h:ℤ) ∧ (h:ℤ) ≤ R a) ↔ L a < h ∧ h ≤ R a by omega] at hd
    have hde := congrArg (fun z : ℂ => ξ a * (z * f a h)) hd
    simpa only [ite_mul,one_mul,zero_mul,sum_mul,mul_sum,mul_assoc,c,χ,cyclicIntegerInterval] using! hde
  rw [sum_congr rfl hc, sum_comm]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right (rayWeight_sum Q) hK))
  rw [sum_mul]
  apply sum_le_sum
  intro k _
  have hχ (h : ℕ) : ‖χ k h‖ ≤ 1 := (Circle.norm_coe (ZMod.toCircle ((h:ZMod Q)*k))).le
  apply rescale_left S _ K (fun z hz => hb z (χ k) hz hχ) _ _ (rayWeight_pos Q k)
  intro a ha
  rw [norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (hξ a ha)).trans ?_
  exact norm_cyclicFourierCoeff_cyclicIntegerInterval_le Q _ _ k


theorem row_cut_abel (S : Finset ℕ) (H : ℕ) (f : ℕ → ℕ → ℂ) (K : ℝ) (hK : 0 ≤ K)
    (hb : ∀ ξ w : ℕ → ℂ, (∀ a ∈ S, ‖ξ a‖ ≤ 1) → (∀ h, ‖w h‖ ≤ 1) →
      ‖∑ a ∈ S, ξ a * ∑ h ∈ Ioc 0 H, w h * f a h‖ ≤ K)
    (L R : ℕ → ℕ) (hR : ∀ a ∈ S, R a ≤ H)
    (g : ℕ → ℕ → ℂ) (B : ℝ) (hB : 0 < B)
    (hg : ∀ a ∈ S, cost (g a) (L a) (R a) ≤ B) :
    ‖∑ a ∈ S, ∑ h ∈ Ioc (L a) (R a), g a h * f a h‖ ≤
      B*((2+Real.log (H+1:ℕ))*K) := by
  let Z (a t : ℕ) := ∑ h ∈ Ioc (L a) t, f a h
  let F (a : ℕ) := ∑ h ∈ Ioc (L a) (R a), g a h * f a h
  have he (a : ℕ) (ha : a ∈ S) : ∃ t ≤ H, ‖F a‖ ≤ B * ‖Z a t‖ := by
    by_cases hl : L a < R a
    · obtain ⟨t,ht,ht'⟩ := exists_max_image (Icc (L a) (R a)) (fun t => ‖Z a t‖)
        (nonempty_Icc.mpr hl.le)
      refine ⟨t,(mem_Icc.mp ht).2.trans (hR a ha),?_⟩
      rw [mul_comm]
      refine (marked_complex_abel hl (f a) (g a) ‖Z a t‖ ?_).trans
        (mul_le_mul_of_nonneg_left (hg a ha) (norm_nonneg _))
      exact fun u hu hv => ht' u (mem_Icc.mpr ⟨hu,hv⟩)
    · refine ⟨0,Nat.zero_le _,?_⟩
      simp [F,Ioc_eq_empty_of_le (le_of_not_gt hl),Z]
  choose! t ht ht' using he
  let W (a : ℕ) := F a / Z a (t a)
  have hw (a : ℕ) (ha : a ∈ S) : ‖W a‖ ≤ B := by
    unfold W
    by_cases hz : Z a (t a) = 0
    · simpa [hz] using hB.le
    rw [norm_div]
    exact (div_le_iff₀ (norm_pos_iff.mpr hz)).mpr (ht' a ha)
  have hF (a : ℕ) (ha : a ∈ S) : F a = W a * Z a (t a) := by
    unfold W
    by_cases hz : Z a (t a) = 0
    · have h0 := ht' a ha
      simp [hz] at h0
      simp [hz,h0]
    exact (div_mul_cancel₀ _ hz).symm
  change ‖∑ a ∈ S, F a‖ ≤ _
  rw [sum_congr rfl hF]
  exact rescale_left S (fun a => Z a (t a)) _ (row_cut S H f K hK hb L t ht) W B hB hw

end SmoothPred.L5Box

end


section
namespace SmoothPred.L5Box
open Filter Finset L5Indicator L5LargeDenominator DivisorEnvelope
open scoped BigOperators Classical

noncomputable def cell (Q : ℕ) (W w : ℕ → ℂ) (a h : ℕ) : ℂ :=
  w h * ∑ y ∈ Icc 1 Q, W y * (if y ∣ a*h+1 then (1:ℂ) else 0)

noncomputable def packetCell (Q : ℕ) (W w : ℕ → ℂ) (P : Finset (ℕ×ℕ)) (a h : ℕ) : ℂ :=
  ∑ p ∈ P, groupedCoeff {a} Q (fun _ => 1) W p * (w h * phase p.2 p.1 h)

theorem cell_split (Q D : ℕ) (W w : ℕ → ℂ) (a h : ℕ) :
    cell Q W w a h =
      packetCell Q W w ((pairs Q).filter (fun p => p.2 ≤ D)) a h +
      packetCell Q W w ((pairs Q).filter (fun p => ¬p.2 ≤ D)) a h := by
  unfold cell packetCell
  rw [sum_filter_add_sum_filter_not, pairs_sum]
  have h0 := weighted_indicator_bilinear {a} {h} Q (fun _ => 1) W w
  simpa only [sum_singleton,one_mul,groupedCoeff,phase,inverseRepresentative] using h0

theorem packetCell_pair (S : Finset ℕ) (Q L R : ℕ) (W w ξ f : ℕ → ℂ)
    (P : Finset (ℕ×ℕ)) :
    (∑ a ∈ S, ξ a * ∑ h ∈ Ioc L R, f h * packetCell Q W w P a h) =
      ∑ p ∈ P, packet S Q L R ξ W (fun h => f h * w h) p := by
  have he (p : ℕ × ℕ) :
      groupedCoeff S Q ξ W p =
        ∑ a ∈ S, ξ a * groupedCoeff {a} Q (fun _ => 1) W p := by
    unfold groupedCoeff
    simp only [sum_filter,sum_singleton,one_mul]
    apply sum_congr rfl
    intro a _
    split <;> simp only [mul_assoc,mul_zero]
  unfold packetCell
  simp_rw [mul_sum]
  conv_lhs => enter [2,a]; rw [sum_comm (s:=Ioc L R) (t:=P)]
  rw [sum_comm (s:=S) (t:=P)]
  apply sum_congr rfl
  intro p hp
  rw [packet,he,sum_mul]
  apply sum_congr rfl
  intro a _
  rw [mul_sum]
  exact sum_congr rfl fun h _ => by ring

theorem packetCell_row (Q L R : ℕ) (W w f : ℕ → ℂ) (a : ℕ) (P : Finset (ℕ×ℕ)) :
    (∑ h ∈ Ioc L R, f h * packetCell Q W w P a h) =
      ∑ p ∈ P, packet {a} Q L R (fun _ => 1) W (fun h => f h * w h) p := by
  simpa only [sum_singleton,one_mul] using packetCell_pair {a} Q L R W w (fun _ => 1) f P

theorem sharp_large (S : Finset ℕ) (Q D A j P H : ℕ)
    (hQ : 0 < Q) (hS : S ⊆ Ico A (A+A))
    (W w : ℕ → ℂ) (B : ℝ) (hB : 1 ≤ B)
    (hW : ∀ y ∈ Icc 1 Q, ‖W y‖ ≤ B*(tau j y:ℝ)) (hw : ∀ h ∈ Ioc 0 H, ‖w h‖ ≤ B*B)
    (hH : (Q:ℝ)^2*(1+2*Real.log Q) ≤ H) (hh : DivisorEnvelope.harmonic Q ≤ B)
    (hD : B^cutoffPower j P ≤ (D:ℝ)) (hDA : D ≤ A)
    (L R : ℕ → ℕ) (hR : ∀ a ∈ S, R a ≤ H)
    (g : ℕ → ℕ → ℂ) (hg : ∀ a ∈ S, cost (g a) (L a) (R a) ≤ B) :
    ‖∑ a ∈ S, ∑ h ∈ Ioc (L a) (R a),
      g a h * packetCell Q W w ((pairs Q).filter (fun p => ¬p.2 ≤ D)) a h‖ ≤
      B*((2+Real.log (H+1:ℕ))*(2*((A:ℝ)*H/B^P))) := by
  have hb := zero_lt_one.trans_le hB
  have hd : 0 < D := by exact_mod_cast (pow_pos hb _).trans_le hD
  have hh0 : 0 ≤ DivisorEnvelope.harmonic Q := sum_nonneg fun _ _ => by positivity
  apply row_cut_abel S H _ _ (by positivity) _ L R hR g B hb hg
  intro ξ f hξ hf
  rw [packetCell_pair]
  apply large_budget hB (by positivity) (by positivity) hD (by exact_mod_cast hDA) hh0 hh
  apply large_packets S Q D A j 0 H H hQ hd hS le_rfl ξ W _ hξ B hb.le hW
    (B*B) (by positivity) _ hH
  intro h hmem
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hf h)).trans (hw h hmem)

private theorem small_packets_card (S : Finset ℕ) (Q D A j L R : ℕ)
    (hA : S.card ≤ A) (ξ W w : ℕ → ℂ) (hξ : ∀ a ∈ S, ‖ξ a‖ ≤ 1)
    (C : ℝ) (hC : 0 ≤ C) (hW : ∀ y ∈ Icc 1 Q, ‖W y‖ ≤ C*(tau j y:ℝ))
    (U : ℝ) (hU : 0 ≤ U)
    (hw : ∀ d : ℕ, 0 < d → d ≤ D → ∀ k : ℕ, ‖∑ h ∈ Ioc L R, w h * phase d k h‖ ≤ U) :
    ‖∑ p ∈ (pairs Q).filter (fun p => p.2 ≤ D), packet S Q L R ξ W w p‖ ≤
      (D:ℝ)^2 * ((A:ℝ) * (C*DivisorEnvelope.harmonic Q^j) * U) := by
  have hh : 0 ≤ DivisorEnvelope.harmonic Q := sum_nonneg fun _ _ => by positivity
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_card_nsmul _ _ ((A:ℝ) * (C*DivisorEnvelope.harmonic Q^j) * U) ?_).trans ?_
  · intro p hp
    obtain ⟨hp,hD⟩ := mem_filter.mp hp
    unfold packet
    rw [norm_mul]
    apply mul_le_mul _ (hw _ (pairs_reduced hp).1 hD _) (norm_nonneg _) (by positivity)
    exact (groupedCoeff_crude S Q j ξ W hξ C hC hW p).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hA) (by positivity))
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast small_pairs_card Q D) (by positivity)

theorem sharp_small (S : Finset ℕ) (Q D A j P H m : ℕ)
    (hS : S ⊆ Ico A (A+A)) (W w : ℕ → ℂ) (B C : ℝ) (hB : 1 ≤ B) (hC : 0 ≤ C)
    (hW : ∀ y ∈ Icc 1 Q, ‖W y‖ ≤ B*(tau j y:ℝ)) (hh : DivisorEnvelope.harmonic Q ≤ B)
    (hm : (m:ℝ) ≤ B) (hD : (D:ℝ) ≤ 2*B^cutoffPower j P)
    (L R : ℕ → ℕ) (g : ℕ → ℕ → ℂ)
    (hpacket : ∀ a ∈ S, L a < R a → ∀ d : ℕ, 0 < d → d ≤ D → ∀ k : ℕ,
      ‖∑ h ∈ Ioc (L a) (R a), g a h * w h * phase d k h‖ ≤
        ((m:ℝ)*D) * (C * ((H:ℝ) / B^packetPower j P)) * B) :
    ‖∑ a ∈ S, ∑ h ∈ Ioc (L a) (R a),
      g a h * packetCell Q W w ((pairs Q).filter (fun p => p.2 ≤ D)) a h‖ ≤
      (8*C)*((A:ℝ)*H/B^P) := by
  have hb := zero_lt_one.trans_le hB
  have hh0 : 0 ≤ DivisorEnvelope.harmonic Q := sum_nonneg fun _ _ => by positivity
  have ha : S.card ≤ A := by simpa using card_le_card hS
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_card_nsmul _ _ (8*C*((1:ℝ)*H/B^P)) ?_).trans ?_
  · intro a ha
    by_cases hl : L a < R a
    · rw [packetCell_row]
      have hpacket' := small_packets_card {a} Q D 1 j (L a) (R a) (by simp) (fun _ => 1) W
        (fun h => g a h * w h) (fun _ _ => by simp) B hb.le hW
        (((m:ℝ)*D) * (C * ((H:ℝ) / B^packetPower j P)) * B) (by positivity) (hpacket a ha hl)
      rw [Nat.cast_one] at hpacket'
      exact hpacket'.trans (small_budget hB (by positivity) (by positivity) (by positivity)
        hD hh0 hh (by positivity) hm hb.le le_rfl hC)
    · rw [Ioc_eq_empty_of_le (le_of_not_gt hl), sum_empty, norm_zero]; positivity
  · rw [nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ha) (by positivity)).trans_eq ?_
    ring
end SmoothPred.L5Box

end


section
namespace SmoothPred.L5Box
open Filter Finset L5Indicator L5LargeDenominator DivisorEnvelope
open scoped BigOperators Classical

theorem log_height_cost {x H : ℕ} (hx : 1 ≤ x) (hl : 5 ≤ Real.log (x:ℝ)) (hh : H ≤ 4*x)
    {s : ℝ} (hs : 2 ≤ s) : 2 + Real.log (H+1:ℕ) ≤ Real.log (x:ℝ)^s := by
  have hx0 : (0:ℝ) < x := by exact_mod_cast (Nat.zero_lt_of_lt (show 0 < x by omega))
  have h1 : (1:ℝ) ≤ Real.log (x:ℝ) := by linarith
  have hk : ((H+1:ℕ):ℝ) ≤ 5*x := by exact_mod_cast (show H+1 ≤ 5*x by omega)
  have hu := Real.log_le_log (by positivity : 0 < ((H+1:ℕ):ℝ)) hk
  rw [Real.log_mul (by norm_num) hx0.ne'] at hu
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le h1 hs)
  rw [Real.rpow_two]
  nlinarith only [hl,hu,Real.log_le_self (show (0:ℝ)≤5 by norm_num)]

theorem sharp_both (S : Finset ℕ) (Q A j P H m : ℕ)
    (hQ : 0 < Q) (hS : S ⊆ Ico A (A+A))
    (W w : ℕ → ℂ) (B C : ℝ) (hB : 1 ≤ B) (hC : 0 ≤ C)
    (hW : ∀ y ∈ Icc 1 Q, ‖W y‖ ≤ B*(tau j y:ℝ)) (hw : ∀ h ∈ Ioc 0 H, ‖w h‖ ≤ B*B)
    (hH : (Q:ℝ)^2*(1+2*Real.log Q) ≤ H) (hh : DivisorEnvelope.harmonic Q ≤ B)
    (hm : (m:ℝ) ≤ B) (hA : 2*B^cutoffPower j (P+2) ≤ A)
    (hl : 2 + Real.log (H+1:ℕ) ≤ B)
    (L R : ℕ → ℕ) (hR : ∀ a ∈ S, R a ≤ H)
    (g : ℕ → ℕ → ℂ) (hg : ∀ a ∈ S, cost (g a) (L a) (R a) ≤ B)
    (hpacket : ∀ D : ℕ, (D:ℝ) ≤ 2*B^cutoffPower j (P+2) →
      ∀ a ∈ S, L a < R a → ∀ d : ℕ, 0 < d → d ≤ D → ∀ k : ℕ,
      ‖∑ h ∈ Ioc (L a) (R a), g a h * w h * phase d k h‖ ≤
        ((m:ℝ)*D) * (C * ((H:ℝ) / B^packetPower j (P+2))) * B) :
    ‖∑ a ∈ S, ∑ h ∈ Ioc (L a) (R a), g a h * cell Q W w a h‖ ≤
      (8*C+2) * ((A:ℝ)*H/B^P) := by
  let D := ⌈B^cutoffPower j (P+2)⌉₊
  have hb := zero_lt_one.trans_le hB
  have hd : B^cutoffPower j (P+2) ≤ (D:ℝ) := Nat.le_ceil _
  have hd' : (D:ℝ) ≤ 2*B^cutoffPower j (P+2) := by
    have hh' := Nat.ceil_lt_add_one (show 0 ≤ B^cutoffPower j (P+2) by positivity)
    unfold D
    linarith only [hh',one_le_pow₀ hB (n := cutoffPower j (P+2))]
  have hDA : D ≤ A := by exact_mod_cast hd'.trans hA
  simp_rw [cell_split Q D, mul_add, sum_add_distrib]
  rw [add_mul (8*C) 2]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (sharp_small S Q D A j (P+2) H m hS W w B C hB hC hW hh hm hd' L R g
      (hpacket D hd')).trans ?_
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_right₀ hB (by omega))) (by positivity)
  · refine (sharp_large S Q D A j (P+2) H hQ hS W w B hB hW hw hH hh hd hDA L R hR g hg).trans ?_
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hl (by positivity)) hb.le).trans_eq ?_
    rw [pow_add]
    field_simp



theorem eventually_actual_sharp_box {κ η s : ℝ} (hκ : 0 < κ) (hκ₁ : κ < 1)
    (hη : 0 < η) (hs : 2 ≤ s) (N j P : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ x : ℕ in atTop, ∀ (Y : ℕ), x ≤ Y →
      let B := Real.log (x:ℝ)^s
      ∀ (I T : Finset ℕ), I ⊆ range N → T ⊆ I →
      ∀ (H m A Q : ℕ), H ≤ 4*x → H ≤ Y → (Y:ℝ)^(1-η/5) ≤ H →
      0 < m → (m:ℝ) ≤ B → 2*B^cutoffPower j (P+2) ≤ A →
      0 < Q → Q ≤ x → (Q:ℝ)^2*(1+2*Real.log Q) ≤ H →
      ∀ v : ℝ, |v| ≤ (Y:ℝ)^(η/5) →
      ∀ (S : Finset ℕ), S ⊆ Ico A (A+A) → ∀ (W θ : ℕ → ℂ),
      ∀ (L R : ℕ → ℕ), (∀ a ∈ S, R a ≤ H) →
      ∀ (g : ℕ → ℕ → ℂ),
      (∀ y ∈ Icc 1 Q, ‖W y‖ ≤ B*(tau j y:ℝ)) →
      (∀ a ∈ range m, ‖θ a‖ ≤ 1) → (∀ a ∈ S, cost (g a) (L a) (R a) ≤ B) →
      ‖∑ a ∈ S, ∑ h ∈ Ioc (L a) (R a), g a h *
        cell Q W (fun n => θ (n % m) * markedMellinWeight Y η v (localBands κ x) I T n) a h‖ ≤
        K * ((A:ℝ)*H/B^P) := by
  have hs0 : 0 < s := by linarith
  obtain ⟨C,hC,hc⟩ := eventually_longWeight_packets hκ hκ₁ hη
    (show 0 ≤ s*(packetPower j (P+2) : ℝ) by positivity) N
  refine ⟨8*C+2, by positivity, ?_⟩
  have ht : Tendsto (fun x : ℕ => Real.log (x:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hc, eventually_box_scalars hs j (P+2) η, eventually_gt_atTop (1:ℕ),
    ht.eventually_ge_atTop 5] with x hx hb hx1 hlog Y hxY
  let B := Real.log (x:ℝ)^s
  obtain ⟨hB,hCI,hY,hh⟩ := hb Y hxY
  have hl : 0 < Real.log (x:ℝ) := Real.log_pos (by exact_mod_cast hx1)
  have hb0 : 0 < B := zero_lt_one.trans_le hB
  intro B' I T hI hT H m A Q hHx hHY hH hm hmB hA hQ hQx hQH v hv S hS W θ L R hR g hW hθ hg
  refine sharp_both S Q A j P H m hQ hS W _ B C hB hC.le hW ?_
    hQH (hh Q hQx) hmB hA (log_height_cost hx1.le hlog hHx hs) L R hR g hg ?_
  · intro h hmem
    obtain ⟨hL,hR⟩ := mem_Ioc.mp hmem
    have hu := marked_weight_norm Y η v (localBands κ x) I T m θ (fun _ => 1) hm
      hL (hR.trans hHY) hθ (by simpa using hB) hCI
    simpa only [longWeight, one_mul] using hu
  intro D hD a ha hLR d hd hdD k
  have hmD : (m*D)^2 ≤ Y := by
    have h1 : (m:ℝ)*D ≤ B*(2*B^cutoffPower j (P+2)) := mul_le_mul hmB hD (by positivity) hb0.le
    exact_mod_cast ((pow_le_pow_left₀ (by positivity) h1 2).trans hY)
  have h := hx Y hxY I T hI hT (L a) (R a) H m D hLR (hR a ha) hHY hH hm hmD v hv θ hθ (g a) d hd hdD k
  rw [Real.rpow_mul_natCast hl.le] at h
  exact h.trans (mul_le_mul_of_nonneg_left (hg a ha) (by positivity))

end SmoothPred.L5Box

end


section
namespace SmoothPred.L5Box
open Filter Finset DivisorEnvelope
open scoped BigOperators Classical

noncomputable def foldModulus {ι : Type*} (s : Finset ι) (y : ι → ℕ) (W : ι → ℂ) (d : ℕ) :=
  ∑ i ∈ s.filter (fun i => y i = d), W i

theorem tau_two_card (d : ℕ) : tau 2 d = d.divisors.card := by
  rw [tau_succ 1 d]
  have h1 (i : ℕ) (hi : i ∈ d.divisors) : tau 1 i = 1 := by
    have hi0 := Nat.pos_of_mem_divisors hi
    simp [tau, ArithmeticFunction.zeta_apply,hi0.ne']
  rw [sum_congr rfl h1]
  simp

theorem foldModulus_bound {ι : Type*} (s : Finset ι) (y : ι → ℕ) (W : ι → ℂ)
    {x : ℕ} {B : ℝ} (hB : 1 + Real.log (x:ℝ) ≤ B)
    (hW : ∀ d : ℕ, 1 ≤ d → (∑ i ∈ s.filter (fun i => y i = d), ‖W i‖) ≤
      (1+Real.log (x:ℝ)) * (d.divisors.card:ℝ)^2) (d : ℕ) (hd : 1 ≤ d) :
    ‖foldModulus s y W d‖ ≤ B * (tau 4 d:ℝ) := by
  have h0 := Real.log_natCast_nonneg x
  have h1 := tau_product_le 2 2 d
  rw [tau_two_card] at h1
  refine ((norm_sum_le _ _).trans (hW d hd)).trans ?_
  apply mul_le_mul hB _ (by positivity) (by linarith)
  rw [pow_two]
  exact_mod_cast h1

theorem foldModulus_eq {ι : Type*} (s : Finset ι) (y : ι → ℕ) (W : ι → ℂ)
    (Q n : ℕ) (hy : ∀ i ∈ s, 0 < y i ∧ y i ≤ Q) :
    (∑ d ∈ Icc 1 Q, foldModulus s y W d * (if d ∣ n then (1:ℂ) else 0)) =
      ∑ i ∈ s, if y i ∣ n then W i else 0 := by
  have hp : ∀ i ∈ s, y i ∈ Icc 1 Q := fun i hi => mem_Icc.mpr (hy i hi)
  rw [← sum_fiberwise_of_maps_to hp (fun i => if y i ∣ n then W i else 0)]
  apply sum_congr rfl
  intro d _
  rw [foldModulus,sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [(mem_filter.mp hi).2]
  split <;> simp

theorem markedBandCoeff_eq_mellin_zero (B : ℕ → Finset ℕ) (I T : Finset ℕ)
    (Y : ℕ) (η : ℝ) {h : ℕ} (hh : h ∈ Icc 1 Y) :
    markedBandCoeff B I T Y η h = markedMellinWeight Y η 0 B I T h := by
  simp [markedBandCoeff, hh, markedMellinWeight, L5.mellinPhase,mul_comm]

theorem cofactor_cell_eq {ι : Type*} (s : Finset ι) (y : ι → ℕ) (W : ι → ℂ)
    (S : Finset ℕ) (B : ℕ → Finset ℕ) (I T : Finset ℕ)
    (Q x X Y H : ℕ) (η α : ℝ) (hy : ∀ i ∈ s, 0 < y i ∧ y i ≤ Q)
    (hR : ∀ a ∈ S, (X-1)/a ≤ H) (hHY : H ≤ Y) :
    typeICofactorSum s y W S (markedBandCoeff B I T Y η) α x X H =
      ∑ a ∈ S, ∑ h ∈ Ioc ((x-1)/a) ((X-1)/a),
        addPhase (α * (a:ℝ) * (h:ℝ)) *
          cell Q (foldModulus s y W) (markedMellinWeight Y η 0 B I T) a h := by
  unfold typeICofactorSum
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  have hi : (Icc 1 H).filter (fun h => h ∈ Ioc ((x-1)/a) ((X-1)/a)) =
      Ioc ((x-1)/a) ((X-1)/a) := by
    ext h
    have := hR a ha
    rw [mem_filter]; exact and_iff_right_of_imp (fun hn => mem_Icc.mpr ⟨Nat.zero_lt_of_lt (mem_Ioc.mp hn).1, (mem_Ioc.mp hn).2.trans this⟩)
  conv_rhs => rw [← hi, sum_filter]
  apply sum_congr rfl
  intro h hh
  have hh' := mem_Icc.mp hh
  rw [markedBandCoeff_eq_mellin_zero B I T Y η (mem_Icc.mpr ⟨hh'.1,hh'.2.trans hHY⟩)]
  by_cases hm : h ∈ Ioc ((x-1)/a) ((X-1)/a)
  · rw [ite_eq_left hm,cell,foldModulus_eq s y W Q _ hy,mul_sum,mul_sum]
    apply sum_congr rfl
    intro i _
    by_cases hd : y i ∣ a*h+1 <;> simp only [hm,hd,and_true,and_false,ite_true,ite_false] <;> ring
  · simp [hm]

private theorem exp_I_lipschitz_two (x y : ℝ) :
    ‖Complex.exp ((x : ℂ) * Complex.I) - Complex.exp ((y : ℂ) * Complex.I)‖ ≤ 2 * |x-y| := by
  by_cases h : |x-y| ≤ 1
  · have he :
        Complex.exp ((x : ℂ) * Complex.I) - Complex.exp ((y : ℂ) * Complex.I) =
          Complex.exp ((y : ℂ) * Complex.I) *
            (Complex.exp (((x-y : ℝ) : ℂ) * Complex.I) - 1) := by
      rw [mul_sub, mul_one, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    have hn : ‖(((x-y : ℝ) : ℂ) * Complex.I)‖ = |x-y| := by
      rw [Complex.norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    rw [he, Complex.norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, ← hn]
    exact Complex.norm_exp_sub_one_le (hn.symm ▸ h)
  · refine (norm_sub_le ..).trans ?_
    rw [Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]
    linarith

noncomputable def drift (δ : ℝ) (a h : ℕ) := addPhase (δ * (a:ℝ) * (h:ℝ))

theorem drift_cost (δ : ℝ) (a L R Y : ℕ) (hR : R*a ≤ Y) :
    cost (drift δ a) L R ≤ 1 + 4 * Real.pi * |(Y:ℝ)*δ| := by
  have hp := Real.pi_pos
  have hs (h : ℕ) : ‖drift δ a (h+1) - drift δ a h‖ ≤ 4 * Real.pi * |δ| * a := by
    unfold drift addPhase
    refine (exp_I_lipschitz_two _ _).trans_eq ?_
    rw [show 2 * Real.pi * (δ * a * ((h+1:ℕ):ℝ)) - 2 * Real.pi * (δ * a * h) =
        2 * Real.pi * δ * a by push_cast; ring]
    simp only [abs_mul,abs_of_pos hp,abs_of_pos (show (0:ℝ)<2 by norm_num),
      Nat.abs_cast]
    ring
  unfold cost
  rw [show ‖drift δ a R‖ = 1 from norm_addPhase _]
  apply add_le_add le_rfl
  refine (sum_le_card_nsmul _ _ _ (fun h _ => hs h)).trans ?_
  rw [nsmul_eq_mul,Nat.card_Ioc,abs_mul,Nat.abs_cast]
  have hk : (((R-1-L:ℕ):ℝ) * a) ≤ Y := by
    exact_mod_cast (Nat.mul_le_mul_right a (show R-1-L ≤ R by omega)).trans hR
  calc
    _ = 4 * Real.pi * |δ| * (((R-1-L:ℕ):ℝ)*a) := by ring
    _ ≤ 4 * Real.pi * |δ| * Y := mul_le_mul_of_nonneg_left hk (by positivity)
    _ = _ := by ring

end SmoothPred.L5Box

end


section
namespace SmoothPred.L5Box
open Filter Finset DivisorEnvelope
open scoped BigOperators Classical

noncomputable def residuePhase (b : ℤ) (m t n : ℕ) :=
  addPhase ((b:ℝ)/(m:ℝ)*n*t)

theorem residue_cell {a m t : ℕ} (hm : 0 < m) (ha : a % m = t)
    (b : ℤ) (δ : ℝ) (h Q : ℕ) (W w : ℕ → ℂ) :
    addPhase (((b:ℝ)/m+δ)*a*h) * cell Q W w a h =
    drift δ a h * cell Q W (fun n => residuePhase b m t (n % m)*w n) a h := by
  rw [addPhase_major_mul_eq_residue hm ha, mul_right_comm ((b:ℝ)/m) (t:ℝ) (h:ℝ),
    addPhase_rational_mul_eq_residue (m:=h) hm rfl]
  unfold drift cell residuePhase
  ring

set_option maxHeartbeats 600000 in
theorem eventually_cofactor_bound {κ η s : ℝ} (hκ : 0 < κ) (hκ₁ : κ < 1)
    (hη : 0 < η) (hs : 2 ≤ s) (N P : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ x : ℕ in atTop, ∀ (X Y : ℕ), x ≤ Y → X ≤ Y →
      let B := Real.log (x:ℝ)^s
      ∀ (I T : Finset ℕ), I ⊆ range N → T ⊆ I →
      ∀ (H m A Q : ℕ), H ≤ 4*x → H ≤ Y → (Y:ℝ)^(1-η/5) ≤ H →
      0 < m → (m:ℝ) ≤ B → 2*B^cutoffPower 4 (P+1+2) ≤ A →
      0 < Q → Q ≤ x → (Q:ℝ)^2*(1+2*Real.log Q) ≤ H →
      ∀ (b : ℤ) (δ : ℝ), 1+4*Real.pi*|(Y:ℝ)*δ| ≤ B →
      ∀ (S : Finset ℕ), S ⊆ Ico A (A+A) → (∀ a ∈ S, (X-1)/a ≤ H) →
      ∀ {ι : Type} (u : Finset ι) (y : ι → ℕ) (W : ι → ℂ),
      (∀ i ∈ u, 0 < y i ∧ y i ≤ Q) →
      (∀ d : ℕ, 1 ≤ d → (∑ i ∈ u.filter (fun i => y i = d), ‖W i‖) ≤
        (1+Real.log (x:ℝ)) * (d.divisors.card:ℝ)^2) →
      ‖typeICofactorSum u y W S (markedBandCoeff (localBands κ x) I T Y η)
        ((b:ℝ)/m+δ) x X H‖ ≤ K * ((A:ℝ)*H/B^P) := by
  obtain ⟨K,hK,hc⟩ := eventually_actual_sharp_box hκ hκ₁ hη hs N 4 (P+1)
  refine ⟨K,hK,?_⟩
  have ht : Tendsto (fun x : ℕ => Real.log (x:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hc,ht.eventually_ge_atTop 5,eventually_ge_atTop (1:ℕ)]
    with x hx hl hx1 X Y hxY hXY
  intro B I T hI hT H m A Q hHx hHY hH hm hmB hA hQ hQx hQH b δ hδ S hS hR ι u y W hy hW
  have hB : 1 + Real.log (x:ℝ) ≤ B := by
    have h1 : 1 ≤ Real.log (x:ℝ) := by linarith
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le h1 hs)
    rw [Real.rpow_two]
    nlinarith
  have hb : 0 < B := by linarith
  rw [cofactor_cell_eq u y W S _ I T Q x X Y H η _ hy hR hHY]
  let F (a : ℕ) := ∑ h ∈ Ioc ((x-1)/a) ((X-1)/a), addPhase (((b:ℝ)/m+δ)*a*h) *
    cell Q (foldModulus u y W) (markedMellinWeight Y η 0 (localBands κ x) I T) a h
  have hres (t : ℕ) : ‖∑ a ∈ S.filter (fun a => a % m=t), F a‖ ≤ K*((A:ℝ)*H/B^(P+1)) := by
    let St := S.filter fun a => a % m=t
    have he (a : ℕ) (ha : a ∈ St) : F a =
      ∑ h ∈ Ioc ((x-1)/a) ((X-1)/a), drift δ a h *
        cell Q (foldModulus u y W) (fun n => residuePhase b m t (n % m) *
          markedMellinWeight Y η 0 (localBands κ x) I T n) a h :=
      sum_congr rfl fun h _ => residue_cell hm (mem_filter.mp ha).2 b δ h Q _ _
    rw [sum_congr rfl he]
    apply hx Y hxY I T hI hT H m A Q hHx hHY hH hm hmB hA hQ hQx hQH 0
      (by rw [abs_zero]; positivity) St ((filter_subset _ _).trans hS)
      (foldModulus u y W) (residuePhase b m t) _ _
      (fun a ha => hR a (mem_filter.mp ha).1) (drift δ)
    · exact fun d hd => foldModulus_bound u y W hB hW d (mem_Icc.mp hd).1
    · exact fun n _ => (norm_addPhase _).le
    · intro a _
      exact (drift_cost δ a _ _ Y ((Nat.div_mul_le_self _ _).trans
        ((Nat.sub_le X 1).trans hXY))).trans hδ
  change ‖∑ a ∈ S, F a‖ ≤ _
  have hmap : ∀ a ∈ S, a % m ∈ range m := fun a _ => mem_range.mpr (Nat.mod_lt a hm)
  rw [← sum_fiberwise_of_maps_to hmap F]
  refine (norm_sum_le_of_le _ (fun t _ => hres t)).trans ?_
  rw [sum_const,nsmul_eq_mul,card_range]
  refine (mul_le_mul_of_nonneg_right hmB (by positivity)).trans_eq ?_
  rw [pow_succ]
  field_simp

end SmoothPred.L5Box

end
