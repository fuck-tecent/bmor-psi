import Conjectures.Goldbach.Anon03Double.Defs
import Conjectures.Goldbach.Anon03Single.AsICov
import Conjectures.Goldbach.Anon03Single.AsIBigDiag

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors,
Anon03Single.AsIBigCS,
Anon03Single.AsIBig,
Anon03Single.AsISmall.

We allow a bounded weight on the smooth part and use the positive translate.
-/

section
open Finset ArithmeticFunction Filter ChowlaPoolTypeI ASingle
open scoped Classical ArithmeticFunction.Moebius
noncomputable section
namespace ADouble.TI
open ASingle.TI (rc big Lg)
open scoped ComplexConjugate

private lemma product_sums {A : Type} [CommSemiring A] (S P : Finset ℕ)
    (d : ℕ → A) (f g : ℕ → ℕ → A) :
    (∑ t ∈ S, d t * (∑ p ∈ P, f p t) * (∑ q ∈ P, g q t)) =
    ∑ p ∈ P, ∑ q ∈ P, ∑ t ∈ S, d t * f p t * g q t := by
  calc
    _ = ∑ t ∈ S, ∑ p ∈ P, ∑ q ∈ P, d t * f p t * g q t := by
      refine sum_congr rfl fun t _ => ?_
      conv_lhs => lhs; rw [mul_sum]
      rw [sum_mul]
      simp_rw [mul_sum]
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun p _ => sum_comm

private lemma weighted {X : ℕ} (hX : 1 ≤ X) (G Z : ℕ → ℂ) (hG : ∀ n, ‖G n‖ ≤ 1) :
    ‖∑ t ∈ Icc 1 X, G t * Z t‖ ^ 2 ≤ Lg X * ∑ t ∈ Icc 1 X, (t:ℝ) * ‖Z t‖ ^ 2 := by
  let f := fun t : ℕ => (Real.sqrt t)⁻¹
  let g := fun t : ℕ => Real.sqrt t * ‖Z t‖
  have hm : ‖∑ t ∈ Icc 1 X, G t * Z t‖ ≤ ∑ t ∈ Icc 1 X, f t * g t := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun t ht => ?_)
    have ht0 : 0 < (t:ℝ) := Nat.cast_pos.mpr (mem_Icc.mp ht).1
    rw [norm_mul,show f t * g t = ‖Z t‖ by
      unfold f g
      rw [← mul_assoc,inv_mul_cancel₀ (Real.sqrt_pos.mpr ht0).ne',one_mul]]
    exact mul_le_of_le_one_left (norm_nonneg _) (hG t)
  have hf : (∑ t ∈ Icc 1 X, f t ^ 2) ≤ Lg X := by
    simp only [f,inv_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
    simpa only [Lg,one_div] using ChowlaCore.harmonic_sum_le X hX
  have hg : (∑ t ∈ Icc 1 X, g t ^ 2) = ∑ t ∈ Icc 1 X, (t:ℝ) * ‖Z t‖ ^ 2 := by
    simp only [g,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  refine (pow_le_pow_left₀ (norm_nonneg _) hm 2).trans
    ((sum_mul_sq_le_sq_mul_sq (Icc 1 X) f g).trans ?_)
  rw [hg]
  exact mul_le_mul_of_nonneg_right hf (sum_nonneg fun _ _ => by positivity)

private lemma trim {X Y : ℕ} (h : Y ≤ X) :
    (Icc 1 X).filter (fun t => t ≤ Y) = Icc 1 Y := by
  ext t
  simp only [mem_filter,mem_Icc]
  omega

private def row (X h : ℕ) (σ : ℕ → ℂ) (K : ℕ → ℕ → ℝ) (p t : ℕ) : ℂ :=
  if t ≤ endpt X h p then σ p * (K p t : ℂ) else 0

private lemma bil_rows (X h : ℕ) (P : Finset ℕ) (σ G : ℕ → ℂ) (K : ℕ → ℕ → ℝ) :
    bil X h P σ G K = ∑ t ∈ Icc 1 X, G t * ∑ p ∈ P, row X h σ K p t := by
  unfold bil
  simp_rw [mul_sum]
  rw [sum_comm (s := Icc 1 X)]
  refine sum_congr rfl fun p _ => ?_
  rw [← trim (endpt_le X h p),sum_filter]
  refine sum_congr rfl fun t _ => ?_
  by_cases ht : t ≤ endpt X h p
  · simp only [row,ite_eq_left ht]
    ring
  · simp [row,ht]

private lemma row_pair (X h : ℕ) (σ : ℕ → ℂ) (K : ℕ → ℕ → ℝ) (p q : ℕ) :
    (∑ t ∈ Icc 1 X, (t:ℂ) * row X h σ K p t * conj (row X h σ K q t)) =
      σ p * conj (σ q) * ↑(∑ t ∈ Icc 1 (min (endpt X h p) (endpt X h q)),
        (t:ℝ) * K p t * K q t) := by
  rw [← trim ((min_le_left _ (endpt X h q)).trans (endpt_le X h p)),sum_filter,
    Complex.ofReal_sum,mul_sum]
  refine sum_congr rfl fun t _ => ?_
  by_cases hp : t ≤ endpt X h p
  · by_cases hq : t ≤ endpt X h q
    · simp only [row,ite_eq_left hp,ite_eq_left hq,ite_eq_left (le_min hp hq),
        Complex.ofReal_mul,Complex.ofReal_natCast,map_mul,Complex.conj_ofReal]
      ring
    · simp [row,le_min_iff,hq]
  · simp [row,le_min_iff,hp]

private lemma energy (X h : ℕ) (P : Finset ℕ) (σ : ℕ → ℂ)
    (hσ : ∀ n, ‖σ n‖ ≤ 1) (K : ℕ → ℕ → ℝ) :
    (∑ t ∈ Icc 1 X, (t:ℝ) * ‖∑ p ∈ P, row X h σ K p t‖ ^ 2) ≤
      ∑ p ∈ P, ∑ q ∈ P, |∑ t ∈ Icc 1 (min (endpt X h p) (endpt X h q)),
        (t:ℝ) * K p t * K q t| := by
  let f := row X h σ K
  let E := ∑ t ∈ Icc 1 X, (t:ℝ) * ‖∑ p ∈ P, f p t‖ ^ 2
  have hn : 0 ≤ E := sum_nonneg fun _ _ => by positivity
  have he : (E:ℂ) =
      ∑ p ∈ P, ∑ q ∈ P, ∑ t ∈ Icc 1 X, (t:ℂ)*f p t*conj (f q t) := by
    unfold E
    simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,
      Complex.ofReal_pow,← Complex.mul_conj',map_sum]
    simp_rw [← mul_assoc]
    exact product_sums (Icc 1 X) P (fun t => (t:ℂ)) f (fun q t => conj (f q t))
  change E ≤ _
  rw [← Real.norm_of_nonneg hn,← Complex.norm_real,he]
  refine (norm_sum_le _ _).trans (sum_le_sum fun p _ => ?_)
  refine (norm_sum_le _ _).trans (sum_le_sum fun q _ => ?_)
  unfold f
  rw [row_pair,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  apply mul_le_of_le_one_left (abs_nonneg _)
  rw [norm_mul,Complex.norm_conj]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hσ p)).trans (hσ q)

private lemma expand_big (R Q h p q T : ℕ) (a : ℕ → ℕ → ℝ) :
    |∑ t ∈ Icc 1 T, (t:ℝ) * big R Q a h p t * big R Q a h q t| ≤
      ∑ r ∈ Ioc R Q, ∑ s ∈ Ioc R Q, |a p r| * |a q s| *
        |∑ t ∈ Icc 1 T, (t:ℝ) * rc r (p*t+h) * rc s (q*t+h)| := by
  unfold big
  rw [product_sums (Icc 1 T) (Ioc R Q) (fun t => (t:ℝ))
    (fun r t => a p r * rc r (p*t+h)) (fun s t => a q s * rc s (q*t+h))]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ => ?_)
  rw [← abs_mul,← abs_mul,mul_sum]
  exact le_of_eq (congrArg abs (sum_congr rfl fun t _ => by ring))

lemma bil_big_cs {X h y R Q : ℕ} (hX : 1 ≤ X) (P : Finset ℕ) (σ G : ℕ → ℂ)
    (hσ : ∀ n, ‖σ n‖ ≤ 1) (hG : ∀ n, ‖G n‖ ≤ 1) (a : ℕ → ℕ → ℝ) :
    ‖bil X h P σ G (big R Q a y)‖ ^ 2 ≤
      Lg X * (∑ p ∈ P, ∑ q ∈ P, ∑ r ∈ Ioc R Q, ∑ s ∈ Ioc R Q,
        |a p r| * |a q s| * |∑ t ∈ Icc 1 (min (endpt X h p) (endpt X h q)),
          (t:ℝ) * rc r (p*t+y) * rc s (q*t+y)|) := by
  rw [bil_rows]
  refine (weighted hX G (fun t => ∑ p ∈ P, row X h σ (big R Q a y) p t) hG).trans ?_
  have hL : 0 ≤ Lg X := by
    unfold Lg
    have := Real.log_nonneg (show (1:ℝ) ≤ X by exact_mod_cast hX)
    positivity
  refine mul_le_mul_of_nonneg_left ((energy X h P σ hσ (big R Q a y)).trans ?_) hL
  exact sum_le_sum fun p _ => sum_le_sum fun q _ => expand_big R Q y p q _ a

end ADouble.TI
end
end

section
open Finset ArithmeticFunction Filter ChowlaPoolTypeI ASingle
open scoped Classical ArithmeticFunction.Moebius
noncomputable section
namespace ADouble.TI
open ASingle.TI (rc kern big Lg cov bil_big_diag)

private lemma big_endpt_sq {X h p q : ℕ} (hh : h ≤ X) (hp : 0 < p) (hq : 0 < q) :
    ((min (endpt X h p) (endpt X h q) : ℕ) : ℝ)^2 ≤ (2*(X:ℝ))^2 / ((p:ℝ)*q) := by
  let T := min (endpt X h p) (endpt X h q)
  have hm (d : ℕ) (hd : T ≤ endpt X h d) : (T:ℝ)*d ≤ 2*X := by
    have h : T*d ≤ 2*X := (Nat.mul_le_mul_right d hd).trans (endpt_mul hh d)
    exact_mod_cast h
  rw [le_div_iff₀ (by positivity)]
  change (T:ℝ)^2 * ((p:ℝ)*q) ≤ (2*(X:ℝ))^2
  rw [sq, mul_mul_mul_comm, sq]
  exact mul_le_mul (hm p (min_le_left _ _)) (hm q (min_le_right _ _))
    (by positivity) (by positivity)

private lemma big_error {X R Q : ℕ} {P : Finset ℕ} (hP : P ⊆ Ioc R Q) :
    (∑ _p ∈ P, ∑ _q ∈ P, ∑ _r ∈ Ioc R Q, ∑ _s ∈ Ioc R Q,
      2 * (X:ℝ) * (Q:ℝ)^4 * Lg X^8) ≤ 2 * X * (Q:ℝ)^8 * Lg X^8 := by
  have hI : ((Ioc R Q).card:ℝ) ≤ Q :=
    Nat.cast_le.mpr ((Nat.card_Ioc R Q).le.trans (Nat.sub_le _ _))
  have hc : (P.card:ℝ) ≤ Q := (Nat.cast_le.mpr (card_le_card hP)).trans hI
  simp only [sum_const, nsmul_eq_mul]
  calc
    _ ≤ (Q:ℝ)*(Q*(Q*(Q*(2 * (X:ℝ) * (Q:ℝ)^4 * Lg X^8)))) := by gcongr
    _ = _ := by ring

private lemma big_cov_term {X h y R Q p q r s : ℕ} (hh : h ≤ X) {P : Finset ℕ}
    (hR : 1 ≤ R) (hP : P ⊆ Ioc R Q)
    (a : ℕ → ℕ → ℝ) (ha : ∀ p ∈ P, ∀ r ∈ Ioc R Q, a p r ≠ 0 → p.Coprime r ∧ y.Coprime r)
    (ha0 : ∀ p ∈ P, ∀ r ∈ Ioc R Q, |a p r| ≤ Lg X ^ 4)
    (hp : p ∈ P) (hq : q ∈ P) (hr : r ∈ Ioc R Q) (hs : s ∈ Ioc R Q) :
    |a p r| * |a q s| *
      |∑ t ∈ Icc 1 (min (endpt X h p) (endpt X h q)),
        (t:ℝ) * rc r (p*t+y) * rc s (q*t+y)| ≤
    (if r = s then |a p r| * |a q r| * ((2*(X:ℝ))^2 / ((p:ℝ)*q) * kern r p q) else 0) +
      2 * (X:ℝ) * (Q:ℝ)^4 * Lg X^8 := by
  let T := min (endpt X h p) (endpt X h q)
  have hk : 0 ≤ kern r p q := by
    unfold kern
    exact sum_nonneg fun _ _ => by split <;> positivity
  have hnn : 0 ≤ (if r = s then |a p r| * |a q r| *
      ((2*(X:ℝ))^2 / ((p:ℝ)*q) * kern r p q) else 0) := by split <;> positivity
  by_cases hpr : a p r = 0
  · rw [hpr, abs_zero, zero_mul, zero_mul]
    exact add_nonneg (by split <;> positivity) (by positivity)
  by_cases hqs : a q s = 0
  · rw [hqs, abs_zero, mul_zero, zero_mul]
    exact add_nonneg hnn (by positivity)
  obtain ⟨hpc, hhc⟩ := ha p hp r hr hpr
  have hqc := (ha q hq s hs hqs).1
  have hpq := (mem_Ioc.mp (hP hp)).1
  have hqq := (mem_Ioc.mp (hP hq)).1
  obtain ⟨hr₀, hr₁⟩ := mem_Ioc.mp hr
  obtain ⟨hs₀, hs₁⟩ := mem_Ioc.mp hs
  have ht : T ≤ X := (min_le_left _ _).trans
    (endpt_le X h p)
  have hcov := cov (T := T) (by omega : 1 ≤ r) (by omega : 1 ≤ s) hpc hqc hhc
  refine (mul_le_mul_of_nonneg_left hcov (by positivity : 0 ≤ |a p r| * |a q s|)).trans ?_
  rw [mul_add]
  refine add_le_add ?_ ?_
  · split
    · subst s
      have hb : (T:ℝ)^2 ≤ (2*(X:ℝ))^2 / ((p:ℝ)*q) :=
        big_endpt_sq hh (by omega : 0 < p) (by omega : 0 < q)
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb hk) (by positivity)
    · rw [mul_zero]
  · calc
      _ ≤ Lg X ^ 4 * Lg X ^ 4 * (2 * (X:ℝ) * (Q:ℝ)^2 * (Q:ℝ)^2) := by
        gcongr
        · exact ha0 p hp r hr
        · exact ha0 q hq s hs
      _ = _ := by ring

lemma bil_big {X h y R Q : ℕ} (hh : h ≤ X) (hX : 1 ≤ X) (hR : 1 ≤ R) (hQ : Q ≤ X)
    (P : Finset ℕ) (hP : P ⊆ Ioc R Q) (σ G : ℕ → ℂ)
    (hσ : ∀ n, ‖σ n‖ ≤ 1) (hG : ∀ n, ‖G n‖ ≤ 1)
    (a : ℕ → ℕ → ℝ) (ha : ∀ p ∈ P, ∀ r ∈ Ioc R Q, a p r ≠ 0 → p.Coprime r ∧ y.Coprime r)
    (ha0 : ∀ p ∈ P, ∀ r ∈ Ioc R Q, |a p r| ≤ Lg X ^ 4)
    (ha1 : ∀ p ∈ P, ∀ r ∈ Ioc R Q, |a p r| ≤ (r.divisors.card:ℝ)^3 * Lg X ^ 8 / (r:ℝ)) :
  ‖bil X h P σ G (big R Q a y)‖ ^ 2 ≤ 40 * Lg X ^ 150 * ((X:ℝ)^2 / R + X * (Q:ℝ)^8) := by
  have hl : 1 ≤ Lg X :=
    le_add_of_nonneg_right (Real.log_nonneg (by exact_mod_cast hX))
  have hl₀ : 0 ≤ Lg X := zero_le_one.trans hl
  have hcs := bil_big_cs (h := h) (y := y) (R := R) (Q := Q) hX P σ G hσ hG a
  have hdiag := bil_big_diag hX hR hQ P hP a ha1
  have hsum := sum_le_sum (s := P) fun p hp => sum_le_sum (s := P) fun q hq =>
    sum_le_sum (s := Ioc R Q) fun r hr => sum_le_sum (s := Ioc R Q) fun s hs =>
      big_cov_term hh hR hP a ha ha0 hp hq hr hs
  simp only [sum_add_distrib] at hsum
  have hmain :
      (∑ p ∈ P, ∑ q ∈ P, ∑ r ∈ Ioc R Q, ∑ s ∈ Ioc R Q,
        if r = s then |a p r| * |a q r| * ((2*(X:ℝ))^2 / ((p:ℝ)*q) * kern r p q) else 0) ≤
      24 * Lg X ^ 146 * ((X:ℝ)^2 / R) := by
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left hdiag
      (by norm_num : (0:ℝ) ≤ 4)).trans (le_of_eq (by ring)))
    simp only [Finset.mul_sum]
    refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => sum_congr rfl fun r hr => ?_
    rw [sum_ite_eq_of_mem _ r (fun _ =>
      |a p r| * |a q r| * ((2*(X:ℝ))^2 / ((p:ℝ)*q) * kern r p q)) hr]
    ring
  refine (hcs.trans (mul_le_mul_of_nonneg_left
    (hsum.trans (add_le_add hmain (big_error hP))) hl₀)).trans ?_
  calc
    _ = 24 * Lg X ^ 147 * ((X:ℝ)^2 / R) + 2 * Lg X ^ 9 * (X * (Q:ℝ)^8) := by ring
    _ ≤ 40 * Lg X ^ 150 * ((X:ℝ)^2 / R) + 40 * Lg X ^ 150 * (X * (Q:ℝ)^8) := by
      refine add_le_add (mul_le_mul_of_nonneg_right ?_ (by positivity))
        (mul_le_mul_of_nonneg_right ?_ (by positivity))
      · exact mul_le_mul (by norm_num) (pow_le_pow_right₀ hl (by decide))
          (pow_nonneg hl₀ _) (by norm_num)
      · exact mul_le_mul (by norm_num) (pow_le_pow_right₀ hl (by decide))
          (pow_nonneg hl₀ _) (by norm_num)
    _ = _ := by ring

end ADouble.TI
end
end

section
open Finset ArithmeticFunction Filter ChowlaPoolTypeI ASingle
open scoped Classical ArithmeticFunction.Moebius
noncomputable section
namespace ADouble.TI
open ASingle.TI (rough smooth scale box rc big roughD Lg)
variable [Weight]

private lemma cop_rough {z W h n d : ℕ} (hn : 1 ≤ n) (hnz : n ≤ z)
    (hd : d ∈ rough z W h) : n.Coprime d := by
  refine ChowlaCore.coprime_of_isSmooth_isRough ⟨hn, ?_⟩ (mem_filter.mp hd).2.2
  exact fun q hq => (Nat.le_of_dvd hn (Nat.dvd_of_mem_primeFactors hq)).trans hnz

private lemma amp_factor {z S W h p r : ℕ} (hp : p.Prime) (hpz : p ≤ z)
    (hr : 1 ≤ r) (hrz : r ≤ z) :
    amp z S W h p r =
      (∑ s ∈ smooth z S h, ∑ e ∈ smooth z S h,
        if p.Coprime (s * e) ∧ r ∣ s * e then
          (Weight.val s) * (moebius e : ℝ) / ((s : ℝ) * e) else 0) * roughD z W h ^ 2 := by
  simp only [amp, ASingle.TI.box, sum_product]
  rw [sum_mul]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun e _ => ?_
  rw [sq, roughD, sum_mul_sum, mul_sum]
  refine sum_congr rfl fun a ha => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b hb => ?_
  have hpa := cop_rough hp.pos hpz ha
  have hpb := cop_rough hp.pos hpz hb
  have hra := cop_rough hr hrz ha
  have hrb := cop_rough hr hrz hb
  have hcop : p.Coprime (s * e * a * b) ↔ p.Coprime (s * e) := by
    constructor
    · exact fun hc => hc.coprime_dvd_right
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl _) _) _)
    · exact fun hc => (hc.mul_right hpa).mul_right hpb
  simp only [scale, wt, Nat.cast_mul, hcop, hrb.dvd_mul_right, hra.dvd_mul_right]
  split_ifs <;> ring

private lemma harmonic_sub {X : ℕ} (hX : 1 ≤ X) {P : Finset ℕ} (hP : P ⊆ Icc 1 X) :
    ∑ p ∈ P, (1 : ℝ) / p ≤ Lg X :=
  (sum_le_sum_of_subset_of_nonneg hP fun _ _ _ => by positivity).trans
    (ChowlaCore.harmonic_sum_le X hX)

lemma amp_small {z S W h X p r : ℕ} (hX : 1 ≤ X) (hS : S ≤ X)
    (hp : p.Prime) (hpz : p ≤ z) (hr : 1 ≤ r) (hrz : r ≤ z) :
    |amp z S W h p r| ≤ Lg X ^ 2 * |roughD z W h| ^ 2 := by
  have hsub : smooth z S h ⊆ Icc 1 X := by
    intro s hs
    have hs' := mem_Icc.mp (mem_filter.mp hs).1
    exact mem_Icc.mpr ⟨hs'.1, hs'.2.trans hS⟩
  rw [amp_factor hp hpz hr hrz, abs_mul, abs_pow]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  refine le_trans ?_ (pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity)
    (harmonic_sub hX hsub) 2)
  rw [sq, sum_mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ => ?_)
  split
  · rw [abs_div, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (s : ℝ) * e by positivity),
      div_mul_div_comm]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact mul_le_mul (Weight.bd s)
      (by exact_mod_cast abs_moebius_le_one (n := e)) (abs_nonneg _) zero_le_one
  · rw [abs_zero]
    positivity

private lemma small_rc {r R : ℕ} (hr : 1 ≤ r) (hrR : r ≤ R) (v : ℕ) :
    |rc r v| ≤ (R : ℝ) ^ 2 := by
  calc
    _ ≤ ∑ _ ∈ r.divisors, (R : ℝ) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d hd => ?_)
      split
      · rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
        exact (mul_le_of_le_one_left (Nat.cast_nonneg d)
          (by exact_mod_cast abs_moebius_le_one (n := r / d))).trans
          (Nat.cast_le.mpr ((Nat.le_of_dvd hr (Nat.mem_divisors.mp hd).1).trans hrR))
      · rw [abs_zero]
        exact Nat.cast_nonneg _
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, sq]
      exact mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr ((Nat.card_divisors_le_self r).trans hrR)) (Nat.cast_nonneg _)

lemma bil_small {z S W h y X R : ℕ} (hh : h ≤ X) (hX : 1 ≤ X) (hS : S ≤ X) (hR : R ≤ z)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p ≤ z) (hpX : P ⊆ Icc 1 X)
    (σ G : ℕ → ℂ) (hσ : ∀ n, ‖σ n‖ ≤ 1) (hG : ∀ n, ‖G n‖ ≤ 1) :
    ‖bil X h P σ G (big 0 R (amp z S W h) y)‖ ≤
      (2*(X : ℝ)) * Lg X ^ 3 * (R : ℝ) ^ 3 * |roughD z W h| ^ 2 := by
  let B := Lg X ^ 2 * |roughD z W h| ^ 2
  have hB : 0 ≤ B := by unfold B; positivity
  have hbig (p : ℕ) (hp : p ∈ P) (t : ℕ) :
      |big 0 R (amp z S W h) y p t| ≤ B * (R : ℝ) ^ 3 := by
    calc
      _ ≤ ∑ _ ∈ Ioc 0 R, B * (R : ℝ) ^ 2 := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r hr => ?_)
        obtain ⟨hr0, hrR⟩ := mem_Ioc.mp hr
        rw [abs_mul]
        exact mul_le_mul (amp_small hX hS (hP p hp).1 (hP p hp).2 hr0 (hrR.trans hR))
          (small_rc hr0 hrR _) (abs_nonneg _) hB
      _ = _ := by rw [sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero]; ring
  calc
    _ ≤ ∑ p ∈ P, (1 / (p : ℝ)) * ((2*(X : ℝ)) * (B * (R : ℝ) ^ 3)) := by
      refine norm_sum_le_of_le P fun p hp => ?_
      have hend : (endpt X h p : ℝ) ≤ (2*(X : ℝ)) / (p : ℝ) := by
        rw [le_div_iff₀ (Nat.cast_pos.mpr (hP p hp).1.pos)]
        exact_mod_cast endpt_mul hh p
      calc
        _ ≤ ∑ _ ∈ Icc 1 (endpt X h p), B * (R : ℝ) ^ 3 := by
          refine norm_sum_le_of_le _ fun t _ => ?_
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hsg : ‖σ p‖ * ‖G t‖ ≤ 1 := by
            simpa using mul_le_mul (hσ p) (hG t) (norm_nonneg _) zero_le_one
          exact (mul_le_of_le_one_left (abs_nonneg _) hsg).trans (hbig p hp t)
        _ = (endpt X h p : ℝ) * (B * (R : ℝ) ^ 3) := by
          simp [Nat.card_Icc]
        _ ≤ (2*(X : ℝ)) / (p : ℝ) * (B * (R : ℝ) ^ 3) := mul_le_mul_of_nonneg_right hend (by positivity)
        _ = _ := by ring
    _ ≤ Lg X * ((2*(X : ℝ)) * (B * (R : ℝ) ^ 3)) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (harmonic_sub hX hpX) (by positivity)
    _ = _ := by unfold B; ring

end ADouble.TI
end
end
