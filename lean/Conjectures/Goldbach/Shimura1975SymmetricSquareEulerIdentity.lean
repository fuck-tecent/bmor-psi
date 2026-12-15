import Mathlib
import Conjectures.Goldbach.Mordell1917RamanujanTauMultiplicativity

noncomputable section
namespace ShimuraSS
open Finset Filter
open MordellReduction

lemma t_one : tau 1 = 1 := by
  simp [tau, Polynomial.coeff_zero_eq_eval_zero]

lemma t_mul {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hc : m.Coprime n) :
    tau (m*n) = tau m * tau n :=
  Conjectures.Goldbach.Mordell1917RamanujanTauMultiplicativity m n hm hn hc

lemma t_rec {p : ℕ} (hp : p.Prime) (k : ℕ) :
    tau (p^(k+2)) = tau p * tau (p^(k+1)) - (p:ℤ)^11 * tau (p^k) := by
  let : NeZero p := ⟨hp.ne_zero⟩
  have eqc (n : ℕ) (hn : 0 < n) : (tau n : ℂ) = MordellHecke.a n := by
    rw [tau_eq_frozen n hn]
    exact GoldbachMomentShadow.frozenTauFourier n
  have h := MordellHecke.fourierRecurrence hp (p^(k+1))
  rw [← pow_succ', ite_eq_left (dvd_pow_self p (Nat.succ_ne_zero k)),
    show p^(k+1) / p = p^k by rw [pow_succ', Nat.mul_div_cancel_left _ hp.pos],
    ← eqc _ (pow_pos hp.pos _), ← eqc _ (pow_pos hp.pos _), ← eqc _ hp.pos,
    ← eqc _ (pow_pos hp.pos _)] at h
  rw [eq_sub_iff_add_eq]
  exact_mod_cast h

lemma invariant {p : ℕ} (hp : p.Prime) (k : ℕ) :
    tau (p^(k+1))^2 - tau p * tau (p^(k+1)) * tau (p^k) +
      (p:ℤ)^11 * tau (p^k)^2 = ((p:ℤ)^11)^(k+1) := by
  induction k with
  | zero => simp [t_one, sq]
  | succ k ih =>
    rw [t_rec hp k, pow_succ _ (k+1)]
    linear_combination (p:ℤ)^11 * ih

def F (s : ℂ) (n : ℕ) : ℂ := (tau n : ℂ)^2 * (n : ℂ)^(-(s+11))

variable {s : ℂ}

lemma sp (hs : 1 < s.re) : s + 11 ≠ 0 := by
  apply Complex.ne_zero_of_one_lt_re
  simp only [Complex.add_re, Complex.re_ofNat]
  linarith

lemma F_zero (hs : 1 < s.re) : F s 0 = 0 := by
  rw [F, Nat.cast_zero, Complex.zero_cpow (neg_ne_zero.mpr (sp hs)), mul_zero]

lemma F_one : F s 1 = 1 := by simp [F, t_one]

lemma F_mul (hs : 1 < s.re) {m n : ℕ} (hc : m.Coprime n) :
    F s (m*n) = F s m * F s n := by
  by_cases hm : m = 0
  · simp [hm, F_zero hs]
  by_cases hn : n = 0
  · simp [hn, F_zero hs]
  have h := map_mul (riemannZetaSummandHom (sp hs)) m n
  change ((m*n:ℕ):ℂ)^(-(s+11)) = (m:ℂ)^(-(s+11)) * (n:ℂ)^(-(s+11)) at h
  rw [F, F, F, t_mul (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn) hc,
    Int.cast_mul, mul_pow, h, mul_mul_mul_comm]

open UpperHalfPlane ModularForm Asymptotics

lemma F_sum (hs : 1 < s.re) : Summable (F s) := by
  let f := fun n : ℕ => (tau n : ℂ)^2
  obtain ⟨C, hC⟩ :=
    CuspFormClass.exists_sum_range_norm_sq_qExpansion_coeff_le_of_mem_strictPeriods
      (k := 12) CuspForm.discriminant one_pos one_mem_strictPeriods_SL
  have hO : (fun n : ℕ => ∑ k ∈ Icc 1 n, ‖f k‖) =O[atTop] fun n => (n:ℝ)^(12:ℝ) := by
    refine isBigO_iff.mpr ⟨|C| * 2^12, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Real.norm_of_nonneg (sum_nonneg fun _ _ => norm_nonneg _),
      Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ (n:ℝ)^(12:ℝ)), Real.rpow_ofNat]
    calc
      _ = ∑ k ∈ Icc 1 n, ‖(qExpansion 1 CuspForm.discriminant).coeff k‖^2 := by
        refine sum_congr rfl fun k hk => ?_
        dsimp only [f]
        rw [norm_pow, tau_eq_frozen k (mem_Icc.mp hk).1,
          GoldbachMomentShadow.frozenTauFourier]
        rfl
      _ ≤ ∑ k ∈ range (n+1), ‖(qExpansion 1 CuspForm.discriminant).coeff k‖^2 :=
        sum_le_sum_of_subset_of_nonneg
          (fun k hk => mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hk).2))
          (fun _ _ _ => sq_nonneg _)
      _ ≤ C * ((n+1:ℕ):ℝ)^12 := hC _
      _ ≤ |C| * (2*(n:ℝ))^12 := by
        have h : ((n+1:ℕ):ℝ) ≤ 2*(n:ℝ) := by exact_mod_cast (by omega : n+1 ≤ 2*n)
        exact mul_le_mul (le_abs_self _) (pow_le_pow_left₀ (by positivity) h _)
          (by positivity) (abs_nonneg _)
      _ = _ := by ring
  have h : LSeriesSummable f (s+11) :=
    LSeriesSummable_of_sum_norm_bigO hO (by norm_num)
      (by rw [Complex.add_re, Complex.re_ofNat]; linarith)
  unfold LSeriesSummable at h
  refine h.congr fun n => ?_
  by_cases hn : n = 0
  · rw [hn, F_zero hs]; simp
  rw [LSeries.term_def, ite_eq_right hn, F, Complex.cpow_neg, div_eq_mul_inv]

lemma prime_small (hs : 1 < s.re) {p : ℕ} (hp : p.Prime) :
    ‖(p:ℂ)^(-s)‖ < 1 := by
  have h : Summable (riemannZetaSummandHom (Complex.ne_zero_of_one_lt_re hs)).toMonoidHom :=
    (summable_riemannZetaSummand hs).of_norm
  exact h.norm_lt_one hp.one_lt

lemma square_rec {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (tau (p^(k+2)) : ℂ)^2 =
      ((tau p : ℂ)^2 - 2 * (p:ℂ)^11) * (tau (p^(k+1)) : ℂ)^2 -
      ((p:ℂ)^11)^2 * (tau (p^k) : ℂ)^2 + 2 * ((p:ℂ)^11)^(k+2) := by
  suffices tau (p^(k+2))^2 =
      ((tau p)^2 - 2 * (p:ℤ)^11) * tau (p^(k+1))^2 -
      ((p:ℤ)^11)^2 * tau (p^k)^2 + 2 * ((p:ℤ)^11)^(k+2) by exact_mod_cast this
  rw [t_rec hp k, pow_succ ((p:ℤ)^11) (k+1)]
  linear_combination 2 * (p:ℤ)^11 * invariant hp k

lemma normalize {p : ℕ} (hp : p.Prime) :
    (p:ℂ)^11 * (p:ℂ)^(-(s+11)) = (p:ℂ)^(-s) := by
  have h : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [show (p:ℂ)^11 = (p:ℂ)^(11:ℂ) by norm_cast, ← Complex.cpow_add _ _ h]
  ring_nf

lemma F_pow (hs : 1 < s.re) (p k : ℕ) :
    F s (p^k) = (tau (p^k):ℂ)^2 * ((p:ℂ)^(-(s+11)))^k := by
  exact congrArg ((tau (p^k):ℂ)^2 * ·) (map_pow (riemannZetaSummandHom (sp hs)) p k)

def A (p : ℕ) : ℂ := (tau p : ℂ)^2 / (p:ℂ)^11

lemma F_rec (hs : 1 < s.re) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    F s (p^(k+2)) =
      (A p - 2) * (p:ℂ)^(-s) * F s (p^(k+1)) -
      ((p:ℂ)^(-s))^2 * F s (p^k) + 2 * ((p:ℂ)^(-s))^2 * ((p:ℂ)^(-s))^k := by
  have h : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [F_pow hs, F_pow hs, F_pow hs, square_rec hp, ← normalize (s := s) hp, A]
  field_simp
  ring


lemma power_series {v : ℕ → ℂ} {u a : ℂ}
    (hu : ‖u‖ < 1) (hv : Summable v) (v0 : v 0 = 1) (v1 : v 1 = a*u)
    (step : ∀ k : ℕ, v (k+2) = (a-2)*u * v (k+1) - u^2 * v k + 2*u^2 * u^k) :
    (1-u) * (1 - (a-2)*u + u^2) * (∑' k, v k) = 1 + u := by
  have h1 := (summable_nat_add_iff 1).mpr hv
  have h2 := (summable_nat_add_iff 2).mpr hv
  have hg := summable_geometric_of_norm_lt_one hu
  have e := (h2.hasSum.congr_fun (fun k => (step k).symm)).unique
    (((h1.hasSum.mul_left ((a-2)*u)).sub (hv.hasSum.mul_left (u^2))).add
      (hg.hasSum.mul_left (2*u^2)))
  have f0 := hv.tsum_eq_zero_add
  have f1 := h1.tsum_eq_zero_add
  rw [v0] at f0
  rw [zero_add, v1] at f1
  rw [tsum_geometric_of_norm_lt_one hu] at e
  have h : 1 - u ≠ 0 := sub_ne_zero.mpr (by intro he; rw [← he, norm_one] at hu; exact lt_irrefl _ hu)
  linear_combination (1-u)*e + (1-u)*(1-(a-2)*u)*f0 + (1-u)*f1 +
    2*u^2 * mul_inv_cancel₀ h

def den (s : ℂ) (p : ℕ) : ℂ :=
  let u := (p:ℂ)^(-s)
  (1-u) * (1 - (A p-2)*u + u^2)

lemma F_prime {p : ℕ} (hp : p.Prime) :
    F s p = A p * (p:ℂ)^(-s) := by
  have h : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [F, A, ← normalize (s := s) hp]
  field_simp

lemma local_id (hs : 1 < s.re) {p : ℕ} (hp : p.Prime) :
    den s p * (∑' k : ℕ, F s (p^k)) = 1 + (p:ℂ)^(-s) := by
  exact power_series (v := fun k => F s (p^k)) (a := A p) (prime_small hs hp)
    ((F_sum hs).comp_injective (Nat.pow_right_injective hp.one_lt))
    (by simp [F_one]) (by rw [pow_one, F_prime hp]) (F_rec hs hp)

lemma two_re (hs : 1 < s.re) : 1 < (2*s).re := by
  simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat]
  linarith

lemma one_sub_ne (hs : 1 < s.re) {p : ℕ} (hp : p.Prime) : 1 - (p:ℂ)^(-s) ≠ 0 := by
  have h := prime_small hs hp
  exact sub_ne_zero.mpr (fun e => by rw [← e, norm_one] at h; exact lt_irrefl _ h)

lemma den_ne (hs : 1 < s.re) {p : ℕ} (hp : p.Prime) : den s p ≠ 0 := by
  intro h
  have e := local_id hs hp
  rw [h, zero_mul] at e
  have z := prime_small hs hp
  have he := eq_neg_of_add_eq_zero_right e.symm
  rw [he, norm_neg, norm_one] at z
  exact lt_irrefl _ z

def fac (s : ℂ) (p : ℕ) : ℂ := if p.Prime then (den s p)⁻¹ else 1

lemma diag {f g : ℕ → ℂ} (hf : Summable f) (hg : Summable g) :
    Summable (fun n => f n * g n) :=
  by
    refine hf.norm.of_norm_bounded_eventually ?_
    filter_upwards [hg.norm.tendsto_cofinite_zero.eventually_le_const zero_lt_one] with n hn
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) hn

lemma inv_sum {g : ℕ → ℂ} (hg : Summable (fun n => g n - 1)) :
    Summable (fun n => (g n)⁻¹ - 1) := by
  refine (hg.norm.mul_left 2).of_norm_bounded_eventually ?_
  filter_upwards [hg.norm.tendsto_cofinite_zero.eventually_le_const
    (by norm_num : (0:ℝ) < 1/2)] with n hn
  have h := norm_sub_norm_le (1:ℂ) (g n)
  rw [norm_one, norm_sub_rev] at h
  have hpos : 0 < ‖g n‖ := by linarith
  have hne : g n ≠ 0 := norm_pos_iff.mp hpos
  rw [show (g n)⁻¹ - 1 = (1 - g n) / g n by field_simp, norm_div,
    norm_sub_rev, div_le_iff₀ hpos]
  nlinarith [norm_nonneg (g n - 1)]

lemma fac_sum (hs : 1 < s.re) : Summable (fun n => ‖fac s n - 1‖) := by
  let u := fun n : ℕ => (n:ℂ)^(-s)
  have hu : Summable u := (summable_riemannZetaSummand hs).of_norm
  have hf := F_sum hs
  have h2 := diag hu hu
  have ht := (((hu.sub hf).add (diag hu hf)).sub h2).sub (diag hu h2)
  let g := fun n : ℕ => if n.Prime then den s n else (1:ℂ)
  have h : Summable (fun n => g n - 1) := by
    refine ht.norm.of_norm_bounded fun n => ?_
    by_cases hn : n.Prime
    · dsimp only [g, u]
      rw [ite_eq_left hn, den, F_prime hn]
      exact le_of_eq (congrArg norm (by ring))
    · simp [g, hn]
  exact (inv_sum h).norm.congr fun n => by by_cases hp : n.Prime <;> simp [fac, g, hp]

lemma product (hs : 1 < s.re) :
    ∃ l : ℂ, l ≠ 0 ∧ HasProd (fac s) l := by
  have h : (fun p => 1 + (fac s p - 1)) = fac s := by funext p; ring
  have hm := multipliable_one_add_of_summable (f := fun p => fac s p - 1) (fac_sum hs)
  have hn := tprod_one_add_ne_zero_of_summable (f := fun p => fac s p - 1)
    (fun p => by
      rw [show 1 + (fac s p - 1) = fac s p by ring, fac]
      split
      · exact inv_ne_zero (den_ne hs ‹_›)
      · exact one_ne_zero) (fac_sum hs)
  rw [h] at hm hn
  exact ⟨_, hn, hm.hasProd⟩

lemma identity (hs : 1 < s.re) {l : ℂ} (hl : HasProd (fac s) l) :
    riemannZeta s * l = riemannZeta (2*s) * ∑' n, F s n := by
  have hf : HasProd (fun p : Nat.Primes => fac s p) l := by
    apply (hasProd_subtype_iff_mulIndicator (f := fac s) (s := {p : ℕ | p.Prime})).mpr
    refine hl.congr_fun fun p => ?_
    by_cases hp : p.Prime <;> simp [hp, fac]
  have hz := (riemannZeta_eulerProduct_hasProd hs).mul hf
  have he := EulerProduct.eulerProduct_hasProd (F_one (s := s)) (F_mul hs)
    (F_sum hs).norm (F_zero hs)
  refine hz.unique (((riemannZeta_eulerProduct_hasProd (two_re hs)).mul he).congr_fun ?_)
  rintro ⟨p, hp⟩
  change (1 - (p:ℂ)^(-s))⁻¹ * fac s p =
    (1 - (p:ℂ)^(-(2*s)))⁻¹ * ∑' k : ℕ, F s (p^k)
  rw [fac, ite_eq_left hp]
  have h := den_ne hs hp
  have h1 := one_sub_ne hs hp
  have h2 := one_sub_ne (two_re hs) hp
  have e : (p:ℂ)^(-(2*s)) = ((p:ℂ)^(-s))^2 := by
    rw [show -(2*s) = -s + -s by ring, Complex.cpow_add _ _ (by exact_mod_cast hp.ne_zero), sq]
  rw [← mul_inv, inv_eq_one_div, inv_mul_eq_div, div_eq_div_iff (mul_ne_zero h1 h) h2, one_mul]
  rw [e]
  linear_combination - (1-(p:ℂ)^(-s))*local_id hs hp

end ShimuraSS
end

open ShimuraSS

theorem Conjectures.Goldbach.Shimura1975SymmetricSquareEulerIdentity : (by
  classical
  exact
    let tau (n : ℕ) : ℤ :=
      (Finset.prod (Finset.Icc 1 n) (fun m => (1 - (Polynomial.X : Polynomial ℤ) ^ m) ^ 24)).coeff (n - 1)
    let fac := fun (s : ℂ) (p : ℕ) =>
      if Nat.Prime p then
        let u := (p : ℂ) ^ (-s)
        ((1 - u) * (1 - ((tau p : ℂ)^2 / (p : ℂ)^11 - 2) * u + u^2))⁻¹
      else (1 : ℂ)
    let d := fun (s : ℂ) (n : ℕ) => (tau (n+1) : ℂ)^2 * ((n : ℂ)+1)^(-(s+11))
    ∀ s : ℂ, 1 < s.re →
      Summable (fun p : ℕ => ‖fac s p - 1‖) ∧ Summable (d s) ∧
      ∃ l : ℂ, l ≠ 0 ∧ HasProd (fac s) l ∧
        riemannZeta s * l = riemannZeta (2*s) * ∑' n : ℕ, d s n) := by
  intro tau fac' d s hs
  have he : d s = fun n => F s (n+1) := by
    funext n
    dsimp only [d, F, tau, MordellReduction.tau]
    rw [Nat.cast_add, Nat.cast_one]
  rw [he]
  obtain ⟨l, hn, hl⟩ := product hs
  refine ⟨fac_sum hs, (summable_nat_add_iff 1).mpr (F_sum hs), l, hn, hl, ?_⟩
  have h := identity hs hl
  rw [(F_sum hs).tsum_eq_zero_add, F_zero hs, zero_add] at h
  exact h
