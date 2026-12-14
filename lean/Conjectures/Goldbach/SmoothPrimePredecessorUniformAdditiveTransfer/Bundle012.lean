import Mathlib
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle011

section
namespace SmoothPred

open ArithmeticFunction Finset
open scoped BigOperators

private noncomputable def vaughanCut (U : ℕ) (f : ArithmeticFunction ℝ) :
    ArithmeticFunction ℝ :=
  ⟨fun n => if n ≤ U then f n else 0, by simp [f.map_zero]⟩

@[simp] private lemma vaughanCut_apply (U : ℕ) (f : ArithmeticFunction ℝ) (n : ℕ) :
    vaughanCut U f n = if n ≤ U then f n else 0 := rfl


noncomputable def vaughanTail (U n : ℕ) : ℝ :=
  ∑ ℓ ∈ n.divisors.filter (fun ℓ => U < ℓ), vonMangoldt ℓ

private lemma vaughanTail_conv (U n : ℕ) :
    ((vonMangoldt - vaughanCut U vonMangoldt) * (zeta : ArithmeticFunction ℝ)) n =
      vaughanTail U n := by
  rw [ArithmeticFunction.coe_mul_zeta_apply, vaughanTail, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro ℓ _
  change vonMangoldt ℓ - vaughanCut U vonMangoldt ℓ =
    if U < ℓ then vonMangoldt ℓ else 0
  by_cases h : ℓ ≤ U
  · simp [h, not_lt_of_ge h]
  · simp [h, lt_of_not_ge h]

private lemma vaughanTail_eq_zero (U n : ℕ) (hn : n ≤ U) : vaughanTail U n = 0 := by
  rw [vaughanTail, Finset.sum_filter]
  apply Finset.sum_eq_zero
  intro ℓ hℓ
  have h := Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hℓ).2)
    (Nat.dvd_of_mem_divisors hℓ)
  simp [not_lt_of_ge (h.trans hn)]



private lemma vaughan_convolution (U : ℕ) :
    vonMangoldt =
      vaughanCut U vonMangoldt +
        vaughanCut U (moebius : ArithmeticFunction ℝ) * ArithmeticFunction.log -
        vaughanCut U (moebius : ArithmeticFunction ℝ) *
          (vaughanCut U vonMangoldt * (zeta : ArithmeticFunction ℝ)) +
        ((moebius : ArithmeticFunction ℝ) - vaughanCut U (moebius : ArithmeticFunction ℝ)) *
          ((vonMangoldt - vaughanCut U vonMangoldt) * (zeta : ArithmeticFunction ℝ)) := by
  let a := vaughanCut U (moebius : ArithmeticFunction ℝ)
  let b := vaughanCut U vonMangoldt
  change vonMangoldt = b + a * ArithmeticFunction.log - a * (b * (zeta : ArithmeticFunction ℝ)) +
    ((moebius : ArithmeticFunction ℝ) - a) * ((vonMangoldt - b) * (zeta : ArithmeticFunction ℝ))
  have hinv : (moebius : ArithmeticFunction ℝ) * (zeta : ArithmeticFunction ℝ) = 1 :=
    coe_moebius_mul_coe_zeta
  have hlog : vonMangoldt * (zeta : ArithmeticFunction ℝ) = ArithmeticFunction.log :=
    vonMangoldt_mul_zeta
  calc vonMangoldt
      = b + ((moebius : ArithmeticFunction ℝ) * (zeta : ArithmeticFunction ℝ)) *
          (vonMangoldt - b) := by
        rw [hinv, one_mul]
        abel
    _ = _ := by rw [← hlog]; ring



private lemma sum_product_interval (x X : ℕ) (D : Finset ℕ) (K : ℕ → ℕ)
    (hD : ∀ d ∈ D, 0 < d) (F : ℕ → ℕ → ℂ) :
    (∑ n ∈ Ioc x X, ∑ p ∈ n.divisorsAntidiagonal.filter
      (fun p => p.1 ∈ D ∧ K p.1 < p.2), F p.1 p.2) =
      ∑ d ∈ D, ∑ k ∈ Ioc (max (K d) (x / d)) (X / d), F d k := by
  rw [← Finset.sum_sigma (Ioc x X) (fun n => n.divisorsAntidiagonal.filter
      (fun p => p.1 ∈ D ∧ K p.1 < p.2)) (fun p => F p.2.1 p.2.2),
    ← Finset.sum_sigma D (fun d => Ioc (max (K d) (x / d)) (X / d)) (fun p => F p.1 p.2)]
  refine Finset.sum_bij (fun p _ => ⟨p.2.1, p.2.2⟩) ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨hn, hpair⟩ := mem_sigma.mp hp
    obtain ⟨hpair, hd, hK⟩ := mem_filter.mp hpair
    obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hn
    have hprod := (Nat.mem_divisorsAntidiagonal.mp hpair).1
    have hd0 := hD _ hd
    have hmul : p.2.2 * p.2.1 = p.1 := (mul_comm _ _).trans hprod
    have hx : x / p.2.1 < p.2.2 := (Nat.div_lt_iff_lt_mul hd0).mpr (hmul.symm ▸ hlo)
    have hX : p.2.2 ≤ X / p.2.1 := (Nat.le_div_iff_mul_le hd0).mpr (hmul.symm ▸ hhi)
    exact mem_sigma.mpr ⟨hd, mem_Ioc.mpr ⟨max_lt_iff.mpr ⟨hK, hx⟩, hX⟩⟩
  · intro p hp q hq heq
    have hp' := (Nat.mem_divisorsAntidiagonal.mp (mem_filter.mp (mem_sigma.mp hp).2).1).1
    have hq' := (Nat.mem_divisorsAntidiagonal.mp (mem_filter.mp (mem_sigma.mp hq).2).1).1
    have hd : p.2.1 = q.2.1 := congrArg Sigma.fst heq
    have hk : p.2.2 = q.2.2 := congrArg Sigma.snd heq
    have hpq : p.1 = q.1 := by rw [← hp', ← hq', hd, hk]
    exact Sigma.ext hpq (heq_of_eq (Prod.ext hd hk))
  · intro q hq
    obtain ⟨hd, hk⟩ := mem_sigma.mp hq
    obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hk
    obtain ⟨hK, hx⟩ := max_lt_iff.mp hlo
    have hd0 := hD _ hd
    have hprod_lo : x < q.1 * q.2 := by
      rw [mul_comm]
      exact (Nat.div_lt_iff_lt_mul hd0).mp hx
    have hprod_hi : q.1 * q.2 ≤ X := by
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hd0).mp hhi
    refine ⟨⟨q.1 * q.2, (q.1, q.2)⟩, mem_sigma.mpr ⟨mem_Ioc.mpr ⟨hprod_lo, hprod_hi⟩,
      mem_filter.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr
        ⟨rfl, ((Nat.zero_le x).trans_lt hprod_lo).ne'⟩, hd, hK⟩⟩, rfl⟩
  · intro p _
    rfl

private lemma sum_convolution_on (x X : ℕ) (D : Finset ℕ) (K : ℕ → ℕ)
    (hD : ∀ d ∈ D, 0 < d) (f g : ArithmeticFunction ℝ) (A B : ℕ → ℝ) (H : ℕ → ℂ)
    (hcoef : ∀ n ∈ Ioc x X, ∀ p ∈ n.divisorsAntidiagonal,
      f p.1 * g p.2 = if p.1 ∈ D ∧ K p.1 < p.2 then A p.1 * B p.2 else 0) :
    (∑ n ∈ Ioc x X, ((f * g) n : ℂ) * H n) =
      ∑ d ∈ D, (A d : ℂ) * ∑ k ∈ Ioc (max (K d) (x / d)) (X / d), (B k : ℂ) * H (d * k) := by
  calc
    _ = ∑ n ∈ Ioc x X, ∑ p ∈ n.divisorsAntidiagonal.filter
        (fun p => p.1 ∈ D ∧ K p.1 < p.2), (A p.1 : ℂ) * ((B p.2 : ℂ) * H (p.1 * p.2)) := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [ArithmeticFunction.mul_apply, Complex.ofReal_sum, Finset.sum_mul, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro p hp
      rw [hcoef n hn p hp]
      by_cases h : p.1 ∈ D ∧ K p.1 < p.2
      · simp [h, Complex.ofReal_mul, (Nat.mem_divisorsAntidiagonal.mp hp).1, mul_assoc]
      · simp [h]
    _ = _ := by
      rw [sum_product_interval x X D K hD
        (fun d k => (A d : ℂ) * ((B k : ℂ) * H (d * k)))]
      simp only [Finset.mul_sum]

private lemma sum_cut_convolution (U x X : ℕ) (f g : ArithmeticFunction ℝ) (H : ℕ → ℂ) :
    (∑ n ∈ Ioc x X, ((vaughanCut U f * g) n : ℂ) * H n) =
      ∑ d ∈ Icc 1 U, (f d : ℂ) * ∑ k ∈ Ioc (x / d) (X / d), (g k : ℂ) * H (d * k) := by
  have h := sum_convolution_on x X (Icc 1 U) (fun _ => 0)
    (fun _ hd => (mem_Icc.mp hd).1) (vaughanCut U f) g f g H (by
      intro n hn p hp
      obtain ⟨hprod, hn0⟩ := Nat.mem_divisorsAntidiagonal.mp hp
      have hp0 : p.1 * p.2 ≠ 0 := hprod.symm ▸ hn0
      have hd : 1 ≤ p.1 := Nat.pos_of_ne_zero (left_ne_zero_of_mul hp0)
      have hk : 0 < p.2 := Nat.pos_of_ne_zero (right_ne_zero_of_mul hp0)
      by_cases hU : p.1 ≤ U <;> simp [mem_Icc, hd, hk, hU])
  simpa only [zero_max] using h

private lemma sum_tail_convolution (U x X : ℕ) (H : ℕ → ℂ) :
    (∑ n ∈ Ioc x X,
      ((((moebius : ArithmeticFunction ℝ) - vaughanCut U (moebius : ArithmeticFunction ℝ)) *
        ((vonMangoldt - vaughanCut U vonMangoldt) * (zeta : ArithmeticFunction ℝ))) n : ℂ) *
        H n) =
      ∑ m ∈ Ioc U X, ((moebius : ArithmeticFunction ℝ) m : ℂ) *
        ∑ n ∈ Ioc (max U (x / m)) (X / m), (vaughanTail U n : ℂ) * H (m * n) := by
  apply sum_convolution_on x X (Ioc U X) (fun _ => U)
    (fun m hm => (Nat.zero_le U).trans_lt (mem_Ioc.mp hm).1)
  intro n hn p hp
  obtain ⟨hprod, hn0⟩ := Nat.mem_divisorsAntidiagonal.mp hp
  have hp0 : p.1 * p.2 ≠ 0 := hprod.symm ▸ hn0
  have hk : 1 ≤ p.2 := Nat.pos_of_ne_zero (right_ne_zero_of_mul hp0)
  have hdX : p.1 ≤ X := calc
    p.1 = p.1 * 1 := (mul_one _).symm
    _ ≤ p.1 * p.2 := Nat.mul_le_mul_left _ hk
    _ = n := hprod
    _ ≤ X := (mem_Ioc.mp hn).2
  change (((moebius : ArithmeticFunction ℝ) p.1) -
      vaughanCut U (moebius : ArithmeticFunction ℝ) p.1) *
      ((vonMangoldt - vaughanCut U vonMangoldt) * (zeta : ArithmeticFunction ℝ)) p.2 =
    if p.1 ∈ Ioc U X ∧ U < p.2 then
      (moebius : ArithmeticFunction ℝ) p.1 * vaughanTail U p.2 else 0
  rw [vaughanTail_conv]
  by_cases hU : U < p.1
  · by_cases hK : U < p.2
    · simp [mem_Ioc, hU, hdX, hK, not_le_of_gt hU]
    · simp [mem_Ioc, hK, vaughanTail_eq_zero U p.2 (le_of_not_gt hK)]
  · simp [mem_Ioc, hU, le_of_not_gt hU]



theorem vaughan_exact (U x X : ℕ) (hUx : U ≤ x) (H : ℕ → ℂ) :
    (∑ n ∈ Ioc x X, (vonMangoldt n : ℂ) * H n) =
      (∑ d ∈ Icc 1 U, ((moebius d : ℤ) : ℂ) *
        ∑ k ∈ Ioc (x / d) (X / d), (Real.log (k : ℝ) : ℂ) * H (d * k)) -
      (∑ d ∈ Icc 1 U, ((moebius d : ℤ) : ℂ) *
        ∑ ℓ ∈ Icc 1 U, (vonMangoldt ℓ : ℂ) *
          ∑ k ∈ Ioc (x / (d * ℓ)) (X / (d * ℓ)), H (d * ℓ * k)) +
      (∑ m ∈ Ioc U X, ((moebius m : ℤ) : ℂ) *
        ∑ n ∈ Ioc (max U (x / m)) (X / m), (vaughanTail U n : ℂ) * H (m * n)) := by
  let a := vaughanCut U (moebius : ArithmeticFunction ℝ)
  let b := vaughanCut U vonMangoldt
  let z : ArithmeticFunction ℝ := zeta
  let c := ((moebius : ArithmeticFunction ℝ) - a) * ((vonMangoldt - b) * z)
  have hweighted :
      (∑ n ∈ Ioc x X, (vonMangoldt n : ℂ) * H n) =
        (∑ n ∈ Ioc x X, ((a * ArithmeticFunction.log) n : ℂ) * H n) -
        (∑ n ∈ Ioc x X, ((a * (b * z)) n : ℂ) * H n) +
        (∑ n ∈ Ioc x X, (c n : ℂ) * H n) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    have hUn : U < n := hUx.trans_lt (mem_Ioc.mp hn).1
    have hb : b n = 0 := by simp [b, not_le_of_gt hUn]
    have hpoint := congrArg (fun f : ArithmeticFunction ℝ => f n) (vaughan_convolution U)
    change vonMangoldt n = b n + (a * ArithmeticFunction.log) n - (a * (b * z)) n + c n at hpoint
    rw [hb, zero_add] at hpoint
    rw [hpoint, Complex.ofReal_add, Complex.ofReal_sub, add_mul, sub_mul]
  have hfirst := sum_cut_convolution U x X (moebius : ArithmeticFunction ℝ)
    ArithmeticFunction.log H
  have hthird := sum_tail_convolution U x X H
  rw [hweighted, hfirst, hthird]
  have hsecond :
      (∑ n ∈ Ioc x X, ((a * (b * z)) n : ℂ) * H n) =
        ∑ d ∈ Icc 1 U, ((moebius : ArithmeticFunction ℝ) d : ℂ) *
          ∑ ℓ ∈ Icc 1 U, (vonMangoldt ℓ : ℂ) *
            ∑ k ∈ Ioc (x / (d * ℓ)) (X / (d * ℓ)), H (d * ℓ * k) := by
    rw [show a = vaughanCut U (moebius : ArithmeticFunction ℝ) from rfl, sum_cut_convolution]
    apply Finset.sum_congr rfl
    intro d _
    rw [show b = vaughanCut U vonMangoldt from rfl, sum_cut_convolution]
    congr 1
    apply Finset.sum_congr rfl
    intro ℓ _
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    have hk0 : k ≠ 0 := ((Nat.zero_le _).trans_lt (mem_Ioc.mp hk).1).ne'
    simp [z, ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, hk0, mul_assoc]
  rw [hsecond]
  simp only [ArithmeticFunction.intCoe_apply, Complex.ofReal_intCast, ArithmeticFunction.log_apply]

end SmoothPred

end


section
namespace SmoothPred

open ArithmeticFunction Finset
open scoped BigOperators Classical


def Rough (Z n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ n → Z < p


noncomputable def rough (Z n : ℕ) : ℂ :=
  if Rough Z n then 1 else 0

theorem rough_mul_iff (Z a b : ℕ) : Rough Z (a * b) ↔ Rough Z a ∧ Rough Z b := by
  constructor
  · intro h
    exact ⟨fun p hp hpa => h p hp (hpa.trans (dvd_mul_right a b)),
      fun p hp hpb => h p hp (hpb.trans (dvd_mul_left b a))⟩
  · rintro ⟨ha, hb⟩ p hp hab
    exact (hp.dvd_mul.mp hab).elim (ha p hp) (hb p hp)

@[simp] theorem rough_one (Z : ℕ) : rough Z 1 = 1 := by
  have h : Rough Z 1 := fun _ hp hdiv => (hp.not_dvd_one hdiv).elim
  simp [rough, h]

theorem rough_mul (Z a b : ℕ) : rough Z (a * b) = rough Z a * rough Z b := by
  by_cases ha : Rough Z a <;> by_cases hb : Rough Z b <;>
    simp [rough, rough_mul_iff, ha, hb]

theorem vaughanTail_nonneg (U n : ℕ) : 0 ≤ vaughanTail U n := by
  unfold vaughanTail
  exact Finset.sum_nonneg fun _ _ => vonMangoldt_nonneg

theorem vaughanTail_le_log (U n : ℕ) : vaughanTail U n ≤ Real.log (n : ℝ) := by
  rw [vaughanTail, ← vonMangoldt_sum]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ =>
    vonMangoldt_nonneg)


noncomputable def roughVaughanLog (U x X Z : ℕ) (H : ℕ → ℂ) : ℂ :=
  ∑ d ∈ Icc 1 U, ((moebius d : ℤ) : ℂ) * rough Z d *
    ∑ k ∈ Ioc (x / d) (X / d), rough Z k * (Real.log (k : ℝ) : ℂ) * H (d * k)


noncomputable def roughVaughanShort (U x X Z : ℕ) (H : ℕ → ℂ) : ℂ :=
  ∑ d ∈ Icc 1 U, ∑ ℓ ∈ Icc 1 U, ((moebius d : ℤ) : ℂ) * (vonMangoldt ℓ : ℂ) *
    rough Z (d * ℓ) *
      ∑ k ∈ Ioc (x / (d * ℓ)) (X / (d * ℓ)), rough Z k * H (d * ℓ * k)


noncomputable def roughVaughanLong (U x X Z : ℕ) (H : ℕ → ℂ) : ℂ :=
  ∑ m ∈ Ioc U X, ((moebius m : ℤ) : ℂ) * rough Z m *
    ∑ n ∈ Ioc (max U (x / m)) (X / m), (vaughanTail U n : ℂ) * rough Z n * H (m * n)


noncomputable def roughVaughanError (x X Z : ℕ) (H : ℕ → ℂ) : ℂ :=
  ∑ n ∈ (Ioc x X).filter (fun n => ¬ Rough Z n), (vonMangoldt n : ℂ) * H n

theorem rough_vaughan_split (U x X Z : ℕ) (hUx : U ≤ x) (H : ℕ → ℂ) :
    (∑ n ∈ Ioc x X, (vonMangoldt n : ℂ) * (rough Z n * H n)) =
      roughVaughanLog U x X Z H - roughVaughanShort U x X Z H +
      roughVaughanLong U x X Z H := by
  rw [vaughan_exact U x X hUx (fun n => rough Z n * H n)]
  have hlog :
      (∑ d ∈ Icc 1 U, ((moebius d : ℤ) : ℂ) *
        ∑ k ∈ Ioc (x / d) (X / d), (Real.log (k : ℝ) : ℂ) * (rough Z (d * k) * H (d * k))) =
      roughVaughanLog U x X Z H := by
    simp only [roughVaughanLog, Finset.mul_sum, rough_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hshort :
      (∑ d ∈ Icc 1 U, ((moebius d : ℤ) : ℂ) *
        ∑ ℓ ∈ Icc 1 U, (vonMangoldt ℓ : ℂ) *
          ∑ k ∈ Ioc (x / (d * ℓ)) (X / (d * ℓ)), rough Z (d * ℓ * k) * H (d * ℓ * k)) =
      roughVaughanShort U x X Z H := by
    simp only [roughVaughanShort, Finset.mul_sum, rough_mul]
    exact Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hlong :
      (∑ m ∈ Ioc U X, ((moebius m : ℤ) : ℂ) *
        ∑ n ∈ Ioc (max U (x / m)) (X / m),
          (vaughanTail U n : ℂ) * (rough Z (m * n) * H (m * n))) =
      roughVaughanLong U x X Z H := by
    simp only [roughVaughanLong, Finset.mul_sum, rough_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [hlog, hshort, hlong]

theorem rough_vaughan_exact (U x X Z : ℕ) (hUx : U ≤ x) (H : ℕ → ℂ) :
    (∑ n ∈ Ioc x X, (vonMangoldt n : ℂ) * H n) =
      roughVaughanLog U x X Z H - roughVaughanShort U x X Z H +
      roughVaughanLong U x X Z H + roughVaughanError x X Z H := by
  rw [← rough_vaughan_split U x X Z hUx H, roughVaughanError]
  have hrough :
      (∑ n ∈ (Ioc x X).filter (Rough Z), (vonMangoldt n : ℂ) * H n) =
        ∑ n ∈ Ioc x X, (vonMangoldt n : ℂ) * (rough Z n * H n) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    by_cases hn : Rough Z n <;> simp [rough, hn]
  rw [← hrough, Finset.sum_filter_add_sum_filter_not]

private theorem prime_rough_iff (Z n : ℕ) (hn : n.Prime) : Rough Z n ↔ Z < n := by
  constructor
  · intro h
    exact h n hn dvd_rfl
  · intro h p hp hpn
    have heq : p = n := ((Nat.dvd_prime hn).mp hpn).resolve_left hp.ne_one
    exact heq.symm ▸ h

private theorem rough_error_mass_le (x X Z : ℕ) :
    (∑ n ∈ (Ioc x X).filter (fun n => ¬ Rough Z n), vonMangoldt n) ≤
      (Z : ℝ) * Real.log (X : ℝ) + (Chebyshev.psi X - Chebyshev.theta X) := by
  let s := (Ioc x X).filter (fun n => ¬ Rough Z n)
  have hprime : (∑ n ∈ s.filter Nat.Prime, vonMangoldt n) ≤ (Z : ℝ) * Real.log (X : ℝ) := by
    have hcard : (s.filter Nat.Prime).card ≤ Z := by
      calc
        (s.filter Nat.Prime).card ≤ (Icc 1 Z).card := by
          apply Finset.card_le_card
          intro n hn
          obtain ⟨hs, hp⟩ := mem_filter.mp hn
          have hnot := (mem_filter.mp hs).2
          exact mem_Icc.mpr ⟨hp.pos, le_of_not_gt (fun h => hnot ((prime_rough_iff Z n hp).mpr h))⟩
        _ = Z := by simp [Nat.card_Icc]
    calc
      (∑ n ∈ s.filter Nat.Prime, vonMangoldt n) ≤
          ∑ n ∈ s.filter Nat.Prime, Real.log (X : ℝ) := by
        apply Finset.sum_le_sum
        intro n hn
        obtain ⟨hs, hp⟩ := mem_filter.mp hn
        have hX := (mem_Ioc.mp (mem_filter.mp hs).1).2
        rw [vonMangoldt_apply_prime hp]
        exact Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hX)
      _ = ((s.filter Nat.Prime).card : ℝ) * Real.log (X : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Real.log_natCast_nonneg X)
  have hcomp : (∑ n ∈ s.filter (fun n => ¬ n.Prime), vonMangoldt n) ≤
      Chebyshev.psi X - Chebyshev.theta X := by
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro n hn
      obtain ⟨hs, hnp⟩ := mem_filter.mp hn
      obtain ⟨hlo, hhi⟩ := mem_Ioc.mp (mem_filter.mp hs).1
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.zero_le x).trans_lt hlo, hhi⟩, hnp⟩
    · intro _ _ _
      exact vonMangoldt_nonneg
  change (∑ n ∈ s, vonMangoldt n) ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not s Nat.Prime vonMangoldt]
  exact add_le_add hprime hcomp


theorem norm_roughVaughanError_le (x X Z : ℕ) (H : ℕ → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hH : ∀ n ∈ Ioc x X, ‖H n‖ ≤ M) :
    ‖roughVaughanError x X Z H‖ ≤
      M * ((Z : ℝ) * Real.log (X : ℝ) + (Chebyshev.psi X - Chebyshev.theta X)) := by
  let s := (Ioc x X).filter (fun n => ¬ Rough Z n)
  change ‖∑ n ∈ s, (vonMangoldt n : ℂ) * H n‖ ≤ _
  calc
    ‖∑ n ∈ s, (vonMangoldt n : ℂ) * H n‖ ≤
        ∑ n ∈ s, ‖(vonMangoldt n : ℂ) * H n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ s, M * vonMangoldt n := by
      apply Finset.sum_le_sum
      intro n hn
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg, mul_comm M]
      exact mul_le_mul_of_nonneg_left (hH n (mem_filter.mp hn).1) vonMangoldt_nonneg
    _ = M * ∑ n ∈ s, vonMangoldt n := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (rough_error_mass_le x X Z) hM

end SmoothPred

end


section
namespace SmoothPred

open Filter Finset Sieve
open scoped BigOperators Classical

private theorem prime_dvd_primorial_iff {p y : ℕ} (hp : p.Prime) :
    p ∣ primorial y ↔ p ≤ y := by
  constructor
  · intro h
    have hmem : p ∈ (primorial y).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, h, primorial_ne_zero y⟩
    rw [primeFactors_primorial] at hmem
    exact (Nat.mem_primesLE.mp hmem).1
  · intro h
    have hmem : p ∈ (primorial y).primeFactors := by
      rw [primeFactors_primorial]
      exact Nat.mem_primesLE.mpr ⟨h, hp⟩
    exact (Nat.mem_primeFactors.mp hmem).2.1

private theorem rough_survives_primorial {Z y n : ℕ} (hyZ : y ≤ Z) (hn : Rough Z n) :
    (n * (primorial y * n + 1)).Coprime (primorial y) := by
  apply Nat.coprime_of_dvd
  intro p hp hpProd hpP
  rcases hp.dvd_mul.mp hpProd with hpn | hpShift
  · exact (not_lt_of_ge ((prime_dvd_primorial_iff hp).mp hpP |>.trans hyZ)) (hn p hp hpn)
  · have hpMul : p ∣ primorial y * n := hpP.trans (dvd_mul_right _ _)
    exact hp.not_dvd_one ((Nat.dvd_add_iff_right hpMul).mpr hpShift)

private theorem primorial_log_le_denominator (y : ℕ) (hy : 2 ≤ y) :
    Real.log ((y : ℝ) + 1) ≤ 2 * denominator (primorial y) (primorial y) (y ^ 8) := by
  have hm : 2 ∣ primorial y := (prime_dvd_primorial_iff Nat.prime_two).mpr hy


  have hmass : mass (primorial y) y = ∏ p ∈ y.primesLE, (1 - (p : ℝ)⁻¹)⁻¹ := by
    unfold mass
    apply Finset.prod_congr rfl
    intro p hp
    obtain ⟨hpy, hpPrime⟩ := Nat.mem_primesLE.mp hp
    have hpP : p ∣ primorial y := (prime_dvd_primorial_iff hpPrime).mpr hpy
    have hdenom : 0 < 1 - rho (primorial y) p :=
      sub_pos.mpr (rho_bounds (primorial y) hm p hpPrime).2
    calc
      _ = (1 - rho (primorial y) p)⁻¹ := by
        unfold wgt
        field_simp [hdenom.ne'] <;> ring
      _ = _ := by rw [rho, nu_prime (primorial y) p hpPrime, ite_eq_left hpP, one_div]
  calc
    _ ≤ ∏ p ∈ y.primesLE, (1 - (p : ℝ)⁻¹)⁻¹ := harmonic_product y
    _ = mass (primorial y) y := hmass.symm
    _ ≤ _ := retained (primorial y) y hm hy


theorem rough_count_le (N y Z : ℕ) (hy : 2 ≤ y) (hyZ : y ≤ Z) :
    (((Icc 1 N).filter (Rough Z)).card : ℝ) ≤
      (N : ℝ) * (2 / Real.log ((y : ℝ) + 1)) + ((y ^ 8 : ℕ) : ℝ) ^ 4 := by
  let S := (Icc 1 N).filter (Rough Z)
  let D := denominator (primorial y) (primorial y) (y ^ 8)
  have hm : 2 ∣ primorial y := (prime_dvd_primorial_iff Nat.prime_two).mpr hy
  have hD : Real.log ((y : ℝ) + 1) ≤ 2 * D := primorial_log_le_denominator y hy
  have hyR : (2 : ℝ) ≤ y := by exact_mod_cast hy
  have hlog : 0 < Real.log ((y : ℝ) + 1) := Real.log_pos (by linarith)
  have hDpos : 0 < D := by linarith
  have hinv : 1 / D ≤ 2 / Real.log ((y : ℝ) + 1) := by
    apply (div_le_div_iff₀ hDpos hlog).mpr
    simpa only [one_mul] using hD
  calc
    _ ≤ (N : ℝ) * (1 / D) + ((y ^ 8 : ℕ) : ℝ) ^ 4 := by
      exact survivors_card N (primorial y) y hm hy S (Finset.filter_subset _ _)
        (fun _ hn => rough_survives_primorial hyZ (Finset.mem_filter.mp hn).2)
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hinv (Nat.cast_nonneg N)) le_rfl


theorem rough_count_le_three (N Z : ℕ) (hZ : 2 ≤ Z)
    (hscale : (Z : ℝ) ^ 32 * Real.log (Z : ℝ) ≤ (N : ℝ)) :
    (((Icc 1 N).filter (Rough Z)).card : ℝ) ≤ 3 * (N : ℝ) / Real.log (Z : ℝ) := by
  have hZR : (2 : ℝ) ≤ Z := by exact_mod_cast hZ
  have hZpos : 0 < (Z : ℝ) := by linarith
  have hlog : 0 < Real.log (Z : ℝ) := Real.log_pos (by linarith)
  have hlog_le : Real.log (Z : ℝ) ≤ Real.log ((Z : ℝ) + 1) :=
    Real.log_le_log hZpos (by linarith)
  have hratio : 2 / Real.log ((Z : ℝ) + 1) ≤ 2 / Real.log (Z : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) hlog hlog_le
  have herr : ((Z ^ 8 : ℕ) : ℝ) ^ 4 ≤ (N : ℝ) / Real.log (Z : ℝ) := by
    rw [Nat.cast_pow, ← pow_mul, le_div_iff₀ hlog]
    exact hscale
  calc
    _ ≤ (N : ℝ) * (2 / Real.log ((Z : ℝ) + 1)) + ((Z ^ 8 : ℕ) : ℝ) ^ 4 :=
      rough_count_le N Z Z hZ le_rfl
    _ ≤ (N : ℝ) * (2 / Real.log (Z : ℝ)) + (N : ℝ) / Real.log (Z : ℝ) :=
      (add_le_add (mul_le_mul_of_nonneg_left hratio (Nat.cast_nonneg N)) herr)
    _ = _ := by ring



theorem eventually_rough_count_le_three (Z N : ℕ → ℕ) (C δ : ℝ)
    (hC : 0 < C) (hδ : 0 < δ)
    (hZ : ∀ᶠ x : ℕ in atTop, 2 ≤ Z x)
    (hsub : ∀ α : ℝ, 0 < α → ∀ᶠ x : ℕ in atTop, (Z x : ℝ) ≤ (x : ℝ) ^ α)
    (hN : ∀ᶠ x : ℕ in atTop, C * (x : ℝ) ^ δ ≤ (N x : ℝ)) :
    ∀ᶠ x : ℕ in atTop,
      (((Icc 1 (N x)).filter (Rough (Z x))).card : ℝ) ≤ 3 * (N x : ℝ) / Real.log (Z x : ℝ) := by
  have hhalf : 0 < δ / 2 := by positivity
  have hgrowth : ∀ᶠ x : ℕ in atTop, 1 / C ≤ (x : ℝ) ^ (δ / 2) :=
    ((tendsto_rpow_atTop hhalf).comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop _
  filter_upwards [hZ, hsub (δ / 66) (by positivity), hN, hgrowth,
    eventually_ge_atTop (1 : ℕ)] with x hz hza hn hg hx
  have hxpos : 0 < (x : ℝ) := by exact_mod_cast (show 0 < x from hx)
  have hzpos : 0 < (Z x : ℝ) := by exact_mod_cast (show 0 < Z x by omega)
  have hzlog : Real.log (Z x : ℝ) ≤ (Z x : ℝ) :=
    (Real.log_le_sub_one_of_pos hzpos).trans (sub_le_self _ zero_le_one)
  have hpowers := pow_le_pow_left₀ (Nat.cast_nonneg (Z x)) hza 33
  have hExponent : δ / 66 * ((33 : ℕ) : ℝ) = δ / 2 := by
    norm_num
    ring
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg x), hExponent] at hpowers
  have hcoef : 1 ≤ C * (x : ℝ) ^ (δ / 2) := by
    simpa only [mul_comm] using (div_le_iff₀ hC).mp hg
  apply rough_count_le_three (N x) (Z x) hz
  calc
    (Z x : ℝ) ^ 32 * Real.log (Z x : ℝ) ≤ (Z x : ℝ) ^ 33 := by
      rw [show (33 : ℕ) = 32 + 1 from rfl, pow_succ]
      exact mul_le_mul_of_nonneg_left hzlog (by positivity)
    _ ≤ (x : ℝ) ^ (δ / 2) := hpowers
    _ ≤ (C * (x : ℝ) ^ (δ / 2)) * (x : ℝ) ^ (δ / 2) := by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg (Nat.cast_nonneg x) _)
    _ = C * (x : ℝ) ^ δ := by
      rw [mul_assoc, ← Real.rpow_add hxpos, show δ / 2 + δ / 2 = δ by ring]
    _ ≤ (N x : ℝ) := hn

end SmoothPred

end
