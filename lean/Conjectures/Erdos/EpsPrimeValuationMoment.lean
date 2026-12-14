import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace EpsPrimeValuationMomentAux

private def w (s : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => (s - 1) * s ^ k

private lemma w_nonneg {s : ℝ} (hs : 1 < s) (k : ℕ) : 0 ≤ w s k := by
  cases k with
  | zero => simp [w]
  | succ k =>
    simp only [w]
    exact mul_nonneg (by linarith) (by positivity)

private lemma sum_w_range (s : ℝ) (v : ℕ) :
    Finset.sum (Finset.range (v + 1)) (w s) = s ^ v := by
  induction v with
  | zero => simp [w]
  | succ v ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [w]
    ring

private lemma geom_sum_mul_one_sub (r : ℝ) (M : ℕ) :
    (1 - r) * Finset.sum (Finset.range M) (fun j => r ^ j) = 1 - r ^ M := by
  induction M with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

private lemma pow_sum_eq_prod_pow {α : Type*} [DecidableEq α] (S : Finset α) (f : α → ℕ) (s : ℝ) :
    s ^ (Finset.sum S f) = Finset.prod S (fun x => s ^ f x) := by
  induction S using Finset.induction with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, pow_add, ih]

private lemma pow_factorization_eq_sum {s : ℝ} {p t M : ℕ}
    (hp : p.Prime) (ht0 : t ≠ 0) (htM : t ≤ M) :
    s ^ (t.factorization p) =
      Finset.sum (Finset.range (M + 1)) (fun k => if p ^ k ∣ t then w s k else 0) := by
  have hvle : t.factorization p ≤ M := by
    have hpow : p ^ (t.factorization p) ≤ t :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero ht0) (Nat.ordProj_dvd t p)
    have h2 : t.factorization p < 2 ^ (t.factorization p) := Nat.lt_two_pow_self
    have h2p : 2 ^ (t.factorization p) ≤ p ^ (t.factorization p) :=
      Nat.pow_le_pow_left hp.two_le _
    omega
  have hfilter :
      Finset.sum (Finset.range (M + 1)) (fun k => if p ^ k ∣ t then w s k else 0) =
        Finset.sum (Finset.range (t.factorization p + 1)) (w s) := by
    rw [← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, hp.pow_dvd_iff_le_factorization ht0]
    omega
  rw [hfilter, sum_w_range]

private lemma card_multiples_Icc_le (M d : ℕ) (hd : 0 < d) :
    (((Finset.Icc 1 M).filter (fun t => d ∣ t)).card : ℝ) ≤ (M : ℝ) / (d : ℝ) := by
  have hcard : ((Finset.Icc 1 M).filter (fun t => d ∣ t)).card ≤ M / d := by
    have hinj :
        Set.InjOn (fun t : ℕ => t / d)
          (((Finset.Icc 1 M).filter (fun t => d ∣ t) : Finset ℕ) : Set ℕ) := by
      intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_filter] at hx hy
      dsimp only at hxy
      calc
        x = x / d * d := (Nat.div_mul_cancel hx.2).symm
        _ = y / d * d := by rw [hxy]
        _ = y := Nat.div_mul_cancel hy.2
    have hmaps :
        Set.MapsTo (fun t : ℕ => t / d)
          (((Finset.Icc 1 M).filter (fun t => d ∣ t) : Finset ℕ) : Set ℕ)
          ((Finset.Icc 1 (M / d) : Finset ℕ) : Set ℕ) := by
      intro x hx
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hx ⊢
      constructor
      · have hdx : d ≤ x := Nat.le_of_dvd (by omega) hx.2
        exact (Nat.le_div_iff_mul_le hd).mpr (by simpa using hdx)
      · exact Nat.div_le_div_right hx.1.2
    have hle := Finset.card_le_card_of_injOn (fun t => t / d) hmaps hinj
    simpa [Nat.card_Icc] using hle
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [le_div_iff₀ hdR]
  have h1 : (((Finset.Icc 1 M).filter (fun t => d ∣ t)).card : ℝ) * (d : ℝ) ≤
      ((M / d : ℕ) : ℝ) * (d : ℝ) := by
    gcongr
  have h2 : ((M / d : ℕ) : ℝ) * (d : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self M d
  exact h1.trans h2

private lemma prime_factor_sum_le {p M : ℕ} {s : ℝ}
    (hp : p.Prime) (hs1 : 1 < s) (hs2 : s < 2) :
    Finset.sum (Finset.range (M + 1)) (fun k => w s k / (p : ℝ) ^ k) ≤
      ((p : ℝ) - 1) / ((p : ℝ) - s) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  have hps : (0 : ℝ) < (p : ℝ) - s := by linarith
  have hsum :
      Finset.sum (Finset.range (M + 1)) (fun k => w s k / (p : ℝ) ^ k) =
        1 + ((s - 1) / (p : ℝ)) * Finset.sum (Finset.range M) (fun j => (s / (p : ℝ)) ^ j) := by
    rw [Finset.sum_range_succ']
    simp only [w, pow_zero, div_one, add_comm]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [pow_succ', div_pow]
    field_simp [ne_of_gt hp0]
  rw [hsum]
  have hr_lt : s / (p : ℝ) < 1 := (div_lt_one hp0).mpr (by linarith)
  have hr_nonneg : 0 ≤ s / (p : ℝ) := by positivity
  have hgeom :
      Finset.sum (Finset.range M) (fun j => (s / (p : ℝ)) ^ j) ≤ 1 / (1 - s / (p : ℝ)) := by
    have hden : 0 < 1 - s / (p : ℝ) := by linarith
    have hpow : 0 ≤ (s / (p : ℝ)) ^ M := pow_nonneg hr_nonneg M
    have hid := geom_sum_mul_one_sub (s / (p : ℝ)) M
    rw [le_div_iff₀ hden, mul_comm]
    linarith
  have hc_nonneg : 0 ≤ (s - 1) / (p : ℝ) := div_nonneg (by linarith) (le_of_lt hp0)
  have hstep :
      1 + ((s - 1) / (p : ℝ)) * Finset.sum (Finset.range M) (fun j => (s / (p : ℝ)) ^ j) ≤
        1 + ((s - 1) / (p : ℝ)) * (1 / (1 - s / (p : ℝ))) := by
    gcongr
  have heq : 1 + ((s - 1) / (p : ℝ)) * (1 / (1 - s / (p : ℝ))) = ((p : ℝ) - 1) / ((p : ℝ) - s) := by
    have h1 : (1 : ℝ) - s / (p : ℝ) = ((p : ℝ) - s) / (p : ℝ) := by
      field_simp [ne_of_gt hp0]
    rw [h1]
    field_simp [ne_of_gt hp0, ne_of_gt hps]
    ring
  linarith

private lemma prod_dvd_of_pairwise_coprime {α : Type*} [DecidableEq α]
    (S : Finset α) (f : α → ℕ) (t : ℕ)
    (hcop : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Nat.Coprime (f a) (f b))
    (hdvd : ∀ a ∈ S, f a ∣ t) :
    Finset.prod S f ∣ t := by
  induction S using Finset.induction with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha]
    have hcop_prod : Nat.Coprime (f a) (Finset.prod S f) :=
      Nat.Coprime.prod_right fun b hb =>
        hcop a (Finset.mem_insert_self a S) b (Finset.mem_insert_of_mem hb) (fun h => ha (h ▸ hb))
    have h1 : f a ∣ t := hdvd a (Finset.mem_insert_self a S)
    have h2 : Finset.prod S f ∣ t :=
      ih (fun x hx y hy hxy => hcop x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy)
        (fun x hx => hdvd x (Finset.mem_insert_of_mem hx))
    exact hcop_prod.mul_dvd_of_dvd_of_dvd h1 h2

private lemma prime_pow_prod_dvd_iff {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (e : P → ℕ) (t : ℕ) :
    (Finset.prod Finset.univ (fun p : P => p.1 ^ e p) ∣ t) ↔
      ∀ p : P, p.1 ^ e p ∣ t := by
  constructor
  · intro hdvd p
    exact dvd_trans (Finset.dvd_prod_of_mem (fun q : P => q.1 ^ e q) (Finset.mem_univ p)) hdvd
  · intro hall
    apply prod_dvd_of_pairwise_coprime
    · intro p _ q _ hpq
      have hne : p.1 ≠ q.1 := fun h => hpq (Subtype.ext h)
      have hcop : Nat.Coprime p.1 q.1 :=
        (Nat.coprime_primes (hP p.1 p.2) (hP q.1 q.2)).mpr hne
      exact hcop.pow _ _
    · intro p _
      exact hall p

end EpsPrimeValuationMomentAux

theorem Conjectures.Erdos.EpsPrimeValuationMoment : (by
  classical
  exact ∀ (P : Finset ℕ), (∀ p ∈ P, Nat.Prime p) →
    ∀ (M : ℕ) (s : ℝ), 1 < s → s < 2 →
      Finset.sum (Finset.Icc 1 M)
        (fun t : ℕ => s ^ (Finset.sum P (fun p : ℕ => t.factorization p))) ≤
      (M : ℝ) * Finset.prod P (fun p : ℕ => ((p : ℝ) - 1) / ((p : ℝ) - s))) := by
  classical
  intro P hP M s hs1 hs2
  let E := Fintype.piFinset (fun _ : P => Finset.range (M + 1))
  have hterm :
      ∀ t ∈ Finset.Icc 1 M,
        s ^ (Finset.sum P (fun p : ℕ => t.factorization p)) =
          Finset.sum E (fun e =>
            if (Finset.prod Finset.univ (fun p : P => p.1 ^ e p)) ∣ t then
              Finset.prod Finset.univ (fun p : P => EpsPrimeValuationMomentAux.w s (e p))
            else 0) := by
    intro t ht
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have htM : t ≤ M := (Finset.mem_Icc.mp ht).2
    have ht0 : t ≠ 0 := by omega
    rw [EpsPrimeValuationMomentAux.pow_sum_eq_prod_pow]
    have hattach :
        Finset.prod P (fun p : ℕ => s ^ t.factorization p) =
          Finset.prod Finset.univ (fun p : P =>
            Finset.sum (Finset.range (M + 1)) (fun k =>
              if p.1 ^ k ∣ t then EpsPrimeValuationMomentAux.w s k else 0)) := by
      rw [← Finset.prod_coe_sort P (fun p : ℕ => s ^ t.factorization p)]
      apply Finset.prod_congr rfl
      intro p _
      exact EpsPrimeValuationMomentAux.pow_factorization_eq_sum (hP p.1 p.2) ht0 htM
    rw [hattach, Finset.prod_univ_sum]
    apply Finset.sum_congr rfl
    intro e _
    by_cases hdvd : (Finset.prod Finset.univ (fun p : P => p.1 ^ e p)) ∣ t
    · rw [ite_eq_left_iff.mpr (fun h => absurd hdvd h)]
      have hall := (EpsPrimeValuationMomentAux.prime_pow_prod_dvd_iff hP e t).mp hdvd
      apply Finset.prod_congr rfl
      intro p _
      exact ite_eq_left_iff.mpr (fun h => absurd (hall p) h)
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hdvd)]
      have hnotall : ¬ ∀ p : P, p.1 ^ e p ∣ t := fun h =>
        hdvd ((EpsPrimeValuationMomentAux.prime_pow_prod_dvd_iff hP e t).mpr h)
      have hex : ∃ p : P, ¬ p.1 ^ e p ∣ t := by
        by_contra hall
        exact hnotall (fun p => by_contra fun hp => hall ⟨p, hp⟩)
      rcases hex with ⟨p, hp⟩
      exact Finset.prod_eq_zero (Finset.mem_univ p) (ite_eq_right_iff.mpr (fun h => absurd h hp))
  have hsum_eq :
      Finset.sum (Finset.Icc 1 M)
        (fun t : ℕ => s ^ (Finset.sum P (fun p : ℕ => t.factorization p))) =
      Finset.sum E (fun e =>
        (Finset.prod Finset.univ (fun p : P => EpsPrimeValuationMomentAux.w s (e p))) *
          (((Finset.Icc 1 M).filter (fun t =>
            (Finset.prod Finset.univ (fun p : P => p.1 ^ e p)) ∣ t)).card : ℝ)) := by
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hsum_eq]
  have hle1 :
      Finset.sum E (fun e =>
        (Finset.prod Finset.univ (fun p : P => EpsPrimeValuationMomentAux.w s (e p))) *
          (((Finset.Icc 1 M).filter (fun t =>
            (Finset.prod Finset.univ (fun p : P => p.1 ^ e p)) ∣ t)).card : ℝ)) ≤
      Finset.sum E (fun e =>
        (Finset.prod Finset.univ (fun p : P => EpsPrimeValuationMomentAux.w s (e p))) *
          ((M : ℝ) / ((Finset.prod Finset.univ (fun p : P => p.1 ^ e p) : ℕ) : ℝ))) := by
    apply Finset.sum_le_sum
    intro e _
    have hw_nonneg : 0 ≤ Finset.prod Finset.univ (fun p : P => EpsPrimeValuationMomentAux.w s (e p)) :=
      Finset.prod_nonneg (fun p _ => EpsPrimeValuationMomentAux.w_nonneg hs1 (e p))
    have hd_pos : 0 < Finset.prod Finset.univ (fun p : P => p.1 ^ e p) :=
      Finset.prod_pos (fun p _ => pow_pos (hP p.1 p.2).pos (e p))
    exact mul_le_mul_of_nonneg_left
      (EpsPrimeValuationMomentAux.card_multiples_Icc_le M _ hd_pos) hw_nonneg
  have hfact :
      Finset.sum E (fun e =>
        (Finset.prod Finset.univ (fun p : P => EpsPrimeValuationMomentAux.w s (e p))) *
          ((M : ℝ) / ((Finset.prod Finset.univ (fun p : P => p.1 ^ e p) : ℕ) : ℝ))) =
      (M : ℝ) * Finset.prod Finset.univ (fun p : P =>
        Finset.sum (Finset.range (M + 1)) (fun k => EpsPrimeValuationMomentAux.w s k / (p.1 : ℝ) ^ k)) := by
    rw [Finset.prod_univ_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    push_cast
    rw [Finset.prod_div_distrib]
    ring
  have hprod_le :
      Finset.prod Finset.univ (fun p : P =>
        Finset.sum (Finset.range (M + 1)) (fun k => EpsPrimeValuationMomentAux.w s k / (p.1 : ℝ) ^ k)) ≤
      Finset.prod P (fun p : ℕ => ((p : ℝ) - 1) / ((p : ℝ) - s)) := by
    rw [← Finset.prod_coe_sort P (fun p : ℕ => ((p : ℝ) - 1) / ((p : ℝ) - s))]
    have haux : ∀ (S : Finset P),
        Finset.prod S (fun p : P =>
          Finset.sum (Finset.range (M + 1)) (fun k => EpsPrimeValuationMomentAux.w s k / (p.1 : ℝ) ^ k)) ≤
        Finset.prod S (fun p : P => ((p.1 : ℝ) - 1) / ((p.1 : ℝ) - s)) := by
      intro S
      induction S using Finset.induction with
      | empty => simp
      | insert a S ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        have ha0 : 0 ≤ Finset.sum (Finset.range (M + 1)) (fun k => EpsPrimeValuationMomentAux.w s k / (a.1 : ℝ) ^ k) :=
          Finset.sum_nonneg (fun k _ => div_nonneg (EpsPrimeValuationMomentAux.w_nonneg hs1 k) (by positivity))
        have hS0 : 0 ≤ Finset.prod S (fun p : P =>
            Finset.sum (Finset.range (M + 1)) (fun k => EpsPrimeValuationMomentAux.w s k / (p.1 : ℝ) ^ k)) :=
          Finset.prod_nonneg (fun p _ =>
            Finset.sum_nonneg (fun k _ => div_nonneg (EpsPrimeValuationMomentAux.w_nonneg hs1 k) (by positivity)))
        have ha_le := EpsPrimeValuationMomentAux.prime_factor_sum_le (M := M) (hP a.1 a.2) hs1 hs2
        have ha_rhs : 0 ≤ ((a.1 : ℝ) - 1) / ((a.1 : ℝ) - s) := le_trans ha0 ha_le
        exact mul_le_mul ha_le ih hS0 ha_rhs
    exact haux Finset.univ
  calc
    Finset.sum E (fun e =>
        (Finset.prod Finset.univ (fun p : P => EpsPrimeValuationMomentAux.w s (e p))) *
          (((Finset.Icc 1 M).filter (fun t =>
            (Finset.prod Finset.univ (fun p : P => p.1 ^ e p)) ∣ t)).card : ℝ))
        ≤ (M : ℝ) * Finset.prod Finset.univ (fun p : P =>
            Finset.sum (Finset.range (M + 1)) (fun k => EpsPrimeValuationMomentAux.w s k / (p.1 : ℝ) ^ k)) := by
          linarith [hle1, hfact]
    _ ≤ (M : ℝ) * Finset.prod P (fun p : ℕ => ((p : ℝ) - 1) / ((p : ℝ) - s)) := by
          exact mul_le_mul_of_nonneg_left hprod_le (Nat.cast_nonneg M)
