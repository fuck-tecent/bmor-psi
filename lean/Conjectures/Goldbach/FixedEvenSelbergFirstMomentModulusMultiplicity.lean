import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Conjectures.Goldbach.FixedEvenSelbergFirstMomentModulusMultiplicityProof

open Finset

private lemma cauchy_schwarz_finset {α : Type*} (s : Finset α) (f g : α → ℝ) :
    (∑ i ∈ s, f i * g i) ^ 2 ≤ (∑ i ∈ s, f i ^ 2) * (∑ i ∈ s, g i ^ 2) := by
  have hnn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i * g j - f j * g i) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp :
      ∑ i ∈ s, ∑ j ∈ s, (f i * g j - f j * g i) ^ 2 =
        2 * ((∑ i ∈ s, f i ^ 2) * (∑ j ∈ s, g j ^ 2) - (∑ i ∈ s, f i * g i) ^ 2) := by
    have h1 :
        ∑ i ∈ s, ∑ j ∈ s, (f i * g j - f j * g i) ^ 2 =
          (∑ i ∈ s, ∑ j ∈ s, f i ^ 2 * g j ^ 2) -
            2 * (∑ i ∈ s, ∑ j ∈ s, (f i * g i) * (f j * g j)) +
            (∑ i ∈ s, ∑ j ∈ s, f j ^ 2 * g i ^ 2) := by
      have hterm :
          ∀ i j, (f i * g j - f j * g i) ^ 2 =
            f i ^ 2 * g j ^ 2 - 2 * ((f i * g i) * (f j * g j)) + f j ^ 2 * g i ^ 2 := by
        intro i j; ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have ha :
        ∑ i ∈ s, ∑ j ∈ s, f i ^ 2 * g j ^ 2 = (∑ i ∈ s, f i ^ 2) * (∑ j ∈ s, g j ^ 2) := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have hb :
        ∑ i ∈ s, ∑ j ∈ s, f j ^ 2 * g i ^ 2 = (∑ i ∈ s, f i ^ 2) * (∑ j ∈ s, g j ^ 2) := by
      rw [Finset.sum_comm]
      exact ha
    have hc :
        ∑ i ∈ s, ∑ j ∈ s, (f i * g i) * (f j * g j) = (∑ i ∈ s, f i * g i) ^ 2 := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
    rw [h1, ha, hb, hc]
    ring
  linarith

private lemma dvd_div_iff_mul_lcm_dvd {p d e n : ℕ} (hp : 0 < p) :
    (p ∣ n ∧ d ∣ n / p ∧ e ∣ n / p) ↔ p * Nat.lcm d e ∣ n := by
  constructor
  · rintro ⟨⟨k, rfl⟩, hd, he⟩
    rw [Nat.mul_div_cancel_left k hp] at hd he
    exact mul_dvd_mul_left p (Nat.lcm_dvd hd he)
  · rintro ⟨t, ht⟩
    have hpn : p ∣ n := ⟨Nat.lcm d e * t, by rw [ht]; ring⟩
    have hdiv : n / p = Nat.lcm d e * t := by
      rw [ht, mul_assoc, Nat.mul_div_cancel_left _ hp]
    refine ⟨hpn, ?_, ?_⟩
    · rw [hdiv]
      exact dvd_mul_of_dvd_left (Nat.dvd_lcm_left d e) t
    · rw [hdiv]
      exact dvd_mul_of_dvd_left (Nat.dvd_lcm_right d e) t

private lemma mul_lcm_mem_Icc {p d e R M : ℕ}
    (hp0 : 0 < p) (hpM : p * R ^ 2 ≤ M)
    (hd : d ∈ Finset.Icc 1 R) (he : e ∈ Finset.Icc 1 R) :
    p * Nat.lcm d e ∈ Finset.Icc 1 M := by
  rw [Finset.mem_Icc] at hd he ⊢
  have hd0 : 0 < d := by omega
  have he0 : 0 < e := by omega
  have hlcm_pos : 0 < Nat.lcm d e := Nat.lcm_pos hd0 he0
  have hlcm_le : Nat.lcm d e ≤ d * e :=
    Nat.le_of_dvd (Nat.mul_pos hd0 he0) (Nat.lcm_dvd (dvd_mul_right d e) (dvd_mul_left e d))
  have hde_le : d * e ≤ R ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul hd.2 he.2
  have h1 : 1 ≤ p * Nat.lcm d e := Nat.mul_pos hp0 hlcm_pos
  have h2 : p * Nat.lcm d e ≤ M :=
    (Nat.mul_le_mul_left p (hlcm_le.trans hde_le)).trans hpM
  exact ⟨h1, h2⟩

end Conjectures.Goldbach.FixedEvenSelbergFirstMomentModulusMultiplicityProof

theorem Conjectures.Goldbach.FixedEvenSelbergFirstMomentModulusMultiplicity : (by
  classical
  exact ∀ (P : Finset ℕ) (R M : ℕ) (I : ℕ → Finset ℕ) (w γ E : ℕ → ℝ),
    0 < R → 0 < M → (∀ p ∈ P, 0 < p ∧ p*R^2 ≤ M) →
    let U := Finset.Icc 1 R
    let V := Finset.Icc 1 M
    (∀ d ∈ U, |γ d| ≤ 1) → (∀ m ∈ V, 0 ≤ E m) →
    (∀ m ∈ V, ∀ p ∈ P,
      |∑ n ∈ (I p).filter (fun n => m ∣ n), w n| ≤ E m) →
    let g := fun r : ℕ => ∑ d ∈ U.filter (fun d => d ∣ r), γ d
    let τ := fun m : ℕ => (m.divisors.card : ℝ)
    let C := ∑ m ∈ V, (τ m)^3 * E m
    let Z := P ×ˢ (U ×ˢ U)
    (∀ m ∈ V, ((Z.filter (fun a => a.1 * Nat.lcm a.2.1 a.2.2 = m)).card : ℝ) ≤ (τ m)^3) ∧
    |∑ p ∈ P, ∑ n ∈ (I p).filter (fun n => p ∣ n), w n * (g (n/p))^2| ≤ C ∧
    C ≤ Real.sqrt ((∑ m ∈ V, E m) * (∑ m ∈ V, (τ m)^6 * E m))) := by
  classical
  intro P R M I w γ E hR hM hP U V hγ hE hbound g τ C Z
  have hpart1 :
      ∀ m ∈ V, ((Z.filter (fun a => a.1 * Nat.lcm a.2.1 a.2.2 = m)).card : ℝ) ≤ (τ m) ^ 3 := by
    intro m hm
    have hm0 : m ≠ 0 := by
      have := (Finset.mem_Icc.mp hm).1
      omega
    have hsub :
        Z.filter (fun a => a.1 * Nat.lcm a.2.1 a.2.2 = m) ⊆
          m.divisors ×ˢ (m.divisors ×ˢ m.divisors) := by
      intro a ha
      rw [Finset.mem_filter] at ha
      have heq : a.1 * Nat.lcm a.2.1 a.2.2 = m := ha.2
      rw [Finset.mem_product, Finset.mem_product,
        Nat.mem_divisors, Nat.mem_divisors, Nat.mem_divisors]
      have h1 : a.1 ∣ m := ⟨Nat.lcm a.2.1 a.2.2, heq.symm⟩
      have hlcm_dvd : Nat.lcm a.2.1 a.2.2 ∣ m := ⟨a.1, by rw [mul_comm]; exact heq.symm⟩
      exact ⟨⟨h1, hm0⟩, ⟨(Nat.dvd_lcm_left a.2.1 a.2.2).trans hlcm_dvd, hm0⟩,
        ⟨(Nat.dvd_lcm_right a.2.1 a.2.2).trans hlcm_dvd, hm0⟩⟩
    have hcard_nat :
        (Z.filter (fun a => a.1 * Nat.lcm a.2.1 a.2.2 = m)).card ≤ m.divisors.card ^ 3 := by
      calc
        (Z.filter (fun a => a.1 * Nat.lcm a.2.1 a.2.2 = m)).card
            ≤ (m.divisors ×ˢ (m.divisors ×ˢ m.divisors)).card := Finset.card_le_card hsub
        _ = m.divisors.card * (m.divisors.card * m.divisors.card) := by
            rw [Finset.card_product, Finset.card_product]
        _ = m.divisors.card ^ 3 := by ring
    dsimp only [τ]
    exact_mod_cast hcard_nat
  refine ⟨hpart1, ?_, ?_⟩
  · have hexpand :
        ∑ p ∈ P, ∑ n ∈ (I p).filter (fun n => p ∣ n), w n * (g (n / p)) ^ 2 =
          ∑ a ∈ Z, γ a.2.1 * γ a.2.2 *
            ∑ n ∈ (I a.1).filter (fun n => a.1 * Nat.lcm a.2.1 a.2.2 ∣ n), w n := by
      have hinner :
          ∀ p ∈ P,
            ∑ n ∈ (I p).filter (fun n => p ∣ n), w n * (g (n / p)) ^ 2 =
              ∑ d ∈ U, ∑ e ∈ U, γ d * γ e *
                ∑ n ∈ (I p).filter (fun n => p * Nat.lcm d e ∣ n), w n := by
        intro p hp
        have hp0 : 0 < p := (hP p hp).1
        have hstep1 :
            ∑ n ∈ (I p).filter (fun n => p ∣ n), w n * (g (n / p)) ^ 2 =
              ∑ n ∈ I p, ∑ d ∈ U, ∑ e ∈ U,
                if p * Nat.lcm d e ∣ n then γ d * γ e * w n else 0 := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun n _ => ?_
          by_cases hpn : p ∣ n
          · simp only [hpn, ite_true]
            dsimp only [g]
            rw [sq, Finset.sum_mul]
            simp_rw [Finset.mul_sum, Finset.sum_filter]
            refine Finset.sum_congr rfl fun d _ => ?_
            by_cases hd : d ∣ n / p
            · simp only [hd, ite_true]
              refine Finset.sum_congr rfl fun e _ => ?_
              have hiff :=
                Conjectures.Goldbach.FixedEvenSelbergFirstMomentModulusMultiplicityProof.dvd_div_iff_mul_lcm_dvd
                  (p := p) (d := d) (e := e) (n := n) hp0
              by_cases he : e ∣ n / p
              · have hmul : p * Nat.lcm d e ∣ n := hiff.mp ⟨hpn, hd, he⟩
                simp [he, hmul]
                ring
              · have hmul : ¬ (p * Nat.lcm d e ∣ n) := fun h => he (hiff.mpr h).2.2
                simp [he, hmul]
            · simp only [hd, ite_false]
              symm
              refine Finset.sum_eq_zero fun e _ => ?_
              have hmul : ¬ (p * Nat.lcm d e ∣ n) := fun h =>
                hd ((Conjectures.Goldbach.FixedEvenSelbergFirstMomentModulusMultiplicityProof.dvd_div_iff_mul_lcm_dvd
                  (p := p) (d := d) (e := e) (n := n) hp0).mpr h).2.1
              simp [hmul]
          · simp only [hpn, ite_false]
            symm
            refine Finset.sum_eq_zero fun d _ => Finset.sum_eq_zero fun e _ => ?_
            have hmul : ¬ (p * Nat.lcm d e ∣ n) := fun h =>
              hpn ((Conjectures.Goldbach.FixedEvenSelbergFirstMomentModulusMultiplicityProof.dvd_div_iff_mul_lcm_dvd
                (p := p) (d := d) (e := e) (n := n) hp0).mpr h).1
            simp [hmul]
        rw [hstep1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [← Finset.sum_filter, ← Finset.mul_sum]
      rw [Finset.sum_congr rfl hinner]
      dsimp only [Z]
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_product]
    rw [hexpand]
    have htri :
        |∑ a ∈ Z, γ a.2.1 * γ a.2.2 *
            ∑ n ∈ (I a.1).filter (fun n => a.1 * Nat.lcm a.2.1 a.2.2 ∣ n), w n| ≤
          ∑ a ∈ Z, E (a.1 * Nat.lcm a.2.1 a.2.2) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine Finset.sum_le_sum fun a ha => ?_
      dsimp only [Z] at ha
      rw [Finset.mem_product, Finset.mem_product] at ha
      have hmV : a.1 * Nat.lcm a.2.1 a.2.2 ∈ V :=
        Conjectures.Goldbach.FixedEvenSelbergFirstMomentModulusMultiplicityProof.mul_lcm_mem_Icc
          (hP a.1 ha.1).1 (hP a.1 ha.1).2 ha.2.1 ha.2.2
      rw [abs_mul, abs_mul]
      have h1 : |γ a.2.1| * |γ a.2.2| ≤ 1 := by
        have hγ1 := hγ a.2.1 ha.2.1
        have hγ2 := hγ a.2.2 ha.2.2
        have hn1 : 0 ≤ |γ a.2.1| := abs_nonneg _
        have hn2 : 0 ≤ |γ a.2.2| := abs_nonneg _
        nlinarith
      have h2 := hbound (a.1 * Nat.lcm a.2.1 a.2.2) hmV a.1 ha.1
      have h3 : 0 ≤ |∑ n ∈ (I a.1).filter (fun n => a.1 * Nat.lcm a.2.1 a.2.2 ∣ n), w n| :=
        abs_nonneg _
      have h4 : 0 ≤ E (a.1 * Nat.lcm a.2.1 a.2.2) := hE _ hmV
      nlinarith
    have hfiber :
        ∑ a ∈ Z, E (a.1 * Nat.lcm a.2.1 a.2.2) =
          ∑ m ∈ V, ((Z.filter (fun a => a.1 * Nat.lcm a.2.1 a.2.2 = m)).card : ℝ) * E m := by
      have hmaps : ∀ a ∈ Z, a.1 * Nat.lcm a.2.1 a.2.2 ∈ V := by
        intro a ha
        dsimp only [Z] at ha
        rw [Finset.mem_product, Finset.mem_product] at ha
        exact Conjectures.Goldbach.FixedEvenSelbergFirstMomentModulusMultiplicityProof.mul_lcm_mem_Icc
          (hP a.1 ha.1).1 (hP a.1 ha.1).2 ha.2.1 ha.2.2
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hconst :
          ∑ a ∈ Z.filter (fun a => a.1 * Nat.lcm a.2.1 a.2.2 = m), E (a.1 * Nat.lcm a.2.1 a.2.2) =
            ∑ _a ∈ Z.filter (fun a => a.1 * Nat.lcm a.2.1 a.2.2 = m), E m :=
        Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.mp ha).2]
      rw [hconst, Finset.sum_const, nsmul_eq_mul]
    have hleC :
        ∑ m ∈ V, ((Z.filter (fun a => a.1 * Nat.lcm a.2.1 a.2.2 = m)).card : ℝ) * E m ≤ C :=
      Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_right (hpart1 m hm) (hE m hm)
    exact (htri.trans_eq hfiber).trans hleC
  · refine Real.le_sqrt_of_sq_le ?_
    have hcs :=
      Conjectures.Goldbach.FixedEvenSelbergFirstMomentModulusMultiplicityProof.cauchy_schwarz_finset
        V (fun m => Real.sqrt (E m)) (fun m => (τ m) ^ 3 * Real.sqrt (E m))
    have hlhs :
        ∑ m ∈ V, Real.sqrt (E m) * ((τ m) ^ 3 * Real.sqrt (E m)) = C := by
      refine Finset.sum_congr rfl fun m hm => ?_
      have hsq : Real.sqrt (E m) * Real.sqrt (E m) = E m := Real.mul_self_sqrt (hE m hm)
      calc
        Real.sqrt (E m) * ((τ m) ^ 3 * Real.sqrt (E m))
            = (τ m) ^ 3 * (Real.sqrt (E m) * Real.sqrt (E m)) := by ring
        _ = (τ m) ^ 3 * E m := by rw [hsq]
    have hrhs1 : ∑ m ∈ V, Real.sqrt (E m) ^ 2 = ∑ m ∈ V, E m :=
      Finset.sum_congr rfl fun m hm => Real.sq_sqrt (hE m hm)
    have hrhs2 :
        ∑ m ∈ V, ((τ m) ^ 3 * Real.sqrt (E m)) ^ 2 = ∑ m ∈ V, (τ m) ^ 6 * E m := by
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [mul_pow, Real.sq_sqrt (hE m hm)]
      ring
    rw [hlhs, hrhs1, hrhs2] at hcs
    exact hcs
