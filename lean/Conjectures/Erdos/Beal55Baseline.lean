import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.SiegelWalfisz1936PrimesInApLogPower
import Conjectures.Erdos.Beal55DigitPhase

namespace Base55

open Filter
open scoped Topology

private theorem pntResidue {q a : ℕ} [NeZero q] (ha : a < q) (hc : a.Coprime q) :
    Tendsto (fun X : ℕ =>
      ((((Finset.Icc 2 X).filter Nat.Prime).filter (fun p => p % q = a)).card : ℝ) *
        (Real.log X / X)) atTop (𝓝 ((q.totient : ℝ)⁻¹)) := by
  have h := (Nat.tendsto_card_prime_modEq_mul_log_div_atTop hc).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  refine h.congr (fun X => ?_)
  have e : ((Finset.Ioc 0 X).filter (fun p => p.Prime ∧ p ≡ a [MOD q])) =
      ((Finset.Icc 2 X).filter Nat.Prime).filter (fun p => p % q = a) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc, Nat.ModEq,
      Nat.mod_eq_of_lt ha]
    constructor
    · rintro ⟨⟨_, hX⟩, hp, hm⟩
      exact ⟨⟨⟨hp.two_le, hX⟩, hp⟩, hm⟩
    · rintro ⟨⟨⟨_, hX⟩, hp⟩, hm⟩
      exact ⟨⟨hp.pos, hX⟩, hp, hm⟩
  simp only [Function.comp_apply, Nat.floor_natCast, e, mul_div_assoc]

theorem ap (a : ℕ) (ha : a < 60) (hc : a.Coprime 60) (δ : ℝ) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
      let P := (Finset.Icc 2 X).filter Nat.Prime
      |(((P.filter (fun p => p % 60 = a)).card : ℝ) - (P.card : ℝ) / 16)| ≤
        δ * (P.card : ℝ) := by
  let P := fun X : ℕ => (Finset.Icc 2 X).filter Nat.Prime
  have hall : Tendsto (fun X : ℕ => ((P X).card : ℝ) * (Real.log X / X))
      atTop (𝓝 1) := by
    simpa [P, Nat.mod_one] using pntResidue (a := 0) (q := 1) (by decide) (by decide)
  have hclass := pntResidue ha hc
  have ht : Nat.totient 60 = 16 := by decide
  rw [ht] at hclass
  have herr := hclass.sub (hall.div_const 16)
  norm_num at herr
  have hdiff := Metric.tendsto_nhds.mp herr (δ / 2) (by positivity)
  apply eventually_atTop.mp
  filter_upwards [hdiff, hall.eventually (lt_mem_nhds (show (1 : ℝ) / 2 < 1 by norm_num)),
      eventually_ge_atTop (2 : ℕ)] with X hX hY h2
  have hpos : 0 < Real.log X / X := by
    have hg : 1 < (X : ℝ) := by exact_mod_cast h2
    exact div_pos (Real.log_pos hg) (by linarith)
  simp only [Real.dist_eq, sub_zero] at hX
  apply le_of_mul_le_mul_right _ hpos
  rw [← abs_of_pos hpos, ← abs_mul, abs_of_pos hpos, sub_mul, div_mul_eq_mul_div]
  exact hX.le.trans (by simpa only [mul_assoc, ← div_eq_mul_one_div] using
    mul_le_mul_of_nonneg_left hY.le hδ.le)

end Base55

namespace Base55

open Finset

noncomputable def w (p : ℕ) : ℂ := (-1 : ℂ) ^ (Nat.digits 2 p).sum

theorem filter_sum (P : Finset ℕ) (a : ℕ) (ha : a < 60) (B : ℝ)
    (h : ∀ j : ℕ, j < 60 → ‖∑ p ∈ P, w p * Complex.exp
      (2 * (Real.pi : ℂ) * Complex.I * ((j : ℂ) * (p : ℂ) / 60))‖ ≤ B) :
    ‖∑ p ∈ P.filter (fun p => p % 60 = a), w p‖ ≤ B := by
  let z := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 60)
  have hz : IsPrimitiveRoot z 60 := by
    simpa only [z, Nat.cast_ofNat] using Complex.isPrimitiveRoot_exp 60 (by decide)
  have hn : ‖z‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hz.pow_eq_one (by decide)
  let F (j p : ℕ) := Complex.exp
    (2 * (Real.pi : ℂ) * Complex.I * ((j : ℂ) * (p : ℂ) / 60))
  have hF (j p : ℕ) : F j p = (z ^ p) ^ j := by
    dsimp only [F, z]
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    congr 1
    ring
  have ortho (p : ℕ) :
      (∑ j ∈ range 60, (z ^ (p + (60 - a))) ^ j) =
        if p % 60 = a then (60 : ℂ) else 0 := by
    by_cases he : p % 60 = a
    · have heq := (hz.pow_eq_one_iff_dvd (p + (60 - a))).mpr (by omega)
      simp [heq, he]
    · have hne : z ^ (p + (60 - a)) ≠ 1 := by
        rw [Ne, hz.pow_eq_one_iff_dvd]
        omega
      rw [ite_eq_right he, geom_sum_eq hne, ← pow_mul, Nat.mul_comm, pow_mul, hz.pow_eq_one,
        one_pow, sub_self, zero_div]
  let G (j : ℕ) := (∑ p ∈ P, w p * F j p) * (z ^ (60 - a)) ^ j
  have hid : (∑ j ∈ range 60, G j) =
      (∑ p ∈ P.filter (fun p => p % 60 = a), w p) * 60 := by
    simp only [G, Finset.sum_mul]
    rw [Finset.sum_comm, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp_rw [hF, mul_assoc, ← mul_pow, ← pow_add]
    rw [← Finset.mul_sum, ortho]
    split_ifs <;> simp
  have hbound : ‖∑ j ∈ range 60, G j‖ ≤ 60 * B := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _j ∈ range 60, B := by
        refine Finset.sum_le_sum fun j hj => ?_
        dsimp only [G]
        rw [norm_mul, norm_pow, norm_pow, hn, one_pow, one_pow, mul_one]
        exact h j (mem_range.mp hj)
      _ = 60 * B := by simp
  rw [hid, norm_mul, show ‖(60 : ℂ)‖ = 60 by norm_num] at hbound
  linarith only [hbound]

end Base55

namespace Base55

open scoped Classical


def good (p : ℕ) : Prop :=
  7 ≤ p ∧ (p % 3 = 2 ∧ (p % 5 = 2 ∨ p % 5 = 3)) ∧ (Nat.digits 2 ((p-1)/4)).sum % 2 = 1

theorem parity (S : Finset ℕ) (a : ℕ) (ha : a ∈ ({17,23,47,53} : Finset ℕ))
    (hs : ∀ p ∈ S, p % 60 = a) :
    |2 * ((S.filter good).card : ℝ) - (S.card : ℝ)| ≤ ‖∑ p ∈ S, w p‖ := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  let c : ℂ := (-1 : ℂ) ^ (a / 2 % 2)
  have he (p : ℕ) (hp : p ∈ S) :
      w p = c * (2 * (if good p then (1 : ℂ) else 0) - 1) := by
    have hm := hs p hp
    have hbits : 7 ≤ p ∧ (p % 3 = 2 ∧ (p % 5 = 2 ∨ p % 5 = 3)) ∧
        p % 2 = 1 ∧ p / 2 % 2 = a / 2 % 2 := by
      rcases ha with rfl | rfl | rfl | rfl <;> omega
    obtain ⟨hp7, hres, hlow, hnext⟩ := hbits
    have hsum : (Nat.digits 2 p).sum =
        1 + (a / 2 % 2 + (Nat.digits 2 ((p - 1) / 4)).sum) := by
      rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 2) (by omega : p ≠ 0),
          Nat.digits_eq_cons_digits_div (by decide : 1 < 2) (by omega : p / 2 ≠ 0),
          List.sum_cons, List.sum_cons, hlow, hnext,
          show p / 2 / 2 = (p - 1) / 4 by omega]
    unfold w
    rw [hsum, pow_add, pow_add, pow_one]
    change (-1 : ℂ) * (c * _) = _
    by_cases h : good p
    · rw [ite_eq_left h, (Nat.odd_iff.mpr h.2.2).neg_one_pow]
      ring
    · have even : Even (Nat.digits 2 ((p - 1) / 4)).sum := by
        rw [Nat.even_iff]
        have hn : (Nat.digits 2 ((p - 1) / 4)).sum % 2 ≠ 1 :=
          fun heq => h ⟨hp7, hres, heq⟩
        omega
      rw [ite_eq_right h, even.neg_one_pow]
      ring
  have hsum : ∑ p ∈ S, w p =
      c * ((2 * ((S.filter good).card : ℝ) - (S.card : ℝ) : ℝ) : ℂ) := by
    rw [Finset.sum_congr rfl he, ← Finset.mul_sum, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_boole, Finset.sum_const, nsmul_eq_mul, mul_one]
    push_cast
    rfl
  have hc : ‖c‖ = 1 := by simp [c]
  rw [hsum, norm_mul, hc, one_mul, Complex.norm_real, Real.norm_eq_abs]

end Base55

theorem Conjectures.Erdos.Beal55Baseline : (by
  classical
  exact
    let primes := fun X : ℕ => (Finset.Icc 2 X).filter Nat.Prime
    let ok := fun p : ℕ => p % 3 = 2 ∧ (p % 5 = 2 ∨ p % 5 = 3)
    let digit := fun p : ℕ => (Nat.digits 2 ((p-1)/4)).sum % 2 = 1
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
    |((((primes X).filter (fun p => 7 ≤ p ∧ ok p ∧ digit p)).card : ℝ) -
      ((primes X).card : ℝ) / 8)| ≤ ε * ((primes X).card : ℝ)) := by
  classical
  intro primes ok digit ε hε
  let A : Finset ℕ := {17,23,47,53}
  let δ := ε / 4
  have hδ : 0 < δ := by unfold δ; positivity
  have valid (a : ℕ) (ha : a ∈ A) : a < 60 ∧ a.Coprime 60 := by
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> decide
  have hphase := Conjectures.Erdos.Beal55DigitPhase
  have hphase' := fun j (hj : j ∈ Finset.range 60) => hphase j (Finset.mem_range.mp hj) δ hδ
  choose! D hD using hphase'
  have hres := fun a (ha : a ∈ A) => Base55.ap a (valid a ha).1 (valid a ha).2 δ hδ
  choose! R hR using hres
  refine ⟨max (A.sup R) ((Finset.range 60).sup D), fun X hx => ?_⟩
  let P := primes X
  let S := fun a => P.filter (fun p => p % 60 = a)
  have hm : (↑(P.filter Base55.good) : Set ℕ).MapsTo (fun p => p % 60) ↑A := by
    intro p hp
    obtain ⟨hpP, hp7, ⟨h3,h5⟩, _⟩ := Finset.mem_filter.mp hp
    have hodd := (Finset.mem_filter.mp hpP).2.eq_two_or_odd.resolve_left (by omega)
    change p % 60 ∈ A
    simp only [A, Finset.mem_insert, Finset.mem_singleton]
    omega
  have hcard : (P.filter Base55.good).card = ∑ a ∈ A, ((S a).filter Base55.good).card := by
    rw [Finset.card_eq_sum_card_fiberwise hm]
    apply Finset.sum_congr rfl
    intro a _
    congr 1
    ext p
    simp only [S, Finset.mem_filter]
    tauto
  have hadd (a : ℕ) (ha : a ∈ A) :
      |(((S a).filter Base55.good).card : ℝ) - (P.card : ℝ) / 32| ≤ δ * (P.card : ℝ) := by
    have h1 : |((S a).card : ℝ) - (P.card : ℝ)/16| ≤ δ * (P.card : ℝ) :=
      hR a ha X ((Finset.le_sup (f := R) ha).trans (le_of_max_le_left hx))
    have h2 := Base55.parity (S a) a ha fun p hp => (Finset.mem_filter.mp hp).2
    have h3 := Base55.filter_sum P a (valid a ha).1 (δ * (P.card : ℝ)) (by
      intro j hj
      have hj' := Finset.mem_range.mpr hj
      exact hD j hj' X ((Finset.le_sup (f := D) hj').trans (le_of_max_le_right hx)))
    have h4 := abs_le.mp (h2.trans h3)
    rw [abs_le] at h1 ⊢
    constructor <;> linarith
  have hid : (primes X).filter (fun p => 7 ≤ p ∧ ok p ∧ digit p) = P.filter Base55.good := by
    ext p
    simp only [Finset.mem_filter, P, Base55.good, ok, digit]
  have hA : A.card = 4 := by decide
  rw [hid, hcard, Nat.cast_sum]
  change |(∑ a ∈ A, (((S a).filter Base55.good).card : ℝ)) - (P.card : ℝ) / 8| ≤ ε * P.card
  have hc : (P.card : ℝ) / 8 = ∑ _a ∈ A, (P.card : ℝ) / 32 := by
    rw [Finset.sum_const, hA, nsmul_eq_mul]
    push_cast
    ring
  rw [hc, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hadd).trans ?_)
  rw [Finset.sum_const, hA, nsmul_eq_mul]
  unfold δ
  push_cast
  exact le_of_eq (by ring)
