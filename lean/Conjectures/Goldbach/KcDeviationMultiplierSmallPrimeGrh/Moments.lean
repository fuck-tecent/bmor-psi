import Mathlib
import Conjectures.Goldbach.CentralSieveUpper
import Conjectures.Goldbach.KcDeviationMultiplierSmallPrimeGrh.SieveBounds
import Conjectures.Goldbach.KcDeviationMultiplierSmallPrimeGrh.ArithmeticSums

-- Moment bounds (j = 1 and j = 4) for rho_a(n) over the interval I = [ceil X, floor (X + H)].
-- Adapted from Karalis and Cleveland, Zenodo record 24943007 (CC BY 4.0),
-- Appendix S Part 2 (Lemma 80) and Appendix O (Lemma 64).

namespace KcMultSmallPrime

open Finset OAI.Problem337
open scoped BigOperators Classical

noncomputable section

-- Counting functions rho_a(n), rho_a^-(n; h), rho_a^+(n; h).
def rhoA (a : ℕ) (h : ℝ) (n : ℕ) : ℕ :=
  ((signedA a h).filter (fun b => ∃ q : ℕ, Nat.Prime q ∧ (n : ℤ) + b = (a : ℤ) * (q : ℤ))).card

def rhoMinus (a : ℕ) (h : ℝ) (n : ℕ) : ℕ :=
  ((Finset.Icc 3 (Nat.floor h)).filter (fun p : ℕ =>
    Nat.Prime p ∧ ∃ q : ℕ, Nat.Prime q ∧ (n : ℤ) - (p : ℤ) = (a : ℤ) * (q : ℤ))).card

def rhoPlus (a : ℕ) (h : ℝ) (n : ℕ) : ℕ :=
  ((Finset.Icc 3 (Nat.floor h)).filter (fun p : ℕ =>
    Nat.Prime p ∧ ∃ q : ℕ, Nat.Prime q ∧ (n : ℤ) + (p : ℤ) = (a : ℤ) * (q : ℤ))).card

lemma card_split_filter {α : Type*} (s : Finset α) (p : α → Prop) :
    s.card = (s.filter p).card + (s.filter (fun x => ¬ p x)).card := by
  have hdisj : Disjoint (s.filter p) (s.filter (fun x => ¬ p x)) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hunion : s.filter p ∪ s.filter (fun x => ¬ p x) = s := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    by_cases hpx : p x <;> simp [hpx]
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

-- Comparison: rho_a^-(n; h) + rho_a^+(n; h) <= rho_a(n) + 2 * omega(a).
lemma rhoMinus_add_rhoPlus_le (a : ℕ) (ha : 1 ≤ a) (h : ℝ) (n : ℕ) :
    rhoMinus a h n + rhoPlus a h n ≤ rhoA a h n + 2 * a.primeFactors.card := by
  classical
  let Sm := (Finset.Icc 3 (Nat.floor h)).filter (fun p : ℕ =>
    Nat.Prime p ∧ ∃ q : ℕ, Nat.Prime q ∧ (n : ℤ) - (p : ℤ) = (a : ℤ) * (q : ℤ))
  let Sp := (Finset.Icc 3 (Nat.floor h)).filter (fun p : ℕ =>
    Nat.Prime p ∧ ∃ q : ℕ, Nat.Prime q ∧ (n : ℤ) + (p : ℤ) = (a : ℤ) * (q : ℤ))
  let SA := (signedA a h).filter (fun b => ∃ q : ℕ, Nat.Prime q ∧ (n : ℤ) + b = (a : ℤ) * (q : ℤ))
  let Sm1 := Sm.filter (fun p => p ∣ a)
  let Sm2 := Sm.filter (fun p => ¬ (p ∣ a))
  let Sp1 := Sp.filter (fun p => p ∣ a)
  let Sp2 := Sp.filter (fun p => ¬ (p ∣ a))
  have hm_eq : Sm.card = Sm1.card + Sm2.card := by
    dsimp [Sm1, Sm2]; convert card_split_filter Sm (fun p => p ∣ a)
  have hp_eq : Sp.card = Sp1.card + Sp2.card := by
    dsimp [Sp1, Sp2]; convert card_split_filter Sp (fun p => p ∣ a)
  have hm1_le : Sm1.card ≤ a.primeFactors.card := by
    apply Finset.card_le_card
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpS, hpa⟩
    exact Nat.mem_primeFactors.mpr ⟨(Finset.mem_filter.mp hpS).2.1, hpa, by omega⟩
  have hp1_le : Sp1.card ≤ a.primeFactors.card := by
    apply Finset.card_le_card
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpS, hpa⟩
    exact Nat.mem_primeFactors.mpr ⟨(Finset.mem_filter.mp hpS).2.1, hpa, by omega⟩
  have hsub : Sm2.image (fun p : ℕ => -(p : ℤ)) ∪ Sp2.image (fun p : ℕ => (p : ℤ)) ⊆ SA := by
    intro b hb
    rcases Finset.mem_union.mp hb with hneg | hpos
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hneg
      rcases Finset.mem_filter.mp hp with ⟨hpS, hndvd⟩
      rcases Finset.mem_filter.mp hpS with ⟨hpI, hpp, q, hq, heq⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨p, Finset.mem_filter.mpr ⟨hpI, hpp, hndvd⟩, rfl⟩), q, hq, by linarith⟩
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hpos
      rcases Finset.mem_filter.mp hp with ⟨hpS, hndvd⟩
      rcases Finset.mem_filter.mp hpS with ⟨hpI, hpp, q, hq, heq⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨p, Finset.mem_filter.mpr ⟨hpI, hpp, hndvd⟩, rfl⟩), q, hq, heq⟩
  have hdisj : Disjoint (Sm2.image (fun p : ℕ => -(p : ℤ))) (Sp2.image (fun p : ℕ => (p : ℤ))) := by
    rw [Finset.disjoint_left]
    intro b hb1 hb2
    obtain ⟨p1, hp1, rfl⟩ := Finset.mem_image.mp hb1
    obtain ⟨p2, hp2, heq⟩ := Finset.mem_image.mp hb2
    have h1 : 3 ≤ p1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp1).1).1).1
    have h2 : 3 ≤ p2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp2).1).1).1
    omega
  have hinj_neg : Function.Injective (fun p : ℕ => -(p : ℤ)) := fun _ _ h => Int.ofNat.inj (neg_inj.mp h)
  have hinj_pos : Function.Injective (fun p : ℕ => (p : ℤ)) := fun _ _ h => Int.ofNat.inj h
  have h2_le : Sm2.card + Sp2.card ≤ SA.card := by
    calc Sm2.card + Sp2.card
        = (Sm2.image (fun p : ℕ => -(p : ℤ))).card + (Sp2.image (fun p : ℕ => (p : ℤ))).card := by
          rw [Finset.card_image_of_injective _ hinj_neg, Finset.card_image_of_injective _ hinj_pos]
      _ = (Sm2.image (fun p : ℕ => -(p : ℤ)) ∪ Sp2.image (fun p : ℕ => (p : ℤ))).card :=
          (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ SA.card := Finset.card_le_card hsub
  change Sm.card + Sp.card ≤ SA.card + 2 * a.primeFactors.card
  omega

-- Elementary bound: a / phi(a) <= 2 ^ omega(a).
lemma div_totient_le_two_pow (a : ℕ) (ha : 1 ≤ a) :
    (a : ℝ) / (Nat.totient a : ℝ) ≤ (2 : ℝ) ^ a.primeFactors.card := by
  have htd := totient_div_eq_prod ha
  have hphi_pos : (0 : ℝ) < (Nat.totient a : ℝ) := by exact_mod_cast Nat.totient_pos.mpr ha
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hinv : (a : ℝ) / (Nat.totient a : ℝ) = ((Nat.totient a : ℝ) / (a : ℝ))⁻¹ := by
    rw [inv_div]
  rw [hinv, htd, ← Finset.prod_inv_distrib, ← Finset.prod_const]
  apply Finset.prod_le_prod₀
  · intro p hp
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    have : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
    positivity
  · intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have h1 : (1 / 2 : ℝ) ≤ 1 - (p : ℝ)⁻¹ := by
      have : (p : ℝ)⁻¹ ≤ 1 / 2 := by
        rw [inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num) hp2
      linarith
    calc (1 - (p : ℝ)⁻¹)⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h1
      _ = 2 := by norm_num

-- Residue class subset of signedA a h.
def classA (a : ℕ) (h : ℝ) (c : ℕ) : Finset ℤ :=
  (signedA a h).filter (fun b => (a : ℤ) ∣ (b - (c : ℤ)))

-- Size of one residue class classA a h c <= 360 * D * h / (phi(a) * log h).
lemma card_classA_le (a c : ℕ) (h D : ℝ) (ha : 1 ≤ a) (hD : 1 < D) (hh : 3 ≤ h)
    (h2a : 2 * (a : ℝ) ≤ h) (hlog_ha : Real.log h / (2 * D) ≤ Real.log (h / (a : ℝ))) :
    ((classA a h c).card : ℝ) ≤ 360 * D * (h / ((Nat.totient a : ℝ) * Real.log h)) := by
  classical
  have hphi_pos : (0 : ℝ) < (Nat.totient a : ℝ) := by exact_mod_cast Nat.totient_pos.mpr ha
  have hlogh_pos : 0 < Real.log h := Real.log_pos (by linarith)
  let Spos := (primeSetA a h).filter (fun p : ℕ => (a : ℤ) ∣ ((p : ℤ) - (c : ℤ)))
  let Sneg := (primeSetA a h).filter (fun p : ℕ => (a : ℤ) ∣ (-(p : ℤ) - (c : ℤ)))
  have hsub : classA a h c ⊆ Spos.image (fun p : ℕ => (p : ℤ)) ∪ Sneg.image (fun p : ℕ => -(p : ℤ)) := by
    intro b hb
    rcases Finset.mem_filter.mp hb with ⟨hbA, hbdvd⟩
    rcases Finset.mem_union.mp hbA with hp | hn
    · obtain ⟨p, hpA, rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hpA, hbdvd⟩, rfl⟩)
    · obtain ⟨p, hpA, rfl⟩ := Finset.mem_image.mp hn
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hpA, hbdvd⟩, rfl⟩)
  have hsign : ∀ r : ℤ,
      (((primeSetA a h).filter (fun p : ℕ => (a : ℤ) ∣ ((p : ℤ) - r))).card : ℝ) ≤
        180 * D * (h / ((Nat.totient a : ℝ) * Real.log h)) := by
    intro r
    have hsub1 : (primeSetA a h).filter (fun p : ℕ => (a : ℤ) ∣ ((p : ℤ) - r)) ⊆
        (Finset.Icc 1 (Nat.floor h)).filter (fun p : ℕ => Nat.Prime p ∧ (a : ℤ) ∣ ((p : ℤ) - r)) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpA, hpd⟩
      rcases Finset.mem_filter.mp hpA with ⟨hpI, hpp, _⟩
      rcases Finset.mem_Icc.mp hpI with ⟨hp3, hph⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hph⟩, hpp, hpd⟩
    have hbt := (Nat.cast_le (α := ℝ).mpr (Finset.card_le_card hsub1)).trans (primes_ap_le h a r ha h2a)
    have hden_le : (Nat.totient a : ℝ) * (Real.log h / (2 * D)) ≤
        (Nat.totient a : ℝ) * Real.log (h / (a : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog_ha hphi_pos.le
    have h1 := div_le_div_of_nonneg_left (by positivity : 0 ≤ 90 * h) (by positivity) hden_le
    have h2 : 90 * h / ((Nat.totient a : ℝ) * (Real.log h / (2 * D))) =
        180 * D * (h / ((Nat.totient a : ℝ) * Real.log h)) := by
      field_simp [hphi_pos.ne', hlogh_pos.ne', (show D ≠ 0 by linarith)]
      ring
    linarith
  have hSneg_eq : Sneg = (primeSetA a h).filter (fun p : ℕ => (a : ℤ) ∣ ((p : ℤ) - (-(c : ℤ)))) := by
    ext p
    simp only [Sneg, Finset.mem_filter]
    refine and_congr_right fun _ => ?_
    constructor
    · rintro ⟨k, hk⟩; exact ⟨-k, by linarith⟩
    · rintro ⟨k, hk⟩; exact ⟨-k, by linarith⟩
  have hcard : ((classA a h c).card : ℝ) ≤ (Spos.card : ℝ) + (Sneg.card : ℝ) := by
    have hc1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hc2 := Finset.card_image_le (s := Spos) (f := fun p : ℕ => (p : ℤ))
    have hc3 := Finset.card_image_le (s := Sneg) (f := fun p : ℕ => -(p : ℤ))
    have hc4 : (classA a h c).card ≤ Spos.card + Sneg.card := by omega
    exact_mod_cast hc4
  have hp1 := hsign (c : ℤ)
  have hp2 := hsign (-(c : ℤ))
  rw [← hSneg_eq] at hp2
  have h360 : 360 * D * (h / ((Nat.totient a : ℝ) * Real.log h)) =
      2 * (180 * D * (h / ((Nat.totient a : ℝ) * Real.log h))) := by ring
  linarith

-- Elementary AM-GM inequalities for 3 and 6 nonnegative reals.
lemma mul3_le_cube_avg {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    x * y * z ≤ (x ^ 3 + y ^ 3 + z ^ 3) / 3 := by
  have h : x ^ 3 + y ^ 3 + z ^ 3 - 3 * (x * y * z) =
      (x + y + z) * ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) / 2 := by ring
  have hnn : 0 ≤ (x + y + z) * ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) / 2 := by positivity
  linarith

lemma avg_cube_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ((u + v) / 2) ^ 3 ≤ (u ^ 3 + v ^ 3) / 2 := by
  have h : (u ^ 3 + v ^ 3) / 2 - ((u + v) / 2) ^ 3 = 3 * (u + v) * (u - v) ^ 2 / 8 := by ring
  have hnn : 0 ≤ 3 * (u + v) * (u - v) ^ 2 / 8 := by positivity
  linarith

lemma mul6_le_sixth_avg {x1 x2 x3 x4 x5 x6 : ℝ}
    (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3)
    (h4 : 0 ≤ x4) (h5 : 0 ≤ x5) (h6 : 0 ≤ x6) :
    x1 * x2 * x3 * x4 * x5 * x6 ≤
      (x1 ^ 6 + x2 ^ 6 + x3 ^ 6 + x4 ^ 6 + x5 ^ 6 + x6 ^ 6) / 6 := by
  have ha : x1 * x2 ≤ (x1 ^ 2 + x2 ^ 2) / 2 := by nlinarith [sq_nonneg (x1 - x2)]
  have hb : x3 * x4 ≤ (x3 ^ 2 + x4 ^ 2) / 2 := by nlinarith [sq_nonneg (x3 - x4)]
  have hc : x5 * x6 ≤ (x5 ^ 2 + x6 ^ 2) / 2 := by nlinarith [sq_nonneg (x5 - x6)]
  have hprod : x1 * x2 * x3 * x4 * x5 * x6 ≤
      ((x1 ^ 2 + x2 ^ 2) / 2) * ((x3 ^ 2 + x4 ^ 2) / 2) * ((x5 ^ 2 + x6 ^ 2) / 2) := by
    have h12 : x1 * x2 * (x3 * x4) ≤ ((x1 ^ 2 + x2 ^ 2) / 2) * ((x3 ^ 2 + x4 ^ 2) / 2) :=
      mul_le_mul ha hb (by positivity) (by positivity)
    have h123 := mul_le_mul h12 hc (by positivity) (by positivity)
    linarith [show x1 * x2 * x3 * x4 * x5 * x6 = x1 * x2 * (x3 * x4) * (x5 * x6) by ring]
  have h3 := mul3_le_cube_avg (x := (x1 ^ 2 + x2 ^ 2) / 2) (y := (x3 ^ 2 + x4 ^ 2) / 2)
    (z := (x5 ^ 2 + x6 ^ 2) / 2) (by positivity) (by positivity) (by positivity)
  have hc1 := avg_cube_le (sq_nonneg x1) (sq_nonneg x2)
  have hc2 := avg_cube_le (sq_nonneg x3) (sq_nonneg x4)
  have hc3 := avg_cube_le (sq_nonneg x5) (sq_nonneg x6)
  have hp1 : (x1 ^ 2) ^ 3 = x1 ^ 6 := by ring
  have hp2 : (x2 ^ 2) ^ 3 = x2 ^ 6 := by ring
  have hp3 : (x3 ^ 2) ^ 3 = x3 ^ 6 := by ring
  have hp4 : (x4 ^ 2) ^ 3 = x4 ^ 6 := by ring
  have hp5 : (x5 ^ 2) ^ 3 = x5 ^ 6 := by ring
  have hp6 : (x6 ^ 2) ^ 3 = x6 ^ 6 := by ring
  rw [hp1, hp2] at hc1
  rw [hp3, hp4] at hc2
  rw [hp5, hp6] at hc3
  linarith

-- Exact Stirling identity: m^4 = C(m,1) + 14*C(m,2) + 36*C(m,3) + 24*C(m,4).
lemma pow_four_eq_choose (m : ℕ) :
    m ^ 4 = m.choose 1 + 14 * m.choose 2 + 36 * m.choose 3 + 24 * m.choose 4 := by
  have hsq : ∀ n : ℕ, n ^ 2 = n + 2 * n.choose 2 := by
    intro n
    induction n with
    | zero => decide
    | succ r ihr =>
      have h2 : (r + 1).choose 2 = r.choose 2 + r := by
        rw [Nat.choose_succ_succ r 1, Nat.choose_one_right, Nat.add_comm]
      rw [h2]
      nlinarith
  have hcb : ∀ n : ℕ, n ^ 3 = n + 6 * n.choose 2 + 6 * n.choose 3 := by
    intro n
    induction n with
    | zero => decide
    | succ r ihr =>
      have hr2 := hsq r
      have h2 : (r + 1).choose 2 = r.choose 2 + r := by
        rw [Nat.choose_succ_succ r 1, Nat.choose_one_right, Nat.add_comm]
      have h3 : (r + 1).choose 3 = r.choose 3 + r.choose 2 := by
        rw [Nat.choose_succ_succ r 2, Nat.add_comm]
      rw [h2, h3]
      nlinarith
  induction m with
  | zero => decide
  | succ k ih =>
    have h1 : (k + 1).choose 1 = k + 1 := Nat.choose_one_right (k + 1)
    have hk1 : k.choose 1 = k := Nat.choose_one_right k
    have h2 : (k + 1).choose 2 = k.choose 2 + k := by
      rw [Nat.choose_succ_succ k 1, Nat.choose_one_right, Nat.add_comm]
    have h3 : (k + 1).choose 3 = k.choose 3 + k.choose 2 := by
      rw [Nat.choose_succ_succ k 2, Nat.add_comm]
    have h4 : (k + 1).choose 4 = k.choose 4 + k.choose 3 := by
      rw [Nat.choose_succ_succ k 3, Nat.add_comm]
    have hk2 := hsq k
    have hk3 := hcb k
    rw [hk1] at ih
    rw [h1, h2, h3, h4]
    nlinarith

-- Strictly increasing tuple counts equal binomial coefficients.
lemma sum_lt2_eq_choose (S : Finset ℤ) :
    ∑ b1 ∈ S, (S.filter (fun b2 => b1 < b2)).card = S.card.choose 2 := by
  classical
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert m s hmax ih =>
    have hnot : m ∉ s := fun hm => lt_irrefl m (hmax m hm)
    rw [Finset.sum_insert hnot, Finset.card_insert_of_notMem hnot, Nat.choose_succ_succ]
    have hm_empty : ((insert m s).filter (fun b2 => m < b2)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxs
      · exact lt_irrefl _
      · exact not_lt.mpr (hmax x hxs).le
    have hstep : ∀ b1 ∈ s,
        ((insert m s).filter (fun b2 => b1 < b2)).card = (s.filter (fun b2 => b1 < b2)).card + 1 := by
      intro b1 hb1
      rw [Finset.filter_insert, if_pos (hmax b1 hb1), Finset.card_insert_of_notMem]
      intro hm'
      exact hnot (Finset.mem_filter.mp hm').1
    rw [hm_empty, zero_add, Finset.sum_congr rfl hstep, Finset.sum_add_distrib, ih,
      Finset.sum_const, smul_eq_mul, mul_one, Nat.choose_one_right, Nat.add_comm]

lemma sum_lt3_eq_choose (S : Finset ℤ) :
    ∑ b1 ∈ S, ∑ b2 ∈ S.filter (fun b => b1 < b), (S.filter (fun b3 => b2 < b3)).card =
      S.card.choose 3 := by
  classical
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert m s hmax ih =>
    have hnot : m ∉ s := fun hm => lt_irrefl m (hmax m hm)
    rw [Finset.sum_insert hnot, Finset.card_insert_of_notMem hnot, Nat.choose_succ_succ]
    have hm_zero : ∑ b2 ∈ (insert m s).filter (fun b => m < b),
        ((insert m s).filter (fun b3 => b2 < b3)).card = 0 := by
      apply Finset.sum_eq_zero
      intro b2 hb2
      have hlt : m < b2 := (Finset.mem_filter.mp hb2).2
      rcases Finset.mem_insert.mp (Finset.mem_filter.mp hb2).1 with rfl | hb2s
      · exact (lt_irrefl _ hlt).elim
      · exact (not_lt.mpr (hmax b2 hb2s).le hlt).elim
    have hstep : ∀ b1 ∈ s,
        (∑ b2 ∈ (insert m s).filter (fun b => b1 < b), ((insert m s).filter (fun b3 => b2 < b3)).card) =
        (∑ b2 ∈ s.filter (fun b => b1 < b), (s.filter (fun b3 => b2 < b3)).card) +
          (s.filter (fun b => b1 < b)).card := by
      intro b1 hb1
      rw [Finset.filter_insert, if_pos (hmax b1 hb1), Finset.sum_insert (fun hm' => hnot (Finset.mem_filter.mp hm').1)]
      have hm_empty : ((insert m s).filter (fun b3 => m < b3)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxs
        · exact lt_irrefl _
        · exact not_lt.mpr (hmax x hxs).le
      rw [hm_empty, zero_add]
      have hinner : ∀ b2 ∈ s.filter (fun b => b1 < b),
          ((insert m s).filter (fun b3 => b2 < b3)).card = (s.filter (fun b3 => b2 < b3)).card + 1 := by
        intro b2 hb2
        have hb2s : b2 ∈ s := (Finset.mem_filter.mp hb2).1
        rw [Finset.filter_insert, if_pos (hmax b2 hb2s),
          Finset.card_insert_of_notMem (fun hm' => hnot (Finset.mem_filter.mp hm').1)]
      rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    rw [hm_zero, zero_add, Finset.sum_congr rfl hstep, Finset.sum_add_distrib, ih,
      sum_lt2_eq_choose s, Nat.add_comm]

lemma sum_lt4_eq_choose (S : Finset ℤ) :
    ∑ b1 ∈ S, ∑ b2 ∈ S.filter (fun b => b1 < b),
      ∑ b3 ∈ S.filter (fun b => b2 < b), (S.filter (fun b4 => b3 < b4)).card =
      S.card.choose 4 := by
  classical
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert m s hmax ih =>
    have hnot : m ∉ s := fun hm => lt_irrefl m (hmax m hm)
    rw [Finset.sum_insert hnot, Finset.card_insert_of_notMem hnot, Nat.choose_succ_succ]
    have hm_empty : ∀ x ∈ insert m s, ¬ (m < x) := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxs
      · exact lt_irrefl _
      · exact not_lt.mpr (hmax x hxs).le
    have hfilt_m : (insert m s).filter (fun b => m < b) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; exact hm_empty
    rw [hfilt_m, Finset.sum_empty, zero_add]
    have hstep : ∀ b1 ∈ s,
        (∑ b2 ∈ (insert m s).filter (fun b => b1 < b),
          ∑ b3 ∈ (insert m s).filter (fun b => b2 < b), ((insert m s).filter (fun b4 => b3 < b4)).card) =
        (∑ b2 ∈ s.filter (fun b => b1 < b),
          ∑ b3 ∈ s.filter (fun b => b2 < b), (s.filter (fun b4 => b3 < b4)).card) +
        (∑ b2 ∈ s.filter (fun b => b1 < b), (s.filter (fun b3 => b2 < b3)).card) := by
      intro b1 hb1
      rw [Finset.filter_insert, if_pos (hmax b1 hb1),
        Finset.sum_insert (fun hm' => hnot (Finset.mem_filter.mp hm').1),
        hfilt_m, Finset.sum_empty, zero_add]
      have hinner2 : ∀ b2 ∈ s.filter (fun b => b1 < b),
          (∑ b3 ∈ (insert m s).filter (fun b => b2 < b), ((insert m s).filter (fun b4 => b3 < b4)).card) =
          (∑ b3 ∈ s.filter (fun b => b2 < b), (s.filter (fun b4 => b3 < b4)).card) +
            (s.filter (fun b => b2 < b)).card := by
        intro b2 hb2
        have hb2s : b2 ∈ s := (Finset.mem_filter.mp hb2).1
        rw [Finset.filter_insert, if_pos (hmax b2 hb2s),
          Finset.sum_insert (fun hm' => hnot (Finset.mem_filter.mp hm').1),
          hfilt_m, Finset.card_empty, zero_add]
        have hinner3 : ∀ b3 ∈ s.filter (fun b => b2 < b),
            ((insert m s).filter (fun b4 => b3 < b4)).card = (s.filter (fun b4 => b3 < b4)).card + 1 := by
          intro b3 hb3
          have hb3s : b3 ∈ s := (Finset.mem_filter.mp hb3).1
          rw [Finset.filter_insert, if_pos (hmax b3 hb3s),
            Finset.card_insert_of_notMem (fun hm' => hnot (Finset.mem_filter.mp hm').1)]
        rw [Finset.sum_congr rfl hinner3, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
      rw [Finset.sum_congr rfl hinner2, Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, ih, sum_lt3_eq_choose s, Nat.add_comm]

-- Counting n in I = [ceil X, floor (X + H)] such that (n + b_i) / a is prime for all i < t,
-- given strictly increasing b : Fin t -> Z in a single residue class mod a.
lemma count_n_tuple_le (t a : ℕ) (ht1 : 1 ≤ t) (ht4 : t ≤ 4) (ha : 1 ≤ a)
    (X H h : ℝ) (hX : 16 ≤ X) (hH : 2 * h + 2 * (a : ℝ) ≤ H) (hh : 3 ≤ h)
    (hlog_Ha : Real.log X / 4 ≤ Real.log (H / (a : ℝ)))
    (b : Fin t → ℤ) (hb_mono : StrictMono b)
    (hb_abs : ∀ i : Fin t, |b i| ≤ Nat.floor h)
    (hb_congr : ∀ i : Fin t, (a : ℤ) ∣ (b i - b ⟨0, by omega⟩)) :
    (((Finset.Icc (Nat.ceil X) (Nat.floor (X + H))).filter (fun n : ℕ =>
        ∀ i : Fin t, ∃ q : ℕ, Nat.Prime q ∧ (n : ℤ) + b i = (a : ℤ) * (q : ℤ))).card : ℝ) ≤
      512 * C_sieve * (H / ((a : ℝ) * (Real.log X) ^ t)) *
        ∏ ij ∈ (Finset.univ : Finset (Fin t × Fin t)).filter (fun ij => ij.1 < ij.2),
          F_t t ((b ij.2 - b ij.1).natAbs / a) := by
  classical
  have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hH_pos : 0 < H := by linarith
  have hHa_pos : 0 < H / (a : ℝ) := div_pos hH_pos haR
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  let i0 : Fin t := ⟨0, by omega⟩
  let u : Fin t → ℕ := fun i => ((b i - b i0).natAbs) / a
  have hu_mul : ∀ i : Fin t, (a : ℤ) * (u i : ℤ) = b i - b i0 := by
    intro i
    have hle : b i0 ≤ b i := hb_mono.monotone (show i0 ≤ i from Nat.zero_le i.1)
    have hdvd : a ∣ (b i - b i0).natAbs := Int.natCast_dvd.mp (hb_congr i)
    have hmul : a * u i = (b i - b i0).natAbs := Nat.mul_div_cancel' hdvd
    have hnn : 0 ≤ b i - b i0 := sub_nonneg.mpr hle
    have hnat : ((b i - b i0).natAbs : ℤ) = b i - b i0 := Int.natAbs_of_nonneg hnn
    have hcast : (a : ℤ) * (u i : ℤ) = ((a * u i : ℕ) : ℤ) := by push_cast; rfl
    rw [hcast, hmul, hnat]
  have hu_mono : StrictMono u := by
    intro i j hij
    have hbi : b i < b j := hb_mono hij
    have hmi := hu_mul i
    have hmj := hu_mul j
    have haZ : (0 : ℤ) < (a : ℤ) := by exact_mod_cast ha
    have hlt : (a : ℤ) * (u i : ℤ) < (a : ℤ) * (u j : ℤ) := by linarith
    have hlt2 : (u i : ℤ) < (u j : ℤ) := by nlinarith
    exact_mod_cast hlt2
  have hu_diff : ∀ i j : Fin t, i < j → u j - u i = (b j - b i).natAbs / a := by
    intro i j hij
    have hmi := hu_mul i
    have hmj := hu_mul j
    have hlt : b i < b j := hb_mono hij
    have hnn : 0 ≤ b j - b i := sub_nonneg.mpr hlt.le
    have hnat : ((b j - b i).natAbs : ℤ) = b j - b i := Int.natAbs_of_nonneg hnn
    have hmulZ : (a : ℤ) * ((u j - u i : ℕ) : ℤ) = ((b j - b i).natAbs : ℤ) := by
      rw [Nat.cast_sub (hu_mono hij).le, hnat]
      linarith
    have hmulN : a * (u j - u i) = (b j - b i).natAbs := by exact_mod_cast hmulZ
    rw [← hmulN, Nat.mul_div_cancel_left _ ha]
  let a0 : ℕ := Nat.floor ((X - h) / (a : ℝ))
  let L : ℕ := Nat.floor ((H + 2 * h) / (a : ℝ)) + 2
  have hHa_le_L : H / (a : ℝ) ≤ (L : ℝ) := by
    have h1 : (H + 2 * h) / (a : ℝ) < (Nat.floor ((H + 2 * h) / (a : ℝ)) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have h2 : H / (a : ℝ) ≤ (H + 2 * h) / (a : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) haR.le
    dsimp [L]; push_cast; linarith
  have hL_le_2Ha : (L : ℝ) ≤ 2 * (H / (a : ℝ)) := by
    have hfl : (Nat.floor ((H + 2 * h) / (a : ℝ)) : ℝ) ≤ (H + 2 * h) / (a : ℝ) :=
      Nat.floor_le (by positivity)
    have h1 : (H + 2 * h) / (a : ℝ) + 2 = (H + 2 * h + 2 * (a : ℝ)) / (a : ℝ) := by
      field_simp [haR.ne']
    have h2 : (H + 2 * h + 2 * (a : ℝ)) / (a : ℝ) ≤ (2 * H) / (a : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) haR.le
    dsimp [L]; push_cast; linarith [show (2 * H) / (a : ℝ) = 2 * (H / (a : ℝ)) by ring]
  have hL2 : 2 ≤ L := by dsimp [L]; omega
  -- Map each valid n to q0 = (n + b i0) / a in Ico a0 (a0 + L).
  let Nset := (Finset.Icc (Nat.ceil X) (Nat.floor (X + H))).filter (fun n : ℕ =>
    ∀ i : Fin t, ∃ q : ℕ, Nat.Prime q ∧ (n : ℤ) + b i = (a : ℤ) * (q : ℤ))
  let Qset := (Finset.Ico a0 (a0 + L)).filter (fun q : ℕ => ∀ i : Fin t, Nat.Prime (q + u i))
  have hsub : Nset ⊆ Qset.image (fun q : ℕ => Int.toNat ((a : ℤ) * (q : ℤ) - b i0)) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnI, hall⟩
    obtain ⟨q0, hq0p, hq0eq⟩ := hall i0
    refine Finset.mem_image.mpr ⟨q0, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
    · -- a0 <= q0
      have hnX : X ≤ (n : ℝ) := Nat.ceil_le.mp (Finset.mem_Icc.mp hnI).1
      have hbi0 : -(h : ℝ) ≤ (b i0 : ℝ) := by
        have h1 : |b i0| ≤ (Nat.floor h : ℤ) := hb_abs i0
        have h2 : -(Nat.floor h : ℤ) ≤ b i0 := (abs_le.mp h1).1
        have h3 : -(Nat.floor h : ℝ) ≤ (b i0 : ℝ) := by exact_mod_cast h2
        linarith [Nat.floor_le (by linarith : 0 ≤ h)]
      have hq0R : (X - h) / (a : ℝ) ≤ (q0 : ℝ) := by
        rw [div_le_iff₀ haR]
        have heqR : (n : ℝ) + (b i0 : ℝ) = (a : ℝ) * (q0 : ℝ) := by exact_mod_cast hq0eq
        linarith
      exact Nat.floor_le_of_le hq0R
    · -- q0 < a0 + L
      have hnXH : (n : ℝ) ≤ X + H :=
        (Nat.cast_le.mpr (Finset.mem_Icc.mp hnI).2).trans (Nat.floor_le (by linarith))
      have hbi0 : (b i0 : ℝ) ≤ h := by
        have h1 : b i0 ≤ (Nat.floor h : ℤ) := (abs_le.mp (hb_abs i0)).2
        have h2 : (b i0 : ℝ) ≤ (Nat.floor h : ℝ) := by exact_mod_cast h1
        linarith [Nat.floor_le (by linarith : 0 ≤ h)]
      have hq0_hi : (q0 : ℝ) ≤ (X + H + h) / (a : ℝ) := by
        rw [le_div_iff₀ haR]
        have heqR : (n : ℝ) + (b i0 : ℝ) = (a : ℝ) * (q0 : ℝ) := by exact_mod_cast hq0eq
        linarith
      have ha0_gt : (X - h) / (a : ℝ) - 1 < (a0 : ℝ) := by
        have := Nat.lt_floor_add_one ((X - h) / (a : ℝ))
        linarith
      have hL_gt : (H + 2 * h) / (a : ℝ) + 1 < (L : ℝ) := by
        have := Nat.lt_floor_add_one ((H + 2 * h) / (a : ℝ))
        dsimp [L]; push_cast; linarith
      have hsum_gt : (X + H + h) / (a : ℝ) < (a0 : ℝ) + (L : ℝ) := by
        have heq : (X - h) / (a : ℝ) + (H + 2 * h) / (a : ℝ) = (X + H + h) / (a : ℝ) := by ring
        linarith
      have hltR : (q0 : ℝ) < ((a0 + L : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast hltR
    · -- ∀ i, (q0 + u i).Prime
      intro i
      obtain ⟨qi, hqip, hqieq⟩ := hall i
      have hmi := hu_mul i
      have haZ : (a : ℤ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
      have heqZ : (a : ℤ) * ((q0 + u i : ℕ) : ℤ) = (a : ℤ) * (qi : ℤ) := by
        push_cast
        linarith
      have heqN : q0 + u i = qi := by
        have := mul_left_cancel₀ haZ heqZ
        exact_mod_cast this
      rwa [heqN]
    · -- Int.toNat (a * q0 - b i0) = n
      have heq : (a : ℤ) * (q0 : ℤ) - b i0 = (n : ℤ) := by linarith
      rw [heq, Int.toNat_natCast]
  have hcard_le : (Nset.card : ℝ) ≤ (Qset.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_image_le
  have hsieve := prime_tuple_sieve_le t ht1 ht4 a0 L hL2 u hu_mono
  -- Rewrite prod F_t(u j - u i) = prod F_t(|b j - b i| / a).
  have hF_eq :
      (∏ ij ∈ (Finset.univ : Finset (Fin t × Fin t)).filter (fun ij => ij.1 < ij.2),
        F_t t (u ij.2 - u ij.1)) =
      (∏ ij ∈ (Finset.univ : Finset (Fin t × Fin t)).filter (fun ij => ij.1 < ij.2),
        F_t t ((b ij.2 - b ij.1).natAbs / a)) := by
    refine Finset.prod_congr rfl fun ij hij => ?_
    rw [hu_diff ij.1 ij.2 (Finset.mem_filter.mp hij).2]
  rw [hF_eq] at hsieve
  -- Replace L / (log L)^t by 512 * H / (a * (log X)^t).
  have hlogL_ge : Real.log X / 4 ≤ Real.log (L : ℝ) :=
    hlog_Ha.trans (Real.log_le_log hHa_pos hHa_le_L)
  have hlogL_pow : (Real.log X / 4) ^ t ≤ (Real.log (L : ℝ)) ^ t :=
    pow_le_pow_left₀ (by positivity) hlogL_ge t
  have hfrac : (L : ℝ) / (Real.log (L : ℝ)) ^ t ≤ 512 * (H / ((a : ℝ) * (Real.log X) ^ t)) := by
    have h1 := div_le_div₀ (by positivity : 0 ≤ 2 * (H / (a : ℝ))) hL_le_2Ha
      (by positivity : 0 < (Real.log X / 4) ^ t) hlogL_pow
    have h2 : 2 * (H / (a : ℝ)) / (Real.log X / 4) ^ t =
        2 * (4 : ℝ) ^ t * (H / ((a : ℝ) * (Real.log X) ^ t)) := by
      rw [div_pow]
      field_simp [haR.ne', (pow_pos hlogX_pos t).ne']
    have h4t : (4 : ℝ) ^ t ≤ 256 := by
      calc (4 : ℝ) ^ t ≤ (4 : ℝ) ^ 4 := pow_le_pow_right₀ (by norm_num) ht4
        _ = 256 := by norm_num
    rw [h2] at h1
    have hnn : 0 ≤ H / ((a : ℝ) * (Real.log X) ^ t) := by positivity
    nlinarith
  have hF_nn : 0 ≤ ∏ ij ∈ (Finset.univ : Finset (Fin t × Fin t)).filter (fun ij => ij.1 < ij.2),
      F_t t ((b ij.2 - b ij.1).natAbs / a) :=
    Finset.prod_nonneg fun _ _ => (F_t_pos t _).le
  have hC_pos : 0 ≤ C_sieve := C_sieve_pos.le
  have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfrac hC_pos) hF_nn
  calc (Nset.card : ℝ) ≤ (Qset.card : ℝ) := hcard_le
    _ ≤ C_sieve * ((L : ℝ) / (Real.log (L : ℝ)) ^ t) *
        ∏ ij ∈ (Finset.univ : Finset (Fin t × Fin t)).filter (fun ij => ij.1 < ij.2),
          F_t t ((b ij.2 - b ij.1).natAbs / a) := hsieve
    _ ≤ C_sieve * (512 * (H / ((a : ℝ) * (Real.log X) ^ t))) *
        ∏ ij ∈ (Finset.univ : Finset (Fin t × Fin t)).filter (fun ij => ij.1 < ij.2),
          F_t t ((b ij.2 - b ij.1).natAbs / a) := hmul
    _ = 512 * C_sieve * (H / ((a : ℝ) * (Real.log X) ^ t)) *
        ∏ ij ∈ (Finset.univ : Finset (Fin t × Fin t)).filter (fun ij => ij.1 < ij.2),
          F_t t ((b ij.2 - b ij.1).natAbs / a) := by ring

-- Sum of F_t products over strictly increasing t-tuples in a single residue class B (t = 2, 3, 4).
lemma sum_F2_class_le (a : ℕ) (B : Finset ℤ) (K1 K2 Z : ℝ)
    (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2) (hZ : 0 ≤ Z)
    (hB : (B.card : ℝ) ≤ K1 * Z)
    (hF : ∀ b0 ∈ B, ∑ b ∈ B.filter (fun b => b ≠ b0), F_t 2 ((b - b0).natAbs / a) ≤ K2 * Z) :
    ∑ b1 ∈ B, ∑ b2 ∈ B.filter (fun b => b1 < b), F_t 2 ((b2 - b1).natAbs / a) ≤
      K1 * K2 * Z ^ 2 := by
  have h1 : ∀ b1 ∈ B,
      ∑ b2 ∈ B.filter (fun b => b1 < b), F_t 2 ((b2 - b1).natAbs / a) ≤ K2 * Z := by
    intro b1 hb1
    have hsub : B.filter (fun b => b1 < b) ⊆ B.filter (fun b => b ≠ b1) := by
      intro b hb
      rcases Finset.mem_filter.mp hb with ⟨hbB, hlt⟩
      exact Finset.mem_filter.mpr ⟨hbB, ne_of_gt hlt⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => (F_t_pos 2 _).le).trans (hF b1 hb1)
  calc ∑ b1 ∈ B, ∑ b2 ∈ B.filter (fun b => b1 < b), F_t 2 ((b2 - b1).natAbs / a)
      ≤ ∑ _b1 ∈ B, (K2 * Z) := Finset.sum_le_sum h1
    _ = (B.card : ℝ) * (K2 * Z) := by simp
    _ ≤ (K1 * Z) * (K2 * Z) := mul_le_mul_of_nonneg_right hB (by positivity)
    _ = K1 * K2 * Z ^ 2 := by ring

lemma sum_F3_class_le (a : ℕ) (B : Finset ℤ) (K1 K2 Z : ℝ)
    (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2) (hZ : 0 ≤ Z)
    (hB : (B.card : ℝ) ≤ K1 * Z)
    (hF : ∀ b0 ∈ B, ∑ b ∈ B.filter (fun b => b ≠ b0), (F_t 3 ((b - b0).natAbs / a)) ^ 3 ≤ K2 * Z) :
    ∑ b1 ∈ B, ∑ b2 ∈ B.filter (fun b => b1 < b), ∑ b3 ∈ B.filter (fun b => b2 < b),
        F_t 3 ((b2 - b1).natAbs / a) * F_t 3 ((b3 - b1).natAbs / a) * F_t 3 ((b3 - b2).natAbs / a) ≤
      K1 ^ 2 * K2 * Z ^ 3 := by
  let g : ℤ → ℤ → ℝ := fun x y => (F_t 3 ((y - x).natAbs / a)) ^ 3
  have hg_nn : ∀ x y, 0 ≤ g x y := fun x y => pow_nonneg (F_t_pos 3 _).le 3
  have hg_symm : ∀ x y, g x y = g y x := fun x y => by
    dsimp [g]; rw [show (y - x).natAbs = (x - y).natAbs by rw [← Int.natAbs_neg, neg_sub]]
  have hpair_sum : ∀ b0 ∈ B, ∑ b ∈ B.filter (fun b => b ≠ b0), g b0 b ≤ K2 * Z := hF
  have hsum_all : ∑ x ∈ B, ∑ y ∈ B.filter (fun b => b ≠ x), g x y ≤ K1 * K2 * Z ^ 2 := by
    calc ∑ x ∈ B, ∑ y ∈ B.filter (fun b => b ≠ x), g x y
        ≤ ∑ _x ∈ B, (K2 * Z) := Finset.sum_le_sum hpair_sum
      _ = (B.card : ℝ) * (K2 * Z) := by simp
      _ ≤ (K1 * Z) * (K2 * Z) := mul_le_mul_of_nonneg_right hB (by positivity)
      _ = K1 * K2 * Z ^ 2 := by ring
  -- Apply pointwise AM-GM.
  have h1 : ∑ b1 ∈ B, ∑ b2 ∈ B.filter (fun b => b1 < b), ∑ b3 ∈ B.filter (fun b => b2 < b),
        F_t 3 ((b2 - b1).natAbs / a) * F_t 3 ((b3 - b1).natAbs / a) * F_t 3 ((b3 - b2).natAbs / a) ≤
      (∑ b1 ∈ B, ∑ b2 ∈ B.filter (fun b => b1 < b), ∑ b3 ∈ B.filter (fun b => b2 < b),
        (g b1 b2 + g b1 b3 + g b2 b3)) / 3 := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun b1 _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun b2 _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun b3 _ => ?_
    exact mul3_le_cube_avg (F_t_pos 3 _).le (F_t_pos 3 _).le (F_t_pos 3 _).le
  -- Bound each of the three sums by |B| * sum_all <= K1^2 * K2 * Z^3.
  have ht1 : ∑ b1 ∈ B, ∑ b2 ∈ B.filter (fun b => b1 < b), ∑ _b3 ∈ B.filter (fun b => b2 < b), g b1 b2 ≤
      K1 ^ 2 * K2 * Z ^ 3 := by
    have ha1 : ∀ b1 ∈ B, ∑ b2 ∈ B.filter (fun b => b1 < b), ∑ _b3 ∈ B.filter (fun b => b2 < b), g b1 b2 ≤
        (B.card : ℝ) * ∑ b2 ∈ B.filter (fun b => b ≠ b1), g b1 b2 := by
      intro b1 _
      have hsub : B.filter (fun b => b1 < b) ⊆ B.filter (fun b => b ≠ b1) :=
        fun b hb => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hb).1, ne_of_gt (Finset.mem_filter.mp hb).2⟩
      calc ∑ b2 ∈ B.filter (fun b => b1 < b), ∑ _b3 ∈ B.filter (fun b => b2 < b), g b1 b2
          ≤ ∑ b2 ∈ B.filter (fun b => b1 < b), (B.card : ℝ) * g b1 b2 := by
            refine Finset.sum_le_sum fun b2 _ => ?_
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right
              (by exact_mod_cast Finset.card_filter_le B (fun b => b2 < b)) (hg_nn _ _)
        _ = (B.card : ℝ) * ∑ b2 ∈ B.filter (fun b => b1 < b), g b1 b2 := (Finset.mul_sum _ _ _).symm
        _ ≤ (B.card : ℝ) * ∑ b2 ∈ B.filter (fun b => b ≠ b1), g b1 b2 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hg_nn _ _)
              (Nat.cast_nonneg _)
    calc _ ≤ ∑ b1 ∈ B, (B.card : ℝ) * ∑ b2 ∈ B.filter (fun b => b ≠ b1), g b1 b2 := Finset.sum_le_sum ha1
      _ = (B.card : ℝ) * ∑ b1 ∈ B, ∑ b2 ∈ B.filter (fun b => b ≠ b1), g b1 b2 := (Finset.mul_sum _ _ _).symm
      _ ≤ (K1 * Z) * (K1 * K2 * Z ^ 2) := mul_le_mul hB hsum_all (Finset.sum_nonneg fun _ _ =>
            Finset.sum_nonneg fun _ _ => hg_nn _ _) (by positivity)
      _ = K1 ^ 2 * K2 * Z ^ 3 := by ring
  have ht2 : ∑ b1 ∈ B, ∑ b2 ∈ B.filter (fun b => b1 < b), ∑ b3 ∈ B.filter (fun b => b2 < b), g b1 b3 ≤
      K1 ^ 2 * K2 * Z ^ 3 := by
    have ha2 : ∀ b1 ∈ B, ∑ b2 ∈ B.filter (fun b => b1 < b), ∑ b3 ∈ B.filter (fun b => b2 < b), g b1 b3 ≤
        (B.card : ℝ) * ∑ b3 ∈ B.filter (fun b => b ≠ b1), g b1 b3 := by
      intro b1 _
      calc ∑ b2 ∈ B.filter (fun b => b1 < b), ∑ b3 ∈ B.filter (fun b => b2 < b), g b1 b3
          ≤ ∑ _b2 ∈ B.filter (fun b => b1 < b), ∑ b3 ∈ B.filter (fun b => b ≠ b1), g b1 b3 := by
            refine Finset.sum_le_sum fun b2 hb2 => ?_
            have h12 : b1 < b2 := (Finset.mem_filter.mp hb2).2
            have hsub : B.filter (fun b => b2 < b) ⊆ B.filter (fun b => b ≠ b1) :=
              fun b hb => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hb).1, ne_of_gt (h12.trans (Finset.mem_filter.mp hb).2)⟩
            exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hg_nn _ _
        _ = ((B.filter (fun b => b1 < b)).card : ℝ) * ∑ b3 ∈ B.filter (fun b => b ≠ b1), g b1 b3 := by simp
        _ ≤ (B.card : ℝ) * ∑ b3 ∈ B.filter (fun b => b ≠ b1), g b1 b3 :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le B _)
              (Finset.sum_nonneg fun _ _ => hg_nn _ _)
    calc _ ≤ ∑ b1 ∈ B, (B.card : ℝ) * ∑ b3 ∈ B.filter (fun b => b ≠ b1), g b1 b3 := Finset.sum_le_sum ha2
      _ = (B.card : ℝ) * ∑ b1 ∈ B, ∑ b3 ∈ B.filter (fun b => b ≠ b1), g b1 b3 := (Finset.mul_sum _ _ _).symm
      _ ≤ (K1 * Z) * (K1 * K2 * Z ^ 2) := mul_le_mul hB hsum_all (Finset.sum_nonneg fun _ _ =>
            Finset.sum_nonneg fun _ _ => hg_nn _ _) (by positivity)
      _ = K1 ^ 2 * K2 * Z ^ 3 := by ring
  have ht3 : ∑ b1 ∈ B, ∑ b2 ∈ B.filter (fun b => b1 < b), ∑ b3 ∈ B.filter (fun b => b2 < b), g b2 b3 ≤
      K1 ^ 2 * K2 * Z ^ 3 := by
    have ha3 : ∀ b1 ∈ B, ∑ b2 ∈ B.filter (fun b => b1 < b), ∑ b3 ∈ B.filter (fun b => b2 < b), g b2 b3 ≤
        ∑ b2 ∈ B, ∑ b3 ∈ B.filter (fun b => b ≠ b2), g b2 b3 := by
      intro b1 _
      calc ∑ b2 ∈ B.filter (fun b => b1 < b), ∑ b3 ∈ B.filter (fun b => b2 < b), g b2 b3
          ≤ ∑ b2 ∈ B.filter (fun b => b1 < b), ∑ b3 ∈ B.filter (fun b => b ≠ b2), g b2 b3 := by
            refine Finset.sum_le_sum fun b2 _ => ?_
            have hsub : B.filter (fun b => b2 < b) ⊆ B.filter (fun b => b ≠ b2) :=
              fun b hb => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hb).1, ne_of_gt (Finset.mem_filter.mp hb).2⟩
            exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hg_nn _ _
        _ ≤ ∑ b2 ∈ B, ∑ b3 ∈ B.filter (fun b => b ≠ b2), g b2 b3 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
              Finset.sum_nonneg fun _ _ => hg_nn _ _
    calc _ ≤ ∑ _b1 ∈ B, ∑ b2 ∈ B, ∑ b3 ∈ B.filter (fun b => b ≠ b2), g b2 b3 := Finset.sum_le_sum ha3
      _ = (B.card : ℝ) * ∑ b2 ∈ B, ∑ b3 ∈ B.filter (fun b => b ≠ b2), g b2 b3 := by simp
      _ ≤ (K1 * Z) * (K1 * K2 * Z ^ 2) := mul_le_mul hB hsum_all (Finset.sum_nonneg fun _ _ =>
            Finset.sum_nonneg fun _ _ => hg_nn _ _) (by positivity)
      _ = K1 ^ 2 * K2 * Z ^ 3 := by ring
  have hsplit : (∑ b1 ∈ B, ∑ b2 ∈ B.filter (fun b => b1 < b), ∑ b3 ∈ B.filter (fun b => b2 < b),
        (g b1 b2 + g b1 b3 + g b2 b3)) =
      (∑ b1 ∈ B, ∑ b2 ∈ B.filter (fun b => b1 < b), ∑ _b3 ∈ B.filter (fun b => b2 < b), g b1 b2) +
      (∑ b1 ∈ B, ∑ b2 ∈ B.filter (fun b => b1 < b), ∑ b3 ∈ B.filter (fun b => b2 < b), g b1 b3) +
      (∑ b1 ∈ B, ∑ b2 ∈ B.filter (fun b => b1 < b), ∑ b3 ∈ B.filter (fun b => b2 < b), g b2 b3) := by
    simp only [Finset.sum_add_distrib]
  linarith

lemma sum_F4_class_le (a : ℕ) (B : Finset ℤ) (K1 K2 Z : ℝ)
    (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2) (hZ : 0 ≤ Z)
    (hB : (B.card : ℝ) ≤ K1 * Z)
    (hF : ∀ b0 ∈ B, ∑ b ∈ B.filter (fun b => b ≠ b0), (F_t 4 ((b - b0).natAbs / a)) ^ 6 ≤ K2 * Z) :
    ∑ b1 ∈ B, ∑ b2 ∈ B.filter (fun b => b1 < b),
      ∑ b3 ∈ B.filter (fun b => b2 < b), ∑ b4 ∈ B.filter (fun b => b3 < b),
        F_t 4 ((b2 - b1).natAbs / a) * F_t 4 ((b3 - b1).natAbs / a) * F_t 4 ((b4 - b1).natAbs / a) *
        F_t 4 ((b3 - b2).natAbs / a) * F_t 4 ((b4 - b2).natAbs / a) * F_t 4 ((b4 - b3).natAbs / a) ≤
      K1 ^ 3 * K2 * Z ^ 4 := by
  let g : ℤ → ℤ → ℝ := fun x y => (F_t 4 ((y - x).natAbs / a)) ^ 6
  have hg_nn : ∀ x y, 0 ≤ g x y := fun x y => pow_nonneg (F_t_pos 4 _).le 6
  have hsum_all : ∑ x ∈ B, ∑ y ∈ B.filter (fun b => b ≠ x), g x y ≤ K1 * K2 * Z ^ 2 := by
    calc ∑ x ∈ B, ∑ y ∈ B.filter (fun b => b ≠ x), g x y
        ≤ ∑ _x ∈ B, (K2 * Z) := Finset.sum_le_sum hF
      _ = (B.card : ℝ) * (K2 * Z) := by simp
      _ ≤ (K1 * Z) * (K2 * Z) := mul_le_mul_of_nonneg_right hB (by positivity)
      _ = K1 * K2 * Z ^ 2 := by ring
  have hB2_sum : (B.card : ℝ) ^ 2 * (∑ x ∈ B, ∑ y ∈ B.filter (fun b => b ≠ x), g x y) ≤
      K1 ^ 3 * K2 * Z ^ 4 := by
    have hB2 : (B.card : ℝ) ^ 2 ≤ (K1 * Z) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hB 2
    have hnn : 0 ≤ ∑ x ∈ B, ∑ y ∈ B.filter (fun b => b ≠ x), g x y :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hg_nn _ _
    have h1 := mul_le_mul hB2 hsum_all hnn (by positivity)
    linarith [show (K1 * Z) ^ 2 * (K1 * K2 * Z ^ 2) = K1 ^ 3 * K2 * Z ^ 4 by ring]
  -- Helper: any single pair sum over b1 < b2 < b3 < b4 is bounded by |B|^2 * sum_all.
  have hcard_le : ∀ P : ℤ → Prop, [DecidablePred P] → ((B.filter P).card : ℝ) ≤ (B.card : ℝ) :=
    fun P _ => by exact_mod_cast Finset.card_filter_le B P
  -- 1. pair (b1, b2)
  have h12 : ∑ b1 ∈ B, ∑ b2 ∈ B.filter (fun b => b1 < b),
      ∑ _b3 ∈ B.filter (fun b => b2 < b), ∑ _b4 ∈ B.filter (fun b => _b3 < b), g b1 b2 ≤
      K1 ^ 3 * K2 * Z ^ 4 := by
    have ha : ∀ b1 ∈ B, ∑ b2 ∈ B.filter (fun b => b1 < b),
        ∑ b3 ∈ B.filter (fun b => b2 < b), ∑ _b4 ∈ B.filter (fun b => b3 < b), g b1 b2 ≤
        (B.card : ℝ) ^ 2 * ∑ b2 ∈ B.filter (fun b => b ≠ b1), g b1 b2 := by
      intro b1 _
      have hsub : B.filter (fun b => b1 < b) ⊆ B.filter (fun b => b ≠ b1) :=
        fun b hb => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hb).1, ne_of_gt (Finset.mem_filter.mp hb).2⟩
      calc _ ≤ ∑ b2 ∈ B.filter (fun b => b1 < b), (B.card : ℝ) ^ 2 * g b1 b2 := by
            refine Finset.sum_le_sum fun b2 _ => ?_
            calc ∑ b3 ∈ B.filter (fun b => b2 < b), ∑ _b4 ∈ B.filter (fun b => b3 < b), g b1 b2
                ≤ ∑ _b3 ∈ B.filter (fun b => b2 < b), (B.card : ℝ) * g b1 b2 := by
                  refine Finset.sum_le_sum fun b3 _ => ?_
                  rw [Finset.sum_const, nsmul_eq_mul]
                  exact mul_le_mul_of_nonneg_right (hcard_le _) (hg_nn _ _)
              _ = ((B.filter (fun b => b2 < b)).card : ℝ) * ((B.card : ℝ) * g b1 b2) := by simp
              _ ≤ (B.card : ℝ) * ((B.card : ℝ) * g b1 b2) :=
                  mul_le_mul_of_nonneg_right (hcard_le _) (by positivity)
              _ = (B.card : ℝ) ^ 2 * g b1 b2 := by ring
        _ = (B.card : ℝ) ^ 2 * ∑ b2 ∈ B.filter (fun b => b1 < b), g b1 b2 := (Finset.mul_sum _ _ _).symm
        _ ≤ (B.card : ℝ) ^ 2 * ∑ b2 ∈ B.filter (fun b => b ≠ b1), g b1 b2 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hg_nn _ _)
              (by positivity)
    calc _ ≤ ∑ b1 ∈ B, (B.card : ℝ) ^ 2 * ∑ b2 ∈ B.filter (fun b => b ≠ b1), g b1 b2 := Finset.sum_le_sum ha
      _ = (B.card : ℝ) ^ 2 * ∑ b1 ∈ B, ∑ b2 ∈ B.filter (fun b => b ≠ b1), g b1 b2 := (Finset.mul_sum _ _ _).symm
      _ ≤ K1 ^ 3 * K2 * Z ^ 4 := hB2_sum
  -- 2. pair (b1, b3)
  have h13 : ∑ b1 ∈ B, ∑ b2 ∈ B.filter (fun b => b1 < b),
      ∑ b3 ∈ B.filter (fun b => b2 < b), ∑ _b4 ∈ B.filter (fun b => b3 < b), g b1 b3 ≤
      K1 ^ 3 * K2 * Z ^ 4 := by
    have ha : ∀ b1 ∈ B, ∑ b2 ∈ B.filter (fun b => b1 < b),
        ∑ b3 ∈ B.filter (fun b => b2 < b), ∑ _b4 ∈ B.filter (fun b => b3 < b), g b1 b3 ≤
        (B.card : ℝ) ^ 2 * ∑ b3 ∈ B.filter (fun b => b ≠ b1), g b1 b3 := by
      intro b1 _
      calc _ ≤ ∑ _b2 ∈ B.filter (fun b => b1 < b), (B.card : ℝ) * ∑ b3 ∈ B.filter (fun b => b ≠ b1), g b1 b3 := by
            refine Finset.sum_le_sum fun b2 hb2 => ?_
            have h12lt : b1 < b2 := (Finset.mem_filter.mp hb2).2
            have hsub : B.filter (fun b => b2 < b) ⊆ B.filter (fun b => b ≠ b1) :=
              fun b hb => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hb).1, ne_of_gt (h12lt.trans (Finset.mem_filter.mp hb).2)⟩
            calc ∑ b3 ∈ B.filter (fun b => b2 < b), ∑ _b4 ∈ B.filter (fun b => b3 < b), g b1 b3
                ≤ ∑ b3 ∈ B.filter (fun b => b2 < b), (B.card : ℝ) * g b1 b3 := by
                  refine Finset.sum_le_sum fun b3 _ => ?_
                  rw [Finset.sum_const, nsmul_eq_mul]
                  exact mul_le_mul_of_nonneg_right (hcard_le _) (hg_nn _ _)
              _ = (B.card : ℝ) * ∑ b3 ∈ B.filter (fun b => b2 < b), g b1 b3 := (Finset.mul_sum _ _ _).symm
              _ ≤ (B.card : ℝ) * ∑ b3 ∈ B.filter (fun b => b ≠ b1), g b1 b3 :=
                  mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hg_nn _ _)
                    (Nat.cast_nonneg _)
        _ = ((B.filter (fun b => b1 < b)).card : ℝ) * ((B.card : ℝ) * ∑ b3 ∈ B.filter (fun b => b ≠ b1), g b1 b3) := by simp
        _ ≤ (B.card : ℝ) * ((B.card : ℝ) * ∑ b3 ∈ B.filter (fun b => b ≠ b1), g b1 b3) :=
            mul_le_mul_of_nonneg_right (hcard_le _) (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => hg_nn _ _))
        _ = (B.card : ℝ) ^ 2 * ∑ b3 ∈ B.filter (fun b => b ≠ b1), g b1 b3 := by ring
    calc _ ≤ ∑ b1 ∈ B, (B.card : ℝ) ^ 2 * ∑ b3 ∈ B.filter (fun b => b ≠ b1), g b1 b3 := Finset.sum_le_sum ha
      _ = (B.card : ℝ) ^ 2 * ∑ b1 ∈ B, ∑ b3 ∈ B.filter (fun b => b ≠ b1), g b1 b3 := (Finset.mul_sum _ _ _).symm
      _ ≤ K1 ^ 3 * K2 * Z ^ 4 := hB2_sum
  -- 3. pair (b1, b4)
  have h14 : ∑ b1 ∈ B, ∑ b2 ∈ B.filter (fun b => b1 < b),
      ∑ b3 ∈ B.filter (fun b => b2 < b), ∑ b4 ∈ B.filter (fun b => b3 < b), g b1 b4 ≤
      K1 ^ 3 * K2 * Z ^ 4 := by
    have ha : ∀ b1 ∈ B, ∑ b2 ∈ B.filter (fun b => b1 < b),
        ∑ b3 ∈ B.filter (fun b => b2 < b), ∑ b4 ∈ B.filter (fun b => b3 < b), g b1 b4 ≤
        (B.card : ℝ) ^ 2 * ∑ b4 ∈ B.filter (fun b => b ≠ b1), g b1 b4 := by
      intro b1 _
      calc _ ≤ ∑ _b2 ∈ B.filter (fun b => b1 < b), (B.card : ℝ) * ∑ b4 ∈ B.filter (fun b => b ≠ b1), g b1 b4 := by
            refine Finset.sum_le_sum fun b2 hb2 => ?_
            have h12lt : b1 < b2 := (Finset.mem_filter.mp hb2).2
            calc ∑ b3 ∈ B.filter (fun b => b2 < b), ∑ b4 ∈ B.filter (fun b => b3 < b), g b1 b4
                ≤ ∑ _b3 ∈ B.filter (fun b => b2 < b), ∑ b4 ∈ B.filter (fun b => b ≠ b1), g b1 b4 := by
                  refine Finset.sum_le_sum fun b3 hb3 => ?_
                  have h13lt : b1 < b3 := h12lt.trans (Finset.mem_filter.mp hb3).2
                  have hsub : B.filter (fun b => b3 < b) ⊆ B.filter (fun b => b ≠ b1) :=
                    fun b hb => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hb).1, ne_of_gt (h13lt.trans (Finset.mem_filter.mp hb).2)⟩
                  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hg_nn _ _
              _ = ((B.filter (fun b => b2 < b)).card : ℝ) * ∑ b4 ∈ B.filter (fun b => b ≠ b1), g b1 b4 := by simp
              _ ≤ (B.card : ℝ) * ∑ b4 ∈ B.filter (fun b => b ≠ b1), g b1 b4 :=
                  mul_le_mul_of_nonneg_right (hcard_le _) (Finset.sum_nonneg fun _ _ => hg_nn _ _)
        _ = ((B.filter (fun b => b1 < b)).card : ℝ) * ((B.card : ℝ) * ∑ b4 ∈ B.filter (fun b => b ≠ b1), g b1 b4) := by simp
        _ ≤ (B.card : ℝ) * ((B.card : ℝ) * ∑ b4 ∈ B.filter (fun b => b ≠ b1), g b1 b4) :=
            mul_le_mul_of_nonneg_right (hcard_le _) (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => hg_nn _ _))
        _ = (B.card : ℝ) ^ 2 * ∑ b4 ∈ B.filter (fun b => b ≠ b1), g b1 b4 := by ring
    calc _ ≤ ∑ b1 ∈ B, (B.card : ℝ) ^ 2 * ∑ b4 ∈ B.filter (fun b => b ≠ b1), g b1 b4 := Finset.sum_le_sum ha
      _ = (B.card : ℝ) ^ 2 * ∑ b1 ∈ B, ∑ b4 ∈ B.filter (fun b => b ≠ b1), g b1 b4 := (Finset.mul_sum _ _ _).symm
      _ ≤ K1 ^ 3 * K2 * Z ^ 4 := hB2_sum
  -- 4. pair (b2, b3)
  have h23 : ∑ b1 ∈ B, ∑ b2 ∈ B.filter (fun b => b1 < b),
      ∑ b3 ∈ B.filter (fun b => b2 < b), ∑ _b4 ∈ B.filter (fun b => b3 < b), g b2 b3 ≤
      K1 ^ 3 * K2 * Z ^ 4 := by
    have ha : ∀ b1 ∈ B, ∑ b2 ∈ B.filter (fun b => b1 < b),
        ∑ b3 ∈ B.filter (fun b => b2 < b), ∑ _b4 ∈ B.filter (fun b => b3 < b), g b2 b3 ≤
        (B.card : ℝ) * ∑ b2 ∈ B, ∑ b3 ∈ B.filter (fun b => b ≠ b2), g b2 b3 := by
      intro b1 _
      calc _ ≤ ∑ b2 ∈ B.filter (fun b => b1 < b), (B.card : ℝ) * ∑ b3 ∈ B.filter (fun b => b ≠ b2), g b2 b3 := by
            refine Finset.sum_le_sum fun b2 _ => ?_
            have hsub : B.filter (fun b => b2 < b) ⊆ B.filter (fun b => b ≠ b2) :=
              fun b hb => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hb).1, ne_of_gt (Finset.mem_filter.mp hb).2⟩
            calc ∑ b3 ∈ B.filter (fun b => b2 < b), ∑ _b4 ∈ B.filter (fun b => b3 < b), g b2 b3
                ≤ ∑ b3 ∈ B.filter (fun b => b2 < b), (B.card : ℝ) * g b2 b3 := by
                  refine Finset.sum_le_sum fun b3 _ => ?_
                  rw [Finset.sum_const, nsmul_eq_mul]
                  exact mul_le_mul_of_nonneg_right (hcard_le _) (hg_nn _ _)
              _ = (B.card : ℝ) * ∑ b3 ∈ B.filter (fun b => b2 < b), g b2 b3 := (Finset.mul_sum _ _ _).symm
              _ ≤ (B.card : ℝ) * ∑ b3 ∈ B.filter (fun b => b ≠ b2), g b2 b3 :=
                  mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hg_nn _ _)
                    (Nat.cast_nonneg _)
        _ = (B.card : ℝ) * ∑ b2 ∈ B.filter (fun b => b1 < b), ∑ b3 ∈ B.filter (fun b => b ≠ b2), g b2 b3 :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (B.card : ℝ) * ∑ b2 ∈ B, ∑ b3 ∈ B.filter (fun b => b ≠ b2), g b2 b3 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ => Finset.sum_nonneg fun _ _ => hg_nn _ _) (Nat.cast_nonneg _)
    calc _ ≤ ∑ _b1 ∈ B, (B.card : ℝ) * ∑ b2 ∈ B, ∑ b3 ∈ B.filter (fun b => b ≠ b2), g b2 b3 := Finset.sum_le_sum ha
      _ = (B.card : ℝ) ^ 2 * ∑ b2 ∈ B, ∑ b3 ∈ B.filter (fun b => b ≠ b2), g b2 b3 := by simp [sq, mul_assoc]
      _ ≤ K1 ^ 3 * K2 * Z ^ 4 := hB2_sum
  -- 5. pair (b2, b4)
  have h24 : ∑ b1 ∈ B, ∑ b2 ∈ B.filter (fun b => b1 < b),
      ∑ b3 ∈ B.filter (fun b => b2 < b), ∑ b4 ∈ B.filter (fun b => b3 < b), g b2 b4 ≤
      K1 ^ 3 * K2 * Z ^ 4 := by
    have ha : ∀ b1 ∈ B, ∑ b2 ∈ B.filter (fun b => b1 < b),
        ∑ b3 ∈ B.filter (fun b => b2 < b), ∑ b4 ∈ B.filter (fun b => b3 < b), g b2 b4 ≤
        (B.card : ℝ) * ∑ b2 ∈ B, ∑ b4 ∈ B.filter (fun b => b ≠ b2), g b2 b4 := by
      intro b1 _
      calc _ ≤ ∑ b2 ∈ B.filter (fun b => b1 < b), (B.card : ℝ) * ∑ b4 ∈ B.filter (fun b => b ≠ b2), g b2 b4 := by
            refine Finset.sum_le_sum fun b2 _ => ?_
            calc ∑ b3 ∈ B.filter (fun b => b2 < b), ∑ b4 ∈ B.filter (fun b => b3 < b), g b2 b4
                ≤ ∑ _b3 ∈ B.filter (fun b => b2 < b), ∑ b4 ∈ B.filter (fun b => b ≠ b2), g b2 b4 := by
                  refine Finset.sum_le_sum fun b3 hb3 => ?_
                  have h23lt : b2 < b3 := (Finset.mem_filter.mp hb3).2
                  have hsub : B.filter (fun b => b3 < b) ⊆ B.filter (fun b => b ≠ b2) :=
                    fun b hb => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hb).1, ne_of_gt (h23lt.trans (Finset.mem_filter.mp hb).2)⟩
                  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hg_nn _ _
              _ = ((B.filter (fun b => b2 < b)).card : ℝ) * ∑ b4 ∈ B.filter (fun b => b ≠ b2), g b2 b4 := by simp
              _ ≤ (B.card : ℝ) * ∑ b4 ∈ B.filter (fun b => b ≠ b2), g b2 b4 :=
                  mul_le_mul_of_nonneg_right (hcard_le _) (Finset.sum_nonneg fun _ _ => hg_nn _ _)
        _ = (B.card : ℝ) * ∑ b2 ∈ B.filter (fun b => b1 < b), ∑ b4 ∈ B.filter (fun b => b ≠ b2), g b2 b4 :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (B.card : ℝ) * ∑ b2 ∈ B, ∑ b4 ∈ B.filter (fun b => b ≠ b2), g b2 b4 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ => Finset.sum_nonneg fun _ _ => hg_nn _ _) (Nat.cast_nonneg _)
    calc _ ≤ ∑ _b1 ∈ B, (B.card : ℝ) * ∑ b2 ∈ B, ∑ b4 ∈ B.filter (fun b => b ≠ b2), g b2 b4 := Finset.sum_le_sum ha
      _ = (B.card : ℝ) ^ 2 * ∑ b2 ∈ B, ∑ b4 ∈ B.filter (fun b => b ≠ b2), g b2 b4 := by simp [sq, mul_assoc]
      _ ≤ K1 ^ 3 * K2 * Z ^ 4 := hB2_sum
  -- 6. pair (b3, b4)
  have h34 : ∑ b1 ∈ B, ∑ b2 ∈ B.filter (fun b => b1 < b),
      ∑ b3 ∈ B.filter (fun b => b2 < b), ∑ b4 ∈ B.filter (fun b => b3 < b), g b3 b4 ≤
      K1 ^ 3 * K2 * Z ^ 4 := by
    have ha : ∀ b1 ∈ B, ∀ b2 ∈ B.filter (fun b => b1 < b),
        ∑ b3 ∈ B.filter (fun b => b2 < b), ∑ b4 ∈ B.filter (fun b => b3 < b), g b3 b4 ≤
        ∑ b3 ∈ B, ∑ b4 ∈ B.filter (fun b => b ≠ b3), g b3 b4 := by
      intro b1 _ b2 _
      calc ∑ b3 ∈ B.filter (fun b => b2 < b), ∑ b4 ∈ B.filter (fun b => b3 < b), g b3 b4
          ≤ ∑ b3 ∈ B.filter (fun b => b2 < b), ∑ b4 ∈ B.filter (fun b => b ≠ b3), g b3 b4 := by
            refine Finset.sum_le_sum fun b3 _ => ?_
            have hsub : B.filter (fun b => b3 < b) ⊆ B.filter (fun b => b ≠ b3) :=
              fun b hb => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hb).1, ne_of_gt (Finset.mem_filter.mp hb).2⟩
            exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hg_nn _ _
        _ ≤ ∑ b3 ∈ B, ∑ b4 ∈ B.filter (fun b => b ≠ b3), g b3 b4 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
              Finset.sum_nonneg fun _ _ => hg_nn _ _
    have hb : ∀ b1 ∈ B, ∑ b2 ∈ B.filter (fun b => b1 < b),
        ∑ b3 ∈ B.filter (fun b => b2 < b), ∑ b4 ∈ B.filter (fun b => b3 < b), g b3 b4 ≤
        (B.card : ℝ) * ∑ b3 ∈ B, ∑ b4 ∈ B.filter (fun b => b ≠ b3), g b3 b4 := by
      intro b1 hb1
      calc _ ≤ ∑ _b2 ∈ B.filter (fun b => b1 < b), ∑ b3 ∈ B, ∑ b4 ∈ B.filter (fun b => b ≠ b3), g b3 b4 :=
            Finset.sum_le_sum fun b2 hb2 => ha b1 hb1 b2 hb2
        _ = ((B.filter (fun b => b1 < b)).card : ℝ) * ∑ b3 ∈ B, ∑ b4 ∈ B.filter (fun b => b ≠ b3), g b3 b4 := by simp
        _ ≤ (B.card : ℝ) * ∑ b3 ∈ B, ∑ b4 ∈ B.filter (fun b => b ≠ b3), g b3 b4 :=
            mul_le_mul_of_nonneg_right (hcard_le _) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hg_nn _ _)
    calc _ ≤ ∑ _b1 ∈ B, (B.card : ℝ) * ∑ b3 ∈ B, ∑ b4 ∈ B.filter (fun b => b ≠ b3), g b3 b4 := Finset.sum_le_sum hb
      _ = (B.card : ℝ) ^ 2 * ∑ b3 ∈ B, ∑ b4 ∈ B.filter (fun b => b ≠ b3), g b3 b4 := by simp [sq, mul_assoc]
      _ ≤ K1 ^ 3 * K2 * Z ^ 4 := hB2_sum
  -- Combine via pointwise mul6_le_sixth_avg.
  have hcomb : ∑ b1 ∈ B, ∑ b2 ∈ B.filter (fun b => b1 < b),
      ∑ b3 ∈ B.filter (fun b => b2 < b), ∑ b4 ∈ B.filter (fun b => b3 < b),
        F_t 4 ((b2 - b1).natAbs / a) * F_t 4 ((b3 - b1).natAbs / a) * F_t 4 ((b4 - b1).natAbs / a) *
        F_t 4 ((b3 - b2).natAbs / a) * F_t 4 ((b4 - b2).natAbs / a) * F_t 4 ((b4 - b3).natAbs / a) ≤
      (∑ b1 ∈ B, ∑ b2 ∈ B.filter (fun b => b1 < b),
        ∑ b3 ∈ B.filter (fun b => b2 < b), ∑ b4 ∈ B.filter (fun b => b3 < b),
        (g b1 b2 + g b1 b3 + g b1 b4 + g b2 b3 + g b2 b4 + g b3 b4)) / 6 := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun b1 _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun b2 _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun b3 _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun b4 _ => ?_
    exact mul6_le_sixth_avg (F_t_pos 4 _).le (F_t_pos 4 _).le (F_t_pos 4 _).le
      (F_t_pos 4 _).le (F_t_pos 4 _).le (F_t_pos 4 _).le
  simp only [Finset.sum_add_distrib] at hcomb
  linarith

private def hitN (a n : ℕ) (b : ℤ) : Prop :=
  ∃ q : ℕ, Nat.Prime q ∧ (n : ℤ) + b = (a : ℤ) * (q : ℤ)

private lemma signedA_abs_le (a : ℕ) (h : ℝ) (b : ℤ) (hb : b ∈ signedA a h) :
    |b| ≤ (Nat.floor h : ℤ) := by
  rcases Finset.mem_union.mp hb with hp | hn
  · obtain ⟨p, hpA, rfl⟩ := Finset.mem_image.mp hp
    rw [abs_of_nonneg (Nat.cast_nonneg p)]
    exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hpA).1).2
  · obtain ⟨p, hpA, rfl⟩ := Finset.mem_image.mp hn
    rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg p)]
    exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hpA).1).2

private lemma mem_signedA_copA (a : ℕ) (ha : 1 ≤ a) (h : ℝ) (b : ℤ) (hb : b ∈ signedA a h) :
    ∃ c ∈ (Finset.range a).filter (fun c => Nat.Coprime c a), b ∈ classA a h c := by
  have haZ : (a : ℤ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
  let c := Int.toNat (b.emod (a : ℤ))
  have hc_lt : c < a := by
    have h1 : 0 ≤ b.emod (a : ℤ) := Int.emod_nonneg b haZ
    have h2 : b.emod (a : ℤ) < (a : ℤ) := Int.emod_lt_of_pos b (by exact_mod_cast ha)
    omega
  have hc_eq : (c : ℤ) = b.emod (a : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg b haZ)
  have hdm : b.emod (a : ℤ) + (a : ℤ) * (b / (a : ℤ)) = b := Int.emod_add_mul_ediv b (a : ℤ)
  have hbdvd : (a : ℤ) ∣ (b - (c : ℤ)) := ⟨b / (a : ℤ), by linarith⟩
  have hb_prime : Nat.Prime b.natAbs ∧ ¬ b.natAbs ∣ a := by
    rcases Finset.mem_union.mp hb with hp | hn
    · obtain ⟨p, hpA, rfl⟩ := Finset.mem_image.mp hp
      rcases Finset.mem_filter.mp hpA with ⟨_, hpp, hndvd⟩
      simpa [Int.natAbs_natCast] using And.intro hpp hndvd
    · obtain ⟨p, hpA, rfl⟩ := Finset.mem_image.mp hn
      rcases Finset.mem_filter.mp hpA with ⟨_, hpp, hndvd⟩
      simpa [Int.natAbs_neg, Int.natAbs_natCast] using And.intro hpp hndvd
  have hcop_ca : Nat.Coprime c a := by
    refine Nat.coprime_of_dvd fun q hqp hqc hqa => ?_
    have hqcZ : (q : ℤ) ∣ (c : ℤ) := by exact_mod_cast hqc
    have hqaZ : (q : ℤ) ∣ (a : ℤ) := by exact_mod_cast hqa
    have hqbZ : (q : ℤ) ∣ b := by
      have h1 : (q : ℤ) ∣ (c : ℤ) + (a : ℤ) * (b / (a : ℤ)) :=
        dvd_add hqcZ (dvd_mul_of_dvd_left hqaZ _)
      rwa [hc_eq, hdm] at h1
    have hqb : q ∣ b.natAbs := Int.natCast_dvd.mp hqbZ
    have hqp_eq : q = b.natAbs := (Nat.prime_dvd_prime_iff_eq hqp hb_prime.1).mp hqb
    exact hb_prime.2 (hqp_eq ▸ hqa)
  exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hc_lt, hcop_ca⟩,
    Finset.mem_filter.mpr ⟨hb, hbdvd⟩⟩

private lemma classA_congr (a c : ℕ) (h : ℝ) (b1 b2 : ℤ)
    (hb1 : b1 ∈ classA a h c) (hb2 : b2 ∈ classA a h c) : (a : ℤ) ∣ (b2 - b1) := by
  obtain ⟨k1, hk1⟩ := (Finset.mem_filter.mp hb1).2
  obtain ⟨k2, hk2⟩ := (Finset.mem_filter.mp hb2).2
  exact ⟨k2 - k1, by linarith⟩

-- Lemma 80 (j = 1): sum_{n in I} rhoA a h n <= C_1 * H * M_a.
theorem first_moment_rhoA_le (a : ℕ) (ha : 1 ≤ a) (X H h D : ℝ)
    (hD : 1 < D) (hX : 16 ≤ X) (hh : 3 ≤ h) (h2a : 2 * (a : ℝ) ≤ h)
    (hH : 2 * h + 2 * (a : ℝ) ≤ H)
    (hlog_Ha : Real.log X / 4 ≤ Real.log (H / (a : ℝ)))
    (hlog_ha : Real.log h / (2 * D) ≤ Real.log (h / (a : ℝ))) :
    ∑ n ∈ Finset.Icc (Nat.ceil X) (Nat.floor (X + H)), (rhoA a h n : ℝ) ≤
      184320 * C_sieve * D * H * (h / ((a : ℝ) * Real.log X * Real.log h)) := by
  classical
  let I := Finset.Icc (Nat.ceil X) (Nat.floor (X + H))
  let copA := (Finset.range a).filter (fun c => Nat.Coprime c a)
  have hH_pos : 0 < H := by linarith
  have hcard_copA : copA.card = Nat.totient a := by
    dsimp [copA]
    rw [Nat.totient_eq_card_coprime]
    congr 1
    ext c
    simp only [Finset.mem_filter, Finset.mem_range, Nat.coprime_comm]
  have hA_sub : signedA a h ⊆ copA.biUnion (fun c => classA a h c) := by
    intro b hb
    obtain ⟨c, hc, hbc⟩ := mem_signedA_copA a ha h b hb
    exact Finset.mem_biUnion.mpr ⟨c, hc, hbc⟩
  have hswap : ∑ n ∈ I, (rhoA a h n : ℝ) =
      ∑ b ∈ signedA a h, ((I.filter (fun n => hitN a n b)).card : ℝ) := by
    have hL : ∑ n ∈ I, (rhoA a h n : ℝ) =
        ∑ n ∈ I, ∑ b ∈ signedA a h, if hitN a n b then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun n _ => ?_
      unfold rhoA
      rw [Finset.card_filter]
      simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hhit : hitN a n b
      · have hhit' : ∃ q : ℕ, Nat.Prime q ∧ (n : ℤ) + b = (a : ℤ) * (q : ℤ) := hhit
        simp [hhit, hhit']
      · have hhit' : ¬ ∃ q : ℕ, Nat.Prime q ∧ (n : ℤ) + b = (a : ℤ) * (q : ℤ) := hhit
        simp [hhit, hhit']
    rw [hL, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.card_filter]
    simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [hswap]
  have h1 : ∑ b ∈ signedA a h, ((I.filter (fun n => hitN a n b)).card : ℝ) ≤
      ∑ c ∈ copA, ∑ b ∈ classA a h c, ((I.filter (fun n => hitN a n b)).card : ℝ) := by
    have hstep : ∑ b ∈ signedA a h, ((I.filter (fun n => hitN a n b)).card : ℝ) ≤
        ∑ b ∈ copA.biUnion (fun c => classA a h c), ((I.filter (fun n => hitN a n b)).card : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hA_sub (fun _ _ _ => Nat.cast_nonneg _)
    exact hstep.trans (real_sum_biUnion_le copA (fun c => classA a h c)
      (fun b => ((I.filter (fun n => hitN a n b)).card : ℝ)) (fun _ => Nat.cast_nonneg _))
  have hsingle : ∀ b ∈ signedA a h,
      ((I.filter (fun n => hitN a n b)).card : ℝ) ≤
        512 * C_sieve * (H / ((a : ℝ) * Real.log X)) := by
    intro b hb
    have hcnt := count_n_tuple_le 1 a le_rfl (by omega) ha X H h hX hH hh hlog_Ha
      (fun _ => b) (fun i j hij => (lt_irrefl _ (Subsingleton.elim i j ▸ hij)).elim)
      (fun _ => signedA_abs_le a h b hb) (fun _ => by simp)
    have hfilt_eq : I.filter (fun n => ∀ _ : Fin 1, hitN a n b) = I.filter (fun n => hitN a n b) := by
      ext n; simp
    have hpairs_empty : ((Finset.univ : Finset (Fin 1 × Fin 1)).filter (fun ij => ij.1 < ij.2)) = ∅ := by
      ext ⟨i, j⟩; simp [Subsingleton.elim i j]
    change ((I.filter (fun n => ∀ _ : Fin 1, hitN a n b)).card : ℝ) ≤ _ at hcnt
    rw [hfilt_eq, hpairs_empty, Finset.prod_empty, mul_one, pow_one] at hcnt
    exact hcnt
  have h2 : ∑ c ∈ copA, ∑ b ∈ classA a h c, ((I.filter (fun n => hitN a n b)).card : ℝ) ≤
      (Nat.totient a : ℝ) * (360 * D * (h / ((Nat.totient a : ℝ) * Real.log h))) *
        (512 * C_sieve * (H / ((a : ℝ) * Real.log X))) := by
    have hinner : ∀ c ∈ copA,
        ∑ b ∈ classA a h c, ((I.filter (fun n => hitN a n b)).card : ℝ) ≤
        (360 * D * (h / ((Nat.totient a : ℝ) * Real.log h))) *
          (512 * C_sieve * (H / ((a : ℝ) * Real.log X))) := by
      intro c _
      calc _ ≤ ∑ _b ∈ classA a h c, (512 * C_sieve * (H / ((a : ℝ) * Real.log X))) :=
            Finset.sum_le_sum fun b hb => hsingle b (Finset.mem_filter.mp hb).1
        _ = ((classA a h c).card : ℝ) * (512 * C_sieve * (H / ((a : ℝ) * Real.log X))) := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (card_classA_le a c h D ha hD hh h2a hlog_ha)
            (by have := C_sieve_pos; have : 0 < Real.log X := Real.log_pos (by linarith); positivity)
    calc _ ≤ ∑ _c ∈ copA, ((360 * D * (h / ((Nat.totient a : ℝ) * Real.log h))) *
            (512 * C_sieve * (H / ((a : ℝ) * Real.log X)))) := Finset.sum_le_sum hinner
      _ = (copA.card : ℝ) * ((360 * D * (h / ((Nat.totient a : ℝ) * Real.log h))) *
            (512 * C_sieve * (H / ((a : ℝ) * Real.log X)))) := by simp
      _ = _ := by rw [hcard_copA]; ring
  have hphi_pos : (0 : ℝ) < (Nat.totient a : ℝ) := by exact_mod_cast Nat.totient_pos.mpr ha
  have hrew : (Nat.totient a : ℝ) * (360 * D * (h / ((Nat.totient a : ℝ) * Real.log h))) *
        (512 * C_sieve * (H / ((a : ℝ) * Real.log X))) =
      184320 * C_sieve * D * H * (h / ((a : ℝ) * Real.log X * Real.log h)) := by
    field_simp [hphi_pos.ne']
    ring
  linarith [h1.trans h2]

private lemma choose1_moment_class_le (a c : ℕ) (ha : 1 ≤ a) (X H h D : ℝ)
    (hD : 1 < D) (hX : 16 ≤ X) (hh : 3 ≤ h) (h2a : 2 * (a : ℝ) ≤ h)
    (hH : 2 * h + 2 * (a : ℝ) ≤ H)
    (hlog_Ha : Real.log X / 4 ≤ Real.log (H / (a : ℝ)))
    (hlog_ha : Real.log h / (2 * D) ≤ Real.log (h / (a : ℝ))) :
    let I := Finset.Icc (Nat.ceil X) (Nat.floor (X + H))
    let B := classA a h c
    let Z := h / ((Nat.totient a : ℝ) * Real.log h)
    ∑ n ∈ I, ((((B.filter (hitN a n)).card.choose 1 : ℕ) : ℝ)) ≤
      (512 * C_sieve) * (H / (a : ℝ)) * ((360 * D) * (Z / Real.log X)) := by
  classical
  intro I B Z
  have hH_pos : 0 < H := by linarith
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have hB_card : (B.card : ℝ) ≤ (360 * D) * Z := card_classA_le a c h D ha hD hh h2a hlog_ha
  have heq : ∑ n ∈ I, ((((B.filter (hitN a n)).card.choose 1 : ℕ) : ℝ)) =
      ∑ b1 ∈ B, ((I.filter (fun n => hitN a n b1)).card : ℝ) := by
    simp only [Nat.choose_one_right, Finset.card_filter, Nat.cast_sum, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero]
    exact Finset.sum_comm
  rw [heq]
  have hterm : ∀ b1 ∈ B, ((I.filter (fun n => hitN a n b1)).card : ℝ) ≤
      512 * C_sieve * (H / ((a : ℝ) * Real.log X)) := by
    intro b1 hb1
    have hcnt := count_n_tuple_le 1 a le_rfl (by omega) ha X H h hX hH hh hlog_Ha
      (fun _ => b1) (fun i j hij => (lt_irrefl _ (Subsingleton.elim i j ▸ hij)).elim)
      (fun _ => signedA_abs_le a h b1 (Finset.mem_filter.mp hb1).1) (fun _ => by simp)
    have hfeq : I.filter (fun n => ∀ _ : Fin 1, hitN a n b1) = I.filter (fun n => hitN a n b1) := by
      ext n; simp
    have hpe : ((Finset.univ : Finset (Fin 1 × Fin 1)).filter (fun ij => ij.1 < ij.2)) = ∅ := by
      ext ⟨i, j⟩; simp [Subsingleton.elim i j]
    change ((I.filter (fun n => ∀ _ : Fin 1, hitN a n b1)).card : ℝ) ≤ _ at hcnt
    rw [hfeq, hpe, Finset.prod_empty, mul_one, pow_one] at hcnt
    exact hcnt
  calc ∑ b1 ∈ B, ((I.filter (fun n => hitN a n b1)).card : ℝ)
      ≤ ∑ _b1 ∈ B, (512 * C_sieve * (H / ((a : ℝ) * Real.log X))) := Finset.sum_le_sum hterm
    _ = (B.card : ℝ) * (512 * C_sieve * (H / ((a : ℝ) * Real.log X))) := by simp
    _ ≤ ((360 * D) * Z) * (512 * C_sieve * (H / ((a : ℝ) * Real.log X))) :=
        mul_le_mul_of_nonneg_right hB_card (by have := C_sieve_pos; positivity)
    _ = (512 * C_sieve) * (H / (a : ℝ)) * ((360 * D) * (Z / Real.log X)) := by ring

private lemma choose2_moment_class_le (a c : ℕ) (ha : 1 ≤ a) (X H h D K2 : ℝ)
    (hD : 1 < D) (hK2 : 0 ≤ K2) (hX : 16 ≤ X) (hh : 3 ≤ h) (h2a : 2 * (a : ℝ) ≤ h)
    (hH : 2 * h + 2 * (a : ℝ) ≤ H)
    (hlog_Ha : Real.log X / 4 ≤ Real.log (H / (a : ℝ)))
    (hlog_ha : Real.log h / (2 * D) ≤ Real.log (h / (a : ℝ)))
    (hF2_hyp : ∀ b0 ∈ classA a h c,
      ∑ b ∈ (classA a h c).filter (fun b => b ≠ b0), (F_t 2 ((b - b0).natAbs / a)) ^ 1 ≤
        K2 * (h / ((Nat.totient a : ℝ) * Real.log h))) :
    let I := Finset.Icc (Nat.ceil X) (Nat.floor (X + H))
    let B := classA a h c
    let Z := h / ((Nat.totient a : ℝ) * Real.log h)
    ∑ n ∈ I, ((((B.filter (hitN a n)).card.choose 2 : ℕ) : ℝ)) ≤
      (512 * C_sieve) * (H / (a : ℝ)) * ((360 * D) * K2 * (Z / Real.log X) ^ 2) := by
  classical
  intro I B Z
  have hH_pos : 0 < H := by linarith
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have hlogh_pos : 0 < Real.log h := Real.log_pos (by linarith)
  have hphi_pos : (0 : ℝ) < (Nat.totient a : ℝ) := by exact_mod_cast Nat.totient_pos.mpr ha
  have hZ_nn : 0 ≤ Z := by dsimp [Z]; positivity
  have hB_card : (B.card : ℝ) ≤ (360 * D) * Z := card_classA_le a c h D ha hD hh h2a hlog_ha
  have heq : ∑ n ∈ I, ((((B.filter (hitN a n)).card.choose 2 : ℕ) : ℝ)) =
      ∑ b1 ∈ B, ∑ b2 ∈ B.filter (fun b => b1 < b),
        ((I.filter (fun n => hitN a n b1 ∧ hitN a n b2)).card : ℝ) := by
    have h1 : ∀ n ∈ I, ((((B.filter (hitN a n)).card.choose 2 : ℕ) : ℝ)) =
        ∑ b1 ∈ B, ∑ b2 ∈ B.filter (fun b => b1 < b),
          if hitN a n b1 ∧ hitN a n b2 then (1 : ℝ) else 0 := by
      intro n _
      rw [← sum_lt2_eq_choose (B.filter (hitN a n))]
      push_cast
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun b1 _ => ?_
      by_cases h1 : hitN a n b1
      · rw [if_pos h1]
        have hf : (B.filter (hitN a n)).filter (fun b2 => b1 < b2) =
            (B.filter (fun b => b1 < b)).filter (fun b2 => hitN a n b2) := by
          ext b2; simp only [Finset.mem_filter]; tauto
        rw [hf, Finset.card_filter]
        simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
        refine Finset.sum_congr rfl fun b2 _ => by simp [h1]
      · rw [if_neg h1]
        symm
        exact Finset.sum_eq_zero fun b2 _ => by simp [h1]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b1 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b2 _ => ?_
    rw [Finset.card_filter]
    simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [heq]
  have hterm : ∀ b1 ∈ B, ∀ b2 ∈ B.filter (fun b => b1 < b),
      ((I.filter (fun n => hitN a n b1 ∧ hitN a n b2)).card : ℝ) ≤
        512 * C_sieve * (H / ((a : ℝ) * (Real.log X) ^ 2)) * F_t 2 ((b2 - b1).natAbs / a) := by
    intro b1 hb1 b2 hb2
    have hb2B : b2 ∈ B := (Finset.mem_filter.mp hb2).1
    have h12 : b1 < b2 := (Finset.mem_filter.mp hb2).2
    let bv : Fin 2 → ℤ := fun i => match i with | ⟨0, _⟩ => b1 | ⟨1, _⟩ => b2
    have hmono : StrictMono bv := by
      intro i j hij
      have hij' : i.1 < j.1 := hij
      fin_cases i <;> fin_cases j <;> dsimp [bv] at hij' ⊢ <;> omega
    have hcnt := count_n_tuple_le 2 a (by omega) (by omega) ha X H h hX hH hh hlog_Ha bv hmono
      (fun i => by fin_cases i <;> dsimp [bv]
                   · exact signedA_abs_le a h b1 (Finset.mem_filter.mp hb1).1
                   · exact signedA_abs_le a h b2 (Finset.mem_filter.mp hb2B).1)
      (fun i => by fin_cases i <;> dsimp [bv]
                   · simp
                   · exact classA_congr a c h b1 b2 hb1 hb2B)
    have hfeq : I.filter (fun n => ∀ i : Fin 2, hitN a n (bv i)) =
        I.filter (fun n => hitN a n b1 ∧ hitN a n b2) := by
      ext n; simp [bv, Fin.forall_fin_two]
    have hpe : ((Finset.univ : Finset (Fin 2 × Fin 2)).filter (fun ij => ij.1 < ij.2)) =
        {((0 : Fin 2), (1 : Fin 2))} := by decide
    change ((I.filter (fun n => ∀ i : Fin 2, hitN a n (bv i))).card : ℝ) ≤ _ at hcnt
    rw [hfeq, hpe, Finset.prod_singleton] at hcnt
    exact hcnt
  have hsum := Finset.sum_le_sum fun b1 hb1 => Finset.sum_le_sum fun b2 hb2 => hterm b1 hb1 b2 hb2
  have hfac : (∑ b1 ∈ B, ∑ b2 ∈ B.filter (fun b => b1 < b),
        512 * C_sieve * (H / ((a : ℝ) * (Real.log X) ^ 2)) * F_t 2 ((b2 - b1).natAbs / a)) =
      (512 * C_sieve * (H / ((a : ℝ) * (Real.log X) ^ 2))) *
        ∑ b1 ∈ B, ∑ b2 ∈ B.filter (fun b => b1 < b), F_t 2 ((b2 - b1).natAbs / a) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b1 _ => (Finset.mul_sum _ _ _).symm
  rw [hfac] at hsum
  have hF2 := sum_F2_class_le a B (360 * D) K2 Z (by linarith) hK2 hZ_nn hB_card
    (by simpa only [pow_one] using hF2_hyp)
  have hmul := mul_le_mul_of_nonneg_left hF2 (show 0 ≤ 512 * C_sieve * (H / ((a : ℝ) * (Real.log X) ^ 2)) by
    have := C_sieve_pos; positivity)
  calc _ ≤ (512 * C_sieve * (H / ((a : ℝ) * (Real.log X) ^ 2))) * ((360 * D) * K2 * Z ^ 2) := hsum.trans hmul
    _ = (512 * C_sieve) * (H / (a : ℝ)) * ((360 * D) * K2 * (Z / Real.log X) ^ 2) := by ring

private lemma choose3_moment_class_le (a c : ℕ) (ha : 1 ≤ a) (X H h D K2 : ℝ)
    (hD : 1 < D) (hK2 : 0 ≤ K2) (hX : 16 ≤ X) (hh : 3 ≤ h) (h2a : 2 * (a : ℝ) ≤ h)
    (hH : 2 * h + 2 * (a : ℝ) ≤ H)
    (hlog_Ha : Real.log X / 4 ≤ Real.log (H / (a : ℝ)))
    (hlog_ha : Real.log h / (2 * D) ≤ Real.log (h / (a : ℝ)))
    (hF3_hyp : ∀ b0 ∈ classA a h c,
      ∑ b ∈ (classA a h c).filter (fun b => b ≠ b0), (F_t 3 ((b - b0).natAbs / a)) ^ 3 ≤
        K2 * (h / ((Nat.totient a : ℝ) * Real.log h))) :
    let I := Finset.Icc (Nat.ceil X) (Nat.floor (X + H))
    let B := classA a h c
    let Z := h / ((Nat.totient a : ℝ) * Real.log h)
    ∑ n ∈ I, ((((B.filter (hitN a n)).card.choose 3 : ℕ) : ℝ)) ≤
      (512 * C_sieve) * (H / (a : ℝ)) * ((360 * D) ^ 2 * K2 * (Z / Real.log X) ^ 3) := by
  classical
  intro I B Z
  have hH_pos : 0 < H := by linarith
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have hlogh_pos : 0 < Real.log h := Real.log_pos (by linarith)
  have hphi_pos : (0 : ℝ) < (Nat.totient a : ℝ) := by exact_mod_cast Nat.totient_pos.mpr ha
  have hZ_nn : 0 ≤ Z := by dsimp [Z]; positivity
  have hB_card : (B.card : ℝ) ≤ (360 * D) * Z := card_classA_le a c h D ha hD hh h2a hlog_ha
  have heq : ∑ n ∈ I, ((((B.filter (hitN a n)).card.choose 3 : ℕ) : ℝ)) =
      ∑ b1 ∈ B, ∑ b2 ∈ B.filter (fun b => b1 < b), ∑ b3 ∈ B.filter (fun b => b2 < b),
        ((I.filter (fun n => hitN a n b1 ∧ hitN a n b2 ∧ hitN a n b3)).card : ℝ) := by
    have h1 : ∀ n ∈ I, ((((B.filter (hitN a n)).card.choose 3 : ℕ) : ℝ)) =
        ∑ b1 ∈ B, ∑ b2 ∈ B.filter (fun b => b1 < b), ∑ b3 ∈ B.filter (fun b => b2 < b),
          if hitN a n b1 ∧ hitN a n b2 ∧ hitN a n b3 then (1 : ℝ) else 0 := by
      intro n _
      rw [← sum_lt3_eq_choose (B.filter (hitN a n))]
      push_cast
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun b1 _ => ?_
      by_cases h1 : hitN a n b1
      · rw [if_pos h1]
        have hf1 : (B.filter (hitN a n)).filter (fun b => b1 < b) =
            (B.filter (fun b => b1 < b)).filter (hitN a n) := by ext b; simp only [Finset.mem_filter]; tauto
        rw [hf1, Finset.sum_filter]
        refine Finset.sum_congr rfl fun b2 _ => ?_
        by_cases h2 : hitN a n b2
        · rw [if_pos h2]
          have hf2 : (B.filter (hitN a n)).filter (fun b => b2 < b) =
              (B.filter (fun b => b2 < b)).filter (hitN a n) := by ext b; simp only [Finset.mem_filter]; tauto
          rw [hf2, Finset.card_filter]
          simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
          refine Finset.sum_congr rfl fun b3 _ => by simp [h1, h2]
        · rw [if_neg h2]
          symm; exact Finset.sum_eq_zero fun b3 _ => by simp [h1, h2]
      · rw [if_neg h1]
        symm; exact Finset.sum_eq_zero fun b2 _ => Finset.sum_eq_zero fun b3 _ => by simp [h1]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b1 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b2 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b3 _ => ?_
    rw [Finset.card_filter]
    simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [heq]
  have hterm : ∀ b1 ∈ B, ∀ b2 ∈ B.filter (fun b => b1 < b), ∀ b3 ∈ B.filter (fun b => b2 < b),
      ((I.filter (fun n => hitN a n b1 ∧ hitN a n b2 ∧ hitN a n b3)).card : ℝ) ≤
        512 * C_sieve * (H / ((a : ℝ) * (Real.log X) ^ 3)) *
          (F_t 3 ((b2 - b1).natAbs / a) * F_t 3 ((b3 - b1).natAbs / a) * F_t 3 ((b3 - b2).natAbs / a)) := by
    intro b1 hb1 b2 hb2 b3 hb3
    have hb2B : b2 ∈ B := (Finset.mem_filter.mp hb2).1
    have h12 : b1 < b2 := (Finset.mem_filter.mp hb2).2
    have hb3B : b3 ∈ B := (Finset.mem_filter.mp hb3).1
    have h23 : b2 < b3 := (Finset.mem_filter.mp hb3).2
    let bv : Fin 3 → ℤ := fun i => match i with | ⟨0, _⟩ => b1 | ⟨1, _⟩ => b2 | ⟨2, _⟩ => b3
    have hmono : StrictMono bv := by
      intro i j hij
      have hij' : i.1 < j.1 := hij
      fin_cases i <;> fin_cases j <;> dsimp [bv] at hij' ⊢ <;> omega
    have hcnt := count_n_tuple_le 3 a (by omega) (by omega) ha X H h hX hH hh hlog_Ha bv hmono
      (fun i => by fin_cases i <;> dsimp [bv]
                   · exact signedA_abs_le a h b1 (Finset.mem_filter.mp hb1).1
                   · exact signedA_abs_le a h b2 (Finset.mem_filter.mp hb2B).1
                   · exact signedA_abs_le a h b3 (Finset.mem_filter.mp hb3B).1)
      (fun i => by fin_cases i <;> dsimp [bv]
                   · simp
                   · exact classA_congr a c h b1 b2 hb1 hb2B
                   · exact classA_congr a c h b1 b3 hb1 hb3B)
    have hfeq : I.filter (fun n => ∀ i : Fin 3, hitN a n (bv i)) =
        I.filter (fun n => hitN a n b1 ∧ hitN a n b2 ∧ hitN a n b3) := by
      ext n
      simp only [Finset.mem_filter, Fin.forall_fin_succ, Fin.isEmpty_iff, IsEmpty.forall_iff,
        and_true, bv]
      rfl
    have hpe : ((Finset.univ : Finset (Fin 3 × Fin 3)).filter (fun ij => ij.1 < ij.2)) =
        {((0 : Fin 3), (1 : Fin 3)), ((0 : Fin 3), (2 : Fin 3)), ((1 : Fin 3), (2 : Fin 3))} := by
      decide
    change ((I.filter (fun n => ∀ i : Fin 3, hitN a n (bv i))).card : ℝ) ≤ _ at hcnt
    rw [hfeq, hpe, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_singleton] at hcnt
    dsimp [bv] at hcnt
    refine hcnt.trans_eq ?_
    ring
  have hsum := Finset.sum_le_sum fun b1 hb1 => Finset.sum_le_sum fun b2 hb2 =>
    Finset.sum_le_sum fun b3 hb3 => hterm b1 hb1 b2 hb2 b3 hb3
  have hfac : (∑ b1 ∈ B, ∑ b2 ∈ B.filter (fun b => b1 < b), ∑ b3 ∈ B.filter (fun b => b2 < b),
        512 * C_sieve * (H / ((a : ℝ) * (Real.log X) ^ 3)) *
          (F_t 3 ((b2 - b1).natAbs / a) * F_t 3 ((b3 - b1).natAbs / a) * F_t 3 ((b3 - b2).natAbs / a))) =
      (512 * C_sieve * (H / ((a : ℝ) * (Real.log X) ^ 3))) *
        ∑ b1 ∈ B, ∑ b2 ∈ B.filter (fun b => b1 < b), ∑ b3 ∈ B.filter (fun b => b2 < b),
          F_t 3 ((b2 - b1).natAbs / a) * F_t 3 ((b3 - b1).natAbs / a) * F_t 3 ((b3 - b2).natAbs / a) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b1 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b2 _ => (Finset.mul_sum _ _ _).symm
  rw [hfac] at hsum
  have hF3 := sum_F3_class_le a B (360 * D) K2 Z (by linarith) hK2 hZ_nn hB_card hF3_hyp
  have hmul := mul_le_mul_of_nonneg_left hF3 (show 0 ≤ 512 * C_sieve * (H / ((a : ℝ) * (Real.log X) ^ 3)) by
    have := C_sieve_pos; positivity)
  calc _ ≤ (512 * C_sieve * (H / ((a : ℝ) * (Real.log X) ^ 3))) * ((360 * D) ^ 2 * K2 * Z ^ 3) := hsum.trans hmul
    _ = (512 * C_sieve) * (H / (a : ℝ)) * ((360 * D) ^ 2 * K2 * (Z / Real.log X) ^ 3) := by ring

private lemma choose4_moment_class_le (a c : ℕ) (ha : 1 ≤ a) (X H h D K2 : ℝ)
    (hD : 1 < D) (hK2 : 0 ≤ K2) (hX : 16 ≤ X) (hh : 3 ≤ h) (h2a : 2 * (a : ℝ) ≤ h)
    (hH : 2 * h + 2 * (a : ℝ) ≤ H)
    (hlog_Ha : Real.log X / 4 ≤ Real.log (H / (a : ℝ)))
    (hlog_ha : Real.log h / (2 * D) ≤ Real.log (h / (a : ℝ)))
    (hF4_hyp : ∀ b0 ∈ classA a h c,
      ∑ b ∈ (classA a h c).filter (fun b => b ≠ b0), (F_t 4 ((b - b0).natAbs / a)) ^ 6 ≤
        K2 * (h / ((Nat.totient a : ℝ) * Real.log h))) :
    let I := Finset.Icc (Nat.ceil X) (Nat.floor (X + H))
    let B := classA a h c
    let Z := h / ((Nat.totient a : ℝ) * Real.log h)
    ∑ n ∈ I, ((((B.filter (hitN a n)).card.choose 4 : ℕ) : ℝ)) ≤
      (512 * C_sieve) * (H / (a : ℝ)) * ((360 * D) ^ 3 * K2 * (Z / Real.log X) ^ 4) := by
  classical
  intro I B Z
  have hH_pos : 0 < H := by linarith
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have hlogh_pos : 0 < Real.log h := Real.log_pos (by linarith)
  have hphi_pos : (0 : ℝ) < (Nat.totient a : ℝ) := by exact_mod_cast Nat.totient_pos.mpr ha
  have hZ_nn : 0 ≤ Z := by dsimp [Z]; positivity
  have hB_card : (B.card : ℝ) ≤ (360 * D) * Z := card_classA_le a c h D ha hD hh h2a hlog_ha
  have heq : ∑ n ∈ I, ((((B.filter (hitN a n)).card.choose 4 : ℕ) : ℝ)) =
      ∑ b1 ∈ B, ∑ b2 ∈ B.filter (fun b => b1 < b), ∑ b3 ∈ B.filter (fun b => b2 < b),
        ∑ b4 ∈ B.filter (fun b => b3 < b),
          ((I.filter (fun n => hitN a n b1 ∧ hitN a n b2 ∧ hitN a n b3 ∧ hitN a n b4)).card : ℝ) := by
    have h1 : ∀ n ∈ I, ((((B.filter (hitN a n)).card.choose 4 : ℕ) : ℝ)) =
        ∑ b1 ∈ B, ∑ b2 ∈ B.filter (fun b => b1 < b), ∑ b3 ∈ B.filter (fun b => b2 < b),
          ∑ b4 ∈ B.filter (fun b => b3 < b),
            if hitN a n b1 ∧ hitN a n b2 ∧ hitN a n b3 ∧ hitN a n b4 then (1 : ℝ) else 0 := by
      intro n _
      rw [← sum_lt4_eq_choose (B.filter (hitN a n))]
      push_cast
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun b1 _ => ?_
      by_cases h1 : hitN a n b1
      · rw [if_pos h1]
        have hf1 : (B.filter (hitN a n)).filter (fun b => b1 < b) =
            (B.filter (fun b => b1 < b)).filter (hitN a n) := by ext b; simp only [Finset.mem_filter]; tauto
        rw [hf1, Finset.sum_filter]
        refine Finset.sum_congr rfl fun b2 _ => ?_
        by_cases h2 : hitN a n b2
        · rw [if_pos h2]
          have hf2 : (B.filter (hitN a n)).filter (fun b => b2 < b) =
              (B.filter (fun b => b2 < b)).filter (hitN a n) := by ext b; simp only [Finset.mem_filter]; tauto
          rw [hf2, Finset.sum_filter]
          refine Finset.sum_congr rfl fun b3 _ => ?_
          by_cases h3 : hitN a n b3
          · rw [if_pos h3]
            have hf3 : (B.filter (hitN a n)).filter (fun b => b3 < b) =
                (B.filter (fun b => b3 < b)).filter (hitN a n) := by ext b; simp only [Finset.mem_filter]; tauto
            rw [hf3, Finset.card_filter]
            simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
            refine Finset.sum_congr rfl fun b4 _ => by simp [h1, h2, h3]
          · rw [if_neg h3]
            symm; exact Finset.sum_eq_zero fun b4 _ => by simp [h1, h2, h3]
        · rw [if_neg h2]
          symm; exact Finset.sum_eq_zero fun b3 _ => Finset.sum_eq_zero fun b4 _ => by simp [h1, h2]
      · rw [if_neg h1]
        symm; exact Finset.sum_eq_zero fun b2 _ => Finset.sum_eq_zero fun b3 _ =>
          Finset.sum_eq_zero fun b4 _ => by simp [h1]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b1 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b2 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b3 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b4 _ => ?_
    rw [Finset.card_filter]
    simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [heq]
  have hterm : ∀ b1 ∈ B, ∀ b2 ∈ B.filter (fun b => b1 < b),
      ∀ b3 ∈ B.filter (fun b => b2 < b), ∀ b4 ∈ B.filter (fun b => b3 < b),
      ((I.filter (fun n => hitN a n b1 ∧ hitN a n b2 ∧ hitN a n b3 ∧ hitN a n b4)).card : ℝ) ≤
        512 * C_sieve * (H / ((a : ℝ) * (Real.log X) ^ 4)) *
          (F_t 4 ((b2 - b1).natAbs / a) * F_t 4 ((b3 - b1).natAbs / a) * F_t 4 ((b4 - b1).natAbs / a) *
           F_t 4 ((b3 - b2).natAbs / a) * F_t 4 ((b4 - b2).natAbs / a) * F_t 4 ((b4 - b3).natAbs / a)) := by
    intro b1 hb1 b2 hb2 b3 hb3 b4 hb4
    have hb2B : b2 ∈ B := (Finset.mem_filter.mp hb2).1
    have h12 : b1 < b2 := (Finset.mem_filter.mp hb2).2
    have hb3B : b3 ∈ B := (Finset.mem_filter.mp hb3).1
    have h23 : b2 < b3 := (Finset.mem_filter.mp hb3).2
    have hb4B : b4 ∈ B := (Finset.mem_filter.mp hb4).1
    have h34 : b3 < b4 := (Finset.mem_filter.mp hb4).2
    let bv : Fin 4 → ℤ := fun i => match i with
      | ⟨0, _⟩ => b1 | ⟨1, _⟩ => b2 | ⟨2, _⟩ => b3 | ⟨3, _⟩ => b4
    have hmono : StrictMono bv := by
      intro i j hij
      have hij' : i.1 < j.1 := hij
      fin_cases i <;> fin_cases j <;> dsimp [bv] at hij' ⊢ <;> omega
    have hcnt := count_n_tuple_le 4 a (by omega) (by omega) ha X H h hX hH hh hlog_Ha bv hmono
      (fun i => by fin_cases i <;> dsimp [bv]
                   · exact signedA_abs_le a h b1 (Finset.mem_filter.mp hb1).1
                   · exact signedA_abs_le a h b2 (Finset.mem_filter.mp hb2B).1
                   · exact signedA_abs_le a h b3 (Finset.mem_filter.mp hb3B).1
                   · exact signedA_abs_le a h b4 (Finset.mem_filter.mp hb4B).1)
      (fun i => by fin_cases i <;> dsimp [bv]
                   · simp
                   · exact classA_congr a c h b1 b2 hb1 hb2B
                   · exact classA_congr a c h b1 b3 hb1 hb3B
                   · exact classA_congr a c h b1 b4 hb1 hb4B)
    have hfeq : I.filter (fun n => ∀ i : Fin 4, hitN a n (bv i)) =
        I.filter (fun n => hitN a n b1 ∧ hitN a n b2 ∧ hitN a n b3 ∧ hitN a n b4) := by
      ext n
      simp only [Finset.mem_filter, Fin.forall_fin_succ, Fin.isEmpty_iff, IsEmpty.forall_iff,
        and_true, bv]
      rfl
    have hpe : ((Finset.univ : Finset (Fin 4 × Fin 4)).filter (fun ij => ij.1 < ij.2)) =
        {((0 : Fin 4), (1 : Fin 4)), ((0 : Fin 4), (2 : Fin 4)), ((0 : Fin 4), (3 : Fin 4)),
         ((1 : Fin 4), (2 : Fin 4)), ((1 : Fin 4), (3 : Fin 4)), ((2 : Fin 4), (3 : Fin 4))} := by
      decide
    change ((I.filter (fun n => ∀ i : Fin 4, hitN a n (bv i))).card : ℝ) ≤ _ at hcnt
    rw [hfeq, hpe, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton] at hcnt
    dsimp [bv] at hcnt
    refine hcnt.trans_eq ?_
    ring
  have hsum := Finset.sum_le_sum fun b1 hb1 => Finset.sum_le_sum fun b2 hb2 =>
    Finset.sum_le_sum fun b3 hb3 => Finset.sum_le_sum fun b4 hb4 => hterm b1 hb1 b2 hb2 b3 hb3 b4 hb4
  have hfac : (∑ b1 ∈ B, ∑ b2 ∈ B.filter (fun b => b1 < b), ∑ b3 ∈ B.filter (fun b => b2 < b),
        ∑ b4 ∈ B.filter (fun b => b3 < b),
        512 * C_sieve * (H / ((a : ℝ) * (Real.log X) ^ 4)) *
          (F_t 4 ((b2 - b1).natAbs / a) * F_t 4 ((b3 - b1).natAbs / a) * F_t 4 ((b4 - b1).natAbs / a) *
           F_t 4 ((b3 - b2).natAbs / a) * F_t 4 ((b4 - b2).natAbs / a) * F_t 4 ((b4 - b3).natAbs / a))) =
      (512 * C_sieve * (H / ((a : ℝ) * (Real.log X) ^ 4))) *
        ∑ b1 ∈ B, ∑ b2 ∈ B.filter (fun b => b1 < b), ∑ b3 ∈ B.filter (fun b => b2 < b),
          ∑ b4 ∈ B.filter (fun b => b3 < b),
            F_t 4 ((b2 - b1).natAbs / a) * F_t 4 ((b3 - b1).natAbs / a) * F_t 4 ((b4 - b1).natAbs / a) *
            F_t 4 ((b3 - b2).natAbs / a) * F_t 4 ((b4 - b2).natAbs / a) * F_t 4 ((b4 - b3).natAbs / a) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b1 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b2 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b3 _ => (Finset.mul_sum _ _ _).symm
  rw [hfac] at hsum
  have hF4 := sum_F4_class_le a B (360 * D) K2 Z (by linarith) hK2 hZ_nn hB_card hF4_hyp
  have hmul := mul_le_mul_of_nonneg_left hF4 (show 0 ≤ 512 * C_sieve * (H / ((a : ℝ) * (Real.log X) ^ 4)) by
    have := C_sieve_pos; positivity)
  calc _ ≤ (512 * C_sieve * (H / ((a : ℝ) * (Real.log X) ^ 4))) * ((360 * D) ^ 3 * K2 * Z ^ 4) := hsum.trans hmul
    _ = (512 * C_sieve) * (H / (a : ℝ)) * ((360 * D) ^ 3 * K2 * (Z / Real.log X) ^ 4) := by ring

-- Lemma 80 (j = 4): sum_{n in I} rhoA a h n ^ 4 <= C_4 * H * (M_a + M_a^2 + M_a^3 + M_a^4).
theorem fourth_moment_rhoA_le (a s : ℕ) (ha : 1 ≤ a) (hs : a.primeFactors.card ≤ s)
    (X H h D K2 : ℝ) (hD : 1 < D) (hK2 : 0 ≤ K2)
    (hX : 16 ≤ X) (hh : 3 ≤ h) (h2a : 2 * (a : ℝ) ≤ h)
    (hH : 2 * h + 2 * (a : ℝ) ≤ H)
    (hlog_Ha : Real.log X / 4 ≤ Real.log (H / (a : ℝ)))
    (hlog_ha : Real.log h / (2 * D) ≤ Real.log (h / (a : ℝ)))
    (hF_all : ∀ t σ : ℕ, (t = 2 ∧ σ = 1) ∨ (t = 3 ∧ σ = 3) ∨ (t = 4 ∧ σ = 6) →
      ∀ b0 ∈ signedA a h,
        ∑ b ∈ (signedA a h).filter (fun b => b ≠ b0 ∧ (a : ℤ) ∣ (b - b0)),
          (F_t t ((b - b0).natAbs / a)) ^ σ ≤
        K2 * (h / ((Nat.totient a : ℝ) * Real.log h))) :
    let Ma := h / ((a : ℝ) * Real.log X * Real.log h)
    let K1 := 360 * D
    ∑ n ∈ Finset.Icc (Nat.ceil X) (Nat.floor (X + H)), ((rhoA a h n : ℝ) ^ 4) ≤
      36 * (512 * C_sieve) * H *
        (K1 * Ma +
         (2 : ℝ) ^ s * K1 * K2 * Ma ^ 2 +
         (2 : ℝ) ^ (2 * s) * K1 ^ 2 * K2 * Ma ^ 3 +
         (2 : ℝ) ^ (3 * s) * K1 ^ 3 * K2 * Ma ^ 4) := by
  classical
  intro Ma K1
  let I := Finset.Icc (Nat.ceil X) (Nat.floor (X + H))
  let copA := (Finset.range a).filter (fun c => Nat.Coprime c a)
  have hcard_copA : copA.card = Nat.totient a := by
    dsimp [copA]
    rw [Nat.totient_eq_card_coprime]
    congr 1; ext c; simp only [Finset.mem_filter, Finset.mem_range, Nat.coprime_comm]
  let Z := h / ((Nat.totient a : ℝ) * Real.log h)
  have hphi_pos : (0 : ℝ) < (Nat.totient a : ℝ) := by exact_mod_cast Nat.totient_pos.mpr ha
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have hlogh_pos : 0 < Real.log h := Real.log_pos (by linarith)
  have hK1_nn : 0 ≤ K1 := by dsimp [K1]; linarith
  have hH_pos : 0 < H := by linarith
  have hratio : (a : ℝ) / (Nat.totient a : ℝ) ≤ (2 : ℝ) ^ s :=
    (div_totient_le_two_pow a ha).trans (pow_le_pow_right₀ (by norm_num) hs)
  have hhit_congr : ∀ n b1 b2, hitN a n b1 → hitN a n b2 → (a : ℤ) ∣ (b2 - b1) := by
    rintro n b1 b2 ⟨q1, _, h1⟩ ⟨q2, _, h2⟩
    exact ⟨(q2 : ℤ) - (q1 : ℤ), by linarith⟩
  have hclass_F : ∀ c : ℕ, ∀ t σ : ℕ,
      (t = 2 ∧ σ = 1) ∨ (t = 3 ∧ σ = 3) ∨ (t = 4 ∧ σ = 6) →
      ∀ b0 ∈ classA a h c,
        ∑ b ∈ (classA a h c).filter (fun b => b ≠ b0), (F_t t ((b - b0).natAbs / a)) ^ σ ≤ K2 * Z := by
    intro c t σ hts b0 hb0
    have hsub : (classA a h c).filter (fun b => b ≠ b0) ⊆
        (signedA a h).filter (fun b => b ≠ b0 ∧ (a : ℤ) ∣ (b - b0)) := by
      intro b hb
      rcases Finset.mem_filter.mp hb with ⟨hbc, hne⟩
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hbc).1, hne, classA_congr a c h b0 b hb0 hbc⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg (F_t_pos t _).le σ).trans
      (hF_all t σ hts b0 (Finset.mem_filter.mp hb0).1)
  have hSn_le : ∀ n ∈ I,
      ((rhoA a h n : ℝ) ^ 4) ≤
        36 * (∑ c ∈ copA,
          (((((classA a h c).filter (hitN a n)).card.choose 1 : ℕ) : ℝ) +
           ((((classA a h c).filter (hitN a n)).card.choose 2 : ℕ) : ℝ) +
           ((((classA a h c).filter (hitN a n)).card.choose 3 : ℕ) : ℝ) +
           ((((classA a h c).filter (hitN a n)).card.choose 4 : ℕ) : ℝ))) := by
    intro n _
    let Sn := (signedA a h).filter (hitN a n)
    have hst : (Sn.card : ℝ) ^ 4 ≤
        36 * ((Sn.card.choose 1 : ℝ) + (Sn.card.choose 2 : ℝ) +
              (Sn.card.choose 3 : ℝ) + (Sn.card.choose 4 : ℝ)) := by
      have hN := pow_four_eq_choose Sn.card
      have hR : (Sn.card : ℝ) ^ 4 = (Sn.card.choose 1 : ℝ) + 14 * (Sn.card.choose 2 : ℝ) +
          36 * (Sn.card.choose 3 : ℝ) + 24 * (Sn.card.choose 4 : ℝ) := by exact_mod_cast hN
      have hnn1 : (0 : ℝ) ≤ (Sn.card.choose 1 : ℝ) := Nat.cast_nonneg _
      have hnn2 : (0 : ℝ) ≤ (Sn.card.choose 2 : ℝ) := Nat.cast_nonneg _
      have hnn3 : (0 : ℝ) ≤ (Sn.card.choose 3 : ℝ) := Nat.cast_nonneg _
      have hnn4 : (0 : ℝ) ≤ (Sn.card.choose 4 : ℝ) := Nat.cast_nonneg _
      linarith
    by_cases hempty : Sn = ∅
    · change (Sn.card : ℝ) ^ 4 ≤ _
      rw [hempty, Finset.card_empty, Nat.cast_zero, zero_pow (by norm_num)]
      have hsum_nn : 0 ≤ ∑ c ∈ copA,
          (((((classA a h c).filter (hitN a n)).card.choose 1 : ℕ) : ℝ) +
           ((((classA a h c).filter (hitN a n)).card.choose 2 : ℕ) : ℝ) +
           ((((classA a h c).filter (hitN a n)).card.choose 3 : ℕ) : ℝ) +
           ((((classA a h c).filter (hitN a n)).card.choose 4 : ℕ) : ℝ)) :=
        Finset.sum_nonneg fun _ _ => by positivity
      linarith
    · obtain ⟨b0, hb0⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      obtain ⟨c0, hc0, hb0c⟩ := mem_signedA_copA a ha h b0 (Finset.mem_filter.mp hb0).1
      have hSn_eq : Sn = (classA a h c0).filter (hitN a n) := by
        ext b
        simp only [Sn, classA, Finset.mem_filter]
        constructor
        · rintro ⟨hbA, hbhit⟩
          have hdvd1 := hhit_congr n b0 b (Finset.mem_filter.mp hb0).2 hbhit
          have hdvd0 := (Finset.mem_filter.mp hb0c).2
          have hdvd : (a : ℤ) ∣ (b - (c0 : ℤ)) := by
            obtain ⟨k1, hk1⟩ := hdvd1
            obtain ⟨k0, hk0⟩ := hdvd0
            exact ⟨k1 + k0, by linarith⟩
          exact ⟨⟨hbA, hdvd⟩, hbhit⟩
        · rintro ⟨⟨hbA, _⟩, hbhit⟩
          exact ⟨hbA, hbhit⟩
      have hsingle_le : ((Sn.card.choose 1 : ℝ) + (Sn.card.choose 2 : ℝ) +
            (Sn.card.choose 3 : ℝ) + (Sn.card.choose 4 : ℝ)) ≤
          ∑ c ∈ copA,
            (((((classA a h c).filter (hitN a n)).card.choose 1 : ℕ) : ℝ) +
             ((((classA a h c).filter (hitN a n)).card.choose 2 : ℕ) : ℝ) +
             ((((classA a h c).filter (hitN a n)).card.choose 3 : ℕ) : ℝ) +
             ((((classA a h c).filter (hitN a n)).card.choose 4 : ℕ) : ℝ)) := by
        rw [hSn_eq]
        exact Finset.single_le_sum (f := fun c =>
            (((((classA a h c).filter (hitN a n)).card.choose 1 : ℕ) : ℝ) +
             ((((classA a h c).filter (hitN a n)).card.choose 2 : ℕ) : ℝ) +
             ((((classA a h c).filter (hitN a n)).card.choose 3 : ℕ) : ℝ) +
             ((((classA a h c).filter (hitN a n)).card.choose 4 : ℕ) : ℝ)))
          (fun _ _ => by positivity) hc0
      change (Sn.card : ℝ) ^ 4 ≤ _
      linarith
  have hmain_sum : ∑ n ∈ I, ((rhoA a h n : ℝ) ^ 4) ≤
      36 * (∑ c ∈ copA, (
        (∑ n ∈ I, ((((classA a h c).filter (hitN a n)).card.choose 1 : ℕ) : ℝ)) +
        (∑ n ∈ I, ((((classA a h c).filter (hitN a n)).card.choose 2 : ℕ) : ℝ)) +
        (∑ n ∈ I, ((((classA a h c).filter (hitN a n)).card.choose 3 : ℕ) : ℝ)) +
        (∑ n ∈ I, ((((classA a h c).filter (hitN a n)).card.choose 4 : ℕ) : ℝ)))) := by
    have h1 := Finset.sum_le_sum hSn_le
    rw [← Finset.mul_sum, Finset.sum_comm] at h1
    refine h1.trans_eq ?_
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [Finset.sum_add_distrib]
  have hper_c : ∀ c ∈ copA,
      (∑ n ∈ I, ((((classA a h c).filter (hitN a n)).card.choose 1 : ℕ) : ℝ)) +
      (∑ n ∈ I, ((((classA a h c).filter (hitN a n)).card.choose 2 : ℕ) : ℝ)) +
      (∑ n ∈ I, ((((classA a h c).filter (hitN a n)).card.choose 3 : ℕ) : ℝ)) +
      (∑ n ∈ I, ((((classA a h c).filter (hitN a n)).card.choose 4 : ℕ) : ℝ)) ≤
      (512 * C_sieve) * (H / (a : ℝ)) *
        (K1 * (Z / Real.log X) +
         K1 * K2 * (Z / Real.log X) ^ 2 +
         K1 ^ 2 * K2 * (Z / Real.log X) ^ 3 +
         K1 ^ 3 * K2 * (Z / Real.log X) ^ 4) := by
    intro c _
    have ht1 := choose1_moment_class_le a c ha X H h D hD hX hh h2a hH hlog_Ha hlog_ha
    have ht2 := choose2_moment_class_le a c ha X H h D K2 hD hK2 hX hh h2a hH hlog_Ha hlog_ha
      (hclass_F c 2 1 (Or.inl ⟨rfl, rfl⟩))
    have ht3 := choose3_moment_class_le a c ha X H h D K2 hD hK2 hX hh h2a hH hlog_Ha hlog_ha
      (hclass_F c 3 3 (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    have ht4 := choose4_moment_class_le a c ha X H h D K2 hD hK2 hX hh h2a hH hlog_Ha hlog_ha
      (hclass_F c 4 6 (Or.inr (Or.inr ⟨rfl, rfl⟩)))
    dsimp only [K1]
    linarith
  have hsum_c : ∑ c ∈ copA, (
        (∑ n ∈ I, ((((classA a h c).filter (hitN a n)).card.choose 1 : ℕ) : ℝ)) +
        (∑ n ∈ I, ((((classA a h c).filter (hitN a n)).card.choose 2 : ℕ) : ℝ)) +
        (∑ n ∈ I, ((((classA a h c).filter (hitN a n)).card.choose 3 : ℕ) : ℝ)) +
        (∑ n ∈ I, ((((classA a h c).filter (hitN a n)).card.choose 4 : ℕ) : ℝ))) ≤
      (Nat.totient a : ℝ) * ((512 * C_sieve) * (H / (a : ℝ)) *
        (K1 * (Z / Real.log X) +
         K1 * K2 * (Z / Real.log X) ^ 2 +
         K1 ^ 2 * K2 * (Z / Real.log X) ^ 3 +
         K1 ^ 3 * K2 * (Z / Real.log X) ^ 4)) := by
    calc _ ≤ ∑ _c ∈ copA, ((512 * C_sieve) * (H / (a : ℝ)) *
            (K1 * (Z / Real.log X) +
             K1 * K2 * (Z / Real.log X) ^ 2 +
             K1 ^ 2 * K2 * (Z / Real.log X) ^ 3 +
             K1 ^ 3 * K2 * (Z / Real.log X) ^ 4)) := Finset.sum_le_sum hper_c
      _ = (copA.card : ℝ) * ((512 * C_sieve) * (H / (a : ℝ)) *
            (K1 * (Z / Real.log X) +
             K1 * K2 * (Z / Real.log X) ^ 2 +
             K1 ^ 2 * K2 * (Z / Real.log X) ^ 3 +
             K1 ^ 3 * K2 * (Z / Real.log X) ^ 4)) := by simp
      _ = _ := by rw [hcard_copA]
  have hZ_eq : Z / Real.log X = ((a : ℝ) / (Nat.totient a : ℝ)) * Ma := by
    dsimp [Z, Ma]
    field_simp [ha_pos.ne', hphi_pos.ne', hlogX_pos.ne', hlogh_pos.ne']
  have hMa_nn : 0 ≤ Ma := by dsimp [Ma]; positivity
  have hconv : (Nat.totient a : ℝ) * ((512 * C_sieve) * (H / (a : ℝ)) *
        (K1 * (Z / Real.log X) +
         K1 * K2 * (Z / Real.log X) ^ 2 +
         K1 ^ 2 * K2 * (Z / Real.log X) ^ 3 +
         K1 ^ 3 * K2 * (Z / Real.log X) ^ 4)) ≤
      (512 * C_sieve) * H *
        (K1 * Ma +
         (2 : ℝ) ^ s * K1 * K2 * Ma ^ 2 +
         (2 : ℝ) ^ (2 * s) * K1 ^ 2 * K2 * Ma ^ 3 +
         (2 : ℝ) ^ (3 * s) * K1 ^ 3 * K2 * Ma ^ 4) := by
    rw [hZ_eq]
    have hfactor : (Nat.totient a : ℝ) * ((512 * C_sieve) * (H / (a : ℝ)) *
        (K1 * (((a : ℝ) / (Nat.totient a : ℝ)) * Ma) +
         K1 * K2 * (((a : ℝ) / (Nat.totient a : ℝ)) * Ma) ^ 2 +
         K1 ^ 2 * K2 * (((a : ℝ) / (Nat.totient a : ℝ)) * Ma) ^ 3 +
         K1 ^ 3 * K2 * (((a : ℝ) / (Nat.totient a : ℝ)) * Ma) ^ 4)) =
        (512 * C_sieve) * H *
        (K1 * Ma +
         ((a : ℝ) / (Nat.totient a : ℝ)) * K1 * K2 * Ma ^ 2 +
         ((a : ℝ) / (Nat.totient a : ℝ)) ^ 2 * K1 ^ 2 * K2 * Ma ^ 3 +
         ((a : ℝ) / (Nat.totient a : ℝ)) ^ 3 * K1 ^ 3 * K2 * Ma ^ 4) := by
      field_simp [ha_pos.ne', hphi_pos.ne']
    rw [hfactor]
    apply mul_le_mul_of_nonneg_left _ (by have := C_sieve_pos; positivity)
    have hr1 : (a : ℝ) / (Nat.totient a : ℝ) ≤ (2 : ℝ) ^ s := hratio
    have hr2 : ((a : ℝ) / (Nat.totient a : ℝ)) ^ 2 ≤ (2 : ℝ) ^ (2 * s) := by
      rw [mul_comm, pow_mul]
      exact pow_le_pow_left₀ (by positivity) hratio 2
    have hr3 : ((a : ℝ) / (Nat.totient a : ℝ)) ^ 3 ≤ (2 : ℝ) ^ (3 * s) := by
      rw [mul_comm, pow_mul]
      exact pow_le_pow_left₀ (by positivity) hratio 3
    have h2m : ((a : ℝ) / (Nat.totient a : ℝ)) * K1 * K2 * Ma ^ 2 ≤ (2 : ℝ) ^ s * K1 * K2 * Ma ^ 2 := by
      have := mul_le_mul_of_nonneg_right hr1 (show 0 ≤ K1 * K2 * Ma ^ 2 by positivity)
      linarith
    have h3m : ((a : ℝ) / (Nat.totient a : ℝ)) ^ 2 * K1 ^ 2 * K2 * Ma ^ 3 ≤
        (2 : ℝ) ^ (2 * s) * K1 ^ 2 * K2 * Ma ^ 3 := by
      have := mul_le_mul_of_nonneg_right hr2 (show 0 ≤ K1 ^ 2 * K2 * Ma ^ 3 by positivity)
      linarith
    have h4m : ((a : ℝ) / (Nat.totient a : ℝ)) ^ 3 * K1 ^ 3 * K2 * Ma ^ 4 ≤
        (2 : ℝ) ^ (3 * s) * K1 ^ 3 * K2 * Ma ^ 4 := by
      have := mul_le_mul_of_nonneg_right hr3 (show 0 ≤ K1 ^ 3 * K2 * Ma ^ 4 by positivity)
      linarith
    linarith
  linarith [hmain_sum, hsum_c, hconv]

end

end KcMultSmallPrime
