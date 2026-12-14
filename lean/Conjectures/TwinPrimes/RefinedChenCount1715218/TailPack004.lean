import Mathlib

open Finset Filter Real
open scoped Classical

namespace Chen1715.Tail

noncomputable def twinConstant : ℝ :=
  ∏' ℓ : Nat.Primes, if 2 < ℓ.1 then 1 - 1 / ((ℓ.1 : ℝ) - 1)^2 else 1

noncomputable def scale (X : ℕ) : ℝ :=
  2 * twinConstant * (X : ℝ) / (Real.log (X : ℝ))^2

def badProduct (n : ℕ) : Prop :=
  (n - 2).Prime ∧
    ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r ≤ q ∧ n = r * q ∧ q^357609 < r^500000

noncomputable def bad (X : ℕ) : Finset ℕ :=
  (range (X + 1)).filter fun p =>
    p.Prime ∧ ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r ≤ q ∧
      p + 2 = r * q ∧ q^357609 < r^500000

noncomputable def badPrefix (X : ℕ) : Finset ℕ :=
  (range (X + 1)).filter badProduct

noncomputable def badWindow (X : ℕ) : Finset ℕ :=
  (Ioc (X / 2) X).filter badProduct

noncomputable def windowPairs (a b : ℝ) (X : ℕ) : Finset (ℕ × ℕ) :=
  ((range (X + 1)).product (range (X + 1))).filter fun v =>
    v.1.Prime ∧ v.2.Prime ∧ v.1 ≤ v.2 ∧ (v.1 * v.2 - 2).Prime ∧
      X < 2 * (v.1 * v.2) ∧ v.1 * v.2 ≤ X ∧
      a * Real.log X ≤ Real.log v.1 ∧ Real.log v.1 ≤ b * Real.log X

theorem bad_card_le_prefix (X : ℕ) : (bad X).card ≤ (badPrefix (X + 2)).card := by
  refine card_le_card_of_injOn (fun p => p + 2) ?_ ?_
  · intro p hp
    obtain ⟨hpX, hprime, r, q, hr, hq, hrq, heq, hpow⟩ := mem_filter.mp hp
    have hpX := mem_range.mp hpX
    exact mem_filter.mpr ⟨mem_range.mpr (show p + 2 < X + 2 + 1 by omega),
      by simpa only [badProduct, Nat.add_sub_cancel] using
        (show p.Prime ∧ ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r ≤ q ∧
          p + 2 = r * q ∧ q^357609 < r^500000 from
          ⟨hprime, r, q, hr, hq, hrq, heq, hpow⟩)⟩
  · intro p _ q _ h
    change p + 2 = q + 2 at h
    omega

theorem prefix_card_eq (X : ℕ) :
    (badPrefix X).card = (badPrefix (X / 2)).card + (badWindow X).card := by
  have hu : badPrefix X = badPrefix (X / 2) ∪ badWindow X := by
    ext n
    simp only [badPrefix, badWindow, mem_union, mem_filter, mem_range, mem_Ioc]
    constructor
    · rintro ⟨hn, hb⟩
      by_cases h : n ≤ X / 2
      · exact Or.inl ⟨by omega, hb⟩
      · exact Or.inr ⟨⟨by omega, by omega⟩, hb⟩
    · rintro (⟨hn, hb⟩ | ⟨⟨_, hn⟩, hb⟩)
      · exact ⟨by omega, hb⟩
      · exact ⟨by omega, hb⟩
  rw [hu, card_union_of_disjoint]
  exact disjoint_left.mpr fun n hn ha => by
    have hn := mem_range.mp (mem_filter.mp hn).1
    have ha := (mem_Ioc.mp (mem_filter.mp ha).1).1
    omega

private theorem short_log_of_pow {u v r q : ℕ} (hr : r.Prime) (hq : q.Prime)
    (hbad : q^u < r^v) (hdegree : 0 < u + v) :
    (u : ℝ) / (u + v) * Real.log ((r * q : ℕ) : ℝ) < Real.log r := by
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr.pos
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq.pos
  have hdegree' : 0 < (u : ℝ) + v := by exact_mod_cast hdegree
  have hpow' : (q : ℝ)^u < (r : ℝ)^v := by exact_mod_cast hbad
  have hpow := Real.log_lt_log (pow_pos hq' u) hpow'
  rw [Real.log_pow, Real.log_pow] at hpow
  rw [Nat.cast_mul, Real.log_mul hr'.ne' hq'.ne', div_mul_eq_mul_div, div_lt_iff₀ hdegree']
  nlinarith only [hpow]

private theorem bad_short_log {r q : ℕ} (hr : r.Prime) (hq : q.Prime)
    (hbad : q^357609 < r^500000) :
    (357609 / 857609 : ℝ) * Real.log ((r * q : ℕ) : ℝ) < Real.log r := by
  have h := short_log_of_pow (u := 357609) (v := 500000) hr hq hbad (by decide)
  norm_num at h ⊢
  exact h

theorem badWindow_card_le_pairs {a : ℝ} (ha : a < 357609 / 857609) :
    ∀ᶠ X : ℕ in atTop, (badWindow X).card ≤ (windowPairs a (1/2) X).card := by
  let c : ℝ := 357609 / 857609
  have hgap : 0 < c - a := by dsimp [c]; linarith
  have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 1, hlog.eventually_ge_atTop (c * Real.log 2 / (c - a))] with X hX hXlog
  have hXpos : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hdeliver : badWindow X ⊆ (windowPairs a (1/2) X).image (fun v => v.1 * v.2) := by
    intro n hn
    obtain ⟨hn, hp, r, q, hr, hq, hrq, rfl, hbad⟩ := mem_filter.mp hn
    obtain ⟨hnlo, hnhi⟩ := mem_Ioc.mp hn
    have hlown : X < 2 * (r * q) := by omega
    refine mem_image.mpr ⟨(r, q), mem_filter.mpr ⟨?_, hr, hq, hrq, hp, hlown, hnhi, ?_, ?_⟩, rfl⟩
    · have hrn : r ≤ r * q := Nat.le_mul_of_pos_right r hq.pos
      have hqn : q ≤ r * q := Nat.le_mul_of_pos_left q hr.pos
      exact mem_product.mpr
        ⟨mem_range.mpr (Nat.lt_succ_of_le (hrn.trans hnhi)),
         mem_range.mpr (Nat.lt_succ_of_le (hqn.trans hnhi))⟩
    · have hlt : (X : ℝ) / 2 < ((r*q : ℕ) : ℝ) := by
        have h : (X : ℝ) < 2 * ((r*q : ℕ) : ℝ) := by exact_mod_cast hlown
        linarith
      have hlo := Real.log_le_log (half_pos hXpos) hlt.le
      rw [Real.log_div hXpos.ne' (by norm_num)] at hlo
      have hshort := bad_short_log hr hq hbad
      have hclog : c * Real.log 2 ≤ Real.log X * (c - a) := (div_le_iff₀ hgap).mp hXlog
      have hh := mul_le_mul_of_nonneg_left hlo (show 0 ≤ c by norm_num [c])
      change c * Real.log ((r*q : ℕ) : ℝ) < Real.log r at hshort
      dsimp [c] at hclog hh hshort
      nlinarith only [hclog, hh, hshort]
    · have hrq' := Nat.mul_le_mul_left r hrq
      rw [← sq] at hrq'
      have hu := hrq'.trans hnhi
      have hu' : (r : ℝ)^2 ≤ (X : ℝ) := by exact_mod_cast hu
      have h := Real.log_le_log (pow_pos (Nat.cast_pos.mpr hr.pos) 2) hu'
      rw [Real.log_pow] at h
      push_cast at h
      linarith only [h]
  exact (card_le_card hdeliver).trans card_image_le

end Chen1715.Tail
