import Conjectures.TwinPrimes.RefinedChenCount1715218.WeightPack023
import Conjectures.TwinPrimes.RefinedChenCount1715218.BasePack026

open Finset Filter Real Dyadic2k.RI
open Chen1715.Base
open scoped Classical Topology

namespace Chen1715.Weight

 
structure Geometry (X : ℕ) (u : ℝ) : Prop where
  initial : ∀ {n : ℕ} {x : Fin n → ℕ} {t : ℝ},
    333/1000 ≤ t → t ≤ 1/2 → (∀ i, x i ∈ large X u) →
    tupleRosserCut (lowerLevel X) false x →
    ∃ L R S : Finset (Fin n), L ∪ (R ∪ S) = univ ∧
      Disjoint L (R ∪ S) ∧ Disjoint R S ∧
      Shape t ((∑ i ∈ L, dyad X (x i))+1/10^7)
        (∑ i ∈ R, dyad X (x i)) (∑ i ∈ S, dyad X (x i))
  marked : ∀ {n j : ℕ} {x : Fin n → ℕ} {t : ℝ},
    333/1000 ≤ t → t ≤ 1/2 → (markBin X j).Nonempty → (∀ i, x i ∈ large X u) →
    tupleRosserCut (markLevel X j) true x → survives X j (tuplePrimes x) →
    ∃ L R S : Finset (Fin n), L ∪ (R ∪ S) = univ ∧
      Disjoint L (R ∪ S) ∧ Disjoint R S ∧
      Shape t (tag X j+(∑ i ∈ L, dyad X (x i))+1/10^7)
        (∑ i ∈ R, dyad X (x i)) (∑ i ∈ S, dyad X (x i))

theorem markBin_prime {X j p : ℕ} (h : p ∈ markBin X j) : p.Prime ∧ Odd p := by
  have h' := TwinSwitch.Sieve.Cost.large_spec (mem_filter.mp h).1
  exact ⟨h'.1,h'.1.odd_of_ne_two h'.2.1.ne'⟩

theorem markBin_end {X j p : ℕ} (h : p ∈ markBin X j) : p ≤ binEnd j := by
  rw [binEnd, ← (mem_filter.mp h).2]
  exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) p).le

structure Levels (X : ℕ) : Prop where
  initial : 2 ≤ lowerLevel X ∧ lowerLevel X ≤ X
  marked : ∀ j, (markBin X j).Nonempty → 2 ≤ markLevel X j ∧ markLevel X j ≤ X

theorem eventually_levels : ∀ᶠ X : ℕ in atTop, Levels X := by
  have hr := Chen1715.Profile.rounding_limit.eventually_lt_const
    (show (0:ℝ) < 1/1000 by norm_num)
  have hp := ((tendsto_rpow_atTop (show 0 < (1/5:ℝ) by norm_num)).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop (2:ℝ)
  filter_upwards [eventually_ge_atTop 2,hr,hp] with X hX hr hp
  have hx : 1 < (X:ℝ) := by exact_mod_cast (show 1 < X by omega)
  have hlevel (d : ℝ) (h₁ : 1/5 ≤ d) (h₂ : d ≤ 1) :
      2 ≤ cutoff X d ∧ cutoff X d ≤ X := by
    constructor
    · exact Nat.le_floor (hp.trans (Real.rpow_le_rpow_of_exponent_le hx.le h₁))
    · have hd : (cutoff X d:ℝ) ≤ (X:ℝ) := (Nat.floor_le (by positivity)).trans
        ((Real.rpow_le_rpow_of_exponent_le hx.le h₂).trans_eq (Real.rpow_one _))
      exact_mod_cast hd
  refine ⟨hlevel dLower (by norm_num [dLower]) (by norm_num [dLower]),?_⟩
  intro j hj
  obtain ⟨p,hp⟩ := hj
  have hp' : p ∈ marks X := (mem_filter.mp hp).1
  have hd : tag X j = dyad X p := by rw [dyad,(mem_filter.mp hp).2]
  have htag := (dyad_size_all hx p).2
  rw [← hd] at htag
  change Chen1715.Profile.rounding X < 1/1000 at hr
  have hb := (Chen1715.Profile.marks_size hX hp').2
  have hg := label_nonneg hx j
  exact hlevel (dMark-tag X j) (by norm_num [dMark,b] at hb ⊢; linarith)
    (by norm_num [dMark]; linarith)

theorem prime_ranges {X H : ℕ} {u : ℝ} (hX : 4 ≤ X) (hHX : H ≤ 4*X) (hu : 0 < u) :
    ∀ p ∈ large X u, p.Prime ∧ p ≤ X ∧ (X:ℝ)^u ≤ p ∧
      (H:ℝ)^(u/2) ≤ p := by
  intro p hp
  have hx : 1 < (X:ℝ) := by exact_mod_cast (show 1 < X by omega)
  have hx4 : (4:ℝ) ≤ X := by exact_mod_cast hX
  obtain ⟨hpr,_,hpz⟩ := TwinSwitch.Sieve.Cost.large_spec hp
  have hpX : (p:ℝ) ≤ (X:ℝ) := hpz.le.trans
    ((Real.rpow_le_rpow_of_exponent_le hx.le (by norm_num [z] : z ≤ 1)).trans_eq (Real.rpow_one _))
  have hp₀ := (mem_filter.mp hp).2
  have hH : (H:ℝ) ≤ (X:ℝ)^2 := by
    have h₄ : (H:ℝ) ≤ 4*(X:ℝ) := by exact_mod_cast hHX
    exact h₄.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hx4) (Nat.cast_nonneg (α:=ℝ) X)])
  refine ⟨hpr,by exact_mod_cast hpX,hp₀,?_⟩
  have hpow := Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ H)
    hH (by positivity : 0 ≤ u/2)
  rw [← Real.rpow_natCast (X:ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg _)] at hpow
  have he : (2:ℕ) * (u/2) = u := by push_cast; ring
  rw [he] at hpow
  exact hpow.trans hp₀

end Chen1715.Weight
