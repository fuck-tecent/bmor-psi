import Conjectures.Goldbach.Ogp14SecondUnion14.Joint

open Finset Filter FiniteLevel
open scoped Classical
noncomputable section

namespace Conjectures.Goldbach.Ogp14SecondUnion14_aux

def sparse (test : ℕ → ℕ → Prop) :=
  ∃ cost : ℝ, 0 ≤ cost ∧ ∀ scale : ℕ, 0 < scale →
    (((primesTo (scale^100)).filter (test scale)).card : ℝ) ≤ cost * (scale : ℝ)^99

lemma sparse_of_bound (test : ℕ → ℕ → Prop) (extra : ℕ → Finset ℕ)
    (h : ∀ scale : ℕ, 0 < scale → ∀ prime ∈ primesTo (scale^100),
      test scale prime → prime ∈ extra scale)
    (cost : ℝ) (hc : 0 ≤ cost) (bound : ∀ scale : ℕ, 0 < scale →
      ((extra scale).card : ℝ) ≤ cost * (scale : ℝ)^99) : sparse test := by
  refine ⟨cost,hc,fun scale hs => le_trans ?_ (bound scale hs)⟩
  exact Nat.cast_le.mpr (card_le_card fun prime hp => (mem_filter.mp hp).elim (h scale hs prime))

lemma sparse.or {first second : ℕ → ℕ → Prop} (hf : sparse first) (hs : sparse second) :
    sparse (fun scale prime => first scale prime ∨ second scale prime) := by
  obtain ⟨cost,hc,bound⟩ := hf
  obtain ⟨cost',hc',bound'⟩ := hs
  refine ⟨cost+cost',by positivity,fun scale hn => ?_⟩
  rw [add_mul]
  have sub (either : ℕ → Prop) (split : ∀ prime, either prime → first scale prime ∨ second scale prime) :
      (primesTo (scale^100)).filter either ⊆
      (primesTo (scale^100)).filter (first scale) ∪ (primesTo (scale^100)).filter (second scale) := by
    intro prime mem
    obtain ⟨inSet, pass⟩ := mem_filter.mp mem
    rcases split prime pass with left | right
    · exact mem_union_left _ (mem_filter.mpr ⟨inSet,left⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨inSet,right⟩)
  refine le_trans (Nat.cast_le.mpr ((card_le_card (sub _ (fun _ h => h))).trans (card_union_le _ _))) ?_
  rw [Nat.cast_add]
  exact add_le_add (bound scale hn) (bound' scale hn)

lemma sparse_finite {ind : Type} (indices : Finset ind) (test : ind → ℕ → ℕ → Prop)
    (h : ∀ idx ∈ indices, sparse (test idx)) :
    sparse (fun scale prime => ∃ idx ∈ indices, test idx scale prime) := by
  induction indices using Finset.induction_on with
  | empty => exact ⟨0,le_rfl, by simp⟩
  | @insert idx rest hn ih =>
    have eq : (fun scale prime => ∃ pos ∈ insert idx rest, test pos scale prime) =
        (fun scale prime => test idx scale prime ∨ ∃ pos ∈ rest, test pos scale prime) := by
      funext scale prime
      simp
    rw [eq]
    exact (h _ (mem_insert_self _ _)).or (ih fun pos mem => h pos (mem_insert_of_mem mem))

def scaleAt (bound : ℕ) := ⌈(bound : ℝ) ^ ((100 : ℝ)⁻¹)⌉₊

theorem scale_spec {bound : ℕ} (hb : 1 ≤ bound) : 1 ≤ scaleAt bound ∧
    bound ≤ scaleAt bound ^ 100 ∧ (scaleAt bound : ℝ) ≤ 2 * (bound : ℝ)^((100 : ℝ)⁻¹) := by
  have h : (1 : ℝ) ≤ bound := by exact_mod_cast hb
  have one := Real.one_le_rpow h (by positivity : 0 ≤ (100 : ℝ)⁻¹)
  have hi := Nat.le_ceil ((bound : ℝ)^((100 : ℝ)⁻¹))
  have up := Nat.ceil_lt_add_one (zero_le_one.trans one)
  unfold scaleAt
  refine ⟨by exact_mod_cast one.trans hi, ?_, by linarith⟩
  have main := pow_le_pow_left₀ (zero_le_one.trans one) hi 100
  have root : ((bound : ℝ)^((100 : ℝ)⁻¹))^100 = bound := by
    simpa using Real.rpow_inv_natCast_pow (x := (bound : ℝ)) (n := 100) (by positivity) (by decide)
  rw [root] at main
  exact_mod_cast main

lemma primes_count (bound : ℕ) : (primesTo bound).card = bound.primeCounting := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  congr 1
  ext prime
  simp only [primesTo, mem_filter, mem_Icc, Nat.mem_primesLE]
  exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨h.2.two_le,h.1⟩,h.2⟩⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 600000 in
lemma negligible_cost {cost eps : ℝ} (hc : 0 ≤ cost) (he : 0 < eps) :
    ∀ᶠ bound : ℕ in atTop, cost * (scaleAt bound : ℝ)^99 ≤ eps * (primesTo bound).card := by
  let constant := (cost + 1) * 2^99
  have pos : 0 < constant := by unfold constant; positivity
  have logpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have negligible := (isLittleO_log_rpow_atTop (r := (100 : ℝ)⁻¹) (by positivity)).def
    (div_pos (mul_pos he logpos) pos)
  filter_upwards [eventually_ge_atTop 4,tendsto_natCast_atTop_atTop.eventually negligible]
    with bound hb hlog
  let root := (bound : ℝ)^((100 : ℝ)⁻¹)
  have hr : 0 ≤ root := by unfold root; positivity
  have hl : 0 < Real.log bound := Real.log_pos (by exact_mod_cast (show 1 < bound by omega))
  change ‖Real.log (bound : ℝ)‖ ≤ eps * Real.log 2 / constant * ‖root‖ at hlog
  rw [Real.norm_eq_abs,abs_of_pos hl, Real.norm_eq_abs,abs_of_nonneg hr, div_mul_eq_mul_div,
    le_div_iff₀ pos] at hlog
  have eq : root ^ 100 = (bound : ℝ) := by
    simpa [root] using Real.rpow_inv_natCast_pow (x := (bound : ℝ)) (n := 100) (by positivity) (by decide)
  rw [primes_count]
  calc
    _ ≤ (cost+1) * (2 * root)^99 := mul_le_mul (by linarith)
        (pow_le_pow_left₀ (by positivity) (scale_spec (by omega : 1 ≤ bound)).2.2 _) (by positivity) (by positivity)
    _ = constant * root^99 := by rw [mul_pow]; unfold constant; ring
    _ ≤ eps * ((bound : ℝ) * Real.log 2 / Real.log bound) := by
      rw [← mul_div_assoc, le_div_iff₀ hl]
      calc
        _ = Real.log bound * constant * root^99 := by ring
        _ ≤ eps * Real.log 2 * root * root^99 := mul_le_mul_of_nonneg_right hlog (by positivity)
        _ = eps * (root^100 * Real.log 2) := by ring
        _ = _ := by rw [eq]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Chebyshev.pi_ge_of_four_le hb) he.le

lemma sparse.negligible {test : ℕ → ℕ → Prop} (hs : sparse test) {eps : ℝ} (he : 0 < eps) :
    ∀ᶠ bound : ℕ in atTop,
      (((primesTo bound).filter (test (scaleAt bound))).card : ℝ) ≤ eps * (primesTo bound).card := by
  obtain ⟨cost,hc,budget⟩ := hs
  filter_upwards [eventually_ge_atTop 1, negligible_cost hc he] with bound hb main
  obtain ⟨pos, le, _⟩ := scale_spec hb
  refine le_trans ?_ ((budget _ pos).trans main)
  apply Nat.cast_le.mpr
  apply card_le_card
  exact filter_subset_filter _ (filter_subset_filter _ (Icc_subset_Icc le_rfl le))

def lowerBound (test : ℕ → ℕ → Prop) : Prop :=
  ∃ density : ℝ, 0 < density ∧ ∀ᶠ bound : ℕ in atTop,
    density * (primesTo bound).card ≤ (((primesTo bound).filter (test (scaleAt bound))).card : ℝ)

theorem transfer {test extra : ℕ → ℕ → Prop} {goal : ℕ → Prop}
    (main : lowerBound test) (small : sparse extra)
    (step : ∀ scale prime, test scale prime → ¬ extra scale prime → goal prime) :
    ∃ density : ℝ, 0 < density ∧ ∃ start : ℕ, ∀ bound : ℕ, start ≤ bound →
      density * (primesTo bound).card ≤ (((primesTo bound).filter goal).card : ℝ) := by
  obtain ⟨density, hd, large⟩ := main
  have half : 0 < density / 2 := by positivity
  refine ⟨density / 2, half, eventually_atTop.1 ?_⟩
  filter_upwards [large, small.negligible half] with bound hb hs
  have sub : (primesTo bound).filter (test (scaleAt bound)) ⊆
      (primesTo bound).filter goal ∪ (primesTo bound).filter (extra (scaleAt bound)) := by
    intro prime hp
    obtain ⟨mem,good⟩ := mem_filter.mp hp
    by_cases bad : extra (scaleAt bound) prime
    · exact mem_union_right _ (mem_filter.mpr ⟨mem,bad⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem,step _ _ good bad⟩)
  have le := hb.trans (Nat.cast_le.mpr ((card_le_card sub).trans (card_union_le _ _)))
  rw [Nat.cast_add] at le
  linarith

end Conjectures.Goldbach.Ogp14SecondUnion14_aux
