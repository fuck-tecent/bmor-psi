import Conjectures.Goldbach.KcOmegaNestedSieveBound.BoxGeometry
import Conjectures.Goldbach.KcOmegaNestedSieveBound.SwitchingTuples
import Conjectures.Goldbach.KcOmegaNestedSieveBound.SwitchedError

namespace KcNestedSieve

open Filter Finset
open scoped BigOperators Classical Topology

noncomputable section

abbrev switchN (X : ℕ) : ℕ := 20 * X
abbrev switchL (X j : ℕ) : ℕ := pan_L (switchN X) (1 / 20) (1 / 7) j + 1
abbrev switchU (X j : ℕ) : ℕ := pan_U (switchN X) (1 / 20) (1 / 7) j
abbrev switchM (X j : ℕ) : ℕ := pan_M (switchN X) (1 / 20) (1 / 7) j
abbrev switchAlphaBox (X j : ℕ) : ℕ → ℝ := switchAlpha X (switchL X j) (switchM X j)
abbrev switchWidth (X : ℕ) : ℝ := Real.log (switchN X : ℝ) ^ (-(20 : ℝ))

def switchBoxes (X : ℕ) : Finset ℕ :=
  (range (pan_J (switchN X) (1 / 20) (1 / 7))).filter fun j =>
    ∃ p ∈ band (X : ℝ), switchL X j ≤ p ∧ p ≤ switchU X j

def switchPairs (X j : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 (switchM X j)) ×ˢ (Icc (switchL X j) (switchU X j))).filter
    fun a => SwitchCoefficient X (switchL X j) a.1 ∧ a.2.Prime

lemma mem_switchPairs {X j e p : ℕ} :
    (e, p) ∈ switchPairs X j ↔ e ∈ Icc 1 (switchM X j) ∧
      switchL X j ≤ p ∧ p ≤ switchU X j ∧
      SwitchCoefficient X (switchL X j) e ∧ p.Prime := by
  simp only [switchPairs, mem_filter, mem_product, mem_Icc, Prod.fst, Prod.snd]
  tauto

lemma switch_rectangle_sum (X j : ℕ) (F : ℕ → ℝ) :
    (∑ n ∈ Icc 1 (switchM X j * switchU X j),
      rectangleSequence (switchAlphaBox X j) (switchM X j) (switchL X j) (switchU X j) n * F n) =
      ∑ a ∈ switchPairs X j, F (a.1 * a.2) := by
  rw [rectangle_sum]
  unfold switchPairs
  rw [sum_filter, sum_product]
  refine sum_congr rfl fun e he => ?_
  let U := switchU X j
  let L := switchL X j
  have hL : 1 ≤ L := by dsimp [L, switchL]; omega
  symm
  calc
    (∑ p ∈ Icc L U, if SwitchCoefficient X L e ∧ p.Prime then F (e * p) else 0) =
        ∑ p ∈ (Icc 1 U).filter (fun p => L ≤ p),
          if SwitchCoefficient X L e ∧ p.Prime then F (e * p) else 0 := by
      congr 1
      ext p
      simp only [mem_Icc, mem_filter]
      omega
    _ = _ := by
      rw [sum_filter]
      refine sum_congr rfl fun p hp => ?_
      have hpU : p ≤ U := (mem_Icc.mp hp).2
      change (if L ≤ p then if SwitchCoefficient X L e ∧ p.Prime then F (e * p) else 0 else 0) =
        switchAlpha X L (switchM X j) e * Taske724d7d203de1af512de02c5_primeInd L U p * F (e * p)
      unfold switchAlpha Taske724d7d203de1af512de02c5_primeInd
      by_cases hf : SwitchCoefficient X L e <;> by_cases hl : L ≤ p <;> by_cases hp' : p.Prime <;>
        simp [he, hf, hl, hp', hpU]

def switchScore (X : ℕ) (P : ℕ → Prop) : ℝ :=
  ∑ n ∈ Icc 1 X, if rough (zLower (X : ℝ)) n ∧ P n then
    ((bandFactors X n).card - 2 : ℕ) else 0

def switchSource (X : ℕ) (P : ℕ → Prop) : Finset (ℕ × ℕ) :=
  ((Icc 1 X) ×ˢ band (X : ℝ)).filter fun a =>
    P a.1 ∧ ∃ p₁ p₂ k, SwitchTriple X a.1 p₁ p₂ a.2 k

lemma switchScore_le_source (X : ℕ) (P : ℕ → Prop) :
    switchScore X P ≤ ((switchSource X P).card : ℝ) := by
  unfold switchScore switchSource
  have hc (A : Finset (ℕ × ℕ)) : (A.card : ℝ) = ∑ _a ∈ A, (1 : ℝ) := by
    simp only [sum_const, nsmul_eq_mul, mul_one]
  rw [hc, sum_filter, sum_product]
  refine sum_le_sum fun n hn => ?_
  by_cases h : rough (zLower (X : ℝ)) n ∧ P n
  · rw [if_pos h]
    by_cases hcard : 2 ≤ (bandFactors X n).card
    · obtain ⟨p₁, hp₁, p₂, hp₂, hp₁₂, hmin⟩ := bandFactors_min_pair hcard
      have hs : ((bandFactors X n).erase p₁).erase p₂ ⊆ (band (X : ℝ)).filter (fun p =>
          P n ∧ ∃ q₁ q₂ k, SwitchTriple X n q₁ q₂ p k) := by
        intro p hp
        have hlt : p₂ < p := lt_of_le_of_ne (hmin p (mem_of_mem_erase hp)) (mem_erase.mp hp).1.symm
        obtain ⟨k, hk⟩ := switchTriple_cofactor (mem_Icc.mp hn).1 h.1 hp₁ hp₂ hp hp₁₂ hlt hmin
        exact mem_filter.mpr ⟨(mem_inter.mp (mem_of_mem_erase (mem_of_mem_erase hp))).2,
          h.2, p₁, p₂, k, hk⟩
      have hc := card_le_card hs
      rw [card_erase_of_mem hp₂, card_erase_of_mem hp₁, Nat.sub_sub] at hc
      rw [← sum_filter]
      simp only [sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast hc
    · have hz : (bandFactors X n).card - 2 = 0 := by omega
      rw [hz, Nat.cast_zero]
      exact sum_nonneg fun _ _ => by split_ifs <;> norm_num
  · rw [if_neg h]
    exact sum_nonneg fun _ _ => by split_ifs <;> norm_num

def switchOpen (X : ℕ) (a : ℕ × ℕ) : Prop :=
  ∃ j ∈ switchBoxes X, ∃ p₁ p₂ k, SwitchTriple X a.1 p₁ p₂ a.2 k ∧
    p₂ < switchL X j ∧ switchL X j ≤ a.2 ∧ a.2 ≤ switchU X j

def switchClose (X : ℕ) (a : ℕ × ℕ) : Prop :=
  ∃ p₁ p₂ k, SwitchTriple X a.1 p₁ p₂ a.2 k ∧ (a.2 : ℝ) ≤ p₂ * (1 + switchWidth X)

lemma switch_pair_mem {X j n p₁ p₂ p₃ k : ℕ}
    (hn : n ≤ X) (h : SwitchTriple X n p₁ p₂ p₃ k)
    (hp₂ : p₂ < switchL X j) (hl : switchL X j ≤ p₃) (hu : p₃ ≤ switchU X j) :
    (p₁ * p₂ * k, p₃) ∈ switchPairs X j := by
  let e := p₁ * p₂ * k
  have hp₁p := (mem_band_prime h.first).1
  have hp₂p := (mem_band_prime h.second).1
  have he : 0 < e := Nat.mul_pos (Nat.mul_pos hp₁p.pos hp₂p.pos) h.cofactor_pos
  have heq : e * p₃ = n := by rw [← h.product_eq]; dsimp only [e]; ac_rfl
  have hlp : (0 : ℝ) < switchL X j := by
    exact_mod_cast (Nat.zero_lt_succ (pan_L (switchN X) (1 / 20) (1 / 7) j))
  have hprod : (e : ℝ) * (switchL X j : ℝ) ≤ (X : ℝ) := by
    exact_mod_cast ((Nat.mul_le_mul_left e hl).trans (heq ▸ hn))
  have hM : e ≤ switchM X j := by
    unfold switchM pan_M
    push_cast at hlp hprod
    apply Nat.le_floor
    rw [mul_comm (1 / 20 : ℝ)]
    have hscale : ((switchN X : ℕ) : ℝ) * (1 / 20 : ℝ) = X := by
      push_cast
      ring
    rw [hscale]
    exact (le_div_iff₀ hlp).mpr hprod
  exact mem_switchPairs.mpr ⟨mem_Icc.mpr ⟨he, hM⟩, hl, hu,
    ⟨p₁, p₂, k, h.first, h.second, h.first_lt, hp₂, h.cofactor_pos, h.cofactor_rough, rfl⟩,
    (mem_band_prime h.third).1⟩

lemma switchOpen_count (X : ℕ) (P : ℕ → Prop) :
    (( (switchSource X P).filter (switchOpen X)).card : ℝ) ≤
      ∑ j ∈ switchBoxes X, ∑ a ∈ switchPairs X j, if P (a.1 * a.2) then (1 : ℝ) else 0 := by
  let S := (switchSource X P).filter (switchOpen X)
  let A (j : ℕ) := (switchPairs X j).filter fun a => P (a.1 * a.2)
  let T := (switchBoxes X).sigma A
  have lift (a : ℕ × ℕ) (ha : a ∈ S) :
      ∃ t : Σ _ : ℕ, ℕ × ℕ, t ∈ T ∧ t.2.1 * t.2.2 = a.1 ∧ t.2.2 = a.2 := by
    obtain ⟨hs, j, hj, p₁, p₂, k, ht, h₂, hl, hu⟩ := mem_filter.mp ha
    obtain ⟨hm, hp, _⟩ := mem_filter.mp hs
    have hn := (mem_Icc.mp (mem_product.mp hm).1).2
    have heq : (p₁ * p₂ * k) * a.2 = a.1 := by rw [← ht.product_eq]; ac_rfl
    exact ⟨⟨j, p₁ * p₂ * k, a.2⟩,
      mem_sigma.mpr ⟨hj, mem_filter.mpr ⟨switch_pair_mem hn ht h₂ hl hu, heq.symm ▸ hp⟩⟩,
      heq, rfl⟩
  let f (a : ℕ × ℕ) := if ha : a ∈ S then Classical.choose (lift a ha) else ⟨0, 0, 0⟩
  have hf (a : ℕ × ℕ) (ha : a ∈ S) : f a ∈ T ∧ (f a).2.1 * (f a).2.2 = a.1 ∧ (f a).2.2 = a.2 := by
    simpa only [f, dif_pos ha] using Classical.choose_spec (lift a ha)
  have hcard : S.card ≤ T.card := card_le_card_of_injOn f (fun a ha => (hf a ha).1) (by
    intro a ha b hb hab
    have ea := (hf a ha).2
    have eb := (hf b hb).2
    rw [hab] at ea
    exact Prod.ext (ea.1.symm.trans eb.1) (ea.2.symm.trans eb.2))
  calc
    (S.card : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast hcard
    _ = _ := by
      unfold T
      rw [card_sigma, Nat.cast_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [← sum_filter]
      simp only [A, sum_const, nsmul_eq_mul, mul_one]

theorem switchScore_le_boxes (X : ℕ) (P : ℕ → Prop)
    (hcover : ∀ p ∈ band (X : ℝ), ∃ j ∈ switchBoxes X, switchL X j ≤ p ∧ p ≤ switchU X j)
    (hwidth : ∀ j ∈ switchBoxes X, (switchU X j : ℝ) ≤ switchL X j * (1 + switchWidth X)) :
    switchScore X P ≤
      (∑ j ∈ switchBoxes X, ∑ a ∈ switchPairs X j, if P (a.1 * a.2) then (1 : ℝ) else 0) +
        (((switchSource X P).filter (switchClose X)).card : ℝ) := by
  let S := switchSource X P
  have hs : S ⊆ S.filter (switchOpen X) ∪ S.filter (switchClose X) := by
    intro a ha
    obtain ⟨hm, hp, p₁, p₂, k, ht⟩ := mem_filter.mp ha
    obtain ⟨j, hj, hl, hu⟩ := hcover a.2 ht.third
    by_cases h : p₂ < switchL X j
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨ha, j, hj, p₁, p₂, k, ht, h, hl, hu⟩))
    · have hn : 0 ≤ 1 + switchWidth X := by positivity
      have hle : (a.2 : ℝ) ≤ p₂ * (1 + switchWidth X) :=
        (show (a.2 : ℝ) ≤ (switchU X j : ℝ) by exact_mod_cast hu).trans
          ((hwidth j hj).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast le_of_not_gt h) hn))
      exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨ha, p₁, p₂, k, ht, hle⟩))
  have hc := (card_le_card hs).trans (card_union_le _ _)
  have hc' : (S.card : ℝ) ≤ ((S.filter (switchOpen X)).card : ℝ) +
      ((S.filter (switchClose X)).card : ℝ) := by exact_mod_cast hc
  exact (switchScore_le_source X P).trans (hc'.trans (add_le_add (switchOpen_count X P) le_rfl))

end
end KcNestedSieve
