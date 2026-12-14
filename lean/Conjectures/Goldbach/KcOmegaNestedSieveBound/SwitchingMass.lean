import Conjectures.Goldbach.KcOmegaNestedSieveBound.SwitchingScale
import Conjectures.Goldbach.KcOmegaNestedSieveBound.SwitchRoughMass

namespace KcNestedSieve

open Finset Filter CaiChenMertens
open Conjectures.Goldbach.Maier1985.RoughAsymptotic
open scoped BigOperators Topology Classical

noncomputable section

def boxMass (X j : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 (switchM X j * switchU X j),
    rectangleSequence (switchAlphaBox X j) (switchM X j) (switchL X j) (switchU X j) n

lemma boxMass_eq_card (X j : ℕ) : boxMass X j = ((switchPairs X j).card : ℝ) := by
  unfold boxMass
  simpa only [mul_one, sum_const, nsmul_eq_mul] using switch_rectangle_sum X j (fun _ => 1)

lemma triple_set_data {p₁ p₂ p₃ : ℕ} (h₁₂ : p₁ < p₂) (h₂₃ : p₂ < p₃) :
    ({p₁,p₂,p₃} : Finset ℕ).card = 3 ∧
      (∏ p ∈ ({p₁,p₂,p₃} : Finset ℕ), (p : ℝ)) = (p₁ : ℝ) * p₂ * p₃ ∧
      (∏ p ∈ ({p₁,p₂,p₃} : Finset ℕ), p) = p₁ * p₂ * p₃ := by
  have h₁₃ := h₁₂.trans h₂₃
  have hnot : p₁ ∉ ({p₂,p₃} : Finset ℕ) := by simp [h₁₂.ne, h₁₃.ne]
  have hnot₂ : p₂ ∉ ({p₃} : Finset ℕ) := by simp [h₂₃.ne]
  simp only [card_insert_of_notMem hnot, card_insert_of_notMem hnot₂, card_singleton,
    prod_insert hnot, prod_insert hnot₂, prod_singleton, mul_assoc, and_self]

lemma box_pairs_rough_le (X : ℕ)
    (hX : 1 ≤ X) (hLow : (X : ℝ) ^ wideLow < zLower (X : ℝ) / 2)
    (hHigh : 2 * zUpper (X : ℝ) < (X : ℝ) ^ wideHigh)
    (hbox : ∀ j ∈ switchBoxes X, zLower (X : ℝ) / 2 ≤ (switchL X j : ℝ) ∧
      (switchU X j : ℝ) < 2 * zUpper (X : ℝ) ∧
      (switchM X j : ℝ) * (switchU X j : ℝ) ≤ (101 / 100 : ℝ) * X) :
    (∑ j ∈ switchBoxes X, boxMass X j) ≤
      ∑ A ∈ (wideBand X).powersetCard 3, roughMass_of_three X A := by
  let Z := (X : ℝ) ^ wideLow
  let C := (101 / 100 : ℝ) * X
  let S := (switchBoxes X).sigma (switchPairs X)
  let K (A : Finset ℕ) := (Icc 1 ⌊C / (∏ p ∈ A, (p : ℝ))⌋₊).filter
    (fun k : ℕ => ∀ p : ℕ, p.Prime → (p : ℝ) ≤ Z → ¬ p ∣ k)
  let T := ((wideBand X).powersetCard 3).sigma K
  have define (w : Σ _ : ℕ, ℕ × ℕ) (hw : w ∈ S) :
      ∃ a : Σ _ : Finset ℕ, ℕ, a ∈ T ∧
        w.2.1 * w.2.2 = (∏ p ∈ a.1, p) * a.2 ∧
        w.2.2 ∈ a.1 ∧ (∀ p ∈ a.1, p ≤ w.2.2) := by
    obtain ⟨j, e, p⟩ := w
    obtain ⟨hj, he, hpl, hpu, hc, hp⟩ := (mem_sigma.mp hw).imp_right mem_switchPairs.mp
    obtain ⟨p₁, p₂, k, h₁, h₂, h₁₂, h₂L, hkp, hkfac, heq⟩ := hc.factors
    have h₂₃ : p₂ < p := h₂L.trans_le hpl
    let A : Finset ℕ := {p₁,p₂,p}
    have hzpos : 0 < zLower (X : ℝ) := by unfold zLower sieveLevel; positivity
    have hbpos : 0 < zUpper (X : ℝ) := by unfold zUpper sieveLevel; positivity
    have hwb (q : ℕ) (hq : q ∈ band (X : ℝ)) : q ∈ wideBand X := by
      obtain ⟨hpr, hqL, hqU⟩ := mem_band_prime hq
      exact mem_primeBin_iff.mpr ⟨hpr, (hLow.trans_le (by linarith)).le,
        hqU.trans ((by linarith : zUpper (X : ℝ) ≤ 2 * zUpper (X : ℝ)).trans_lt hHigh)⟩
    have hwp : p ∈ wideBand X := by
      have hpl' : (switchL X j : ℝ) ≤ p := by exact_mod_cast hpl
      have hpu' : (p : ℝ) ≤ switchU X j := by exact_mod_cast hpu
      exact mem_primeBin_iff.mpr ⟨hp, (hLow.trans_le ((hbox j hj).1.trans hpl')).le,
        hpu'.trans_lt ((hbox j hj).2.1.trans hHigh)⟩
    have hA : A ⊆ wideBand X := by
      intro q hq
      simp only [A, mem_insert, mem_singleton] at hq
      rcases hq with rfl | rfl | rfl
      · exact hwb _ h₁
      · exact hwb _ h₂
      · exact hwp
    obtain ⟨hcard, hreal, hnat⟩ := triple_set_data h₁₂ h₂₃
    have hprod : e * p = (∏ q ∈ A, q) * k := by rw [← heq, hnat]; ac_rfl
    have hprod' : (e : ℝ) * p = (∏ q ∈ A, (q : ℝ)) * k := by
      simpa only [Nat.cast_mul, Nat.cast_prod] using congrArg (fun n : ℕ => (n : ℝ)) hprod
    have hek : (e : ℝ) * p ≤ C := by
      have heM : (e : ℝ) ≤ switchM X j := by exact_mod_cast (mem_Icc.mp he).2
      have hpU : (p : ℝ) ≤ switchU X j := by exact_mod_cast hpu
      exact (mul_le_mul heM hpU (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans (hbox j hj).2.2
    have hK : k ∈ K A := by
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hkp, Nat.le_floor ?_⟩, ?_⟩
      · apply (le_div_iff₀ (prod_pos (fun q hq => Nat.cast_pos.mpr
          (mem_primeBin_iff.mp (hA hq)).1.pos))).mpr
        rw [mul_comm, ← hprod']
        exact hek
      · intro q hq hqZ hqd
        have hqk : q ∈ k.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqd, hkp.ne'⟩
        have hqL := switchCofactor_rough h₁ h₂ hkfac q hqk
        exact (not_lt_of_ge hqL) (hqZ.trans_lt (hLow.trans_le (by linarith)))
    refine ⟨⟨A, k⟩, mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨hA, hcard⟩, hK⟩, hprod,
      by simp [A], ?_⟩
    intro q hq
    change q ≤ p
    simp only [A, mem_insert, mem_singleton] at hq
    omega
  let f (w : Σ _ : ℕ, ℕ × ℕ) := if hw : w ∈ S then Classical.choose (define w hw) else ⟨∅, 0⟩
  have hf (w : Σ _ : ℕ, ℕ × ℕ) (hw : w ∈ S) :
      f w ∈ T ∧ w.2.1 * w.2.2 = (∏ p ∈ (f w).1, p) * (f w).2 ∧
        w.2.2 ∈ (f w).1 ∧ (∀ p ∈ (f w).1, p ≤ w.2.2) := by
    simpa only [f, dif_pos hw] using Classical.choose_spec (define w hw)
  have hcard : S.card ≤ T.card := by
    refine card_le_card_of_injOn f (fun w hw => (hf w hw).1) ?_
    intro i hi j hj h
    obtain ⟨i, e, p⟩ := i
    obtain ⟨j, e', p'⟩ := j
    have hi' := hf ⟨i,e,p⟩ hi
    have hj' := hf ⟨j,e',p'⟩ hj
    rw [h] at hi'
    have hp : p = p' := le_antisymm (hj'.2.2.2 p hi'.2.2.1) (hi'.2.2.2 p' hj'.2.2.1)
    subst p'
    have hpi := mem_switchPairs.mp (mem_sigma.mp hi).2
    have hpj := mem_switchPairs.mp (mem_sigma.mp hj).2
    have hij : i = j := box_disjoint (show 1 ≤ switchN X by unfold switchN; omega)
      (by unfold pan_delta; positivity) ⟨hpi.2.1, hpi.2.2.1⟩ ⟨hpj.2.1, hpj.2.2.1⟩
    have he : e = e' := Nat.eq_of_mul_eq_mul_right hpi.2.2.2.2.pos (hi'.2.1.trans hj'.2.1.symm)
    subst j
    subst e'
    rfl
  calc
    _ = (S.card : ℝ) := by simp only [S, boxMass_eq_card, card_sigma, Nat.cast_sum]
    _ ≤ (T.card : ℝ) := by exact_mod_cast hcard
    _ = _ := by rw [show T = _ from rfl, card_sigma, Nat.cast_sum]; rfl

theorem box_mass_bound :
    ∀ᶠ X : ℕ in atTop, (∑ j ∈ switchBoxes X, boxMass X j) ≤
      (13 / (3993 * theta)) * (X : ℝ) / Real.log (X : ℝ) := by
  filter_upwards [switch_box_scale, wideBand_eventually_contains, switch_rough_mass,
    tendsto_switchWidth.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 100 by norm_num)),
    eventually_ge_atTop (1 : ℕ)] with X hbox hwide hmass hW hX
  refine (box_pairs_rough_le X hX hwide.1 hwide.2 (fun j hj => ?_)).trans hmass
  obtain ⟨_, hProd, hLow, hHigh⟩ := hbox.2.1 j hj
  refine ⟨hLow, hHigh, hProd.trans ?_⟩
  calc
    _ ≤ (X : ℝ) * (101 / 100 : ℝ) :=
      mul_le_mul_of_nonneg_left (by linarith only [hW]) (Nat.cast_nonneg _)
    _ = _ := mul_comm _ _

end
end KcNestedSieve
