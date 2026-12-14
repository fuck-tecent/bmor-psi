import Mathlib
import Conjectures.LonelyRunner.ThreeSupportRelationRanks
import Conjectures.LonelyRunner.ShortRelationFreeClosedArcIntersection

open Finset Module Submodule RankThree
open scoped BigOperators ComplexConjugate Classical

noncomputable section
namespace Runner19
variable {p : ℕ} [Fact p.Prime] [NeZero p]

lemma two {u : V p} {z : I → ℝ} {A : Finset I}
    (ha : LinearIndepOn (ZMod p) (axis u 19) ↑A) (hp : 10^12 ≤ p)
    (hu : ∀ i, u i ≠ 0) {i j : I} (hi : i ∈ A) (hj : j ∈ A) (hij : i ≠ j) :
    ((1:ℝ)/145 - 4/1000000) * p ≤ ∑ l, B u z i l * B u z j l := by
  let ρ : ℝ → ℝ := fun x => min (Int.fract x) (1 - Int.fract x)
  let both := (univ : Finset (ZMod p)).filter fun l =>
    ρ (X u z i l) ≤ 1/20 ∧ ρ (X u z j l) ≤ 1/20
  have hpair : (1:ℝ)/145 - 4/Real.sqrt p ≤ (both.card : ℝ) / p :=
    Conjectures.LonelyRunner.ShortRelationFreeClosedArcIntersection p
      (Fact.out : p.Prime) hp (u i) (u j) (z i) (z j) (hu i) (hu j)
      (clean2 ha (by omega) hi hj hij)
  have hpR : (10:ℝ)^12 ≤ p := by exact_mod_cast hp
  have hpos : 0 < (p:ℝ) := lt_of_lt_of_le (by norm_num) hpR
  have hroot : (1000000:ℝ) ≤ Real.sqrt p := by
    rw [Real.le_sqrt (by norm_num) hpos.le]
    norm_num at hpR ⊢ <;> exact hpR
  have hρ (x : ℝ) : ρ x ≤ 1/20 ↔ arcBad x := by
    unfold ρ arcBad
    rw [min_le_iff]
    exact or_congr Iff.rfl (by constructor <;> intro h <;> linarith only [h])
  calc
    _ ≤ (both.card : ℝ) := by
      apply (le_div_iff₀ hpos).mp
      exact le_trans (sub_le_sub_left (div_le_div_of_nonneg_left
        (by norm_num : (0:ℝ) ≤ 4) (by norm_num) hroot) _) hpair
    _ = ∑ l : ZMod p, if ρ (X u z i l) ≤ 1/20 ∧ ρ (X u z j l) ≤ 1/20
          then (1:ℝ) else 0 := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    _ = _ := by
      refine sum_congr rfl fun l _ => ?_
      simp only [B, badInd, hρ]
      by_cases h₁ : arcBad (X u z i l) <;> by_cases h₂ : arcBad (X u z j l) <;>
        simp [h₁, h₂]

lemma three {u : V p} {z : I → ℝ} {A : Finset I}
    (ha : LinearIndepOn (ZMod p) (axis u 19) ↑A) (hp : 19 < p)
    {i j k : I} (hi : i ∈ A) (hj : j ∈ A) (hk : k ∈ A)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (∑ l, B u z i l * B u z j l * B u z k l) ≤ ((3:ℝ)/20)^3 * p := by
  obtain ⟨v, q, hv, hq, hb⟩ := RankThree.sandwich u z 19 2 (by decide) (by decide)
  let W : I → ZMod p → ℝ := fun r l => v r l + q r l
  have hw (r : I) : Wave 19 (u r) (W r) (3/20) := by
    obtain ⟨c, hc, hvc⟩ := hv r
    obtain ⟨d, hd, hqd⟩ := hq r
    refine ⟨fun t => c t + d t, ?_, fun l => ?_⟩
    · change c 0 + d 0 = _
      rw [hc, hd, ← Complex.ofReal_add]
      congr 1
      norm_num
    · simp only [W, Complex.ofReal_add, hvc, hqd, add_mul, sum_add_distrib]
  have h0 (r : I) (l : ZMod p) : 0 ≤ B u z r l := by
    rcases (hb l r).1 with h | h <;> simp [h]
  have hW (r : I) (l : ZMod p) : B u z r l ≤ W r l := by
    have h := (abs_le.mp (hb l r).2.2.2).2
    dsimp only [W]
    linarith only [h]
  calc
    _ ≤ ∑ l, W i l * W j l * W k l := by
      refine sum_le_sum fun l _ => ?_
      have hj0 := (h0 j l).trans (hW j l)
      have hi0 := (h0 i l).trans (hW i l)
      exact mul_le_mul (mul_le_mul (hW i l) (hW j l) (h0 j l) hi0)
        (hW k l) (h0 k l) (mul_nonneg hi0 hj0)
    _ = _ := by
      rw [tripleAvg ha hp hi hj hk hij hik hjk (hw i) (hw j) (hw k)]
      ring

lemma ov2 {u : V p} {z : I → ℝ} (i j k : I) :
    (∑ l, overlap u z i {j,k} l) =
      (∑ l, B u z i l * B u z j l) + (∑ l, B u z i l * B u z k l) -
        ∑ l, B u z i l * B u z j l * B u z k l := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hpair : (∃ a ∈ ({j,k} : Finset I), B u z a l = 1) ↔
      B u z j l = 1 ∨ B u z k l = 1 := by
    constructor
    · rintro ⟨a, ha, h⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact Or.inl h
      · exact Or.inr h
    · rintro (h | h)
      · exact ⟨j, by simp, h⟩
      · exact ⟨k, by simp, h⟩
  have hb (a : I) : B u z a l = 0 ∨ B u z a l = 1 := badInd_binary _
  simp only [overlap, hpair]
  rcases hb i with hi | hi <;> rcases hb j with hj | hj <;>
    rcases hb k with hk | hk <;> norm_num [hi, hj, hk]

lemma ov1 {u : V p} {z : I → ℝ} (i j : I) :
    (∑ l, overlap u z i {j} l) = (∑ l, B u z i l * B u z j l) := by
  refine Finset.sum_congr rfl fun l _ => ?_
  have hb (a : I) : B u z a l = 0 ∨ B u z a l = 1 := badInd_binary _
  rcases hb i with hi | hi <;> rcases hb j with hj | hj <;>
    simp [overlap, hi, hj]

-- The first pair gives one saving. Each subsequent coordinate uses two
-- independent predecessors and loses at most the upper bound on their triple.
def pairRate : ℝ := 1/145 - 4/1000000
def gain : ℝ := 2 * pairRate - (3/20)^3

lemma advance {u : V p} {z : I → ℝ} (hp : 10^12 ≤ p) (hu : ∀ i, u i ≠ 0)
    (i : I) (J : Finset I) (hi : i ∉ J) (hc : J.card = 2)
    (hl : LinearIndepOn (ZMod p) (axis u 19) ↑(insert i J)) :
    gain * p ≤ ∑ l, overlap u z i J l := by
  obtain ⟨j,k,hjk,rfl⟩ := card_eq_two.mp hc
  have hij : i ≠ j := fun h => hi (by simp [h])
  have hik : i ≠ k := fun h => hi (by simp [h])
  have hi' : i ∈ insert i ({j,k} : Finset I) := by simp
  have hj' : j ∈ insert i ({j,k} : Finset I) := by simp
  have hk' : k ∈ insert i ({j,k} : Finset I) := by simp
  have h₁ := two (z := z) hl hp hu hi' hj' hij
  have h₂ := two (z := z) hl hp hu hi' hk' hik
  have h₃ := three (z := z) hl (by omega) hi' hj' hk' hij hik hjk
  rw [ov2]
  unfold gain pairRate
  linarith only [h₁,h₂,h₃]

lemma seed {u : V p} {z : I → ℝ} (hp : 10^12 ≤ p) (hu : ∀ i, u i ≠ 0)
    (A : Finset I) (hc : A.card = 3)
    (ha : LinearIndepOn (ZMod p) (axis u 19) ↑A) :
    pairRate * p + gain * p ≤ saved u z A := by
  obtain ⟨i,j,k,hij,hik,hjk,rfl⟩ := card_eq_three.mp hc
  have hi : i ∉ ({j,k} : Finset I) := by simp [hij,hik]
  have hj : j ∉ ({k} : Finset I) := by simp [hjk]
  have h₁ := advance (z := z) hp hu i {j,k} hi (by simp [hjk]) ha
  have h₂ := saved_insert (z := z) (u := u) hi (Subset.refl _)
  have h₃ := saved_insert (z := z) (u := u) hj (Subset.refl _)
  rw [ov1] at h₃
  have h₄ : pairRate * p ≤ ∑ l, B u z j l * B u z k l :=
    two ha hp hu (by simp) (by simp) hjk
  have h₅ : 0 ≤ saved u z {k} := by
    have h := saved_insert (z := z) (u := u)
      (show k ∉ (∅ : Finset I) by simp) (Subset.refl _)
    have hz : saved u z ∅ = 0 := by simp [saved,cover]
    rw [hz] at h
    simpa [overlap] using h
  linarith only [h₁,h₂,h₃,h₄,h₅]

lemma account {u : V p} {z : I → ℝ} (hp : 10^12 ≤ p) (hu : ∀ i, u i ≠ 0)
    (A : Finset I) (hc : A.card = 3)
    (ha : LinearIndepOn (ZMod p) (axis u 19) ↑A) :
    pairRate * p + 9 * (gain * p) ≤ saved u z univ := by
  have step (T : Finset I) (ht : Disjoint T A) :
      pairRate * p + gain * p + (T.card:ℝ) * (gain*p) ≤ saved u z (T ∪ A) := by
    induction T using Finset.induction_on with
    | empty => simpa using seed (z := z) hp hu A hc ha
    | @insert i T hi ih =>
      rw [disjoint_insert_left] at ht
      obtain ⟨J,hj,hij,hc',hl⟩ := chooseBefore (r := 2) ha hc.ge i (axis_ne u hu 19 i)
      have h₀ : i ∉ T ∪ A := by simp [hi,ht.1]
      have h₁ := advance (z := z) hp hu i J hij hc' hl
      have h₂ := saved_insert (z := z) (u := u) h₀ (show J ⊆ T ∪ A from hj.trans subset_union_right)
      rw [card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, insert_union]
      linarith only [h₁,h₂,ih ht.2]
  have h := step (univ \ A) sdiff_disjoint
  rw [sdiff_union_of_subset (subset_univ A), card_sdiff_of_subset (subset_univ A),
    hc, card_univ, show Fintype.card I = 11 from rfl] at h
  norm_num at h
  linarith only [h]

end Runner19
end

theorem Conjectures.LonelyRunner.HeightNineteenLowRankShiftDensity : (by
  classical
  exact ∀ (p : ℕ) (hprime : p.Prime), 10 ^ 12 ≤ p →
    letI : NeZero p := ⟨hprime.ne_zero⟩
    ∀ (u : Fin 11 → ZMod p), (∀ i, u i ≠ 0) →
      let shortRows : Prop := ∃ (h : Fin 9 → Fin 11 → ℤ),
        LinearIndependent (ZMod p) (fun i j => (h i j : ZMod p)) ∧
        ∀ i, (∀ j, (h i j).natAbs ≤ 19) ∧
          (Finset.univ.filter (fun j => h i j ≠ 0)).card ≤ 3 ∧
          (∑ j, (h i j : ZMod p) * u j) = 0
      ¬ shortRows → ∀ (z : Fin 11 → ℝ),
        let ρ : ℝ → ℝ := fun x => min (Int.fract x) (1 - Int.fract x)
        let good : Finset (ZMod p) := (Finset.univ : Finset (ZMod p)).filter
          (fun l : ZMod p =>
            ∀ i, (1 : ℝ) / 20 < ρ (z i + ((l * u i).val : ℝ) / (p : ℝ)))
        (1 : ℝ) / 2000 < (good.card : ℝ) / (p : ℝ)) := by
  classical
  intro p hprime hp
  letI : Fact p.Prime := ⟨hprime⟩
  letI : NeZero p := ⟨hprime.ne_zero⟩
  intro u hu shortRows hn z
  change ¬ RankThree.short u 19 9 at hn
  obtain ⟨A,hc,ha⟩ := RankThree.anchors (r := 3) (by decide) hn
  have hs := (Runner19.account (z := z) hp hu A hc ha).trans (RankThree.countGood hu)
  change (1:ℝ)/2000 < ((RankThree.good u z).card : ℝ) / (p:ℝ)
  have hp' : (10:ℝ)^12 ≤ (p:ℝ) := by exact_mod_cast hp
  rw [lt_div_iff₀ (show (0:ℝ) < p by linarith only [hp'])]
  unfold Runner19.gain Runner19.pairRate at hs
  linarith only [hs, hp']
