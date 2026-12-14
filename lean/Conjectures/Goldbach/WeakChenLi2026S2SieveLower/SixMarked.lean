import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.SixDefs
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.FeeBad

/-!
The six-term case of the marking argument in TailSum. Retaining the
failed allocation test when a second point is removed restricts the
elementary symmetric sum to potentially obstructing sets of four.
-/

open Finset
open scoped Classical
noncomputable section
namespace Wang2.Tail.Six

variable {P : Finset ℕ} {x w : ℕ → ℝ} {t : ℝ}

private def quints (P : Finset ℕ) (x : ℕ → ℝ) (t : ℝ) :=
  (powersetCard 5 (upper P x t)).filter fun s =>
    0 ≤ gap 0.58002 t x s ∧ 2 * gap 0.58002 t x s ≤ t - 0.0172 ∧
      ∀ i ∈ s, RiskAt t ((s.erase i).val.map x) (x i)

private theorem quint_mark (hm : Measure P x w 0.16182) (ht : 0.0172 ≤ t) :
    (0.579 - 3.5*t) * (∑ s ∈ quints P x t, stemValue 0.58002 t x w s) ≤
      (∑ s ∈ powersetCard 4 (upper P x t), (∏ i ∈ s, w i) * slice P x w t s) := by
  let A := upper P x t
  let T := powersetCard 4 A
  let B := riskSet P x t
  let f (s : Finset ℕ) (i : ℕ) :=
    (∏ j ∈ s, w j) * (w i * x i * fee t (gap 0.58002 t x s - x i))
  have hA : A ⊆ P := filter_subset _ _
  have hw : ∀ i ∈ A, 0 ≤ w i := fun i hi => hm.nn i (hA hi)
  have ht' : 0 ≤ t := by linarith
  have hu : ∀ s ∈ T, s ⊆ A := fun _ hs => (mem_powersetCard.mp hs).1
  have erase {s : Finset ℕ} {i : ℕ} (hi : i ∈ s) :
      gap 0.58002 t x (s.erase i) - x i = gap 0.58002 t x s := by
    unfold gap
    rw [← add_sum_erase s x hi]
    ring
  calc
    _ ≤ ∑ s ∈ quints P x t, ∑ i ∈ s, f (s.erase i) i := by
      rw [mul_sum]
      refine sum_le_sum fun s hs => ?_
      obtain ⟨hs', h1, h2, _⟩ := mem_filter.mp hs
      have hsum : 0.579 - 3.5*t ≤ ∑ i ∈ s, x i := by unfold gap at h2; linarith
      have hv : 0 ≤ stemValue 0.58002 t x w s :=
        mul_nonneg (prod_nonneg fun i hi => hw i ((mem_powersetCard.mp hs').1 hi))
          (fee_nonneg ht' h1)
      refine (mul_le_mul_of_nonneg_right hsum hv).trans_eq ?_
      rw [sum_mul]
      refine sum_congr rfl fun i hi => ?_
      unfold stemValue f
      rw [erase hi, ← mul_prod_erase s w hi]
      ring
    _ ≤ ∑ s ∈ T, ∑ i ∈ B s, f s i := by
      refine sum_marked B ?_ f ?_
      · intro s hs i hi
        obtain ⟨hs', h1, h2, hr⟩ := mem_filter.mp hs
        obtain ⟨ha,h5⟩ := mem_powersetCard.mp hs'
        refine ⟨mem_powersetCard.mpr ⟨(erase_subset _ _).trans ha, ?_⟩,
          mem_filter.mpr ⟨hA (ha hi), hr i hi⟩⟩
        rw [card_erase_of_mem hi,h5]
      · intro s hs i hi
        obtain ⟨hi', ht₁, _, hg, _⟩ := mem_filter.mp hi
        have hg' : 0 ≤ gap 0.58002 t x s - x i := by
          unfold gap
          rw [sum_eq_multiset_sum]
          linarith only [hg]
        exact mul_nonneg (prod_nonneg fun j hj => hw j (hu s hs hj))
          (mul_nonneg (mul_nonneg (hm.nn i hi') (ht'.trans ht₁)) (fee_nonneg ht' hg'))
    _ = _ := by
      refine sum_congr rfl fun s _ => ?_
      unfold f
      rw [← mul_sum]
      rfl

private theorem map_erase {s : Finset ℕ} {p : ℕ} (hp : p ∈ s) :
    s.val.map x = x p ::ₘ (s.erase p).val.map x := by
  rw [← Multiset.map_cons]
  exact congrArg (Multiset.map x) (Multiset.cons_erase (show p ∈ s.val from hp)).symm

private theorem pick {F : Finset ℕ → ℝ} {s : Finset ℕ} (hm : Measure P x w 0.16182)
    (hs : s.card = 6 ∧ Bad P x w F s) :
    ∃ p ∈ P.filter (fun p => 0.0172 ≤ x p ∧ x p ≤ 0.07251), p ∈ s ∧
      s.erase p ∈ quints P x (x p) ∧
      F s ≤ w p * stemValue 0.58002 (x p) x w (s.erase p) := by
  obtain ⟨h6,hs,_,_,p,hp,hmin,_,h₁,h₂,hA,hF⟩ := hs
  have hsum : 6*x p ≤ ∑ i ∈ s, x i := by
    calc
      _ = ∑ _i ∈ s, x p := by rw [sum_const, nsmul_eq_mul,h6]; norm_num
      _ ≤ _ := sum_le_sum hmin
  have eq : gap 0.58002 (x p) x (s.erase p) = 0.58002 - ∑ i ∈ s, x i - 2*x p := by
    unfold gap
    rw [← add_sum_erase s x hp]
    ring
  refine ⟨p, mem_filter.mpr ⟨hs hp, by linarith, by linarith⟩, hp, mem_filter.mpr
    ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · exact fun i hi => mem_filter.mpr ⟨hs (mem_of_mem_erase hi), hmin i (mem_of_mem_erase hi)⟩
  · rw [card_erase_of_mem hp,h6]
  · rw [eq]
    refine ⟨h₁,h₂,?_⟩
    intro i hi
    have he : s.val.map x = x p ::ₘ x i ::ₘ ((s.erase p).erase i).val.map x := by
      rw [map_erase hp,map_erase hi]
    refine ⟨hmin i (mem_of_mem_erase hi), hm.cap i (hs (mem_of_mem_erase hi)),?_,?_,?_⟩
    · rw [sum_eq_multiset_sum, he, Multiset.sum_cons, Multiset.sum_cons] at h₁
      linarith
    · rw [sum_eq_multiset_sum, he, Multiset.sum_cons, Multiset.sum_cons] at h₂
      linarith
    · rwa [he] at hA
  · unfold stemValue
    rw [eq, ← mul_assoc, mul_prod_erase s w hp]
    exact hF

theorem six_of_slice {U : ℝ} (h : ∀ {P : Finset ℕ} {x w : ℕ → ℝ}, Measure P x w 0.16182 →
    (∑ p ∈ P with 0.0172 ≤ x p ∧ x p ≤ 0.07251, w p *
      (∑ s ∈ powersetCard 4 (upper P x (x p)), (∏ i ∈ s, w i) * slice P x w (x p) s) /
        (0.579-3.5*x p)) ≤ U) : Estimate 6 U := by
  intro P Fs x w F hm hh
  let J := P.filter fun p => 0.0172 ≤ x p ∧ x p ≤ 0.07251
  let j (s : Finset ℕ) := if hs : s ∈ Fs then (pick hm (hh s hs)).choose else 0
  have hj : ∀ s ∈ Fs, j s ∈ J ∧ j s ∈ s ∧ s.erase (j s) ∈ quints P x (x (j s)) ∧
      F s ≤ w (j s) * stemValue 0.58002 (x (j s)) x w (s.erase (j s)) := by
    intro s hs
    dsimp only [j]
    rw [dite_eq_left hs]
    exact (pick hm (hh s hs)).choose_spec
  refine le_trans ?_ (h hm)
  calc
    _ ≤ ∑ p ∈ J, w p * ∑ s ∈ quints P x (x p), stemValue 0.58002 (x p) x w s := by
      simp_rw [mul_sum]
      rw [sum_sigma' J (fun p => quints P x (x p))]
      refine sum_inj_le (S := Fs) (f := F)
        (g := fun e : Σ _p : ℕ, Finset ℕ => w e.1 * stemValue 0.58002 (x e.1) x w e.2)
        (fun s => ⟨j s, s.erase (j s)⟩)
        (fun s hs => mem_sigma.mpr ⟨(hj s hs).1, (hj s hs).2.2.1⟩) ?_ ?_ ?_
      · intro s hs u hu he
        simp only [Sigma.mk.injEq, heq_eq_eq] at he
        obtain ⟨he,heu⟩ := he
        calc
          s = insert (j s) (s.erase (j s)) := (insert_erase (hj s hs).2.1).symm
          _ = _ := by rw [heu, he, insert_erase (hj u hu).2.1]
      · rintro ⟨p,s⟩ hps
        obtain ⟨hp,hs⟩ := mem_sigma.mp hps
        obtain ⟨hp',ht,_⟩ := mem_filter.mp hp
        obtain ⟨hs',hgap,_⟩ := mem_filter.mp hs
        exact mul_nonneg (hm.nn p hp') (mul_nonneg (prod_nonneg fun i hi =>
          hm.nn i (mem_filter.mp ((mem_powersetCard.mp hs').1 hi)).1) (fee_nonneg (by linarith) hgap))
      · exact fun s hs => (hj s hs).2.2.2
    _ ≤ _ := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hP,ht,ht'⟩ := mem_filter.mp hp
      rw [le_div_iff₀ (by linarith), mul_assoc, mul_comm _ (0.579 - 3.5 * x p)]
      exact mul_le_mul_of_nonneg_left (quint_mark hm ht) (hm.nn p hP)

end Wang2.Tail.Six
end
