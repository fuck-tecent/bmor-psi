import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.SixRowDefs
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.SixMarked
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.SixBins
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.SixSlice

/-! A closed interval estimate charges every selected prime. Four further
coordinates are counted as unordered sets, with the factorial supplied by
the integer box sum. Splitting the outside sum assigns a common endpoint
to the earlier row only. -/

open Finset
open scoped Classical
noncomputable section
namespace Wang2.Tail.Six

variable {P S : Finset ℕ} {x w : ℕ → ℝ} {a b : ℕ} {ls : List ℕ}

theorem bin_mass (hm : Measure P x w 0.16182) (hs : S ⊆ P)
    (ha : 10000 ≤ a) (hab : a ≤ b) (hb : b ≤ 161820)
    (hi : ∀ p ∈ S, InBin (x p) (a,b)) :
    (∑ p ∈ S, w p) ≤ (rate a b:ℝ)/10^9 := by
  have ha' : (10000:ℝ) ≤ a := by exact_mod_cast ha
  have hab' : (a:ℝ) ≤ b := by exact_mod_cast hab
  have hb' : (b:ℝ) ≤ 161820 := by exact_mod_cast hb
  have h := hm.weights ((a:ℝ)/10^6) ((b:ℝ)/10^6) (by linarith) (by linarith) (by linarith)
  rw [div_div_div_cancel_right₀ (by norm_num : (10:ℝ)^6 ≠ 0)] at h
  refine le_trans ?_ (h.trans (rate_bound ha hab hb))
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun p hp _ => hm.nn p (mem_filter.mp hp).1)
  intro p hp
  obtain ⟨h₁,h₂⟩ := hi p hp
  dsimp only at h₁ h₂
  exact mem_filter.mpr ⟨hs hp,by linarith only [h₁],by linarith only [h₂]⟩

private theorem bins_spec (hv : validBins a ls = true) :
    a ≤ 161820 ∧ ∀ c ∈ mkBins a ls, a ≤ c.1 ∧ c.1 ≤ c.2 ∧ c.2 ≤ 161820 := by
  induction ls generalizing a with
  | nil =>
    have h : a ≤ 161820 := by simpa [validBins] using hv
    simp [mkBins,h]
  | cons b bs ih =>
    simp only [validBins,Bool.and_eq_true,decide_eq_true_eq] at hv
    obtain ⟨h,h'⟩ := ih hv.2
    refine ⟨hv.1.trans h, fun c hc => ?_⟩
    rcases List.mem_cons.mp hc with rfl | hmem
    · exact ⟨le_rfl,hv.1,h⟩
    exact ⟨hv.1.trans (h' c hmem).1,(h' c hmem).2⟩

private theorem bins_cover {t : ℝ} (ha : (a:ℝ) ≤ 10^6*t) (ht : t ≤ 0.16182) :
    ∃ c ∈ mkBins a ls, InBin t c := by
  induction ls generalizing a with
  | nil => exact ⟨(a,161820),List.mem_cons_self,ha,by norm_num; linarith⟩
  | cons b bs ih =>
    rcases le_total (10^6*t) (b:ℝ) with h | h
    · exact ⟨(a,b),List.mem_cons_self,ha,h⟩
    obtain ⟨c,hc,h'⟩ := ih h
    exact ⟨c,List.mem_cons_of_mem _ hc,h'⟩

variable (C : ℕ → ℕ → List (ℕ × ℕ) → ℕ)
    (hC : ∀ {a b : ℕ} {xs : List (ℕ × ℕ)} {ys : List ℝ} {t r : ℝ},
      17200 ≤ a → b ≤ 72510 → InBin t (a,b) → List.Forall₂ InBin ys xs →
        RiskAt t (↑ys) r → 2*10^6*(0.58002-ys.sum-r-3*t) ≤ (C a b xs:ℝ))

include hC in
private theorem inside (hm : Measure P x w 0.16182) (ha : 17200 ≤ a) (hb : b ≤ 72510)
    (hv : validBins a ls = true) {t : ℝ} (hi : InBin t (a,b)) :
    (∑ s ∈ powersetCard 4 (upper P x t), (∏ i ∈ s, w i) * slice P x w t s) /
      (0.579-3.5*t) ≤
      (sumNat 4 (mkBins a ls) (fun xs => factorZ a b (C a b xs)):ℝ) / (24*10^45) := by
  let g (s : Finset ℕ) := slice P x w t s / (0.579-3.5*t) * 10^9
  let f (xs : List (ℕ × ℕ)) := factorZ a b (C a b xs)
  have hat : (a:ℝ) ≤ 10^6*t := hi.1
  have ht : 0.0172 ≤ t := by linarith [show (17200:ℝ) ≤ a by exact_mod_cast ha]
  have hbox : (∑ s ∈ powersetCard 4 (upper P x t), (∏ i ∈ s, w i) * g s) ≤
      sumBox 4 (mkBins a ls) (fun c => (rate c.1 c.2:ℝ)/10^9) (fun xs => (f xs:ℝ)) := by
    have he : (powersetCard 4 (upper P x t)).filter (fun _ => True) =
        powersetCard 4 (upper P x t) := filter_true_of_mem fun _ _ => trivial
    rw [← he]
    refine box_sum_g g (fun _ => True) (fun i c => InBin (x i) c)
      (fun i h => hm.nn i (mem_filter.mp h).1) ?_ ?_ (fun xs => by positivity) ?_
    · intro i h
      obtain ⟨hp,hi⟩ := mem_filter.mp h
      exact bins_cover (hat.trans (mul_le_mul_of_nonneg_left hi (by positivity))) (hm.cap i hp)
    · intro c hc
      obtain ⟨hc₁,hc₂,hc₃⟩ := (bins_spec hv).2 c hc
      exact bin_mass hm ((filter_subset _ _).trans (filter_subset _ _))
        (by omega) hc₂ hc₃ (fun i h => (mem_filter.mp h).2)
    · intro s hs _ is xs hnd he _ hrel
      have hs' (i : ℕ) (h : i ∈ s) : t ≤ x i := (mem_filter.mp ((mem_powersetCard.mp hs).1 h)).2
      have hy : List.Forall₂ InBin (is.map x) xs := List.forall₂_map_left_iff.mpr hrel
      unfold g f
      rw [← le_div_iff₀ (by positivity)]
      refine slice_le hm hs' ht ha hb hi ?_
      rw [← he,List.toFinset_val,hnd.dedup,Multiset.map_coe,Multiset.sum_coe]
      exact fun _ h => hC ha hb hi hy h
  rw [sumBox_eq] at hbox
  have he : (∑ s ∈ powersetCard 4 (upper P x t), (∏ i ∈ s, w i) * slice P x w t s) /
      (0.579-3.5*t) * 10^9 =
      (∑ s ∈ powersetCard 4 (upper P x t), (∏ i ∈ s, w i) * g s) := by
    rw [sum_div,sum_mul]
    refine sum_congr rfl fun s _ => ?_
    unfold g
    ring
  rw [← he,show Nat.factorial 4 = 24 by decide] at hbox
  dsimp only [f] at hbox
  push_cast at hbox
  linarith only [hbox]

private def payment (P : Finset ℕ) (x w : ℕ → ℝ) (p : ℕ) : ℝ :=
  w p * (∑ s ∈ powersetCard 4 (upper P x (x p)), (∏ i ∈ s, w i) * slice P x w (x p) s) /
    (0.579-3.5*x p)

include hC in
private theorem one_row (hm : Measure P x w 0.16182) (hs : S ⊆ P) (ha : 17200 ≤ a)
    (hab : a ≤ b) (hb : b ≤ 72510) (hv : validBins a ls = true)
    (hi : ∀ p ∈ S, InBin (x p) (a,b)) :
    (∑ p ∈ S, payment P x w p) ≤ (rowCost C (a,b,ls):ℝ) / (24*10^54) := by
  let v := (sumNat 4 (mkBins a ls) (fun xs => factorZ a b (C a b xs)):ℝ) / (24*10^45)
  calc
    _ ≤ ∑ p ∈ S, w p * v := by
      refine sum_le_sum fun p hp => ?_
      rw [payment,mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (inside C hC hm ha hb hv (hi p hp)) (hm.nn p (hs hp))
    _ ≤ ((rate a b:ℝ)/10^9)*v := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (bin_mass hm hs (by omega) hab (by omega) hi)
        (by unfold v; positivity)
    _ = _ := by
      rw [rowCost,Nat.cast_mul]
      unfold v
      ring

include hC in
private theorem covered_rows (hm : Measure P x w 0.16182)
    (rows : List (ℕ × ℕ × List ℕ)) (ha : 17200 ≤ a) (hv : validRows a rows = true)
    (hs : S ⊆ P) (hi : ∀ p ∈ S, (a:ℝ) ≤ 10^6*x p ∧ 10^6*x p ≤ 72510 ∧
      (a = 72510 → (a:ℝ) < 10^6*x p)) :
    (∑ p ∈ S, payment P x w p) ≤ ((rows.map (rowCost C)).sum:ℝ) / (24*10^54) := by
  induction rows generalizing a S with
  | nil =>
    have he : a = 72510 := by simpa [validRows] using hv
    subst a
    have h0 : S = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨_,hu,hl⟩ := hi p hp
      exact (not_lt.mpr hu) (by simpa using hl rfl)
    simp [h0]
  | cons r rows ih =>
    obtain ⟨l,b,ls⟩ := r
    simp only [validRows,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hv
    obtain ⟨⟨⟨⟨rfl,hab⟩,hb⟩,hv⟩,hr⟩ := hv
    rw [List.map_cons,List.sum_cons,Nat.cast_add,add_div,
      ← sum_filter_add_sum_filter_not _ (fun p => 10^6*x p ≤ (b:ℝ))]
    refine add_le_add (one_row C hC hm ((filter_subset _ _).trans hs) ha hab hb hv ?_)
      (ih (ha.trans hab) hr ((filter_subset _ _).trans hs) ?_)
    · intro p hp
      obtain ⟨hp',h⟩ := mem_filter.mp hp
      exact ⟨(hi p hp').1,h⟩
    · intro p hp
      obtain ⟨hp',h⟩ := mem_filter.mp hp
      exact ⟨(not_le.mp h).le,(hi p hp').2.1,fun _ => not_le.mp h⟩

include hC in
theorem six_of_rows (rows : List (ℕ × ℕ × List ℕ)) (hv : validRows 17200 rows = true)
    (he : (rows.map (rowCost C)).sum ≤ 24*43*10^50) : Estimate 6 0.0043 := by
  apply six_of_slice
  intro P x w hm
  have h₁ : ((rows.map (rowCost C)).sum:ℝ) ≤ 24*43*10^50 := by exact_mod_cast he
  refine le_trans (covered_rows C hC hm rows le_rfl hv (filter_subset _ P) ?_) ?_
  · intro p hp
    obtain ⟨_,hl,hu⟩ := mem_filter.mp hp
    norm_num
    constructor <;> linarith
  · linarith only [h₁]

end Wang2.Tail.Six
end
