import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.SixDefs

/-! A binomial splitting estimate for weighted unordered subsets. The leftmost
admissible bin is used at each step, so overlapping cells are harmless. -/

open Finset
noncomputable section
namespace Wang2.Tail.Six

private theorem split_card {A B : Finset ℕ} {w : ℕ → ℝ} (k : ℕ)
    (g : Finset ℕ → ℝ) (risk : Finset ℕ → Prop) [DecidablePred risk]
    (hB : B ⊆ A) :
    (∑ s ∈ (powersetCard k A).filter risk, (∏ i ∈ s, w i) * g s) =
    ∑ j ∈ range (k+1), ∑ u ∈ powersetCard j B, (∏ i ∈ u, w i) *
      ∑ v ∈ (powersetCard (k-j) (A \ B)).filter (fun v => risk (u ∪ v)), (∏ i ∈ v, w i) * g (u ∪ v) := by
  let R (j : ℕ) := (powersetCard j B).sigma fun u =>
    (powersetCard (k-j) (A \ B)).filter (fun v => risk (u ∪ v))
  have recov (s : Finset ℕ) : (s ∩ B) ∪ (s \ B) = s := by
    ext i
    simp only [mem_union, mem_inter, mem_sdiff]
    tauto
  calc
    _ = ∑ e ∈ (range (k+1)).sigma R,
        (∏ i ∈ e.2.1, w i) * ((∏ i ∈ e.2.2, w i) * g (e.2.1 ∪ e.2.2)) := by
      refine sum_bij (fun s _ => ⟨(s ∩ B).card, ⟨s ∩ B, s \ B⟩⟩) ?_ ?_ ?_ ?_
      · intro s hs
        obtain ⟨hs, hr⟩ := mem_filter.mp hs
        obtain ⟨ha, hk⟩ := mem_powersetCard.mp hs
        refine mem_sigma.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ?_), mem_sigma.mpr
          ⟨mem_powersetCard.mpr ⟨inter_subset_right, rfl⟩, mem_filter.mpr
          ⟨mem_powersetCard.mpr ⟨sdiff_subset_sdiff_left B ha, ?_⟩, ?_⟩⟩⟩
        · exact (card_le_card inter_subset_left).trans hk.le
        · rw [card_sdiff, hk, inter_comm]
        · rwa [recov]
      · intro s _ t _ he
        have hm := congrArg (fun e : Σ _ : ℕ, Σ _ : Finset ℕ, Finset ℕ => e.2.1 ∪ e.2.2) he
        simpa only [recov] using hm
      · rintro ⟨j, u, v⟩ he
        obtain ⟨hj, he⟩ := mem_sigma.mp he
        obtain ⟨hu, hv⟩ := mem_sigma.mp he
        obtain ⟨huB, hju⟩ := mem_powersetCard.mp hu
        obtain ⟨hv, hr⟩ := mem_filter.mp hv
        obtain ⟨hvC, hkv⟩ := mem_powersetCard.mp hv
        have hd : Disjoint u v := disjoint_sdiff.mono huB hvC
        refine ⟨u ∪ v, mem_filter.mpr ⟨mem_powersetCard.mpr
          ⟨union_subset (huB.trans hB) (hvC.trans sdiff_subset), ?_⟩, hr⟩, ?_⟩
        · rw [card_union_of_disjoint hd, hju, hkv]
          have := mem_range.mp hj
          omega
        · have h₁ : (u ∪ v) ∩ B = u := by
            ext i
            simp only [mem_union, mem_inter]
            exact ⟨fun h => h.1.resolve_right (fun hi => (mem_sdiff.mp (hvC hi)).2 h.2),
              fun h => ⟨Or.inl h, huB h⟩⟩
          have h₂ : (u ∪ v) \ B = v := by
            ext i
            simp only [mem_union, mem_sdiff]
            exact ⟨fun h => h.1.resolve_left (fun hi => h.2 (huB hi)),
              fun h => ⟨Or.inr h, (mem_sdiff.mp (hvC h)).2⟩⟩
          simp only [h₁, h₂, hju]
      · intro s _
        have hd : Disjoint (s ∩ B) (s \ B) := disjoint_sdiff.mono_left inter_subset_right
        simp only [← mul_assoc, ← prod_union hd, recov]
    _ = _ := by simp only [R, sum_sigma, mul_sum]

private theorem prep_forall {r : ℕ → ℕ × ℕ → Prop} {b : ℕ × ℕ}
    {p : List ℕ} {bs : List (ℕ × ℕ)} (hp : List.Forall₂ r p bs)
    (u : List ℕ) (hu : ∀ i ∈ u, r i b) :
    List.Forall₂ r (u ++ p) (List.replicate u.length b ++ bs) := by
  induction u with
  | nil => simpa
  | cons i u ih =>
    simp only [List.length_cons, List.replicate_succ, List.cons_append]
    exact .cons (hu i List.mem_cons_self) (ih fun j hj => hu j (List.mem_cons_of_mem _ hj))

theorem sumBox_nonneg {k : ℕ} {bins : List (ℕ × ℕ)} {m : ℕ × ℕ → ℝ}
    {F : List (ℕ × ℕ) → ℝ} (hm : ∀ b ∈ bins, 0 ≤ m b) (hF : ∀ bs, 0 ≤ F bs) :
    0 ≤ sumBox k bins m F := by
  induction bins generalizing k F with
  | nil =>
    rw [sumBox]
    split
    · exact hF _
    · exact le_rfl
  | cons b bins ih =>
    rw [sumBox]
    refine sum_nonneg fun j _ => mul_nonneg ?_ (ih (fun c hc =>
      hm c (List.mem_cons_of_mem _ hc)) (fun _ => hF _))
    exact div_nonneg (pow_nonneg (hm b List.mem_cons_self) j) (by positivity)

/-- The factorial of each bin multiplicity accounts for unordered choices
within that bin. The predicate may use all the individual labels. -/
theorem box_sum_g {A : Finset ℕ} {k : ℕ} {bins : List (ℕ × ℕ)} {w : ℕ → ℝ}
    {m : ℕ × ℕ → ℝ} {F : List (ℕ × ℕ) → ℝ}
    (g : Finset ℕ → ℝ) (risk : Finset ℕ → Prop) [DecidablePred risk]
    (r : ℕ → ℕ × ℕ → Prop) [∀ i b, Decidable (r i b)]
    (hw : ∀ i ∈ A, 0 ≤ w i)
    (hA : ∀ i ∈ A, ∃ b ∈ bins, r i b)
    (hm : ∀ b ∈ bins, (∑ i ∈ A with r i b, w i) ≤ m b)
    (h0 : ∀ bs, 0 ≤ F bs)
    (h1 : ∀ s ∈ powersetCard k A, risk s → ∀ (p : List ℕ) (bs : List (ℕ × ℕ)),
      p.Nodup → p.toFinset = s → bs ⊆ bins → List.Forall₂ r p bs → g s ≤ F bs) :
    (∑ s ∈ (powersetCard k A).filter risk, (∏ i ∈ s, w i) * g s) ≤ sumBox k bins m F := by
  induction bins generalizing A k g risk F with
  | nil =>
    have ha : A = ∅ := eq_empty_of_forall_notMem fun i hi => by simpa using hA i hi
    subst A
    rw [sumBox]
    by_cases hk : k = 0
    · subst k
      rw [sum_filter]
      by_cases hr : risk ∅
      · have hu := h1 ∅ (by simp) hr [] [] (by simp) rfl (by simp) .nil
        simpa [hr] using hu
      · simpa [hr] using h0 []
    · have hp : powersetCard k (∅ : Finset ℕ) = ∅ := by
        apply eq_empty_of_forall_notMem
        simp [mem_powersetCard, eq_comm, hk]
      simp [hp, hk]
  | cons b bins ih =>
    let B := A.filter fun i => r i b
    have hB : B ⊆ A := filter_subset _ _
    have hwB : ∀ i ∈ B, 0 ≤ w i := fun i hi => hw i (hB hi)
    have hwC : ∀ i ∈ A \ B, 0 ≤ w i := fun i hi => hw i (mem_sdiff.mp hi).1
    have hC (i) (hi : i ∈ A \ B) : ∃ c ∈ bins, r i c := by
      obtain ⟨ha, hn⟩ := mem_sdiff.mp hi
      obtain ⟨c, hc, hr⟩ := hA i ha
      rcases List.mem_cons.mp hc with rfl | hc
      · exact (hn (mem_filter.mpr ⟨ha, hr⟩)).elim
      · exact ⟨c, hc, hr⟩
    have hmC (c) (hc : c ∈ bins) : (∑ i ∈ A \ B with r i c, w i) ≤ m c := by
      refine le_trans ?_ (hm c (List.mem_cons_of_mem _ hc))
      exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ sdiff_subset)
        fun i hi _ => hw i (mem_filter.mp hi).1
    have hm0 : ∀ c ∈ bins, 0 ≤ m c := fun c hc =>
      (sum_nonneg fun i hi => hwC i (mem_filter.mp hi).1).trans (hmC c hc)
    rw [sumBox]
    rw [split_card k g risk hB]
    refine sum_le_sum fun j hj => ?_
    let F' : List (ℕ × ℕ) → ℝ := fun bs => F (List.replicate j b ++ bs)
    have hh : 0 ≤ sumBox (k-j) bins m F' := sumBox_nonneg hm0 (fun _ => h0 _)
    have hc : (∑ u ∈ powersetCard j B, ∏ i ∈ u, w i) ≤ m b ^ j / (j.factorial : ℝ) := by
      rw [le_div_iff₀ (by positivity), mul_comm]
      exact (moment_card hwB j).trans (pow_le_pow_left₀
        (sum_nonneg hwB) (hm b List.mem_cons_self) _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hc hh)
    rw [sum_mul]
    refine sum_le_sum fun u hu => ?_
    obtain ⟨huB, hju⟩ := mem_powersetCard.mp hu
    refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun i hi => hwB i (huB hi))
    refine ih (fun v => g (u ∪ v)) (fun v => risk (u ∪ v)) hwC hC hmC (fun _ => h0 _) ?_
    intro v hv hr p bs hp he hbs hrel
    obtain ⟨hvC, hkv⟩ := mem_powersetCard.mp hv
    have hd : Disjoint u v := disjoint_sdiff.mono huB hvC
    have huv : u ∪ v ∈ powersetCard k A := by
      refine mem_powersetCard.mpr ⟨union_subset (huB.trans hB) (hvC.trans sdiff_subset), ?_⟩
      rw [card_union_of_disjoint hd, hju, hkv]
      have := mem_range.mp hj
      omega
    refine h1 (u ∪ v) huv hr (u.toList ++ p) (List.replicate j b ++ bs) ?_ ?_ ?_ ?_
    · refine u.nodup_toList.append hp ?_
      intro i hi hi'
      exact disjoint_left.mp hd (mem_toList.mp hi) (he ▸ List.mem_toFinset.mpr hi')
    · rw [List.toFinset_append, toList_toFinset, he]
    · intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · exact List.mem_cons.mpr (Or.inl (List.mem_replicate.mp hc).2)
      · exact List.mem_cons_of_mem _ (hbs hc)
    · have ht : u.toList.length = j := by simpa using hju
      rw [← ht]
      exact prep_forall hrel _ (fun i hi => (mem_filter.mp (huB (mem_toList.mp hi))).2)

end Wang2.Tail.Six
end
