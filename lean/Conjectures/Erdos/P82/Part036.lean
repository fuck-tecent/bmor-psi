import Conjectures.Erdos.P82.Part035

section SourceControlPhysicalTag
namespace Bounty.Regular82.Control.Physical
open scoped Classical
open Finset Update Selection
noncomputable section
variable {V P : Type} [Fintype V] [Fintype P] {G : SimpleGraph V} {W : Set V}
  {n k H J Q R T E f : ℕ} {ρ τ : ℝ}
  (a : Physical G W n k H J Q R T E f ρ τ P)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sender_bulk (s : Fin (T*J)) (hs : s.val < (T-R)*J) :
    a.senderPool s = a.pools (.inr false) := by
  simp [senderPool, a.tags_bulk s hs]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sender_tail (s : Fin (T*J)) (hs : s ∈ tails (T*J) ((T-R)*J)) (y : V) :
    y ∈ a.senderPool s ↔ ∃ q : Fin Q, y ∈ a.pools (.inl (⟨s,hs⟩,q)) := by
  rw [senderPool,a.tags_tail ⟨s,hs⟩]
  simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sender_nonempty (s : Fin (T*J)) : Nonempty ↥(a.senderPool s) := by
  obtain ⟨y,hy⟩ := a.sender_ne s
  exact ⟨⟨y,hy⟩⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem send_map (s : Fin (T*J)) [Nonempty ↥(a.senderPool s)] :
    (Law.uniform ↥(a.senderPool s)).map Subtype.val = a.send s :=
  TagBound.map_draw _ (a.sender_ne s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem orig_map (i : Fin k) [Nonempty ↥(a.originalPool i)] :
    (Law.uniform ↥(a.originalPool i)).map Subtype.val = a.orig i :=
  TagBound.map_draw _ (a.original_ne i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def senderTag (s : Fin (T*J)) (y : V) : Fin Q :=
  if hs : s ∈ tails (T*J) ((T-R)*J) then
    if h : ∃ q : Fin Q, y ∈ a.pools (.inl (⟨s,hs⟩,q)) then h.choose else ⟨0,a.qpos⟩
  else ⟨0,a.qpos⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem senderTag_mem (s : Fin (T*J)) (hs : s ∈ tails (T*J) ((T-R)*J))
    (y : V) (hy : y ∈ a.senderPool s) :
    y ∈ a.pools (.inl (⟨s,hs⟩, a.senderTag s y)) := by
  have hh := (a.sender_tail s hs y).mp hy
  rw [senderTag, dif_pos hs, dif_pos hh]
  exact hh.choose_spec
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem senderTag_iff (s : Fin (T*J)) (hs : s ∈ tails (T*J) ((T-R)*J))
    (y : V) (hy : y ∈ a.senderPool s) (q : Fin Q) :
    a.senderTag s y = q ↔ y ∈ a.pools (.inl (⟨s,hs⟩,q)) := by
  have h := a.senderTag_mem s hs y hy
  refine ⟨fun hq => hq ▸ h, ?_⟩
  intro hy'
  by_contra hn
  have hneq : (Sum.inl (⟨s,hs⟩,a.senderTag s y) : TagIndex J Q R T ⊕ Bool) ≠
      Sum.inl (⟨s,hs⟩,q) := by simpa
  exact disjoint_left.mp (a.sampler.disjoint hneq) h hy'
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem senderTag_prob (s : Fin (T*J)) (hs : (T-R)*J ≤ s.val) (q : Fin Q) :
    (a.send s).prob (fun y => a.senderTag s y = q) = 1 / (Q : ℝ) := by
  have hi : s ∈ tails (T*J) ((T-R)*J) := mem_filter.mpr ⟨mem_univ _,hs⟩
  have ht : Sum.inl (⟨s,hi⟩,q) ∈ a.tags s := by
    rw [a.tags_tail ⟨s,hi⟩]
    exact mem_image.mpr ⟨q,mem_univ _,rfl⟩
  have hc : (a.tags s).card = Q := by
    rw [a.tags_tail ⟨s,hi⟩, card_image_of_injective]
    · simp
    · exact fun _ _ h => (Prod.mk.inj (Sum.inl.inj h)).2
  have hk := a.sampler.sender_tag a.tags a.tags_ne s _ ht
  rw [hc] at hk
  rw [one_div, ← hk]
  exact le_antisymm
    (Law.prob_mono_on _ (fun y hy => (a.senderTag_iff s hi y (a.sender_support s y hy) q).mp))
    (Law.prob_mono_on _ (fun y hy => (a.senderTag_iff s hi y (a.sender_support s y hy) q).mpr))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def tag (s : Fin (T*J)) : ↥(a.senderPool s) → Fin Q := a.senderTag s ∘ Subtype.val
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tag_prob (s : Fin (T*J)) [Nonempty ↥(a.senderPool s)] (hs : (T-R)*J ≤ s.val)
    (q : Fin Q) :
    (Law.uniform ↥(a.senderPool s)).prob (fun y => a.tag s y = q) = 1 / (Q : ℝ) := by
  have h := a.senderTag_prob s hs q
  rw [← a.send_map s, Law.prob_map] at h
  exact h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem inPool {Z : Type} (s : Fin (T*J)) (t : Z → ↥(a.senderPool s))
    (ht : (T-R)*J ≤ s.val → Function.Injective (a.tag s ∘ t)) :
    InPool a.pools s (Subtype.val ∘ t) := by
  by_cases hs : (T-R)*J ≤ s.val
  · have hi : s ∈ tails (T*J) ((T-R)*J) := mem_filter.mpr ⟨mem_univ _, hs⟩
    exact InPool.tail hi ⟨_,ht hs⟩ (fun z => a.senderTag_mem s hi _ (t z).property)
  · apply InPool.bulk (lt_of_not_ge hs)
    intro z
    rw [← a.sender_bulk s (lt_of_not_ge hs)]
    exact (t z).property
end
end Bounty.Regular82.Control.Physical
end SourceControlPhysicalTag
section SourceControlPhysicalRisk
namespace Bounty.Regular82.Control
open scoped Classical
open Finset Update Selection
noncomputable section
variable {V P : Type} [Fintype V] [Fintype P] {G : SimpleGraph V} {W : Set V}
  {n k H J Q R T E f : ℕ} {ρ τ : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_reference {I : Type} [Fintype I] (μ : I → Law V) (S : Finset V)
    {m : ℝ} (hm : 0 ≤ m) (h : ∀ i y, (μ i).wt y ≤ m) :
    TagBound.probability μ (fun t => ¬Packet.clean S t) ≤
      Fintype.card I * ((Fintype.card I + (S.card:ℝ)) * m) := by
  let A (t : I → V) := ¬Function.Injective t
  let B (t : I → V) := ∃ y : S, ∃ i, t i = y.val
  have hx (i y) : (μ i).prob (fun x => id x = y) ≤ m :=
    by simpa [Law.prob_eq] using h i y
  have hc : (Law.product μ).prob A ≤ Fintype.card I * (Fintype.card I * m) :=
    Law.tag_collision μ id hm hx
  have hd : (Law.product μ).prob B ≤ S.card * (Fintype.card I * m) := by
    have hh (y : S) : (Law.product μ).prob (fun t => ∃ i, t i = y.val) ≤
        Fintype.card I * m := Law.tag_hit μ id y.val (fun i => hx i _)
    simpa only [Fintype.card_coe] using (Law.product μ).prob_exists_le
      (fun y : S => fun t => ∃ i, t i = y.val) hh
  have he : ∀ t, ¬Packet.clean S t → A t ∨ B t := by
    intro t ht
    by_cases hi : Function.Injective t
    · right
      by_contra hn
      exact ht ⟨hi, fun i hy => hn ⟨⟨t i,hy⟩,i,rfl⟩⟩
    · exact Or.inl hi
  refine ((Law.product μ).prob_mono he).trans (((Law.product μ).prob_or A B).trans ?_)
  linarith only [hc,hd]
namespace Physical
variable (a : Physical G W n k H J Q R T E f ρ τ P)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem original_atom (i : Fin k) (y : V) :
    (a.orig i).wt y ≤ ((n:ℝ) ^ (1-τ/256))⁻¹ :=
  TagBound.draw_bound _ (a.original_ne i) a.sampler.pos (a.original_large i) _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sender_atom (s : Fin (T*J)) (y : V) :
    (a.send s).wt y ≤ ((n:ℝ) ^ (1-τ/256))⁻¹ :=
  TagBound.draw_bound _ (a.sender_ne s) a.sampler.pos (a.sender_large s) _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem original_inside (i : Fin k) : (a.originalPool i : Set V) ⊆ W := by
  intro y hy
  exact Set.mem_toFinset.mp (a.sampler.inside _ hy)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sender_inside (s : Fin (T*J)) : (a.senderPool s : Set V) ⊆ W := by
  intro y hy
  obtain ⟨j, _, hj⟩ := mem_biUnion.mp hy
  exact Set.mem_toFinset.mp (a.sampler.inside j hj)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem original_collision :
    TagBound.probability a.orig (fun x => ¬ Function.Injective x) ≤
      (k : ℝ) * (k * ((n:ℝ) ^ (1-τ/256))⁻¹) := by
  have h := Law.tag_collision a.orig id (inv_nonneg.mpr a.sampler.pos.le)
    (fun i y => by simpa [Law.prob_eq] using a.original_atom i y)
  simp only [Fintype.card_fin] at h
  exact h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sender_collision (s : Fin (T*J)) (S : Finset V) :
    TagBound.probability (fun _ : Fin H => a.send s) (fun t => ¬ Packet.clean S t) ≤
      (H : ℝ) * ((H + (S.card:ℝ)) * ((n:ℝ) ^ (1-τ/256))⁻¹) := by
  simpa only [Fintype.card_fin] using clean_reference (fun _ : Fin H => a.send s) S
    (inv_nonneg.mpr a.sampler.pos.le) (fun _ => a.sender_atom s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tag_collision (s : Fin (T*J)) (hs : (T-R)*J ≤ s.val) :
    TagBound.probability (fun _ : Fin H => a.send s)
        (fun t => ¬ Function.Injective (a.senderTag s ∘ t)) ≤
      (H : ℝ) * (H * (1 / (Q : ℝ))) := by
  have h := Law.tag_collision (fun _ : Fin H => a.send s) (a.senderTag s)
    (show 0 ≤ 1/(Q : ℝ) by positivity) (fun _ q => (a.senderTag_prob s hs q).le)
  simp only [Fintype.card_fin] at h
  exact h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem safe_tail {s : Fin (T*J)} (hs : (T-R)*J ≤ s.val)
    {x : Fin k → V} (hx : 0 < productWeight a.orig x)
    {w : Fin (T*J) → Fin H → V} (hw : PoolPrefix a.pools x s.val w)
    (t : Fin H → ↥(a.senderPool s)) (ht : Function.Injective (a.tag s ∘ t)) :
    Safe a.pools x s w (Subtype.val ∘ t) := by
  have hi : s ∈ tails (T*J) ((T-R)*J) := mem_filter.mpr ⟨mem_univ _,hs⟩
  exact PoolPrefix.safe_tail a.supports (a.original_support x hx) hw hi
    ⟨_,ht⟩ (fun z => a.senderTag_mem s hi _ (t z).property)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem placed {x : Fin k → V} (hx : 0 < productWeight a.orig x)
    (hi : Function.Injective x) (w : Fin (T*J) → Fin H → V)
    (hw : PoolPrefix a.pools x (T*J) w) :
    Placed G x w ((T-R)*J) a.bank a.sampler.embed a.full ∧
      ∀ i, Update.labels ((T-R)*J) x w i ∈ W :=
  PoolPrefix.labels a.supports a.balanced (a.original_support x hx) hi
    (fun _ hy => Set.mem_toFinset.mp hy) w hw
end Physical
end
end Bounty.Regular82.Control
end SourceControlPhysicalRisk
section SourcePostLocal
namespace Bounty.Regular82.Update
open Real Control Selection DirectScale
open scoped Classical
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem single_lists : SingleLists 2 := by
  intro ρ σ A M τ s n hσ _ hA _ hτσ he J Q R T E f L k H ε F hw
    V _ G W hr hno h P _ a i x
  let j := h.choices.schedule.ready.owners
  let _ := a.sender_nonempty i
  let φ : ↥(a.senderPool i) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let b := Spec.tagRate Q ((T-R)*J ≤ i.val)
  have hc : 0 ≤ b := by unfold b Spec.tagRate; split <;> positivity
  have hc' (q : Fin Q) :
      (Law.uniform ↥(a.senderPool i)).prob (fun y => a.tag i y = q) ≤ b := by
    unfold b Spec.tagRate
    split
    · next hi => exact (a.tag_prob i hi q).le
    · exact Law.prob_le_one _ _
  have hs : (n:ℝ) ^ (1 - τ n/256) ≤ (Fintype.card ↥(a.senderPool i) : ℝ) := by
    simpa only [Fintype.card_coe] using a.sender_large i
  have hp : exp ((1-τ n/256)*log n) ≤ (Fintype.card ↥(a.senderPool i) : ℝ) := by
    rw [Real.rpow_def_of_pos (show 0 < (n:ℝ) by exact_mod_cast Nat.zero_lt_of_lt h.large),
      mul_comm] at hs
    exact hs
  obtain ⟨hε,hε'⟩ := h.choices.tolerance_bounds
  obtain ⟨kit⟩ := select_eligible (Spec.edge G φ x) (Schedule.cyclic (k := k) j) (a.tag i)
    he hw h.large h.tau_le hA hε hε' (Fintype.card_fin k).le (Fintype.card_fin J).le
    (Fintype.card_fin Q).le hs hc hc'
  have hφ (y : ↥(a.senderPool i)) : φ y ∈ W := a.sender_inside i y.property
  obtain ⟨Y,_,ψ,d,r,v,hsingle,hbundles⟩ := Spec.has_bundle (Qsize := Q) (u := i) (φ := φ)
    (Schedule.cyclic j i) he kit (Spec.margin h.choices h.score _) hφ hp
    (a.send_map i) (a.mean_sender i) (a.inPool i)
  refine ⟨Y,inferInstance,ψ,d,r,v,hsingle,?_⟩
  intro y hy
  obtain ⟨_,kind,D,K,ht,hsized,hin⟩ := hbundles y hy
  exact a.packet_offers (d y) j i h hσ hτσ hr hno he ht le_rfl hsized hin
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem direct_trials : Trials := trials_of_single single_lists
end
end Bounty.Regular82.Update
end SourcePostLocal
section SourceErdos82Final
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem target : (Filter.Tendsto (fun n : ℕ => (Erdos82.F n : ℝ) / Real.log n) Filter.atTop Filter.atTop) :=
  Regular82.from_direct Regular82.Update.direct_trials
end Bounty
end SourceErdos82Final
