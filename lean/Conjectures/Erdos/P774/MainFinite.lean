import Mathlib
import Conjectures.Erdos.P774.Defs
import Conjectures.Erdos.P774.Dynamics
import Conjectures.Erdos.P774.NumericBounds
import Conjectures.Erdos.P774.FixedSetAndCompact
import Conjectures.Erdos.P774.HiddenSums
import Conjectures.Erdos.P774.MessageDecode
import Conjectures.Erdos.P774.TraceProperties

namespace Conjectures.Erdos.P774

noncomputable section

open scoped Classical

def OverflowWitnessAt (P : Params) (i : Layer P) (u v : ℕ) (C : Table P) : Prop :=
  (U (finalState P C) i.castSucc).card = u ∧
  (U (finalState P C) i.succ).card = v ∧
  1 ≤ v ∧ v ≤ u ∧ u ≤ 2 * v ∧
  P.A.card < 2 ^ (i.val + 1) * v ∧
  (∀ j : Bin P, 2 ^ j.val * (U (finalState P C) j).card ≤ 2 ^ (i.val + 1) * v)

variable {P : Params} {i : Layer P} {u v : ℕ} {C : Table P}

private theorem arrival_length (hw : OverflowWitnessAt P i u v C) :
    ((finalState P C).arr i.castSucc).length = u := by
  rw [← List.toFinset_card_of_nodup ((valid_finalState P C).arr_nodup i.castSucc)]
  exact hw.1

private theorem marked_arrival {x : Point P.A} {t : Trial P}
    (hm : (x, t) ∈ markedCells P C i) : x ∈ (finalState P C).arr i.castSucc := by
  obtain ⟨⟨row, st⟩, hs, _, hx⟩ := mem_markedCells.mp hm
  obtain ⟨hmem, hrow, _⟩ := mem_transferRows.mp hs
  have hxU : x ∈ U st row.layer.castSucc :=
    (Finset.mem_sdiff.mp ((finalTrace_step hmem).2.1.1 x hx).1).1
  change row.layer = i at hrow
  rw [hrow] at hxU
  exact List.mem_toFinset.mp (finalTrace_U_sub P C hmem i.castSucc hxU)

private def pointAt (hw : OverflowWitnessAt P i u v C) (k : Fin u) : Point P.A :=
  ((finalState P C).arr i.castSucc).get ⟨k.val, (arrival_length hw).symm ▸ k.isLt⟩

private theorem pointAt_rank (hw : OverflowWitnessAt P i u v C) {x : Point P.A}
    (hx : x ∈ (finalState P C).arr i.castSucc)
    (hk : ((finalState P C).arr i.castSucc).idxOf x < u) :
    pointAt hw ⟨((finalState P C).arr i.castSucc).idxOf x, hk⟩ = x := by
  exact List.getElem_idxOf (List.idxOf_lt_length_of_mem hx)

private def indexedCell (hw : OverflowWitnessAt P i u v C)
    (pair : ↥(markedCells P C i)) : Cell P u :=
  (⟨((finalState P C).arr i.castSucc).idxOf pair.val.1, by
    rw [← arrival_length hw]
    exact List.idxOf_lt_length_of_mem (marked_arrival pair.property)⟩, pair.val.2)

private def encodedCells (hw : OverflowWitnessAt P i u v C) : Finset (Cell P u) :=
  (markedCells P C i).attach.image (indexedCell hw)

private theorem encoded_mem (hw : OverflowWitnessAt P i u v C) {z : Cell P u}
    (hz : z ∈ encodedCells hw) : (pointAt hw z.1, z.2) ∈ markedCells P C i := by
  obtain ⟨⟨⟨x, t⟩, hm⟩, _, rfl⟩ := Finset.mem_image.mp hz
  unfold indexedCell
  exact (pointAt_rank hw (marked_arrival hm) _).symm ▸ hm

private def cellOwner {x : Point P.A} {t : Trial P} (hm : (x, t) ∈ markedCells P C i) :=
  (markedCells_unique hm).exists.choose

def genuineMessage (hw : OverflowWitnessAt P i u v C) : Message P u v where
  cells := encodedCells hw
  hcard := by
    apply Finset.card_image_le.trans
    rw [Finset.card_attach, ← hw.2.1]
    exact transfer_cells_card_le P C i
  annot z := if hz : z ∈ encodedCells hw then
      let step := cellOwner (encoded_mem hw hz)
      (step.1.label, decide (pointAt hw z.1 ∈ protectedSet step.2 i))
    else (⟨0, P.b_pos⟩, false)
  hdefault z hz := dite_eq_right hz

private theorem marked_of_rank (hw : OverflowWitnessAt P i u v C)
    {arr : List (Point P.A)} (hp : arr <+: (finalState P C).arr i.castSucc)
    {t : Trial P} {x : Point P.A} (hm : isMarkedAt (genuineMessage hw) arr t x) :
    (x, t) ∈ markedCells P C i := by
  obtain ⟨hx, hk, hz⟩ := hm
  have heq := List.idxOf_prefix hp hx
  have hm' := encoded_mem hw (z := (⟨arr.idxOf x, hk⟩, t)) hz
  change (pointAt hw ⟨arr.idxOf x, hk⟩, t) ∈ markedCells P C i at hm'
  simp only [← heq, pointAt_rank hw (hp.mem hx)] at hm'
  exact hm'

private theorem transfer_data (hw : OverflowWitnessAt P i u v C)
    {arr : List (Point P.A)} (hp : arr <+: (finalState P C).arr i.castSucc)
    {step : Row P × State P} {x : Point P.A} {t : Trial P}
    (hs : step ∈ transferRows P C i) (ht : step.1.trial = t)
    (hx : x ∈ supp step.1.f) (harr : x ∈ arr) :
    isMarkedAt (genuineMessage hw) arr t x ∧
    markedLabel (genuineMessage hw) arr t x = step.1.label ∧
    markedBit (genuineMessage hw) arr t x = decide (x ∈ protectedSet step.2 i) := by
  have hm : (x, t) ∈ markedCells P C i := mem_markedCells.mpr ⟨step, hs, ht, hx⟩
  have hk : ((finalState P C).arr i.castSucc).idxOf x < u := by
    rw [← arrival_length hw]
    exact List.idxOf_lt_length_of_mem (hp.mem harr)
  let z : Cell P u := (⟨((finalState P C).arr i.castSucc).idxOf x, hk⟩, t)
  have hz : z ∈ encodedCells hw :=
    Finset.mem_image.mpr ⟨⟨(x, t), hm⟩, Finset.mem_attach _ _, rfl⟩
  have ho : cellOwner hm = step :=
    (markedCells_unique hm).unique (markedCells_unique hm).exists.choose_spec ⟨hs, ht, hx⟩
  have ha : (genuineMessage hw).annot z =
      (step.1.label, decide (x ∈ protectedSet step.2 i)) := by
    have hpnt : pointAt hw z.1 = x := pointAt_rank hw (hp.mem harr) hk
    simp only [genuineMessage, dite_eq_left hz, hpnt]
    exact congrArg (fun owner : Row P × State P =>
      (owner.1.label, decide (x ∈ protectedSet owner.2 i))) ho
  unfold isMarkedAt markedLabel markedBit
  rw [← List.idxOf_prefix hp harr, dite_eq_left hk, dite_eq_left hk]
  exact ⟨⟨harr, hk, hz⟩, congrArg Prod.fst ha, congrArg Prod.snd ha⟩

theorem genuineMessage_decodedU (hw : OverflowWitnessAt P i u v C) :
    decodedU P i u v (tableSplit P i C).1 (genuineMessage hw) = U (finalState P C) := by
  apply lemma4_decodedU
  · cases hn : nextStep P C (finalState P C) with
    | none => rfl
    | some pair => exact (no_eligible_finalState P C pair.1 (nextStep_some hn).1).elim
  · intro row st hmem
    obtain ⟨hval, he, _⟩ := finalTrace_step hmem
    have hp := finalTrace_arr_prefix P C hmem i.castSucc
    refine ⟨hp, hval.live_sub_pop i, ?_, ?_⟩
    · intro hi hhidden x hx hmark
      obtain ⟨step, hs, ht, hxs⟩ := mem_markedCells.mp (marked_of_rank hw hp hmark)
      have hh : (row, st) ∈ allHiddenRows P C i := mem_allHiddenRows.mpr ⟨hmem, hi, hhidden⟩
      exact hidden_cancel_disjoint_transfer hh hs ht hx hxs
    · intro hi htransfer x hx
      have hxU : x ∈ U st row.layer.castSucc := (Finset.mem_sdiff.mp (he.1 x hx).1).1
      rw [hi] at hxU
      have hs : (row, st) ∈ transferRows P C i := mem_transferRows.mpr ⟨hmem, hi, htransfer⟩
      exact transfer_data hw hp hs rfl hx (List.mem_toFinset.mp hxU)
  · intro x t hmark
    have hp := List.prefix_refl ((finalState P C).arr i.castSucc)
    obtain ⟨step, hs, ht, hx⟩ := mem_markedCells.mp (marked_of_rank hw hp hmark)
    exact (transfer_data hw hp hs ht hx hmark.1).2.1.trans (transfer_label_eq hs ht hx)

theorem genuineMessage_hidden_witness (hw : OverflowWitnessAt P i u v C) :
    let sets := decodedU P i u v (tableSplit P i C).1 (genuineMessage hw)
    (sets i.castSucc).card = u ∧
    (∀ j : Bin P, 2 ^ j.val * (sets j).card ≤ 2 ^ (i.val + 1) * v) ∧
    HasHiddenWitness P.A P.r P.b v (sets i.castSucc) (hiddenSumSet P i sets v)
      (tableSplit P i C).2 := by
  dsimp only
  rw [genuineMessage_decodedU hw]
  obtain ⟨hu, hv, _, _, huv, _, hsets⟩ := hw
  refine ⟨hu, hsets, F_hidden P C i, F_hidden_ternary P C i, F_hidden_support P C i, ?_, ?_⟩
  · simpa only [hv] using F_hidden_total_card P C i
  · intro t c
    exact aggHiddenVec_sum_mem_hiddenSumSet P i (U (finalState P C)) v (hu.le.trans huv)
      (hiddenRows P C i t c) (fun _ hs => hiddenRows_valid hs) (hiddenRows_card_le P C i t c)

private theorem cover_card {α β : Type} [DecidableEq α] (target : Finset α)
    (indices : Finset β) (events : β → Finset α) (weights : β → ℝ)
    (hcover : ∀ x ∈ target, ∃ k ∈ indices, x ∈ events k)
    (hcost : ∀ k ∈ indices, ((events k).card : ℝ) ≤ weights k) :
    (target.card : ℝ) ≤ ∑ k ∈ indices, weights k := by
  have hsub : target ⊆ indices.biUnion events := fun x hx => Finset.mem_biUnion.mpr (hcover x hx)
  have hnat : target.card ≤ ∑ k ∈ indices, (events k).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  calc
    (target.card : ℝ) ≤ ↑(∑ k ∈ indices, (events k).card) := by exact_mod_cast hnat
    _ ≤ _ := by rw [Nat.cast_sum]; exact Finset.sum_le_sum hcost

private theorem uniform_cover_card {α β : Type} [DecidableEq α] (target : Finset α)
    (indices : Finset β) (events : β → Finset α) (cost : ℝ)
    (hcover : ∀ x ∈ target, ∃ k ∈ indices, x ∈ events k)
    (hcost : ∀ k ∈ indices, ((events k).card : ℝ) ≤ cost) :
    (target.card : ℝ) ≤ indices.card * cost := by
  simpa only [Finset.sum_const, nsmul_eq_mul] using
    cover_card target indices events (fun _ => cost) hcover hcost

private def layerEvent (P : Params) (i : Layer P) (u v : ℕ) (outside : OutsideTable P i) :=
  Finset.univ.filter fun layer : LayerTable P =>
    OverflowWitnessAt P i u v ((tableSplit P i).symm (outside, layer))

private def fixedCost (P : Params) (u v : ℕ) : ℝ :=
  (3 : ℝ) ^ (2 * P.r * u) * Real.exp ((v : ℝ) / P.b) ^ (2 * P.r * P.b) *
    (P.b : ℝ) ^ (-(P.δ * (P.r : ℝ) * (v : ℝ) / 2))

private theorem cost_bound (P : Params) (u v : ℕ) (hv : 1 ≤ v) (huv : u ≤ 2 * v) :
    Real.exp ((P.r : ℝ) * v) * fixedCost P u v ≤ Real.exp (-(3 : ℝ) * P.r * v) := by
  have hb : (P.b : ℝ) = (2 : ℝ) ^ P.m := by simp only [Params.b, Nat.cast_pow, Nat.cast_ofNat]
  unfold fixedCost
  rw [hb, ← mul_assoc, ← mul_assoc]
  exact event_prob_bound P.δ P.m u v P.hδ0 P.m_ge P.le_delta_mul_m hv huv

private def Proportional (P : Params) : Prop :=
  ∀ B ⊆ P.A, ∃ S ⊆ B, P.δ * (B.card : ℝ) ≤ (S.card : ℝ) ∧ Dissociated (S : Set ℕ)

private theorem conditioned_bound (P : Params) (hprop : Proportional P) (i : Layer P)
    (u v : ℕ) (hv : 1 ≤ v) (huv : u ≤ 2 * v) (outside : OutsideTable P i) :
    ((layerEvent P i u v outside).card : ℝ) ≤
      Real.exp (-(3 : ℝ) * P.r * v) * Fintype.card (LayerTable P) := by
  let sets := decodedU P i u v outside
  let good := Finset.univ.filter fun μ : Message P u v =>
    (sets μ i.castSucc).card = u ∧
      ∀ j : Bin P, 2 ^ j.val * (sets μ j).card ≤ 2 ^ (i.val + 1) * v
  let event := fun μ : Message P u v => Finset.univ.filter
    (HasHiddenWitness P.A P.r P.b v (sets μ i.castSucc) (hiddenSumSet P i (sets μ) v))
  have hcover : ∀ layer ∈ layerEvent P i u v outside, ∃ μ ∈ good, layer ∈ event μ := by
    intro layer hlayer
    have hw := (Finset.mem_filter.mp hlayer).2
    have hdecoded := genuineMessage_hidden_witness hw
    rw [Equiv.apply_symm_apply] at hdecoded
    exact ⟨genuineMessage hw, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdecoded.1, hdecoded.2.1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdecoded.2.2⟩⟩
  have hb : (0 : ℝ) < P.b := by exact_mod_cast P.b_pos
  have hcost : ∀ μ ∈ good, ((event μ).card : ℝ) ≤ fixedCost P u v * Fintype.card (LayerTable P) := by
    intro μ hμ
    obtain ⟨hsize, hsets⟩ := (Finset.mem_filter.mp hμ).2
    have hY := card_hiddenSumSet_le P i (sets μ) v hv hsets
    refine (fixed_set_card_bound P.A P.δ P.hδ0 hprop P.r P.b v P.b_pos
      (sets μ i.castSucc) (hiddenSumSet P i (sets μ) v)).trans ?_
    rw [hsize]
    unfold fixedCost
    gcongr
  have hnum : (good.card : ℝ) ≤ Real.exp ((P.r : ℝ) * v) := by
    apply le_trans _ (card_message_le P u v hv huv)
    exact_mod_cast Finset.card_le_univ good
  calc
    _ ≤ (good.card : ℝ) * (fixedCost P u v * Fintype.card (LayerTable P)) :=
      uniform_cover_card _ good event _ hcover hcost
    _ ≤ Real.exp ((P.r : ℝ) * v) * (fixedCost P u v * Fintype.card (LayerTable P)) :=
      mul_le_mul_of_nonneg_right hnum (by unfold fixedCost; positivity)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (cost_bound P u v hv huv) (Nat.cast_nonneg _)

private theorem overflow_at_bound (P : Params) (hprop : Proportional P) (i : Layer P)
    (u v : ℕ) (hv : 1 ≤ v) (huv : u ≤ 2 * v) :
    ((Finset.univ.filter (OverflowWitnessAt P i u v)).card : ℝ) ≤
      Real.exp (-(3 : ℝ) * P.r * v) * Fintype.card (Table P) := by
  let target := Finset.univ.filter (OverflowWitnessAt P i u v)
  let events := fun outside : OutsideTable P i => (layerEvent P i u v outside).image
    (fun layer => (tableSplit P i).symm (outside, layer))
  have hcover : ∀ tab ∈ target, ∃ outside ∈ Finset.univ, tab ∈ events outside := by
    intro tab htab
    refine ⟨(tableSplit P i tab).1, Finset.mem_univ _, Finset.mem_image.mpr
      ⟨(tableSplit P i tab).2, ?_, (tableSplit P i).symm_apply_apply tab⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simpa only [Prod.mk.eta, Equiv.symm_apply_apply] using (Finset.mem_filter.mp htab).2⟩
  have hcost : ∀ outside ∈ Finset.univ, ((events outside).card : ℝ) ≤
      Real.exp (-(3 : ℝ) * P.r * v) * Fintype.card (LayerTable P) := by
    intro outside _
    apply le_trans _ (conditioned_bound P hprop i u v hv huv outside)
    exact_mod_cast (show (events outside).card ≤ (layerEvent P i u v outside).card from
      Finset.card_image_le)
  refine (uniform_cover_card target Finset.univ events _ hcover hcost).trans ?_
  rw [Finset.card_univ, Fintype.card_congr (tableSplit P i), Fintype.card_prod, Nat.cast_mul]
  exact le_of_eq (mul_left_comm _ _ _)

private def validPairs (P : Params) (v : ℕ) :=
  Finset.Icc v (2 * v) ×ˢ (Finset.univ.filter fun i : Layer P => P.A.card < 2 ^ (i.val + 1) * v)

private def overflowAtSize (P : Params) (v : ℕ) :=
  (validPairs P v).biUnion fun pair => Finset.univ.filter (OverflowWitnessAt P pair.2 pair.1 v)

private theorem size_bound (P : Params) (hprop : Proportional P) (v : ℕ) (hv : 1 ≤ v) :
    ((overflowAtSize P v).card : ℝ) ≤
      (6 : ℝ) * (v : ℝ) ^ 2 * Real.exp (-(3 : ℝ) * P.r * v) * Fintype.card (Table P) := by
  have hpairs : ((validPairs P v).card : ℝ) ≤ 6 * (v : ℝ) ^ 2 := by
    have hu : (Finset.Icc v (2 * v)).card ≤ 2 * v := by rw [Nat.card_Icc]; omega
    have hi := count_valid_i_le P.A.card P.L v P.hn P.pow_pred_L_le_card hv
    have hnat : (validPairs P v).card ≤ 6 * v ^ 2 := by
      rw [validPairs, Finset.card_product]
      exact (Nat.mul_le_mul hu hi).trans (le_of_eq (by ring))
    exact_mod_cast hnat
  let events := fun pair : ℕ × Layer P => Finset.univ.filter (OverflowWitnessAt P pair.2 pair.1 v)
  have hcost : ∀ pair ∈ validPairs P v, ((events pair).card : ℝ) ≤
      Real.exp (-(3 : ℝ) * P.r * v) * Fintype.card (Table P) := by
    intro pair hpair
    exact overflow_at_bound P hprop pair.2 pair.1 v hv
      (Finset.mem_Icc.mp (Finset.mem_product.mp hpair).1).2
  refine (uniform_cover_card (overflowAtSize P v) (validPairs P v) events _
    (fun _ hx => Finset.mem_biUnion.mp hx) hcost).trans ?_
  rw [mul_assoc (6 * (v : ℝ) ^ 2)]
  exact mul_le_mul_of_nonneg_right hpairs (by positivity)

private theorem clean_table (P : Params) (hprop : Proportional P) :
    ∃ tab : Table P, U (finalState P tab) (Fin.last P.L) = ∅ := by
  let bad := Finset.univ.filter fun tab : Table P => (U (finalState P tab) (Fin.last P.L)).Nonempty
  have hcover : ∀ tab ∈ bad, ∃ v ∈ Finset.Icc 1 P.A.card, tab ∈ overflowAtSize P v := by
    intro tab htab
    obtain ⟨i, hi⟩ := overflow_witness_triple P tab (Finset.mem_filter.mp htab).2
    let u := (U (finalState P tab) i.castSucc).card
    let v := (U (finalState P tab) i.succ).card
    have hv : v ≤ P.A.card := (Finset.card_le_univ _).trans_eq (pointCard P.A)
    obtain ⟨hv1, hvu, huv, hidx, hsets⟩ := hi
    refine ⟨v, Finset.mem_Icc.mpr ⟨hv1, hv⟩, Finset.mem_biUnion.mpr ⟨(u, i), ?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hvu, huv⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hidx⟩⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl, hv1, hvu, huv, hidx, hsets⟩
  have hbound := cover_card bad (Finset.Icc 1 P.A.card) (overflowAtSize P)
    (fun v => (6 : ℝ) * (v : ℝ) ^ 2 * Real.exp (-(3 : ℝ) * P.r * v) * Fintype.card (Table P))
    hcover (fun v hv => size_bound P hprop v (Finset.mem_Icc.mp hv).1)
  rw [← Finset.sum_mul] at hbound
  have hpos : 0 < Fintype.card (Table P) :=
    Fintype.card_pos_iff.mpr ⟨fun _ _ _ => ⟨0, P.b_pos⟩⟩
  have hlt := hbound.trans_lt (mul_lt_mul_of_pos_right
    (total_overflow_lt_one P.r P.A.card P.r_ge_two) (Nat.cast_pos.mpr hpos))
  rw [one_mul] at hlt
  by_contra hnone
  have hall : bad = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro tab
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Finset.nonempty_iff_ne_empty.mpr (fun hempty => hnone ⟨tab, hempty⟩)⟩
  rw [hall, Finset.card_univ] at hlt
  exact lt_irrefl _ hlt

private theorem color_class_dissociated {A : Finset ℕ} {Q : ℕ}
    (χ : Point A → Fin Q) (c : Fin Q)
    (hχ : ∀ g : Point A → ℤ, IsTernary g → (∀ x ∈ supp g, χ x = c) →
      (∑ x ∈ supp g, g x * (x.val : ℤ)) = 0 → supp g = ∅) :
    Dissociated { x : ℕ | ∃ hx : x ∈ A, χ ⟨x, hx⟩ = c } := by
  apply (dissociated_iff_no_ternary _).mpr
  intro S hS f hf hzero
  let g : Point A → ℤ := fun x => if x.val ∈ S then f x.val else 0
  have htern : IsTernary g := by
    intro x
    by_cases hx : x.val ∈ S
    · rcases hf x.val hx with hneg | hpos
      · exact Or.inl ((ite_eq_left hx).trans hneg)
      · exact Or.inr (Or.inr ((ite_eq_left hx).trans hpos))
    · exact Or.inr (Or.inl (ite_eq_right hx))
  have hmem (x : Point A) : x ∈ supp g ↔ x.val ∈ S := by
    rw [mem_supp]
    constructor
    · intro hnot
      by_contra hx
      exact hnot (ite_eq_right hx)
    · intro hx
      rw [show g x = f x.val from ite_eq_left hx]
      rcases hf x.val hx with hneg | hpos <;> omega
  have himage : (supp g).image Subtype.val = S := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      exact (hmem y).mp hy
    · intro hx
      obtain ⟨ha, _⟩ := hS hx
      exact Finset.mem_image.mpr ⟨⟨x, ha⟩, (hmem _).mpr hx, rfl⟩
  have hcol : ∀ x ∈ supp g, χ x = c := by
    intro x hx
    obtain ⟨_, hcolor⟩ := hS ((hmem x).mp hx)
    exact hcolor
  rw [← himage, Finset.sum_image Subtype.val_injective.injOn] at hzero
  have hsum : (∑ x ∈ supp g, g x * (x.val : ℤ)) = 0 := by
    refine Eq.trans (Finset.sum_congr rfl ?_) hzero
    intro x hx
    rw [show g x = f x.val from ite_eq_left ((hmem x).mp hx)]
  rw [← himage, hχ g htern hcol hsum, Finset.image_empty]

theorem finite_dissociated_coloring (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    let m := Nat.ceil (32 / δ)
    let Q := 4 * m * 2 ^ (5 * m)
    0 < Q ∧
    ∀ B : Finset ℕ,
      (∀ W ⊆ B, ∃ S ⊆ W, δ * (W.card : ℝ) ≤ (S.card : ℝ) ∧ Dissociated (S : Set ℕ)) →
      ∃ χ : { x : ℕ // x ∈ B } → Fin Q,
        ∀ c : Fin Q, Dissociated { x : ℕ | ∃ hx : x ∈ B, χ ⟨x, hx⟩ = c } := by
  let m := Nat.ceil (32 / δ)
  let Q := 4 * m * 2 ^ (5 * m)
  have hm : 0 < m := Nat.ceil_pos.mpr (by positivity)
  have hQ : 0 < Q := by unfold Q; positivity
  refine ⟨hQ, ?_⟩
  intro B hB
  rcases B.eq_empty_or_nonempty with hempty | hne
  · subst B
    refine ⟨fun _ => ⟨0, hQ⟩, ?_⟩
    intro c
    apply (dissociated_iff_no_ternary _).mpr
    intro S hS _ _ _
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨ha, _⟩ := hS hx
    exact Finset.notMem_empty x ha
  · let P : Params := ⟨δ, hδ0, hδ1, B, Finset.card_pos.mpr hne⟩
    obtain ⟨tab, hclean⟩ := clean_table P hB
    obtain ⟨χ, hχ⟩ := no_overflow_dissociated_coloring P tab hclean
    let colors : Color P ≃ Fin Q := Fintype.equivFinOfCardEq (colorCard P)
    refine ⟨fun x => colors (χ x), ?_⟩
    intro c
    refine color_class_dissociated (A := B) (Q := Q) (fun x => colors (χ x)) c ?_
    intro g hg hcol hsum
    exact hχ (colors.symm c) g hg (fun x hx => colors.eq_symm_apply.mpr (hcol x hx)) hsum

end

end Conjectures.Erdos.P774
