import Conjectures.Erdos.P408.Unit10
import Conjectures.Erdos.P408.Unit12
import Conjectures.Erdos.P408.Unit13
import Conjectures.Erdos.P408.Unit15
import Conjectures.Erdos.P408.Unit16
import Conjectures.Erdos.P408.Unit17
import Conjectures.Erdos.P408.Unit18
import Conjectures.Erdos.P408.Unit19
import Conjectures.Erdos.P408.Unit2
import Conjectures.Erdos.P408.Unit20
import Conjectures.Erdos.P408.Unit22
import Conjectures.Erdos.P408.Unit23
import Conjectures.Erdos.P408.Unit24
import Conjectures.Erdos.P408.Unit25
import Conjectures.Erdos.P408.Unit26
import Conjectures.Erdos.P408.Unit3
import Conjectures.Erdos.P408.Unit4
import Conjectures.Erdos.P408.Unit5
import Conjectures.Erdos.P408.Unit6
import Conjectures.Erdos.P408.Unit8
import Conjectures.Erdos.P408.Unit9
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.Int.Star
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.RingNF

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.P3High
open Erdos821.Blueprint.Graph hiding BirthAddress EdgeChoice GhostChoice MemoryHistory
  TransferChoice TransferMode absoluteMemoryEdgeKernel absoluteMemoryGhostKernel
  absoluteScaledMemoryGhostKernel deleteMemoryIndices distinctMemoryExpression
  edgeChoiceCoefficient edgeChoiceValid edgeDelta edgeForward edgeSymmetryFactor freshBigFactor
  ghostBirthCount ghostChoiceValid ghostChoiceWeight ghostReversalFactor memoryEdgeKernel
  memoryEntry memoryGhostKernel permuteActive rawEdgeValid rawEdgeWeight retrievedIndices
  smallDamping smallOmega smallTargetFactor storedMemory transferModeAccept translateMemory
  translateParticle translateSmallResidues zeroBirthBatch zeroMemoryIndices
open Erdos821.S2Core Erdos821.P3Lowrank
open scoped Erdos821.P3Lowrank
variable {F: FixedData} {P: PrimeGroups}
theorem gtValAt_relabel_self {M B: ℕ} {s: P.MemoryState M} (g: P.BigGroup) (h: Fin B)
    (p : P.Prime g.val) (tr : GT P s B) (hh : h.val < (tr g).2.1.val) :
    gtValAt (gtRelabel g h p tr) (g, h) = p.val := by
  rw [gtValAt_eq]
  show valOf (gtRelabel g h p tr g) h = p.val
  rw [gtRelabel_apply_self]
  simp only [valOf, dite_eq_left hh, Function.update_self]
theorem gtValAt_relabel_ne {M B: ℕ} {s: P.MemoryState M} (g: P.BigGroup) (h: Fin B)
    (p : P.Prime g.val) (tr : GT P s B) (x : P.BigGroup × Fin B) (hx : x ≠ (g, h)) :
    gtValAt (gtRelabel g h p tr) x = gtValAt tr x := by
  rcases x with ⟨g', h'⟩
  rw [gtValAt_eq, gtValAt_eq]
  show valOf (gtRelabel g h p tr g') h' = valOf (tr g') h'
  by_cases hg : g' = g
  · subst hg
    have hh' : h' ≠ h := fun he => hx (by rw [he])
    rw [gtRelabel_apply_self]
    unfold valOf
    by_cases hb : h'.val < (tr g').2.1.val
    · simp only [dite_eq_left hb]
      by_cases hh : h.val < (tr g').2.1.val
      · simp only [dite_eq_left hh]
        rw [Function.update_of_ne]
        intro he
        apply hh'
        exact Fin.ext (Fin.mk.inj he)
      · simp only [dite_eq_right hh]
    · simp only [dite_eq_right hb]
  · rw [gtRelabel_apply_ne g h p tr g' hg]
theorem gtRelabel_relabel {M B: ℕ} {s: P.MemoryState M} (g: P.BigGroup) (h: Fin B)
    (p q : P.Prime g.val) (tr : GT P s B) :
    gtRelabel g h p (gtRelabel g h q tr) = gtRelabel g h p tr := by
  funext g'
  by_cases hg : g' = g
  · subst hg
    rw [gtRelabel_apply_self, gtRelabel_apply_self, gtRelabel_apply_self]
    by_cases hh : h.val < (tr g').2.1.val
    · simp only [dite_eq_left hh, Function.update_idem]
    · simp only [dite_eq_right hh]
  · rw [gtRelabel_apply_ne g h p _ g' hg, gtRelabel_apply_ne g h q _ g' hg,
      gtRelabel_apply_ne g h p _ g' hg]
theorem gtRelabel_eq_self {M B: ℕ} {s: P.MemoryState M} (g: P.BigGroup) (h: Fin B)
    (tr : GT P s B) (hh : h.val < (tr g).2.1.val) :
    gtRelabel g h ((tr g).2.2 ⟨h.val, hh⟩) tr = tr := by
  funext g'
  by_cases hg : g' = g
  · subst hg
    rw [gtRelabel_apply_self]
    simp only [dite_eq_left hh, Function.update_eq_self]
  · rw [gtRelabel_apply_ne g h _ tr g' hg]
theorem prod_update_scale {ι: Type*} [Fintype ι] [DecidableEq ι] (f: ι → ℝ) (x: ι)
    (a c d : ℝ) (h : a * c = f x * d) :
    (∏ y, Function.update f x a y) * c = (∏ y, f y) * d := by
  rw [Finset.prod_update_of_mem (Finset.mem_univ x),
    Finset.prod_eq_mul_prod_sdiff_singleton x f (fun hx => (hx (Finset.mem_univ x)).elim)]
  calc a * (∏ y ∈ Finset.univ \ {x}, f y) * c = (a * c) * ∏ y ∈ Finset.univ \ {x}, f y := by
        ring
    _ = _ := by rw [h]; ring
theorem gtWeight_relabel (F: FixedData) (n: ℕ) (rho: ℝ) (i: Fin (n + 1)) {M B: ℕ}
    {s : P.MemoryState M} (g : P.BigGroup) (h : Fin B) (p : P.Prime g.val) (tr : GT P s B)
    (hh : h.val < (tr g).2.1.val) :
    gtWeight F n rho i (gtRelabel g h p tr) * tiltedMu F P n g.val ((tr g).2.2 ⟨h.val, hh⟩) =
      gtWeight F n rho i tr * tiltedMu F P n g.val p := by
  unfold gtWeight
  have hpt : (fun g' => gtGroupWeight F n rho i s g' (gtRelabel g h p tr g')) =
      Function.update (fun g' => gtGroupWeight F n rho i s g' (tr g')) g
        (gtGroupWeight F n rho i s g (gtRelabel g h p tr g)) := by
    funext g'
    by_cases hg : g' = g
    · subst hg
      rw [Function.update_self]
    · rw [Function.update_of_ne hg, gtRelabel_apply_ne g h p tr g' hg]
  rw [show (∏ g', gtGroupWeight F n rho i s g' (gtRelabel g h p tr g')) =
    ∏ g', (fun g' => gtGroupWeight F n rho i s g' (gtRelabel g h p tr g')) g' from rfl, hpt]
  apply prod_update_scale
  rw [gtRelabel_apply_self]
  unfold gtGroupWeight
  simp only [dite_eq_left hh]
  have hin : (fun h' => tiltedMu F P n g.val (Function.update (tr g).2.2 ⟨h.val, hh⟩ p h')) =
      Function.update (fun h' => tiltedMu F P n g.val ((tr g).2.2 h')) ⟨h.val, hh⟩
        (tiltedMu F P n g.val p) := by
    funext h'
    by_cases he : h' = ⟨h.val, hh⟩
    · subst he
      rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne he, Function.update_of_ne he]
  have key := prod_update_scale (fun h' => tiltedMu F P n g.val ((tr g).2.2 h')) ⟨h.val, hh⟩
    (tiltedMu F P n g.val p) (tiltedMu F P n g.val ((tr g).2.2 ⟨h.val, hh⟩))
    (tiltedMu F P n g.val p) (mul_comm _ _)
  rw [← hin] at key
  calc _ = ((-eta F n i / rho) ^ (tr g).1.card *
        (visitQ F.q n i / rho ^ (2 : ℕ)) ^ ((zeroMemoryIndices (s.2.2 g)).card - (tr g).1.card) *
        (((tr g).2.1.val.factorial : ℝ))⁻¹ *
        (-eta F n i * P.V g.val / rho) ^ (tr g).2.1.val) *
        ((∏ h', tiltedMu F P n g.val (Function.update (tr g).2.2 ⟨h.val, hh⟩ p h')) *
          tiltedMu F P n g.val ((tr g).2.2 ⟨h.val, hh⟩)) := by ring
    _ = _ := by rw [key]; ring
def gtTerm (F: FixedData) (n: ℕ) (rho: ℝ) (i: Fin (n + 1)) {M B: ℕ} (v: ℝ)
    (s : P.MemoryState M) (tr : GT P s B) : ℝ :=
  if gtValid tr ∧ P.memorySize (gtTarget s tr) ≤ B then
    |gtWeight F n rho i tr| * P.memoryWeight v (gtTarget s tr) else 0
theorem gtTerm_nonneg (F: FixedData) (n: ℕ) (rho: ℝ) (i: Fin (n + 1)) {M B: ℕ} (v: ℝ)
    (hv : 0 ≤ v) (s : P.MemoryState M) (tr : GT P s B) : 0 ≤ gtTerm F n rho i v s tr := by
  unfold gtTerm
  split_ifs
  · exact mul_nonneg (abs_nonneg _) (pow_nonneg hv _)
  · exact le_rfl
theorem ghost_single (F: FixedData) (n: ℕ) (rho: ℝ) (i: Fin (n + 1)) {M B: ℕ} (v: ℝ)
    (hv : 0 ≤ v)
    (hμ : ∀ (g : P.BigGroup) (p : P.Prime g.val), 0 < tiltedMu F P n g.val p)
    (hmass1 : ∀ g : P.BigGroup, 1 ≤ ∑ p : P.Prime g.val, tiltedMu F P n g.val p)
    (s : P.MemoryState M) (Q : GT P s B → Prop) (x : P.BigGroup × Fin B)
    (hQ : ∀ p tr, Q (gtRelabel x.1 x.2 p tr) ↔ Q tr) (vx : ℕ) :
    ∑ tr : GT P s B, (if Q tr ∧ (x.2.val < (tr x.1).2.1.val ∧ gtValAt tr x = vx)
        then gtTerm F n rho i v s tr else 0) ≤
      muHat F P n x.1 vx * ∑ tr : GT P s B, (if Q tr then gtTerm F n rho i v s tr else 0) := by
  rcases x with ⟨g, h⟩
  dsimp only at hQ ⊢
  have hf0 := gtTerm_nonneg F n rho i v hv s (B := B)
  have hR0 : 0 ≤ ∑ tr : GT P s B, (if Q tr then gtTerm F n rho i v s tr else 0) :=
    Finset.sum_nonneg fun tr _ => by
      split_ifs
      · exact hf0 tr
      · exact le_rfl
  have hRHS0 := mul_nonneg (muHat_nonneg F P n hμ g vx) hR0
  by_cases hvx : vx ∈ P.primes g.val
  swap
  · have hz : ∀ tr : GT P s B, ¬ (Q tr ∧ (h.val < (tr g).2.1.val ∧ gtValAt tr (g, h) = vx)) := by
      rintro tr ⟨-, hb, he⟩
      apply hvx
      rw [← he]
      unfold gtValAt
      rw [dite_eq_left hb]
      exact ((tr g).2.2 _).property
    rw [Finset.sum_eq_zero fun tr _ => ite_eq_right (hz tr)]
    exact hRHS0
  let α : P.Prime g.val := ⟨vx, hvx⟩
  have hmu : muHat F P n g vx = tiltedMu F P n g.val α := muHat_of_mem F P n g α
  let T := Finset.univ.filter (fun tr : GT P s B => Q tr ∧
    (gtValid tr ∧ P.memorySize (gtTarget s tr) ≤ B) ∧
      (h.val < (tr g).2.1.val ∧ gtValAt tr (g, h) = vx))
  let S := Finset.univ.filter Q
  have hlab : ∀ tr : GT P s B, ∀ hb : h.val < (tr g).2.1.val, gtValAt tr (g, h) = vx →
      (tr g).2.2 ⟨h.val, hb⟩ = α := by
    intro tr hb he
    apply Subtype.ext
    unfold gtValAt at he
    rw [dite_eq_left hb] at he
    exact he
  have hLHS : (∑ tr : GT P s B, (if Q tr ∧ (h.val < (tr g).2.1.val ∧ gtValAt tr (g, h) = vx)
      then gtTerm F n rho i v s tr else 0)) = ∑ tr ∈ T, gtTerm F n rho i v s tr := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro tr _
    by_cases hvb : gtValid tr ∧ P.memorySize (gtTarget s tr) ≤ B
    · by_cases hc : Q tr ∧ (h.val < (tr g).2.1.val ∧ gtValAt tr (g, h) = vx)
      · rw [ite_eq_left hc, ite_eq_left ⟨hc.1, hvb, hc.2⟩]
      · rw [ite_eq_right hc, ite_eq_right (fun h' => hc ⟨h'.1, h'.2.2⟩)]
    · have hz : gtTerm F n rho i v s tr = 0 := by unfold gtTerm; rw [ite_eq_right hvb]
      rw [hz]
      split_ifs <;> rfl
  have hS : (∑ tr : GT P s B, (if Q tr then gtTerm F n rho i v s tr else 0)) =
      ∑ tr ∈ S, gtTerm F n rho i v s tr := (Finset.sum_filter _ _).symm
  have key := relabel_sum_le (gtTerm F n rho i v s) T S Finset.univ
    (fun tr p => gtRelabel g h p tr) (tiltedMu F P n g.val) (tiltedMu F P n g.val α) 1
    (fun tr _ => hf0 tr) (fun tr _ => hf0 tr) (hμ _ _).le one_pos (hmass1 g)
    (by
      intro tr htr p _
      rw [Finset.mem_filter] at htr ⊢
      exact ⟨Finset.mem_univ _, (hQ p tr).mpr htr.2.1⟩)
    (by
      intro tr1 htr1 p1 _ tr2 htr2 p2 _ he
      obtain ⟨-, -, -, hb1, hv1⟩ := Finset.mem_filter.1 htr1
      obtain ⟨-, -, -, hb2, hv2⟩ := Finset.mem_filter.1 htr2
      have hp : p1 = p2 := by
        have h3 : gtValAt (gtRelabel g h p1 tr1) (g, h) = gtValAt (gtRelabel g h p2 tr2) (g, h) :=
          congrArg (fun tr => gtValAt tr (g, h)) he
        rw [gtValAt_relabel_self g h p1 tr1 hb1, gtValAt_relabel_self g h p2 tr2 hb2] at h3
        exact Subtype.ext h3
      refine ⟨?_, hp⟩
      have hα1 := hlab tr1 hb1 hv1
      have hα2 := hlab tr2 hb2 hv2
      calc tr1 = gtRelabel g h ((tr1 g).2.2 ⟨h.val, hb1⟩) tr1 := (gtRelabel_eq_self g h tr1 hb1).symm
        _ = gtRelabel g h α tr1 := by rw [hα1]
        _ = gtRelabel g h α (gtRelabel g h p1 tr1) := (gtRelabel_relabel g h α p1 tr1).symm
        _ = gtRelabel g h α (gtRelabel g h p2 tr2) := by rw [he]
        _ = gtRelabel g h α tr2 := gtRelabel_relabel g h α p2 tr2
        _ = gtRelabel g h ((tr2 g).2.2 ⟨h.val, hb2⟩) tr2 := by rw [hα2]
        _ = tr2 := gtRelabel_eq_self g h tr2 hb2)
    (by
      intro tr htr p _
      obtain ⟨-, -, hvb, hb, hv⟩ := Finset.mem_filter.1 htr
      have hα := hlab tr hb hv
      have hvb' : gtValid (gtRelabel g h p tr) ∧
          P.memorySize (gtTarget s (gtRelabel g h p tr)) ≤ B :=
        ⟨(gtValid_relabel g h p tr).mpr hvb.1, by rw [memorySize_gtTarget_relabel]; exact hvb.2⟩
      have hW := gtWeight_relabel F n rho i g h p tr hb
      have hW' := congrArg abs hW
      rw [abs_mul, abs_mul, abs_of_pos (hμ _ _), abs_of_pos (hμ _ _), hα] at hW'
      have hw : P.memoryWeight v (gtTarget s (gtRelabel g h p tr)) =
          P.memoryWeight v (gtTarget s tr) := by
        unfold PrimeGroups.memoryWeight
        rw [memorySize_gtTarget_relabel]
      unfold gtTerm
      rw [ite_eq_left hvb, ite_eq_left hvb', hw]
      calc |gtWeight F n rho i tr| * P.memoryWeight v (gtTarget s tr) * tiltedMu F P n g.val p
          = (|gtWeight F n rho i tr| * tiltedMu F P n g.val p) *
              P.memoryWeight v (gtTarget s tr) := by ring
        _ = _ := by rw [← hW']; ring)
  rw [hLHS, hS, hmu]
  calc _ ≤ tiltedMu F P n g.val α / 1 * ∑ tr ∈ S, gtTerm F n rho i v s tr := key
    _ = _ := by ring
theorem ghost_slots (F: FixedData) (n: ℕ) (rho: ℝ) (i: Fin (n + 1)) {M B: ℕ} (v: ℝ)
    (hv : 0 ≤ v)
    (hμ : ∀ (g : P.BigGroup) (p : P.Prime g.val), 0 < tiltedMu F P n g.val p)
    (hmass1 : ∀ g : P.BigGroup, 1 ≤ ∑ p : P.Prime g.val, tiltedMu F P n g.val p)
    (s : P.MemoryState M) (vals : P.BigGroup × Fin B → ℕ) :
    ∀ Sl : Finset (P.BigGroup × Fin B),
    ∑ tr : GT P s B, (if ∀ x ∈ Sl, gtSlotCond vals tr x then gtTerm F n rho i v s tr else 0) ≤
      (∏ x ∈ Sl, muHat F P n x.1 (vals x)) * ∑ tr : GT P s B, gtTerm F n rho i v s tr := by
  intro Sl
  induction Sl using Finset.induction_on with
  | empty => simp
  | insert y S hy ih =>
      have hrw : ∀ tr : GT P s B,
          (if ∀ x ∈ insert y S, gtSlotCond vals tr x then gtTerm F n rho i v s tr else 0) =
          (if (∀ x ∈ S, gtSlotCond vals tr x) ∧
              (y.2.val < (tr y.1).2.1.val ∧ gtValAt tr y = vals y)
            then gtTerm F n rho i v s tr else 0) := by
        intro tr
        by_cases h1 : ∀ x ∈ insert y S, gtSlotCond vals tr x
        · rw [ite_eq_left h1, ite_eq_left ⟨fun x hx => h1 x (Finset.mem_insert_of_mem hx),
            h1 y (Finset.mem_insert_self y S)⟩]
        · rw [ite_eq_right h1, ite_eq_right]
          rintro ⟨h2, h3⟩
          apply h1
          intro x hx
          rcases Finset.mem_insert.1 hx with rfl | hx
          · exact h3
          · exact h2 x hx
      rw [Finset.sum_congr rfl (fun tr _ => hrw tr)]
      have hQ : ∀ (p : P.Prime y.1.val) (tr : GT P s B),
          (∀ x ∈ S, gtSlotCond vals (gtRelabel y.1 y.2 p tr) x) ↔
            (∀ x ∈ S, gtSlotCond vals tr x) := by
        intro p tr
        have hx : ∀ x ∈ S, gtSlotCond vals (gtRelabel y.1 y.2 p tr) x ↔ gtSlotCond vals tr x := by
          intro x hxS
          have hne : x ≠ (y.1, y.2) := by
            rw [Prod.mk.eta]
            rintro rfl
            exact hy hxS
          unfold gtSlotCond
          rw [gtRelabel_batch, gtValAt_relabel_ne _ _ _ _ x hne]
        exact ⟨fun h x hxS => (hx x hxS).mp (h x hxS), fun h x hxS => (hx x hxS).mpr (h x hxS)⟩
      have hstep := ghost_single F n rho i v hv hμ hmass1 s
        (fun tr => ∀ x ∈ S, gtSlotCond vals tr x) y hQ (vals y)
      have hm0 : 0 ≤ muHat F P n y.1 (vals y) := muHat_nonneg F P n hμ _ _
      calc _ ≤ muHat F P n y.1 (vals y) * ∑ tr : GT P s B,
              (if ∀ x ∈ S, gtSlotCond vals tr x then gtTerm F n rho i v s tr else 0) := by
            convert hstep
        _ ≤ muHat F P n y.1 (vals y) * ((∏ x ∈ S, muHat F P n x.1 (vals x)) *
              ∑ tr : GT P s B, gtTerm F n rho i v s tr) :=
            mul_le_mul_of_nonneg_left ih hm0
        _ = _ := by rw [Finset.prod_insert hy]; ring
theorem gtTarget_enc {M B: ℕ} (s t: P.MemoryState M) (ht: P.memorySize t ≤ B)
    (c : GhostChoice s t) (hsd : s.1 = t.1 ∧ s.2.1 = t.2.1) (hc : ghostChoiceValid c) :
    gtTarget s (gtEnc s t ht c) = t :=
  Prod.ext hsd.1 (Prod.ext hsd.2 (funext fun g => (hc g).2))
theorem gtTerm_enc (F: FixedData) (n: ℕ) (rho: ℝ) (i: Fin (n + 1)) {M B: ℕ} (v: ℝ)
    (s t : P.MemoryState M) (ht : P.memorySize t ≤ B)
    (c : GhostChoice s t) (hsd : s.1 = t.1 ∧ s.2.1 = t.2.1) (hc : ghostChoiceValid c) :
    gtTerm F n rho i v s (gtEnc s t ht c) = |ghostChoiceWeight F n rho i c| * P.memoryWeight v t := by
  have htg := gtTarget_enc s t ht c hsd hc
  unfold gtTerm
  rw [ite_eq_left ⟨fun g => (hc g).1, by rw [htg]; exact ht⟩, htg]
  rfl
theorem ghost_row_constrained (F: FixedData) (J n: ℕ) (rho: ℝ) (i: Fin (n + 1)) (B: ℕ)
    (v : ℝ) (hv : 0 ≤ v)
    (hμ : ∀ (g : P.BigGroup) (p : P.Prime g.val), 0 < tiltedMu F P n g.val p)
    (hmass1 : ∀ g : P.BigGroup, 1 ≤ ∑ p : P.Prime g.val, tiltedMu F P n g.val p)
    (Sl : Finset (P.BigGroup × Fin B)) (vals : P.BigGroup × Fin B → ℕ)
    (s : P.MemoryState (J + F.ell)) :
    ∑ t : BoundedMemoryState P (J + F.ell) B,
        ghostK F J n rho i (ghostMult Sl vals) s t.val * P.memoryWeight v t.val ≤
      (∏ x ∈ Sl, muHat F P n x.1 (vals x)) * ∑ t : BoundedMemoryState P (J + F.ell) B,
        absoluteScaledMemoryGhostKernel F J n rho 1 i s t.val * P.memoryWeight v t.val := by
  let mult : GT P s B → ℝ := fun tr => if ∀ x ∈ Sl, gtSlotCond vals tr x then 1 else 0
  have step1 : ∀ t : BoundedMemoryState P (J + F.ell) B,
      ghostK F J n rho i (ghostMult Sl vals) s t.val * P.memoryWeight v t.val =
        ∑ c : GhostChoice s t.val,
          (if (s.1 = t.val.1 ∧ s.2.1 = t.val.2.1) ∧ ghostChoiceValid c then
            gtTerm F n rho i v s (gtEnc s t.val t.property c) *
              mult (gtEnc s t.val t.property c) else 0) := by
    intro t
    unfold ghostK
    by_cases hsd : s.1 = t.val.1 ∧ s.2.1 = t.val.2.1
    · rw [ite_eq_left hsd, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro c _
      by_cases hc : ghostChoiceValid c
      · rw [ite_eq_left hc, ite_eq_left ⟨hsd, hc⟩, gtTerm_enc F n rho i v s t.val t.property c hsd hc]
        unfold ghostMult
        by_cases hS : ∀ x ∈ Sl, ghostSlotCond vals c x
        · have hS' : ∀ x ∈ Sl, gtSlotCond vals (gtEnc s t.val t.property c) x := hS
          simp only [mult, ite_eq_left hS, ite_eq_left hS']
          ring
        · have hS' : ¬ ∀ x ∈ Sl, gtSlotCond vals (gtEnc s t.val t.property c) x := hS
          simp only [mult, ite_eq_right hS, ite_eq_right hS']
          ring
      · rw [ite_eq_right hc, ite_eq_right (fun h => hc h.2), zero_mul]
    · rw [ite_eq_right hsd, zero_mul]
      symm
      apply Finset.sum_eq_zero
      intro c _
      rw [ite_eq_right (fun h => hsd h.1)]
  have step6 : ∀ t : BoundedMemoryState P (J + F.ell) B,
      absoluteScaledMemoryGhostKernel F J n rho 1 i s t.val * P.memoryWeight v t.val =
        ∑ c : GhostChoice s t.val,
          (if (s.1 = t.val.1 ∧ s.2.1 = t.val.2.1) ∧ ghostChoiceValid c then
            gtTerm F n rho i v s (gtEnc s t.val t.property c) else 0) := by
    intro t
    unfold absoluteScaledMemoryGhostKernel
    by_cases hsd : s.1 = t.val.1 ∧ s.2.1 = t.val.2.1
    · rw [ite_eq_left hsd, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro c _
      by_cases hc : ghostChoiceValid c
      · rw [ite_eq_left hc, ite_eq_left ⟨hsd, hc⟩, gtTerm_enc F n rho i v s t.val t.property c hsd hc,
          one_pow, mul_one]
      · rw [ite_eq_right hc, ite_eq_right (fun h => hc h.2), zero_mul]
    · rw [ite_eq_right hsd, zero_mul]
      symm
      apply Finset.sum_eq_zero
      intro c _
      rw [ite_eq_right (fun h => hsd h.1)]
  have hT0 := gtTerm_nonneg F n rho i v hv s (B := B)
  calc ∑ t : BoundedMemoryState P (J + F.ell) B,
        ghostK F J n rho i (ghostMult Sl vals) s t.val * P.memoryWeight v t.val
      = ∑ tr : GT P s B, (if gtValid tr ∧ P.memorySize (gtTarget s tr) ≤ B then
          gtTerm F n rho i v s tr * mult tr else 0) := by
        rw [Finset.sum_congr rfl (fun t _ => step1 t)]
        exact ghost_transfer s (fun tr => gtTerm F n rho i v s tr * mult tr)
    _ = ∑ tr : GT P s B,
          (if ∀ x ∈ Sl, gtSlotCond vals tr x then gtTerm F n rho i v s tr else 0) := by
        apply Finset.sum_congr rfl
        intro tr _
        by_cases hvb : gtValid tr ∧ P.memorySize (gtTarget s tr) ≤ B
        · rw [ite_eq_left hvb]
          by_cases hS : ∀ x ∈ Sl, gtSlotCond vals tr x
          · simp only [mult, ite_eq_left hS, mul_one]
          · simp only [mult, ite_eq_right hS, mul_zero]
        · have hz : gtTerm F n rho i v s tr = 0 := by unfold gtTerm; rw [ite_eq_right hvb]
          rw [ite_eq_right hvb, hz]
          split_ifs <;> rfl
    _ ≤ (∏ x ∈ Sl, muHat F P n x.1 (vals x)) * ∑ tr : GT P s B, gtTerm F n rho i v s tr :=
        ghost_slots F n rho i v hv hμ hmass1 s vals Sl
    _ = _ := by
        congr 1
        rw [Finset.sum_congr rfl (fun t _ => step6 t), ghost_transfer s (gtTerm F n rho i v s)]
        apply Finset.sum_congr rfl
        intro tr _
        by_cases hvb : gtValid tr ∧ P.memorySize (gtTarget s tr) ≤ B
        · rw [ite_eq_left hvb]
        · have hz : gtTerm F n rho i v s tr = 0 := by unfold gtTerm; rw [ite_eq_right hvb]
          rw [ite_eq_right hvb, hz]
end Erdos821.P3High
end
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.P3High
open Erdos821.Blueprint.Graph hiding BirthAddress EdgeChoice GhostChoice MemoryHistory
  TransferChoice TransferMode absoluteMemoryEdgeKernel absoluteMemoryGhostKernel
  absoluteScaledMemoryGhostKernel deleteMemoryIndices distinctMemoryExpression
  edgeChoiceCoefficient edgeChoiceValid edgeDelta edgeForward edgeSymmetryFactor freshBigFactor
  ghostBirthCount ghostChoiceValid ghostChoiceWeight ghostReversalFactor memoryEdgeKernel
  memoryEntry memoryGhostKernel permuteActive rawEdgeValid rawEdgeWeight retrievedIndices
  smallDamping smallOmega smallTargetFactor storedMemory transferModeAccept translateMemory
  translateParticle translateSmallResidues zeroBirthBatch zeroMemoryIndices
open Erdos821.S2Core Erdos821.P3Lowrank
open scoped Erdos821.P3Lowrank
variable {F: FixedData} {P: PrimeGroups}
theorem smallPhysical_relabel {M: ℕ} (y: P.SmallResidues) (a: P.Labels M) (g: P.BigGroup)
    (h : Fin M) (p : P.Prime g.val) :
    P.smallPhysical y (relabelLabels a g h p) ↔ P.smallPhysical y a := by
  unfold PrimeGroups.smallPhysical
  apply forall_congr'
  intro g'
  have hne : g'.val ≠ g.val := by
    intro he
    have h1' := g'.property
    have h2' := g.property
    rw [he] at h1'
    rw [h1'] at h2'
    exact Bool.false_ne_true h2'
  rw [relabelLabels_ne_group a g h p g'.val hne]
theorem tilted_prod_relabel_all (F: FixedData) (n: ℕ) {M: ℕ} (a: P.Labels M)
    (g : P.BigGroup) (h : Fin M) (p : P.Prime g.val) :
    (∏ g' : P.BigGroup, ∏ i : Fin M, tiltedMu F P n g'.val (relabelLabels a g h p g'.val i)) *
      tiltedMu F P n g.val (a g.val h) =
    (∏ g' : P.BigGroup, ∏ i : Fin M, tiltedMu F P n g'.val (a g'.val i)) *
      tiltedMu F P n g.val p := by
  let f : P.BigGroup × Fin M → ℝ := fun x => tiltedMu F P n x.1.val (a x.1.val x.2)
  have hpt : (fun x : P.BigGroup × Fin M =>
      tiltedMu F P n x.1.val (relabelLabels a g h p x.1.val x.2)) =
      Function.update f (g, h) (tiltedMu F P n g.val p) := by
    funext x
    by_cases hx : x = (g, h)
    · subst hx
      simp only [Function.update_self, relabelLabels_self]
    · rw [Function.update_of_ne hx]
      rcases x with ⟨g', i⟩
      simp only [f]
      rw [relabelLabels_of_ne a g h p g' i hx]
  have key := prod_update_mul f (g, h) (tiltedMu F P n g.val p)
  rw [← hpt] at key
  rw [Fintype.prod_prod_type, Fintype.prod_prod_type] at key
  exact key
theorem memoryMass_relabel (F: FixedData) (J n: ℕ) (z: P.MemoryState (J + F.ell))
    (g : P.BigGroup) (h : Fin (J + F.ell)) (p : P.Prime g.val) :
    P.memoryMass F J n (relabelState g h p z) * tiltedMu F P n g.val (z.2.1 g.val h) =
      P.memoryMass F J n z * tiltedMu F P n g.val p := by
  have hiff : P.smallPhysical (relabelState g h p z).1 (relabelState g h p z).2.1 ↔
      P.smallPhysical z.1 z.2.1 := smallPhysical_relabel z.1 z.2.1 g h p
  unfold PrimeGroups.memoryMass
  split_ifs with h1 h2 h2
  · simp only [relabelState]
    have key := tilted_prod_relabel_all F n z.2.1 g h p
    calc (Fintype.card P.SmallResidues : ℝ)⁻¹ *
          (∏ g : P.SmallGroup, (P.V g.val) ^ (-(J + F.ell : ℕ) : ℤ)) *
          (∏ g' : P.BigGroup, ∏ i, tiltedMu F P n g'.val (relabelLabels z.2.1 g h p g'.val i)) *
          (∏ g : P.BigGroup, P.groupMemoryMass F n g.val (z.2.2 g)) *
          tiltedMu F P n g.val (z.2.1 g.val h)
        = ((∏ g' : P.BigGroup, ∏ i, tiltedMu F P n g'.val (relabelLabels z.2.1 g h p g'.val i)) *
            tiltedMu F P n g.val (z.2.1 g.val h)) *
          ((Fintype.card P.SmallResidues : ℝ)⁻¹ *
            (∏ g : P.SmallGroup, (P.V g.val) ^ (-(J + F.ell : ℕ) : ℤ)) *
            (∏ g : P.BigGroup, P.groupMemoryMass F n g.val (z.2.2 g))) := by ring
      _ = _ := by rw [key]; ring
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h2) h1
  · rw [zero_mul, zero_mul]
def initTerm (F: FixedData) (J n: ℕ) (z: P.MemoryState (J + F.ell)): ℝ :=
  if ∀ g, z.2.2 g = 0 then |P.memoryMass F J n z| else 0
theorem initTerm_nonneg (F: FixedData) (J n: ℕ) (z: P.MemoryState (J + F.ell)) :
    0 ≤ initTerm F J n z := by
  unfold initTerm
  split_ifs
  · exact abs_nonneg _
  · exact le_rfl
theorem init_single (F: FixedData) (J n B: ℕ)
    (hμ : ∀ (g : P.BigGroup) (p : P.Prime g.val), 0 < tiltedMu F P n g.val p)
    (hmass1 : ∀ g : P.BigGroup, 1 ≤ ∑ p : P.Prime g.val, tiltedMu F P n g.val p)
    (Q : P.MemoryState (J + F.ell) → Prop) (x : P.BigGroup × Fin (J + F.ell))
    (hQ : ∀ p z, Q (relabelState x.1 x.2 p z) ↔ Q z) (vx : ℕ) :
    ∑ z : BoundedMemoryState P (J + F.ell) B,
        (if Q z.val ∧ (z.val.2.1 x.1.val x.2).val = vx then initTerm F J n z.val else 0) ≤
      muHat F P n x.1 vx * ∑ z : BoundedMemoryState P (J + F.ell) B,
        (if Q z.val then initTerm F J n z.val else 0) := by
  rcases x with ⟨g, h⟩
  dsimp only at hQ ⊢
  have hf0 : ∀ z : BoundedMemoryState P (J + F.ell) B, 0 ≤ initTerm F J n z.val :=
    fun z => initTerm_nonneg F J n z.val
  have hR0 : 0 ≤ ∑ z : BoundedMemoryState P (J + F.ell) B,
      (if Q z.val then initTerm F J n z.val else 0) :=
    Finset.sum_nonneg fun z _ => by
      split_ifs
      · exact hf0 z
      · exact le_rfl
  have hRHS0 := mul_nonneg (muHat_nonneg F P n hμ g vx) hR0
  by_cases hvx : vx ∈ P.primes g.val
  swap
  · have hz : ∀ z : BoundedMemoryState P (J + F.ell) B,
        ¬ (Q z.val ∧ (z.val.2.1 g.val h).val = vx) := by
      rintro z ⟨-, he⟩
      exact hvx (he ▸ (z.val.2.1 g.val h).property)
    rw [Finset.sum_eq_zero fun z _ => ite_eq_right (hz z)]
    exact hRHS0
  let α : P.Prime g.val := ⟨vx, hvx⟩
  have hmu : muHat F P n g vx = tiltedMu F P n g.val α := muHat_of_mem F P n g α
  let T := Finset.univ.filter (fun z : BoundedMemoryState P (J + F.ell) B =>
    Q z.val ∧ z.val.2.1 g.val h = α)
  let S := Finset.univ.filter (fun z : BoundedMemoryState P (J + F.ell) B => Q z.val)
  have hLHS : (∑ z : BoundedMemoryState P (J + F.ell) B,
      (if Q z.val ∧ (z.val.2.1 g.val h).val = vx then initTerm F J n z.val else 0)) =
      ∑ z ∈ T, initTerm F J n z.val := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro z _
    by_cases hc : Q z.val ∧ z.val.2.1 g.val h = α
    · rw [ite_eq_left ⟨hc.1, congrArg Subtype.val hc.2⟩, ite_eq_left hc]
    · rw [ite_eq_right (fun h' => hc ⟨h'.1, Subtype.ext h'.2⟩), ite_eq_right hc]
  have hS : (∑ z : BoundedMemoryState P (J + F.ell) B,
      (if Q z.val then initTerm F J n z.val else 0)) = ∑ z ∈ S, initTerm F J n z.val :=
    (Finset.sum_filter _ _).symm
  have key := relabel_sum_le (fun z : BoundedMemoryState P (J + F.ell) B => initTerm F J n z.val)
    T S Finset.univ (fun z p => relabelB g h p z) (tiltedMu F P n g.val)
    (tiltedMu F P n g.val α) 1
    (fun z _ => hf0 z) (fun z _ => hf0 z) (hμ _ _).le one_pos (hmass1 g)
    (by
      intro z hz p _
      rw [Finset.mem_filter] at hz ⊢
      exact ⟨Finset.mem_univ _, (hQ p z.val).mpr hz.2.1⟩)
    (by
      intro z1 hz1 p1 _ z2 hz2 p2 _ he
      have he' : relabelState g h p1 z1.val = relabelState g h p2 z2.val :=
        congrArg Subtype.val he
      have hp : p1 = p2 := by
        have h3 := congrArg (fun z : P.MemoryState (J + F.ell) => z.2.1 g.val h) he'
        change relabelLabels z1.val.2.1 g h p1 g.val h =
          relabelLabels z2.val.2.1 g h p2 g.val h at h3
        rwa [relabelLabels_self, relabelLabels_self] at h3
      refine ⟨?_, hp⟩
      apply Subtype.ext
      have h1 : z1.val.2.1 g.val h = α := (Finset.mem_filter.1 hz1).2.2
      have h2 : z2.val.2.1 g.val h = α := (Finset.mem_filter.1 hz2).2.2
      calc z1.val = relabelState g h α (relabelState g h p1 z1.val) := by
            rw [relabelState_relabel, ← h1, relabelState_eq_self]
        _ = relabelState g h α (relabelState g h p2 z2.val) := by rw [he']
        _ = z2.val := by rw [relabelState_relabel, ← h2, relabelState_eq_self])
    (by
      intro z hz p _
      have hlab : z.val.2.1 g.val h = α := (Finset.mem_filter.1 hz).2.2
      change initTerm F J n z.val * tiltedMu F P n g.val p =
        initTerm F J n (relabelState g h p z.val) * tiltedMu F P n g.val α
      unfold initTerm
      by_cases hem : ∀ g', z.val.2.2 g' = 0
      · have hem' : ∀ g', (relabelState g h p z.val).2.2 g' = 0 := hem
        rw [ite_eq_left hem, ite_eq_left hem']
        have hM := congrArg abs (memoryMass_relabel F J n z.val g h p)
        rw [abs_mul, abs_mul, abs_of_pos (hμ _ _), abs_of_pos (hμ _ _), hlab] at hM
        exact hM.symm
      · have hem' : ¬ ∀ g', (relabelState g h p z.val).2.2 g' = 0 := hem
        rw [ite_eq_right hem, ite_eq_right hem', zero_mul, zero_mul])
  rw [hLHS, hS, hmu]
  calc _ ≤ tiltedMu F P n g.val α / 1 * ∑ z ∈ S, initTerm F J n z.val := key
    _ = _ := by ring
theorem init_slots (F: FixedData) (J n B: ℕ)
    (hμ : ∀ (g : P.BigGroup) (p : P.Prime g.val), 0 < tiltedMu F P n g.val p)
    (hmass1 : ∀ g : P.BigGroup, 1 ≤ ∑ p : P.Prime g.val, tiltedMu F P n g.val p)
    (vals : P.BigGroup × Fin (J + F.ell) → ℕ) :
    ∀ Sl : Finset (P.BigGroup × Fin (J + F.ell)),
    ∑ z : BoundedMemoryState P (J + F.ell) B,
        (if ∀ x ∈ Sl, (z.val.2.1 x.1.val x.2).val = vals x then initTerm F J n z.val else 0) ≤
      (∏ x ∈ Sl, muHat F P n x.1 (vals x)) *
        ∑ z : BoundedMemoryState P (J + F.ell) B, initTerm F J n z.val := by
  intro Sl
  induction Sl using Finset.induction_on with
  | empty => simp
  | insert y S hy ih =>
      have hrw : ∀ z : BoundedMemoryState P (J + F.ell) B,
          (if ∀ x ∈ insert y S, (z.val.2.1 x.1.val x.2).val = vals x
            then initTerm F J n z.val else 0) =
          (if (∀ x ∈ S, (z.val.2.1 x.1.val x.2).val = vals x) ∧
              (z.val.2.1 y.1.val y.2).val = vals y
            then initTerm F J n z.val else 0) := by
        intro z
        by_cases h1 : ∀ x ∈ insert y S, (z.val.2.1 x.1.val x.2).val = vals x
        · rw [ite_eq_left h1, ite_eq_left ⟨fun x hx => h1 x (Finset.mem_insert_of_mem hx),
            h1 y (Finset.mem_insert_self y S)⟩]
        · rw [ite_eq_right h1, ite_eq_right]
          rintro ⟨h2, h3⟩
          apply h1
          intro x hx
          rcases Finset.mem_insert.1 hx with rfl | hx
          · exact h3
          · exact h2 x hx
      rw [Finset.sum_congr rfl (fun z _ => hrw z)]
      have hQ : ∀ (p : P.Prime y.1.val) (z : P.MemoryState (J + F.ell)),
          (∀ x ∈ S, ((relabelState y.1 y.2 p z).2.1 x.1.val x.2).val = vals x) ↔
            (∀ x ∈ S, (z.2.1 x.1.val x.2).val = vals x) := by
        intro p z
        have hx : ∀ x ∈ S, ((relabelState y.1 y.2 p z).2.1 x.1.val x.2).val = vals x ↔
            (z.2.1 x.1.val x.2).val = vals x := by
          intro x hxS
          have hne : (x.1, x.2) ≠ (y.1, y.2) := by
            rw [Prod.mk.eta, Prod.mk.eta]
            rintro rfl
            exact hy hxS
          change (relabelLabels z.2.1 y.1 y.2 p x.1.val x.2).val = vals x ↔ _
          rw [relabelLabels_of_ne _ y.1 y.2 p x.1 x.2 hne]
        exact ⟨fun h x hxS => (hx x hxS).mp (h x hxS), fun h x hxS => (hx x hxS).mpr (h x hxS)⟩
      have hstep := init_single F J n B hμ hmass1
        (fun z => ∀ x ∈ S, (z.2.1 x.1.val x.2).val = vals x) y hQ (vals y)
      have hm0 : 0 ≤ muHat F P n y.1 (vals y) := muHat_nonneg F P n hμ _ _
      calc _ ≤ muHat F P n y.1 (vals y) * ∑ z : BoundedMemoryState P (J + F.ell) B,
              (if ∀ x ∈ S, (z.val.2.1 x.1.val x.2).val = vals x
                then initTerm F J n z.val else 0) := by
            convert hstep
        _ ≤ muHat F P n y.1 (vals y) * ((∏ x ∈ S, muHat F P n x.1 (vals x)) *
              ∑ z : BoundedMemoryState P (J + F.ell) B, initTerm F J n z.val) :=
            mul_le_mul_of_nonneg_left ih hm0
        _ = _ := by rw [Finset.prod_insert hy]; ring
theorem initTerm_sum_le {J m: ℕ} (A: Model F P J m) (n B: ℕ) :
    ∑ z : BoundedMemoryState P (J + F.ell) B, initTerm F J n z.val ≤
      initialMemoryBoundaryMass A n := by
  let T := (Finset.univ.filter (fun s : BoundedMemoryState P (J + F.ell) B =>
    ∀ g, s.val.2.2 g = 0)).map (Function.Embedding.subtype _)
  calc ∑ z : BoundedMemoryState P (J + F.ell) B, initTerm F J n z.val
      = ∑ s ∈ Finset.univ.filter (fun s : BoundedMemoryState P (J + F.ell) B =>
          ∀ g, s.val.2.2 g = 0), |P.memoryMass F J n s.val| := by
        rw [Finset.sum_filter]
        rfl
    _ = ∑ x ∈ T, |P.memoryMass F J n x| := by
        simp only [T, Finset.sum_map, Function.Embedding.coe_subtype]
    _ ≤ _ := by
        apply Erdos821.P3Tail.start_sum_le A n T
        intro x hx
        simp only [T, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coe_subtype] at hx
        obtain ⟨s, hs, rfl⟩ := hx
        exact hs
end Erdos821.P3High
end
end

section
noncomputable section
namespace Erdos821.S2High
open Erdos821.Blueprint.Graph
def birthAddressGroup {P: PrimeGroups} {M n B: ℕ} :
    Erdos821.S2Core.BirthAddress P M n B → P.BigGroup
  | .inl (g, _) => g
  | .inr (.inl (_, g, _)) => g
  | .inr (.inr (_, g, _)) => g
theorem addressValue_mem_group {F: FixedData} {P: PrimeGroups} {J m n B: ℕ}
    {A : Model F P J m} (H : Erdos821.S2Core.MemoryHistory A n)
    (a : Erdos821.S2Core.BirthAddress P (J + F.ell) n B)
    (hperf : H.addressPerformed B a) :
    H.addressValue B a ∈ P.primes (birthAddressGroup a).val := by
  cases a with
  | inl gh =>
      rcases gh with ⟨g, h⟩
      exact (H.before 0).2.1 g.val h |>.property
  | inr tail =>
      cases tail with
      | inl igh =>
          rcases igh with ⟨i, g, h⟩
          exact ((permuteActive (H.edge i).2.1 (H.before i.succ)).2.1 g.val h).property
      | inr igh =>
          rcases igh with ⟨i, g, h⟩
          have hh : h.val < ((H.ghost i).2.1 g).val := hperf
          simp [Erdos821.S2Core.MemoryHistory.addressValue, hh, birthAddressGroup]
theorem big_groups_eq_of_common_prime {P: PrimeGroups} (g h: P.BigGroup) (p: ℕ)
    (hg : p ∈ P.primes g.val) (hh : p ∈ P.primes h.val) : g = h := by
  by_contra hne
  have hval : g.val ≠ h.val := by
    intro he
    apply hne
    exact Subtype.ext he
  exact (Finset.disjoint_left.mp (P.disjoint g.val h.val hval) hg) hh
end Erdos821.S2High
end
end

section
noncomputable section
open scoped BigOperators
namespace Erdos821.S2High
open Erdos821.Blueprint.Graph
def birthBlockPivot {a: ℕ} (B: Finset (Fin a)) (hB: B.Nonempty): Fin a :=
  Classical.choose hB
theorem birthBlockPivot_mem {a: ℕ} (B: Finset (Fin a)) (hB: B.Nonempty) :
    birthBlockPivot B hB ∈ B := Classical.choose_spec hB
end Erdos821.S2High
end
end

section
noncomputable section
namespace Erdos821.S2High
open Erdos821.Blueprint.Graph
variable {F: FixedData} {P: PrimeGroups} {J m n B: ℕ} {A: Model F P J m}
abbrev BirthAddressFin (P: PrimeGroups) (M n B: ℕ) :=
  Fin (Fintype.card (Erdos821.S2Core.BirthAddress P M n B))
def blockPivotIndex (pi: Finset (Finset (BirthAddressFin P (J + F.ell) n B)))
    (hpi : BirthCollection pi) (C : {C : Finset (BirthAddressFin P (J + F.ell) n B) // C ∈ pi}) :
    BirthAddressFin P (J + F.ell) n B :=
  birthBlockPivot C.val (Finset.card_pos.mp (by
    have hcard := hpi.1 C.val C.property
    omega))
def blockPivotGroup (pi: Finset (Finset (BirthAddressFin P (J + F.ell) n B)))
    (hpi : BirthCollection pi) (C : {C : Finset (BirthAddressFin P (J + F.ell) n B) // C ∈ pi}) :
    P.BigGroup :=
  birthAddressGroup ((Fintype.equivFin
    (Erdos821.S2Core.BirthAddress P (J + F.ell) n B)).symm (blockPivotIndex pi hpi C))
def PivotAssignment (pi: Finset (Finset (BirthAddressFin P (J + F.ell) n B)))
    (hpi : BirthCollection pi) :=
  (C : {C : Finset (BirthAddressFin P (J + F.ell) n B) // C ∈ pi}) →
    P.Prime (blockPivotGroup pi hpi C)
def PivotCompatible (H: Erdos821.S2Core.MemoryHistory A n)
    (pi : Finset (Finset (BirthAddressFin P (J + F.ell) n B)))
    (hpi : BirthCollection pi) (values : PivotAssignment pi hpi) : Prop :=
  ∀ C : {C : Finset (BirthAddressFin P (J + F.ell) n B) // C ∈ pi},
    ∀ j ∈ C.val,
      H.addressPerformed B ((Fintype.equivFin
        (Erdos821.S2Core.BirthAddress P (J + F.ell) n B)).symm j) ∧
      H.addressValue B ((Fintype.equivFin
        (Erdos821.S2Core.BirthAddress P (J + F.ell) n B)).symm j) = (values C).val
theorem birthEvent_iff_exists_pivotAssignment
    (H : Erdos821.S2Core.MemoryHistory A n)
    (pi : Finset (Finset (BirthAddressFin P (J + F.ell) n B)))
    (hpi : BirthCollection pi) :
    birthEvent (H.performedFin B) (H.valueFin B) pi ↔
      ∃ values : PivotAssignment pi hpi, PivotCompatible H pi hpi values := by
  classical
  constructor
  · intro he
    let values : PivotAssignment pi hpi := fun C =>
      ⟨H.valueFin B (blockPivotIndex pi hpi C), by
        have hpivotMem : blockPivotIndex pi hpi C ∈ C.val := by
          exact birthBlockPivot_mem _ _
        have hperf : blockPivotIndex pi hpi C ∈ H.performedFin B :=
          (he C.val C.property).1 hpivotMem
        have haddr : H.addressPerformed B ((Fintype.equivFin
            (Erdos821.S2Core.BirthAddress P (J + F.ell) n B)).symm
              (blockPivotIndex pi hpi C)) := by
          simpa [Erdos821.S2Core.MemoryHistory.performedFin] using hperf
        change H.addressValue B ((Fintype.equivFin
          (Erdos821.S2Core.BirthAddress P (J + F.ell) n B)).symm
            (blockPivotIndex pi hpi C)) ∈ P.primes (blockPivotGroup pi hpi C).val
        exact addressValue_mem_group H _ haddr⟩
    refine ⟨values, ?_⟩
    intro C j hj
    have hpivotMem : blockPivotIndex pi hpi C ∈ C.val := birthBlockPivot_mem _ _
    have hperf : j ∈ H.performedFin B := (he C.val C.property).1 hj
    have haddr : H.addressPerformed B ((Fintype.equivFin
        (Erdos821.S2Core.BirthAddress P (J + F.ell) n B)).symm j) := by
      simpa [Erdos821.S2Core.MemoryHistory.performedFin] using hperf
    have hEq : H.valueFin B j = H.valueFin B (blockPivotIndex pi hpi C) :=
      (he C.val C.property).2 j hj (blockPivotIndex pi hpi C) hpivotMem
    refine ⟨haddr, ?_⟩
    change H.valueFin B j = H.valueFin B (blockPivotIndex pi hpi C)
    exact hEq
  · rintro ⟨values, hv⟩
    intro C hC
    constructor
    · intro j hj
      simpa [Erdos821.S2Core.MemoryHistory.performedFin] using (hv ⟨C, hC⟩ j hj).1
    · intro i hi j hj
      have hiEq : H.valueFin B i = (values ⟨C, hC⟩).val := by
        simpa [Erdos821.S2Core.MemoryHistory.valueFin] using (hv ⟨C, hC⟩ i hi).2
      have hjEq : H.valueFin B j = (values ⟨C, hC⟩).val := by
        simpa [Erdos821.S2Core.MemoryHistory.valueFin] using (hv ⟨C, hC⟩ j hj).2
      exact hiEq.trans hjEq.symm
end Erdos821.S2High
end
end

section
noncomputable section
open scoped BigOperators
namespace Erdos821.S2High
open Erdos821.Blueprint.Graph
variable {F: FixedData} {P: PrimeGroups} {J m n B: ℕ} {A: Model F P J m}


abbrev PivotBlocks (pi: Finset (Finset (BirthAddressFin P (J + F.ell) n B))) := {C: Finset (BirthAddressFin P (J + F.ell) n B) // C ∈ pi}
def performedAddressSet (pi: Finset (Finset (BirthAddressFin P (J + F.ell) n B))): Finset (BirthAddressFin P (J + F.ell) n B) :=
  pi.biUnion id
def blockContaining (pi: Finset (Finset (BirthAddressFin P (J + F.ell) n B)))
    (j : (BirthAddressFin P (J + F.ell) n B)) (hj : j ∈ performedAddressSet pi) : PivotBlocks pi := by
  classical
  let h := Finset.mem_biUnion.mp hj
  exact ⟨Classical.choose h, (Classical.choose_spec h).1⟩
theorem blockContaining_mem (pi: Finset (Finset (BirthAddressFin P (J + F.ell) n B)))
    (j : (BirthAddressFin P (J + F.ell) n B)) (hj : j ∈ performedAddressSet pi) :
    j ∈ (blockContaining pi j hj).val := by
  classical
  exact (Classical.choose_spec (Finset.mem_biUnion.mp hj)).2
theorem blockContaining_eq (pi: Finset (Finset (BirthAddressFin P (J + F.ell) n B))) (hpi: BirthCollection pi)
    (j : (BirthAddressFin P (J + F.ell) n B)) (hj : j ∈ performedAddressSet pi)
    (C : Finset (BirthAddressFin P (J + F.ell) n B)) (hC : C ∈ pi) (hjC : j ∈ C) :
    blockContaining pi j hj = ⟨C, hC⟩ := by
  apply Subtype.ext
  by_contra hne
  have hdis := hpi.2 (blockContaining pi j hj).property hC hne
  exact (Finset.disjoint_left.mp hdis (blockContaining_mem pi j hj)) hjC
def pivotValueAtAddress (pi: Finset (Finset (BirthAddressFin P (J + F.ell) n B))) (hpi: BirthCollection pi)
    (values : PivotAssignment pi hpi) (j : (BirthAddressFin P (J + F.ell) n B))
    (hj : j ∈ performedAddressSet pi) : ℕ :=
  (values (blockContaining pi j hj)).val
def addressIndex (a: (Erdos821.S2Core.BirthAddress P (J + F.ell) n B)): (BirthAddressFin P (J + F.ell) n B) := Fintype.equivFin (Erdos821.S2Core.BirthAddress P (J + F.ell) n B) a
def edgeAddress (i: Fin n) (g: P.BigGroup) (h: Fin (J + F.ell)): (Erdos821.S2Core.BirthAddress P (J + F.ell) n B) :=
  .inr (.inl (i, g, h))
def ghostAddress (i: Fin (n + 1)) (g: P.BigGroup) (h: Fin B): (Erdos821.S2Core.BirthAddress P (J + F.ell) n B) :=
  .inr (.inr (i, g, h))
def initialAddress (g: P.BigGroup) (h: Fin (J + F.ell)): (Erdos821.S2Core.BirthAddress P (J + F.ell) n B) := .inl (g, h)
def markedEdgeSlots (pi: Finset (Finset (BirthAddressFin P (J + F.ell) n B))) (i: Fin n) :
    Finset (P.BigGroup × Fin (J + F.ell)) :=
  Finset.univ.filter (fun gh => addressIndex (edgeAddress i gh.1 gh.2) ∈ performedAddressSet pi)
def markedGhostSlots (pi: Finset (Finset (BirthAddressFin P (J + F.ell) n B))) (i: Fin (n + 1)) :
    Finset (P.BigGroup × Fin B) :=
  Finset.univ.filter (fun gh => addressIndex (ghostAddress i gh.1 gh.2) ∈ performedAddressSet pi)
def markedInitialSlots (pi: Finset (Finset (BirthAddressFin P (J + F.ell) n B))) :
    Finset (P.BigGroup × Fin (J + F.ell)) :=
  Finset.univ.filter (fun gh => addressIndex (initialAddress gh.1 gh.2) ∈ performedAddressSet pi)
def markedEdgeValue (pi: Finset (Finset (BirthAddressFin P (J + F.ell) n B))) (hpi: BirthCollection pi)
    (values : PivotAssignment pi hpi) (i : Fin n) (g : P.BigGroup)
    (h : Fin (J + F.ell))
    (hm : (g, h) ∈ markedEdgeSlots pi i) : ℕ :=
  pivotValueAtAddress pi hpi values (addressIndex (edgeAddress i g h))
    (Finset.mem_filter.mp hm).2
def markedGhostValue (pi: Finset (Finset (BirthAddressFin P (J + F.ell) n B))) (hpi: BirthCollection pi)
    (values : PivotAssignment pi hpi) (i : Fin (n + 1)) (g : P.BigGroup)
    (h : Fin B) (hm : (g, h) ∈ markedGhostSlots pi i) : ℕ :=
  pivotValueAtAddress pi hpi values (addressIndex (ghostAddress i g h))
    (Finset.mem_filter.mp hm).2
def markedInitialValue (pi: Finset (Finset (BirthAddressFin P (J + F.ell) n B))) (hpi: BirthCollection pi)
    (values : PivotAssignment pi hpi) (g : P.BigGroup)
    (h : Fin (J + F.ell)) (hm : (g, h) ∈ markedInitialSlots pi) : ℕ :=
  pivotValueAtAddress pi hpi values (addressIndex (initialAddress g h))
    (Finset.mem_filter.mp hm).2
end Erdos821.S2High
end
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.P3High
open Erdos821.Blueprint.Graph hiding BirthAddress EdgeChoice GhostChoice MemoryHistory
  TransferChoice TransferMode absoluteMemoryEdgeKernel absoluteMemoryGhostKernel
  absoluteScaledMemoryGhostKernel deleteMemoryIndices distinctMemoryExpression
  edgeChoiceCoefficient edgeChoiceValid edgeDelta edgeForward edgeSymmetryFactor freshBigFactor
  ghostBirthCount ghostChoiceValid ghostChoiceWeight ghostReversalFactor memoryEdgeKernel
  memoryEntry memoryGhostKernel permuteActive rawEdgeValid rawEdgeWeight retrievedIndices
  smallDamping smallOmega smallTargetFactor storedMemory transferModeAccept translateMemory
  translateParticle translateSmallResidues zeroBirthBatch zeroMemoryIndices
open Erdos821.S2Core Erdos821.P3Lowrank Erdos821.S2High
open scoped Erdos821.P3Lowrank
variable {F: FixedData} {P: PrimeGroups} {J m: ℕ}
section Slots
variable (F) (J) {n B: ℕ}
abbrev AddrIdx (P: PrimeGroups) (M n B: ℕ) := Fin (Fintype.card (BirthAddress P M n B))
def aIdx (a: BirthAddress P (J + F.ell) n B): AddrIdx P (J + F.ell) n B :=
  Fintype.equivFin _ a
def slI (U: Finset (AddrIdx P (J + F.ell) n B)): Finset (P.BigGroup × Fin (J + F.ell)) :=
  Finset.univ.filter (fun x => aIdx F J (n := n) (B := B) (.inl x) ∈ U)
def valsI (tgt: AddrIdx P (J + F.ell) n B → ℕ) (x: P.BigGroup × Fin (J + F.ell)): ℕ :=
  tgt (aIdx F J (n := n) (B := B) (.inl x))
def slE (U: Finset (AddrIdx P (J + F.ell) n B)) (i: Fin n) :
    Finset (P.BigGroup × Fin (J + F.ell)) :=
  Finset.univ.filter (fun x => aIdx F J (n := n) (B := B) (.inr (.inl (i, x.1, x.2))) ∈ U)
def valsE (tgt: AddrIdx P (J + F.ell) n B → ℕ) (i: Fin n)
    (x : P.BigGroup × Fin (J + F.ell)) : ℕ :=
  tgt (aIdx F J (n := n) (B := B) (.inr (.inl (i, x.1, x.2))))
def slG (U: Finset (AddrIdx P (J + F.ell) n B)) (i: Fin (n + 1)) :
    Finset (P.BigGroup × Fin B) :=
  Finset.univ.filter (fun x => aIdx F J (n := n) (B := B) (.inr (.inr (i, x.1, x.2))) ∈ U)
def valsG (tgt: AddrIdx P (J + F.ell) n B → ℕ) (i: Fin (n + 1))
    (x : P.BigGroup × Fin B) : ℕ :=
  tgt (aIdx F J (n := n) (B := B) (.inr (.inr (i, x.1, x.2))))
end Slots
def Prescribed {A: Model F P J m} {n: ℕ} (B: ℕ) (H: MemoryHistory A n)
    (U : Finset (AddrIdx P (J + F.ell) n B)) (tgt : AddrIdx P (J + F.ell) n B → ℕ) : Prop :=
  ∀ j ∈ U, H.addressPerformed B ((Fintype.equivFin _).symm j) ∧
    H.addressValue B ((Fintype.equivFin _).symm j) = tgt j
def initMult {n B: ℕ} (U: Finset (AddrIdx P (J + F.ell) n B)) (tgt: AddrIdx P (J + F.ell) n B → ℕ)
    (s : P.MemoryState (J + F.ell)) : ℝ :=
  if ∀ x ∈ slI F J U, (s.2.1 x.1.val x.2).val = valsI F J tgt x then 1 else 0
theorem prescribed_local {A: Model F P J m} {n B: ℕ} (H: MemoryHistory A n)
    (U : Finset (AddrIdx P (J + F.ell) n B)) (tgt : AddrIdx P (J + F.ell) n B → ℕ)
    (hH : Prescribed B H U tgt) :
    localFactorR A n (initMult U tgt) (fun i => ghostMult (slG F J U i) (valsG F J tgt i))
      (fun i => edgeMult A (slE F J U i) (valsE F J tgt i)) H = 1 := by
  have hI : initMult U tgt (H.before 0) = 1 := by
    unfold initMult
    rw [ite_eq_left]
    intro x hx
    have hj := hH _ (Finset.mem_filter.1 hx).2
    simp only [aIdx, Equiv.symm_apply_apply] at hj
    exact hj.2
  have hG : ∀ i, ghostMult (slG F J U i) (valsG F J tgt i) (H.before i) (H.after i)
      (H.ghost i) = 1 := by
    intro i
    unfold ghostMult
    rw [ite_eq_left]
    intro x hx
    have hj := hH _ (Finset.mem_filter.1 hx).2
    simp only [aIdx, Equiv.symm_apply_apply] at hj
    exact ⟨hj.1, hj.2⟩
  have hE : ∀ i, edgeMult A (slE F J U i) (valsE F J tgt i) (H.after i.castSucc)
      (H.before i.succ) (H.edge i) = 1 := by
    intro i
    unfold edgeMult
    rw [ite_eq_left]
    intro x hx
    have hj := hH _ (Finset.mem_filter.1 hx).2
    simp only [aIdx, Equiv.symm_apply_apply] at hj
    obtain ⟨h1, h2⟩ := hj
    have h1' : x.2 ∈ H.freshTargetSlots i x.1 := h1
    simp only [S2Core.MemoryHistory.freshTargetSlots, Finset.mem_filter, Finset.mem_univ,
      true_and] at h1'
    exact ⟨h1', h2⟩
  unfold localFactorR
  rw [hI, Finset.prod_eq_one (fun i _ => hG i), Finset.prod_eq_one (fun i _ => hE i)]
  ring
theorem localFactor_nonneg {A: Model F P J m} {n B: ℕ} (H: MemoryHistory A n)
    (U : Finset (AddrIdx P (J + F.ell) n B)) (tgt : AddrIdx P (J + F.ell) n B → ℕ) :
    0 ≤ localFactorR A n (initMult U tgt) (fun i => ghostMult (slG F J U i) (valsG F J tgt i))
      (fun i => edgeMult A (slE F J U i) (valsE F J tgt i)) H := by
  unfold localFactorR initMult ghostMult edgeMult
  apply mul_nonneg (mul_nonneg _ _) _
  · split_ifs <;> norm_num
  · exact Finset.prod_nonneg fun i _ => by dsimp only; split_ifs <;> norm_num
  · exact Finset.prod_nonneg fun i _ => by dsimp only; split_ifs <;> norm_num
theorem bms_sum_le_tsum {M B: ℕ} (f: P.MemoryState M → ℝ) (hf: ∀ t, 0 ≤ f t)
    (hs : Summable f) :
    ∑ t : BoundedMemoryState P M B, f t.val ≤ ∑' t, f t := by
  have h1 : ∑ t : BoundedMemoryState P M B, f t.val =
      ∑ x ∈ (Finset.univ : Finset (BoundedMemoryState P M B)).map
        (Function.Embedding.subtype _), f x := by
    rw [Finset.sum_map]
    rfl
  rw [h1]
  exact hs.sum_le_tsum _ (fun t _ => hf t)
theorem prod_slots_le (n B: ℕ) (U: Finset (AddrIdx P (J + F.ell) n B))
    (tgt : AddrIdx P (J + F.ell) n B → ℕ)
    (hμ : ∀ (g : P.BigGroup) (p : P.Prime g.val), 0 < tiltedMu F P n g.val p) :
    (∏ x ∈ slI F J U, muHat F P n x.1 (valsI F J tgt x)) *
      (∏ i : Fin (n + 1), ∏ x ∈ slG F J U i, muHat F P n x.1 (valsG F J tgt i x)) *
      (∏ i : Fin n, ∏ x ∈ slE F J U i, 2 * muHat F P n x.1 (valsE F J tgt i x)) ≤
    ∏ j ∈ U, 2 * muHat F P n (birthAddressGroup ((Fintype.equivFin _).symm j)) (tgt j) := by
  have h0 := muHat_nonneg F P n hμ
  let ψ : BirthAddress P (J + F.ell) n B → ℝ := fun a =>
    if aIdx F J a ∈ U then 2 * muHat F P n (birthAddressGroup a) (tgt (aIdx F J a)) else 1
  have hU : (∏ j ∈ U, 2 * muHat F P n (birthAddressGroup ((Fintype.equivFin _).symm j))
      (tgt j)) = ∏ a, ψ a := by
    rw [← Finset.univ_inter U, ← Finset.prod_ite_mem,
      ← (Fintype.equivFin (BirthAddress P (J + F.ell) n B)).prod_comp]
    apply Finset.prod_congr rfl
    intro a _
    rw [Equiv.symm_apply_apply]
    rfl
  have hI : (∏ x : P.BigGroup × Fin (J + F.ell), ψ (.inl x)) =
      ∏ x ∈ slI F J U, 2 * muHat F P n x.1 (valsI F J tgt x) := by
    unfold slI
    rw [Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro x _
    rcases x with ⟨g, h⟩
    rfl
  have hG : ∀ i : Fin (n + 1), (∏ x : P.BigGroup × Fin B, ψ (.inr (.inr (i, x)))) =
      ∏ x ∈ slG F J U i, 2 * muHat F P n x.1 (valsG F J tgt i x) := by
    intro i
    unfold slG
    rw [Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro x _
    rcases x with ⟨g, h⟩
    rfl
  have hE : ∀ i : Fin n, (∏ x : P.BigGroup × Fin (J + F.ell), ψ (.inr (.inl (i, x)))) =
      ∏ x ∈ slE F J U i, 2 * muHat F P n x.1 (valsE F J tgt i x) := by
    intro i
    unfold slE
    rw [Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro x _
    rcases x with ⟨g, h⟩
    rfl
  have hsplit : (∏ a, ψ a) =
      (∏ x : P.BigGroup × Fin (J + F.ell), ψ (.inl x)) *
        ((∏ i : Fin n, ∏ x : P.BigGroup × Fin (J + F.ell), ψ (.inr (.inl (i, x)))) *
          ∏ i : Fin (n + 1), ∏ x : P.BigGroup × Fin B, ψ (.inr (.inr (i, x)))) := by
    rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
    congr 2
    · exact Fintype.prod_prod_type (fun y => ψ (.inr (.inl y)))
    · exact Fintype.prod_prod_type (fun z => ψ (.inr (.inr z)))
  rw [hU, hsplit, hI]
  simp only [hG, hE]
  have hle1 : (∏ x ∈ slI F J U, muHat F P n x.1 (valsI F J tgt x)) ≤
      ∏ x ∈ slI F J U, 2 * muHat F P n x.1 (valsI F J tgt x) :=
    Finset.prod_le_prod₀ (fun x _ => h0 _ _) (fun x _ => by linarith [h0 x.1 (valsI F J tgt x)])
  have hle2 : (∏ i : Fin (n + 1), ∏ x ∈ slG F J U i, muHat F P n x.1 (valsG F J tgt i x)) ≤
      ∏ i : Fin (n + 1), ∏ x ∈ slG F J U i, 2 * muHat F P n x.1 (valsG F J tgt i x) :=
    Finset.prod_le_prod₀ (fun i _ => Finset.prod_nonneg fun x _ => h0 _ _)
      (fun i _ => Finset.prod_le_prod₀ (fun x _ => h0 _ _)
        (fun x _ => by linarith [h0 x.1 (valsG F J tgt i x)]))
  have hn1 : 0 ≤ ∏ x ∈ slI F J U, muHat F P n x.1 (valsI F J tgt x) :=
    Finset.prod_nonneg fun x _ => h0 _ _
  have hn2 : 0 ≤ ∏ i : Fin (n + 1), ∏ x ∈ slG F J U i, muHat F P n x.1 (valsG F J tgt i x) :=
    Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun x _ => h0 _ _
  have hn3 : 0 ≤ ∏ i : Fin n, ∏ x ∈ slE F J U i, 2 * muHat F P n x.1 (valsE F J tgt i x) :=
    Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun x _ =>
      mul_nonneg two_pos.le (h0 _ _)
  have hn1' : 0 ≤ ∏ x ∈ slI F J U, 2 * muHat F P n x.1 (valsI F J tgt x) := hn1.trans hle1
  calc _ ≤ (∏ x ∈ slI F J U, 2 * muHat F P n x.1 (valsI F J tgt x)) *
        (∏ i : Fin (n + 1), ∏ x ∈ slG F J U i, 2 * muHat F P n x.1 (valsG F J tgt i x)) *
        (∏ i : Fin n, ∏ x ∈ slE F J U i, 2 * muHat F P n x.1 (valsE F J tgt i x)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hle1 hle2 hn2 hn1') hn3
    _ = _ := by ring
theorem prescribed_sum_le (A: Model F P J m) (n B: ℕ) (rho theta v CG CE: ℝ)
    (hv : 1 ≤ v) (hCG : 0 ≤ CG) (hCE : 0 ≤ CE)
    (hμ : ∀ (g : P.BigGroup) (p : P.Prime g.val), 0 < tiltedMu F P n g.val p)
    (hmass1 : ∀ g : P.BigGroup, 1 ≤ ∑ p : P.Prime g.val, tiltedMu F P n g.val p)
    (hmassJ : ∀ (g : P.BigGroup) (forb : Finset (P.Prime g.val)), forb.card ≤ J →
      (1 / 2 : ℝ) ≤ ∑ p ∈ Finset.univ.filter (fun p => p ∉ forb), tiltedMu F P n g.val p)
    (hG : ∀ (i : Fin (n + 1)) (s : P.MemoryState (J + F.ell)),
      Summable (fun t => absoluteScaledMemoryGhostKernel F J n rho 1 i s t *
        P.memoryWeight v t) ∧
      (∑' t, absoluteScaledMemoryGhostKernel F J n rho 1 i s t * P.memoryWeight v t) ≤
        CG * P.memoryWeight v s)
    (hE : ∀ (i : Fin n) (s : P.MemoryState (J + F.ell)),
      Summable (fun t => absoluteMemoryEdgeKernel (majorantModel A) n rho theta i .all s t *
        P.memoryWeight v t) ∧
      (∑' t, absoluteMemoryEdgeKernel (majorantModel A) n rho theta i .all s t *
        P.memoryWeight v t) ≤ CE * P.memoryWeight v s)
    (U : Finset (AddrIdx P (J + F.ell) n B)) (tgt : AddrIdx P (J + F.ell) n B → ℕ) :
    ∑' H : MemoryHistory A n,
        (if H.Valid ∧ H.Truncated B ∧ Prescribed B H U tgt then ‖H.Weight rho theta‖ else 0) ≤
      CG ^ (n + 1) * CE ^ n * initialMemoryBoundaryMass A n *
        ∏ j ∈ U, 2 * muHat F P n (birthAddressGroup ((Fintype.equivFin _).symm j)) (tgt j) := by
  have hv0 : 0 ≤ v := le_trans zero_le_one hv
  have hw0 : ∀ t : P.MemoryState (J + F.ell), 0 ≤ P.memoryWeight v t := fun t => pow_nonneg hv0 _
  have hw1 : ∀ t : P.MemoryState (J + F.ell), 1 ≤ P.memoryWeight v t := fun t => one_le_pow₀ hv
  have h0 := muHat_nonneg F P n hμ
  let Φ0 := initMult (F := F) (J := J) U tgt
  let φG : Fin (n + 1) → (s t : P.MemoryState (J + F.ell)) → GhostChoice s t → ℝ :=
    fun i => ghostMult (slG F J U i) (valsG F J tgt i)
  let φE : Fin n → (s t : P.MemoryState (J + F.ell)) → EdgeChoice A s → ℝ :=
    fun i => edgeMult A (slE F J U i) (valsE F J tgt i)
  let cG : Fin (n + 1) → ℝ := fun i =>
    (∏ x ∈ slG F J U i, muHat F P n x.1 (valsG F J tgt i x)) * CG
  let cE : Fin n → ℝ := fun i =>
    (∏ x ∈ slE F J U i, 2 * muHat F P n x.1 (valsE F J tgt i x)) * CE
  have hcG : ∀ i, 0 ≤ cG i := fun i =>
    mul_nonneg (Finset.prod_nonneg fun x _ => h0 _ _) hCG
  have hcE : ∀ i, 0 ≤ cE i := fun i =>
    mul_nonneg (Finset.prod_nonneg fun x _ => mul_nonneg two_pos.le (h0 _ _)) hCE
  have step1 : ∑' H : MemoryHistory A n,
      (if H.Valid ∧ H.Truncated B ∧ Prescribed B H U tgt then ‖H.Weight rho theta‖ else 0) ≤
      ∑ d : BoundedHistoryData A n B,
        (if (mkH d).Valid then ‖(mkH d).Weight rho theta‖ * localFactorR A n Φ0 φG φE (mkH d)
          else 0) := by
    rw [tsum_truncR A n B _ (fun H hH => ite_eq_right (fun h => hH h.2.1))]
    apply Finset.sum_le_sum
    intro d _
    by_cases hc : (mkH d).Valid ∧ (mkH d).Truncated B ∧ Prescribed B (mkH d) U tgt
    · rw [ite_eq_left hc, ite_eq_left hc.1, prescribed_local (mkH d) U tgt hc.2.2, mul_one]
    · rw [ite_eq_right hc]
      split_ifs
      · exact mul_nonneg (norm_nonneg _) (localFactor_nonneg (mkH d) U tgt)
      · exact le_rfl
  rw [history_sum_eq] at step1
  have hrowG : ∀ (i : Fin (n + 1)) (s : BoundedMemoryState P (J + F.ell) B),
      ∑ t : BoundedMemoryState P (J + F.ell) B,
        ghostK F J n rho i (φG i) s.val t.val * P.memoryWeight v t.val ≤
          cG i * P.memoryWeight v s.val := by
    intro i s
    have h1 := ghost_row_constrained F J n rho i B v hv0 hμ hmass1 (slG F J U i)
      (valsG F J tgt i) s.val
    have h2 := bms_sum_le_tsum (B := B)
      (fun t => absoluteScaledMemoryGhostKernel F J n rho 1 i s.val t * P.memoryWeight v t)
      (fun t => mul_nonneg (by
        unfold absoluteScaledMemoryGhostKernel
        split_ifs
        · exact Finset.sum_nonneg fun c _ => by split_ifs <;> positivity
        · exact le_rfl) (hw0 t)) (hG i s.val).1
    have hP : 0 ≤ ∏ x ∈ slG F J U i, muHat F P n x.1 (valsG F J tgt i x) :=
      Finset.prod_nonneg fun x _ => h0 _ _
    calc _ ≤ _ := h1
      _ ≤ (∏ x ∈ slG F J U i, muHat F P n x.1 (valsG F J tgt i x)) *
            (CG * P.memoryWeight v s.val) :=
          mul_le_mul_of_nonneg_left (h2.trans (hG i s.val).2) hP
      _ = _ := by simp only [cG]; ring
  have hrowE : ∀ (i : Fin n) (s : BoundedMemoryState P (J + F.ell) B),
      ∑ t : BoundedMemoryState P (J + F.ell) B,
        edgeK A n rho theta i (φE i) s.val t.val * P.memoryWeight v t.val ≤
          cE i * P.memoryWeight v s.val := by
    intro i s
    have h1 := edge_row_constrained A n rho theta i B v hv0 hμ hmassJ (slE F J U i)
      (valsE F J tgt i) s.val
    have h2 := bms_sum_le_tsum (B := B)
      (fun t => absoluteMemoryEdgeKernel (majorantModel A) n rho theta i .all s.val t *
        P.memoryWeight v t)
      (fun t => mul_nonneg (Erdos821.P3Tail.edgeKernel_nonneg _ n rho theta i _ _) (hw0 t))
      (hE i s.val).1
    have hP : 0 ≤ ∏ x ∈ slE F J U i, 2 * muHat F P n x.1 (valsE F J tgt i x) :=
      Finset.prod_nonneg fun x _ => mul_nonneg two_pos.le (h0 _ _)
    calc _ ≤ _ := h1
      _ ≤ (∏ x ∈ slE F J U i, 2 * muHat F P n x.1 (valsE F J tgt i x)) *
            (CE * P.memoryWeight v s.val) :=
          mul_le_mul_of_nonneg_left (h2.trans (hE i s.val).2) hP
      _ = _ := by simp only [cE]; ring
  have hpath := pathSumR_le (fun s : BoundedMemoryState P (J + F.ell) B => P.memoryWeight v s.val)
    n
    (fun i (s t : BoundedMemoryState P (J + F.ell) B) => ghostK F J n rho i (φG i) s.val t.val)
    (fun i (s t : BoundedMemoryState P (J + F.ell) B) => edgeK A n rho theta i (φE i) s.val t.val)
    cG cE
    (fun i s t => ghostK_nonneg F J n rho i _ (fun s t c => by
      simp only [φG, ghostMult]; split_ifs <;> norm_num) _ _)
    (fun i s t => edgeK_nonneg A n rho theta i _ (fun s t c => by
      simp only [φE, edgeMult]; split_ifs <;> norm_num) _ _)
    hcG hcE hrowG hrowE
    (fun s => if ∀ g, s.val.2.2 g = 0 then |P.memoryMass F J n s.val| * Φ0 s.val else 0)
    (fun s => if ∀ g, s.val.2.2 g = 0 then 1 else 0)
    (fun s => by
      split_ifs
      · exact mul_nonneg (abs_nonneg _) (by simp only [Φ0, initMult]; split_ifs <;> norm_num)
      · exact le_rfl)
    (fun s => by split_ifs <;> norm_num)
    (fun s => by
      split_ifs
      · exact hw1 s.val
      · exact hw0 s.val)
  have hstart : ∑ s : BoundedMemoryState P (J + F.ell) B,
      (if ∀ g, s.val.2.2 g = 0 then |P.memoryMass F J n s.val| * Φ0 s.val else 0) *
        P.memoryWeight v s.val ≤
      (∏ x ∈ slI F J U, muHat F P n x.1 (valsI F J tgt x)) * initialMemoryBoundaryMass A n := by
    have hrw : ∀ s : BoundedMemoryState P (J + F.ell) B,
        (if ∀ g, s.val.2.2 g = 0 then |P.memoryMass F J n s.val| * Φ0 s.val else 0) *
          P.memoryWeight v s.val =
        (if ∀ x ∈ slI F J U, (s.val.2.1 x.1.val x.2).val = valsI F J tgt x
          then initTerm F J n s.val else 0) := by
      intro s
      by_cases hem : ∀ g, s.val.2.2 g = 0
      · have hsz : P.memorySize s.val = 0 := by
          simp [PrimeGroups.memorySize, hem]
        have hw : P.memoryWeight v s.val = 1 := by
          simp [PrimeGroups.memoryWeight, hsz]
        rw [ite_eq_left hem, hw, mul_one]
        simp only [Φ0, initMult, initTerm, ite_eq_left hem]
        split_ifs <;> ring
      · rw [ite_eq_right hem, zero_mul]
        simp only [initTerm, ite_eq_right hem]
        split_ifs <;> rfl
    rw [Finset.sum_congr rfl (fun s _ => hrw s)]
    have hI0 : 0 ≤ ∏ x ∈ slI F J U, muHat F P n x.1 (valsI F J tgt x) :=
      Finset.prod_nonneg fun x _ => h0 _ _
    exact (init_slots F J n B hμ hmass1 (valsI F J tgt) (slI F J U)).trans
      (mul_le_mul_of_nonneg_left (initTerm_sum_le A n B) hI0)
  have hIBM : 0 ≤ initialMemoryBoundaryMass A n :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hprodG : (∏ i, cG i) = (∏ i : Fin (n + 1),
      ∏ x ∈ slG F J U i, muHat F P n x.1 (valsG F J tgt i x)) * CG ^ (n + 1) := by
    simp only [cG, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hprodE : (∏ i, cE i) = (∏ i : Fin n,
      ∏ x ∈ slE F J U i, 2 * muHat F P n x.1 (valsE F J tgt i x)) * CE ^ n := by
    simp only [cE, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hslots := prod_slots_le n B U tgt hμ
  have hK : 0 ≤ CG ^ (n + 1) * CE ^ n * initialMemoryBoundaryMass A n :=
    mul_nonneg (mul_nonneg (pow_nonneg hCG _) (pow_nonneg hCE _)) hIBM
  have hn2 : 0 ≤ ∏ i : Fin (n + 1), ∏ x ∈ slG F J U i, muHat F P n x.1 (valsG F J tgt i x) :=
    Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun x _ => h0 _ _
  have hn3 : 0 ≤ ∏ i : Fin n, ∏ x ∈ slE F J U i, 2 * muHat F P n x.1 (valsE F J tgt i x) :=
    Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun x _ =>
      mul_nonneg two_pos.le (h0 _ _)
  have hcGE : 0 ≤ (∏ i, cG i) * (∏ i, cE i) :=
    mul_nonneg (Finset.prod_nonneg fun i _ => hcG i) (Finset.prod_nonneg fun i _ => hcE i)
  calc _ ≤ _ := step1
    _ ≤ _ := hpath
    _ ≤ (∏ i, cG i) * (∏ i, cE i) *
          ((∏ x ∈ slI F J U, muHat F P n x.1 (valsI F J tgt x)) *
            initialMemoryBoundaryMass A n) := mul_le_mul_of_nonneg_left hstart hcGE
    _ = (CG ^ (n + 1) * CE ^ n * initialMemoryBoundaryMass A n) *
          ((∏ x ∈ slI F J U, muHat F P n x.1 (valsI F J tgt x)) *
            (∏ i : Fin (n + 1), ∏ x ∈ slG F J U i, muHat F P n x.1 (valsG F J tgt i x)) *
            (∏ i : Fin n, ∏ x ∈ slE F J U i, 2 * muHat F P n x.1 (valsE F J tgt i x))) := by
        rw [hprodG, hprodE]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hslots hK
end Erdos821.P3High
end
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.P3High
open Erdos821.Blueprint.Graph hiding BirthAddress EdgeChoice GhostChoice MemoryHistory
  TransferChoice TransferMode absoluteMemoryEdgeKernel absoluteMemoryGhostKernel
  absoluteScaledMemoryGhostKernel deleteMemoryIndices distinctMemoryExpression
  edgeChoiceCoefficient edgeChoiceValid edgeDelta edgeForward edgeSymmetryFactor freshBigFactor
  ghostBirthCount ghostChoiceValid ghostChoiceWeight ghostReversalFactor memoryEdgeKernel
  memoryEntry memoryGhostKernel permuteActive rawEdgeValid rawEdgeWeight retrievedIndices
  smallDamping smallOmega smallTargetFactor storedMemory transferModeAccept translateMemory
  translateParticle translateSmallResidues zeroBirthBatch zeroMemoryIndices
open Erdos821.S2Core Erdos821.P3Lowrank Erdos821.S2High
open scoped Erdos821.P3Lowrank
variable {F: FixedData} {P: PrimeGroups} {J m: ℕ}
instance pivotAssignmentFintype {n B : ℕ} (pi : Finset (Finset (AddrIdx P (J + F.ell) n B)))
    (hpi : BirthCollection pi) : Fintype (PivotAssignment pi hpi) := by
  unfold PivotAssignment
  infer_instance
def blockTarget {n B: ℕ} (pi: Finset (Finset (AddrIdx P (J + F.ell) n B)))
    (hpi : BirthCollection pi) (values : PivotAssignment pi hpi)
    (j : AddrIdx P (J + F.ell) n B) : ℕ :=
  if hj : j ∈ performedAddressSet pi then (values (blockContaining pi j hj)).val else 0
theorem prescribed_of_compatible {A: Model F P J m} {n B: ℕ} (H: MemoryHistory A n)
    (pi : Finset (Finset (AddrIdx P (J + F.ell) n B))) (hpi : BirthCollection pi)
    (values : PivotAssignment pi hpi) (hc : PivotCompatible H pi hpi values) :
    Prescribed B H (performedAddressSet pi) (blockTarget pi hpi values) := by
  intro j hj
  have hmem := blockContaining_mem pi j hj
  have h := hc (blockContaining pi j hj) j hmem
  refine ⟨h.1, ?_⟩
  rw [h.2]
  unfold blockTarget
  rw [dite_eq_left hj]
theorem highRank_le_assign (A: Model F P J m) (n B: ℕ) (rho theta: ℝ)
    (pi : Finset (Finset (AddrIdx P (J + F.ell) n B))) (hpi : BirthCollection pi) :
    highRankHistoryExpression A n B rho theta pi ≤
      ∑ values : PivotAssignment pi hpi, ∑' H : MemoryHistory A n,
        (if H.Valid ∧ H.Truncated B ∧
            Prescribed B H (performedAddressSet pi) (blockTarget pi hpi values)
          then ‖H.Weight rho theta‖ else 0) := by
  unfold highRankHistoryExpression
  rw [tsum_truncR A n B _ (fun H hH => ite_eq_right (fun h => hH h.2.1))]
  have htr : ∀ values : PivotAssignment pi hpi, (∑' H : MemoryHistory A n,
      (if H.Valid ∧ H.Truncated B ∧
          Prescribed B H (performedAddressSet pi) (blockTarget pi hpi values)
        then ‖H.Weight rho theta‖ else 0)) =
      ∑ d : BoundedHistoryData A n B,
        (if (mkH d).Valid ∧ (mkH d).Truncated B ∧
            Prescribed B (mkH d) (performedAddressSet pi) (blockTarget pi hpi values)
          then ‖(mkH d).Weight rho theta‖ else 0) :=
    fun values => tsum_truncR A n B _ (fun H hH => ite_eq_right (fun h => hH h.2.1))
  rw [Finset.sum_congr rfl (fun v _ => htr v), Finset.sum_comm]
  apply Finset.sum_le_sum
  intro d _
  by_cases hc : (mkH d).Valid ∧ (mkH d).Truncated B ∧
      birthEvent ((mkH d).performedFin B) ((mkH d).valueFin B) pi
  · rw [ite_eq_left hc]
    obtain ⟨values, hv⟩ := (birthEvent_iff_exists_pivotAssignment (mkH d) pi hpi).mp hc.2.2
    have hpre := prescribed_of_compatible (mkH d) pi hpi values hv
    calc ‖(mkH d).Weight rho theta‖
        = (if (mkH d).Valid ∧ (mkH d).Truncated B ∧
            Prescribed B (mkH d) (performedAddressSet pi) (blockTarget pi hpi values)
          then ‖(mkH d).Weight rho theta‖ else 0) := by rw [ite_eq_left ⟨hc.1, hc.2.1, hpre⟩]
      _ ≤ _ := Finset.single_le_sum (f := fun values : PivotAssignment pi hpi =>
            if (mkH d).Valid ∧ (mkH d).Truncated B ∧
              Prescribed B (mkH d) (performedAddressSet pi) (blockTarget pi hpi values)
            then ‖(mkH d).Weight rho theta‖ else 0)
          (fun v _ => by split_ifs <;> simp) (Finset.mem_univ values)
  · rw [ite_eq_right hc]
    exact Finset.sum_nonneg fun v _ => by split_ifs <;> simp
theorem muHat_le_block {n B: ℕ} (pi: Finset (Finset (AddrIdx P (J + F.ell) n B)))
    (hpi : BirthCollection pi) (C : {C // C ∈ pi}) (p : P.Prime (blockPivotGroup pi hpi C).val)
    (hμ : ∀ (g : P.BigGroup) (q : P.Prime g.val), 0 < tiltedMu F P n g.val q)
    (j : AddrIdx P (J + F.ell) n B) :
    muHat F P n (birthAddressGroup ((Fintype.equivFin _).symm j)) p.val ≤
      tiltedMu F P n (blockPivotGroup pi hpi C).val p := by
  by_cases hg : birthAddressGroup ((Fintype.equivFin (BirthAddress P (J + F.ell) n B)).symm j) =
      blockPivotGroup pi hpi C
  · rw [hg, muHat_of_mem]
  · have h0 : muHat F P n (birthAddressGroup ((Fintype.equivFin _).symm j)) p.val = 0 := by
      unfold muHat
      rw [dite_eq_right]
      intro hmem
      exact hg (big_groups_eq_of_common_prime _ _ p.val hmem p.property)
    rw [h0]
    exact (hμ _ _).le
theorem assign_sum_le {n B: ℕ} (x: ℝ) (hP: P.Admissible F x)
    (hcut : (n + 1 : ℝ) ≤ Real.exp ((L x) ^ F.c) / 2)
    (pi : Finset (Finset (AddrIdx P (J + F.ell) n B))) (hpi : BirthCollection pi) :
    ∑ values : PivotAssignment pi hpi, ∏ j ∈ performedAddressSet pi,
        2 * muHat F P n (birthAddressGroup ((Fintype.equivFin _).symm j))
          (blockTarget pi hpi values j) ≤
      (16 / (F.vMin * Real.exp ((L x) ^ F.c))) ^ birthRank pi := by
  have hmb := tiltedMu_group_mass_bounds F P x n hP hcut
  have hμ : ∀ (g : P.BigGroup) (q : P.Prime g.val), 0 < tiltedMu F P n g.val q :=
    fun g q => ((hmb g).1 q).1
  set X : ℝ := 2 / (F.vMin * Real.exp ((L x) ^ F.c)) with hX
  have hX0 : 0 ≤ X := by
    rw [hX]
    exact div_nonneg (by norm_num) (mul_nonneg F.vMin_pos.le (Real.exp_pos _).le)
  have hY : 16 / (F.vMin * Real.exp ((L x) ^ F.c)) = 8 * X := by rw [hX]; ring
  let H : (C : {C // C ∈ pi}) → P.Prime (blockPivotGroup pi hpi C).val → ℝ := fun C p =>
    ∏ j ∈ C.val, 2 * muHat F P n (birthAddressGroup ((Fintype.equivFin _).symm j)) p.val
  have hstep1 : ∀ values : PivotAssignment pi hpi,
      (∏ j ∈ performedAddressSet pi,
        2 * muHat F P n (birthAddressGroup ((Fintype.equivFin _).symm j))
          (blockTarget pi hpi values j)) = ∏ C : {C // C ∈ pi}, H C (values C) := by
    intro values
    unfold performedAddressSet
    rw [Finset.prod_biUnion (s := pi) (t := id) (by exact hpi.2), ← Finset.prod_coe_sort pi]
    apply Finset.prod_congr rfl
    intro C _
    apply Finset.prod_congr rfl
    intro j hj
    have hjU : j ∈ performedAddressSet pi := Finset.mem_biUnion.2 ⟨C.val, C.property, hj⟩
    have hb : blockTarget pi hpi values j = (values C).val := by
      unfold blockTarget
      rw [dite_eq_left hjU, blockContaining_eq pi hpi j hjU C.val C.property hj]
    rw [hb]
  rw [Finset.sum_congr rfl (fun v _ => hstep1 v)]
  have hstep2 : (∑ values : PivotAssignment pi hpi, ∏ C : {C // C ∈ pi}, H C (values C)) =
      ∏ C : {C // C ∈ pi}, ∑ p : P.Prime (blockPivotGroup pi hpi C).val, H C p := by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    rfl
  rw [hstep2, hY]
  have hblock : ∀ C : {C // C ∈ pi},
      (∑ p : P.Prime (blockPivotGroup pi hpi C).val, H C p) ≤ (8 * X) ^ (C.val.card - 1) := by
    intro C
    have hk : 2 ≤ C.val.card := hpi.1 C.val C.property
    have hle : ∀ p, H C p ≤ (2 * tiltedMu F P n (blockPivotGroup pi hpi C).val p) ^ C.val.card := by
      intro p
      rw [← Finset.prod_const]
      apply Finset.prod_le_prod₀
      · intro j _
        exact mul_nonneg two_pos.le (muHat_nonneg F P n hμ _ _)
      · intro j _
        exact mul_le_mul_of_nonneg_left (muHat_le_block pi hpi C p hμ j) two_pos.le
    have hmom := tiltedMu_power_sum_bound F P x n hP hcut (blockPivotGroup pi hpi C)
      C.val.card (by omega)
    obtain ⟨r, hr⟩ : ∃ r, C.val.card = r + 1 := ⟨C.val.card - 1, by omega⟩
    have hr1 : 1 ≤ r := by omega
    calc (∑ p : P.Prime (blockPivotGroup pi hpi C).val, H C p)
        ≤ ∑ p : P.Prime (blockPivotGroup pi hpi C).val,
            (2 * tiltedMu F P n (blockPivotGroup pi hpi C).val p) ^ C.val.card :=
          Finset.sum_le_sum fun p _ => hle p
      _ = 2 ^ C.val.card * ∑ p : P.Prime (blockPivotGroup pi hpi C).val,
            (tiltedMu F P n (blockPivotGroup pi hpi C).val p) ^ C.val.card := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun p _ => mul_pow _ _ _
      _ ≤ 2 ^ C.val.card * (2 * X ^ (C.val.card - 1)) :=
          mul_le_mul_of_nonneg_left hmom (by positivity)
      _ = 4 * (2 * X) ^ r := by rw [hr, Nat.add_sub_cancel, pow_succ, mul_pow]; ring
      _ ≤ 4 ^ r * (2 * X) ^ r := by
          apply mul_le_mul_of_nonneg_right _ (pow_nonneg (by linarith) _)
          calc (4 : ℝ) = 4 ^ 1 := (pow_one 4).symm
            _ ≤ 4 ^ r := pow_le_pow_right₀ (by norm_num) hr1
      _ = (8 * X) ^ (C.val.card - 1) := by rw [hr, Nat.add_sub_cancel, ← mul_pow]; ring
  calc (∏ C : {C // C ∈ pi}, ∑ p : P.Prime (blockPivotGroup pi hpi C).val, H C p)
      ≤ ∏ C : {C // C ∈ pi}, (8 * X) ^ (C.val.card - 1) :=
        Finset.prod_le_prod₀ (fun C _ => Finset.sum_nonneg fun p _ =>
          Finset.prod_nonneg fun j _ => mul_nonneg two_pos.le (muHat_nonneg F P n hμ _ _))
          (fun C _ => hblock C)
    _ = (8 * X) ^ birthRank pi := by
        rw [Finset.prod_pow_eq_pow_sum, birthRank]
        congr 1
        exact Finset.sum_coe_sort pi (fun C => C.card - 1)
end Erdos821.P3High
end
end

section
noncomputable section
open scoped BigOperators
open Filter
open scoped Classical
namespace Erdos821.P3High
open Erdos821.Blueprint.Graph hiding BirthAddress EdgeChoice GhostChoice MemoryHistory
  TransferChoice TransferMode absoluteMemoryEdgeKernel absoluteMemoryGhostKernel
  absoluteScaledMemoryGhostKernel deleteMemoryIndices distinctMemoryExpression
  edgeChoiceCoefficient edgeChoiceValid edgeDelta edgeForward edgeSymmetryFactor freshBigFactor
  ghostBirthCount ghostChoiceValid ghostChoiceWeight ghostReversalFactor memoryEdgeKernel
  memoryEntry memoryGhostKernel permuteActive rawEdgeValid rawEdgeWeight retrievedIndices
  smallDamping smallOmega smallTargetFactor storedMemory transferModeAccept translateMemory
  translateParticle translateSmallResidues zeroBirthBatch zeroMemoryIndices
open Erdos821.S2Core Erdos821.P3Lowrank Erdos821.S2High
theorem scalar_absorb (ℓ CG Cv Ca IBM X: ℝ) (N: ℕ) (hℓ: 2 ≤ ℓ) (hCG: 0 ≤ CG)
    (hCGle : CG ≤ ℓ ^ Cv) (hIBM0 : 0 ≤ IBM) (hIBM : IBM ≤ 2) (hX : 0 ≤ X) :
    CG ^ (N + 1) * (ℓ ^ Ca) ^ N * IBM * X ≤
      ℓ ^ ((Cv + max Ca 0 + 1) * ((N + 1 : ℕ) : ℝ)) * X := by
  have hℓ0 : 0 < ℓ := by linarith
  have hℓ1 : 1 ≤ ℓ := by linarith
  apply mul_le_mul_of_nonneg_right _ hX
  have h1 : CG ^ (N + 1) ≤ (ℓ ^ Cv) ^ (N + 1) := pow_le_pow_left₀ hCG hCGle _
  have hCa' : 1 ≤ ℓ ^ (max Ca 0) := Real.one_le_rpow hℓ1 (le_max_right _ _)
  have h2 : (ℓ ^ Ca) ^ N ≤ (ℓ ^ (max Ca 0)) ^ (N + 1) :=
    calc (ℓ ^ Ca) ^ N ≤ (ℓ ^ (max Ca 0)) ^ N :=
          pow_le_pow_left₀ (Real.rpow_nonneg hℓ0.le _)
            (Real.rpow_le_rpow_of_exponent_le hℓ1 (le_max_left _ _)) _
      _ ≤ (ℓ ^ (max Ca 0)) ^ (N + 1) := pow_le_pow_right₀ hCa' (Nat.le_succ N)
  have h3 : IBM ≤ ℓ ^ (N + 1) :=
    calc IBM ≤ 2 := hIBM
      _ ≤ ℓ := hℓ
      _ = ℓ ^ 1 := (pow_one ℓ).symm
      _ ≤ ℓ ^ (N + 1) := pow_le_pow_right₀ hℓ1 (by omega)
  have hpowexp : ℓ ^ ((Cv + max Ca 0 + 1) * ((N + 1 : ℕ) : ℝ)) =
      (ℓ ^ Cv) ^ (N + 1) * (ℓ ^ (max Ca 0)) ^ (N + 1) * ℓ ^ (N + 1) := by
    rw [Real.rpow_mul hℓ0.le, Real.rpow_natCast, Real.rpow_add hℓ0, Real.rpow_add hℓ0,
      Real.rpow_one, mul_pow, mul_pow]
  rw [hpowexp]
  have hA0 : 0 ≤ (ℓ ^ Cv) ^ (N + 1) := pow_nonneg (Real.rpow_nonneg hℓ0.le _) _
  have hB0 : 0 ≤ (ℓ ^ Ca) ^ N := pow_nonneg (Real.rpow_nonneg hℓ0.le _) _
  calc CG ^ (N + 1) * (ℓ ^ Ca) ^ N * IBM
      ≤ (ℓ ^ Cv) ^ (N + 1) * (ℓ ^ (max Ca 0)) ^ (N + 1) * ℓ ^ (N + 1) := by
        apply mul_le_mul (mul_le_mul h1 h2 hB0 hA0) h3 hIBM0
        exact mul_nonneg hA0 (pow_nonneg (Real.rpow_nonneg hℓ0.le _) _)
theorem highRank_of_boundary (F: FixedData) (r: MemoryParameters F)
    (hBd : EmptyBoundaryMassTask) : HighRankMemoryTask F r := by
  intro hGR hEA m C₁
  obtain ⟨Cv, hCv0, xG, hxG⟩ := Erdos821.S2Gpar.GhostAnalyticParametersTask_proof F r
  obtain ⟨Ca, hCa⟩ := hEA m C₁
  refine ⟨Cv + max Ca 0 + 1, by positivity, ?_⟩
  intro J
  obtain ⟨xE, hxE⟩ := hCa J
  obtain ⟨xB, hxB⟩ := hBd F J
  have hc : 0 < F.c := lt_trans F.a_pos (lt_trans F.ab F.bc)
  have hvmin := F.vMin_pos
  have ev1 := Erdos821.S2Gpar.eventually_N_plus_one_le_half_exp F
  have hε : 0 < F.vMin / (4 * (J : ℝ) + 4) := by positivity
  have ev2 := Erdos821.S34Core.eventually_power_le_label_scale 0 F.c
    (F.vMin / (4 * (J : ℝ) + 4)) hc hε
  have ev3 : ∀ᶠ x : ℝ in atTop, (2 : ℝ) ≤ Real.log x :=
    Real.tendsto_log_atTop.eventually_ge_atTop 2
  obtain ⟨x₁, hx₁⟩ := Filter.eventually_atTop.1 (ev1.and (ev2.and ev3))
  refine ⟨16 / F.vMin, div_pos (by norm_num) hvmin, max (max xG xE) (max xB x₁), ?_⟩
  intro x hx P hP A hA theta pi hpi
  have hxG' : x ≥ xG := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxE' : x ≥ xE := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxB' : x ≥ xB := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx1' : x ≥ x₁ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  obtain ⟨hN, h2, hL2⟩ := hx₁ x hx1'
  have hL2' : (2 : ℝ) ≤ L x := hL2
  set E : ℝ := Real.exp ((L x) ^ F.c) with hEdef
  have hE0 : 0 < E := Real.exp_pos _
  have hcut : ((N x : ℕ) + 1 : ℝ) ≤ E / 2 := by
    have : ((N x : ℕ) : ℝ) + 1 ≤ (1 / 2) * Real.exp ((L x) ^ F.c) := hN
    rw [hEdef]
    linarith
  have h1E : (1 : ℝ) ≤ F.vMin / (4 * (J : ℝ) + 4) * E := by
    have h2' := h2
    simp only [Real.rpow_zero] at h2'
    simpa [Erdos821.Blueprint.Analytic.L, Erdos821.Blueprint.Graph.L, hEdef] using h2'
  have h4J : 4 * (J : ℝ) + 4 ≤ F.vMin * E := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h1E
    linarith
  have hsmall : (J : ℝ) * (2 / (F.vMin * E)) ≤ 1 / 2 := by
    rw [show (J : ℝ) * (2 / (F.vMin * E)) = 2 * J / (F.vMin * E) by ring,
      div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨hV, hbase, hsum2, hCvb⟩ := hxG x hxG' P hP
  have hmb := tiltedMu_group_mass_bounds F P x (N x) hP hcut
  have hμ : ∀ (g : P.BigGroup) (q : P.Prime g.val), 0 < tiltedMu F P (N x) g.val q :=
    fun g q => ((hmb g).1 q).1
  have hmass1 : ∀ g : P.BigGroup, 1 ≤ ∑ q : P.Prime g.val, tiltedMu F P (N x) g.val q :=
    fun g => (hmb g).2.1
  have hmassJ : ∀ (g : P.BigGroup) (forb : Finset (P.Prime g.val)), forb.card ≤ J →
      (1 / 2 : ℝ) ≤ ∑ q ∈ Finset.univ.filter (fun q => q ∉ forb), tiltedMu F P (N x) g.val q :=
    fun g forb hcard => tiltedMass_avoiding_finite_set_ge_half F P x (N x) hP hcut g forb J
      hcard hsmall
  set CG : ℝ := (Real.exp (4 * max 1 F.vMax * r.v / r.rho)) ^ P.bigGroups.card with hCGdef
  have hCG0 : 0 ≤ CG := pow_nonneg (Real.exp_pos _).le _
  have hL0 : 0 < L x := by linarith
  have hCE0 : 0 ≤ (L x) ^ Ca := Real.rpow_nonneg hL0.le _
  have hG : ∀ (i : Fin (N x + 1)) (s : P.MemoryState (J + F.ell)),
      Summable (fun t => absoluteScaledMemoryGhostKernel F J (N x) r.rho 1 i s t *
        P.memoryWeight r.v t) ∧
      (∑' t, absoluteScaledMemoryGhostKernel F J (N x) r.rho 1 i s t * P.memoryWeight r.v t) ≤
        CG * P.memoryWeight r.v s := by
    intro i s
    have h := hGR F P J (N x) r hV hbase hsum2 1 (Or.inl rfl) i s
    exact ⟨h.1, h.2.1⟩
  have hEw := hxE x hxE' P hP (majorantModel A)
    (by rw [majorantModel_patternMass]; exact hA) theta
  have hE : ∀ (i : Fin (N x)) (s : P.MemoryState (J + F.ell)),
      Summable (fun t => absoluteMemoryEdgeKernel (majorantModel A) (N x) r.rho theta i .all s t *
        P.memoryWeight r.v t) ∧
      (∑' t, absoluteMemoryEdgeKernel (majorantModel A) (N x) r.rho theta i .all s t *
        P.memoryWeight r.v t) ≤ (L x) ^ Ca * P.memoryWeight r.v s := by
    intro i s
    have h := (hEw i).1 s
    have heq : (fun t => ‖((absoluteMemoryEdgeKernel (majorantModel A) (N x) r.rho theta i .all
        s t : ℝ) : ℂ)‖ * P.memoryWeight r.v t) =
        (fun t => absoluteMemoryEdgeKernel (majorantModel A) (N x) r.rho theta i .all s t *
          P.memoryWeight r.v t) := by
      funext t
      rw [Complex.norm_real, Real.norm_of_nonneg
        (Erdos821.P3Tail.edgeKernel_nonneg _ _ _ _ _ _ _)]
    rw [heq] at h
    exact h
  have hIBM := hxB x hxB' P hP m A
  have hIBM0 : 0 ≤ initialMemoryBoundaryMass A (N x) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hv : 1 ≤ r.v := r.v_gt.le
  have hY0 : 0 ≤ (16 / (F.vMin * E)) ^ birthRank pi := by positivity
  calc highRankHistoryExpression A (N x) (memoryCutoff x) r.rho theta pi
      ≤ ∑ values : PivotAssignment pi hpi, ∑' H : MemoryHistory A (N x),
          (if H.Valid ∧ H.Truncated (memoryCutoff x) ∧
              Prescribed (memoryCutoff x) H (performedAddressSet pi) (blockTarget pi hpi values)
            then ‖H.Weight r.rho theta‖ else 0) :=
        highRank_le_assign A (N x) (memoryCutoff x) r.rho theta pi hpi
    _ ≤ ∑ values : PivotAssignment pi hpi,
          CG ^ (N x + 1) * ((L x) ^ Ca) ^ (N x) * initialMemoryBoundaryMass A (N x) *
            ∏ j ∈ performedAddressSet pi, 2 * muHat F P (N x)
              (birthAddressGroup ((Fintype.equivFin _).symm j)) (blockTarget pi hpi values j) :=
        Finset.sum_le_sum fun values _ => prescribed_sum_le A (N x) (memoryCutoff x) r.rho theta
          r.v CG ((L x) ^ Ca) hv hCG0 hCE0 hμ hmass1 hmassJ hG hE (performedAddressSet pi)
          (blockTarget pi hpi values)
    _ = CG ^ (N x + 1) * ((L x) ^ Ca) ^ (N x) * initialMemoryBoundaryMass A (N x) *
          ∑ values : PivotAssignment pi hpi, ∏ j ∈ performedAddressSet pi, 2 * muHat F P (N x)
              (birthAddressGroup ((Fintype.equivFin _).symm j)) (blockTarget pi hpi values j) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ CG ^ (N x + 1) * ((L x) ^ Ca) ^ (N x) * initialMemoryBoundaryMass A (N x) *
          (16 / (F.vMin * E)) ^ birthRank pi :=
        mul_le_mul_of_nonneg_left (assign_sum_le x hP hcut pi hpi)
          (mul_nonneg (mul_nonneg (pow_nonneg hCG0 _) (pow_nonneg hCE0 _)) hIBM0)
    _ ≤ (L x) ^ ((Cv + max Ca 0 + 1) * ((N x + 1 : ℕ) : ℝ)) *
          (16 / (F.vMin * E)) ^ birthRank pi :=
        scalar_absorb (L x) CG Cv Ca (initialMemoryBoundaryMass A (N x)) _ (N x) hL2' hCG0 hCvb
          hIBM0 hIBM hY0
    _ = _ := by rw [div_div]
end Erdos821.P3High
end
end

section
open Erdos821.Blueprint.Graph
theorem Erdos821.S2Core.HighRankMemoryTask_proof (F: FixedData) (r: MemoryParameters F) :
    Erdos821.S2Core.HighRankMemoryTask F r :=
  Erdos821.P3High.highRank_of_boundary F r Erdos821.S2Empty.EmptyBoundaryMassTask_proof
example : ∀ (F : FixedData) (r : MemoryParameters F), Erdos821.S2Core.HighRankMemoryTask F r :=
  Erdos821.S2Core.HighRankMemoryTask_proof
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.S2Core
open Erdos821.Blueprint.Graph
variable {F: FixedData} {P: PrimeGroups} {J m: ℕ}
theorem distinct_history_guard_hasFiniteSupport {β: Type*} [Zero β]
    (A : Model F P J m) (n : ℕ) (guard : MemoryHistory A n → Prop)
    (f : MemoryHistory A n → β) :
    Function.HasFiniteSupport (fun H : MemoryHistory A n =>
      if H.Valid ∧ H.DistinctBirths ∧ guard H then f H else 0) := by
  have hf : Set.Finite {H : MemoryHistory A n | H.Valid ∧ H.DistinctBirths} :=
    @Set.toFinite (MemoryHistory A n) {H | H.Valid ∧ H.DistinctBirths}
      (MemoryHistory.valid_distinct_finite A n)
  apply hf.subset
  intro H hH
  change (if H.Valid ∧ H.DistinctBirths ∧ guard H then f H else 0) ≠ 0 at hH
  by_contra hn
  exact hH (ite_eq_right (fun hp => hn ⟨hp.1, hp.2.1⟩))
def memoryTailExpression (A: Model F P J m) (n B: ℕ) (rho theta: ℝ): ℂ :=
  ∑' H : MemoryHistory A n,
    if H.Valid ∧ H.DistinctBirths ∧ ¬ H.Truncated B then H.Weight rho theta else 0
theorem memoryTailExpression_summable (A: Model F P J m) (n B: ℕ) (rho theta: ℝ) :
    Summable (fun H : MemoryHistory A n =>
      if H.Valid ∧ H.DistinctBirths ∧ ¬ H.Truncated B then H.Weight rho theta else 0) := by
  apply summable_of_hasFiniteSupport
  convert distinct_history_guard_hasFiniteSupport A n (fun H => ¬ H.Truncated B)
    (fun H => H.Weight rho theta) using 1
  ext H
  by_cases h : H.Valid ∧ H.DistinctBirths ∧ ¬ H.Truncated B <;> simp [h]
theorem memoryTailExpression_abs_summable (A: Model F P J m) (n B: ℕ) (rho theta: ℝ) :
    Summable (fun H : MemoryHistory A n =>
      if H.Valid ∧ H.DistinctBirths ∧ ¬ H.Truncated B then ‖H.Weight rho theta‖ else 0) := by
  apply summable_of_hasFiniteSupport
  convert distinct_history_guard_hasFiniteSupport A n (fun H => ¬ H.Truncated B)
    (fun H => ‖H.Weight rho theta‖) using 1
  ext H
  by_cases h : H.Valid ∧ H.DistinctBirths ∧ ¬ H.Truncated B <;> simp [h]
theorem truncatedDistinctMemoryExpression_summable (A: Model F P J m) (n B: ℕ)
    (rho theta : ℝ) :
    Summable (fun H : MemoryHistory A n =>
      if H.Valid ∧ H.Truncated B ∧ H.DistinctBirths then H.Weight rho theta else 0) := by
  apply summable_of_hasFiniteSupport
  convert distinct_history_guard_hasFiniteSupport A n (fun H => H.Truncated B)
    (fun H => H.Weight rho theta) using 1
  ext H
  by_cases hv : H.Valid <;> by_cases hd : H.DistinctBirths <;> by_cases ht : H.Truncated B <;>
    simp [hv, hd, ht]
theorem distinctMemoryExpression_split (A: Model F P J m) (n B: ℕ) (rho theta: ℝ) :
    distinctMemoryExpression A n rho theta =
      truncatedDistinctMemoryExpression A n B rho theta + memoryTailExpression A n B rho theta := by
  unfold distinctMemoryExpression truncatedDistinctMemoryExpression memoryTailExpression
  rw [← (truncatedDistinctMemoryExpression_summable A n B rho theta).tsum_add
    (memoryTailExpression_summable A n B rho theta)]
  apply tsum_congr
  intro H
  by_cases hv : H.Valid <;> by_cases hd : H.DistinctBirths <;> by_cases ht : H.Truncated B <;>
    simp [hv, hd, ht]
theorem memoryTailExpression_norm_le (A: Model F P J m) (n B: ℕ) (rho theta: ℝ) :
    ‖memoryTailExpression A n B rho theta‖ ≤
      ∑' H : MemoryHistory A n,
        if H.Valid ∧ H.DistinctBirths ∧ ¬ H.Truncated B then ‖H.Weight rho theta‖ else 0 := by
  let f (H : MemoryHistory A n) : ℂ :=
    if H.Valid ∧ H.DistinctBirths ∧ ¬ H.Truncated B then H.Weight rho theta else 0
  have hs : Summable (fun H => ‖f H‖) := by
    simpa only [f, apply_ite norm, norm_zero] using memoryTailExpression_abs_summable A n B rho theta
  simpa only [memoryTailExpression, f, apply_ite norm, norm_zero] using norm_tsum_le_tsum_norm hs
theorem distinctMemoryExpression_norm_le_cutoff (A: Model F P J m) (n B: ℕ)
    (rho v theta CG CE : ℝ) (hv : 1 ≤ v) (hCG : 0 ≤ CG) (hCE : 0 ≤ CE)
    (hG : ∀ (i : Fin (n + 1)) (s : P.MemoryState (J + F.ell)),
      Summable (fun t => absoluteScaledMemoryGhostKernel F J n rho 2 i s t * P.memoryWeight v t) ∧
      (∑' t, absoluteScaledMemoryGhostKernel F J n rho 2 i s t * P.memoryWeight v t) ≤
        CG * P.memoryWeight v s)
    (hE : ∀ (i : Fin n) (s : P.MemoryState (J + F.ell)),
      Summable (fun t => absoluteMemoryEdgeKernel A n rho theta i .all s t * P.memoryWeight v t) ∧
      (∑' t, absoluteMemoryEdgeKernel A n rho theta i .all s t * P.memoryWeight v t) ≤
        CE * P.memoryWeight v s) :
    ‖distinctMemoryExpression A n rho theta‖ ≤
      ‖truncatedDistinctMemoryExpression A n B rho theta‖ +
        (2 : ℝ) ^ (((n * ((J + F.ell) * Fintype.card P.BigGroup) : ℕ) : ℤ) - (B : ℤ)) *
          CG ^ (n + 1) * CE ^ n * initialMemoryBoundaryMass A n := by
  rw [distinctMemoryExpression_split A n B rho theta]
  apply (norm_add_le _ _).trans
  exact add_le_add le_rfl ((memoryTailExpression_norm_le A n B rho theta).trans
    (MemoryTailTask_proof F P J m n A rho v theta CG CE hv hCG hCE hG hE B))
end Erdos821.S2Core
end
end

section
noncomputable section
open scoped BigOperators
namespace Erdos821.S2Core
open Erdos821.Blueprint.Graph
variable {F: FixedData} {P: PrimeGroups} {J m: ℕ} (A: Model F P J m)
theorem averagedMoment_eq_closed (hPath: PhysicalPathExpansionTask)
    (r : ℕ) (hr : 0 < r) (X : ℝ) :
    A.averagedMoment r X =
      (Complex.ofReal (((dyad X).card : ℝ)⁻¹) *
        ∑ z ∈ dyad X, closedPhysicalExpression A (2 * r) z).re := by
  unfold Model.averagedMoment
  simp_rw [hPath F P J m r A hr]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  simp [dyad, div_eq_mul_inv, mul_comm]
theorem averagedMoment_replacement_bound (hPath: PhysicalPathExpansionTask)
    (r : ℕ) (hr : 0 < r) (X epsilon : ℝ)
    (hreplace : ∀ Q : ResiduePath A (2 * r), Q.Valid →
      |((dyad X).card : ℝ)⁻¹ * ∑ z ∈ dyad X,
          P.pathFactor (2 * r) (visitQ F.q (2 * r)) Q.offset Q.active z -
        P.residueExpectation (2 * r) (visitQ F.q (2 * r)) Q.offset Q.active| ≤
      epsilon * P.residueExpectation (2 * r) (visitQ F.q (2 * r)) Q.offset Q.active) :
    |A.averagedMoment r X - (closedResidueExpression A (2 * r)).re| ≤
      epsilon * closedAbsoluteResidueExpression A (2 * r) := by
  rw [averagedMoment_eq_closed A hPath r hr X]
  have hn := closed_replacement_bound A (2 * r) X epsilon hreplace
  have hreal := Complex.abs_re_le_norm
    (Complex.ofReal (((dyad X).card : ℝ)⁻¹) *
      (∑ z ∈ dyad X, closedPhysicalExpression A (2 * r) z) -
      closedResidueExpression A (2 * r))
  simpa only [Complex.sub_re] using hreal.trans hn
end Erdos821.S2Core
end
end

section
noncomputable section
open scoped BigOperators
namespace Erdos821.S2Core
open Erdos821.Blueprint.Graph
variable {F: FixedData} {P: PrimeGroups} {J m: ℕ}
theorem full_memory_norm_le_two (A: Model F P J m) (n B: ℕ)
    (rho v theta CG CE U V : ℝ) (hv : 1 ≤ v) (hCG : 0 ≤ CG) (hCE : 0 ≤ CE)
    (hG : ∀ (i : Fin (n + 1)) (s : P.MemoryState (J + F.ell)),
      Summable (fun t => absoluteScaledMemoryGhostKernel F J n rho 2 i s t * P.memoryWeight v t) ∧
      (∑' t, absoluteScaledMemoryGhostKernel F J n rho 2 i s t * P.memoryWeight v t) ≤
        CG * P.memoryWeight v s)
    (hE : ∀ (i : Fin n) (s : P.MemoryState (J + F.ell)),
      Summable (fun t => absoluteMemoryEdgeKernel A n rho theta i .all s t * P.memoryWeight v t) ∧
      (∑' t, absoluteMemoryEdgeKernel A n rho theta i .all s t * P.memoryWeight v t) ≤
        CE * P.memoryWeight v s)
    (hTrunc : ‖truncatedDistinctMemoryExpression A n B rho theta‖ ≤ U)
    (hCost : CG ^ (n + 1) * CE ^ n * initialMemoryBoundaryMass A n ≤ V)
    (hGain : (2 : ℝ) ^ (((n * ((J + F.ell) * Fintype.card P.BigGroup) : ℕ) : ℤ) - (B : ℤ)) * V ≤ U) :
    ‖distinctMemoryExpression A n rho theta‖ ≤ 2 * U := by
  have hpow : 0 ≤ (2 : ℝ) ^
      (((n * ((J + F.ell) * Fintype.card P.BigGroup) : ℕ) : ℤ) - (B : ℤ)) :=
    zpow_nonneg (by norm_num) _
  have ht : (2 : ℝ) ^
        (((n * ((J + F.ell) * Fintype.card P.BigGroup) : ℕ) : ℤ) - (B : ℤ)) *
        CG ^ (n + 1) * CE ^ n * initialMemoryBoundaryMass A n ≤ U := by
    calc
      _ = (2 : ℝ) ^
          (((n * ((J + F.ell) * Fintype.card P.BigGroup) : ℕ) : ℤ) - (B : ℤ)) *
          (CG ^ (n + 1) * CE ^ n * initialMemoryBoundaryMass A n) := by ring
      _ ≤ (2 : ℝ) ^
          (((n * ((J + F.ell) * Fintype.card P.BigGroup) : ℕ) : ℤ) - (B : ℤ)) * V :=
        mul_le_mul_of_nonneg_left hCost hpow
      _ ≤ U := hGain
  exact (distinctMemoryExpression_norm_le_cutoff A n B rho v theta CG CE hv hCG hCE hG hE).trans
    ((add_le_add hTrunc ht).trans_eq (by ring))
theorem averagedMoment_le_of_bounds (hPath: PhysicalPathExpansionTask)
    (A : Model F P J m) (r : ℕ) (hr : 0 < r) (X epsilon C D : ℝ) (heps : 0 ≤ epsilon)
    (hreplace : ∀ Q : ResiduePath A (2 * r), Q.Valid →
      |((dyad X).card : ℝ)⁻¹ * ∑ z ∈ dyad X,
          P.pathFactor (2 * r) (visitQ F.q (2 * r)) Q.offset Q.active z -
        P.residueExpectation (2 * r) (visitQ F.q (2 * r)) Q.offset Q.active| ≤
      epsilon * P.residueExpectation (2 * r) (visitQ F.q (2 * r)) Q.offset Q.active)
    (hClosed : ‖closedResidueExpression A (2 * r)‖ ≤ C)
    (hAbs : closedAbsoluteResidueExpression A (2 * r) ≤ D) :
    A.averagedMoment r X ≤ C + epsilon * D := by
  have hdiff := averagedMoment_replacement_bound A hPath r hr X epsilon hreplace
  have hreal := Complex.re_le_norm (closedResidueExpression A (2 * r))
  have habs := le_abs_self (A.averagedMoment r X - (closedResidueExpression A (2 * r)).re)
  have he : A.averagedMoment r X ≤ ‖closedResidueExpression A (2 * r)‖ +
      |A.averagedMoment r X - (closedResidueExpression A (2 * r)).re| := by linarith
  exact he.trans (add_le_add hClosed (hdiff.trans (mul_le_mul_of_nonneg_left hAbs heps)))
end Erdos821.S2Core
end
end

section
noncomputable section
namespace Erdos821.S2Full
open Erdos821.Blueprint.Graph
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
theorem FullMemoryNormTask_proof (F: FixedData) (r: MemoryParameters F) :
    Erdos821.S2Core.FullMemoryNormTask F r := by
  intro hGA hBoundary hEdge hTruncated hAbsorb E hE
  have hEplus : 0 < E + 1 := by linarith
  obtain ⟨Cv, hCv, xg, hGx⟩ := hGA
  obtain ⟨Eid, hEid, hTruncatedAt⟩ := hTruncated (E + 1) hEplus
  refine ⟨Eid, hEid, ?_⟩
  intro m C₁
  obtain ⟨J₀, hJ₀⟩ := hTruncatedAt m C₁
  obtain ⟨Ca, hCa⟩ := hEdge m C₁
  refine ⟨J₀, ?_⟩
  intro J hJ C₂
  obtain ⟨xtr, hxtr⟩ := hJ₀ J hJ C₂
  obtain ⟨xa, hxa⟩ := hCa J
  obtain ⟨xb, hxb⟩ := hBoundary F J
  let Ccap : ℝ := F.C₀ * ((J + F.ell : ℕ) : ℝ)
  let Cpath : ℝ := Cv + max Ca 0 + 1
  have hJellNat : 0 < J + F.ell := by
    have hell := F.ell_pos
    omega
  have hJell : 0 < ((J + F.ell : ℕ) : ℝ) := by exact_mod_cast hJellNat
  have hCcap : 0 < Ccap := by
    dsimp [Ccap]
    exact mul_pos F.C₀_pos hJell
  have hCpath : 0 ≤ Cpath := by
    dsimp [Cpath]
    have : 0 ≤ max Ca 0 := le_max_right _ _
    linarith [hCv]
  obtain ⟨xtail, hxtail⟩ := hAbsorb Ccap Cpath (E + 1) hCcap hCpath hEplus
  have hL_atTop : Filter.Tendsto (fun x : ℝ => L x) Filter.atTop Filter.atTop := by
    simpa [L] using Real.tendsto_log_atTop
  obtain ⟨xscale, hxscale⟩ :=
    Filter.eventually_atTop.1 (hL_atTop.eventually_ge_atTop (2 : ℝ))
  let x3 : ℝ := max xtail xscale
  let x2 : ℝ := max xtr x3
  let x1 : ℝ := max xa x2
  let xlower : ℝ := max xb x1
  let x₀ : ℝ := max xg xlower
  refine ⟨x₀, ?_⟩
  intro x hx P hP A hA hk0 hk hId theta
  have hxlower : xlower ≤ x := (le_max_right xg xlower).trans hx
  have hx1 : x1 ≤ x := (le_max_right xb x1).trans hxlower
  have hx2 : x2 ≤ x := (le_max_right xa x2).trans hx1
  have hx3 : x3 ≤ x := (le_max_right xtr x3).trans hx2
  have hxg : xg ≤ x := (le_max_left xg xlower).trans hx
  have hxbx : xb ≤ x := (le_max_left xb x1).trans hxlower
  have hxax : xa ≤ x := (le_max_left xa x2).trans hx1
  have hxtrx : xtr ≤ x := (le_max_left xtr x3).trans hx2
  have hxtailx : xtail ≤ x := (le_max_left xtail xscale).trans hx3
  have hxscalex : xscale ≤ x := (le_max_right xtail xscale).trans hx3
  have hLtwo : 2 ≤ L x := hxscale x hxscalex
  have hLone : 1 ≤ L x := by linarith
  have hLpos : 0 < L x := by linarith
  have hNpos : 1 ≤ N x := by
    have hR : 1 ≤ R x := by
      dsimp [R]
      exact Nat.one_le_ceil_iff.mpr
        (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1)
          (Real.one_le_rpow hLone (by norm_num : (0 : ℝ) ≤ (52 : ℝ) / 100)))
    dsimp [N]
    omega
  have hNreal : 1 ≤ (N x : ℝ) := by exact_mod_cast hNpos
  obtain ⟨hV, hBase, hMu, hCGle⟩ := hGx x hxg P hP
  let CG : ℝ :=
    (Real.exp (4 * max 1 F.vMax * r.v / r.rho)) ^ P.bigGroups.card
  let CE : ℝ := (L x) ^ Ca
  let Cedge : ℝ := max Ca 0
  let U : ℝ := (L x) ^ (-(E + 1) * (N x : ℝ))
  let V : ℝ := (L x) ^ (Cpath * (N x + 1 : ℕ))
  have hCG0 : 0 ≤ CG := by
    dsimp [CG]
    exact pow_nonneg (Real.exp_pos _).le _
  have hCE0 : 0 ≤ CE := by
    dsimp [CE]
    exact Real.rpow_nonneg hLpos.le _
  have hCedge0 : 0 ≤ Cedge := le_max_right _ _
  have hCGbound : CG ≤ (L x) ^ Cv := by
    simpa [CG] using hCGle
  have hCEbound : CE ≤ (L x) ^ Cedge := by
    dsimp [CE, Cedge]
    exact Real.rpow_le_rpow_of_exponent_le hLone (le_max_left Ca 0)
  have hVpos : ∀ g, 0 < P.V g ∧ P.V g ≤ F.vMax := hV
  have hBasepos : ∀ g : P.BigGroup, ∀ p : P.Prime g.val,
      0 < baselinePrime F (N x) p.val := hBase
  have hMuBound : ∀ g : P.BigGroup,
      (∑ p : P.Prime g.val, tiltedMu F P (N x) g.val p) ≤ 2 := hMu
  have hGhostRows :
      ∀ (i : Fin (N x + 1)) (s : P.MemoryState (J + F.ell)),
        Summable (fun t =>
          Erdos821.S2Core.absoluteScaledMemoryGhostKernel F J (N x) r.rho 2 i s t *
            P.memoryWeight r.v t) ∧
        (∑' t,
          Erdos821.S2Core.absoluteScaledMemoryGhostKernel F J (N x) r.rho 2 i s t *
            P.memoryWeight r.v t) ≤ CG * P.memoryWeight r.v s := by
    intro i s
    have hrow := Erdos821.S2Core.GhostRowsTask_proof F P J (N x) r
      hV hBase hMu (2 : ℝ) (Or.inr rfl) i s
    exact ⟨hrow.1, by simpa [CG] using hrow.2.1⟩
  have hEdgeRows :
      ∀ (i : Fin (N x)) (s : P.MemoryState (J + F.ell)),
        Summable (fun t =>
          Erdos821.S2Core.absoluteMemoryEdgeKernel A (N x) r.rho theta i .all s t *
            P.memoryWeight r.v t) ∧
        (∑' t,
          Erdos821.S2Core.absoluteMemoryEdgeKernel A (N x) r.rho theta i .all s t *
            P.memoryWeight r.v t) ≤ CE * P.memoryWeight r.v s := by
    intro i s
    have hW : WeightedBounds (P.memoryMass F J (N x)) (P.memoryWeight r.v)
        (fun s t => (Erdos821.S2Core.absoluteMemoryEdgeKernel A (N x) r.rho theta i
          .all s t : ℂ)) ((L x) ^ Ca) := hxa x hxax P hP A hA theta i
    have hrow := hW.1 s
    have hnorm (t : P.MemoryState (J + F.ell)) :
        ‖(Erdos821.S2Core.absoluteMemoryEdgeKernel A (N x) r.rho theta i
          .all s t : ℂ)‖ =
          Erdos821.S2Core.absoluteMemoryEdgeKernel A (N x) r.rho theta i .all s t :=
      Erdos821.P3Edge.norm_cast_absolute A (N x) r.rho theta i s t
    refine ⟨?_, ?_⟩
    · simpa only [hnorm] using hrow.1
    · simpa only [hnorm, CE] using hrow.2
  have hboundary :
      Erdos821.S2Core.initialMemoryBoundaryMass A (N x) ≤ 2 := hxb x hxbx P hP m A
  let cap : ℕ := N x * ((J + F.ell) * Fintype.card P.BigGroup)
  have hcard : (Fintype.card P.BigGroup : ℝ) = (P.bigGroups.card : ℝ) := by
    congr 1
    simp only [PrimeGroups.bigGroups, Fintype.card_subtype]
  have hbig : (Fintype.card P.BigGroup : ℝ) ≤ F.C₀ * T x := by
    rw [hcard]
    exact hP.2.2.2.1
  have hcap : (cap : ℝ) ≤ Ccap * (N x : ℝ) * T x := by
    calc
      (cap : ℝ) = (N x : ℝ) * ((J + F.ell : ℕ) : ℝ) *
          (Fintype.card P.BigGroup : ℝ) := by
            simp [cap, Nat.cast_mul, Nat.cast_add, mul_assoc]
      _ ≤ (N x : ℝ) * ((J + F.ell : ℕ) : ℝ) * (F.C₀ * T x) :=
        mul_le_mul_of_nonneg_left hbig (by positivity)
      _ = Ccap * (N x : ℝ) * T x := by
        dsimp [Ccap]
        ring
  have hgain :
      (2 : ℝ) ^ (((N x * ((J + F.ell) * Fintype.card P.BigGroup) : ℕ) : ℤ) -
        (memoryCutoff x : ℤ)) * V ≤ U := by
    simpa [cap, U, V] using hxtail x hxtailx cap hcap
  have htrunc :
      ‖Erdos821.S2Core.truncatedDistinctMemoryExpression A (N x) (memoryCutoff x)
        r.rho theta‖ ≤ U := by
    simpa [U] using hxtr x hxtrx P hP A hA hk0 hk hId theta
  have hpathcost : CG ^ (N x + 1) * CE ^ (N x) *
      Erdos821.S2Core.initialMemoryBoundaryMass A (N x) ≤ V := by
    have hCGpow : CG ^ (N x + 1) ≤ ((L x) ^ Cv) ^ (N x + 1) :=
      pow_le_pow_left₀ hCG0 hCGbound _
    have hCEpow : CE ^ (N x) ≤ ((L x) ^ Cedge) ^ (N x) :=
      pow_le_pow_left₀ hCE0 hCEbound _
    have hproduct : CG ^ (N x + 1) * CE ^ (N x) ≤
        ((L x) ^ Cv) ^ (N x + 1) * ((L x) ^ Cedge) ^ (N x) :=
      mul_le_mul hCGpow hCEpow (pow_nonneg hCE0 _)
        (pow_nonneg (Real.rpow_nonneg hLpos.le _) _)
    have hpower : ((L x) ^ Cv) ^ (N x + 1) * ((L x) ^ Cedge) ^ (N x) =
        (L x) ^ (Cv * (N x + 1 : ℕ) + Cedge * (N x : ℝ)) := by
      rw [← Real.rpow_natCast ((L x) ^ Cv) (N x + 1),
        ← Real.rpow_natCast ((L x) ^ Cedge) (N x)]
      rw [← Real.rpow_mul hLpos.le Cv (N x + 1 : ℕ),
        ← Real.rpow_mul hLpos.le Cedge (N x : ℝ)]
      rw [← Real.rpow_add hLpos]
    have halpha :
        Cv * (N x + 1 : ℕ) + Cedge * (N x : ℝ) + 1 ≤
          Cpath * (N x + 1 : ℕ) := by
      change Cv * (N x + 1 : ℕ) + Cedge * (N x : ℝ) + 1 ≤
        (Cv + Cedge + 1) * (N x + 1 : ℕ)
      push_cast
      have hn : 0 ≤ (N x : ℝ) := Nat.cast_nonneg _
      nlinarith [hCedge0]
    have htwo :
        2 * (L x) ^ (Cv * (N x + 1 : ℕ) + Cedge * (N x : ℝ)) ≤ V := by
      calc
        2 * (L x) ^ (Cv * (N x + 1 : ℕ) + Cedge * (N x : ℝ)) ≤
            (L x) ^ (Cv * (N x + 1 : ℕ) + Cedge * (N x : ℝ) + 1) := by
          let alpha : ℝ := Cv * (N x + 1 : ℕ) + Cedge * (N x : ℝ)
          have hnonneg : 0 ≤ (L x) ^ alpha := Real.rpow_nonneg hLpos.le _
          have hmul : 2 * (L x) ^ alpha ≤ (L x) * (L x) ^ alpha :=
            mul_le_mul_of_nonneg_right hLtwo hnonneg
          have hpowadd : (L x) ^ alpha * (L x) = (L x) ^ (alpha + 1) := by
            simpa only [Real.rpow_one] using (Real.rpow_add hLpos alpha 1).symm
          calc
            _ = 2 * (L x) ^ alpha := by dsimp [alpha]
            _ ≤ (L x) * (L x) ^ alpha := hmul
            _ = (L x) ^ alpha * (L x) := by ring
            _ = (L x) ^ (alpha + 1) := hpowadd
            _ = _ := by dsimp [alpha]
        _ ≤ V := by
          dsimp [V]
          exact Real.rpow_le_rpow_of_exponent_le hLone halpha
    have hfac0 : 0 ≤ CG ^ (N x + 1) * CE ^ (N x) :=
      mul_nonneg (pow_nonneg hCG0 _) (pow_nonneg hCE0 _)
    calc
      CG ^ (N x + 1) * CE ^ (N x) *
          Erdos821.S2Core.initialMemoryBoundaryMass A (N x) ≤
        CG ^ (N x + 1) * CE ^ (N x) * 2 :=
          mul_le_mul_of_nonneg_left hboundary hfac0
      _ = 2 * (CG ^ (N x + 1) * CE ^ (N x)) := by ring
      _ ≤ 2 * (((L x) ^ Cv) ^ (N x + 1) * ((L x) ^ Cedge) ^ (N x)) :=
        mul_le_mul_of_nonneg_left hproduct (by norm_num)
      _ = 2 * (L x) ^ (Cv * (N x + 1 : ℕ) + Cedge * (N x : ℝ)) := by rw [hpower]
      _ ≤ V := htwo
  have hfull := Erdos821.S2Core.full_memory_norm_le_two A (N x) (memoryCutoff x)
    r.rho r.v theta CG CE U V (by linarith [r.v_gt]) hCG0 hCE0 hGhostRows hEdgeRows
    htrunc hpathcost hgain
  have hLpow : 2 ≤ (L x) ^ (N x : ℝ) := by
    calc
      2 ≤ L x := hLtwo
      _ = (L x) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (L x) ^ (N x : ℝ) := Real.rpow_le_rpow_of_exponent_le hLone hNreal
  have hinv : (L x) ^ (-(N x : ℝ)) ≤ (1 / 2 : ℝ) := by
    rw [Real.rpow_neg hLpos.le]
    simpa [one_div] using
      (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hLpow)
  have habsorb : 2 * U ≤ (L x) ^ (-E * (N x : ℝ)) := by
    have hexp : -(E + 1) * (N x : ℝ) =
        -E * (N x : ℝ) + (-(N x : ℝ)) := by ring
    change 2 * (L x) ^ (-(E + 1) * (N x : ℝ)) ≤ _
    rw [hexp, Real.rpow_add hLpos]
    calc
      2 * ((L x) ^ (-E * (N x : ℝ)) * (L x) ^ (-(N x : ℝ))) =
          (L x) ^ (-E * (N x : ℝ)) *
            (2 * (L x) ^ (-(N x : ℝ))) := by ring
      _ ≤ (L x) ^ (-E * (N x : ℝ)) * 1 :=
        mul_le_mul_of_nonneg_left (by nlinarith [hinv])
          (Real.rpow_nonneg hLpos.le _)
      _ = (L x) ^ (-E * (N x : ℝ)) := by ring
  exact hfull.trans habsorb

end Erdos821.S2Full
end
end

section
noncomputable section
open scoped BigOperators
open Filter
open Erdos821.Blueprint.Graph
open scoped Classical
namespace Erdos821.P3Core
lemma L_rpow_052_mul_rpow_div_eq_inv {x d: ℝ} (hL: 1 ≤ L x) :
    (L x) ^ ((52 : ℝ) / 100) * (L x) ^ d / L x =
      ((L x) ^ ((48 : ℝ) / 100 - d))⁻¹ := by
  have hLpos : 0 < L x := by linarith
  calc
    (L x) ^ ((52 : ℝ) / 100) * (L x) ^ d / L x =
        (L x) ^ (((52 : ℝ) / 100) + d) / L x := by
          rw [← Real.rpow_add hLpos]
    _ = (L x) ^ (((52 : ℝ) / 100 + d) - 1) := by
          simpa [Real.rpow_one] using
            (Real.rpow_sub hLpos (((52 : ℝ) / 100) + d) 1).symm
    _ = (L x) ^ (-( ((48 : ℝ) / 100 - d))) := by congr 1; ring
    _ = ((L x) ^ ((48 : ℝ) / 100 - d))⁻¹ := by
          rw [Real.rpow_neg hLpos.le]
lemma dyad_card_real_lower_of_two_le {X: ℝ} (hX: 2 ≤ X) :
    X / 2 ≤ ((dyad X).card : ℝ) := by
  have hlohi : (⌈X⌉ : ℤ) ≤ ⌈2 * X⌉ := Int.ceil_le_ceil (by linarith)
  have hcard : ((dyad X).card : ℝ) = (⌈2 * X⌉ : ℝ) - (⌈X⌉ : ℝ) := by
    dsimp [dyad]
    exact_mod_cast Int.card_Ico_of_le (⌈X⌉ : ℤ) ⌈2 * X⌉ hlohi
  have hhi : 2 * X ≤ (⌈2 * X⌉ : ℝ) := by exact_mod_cast (Int.le_ceil (2 * X))
  have hlo : (⌈X⌉ : ℝ) < X + 1 := by exact_mod_cast (Int.ceil_lt_add_one X)
  rw [hcard]
  linarith
lemma dyad_card_inv_le_exp_of_scale {x gamma X: ℝ} (hx: 0 < x)
    (hXpow : x ^ gamma ≤ X) (hXtwo : 2 ≤ X) :
    ((dyad X).card : ℝ)⁻¹ ≤ 2 * Real.exp (-gamma * L x) := by
  have hlen := dyad_card_real_lower_of_two_le hXtwo
  have hxpow : x ^ gamma = Real.exp (gamma * L x) :=
    by simpa [L, mul_comm] using (Real.rpow_def_of_pos hx gamma)
  have hbase : Real.exp (gamma * L x) / 2 ≤ (dyad X).card := by
    calc
      Real.exp (gamma * L x) / 2 = x ^ gamma / 2 := by rw [← hxpow]
      _ ≤ X / 2 := div_le_div_of_nonneg_right hXpow (by norm_num)
      _ ≤ (dyad X).card := hlen
  have hden : 0 < Real.exp (gamma * L x) / 2 := by positivity
  have hcard : 0 < ((dyad X).card : ℝ) := lt_of_lt_of_le hden hbase
  calc
    ((dyad X).card : ℝ)⁻¹ ≤ (Real.exp (gamma * L x) / 2)⁻¹ := by
      exact (inv_le_inv₀ hcard hden).2 hbase
    _ = 2 * Real.exp (-gamma * L x) := by
      calc
        (Real.exp (gamma * L x) / 2)⁻¹ = 2 / Real.exp (gamma * L x) := by
          rw [inv_div]
        _ = 2 * Real.exp (-gamma * L x) := by
          rw [div_eq_mul_inv, ← Real.exp_neg]
          ring_nf
lemma interval_modEq_count_error (a b r v: ℤ) (hr: 0 < r) (hab: a ≤ b) :
    abs ((({z ∈ Finset.Ico a b | z ≡ v [ZMOD r]}.card : ℝ)) -
      (Finset.Ico a b).card / (r : ℝ)) ≤ 1 := by
  let ya : ℚ := ((a - v : ℤ) : ℚ) / r
  let yb : ℚ := ((b - v : ℤ) : ℚ) / r
  have hy : ya ≤ yb := by
    dsimp [ya, yb]
    apply div_le_div_of_nonneg_right
    · exact_mod_cast (sub_le_sub_right hab v)
    · exact_mod_cast hr.le
  have hceil : ⌈ya⌉ ≤ ⌈yb⌉ := Int.ceil_le_ceil hy
  have hcount :
      (({z ∈ Finset.Ico a b | z ≡ v [ZMOD r]}.card : ℤ)) = ⌈yb⌉ - ⌈ya⌉ := by
    have hc := Int.Ico_filter_modEq_card a b hr v
    have hc' :
        (({z ∈ Finset.Ico a b | z ≡ v [ZMOD r]}.card : ℤ)) =
          max (⌈yb⌉ - ⌈ya⌉) 0 := by
      simpa only [ya, yb, Int.cast_sub] using hc
    rw [max_eq_left (sub_nonneg.mpr hceil)] at hc'
    exact hc'
  have hcard : ((Finset.Ico a b).card : ℝ) = (b : ℝ) - a := by
    exact_mod_cast Int.card_Ico_of_le a b hab
  have hcountR :
      (({z ∈ Finset.Ico a b | z ≡ v [ZMOD r]}.card : ℝ)) =
        (⌈yb⌉ : ℝ) - ⌈ya⌉ := by
    exact_mod_cast hcount
  have hya : (ya : ℝ) ≤ (⌈ya⌉ : ℝ) := by
    exact_mod_cast Int.le_ceil ya
  have hyb : (yb : ℝ) ≤ (⌈yb⌉ : ℝ) := by
    exact_mod_cast Int.le_ceil yb
  have hya' : (⌈ya⌉ : ℝ) < ya + 1 := by
    exact_mod_cast Int.ceil_lt_add_one ya
  have hyb' : (⌈yb⌉ : ℝ) < yb + 1 := by
    exact_mod_cast Int.ceil_lt_add_one yb
  have hyaR : (ya : ℝ) = ((a : ℝ) - v) / r := by
    dsimp [ya]
    push_cast
    ring
  have hybR : (yb : ℝ) = ((b : ℝ) - v) / r := by
    dsimp [yb]
    push_cast
    ring
  have hratio : (Finset.Ico a b).card / (r : ℝ) = (yb : ℝ) - ya := by
    rw [hcard, hyaR, hybR]
    ring
  rw [hcountR, hratio]
  rw [abs_le]
  constructor <;> linarith
lemma interval_crt_modEq_count_error {ι: Type*} [DecidableEq ι]
    (s : Finset ι) (m : ι → ℕ) (hm : ∀ i ∈ s, 0 < m i)
    (hc : Pairwise (Function.onFun Nat.Coprime (fun i : {i // i ∈ s} => m i.1)))
    (r : (i : {i // i ∈ s}) → ZMod (m i.1))
    (a b : ℤ) (hab : a ≤ b) :
    abs ((({z ∈ Finset.Ico a b | ∀ i : {i // i ∈ s},
        (z : ZMod (m i.1)) = r i}.card : ℝ)) -
      (Finset.Ico a b).card /
        (∏ i : {i // i ∈ s}, m i.1 : ℝ)) ≤ 1 := by
  classical
  let Q : ℕ := ∏ i : {i // i ∈ s}, m i.1
  let e := ZMod.prodEquivPi (fun i : {i // i ∈ s} => m i.1) hc
  let y : (i : {i // i ∈ s}) → ZMod (m i.1) := r
  let c : ZMod Q := e.symm y
  let v : ℤ := c.val
  have hQ : 0 < Q := by
    dsimp [Q]
    apply Finset.prod_pos
    intro i hi
    exact hm i.1 i.2
  have : NeZero Q := ⟨Nat.ne_of_gt hQ⟩
  have hcval : (v : ZMod Q) = c := by
    dsimp [v]
    norm_cast
    exact ZMod.natCast_zmod_val c
  have happly : ∀ z : ℤ, ∀ i : {i // i ∈ s},
      e (z : ZMod Q) i = (z : ZMod (m i.1)) := by
    intro z i
    have he := map_intCast e z
    exact congrFun he i
  have hcoord (z : ℤ) :
      (e (z : ZMod Q) = y) ↔ ∀ i : {i // i ∈ s},
        (z : ZMod (m i.1)) = r i := by
    constructor
    · intro hz i
      have hi := congrFun hz i
      rw [happly z i] at hi
      simpa [y] using hi
    · intro hz
      funext i
      rw [happly z i]
      simpa [y] using hz i
  have hclass (z : ℤ) :
      (e (z : ZMod Q) = y) ↔ z ≡ v [ZMOD (Q : ℤ)] := by
    have hEq : (e (z : ZMod Q) = y) ↔ (z : ZMod Q) = c := by
      constructor
      · intro hz
        apply e.injective
        exact hz.trans (e.apply_symm_apply y).symm
      · intro hz
        rw [hz]
        exact e.apply_symm_apply y
    rw [hEq, ← hcval]
    exact ZMod.intCast_eq_intCast_iff z v Q
  have hfilter :
      {z ∈ Finset.Ico a b | ∀ i : {i // i ∈ s},
        (z : ZMod (m i.1)) = r i} =
      {z ∈ Finset.Ico a b | z ≡ v [ZMOD (Q : ℤ)]} := by
    ext z
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hz, hres⟩
      exact ⟨hz, (hclass z).1 ((hcoord z).2 hres)⟩
    · rintro ⟨hz, hres⟩
      exact ⟨hz, (hcoord z).1 ((hclass z).2 hres)⟩
  rw [hfilter]
  have hr : 0 < (Q : ℤ) := by exact_mod_cast hQ
  simpa [Q] using interval_modEq_count_error a b (Q : ℤ) v hr hab
section ElementarySymmetricLemmas
variable {ι: Type*}
def elementarySymmetric (x: ι → ℝ) (s: Finset ι) (k: ℕ): ℝ :=
  ∑ t ∈ s.powersetCard k, ∏ i ∈ t, x i
lemma elementarySymmetric_nonneg [DecidableEq ι] (x: ι → ℝ) (s: Finset ι)
    (k : ℕ) (hx : ∀ i ∈ s, 0 ≤ x i) : 0 ≤ elementarySymmetric x s k := by
  classical
  unfold elementarySymmetric
  apply Finset.sum_nonneg
  intro t ht
  apply Finset.prod_nonneg
  intro i hi
  exact hx i ((Finset.mem_powersetCard.mp ht).1 hi)
lemma elementarySymmetric_insert [DecidableEq ι] (x: ι → ℝ) (s: Finset ι)
    (a : ι) (ha : a ∉ s) (k : ℕ) :
    elementarySymmetric x (insert a s) (k + 1) =
      elementarySymmetric x s (k + 1) + x a * elementarySymmetric x s k := by
  classical
  rw [elementarySymmetric, Finset.powersetCard_succ_insert ha k]
  have hd : Disjoint (Finset.powersetCard (k + 1) s)
      ((Finset.powersetCard k s).image (insert a)) := by
    rw [Finset.disjoint_left]
    intro t ht ht'
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht'
    have hau : a ∈ insert a u := by simp
    exact ha ((Finset.mem_powersetCard.mp ht).1 hau)
  rw [Finset.sum_union hd]
  rw [Finset.sum_image]
  · simp only [elementarySymmetric]
    have hinner :
        (∑ t ∈ Finset.powersetCard k s, ∏ i ∈ insert a t, x i) =
          x a * (∑ t ∈ Finset.powersetCard k s, ∏ i ∈ t, x i) := by
      calc
        (∑ t ∈ Finset.powersetCard k s, ∏ i ∈ insert a t, x i) =
            ∑ t ∈ Finset.powersetCard k s, x a * (∏ i ∈ t, x i) := by
          apply Finset.sum_congr rfl
          intro t ht
          have hat : a ∉ t := Finset.notMem_mono (Finset.mem_powersetCard.mp ht).1 ha
          rw [Finset.prod_insert hat]
        _ = x a * (∑ t ∈ Finset.powersetCard k s, ∏ i ∈ t, x i) := by
          rw [Finset.mul_sum]
    rw [hinner]
  · intro t ht u hu htu
    have hts := (Finset.mem_powersetCard.mp ht).1
    have hus := (Finset.mem_powersetCard.mp hu).1
    have hat : a ∉ t := fun h => ha (hts h)
    have hau : a ∉ u := fun h => ha (hus h)
    apply Finset.ext
    intro z
    have hzmem : z ∈ insert a t ↔ z ∈ insert a u :=
      eq_iff_iff.mp (congrArg (fun w : Finset ι => z ∈ w) htu)
    by_cases hza : z = a
    · subst z
      simp [hat, hau]
    · simpa [hza] using hzmem
def inclusionTruncation (x: ι → ℝ) (s: Finset ι) (h: ℕ): ℝ :=
  ∑ k ∈ Finset.range (h + 1), (-1 : ℝ) ^ k * elementarySymmetric x s k
lemma elementarySymmetric_zero (x: ι → ℝ) (s: Finset ι) :
    elementarySymmetric x s 0 = 1 := by
  simp [elementarySymmetric]
lemma elementarySymmetric_empty (x: ι → ℝ) (k: ℕ) :
    elementarySymmetric x ∅ k = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst k
    simp [elementarySymmetric]
  · have hcard : (∅ : Finset ι).card < k := by simp; omega
    unfold elementarySymmetric
    rw [Finset.powersetCard_eq_empty.mpr hcard]
    simp [hk]
lemma inclusionTruncation_zero (x: ι → ℝ) (s: Finset ι) :
    inclusionTruncation x s 0 = 1 := by
  simp [inclusionTruncation, elementarySymmetric_zero]
lemma inclusionTruncation_succ (x: ι → ℝ) (s: Finset ι) (h: ℕ) :
    inclusionTruncation x s (h + 1) =
      inclusionTruncation x s h + (-1 : ℝ) ^ (h + 1) * elementarySymmetric x s (h + 1) := by
  simp [inclusionTruncation, Finset.sum_range_succ]
lemma inclusionTruncation_insert [DecidableEq ι] (x: ι → ℝ) (s: Finset ι)
    (a : ι) (ha : a ∉ s) (h : ℕ) :
    inclusionTruncation x (insert a s) (h + 1) =
      inclusionTruncation x s (h + 1) - x a * inclusionTruncation x s h := by
  induction h with
  | zero =>
      simp only [inclusionTruncation_succ, inclusionTruncation_zero,
        elementarySymmetric_insert x s a ha 0, elementarySymmetric_zero]
      ring
  | succ h ih =>
      rw [inclusionTruncation_succ x (insert a s) (h + 1), ih,
        elementarySymmetric_insert x s a ha (h + 1),
        inclusionTruncation_succ x s (h + 1), inclusionTruncation_succ x s h]
      simp only [pow_succ]
      ring
lemma inclusionTruncation_bonferroni [DecidableEq ι] (x: ι → ℝ) :
    ∀ s : Finset ι, (∀ i ∈ s, 0 ≤ x i ∧ x i ≤ 1) → ∀ h : ℕ,
      (h % 2 = 0 → ∏ i ∈ s, (1 - x i) ≤ inclusionTruncation x s h) ∧
      (h % 2 = 1 → inclusionTruncation x s h ≤ ∏ i ∈ s, (1 - x i)) := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty =>
      intro hx h
      constructor
      · intro _
        simp [inclusionTruncation, elementarySymmetric_empty]
      · intro _
        simp [inclusionTruncation, elementarySymmetric_empty]
  | @insert a s ha ih =>
      intro hx h
      have hxs : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ 1 := by
        intro i hi
        exact hx i (Finset.mem_insert_of_mem hi)
      have hxa := hx a (Finset.mem_insert_self a s)
      have ihall := ih hxs
      constructor
      · intro heven
        by_cases hzero : h = 0
        · subst h
          rw [inclusionTruncation_zero]
          simpa using (Finset.prod_le_one₀ (s := insert a s) (f := fun i => 1 - x i)
            (fun i hi => sub_nonneg.mpr (hx i hi).2)
            (fun i hi => by linarith [(hx i hi).1]))
        · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hzero
          have heven' : (k + 1) % 2 = 0 := by simpa using heven
          have hodd : k % 2 = 1 := by omega
          have hup := (ihall (k + 1)).1 heven'
          have hlo := (ihall k).2 hodd
          rw [inclusionTruncation_insert x s a ha k, Finset.prod_insert ha]
          nlinarith [mul_nonneg hxa.1 (sub_nonneg.mpr hlo)]
      · intro hodd
        have hzero : h ≠ 0 := by
          intro hh
          simp [hh] at hodd
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hzero
        have heven' : k % 2 = 0 := by omega
        have hodd' : (k + 1) % 2 = 1 := by simpa using hodd
        have hup := (ihall k).1 heven'
        have hlo := (ihall (k + 1)).2 hodd'
        rw [inclusionTruncation_insert x s a ha k, Finset.prod_insert ha]
        nlinarith [mul_nonneg hxa.1 (sub_nonneg.mpr hup)]
lemma pow_add_linear_lower (u v: ℝ) (hu: 0 ≤ u) (hv: 0 ≤ v) (n: ℕ) :
    u ^ (n + 1) + (n + 1 : ℝ) * v * u ^ n ≤ (u + v) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hmul := mul_le_mul_of_nonneg_right ih (add_nonneg hu hv)
      calc
        u ^ (n + 1 + 1) + (((n + 1 : ℕ) : ℝ) + 1) * v * u ^ (n + 1) ≤
            u ^ (n + 1 + 1) + (((n + 1 : ℕ) : ℝ) + 1) * v * u ^ (n + 1) +
              (n + 1 : ℝ) * v ^ 2 * u ^ n := by
          have hnonneg : 0 ≤ (n + 1 : ℝ) * v ^ 2 * u ^ n := by positivity
          linarith
        _ = (u ^ (n + 1) + (n + 1 : ℝ) * v * u ^ n) * (u + v) := by
          push_cast
          ring
        _ ≤ (u + v) ^ (n + 1) * (u + v) := hmul
        _ = (u + v) ^ (n + 1 + 1) := by rw [pow_succ]; ring
lemma pow_add_factorial_bound (u v: ℝ) (hu: 0 ≤ u) (hv: 0 ≤ v) (n: ℕ) :
    u ^ (n + 1) / ((n + 1).factorial : ℝ) +
      v * u ^ n / (n.factorial : ℝ) ≤
        (u + v) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  have hfact0 : 0 < (n.factorial : ℝ) := by positivity
  have hfact1 : 0 < ((n + 1).factorial : ℝ) := by positivity
  have hf : ((n + 1).factorial : ℝ) = (n + 1 : ℝ) * (n.factorial : ℝ) := by
    simp [Nat.factorial_succ]
  have hterm : v * u ^ n / (n.factorial : ℝ) =
      ((n + 1 : ℝ) * v * u ^ n) / ((n + 1).factorial : ℝ) := by
    rw [hf]
    field_simp
  rw [hterm, ← add_div]
  apply (div_le_div_iff₀ hfact1 hfact1).2
  have hpow := pow_add_linear_lower u v hu hv n
  have hmul : 0 ≤ ((u + v) ^ (n + 1) -
      (u ^ (n + 1) + (n + 1 : ℝ) * v * u ^ n)) * ((n + 1).factorial : ℝ) :=
    mul_nonneg (sub_nonneg.mpr hpow) hfact1.le
  nlinarith
lemma elementarySymmetric_bound [DecidableEq ι] (x: ι → ℝ) :
    ∀ s : Finset ι, (∀ i ∈ s, 0 ≤ x i) → ∀ k : ℕ,
      elementarySymmetric x s k ≤ (∑ i ∈ s, x i) ^ k / (k.factorial : ℝ) := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty =>
      intro hx k
      cases k with
      | zero => simp [elementarySymmetric]
      | succ k => simp [elementarySymmetric_empty]
  | @insert a s ha ih =>
      intro hx k
      have hxs : ∀ i ∈ s, 0 ≤ x i := by
        intro i hi
        exact hx i (Finset.mem_insert_of_mem hi)
      have hxa := hx a (Finset.mem_insert_self a s)
      cases k with
      | zero => simp [elementarySymmetric]
      | succ k =>
          have hsum : (∑ i ∈ insert a s, x i) = (∑ i ∈ s, x i) + x a := by
            rw [Finset.sum_insert ha]
            ring
          calc
            elementarySymmetric x (insert a s) (k + 1) =
                elementarySymmetric x s (k + 1) + x a * elementarySymmetric x s k :=
              elementarySymmetric_insert x s a ha k
            _ ≤ (∑ i ∈ s, x i) ^ (k + 1) / ((k + 1).factorial : ℝ) +
                x a * ((∑ i ∈ s, x i) ^ k / (k.factorial : ℝ)) := by
              exact add_le_add (ih hxs (k + 1))
                (mul_le_mul_of_nonneg_left (ih hxs k) hxa)
            _ ≤ (∑ i ∈ s, x i + x a) ^ (k + 1) / ((k + 1).factorial : ℝ) :=
              by
                simpa [mul_div_assoc] using
                  (pow_add_factorial_bound (∑ i ∈ s, x i) (x a)
                    (Finset.sum_nonneg hxs) hxa k)
            _ = (∑ i ∈ insert a s, x i) ^ (k + 1) /
                ((k + 1).factorial : ℝ) := by rw [hsum]
end ElementarySymmetricLemmas
lemma elementarySymmetric_two_range_sum_bound {P: PrimeGroups}
    (U : Finset P.GroupPrime) (y : ℝ) (hy : 0 ≤ y) (H : ℕ)
    (hsigma : (∑ p ∈ U, (p.val : ℝ)) ≤ Real.exp (3 * y)) :
    (∑ k ∈ Finset.range (H + 1),
        elementarySymmetric (fun p => (p.val : ℝ)) U k) +
      ∑ k ∈ Finset.range (H + 2),
        elementarySymmetric (fun p => (p.val : ℝ)) U k ≤
      2 * (H + 2 : ℝ) * Real.exp (((H + 1 : ℕ) : ℝ) * (3 * y)) := by
  classical
  let f : P.GroupPrime → ℝ := fun p => (p.val : ℝ)
  let C : ℝ := Real.exp (((H + 1 : ℕ) : ℝ) * (3 * y))
  have hsum0 : 0 ≤ ∑ p ∈ U, f p :=
    Finset.sum_nonneg fun p hp => by positivity
  have hExp1 : 1 ≤ Real.exp (3 * y) := by
    have hy3 : 0 ≤ 3 * y := by positivity
    calc
      1 ≤ 1 + 3 * y := by linarith
      _ ≤ Real.exp (3 * y) := by simpa [add_comm] using Real.add_one_le_exp (3 * y)
  have hper : ∀ k ≤ H + 1,
      elementarySymmetric f U k ≤ C := by
    intro k hk
    have hbound := elementarySymmetric_bound f U
      (fun p hp => by positivity) k
    have hfact : (1 : ℝ) ≤ (k.factorial : ℝ) := by
      exact_mod_cast (Nat.succ_le_of_lt (Nat.factorial_pos k))
    calc
      elementarySymmetric f U k ≤
          (∑ p ∈ U, f p) ^ k / (k.factorial : ℝ) := hbound
      _ ≤ (∑ p ∈ U, f p) ^ k := div_le_self (by positivity) hfact
      _ ≤ (Real.exp (3 * y)) ^ k := by gcongr
      _ ≤ (Real.exp (3 * y)) ^ (H + 1) := by
          have hmono : Monotone fun m : ℕ => (Real.exp (3 * y)) ^ m := by
            apply monotone_nat_of_le_succ
            intro m
            rw [pow_succ]
            calc
              (Real.exp (3 * y)) ^ m = (Real.exp (3 * y)) ^ m * 1 := by ring
              _ ≤ (Real.exp (3 * y)) ^ m * Real.exp (3 * y) :=
                mul_le_mul_of_nonneg_left hExp1 (by positivity)
          exact hmono hk
      _ = C := by
          dsimp [C]
          exact exp_nat_pow_eq (3 * y) (H + 1)
  have hsum1 :
      (∑ k ∈ Finset.range (H + 1), elementarySymmetric f U k) ≤
        (H + 1 : ℝ) * C := by
    calc
      _ ≤ ∑ k ∈ Finset.range (H + 1), C :=
        Finset.sum_le_sum fun k hk => by
          have hk' : k < H + 1 := Finset.mem_range.mp hk
          exact hper k (Nat.le_trans (Nat.le_of_lt_succ hk') (Nat.le_succ H))
      _ = _ := by simp
  have hsum2 :
      (∑ k ∈ Finset.range (H + 2), elementarySymmetric f U k) ≤
        (H + 2 : ℝ) * C := by
    calc
      _ ≤ ∑ k ∈ Finset.range (H + 2), C :=
        Finset.sum_le_sum fun k hk => by
          have hk' : k < (H + 1) + 1 := by
            simpa [Nat.add_assoc] using Finset.mem_range.mp hk
          exact hper k (Nat.le_of_lt_succ hk')
      _ = _ := by simp
  calc
    _ ≤ (H + 1 : ℝ) * C + (H + 2 : ℝ) * C := by
      simpa [f] using add_le_add hsum1 hsum2
    _ = ((H + 1 : ℝ) + (H + 2 : ℝ)) * C := by ring
    _ ≤ 2 * (H + 2 : ℝ) * C := by
      have hC0 : 0 ≤ C := by positivity
      have hnum : (H + 1 : ℝ) + (H + 2 : ℝ) ≤ 2 * (H + 2 : ℝ) := by
        linarith
      exact mul_le_mul_of_nonneg_right hnum hC0
def integerPrimePathFactor (n: ℕ) (q: Fin (n + 1) → ℝ)
    (h : Fin (n + 1) → ℤ) (active : Fin (n + 1) → Finset ℕ)
    (p : ℕ) (z : ℤ) : ℝ :=
  ∏ i : Fin (n + 1),
    if p ∈ active i then (if (p : ℤ) ∣ z + h i then 1 else 0)
    else if (p : ℤ) ∣ z + h i then q i else 1
def residuePrimePathFactor {P: PrimeGroups} (n: ℕ) (q: Fin (n + 1) → ℝ)
    (h : Fin (n + 1) → ℤ) (active : Fin (n + 1) → Finset ℕ)
    (p : P.GroupPrime) (r : Fin p.val) : ℝ :=
  ∏ i : Fin (n + 1),
    if p.val ∈ active i then
      (if (p.val : ℤ) ∣ (r.val : ℤ) + h i then 1 else 0)
    else if (p.val : ℤ) ∣ (r.val : ℤ) + h i then q i else 1
def activePrimeSet (n: ℕ)
    (active : Fin (n + 1) → Finset ℕ) : Finset ℕ :=
  (Finset.univ : Finset (Fin (n + 1))).biUnion active
def activeGroupPrimes {P: PrimeGroups} (n: ℕ)
    (active : Fin (n + 1) → Finset ℕ) : Finset P.GroupPrime :=
  Finset.univ.filter fun p => p.val ∈ activePrimeSet n active
def inactiveGroupPrimes {P: PrimeGroups} (n: ℕ)
    (active : Fin (n + 1) → Finset ℕ) : Finset P.GroupPrime :=
  Finset.univ.filter fun p => p.val ∉ activePrimeSet n active
def activeAllowedResidues {P: PrimeGroups} (n: ℕ)
    (h : Fin (n + 1) → ℤ) (active : Fin (n + 1) → Finset ℕ)
    (p : P.GroupPrime) : Finset (Fin p.val) :=
  Finset.univ.filter fun r =>
    ∀ i, p.val ∈ active i → (p.val : ℤ) ∣ (r.val : ℤ) + h i
def residuePathDamping {P: PrimeGroups} (n: ℕ) (q: Fin (n + 1) → ℝ)
    (h : Fin (n + 1) → ℤ) (active : Fin (n + 1) → Finset ℕ)
    (p : P.GroupPrime) (r : Fin p.val) : ℝ :=
  ∏ i : Fin (n + 1),
    if p.val ∈ active i then 1
    else if (p.val : ℤ) ∣ (r.val : ℤ) + h i then q i else 1
lemma mem_activePrimeSet_iff (n: ℕ)
    (active : Fin (n + 1) → Finset ℕ) (p : ℕ) :
    p ∈ activePrimeSet n active ↔ ∃ i, p ∈ active i := by
  simp [activePrimeSet]
lemma residuePrimePathFactor_active_split {P: PrimeGroups} (n: ℕ)
    (q : Fin (n + 1) → ℝ) (h : Fin (n + 1) → ℤ)
    (active : Fin (n + 1) → Finset ℕ) (p : P.GroupPrime) (r : Fin p.val) :
    residuePrimePathFactor n q h active p r =
      if p.val ∈ activePrimeSet n active then
        if r ∈ activeAllowedResidues n h active p then
          residuePathDamping n q h active p r
        else 0
      else residuePathDamping n q h active p r := by
  classical
  by_cases hp : p.val ∈ activePrimeSet n active
  · by_cases hr : r ∈ activeAllowedResidues n h active p
    · have hhit : ∀ i, p.val ∈ active i →
          (p.val : ℤ) ∣ (r.val : ℤ) + h i := (Finset.mem_filter.mp hr).2
      rw [ite_eq_left hp, ite_eq_left hr]
      unfold residuePrimePathFactor residuePathDamping
      apply Finset.prod_congr rfl
      intro i hi
      by_cases hactive : p.val ∈ active i
      · simp [hactive, hhit i hactive]
      · simp [hactive]
    · have hbad : ∃ i, p.val ∈ active i ∧
          ¬ (p.val : ℤ) ∣ (r.val : ℤ) + h i := by
        by_contra hnone
        apply hr
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        intro i hactive
        by_contra hdiv
        exact hnone ⟨i, hactive, hdiv⟩
      obtain ⟨i, hi, hdiv⟩ := hbad
      rw [ite_eq_left hp, ite_eq_right hr]
      unfold residuePrimePathFactor
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [hi, hdiv]
  · have hnone : ∀ i, p.val ∉ active i := by
      intro i hi
      exact hp ((mem_activePrimeSet_iff n active p.val).2 ⟨i, hi⟩)
    rw [ite_eq_right hp]
    unfold residuePrimePathFactor residuePathDamping
    apply Finset.prod_congr rfl
    intro i hi
    simp [hnone i]
lemma residuePrimePathFactor_as_allowed_sum {P: PrimeGroups} (n: ℕ)
    (q : Fin (n + 1) → ℝ) (h : Fin (n + 1) → ℤ)
    (active : Fin (n + 1) → Finset ℕ) (p : P.GroupPrime) (r : Fin p.val) :
    residuePrimePathFactor n q h active p r =
      ∑ r' ∈ activeAllowedResidues n h active p,
        if r = r' then residuePathDamping n q h active p r' else 0 := by
  classical
  rw [residuePrimePathFactor_active_split]
  by_cases hp : p.val ∈ activePrimeSet n active
  · rw [ite_eq_left hp]
    by_cases hr : r ∈ activeAllowedResidues n h active p
    · rw [ite_eq_left hr]
      rw [Finset.sum_eq_single r]
      · simp
      · intro r' hr' hne
        simp [Ne.symm hne]
      · simp [hr]
    · rw [ite_eq_right hr]
      symm
      apply Finset.sum_eq_zero
      intro r' hr'
      by_cases heq : r = r'
      · subst r'
        exact (hr hr').elim
      · simp [heq]
  · rw [ite_eq_right hp]
    have hnone : ∀ i, p.val ∉ active i := by
      intro i hi
      exact hp ((mem_activePrimeSet_iff n active p.val).2 ⟨i, hi⟩)
    have hall : activeAllowedResidues n h active p = Finset.univ := by
      ext r'
      simp [activeAllowedResidues, hnone]
    rw [hall, Finset.sum_eq_single r]
    · simp
    · intro r' hr' hne
      simp [Ne.symm hne]
    · simp
lemma residuePrimePathExpectationFactor_as_allowed_sum {P: PrimeGroups}
    (n : ℕ) (q : Fin (n + 1) → ℝ) (h : Fin (n + 1) → ℤ)
    (active : Fin (n + 1) → Finset ℕ) (p : P.GroupPrime) :
    (p.val : ℝ)⁻¹ *
        ∑ r : Fin p.val, residuePrimePathFactor n q h active p r =
      (p.val : ℝ)⁻¹ *
        ∑ r ∈ activeAllowedResidues n h active p, residuePathDamping n q h active p r := by
  congr 1
  simp_rw [residuePrimePathFactor_as_allowed_sum]
  rw [Finset.sum_comm]
  simp
lemma integerPrimePathFactor_modEq {P: PrimeGroups} (n: ℕ)
    (q : Fin (n + 1) → ℝ) (h : Fin (n + 1) → ℤ)
    (active : Fin (n + 1) → Finset ℕ) (p : P.GroupPrime)
    (z : ℤ) (r : Fin p.val) (hmod : (p.val : ℤ) ∣ z - (r.val : ℤ)) :
    integerPrimePathFactor n q h active p.val z =
      residuePrimePathFactor n q h active p r := by
  have hdiv (i : Fin (n + 1)) :
      ((p.val : ℤ) ∣ z + h i) ↔
        (p.val : ℤ) ∣ (r.val : ℤ) + h i := by
    constructor
    · intro hz
      have hsub := dvd_sub hz hmod
      convert hsub using 1; ring
    · intro hr
      have hadd := dvd_add hmod hr
      convert hadd using 1; ring
  unfold integerPrimePathFactor residuePrimePathFactor
  apply Finset.prod_congr rfl
  intro i hi
  by_cases hactive : p.val ∈ active i <;> simp [hactive, hdiv i]
lemma pathFactor_as_prime_product {P: PrimeGroups} (n: ℕ)
    (q : Fin (n + 1) → ℝ) (h : Fin (n + 1) → ℤ)
    (active : Fin (n + 1) → Finset ℕ) (z : ℤ) :
    P.pathFactor n q h active z =
      ∏ p ∈ P.allPrimes, integerPrimePathFactor n q h active p z := by
  rfl
end Erdos821.P3Core
end
end

-- Adapted for Erdős problem 408 from Plasma AI and the authors credited in P408.lean. Distributed under the Apache License, Version 2.0.
