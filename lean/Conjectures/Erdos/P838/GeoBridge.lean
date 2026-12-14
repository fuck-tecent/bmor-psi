import Conjectures.Erdos.P838.GeoBoundary
import Conjectures.Erdos.P838.BandCounts

noncomputable section
open Finset
open scoped Classical
namespace Erdos838

theorem altitude_eq_chord (cap : Bool) {e f : Pt} (hef : x e < x f) :
    altitude cap (time cap e f) e = altitude cap (time cap e f) f :=
  le_antisymm ((altitude_le_iff hef).mpr le_rfl) ((altitude_le_iff_rev hef).mpr le_rfl)

theorem exists_support_bridge (cap : Bool) {L R : Finset Pt} (hnL : L.Nonempty) (hnR : R.Nonempty)
    (hsep : ∀ a ∈ L, ∀ b ∈ R, x a < x b) :
    ∃ e ∈ L, ∃ f ∈ R, ∀ a ∈ L ∪ R,
      altitude cap (time cap e f) e ≤ altitude cap (time cap e f) a := by
  have hmin (u : Pt) : ∃ v ∈ R, ∀ w ∈ R, time cap u v ≤ time cap u w :=
    R.exists_min_image (time cap u) hnR
  choose v hv hvmin using hmin
  obtain ⟨e, he, hmax⟩ := L.exists_max_image (fun u => time cap u (v u)) hnL
  refine ⟨e, he, v e, hv e, fun a ha => ?_⟩
  have hR (b : Pt) (hb : b ∈ R) :
      altitude cap (time cap e (v e)) e ≤ altitude cap (time cap e (v e)) b :=
    (altitude_le_iff (hsep e he b hb)).mpr (hvmin e b hb)
  rcases mem_union.mp ha with ha | ha
  · by_contra! hA
    have hl := (altitude_lt_iff (hsep a ha (v a) (hv a))).mp (hA.trans_le (hR (v a) (hv a)))
    exact hl.not_ge (hmax a ha)
  · exact hR a ha

theorem chain_join_at {cap : Bool} {S T : Finset Pt} {v : Pt}
    (hS : Chain cap S) (hT : Chain cap T) (hvS : v ∈ S) (hvT : v ∈ T)
    (hSmax : ∀ a ∈ S, x a ≤ x v) (hTmin : ∀ a ∈ T, x v ≤ x a)
    (hinj : Set.InjOn x ((S ∪ T : Finset Pt) : Set Pt))
    (hcross : ∀ a ∈ S, ∀ b ∈ T, x a < x v → x v < x b → time cap a v < time cap v b) :
    Chain cap (S ∪ T) := by
  intro a ha b hb c hc hab hbc
  have hvm : v ∈ S ∪ T := mem_union_left _ hvS
  have left_mem {z : Pt} (hz : z ∈ S ∪ T) (h : x z < x v) : z ∈ S :=
    (mem_union.mp hz).resolve_right (fun ht => h.not_ge (hTmin z ht))
  have right_mem {z : Pt} (hz : z ∈ S ∪ T) (h : x v < x z) : z ∈ T :=
    (mem_union.mp hz).resolve_left (fun hs => h.not_ge (hSmax z hs))
  rcases lt_trichotomy (x b) (x v) with hleft | heq | hright
  · have haS := left_mem ha (hab.trans hleft)
    have hbS := left_mem hb hleft
    by_cases hcS : c ∈ S
    · exact hS a haS b hbS c hcS hab hbc
    · have hcT := (mem_union.mp hc).resolve_left hcS
      have hvc : x v < x c :=
        lt_of_le_of_ne (hTmin c hcT) (hinj.ne hvm hc (fun hv => hcS (hv ▸ hvS)))
      exact (hS a haS b hbS v hvS hab hleft).trans
        (time_between hleft hvc (hcross b hbS c hcT hleft hvc)).1
  · have hbv := hinj hb hvm heq
    subst b
    exact hcross a (left_mem ha hab) c (right_mem hc hbc) hab hbc
  · have hbT := right_mem hb hright
    have hcT := right_mem hc (hright.trans hbc)
    by_cases haT : a ∈ T
    · exact hT a haT b hbT c hcT hab hbc
    · have haS := (mem_union.mp ha).resolve_right haT
      have hav : x a < x v :=
        lt_of_le_of_ne (hSmax a haS) (hinj.ne ha hvm (fun hv => haT (hv.symm ▸ hvT)))
      exact (time_between hav hright (hcross a haS b hbT hav hright)).2.trans
        (hT v hvT b hbT c hcT hright hbc)

def before (S : Finset Pt) (v : Pt) : Finset Pt := S.filter fun a => x a ≤ x v
def after (S : Finset Pt) (v : Pt) : Finset Pt := S.filter fun a => x v ≤ x a

@[simp] theorem mem_before {S : Finset Pt} {v a : Pt} :
    a ∈ before S v ↔ a ∈ S ∧ x a ≤ x v := mem_filter
@[simp] theorem mem_after {S : Finset Pt} {v a : Pt} :
    a ∈ after S v ↔ a ∈ S ∧ x v ≤ x a := mem_filter

theorem bridge_spliced_chain {P L R : Finset Pt} {cap : Bool} {e f : Pt} (hP : Regular P)
    (hL : L ⊆ P) (hR : R ⊆ P) (hCL : Chain cap L) (hCR : Chain cap R)
    (he : e ∈ L) (hf : f ∈ R) (hsep : ∀ a ∈ L, ∀ b ∈ R, x a < x b)
    (hsup : ∀ a ∈ L ∪ R, altitude cap (time cap e f) e ≤ altitude cap (time cap e f) a) :
    Chain cap (before L e ∪ after R f) := by
  have hef := hsep e he f hf
  have hinj : Set.InjOn x ((before L e ∪ after R f : Finset Pt) : Set Pt) :=
    hP.inj.mono (fun a ha => (mem_union.mp ha).elim
      (fun h => hL (mem_before.mp h).1) (fun h => hR (mem_after.mp h).1))
  have hfin : f ∈ after R f := mem_after.mpr ⟨hf, le_rfl⟩
  have hbefore : before L e ⊆ L := fun _ ha => (mem_before.mp ha).1
  have hafter : after R f ⊆ R := fun _ ha => (mem_after.mp ha).1
  have hleft (a : Pt) (ha : a ∈ L) (hae : x a < x e) : time cap a e < time cap e f :=
    lt_of_le_of_ne ((altitude_le_iff_rev hae).mp (hsup a (mem_union_left _ ha)))
      (hP.time_ne cap (hL ha) (hL he) (hR hf) hae hef)
  have hright (a : Pt) (ha : a ∈ R) (hfa : x f < x a) : time cap e f < time cap f a := by
    have hs := hsup a (mem_union_right _ ha)
    rw [altitude_eq_chord cap hef] at hs
    exact lt_of_le_of_ne ((altitude_le_iff hfa).mp hs)
      (hP.time_ne cap (hL he) (hR hf) (hR ha) hef hfa)
  have hrec (a : Pt) (ha : a ∈ before L e) : time cap a f ≤ time cap e f := by
    rcases (mem_before.mp ha).2.lt_or_eq with hlt | heq
    · exact (time_between hlt hef (hleft a (hbefore ha) hlt)).2.le
    · rw [hP.inj (hL (hbefore ha)) (hL he) heq]
  have hleft_chain : Chain cap (insert f (before L e)) := by
    apply chain_insert_right (chain_subset hbefore hCL) (fun a ha => hsep a (hbefore ha) f hf)
    intro a ha b hb hab
    rcases (mem_before.mp hb).2.lt_or_eq with hl | heq
    · exact (hCL a (hbefore ha) b (hbefore hb) e he hab hl).trans
        (time_between hl hef (hleft b (hbefore hb) hl)).1
    · have hb' := hP.inj (hL (hbefore hb)) (hL he) heq
      subst b
      exact hleft a (hbefore ha) hab
  have hset : insert f (before L e) ∪ after R f = before L e ∪ after R f := by
    ext a
    simp only [mem_union, mem_insert]
    constructor
    · rintro ((rfl | h) | h)
      · exact Or.inr hfin
      · exact Or.inl h
      · exact Or.inr h
    · exact fun h => h.imp Or.inr id
  rw [← hset]
  rw [← hset] at hinj
  refine chain_join_at hleft_chain (chain_subset hafter hCR) (mem_insert_self _ _) hfin ?_
    (fun _ ha => (mem_after.mp ha).2) hinj ?_
  · intro a ha
    rcases mem_insert.mp ha with rfl | ha
    · exact le_rfl
    · exact (hsep a (hbefore ha) f hf).le
  · intro a ha b hb haf hfb
    exact (hrec a ((mem_insert.mp ha).resolve_left (ne_of_apply_ne x haf.ne))).trans_lt
      (hright b (hafter hb) hfb)

end Erdos838
