import Mathlib.Data.Rat.Encodable
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fin.SuccPred
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Push
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.SplitIfs

-- SPDX-License-Identifier: Apache-2.0
-- Real-valued finite-cylinder argument for Book 343.
-- The countable-transversal induction adapts the Boolean finite-block lemma
-- of Conjectures.Cuts.Refute0bd8282f269a4891f4576fb2 (Book 336, Apache-2.0),
-- based on B. Tsaban, A solution of the D-space Problem, arXiv:2609.08039v4.
-- For real (possibly unbounded) vectors we first thicken compact boxes, then
-- group the resulting cylinders by their finite lists of rational radii.

open Set Topology Filter
noncomputable section
namespace B343

universe u
variable {I : Type u}

def Avoiding (P : Set I → Prop) : Prop :=
  ∀ (n : ℕ) (T : Set (Fin n → I)),
    (∀ H : Set I, H.Countable → ∃ t ∈ T, ∀ i, t i ∉ H) →
    ∃ B ⊆ T, B.Countable ∧ ∀ s : Set I, P s → ∃ t ∈ B, ∀ i, t i ∉ s

def RealPart (P : Set I → Prop) : Set (I → ℝ) :=
  {x | ∀ δ : ℝ, 0 < δ → P {i | δ ≤ |x i|}}

private def Thin {J X : Type u} (U : J → Set X) (A : Set X) :=
  ∃ S : Set J, S.Countable ∧ A ⊆ ⋃ j ∈ S, U j

variable {J X : Type u} {U : J → Set X}

private theorem thinMono {S T : Set X} (h : Thin U T) (hst : S ⊆ T) : Thin U S := by
  obtain ⟨s, hs, hu⟩ := h
  exact ⟨s, hs, hst.trans hu⟩

private theorem thinMany {ι : Type*} {A : Set X} {s : Set ι} (hs : s.Countable)
    (T : ι → Set X) (h : ∀ i ∈ s, Thin U (T i)) (ha : ∀ x ∈ A, ∃ i ∈ s, x ∈ T i) :
    Thin U A := by
  unfold Thin at h
  choose! W hW hsub using h
  refine ⟨⋃ i ∈ s, W i, hs.biUnion hW, fun x hx => ?_⟩
  obtain ⟨i, hi, hxi⟩ := ha x hx
  obtain ⟨j,hj,hxj⟩ := mem_iUnion₂.mp (hsub i hi hxi)
  exact mem_iUnion₂.mpr ⟨j, mem_iUnion₂.mpr ⟨i,hi,hj⟩, hxj⟩


variable {P : Set I → Prop}

private def fits {n : ℕ} (r : Fin n → ℚ) (t : Fin n → I) (x : I → ℝ) :=
  ∀ i, |x (t i)| < (r i : ℝ)

private def boxes {n : ℕ} (r : Fin n → ℚ) (U : J → Set (I → ℝ))
    (S : Set (I → ℝ)) : Set (Fin n → I) :=
  {t | Thin U {x ∈ S | fits r t x}}

private theorem reduce (hcap : Avoiding P) {U : J → Set (I → ℝ)}
    (n : ℕ) (r : Fin n → ℚ) (hr : ∀ i, 0 < (r i : ℝ))
    (S : Set (I → ℝ)) (hS : S ⊆ RealPart P)
    (h : ∀ x ∈ S, ∃ t ∈ boxes r U S, fits r t x) : Thin U S := by
  classical
  induction n generalizing S with
  | zero =>
    rcases S.eq_empty_or_nonempty with he | ⟨x,hx⟩
    · exact ⟨∅, countable_empty, he ▸ empty_subset _⟩
    obtain ⟨t,ht,_⟩ := h x hx
    exact thinMono (show Thin U {y ∈ S | fits r t y} from ht)
      fun y hy => ⟨hy, fun i => Fin.elim0 i⟩
  | succ n ih =>
    let T := boxes r U S
    by_cases hw : ∀ H : Set I, H.Countable → ∃ t ∈ T, ∀ i, t i ∉ H
    · obtain ⟨B,hB,hc,hcov⟩ := hcap _ T hw
      apply thinMany hc (fun t => {x ∈ S | fits r t x}) (fun t ht => hB ht)
      intro x hx
      obtain ⟨k,_,hk⟩ := Finset.exists_min_image Finset.univ (fun i => (r i : ℝ))
        Finset.univ_nonempty
      obtain ⟨t,ht,ha⟩ := hcov _ (hS hx _ (hr k))
      refine ⟨t,ht,hx,fun i => ?_⟩
      exact lt_of_lt_of_le (lt_of_not_ge (ha i)) (hk i (Finset.mem_univ _))
    push Not at hw
    obtain ⟨H,hH,hmeet⟩ := hw
    let S' := fun p : I × Fin (n+1) =>
      {x ∈ S | |x p.1| < (r p.2 : ℝ) ∧ ∃ t ∈ T, fits r t x ∧ t p.2 = p.1}
    apply thinMany (hH.prod (countable_univ : (univ : Set (Fin (n+1))).Countable)) S'
    · rintro ⟨i,k⟩ _
      refine ih (r ∘ k.succAbove) (fun j => hr _) (S' (i,k)) (fun x hx => hS hx.1) ?_
      rintro x ⟨hx,hxi,t,ht,ha,hk⟩
      refine ⟨t ∘ k.succAbove, ?_,fun j => ha _⟩
      change t k = i at hk
      apply thinMono (show Thin U {y ∈ S | fits r t y} from ht)
      rintro y ⟨hy,hy'⟩
      refine ⟨hy.1,fun j => ?_⟩
      rcases Fin.eq_self_or_eq_succAbove k j with rfl | ⟨l,rfl⟩
      · rw [hk]
        exact hy.2.1
      · exact hy' l
    · intro x hx
      obtain ⟨t,ht,ha⟩ := h x hx
      obtain ⟨k,hk⟩ := hmeet t ht
      exact ⟨(t k,k),⟨hk,mem_univ _⟩,hx,ha k,t,ht,ha,rfl⟩

private theorem clamp_radius (b : ℝ) (hb : 0 ≤ b) (v : Set ℝ) (ho : IsOpen v) (hz : 0 ∈ v) :
    ∃ q : ℚ, b < (q : ℝ) ∧ ∀ a : ℝ, |a| < (q : ℝ) →
        a - min b (max (-b) a) ∈ v := by
  obtain ⟨ε,hε,hv⟩ := Metric.isOpen_iff.mp ho 0 hz
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (lt_add_of_pos_right b hε)
  refine ⟨q,hq,fun a ha => hv ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
  obtain ⟨h1,h2⟩ := abs_lt.mp ha
  rw [min_def, max_def]
  split_ifs <;> constructor <;> linarith

private theorem finite_cylinder (hmono : ∀ ⦃s t : Set I⦄, s ⊆ t → P t → P s)
    {U : J → Set (I → ℝ)} (ho : ∀ i, IsOpen (U i))
    (hc : RealPart P ⊆ ⋃ i, U i) (x : I → ℝ) (hx : x ∈ RealPart P) :
    ∃ (n : ℕ) (r : Fin n → ℚ), (∀ i, 0 < (r i : ℝ)) ∧
      ∃ t ∈ boxes r U (RealPart P), fits r t x := by
  classical
  let K := {z : I → ℝ | ∀ i, z i ∈ Set.Icc (-|x i|) |x i|}
  have hK : IsCompact K := isCompact_pi_infinite
    (s := fun i => Set.Icc (-|x i|) |x i|) (fun _ => isCompact_Icc)
  have hk : K ⊆ RealPart P := by
    intro z hz δ hδ
    exact hmono (fun i hi => le_trans hi (abs_le.mpr (hz i))) (hx δ hδ)
  obtain ⟨F,hF⟩ := hK.elim_finite_subcover U ho (hk.trans hc)
  let O := ⋃ i ∈ F, U i
  have hO : IsOpen O := isOpen_biUnion fun i _ => ho i
  let add : ((I → ℝ) × (I → ℝ)) → I → ℝ := fun p => p.1 + p.2
  have ha : Continuous add := continuous_fst.add continuous_snd
  have hs : ({0} : Set (I → ℝ)) ×ˢ K ⊆ add ⁻¹' O := by
    rintro ⟨a,b⟩ ⟨ha',hb⟩
    have h : a = 0 := ha'
    change a + b ∈ O
    rw [h, zero_add]
    exact hF hb
  obtain ⟨W,V,hW,_,hw,hv,ht⟩ :=
    generalized_tube_lemma isCompact_singleton hK (hO.preimage ha) hs
  obtain ⟨s,v,hvs,hsub⟩ := isOpen_pi_iff.mp hW 0 (hw (mem_singleton _))
  choose! q hq hsmall using fun i hi =>
    clamp_radius |x i| (abs_nonneg _) (v i) (hvs i hi).1 (hvs i hi).2
  let f := s.equivFin.symm
  let t := fun j => (f j).val
  let r := fun j => q (t j)
  refine ⟨s.card,r,fun i => lt_of_le_of_lt (abs_nonneg _) (hq _ (f i).property),
    t,?_,fun i => hq _ (f i).property⟩
  refine ⟨(F : Set J), F.countable_toSet, ?_⟩
  rintro y ⟨_,hy⟩
  let z : I → ℝ := fun i => min |x i| (max (-|x i|) (y i))
  have hz : z ∈ K := fun i =>
    ⟨le_min (neg_le_self (abs_nonneg _)) (le_max_left _ _),min_le_left _ _⟩
  have hw' : y-z ∈ W := by
    apply hsub
    intro i hi
    obtain ⟨j,hj⟩ := f.surjective ⟨i,hi⟩
    have h := hy j
    change |y (t j)| < (q (t j) : ℝ) at h
    have he : t j = i := congrArg Subtype.val hj
    rw [he] at h
    exact hsmall i hi (y i) h
  have hyO : (y-z) + z ∈ O := ht (show (y-z,z) ∈ W ×ˢ V from ⟨hw',hv hz⟩)
  rw [sub_add_cancel] at hyO
  exact hyO

theorem realPart_lindelof (hmono : ∀ ⦃s t : Set I⦄, s ⊆ t → P t → P s)
    (hcap : Avoiding P) : IsLindelof (RealPart P) := by
  classical
  apply isLindelof_iff_countable_subcover.mpr
  intro J U ho hc
  let S := fun n (r : Fin n → ℚ) =>
    {x ∈ RealPart P | ∃ t ∈ boxes r U (RealPart P), fits r t x}
  let R := fun n => {r : Fin n → ℚ | ∀ i, 0 < (r i : ℝ)}
  let D := fun n => ⋃ r ∈ R n, S n r
  apply thinMany (countable_univ : (univ : Set ℕ).Countable) D
  · intro n _
    have hall : (Set.univ : Set (Fin n → ℚ)).Countable := by
      simpa using (countable_univ_pi (π := fun _ : Fin n => ℚ)
        (s := fun _ => (Set.univ : Set ℚ)) (fun _ => countable_univ))
    have hR : (R n).Countable := hall.mono (subset_univ _)
    apply thinMany hR (S n)
    · intro r hr
      refine reduce hcap n r hr (S n r) (fun _ hx => hx.1) ?_
      rintro x ⟨_,t,ht,ha⟩
      refine ⟨t,?_,ha⟩
      exact thinMono (show Thin U {y ∈ RealPart P | fits r t y} from ht)
        fun _ hy => ⟨hy.1.1,hy.2⟩
    · intro x hx
      obtain ⟨i,hi,hix⟩ := mem_iUnion₂.mp hx
      exact ⟨i,hi,hix⟩
  · intro x hx
    obtain ⟨n,r,hr,ht⟩ := finite_cylinder hmono ho hc x hx
    exact ⟨n,mem_univ _,mem_iUnion₂.mpr ⟨r,hr,hx,ht⟩⟩

end B343
end


