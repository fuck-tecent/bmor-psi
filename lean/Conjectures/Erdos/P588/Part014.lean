import Mathlib
import Conjectures.Erdos.P588.Part013

/-
Part of the port of ThVerg/open-math-agents pull request 275920 (commit 44de71b5eb1ea99501b996db5388d63f6fe7fbb2,
Apache License, Version 2.0), modified: comments removed and split into parts. See Conjectures.Erdos.P588.
-/


section SourceGenericMax

open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank

namespace Atlas

open Module NumberField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : IntermediateField ℚ ℝ} {a b d t ε : ℝ} {α : Type*} {x : α → E}
  {U V : Finset ℝ} {X Y : Finset α}

variable {C D A : Chart E} {u w : E} {s : α → ℝ}

variable {v : AbsoluteValue K ℝ} {M N : ℝ} {B : Basis (Idx E) ℝ E}

def stdVec (C : Chart E) (i : Idx E) := Basis.ofEquivFun C i

theorem std_entry (C : Chart E) (i j : Idx E) :
    C (stdVec C i) j = if i = j then 1 else 0 := by
  have h := (Basis.ofEquivFun C).equivFun_self i j
  rw [Basis.equivFun_ofEquivFun] at h
  exact h

theorem std_rational (K : IntermediateField ℚ ℝ) (C : Chart E) (i : Idx E) :
    Rational K C (stdVec C i) := by
  intro j
  rw [std_entry]
  split <;> simp

def amp (v : AbsoluteValue K ℝ) (D C : Chart E) (a : ℝ) :=
  peak fun i => mag v C (a • stdVec D i)

theorem amp_nn (v : AbsoluteValue K ℝ) (D C : Chart E) (a : ℝ) :
    0 ≤ amp v D C a := peak_nonneg _

theorem Clean.bound (h : Clean E U v 1) (hu : Rational K D u) :
    mag v C (a • u) ≤ amp v D C a * mag v D u := by
  have he : a • u = ∑ i, D u i • (a • stdVec D i) := by
    have hh := (Basis.ofEquivFun D).sum_equivFun u
    rw [Basis.equivFun_ofEquivFun] at hh
    calc
      _ = a • (∑ i, D u i • stdVec D i) := by unfold stdVec; rw [hh]
      _ = _ := by
        rw [Finset.smul_sum]
        exact sum_congr rfl fun _ _ => smul_comm ..
  calc
    _ = _ := congrArg (mag v C) he
    _ ≤ 1 * (amp v D C a * mag v D u) := by
      apply h.combine (mul_nonneg (amp_nn ..) (mag_nonneg ..)) hu
      intro i
      rw [mul_comm]
      exact mul_le_mul (le_peak (fun i => mag v C (a • stdVec D i)) i)
        (entry_le ..) (sizeAt_nn ..) (amp_nn ..)
    _ = _ := one_mul _

theorem Listed.upper (h : Listed U D x X s) (hv : Clean E U v 1)
    (hu : ∀ a ∈ U, a ∈ K) {l : α} (hl : l ∈ X) (hn : x l ≠ 0) :
    mag v C (a • s l • x l) ≤ amp v D C a := by
  have hr := rational_table hu (h.2 l hl)
  have he := hv.bound (C := C) (a := a) hr
  rwa [hv.mag_one hr (smul_ne_zero (h.1 l hl) hn) (h.2 l hl),mul_one] at he

theorem Clean.on_basis (hv : Clean E U v 1) (hu : ∀ a ∈ U, a ∈ K)
    (hm : Match K D C a) (h : ∀ i j, D (B i) j ∈ U)
    (hb : 0 ≤ b) (hh : ∀ i, mag v C (a • B i) ≤ b) : amp v D C a ≤ b := by
  apply peak_le hb
  intro j
  have he : ∀ i, D (stdVec D j) i ∈ insert (0:ℝ) (insert 1 U) := by
    intro i
    rw [std_entry]
    split <;> simp
  have hc := hv.eval h he (fun i => (hm.2 _).mp (rational_table hu (h i)))
    ((hm.2 _).mp (std_rational K D j)) hm.1 hb hh
  simpa only [one_pow,one_mul] using hc

theorem Listed.typical [FiniteDimensional ℝ E] (h : Listed U D x X s)
    (hv : Clean E U v 1) (hu : ∀ a ∈ U, a ∈ K) (hm : Match K D C a)
    (hx : HyperSmall X x t) (ht : 0 < t) (hn : ∀ l ∈ X, x l ≠ 0) :
    ((X.filter fun l => mag v C (a • s l • x l) ≠ amp v D C a).card:ℝ) < t := by
  let g (l) := mag v C (a • s l • x l)
  let Y := X.filter fun l => g l ≠ amp v D C a
  by_contra! hsmall
  change t ≤ (Y.card:ℝ) at hsmall
  have hy : Y.Nonempty := card_pos.mp (Nat.cast_pos.mp (ht.trans_le hsmall))
  have hs : Y ⊆ X := filter_subset _ _
  obtain ⟨l,hl,hmax⟩ := Y.exists_max_image g hy
  obtain ⟨B,hB⟩ := basis_on ((hx.mono hs le_rfl).spans hsmall) (s := s)
    (fun i hi => h.1 i (hs hi))
  apply (mem_filter.mp hl).2
  refine le_antisymm (h.upper hv hu (hs hl) (hn l (hs hl)))
    (hv.on_basis (B := B) hu hm ?_ (mag_nonneg ..) ?_)
  · intro j k
    obtain ⟨p,hp,he⟩ := hB j
    rw [he]
    exact h.2 _ (hs hp) _
  intro j
  obtain ⟨p,hp,he⟩ := hB j
  rw [he]
  exact hmax p hp

end Atlas

end FourLines.FiniteRank
end
end SourceGenericMax

section SourceFieldVote

open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank

namespace Atlas

open Module NumberField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : IntermediateField ℚ ℝ} {a b d t ε : ℝ} {α : Type*} {x : α → E}
  {U V : Finset ℝ} {X Y : Finset α}

variable {C D A : Chart E} {u w : E} {s : α → ℝ}

def quota (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : ℝ := 2*budget E

theorem quota_ge (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    2 ≤ quota E := by unfold quota; linarith only [one_budget E]

theorem budget_le (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    budget E ≤ quota E := by unfold quota; linarith only [one_budget E]

variable [FiniteDimensional ℝ E]

theorem shared_frame (hx : HyperSmall X x t) (ht : 0 < t)
    (hc : budget E * t < X.card)
    (hC : ∀ i ∈ X, Ray K C (x i)) (hD : ∀ i ∈ X, Ray K D (x i)) :
    ∃ a : ℝ, Match K C D a := by
  obtain ⟨s,hs,hh⟩ := choose_ray hC
  obtain ⟨B,hb,l,hl,hb'⟩ := frame_on hx ht hc hs
  refine match_of_frame (B := B) ?_ ?_ (hh _ hl) hb' ((hD _ hl).smul (hs _ hl))
  · intro j
    obtain ⟨i,hi,he⟩ := hb j
    rw [he]
    exact hh i hi
  intro j
  obtain ⟨i,hi,he⟩ := hb j
  rw [he]
  exact (hD _ hi).smul (hs _ hi)

theorem test_by_charts {c : α → Bool} (hU : ∀ a ∈ U, a ∈ K)
    (h : ∀ i, c i = true → Ray K C (x i))
    (hchart : ∀ (I : Finset α) (t : ℝ), 0 < t → (∀ i ∈ I, x i ≠ 0) →
      ∀ (D : Chart E) (s : α → ℝ), Listed U D x I s → HyperSmall I x t →
        ∀ a : ℝ, Match K D C a →
          ∃ z, ((I.filter (fun i => c i ≠ z)).card:ℝ) ≤ quota E*t) :
    Allowed (quota E) U x c := by
  intro I t ht hn hh hx
  obtain ⟨D,s,hd⟩ := choose_list hh
  let Y := I.filter fun i => c i ≠ false
  by_cases hy : (Y.card:ℝ) ≤ quota E*t
  · exact ⟨false,hy⟩
  have hc : budget E*t < Y.card := lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right (budget_le E) ht.le) (lt_of_not_ge hy)
  obtain ⟨a,ha⟩ := shared_frame (hx.mono (show Y ⊆ I from filter_subset _ _) le_rfl) ht hc
    (fun i hi => hd.rays hU _ (mem_filter.mp hi).1)
    (fun i hi => h i (by simpa using (mem_filter.mp hi).2))
  exact hchart I t ht hn D s hd hx a ha

def fieldTest (K : IntermediateField ℚ ℝ) (C : Chart E) (x : α → E) (i : α) : Bool :=
  decide (Ray K C (x i))

theorem field_allowed (C : Chart E) (x : α → E) (hU : ∀ a ∈ U, a ∈ K) :
    Allowed (quota E) U x (fieldTest K C x) := by
  refine test_by_charts hU (C := C) (fun _ hi => of_decide_eq_true hi) ?_
  intro I t ht _ D s hd _ a ha
  have he : (I.filter fun i => fieldTest K C x i ≠ true) = ∅ := by
    refine filter_false_of_mem fun i hi hu => hu ?_
    exact decide_eq_true (ha.ray (hd.rays hU i hi))
  refine ⟨true,?_⟩
  rw [he,card_empty,Nat.cast_zero]
  exact mul_nonneg (by linarith only [quota_ge E]) ht.le

def Joined (U : Finset ℝ) (x : α → E) (t : ℝ) (X Y : Finset α) :=
  ∀ c, Allowed (quota E) U x c → ∃ z : Bool,
    budget E*t < ((X.filter fun i => c i = z).card:ℝ) ∧
    budget E*t < ((Y.filter fun i => c i = z).card:ℝ)

theorem Joined.matching (h : Joined U x t X Y)
    (hU : ∀ a ∈ U, a ∈ K) (hy : HyperSmall Y x t) (ht : 0 < t)
    (hC : ∀ i ∈ X, Ray K C (x i)) (hD : ∀ i ∈ Y, Ray K D (x i)) :
    ∃ a : ℝ, Match K D C a := by
  obtain ⟨z,hx,hz⟩ := h _ (field_allowed C x hU)
  have hp := mul_pos (zero_lt_one.trans_le (one_budget E)) ht
  obtain ⟨l,hl⟩ := card_pos.mp (Nat.cast_pos.mp (hp.trans hx))
  obtain ⟨hl,he⟩ := mem_filter.mp hl
  have he' : z = true := he.symm.trans (decide_eq_true (hC l hl))
  exact shared_frame (hy.mono (filter_subset _ _) le_rfl) ht hz
    (fun i hi => hD _ (mem_filter.mp hi).1)
    (fun i hi => of_decide_eq_true ((mem_filter.mp hi).2.trans he'))

end Atlas

end FourLines.FiniteRank
end
end SourceFieldVote

section SourceMetricVote

open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank

namespace Atlas

open Module NumberField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : IntermediateField ℚ ℝ} {a b d t ε : ℝ} {α : Type*} {x : α → E}
  {U V : Finset ℝ} {X Y : Finset α}

variable {C D A : Chart E} {u w : E} {s : α → ℝ}

variable {v : AbsoluteValue K ℝ} {M N : ℝ} {B : Basis (Idx E) ℝ E}

def ExactAt (v : AbsoluteValue K ℝ) (C D : Chart E) (a : ℝ) (u : E) :=
  mag v D (a • u) = amp v C D a * mag v C u

def test (v : AbsoluteValue K ℝ) (C D : Chart E) (a : ℝ) (x : α → E) (l : α) : Bool :=
  decide (∃ t : ℝ, t ≠ 0 ∧ Rational K C (t • x l) ∧ ExactAt v C D a (t • x l))

theorem ExactAt.smul (h : ExactAt v C D a u) (hb : b ∈ K) :
    ExactAt v C D a (b • u) := by
  unfold ExactAt at h ⊢
  rw [smul_comm a b,mag_smul v D hb,mag_smul v C hb,h,mul_left_comm]

theorem test_iff {l : α} (hn : x l ≠ 0) (hb : b ≠ 0)
    (hu : Rational K C (b • x l)) :
    test v C D a x l = true ↔ ExactAt v C D a (b • x l) := by
  rw [test,decide_eq_true_iff]
  refine ⟨?_,fun h => ⟨b,hb,hu,h⟩⟩
  rintro ⟨t,ht,hr,he⟩
  have hh : b/t ∈ K := hr.factor (smul_ne_zero ht hn)
    (by rw [smul_smul,div_mul_cancel₀ _ ht]; exact hu)
  have he' := he.smul hh
  rwa [smul_smul,div_mul_cancel₀ _ ht] at he'

theorem metric_allowed [FiniteDimensional ℝ E] (hm : Match K C D a)
    (hU : ∀ a ∈ U, a ∈ K) (hv : Clean E U v 1) (x : α → E) :
    Allowed (quota E) U x (test v C D a x) := by
  refine test_by_charts hU (C := C) ?_ ?_
  · intro l hl
    obtain ⟨t,ht,hr,_⟩ := of_decide_eq_true hl
    exact ⟨t,ht,hr⟩
  intro I t ht hn A s hl hx b hb
  let z : Bool := decide (amp v A D (a*b) = amp v C D a * amp v A C b)
  refine ⟨z,?_⟩
  let L := I.filter fun l => mag v C (b • s l • x l) ≠ amp v A C b
  let R := I.filter fun l => mag v D ((a*b) • s l • x l) ≠ amp v A D (a*b)
  have hh : (I.filter fun l => test v C D a x l ≠ z) ⊆ L ∪ R := by
    intro l hh'
    obtain ⟨hi,hc⟩ := mem_filter.mp hh'
    by_contra he
    have h₁ : mag v C (b • s l • x l) = amp v A C b :=
      Classical.byContradiction fun hu => he (mem_union_left _ (mem_filter.mpr ⟨hi,hu⟩))
    have h₂ : mag v D ((a*b) • s l • x l) = amp v A D (a*b) :=
      Classical.byContradiction fun hu => he (mem_union_right _ (mem_filter.mpr ⟨hi,hu⟩))
    have hk : Rational K C ((b*s l) • x l) := by
      rw [mul_smul]
      exact (hb.2 _).mp (rational_table hU (hl.2 _ hi))
    apply hc
    apply Bool.eq_iff_iff.mpr
    rw [test_iff (hn l hi) (mul_ne_zero hb.1 (hl.1 l hi)) hk,ExactAt,
      mul_smul,← mul_smul a b,h₁,h₂]
    exact decide_eq_true_iff.symm
  have h₁ : (L.card:ℝ) < t := hl.typical hv hU hb hx ht hn
  have h₂ : (R.card:ℝ) < t := hl.typical hv hU (hb.trans hm) hx ht hn
  apply (Nat.cast_le.mpr ((card_le_card hh).trans (card_union_le L R))).trans
  rw [Nat.cast_add]
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right (quota_ge E) ht.le]

end Atlas

end FourLines.FiniteRank
end
end SourceMetricVote

section SourceAgreement

open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank

namespace Atlas

open Module NumberField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : IntermediateField ℚ ℝ} {a b d t ε : ℝ} {α : Type*} {x : α → E}
  {U V : Finset ℝ} {X Y : Finset α}

variable {C D A : Chart E} {u w : E} {s : α → ℝ}

variable {v : AbsoluteValue K ℝ} {M N : ℝ} {B : Basis (Idx E) ℝ E}

variable [FiniteDimensional ℝ E] {s' : α → ℝ}

theorem Listed.attained (h : Listed U D x X s)
    (hv : Clean E U v 1) (hu : ∀ a ∈ U, a ∈ K) (hm : Match K D C a)
    (hx : HyperSmall X x t) (ht : 0 < t) (hn : ∀ l ∈ X, x l ≠ 0)
    (hy : Y ⊆ X) (hc : budget E*t < Y.card) :
    ∃ l ∈ Y, mag v C (a • s l • x l) = amp v D C a := by
  by_contra! hne
  have hh := h.typical hv hu hm hx ht hn
  have hs : Y ⊆ X.filter (fun l => mag v C (a • s l • x l) ≠ amp v D C a) :=
    fun l hl => mem_filter.mpr ⟨hy hl,hne l hl⟩
  exact hh.not_ge (((le_mul_of_one_le_left ht.le (one_budget E)).trans hc.le).trans
    (Nat.cast_le.mpr (card_le_card hs)))

theorem Joined.product (h : Joined U x t X Y)
    (hv : Clean E U v 1) (hu : ∀ a ∈ U, a ∈ K) (hm : Match K D C a)
    (ht : 0 < t) (hc : Listed U C x X s) (hd : Listed U D x Y s')
    (hx : HyperSmall X x t) (hy : HyperSmall Y x t)
    (hx' : ∀ l ∈ X, x l ≠ 0) (hy' : ∀ l ∈ Y, x l ≠ 0) :
    1 = amp v D C a * amp v C D a⁻¹ := by
  obtain ⟨z,hx₁,hy₁⟩ := h _ (metric_allowed hm hu hv x)
  obtain ⟨l,hl,he⟩ := hd.attained hv hu hm hy ht hy' (filter_subset _ _) hy₁
  obtain ⟨hl,hh⟩ := mem_filter.mp hl
  have hr := rational_table hu (hd.2 l hl)
  have hz : z = true := by
    rw [← hh,test_iff (hy' l hl) (hd.1 l hl) hr,ExactAt,he,
      hv.mag_one hr (smul_ne_zero (hd.1 l hl) (hy' l hl)) (hd.2 l hl),mul_one]
  obtain ⟨j,hj,hj'⟩ := hc.attained hv hu hm.symm hx ht hx' (filter_subset _ _) hx₁
  obtain ⟨hj,hh'⟩ := mem_filter.mp hj
  have hr' := rational_table hu (hc.2 j hj)
  have hk : Rational K D ((a⁻¹ * s j) • x j) := by
    rw [mul_smul]; exact (hm.symm.2 _).mp hr'
  have hg := (test_iff (v := v) (D := C) (a := a) (hx' j hj)
    (mul_ne_zero hm.symm.1 (hc.1 j hj)) hk).mp (hh'.trans hz)
  rw [ExactAt,mul_smul,smul_inv_smul₀ hm.1,hj',
    hv.mag_one hr' (smul_ne_zero (hc.1 j hj) (hx' j hj)) (hc.2 j hj)] at hg
  exact hg

theorem Joined.similarity (h : Joined U x t X Y)
    (hv : Clean E U v 1) (hu : ∀ a ∈ U, a ∈ K) (hm : Match K D C a)
    (ht : 0 < t) (hc : Listed U C x X s) (hd : Listed U D x Y s')
    (hx : HyperSmall X x t) (hy : HyperSmall Y x t)
    (hx' : ∀ l ∈ X, x l ≠ 0) (hy' : ∀ l ∈ Y, x l ≠ 0)
    (hr : Rational K D u) :
    mag v C (a • u) = amp v D C a * mag v D u := by
  refine le_antisymm (hv.bound hr) ?_
  have he := h.product hv hu hm ht hc hd hx hy hx' hy'
  have hh := hv.bound (C := D) (a := a⁻¹) ((hm.2 _).mp hr)
  rw [inv_smul_smul₀ hm.1] at hh
  have hp := mul_le_mul_of_nonneg_left hh (amp_nn v D C a)
  rwa [← mul_assoc,← he,one_mul] at hp

end Atlas

end FourLines.FiniteRank
end
end SourceAgreement

section SourceNormLists

open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank

namespace Atlas

open Module NumberField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : IntermediateField ℚ ℝ} {a b d t ε : ℝ} {α : Type*} {x : α → E}
  {U V : Finset ℝ} {X Y : Finset α}

variable {C D A : Chart E} {u w : E} {s : α → ℝ}

variable {v : AbsoluteValue K ℝ} {M N : ℝ} {B : Basis (Idx E) ℝ E}

def divides (U : Finset ℝ) := (U ×ˢ U).image (fun p => p.1/p.2)

theorem mem_divides (ha : a ∈ U) (hb : b ∈ U) : a/b ∈ divides U :=
  mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,rfl⟩

def refined (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (U : Finset ℝ) :=
  divides (divides (cache E U))

theorem Ray.ratio (h : Ray K C u) (i j : Idx E) : C u i / C u j ∈ K := by
  obtain ⟨a,ha,hh⟩ := h
  have hd := K.div_mem (hh i) (hh j)
  simpa only [map_smul,Pi.smul_apply,smul_eq_mul,mul_div_mul_left _ _ ha] using hd

theorem Ray.normalize (h : Ray K C u) (hn : u ≠ 0) (hu : ∀ i, C u i ∈ U) :
    ∃ r : ℝ, r ≠ 0 ∧ Rational K C (r • u) ∧ ∀ i, C (r • u) i ∈ divides U := by
  obtain ⟨j,hj⟩ := exists_entry C hn
  refine ⟨(C u j)⁻¹,inv_ne_zero hj,fun i => ?_,fun i => ?_⟩
  · rw [map_smul,Pi.smul_apply,smul_eq_mul,← div_eq_inv_mul]
    exact h.ratio i j
  rw [map_smul,Pi.smul_apply,smul_eq_mul,← div_eq_inv_mul]
  exact mem_divides (hu i) (hu j)

theorem standard_match (hr : ∀ i, Ray K C (B i)) (hu : Ray K C u)
    (hh : ∀ i, B.equivFun u i = 1) : ∃ a : ℝ, Match K B.equivFun C a := by
  refine match_of_frame (B := B) ?_ hr ?_ ?_ hu
  · intro j k
    rw [Basis.equivFun_self]
    split <;> simp
  · intro j
    rw [hh]
    exact K.one_mem
  intro j
  rw [hh]
  exact one_ne_zero

theorem normalized_chart (hb : ∀ i j, D (B i) j ∈ U)
    (hl : ∀ i, Ray K C (B i)) (hu : Ray K C u) (hU : ∀ i, D u i ∈ U)
    (hn : ∀ i, B.equivFun u i ≠ 0) :
    ∃ (B' : Basis (Idx E) ℝ E) (a : ℝ), Match K B'.equivFun C a ∧
      ∀ y, (∀ i, D y i ∈ U) → ∀ i, B'.equivFun y i ∈ divides (cache E U) := by
  let B' := shifted B hn
  have h₁ : ∀ i, Ray K C (B' i) := fun i => by
    rw [show B' i = _ from shifted_apply B hn i]; exact (hl i).smul (hn i)
  have he (y : E) (i : Idx E) : B'.equivFun y i = B.equivFun y i / B.equivFun u i := by
    simpa only [one_smul,one_mul] using shifted_coord B hn y 1 i
  have h₂ : ∀ i, B'.equivFun u i = 1 := fun i => (he _ i).trans (div_self (hn i))
  obtain ⟨a,ha⟩ := standard_match h₁ hu h₂
  refine ⟨B',a,ha,fun y hy i => ?_⟩
  rw [he]
  exact mem_divides (basis_cache hb (fun j => mem_insert_of_mem (mem_insert_of_mem (hy j))) i)
    (basis_cache hb (fun j => mem_insert_of_mem (mem_insert_of_mem (hU j))) i)

theorem refine_list [FiniteDimensional ℝ E] (hx : HyperSmall X x t) (ht : 0 < t)
    (hc : budget E * t < X.card) (h : HasTable U x X) (hn : ∀ i ∈ X, x i ≠ 0)
    (hr : ∀ i ∈ X, Ray K C (x i)) :
    ∃ (D : Chart E) (s : α → ℝ), Listed (refined E U) D x X s ∧
      ∀ i ∈ X, Rational K C (s i • x i) := by
  obtain ⟨D,s,hd⟩ := choose_list h
  obtain ⟨B,hb,i,hi,hu⟩ := frame_on hx ht hc hd.1
  have h₁ (j : Idx E) : (∀ k, D (B j) k ∈ U) ∧ Ray K C (B j) := by
    obtain ⟨l,hl,he⟩ := hb j
    rw [he]
    exact ⟨hd.2 l hl,(hr l hl).smul (hd.1 l hl)⟩
  obtain ⟨B',a,ha,hh⟩ := normalized_chart (fun j => (h₁ j).1) (fun j => (h₁ j).2)
    ((hr i hi).smul (hd.1 i hi)) (hd.2 _ hi) hu
  let r : ∀ _ : Idx E, a ≠ 0 := fun _ => ha.1
  let A := (shifted B' r).equivFun
  have hf (l) (hl : l ∈ X) :
      ∃ c : ℝ, c ≠ 0 ∧ (∀ j, A (c • x l) j ∈ refined E U) ∧ Rational K C (c • x l) := by
    obtain ⟨c,hc,hc',hf⟩ := (ha.symm.ray ((hr _ hl).smul (hd.1 _ hl))).normalize
      (smul_ne_zero (hd.1 _ hl) (hn _ hl)) (hh _ (hd.2 _ hl))
    refine ⟨a*(c*s l),mul_ne_zero ha.1 (mul_ne_zero hc (hd.1 _ hl)),fun j => ?_,?_⟩
    · unfold A
      rw [mul_smul,mul_smul,shifted_coord,mul_div_cancel_left₀ _ ha.1]
      exact hf j
    rw [mul_smul,mul_smul]
    exact (ha.2 _).mp hc'
  choose! g hg hg' hg'' using hf
  exact ⟨A,g,⟨hg,hg'⟩,hg''⟩

end Atlas

end FourLines.FiniteRank
end
end SourceNormLists

section SourceStar

open Finset Filter EuclideanGeometry FourLines.Count
open scoped Classical Pointwise
noncomputable section
namespace FourLines.Homogeneous
open FourLines.Additive

variable {ι J L : Type*} [DecidableEq J] [DecidableEq L]
    {a : ι → J} {b : ι → L} {E : Finset ι} {n : ℕ} {δ : ℝ}

def deg (E : Finset ι) (a : ι → J) (i : J) := (E.filter fun e => a e = i).card

theorem deg_sum (E : Finset ι) (a : ι → J) :
    ∑ i ∈ E.image a, (deg E a i:ℝ) = E.card := by
  rw [← Nat.cast_sum]
  exact congrArg Nat.cast (card_eq_sum_card_fiberwise
    (f := a) (s := E) (t := E.image a) (fun _ h => mem_image_of_mem _ h)).symm

theorem high_deg (hδ : 0 < δ) (hn : 0 < n) (ha : (E.image a).card ≤ n)
    (he : δ*(n:ℝ)^2 ≤ E.card) : ∃ i ∈ E.image a, δ*n ≤ (deg E a i:ℝ) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have h : E.Nonempty := card_pos.mp
    (Nat.cast_pos.mp ((show 0 < δ*(n:ℝ)^2 by positivity).trans_le he))
  refine exists_le_of_sum_le (h.image a) ?_
  rw [deg_sum,sum_const,nsmul_eq_mul]
  have hb : ((E.image a).card:ℝ) ≤ n := by exact_mod_cast ha
  exact le_trans (mul_le_mul_of_nonneg_right hb (by positivity)) (by linarith)

theorem low_deg (hδ : 0 < δ) (hb : (E.image b).card ≤ n) :
    ((E.filter fun e => (deg E b (b e):ℝ) < δ*n).card:ℝ) ≤ δ*(n:ℝ)^2 := by
  let D := E.filter fun e => (deg E b (b e):ℝ) < δ*n
  have h (i) (hi : i ∈ D.image b) : (deg D b i:ℝ) ≤ δ*n := by
    obtain ⟨e,he,rfl⟩ := mem_image.mp hi
    have hh : deg D b (b e) ≤ deg E b (b e) :=
      card_le_card (filter_subset_filter _ (filter_subset _ _))
    exact (Nat.cast_le.mpr hh).trans (mem_filter.mp he).2.le
  change (D.card:ℝ) ≤ _
  rw [← deg_sum D b]
  have hh := sum_le_card_nsmul _ _ _ h
  rw [nsmul_eq_mul] at hh
  have hh' : ((D.image b).card:ℝ) ≤ n :=
    Nat.cast_le.mpr ((card_le_card (image_subset_image
      (show D ⊆ E from filter_subset _ _))).trans hb)
  exact hh.trans ((mul_le_mul_of_nonneg_right hh' (by positivity)).trans (by linarith))

theorem common_star (hδ : 0 < δ) (hn : 0 < n) (ha : (E.image a).card ≤ n)
    (hb : (E.image b).card ≤ n) (hi : Set.InjOn (fun e => (a e,b e)) ↑E)
    (he : δ*(n:ℝ)^2 ≤ E.card) :
    ∃ i : J, ∃ D ⊆ E, (δ/2)^2*(n:ℝ)^2 ≤ D.card ∧
      ∀ e ∈ D, ∃ f ∈ E, a f = i ∧ b f = b e := by
  let T := E.filter fun e => ¬(deg E b (b e):ℝ) < δ/2*n
  have ht : T ⊆ E := filter_subset _ _
  have hs : δ/2*(n:ℝ)^2 ≤ T.card := by
    have h := low_deg (show 0 < δ/2 by positivity) hb
    have heq : ((E.filter fun e => (deg E b (b e):ℝ) < δ/2*n).card:ℝ) + T.card = E.card :=
      by exact_mod_cast card_filter_add_card_filter_not (s := E)
          (fun e => (deg E b (b e):ℝ) < δ/2*n)
    linarith
  obtain ⟨i,_,hu⟩ := high_deg (by positivity) hn
    ((card_le_card (image_subset_image ht)).trans ha) hs
  let U := T.filter fun e => a e = i
  have hh : Set.InjOn b ↑U := by
    intro e h f h' hq
    obtain ⟨h₁,h₂⟩ := mem_filter.mp h
    obtain ⟨h₃,h₄⟩ := mem_filter.mp h'
    exact hi (ht h₁) (ht h₃) (Prod.ext (h₂.trans h₄.symm) hq)
  let D := E.filter fun e => b e ∈ U.image b
  refine ⟨i,D,filter_subset _ _,?_,?_⟩
  · have hh' (j) (hj : j ∈ U.image b) : δ/2*n ≤ (deg E b j:ℝ) := by
      obtain ⟨f,hf,rfl⟩ := mem_image.mp hj
      exact le_of_not_gt (mem_filter.mp (mem_filter.mp hf).1).2
    have hv := sum_le_sum hh'
    have hw : ∑ j ∈ U.image b, (deg E b j:ℝ) = D.card := by
      rw [← Nat.cast_sum]
      exact congrArg Nat.cast (sum_card_fiberwise_eq_card_filter E (U.image b) b)
    rw [hw,sum_const,nsmul_eq_mul,card_image_of_injOn hh] at hv
    have hw' : δ/2*n ≤ (U.card:ℝ) := hu
    exact (le_of_eq (by ring : (δ/2)^2*(n:ℝ)^2 = δ/2*n*(δ/2*n))).trans
      ((mul_le_mul_of_nonneg_right hw' (by positivity)).trans hv)
  · intro e he
    obtain ⟨f,hf,heq⟩ := mem_image.mp (mem_filter.mp he).2
    exact ⟨f,ht (mem_filter.mp hf).1,(mem_filter.mp hf).2,heq⟩

end FourLines.Homogeneous
end
end SourceStar

section SourceGauges

open Finset Filter EuclideanGeometry FourLines.Count
open scoped Classical Pointwise
noncomputable section
namespace FourLines.Homogeneous
open FourLines.Additive

variable {ι : Type*} {E D : Finset ι} {a b c : ι → V} {s t p q : ι → ℝ}
    {P : Finset (EuclideanSpace ℝ (Fin 2))} {F : Finset ℝ}

def rescale (s : ι → ℝ) (a : ι → V) (e : ι) := s e • a e

def Stable (E : Finset ι) (a : ι → V) (s : ι → ℝ) : Prop :=
  ∀ e ∈ E, ∀ h ∈ E, a e = a h → s e = s h

theorem point_rescale {x : V} {r : ℝ} (hr : r ≠ 0) : point (r • x) = point x := by
  simp [point,smul_smul,mul_inv_rev,hr]

theorem stable_card (h : Stable D a s) (hd : D ⊆ E) :
    (D.image (rescale s a)).card ≤ (E.image a).card := by
  have hh : ∀ x ∈ D.image a, ∃ t : ℝ, ∀ e ∈ D, a e = x → s e = t := by
    intro x hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    exact ⟨s e,fun f hf hfe => h f hf e he hfe⟩
  choose! t ht using hh
  have hu : D.image (rescale s a) ⊆ (E.image a).image (fun x => t x • x) := by
    intro x hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨_,mem_image_of_mem a (hd he),
      by dsimp [rescale]; rw [ht _ (mem_image_of_mem _ he) e he rfl]⟩
  exact (card_le_card hu).trans card_image_le

theorem Represents.rescaled (ha : Represents P (E.image a)) (hd : D ⊆ E)
    (hs : ∀ e ∈ D, s e ≠ 0) (hh : Stable D a s) :
    Represents P (D.image (rescale s a)) := by
  constructor
  · intro x hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    exact mul_ne_zero (hs _ he) (ha.regular _ (mem_image_of_mem a (hd he)))
  · intro x hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    rw [rescale,point_rescale (hs _ he)]
    exact ha.hit _ (mem_image_of_mem a (hd he))
  · intro x hx y hy he
    obtain ⟨e,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨f,hv,rfl⟩ := mem_image.mp hy
    rw [rescale,rescale,point_rescale (hs _ hu),point_rescale (hs _ hv)] at he
    have hg := ha.inj (mem_image_of_mem a (hd hu)) (mem_image_of_mem a (hd hv)) he
    rw [rescale,rescale,hh e hu f hv hg,hg]

theorem rescale_inj (ha : Represents P (E.image a)) (hb : Represents P (E.image b))
    (hi : Set.InjOn (fun e => (a e,b e)) ↑E) (hd : D ⊆ E)
    (hs : ∀ e ∈ D, s e ≠ 0) (ht : ∀ e ∈ D, t e ≠ 0) :
    Set.InjOn (fun e => (rescale s a e,rescale t b e)) ↑D := by
  intro e he f hf h
  have hu : point (s e • a e) = point (s f • a f) :=
    congrArg point (congrArg Prod.fst h)
  have hv : point (t e • b e) = point (t f • b f) :=
    congrArg point (congrArg Prod.snd h)
  rw [point_rescale (hs _ he),point_rescale (hs _ hf)] at hu
  rw [point_rescale (ht _ he),point_rescale (ht _ hf)] at hv
  exact hi (hd he) (hd hf) (Prod.ext
    (ha.inj (mem_image_of_mem a (hd he)) (mem_image_of_mem a (hd hf)) hu)
    (hb.inj (mem_image_of_mem b (hd he)) (mem_image_of_mem b (hd hf)) hv))

theorem gauge (a : ι → V) (D : Finset ι) (u : ι → ℝ)
    (hn : ∀ e ∈ D, u e ≠ 0)
    (hu : ∀ e ∈ D, ∀ h ∈ D, a e = a h → u e/u h ∈ F) :
    ∃ s : ι → ℝ, Stable D a s ∧ (∀ e ∈ D, s e ≠ 0) ∧
      ∀ e ∈ D, u e/s e ∈ F := by
  rcases isEmpty_or_nonempty ι with h | h
  · exact ⟨u,fun i => isEmptyElim i,hn,fun i => isEmptyElim i⟩
  have hh : ∀ x ∈ D.image a, ∃ e ∈ D, a e = x := fun _ h => mem_image.mp h
  choose! f hf using hh
  refine ⟨fun e => u (f (a e)),fun i _ j _ he => by dsimp; rw [he],?_,?_⟩
  · intro e he
    exact hn _ (hf _ (mem_image_of_mem _ he)).1
  · intro e he
    obtain ⟨h₁,h₂⟩ := hf _ (mem_image_of_mem _ he)
    exact hu _ he _ h₁ h₂.symm

def normalized (F : Finset ℝ) : Finset (ℝ × ℝ) :=
  (F ×ˢ F).image (fun z => (z.1⁻¹,z.1⁻¹*z.2))

theorem gauge_eq {u v w s t : ℝ} {a b c : V} (hu : u ≠ 0) (hw : w ≠ 0)
    (hs : s ≠ 0) (ht : t ≠ 0) (he : a + u • b = v • c) :
    s • a + (w/u/s)⁻¹ • (w • b) = ((w/u/s)⁻¹*(w/u*v/t)) • (t • c) := by
  have h₁ : (w/u/s)⁻¹*w = s*u := by field_simp
  have h₂ : (w/u/s)⁻¹*(w/u*v/t)*t = s*v := by field_simp
  rw [smul_smul,smul_smul,h₁,h₂,← smul_smul,← smul_smul,← smul_add,he]

end FourLines.Homogeneous
end
end SourceGauges

section SourceCycles

open Finset Filter EuclideanGeometry FourLines.Count
open scoped Classical Pointwise
noncomputable section
namespace FourLines.Homogeneous
open FourLines.Additive

def ShortCycles {ι : Type*} (E : Finset ι) (a b c : ι → V) (p q : ι → ℝ)
    (F : Finset ℝ) : Prop :=
  ∀ e ∈ E, ∀ h ∈ E, ∀ f ∈ E, ∀ g ∈ E, a f = a g → b f = b e → b g = b h →
    (a e = a h → (p f/p e)/(p g/p h) ∈ F) ∧
    (c e = c h → (p f/p e*q e)/(p g/p h*q h) ∈ F)

variable {ι : Type*} {E D : Finset ι} {a b c : ι → V} {s t p q : ι → ℝ}
    {P : Finset (EuclideanSpace ℝ (Fin 2))} {F : Finset ℝ} {k n : ℕ} {δ : ℝ}

theorem fix_gauges (hd : D ⊆ E) (i : V)
    (hD : ∀ e ∈ D, ∃ f ∈ E, a f = i ∧ b f = b e)
    (hi : Set.InjOn (fun e => (a e,b e)) ↑E)
    (hp : ∀ e ∈ E, p e ≠ 0) (hq : ∀ e ∈ E, q e ≠ 0)
    (he : ∀ e ∈ E, a e + p e • b e = q e • c e)
    (hc : ShortCycles E a b c p q F) :
    ∃ r s t : ι → ℝ, Stable D a r ∧ Stable D b s ∧ Stable D c t ∧
      (∀ e ∈ D, r e ≠ 0) ∧ (∀ e ∈ D, s e ≠ 0) ∧
      ∀ e ∈ D, ∃ w ∈ normalized F,
        compatible (rescale r a) (rescale s b) (rescale t c) e w := by
  rcases isEmpty_or_nonempty ι with h | h
  · exact ⟨p,p,p,fun x => isEmptyElim x,fun x => isEmptyElim x,fun x => isEmptyElim x,
      fun x => isEmptyElim x,fun x => isEmptyElim x,fun x => isEmptyElim x⟩
  choose! f hf using hD
  let s (e : ι) := p (f e)
  have hs : Stable D b s := by
    intro e hu v hv he
    obtain ⟨h₁,h₂,h₃⟩ := hf _ hu
    obtain ⟨h₄,h₅,h₆⟩ := hf _ hv
    exact congrArg p (hi h₁ h₄ (Prod.ext (h₂.trans h₅.symm) (h₃.trans (he.trans h₆.symm))))
  have hs' (e) (hu : e ∈ D) : s e ≠ 0 := hp _ (hf e hu).1
  have h₀ (e) (hu : e ∈ D) (v) (hv : v ∈ D) :=
    hc e (hd hu) v (hd hv) (f e) (hf e hu).1 (f v) (hf v hv).1
      ((hf _ hu).2.1.trans (hf _ hv).2.1.symm) (hf _ hu).2.2 (hf _ hv).2.2
  obtain ⟨r,hr,hr',hr''⟩ := gauge a D (fun e => s e/p e) (F := F)
    (fun e hu => div_ne_zero (hs' e hu) (hp _ (hd hu))) (fun e hu v hv => (h₀ e hu v hv).1)
  obtain ⟨t,ht,ht',ht''⟩ := gauge c D (fun e => s e/p e*q e) (F := F)
    (fun e hu => mul_ne_zero (div_ne_zero (hs' e hu) (hp _ (hd hu))) (hq _ (hd hu)))
    (fun e hu v hv => (h₀ e hu v hv).2)
  refine ⟨r,s,t,hr,hs,ht,hr',hs',?_⟩
  intro e hu
  refine ⟨_,mem_image.mpr ⟨(s e/p e/r e,s e/p e*q e/t e),
    mem_product.mpr ⟨hr'' _ hu,ht'' _ hu⟩,rfl⟩,?_,?_⟩
  · exact inv_ne_zero (div_ne_zero (div_ne_zero (hs' e hu) (hp _ (hd hu))) (hr' _ hu))
  · exact gauge_eq (hp e (hd hu)) (hs' e hu) (hr' _ hu) (ht' _ hu) (he _ (hd hu))

theorem short_cycles (k : ℕ) (hδ : 0 < δ) (F : Finset ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ {ι : Type*} (E : Finset ι) (P : Finset (EuclideanSpace ℝ (Fin 2)))
      (a b c : ι → V) (p q : ι → ℝ), (E.image a).card ≤ n → (E.image b).card ≤ n →
      (E.image c).card ≤ n → Represents P (E.image a) → Represents P (E.image b) →
      maxCollinear P ≤ k → Set.InjOn (fun e => (a e,b e)) ↑E →
      (∀ e ∈ E, p e ≠ 0) → (∀ e ∈ E, q e ≠ 0) →
      (∀ e ∈ E, a e + p e • b e = q e • c e) → ShortCycles E a b c p q F →
      (E.card:ℝ) < δ*(n:ℝ)^2 := by
  filter_upwards [finite_coefficients k (show 0 < (δ/2)^2 by positivity) (normalized F),
    eventually_gt_atTop 0] with n hn hn'
  intro ι E P a b c p q ha hb hc hA hB hk hi hp hq he hF
  by_contra! h
  obtain ⟨i,D,hd,hm,hD⟩ := common_star hδ hn' ha hb hi h
  obtain ⟨r,s,t,hr,hs,ht,hr',hs',hh⟩ := fix_gauges hd i hD hi hp hq he hF
  exact hm.not_gt (hn D P _ _ _ ((stable_card hr hd).trans ha) ((stable_card hs hd).trans hb)
    ((stable_card ht hd).trans hc) (hA.rescaled hd hr' hr) hk
    (rescale_inj hA hB hi hd hr' hs') hh)

end FourLines.Homogeneous
end
end SourceCycles

section SourceNorthcott

open Finset Filter EuclideanGeometry FourLines.Count
open scoped Classical Pointwise
noncomputable section
namespace FourLines.Homogeneous
open FourLines.Additive

open NumberField Height

variable {F : Type*} [Field F] [NumberField F] {C : ℝ} {S : Finset (FinitePlace F)}

def InBox (S : Finset (FinitePlace F)) (C : ℝ) (x : F) : Prop :=
  (∀ v : InfinitePlace F, v x ≤ C) ∧ ∀ v : FinitePlace F, v x ≤ if v ∈ S then C else 1

theorem finite_box (S : Finset (FinitePlace F)) (hC : 1 ≤ C) :
    {x : F | InBox S C x}.Finite := by
  let B := (∏ v : InfinitePlace F, C ^ v.mult) * ∏ _v ∈ S, C
  have hc : 0 ≤ C := zero_le_one.trans hC
  refine (finite_setOfPred_mulHeight₁_le F B).subset ?_
  intro x hx
  obtain ⟨hi,hf⟩ := hx
  have hs : Function.mulSupport (fun v : FinitePlace F => max (v x) 1) ⊆ ↑S := by
    intro v hv
    by_contra ht
    have hu := hf v
    change v ∉ S at ht
    rw [if_neg ht] at hu
    exact hv (max_eq_right hu)
  change mulHeight₁ x ≤ B
  rw [NumberField.mulHeight₁_eq,finprod_eq_prod_of_mulSupport_subset _ hs]
  apply mul_le_mul
  · exact prod_le_prod₀ (fun v _ => pow_nonneg (le_trans zero_le_one (le_max_right _ _)) _)
      (fun v _ => pow_le_pow_left₀ (le_trans zero_le_one (le_max_right _ _))
        (max_le (hi v) hC) _)
  · refine prod_le_prod₀ (fun v _ => zero_le_one.trans (le_max_right _ _)) ?_
    intro v hv
    have hu := hf v
    rw [if_pos hv] at hu
    exact max_le hu hC
  · exact prod_nonneg (fun _ _ => zero_le_one.trans (le_max_right _ _))
  · exact prod_nonneg (fun _ _ => pow_nonneg hc _)

end FourLines.Homogeneous
end
end SourceNorthcott

section SourceBalance

open Finset Filter EuclideanGeometry FourLines.Count
open scoped Classical Pointwise
noncomputable section
namespace FourLines.Homogeneous
open FourLines.Additive

variable {F : Type*} [Field F] {v : AbsoluteValue F ℝ} {a b c d C : ℝ} {p q : F}

structure Step (v : AbsoluteValue F ℝ) (C : ℝ) (p : F) (a b : ℝ) : Prop where
  start : 0 < a
  finish : 0 < b
  nonzero : p ≠ 0
  above : v p * a ≤ C * b
  below : b ≤ C * (v p * a)

theorem Step.chain (hC : 0 ≤ C) (h : Step v C p a b) (g : Step v C q a c) :
    Step v (C^2) (p/q) c b := by
  have hp := v.pos h.nonzero
  have hq := v.pos g.nonzero
  refine ⟨g.finish,h.finish,div_ne_zero h.nonzero g.nonzero,?_,?_⟩
  · rw [map_div₀,div_mul_eq_mul_div,div_le_iff₀ hq]
    calc
      _ ≤ v p * (C * (v q * a)) := mul_le_mul_of_nonneg_left g.below hp.le
      _ = C * v q * (v p * a) := by ring
      _ ≤ C * v q * (C * b) := mul_le_mul_of_nonneg_left h.above (by positivity)
      _ = _ := by ring
  · rw [map_div₀,div_mul_eq_mul_div,← mul_div_assoc,le_div_iff₀ hq]
    calc
      _ ≤ C * (v p * a) * v q := mul_le_mul_of_nonneg_right h.below hq.le
      _ = C * v p * (v q * a) := by ring
      _ ≤ C * v p * (C * c) := mul_le_mul_of_nonneg_left g.above (by positivity)
      _ = _ := by ring

theorem cycle_bound {r s : F} (hC : 0 ≤ C)
    (h₁ : Step v C p a b) (h₂ : Step v C q a c)
    (h₃ : Step v C r d b) (h₄ : Step v C s d c) :
    v ((p/q)/(r/s)) ≤ C^4 := by
  have hh := Step.chain (sq_nonneg C) (h₁.chain hC h₂) (h₃.chain hC h₄)
  have he := hh.above
  rw [← pow_mul] at he
  exact le_of_mul_le_mul_right he h₁.finish

variable {ι : Type*} {E : Finset ι} {A B D : ι → V} {P Q : ι → F}

def Balanced (E : Finset ι) (A B D : ι → V) (P Q : ι → F) (v : AbsoluteValue F ℝ)
    (C : ℝ) :=
  ∃ w : V → ℝ, ∀ e ∈ E,
    Step v C (P e) (w (B e)) (w (A e)) ∧ Step v C (P e/Q e) (w (B e)) (w (D e))

theorem Balanced.cycle (h : Balanced E A B D P Q v C) (hC : 0 ≤ C)
    {e i f g : ι} (he : e ∈ E) (hi : i ∈ E) (hf : f ∈ E) (hg : g ∈ E)
    (hu : A f = A g) (ht : B f = B e) (hw : B g = B i) :
    (A e = A i → v ((P f/P e)/(P g/P i)) ≤ C^4) ∧
    (D e = D i → v ((P f/P e*Q e)/(P g/P i*Q i)) ≤ C^4) := by
  obtain ⟨w,hh⟩ := h
  have hf' := (hh _ hf).1
  have hg' := (hh _ hg).1
  rw [hu,ht] at hf'
  rw [hw] at hg'
  constructor
  · intro hm
    have hh' := (hh _ he).1
    rw [hm] at hh'
    exact cycle_bound hC hf' hh' hg' (hh _ hi).1
  · intro hm
    have hh' := (hh _ he).2
    rw [hm] at hh'
    have h₀ := cycle_bound hC hf' hh' hg' (hh _ hi).2
    rwa [div_div_eq_mul_div (P f),div_div_eq_mul_div (P g),
      ← div_mul_eq_mul_div,← div_mul_eq_mul_div (P g)] at h₀

end FourLines.Homogeneous
end
end SourceBalance

section SourceHeight

open Finset Filter EuclideanGeometry FourLines.Count
open scoped Classical Pointwise
noncomputable section
namespace FourLines.Homogeneous
open FourLines.Additive

open NumberField Height

variable {F : Type*} [Field F] [NumberField F] {C : ℝ} {S : Finset (FinitePlace F)}

variable {ι : Type*} {E : Finset ι} {a b c : ι → V} {p q : ι → F} {δ : ℝ}

def Controlled (E : Finset ι) (a b c : ι → V) (p q : ι → F)
    (S : Finset (FinitePlace F)) (C : ℝ) :=
  (∀ v : InfinitePlace F, Balanced E a b c p q v.val C) ∧
  ∀ v : FinitePlace F, Balanced E a b c p q v.val (if v ∈ S then C else 1)

def closedRatios (σ : F →+* ℝ) (S : Finset (FinitePlace F)) (hC : 1 ≤ C) :=
  (finite_box S (one_le_pow₀ (n := 4) hC)).toFinset.image σ

theorem Controlled.cycles (h : Controlled E a b c p q S C)
    (hC : 1 ≤ C) (σ : F →+* ℝ) :
    ShortCycles E a b c (σ ∘ p) (σ ∘ q) (closedRatios σ S hC) := by
  intro e he i hi f hf g hg hu ht hw
  have hc := zero_le_one.trans hC
  have hh (v : InfinitePlace F) :=
    (h.1 v).cycle hc he hi hf hg hu ht hw
  have hk (v : FinitePlace F) :=
    (h.2 v).cycle (by split <;> positivity) he hi hf hg hu ht hw
  constructor
  · intro hm
    have h' : InBox S (C^4) ((p f/p e)/(p g/p i)) := by
      refine ⟨fun v => (hh v).1 hm,fun v => ?_⟩
      simpa only [FinitePlace.coe_apply,ite_pow,one_pow] using (hk v).1 hm
    refine mem_image.mpr ⟨(p f/p e)/(p g/p i),by simpa using h',?_⟩
    simp only [Function.comp_apply,map_div₀]
  · intro hm
    have h' : InBox S (C^4) ((p f/p e*q e)/(p g/p i*q i)) := by
      refine ⟨fun v => (hh v).2 hm,fun v => ?_⟩
      simpa only [FinitePlace.coe_apply,ite_pow,one_pow] using (hk v).2 hm
    refine mem_image.mpr ⟨(p f/p e*q e)/(p g/p i*q i),by simpa using h',?_⟩
    simp only [Function.comp_apply,map_div₀,map_mul]

theorem controlled_sparse (σ : F →+* ℝ) (S : Finset (FinitePlace F))
    (hC : 1 ≤ C) (k : ℕ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ {ι : Type*} (E : Finset ι) (P : Finset (EuclideanSpace ℝ (Fin 2)))
      (a b c : ι → V) (p q : ι → F), (E.image a).card ≤ n → (E.image b).card ≤ n →
      (E.image c).card ≤ n → Represents P (E.image a) → Represents P (E.image b) →
      maxCollinear P ≤ k → Set.InjOn (fun e => (a e,b e)) ↑E →
      (∀ e ∈ E, a e + σ (p e) • b e = σ (q e) • c e) → Controlled E a b c p q S C →
      (E.card:ℝ) < δ*(n:ℝ)^2 := by
  filter_upwards [short_cycles k hδ (closedRatios σ S hC)] with n hn
  intro ι E P a b c p q ha hb hc hA hB hk hi he h
  obtain ⟨v⟩ := (inferInstance : Nonempty (InfinitePlace F))
  obtain ⟨_,ht⟩ := h.1 v
  refine hn E P _ _ _ _ _ ha hb hc hA hB hk hi ?_ ?_ he (h.cycles hC σ)
  · intro e he'
    exact (map_ne_zero σ).mpr (ht _ he').1.nonzero
  · intro e he'
    have hq : q e ≠ 0 := fun h0 => (ht _ he').2.nonzero (by rw [h0,div_zero])
    exact (map_ne_zero σ).mpr hq

end FourLines.Homogeneous
end
end SourceHeight

section SourceLocalScalars

open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank

namespace Atlas

open Module NumberField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : IntermediateField ℚ ℝ} {a b d t ε : ℝ} {α : Type*} {x : α → E}
  {U V : Finset ℝ} {X Y : Finset α}

variable {C D A : Chart E} {u w : E} {s : α → ℝ}

variable {v : AbsoluteValue K ℝ} {M N : ℝ} {B : Basis (Idx E) ℝ E}

variable {z : E} {r p q : ℝ}

open FourLines.Homogeneous

structure Coeff (u w z : E) (a b : ℝ) : Prop where
  left : a ≠ 0
  right : b ≠ 0
  line : z = a • u + b • w
  unique : ∀ c d : ℝ, z = c • u + d • w → c = a ∧ d = b

theorem Coeff.scale (h : Coeff u w z a b) (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) :
    Coeff (p • u) (q • w) (r • z) (r*a/p) (r*b/q) := by
  refine ⟨div_ne_zero (mul_ne_zero hr h.left) hp,div_ne_zero (mul_ne_zero hr h.right) hq,?_,?_⟩
  · rw [h.line,smul_add,smul_smul,smul_smul,smul_smul,smul_smul,
      div_mul_cancel₀ _ hp,div_mul_cancel₀ _ hq]
  intro c d he
  have hh := congrArg (r⁻¹ • ·) he
  rw [inv_smul_smul₀ hr,smul_add,smul_smul,smul_smul,smul_smul,smul_smul] at hh
  obtain ⟨h₁,h₂⟩ := h.unique _ _ hh
  rw [← h₁,← h₂]
  constructor <;> field_simp

theorem Coeff.rational (h : Coeff u w z a b)
    (hu : Rational K C u) (hw : Rational K C w) (hz : Rational K C z) : a ∈ K ∧ b ∈ K :=
  pair_rational hu hw hz h.line h.unique

theorem Coeff.mem (h : Coeff u w z a b)
    (hu : ∀ i, C u i ∈ U) (hw : ∀ i, C w i ∈ U) (hz : ∀ i, C z i ∈ U) :
    a ∈ cache E U ∧ b ∈ cache E U :=
  pair_cache hu hw hz h.line h.unique

def Steps (v : AbsoluteValue K ℝ) (C : Chart E) (M : ℝ) (u w z : E) (a b : ℝ) :=
  Step v M (takeK K a) (mag v C u) (mag v C z) ∧
  Step v M (takeK K b) (mag v C w) (mag v C z)

theorem shift_step (ha : a ∈ K) (hp : p ∈ K) (hp' : p ≠ 0)
    (hr : r ∈ K) (hr' : r ≠ 0)
    (h : Step v M (takeK K (r*a/p)) (mag v C (p • u)) (mag v C (r • z))) :
    Step v M (takeK K a) (mag v C u) (mag v C z) := by
  have hv := sizeAt_pos v hr hr'
  have hu := sizeAt_pos v hp hp'
  have he : v (takeK K (r*a/p))*mag v C (p • u) =
      sizeAt v r * (v (takeK K a)*mag v C u) := by
    change sizeAt v (r*a/p)*_ = _
    rw [mag_smul v C hp,← mul_assoc,← sizeAt_mul v (K.div_mem (K.mul_mem hr ha) hp),
      div_mul_cancel₀ _ hp',sizeAt_mul v hr,mul_assoc]
    rfl
  have hn : a ≠ 0 := fun h₀ => h.nonzero (by simp [h₀])
  have hs := h.start
  have hf := h.finish
  rw [mag_smul v C hp] at hs
  rw [mag_smul v C hr] at hf
  refine ⟨pos_of_mul_pos_right hs hu.le,pos_of_mul_pos_right hf hv.le,takeK_ne ha hn,?_,?_⟩
  · apply le_of_mul_le_mul_left _ hv
    rw [← he,mul_left_comm (sizeAt v r),← mag_smul v C hr]
    exact h.above
  apply le_of_mul_le_mul_left _ hv
  rw [mul_left_comm (sizeAt v r) M,← he,← mag_smul v C hr]
  exact h.below

def Safe (v : AbsoluteValue K ℝ) (C : Chart E) (M : ℝ) (u w z : E) :=
  ∀ p q r : ℝ, p ≠ 0 → q ≠ 0 → r ≠ 0 →
    Rational K C (p • u) → Rational K C (q • w) → Rational K C (r • z) →
    ∀ a b, Coeff (p • u) (q • w) (r • z) a b →
      Steps v C M (p • u) (q • w) (r • z) a b

def Standard (K : IntermediateField ℚ ℝ) (C : Chart E) (u : E) (p : ℝ) :=
  u ≠ 0 ∧ p ≠ 0 ∧ Rational K C (p • u)

theorem Standard.change (h : Standard K C u p) (hr : r ≠ 0) (hr' : Rational K C (r • u)) :
    p/r ∈ K := hr'.factor (smul_ne_zero hr h.1)
  (by rw [smul_smul,div_mul_cancel₀ _ hr]; exact h.2.2)

theorem safe_of_one (hu : Standard K C u p) (hw : Standard K C w q) (hz : Standard K C z r)
    (h : ∀ a b, Coeff (p • u) (q • w) (r • z) a b →
      Steps v C M (p • u) (q • w) (r • z) a b) :
    Safe v C M u w z := by
  intro i j k hi hj hk hi' hj' hk' a b he
  obtain ⟨ha,hb⟩ := he.rational hi' hj' hk'
  have he' := he.scale (div_ne_zero hu.2.1 hi) (div_ne_zero hw.2.1 hj)
    (div_ne_zero hz.2.1 hk)
  rw [smul_smul,smul_smul,smul_smul,div_mul_cancel₀ _ hi,div_mul_cancel₀ _ hj,
    div_mul_cancel₀ _ hk] at he'
  have h' := h _ _ he'
  have h₁ : (p/i) • i • u = p • u := by rw [smul_smul,div_mul_cancel₀ _ hi]
  have h₂ : (q/j) • j • w = q • w := by rw [smul_smul,div_mul_cancel₀ _ hj]
  have h₃ : (r/k) • k • z = r • z := by rw [smul_smul,div_mul_cancel₀ _ hk]
  exact ⟨shift_step ha (hu.change hi hi') (div_ne_zero hu.2.1 hi)
      (hz.change hk hk') (div_ne_zero hz.2.1 hk) (by rw [h₁,h₃]; exact h'.1),
    shift_step hb (hw.change hj hj') (div_ne_zero hw.2.1 hj)
      (hz.change hk hk') (div_ne_zero hz.2.1 hk) (by rw [h₂,h₃]; exact h'.2)⟩

end Atlas

end FourLines.FiniteRank
end
end SourceLocalScalars

section SourceExactNorm

open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank

namespace Atlas

open Module NumberField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : IntermediateField ℚ ℝ} {a b d t ε : ℝ} {α : Type*} {x : α → E}
  {U V : Finset ℝ} {X Y : Finset α}

variable {C D A : Chart E} {u w : E} {s : α → ℝ}

variable {v : AbsoluteValue K ℝ} {M N : ℝ} {B : Basis (Idx E) ℝ E}

variable {z : E} {r p q : ℝ}

open FourLines.Homogeneous

def Calm (v : AbsoluteValue K ℝ) (C : Chart E) (x : α → E) (X : Finset α) (M : ℝ) :=
  ∀ i ∈ X, ∀ j ∈ X, ∀ k ∈ X, Safe v C M (x i) (x j) (x k)

theorem Clean.step (h : Clean E U v M) (hc : a ∈ cache E U) (ha : a ∈ K) (hn : a ≠ 0)
    (hp : 0 < p) (hq : 0 < q) (hl : p ≤ M^2*q) (hr : q ≤ M^2*p) :
    Step v (M^3) (takeK K a) p q := by
  have hm := h.pos
  refine ⟨hp,hq,takeK_ne ha hn,?_,?_⟩
  · exact (mul_le_mul (h.above _ hc ha) hl hp.le hm.le).trans_eq (by ring)
  have he : 1 ≤ M * v (takeK K a) := h.below _ hc ha hn
  calc
    _ ≤ M^2*p := hr
    _ ≤ (M * v (takeK K a)) * (M^2*p) := le_mul_of_one_le_left (by positivity) he
    _ = _ := by ring

theorem Clean.calm (h : Clean E U v M)
    (hl : Listed U D x X s) (hn : ∀ i ∈ X, x i ≠ 0)
    (hr : ∀ i ∈ X, Rational K C (s i • x i))
    (hm : ∀ i ∈ X, ∀ j ∈ X, mag v C (s i • x i) ≤ M^2*mag v C (s j • x j)) :
    Calm v C x X (M^3) := by
  have hs (i) (hi : i ∈ X) : Standard K C (x i) (s i) :=
    ⟨hn _ hi,hl.1 _ hi,hr _ hi⟩
  have hp (i) (hi : i ∈ X) := mag_pos v (hr i hi) (smul_ne_zero (hl.1 i hi) (hn i hi))
  intro i hi j hj k hk
  apply safe_of_one (hs _ hi) (hs _ hj) (hs _ hk)
  intro a b he
  obtain ⟨ha,hb⟩ := he.rational (hr _ hi) (hr _ hj) (hr _ hk)
  obtain ⟨ha',hb'⟩ := he.mem (hl.2 _ hi) (hl.2 _ hj) (hl.2 _ hk)
  exact ⟨h.step ha' ha he.left (hp _ hi) (hp _ hk) (hm i hi k hk) (hm k hk i hi),
    h.step hb' hb he.right (hp _ hj) (hp _ hk) (hm j hj k hk) (hm k hk j hj)⟩

theorem Listed.scale (h : Listed U D x X s) (ha : a ≠ 0) :
    ∃ D' : Chart E, Listed U D' x X (fun l => a*s l) := by
  let r : ∀ _ : Idx E, a ≠ 0 := fun _ => ha
  refine ⟨(shifted (Basis.ofEquivFun D) r).equivFun,
    fun l hl => mul_ne_zero ha (h.1 _ hl),fun l hl i => ?_⟩
  rw [mul_smul,shifted_coord,Basis.equivFun_ofEquivFun,mul_div_cancel_left₀ _ ha]
  exact h.2 _ hl _

theorem Joined.calm [FiniteDimensional ℝ E] {s' : α → ℝ} (h : Joined U x t X Y)
    (hv : Clean E U v 1) (hu : ∀ a ∈ U, a ∈ K) (hm : Match K D C a)
    (ht : 0 < t) (hc : Listed U C x X s) (hd : Listed U D x Y s')
    (hx : HyperSmall X x t) (hy : HyperSmall Y x t)
    (hx' : ∀ l ∈ X, x l ≠ 0) (hy' : ∀ l ∈ Y, x l ≠ 0) :
    Calm v C x Y 1 := by
  obtain ⟨D',hd'⟩ := hd.scale hm.1
  have hr (l) (hl : l ∈ Y) := rational_table hu (hd.2 l hl)
  have he (l) (hl : l ∈ Y) : mag v C ((a*s' l) • x l) = amp v D C a := by
    rw [mul_smul,h.similarity hv hu hm ht hc hd hx hy hx' hy' (hr l hl),
      hv.mag_one (hr l hl) (smul_ne_zero (hd.1 l hl) (hy' l hl)) (hd.2 l hl),mul_one]
  have hh : Calm v C x Y (1^3) := by
    apply hv.calm hd' hy'
    · intro l hl
      rw [mul_smul]
      exact (hm.2 _).mp (hr l hl)
    intro l hl j hj
    rw [he l hl,he j hj,one_pow,one_mul]
  simpa only [one_pow] using hh

end Atlas

end FourLines.FiniteRank
end
end SourceExactNorm

section SourceArchCover

open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank

namespace Atlas

open Module NumberField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : IntermediateField ℚ ℝ} {a b d t ε : ℝ} {α : Type*} {x : α → E}
  {U V : Finset ℝ} {X Y : Finset α}

variable {C D A : Chart E} {u w : E} {s : α → ℝ}

variable {v : AbsoluteValue K ℝ} {M N : ℝ} {B : Basis (Idx E) ℝ E}

variable {z : E} {r p q : ℝ}

open FourLines.Homogeneous

def drops (v : AbsoluteValue K ℝ) (C : Chart E) (x : α → E)
    (X : Finset α) (s : α → ℝ) (M : ℝ) :=
  X.filter fun j => ∃ i ∈ X, M^2*mag v C (s j • x j) < mag v C (s i • x i)

variable [FiniteDimensional ℝ E] {W : Finset (AbsoluteValue K ℝ)}

theorem small_drops (h : Clean E U v M)
    (hl : Listed U D x X s) (hr : ∀ i ∈ X, Rational K C (s i • x i))
    (hx : HyperSmall X x t) (ht : 0 < t) :
    ((drops v C x X s M).card:ℝ) < t := by
  let g (l) := mag v C (s l • x l)
  let Y := drops v C x X s M
  by_contra! hsmall
  have hy : Y.Nonempty := card_pos.mp (Nat.cast_pos.mp (ht.trans_le hsmall))
  have hs : Y ⊆ X := filter_subset _ _
  obtain ⟨l,hl',hmax⟩ := Y.exists_max_image g hy
  obtain ⟨B,hB⟩ := basis_on ((hx.mono hs le_rfl).spans hsmall) (s := s)
    (fun i hi => hl.1 i (hs hi))
  obtain ⟨_,i,hi,hlt⟩ := mem_filter.mp hl'
  apply hlt.not_ge
  have he (j) : (∀ k, D (B j) k ∈ U) ∧ Rational K C (B j) ∧ mag v C (B j) ≤ g l := by
    obtain ⟨p,hp,hp'⟩ := hB j
    rw [hp']
    exact ⟨hl.2 _ (hs hp),hr _ (hs hp),hmax _ hp⟩
  have hh := h.eval (B := B) (a := 1) (C := C) (fun j => (he j).1)
    (fun j => mem_insert_of_mem (mem_insert_of_mem (hl.2 _ hi j)))
    (fun j => by rw [one_smul]; exact (he j).2.1) (by rw [one_smul]; exact hr _ hi)
    one_ne_zero (show 0 ≤ g l from mag_nonneg ..)
    (fun j => by rw [one_smul]; exact (he j).2.2)
  rwa [one_smul] at hh

theorem finite_calm (hv : ∀ v ∈ W, Clean E U v M)
    (hl : Listed U D x X s) (hn : ∀ i ∈ X, x i ≠ 0)
    (hr : ∀ i ∈ X, Rational K C (s i • x i)) (hx : HyperSmall X x t) (ht : 0 < t) :
    ∃ Z : Finset α, (Z.card:ℝ) ≤ W.card*t ∧ ∀ v ∈ W, Calm v C x (X \ Z) (M^3) := by
  let Z := W.biUnion fun v => drops v C x X s M
  refine ⟨Z,?_,fun v hV => ?_⟩
  · have hh (v) (hV : v ∈ W) := small_drops (hv _ hV) hl hr hx ht
    apply (Nat.cast_le.mpr (card_biUnion_le : Z.card ≤ _)).trans
    rw [Nat.cast_sum]
    exact (sum_le_sum (fun i hi => (hh _ hi).le)).trans_eq (by rw [sum_const,nsmul_eq_mul])
  have hs : X \ Z ⊆ X := sdiff_subset
  apply (hv _ hV).calm (D := D) (s := s)
    ⟨fun i hi => hl.1 i (hs hi),fun i hi => hl.2 i (hs hi)⟩
    (fun i hi => hn _ (hs hi)) (fun i hi => hr _ (hs hi))
  intro i hi j hj
  exact le_of_not_gt fun h => (mem_sdiff.mp hj).2
    (mem_biUnion.mpr ⟨v,hV,mem_filter.mpr ⟨hs hj,i,hs hi,h⟩⟩)

theorem covered_places (hv : ∀ v ∈ W, Clean E (refined E U) v M)
    (ht : 0 < t) (hh : SpansOn X x → HasTable U x X) (hx : HyperSmall X x t)
    (hn : ∀ i ∈ X, x i ≠ 0) (hy : Y ⊆ X) (hr : ∀ i ∈ Y, Ray K C (x i)) :
    ∃ Z : Finset α, (Z.card:ℝ) ≤ (budget E+W.card)*t ∧
      ∀ v ∈ W, Calm v C x (Y \ Z) (M^3) := by
  by_cases hc : budget E*t < Y.card
  · have hs := hx.mono hy le_rfl
    have hh' := hs.spans ((le_mul_of_one_le_left ht.le (one_budget E)).trans hc.le)
    obtain ⟨D,s,h₁,h₂⟩ := refine_list hs ht hc ((hh (hh'.mono hy)).mono (Subset.refl _) hy)
      (fun i hi => hn _ (hy hi)) hr
    obtain ⟨Z,hz,he⟩ := finite_calm hv h₁ (fun i hi => hn _ (hy hi)) h₂ hs ht
    exact ⟨Z,hz.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (zero_le_one.trans (one_budget E))) ht.le),he⟩
  refine ⟨Y,(le_of_not_gt hc).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (by positivity)) ht.le),?_⟩
  simp [Calm]

end Atlas

end FourLines.FiniteRank
end
end SourceArchCover

section SourceAllNorms

open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank

namespace Atlas

open Module NumberField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : IntermediateField ℚ ℝ} {a b d t ε : ℝ} {α : Type*} {x : α → E}
  {U V : Finset ℝ} {X Y : Finset α}

variable {C D A : Chart E} {u w : E} {s : α → ℝ}

variable {v : AbsoluteValue K ℝ} {M N : ℝ} {B : Basis (Idx E) ℝ E}

variable {z : E} {r p q : ℝ}

open FourLines.Homogeneous

variable [NumberField K] {S : Finset (FinitePlace K)}

def extras (S : Finset (FinitePlace K)) : Finset (AbsoluteValue K ℝ) :=
  (univ.image (fun v : InfinitePlace K => v.val)) ∪ (S.image (fun v => v.val))

structure Primary (S : Finset (FinitePlace K)) (C : Chart E) (u w z : E) : Prop where
  left : Ray K C u
  right : Ray K C w
  result : Ray K C z
  good : ∀ v : FinitePlace K, v ∉ S → Safe v.val C 1 u w z

structure Ready (S : Finset (FinitePlace K)) (C : Chart E) (M : ℝ) (u w z : E) : Prop where
  base : Primary S C u w z
  other : ∀ v ∈ extras S, Safe v C M u w z

theorem Ready.finite (h : Ready S C M u w z) (v : FinitePlace K) :
    Safe v.val C (if v ∈ S then M else 1) u w z := by
  split
  · rename_i hv
    exact h.other v.val (mem_union_right _ (mem_image_of_mem _ hv))
  exact h.base.good v (by assumption)

theorem Ready.arch (h : Ready S C M u w z) (v : InfinitePlace K) :
    Safe v.val C M u w z :=
  h.other v.val (mem_union_left _ (mem_image_of_mem _ (mem_univ v)))

theorem primary_agreement [FiniteDimensional ℝ E] {s' : α → ℝ}
    (h : Joined U x t X Y) (hU : ∀ a ∈ U, a ∈ K) (ht : 0 < t)
    (hc : Listed U C x X s) (hd : Listed U D x Y s')
    (hx : HyperSmall X x t) (hy : HyperSmall Y x t)
    (hx' : ∀ l ∈ X, x l ≠ 0) (hy' : ∀ l ∈ Y, x l ≠ 0)
    (hv : ∀ v : FinitePlace K, v ∉ S → Clean E U v.val 1) :
    ∀ i ∈ Y, ∀ j ∈ Y, ∀ k ∈ Y, Primary S C (x i) (x j) (x k) := by
  obtain ⟨a,ha⟩ := h.matching hU hy ht (hc.rays hU) (hd.rays hU)
  have he (l) (hl : l ∈ Y) := ha.ray (hd.rays hU _ hl)
  intro i hi j hj k hk
  exact ⟨he _ hi,he _ hj,he _ hk,fun v hg =>
    h.calm (hv _ hg) hU ha ht hc hd hx hy hx' hy' i hi j hj k hk⟩

theorem eventual_clean (S : Finset (FinitePlace K)) (U : Finset ℝ)
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∀ᶠ M : ℝ in atTop, ∀ v ∈ extras S, Clean E (refined E U) v M :=
  (eventually_all_finset _).mpr fun _ _ => clean_large ..

theorem secondary_cover [FiniteDimensional ℝ E]
    (hv : ∀ v ∈ extras S, Clean E (refined E U) v M)
    (ht : 0 < t) (hh : SpansOn X x → HasTable U x X) (hx : HyperSmall X x t)
    (hn : ∀ i ∈ X, x i ≠ 0) (C : Chart E) :
    ∃ Z : Finset α, (Z.card:ℝ) ≤ (budget E+(extras S).card)*t ∧
      ∀ i ∈ X \ Z, ∀ j ∈ X \ Z, ∀ k ∈ X \ Z,
        Primary S C (x i) (x j) (x k) → Ready S C (M^3) (x i) (x j) (x k) := by
  let Y := X.filter fun i => Ray K C (x i)
  obtain ⟨Z,hz,he⟩ := covered_places hv ht hh hx hn (show Y ⊆ X from filter_subset _ _)
    (fun _ hi => (mem_filter.mp hi).2)
  have hy (i) (hi : i ∈ X \ Z) (hr : Ray K C (x i)) : i ∈ Y \ Z :=
    mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_sdiff.mp hi).1,hr⟩,(mem_sdiff.mp hi).2⟩
  exact ⟨Z,hz,fun i hi j hj k hk hp => ⟨hp,fun v hw =>
    he v hw _ (hy _ hi hp.left) _ (hy _ hj hp.right) _ (hy _ hk hp.result)⟩⟩

end Atlas

end FourLines.FiniteRank
end
end SourceAllNorms

section SourceAtlasModel

open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank

namespace Atlas

open Module NumberField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : IntermediateField ℚ ℝ} {a b d t ε : ℝ} {α : Type*} {x : α → E}
  {U V : Finset ℝ} {X Y : Finset α}

variable {C D A : Chart E} {u w : E} {s : α → ℝ}

variable {v : AbsoluteValue K ℝ} {M N : ℝ} {B : Basis (Idx E) ℝ E}

variable {z : E} {r p q : ℝ}

open FourLines.Homogeneous

variable {I L : Type*} {R : L → Homogeneous.V} {f g h : I → L} {T : Finset I}
  {y : L → E} {l m : I → ℝ}

theorem steps_ratio {a b d : ℝ} {u w : K} (hM : 1 ≤ M)
    (hu : Step v M u a d) (hw : Step v M w b d) :
    Step v (M^2) (w/u) b a ∧ Step v (M^2) ((w/u)/u⁻¹) b d := by
  have hm := zero_le_one.trans hM
  have h' := v.pos hu.nonzero
  have he : M ≤ M^2 := by nlinarith
  refine ⟨⟨hw.start,hu.start,div_ne_zero hw.nonzero hu.nonzero,?_,?_⟩,?_⟩
  · rw [map_div₀,div_mul_eq_mul_div,div_le_iff₀ h']
    apply (hw.above.trans (mul_le_mul_of_nonneg_left hu.below hm)).trans_eq
    ring
  · rw [map_div₀,div_mul_eq_mul_div,← mul_div_assoc,le_div_iff₀ h']
    rw [mul_comm a]
    apply (hu.above.trans (mul_le_mul_of_nonneg_left hw.below hm)).trans_eq
    ring
  rw [div_inv_eq_mul,div_mul_cancel₀ _ hu.nonzero]
  exact ⟨hw.start,hw.finish,hw.nonzero,
    hw.above.trans (mul_le_mul_of_nonneg_right he hw.finish.le),
    hw.below.trans (mul_le_mul_of_nonneg_right he
      (mul_nonneg (v.nonneg _) hw.start.le))⟩

theorem balanced_model (hR : Function.Injective R) (hM : 1 ≤ M)
    (hs : ∀ i ∈ T, Steps v C M (y (f i)) (y (g i)) (y (h i)) (l i) (m i)) :
    Balanced T (R ∘ f) (R ∘ g) (R ∘ h) (fun i => takeK K (m i) / takeK K (l i))
      (fun i => (takeK K (l i))⁻¹) v (M^2) := by
  refine ⟨Function.extend R (fun i => mag v C (y i)) (fun _ => 0),fun i hi => ?_⟩
  simp only [Function.comp_apply,hR.extend_apply]
  exact steps_ratio hM (hs i hi).1 (hs i hi).2

def pick (K : IntermediateField ℚ ℝ) (C : Chart E) (x : E) : ℝ :=
  if h : Ray K C x then h.choose else 1

theorem pick_ne (K : IntermediateField ℚ ℝ) (C : Chart E) (x : E) :
    pick K C x ≠ 0 := by
  unfold pick
  split
  · rename_i h; exact h.choose_spec.1
  exact one_ne_zero

theorem Ray.picked (h : Ray K C u) : Rational K C (pick K C u • u) := by
  rw [pick,dif_pos h]
  exact h.choose_spec.2

theorem equation {x y z : Homogeneous.V} (ha : a ∈ K) (hb : b ∈ K)
    (hn : a ≠ 0) (he : z = a • x + b • y) :
    x + K.val.toRingHom (takeK K b/takeK K a) • y =
      K.val.toRingHom ((takeK K a)⁻¹) • z := by
  rw [map_div₀,map_inv₀,he]
  change x + ((takeK K b : ℝ)/(takeK K a : ℝ)) • y =
    (takeK K a : ℝ)⁻¹ • (a • x + b • y)
  rw [coe_takeK ha,coe_takeK hb,smul_add,inv_smul_smul₀ hn,smul_smul,div_eq_inv_mul]

variable [NumberField K] {S : Finset (FinitePlace K)}

theorem Ready.steps (h : Ready S C M u w z)
    (he : Coeff (pick K C u • u) (pick K C w • w) (pick K C z • z) a b)
    (hv : Safe v C N u w z) :
    Steps v C N (pick K C u • u) (pick K C w • w) (pick K C z • z) a b :=
  hv _ _ _ (pick_ne K C u) (pick_ne K C w) (pick_ne K C z)
    h.base.left.picked h.base.right.picked h.base.result.picked _ _ he

theorem control_model (hR : Function.Injective R) (hM : 1 ≤ M)
    (hs : ∀ i ∈ T, Ready S C M (y (f i)) (y (g i)) (y (h i)))
    (he : ∀ i ∈ T, Coeff (pick K C (y (f i)) • y (f i)) (pick K C (y (g i)) • y (g i))
      (pick K C (y (h i)) • y (h i)) (l i) (m i)) :
    Controlled T (R ∘ f) (R ∘ g) (R ∘ h) (fun i => takeK K (m i) / takeK K (l i))
      (fun i => (takeK K (l i))⁻¹) S (M^2) := by
  let y' (l) := pick K C (y l) • y l
  constructor
  · exact fun v => balanced_model (y := y') (C := C) hR hM
      (fun i hi => (hs _ hi).steps (he _ hi) ((hs _ hi).arch v))
  intro v
  have hn : 1 ≤ (if v ∈ S then M else 1) := by split <;> first | assumption | exact le_rfl
  have hh := balanced_model (T := T) (y := y') (C := C) (f := f) (g := g) (h := h)
    (l := l) (m := m) (v := v.val) hR hn
    (fun i hi => (hs _ hi).steps (he _ hi) ((hs _ hi).finite v))
  rwa [ite_pow,one_pow] at hh

end Atlas

end FourLines.FiniteRank
end
end SourceAtlasModel

section SourceSparseModel

open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank

namespace Atlas

open Module NumberField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : IntermediateField ℚ ℝ} {a b d t ε : ℝ} {α : Type*} {x : α → E}
  {U V : Finset ℝ} {X Y : Finset α}

variable {C D A : Chart E} {u w : E} {s : α → ℝ}

variable {v : AbsoluteValue K ℝ} {M N : ℝ} {B : Basis (Idx E) ℝ E}

variable {z : E} {r p q : ℝ}

open FourLines.Homogeneous

open Infinity

variable {I L : Type*} {R : L → Homogeneous.V} {A' : I → Fin 4 → L} {m : L → ℝ}
    {k : ℕ} [NumberField K] {S : Finset (FinitePlace K)}

def FirstThree (A' : I → Fin 4 → L) (m : L → ℝ) (x : L → E) (i : I) :=
  Coeff (x (A' i 0)) (x (A' i 1)) (x (A' i 2)) (1-weight A' m i 2) (weight A' m i 2)

theorem sparse_ready (S : Finset (FinitePlace K)) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hM : 1 ≤ M) (k : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (C : Chart E) {I L : Type*} (T : Finset I) (A' : I → Fin 4 → L)
      (m : L → ℝ) (R : L → Homogeneous.V) (x : L → E), Model A' m k R →
      (∀ j, (T.image (fun i => A' i j)).card ≤ n) →
      (∀ i ∈ T, FirstThree A' m x i) →
      (∀ i ∈ T, Ready S C M (x (A' i 0)) (x (A' i 1)) (x (A' i 2))) →
      (T.card:ℝ) < ε*(n:ℝ)^2 := by
  filter_upwards [controlled_sparse K.val.toRingHom S (one_le_pow₀ (n := 2) hM) k he]
    with n hn
  intro C I L T A' m R x hR ht hh hs
  obtain ⟨P,hP,hp⟩ := hR.bound
  let g (j : Fin 4) i := A' i j
  let f (l : L) := pick K C (x l)
  have hf (l) : f l ≠ 0 := pick_ne _ _ _
  let y (l) := (f l)⁻¹
  have hy (l) : y l ≠ 0 := inv_ne_zero (hf _)
  let Y := scaled R y
  have hY : Function.Injective Y := fun l l' h => scaled_inj hR (hy l) (hy l') h
  have hZ (j : Fin 4) : (T.image (Y ∘ g j)).card ≤ n := by
    rw [← image_image]
    exact card_image_le.trans (ht j)
  let a i := f (g 2 i)*(1-weight A' m i 2)/f (g 0 i)
  let b i := f (g 2 i)*weight A' m i 2/f (g 1 i)
  have ha (i) (hi : i ∈ T) :
      Coeff (f (g 0 i) • x (g 0 i)) (f (g 1 i) • x (g 1 i))
        (f (g 2 i) • x (g 2 i)) (a i) (b i) :=
    Coeff.scale (hh _ hi) (hf _) (hf _) (hf _)
  have hc := control_model (T := T) (y := x) (f := g 0) (g := g 1) (h := g 2)
    (l := a) (m := b) hY hM hs ha
  refine hn T P _ _ _ _ _ (hZ 0) (hZ 1) (hZ 2)
    (scaled_rep hR hp (fun _ _ => hy _)) (scaled_rep hR hp (fun _ _ => hy _)) hP ?_ ?_ hc
  · intro i _ j _ he
    exact hR.pairs 0 1 (by decide) (Prod.ext (hY (congrArg Prod.fst he))
      (hY (congrArg Prod.snd he)))
  intro i hi
  have h₀ := (hs _ hi).base
  obtain ⟨h₁,h₂⟩ := (ha i hi).rational h₀.left.picked h₀.right.picked h₀.result.picked
  apply equation h₁ h₂ (ha i hi).left
  have he (l) : Y l = f l • R l := by simp [Y,scaled,y]
  simp only [Function.comp_apply,he,a,b,g]
  rw [hR.linear i 2,smul_add,smul_smul,smul_smul,smul_smul,smul_smul,
    div_mul_cancel₀ _ (hf _),div_mul_cancel₀ _ (hf _)]

end Atlas

end FourLines.FiniteRank
end
end SourceSparseModel

section SourceRootModel

open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank

open Arrays Rooted Sweep

variable {L a δ : ℝ} {S : Patches L a δ} {B B' : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {P : B.Physical D} {d : ℕ}
    {v : B.Decoration d} {w : B'.Decoration d} {T : Cut P G} {ν : ℕ → ℕ}
    {k J : ℕ} {r : ℝ}

open MeasureTheory

variable {ι : Type*} {F : Filter ι} {Y : ι → View} {K : ℕ} {u : View} {ε t b : ℝ}

variable {f : Row d} {H : Space d} {η : ℕ → ℕ} {N : ℕ}

namespace Sweep

variable {M C : ℝ} {i j : Fin 4} {c : B.Carrier → Bool}

variable {m n R : ℕ} {p q z : Index} {X Y' : Finset Index} {a₁ : Bool}

open Atlas NumberField

variable {F₀ : IntermediateField ℚ ℝ} [NumberField F₀] {places : Finset (FinitePlace F₀)}
    {W : Atlas.Chart (LiftSpace H)} {P' : B.Physical D} {T' : Cut P' G}

def tip (P : B.Physical D) (v : B.Decoration d) (H : Space d) (z : Index) (i : Fin 4) :=
  globalLift P v H (tooth B i z)

def PreparedSite (P : B.Physical D) (v : B.Decoration d) (H : Space d)
    (places : Finset (FinitePlace F₀)) (W : Atlas.Chart (LiftSpace H)) (M : ℝ) (z : Index) :=
  Ready places W M (tip P v H z 0) (tip P v H z 1) (tip P v H z 2)

def RawSite (P : B.Physical D) (v : B.Decoration d) (H : Space d)
    (places : Finset (FinitePlace F₀)) (W : Atlas.Chart (LiftSpace H)) (z : Index) :=
  Primary places W (tip P v H z 0) (tip P v H z 1) (tip P v H z 2)

theorem model_lift {I L : Type*} {A : I → Fin 4 → L} {m : L → ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {x : L → E}
    (ht : ∀ i, Function.Injective (m ∘ A i))
    (hr : ∀ y, evaluate x y ∈ redrawings A m)
    (i : I) (hc : ∀ a b : ℝ, x (A i 2) = a • x (A i 0) + b • x (A i 1) →
      a+b = 1 ∧ a*m (A i 0)+b*m (A i 1) = m (A i 2)) : FirstThree A m x i := by
  let t := weight A m i 2
  have he : x (A i 2) = (1-t) • x (A i 0) + t • x (A i 1) := by
    let B := Module.finBasis ℝ E
    apply B.ext_elem
    intro j
    have hh := weight_eq ht (hr (B.coord j)) i 2
    change B.coord j (x (A i 2)) = B.coord j (x (A i 0)) +
      t * (B.coord j (x (A i 1)) - B.coord j (x (A i 0))) at hh
    change B.coord j _ = B.coord j _
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,hh]
    ring
  have h₁ : m (A i 0) ≠ m (A i 1) := (ht i).ne (by decide)
  have h₂ : m (A i 2) ≠ m (A i 0) := (ht i).ne (by decide)
  have h₃ : m (A i 2) ≠ m (A i 1) := (ht i).ne (by decide)
  have h₄ := (hc _ _ he).2
  change Coeff _ _ _ (1-t) t
  refine ⟨?_,?_,he,?_⟩
  · intro hu
    apply h₃
    rw [show t = 1 from (sub_eq_zero.mp hu).symm] at h₄
    linarith only [h₄]
  · intro hu
    apply h₂
    rw [hu] at h₄
    linarith only [h₄]
  intro a b hh
  obtain ⟨hs,hm⟩ := hc _ _ hh
  have ha : a = 1-t := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr h₁)
    linear_combination hm - h₄ - m (A i 1)*hs
  exact ⟨ha,by linarith only [hs,ha]⟩

theorem on_mark (h : MinimalBlock G v f H) (P : B.Physical D)
    (ht : ∀ e, Function.Injective (T'.m u ∘ T'.role u e))
    (e : T'.marks u) (he : markedTag D v f e.val.val) :
    FirstThree (T'.role u) (T'.m u) (globalLift P v H ∘ Subtype.val) e := by
  have hh : ∀ g : T'.marks u, ∃ p, B.chosen D p ∧
      ∀ i, (T'.role u g i).val = B.atRole p i :=
    fun g => ⟨g.val,(T'.mem_marks.mp g.property).2.1,fun _ => rfl⟩
  apply model_lift ht (global_redraw h.data.redraws P H Subtype.val hh)
  obtain ⟨p,hp⟩ := h.data.slope
  obtain ⟨j,hj⟩ := h.data.one
  obtain ⟨hc,he⟩ := (markedTag_at _ _ _ _).mp he
  have hl (i) := P.good.chosen_live hc i
  have hm (i) := h.block.2.2.2 _ (hl i) ((h.block.2.1 _ hc i 0).trans he)
  intro a b hab
  have eq (k : Fin d) : v (B.atRole e.val 2) k =
      a*v (B.atRole e.val 0) k + b*v (B.atRole e.val 1) k := by
    have heq := congrArg (fun x : LiftSpace H => x.1.val k) hab
    simp only [Function.comp_apply,globalLift,Cut.role,Prod.fst_add,Prod.smul_fst,
      Submodule.coe_add,Submodule.coe_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      attr_coe (hm 2),attr_coe (hm 1),attr_coe (hm 0)] at heq
    exact heq
  have h₁ := eq j
  have h₂ := eq p
  rw [hj _ (hl 2),hj _ (hl 0),hj _ (hl 1),mul_one,mul_one] at h₁
  rw [hp _ (hl 2),hp _ (hl 0),hp _ (hl 1)] at h₂
  exact ⟨h₁.symm,h₂.symm⟩

end Sweep

end FourLines.FiniteRank
end
end SourceRootModel

section SourceRootSparse

open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank

open Arrays Rooted Sweep

variable {L a δ : ℝ} {S : Patches L a δ} {B B' : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {P : B.Physical D} {d : ℕ}
    {v : B.Decoration d} {w : B'.Decoration d} {T : Cut P G} {ν : ℕ → ℕ}
    {k J : ℕ} {r : ℝ}

open MeasureTheory

variable {ι : Type*} {F : Filter ι} {Y : ι → View} {K : ℕ} {u : View} {ε t b : ℝ}

variable {f : Row d} {H : Space d} {η : ℕ → ℕ} {N : ℕ}

namespace Sweep

variable {M C : ℝ} {i j : Fin 4} {c : B.Carrier → Bool}

variable {m n R : ℕ} {p q z : Index} {X Y' : Finset Index} {a₁ : Bool}

open Atlas NumberField

variable {F₀ : IntermediateField ℚ ℝ} [NumberField F₀] {places : Finset (FinitePlace F₀)}
    {W : Atlas.Chart (LiftSpace H)} {P' : B.Physical D} {T' : Cut P' G}

theorem root_sparse (h : MinimalBlock G v f H) (hS : Setting S k r)
    (P : B.Physical D) (places : Finset (FinitePlace F₀)) (hM : 1 ≤ M) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (W : Atlas.Chart (LiftSpace H)) (X : Finset Index),
      (∀ j, (X.image (tooth B j)).card ≤ n) →
      (∀ z ∈ X, markedTag D v f z ∧ PreparedSite P v H places W M z) →
      (X.card:ℝ) < ε*(n:ℝ)^2 := by
  obtain ⟨P',T',ν',g⟩ := regular_of_list h.data (h.data.reproduces h.maximal)
  filter_upwards [sparse_ready places (LiftSpace H) hM k he] with n hn
  intro W X hx hz
  have hh : ∀ᶠ m in atTop, ∀ x ∈ X, B.lookup x ∈ T'.marks (rootView ν' m) :=
    (eventually_all_finset _).mpr fun x h₁ => g.fixed_marks (markedTag_active (hz x h₁).1).2
  obtain ⟨m,hm,hu,hmodel⟩ := ((hh.filter_mono U_le).and (g.rigid.and (hS.models g))).exists
  let w := rootView ν' m
  let Z : Finset ↥(T'.marks w) := univ.filter (fun p => p.val.val ∈ X)
  have he : X ⊆ Z.image fun p => p.val.val := by
    intro x h₁
    have hl := (markedTag_active (hz x h₁).1).1
    refine mem_image.mpr ⟨⟨B.lookup x,hm x h₁⟩,mem_filter.mpr ⟨mem_univ _,?_⟩,hl⟩
    change (B.lookup x).val ∈ X
    rwa [hl]
  have hcard := (card_le_card he).trans card_image_le
  obtain ⟨R,hR⟩ := hmodel.1
  apply lt_of_le_of_lt (Nat.cast_le.mpr hcard)
  apply hn W Z (T'.role w) (T'.m w) R (globalLift P v H ∘ Subtype.val) hR
  · intro j
    apply le_trans _ (hx j)
    apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
    intro l hl
    obtain ⟨p,hp,rfl⟩ := (@mem_image _ _ (Classical.typeDecidableEq _ ) _ _ _).mp hl
    refine mem_image.mpr ⟨p.val.val,(mem_filter.mp hp).2,?_⟩
    change B.atRole (B.lookup p.val.val) j = B.atRole p.val j
    rw [show B.lookup p.val.val = p.val from dif_pos p.val.property]
  · intro p hp
    exact on_mark h P hu.frame.transverse p (hz _ (mem_filter.mp hp).2).1
  intro p hp
  have ha := (hz _ (mem_filter.mp hp).2).2
  unfold PreparedSite tip tooth at ha
  rw [show B.lookup p.val.val = p.val from dif_pos p.val.property] at ha
  exact ha

def Eligible (ν : ℕ → ℕ) (G : Schedule D.tests) (P : B.Physical D)
    (v : B.Decoration d) (f : Row d) (H : Space d) (n : ℕ)
    (places : Finset (FinitePlace F₀)) (W : Atlas.Chart (LiftSpace H)) (M : ℝ) :=
  (box 0 (3*n)).filter fun z => green ν G v f n z ∧ PreparedSite P v H places W M z

theorem tooth_bound (s : Survey P G U (rootView ν)) :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ᶠ n in U, ∀ X : Finset Index,
      (∀ z ∈ X, z ∈ box 0 (3*n) ∧ green ν G v f n z) →
      ∀ j, (X.image (tooth B j)).card ≤ c*n := by
  obtain ⟨Z⟩ := P.good.routing
  obtain ⟨C,hC,hc⟩ := s.count Z 3
  obtain ⟨c,hc'⟩ := exists_nat_gt C
  have hp : 0 < c := Nat.cast_pos.mp (hC.trans hc')
  refine ⟨c,hp,?_⟩
  filter_upwards [hc] with n hn
  intro X hx j
  have hh : X.image (tooth B j) ⊆ (rootView ν n).active G B 3 := by
    intro l hl
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hl
    obtain ⟨hq,hg,hb⟩ := hx z hz
    exact tooth_active (w := rootView ν n) P hg hb hq j
  apply (card_le_card hh).trans
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_mul]
  exact hn.trans (mul_le_mul_of_nonneg_right hc'.le (Nat.cast_nonneg _))

theorem eligible_sparse (h : MinimalBlock G v f H) (hS : Setting S k r)
    (s : Survey P G U (rootView ν)) (places : Finset (FinitePlace F₀))
    (hM : 1 ≤ M) (he : 0 < ε) :
    ∀ᶠ n in U, ∀ W : Atlas.Chart (LiftSpace H),
      ((Eligible ν G P v f H n places W M).card:ℝ) < ε*(n:ℝ)^2 := by
  obtain ⟨c,hc,hh⟩ := tooth_bound (v := v) (f := f) s
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have hlim : Tendsto (fun n : ℕ => c*n) U atTop :=
    tendsto_atTop_mono' U (.of_forall fun n => Nat.le_mul_of_pos_left n hc) U_le
  filter_upwards [hh,hlim.eventually (root_sparse h hS P places hM
    (div_pos he (by positivity : 0 < (c:ℝ)^2)))] with n hn he'
  intro W
  let X := Eligible ν G P v f H n places W M
  have hh' (z) (hz : z ∈ X) := mem_filter.mp hz
  have hu := he' W X (hn X fun z hz => ⟨(hh' z hz).1,(hh' z hz).2.1⟩)
    (fun z hz => ⟨(hh' z hz).2.1.1,(hh' z hz).2.2⟩)
  apply hu.trans_le
  change _ * (↑(c*n:ℕ):ℝ)^2 ≤ _
  rw [Nat.cast_mul,mul_pow,← mul_assoc,div_mul_cancel₀ _ (by positivity)]

end Sweep

end FourLines.FiniteRank
end
end SourceRootSparse

section SourceWindow

open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank

open Arrays Rooted Sweep

variable {L a δ : ℝ} {S : Patches L a δ} {B B' : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {P : B.Physical D} {d : ℕ}
    {v : B.Decoration d} {w : B'.Decoration d} {T : Cut P G} {ν : ℕ → ℕ}
    {k J : ℕ} {r : ℝ}

open MeasureTheory

variable {ι : Type*} {F : Filter ι} {Y : ι → View} {K : ℕ} {u : View} {ε t b : ℝ}

variable {f : Row d} {H : Space d} {η : ℕ → ℕ} {N : ℕ}

namespace Sweep

variable {M C : ℝ} {i j : Fin 4} {c : B.Carrier → Bool}

variable {m n R : ℕ} {p q z : Index} {X Y' : Finset Index} {a₁ : Bool}

open Atlas NumberField

variable {F₀ : IntermediateField ℚ ℝ} [NumberField F₀] {places : Finset (FinitePlace F₀)}
    {W : Atlas.Chart (LiftSpace H)} {P' : B.Physical D} {T' : Cut P' G}

def localList (η : ℕ → ℕ) (G : Schedule D.tests) (v : B.Decoration d)
    (f : Row d) (x : Τ) :=
  tagged v f ((moving η x).active G B 2)

def defects (η : ℕ → ℕ) (G : Schedule D.tests) (B : Rooted S) (x : Τ) :=
  (box x.2.2 (2*x.1)).filter (B.bad G (η x.1))

def Format (η : ℕ → ℕ) (G : Schedule D.tests) (P : B.Physical D) (v : B.Decoration d)
    (f : Row d) (H : Space d) (j : ℕ) (ε t : ℝ) (x : Τ) :=
  0 < x.1 ∧ ((defects η G B x).card:ℝ) ≤ ε*(x.1:ℝ)^2 ∧
  HyperSmall (localList η G v f x) (globalLift P v H) (t*x.1) ∧
  (SpansOn (localList η G v f x) (globalLift P v H) →
    HasTable (algebraicTable j) (globalLift P v H) (localList η G v f x))

theorem formats (h : MinimalBlock G v f H) (hS : Setting S k r)
    (s : Survey P G (typical J) (moving η)) (he : 0 < ε) (ht : 0 < t) (b : ℕ → ℕ) :
    ∃ j : ℕ → ℕ, (∀ m, b m ≤ j m) ∧
      ∀ᶠ x in typical J, Format η G P v f H (j x.1) ε t x := by
  obtain ⟨j,hj,hj'⟩ := h.moving_format hS s 2
  refine ⟨fun m => max (b m) (j m),fun _ => le_max_left _ _,?_⟩
  filter_upwards [hj,hj' t ht,(s.small 2).eventually (gt_mem_nhds he),s.pos] with x hx hy hh hp
  have hn : 0 < x.1 := hp
  refine ⟨hn,?_,hy,fun hu => (hx hu).mono (tables_mono (le_max_right _ _)) (Subset.refl _)⟩
  change (∑ z ∈ box x.2.2 (2*x.1), gate (B.bad G (η x.1) z))/(x.1:ℝ)^2 < ε at hh
  rw [gate_sum,div_lt_iff₀ (by positivity : 0 < (x.1:ℝ)^2)] at hh
  exact hh.le

theorem on_list (h : MinimalBlock G v f H) (P : B.Physical D) {x : Τ}
    (hz : z ∈ box x.2.2 (2*x.1)) (hg : markedTag D v f z)
    (hd : z ∉ defects η G B x) (i : Fin 4) :
    tooth B i z ∈ localList η G v f x :=
  mem_filter.mpr ⟨tooth_active (w := moving η x) P hg
    (fun hb => hd (mem_filter.mpr ⟨hz,hb⟩)) hz i,tooth_tag h.block hg i⟩

theorem list_ne (h : MinimalBlock G v f H) (P : B.Physical D) (η : ℕ → ℕ) (x : Τ) :
    ∀ l ∈ localList η G v f x, globalLift P v H l ≠ 0 := by
  intro l hl
  obtain ⟨ha,hf⟩ := mem_filter.mp hl
  exact h.block.nonzero P (mem_active.mp ha).1 hf

theorem count_out {Z : Finset B.Carrier} (Z' : B.Routing) (hm : 0 < m)
    (hx : ∀ z ∈ X, z ∈ box q (2*m) ∧ markedTag D v f z) :
    ((X.filter fun z => ∃ j, tooth B j z ∈ Z).card:ℝ) ≤
      4*(width L*m*Z.card) := by
  let T (j : Fin 4) := X.filter fun z => tooth B j z ∈ Z
  have hh (j) : ((T j).card:ℝ) ≤ width L*m*Z.card :=
    tooth_count Z' hm (fun z hz => hx z (mem_filter.mp hz).1) j
      (fun z hz => (mem_filter.mp hz).2)
  have he : X.filter (fun z => ∃ j, tooth B j z ∈ Z) ⊆ univ.biUnion T := by
    intro z hz
    obtain ⟨hz,j,hj⟩ := mem_filter.mp hz
    exact mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨hz,hj⟩⟩
  apply (Nat.cast_le.mpr ((card_le_card he).trans card_biUnion_le)).trans
  rw [Nat.cast_sum]
  exact (sum_le_sum (fun j _ => hh j)).trans_eq (by simp)

end Sweep

end FourLines.FiniteRank
end
end SourceWindow

section SourceBallot

open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank

open Arrays Rooted Sweep

variable {L a δ : ℝ} {S : Patches L a δ} {B B' : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {P : B.Physical D} {d : ℕ}
    {v : B.Decoration d} {w : B'.Decoration d} {T : Cut P G} {ν : ℕ → ℕ}
    {k J : ℕ} {r : ℝ}

open MeasureTheory

variable {ι : Type*} {F : Filter ι} {Y : ι → View} {K : ℕ} {u : View} {ε t b : ℝ}

variable {f : Row d} {H : Space d} {η : ℕ → ℕ} {N : ℕ}

namespace Sweep

variable {M C : ℝ} {i j : Fin 4} {c : B.Carrier → Bool}

variable {m n R : ℕ} {p q z : Index} {X Y' : Finset Index} {a₁ : Bool}

open Atlas NumberField

variable {F₀ : IntermediateField ℚ ℝ} [NumberField F₀] {places : Finset (FinitePlace F₀)}
    {W : Atlas.Chart (LiftSpace H)} {P' : B.Physical D} {T' : Cut P' G}

variable {u₀ : ℕ} {j₀ j₁ : ℕ → ℕ} {x : Τ}

def Seed (ν η : ℕ → ℕ) (G : Schedule D.tests) (P : B.Physical D) (v : B.Decoration d)
    (f : Row d) (H : Space d) (u₀ : ℕ) (j₀ j₁ : ℕ → ℕ) (b t : ℝ) (x : Τ) :=
  Center ν G P v f H u₀ (quota (LiftSpace H)) b j₀ x ∧
  Format η G P v f H (j₁ x.1) (b/4) t x

theorem Seed.large (h : Seed ν η G P v f H u₀ j₀ j₁ b t x) (hb : 0 < b) :
    b/2*(x.1:ℝ)^2 ≤
      ((pool (green ν G v f x.2.1) x.2.2 x.1 \ defects η G B x).card:ℝ) := by
  have hh := Nat.cast_le (α := ℝ) |>.mpr
    (card_le_card_sdiff_add_card (s := pool (green ν G v f x.2.1) x.2.2 x.1)
      (t := defects η G B x))
  rw [Nat.cast_add] at hh
  have hn := mul_nonneg hb.le (sq_nonneg (x.1:ℝ))
  linarith only [hh,h.1.2.2.1,h.2.2.1,hn]

theorem Seed.voters (h : Seed ν η G P v f H u₀ j₀ j₁ b t x)
    (hh : MinimalBlock G v f H) (hb : 0 < b) (ht : width L * budget (LiftSpace H)*t ≤ b/4)
    (hc : Dominates B c (pool (green ν G v f x.2.1) x.2.2 x.1) a₁ (b/16*(x.1:ℝ)^2)) :
    budget (LiftSpace H)*(t*x.1) <
      (((localList η G v f x).filter (fun l => c l = a₁)).card:ℝ) := by
  let V := pool (green ν G v f x.2.1) x.2.2 x.1
  let X := votes B c V 0 a₁
  let I := (localList η G v f x).filter (fun l => c l = a₁)
  let Y := X \ defects η G B x
  have hX : b/2*(x.1:ℝ)^2 ≤ (Y.card:ℝ) := by
    have hu := Nat.cast_le (α := ℝ) |>.mpr
      (card_le_card_sdiff_add_card (s := X) (t := defects η G B x))
    rw [Nat.cast_add] at hu
    have hn := mul_nonneg hb.le (sq_nonneg (x.1:ℝ))
    dsimp only [Y,X,V] at hu ⊢
    linarith only [h.1.2.2.1,h.2.2.1,hu,hc 0,vote_total B c V 0 a₁,hn]
  have hy (z) (hz : z ∈ Y) : (z ∈ box x.2.2 (2*x.1) ∧ markedTag D v f z) ∧ tooth B 0 z ∈ I := by
    obtain ⟨hl,hd⟩ := mem_sdiff.mp hz
    obtain ⟨hl,he⟩ := mem_filter.mp hl
    obtain ⟨hq,hg,_⟩ := mem_pool.mp hl
    exact ⟨⟨hq,hg⟩,mem_filter.mpr ⟨on_list hh P hq hg hd 0,he⟩⟩
  obtain ⟨Z⟩ := P.good.routing
  have h₁ := tooth_count Z h.1.1 (fun z hz => (hy z hz).1) 0 (fun z hz => (hy z hz).2)
  have hw := width_pos L
  have hx := h.1.1
  change _ < (I.card:ℝ)
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ width L*x.1)
  have hn : 0 < b*(x.1:ℝ)^2 := by positivity
  linarith only [h₁,hX,mul_le_mul_of_nonneg_right ht (sq_nonneg (x.1:ℝ)),hn]

theorem Seed.table (h : Seed ν η G P v f H u₀ j₀ j₁ b t x)
    (hh : MinimalBlock G v f H) (hb : 0 < b) (ht : width L * budget (LiftSpace H)*t ≤ b/4)
    (ht' : 0 < t) :
    HasTable (algebraicTable (j₁ x.1)) (globalLift P v H) (localList η G v f x) := by
  have hc : Dominates B (fun _ => true) (pool (green ν G v f x.2.1) x.2.2 x.1)
      true (b/16*(x.1:ℝ)^2) := by
    intro i
    simp [votes]
    positivity
  have hv := h.voters hh hb ht hc
  apply h.2.2.2.2
  apply h.2.2.2.1.spans
  exact (le_mul_of_one_le_left (by positivity) (one_budget _)).trans
    (hv.le.trans (Nat.cast_le.mpr (card_filter_le _ _)))

theorem joined_seeds (h : MinimalBlock G v f H) (hb : 0 < b)
    (ht : width L * budget (LiftSpace H)*t ≤ b/4) (hj : j₀ m ≤ j₁ m)
    (hp : p ∈ box 0 (n/u₀)) (hq : q ∈ box 0 (n/u₀))
    (h₁ : Seed ν η G P v f H u₀ j₀ j₁ b t (m,n,p))
    (h₂ : Seed ν η G P v f H u₀ j₀ j₁ b t (m,n,q)) :
    Joined (algebraicTable (j₁ m)) (globalLift P v H) (t*m)
      (localList η G v f (m,n,p)) (localList η G v f (m,n,q)) := by
  intro c hc
  have hcol : c ∈ colors (quota (LiftSpace H)) P v H (j₀ m) := hc.mono (tables_mono hj)
  obtain ⟨z,hz⟩ := common_vote (ν := ν) (G := G) (f := f) (j₀ := j₀)
    (T₀ := m) (n := n) (U₀ := u₀) hb hcol
  exact ⟨z,h₁.voters h hb ht (hz p hp h₁.1),h₂.voters h hb ht (hz q hq h₂.1)⟩

end Sweep

end FourLines.FiniteRank
end
end SourceBallot

section SourceBoxAverage

open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank

open Arrays Rooted Sweep

variable {L a δ : ℝ} {S : Patches L a δ} {B B' : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {P : B.Physical D} {d : ℕ}
    {v : B.Decoration d} {w : B'.Decoration d} {T : Cut P G} {ν : ℕ → ℕ}
    {k J : ℕ} {r : ℝ}

open MeasureTheory

variable {ι : Type*} {F : Filter ι} {Y : ι → View} {K : ℕ} {u : View} {ε t b : ℝ}

variable {f : Row d} {H : Space d} {η : ℕ → ℕ} {N : ℕ}

namespace Sweep

variable {M C : ℝ} {i j : Fin 4} {c : B.Carrier → Bool}

variable {m n R : ℕ} {p q z : Index} {X Y' : Finset Index} {a₁ : Bool}

def insideBox (X : Finset Index) (q : Index) (m : ℕ) :=
  X.filter fun z => z ∈ box q (2*m)

theorem inside_swap (X Y : Finset Index) (m : ℕ) :
    ∑ q ∈ X, ((insideBox Y q m).card:ℝ) = ∑ z ∈ Y, ((insideBox X z m).card:ℝ) := by
  have he (S : Finset Index) (q : Index) : ((insideBox S q m).card:ℝ) =
      ∑ z ∈ S, gate (z ∈ box q (2*m)) := by
    rw [gate_sum]
    have he : insideBox S q m = @Finset.filter Index (fun z => z ∈ box q (2*m))
        (fun _ => Classical.propDecidable _) S := by ext; simp [insideBox]
    rw [he]
  simp only [he]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  exact sum_congr rfl fun q _ => congrArg gate (propext mem_box_comm)

theorem inside_le (X : Finset Index) (q : Index) (hm : 0 < m) :
    ((insideBox X q m).card:ℝ) ≤ cap 2*(m:ℝ)^2 :=
  le_trans (Nat.cast_le.mpr (card_le_card (fun _ hz => (mem_filter.mp hz).2)))
    (box_card_le 2 hm q)

theorem inside_ge {z : Index} (hz : z ∈ box 0 (3*n)) (hj : 4 ≤ J) (hm : 2*m ≤ n) :
    (m:ℝ)^2 ≤ ((insideBox (box 0 (J*n)) z m).card:ℝ) := by
  have hh : box z (2*m) ⊆ insideBox (box 0 (J*n)) z m := by
    intro q hq
    refine mem_filter.mpr ⟨?_,hq⟩
    exact box_mono ((show 2*m + 3*n ≤ 4*n by omega).trans
      (Nat.mul_le_mul_right _ hj)) (mem_box_add hq hz)
  apply le_trans _ (Nat.cast_le.mpr (card_le_card hh))
  rw [card_box]
  push_cast
  gcongr
  linarith

theorem many_covered (hb : 0 < b) (hm : 0 < m)
    (hx : C * (n:ℝ)^2 ≤ X.card)
    (hy : ∀ q ∈ X, b*(m:ℝ)^2 ≤ (insideBox Y' q m).card) :
    (C*b/cap 2)*(n:ℝ)^2 ≤ Y'.card := by
  have hh := sum_le_sum hy
  rw [sum_const,nsmul_eq_mul,inside_swap] at hh
  have hc := (mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ b*(m:ℝ)^2)).trans
    (hh.trans (sum_le_sum (fun z _ => inside_le X z hm)))
  rw [sum_const,nsmul_eq_mul] at hc
  rw [div_mul_eq_mul_div,div_le_iff₀ (cap_pos _)]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (m:ℝ)^2)
  linarith only [hc]

theorem few_uncovered (hj : 4 ≤ J) (hm : 0 < m) (hm' : 2*m ≤ n)
    (hx : X ⊆ box 0 (3*n)) (hb : 0 < b)
    {ok : Index → Prop}
    (ho : (((box 0 (J*n)).filter fun q => ¬ok q).card:ℝ) ≤ b*(n:ℝ)^2)
    (hy : ∀ q ∈ box 0 (J*n), ok q → ((insideBox X q m).card:ℝ) ≤ b*(m:ℝ)^2) :
    (X.card:ℝ) ≤ (cap J+cap 2)*b*(n:ℝ)^2 := by
  have hn : 0 < n := by omega
  have hh := sum_le_sum (s := X) fun z hz => inside_ge (hx hz) hj hm'
  rw [sum_const,nsmul_eq_mul,inside_swap] at hh
  have hs (q) (hq : q ∈ box 0 (J*n)) :
      ((insideBox X q m).card:ℝ) ≤ b*(m:ℝ)^2 + (if ¬ok q then cap 2*(m:ℝ)^2 else 0) := by
    by_cases h : ok q
    · simpa only [h,not_true_eq_false,if_false,add_zero] using hy q hq h
    rw [if_pos h]
    exact (inside_le X q hm).trans (le_add_of_nonneg_left (by positivity))
  have hu := hh.trans (sum_le_sum hs)
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at hu
  have h₁ := mul_le_mul_of_nonneg_right (box_card_le J hn 0) (by positivity : 0 ≤ b*(m:ℝ)^2)
  have h₂ := mul_le_mul_of_nonneg_right ho (mul_nonneg (cap_pos 2).le (sq_nonneg (m:ℝ)))
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (m:ℝ)^2)
  linarith only [hu,h₁,h₂]

end Sweep

end FourLines.FiniteRank
end
end SourceBoxAverage

section SourceCentral

open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank

open Arrays Rooted Sweep

variable {L a δ : ℝ} {S : Patches L a δ} {B B' : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {P : B.Physical D} {d : ℕ}
    {v : B.Decoration d} {w : B'.Decoration d} {T : Cut P G} {ν : ℕ → ℕ}
    {k J : ℕ} {r : ℝ}

open MeasureTheory

variable {ι : Type*} {F : Filter ι} {Y : ι → View} {K : ℕ} {u : View} {ε t b : ℝ}

variable {f : Row d} {H : Space d} {η : ℕ → ℕ} {N : ℕ}

namespace Sweep

variable {M C : ℝ} {i j : Fin 4} {c : B.Carrier → Bool}

variable {m n R : ℕ} {p q z : Index} {X Y' : Finset Index} {a₁ : Bool}

variable {u₀ : ℕ} {ok : Τ → Prop}

theorem inner_count (hu : 1 ≤ u₀) (n : ℕ) :
    (1/(u₀:ℝ)^2)*(n:ℝ)^2 ≤ ((box 0 (n/u₀)).card:ℝ) := by
  have hh : n < u₀*(n/u₀+1) := by
    rw [mul_add,mul_one]
    have := Nat.mod_add_div n u₀
    have := Nat.mod_lt n hu
    omega
  have hn : n ≤ u₀*(2*(n/u₀)+1) := hh.le.trans (Nat.mul_le_mul_left _ (by omega))
  have hp : (0:ℝ) < u₀ := by exact_mod_cast hu
  rw [card_box,div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity : 0 < (u₀:ℝ)^2),
    mul_comm,Nat.cast_pow,← mul_pow]
  exact_mod_cast Nat.pow_le_pow_left hn 2

def inner (u₀ : ℕ) := (1/(u₀:ℝ)^2)/2

theorem inner_pos (hu : 1 ≤ u₀) : 0 < inner u₀ := by unfold inner; positivity

theorem inner_many (hu : 1 ≤ u₀) (hj : 1 ≤ J) (ho : ∀ᶠ x in typical J, ok x) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ n : ℕ in U, inner u₀ * (n:ℝ)^2 ≤
      (((box 0 (n/u₀)).filter (fun q => ok (m,n,q))).card:ℝ) := by
  filter_upwards [eventually_typical.mp ho (inner u₀) (inner_pos hu)] with m hm
  filter_upwards [hm] with n hn
  have he : box 0 (n/u₀) ⊆ box 0 (J*n) :=
    box_mono ((Nat.div_le_self _ _).trans (Nat.le_mul_of_pos_left _ hj))
  have hs : (((box 0 (n/u₀)).filter fun q => ¬ok (m,n,q)).card:ℝ) < inner u₀*(n:ℝ)^2 :=
    lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ he))) hn
  have hh := congrArg (Nat.cast : ℕ → ℝ)
    (card_filter_add_card_filter_not (s := box 0 (n/u₀)) (fun q => ok (m,n,q)))
  rw [Nat.cast_add] at hh
  unfold inner at hs ⊢
  linarith only [hs,hh,inner_count hu n]

theorem inner_site (hq : q ∈ box 0 (n/u₀)) (hm : m ≤ n) (hz : z ∈ box q (2*m)) :
    z ∈ box 0 (3*n) := by
  have := Nat.div_le_self n u₀
  exact box_mono (by omega) (mem_box_add hz hq)

end Sweep

end FourLines.FiniteRank
end
end SourceCentral

section SourceSecondary

open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank

open Arrays Rooted Sweep

variable {L a δ : ℝ} {S : Patches L a δ} {B B' : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {P : B.Physical D} {d : ℕ}
    {v : B.Decoration d} {w : B'.Decoration d} {T : Cut P G} {ν : ℕ → ℕ}
    {k J : ℕ} {r : ℝ}

open MeasureTheory

variable {ι : Type*} {F : Filter ι} {Y : ι → View} {K : ℕ} {u : View} {ε t b : ℝ}

variable {f : Row d} {H : Space d} {η : ℕ → ℕ} {N : ℕ}

namespace Sweep

variable {M C : ℝ} {i j : Fin 4} {c : B.Carrier → Bool}

variable {m n R : ℕ} {p q z : Index} {X Y' : Finset Index} {a₁ : Bool}

open Atlas NumberField

variable {F₀ : IntermediateField ℚ ℝ} [NumberField F₀] {places : Finset (FinitePlace F₀)}
    {W : Atlas.Chart (LiftSpace H)} {P' : B.Physical D} {T' : Cut P' G}

variable {u₀ : ℕ} {j₀ j₁ : ℕ → ℕ} {x : Τ}

def Raw (ν : ℕ → ℕ) (G : Schedule D.tests) (P : B.Physical D)
    (v : B.Decoration d) (f : Row d) (H : Space d) (n : ℕ)
    (places : Finset (FinitePlace F₀)) (W : Atlas.Chart (LiftSpace H)) :=
  (box 0 (3*n)).filter fun z => green ν G v f n z ∧ RawSite P v H places W z

theorem missed_in_window (h : MinimalBlock G v f H)
    (ht : 0 < t) (ht' : 4*width L*(budget (LiftSpace H)+(extras places).card)*t ≤ b/2)
    (hw : Format η G P v f H N (b/2) t x)
    (hv : ∀ v ∈ extras places, Atlas.Clean (LiftSpace H) (refined (LiftSpace H)
      (algebraicTable N)) v M)
    (hx : ∀ z ∈ X, z ∈ box x.2.2 (2*x.1) ∧ markedTag D v f z ∧
      RawSite P v H places W z ∧ ¬ PreparedSite P v H places W (M^3) z) :
    (X.card:ℝ) ≤ b*(x.1:ℝ)^2 := by
  have hm := hw.1
  obtain ⟨Z,hz,he⟩ := secondary_cover hv (mul_pos ht (by positivity : 0 < (x.1:ℝ)))
    hw.2.2.2 hw.2.2.1 (list_ne h P η x) W
  let Y := X.filter fun z => ∃ j, tooth B j z ∈ Z
  have hs : X ⊆ defects η G B x ∪ Y := by
    intro z h₁
    obtain ⟨hq,hg,hr,hp⟩ := hx z h₁
    by_cases hd : z ∈ defects η G B x
    · exact mem_union_left _ hd
    apply mem_union_right
    refine mem_filter.mpr ⟨h₁,?_⟩
    by_contra! h₂
    unfold RawSite tip at hr
    unfold PreparedSite tip at hp
    apply hp
    refine he (tooth B 0 z) ?_ (tooth B 1 z) ?_ (tooth B 2 z) ?_ hr
    all_goals
      exact (@mem_sdiff _ (Classical.typeDecidableEq _) _ _ _).mpr ⟨on_list h P hq hg hd _,h₂ _⟩
  obtain ⟨Z'⟩ := P.good.routing
  have hY : (Y.card:ℝ) ≤ 4*(width L*x.1*Z.card) :=
    count_out Z' hm fun z hu => ⟨(hx z hu).1,(hx z hu).2.1⟩
  have hh := Nat.cast_le (α := ℝ) |>.mpr ((card_le_card hs).trans (card_union_le _ _))
  rw [Nat.cast_add] at hh
  have := width_pos L
  have hZ := mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ width L*x.1)
  linarith only [hh,hw.2.1,hY,hZ,mul_le_mul_of_nonneg_right ht' (sq_nonneg (x.1:ℝ))]

theorem raw_sparse (h : MinimalBlock G v f H) (hS : Setting S k r)
    (s : Survey P G U (rootView ν)) (u : Survey P G (typical J) (moving η))
    (hj : 4 ≤ J) (places : Finset (FinitePlace F₀)) (he : 0 < ε) :
    ∀ᶠ n in U, ∀ W : Atlas.Chart (LiftSpace H),
      ((Raw ν G P v f H n places W).card:ℝ) < ε*(n:ℝ)^2 := by
  obtain ⟨b,hb,hb'⟩ := eps_bound (half_pos he) (cap J+cap 2)
  obtain ⟨t,ht,ht'⟩ := eps_bound (half_pos hb)
    (4*width L*(budget (LiftSpace H)+(extras places).card))
  obtain ⟨j,_,hh⟩ := formats h hS u (half_pos hb) ht (fun _ => 0)
  obtain ⟨m,hm,hu⟩ := ((eventually_gt_atTop 0).and (eventually_typical.mp hh b hb)).exists
  obtain ⟨M,hM,hv⟩ := ((eventually_ge_atTop (1:ℝ)).and
    (eventual_clean places (algebraicTable (j m)) (LiftSpace H))).exists
  filter_upwards [hu,eligible_sparse h hS s places (one_le_pow₀ (n := 3) hM) (half_pos he),
    (eventually_ge_atTop (2*m)).filter_mono U_le] with n hn hs hmn
  intro W
  let Z := Raw ν G P v f H n places W
  let V := Eligible ν G P v f H n places W (M^3)
  let X := Z \ V
  have hx : X ⊆ box 0 (3*n) := (sdiff_subset.trans (filter_subset _ _))
  have hl : (X.card:ℝ) ≤ (cap J+cap 2)*b*(n:ℝ)^2 := by
    apply few_uncovered hj hm hmn hx hb (ok := fun q =>
      Format η G P v f H (j m) (b/2) t (m,n,q)) hn.le
    intro q _ hw
    apply missed_in_window (W := W) h ht ht' hw hv
    intro z hz
    obtain ⟨hz,hq⟩ := mem_filter.mp hz
    obtain ⟨hr,he⟩ := mem_sdiff.mp hz
    obtain ⟨hr,hg,hr'⟩ := mem_filter.mp hr
    exact ⟨hq,hg.1,hr',fun ha => he (mem_filter.mpr ⟨hr,hg,ha⟩)⟩
  have hh : (Z.card:ℝ) ≤ (X.card:ℝ) + V.card := by
    rw [← Nat.cast_add]
    exact Nat.cast_le.mpr card_le_card_sdiff_add_card
  have hh' : (V.card:ℝ) < ε/2*(n:ℝ)^2 := hs W
  change (Z.card:ℝ) < _
  linarith only [hl,hh,hh',mul_le_mul_of_nonneg_right hb' (sq_nonneg (n:ℝ))]

end Sweep

end FourLines.FiniteRank
end
end SourceSecondary

section SourcePrimary

open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank

open Arrays Rooted Sweep

variable {L a δ : ℝ} {S : Patches L a δ} {B B' : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {P : B.Physical D} {d : ℕ}
    {v : B.Decoration d} {w : B'.Decoration d} {T : Cut P G} {ν : ℕ → ℕ}
    {k J : ℕ} {r : ℝ}

open MeasureTheory

variable {ι : Type*} {F : Filter ι} {Y : ι → View} {K : ℕ} {u : View} {ε t b : ℝ}

variable {f : Row d} {H : Space d} {η : ℕ → ℕ} {N : ℕ}

namespace Sweep

variable {M C : ℝ} {i j : Fin 4} {c : B.Carrier → Bool}

variable {m n R : ℕ} {p q z : Index} {X Y' : Finset Index} {a₁ : Bool}

open Atlas NumberField

variable {F₀ : IntermediateField ℚ ℝ} [NumberField F₀] {places : Finset (FinitePlace F₀)}
    {W : Atlas.Chart (LiftSpace H)} {P' : B.Physical D} {T' : Cut P' G}

variable {u₀ : ℕ} {j₀ j₁ : ℕ → ℕ} {x : Τ}

theorem primary_mass (h : MinimalBlock G v f H) (h₀ : 1 ≤ u₀)
    (hb : 0 < b) (ht : width L * budget (LiftSpace H)*t ≤ b/4) (ht' : 0 < t)
    (hj : j₀ m ≤ j₁ m) (hm : 0 < m) (hn : 0 < n)
    (hX : inner u₀*(n:ℝ)^2 ≤ X.card)
    (hx : ∀ q ∈ X, q ∈ box 0 (n/u₀) ∧ Seed ν η G P v f H u₀ j₀ j₁ b t (m,n,q))
    (hK : ∀ a ∈ algebraicTable (j₁ m), a ∈ F₀)
    (hv : ∀ v : FinitePlace F₀, v ∉ places → Atlas.Clean (LiftSpace H)
      (algebraicTable (j₁ m)) v.val 1) :
    ∃ W : Atlas.Chart (LiftSpace H),
      (inner u₀*(b/2)/cap 2)*(n:ℝ)^2 ≤ (Raw ν G P v f H n places W).card := by
  have hp := inner_pos h₀
  obtain ⟨p,hp⟩ := card_pos.mp (Nat.cast_pos.mp
    (lt_of_lt_of_le (by positivity : 0 < inner u₀*(n:ℝ)^2) hX))
  obtain ⟨hp,hp'⟩ := hx p hp
  obtain ⟨W,a,ha⟩ := choose_list (hp'.table h hb ht ht')
  refine ⟨W,many_covered (half_pos hb) hm hX ?_⟩
  intro q hq
  obtain ⟨hq,hq'⟩ := hx q hq
  obtain ⟨W',a',ha'⟩ := choose_list (hq'.table h hb ht ht')
  have hj' := joined_seeds h hb ht hj hp hq hp' hq'
  have hu := primary_agreement hj' hK (mul_pos ht' (by positivity)) ha ha'
    hp'.2.2.2.1 hq'.2.2.2.1 (list_ne h P η _) (list_ne h P η _) (S := places) hv
  have hm' : m ≤ n := hq'.1.2.1.trans (Nat.div_le_self _ _)
  apply (hq'.large hb).trans
  apply Nat.cast_le.mpr
  apply card_le_card
  intro z hz
  obtain ⟨hz,hd⟩ := mem_sdiff.mp hz
  obtain ⟨hz,hg⟩ := mem_pool.mp hz
  have hl (j) := on_list (x := (m,n,q)) h P hz hg.1 hd j
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨inner_site hq hm' hz,hg,
    hu _ (hl 0) _ (hl 1) _ (hl 2)⟩,hz⟩

theorem cannot_agree (h : MinimalBlock G v f H) (hS : Setting S k r)
    (s : Survey P G U (rootView ν)) (u : Survey P G (typical J) (moving η))
    (hj : 4 ≤ J) (h₀ : 1 ≤ u₀) (hb : 0 < b)
    (hc : ∀ᶠ x in typical J, Center ν G P v f H u₀ (quota (LiftSpace H)) b j₀ x) :
    False := by
  obtain ⟨t,ht,ht'⟩ := eps_bound (by positivity : 0 < b/4)
    (width L * budget (LiftSpace H))
  obtain ⟨j₁,hj₁,hf⟩ := formats h hS u (by positivity : 0 < b/4) ht j₀
  have hs : ∀ᶠ x in typical J, Seed ν η G P v f H u₀ j₀ j₁ b t x := hc.and hf
  obtain ⟨m,hm,hu⟩ := ((eventually_gt_atTop 0).and
    (inner_many h₀ (by omega : 1 ≤ J) hs)).exists
  obtain ⟨K,hK,hU⟩ := table_field (j₁ m)
  let : NumberField K := hK
  obtain ⟨places,hv⟩ := good_places K (algebraicTable (j₁ m)) (LiftSpace H)
  have := inner_pos h₀
  have := cap_pos 2
  have hr := raw_sparse h hS s u hj places (by positivity : 0 < inner u₀*(b/2)/cap 2)
  obtain ⟨n,hn,hX,hy⟩ := (((eventually_gt_atTop 0).filter_mono U_le).and (hu.and hr)).exists
  obtain ⟨W,hW⟩ := primary_mass h h₀ hb ht' ht (hj₁ m) hm hn hX
    (fun q hq => mem_filter.mp hq) hU (places := places) hv
  exact (hy W).not_ge hW

end Sweep

end FourLines.FiniteRank
end
end SourcePrimary

section SourceConclusion

open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank

open Arrays Rooted Sweep

theorem impossible : Impossible := by
  intro L a δ S k r hS _ D G _ _ _ _ _ _
  obtain ⟨d,B,v,f,H,h⟩ := minimal_block G
  obtain ⟨P,hg,hp⟩ := allScales_of_rich h.data.root.rich
  obtain ⟨ν,hν⟩ := global_views h.data.root.rich hg
  have s : Survey P G U (rootView ν) := hν.mono U_le
  let J := max (aperture P.A 4) 4
  have hj : 4 ≤ J := le_max_right _ _
  obtain ⟨η,hη⟩ := moving_views h.data.root.rich hg hp.localAccuracy J
  have u : Survey P G (typical J) (moving η) := hη
  have he : 1 ≤ Atlas.quota (LiftSpace H) := le_trans (by norm_num) (Atlas.quota_ge _)
  obtain ⟨b,hb,u₀,h₀,j₀,hc⟩ := centers_typical h hS hp s u he (le_max_left _ _) (by omega)
  exact cannot_agree h hS s u hj h₀ hb hc

theorem sparse : Plane.Sparse := (impossible_implies impossible).sparse

end FourLines.FiniteRank
end
end SourceConclusion

theorem OMA.solution : (∀ k : ℕ, 4 ≤ k → (fun n : ℕ => (Erdos588.numLinesWithPointsMax k n : ℝ)) =o[Filter.atTop] (fun n : ℕ => (n : ℝ)^2)) :=
  FourLines.FiniteRank.sparse.problem588
