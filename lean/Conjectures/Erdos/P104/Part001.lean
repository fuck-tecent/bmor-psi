import Mathlib
import Conjectures.Erdos.P104.Part000

/-
Part of the port of ThVerg/open-math-agents pull request 269990 (commit c19bd9660dc4312f930cf59a0560577b1fa053fa,
Apache License, Version 2.0), modified: comments removed and split into parts. See Conjectures.Erdos.P104.
-/


noncomputable section



section
namespace RC.Net
open Finset Metric
open scoped Classical

variable {V : Type*} [NormedAddCommGroup V]

def Separated {A : Type} (P : Finset A) (v : A → V) (r : A → ℝ) :=
  ∀ i ∈ P, ∀ j ∈ P, i ≠ j → r i ≤ dist (v i) (v j)

def Packing (V : Type*) [NormedAddCommGroup V] (D : ℝ) (K : ℕ) :=
  ∀ {A : Type} (P : Finset A) (v : A → V) (r : A → ℝ) (x : V) (t : ℝ),
    0 ≤ t → Separated P v r →
    (∀ i ∈ P, 0 < r i ∧ t ≤ r i ∧ dist (v i) x ≤ r i + D*t) → P.card ≤ K

theorem packing (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [ProperSpace V] {D : ℝ} (hd : 0 ≤ D) : ∃ K : ℕ, Packing V D K := by
  let δ := (1+D)⁻¹
  have he : 0 < δ := by unfold δ; positivity
  obtain ⟨B,_,hb,hB⟩ := finite_cover_balls_of_compact
    (isCompact_closedBall (0 : V) 1) (half_pos he)
  refine ⟨hb.toFinset.card, ?_⟩
  intro A P v r x t ht hsep h
  let R (i : A) := r i + D*t
  have hr (i) (hi : i ∈ P) : 0 < R i :=
    (add_pos_of_pos_of_nonneg) (h i hi).1 (mul_nonneg hd ht)
  let w (i : A) := (R i)⁻¹ • (v i-x)
  have hw (i) (hi : i ∈ P) : ‖w i‖ ≤ 1 := by
    unfold w
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hr i hi)),
        inv_mul_le_iff₀ (hr i hi), mul_one, ← dist_eq_norm]
    exact (h i hi).2.2
  have hx (i) (hi : i ∈ P) : R i • w i = v i-x :=
    smul_inv_smul₀ (hr i hi).ne' _
  have bound (i) (hi : i ∈ P) (j) (hj : j ∈ P) (hne : i ≠ j) (hle : R j ≤ R i) :
      δ ≤ dist (w i) (w j) := by
    have hh : v i-v j = (R i-R j) • w i + R j • (w i-w j) := by
      rw [sub_smul,smul_sub,hx i hi,hx j hj]; abel
    have hab := hsep i hi j hj hne
    rw [dist_eq_norm, hh] at hab
    have ha := hab.trans (norm_add_le _ _)
    rw [norm_smul (R j) (w i-w j),norm_smul (R i-R j) (w i),Real.norm_eq_abs (R j),Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr hle), abs_of_pos (hr j hj), ←dist_eq_norm] at ha
    have h₁ := mul_le_of_le_one_right (sub_nonneg.mpr hle) (hw i hi)
    have h₂ : r j ≤ R j * dist (w i) (w j) := by unfold R at ha h₁ ⊢; linarith
    have h₃ : R j ≤ (1+D)*r j := by
      unfold R; nlinarith only [mul_le_mul_of_nonneg_left (h j hj).2.1 hd]
    apply (inv_le_iff_one_le_mul₀ (by positivity : 0 < 1+D)).mpr
    apply le_of_mul_le_mul_left _ (hr j hj)
    nlinarith only [h₃, mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 1+D)]
  have covers (i) (hi : i ∈ P) : ∃ y ∈ hb.toFinset, dist (w i) y < δ/2 := by
    have hm : w i ∈ closedBall (0 : V) 1 := by simpa [mem_closedBall] using hw i hi
    simpa [Set.mem_iUnion] using hB hm
  choose! f hf hf' using covers
  refine card_le_card_of_injOn f hf ?_
  intro i hi j hj heq
  by_contra hn
  have hlt : dist (w i) (w j) < δ := by
    have h₁ := hf' i hi
    rw [heq] at h₁
    linarith [hf' j hj, dist_triangle_right (w i) (w j) (f j)]
  rcases le_total (R j) (R i) with hle | hle
  · exact hlt.not_ge (bound i hi j hj hn hle)
  · rw [dist_comm] at hlt
    exact hlt.not_ge (bound j hj i hi (Ne.symm hn) hle)

variable {A : Type}

theorem radius (P : Finset A) (v : A → V) (hv : Set.InjOn v ↑P)
    {M : ℕ} (hm : 2 ≤ M) (hp : M ≤ P.card) (i : A) (hi : i ∈ P) :
    ∃ r : ℝ, 0 < r ∧ M ≤ (P.filter fun a => dist (v a) (v i) ≤ r).card ∧
      (P.filter fun a => dist (v a) (v i) < r).card < M := by
  let d a := dist (v a) (v i)
  let S := P.filter fun a => M ≤ (P.filter fun b => d b ≤ d a).card
  obtain ⟨j,hj,hmax⟩ := P.exists_max_image d ⟨i,hi⟩
  have hj' : j ∈ S := mem_filter.mpr ⟨hj,hp.trans (card_le_card fun a ha =>
    mem_filter.mpr ⟨ha,hmax a ha⟩)⟩
  obtain ⟨k,hk,hmin⟩ := S.exists_min_image d ⟨j,hj'⟩
  have hb := (mem_filter.mp hk).2
  have hpos : 0 < d k := by
    by_contra! h
    have hs : P.filter (fun a => d a ≤ d k) ⊆ {i} := by
      intro a ha
      obtain ⟨ha,he⟩ := mem_filter.mp ha
      exact mem_singleton.mpr (hv ha hi (dist_le_zero.mp (he.trans h)))
    have hh := hb.trans (card_le_card hs)
    rw [card_singleton] at hh
    omega
  refine ⟨d k,hpos,hb,?_⟩
  by_contra! h
  let T := P.filter fun a => d a < d k
  obtain ⟨l,hl,hmax'⟩ := T.exists_max_image d (card_pos.mp (lt_of_lt_of_le (by omega : 0 < M) h))
  have hl' : l ∈ S := mem_filter.mpr ⟨(mem_filter.mp hl).1,h.trans (card_le_card
    fun a ha => mem_filter.mpr ⟨(mem_filter.mp ha).1,hmax' a ha⟩)⟩
  exact (mem_filter.mp hl).2.not_ge (hmin l hl')

theorem grab (P : Finset A) (v : A → V) (r : A → ℝ)
    (hr : ∀ i ∈ P, 0 < r i) :
    ∃ T ⊆ P, Separated T v r ∧ ∀ i ∈ P, ∃ j ∈ T, dist (v i) (v j) < r j := by
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    rcases P.eq_empty_or_nonempty with hP|hP
    · subst P; exact ⟨∅,by simp [Separated]⟩
    obtain ⟨i,hi,hmax⟩ := P.exists_max_image r hP
    let Q := P.filter fun j => r i ≤ dist (v j) (v i)
    have hq : Q ⊂ P := ⟨filter_subset _ _,fun h => (hr i hi).not_ge
      ((mem_filter.mp (h hi)).2.trans (dist_self _).le)⟩
    obtain ⟨T,ht,hs,hc⟩ := ih Q hq (fun j hj => hr j (hq.1 hj))
    refine ⟨insert i T,insert_subset hi (ht.trans hq.1),?_,?_⟩
    · intro a ha b hb hn
      rcases mem_insert.mp ha with rfl|ha' <;> rcases mem_insert.mp hb with rfl|hb'
      · exact (hn rfl).elim
      · rw [dist_comm]; exact (mem_filter.mp (ht hb')).2
      · exact (hmax _ (hq.1 (ht ha'))).trans (mem_filter.mp (ht ha')).2
      · exact hs a ha' b hb' hn
    · intro a ha
      rcases lt_or_ge (dist (v a) (v i)) (r i) with h|h
      · exact ⟨i,mem_insert_self _ _,h⟩
      obtain ⟨j,hj,hl⟩ := hc a (mem_filter.mpr ⟨ha,h⟩)
      exact ⟨j,mem_insert_of_mem hj,hl⟩

structure Cover (P : Finset A) (v : A → V) (M K : ℕ) where
  T : Finset A
  r : A → ℝ
  c : A → A
  count : M * T.card ≤ K * P.card
  sep : Separated T v r
  pos : ∀ i ∈ T, 0 < r i
  center : ∀ i ∈ P, c i ∈ T
  near : ∀ i ∈ P, dist (v i) (v (c i)) < r (c i)
  cap : ∀ j ∈ T, (P.filter fun i => c i = j).card ≤ M

theorem cover {D : ℝ} {M K : ℕ} (H : Packing V D K) (P : Finset A)
    (v : A → V) (hv : Set.InjOn v ↑P) (hm : 2 ≤ M) (hp : M ≤ P.card) :
    Nonempty (Cover P v M K) := by
  choose! r hr hm' hm'' using radius P v hv hm hp
  obtain ⟨T,ht,hs,hcover⟩ := grab P v r hr
  let _ : Nonempty A := ⟨(card_pos.mp (by omega : 0 < P.card)).choose⟩
  choose! c hc hc' using hcover
  have pos (i) (hi : i ∈ T) := hr i (ht hi)
  refine ⟨⟨T,r,c,?_,hs,pos,hc,hc',?_⟩⟩
  · have one (a : A) : (T.filter fun i => dist (v a) (v i) ≤ r i).card ≤ K := by
      apply H _ v r (v a) 0 le_rfl
      · exact fun i hi j hj => hs i (mem_filter.mp hi).1 j (mem_filter.mp hj).1
      · intro i hi
        obtain ⟨hi,h⟩ := mem_filter.mp hi
        exact ⟨pos i hi,(pos i hi).le,by rw [mul_zero,add_zero,dist_comm]; exact h⟩
    calc
      _ = ∑ _i ∈ T, M := by simp [Nat.mul_comm]
      _ ≤ ∑ i ∈ T, (P.filter fun a => dist (v a) (v i) ≤ r i).card :=
        sum_le_sum fun i hi => hm' i (ht hi)
      _ = ∑ a ∈ P, (T.filter fun i => dist (v a) (v i) ≤ r i).card := by
        simp_rw [card_filter]; rw [sum_comm]
      _ ≤ ∑ _a ∈ P, K := sum_le_sum fun a _ => one a
      _ = _ := by simp [Nat.mul_comm]
  · intro j hj
    apply le_trans _ (hm'' j (ht hj)).le
    apply card_le_card
    intro i hi
    obtain ⟨hi',rfl⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi',hc' i hi'⟩

def Bound (p : V → V → V → Prop) (b : ℕ) :=
  ∀ x y z u v w, p x y z → p u v w →
    dist x u ≤ (b:ℝ) * (dist y v + dist z w) ∧
    dist y v ≤ (b:ℝ) * (dist z w + dist x u) ∧
    dist z w ≤ (b:ℝ) * (dist x u + dist y v)

namespace Cover

variable {P : Finset A} {v : A → V} {M K b : ℕ} (C : Cover P v M K) {B : Type}

def boxes (S : Finset B) (x y z : B → A) : Finset (A × A × A) :=
  (S.filter fun i => max (C.r (C.c (y i))) (C.r (C.c (z i))) ≤ C.r (C.c (x i))).image
    fun i => (C.c (x i),C.c (y i),C.c (z i))

theorem close {a e j : A} (ha : a ∈ P) (he : e ∈ P) (h : C.c a = j) (h' : C.c e = j) :
    dist (v a) (v e) ≤ 2 * C.r j := by
  have ha' := C.near a ha
  have he' := C.near e he
  rw [h] at ha'
  rw [h'] at he'
  linarith [dist_triangle_right (v a) (v e) (v j)]

theorem count_boxes (H : Packing V (4*b) K) (S : Finset B) (x y z : B → A)
    (hx : ∀ i ∈ S, x i ∈ P) (hy : ∀ i ∈ S, y i ∈ P) (hz : ∀ i ∈ S, z i ∈ P)
    (h : ∀ i ∈ S, ∀ j ∈ S,
      dist (v (x i)) (v (x j)) ≤ (b:ℝ) * (dist (v (y i)) (v (y j)) + dist (v (z i)) (v (z j)))) :
    (C.boxes S x y z).card ≤ K * C.T.card^2 := by
  rw [sq,←card_product]
  apply card_le_mul_card_image_of_maps_to (f:=Prod.snd) _ K
  · intro j _
    let U := (C.boxes S x y z).filter fun a => a.2 = j
    rcases U.eq_empty_or_nonempty with hu|hu
    · change U.card ≤ K; simp [hu]
    have prop (q) (hq : q ∈ U) :
        ∃ i ∈ S, C.c (x i) = q.1 ∧ C.c (y i) = j.1 ∧ C.c (z i) = j.2 ∧
          max (C.r j.1) (C.r j.2) ≤ C.r q.1 := by
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hq
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h₁
      rw [← h₂]
      exact ⟨i,(mem_filter.mp hi).1,rfl,rfl,rfl,(mem_filter.mp hi).2⟩
    have mem (q) (hq : q ∈ U) : q.1 ∈ C.T := by
      obtain ⟨i,hi,he,_⟩ := prop q hq
      rw [← he]; exact C.center _ (hx _ hi)
    obtain ⟨q,hq⟩ := hu
    obtain ⟨i,hi,_,h₁,h₂,_⟩ := prop q hq
    have hp : 0 ≤ max (C.r j.1) (C.r j.2) :=
      le_max_of_le_left (by rw [← h₁]; exact (C.pos _ (C.center _ (hy _ hi))).le)
    apply H U (fun q => v q.1) (fun q => C.r q.1) (v (x i)) _ hp
    · intro a ha e he hn
      apply C.sep _ (mem _ ha) _ (mem _ he)
      intro heq
      exact hn (Prod.ext heq ((mem_filter.mp ha).2.trans (mem_filter.mp he).2.symm))
    · intro a ha
      obtain ⟨l,hl,hx',hy',hz',hle⟩ := prop a ha
      refine ⟨C.pos _ (mem _ ha),hle,?_⟩
      apply le_trans (dist_triangle _ (v (x l)) _)
      apply add_le_add
      · rw [dist_comm,← hx']; exact (C.near _ (hx _ hl)).le
      · apply le_trans (h l hl i hi)
        rw [mul_comm 4,mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        linarith [C.close (hy _ hl) (hy _ hi) hy' h₁, C.close (hz _ hl) (hz _ hi) hz' h₂,
          le_max_left (C.r j.1) (C.r j.2),le_max_right (C.r j.1) (C.r j.2)]
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact mem_product.mpr ⟨C.center _ (hy i (mem_filter.mp hi).1),C.center _ (hz i (mem_filter.mp hi).1)⟩

theorem ordered (H : Packing V (4*b) K) (S : Finset B) (x y z : B → A)
    (hx : ∀ i ∈ S, x i ∈ P) (hy : ∀ i ∈ S, y i ∈ P) (hz : ∀ i ∈ S, z i ∈ P)
    {p : V → V → V → Prop} (hp : Bound p b)
    (h : ∀ i ∈ S, p (v (x i)) (v (y i)) (v (z i))) :
    (S.image fun i => (C.c (x i),C.c (y i),C.c (z i))).card ≤ 3*K*C.T.card^2 := by
  let f : A × A × A → A × A × A := fun ⟨a,b,c⟩ => (c,a,b)
  have hc := C.count_boxes H S x y z hx hy hz fun i hi j hj =>
    (hp _ _ _ _ _ _ (h i hi) (h j hj)).1
  have hd := C.count_boxes H S y z x hy hz hx fun i hi j hj =>
    (hp _ _ _ _ _ _ (h i hi) (h j hj)).2.1
  have he := C.count_boxes H S z x y hz hx hy fun i hi j hj =>
    (hp _ _ _ _ _ _ (h i hi) (h j hj)).2.2
  let U := (C.boxes S y z x).image f
  let W := (C.boxes S z x y).image (f ∘ f)
  have hu : U.card ≤ K*C.T.card^2 := card_image_le.trans hd
  have hw : W.card ≤ K*C.T.card^2 := card_image_le.trans he
  apply le_trans (b := ((C.boxes S x y z ∪ U) ∪ W).card)
  · apply card_le_card
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    by_cases h₁ : max (C.r (C.c (y i))) (C.r (C.c (z i))) ≤ C.r (C.c (x i))
    · exact mem_union.mpr (.inl (mem_union.mpr (.inl (mem_image_of_mem _ (mem_filter.mpr ⟨hi,h₁⟩)))))
    rcases le_total (C.r (C.c (z i))) (C.r (C.c (y i))) with h₂|h₂
    · rw [max_eq_left h₂,not_le] at h₁
      have hB : (C.c (y i),C.c (z i),C.c (x i)) ∈ C.boxes S y z x :=
        mem_image_of_mem _ (mem_filter.mpr ⟨hi,max_le_iff.mpr ⟨h₂,h₁.le⟩⟩)
      exact mem_union.mpr (.inl (mem_union.mpr (.inr (mem_image_of_mem f hB))))
    · rw [max_eq_right h₂,not_le] at h₁
      have hB : (C.c (z i),C.c (x i),C.c (y i)) ∈ C.boxes S z x y :=
        mem_image_of_mem _ (mem_filter.mpr ⟨hi,max_le_iff.mpr ⟨h₁.le,h₂⟩⟩)
      exact mem_union.mpr (.inr (mem_image_of_mem (f ∘ f) hB))
  · apply (card_union_le _ _).trans
    apply (Nat.add_le_add_right (card_union_le _ _) _).trans
    linarith

end Cover

theorem partition {b M K n : ℕ} (H : Packing V (4*b) K) (hm : 2 ≤ M) (hn : M ≤ n)
    (P : Finset A) (v : A → V) (hv : Set.InjOn v ↑P) (hp : P.card ≤ n)
    {B : Type} (S : Finset B) (x y z : B → A)
    (hx : ∀ i ∈ S, x i ∈ P) (hy : ∀ i ∈ S, y i ∈ P) (hz : ∀ i ∈ S, z i ∈ P)
    {p : V → V → V → Prop} (hq : Bound p b)
    (h : ∀ i ∈ S, p (v (x i)) (v (y i)) (v (z i))) :
    ∃ code : A → ℕ × ℕ, (∀ a, (P.filter fun i => code i = a).card ≤ M) ∧
      M^2 * (S.image fun i => (code (x i),code (y i),code (z i))).card ≤
        (3*K^3+1)*n^2 := by
  by_cases hm' : M ≤ P.card
  · obtain ⟨C⟩ := cover H P v hv hm hm'
    let e := Fintype.equivFin C.T
    let j (a) : ℕ × ℕ := if ha : a ∈ C.T then ((e ⟨a,ha⟩).val,0) else (0,0)
    have hj : Set.InjOn j ↑C.T := by
      intro a ha d hd he
      simp only [j,dif_pos (show a∈C.T from ha),dif_pos (show d∈C.T from hd),Prod.mk.injEq,
        and_true] at he
      exact congrArg Subtype.val (e.injective (Fin.ext he))
    refine ⟨j ∘ C.c,?_,?_⟩
    · intro a
      rcases (P.filter fun i => (j ∘ C.c) i = a).eq_empty_or_nonempty with h₀|h₀
      · rw [h₀,card_empty]; exact Nat.zero_le _
      obtain ⟨d,hd⟩ := h₀
      obtain ⟨hd,hj'⟩ := mem_filter.mp hd
      apply le_trans _ (C.cap _ (C.center d hd))
      apply card_le_card
      intro i hi
      obtain ⟨hi,hj''⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hi,hj (C.center _ hi) (C.center _ hd) (hj''.trans hj'.symm)⟩
    · let f : A × A × A → (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) := fun ⟨a,d,e⟩ => (j a,j d,j e)
      have hc := C.ordered H S x y z hx hy hz hq h
      have hh := (card_image_le (f:=f)).trans hc
      rw [image_image] at hh
      apply (Nat.mul_le_mul_left (M^2) hh).trans
      calc
        _ = 3*K*(M*C.T.card)^2 := by ring
        _ ≤ 3*K*(K*n)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (C.count.trans (Nat.mul_le_mul_left K hp)) _)
        _ = (3*K^3)*n^2 := by ring
        _ ≤ _ := by gcongr; omega
  · let code (_ : A) := ((0,0) : ℕ × ℕ)
    refine ⟨code,fun a => (card_filter_le _ _).trans (by omega),?_⟩
    have hc : (S.image fun i => (code (x i),code (y i),code (z i))).card ≤ 1 :=
      card_le_one.mpr (by intro a ha d hd; simp [code] at ha hd; grind)
    apply (Nat.mul_le_mul_left (M^2) hc).trans
    rw [mul_one]
    exact (Nat.pow_le_pow_left hn 2).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

end RC.Net
end

section
namespace RC.Net
open Filter Topology
open scoped Classical

theorem inv {L : ℝ →L[ℝ] ℝ} (h : L 1 ≠ 0) : L.IsInvertible := by
  have he (x : ℝ) : L x = x * L 1 := by simpa using L.map_smul x (1 : ℝ)
  have hi : Function.Injective L := fun x y h' => mul_right_cancel₀ h
    ((he x).symm.trans (h'.trans (he y)))
  have hs : Function.Surjective L := fun y => ⟨y / L 1, by rw [he, div_mul_cancel₀ _ h]⟩
  exact ⟨ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr hs),rfl⟩

variable {T E : Type} [TopologicalSpace T] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem root {S : Set T} (u : T → E × ℝ) (hu : ∀ i ∈ S, ContinuousAt u i)
    (a : T) (ha : a ∈ S) (q : Polynomial ℝ) (hn : q ≠ 0) (F : E × ℝ → ℝ)
    (hf : ContDiff ℝ ⊤ F) (hz : ∀ i ∈ S, F (u i) = 0)
    (hm : ∀ t, F ((u a).1,t) = q.eval t) :
    ∃ i ∈ S, ∃ g : E → ℝ, ContDiffAt ℝ 1 g ((u i).1) ∧
      ∀ᶠ j in 𝓝 i, j ∈ S → g ((u j).1) = (u j).2 := by
  let G (x : E × ℝ) := fderiv ℝ F x (0,1)
  by_cases h : ∃ i ∈ S, G (u i) ≠ 0
  · obtain ⟨i,hi,hnz⟩ := h
    have hc : ContDiffAt ℝ 1 F (u i) := (hf.of_le le_top).contDiffAt
    have he : (fderiv ℝ F (u i) ∘L ContinuousLinearMap.inr ℝ E ℝ).IsInvertible := inv hnz
    refine ⟨i,hi,_,hc.contDiffAt_implicitFunction one_ne_zero he,?_⟩
    filter_upwards [(hu i hi).eventually (hc.eventually_apply_eq_iff_implicitFunction one_ne_zero he)]
      with j hj hj'
    exact hj.mp ((hz _ hj').trans (hz _ hi).symm)
  · push Not at h
    have hh : q.natDegree ≠ 0 := by
      intro hd
      have he := (hm (u a).2).symm.trans (hz _ ha)
      rw [Polynomial.eq_C_of_natDegree_eq_zero hd,Polynomial.eval_C] at he
      exact hn ((Polynomial.eq_C_of_natDegree_eq_zero hd).trans (by rw [he,map_zero]))
    have hg : ContDiff ℝ ⊤ G := (hf.fderiv_right le_top).clm_apply contDiff_const
    refine root u hu a ha _ (mt Polynomial.derivative_eq_zero.mp hh) G hg h ?_
    intro t
    have hl := ((hf.differentiable (by simp)) ((u a).1,t)).hasFDerivAt
    have hk := hl.comp_hasDerivAt t ((hasDerivAt_const t (u a).1).prodMk (hasDerivAt_id t))
    refine hk.unique ?_
    change HasDerivAt (fun z => F ((u a).1,z)) _ _
    simp_rw [hm]
    exact q.hasDerivAt t
termination_by q.natDegree
decreasing_by exact Polynomial.natDegree_derivative_lt hh

variable {σ : Type}
open MvPolynomial

abbrev Ev (σ : Type) := σ → ℝ

def line (x y : Ev σ) (t : ℝ) := x + t • (y - x)
def coeff (j : σ) (x y z : Ev σ) := (z j - x j) / (y j - x j)
def Triple (p : MvPolynomial σ ℝ) (j : σ) (x y z : Ev σ) : Prop :=
  x j ≠ y j ∧ y j ≠ z j ∧ z j ≠ x j ∧
  eval x p = 0 ∧ eval y p = 0 ∧ eval z p = 0 ∧
  z = line x y (coeff j x y z) ∧ ∃ t, eval (line x y t) p ≠ 0

def Height (j : σ) (x y z : Ev σ) (u v w : ℝ) :=
  w = u + coeff j x y z * (v-u)

variable {j : σ} {x y z : Ev σ} {p : MvPolynomial σ ℝ}
theorem Triple.next (h : Triple p j x y z) {u v w : ℝ} (hs : Height j x y z u v w) :
    Height j y z x v w u := by
  obtain ⟨h₁,h₂,_⟩ := h
  unfold Height at hs ⊢
  rw [hs]
  unfold coeff
  have hn := sub_ne_zero.mpr h₁.symm
  have hm := sub_ne_zero.mpr h₂.symm
  field_simp
  ring

theorem Triple.cyc (h : Triple p j x y z) : Triple p j y z x := by
  have h' := h
  obtain ⟨hx,hy,hz,h₁,h₂,h₃,he,t,ht⟩ := h'
  have hj (i : σ) : Height j x y z (x i) (y i) (z i) := congrFun he i
  refine ⟨hy,hz,hx,h₂,h₃,h₁,funext (fun i => h.next (hj i)),?_⟩
  let s := (t-1)*(y j - x j)/(z j-y j)
  have he' : line y z s = line x y t := by
    funext i
    change y i + s * (z i-y i) = x i + t * (y i-x i)
    rw [show z i = _ from hj i]
    unfold coeff s
    have hu := sub_ne_zero.mpr hx.symm
    have hv := sub_ne_zero.mpr hy.symm
    field_simp
    ring
  exact ⟨s,by rw [he']; exact ht⟩

def travel (p : MvPolynomial σ ℝ) (w : (Ev σ × Ev σ) × ℝ) :=
  eval (line w.1.1 w.1.2 w.2) p
def pull (p : MvPolynomial σ ℝ) (x y : Ev σ) :=
  eval₂Hom Polynomial.C (fun i => Polynomial.C (x i) + Polynomial.X * Polynomial.C (y i - x i)) p

theorem travel_cd [Fintype σ] (p : MvPolynomial σ ℝ) : ContDiff ℝ ⊤ (travel p) := by
  unfold travel
  induction p using induction_on with
  | C a => simp only [eval_C]; exact contDiff_const
  | add q r h k => simp only [map_add]; exact h.add k
  | mul_X q i h =>
    simp only [map_mul,eval_X]
    apply h.mul
    simp only [line,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
    fun_prop

theorem pull_eval (p : MvPolynomial σ ℝ) (x y : Ev σ) (t : ℝ) :
    travel p ((x,y),t) = (pull p x y).eval t := by
  unfold travel pull
  induction p using induction_on with
  | C a => simp
  | add q r h k => simp only [map_add,Polynomial.eval_add,h,k]
  | mul_X q i h =>
    simp only [map_mul,Polynomial.eval_mul,h,eval_X,eval₂Hom_X']
    simp [line]

variable [Fintype σ] {S : Set T} {X Y Z : T → Ev σ}

abbrev Pad (σ : Type) := Ev σ × ℝ

def Good (S : Set T) (X Y Z : T → Ev σ) (j : σ) (W : Set ℝ) (b : ℕ) :=
  ∀ i ∈ S, ∀ k ∈ S, ∀ a ∈ W, ∀ c ∈ W, ∀ d ∈ W, ∀ e ∈ W, ∀ f g : ℝ,
    Height j (X i) (Y i) (Z i) a c f → Height j (X k) (Y k) (Z k) d e g →
    dist (Z i,f) (Z k,g) ≤ (b:ℝ) * (dist (X i,a) (X k,d) + dist (Y i,c) (Y k,e))

theorem one (hS : S.Nonempty) (hx : Continuous X) (hy : Continuous Y) (hz : Continuous Z)
    (h : ∀ i ∈ S, Triple p j (X i) (Y i) (Z i)) :
    ∃ U : Set T, IsOpen U ∧ (S ∩ U).Nonempty ∧ ∃ W ∈ 𝓝 (0:ℝ), ∃ b, Good (S ∩ U) X Y Z j W b := by
  obtain ⟨m,hm⟩ := hS
  let u := fun i => ((X i,Y i), coeff j (X i) (Y i) (Z i))
  have hu : ∀ i ∈ S, ContinuousAt u i := by
    intro i hi
    have hn := sub_ne_zero.mpr (h i hi).1.symm
    unfold u coeff
    fun_prop (disch := assumption)
  have he : ∀ i ∈ S, travel p (u i) = 0 := by
    intro i hi
    obtain ⟨_,_,_,_,_,hp,hl,_⟩ := h i hi
    unfold u travel
    rw [← hl,hp]
  have hq : pull p (X m) (Y m) ≠ 0 := by
    obtain ⟨_,_,_,_,_,_,_,t,ht⟩ := h m hm
    intro hq
    exact ht ((pull_eval _ _ _ _).trans (by rw [hq,Polynomial.eval_zero]))
  obtain ⟨i,hi,g,hg,heq⟩ := root u hu m hm _ hq _ (travel_cd p) he (pull_eval _ _ _)
  let A (t : T) (w : ℝ × ℝ) : Pad σ × Pad σ := ((X t,w.1),(Y t,w.2))
  let D (v : Pad σ × Pad σ) := v.1 + (g (v.1.1,v.2.1)) • (v.2-v.1)
  have hc : ContDiffAt ℝ 1 D (A i (0,0)) := by
    have hl : ContDiffAt ℝ 1 (fun v : Pad σ × Pad σ => g (v.1.1,v.2.1)) (A i (0,0)) :=
      hg.comp _ (f := fun v : Pad σ × Pad σ => (v.1.1,v.2.1)) (by fun_prop)
    exact contDiffAt_fst.add (hl.smul (contDiffAt_snd.sub contDiffAt_fst))
  obtain ⟨K,B,hB,hk⟩ := hc.exists_lipschitzOnWith
  obtain ⟨b,hb⟩ := exists_nat_ge (K:ℝ)
  have hh : Continuous (Function.uncurry A) := by
    unfold Function.uncurry A
    fun_prop
  obtain ⟨R,hR,V,hV,hV'⟩ := mem_nhds_prod_iff.mp
    (hh.continuousAt (x := (i,(0,0))).preimage_mem_nhds hB)
  obtain ⟨V₁,h₁,V₂,h₂,hV''⟩ := mem_nhds_prod_iff.mp hV
  obtain ⟨U,hU,ho,hi'⟩ := mem_nhds_iff.mp (inter_mem hR heq)
  refine ⟨U,ho,⟨i,hi,hi'⟩,_,inter_mem h₁ h₂,b,?_⟩
  have ha (k) (hk : k ∈ S ∩ U) (x y) (hx : x ∈ V₁ ∩ V₂) (hy : y ∈ V₁ ∩ V₂) :
      A k (x,y) ∈ B := hV' (a := (k,(x,y))) ⟨(hU hk.2).1,hV'' ⟨hx.1,hy.2⟩⟩
  have hd (k) (hk : k ∈ S ∩ U) (x y z) (hh : Height j (X k) (Y k) (Z k) x y z) :
      D (A k (x,y)) = (Z k,z) := by
    have ht : g (X k,Y k) = coeff j (X k) (Y k) (Z k) := (hU hk.2).2 hk.1
    unfold D A
    rw [ht]
    exact Prod.ext (h k hk.1).2.2.2.2.2.2.1.symm hh.symm
  intro r hr s hs a ha' c hc d hd' e he f g hf hg
  have hl := hk.dist_le_mul _ (ha _ hr _ _ ha' hc) _ (ha _ hs _ _ hd' he)
  rw [hd _ hr _ _ _ hf,hd _ hs _ _ _ hg] at hl
  refine hl.trans (mul_le_mul hb ?_ dist_nonneg (by positivity))
  rw [Prod.dist_eq]
  exact max_le (le_add_of_nonneg_right dist_nonneg) (le_add_of_nonneg_left dist_nonneg)

theorem chart (hS : S.Nonempty) (hx : Continuous X) (hy : Continuous Y) (hz : Continuous Z)
    (h : ∀ i ∈ S, Triple p j (X i) (Y i) (Z i)) :
    ∃ U : Set T, IsOpen U ∧ (S ∩ U).Nonempty ∧ ∃ W ∈ 𝓝 (0:ℝ),
    ∃ (b : ℕ) (r : Pad σ → Pad σ → Pad σ → Prop), Bound r b ∧
      ∀ i ∈ S ∩ U, ∀ a ∈ W, ∀ c ∈ W, ∀ f ∈ W, Height j (X i) (Y i) (Z i) a c f →
        r (X i,a) (Y i,c) (Z i,f) := by
  obtain ⟨U,hu,h₁,A,ha,l,hl⟩ := one hS hx hy hz h
  obtain ⟨V,hv,h₂,B,hb,m,hm⟩ := one h₁ hy hz hx fun i hi => (h i hi.1).cyc
  obtain ⟨W,hw,h₃,C,hc,n,hn⟩ := one h₂ hz hx hy fun i hi => (h i hi.1.1).cyc.cyc
  let S' := S ∩ (U ∩ V ∩ W)
  let A' := A ∩ B ∩ C
  let r (x y z : Pad σ) := ∃ i ∈ S', ∃ a ∈ A', ∃ c ∈ A', ∃ f ∈ A',
    Height j (X i) (Y i) (Z i) a c f ∧ x = (X i,a) ∧ y = (Y i,c) ∧ z = (Z i,f)
  refine ⟨_,(hu.inter hv).inter hw,?_,_,inter_mem (inter_mem ha hb) hc,l+m+n,r,?_,
    fun i hi a ha c hc f hf ht => ⟨i,hi,a,ha,c,hc,f,hf,ht,rfl,rfl,rfl⟩⟩
  · obtain ⟨i,⟨⟨hi,hiu⟩,hiv⟩,hiw⟩ := h₃
    exact ⟨i,hi,⟨hiu,hiv⟩,hiw⟩
  · intro x y z u v w hxyz huvw
    obtain ⟨i,⟨hi,⟨hiu,hiv⟩,hiw⟩,a,ha,c,hc,f,hf,ht,rfl,rfl,rfl⟩ := hxyz
    obtain ⟨k,⟨hk,⟨hku,hkv⟩,hkw⟩,d,hd,e,he,g,hg,hs,rfl,rfl,rfl⟩ := huvw
    have hu' := hl i ⟨hi,hiu⟩ k ⟨hk,hku⟩ a ha.1.1 c hc.1.1 d hd.1.1 e he.1.1 f g ht hs
    have ht' := (h i hi).next ht
    have hs' := (h k hk).next hs
    have hv' := hm i ⟨⟨hi,hiu⟩,hiv⟩ k ⟨⟨hk,hku⟩,hkv⟩ c hc.1.2 f hf.1.2 e he.1.2 g hg.1.2 a d ht' hs'
    have hw' := hn i ⟨⟨⟨hi,hiu⟩,hiv⟩,hiw⟩ k ⟨⟨⟨hk,hku⟩,hkv⟩,hkw⟩ f hf.2 a ha.2 g hg.2 d hd.2 c e
      ((h i hi).cyc.next ht') ((h k hk).cyc.next hs')
    exact ⟨hv'.trans (by gcongr; omega),hw'.trans (by gcongr; omega),hu'.trans (by gcongr; omega)⟩

theorem shrink {A : Type*} (P : Finset A) (v : A → ℝ) {W : Set ℝ} (h : W ∈ 𝓝 (0:ℝ)) :
    ∃ t : ℝ, t ≠ 0 ∧ ∀ i ∈ P, t * v i ∈ W := by
  have he : ∀ᶠ t : ℝ in 𝓝 0, ∀ i ∈ P, t * v i ∈ W := by
    refine (eventually_all_finset P).mpr fun i hi => ?_
    have hl := (continuous_id.mul (continuous_const (y := v i))).tendsto (0:ℝ)
    exact hl.eventually (show ∀ᶠ z in 𝓝 ((0:ℝ) * v i), z ∈ W by simpa using h)
  have hn : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 := self_mem_nhdsWithin
  exact (hn.and (he.filter_mono nhdsWithin_le_nhds)).exists

end RC.Net
end
open scoped EuclideanGeometry in
abbrev E2:=(EuclideanSpace ℝ (Fin 2))
abbrev F3:=Fin 3
abbrev R2:=ℝ×ℝ
abbrev RP:=Polynomial ℝ
abbrev MR(σ:Type*):=MvPolynomial σ ℝ
abbrev Fset:=Finset
abbrev FinT:=Fintype
abbrev LimF:=@Filter.Tendsto
abbrev Cts:=@Continuous
abbrev Inj:=@Function.Injective
alias mulLeR:=mul_le_mul_of_nonneg_right
alias mulLeL:=mul_le_mul_of_nonneg_left
alias absNN:=abs_nonneg
alias sqNN:=sq_nonneg
alias mulNN:=mul_nonneg
alias smEqMul:=smul_eq_mul
alias absOfNN:=abs_of_nonneg
alias absOfPos:=abs_of_pos
alias leMaxL:=le_max_left
alias leMaxR:=le_max_right
alias leAddNNR:=le_add_of_nonneg_right
alias leAddNNL:=le_add_of_nonneg_left
alias divLeR:=div_le_div_of_nonneg_right
alias absSubC:=abs_sub_comm
alias subSubR:=sub_sub_sub_cancel_right
alias constLim:=tendsto_const_nhds
alias evGe:=Filter.eventually_ge_atTop
alias evGt:=Filter.eventually_gt_atTop
alias limOrder:=tendsto_order
alias memFilt:=Finset.mem_filter
alias inImgOf:=Finset.mem_image_of_mem
alias inImg:=Finset.mem_image
alias sumLe:=Finset.sum_le_sum
alias sumExt:=Finset.sum_congr
alias subUnL:=Finset.subset_union_left
alias subUnR:=Finset.subset_union_right
alias memUnL:=Finset.mem_union_left
alias memUnR:=Finset.mem_union_right
alias cardLe:=Finset.card_le_card
alias limUniqEv:=tendsto_nhds_unique_of_eventuallyEq
alias natLim:=tendsto_natCast_atTop_atTop

section
open MvPolynomial
open scoped Classical
namespace RC
section
variable{T U σ:Type*}
def evalOn(x:T->σ->ℝ)(D:ℕ):Submodule ℝ (T->ℝ):=(restrictTotalDegree σ ℝ D).map (LinearMap.pi fun t=>(aeval (x t)).toLinearMap)
lemma memEvalOn{x:T->σ->ℝ}{D:ℕ}{f:T->ℝ}:f∈evalOn x D↔∃p:MR σ,p.totalDegree<=D∧(fun t=>eval (x t) p)=f:=by simp[evalOn,Submodule.mem_map,mem_restrictTotalDegree,funext_iff,
  LinearMap.pi_apply,AlgHom.toLinearMap_apply,aeval_eq_eval]
lemma evalOnMono(x:T->σ->ℝ){D E:ℕ}(h:D<=E):evalOn x D<=evalOn x E:=by
 intro f hf
 obtain⟨p,hp,rfl⟩:=memEvalOn.mp hf
 exact memEvalOn.mpr ⟨p,hp.trans h,rfl⟩
lemma evalOnOne(x:T->σ->ℝ)(D:ℕ):(1:T->ℝ)∈evalOn x D:=memEvalOn.mpr ⟨1,by simp,funext fun _=>map_one _⟩
lemma evalOnCoord(x:T->σ->ℝ)(i:σ):(fun t=>x t i)∈evalOn x 1:=memEvalOn.mpr ⟨X i,(totalDegree_X i).le,funext fun _=>eval_X _⟩
lemma evalOnMulLe(x:T->σ->ℝ)(D E:ℕ):
  evalOn x D*evalOn x E<=evalOn x (D+E):=by
 apply Submodule.mul_le.mpr
 intro f hf g hg
 obtain⟨p,hp,rfl⟩:=memEvalOn.mp hf
 obtain⟨q,hq,rfl⟩:=memEvalOn.mp hg
 exact memEvalOn.mpr ⟨p*q,(totalDegree_mul p q).trans (Nat.add_le_add hp hq),
  funext fun _=>map_mul _ _ _⟩
lemma evalOnMulMem{x:T->σ->ℝ}{D E:ℕ}{f g:T->ℝ}
  (hf:f∈evalOn x D)(hg:g∈evalOn x E):f*g∈evalOn x (D+E):=evalOnMulLe x D E (Submodule.mul_mem_mul hf hg)
lemma evalOnLe(x:T->σ->ℝ) (V:ℕ->Submodule ℝ (T->ℝ)) (D:ℕ)
  (h₁:1∈V 0) (hmono:Monotone V)
  (hmul:∀n<D,∀i,∀f∈V n,f*(fun t=>x t i)∈V (n+1)):
  evalOn x D<=V D:=by
 let P (p:MR σ):=
  p.totalDegree<=D->(fun t=>eval (x t) p)∈V p.totalDegree
 have hm (p:MR σ) (i:σ) (hp:P p):P (p*X i):=by
  intro hd
  by_cases hz:p=0
  ·simp[hz]
   exact(V 0).zero_mem
  have he:=totalDegree_mul_of_isDomain hz (X_ne_zero i)
  rw[totalDegree_X] at he
  rw[he] at hd ⊢
  simp
  exact hmul _ hd i _ (hp (Nat.le_of_succ_le hd))
 intro f hf
 obtain⟨p,hp,rfl⟩:=memEvalOn.mp hf
 have he:(fun t=>eval (x t) p) =
   ∑ a∈p.support,fun t=>eval (x t) (monomial a (p.coeff a)):=by
  funext t
  conv_lhs=>rw[p.as_sum]
  rw[map_sum,Finset.sum_apply]
 rw[he]
 refine(V D).sum_mem fun a ha=>?_
 have hd:=(totalDegree_monomial_le a (p.coeff a)).trans ((le_totalDegree ha).trans hp)
 exact hmono hd (MvPolynomial.induction_on_monomial (motive:=P) (by
  intro c _
  simp
  have he:(fun _:T=>c)=c•(1:T->ℝ):=by ext;simp
  rw[he]
  exact(V 0).smul_mem c h₁) hm a (p.coeff a) hd)
lemma evalOnPowMem{x:T->σ->ℝ}{D:ℕ}{f:T->ℝ}(hf:f∈evalOn x D)
  (n:ℕ):f^n∈evalOn x (n*D):=by induction n with
 | zero=>rw[pow_zero];exact evalOnOne _ _
 | succ n ih=>rw[pow_succ,Nat.succ_mul];exact evalOnMulMem ih hf
end
end RC
end

section
open MvPolynomial Finset Module
open scoped Classical
namespace RC
variable{T σ:Type*}
def joinPt(x y:σ->ℝ)(u:ℝ):σ->ℝ:=x+u•(y-x)
end RC
end

section
open scoped Classical
namespace RC
open Finset SimpleGraph SimpleGraph.TripartiteFromTriangles
def crnBases(E:Fset (R2))(t:ℝ):Fset (R2):=E.filter fun p=>(p.1+t,p.2)∈E∧(p.1,p.2+t)∈E
def crnIdxs(A B C:Fset ℝ)(E:Fset (R2)):Fset (↥A×↥B×↥C):=univ.filter fun q=>(q.1.val,q.2.1.val)∈E∧q.1.val+q.2.1.val=q.2.2.val
lemma memCrnIdxs{A B C:Fset ℝ}{E:Fset (R2)}
  {x:A}{y:B}{z:C}:(x,y,z)∈crnIdxs A B C E↔(x.val,y.val)∈E∧x.val+y.val=z.val:=by simp[crnIdxs]
instance crnDisjoint(A B C:Fset ℝ)(E:Fset (R2)):ExplicitDisjoint (crnIdxs A B C E) where
 inj₀ _ _ _ _ h h':=Subtype.ext (add_right_cancel
  ((memCrnIdxs.mp h).2.trans (memCrnIdxs.mp h').2.symm))
 inj₁ _ _ _ _ h h':=Subtype.ext (add_left_cancel
  ((memCrnIdxs.mp h).2.trans (memCrnIdxs.mp h').2.symm))
 inj₂ _ _ _ _ h h':=Subtype.ext
  ((memCrnIdxs.mp h).2.symm.trans (memCrnIdxs.mp h').2)
def crnSteps(A:Fset ℝ):Fset ℝ:=(A ×ˢ A).image fun p=>p.2-p.1
lemma crnEncode(A B C:Fset ℝ) (E:Fset (R2)):
  ((graph (crnIdxs A B C E)).cliqueFinset 3).card <=
  ∑ t∈crnSteps A,(crnBases E t).card:=by
 let code:↥A × ↥B × ↥C->(Σ _:ℝ,R2):=
  fun q=>⟨q.2.2.val-q.1.val-q.2.1.val,q.1.val,q.2.1.val⟩
 have hi:Inj code:=by
  rintro⟨x,y,z⟩ ⟨x',y',z'⟩ h
  obtain⟨ht,hp⟩:=Sigma.mk.inj h
  obtain⟨hx,hy⟩:=Prod.mk.inj (eq_of_heq hp)
  refine Prod.ext (Subtype.ext hx) (Prod.ext (Subtype.ext hy) (Subtype.ext ?_))
  change z.val-x.val-y.val=z'.val-x'.val-y'.val at ht
  rw[hx,hy] at ht
  exact sub_left_injective (sub_left_injective ht)
 rw[←card_sigma (σ:=fun _=>R2)]
 apply le_trans (b:=(univ.filter fun q=>code q∈((crnSteps A).sigma (fun t=>crnBases E t))).card)
 ·apply card_le_card_of_surjOn toTriangle
  intro s hs
  obtain⟨u,v,w,huv,huw,hvw,rfl⟩:=
   SimpleGraph.is3Clique_iff.mp (mem_cliqueFinset_iff.mp hs)
  obtain⟨x,y,z,heq,hxy,hxz,hyz⟩:=graph_triple huv huw hvw
  obtain⟨z',hz'⟩:=Graph.in₀₁_iff.mp hxy
  obtain⟨y',hy'⟩:=Graph.in₀₂_iff.mp hxz
  obtain⟨x',hx'⟩:=Graph.in₁₂_iff.mp hyz
  obtain⟨h₁,_⟩:=memCrnIdxs.mp hz'
  obtain⟨h₂,h₂'⟩:=memCrnIdxs.mp hy'
  obtain⟨h₃,h₃'⟩:=memCrnIdxs.mp hx'
  let t:=z.val-x.val-y.val
  have hx:x.val+t=x'.val:=by unfold t;linarith
  have hy:y.val+t=y'.val:=by unfold t;linarith
  refine⟨(x,y,z),memFilt.mpr ⟨mem_univ _,mem_sigma.mpr ⟨?_,?_⟩⟩,heq⟩
  ·exact inImg.mpr ⟨(x.val,x'.val),mem_product.mpr ⟨x.property,x'.property⟩,
    show x'.val-x.val=t by linarith⟩
  ·change(x.val,y.val)∈crnBases E t
   exact memFilt.mpr ⟨h₁,by simpa only[hx] using h₃,by simpa only[hy] using h₂⟩
 ·exact card_le_card_of_injOn code (fun _ h=>(memFilt.mp h).2) hi.injOn
def shiftStarts(A:Fset ℝ)(t:ℝ):Fset ℝ:=A.filter fun x=>x+t∈A
lemma sumShiftStarts(D A:Fset ℝ)(n:ℕ)(ha:A.card<=n):
  ∑ t∈D,((shiftStarts A t).card:ℝ)<=(n:ℝ)^2:=by
 suffices (∑ t∈D,(shiftStarts A t).card)<=n^2 by exact_mod_cast this
 calc
  _<=∑ t∈D,((A ×ˢ A).filter fun p=>(fun p:R2=>p.2-p.1) p=t).card:=by
   refine sumLe fun t _=>card_le_card_of_injOn (fun x=>(x,x+t)) ?_ ?_
   ·intro x hx
    let⟨h₁,h₂⟩:=memFilt.mp hx
    exact memFilt.mpr ⟨mem_product.mpr ⟨h₁,h₂⟩,add_sub_cancel_left x t⟩
   ·exact fun _ _ _ _ h=>(Prod.mk.inj h).1
  _<=(A ×ˢ A).card:=by
   rw[sum_card_fiberwise_eq_card_filter]
   exact cardLe (filter_subset _ _)
  _<=_:=by rw[card_product,sq];exact Nat.mul_le_mul ha ha
lemma crnEach(A B:Fset ℝ)(E:Fset (R2))
  (hE:∀p∈E,p.1∈A∧p.2∈B)(t:ℝ):
  ((crnBases E t).card:ℝ) <=
   (shiftStarts A t).card*((shiftStarts B t).card:ℝ):=by
 have hs:crnBases E t⊆shiftStarts A t ×ˢ shiftStarts B t:=by
  intro p hp
  obtain⟨h₀,h₁,h₂⟩:=memFilt.mp hp
  exact mem_product.mpr ⟨memFilt.mpr ⟨(hE _ h₀).1,(hE _ h₁).1⟩,
   memFilt.mpr ⟨(hE _ h₀).2,(hE _ h₂).2⟩⟩
 have h:=cardLe hs
 rw[card_product] at h
 exact_mod_cast h
lemma smallCrnBd{f a b r:ℝ}
  (ha:0<=a)(hb:0<=b)(hr:0<=r)(hf:f<=a*b)(hsmall:f<=r^2):
  f<=r*(a+b):=by
 rcases le_total a r with h | h
 ·exact hf.trans (mul_le_mul h (leAddNNL ha) hb hr)
 ·rw[sq] at hsmall
  exact hsmall.trans (mulLeL (h.trans (leAddNNR hb)) hr)
lemma crnUp(r:ℝ) (hr:0<r) (n k:ℕ)
  (A B D U:Fset ℝ) (E:Fset (R2))
  (ha:A.card<=n) (hb:B.card<=n) (hu:U.card<=k)
  (hE:∀p∈E,p.1∈A∧p.2∈B)
  (hsmall:∀t:ℝ,t ∉ U->((crnBases E t).card:ℝ)<r^2*(n:ℝ)^2):
  ∑ t∈D,((crnBases E t).card:ℝ) <=
   k*(n:ℝ)^2+2*r*(n:ℝ)^3:=by
 calc
  _<=∑ t∈D,((if t∈U then (n:ℝ)^2 else 0) +
    r*n*((shiftStarts A t).card+((shiftStarts B t).card:ℝ))):=by
   refine sumLe fun t _=>?_
   split_ifs with h
   ·apply le_add_of_le_of_nonneg _ (by positivity)
    apply(crnEach A B E hE t).trans
    have ha':(shiftStarts A t).card<=n:=(cardLe (filter_subset _ A)).trans ha
    have hb':(shiftStarts B t).card<=n:=(cardLe (filter_subset _ B)).trans hb
    rw[sq]
    gcongr
   ·rw[zero_add]
    apply smallCrnBd (by positivity) (by positivity) (by positivity)
     (crnEach A B E hE t)
    rw[mul_pow]
    exact(hsmall t h).le
  _<=k*(n:ℝ)^2+r*n*((n:ℝ)^2+(n:ℝ)^2):=by
   rw[sum_add_distrib,←mul_sum,sum_add_distrib]
   exact add_le_add (by
    rw[←sum_filter,sum_const,nsmul_eq_mul]
    have hcard:(D.filter (·∈U)).card<=k:=
     (cardLe (show D.filter (·∈U)⊆U from fun _ h=>(memFilt.mp h).2)).trans hu
    gcongr) (mulLeL
    (add_le_add (sumShiftStarts D A n ha) (sumShiftStarts D B n hb)) (by positivity))
  _=_:=by ring
lemma manyCorners(ε:ℝ)(hε:0<ε):
  ∃δ:ℝ,0<δ∧∀k:ℕ,∃N:ℕ,∀n:ℕ,N<=n ->
   ∀(A B C:Fset ℝ)(E:Fset (R2))(U:Fset ℝ),
   A.card<=n->B.card<=n->C.card<=n->U.card<=k ->
   (∀p∈E,p.1∈A∧p.2∈B∧p.1+p.2∈C) ->
   ε*(n:ℝ)^2<=E.card ->
   ∃t:ℝ,t∉U∧δ*(n:ℝ)^2 <=
    (E.filter fun p=>(p.1+t,p.2)∈E∧(p.1,p.2+t)∈E).card:=by
 let r:=triangleRemovalBound (ε/9)/3
 have hr:0<r:=by unfold r;positivity
 refine⟨r^2,by positivity,fun k=>?_⟩
 obtain⟨N,hN⟩:=exists_nat_gt (k/r)
 refine⟨N,fun n hn A B C E U ha hb hc hu hE hd=>?_⟩
 have hk:(k:ℝ)<n*r:=(div_lt_iff₀ hr).mp (hN.trans_le (Nat.cast_le.mpr hn))
 have hn':0<(n:ℝ):=pos_of_mul_pos_left ((Nat.cast_nonneg k).trans_lt hk) hr.le
 by_contra! hsmall
 have hl:triangleRemovalBound (ε/9)*(n:ℝ)^3 <= ∑ t∈crnSteps A,((crnBases E t).card:ℝ):=by
  obtain⟨C',hsub,hc'⟩:=Infinite.exists_superset_card_eq C n hc
  let T:=crnIdxs A B C' E
  have he:E.card<=T.card:=by
   apply card_le_card_of_surjOn (fun q=>(q.1.val,q.2.1.val))
   rintro⟨x,y⟩ hxy
   obtain⟨hx,hy,hz⟩:=hE (x,y) hxy
   exact⟨(⟨x,hx⟩,⟨y,hy⟩,⟨x+y,hsub hz⟩),memCrnIdxs.mpr ⟨hxy,rfl⟩,rfl⟩
  have hfar:(graph T).FarFromTriangleFree (ε/9):=by
   apply farFromTriangleFree
   simp only[Fintype.card_coe,hc']
   calc
    _<=ε/9*(↑(n+n+n):ℝ)^2:=by push_cast;gcongr
    _=ε*(n:ℝ)^2:=by push_cast;ring
    _<=_:=hd.trans (Nat.cast_le.mpr he)
  calc
   _<=triangleRemovalBound (ε/9)*(Fintype.card (↥A ⊕ ↥B ⊕ ↥C'):ℝ)^3:=by
    gcongr
    simp only[Fintype.card_sum,Fintype.card_coe,hc']
    omega
   _<=((graph T).cliqueFinset 3).card:=hfar.le_card_cliqueFinset
   _<=_:=by exact_mod_cast crnEncode A B C' E
 have hu':=crnUp r hr n k A B (crnSteps A) U E ha hb hu
  (fun p hp=>⟨(hE p hp).1,(hE p hp).2.1⟩) hsmall
 apply(hl.trans hu').not_gt
 calc
  _<n*r*(n:ℝ)^2+2*r*(n:ℝ)^3:=
   (add_lt_add_left) (mul_lt_mul_of_pos_right hk (by positivity)) _
  _=_:=by unfold r;ring
end RC
end

section
open Finset
open scoped Classical
namespace RC
def forbidden(k:ℕ)(s:Fset ℕ->ℝ):Fset ℝ:=((range k).powerset ×ˢ (range k).powerset).image (fun p=>s p.1-s p.2)
def nextSum(k:ℕ)(s:Fset ℕ->ℝ)(t:ℝ)(I:Fset ℕ):ℝ:=s (I.erase k)+if k∈I then t else 0
def CrnBases(t:ℝ)(F:Fset (R2)):Fset (R2):=F.filter fun p=>(p.1+t,p.2)∈F∧(p.1,p.2+t)∈F
structure Tables(k:ℕ)(E F:Fset (R2))(s:Fset ℕ->ℝ):Prop where
 inj:∀I J,I⊆range k->J⊆range k->s I=s J->I=J
 add:∀I J,I⊆range k->J⊆range k->Disjoint I J->s (I∪J)=s I+s J
 hit:∀p∈F,∀I J,I⊆range k->J⊆range k->Disjoint I J ->
  (p.1+s I,p.2+s J)∈E
lemma Tables.extend{k:ℕ} {E F:Fset (R2)} {s:Fset ℕ->ℝ}
  (h:Tables k E F s) (t:ℝ) (ht:t ∉ forbidden k s):
  Tables (k+1) E (CrnBases t F) (nextSum k s t):=by
 have sub:∀I,I⊆range (k+1)->I.erase k⊆range k:=by
  intro I hI
  rwa[range_add_one,subset_insert_iff] at hI
 have sep (I J:Fset ℕ) (hI:I⊆range k) (hJ:J⊆range k):
   s I-s J≠t:=fun he=>ht (inImg.mpr
   ⟨(I,J),mem_product.mpr ⟨mem_powerset.mpr hI,mem_powerset.mpr hJ⟩,he⟩)
 constructor
 ·intro I J hI hJ he
  have si:=sub I hI
  have sj:=sub J hJ
  unfold nextSum at he
  split_ifs at he with hi hj hj
  ·have h':=h.inj _ _ si sj (add_right_cancel he)
   exact(insert_erase hi).symm.trans ((congrArg (insert k) h').trans (insert_erase hj))
  ·exact(sep _ _ sj si (by linarith)).elim
  ·exact(sep _ _ si sj (by linarith)).elim
  ·have h':=h.inj _ _ si sj (add_right_cancel he)
   rwa[erase_eq_of_notMem hi,erase_eq_of_notMem hj] at h'
 ·intro I J hI hJ hd
  unfold nextSum
  rw[erase_union_distrib,h.add _ _ (sub I hI) (sub J hJ)
    (hd.mono (erase_subset _ _) (erase_subset _ _))]
  by_cases hi:k∈I
  ·have hj:=disjoint_left.mp hd hi
   simp[hi,hj,add_right_comm]
  ·by_cases hj:k∈J <;> simp[hi,hj,add_assoc]
 ·intro p hp I J hI hJ hd
  obtain⟨hp0,hp1,hp2⟩:=memFilt.mp hp
  have hit:=fun q hq=>h.hit q hq _ _ (sub I hI) (sub J hJ)
   (hd.mono (erase_subset _ _) (erase_subset _ _))
  by_cases hi:k∈I
  ·have hj:=disjoint_left.mp hd hi
   simpa only[nextSum,if_pos hi,if_neg hj,add_zero,add_assoc,add_comm t] using hit _ hp1
  ·by_cases hj:k∈J
   ·simpa only[nextSum,if_neg hi,if_pos hj,add_zero,add_assoc,add_comm t] using hit _ hp2
   ·simpa only[nextSum,if_neg hi,if_neg hj,add_zero] using hit _ hp0
lemma manyTables(k:ℕ)(ε:ℝ)(hε:0<ε):
  ∃δ:ℝ,0<δ∧∃N:ℕ,∀n:ℕ,N<=n ->
  ∀(A B C:Fset ℝ)(E:Fset (R2)),A.card<=n->B.card<=n->C.card<=n ->
  (∀p∈E,p.1∈A∧p.2∈B∧p.1+p.2∈C)->ε*(n:ℝ)^2<=E.card ->
  ∃F⊆E,∃s:Fset ℕ->ℝ,Tables k E F s∧δ*(n:ℝ)^2<=F.card:=by
 induction k with
 | zero =>
  refine⟨ε,hε,0,fun n _ A B C E _ _ _ _ hd=>⟨E,Subset.rfl,fun _=>0,?_,hd⟩⟩
  constructor
  ·intro I J hI hJ _
   simp at hI hJ
   exact hI.trans hJ.symm
  ·simp
  ·intro p hp _ _ _ _ _
   simpa using hp
 | succ k ih =>
  let⟨δ,hδ,N,hind⟩:=ih
  let⟨γ,hγ,hc⟩:=manyCorners δ hδ
  let⟨M,hM⟩:=hc (2^k*2^k)
  refine⟨γ,hγ,max M N,fun n hn A B C E hA hB hC hE hd=>?_⟩
  let⟨F,sub,s,tab,hf⟩:=hind n (le_of_max_le_right hn) A B C E hA hB hC hE hd
  let⟨t,ht,hsize⟩:=hM n (le_of_max_le_left hn) A B C F (forbidden k s)
   hA hB hC (by
    apply card_image_le.trans
    simp) (fun p h=>hE p (sub h)) hf
  exact⟨_,(filter_subset _ F).trans sub,_,tab.extend t ht,hsize⟩
end RC
end

section
open Finset EuclideanGeometry
open scoped Classical
namespace RC
def Cls(k:ℕ):Set (Fset ℕ×Fset ℕ):={p | p.1⊆range k∧p.2⊆range k∧Disjoint p.1 p.2}
structure PhysTable(k:ℕ) where
 a:Fset ℕ->E2
 b:Fset ℕ->E2
 c:Fset ℕ->E2
 z:Fset ℕ × Fset ℕ->E2
 ia:Set.InjOn a {I | I⊆range k}
 ib:Set.InjOn b {I | I⊆range k}
 ic:Set.InjOn c {I | I⊆range k}
 iz:Set.InjOn z (Cls k)
 sep:∀I J,I⊆range k->J⊆range k->a I≠b J∧a I≠c J∧b I≠c J
 incidence:∀p∈Cls k,
  dist (a p.1) (z p)=1∧dist (b p.2) (z p)=1∧dist (c (p.1∪p.2)) (z p)=1
structure MkAdd where
 A:Fset ℝ
 B:Fset ℝ
 C:Fset ℝ
 E:Fset (R2)
 sites:∀p∈E,p.1∈A∧p.2∈B∧p.1+p.2∈C
 a:ℝ->E2
 b:ℝ->E2
 c:ℝ->E2
 z:R2->E2
 ia:Set.InjOn a A
 ib:Set.InjOn b B
 ic:Set.InjOn c C
 iz:Set.InjOn z E
 ab:∀x∈A,∀y∈B,a x≠b y
 ac:∀x∈A,∀y∈C,a x≠c y
 bc:∀x∈B,∀y∈C,b x≠c y
 incidence:∀p∈E,
  dist (a p.1) (z p)=1∧dist (b p.2) (z p)=1∧dist (c (p.1+p.2)) (z p)=1
set_option maxHeartbeats 600000 in
def MkAdd.toTable(M:MkAdd) {k:ℕ} {F:Fset (R2)}
  {s:Fset ℕ->ℝ} (tab:Tables k M.E F s) (p:R2) (hp:p∈F):
  PhysTable k:=by
 let u:=fun I=>p.1+s I
 let v:=fun J=>p.2+s J
 let w:=fun K=>p.1+p.2+s K
 have hadd (I J:Fset ℕ) (hI:I⊆range k) (hJ:J⊆range k) (hd:Disjoint I J):
   w (I∪J)=u I+v J:=by
  unfold w u v
  rw[tab.add I J hI hJ hd]
  ring
 have hit {q:Fset ℕ × Fset ℕ} (hq:q∈Cls k):(u q.1,v q.2)∈M.E:=
  tab.hit p hp q.1 q.2 hq.1 hq.2.1 hq.2.2
 have hu {I:Fset ℕ} (hI:I⊆range k):u I∈M.A:=
  (M.sites _ (tab.hit p hp I ∅ hI (empty_subset _) (by simp))).1
 have hv {J:Fset ℕ} (hJ:J⊆range k):v J∈M.B:=
  (M.sites _ (tab.hit p hp ∅ J (empty_subset _) hJ (by simp))).2.1
 have hw {I:Fset ℕ} (hI:I⊆range k):w I∈M.C:=by
  have e:=hadd I ∅ hI (empty_subset _) (by simp)
  rw[union_empty] at e
  rw[e]
  exact(M.sites _ (tab.hit p hp I ∅ hI (empty_subset _) (by simp))).2.2
 refine⟨M.a∘u,M.b∘v,M.c∘w,fun q=>M.z (u q.1,v q.2),?_,?_,?_,?_,?_,?_⟩
 ·exact fun I hI J hJ e=>tab.inj I J hI hJ (add_left_cancel (M.ia (hu hI) (hu hJ) e))
 ·exact fun I hI J hJ e=>tab.inj I J hI hJ (add_left_cancel (M.ib (hv hI) (hv hJ) e))
 ·exact fun I hI J hJ e=>tab.inj I J hI hJ (add_left_cancel (M.ic (hw hI) (hw hJ) e))
 ·intro x hx y hy e
  obtain⟨e₁,e₂⟩:=Prod.mk.inj (M.iz (hit hx) (hit hy) e)
  exact Prod.ext (tab.inj _ _ hx.1 hy.1 (add_left_cancel e₁))
   (tab.inj _ _ hx.2.1 hy.2.1 (add_left_cancel e₂))
 ·exact fun I J hI hJ=>⟨M.ab _ (hu hI) _ (hv hJ),M.ac _ (hu hI) _ (hw hJ),
   M.bc _ (hv hI) _ (hw hJ)⟩
 ·intro q hq
  simp only[Function.comp_apply,hadd q.1 q.2 hq.1 hq.2.1 hq.2.2]
  exact M.incidence (u q.1,v q.2) (hit hq)
end RC
end

section
open EuclideanGeometry Filter Asymptotics
open scoped Classical
namespace RC
section
structure Fam where
 pts:Fset E2
 ctrs:Fset E2
 a:E2->E2
 b:E2->E2
 c:E2->E2
 valid:∀x∈ctrs,a x∈pts∧b x∈pts∧c x∈pts ∧
  a x≠b x∧a x≠c x∧b x≠c x ∧
  dist (a x) x=1∧dist (b x) x=1∧dist (c x) x=1
lemma comBd{p q:E2} (hne:p≠q) (r:ℝ) (T:Fset E2):
  (T.filter fun x=>dist x p=r∧dist x q=r).card<=2:=by
 by_contra! h
 let⟨x,hx,y,hy,z,hz,hxy,hxz,hyz⟩:=Finset.two_lt_card.mp h
 simp only[memFilt] at hx hy hz
 exact(eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (by simp) hne hxy
  hx.2.1 hy.2.1 hz.2.1 hx.2.2 hy.2.2 hz.2.2).elim
  (fun h=>hxz h.symm) (fun h=>hyz h.symm)
lemma comFin{p q:E2}(hne:p≠q)(r:ℝ):
  {x:E2 | dist x p=r∧dist x q=r}.Finite:=by
 by_contra hinf
 obtain⟨t,hsub,hcard⟩:=(Set.not_finite.mp hinf).exists_subset_card_eq 3
 have ht:=comBd hne r t
 have ha:∀x∈t,dist x p=r∧dist x q=r:=fun _ hx=>hsub hx
 rw[Finset.filter_true_of_mem ha,hcard] at ht
 omega
lemma richFin(P:Fset E2):
  {x:E2 | 3<=(P.filter (fun p=>dist p x=1)).card}.Finite:=by
 apply Set.Finite.subset (Set.Finite.biUnion P.offDiag.finite_toSet
  (fun t ht=>comFin (Finset.mem_offDiag.mp ht).2.2 1))
 intro x hx
 change 3<=(P.filter (fun p=>dist p x=1)).card at hx
 obtain⟨p,hp,q,hq,_,_,hpq,_,_⟩:=Finset.two_lt_card.mp hx
 simp at hp hq
 refine Set.mem_iUnion₂.mpr ⟨(p,q),Finset.mem_offDiag.mpr ⟨hp.1,hq.1,hpq⟩,?_⟩
 exact⟨(dist_comm x p).trans hp.2,(dist_comm x q).trans hq.2⟩
lemma extract(P:Fset E2):
  ∃F:Fam,F.pts=P∧Erdos104.unitCircleCount P<=F.ctrs.card:=by
 let T:=(richFin P).toFinset
 have hT (x:E2):x∈T↔3<=(P.filter (fun p=>dist p x=1)).card:=by
  simp[T]
 have haux:∀x:E2,∃a b c:E2,x∈T->a∈P∧b∈P∧c∈P ∧
   a≠b∧a≠c∧b≠c∧dist a x=1∧dist b x=1∧dist c x=1:=by
  intro x
  by_cases h:x∈T
  ·obtain⟨a,ha,b,hb,c,hc,hab,hac,hbc⟩:=Finset.two_lt_card.mp ((hT x).mp h)
   simp at ha hb hc
   exact⟨a,b,c,fun _=>⟨ha.1,hb.1,hc.1,hab,hac,hbc,ha.2,hb.2,hc.2⟩⟩
  ·exact⟨x,x,x,fun hx=>(h hx).elim⟩
 choose a b c h using haux
 refine⟨⟨P,T,a,b,c,h⟩,rfl,?_⟩
 change Erdos104.unitCircleCount P<=T.card
 unfold Erdos104.unitCircleCount
 rw[←Set.ncard_coe_finset T]
 apply Set.ncard_le_ncard_of_injOn Sphere.center
 ·rintro s ⟨hr,h3⟩
  apply(hT s.center).mpr
  have heq:{p∈(P:Set E2) | p∈s}=↑(P.filter (fun p=>dist p s.center=1)):=by
   ext p
   simp[mem_sphere,hr]
  rwa[heq,Set.ncard_coe_finset] at h3
 ·rintro s ⟨hs,_⟩ t ⟨ht,_⟩ hst
  exact Sphere.ext hst (hs.trans ht.symm)
lemma ofSparse(sparse:∀ε:ℝ,0<ε->∃N:ℕ,∀F:Fam,N<=F.pts.card ->
  (F.ctrs.card:ℝ)<=ε*(F.pts.card:ℝ)^2):
  ((fun n : ℕ => (Erdos104.maxUnitCircleCount n : ℝ)) =o[Filter.atTop] (fun n : ℕ => (n : ℝ) ^ 2)):=by
 apply IsLittleO.of_bound
 intro ε hε
 obtain⟨N,hN⟩:=sparse ε hε
 filter_upwards[evGe N] with n hn
 rw[Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_of_nonneg (sqNN _)]
 exact(Nat.cast_le.mpr (by
  unfold Erdos104.maxUnitCircleCount
  apply csSup_le'
  rintro k ⟨P,hP,rfl⟩
  obtain⟨F,rfl,hcount⟩:=extract P
  subst n
  exact hcount.trans (Nat.le_floor (hN F hn)))).trans (Nat.floor_le (by positivity))
end
def nbr(P:Fset E2)(r:ℝ)(x:E2):Fset E2:=P.filter (fun y=>dist x y=r)
lemma degSq(P X:Fset E2)(r:ℝ):
  (∑ x∈X,(nbr P r x).card^2)<=2*P.card^2+X.card*P.card:=by
 let V:=fun t:E2×E2=>X.filter (fun x=>dist x t.1=r∧dist x t.2=r)
 have hc:∑ x∈X,(nbr P r x).offDiag.card=∑ t∈P.offDiag,(V t).card:=by
  unfold V
  simp only[Finset.card_filter]
  rw[Finset.sum_comm]
  refine sumExt rfl fun x _=>?_
  rw[←Finset.card_filter]
  congr 1
  ext t
  simp only[nbr,Finset.mem_offDiag,memFilt]
  tauto
 have hoff:∑ x∈X,(nbr P r x).offDiag.card<=2*P.card^2:=by
  rw[hc]
  calc
   _<=∑ _∈P.offDiag,2:=sumLe fun t ht =>
    comBd (Finset.mem_offDiag.mp ht).2.2 _ _
   _<=_:=by
    simp only[Finset.sum_const,smEqMul,Finset.offDiag_card,pow_two]
    omega
 calc
  _<=∑ x∈X,((nbr P r x).offDiag.card+P.card):=by
   refine sumLe fun x _=>?_
   have hl:(nbr P r x).card<=P.card:=cardLe (Finset.filter_subset _ P)
   rw[Finset.offDiag_card,pow_two]
   omega
  _<=_:=by simpa[Finset.sum_add_distrib] using Nat.add_le_add_right hoff (X.card*P.card)
def opposite(P:Fset E2)(x:E2):Prop:=∃p∈P,∃q∈P,dist p q=2∧dist p x=1∧dist q x=1
lemma badBd(P T:Fset E2):
  (T.filter (opposite P)).card^2<=12*P.card^3:=by
 let C:=fun p q:E2=>T.filter (fun x=>dist x p=1∧dist x q=1)
 have hs:T.filter (opposite P)⊆P.biUnion (fun p=>(nbr P 2 p).biUnion (C p)):=by
  intro x hx
  obtain⟨hx,p,hp,q,hq,hpq,hpx,hqx⟩:=memFilt.mp hx
  exact Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_biUnion.mpr ⟨q,
   memFilt.mpr ⟨hq,hpq⟩,memFilt.mpr
    ⟨hx,(dist_comm _ _).trans hpx,(dist_comm _ _).trans hqx⟩⟩⟩
 have hc:(T.filter (opposite P)).card<=2*∑ p∈P,(nbr P 2 p).card:=by
  apply(cardLe hs).trans
  apply Finset.card_biUnion_le.trans
  rw[Finset.mul_sum]
  refine sumLe fun p _=>Finset.card_biUnion_le.trans ?_
  rw[mul_comm,←smEqMul,←Finset.sum_const]
  apply sumLe
  intro q hq
  have hpq:dist p q=2:=(memFilt.mp hq).2
  exact comBd (by intro h;rw[h,dist_self] at hpq;norm_num at hpq) _ _
 apply(Nat.pow_le_pow_left hc 2).trans
 rw[mul_pow]
 exact(Nat.mul_le_mul_left _ ((by
  have h:=Finset.sum_mul_sq_le_sq_mul_sq P (fun _=>1) (fun x=>(nbr P 2 x).card)
  simp only[one_pow,one_mul,Finset.sum_const,smEqMul,mul_one] at h
  exact h.trans ((Nat.mul_le_mul_left P.card (degSq P P 2)).trans (by ring_nf;exact le_rfl))))).trans (by ring_nf;exact le_rfl)
def Fam.keep(F:Fam)(S:E2 ->Prop)[DecidablePred S]:Fam :=
  { F with ctrs := F.ctrs.filter S
           valid := fun x hx=>F.valid x (memFilt.mp hx).1 }
def Fam.clean(F:Fam):Prop:=∀x∈F.ctrs,¬opposite F.pts x
lemma largeClean(ε:ℝ) (hε:0<ε):
  ∃N:ℕ,∀F:Fam,N<=F.pts.card ->
  ∃G:Fam,G.pts=F.pts∧G.clean ∧
   (F.ctrs.card:ℝ)<=G.ctrs.card+ε*(F.pts.card:ℝ)^2:=by
 let⟨N,hN⟩:=exists_nat_gt (12/ε^2)
 refine⟨N,fun F hF=>?_⟩
 let G:=F.keep (fun x=>¬opposite F.pts x)
 refine⟨G,rfl,fun _ hx=>(memFilt.mp hx).2,?_⟩
 let B:=F.ctrs.filter (opposite F.pts)
 have hsmall:(B.card:ℝ)<=ε*(F.pts.card:ℝ)^2:=
  le_of_sq_le_sq (by
   calc
    _<=12*(F.pts.card:ℝ)^3:=by exact_mod_cast badBd F.pts F.ctrs
    _<=_:=(mulLeR ((div_le_iff₀ (sq_pos_of_pos hε)).mp (hN.le.trans (Nat.cast_le.mpr hF))) (by positivity:0<=(F.pts.card:ℝ)^3)).trans
     (by ring_nf;exact le_rfl)) (by positivity)
 have hcard:(B.card:ℝ)+G.ctrs.card=F.ctrs.card:=by
  exact_mod_cast Finset.card_filter_add_card_filter_not (s:=F.ctrs) (opposite F.pts)
 linarith
lemma ofCleanSparse(sparse:∀ε:ℝ,0<ε->∃N:ℕ,∀F:Fam,N<=F.pts.card ->
  F.clean->(F.ctrs.card:ℝ)<=ε*(F.pts.card:ℝ)^2):
  ((fun n : ℕ => (Erdos104.maxUnitCircleCount n : ℝ)) =o[Filter.atTop] (fun n : ℕ => (n : ℝ) ^ 2)):=by
 apply ofSparse
 intro ε hε
 let⟨N,hN⟩:=sparse _ (half_pos hε)
 let⟨M,hM⟩:=largeClean _ (half_pos hε)
 refine⟨max N M,fun F hF=>?_⟩
 let⟨G,heq,hc,h⟩:=hM F (le_of_max_le_right hF)
 have hg:=hN G (heq ▸ le_of_max_le_left hF) hc
 rw[heq] at hg
 linarith
end RC
end

section
open Finset EuclideanGeometry
open scoped Classical
namespace RC
section
def AddSparse:Prop:=∀ε:ℝ,0<ε->∃N:ℕ,∀n:ℕ,N<=n->∀M:MkAdd,
  M.A.card<=n->M.B.card<=n->M.C.card<=n->(M.E.card:ℝ)<ε*(n:ℝ)^2
def Fam.sepd(F:Fam):Prop:=∀z∈F.ctrs,∀w∈F.ctrs,
  F.a z≠F.b w∧F.a z≠F.c w∧F.b z≠F.c w
def Fam.roleFiber(F:Fam)(ℓ:E2->ℤ)(f:E2->E2)(i:ℤ):Fset E2:=(F.ctrs.image f).filter fun p=>ℓ p=i
def Fam.boxSize(F:Fam)(ℓ:E2->ℤ)(i j:ℤ):ℕ:=max (F.roleFiber ℓ F.a i).card
  (max (F.roleFiber ℓ F.b j).card (F.roleFiber ℓ F.c (i+j)).card)
def Fam.boxCtrs(F:Fam)(ℓ:E2->ℤ)(i j:ℤ):Fset E2:=F.ctrs.filter fun z=>(ℓ (F.a z),ℓ (F.b z))=(i,j)
lemma roleCards{F:Fam}{S:Fset E2}{n:ℕ}
  (hs:S⊆F.ctrs)(hn:F.pts.card<=n):
  (S.image F.a).card<=n∧(S.image F.b).card<=n∧(S.image F.c).card<=n:=by
 refine⟨(cardLe ?_).trans hn,(cardLe ?_).trans hn,(cardLe ?_).trans hn⟩
 ·intro p hp
  obtain⟨z,hz,rfl⟩:=inImg.mp hp
  exact(F.valid z (hs hz)).1
 ·intro p hp
  obtain⟨z,hz,rfl⟩:=inImg.mp hp
  exact(F.valid z (hs hz)).2.1
 ·intro p hp
  obtain⟨z,hz,rfl⟩:=inImg.mp hp
  exact(F.valid z (hs hz)).2.2.1
lemma pullbackMem{α β:Type}[Nonempty α][DecidableEq β]{f:α->β}
  {S:Fset α}{x:β}(hx:x∈S.image f):Function.invFunOn f (↑S:Set α) x∈S:=Function.invFunOn_mem (inImg.mp hx)
lemma markingOfInj {F:Fam} {S:Fset E2} {n:ℕ}
  (hs:S⊆F.ctrs) (hn:F.pts.card<=n) (hsep:F.sepd)
  (u:E2->ℝ) (hadd:∀ z∈S,u (F.a z)+u (F.b z)=u (F.c z))
  (ha:Set.InjOn u (S.image F.a)) (hb:Set.InjOn u (S.image F.b))
  (hc:Set.InjOn u (S.image F.c)) :
  ∃ M:MkAdd,M.A.card<=n∧M.B.card<=n∧M.C.card<=n ∧
   S.card<=2*M.E.card:=by
 let A:=S.image F.a
 let B:=S.image F.b
 let C:=S.image F.c
 let pair:=fun z=>(u (F.a z),u (F.b z))
 let a:=Function.invFunOn u (↑A:Set E2)
 let b:=Function.invFunOn u (↑B:Set E2)
 let c:=Function.invFunOn u (↑C:Set E2)
 let z:=Function.invFunOn pair (↑S:Set E2)
 have he (w:E2) (hw:w∈S) :
   a (pair w).1=F.a w∧b (pair w).2=F.b w ∧
   c ((pair w).1+(pair w).2)=F.c w:=by
  refine ⟨ha.leftInvOn_invFunOn (inImgOf _ hw),
   hb.leftInvOn_invFunOn (inImgOf _ hw),?_⟩
  change c (u (F.a w)+u (F.b w))=F.c w
  rw [hadd w hw]
  exact hc.leftInvOn_invFunOn (inImgOf _ hw)
 have hab (x:ℝ) (hx:x∈A.image u) (y:ℝ) (hy:y∈B.image u):a x≠b y:=by
  obtain ⟨w,hw,hw'⟩:=inImg.mp (show a x∈A from pullbackMem hx)
  obtain ⟨v,hv,hv'⟩:=inImg.mp (show b y∈B from pullbackMem hy)
  rw [← hw',← hv']
  exact (hsep w (hs hw) v (hs hv)).1
 have ht:S.card<=2*(S.image pair).card:=by
  apply card_le_mul_card_image_of_maps_to (f:=pair) (fun _ hw=>inImgOf pair hw)
  intro p hp
  obtain ⟨w,hw,rfl⟩:=inImg.mp hp
  have hne:=hab _ (inImgOf u (inImgOf F.a hw))
   _ (inImgOf u (inImgOf F.b hw))
  apply le_trans _ (comBd hne 1 S)
  apply cardLe
  intro v hv
  obtain ⟨hv,hvw⟩:=memFilt.mp hv
  obtain ⟨h₁,h₂,_⟩:=he v hv
  rw [hvw] at h₁ h₂
  obtain ⟨_,_,_,_,_,_,h₃,h₄,_⟩:=F.valid v (hs hv)
  refine memFilt.mpr ⟨hv,?_,?_⟩
  ·exact (dist_comm _ _).trans ((congrArg (dist · v) h₁).trans h₃)
  ·exact (dist_comm _ _).trans ((congrArg (dist · v) h₂).trans h₄)
 obtain ⟨hA,hB,hC⟩:=roleCards hs hn
 refine ⟨⟨A.image u,B.image u,C.image u,S.image pair,?_,a,b,c,z,
  ?_,?_,?_,?_,hab,?_,?_,?_⟩,
  card_image_le.trans hA,card_image_le.trans hB,card_image_le.trans hC,ht⟩
 ·intro p hp
  obtain ⟨w,hw,rfl⟩:=inImg.mp hp
  exact ⟨inImgOf u (inImgOf F.a hw),
   inImgOf u (inImgOf F.b hw),
   inImg.mpr ⟨F.c w,inImgOf _ hw,(hadd w hw).symm⟩⟩
 ·rw [coe_image];exact Function.invFunOn_injOn_image _ _
 ·rw [coe_image];exact Function.invFunOn_injOn_image _ _
 ·rw [coe_image];exact Function.invFunOn_injOn_image _ _
 ·rw [coe_image];exact Function.invFunOn_injOn_image _ _
 ·intro x hx y hy
  obtain ⟨w,hw,hw'⟩:=inImg.mp (show a x∈A from pullbackMem hx)
  obtain ⟨v,hv,hv'⟩:=inImg.mp (show c y∈C from pullbackMem hy)
  rw [← hw',← hv']
  exact (hsep w (hs hw) v (hs hv)).2.1
 ·intro x hx y hy
  obtain ⟨w,hw,hw'⟩:=inImg.mp (show b x∈B from pullbackMem hx)
  obtain ⟨v,hv,hv'⟩:=inImg.mp (show c y∈C from pullbackMem hy)
  rw [← hw',← hv']
  exact (hsep w (hs hw) v (hs hv)).2.2
 ·intro p hp
  have hz:z p∈S:=pullbackMem hp
  have hpair:pair (z p)=p:=Function.invFunOn_eq (inImg.mp hp)
  obtain ⟨h₁,h₂,h₃⟩:=he (z p) hz
  rw [hpair] at h₁ h₂ h₃
  rw [h₁,h₂,h₃]
  exact (F.valid (z p) (hs hz)).2.2.2.2.2.2
def fiberRank(P:Fset E2)(p:E2):ℕ:=if h:p∈P then (P.equivFin ⟨p,h⟩).val else 0
lemma fiberRankLt{P:Fset E2}{p:E2}(hp:p∈P):
  fiberRank P p<P.card:=by
 rw[fiberRank,dif_pos hp]
 exact Fin.isLt _
lemma fiberRankInj{P:Fset E2}{p q:E2}(hp:p∈P)(hq:q∈P)
  (h:fiberRank P p=fiberRank P q):p=q:=by
 rw[fiberRank,dif_pos hp,fiberRank,dif_pos hq] at h
 exact congrArg Subtype.val (P.equivFin.injective (Fin.ext h))
def roleRank(F:Fam) (ℓ:E2->ℤ) (f:E2->E2) (z:E2):ℕ:=
 fiberRank (F.roleFiber ℓ f (ℓ (f z))) (f z)
lemma roleRankLt(F:Fam)(ℓ:E2->ℤ)(f:E2->E2){z:E2}
  (hz:z∈F.ctrs):roleRank F ℓ f z<(F.roleFiber ℓ f (ℓ (f z))).card:=fiberRankLt (memFilt.mpr ⟨inImgOf f hz,rfl⟩)
lemma injOnOfRank{F:Fam} {T:Fset E2}
  (ℓ:E2->ℤ) (f:E2->E2) (ht:T⊆F.ctrs) (k:ℕ)
  (hr:∀z∈T,roleRank F ℓ f z=k):
  Set.InjOn (fun p=>(ℓ p:ℝ)) (T.image f):=by
 intro p hp q hq h
 obtain⟨x,hx,rfl⟩:=inImg.mp hp
 obtain⟨y,hy,rfl⟩:=inImg.mp hq
 change(ℓ (f x):ℝ)=ℓ (f y) at h
 have he:ℓ (f x)=ℓ (f y):=Int.cast_injective h
 have he':=(hr x hx).trans (hr y hy).symm
 unfold roleRank at he'
 rw[he] at he'
 have hq:f y∈F.roleFiber ℓ f (ℓ (f y)):=memFilt.mpr ⟨inImgOf f (ht hy),rfl⟩
 exact fiberRankInj (memFilt.mpr ⟨inImgOf f (ht hx),he⟩) hq he'
def boxRanks(F:Fam)(ℓ:E2->ℤ)(z:E2):ℕ×ℕ×ℕ:=(roleRank F ℓ F.a z,roleRank F ℓ F.b z,roleRank F ℓ F.c z)
def smallCtrs(F:Fam) (ℓ:E2->ℤ) (K:ℕ):Fset E2:=
 F.ctrs.filter fun z=>F.boxSize ℓ (ℓ (F.a z)) (ℓ (F.b z))<=K
lemma smallSparse(sparse:AddSparse) (δ:ℝ) (hδ:0<δ) (K:ℕ):
  ∃N:ℕ,∀n:ℕ,N<=n->∀(F:Fam) (ℓ:E2->ℤ),
   F.pts.card<=n->F.sepd ->
   (∀z∈F.ctrs,ℓ (F.a z)+ℓ (F.b z)=ℓ (F.c z)) ->
   ((smallCtrs F ℓ K).card:ℝ)<=δ*(n:ℝ)^2:=by
 let R:=range K ×ˢ range K ×ˢ range K
 let η:=δ/(2*((R.card:ℝ)+1))
 have hη:0<η:=by unfold η;positivity
 obtain⟨N,hN⟩:=sparse η hη
 refine⟨N,fun n hn F ℓ hp hsep hadd=>?_⟩
 let S:=smallCtrs F ℓ K
 let T:=fun r=>S.filter fun z=>boxRanks F ℓ z=r
 have ht (r:ℕ × ℕ × ℕ):((T r).card:ℝ)<=2*(η*(n:ℝ)^2):=by
  have hs:T r⊆F.ctrs:=
   (filter_subset _ S).trans (filter_subset _ F.ctrs)
  have hr (z:E2) (hz:z∈T r):boxRanks F ℓ z=r:=(memFilt.mp hz).2
  have ha:=injOnOfRank ℓ F.a hs r.1 fun z hz=>congrArg Prod.fst (hr z hz)
  have hb:=injOnOfRank ℓ F.b hs r.2.1 fun z hz=>congrArg (fun q=>q.2.1) (hr z hz)
  have hc:=injOnOfRank ℓ F.c hs r.2.2 fun z hz=>congrArg (fun q=>q.2.2) (hr z hz)
  obtain⟨M,hA,hB,hC,hcard⟩:=markingOfInj hs hp hsep (fun p=>(ℓ p:ℝ))
   (fun z hz=>by exact_mod_cast hadd z (hs hz)) ha hb hc
  exact(show((T r).card:ℝ)<=2*M.E.card by exact_mod_cast hcard).trans
   (mulLeL (hN n hn M hA hB hC).le (by norm_num))
 have hcount:S.card=∑ r∈R,(T r).card:=card_eq_sum_card_fiberwise ((by
  intro z hz
  obtain⟨hz,hk⟩:=memFilt.mp hz
  rw[Fam.boxSize,hadd z hz,max_le_iff,max_le_iff] at hk
  exact mem_product.mpr ⟨mem_range.mpr ((roleRankLt F ℓ _ hz).trans_le hk.1),
   mem_product.mpr ⟨mem_range.mpr ((roleRankLt F ℓ _ hz).trans_le hk.2.1),
    mem_range.mpr ((roleRankLt F ℓ _ hz).trans_le hk.2.2)⟩⟩))
 have hc:(R.card:ℝ)*(2*η)<=δ:=by
  calc
   _<=((R.card:ℝ)+1)*(2*η):=by gcongr;linarith
   _=_:=by unfold η;field_simp
 calc
  _=∑ r∈R,((T r).card:ℝ):=by exact_mod_cast hcount
  _<=∑ _∈R,2*(η*(n:ℝ)^2):=sumLe fun r _=>ht r
  _=(R.card:ℝ)*(2*η)*(n:ℝ)^2:=by rw[sum_const,nsmul_eq_mul];ring
  _<=_:=mulLeR hc (sqNN _)
lemma roleMass{F:Fam}{f:E2->E2}{n:ℕ}(ℓ:E2->ℤ)
  (I:Fset ℤ)(hf:(F.ctrs.image f).card<=n):
  ∑ i∈I,((F.roleFiber ℓ f i).card:ℝ)<=n:=by
 exact_mod_cast (by
  unfold Fam.roleFiber
  rw[sum_card_fiberwise_eq_card_filter]
  exact(cardLe (filter_subset _ _)).trans hf)
lemma pairMass{F:Fam} {f g:E2->E2} {n:ℕ} (ℓ:E2->ℤ)
  (D:Fset (ℤ × ℤ)) (u v:ℤ × ℤ->ℤ)
  (hinj:Inj fun p=>(u p,v p))
  (hf:(F.ctrs.image f).card<=n) (hg:(F.ctrs.image g).card<=n):
  ∑ p∈D,((F.roleFiber ℓ f (u p)).card:ℝ)*(F.roleFiber ℓ g (v p)).card <=
  (n:ℝ)^2:=by
 let a:=fun i=>((F.roleFiber ℓ f i).card:ℝ)
 let b:=fun j=>((F.roleFiber ℓ g j).card:ℝ)
 calc
  _=∑ q∈D.image (fun p=>(u p,v p)),a q.1*b q.2:=(sum_image hinj.injOn).symm
  _<=∑ q∈D.image u ×ˢ D.image v,a q.1*b q.2:=
   sum_le_sum_of_subset_of_nonneg (by
    intro q hq
    obtain⟨p,hp,rfl⟩:=inImg.mp hq
    exact mem_product.mpr ⟨inImgOf u hp,inImgOf v hp⟩) (fun _ _ _=>by unfold a b;positivity)
  _=(∑ i∈D.image u,a i)*(∑ j∈D.image v,b j):=by
   rw[sum_product,sum_mul]
   simp[mul_sum]
  _<=_:=by
   rw[sq]
   exact mul_le_mul (roleMass ℓ _ hf) (roleMass ℓ _ hg)
    (by unfold b;positivity) (by positivity)
lemma pairCap(S A B:Fset E2)(f g:E2->E2)
  (h:∀z∈S,f z∈A∧g z∈B∧f z≠g z∧dist (f z) z=1∧dist (g z) z=1):
  (S.card:ℝ)<=2*(A.card:ℝ)*B.card:=by
 have ht:S.card<=2*(A ×ˢ B).card:=by
  apply card_le_mul_card_image_of_maps_to (f:=fun z=>(f z,g z))
   (fun z hz=>mem_product.mpr ⟨(h z hz).1,(h z hz).2.1⟩)
  rintro⟨x,y⟩ _
  by_cases hxy:x=y
  ·have he:(S.filter fun z=>(f z,g z)=(x,y))=∅:=by
    apply eq_empty_of_forall_notMem
    intro z hz
    let⟨hz,e⟩:=memFilt.mp hz
    let⟨e₁,e₂⟩:=Prod.mk.inj e
    exact(h z hz).2.2.1 (e₁.trans (hxy.trans e₂.symm))
   rw[he];simp
  ·apply le_trans _ (comBd hxy 1 S)
   apply cardLe
   intro z hz
   let⟨hs,e⟩:=memFilt.mp hz
   let⟨rfl,rfl⟩:=Prod.mk.inj e
   let⟨_,_,_,hx,hy⟩:=h z hs
   exact memFilt.mpr ⟨hs,(dist_comm _ _).trans hx,(dist_comm _ _).trans hy⟩
 rw[card_product,←mul_assoc] at ht
 exact_mod_cast ht
lemma boxWtCore{a b c e r:ℝ} (ha:0<=a) (hb:0<=b) (hc:0<=c)
  (hr:0<r) (he:e<=2*a*b) (hs:e<=r^2*c^2):
  e<=2*r*(a*b+a*c+b*c):=by
 rcases le_total a (r*c) with h | h
 ·calc
   _<=2*(r*c)*b:=he.trans (by gcongr)
   _=2*r*(b*c):=by ring
   _<=_:=mulLeL (leAddNNL (by positivity)) (by positivity)
 ·calc
   _<=r*c*(r*c):=hs.trans (by ring_nf;exact le_rfl)
   _<=r*c*a:=by gcongr
   _=r*(a*c):=by ring
   _<=_:=by
    apply mul_le_mul _ _ (by positivity) (by positivity)
    ·linarith
    ·linarith[mulNN ha hb,mulNN hb hc]
lemma boxWt{a b c e r:ℝ}(ha:0<=a)(hb:0<=b)(hc:0<=c)
  (hr:0<r)(hab:e<=2*a*b)(hac:e<=2*a*c)(hbc:e<=2*b*c)
  (hs:e<=r^2*(max a (max b c))^2):
  e<=2*r*(a*b+a*c+b*c):=by
 rcases max_choice a (max b c) with h | h <;> rw[h] at hs
 ·apply(boxWtCore hb hc ha hr hbc hs).trans
  ring_nf
  exact le_rfl
 rcases max_choice b c with h' | h' <;> rw[h'] at hs
 ·apply(boxWtCore ha hc hb hr hac hs).trans
  ring_nf
  exact le_rfl
 ·exact boxWtCore ha hb hc hr hab hs
lemma boxBd{F:Fam} {ℓ:E2->ℤ} {r:ℝ} (hr:0<r)
  (hadd:∀z∈F.ctrs,ℓ (F.a z)+ℓ (F.b z)=ℓ (F.c z))
  (i j:ℤ) (hs:((F.boxCtrs ℓ i j).card:ℝ)<=r^2*(F.boxSize ℓ i j:ℝ)^2):
  let a:=((F.roleFiber ℓ F.a i).card:ℝ)
  let b:=((F.roleFiber ℓ F.b j).card:ℝ)
  let c:=((F.roleFiber ℓ F.c (i+j)).card:ℝ)
  ((F.boxCtrs ℓ i j).card:ℝ)<=2*r*(a*b+a*c+b*c):=by
 let A:=F.roleFiber ℓ F.a i
 let B:=F.roleFiber ℓ F.b j
 let C:=F.roleFiber ℓ F.c (i+j)
 let S:=F.boxCtrs ℓ i j
 have hm (z:E2) (hz:z∈S):z∈F.ctrs∧F.a z∈A∧F.b z∈B∧F.c z∈C:=by
  let⟨hz,e⟩:=memFilt.mp hz
  let⟨hi,hj⟩:=Prod.mk.inj e
  exact⟨hz,memFilt.mpr ⟨inImgOf _ hz,hi⟩,
   memFilt.mpr ⟨inImgOf _ hz,hj⟩,memFilt.mpr ⟨inImgOf _ hz,(by rw[←hadd z hz,hi,hj])⟩⟩
 apply boxWt (by positivity) (by positivity) (by positivity) hr
 ·apply pairCap S A B F.a F.b
  intro z hz
  let⟨hx,ha,hb,_⟩:=hm z hz
  let⟨_,_,_,hab,_,_,h₁,h₂,_⟩:=F.valid z hx
  exact⟨ha,hb,hab,h₁,h₂⟩
 ·apply pairCap S A C F.a F.c
  intro z hz
  let⟨hx,ha,_,hc⟩:=hm z hz
  let⟨_,_,_,_,hac,_,h₁,_,h₃⟩:=F.valid z hx
  exact⟨ha,hc,hac,h₁,h₃⟩
 ·apply pairCap S B C F.b F.c
  intro z hz
  let⟨hx,_,hb,hc⟩:=hm z hz
  let⟨_,_,_,_,_,hbc,_,h₂,h₃⟩:=F.valid z hx
  exact⟨hb,hc,hbc,h₂,h₃⟩
 ·simpa only[Fam.boxSize,Nat.cast_max] using hs
lemma dnsBox(sparse:AddSparse)(δ:ℝ)(hδ:0<δ):
  ∃ε:ℝ,0<ε∧∀K:ℕ,∃N:ℕ,∀n:ℕ,N<=n ->
   ∀(F:Fam)(ℓ:E2->ℤ),F.pts.card<=n->F.sepd ->
   (∀z∈F.ctrs,ℓ (F.a z)+ℓ (F.b z)=ℓ (F.c z)) ->
   δ*(n:ℝ)^2<=F.ctrs.card ->
   ∃i j:ℤ,K<F.boxSize ℓ i j ∧
    ε*(F.boxSize ℓ i j:ℝ)^2<=(F.boxCtrs ℓ i j).card:=by
 let r:=δ/24
 have hr:0<r:=by unfold r;positivity
 refine⟨r^2,by positivity,fun K=>?_⟩
 obtain⟨N,hN⟩:=smallSparse sparse _ (half_pos hδ) K
 refine⟨max 1 N,fun n hn F ℓ hp hsep hadd hd=>?_⟩
 have hn':0<n:=le_of_max_le_left hn
 have hs:=hN n (le_of_max_le_right hn) F ℓ hp hsep hadd
 by_contra! h
 have hl:((F.ctrs.filter fun z=>¬F.boxSize ℓ (ℓ (F.a z)) (ℓ (F.b z))<=K).card:ℝ) <= 6*r*(n:ℝ)^2:=by
  let T:=F.ctrs.filter fun z=>¬F.boxSize ℓ (ℓ (F.a z)) (ℓ (F.b z))<=K
  let π:=fun z=>(ℓ (F.a z),ℓ (F.b z))
  let D:=T.image π
  let a:=fun p:ℤ × ℤ=>((F.roleFiber ℓ F.a p.1).card:ℝ)
  let b:=fun p:ℤ × ℤ=>((F.roleFiber ℓ F.b p.2).card:ℝ)
  let c:=fun p:ℤ × ℤ=>((F.roleFiber ℓ F.c (p.1+p.2)).card:ℝ)
  have he (p:ℤ × ℤ) (hp:p∈D):
    ((T.filter fun z=>π z=p).card:ℝ) <=
    2*r*(a p*b p+a p*c p+b p*c p):=by
   have hk:K<F.boxSize ℓ p.1 p.2:=by
    obtain⟨z,hz,rfl⟩:=inImg.mp hp
    exact lt_of_not_ge (memFilt.mp hz).2
   have hs:T.filter (fun z=>π z=p)⊆F.boxCtrs ℓ p.1 p.2:=by
    intro z hz
    obtain⟨ht,he⟩:=memFilt.mp hz
    exact memFilt.mpr ⟨(memFilt.mp ht).1,he⟩
   exact(Nat.cast_le.mpr (cardLe hs)).trans
    (boxBd hr hadd p.1 p.2 (h _ _ hk).le)
  obtain⟨hA,hB,hC⟩:=roleCards (F:=F) (Subset.refl _) hp
  have hab:∑ p∈D,a p*b p<=(n:ℝ)^2:=
   pairMass ℓ D Prod.fst Prod.snd (fun _ _ h=>h) hA hB
  have hac:∑ p∈D,a p*c p<=(n:ℝ)^2:=by
   apply pairMass ℓ D Prod.fst (fun p=>p.1+p.2) _ hA hC
   intro x y he
   obtain⟨hx,hxy⟩:=Prod.mk.inj he
   rw[hx] at hxy
   exact Prod.ext hx (add_left_cancel hxy)
  have hbc:∑ p∈D,b p*c p<=(n:ℝ)^2:=by
   apply pairMass ℓ D Prod.snd (fun p=>p.1+p.2) _ hB hC
   intro x y he
   obtain⟨hy,hxy⟩:=Prod.mk.inj he
   rw[hy] at hxy
   exact Prod.ext (add_right_cancel hxy) hy
  calc
   _=∑ p∈D,((T.filter fun z=>π z=p).card:ℝ):=by
    exact_mod_cast card_eq_sum_card_image π T
   _<=∑ p∈D,2*r*(a p*b p+a p*c p+b p*c p):=sumLe he
   _<=2*r*((n:ℝ)^2+(n:ℝ)^2+(n:ℝ)^2):=by
    rw[←mul_sum,sum_add_distrib,sum_add_distrib]
    exact mulLeL (add_le_add (add_le_add hab hac) hbc) (by positivity)
   _=_:=by ring
 have ht:=add_le_add hs hl
 unfold smallCtrs at ht
 rw[←Nat.cast_add,card_filter_add_card_filter_not] at ht
 unfold r at ht
 have hpos:0<δ*(n:ℝ)^2:=by positivity
 linarith only[hd,ht,hpos]
lemma extractBox{F:Fam} {ℓ:E2->ℤ}
  (hsep:F.sepd) (hadd:∀w∈F.ctrs,ℓ (F.a w)+ℓ (F.b w)=ℓ (F.c w))
  (i j:ℤ):
  ∃G:Fam,F.boxSize ℓ i j<=G.pts.card∧G.pts.card<=3*F.boxSize ℓ i j ∧
   G.pts⊆F.pts∧G.ctrs=F.boxCtrs ℓ i j ∧
   G.a=F.a∧G.b=F.b∧G.c=F.c∧G.sepd:=by
 let A:=F.roleFiber ℓ F.a i
 let B:=F.roleFiber ℓ F.b j
 let C:=F.roleFiber ℓ F.c (i+j)
 let P:=A∪(B∪C)
 have ha:A⊆P:=subUnL
 have hb:B⊆P:=subUnL.trans subUnR
 have hc:C⊆P:=subUnR.trans subUnR
 refine⟨⟨P,F.boxCtrs ℓ i j,F.a,F.b,F.c,?_⟩,?_,?_,(by
  refine union_subset ?_ (union_subset ?_ ?_)
  ·intro p hp
   obtain⟨z,hz,rfl⟩:=inImg.mp (memFilt.mp hp).1
   exact(F.valid z hz).1
  ·intro p hp
   obtain⟨z,hz,rfl⟩:=inImg.mp (memFilt.mp hp).1
   exact(F.valid z hz).2.1
  ·intro p hp
   obtain⟨z,hz,rfl⟩:=inImg.mp (memFilt.mp hp).1
   exact(F.valid z hz).2.2.1),rfl,rfl,rfl,rfl,?_⟩
 ·intro w hw
  obtain⟨hw,e⟩:=memFilt.mp hw
  obtain⟨hi,hj⟩:=Prod.mk.inj e
  exact⟨ha (memFilt.mpr ⟨inImgOf _ hw,hi⟩),
   hb (memFilt.mpr ⟨inImgOf _ hw,hj⟩),
   hc (memFilt.mpr ⟨inImgOf _ hw,(by rw[←hadd w hw,hi,hj])⟩),(F.valid w hw).2.2.2⟩
 ·exact max_le (cardLe ha) (max_le (cardLe hb) (cardLe hc))
 ·have h₀:=card_union_le A (B∪C)
  have h₁:=card_union_le B C
  change(A∪(B∪C)).card<=3*max A.card (max B.card C.card)
  omega
 ·exact fun z hz w hw=>hsep z (memFilt.mp hz).1 w (memFilt.mp hw).1
lemma mergeRoles{F:Fam}(hsep:F.sepd)(X Y Z:E2->ℤ):
  ∃ℓ:E2->ℤ,∀w∈F.ctrs,
   ℓ (F.a w)=X (F.a w)∧ℓ (F.b w)=Y (F.b w)∧ℓ (F.c w)=Z (F.c w):=by
 refine⟨fun p=>if p∈F.ctrs.image F.a then X p else
  if p∈F.ctrs.image F.b then Y p else Z p,fun w hw=>?_⟩
 have hab:F.b w∉F.ctrs.image F.a:=by
  intro h
  have⟨z,hz,he⟩:=inImg.mp h
  exact(hsep z hz w hw).1 he
 have hac:F.c w∉F.ctrs.image F.a:=by
  intro h
  have⟨z,hz,he⟩:=inImg.mp h
  exact(hsep z hz w hw).2.1 he
 have hbc:F.c w∉F.ctrs.image F.b:=by
  intro h
  have⟨z,hz,he⟩:=inImg.mp h
  exact(hsep z hz w hw).2.2 he
 simp only[inImgOf F.a hw,inImgOf F.b hw,hab,hac,hbc,
  if_true,if_false,and_self]
def logIdx(x:ℝ):ℤ:=⌊Real.logb 2 x⌋
lemma dyadicRange{x:ℝ}(hx:0<x){i:ℤ}(hi:logIdx x=i):
  (2:ℝ)^i<=x∧x<2*(2:ℝ)^i:=by
 subst i
 have h₂:(1:ℝ)<2:=by norm_num
 have hl:=(Real.le_logb_iff_rpow_le h₂ hx).mp (Int.floor_le _)
 have hu:=(Real.logb_lt_iff_lt_rpow h₂ hx).mp (Int.lt_floor_add_one _)
 rw[Real.rpow_intCast] at hl
 rw[Real.rpow_add_one (by norm_num:(2:ℝ)≠0),Real.rpow_intCast,mul_comm] at hu
 exact⟨hl,hu⟩
lemma logDefect{C x y z:ℝ}(hC:1<=C)
  (hx:0<x)(hy:0<y)(hz:0<z)
  (hl:z<=C*(x*y))(hu:x*y<=C*z):
  logIdx x+logIdx y-logIdx z ∈
   Icc (-⌈Real.logb 2 C+2⌉) ⌈Real.logb 2 C+2⌉:=by
 have h₂:(1:ℝ)<2:=by norm_num
 have hC':=zero_lt_one.trans_le hC
 have h₁:=Real.logb_le_logb_of_le h₂ hz hl
 have h₂':=Real.logb_le_logb_of_le h₂ (mul_pos hx hy) hu
 rw[Real.logb_mul hC'.ne' (mul_pos hx hy).ne',Real.logb_mul hx.ne' hy.ne'] at h₁
 rw[Real.logb_mul hx.ne' hy.ne',Real.logb_mul hC'.ne' hz.ne'] at h₂'
 have hc:=Int.le_ceil (Real.logb 2 C+2)
 unfold logIdx
 rw[mem_Icc]
 constructor
 ·apply Int.cast_le (R:=ℝ) |>.mp
  push_cast
  linarith[hc,h₁,Int.lt_floor_add_one (Real.logb 2 x),
   Int.lt_floor_add_one (Real.logb 2 y),Int.floor_le (Real.logb 2 z)]
 ·apply Int.cast_le (R:=ℝ) |>.mp
  push_cast
  linarith[hc,h₂',Int.floor_le (Real.logb 2 x),Int.floor_le (Real.logb 2 y),
   Int.lt_floor_add_one (Real.logb 2 z)]
end
section
def SecPartition(σ:Type*) [NormedAddCommGroup σ] [NormedSpace ℝ σ] [ProperSpace σ] (b:ℕ):Prop:=
 ∀ε:ℝ,0<ε->∃A C:ℕ,∀M:ℕ,2<=M->∃N:ℕ,∀n:ℕ,N<=n ->
  ∀(F:Fam) (v:E2->σ) (p:σ->σ->σ->Prop),
   F.sepd->F.pts.card<=n->Set.InjOn v ↑F.pts->Net.Bound p b ->
   (∀z∈F.ctrs,p (v (F.a z)) (v (F.b z)) (v (F.c z))) ->
   ε*(n:ℝ)^2<=F.ctrs.card ->
   ∃(S P:Fset E2) (code:E2->ℕ × ℕ),S⊆F.ctrs ∧
    ε/2*(n:ℝ)^2<=S.card ∧
    (∀z∈S,F.a z∈P∧F.b z∈P∧F.c z∈P) ∧
    (∀i,(P.filter fun a=>code a=i).card<=A*M) ∧
    M^2*(S.image fun z=>(code (F.a z),code (F.b z),code (F.c z))).card<=C*n^2
end
section
def RankAtMost(D:ℕ)(M:E2->E2->ℝ):Prop:=∃u v:E2->Fin D->ℝ,∀a b,M a b=∑ i:Fin D,u a i*v b i
lemma rankDistGap:RankAtMost 4 (fun a b=>4-dist a b^2):=by
 refine⟨fun a=>![4-(a 0)^2-(a 1)^2,1,2*a 0,2*a 1],
  fun b=>![1,-(b 0)^2-(b 1)^2,b 0,b 1],fun a b=>?_⟩
 simp[EuclideanSpace.dist_sq_eq,Fin.sum_univ_two,Fin.sum_univ_four,Real.dist_eq,sq_abs]
 ring
lemma columnRel{D:ℕ}{M:E2->E2->ℝ}
  (hr:RankAtMost D M)(t:Fin (D+1)->E2):
  ∃c:Fin (D+1)->ℝ,(∃i,c i≠0)∧∀a,∑ i,c i*M a (t i)=0:=by
 let⟨u,v,huv⟩:=hr
 have h:¬LinearIndependent ℝ (fun i=>v (t i)):=by
  intro hi
  have hc:=hi.fintype_card_le_finrank
  simp at hc
 let⟨c,hsum,hc⟩:=Fintype.not_linearIndependent_iff.mp h
 refine⟨c,hc,fun a=>?_⟩
 simp_rw [huv,mul_sum]
 rw[sum_comm]
 apply sum_eq_zero
 intro j _
 have hj:=congrFun hsum j
 simp at hj
 calc
  _=∑ i,u a j*(c i*v (t i) j):=by
   apply sumExt rfl
   intro i _
   ring
  _=0:=by rw[←mul_sum,hj,mul_zero]
lemma twoTerms{D:ℕ} (f:Fin (D+1)->ℝ)
  (hf:∃i,f i≠0) (hs:∑ i,f i=0):
  ∃(i:Fin (D+1)) (j:Fin D),0 < |f (i.succAbove j)| ∧
   |f (i.succAbove j)| <= |f i| ∧ |f i|<=((D:ℝ)+1) * |f (i.succAbove j)|:=by
 let⟨l,hl⟩:=hf
 let⟨i,hi,hmax⟩:=univ.exists_max_image (fun k => |f k|) ⟨l,mem_univ _⟩
 have he:∑ k ∈ univ.erase i,f k = -f i:=by rw[sum_erase_eq_sub hi,hs,zero_sub]
 have hne:∑ k ∈ univ.erase i,f k≠0:=by rw[he];exact neg_ne_zero.mpr (abs_pos.mp ((abs_pos.mpr hl).trans_le (hmax _ (mem_univ _))))
 let⟨k,hk,hk'⟩:=exists_ne_zero_of_sum_ne_zero hne
 let⟨m,hm,hmax'⟩:=(univ.erase i).exists_max_image (fun k => |f k|) ⟨k,hk⟩
 let⟨j,hj⟩:=Fin.exists_succAbove_eq (mem_erase.mp hm).1
 refine⟨i,j,?_⟩
 rw[hj]
 refine⟨(abs_pos.mpr hk').trans_le (hmax' _ hk),hmax _ (mem_univ _),?_⟩
 calc
  _ = |∑ k ∈ univ.erase i,f k|:=by rw[he,abs_neg]
  _ <= ∑ k ∈ univ.erase i,|f k|:=abs_sum_le_sum_abs _ _
  _ <= ∑ _ ∈ univ.erase i,|f m|:=sumLe hmax'
  _ <= _:=by
   rw[sum_const,nsmul_eq_mul]
   exact mulLeR (by exact_mod_cast (by
    simp)) (absNN _)
lemma comparableRatio{x y a b r:ℝ} (hb:0 < |b * y|)
  (hl:|b * y| <= |a * x|) (hu:|a * x| <= r * |b * y|):
  0 < |y| ∧ 0 < |b| / |a| ∧ |y| * (|b| / |a|) <= |x| ∧
   |x| <= r * (|y| * (|b| / |a|)):=by
 simp at hb hl hu
 have ha:=pos_of_mul_pos_left (hb.trans_le hl) (absNN x)
 refine⟨pos_of_mul_pos_right hb (absNN _),
  div_pos (pos_of_mul_pos_left hb (absNN _)) ha,?_,?_⟩
 ·rw[←mul_div_assoc,div_le_iff₀ ha,mul_comm,mul_comm |x|]
  exact hl
 ·rw[←mul_div_assoc,←mul_div_assoc,le_div_iff₀ ha,mul_comm |x|,mul_comm |y|]
  exact hu
def allTuples(D:ℕ)(P:Fset E2):Fset (Fin D->E2):=Fintype.piFinset (fun _:Fin D=>P)
lemma tuplesCard(D:ℕ)(P:Fset E2):(allTuples D P).card=P.card^D:=by simp[allTuples,Fintype.card_piFinset]
def rowCols(F:Fam)(f g:E2->E2)(a:E2):Fset E2:=(F.ctrs.filter fun w=>f w=a).image g
def PairData(F:Fam) (f g:E2->E2) (M:E2->E2->ℝ):Prop:=
 ∀w∈F.ctrs,f w∈F.pts∧g w∈F.pts∧f w≠g w ∧
  dist (f w) w=1∧dist (g w) w=1∧M (f w) (g w)≠0
lemma rowWitness{F:Fam}{f g:E2->E2}{a b:E2}
  (hb:b∈rowCols F f g a):∃w∈F.ctrs,f w=a∧g w=b:=by
 obtain⟨w,hw,hg⟩:=inImg.mp hb
 exact⟨w,(memFilt.mp hw).1,(memFilt.mp hw).2,hg⟩
lemma loMom(P:Fset E2)(u:E2->ℝ)(r n:ℝ)(D:ℕ)
  (hu:∀a,0<=u a)(hr:0<=r)(hP:P.card<=n)
  (hs:2*r*n<=∑ a∈P,u a):
  r^(D+1)*n<=∑ a∈P,(u a)^(D+1):=by
 have hh (a:E2):u a*r^D<=(u a)^(D+1)+r^(D+1):=by
  have:=hu a
  rcases le_total (u a) r with h | h
  ·apply le_add_of_nonneg_of_le (by positivity)
   rw[pow_succ']
   gcongr
  ·apply le_add_of_le_of_nonneg _ (by positivity)
   rw[pow_succ']
   gcongr
 have h₀:=mulLeR hs (pow_nonneg hr D)
 rw[sum_mul] at h₀
 have h₁:=h₀.trans (sumLe (s:=P) fun a _=>hh a)
 rw[sum_add_distrib,sum_const,nsmul_eq_mul] at h₁
 have h₂:=mulLeR hP (pow_nonneg hr (D+1))
 rw[pow_succ] at h₁ h₂ ⊢
 linarith
def rowTuples(D:ℕ) (F:Fam) (f g:E2->E2):
  Fset (Σ _:E2,Fin (D+1)->E2):=
 F.pts.sigma fun a=>allTuples (D+1) (rowCols F f g a)
lemma tupleLo{F:Fam} {f g:E2->E2} {M:E2->E2->ℝ}
  (h:PairData F f g M) (D:ℕ) {δ:ℝ} (hδ:0<δ) {n:ℕ}
  (hp:F.pts.card<=n) (hd:δ*(n:ℝ)^2<=F.ctrs.card):
  (δ/4)^(D+1)*(n:ℝ)^(D+2)<=(rowTuples D F f g).card:=by
 let u:=fun a=>((rowCols F f g a).card:ℝ)
 have he:(F.ctrs.card:ℝ)<=2*∑ a∈F.pts,u a:=by
  unfold u
  exact_mod_cast (by
   have hm:Set.MapsTo f F.ctrs F.pts:=fun w hw=>(h w hw).1
   rw[card_eq_sum_card_fiberwise hm,mul_sum]
   apply sumLe
   intro a _
   apply card_le_mul_card_image_of_maps_to (f:=g) (fun _ hw=>inImgOf _ hw)
   intro b hb
   obtain⟨w,hw,rfl,rfl⟩:=rowWitness hb
   apply le_trans _ (comBd (h w hw).2.2.1 1 F.ctrs)
   apply cardLe
   intro v hv
   obtain⟨hv',hg⟩:=memFilt.mp hv
   obtain⟨hv'',hf⟩:=memFilt.mp hv'
   obtain⟨_,_,_,hd,hd',_⟩:=h v hv''
   rw[hf] at hd
   rw[hg] at hd'
   exact memFilt.mpr ⟨hv'',(dist_comm _ _).trans hd,(dist_comm _ _).trans hd'⟩)
 have hs:2*(δ/4*(n:ℝ))*n<=∑ a∈F.pts,u a:=by
  linarith only[he,hd]
 have hl:=loMom F.pts u (δ/4*n) n D (fun _=>Nat.cast_nonneg _)
  (by positivity) (Nat.cast_le.mpr hp) hs
 rw[mul_pow,mul_assoc,←pow_succ] at hl
 unfold rowTuples
 rw[card_sigma]
 simp only[tuplesCard,Nat.cast_sum,Nat.cast_pow]
 exact hl
abbrev Slot(D:ℕ):=Fin (D+1)×Fin D×(Fin D->E2)
abbrev Coeff(D:ℕ):=(Fin (D+1)->E2)->Fin (D+1)->ℝ
def sls(D:ℕ)(P:Fset E2):Fset (Slot D):=univ ×ˢ univ ×ˢ allTuples D P
lemma slsBd(D:ℕ){P:Fset E2}{n:ℕ}(h:P.card<=n):
  ((sls D P).card:ℝ)<=((D:ℝ)+1)^2*(n:ℝ)^D:=by
 exact_mod_cast (by
  simp[sls,card_product,card_univ,Fintype.card_fin,tuplesCard]
  rw[sq,mul_assoc]
  gcongr
  omega)
def rebuild{D:ℕ}(q:Slot D)(b:E2):Fin (D+1)->E2:=Fin.insertNth (α:=fun _=>E2) q.1 b q.2.2
def leftFac{D:ℕ}(M:E2->E2->ℝ)(q:Slot D)(a:E2):ℝ:=|M a (q.2.2 q.2.1)|
def rightFac{D:ℕ} (c:Coeff D) (q:Slot D) (b:E2):ℝ:=
 |c (rebuild q b) (q.1.succAbove q.2.1)|/|c (rebuild q b) q.1|
def Matches(D:ℕ)(M:E2->E2->ℝ)(X Y:E2->ℝ)(a b:E2):Prop:=0<X a∧0<Y b∧X a*Y b<=|M a b|∧|M a b|<=((D:ℝ)+1)*(X a*Y b)
def matched{D:ℕ} (F:Fam) (f g:E2->E2) (M:E2->E2->ℝ)
  (c:Coeff D) (q:Slot D):=
 F.ctrs.filter fun w=>Matches D M (leftFac M q) (rightFac c q) (f w) (g w)
lemma pairFac(D:ℕ) (δ:ℝ) (hδ:0<δ):
  ∃η:ℝ,0<η∧∀n:ℕ,0<n ->
   ∀(F:Fam) (f g:E2->E2) (M:E2->E2->ℝ),
   F.pts.card<=n->δ*(n:ℝ)^2<=F.ctrs.card->RankAtMost D M ->
   (∀w∈F.ctrs,f w∈F.pts∧g w∈F.pts∧f w≠g w ∧
    dist (f w) w=1∧dist (g w) w=1∧M (f w) (g w)≠0) ->
   ∃(X Y:E2->ℝ) (T:Fset E2),T⊆F.ctrs∧η*(n:ℝ)^2<=T.card ∧
    ∀w∈T,0<X (f w)∧0<Y (g w)∧X (f w)*Y (g w)<=|M (f w) (g w)| ∧
     |M (f w) (g w)|<=((D:ℝ)+1)*(X (f w)*Y (g w)):=by
 let L:=(δ/4)^(D+1)
 let R:=((D:ℝ)+1)^2
 have hL:0<L:=by unfold L;positivity
 have hR:0<R:=by unfold R;positivity
 let η:=L/(2*R)
 have hη:0<η:=by unfold η;positivity
 refine⟨η,hη,fun n hn F f g M hp hd hr h=>?_⟩
 choose c hc using columnRel hr
 let T:=matched F f g M c
 let Q:=sls D F.pts
 have hsum:L*(n:ℝ)^(D+2)<=∑ q∈Q,((T q).card:ℝ):=by
  apply(tupleLo h D hδ hp hd).trans
  unfold Q T
  exact_mod_cast (by
   rw[←card_sigma (σ:=fun _=>E2)]
   apply card_le_card_of_surjOn (fun s=>⟨f s.2,rebuild s.1 (g s.2)⟩)
   rintro⟨a,t⟩ ht
   have ht':∀i,t i∈rowCols F f g a:=Fintype.mem_piFinset.mp (mem_sigma.mp ht).2
   have hcols (i:Fin (D+1)):t i∈F.pts∧M a (t i)≠0:=by
    obtain⟨w,hw,hf,hg⟩:=rowWitness (ht' i)
    obtain⟨_,hp,_,_,_,hm⟩:=h w hw
    rw[←hf,←hg]
    exact⟨hp,hm⟩
   obtain⟨l,hl⟩:=(hc t).1
   obtain⟨i,j,h₁,h₂,h₃⟩:=twoTerms (fun k=>c t k*M a (t k))
    ⟨l,mul_ne_zero hl (hcols l).2⟩ ((hc t).2 a)
   let q:Slot D:=(i,j,Fin.removeNth (α:=fun _=>E2) i t)
   have hq:q∈sls D F.pts:=
    mem_product.mpr ⟨mem_univ _,mem_product.mpr ⟨mem_univ _,
     Fintype.mem_piFinset.mpr fun k=>(hcols (i.succAbove k)).1⟩⟩
   have he:rebuild q (t i)=t:=Fin.insertNth_self_removeNth i t
   obtain⟨w,hw,hf,hg⟩:=rowWitness (ht' i)
   refine⟨⟨q,w⟩,mem_sigma.mpr ⟨hq,?_⟩,?_⟩
   ·apply memFilt.mpr
    refine⟨hw,?_⟩
    rw[hf,hg]
    unfold Matches rightFac
    rw[he]
    exact comparableRatio h₁ h₂ h₃
   ·change(⟨f w,rebuild q (g w)⟩:Σ _:E2,Fin (D+1)->E2)=⟨a,t⟩
    rw[hf,hg,he])
 have hex:∃q∈Q,η*(n:ℝ)^2<=(T q).card:=by
  by_contra! hsmall
  have hu:∑ q∈Q,((T q).card:ℝ)<=L/2*(n:ℝ)^(D+2):=by
   calc
    _<=∑ _∈Q,η*(n:ℝ)^2:=sumLe fun q hq=>(hsmall q hq).le
    _=(Q.card:ℝ)*(η*(n:ℝ)^2):=by rw[sum_const,nsmul_eq_mul]
    _<=R*(n:ℝ)^D*(η*(n:ℝ)^2):=
     mulLeR (slsBd D hp) (by positivity)
    _=_:=by
     unfold η
     rw[pow_add]
     field_simp
  have hpos:0<L*(n:ℝ)^(D+2):=by positivity
  linarith only[hsum.trans hu,hpos]
 obtain⟨q,_,hq⟩:=hex
 exact⟨leftFac M q,rightFac c q,T q,filter_subset _ _,hq,
  fun _ hw=>(memFilt.mp hw).2⟩
end
end RC
section
namespace RC
structure SubFam(G F:Fam):Prop where
 pts:G.pts⊆F.pts
 ctrs:G.ctrs⊆F.ctrs
 a:G.a=F.a
 b:G.b=F.b
 c:G.c=F.c
lemma SubFam.refl(F:Fam):SubFam F F:=⟨Subset.refl _,Subset.refl _,rfl,rfl,rfl⟩
lemma SubFam.trans{G H F:Fam}(h:SubFam G H)(h':SubFam H F):SubFam G F:=⟨h.pts.trans h'.pts,h.ctrs.trans h'.ctrs,h.a.trans h'.a,
  h.b.trans h'.b,h.c.trans h'.c⟩
lemma SubFam.sepd{G F:Fam}(h:SubFam G F)
  (hs:F.sepd):G.sepd:=by
 intro w hw z hz
 rw[h.a,h.b,h.c]
 exact hs w (h.ctrs hw) z (h.ctrs hz)
lemma SubFam.clean{G F:Fam}(h:SubFam G F)
  (hs:F.clean):G.clean:=by
 intro w hw
 rintro⟨p,hp,q,hq,hd⟩
 exact hs w (h.ctrs hw) ⟨p,h.pts hp,q,h.pts hq,hd⟩
def Fam.pick(F:Fam)(S:Fset E2)(hs:S⊆F.ctrs):Fam:={F with ctrs:=S,valid:=fun z hz=>F.valid z (hs hz)}
lemma Fam.pickSub(F:Fam)(S:Fset E2)(hs:S⊆F.ctrs):SubFam (F.pick S hs) F:=⟨Subset.refl _,hs,rfl,rfl,rfl⟩
lemma Fam.keepSub(F:Fam)(S:E2->Prop)[DecidablePred S]:SubFam (F.keep S) F:=⟨Subset.refl _,filter_subset _ _,rfl,rfl,rfl⟩
namespace Angular
def Pair(F:Fam)(u v:E2->E2):Prop:=∀w∈F.ctrs,u w∈F.pts∧v w∈F.pts∧u w≠v w ∧
  dist (u w) w=1∧dist (v w) w=1
variable{F G:Fam}{u v b:E2->E2}
lemma Pair.flip(h:Pair F u v):Pair F v u:=by
 intro w hw
 obtain⟨hu,hv,he,hd,hd'⟩:=h w hw
 exact⟨hv,hu,he.symm,hd',hd⟩
lemma pairAB(F:Fam):Pair F F.a F.b:=by
 intro w hw
 obtain⟨ha,hb,_,h,_,_,h₁,h₂,_⟩:=F.valid w hw
 exact⟨ha,hb,h,h₁,h₂⟩
lemma pairAC(F:Fam):Pair F F.a F.c:=by
 intro w hw
 obtain⟨ha,_,hc,_,h,_,h₁,_,h₃⟩:=F.valid w hw
 exact⟨ha,hc,h,h₁,h₃⟩
lemma pairBC(F:Fam):Pair F F.b F.c:=by
 intro w hw
 obtain⟨_,hb,hc,_,_,h,_,h₂,h₃⟩:=F.valid w hw
 exact⟨hb,hc,h,h₂,h₃⟩
def row(F:Fam)(b:E2->E2)(p:E2):=F.ctrs.filter fun w=>b w=p
@[simp] lemma memRow{p w:E2}:w∈row F b p↔w∈F.ctrs∧b w=p:=memFilt
lemma Pair.rowCap(h:Pair F b u)(p q:E2):
  ((row F b p).filter fun z=>u z=q).card<=2:=by
 by_cases hp:p=q
 ·have hs:((row F b p).filter fun z=>u z=q)=∅:=by
   apply eq_empty_of_forall_notMem
   intro w hw
   let⟨hw,hu⟩:=memFilt.mp hw
   let⟨hw,hb⟩:=memRow.mp hw
   exact(h w hw).2.2.1 (hb.trans (hp.trans hu.symm))
  simp[hs]
 ·apply le_trans _ (comBd hp 1 F.ctrs)
  apply cardLe
  intro w hw
  let⟨hw,hu⟩:=memFilt.mp hw
  let⟨hw,hb⟩:=memRow.mp hw
  let⟨_,_,_,hd,hd'⟩:=h w hw
  rw[hb] at hd
  rw[hu] at hd'
  exact memFilt.mpr ⟨hw,(dist_comm _ _).trans hd,(dist_comm _ _).trans hd'⟩
lemma Pair.cardCap(h:Pair F u v)(T A B:Fset E2)(hs:T⊆F.ctrs)
  (hm:∀w∈T,u w∈A∧v w∈B):
  T.card<=2*A.card*B.card:=by
 rw[mul_assoc,←card_product]
 apply card_le_mul_card_image_of_maps_to (f:=fun z=>(u z,v z))
  (fun z hz=>mem_product.mpr (hm z hz))
 rintro⟨p,q⟩ _
 apply le_trans _ (h.rowCap p q)
 apply cardLe
 intro z hz
 let⟨hz,e⟩:=memFilt.mp hz
 let⟨hp,hq⟩:=Prod.mk.inj e
 exact memFilt.mpr ⟨memRow.mpr ⟨hs hz,hp⟩,hq⟩
lemma rowSum(h:Pair F b u):∑ p∈F.pts,(row F b p).card=F.ctrs.card:=
 (card_eq_sum_card_fiberwise (f:=b) (fun z hz=>(h z hz).1)).symm
lemma pigeon{α β:Type}(S:Fset α)(T:Fset β)(P:β->α->Prop)
  (hm:∀x∈S,∃y∈T,P y x)(ht:T.Nonempty)
  {r:ℝ}(hr:T.card*r<=(S.card:ℝ)):
  ∃y∈T,r<=((S.filter (P y)).card:ℝ):=by
 apply exists_le_of_sum_le ht (f:=fun _=>r)
 rw[sum_const,nsmul_eq_mul]
 exact hr.trans (by exact_mod_cast ((cardLe (by
  intro x hx
  let⟨y,hy,hp⟩:=hm x hx
  exact mem_biUnion.mpr ⟨y,hy,memFilt.mpr ⟨hx,hp⟩⟩)).trans card_biUnion_le))
lemma loMom{α:Type}(P:Fset α)(d:α->ℝ)(r n:ℝ)(D:ℕ)
  (hu:∀a,0<=d a)(hr:0<=r)(hP:P.card<=n)
  (hs:2*r*n<=∑ a∈P,d a):
  r^(D+1)*n<=∑ a∈P,(d a)^(D+1):=by
 have hh (a:α):d a*r^D<=(d a)^(D+1)+r^(D+1):=by
  have:=hu a
  rcases le_total (d a) r with h | h
  ·apply le_add_of_nonneg_of_le (by positivity)
   rw[pow_succ']
   gcongr
  ·apply le_add_of_le_of_nonneg _ (by positivity)
   rw[pow_succ']
   gcongr
 have h₀:=mulLeR hs (pow_nonneg hr D)
 rw[sum_mul] at h₀
 have h₁:=h₀.trans (sumLe (s:=P) fun a _=>hh a)
 rw[sum_add_distrib,sum_const,nsmul_eq_mul] at h₁
 have h₂:=mulLeR hP (pow_nonneg hr (D+1))
 rw[pow_succ] at h₁ h₂ ⊢
 linarith
end Angular
end RC
end
end

section
open MvPolynomial Finset EuclideanGeometry
open scoped Classical
section
namespace RC
lemma secPartition(σ:Type*) [NormedAddCommGroup σ] [NormedSpace ℝ σ]
    [ProperSpace σ] (b:ℕ):SecPartition σ b:=by
 intro ε he
 obtain ⟨K,hK⟩:=Net.packing σ (D:=4*b) (by positivity)
 refine ⟨1,3*K^3+1,fun M hm=>⟨M,?_⟩⟩
 intro n hn F v p _ hp hv hb hs hd
 have h (z) (hz:z∈F.ctrs):F.a z∈F.pts ∧ F.b z∈F.pts ∧ F.c z∈F.pts :=
  ⟨(F.valid z hz).1,(F.valid z hz).2.1,(F.valid z hz).2.2.1⟩
 obtain ⟨code,hc,hc'⟩:=Net.partition hK hm hn F.pts v hv hp F.ctrs F.a F.b F.c
  (fun z hz=>(h z hz).1) (fun z hz=>(h z hz).2.1) (fun z hz=>(h z hz).2.2) hb hs
 exact ⟨_,_,code,Finset.Subset.refl _,(mul_le_mul_of_nonneg_right
  (half_le_self he.le) (sq_nonneg _)).trans hd,h,by rw [one_mul]; exact hc,hc'⟩
end RC
end
end

section
open Finset EuclideanGeometry
open scoped Classical
namespace RC
namespace Corner
section
section
structure Partners(S:Fset E2) where
 alt:E2->E2
 inj:Set.InjOn alt S
 apart:∀x∈S,∀y∈S,x≠alt y
structure Lift(F:Fam)(S:Fset E2) where
 sub:S⊆F.ctrs
 A:Partners (S.image F.a)
 B:Partners (S.image F.b)
 C:Partners (S.image F.c)
 first:∀z∈S,∃w∈F.ctrs,F.a w=A.alt (F.a z)∧F.b w=F.b z ∧
  F.c w=C.alt (F.c z)
 second:∀z∈S,∃w∈F.ctrs,F.a w=F.a z∧F.b w=B.alt (F.b z) ∧
  F.c w=C.alt (F.c z)
structure Pattern(k:ℕ)(u v w:E2->E2)(S:Fset E2) where
 a:Fset ℕ->E2
 b:Fset ℕ->E2
 c:Fset ℕ->E2
 ia:Set.InjOn a {I | I⊆range k}
 ib:Set.InjOn b {I | I⊆range k}
 ic:Set.InjOn c {I | I⊆range k}
 hit:∀p∈Cls k,
  ∃z∈S,u z=a p.1∧v z=b p.2∧w z=c (p.1∪p.2)
variable{k:ℕ}{S:Fset E2}{F:Fam}{u v w:E2->E2}
def start{z:E2} (hz:z∈S) (u v w:E2->E2):Pattern 0 u v w S:=by
 have hi (x:E2):Set.InjOn (fun _=>x) {I | I⊆range 0}:=by
  intro I hI J hJ _
  simpa using(show I=∅ from by simpa using hI).trans
   (show J=∅ from by simpa using hJ).symm
 exact⟨fun _=>u z,fun _=>v z,fun _=>w z,hi _,hi _,hi _,fun _ _ =>
  ⟨z,hz,rfl,rfl,rfl⟩⟩
section
variable(T:Pattern k u v w S){I:Fset ℕ}(hI:I⊆range k)
include T I hI
lemma Pattern.left:
  T.a I∈S.image u∧T.c I∈S.image w:=by
 obtain⟨z,hz,ha,_,hc⟩:=T.hit (I,∅) ⟨hI,empty_subset _,by simp⟩
 exact⟨inImg.mpr ⟨z,hz,ha⟩,inImg.mpr ⟨z,hz,by simpa using hc⟩⟩
lemma Pattern.right:
  T.b I∈S.image v:=by
 obtain⟨z,hz,_,hb,_⟩:=T.hit (∅,I) ⟨empty_subset _,hI,by simp⟩
 exact inImg.mpr ⟨z,hz,hb⟩
end
def expand(k:ℕ)(f:Fset ℕ->E2)(g:E2->E2)(I:Fset ℕ):E2:=if k∈I then g (f (I.erase k)) else f (I.erase k)
lemma drop{I:Fset ℕ}(hI:I⊆range (k+1)):I.erase k⊆range k:=by grind
lemma Partners.expandInj(P:Partners S) (f:Fset ℕ->E2)
  (hi:Set.InjOn f {I | I⊆range k}) (hf:∀I,I⊆range k->f I∈S):
  Set.InjOn (expand k f P.alt) {I | I⊆range (k+1)}:=by
 intro I hI J hJ he
 have ha:=drop hI
 have hb:=drop hJ
 unfold expand at he
 split_ifs at he with h h' h''
 ·have hh:=hi ha hb (P.inj (hf _ ha) (hf _ hb) he)
  exact(insert_erase h).symm.trans ((congrArg (insert k) hh).trans (insert_erase h'))
 ·exact(P.apart _ (hf _ hb) _ (hf _ ha) he.symm).elim
 ·exact(P.apart _ (hf _ ha) _ (hf _ hb) he).elim
 ·simpa[erase_eq_of_notMem h,erase_eq_of_notMem h''] using hi ha hb he
def Lift.extend(L:Lift F S) (T:Pattern k F.a F.b F.c S):
  Pattern (k+1) F.a F.b F.c F.ctrs:=by
 refine⟨expand k T.a L.A.alt,expand k T.b L.B.alt,expand k T.c L.C.alt,
  L.A.expandInj _ T.ia (fun _ h=>(T.left h).1),
  L.B.expandInj _ T.ib (fun _ h=>T.right h),
  L.C.expandInj _ T.ic (fun _ h=>(T.left h).2),?_⟩
 rintro⟨I,J⟩ ⟨hI,hJ,hd⟩
 have he:Disjoint (I.erase k) (J.erase k):=
  Disjoint.mono (erase_subset _ _) (erase_subset _ _) hd
 obtain⟨z,hz,ha,hb,hc⟩:=T.hit (I.erase k,J.erase k) ⟨drop hI,drop hJ,he⟩
 change F.a z=T.a (I.erase k) at ha
 change F.b z=T.b (J.erase k) at hb
 change F.c z=T.c (I.erase k∪J.erase k) at hc
 by_cases hi:k∈I
 ·have hj:k ∉ J:=disjoint_left.mp hd hi
  simpa only[expand,mem_union,hi,hj,true_or,if_true,if_false,erase_union_distrib,ha,hb,hc]
   using L.first z hz
 ·by_cases hj:k∈J
  ·simpa only[expand,mem_union,hi,hj,or_true,if_true,if_false,erase_union_distrib,ha,hb,hc]
    using L.second z hz
  ·refine⟨z,L.sub hz,?_⟩
   simp only[expand,mem_union,hi,hj,or_self,if_false,erase_union_distrib,ha,hb,hc,and_self]
def Pattern.toTable(T:Pattern k F.a F.b F.c F.ctrs)(hs:F.sepd):
  PhysTable k:=by
 let z (p:Fset ℕ×Fset ℕ):=
  if h:p∈Cls k then (T.hit p h).choose else 0
 have hz (p)(hp:p∈Cls k):z p∈F.ctrs∧F.a (z p)=T.a p.1 ∧
   F.b (z p)=T.b p.2∧F.c (z p)=T.c (p.1∪p.2):=by
  unfold z
  rw[dif_pos hp]
  exact(T.hit p hp).choose_spec
 refine⟨T.a,T.b,T.c,z,T.ia,T.ib,T.ic,?_,?_,?_⟩
 ·intro p hp q hq he
  have ep:=(hz p hp).2
  rw[he] at ep
  exact Prod.ext (T.ia hp.1 hq.1 (ep.1.symm.trans (hz q hq).2.1))
   (T.ib hp.2.1 hq.2.1 (ep.2.1.symm.trans (hz q hq).2.2.1))
 ·intro I J hI hJ
  obtain⟨x,hx,hxa⟩:=inImg.mp (T.left hI).1
  obtain⟨y,hy,hyb⟩:=inImg.mp (T.right hJ)
  obtain⟨w,hw,hwc⟩:=inImg.mp (T.left hJ).2
  obtain⟨t,ht,htb⟩:=inImg.mp (T.right hI)
  rw[←hxa,←hyb,←hwc,←htb]
  exact⟨(hs x hx y hy).1,(hs x hx w hw).2.1,(hs t ht w hw).2.2⟩
 ·intro p hp
  obtain⟨hm,ha,hb,hc⟩:=hz p hp
  rw[←ha,←hb,←hc]
  exact(F.valid _ hm).2.2.2.2.2.2
end
section
abbrev Triple(α:Type*):=α×α×α
def triple{α:Type*}(F:Fam)(f:E2->α)(z:E2):Triple α:=(f (F.a z),f (F.b z),f (F.c z))
abbrev Shape(m:ℕ):=Triple (Fin m)×Triple (Fin m)
def HasShape{m:ℕ}(T:Fset (Triple (Fin m)))(s:Shape m):Prop:=s.1∈T∧(s.2.1,s.1.2.1,s.2.2.2)∈T∧(s.1.1,s.2.2.1,s.2.2.2)∈T ∧
 s.1.1≠s.2.1∧s.1.2.1≠s.2.2.1∧s.1.2.2≠s.2.2.2
variable{α β:Type*}{m:ℕ}
lemma popular[FinT β][Nonempty β][DecidableEq β](S:Fset α)(f:α->β):
  ∃b:β,S.card<=Fintype.card β*(S.filter fun x=>f x=b).card:=by
 obtain⟨b,_,hb⟩:=exists_max_image univ (fun j=>(S.filter fun x=>f x=j).card)
  univ_nonempty
 refine⟨b,?_⟩
 calc
  _=∑ j:β,(S.filter fun x=>f x=j).card:=by
   rw[sum_card_fiberwise_eq_card_filter,filter_true_of_mem (fun _ _=>mem_univ _)]
  _<=∑ _:β,(S.filter fun x=>f x=b).card:=sumLe hb
  _=_:=by rw[sum_const,card_univ,smEqMul]
lemma numberFibers[DecidableEq β] (S:Fset α) (f:α ->β)
  (hm:0 < m) (h:∀i,(S.filter fun x => f x = i).card <= m):
  ∃r:α ->Fin m,∀x ∈ S,∀y ∈ S,f x = f y ->r x = r y ->x = y:=by
 have he (i:β):∃e:α ->Fin m,Set.InjOn e ↑(S.filter fun x => f x = i):=by
  let T:=S.filter fun x => f x = i
  obtain⟨u⟩:=Function.Embedding.nonempty_of_card_le (α:=T) (β:=Fin m)
   (by rw[Fintype.card_coe,Fintype.card_fin];exact h i)
  refine⟨fun x => if hx:x ∈ T then u ⟨x,hx⟩ else ⟨0,hm⟩,?_⟩
  intro x hx y hy heq
  dsimp only at heq
  rw[dif_pos (show x ∈ T from hx),dif_pos (show y ∈ T from hy)] at heq
  exact congrArg Subtype.val (u.injective heq)
 choose e he using he
 refine⟨fun x => e (f x) x,?_⟩
 intro x hx y hy hxy heq
 dsimp only at heq
 rw[hxy] at heq
 exact he (f y) (memFilt.mpr ⟨hx,hxy⟩) (memFilt.mpr ⟨hy,rfl⟩) heq
variable{F:Fam}{S:Fset E2}
structure Linearized(F:Fam)(S:Fset E2):Prop where
 ab:Set.InjOn (fun z=>(F.a z,F.b z)) S
 ac:Set.InjOn (fun z=>(F.a z,F.c z)) S
 bc:Set.InjOn (fun z=>(F.b z,F.c z)) S
lemma pairColor(S:Fset E2) (u v:E2->E2)
  (h:∀z ∈ S,u z ≠ v z ∧ dist (u z) z=1 ∧ dist (v z) z=1):
  ∃r:E2 ->Fin 2,∀x ∈ S,∀y ∈ S,
   (u x,v x)=(u y,v y) ->r x = r y ->x = y:=by
 apply numberFibers S (fun z=>(u z,v z)) (by decide)
 rintro⟨a,b⟩
 by_cases hab:a = b
 ·have he:(S.filter fun z=>(u z,v z)=(a,b)) = ∅:=by
   apply eq_empty_of_forall_notMem
   intro z hz
   let⟨hm,he⟩:=memFilt.mp hz
   let⟨hu,hv⟩:=Prod.mk.inj he
   exact(h _ hm).1 (hu.trans (hab.trans hv.symm))
  rw[he,card_empty]
  exact Nat.zero_le _
 ·apply le_trans _ (comBd hab 1 S)
  apply cardLe
  intro z hz
  let⟨hm,he⟩:=memFilt.mp hz
  let⟨hu,hv⟩:=Prod.mk.inj he
  rw[←hu,←hv]
  exact memFilt.mpr ⟨hm,(dist_comm _ _).trans (h _ hm).2.1,
   (dist_comm _ _).trans (h _ hm).2.2⟩
lemma linearize(hs:S⊆F.ctrs):
  ∃T⊆S,S.card<=8*T.card∧Linearized F T:=by
 have h (z)(hz:z∈S):=(F.valid z (hs hz)).2.2.2
 let⟨r,hr⟩:=pairColor S F.a F.b fun z hz =>
  ⟨(h z hz).1,(h z hz).2.2.2.1,(h z hz).2.2.2.2.1⟩
 let⟨s,hs⟩:=pairColor S F.a F.c fun z hz =>
  ⟨(h z hz).2.1,(h z hz).2.2.2.1,(h z hz).2.2.2.2.2⟩
 let⟨t,ht⟩:=pairColor S F.b F.c fun z hz =>
  ⟨(h z hz).2.2.1,(h z hz).2.2.2.2.1,(h z hz).2.2.2.2.2⟩
 let color:=fun z=>(r z,s z,t z)
 let⟨i,hi⟩:=popular S color
 let T:=S.filter (fun z=>color z=i)
 have hT:T⊆S:=filter_subset _ _
 have he (x)(hx:x∈T)(y)(hy:y∈T):r x=r y∧s x=s y∧t x=t y:=by
  simpa only[color,Prod.mk.injEq] using ((memFilt.mp hx).2.trans (memFilt.mp hy).2.symm)
 refine⟨T,hT,?_,?_,?_,?_⟩
 ·simpa only[Fintype.card_prod,Fintype.card_fin] using hi
 ·exact fun x hx y hy e=>hr x (hT hx) y (hT hy) e (he x hx y hy).1
 ·exact fun x hx y hy e=>hs x (hT hx) y (hT hy) e (he x hx y hy).2.1
 ·exact fun x hx y hy e=>ht x (hT hx) y (hT hy) e (he x hx y hy).2.2
abbrev Box:=Triple (ℕ×ℕ)
structure Numbering(F:Fam)(S:Fset E2)(m:ℕ) where
 P:Fset E2
 code:E2->ℕ×ℕ
 pos:E2->Fin m
 sub:S⊆F.ctrs
 mem:∀z∈S,F.a z∈P∧F.b z∈P∧F.c z∈P
 unique:∀x∈P,∀y∈P,code x=code y->pos x=pos y->x=y
 lin:Linearized F S
namespace Numbering
variable(R:Numbering F S m)
def box:=triple F R.code
def index:=triple F R.pos
def fiber(i:Box):=S.filter fun z=>R.box z=i
def idxs(i:Box):=(R.fiber i).image R.index
lemma memIdxs{i:Box}{j:Triple (Fin m)}:j∈R.idxs i↔∃z∈S,R.box z=i∧R.index z=j:=by simp only[idxs,fiber,inImg,memFilt,and_assoc]
lemma sameBox{x y:E2}(hx:x∈S)(hy:y∈S)(h:R.box x=R.box y):
  (R.pos (F.a x)=R.pos (F.a y)->F.a x=F.a y) ∧
  (R.pos (F.b x)=R.pos (F.b y)->F.b x=F.b y) ∧
  (R.pos (F.c x)=R.pos (F.c y)->F.c x=F.c y):=by
 let⟨ha,hb,hc⟩:=R.mem _ hx
 let⟨ha',hb',hc'⟩:=R.mem _ hy
 let⟨ea,e'⟩:=Prod.mk.inj h
 let⟨eb,ec⟩:=Prod.mk.inj e'
 exact⟨R.unique _ ha _ ha' ea,R.unique _ hb _ hb' eb,R.unique _ hc _ hc' ec⟩
lemma cardIdxs(i:Box):(R.idxs i).card=(R.fiber i).card:=by
 apply card_image_of_injOn
 intro x hx y hy he
 let⟨hx',ex⟩:=memFilt.mp hx
 let⟨hy',ey⟩:=memFilt.mp hy
 let⟨ha,hb,_⟩:=R.sameBox hx' hy' (ex.trans ey.symm)
 let⟨ea,e⟩:=Prod.mk.inj he
 exact R.lin.ab hx' hy' (Prod.ext (ha ea) (hb (Prod.mk.inj e).1))
def atPos(i:Fin m)(x:E2):E2:=if h:∃y∈R.P,R.code y=R.code x∧R.pos y=i then h.choose else 0
lemma atPosEq{i:Fin m}{x y:E2}(hy:y∈R.P)
  (hc:R.code y=R.code x)(hi:R.pos y=i):R.atPos i x=y:=by
 have h:∃z∈R.P,R.code z=R.code x∧R.pos z=i:=⟨y,hy,hc,hi⟩
 unfold atPos
 rw[dif_pos h]
 exact R.unique _ h.choose_spec.1 _ hy (h.choose_spec.2.1.trans hc.symm)
  (h.choose_spec.2.2.trans hi.symm)
def matchAt(U:Fset E2)(i j:Fin m)(hne:i≠j)
  (hp:∀x∈U,x∈R.P∧R.pos x=i ∧
   ∃y∈R.P,R.code y=R.code x∧R.pos y=j):Partners U:=by
 have h (x)(hx:x∈U):
   R.code (R.atPos j x)=R.code x∧R.pos (R.atPos j x)=j:=by
  obtain⟨y,hy,hc,hi⟩:=(hp x hx).2.2
  rw[R.atPosEq hy hc hi]
  exact⟨hc,hi⟩
 refine⟨R.atPos j,?_,?_⟩
 ·intro x hx y hy he
  have hc:=(h x hx).1
  rw[he] at hc
  exact R.unique _ (hp _ hx).1 _ (hp _ hy).1 (hc.symm.trans (h y hy).1)
   ((hp _ hx).2.1.trans (hp _ hy).2.1.symm)
 ·intro x hx y hy he
  exact hne ((hp x hx).2.1.symm.trans ((congrArg R.pos he).trans (h y hy).2))
def Slot(i j:Fin m)(x y:E2):Prop:=x∈R.P∧R.pos x=i∧y∈R.P∧R.code y=R.code x∧R.pos y=j
lemma slotAlt{i j:Fin m}{x y:E2}(h:R.Slot i j x y):y=R.atPos j x:=(R.atPosEq h.2.2.1 h.2.2.2.1 h.2.2.2.2).symm
def ofSls(U:Fset E2)(i j:Fin m)(hne:i≠j)
  (h:∀x∈U,∃y,R.Slot i j x y):Partners U:=R.matchAt U i j hne (fun x hx=>by
  obtain⟨y,hx,hi,hy,hc,hj⟩:=h x hx
  exact⟨hx,hi,y,hy,hc,hj⟩)
lemma liftOfShape(T:Fset Box) (s:Shape m)
  (h:∀i∈T,HasShape (R.idxs i) s):
  ∃U:Fset E2,T.card<=U.card∧Nonempty (Lift F U):=by
 by_cases ht:T.Nonempty
 ·obtain⟨i,hi⟩:=ht
  obtain⟨_,_,_,ha,hb,hc⟩:=h i hi
  let U:=S.filter fun z=>R.box z∈T∧R.index z=s.1
  have hu:∀z∈U,z∈S∧R.box z∈T∧R.index z=s.1:=
   fun _ hz=>memFilt.mp hz
  have h₁ (z) (hz:z∈U):∃w∈S,R.Slot s.1.1 s.2.1 (F.a z) (F.a w) ∧
    F.b w=F.b z∧R.Slot s.1.2.2 s.2.2.2 (F.c z) (F.c w):=by
   obtain⟨hs,ht,he⟩:=hu _ hz
   obtain⟨w,hw,hc,hi⟩:=R.memIdxs.mp (h _ ht).2.1
   have hb:=(R.sameBox hw hs hc).2.1
   change R.index z=(s.1.1,s.1.2.1,s.1.2.2) at he
   simp only[box,index,triple,Prod.mk.injEq] at he hc hi
   obtain⟨p,_,q⟩:=R.mem _ hs
   obtain⟨p',_,q'⟩:=R.mem _ hw
   exact⟨w,hw,⟨p,he.1,p',hc.1,hi.1⟩,hb (hi.2.1.trans he.2.1.symm),
    ⟨q,he.2.2,q',hc.2.2,hi.2.2⟩⟩
  have h₂ (z) (hz:z∈U):∃w∈S,F.a w=F.a z ∧
    R.Slot s.1.2.1 s.2.2.1 (F.b z) (F.b w)∧R.Slot s.1.2.2 s.2.2.2 (F.c z) (F.c w):=by
   obtain⟨hs,ht,he⟩:=hu _ hz
   obtain⟨w,hw,hc,hi⟩:=R.memIdxs.mp (h _ ht).2.2.1
   have ha:=(R.sameBox hw hs hc).1
   change R.index z=(s.1.1,s.1.2.1,s.1.2.2) at he
   simp only[box,index,triple,Prod.mk.injEq] at he hc hi
   obtain⟨_,p,q⟩:=R.mem _ hs
   obtain⟨_,p',q'⟩:=R.mem _ hw
   exact⟨w,hw,ha (hi.1.trans he.1.symm),⟨p,he.2.1,p',hc.2.1,hi.2.1⟩,
    ⟨q,he.2.2,q',hc.2.2,hi.2.2⟩⟩
  let A:=R.ofSls (U.image F.a) _ _ ha (fun _ hx=>by
   obtain⟨z,hz,rfl⟩:=inImg.mp hx
   obtain⟨w,_,hs,_⟩:=h₁ z hz
   exact⟨_,hs⟩)
  let B:=R.ofSls (U.image F.b) _ _ hb (fun _ hx=>by
   obtain⟨z,hz,rfl⟩:=inImg.mp hx
   obtain⟨w,_,_,hs,_⟩:=h₂ z hz
   exact⟨_,hs⟩)
  let C:=R.ofSls (U.image F.c) _ _ hc (fun _ hx=>by
   obtain⟨z,hz,rfl⟩:=inImg.mp hx
   obtain⟨w,_,_,_,hs⟩:=h₁ z hz
   exact⟨_,hs⟩)
  refine⟨U,?_,⟨⟨fun z hz=>R.sub (hu z hz).1,A,B,C,?_,?_⟩⟩⟩
  ·apply card_le_card_of_surjOn R.box
   intro i hi
   obtain⟨z,hz,he,hj⟩:=R.memIdxs.mp (h i hi).1
   exact⟨z,memFilt.mpr ⟨hz,he.symm ▸ hi,hj⟩,he⟩
  ·intro z hz
   obtain⟨w,hw,hp,he,hq⟩:=h₁ z hz
   exact⟨w,R.sub hw,R.slotAlt hp,he,R.slotAlt hq⟩
  ·intro z hz
   obtain⟨w,hw,he,hp,hq⟩:=h₂ z hz
   exact⟨w,R.sub hw,he,R.slotAlt hp,R.slotAlt hq⟩
 ·have hs:Partners ∅:=⟨id,Set.injOn_id _,by simp⟩
  have ht':T=∅:=not_nonempty_iff_eq_empty.mp ht
  refine⟨∅,by simp[ht'],⟨⟨empty_subset _,?_,?_,?_,by simp,by simp⟩⟩⟩ <;>
   rw[image_empty] <;> exact hs
end Numbering
end
end
section
open SimpleGraph SimpleGraph.TripartiteFromTriangles
variable{m:ℕ}
lemma idxsBd(T:Fset (Triple (Fin m))) [ExplicitDisjoint T]:
  T.card <= m^2:=by
 have h:T.card<=(univ:Fset (Fin m × Fin m)).card:=by
  apply card_le_card_of_injOn (fun t=>(t.1,t.2.1)) (fun _ _ => mem_univ _)
  rintro⟨a,b,c⟩ h₁ ⟨x,y,z⟩ h₂ h
  obtain⟨rfl,rfl⟩:=Prod.mk.inj h
  exact Prod.ext rfl (Prod.ext rfl (ExplicitDisjoint.inj₂ h₁ h₂))
 simpa[card_univ,Fintype.card_prod,Fintype.card_fin,sq] using h
lemma crnThresh(δ:ℝ)(hδ:0<δ):
  ∃N:ℕ,∀m:ℕ,N<=m->∀T:Fset (Triple (Fin m)),ExplicitDisjoint T ->
   δ*(m:ℝ)^2<=T.card->∃s:Shape m,HasShape T s:=by
 let c:=triangleRemovalBound (δ/9)
 have hc:0<c:=triangleRemovalBound_pos (by positivity)
 obtain⟨N,hN⟩:=exists_nat_gt (1/c)
 refine⟨N,?_⟩
 intro m hm T hd hT
 have ht:1<(m:ℝ)*c:=(div_lt_iff₀ hc).mp (hN.trans_le (Nat.cast_le.mpr hm))
 by_contra hn
 have:NoAccidental T:=by
  constructor
  intro a a' b b' c c' h₁ h₂ h₃
  by_contra! h
  exact hn ⟨((a,b,c'),(a',b',c)),h₃,h₁,h₂,h.1,h.2.1,h.2.2.symm⟩
 have hfar:(graph T).FarFromTriangleFree (δ/9):=by
  apply farFromTriangleFree
  simp only[Fintype.card_fin]
  push_cast
  exact le_trans (le_of_eq (by ring)) hT
 have hbound:=hfar.le_card_cliqueFinset
 rw[card_triangles] at hbound
 have hsup:(T.card:ℝ)<=(m:ℝ)^2:=by exact_mod_cast idxsBd T
 apply(hbound.trans hsup).not_gt
 calc
  _<(m:ℝ)*c*(m:ℝ)^2:=by
   simpa only[one_mul] using mul_lt_mul_of_pos_right ht (sq_pos_of_pos (pos_of_mul_pos_left (zero_lt_one.trans ht) hc.le))
  _=c*(m:ℝ)^3:=by ring
  _<=_:=by
   change c*(m:ℝ)^3<=c*_
   gcongr
   simp only[Fintype.card_sum,Fintype.card_fin]
   omega
namespace Numbering
variable{F:Fam}{S:Fset E2}(R:Numbering F S m)
lemma disjointIdxs(i:Box):ExplicitDisjoint (R.idxs i) where
 inj₀:=by
  intro a b c a' h₁ h₂
  let⟨x,hx,cx,ex⟩:=R.memIdxs.mp h₁
  let⟨y,hy,cy,ey⟩:=R.memIdxs.mp h₂
  let⟨_,hb,hc⟩:=R.sameBox hx hy (cx.trans cy.symm)
  simp only[index,triple,Prod.mk.injEq] at ex ey
  have e:=R.lin.bc hx hy
   (Prod.ext (hb (ex.2.1.trans ey.2.1.symm)) (hc (ex.2.2.trans ey.2.2.symm)))
  subst y
  exact ex.1.symm.trans ey.1
 inj₁:=by
  intro a b c b' h₁ h₂
  let⟨x,hx,cx,ex⟩:=R.memIdxs.mp h₁
  let⟨y,hy,cy,ey⟩:=R.memIdxs.mp h₂
  let⟨ha,_,hc⟩:=R.sameBox hx hy (cx.trans cy.symm)
  simp only[index,triple,Prod.mk.injEq] at ex ey
  have e:=R.lin.ac hx hy
   (Prod.ext (ha (ex.1.trans ey.1.symm)) (hc (ex.2.2.trans ey.2.2.symm)))
  subst y
  exact ex.2.1.symm.trans ey.2.1
 inj₂:=by
  intro a b c c' h₁ h₂
  let⟨x,hx,cx,ex⟩:=R.memIdxs.mp h₁
  let⟨y,hy,cy,ey⟩:=R.memIdxs.mp h₂
  let⟨ha,hb,_⟩:=R.sameBox hx hy (cx.trans cy.symm)
  simp only[index,triple,Prod.mk.injEq] at ex ey
  have e:=R.lin.ab hx hy
   (Prod.ext (ha (ex.1.trans ey.1.symm)) (hb (ex.2.1.trans ey.2.1.symm)))
  subst y
  exact ex.2.2.symm.trans ey.2.2
def boxes:=S.image R.box
def large(δ:ℝ):=R.boxes.filter fun i=>δ*(m:ℝ)^2<=(R.idxs i).card
lemma boxesCnt(δ:ℝ)(hδ:0<=δ):
  (S.card:ℝ)<=δ*(m:ℝ)^2*R.boxes.card+(m:ℝ)^2*(R.large δ).card:=by
 have he:∑ i∈R.boxes,(R.idxs i).card=S.card:=by
  simp_rw [cardIdxs]
  unfold fiber
  rw[sum_card_fiberwise_eq_card_filter,filter_true_of_mem]
  exact fun _ hx=>inImgOf R.box hx
 calc
  _=∑ i∈R.boxes,((R.idxs i).card:ℝ):=by exact_mod_cast he.symm
  _<=∑ i∈R.boxes,(δ*(m:ℝ)^2 +
    if δ*(m:ℝ)^2<=(R.idxs i).card then (m:ℝ)^2 else 0):=by
   refine sumLe fun i _=>?_
   split_ifs with h
   ·apply le_add_of_nonneg_of_le (by positivity)
    have:=R.disjointIdxs i
    exact_mod_cast idxsBd (R.idxs i)
   ·rw[add_zero]
    exact le_of_not_ge h
  _=_:=by
   rw[sum_add_distrib,←sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
   unfold large
   ring
lemma many(hm:0 < m) (δ:ℝ) (hδ:0 < δ)
  (ht:∀T:Fset (Triple (Fin m)),ExplicitDisjoint T ->
   δ*(m:ℝ)^2 <= T.card -> ∃s:Shape m,HasShape T s):
  ∃U:Fset E2,Nonempty (Lift F U) ∧
   (S.card:ℝ) <= δ*(m:ℝ)^2 * R.boxes.card+(m:ℝ)^8 * U.card:=by
 have:NeZero m:=⟨hm.ne'⟩
 have hp:∀i ∈ R.large δ,∃s:Shape m,HasShape (R.idxs i) s:=
  fun i hi => ht _ (R.disjointIdxs i) (memFilt.mp hi).2
 choose! sh hsh using hp
 obtain⟨s,hs⟩:=popular (R.large δ) sh
 let T:=(R.large δ).filter fun i => sh i = s
 have hf (i) (hi:i ∈ T):HasShape (R.idxs i) s:=by
  obtain⟨hm,he⟩:=memFilt.mp hi
  rw[←he]
  exact hsh i hm
 obtain⟨U,hU,hL⟩:=R.liftOfShape T s hf
 have hc:Fintype.card (Shape m) = m^6:=by
  simp
  ring
 rw[hc] at hs
 have h:((R.large δ).card:ℝ)<=(m:ℝ)^6 * U.card:=by
  exact_mod_cast hs.trans (Nat.mul_le_mul_left _ hU)
 refine⟨U,hL,(R.boxesCnt δ hδ.le).trans (add_le_add le_rfl ?_)⟩
 exact(mulLeL h (sqNN _)).trans (le_of_eq (by ring))
end Numbering
end
lemma lightBd{ε δ:ℝ}(hδ:0<δ){A C M n t:ℕ}
  (hδ':δ*(((A:ℝ)+1)^2*((C:ℝ)+1))=ε/32)
  (h:M^2*t<=C*n^2):
  δ*(↑((A+1)*M):ℝ)^2*t<=ε/32*(n:ℝ)^2:=by
 have ht:(M:ℝ)^2*t<=((C:ℝ)+1)*(n:ℝ)^2:=by
  calc
   _<=(C:ℝ)*(n:ℝ)^2:=by exact_mod_cast h
   _<=_:=by gcongr;linarith
 calc
  _=δ*((A:ℝ)+1)^2*((M:ℝ)^2*t):=by push_cast;ring
  _<=δ*((A:ℝ)+1)^2*(((C:ℝ)+1)*(n:ℝ)^2):=by gcongr
  _=_:=by rw[←hδ'];ring
lemma liftDensity{ε s t u w:ℝ}{n m:ℕ}
  (hm:0 < m)(hs:ε/2*(n:ℝ)^2 <= s)
  (hc:s<=8*t)(ht:t <= w+(m:ℝ)^8 * u)(hw:w <= ε/32*(n:ℝ)^2):
  ε/32/(m:ℝ)^8*(n:ℝ)^2 <= u:=by
 rw[div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
 linarith
lemma step{σ:Type*} [NormedAddCommGroup σ] [NormedSpace ℝ σ] [ProperSpace σ] {b:ℕ} (h:SecPartition σ b)
  (ε:ℝ) (hε:0 < ε):
  ∃η:ℝ,0 < η ∧ ∃N:ℕ,∀n:ℕ,N <= n ->
  ∀(F:Fam) (v:E2->σ) (p:σ->σ->σ->Prop),
   F.sepd ->F.pts.card <= n ->Set.InjOn v ↑F.pts ->Net.Bound p b ->
   (∀z ∈ F.ctrs,p (v (F.a z)) (v (F.b z)) (v (F.c z))) ->
   ε*(n:ℝ)^2 <= F.ctrs.card ->
   ∃U:Fset E2,Nonempty (Lift F U) ∧ η*(n:ℝ)^2 <= U.card:=by
 let⟨A,C,hAC⟩:=h ε hε
 let δ:=ε/32/((A+1)^2*(C+1))
 have hδ:0 < δ:=by unfold δ;positivity
 let⟨K,hK⟩:=crnThresh δ hδ
 let M:=K+2
 let m:=(A+1)*M
 have hm:0 < m:=by unfold m M;positivity
 have hkm:=(show K <= M by unfold M;omega).trans
  (Nat.le_mul_of_pos_left M (Nat.succ_pos A))
 let⟨N,hN⟩:=hAC M (by unfold M;omega)
 refine⟨ε/32/m^8,by positivity,N,?_⟩
 intro n hn F v p sep hn' hv hp hz hd
 let⟨S,P,code,hs,hS,hP,hc,hB⟩:=hN n hn F v p sep hn' hv hp hz hd
 let⟨r,hr⟩:=numberFibers P code hm fun i =>
  (hc i).trans (Nat.mul_le_mul_right M (Nat.le_succ A))
 let⟨T,ht,hT,hlin⟩:=linearize hs
 let R:Numbering F T m:=⟨P,code,r,ht.trans hs,fun z hz => hP _ (ht hz),hr,hlin⟩
 let⟨U,hU,hu⟩:=R.many hm δ hδ (hK m hkm)
 exact⟨U,hU,liftDensity hm hS (by exact_mod_cast hT) hu (lightBd hδ (div_mul_cancel₀ _ (by positivity)) (by
  exact(Nat.mul_le_mul_left _ (cardLe (image_mono (f:=R.box) ht))).trans hB))⟩
end Corner
end RC
end

section
open Finset Filter EuclideanGeometry
open scoped ComplexConjugate Classical
namespace RC
def OnUnit{K:Type*}[Field K](τ:K ≃+* K)(x u:K):Prop:=(x-u)*(τ x-τ u)=1
structure HugeTable(K:Type*) [Field K] (τ:K ≃+* K) where
 a:Fset ℝ->K
 b:Fset ℝ->K
 c:Fset ℝ->K
 z:Fset ℝ->Fset ℝ->K
 ia:Inj a
 ib:Inj b
 ic:Inj c
 iz:∀ {I J I' J'},Disjoint I J->Disjoint I' J'->z I J=z I' J'->I=I'∧J=J'
 sep:∀I J,a I≠b J∧a I≠c J∧b I≠c J
 incidence:∀I J,Disjoint I J->OnUnit τ (a I) (z I J)∧OnUnit τ (b J) (z I J) ∧
  OnUnit τ (c (I∪J)) (z I J)
namespace Lift
def pt(p:E2):ℂ:=⟨p 0,p 1⟩
lemma ptInj:Inj pt:=by
 intro p q e
 apply PiLp.ext
 exact Fin.forall_fin_two.mpr ⟨congrArg Complex.re e,congrArg Complex.im e⟩
lemma ptUnit{p x:E2}(h:dist p x=1):
  (pt p-pt x)*(conj (pt p)-conj (pt x))=1:=by
 have h':=EuclideanSpace.dist_sq_eq p x
 rw[h,one_pow,Fin.sum_univ_two,Real.dist_eq,Real.dist_eq,sq_abs,sq_abs] at h'
 rw[←map_sub,Complex.mul_conj,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
  ←sq,←sq,←Complex.ofReal_one]
 exact congrArg Complex.ofReal h'.symm
def index(S:Fset ℝ)(x:ℝ):ℕ:=if h:x∈S then (S.equivFin ⟨x,h⟩).val else S.card
lemma idxInj(S:Fset ℝ):Set.InjOn (index S) S:=by
 intro x hx y hy e
 change x∈S at hx
 change y∈S at hy
 rw[index,index,dif_pos hx,dif_pos hy] at e
 exact congrArg Subtype.val (S.equivFin.injective (Fin.ext e))
def code(S I:Fset ℝ):=I.image (index S)
lemma codeSub{S I:Fset ℝ}(h:I⊆S):code S I⊆range S.card:=by
 refine image_subset_iff.mpr fun x hx=>mem_range.mpr ?_
 rw[index,dif_pos (h hx)]
 exact Fin.isLt _
lemma codeInj{S I J:Fset ℝ} (hi:I⊆S) (hj:J⊆S) (he:code S I=code S J):
  I=J:=by
 ext x
 constructor
 ·intro hx
  let⟨y,hy,e'⟩:=inImg.mp (he ▸ (inImgOf _ hx):index S x∈code S J)
  exact(idxInj S (hj hy) (hi hx) e') ▸ hy
 ·intro hx
  let⟨y,hy,e'⟩:=inImg.mp (he.symm ▸ (inImgOf _ hx):index S x∈code S I)
  exact(idxInj S (hi hy) (hj hx) e') ▸ hy
lemma coded{S I J:Fset ℝ} (hi:I⊆S) (hj:J⊆S) (hd:Disjoint I J):
  (code S I,code S J)∈Cls S.card:=by
 refine⟨codeSub hi,codeSub hj,disjoint_left.mpr ?_⟩
 intro k hk hk'
 obtain⟨x,hx,rfl⟩:=inImg.mp hk
 obtain⟨y,hy,e⟩:=inImg.mp hk'
 exact disjoint_left.mp hd hx ((idxInj S (hj hy) (hi hx) e) ▸ hy)
def U:Ultrafilter (Fset ℝ):=Ultrafilter.of atTop
abbrev K:=Germ (U:Filter (Fset ℝ)) ℂ
lemma later(I:Fset ℝ):∀ᶠ S in (U:Filter (Fset ℝ)),I⊆S:=(evGe I).filter_mono (Ultrafilter.of_le atTop)
def up(f:Fset ℝ->ℂ):K:=(f:K)
def conjLift:K ≃+* K where
 toFun:=Germ.map conj
 invFun:=Germ.map conj
 left_inv:=fun z=>Germ.inductionOn z fun f=>by
  refine Germ.coe_eq.mpr (Eventually.of_forall fun S=>?_)
  exact star_star (f S)
 right_inv:=fun z=>Germ.inductionOn z fun f=>by
  refine Germ.coe_eq.mpr (Eventually.of_forall fun S=>?_)
  exact star_star (f S)
 map_mul':=fun x y=>Germ.inductionOn₂ x y fun f g=>by
  refine Germ.coe_eq.mpr (Eventually.of_forall fun S=>?_)
  exact map_mul conj (f S) (g S)
 map_add':=fun x y=>Germ.inductionOn₂ x y fun f g=>by
  refine Germ.coe_eq.mpr (Eventually.of_forall fun S=>?_)
  exact map_add conj (f S) (g S)
lemma one{f g:Fset ℝ->E2}
  (h:∀ᶠ S in (U:Filter (Fset ℝ)),dist (f S) (g S)=1):
  OnUnit conjLift (up fun S=>pt (f S)) (up fun S=>pt (g S)):=by
 exact Germ.coe_eq.mpr (h.mono fun S hS=>ptUnit hS)
def vertex(g:ℕ->Fset ℕ->E2)(I:Fset ℝ):=up fun S=>pt (g S.card (code S I))
lemma vertexInj(g:ℕ->Fset ℕ->E2)
  (h:∀k,Set.InjOn (g k) {I | I⊆range k}):
  Inj (vertex g):=by
 intro I J e
 obtain⟨S,hI,hJ,he⟩:=((later I).and ((later J).and (Germ.coe_eq.mp e))).exists
 exact codeInj hI hJ (h _ (codeSub hI) (codeSub hJ) (ptInj he))
lemma vertexNe(g g':ℕ ->Fset ℕ->E2)
  (h:∀k I J,I ⊆ range k ->J ⊆ range k ->g k I ≠ g' k J) (I J:Fset ℝ):
  vertex g I ≠ vertex g' J:=by
 intro e
 obtain⟨S,hI,hJ,he⟩:=((later I).and ((later J).and (Germ.coe_eq.mp e))).exists
 exact h _ _ _ (codeSub hI) (codeSub hJ) (ptInj he)
def liftTable(H:∀k,PhysTable k):HugeTable K conjLift where
 a:=vertex fun k=>(H k).a
 b:=vertex fun k=>(H k).b
 c:=vertex fun k=>(H k).c
 z I J:=up fun S=>pt ((H S.card).z (code S I,code S J))
 ia:=vertexInj _ fun k=>(H k).ia
 ib:=vertexInj _ fun k=>(H k).ib
 ic:=vertexInj _ fun k=>(H k).ic
 iz:=by
  intro I J I' J' hd hd' e
  obtain⟨S,hi,hj,hi',hj',he⟩:=((later I).and ((later J).and ((later I').and
   ((later J').and (Germ.coe_eq.mp e))))).exists
  obtain⟨e₁,e₂⟩:=Prod.mk.inj ((H _).iz (coded hi hj hd) (coded hi' hj' hd') (ptInj he))
  exact⟨codeInj hi hi' e₁,codeInj hj hj' e₂⟩
 sep I J:=⟨vertexNe _ _ (fun k i j hi hj=>((H k).sep i j hi hj).1) I J,
  vertexNe _ _ (fun k i j hi hj=>((H k).sep i j hi hj).2.1) I J,
  vertexNe _ _ (fun k i j hi hj=>((H k).sep i j hi hj).2.2) I J⟩
 incidence I J hd:=by
  have h:=((later I).and (later J)).mono
   (fun S hs=>(H S.card).incidence _ (coded hs.1 hs.2 hd))
  refine⟨one (h.mono fun _ hx=>hx.1),one (h.mono fun _ hx=>hx.2.1),one ?_⟩
  filter_upwards[h] with S hS
  simpa only[code,image_union] using hS.2.2
open Polynomial
def scalars:ℂ →+* K where
 toFun:=Germ.const
 map_zero':=rfl
 map_one':=rfl
 map_add' _ _:=rfl
 map_mul' _ _:=rfl
instance instCharZero:CharZero K where
 cast_injective:=by
  intro m n e
  have e':scalars (m:ℂ)=scalars (n:ℂ):=by simpa using e
  exact Nat.cast_injective (scalars.injective e')
lemma algClosed:IsAlgClosed K:=by
 let ρ:(Fset ℝ→ℂ) →+* K:=Germ.coeRingHom _
 apply IsAlgClosed.of_exists_root
 intro p hmon hir
 obtain⟨f,rfl⟩:=Polynomial.map_surjective ρ (fun y=>Germ.inductionOn y fun f=>⟨f,rfl⟩) p
 let n:=(f.map ρ).natDegree
 have he:ρ (f.coeff n)=1:=by rw[←coeff_map];exact hmon
 let φ:=Pi.evalRingHom (fun _:Fset ℝ=>ℂ)
 have ex (S:Fset ℝ):∃r:ℂ,f.coeff n S≠1∨(f.map (φ S)).eval r=0:=by
  by_cases h:f.coeff n S=1
  ·have h':(f.map (φ S)).coeff n≠0:=by
    rw[coeff_map]
    exact h.trans_ne one_ne_zero
   obtain⟨r,hr⟩:=IsAlgClosed.exists_root (f.map (φ S))
    (degree_ne_of_natDegree_ne ((hmon.natDegree_pos_of_not_isUnit hir.not_isUnit).trans_le (le_natDegree_of_ne_zero h')).ne')
   exact⟨r,Or.inr hr⟩
  ·exact⟨0,Or.inl h⟩
 choose r hr using ex
 refine⟨ρ r,?_⟩
 rw[eval_map,eval₂_at_apply]
 apply Germ.coe_eq.mpr
 filter_upwards[(Germ.coe_eq.mp he)] with S hS
 have e:=(hr S).resolve_left (not_not.mpr hS)
 rw[eval_map] at e
 change φ S (f.eval r)=0
 rw[←eval₂_at_apply]
 exact e
lemma finObstruction
  (impossible:∀(L:Type)[Field L][CharZero L][IsAlgClosed L]
   (τ:L ≃+* L),Function.Involutive τ->HugeTable L τ->False):
  ∃k:ℕ,IsEmpty (PhysTable k):=by
 by_contra! h
 have:=algClosed
 exact impossible K conjLift (fun z=>conjLift.left_inv z) (liftTable fun k=>Classical.choice (h k))
end Lift
end RC
end

end
