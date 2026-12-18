import Conjectures.Erdos.P124.Part47
-- Adapted from https://conjectures.io/results/1d135701-6935-4607-853d-8f4d1301e859
section EPFReachAnn
open Finset Filter
open scoped Classical

variable {B S T : Finset ℕ} {a b k i j l n m r s u v z d g H A W C J K L q e w : ℕ}
    {X : Finset ℝ} {M : efsMeta} {t : ℝ → ℕ} {x : ℝ} {y : ℕ → ℝ}
    {f : Fin r → ℝ} {σ : Fin r → ℤ}

def efjBand (q e : ℕ) : Prop := q/4 ≤ e ∧ e < q/4+q/8

noncomputable def efjNear (S : Finset ℕ) :=
  S.biUnion fun i => Icc (i-1) (i+1)

lemma efj_near_card (S : Finset ℕ) : (efjNear S).card ≤ 3*S.card := by
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _i ∈ S, 3 := sum_le_sum (by intro i _;rw [Nat.card_Icc];omega)
    _ = _ := by simp [mul_comm]

lemma efj_radius (hl : 2^e ≤ 2*w) (hu : w < 4*2^e) :
    e ≤ Nat.log 2 w + 1 ∧ Nat.log 2 w ≤ e+1 := by
  have hw : w ≠ 0 := by have := Nat.two_pow_pos e;omega
  have hi := Nat.lt_pow_succ_log_self (by decide : 1 < 2) w
  rw [pow_succ'] at hi
  have he : 2^e < 2^(Nat.log 2 w+2) := by rw [pow_add];omega
  have he' : e < Nat.log 2 w+2 := lt_of_not_ge (fun h => he.not_ge (Nat.pow_le_pow_right (by decide) h))
  have hl' := Nat.log_lt_of_lt_pow hw (show w < 2^(e+2) by rw [pow_add];omega)
  omega

lemma efj_near (hl : 2^e ≤ 2*w) (hu : w < 4*2^e)
    (hs : Nat.log 2 w ∈ S) : e ∈ efjNear S := by
  obtain ⟨h₁,h₂⟩ := efj_radius hl hu
  exact mem_biUnion.mpr ⟨_,hs,mem_Icc.mpr (by omega)⟩

lemma efj_ann (hu : s ≤ w) (hl : 2^e ≤ 2*(w-s))
    (hw : w ∈ S) : ecAnn S s (Nat.log 2 (w-s)) := by
  have hs : w-s ≠ 0 := by have := Nat.two_pow_pos e;omega
  have h₁ := Nat.pow_log_le_self 2 hs
  have h₂ := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (w-s)
  rw [pow_succ'] at h₂
  exact ⟨w,hw,by omega,by omega⟩

lemma efj_room (hj : j < v) (hd : ecDepth v i = ecDepth v j)
    (hq : q ≤ Nat.log 2 (j-i)) (he : 2*e ≤ q) :
    j+2^e ≤ v := by
  have h₁ := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (Nat.log 2 (v-i)+1)
  have h₂ := Nat.pow_log_le_self 2 (show Nat.log 2 (v-j)+1 ≠ 0 by omega)
  unfold ecDepth at hd
  rw [hd,pow_succ'] at h₁
  have h₃ : Nat.log 2 (j-i) ≤ Nat.log 2 (v-i) := Nat.log_mono_right (by omega)
  have h₄ : e ≤ Nat.log 2 (v-j) := by omega
  have h₅ := (Nat.pow_le_pow_right (by decide : 0 < 2) h₄).trans
    (Nat.pow_log_le_self _ (by omega))
  omega

end EPFReachAnn

section EPFReachTime
open Finset Filter
open scoped Classical

variable {B S T : Finset ℕ} {a b k i j l n m r s u v z d g H A W C J K L q e w : ℕ}
    {X : Finset ℝ} {M : efsMeta} {t : ℝ → ℕ} {x : ℝ} {y : ℕ → ℝ}
    {f : Fin r → ℝ} {σ : Fin r → ℤ}

structure efjFrame (B : Finset ℕ) (u v i j z W r : ℕ) : Prop where
  large : 64 ≤ 2^z
  lag : W+esbLag B r ≤ 2^z/4
  base : u ≤ i
  start : i ≤ u+2^(2^z/4)
  later : i+2^(2^z) ≤ j
  room : j+2^(2^z/2) ≤ v

structure efjClip (B : Finset ℕ) (u v i j z W r e : ℕ) : Prop where
  band : 2^z/4 ≤ e ∧ e+2 ≤ 2^z/2
  lag : W+esbLag B r ≤ 2^e
  base : u ≤ i
  start : i ≤ u+2^e
  later : i+8*2^e ≤ j
  room : j+4*2^e ≤ v

lemma efj_clip (h : efjFrame B u v i j z W r) (he : efjBand (2^z) e) :
    efjClip B u v i j z W r e := by
  obtain ⟨hl,ha,hu,hi,hj,hv⟩ := h
  obtain ⟨he,hf⟩ := he
  have he' : e < 2^e := Nat.lt_two_pow_self
  refine ⟨⟨he,by omega⟩,by omega,hu,
    hi.trans (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) he) _),?_,?_⟩
  · have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : e+3 ≤ 2^z)
    rw [pow_add] at this
    omega
  have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : e+2 ≤ 2^z/2)
  rw [pow_add] at this
  omega

lemma efj_scale (hz : z = Nat.log 2 (Nat.log 2 (j-i)))
    (hl : 128+8*(W+esbLag B r) ≤ Nat.log 2 (j-i))
    (hu : u ≤ i) (hi : i < b)
    (hj : j < v) (hd : ecDepth v i = ecDepth v j)
    (he : Nat.log 2 (b-u+1) < 3*(Nat.log 2 (j-i)/128)) :
    efjFrame B u v i j z W r ∧ Nat.log 2 (b-u+1) < 2^z/4 := by
  have hp := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (Nat.log 2 (j-i))
  rw [←hz,pow_succ'] at hp
  have hq : 2^z ≤ Nat.log 2 (j-i) := by
    rw [hz]; exact Nat.pow_log_le_self _ (by omega)
  have he' : Nat.log 2 (b-u+1) < 2^z/4 := by omega
  have h₁ := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (b-u+1)
  have h₂ := Nat.pow_le_pow_right (by decide : 0 < 2) he'
  have h₃ : j-i ≠ 0 := by intro h;rw [h,Nat.log_zero_right] at hl; omega
  have h₄ := (Nat.pow_le_pow_right (by decide : 0 < 2) hq).trans (Nat.pow_log_le_self _ h₃)
  exact ⟨⟨by omega,by omega,hu,by omega,by omega,efj_room hj hd hq (by omega)⟩,he'⟩

end EPFReachTime

section EPFReachParcel
open Finset Filter
open scoped Classical

variable {B S T : Finset ℕ} {a b k i j l n m r s u v z d g H A W C J K L q e w : ℕ}
    {X : Finset ℝ} {M : efsMeta} {t : ℝ → ℕ} {x : ℝ} {y : ℕ → ℝ}
    {f : Fin r → ℝ} {σ : Fin r → ℤ}

noncomputable def efjQuota (B : Finset ℕ) (u v z : ℕ) (x : ℝ) :=
  (Ico (2^z/4) (2^z/2)).filter (ecAnn (epfSupport B u v x) u)

noncomputable def efjPaid (B : Finset ℕ) (u v z s : ℕ) (x : ℝ) :=
  (range (2^z)).filter (fun a =>
    u+2^a ≤ s + (s-u) ∧ ecAnn (insert v (epfSupport B u v x)) s a)

noncomputable def efjParcel (B : Finset ℕ) (u v j z s : ℕ) (x : ℝ) :=
  efjNear (efjQuota B u v z x ∪
    (epfSupport B u s x).image (fun w => Nat.log 2 (w-j)) ∪
    efjPaid B u v z s x ∪ {Nat.log 2 (s-j)})

lemma efj_parcel_card (hg : efsStage B u v g d K L X t M)
    (hc : M.h+M.p+1 ≤ 2*2^(z/2))
    (hq : ∀ x ∈ X, efsQuota (epfSupport B u v x) u z < 2^(z/2))
    (hx : x ∈ X) :
    (efjParcel B u v j z (t x) x).card ≤ 9*2^(z/2) := by
  have h₁ : (efjQuota B u v z x).card < 2^(z/2) := hq x hx
  have h₂ : ((epfSupport B u (t x) x).image (fun w => Nat.log 2 (w-j))).card ≤ M.h :=
    card_image_le.trans (hg.hidden x hx)
  have h₃ : (efjPaid B u v z (t x) x).card ≤ M.p := hg.paid x hx _
  refine (efj_near_card _).trans ?_
  apply le_trans (Nat.mul_le_mul_left _
    ((card_union_le _ _).trans (Nat.add_le_add_right
      ((card_union_le _ _).trans (Nat.add_le_add_right
        (card_union_le _ _) _)) _)))
  rw [card_singleton]; omega

lemma efj_parcel_first (h : efjClip B u v i j z W r e)
    (h₁ : i+2^e ≤ w) (h₂ : w < i+3*2^e) (hw : epfFires B x w) :
    e ∈ efjParcel B u v j z s x := by
  have hu := h.base
  have hi := h.start
  have h₃ := h.room
  have h₄ := h.later
  have h₅ := h.band
  have hl : 2^e ≤ 2*(w-u) := by omega
  have hh : w-u < 4*2^e := by omega
  have h₆ := (efj_radius hl hh).2
  have h₇ : e ≤ Nat.log 2 (w-u) := Nat.le_log_of_pow_le (by decide) (by omega)
  apply efj_near hl hh
  refine mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr
    ⟨mem_Ico.mpr (by omega),efj_ann (by omega) hl ?_⟩)))
  exact mem_filter.mpr ⟨mem_Ico.mpr (by omega),hw⟩

end EPFReachParcel

section EPFReachCross
open Finset Filter
open scoped Classical

variable {B S T : Finset ℕ} {a b k i j l n m r s u v z d g H A W C J K L q e w : ℕ}
    {X : Finset ℝ} {M : efsMeta} {t : ℝ → ℕ} {x : ℝ} {y : ℕ → ℝ}
    {f : Fin r → ℝ} {σ : Fin r → ℤ}

lemma efj_parcel_late (h : efjClip B u v i j z W r e)
    (hs : j ≤ s+W) (h₁ : j+2^e ≤ w) (h₂ : w < j+3*2^e) (hw : epfFires B x w) :
    e ∈ efjParcel B u v j z s x := by
  have hu := h.base
  have h₃ := h.room
  have h₄ := h.later
  have h₅ := h.band
  have h₆ := h.lag
  by_cases hh : w < s
  · apply efj_near (w:=w-j) (by omega) (by omega)
    exact mem_union_left _ (mem_union_left _ (mem_union_right _
      (mem_image.mpr ⟨w,mem_filter.mpr ⟨mem_Ico.mpr (by omega),hw⟩,rfl⟩)))
  by_cases hc : 2^e ≤ 2*(s-j)
  · apply efj_near hc (by omega)
    exact mem_union_right _ (mem_singleton_self _)
  have hl : 2^e ≤ 2*(w-s) := by omega
  have hr : w-s < 4*2^e := by omega
  have h₇ := (efj_radius hl hr).2
  have h₈ := Nat.pow_le_pow_right (by decide : 0 < 2) h₇
  rw [pow_succ'] at h₈
  apply efj_near hl hr
  refine mem_union_left _ (mem_union_right _ (mem_filter.mpr
    ⟨mem_range.mpr (by omega),by omega,efj_ann (by omega) hl ?_⟩))
  exact mem_insert_of_mem (mem_filter.mpr ⟨mem_Ico.mpr (by omega),hw⟩)

noncomputable def efjCells (B : Finset ℕ) (u v j z : ℕ) (t : ℝ → ℕ)
    (f : Fin r → ℝ) :=
  univ.biUnion (fun a => efjParcel B u v j z (t (f a)) (f a))

lemma efj_cells_card (hg : efsStage B u v g d K L X t M)
    (hc : M.h+M.p+1 ≤ 2*2^(z/2))
    (hq : ∀ x ∈ X, efsQuota (epfSupport B u v x) u z < 2^(z/2))
    (hh : ejOffer X t u v W r b f σ) :
    (efjCells B u v j z t f).card ≤ r*(9*2^(z/2)) := by
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _i : Fin r, 9*2^(z/2) :=
      sum_le_sum (fun a _ => efj_parcel_card hg hc hq (hh.rows a))
    _ = _ := by simp

lemma efj_cells (h : efjClip B u v i j z W r e)
    (hb : ∀ b∈B, 2≤b) (hh : ejOffer X t u v W r b f σ)
    (hs : s = i ∨ (s = j ∧ j ≤ b))
    (hw : s+2^e ≤ w) (hw' : w < s+2*2^e) (hf : epfFires B (emAngle σ f) w) :
    e ∈ efjCells B u v j z t f := by
  obtain ⟨c,hc,m,hm,hf⟩ := esb_witness hb hh.signs hf
  rw [Fintype.card_fin,mem_Ico] at hm
  have hl := h.lag
  refine mem_biUnion.mpr ⟨c,mem_univ _,?_⟩
  rcases hs with rfl|⟨rfl,hj⟩
  · exact efj_parcel_first h (by omega) (by omega) hf
  exact efj_parcel_late h (hj.trans (hh.active c hc)) (by omega) (by omega) hf

end EPFReachCross

section EPFReachGate
open Finset Filter
open scoped Classical

variable {B S T : Finset ℕ} {a b k i j l n m r s u v z d g H A W C J K L q e w : ℕ}
    {X : Finset ℝ} {M : efsMeta} {t : ℝ → ℕ} {x : ℝ} {y : ℕ → ℝ}
    {f : Fin r → ℝ} {σ : Fin r → ℤ}

lemma efj_root {h : ℕ} (hh : h^2 ≤ 2^z) : h ≤ 2*2^(z/2) := by
  by_contra! h'
  have h₁ := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : z ≤ 2*(z/2)+2)
  rw [pow_add,mul_comm 2 (z/2),pow_mul] at h₁
  have h₂ := Nat.pow_lt_pow_left h' (show 2 ≠ 0 by decide)
  linarith only [hh,h₁,h₂]

lemma efj_gate (hg : efsStage B u v g d K L X t M) (hK : 1 ≤ K)
    (h : efjFrame B u v i j z W r)
    (he : Nat.log 2 (b-u+1) < 2^z/4)
    (hi : ejOffer X t u v W r b f σ)
    (hj : ∃ x ∈ X, j ≤ t x + W) :
    M.h+M.p+1 ≤ 2*2^(z/2) ∧
    ∀ x ∈ X, efsQuota (epfSupport B u v x) u z < 2^(z/2) := by
  obtain ⟨a,_,ha⟩ := hi.least
  obtain ⟨x,hx,hx'⟩ := hj
  have hh := hg.cap _ (hi.rows a) _ hx
  have h₁ : Nat.log 2 (t (f a)-u+1) < 2^z/4 :=
    (Nat.log_mono_right (by omega)).trans_lt he
  have h₂ : j ≥ u+2^(2^z) :=
    (Nat.add_le_add_right h.base _).trans h.later
  have h₃ : 2*2^(2^z/4) ≤ 2^(2^z) := by
    rw [←pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by have := h.large;omega)
  have h₄ : W ≤ 2^(2^z/4) :=
    (Nat.le_add_right W _).trans (h.lag.trans Nat.lt_two_pow_self.le)
  have h₅ : 2^z/4 ≤ Nat.log 2 (t x-u+1) :=
    Nat.le_log_of_pow_le (by decide) (by omega)
  have hc : K*(M.h+M.p+1)^2 ≤ 2^z := by omega
  exact ⟨efj_root ((Nat.le_mul_of_pos_left _ hK).trans hc),
    fun y hy => hg.quota _ hy _ hx _ hc (by omega)⟩

lemma efj_offer_late (h : ejOffer X t u v W r b f σ) (hb : j ≤ b) :
    ∃ x ∈ X, j ≤ t x + W := by
  obtain ⟨a,h₁,_⟩ := h.least
  exact ⟨_,h.rows a,hb.trans (h.active _ h₁)⟩

end EPFReachGate

section EPFReachBurst
open Finset Filter
open scoped Classical

variable {B S T : Finset ℕ} {a b k i j l n m r s u v z d g H A W C J K L q e w : ℕ}
    {X : Finset ℝ} {M : efsMeta} {t : ℝ → ℕ} {x : ℝ} {y : ℕ → ℝ}
    {f : Fin r → ℝ} {σ : Fin r → ℤ}

def efjEvent (B : Finset ℕ) (u v i j l : ℕ) (y : ℕ → ℝ) (e : ℕ) : Prop :=
  ecAnn (epfSupport B u v (y i)) i e ∨ ecAnn (epfSupport B u v (y j)) j e ∨
    ecAnn (epfSupport B u v (y l)) j e

lemma efj_burst (hl : ecLaw B a b C) (hf : ecFallback a b C H)
    (hp : ecPool B k v A S y) (hi : i ∈ S) (hj : j ∈ S) (ht : l ∈ S)
    (hij : i < j) (hjl : j+C ≤ l)
    (hn : m+evCost H (Nat.log 2 (j-i)+1) ≤ n)
    (hd : i+2^n ≤ j) (hv : j+2^n ≤ v) :
    ∃ e, m ≤ e ∧ e < m+evCost H (Nat.log 2 (j-i)+1) ∧ efjEvent B k v i j l y e := by
  have h₁ := hp.right ht
  have h₂ := hp.left i hi
  have h₃ := hp.left j hj
  have h₄ := hl.burst (hp.link hi ht (by omega)) (hp.event _ hi)
    ((hp.quiet _ ht).mono h₂ (by omega)) (by omega) le_rfl (fun _ hw _ _ => hw)
  have h₅ := hl.burst (hp.link hj ht (by omega)) (hp.event _ hj)
    ((hp.quiet _ ht).mono h₃ hjl) (by omega) le_rfl (fun _ hw _ _ => hw)
  have h₆ := Nat.pow_le_pow_right (by decide : 0 < 2) hn
  have h₇ := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (j-i)
  obtain ⟨e,he,he',hh⟩ := hf i j v m (Nat.log 2 (j-i)+1) _ _
    (by omega) (h₇.le.trans (Nat.pow_le_pow_right (by decide) (by omega))) (by omega) h₄ h₅
  refine ⟨e,he,he',?_⟩
  rcases hh with ⟨w,hw,hw₁,hw₂⟩|⟨w,hw,hw₁,hw₂⟩
  · rcases mem_union.mp hw with hx|hx
    · exact Or.inl ⟨w,hx,hw₁,hw₂⟩
    have hu := hp.quiet _ ht _ hx (by omega)
    have hc := Nat.pow_le_pow_right (by decide : 0 < 2) (show e+1 ≤ n by omega)
    rw [pow_succ'] at hc
    omega
  rcases mem_union.mp hw with hx|hx
  · exact Or.inr (Or.inl ⟨w,hx,hw₁,hw₂⟩)
  exact Or.inr (Or.inr ⟨w,hx,hw₁,hw₂⟩)

lemma efj_force (hl : ecLaw B a b C) (hf : ecFallback a b C H)
    (hp : ecPool B k v A S y) (hi : i ∈ S) (hj : j ∈ S) (ht : l ∈ S)
    (hij : i < j) (hjl : j+C ≤ l)
    (h : efjFrame B u v i j z W r)
    (hc : ∀ e, efjBand (2^z) e → efjEvent B k v i j l y e → e ∈ T) :
    2^z/8 ≤ evCost H (Nat.log 2 (j-i)+1)*(T.card+1) := by
  have h₁ : i+2^(2^z/2) ≤ j :=
    (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) (Nat.div_le_self (2^z) 2)) _).trans h.later
  have h₂ : ((range (2^z/4+2^z/8)).filter (· ∈ T)).card ≤ T.card :=
    card_le_card (by intro i hi;exact (mem_filter.mp hi).2)
  apply le_trans _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right h₂ 1))
  refine ecCount_rate (evCost_pos _ _) ?_
  intro m hm
  obtain ⟨e,he,he',hh⟩ := efj_burst (m:=2^z/4+m) hl hf hp hi hj ht hij hjl
    (by omega) h₁ h.room
  exact ⟨e,he,by omega,hc e (by unfold efjBand;omega) hh⟩

end EPFReachBurst

section EPFReachTrack
open Finset Filter
open scoped Classical

variable {B S T : Finset ℕ} {a b k i j l n m r s u v z d g H A W C J K L q e w : ℕ}
    {X : Finset ℝ} {M : efsMeta} {t : ℝ → ℕ} {x : ℝ} {y : ℕ → ℝ}
    {f : Fin r → ℝ} {σ : Fin r → ℤ}

variable {c : ℕ → ℕ}

lemma efj_track (hg : efsStage B u v g d K L X t M) (hK : 1 ≤ K)
    (hl : ecLaw B a b C) (hf : ecFallback a b C H)
    (hp : ecPool B k v A S y) (hi : i ∈ S) (hj : j ∈ S) (ht : l ∈ S)
    (hij : i < j) (hjl : j+C ≤ l)
    (h : efjFrame B u v i j z W r)
    (he : Nat.log 2 (c i-u+1) < 2^z/4)
    (ho : ∀ i ∈ S, i < c i ∧ ∃ f σ, ejOffer X t u v W r (c i) f σ ∧ y i = emAngle σ f) :
    2^z/8 ≤ evCost H (Nat.log 2 (j-i)+1)*(3*(r*(9*2^(z/2)))+1) := by
  obtain ⟨_,f₁,σ₁,o₁,h₁⟩ := ho i hi
  obtain ⟨h₂',f₂,σ₂,o₂,h₂⟩ := ho j hj
  obtain ⟨h₃',f₃,σ₃,o₃,h₃⟩ := ho l ht
  obtain ⟨hc,hq⟩ := efj_gate hg hK h he o₁ (efj_offer_late o₂ h₂'.le)
  let T := efjCells B u v j z t f₁ ∪ efjCells B u v j z t f₂ ∪ efjCells B u v j z t f₃
  have ht' : T.card ≤ 3*(r*(9*2^(z/2))) := by
    have hc₁ := efj_cells_card (j:=j) hg hc hq o₁
    have hc₂ := efj_cells_card (j:=j) hg hc hq o₂
    have hc₃ := efj_cells_card (j:=j) hg hc hq o₃
    refine (card_union_le _ _).trans ((Nat.add_le_add (card_union_le _ _) (le_refl _)).trans ?_)
    omega
  apply le_trans _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right ht' 1))
  apply efj_force hl hf hp hi hj ht hij hjl h
  intro e he hev
  have hs := efj_clip h he
  unfold efjEvent at hev
  rw [h₁,h₂,h₃] at hev
  rcases hev with ⟨w,hw,ha,hb⟩|⟨w,hw,ha,hb⟩|⟨w,hw,ha,hb⟩
  · exact mem_union_left _ (mem_union_left _
      (efj_cells hs hl.radix o₁ (Or.inl rfl) ha hb (mem_filter.mp hw).2))
  · exact mem_union_left _ (mem_union_right _
      (efj_cells hs hl.radix o₂ (Or.inr ⟨rfl,h₂'.le⟩) ha hb (mem_filter.mp hw).2))
  exact mem_union_right _
    (efj_cells hs hl.radix o₃ (Or.inr ⟨rfl,by omega⟩) ha hb (mem_filter.mp hw).2)

end EPFReachTrack

section EPFReachFinish
open Finset Filter
open scoped Classical

variable {B S T : Finset ℕ} {a b k i j l n m r s u v z d g H A W C J K L q e w : ℕ}
    {X : Finset ℝ} {M : efsMeta} {t : ℝ → ℕ} {x : ℝ} {y : ℕ → ℝ}
    {f : Fin r → ℝ} {σ : Fin r → ℤ}

lemma efj_size (h r : ℕ) (hz : z = Nat.log 2 (Nat.log 2 h)) :
    3*(r*(9*2^(z/2)))+1 ≤ (54*r+1)*emWeight h^2 := by
  have h₁ : z ≤ Nat.log 2 (Nat.log 2 h+1) := by
    rw [hz]; exact Nat.log_mono_right (Nat.le_succ _)
  have h₂ : 2^(z/2) ≤ 2*emWeight h^2 := by
    rw [emWeight,←pow_mul,←pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h₃ := Nat.mul_le_mul_left r h₂
  have h₄ := one_le_pow₀ (emWeight_pos h) (n:=2)
  linarith only [h₃,h₄]

lemma efj_reaches (B : Finset ℕ) : ejReaches B := by
  intro C hC r W _
  obtain ⟨a,b,hl⟩ := hC
  obtain ⟨H,_,hf⟩ := ecFallback_exists (hl.radix a hl.left) (hl.radix b hl.right)
    hl.independent C
  obtain ⟨G,_,hG⟩ := emRadii H (32+2*(W+esbLag B r)) (4*(54*r+1))
  refine ⟨1,G,?_⟩
  intro K hK u v g d L X t M hg k A hu S y c hp ho i hi j hj l ht hij hjl hd
  by_contra! h
  have h₀ : G ≤ j-i := by have := Nat.log_le_self 2 (j-i);omega
  have hh := hG _ h₀
  let z := Nat.log 2 (Nat.log 2 (j-i))
  obtain ⟨hs,he⟩ := efj_scale (z:=z) (W:=W) (r:=r) (B:=B) rfl (by omega)
    (hu.trans (hp.start.trans (hp.left i hi))) (ho i hi).1 (hp.right hj) hd (by omega)
  have hr := efj_track hg hK hl hf hp hi hj ht hij hjl hs he ho
  have h₁ := hr.trans (Nat.mul_le_mul_left _ (efj_size _ r rfl))
  have h₂ : Nat.log 2 (j-i) < 2^(z+1) :=
    Nat.lt_pow_succ_log_self (by decide) _
  rw [pow_succ'] at h₂
  linarith only [hh,h₁,h₂,Nat.lt_mul_div_succ (2^z) (by decide : 0 < 8)]

end EPFReachFinish
section EPFMenuDirect
open Finset Filter
open scoped Classical

variable {a b C D n m k u v t s i j p A K L N H W R h r q z : ℕ}
    {B S U V Y : Finset ℕ} {σ : ℕ → ℝ} {μ Λ : ℕ → ℕ} {G : ecParams}
    {δ M₀ ε : ℝ} {x y : ℝ}

lemma efm_paid_count (G : ecParams) (S : Finset ℕ)
    (hu : u+2^n ≤ t) (hn : n ≤ N) :
    ((range n).filter (ecPaid S t)).card ≤ ecLevel G (ejLater u t S) t N := by
  refine le_trans ?_ (Nat.le_add_right _ _)
  have he := Nat.two_pow_pos n
  rw [ejLater,if_pos (show u < t by omega)]
  apply card_le_card
  intro i hi
  obtain ⟨hi,hq,w,hw,h₁,h₂⟩ := mem_filter.mp hi
  have hh := mem_range.mp hi
  refine mem_filter.mpr ⟨mem_range.mpr (hh.trans_le hn),?_,w,mem_insert_of_mem hw,h₁,h₂⟩
  intro j hj hj'
  rcases mem_insert.mp hj with rfl|h
  · exact (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) hh.le) _).trans hu
  exact hq _ h hj'

lemma efm_direct_count (G : ecParams) (B : Finset ℕ) (u v t s r N n : ℕ)
    (σ : ℕ → ℝ) (hn : n ≤ N) (hs : u+2^n ≤ s) (hr : s ≤ r) :
    ((range n).filter (ecDirect B u v t s r σ)).card ≤
      ecSecret B u v (σ t) t n +
      (ecLevel G (ejLater u s (epfSupport B u v (σ s))) s N +
      (ecLevel G (ejLater u r (epfSupport B u v (σ r))) r N + 1)) := by
  have hc : ((range n).filter (ecAnn {r} s)).card ≤ 1 :=
    card_le_one.mpr (fun _ hi _ hj =>
      (ecAnn_unique (mem_filter.mp hi).2).trans (ecAnn_unique (mem_filter.mp hj).2).symm)
  apply le_trans _ (Nat.add_le_add (le_refl _) (Nat.add_le_add
    (efm_paid_count G _ hs hn) (Nat.add_le_add (efm_paid_count G _ (hs.trans hr) hn) hc)))
  simp only [ecSecret,card_filter,←sum_add_distrib]
  apply sum_le_sum
  intro i _
  unfold ecDirect
  split_ifs <;> first | omega | tauto

lemma efm_direct_quota (hl : ecLaw B a b C) (hf : ecFallback a b C K)
    (hp : ecPool B u v H S σ) (ht : t ∈ S) (hs : s ∈ S) (hr : r ∈ S)
    (hts : t < s) (hsr : s+C ≤ r) (hd : ecDepth v t = ecDepth v s)
    (hn : n = Nat.log 2 (s-t)/128) (hN : v ≤ N)
    (h₁ : ecSecret B u v (σ t) t (3*n) ≤ p)
    (h₂ : ecLevel G (ejLater u s (epfSupport B u v (σ s))) s N ≤ p)
    (h₃ : ecLevel G (ejLater u r (epfSupport B u v (σ r))) r N ≤ p) :
    128*n+128 ≤ ecQuota K p := by
  by_cases hn' : 1 ≤ n
  · have hh : Nat.log 2 (s-t) < 128*n+128 := by omega
    have h₄ : 2^(128*n) ≤ s-t := (Nat.pow_le_pow_right (by decide)
      (show 128*n ≤ Nat.log 2 (s-t) by omega)).trans (Nat.pow_log_le_self _ (by omega))
    have h₅ : s-t < 2^(128*n+128) := (Nat.lt_pow_succ_log_self (by decide) _).trans_le
      (Nat.pow_le_pow_right (by decide) hh)
    have h₆ := ecDepth_room (hp.right hs) hd h₄
    have h₇ := ecDirect_rate hl hf hp ht hs hr hts hsr hn' h₄ h₅.le h₆
    have h₈ : 2*n+n ≤ N := by have := Nat.lt_two_pow_self (n:=3*n);omega
    have hu := hp.start.trans (hp.left _ ht)
    have h₉ : u+2^(2*n+n) ≤ s := by
      have := (Nat.pow_le_pow_right (by decide) (by omega : 2*n+n ≤ 128*n)).trans h₄
      omega
    have h₁₀ := efm_direct_count G B u v t s r N (2*n+n) σ h₈ h₉ (by omega)
    rw [show 3*n = 2*n+n by omega] at h₁
    exact ecQuota_bound hn' (h₇.trans (Nat.mul_le_mul_left _ (by omega)))
  unfold ecQuota
  omega

end EPFMenuDirect

section EPFMenuQuota
open Finset Filter
open scoped Classical

variable {a b C D n m k u v t s i j p A K L N H W R h r q z : ℕ}
    {B S U V Y : Finset ℕ} {σ : ℕ → ℝ} {μ Λ : ℕ → ℕ} {G : ecParams}
    {δ M₀ ε : ℝ} {x y : ℝ}

lemma efm_quota_scale (K A p : ℕ) :
    ecQuota K (A*(p+1)) ≤ ecQuota K p * (A+1)^2 := by
  have h₁ : A*(p+1)+1 ≤ (p+1)*(A+1) := by nlinarith
  have h₂ := Nat.pow_le_pow_left h₁ 2
  have h₃ := Nat.mul_le_mul_left (1200000*(K+5)^2) h₂
  have h₄ := Nat.mul_le_mul_left 128 (one_le_pow₀ (Nat.succ_pos A) (n:=2))
  unfold ecQuota
  linarith only [h₃,h₄]

lemma efm_quota_squared (hq : q ≤ ecQuota K (A*(p+1))) (hh : (A+1)^4 ≤ q) :
    q ≤ ecQuota K p ^ 2 := by
  have h₁ := Nat.pow_le_pow_left (hq.trans (efm_quota_scale K A p)) 2
  rw [mul_pow,←pow_mul] at h₁
  have h₂ := h₁.trans (Nat.mul_le_mul_left _ hh)
  have h₃ : 0 < q := lt_of_lt_of_le (by positivity) hh
  rw [sq q] at h₂
  exact Nat.le_of_mul_le_mul_right h₂ h₃

lemma efm_span (hl : ecLaw B a b C) (hf : ecFallback a b C K)
    (hp : ecPool B u v H S σ) (ht : t ∈ S) (hs : s ∈ S) (hr : r ∈ S)
    (hts : t < s) (hsr : s+C ≤ r) (hd : ecDepth v t = ecDepth v s)
    (hn : 3*(Nat.log 2 (s-t)/128) ≤ m) (hN : v ≤ N)
    (hA : 1 ≤ A)
    (h₁ : ecSecret B u v (σ t) t ((A+1)^4) ≤ p)
    (h₁' : ecSecret B u v (σ t) t m / A ≤ p)
    (h₂ : ecLevel G (ejLater u s (epfSupport B u v (σ s))) s N ≤ p)
    (h₃ : ecLevel G (ejLater u r (epfSupport B u v (σ r))) r N ≤ p) :
    s-t < 2^(ecQuota K p ^ 2) := by
  let n := Nat.log 2 (s-t)/128
  have hh : Nat.log 2 (s-t) < 128*n+128 := by unfold n;omega
  apply (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (s-t)).trans_le
  apply Nat.pow_le_pow_right (by decide)
  apply le_trans hh
  by_cases h : 3*n ≤ (A+1)^4
  · have hq := efm_direct_quota hl hf hp ht hs hr hts hsr hd rfl hN
      ((card_le_card (filter_subset_filter _ (range_mono h))).trans h₁) h₂ h₃
    exact hq.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)
  have hh' : ecSecret B u v (σ t) t (3*n) ≤ A*(p+1) := by
    refine le_trans (card_le_card (filter_subset_filter _ (range_mono hn))) ?_
    rw [mul_comm]
    exact ((Nat.div_lt_iff_lt_mul hA).mp (Nat.lt_succ.mpr h₁')).le
  have hx : p ≤ A*(p+1) := (Nat.le_succ p).trans (Nat.le_mul_of_pos_left _ hA)
  exact efm_quota_squared (efm_direct_quota hl hf hp ht hs hr hts hsr hd rfl hN
    hh' (h₂.trans hx) (h₃.trans hx)) (by omega)

end EPFMenuQuota

section EPFMenuSide
open Finset Filter
open scoped Classical

variable {a b C D n m k u v t s i j p A K L N H W R h r q z : ℕ}
    {B S U V Y : Finset ℕ} {σ : ℕ → ℝ} {μ Λ : ℕ → ℕ} {G : ecParams}
    {δ M₀ ε : ℝ} {x y : ℝ}

lemma efm_band (hl : ecLaw B a b C) (hp : ecPool B u v A S σ) (hr : r ∈ S)
    (hy : Y ⊆ S) (hm : ∀ t ∈ Y, A+2^q ≤ t) (hn : ∀ t ∈ Y, t+2^q ≤ r)
    (hk : ∀ t ∈ Y, t+C ≤ r) (hd : ∀ t ∈ Y, ∀ s ∈ Y, s-t < 2^q) :
    ecBand a b C Y (fun t => ejLater u t (epfSupport B u v (σ t))) r q := by
  have hh := hp.band hl hr hy hm hn hk hd
  have hx (t : ℕ) (ht : t ∈ Y) : u+2^q ≤ t :=
    (Nat.add_le_add_right hp.start _).trans (hm _ ht)
  have he (t : ℕ) (ht : t ∈ Y) : u < t := by
    have := hx _ ht
    have := Nat.two_pow_pos q
    omega
  refine ⟨?_,hn,hd,?_⟩
  · intro t ht i hi hi'
    rw [ejLater,if_pos (he _ ht)] at hi
    rcases mem_insert.mp hi with rfl|hs
    · exact hx _ ht
    exact hh.room _ ht i hs hi'
  intro t ht
  rw [ejLater,if_pos (he _ ht)]
  obtain ⟨x,y,h₁,h₂,ha,hb⟩ := hh.burst _ ht
  exact ⟨x,y,h₁,h₂,⟨ha.1,fun i hi hi' h => ha.2 i hi hi' (fun h' => h (mem_insert_of_mem h'))⟩,
    ⟨hb.1,fun i hi hi' h => hb.2 i hi hi' (fun h' => h (mem_insert_of_mem h'))⟩⟩

lemma efm_side_band (hl : ecLaw B a b C) (hp : ecPool B u v A S σ)
    (hr : r ∈ S) (hy : Y ⊆ S) (hn : ∀ t ∈ Y, A < t ∧ t+C ≤ r)
    (hd : ∀ t ∈ Y, ∀ s ∈ Y, s-t < 2^L)
    (i : ℕ × Bool) :
    ecBand a b C (Y.filter (fun t => ecSide A r L t = i))
      (fun t => ejLater u t (epfSupport B u v (σ t))) r i.1 := by
  have hc := hl.pos
  have hh (t) (ht : t ∈ Y) : t < r := by have := hn _ ht; omega
  apply efm_band hl hp hr ((filter_subset _ _).trans hy)
  · intro t ht
    obtain ⟨ht,he⟩ := mem_filter.mp ht
    rw [←he]
    exact (ecSide_lower (hn _ ht).1 (hh _ ht)).1
  · intro t ht
    obtain ⟨ht,he⟩ := mem_filter.mp ht
    rw [←he]
    exact (ecSide_lower (hn _ ht).1 (hh _ ht)).2
  · exact fun _ ht => (hn _ (mem_filter.mp ht).1).2
  intro t ht s hs
  obtain ⟨ht,he⟩ := mem_filter.mp ht
  obtain ⟨hs,hf⟩ := mem_filter.mp hs
  rw [←he]
  exact ecSide_upper (hn _ ht).1 (hh _ ht) (hn _ hs).1 (hh _ hs)
    (he.trans hf.symm) (hd _ ht _ hs)

lemma efm_side_sum (hl : ecLaw B a b C) (hb : ecBandBound a b C G δ M₀ Λ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hp : ecPool B u v A S σ)
    (hr : r ∈ S) (hy : Y ⊆ S) (hn : ∀ t ∈ Y, A < t ∧ t+C ≤ r)
    (hd : ∀ t ∈ Y, ∀ s ∈ Y, s-t < 2^L)
    (hz : ∀ t ∈ Y, ecLevel G (ejLater u t (epfSupport B u v (σ t))) t (Λ v) ≤ p) :
    (Y.card:ℝ)*δ^(3*p) ≤ ((L:ℝ)+1)*2*M₀ := by
  let V := range (L+1) ×ˢ (univ : Finset Bool)
  have he : (V.card:ℝ) = ((L:ℝ)+1)*2 := by simp [V]
  rw [←he]
  apply ecCard_groups (g:=ecSide A r L)
  · intro t _
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (min_le_left _ _)),mem_univ _⟩
  intro i _
  apply le_trans _ (hb v r i.1 (hp.right hr).le _ _ (efm_side_band hl hp hr hy hn hd i))
  rw [←nsmul_eq_mul,←sum_const]
  exact sum_le_sum (fun t ht => pow_le_pow_of_le_one hδ.le hδ'
    (Nat.mul_le_mul_left _ (hz _ (mem_filter.mp ht).1)))

lemma efm_slice_count (hl : ecLaw B a b C) (hb : ecBandBound a b C G δ M₀ Λ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hp : ecPool B u v A S σ)
    (hr : r ∈ S) (hr' : ∀ t ∈ S, t ≤ r)
    (hd : ∀ t ∈ S, ∀ s ∈ S, t < s → s+C ≤ r → s-t < 2^L)
    (hz : ∀ t ∈ S, ecLevel G (ejLater u t (epfSupport B u v (σ t))) t (Λ v) ≤ p) :
    (S.card:ℝ)*δ^(3*p) ≤ ((L:ℝ)+1)*2*M₀ + (C+2) := by
  let P (t : ℕ) := A < t ∧ t+C ≤ r
  apply ecCard_sum (P:=P)
  · apply efm_side_sum hl hb hδ hδ' hp hr (filter_subset _ _) (fun t ht => (mem_filter.mp ht).2)
      _ (fun t ht => hz _ (mem_filter.mp ht).1)
    intro t ht s hs
    rcases lt_or_ge t s with h|h
    · exact hd _ (mem_filter.mp ht).1 _ (mem_filter.mp hs).1 h (mem_filter.mp hs).2.2
    rw [Nat.sub_eq_zero_of_le h]
    exact Nat.two_pow_pos _
  apply le_trans (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hδ.le hδ'))
  have h : S.filter (fun t => ¬P t) ⊆ insert A (Icc (r-C) r) := by
    intro t ht
    obtain ⟨ht,hn⟩ := mem_filter.mp ht
    have := hp.left _ ht
    have := hr' _ ht
    simp only [mem_insert,mem_Icc]
    unfold P at hn
    omega
  have hh := (card_le_card h).trans (card_insert_le _ _)
  rw [Nat.card_Icc] at hh
  exact_mod_cast (show (S.filter (fun t => ¬P t)).card ≤ C+2 by omega)
end EPFMenuSide

section EPFMenuMaximum
open Finset Filter
open scoped Classical

variable {a b C D n m k u v t s i j p A K L N H W R h r q z : ℕ}
    {B S U V Y : Finset ℕ} {σ : ℕ → ℝ} {μ Λ : ℕ → ℕ} {G : ecParams}
    {δ M₀ ε : ℝ} {x y : ℝ}

lemma efm_real (K C : ℕ) {M : ℝ} (hm : 1 ≤ M) :
    ∃ U : ℝ, 0 ≤ U ∧ ∀ p : ℕ,
      ((p:ℝ)+1)*(((ecQuota K p:ℝ)^2+1)*2*M + (C+2)) ≤ U*((p:ℝ)+1)^5 := by
  let V := (1200000:ℝ)*(K+5)^2
  have hv : 0 ≤ V := by unfold V; positivity
  have hm' := zero_le_one.trans hm
  refine ⟨((V+128)^2+1)*2*M+(C+2),by positivity,?_⟩
  intro p
  have he : (ecQuota K p:ℝ) ≤ (V+128)*((p:ℝ)+1)^2 := by
    unfold ecQuota V
    push_cast
    linarith only [one_le_pow₀ (by simp : (1:ℝ) ≤ (p:ℝ)+1) (n:=2)]
  have he' := pow_le_pow_left₀ (Nat.cast_nonneg _) he 2
  rw [mul_pow,←pow_mul,show (2:ℕ)*2=4 by decide] at he'
  have h₁ : (1:ℝ) ≤ ((p:ℝ)+1)^4 := one_le_pow₀ (by simp)
  have h₂ := mul_le_mul_of_nonneg_right he' hm'
  have h₃ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 2*M+C+2 by positivity)
  rw [pow_succ _ 4,mul_comm ((p:ℝ)+1),←mul_assoc _ (((p:ℝ)+1)^4) _]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  linarith only [h₂,h₃]

lemma efm_power (K C : ℕ) {M : ℝ} (hm : 1 ≤ M)
    (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ U : ℝ, 0 ≤ U ∧ ∀ p : ℕ,
      (((p:ℝ)+1)*(((ecQuota K p:ℝ)^2+1)*2*M + (C+2)))*δ^p ≤ U := by
  obtain ⟨V,hv,h⟩ := efm_real K C hm
  obtain ⟨L,hl⟩ :=
    (tendsto_pow_const_mul_const_pow_of_lt_one 5 hδ.le hδ').isBoundedUnder_le.bddAbove_range
  have hL : 0 ≤ L := by simpa using hl (Set.mem_range_self 0)
  refine ⟨V*(L/δ),by positivity,?_⟩
  intro p
  apply (mul_le_mul_of_nonneg_right (h p) (pow_nonneg hδ.le _)).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hv
  apply (le_div_iff₀ hδ).mpr
  rw [mul_assoc,←pow_succ,←Nat.cast_add_one]
  exact hl (Set.mem_range_self (p+1))

end EPFMenuMaximum

section EPFMenuPool
open Finset Filter
open scoped Classical

variable {a b C D n m k u v t s i j p A K L N H W R h r q z : ℕ}
    {B S U V Y : Finset ℕ} {σ : ℕ → ℝ} {μ Λ : ℕ → ℕ} {G : ecParams}
    {δ M₀ ε : ℝ} {x y : ℝ}

noncomputable def efmNode (G : ecParams) (B : Finset ℕ) (u v A N H t m : ℕ) (x : ℝ) :=
  ecSecret B u v x t ((H+1)^4) + ecSecret B u v x t m / H +
  ecLevel G (ejLater u t (epfSupport B u v x)) t N + (ecDepth v A - ecDepth v t)

def efmRange (C v : ℕ) (S : Finset ℕ) (μ : ℕ → ℕ) : Prop :=
  ∀ t ∈ S, ∀ s ∈ S, ∀ r ∈ S, t < s → s+C ≤ r → ecDepth v t = ecDepth v s →
    3*(Nat.log 2 (s-t)/128) ≤ μ t

lemma efm_pool (hl : ecLaw B a b C) (hf : ecFallback a b C K)
    (hb : ecBandBound a b C G δ M₀ Λ) (hΛ : ∀ t, t ≤ Λ t)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hm : 1 ≤ M₀)
    (hH : 1 ≤ H) (hp : ecPool B u v A S σ) (hh : efmRange C v S μ)
    (hz : ∀ t ∈ S, efmNode G B u v A (Λ v) H t (μ t) (σ t) ≤ p) :
    (S.card:ℝ)*δ^(3*p) ≤ ((p:ℝ)+1)*(((ecQuota K p:ℝ)^2+1)*2*M₀ + (C+2)) := by
  let f (t : ℕ) := ecDepth v A - ecDepth v t
  have he (t) (ht : t ∈ S) : f t ∈ range (p+1) := by
    apply mem_range.mpr
    have := hz _ ht
    unfold efmNode at this
    unfold f
    exact Nat.lt_succ.mpr (le_trans (Nat.le_add_left _ _) this)
  rw [←Nat.cast_one,←Nat.cast_add,←card_range (p+1)]
  apply ecCard_groups he
  intro i hi
  let Y := S.filter (fun t => f t = i)
  have hy : Y ⊆ S := filter_subset _ _
  rcases Y.eq_empty_or_nonempty with h|h
  · rw [show S.filter _ = (∅ : Finset ℕ) from h,card_empty,Nat.cast_zero,zero_mul]
    have := zero_le_one.trans hm
    positivity
  let r := Y.max' h
  have hr : r ∈ Y := Y.max'_mem h
  have hL (t : ℕ) (ht : t ∈ Y) :
      ecLevel G (ejLater u t (epfSupport B u v (σ t))) t (Λ v) ≤ p := by
    have := hz _ (hy ht)
    unfold efmNode at this
    exact le_trans (Nat.le_add_left _ _) (le_trans (Nat.le_add_right _ _) this)
  rw [Nat.cast_one,←Nat.cast_pow]
  apply efm_slice_count hl hb hδ hδ' (hp.subset hy) hr (fun t ht => Y.le_max' _ ht) _ hL
  intro t ht s hs hts hsr
  have hd : ecDepth v t = ecDepth v s := by
    have h1 : f t = i := (mem_filter.mp ht).2
    have h2 : f s = i := (mem_filter.mp hs).2
    have := ecDepth_anti v (hp.left _ (hy ht))
    have := ecDepth_anti v (hp.left _ (hy hs))
    unfold f at h1 h2
    omega
  have hn := hh t (hy ht) s (hy hs) r (hy hr) hts hsr hd
  have hx := hz _ (hy ht)
  unfold efmNode at hx
  have hy₀ := le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) hx)
  exact efm_span hl hf hp (hy ht) (hy hs) (hy hr) hts hsr hd hn
    (hΛ _) hH (le_trans (Nat.le_add_right _ _) hy₀) (le_trans (Nat.le_add_left _ _) hy₀) (hL _ hs) (hL _ hr)
end EPFMenuPool

section EPFMenuGuide
open Finset Filter
open scoped Classical

variable {a b C D n m k u v t s i j p A K L N H W R h r q z : ℕ}
    {B S U V Y : Finset ℕ} {σ : ℕ → ℝ} {μ Λ : ℕ → ℕ} {G : ecParams}
    {δ M₀ ε : ℝ} {x y : ℝ}

structure efmGuide (B : Finset ℕ) (C D : ℕ) where
  G : ecParams
  Λ : ℕ → ℕ
  L : ℕ
  pos : 1 ≤ L
  bound : ∀ H : ℕ, 1 ≤ H → ∀ u v A p : ℕ, ∀ S : Finset ℕ, ∀ σ : ℕ → ℝ, ∀ μ : ℕ → ℕ,
    ecPool B u v A S σ → efmRange C v S μ →
    (∀ t ∈ S, efmNode G B u v A (Λ v) H t (μ t) (σ t) ≤ D*(p+1)) →
    S.card ≤ L*2^p

lemma efmGuide.exists (hl : ecLaw B a b C) (hD : 1 ≤ D) :
    Nonempty (efmGuide B C D) := by
  let δ := Real.exp (-(Real.log 2)/(4*D))
  have hδ : 0 < δ := Real.exp_pos _
  have hδ' : δ < 1 := Real.exp_lt_one_iff.mpr
    (div_neg_of_neg_of_pos (neg_neg_of_pos (Real.log_pos (by norm_num))) (by positivity))
  have ha := hl.radix _ hl.left
  have hb := hl.radix _ hl.right
  obtain ⟨G,M,Λ,hm,hΛ,hb'⟩ := ecBandBound_exists ha hb hl.independent C hδ hδ'
  obtain ⟨K,_,hf⟩ := ecFallback_exists ha hb hl.independent C
  obtain ⟨U,hu,h⟩ := efm_power K C hm hδ hδ'
  let L := ⌈2*U⌉₊+1
  refine ⟨⟨G,Λ,L,Nat.succ_pos _,?_⟩⟩
  intro H hH u v A p S σ μ hp hh hz
  let n := D*(p+1)
  have he : δ^(4*D) = (2:ℝ)⁻¹ := by
    unfold δ
    rw [←Real.exp_nat_mul,show ((4*D:ℕ):ℝ) * (-(Real.log 2)/(4*D)) = -Real.log 2 by
      push_cast; field_simp,Real.exp_neg,Real.exp_log (by norm_num)]
  have hc := efm_pool hl hf hb' hΛ hδ hδ'.le hm hH hp hh hz
  have hc' := (mul_le_mul_of_nonneg_right hc (pow_nonneg hδ.le _)).trans (h n)
  change (S.card:ℝ)*δ^(3*n)*δ^n ≤ U at hc'
  rw [mul_assoc,←pow_add,show 3*n+n=4*D*(p+1) by dsimp [n]; ring,
    pow_mul,he,inv_pow,←div_eq_mul_inv,div_le_iff₀ (by positivity),pow_succ] at hc'
  have hu' : 2*U ≤ (L:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
  have hu'' := mul_le_mul_of_nonneg_right hu' (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) p)
  exact_mod_cast (show (S.card:ℝ) ≤ L*(2:ℝ)^p by linarith only [hc',hu''])
end EPFMenuGuide

section EPFMenuBook
open Finset Filter
open scoped Classical

variable {a b C D n m k u v t s i j p A K L N H W R h r q z : ℕ}
    {B S U V Y : Finset ℕ} {σ : ℕ → ℝ} {μ Λ : ℕ → ℕ} {G : ecParams}
    {δ M₀ ε : ℝ} {x y : ℝ}

structure efmBook (B : Finset ℕ) (C D : ℕ) extends efmGuide B C D where
  H : ℕ
  hH : 1 ≤ H

variable {Q : ℝ → ℕ → ℕ → Prop} {g : efmBook B C D}

def efmEligible (g : efmBook B C D) (u v : ℕ) (Q : ℝ → ℕ → ℕ → Prop) : Prop :=
  ∀ A p : ℕ, ∀ S : Finset ℕ, ∀ σ : ℕ → ℝ, ∀ μ : ℕ → ℕ, ecPool B u v A S σ →
    (∀ t ∈ S, Q (σ t) t (μ t) ∧ efmNode g.G B u v A (g.Λ v) g.H t (μ t) (σ t) ≤ D*(p+1)) →
    efmRange C v S μ

noncomputable def efmOffers (g : efmBook B C D) (Q : ℝ → ℕ → ℕ → Prop)
    (u v A p : ℕ) (x : ℝ) :=
  (range v).filter (fun t => ∃ y m, A ≤ t ∧ t ∈ epfSupport B u v y ∧
    ecQuiet (epfSupport B u v y) A t ∧ ecLink B u A x y ∧
    Q y t m ∧ efmNode g.G B u v A (g.Λ v) g.H t m y ≤ D*(p+1))

lemma efmOffers.eq (g : efmBook B C D) (Q : ℝ → ℕ → ℕ → Prop) (v p : ℕ)
    (h : ecLink B u A x y) :
    efmOffers g Q u v A p x = efmOffers g Q u v A p y := by
  ext t
  rw [efmOffers,efmOffers,mem_filter,mem_filter]
  constructor
  · rintro ⟨ht,z,m,h1,h2,h3,h4,h5⟩
    exact ⟨ht,z,m,h1,h2,h3,h.symm.trans h4,h5⟩
  rintro ⟨ht,z,m,h1,h2,h3,h4,h5⟩
  exact ⟨ht,z,m,h1,h2,h3,h.trans h4,h5⟩

lemma efmOffers.bound (h : efmEligible g u v Q) (hu : u ≤ A) (p : ℕ) (x : ℝ) :
    (efmOffers g Q u v A p x).card ≤ g.L*2^p := by
  let S := efmOffers g Q u v A p x
  choose! σ μ hσ using (fun t (ht : t ∈ S) => (mem_filter.mp ht).2)
  have hp : ecPool B u v A S σ := by
    refine ⟨hu,fun _ ht => (hσ _ ht).1,fun _ ht => (hσ _ ht).2.1,
      fun _ ht => (hσ _ ht).2.2.1,?_⟩
    intro t ht s hs
    exact (hσ _ ht).2.2.2.1.symm.trans (hσ _ hs).2.2.2.1
  have hh := h A p S σ μ hp (fun t ht => (hσ t ht).2.2.2.2)
  exact g.bound g.H g.hH u v A p S σ μ hp hh (fun t ht => (hσ t ht).2.2.2.2.2)

noncomputable def efmLetter (g : efmBook B C D) (Q : ℝ → ℕ → ℕ → Prop)
    (u v t m : ℕ) (x : ℝ) : ecSlip :=
  let A := ecBase u (epfSupport B u v x) t
  let p := efmNode g.G B u v A (g.Λ v) g.H t m x / D
  (p,ecOrd (efmOffers g Q u v A p x) t / g.L)

lemma efmLetter.mem (g : efmBook B C D) (hD : 1 ≤ D)
    (ht : t ∈ epfSupport B u v x) (hq : Q x t m) :
    t ∈ efmOffers g Q u v (ecBase u (epfSupport B u v x) t) (efmLetter g Q u v t m x).1 x := by
  obtain ⟨hu,hv⟩ := mem_Ico.mp (mem_filter.mp ht).1
  refine mem_filter.mpr ⟨mem_range.mpr hv,x,m,ecBase_le hu _,ht,
    ecBase_quiet _ _ _,ecLink.refl _ _ _ _,hq,?_⟩
  rw [mul_comm D]
  exact ((Nat.div_lt_iff_lt_mul hD).mp (Nat.lt_succ_self _)).le

lemma efmLetter.valid (h : efmEligible g u v Q) (hD : 1 ≤ D)
    (ht : t ∈ epfSupport B u v x) (hq : Q x t m) :
    (efmLetter g Q u v t m x).2 < 2^(efmLetter g Q u v t m x).1 := by
  apply (Nat.div_lt_iff_lt_mul g.pos).mpr
  rw [mul_comm _ g.L]
  exact (ecOrd_lt (efmLetter.mem g hD ht hq)).trans_le
    (efmOffers.bound h (ecBase_ge _ _ _) _ _)
end EPFMenuBook

section EPFMenuTape
open Finset Filter
open scoped Classical

variable {a b C D n m k u v t s i j p A K L N H W R h r q z : ℕ}
    {B S U V Y : Finset ℕ} {σ : ℕ → ℝ} {μ Λ : ℕ → ℕ} {G : ecParams}
    {δ M₀ ε : ℝ} {x y : ℝ}

variable {Q : ℝ → ℕ → ℕ → Prop} {g : efmBook B C D}

noncomputable def efmTape (g : efmBook B C D) (Q : ℝ → ℕ → ℕ → Prop)
    (u v k : ℕ) (V : Finset ℕ) (μ : ℕ → ℕ) (x : ℝ) : ecScript k :=
  fun i => ecRead V (fun t => efmLetter g Q u v t (μ t) x) i

lemma efmTape.valid (h : efmEligible g u v Q) (hD : 1 ≤ D)
    (hv : V ⊆ epfSupport B u v x) (hq : ∀ t ∈ V, Q x t (μ t)) (i : Fin k) :
    (efmTape g Q u v k V μ x i).2 < 2^(efmTape g Q u v k V μ x i).1 :=
  ecRead.valid (fun _ ht => efmLetter.valid h hD (hv ht) (hq _ ht)) _

lemma efmTape.cost (g : efmBook B C D) (Q : ℝ → ℕ → ℕ → Prop) (u v : ℕ)
    (hk : V.card ≤ k) (μ : ℕ → ℕ) (x : ℝ) :
    D*ecLoad (efmTape g Q u v k V μ x) ≤
      ∑ t ∈ V, efmNode g.G B u v (ecBase u (epfSupport B u v x) t) (g.Λ v) g.H t (μ t) x := by
  unfold efmTape
  rw [ecRead.sum hk,mul_sum]
  exact sum_le_sum (fun _ _ => Nat.mul_div_le _ _)

lemma efmTape.event (g : efmBook B C D) (Q : ℝ → ℕ → ℕ → Prop) (u v : ℕ)
    (hk : V.card ≤ k) (μ : ℕ → ℕ) (x : ℝ) (ht : t ∈ V) :
    efmTape g Q u v k V μ x ⟨ecOrd V t,(ecOrd_lt ht).trans_le hk⟩ =
      efmLetter g Q u v t (μ t) x := ecRead.event ht

noncomputable def efmList (g : efmBook B C D) (Q : ℝ → ℕ → ℕ → Prop) (u v A : ℕ)
    (x : ℝ) (w : ecSlip) : Finset ℕ :=
  let V := efmOffers g Q u v A w.1 x
  V.filter (fun t => ecOrd V t / g.L = w.2)

lemma efmList.card (g : efmBook B C D) (Q : ℝ → ℕ → ℕ → Prop) (u v A : ℕ)
    (x : ℝ) (w : ecSlip) : (efmList g Q u v A x w).card ≤ g.L := by
  let V := efmOffers g Q u v A w.1 x
  rw [←card_range g.L]
  apply card_le_card_of_injOn (fun t => ecOrd V t % g.L)
  · exact fun _ _ => mem_range.mpr (Nat.mod_lt _ g.pos)
  intro t ht s hs he
  obtain ⟨ht,ht'⟩ := mem_filter.mp ht
  obtain ⟨hs,hs'⟩ := mem_filter.mp hs
  have hh : ecOrd V t / g.L = ecOrd V s / g.L := ht'.trans hs'.symm
  dsimp only at he
  apply ecOrd_inj V ht hs
  rw [←Nat.mod_add_div (ecOrd V t) g.L,hh,he,Nat.mod_add_div]

lemma efmList.mem {w : ecSlip} (hD : 1 ≤ D) (h : ecLink B u j x y)
    (hu : u ≤ j) (hj : j ≤ t) (ht : t ∈ epfSupport B u v y)
    (hq : ecQuiet (epfSupport B u v y) j t) (hp : Q y t m)
    (he : efmLetter g Q u v t m y = w) :
    t ∈ efmList g Q u v (ecBase u (epfSupport B u v x) j) x w := by
  subst w
  have hh := h.mono (ecBase_le hu (epfSupport B u v x))
  unfold efmList
  rw [efmOffers.eq _ _ _ _ hh,←(h.ord hj hq).1]
  exact mem_filter.mpr ⟨efmLetter.mem g hD ht hp,rfl⟩

lemma efmTape.read (g : efmBook B C D) (Q : ℝ → ℕ → ℕ → Prop) (u v : ℕ)
    (hk : V.card ≤ k) (μ : ℕ → ℕ) (x : ℝ) (ht : t ∈ V) :
    ecGet (efmTape g Q u v k V μ x) (ecOrd V t) = efmLetter g Q u v t (μ t) x := by
  rw [ecGet,dite_eq_left ((ecOrd_lt ht).trans_le hk)]
  exact efmTape.event _ _ _ _ hk _ _ ht
end EPFMenuTape

section EPFMenuScore
open Finset Filter
open scoped Classical

variable {a b C D n m k u v t s i j p A K L N H W R h r q z : ℕ}
    {B S U V Y : Finset ℕ} {σ : ℕ → ℝ} {μ Λ : ℕ → ℕ} {G : ecParams}
    {δ M₀ ε : ℝ} {x y : ℝ}

variable {Q : ℝ → ℕ → ℕ → Prop} {g : efmBook B C D}
variable {P : ℕ × ℝ} {T : Finset (ℕ × ℝ)}

lemma efm_support (hb : b ≤ v) (B : Finset ℕ) (a : ℕ) (x : ℝ) :
    epfSupport B a b x ⊆ epfSupport B a v x := by
  intro i hi
  obtain ⟨hi,hf⟩ := mem_filter.mp hi
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hi
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨h₁,h₂.trans_le hb⟩,hf⟩

lemma efm_cut (hb : b ≤ v) (ht : t ∈ epfSupport B a b x) :
    ecBase a (epfSupport B a v x) t = ecBase a (epfSupport B a b x) t ∧
    ecOrd (epfSupport B a v x) t = ecOrd (epfSupport B a b x) t := by
  apply ecBase_congr
  intro i hi
  refine ⟨?_,fun h => efm_support hb B a x h⟩
  intro h
  obtain ⟨h,hf⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨(mem_Ico.mp h).1,
    hi.trans (mem_Ico.mp (mem_filter.mp ht).1).2⟩,hf⟩

lemma efm_div_sum (S : Finset ℕ) (f : ℕ → ℕ) (hH : 1 ≤ H) :
    ∑ t ∈ S, f t / H ≤ (∑ t ∈ S, f t) / H := by
  rw [Nat.le_div_iff_mul_le hH,sum_mul]
  exact sum_le_sum (fun _ _ => Nat.div_mul_le_self _ _)

lemma efm_cost (g : efmBook B C D) (Q : ℝ → ℕ → ℕ → Prop) (u R : ℕ)
    (hv : P.1 ≤ v) (hk : (epfSupport B a P.1 P.2).card ≤ k) :
    D * ecLoad (efmTape g Q a v k (epfSupport B a P.1 P.2)
      (fun _ => Nat.log 2 (P.1-u+1)+R) P.2) ≤
    ejScore g.G B u v a (g.Λ v) ((g.H+1)^4) g.H R P := by
  apply (efmTape.cost g Q _ _ hk _ _).trans
  let S := epfSupport B a P.1 P.2
  have hc : ∑ t ∈ S, (ecDepth v (ecBase a (epfSupport B a v P.2) t) - ecDepth v t) ≤
      ecDepth v a - ecDepth v P.1 := by
    have hh (t) (ht : t ∈ S) : a ≤ t ∧ t ≤ P.1 :=
      ⟨(mem_Ico.mp (mem_filter.mp ht).1).1,(mem_Ico.mp (mem_filter.mp ht).1).2.le⟩
    exact le_trans (sum_le_sum (fun i hi => le_of_eq (by rw [(efm_cut hv hi).1])))
      (ecDepth_sum v hh)
  have he := efm_div_sum S (fun t => ecSecret B a v P.2 t (Nat.log 2 (P.1-u+1)+R)) g.hH
  simp only [efmNode,ejScore,ejLevels,ejPrivate,sum_add_distrib]
  exact Nat.add_le_add (by
    rw [add_comm _ (∑ t ∈ epfSupport B a P.1 P.2,
      ecLevel g.G (ejLater a t (epfSupport B a v P.2)) t (g.Λ v)),←add_assoc]
    exact Nat.add_le_add le_rfl he) hc

end EPFMenuScore

section EPFMenuBranch
open Finset Filter
open scoped Classical

variable {a b C D n m k u v t s i j p A K L N H W R h r q z : ℕ}
    {B S U V Y : Finset ℕ} {σ : ℕ → ℝ} {μ Λ : ℕ → ℕ} {G : ecParams}
    {δ M₀ ε : ℝ} {x y : ℝ}

variable {Q : ℝ → ℕ → ℕ → Prop} {g : efmBook B C D}
variable {P : ℕ × ℝ} {T : Finset (ℕ × ℝ)}

noncomputable def efmCode (g : efmBook B C D) (Q : ℝ → ℕ → ℕ → Prop)
    (u v a k R : ℕ) (P : ℕ × ℝ) :=
  efmTape g Q a v k (epfSupport B a P.1 P.2) (fun _ => Nat.log 2 (P.1-u+1)+R) P.2

lemma efm_next (hu : a ≤ j) (P : ℕ × ℝ) :
    ejNext B j v P = v ∨ (j ≤ ejNext B j v P ∧
      ejNext B j v P ∈ epfSupport B a P.1 P.2 ∧
      ecQuiet (epfSupport B a v P.2) j (ejNext B j v P)) := by
  unfold ejNext
  let V := insert v (epfSupport B j P.1 P.2)
  have hn : V.Nonempty := insert_nonempty _ _
  rcases mem_insert.mp (V.min'_mem hn) with h|h
  · exact Or.inl h
  obtain ⟨ht,hf⟩ := mem_filter.mp h
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp ht
  refine Or.inr ⟨h₁,mem_filter.mpr ⟨mem_Ico.mpr ⟨hu.trans h₁,h₂⟩,hf⟩,?_⟩
  intro i hi hi'
  by_cases hh : i < P.1
  · exact V.min'_le _ (mem_insert_of_mem (mem_filter.mpr
      ⟨mem_Ico.mpr ⟨hi',hh⟩,(mem_filter.mp hi).2⟩))
  exact h₂.le.trans (le_of_not_gt hh)

lemma efm_branch (g : efmBook B C D) (hD : 1 ≤ D)
    (hu : a ≤ j) (hv : ∀ P ∈ T, P.1 ≤ v) (hk : ∀ P ∈ T, (epfSupport B a P.1 P.2).card ≤ k)
    (hq : ∀ P ∈ T, ∀ t ∈ epfSupport B a P.1 P.2, Q P.2 t (Nat.log 2 (P.1-u+1)+R))
    (hh : ∀ P ∈ T, ∀ Y ∈ T, ecLink B a j P.2 Y.2 ∧
      efmCode g Q u v a k R P = efmCode g Q u v a k R Y) :
    (T.image (ejNext B j v)).card ≤ g.L+1 := by
  rcases T.eq_empty_or_nonempty with h|⟨P,hP⟩
  · simp [h]
  let V := epfSupport B a v P.2
  let A := ecBase a V j
  let w := ecGet (efmCode g Q u v a k R P) (ecOrd V j)
  let U := efmList g Q a v A P.2 w
  have he : T.image (ejNext B j v) ⊆ insert v U := by
    intro t ht
    obtain ⟨Y,hY,rfl⟩ := mem_image.mp ht
    rcases efm_next (B:=B) (v:=v) hu Y with h|⟨h,hs,hh'⟩
    · exact mem_insert.mpr (Or.inl h)
    obtain ⟨hl,hh''⟩ := hh _ hP _ hY
    apply mem_insert_of_mem
    refine efmList.mem hD hl hu h (efm_support (hv _ hY) _ _ _ hs) hh' (hq Y hY _ hs) ?_
    unfold w V
    rw [hh'',←(hl.ord h hh').2,(efm_cut (hv _ hY) hs).2]
    exact (efmTape.read g Q a v (hk _ hY) (fun _ => Nat.log 2 (Y.1-u+1)+R) Y.2 hs).symm
  exact (card_le_card he).trans ((card_insert_le _ _).trans
    (Nat.add_le_add_right (efmList.card _ _ _ _ _ _ _) _))

end EPFMenuBranch

section EPFMenuTags
open Finset Filter
open scoped Classical

variable {a b C D n m k u v t s i j p A K L N H W R h r q z : ℕ}
    {B S U V Y : Finset ℕ} {σ : ℕ → ℝ} {μ Λ : ℕ → ℕ} {G : ecParams}
    {δ M₀ ε : ℝ} {x y : ℝ}

variable {Q : ℝ → ℕ → ℕ → Prop} {g : efmBook B C D}
variable {P : ℕ × ℝ} {T : Finset (ℕ × ℝ)}

lemma efm_tags (hD : 1 ≤ D) (hε : ecRate D ε) (hg : efmEligible g a v Q)
    (hv : ∀ P ∈ T, P.1 ≤ v) (hk : ∀ P ∈ T, (epfSupport B a P.1 P.2).card ≤ k)
    (hq : ∀ P ∈ T, ∀ t ∈ epfSupport B a P.1 P.2, Q P.2 t (Nat.log 2 (P.1-u+1)+R))
    (hs : ∀ P ∈ T, ejScore g.G B u v a (g.Λ v) ((g.H+1)^4) g.H R P ≤ p) :
    ∃ tag : ℕ × ℝ → ℕ, ((T.image tag).card:ℝ) ≤ Real.exp (ε*(k+p:ℝ)) ∧
        ∀ j : ℕ, ejBranch B a v (g.L+1) (T.filter fun x => tag x = j) := by
  let f := efmCode g Q u v a k R
  obtain ⟨e,he⟩ := Countable.exists_injective_nat (ecScript k)
  refine ⟨e ∘ f,?_,?_⟩
  · rw [←image_image,card_image_of_injective _ he]
    apply hε
    · intro w hw
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
      exact efmTape.valid hg hD (efm_support (hv _ hx) _ _ _)
        (μ:=fun _ => Nat.log 2 (x.1-u+1)+R) (hq _ hx)
    intro w hw
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
    exact (efm_cost g Q u R (hv _ hx) (hk _ hx)).trans (hs _ hx)
  intro j i hi V hV hh
  have hT : V ⊆ T := hV.trans (filter_subset _ _)
  refine efm_branch g hD (mem_Icc.mp hi).1 (fun _ hx => hv _ (hT hx))
    (fun _ hx => hk _ (hT hx)) (fun _ hx => hq _ (hT hx)) ?_
  intro x hx y hy
  exact ⟨hh x hx y hy,he ((mem_filter.mp (hV hx)).2.trans (mem_filter.mp (hV hy)).2.symm)⟩

end EPFMenuTags

section EPFMenuFinish
open Finset Filter
open scoped Classical

variable {a b C D n m k u v t s i j p A K L N H W R h r q z : ℕ}
    {B S U V Y : Finset ℕ} {σ : ℕ → ℝ} {μ Λ : ℕ → ℕ} {G : ecParams}
    {δ M₀ ε : ℝ} {x y : ℝ}

variable {Q : ℝ → ℕ → ℕ → Prop} {g : efmBook B C D}
variable {P : ℕ × ℝ} {T : Finset (ℕ × ℝ)}

lemma efm_menus {p : ℕ → ℕ → ℝ} (hb : epfModel B p) : ejMenus B := by
  intro ε hε
  obtain ⟨a₀,b₀,C,hl⟩ := ecLaw.of_model hb
  obtain ⟨D,hD,hε'⟩ := ecRate_exists hε
  obtain ⟨F⟩ := efmGuide.exists hl hD
  refine ⟨F.G,F.L+1,Nat.succ_pos _,?_⟩
  intro r W hr
  obtain ⟨K₀,R,hK⟩ := efj_reaches B C ⟨a₀,b₀,hl⟩ r W hr
  refine ⟨R,?_⟩
  intro A hA
  let g : efmBook B C D := ⟨F,A,hA⟩
  refine ⟨K₀,(A+1)^4,?_⟩
  intro K hk u v d e L X t M hM
  refine ⟨g.Λ v,?_⟩
  intro a k p ha T ht
  let Q (x : ℝ) (i m : ℕ) := ∃ b, i < b ∧ m = Nat.log 2 (b-u+1)+R ∧
      ∃ f σ, ejOffer X t u v W r b f σ ∧ x = emAngle σ f
  have hh : efmEligible g a v Q := by
    intro N n S σ μ hp hx
    choose! b hb using (fun i (hi : i ∈ S) => (hx i hi).1)
    intro i hi j hj l h₁ h₂ h₃ h₄
    rw [(hb i hi).2.1]
    exact hK K hk u v d e L X t M hM a N ha S σ b hp
      (fun i hi => ⟨(hb i hi).1,(hb i hi).2.2⟩) i hi j hj l h₁ h₂ h₃ h₄
  have hv (P) (hP : P ∈ T) : P.1 ≤ v := by
    obtain ⟨f,σ,hf,_⟩ := (ht P hP).2.2.2
    exact hf.end_cut.2
  exact efm_tags hD hε' hh hv (fun _ hx => (ht _ hx).2.1)
    (u:=u) (R:=R) (fun P hP i hi =>
      ⟨P.1,(mem_Ico.mp (mem_filter.mp hi).1).2,rfl,(ht _ hP).2.2.2⟩)
    (fun _ hx => (ht _ hx).2.2.1)

end EPFMenuFinish
section EPFTiltOrdinal
open Finset Filter
open scoped Classical

variable {α β γ : Type} {a b C D n m k u v t s i j M L N H r q : ℕ}
    {B S : Finset ℕ} {X Y : Finset ℝ} {x y : ℝ} {P Q : ℕ × ℝ}
    {T U V : Finset (ℕ × ℝ)}

structure efnSize (B : Finset ℕ) (a v k : ℕ) (P : ℕ × ℝ) : Prop where
  start : a ≤ P.1
  stop : P.1 ≤ v
  length : ejSize B a P.1 P.2 = k

lemma efnSize.trim (h : efnSize B a v k P) :
    a ≤ ejTrim B a P.1 ∧ ejTrim B a P.1 ≤ P.1 := by
  have := h.start
  unfold ejTrim
  omega

lemma efnSize.ord (h : efnSize B a v k P) :
    ecOrd (emSlots B a v P.2) (ejTrim B a P.1) = k := by
  rw [emSlots_ord _ _ h.trim.1 (h.trim.2.trans h.stop)]
  exact h.length

lemma efnSize.length_le (h : efnSize B a v k P) :
    k ≤ (emSlots B a v P.2).card :=
  h.ord.symm.le.trans (emOrd_le _ _)

lemma efnSize.early (h : efnSize B a v k P) (hi : i < k) :
    emTick B a v P.2 i < ejTrim B a P.1 :=
  (emPad_lt v (hi.trans_le h.length_le) _).mpr (hi.trans_eq h.ord.symm)

lemma efnSize.room (h : efnSize B a v k P) (hi : i < k) :
    emTick B a v P.2 i + emLag B < P.1 := by
  have hx := h.early hi
  have ht := (emTick_range (hi.trans_le h.length_le)).1
  unfold ejTrim at hx
  omega

lemma efn_ord_after (ht : t ∈ S) : ecOrd S (t+1) = ecOrd S t + 1 := by
  have hh : S.filter (fun j => j < t+1) = insert t (S.filter (fun j => j < t)) := by
    ext j
    rw [mem_insert,mem_filter,mem_filter]
    rcases lt_trichotomy j t with h|rfl|h <;> simp [*,le_of_lt,show ∀ x : ℕ, x < x+1 by omega] <;> omega
  rw [ecOrd,ecOrd,hh,card_insert_of_notMem]
  simp

noncomputable def efnCut (B : Finset ℕ) (a v i : ℕ) (x : ℝ) :=
  if i = 0 then a else emTick B a v x (i-1)+1

structure efnStop (B : Finset ℕ) (a v i j : ℕ) (P : ℕ × ℝ) : Prop where
  start : a ≤ j
  stop : j ≤ ejTrim B a P.1
  events : ecOrd (emSlots B a v P.2) j = i

lemma efn_stop (h : efnSize B a v k P) (hi : i ≤ k) :
    efnStop B a v i (efnCut B a v i P.2) P := by
  cases i with
  | zero =>
    rw [efnCut,if_pos rfl]
    refine ⟨le_rfl,h.trim.1,?_⟩
    rw [emSlots_ord _ _ le_rfl (h.start.trans h.stop)]
    simp [emSlots]
  | succ i =>
    have hh := lt_of_lt_of_le (Nat.lt_succ_self i) (hi.trans h.length_le)
    rw [efnCut,if_neg (Nat.succ_ne_zero _),Nat.succ_sub_one]
    exact ⟨(emTick_range hh).1.trans (Nat.le_succ _),h.early hi,
      (efn_ord_after (emTick_mem hh)).trans (congrArg Nat.succ (emPad_ord v hh))⟩

end EPFTiltOrdinal

section EPFTiltPast
open Finset Filter
open scoped Classical

variable {α β γ : Type} {a b C D n m k u v t s i j M L N H r q : ℕ}
    {B S : Finset ℕ} {X Y : Finset ℝ} {x y : ℝ} {P Q : ℕ × ℝ}
    {T U V : Finset (ℕ × ℝ)}

lemma efnCut.congr (hh : ∀ l < i, emGlyph B a v x l = emGlyph B a v y l) :
    efnCut B a v i x = efnCut B a v i y := by
  unfold efnCut
  split
  · rfl
  next h => exact congrArg Nat.succ (congrArg Prod.fst (hh (i-1) (by omega)))

lemma efnStop.left (h : efnStop B a v i j P) (hP : efnSize B a v k P)
    (hh : ∀ l < i, emGlyph B a v P.2 l = emGlyph B a v Q.2 l)
    (ht : t ∈ Ico a j) (hf : emBias B t P.2 ≠ 0) : emBias B t P.2 = emBias B t Q.2 := by
  have hv := h.stop.trans (hP.trim.2.trans hP.stop)
  have he : t ∈ emSlots B a v P.2 := mem_filter.mpr ⟨Ico_subset_Ico_right hv ht,hf⟩
  exact (emGlyph_inv he (hh _ ((ecOrd_strict he (mem_Ico.mp ht).2).trans_eq h.events))).2

lemma efnStop.link (h : efnStop B a v i j P) (h' : efnStop B a v i j Q)
    (hP : efnSize B a v k P) (hQ : efnSize B a v k Q)
    (hx : emState B a P.2 = emState B a Q.2)
    (hh : ∀ l < i, emGlyph B a v P.2 l = emGlyph B a v Q.2 l) :
    emLink B a j P.2 Q.2 := by
  refine ⟨hx,?_⟩
  intro t ht
  by_cases hp : emBias B t P.2 ≠ 0
  · exact h.left hP hh ht hp
  by_cases hq : emBias B t Q.2 ≠ 0
  · exact (h'.left hQ (fun l hl => (hh _ hl).symm) ht hq).symm
  exact (not_ne_iff.mp hp).trans (not_ne_iff.mp hq).symm

lemma efnStop.next (h : efnStop B a v i j P) (hP : efnSize B a v k P)
    (hi : i < k) : j ≤ emTick B a v P.2 i := by
  exact le_of_not_gt fun he =>
    (lt_irrefl i ((emPad_lt v (hi.trans_le hP.length_le) j).mp he |>.trans_eq h.events))

lemma efnStop.right (h : efnStop B a v i j P) (ht : t ∈ emSlots B a v P.2)
    (hj : j ≤ t) : i ≤ ecOrd (emSlots B a v P.2) t :=
  h.events.symm.le.trans (emOrd_mono _ hj)

lemma efn_common_cut (hT : T.Nonempty) (hi : i ≤ k)
    (hk : ∀ P ∈ T, efnSize B a v k P)
    (hs : ∀ P ∈ T, ∀ Q ∈ T, emState B a P.2 = emState B a Q.2)
    (hh : ∀ P ∈ T, ∀ Q ∈ T, ∀ l < i, emGlyph B a v P.2 l = emGlyph B a v Q.2 l) :
    ∃ j ∈ Icc a v, (∀ P ∈ T, efnStop B a v i j P) ∧
      ∀ P ∈ T, ∀ Q ∈ T, emLink B a j P.2 Q.2 := by
  obtain ⟨P,hP⟩ := hT
  let j := efnCut B a v i P.2
  have hj (Q) (hQ : Q ∈ T) : efnStop B a v i j Q := by
    unfold j
    rw [efnCut.congr (hh _ hP _ hQ)]
    exact efn_stop (hk _ hQ) hi
  refine ⟨j,mem_Icc.mpr ⟨(hj _ hP).start,(hj _ hP).stop.trans
    ((hk _ hP).trim.2.trans (hk _ hP).stop)⟩,hj,?_⟩
  exact fun _ hx _ hy => (hj _ hx).link (hj _ hy) (hk _ hx) (hk _ hy)
    (hs _ hx _ hy) (hh _ hx _ hy)

end EPFTiltPast

section EPFTiltNext
open Finset Filter
open scoped Classical

variable {α β γ : Type} {a b C D n m k u v t s i j M L N H r q : ℕ}
    {B S : Finset ℕ} {X Y : Finset ℝ} {x y : ℝ} {P Q : ℕ × ℝ}
    {T U V : Finset (ℕ × ℝ)}

lemma efn_event (hs : ejNext B j v P = s) (hv : s < v) :
    j ≤ s ∧ s < P.1 ∧ epfFires B P.2 s := by
  have hh : ejNext B j v P ∈ insert v (epfSupport B j P.1 P.2) := min'_mem _ _
  rw [hs] at hh
  obtain ⟨hh,hf⟩ := mem_filter.mp ((mem_insert.mp hh).resolve_left hv.ne)
  exact ⟨(mem_Ico.mp hh).1,(mem_Ico.mp hh).2,hf⟩

lemma efn_quiet (hs : ejNext B j v P = s) :
    ecQuiet (epfSupport B a P.1 P.2) j s := by
  intro t ht hj
  rw [←hs]
  exact min'_le _ _ (mem_insert_of_mem (mem_filter.mpr
    ⟨mem_Ico.mpr ⟨hj,(mem_Ico.mp (mem_filter.mp ht).1).2⟩,(mem_filter.mp ht).2⟩))

lemma efnStop.live (h : efnStop B a v i j P) (hP : efnSize B a v k P)
    (hi : i < k) (hr : ∀ b∈B, 2≤b) : ejNext B j v P < v := by
  obtain ⟨t,ht,ht₁,ht₂⟩ := emToNear hr (emTick_mem (hi.trans_le hP.length_le))
  have hs : t < P.1 := ht₂.trans (hP.room hi)
  have he : ejNext B j v P ≤ t := min'_le _ _ (mem_insert_of_mem
    (mem_filter.mpr ⟨mem_Ico.mpr ⟨(h.next hP hi).trans ht₁,hs⟩,(mem_filter.mp ht).2⟩))
  exact he.trans_lt (hs.trans_le hP.stop)

lemma efnStop.future (h : efnStop B a v i j P) (hP : efnSize B a v k P)
    (hi : i < k) (hr : ∀ b∈B, 2≤b) (hf : ejNext B j v P = s) :
    emTick B a v P.2 i < s+emLag B := by
  have hv := hf ▸ h.live hP hi hr
  obtain ⟨hs,_,hm⟩ := efn_event hf hv
  obtain ⟨t,ht,ht₁,ht₂⟩ := emToBias hr hm
  by_contra! hh
  have hx := hi.trans_le hP.length_le
  have he := ht₂.trans_le hh
  have ht' : t ∈ emSlots B a v P.2 := emSlots_mono (h.start.trans hs)
    (hh.trans (emTick_range hx).2.le) B _ ht
  exact (emTick_order ht' hx he).not_ge (h.right ht' (hs.trans ht₁))

lemma efnStop.last (h : efnStop B a v k j P) (hP : efnSize B a v k P)
    (hr : ∀ b∈B, 2≤b) (hf : ejNext B j v P = s) (hv : s < v) :
    P.1 ≤ s+2*emLag B := by
  obtain ⟨hs,_,hm⟩ := efn_event hf hv
  obtain ⟨t,ht,ht₁,ht₂⟩ := emToBias hr hm
  by_contra! hh
  have hu : s+emLag B ≤ ejTrim B a P.1 := by unfold ejTrim;omega
  have ht' : t ∈ emSlots B a v P.2 := emSlots_mono (h.start.trans hs)
    (hu.trans (hP.trim.2.trans hP.stop)) B _ ht
  have he := ecOrd_strict ht' (ht₂.trans_le hu)
  exact (h.right ht' (hs.trans ht₁)).not_gt (he.trans_eq hP.ord)

end EPFTiltNext

section EPFTiltGrid
open Finset Filter
open scoped Classical

variable {α β γ : Type} {a b C D n m k u v t s i j M L N H r q : ℕ}
    {B S : Finset ℕ} {X Y : Finset ℝ} {x y : ℝ} {P Q : ℕ × ℝ}
    {T U V : Finset (ℕ × ℝ)}

lemma efn_grid {d : ℕ → ℕ} (hr : ∀ b∈B, 2≤b) (hd : ∀ b∈B, d b ≤ b+1)
    (hx : ∀ P ∈ T, ∀ Q ∈ T, |P.2-Q.2| * 2^u ≤ (n:ℝ)) :
    (T.image (fun P => emGrid B u d P.2)).card ≤ emGridSize B n := by
  have hh : ∀ x ∈ T.image Prod.snd, ∀ y ∈ T.image Prod.snd, |x-y| * 2^u ≤ (n:ℝ) := by
    intro x h y h'
    obtain ⟨P,hP,rfl⟩ := mem_image.mp h
    obtain ⟨Q,hQ,rfl⟩ := mem_image.mp h'
    exact hx _ hP _ hQ
  have he := emGrid_card hr hd hh
  rw [image_image] at he
  exact he

lemma efn_root (hr : ∀ b∈B, 2≤b) (hb : B.Nonempty)
    (hx : ∀ P ∈ T, ∀ Q ∈ T, ecRoot B a P.2 = ecRoot B a Q.2) :
    (T.image (fun P => emGrid B a (fun b => b+1) P.2)).card ≤ emGridSize B 1 := by
  obtain ⟨b,hb⟩ := hb
  refine efn_grid hr (fun _ _ => le_rfl) ?_
  intro P hP Q hQ
  have h : ecLink B a a P.2 Q.2 :=
    ⟨ecRoot.init (hx _ hP _ hQ),fun _ _ _ a b => by omega⟩
  rw [mul_comm,Nat.cast_one]
  exact h.upper (hr _ hb) hb le_rfl

lemma efn_narrow (hr : ∀ b∈B, 2≤b) (hb : B.Nonempty) (ha : a ≤ j)
    (hh : ecLink B a j P.2 Q.2) (hp : ejNext B j v P = s) (hq : ejNext B j v Q = s)
    (hs : s < v) :
    |P.2-Q.2| * 2^(s+2*emLag B) ≤ ((2^(2*emLag B):ℕ):ℝ) := by
  obtain ⟨b,hb⟩ := hb
  obtain ⟨hj,hp',_⟩ := efn_event hp hs
  have hq' := (efn_event hq hs).2.1
  have he : ecLink B a s P.2 Q.2 := by
    refine ⟨hh.1,?_⟩
    intro d hd i hi hi'
    rcases lt_or_ge (epfTime d i) j with h|h
    · exact hh.2 _ hd _ hi h
    rw [(efn_quiet hp).of_digit hd ha hp'.le i h hi',
      (efn_quiet hq).of_digit hd ha hq'.le i h hi']
  rw [pow_add,←mul_assoc,mul_comm |P.2-Q.2|]
  push_cast
  exact mul_le_of_le_one_left (by positivity) (he.upper (hr _ hb) hb (ha.trans hj))

def efnMesh (B : Finset ℕ) := emGridSize B (2^(2*emLag B))

lemma efn_mesh {d : ℕ → ℕ} (hr : ∀ b∈B, 2≤b) (hb : B.Nonempty)
    (hd : ∀ b∈B, d b ≤ b+1) (ha : a ≤ j)
    (hh : ∀ P ∈ T, ∀ Q ∈ T, ecLink B a j P.2 Q.2)
    (hn : ∀ P ∈ T, ejNext B j v P = s) (hs : s < v) :
    (T.image (fun P => emGrid B (s+2*emLag B) d P.2)).card ≤ efnMesh B :=
  efn_grid hr hd fun _ hp _ hq => efn_narrow hr hb ha (hh _ hp _ hq) (hn _ hp) (hn _ hq) hs

end EPFTiltGrid

section EPFTiltCompare
open Finset Filter
open scoped Classical

variable {α β γ : Type} {a b C D n m k u v t s i j M L N H r q : ℕ}
    {B S : Finset ℕ} {X Y : Finset ℝ} {x y : ℝ} {P Q : ℕ × ℝ}
    {T U V : Finset (ℕ × ℝ)}

lemma efn_compare [DecidableEq γ] (π : ℕ × ℝ → γ) (hr : ∀ b∈B, 2≤b) (hb : B.Nonempty)
    (hi : i ≤ k) (hk : ∀ P ∈ T, efnSize B a v k P)
    (hs : ∀ P ∈ T, ∀ Q ∈ T, emState B a P.2 = emState B a Q.2)
    (hh : ∀ P ∈ T, ∀ Q ∈ T, ∀ l < i, emGlyph B a v P.2 l = emGlyph B a v Q.2 l)
    (hB : ejBranch B a v M T)
    (h : ∀ j ∈ Icc a v, ∀ s ≤ v, ∀ U ⊆ T, U.Nonempty →
      (∀ P ∈ U, efnStop B a v i j P) →
      (∀ P ∈ U, ∀ Q ∈ U, ecLink B a j P.2 Q.2) →
      (∀ P ∈ U, ejNext B j v P = s) → (U.image π).card ≤ N) :
    (T.image π).card ≤ emGridSize B 1 * (M*N) := by
  rcases T.eq_empty_or_nonempty with hT|hT
  · simp [hT]
  obtain ⟨j,hj,hx,h₁⟩ := efn_common_cut hT hi hk hs hh
  have ha := (mem_Icc.mp hj).1
  have h₂ : (T.image (fun P => emGrid B j (fun _ => 2) P.2)).card ≤ emGridSize B 1 := by
    refine efn_grid hr (fun b hb => (hr b hb).trans (Nat.le_succ _)) ?_
    intro P hP Q hQ
    rw [Nat.cast_one]
    exact emLink_size hb hr ha (h₁ _ hP _ hQ)
  apply emFiber_nat h₂
  intro U hU _ h₃
  have h₄ (P) (hP : P ∈ U) (Q) (hQ : Q ∈ U) : ecLink B a j P.2 Q.2 :=
    emGrid_near ha hr (h₃ _ hP _ hQ)
  apply emFiber_nat (hB _ hj _ hU h₄)
  rintro V hV ⟨P,hP⟩ h₅
  have he : ejNext B j v P ≤ v := min'_le _ _ (mem_insert_self _ _)
  exact h _ hj _ he _ (hV.trans hU) ⟨P,hP⟩ (fun _ hx' => hx _ (hU (hV hx')))
    (fun _ hp _ hq => h₄ _ (hV hp) _ (hV hq)) (fun _ hq => h₅ _ hq _ hP)

def efnWidth (B : Finset ℕ) (M : ℕ) := emGridSize B 1*(M*efnMesh B)

lemma efn_width (hr : ∀ b∈B, 2≤b) (hb : B.Nonempty) (hi : i < k)
    (hk : ∀ P ∈ T, efnSize B a v k P)
    (hx : ∀ P ∈ T, ∀ Q ∈ T, emState B a P.2 = emState B a Q.2)
    (hh : ∀ P ∈ T, ∀ Q ∈ T, ∀ l < i, emGlyph B a v P.2 l = emGlyph B a v Q.2 l)
    (hB : ejBranch B a v M T) :
    (T.image (fun P => emGlyph B a v P.2 i)).card ≤ efnWidth B M := by
  apply efn_compare (N:=efnMesh B) (fun P => emGlyph B a v P.2 i) hr hb hi.le hk hx hh hB
  rintro j hj s _ U hU ⟨P,hP⟩ hs hl hn
  have ha := (mem_Icc.mp hj).1
  have hv : s < v := (hn _ hP) ▸ (hs _ hP).live (hk _ (hU hP)) hi hr
  have hn' := efn_mesh (d:=fun b => b+1) hr hb (fun _ _ => le_rfl) ha hl hn hv
  refine le_trans (emImage_change ?_) hn'
  intro P hp Q hq he
  have hm := hk P (hU hp)
  have ht := (hs _ hp).future hm hi hr (hn _ hp)
  have hj' := (efn_event (hn _ hp) hv).1
  exact emGlyph_before hm.length_le (hk _ (hU hq)).length_le
    (emGrid_bias (by omega) hr he) hi (by omega)

end EPFTiltCompare

section EPFTiltTrace
open Finset Filter
open scoped Classical

variable {α β γ : Type} {a b C D n m k u v t s i j M L N H r q : ℕ}
    {B S : Finset ℕ} {X Y : Finset ℝ} {x y : ℝ} {P Q : ℕ × ℝ}
    {T U V : Finset (ℕ × ℝ)}

noncomputable def efnTrace (B : Finset ℕ) (a : ℕ) (P : ℕ × ℝ) :=
  epfTrace B a P.1 P.2

lemma efn_trace_end (hr : ∀ b∈B, 2≤b) (hj : j ≤ P.1) (hv : P.1 ≤ v)
    (hn : ejNext B j v P = v) :
    efnTrace B a P = epfTrace B a j P.2 := by
  ext ⟨b,i⟩
  simp only [efnTrace,epfTrace]
  by_cases hb : b ∈ B
  · split_ifs with h₁ h₂ h₂
    · rfl
    · have h₃ := (epfPlace_iff (hr _ hb)).mp h₁
      have h₄ : j ≤ epfTime b i := le_of_not_gt fun h =>
        h₂ ((epfPlace_iff (hr _ hb)).mpr ⟨hb,h₃.2.1,h⟩)
      by_contra hf
      have he := efn_quiet (a:=a) hn _ (mem_filter.mpr
        ⟨mem_Ico.mpr h₃.2,b,hb,i,rfl,hf⟩) h₄
      exact (h₃.2.2.trans_le hv).not_ge he
    · obtain ⟨_,ha,ht⟩ := (epfPlace_iff (hr _ hb)).mp h₂
      exact False.elim (h₁ ((epfPlace_iff (hr _ hb)).mpr ⟨hb,ha,ht.trans_le hj⟩))
    rfl
  have nn (t : ℕ) : (b,i) ∉ epfPlaces B a t :=
    fun h => hb (mem_product.mp (mem_filter.mp h).1).1
  simp [nn]

lemma efn_end (hr : ∀ b∈B, 2≤b) (hk : ∀ P ∈ T, efnSize B a v k P)
    (hx : ∀ P ∈ T, efnStop B a v k j P)
    (hh : ∀ P ∈ T, ∀ Q ∈ T, ecLink B a j P.2 Q.2)
    (hn : ∀ P ∈ T, ejNext B j v P = v) :
    (T.image (efnTrace B a)).card ≤ 1 := by
  have he (P) (hP : P ∈ T) : efnTrace B a P = epfTrace B a j P.2 :=
    efn_trace_end hr ((hx _ hP).stop.trans (hk _ hP).trim.2) (hk _ hP).stop (hn _ hP)
  apply card_le_one.mpr
  intro x h y h'
  obtain ⟨P,hP,rfl⟩ := mem_image.mp h
  obtain ⟨Q,hQ,rfl⟩ := mem_image.mp h'
  exact (he _ hP).trans ((emLink_trace (hh _ hP _ hQ)).trans (he _ hQ).symm)

end EPFTiltTrace

section EPFTiltTail
open Finset Filter
open scoped Classical

variable {α β γ : Type} {a b C D n m k u v t s i j M L N H r q : ℕ}
    {B S : Finset ℕ} {X Y : Finset ℝ} {x y : ℝ} {P Q : ℕ × ℝ}
    {T U V : Finset (ℕ × ℝ)}

def efnTail (B : Finset ℕ) (M : ℕ) :=
  emGridSize B 1 * (M*((2*emLag B+1)*efnMesh B))

lemma efn_tail (hr : ∀ b∈B, 2≤b) (hb : B.Nonempty)
    (hk : ∀ P ∈ T, efnSize B a v k P)
    (hx : ∀ P ∈ T, ∀ Q ∈ T, emState B a P.2 = emState B a Q.2)
    (hh : ∀ P ∈ T, ∀ Q ∈ T, ∀ i < k, emGlyph B a v P.2 i = emGlyph B a v Q.2 i)
    (hB : ejBranch B a v M T) :
    (T.image (efnTrace B a)).card ≤ efnTail B M := by
  apply efn_compare (N:=(2*emLag B+1)*efnMesh B) (efnTrace B a) hr hb le_rfl hk hx hh hB
  intro j hj s hs U hU _ hstop hl hn
  have ha := (mem_Icc.mp hj).1
  rcases hs.eq_or_lt with rfl|hs
  · have he := emGridSize_pos B (2^(2*emLag B))
    exact (efn_end hr (fun _ hx' => hk _ (hU hx')) hstop hl hn).trans
      (he.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
  have ht (P) (hP : P ∈ U) : P.1 ≤ s+2*emLag B :=
    (hstop _ hP).last (hk _ (hU hP)) hr (hn _ hP) hs
  have h₁ : (U.image Prod.fst).card ≤ 2*emLag B+1 := by
    have hu : U.image Prod.fst ⊆ Icc s (s+2*emLag B) := by
      intro t ht'
      obtain ⟨P,hP,rfl⟩ := mem_image.mp ht'
      exact mem_Icc.mpr ⟨(efn_event (hn _ hP) hs).2.1.le,ht _ hP⟩
    exact (card_le_card hu).trans (by rw [Nat.card_Icc];omega)
  apply emFiber_nat h₁
  intro V hV _ he
  have h₂ := efn_mesh (d:=fun _ => 2) hr hb (fun b hb => (hr b hb).trans (Nat.le_succ _))
    ha (fun _ hp _ hq => hl _ (hV hp) _ (hV hq)) (fun _ hp => hn _ (hV hp)) hs
  refine le_trans (emImage_change ?_) h₂
  intro P hp Q hq h
  have hh' : P.1 = Q.1 := he _ hp _ hq
  have hj' := (efn_event (hn _ (hV hp)) hs).1
  have ha' : a ≤ s+2*emLag B := by omega
  unfold efnTrace
  rw [←hh']
  exact emLink_trace ((emGrid_near ha' hr h).mono (ht _ (hV hp)))

end EPFTiltTail

section EPFTiltFrame
open Finset Filter
open scoped Classical

variable {α β γ : Type} {a b C D n m k u v t s i j M L N H r q : ℕ}
    {B S : Finset ℕ} {X Y : Finset ℝ} {x y : ℝ} {P Q : ℕ × ℝ}
    {T U V : Finset (ℕ × ℝ)}

noncomputable def efnWord (B : Finset ℕ) (a v k : ℕ) (x : ℝ) :=
  fun i : Fin k => emGlyph B a v x i

lemma efn_sub (h : ejBranch B a v M T) (hu : U ⊆ T) : ejBranch B a v M U :=
  fun _ hj _ hs => h _ hj _ (hs.trans hu)

lemma efn_frame (hr : ∀ b∈B, 2≤b) (hb : B.Nonempty)
    (hk : ∀ P ∈ T, efnSize B a v k P)
    (hx : ∀ P ∈ T, ∀ Q ∈ T, emState B a P.2 = emState B a Q.2)
    (hB : ejBranch B a v M T) (hm : efnWidth B M ≤ L)
    (hy : Y ⊆ T.image Prod.snd) (hu : Set.InjOn (efnWord B a v k) (Y : Set ℝ)) :
    eyFrame Y (emGlyph B a v) (range k) L := by
  constructor
  · intro i hi j hj hj'
    exact False.elim (hj' (mem_range.mpr (hj.trans (mem_range.mp hi))))
  · intro x hx y hy hh
    exact hu hx hy (funext fun i => hh _ (mem_range.mpr i.isLt))
  intro i hi X hX hp
  let U := T.filter (fun P => P.2 ∈ X)
  have hU : U ⊆ T := filter_subset _ _
  have hs : X ⊆ U.image Prod.snd := by
    intro x h
    obtain ⟨P,hP,rfl⟩ := mem_image.mp (hy (hX h))
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hP,h⟩)
  have h₁ := card_le_card (image_mono (f:=fun x => emGlyph B a v x i) hs)
  rw [image_image] at h₁
  have hw := efn_width hr hb (mem_range.mp hi) (fun _ hx' => hk _ (hU hx'))
    (fun _ h _ h' => hx _ (hU h) _ (hU h'))
    (fun P hP Q hQ => hp _ (mem_filter.mp hP).2 _ (mem_filter.mp hQ).2) (efn_sub hB hU)
  convert (h₁.trans (hw.trans hm)) using 1
  congr 2
  exact Subsingleton.elim _ _

lemma efn_reps [DecidableEq α] [DecidableEq β] (T : Finset α) (f : α → β) :
    ∃ U ⊆ T, Set.InjOn f (U : Set α) ∧ U.card = (T.image f).card := by
  have hh : Set.SurjOn f (T : Set α) (T.image f : Finset β) := by
    intro b hb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
    exact ⟨x,hx,rfl⟩
  obtain ⟨U,hU,hu,he⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn _ _ hh
  exact ⟨U,(fun _ hx => hU hx),hu,(card_image_of_injOn hu).symm.trans (congrArg card he)⟩

end EPFTiltFrame

section EPFTiltState
open Finset Filter
open scoped Classical

variable {α β γ : Type} {a b C D n m k u v t s i j M L N H r q : ℕ}
    {B S : Finset ℕ} {X Y : Finset ℝ} {x y : ℝ} {P Q : ℕ × ℝ}
    {T U V : Finset (ℕ × ℝ)}

lemma efn_state (hr : ∀ b∈B, 2≤b) (hb : B.Nonempty)
    (hx : ∀ P ∈ T, ∀ Q ∈ T, ecRoot B a P.2 = ecRoot B a Q.2) :
    ∃ U ⊆ T, (∀ P ∈ U, ∀ Q ∈ U, emState B a P.2 = emState B a Q.2) ∧
      (T.image (efnTrace B a)).card ≤ emGridSize B 1 * (U.image (efnTrace B a)).card := by
  let R (U : Finset (ℕ × ℝ)) := ∀ P ∈ U, ∀ Q ∈ U, emState B a P.2 = emState B a Q.2
  let Y := T.powerset.filter R
  have hn : Y.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [R]⟩⟩
  obtain ⟨U,hU,hu⟩ := Y.exists_max_image (fun U => (U.image (efnTrace B a)).card) hn
  have hh := mem_filter.mp hU
  refine ⟨U,mem_powerset.mp hh.1,hh.2,?_⟩
  apply emFiber_nat (efn_root hr hb hx)
  intro V hV _ he
  exact hu V (mem_filter.mpr ⟨mem_powerset.mpr hV,
    fun _ h _ h' => (emGrid_bias le_rfl hr (he _ h _ h')).1⟩)

lemma efn_scale (hr : ∀ b∈B, 2≤b) (hb : B.Nonempty)
    (hk : ∀ P ∈ T, efnSize B a v k P)
    (hx : ∀ P ∈ T, ∀ Q ∈ T, emState B a P.2 = emState B a Q.2)
    (hB : ejBranch B a v M T) :
    (T.image (efnTrace B a)).card ≤
      ((T.image Prod.snd).image (efnWord B a v k)).card * efnTail B M := by
  rw [image_image]
  apply emFiber_nat le_rfl
  intro U hU _ hh
  refine efn_tail hr hb (fun _ hx' => hk _ (hU hx'))
    (fun _ h _ h' => hx _ (hU h) _ (hU h')) ?_ (fun _ hj _ hs => hB _ hj _ (hs.trans hU))
  intro P hp Q hq i hi
  exact congrFun (hh _ hp _ hq) ⟨i,hi⟩

end EPFTiltState

section EPFTiltFinish
open Finset Filter
open scoped Classical

variable {α β γ : Type} {a b C D n m k u v t s i j M L N H r q : ℕ}
    {B S : Finset ℕ} {X Y : Finset ℝ} {x y : ℝ} {P Q : ℕ × ℝ}
    {T U V : Finset (ℕ × ℝ)}

lemma efn_transfer {p : ℕ → ℕ → ℝ} (hb : epfModel B p) : ejTransfer B := by
  obtain ⟨b,_,_,hl⟩ := ecLaw.of_model hb
  have hn : B.Nonempty := ⟨b,hl.left⟩
  intro M
  let E := 1 + efnWidth B M + emGridSize B 1 * efnTail B M
  refine ⟨E,by unfold E;omega,?_⟩
  intro a v k T ht hx hB
  have hk (P) (hP : P ∈ T) : efnSize B a v k P :=
    ⟨(ht _ hP).1,(ht _ hP).2.1,(ht _ hP).2.2⟩
  obtain ⟨U,hU,hs,hh⟩ := efn_state hb.radix hn hx
  obtain ⟨Y,hY,hu,he⟩ := efn_reps (U.image Prod.snd) (efnWord B a v k)
  refine ⟨Y,hY.trans (image_mono Prod.snd hU),?_,efn_frame hb.radix hn
    (fun _ hx' => hk _ (hU hx')) hs (efn_sub hB hU) (by unfold E;omega) hY hu,?_⟩
  · intro x hy y hz
    obtain ⟨P,hP,rfl⟩ := mem_image.mp (hY hy)
    obtain ⟨Q,hQ,rfl⟩ := mem_image.mp (hY hz)
    exact hs P hP Q hQ
  have h₁ := efn_scale hb.radix hn (fun _ hx' => hk _ (hU hx')) hs (efn_sub hB hU)
  rw [←he,mul_comm] at h₁
  apply hh.trans
  apply (Nat.mul_le_mul_left _ h₁).trans
  rw [←mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _)

end EPFTiltFinish
section

section
open Finset Filter
open scoped Classical
variable {α β : Type} {S T U V W I J B : Finset ℕ} {X Y Z : Finset ℝ}
    {a b d h i j k l m n p q r s t u v w A C D E G H K L M N P Q R : ℕ}
    {x y z ε : ℝ} {f : Finset ℕ → ℝ} {g : Finset ℕ → Finset ℕ}

lemma eoExp (h : x ≤ n) : Real.exp x ≤ 2^(2*n) := by
  have hh : Real.exp 1 ≤ (2:ℝ)^2 :=
    by linarith only [Real.exp_one_lt_d9]
  rw [pow_mul]
  have he := pow_le_pow_left₀ (Real.exp_pos _).le hh n
  rw [←Real.exp_nat_mul,mul_one] at he
  exact (Real.exp_le_exp.mpr h).trans he

lemma eoPow (n : ℕ) : (2:ℝ)^n ≤ Real.exp n := by
  have hh : (2:ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
  have he := pow_le_pow_left₀ zero_le_two hh n
  rwa [←Real.exp_nat_mul,mul_one] at he

lemma eoNat {n m k : ℕ} (h : (n:ℝ) ≤ m*Real.exp x) (h' : x ≤ k) :
    n ≤ m*2^(2*k) := by
  exact_mod_cast h.trans (mul_le_mul_of_nonneg_left (eoExp h') (Nat.cast_nonneg _))

lemma eoLower (n : ℕ) : Real.exp ((n:ℝ)/2) ≤ 2^n := by
  have hh : Real.exp (1/2) ≤ 2 := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ (0:ℕ)) (by norm_num)
    rw [←Real.exp_nat_mul,show ((2:ℕ):ℝ)*(1/2)=1 by norm_num]
    linarith only [Real.exp_one_lt_d9]
  have he := pow_le_pow_left₀ (Real.exp_pos _).le hh n
  rw [←Real.exp_nat_mul,mul_one_div] at he
  exact he

lemma eoDepth (t h : ℕ) : ecDepth (t+h) t ≤ 8*emWeight h := by
  rw [ecDepth,Nat.add_sub_cancel_left]
  exact (Nat.log_mono_right (Nat.add_le_add_left (show 1 ≤ 3 by decide) _)).trans
    ((Nat.le_succ _).trans (emWeight_bound _))

lemma eoWeight (h : ℕ) : 1 ≤ emWeight h := emWeight_pos _

end
end

section

section
open Finset Filter
open scoped Classical
variable {α β : Type} {S T U V W I J B : Finset ℕ} {X Y Z : Finset ℝ}
    {a b d h i j k l m n p q r s t u v w A C D E G H K L M N P Q R : ℕ}
    {x y z ε : ℝ} {f : Finset ℕ → ℝ} {g : Finset ℕ → Finset ℕ}

lemma eoCarry_width (hr : ∀ b ∈ B, 2 ≤ b) (t R : ℕ) (x : ℝ) :
    epfSupport B t R x ⊆ efBefore (emLag B) (emSlots B t (R+emLag B) x) := by
  intro i hi
  obtain ⟨hl,hu⟩ := mem_Ico.mp (mem_filter.mp hi).1
  obtain ⟨s,hs,hh,hq⟩ := emToBias hr (mem_filter.mp hi).2
  exact efBefore.mem (emSlots_mono hl (Nat.add_le_add_right hu.le _) _ _ hs) hh hq

lemma eoCarry_off (hr : ∀ b ∈ B, 2 ≤ b) (U : Finset ℕ) (t R : ℕ) (x : ℝ) :
    (epfSupport B t R x \ efBefore (emLag B) (insert R U)).card ≤
      emLag B*(emSlots B t R x \ U).card := by
  apply le_trans _ (efBefore.card (emLag B) (emSlots B t R x \ U))
  apply card_le_card
  intro i hi
  obtain ⟨hi,h⟩ := mem_sdiff.mp hi
  obtain ⟨j,hj,h'⟩ := mem_biUnion.mp (emNear_subset hr _ _ _ hi)
  have he : j ∉ insert R U := fun hj => h (mem_biUnion.mpr ⟨j,hj,h'⟩)
  have hj' := (mem_insert.mp hj).resolve_left (fun h => he (mem_insert.mpr (Or.inl h)))
  exact mem_biUnion.mpr ⟨j,mem_sdiff.mpr ⟨hj',fun hu => he (mem_insert_of_mem hu)⟩,h'⟩

lemma eoCarry_union (hu : u ≤ j) (hv : j ≤ v) (B : Finset ℕ) (x : ℝ) (V : Finset ℕ) :
    (epfSupport B u v x \ V).card ≤
      (epfSupport B u j x \ V).card+(epfSupport B j v x).card := by
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro t ht
  obtain ⟨ht,hh⟩ := mem_sdiff.mp ht
  obtain ⟨h,hf⟩ := mem_filter.mp ht
  rw [mem_Ico] at h
  rcases lt_or_ge t j with h'|h'
  · exact mem_union_left _ (mem_sdiff.mpr
      ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨h.1,h'⟩,hf⟩,hh⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨mem_Ico.mpr ⟨h',h.2⟩,hf⟩)

lemma eoCarry_size (ht : U.card ≤ 2^n) (t : ℕ) (B : Finset ℕ) :
    (efBefore (emLag B) (insert t U)).card ≤ 2^(n+emLag B+1) := by
  apply (efBefore.card _ _).trans
  apply (Nat.mul_le_mul_left _ (card_insert_le t U)).trans
  rw [pow_succ,pow_add,mul_assoc,mul_comm (2^n),mul_assoc]
  have := Nat.two_pow_pos n
  gcongr
  · exact Nat.lt_two_pow_self.le
  omega

end
end

section

section
open Finset Filter
open scoped Classical
variable {α β : Type} {S T U V W I J B : Finset ℕ} {X Y Z : Finset ℝ}
    {a b d h i j k l m n p q r s t u v w A C D E G H K L M N P Q R : ℕ}
    {x y z ε : ℝ} {f : Finset ℕ → ℝ} {g : Finset ℕ → Finset ℕ}

def eoGuard (B : Finset ℕ) (D : ℕ) :=
  ∀ t l R n h k : ℕ, l ≤ R → h ≤ 2^n → ecDepth (t+R) t ≤ 2^n →
    ∀ U : Finset ℕ, U.card ≤ 2^n → ∀ X : Finset ℝ, X.Nonempty →
    (∀ x ∈ X, ∀ y ∈ X, |x-y| * 2^t ≤ 1) →
    (∀ x ∈ X, (emSlots B t (t+l) x \ U).card ≤ k) →
    (∀ x ∈ X, (emSlots B (t+l) (t+R+emLag B) x).card ≤ h) →
    ∃ Y ⊆ X, Y.Nonempty ∧ X.card ≤ Y.card * 2^(D*(k+1+(n+1)*h)) ∧
      ∀ x ∈ Y, ∀ y ∈ Y, epfTrace B (t+l) (t+R) x = epfTrace B (t+l) (t+R) y

lemma eoGuard_amount (k n h L : ℕ) :
    L*k+L*h+1+(n+L+1+1)*(L*h) ≤ (L+3)^2*(k+1+(n+1)*h) := by
  nlinarith only [Nat.zero_le (L^2*k),Nat.zero_le (L*k),Nat.zero_le (L^2*n*h),
    Nat.zero_le (L*n*h),Nat.zero_le (L*h),Nat.zero_le (n*h),Nat.zero_le L,
    Nat.zero_le k,Nat.zero_le h,Nat.zero_le (L^2)]

lemma eoGuard_exists (hl : ecLaw B a b C) : ∃ D : ℕ, 1 ≤ D ∧ eoGuard B D := by
  obtain ⟨p,hp,hm⟩ := emGuard_exists hl
  obtain ⟨c,hc⟩ := exists_nat_gt p
  have hc' : 1 ≤ c := by exact_mod_cast hp.trans hc.le
  let L := emLag B
  refine ⟨2*c*(L+3)^2,by exact Nat.mul_pos (Nat.mul_pos (by decide) hc') (by positivity),?_⟩
  intro t l R n h k hh hk hd U hU X hn hx hy hz
  let V := efBefore L (insert (t+l) U)
  have he (x) (ha : x ∈ X) :
      (epfSupport B (t+l) (t+R) x).card ≤ L*h :=
    (card_le_card (eoCarry_width hl.radix _ _ _)).trans
      ((efBefore.card _ _).trans (Nat.mul_le_mul_left _ (hz x ha)))
  have ht (x) (ha : x ∈ X) : (epfSupport B t (t+R) x \ V).card ≤ L*k+L*h :=
    (eoCarry_union (Nat.le_add_right t l) (Nat.add_le_add_left hh _) B x V).trans
      (Nat.add_le_add ((eoCarry_off hl.radix U _ _ _).trans (Nat.mul_le_mul_left _ (hy x ha)))
        (he x ha))
  have hs : L*h ≤ 2^(n+L+1) := by
    rw [pow_succ,pow_add,mul_assoc,mul_comm (2^n),mul_assoc]
    exact Nat.mul_le_mul Nat.lt_two_pow_self.le (by omega)
  have hv : ecDepth (t+R) t ≤ 2^(n+L+1) :=
    hd.trans (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨Y,hY,hn',h₁,h₂⟩ := hm t (t+l) (t+R) _ _ _ (by omega) (by omega)
    hs hv V (eoCarry_size hU _ _) X hn hx ht he
  refine ⟨Y,hY,hn',?_,h₂⟩
  rw [mul_assoc (2:ℕ),mul_assoc (2:ℕ),mul_assoc c]
  apply eoNat h₁
  rw [Nat.cast_mul c]
  apply mul_le_mul hc.le _ (by positivity) (Nat.cast_nonneg _)
  exact_mod_cast eoGuard_amount k n h L

end
end

section

section
open Finset Filter
open scoped Classical
variable {α β : Type} {S T U V W I J B : Finset ℕ} {X Y Z : Finset ℝ}
    {a b d h i j k l m n p q r s t u v w A C D E G H K L M N P Q R : ℕ}
    {x y z ε : ℝ} {f : Finset ℕ → ℝ} {g : Finset ℕ → Finset ℕ}

noncomputable def eoCount (B : Finset ℕ) (t l : ℕ) (x : ℝ) :=
  (emSlots B t (t+l) x).card

lemma eoCount_mono (B : Finset ℕ) (t : ℕ) (x : ℝ) (hh : l ≤ h) :
    eoCount B t l x ≤ eoCount B t h x :=
  card_le_card (emSlots_mono le_rfl (Nat.add_le_add_left hh _) _ _)

structure eoPanel (B : Finset ℕ) (t H C L M m Q : ℕ) (X : Finset ℝ) : Prop where
  live : X.Nonempty
  diameter : ∀ x ∈ X, ∀ y ∈ X, |x-y| * 2^t ≤ 1
  seed : ∀ x ∈ X, m ≤ eoCount B t L x
  table : ∀ h ≤ H, ∃ U : Finset ℕ, U.card ≤ 2^(C*emWeight h) ∧
    ∀ x ∈ X, Q*(emSlots B t (t+h) x \ U).card ≤ eoCount B t h x + 1
  mass : ∀ h ≤ H, ∀ n : ℕ, ∀ Y ⊆ X,
    (∀ x ∈ Y, n ≤ eoCount B t h x) →
    (∀ x ∈ Y, ∀ y ∈ Y, emLink B t (t+h) x y) →
    Y.card * 2^(n/M) ≤ X.card

lemma eoPanel.count (F : eoPanel B t H C L M m Q X) (hq : 2 ≤ Q) (hx : x ∈ X)
    (hh : h ≤ H) : eoCount B t h x ≤ 2^((C+2)*emWeight h) := by
  obtain ⟨U,hu,he⟩ := F.table h hh
  let S := emSlots B t (t+h) x
  have hc : S.card ≤ (S \ U).card + U.card := by
    apply le_trans _ (card_union_le _ _)
    exact card_le_card fun _ h => mem_union.mpr (or_iff_not_imp_right.mpr
      fun h' => mem_sdiff.mpr ⟨h,h'⟩)
  have he' : 2*(S \ U).card ≤ S.card+1 :=
    (Nat.mul_le_mul_right _ hq).trans (he x hx)
  change S.card ≤ _
  rw [add_mul,pow_add]
  have hw : 4 ≤ 2^(2*emWeight h) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by have := emWeight_pos h;omega : 2 ≤ 2*emWeight h)
  apply le_trans _ (Nat.mul_le_mul_left _ hw)
  have := Nat.two_pow_pos (C*emWeight h)
  omega

lemma eoPanel.cell (F : eoPanel B t H C L M m Q X) (hr : ∀ b ∈ B, 2 ≤ b) (hh : h ≤ H)
    (hs : Y ⊆ X) (hn : ∀ x ∈ Y, n ≤ eoCount B t h x)
    (he : ∀ x ∈ Y, ∀ y ∈ Y, |x-y| * 2^(t+h) ≤ 1) :
    Y.card * 2^(n/M) ≤ emGridSize B 1 * X.card := by
  rcases Y.eq_empty_or_nonempty with h₀|h₀
  · simp [h₀]
  let g := emGrid B (t+h) (fun b => b+1)
  have hc : (Y.image g).card ≤ emGridSize B 1 :=
    emGrid_card hr (fun _ _ => le_rfl) (fun _ h₁ _ h₂ => by rw [Nat.cast_one];exact he _ h₁ _ h₂)
  obtain ⟨i,hi,hmax⟩ := exists_max_image (Y.image g)
    (fun i => (Y.filter (fun y => g y = i)).card) (h₀.image g)
  let T := Y.filter (fun y => g y = i)
  have ht : T ⊆ Y := filter_subset _ _
  have hb : T.card * 2^(n/M) ≤ X.card := F.mass h hh n T (ht.trans hs)
    (fun _ h => hn _ (ht h)) fun _ ha _ hb => emGrid_bias (Nat.le_add_right _ _) hr
      ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  have hd : Y.card ≤ emGridSize B 1 * T.card := by
    rw [←image_id (s:=Y)]
    apply emFiber_nat hc
    rintro Z hz ⟨x,hx⟩ h'
    rw [image_id]
    exact (card_le_card (show Z ⊆ Y.filter (fun y => g y = g x) from fun y hy =>
      mem_filter.mpr ⟨hz hy,h' _ hy _ hx⟩)).trans (hmax _ (mem_image_of_mem _ (hz hx)))
  exact (Nat.mul_le_mul_right _ hd).trans
    ((mul_assoc _ _ _).le.trans (Nat.mul_le_mul_left _ hb))

end
end

section

section
open Finset Filter
open scoped Classical
variable {α β : Type} {S T U V W I J B : Finset ℕ} {X Y Z : Finset ℝ}
    {a b d h i j k l m n p q r s t u v w A C D E G H K L M N P Q R : ℕ}
    {x y z ε : ℝ} {f : Finset ℕ → ℝ} {g : Finset ℕ → Finset ℕ}

lemma eoTax (hm : 1 ≤ M) (hq : 8*D*M ≤ Q)
    (hk : Q*k ≤ n+1) (hh : Q*(N+1)*h ≤ n) :
    D*(k+1+(N+1)*h) + n/(2*M) ≤ n/M+D+1 := by
  have h₁ := (Nat.mul_le_mul_right _ hq).trans hk
  have h₂ := (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hq)).trans hh
  have h₃ := Nat.div_mul_le_self n (2*M)
  have h₄ : n < (n/M+1)*M := (Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self _)
  apply Nat.le_of_mul_le_mul_right _ hm
  linarith only [h₁,h₂,h₃,h₄,hm]

lemma eoCost (hm : 1 ≤ M) (hq : 8*D*M ≤ Q) (hQ : 1 ≤ Q) (hb : 1 ≤ b) (C n : ℕ) :
    D*((n+1)/Q+1+((C+8)*b+1)*(n/(Q*(C+9)*b))) + n/(2*M) ≤ n/M+D+1 := by
  apply eoTax hm hq
  · rw [mul_comm]
    exact Nat.div_mul_le_self _ _
  have hn : (C+8)*b+1 ≤ (C+9)*b := by linarith only [hb]
  apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left Q hn))
  rw [←mul_assoc,mul_comm]
  exact Nat.div_mul_le_self _ _

lemma eoLarge (hk : n ≤ 2^N) (A : ℕ) : n/A ≤ 2^N :=
  (Nat.div_le_self _ _).trans hk

lemma eoSmall (hh : l ≤ h) (C : ℕ) : C*emWeight l ≤ (C+8)*emWeight h :=
  Nat.mul_le_mul (Nat.le_add_right _ _) (emWeight_mono hh)

lemma eoDepth_le (hh : R ≤ h) (t C : ℕ) : ecDepth (t+R) t ≤ 2^((C+8)*emWeight h) :=
  (eoDepth t R).trans ((Nat.mul_le_mul (Nat.le_add_left _ _) (emWeight_mono hh)).trans
    Nat.lt_two_pow_self.le)

end
end

section

section
open Finset Filter
open scoped Classical
variable {α β : Type} {S T U V W I J B : Finset ℕ} {X Y Z : Finset ℝ}
    {a b d h i j k l m n p q r s t u v w A C D E G H K L M N P Q R : ℕ}
    {x y z ε : ℝ} {f : Finset ℕ → ℝ} {g : Finset ℕ → Finset ℕ}

def eoGrows (A n n' : ℕ) := n ≤ A*(n'-n)

lemma eoBound {d e : ℕ} (ht : Y.card ≤ Z.card * 2^d)
    (hu : Z.card * 2^e ≤ A * X.card) (he : d+p ≤ e+D) :
    Y.card * 2^p ≤ (A * 2^D) * X.card := by
  apply (Nat.mul_le_mul_right _ ht).trans
  rw [mul_assoc,←pow_add]
  apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2) he)).trans
  rw [pow_add,←mul_assoc]
  exact (Nat.mul_le_mul_right _ hu).trans_eq (by ring)

lemma eoPanel.slow (F : eoPanel B t H C L M m Q X) (hr : ∀ b ∈ B, 2 ≤ b)
    (hm : 1 ≤ M) (hq : 8*D*M ≤ Q) (hQ : 2 ≤ Q) (hg : eoGuard B D)
    (hl : l ≤ R) (hR : R+emLag B ≤ r) (hs : r ≤ s) (hH : s ≤ H)
    (ht : ¬emTrial B t l R 0)
    (hy : Y ⊆ X) (hn : ∀ x ∈ Y, eoCount B t l x = n)
    (he : ∀ x ∈ Y, ¬eoGrows (Q*(C+9)*emWeight s) n (eoCount B t r x)) :
    Y.card * 2^(n/(2*M)) ≤ (emGridSize B 1 * 2^(D+1)) * X.card := by
  rcases Y.eq_empty_or_nonempty with h₀|h₀
  · simp [h₀]
  obtain ⟨x,hx⟩ := h₀
  have hh : l ≤ s := by omega
  have hb : n ≤ 2^((C+8)*emWeight s) :=
    (hn x hx).symm.le.trans ((F.count hQ (hy hx) (hh.trans hH)).trans
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul (by omega) (emWeight_mono hh))))
  let A := Q*(C+9)*emWeight s
  have ha : 1 ≤ A := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (emWeight_pos _)
  obtain ⟨U,hu,hU⟩ := F.table l (hh.trans hH)
  have hc : U.card ≤ 2^((C+8)*emWeight s) :=
    hu.trans (Nat.pow_le_pow_right (by decide) (eoSmall hh _))
  have hk (x) (hx : x ∈ Y) : (emSlots B t (t+l) x \ U).card ≤ (n+1)/Q := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < Q)).mpr
    rw [mul_comm,←hn _ hx]
    exact hU _ (hy hx)
  have hd (x) (hx : x ∈ Y) : (emSlots B (t+l) (t+R+emLag B) x).card ≤ n/A := by
    apply (Nat.le_div_iff_mul_le ha).mpr
    have h' : A*(eoCount B t r x-n) < n := lt_of_not_ge (he x hx)
    apply le_trans _ h'.le
    rw [mul_comm]
    apply Nat.mul_le_mul_left
    have h₁ := hn x hx
    have h₂ := emSlots_split (Nat.le_add_right t l) (show t+l ≤ t+r by omega) B x
    unfold eoCount at *
    have h₃ := card_le_card (emSlots_mono (le_refl (t+l))
      (show t+R+emLag B ≤ t+r by omega) B x)
    omega
  obtain ⟨Z,hz,_,hc',hz'⟩ := hg t l R _ _ _ hl (eoLarge hb A) (eoDepth_le (by omega : R ≤ s) t C)
    U hc Y ⟨x,hx⟩ (fun _ hx _ hy' => F.diameter _ (hy hx) _ (hy hy')) hk hd
  refine eoBound hc' (F.cell hr (hh.trans hH) (hz.trans hy)
    (fun _ hx => (hn _ (hz hx)).ge) ?_) (eoCost hm hq (by omega) (emWeight_pos s) C n)
  intro x hx y hy'
  by_contra! h
  exact ht ⟨x,y,⟨F.diameter _ (hy (hz hx)) _ (hy (hz hy')),by simpa using h.le⟩,hz' _ hx _ hy'⟩

end
end

section

section
open Finset Filter
open scoped Classical
variable {α β : Type} {S T U V W I J B : Finset ℕ} {X Y Z : Finset ℝ}
    {a b d h i j k l m n p q r s t u v w A C D E G H K L M N P Q R : ℕ}
    {x y z ε : ℝ} {f : Finset ℕ → ℝ} {g : Finset ℕ → Finset ℕ}

lemma eoSeries_step (hq : 1 ≤ q) (h : 2^((n+1)/q) * s ≤ (2*q-(n+1) % q)*A) :
    2^(n/q)*s + A ≤ (2*q-n % q)*A := by
  have h₁ := Nat.mod_add_div n q
  have h₂ := Nat.mod_add_div (n+1) q
  have h₃ := Nat.mod_lt n hq
  have h₄ := Nat.mod_lt (n+1) hq
  by_cases hh : n % q+1 < q
  · have he : (n+1)/q = n/q := by
      by_contra hn
      rcases lt_or_gt_of_ne hn with hl|hl
      · have := Nat.mul_le_mul_left q (Nat.succ_le_of_lt hl)
        rw [Nat.mul_succ] at this
        omega
      have := Nat.mul_le_mul_left q (Nat.succ_le_of_lt hl)
      rw [Nat.mul_succ] at this
      omega
    rw [he] at h₂ h
    rw [show 2*q-n % q = 2*q-(n+1) % q+1 by omega,add_mul,one_mul]
    exact Nat.add_le_add_right h _
  have he : (n+1)/q = n/q+1 := by
    apply Nat.div_eq_of_lt_le
    · rw [mul_comm,mul_add]
      omega
    rw [mul_comm,mul_add,mul_add]
    omega
  rw [he,pow_succ,mul_assoc,mul_comm 2,←mul_assoc] at h
  have ha := h.trans (Nat.mul_le_mul_right A (Nat.sub_le _ _))
  rw [mul_assoc] at ha
  have hb : 2^(n/q)*s ≤ q*A := by linarith only [ha]
  rw [show 2*q-n % q = q+1 by omega,add_mul,one_mul]
  exact Nat.add_le_add_right hb _

lemma eoSeries (hq : 1 ≤ q) (f : ℕ → ℕ) (d : ℕ) (hf : ∀ i ≥ m, 2^(i/q)*f i ≤ A) :
    2^(m/q) * ∑ i ∈ range d, f (m+i) ≤ (2*q-m % q)*A := by
  induction d generalizing m with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ',Nat.add_zero,mul_add]
    have h := ih (m:=m+1) (fun i hi => hf i (by omega))
    have h' := eoSeries_step hq h
    simp only [Nat.add_right_comm m 1,add_assoc] at h'
    simp only [Nat.add_comm _ 1,add_assoc] at *
    exact (Nat.add_le_add_left (hf m le_rfl) _).trans h'

end
end

section

section
open Finset Filter
open scoped Classical
variable {α β : Type} {S T U V W I J B : Finset ℕ} {X Y Z : Finset ℝ}
    {a b d h i j k l m n p q r s t u v w A C D E G H K L M N P Q R : ℕ}
    {x y z ε : ℝ} {f : Finset ℕ → ℝ} {g : Finset ℕ → Finset ℕ}

lemma eoHalf {α : Type} {X Y : Finset α} (hq : 1 ≤ q) (hm : 4*q*A ≤ 2^(m/q))
    (v : α → ℕ) (h : ∀ x ∈ Y, m ≤ v x ∧ v x ≤ d)
    (hf : ∀ n ≥ m, (Y.filter (fun x => v x = n)).card * 2^(n/q) ≤ A*X.card) :
    2*Y.card ≤ X.card := by
  let f := fun n => (Y.filter (fun x => v x = n)).card
  have he : Y.card = ∑ i ∈ range (d+1), f (m+i) := by
    have hh : ∀ x ∈ Y, v x-m ∈ range (d+1) :=
      fun x hx => mem_range.mpr (by have := h x hx;omega)
    have h' := (sum_fiberwise_of_maps_to (g:=fun x => v x-m) hh (fun _ => 1 : α → ℕ)).symm
    simp only [sum_const,smul_eq_mul,mul_one] at h'
    rw [h']
    apply sum_congr rfl
    intro i hi
    apply congrArg Finset.card
    ext x
    simp only [mem_filter]
    constructor <;> rintro ⟨hx,hh⟩ <;> exact ⟨hx,by have := h x hx;omega⟩
  have hs := eoSeries hq f (d+1) (m:=m) (A:=A*X.card) (fun i hi =>
    (mul_comm _ _).le.trans (hf _ hi))
  rw [←he] at hs
  have hs' := hs.trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (m/q))
  linarith only [hs',Nat.mul_le_mul_right X.card hm]

lemma eoPanel.active (F : eoPanel B t H C L M m Q X) (hr : ∀ b ∈ B, 2 ≤ b)
    (hm : 1 ≤ M) (hq : 8*D*M ≤ Q) (hQ : 2 ≤ Q) (hg : eoGuard B D)
    (hd : 4*(2*M)*(emGridSize B 1 * 2^(D+1)) ≤ 2^(m/(2*M)))
    (hL : L ≤ l) (hl : l ≤ R) (hR : R+emLag B ≤ r) (hs : r ≤ s) (hH : s ≤ H)
    (ht : ¬emTrial B t l R 0) :
    X.card ≤ 2*(X.filter (fun x => eoGrows (Q*(C+9)*emWeight s)
      (eoCount B t l x) (eoCount B t r x))).card := by
  let P := fun x => eoGrows (Q*(C+9)*emWeight s) (eoCount B t l x) (eoCount B t r x)
  let Y := X.filter (fun x => ¬P x)
  have hy : Y ⊆ X := filter_subset _ _
  have hx : 2*Y.card ≤ X.card := by
    have hh : l ≤ H := by omega
    apply eoHalf (by omega : 1 ≤ 2*M) hd (d:=2^((C+2)*emWeight l)) (eoCount B t l)
    · exact fun _ h => ⟨(F.seed _ (hy h)).trans (eoCount_mono _ _ _ hL),F.count hQ (hy h) hh⟩
    intro n hn
    refine F.slow hr hm hq hQ hg hl hR hs hH ht ((filter_subset _ _).trans hy)
      (fun _ h => (mem_filter.mp h).2) ?_
    intro x h
    rw [←(mem_filter.mp h).2]
    exact (mem_filter.mp (mem_filter.mp h).1).2
  have he : (X.filter P).card + Y.card = X.card := card_filter_add_card_filter_not _
  change X.card ≤ 2*(X.filter P).card
  omega

end
end
