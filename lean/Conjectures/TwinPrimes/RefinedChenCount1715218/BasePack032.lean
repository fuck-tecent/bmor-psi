import Conjectures.TwinPrimes.RefinedChenCount1715218.SwitchLayerGeometry
import Conjectures.TwinPrimes.RefinedChenCount1715218.BasePack030
import Conjectures.TwinPrimes.RefinedChenCount1715218.WeightPack023
import Conjectures.TwinPrimes.RefinedChenCount1715218.BasePack026
import Conjectures.TwinPrimes.RefinedChenCount1715218.WeightPack027

section PartBaseFit

noncomputable section
namespace Chen1715.Base
open scoped Classical

def Square (L : List ℝ) (D : ℝ) : Prop :=
  ∀ k : ℕ, k < L.length → 2*(L[k]?.getD 0) + (L.take k).sum ≤ D

def Fit (L : List ℝ) (A R B C : ℝ) : Prop :=
  ∃ Q V S : List ℝ, L.Perm (Q ++ (V ++ S)) ∧ Q.sum ≤ A ∧
    V.sum + S.sum ≤ R ∧ S.sum ≤ B ∧ V.sum ≤ C

variable {L : List ℝ} {A B R C w x y D : ℝ}

theorem Square.mono (h : Square L A) (ha : A ≤ B) : Square L B :=
  fun k hk => (h k hk).trans ha

theorem Square.tail (h : Square (x::L) A) : Square L (A-x) := by
  intro k hk
  have hh := h (k+1) (by simpa)
  simp only [List.getElem?_cons_succ,List.take_succ_cons,List.sum_cons] at hh
  linarith only [hh]

theorem Fit.nil (ha : 0 ≤ A) (hr : 0 ≤ R) (hb : 0 ≤ B) (hc : 0 ≤ C) :
    Fit [] A R B C := by
  exact ⟨[],[],[],by simp,by simpa,by simpa,by simpa,by simpa⟩

theorem Fit.left (h : Fit L (A-x) R B C) : Fit (x::L) A R B C := by
  obtain ⟨Q,V,S,hp,hq,hr,hs,hv⟩ := h
  refine ⟨x::Q,V,S,by simpa using hp.cons x,?_,hr,hs,hv⟩
  rw [List.sum_cons]
  linarith only [hq]

theorem Fit.right (h : Fit L A (R-x) (B-x) C) : Fit (x::L) A R B C := by
  obtain ⟨Q,V,S,hp,hq,hr,hs,hv⟩ := h
  refine ⟨Q,V,x::S,(hp.cons x).trans ?_,hq,?_,?_,hv⟩
  · simp only [← List.append_assoc]
    exact List.perm_middle.symm
  · rw [List.sum_cons]
    linarith only [hr]
  · rw [List.sum_cons]
    linarith only [hs]

theorem Fit.swap (h : Fit (x::y::L) A R B C) : Fit (y::x::L) A R B C := by
  obtain ⟨Q,V,S,hp,hrest⟩ := h
  exact ⟨Q,V,S,(List.Perm.swap x y L).trans hp,hrest⟩

theorem Fit.two_columns (ha : 0 ≤ A) (hr : 0 ≤ R) (hs : Square L (A+R))
    (hn : ∀ x ∈ L, 0 ≤ x) :
    ∃ Q V : List ℝ, L.Perm (Q ++ V) ∧ Q.sum ≤ A ∧ V.sum ≤ R := by
  simpa only [sub_zero,zero_add] using ChenTriangle.place_tail L A R 0 0 ha hr
    (fun k hk => by simpa only [sub_zero] using hs k hk) hn

theorem just_above {t : ℝ} (ht : 0 ≤ t) (hw : 0 ≤ w) (hm : t ≤ L.sum)
    (hL : ∀ x ∈ L, 0 ≤ x ∧ x ≤ w) :
    ∃ V S : List ℝ, L.Perm (V ++ S) ∧ t ≤ V.sum ∧ V.sum ≤ t+w := by
  induction L generalizing t with
  | nil =>
    rw [List.sum_nil] at hm
    exact ⟨[],[],by simp,by simpa,by simp [add_nonneg ht hw]⟩
  | cons x L ih =>
    have hx := hL _ (List.mem_cons_self ..)
    by_cases ht' : t ≤ x
    · exact ⟨[x],L,by simp,by simpa using ht',by simpa using hx.2.trans (le_add_of_nonneg_left ht)⟩
    rw [List.sum_cons] at hm
    obtain ⟨V,S,hp,hl,hu⟩ := ih (t := t-x) (by linarith only [ht'])
      (by linarith only [hm]) (fun y hy => hL _ (List.mem_cons_of_mem _ hy))
    refine ⟨x::V,S,by simpa using hp.cons x,?_,?_⟩ <;>
      rw [List.sum_cons] <;> linarith only [hl,hu]

theorem subdivide (hb : 0 ≤ B) (hr : L.sum ≤ R) (hc : 0 ≤ C)
    (hgap : 2*(R-B) ≤ C) (hL : ∀ x ∈ L, 0 ≤ x ∧ x ≤ C) :
    ∃ V S : List ℝ, L.Perm (V ++ S) ∧ S.sum ≤ B ∧ V.sum ≤ C := by
  by_cases h : L.sum ≤ B
  · exact ⟨[],L,by simp,h,by simpa⟩
  let t := L.sum-B
  have ht : 0 ≤ t := sub_nonneg.mpr (not_le.mp h).le
  by_cases hh : ∃ x ∈ L, t ≤ x
  · obtain ⟨x,hx,hxt⟩ := hh
    have hp := List.perm_cons_erase hx
    have he := hp.sum_eq
    rw [List.sum_cons] at he
    exact ⟨[x],L.erase x,by simpa using hp,by unfold t at hxt; linarith only [he,hxt],
      by simpa using (hL _ hx).2⟩
  · have hsmall : ∀ x ∈ L, 0 ≤ x ∧ x ≤ t := by
      intro x hx
      exact ⟨(hL _ hx).1, (lt_of_not_ge fun h => hh ⟨x,hx,h⟩).le⟩
    obtain ⟨V,S,hp,hl,hu⟩ := just_above ht ht (sub_le_self L.sum hb) hsmall
    have he := hp.sum_eq
    rw [List.sum_append] at he
    unfold t at hl hu
    exact ⟨V,S,hp,by linarith only [he,hl],by linarith only [hu,hgap,hr]⟩

theorem Fit.small (ha : 0 ≤ A) (hb : 0 ≤ B) (hr : 0 ≤ R) (hc : 0 ≤ C)
    (hgap : 2*(R-B) ≤ C) (hs : Square L (A+R))
    (hL : ∀ x ∈ L, 0 ≤ x ∧ x ≤ C) : Fit L A R B C := by
  obtain ⟨Q,W,hp,hq,hw⟩ := Fit.two_columns ha hr hs (fun x hx => (hL x hx).1)
  have ht : ∀ x ∈ W, 0 ≤ x ∧ x ≤ C := by
    intro x hx
    exact hL _ (hp.mem_iff.mpr (List.mem_append_right _ hx))
  obtain ⟨V,S,he,hb',hc'⟩ := subdivide hb hw hc hgap ht
  have hsr := he.sum_eq
  rw [List.sum_append] at hsr
  exact ⟨Q,V,S,hp.trans (he.append_left Q),hq,by linarith only [hsr,hw],hb',hc'⟩

end Chen1715.Base
end

end PartBaseFit

section PartBasePairs

noncomputable section
namespace Chen1715.Base
open scoped Classical

def PairRoom (a b w : ℝ) : Prop := 2*w ≤ a ∨ (w ≤ a ∧ w ≤ b) ∨ 2*w ≤ b

def Reserve (L : List ℝ) (a b d c : ℝ) : Prop := Fit L a (b+d) b c

def Strong (L : List ℝ) (D c : ℝ) : Prop :=
  ∀ k : ℕ, k < L.length → Even k → c < L[k]?.getD 0 →
    3*(L[k]?.getD 0) + (L.take k).sum ≤ D

variable {L : List ℝ} {a b c d w u x y : ℝ}

theorem pair_room (h : 3*w ≤ a+b) : PairRoom a b w := by
  unfold PairRoom
  by_contra! hn
  have hb := hn.2.1 (by linarith only [h,hn.2.2])
  linarith only [hb,h,hn.1]

theorem pair_short (h : 3*w-u < a+b) (hn : ¬PairRoom a b w) :
    (w-u < a ∧ a < w) ∨ (2*w-u < a ∧ a < 2*w) := by
  unfold PairRoom at hn
  push Not at hn
  rcases lt_or_ge a w with h'|h'
  · exact Or.inl ⟨by linarith only [h,hn.2.2],h'⟩
  · exact Or.inr ⟨by linarith only [h,hn.2.1 h'],hn.1⟩

theorem pair_exchange (hw : 0 ≤ w) (h : 3*w-u < a+b-x-y)
    (hs : ¬(0 < u ∧ stripe w u (x-y))) :
    PairRoom (a-x) (b-y) w ∨ PairRoom (a-y) (b-x) w := by
  by_contra! hn
  have ha := pair_short (show 3*w-u < a-x+(b-y) by linarith only [h]) hn.1
  have hb := pair_short (show 3*w-u < a-y+(b-x) by linarith only [h]) hn.2
  apply hs
  rcases ha with ⟨ha,ha'⟩|⟨ha,ha'⟩ <;> rcases hb with ⟨hb,hb'⟩|⟨hb,hb'⟩
  · exact ⟨by linarith only [ha,ha'], Or.inl (by linarith only [ha,hb'])⟩
  · exact ⟨by linarith only [ha,ha'], Or.inr (abs_le.mpr
      ⟨by linarith only [ha',hb],by linarith only [ha,hb']⟩)⟩
  · exact ⟨by linarith only [ha,ha'], Or.inl (by linarith only [ha,hb',hw])⟩
  · exact ⟨by linarith only [ha,ha'], Or.inl (by linarith only [ha,hb'])⟩

theorem Reserve.left (h : Reserve L (a-x) b d c) : Reserve (x::L) a b d c := Fit.left h

theorem Reserve.right (h : Reserve L a (b-x) d c) : Reserve (x::L) a b d c := by
  unfold Reserve at h ⊢
  rw [show b-x+d=b+d-x by ring] at h
  exact Fit.right h

theorem Reserve.nil (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (hc : 2*d ≤ c) :
    Reserve [] a b d c :=
  Fit.nil ha (add_nonneg hb hd) hb (by linarith only [hd,hc])

theorem Reserve.single (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (hc : 2*d ≤ c)
    (h : PairRoom a b w) (hw : 0 ≤ w) : Reserve [w] a b d c := by
  rcases h with h|h|h
  · exact Reserve.left (Reserve.nil (by linarith only [h,hw]) hb hd hc)
  · exact Reserve.left (Reserve.nil (sub_nonneg.mpr h.1) hb hd hc)
  · exact Reserve.right (Reserve.nil ha (by linarith only [h,hw]) hd hc)

theorem Reserve.pair (ha : 0 ≤ a) (hb : 0 ≤ b) (h : PairRoom a b x) (hy : y ≤ x)
    (hh : ∀ a' b' : ℝ, 0 ≤ a' → 0 ≤ b' → a'+b'=a+b-x-y → Reserve L a' b' d c) :
    Reserve (x::y::L) a b d c := by
  rcases h with h|h|h
  · exact Reserve.left (Reserve.left (hh _ _ (by linarith only [h,hy]) hb (by ring)))
  · exact Reserve.left (Reserve.right (hh _ _ (sub_nonneg.mpr h.1)
      (by linarith only [hy,h.2]) (by ring)))
  · exact Reserve.right (Reserve.right (hh _ _ ha (by linarith only [h,hy]) (by ring)))

theorem Reserve.small (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (hc : 2*d ≤ c)
    (hs : Square L (a+b+d)) (hL : ∀ x ∈ L, 0 ≤ x ∧ x ≤ c) :
    Reserve L a b d c := by
  exact Fit.small ha hb (add_nonneg hb hd) (by linarith only [hd,hc])
    (by linarith only [hc]) (hs.mono (by linarith)) hL

theorem Reserve.strong (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (hc : 2*d ≤ c)
    (hs : Square L (a+b+d)) (hL : ∀ x ∈ L, 0 ≤ x)
    (hord : L.Pairwise (· ≥ ·)) (h : Strong L (a+b) c) : Reserve L a b d c := by
  induction L using List.twoStepInduction generalizing a b with
  | nil => exact Reserve.nil ha hb hd hc
  | singleton x =>
    by_cases hx : x ≤ c
    · exact Reserve.small ha hb hd hc hs (by simpa using And.intro (hL x (by simp)) hx)
    · have hh := h 0 (by simp) (by decide) (by simpa using lt_of_not_ge hx)
      simp only [List.getElem?_cons_zero, Option.getD_some, List.take_zero, List.sum_nil,add_zero] at hh
      exact Reserve.single ha hb hd hc (pair_room hh) (hL x (by simp))
  | cons_cons x y L ih =>
    obtain ⟨hx,hord'⟩ := List.pairwise_cons.mp hord
    by_cases hx' : x ≤ c
    · apply Reserve.small ha hb hd hc hs
      intro u hu
      refine ⟨hL u hu,?_⟩
      rcases List.mem_cons.mp hu with rfl | hu
      · exact hx'
      · exact le_trans (hx u hu) hx'
    have hh := h 0 (by simp) (by decide) (by simpa using lt_of_not_ge hx')
    simp only [List.getElem?_cons_zero, Option.getD_some, List.take_zero, List.sum_nil,add_zero] at hh
    refine Reserve.pair ha hb (pair_room hh) (hx _ (List.mem_cons_self ..)) ?_
    intro a' b' ha' hb' he
    apply ih ha' hb' (hs.tail.tail.mono (by linarith only [he]))
      (fun u hu => hL _ (by simp [hu])) (List.pairwise_cons.mp hord').2
    intro k hk hev hw
    have hh' := h (k+2) (by simp [hk]) (hev.add (by decide : Even 2)) (by simpa using hw)
    simp only [List.getElem?_cons_succ,List.take_succ_cons,List.sum_cons] at hh'
    linarith only [hh',he]

end Chen1715.Base
end

end PartBasePairs

section PartBaseMarkFit

noncomputable section
namespace Chen1715.Base
open scoped Classical

def ValidList (μ : ℝ) (L : List ℝ) : Prop :=
  ∀ k : ℕ, k < L.length →
    ¬ gate k ((L[k]?.getD 0 - eps)/3 -
      (dMark - μ - (L.take k).sum - 3*(L[k]?.getD 0)))
      (L[0]?.getD 0 - L[1]?.getD 0) (L[k]?.getD 0)

def HeadCube (μ : ℝ) (L : List ℝ) : Prop :=
  ∀ x ∈ L, μ + 3*x ≤ 0.58119

variable {L : List ℝ} {a b c d w x y μ : ℝ}

theorem Reserve.head (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (hc : 2*d ≤ c)
    (hs : Square (w::L) (a+b+d)) (hn : ∀ x ∈ w::L, 0 ≤ x)
    (hord : (w::L).Pairwise (· ≥ ·)) (hroom : PairRoom a b w)
    (h : ∀ k : ℕ, k < (w::L).length → 2 ≤ k → Even k → c < (w::L)[k]?.getD 0 →
      3*((w::L)[k]?.getD 0) + ((w::L).take k).sum ≤ a+b) :
    Reserve (w::L) a b d c := by
  cases L with
  | nil => exact Reserve.single ha hb hd hc hroom (hn _ (List.mem_cons_self ..))
  | cons y L =>
    obtain ⟨hwy,hord'⟩ := List.pairwise_cons.mp hord
    refine Reserve.pair ha hb hroom (hwy _ (List.mem_cons_self ..)) ?_
    intro a' b' ha' hb' he
    apply Reserve.strong ha' hb' hd hc (hs.tail.tail.mono (by linarith only [he]))
      (fun u hu => hn _ (by simp [hu])) (List.pairwise_cons.mp hord').2
    intro k hk hev hw
    have hh := h (k+2) (by simp [hk]) (by omega) (hev.add (by decide : Even 2))
      (by simpa using hw)
    simp only [List.getElem?_cons_succ,List.take_succ_cons,List.sum_cons] at hh
    linarith only [hh,he]

theorem marked_pair_tail (hd : 0 ≤ d) (hc : c = eps + 3*d)
    (hwt : dMark - μ < a + b + d)
    (hs : Square (w::L) (a+b-x-y+d)) (hn : ∀ u ∈ w::L, 0 ≤ u)
    (hord : (w::L).Pairwise (· ≥ ·)) (hw : c < w)
    (hx : x ≤ a) (hx' : x ≤ b) (hy : y ≤ a) (hy' : y ≤ b)
    (h : ValidList μ (x::y::w::L)) : Reserve (x::y::w::L) a b d c := by
  have hc' : 2*d ≤ c := by unfold eps at hc; linarith only [hc,hd]
  have hroom : PairRoom (a-x) (b-y) w ∨ PairRoom (a-y) (b-x) w := by
    let u := (w-eps)/3 - (dMark-μ-(x+y)-3*w)
    apply pair_exchange (u := u) (hn _ (List.mem_cons_self ..))
    · unfold u
      linarith only [hwt,hw,hc]
    · intro hu
      have h' := h 2 (by simp)
      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
        List.take_succ_cons,List.take_zero,List.sum_cons,List.sum_nil,add_zero] at h'
      exact h' ⟨by decide,le_rfl,hu.1,fun _ => hu.2⟩
  have htail (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
      (he : A+B=a+b-x-y) (hp : PairRoom A B w) : Reserve (w::L) A B d c := by
    apply Reserve.head hA hB hd hc' (hs.mono (by linarith only [he])) hn hord hp
    intro k hk h₂ hev hbig
    have hh := h (k+2) (by simp only [List.length_cons] at hk ⊢; omega)
    simp only [List.getElem?_cons_succ, List.take_succ_cons, List.sum_cons] at hh
    by_contra! hbad
    exact hh ⟨hev.add (by decide : Even 2),by omega,
      by linarith only [he,hwt,hbad,hbig,hc], fun he' => by omega⟩
  rcases hroom with hr|hr
  · exact Reserve.left (Reserve.right (htail _ _ (sub_nonneg.mpr hx) (sub_nonneg.mpr hy')
      (by ring) hr))
  · exact Fit.swap (Reserve.left (Reserve.right
      (htail _ _ (sub_nonneg.mpr hy) (sub_nonneg.mpr hx') (by ring) hr)))

theorem marked_fit {t : ℝ} (ht : 0.4188 ≤ t) (ht' : t ≤ 1/2)
    (hm : μ ≤ 0.332801) (hs : Square L (0.58119 - μ))
    (hn : ∀ x ∈ L, 0 ≤ x ∧ x ≤ 0.105001) (hord : L.Pairwise (· ≥ ·))
    (hh : HeadCube μ L) (h : ValidList μ L) :
    Reserve L (t-μ-0.000001) (1-2*t) (0.5812+t-1) (4+3*t-9*0.5812) := by
  let A := t-μ-0.000001
  let B := 1-2*t
  let d := 0.5812+t-1
  let c := 4+3*t-9*0.5812
  change Reserve L A B d c
  have ha : 0 ≤ A := by unfold A; linarith only [ht,hm]
  have hb : 0 ≤ B := by unfold B; linarith only [ht']
  have hd : 0 ≤ d := by unfold d; linarith only [ht]
  have hc : c = eps + 3*d := by unfold eps c d; ring
  have hc' : 2*d ≤ c := by unfold c d; linarith only [ht]
  have ht₀ : dMark - μ < A+B+d := by unfold dMark A B d; linarith
  have hs' : Square L (A+B+d) := hs.mono (by unfold A B d; linarith)
  cases L with
  | nil => exact Reserve.nil ha hb hd hc'
  | cons x L =>
    by_cases hx : x ≤ c
    · apply Reserve.small ha hb hd hc' hs'
      intro u hu
      refine ⟨(hn _ hu).1,?_⟩
      rcases List.mem_cons.mp hu with rfl|hu
      · exact hx
      · exact le_trans ((List.pairwise_cons.mp hord).1 u hu) hx
    have hxA : x ≤ A := by
      unfold A
      linarith only [ht,hm,hh _ (List.mem_cons_self ..)]
    have hxB : x ≤ B := by
      unfold B
      unfold c at hx
      linarith only [hx,(hn _ (List.mem_cons_self ..)).2]
    cases L with
    | nil => exact Reserve.left (Reserve.nil (sub_nonneg.mpr hxA) hb hd hc')
    | cons y L =>
      have hyx : y ≤ x := (List.pairwise_cons.mp hord).1 _ (List.mem_cons_self ..)
      have hyA := hyx.trans hxA
      have hyB := hyx.trans hxB
      have ht' : Square L (A+B-x-y+d) := hs'.tail.tail.mono (by linarith)
      have hn' (u : ℝ) (hu : u ∈ L) := (hn u (by simp [hu])).1
      have hp := (List.pairwise_cons.mp (List.pairwise_cons.mp hord).2).2
      cases L with
      | nil => exact Reserve.left (Reserve.right (Reserve.nil (sub_nonneg.mpr hxA)
          (sub_nonneg.mpr hyB) hd hc'))
      | cons w L =>
        by_cases hw : w ≤ c
        · apply Reserve.left
          apply Reserve.right
          apply Reserve.small (sub_nonneg.mpr hxA) (sub_nonneg.mpr hyB) hd hc'
            (ht'.mono (by linarith))
          intro u hu
          refine ⟨hn' _ hu,?_⟩
          rcases List.mem_cons.mp hu with rfl|hu
          · exact hw
          · exact le_trans ((List.pairwise_cons.mp hp).1 u hu) hw
        exact marked_pair_tail hd hc ht₀ ht' hn' hp (lt_of_not_ge hw)
          hxA hxB hyA hyB h

end Chen1715.Base
end

end PartBaseMarkFit

section PartBaseLowerFit

noncomputable section
namespace Chen1715.Base

variable {L : List ℝ} {a b c d w : ℝ}

theorem small_of_entries (hn : ∀ x ∈ L, 0 ≤ x)
    (hs : ∀ k : ℕ, k < L.length → L[k]?.getD 0 ≤ c) :
    ∀ x ∈ L, 0 ≤ x ∧ x ≤ c := by
  intro x hx
  obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem hx
  refine ⟨hn _ hx,?_⟩
  simpa only [List.getElem?_eq_getElem hk,Option.getD_some] using hs k hk

theorem Reserve.initial (n : ℕ) (hw : 0 ≤ w) (ha : (n:ℝ)*w ≤ a) (hb : w ≤ b)
    (hd : 0 ≤ d) (hc : 2*d ≤ c)
    (hs : Square L (a+b+d)) (hn : ∀ x ∈ L, 0 ≤ x ∧ x ≤ w)
    (ht : ∀ k : ℕ, k < L.length → n+1 ≤ k → L[k]?.getD 0 ≤ c) :
    Reserve L a b d c := by
  induction n generalizing a L with
  | zero =>
    have ha' : 0 ≤ a := by simpa using ha
    cases L with
    | nil => exact Reserve.nil ha' (hw.trans hb) hd hc
    | cons x L =>
      apply Reserve.right
      apply Reserve.small ha' (sub_nonneg.mpr ((hn _ (List.mem_cons_self ..)).2.trans hb))
        hd hc (hs.tail.mono (by linarith))
      apply small_of_entries (fun t h => (hn _ (List.mem_cons_of_mem _ h)).1)
      intro k hk
      simpa using ht (k+1) (by simpa using hk) (by omega)
  | succ n ih =>
    cases L with
    | nil => exact Reserve.nil ((show 0 ≤ ((n+1:ℕ):ℝ)*w by positivity).trans ha) (hw.trans hb) hd hc
    | cons x L =>
      have hx := (hn _ (List.mem_cons_self ..)).2
      push_cast at ha
      apply Reserve.left
      refine ih (by linarith only [ha,hx]) (hs.tail.mono (by linarith))
        (fun t h => hn _ (List.mem_cons_of_mem _ h)) ?_
      intro k hk hn
      simpa using ht (k+1) (by simpa using hk) (by omega)

theorem lower_fit {t : ℝ} (ht : 0.423 ≤ t) (ht' : t ≤ 1/2)
    (hs : Square L 0.57696) (hn : ∀ x ∈ L, 0 ≤ x ∧ x ≤ 0.105001)
    (htail : ∀ k : ℕ, k < L.length → 5 ≤ k → L[k]?.getD 0 ≤ 0.073) :
    Reserve L (t-0.000001) (1-2*t) (0.577+t-1) (4+3*t-9*0.577) := by
  let A := t-0.000001
  let B := 1-2*t
  let d := 0.577+t-1
  let c := 4+3*t-9*0.577
  change Reserve L A B d c
  have ha : 0 ≤ A := by unfold A; linarith only [ht]
  have hb : 0 ≤ B := by unfold B; linarith only [ht']
  have hd : 0 ≤ d := by unfold d; linarith only [ht]
  have hc : 2*d ≤ c := by unfold c d; linarith only [ht]
  have hs' : Square L (A+B+d) := hs.mono (by unfold A B d; linarith)
  by_cases h : 0.105001 ≤ c
  · exact Reserve.small ha hb hd hc hs' (fun x hx => ⟨(hn _ hx).1,(hn _ hx).2.trans h⟩)
  · unfold c at h
    refine Reserve.initial 4 (w := 0.105001) (by norm_num) (by unfold A; norm_num; linarith only [ht])
      (by unfold B; linarith only [h]) hd hc hs' hn ?_
    intro k hk he
    exact (htail k hk he).trans (by unfold c; linarith only [ht])

end Chen1715.Base
end

end PartBaseLowerFit

section PartBaseShape

noncomputable section
namespace Chen1715.Base
open scoped Classical

def ListShape (t μ : ℝ) (L : List ℝ) : Prop :=
  ∃ Q R S : List ℝ, L.Perm (Q ++ (R ++ S)) ∧
    Weight.Shape t (μ + Q.sum + 1/10^7) R.sum S.sum

variable {L : List ℝ} {t v D q r s μ : ℝ}

theorem short_shape (ht : 0.333 ≤ t) (hD : D ≤ 0.5812)
    (hv : 0.577 ≤ D) (ht' : t ≤ 1-D-0.0000002)
    (hq : 0 ≤ q) (hr : 0 ≤ r) (hq' : q ≤ t-0.0000009) (hr' : r ≤ D-t) :
    Weight.Shape t q r 0 := by
  refine ⟨hq,hr,le_rfl,?_,?_,?_,?_,Or.inl ⟨?_,rfl,?_⟩⟩
  · linarith only [hq']
  · linarith only [ht',hv,hq']
  · linarith only [hq',hr',hD]
  · linarith only [ht,hD,hr']
  · linarith only [ht',hv]
  · apply ChenTriangle.SieveColumns.toShape _ hq hr le_rfl
    exact ⟨by linarith only [hq'],by linarith only [ht',hr'],by linarith only [ht,hD,hr']⟩

theorem long_shape (ht : 0.333 ≤ t) (ht' : t ≤ 1/2) (hv : t ≤ v)
    (hv' : v ≤ t+0.0000002) (hvD : 1-D ≤ v) (hD : D ≤ 0.5812)
    (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hq' : q ≤ v-0.0000009) (hs' : s ≤ 1-2*v) (hR : r+s ≤ D-v)
    (hr' : r ≤ 4+3*v-9*D) : Weight.Shape t q r s := by
  refine ⟨hq,hr,hs,?_,?_,?_,?_,Or.inr ⟨?_,?_,?_⟩⟩
  · linarith only [hv',hq']
  · linarith only [ht',hv',hq']
  · linarith only [hq',hR,hD]
  · linarith only [ht,hv,hD,hR]
  · linarith only [hv,hs']
  · linarith only [hv,hvD,hq',hR,hr']
  · linarith only [hv,hq',hR,hr']

theorem list_shape (ht : 0.333 ≤ t) (ht' : t ≤ 1/2)
    (hD : D ≤ 0.5812) (hD' : 0.577 ≤ D)
    (hm : 0 ≤ μ) (hm' : μ ≤ 0.332801)
    (hs : Square L (D-0.00001-μ)) (hn : ∀ x ∈ L, 0 ≤ x)
    (hp : ∀ v : ℝ, 1-D ≤ v → v ≤ 1/2 →
      Reserve L (v-μ-0.000001) (1-2*v) (D+v-1) (4+3*v-9*D)) :
    ListShape t μ L := by
  by_cases hc : t ≤ 1-D-0.0000002
  · obtain ⟨Q,R,hperm,hq,hr⟩ := Fit.two_columns
      (show 0 ≤ t-μ-0.000001 by linarith only [ht,hm'])
      (show 0 ≤ D-t by linarith only [hD',hc]) (hs.mono (by linarith)) hn
    have hq' : 0 ≤ Q.sum := List.sum_nonneg fun x hx =>
      hn _ (hperm.mem_iff.mpr (List.mem_append_left _ hx))
    have hr' : 0 ≤ R.sum := List.sum_nonneg fun x hx =>
      hn _ (hperm.mem_iff.mpr (List.mem_append_right _ hx))
    refine ⟨Q,R,[],by simpa using hperm,?_⟩
    rw [List.sum_nil]
    exact short_shape ht hD hD' hc (by positivity) hr' (by linarith only [hq]) hr
  let u := max t (1-D)
  have hu : 1-D ≤ u := le_max_right ..
  have hut : t ≤ u := le_max_left ..
  have huv : u ≤ t+0.0000002 := max_le (by linarith) (by linarith only [hc])
  obtain ⟨Q,R,S,hperm,hq,hR,hs',hr⟩ := hp u hu (max_le ht' (by linarith only [hD']))
  have hq' : 0 ≤ Q.sum := List.sum_nonneg fun x hx =>
    hn _ (hperm.mem_iff.mpr (List.mem_append_left _ hx))
  have hr' : 0 ≤ R.sum := List.sum_nonneg fun x hx =>
    hn _ (hperm.mem_iff.mpr (List.mem_append_right _ (List.mem_append_left _ hx)))
  have hs'' : 0 ≤ S.sum := List.sum_nonneg fun x hx =>
    hn _ (hperm.mem_iff.mpr (List.mem_append_right _ (List.mem_append_right _ hx)))
  exact ⟨Q,R,S,hperm,long_shape ht ht' hut huv hu hD (by positivity) hr' hs''
    (by linarith only [hq]) hs' (by linarith only [hR]) hr⟩

theorem list_shape_mark (ht : 0.333 ≤ t) (ht' : t ≤ 1/2)
    (hm : 0 ≤ μ) (hm' : μ ≤ 0.332801)
    (hs : Square L (0.58119 - μ)) (hn : ∀ x ∈ L, 0 ≤ x ∧ x ≤ 0.105001)
    (hord : L.Pairwise (· ≥ ·)) (hh : HeadCube μ L) (h : ValidList μ L) :
    ListShape t μ L := by
  apply list_shape (D := 0.5812) ht ht' le_rfl (by norm_num) hm hm'
    (hs.mono (by linarith)) (fun x hx => (hn _ hx).1)
  intro v hv hv'
  exact marked_fit (by linarith only [hv]) hv' hm' hs hn hord hh h

theorem list_shape_lower (ht : 0.333 ≤ t) (ht' : t ≤ 1/2)
    (hs : Square L 0.57696) (hn : ∀ x ∈ L, 0 ≤ x ∧ x ≤ 0.105001)
    (htail : ∀ k : ℕ, k < L.length → 5 ≤ k → L[k]?.getD 0 ≤ 0.073) :
    ListShape t 0 L := by
  apply list_shape (D := 0.577) ht ht' (by norm_num) le_rfl le_rfl (by norm_num)
    (hs.mono (by linarith)) (fun x hx => (hn _ hx).1)
  intro v hv hv'
  rw [sub_zero]
  exact lower_fit (by linarith only [hv]) hv' hs hn htail

end Chen1715.Base
end

end PartBaseShape

section PartBasePartition

noncomputable section
namespace Chen1715.Base
open Finset
open scoped Classical

def Packed {n : ℕ} (t μ : ℝ) (v : Fin n → ℝ) : Prop :=
  ∃ L R S : Finset (Fin n), L ∪ (R ∪ S) = univ ∧ Disjoint L (R ∪ S) ∧ Disjoint R S ∧
    Weight.Shape t (μ + (∑ i ∈ L, v i) + 1/10^7) (∑ i ∈ R, v i) (∑ i ∈ S, v i)

variable {n : ℕ} {v : Fin n → ℝ} {t μ D : ℝ}

theorem packed_of_list_shape (h : ListShape t μ (List.ofFn v)) : Packed t μ v := by
  obtain ⟨Q,R,S,hp,hs⟩ := h
  rw [List.ofFn_eq_map] at hp
  have hm : Relation.Comp (· = List.map v ·) (·.Perm ·) (Q ++ (R ++ S)) (List.finRange n) := by
    rw [List.eq_map_comp_perm]
    exact hp.symm
  obtain ⟨T,he,ht⟩ := hm
  obtain ⟨A,U,hu,ha,hu'⟩ := List.append_eq_map_iff.mp he
  obtain ⟨B,C,hbc,hb,hc⟩ := List.map_eq_append_iff.mp hu'
  subst U T
  have hnd := ht.nodup_iff.mpr (List.nodup_finRange n)
  obtain ⟨hA,hU,hAU⟩ := List.nodup_append.mp hnd
  obtain ⟨hB,hC,hBC⟩ := List.nodup_append.mp hU
  refine ⟨A.toFinset,B.toFinset,C.toFinset,?_,?_,?_,?_⟩
  · ext i
    simp only [mem_union, List.mem_toFinset, mem_univ, iff_true]
    simpa only [List.mem_append] using ht.mem_iff.mpr (List.mem_finRange i)
  · rw [← List.toFinset_append, List.disjoint_toFinset_iff_disjoint]
    exact fun _ h h' => hAU _ h _ h' rfl
  · rw [List.disjoint_toFinset_iff_disjoint]
    exact fun _ h h' => hBC _ h _ h' rfl
  · rwa [List.sum_toFinset v hA, List.sum_toFinset v hB, List.sum_toFinset v hC, ha,hb,hc]

theorem ofFn_entry (v : Fin n → ℝ) (i : ℕ) (hi : i < n) :
    (List.ofFn v)[i]?.getD 0 = v ⟨i,hi⟩ := by
  rw [List.getElem?_eq_getElem (by simpa using hi), Option.getD_some,List.getElem_ofFn]

theorem ofFn_take (v : Fin n → ℝ) (i : ℕ) (hi : i < n) :
    ((List.ofFn v).take i).sum = ∑ j ∈ Iio (⟨i,hi⟩ : Fin n), v j := by
  rw [List.sum_take_ofFn]
  apply sum_congr _ (fun _ _ => rfl)
  ext j
  simp only [mem_filter,mem_univ,true_and,mem_Iio]
  rfl

theorem ofFn_square (h : ∀ i, (∑ j ∈ Iio i, v j) + 2*v i ≤ D) :
    Square (List.ofFn v) D := by
  intro k hk
  rw [List.length_ofFn] at hk
  rw [ofFn_entry v k hk, ofFn_take v k hk, add_comm]
  exact h _

theorem ofFn_valid (h : valid μ v) : ValidList μ (List.ofFn v) := by
  intro k hk
  rw [List.length_ofFn] at hk
  rw [ofFn_entry v k hk, ofFn_take v k hk]
  intro hg
  have hk' := hg.2.1
  rw [ofFn_entry v 0 (by omega),ofFn_entry v 1 (by omega)] at hg
  apply h ⟨k,hk⟩
  rwa [firstTwo,dite_eq_left (show 0 < n by omega),dite_eq_left (show 1 < n by omega)]

theorem ofFn_bounded {a b : ℝ} (h : ∀ i, a ≤ v i ∧ v i ≤ b) :
    ∀ x ∈ List.ofFn v, a ≤ x ∧ x ≤ b := by
  intro x hx
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
  exact h i

theorem ofFn_order (h : Antitone v) : (List.ofFn v).Pairwise (· ≥ ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  rw [List.getElem_ofFn,List.getElem_ofFn]
  exact h (Fin.le_def.mpr hij.le)

theorem packed_mark (ht : 0.333 ≤ t) (ht' : t ≤ 1/2)
    (hm : 0 ≤ μ) (hm' : μ ≤ 0.332801)
    (hs : ∀ i, (∑ j ∈ Iio i, v j) + 2*v i ≤ 0.58119 - μ)
    (hn : ∀ i, 0 ≤ v i ∧ v i ≤ 0.105001) (hord : Antitone v)
    (hh : ∀ i, μ + 3*v i ≤ 0.58119) (h : valid μ v) : Packed t μ v := by
  apply packed_of_list_shape
  apply list_shape_mark ht ht' hm hm' (ofFn_square hs) (ofFn_bounded hn) (ofFn_order hord)
    _ (ofFn_valid h)
  intro x hx
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
  exact hh i

theorem packed_lower (ht : 0.333 ≤ t) (ht' : t ≤ 1/2)
    (hs : ∀ i, (∑ j ∈ Iio i, v j) + 2*v i ≤ 0.57696)
    (hn : ∀ i, 0 ≤ v i ∧ v i ≤ 0.105001)
    (htail : ∀ i, 5 ≤ i.val → v i ≤ 0.073) : Packed t 0 v := by
  apply packed_of_list_shape
  apply list_shape_lower ht ht' (ofFn_square hs) (ofFn_bounded hn)
  intro k hk h
  rw [List.length_ofFn] at hk
  rw [ofFn_entry v k hk]
  exact htail _ h

end Chen1715.Base
end

end PartBasePartition

section PartBaseTuple

noncomputable section
namespace Chen1715.Base
open Finset Real Dyadic2k.RI Filter
open Chen1715.Profile (rounding rounding_limit)
open scoped Classical

open private Dyadic2k.RI.rosser_tuple_prefix_square
  from Conjectures.Goldbach.WeakChen17693SmallFactorTail.RI.RosserBox

def Fine (X : ℕ) (u : ℝ) : Prop :=
  2 ≤ X ∧ ((⌈1/u⌉₊ : ℝ)+4) * rounding X ≤ 0.000001

theorem eventually_fine (u : ℝ) : ∀ᶠ X : ℕ in atTop, Fine X u := by
  have hl := rounding_limit.const_mul ((⌈1/u⌉₊:ℝ)+4)
  rw [mul_zero] at hl
  filter_upwards [eventually_ge_atTop 2,hl.eventually
    (eventually_lt_nhds (show (0:ℝ) < 0.000001 by norm_num))] with X hX he
  exact ⟨hX,he.le⟩

variable {n X j D : ℕ} {x : Fin n → ℕ} {u d : ℝ}

theorem Fine.size_gt_one (h : Fine X u) : 1 < (X:ℝ) := by
  exact_mod_cast (show 1 < X from h.1)

theorem Fine.tiny (h : Fine X u) : rounding X ≤ 0.000001 := by
  exact le_trans (le_mul_of_one_le_left (rounding_nonneg h.size_gt_one)
    (show (1:ℝ) ≤ (⌈1/u⌉₊:ℝ)+4 by linarith only [Nat.cast_nonneg (α := ℝ) ⌈1/u⌉₊])) h.2

theorem Fine.band (h : Fine X u) {p : ℕ} (hp : p ∈ large X u) (hu : 0 < u) :
    0 ≤ dyad X p ∧ dyad X p ≤ 0.105001 := by
  have hz := large_size h.size_gt_one hp
  unfold z at hz
  have hv := dyad_size_all h.size_gt_one p
  exact ⟨(hu.le.trans (large_lower h.size_gt_one hp)).trans hv.1,
    by linarith only [hv.2,hz,h.tiny]⟩

theorem Fine.tag (h : Fine X u) (hj : (markBin X j).Nonempty) :
    0 ≤ tag X j ∧ tag X j ≤ 0.332801 := by
  obtain ⟨r,hr⟩ := hj
  obtain ⟨hr',he⟩ := mem_filter.mp hr
  have hv := dyad_size_all h.size_gt_one r
  have hb := Profile.marks_size h.1 hr'
  unfold b at hb
  rw [← he]
  change 0 ≤ dyad X r ∧ dyad X r ≤ 0.332801
  exact ⟨(Profile.z_pos.le.trans hb.1).trans hv.1,by linarith only [hv.2,hb.2,h.tiny]⟩

theorem dyad_mono (hX : 1 < (X:ℝ)) : Monotone (dyad X) := by
  intro p q h
  unfold dyad tag
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (add_le_add_left (Nat.cast_le.mpr (Nat.log_mono_right h)) _)
      (by positivity)) (log_pos hX).le

theorem rosser_row (hX : Fine X u) (hn : n ≤ ⌈1 / u⌉₊)
    (hD : (D:ℝ) ≤ (X:ℝ)^d) (hp : ∀ i, (x i).Prime)
    (T : Finset (Fin n)) (i : Fin n) (hb : (∏ j ∈ T, x j) * x i^2 ≤ D) :
    (∑ j ∈ T, dyad X (x j)) + 2*dyad X (x i) ≤ d+0.000001 := by
  have hx := hX.size_gt_one
  have he : (∏ j ∈ T, (x j:ℝ)) * (x i:ℝ)^2 ≤ (X:ℝ)^d :=
    le_trans (by exact_mod_cast hb) hD
  have hp' (j) : 0 < (x j:ℝ) := Nat.cast_pos.mpr (hp j).pos
  have hl : 0 < ∏ j ∈ T, (x j:ℝ) := prod_pos fun j _ => hp' j
  have hlog := log_le_log (mul_pos hl (pow_pos (hp' i) 2)) he
  rw [log_mul hl.ne' (pow_pos (hp' i) 2).ne', log_pow, log_rpow (zero_lt_one.trans hx),
    log_prod (fun j _ => (hp' j).ne')] at hlog
  have h₀ : (∑ j ∈ T, size X (x j)) + 2*size X (x i) ≤ d := by
    simp only [size,← sum_div,← mul_div_assoc,← add_div]
    rw [div_le_iff₀ (log_pos hx)]
    push_cast at hlog
    exact hlog
  have h₁ : ∑ j ∈ T, dyad X (x j) ≤ (∑ j ∈ T, size X (x j)) + T.card * rounding X := by
    refine (sum_le_sum fun j _ => (dyad_size_all hx (x j)).2).trans_eq ?_
    rw [sum_add_distrib, sum_const, nsmul_eq_mul]
  have h₂ : (T.card:ℝ) ≤ ⌈1/u⌉₊ := by
    exact_mod_cast (le_trans (by simpa using card_le_univ T : T.card ≤ n) hn)
  have h₃ := mul_le_mul_of_nonneg_right h₂ (rounding_nonneg hx)
  linarith only [h₀,h₁,h₃,hX.2,rounding_nonneg hx,(dyad_size_all hx (x i)).2]

theorem level_le {d : ℝ} (hX : 1 < (X:ℝ)) (hd : d ≤ 1) (hD : (D:ℝ) ≤ (X:ℝ)^d) :
    D ≤ X := by
  exact_mod_cast hD.trans ((rpow_le_rpow_of_exponent_le hX.le hd).trans_eq (rpow_one _))

theorem rosser_rows {a : Bool} (hX : Fine X u) (hu : 0 < u) (hd : d ≤ 1)
    (hD : (D:ℝ) ≤ (X:ℝ)^d) (h : tupleRosserCut D a x)
    (hp : ∀ i, x i ∈ large X u) (hhead : a = false → ∀ i, x i ^ 2 ≤ D) :
    (∀ i, (∑ j ∈ Iio i, dyad X (x j)) + 2*dyad X (x i) ≤ d+0.000001) ∧
    (∀ i, (if a then ¬Even (i.val+1) else Even (i.val+1)) →
      (∑ j ∈ Iic i, dyad X (x j)) + 2*dyad X (x i) ≤ d+0.000001) := by
  have hn := rosser_tuple_rank_le hu (show 1 < X from hX.1)
    (level_le hX.size_gt_one hd hD) (fun i => (mem_filter.mp (hp i)).2) h
  have hprime (i) := (large_prime (hp i)).1
  exact ⟨fun i => rosser_row hX hn hD hprime _ _
    (Dyadic2k.RI.rosser_tuple_prefix_square a h hprime hhead i),
    fun i hi => rosser_row hX hn hD hprime _ _ (h.2.2 i hi).le⟩

theorem lower_square_head {p : ℕ} (hX : Fine X u) (hp : p ∈ large X u) :
    p^2 ≤ lowerLevel X := by
  unfold lowerLevel
  apply Nat.le_floor
  push_cast
  have hv := Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp (mem_filter.mp hp).1).1)
  have hx := zero_lt_one.trans hX.size_gt_one
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hv.le 2).trans ?_
  rw [← rpow_mul_natCast hx.le]
  apply rpow_le_rpow_of_exponent_le hX.size_gt_one.le
  norm_num [z,dLower]

end Chen1715.Base
end

end PartBaseTuple

section PartBasePack

noncomputable section
namespace Chen1715.Base
open Finset Real Dyadic2k.RI Filter
open scoped Classical

variable {X n j : ℕ} {t u : ℝ} {x : Fin n → ℕ}

theorem initial_pack (hX : Fine X u) (hu : 0 < u) (ht : 333/1000 ≤ t) (ht' : t ≤ 1/2)
    (hp : ∀ i, x i ∈ large X u) (h : tupleRosserCut (lowerLevel X) false x) :
    Packed t 0 (fun i => dyad X (x i)) := by
  have hD : (lowerLevel X:ℝ) ≤ (X:ℝ)^dLower :=
    Nat.floor_le (rpow_nonneg (Nat.cast_nonneg _) _)
  obtain ⟨hs,hc⟩ := rosser_rows hX hu (by norm_num [dLower]) hD h hp
    (fun _ i => lower_square_head hX (hp i))
  refine packed_lower (by linarith only [ht]) ht' ?_ (fun i => hX.band (hp i) hu) ?_
  · intro i
    exact (hs i).trans (by norm_num [dLower])
  intro i hi
  let k : Fin n := ⟨5,by omega⟩
  have hk : k ≤ i := Fin.le_def.mpr hi
  have he := hc k (by norm_num [k])
  have h6 : 6 * dyad X (x i) ≤ ∑ a ∈ Iic k, dyad X (x a) := by
    have hsum := sum_le_sum (s := Iic k) (f := fun _ => dyad X (x i)) (g := fun a => dyad X (x a))
      fun a ha => dyad_mono hX.size_gt_one (h.1.antitone ((mem_Iic.mp ha).trans hk))
    rw [sum_const,Fin.card_Iic,nsmul_eq_mul] at hsum
    norm_num [k] at hsum
    exact hsum
  have hv := dyad_mono hX.size_gt_one (h.1.antitone hk)
  unfold dLower at he
  linarith only [h6,hv,he]

theorem marked_pack (hX : Fine X u) (hu : 0 < u) (ht : 333/1000 ≤ t) (ht' : t ≤ 1/2)
    (hj : (markBin X j).Nonempty) (hp : ∀ i, x i ∈ large X u)
    (h : tupleRosserCut (markLevel X j) true x) (hk : survives X j (tuplePrimes x)) :
    Packed t (tag X j) (fun i => dyad X (x i)) := by
  obtain ⟨hm,hm'⟩ := hX.tag hj
  have hD : (markLevel X j:ℝ) ≤ (X:ℝ)^(dMark - tag X j) :=
    Nat.floor_le (rpow_nonneg (Nat.cast_nonneg _) _)
  obtain ⟨hs,hc⟩ := rosser_rows hX hu (by unfold dMark; linarith only [hm]) hD h hp
    (fun he => by contradiction)
  have hord : Antitone (fun i => dyad X (x i)) :=
    fun _ _ hle => dyad_mono hX.size_gt_one (h.1.antitone hle)
  refine packed_mark (by linarith only [ht]) ht' hm hm' ?_ (fun i => hX.band (hp i) hu)
    hord ?_ ((survives_iff_valid h.1).mp hk)
  · intro i
    exact (hs i).trans (by unfold dMark; linarith)
  intro i
  let k : Fin n := ⟨0,(Nat.zero_le i.val).trans_lt i.isLt⟩
  have he := hc k (by norm_num [k])
  have hk' : Iic k = {k} := by
    ext a
    rw [mem_Iic, mem_singleton,Fin.le_def,Fin.ext_iff]
    dsimp [k]
    omega
  rw [hk',sum_singleton] at he
  have hv : dyad X (x i) ≤ dyad X (x k) := hord (show k ≤ i from Fin.le_def.mpr (Nat.zero_le _))
  unfold dMark at he
  linarith only [hv,he]

end Chen1715.Base
end

end PartBasePack

section PartBaseGeometry

noncomputable section
namespace Chen1715.Base
open Filter

theorem geometry {u : ℝ} (hu : 0 < u) : ∀ᶠ X : ℕ in atTop, Weight.Geometry X u := by
  filter_upwards [eventually_fine u] with X hX
  constructor
  · intro n x t ht ht' hp h
    simpa only [Packed,zero_add] using initial_pack hX hu ht ht' hp h
  · intro n j x t ht ht' hj hp h hk
    exact marked_pack hX hu ht ht' hj hp h hk

end Chen1715.Base
end

end PartBaseGeometry
