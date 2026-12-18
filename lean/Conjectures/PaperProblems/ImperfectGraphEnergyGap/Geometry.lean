import Conjectures.PaperProblems.ImperfectGraphEnergyGap.Cells
import Conjectures.PaperProblems.ImperfectGraphEnergyGap.Cover
import Conjectures.PaperProblems.ImperfectGraphEnergyGap.Spectrum
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.LinearCombination

/- IGAnchor -/

noncomputable section
open Finset
open scoped Classical RealInnerProductSpace

namespace IGE

variable {V E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {G : SimpleGraph V} {T : Finset V}

namespace Trunk

variable {p q r s : V → E} {v x y z u : V} {H C D : Finset V} {c : V → ℝ}


def L (G : SimpleGraph V) (T : Finset V) (p : V → E) (v z : V) : Prop :=
  z ∈ T ∧ G.Adj v z ∧ ‖p z - p v‖ ≤ (1/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

def R (G : SimpleGraph V) (T : Finset V) (q : V → E) (v z : V) : Prop :=
  z ∈ T ∧ G.Adj v z ∧ ‖q z + q v‖ ≤ (1/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

def equalAt (G : SimpleGraph V) (T : Finset V) (x y : V) : Prop :=
  ∀ i ∈ T, G.Adj x i ↔ G.Adj y i

lemma share (m : Minimal G T) (hv : v ∈ T) :
    ∃ x ∈ T, ∃ y ∈ T, G.Adj v x ∧ G.Adj v y ∧ ¬ G.Adj x y ∧ ¬ equalAt G T x y := by
  by_contra hn
  let K := T.filter fun i => i = v ∨ G.Adj v i
  have hk : v ∈ K := by simp [K,hv]
  let B := K.powerset.filter (fun B => v ∈ B ∧ clique G B)
  have hB : B.Nonempty := by
    exact ⟨{v},mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hk),
      mem_singleton_self _, by simp [clique]⟩⟩
  obtain ⟨D,hd,hmax⟩ := exists_max_image B Finset.card hB
  obtain ⟨h1,h2,h3⟩ := mem_filter.mp hd
  have hs := mem_powerset.mp h1
  have hT : D ⊆ T := hs.trans (filter_subset _ _)
  obtain ⟨I,hI,hi,hm⟩ := m.avoid D hT ⟨v,h2⟩ h3
  have hnI : v ∉ I := fun h => (mem_sdiff.mp (hI h)).2 h2
  have no : ∀ i ∈ I, ¬ G.Adj v i := by
    intro i hh ha
    have ht := (mem_sdiff.mp (hI hh)).1
    have hf : i ∉ D := (mem_sdiff.mp (hI hh)).2
    have hD : ∀ j ∈ D, G.Adj i j := by
      intro j hj
      by_contra hij
      have hj' := (mem_filter.mp (hs hj)).2
      rcases hj' with hj'|hj'
      · subst j
        exact hij ha.symm
      have htwin : equalAt G T i j := by
        by_contra h
        exact hn ⟨i,ht,j,hT hj,ha,hj',hij,h⟩
      have hjI : j ∉ I := fun h => (mem_sdiff.mp (hI h)).2 hj
      have hle : (insert j I).card ≤ alpha G T := by
        refine le_alpha (insert_subset (hT hj) (hI.trans sdiff_subset)) ?_
        intro a aI b bI hab
        rcases mem_insert.mp aI with rfl|haI <;> rcases mem_insert.mp bI with rfl|bI
        · exact hab.ne rfl
        · exact hi i hh b bI ((htwin b (mem_sdiff.mp (hI bI)).1).mpr hab)
        · exact hi i hh a haI ((htwin a (mem_sdiff.mp (hI haI)).1).mpr hab.symm)
        · exact hi a haI b bI hab
      rw [card_insert_of_notMem hjI,hm] at hle
      omega
    have hle : (insert i D).card ≤ D.card := by
      apply hmax
      refine mem_filter.mpr ⟨mem_powerset.mpr
        (insert_subset (mem_filter.mpr ⟨ht,Or.inr ha⟩) hs),mem_insert_of_mem h2,?_⟩
      intro a aI b bI
      rcases mem_insert.mp aI with rfl|haI <;> rcases mem_insert.mp bI with rfl|bI
      · exact Or.inl rfl
      · exact Or.inr (hD b bI)
      · exact Or.inr (hD a haI).symm
      · exact h3 a haI b bI
    rw [card_insert_of_notMem hf] at hle
    omega
  have hle : (insert v I).card ≤ alpha G T := by
    refine le_alpha (insert_subset hv (hI.trans sdiff_subset)) ?_
    intro a aI b bI hab
    rcases mem_insert.mp aI with rfl|haI <;> rcases mem_insert.mp bI with rfl|bI
    · exact hab.ne rfl
    · exact no b bI hab
    · exact no a haI hab.symm
    · exact hi a haI b bI hab
  rw [card_insert_of_notMem hnI, hm] at hle
  omega

variable (h : Trunk G T p q v H r s c)
include h

lemma normP (hx : x ∈ T) : ‖p x‖ ≤ 2 := by
  apply ibound (by norm_num)
  linarith [h.cap x hx]

lemma normQ (hx : x ∈ T) : ‖q x‖ ≤ 2 :=
  (h.gr.norm hx).trans_le (h.normP hx)

lemma branch (hx : x ∈ T) (he : G.Adj v x) : L G T p v x ∨ R G T q v x :=
  ((h.tight x hx he).2).imp (fun ha => ⟨hx,he,ha⟩) (fun ha => ⟨hx,he,ha⟩)

lemma leftTwin (hx : L G T p v x) (hy : L G T p v y) (hm : ¬ G.Adj x y) :
    equalAt G T x y := by
  have he : ‖p x - p y‖ ≤ 1/8 := by
    have h2 := hy.2.2
    rw [norm_sub_rev] at h2
    linarith [hx.2.2,norm_sub_le_norm_sub_add_norm_sub (p x) (p v) (p y)]
  exact fun _ hi => h.gr.twin hx.1 hy.1 hm he hi (h.normP hi)

lemma qTwin (hx : x ∈ T) (hy : y ∈ T) (hd : ‖q x - q y‖ ≤ 1/8) :
    equalAt G T x y := by
  have hm := h.gr.nedge hx hy (hd.trans (by norm_num))
  have he := (h.gr.dmiss hx hy hm).symm.trans_le hd
  exact fun _ hi => h.gr.twin hx hy hm he hi (h.normP hi)

lemma rightTwin (hx : R G T q v x) (hy : R G T q v y) : equalAt G T x y := by
  apply h.qTwin hx.1 hy.1
  rw [← add_sub_add_right_eq_sub (q x) (q y) (q v)]
  linarith [hx.2.2, hy.2.2, norm_sub_le (q x + q v) (q y + q v)]

lemma both :
    ∃ z u, L G T p v z ∧ R G T q v u ∧ ¬ equalAt G T z u := by
  obtain ⟨x,hx,y,hy,h1,h2,hm,hn⟩ := share h.mi h.root
  rcases h.branch hx h1 with a|a <;> rcases h.branch hy h2 with b|b
  · exact (hn (h.leftTwin a b hm)).elim
  · exact ⟨x,y,a,b,hn⟩
  · exact ⟨y,x,b,a,fun ht => hn (fun i hi => (ht i hi).symm)⟩
  · exact (hn (h.rightTwin a b)).elim

lemma base : 501/1000 ≤ ‖p v‖^2 := by
  obtain ⟨a,b,ha,hb,hn⟩ := h.both
  by_contra! hc
  have hd : ‖q a + q v‖ ≤ 11/100 := by
    apply ibound (by norm_num)
    have ht := h.gr.edge ha.1 h.root ha.2.1.symm
    have hu := imean (p a) (p v)
    rw [norm_add_sq_real,h.gr.diag ha.1,h.gr.diag h.root]
    linarith [(h.tight a ha.1 ha.2.1).1,le_abs_self ⟪p a,p v⟫]
  apply hn
  apply h.qTwin ha.1 hb.1
  rw [← add_sub_add_right_eq_sub (q a) (q b) (q v)]
  linarith [hb.2.2, norm_sub_le (q a + q v) (q b + q v)]

end Trunk

end IGE
end


/- IGSharp -/

noncomputable section
open Finset
open scoped Classical RealInnerProductSpace

namespace IGE

variable {V E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {G : SimpleGraph V} {T : Finset V}


variable {p q : V → E} {C D : Finset V} {x y : V}

lemma Cell.pairwise_sorted (h : Cell G T p C) (h' : Cell G T p D)
    (g : Gram G T p q) (hh : C.card ≤ D.card) (hx : x ∈ C) (hy : y ∈ D) :
    near p x y ∨ (1/4 < ‖p x - p y‖ ∧ (G.Adj x y → ‖q x + q y‖ ≤ 1/10)) := by
  have hm := abs_le.mp (h.size g hx)
  have hn := abs_le.mp (h'.size g hy)
  have hu := width_antitone h.ne hh
  have hd := norm_sub_sq_real (p x) (p y)
  have hn1 : 1 ≤ D.card := h'.ne.card_pos
  have hn0 : 1 ≤ C.card := h.ne.card_pos
  rcases h.blocks h' g hh hx hy with ⟨hz,hp⟩|⟨hc,ha⟩
  · rw [abs_le] at hp
    by_cases he : D.card = 1
    · have hc : C.card = 1 := by omega
      simp [width,he,hc] at hm hn
      left
      apply ibound (by norm_num)
      linarith
    right
    have hw := width_le (by decide : 0 < 2) (show 2 ≤ D.card by omega)
    norm_num at hw
    refine ⟨?_,fun hxy => ((hit_nonempty hy hxy).ne_empty hz).elim⟩
    by_contra! hq
    have hs := pow_le_pow_left₀ (norm_nonneg _) hq 2
    linarith [sq_nonneg ‖p x‖]
  rcases ha with ⟨_,ha⟩|⟨_,ha⟩
  · rw [abs_le] at ha
    by_cases he : D.card ≤ 2
    · have hw := width_ge h'.ne he
      norm_num at hw
      left
      apply ibound (by norm_num)
      linarith
    have hw := width_le (by decide : 0 < 3) (show 3 ≤ D.card by omega)
    norm_num at hw
    right
    constructor
    · by_contra! hq
      have hs := pow_le_pow_left₀ (norm_nonneg _) hq 2
      linarith
    · intro he
      apply ibound (by norm_num)
      rw [norm_add_sq_real, g.diag (h.sub hx), g.diag (h'.sub hy)]
      linarith [g.edge (h.sub hx) (h'.sub hy) he]
  · rw [abs_le] at ha
    left
    apply ibound (by norm_num)
    linarith

lemma Cell.pairwise (h : Cell G T p C) (h' : Cell G T p D)
    (g : Gram G T p q) (hx : x ∈ C) (hy : y ∈ D) :
    near p x y ∨ (1/4 < ‖p x - p y‖ ∧ (G.Adj x y → ‖q x + q y‖ ≤ 1/10)) := by
  rcases le_total C.card D.card with hle|hle
  · exact h.pairwise_sorted h' g hle hx hy
  · rcases h'.pairwise_sorted h g hle hy hx with h1|⟨h1,h2⟩
    · exact Or.inl h1.symm
    · rw [norm_sub_rev] at h1
      rw [add_comm]
      exact Or.inr ⟨h1,fun e => h2 e.symm⟩

lemma sharp_cover (g : Gram G T p q) (hc : cover G T) (hd : amt G T p ≤ (1/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)) :
    Sharp G T p q := by
  have hp := makeCell g hc hd
  refine ⟨g,?_,?_,?_⟩
  · intro i hi
    obtain ⟨C,h,ha⟩ := hp i hi
    exact h.pbound g ha
  · intro i hi j hj he
    obtain ⟨C,h,ha⟩ := hp i hi
    obtain ⟨D,h',hb⟩ := hp j hj
    exact (h.pairwise h' g ha hb).resolve_right fun e => e.1.not_ge he
  · intro i hi j hj he hn
    obtain ⟨C,h,ha⟩ := hp i hi
    obtain ⟨D,h',hb⟩ := hp j hj
    exact ((h.pairwise h' g ha hb).resolve_left hn).2 he

lemma Cell.high_pair (h : Cell G T p C) (h' : Cell G T p D) (g : Gram G T p q)
    (hx : x ∈ C) (hy : y ∈ D) (hd : 100000000 ≤ D.card) :
    |⟪p x,p y⟫| ≤ (1/10000000) ∨ |⟪p x,p y⟫ - 1| ≤ (1/10000000) := by
  have aux : ∀ {C D : Finset V} {x y : V}, Cell G T p C → Cell G T p D →
      x ∈ C → y ∈ D → 100000000 ≤ D.card → C.card ≤ D.card →
      |⟪p x,p y⟫| ≤ (1/10000000) ∨ |⟪p x,p y⟫ - 1| ≤ (1/10000000) := by
    intro C D x y h h' hx hy hd hs
    have hu := width_le (by decide : 0 < 100000000) hd
    have hl := width_pos h'.ne
    norm_num at hu
    rcases h.blocks h' g hs hx hy with ⟨_,ha⟩|⟨_,⟨_,ha⟩|⟨_,ha⟩⟩
    · left; linarith
    · left
      rw [abs_le] at ha ⊢
      constructor <;> linarith
    · right
      rw [abs_le] at ha ⊢
      constructor <;> linarith
  rcases le_total C.card D.card with hs|hs
  · exact aux h h' hx hy hd hs
  · rw [real_inner_comm]
    exact aux h' h hy hx (hd.trans hs) hs

end IGE
end


/- IGProject -/

noncomputable section
open Finset
open scoped Classical RealInnerProductSpace

namespace IGE

variable {V E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {G : SimpleGraph V} {T : Finset V}

namespace Trunk

variable {p q r s : V → E} {v x y z u : V} {H C D : Finset V} {c : V → ℝ}

variable (h : Trunk G T p q v H r s c)
include h


lemma sub : H ⊆ T := fun i hi => ((h.child i).mp hi).1

lemma cell (hx : x ∈ H) : ∃ C, Cell G H r C ∧ x ∈ C :=
  makeCell h.res h.cv h.small x hx

lemma mass (hx : x ∈ H) : ‖p x‖^2 = ‖r x‖^2 + c x ^ 2 * ‖p v‖^2 := by
  rw [h.pdec x hx, norm_add_sq_real, real_inner_smul_right, real_inner_comm (p v),
    h.porth x hx, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

lemma normR (hx : x ∈ H) : ‖r x‖ ≤ 2 := by
  apply ibound (by norm_num)
  linarith [h.mass hx, h.cap x (h.sub hx), mul_nonneg (sq_nonneg (c x)) h.pos.le]

lemma normS (hx : x ∈ H) : ‖s x‖ ≤ 2 :=
  (h.res.norm hx).trans_le (h.normR hx)

lemma innerRoot (hx : x ∈ H) : ⟪p v,p x⟫ = c x * ‖p v‖^2 := by
  rw [h.pdec x hx,inner_add_right,h.porth x hx,real_inner_smul_right,
    real_inner_self_eq_norm_sq,zero_add]

lemma project (hz : z ∈ T) (he : G.Adj v z) (hx : x ∈ H) :
    arc G z x = c x + ⟪p z,r x⟫ - ⟪q z,s x⟫ := by
  have ht := h.gr.eqn hz (h.sub hx)
  rw [h.pdec x hx,h.qdec x hx, inner_add_right, inner_add_right,
    real_inner_smul_right,real_inner_smul_right] at ht
  linear_combination -ht + c x * h.gr.edge hz h.root he.symm

lemma atLeft (hz : L G T p v z) (hx : x ∈ H) :
    |arc G z x - c x + ⟪q z,s x⟫| ≤ (1/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  have ht := iapprox hz.2.2 (h.normR hx)
  rw [h.porth x hx,sub_zero] at ht
  rw [h.project hz.1 hz.2.1 hx, show c x + ⟪p z,r x⟫ - ⟪q z,s x⟫ - c x + ⟪q z,s x⟫ = ⟪p z,r x⟫ by ring]
  exact ht.trans (by norm_num)

lemma atRight (hu : R G T q v u) (hx : x ∈ H) :
    |arc G u x - c x - ⟪p u,r x⟫| ≤ (1/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  have ht := iapprox (show ‖q u - -q v‖ ≤ (1/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) by rw [sub_neg_eq_add]; exact hu.2.2) (h.normS hx)
  rw [inner_neg_left,h.qorth x hx,neg_zero,sub_zero] at ht
  rw [h.project hu.1 hu.2.1 hx,
    show c x + ⟪p u,r x⟫ - ⟪q u,s x⟫ - c x - ⟪p u,r x⟫ = -⟪q u,s x⟫ by ring,abs_neg]
  exact ht.trans (by norm_num)

lemma singleton (hc : Cell G H r C) (hx : x ∈ C) (hk : C.card = 1) :
    equalAt G T v x := by
  have hm := abs_le.mp (hc.size h.res hx)
  simp [width,hk] at hm
  have hr : ‖r x‖ ≤ (1/10000000000000000000000000000000000000000000000000000000) := ibound (by norm_num) (by linarith)
  have hs : ‖s x‖ ≤ (1/10000000000000000000000000000000000000000000000000000000) := (h.res.norm (hc.sub hx)).trans_le hr
  have ht := h.sub (hc.sub hx)
  have h1 := h.low x ht
  have h2 := h.mass (hc.sub hx)
  have hd : 1/2 < |c x| := by
    by_contra! hle
    have hsq : c x^2 ≤ 1/4 := by nlinarith [abs_nonneg (c x),sq_abs (c x)]
    linarith [mul_le_mul_of_nonneg_right hsq h.pos.le,h.base]
  have hh (i : V) (hi : i ∈ T) (he : G.Adj v i) : G.Adj i x := by
    have hp := h.project hi he (hc.sub hx)
    have hpa := abs_le.mp ((abs_real_inner_le_norm (p i) (r x)).trans
      (mul_le_mul (h.normP hi) hr (norm_nonneg _) (by norm_num)))
    have hqa := abs_le.mp ((abs_real_inner_le_norm (q i) (s x)).trans
      (mul_le_mul (h.normQ hi) hs (norm_nonneg _) (by norm_num)))
    by_contra ha
    rw [arc_zero ha] at hp
    rw [lt_abs] at hd
    rcases hd with hd|hd <;> linarith
  intro i hi
  refine ⟨fun he => (hh i hi he).symm,fun he => ?_⟩
  by_contra hn
  have heq : i ≠ v := by
    rintro rfl
    exact ((h.child x).mp (hc.sub hx)).2.1 he.symm
  have h3 := (h.child i).mpr ⟨hi,hn,heq⟩
  have h4 := h.res.edge (hc.sub hx) h3 he
  linarith [real_inner_le_norm (r x) (r i),ilow (s x) (s i),
    mul_le_mul hr (h.normR h3) (norm_nonneg _) (by norm_num),
    mul_le_mul hs (h.normS h3) (norm_nonneg _) (by norm_num)]

end Trunk

end IGE
end


/- IGTouch -/

noncomputable section
open Finset
open scoped Classical RealInnerProductSpace

namespace IGE

variable {V E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {G : SimpleGraph V} {T : Finset V}

namespace Trunk

variable {p q r s : V → E} {v x y z u : V} {H C D : Finset V} {c : V → ℝ}


def Touch (G : SimpleGraph V) (T : Finset V) (v : V) (C : Finset V) : Prop :=
  ∃ x ∈ C, ∃ y ∈ T, G.Adj v y ∧ G.Adj y x

variable (h : Trunk G T p q v H r s c)
include h


lemma ratioGap (hu : R G T q v u) (hz : L G T p v z) (hc : Cell G H r C) (hy : y ∈ C) :
    |width C * ((∑ i ∈ C, arc G u i) - (∑ i ∈ C, arc G z i)) - ⟪p u,r y⟫| ≤ (1/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  have ha : |(C.card:ℝ)⁻¹ * (∑ i ∈ C, (arc G u i - arc G z i - ⟪q z,s i⟫)) -
      ⟪p u,r y⟫| ≤ (1/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
    refine avV_err hc.ne _ fun i hi => ?_
    have h1 := abs_le.mp (h.atLeft hz (hc.sub hi))
    have h2 := abs_le.mp (h.atRight hu (hc.sub hi))
    have h3 := abs_le.mp (iapprox (hc.sameP h.res hi hy) (h.normP hu.1))
    rw [real_inner_comm (p u) (r i),real_inner_comm (p u) (r y)] at h3
    rw [abs_le]
    constructor <;> linarith
  rw [sum_sub_distrib,sum_sub_distrib,mul_sub,← avV_sum,abs_le] at ha
  have ht := abs_le.mp ((abs_real_inner_le_norm (q z) (avV s C)).trans
    (mul_le_mul (h.normQ hz.1) (hc.small h.res hy).2 (norm_nonneg _) (by norm_num)))
  unfold width
  rw [abs_le]
  constructor <;> linarith

lemma rlower (hc : Cell G H r C) (h2 : 2 ≤ C.card) (hx : x ∈ C) : 49/100 ≤ ‖r x‖^2 := by
  have ht := width_le (by decide : 0 < 2) h2
  norm_num at ht
  linarith [(abs_le.mp (hc.size h.res hx)).1]

lemma cCap (hc : Cell G H r C) (h2 : 2 ≤ C.card) (hx : x ∈ C) : c x ≤ 99999/100000 := by
  have ht := width_le (by decide : 0 < 2) h2
  norm_num at ht
  by_contra! hn
  have he : 9999/10000 ≤ c x^2 := by nlinarith
  linarith [h.mass (hc.sub hx), (abs_le.mp (hc.size h.res hx)).1,
    mul_le_mul he h.base (by norm_num) (sq_nonneg _),h.cap x (h.sub (hc.sub hx))]

lemma rightLarge (hu : R G T q v u) (hc : Cell G H r C) (h2 : 2 ≤ C.card)
    (ht : Touch G T v C) (hx : x ∈ C) :
    min (width C) (1/1000000) - (1/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) ≤ |⟪p u,r x⟫| := by
  by_contra! hh
  have h1 := lt_min_iff.mp (show |⟪p u,r x⟫| + (1/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) < min (width C) (1/1000000) by linarith)
  have h2' := abs_lt.mp (show |⟪p u,r x⟫| < (1/1000000) by linarith)
  have hs (i : V) (hi : i ∈ C) : ¬ G.Adj u i := by
    intro he
    have hf := abs_le.mp (h.atRight hu (hc.sub hi))
    rw [arc_one he] at hf
    have ht' := abs_le.mp (iapprox (hc.sameP h.res hi hx) (h.normP hu.1))
    rw [real_inner_comm (p u) (r i),real_inner_comm (p u) (r x)] at ht'
    linarith [h.cCap hc h2 hi]
  obtain ⟨i,hi,j,hj,he,hf⟩ := ht
  rcases h.branch hj he with hL|hR
  · have hr := abs_le.mp (h.ratioGap hu hL hc hx)
    rw [sum_eq_zero (f := fun k => arc G u k) (fun k hk => arc_zero (hs k hk)),arc_sum] at hr
    have hn := (hit_nonempty hi hf).card_pos
    have hm := le_mul_of_one_le_right (width_pos hc.ne).le
      (show (1:ℝ) ≤ (hit G C j).card by exact_mod_cast hn)
    linarith [neg_le_abs ⟪p u,r x⟫]
  · exact hs i hi ((h.rightTwin hR hu i (h.sub (hc.sub hi))).mp hf)

lemma rightBelow (hc : Cell G H r C) (hx : x ∈ C) (hu : u ∈ T) :
    |⟪p u,r x⟫| ≤ 1 - width C / 2 + (1/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  linarith [imean (p u) (r x), (abs_le.mp (hc.size h.res hx)).2, h.cap u hu]

lemma leftLarge (hu : R G T q v u) (hz : L G T p v z) (hc : Cell G H r C)
    (h2 : 2 ≤ C.card) (ht : Touch G T v C) (hx : x ∈ C) (hk : C.card ≤ 10^8) :
    (1/1000000000) ≤ |⟪q z,s x⟫| := by
  have hw := width_ge hc.ne hk
  norm_num at hw
  have h1 := h.rightLarge hu hc h2 ht hx
  have h2' := h.rightBelow hc hx hu.1
  have h3 := abs_le.mp (h.atLeft hz (hc.sub hx))
  have h4 := abs_le.mp (h.atRight hu (hc.sub hx))
  have hm : (1/100000000) ≤ min (width C) ((1/1000000) : ℝ) := le_min hw (by norm_num)
  by_contra! hh
  rw [abs_lt] at hh
  rw [abs_le] at h2'
  have hh' : (2/1000000000) ≤ |⟪p u,r x⟫| := by linarith
  rw [le_abs] at hh'
  unfold arc at h3 h4
  split at h3 <;> split at h4 <;> rcases hh' with hh'|hh' <;> linarith

end Trunk

end IGE
end


/- IGReach -/

noncomputable section
open Finset
open scoped Classical RealInnerProductSpace

namespace IGE

variable {V E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {G : SimpleGraph V} {T : Finset V}

namespace Trunk

variable {p q r s : V → E} {v x y z u : V} {H C D : Finset V} {c : V → ℝ}


lemma extend {I : Finset V} (hi : I ⊆ T) (hind : ind G I) (hcard : I.card = alpha G T)
    (hx : x ∈ T) (ha : x ∉ I) : ∃ y ∈ I, G.Adj x y := by
  by_contra hn
  have hle : (insert x I).card ≤ alpha G T := by
    refine le_alpha (insert_subset hx hi) ?_
    intro a ai b bi hab
    rcases mem_insert.mp ai with rfl|aa <;> rcases mem_insert.mp bi with rfl|bb
    · exact hab.ne rfl
    · exact hn ⟨b,bb,hab⟩
    · exact hn ⟨a,aa,hab.symm⟩
    · exact hind a aa b bb hab
  rw [card_insert_of_notMem ha,hcard] at hle
  omega

variable (h : Trunk G T p q v H r s c)
include h


lemma no_bond (hz : L G T p v z) (hu : R G T q v u) : ¬ G.Adj z u := by
  intro he
  have hp := abs_le.mp (iapprox hz.2.2 (h.normP hu.1))
  have hq := iapprox (show ‖q u - -q v‖ ≤ (1/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) by rw [sub_neg_eq_add]; exact hu.2.2)
    (h.normQ hz.1)
  rw [inner_neg_left,real_inner_comm (q z) (q u),abs_le] at hq
  have hr := iapprox hz.2.2 (h.normP h.root)
  rw [real_inner_comm (p v) (p z),real_inner_self_eq_norm_sq,abs_le] at hr
  have hs := iapprox (show ‖q u - -q v‖ ≤ (1/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) by rw [sub_neg_eq_add]; exact hu.2.2)
    (h.normQ h.root)
  rw [inner_neg_left,real_inner_comm (q v) (q u),real_inner_self_eq_norm_sq,
    h.gr.diag h.root,abs_le] at hs
  linarith [h.gr.edge h.root hz.1 hz.2.1,h.gr.edge h.root hu.1 hu.2.1,
    h.gr.edge hz.1 hu.1 he]

lemma avoid_edge (hu : R G T q v u) :
    ∃ C, Cell G H r C ∧ 2 ≤ C.card ∧ Touch G T v C := by
  have hcl : clique G {v,u} := by
    intro i hi j hj
    simp only [mem_insert,mem_singleton] at hi hj
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;>
      first | exact Or.inl rfl | exact Or.inr hu.2.1 | exact Or.inr hu.2.1.symm
  obtain ⟨I,hI,hi,hm⟩ := h.mi.avoid {v,u}
    (insert_subset h.root (singleton_subset_iff.mpr hu.1)) (by simp) hcl
  have hs : I ⊆ T := hI.trans sdiff_subset
  obtain ⟨x,hx,he⟩ := extend hs hi hm hu.1 (fun ht => (mem_sdiff.mp (hI ht)).2 (by simp))
  have hn : ¬ G.Adj v x := by
    intro hh
    rcases h.branch (hs hx) hh with hz|hz
    · exact h.no_bond hz hu he.symm
    · exact ((h.rightTwin hu hz x (hs hx)).mp he).ne rfl
  have hH := (h.child x).mpr ⟨hs hx,hn,fun e => (mem_sdiff.mp (hI hx)).2 (by simp [e])⟩
  obtain ⟨C,hc,hh⟩ := h.cell hH
  refine ⟨C,hc,?_,x,hh,u,hu.1,hu.2.1,he⟩
  have ht := hc.ne.card_pos
  by_contra! hf
  have heq := h.singleton hc hh (by omega)
  obtain ⟨y,hy,hy'⟩ := extend hs hi hm h.root (fun ht => (mem_sdiff.mp (hI ht)).2 (by simp))
  exact hi x hx y hy ((heq y (hs hy)).mp hy')

lemma touch_class (A : Finset V) (hs : A ⊆ H) (hn : A.Nonempty)
    (hcl : ∀ i ∈ A, ∀ j ∈ H, G.Adj i j → j ∈ A) :
    ∃ x ∈ A, ∃ y ∈ T, G.Adj v y ∧ G.Adj y x := by
  have hh : A ⊂ T := by
    refine ⟨hs.trans h.sub,fun ha => ?_⟩
    exact ((h.child v).mp (hs (ha h.root))).2.2 rfl
  obtain ⟨x,hx,y,hy,he⟩ := h.mi.cross A hh hn
  obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
  refine ⟨x,hx,y,hy,?_,he.symm⟩
  by_contra hny
  apply hn
  apply hcl x hx y _ he
  exact (h.child y).mpr ⟨hy,hny,fun heq => ((h.child x).mp (hs hx)).2.1 (heq ▸ he.symm)⟩

lemma preserve {P : ℕ → Prop} (he : ∀ a b : ℕ, P a → ¬ P b → a ≤ 10^40 ∨ b ≤ 10^40)
    (hc : Cell G H r C) (hp : P C.card) :
    ∃ D, Cell G H r D ∧ P D.card ∧ Touch G T v D := by
  let A := H.filter fun i => ∃ A, Cell G H r A ∧ i ∈ A ∧ P A.card
  have hn : A.Nonempty := by
    obtain ⟨x,hx⟩ := hc.ne
    exact ⟨x,mem_filter.mpr ⟨hc.sub hx,C,hc,hx,hp⟩⟩
  have hcl : ∀ i ∈ A, ∀ j ∈ H, G.Adj i j → j ∈ A := by
    intro i hi j hj hij
    obtain ⟨_,D,hd,hx,hp'⟩ := mem_filter.mp hi
    obtain ⟨E',he',hy⟩ := h.cell hj
    refine mem_filter.mpr ⟨hj,E',he',hy,?_⟩
    by_contra hne
    have hsame : D.card ≠ E'.card := by
      intro heq
      exact hne (heq ▸ hp')
    have hsmall : D.card ≤ 10^40 ∨ E'.card ≤ 10^40 := he _ _ hp' hne
    rcases hsmall with h1|h1
    · exact hsame (hd.contact_size he' h.res h1 hx hy hij)
    · exact hsame (he'.contact_size hd h.res h1 hy hx hij.symm).symm
  obtain ⟨x,hx,y,hy,ha,hb⟩ := h.touch_class A (filter_subset _ _) hn hcl
  obtain ⟨_,D,hd,hx',hp'⟩ := mem_filter.mp hx
  exact ⟨D,hd,hp',x,hx',y,hy,ha,hb⟩

end Trunk

end IGE
end


/- IGSmall -/

noncomputable section
open Finset
open scoped Classical RealInnerProductSpace

namespace IGE

variable {V E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {G : SimpleGraph V} {T : Finset V}

namespace Trunk

variable {p q r s : V → E} {v x y z u : V} {H C D : Finset V} {c : V → ℝ}

variable (h : Trunk G T p q v H r s c)
include h


lemma small_large (hc : Cell G H r C) (hx : x ∈ C) (hk : C.card ≤ 10^8)
    (hd : Cell G H r D) (hy : y ∈ D) (hl : 10^40 < D.card) :
    |⟪r y,r x⟫| ≤ (1/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) ∧ |⟪s y,s x⟫| ≤ (1/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  have hem : ∀ i ∈ C, ¬ G.Adj y i := by
    intro i hi he
    have := hc.contact_size hd h.res (by omega) hi hy he.symm
    omega
  rw [← h.res.miss (hd.sub hy) (hc.sub hx) (hem x hx)]
  have h1 := hc.ratio h.res hx (hd.sub hy) (h.normR (hd.sub hy))
  rw [sum_eq_zero (f := fun i => arc G y i) (fun i hi => arc_zero (hem i hi)),
     mul_zero, sub_zero] at h1
  exact ⟨h1,h1⟩

lemma coefficients (hd : Cell G H r D) (hy : y ∈ D) {a : ℝ} (ha : 0 < a)
    (ht : width D + (1/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) ≤ (a^2)/2) : |c y| ≤ a := by
  by_contra! hle
  have hs := pow_lt_pow_left₀ hle ha.le (by decide : (2:ℕ) ≠ 0)
  rw [sq_abs] at hs
  linarith [h.mass (hd.sub hy), (abs_le.mp (hd.size h.res hy)).1, h.cap y (h.sub (hd.sub hy)),
    mul_le_mul_of_nonneg_left h.base (sq_nonneg (c y)), sq_nonneg (c y)]

lemma forbid (hc : Cell G H r C) (h2 : 2 ≤ C.card) (ht : Touch G T v C)
    (hk : C.card ≤ 10^8) (hd : Cell G H r D) (ht' : Touch G T v D) : D.card ≤ 10^40 := by
  by_contra! hl
  obtain ⟨x,hx⟩ := hc.ne
  obtain ⟨y,hy,z,hz,he,hf⟩ := ht'
  obtain ⟨hr,hs⟩ := h.small_large hc hx hk hd hy hl
  have hw := width_le (by decide : 0 < 10^40) hl.le
  norm_num at hw
  have hcy := abs_le.mp (h.coefficients hd hy (a := (2/100000000000000000000)) (by norm_num) (by linarith))
  have hb := (abs_le.mp (hd.size h.res hy)).2
  have hu := h.cap z hz
  have hp := width_pos hd.ne
  rcases h.branch hz he with ha|ha
  · obtain ⟨_,u,_,hu',_⟩ := h.both
    have hi := abs_le.mp (h.atLeft ha (hd.sub hy))
    rw [arc_one hf] at hi
    have hq : ‖q z + s y‖ ≤ (3/10000000000) := by
      apply ibound (by norm_num)
      rw [norm_add_sq_real,h.gr.diag hz,h.res.diag (hd.sub hy)]
      linarith
    have hm := iapprox (show ‖q z - -s y‖ ≤ 3/10000000000 by rwa [sub_neg_eq_add]) (h.normS (hc.sub hx))
    rw [inner_neg_left,abs_le] at hm
    have hl' := h.leftLarge hu' ha hc h2 ht hx hk
    rw [le_abs] at hl'
    rcases hl' with hh|hh <;> linarith [abs_le.mp hs]
  · have hi := abs_le.mp (h.atRight ha (hd.sub hy))
    rw [arc_one hf] at hi
    have hq : ‖p z - r y‖ ≤ (3/10000000000) := by
      apply ibound (by norm_num)
      rw [norm_sub_sq_real]
      linarith
    have hm := abs_le.mp (iapprox hq (h.normR (hc.sub hx)))
    have hl' := h.rightLarge ha hc h2 ht hx
    have ht := width_ge hc.ne hk
    norm_num at ht
    have hl'' : (1/1000000000) ≤ |⟪p z,r x⟫| := by
      linarith [show ((1/100000000):ℝ) ≤ min (width C) ((1/1000000):ℝ) from le_min ht (by norm_num)]
    rw [le_abs] at hl''
    rcases hl'' with hh|hh <;> linarith [abs_le.mp hr]

lemma small_side (hc : Cell G H r C) (h2 : 2 ≤ C.card) (ht : Touch G T v C)
    (hk : C.card ≤ 10^8) : BoundedTwins 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 G H := by
  have hd : ∀ D, Cell G H r D → D.card ≤ 10^40 := by
    intro D hh
    by_contra! hL
    obtain ⟨D',hD',hL',ht'⟩ := h.preserve (P := fun n => 10^40 < n)
      (fun _ _ _ hb => Or.inr (le_of_not_gt hb)) hh hL
    exact hL'.not_ge (h.forbid hc h2 ht hk hD' ht')
  obtain ⟨_,u,_,hu,_⟩ := h.both
  refine small_cells_bound h.res (fun i hi => ?_) (p u) (h.normP hu.1) ?_
  · obtain ⟨D,hD,hi'⟩ := h.cell hi
    exact ⟨D,hD,hi',hd _ hD⟩
  intro A hA ha hne
  let B := A.filter fun x => ∃ y ∈ H, G.Adj x y
  have hB : B.Nonempty := by
    obtain ⟨i,hi,j,hj,he⟩ := hne
    exact ⟨i,mem_filter.mpr ⟨hi,j,hA hj,he⟩⟩
  obtain ⟨x,hx,y,hy,he,hf⟩ := h.touch_class B ((filter_subset _ _).trans hA) hB
    (fun i hi j hj hij => mem_filter.mpr ⟨ha i (mem_filter.mp hi).1 j hj hij,
      i,hA (mem_filter.mp hi).1,hij.symm⟩)
  obtain ⟨hx',z,hz,ha⟩ := mem_filter.mp hx
  obtain ⟨D,hD,hxD⟩ := h.cell (hA hx')
  have hD2 : 2 ≤ D.card := by
    have hp := hD.ne.card_pos
    by_contra! hn
    have htwin := h.singleton hD hxD (by omega)
    exact ((h.child z).mp hz).2.1 ((htwin z (h.sub hz)).mpr ha)
  have h1 := h.rightLarge hu hD hD2 ⟨x,hxD,y,hy,he,hf⟩ hxD
  have hw := width_ge hD.ne (hd _ hD)
  norm_num at hw
  refine ⟨x,hx',?_⟩
  linarith [show ((1/10000000000000000000000000000000000000000) : ℝ) ≤ min (width D) ((1/1000000):ℝ) from le_min hw (by norm_num)]

end Trunk

end IGE
end


/- IGBig -/

noncomputable section
open Finset
open scoped Classical RealInnerProductSpace

namespace IGE

variable {V E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {G : SimpleGraph V} {T : Finset V}

namespace Trunk

variable {p q r s : V → E} {v x y z u : V} {H C D : Finset V} {c : V → ℝ}


def Big (G : SimpleGraph V) (H : Finset V) (r : V → E) (x : V) : Prop :=
  ∃ C, Cell G H r C ∧ x ∈ C ∧ 10^8 < C.card

def splitPx (p : V → E) (x y : V) : Prop :=
  |⟪p x,p y⟫| ≤ (2/1000) ∨ |⟪p x,p y⟫ - 1| ≤ (2/1000)

lemma splitPx.symm (hh : splitPx p x y) : splitPx p y x := by
  unfold splitPx at *
  rwa [real_inner_comm]

def AllBig (G : SimpleGraph V) (T H : Finset V) (r : V → E) (v : V) : Prop :=
  ∀ C, Cell G H r C → 2 ≤ C.card → Touch G T v C → 10^8 < C.card

omit [InnerProductSpace ℝ E] in
lemma Big.mem (hx : Big G H r x) : x ∈ H := by
  obtain ⟨_,hc,hx',_⟩ := hx
  exact hc.sub hx'

variable (h : Trunk G T p q v H r s c)
include h


lemma highCoeff (hx : Big G H r x) : |c x| ≤ 2/10000 := by
  obtain ⟨C,hc,hy,hk⟩ := hx
  apply h.coefficients hc hy (by norm_num)
  have hw := width_le (by decide : 0 < 10^8) hk.le
  norm_num at hw
  linarith

lemma highNear (hx : Big G H r x) : ‖p x - r x‖ ≤ 3/10000 := by
  have hm : ‖p v‖ ≤ 11/10 := by
    apply ibound (by norm_num)
    linarith [h.cap v h.root]
  rw [h.pdec x hx.mem, add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
  exact (mul_le_mul (h.highCoeff hx) hm (norm_nonneg _) (by norm_num)).trans (by norm_num)

lemma big_low (ha : AllBig G T H r v) : 9995/10000 ≤ ‖p v‖^2 := by
  obtain ⟨_,u,_,hu,_⟩ := h.both
  obtain ⟨C,hc,h2,ht⟩ := h.avoid_edge hu
  have hk := ha C hc h2 ht
  obtain ⟨x,hx,y,hy,he,hf⟩ := ht
  have hp : Big G H r x := ⟨C,hc,hx,hk⟩
  have hm := abs_le.mp (h.highCoeff hp)
  have hh := (abs_le.mp (hc.size h.res hx)).2
  have hw := width_pos hc.ne
  have hl := (h.tight y hy he).1
  rcases h.branch hy he with hz|hz
  · have ht := abs_le.mp (h.atLeft hz hp.mem)
    rw [arc_one hf] at ht
    have h1 := imean (q y) (s x)
    rw [h.gr.diag hy,h.res.diag hp.mem] at h1
    linarith [neg_le_abs ⟪q y,s x⟫]
  · have ht := abs_le.mp (h.atRight hz hp.mem)
    rw [arc_one hf] at ht
    linarith [imean (p y) (r x),le_abs_self ⟪p y,r x⟫]

lemma tiny (hc : Cell G H r C) (hx : x ∈ C) (hk : C.card = 1) :
    ‖p x - p v‖ ≤ (1/1000000) := by
  have hm := abs_le.mp (hc.size h.res hx)
  simp [width,hk] at hm
  have hr : ‖r x‖ ≤ (1/10000000000000000000000000000000000000000000000000000000) := ibound (by norm_num) (by linarith)
  obtain ⟨_,u,_,hu,_⟩ := h.both
  have he := (h.singleton hc hx hk u hu.1).mp hu.2.1
  have ht := abs_le.mp (h.atRight hu (hc.sub hx))
  rw [arc_one he.symm] at ht
  have h1 := abs_le.mp ((abs_real_inner_le_norm (p u) (r x)).trans
    (mul_le_mul (h.normP hu.1) hr (norm_nonneg _) (by norm_num)))
  have h2 : |c x - 1| ≤ (1/100000000) := by rw [abs_le]; constructor <;> linarith
  rw [h.pdec x (hc.sub hx),add_sub_assoc,show c x • p v - p v = (c x - 1) • p v by rw [sub_smul,one_smul]]
  have h3 := norm_add_le (r x) ((c x - 1) • p v)
  rw [norm_smul,Real.norm_eq_abs] at h3
  linarith [mul_le_mul h2 (h.normP h.root) (norm_nonneg _) (by norm_num)]

lemma trich (ha : AllBig G T H r v) (hx : x ∈ T) :
    ‖p x - p v‖ ≤ (1/1000000) ∨ R G T q v x ∨ Big G H r x := by
  by_cases he : G.Adj v x
  · rcases h.branch hx he with hy|hy
    · exact Or.inl (hy.2.2.trans (by norm_num))
    · exact Or.inr (Or.inl hy)
  by_cases hv : x = v
  · simp [hv]
  have hh := (h.child x).mpr ⟨hx,he,hv⟩
  obtain ⟨C,hc,hy⟩ := h.cell hh
  by_cases hk : C.card = 1
  · exact Or.inl (h.tiny hc hy hk)
  right
  right
  refine ⟨C,hc,hy,?_⟩
  by_contra! hle
  have hp := hc.ne.card_pos
  obtain ⟨D,hD,hsize,ht⟩ := h.preserve (P := fun n => 2 ≤ n ∧ n ≤ 10^8)
    (fun a b h1 _ => Or.inl (by omega)) hc (by omega)
  exact (ha D hD hsize.1 ht).not_ge hsize.2

end Trunk

end IGE
end


/- IGHuge -/

noncomputable section
open Finset
open scoped Classical RealInnerProductSpace

namespace IGE

variable {V E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {G : SimpleGraph V} {T : Finset V}

namespace Trunk

variable {p q r s : V → E} {v x y z u : V} {H C D : Finset V} {c : V → ℝ}

variable (h : Trunk G T p q v H r s c)
include h


lemma large_pair (hx : Big G H r x) (hy : Big G H r y) : splitPx p x y := by
  have h1 := abs_le.mp (iapprox (h.highNear hx) (h.normP (h.sub hy.mem)))
  have h2 := abs_le.mp (iapprox (h.highNear hy) (h.normR hx.mem))
  rw [real_inner_comm (r x) (p y),real_inner_comm (r x) (r y)] at h2
  obtain ⟨C,hc,hx,_⟩ := hx
  obtain ⟨D,hd,hy,hk⟩ := hy
  rcases hc.high_pair hd h.res hx hy hk.le with hh|hh
  · left
    rw [abs_le] at hh ⊢
    constructor <;> linarith
  · right
    rw [abs_le] at hh ⊢
    constructor <;> linarith

lemma column_pair (hu : R G T q v u) (hx : Big G H r x) : splitPx p u x := by
  have h1 := abs_le.mp (iapprox (h.highNear hx) (h.normP hu.1))
  rw [real_inner_comm (p u) (p x),real_inner_comm (p u) (r x)] at h1
  have h2 := abs_le.mp (h.highCoeff hx)
  have h3 := abs_le.mp (h.atRight hu hx.mem)
  by_cases he : G.Adj u x
  · rw [arc_one he] at h3
    right
    rw [abs_le]; constructor <;> linarith
  · rw [arc_zero he] at h3
    left
    rw [abs_le]; constructor <;> linarith

lemma columns (ha : AllBig G T H r v) (hu : R G T q v u) (hz : R G T q v z) :
    splitPx p u z := by
  have hn : ¬ G.Adj u z := fun he => ((h.rightTwin hu hz z hz.1).mp he).ne rfl
  have hd : ‖q u - q z‖ ≤ (1/100000) := by
    rw [← add_sub_add_right_eq_sub (q u) (q z) (q v)]
    linarith [hu.2.2,hz.2.2,norm_sub_le (q u + q v) (q z + q v)]
  rw [h.gr.dmiss hu.1 hz.1 hn] at hd
  have hm := pow_le_pow_left₀ (norm_nonneg _) hd 2
  have ht := norm_sub_sq_real (p u) (p z)
  right
  rw [abs_le]
  constructor <;> linarith [h.big_low ha,h.low u hu.1,h.low z hz.1,
    h.cap u hu.1,h.cap z hz.1,sq_nonneg ‖p u - p z‖]

lemma pivot_col (ha : AllBig G T H r v) (hu : R G T q v u) :
    |⟪p v,p u⟫| ≤ (1/1000) := by
  have hh := iapprox (show ‖q u - -q v‖ ≤ (1/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) by rw [sub_neg_eq_add]; exact hu.2.2)
    (h.normQ h.root)
  rw [inner_neg_left,real_inner_comm (q v) (q u),real_inner_self_eq_norm_sq,
    h.gr.diag h.root,abs_le] at hh
  rw [abs_le]
  constructor <;> linarith [h.gr.edge h.root hu.1 hu.2.1,h.big_low ha,h.cap v h.root]

lemma around (ha : AllBig G T H r v) (hx : ‖p x - p v‖ ≤ (1/1000000)) (hy : y ∈ T) :
    splitPx p x y := by
  have hh := abs_le.mp (iapprox hx (h.normP hy))
  rcases h.trich ha hy with h1|h1|h1
  · have ht := iapprox h1 (h.normP h.root)
    rw [real_inner_comm (p v) (p y),real_inner_self_eq_norm_sq,abs_le] at ht
    right
    rw [abs_le]
    constructor <;> linarith [h.big_low ha,h.cap v h.root]
  · left
    rw [abs_le]
    constructor <;> linarith [abs_le.mp (h.pivot_col ha h1)]
  · have ht := iapprox (h.highNear h1) (h.normP h.root)
    rw [real_inner_comm (p v) (p y),real_inner_comm (p v) (r y),h.porth y h1.mem,abs_le] at ht
    left
    rw [abs_le]
    constructor <;> linarith

lemma pairs (ha : AllBig G T H r v) (hx : x ∈ T) (hy : y ∈ T) : splitPx p x y := by
  rcases h.trich ha hx with a|a|a
  · exact h.around ha a hy
  · rcases h.trich ha hy with b|b|b
    · exact (h.around ha b hx).symm
    · exact h.columns ha a b
    · exact h.column_pair a b
  · rcases h.trich ha hy with b|b|b
    · exact (h.around ha b hx).symm
    · exact (h.column_pair b a).symm
    · exact h.large_pair a b

lemma impossible (ha : AllBig G T H r v) : False := by
  apply h.mi.bad
  have hs : Sharp G T p q := by
    refine ⟨h.gr,fun _ hi => h.normP hi,?_,?_⟩
    · intro i hi j hj ht
      apply ibound (by norm_num)
      rw [norm_sub_sq_real]
      rcases h.pairs ha hi hj with hh|hh
      · have hu := pow_le_pow_left₀ (norm_nonneg _) ht 2
        rw [norm_sub_sq_real] at hu
        linarith [h.low i hi,h.low j hj,h.big_low ha,abs_le.mp hh]
      · linarith [h.cap i hi,h.cap j hj,abs_le.mp hh]
    · intro i hi j hj he hn
      rcases h.pairs ha hi hj with hh|hh
      · apply ibound (by norm_num)
        rw [norm_add_sq_real,h.gr.diag hi,h.gr.diag hj]
        linarith [h.cap i hi,h.cap j hj,h.gr.edge hi hj he,abs_le.mp hh]
      · exfalso
        apply hn
        apply ibound (by norm_num)
        rw [norm_sub_sq_real]
        linarith [h.cap i hi,h.cap j hj,abs_le.mp hh]
  exact hs.frame.cover

lemma contacted :
    ∃ C, Cell G H r C ∧ 2 ≤ C.card ∧ Touch G T v C ∧ C.card ≤ 10^8 := by
  by_contra hn
  apply h.impossible
  intro C hc h2 ht
  by_contra! hd
  exact hn ⟨C,hc,h2,ht,hd⟩

end Trunk

end IGE
end


/- IGBorder -/

noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace IGE
namespace Trunk

variable {V E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {G : SimpleGraph V} {T H C U : Finset V} {p q r s : V → E} {v : V} {c : V → ℝ}

private theorem reps (G : SimpleGraph V) (Z : Finset V) :
    ∃ U ⊆ Z, clique G U ∧ ∀ i ∈ Z, ∃ j ∈ U, ¬ G.Adj i j := by
  let W := Z.powerset.filter (clique G)
  have hw : W.Nonempty := ⟨∅, by simp [W,clique]⟩
  obtain ⟨U,hu,hm⟩ := exists_max_image W Finset.card hw
  obtain ⟨hs,hc⟩ := mem_filter.mp hu
  have hz := mem_powerset.mp hs
  refine ⟨U,hz,hc,?_⟩
  intro i hi
  by_contra! hn
  have he : i ∉ U := fun h => (hn i h).ne rfl
  have h' : insert i U ∈ W := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hi hz),?_⟩
    intro x hx y hy
    rcases mem_insert.mp hx with rfl|hx' <;> rcases mem_insert.mp hy with rfl|hy'
    · exact Or.inl rfl
    · exact Or.inr (hn _ hy')
    · exact Or.inr (hn _ hx').symm
    · exact hc x hx' y hy'
  have hlt := hm _ h'
  rw [card_insert_of_notMem he] at hlt
  omega

private lemma side_count (h : Trunk G T p q v H r s c) (hu : U ⊆ T) (hcl : clique G U)
    (a : E) (ha : ‖a‖ ≤ 2) (hw : ∀ i ∈ U, 1/1000000000 ≤ ⟪a,q i⟫) :
    U.card ≤ 100000000000000000000 := by
  have hsmall (i : V) (hi : i ∈ U) (j : V) (hj : j ∈ U) (he : i ≠ j) :
      ⟪q i,q j⟫ ≤ (1/1000000000)^2/8 := by
    have he' := h.gr.edge (hu hi) (hu hj) ((hcl i hi j hj).resolve_left he)
    linarith [imean (p i) (p j), le_abs_self ⟪p i,p j⟫,h.cap i (hu hi),h.cap j (hu hj)]
  have ht := Pack.peak_size (by norm_num : (0:ℝ) < 1/1000000000) ha
    (fun i hi => h.normQ (hu hi)) hw hsmall
  have hb : (U.card:ℝ) ≤ 100000000000000000000 := by linarith
  exact_mod_cast hb

lemma border (h : Trunk G T p q v H r s c) (hc : Cell G H r C) (h2 : 2 ≤ C.card)
    (ht : Touch G T v C) (hk : C.card ≤ 10^8) :
    ∃ P ⊆ T, P.card ≤ 10^50 ∧ ∀ i ∈ T \ H, ∃ j ∈ P, ∀ z ∈ T, G.Adj i z ↔ G.Adj j z := by
  obtain ⟨x,hx⟩ := hc.ne
  obtain ⟨_,u,_,hu,_⟩ := h.both
  obtain ⟨U,hs,hcl,hall⟩ := reps G (T.filter (L G T p v))
  have hsub : U ⊆ T := hs.trans (filter_subset _ _)
  have hleft : ∀ i ∈ U, L G T p v i := fun _ hi => (mem_filter.mp (hs hi)).2
  have hbig (i : V) (hi : i ∈ U) : 1/1000000000 ≤ |⟪s x,q i⟫| := by
    rw [real_inner_comm]
    exact h.leftLarge hu (hleft i hi) hc h2 ht hx hk
  let A := U.filter fun i => 0 ≤ ⟪s x,q i⟫
  have hAs : A ⊆ U := filter_subset _ _
  have hBs : U \ A ⊆ U := sdiff_subset
  have ha := h.side_count (hAs.trans hsub) (fun i hi j hj => hcl i (hAs hi) j (hAs hj))
    (s x) (h.normS (hc.sub hx)) (by
      intro i hi
      simpa only [abs_of_nonneg (mem_filter.mp hi).2] using hbig i (hAs hi))
  have hb := h.side_count (hBs.trans hsub) (fun i hi j hj => hcl i (hBs hi) j (hBs hj))
    (-(s x)) (by rw [norm_neg]; exact h.normS (hc.sub hx)) (by
      intro i hi
      have hneg : ¬0 ≤ ⟪s x,q i⟫ :=
        fun he => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨hBs hi,he⟩)
      simpa only [abs_of_neg (lt_of_not_ge hneg),inner_neg_left] using hbig i (hBs hi))
  refine ⟨insert v (insert u U), insert_subset h.root (insert_subset hu.1 hsub),?_,?_⟩
  · have hcard := card_sdiff_add_card_eq_card hAs
    have h1 := card_insert_le u U
    have h3 := card_insert_le v (insert u U)
    norm_num
    omega
  · intro i hi
    obtain ⟨hit,hih⟩ := mem_sdiff.mp hi
    by_cases he : i = v
    · subst i
      exact ⟨v,mem_insert_self _ _, fun _ _ => Iff.rfl⟩
    have had : G.Adj v i := by
      by_contra hn
      exact hih ((h.child i).mpr ⟨hit,hn,he⟩)
    rcases h.branch hit had with hl|hr
    · obtain ⟨j,hj,hm⟩ := hall i (mem_filter.mpr ⟨hit,hl⟩)
      exact ⟨j,mem_insert_of_mem (mem_insert_of_mem hj),h.leftTwin hl (hleft j hj) hm⟩
    · exact ⟨u,mem_insert_of_mem (mem_insert_self _ _),h.rightTwin hr hu⟩

end Trunk
end IGE
end


/- IGEnd -/

noncomputable section
open Finset
open scoped Classical RealInnerProductSpace

namespace IGE

variable {V E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {G : SimpleGraph V} {T : Finset V}


lemma bound_minimal (G : SimpleGraph V) (T : Finset V)
    (hm : Minimal G T) (hc : ∀ A ⊂ T, defect G A ≤ defect G T → cover G A)
    (hd : defect G T ≤ 1/(10:ℝ)^600) :
    BoundedTwins (10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 * 2^(10^50) + 10^50) G T := by
  obtain ⟨p,q,v,H,r,s,c,h⟩ := pivot G T hm hc hd
  obtain ⟨C,he,h2,ht,hk⟩ := h.contacted
  obtain ⟨P,hp,hb,hn⟩ := h.border he h2 ht hk
  exact merge_twins h.sub (h.small_side he h2 ht hk) hp hb hn

lemma alpha_all [Fintype V] (G : SimpleGraph V) : alpha G univ = G.indepNum := by
  obtain ⟨S,hs,hi,he⟩ := exists_alpha G univ
  have h1 : G.IsIndepSet S := fun _ hx _ hy _ => hi _ hx _ hy
  apply le_antisymm
  · rw [← he]
    exact h1.card_le_indepNum
  · obtain ⟨A,hA,ha⟩ := G.exists_isNIndepSet_indepNum
    rw [← ha]
    exact le_alpha (subset_univ _) (fun x hx y hy h => hA hx hy h.ne h)

theorem uniform_frame : ∃ δ : ℝ, 0 < δ ∧
    ∀ {V : Type} (G : SimpleGraph V) (T : Finset V), defect G T ≤ δ → Nonempty (Frame G T) := by
  obtain ⟨δ,hδ,hδ',hcov⟩ :=
    gap_cover (@defect) (e := 1/(10:ℝ)^600) (by positivity)
      (@defect_nn) (@defect_split) (fun f hf => defect_equiv f hf)
      (@defect_zero) (@bound_minimal)
  refine ⟨δ,hδ,?_⟩
  intro W G T hd
  obtain ⟨p,q,g,ha,_⟩ := realize G T
  have hs : amt G T p ≤ (1/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
    refine (ha.trans_le (hd.trans hδ')).trans ?_
    rw [show (10:ℝ)^600 = ((10:ℝ)^30)^20 from pow_mul (10:ℝ) 30 20]
    norm_num
  exact ⟨(sharp_cover g (hcov G T hd) hs).frame⟩

theorem imperfect_bound : ∃ ε : ℝ, 0 < ε ∧ ∀ (n : ℕ) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj], (∃ S : Finset (Fin n), let H := G.induce (S : Set (Fin n))
        H.chromaticNumber ≠ (H.cliqueNum : ℕ∞)) →
      2*(ε+n-(G.indepNum : ℝ)) ≤ ∑ i, |(G.isHermitian_adjMatrix ℝ).eigenvalues i| := by
  obtain ⟨δ,hd,hf⟩ := uniform_frame
  refine ⟨δ,hd,?_⟩
  rintro n G _ ⟨S,hS⟩
  have hne : δ < defect G univ := by
    by_contra! hn
    obtain ⟨f⟩ := hf G univ hn
    exact hS (f.perfect S (subset_univ _))
  rw [← formula G,Fintype.card_fin,alpha_all]
  linarith

end IGE
end
