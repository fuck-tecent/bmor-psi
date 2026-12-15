import Mathlib
import Conjectures.Erdos.P132.Finite02
-- Adapted from Jiacheng Shi (shijc25), revision 8cf88198, Apache-2.0.
-- Reorganized for 4.36. See P132 for credits and license.

namespace Erdos132.First
open Finset Matematyka.Erdos132
open scoped Classical
noncomputable section
section
def band4 (S y : ℝ) := y = 4 ∨ y = 8 ∨ y = S

def axReach (S : ℝ) := Real.sqrt (S-1)-1

def panelTags (S : ℝ) : Finset (ℝ × ℝ) :=
  {(0,axReach S),(0,-axReach S),(axReach S,0),(-axReach S,0)}

lemma panel_card (S : ℝ) : (panelTags S).card ≤ 4 := by
  unfold panelTags
  repeat' apply le_trans (card_insert_le _ _) (Nat.add_le_add_right _ _)
  simp

lemma band4_bounds {S y : ℝ} (hS : 8 < S) (h : band4 S y) : 4 ≤ y ∧ y ≤ S := by
  rcases h with h|h|h <;> constructor <;> linarith

lemma band4_mid {S x y z : ℝ} (hs : 8 < S) (hl : band4 S x) (hm : band4 S y)
    (hu : band4 S z) (hx : x < y) (hy : y < z) : x = 4 ∧ y = 8 := by
  have hh : y = 8 := by
    rcases hm with h|h|h
    · linarith only [(band4_bounds hs hl).1,h,hx]
    · exact h
    · linarith only [(band4_bounds hs hu).2,h,hy]
  exact ⟨by rcases hl with h|h|h <;> linarith,hh⟩

lemma panel_one {S x : ℝ} (hs : 8 < S) (h : 0 ≤ x)
    (hl : band4 S (2+x^2-2*x)) (hh : band4 S (2+x^2+2*x)) : x = axReach S := by
  have hp := (band4_bounds hs hl).1
  have hm : 2 < x := by
    by_contra! he
    nlinarith only [hp,mul_nonneg h (sub_nonneg.mpr he)]
  have ht : (1+x)^2 = S-1 := by
    rcases hh with he|he|he <;> linarith only [he,hm,hp]
  unfold axReach
  rw [← ht,Real.sqrt_sq (by linarith)]
  ring

lemma panel_tag {S u v : ℝ} (hs : 8 < S)
    (h : ∀ a : ℝ, a^2 = 1 → ∀ b : ℝ, b^2 = 1 → band4 S ((u-a)^2+(v-b)^2)) :
    (u,v) ∈ panelTags S := by
  obtain ⟨a,ha,hau⟩ : ∃ a : ℝ, a^2=1 ∧ a*u=|u| := by
    rcases le_total 0 u with k|k
    · exact ⟨1,by simp,by simp [abs_of_nonneg k]⟩
    · exact ⟨-1,by simp,by simp [abs_of_nonpos k]⟩
  obtain ⟨b,hb,hbv⟩ : ∃ b : ℝ, b^2=1 ∧ b*v=|v| := by
    rcases le_total 0 v with k|k
    · exact ⟨1,by simp,by simp [abs_of_nonneg k]⟩
    · exact ⟨-1,by simp,by simp [abs_of_nonpos k]⟩
  have e (x y : ℝ) (hx : x^2 = 1) (hy : y^2 = 1) :
      band4 S (2+|u|^2+|v|^2-2*(x*|u|+y*|v|)) := by
    have ht := h (x*a) (by rw [mul_pow,hx,ha,one_mul]) (y*b) (by rw [mul_pow,hy,hb,one_mul])
    have he : 2+|u|^2+|v|^2-2*(x*|u|+y*|v|) = (u-x*a)^2+(v-y*b)^2 := by
      rw [sq_abs,sq_abs,← hau,← hbv]
      linarith only [show (x*a)^2 = 1 by rw [mul_pow,hx,ha,one_mul],
        show (y*b)^2 = 1 by rw [mul_pow,hy,hb,one_mul]]
    rwa [he]
  have hl := e 1 1 (by norm_num) (by norm_num)
  have hh := e (-1) (-1) (by norm_num) (by norm_num)
  by_cases hu : u = 0
  · have hx : |v| = axReach S := by
      apply panel_one hs (abs_nonneg _)
      · simpa [hu] using hl
      · simpa [hu] using hh
    rcases le_total 0 v with hv|hv
    · rw [abs_of_nonneg hv] at hx
      simp [panelTags,hu,hx]
    rw [abs_of_nonpos hv] at hx
    simp [panelTags,hu,neg_eq_iff_eq_neg.mp hx]
  by_cases hv : v = 0
  · have hx : |u| = axReach S := by
      apply panel_one hs (abs_nonneg _)
      · simpa [hv] using hl
      · simpa [hv] using hh
    rcases le_total 0 u with hu|hu
    · rw [abs_of_nonneg hu] at hx
      simp [panelTags,hv,hx]
    rw [abs_of_nonpos hu] at hx
    simp [panelTags,hv,neg_eq_iff_eq_neg.mp hx]
  have hp := abs_pos.mpr hu
  have hq := abs_pos.mpr hv
  have he := band4_mid hs hl (e 1 (-1) (by norm_num) (by norm_num)) hh (by linarith) (by linarith)
  have hf := band4_mid hs hl (e (-1) 1 (by norm_num) (by norm_num)) hh (by linarith) (by linarith)
  have hu' : |u| = 1 := by linarith only [he.1,hf.2]
  have hv' : |v| = 1 := by linarith only [he.1,he.2]
  rw [hu',hv'] at he
  norm_num at he
end

section
variable {X : Finset Pt} {D s t δ : ℝ} {x y z w u v : Pt}

section
lemma panel_axis (hd : 0 < δ) (h : t^2 = 2*δ^2)
    (hxy : dist x y = δ) (hxz : dist x z = δ) (hyw : dist y w = δ)
    (hzw : dist z w = δ) (hxw : dist x w = t) (hyz : dist y z = t) :
    ∃ C : Chart (δ/2), C.u x = -1 ∧ C.v x = 0 ∧ C.u y = 1 ∧ C.v y = 0 ∧
      C.u z = -1 ∧ C.v z = 2 ∧ C.u w = 1 ∧ C.v w = 2 := by
  obtain ⟨C,ux,vx,uy,vy⟩ := Chart.axis (half_pos hd)
    (show dist x y = 2*(δ/2) by linarith)
  have he : scaled (δ/2) t = 8 := by
    unfold scaled
    rw [h]
    field_simp
    <;> ring
  have a := C.metric x z
  have b := C.metric y z
  have c := C.metric x w
  have d := C.metric y w
  have e := C.metric z w
  rw [hxz,ux,vx,scaled_twice hd] at a
  rw [hyz,uy,vy,he] at b
  rw [hxw,ux,vx,he] at c
  rw [hyw,uy,vy,scaled_twice hd] at d
  have uz : C.u z = -1 := by linarith only [a,b]
  have uw : C.u w = 1 := by linarith only [c,d]
  rw [hzw,scaled_twice hd,uz,uw] at e
  have hvw : C.v z = C.v w := by nlinarith only [e]
  rw [uz] at a
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show C.v z^2 = (2:ℝ)^2 by linarith only [a]) with k|k
  · exact ⟨C,ux,vx,uy,vy,uz,k,uw,hvw.symm.trans k⟩
  exact ⟨C.flip,ux,by change -C.v x = 0;linarith,uy,by change -C.v y = 0;linarith,
    uz,by change -C.v z = 2;linarith,uw,by change -C.v w = 2;linarith⟩

namespace Quartet
variable (Q : Quartet X D s t δ)
include Q

lemma band (he : t^2 = 2*δ^2) (hx : x ∈ rest X D) (hv : v ∈ X) (hne : v ≠ x) :
    band4 (scaled (δ/2) s) (scaled (δ/2) (dist v x)) := by
  have hh := (dist_comm _ _).trans_le (Q.rest_limit hx hv)
  rcases hh.eq_or_lt with h|h
  · exact Or.inr (Or.inr (congrArg _ h))
  rcases Q.short hv (rest_sub hx) hne h with k|k
  · exact Or.inl (by rw [k,scaled_twice Q.positive'])
  have hp := Q.positive'
  right;left
  rw [k]
  unfold scaled
  rw [he]
  field_simp
  <;> ring

theorem no_panel (hx : x ∈ rest X D) (hy : y ∈ rest X D) (hz : z ∈ rest X D) (hw : w ∈ rest X D)
    (he : t^2 = 2*δ^2) (hxy : dist x y = δ) (hxz : dist x z = δ)
    (hyw : dist y w = δ) (hzw : dist z w = δ) (hxw : dist x w = t) (hyz : dist y z = t) :
    False := by
  obtain ⟨C,ux,vx,uy,vy,uz,vz,uw,vw⟩ := panel_axis Q.positive' he hxy hxz hyw hzw hxw hyz
  let B := ({x,y,z,w} : Finset Pt)
  let f (v : Pt) := (C.u v,C.v v - 1)
  have hi : Function.Injective f := by
    intro u v h
    exact C.inj (congrArg Prod.fst h) (sub_left_inj.mp (congrArg Prod.snd h : C.v u-1 = C.v v-1))
  have ht : scaled (δ/2) t = 8 := by
    unfold scaled
    rw [he]
    have hp := Q.positive'
    field_simp
    <;> ring
  have hs := (scaled_lt C.pos Q.tpos.le Q.positive.le).mpr Q.lt
  rw [ht] at hs
  have sub : (X \ B).image f ⊆ panelTags (scaled (δ/2) s) := by
    intro r hr
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hr
    obtain ⟨hv,hn⟩ := mem_sdiff.mp hv
    simp only [B,mem_insert,mem_singleton,not_or] at hn
    have a := Q.band he hx hv hn.1
    have b := Q.band he hy hv hn.2.1
    have c := Q.band he hz hv hn.2.2.1
    have d := Q.band he hw hv hn.2.2.2
    rw [C.metric,ux,vx] at a
    rw [C.metric,uy,vy] at b
    rw [C.metric,uz,vz] at c
    rw [C.metric,uw,vw] at d
    apply panel_tag hs
    intro i hi j hj
    rcases sq_eq_one_iff.mp hi with rfl|rfl <;> rcases sq_eq_one_iff.mp hj with rfl|rfl
    · rw [show C.v v-1-1=C.v v-2 by ring];exact d
    · rw [show C.v v-1- -1=C.v v-0 by ring];exact b
    · rw [show C.v v-1-1=C.v v-2 by ring];exact c
    · rw [show C.v v-1- -1=C.v v-0 by ring];exact a
  have hcap := (card_le_card sub).trans (panel_card _)
  have hB : B ⊆ X := by
    simp only [B,insert_subset_iff,singleton_subset_iff]
    exact ⟨rest_sub hx,rest_sub hy,rest_sub hz,rest_sub hw⟩
  rw [card_image_of_injective _ hi,card_sdiff_of_subset hB] at hcap
  have h' : B.card ≤ 4 := by
    unfold B
    repeat' apply le_trans (card_insert_le _ _) (Nat.add_le_add_right _ _)
    simp
  have := Q.nine
  omega

end Quartet
end
end

section
variable {X : Finset Pt} {D s t δ : ℝ} {x y z v u w a b : Pt}

section
set_option maxHeartbeats 500000 in
theorem Gate.no_meet (G : Gate X D s t δ v x y) (F : Gate X D s t δ u x z)
    (hw : 4 ≤ (rim X D s).card) (hne : v ≠ u) : False := by
  have hyz : y ≠ z := by
    rintro rfl
    have hh := rhombus hne G.ne G.vx G.vy F.vx F.vy
    have hl := G.rest_limit (rim_sub G.hx) (rim_subset G.hy)
    linarith only [hh,sq_cap (G.bound _ (active_sub (centers_sub G.hv)) _
      (active_sub (centers_sub F.hv))),sq_cap hl,G.ratio]
  have hs : ({x,y,z} : Finset Pt).card < (rim X D s).card := by
    simp [G.ne,F.ne,hyz];omega
  obtain ⟨w,hw',hk⟩ := exists_mem_notMem_of_card_lt_card hs
  simp only [mem_insert,mem_singleton,not_or] at hk
  change w ≠ x ∧ w ≠ y ∧ w ≠ z at hk
  obtain ⟨hwx,hwy,hwz⟩ := hk
  obtain ⟨h₁,h₂,hn⟩ := G.mirror F.hy hw' F.ne hyz hwx.symm hwy.symm hwz.symm
  obtain ⟨h₃,_,hn'⟩ := F.mirror G.hy hw' G.ne hyz.symm hwx.symm hwz.symm hwy.symm
  have hx := G.rim_short G.dry G.hx F.hy F.ne
  have hy := G.rim_short G.dry G.hx G.hy G.ne
  have hz := G.rim_short G.dry G.hx hw' hwx.symm
  have he := hz.switch hx hy hn.symm hn'.symm
  have hd := rhombus hwx.symm hyz rfl he ((dist_comm _ _).trans (h₁.symm.trans he))
    ((dist_comm _ _).trans h₃.symm)
  rw [← h₂] at hd
  have ha : dist x y = δ ∧ dist x w = t := by
    rcases hy with h|h <;> rcases hz with k|k
    · exact (hn' (h.trans k.symm)).elim
    · exact ⟨h,k⟩
    · rw [h,k] at hd
      nlinarith only [hd,(sq_lt_sq₀ G.positive'.le G.tpos.le).mpr G.gap',sq_pos_of_pos G.tpos]
    · exact (hn' (h.trans k.symm)).elim
  rw [ha.1,ha.2] at hd
  exact G.no_panel (rim_sub G.hx) (rim_sub G.hy) (rim_sub F.hy) (rim_sub hw')
    (by linarith only [hd]) ha.1 (he.trans ha.1) (h₁.symm.trans (he.trans ha.1)) (h₃.symm.trans ha.1)
    ha.2 (h₂.symm.trans ha.2)

namespace Quartet
variable (Q : Quartet X D s t δ)
include Q

lemma rim_pair_bound (h : Dry X D s) (hw : 4 ≤ (rim X D s).card)
    (hv : v ∈ centers X D s) : (shell (rim X D s) v s).card ≤ 2 := by
  have hs := Q.smaller_card
  have hl := Q.low_card
  rw [Q.key,card_singleton] at hl
  have M := Q.rim_held.mutual (by omega) (Q.inner_spread h) (by omega)
  exact M.arc_limit Q.positive (fun _ ha _ hb => Q.rest_limit (rim_sub ha) (rim_subset hb))
    (active_rim_out (centers_sub hv))

lemma gate_exists (h : Dry X D s) (hw : 4 ≤ (rim X D s).card)
    (hx : x ∈ rim X D s) (hv : v ∈ shell (heavy (centers X D s) (rim X D s) s) x s) :
    ∃ y, Gate X D s t δ v x y := by
  obtain ⟨hv,hxv⟩ := mem_shell.mp hv
  obtain ⟨hv,hc⟩ := mem_heavy.mp hv
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < ((shell (rim X D s) v s).erase x).card by
    rw [card_erase_eq_ite];split <;> omega)
  obtain ⟨hyx,hy⟩ := mem_erase.mp hy
  exact ⟨y,Q,h,hv,hx,shell_sub hy,hyx.symm,(dist_comm _ _).trans hxv,(mem_shell.mp hy).2,
    Q.rim_pair_bound h hw hv⟩

theorem few_contacts (h : Dry X D s) (hw : 4 ≤ (rim X D s).card) :
    2 * betweenCount (centers X D s) (rim X D s) s ≤
      2 * (centers X D s).card + (rim X D s).card := by
  let W := rim X D s
  let J := centers X D s
  let A := heavy J W s
  have cap (x) (hx : x ∈ W) : (shell A x s).card ≤ 1 := by
    apply card_le_one.mpr
    intro v hv u hu
    obtain ⟨y,G⟩ := Q.gate_exists h hw hx hv
    obtain ⟨z,F⟩ := Q.gate_exists h hw hx hu
    exact Classical.byContradiction (G.no_meet F hw)
  have hm := bound_between cap
  rw [between_comm] at hm
  have ht : betweenCount A W s ≤ A.card * 2 :=
    bound_between (fun _ hv => Q.rim_pair_bound h hw (heavy_sub hv))
  have he : betweenCount (J \ A) W s ≤ J.card - A.card := light_cap _ _ _ Subset.rfl
  have ha : A.card ≤ J.card := card_le_card heavy_sub
  change 2 * betweenCount J W s ≤ 2*J.card+W.card
  rw [between_sum J W A s heavy_sub]
  omega

end Quartet

theorem Bridge.not_dry (G : Bridge X D s a b) (h : Dry X D s) : False := by
  obtain ⟨_,hq,hw,hW,_,hj⟩ := G.dry_small h
  obtain ⟨t,H⟩ := G.third_top
  obtain ⟨δ,Q⟩ := H.quartet hq
  have := Q.few_contacts h hw
  have := G.rim_degree h
  have := G.nine
  have := G.three
  omega
end
end

section

def innerEnds (X : Finset Pt) (D s : ℝ) := active (rest X D) s
def singleEnd (X : Finset Pt) (D s : ℝ) := rim X D s \ innerEnds X D s

variable {X W : Finset Pt} {D s e : ℝ} {a b c x y z v : Pt}

lemma inner_rest : innerEnds X D s ⊆ rest X D := active_sub
lemma inner_sub : innerEnds X D s ⊆ rim X D s := by
  intro x hx
  obtain ⟨hx,y,hy,he⟩ := mem_active.mp hx
  exact mem_rim.mpr ⟨hx,mem_pin (rest_sub hx) (rest_sub hy) he⟩
lemma inner_X : innerEnds X D s ⊆ X := inner_rest.trans rest_sub
lemma single_sub : singleEnd X D s ⊆ rim X D s := sdiff_subset

lemma active_inner_out (ha : a ∈ active X D) : a ∉ innerEnds X D s :=
  fun h => active_out ha (inner_rest h)
lemma active_ne_rest (ha : a ∈ active X D) (hx : x ∈ rest X D) : a ≠ x :=
  fun e => active_out ha (e ▸ hx)
lemma active_ne_inner (ha : a ∈ active X D) (hx : x ∈ innerEnds X D s) : a ≠ x :=
  active_ne_rest ha (inner_rest hx)

lemma Lens.opposite (L : Lens X W s x y) (ha : a ∈ X) (hb : b ∈ X)
    (hax : a ≠ x) (hbx : b ≠ x) (h₁ : 0 < turn x y a) (h₂ : turn x y b < 0) :
    turn a b x < 0 := by
  have ha' := strict_along (L.right_le ha) hax.symm
  have hb' := strict_along (L.right_le hb) hbx.symm
  have ht := area_relation x y a b y
  rw [turn_swap x b y,turn_swap x a y,along_last,turn_cycle x a b] at ht
  apply neg_of_mul_neg_left _ (sq_nonneg (dist x y))
  nlinarith only [ht,mul_pos h₁ hb',mul_neg_of_neg_of_pos h₂ ha']

lemma Lens.crossed (L : Lens X W s x y) (ha : a ∈ X) (hb : b ∈ X)
    (hax : a ≠ x) (hay : a ≠ y) (hbx : b ≠ x) (hby : b ≠ y)
    (hab : s ≤ dist a b) : turn a b x * turn a b y < 0 := by
  have aux (u v : Pt) (hu : u ∈ X) (hv : v ∈ X)
      (hux : u ≠ x) (huy : u ≠ y) (hvx : v ≠ x) (hvy : v ≠ y)
      (h₁ : 0 < turn x y u) (h₂ : turn x y v < 0) : turn u v x * turn u v y < 0 := by
    have hh := L.flip.opposite hv hu hvy huy
      (by rwa [turn_rev,neg_pos]) (by rwa [turn_rev,neg_lt_zero])
    rw [turn_rev v,neg_lt_zero] at hh
    exact mul_neg_of_neg_of_pos (L.opposite hu hv hux hvx h₁ h₂) hh
  have hh := L.cut (by norm_num : (1:ℝ)^2=1) ha hb hax hay hbx hby hab
  simp only [one_mul] at hh
  rcases hh with k|k
  · exact aux _ _ ha hb hax hay hbx hby k.1 k.2
  rw [turn_rev,turn_rev a b y,neg_mul_neg]
  exact aux _ _ hb ha hbx hby hax hay k.2 k.1

lemma Top.inner_cross (T : Top X D s) (ha : a ∈ X) (hb : b ∈ X) (hab : dist a b = D)
    (hx : x ∈ rest X D) (hy : y ∈ rest X D) (hxy : dist x y = s) :
    turn a b x * turn a b y < 0 := by
  have va := mem_pin ha hb hab
  have vb := mem_pin' ha hb hab
  exact (T.rim_lens hx hy hxy).crossed ha hb (active_ne_rest va hx) (active_ne_rest va hy)
    (active_ne_rest vb hx) (active_ne_rest vb hy) (T.gap.le.trans_eq hab.symm)

lemma Top.bias (T : Top X D s) (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) (hac : a ≠ c)
    (hab : dist a b = D) (hbc : dist b c = D) (hx : x ∈ rest X D) (hax : dist a x = s) :
    0 < turn a b x * turn a b c := by
  have ht := coord_dot a b x c
  have h₁ := along_eq a b c
  have h₂ := along_eq a x c
  have h₃ := along_eq a b x
  rw [hab,hbc] at h₁
  rw [hax] at h₂
  rw [hab,hax] at h₃
  rw [hab] at ht
  have hk : along a b x < D^2 := by
    linarith only [h₃,(sq_lt_sq₀ T.positive.le T.pos.le).mpr T.gap,sq_nonneg (dist b x)]
  have hm : 0 < along a b c := by linarith only [h₁,sq_pos_of_pos (dist_pos.mpr hac)]
  have hl : along a b c ≤ along a x c := by linarith only [h₁,h₂,sq_cap (T.rest_limit hx hc)]
  linarith only [ht,mul_lt_mul_of_pos_right hk hm,mul_le_mul_of_nonneg_left hl (sq_nonneg D)]
end

section
def outer (X : Finset Pt) (D s : ℝ) := active X D ∪ innerEnds X D s

variable {X : Finset Pt} {D s e : ℝ} {a b c x y z v : Pt}

lemma pin_outer : active X D ⊆ outer X D s := subset_union_left
lemma inner_outer : innerEnds X D s ⊆ outer X D s := subset_union_right
lemma outer_X : outer X D s ⊆ X := union_subset active_sub inner_X

lemma sign_across {α β e : ℝ} (he : e^2 = 1) (hh : 0 < e*α) (hk : α*β < 0) : e*β < 0 := by
  have h : e*α*(e*β) = α*β := by rw [mul_mul_mul_comm,← sq,he,one_mul]
  exact neg_of_mul_neg_right (h.trans_lt hk) hh.le

lemma sign_same {α β e : ℝ} (he : e^2 = 1) (hh : 0 < e*α) (hk : 0 < β*α) : 0 < e*β := by
  have h : e*α*(e*β) = β*α := by rw [mul_mul_mul_comm,← sq,he,one_mul,mul_comm]
  exact pos_of_mul_pos_right (hk.trans_eq h.symm) hh.le

namespace Top
variable (T : Top X D s)
include T

lemma outer_held : Held (outer X D s) := by
  intro x hx
  rcases mem_union.mp hx with h|h
  · obtain ⟨_,y,hy,hxy⟩ := mem_active.mp h
    exact ⟨y,fun _ hz => (T.bound _ (outer_X hz) _ hy).trans_eq hxy.symm⟩
  obtain ⟨_,y,hy,hxy⟩ := mem_active.mp h
  exact ⟨y,fun _ hz => (dist_comm _ _).trans_le ((T.rest_limit hy (outer_X hz)).trans_eq hxy.symm)⟩

lemma first_contact (ha : a ∈ X) (hb : b ∈ X) (hab : dist a b = D)
    (hx : x ∈ innerEnds X D s) (hz : z ∈ rest X D) (hax : dist a x = s)
    (haz : dist a z = s) (he : e^2 = 1) (h₁ : 0 < e*turn a b x) (h₂ : 0 < e*turn a b z)
    (hne : x ≠ z) : along a b x < along a b z := by
  obtain ⟨y,hy,hxy⟩ := active_support hx
  have h₃ := sign_across he h₁ (T.inner_cross ha hb hab (inner_rest hx) (inner_rest hy) hxy)
  have L := T.lens ha hb hab
  rcases lt_trichotomy (along a b x) (along a b z) with h|h|h
  · exact h
  · exact (hne (L.radial_eq he h₁.le h₂.le (hax.trans haz.symm) h)).elim
  have he' := L.radial he (rest_sub hz) (inner_X hx) (inner_X hy)
    (active_ne_inner (mem_pin ha hb hab) hy) h₂.le h₁.le h₃.le (haz.trans hax.symm) h
  exact (he'.not_ge ((T.rest_limit hz (inner_X hy)).trans_eq hxy.symm)).elim

lemma fan_one (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) (hac : a ≠ c)
    (hab : dist a b = D) (hbc : dist b c = D) : (shell (innerEnds X D s) a s).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx z hz
  obtain ⟨hx,hax⟩ := mem_shell.mp hx
  obtain ⟨hz,haz⟩ := mem_shell.mp hz
  have p := T.bias ha hb hc hac hab hbc (inner_rest hx) hax
  have q := T.bias ha hb hc hac hab hbc (inner_rest hz) haz
  obtain ⟨e,he,h⟩ : ∃ e : ℝ, e^2=1 ∧ 0 < e*turn a b c := by
    rcases (right_ne_zero_of_mul p.ne').lt_or_gt with h|h
    · exact ⟨-1,by norm_num,by simpa⟩
    exact ⟨1,by norm_num,by simpa⟩
  have h₁ := sign_same he h p
  have h₂ := sign_same he h q
  by_contra hn
  exact (T.first_contact ha hb hab hx (inner_rest hz) hax haz he h₁ h₂ hn).not_ge
    (T.first_contact ha hb hab hz (inner_rest hx) haz hax he h₂ h₁ (Ne.symm hn)).le

lemma no_inner_fan (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) (hac : a ≠ c)
    (hab : dist a b = D) (hbc : dist b c = D) (hx : x ∈ innerEnds X D s)
    (hax : dist a x = s) (hcx : dist c x = s) : False := by
  obtain ⟨y,hy,hxy⟩ := active_support hx
  have h₁ := T.bias ha hb hc hac hab hbc (inner_rest hx) hax
  have h₂ := T.bias hc hb ha hac.symm ((dist_comm _ _).trans hbc) ((dist_comm _ _).trans hab)
    (inner_rest hx) hcx
  have h₃ := T.inner_cross ha hb hab (inner_rest hx) (inner_rest hy) hxy
  have h₄ := T.inner_cross hc hb ((dist_comm _ _).trans hbc) (inner_rest hx) (inner_rest hy) hxy
  have ha' : a ∈ outer X D s := pin_outer (mem_pin ha hb hab)
  have hb' : b ∈ outer X D s := pin_outer (mem_pin' ha hb hab)
  have hc' : c ∈ outer X D s := pin_outer (mem_pin' hb hc hbc)
  have hy' : y ∈ outer X D s := inner_outer hy
  rw [turn_rev a b x,turn_rev a b c,neg_mul_neg] at h₁
  rw [turn_rev c b x,turn_rev c b a,neg_mul_neg,turn_swap b c a] at h₂
  rw [turn_rev a b x,turn_rev a b y,neg_mul_neg] at h₃
  rw [turn_rev c b x,turn_rev c b y,neg_mul_neg] at h₄
  rcases mul_pos_iff.mp h₁ with k|k
  · have ht := neg_of_mul_pos_left h₂ (neg_nonpos.mpr k.2.le)
    have h := T.outer_held.trans hb' ha' hc' hy' k.2 (pos_of_mul_neg_right h₄ ht.le)
    exact (mul_pos k.1 h).not_ge h₃.le
  have ht := pos_of_mul_pos_left h₂ (neg_nonneg.mpr k.2.le)
  have h := T.outer_held.trans hb' hc' ha' hy' (by rw [turn_swap];exact neg_pos.mpr k.2)
    (pos_of_mul_neg_right h₃ k.1.le)
  exact (mul_pos ht h).not_ge h₄.le

end Top
end

section
variable {X W S : Finset Pt} {D s : ℝ} {x y a b c d p q : Pt}

section
lemma Held.monge_steps (H : Held W) (hp : p ∈ W) (ha : a ∈ W) (hb : b ∈ W)
    (hc : c ∈ W) (hd : d ∈ W) (hpa : p ≠ a) (hpb : p ≠ b) (hpc : p ≠ c) (hpd : p ≠ d)
    (h₁ : steps W p a < steps W p b) (h₂ : steps W p b < steps W p c)
    (h₃ : steps W p c < steps W p d) : dist b c + dist d a < dist a c + dist b d := by
  have hab := (H.turn_steps hp ha hb hpa hpb).mpr h₁
  have hbc := (H.turn_steps hp hb hc hpb hpc).mpr h₂
  have hcd := (H.turn_steps hp hc hd hpc hpd).mpr h₃
  exact (H.monge ha hb hc hd (H.middle hp ha hb hc hab hbc)
    (H.middle hp ha hc hd (H.trans hp ha hb hc hab hbc) hcd)).2

namespace Top
variable (T : Top X D s)
include T

lemma across_steps (ha : a ∈ X) (hb : b ∈ X) (hab : dist a b = D)
    (hx : x ∈ innerEnds X D s) (hy : y ∈ innerEnds X D s) (hxy : dist x y = s) :
    let r := steps (outer X D s) a
    (r x < r b ∧ r b < r y) ∨ (r y < r b ∧ r b < r x) := by
  have ha' : a ∈ outer X D s := pin_outer (mem_pin ha hb hab)
  have hb' : b ∈ outer X D s := pin_outer (mem_pin' ha hb hab)
  rcases mul_neg_iff.mp (T.inner_cross ha hb hab (inner_rest hx) (inner_rest hy) hxy) with h|h
  · exact Or.inr ⟨T.outer_held.steps_lt ha' (inner_outer hy) hb' (by rw [turn_swap,neg_pos];exact h.2),
      T.outer_held.steps_lt ha' hb' (inner_outer hx) h.1⟩
  · exact Or.inl ⟨T.outer_held.steps_lt ha' (inner_outer hx) hb' (by rw [turn_swap,neg_pos];exact h.1),
      T.outer_held.steps_lt ha' hb' (inner_outer hy) h.2⟩

lemma sparse (sub : S ⊆ innerEnds X D s) (h : S.Nonempty) :
    ∃ x ∈ S, (shell S x s).card ≤ 1 := by
  obtain ⟨a,ha,b,hb,_,hab⟩ := (mem_distSet_iff _ _).mp T.mem
  let r := steps (outer X D s) a
  have aa := mem_pin ha hb hab
  have ha' : a ∈ outer X D s := pin_outer aa
  have hne (x) (hx : x ∈ S) : a ≠ x := active_ne_inner aa (sub hx)
  have hS : S ⊆ outer X D s := sub.trans inner_outer
  have lt {x y} (hx : x ∈ S) (hy : y ∈ S) (hh : r x ≤ r y) (hxy : x ≠ y) : r x < r y :=
    lt_of_le_of_ne hh (fun he =>
      hxy (T.outer_held.step_injective ha' (hS hx) (hS hy) (hne _ hx) (hne _ hy) he))
  obtain ⟨x,hx,hmin⟩ := exists_min_image S r h
  by_contra! hn
  obtain ⟨y,hy,z,hz,hyz⟩ := one_lt_card.mp (hn _ hx)
  have kill (y z) (hy : y ∈ shell S x s) (hz : z ∈ shell S x s) (hord : r y < r z) : False := by
    obtain ⟨hy,hxy⟩ := mem_shell.mp hy
    obtain ⟨hz,hxz⟩ := mem_shell.mp hz
    have hy' : r b < r y := ((T.across_steps ha hb hab (sub hx) (sub hy) hxy).resolve_right
      (fun he => (lt_trans he.1 he.2).not_ge (hmin _ hy))).2
    have hcard : 0 < ((shell S y s).erase x).card := by
      have := hn _ hy
      rw [card_erase_eq_ite];split <;> omega
    obtain ⟨u,hu⟩ := card_pos.mp hcard
    obtain ⟨hux,hu⟩ := mem_erase.mp hu
    obtain ⟨hu,hyu⟩ := mem_shell.mp hu
    have hu' : r u < r b := ((T.across_steps ha hb hab (sub hy) (sub hu) hyu).resolve_left
      (fun he => hy'.not_ge he.1.le)).1
    have ht := T.outer_held.monge_steps ha' (hS hx) (hS hu) (hS hy) (hS hz)
      (hne _ hx) (hne _ hu) (hne _ hy) (hne _ hz) (lt hx hu (hmin _ hu) hux.symm)
      (hu'.trans hy') hord
    rw [dist_comm u y,hyu,dist_comm z x,hxz,hxy] at ht
    linarith only [ht,T.rest_limit (inner_rest (sub hu)) (inner_X (sub hz))]
  rcases le_total (r y) (r z) with k|k
  · exact kill _ _ hy hz (lt (shell_sub hy) (shell_sub hz) k hyz)
  · exact kill _ _ hz hy (lt (shell_sub hz) (shell_sub hy) k hyz.symm)

lemma forest (sub : S ⊆ innerEnds X D s) (h : S.Nonempty) : distMult S s < S.card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    obtain ⟨x,hx,hc⟩ := T.sparse sub h
    rw [mult_add hx T.positive,shell_erase T.positive]
    have he := card_erase_add_one hx
    by_cases hn : (S.erase x).Nonempty
    · have := ih _ (erase_ssubset hx) ((erase_subset _ _).trans sub) hn
      omega
    rw [← shell_erase T.positive,not_nonempty_iff_eq_empty.mp hn]
    rw [empty_mult (X := ∅) T.positive (by simp)]
    simpa [shell] using card_pos.mpr h

lemma inner_leaf (h : ¬ Dry X D s) : ∃ x y, Leaf X (rim X D s) s x y := by
  unfold Dry at h
  push Not at h
  obtain ⟨a,ha,b,hb,hab⟩ := h
  obtain ⟨x,hx,hc⟩ := T.sparse (S := innerEnds X D s) Subset.rfl ⟨a,mem_pin ha hb hab⟩
  obtain ⟨y,hy,hxy⟩ := active_support hx
  refine ⟨x,y,T.rim_lens (inner_rest hx) (inner_rest hy) hxy,?_⟩
  intro z hz hxz
  exact card_le_one.mp hc _ (mem_shell.mpr
    ⟨mem_pin' (inner_rest hx) (rim_sub hz) hxz,hxz⟩) _ (mem_shell.mpr ⟨hy,hxy⟩)

end Top
end
end

section
variable {X S : Finset Pt} {D s e : ℝ} {a b u v x y z : Pt}

section
lemma single_ne_inner (hx : x ∈ singleEnd X D s) (hy : y ∈ innerEnds X D s) : x ≠ y :=
  fun h => (mem_sdiff.mp hx).2 (h ▸ hy)

lemma Top.single_contact (T : Top X D s) (hx : x ∈ singleEnd X D s) :
    ∃ v ∈ centers X D s, dist x v = s := by
  obtain ⟨hx',hn⟩ := mem_sdiff.mp hx
  obtain ⟨_,v,hv,he⟩ := mem_active.mp (mem_rim.mp hx').2
  have hh : v ∈ active X D := by
    by_contra h
    exact hn (mem_pin (rim_sub hx') (mem_rest.mpr ⟨hv,h⟩) he)
  exact ⟨v,mem_linked.mpr ⟨hh,x,hx',(dist_comm _ _).trans he⟩,he⟩

def fullFan (X : Finset Pt) (D s : ℝ) (z a : Pt) : Prop :=
  (shell (centers X D s) z s).card = 2 ∧ shell (centers X D s) z s = visible X a D

lemma Top.full_unique (T : Top X D s) (hx : x ∈ rest X D) (hy : y ∈ rest X D)
    (h : fullFan X D s x a) (k : fullFan X D s y a) : x = y := by
  by_contra hn
  obtain ⟨u,hu,v,hv,huv⟩ := one_lt_card.mp
    (show 1 < (visible X a D).card by rw [← h.2,h.1]; decide)
  have h₁ := hu
  have h₂ := hv
  have hu' := hu
  have hv' := hv
  rw [← h.2] at hu hv
  rw [← k.2] at hu' hv'
  have he := rhombus hn huv (mem_shell.mp hu).2 (mem_shell.mp hv).2
    (mem_shell.mp hu').2 (mem_shell.mp hv').2
  have hl := T.bound _ (shell_sub (visible_sub h₁)) _ (shell_sub (visible_sub h₂))
  linarith only [he,sq_cap hl,sq_cap (T.rest_limit hx (rest_sub hy)),T.ratio]

lemma Top.group_of_sign (T : Top X D s) (hx : x ∈ rest X D) (hy : y ∈ rest X D)
    (hxy : dist x y = s) (ha : a ∈ active X D) (hz : z ∈ singleEnd X D s)
    (hu : u ∈ shell (centers X D s) z s) (he : e^2 = 1)
    (hs : e*turn x y a < 0) (h : 0 ≤ e*turn x y z) : dist a u ≠ D := by
  have hi : x ∈ innerEnds X D s := mem_pin hx hy hxy
  have hj : y ∈ innerEnds X D s := mem_pin' hx hy hxy
  have L := T.rim_lens hx hy hxy
  obtain ⟨hu,hzu⟩ := mem_shell.mp hu
  have hu' := centers_sub hu
  have ht := L.cut_aux he (rim_subset (single_sub hz)) (active_sub hu')
    (single_ne_inner hz hi) (single_ne_inner hz hj) (active_ne_rest hu' hx) (active_ne_rest hu' hy)
    hzu.ge h
  intro he'
  have hk := L.cut_aux (sign_neg he) (active_sub ha) (active_sub hu')
    (active_ne_rest ha hx) (active_ne_rest ha hy) (active_ne_rest hu' hx) (active_ne_rest hu' hy)
    (T.gap.le.trans_eq he'.symm) (by rw [neg_mul,neg_nonneg];exact hs.le)
  rw [neg_mul,neg_lt_zero] at hk
  exact hk.not_ge ht.le

namespace Bridge
variable (G : Bridge X D s a b)
include G

lemma inner_group (hv : v ∈ active X D) (ha : dist a v = D) :
    (shell (innerEnds X D s) v s).card ≤ 1 := by
  by_cases he : v = b
  · obtain ⟨p,hp,hap,hbp⟩ := G.left
    rw [he]
    exact G.fan_one G.hb G.ha hp hbp G.swap.ab hap
  exact G.fan_one (active_sub hv) G.ha G.hb he ((dist_comm _ _).trans ha) G.ab

lemma inner_one (hv : v ∈ active X D) : (shell (innerEnds X D s) v s).card ≤ 1 :=
  (G.partner hv).elim (G.inner_group hv) (G.swap.inner_group hv)

lemma inside : betweenCount (centers X D s) (innerEnds X D s) s ≤ (centers X D s).card := by
  simpa using bound_between (fun _ hv => G.inner_one (centers_sub hv))

lemma single_pick (hz : z ∈ singleEnd X D s) :
    ∃ p ∈ ({a,b} : Finset Pt), shell (centers X D s) z s ⊆ visible X p D := by
  have h : ¬ Dry X D s := G.not_dry
  unfold Dry at h
  push Not at h
  obtain ⟨x,hx,y,hy,he⟩ := h
  have L := G.rim_lens hx hy he
  obtain ⟨e,h₁,h₂,h₃⟩ := L.choose_sign G.ha G.hb (active_rim_out G.va)
    (active_rim_out G.vb) (G.gap.le.trans_eq G.ab.symm)
  rcases le_total 0 (e*turn x y z) with h|h
  · refine ⟨a,by simp,?_⟩
    intro u hu
    have hv := shell_sub hu
    exact G.centers_visible hv ((G.partner (centers_sub hv)).resolve_right
      (G.group_of_sign hx hy he G.vb hz hu h₁ h₃ h))
  refine ⟨b,by simp,?_⟩
  intro u hu
  have hv := shell_sub hu
  exact G.swap.centers_visible hv ((G.partner (centers_sub hv)).resolve_left
    (G.group_of_sign hx hy he G.va hz hu (sign_neg h₁)
      (by rwa [neg_mul,neg_lt_zero]) (by rwa [neg_mul,neg_nonneg])))

lemma single_two (hz : z ∈ singleEnd X D s) : (shell (centers X D s) z s).card ≤ 2 := by
  obtain ⟨p,_,h⟩ := G.single_pick hz
  exact (card_le_card h).trans (G.fan_limit _)

lemma single_full (hz : z ∈ heavy (singleEnd X D s) (centers X D s) s) :
    ∃ p ∈ ({a,b} : Finset Pt), fullFan X D s z p := by
  obtain ⟨hz,hc⟩ := mem_heavy.mp hz
  obtain ⟨p,hp,ht⟩ := G.single_pick hz
  exact ⟨p,hp,le_antisymm (G.single_two hz) hc,eq_of_subset_of_card_le ht ((G.fan_limit _).trans hc)⟩

lemma single_heavy : (heavy (singleEnd X D s) (centers X D s) s).card ≤ 2 := by
  rw [← card_pair G.ne]
  apply relation_bound (fullFan X D s)
  · exact fun _ hz => G.single_full hz
  exact fun _ hx _ hy _ _ h k => G.full_unique (rim_sub (single_sub (heavy_sub hx)))
    (rim_sub (single_sub (heavy_sub hy))) h k

end Bridge
end
end

section
variable {X : Finset Pt} {D s : ℝ} {a b x y : Pt}

section
lemma Top.interior_count (T : Top X D s) :
    X.card + 1 ≤ distMult (active X D) s + distMult (innerEnds X D s) s +
      betweenCount (singleEnd X D s) (centers X D s) s +
      betweenCount (centers X D s) (innerEnds X D s) s := by
  have hh := T.many
  rw [T.split_s,between_comm,between_sum _ _ (innerEnds X D s) s inner_sub,
    between_comm (innerEnds X D s),← active_eq (rest X D) s] at hh
  unfold singleEnd innerEnds
  rwa [add_assoc _ (betweenCount _ _ _) (betweenCount _ _ _)]

lemma Top.has_inside (T : Top X D s) (h : ¬ Dry X D s) :
    ∃ x ∈ rest X D, ∃ y ∈ rest X D, dist x y = s := by
  unfold Dry at h
  push Not at h
  exact h

namespace Bridge
variable (G : Bridge X D s a b)
include G

lemma edge : ∃ x ∈ rest X D, ∃ y ∈ rest X D, dist x y = s := G.has_inside G.not_dry

lemma active_edge : (innerEnds X D s).Nonempty := by
  obtain ⟨x,hx,y,hy,hxy⟩ := G.edge
  exact ⟨x,mem_pin hx hy hxy⟩

lemma few : distMult (active X D) s ≤ 1 := by
  obtain ⟨x,hx,y,hy,hxy⟩ := G.edge
  exact G.inner_bound hx hy hxy

lemma budget_top :
    X.card + 2 ≤ (rim X D s).card + distMult (active X D) s +
      (heavy (singleEnd X D s) (centers X D s) s).card +
      betweenCount (centers X D s) (innerEnds X D s) s := by
  have h₁ := G.interior_count
  have h₂ := G.forest Subset.rfl G.active_edge
  have h₃ := two_between (fun _ hz => G.single_two hz)
  have h₄ : (singleEnd X D s).card + (innerEnds X D s).card = (rim X D s).card :=
    card_sdiff_add_card_eq_card inner_sub
  omega

theorem five : (rim X D s).card + 5 ≥ X.card := by
  have := G.budget_top
  have := G.few
  have := G.inside
  have := G.four_centers
  have := G.single_heavy
  omega

lemma four : (rim X D s).card + 4 ≤ X.card := by
  have := G.endpoints
  have := card_rest X D
  have : (rim X D s).card ≤ (rest X D).card := card_le_card rim_sub
  omega

lemma need_fan : 1 ≤ (heavy (singleEnd X D s) (centers X D s) s).card := by
  have := G.budget_top
  have := G.few
  have := G.inside
  have := G.four_centers
  have := G.four
  omega

end Bridge
end
end

section
variable {X : Finset Pt} {D s : ℝ} {a b c d x y : Pt}

section
lemma long_tilt (h : dist x y = s) (hab : dist a b = D)
    (hxb : dist x b ≤ s) (hya : dist y a ≤ s) :
    2*(along x y b - along x y a) ≤ 3*s^2-D^2 := by
  have ht : dist (x+a) (b+y) ≤ 2*s := by
    have hh := dist_triangle (x+a) (b+a) (b+y)
    rw [dist_add_right,dist_add_left,dist_comm a y] at hh
    linarith only [hh,hxb,hya]
  have hh : dist (x+a) (b+y)^2 =
      dist x y^2 + dist a b^2 + 2*(along x y b-along x y a) := by
    simp only [along,inner_pt,dist_sq_pt,PiLp.add_apply,PiLp.sub_apply]
    ring
  rw [h,hab] at hh
  linarith only [sq_cap ht,hh]

lemma normal_span (h : dist x y = s) (a b : Pt) :
    turn x y a - turn x y b ≤ s * dist a b := by
  have hh := coords_dist x y a b
  have hp := mul_nonneg (dist_nonneg.trans_eq h) (dist_nonneg (x := a) (y := b))
  rw [h,← mul_pow] at hh
  nlinarith only [hp,hh,sq_nonneg (along x y a-along x y b)]

lemma inner_tilt_bound {R L : ℝ} (hs : 0 < s) (hk : 4*s ≤ 3*D)
    (hlo : 2*L ≤ 3*s^2-D^2) (hhi : -2*L ≤ 3*s^2-D^2)
    (he : L^2+R^2 = s^2*D^2) : s*(D+s) < 2*R ∨ s*(D+s) < 2*(-R) := by
  have h : 16*s^2 ≤ 9*D^2 := by
    nlinarith only [(sq_le_sq₀ (by positivity) (by linarith)).mpr hk]
  have hl : (18*L)^2 ≤ (11*s^2)^2 := by
    nlinarith only [mul_nonneg (show 0 ≤ 11*s^2 - 18*L by linarith)
      (show 0 ≤ 11*s^2 + 18*L by linarith)]
  have hp : 9*(2*D*s+s^2) ≤ 27*D^2-15*s^2 := by
    nlinarith only [mul_nonneg (show 0 ≤ 3*D-4*s by linarith)
      (show 0 ≤ 9*D+6*s by linarith)]
  have ht : (s*(D+s))^2 < (2*R)^2 := by
    nlinarith only [hl,he,mul_le_mul_of_nonneg_left hp (sq_nonneg s),
      sq_pos_of_pos (sq_pos_of_pos hs)]
  by_contra! hle
  nlinarith only [ht,mul_nonneg (sub_nonneg.mpr hle.1) (sub_nonneg.mpr hle.2)]

namespace Top
variable (T : Top X D s)
include T

lemma long_side (h : 4*s ≤ 3*D) (hx : x ∈ rest X D) (hy : y ∈ rest X D) (hxy : dist x y = s)
    (ha : a ∈ X) (hb : b ∈ X) (hab : dist a b = D) :
    s*(D+s) < 2*(turn x y a-turn x y b) ∨ s*(D+s) < 2*(turn x y b-turn x y a) := by
  have hl := long_tilt hxy hab (T.rest_limit hx hb) (T.rest_limit hy ha)
  have hk := long_tilt hxy ((dist_comm _ _).trans hab) (T.rest_limit hx ha) (T.rest_limit hy hb)
  have he := coords_dist x y a b
  rw [hxy,hab] at he
  have hh := inner_tilt_bound T.positive h hk (by linarith only [hl]) he
  rwa [neg_sub] at hh

lemma too_long (hxy : dist x y = s) (B : TwoBars X D a b c d)
    (h₁ : s*(D+s) < 2*(turn x y a-turn x y b))
    (h₂ : s*(D+s) < 2*(turn x y c-turn x y d)) : False := by
  have hh : dist a d + dist c b ≤ D+s := by
    by_cases h : dist a d = D
    · have he := T.cap _ B.hc _ B.hb (fun k => T.no_four B.ha B.hc B.hb B.hd B.ac B.bd B.ab h k B.cd)
      linarith only [h,he]
    linarith only [T.cap _ B.ha _ B.hd h,T.bound _ B.hc _ B.hb]
  linarith only [h₁,h₂,normal_span hxy a d,normal_span hxy c b,mul_le_mul_of_nonneg_left hh T.positive.le]

theorem inner_range (hx : x ∈ rest X D) (hy : y ∈ rest X D) (hxy : dist x y = s) :
    3*D < 4*s := by
  by_contra! h
  obtain ⟨a,b,c,d,B⟩ := T.disjoint
  rcases T.long_side h hx hy hxy B.ha B.hb B.ab with h₁|h₁ <;>
    rcases T.long_side h hx hy hxy B.hc B.hd B.cd with h₂|h₂
  · exact T.too_long hxy B h₁ h₂
  · exact T.too_long hxy (a := a) (b := b) (c := d) (d := c)
      ⟨B.ha,B.hb,B.hd,B.hc,B.ab,(dist_comm _ _).trans B.cd,B.ad,B.ac,B.bd,B.bc⟩ h₁ h₂
  · exact T.too_long hxy (a := b) (b := a) (c := c) (d := d)
      ⟨B.hb,B.ha,B.hc,B.hd,(dist_comm _ _).trans B.ab,B.cd,B.bc,B.bd,B.ac,B.ad⟩ h₁ h₂
  exact T.too_long hxy (a := b) (b := a) (c := d) (d := c)
    ⟨B.hb,B.ha,B.hd,B.hc,(dist_comm _ _).trans B.ab,(dist_comm _ _).trans B.cd,
      B.bd,B.bc,B.ad,B.ac⟩ h₁ h₂

theorem strong_ratio : D^2 < 2*s^2 := by
  rcases T.loose_or_near with h|h
  · obtain ⟨_,_,_,_,L⟩ := h
    exact L.ratio
  obtain ⟨a,b,G⟩ := h.bridge
  obtain ⟨x,hx,y,hy,hxy⟩ := G.edge
  have hh := T.inner_range hx hy hxy
  nlinarith only [(sq_lt_sq₀ (by have := T.pos;positivity) (by have := T.positive;positivity)).mpr hh,
    sq_pos_of_pos T.positive]

end Top
end
end

section
structure Minimal (X : Finset Pt) (δ : ℝ) : Prop where
  occurs : δ ∈ distSet X
  first : ∀ d ∈ distSet X, δ ≤ d

variable {X : Finset Pt} {D s δ : ℝ} {a b c x y : Pt}

lemma Bad.minimal (B : Bad X D) : ∃ δ, Minimal X δ :=
  ⟨(distSet X).min' ⟨D,B.mem⟩,min'_mem _ _,fun _ h => min'_le _ _ h⟩

lemma Minimal.pos (M : Minimal X δ) : 0 < δ := pos_of_mem_distSet M.occurs

lemma Minimal.le (M : Minimal X δ) (ha : a ∈ X) (hb : b ∈ X) (hn : a ≠ b) :
    δ ≤ dist a b := M.first _ (realize ha hb hn)

lemma Minimal.many (M : Minimal X δ) (T : Top X D s) : X.card < distMult X δ :=
  T.frequent _ M.occurs ((M.first _ T.runner).trans_lt T.gap).ne

structure SmallGap (X : Finset Pt) (D s δ : ℝ) : Prop extends Top X D s, Minimal X δ where
  small : δ^2 + Real.sqrt 3*s*δ ≤ D^2-s^2

lemma corner_sq (hne : b ≠ c) (hn : a ≠ x) (hb : dist a b = D) (hc : dist a c = D)
    (hxb : dist x b = s) (hxc : dist x c = s) :
    (D^2-s^2-dist a x^2)^2 = (4*s^2-dist b c^2)*dist a x^2 := by
  have he := along_eq a x b
  have hf := coords a x b
  have hg := symmetric_chord hne hn hb hc hxb hxc
  rw [hb,hxb] at he
  rw [hb] at hf
  linarith only [congrArg (fun r => r^2) he,hf,hg]

lemma corner_gap (hs : 0 < s) (hD : s < D) (hne : b ≠ c) (hn : a ≠ x)
    (hb : dist a b = D) (hc : dist a c = D) (hxb : dist x b = s) (hxc : dist x c = s)
    (hbc : dist b c ≤ s) (hax : dist a x ≤ s) :
    dist a x^2 + Real.sqrt 3*s*dist a x ≤ D^2-s^2 := by
  have hh := corner_sq hne hn hb hc hxb hxc
  have hi := (sq_lt_sq₀ hs.le (hs.trans hD).le).mpr hD
  have hj := sq_cap hbc
  have hr := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have hp := dist_pos.mpr hn
  have hq : 1 ≤ Real.sqrt 3 := by nlinarith only [hr, Real.sqrt_nonneg 3]
  have hk : (Real.sqrt 3*s*dist a x)^2 ≤ (D^2-s^2-dist a x^2)^2 := by
    rw [mul_pow,mul_pow,hr,hh]
    linarith only [mul_le_mul_of_nonneg_right hj (sq_nonneg (dist a x))]
  by_contra! h
  have h' : 0 < D^2-s^2-dist a x^2 + Real.sqrt 3*s*dist a x := by
    nlinarith only [hi,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq hs.le) hp.le,
      mul_le_mul_of_nonneg_right hax hp.le]
  nlinarith only [hk,mul_pos h' (sub_pos.mpr h)]

lemma Top.small_gap (T : Top X D s) (M : Minimal X δ) (ha : a ∈ X) (hx : x ∈ rest X D)
    (hf : fullFan X D s x a) : SmallGap X D s δ := by
  obtain ⟨b,hb,c,hc,hne⟩ := one_lt_card.mp
    (show 1 < (shell (centers X D s) x s).card by rw [hf.1]; decide)
  have hxb := (mem_shell.mp hb).2
  have hxc := (mem_shell.mp hc).2
  rw [hf.2] at hb hc
  obtain ⟨hb,hab⟩ := mem_shell.mp (visible_sub hb)
  obtain ⟨hc,hac⟩ := mem_shell.mp (visible_sub hc)
  have hbc := T.cap _ hb _ hc (T.no_triangle ha hb hc hab hac)
  have hn := active_ne_rest (mem_pin ha hb hab) hx
  have hh := corner_gap T.positive T.gap hne hn hab hac hxb hxc hbc
    (by rw [dist_comm];exact T.rest_limit hx ha)
  have he := M.le ha (rest_sub hx) hn
  exact ⟨T,M,add_le_add ((sq_le_sq₀ M.pos.le dist_nonneg).mpr he)
    (mul_le_mul_of_nonneg_left he (mul_nonneg (Real.sqrt_nonneg _) T.positive.le)) |>.trans hh⟩

lemma Bridge.smallest (G : Bridge X D s a b) (M : Minimal X δ) : SmallGap X D s δ := by
  obtain ⟨x,hx⟩ := card_pos.mp G.need_fan
  obtain ⟨p,hp,hf⟩ := G.single_full hx
  have hp' : p ∈ X := (insert_subset_iff.mpr
    ⟨G.ha,singleton_subset_iff.mpr G.hb⟩ : ({a,b} : Finset Pt) ⊆ X) hp
  exact G.small_gap M hp' (rim_sub (single_sub (heavy_sub hx))) hf
end

section
variable {X : Finset Pt} {D s δ : ℝ} {a b x y : Pt}

section
lemma cone_sq (hab : dist a b = D) (hx : dist a x = δ) (hy : dist a y = δ) :
    (along a b x + along a b y)^2 ≤ D^2 * (4*δ^2 - dist x y^2) := by
  have h₁ := coords a b x
  have h₂ := coords a b y
  have h₃ := coords_dist a b x y
  rw [hab,hx] at h₁
  rw [hab,hy] at h₂
  rw [hab] at h₃
  linarith only [h₁,h₂,h₃,sq_nonneg (turn a b x + turn a b y)]

structure Thin (D s δ : ℝ) : Prop where
  positive : 0 < s
  gap : s < D
  short : 0 < δ
  small : δ^2 + Real.sqrt 3*s*δ ≤ D^2-s^2

namespace Thin
variable (H : Thin D s δ)
include H

lemma big : 0 < D := H.positive.trans H.gap

lemma zone : (4*D^2-s^2)*δ^2 ≤ (D^2-s^2+δ^2)^2 := by
  have hp := H.short
  have hs := H.positive
  have hr := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have h : Real.sqrt 3*s*δ ≤ D^2-s^2-δ^2 := by linarith only [H.small]
  have ht := (sq_le_sq₀ (by positivity) (le_trans (by positivity) h)).mpr h
  rw [mul_pow,mul_pow,hr] at ht
  linarith only [ht]

lemma linear : δ^2 + 173/100*s*δ ≤ D^2-s^2 := by
  have hr : (173:ℝ)/100 ≤ Real.sqrt 3 := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),Real.sqrt_nonneg 3]
  exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hr H.positive.le) H.short.le)) H.small

lemma tiny (h : 3*D < 4*s) : 8*δ < 3*s := by
  have hs := H.positive
  have hd := H.big
  have hp := H.short
  by_contra! he
  nlinarith only [H.linear,(sq_lt_sq₀ (by positivity) (by positivity)).mpr h,
    (sq_le_sq₀ (by positivity) (by positivity)).mpr he,mul_le_mul_of_nonneg_left he hs.le,
    sq_pos_of_pos hs]

lemma slender (h : 3*D < 4*s) : 2*δ < 3*(D-s) := by
  have hs := H.positive
  have hh := H.gap
  by_contra! he
  nlinarith only [H.linear,mul_le_mul_of_nonneg_left he hs.le,
    mul_lt_mul_of_pos_right h (sub_pos.mpr hh),sq_nonneg δ,mul_pos hs (sub_pos.mpr hh)]

end Thin

lemma SmallGap.thin (H : SmallGap X D s δ) : Thin D s δ :=
  ⟨H.positive,H.gap,H.toMinimal.pos,H.small⟩

namespace SmallGap
variable (H : SmallGap X D s δ)
include H

lemma zone : (4*D^2-s^2)*δ^2 ≤ (D^2-s^2+δ^2)^2 := H.thin.zone

lemma excludes (hab : dist a b = D) (hx : dist a x = δ) (hy : dist a y = δ)
    (hbx : dist b x ≤ s) (hby : dist b y ≤ s) (hxy : δ ≤ dist x y) : False := by
  have h₁ := along_eq a b x
  have h₂ := along_eq a b y
  rw [hab,hx] at h₁
  rw [hab,hy] at h₂
  have hq := (sq_lt_sq₀ H.positive.le H.toBad.pos.le).mpr H.gap
  have hb : D^2-s^2+δ^2 ≤ along a b x + along a b y := by
    linarith only [h₁,h₂,sq_cap hbx,sq_cap hby]
  have hp : 0 ≤ D^2-s^2+δ^2 := by linarith only [hq,sq_nonneg δ]
  have hu := (sq_le_sq₀ hp (hp.trans hb)).mpr hb
  have hv := (sq_le_sq₀ H.toMinimal.pos.le dist_nonneg).mpr hxy
  linarith only [H.zone,hu,cone_sq hab hx hy,mul_le_mul_of_nonneg_left hv (sq_nonneg D),
    mul_lt_mul_of_pos_right hq (sq_pos_of_pos H.toMinimal.pos)]

lemma one (ha : a ∈ active X D) : (shell (rest X D) a δ).card ≤ 1 := by
  obtain ⟨_,b,hb,hab⟩ := mem_active.mp ha
  by_contra! hh
  obtain ⟨x,hx,y,hy,hne⟩ := one_lt_card.mp hh
  obtain ⟨hx,hax⟩ := mem_shell.mp hx
  obtain ⟨hy,hay⟩ := mem_shell.mp hy
  exact H.excludes hab hax hay ((dist_comm _ _).trans_le (H.rest_limit hx hb))
    ((dist_comm _ _).trans_le (H.rest_limit hy hb))
    (H.toMinimal.le (rest_sub hx) (rest_sub hy) hne)

lemma outer_count : betweenCount (active X D) (rest X D) δ ≤ (active X D).card := by
  simpa using bound_between (fun _ ha => H.one ha)

lemma linear : δ^2 + 173/100*s*δ ≤ D^2-s^2 := H.thin.linear

lemma tiny (h : 3*D < 4*s) : 8*δ < 3*s := H.thin.tiny h

lemma slender (h : 3*D < 4*s) : 2*δ < 3*(D-s) := H.thin.slender h

lemma separated : δ*D < D^2-s^2 := by
  have hh := H.strong_ratio
  have hs := H.positive
  have h : D < 173/100*s := by nlinarith only [hh,sq_pos_of_pos hs,H.toBad.pos,hs]
  linarith only [H.linear,sq_nonneg δ,mul_lt_mul_of_pos_left h H.toMinimal.pos]

end SmallGap
end
end

section
variable {X : Finset Pt} {D s δ : ℝ} {a b c p x y : Pt}

section
lemma diameter_clash (h : δ*D < D^2-s^2) (hd : dist x y = δ) (hab : dist a b ≤ D)
    (hxa : dist x a = D) (hyb : dist y b = D) (hxb : dist x b ≤ s) (hya : dist y a ≤ s) :
    False := by
  have ha := along_eq x y a
  have hb := along_eq x y b
  have he := coords_dist x y a b
  rw [hd,hxa] at ha
  rw [hd,hyb] at hb
  have hp := dist_nonneg.trans_eq hd
  have ht : δ*dist a b < along x y a - along x y b := by
    linarith only [ha,hb,h,sq_cap hxb,sq_cap hya,mul_le_mul_of_nonneg_left hab hp]
  have hn := mul_nonneg hp (dist_nonneg (x := a) (y := b))
  rw [hd,← mul_pow] at he
  linarith only [he,(sq_lt_sq₀ hn (hn.trans ht.le)).mpr ht,sq_nonneg (turn x y a-turn x y b)]

lemma two_rays {P Q R K : ℝ} (hD : 0 < D) (hδ : 0 < δ) (hs : 0 < s)
    (h : s < D) (hf : 2*δ < 3*(D-s)) (hq : Q^2 = 4*D^2-s^2) (hp : 0 ≤ Q)
    (ha : R^2 ≤ D^2*δ^2) (hb : (2*K)^2 ≤ s^2*Q^2)
    (hh : δ*Q ≤ 2*P) (hg : 2*D^2*P ≤ D^2*δ^2+2*R*K) : False := by
  have h₁ : 3*D ≤ 2*Q := by
    nlinarith only [hD,hq,hp,(sq_lt_sq₀ hs.le hD.le).mpr h,sq_pos_of_pos hD]
  have h₂ : 2*R*K ≤ D*δ*(s*Q) := by
    have he : R^2 ≤ (D*δ)^2 := by nlinarith only [ha,sq_nonneg P]
    have hq' : (2*K)^2 ≤ (s*Q)^2 := by simpa only [mul_pow] using hb
    have hi : (2*R*K)^2 ≤ (D*δ*(s*Q))^2 := by
      rw [show 2*R*K = R*(2*K) by ring,mul_pow R,mul_pow (D*δ) (s*Q)]
      exact mul_le_mul he hq' (sq_nonneg _) (sq_nonneg _)
    have ht : 0 ≤ D*δ*(s*Q) := by positivity
    nlinarith only [hi,ht]
  have he : D*δ < Q*(D-s) := by
    linarith only [mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr h.le),mul_lt_mul_of_pos_left hf hD]
  linarith only [hg,mul_le_mul_of_nonneg_left hh (sq_nonneg D),h₂,
    mul_lt_mul_of_pos_left he (mul_pos hD hδ)]

lemma Thin.center (H : Thin D s δ) (hf : 3*D < 4*s)
    (hab : dist a b = D) (hax : dist a x = δ) (hbx : dist b x = D)
    (hap : dist a p = D) (hbp : dist b p ≤ s) (hxp : dist x p ≤ s) : False := by
  let Q := Real.sqrt (4*D^2-s^2)
  have hh := (sq_lt_sq₀ H.positive.le H.big.le).mpr H.gap
  have hq : Q^2 = 4*D^2-s^2 := Real.sq_sqrt (by linarith only [hh,sq_nonneg D])
  have ha := along_eq a b x
  have hb := along_eq a b p
  have hc := along_eq a x p
  have hd := coords a b x
  have he := coords a b p
  have hg := coord_dot a b x p
  rw [hab,hax,hbx] at ha
  rw [hab,hap] at hb
  rw [hax,hap] at hc
  rw [hab,hax] at hd
  rw [hab,hap] at he
  rw [hab] at hg
  refine two_rays (P := along a x p) (R := turn a b x) (K := turn a b p)
    H.big H.short H.positive H.gap (H.slender hf) hq (Real.sqrt_nonneg _) ?_ ?_ ?_ ?_
  · linarith only [hd,sq_nonneg (along a b x)]
  · have hp : 2*D^2-s^2 ≤ 2*along a b p := by linarith only [hb,sq_cap hbp]
    have hi : 0 ≤ 2*D^2-s^2 := by linarith only [hh,sq_nonneg D]
    linarith only [he,(sq_le_sq₀ hi (hi.trans hp)).mpr hp,congrArg (fun r => s^2*r) hq]
  · have hl : δ*Q ≤ D^2-s^2+δ^2 := by
      have h' : (δ*Q)^2 ≤ (D^2-s^2+δ^2)^2 := by rw [mul_pow,hq,mul_comm];exact H.zone
      nlinarith only [h',hh,sq_nonneg δ]
    linarith only [hl,hc,sq_cap hxp]
  have hl : along a b p ≤ D^2 := by linarith only [hb,sq_nonneg (dist b p)]
  linarith only [hg,congrArg (fun r => r * along a b p) ha,
    mul_le_mul_of_nonneg_left hl (sq_nonneg δ)]

lemma SmallGap.center (H : SmallGap X D s δ) (hf : 3*D < 4*s)
    (hab : dist a b = D) (hax : dist a x = δ) (hbx : dist b x = D)
    (hap : dist a p = D) (hbp : dist b p ≤ s) (hxp : dist x p ≤ s) : False :=
  H.thin.center hf hab hax hbx hap hbp hxp
end
end

section
variable {X : Finset Pt} {D s δ : ℝ} {a b x y : Pt}

section
lemma mult_pick {W : Finset Pt} (h : 0 < distMult W δ) :
    ∃ x ∈ W, ∃ y ∈ W, dist x y = δ := by
  obtain ⟨Z,hZ⟩ := card_pos.mp h
  obtain ⟨hZ,h⟩ := mem_filter.mp hZ
  obtain ⟨hZ,hc⟩ := mem_powersetCard.mp hZ
  obtain ⟨x,y,hne,rfl⟩ := card_eq_two.mp hc
  obtain ⟨hx,hy⟩ := insert_subset_iff.mp hZ
  exact ⟨x,hx,y,singleton_subset_iff.mp hy,(pairHasDist_pair_iff hne _).mp h⟩

namespace Bridge

variable (G : Bridge X D s a b)
include G

lemma range : 3*D < 4*s := by
  obtain ⟨u,hu,v,hv,huv⟩ := G.edge
  exact G.inner_range hu hv huv

lemma short_center (M : Minimal X δ) (hx : x ∈ active X D) (h : dist a x = δ) : False := by
  have hn := ne_of_length h M.pos
  have hbx := (G.partner hx).resolve_left
    (h.trans_lt ((M.first _ G.runner).trans_lt G.gap)).ne
  obtain ⟨p,hp,hap,hbp⟩ := G.left
  exact (G.smallest M).center G.range G.ab h hbx hap (G.other hp hap)
    (G.swap.touching (active_sub hx) hp hbx hap hn hbp)

lemma short_opposite (M : Minimal X δ) (hx : x ∈ active X D) (hy : y ∈ active X D)
    (h : dist x y = δ) (hax : dist a x = D) (hby : dist b y = D) : False :=
  diameter_clash (G.smallest M).separated h G.ab.le
    ((dist_comm _ _).trans hax) ((dist_comm _ _).trans hby)
    ((dist_comm _ _).trans_le (G.other (active_sub hx) hax))
    ((dist_comm _ _).trans_le (G.swap.other (active_sub hy) hby))

lemma short_leaves (M : Minimal X δ) (hx : x ∈ active X D) (hy : y ∈ active X D)
    (h : dist x y = δ) : (dist a x = D ∧ dist a y = D ∧ b ≠ x ∧ b ≠ y) ∨
    (dist b x = D ∧ dist b y = D ∧ a ≠ x ∧ a ≠ y) := by
  have he := (dist_comm _ _).trans h
  rcases G.partner hx with h₁|h₁ <;> rcases G.partner hy with h₂|h₂
  · exact Or.inl ⟨h₁,h₂,fun t => G.swap.short_center M hy (t.symm ▸ h),
      fun t => G.swap.short_center M hx (t.symm ▸ he)⟩
  · exact (G.short_opposite M hx hy h h₁ h₂).elim
  · exact (G.swap.short_opposite M hx hy h h₁ h₂).elim
  exact Or.inr ⟨h₁,h₂,fun t => G.short_center M hy (t.symm ▸ h),
    fun t => G.short_center M hx (t.symm ▸ he)⟩

lemma five_vertices (hx : x ∈ active X D) (hy : y ∈ active X D)
    (hax : dist a x = D) (hay : dist a y = D) (hbx : b ≠ x) (hby : b ≠ y)
    (hne : x ≠ y) : 5 ≤ (active X D).card := by
  obtain ⟨q,hq,hbq,haq⟩ := G.right
  have hq' := mem_pin' G.hb hq hbq
  have h₁ := ne_of_length hax G.pos
  have h₂ := ne_of_length hay G.pos
  have h₃ := ne_of_length hbq G.pos
  have hxq : x ≠ q := fun h => G.no_triangle G.ha G.hb hq G.ab (h ▸ hax) hbq
  have hyq : y ≠ q := fun h => G.no_triangle G.ha G.hb hq G.ab (h ▸ hay) hbq
  have ht : ({a,b,x,y,q} : Finset Pt) ⊆ active X D := by
    simp [insert_subset_iff,G.va,G.vb,hx,hy,hq']
  have he : ({a,b,x,y,q} : Finset Pt).card = 5 := by
    simp [card_insert_of_notMem,G.ne,h₁,h₂,haq,hbx,hby,h₃,hne,hxq,hyq]
  exact he ▸ card_le_card ht

lemma short_five (M : Minimal X δ) (h : 0 < distMult (active X D) δ) :
    5 ≤ (active X D).card := by
  obtain ⟨x,hx,y,hy,hxy⟩ := mult_pick h
  rcases G.short_leaves M hx hy hxy with ⟨h₁,h₂,h₃,h₄⟩|⟨h₁,h₂,h₃,h₄⟩
  · exact G.five_vertices hx hy h₁ h₂ h₃ h₄ (ne_of_length hxy M.pos)
  exact G.swap.five_vertices hx hy h₁ h₂ h₃ h₄ (ne_of_length hxy M.pos)

end Bridge
end
end

section
namespace StarEstimate

variable {U V R L k S A B : ℝ}

lemma high (hk : 0 < k) (ht : 8*k < 3*S) (he : U^2+V^2 = S^2)
    (hp : k ≤ U) (hq : 3*V^2 ≤ (U-k)^2) :
    86/100*S + k/5 ≤ U := by
  by_contra! h
  nlinarith only [he,hq,sq_pos_of_pos hk,
    mul_pos (sub_pos.mpr h) (show 0 < 4*(86/100*S+k/5+U)-2*k by linarith),
    mul_pos hk (show 0 < 34*S-76*k by linarith),sq_nonneg S]

lemma medium (hk : 0 < k) (ht : 8*k < 3*S) (he : R^2+L^2 = S^2)
    (hp : k ≤ R) (hq : L^2 ≤ (R-k)^2) :
    7/10*S + 2/5*k ≤ R := by
  by_contra! h
  nlinarith only [he,hq,
    mul_pos (sub_pos.mpr h) (show 0 < 2*(7/10*S+2/5*k+R)-2*k by linarith),
    mul_pos hk (show 0 < 28*S-52*k by linarith),sq_nonneg S]

lemma low (hk : 0 < k) (ht : 8*k < 3*S) (he : R^2+L^2 = S^2)
    (hp : k ≤ R) (hq : L^2 ≤ 3*(R-k)^2) :
    1/2*S+65/100*k ≤ R := by
  by_contra! h
  nlinarith only [he,hq,
    mul_pos (sub_pos.mpr h) (show 0 < 4*(1/2*S+65/100*k+R)-6*k by linarith),
    mul_pos hk (show 0 < 40*S-79*k by linarith)]

lemma far (hk : 0 < k) (ht : 8*k < 3*S) (hV : 0 ≤ V)
    (hu : U^2+V^2 = S^2) (hr : R^2+L^2 = S^2)
    (hp : k ≤ U) (hq : 3*V^2 ≤ (U-k)^2)
    (hr' : k ≤ R) (hcase : L^2 ≤ (R-k)^2 ∨ (L ≤ 0 ∧ L^2 ≤ 3*(R-k)^2)) :
    (4*S)^2 < 9*((U+R-k)^2+(V-L)^2) := by
  have hh := high hk ht hu hp hq
  have hs : 0 < S := by linarith only [hk,ht]
  by_cases hm : 7/10*S+2/5*k ≤ R
  · have hf : 4*S < 3*(U+R-k) := by linarith only [hm,hh,ht,hk]
    linarith only [(sq_lt_sq₀ (by positivity) (by linarith only [hf,hs])).mpr hf,sq_nonneg (V-L)]
  obtain ⟨hl,hl'⟩ := hcase.resolve_left (fun h => hm (medium hk ht hr hr' h))
  have hi := low hk ht hr hr' hl'
  have hf : 13*S ≤ 10*(U+R-k) := by linarith only [hh,hi,ht,hk]
  have hg : 20*R ≤ 17*S := by linarith only [ht,hm]
  have hb : (V-L)^2 ≥ L^2 := by nlinarith only [sq_nonneg V,mul_nonpos_of_nonneg_of_nonpos hV hl]
  linarith only [hr,hb,(sq_le_sq₀ (by positivity) (by linarith only [hf,hs])).mpr hf,
    (sq_le_sq₀ (by linarith only [hr',hk]) (by positivity)).mpr hg,sq_pos_of_pos hs]

end StarEstimate
end

section
namespace StarEstimate

variable {U V R L k A B : ℝ}

lemma narrow (hk : 0 < k) (hu : 0 ≤ U) (hv : 0 ≤ V)
    (ha : 2*A ≤ k) (hb : B < 0) (hc : A^2+B^2 = k^2) (hd : k^2 ≤ 2*(U*A+V*B)) :
    k ≤ U ∧ 3*V^2 ≤ (U-k)^2 ∧ 0 ≤ A := by
  have hh := mul_nonpos_of_nonneg_of_nonpos hv hb.le
  have hp : 0 ≤ A := by
    by_contra! he
    linarith only [hd,hh,mul_nonpos_of_nonneg_of_nonpos hu he.le,sq_pos_of_pos hk]
  have hl : 0 ≤ -2*V*B := by linarith only [hh]
  have ht : -2*V*B ≤ k*(U-k) := by linarith only [hd,mul_le_mul_of_nonneg_left ha hu]
  refine ⟨by nlinarith only [ht,hl,hk],?_,hp⟩
  have hq : 3*k^2 ≤ 4*B^2 := by
    linarith only [hc,(sq_le_sq₀ (by linarith only [hp]) hk.le).mpr ha]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hk)
  linarith only [mul_le_mul_of_nonneg_left hq (sq_nonneg V),
    (sq_le_sq₀ hl (hl.trans ht)).mpr ht]

lemma wide (hk : 0 < k) (hu : k ≤ U) (hv : 3*V^2 ≤ (U-k)^2)
    (hc : A^2+B^2 = k^2) (hd : k^2 ≤ 2*(U*A+V*B)) : -k ≤ 2*A := by
  by_contra! he
  have hp : 0 ≤ -2*A := by linarith only [hk,he]
  have hq : B^2 ≤ 3*A^2 := by
    linarith only [hc,(sq_le_sq₀ hk.le hp).mpr (show k ≤ -2*A by linarith only [he])]
  have ht : 3*V^2 ≤ U^2 := by
    nlinarith only [hv,sq_nonneg k,mul_le_mul_of_nonneg_left hu hk.le]
  have h : (V*B)^2 ≤ (U*A)^2 := by
    linarith only [mul_le_mul_of_nonneg_left hq (sq_nonneg V),
      mul_le_mul_of_nonneg_right ht (sq_nonneg A)]
  have hn : U*A < 0 := mul_neg_of_pos_of_neg (hk.trans_le hu) (by linarith)
  have hh : -U*A < V*B := by linarith only [hd,sq_pos_of_pos hk]
  linarith only [h,(sq_lt_sq₀ (by linarith only [hn]) (by linarith only [hn,hh])).mpr hh]

lemma other (hk : 0 < k) (ha : 2*A ≤ k) (hs : L*B ≤ 0)
    (ht : k*(k-A) ≤ R*(k-A)+L*B) :
    k ≤ R ∧ L^2*B^2 ≤ (R-k)^2*(k-A)^2 := by
  have h : 0 < k-A := by linarith
  have hp : -L*B ≤ (R-k)*(k-A) := by linarith only [ht]
  have hn : 0 ≤ -L*B := by linarith only [hs]
  refine ⟨?_,by linarith only [(sq_le_sq₀ hn (hn.trans hp)).mpr hp]⟩
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left (hn.trans hp) h)

lemma same (hk : 0 < k) (ha : 2*A ≤ k) (hs : L*B ≤ 0) (he : 0 ≤ A)
    (hc : A^2+B^2 = k^2) (ht : k*(k-A) ≤ R*(k-A)+L*B) :
    k ≤ R ∧ L^2 ≤ (R-k)^2 := by
  obtain ⟨h,h'⟩ := other hk ha hs ht
  have hh : (k-A)^2 ≤ B^2 := by
    nlinarith only [hc,mul_nonneg he (show 0 ≤ k-A by linarith)]
  refine ⟨h,le_of_mul_le_mul_right ?_ (sq_pos_of_pos (show 0 < k-A by linarith))⟩
  exact le_trans (mul_le_mul_of_nonneg_left hh (sq_nonneg L)) h'

lemma opp (hk : 0 < k) (ha : 2*A ≤ k) (hs : L*B ≤ 0) (he : -k ≤ 2*A)
    (hc : A^2+B^2 = k^2) (ht : k*(k-A) ≤ R*(k-A)+L*B) :
    k ≤ R ∧ L^2 ≤ 3*(R-k)^2 := by
  obtain ⟨h,h'⟩ := other hk ha hs ht
  have hh : (k-A)^2 ≤ 3*B^2 := by
    nlinarith only [hc,mul_nonneg (sub_nonneg.mpr he) (show 0 ≤ k-A by linarith)]
  refine ⟨h,le_of_mul_le_mul_right ?_ (sq_pos_of_pos (show 0 < k-A by linarith))⟩
  linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg L),h']

end StarEstimate
end

section
namespace StarEstimate

variable {a c z w x y : Pt} {δ s e : ℝ}

lemma side (he : e^2 = 1) (hw : dist z w = δ) (ha : dist z a = δ)
    (hδ : 0 < δ) (h : δ ≤ dist w a) (hx : dist z x = s) (hy : dist w y = s)
    (hxa : dist a x ≤ s) (hya : dist a y ≤ s) :
    2*along z w a ≤ δ^2 ∧
    (along z w a)^2+(e*turn z w a)^2 = (δ^2)^2 ∧
    (δ^2)^2 ≤ 2*(along z w x*along z w a + e*turn z w x*(e*turn z w a)) ∧
    δ^2*(δ^2-along z w a) ≤ along w z y*(δ^2-along z w a) + e*turn z w y*(e*turn z w a) := by
  have h₁ := along_eq z w a
  have h₂ := oriented_coords he z w a
  have h₃ := oriented_coords he z w x
  have h₄ := oriented_coords he w z y
  have h₅ := oriented_dist he z w a x
  have h₆ := oriented_dist he z w a y
  rw [hw,ha] at h₁ h₂
  rw [hw,hx] at h₃
  rw [dist_comm w z,hw,hy,turn_rev w z,mul_neg,neg_sq] at h₄
  rw [hw] at h₅ h₆
  have hr := along_rev z w y
  rw [hw] at hr
  rw [show along z w y = δ^2-along w z y by linarith only [hr]] at h₆
  refine ⟨by linarith only [h₁,(sq_le_sq₀ hδ.le dist_nonneg).mpr h],
    by linarith only [h₂],?_,?_⟩
  · linarith only [h₂,h₃,h₅,mul_le_mul_of_nonneg_left (sq_cap hxa) (sq_nonneg δ)]
  linarith only [h₂,h₄,h₆,mul_le_mul_of_nonneg_left (sq_cap hya) (sq_nonneg δ)]

lemma star (he : e^2 = 1) (hv : 0 ≤ e*turn z w x)
    (hm : e*turn z w a < 0) (hp : 0 < e*turn z w c)
    (hw : dist z w = δ) (ha : dist z a = δ) (hc : dist z c = δ)
    (hδ : 0 < δ) (ht : 8*δ < 3*s) (hwa : δ ≤ dist w a) (hwc : δ ≤ dist w c)
    (hx : dist z x = s) (hy : dist w y = s) (hwx : dist w x ≤ s)
    (hxa : dist a x ≤ s) (hya : dist a y ≤ s) (hxc : dist c x ≤ s) (hyc : dist c y ≤ s) :
    4*s < 3*dist x y := by
  have hk := sq_pos_of_pos hδ
  have h₁ := oriented_coords he z w x
  have h₂ := oriented_coords he w z y
  have h₃ := oriented_dist he z w x y
  rw [hw,hx,← mul_pow] at h₁
  rw [dist_comm w z,hw,hy,turn_rev w z,mul_neg,neg_sq,← mul_pow] at h₂
  have hr := along_rev z w y
  rw [hw] at hr
  rw [hw,show along z w y = δ^2-along w z y by linarith only [hr]] at h₃
  have hu : 0 ≤ along z w x := by
    have hh := along_eq z w x
    rw [hw,hx] at hh
    linarith only [hh,sq_cap hwx,hk]
  obtain ⟨ha₁,ha₂,ha₃,ha₄⟩ := side he hw ha hδ hwa hx hy hxa hya
  obtain ⟨hc₁,hc₂,hc₃,hc₄⟩ := side he hw hc hδ hwc hx hy hxc hyc
  obtain ⟨hu₁,hu₂,hu₃⟩ := narrow hk hu hv ha₁ hm ha₂ ha₃
  have hn := wide hk hu₁ hu₂ hc₂ hc₃
  have hf := far hk (by linarith only [mul_lt_mul_of_pos_left ht hδ] : 8*δ^2 < 3*(δ*s)) hv h₁ h₂ hu₁ hu₂
  have hres : (4*s)^2 < (3*dist x y)^2 := by
    apply lt_of_mul_lt_mul_left _ hk.le
    rcases le_total 0 (e*turn z w y) with h|h
    · obtain ⟨h₁',h₂'⟩ := same hk ha₁ (mul_nonpos_of_nonneg_of_nonpos h hm.le) hu₃ ha₂ ha₄
      linarith only [hf h₁' (Or.inl h₂'),h₃]
    obtain ⟨h₁',h₂'⟩ := opp hk hc₁ (mul_nonpos_of_nonpos_of_nonneg h hp.le) hn hc₂ hc₄
    linarith only [hf h₁' (Or.inr ⟨h,h₂'⟩),h₃]
  have hs : 0 < s := by linarith
  exact (sq_lt_sq₀ (by positivity) (by positivity)).mp hres

end StarEstimate
end

section
variable {X : Finset Pt} {D s δ : ℝ} {a b c z w : Pt}

section
lemma Top.no_star (T : Top X D s) (M : Minimal X δ) (hD : 3*D < 4*s) (hδ : 8*δ < 3*s)
    (hz : z ∈ rim X D s) (hw : w ∈ shell (rim X D s) z δ)
    (ha : a ∈ shell (rim X D s) z δ) (hc : c ∈ shell (rim X D s) z δ)
    (hwa : w ≠ a) (hwc : w ≠ c) (hside : turn z w a*turn z w c ≤ 0) : False := by
  obtain ⟨hw,hzw⟩ := mem_shell.mp hw
  obtain ⟨ha,hza⟩ := mem_shell.mp ha
  obtain ⟨hc,hzc⟩ := mem_shell.mp hc
  obtain ⟨_,x,hx,hzx⟩ := mem_active.mp (mem_rim.mp hz).2
  obtain ⟨_,y,hy,hwy⟩ := mem_active.mp (mem_rim.mp hw).2
  have hna := T.rim_held.general hz hw ha (ne_of_length hzw M.pos) (ne_of_length hza M.pos) hwa
  have hnc := T.rim_held.general hz hw hc (ne_of_length hzw M.pos) (ne_of_length hzc M.pos) hwc
  have hh := lt_of_le_of_ne hside (mul_ne_zero hna hnc)
  have e : ∃ e : ℝ, e^2 = 1 ∧ 0 ≤ e*turn z w x := by
    rcases le_total 0 (turn z w x) with h|h
    · exact ⟨1,by norm_num,by simpa⟩
    exact ⟨-1,by norm_num,by simpa⟩
  obtain ⟨e,he,ht⟩ := e
  have ht' : e*turn z w a*(e*turn z w c) < 0 := by
    rwa [mul_mul_mul_comm,← sq,he,one_mul]
  have hf : 3*dist x y < 4*s := by linarith only [T.bound _ hx _ hy,hD]
  have h₁ := M.le (rim_subset hw) (rim_subset ha) hwa
  have h₂ := M.le (rim_subset hw) (rim_subset hc) hwc
  have aux (u) (hu : u ∈ rim X D s) {v} (hv : v ∈ X) := T.rest_limit (rim_sub hu) hv
  rcases mul_neg_iff.mp ht' with ⟨h,h'⟩|⟨h,h'⟩
  · exact hf.not_ge (StarEstimate.star he ht h' h hzw hzc hza M.pos hδ h₂ h₁ hzx hwy
      (aux w hw hx) (aux c hc hx) (aux c hc hy) (aux a ha hx) (aux a ha hy)).le
  exact hf.not_ge (StarEstimate.star he ht h h' hzw hza hzc M.pos hδ h₁ h₂ hzx hwy
    (aux w hw hx) (aux a ha hx) (aux a ha hy) (aux c hc hx) (aux c hc hy)).le

lemma Top.star_degree (T : Top X D s) (M : Minimal X δ) (hD : 3*D < 4*s) (hδ : 8*δ < 3*s)
    (hz : z ∈ rim X D s) : (shell (rim X D s) z δ).card ≤ 2 := by
  by_contra! h
  obtain ⟨a,ha,b,hb,c,hc,hab,hac,hbc⟩ := choose_three h
  rcases angular_choice z a b c with h | h | h
  · exact T.no_star M hD hδ hz ha hb hc hab hac h
  · exact T.no_star M hD hδ hz hb ha hc hab.symm hbc h
  exact T.no_star M hD hδ hz hc ha hb hac.symm hbc.symm h

lemma Bridge.short_inner (G : Bridge X D s a b) (M : Minimal X δ) :
    distMult (rim X D s) δ ≤ (rim X D s).card := by
  have := cap_mult M.pos (fun _ hz => G.star_degree M G.range ((G.smallest M).tiny G.range) hz)
  omega

lemma Bridge.full_rest (G : Bridge X D s a b) (M : Minimal X δ)
    (h : rest X D = rim X D s) : 0 < distMult (active X D) δ := by
  have hh := M.many G.toTop
  have he : distMult X δ = distMult (active X D) δ + distMult (rest X D) δ +
      betweenCount (active X D) (rest X D) δ := split_mult active_sub M.pos
  have ht := G.short_inner M
  rw [← h] at ht
  have := card_rest X D
  have := (G.smallest M).outer_count
  omega

theorem Bridge.exact_five (G : Bridge X D s a b) :
    (rim X D s).card + 5 = X.card := by
  have h := G.five
  by_contra hn
  have := G.endpoints
  have := card_rest X D
  have : (rim X D s).card ≤ (rest X D).card := card_le_card rim_sub
  have he : rim X D s = rest X D := eq_of_subset_of_card_le rim_sub (by omega)
  obtain ⟨δ,M⟩ := G.minimal
  have := G.short_five M (G.full_rest M he.symm)
  omega
end
end

section
variable {X S W : Finset Pt} {D s δ : ℝ} {a b x y z : Pt}

section
lemma between_sharp {k : ℕ} (h : ∀ a ∈ S, (shell W a s).card ≤ k)
    (he : S.card*k ≤ betweenCount S W s) (ha : a ∈ S) : (shell W a s).card = k := by
  apply le_antisymm (h a ha)
  by_contra! hh
  have ht := sum_lt_sum (s := S) (g := fun _ => k) h ⟨a,ha,hh⟩
  rw [sum_const,smul_eq_mul] at ht
  exact ht.not_ge he

lemma Top.inner_sum (T : Top X D s) :
    distMult X s = distMult (active X D) s + distMult (innerEnds X D s) s +
      betweenCount (singleEnd X D s) (centers X D s) s +
      betweenCount (centers X D s) (innerEnds X D s) s := by
  rw [T.split_s,between_comm,between_sum _ _ (innerEnds X D s) s inner_sub,
    between_comm (innerEnds X D s),← active_eq (rest X D) s,← add_assoc]
  rfl

namespace Bridge
variable (G : Bridge X D s a b)
include G

lemma sharp :
    distMult X s = X.card + 1 ∧
    distMult (active X D) s = 1 ∧
    distMult (innerEnds X D s) s + 1 = (innerEnds X D s).card ∧
    (centers X D s).card = 4 ∧
    betweenCount (centers X D s) (innerEnds X D s) s = 4 ∧
    (heavy (singleEnd X D s) (centers X D s) s).card = 2 ∧
    betweenCount (singleEnd X D s) (centers X D s) s = (singleEnd X D s).card+2 := by
  have h₁ := G.inner_sum
  have h₂ := G.forest Subset.rfl G.active_edge
  have h₃ := two_between (fun _ hz => G.single_two hz)
  have h₄ : (singleEnd X D s).card + (innerEnds X D s).card = (rim X D s).card :=
    card_sdiff_add_card_eq_card inner_sub
  have := G.exact_five
  have := G.four_centers
  have := G.few
  have := G.single_heavy
  have := G.inside
  have := G.many
  omega

lemma center_r (ha : x ∈ centers X D s) : ∃ y ∈ innerEnds X D s, dist x y = s := by
  have h := between_sharp (fun _ hz => G.inner_one (centers_sub hz))
    (by rw [G.sharp.2.2.2.1,G.sharp.2.2.2.2.1]) ha
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (shell (innerEnds X D s) x s).card by omega)
  exact ⟨y,mem_shell.mp hy⟩

lemma filled_fan : ∃ z ∈ singleEnd X D s, fullFan X D s z a := by
  let H := heavy (singleEnd X D s) (centers X D s) s
  have hc : 1 < H.card := by rw [show H.card = 2 from G.sharp.2.2.2.2.2.1]; decide
  obtain ⟨u,hu,v,hv,huv⟩ := one_lt_card.mp hc
  by_contra! h
  have both (x) (hx : x ∈ H) : fullFan X D s x b := by
    obtain ⟨p,hp,hf⟩ := G.single_full hx
    rcases mem_insert.mp hp with rfl|hp
    · exact (h x (heavy_sub hx) hf).elim
    rwa [← mem_singleton.mp hp]
  exact huv (G.full_unique (rim_sub (single_sub (heavy_sub hu)))
    (rim_sub (single_sub (heavy_sub hv))) (both _ hu) (both _ hv))

lemma fan_data : ∃ z ∈ singleEnd X D s, ∃ p ∈ centers X D s,
    b ∈ centers X D s ∧ b ≠ p ∧ dist a p = D ∧ dist z b = s ∧ dist z p = s ∧
    visible X a D = {b,p} := by
  obtain ⟨z,hz,hf⟩ := G.filled_fan
  have hb := G.visible_b
  rw [← hf.2] at hb
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < ((shell (centers X D s) z s).erase b).card by
    rw [card_erase_of_mem hb,hf.1]; decide)
  obtain ⟨hn,hp⟩ := mem_erase.mp hp
  have hv := hp
  rw [hf.2] at hv
  refine ⟨z,hz,p,shell_sub hp,shell_sub hb,hn.symm,(mem_shell.mp (visible_sub hv)).2,
    (mem_shell.mp hb).2,(mem_shell.mp hp).2,?_⟩
  rw [← hf.2]
  exact (eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨hb,singleton_subset_iff.mpr hp⟩)
    (by rw [card_pair hn.symm,hf.1])).symm

lemma center_b : b ∈ centers X D s := by
  obtain ⟨_,_,_,_,hb,_⟩ := G.fan_data
  exact hb

lemma center_a : a ∈ centers X D s := G.swap.center_b

end Bridge
end
end

section
variable {X : Finset Pt} {D s δ : ℝ} {a x z u : Pt}

section
lemma translated_lens {U V R L : ℝ} (hs : 0 < s)
    (hu : Real.sqrt 3/2*s + δ ≤ U) (hv : 2*|V| ≤ s)
    (hr : 2*R < 2*δ) (hl : (δ-R)^2 + L^2 = s^2) :
    s^2 < (U-R)^2 + (V-L)^2 := by
  have hp : 0 < δ-R := by linarith
  have hh : s ≤ δ-R + |L| := by
    have h' := mul_nonneg hp.le (abs_nonneg L)
    nlinarith only [hl,sq_abs L,h',hs,abs_nonneg L,hp]
  have ht : s/2 - (δ-R) ≤ |V-L| := by
    have h : |L| ≤ |V| + |V-L| := by
      rw [abs_sub_comm V L,add_comm]
      simpa using abs_add_le (L-V) V
    linarith only [hh,h,hv]
  have hb : (s/2)^2 - s*(δ-R) ≤ (V-L)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left ht hs.le,sq_abs (V-L),sq_nonneg (s/2-|V-L|)]
  have hh' := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have hh'' : 1 < Real.sqrt 3 := by nlinarith only [hh',Real.sqrt_nonneg 3]
  have hx : Real.sqrt 3/2*s + (δ-R) ≤ U-R := by linarith
  have hpos : 0 ≤ Real.sqrt 3/2*s + (δ-R) := by positivity
  linarith only [hb,(sq_le_sq₀ hpos (hpos.trans hx)).mpr hx,
    mul_lt_mul_of_pos_right hh'' (mul_pos hs hp),congrArg (fun t => t*s^2) hh',sq_nonneg (δ-R)]

lemma SmallGap.base_cone (H : SmallGap X D s δ)
    (ha : dist x a = D) (hz : dist x z = δ) (hza : dist z a ≤ s) :
    Real.sqrt 3/2*s + δ ≤ along x z a / δ ∧ 2*|turn x z a / δ| ≤ s := by
  have hp := H.toMinimal.pos
  have he := along_eq x z a
  have hh := coords x z a
  rw [hz,ha] at he hh
  have hu : D^2-s^2+δ^2 ≤ 2 * along x z a := by linarith only [he,sq_cap hza]
  refine ⟨(le_div_iff₀ hp).mpr (by linarith only [hu,H.small]),?_⟩
  have hn : 0 ≤ D^2-s^2+δ^2 := by
    linarith only [(sq_lt_sq₀ H.positive.le H.toBad.pos.le).mpr H.gap,sq_nonneg δ]
  apply (sq_le_sq₀ (by positivity) H.positive.le).mp
  rw [mul_pow,sq_abs,div_pow,← mul_div_assoc]
  apply (div_le_iff₀ (sq_pos_of_pos hp)).mpr
  linarith only [hh,(sq_le_sq₀ hn (hn.trans hu)).mpr hu,H.zone]

lemma SmallGap.inherit_edge (H : SmallGap X D s δ)
    (ha : dist x a = D) (hz : dist x z = δ) (hza : dist z a ≤ s) (hu : dist z u = s)
    (hxu : dist x u ≤ s) (hau : dist a u ≤ s) : False := by
  let U := along x z a / δ
  let V := turn x z a / δ
  let R := along x z u / δ
  let L := turn x z u / δ
  have hp := H.toMinimal.pos
  have hh := along_eq x z u
  rw [hz,hu] at hh
  have hr : 2*R < 2*δ := by
    unfold R
    rw [← mul_div_assoc,div_lt_iff₀ hp]
    linarith only [hh,sq_cap hxu,sq_pos_of_pos hp]
  have metric (v w) : (along x z v / δ-along x z w / δ)^2 +
      (turn x z v / δ-turn x z w / δ)^2 = dist v w^2 := by
    rw [← sub_div,← sub_div,div_pow,div_pow,← add_div,coords_dist,hz]
    field_simp
  have hl := metric z u
  rw [along_last,turn_last,hz,hu,zero_div,zero_sub,neg_sq,sq δ,mul_div_cancel_right₀ _ hp.ne'] at hl
  have hc := H.base_cone ha hz hza
  have ht := translated_lens H.positive hc.1 hc.2 hr hl
  rw [metric a u] at ht
  exact ht.not_ge (sq_cap hau)

lemma SmallGap.avoid_inner (H : SmallGap X D s δ)
    (hx : x ∈ active X D) (hz : z ∈ innerEnds X D s) (h : dist x z = δ) : False := by
  obtain ⟨hx,a,ha,hxa⟩ := mem_active.mp hx
  obtain ⟨hz,u,hu,hzu⟩ := mem_active.mp hz
  exact H.inherit_edge hxa h (H.rest_limit hz ha) hzu
    ((dist_comm _ _).trans_le (H.rest_limit hu hx)) ((dist_comm _ _).trans_le (H.rest_limit hu ha))
end
end

section
variable {X : Finset Pt} {D s δ : ℝ} {a b x y z : Pt}

section
lemma mult_pair_le (x y : Pt) (δ : ℝ) : distMult {x,y} δ ≤ 1 := by
  have hi : distMult {x,y} δ ≤ (({x,y} : Finset Pt).powersetCard 2).card :=
    card_le_card (filter_subset _ _)
  by_cases h : x = y
  · simpa [card_powersetCard,h] using hi.trans (by simp [card_powersetCard,h])
  simpa [card_powersetCard,card_pair h] using hi

namespace Bridge

variable (G : Bridge X D s a b)
include G

lemma vcap : (active X D).card ≤ 5 := by
  have := card_rest X D
  have := G.exact_five
  have : (rim X D s).card ≤ (rest X D).card := card_le_card rim_sub
  omega

lemma vtable (hx : x ∈ active X D) (hy : y ∈ active X D)
    (hax : dist a x = D) (hay : dist a y = D) (hbx : b ≠ x) (hby : b ≠ y)
    (hne : x ≠ y) {q} (hq : q ∈ X) (hbq : dist b q = D) (haq : a ≠ q) :
    active X D = {a,b,q,x,y} := by
  have hq' := mem_pin' G.hb hq hbq
  have h₁ := ne_of_length hax G.pos
  have h₂ := ne_of_length hay G.pos
  have h₃ := ne_of_length hbq G.pos
  have hxq : q ≠ x := fun h => G.no_triangle G.ha G.hb (active_sub hx) G.ab hax (h ▸ hbq)
  have hyq : q ≠ y := fun h => G.no_triangle G.ha G.hb (active_sub hy) G.ab hay (h ▸ hbq)
  symm
  apply eq_of_subset_of_card_le
  · simp [insert_subset_iff,G.va,G.vb,hx,hy,hq']
  simpa [G.ne,h₁,h₂,haq,hbx,hby,h₃,hne,hxq,hyq] using G.vcap

lemma short_pair (M : Minimal X δ) (hx : x ∈ active X D) (hy : y ∈ active X D)
    (hax : dist a x = D) (hay : dist a y = D) (hbx : b ≠ x) (hby : b ≠ y)
    (hne : x ≠ y) : distMult (active X D) δ ≤ 1 := by
  obtain ⟨q,hq,hbq,haq⟩ := G.right
  have he := G.vtable hx hy hax hay hbx hby hne hq hbq haq
  have hq' := mem_pin' G.hb hq hbq
  have ht (v) (hv : v ∈ active X D) (h : dist b v = D) (hn : a ≠ v) : v = q := by
    rw [he] at hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with k|k|k|k|k
    · exact (hn k.symm).elim
    · exact ((ne_of_length h G.pos) k.symm).elim
    · exact k
    · exact (G.no_triangle G.ha G.hb (active_sub hx) G.ab hax (k ▸ h)).elim
    exact (G.no_triangle G.ha G.hb (active_sub hy) G.ab hay (k ▸ h)).elim
  have hsub : active (active X D) δ ⊆ ({x,y} : Finset Pt) := by
    intro v hv
    obtain ⟨hv,w,hw,hvw⟩ := mem_active.mp hv
    rcases G.short_leaves M hv hw hvw with ⟨h,_,hn,_⟩|⟨h,h',hn,hn'⟩
    · rw [he] at hv
      simp only [mem_insert,mem_singleton] at hv ⊢
      rcases hv with k|k|k|k
      · exact ((ne_of_length h G.pos) k.symm).elim
      · exact (hn k.symm).elim
      · exact (G.no_triangle G.ha G.hb hq G.ab (k ▸ h) hbq).elim
      exact k
    exact ((ne_of_length hvw M.pos) ((ht v hv h hn).trans (ht w hw h' hn').symm)).elim
  rw [← active_eq]
  have hh : distMult (active (active X D) δ) δ ≤ distMult {x,y} δ :=
    card_le_card (filter_subset_filter _ (powersetCard_mono hsub))
  exact hh.trans (mult_pair_le _ _ _)

lemma short_outer (M : Minimal X δ) : distMult (active X D) δ ≤ 1 := by
  by_cases h : 0 < distMult (active X D) δ
  · obtain ⟨x,hx,y,hy,hxy⟩ := mult_pick h
    rcases G.short_leaves M hx hy hxy with ⟨h₁,h₂,h₃,h₄⟩|⟨h₁,h₂,h₃,h₄⟩
    · exact G.short_pair M hx hy h₁ h₂ h₃ h₄ (ne_of_length hxy M.pos)
    exact G.swap.short_pair M hx hy h₁ h₂ h₃ h₄ (ne_of_length hxy M.pos)
  omega

lemma regular (M : Minimal X δ) (h : rest X D = rim X D s) :
    distMult (rim X D s) δ = (rim X D s).card ∧
    betweenCount (active X D) (rest X D) δ = (active X D).card := by
  have he : distMult X δ = distMult (active X D) δ + distMult (rest X D) δ +
      betweenCount (active X D) (rest X D) δ := split_mult active_sub M.pos
  have ht := G.short_inner M
  rw [← h] at ht ⊢
  have := card_rest X D
  have := (G.smallest M).outer_count
  have := G.short_outer M
  have := M.many G.toTop
  omega

lemma regular_short (M : Minimal X δ) (h : rest X D = rim X D s) (hx : x ∈ rim X D s) :
    (shell (rim X D s) x δ).card = 2 := by
  refine between_sharp (fun _ hz => G.star_degree M G.range ((G.smallest M).tiny G.range) hz) ?_ hx
  rw [← links_card,links_twice _ M.pos,(G.regular M h).1,mul_comm]

lemma regular_neighbor (M : Minimal X δ) (h : rest X D = rim X D s) (hx : x ∈ active X D) :
    ∃ z ∈ singleEnd X D s, dist x z = δ := by
  have hh := between_sharp (fun _ hz => (G.smallest M).one hz)
    (by rw [(G.regular M h).2,mul_one]) hx
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (shell (rest X D) x δ).card by omega)
  obtain ⟨hz,hxz⟩ := mem_shell.mp hz
  exact ⟨z,mem_sdiff.mpr ⟨h ▸ hz,fun e => (G.smallest M).avoid_inner hx e hxz⟩,hxz⟩

end Bridge
end
end

section
variable {X : Finset Pt} {D s δ : ℝ} {a b p x y z : Pt}

section
lemma diam_side (hp : b ≠ p) (hz : a ≠ z)
    (hb : dist a b = D) (ha : dist a p = D) (hzb : dist z b = s) (hzp : dist z p = s) :
    along a z b = along a z p ∧ turn a z b = -turn a z p := by
  have e := along_eq a z b
  have f := along_eq a z p
  rw [hb,hzb] at e
  rw [ha,hzp] at f
  have he : along a z b = along a z p := by linarith only [e,f]
  have h := coords a z b
  have k := coords a z p
  rw [hb,he] at h
  rw [ha] at k
  exact ⟨he,(sq_eq_sq_iff_eq_or_eq_neg.mp (show turn a z b^2 = turn a z p^2 by
    linarith only [h,k])).resolve_left (fun h => hp (coord_inj hz he h))⟩

lemma closest_corner (hs : 0 < s) (hD : s < D) (hp : b ≠ p) (hz : a ≠ z)
    (hb : dist a b = D) (ha : dist a p = D) (hzb : dist z b = s) (hzp : dist z p = s)
    (hbc : dist b p ≤ s) (hax : dist a z ≤ s)
    (hxb : dist x b ≤ s) (hxp : dist x p ≤ s) (h : dist a x ≤ dist a z) : z = x := by
  obtain ⟨he,hf⟩ := diam_side hp hz hb ha hzb hzp
  have hg := corner_gap hs hD hp hz hb ha hzb hzp hbc hax
  have hh := along_eq a z b
  rw [hb,hzb] at hh
  have hi : dist a z^2 ≤ along a z p := by
    linarith only [hg,he,hh,show 0 ≤ Real.sqrt 3*s*dist a z by positivity]
  have hj := along_eq a z x
  have hk : along a z x ≤ dist a z^2 := by linarith only [hj,sq_cap h,sq_nonneg (dist z x)]
  have h₁ := coords_dist a z x b
  have h₂ := coords_dist a z x p
  have h₃ := coords_dist a z z p
  have h₄ := coords_dist a z z x
  rw [he,hf] at h₁
  rw [along_last,turn_last,hzp] at h₃
  rw [along_last,turn_last] at h₄
  have sub : dist a z^2 * dist z x^2 ≤ 0 := by
    linarith only [h₁,h₂,h₃,h₄,mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr hk),
      mul_le_mul_of_nonneg_left (sq_cap hxb) (sq_nonneg (dist a z)),
      mul_le_mul_of_nonneg_left (sq_cap hxp) (sq_nonneg (dist a z))]
  by_contra hn
  exact sub.not_gt (mul_pos (sq_pos_of_pos (dist_pos.mpr hz)) (sq_pos_of_pos (dist_pos.mpr hn)))

namespace Bridge
variable (G : Bridge X D s a b)
include G

lemma nearest_left (M : Minimal X δ) (h : rest X D = rim X D s)
    (hp : p ∈ X) (hap : dist a p = D) (hbp : b ≠ p) (hz : z ∈ rest X D)
    (hzb : dist z b = s) (hzp : dist z p = s) : dist a z = δ := by
  obtain ⟨u,hu,hau⟩ := G.regular_neighbor M h G.va
  have hn := active_ne_rest G.va hz
  have hu' := rim_sub (single_sub hu)
  have hh := closest_corner G.positive G.gap hbp hn G.ab hap hzb hzp (G.other hp hap)
    ((dist_comm _ _).trans_le (G.rest_limit hz G.ha))
    (G.rest_limit hu' G.hb) (G.rest_limit hu' hp)
    (hau.trans_le (M.le G.ha (rest_sub hz) hn))
  rwa [hh]

lemma nearest_data (M : Minimal X δ) (h : rest X D = rim X D s) :
    ∃ p ∈ active X D, b ≠ p ∧ dist a p = D ∧
      (D^2-s^2-δ^2)^2 = (4*s^2-dist b p^2)*δ^2 ∧
      ∀ x ∈ X, dist a x = D → dist b x ≤ dist b p := by
  obtain ⟨z,hz,p,hp,_,hn,hap,hzb,hzp,_⟩ := G.fan_data
  have hz' := rim_sub (single_sub hz)
  have hp' := active_sub (centers_sub hp)
  have hh := G.nearest_left M h hp' hap hn hz' hzb hzp
  have he := corner_sq hn (active_ne_rest G.va hz') G.ab hap hzb hzp
  rw [hh] at he
  refine ⟨p,centers_sub hp,hn,hap,he,?_⟩
  intro v hv hav
  have hc := cone_sq hh G.ab hav
  have hb := along_eq a z b
  have hy := along_eq a z v
  rw [hh,G.ab,hzb] at hb
  rw [hh,hav] at hy
  have hl : D^2-s^2+δ^2 ≤ along a z b + along a z v := by
    linarith only [hb,hy,sq_cap (G.rest_limit hz' hv)]
  have hk : 0 ≤ D^2-s^2+δ^2 := by
    linarith only [sq_nonneg δ,(sq_lt_sq₀ G.positive.le G.pos.le).mpr G.gap]
  apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos M.pos)
  linarith only [he,hc,(sq_le_sq₀ hk (hk.trans hl)).mpr hl]

end Bridge
end
end

section

structure Twin (X : Finset Pt) (D s δ : ℝ) (a b p r q : Pt) : Prop extends Bridge X D s a b where
  minD : Minimal X δ
  full : rest X D = rim X D s
  vp : p ∈ active X D
  vr : r ∈ active X D
  vq : q ∈ active X D
  bp : b ≠ p
  br : b ≠ r
  aq : a ≠ q
  ap : dist a p = D
  ar : dist a r = D
  bq : dist b q = D
  pr : dist p r = δ
  span : dist b p = dist a q
  extreme : dist b r ≤ dist b p
  corner : (D^2-s^2-δ^2)^2 = (4*s^2-dist b p^2)*δ^2

variable {X : Finset Pt} {D s δ : ℝ} {a b p r q x y : Pt}

lemma Bridge.twins (G : Bridge X D s a b) (M : Minimal X δ) (h : rest X D = rim X D s)
    (hx : x ∈ active X D) (hy : y ∈ active X D) (hax : dist a x = D) (hay : dist a y = D)
    (hbx : b ≠ x) (hby : b ≠ y) (he : dist x y = δ) : ∃ p r q, Twin X D s δ a b p r q := by
  obtain ⟨p,hp,hbp,hap,hh,hl⟩ := G.nearest_data M h
  obtain ⟨q,hq,haq,hbq,hk,_⟩ := G.swap.nearest_data M h
  have heq : dist b p = dist a q := by
    have hq' : dist b p ^ 2 = dist a q ^ 2 := by
      apply mul_right_cancel₀ (sq_pos_of_pos M.pos).ne'
      linarith only [hh,hk]
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp hq'
  have ht := hp
  rw [G.vtable hx hy hax hay hbx hby (ne_of_length he M.pos) (active_sub hq) hbq haq] at ht
  simp only [mem_insert,mem_singleton] at ht
  rcases ht with k|k|k|k|k
  · exact ((ne_of_length hap G.pos) k.symm).elim
  · exact (hbp k.symm).elim
  · exact (G.no_triangle G.ha G.hb (active_sub hq) G.ab (k ▸ hap) hbq).elim
  · subst p
    exact ⟨x,y,q,G,M,h,hx,hy,hq,hbx,hby,haq,hax,hay,hbq,he,heq,hl y (active_sub hy) hay,hh⟩
  subst p
  exact ⟨y,x,q,G,M,h,hy,hx,hq,hby,hbx,haq,hay,hax,hbq,(dist_comm _ _).trans he,heq,
    hl x (active_sub hx) hax,hh⟩

lemma Bridge.orientation (G : Bridge X D s a b) (h : rest X D = rim X D s) :
    ∃ δ p r q, Twin X D s δ a b p r q ∨ Twin X D s δ b a p r q := by
  obtain ⟨δ,M⟩ := G.minimal
  obtain ⟨x,hx,y,hy,hxy⟩ := mult_pick (G.full_rest M h)
  rcases G.short_leaves M hx hy hxy with ⟨h₁,h₂,h₃,h₄⟩|⟨h₁,h₂,h₃,h₄⟩
  · obtain ⟨p,r,q,T⟩ := G.twins M h hx hy h₁ h₂ h₃ h₄ hxy
    exact ⟨δ,p,r,q,Or.inl T⟩
  obtain ⟨p,r,q,T⟩ := G.swap.twins M h hx hy h₁ h₂ h₃ h₄ hxy
  exact ⟨δ,p,r,q,Or.inr T⟩

namespace Twin
variable (T : Twin X D s δ a b p r q)
include T

lemma roster : active X D = {a,b,q,p,r} :=
  T.vtable T.vp T.vr T.ap T.ar T.bp T.br (ne_of_length T.pr T.minD.pos)
    (active_sub T.vq) T.bq T.aq

lemma gap_est : SmallGap X D s δ := T.smallest T.minD

lemma tiny : 8*δ < 3*s := T.gap_est.tiny T.range

lemma inside (hx : x ∈ active X D) (hy : y ∈ active X D) (h : dist x y = s) :
    x = p ∨ x = r ∨ x = q := by
  obtain ⟨u,hu,v,hv,huv⟩ := T.edge
  have hs := mem_shell.mpr ⟨hy,h⟩
  rw [T.roster] at hx
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with k|k|k|k|k
  · subst x
    exact (notMem_empty _ ((card_eq_zero.mp (T.inner_zero hu hv huv)) ▸ hs)).elim
  · subst x
    exact (notMem_empty _ ((card_eq_zero.mp (T.swap.inner_zero hu hv huv)) ▸ hs)).elim
  · exact Or.inr (Or.inr k)
  · exact Or.inl k
  exact Or.inr (Or.inl k)

lemma last : dist p q = s ∨ dist r q = s := by
  obtain ⟨x,hx,y,hy,hxy⟩ := mult_pick (show 0 < distMult (active X D) s by rw [T.sharp.2.1];decide)
  have ht : δ < s := by linarith only [T.tiny,T.positive]
  have hn := ne_of_length hxy T.positive
  have h₁ := T.inside hx hy hxy
  have h₂ := T.inside hy hx ((dist_comm _ _).trans hxy)
  rcases h₁ with rfl|rfl|rfl <;> rcases h₂ with rfl|rfl|rfl <;>
    first | exact (hn rfl).elim | exact Or.inl hxy | exact Or.inr hxy |
      exact Or.inl ((dist_comm _ _).trans hxy) | exact Or.inr ((dist_comm _ _).trans hxy) |
      exact (ht.ne (T.pr.symm.trans hxy)).elim |
      exact (ht.ne (T.pr.symm.trans ((dist_comm _ _).trans hxy))).elim

end Twin
end

section
variable {X : Finset Pt} {D s δ h j : ℝ} {a b p r q : Pt}

section
lemma chord_square (hs : 0 < s) (hD : s < D) (hd : 3*D < 4*s)
    (ht : 8*δ < 3*s) (hp : 0 < δ) (hw : 0 ≤ h) (hh : h ≤ s) (hj : h ≤ j+δ) (hj' : 0 ≤ j)
    (he : s^2*D^2 ≤ (D^2-h^2)^2 + D^2*δ^2 + (D^2-h^2)*(h^2-j^2)) :
    h^2+δ^2 < s^2 := by
  by_contra! hn
  have hpos := hs.trans hD
  have hl := (sq_lt_sq₀ (by positivity) (by positivity)).mpr hd
  have ht' := (sq_lt_sq₀ (by positivity) (by positivity)).mpr ht
  have h₀ : 0 ≤ D^2-h^2 := by
    linarith only [(sq_le_sq₀ hw hpos.le).mpr (hh.trans hD.le)]
  have h₁ : D^2-h^2 ≤ 13/25*D^2 := by linarith only [hl,hn,ht',sq_nonneg s]
  have h₂ : h^2-j^2 ≤ 5/8*s^2 := by
    have hm : (h-δ)^2 ≤ j^2 ∨ h ≤ δ := by
      rcases le_total h δ with h'|h'
      · exact Or.inr h'
      exact Or.inl ((sq_le_sq₀ (sub_nonneg.mpr h') hj').mpr (by linarith only [hj]))
    rcases hm with e|e
    · nlinarith only [e,mul_le_mul_of_nonneg_left hh hp.le,
        mul_nonneg (show 0 ≤ 3*s-8*δ by linarith) (show 0 ≤ 13*s-8*δ by linarith),sq_nonneg s]
    linarith only [ht',sq_nonneg j,(sq_le_sq₀ (by assumption) hp.le).mpr e,sq_nonneg s]
  have h₃ : (D^2-h^2)^2 ≤ (13/25*D^2)^2 := (sq_le_sq₀ h₀ (h₀.trans h₁)).mpr h₁
  have h₄ := mul_le_mul_of_nonneg_left h₂ h₀
  have h₅ := mul_le_mul_of_nonneg_right h₁ (sq_nonneg s)
  linarith only [h₃,h₄,h₅,he,mul_lt_mul_of_pos_right hl (sq_pos_of_pos hpos),
    mul_lt_mul_of_pos_right ht' (sq_pos_of_pos hpos),
    mul_pos (sq_pos_of_pos hs) (sq_pos_of_pos hpos)]

namespace Twin
variable (T : Twin X D s δ a b p r q)
include T

lemma heights :
    along a b p = D^2-dist b p^2/2 ∧
    along a b q = dist b p^2/2 ∧
    along a b r = D^2-dist b r^2/2 ∧
    turn a b p = turn a b q := by
  have e := along_eq a b p
  have f := along_eq a b q
  have g := along_eq a b r
  rw [T.ab,T.ap] at e
  rw [T.ab,← T.span,T.bq] at f
  rw [T.ab,T.ar] at g
  have hu : along a b p = D^2-dist b p^2/2 := by linarith only [e]
  have hv : along a b q = dist b p^2/2 := by linarith only [f]
  refine ⟨hu,hv,by linarith only [g],?_⟩
  have h₁ := coords a b p
  have h₂ := coords a b q
  have h₃ := coords_dist a b p q
  rw [T.ab,T.ap,hu] at h₁
  rw [T.ab,← T.span,hv] at h₂
  rw [T.ab,hu,hv] at h₃
  refine (sq_eq_sq_iff_eq_or_eq_neg.mp (show turn a b p^2 = turn a b q^2 by
    linarith only [h₁,h₂])).resolve_right ?_
  intro h
  rw [h] at h₃
  have hi := T.bound _ (active_sub T.vp) _ (active_sub T.vq)
  linarith only [h₂,h₃,mul_le_mul_of_nonneg_left (sq_cap hi) (sq_nonneg D),
    mul_pos (sq_pos_of_pos T.pos) (sq_pos_of_pos (dist_pos.mpr T.bp))]

lemma small_base : dist b p ^ 2 + δ^2 < s^2 := by
  have hl := T.other (active_sub T.vp) T.ap
  apply chord_square T.positive T.gap T.range T.tiny T.minD.pos dist_nonneg hl
    (j := dist b r) (by linarith only [dist_triangle b r p,dist_comm r p,T.pr]) dist_nonneg
  obtain ⟨hu,hv,hw,h⟩ := T.heights
  have h₁ := coords_dist a b p q
  have h₂ := coords_dist a b r q
  have h₃ := coords_dist a b p r
  rw [T.ab,hu,hv,h] at h₁
  rw [T.ab,hw,hv] at h₂
  rw [T.ab,hu,hw,h,T.pr] at h₃
  rcases T.last with ht|ht
  · rw [ht] at h₁
    have hk := sub_nonneg.mpr (sq_cap (hl.trans T.gap.le))
    have hm := sub_nonneg.mpr (sq_cap T.extreme)
    linarith only [h₁,mul_nonneg hk hm,mul_nonneg (sq_nonneg D) (sq_nonneg δ)]
  rw [ht] at h₂
  linarith only [h₂,h₃]

end Twin
end
end

section
variable {X : Finset Pt} {D s δ h : ℝ} {a b x z u p q r : Pt}

section
lemma small_chord (hs : 0 < s) (hD : s < D) (hδ : 0 < δ)
    (he : (D^2-s^2-δ^2)^2 = (4*s^2-h^2)*δ^2)
    (haz : dist a z = δ) (hx : dist a x = D) (hu : dist a u = D)
    (hzx : dist z x ≤ s) (hzu : dist z u ≤ s) : dist x u ^ 2 ≤ h^2 := by
  have hc := cone_sq haz hx hu
  have hb := along_eq a z x
  have hy := along_eq a z u
  rw [haz,hx] at hb
  rw [haz,hu] at hy
  have hl : D^2-s^2+δ^2 ≤ along a z x + along a z u := by
    linarith only [hb,hy,sq_cap hzx,sq_cap hzu]
  have hk : 0 ≤ D^2-s^2+δ^2 := by
    linarith only [sq_nonneg δ,(sq_lt_sq₀ hs.le (hs.trans hD).le).mpr hD]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hδ)
  linarith only [he,hc,(sq_le_sq₀ hk (hk.trans hl)).mpr hl]

lemma SmallGap.no_far_neighbor (H : SmallGap X D s δ)
    (he : (D^2-s^2-δ^2)^2 = (4*s^2-h^2)*δ^2)
    (hh : h^2 + δ^2 < s^2) (hxa : dist x a = D) (hxz : dist x z = δ)
    (hza : dist z a ≤ s) (hau : dist a u = D)
    (hxu : dist x u^2 ≤ h^2) (hzu : dist z u = s) : False := by
  have h₁ := along_eq x z a
  have h₂ := along_eq x z u
  have h₃ := along_eq x a u
  have h₄ := coords x z a
  have h₅ := coords x z u
  have h₆ := coord_dot x z a u
  rw [hxa,hxz] at h₁ h₄
  rw [hxz,hzu] at h₂
  rw [hxa,hau] at h₃
  rw [hxz] at h₅ h₆
  have hl : D^2-s^2+δ^2 ≤ 2*along x z a := by linarith only [h₁,sq_cap hza]
  have hk : δ^2 ≤ D^2-s^2 := by
    have hp := H.toMinimal.pos
    have hs := H.positive
    linarith only [H.linear,show 0 ≤ 173/100*s*δ by positivity]
  have hm : 0 ≤ D^2-s^2+δ^2 := by linarith only [hk,sq_nonneg δ]
  have ht : 4*turn x z a ^ 2 ≤ δ^2*h^2 := by
    linarith only [he,h₄,(sq_le_sq₀ hm (hm.trans hl)).mpr hl]
  have ht' : turn x z u ^ 2 ≤ δ^2*h^2 := by
    linarith only [h₅,mul_le_mul_of_nonneg_left hxu (sq_nonneg δ),sq_nonneg (along x z u)]
  have eps : 2*turn x z a * turn x z u ≤ δ^2*h^2 := by
    linarith only [ht,ht',sq_nonneg (2*turn x z a-turn x z u)]
  have hn : along x z u < 0 := by linarith only [h₂,hxu,hh]
  have ho : δ^2 ≤ along x z a := by linarith only [hk,hl]
  linarith only [h₆,eps,congrArg (fun w => δ^2*w) h₂,congrArg (fun w => δ^2*w) h₃,
    mul_lt_mul_of_pos_left hh (sq_pos_of_pos H.toMinimal.pos),mul_le_mul_of_nonpos_right ho hn.le]

namespace Twin
variable (T : Twin X D s δ a b p r q)
include T

lemma touch (hx : x ∈ X) (hax : dist a x = D) (hbx : b ≠ x)
    (hz : z ∈ rim X D s) (hxz : dist x z = δ) : dist a z = s := by
  obtain ⟨_,u,hu,hzu⟩ := mem_active.mp (mem_rim.mp hz).2
  have hza := T.rest_limit (rim_sub hz) T.ha
  by_cases he : dist x u = D
  · rwa [T.leaf hx hu hax he hbx,dist_comm]
  have hau : dist a u = D := by
    by_contra h
    exact T.gap_est.inherit_edge ((dist_comm _ _).trans hax) hxz hza hzu
      (T.cap _ hx _ hu he) (T.cap _ T.ha _ hu h)
  obtain ⟨v,hv,hav⟩ := T.regular_neighbor T.minD T.full T.va
  have hv' := rim_sub (single_sub hv)
  have hk := small_chord T.positive T.gap T.minD.pos T.corner hav hax hau
    (T.rest_limit hv' hx) (T.rest_limit hv' hu)
  exact (T.gap_est.no_far_neighbor T.corner T.small_base ((dist_comm _ _).trans hax) hxz
    hza hau hk hzu).elim

lemma two_touch : ∃ x ∈ rim X D s, ∃ y ∈ rim X D s, dist a x = s ∧ dist a y = s ∧
    dist p x = δ ∧ dist r y = δ := by
  obtain ⟨x,hx,hpx⟩ := T.regular_neighbor T.minD T.full T.vp
  obtain ⟨y,hy,hry⟩ := T.regular_neighbor T.minD T.full T.vr
  exact ⟨x,single_sub hx,y,single_sub hy,T.touch (active_sub T.vp) T.ap T.bp (single_sub hx) hpx,
    T.touch (active_sub T.vr) T.ar T.br (single_sub hy) hry,hpx,hry⟩

end Twin
end
end

section
variable {X W : Finset Pt} {x w a b : Pt} {δ : ℝ}

section
lemma Minimal.no_cross (M : Minimal X δ) (H : Held W) (h : W ⊆ X)
    (hx : x ∈ W) (hw : w ∈ W) (hδ : dist x w = δ)
    (ha : a ∈ arc W x w) (hb : b ∈ arc W w x) (he : dist a b = δ) : False := by
  have ht := (mem_arc.mp ha).2
  have hu := next_turn (next_turn (mem_arc.mp hb).2)
  have hh := (H.monge hx (arc_sub ha) hw (arc_sub hb) ht hu).1
  linarith only [hh,he,hδ,M.le (h hx) (h (arc_sub ha)) (mem_arc_ne ha).1.symm,
    M.le (h hw) (h (arc_sub hb)) (mem_arc_ne hb).1.symm]

lemma Minimal.arc_parity (M : Minimal X δ) (H : Held W) (h : W ⊆ X)
    (deg : ∀ z ∈ W, (shell W z δ).card = 2)
    (hx : x ∈ W) (hw : w ∈ W) (hδ : dist x w = δ) :
    (shell (arc W x w) x δ).card = (shell (arc W x w) w δ).card := by
  let S := arc W x w
  have hne := ne_of_length hδ M.pos
  have hn : x ∉ S := fun h => (mem_arc_ne h).1 rfl
  have hm : w ∉ S := fun h => (mem_arc_ne h).2 rfl
  have hs : insert x (insert w S) ⊆ W :=
    insert_subset_iff.mpr ⟨hx,insert_subset_iff.mpr ⟨hw,arc_sub⟩⟩
  have hh (a) (ha : a ∈ S) : shell (insert x (insert w S)) a δ = shell W a δ := by
    apply Subset.antisymm (filter_subset_filter _ hs)
    intro b hb
    obtain ⟨hb,he⟩ := mem_shell.mp hb
    refine mem_shell.mpr ⟨?_,he⟩
    by_cases hb' : b = x
    · exact mem_insert.mpr (Or.inl hb')
    apply mem_insert_of_mem
    by_cases hb'' : b = w
    · exact mem_insert.mpr (Or.inl hb'')
    apply mem_insert_of_mem
    rcases (H.general hx hb hw (Ne.symm hb') hne hb'').lt_or_gt with k|k
    · exact (M.no_cross H h hx hw hδ ha
        (mem_arc.mpr ⟨hb,next_turn (next_turn (turn_of_neg k))⟩) he).elim
    exact mem_arc.mpr ⟨hb,k⟩
  have hl : betweenCount S (insert x (insert w S)) δ = S.card*2 := by
    unfold betweenCount
    calc
      _ = ∑ _ ∈ S, (2:ℕ) := sum_congr rfl (fun a ha => by rw [hh a ha,deg a (arc_sub ha)])
      _ = _ := by simp
  have ht : betweenCount S S δ = 2*distMult S δ := (two_mul_edgeCount_eq_sum_deg S δ M.pos).symm
  rw [between_comm,betweenCount,sum_insert (by simp [hne,hn]),sum_insert hm] at hl
  unfold betweenCount at ht
  have cap (v u) (hv : v ∈ W) (hu : u ∈ W) (hh : u ∉ S) (he : dist v u = δ) :
      (shell S v δ).card ≤ 1 := by
    have h₁ : insert u (shell S v δ) ⊆ shell W v δ :=
      insert_subset_iff.mpr ⟨mem_shell.mpr ⟨hu,he⟩,filter_subset_filter _ arc_sub⟩
    have h₂ := card_le_card h₁
    rw [deg v hv,card_insert_of_notMem (fun h => hh (shell_sub h))] at h₂
    omega
  have := cap x w hx hw hm hδ
  have := cap w x hw hx hn ((dist_comm _ _).trans hδ)
  change (shell S x δ).card = (shell S w δ).card
  omega

lemma Minimal.same_side (M : Minimal X δ) (H : Held W) (h : W ⊆ X)
    (deg : ∀ z ∈ W, (shell W z δ).card = 2)
    (hx : x ∈ W) (hw : w ∈ W) (hδ : dist x w = δ)
    (ha : a ∈ W) (hxa : dist x a = δ) (ht : turn x w a < 0) :
    ∃ b ∈ W, dist w b = δ ∧ turn x w b < 0 := by
  have hm : a ∈ shell (arc W x w) x δ :=
    mem_shell.mpr ⟨mem_arc.mpr ⟨ha,by rwa [turn_swap,neg_pos]⟩,hxa⟩
  have hh := card_pos.mpr (show (shell (arc W x w) x δ).Nonempty from ⟨a,hm⟩)
  rw [M.arc_parity H h deg hx hw hδ] at hh
  obtain ⟨b,hb⟩ := card_pos.mp hh
  obtain ⟨hb,he⟩ := mem_shell.mp hb
  exact ⟨b,arc_sub hb,he,by rw [turn_swap,neg_lt_zero];exact (mem_arc.mp hb).2⟩
end
end

section
namespace StarEstimate

variable {U V R L k S A B : ℝ}

lemma across_wide (hk : 0 < k) (hu : k ≤ U) (hv : 3*V^2 ≤ (U-k)^2)
    (hc : k^2 ≤ A^2+B^2) (hd : A^2+B^2 ≤ 2*(U*A+V*B)) (ht : A < k) :
    (k-A)^2 ≤ 3*B^2 := by
  by_contra! he
  have hp : k+2*A < 0 := by
    apply neg_of_mul_neg_left _ (sub_pos.mpr ht).le
    linarith only [hc,he]
  have hq : B^2 ≤ 3*A^2 := by
    linarith only [he,mul_neg_of_neg_of_pos hp (show 0 < k-4*A by linarith only [hk,hp])]
  have ht : 3*V^2 ≤ U^2 := by
    nlinarith only [hv,sq_nonneg k,mul_le_mul_of_nonneg_left hu hk.le]
  have h : (V*B)^2 ≤ (U*A)^2 := by
    linarith only [mul_le_mul_of_nonneg_left hq (sq_nonneg V),
      mul_le_mul_of_nonneg_right ht (sq_nonneg A)]
  have hn : U*A < 0 := mul_neg_of_pos_of_neg (hk.trans_le hu) (by linarith)
  have hh : -U*A < V*B := by linarith only [hc,hd,sq_pos_of_pos hk]
  linarith only [h,(sq_lt_sq₀ (by linarith only [hn]) (by linarith only [hn,hh])).mpr hh]

lemma along_far (hk : 0 < k) (ht : 8*k < 3*S)
    (hu : U^2+V^2 = S^2) (hr : R^2+L^2 = S^2)
    (hv : 0 ≤ V) (hl : L ≤ 0) (hr' : 0 ≤ R) (hp : k ≤ U) (hq : 3*V^2 ≤ (U-k)^2)
    (hb : 0 < B) (hc : k^2 ≤ A^2+B^2) (hd : A^2+B^2 ≤ 2*(U*A+V*B))
    (he : (k-A)^2+B^2 ≤ 2*(R*(k-A)+L*B)) :
    (4*S)^2 < 9*((U+R-k)^2+(V-L)^2) := by
  have hs := mul_nonpos_of_nonpos_of_nonneg hl hb.le
  have ha : A < k := by
    by_contra! ha
    linarith only [hs,he,mul_nonpos_of_nonneg_of_nonpos hr' (sub_nonpos.mpr ha),
      sq_nonneg (k-A),sq_pos_of_pos hb]
  have hw := across_wide hk hp hq hc hd ha
  have hi : -L*B ≤ (R-k)*(k-A) := by linarith only [he,hc]
  have hn : 0 ≤ -L*B := by linarith only [hs]
  have hrk : k ≤ R := sub_nonneg.mp (nonneg_of_mul_nonneg_left (hn.trans hi) (sub_pos.mpr ha))
  refine far hk ht hv hu hr hp hq hrk (Or.inr ⟨hl,?_⟩)
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos (sub_pos.mpr ha))
  linarith only [mul_le_mul_of_nonneg_left hw (sq_nonneg L),
    (sq_le_sq₀ hn (hn.trans hi)).mpr hi]

lemma outside_far (hk : 0 < k) (ht : 8*k < 3*S)
    (hu : U^2+V^2 = S^2) (hr : R^2+L^2 = S^2)
    (hv : V ≤ 0) (hl : L ≤ 0) (hu' : 0 ≤ U)
    (ha : 2*A ≤ k) (hb : 0 < B) (hc : k^2 ≤ A^2+B^2) (hd : A^2+B^2 ≤ 2*(U*A+V*B))
    (he : (k-A)^2+B^2 ≤ 2*(R*(k-A)+L*B)) :
    (4*S)^2 < 9*((U+R-k)^2+(V-L)^2) := by
  have hs := mul_nonpos_of_nonpos_of_nonneg hv hb.le
  have hA : 0 ≤ A := by
    by_contra! h
    linarith only [hs,hd,hc,sq_pos_of_pos hk,mul_nonpos_of_nonneg_of_nonpos hu' h.le]
  have hp : -2*V*B ≤ k*(U-k) := by linarith only [hd,hc,mul_le_mul_of_nonneg_left ha hu']
  have hn : 0 ≤ -2*V*B := by linarith only [hs]
  have h₁ : k ≤ U := sub_nonneg.mp (nonneg_of_mul_nonneg_right (hn.trans hp) hk)
  have h₂ : 3*V^2 ≤ (U-k)^2 := by
    have hq : 3*k^2 ≤ 4*B^2 := by
      linarith only [hc,(sq_le_sq₀ (by linarith only [hA]) hk.le).mpr ha]
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hk)
    linarith only [mul_le_mul_of_nonneg_left hq (sq_nonneg V),(sq_le_sq₀ hn (hn.trans hp)).mpr hp]
  obtain ⟨h₃,h₄⟩ := other (R := R) hk ha (mul_nonpos_of_nonpos_of_nonneg hl hb.le)
    (by linarith only [he,hc])
  have h₅ : L^2 ≤ (R-k)^2 := by
    have hh : (k-A)^2 ≤ B^2 := by
      nlinarith only [hc,mul_nonneg hA (show 0 ≤ k-A by linarith)]
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos (show 0 < k-A by linarith))
    exact le_trans (mul_le_mul_of_nonneg_left hh (sq_nonneg L)) h₄
  have hf := far hk ht (neg_nonneg.mpr hv) (by rwa [neg_sq] : U^2+(-V)^2=S^2)
    (by rwa [neg_sq] : R^2+(-L)^2=S^2) h₁ (by rwa [neg_sq]) h₃ (Or.inl (by rwa [neg_sq]))
  linarith only [hf]

end StarEstimate
end

section
namespace StarEstimate

variable {X : Finset Pt} {a b c z w x y : Pt} {D δ s e : ℝ}

lemma diagonal_aux (T : Top X D s) (M : Minimal X δ) (hD : 3*D < 4*s) (ht : 8*δ < 3*s)
    (hz : z ∈ rim X D s) (hw : w ∈ rim X D s) (hzw : dist z w = δ)
    (ha : a ∈ rim X D s) (hza : dist z a = δ) (hc : c ∈ rim X D s)
    (he : e^2 = 1) (hm : e*turn z w a < 0) (hp : 0 < e*turn z w c)
    (hx : x ∈ X) (hx' : dist z x = s) (hy : y ∈ X) (hy' : dist w y = s)
    (hcase : 0 ≤ e*turn z w x ∨ (e*turn z w x ≤ 0 ∧ e*turn z w y ≤ 0 ∧
      2*along z w c ≤ δ^2)) : False := by
  have hδ := M.pos
  have hk := sq_pos_of_pos hδ
  have h₁ := oriented_coords he z w x
  have h₂ := oriented_coords he w z y
  have h₃ := oriented_dist he z w x y
  rw [hzw,hx',← mul_pow] at h₁
  rw [dist_comm w z,hzw,hy',turn_rev w z,mul_neg,neg_sq,← mul_pow] at h₂
  have hr := along_rev z w y
  rw [hzw] at hr
  have hr' : along z w y = δ^2-along w z y := by linarith only [hr]
  rw [hzw,hr'] at h₃
  have hu : 0 ≤ along z w x := by
    have hh := along_eq z w x
    rw [hzw,hx'] at hh
    linarith only [hh,sq_cap (T.rest_limit (rim_sub hw) hx),hk]
  have hv : 0 ≤ along w z y := by
    have hh := along_eq w z y
    rw [dist_comm w z,hzw,hy'] at hh
    linarith only [hh,sq_cap (T.rest_limit (rim_sub hz) hy),hk]
  have ht' : 8*δ^2 < 3*(δ*s) := by linarith only [mul_lt_mul_of_pos_left ht hδ]
  have hb := oriented_coords he z w c
  have hd := oriented_dist he z w c x
  have hf := oriented_dist he z w c y
  rw [hzw] at hb hd
  rw [hzw,hr'] at hf
  have hn : z ≠ c := by rintro rfl;simp at hp
  have h₄ : (δ^2)^2 ≤ along z w c^2 + (e*turn z w c)^2 := by
    rw [hb,sq (δ^2)]
    exact mul_le_mul_of_nonneg_left ((sq_le_sq₀ hδ.le dist_nonneg).mpr
      (M.le (rim_subset hz) (rim_subset hc) hn)) hk.le
  have h₅ : along z w c^2+(e*turn z w c)^2 ≤
      2*(along z w x * along z w c + e*turn z w x * (e*turn z w c)) := by
    linarith only [h₁,hd,mul_le_mul_of_nonneg_left (sq_cap (T.rest_limit (rim_sub hc) hx)) hk.le]
  have h₆ : (δ^2-along z w c)^2+(e*turn z w c)^2 ≤
      2*(along w z y * (δ^2-along z w c) + e*turn z w y * (e*turn z w c)) := by
    linarith only [h₂,hf,mul_le_mul_of_nonneg_left (sq_cap (T.rest_limit (rim_sub hc) hy)) hk.le]
  have hwa : w ≠ a := by rintro rfl;simp at hm
  obtain ⟨ha₁,ha₂,ha₃,ha₄⟩ := side he hzw hza hδ
    (M.le (rim_subset hw) (rim_subset ha) hwa) hx' hy'
    (T.rest_limit (rim_sub ha) hx) (T.rest_limit (rim_sub ha) hy)
  have hres : (4*(δ*s))^2 <
      9*((along z w x+along w z y-δ^2)^2+(e*turn z w x-e*turn z w y)^2) := by
    rcases hcase with h|⟨h,h',h''⟩
    · obtain ⟨hu₁,hu₂,hu₃⟩ := narrow hk hu h ha₁ hm ha₂ ha₃
      rcases le_total 0 (e*turn z w y) with l|l
      · obtain ⟨hl,hl'⟩ := same hk ha₁ (mul_nonpos_of_nonneg_of_nonpos l hm.le) hu₃ ha₂ ha₄
        exact far hk ht' h h₁ h₂ hu₁ hu₂ hl (Or.inl hl')
      exact along_far hk ht' h₁ h₂ h l hv hu₁ hu₂ hp h₄ h₅ h₆
    exact outside_far hk ht' h₁ h₂ h h' hu h'' hp h₄ h₅ h₆
  have hl : 3*dist x y < 4*s := by linarith only [T.bound _ hx _ hy,hD]
  linarith only [h₃,hres,mul_lt_mul_of_pos_left
    ((sq_lt_sq₀ (by positivity) (by linarith only [T.positive])).mpr hl) hk]

lemma diagonal (T : Top X D s) (M : Minimal X δ) (hD : 3*D < 4*s) (ht : 8*δ < 3*s)
    (hz : z ∈ rim X D s) (hw : w ∈ rim X D s) (hzw : dist z w = δ)
    (ha : a ∈ rim X D s) (hza : dist z a = δ)
    (hb : b ∈ rim X D s) (hwb : dist w b = δ) (hc : c ∈ rim X D s)
    (he : e^2 = 1) (hm : e*turn z w a < 0) (hn : e*turn z w b < 0)
    (hp : 0 < e*turn z w c) : False := by
  obtain ⟨_,x,hx,hx'⟩ := mem_active.mp (mem_rim.mp hz).2
  obtain ⟨_,y,hy,hy'⟩ := mem_active.mp (mem_rim.mp hw).2
  have h₁ := diagonal_aux T M hD ht hz hw hzw ha hza hc he hm hp hx hx' hy hy'
  have h₂ := diagonal_aux T M hD ht hw hz ((dist_comm _ _).trans hzw) hb hwb hc
    (sign_neg he) (by rwa [turn_rev,neg_mul_neg]) (by rwa [turn_rev,neg_mul_neg])
    hy hy' hx hx'
  rw [turn_rev w z y,turn_rev w z x,neg_mul_neg,neg_mul_neg,along_rev,hzw] at h₂
  by_cases hv : 0 ≤ e*turn z w x
  · exact h₁ (Or.inl hv)
  by_cases hl : 0 ≤ e*turn z w y
  · exact h₂ (Or.inl hl)
  rcases le_total (2*along z w c) (δ^2) with h|h
  · exact h₁ (Or.inr ⟨le_of_not_ge hv,le_of_not_ge hl,h⟩)
  exact h₂ (Or.inr ⟨le_of_not_ge hl,le_of_not_ge hv,by linarith only [h]⟩)

end StarEstimate
end

section
variable {X W : Finset Pt} {x w a b y : Pt} {δ D s : ℝ}

section
lemma Minimal.positive_side (M : Minimal X δ) (H : Held W) (h : W ⊆ X)
    (deg : ∀ z ∈ W, (shell W z δ).card = 2)
    (hx : x ∈ W) (hw : w ∈ W) (hδ : dist x w = δ)
    (ha : a ∈ W) (hxa : dist x a = δ) (ht : 0 < turn x w a) :
    ∃ b ∈ W, dist w b = δ ∧ 0 < turn x w b := by
  have hm : a ∈ shell (arc W w x) x δ :=
    mem_shell.mpr ⟨mem_arc.mpr ⟨ha,next_turn ht⟩,hxa⟩
  have hh := card_pos.mpr (show (shell (arc W w x) x δ).Nonempty from ⟨a,hm⟩)
  rw [← M.arc_parity H h deg hw hx ((dist_comm _ _).trans hδ)] at hh
  obtain ⟨b,hb⟩ := card_pos.mp hh
  obtain ⟨hb,he⟩ := mem_shell.mp hb
  exact ⟨b,arc_sub hb,he,next_turn (next_turn (mem_arc.mp hb).2)⟩

lemma Top.rim_side (T : Top X D s) (M : Minimal X δ) (hD : 3*D < 4*s) (ht : 8*δ < 3*s)
    (deg : ∀ z ∈ rim X D s, (shell (rim X D s) z δ).card = 2)
    (hx : x ∈ rim X D s) (hw : w ∈ rim X D s) (hδ : dist x w = δ)
    (ha : a ∈ rim X D s) (hxa : dist x a = δ) (hy : y ∈ rim X D s) :
    0 ≤ turn x w a * turn x w y := by
  by_contra! h
  rcases mul_neg_iff.mp h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · obtain ⟨b,hb,he,hb'⟩ := M.positive_side T.rim_held rim_subset deg hx hw hδ ha hxa h₁
    exact StarEstimate.diagonal T M hD ht hx hw hδ ha hxa hb he hy
      (by norm_num : (-1:ℝ)^2=1) (by simpa) (by simpa) (by simpa)
  obtain ⟨b,hb,he,hb'⟩ := M.same_side T.rim_held rim_subset deg hx hw hδ ha hxa h₁
  exact StarEstimate.diagonal T M hD ht hx hw hδ ha hxa hb he hy
    (by norm_num : (1:ℝ)^2=1) (by simpa) (by simpa) (by simpa)

lemma Top.other_direction (T : Top X D s) (M : Minimal X δ) (hD : 3*D < 4*s)
    (ht : 8*δ < 3*s) (deg : ∀ z ∈ rim X D s, (shell (rim X D s) z δ).card = 2)
    (hx : x ∈ rim X D s) (hy : y ∈ rim X D s) (a : Pt) :
    ∃ w ∈ rim X D s, dist x w = δ ∧ turn x y a * turn x y w ≤ 0 := by
  obtain ⟨u,hu,v,hv,hne⟩ := one_lt_card.mp
    (show 1 < (shell (rim X D s) x δ).card by rw [deg x hx];decide)
  obtain ⟨hu,hxu⟩ := mem_shell.mp hu
  obtain ⟨hv,hxv⟩ := mem_shell.mp hv
  have h₁ := T.rim_side M hD ht deg hx hu hxu hv hxv hy
  have h₂ := T.rim_side M hD ht deg hx hv hxv hu hxu hy
  have h₃ := T.rim_held.general hx hu hv (ne_of_length hxu M.pos) (ne_of_length hxv M.pos) hne
  rw [turn_swap x v u,turn_swap x v y,neg_mul_neg] at h₂
  rw [turn_swap x u y,mul_neg,neg_nonneg] at h₁
  have h₄ : turn x y u * turn x y v ≤ 0 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_ne_zero h₃)
    linarith only [mul_nonpos_of_nonpos_of_nonneg h₁ h₂]
  by_cases hh : turn x y a * turn x y u ≤ 0
  · exact ⟨u,hu,hxu,hh⟩
  refine ⟨v,hv,hxv,?_⟩
  by_contra! h
  exact (mul_pos (lt_of_not_ge hh) h).not_ge (by
    rw [mul_mul_mul_comm,← sq]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h₄)
end
end

section
variable {X : Finset Pt} {x w a y : Pt} {δ D s : ℝ}

section
lemma gap_product {P L C K R T : ℝ} (hL : 0 < L) (hK : 0 < K)
    (h₀ : 2*L ≤ 7*K) (h₁ : 6*K ≤ R) (h₂ : 2*P ≤ L)
    (h₃ : 0 ≥ C*T) (h₄ : K*L ≤ L*P+2*C*T)
    (h₅ : C^2 = L*(R-L/4)) (h₆ : P^2+T^2 = L*K) : False := by
  have hh : K ≤ P := by
    apply le_of_mul_le_mul_left _ hL
    linarith only [h₃,h₄]
  have hl : 4*L*K ≤ C^2 := by
    linarith only [h₅,mul_le_mul_of_nonneg_left h₁ hL.le,mul_le_mul_of_nonneg_left h₀ hL.le,
      mul_nonneg hL.le hK.le]
  have ht : L*K ≤ 8*T^2 := by
    linarith only [h₆,(sq_le_sq₀ (by linarith only [hh,hK]) hL.le).mpr h₂,
      mul_le_mul_of_nonneg_left h₀ hL.le]
  have hp : -(C*T) ≤ L*K/2 := by
    linarith only [h₄,mul_le_mul_of_nonneg_left h₂ hL.le,mul_le_mul_of_nonneg_left h₀ hL.le,
      mul_nonneg hL.le hK.le]
  have hq := mul_le_mul hl ht (mul_nonneg hL.le hK.le) (sq_nonneg C)
  linarith only [hq,(sq_le_sq₀ (neg_nonneg.mpr h₃) (by positivity)).mpr hp,
    sq_pos_of_pos (mul_pos hL hK)]

lemma Top.rim_gap (T : Top X D s) (M : Minimal X δ) (hD : 3*D < 4*s)
    (ht : 8*δ < 3*s) (deg : ∀ z ∈ rim X D s, (shell (rim X D s) z δ).card = 2)
    (hx : x ∈ rim X D s) (hy : y ∈ rim X D s) (ha : a ∈ X)
    (hax : dist a x = s) (hay : dist a y = s) (hl : δ < dist x y) :
    7*δ^2 < 2*dist x y^2 := by
  obtain ⟨w,hw,hxw,hside⟩ := T.other_direction M hD ht deg hx hy a
  have hn : y ≠ w := fun h => hl.ne (hxw.symm.trans (congrArg (dist x) h.symm))
  have h₁ := along_eq x y a
  have h₂ := along_eq x y w
  have h₃ := along_eq x a w
  have h₄ := coords x y a
  have h₅ := coords x y w
  have h₆ := coord_dot x y a w
  rw [dist_comm x a,dist_comm y a,hax,hay] at h₁
  rw [hxw] at h₂ h₅
  rw [dist_comm x a,hax,hxw] at h₃
  rw [dist_comm x a,hax] at h₄
  have hi : along x y a = dist x y^2/2 := by linarith only [h₁]
  rw [hi] at h₄ h₆
  have hp := M.pos
  have hs := T.positive
  have hyw := (sq_le_sq₀ hp.le dist_nonneg).mpr (M.le (rim_subset hy) (rim_subset hw) hn)
  have haw := (dist_comm _ _).trans_le (T.rest_limit (rim_sub hw) ha)
  by_contra! h
  refine gap_product (R := s^2) (P := along x y w) (sq_pos_of_pos (hp.trans hl))
    (sq_pos_of_pos hp) h ?_ ?_ hside ?_ ?_ h₅
  · linarith only [(sq_lt_sq₀ (by positivity) (by positivity)).mpr ht,sq_nonneg δ]
  · linarith only [h₂,hyw]
  · have hq : δ^2 ≤ 2*along x a w := by linarith only [h₃,sq_cap haw]
    linarith only [h₆,mul_le_mul_of_nonneg_left hq (sq_nonneg (dist x y))]
  linarith only [h₄]
end
end

section
variable {X : Finset Pt} {D s δ : ℝ} {a b p r q x y : Pt}

section
lemma along_swap' (x y z : Pt) : along x y z = along x z y := by
  simp only [along,inner_pt]
  ring

lemma equal_spin (hap : dist a p = D) (har : dist a r = D) (hax : dist a x = s)
    (hay : dist a y = s) (hpx : dist p x = δ) (hry : dist r y = δ)
    (h : turn a p x = turn a r y) : s^2 * dist p r^2 = D^2 * dist x y^2 := by
  have h₁ := along_eq a p x
  have h₂ := along_eq a r y
  rw [hap,hax,hpx] at h₁
  rw [har,hay,hry] at h₂
  have h₃ := coords_dist a x p r
  have h₄ := coords_dist a r x y
  rw [hax,along_swap' a x p,along_swap' a x r,turn_swap a x p,turn_swap a x r,h,
    show along a p x = along a r y by linarith only [h₁,h₂]] at h₃
  rw [har] at h₄
  linarith only [h₃,h₄]

lemma opposite_spin (hD : 0 < D) (hap : dist a p = D) (har : dist a r = D)
    (hax : dist a x = s) (hay : dist a y = s) (hpx : dist p x = δ) (hry : dist r y = δ)
    (h : turn a p x = -turn a r y) : dist r x ^ 2 = dist p y ^ 2 := by
  have h₁ := along_eq a p x
  have h₂ := along_eq a r y
  rw [hap,hax,hpx] at h₁
  rw [har,hay,hry] at h₂
  have h₃ := coord_dot a p r x
  have h₄ := coord_dot a r p y
  rw [hap,h,show along a p x = along a r y by linarith only [h₁,h₂]] at h₃
  rw [har,along_swap' a r p,turn_swap a r p] at h₄
  have hk : along a r x = along a p y := by
    apply mul_left_cancel₀ (sq_pos_of_pos hD).ne'
    linarith only [h₃,h₄]
  have hu := along_eq a r x
  have hv := along_eq a p y
  rw [har,hax,hk] at hu
  rw [hap,hay] at hv
  linarith only [hu,hv]

namespace Twin
variable (T : Twin X D s δ a b p r q)
include T

lemma chord_upper : dist b p ≤ 4/5*D := by
  obtain ⟨hu,hv,_,h⟩ := T.heights
  have h₁ := coords_dist a b p q
  rw [T.ab,hu,hv,h] at h₁
  have hh := (T.other (active_sub T.vp) T.ap).trans T.gap.le
  have h₂ : D*dist p q = D^2-dist b p^2 := by
    apply (sq_eq_sq₀ (mul_nonneg T.pos.le dist_nonneg) (sub_nonneg.mpr (sq_cap hh))).mp
    linarith only [h₁]
  have h₃ : s ≤ dist p q + δ := by
    rcases T.last with h'|h'
    · linarith only [h',T.minD.pos]
    linarith only [h',T.pr,dist_triangle r p q,dist_comm p r]
  have h₄ : 15*D < 32*dist p q := by linarith only [T.range,T.tiny,h₃]
  apply (sq_le_sq₀ dist_nonneg (by linarith only [T.pos])).mp
  linarith only [h₂,mul_lt_mul_of_pos_left h₄ T.pos,sq_nonneg D]

lemma chord_lower : δ < dist b p := by
  have hh := T.minD.le T.hb (active_sub T.vp) T.bp
  have hk := T.minD.le T.hb (active_sub T.vr) T.br
  apply lt_of_le_of_ne hh
  intro he
  have hr : dist b r = δ := by linarith only [T.extreme,he,hk]
  have hu := arc_formula T.br he.symm T.pr
    T.swap.ab ((dist_comm _ _).trans T.ap) ((dist_comm _ _).trans T.ar)
  rw [hr] at hu
  have hlt : δ < D := (T.minD.first _ T.runner).trans_lt T.gap
  linarith only [hu,mul_lt_mul_of_pos_right
    ((sq_lt_sq₀ T.minD.pos.le T.pos.le).mpr hlt) (sq_pos_of_pos T.minD.pos),
    sq_nonneg (δ^2)]

lemma distinct (hax : dist a x = s) (hpx : dist p x = δ) (hrx : dist r x = δ) : False := by
  have hh := corner_sq (ne_of_length T.pr T.minD.pos) (ne_of_length hax T.positive)
    T.ap T.ar ((dist_comm _ _).trans hpx) ((dist_comm _ _).trans hrx)
  rw [T.pr,hax] at hh
  have ht := T.corner
  linarith only [hh,ht,mul_lt_mul_of_pos_right T.small_base (sq_pos_of_pos T.minD.pos),
    sq_nonneg (δ^2)]

end Twin
end

section
namespace Twin
variable (T : Twin X D s δ a b p r q)
include T

lemma ray (hax : dist a x = s) (hpx : dist p x = δ) :
    4*turn p x a ^ 2 = δ^2 * dist b p^2 := by
  have hi := coords p x a
  have he := along_eq p x a
  rw [hpx,dist_comm p a,T.ap] at hi
  rw [hpx,dist_comm p a,T.ap,dist_comm x a,hax] at he
  linarith only [hi,congrArg (fun z => z^2) he,T.corner]

lemma not_right (hax : dist a x = s) (hpx : dist p x = δ) :
    along p r x ≠ 0 := by
  intro hh
  rw [along_swap'] at hh
  have ht := coord_dot p x a r
  have hu := coords p x r
  have hv := along_eq p a r
  rw [dist_comm p a,T.ap,T.pr,T.ar] at hv
  rw [hpx,hh] at ht
  rw [hpx,T.pr,hh] at hu
  have hi : 2*turn p x a * turn p x r = (δ^2)^2 := by
    linarith only [ht,congrArg (fun z => δ^2*z) hv]
  have he : 4*turn p x a ^ 2 = (δ^2)^2 := by
    apply mul_right_cancel₀ (sq_pos_of_pos (sq_pos_of_pos T.minD.pos)).ne'
    linarith only [congrArg (fun z => z^2) hi,congrArg (fun z => 4*turn p x a^2*z) hu]
  have hk := (sq_lt_sq₀ T.minD.pos.le dist_nonneg).mpr T.chord_lower
  linarith only [he,T.ray hax hpx,mul_lt_mul_of_pos_left hk (sq_pos_of_pos T.minD.pos)]

lemma low (hax : dist a x = s) (hpx : dist p x = δ) :
    -(2/5)*δ^2 ≤ along p r x := by
  have hp := T.minD.pos
  have hD := T.pos
  have hb := (sq_le_sq₀ dist_nonneg (by positivity)).mpr T.chord_upper
  have ht := coord_dot p a r x
  have hu := coords p a r
  have hv := along_eq p a r
  have hw := along_eq p a x
  rw [dist_comm p a,T.ap,T.pr,T.ar] at hv
  rw [dist_comm p a,T.ap,T.pr] at hu
  rw [dist_comm p a,T.ap,hpx,hax] at hw
  rw [dist_comm p a,T.ap,turn_swap p a x] at ht
  have hi : (turn p a r * turn p x a)^2 ≤ (2/5*D^2*δ^2)^2 := by
    have h₁ : turn p a r ^ 2 ≤ D^2*δ^2 := by linarith only [hu,sq_nonneg (along p a r)]
    have h₂ : turn p x a^2 ≤ 4/25*D^2*δ^2 := by
      linarith only [T.ray hax hpx,mul_le_mul_of_nonneg_left hb (sq_nonneg δ)]
    linarith only [mul_le_mul h₁ h₂ (sq_nonneg _) (by positivity)]
  have he : turn p a r * turn p x a ≤ 2/5*D^2*δ^2 := by
    nlinarith only [hi,show 0 ≤ 2/5*D^2*δ^2 by positivity]
  have h₃ : 0 ≤ along p a x := by
    linarith only [hw,(sq_lt_sq₀ T.positive.le T.pos.le).mpr T.gap,sq_nonneg δ]
  have h₄ : 0 ≤ along p a r := by linarith only [hv,sq_nonneg δ]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos T.pos)
  linarith only [ht,he,mul_nonneg h₄ h₃]

lemma diagonals (hx : x ∈ rim X D s) (hy : y ∈ rim X D s)
    (hax : dist a x = s) (hay : dist a y = s) (hpx : dist p x = δ) (hry : dist r y = δ) :
    dist r x^2 = dist p y^2 := by
  have h₁ := along_eq a p x
  have h₂ := along_eq a r y
  have h₃ := coords a p x
  have h₄ := coords a r y
  rw [T.ap,hax,hpx] at h₁
  rw [T.ar,hay,hry] at h₂
  rw [T.ap,hax,show along a p x = along a r y by linarith only [h₁,h₂]] at h₃
  rw [T.ar,hay] at h₄
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp
    (show turn a p x^2 = turn a r y^2 by linarith only [h₃,h₄]) with h|h
  · have he := equal_spin T.ap T.ar hax hay hpx hry h
    rw [T.pr] at he
    have hn : x ≠ y := fun k => T.distinct hax hpx (k.symm ▸ hry)
    have hl := T.minD.le (rim_subset hx) (rim_subset hy) hn
    have ht := (sq_le_sq₀ T.minD.pos.le dist_nonneg).mpr hl
    linarith only [he,mul_le_mul_of_nonneg_left ht (sq_nonneg D),
      mul_lt_mul_of_pos_right ((sq_lt_sq₀ T.positive.le T.pos.le).mpr T.gap) (sq_pos_of_pos T.minD.pos)]
  exact opposite_spin T.pos T.ap T.ar hax hay hpx hry h

end Twin
end

section
lemma Twin.distance (T : Twin X D s δ a b p r q) (hx : x ∈ rim X D s) (hy : y ∈ rim X D s)
    (hax : dist a x = s) (hay : dist a y = s) (hpx : dist p x = δ) (hry : dist r y = δ) :
    δ^2 * dist x y^2 = (δ^2 - 2 * along p r x)^2 := by
  have hu := along_eq p r x
  have hv := along_eq p r y
  have hw := along_eq p r a
  rw [T.pr,hpx,T.diagonals hx hy hax hay hpx hry] at hu
  rw [T.pr,hry] at hv
  rw [T.pr,dist_comm p a,T.ap,dist_comm r a,T.ar] at hw
  have ht : along p r y = δ^2 - along p r x := by linarith only [hu,hv]
  have hs : along p r a = δ^2 / 2 := by linarith only [hw]
  have ha := T.held.general T.vp T.vr T.va (ne_of_length T.pr T.minD.pos)
    (ne_of_length T.ap T.pos).symm (ne_of_length T.ar T.pos).symm
  have h₁ := coords_dist p r a x
  have h₂ := coords_dist p r a y
  have h₃ := coords p r x
  have h₄ := coords p r y
  have h₅ := coords_dist p r x y
  rw [T.pr,hax,hs] at h₁
  rw [T.pr,hay,hs,ht] at h₂
  rw [T.pr,hpx] at h₃
  rw [T.pr,ht] at h₄
  have he : turn p r x = turn p r y := by
    apply mul_left_cancel₀ ha
    linarith only [h₁,h₂,h₃,h₄,congrArg (fun t => δ^2*t) hu]
  rw [T.pr,ht,he] at h₅
  linarith only [h₅]

theorem Twin.impossible (T : Twin X D s δ a b p r q) : False := by
  obtain ⟨x,hx,y,hy,hax,hay,hpx,hry⟩ := T.two_touch
  have hh := T.distance hx hy hax hay hpx hry
  have hp := T.minD.pos
  have hk := sq_pos_of_pos hp
  have he := along_eq p r x
  rw [T.pr,hpx] at he
  have hx' := T.minD.le (active_sub T.vr) (rim_subset hx)
    (active_ne_rest T.vr (rim_sub hx))
  have hl : 0 ≤ δ^2-2*along p r x := by
    linarith only [he,(sq_le_sq₀ hp.le dist_nonneg).mpr hx']
  have hn : x ≠ y := fun k => T.distinct hax hpx (k.symm ▸ hry)
  have hc := T.minD.le (rim_subset hx) (rim_subset hy) hn
  have hxy : δ < dist x y := by
    apply lt_of_le_of_ne hc
    intro h
    rw [← h,← sq] at hh
    have ht := (sq_eq_sq₀ hk.le hl).mp hh
    exact T.not_right hax hpx (by linarith only [ht])
  have hu : δ^2 - 2*along p r x ≤ 9/5*δ^2 := by linarith only [T.low hax hpx]
  have hw := T.rim_gap T.minD T.range T.tiny
    (fun _ hz => T.regular_short T.minD T.full hz) hx hy T.ha hax hay hxy
  linarith only [hh,(sq_le_sq₀ hl (hl.trans hu)).mpr hu,mul_lt_mul_of_pos_left hw hk,
    sq_nonneg (δ^2)]

theorem Bridge.not_full (G : Bridge X D s a b) : rest X D ≠ rim X D s := by
  intro h
  obtain ⟨_,_,_,_,T|T⟩ := G.orientation h <;> exact T.impossible

theorem Bridge.four_pins (G : Bridge X D s a b) : (active X D).card = 4 := by
  have hr := card_lt_card (show rim X D s ⊂ rest X D from
    Finset.ssubset_iff_subset_ne.mpr ⟨rim_sub,Ne.symm G.not_full⟩)
  have := G.endpoints
  have := G.exact_five
  have := card_rest X D
  omega

theorem Bridge.missing (G : Bridge X D s a b) :
    ∃ u, rest X D \ rim X D s = {u} := by
  apply card_eq_one.mp
  rw [card_sdiff_of_subset rim_sub]
  have := G.four_pins
  have := G.exact_five
  have := card_rest X D
  omega
end
end

section
structure Lone (X : Finset Pt) (D s δ : ℝ) (a b u : Pt) : Prop extends Bridge X D s a b where
  minD : Minimal X δ
  omitted : rest X D \ rim X D s = {u}

variable {X : Finset Pt} {D s t δ : ℝ} {a b p q u v x y z : Pt}

lemma Bridge.lone (G : Bridge X D s a b) : ∃ δ u, Lone X D s δ a b u := by
  obtain ⟨u,hu⟩ := G.missing
  obtain ⟨δ,M⟩ := G.minimal
  exact ⟨δ,u,G,M,hu⟩

namespace Lone
variable (L : Lone X D s δ a b u)
include L

lemma swap' : Lone X D s δ b a u := ⟨L.swap,L.minD,L.omitted⟩

lemma short : SmallGap X D s δ := L.smallest L.minD
lemma tiny : 8*δ < 3*s := L.short.tiny L.range

lemma point : u ∈ rest X D ∧ u ∉ rim X D s :=
  mem_sdiff.mp (by rw [L.omitted]; simp)

lemma hu : u ∈ X := rest_sub L.point.1

lemma cut (hx : x ∈ X) : dist u x < s :=
  lt_of_le_of_ne (L.rest_limit L.point.1 hx)
    (fun h => L.point.2 (mem_rim.mpr ⟨L.point.1,mem_pin L.hu hx h⟩))

lemma erase : (rest X D).erase u = rim X D s := by
  ext v
  constructor
  · intro h
    obtain ⟨hn,hv⟩ := mem_erase.mp h
    by_contra he
    have ht := mem_sdiff.mpr ⟨hv,he⟩
    rw [L.omitted,mem_singleton] at ht
    exact hn ht
  intro h
  exact mem_erase.mpr ⟨fun e => L.point.2 (e ▸ h),rim_sub h⟩

lemma no_vv : distMult (active X D) δ = 0 := by
  by_contra! h
  have := L.short_five L.minD (Nat.pos_of_ne_zero h)
  have := L.four_pins
  omega

lemma need :
    (rim X D s).card+6 ≤ distMult (rim X D s) δ + (shell (rim X D s) u δ).card +
    betweenCount (active X D) (rest X D) δ := by
  have he : distMult X δ = distMult (active X D) δ + distMult (rest X D) δ +
      betweenCount (active X D) (rest X D) δ := split_mult active_sub L.minD.pos
  rw [L.no_vv,zero_add,mult_add L.point.1 L.minD.pos,L.erase] at he
  have := L.minD.many L.toTop
  have := L.exact_five
  omega

lemma near : 2 ≤ (shell (rim X D s) u δ).card := by
  have := L.need
  have := L.short_inner L.minD
  have := L.short.outer_count
  have := L.four_pins
  omega

lemma neighbor : ∃ z ∈ rim X D s, dist u z = δ := by
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (shell (rim X D s) u δ).card by
    have := L.near
    omega)
  exact ⟨z,mem_shell.mp hz⟩

lemma near_two (h : (shell (rim X D s) u δ).card ≤ 2) :
    (∀ z ∈ rim X D s, (shell (rim X D s) z δ).card = 2) ∧
    (∀ v ∈ active X D, ∃ x ∈ rest X D, dist v x = δ) := by
  have := L.need
  have := L.short_inner L.minD
  have := L.short.outer_count
  have := L.four_pins
  constructor
  · intro z hz
    refine between_sharp (fun _ hx => L.star_degree L.minD L.range L.tiny hx) ?_ hz
    rw [← links_card,links_twice _ L.minD.pos]
    omega
  intro v hv
  have hh := between_sharp (fun _ hx => L.short.one hx) (by omega) hv
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (shell (rest X D) v δ).card by omega)
  exact ⟨x,mem_shell.mp hx⟩

lemma runner_bound (H : Third X D s t) : s ≤ t + δ := by
  obtain ⟨z,hz,huz⟩ := L.neighbor
  obtain ⟨_,v,hv,hzv⟩ := mem_active.mp (mem_rim.mp hz).2
  linarith only [dist_triangle z u v,dist_comm z u,huz,hzv,H.cap_t L.hu hv (L.cut hv)]

lemma reach (H : Third X D s t) : D ≤ 2*t := by
  have h₁ := H.cap_t L.hu L.ha (L.cut L.ha)
  have h₂ := H.cap_t L.hu L.hb (L.cut L.hb)
  linarith only [L.ab,dist_comm u a,dist_triangle a u b,h₁,h₂,L.minD.pos]

end Lone
end

section

structure FourBase (X : Finset Pt) (D s δ : ℝ) (a b u p q z w : Pt) : Prop
    extends Lone X D s δ a b u where
  vp : p ∈ active X D
  vq : q ∈ active X D
  hz : z ∈ singleEnd X D s
  hw : w ∈ singleEnd X D s
  bp : b ≠ p
  aq : a ≠ q
  ap : dist a p = D
  bq : dist b q = D
  zb : dist z b = s
  zp : dist z p = s
  wa : dist w a = s
  wq : dist w q = s

variable {X : Finset Pt} {D s t δ : ℝ} {a b u p q z w x y : Pt}

lemma Lone.base (L : Lone X D s δ a b u) : ∃ p q z w, FourBase X D s δ a b u p q z w := by
  obtain ⟨z,hz,p,hp,_,hb,hap,hzb,hzp,_⟩ := L.fan_data
  obtain ⟨w,hw,q,hq,_,ha,hbq,hwa,hwq,_⟩ := L.swap.fan_data
  exact ⟨p,q,z,w,L,centers_sub hp,centers_sub hq,hz,hw,hb,ha,hap,hbq,hzb,hzp,hwa,hwq⟩

namespace FourBase
variable (F : FourBase X D s δ a b u p q z w)
include F

lemma rev : FourBase X D s δ b a u q p w z :=
  ⟨F.swap',F.vq,F.vp,F.hw,F.hz,F.aq,F.bp,F.bq,F.ap,F.wa,F.wq,F.zb,F.zp⟩

lemma hp : p ∈ X := active_sub F.vp
lemma hq : q ∈ X := active_sub F.vq
lemma rz : z ∈ rest X D := rim_sub (single_sub F.hz)
lemma rw' : w ∈ rest X D := rim_sub (single_sub F.hw)

lemma pts : active X D = {a,b,p,q} := by
  have hpq : p ≠ q := fun h => F.no_triangle F.ha F.hb F.hq F.ab (h ▸ F.ap) F.bq
  symm
  apply eq_of_subset_of_card_le
  · simp [insert_subset_iff,F.va,F.vb,F.vp,F.vq]
  simp [F.four_pins,F.ne,F.bp,F.aq,ne_of_length F.ap F.pos,ne_of_length F.bq F.pos,hpq]

lemma s_edge (hx : x ∈ active X D) (hy : y ∈ active X D) (h : dist x y = s) : x = p ∨ x = q := by
  obtain ⟨v,hv,t,ht,hvt⟩ := F.edge
  have hs := mem_shell.mpr ⟨hy,h⟩
  rw [F.pts] at hx
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with k|k|k
  · subst x
    exact (notMem_empty _ ((card_eq_zero.mp (F.inner_zero hv ht hvt)) ▸ hs)).elim
  · subst x
    exact (notMem_empty _ ((card_eq_zero.mp (F.swap.inner_zero hv ht hvt)) ▸ hs)).elim
  exact k

lemma pq : dist p q = s := by
  obtain ⟨x,hx,y,hy,hxy⟩ := mult_pick (show 0 < distMult (active X D) s by rw [F.sharp.2.1];decide)
  have h := F.s_edge hx hy hxy
  have k := F.s_edge hy hx ((dist_comm _ _).trans hxy)
  have hn := ne_of_length hxy F.positive
  rcases h with rfl|rfl <;> rcases k with rfl|rfl
  · exact (hn rfl).elim
  · exact hxy
  · exact (dist_comm _ _).trans hxy
  exact (hn rfl).elim

lemma width : dist b p < s := by
  apply lt_of_le_of_ne (F.other F.hp F.ap)
  intro h
  exact (F.s_edge F.vb F.vp h).elim F.bp (ne_of_length F.bq F.pos)

lemma center_gap : dist a z^2 + Real.sqrt 3*s*dist a z ≤ D^2-s^2 :=
  corner_gap F.positive F.gap F.bp (active_ne_rest F.va F.rz) F.ab F.ap F.zb F.zp
    F.width.le ((dist_comm _ _).trans_le (F.rest_limit F.rz F.ha))

lemma fan_eq : (D^2-s^2-dist a z^2)^2 = (4*s^2-dist b p^2)*dist a z^2 :=
  corner_sq F.bp (active_ne_rest F.va F.rz) F.ab F.ap F.zb F.zp

end FourBase
end

section
variable {X : Finset Pt} {D s t δ h : ℝ} {a b u p q z w x y : Pt}

section
lemma Thin.smaller (T : Thin D s δ) (hp : 0 < h) (hle : h ≤ δ) : Thin D s h := by
  refine ⟨T.positive,T.gap,hp,le_trans ?_ T.small⟩
  exact add_le_add ((sq_le_sq₀ hp.le T.short.le).mpr hle)
    (mul_le_mul_of_nonneg_left hle (mul_nonneg (Real.sqrt_nonneg _) T.positive.le))

namespace FourBase
variable (F : FourBase X D s δ a b u p q z w)
include F

lemma thin : Thin D s (dist a z) :=
  ⟨F.positive,F.gap,dist_pos.mpr (active_ne_rest F.va F.rz),F.center_gap⟩

lemma thin_lt (T : Third X D s t) : dist a z < t := by
  linarith only [F.thin.tiny F.range,F.tiny,F.runner_bound T,F.positive]

lemma less_both : dist a z < dist b p ∧ dist a z < dist a q := by
  constructor
  · by_contra! h
    exact (F.thin.smaller (dist_pos.mpr F.bp) h).center F.range
      F.swap.ab rfl F.ap F.bq F.rev.width.le F.pq.le
  by_contra! h
  exact (F.thin.smaller (dist_pos.mpr F.aq) h).center F.range
    F.ab rfl F.bq F.ap F.width.le ((dist_comm _ _).trans F.pq).le

lemma same_width (h : dist a z = dist b w) : dist b p = dist a q := by
  have h₁ := F.fan_eq
  rw [h] at h₁
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  apply mul_right_cancel₀ (sq_pos_of_pos F.rev.thin.short).ne'
  linarith only [h₁,F.rev.fan_eq]

lemma asymmetric (h : dist b p ≠ dist a q) : 6 ≤ (distSet X).card := by
  have hm : ({dist a z,dist b w,dist b p,dist a q} : Finset ℝ) ⊆ smaller X D s := by
    have aux (v r : Pt) (hv : v ∈ X) (hr : r ∈ X) (hn : v ≠ r) (hl : dist v r < s) :
        dist v r ∈ smaller X D s := mem_smaller.mpr ⟨hl.ne,(hl.trans F.gap).ne,realize hv hr hn⟩
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨aux a z F.ha (rest_sub F.rz) (active_ne_rest F.va F.rz) (F.less_both.1.trans F.width),
      aux b w F.hb (rest_sub F.rw') (active_ne_rest F.vb F.rw') (F.rev.less_both.1.trans F.rev.width),
      aux b p F.hb F.hp F.bp F.width,aux a q F.ha F.hq F.aq F.rev.width⟩
  have hc := card_le_card hm
  have h' : dist a z ≠ dist b w := fun he => h (F.same_width he)
  simp [h',h,F.less_both.1.ne,F.less_both.2.ne,F.rev.less_both.1.ne,F.rev.less_both.2.ne] at hc
  have := F.smaller_card
  omega

lemma symmetric (h : dist b p = dist a q) :
    dist b p^2 = D*(D-s) ∧ turn a b p = turn a b q := by
  have e := along_eq a b p
  have f := along_eq a b q
  rw [F.ab,F.ap] at e
  rw [F.ab,← h,F.bq] at f
  have hu : along a b p = D^2-dist b p^2/2 := by linarith only [e]
  have hv : along a b q = dist b p^2/2 := by linarith only [f]
  have h₁ := coords a b p
  have h₂ := coords a b q
  have h₃ := coords_dist a b p q
  rw [F.ab,F.ap,hu] at h₁
  rw [F.ab,← h,hv] at h₂
  rw [F.ab,hu,hv,F.pq] at h₃
  have ht : turn a b p = turn a b q := by
    refine (sq_eq_sq_iff_eq_or_eq_neg.mp (show turn a b p^2 = turn a b q^2 by
      linarith only [h₁,h₂])).resolve_right ?_
    intro he
    rw [he] at h₃
    linarith only [h₂,h₃,mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ F.positive.le F.pos.le).mpr F.gap.le) (sq_nonneg D),
      mul_pos (sq_pos_of_pos F.pos) (sq_pos_of_pos (dist_pos.mpr F.bp))]
  rw [ht] at h₃
  have hi : D^2-dist b p^2 = D*s := by
    apply (sq_eq_sq₀ (sub_nonneg.mpr (sq_cap (F.width.trans F.gap).le))
      (mul_nonneg F.pos.le F.positive.le)).mp
    linarith only [h₃]
  exact ⟨by linarith only [hi],ht⟩

end FourBase
end
end

end
end Erdos132.First
