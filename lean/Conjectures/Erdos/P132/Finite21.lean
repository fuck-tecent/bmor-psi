import Mathlib
import Conjectures.Erdos.P132.Finite20
-- Adapted from Jiacheng Shi (shijc25), revision 8cf88198, Apache-2.0.
-- Reorganized for 4.36. See P132 for credits and license.

namespace Erdos132.First
open Finset Matematyka.Erdos132
open scoped Classical
noncomputable section
section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}

section
lemma TrioSet.lower (K : TrioSet X D s x y z w) (A : Top X D s) (h : Dry X D s) : 13 ≤ X.card := by
  have hx := corner_sub K.hx
  have hy := corner_sub K.hy
  have hz := corner_sub K.hz
  have hw := corner_sub K.hw
  exact A.four_short h ⟨z,hz,y,hy,rfl⟩ ⟨z,hz,x,hx,rfl⟩ ⟨x,hx,y,hy,rfl⟩ ⟨z,hz,w,hw,rfl⟩
    K.pos K.below K.higher K.top

lemma TrioSet.cut (K : TrioSet X D s x y z w) (A : Third X D s t)
    (h : Dry X D s) (hp : p ∈ (corners X D s).erase z) (hq : q ∈ (corners X D s).erase z) :
    dist p q < t := by
  have hz := corner_sub K.hz
  have hw := corner_sub K.hw
  have ht := A.cap_t (rim_subset hz) (rim_subset hw)
    (lt_of_le_of_ne (A.rest_limit (rim_sub hz) (rim_subset hw)) (h _ (rim_sub hz) _ (rim_sub hw)))
  have h₁ := K.top.trans_le ht
  have h₂ := K.mirror.trans_lt (K.below.trans (K.higher.trans h₁))
  have h₃ := K.mirror'.trans_lt (K.higher.trans h₁)
  have h₄ := A.tpos
  have hc (a) (ha : a ∈ (corners X D s).erase z) : a = x ∨ a = y ∨ a = w := by
    have := K.cover _ (mem_erase.mp ha).2
    have := (mem_erase.mp ha).1
    tauto
  rcases hc _ hp with rfl|rfl|rfl <;> rcases hc _ hq with rfl|rfl|rfl <;>
    first | simpa only [dist_self] using h₄ | assumption | rw [dist_comm];assumption

theorem Top.four_wet (G : Top X D s) (hv : (active X D).card ≤ 4) : ¬ Dry X D s := by
  intro h
  obtain ⟨_,_,_,_,F⟩ := G.trio hv h
  obtain ⟨_,_,_,_,_,_,P⟩ := F.plane
  obtain ⟨x,y,z,w,K⟩ := P.points hv h
  obtain ⟨t,A⟩ := G.third_top
  obtain ⟨hs,hc,hn,hd⟩ := G.four_dry hv h
  have := K.lower G h
  have := (card_le_card (shell_mono (centers_sub (s:=s)))).trans (G.rest_two (rim_sub (corner_sub K.hz)))
  have := A.cut h (by omega) (by omega) (corner_sub K.hz) fun _ hp _ hq => K.cut A h hp hq
  omega
end

section

structure WideRay (e : ℝ) (z a x b : Pt) : Prop where
  sign : e^2=1
  left : Spin e z a x
  right : Spin e z x b
  span : Spin e z a b
  angle : 0 ≤ 2*along z a b + dist z a*dist z b

namespace WideRay
variable (H : WideRay e z a x b)
include H

lemma weights :
    e*turn z a b*dist z x < e*turn z a x*dist z b + e*turn z x b*dist z a := by
  have h := spin_dot e z x a x b
  rw [along_last,along_commute z x a] at h
  apply lt_of_mul_lt_mul_right _ (dist_nonneg (x:=z) (y:=x))
  linarith only [h,mul_lt_mul_of_pos_left H.right.strict_along (show 0 < e*turn z a x from H.left),
    mul_lt_mul_of_pos_left H.left.strict_along (show 0 < e*turn z x b from H.right)]

lemma balance (u : Pt) :
    e*turn z a x*dist z b*rayProj z u b + e*turn z x b*dist z a*rayProj z u a =
      e*turn z a b*dist z x*rayProj z u x := by
  rw [mul_assoc _ (dist z b),mul_assoc _ (dist z a),mul_assoc _ (dist z x),
    rayProj_eq H.span.ac,rayProj_eq H.span.ab,rayProj_eq H.left.ac]
  exact spin_dot e z u a x b

lemma weights_sq :
    (e*turn z a x*dist z b + e*turn z x b*dist z a)^2 ≤ 4*(e*turn z a b*dist z x)^2 := by
  have h₁ := spin_dot e z a a x b
  have h₂ := spin_dot e z b a x b
  have h₃ := spin_dot e z x a x b
  rw [along_last] at h₁
  rw [along_last,along_commute z b a] at h₂
  rw [along_last,along_commute z x a,along_commute z x b] at h₃
  have hp := mul_nonneg (mul_nonneg (le_of_lt H.left) (le_of_lt H.right)) H.angle
  linarith only [congrArg (fun u => u*(e*turn z x b)) h₁,
    congrArg (fun u => u*(e*turn z a x)) h₂,congrArg (fun u => u*(e*turn z a b)) h₃,
    sq_nonneg (e*turn z a x*dist z b-e*turn z x b*dist z a),hp]

lemma limit :
    e*turn z a x*dist z b + e*turn z x b*dist z a ≤ 2*(e*turn z a b*dist z x) := by
  have hu : 0 < e*turn z a b*dist z x := mul_pos H.span (dist_pos.mpr H.left.ac)
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [H.weights_sq]

end WideRay

lemma Third.wide (G : Third X D s t) (hs : D^2 ≤ 3*t^2)
    (ha : a ∈ X) (hb : b ∈ X) (hza : t ≤ dist z a) (hzb : t ≤ dist z b)
    (he : e^2=1) (h₁ : Spin e z a x) (h₂ : Spin e z x b) (h₃ : Spin e z a b) :
    WideRay e z a x b := by
  refine ⟨he,h₁,h₂,h₃,?_⟩
  linarith only [along_eq z a b,hs,sq_cap (G.bound _ ha _ hb),
    (sq_le_sq₀ G.tpos.le dist_nonneg).mpr hza,(sq_le_sq₀ G.tpos.le dist_nonneg).mpr hzb,
    mul_le_mul hza hzb G.tpos.le dist_nonneg]

lemma HighThird.wide_block (G : HighThird X D s t) (H : WideRay e z a x b)
    (ha : t ≤ dist z a) (hb : t ≤ dist z b) (hx : dist z x ≤ t)
    (hz : dist z u ≤ s) (hux : dist u x = D)
    (hua : dist u a ≤ s) (hub : dist u b ≤ s) : False := by
  have h₁ := ray_above G.tpos ha hz hua
  have h₂ := ray_above G.tpos hb hz hub
  have h₃ := ray_below G.tpos H.left.ac hx (hz.trans G.gap.le) hux.ge
  have hp : 0 < e*turn z a b*dist z x := mul_pos H.span (dist_pos.mpr H.left.ac)
  have h : (e*turn z a x*dist z b + e*turn z x b*dist z a) * (dist z u^2+t^2-s^2) ≤
      e*turn z a b*dist z x * (dist z u^2+t^2-D^2) := by
    linarith only [mul_le_mul_of_nonneg_left h₁ (mul_nonneg (le_of_lt H.right) (dist_nonneg (x:=z) (y:=a))),
      mul_le_mul_of_nonneg_left h₂ (mul_nonneg (le_of_lt H.left) (dist_nonneg (x:=z) (y:=b))),
      mul_le_mul_of_nonneg_left h₃ hp.le,congrArg (fun v => t*v) (H.balance u)]
  have hn : dist z u^2+t^2-s^2 ≤ 0 := by
    by_contra! hh
    linarith only [h,mul_lt_mul_of_pos_right H.weights hh,
      mul_lt_mul_of_pos_left ((sq_lt_sq₀ G.positive.le G.pos.le).mpr G.gap) hp]
  have hl : D^2 + t^2 + dist z u^2 ≤ 2*s^2 := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [h,mul_le_mul_of_nonpos_right H.limit hn]
  have hf : (2*s)^2 ≤ (D+t)^2 := (sq_le_sq₀ (by have := G.positive;positivity)
    (by have := G.pos;have := G.tpos;positivity)).mpr (by linarith only [G.height])
  linarith only [hl,hf,sq_nonneg (dist z u),sq_pos_of_pos (sub_pos.mpr (G.lt.trans G.gap))]
end

section
lemma Third.turn_drop (G : Third X D s t) (ha : a ∈ X) (hb : b ∈ X)
    (hza : dist z a = t) (hzb : dist z b = t)
    (h : along z a b < 0) (he : e^2=1) (H : Spin e z a b)
    (hs : 3*D ≤ 5*t) : 0.92*t^2 ≤ e*turn z a b := by
  have hl := along_eq z a b
  have hc := coords z a b
  rw [hza,hzb] at hl hc
  have k : -along z a b ≤ 0.39*t^2 := by
    linarith only [hl,sq_cap (G.bound _ ha _ hb),
      (sq_le_sq₀ (by have := G.pos;positivity) (by have := G.tpos; positivity)).mpr hs,
      sq_nonneg t]
  apply (sq_le_sq₀ (by positivity) (le_of_lt H)).mp
  rw [mul_pow e,he,one_mul]
  linarith only [hc,(sq_le_sq₀ (neg_nonneg.mpr h.le) (by positivity)).mpr k,
    sq_nonneg (t^2)]

lemma Third.turn_small (G : Third X D s t) (hza : dist z a = t) (hzx : dist z x = s)
    (hax : dist a x ≤ s) (he : e^2=1) (hs : 3*s ≤ 4*t) :
    0.375*(s*t) ≤ along z a x ∧ e*turn z a x ≤ 0.93*(s*t) := by
  have hl := along_eq z a x
  have hc := coords z a x
  rw [hza,hzx] at hl hc
  have h : 0.375*(s*t) ≤ along z a x := by
    linarith only [hl,sq_cap hax,mul_le_mul_of_nonneg_right hs G.tpos.le]
  have ht := G.tpos
  have hh := G.positive
  refine ⟨h,le_of_sq_le_sq ?_ (by positivity)⟩
  rw [mul_pow e,he,one_mul]
  linarith only [hc,(sq_le_sq₀ (by positivity) ((by positivity : 0 ≤ 0.375*(s*t)).trans h)).mpr h,
    sq_nonneg (s*t)]

lemma HighThird.skew_balance (G : HighThird X D s t) (H : WideRay e z a x b)
    (ha : a ∈ X) (hb : b ∈ X) (hza : dist z a = t) (hzb : dist z b = t)
    (hzx : dist z x = s) (hax : dist a x ≤ s) (h : along z a b < 0)
    (hs : 3*D ≤ 5*t) :
    e*turn z a x*t ≤ e*turn z a b*s + 0.04*(e*turn z x b*t) := by
  have ht := G.tpos
  have hh := G.positive
  have k := G.turn_drop ha hb hza hzb h H.sign H.span hs
  obtain ⟨l,m⟩ := G.turn_small hza hzx hax H.sign (by linarith only [G.height,hs])
  have n : 0.34*(s*t) ≤ e*turn z x b := by
    have h₁ := spin_dot e z a a x b
    rw [along_last,hza] at h₁
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos ht)
    linarith only [h₁,mul_le_mul k l (by positivity) (le_of_lt H.span),
      mul_neg_of_pos_of_neg (show 0 < e*turn z a x from H.left) h,
      mul_pos hh (pow_pos ht 3)]
  linarith only [mul_le_mul_of_nonneg_right k hh.le,mul_le_mul_of_nonneg_right m ht.le,
    mul_le_mul_of_nonneg_right n ht.le,mul_pos hh (sq_pos_of_pos ht)]
end

section
lemma WideRay.rev (H : WideRay e z a x b) : WideRay (-e) z b x a :=
  ⟨sign_neg H.sign,H.right.rev,H.left.rev,H.span.rev,by
    rw [along_commute z b a,mul_comm (dist z b)];exact H.angle⟩

lemma WideRay.lower (H : WideRay e z a x b) (hu : 0 < rayProj z u a)
    (ha : rayProj z u x ≤ rayProj z u a) (hb : rayProj z u x ≤ rayProj z u b) :
    rayProj z u x < 0 := by
  have hp := mul_pos (show 0 < e*turn z x b from H.right) (dist_pos.mpr H.span.ab)
  have hq := mul_pos (show 0 < e*turn z a x from H.left) (dist_pos.mpr H.span.ac)
  by_contra! h
  rcases h.eq_or_lt with h|h
  · have he := H.balance u
    rw [← h,mul_zero] at he
    linarith only [he,mul_pos hp hu,mul_nonneg hq.le (h.le.trans hb)]
  linarith only [H.balance u,mul_lt_mul_of_pos_right H.weights h,mul_le_mul_of_nonneg_left ha hp.le,
    mul_le_mul_of_nonneg_left hb hq.le]

lemma HighThird.obtuse_pin (G : HighThird X D s t) (H : WideRay e z a x b)
    (ha : a ∈ X) (hb : b ∈ X) (hza : dist z a = t) (hzb : dist z b = t)
    (hzx : dist z x = s) (hax : dist a x ≤ s) (h : along z a b < 0)
    (hs : 3*D ≤ 5*t) (hzu : dist z u ≤ s) (hux : dist u x = D)
    (hua : dist u a ≤ t) (hub : dist u b ≤ s) : False := by
  have ht := G.tpos
  have h₁ := G.skew_balance H ha hb hza hzb hzx hax h hs
  have h₀ := along_eq z a b
  rw [hza,hzb] at h₀
  have hf : t < 0.8*D := by
    apply (sq_lt_sq₀ ht.le (by have := G.pos;positivity)).mp
    linarith only [h₀,h,sq_cap (G.bound _ ha _ hb),sq_nonneg D]
  have hd : 0.08*t < dist z u := by
    linarith only [dist_triangle u z x,dist_comm z u,hux,hzx,hf,G.height,ht]
  have hp := lt_trans (show 0 < 0.08*t by positivity) hd
  have h₂ := G.s_proj hzx hux hza.ge (hua.trans G.lt.le) hzu
  have h₃ := G.s_proj hzx hux hzb.ge hub hzu
  have hh : 0.04*dist z u < rayProj z u a := by
    have hl := along_eq z u a
    have hk := rayProj_eq (u:=u) H.span.ab
    rw [hza] at hl hk
    apply lt_of_mul_lt_mul_left _ ht.le
    linarith only [hl,hk,sq_cap hua,mul_lt_mul_of_pos_right hd hp]
  have hn := H.lower ((show 0 < 0.04*dist z u by positivity).trans hh) h₂ h₃
  have hb' : -(dist z u) ≤ rayProj z u x := by
    apply le_of_mul_le_mul_left _ (dist_pos.mpr H.left.ac)
    rw [rayProj_eq H.left.ac]
    linarith only [along_lower z u x]
  have he := H.balance u
  rw [hza,hzb,hzx] at he
  have hc : -0.04*rayProj z u x < rayProj z u a := by linarith only [hh,hb']
  linarith only [he,mul_le_mul_of_nonpos_right h₁ hn.le,
    mul_lt_mul_of_pos_left hc (mul_pos (show 0 < e*turn z x b from H.right) ht),
    mul_le_mul_of_nonneg_left h₃ (mul_pos (show 0 < e*turn z a x from H.left) ht).le]
end

section
lemma Third.wet_pair (G : Third X D s t) (h : ¬ Dry X D s)
    (ha : a ∈ X) (hb : b ∈ X) (hx : x ∈ active X D) (hab : dist a b = D) :
    dist a x ≤ t ∨ dist b x ≤ t := by
  by_contra! k
  have p (u) (hu : u ∈ X) (hux : t < dist u x) : s ≤ dist u x :=
    le_of_not_gt fun hh => hux.not_ge (G.cap_t hu (active_sub hx) hh)
  obtain ⟨y,hy,z,hz,hyz⟩ := G.has_inside h
  have L := G.rim_lens hy hz hyz
  have hk (u v) (hu : u ∈ active X D) (hv : v ∈ active X D) (huv : s ≤ dist u v) :=
    L.cut (by norm_num : (1:ℝ)^2=1) (active_sub hu) (active_sub hv) (active_ne_rest hu hy)
      (active_ne_rest hu hz) (active_ne_rest hv hy) (active_ne_rest hv hz) huv
  have va := mem_pin ha hb hab
  have vb := mem_pin' ha hb hab
  have h₁ := hk _ _ va vb (G.gap.le.trans_eq hab.symm)
  have h₂ := hk _ _ va hx (p _ ha k.1)
  have h₃ := hk _ _ vb hx (p _ hb k.2)
  rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂ <;> rcases h₃ with h₃|h₃ <;>
    linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2]

lemma Third.wet_mixed (G : Third X D s t) (h : ¬ Dry X D s)
    (ha : a ∈ X) (hb : b ∈ X) (hx : x ∈ X) (hab : dist a b = D)
    (hax : dist a x = s) : dist b x ≤ t := by
  by_cases hz : x ∈ active X D
  · exact (G.wet_pair h ha hb hz hab).resolve_left (by rw [hax];exact G.lt.not_ge)
  have hr := mem_rest.mpr ⟨hx,hz⟩
  rw [dist_comm]
  exact G.cap_t hx hb ((G.rest_limit hr hb).lt_of_ne
    (G.no_both hr ha hb hab ((dist_comm _ _).trans hax)))

lemma Third.wet_length (G : Third X D s t) (h : ¬ Dry X D s) :
    D^2 ≤ s^2+t^2 := by
  obtain ⟨a,b,c,d,F⟩ := G.loose
  have hl := four_le a b c d
  rw [F.ab,F.cd] at hl
  rcases G.wet_pair h F.ha F.hb F.cV F.ab with h₁|h₁ <;>
    rcases G.wet_pair h F.ha F.hb F.dV F.ab with h₂|h₂ <;>
      linarith only [hl,sq_cap h₁,sq_cap h₂,sq_cap F.ac_le,sq_cap F.bc_le,
        sq_cap F.ad_le,sq_cap F.bd_le]

lemma Top.wet_size (T : Top X D s) (h : ¬ Dry X D s) : 4*D < 5*s := by
  obtain ⟨_,hx,_,hy,hh⟩ := T.has_inside h
  by_contra! k
  exact T.no_small_inner (by linarith only [k]) hx hy hh

lemma HighThird.wet_scale (G : HighThird X D s t) (h : ¬ Dry X D s) :
    3*D < 5*t ∧ 3*s < 4*t := by
  constructor <;> linarith only [G.wet_size h,G.height]
end

section
lemma Bad.free_edge (G : Bad X D) (hs : A ⊆ active X D)
    (hn : A.card < components X D + distMult A D) :
    ∃ x ∈ active X D, ∃ y ∈ active X D, dist x y = D ∧
      (∀ a ∈ A, dist a x ≠ D) ∧ (∀ a ∈ A, dist a y ≠ D) := by
  let W := active X D \ A
  let L := linked W A D
  have l : L ⊆ W := linked_sub
  have hw : W.card + A.card = (active X D).card := card_sdiff_add_card_eq_card hs
  have hl : (W \ L).card + L.card = W.card := card_sdiff_add_card_eq_card l
  have hc : L.card ≤ betweenCount A W D := by
    rw [between_comm,between_restrict]
    exact links_one (fun _ h => (mem_linked.mp h).2)
  have hr (x) (hx : x ∈ W \ L) : ∀ a ∈ A, dist a x ≠ D := by
    intro a ha h
    exact (mem_sdiff.mp hx).2 (mem_linked.mpr ⟨(mem_sdiff.mp hx).1,a,ha,(dist_comm _ _).trans h⟩)
  have sub : W \ L ⊆ active X D := sdiff_subset.trans sdiff_subset
  by_contra h
  have hf : (W \ L).card ≤ betweenCount (W \ L) L D := by
    apply links_one
    intro x hx
    obtain ⟨y,hy,hxy⟩ := active_support (sub hx)
    have hy' : y ∈ W := mem_sdiff.mpr ⟨hy,fun k => hr _ hx _ k ((dist_comm _ _).trans hxy)⟩
    exact ⟨y,Classical.byContradiction (fun k => h ⟨x,sub hx,y,hy,hxy,hr _ hx,hr _ (mem_sdiff.mpr
      ⟨hy',k⟩)⟩),hxy⟩
  have hk : distMult X D = distMult A D + distMult W D + betweenCount A W D :=
    (active_eq X D).symm.trans (split_mult hs G.pos)
  rw [split_mult l G.pos,between_comm L] at hk
  have := G.component_edges
  omega

lemma Top.disjoint_base (G : Top X D s) (hj : 2 ≤ components X D)
    (B : Base (active X D) a b) :
    ∃ x y, Loose X D s a b x y := by
  have h : ({a,b} : Finset Pt) ⊆ active X D :=
    insert_subset B.left (singleton_subset_iff.mpr B.right)
  have hp : 1 ≤ distMult {a,b} D := by
    rw [mult_insert_sum (by simpa using B.ne : a ∉ ({b} : Finset Pt)) G.pos,sum_singleton,
      G.base_pin B,if_pos rfl]
    omega
  obtain ⟨x,hx,y,hy,hxy,hl,hr⟩ := G.free_edge h (by rw [card_pair B.ne];omega)
  have ax := hl a (by simp)
  have bx := hl b (by simp)
  have ay := hr a (by simp)
  have by' := hr b (by simp)
  have n (p q : Pt) (pq : dist p q ≠ D) (a : Pt) (hp : dist p a = D) : a ≠ q :=
    fun h => pq (h ▸ hp)
  have ha := active_sub B.left
  have hb := active_sub B.right
  have h₁ := G.base_pin B
  have h₂ := G.base_pin B.flip
  exact ⟨x,y,G,⟨ha,hb,active_sub hx,active_sub hy,h₁,hxy,n _ _ bx _ h₂,n _ _ by' _ h₂,
    n _ _ ax _ h₁,n _ _ ay _ h₁⟩,G.cap _ ha _ (active_sub hx) ax,G.cap _ ha _ (active_sub hy) ay,
    G.cap _ hb _ (active_sub hx) bx,G.cap _ hb _ (active_sub hy) by'⟩

lemma Top.free_side (G : Top X D s) (hj : 2 ≤ components X D)
    (B : Base (active X D) a b) (he : e^2=1) :
    ∃ x u, Loose X D s a b x u ∧ Spin e a x b := by
  obtain ⟨x,u,F⟩ := G.disjoint_base hj B
  rcases (G.lens F.ha F.hb F.ab).cut he F.hc F.hd F.ac.symm F.bc.symm F.ad.symm F.bd.symm
      F.cd.ge with h|h
  · exact ⟨u,x,⟨G,⟨F.ha,F.hb,F.hd,F.hc,F.ab,(dist_comm _ _).trans F.cd,F.ad,F.ac,F.bd,F.bc⟩,
      F.ad_le,F.ac_le,F.bd_le,F.bc_le⟩,by rw [Spin,turn_swap,mul_neg,neg_pos];exact h.2⟩
  exact ⟨x,u,F,by rw [Spin,turn_swap,mul_neg,neg_pos];exact h.1⟩
end

section
lemma HighThird.wet_side (G : HighThird X D s t) (hr : ¬ Dry X D s) (hj : 2 ≤ components X D)
    (hz : z ∈ lastLayer X D s) (B : Base (active X D) a b)
    (ha : t ≤ dist z a) (hb : t ≤ dist z b)
    (he : e^2=1) (hs : Spin e z a b) : False := by
  obtain ⟨x,u,F,h⟩ := G.free_side hj B he
  obtain ⟨h₁,h₂⟩ := G.arc_split (pin_outer B.left) (pin_outer B.right) (last_X hz) F.hc hs h
  have k := (G.wet_scale hr).1
  have kr : D^2 ≤ 3*t^2 := by
    linarith only [(sq_le_sq₀ (by have := G.pos;positivity) (by have := G.tpos;positivity)).mpr k.le,
      sq_nonneg t]
  have H := G.wide kr F.ha F.hb ha hb he h₁ h₂ hs
  have hzu := G.rest_limit (last_rest hz) F.hd
  have hua := (dist_comm _ _).trans_le F.ad_le
  have hub := (dist_comm _ _).trans_le F.bd_le
  have hux := (dist_comm _ _).trans F.cd
  have hx := G.next (last_X hz) F.hc (G.rest_limit (last_rest hz) F.hc)
    (lt_of_not_ge (fun k => G.wide_block H ha hb k hzu hux hua hub))
  rcases le_or_gt 0 (along z a b) with ht|ht
  · have M : MidRay e z a x b := ⟨he,h₁,h₂,hs,ht⟩
    have hsa := (G.s_center M F.hd F.ha hx hux ha hb hua hub hzu).1
    have hsb := (G.s_center M.rev F.hd F.hb hx hux hb ha hub hua hzu).1
    rw [dist_comm] at hsa hsb
    exact G.lt.not_ge (hsb.symm.trans_le (G.wet_mixed hr F.ha F.hb F.hd F.ab hsa))
  have hl := along_eq z a b
  rw [F.ab] at hl
  have hk {x y : Pt} (xx : x ∈ X) (yy : t ≤ dist z y)
      (hi : dist z x^2 + dist z y^2 < D^2) : dist z x ≤ t := by
    apply G.cap_t (last_X hz) xx
    apply (sq_lt_sq₀ dist_nonneg G.positive.le).mp
    linarith only [hi,G.wet_length hr,(sq_le_sq₀ G.tpos.le dist_nonneg).mpr yy]
  have haz := (hk F.ha hb (by linarith only [hl,ht])).antisymm ha
  have hbz := (hk F.hb ha (by linarith only [hl,ht])).antisymm hb
  rcases G.wet_pair hr F.ha F.hb F.dV F.ab with h|h
  · exact G.obtuse_pin H F.ha F.hb haz hbz hx F.ac_le ht k.le hzu hux
      ((dist_comm _ _).trans_le h) hub
  exact G.obtuse_pin H.rev F.hb F.ha hbz haz hx F.bc_le (by rwa [along_commute]) k.le hzu hux
    ((dist_comm _ _).trans_le h) hua

lemma HighThird.wet_ends (G : HighThird X D s t) (hr : ¬ Dry X D s) (hj : 2 ≤ components X D)
    (hz : z ∈ lastLayer X D s) (ha : a ∈ X) (hb : b ∈ X)
    (hza : t ≤ dist z a) (hzb : t ≤ dist z b) : dist a b ≤ s := by
  apply G.cap _ ha _ hb
  intro hab
  have B := G.pin_base ha hb hab
  have h : 0.6*D < t := by linarith only [(G.wet_scale hr).1]
  have hn : turn z a b ≠ 0 := by
    rcases (G.rest_limit (last_rest hz) ha).eq_or_lt with h₁|h₁
    · have hm := G.wet_mixed hr ha hb (last_X hz) hab ((dist_comm _ _).trans h₁)
      rw [dist_comm] at hm
      exact G.not_turned hz ha hb hab h₁ (hm.antisymm hzb)
    have ea := (G.cap_t (last_X hz) ha h₁).antisymm hza
    rcases (G.rest_limit (last_rest hz) hb).eq_or_lt with h₂|h₂
    · rw [turn_swap,neg_ne_zero]
      exact G.not_turned hz hb ha ((dist_comm _ _).trans hab) h₂ ea
    exact cone_ne ea ((G.cap_t (last_X hz) hb h₂).antisymm hzb) B.ne
      (by linarith only [h,G.pos,hab])
  obtain ⟨_,he,hs⟩ := dir_of_ne hn
  exact G.wet_side hr hj hz B hza hzb he hs
end

section
lemma MidRay.tight_weight (H : MidRay e z a x b) :
    7*(e*turn z a x*dist z b + e*turn z x b*dist z a) ≤ 10*(e*turn z a b*dist z x) := by
  have hu : 0 < e*turn z a b*dist z x := mul_pos H.span (dist_pos.mpr H.left.ac)
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [H.weights_sq,sq_nonneg (e*turn z a b*dist z x)]

lemma MidRay.tight_peak (H : MidRay e z a u b)
    (ha : rayProj z u a ≤ r) (hb : rayProj z u b ≤ r) (hr : 0 ≤ r) :
    7*dist z u ≤ 10*r := by
  have h := H.balance u
  have hp := dist_pos.mpr H.left.ac
  rw [show rayProj z u u = dist z u by
    rw [rayProj,along_last,sq,mul_div_cancel_right₀ _ hp.ne']] at h
  apply le_of_mul_le_mul_left _ (show 0 < e*turn z a b*dist z u from mul_pos H.span hp)
  linarith only [h,mul_le_mul_of_nonneg_right H.tight_weight hr,
    mul_le_mul_of_nonneg_left ha (mul_nonneg (le_of_lt H.right) (dist_nonneg (x:=z) (y:=a))),
    mul_le_mul_of_nonneg_left hb (mul_nonneg (le_of_lt H.left) (dist_nonneg (x:=z) (y:=b)))]

lemma MidRay.tight_barrier (H : MidRay e z a x b)
    (ht : 0 < t) (ha : dist z a ≤ t) (hb : dist z b ≤ t) (hx : t ≤ dist z x)
    (hu : z ≠ u) (hd : dist z u ≤ r) (h₀ : 5*dist z u < 7*t) (hr : t ≤ r)
    (hua : r ≤ dist u a) (hub : r ≤ dist u b) : r < dist u x := by
  by_contra! hn
  have h₁ := ray_below ht H.span.ab ha hd hua
  have h₂ := ray_below ht H.span.ac hb hd hub
  have h₃ := ray_above ht hx hd hn
  have hp := H.peak (le_of_mul_le_mul_left (h₁.trans h₃) (by positivity : 0 < 2*t))
    (le_of_mul_le_mul_left (h₂.trans h₃) (by positivity : 0 < 2*t)) hu
  have hf := (sq_le_sq₀ ht.le (ht.le.trans hr)).mpr hr
  have h := hp.tight_peak (r:=dist z u^2/(2*t))
    ((le_div_iff₀ (by positivity)).mpr (by linarith only [hf,h₁]))
    ((le_div_iff₀ (by positivity)).mpr (by linarith only [hf,h₂])) (by positivity)
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)] at h
  linarith only [h,mul_lt_mul_of_pos_right h₀ (dist_pos.mpr hu)]

lemma MidRay.no_tight_peak (H : MidRay e z a u b) (ht : 0 < t) (h₀ : 5*dist z u < 7*t)
    (ha : 2*t*rayProj z u a ≤ dist z u^2)
    (hb : 2*t*rayProj z u b ≤ dist z u^2) : False := by
  have h := H.tight_peak (r:=dist z u^2/(2*t))
    ((le_div_iff₀ (by positivity)).mpr (by linarith only [ha]))
    ((le_div_iff₀ (by positivity)).mpr (by linarith only [hb])) (by positivity)
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)] at h
  linarith only [h,mul_lt_mul_of_pos_right h₀ (dist_pos.mpr H.left.ac)]

lemma MidRay.tight_force (H : MidRay e z a x b) (ht : 0 < t) (h₀ : 5*dist z u < 7*t)
    (ha : 2*t*rayProj z u a ≤ dist z u^2 + t^2 - r^2)
    (hb : 2*t*rayProj z u b ≤ dist z u^2 + t^2 - r^2)
    (hx : t ≤ dist z x) (hu : z ≠ u) (hd : dist z u ≤ r) (hr : t ≤ r) :
    r < dist u x := by
  by_contra! hn
  have h₃ := ray_above ht hx hd hn
  have hp := H.peak (le_of_mul_le_mul_left (ha.trans h₃) (by positivity : 0 < 2*t))
    (le_of_mul_le_mul_left (hb.trans h₃) (by positivity : 0 < 2*t)) hu
  have hf := (sq_le_sq₀ ht.le (ht.le.trans hr)).mpr hr
  exact hp.no_tight_peak ht h₀ (by linarith only [ha,hf]) (by linarith only [hb,hf])

lemma HighThird.tight_t (G : HighThird X D s t) : 5*s < 7*t := by
  linarith only [G.height,G.t_floor,G.pos]

lemma HighThird.tight_ratio (G : HighThird X D s t) (hab : a ≠ b)
    (hua : dist u a = s) (hub : dist u b = s) (hza : dist z a = t) (hzb : dist z b = t)
    (hc : 0 ≤ along z a b)
    (hl : D-s ≤ dist u z) (hh : dist u z ≤ s) : 7*(D^2-s^2) < 12*(s^2-t^2) := by
  have hd := G.pos
  have hs := G.positive
  have h₀ := sub_pos.mpr G.gap
  have h₁ := rim_equation hab (dist_pos.mp (h₀.trans_le hl)) hua hub hza hzb
  have h₂ := along_eq z a b
  rw [hza,hzb] at h₂
  have h₃ : (dist u z)^2*(2*s^2-dist u z^2) ≤ (s^2-t^2)^2 := by
    linarith only [h₁,mul_le_mul_of_nonneg_right h₂.le (sq_nonneg (dist u z)),
      mul_nonneg hc (sq_nonneg (dist u z))]
  have h₄ : (D-s)^2*(2*s^2-(D-s)^2) ≤ (s^2-t^2)^2 := by
    have hm := (sq_le_sq₀ h₀.le dist_nonneg).mpr hl
    linarith only [h₃,mul_nonneg (sub_nonneg.mpr hm)
      (show 0 ≤ 2*s^2-dist u z^2-(D-s)^2 by linarith only [hm,sq_cap hh])]
  have hq : 0 < s^2-t^2 := sub_pos.mpr ((sq_lt_sq₀ G.tpos.le hs.le).mpr G.lt)
  by_cases h : 3*D ≤ 4*s
  · have hk : (7*(D+s))^2 < 12^2*(2*s^2-(D-s)^2) := by
      linarith only [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 95*s+260*D by positivity),
        sq_pos_of_pos hd,mul_pos hd hs]
    apply (sq_lt_sq₀ (by have := (sq_lt_sq₀ hs.le hd.le).mpr G.gap; linarith) (by positivity)).mp
    linarith only [h₄,mul_lt_mul_of_pos_left hk (sq_pos_of_pos h₀)]
  have hh' : 0.93*D*(D-s) < s^2-t^2 := by
    apply (sq_lt_sq₀ (by positivity) hq.le).mp
    have hk : (0.93*D)^2 < 2*s^2-(D-s)^2 := by
      linarith only [G.strong_ratio,mul_pos hd (show 0 < s-0.70*D by
        nlinarith only [G.strong_ratio,hs,hd]),sq_pos_of_pos hd]
    linarith only [h₄,mul_lt_mul_of_pos_left hk (sq_pos_of_pos h₀)]
  have hk := lt_of_not_ge h
  linarith only [hh',(sq_lt_sq₀ (by positivity) G.tpos.le).mpr G.t_floor,
    (sq_lt_sq₀ hs.le (by positivity)).mpr (show s < 3*D/4 by linarith only [hk]),
    mul_lt_mul_of_pos_left hk hd,sq_pos_of_pos hd]
end

section
lemma WideRay.small_left (H : WideRay e z a x b) (h : along z a b < 0)
    (l : dist a x ≤ s) (ha : dist z a = s) (hx : dist z x = s) :
    e*turn z a x*dist z b ≤ e*turn z a b*dist z x := by
  have hs := (dist_pos.mpr H.span.ab).trans_eq ha
  have hd := dist_pos.mpr H.span.ac
  have he := H.angle
  have k₁ := along_eq z a x
  have k₂ := coords z a x
  have k₃ := coords z a b
  rw [ha] at he k₃
  rw [ha,hx] at k₁ k₂
  have h₁ : 0 ≤ s^2/2 := by positivity
  have h₂ : s^2/2 ≤ along z a x := by linarith only [k₁,sq_cap l]
  have h₃ : 4*turn z a x^2 ≤ 3*s^4 := by
    linarith only [k₂,(sq_le_sq₀ h₁ (h₁.trans h₂)).mpr h₂]
  have h₄ : 3*s^2*dist z b^2 ≤ 4*turn z a b^2 := by
    linarith only [k₃,(sq_le_sq₀ (neg_nonneg.mpr h.le)
      (show 0 ≤ s*dist z b/2 by positivity)).mpr (show -along z a b ≤ s*dist z b/2 by
        linarith only [he])]
  rw [hx]
  apply le_of_sq_le_sq _ (mul_pos (show 0 < e*turn z a b from H.span) hs).le
  rw [mul_pow,mul_pow,mul_pow,mul_pow,H.sign]
  linarith only [mul_le_mul_of_nonneg_right h₃ (sq_nonneg (dist z b)),
    mul_le_mul_of_nonneg_right h₄ (sq_nonneg s)]

lemma HighThird.small_center (G : HighThird X D s t) (H : WideRay e z a x b)
    (ha : a ∈ X) (hu : u ∈ X) (hza : dist z a = s) (hzx : dist z x = s)
    (hb : t ≤ dist z b) (hax : dist a x ≤ s) (hzu : dist z u ≤ s)
    (hux : dist u x = D) (hua : dist u a ≤ s) (hub : dist u b ≤ s) : False := by
  have h₀ := G.lt.le.trans_eq hza.symm
  rcases le_or_gt 0 (along z a b) with h|h
  · have M : MidRay e z a x b := ⟨H.sign,H.left,H.right,H.span,h⟩
    exact (G.s_center M hu ha hzx hux h₀ hb hua hub hzu).2.ne hza
  have hn : z ≠ u := by rintro rfl; exact G.gap.ne (hzx.symm.trans hux)
  have k := H.small_left h hax hza hzx
  have h₁ := ray_pos hn (hua.trans_eq hza.symm)
  have h₂ := G.s_proj hzx hux hb hub hzu
  have h₃ := G.s_proj hzx hux h₀ hua hzu
  have h₄ := H.lower h₁ h₃ h₂
  linarith only [H.balance u,mul_le_mul_of_nonpos_right k h₄.le,
    mul_le_mul_of_nonneg_left h₂ (mul_pos (show 0 < e*turn z a x from H.left) (dist_pos.mpr H.span.ac)).le,
    mul_pos (mul_pos (show 0 < e*turn z x b from H.right) (dist_pos.mpr H.span.ab)) h₁]

namespace HighThird
variable (G : HighThird X D s t)
include G

lemma wide_t_sq : D^2 ≤ 3*t^2 := by
  have hd := G.pos
  linarith only [(sq_lt_sq₀ (by positivity) G.tpos.le).mpr G.t_floor,sq_nonneg D]

lemma two_side (hj : 2 ≤ components X D) (hz : z ∈ lastLayer X D s)
    (B : Base (active X D) a b) (hza : dist z a = s) : dist z b < t := by
  by_contra! hb
  have hzb := (G.cap_t (last_X hz) (active_sub B.right)
    ((G.rest_limit (last_rest hz) (active_sub B.right)).lt_of_ne
      (G.no_both (last_rest hz) (active_sub B.left) (active_sub B.right) (G.base_pin B) hza))).antisymm hb
  obtain ⟨e,he,hs⟩ := dir_of_ne (G.not_turned hz (active_sub B.left) (active_sub B.right)
    (G.base_pin B) hza hzb)
  obtain ⟨x,u,F,h⟩ := G.free_side hj B he
  obtain ⟨h₁,h₂⟩ := G.arc_split (pin_outer B.left) (pin_outer B.right) (last_X hz) F.hc hs h
  have ha := G.lt.le.trans_eq hza.symm
  have H := G.wide G.wide_t_sq F.ha F.hb ha hb he h₁ h₂ hs
  have hzu := G.rest_limit (last_rest hz) F.hd
  have hua := (dist_comm _ _).trans_le F.ad_le
  have hub := (dist_comm _ _).trans_le F.bd_le
  have hux := (dist_comm _ _).trans F.cd
  have hx := G.next (last_X hz) F.hc (G.rest_limit (last_rest hz) F.hc)
    (lt_of_not_ge (fun k => G.wide_block H ha hb k hzu hux hua hub))
  exact G.small_center H F.ha F.hd hza hx hb F.ac_le hzu hux hua hub

end HighThird
end

section
lemma Top.no_equal_spokes (G : Top X D s) (hj : 2 ≤ components X D)
    (hu : u ∈ X) (ha : a ∈ X) (hb : b ∈ X) (hua : dist u a = D)
    (hub : dist u b = D) (hab : s ≤ dist a b) : False := by
  obtain ⟨x,y,F⟩ := G.disjoint_base hj (G.pin_base hu ha hua)
  have aux {z} (hz : z ∈ active X D) (h₁ : dist u z ≤ s) (h₂ : dist a z ≤ s) :
      dist b z = D := by
    have hn : z ≠ b := by rintro rfl;exact G.gap.not_ge (hub.symm.trans_le h₁)
    have h := G.triangle_cover F.aV F.bV (mem_pin' hu hb hub) hua
      (G.gap.le.trans_eq hub.symm) hab hz hn
    exact (h.resolve_left (h₁.trans_lt G.gap).ne).resolve_left (h₂.trans_lt G.gap).ne
  exact G.no_triangle hb F.hc F.hd (aux F.cV F.ac_le F.bc_le) (aux F.dV F.ad_le F.bd_le) F.cd

lemma Third.two_fan_short (G : Third X D s t) (hj : 2 ≤ components X D)
    (hu : u ∈ X) (ha : a ∈ X) (hb : b ∈ X) (hua : dist u a = D)
    (hub : dist u b = D) : dist a b ≤ t :=
  G.cap_t ha hb (lt_of_not_ge (G.no_equal_spokes hj hu ha hb hua hub))

def ShortFan (X : Finset Pt) (D t : ℝ) : Prop :=
  ∀ ⦃u a b : Pt⦄, u ∈ X → a ∈ X → b ∈ X → dist u a = D → dist u b = D → dist a b ≤ t

def OppositeShort (X : Finset Pt) (D s t : ℝ) : Prop :=
  ∀ ⦃z a b : Pt⦄, z ∈ lastLayer X D s → Base (active X D) a b → dist z a = s → dist z b < t

lemma Third.two_spread (G : Third X D s t) (S : ShortFan X D t)
    (hu : u ∈ X) (ha : a ∈ X) (hb : b ∈ X) (hx : x ∈ X) (hn : a ≠ x)
    (hua : dist u a = D) (hux : dist u x = D) (hub : dist u b = s)
    (hab : dist a b = s) : dist x b ≤ t := by
  have hv : b ∈ active X D := by
    by_contra h
    exact G.no_both (mem_rest.mpr ⟨hb,h⟩) hu ha hua ((dist_comm _ _).trans hub)
      ((dist_comm _ _).trans hab)
  have h₁ := G.unequal_partners hu ha hx hn hua hux (pin_outer hv) (ne_of_length hub G.positive) hub.le
  refine G.cap_t hx hb (lt_of_le_of_ne (G.cap _ hx _ hb ?_) ?_)
  · intro h
    exact G.lt.not_ge (hub.symm.trans_le (S hx hu hb ((dist_comm _ _).trans hux) h))
  intro h
  exact h₁ (by rw [dist_comm b a,dist_comm b x,hab,h])
end

section
lemma perpendicular_move (hu : dist u a = D) (hv : dist u x = D)
    (hz : dist z x ≤ dist z a) (ha : 0 ≤ along u a z) (he : e^2=1)
    (hm : Spin e u a z) :
    dist a x*dist u z ≤ 2*(e*turn u a z) := by
  have h₁ := along_eq u a z
  have h₂ := along_eq u x z
  rw [hu,dist_comm a z] at h₁
  rw [hv,dist_comm x z] at h₂
  have h₃ := along_eq u a x
  rw [hu,hv] at h₃
  have k := coord_dot u z a x
  have ka := coords u z a
  have kx := coords u z x
  rw [along_commute u z a,along_commute u z x] at k
  rw [along_commute u z a,hu] at ka
  rw [along_commute u z x,hv] at kx
  have h₄ := coords u a z
  rw [hu] at h₄
  have h₅ : 2*along u a z ≤ along u a z + along u x z := by
    linarith only [h₁,h₂,sq_cap hz]
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (le_of_lt hm))
  rw [mul_pow,mul_pow,mul_pow,he]
  linarith only [k,ka,kx,h₄,sq_nonneg (turn u z a+turn u z x),
    congrArg (fun y => dist u z^2*y) h₃,
    (sq_le_sq₀ (by positivity) (show 0 ≤ along u a z + along u x z by linarith only [ha,h₅])).mpr h₅]

lemma cast_sum {A M L : ℝ} (hL : 0 < L) (hA : L ≤ 2*A) (hM : 0 < M)
    (hc : A^2+M^2=L^2) (h₁ : r*L ≤ 2*M*D) (hd : 0 < D) (hr : r ≤ 0.21*D) :
    L*(2*D+r) < 2*D*(A+1.14*M) := by
  have hp : 0 < A := by linarith only [hL,hA]
  by_cases h : 5*M ≤ L
  · have ha : M ≤ 0.21*A := by
      apply le_of_sq_le_sq _ (by positivity)
      linarith only [hc,(sq_le_sq₀ (by positivity) hL.le).mpr h,sq_nonneg M]
    have hk : L < A+0.14*M := by
      apply (sq_lt_sq₀ hL.le (by positivity)).mp
      linarith only [hc,mul_le_mul_of_nonneg_right ha hM.le,sq_pos_of_pos hM]
    linarith only [mul_lt_mul_of_pos_left hk hd,h₁]
  have hm : M ≤ 1.74*A := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [hc,(sq_le_sq₀ hL.le (by positivity)).mpr hA,sq_nonneg A]
  have hk : L < A+0.59*M := by
    apply (sq_lt_sq₀ hL.le (by positivity)).mp
    linarith only [hc,mul_le_mul_of_nonneg_right hm hM.le,sq_pos_of_pos hM]
  linarith only [mul_lt_mul_of_pos_left hk hd,mul_lt_mul_of_pos_left (lt_of_not_ge h) hd,
    mul_le_mul_of_nonneg_left hr hL.le,mul_pos hd hL]
end

section
lemma HighThird.cast_bound (G : HighThird X D s t) (H : MidRay e u a z b)
    (hua : dist u a = D) (hub : dist u b = s) (hab : dist a b = s) (hux : dist u x = D)
    (hax : s-t ≤ dist a x) (hz : dist z x ≤ dist z a) (h : D*t < s^2) :
    (D+(s-t)/2)*dist u z < 2*along u b z := by
  have hd := G.pos
  have hs := G.positive
  have hp := dist_pos.mpr H.left.ac
  have ha := along_eq u a b
  rw [hua,hub,hab] at ha
  have hw : 2*along u a b = D^2 := by linarith only [ha]
  have hh := H.rev.farther
  rw [rayProj,rayProj,hub,div_lt_div_iff₀ hs hp] at hh
  have h₁ : D*dist u z ≤ 2*along u a z := by
    apply le_of_mul_le_mul_left _ hd
    have hl : 0 < along u a z := pos_of_mul_pos_right
      (by rw [mul_comm];exact lt_trans (mul_pos (by linarith only [hw,sq_pos_of_pos hd]) hp) hh) hs.le
    linarith only [hh,congrArg (fun w => w*dist u z) hw,mul_lt_mul_of_pos_right G.gap hl]
  have h₂ := perpendicular_move hua hux hz
    (by linarith only [h₁,mul_pos hd hp]) H.sign H.left
  have h₃ := coords u a z
  have h₄ := coords u a b
  rw [hua] at h₃
  rw [hua,hub] at h₄
  have h₅ : 0.57*D^2 ≤ e*turn u a b := by
    apply (sq_le_sq₀ (by positivity) (le_of_lt H.span)).mp
    rw [mul_pow e,H.sign]
    linarith only [h₄,congrArg (fun w => w^2) hw,
      mul_lt_mul_of_pos_left (show 0.58*D^2 < s^2 by
        linarith only [h,mul_lt_mul_of_pos_left G.t_floor hd]) (sq_pos_of_pos hd),sq_nonneg (D^2)]
  have h₆ := cast_sum (r:=s-t) (mul_pos hd hp) h₁ (show 0 < e*turn u a z from H.left)
    (by rw [mul_pow,mul_pow,H.sign];linarith only [h₃])
    (by linarith only [mul_le_mul_of_nonneg_left (le_trans (mul_le_mul_of_nonneg_right hax hp.le) h₂) hd.le])
    hd (by linarith only [G.height,G.t_floor])
  have h₇ := coord_dot u a b z
  rw [hua] at h₇
  have h₈ := mul_le_mul_of_nonneg_right h₅ (le_of_lt H.left)
  rw [mul_mul_mul_comm e,← sq,H.sign] at h₈
  apply lt_of_mul_lt_mul_left _ (sq_nonneg D)
  linarith only [h₇,h₈,congrArg (fun v => v*along u a z) hw,mul_lt_mul_of_pos_left h₆ hd]
end

section
lemma HighThird.two_mixed (G : HighThird X D s t) (S : ShortFan X D t) (R : OppositeShort X D s t)
    (hz : z ∈ lastLayer X D s) (H : MidRay e z a x b)
    (ha : a ∈ X) (hb : b ∈ X) (hx : x ∈ X) (hu : u ∈ X)
    (hza : t ≤ dist z a) (hzb : t ≤ dist z b) (hzx : dist z x ≤ t)
    (hzu : dist z u ≤ s) (hua : dist u a = D) (hub : dist u b = s)
    (hux : dist u x = D) : False := by
  have hd₁ : D-t ≤ dist z u := by linarith only [hux,hzx,dist_triangle u z x,dist_comm z u]
  have hd₂ : dist z u ≤ t := G.cap_t (last_X hz) hu (hzu.lt_of_ne fun h =>
    (R hz (G.pin_base hu ha hua) h).not_ge hza)
  have hn : z ≠ u := dist_pos.mp ((sub_pos.mpr (G.lt.trans G.gap)).trans_le hd₁)
  have hab : dist a b = s := by
    apply G.next ha hb (G.cap _ ha _ hb ?_)
    · exact lt_of_not_ge fun h => (G.across_gap hd₁).asymm
        (H.mixed hza hzb hzx G.tpos G.lt G.gap hzu hua hub hux h)
    intro h
    exact G.lt.not_ge (hub.symm.trans_le (S ha hu hb ((dist_comm _ _).trans hua) h))
  have hax : s-t ≤ dist a x := by
    linarith only [dist_triangle a x b,hab,G.two_spread S hu ha hb hx H.left.bc hua hux hub hab]
  have hh := ray_below G.tpos H.left.ac hzx (hzu.trans G.gap.le) hux.ge
  have h₁ := le_of_mul_le_mul_left (hh.trans (ray_above G.tpos hza (hzu.trans G.gap.le) hua.le))
    (mul_pos zero_lt_two G.tpos)
  have h₂ := le_of_mul_le_mul_left (hh.trans (ray_above G.tpos hzb (hzu.trans G.gap.le) (hub.le.trans G.gap.le)))
    (mul_pos zero_lt_two G.tpos)
  have h₃ := along_eq u a b
  rw [hua,hub,hab] at h₃
  have F := H.focus h₁ h₂ hn (by linarith only [h₃,sq_nonneg D])
  have hk := along_eq u b z
  rw [hub,dist_comm u z,dist_comm b z] at hk
  have hl := mul_nonneg (sub_nonneg.mpr hd₁) (sub_nonneg.mpr hd₂)
  have hm := (sq_le_sq₀ G.tpos.le dist_nonneg).mpr hzb
  rcases lt_or_ge (D*t) (s^2) with h|h
  · have hh' := G.cast_bound F hua hub hab hux hax (hzx.trans hza) h
    rw [dist_comm u z] at hh'
    linarith only [hh',hk,hl,hm,mul_le_mul_of_nonneg_right hd₁ (sub_pos.mpr G.lt).le,
      mul_le_mul_of_nonneg_right G.height (add_pos G.positive G.tpos).le]
  have hp := F.farther
  rw [rayProj,rayProj,hua,dist_comm u z,div_lt_div_iff₀ G.pos (dist_pos.mpr hn),
    along_commute u b a] at hp
  apply lt_irrefl (D*(t^2))
  linarith only [hp,congrArg (fun v => dist z u*v) h₃,congrArg (fun v => D*v) hk,
    mul_le_mul_of_nonneg_left hl G.pos.le,mul_le_mul_of_nonneg_left hm G.pos.le,
    mul_le_mul_of_nonneg_left h G.pos.le]
end

section
lemma HighThird.two_partner (G : HighThird X D s t)
    (S : ShortFan X D t) (R : OppositeShort X D s t) (hz : z ∈ lastLayer X D s) (hx : x ∈ X)
    (H : MidRay e z a x b) (ha : a ∈ X) (hb : b ∈ X) (hu : u ∈ X)
    (hza : t ≤ dist z a) (hzb : t ≤ dist z b) (hzx : dist z x ≤ t)
    (hzu : dist z u ≤ s) (hux : dist u x = D) :
    dist u a = D ∧ dist u b = D := by
  have hn : z ≠ u := by rintro rfl;linarith only [hzx,hux,G.lt,G.gap]
  have h₀ := H.support G.tpos hza hzb hzx hn (hzu.trans G.gap.le) hux.ge
    (G.bound _ hu _ ha) (G.bound _ hu _ hb)
  by_cases h : dist u a = D
  · refine ⟨h,?_⟩
    by_contra h'
    have k := G.next hu hb (G.cap _ hu _ hb h') h₀.2
    exact G.two_mixed S R hz H ha hb hx hu hza hzb hzx hzu h k hux
  have k := G.next hu ha (G.cap _ hu _ ha h) h₀.1
  by_cases h' : dist u b = D
  · exact (G.two_mixed S R hz H.rev hb ha hx hu hzb hza hzx hzu h' k hux).elim
  exact (G.middle_bound H hza hzb hzx hzu hux k.le (G.cap _ hu _ hb h')).elim
end

section
structure TwoShape (X : Finset Pt) (D : ℝ) : Prop where
  pair : 2 ≤ components X D
  few : distMult (hubs X D) D ≤ 1
  lone : isolatedD X D ≤ 1

lemma TwoShape.short_chain (H : TwoShape X D) (hd : 0 < D)
    (hu : u ∈ hubs X D) (ha : a ∈ hubs X D) (hb : b ∈ hubs X D)
    (hn : a ≠ b) (hua : dist u a = D) (hub : dist u b = D) : False := by
  have k := between_double_le (singleton_subset_iff.mpr hu) hd
  rw [betweenCount,sum_singleton] at k
  have : distMult ({u} : Finset Pt) D = 0 := by
    apply empty_mult hd
    simp [hd.ne]
  have : 1 < (shell (hubs X D) u D).card := one_lt_card.mpr
    ⟨a,mem_shell.mpr ⟨ha,hua⟩,b,mem_shell.mpr ⟨hb,hub⟩,hn⟩
  have := H.few
  omega

lemma HighThird.close_acute (G : HighThird X D s t) (ha : t ≤ dist z a) (hb : t ≤ dist z b)
    (hab : dist a b ≤ s) : 0 ≤ along z a b := by
  refine ray_acute ha hb ?_ G.tpos
  linarith only [sq_cap hab,(sq_lt_sq₀ (by have := G.positive;positivity)
    (by have := G.tpos;positivity)).mpr G.tight_t,sq_nonneg t]

lemma HighThird.angled_support (G : HighThird X D s t) (hj : 2 ≤ components X D)
    (hz : z ∈ lastLayer X D s) (B : Base (active X D) a b)
    (ha : t ≤ dist z a) (hb : t ≤ dist z b)
    (he : e^2=1) (hs : Spin e z a b) : ∃ x u, Loose X D s a b x u ∧ dist z x = s := by
  obtain ⟨x,u,F,h⟩ := G.free_side hj B he
  obtain ⟨h₁,h₂⟩ := G.arc_split (pin_outer B.left) (pin_outer B.right) (last_X hz) F.hc hs h
  have H := G.wide G.wide_t_sq F.ha F.hb ha hb he h₁ h₂ hs
  have hzu := G.rest_limit (last_rest hz) F.hd
  have hua := (dist_comm _ _).trans_le F.ad_le
  have hub := (dist_comm _ _).trans_le F.bd_le
  have hux := (dist_comm _ _).trans F.cd
  have hx := G.next (last_X hz) F.hc (G.rest_limit (last_rest hz) F.hc)
    (lt_of_not_ge (fun k => G.wide_block H ha hb k hzu hux hua hub))
  exact ⟨x,u,F,hx⟩
end

section
lemma HighThird.low_turn_drop (G : HighThird X D s t) (ha : a ∈ X) (hb : b ∈ X)
    (hza : dist z a = t) (hzb : dist z b = t)
    (h : along z a b < 0) (he : e^2=1) (H : Spin e z a b)
    : 0.87*t^2 ≤ e*turn z a b := by
  have hl := along_eq z a b
  have hc := coords z a b
  rw [hza,hzb] at hl hc
  have k : -along z a b ≤ 0.487*t^2 := by
    linarith only [hl,sq_cap (G.bound _ ha _ hb),
      (sq_le_sq₀ (by have := G.pos;positivity) (by have := G.tpos; positivity)).mpr G.t_floor.le,
      sq_nonneg t]
  apply (sq_le_sq₀ (by positivity) (le_of_lt H)).mp
  rw [mul_pow e,he,one_mul]
  linarith only [hc,(sq_le_sq₀ (neg_nonneg.mpr h.le) (by positivity)).mpr k,
    sq_nonneg (t^2)]

lemma Third.low_turn_small (G : Third X D s t) (hza : dist z a = t) (hzx : dist z x = s)
    (hax : dist a x ≤ s) (he : e^2=1) (hs : 0.72*s ≤ t) :
    0.36*(s*t) ≤ along z a x ∧ e*turn z a x ≤ 0.935*(s*t) := by
  have hl := along_eq z a x
  have hc := coords z a x
  rw [hza,hzx] at hl hc
  have h : 0.36*(s*t) ≤ along z a x := by
    linarith only [hl,sq_cap hax,mul_le_mul_of_nonneg_right hs G.tpos.le]
  have ht := G.tpos
  have hh := G.positive
  refine ⟨h,le_of_sq_le_sq ?_ (by positivity)⟩
  rw [mul_pow e,he,one_mul]
  linarith only [hc,(sq_le_sq₀ (by positivity) ((by positivity : 0 ≤ 0.36*(s*t)).trans h)).mpr h,
    sq_nonneg (s*t)]

lemma HighThird.low_skew (G : HighThird X D s t) (H : WideRay e z a x b)
    (ha : a ∈ X) (hb : b ∈ X) (hza : dist z a = t) (hzb : dist z b = t)
    (hzx : dist z x = s) (hax : dist a x ≤ s) (h : along z a b < 0)
    :
    e*turn z a x*t ≤ e*turn z a b*s + 0.12*(e*turn z x b*t) := by
  have ht := G.tpos
  have hh := G.positive
  have k := G.low_turn_drop ha hb hza hzb h H.sign H.span
  obtain ⟨l,m⟩ := G.low_turn_small hza hzx hax H.sign (by linarith only [G.height,G.t_floor,ht])
  have pos := mul_pos (show 0 < e*turn z x b from H.right) ht
  by_cases h₀ : -along z a b ≤ 0.33*t^2
  · have k' : 0.94*t^2 ≤ e*turn z a b := by
      apply (sq_le_sq₀ (by positivity) (le_of_lt H.span)).mp
      rw [mul_pow e,H.sign]
      have hc := coords z a b
      rw [hza,hzb] at hc
      linarith only [hc,(sq_le_sq₀ (neg_nonneg.mpr h.le) (by positivity)).mpr h₀,sq_nonneg (t^2)]
    linarith only [mul_le_mul_of_nonneg_right k' hh.le,mul_le_mul_of_nonneg_right m ht.le,
      pos,mul_pos hh (sq_pos_of_pos ht)]
  by_cases h' : e*turn z a x ≤ 0.87*(s*t)
  · linarith only [mul_le_mul_of_nonneg_right k hh.le,mul_le_mul_of_nonneg_right h' ht.le,pos]
  have n : 0.59*(s*t) ≤ e*turn z x b := by
    have h₁ := spin_dot e z a a x b
    rw [along_last,hza] at h₁
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos ht)
    linarith only [h₁,mul_le_mul k l (by positivity) (le_of_lt H.span),
      mul_le_mul (lt_of_not_ge h').le (lt_of_not_ge h₀).le (by positivity) (le_of_lt H.left),
      mul_pos hh (pow_pos ht 3)]
  linarith only [mul_le_mul_of_nonneg_right k hh.le,mul_le_mul_of_nonneg_right m ht.le,
    mul_le_mul_of_nonneg_right n ht.le,mul_pos hh (sq_pos_of_pos ht)]
end

section
lemma HighThird.all_obtuse_pin (G : HighThird X D s t) (H : WideRay e z a x b)
    (ha : a ∈ X) (hb : b ∈ X) (hza : dist z a = t) (hzb : dist z b = t)
    (hzx : dist z x = s) (hax : dist a x ≤ s) (h : along z a b < 0)
    (hzu : dist z u ≤ s) (hux : dist u x = D)
    (hua : dist u a ≤ t) (hub : dist u b ≤ s) : False := by
  rcases le_or_gt (3*D) (5*t) with hs|hs
  · exact G.obtuse_pin H ha hb hza hzb hzx hax h hs hzu hux hua hub
  have ht := G.tpos
  have h₁ := G.low_skew H ha hb hza hzb hzx hax h
  have hd : 0.24*t < dist z u := by
    linarith only [dist_triangle u z x,dist_comm z u,hux,hzx,hs,G.height,ht]
  have hp := lt_trans (show 0 < 0.24*t by positivity) hd
  have h₂ := G.s_proj hzx hux hza.ge (hua.trans G.lt.le) hzu
  have h₃ := G.s_proj hzx hux hzb.ge hub hzu
  have hh : 0.12*dist z u < rayProj z u a := by
    have hl := along_eq z u a
    have hk := rayProj_eq (u:=u) H.span.ab
    rw [hza] at hl hk
    apply lt_of_mul_lt_mul_left _ ht.le
    linarith only [hl,hk,sq_cap hua,mul_lt_mul_of_pos_right hd hp]
  have hn := H.lower ((show 0 < 0.12*dist z u by positivity).trans hh) h₂ h₃
  have hb' : -(dist z u) ≤ rayProj z u x := by
    apply le_of_mul_le_mul_left _ (dist_pos.mpr H.left.ac)
    rw [rayProj_eq H.left.ac]
    linarith only [along_lower z u x]
  have he := H.balance u
  rw [hza,hzb,hzx] at he
  have hc : -0.12*rayProj z u x < rayProj z u a := by linarith only [hh,hb']
  linarith only [he,mul_le_mul_of_nonpos_right h₁ hn.le,
    mul_lt_mul_of_pos_left hc (mul_pos (show 0 < e*turn z x b from H.right) ht),
    mul_le_mul_of_nonneg_left h₃ (mul_pos (show 0 < e*turn z a x from H.left) ht).le]
end

section
lemma Third.short_fans (G : Third X D s t) (h : 6 ≤ (spine X D).card) : ShortFan X D t := by
  intro u a b hu ha hb hua hub
  apply G.cap_t ha hb
  by_contra! hab
  have vu := mem_pin hu ha hua
  have va := mem_pin' hu ha hua
  have vb := mem_pin' hu hb hub
  let H := shell (spine X D) u D
  let A := shell (spine X D) a D
  let B := shell (spine X D) b D
  have sub : spine X D ⊆ H ∪ (A ∪ B) := by
    intro x hx
    by_cases h : x = b
    · subst x
      exact mem_union_left _ (mem_shell.mpr ⟨hx,hub⟩)
    have k := G.triangle_cover vu va vb hua (G.gap.le.trans_eq hub.symm) hab (spine_sub hx) h
    simpa only [H,A,B,mem_union,mem_shell,hx,true_and] using k
  have uu := G.hubs_spine (hub_of hu ha hb (dist_pos.mp (G.positive.trans_le hab)) hua hub)
  have k : 1 ≤ (A ∩ B).card := card_pos.mpr ⟨u,mem_inter.mpr
    ⟨mem_shell.mpr ⟨uu,(dist_comm _ _).trans hua⟩,mem_shell.mpr ⟨uu,(dist_comm _ _).trans hub⟩⟩⟩
  have := (card_le_card sub).trans (card_union_le _ _)
  have := card_union_add_card_inter A B
  have : H.card ≤ 2 := G.spine_two hu
  have : A.card ≤ 2 := G.spine_two ha
  have : B.card ≤ 2 := G.spine_two hb
  omega

lemma HighThird.short_dot (G : HighThird X D s t) (hub : dist u b ≤ t)
    (hzb : t ≤ dist z b)
    (h₁ : Spin e z u a) (h₂ : Spin e z a b) (he : e^2=1)
    (hn : along z a u < 0) :
    2*along z a b < -dist z u*dist z a := by
  have hr : 0 < dist z u := dist_pos.mpr h₁.ab
  have hp : 0 < dist z a := dist_pos.mpr h₂.ab
  have h₃ := coord_dot z a u b
  have h₄ := along_eq z u b
  have h₅ : dist z u^2 ≤ 2*along z u b := by
    linarith only [h₄,sq_cap hub,(sq_le_sq₀ G.tpos.le dist_nonneg).mpr hzb]
  have h₆ : turn z a u*turn z a b < 0 := by
    have hk := mul_pos (show 0 < e*turn z u a from h₁) (show 0 < e*turn z a b from h₂)
    rw [mul_mul_mul_comm,← sq,he,one_mul,turn_swap z u a,neg_mul] at hk
    linarith only [hk]
  by_contra! k
  linarith only [h₃,h₆,mul_le_mul_of_nonneg_left h₅ (sq_nonneg (dist z a)),
    mul_le_mul_of_nonpos_left k hn.le,mul_le_mul_of_nonneg_right (along_lower z a u)
      (mul_nonneg hr.le hp.le)]
end

section
lemma WideRay.tilt (H : WideRay e z a x b)
    (ht : 0 < t) (h₁ : t ≤ dist z a) (h₂ : t ≤ dist z b) (h₃ : dist z x ≤ t)
    (hd : dist z u ≤ D) (hn : z ≠ u) (hux : dist u x = D)
    (hua : dist u a ≤ D) (hub : dist u b ≤ t) (hub' : dist u b ≤ D) :
    Spin e z u a ∧ along z a u < 0 := by
  have h := ray_below ht H.left.ac h₃ hd hux.ge
  have p := le_of_mul_le_mul_left (h.trans (ray_above ht h₁ hd hua)) (mul_pos zero_lt_two ht)
  have q := le_of_mul_le_mul_left (h.trans (ray_above ht h₂ hd hub')) (mul_pos zero_lt_two ht)
  have h' := ray_pos hn (hub.trans h₂)
  have r := H.rev.lower h' q p
  have k : rayProj z u a < 0 := by
    by_contra! hk
    linarith only [H.balance u,mul_nonneg
        (mul_nonneg (le_of_lt H.right) (dist_nonneg (x:=z) (y:=a))) hk,
      mul_pos (mul_pos (show 0 < e*turn z a x from H.left) (dist_pos.mpr H.span.ac)) h',
      mul_neg_of_pos_of_neg (mul_pos (show 0 < e*turn z a b from H.span) (dist_pos.mpr H.left.ac)) r]
  exact ⟨spin_negative H.sign H.left k p,by
    rw [along_commute,← rayProj_eq H.span.ab]
    exact mul_neg_of_pos_of_neg (dist_pos.mpr H.span.ab) k⟩

lemma HighThird.no_span_tt (G : HighThird X D s t) (ha : a ∈ X) (hb : b ∈ X)
    (hua : dist u a = D) (hub : dist u b ≤ t) (hux : dist u x = D)
    (hza : dist z a = t) (hzb : dist z b = t) (hzx : dist z x ≤ t)
    (he : e^2=1) (h : Spin e z a b) (h₁ : Spin e z u a)
    (h₂ : along z a b < 0) (hax : D-s ≤ dist a x) : False := by
  have ht := G.tpos
  have hD := G.pos
  have h₃ : D-t ≤ dist z u := by linarith only [dist_triangle u z x,dist_comm z u,hux,hzx]
  have h₄ := dist_pos.mpr h₁.ab
  have h₅ := along_eq u a z
  rw [hua,dist_comm a z,hza] at h₅
  have low := perpendicular_move hua hux (hzx.trans_eq hza.symm)
    (by linarith only [h₅,sq_nonneg (dist u z),
      (sq_lt_sq₀ ht.le hD.le).mpr (G.lt.trans G.gap)]) he h₁.rot
  rw [dist_comm u z,← turn_cycle z u a] at low
  have h₆ := G.low_turn_drop ha hb hza hzb h₂ he h
  have hv := mul_le_mul (le_trans (mul_le_mul_of_nonneg_right hax h₄.le) low)
    h₆ (by positivity) (mul_nonneg (by norm_num) (le_of_lt h₁))
  rw [mul_assoc 2,mul_mul_mul_comm e,← sq,he] at hv
  have hx := coord_dot z a u b
  have hy := along_eq z u b
  have hz := along_eq z a b
  have hl := along_lower z a u
  rw [hza,turn_swap z a u] at hx
  rw [hzb] at hy
  rw [hza,hzb] at hz
  rw [hza] at hl
  have hp : dist z u^2 ≤ 2*along z u b := by linarith only [hy,sq_cap hub]
  have hk : t*(dist z u+0.87*(D-s)) ≤ D^2-2*t^2 := by
    apply le_of_mul_le_mul_left _ (mul_pos ht h₄)
    linarith only [hx,hv,mul_le_mul_of_nonpos_right hl h₂.le,
      mul_le_mul_of_nonneg_left hp (sq_nonneg t),
      mul_le_mul_of_nonneg_left (sq_cap (G.bound _ ha _ hb)) (mul_pos ht h₄).le,
      congrArg (fun w => t*dist z u*w) hz]
  linarith only [hk,mul_le_mul_of_nonneg_left h₃ ht.le,mul_le_mul_of_nonneg_left G.height ht.le,
    mul_lt_mul_of_pos_left G.t_floor hD,(sq_lt_sq₀ (by positivity) ht.le).mpr G.t_floor,sq_pos_of_pos hD]
end

section
namespace HighThird
variable (G : HighThird X D s t)
include G

lemma tangent_far (H : WideRay e z a x b) (hz : z ∈ lastLayer X D s)
    (ha : a ∈ X) (hb : b ∈ X) (hx : x ∈ X) (hu : u ∈ X) (hab : dist a b = D)
    (hza : t ≤ dist z a) (hzb : t ≤ dist z b) (hzx : dist z x ≤ t)
    (hux : dist u x = D) (hua : dist u a = D) (hub : dist u b ≤ t) : False := by
  have hn : z ≠ u := by rintro rfl; linarith only [hux,hzx,G.lt,G.gap]
  have hzu := G.rest_limit (last_rest hz) hu
  obtain ⟨h₁,h₂⟩ := H.tilt G.tpos hza hzb hzx (hzu.trans G.gap.le) hn hux hua.le hub
    (hub.trans (G.lt.trans G.gap).le)
  have h₃ := G.short_dot hub hzb h₁ H.span H.sign h₂
  have h₄ : D-t ≤ dist z u := by linarith only [dist_triangle u z x,hux,hzx,dist_comm z u]
  have h₅ := along_eq z a b
  rw [hab] at h₅
  have hh : dist z a^2 + dist z b^2 < s^2+t^2 := by
    linarith only [h₃,h₄,h₅,mul_le_mul h₄ hza G.tpos.le dist_nonneg,G.strong_ratio,
      mul_lt_mul_of_pos_left G.t_floor G.pos,sq_pos_of_pos G.pos]
  have h₆ := (G.cap_t (last_X hz) ha ((sq_lt_sq₀ dist_nonneg G.positive.le).mp (by
    linarith only [hh,(sq_le_sq₀ G.tpos.le dist_nonneg).mpr hzb]))).antisymm hza
  have h₇ := (G.cap_t (last_X hz) hb ((sq_lt_sq₀ dist_nonneg G.positive.le).mp (by
    linarith only [hh,(sq_le_sq₀ G.tpos.le dist_nonneg).mpr hza]))).antisymm hzb
  have h₈ : dist x b ≤ s := G.cap _ hx _ hb fun h =>
    G.no_four hu hb ha hx (by rintro rfl; exact H.span.skew h₁)
      H.left.bc hua hux ((dist_comm _ _).trans hab) ((dist_comm _ _).trans h)
  exact G.no_span_tt ha hb hua hub hux h₆ h₇ hzx H.sign H.span h₁
    (by linarith only [h₃,mul_pos (dist_pos.mpr hn) (dist_pos.mpr H.span.ab)])
    (by linarith only [dist_triangle a x b,hab,h₈])

lemma wide_obstacle (S : ShortFan X D t) (H : WideRay e z a x b)
    (hz : z ∈ lastLayer X D s) (B : Base (active X D) a b)
    (hx : x ∈ active X D) (hza : t ≤ dist z a) (hzb : t ≤ dist z b) :
    dist z x = s := by
  obtain ⟨u,hu,hxu⟩ := active_support hx
  have hux := (dist_comm u x).trans hxu
  have ha := active_sub B.left
  have hb := active_sub B.right
  have V := active_sub hu
  apply G.next (last_X hz) (active_sub hx) (G.rest_limit (last_rest hz) (active_sub hx))
  by_contra! h
  by_cases ha' : dist u a = D
  · exact G.tangent_far H hz ha hb (active_sub hx) V (G.base_pin B) hza hzb h hux ha'
      (S ha V hb ((dist_comm _ _).trans ha') (G.base_pin B))
  by_cases hb' : dist u b = D
  · exact G.tangent_far H.rev hz hb ha (active_sub hx) V (G.base_pin B.flip) hzb hza h hux hb'
      (S hb V ha ((dist_comm _ _).trans hb') (G.base_pin B.flip))
  exact G.wide_block H hza hzb h (G.rest_limit (last_rest hz) V) hux
    (G.cap _ V _ ha ha') (G.cap _ V _ hb hb')

end HighThird
end

section
namespace HighThird
variable (G : HighThird X D s t)
include G

lemma obstacle_pin (S : ShortFan X D t) (hz : z ∈ lastLayer X D s)
    (B : Base (active X D) a b) (ha : t ≤ dist z a) (hb : t ≤ dist z b)
    (he : e^2=1) (hs : Spin e z a b)
    (hx : x ∈ active X D) (h : Spin e a x b) : dist z x = s := by
  obtain ⟨h₁,h₂⟩ := G.arc_split (pin_outer B.left) (pin_outer B.right) (last_X hz) (active_sub hx) hs h
  exact G.wide_obstacle S
    (G.wide G.wide_t_sq (active_sub B.left) (active_sub B.right) ha hb he h₁ h₂ hs)
    hz B hx ha hb

lemma has_obstacle (S : ShortFan X D t) (hz : z ∈ lastLayer X D s)
    (B : Base (active X D) a b) (ha : t ≤ dist z a) (hb : t ≤ dist z b)
    (he : e^2=1) (hs : Spin e z a b) :
    ∃ x ∈ active X D, Spin e a x b ∧ dist z x = s := by
  by_contra! h
  refine G.pins_paired.no_side (e:=e) ⟨G.held,he,B.left,B.right,B.ne,?_⟩ B
  intro x hx hax hbx
  exact (G.held.spin_or he B.left B.right hx B.ne hax hbx).resolve_right
    fun k => h x hx k (G.obstacle_pin S hz B ha hb he hs hx k)

lemma triple_turn (S : ShortFan X D t) (hz : z ∈ lastLayer X D s)
    (U : Base (active X D) u a) (V : Base (active X D) u c) (B : Base (active X D) a b)
    (hac : a ≠ c) (hza : dist z a = t) (hzb : dist z b = t)
    (hzc : dist z c = t) (hzu : dist z u ≤ t) (ht : along z a b < 0) : False := by
  have hu := active_sub U.left
  have ha := active_sub B.left
  have hb := active_sub B.right
  have hc := active_sub V.right
  have hn := (active_ne_rest U.left (last_rest hz)).symm
  have hua := G.base_pin U
  have hub := S ha hu hb (G.base_pin U.flip) (G.base_pin B)
  have hne : u ≠ b := by
    intro hu'
    have h₁ := along_eq z a b
    rw [hza,hzb,G.base_pin B] at h₁
    have h₂ := corner_sq hac hn hza hzc hua (G.base_pin V)
    rw [hu',hzb] at h₂
    have he := mul_le_mul_of_nonneg_right (sq_cap (G.bound _ ha _ hc)) (sq_nonneg t)
    linarith only [h₂,he,mul_lt_mul_of_pos_right (show D^2 < 3*t^2 by
      linarith only [(sq_lt_sq₀ (by have := G.pos;positivity) G.tpos.le).mpr G.t_floor,sq_pos_of_pos G.pos]) (sq_pos_of_pos G.pos)]
  have hcb : dist c b ≤ s := G.cap _ hc _ hb fun k =>
    G.no_four hu hb ha hc hne
      hac hua (G.base_pin V) (G.base_pin B.flip) ((dist_comm _ _).trans k)
  obtain ⟨he,hf⟩ := diam_side hac hn hza hzc hua (G.base_pin V)
  have hk := coord_dot z u a b
  have hm := coord_dot z u c b
  have hf' : turn z u c = -turn z u a := by linarith only [hf]
  rw [← he,hf'] at hm
  have h₁ := along_eq z u a
  have h₂ := along_eq z u b
  have h₃ := along_eq z a b
  have h₄ := along_eq z c b
  rw [hza,hua] at h₁
  rw [hzb] at h₂
  rw [hza,hzb,G.base_pin B] at h₃
  rw [hzc,hzb] at h₄
  have hr := sq_pos_of_pos (dist_pos.mpr hn)
  have hx : 0 ≤ along z u b-dist z u^2/2 := by linarith only [h₂,sq_cap hub]
  have hy : along z u a < 0 := by linarith only [sq_cap hzu,ht,h₁,h₃]
  have hv : along z u a < along z a b + along z c b := by
    linarith only [h₁,h₃,h₄,sq_cap hcb,sq_cap hzu,
      (sq_lt_sq₀ (by have := G.positive;positivity) (by have := G.tpos; positivity)).mpr G.tight_t,
      sq_nonneg t]
  linarith only [hk,hm,mul_nonpos_of_nonpos_of_nonneg hy.le hx,mul_lt_mul_of_pos_left hv hr]

end HighThird
end

section
lemma HighThird.inner_partner (G : HighThird X D s t)
    (mix : ∀ ⦃a b z⦄, a ∈ X → b ∈ X → z ∈ X → dist a b = D → dist a z = s → dist b z ≤ t)
    (H : MidRay e z a x b) (ha : a ∈ X) (hb : b ∈ X) (hu : u ∈ X)
    (hza : t ≤ dist z a) (hzb : t ≤ dist z b) (hzx : dist z x ≤ t)
    (hzu : dist z u ≤ s) (hux : dist u x = D) :
    dist u a = D ∧ dist u b = D := by
  have hn : z ≠ u := by rintro rfl;linarith only [hzx,hux,G.lt,G.gap]
  have h₀ := H.support G.tpos hza hzb hzx hn (hzu.trans G.gap.le) hux.ge
    (G.bound _ hu _ ha) (G.bound _ hu _ hb)
  have hd := G.across_gap (show D-t ≤ dist z u by
    linarith only [hux,hzx,dist_triangle u z x,dist_comm z u])
  by_cases h : dist u a = D
  · refine ⟨h,?_⟩
    by_contra h'
    have k := G.next hu hb (G.cap _ hu _ hb h') h₀.2
    exact hd.asymm (H.mixed hza hzb hzx G.tpos G.lt G.gap hzu h k hux (mix hu ha hb h k))
  have k := G.next hu ha (G.cap _ hu _ ha h) h₀.1
  by_cases h' : dist u b = D
  · exact (hd.asymm (H.rev.mixed hzb hza hzx G.tpos G.lt G.gap hzu h' k hux (mix hu hb ha h' k))).elim
  exact (G.middle_bound H hza hzb hzx hzu hux k.le (G.cap _ hu _ hb h')).elim

structure LocalRay (X : Finset Pt) (D s t : ℝ) : Prop extends HighThird X D s t where
  shape : ∀ ⦃z a b⦄, z ∈ lastLayer X D s → Base (active X D) a b →
    dist z a = t → dist z b = t → along z a b < 0 →
    ShortFan X D t ∧ (Dry X D s → TwoShape X D ∨ (components X D = 1 ∧ 0.775*D ≤ s))
  s_other : ∀ ⦃z a b⦄, z ∈ lastLayer X D s → Base (active X D) a b →
    dist z a = s → dist z b < t
  middle_partner : ∀ ⦃z a b x u e⦄, z ∈ lastLayer X D s → x ∈ X → MidRay e z a x b → a ∈ X → b ∈ X → u ∈ X →
    t ≤ dist z a → t ≤ dist z b → dist z x ≤ t → dist z u ≤ s → dist u x = D →
    dist u a = D ∧ dist u b = D

lemma HighThird.wet_ray (G : HighThird X D s t) (hr : ¬ Dry X D s)
    (hj : 2 ≤ components X D) : LocalRay X D s t := by
  refine ⟨G,?_,?_,fun _ _ _ _ _ _ _ _ => G.inner_partner (fun _ _ _ => G.wet_mixed hr)⟩
  · intro z a b hz B hza hzb h
    exact (G.gap.not_ge ((G.base_pin B).symm.trans_le (G.wet_ends hr hj hz (active_sub B.left)
      (active_sub B.right) hza.ge hzb.ge))).elim
  intro z a b hz B hza
  by_contra! hzb
  exact G.gap.not_ge ((G.base_pin B).symm.trans_le (G.wet_ends hr hj hz (active_sub B.left)
    (active_sub B.right) (G.lt.le.trans_eq hza.symm) hzb))

lemma HighField.local_ray (G : HighField X D s t) : LocalRay X D s t :=
  ⟨G.toHighThird,fun _ _ _ _ B ha hb h => (h.not_ge (G.acute (active_sub B.left)
    (active_sub B.right) ha.ge hb.ge)).elim,fun _ _ _ => G.s_other,fun _ _ _ _ _ _ _ _ => G.middle_partner⟩

lemma HighThird.ray_of_two (G : HighThird X D s t) (K : TwoShape X D) : LocalRay X D s t := by
  have S : ShortFan X D t := fun _ _ _ => G.two_fan_short K.pair
  have R : OppositeShort X D s t := fun _ _ _ => G.two_side K.pair
  exact ⟨G,fun _ _ _ _ _ _ _ _ => ⟨S,fun _ => .inl K⟩,R,fun _ _ _ _ _ _ hz hx => G.two_partner S R hz hx⟩

namespace LocalRay
variable (G : LocalRay X D s t)
include G

lemma s_angle (hz : z ∈ lastLayer X D s) (ha : a ∈ X) (hb : b ∈ X)
    (hza : dist z a = s) (hzb : t ≤ dist z b) : 0 ≤ along z a b :=
  G.close_acute (G.lt.le.trans_eq hza.symm) hzb
    (G.cap _ ha _ hb fun h => (G.s_other hz (G.pin_base ha hb h) hza).not_ge hzb)

lemma s_angle' (hz : z ∈ lastLayer X D s) (ha : a ∈ X) (hb : b ∈ X)
    (hza : t ≤ dist z a) (hzb : dist z b = s) : 0 ≤ along z a b := by
  rw [along_commute]
  exact G.s_angle hz hb ha hzb hza

lemma skew_diameter (ha : a ∈ X) (hb : b ∈ X)
    (hza : t ≤ dist z a) (hzb : t ≤ dist z b) (h : along z a b < 0) :
    Base (active X D) a b :=
  G.pin_base ha hb (Classical.byContradiction fun k => h.not_ge (G.close_acute hza hzb (G.cap _ ha _ hb k)))

lemma no_middle (H : MidRay e z a x b) (ha : a ∈ X) (hb : b ∈ X)
    (hz : z ∈ lastLayer X D s) (hx : x ∈ outer X D s)
    (hza : dist z a = t) (hzx : dist z x = t) (hzb : dist z b = t) : False := by
  rcases mem_union.mp hx with h|h
  · obtain ⟨u,hu,hxu⟩ := active_support h
    have hn : z ≠ u := by rintro rfl;exact (mem_sdiff.mp (last_rest hz)).2 hu
    have hux := (dist_comm u x).trans hxu
    have hzu := G.rest_limit (last_rest hz) (active_sub hu)
    have hh := G.middle_partner hz (outer_X hx) H ha hb (active_sub hu) hza.ge hzb.ge hzx.le hzu hux
    exact H.circle G.tpos hza hzb hzx hn (hzu.trans G.gap.le) hux hh.1 hh.2
  exact G.inner_three H ha hb hz h hza hzx hzb

lemma two_dirs (ha : a ∈ X) (hb : b ∈ X) (hza : dist z a = t) (hzb : dist z b = t)
    (hn : a ≠ b) : turn z a b ≠ 0 :=
  cone_ne hza hzb hn ((sq_lt_sq₀ dist_nonneg (by have := G.tpos; positivity)).mp (by
    linarith only [sq_cap (G.bound _ ha _ hb),(sq_le_sq₀ (by have := G.pos;positivity) (by have := G.tpos;positivity)).mpr G.t_floor.le,sq_pos_of_pos G.tpos]))

lemma unused_angle (hz : z ∈ unused X D s) (ha : a ∈ X) (hb : b ∈ X)
    (hza : dist z a = t) (hzb : dist z b = t) : 0 ≤ along z a b := by
  by_contra! h
  have B := G.skew_diameter ha hb hza.ge hzb.ge h
  have k := G.shape (unused_last hz) B hza hzb h
  obtain ⟨_,he,hs⟩ := dir_of_ne (G.two_dirs ha hb hza hzb B.ne)
  obtain ⟨_,hv,_,hx⟩ := G.has_obstacle k.1 (unused_last hz) B hza.ge hzb.ge he hs
  exact (G.unused_lt hz (active_sub hv)).ne hx

lemma bracket (hz : z ∈ unused X D s) (ha : a ∈ outer X D s) (hb : b ∈ outer X D s)
    (hx : x ∈ lastLayer X D s) (hn : a ≠ b)
    (hza : dist z a = t) (hzb : dist z b = t) (hzx : dist z x = t) :
    ∃ e, MidRay e z a x b := by
  have aa := outer_X ha
  have bb := outer_X hb
  have xx := last_X hx
  obtain ⟨e,H|H|H⟩ := middle_three (G.two_dirs aa xx hza hzx (outer_ne_last ha hx))
    (G.two_dirs aa bb hza hzb hn) (G.two_dirs xx bb hzx hzb (outer_ne_last hb hx).symm)
    (G.unused_angle hz aa xx hza hzx) (G.unused_angle hz aa bb hza hzb) (G.unused_angle hz xx bb hzx hzb)
  · exact ⟨e,H⟩
  · exact (G.no_middle H xx aa (unused_last hz) hb hzx hzb hza).elim
  exact (G.no_middle H bb xx (unused_last hz) ha hzb hza hzx).elim

lemma between_ne (hz : z ∈ unused X D s) (ha : a ∈ outer X D s) (hb : b ∈ outer X D s)
    (hx : x ∈ lastLayer X D s) (hn : a ≠ b)
    (hza : dist z a = t) (hzb : dist z b = t) (hzx : dist z x = t)
    (hy : y ∈ lastLayer X D s) (hne : z ≠ y) (hya : t ≤ dist y a) (hyb : t ≤ dist y b) :
    False := by
  obtain ⟨e,H⟩ := G.bracket hz ha hb hx hn hza hzb hzx
  have hl := G.last_diam (unused_last hz) hy
  exact (H.barrier G.tpos hza.le hzb.le hzx.ge hne hl (by linarith only [hl,G.tpos])
    le_rfl hya hyb).not_ge (G.last_diam hy hx)

end LocalRay
end

section
structure LocalThirdMark (X : Finset Pt) (D s t e : ℝ) (z a b : Pt) : Prop extends LocalRay X D s t where
  hz : z ∈ unused X D s
  ha : a ∈ outer X D s
  hb : b ∈ outer X D s
  za : dist z a = t
  zb : dist z b = t
  face : Spin e z a b
  sign : e^2=1
  extra : ∃ x ∈ lastLayer X D s, dist z x = t

namespace LocalRay
variable (G : LocalRay X D s t)
include G

lemma clear_s (hz : z ∈ unused X D s) (ha : a ∈ outer X D s) (hb : b ∈ outer X D s)
    (hx : x ∈ lastLayer X D s) (hn : a ≠ b)
    (hza : dist z a = t) (hzb : dist z b = t) (hzx : dist z x = t)
    (hu : u ∈ outer X D s) (hua : s ≤ dist u a) (hub : s ≤ dist u b) : False := by
  obtain ⟨e,H⟩ := G.bracket hz ha hb hx hn hza hzb hzx
  have hl := G.rest_limit (last_rest (unused_last hz)) (outer_X hu)
  have hu' := G.rest_limit (last_rest hx) (outer_X hu)
  rw [dist_comm] at hu'
  exact (H.tight_barrier G.tpos hza.le hzb.le hzx.ge (outer_ne_last hu (unused_last hz)).symm hl
    (by linarith only [hl,G.tight_t]) G.lt.le hua hub).not_ge hu'

lemma clear_t (hz : z ∈ unused X D s) (ha : a ∈ outer X D s) (hb : b ∈ outer X D s)
    (hx : x ∈ lastLayer X D s) (hn : a ≠ b)
    (hza : dist z a = t) (hzb : dist z b = t) (hzx : dist z x = t)
    (hu : u ∈ innerEnds X D s) (hua : t ≤ dist u a) (hub : t ≤ dist u b) : False := by
  obtain ⟨e,H⟩ := G.bracket hz ha hb hx hn hza hzb hzx
  have hl := G.last_limit (unused_last hz) (inner_rest hu)
  have hu' := G.last_limit hx (inner_rest hu)
  rw [dist_comm] at hu'
  exact (H.tight_barrier G.tpos hza.le hzb.le hzx.ge (outer_ne_last (inner_outer hu) (unused_last hz)).symm hl
    (by linarith only [hl,G.tpos]) le_rfl hua hub).not_ge hu'

lemma outer_focus (H : MidRay e z a x b)
    (ha : a ∈ X) (hb : b ∈ X) (hz : z ∈ lastLayer X D s) (hx : x ∈ outer X D s)
    (hza : t ≤ dist z a) (hzb : t ≤ dist z b) (hzx : dist z x ≤ t) :
    ∃ u ∈ outer X D s, s ≤ dist u a ∧ s ≤ dist u b := by
  rcases mem_union.mp hx with hv|hr
  · obtain ⟨u,hu,hxu⟩ := active_support hv
    obtain ⟨hua,hub⟩ := G.middle_partner hz (outer_X hx) H ha hb (active_sub hu) hza hzb hzx
      (G.rest_limit (last_rest hz) (active_sub hu)) ((dist_comm _ _).trans hxu)
    exact ⟨u,pin_outer hu,G.gap.le.trans_eq hua.symm,G.gap.le.trans_eq hub.symm⟩
  obtain ⟨u,hu,_,hua,hub⟩ := G.inner_focus H ha hb hz hr hza hzb
  exact ⟨u,inner_outer hu,hua.ge,hub.ge⟩

end LocalRay

namespace LocalThirdMark
variable (H : LocalThirdMark X D s t e z a b)
include H

lemma rev : LocalThirdMark X D s t (-e) z b a :=
  ⟨H.toLocalRay,H.hz,H.hb,H.ha,H.zb,H.za,H.face.rev,sign_neg H.sign,H.extra⟩

lemma clean (hu : u ∈ outer X D s) (hua : s ≤ dist u a) (hub : s ≤ dist u b) : False := by
  obtain ⟨x,hx,h⟩ := H.extra
  exact H.clear_s H.hz H.ha H.hb hx H.face.bc H.za H.zb h hu hua hub

lemma step : Step (outer X D s) e a b := by
  refine ⟨H.outer_held,H.sign,H.ha,H.hb,H.face.bc,?_⟩
  intro x hx hax hbx
  apply (H.outer_held.spin_or H.sign H.ha H.hb hx H.face.bc hax hbx).resolve_right
  intro h
  have hl := H.unused_le H.hz (outer_X hx)
  have F : DiskCap z t e a b x := ⟨H.tpos,H.za,H.zb,hl,H.face,h⟩
  have G : MidRay e z a x b := ⟨H.sign,F.left,F.right,H.face,
    H.unused_angle H.hz (outer_X H.ha) (outer_X H.hb) H.za H.zb⟩
  obtain ⟨u,hu,hua,hub⟩ := H.outer_focus G (outer_X H.ha) (outer_X H.hb) (unused_last H.hz)
    hx H.za.ge H.zb.ge hl
  exact H.clean hu hua hub

lemma jump : ∃ p q, Jump (outer X D s) e a b p q := by
  rcases H.outer_paired.shared H.step with ⟨p,A,B⟩|h
  · exact (H.clean A.right (H.base_s A.toBase.flip) (H.base_s B.toBase.flip)).elim
  exact h

lemma short (hu : u ∈ innerEnds X D s) (hua : t ≤ dist u a) : dist u b < t := by
  obtain ⟨x,hx,h⟩ := H.extra
  exact lt_of_not_ge fun h' =>
    H.clear_t H.hz H.ha H.hb hx H.face.bc H.za H.zb h hu hua h'

lemma unique (hy : y ∈ lastLayer X D s) (hya : t ≤ dist y a) (hyb : t ≤ dist y b) :
    z = y := by
  obtain ⟨x,hx,h⟩ := H.extra
  by_contra hn
  exact H.between_ne H.hz H.ha H.hb hx H.face.bc H.za H.zb h hy hn hya hyb

end LocalThirdMark
end

section

structure LocalReach (X : Finset Pt) (D s t e : ℝ) (z a b : Pt) : Prop extends LocalRay X D s t where
  hz : z ∈ lastLayer X D s
  va : a ∈ active X D
  hb : b ∈ outer X D s
  za : dist z a = s
  zb : dist z b = t
  face : Spin e z a b
  sign : e^2=1

lemma LocalRay.reach (G : LocalRay X D s t)
    (hz : z ∈ lastLayer X D s) (ha : a ∈ X) (hb : b ∈ outer X D s)
    (hza : dist z a = s) (hzb : dist z b = t) :
    ∃ e, LocalReach X D s t e z a b := by
  have h : dist a b ≤ s := by
    apply G.cap _ ha _ (outer_X hb)
    intro hd
    exact (G.s_other hz (G.pin_base ha (outer_X hb) hd) hza).ne hzb
  have hn : a ≠ b := by rintro rfl;exact G.lt.ne (hzb.symm.trans hza)
  obtain ⟨e,he,h⟩ := dir_of_ne (G.outer_insert hz ha hza hb h hn)
  exact ⟨e,G,hz,last_pin hz ha hza,hb,hza,hzb,h,he⟩

namespace LocalReach
variable (F : LocalReach X D s t e z a b)
include F

lemma ha : a ∈ outer X D s := pin_outer F.va
lemma xa : a ∈ X := active_sub F.va
lemma xb : b ∈ X := outer_X F.hb
lemma xz : z ∈ X := last_X F.hz

lemma ab : dist a b ≤ s :=
  F.cap _ F.xa _ F.xb fun h => (F.s_other F.hz (F.pin_base F.xa F.xb h) F.za).ne F.zb

lemma middle (hx : x ∈ outer X D s) (h : Spin e a x b) : MidRay e z a x b := by
  obtain ⟨h₁,h₂⟩ := F.arc_split F.ha F.hb F.xz (outer_X hx) F.face h
  exact ⟨F.sign,h₁,h₂,F.face,F.s_angle F.hz F.xa F.xb F.za F.zb.ge⟩

lemma sweep (hx : x ∈ outer X D s) (h : Spin e a x b) (hxs : dist z x ≠ s) :
    ∃ u, Base (active X D) u a ∧ Base (active X D) u x ∧ Base (active X D) u b := by
  have H := F.middle hx h
  rcases mem_union.mp hx with hv|hr
  · obtain ⟨u,hu,hxu⟩ := active_support hv
    have hux := (dist_comm _ _).trans hxu
    have ht := F.cap_t F.xz (outer_X hx)
      ((F.rest_limit (last_rest F.hz) (outer_X hx)).lt_of_ne hxs)
    obtain ⟨hua,hub⟩ := F.middle_partner F.hz (outer_X hx) H F.xa F.xb (active_sub hu)
      (F.lt.le.trans_eq F.za.symm) F.zb.ge ht (F.rest_limit (last_rest F.hz) (active_sub hu)) hux
    exact ⟨u,F.pin_base (active_sub hu) F.xa hua,F.pin_base (active_sub hu) (outer_X hx) hux,
      F.pin_base (active_sub hu) F.xb hub⟩
  exact (F.rim_short F.hz F.ha F.hb hr F.za F.ab H F.zb.ge).elim

lemma step_or_fan (hn : ∀ x ∈ outer X D s, Spin e a x b → dist z x ≠ s) :
    Step (outer X D s) e a b ∨ ∃ u, Base (active X D) u a ∧ Base (active X D) u b := by
  by_cases k : ∃ x ∈ outer X D s, Spin e a x b
  · obtain ⟨x,hx,h⟩ := k
    obtain ⟨u,A,_,B⟩ := F.sweep hx h (hn x hx h)
    exact .inr ⟨u,A,B⟩
  exact .inl ⟨F.outer_held,F.sign,F.ha,F.hb,F.face.bc,fun x hx hax hbx =>
    (F.outer_held.spin_or F.sign F.ha F.hb hx F.face.bc hax hbx).resolve_right
      (fun h => k ⟨x,hx,h⟩)⟩

lemma choice (hn : ∀ x ∈ outer X D s, Spin e a x b → dist z x ≠ s) :
    (∃ p q, Jump (outer X D s) e a b p q) ∨
    ∃ u, Base (active X D) u a ∧ Base (active X D) u b := by
  rcases F.step_or_fan hn with L|h
  · rcases F.outer_paired.shared L with ⟨u,A,B⟩|k
    · have U := (F.base_outer F.va).mp A.toBase
      exact .inr ⟨u,U.flip,(F.base_outer U.right).mp B.toBase.flip⟩
    exact .inl k
  exact .inr h

end LocalReach
end

section
namespace LocalReach
variable (F : LocalReach X D s t e z a b)
include F

lemma same_side (K : LocalReach X D s t e z a c) (hbc : b ≠ c) :
    ∃ u, Base (active X D) u a ∧ Base (active X D) u b ∧ Base (active X D) u c := by
  rcases spin_cases F.sign (F.two_dirs F.xb K.xb F.zb K.zb hbc) with h|h
  · have hk := F.outer_trans F.hb K.xb F.xz F.xa h.rot F.face.rot.rot
    exact K.sweep F.hb hk.rot.rot (F.zb.trans_lt F.lt).ne
  have hk := F.outer_trans K.hb F.xb F.xz F.xa h.rot K.face.rot.rot
  obtain ⟨u,U,C,B⟩ := F.sweep K.hb hk.rot.rot (K.zb.trans_lt F.lt).ne
  exact ⟨u,U,B,C⟩

end LocalReach

namespace LocalRay
variable (G : LocalRay X D s t)
include G

lemma skew_pair (hz : z ∈ lastLayer X D s) (ha : a ∈ outer X D s) (hb : b ∈ outer X D s)
    (hc : c ∈ outer X D s) (hza : dist z a = t) (hzb : dist z b = t) (hzc : dist z c = t)
    (hac : a ≠ c) (hbc : b ≠ c) : 0 ≤ along z a b := by
  by_contra! h
  have B := G.skew_diameter (outer_X ha) (outer_X hb) hza.ge hzb.ge h
  have S := G.shape hz B hza hzb h
  obtain ⟨_,he,hs⟩ := dir_of_ne (G.two_dirs (outer_X ha) (outer_X hb) hza hzb B.ne)
  obtain ⟨x,hx,_,h₀⟩ := G.has_obstacle S.1 hz B hza.ge hzb.ge he hs
  obtain ⟨i,F⟩ := G.reach hz (active_sub hx) ha h₀ hza
  obtain ⟨j,K⟩ := G.reach hz (active_sub hx) hb h₀ hzb
  obtain ⟨k,L⟩ := G.reach hz (active_sub hx) hc h₀ hzc
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (F.sign.trans L.sign.symm) with rfl|hi
  · obtain ⟨u,_,A,C⟩ := F.same_side L hac
    have hzu := G.cap_t (last_X hz) (active_sub A.left)
      ((G.rest_limit (last_rest hz) (active_sub A.left)).lt_of_ne fun k => (G.s_other hz A k).ne hza)
    exact G.triple_turn S.1 hz A C B hac hza hzb hzc hzu h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (K.sign.trans L.sign.symm) with rfl|hj
  · obtain ⟨u,_,A,C⟩ := K.same_side L hbc
    have hzu := G.cap_t (last_X hz) (active_sub A.left)
      ((G.rest_limit (last_rest hz) (active_sub A.left)).lt_of_ne fun k => (G.s_other hz A k).ne hzb)
    rw [along_commute] at h
    exact G.triple_turn S.1 hz A C B.flip hbc hzb hza hzc hzu h
  obtain rfl := hi.trans hj.symm
  obtain ⟨u,_,A,C⟩ := F.same_side K B.ne
  exact G.no_triangle (active_sub A.left) (outer_X ha) (outer_X hb)
    (G.base_pin A) (G.base_pin C) (G.base_pin B)

lemma outer_t (hz : z ∈ lastLayer X D s) : (shell (outer X D s) z t).card ≤ 2 := by
  by_contra! h
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := choose_three h
  obtain ⟨ha,hza⟩ := mem_shell.mp ha
  obtain ⟨hb,hzb⟩ := mem_shell.mp hb
  obtain ⟨hc,hzc⟩ := mem_shell.mp hc
  obtain ⟨e,H|H|H⟩ := middle_three (G.two_dirs (outer_X ha) (outer_X hb) hza hzb ab)
    (G.two_dirs (outer_X ha) (outer_X hc) hza hzc ac)
    (G.two_dirs (outer_X hb) (outer_X hc) hzb hzc bc)
    (G.skew_pair hz ha hb hc hza hzb hzc ac bc)
    (G.skew_pair hz ha hc hb hza hzc hzb ab bc.symm)
    (G.skew_pair hz hb hc ha hzb hzc hza ab.symm ac.symm)
  · exact G.no_middle H (outer_X ha) (outer_X hc) hz hb hza hzb hzc
  · exact G.no_middle H (outer_X hb) (outer_X ha) hz hc hzb hzc hza
  exact G.no_middle H (outer_X hc) (outer_X hb) hz ha hzc hza hzb

end LocalRay
end

section
lemma HighThird.wide_center (G : HighThird X D s t) (H : WideRay e z x a b)
    (hu : u ∈ X) (hx : x ∈ X) (hb : b ∈ X)
    (hza : dist z a = s) (hua : dist u a = D) (hzx : dist z x = t) (hzb : dist z b = t)
    (hax : dist a x ≤ s) (hux : dist u x ≤ s) (hub : dist u b ≤ s) (hzu : dist z u ≤ s) :
    dist u x = s := by
  rcases le_or_gt 0 (along z x b) with h|h
  · exact (G.s_center (show MidRay e z x a b from ⟨H.sign,H.left,H.right,H.span,h⟩)
      hu hx hza hua hzx.ge hzb.ge hux hub hzu).1
  exact G.next hu hx hux (lt_of_not_ge fun k =>
    G.all_obtuse_pin H hx hb hzx hzb hza ((dist_comm _ _).trans_le hax) h hzu hua k hub)

lemma MidRay.widen (H : MidRay e z a x b) :
    WideRay e z a x b := ⟨H.sign,H.left,H.right,H.span,
      by linarith only [H.acute,mul_nonneg (dist_nonneg (x:=z) (y:=a)) (dist_nonneg (x:=z) (y:=b))]⟩

lemma LocalReach.other_side (F : LocalReach X D s t e z a b)
    (K : LocalReach X D s t (-e) z a c) : WideRay e z c a b := by
  apply F.wide F.wide_t_sq K.xb F.xb K.zb.ge F.zb.ge F.sign (spin_neg.mp K.face) F.face
  have h := spin_dot e z a c a b
  rw [along_last] at h
  have h₁ : 0 < along z a b := by
    have he := along_eq z a b
    rw [F.za,F.zb] at he
    linarith only [he,sq_cap F.ab,sq_pos_of_pos F.tpos]
  have h₂ : 0 ≤ along z a c := K.s_angle K.hz K.xa K.xb K.za K.zb.ge
  exact pos_of_mul_pos_left (show 0 < e*turn z c b*dist z a^2 by
    rw [← h]
    exact add_pos_of_pos_of_nonneg (mul_pos (spin_neg.mp K.face) h₁) (mul_nonneg (le_of_lt F.face) h₂))
    (sq_nonneg _)
end

section
namespace LocalReach
variable (F : LocalReach X D s t e z a b)
include F

lemma locked (H : MidRay e z a x b) (hx : x ∈ lastLayer X D s) (hzx : dist z x = t)
    (hy : y ∈ lastLayer X D s) (hya : dist y a = s) (hyb : t ≤ dist y b) : z = y := by
  by_contra hn
  have hl := F.last_diam F.hz hy
  have h₁ := ray_below F.positive F.face.ab F.za.le (hl.trans F.lt.le) hya.ge
  have h₂ := ray_below F.tpos F.face.ac F.zb.le hl hyb
  have hk : 2*t*rayProj z y a ≤ dist z y^2 + t^2 - t^2 := by
    by_cases h : rayProj z y a ≤ 0
    · linarith only [mul_nonpos_of_nonneg_of_nonpos F.tpos.le h,sq_nonneg (dist z y)]
    linarith only [h₁,mul_le_mul_of_nonneg_right F.lt.le (le_of_not_ge h)]
  exact (H.tight_force F.tpos (by linarith only [hl,F.tpos]) hk h₂ hzx.ge hn hl le_rfl).not_ge
    (F.last_diam hy hx)

lemma escape (H : MidRay e z a x b) (hx : x ∈ lastLayer X D s) (hzx : dist z x = t)
    (B : Base (active X D) u a) : dist u b < s := by
  have hl := F.rest_limit (last_rest F.hz) (active_sub B.left)
  by_contra! h
  have h₁ := F.s_cast F.za (F.base_pin B)
  have h₂ := ray_below F.tpos F.face.ac F.zb.le hl h
  have hn := (outer_ne_last (pin_outer B.left) F.hz).symm
  have he := H.tight_force F.tpos (by linarith only [hl,F.tight_t]) h₁ h₂ hzx.ge hn hl F.lt.le
  rw [dist_comm] at he
  exact he.not_ge (F.rest_limit (last_rest hx) (active_sub B.left))

lemma inner_s (H : MidRay e z a x b) (hx : x ∈ lastLayer X D s) (hzx : dist z x = t)
    (B : Base (active X D) u a) (hub : t ≤ dist u b) : dist u x = s := by
  have hl := (F.s_other F.hz B.flip F.za).le
  have h₁ := F.s_cast F.za (F.base_pin B)
  have h₂ := ray_below F.tpos F.face.ac F.zb.le hl hub
  have hn := (outer_ne_last (pin_outer B.left) F.hz).symm
  refine F.next (active_sub B.left) (last_X hx) ((dist_comm _ _).trans_le
    (F.rest_limit (last_rest hx) (active_sub B.left))) (H.tight_force F.tpos
    (by linarith only [hl,F.tpos]) ?_ h₂ hzx.ge hn hl le_rfl)
  linarith only [h₁,(sq_le_sq₀ F.tpos.le F.positive.le).mpr F.lt.le]

lemma side (hx : x ∈ lastLayer X D s) (hzx : dist z x = t) : turn z a x ≠ 0 := by
  intro h
  obtain ⟨u,hu,hau⟩ := active_support F.va
  have hua := (dist_comm _ _).trans hau
  have hux := (dist_comm _ _).trans_le (F.rest_limit (last_rest hx) (active_sub hu))
  obtain ⟨hd,he⟩ := F.collapse F.za hzx hua hux h
    (F.s_angle F.hz F.xa (last_X hx) F.za hzx.ge)
  have h₁ := along_eq z a u
  rw [F.za,hd,hau] at h₁
  have h₂ : along z a u = -s*(D-s) := by linarith only [h₁]
  have h₃ := coords z a u
  rw [F.za,hd,h₂] at h₃
  have h₄ : turn z a u = 0 := by
    apply sq_eq_zero_iff.mp
    linarith only [h₃]
  have h₅ := coord_dot z a u b
  rw [h₂,h₄,F.za] at h₅
  have hp : along z u b ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ (sq_pos_of_pos F.positive)
    rw [← h₅,zero_mul,add_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr F.positive.le) (sub_pos.mpr F.gap).le)
      (F.s_angle F.hz F.xa F.xb F.za F.zb.ge)
  have hq : t < dist u b := by
    apply (sq_lt_sq₀ F.tpos.le dist_nonneg).mp
    have hr := along_eq z u b
    rw [F.zb,hd] at hr
    linarith only [hr,hp,sq_pos_of_pos (sub_pos.mpr F.gap)]
  have hb : turn u b z ≠ 0 := by
    intro h'
    have hi := coord_cross z a u b
    rw [h₂,h₄,turn_cycle z u b,h'] at hi
    have hf : turn z a b = 0 := (mul_eq_zero.mp
      (show -s*(D-s)*turn z a b = 0 by linarith only [hi])).resolve_left
        (mul_ne_zero (neg_ne_zero.mpr F.positive.ne') (sub_pos.mpr F.gap).ne')
    have := F.face
    simp [Spin,hf] at this
  have hn : dist u b < s := by
    linarith only [strict_triangle hb,hd,he,F.zb,dist_comm z u]
  exact hq.not_ge (F.cap_t (active_sub hu) F.xb hn)

lemma partner (B : Base (active X D) a u) : Spin e a b u := by
  have hn : b ≠ u := by rintro rfl;exact F.gap.not_ge ((F.base_pin B).symm.trans_le F.ab)
  refine (F.outer_held.spin_or F.sign F.ha F.hb (pin_outer B.right) F.face.bc B.ne hn).resolve_right ?_
  intro h
  obtain ⟨v,A,H,_⟩ := F.sweep (pin_outer B.right) h ((F.s_other F.hz B F.za).trans F.lt).ne
  exact F.no_triangle (active_sub A.left) F.xa (active_sub B.right)
    (F.base_pin A) (F.base_pin H) (F.base_pin B)

lemma unique (H : LocalReach X D s t f y a b) : z = y := by
  obtain ⟨u,hu,hau⟩ := active_support F.va
  have B := F.pin_base F.xa (active_sub hu) hau
  have he := (F.partner B).sign_eq (H.partner B) F.sign H.sign
  subst f
  refine eq_of_radii_on_side F.face.bc
    (by rw [dist_comm a z,dist_comm a y,F.za,H.za])
    (by rw [dist_comm b z,dist_comm b y,F.zb,H.zb]) ?_
  have hp := mul_pos F.face.rot H.face.rot
  rw [mul_mul_mul_comm,← sq,F.sign,one_mul] at hp
  exact hp.le

lemma za' : t ≤ dist z a := F.lt.le.trans_eq F.za.symm

lemma inside (hx : x ∈ lastLayer X D s) (hzx : dist z x = t) : Spin e z x b := by
  refine (spin_cases F.sign (F.two_dirs (last_X hx) F.xb hzx F.zb
    (outer_ne_last F.hb hx).symm)).resolve_right ?_
  intro h
  have H := MidRay.of F.sign F.face h (F.s_angle F.hz F.xa F.xb F.za F.zb.ge)
    (F.s_angle F.hz F.xa (last_X hx) F.za hzx.ge)
  rcases mem_union.mp F.hb with hv|hr
  · obtain ⟨u,hu,hbu⟩ := active_support hv
    have hux := (F.middle_partner F.hz F.xb H F.xa (last_X hx) (active_sub hu) F.za' hzx.ge F.zb.le
      (F.rest_limit (last_rest F.hz) (active_sub hu)) ((dist_comm _ _).trans hbu)).2
    exact (mem_sdiff.mp (last_rest hx)).2 (mem_pin' (active_sub hu) (last_X hx) hux)
  obtain ⟨u,hu,_,_,hux⟩ := F.inner_focus H F.xa (last_X hx) F.hz hr F.za' hzx.ge
  exact F.lt.not_ge (hux.symm.trans_le ((dist_comm _ _).trans_le (F.last_limit hx (inner_rest hu))))

lemma division (hx : x ∈ lastLayer X D s) (hzx : dist z x = t) :
    MidRay e z a x b ∨ MidRay e z x a b := by
  have h := F.inside hx hzx
  rcases spin_cases F.sign (F.side hx hzx) with k|k
  · exact .inl ⟨F.sign,k,h,F.face,F.s_angle F.hz F.xa F.xb F.za F.zb.ge⟩
  exact .inr ⟨F.sign,k,F.face,h,F.close_acute hzx.ge F.zb.ge (F.rest_limit (last_rest hx) F.xb)⟩

lemma outside (H : MidRay e z x a b) (hx : x ∈ lastLayer X D s) (hzx : dist z x = t)
    (B : Base (active X D) u a) (hub : dist u b ≤ s) : dist u x = s ∧ dist u b = s := by
  have hu := active_sub B.left
  have hux := (dist_comm _ _).trans_le (F.rest_limit (last_rest hx) hu)
  have hl := F.rest_limit (last_rest F.hz) hu
  exact ⟨(F.s_center H hu (last_X hx) F.za (F.base_pin B) hzx.ge F.zb.ge hux hub hl).1,
    (F.s_center H.rev hu F.xb F.za (F.base_pin B) F.zb.ge hzx.ge hub hux hl).1⟩

end LocalReach
end

section
namespace LocalRay
variable (G : LocalRay X D s t)
include G

lemma shadow (hz : z ∈ lastLayer X D s) (ha : a ∈ X) (hx : x ∈ lastLayer X D s)
    (hy : y ∈ lastLayer X D s) (hza : dist z a = s)
    (hzx : dist z x = t) (hzy : dist z y = t)
    (B : Base (active X D) u a) (huy : dist u y = s)
    (hl : Spin e z a x) (hr : Spin e z x y) (he : e^2=1) : False := by
  have H := MidRay.of he hl hr (G.s_angle hz ha (last_X hx) hza hzx.ge) (G.s_angle hz ha (last_X hy) hza hzy.ge)
  have hzu := G.rest_limit (last_rest hz) (active_sub B.left)
  have hn := (active_ne_rest B.left (last_rest hz)).symm
  have h₁ := G.s_cast hza (G.base_pin B)
  have h₂ := ray_below G.tpos H.span.ac hzy.le hzu huy.ge
  exact (H.tight_force G.tpos (by linarith only [G.tight_t,hzu]) h₁ h₂ hzx.ge hn hzu G.lt.le).not_ge
    ((dist_comm _ _).trans_le (G.rest_limit (last_rest hx) (active_sub B.left)))

end LocalRay

namespace LocalReach
variable (F : LocalReach X D s t e z a b)
include F

lemma leaf_shape (hx : x ∈ lastLayer X D s) (hzx : dist z x = t)
    (B : Base (active X D) u a) (hub : t ≤ dist u b) (hub' : dist u b ≤ s) :
    dist u x = s ∧ (dist u b < s → Spin e z a x) := by
  rcases F.division hx hzx with H|H
  · exact ⟨F.inner_s H hx hzx B hub,fun _ => H.left⟩
  obtain ⟨h,h'⟩ := F.outside H hx hzx B hub'
  exact ⟨h,fun h'' => (h''.ne h').elim⟩

lemma leaf (B : Base (active X D) u a) (hub : t ≤ dist u b) (hub' : dist u b ≤ s) :
    (shell (lastLayer X D s) z t).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨hx,hzx⟩ := mem_shell.mp hx
  obtain ⟨hy,hzy⟩ := mem_shell.mp hy
  obtain ⟨hux,h₁⟩ := F.leaf_shape hx hzx B hub hub'
  obtain ⟨huy,h₂⟩ := F.leaf_shape hy hzy B hub hub'
  rcases hub'.eq_or_lt with h|h
  · exact HighRay.three_eq F.hz B.left (outer_ne_last F.hb hx) (outer_ne_last F.hb hy)
      F.zb hzx hzy h hux huy
  by_contra hn
  rcases spin_cases F.sign (F.two_dirs (last_X hx) (last_X hy) hzx hzy hn) with k|k
  · exact F.shadow F.hz F.xa hx hy F.za hzx hzy B huy (h₁ h) k F.sign
  exact F.shadow F.hz F.xa hy hx F.za hzy hzx B hux (h₂ h) k F.sign

end LocalReach

lemma LocalReach.ratio (F : LocalReach X D s t e z a b) (hx : x ∈ X)
    (hxz : dist z x = t) (h : MidRay e z x a b)
    (B : Base (active X D) u a) (hub : dist u b ≤ s) (hux : dist u x ≤ s) :
    7*(D^2-s^2) < 12*(s^2-t^2) := by
  have hu := active_sub B.left
  have hl := F.rest_limit (last_rest F.hz) hu
  have hd := F.base_pin B
  have h₁ := (F.s_center h hu hx F.za hd hxz.ge F.zb.ge hux hub hl).1
  have h₂ := (F.s_center h.rev hu F.xb F.za hd F.zb.ge hxz.ge hub hux hl).1
  refine F.tight_ratio h.span.bc h₁ h₂ hxz F.zb h.acute ?_ ((dist_comm _ _).trans_le hl)
  linarith only [dist_triangle u z a,F.za,hd]
end

section
namespace JoinS
variable (J : JoinS X D s e z a b) (G : LocalRay X D s t)
variable (hl : z ∈ lastLayer X D s)
include J G hl

lemma small_angled (hx : x ∈ lastLayer X D s) (hzx : dist z x = t)
    (B : Base (active X D) u a) (hub : dist u b ≤ s) : turn z a x ≠ 0 := by
  intro h
  have hua := G.base_pin B
  have hux := (dist_comm _ _).trans_le (G.rest_limit (last_rest hx) (active_sub B.left))
  obtain ⟨hd,_⟩ := G.collapse J.za hzx hua hux h
    (G.s_angle hl J.ha (last_X hx) J.za hzx.ge)
  have h₁ := along_eq z a u
  rw [J.za,hd,dist_comm a u,hua] at h₁
  have h₂ : along z a u = -s*(D-s) := by linarith only [h₁]
  have h₃ := coords z a u
  rw [J.za,hd,h₂] at h₃
  have h₄ : turn z a u = 0 := by
    apply sq_eq_zero_iff.mp
    linarith only [h₃]
  have h₅ := coord_dot z a u b
  rw [h₂,h₄,J.za] at h₅
  have hp : along z u b ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ (sq_pos_of_pos G.positive)
    rw [← h₅,zero_mul,add_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr G.positive.le) (sub_pos.mpr G.gap).le)
      (G.s_angle hl J.ha J.hb J.za (G.lt.le.trans_eq J.zb.symm))
  have hr := along_eq z u b
  rw [J.zb,hd] at hr
  linarith only [hr,hp,sq_cap hub,sq_pos_of_pos (sub_pos.mpr G.gap)]

lemma small_toward (hx : x ∈ X) (hzx : dist z x = t) (hn : turn z a x ≠ 0)
    (B : Base (active X D) u a) (hub : dist u b ≤ s) (hux : dist u x ≤ s) :
    Spin e z a x := by
  refine (spin_cases J.sign hn).resolve_right ?_
  intro h
  have H := MidRay.of J.sign h J.front (G.s_angle' hl hx J.ha hzx.ge J.za)
    (G.s_angle' hl hx J.hb hzx.ge J.zb)
  exact (G.s_center H.rev (active_sub B.left) J.hb J.za (G.base_pin B)
    (G.lt.le.trans_eq J.zb.symm) hzx.ge hub hux (G.rest_limit J.hz (active_sub B.left))).2.ne J.zb

lemma small_aim (hx : x ∈ lastLayer X D s) (hzx : dist z x = t)
    (B : Base (active X D) u a) (hub : dist u b ≤ s) : Spin e z a x :=
  J.small_toward G hl (last_X hx) hzx (J.small_angled G hl hx hzx B hub) B hub
    ((dist_comm _ _).trans_le (G.rest_limit (last_rest hx) (active_sub B.left)))

end JoinS

structure LocalSlot (X : Finset Pt) (D s t e : ℝ) (z a b p q : Pt) : Prop
    extends LocalRay X D s t where
  hz : z ∈ lastLayer X D s
  joined : JoinS X D s e z a b
  skip : Jump (outer X D s) e a b p q

namespace LocalSlot
variable (J : LocalSlot X D s t e z a b p q)
include J

lemma rev : LocalSlot X D s t (-e) z b a q p :=
  ⟨J.toLocalRay,J.hz,J.joined.rev,J.skip.rev⟩

lemma pin : Base (active X D) p a :=
  ((J.base_outer J.joined.va).mp J.skip.start.toBase).flip

lemma edge_cap : dist p b ≤ s := by
  apply J.cap _ (active_sub J.pin.left) _ J.joined.hb
  intro h
  exact J.skip.not_bp ((J.base_outer J.pin.left).mpr
    (J.pin_base (active_sub J.pin.left) J.joined.hb h))

lemma aim (hx : x ∈ lastLayer X D s) (hzx : dist z x = t) : Spin e z a x :=
  J.joined.small_aim J.toLocalRay J.hz hx hzx J.pin J.edge_cap

lemma inward (hx : x ∈ lastLayer X D s) (hzx : dist z x = t) : MidRay e z a x b :=
  ⟨J.joined.sign,J.aim hx hzx,spin_neg.mp (J.rev.aim hx hzx),J.joined.front,
    J.s_angle J.hz J.joined.ha J.joined.hb J.joined.za
      (J.lt.le.trans_eq J.joined.zb.symm)⟩

lemma paired (hpb : dist p b = s) (hqa : dist q a = s) :
    PairedGap D s a b p q := by
  refine ⟨J.positive,J.gap,J.joined.ne,J.base_pin J.pin.flip,J.base_pin J.rev.pin.flip,
    (dist_comm _ _).trans hqa,(dist_comm _ _).trans hpb,J.joined.limit,?_⟩
  apply J.cap _ (active_sub J.pin.left) _ (active_sub J.rev.pin.left)
  intro h
  exact J.outer_paired.no_side J.skip.other (J.bar_base J.outer_held outer_X (pin_outer J.pin.left)
    (pin_outer J.rev.pin.left) h)

lemma hit (hx : x ∈ lastLayer X D s) (hzx : dist z x = t)
    (hpb : dist p b = s) : dist p x = s := by
  have H := J.inward hx hzx
  have hl := (J.s_other J.hz J.pin.flip J.joined.za).le
  have hn := (active_ne_rest J.pin.left J.joined.hz).symm
  have h₁ := J.s_cast J.joined.za (J.base_pin J.pin)
  have h₂ := ray_below J.positive H.span.ac J.joined.zb.le (hl.trans J.lt.le) hpb.ge
  refine J.next (active_sub J.pin.left) (last_X hx)
    ((dist_comm _ _).trans_le (J.rest_limit (last_rest hx) (active_sub J.pin.left)))
    (H.tight_force J.tpos (by linarith only [hl,J.tpos]) ?_ ?_ hzx.ge hn hl le_rfl)
  · linarith only [h₁,(sq_le_sq₀ J.tpos.le J.positive.le).mpr J.lt.le]
  by_cases h : rayProj z p b ≤ 0
  · linarith only [mul_nonpos_of_nonneg_of_nonpos J.tpos.le h,sq_nonneg (dist z p)]
  linarith only [h₂,mul_le_mul_of_nonneg_right J.lt.le (le_of_not_ge h)]

lemma leaf (hpb : dist p b = s) : (shell (lastLayer X D s) z t).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨hx,hzx⟩ := mem_shell.mp hx
  obtain ⟨hy,hzy⟩ := mem_shell.mp hy
  by_contra hn
  rcases spin_cases J.joined.sign (J.two_dirs (last_X hx) (last_X hy) hzx hzy hn) with k|k
  · exact J.shadow J.hz J.joined.ha hx hy J.joined.za hzx hzy J.pin (J.hit hy hzy hpb)
      (J.aim hx hzx) k J.joined.sign
  exact J.shadow J.hz J.joined.ha hy hx J.joined.za hzy hzx J.pin (J.hit hx hzx hpb)
    (J.aim hy hzy) k J.joined.sign

lemma squeeze (hpb : dist p b = s) (hqa : dist q a = s)
    (hx : x ∈ lastLayer X D s) (hzx : dist z x = t) :
    12*(s^2-t^2) ≤ 7*(D^2-s^2) := by
  have h := (J.paired hpb hqa).ratio J.joined.za J.joined.zb
    (J.rest_limit J.joined.hz (active_sub J.pin.left))
    ((dist_comm _ _).trans (J.hit hx hzx hpb)) ((dist_comm _ _).trans (J.rev.hit hx hzx hqa))
    (J.rest_limit (last_rest hx) J.joined.ha)
  rwa [hzx] at h

end LocalSlot
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}

open Real

section
lemma HighThird.chord_height (G : HighThird X D s t) (hx : x ∈ X) (hb : b ∈ X) (hn : x ≠ b)
    (hpz : p ≠ z) (hpx : dist p x = s) (hpb : dist p b = s) (hzx : dist z x = t)
    (hzb : dist z b = t) (hl : D-s ≤ dist p z) (ht : dist p z ≤ t) :
    dist p z < D-t ∧
      ∃ B : ℝ, 0 < B ∧ B^2 = 4*s^2-dist x b^2 ∧
        (D-s)*(B-(D-s)) ≤ s^2-t^2 := by
  have hs := G.positive
  have hd := G.pos
  have h₀ := G.tpos
  have hp := dist_pos.mpr hpz
  let B := sqrt (4*s^2-dist x b^2)
  have h₁ : 3*t^2 > dist x b^2 := by
    linarith only [sq_cap (G.bound _ hx _ hb),
      (sq_lt_sq₀ (by positivity) h₀.le).mpr G.t_floor,sq_pos_of_pos hd]
  have h₂ := (sq_lt_sq₀ h₀.le hs.le).mpr G.lt
  have hB : B^2 = 4*s^2-dist x b^2 := sq_sqrt (by linarith only [h₁,h₂,sq_pos_of_pos h₀])
  have h₃ : s < B := (sq_lt_sq₀ hs.le (sqrt_nonneg _)).mp (by linarith only [hB,h₁,h₂])
  have h₄ := corner_sq hn hpz hpx hpb hzx hzb
  have he : s^2-t^2+dist p z^2 = B*dist p z := by
    apply (sq_eq_sq₀ (by linarith only [h₂,sq_nonneg (dist p z)])
      (mul_nonneg (sqrt_nonneg _) hp.le)).mp
    rw [mul_pow,hB]
    linarith only [h₄]
  have h₅ : t < B-2*dist p z := by
    have hk : t^2 < (B-2*dist p z)^2 := by linarith only [hB,he,h₁]
    by_contra! h
    linarith only [hk,mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ t+(B-2*dist p z) by
      linarith only [ht,h₃,G.lt])]
  constructor
  · apply lt_of_mul_lt_mul_left _ (show 0 ≤ s+t by positivity)
    linarith only [mul_lt_mul_of_pos_right (show s+t < 2*B-2*dist p z by
      linarith only [h₃,h₅]) hp,he,mul_le_mul_of_nonneg_left G.height (add_pos hs h₀).le]
  refine ⟨B,hs.trans h₃,hB,?_⟩
  linarith only [he,mul_nonneg (sub_nonneg.mpr hl)
    (show 0 ≤ B-dist p z-(D-s) by linarith only [hl,h₅,h₀])]
end
end

end
end Erdos132.First
