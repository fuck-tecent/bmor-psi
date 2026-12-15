import Mathlib
import Conjectures.Erdos.P132.Finite14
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
open Real
variable {g n m : Pt}

section
def Faces (g n : Pt) := ‖g‖*‖n‖/2 < inner ℝ g n

lemma Faces.pos (h : Faces g n) : n ≠ 0 := by
  rintro rfl
  simp [Faces] at h

lemma Faces.slope (h : Faces g n) (x : Pt) :
    -(π/3) < bearing x (g+x) (n+x) ∧ bearing x (g+x) (n+x) < π/3 := by
  have hh := bend_cos x (g+x) (n+x)
  rw [dist_comm x (g+x),dist_comm x (n+x),dist_eq_norm,dist_eq_norm,add_sub_cancel_right, add_sub_cancel_right,along,add_sub_cancel_right,add_sub_cancel_right] at hh

  have hb : bend x (g+x) (n+x) < π/3 := by
    by_contra! k
    have hi := cos_le_cos_of_nonneg_of_le_pi (by positivity) (bend_pi _ _ _) k
    rw [cos_pi_div_three] at hi
    unfold Faces at h
    linarith only [hh,h,mul_le_mul_of_nonneg_right hi (mul_nonneg (norm_nonneg g) (norm_nonneg n))]
  have hl := bend_pos0 x (g+x) (n+x)
  unfold bearing
  split <;> constructor <;> linarith only [hl,hb,pi_pos]

lemma climb_axis (hg : g ≠ 0) (hxy : dist x y = l) (n : Pt) :
    cos (bearing x (g+x) y-bearing x (g+x) (n+x))*(‖n‖*l) = inner ℝ n (y-x) := by
  have h := relative_cos (plus_ne hg x) (n+x) y
  rw [hxy,dist_comm,dist_eq_norm,add_sub_cancel_right,along,add_sub_cancel_right] at h
  exact h

lemma slope_red (h : Faces g n) (hg : g ≠ 0) (hl : 0 < l) (hxy : dist x y = l)
    (hk : inner ℝ n (y-x) ≤ 0) :
    π/2 ≤ |bearing x (g+x) y-bearing x (g+x) (n+x)| := by
  have h₁ := climb_axis hg hxy n
  by_contra! he
  have h₂ := cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (show π/2 ≤ π by linarith only [pi_pos]) he
  rw [cos_pi_div_two,cos_abs] at h₂
  exact hk.not_gt (h₁.symm.trans_gt (mul_pos h₂ (mul_pos (norm_pos_iff.mpr h.pos) hl)))

lemma slope_blue (_h : Faces g n) (hg : g ≠ 0) (hl : 0 < l) (hxy : dist x y = l)
    (hk : inner ℝ n (y-x) < ‖n‖*l/2) :
    π/3 < |bearing x (g+x) y-bearing x (g+x) (n+x)| := by
  have h₁ := climb_axis hg hxy n
  by_contra! he
  have h₂ := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (show π/3 ≤ π by linarith only [pi_pos]) he
  rw [cos_pi_div_three,cos_abs] at h₂
  linarith only [h₁,hk,mul_le_mul_of_nonneg_right h₂ (mul_nonneg (norm_nonneg n) hl.le)]

lemma Minimal.narrow (M : Minimal X l) (h : A ⊆ shell X x l) (hp : x ≠ p)
    (hw : ∀ y ∈ A, ∀ z ∈ A, bearing x p z - bearing x p y < π/3) : A.card ≤ 1 := by
  by_contra! hh
  obtain ⟨y,hy,z,hz,he⟩ := packed_span M (card_pos.mp (show 0 < A.card by omega)) hp h
  have h' : 2 ≤ (A.card:ℝ) := by exact_mod_cast hh
  linarith only [he,hw _ hy _ hz,mul_le_mul_of_nonneg_right h' (show 0 ≤ π/3 by positivity)]

lemma Minimal.climb_one (M : Minimal X l) (hs : C ⊆ X) (hg : g ≠ 0) (h : Faces g n)
    (hk : ∀ y ∈ climbing C l g x, inner ℝ n (y-x) ≤ 0) :
    (climbing C l g x).card ≤ 1 := by
  have hw : climbing C l g x ⊆ shell X x l := climb_sub.trans (shell_mono hs)
  apply M.narrow hw (plus_ne hg x)
  have k := h.slope x
  intro y hy z hz
  have h₁ := slope_bound hg (ne_of_length (mem_shell.mp (hw hy)).2 M.pos) (mem_filter.mp hy).2
  have h₂ := slope_bound hg (ne_of_length (mem_shell.mp (hw hz)).2 M.pos) (mem_filter.mp hz).2
  have h₃ := slope_red h hg M.pos (mem_shell.mp (hw hy)).2 (hk _ hy)
  have h₄ := slope_red h hg M.pos (mem_shell.mp (hw hz)).2 (hk _ hz)
  rw [le_abs] at h₃ h₄
  rcases h₃ with h₃|h₃ <;> rcases h₄ with h₄|h₄ <;>
    linarith only [h₁.1,h₁.2,h₂.1,h₂.2,k.1,k.2,h₃,h₄,pi_pos]

lemma Minimal.climb_two (M : Minimal X l) (hs : C ⊆ X) (hg : g ≠ 0) (h : Faces g n)
    (hk : ∀ y ∈ climbing C l g x, inner ℝ n (y-x) < ‖n‖*l/2) :
    (climbing C l g x).card ≤ 2 := by
  let θ := bearing x (g+x) (n+x)
  let β := bearing x (g+x)
  let S := climbing C l g x
  have hw : S ⊆ shell X x l := climb_sub.trans (shell_mono hs)
  have ht : -(π/3) < θ ∧ θ < π/3 := h.slope x
  have hb (y) (hy : y ∈ S) : -(π/2) < β y ∧ β y ≤ π/2 :=
    slope_bound hg (ne_of_length (mem_shell.mp (hw hy)).2 M.pos) (mem_filter.mp hy).2
  have hd (y) (hy : y ∈ S) : π/3 < β y-θ ∨ π/3 < -(β y-θ) :=
    lt_abs.mp (slope_blue h hg M.pos (mem_shell.mp (hw hy)).2 (hk _ hy))
  by_contra! hh
  change 2 < S.card at hh
  have hn : 3 ≤ (S.card:ℝ) := by exact_mod_cast hh
  obtain ⟨y,hy,z,hz,he⟩ := packed_span M (card_pos.mp (show 0 < S.card by omega)) (plus_ne hg x) hw
  have hh' : 2*π/3 ≤ β z-β y := by
    change (S.card:ℝ)*(π/3) ≤ β z - β y + π/3 at he
    linarith only [he,mul_le_mul_of_nonneg_right hn (show 0 ≤ π/3 by positivity)]
  have hl : π/3 < -(β y-θ) := (hd _ hy).resolve_left
    (by intro k;linarith only [k,ht.1,hh',(hb _ hz).2,pi_pos])
  have hu : π/3 < β z-θ := (hd _ hz).resolve_right
    (by intro k;linarith only [k,ht.2,hh',(hb _ hy).1,pi_pos])
  have h₁ : (S.filter fun u => θ ≤ β u).card ≤ 1 := by
    apply M.narrow ((filter_subset _ S).trans hw) (plus_ne hg x)
    intro a ha b hb'
    obtain ⟨ha,ka⟩ := mem_filter.mp ha
    have ha' := (hd a ha).resolve_right (by intro k;linarith only [k,ka,pi_pos])
    change β b-β a < π/3
    linarith only [hl,(hb _ hy).1,ha',(hb b (mem_filter.mp hb').1).2]
  have h₂ : (S.filter fun u => ¬ θ ≤ β u).card ≤ 1 := by
    apply M.narrow ((filter_subset _ S).trans hw) (plus_ne hg x)
    intro a ha b hb'
    obtain ⟨hb',kb⟩ := mem_filter.mp hb'
    have hb'' := (hd b hb').resolve_left (by intro k;linarith only [k,lt_of_not_ge kb,pi_pos])
    change β b-β a < π/3
    linarith only [hu,(hb _ hz).2,hb'',(hb a (mem_filter.mp ha).1).1]
  have hh'' := card_filter_add_card_filter_not (s:=S) (fun u => θ ≤ β u)
  change 2 < S.card at hh
  omega
end

section
lemma Faces.add (h : Faces g n) (k : Faces g m) : Faces g (n+m) := by
  unfold Faces at *
  rw [inner_add_right]
  linarith only [h,k,mul_le_mul_of_nonneg_left (norm_add_le n m) (norm_nonneg g)]

lemma close_normals (hn : ‖n‖ = 1) (hm : ‖m‖ = 1)
    (hc : |inner ℝ n m| ≤ 0.7) (hv : ‖v‖ = l) (hl : 0 < l)
    (h₁ : inner ℝ n v ≤ l/4) (h₂ : inner ℝ m v ≤ l/4) :
    inner ℝ (n+m) v ≤ 0 := by
  rw [inner_add_left]
  by_contra! h
  have ha : |inner ℝ n v| ≤ l/4 := abs_le.mpr ⟨by linarith only [h,h₂],h₁⟩
  have hb : |inner ℝ m v| ≤ l/4 := abs_le.mpr ⟨by linarith only [h,h₁],h₂⟩
  have hk := plane_gram n m v
  rw [hn,hm,hv] at hk
  have h₃ := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hc
  have h₄ := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr ha
  have h₅ := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hb
  rw [sq_abs] at h₃ h₄ h₅
  have h₆ := mul_le_mul (mul_le_mul hc ha (abs_nonneg _) (by norm_num)) hb
    (abs_nonneg _) (by positivity)
  rw [← abs_mul,← abs_mul] at h₆
  linarith only [hk,h₄,h₅,mul_le_mul_of_nonneg_left h₃ (sq_nonneg l),
    (abs_le.mp h₆).1,sq_pos_of_pos hl]

lemma three_normals (hn : ‖n‖ = 1) (hm : ‖m‖ = 1) (hk : ‖k‖ = 1)
    (ha : 0 ≤ inner ℝ n m ∧ inner ℝ n m ≤ 0.7)
    (hb : 0 ≤ inner ℝ n k ∧ inner ℝ n k ≤ 0.7)
    (hc : 0 ≤ inner ℝ m k ∧ inner ℝ m k ≤ 0.7) : False := by
  have h := plane_gram n m k
  rw [hn,hm,hk] at h
  have h₁ := sub_nonneg.mpr ha.2
  have h₂ := sub_nonneg.mpr hb.2
  have h₃ := sub_nonneg.mpr hc.2
  linarith only [h,mul_nonneg ha.1 h₁,mul_nonneg hb.1 h₂,mul_nonneg hc.1 h₃,
    mul_nonneg (mul_nonneg ha.1 hb.1) hc.1,
    mul_nonneg h₁ h₂, mul_nonneg (mul_nonneg h₁ hb.1) h₃,
    mul_nonneg (mul_nonneg ha.1 h₂) h₃,mul_nonneg (mul_nonneg h₁ h₂) h₃]

def NearField (C : Finset Pt) (D r : ℝ) :=
  ∀ x ∈ C, ∀ y ∈ C, D+dist x y < 1.732*r

def Tracks (X C : Finset Pt) (r : ℝ) (g : Pt) :=
  ∀ x ∈ C, ∀ p ∈ X, r ≤ dist x p → Faces g (outVector x p)

lemma Bad.tracks (T : Bad X D) (hr : 0 < r) (hc : NearField C D r) :
    ∃ g, g ≠ 0 ∧ Tracks X C r g := by
  let S := (C ×ˢ X).filter fun m => r ≤ dist m.1 m.2
  let N := S.image fun m => outVector m.1 m.2
  have h (n) (hn : n ∈ N) : ∃ x ∈ C, ∃ p ∈ X, r ≤ dist x p ∧ outVector x p = n := by
    obtain ⟨o,ho,he⟩ := mem_image.mp hn
    obtain ⟨h,h'⟩ := mem_filter.mp ho
    exact ⟨o.1,(mem_product.mp h).1,o.2,(mem_product.mp h).2,h',he⟩
  have hn (n) (hn : n ∈ N) : ‖n‖ = 1 := by
    obtain ⟨_,_,_,_,h',rfl⟩ := h _ hn
    exact out_norm (hr.trans_le h')
  have hp (n) (hn : n ∈ N) (m) (hm : m ∈ N) : -(1/2:ℝ) < inner ℝ n m := by
    obtain ⟨x,hx,p,hp,h',rfl⟩ := h _ hn
    obtain ⟨y,hy,q,hq,k,rfl⟩ := h _ hm
    exact out_compare hr h' k (T.bound _ hp _ hq) (hc _ hx _ hy)
  obtain ⟨g,hg,k⟩ := field_pole N hn hp
  refine ⟨g,hg,fun x hx p hp h' => ?_⟩
  have hm : outVector x p ∈ N := mem_image.mpr ⟨(x,p),mem_filter.mpr
    ⟨mem_product.mpr ⟨hx,hp⟩,h'⟩,rfl⟩
  rw [Faces,hn _ hm,mul_one]
  exact k _ hm
end

section
lemma out_height (hd : 0 < dist x p) (hxy : dist x y = l) :
    2*dist x p*inner ℝ (outVector x p) (y-x) = dist y p^2-dist x p^2-l^2 := by
  have h := along_eq x p y
  rw [hxy,dist_comm p y,along,← neg_sub x p,← out_scale hd,inner_neg_left,real_inner_smul_left] at h
  linarith only [h]

lemma out_pair (hp : 0 < dist x p) (hq : 0 < dist x q) :
    dist x p*dist x q*inner ℝ (outVector x p) (outVector x q) = along x p q := by
  rw [along,← neg_sub x p,← neg_sub x q,← out_scale hp,← out_scale hq,inner_neg_left,
    inner_neg_right,real_inner_smul_left,real_inner_smul_right]
  ring

structure BlueContact (X : Finset Pt) (D s t l : ℝ) (x w p : Pt) : Prop
    extends StrongField X D s t l where
  hx : x ∈ unused X D s
  hw : w ∈ rim X D s
  hp : p ∈ X
  xw : dist x w = l
  wp : dist w p = s

lemma StrongField.blue (N : StrongField X D s t l) (hx : x ∈ unused X D s)
    (hw : w ∈ shell (rim X D s) x l) : ∃ p, BlueContact X D s t l x w p := by
  obtain ⟨hw,hxw⟩ := mem_shell.mp hw
  obtain ⟨p,hp,hwp⟩ := (mem_active.mp (mem_rim.mp hw).2).2
  exact ⟨p,N,hx,hw,hp,hxw,hwp⟩

namespace BlueContact
variable (F : BlueContact X D s t l x w p)
include F

lemma xx : x ∈ X := unused_subset F.hx
lemma wx : w ∈ X := rim_subset F.hw
lemma lower : s-l ≤ dist x p := by
  linarith only [dist_triangle w x p,dist_comm w x,F.xw,F.wp]

lemma upper : dist x p ≤ t := F.unused_le F.hx F.hp
lemma len : 0 < dist x p := by linarith only [F.lower,F.length.1,F.pos]
lemma norm : ‖outVector x p‖ = 1 := out_norm F.len

lemma height_bound (hy : y ∈ unused X D s) (hxy : dist x y = l) :
    inner ℝ (outVector x p) (y-x) ≤ l/4 := by
  have h : t ≤ dist x p+0.134*l := by linarith only [F.lower,F.separation]
  apply le_of_mul_le_mul_left _ F.len
  linarith only [out_height F.len hxy,sq_cap (F.unused_le hy F.hp),
    (sq_le_sq₀ F.tpos.le (F.tpos.le.trans h)).mpr h,
    mul_pos F.len F.M.pos,sq_nonneg l]

lemma separation_lower (Q : BlueContact X D s t l x z q) (hn : w ≠ z) :
    0.866*t ≤ dist p q := by
  have hwq := F.cap_t F.wx Q.hp ((F.rest_limit (rim_sub F.hw) Q.hp).lt_of_ne
    (fun he => hn (F.distinct F.hx F.wx Q.wx Q.hp F.xw Q.xw he Q.wp)))
  have hzp := F.cap_t Q.wx F.hp ((F.rest_limit (rim_sub Q.hw) F.hp).lt_of_ne
    (fun he => hn (F.distinct F.hx F.wx Q.wx F.hp F.xw Q.xw F.wp he)))
  have h := cross_product_lower rfl F.wp Q.wp hwq hzp
  have hh : dist w z ≤ 2*l := by linarith only [F.xw,Q.xw,dist_triangle w x z,dist_comm w x]
  have ht : 1.732 ≤ Real.sqrt 3 := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),Real.sqrt_nonneg 3]
  apply le_of_mul_le_mul_right _ F.M.pos
  linarith only [h,F.margin,mul_le_mul_of_nonneg_right hh (dist_nonneg (x:=p) (y:=q)),
    mul_le_mul_of_nonneg_right ht (mul_pos F.tpos F.M.pos).le,sq_nonneg l]

lemma angle (Q : BlueContact X D s t l x z q) (hn : w ≠ z) :
    0 ≤ inner ℝ (outVector x p) (outVector x q) ∧ inner ℝ (outVector x p) (outVector x q) ≤ 0.7 := by
  have ha := F.large.trans F.lower
  have hb := Q.large.trans Q.lower
  have ht := F.tpos
  have hx := F.length.1.trans_le F.lower
  have hy := Q.length.1.trans_le Q.lower
  have hd := F.pos
  have hk := mul_pos F.len Q.len
  have hi := out_pair F.len Q.len
  constructor
  · apply nonneg_of_mul_nonneg_right _ hk
    rw [hi]
    linarith only [along_eq x p q,sq_cap (F.bound _ F.hp _ Q.hp),
      (sq_lt_sq₀ (by positivity) dist_nonneg).mpr hx,(sq_lt_sq₀ (by positivity) dist_nonneg).mpr hy,
      sq_nonneg D]
  apply le_of_mul_le_mul_left _ hk
  rw [hi]
  have h₁ : |dist x p-dist x q| ≤ 0.03*t :=
    abs_le.mpr ⟨by linarith only [ha,Q.upper],by linarith only [hb,F.upper]⟩
  have h₂ := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr h₁
  rw [sq_abs] at h₂
  linarith only [along_eq x p q,h₂,mul_le_mul F.upper Q.upper dist_nonneg ht.le,
    (sq_le_sq₀ (by positivity) dist_nonneg).mpr (F.separation_lower Q hn),sq_nonneg t]

end BlueContact

lemma StrongField.blue_two (N : StrongField X D s t l) (hx : x ∈ unused X D s) :
    (shell (rim X D s) x l).card ≤ 2 := by
  by_contra! h
  obtain ⟨u,hu,v,hv,w,hw,h₁,h₂,h₃⟩ := choose_three h
  obtain ⟨_,F⟩ := N.blue hx hu
  obtain ⟨_,K⟩ := N.blue hx hv
  obtain ⟨_,H⟩ := N.blue hx hw
  exact three_normals F.norm K.norm H.norm (F.angle K h₁) (F.angle H h₂) (K.angle H h₃)
end

section
def tariff (X : Finset Pt) (D s t l : ℝ) (red : Bool) (x : Pt) : ℕ :=
  if red = true ∧ x ∈ active X t then 2 else (shell (rim X D s) x l).card

namespace StrongField
variable (N : StrongField X D s t l) {red : Bool}
include N

lemma tariff_two (hx : x ∈ unused X D s) : tariff X D s t l red x ≤ 2 := by
  unfold tariff
  split
  · exact le_rfl
  exact N.blue_two hx

lemma contact_degree (hs : C ⊆ unused X D s) (hg : g ≠ 0)
    (H : Tracks X C (min t (s-l)) g) (hx : x ∈ C) :
    (climbing C l g x).card + tariff X D s t l red x ≤ 3 := by
  have sub := hs.trans unused_subset
  have h := hs hx
  have hl := N.M.pos
  unfold tariff
  split
  · rename_i he
    obtain ⟨p,hp,hxp⟩ := (mem_active.mp he.2).2
    have hf := H x hx p hp (hxp.symm ▸ min_le_left t (s-l) : min t (s-l) ≤ dist x p)
    suffices (climbing C l g x).card ≤ 1 by omega
    apply N.M.climb_one sub hg hf
    intro y hy
    obtain ⟨hy,hxy⟩ := mem_shell.mp (climb_sub hy)
    have ht : 0 < dist x p := hxp.symm ▸ N.tpos
    have hu := out_height ht hxy
    rw [hxp] at hu
    apply nonpos_of_mul_nonpos_right _ (show 0 < 2*t by linarith only [N.tpos])
    linarith only [hu,sq_cap (N.unused_le (hs hy) hp),sq_nonneg l]
  · have h₂ := N.blue_two h
    by_cases hh : 1 < (shell (rim X D s) x l).card
    · obtain ⟨w,hw,z,hz,hn⟩ := one_lt_card.mp hh
      obtain ⟨p,F⟩ := N.blue h hw
      obtain ⟨q,K⟩ := N.blue h hz
      have hf := H x hx p F.hp ((min_le_right _ _).trans F.lower)
      have hk := H x hx q K.hp ((min_le_right _ _).trans K.lower)
      have ha := F.angle K hn
      suffices (climbing C l g x).card ≤ 1 by omega
      apply N.M.climb_one sub hg (hf.add hk)
      intro y hy
      obtain ⟨hy,hxy⟩ := mem_shell.mp (climb_sub hy)
      apply close_normals F.norm K.norm (by rw [abs_of_nonneg ha.1]; exact ha.2)
        _ hl (F.height_bound (hs hy) hxy) (K.height_bound (hs hy) hxy)
      rw [← dist_eq_norm,dist_comm,hxy]
    by_cases he : (shell (rim X D s) x l).Nonempty
    · obtain ⟨w,hw⟩ := he
      obtain ⟨p,F⟩ := N.blue h hw
      have hf := H x hx p F.hp ((min_le_right _ _).trans F.lower)
      suffices (climbing C l g x).card ≤ 2 by omega
      apply N.M.climb_two sub hg hf
      intro y hy
      obtain ⟨hy,hxy⟩ := mem_shell.mp (climb_sub hy)
      rw [F.norm]
      linarith only [F.height_bound (hs hy) hxy,hl]
    rw [not_nonempty_iff_eq_empty.mp he,card_empty,add_zero]
    exact N.M.climb_three sub hg x

lemma contact_total (hs : C ⊆ unused X D s) (hc : NearField C D (min t (s-l))) :
    distMult C l + ∑ x ∈ C, tariff X D s t l red x ≤ 3*C.card := by
  have hr : 0 < min t (s-l) := lt_min N.tpos (by linarith only [N.length.1,N.pos])
  obtain ⟨g,hg,H⟩ := N.tracks hr hc
  apply le_trans (Nat.add_le_add_right (climbing_total C N.M.pos g) _)
  rw [← sum_add_distrib]
  apply le_trans (sum_le_sum fun x hx => N.contact_degree hs hg H hx)
  simp [Nat.mul_comm]

end StrongField
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}

section
def NoCut (C : Finset Pt) (l : ℝ) :=
  ∀ A ⊆ C, A.Nonempty → A.card < C.card → ∃ x ∈ A, ∃ y ∈ C \ A, dist x y = l

lemma small_block {cost : Pt → ℕ} (hl : 0 < l) (hh : ∀ x ∈ C, cost x ≤ 2)
    (ht : 3*C.card < distMult C l + ∑ x ∈ C, cost x) :
    ∃ A ⊆ C, 3*A.card < distMult A l + ∑ x ∈ A, cost x ∧
      NoCut A l ∧ ∀ x ∈ A, 2 ≤ (shell A x l).card := by
  let S := C.powerset.filter (fun A => 3*A.card < distMult A l + ∑ x ∈ A, cost x)
  obtain ⟨A,hA,hmin⟩ := exists_min_image S Finset.card
    ⟨C,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,ht⟩⟩
  obtain ⟨ha,hg⟩ := mem_filter.mp hA
  have hac := mem_powerset.mp ha
  have good (B : Finset Pt) (hb : B ⊆ A) (h : B.card < A.card) :
      distMult B l + ∑ x ∈ B, cost x ≤ 3*B.card := by
    by_contra! hk
    exact h.not_ge (hmin _ (mem_filter.mpr ⟨mem_powerset.mpr (hb.trans hac),hk⟩))
  refine ⟨A,hac,hg,?_,?_⟩
  · intro B hb hn herr
    by_contra! he
    have hk : betweenCount B (A \ B) l = 0 := by
      apply sum_eq_zero
      intro x hx
      rw [card_eq_zero]
      exact eq_empty_iff_forall_notMem.mpr fun y hy =>
        he x hx y (shell_sub hy) (mem_shell.mp hy).2
    have h₁ := card_sdiff_add_card_eq_card hb
    have := card_pos.mpr hn
    have := good B hb herr
    have := good (A \ B) sdiff_subset (by omega)
    have := sum_sdiff hb (f:=cost)
    rw [split_mult hb hl,hk] at hg
    omega
  intro x hx
  have hb : ({x} : Finset Pt) ⊆ A := singleton_subset_iff.mpr hx
  have hn : distMult {x} l = 0 := by
    have h := two_mul_edgeCount_eq_sum_deg {x} l hl
    change 2 * distMult {x} l = ∑ a ∈ ({x} : Finset Pt), (shell {x} a l).card at h
    have : shell {x} x l = ∅ := by simp [shell,hl.ne]
    rw [sum_singleton,this,card_empty] at h
    omega
  have hd : betweenCount {x} (A \ {x}) l ≤ (shell A x l).card := by
    rw [betweenCount,sum_singleton]
    exact card_le_card (shell_mono sdiff_subset)
  have h₁ := card_sdiff_add_card_eq_card hb
  rw [card_singleton] at h₁
  have := good (A \ {x}) sdiff_subset (by omega)
  have hk := sum_sdiff hb (f:=cost)
  rw [sum_singleton] at hk
  have := hh x (hac hx)
  rw [split_mult hb hl,hn] at hg
  omega

lemma NoCut.width (H : NoCut C l) (hl : 0 < l)
    (h₂ : ∀ x ∈ C, 2 ≤ (shell C x l).card) (hx : x ∈ C) (hy : y ∈ C) :
    dist x y ≤ ((C.card:ℝ)-2)*l ∧ 3 ≤ C.card := by
  let S := C.powerset.filter fun A => x ∈ A ∧ ∀ z ∈ A, dist x z ≤ ((A.card:ℝ)-2)*l
  let B := insert x (shell C x l)
  have hb : B ⊆ C := insert_subset hx shell_sub
  have h₀ : x ∉ shell C x l := fun h => hl.ne ((dist_self x).symm.trans (mem_shell.mp h).2)
  have h₃ : 3 ≤ B.card := by unfold B; rw [card_insert_of_notMem h₀]; exact Nat.succ_le_succ (h₂ x hx)
  have hc := h₃.trans (card_le_card hb)
  have h₄ : l ≤ ((B.card:ℝ)-2)*l := le_mul_of_one_le_left hl.le
    (by have ht : (3:ℝ) ≤ B.card := by exact_mod_cast h₃
        linarith only [ht])
  have hn : B ∈ S := by
    refine mem_filter.mpr ⟨mem_powerset.mpr hb,mem_insert_self _ _,?_⟩
    intro z hz
    apply le_trans _ h₄
    rcases mem_insert.mp hz with he|he
    · rw [he,dist_self]; exact hl.le
    exact (mem_shell.mp he).2.le
  obtain ⟨A,ha,hmax⟩ := exists_max_image S Finset.card ⟨B,hn⟩
  obtain ⟨ha,hx',hh⟩ := mem_filter.mp ha
  have hs := mem_powerset.mp ha
  suffices A = C by subst A; exact ⟨hh y hy,hc⟩
  by_contra he
  obtain ⟨z,hz,w,hw,hzw⟩ := H A hs ⟨x,hx'⟩
    (lt_of_le_of_ne (card_le_card hs) fun h => he (eq_of_subset_of_card_le hs h.ge))
  obtain ⟨hw,hw'⟩ := mem_sdiff.mp hw
  have h : insert w A ∈ S := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hw hs),mem_insert_of_mem hx',?_⟩
    intro p hp
    rw [card_insert_of_notMem hw',Nat.cast_add,Nat.cast_one]
    rcases mem_insert.mp hp with rfl|hp
    · linarith only [hh z hz,dist_triangle x z p,hzw]
    linarith only [hh p hp,hl]
  have := hmax _ h
  rw [card_insert_of_notMem hw'] at this
  omega
end

section
lemma zero_iff (hx : x ∈ unused X D s) :
    x ∈ zeroT X X D s t ↔ x ∉ active X t := by
  rw [zeroT,mem_filter,and_iff_right hx,card_eq_zero,mem_active,and_iff_right (unused_subset hx)]
  simp [eq_empty_iff_forall_notMem,mem_shell]

namespace StrongField
variable (N : StrongField X D s t l)
include N

lemma close_block (hj : 3 ≤ components X D)
    (hs : C ⊆ unused X D s) (hc : NoCut C l) (h₂ : ∀ x ∈ C, 2 ≤ (shell C x l).card) :
    NearField C D (min t (s-l)) := by
  intro x hx y hy
  obtain ⟨hd,hn⟩ := hc.width N.M.pos h₂ hx hy
  have hn' : (3:ℝ) ≤ C.card := by exact_mod_cast hn
  have hu : (C.card:ℝ) ≤ (unused X D s).card := by exact_mod_cast card_le_card hs
  have hh : 0 ≤ (C.card:ℝ)-2 := by linarith only [hn']
  by_cases he : 7*(D^2-s^2) < 12*(s^2-t^2)
  · have hw : l ≤ 7/6*(D-s) := by linarith only [N.L.fraction]
    have h : ((C.card:ℝ)-2)*l ≤ ((unused X D s).card-1:ℝ)*(7/6*(D-s)) :=
      mul_le_mul (by linarith only [hu]) hw N.M.pos.le (by linarith only [hu,hn'])
    have hw' : s-7/6*(D-s) ≤ min t (s-l) :=
      le_min (by linarith only [N.height,N.gap]) (by linarith only [hw])
    linarith only [hd,h,hw',N.high_span hj he]
  obtain ⟨hw,hw'⟩ := N.minor (le_of_not_gt he)
  have h : ((C.card:ℝ)-2)*l ≤ ((unused X D s).card-2:ℝ)*(0.77*(D-s)) :=
    mul_le_mul (by linarith only [hu]) hw.le N.M.pos.le (by linarith only [hu,hh])
  have hk : s-0.77*(D-s) ≤ min t (s-l) :=
    le_min hw'.le (by linarith only [hw])
  linarith only [hd,h,hk,N.rough_span hj]

lemma weight (hj : 3 ≤ components X D) (red : Bool) :
    distMult (unused X D s) l + ∑ x ∈ unused X D s, tariff X D s t l red x ≤
      3*(unused X D s).card := by
  by_contra! h
  obtain ⟨A,ha,hg,hc,h₂⟩ := small_block N.M.pos (fun _ hx => N.tariff_two hx) h
  exact hg.not_ge (N.contact_total ha (N.close_block hj ha hc h₂))

lemma raw_unused (hj : 3 ≤ components X D) :
    distMult (unused X D s) l + betweenCount (unused X D s) (rim X D s) l ≤
      3*(unused X D s).card := by
  simpa [tariff,betweenCount] using N.weight hj false

lemma red_unused (hj : 3 ≤ components X D) :
    distMult (unused X D s) l + betweenCount (zeroT X X D s t) (rim X D s) l ≤
      (unused X D s).card + 2*(zeroT X X D s t).card := by
  let Z := zeroT X X D s t
  let U := unused X D s
  have hs : Z ⊆ U := filter_subset _ _
  let f := tariff X D s t l true
  have h₁ : ∑ x ∈ Z, f x = betweenCount Z (rim X D s) l := by
    apply sum_congr rfl
    intro x hx
    simp [f,tariff,(zero_iff (hs hx)).mp hx]
  have h₂ : ∑ x ∈ U \ Z, f x = (U \ Z).card * 2 := by
    have h : ∑ x ∈ U \ Z, f x = ∑ _x ∈ U \ Z, 2 := by
      apply sum_congr rfl
      intro x hx
      obtain ⟨hx,hz⟩ := mem_sdiff.mp hx
      have h : x ∈ active X t := Classical.byContradiction fun he => hz ((zero_iff hx).mpr he)
      simp [f,tariff,h]
    simpa using h
  have h := N.weight hj true
  change distMult U l + ∑ x ∈ U, f x ≤ 3*U.card at h
  rw [← sum_sdiff hs,h₁,h₂] at h
  change distMult U l + betweenCount Z (rim X D s) l ≤ U.card + 2*Z.card
  have := card_sdiff_add_card_eq_card hs
  omega

end StrongField
end

section
namespace HighSmall
variable (G : HighSmall X D s t l)
include G

lemma same (ha : a ∈ active X D) (hx : x ∈ active X D) (hax : dist a x = l)
    (hb : b ∈ X) (hab : dist a b = D) : dist x b = D := by
  obtain ⟨c,hc,hxc⟩ := active_support hx
  by_contra hn
  have hac := (G.smallGap.shared hb (active_sub hc) (active_sub ha) (active_sub hx)
    hab hxc hax).resolve_right hn
  exact G.L.two_contacts G.high hac hax ((dist_comm _ _).trans hxc) hab
    (G.cap _ (active_sub hc) _ hb (G.no_triangle (active_sub ha) (active_sub hc) hb hac hab))
    (G.cap _ (active_sub hx) _ hb hn)

lemma tip (ha : a ∈ active X D) (hx : x ∈ active X D) (hax : dist a x = l) : a ∈ tipsD X D := by
  refine mem_sdiff.mpr ⟨ha,fun h => ?_⟩
  obtain ⟨b,hb,c,hc,hn,hab,hac⟩ := hub_pair h
  exact G.no_four (active_sub ha) (active_sub hx) hb hc (ne_of_length hax G.M.pos) hn hab hac
    (G.same ha hx hax hb hab) (G.same ha hx hax hc hac)

lemma pin_two (ha : a ∈ active X D) : (shell (active X D) a l).card ≤ 2 := by
  obtain ⟨b,hb,hab⟩ := active_support ha
  exact circles_bound (ne_of_length hab G.pos)
    (fun _ hx => (mem_shell.mp hx).2) (fun _ hx =>
      (dist_comm _ _).trans (G.same ha (shell_sub hx) (mem_shell.mp hx).2 (active_sub hb) hab))

end HighSmall

namespace StrongField
variable (G : StrongField X D s t l)
include G

lemma broad (hj : 3 ≤ components X D) : Broad X D s t := ⟨G.toThird,hj⟩

lemma simple_bound (hj : 3 ≤ components X D) :
    distMult (rim X D s) l + (rimOwners X D s).card ≤ (simpleRim X D s).card := by
  have hh : links (rim X D s) (rim X D s) l ⊆ links (simpleRim X D s) (simpleRim X D s) l := by
    intro m hm
    obtain ⟨ha,hb,h⟩ := mem_links.mp hm
    exact mem_links.mpr ⟨mem_filter.mpr ⟨ha,G.rimGap.short_one (G.broad hj) ha hb h⟩,
      mem_filter.mpr ⟨hb,G.rimGap.short_one (G.broad hj) hb ha ((dist_comm _ _).trans h)⟩,h⟩
  have he := card_le_card hh
  rw [links_twice _ G.M.pos,links_twice _ G.M.pos] at he
  have h : distMult (simpleRim X D s) l + (rimOwners X D s).card ≤
      betweenCount X (simpleRim X D s) s := by
    apply partition_arcs G.positive G.M.pos
    · exact fun _ hx _ hy => G.rest_limit (rim_sub (simple_sub hx)) (simple_X hy)
    intro x hx y hy hxy
    obtain ⟨a,ha,hxa,hya⟩ := G.rimGap.rim_common (simple_sub hx) (simple_sub hy) hxy
    exact ⟨a,ha,(dist_comm _ _).trans hxa,(dist_comm _ _).trans hya⟩
  rw [between_comm] at h
  have hi : betweenCount (simpleRim X D s) X s ≤ (simpleRim X D s).card * 1 :=
    bound_between (fun _ hx => (mem_filter.mp hx).2)
  omega

lemma gap_between (hab : dist a b = D) (hax : dist a x = l) (hxb : dist x b = D)
    (hay : dist a y = s) (hby : dist b y ≤ s) (hxy : dist x y ≤ t) : False := by
  have h := along_eq a x b
  have h' := along_eq a b y
  have k := coords a x b
  have hk := coords a x y
  have hd := coord_dot a x b y
  rw [hax,hab,hxb] at h
  rw [hab,hay] at h'
  rw [hax,hab] at k
  rw [hax,hay] at hk
  rw [hax] at hd
  obtain ⟨h₁,h₂⟩ := G.rimGap.projection hax hay hxy
  have hl := G.M.pos
  have hp := G.pos
  have hm : |turn a x b| ≤ l*D := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs,mul_pow]
    linarith only [k,sq_nonneg (along a x b)]
  have hn : turn a x b * turn a x y ≤ l*D*|turn a x y| :=
    (le_abs_self _).trans (by rw [abs_mul];exact mul_le_mul_of_nonneg_right hm (abs_nonneg _))
  have hi := rim_projection_sum hl G.positive h₁ hk
  have hu : 0 < 2*D-l := by linarith only [G.short,G.gap,hl]
  have ha : D^2 ≤ 2*along a b y := by linarith only [h',sq_cap hby]
  linarith only [hd,hn,congrArg (fun u => along a x y*u) h,
    mul_le_mul_of_nonneg_left ha (sq_nonneg l),mul_le_mul_of_nonneg_left hi (sq_nonneg l),
    mul_lt_mul_of_pos_left h₂ (mul_pos hl hu),mul_le_mul_of_nonneg_right G.L.radical
      (mul_pos G.positive (sq_pos_of_pos hl)).le,mul_pos (sq_pos_of_pos hl) (sq_pos_of_pos (sub_pos.mpr G.gap))]

lemma same_empty (ha : a ∈ active X D) (hx : x ∈ active X D) (hax : dist a x = l) :
    shell (outer X D s) a s = ∅ := by
  obtain ⟨b,hb,hab⟩ := active_support ha
  have hxb := G.same ha hx hax (active_sub hb) hab
  apply eq_empty_iff_forall_notMem.mpr
  intro y hy
  obtain ⟨hy,hay⟩ := mem_shell.mp hy
  have hby := G.tip_limit (G.tip ha hx hax) (active_sub hb) hab hy hay
  have hxy := G.cap _ (active_sub hx) _ (outer_X hy) (fun h =>
    G.gap.ne (hay.symm.trans (by
      have he := tipsD_unique (G.tip hx ha ((dist_comm _ _).trans hax))
        (active_sub hb) (outer_X hy) hxb h
      rw [← he,hab])))
  have hh := G.unequal_partners (active_sub hb) (active_sub ha) (active_sub hx)
    (ne_of_length hax G.M.pos) ((dist_comm _ _).trans hab) ((dist_comm _ _).trans hxb)
    hy (by rintro rfl;exact G.gap.ne (hay.symm.trans hab)) hby
  rw [dist_comm y a,dist_comm y x,hay] at hh
  exact G.gap_between hab hax hxb hay hby
    (G.cap_t (active_sub hx) (outer_X hy) (lt_of_le_of_ne hxy (Ne.symm hh)))

end StrongField
end

section
namespace StrongField
variable (G : StrongField X D s t l)
include G

lemma leaf_only (hj : 3 ≤ components X D) (ha : a ∈ tipsD X D) (hb : b ∈ X)
    (hab : dist a b = D) (hw : w ∈ rest X D) (haw : dist a w = l)
    (hy : y ∈ X) (hwy : dist w y = s) : y = b := by
  by_contra hn
  have xa := active_sub (tipsD_sub ha)
  have hwb := G.forced hb hw hab haw
  have hay := G.cap _ xa _ hy (fun h => hn (tipsD_unique ha hy hb h hab))
  have ht' : ¬ dist a y ≤ t := by
    intro ht
    have hwa := (dist_comm _ _).trans haw
    have h₁ := along_eq w a b
    have h₂ := coords_dist w a b y
    rw [hwa,hwb,hab] at h₁
    rw [hwa] at h₂
    have h₃ := (G.rimGap.projection hwa hwy ht).1
    have hl := G.M.pos
    have hs := G.positive
    have hp : Real.sqrt 3*s*l < along w a y - along w a b := by
      linarith only [h₁,h₃,G.L.small]
    have hk := (sq_lt_sq₀ (by positivity) ((by positivity :
      0 ≤ Real.sqrt 3*s*l).trans hp.le)).mpr hp
    rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)] at hk
    linarith only [hk,h₂,sq_nonneg (turn w a b-turn w a y),
      mul_le_mul_of_nonneg_left (sq_cap (G.bound _ hb _ hy)) (sq_nonneg l),
      mul_le_mul_of_nonneg_right G.major (sq_nonneg l),sq_nonneg (s*l)]
  have hby := G.cap _ hb _ hy (fun hh => ht'
    ((G.broad hj).shared xa hy hb ((dist_comm _ _).trans hab) hh))
  have he := G.next xa hy hay (lt_of_not_ge ht')
  exact G.L.no_common hab haw hwb he hby hwy

lemma leaf_owner (hj : 3 ≤ components X D) (ha : a ∈ tipsD X D) (hb : b ∈ X)
    (hab : dist a b = D) (hw : w ∈ rest X D) (haw : dist a w = l) :
    b ∈ rimOwners X D s ∧ w ∈ simpleRim X D s := by
  have hwb := G.forced hb hw hab haw
  have he : w ∈ simpleRim X D s := by
    refine mem_filter.mpr ⟨mem_rim.mpr ⟨hw,mem_pin (rest_sub hw) hb hwb⟩,card_le_one.mpr ?_⟩
    intro y hy z hz
    exact (G.leaf_only hj ha hb hab hw haw (shell_sub hy) (mem_shell.mp hy).2).trans
      (G.leaf_only hj ha hb hab hw haw (shell_sub hz) (mem_shell.mp hz).2).symm
  exact ⟨mem_linked.mpr ⟨hb,w,he,(dist_comm _ _).trans hwb⟩,he⟩

end StrongField
end

section
def leafSurplus (A : Finset Pt) (D : ℝ) (a : Pt) := (shell A a D).card - 1

def leafSum (X A : Finset Pt) (D : ℝ) := ∑ a ∈ hubs X D, leafSurplus A D a

def closeLeaves (X : Finset Pt) (D l : ℝ) := active (active X D) l

def nearHubs (X : Finset Pt) (D l : ℝ) := linked (hubs X D) (rest X D) l

lemma surplus_mono (h : A ⊆ B) : leafSurplus A D a ≤ leafSurplus B D a :=
  Nat.sub_le_sub_right (card_le_card (shell_mono h)) 1

lemma leafSum_count (h : A ⊆ tipsD X D) :
    leafSum X A D + (linked (active X D) A D).card = A.card := by
  have ha : betweenCount (active X D) A D = A.card := by
    rw [between_comm]
    have hh : betweenCount A (active X D) D = ∑ _x ∈ A, 1 := by
      apply sum_congr rfl
      intro x hx
      rw [shell_active (active_sub (tipsD_sub (h hx))),tipsD_one (h hx)]
    rw [hh];simp
  have hv : (∑ a ∈ active X D, leafSurplus A D a) = leafSum X A D := by
    symm
    apply sum_subset hubs_pin
    intro a ha hn
    have hk : (shell A a D).card ≤ 1 :=
      (card_le_card (shell_mono ((h.trans tipsD_sub).trans active_sub))).trans_eq
        (tipsD_one (mem_sdiff.mpr ⟨ha,hn⟩))
    exact Nat.sub_eq_zero_of_le hk
  rw [← hv,linked_count,← sum_add_distrib,← ha]
  apply sum_congr rfl
  intro a _
  unfold leafSurplus
  split <;> omega

lemma SmallGap.rest_count (G : SmallGap X D s l) (h : A ⊆ active X D) :
    betweenCount A (rest X D) l = (linked A (rest X D) l).card := by
  rw [linked_count]
  apply sum_congr rfl
  intro a ha
  have := G.one (h ha)
  split <;> omega

lemma HighSmall.close_tips (G : HighSmall X D s t l) : closeLeaves X D l ⊆ tipsD X D := by
  intro a ha
  obtain ⟨ha,b,hb,h⟩ := mem_active.mp ha
  exact G.tip ha hb h

lemma HighSmall.close_edges (G : HighSmall X D s t l) :
    distMult (active X D) l + (linked (active X D) (closeLeaves X D l) D).card ≤
      (closeLeaves X D l).card := by
  have h : distMult (closeLeaves X D l) l + (linked (active X D) (closeLeaves X D l) D).card ≤
      betweenCount (active X D) (closeLeaves X D l) D := by
    apply partition_arcs G.pos G.M.pos
    · exact fun _ hx _ hy => G.bound _ (active_sub (active_sub hx)) _ (active_sub (active_sub hy))
    intro x hx y hy he
    obtain ⟨a,ha,hxa⟩ := active_support (active_sub hx)
    exact ⟨a,ha,(dist_comm _ _).trans hxa,(dist_comm _ _).trans
      (G.same (active_sub hx) (active_sub hy) he (active_sub ha) hxa)⟩
  have hh : betweenCount (active X D) (closeLeaves X D l) D ≤ (closeLeaves X D l).card := by
    rw [between_comm]
    simpa using bound_between (A:=closeLeaves X D l) (B:=active X D) (d:=D) (k:=1)
      (fun _ hx => by rw [shell_active (active_sub (active_sub hx)),tipsD_one (G.close_tips hx)])
  exact (congrArg (· + (linked (active X D) (closeLeaves X D l) D).card)
    (active_eq (active X D) l).symm).le.trans (h.trans hh)

lemma HighSmall.leaf_min (G : HighSmall X D s t l) :
    distMult (active X D) l ≤ leafSum X (closeLeaves X D l) D := by
  have := G.close_edges
  have := leafSum_count G.close_tips
  omega

lemma StrongField.leaf_rest (G : StrongField X D s t l) (hj : 3 ≤ components X D) :
    betweenCount (active X D) (rest X D) l ≤
      (nearHubs X D l).card + (rimOwners X D s).card + leafSum X (tipsD X D) D := by
  let A := linked (tipsD X D) (rest X D) l
  have hs : A ⊆ tipsD X D := linked_sub
  have h : linked (active X D) A D ⊆ rimOwners X D s := by
    intro b hb
    obtain ⟨hb,a,ha,hba⟩ := mem_linked.mp hb
    obtain ⟨ha,w,hw,haw⟩ := mem_linked.mp ha
    exact (G.leaf_owner hj ha (active_sub hb) ((dist_comm _ _).trans hba) hw haw).1
  have hh : leafSum X A D ≤ leafSum X (tipsD X D) D := sum_le_sum fun _ _ => surplus_mono hs
  have he : betweenCount (active X D) (rest X D) l = A.card + (nearHubs X D l).card := by
    rw [between_sum _ _ _ _ hubs_pin,G.smallGap.rest_count hubs_pin,
      G.smallGap.rest_count (show (active X D \ hubs X D) ⊆ active X D from tipsD_sub)]
    rfl
  have := leafSum_count hs
  have := card_le_card h
  omega
end

section
namespace Top
variable (T : Top X D s)
include T

lemma leaf_count (ha : a ∈ hubs X D) :
    (shell (tipsD X D) a D).card + (shell (hubs X D) a D).card = (middleD X D a).card + 2 := by
  have h : shell (tipsD X D) a D = shell (active X D) a D \ shell (hubs X D) a D := by
    ext x
    simp only [tipsD,mem_shell,mem_sdiff]
    tauto
  rw [h,card_sdiff_add_card_eq_card (shell_mono hubs_pin),shell_active (hubs_X ha),← T.ends_card ha]
  exact (card_sdiff_add_card_eq_card visible_sub).symm

lemma surplus_limit : leafSum X (tipsD X D) D + isolatedD X D ≤ extrasD X D + components X D := by
  have h (a : Pt) (ha : a ∈ hubs X D) :
      2*leafSurplus (tipsD X D) D a + (shell (hubs X D) a D).card ≤ 2*(middleD X D a).card + 2 := by
    have := T.leaf_count ha
    have := T.hubs_two a
    unfold leafSurplus
    omega
  have hh := sum_le_sum h
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,sum_const,smul_eq_mul,T.middle_total] at hh
  have he := between_self (hubs X D) T.pos
  have := T.hub_edges
  unfold betweenCount at he
  unfold leafSum
  omega

lemma surplus_loss : 2*leafSum X (tipsD X D) D ≤ missV X D s := by
  have he : (1:ℝ)^2=1 := by norm_num
  have := T.surplus_limit
  have := T.outer_sum
  have := T.vv_limit he
  have := T.open_count he
  have := T.vr_count he
  have := T.hub_edges
  have := T.hub_bound
  unfold extrasD at *
  omega

lemma closed_loss (hC : C ⊆ active X D) (he : ∀ a ∈ C, shell (outer X D s) a s = ∅) :
    2*C.card ≤ missV X D s := by
  have k : betweenCount C (outer X D s) s = 0 := sum_eq_zero (fun a ha => by rw [he a ha,card_empty])
  have hh := between_sum _ (outer X D s) _ s hC
  rw [k] at hh
  have hl := bound_between (A:=active X D \ C) (fun _ ha => T.outer_s (mem_sdiff.mp ha).1)
  have := card_sdiff_add_card_eq_card hC
  unfold missV
  omega

lemma raw_corners : 2*distMult X s + 2*(unused X D s).card + missV X D s ≤
    2*X.card + (active X D).card + (cornersY X D s).card := by
  have he : (1:ℝ)^2=1 := by norm_num
  have h : betweenCount (singleEnd X D s) (active X D) s ≤
      (singleEnd X D s).card + (cornersY X D s).card :=
    two_between (fun _ hz => T.rest_two (rim_sub (single_sub hz)))
  have := T.cornersY_count he
  have := card_le_card (openCorners_sub (X:=X) (D:=D) (s:=s) (e:=(1:ℝ)))
  have := card_le_card (fixed_sub (X:=X) (D:=D) (s:=s))
  have := T.hub_bound
  have := T.split_outer
  have := T.outer_sum
  have := T.all_steps he
  have := T.open_count he
  have := point_sum X D s
  have := T.vr_count he
  omega

omit T in
lemma corner_complement :
    (simpleRim X D s).card + (cornersY X D s).card ≤ (rim X D s).card := by
  have h : cornersY X D s ⊆ rim X D s \ simpleRim X D s := by
    intro z hz
    obtain ⟨hz,hh⟩ := mem_heavy.mp hz
    refine mem_sdiff.mpr ⟨single_sub hz,fun he => ?_⟩
    have := (hh.trans (card_le_card (shell_mono active_sub))).trans (mem_filter.mp he).2
    omega
  have := card_le_card h
  have := card_sdiff_add_card_eq_card (simple_sub (X:=X) (D:=D) (s:=s))
  omega

end Top

lemma StrongField.shortage (G : StrongField X D s t l) (hj : 3 ≤ components X D) :
    3 + missV X D s ≤ (nearHubs X D l).card + distMult (active X D) l + leafSum X (tipsD X D) D := by
  have h := G.M.many G.toTop
  rw [split_mult (active_sub (d:=D)) G.M.pos,← show rest X D = X \ active X D from rfl,
    split_rest X D s G.M.pos] at h
  have := G.many
  have := G.raw_corners
  have := Top.corner_complement (X:=X) (D:=D) (s:=s)
  have := G.leaf_rest hj
  have := G.raw_unused hj
  have := G.simple_bound hj
  have := card_rest X D
  have hi : (unused X D s).card + (rim X D s).card = (rest X D).card :=
    card_sdiff_add_card_eq_card rim_sub
  omega
end

section
structure SelectedHub (X : Finset Pt) (D s l : ℝ) (a b c z y : Pt) : Prop
    extends FixedCorner X D s a b c z where
  short_leg : dist a z = l
  long_base : l < dist b c
  hy : y ∈ outer X D s
  ay : dist a y = s

namespace StrongField
variable (G : StrongField X D s t l)
include G

lemma close_silent (ha : a ∈ closeLeaves X D l) : shell (outer X D s) a s = ∅ := by
  obtain ⟨ha,b,hb,h⟩ := mem_active.mp ha
  exact G.same_empty ha hb h

lemma selected (hj : 3 ≤ components X D) : ∃ a b c z y, SelectedHub X D s l a b c z y := by
  let A := nearHubs X D l
  let B := closeLeaves X D l
  let R := linked (active X D) B D
  have hs : A ⊆ hubs X D := linked_sub
  have hb : B ⊆ tipsD X D := G.close_tips
  have h₀ : Disjoint (A \ R) B := by
    apply disjoint_left.mpr
    exact fun _ hx hy => (mem_sdiff.mp (hb hy)).2 (hs (mem_sdiff.mp hx).1)
  have he : ∃ a ∈ A \ R, (shell (outer X D s) a s).Nonempty := by
    by_contra! hn
    have h₁ : (A \ R) ∪ B ⊆ active X D :=
      union_subset ((sdiff_subset.trans hs).trans hubs_pin) (hb.trans tipsD_sub)
    have hh := G.closed_loss h₁ (fun x hx => (mem_union.mp hx).elim
      (fun h => by simpa using hn x h) G.close_silent)
    rw [card_union_of_disjoint h₀] at hh
    have hk : A.card ≤ (A \ R).card + R.card := by
      have := card_le_card (show A ⊆ (A \ R) ∪ R from
        fun x hx => mem_union.mpr (if h : x ∈ R then .inr h else .inl (mem_sdiff.mpr ⟨hx,h⟩)))
      exact this.trans (card_union_le _ _)
    have hk' := G.close_edges
    change distMult (active X D) l + R.card ≤ B.card at hk'
    have hm := G.shortage hj
    change 3 + missV X D s ≤ A.card + distMult (active X D) l + leafSum X (tipsD X D) D at hm
    have := G.surplus_loss
    omega
  obtain ⟨a,ha,y,hy⟩ := he
  obtain ⟨ha,hnot⟩ := mem_sdiff.mp ha
  obtain ⟨ha,z,hz,haz⟩ := mem_linked.mp ha
  obtain ⟨b,c,_,_,L⟩ := G.fan_ends ha (show (1:ℝ)^2=1 by norm_num)
  have F := G.shortest_corner L hz haz
  refine ⟨a,b,c,z,y,F,haz,?_,shell_sub hy,(mem_shell.mp hy).2⟩
  refine (G.M.le F.xb F.xc F.ne).lt_of_ne fun hn => hnot ?_
  exact mem_linked.mpr ⟨F.va,b,mem_pin F.vb F.vc hn.symm,F.ab⟩

lemma fixed_base (hj : 3 ≤ components X D) (F : FixedCorner X D s a b c z) :
    l < dist b c := by
  obtain ⟨u,v,w,p,q,H⟩ := G.selected hj
  have he := corner_sq H.ne H.az H.ab H.ac H.zb H.zc
  rw [H.short_leg] at he
  have hh := corner_sq F.ne F.az F.ab F.ac F.zb F.zc
  have hs := (sq_le_sq₀ G.M.pos.le dist_nonneg).mpr (G.M.le F.xa F.xz F.az)
  have h₁ : 0 ≤ D^2-s^2-dist a z^2 := by linarith only [F.gap_sq]
  have h₂ : D^2-s^2-dist a z^2 ≤ D^2-s^2-l^2 := by linarith only [hs]
  have h₃ := (sq_le_sq₀ h₁ (h₁.trans h₂)).mpr h₂
  have hp : 0 ≤ 4*s^2-dist b c^2 := by linarith only [sq_cap F.cap_bc,sq_nonneg s]
  have h₄ : dist v w^2 ≤ dist b c^2 := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos G.M.pos)
    linarith only [he,hh,h₃,mul_le_mul_of_nonneg_left hs hp]
  exact H.long_base.trans_le ((sq_le_sq₀ dist_nonneg dist_nonneg).mp h₄)

end StrongField
end

section
lemma StrongField.side_long (G : StrongField X D s t l) (hj : 3 ≤ components X D)
    (ha : a ∈ X) (hb : b ∈ X) (hab : dist a b = D) (hy : y ∈ outer X D s)
    (hay : dist a y = s) : l < dist b y := by
  have hn : b ≠ y := fun h => G.gap.ne (hay.symm.trans (h ▸ hab))
  refine (G.M.le hb (outer_X hy) hn).lt_of_ne fun k => ?_
  have hv := mem_pin' ha hb hab
  rcases mem_union.mp hy with hy|hy
  · have h := G.same hv hy k.symm ha ((dist_comm _ _).trans hab)
    exact G.gap.ne (hay.symm.trans ((dist_comm _ _).trans h))
  by_cases h : b ∈ hubs X D
  · obtain ⟨u,v,_,_,L⟩ := G.fan_ends h (show (1:ℝ)^2=1 by norm_num)
    have F := G.shortest_corner L (inner_rest hy) k.symm
    exact (mem_sdiff.mp F.yz).2 hy
  have hl := (G.leaf_owner hj (mem_sdiff.mpr ⟨hv,h⟩) ha ((dist_comm _ _).trans hab)
    (inner_rest hy) k.symm).2
  obtain ⟨_,x,hx,hyx⟩ := mem_active.mp hy
  exact active_ne_rest (mem_pin ha hb hab) hx
    (simple_unique hl ha (rest_sub hx) ((dist_comm _ _).trans hay) hyx)

lemma FixedCorner.side_gap (F : FixedCorner X D s a b c z)
    (G : StrongField X D s t l) (hj : 3 ≤ components X D)
    (haz : dist a z = l) (hy : y ∈ outer X D s) (hay : dist a y = s)
    (ht : turn a b z * turn a b y ≤ 0) :
    2*l^2 < D^2-2*s^2+t^2 := by
  have hb := G.side_long hj F.xa F.xb F.ab hy hay
  have h₁ := along_eq a b z
  have h₂ := along_eq a b y
  have h₃ := along_eq a z y
  have h₄ := coords a b z
  have h₅ := coords a b y
  have h₆ := coord_dot a b z y
  rw [F.ab,haz,dist_comm b z,F.zb] at h₁
  rw [F.ab,hay] at h₂
  rw [haz,hay] at h₃
  rw [F.ab,haz] at h₄
  rw [F.ab,hay] at h₅
  rw [F.ab] at h₆
  have hA := F.proj_pos
  have hB : 0 < along a b y := by
    linarith only [h₂,sq_cap (F.bound _ F.xb _ (outer_X hy)),sq_pos_of_pos F.positive]
  have hU : 0 < D^2-along a b y-along a b z := by
    linarith only [h₁,h₂,(sq_lt_sq₀ G.M.pos.le dist_nonneg).mpr hb]
  have hT : turn a b z^2 ≤ turn a b y^2 := by
    linarith only [h₄,h₅,mul_pos hU (add_pos hU (add_pos hB hB)),
      congrArg (fun v => D^2*v) h₁]
  have hTT : turn a b z^2 ≤ -(turn a b z*turn a b y) := by
    apply (sq_le_sq₀ (sq_nonneg _) (neg_nonneg.mpr ht)).mp
    rw [neg_sq,mul_pow,pow_two (turn a b z^2)]
    exact mul_le_mul_of_nonneg_left hT (sq_nonneg _)
  have h₇ : l^2 < along a b z-along a z y := by
    apply lt_of_mul_lt_mul_left _ (sq_nonneg D)
    linarith only [hTT,h₄,h₆,mul_pos hU hA]
  have hyz := G.cap_t F.xz (outer_X hy) (F.away (outer_X hy) hay.le)
  linarith only [h₁,h₃,h₇,sq_cap hyz]

lemma StrongField.leg_gap (G : StrongField X D s t l) (hj : 3 ≤ components X D) :
    2*l^2 < D^2-2*s^2+t^2 := by
  obtain ⟨a,b,c,z,y,F⟩ := G.selected hj
  by_cases h : turn a b z * turn a b y ≤ 0
  · exact F.side_gap G hj F.short_leg F.hy F.ay h
  apply F.swap.side_gap G hj F.short_leg F.hy F.ay
  have ht := (diam_side F.ne F.az F.ab F.ac F.zb F.zc).2
  rw [turn_swap a z b,turn_swap a z c] at ht
  by_contra! he
  have hb := mul_pos (not_le.mp h) he
  rw [mul_mul_mul_comm] at hb
  have heq : turn a b z = -turn a c z := by linarith only [ht]
  rw [heq,neg_mul,← sq] at hb
  exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
    (F.same F.hy F.ay).le)) hb
end

section
def clashEnds (X : Finset Pt) (D s t : ℝ) (a : Pt) :=
  (visible X a D).filter fun b => (a,b) ∈ clashes X X D s t

lemma clashes_card (X : Finset Pt) (D s t : ℝ) :
    (clashes X X D s t).card = ∑ a ∈ hubs X D, (clashEnds X D s t a).card := by
  have hs : clashes X X D s t ⊆ fanDirs X D := clashes_sub.trans (filter_subset _ _)
  have h := sum_fanDirs X D (fun o => if o ∈ clashes X X D s t then 1 else 0)
  rw [← card_filter,filter_mem_eq_inter,inter_eq_right.mpr hs] at h
  simpa only [clashEnds,card_filter] using h

lemma rises_hub : fanRises X D s t a ⊆ shell (hubs X D) a D := by
  intro b hb
  obtain ⟨_,_,_,_,_,F,_⟩ := mem_filter.mp hb
  exact mem_shell.mpr ⟨hub_of F.hb F.hy F.ha F.ya F.by' ((dist_comm _ _).trans F.ab),F.ab⟩

lemma clashes_leaf : clashEnds X D s t a ⊆ shell (tipsD X D) a D := by
  intro b hb
  obtain ⟨hb,h⟩ := mem_filter.mp hb
  exact mem_shell.mpr ⟨(mem_terminalDirs.mp (clashes_sub h)).2,(mem_shell.mp (visible_sub hb)).2⟩

lemma clashes_fix (hn : (clashEnds X D s t a).Nonempty) :
    a ∈ fixedHubs X D s := by
  obtain ⟨b,hb⟩ := hn
  obtain ⟨_,c,z,y,H,_⟩ := mem_filter.mp (mem_inter.mp (mem_filter.mp hb).2).2
  exact H.marked

lemma HighField.claim_clear (G : HighField X D s t) (ha : a ∈ claims X D s t) :
    middleD X D a = ∅ ∧ (shell (hubs X D) a D).card = 2 := by
  obtain ⟨u,v,L,_,h,hu,hv⟩ := G.claim_pair ha
  obtain ⟨b,z,F,K⟩ := L.forward G h
  obtain ⟨x,hx,hvx,hzx⟩ := K.exists_t
  have hn : x ≠ a := fun he => G.lt.ne (hzx.symm.trans (he ▸ F.zb))
  have H : FanEdge X D s a v u x :=
    ⟨L.xu,L.xc,L.xa,hx,L.uc,L.ua,hvx,F.forward G K L.ne hx hvx hzx,L.ne,hn⟩
  have hs : ({u,v} : Finset Pt) ⊆ shell (hubs X D) a D :=
    insert_subset (mem_shell.mpr ⟨hu,L.ua⟩) (singleton_subset_iff.mpr (mem_shell.mpr ⟨hv,L.uc⟩))
  refine ⟨L.clear H,le_antisymm (G.hubs_two a) ?_⟩
  simpa [L.ne] using card_le_card hs

lemma StrongField.fixed_closed (G : StrongField X D s t l) (hj : 3 ≤ components X D)
    (ha : a ∈ fixedHubs X D s) : shell (closeLeaves X D l) a D = ∅ := by
  obtain ⟨_,b,c,z,F⟩ := mem_filter.mp ha
  apply eq_empty_iff_forall_notMem.mpr
  intro u hu
  obtain ⟨hu,hau⟩ := mem_shell.mp hu
  obtain ⟨hu,v,hv,huv⟩ := mem_active.mp hu
  have hav := (dist_comm _ _).trans (G.same hu hv huv F.xa ((dist_comm _ _).trans hau))
  have hn := ne_of_length huv G.M.pos
  have hh := G.fixed_base hj F
  rcases G.no_extra F (active_sub hu) hau with rfl|rfl <;>
    rcases G.no_extra F (active_sub hv) hav with rfl|rfl
  · exact hn rfl
  · exact hh.ne huv.symm
  · exact hh.ne (huv.symm.trans (dist_comm _ _))
  · exact hn rfl
end

section
namespace StrongField
variable (G : StrongField X D s t l)
include G

lemma hub_saving (hj : 3 ≤ components X D) (ha : a ∈ hubs X D) :
    leafSurplus (tipsD X D) D a + leafSurplus (closeLeaves X D l) D a +
      (fanRises X D s t a).card + (fanEchoes X D s t a).card +
      (if a ∈ claims X D s t then 1 else 0) + (clashEnds X D s t a).card ≤
      (shell (tipsD X D) a D).card + 1 + 2*(middleD X D a).card := by
  have := G.leaf_count ha
  have := G.hubs_two a
  have := G.fan_cost ha
  have h₁ := surplus_mono (D:=D) (a:=a) G.close_tips
  have h₂ := card_le_card (clashes_leaf (X:=X) (D:=D) (s:=s) (t:=t) (a:=a))
  have h₃ := card_le_card (rises_hub (X:=X) (D:=D) (s:=s) (t:=t) (a:=a))
  have h₄ : (fanEchoes X D s t a).card ≤ 2 :=
    (card_le_card (filter_subset _ _)).trans_eq (G.ends_card ha)
  unfold leafSurplus at *
  split
  · rename_i h
    obtain ⟨he,hh⟩ := G.claim_clear h
    have := card_eq_zero.mpr he
    omega
  by_cases h : (clashEnds X D s t a).Nonempty
  · have ha' := clashes_fix h
    obtain ⟨_,_,_,_,F⟩ := mem_filter.mp ha'
    have := card_eq_zero.mpr (G.fixed_empty F)
    have := card_eq_zero.mpr (G.fixed_closed hj ha')
    omega
  have := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp h)
  omega

lemma hub_total (hj : 3 ≤ components X D) :
    leafSum X (tipsD X D) D + leafSum X (closeLeaves X D l) D +
      (claims X D s t).card + (clashes X X D s t).card ≤
      (active X D).card + lostMiddle X D s t := by
  have h := sum_le_sum fun a ha => G.hub_saving hj (a:=a) ha
  simp only [sum_add_distrib,sum_const,smul_eq_mul,mul_one,← mul_sum,G.middle_total] at h
  have h₀ : (claims X D s t).card = ∑ a ∈ hubs X D, if a ∈ claims X D s t then 1 else 0 := by
    rw [← card_filter,filter_mem_eq_inter,inter_eq_right.mpr (show claims X D s t ⊆ hubs X D from
      filter_subset _ _)]
  have h₁ : (rises X D s t).card = ∑ a ∈ hubs X D, (fanRises X D s t a).card := by
    simp only [rises,fanRises,card_filter,sum_fanDirs]
  have h₂ : (echoes X D s t).card = ∑ a ∈ hubs X D, (fanEchoes X D s t a).card := by
    simp only [echoes,fanEchoes,card_filter,sum_fanDirs]
  rw [← h₀,← h₁,← h₂,← clashes_card] at h
  have := G.echo_total
  have := G.few_extras
  have := G.ends_count
  have hi : (tipsD X D).card + (hubs X D).card = (active X D).card :=
    card_sdiff_add_card_eq_card hubs_pin
  unfold leafSum betweenCount at *
  omega

lemma rest_need (hj : 3 ≤ components X D) :
    (rest X D).card + 2*(zeroT X X D s t).card +
      (oneT X X D s t).card + 3 ≤ distMult (rest X D) l + (nearHubs X D l).card + (rimOwners X D s).card := by
  have h := G.M.many G.toTop
  rw [split_mult (active_sub (d:=D)) G.M.pos,← show rest X D = X \ active X D from rfl] at h
  have := card_rest X D
  have := G.hub_total hj
  have := G.leaf_min
  have := G.leaf_rest hj
  have := G.loss_limit
  omega

end StrongField
end

section
lemma MidRay.trough_bound (H : MidRay e z a x b) (hu : z ≠ u)
    (ha : rayProj z u x ≤ rayProj z u a) (hb : rayProj z u x ≤ rayProj z u b)
    (ha' : -l ≤ rayProj z u a) (hb' : -l ≤ rayProj z u b) (hl : 0 ≤ l) :
    2*dist z u ≤ 3*l := by
  let y := z + (z-u)
  have he : y-z = -(u-z) := by unfold y; abel
  have hd : dist z y = dist z u := by
    rw [dist_comm z y,dist_comm z u,dist_eq_norm,dist_eq_norm,he,norm_neg]
  have hn := dist_pos.mp (hd.symm ▸ dist_pos.mpr hu : 0 < dist z y)
  have hp (v : Pt) : rayProj z y v = -rayProj z u v := by
    rw [rayProj,rayProj,along,along,he,inner_neg_left,neg_div]
  have hk := H.peak (u:=y) (by rw [hp,hp];exact neg_le_neg ha)
    (by rw [hp,hp];exact neg_le_neg hb) hn
  rw [← hd]
  exact hk.peak_bound (by rw [hp];linarith only [ha']) (by rw [hp];linarith only [hb']) hl

lemma strong_ray_limit (hl : 0 < l) (hr : 0 < s-l) (hrt : s-l ≤ t) (ht : t+l < D)
    (hd : l ≤ dist z u) (hu : dist z u ≤ s)
    (ha : s-l ≤ dist z a) (hua : dist u a ≤ s) :
    -l ≤ rayProj z u a ∧ dist z u^2+t^2-D^2 ≤ 2*t*rayProj z u a := by
  have hh := ray_above hr ha hu hua
  have h : -l ≤ rayProj z u a := by
    apply le_of_mul_le_mul_left _ hr
    linarith only [hh,(sq_le_sq₀ hl.le dist_nonneg).mpr hd]
  have ht' := hr.trans_le hrt
  refine ⟨h,?_⟩
  linarith only [hh,mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hrt),
    (sq_lt_sq₀ (by positivity) (by linarith only [ht,ht',hl])).mpr ht]

lemma StrongField.hollow (G : StrongField X D s t l) (H : MidRay e z a x b)
    (ha : s-l ≤ dist z a) (ha' : dist z a ≤ t) (hb : s-l ≤ dist z b)
    (hx : dist z x ≤ t) (hu : dist z u ≤ t)
    (hua : dist u a ≤ s) (hub : dist u b ≤ s) (hux : dist u x = D) : False := by
  have hr : 0 < s-l := by linarith only [G.length.1,G.pos]
  have hd : 3*l < 2*dist z u := by
    linarith only [G.L.fraction,G.separation,G.M.pos,hux,dist_triangle u z x,dist_comm u z,hx]
  have hd' : l ≤ dist z u := by linarith only [hd,G.M.pos]
  have hs := hu.trans G.lt.le
  obtain ⟨ha₁,ha₂⟩ := strong_ray_limit G.M.pos hr (ha.trans ha') G.third_gap hd' hs ha hua
  obtain ⟨hb₁,hb₂⟩ := strong_ray_limit G.M.pos hr (ha.trans ha') G.third_gap hd' hs hb hub
  have hh := ray_below G.tpos H.left.ac hx (hs.trans G.gap.le) hux.ge
  have hp : 0 < 2*t := by linarith only [G.tpos]
  exact hd.not_ge (H.trough_bound (dist_pos.mp (G.M.pos.trans_le hd'))
    (le_of_mul_le_mul_left (hh.trans ha₂) hp) (le_of_mul_le_mul_left (hh.trans hb₂) hp)
    ha₁ hb₁ G.M.pos.le)
end

section
lemma near_middle (he : e^2=1) (h : Spin e z a b) (k : Spin e a x b)
    (ha : dist z a ≤ dist a b) (hb : dist z b ≤ dist a b)
    (ha' : dist a x ≤ dist a b) (hb' : dist b x ≤ dist a b) (hh : 0 ≤ along z a b) :
    MidRay e z a x b := by
  have h₁ := signed_trans k h.rot (strict_along hb' k.ab)
    (by rw [along_last]; exact sq_pos_of_pos (dist_pos.mpr k.ac))
    (strict_along ((dist_comm _ _).trans_le hb) h.ab.symm)
  rw [dist_comm a b] at ha ha'
  have h₂ := signed_trans h.rot.rot k.rot.rot (strict_along ((dist_comm _ _).trans_le ha) h.ac.symm)
    (by rw [along_last]; exact sq_pos_of_pos (dist_pos.mpr h.bc.symm))
    (strict_along ha' k.bc.symm)
  exact ⟨he,h₁.rot.rot,h₂.rot,h,hh⟩

lemma near_nonflat (ha : dist z a < dist a b) (hb : dist z b < dist a b)
    (h₁ : 0 < dist z a) (h₂ : 0 < dist z b) (hh : 0 ≤ along z a b) :
    turn z a b ≠ 0 := by
  intro he
  have hc := coords z a b
  rw [he,zero_pow (by decide : 2 ≠ 0),add_zero,← mul_pow] at hc
  have heq := (sq_eq_sq₀ hh (mul_pos h₁ h₂).le).mp hc
  have h : |dist z a - dist z b| < dist a b := abs_lt.mpr
    ⟨by linarith only [hb,h₁],by linarith only [ha,h₂]⟩
  have hk := (sq_lt_sq₀ (abs_nonneg _) dist_nonneg).mpr h
  rw [sq_abs] at hk
  linarith only [along_eq z a b,heq,hk]

lemma StrongField.near_support (G : StrongField X D s t l) (hj : 3 ≤ components X D)
    (hz : z ∈ unused X D s) (ha : a ∈ X) (hb : b ∈ X)
    (hza : s-l ≤ dist z a) (hzb : s-l ≤ dist z b) : dist a b ≤ t := by
  have ha' := G.unused_le hz ha
  have hb' := G.unused_le hz hb
  apply G.cap_t ha hb
  by_contra! hh
  have hi := G.length.1
  have hd := G.pos
  have hp : 0 < s-l := by linarith only [hi,hd]
  have hs : dist a b^2 ≤ 2*(s-l)^2 := by
    linarith only [sq_cap (G.bound _ ha _ hb),
      (sq_lt_sq₀ (by positivity) hp.le).mpr hi,sq_nonneg D]
  have h₁ := ray_acute hza hzb hs hp
  have h₂ := ha'.trans (G.lt.le.trans hh)
  have h₃ := hb'.trans (G.lt.le.trans hh)
  obtain ⟨e,he,h⟩ := dir_of_ne (near_nonflat
    (ha'.trans_lt (G.lt.trans_le hh)) (hb'.trans_lt (G.lt.trans_le hh))
    (hp.trans_le hza) (hp.trans_le hzb) h₁)
  have h : Spin e z a b := h
  obtain ⟨p,q,S,hn,hm⟩ := G.untouched hj a b he
  have hD := G.base_pin S.toBase
  obtain ⟨hap,haq⟩ := G.not_hit S ha hn
  obtain ⟨hbp,hbq⟩ := G.not_hit S hb hm
  by_cases k : e*turn a b p < 0
  · have hk : Spin e a p b := by rwa [Spin,turn_swap,mul_neg,neg_pos]
    exact G.hollow (near_middle he h hk h₂ h₃ (hap.trans hh) (hbp.trans hh) h₁)
      hza ha' hzb (G.unused_le hz (active_sub S.left)) (G.unused_le hz (active_sub S.right))
      ((dist_comm _ _).trans_le haq) ((dist_comm _ _).trans_le hbq) ((dist_comm _ _).trans hD)
  have hk : Spin e a q b := by
    rw [Spin,turn_swap,mul_neg,neg_pos]
    by_contra! k'
    rcases side_opposite he h.bc (hap.trans hh) (hbp.trans hh) (haq.trans hh) (hbq.trans hh)
      (le_of_not_gt k) k' ((G.bound _ ha _ hb).trans_eq hD.symm) with rfl|rfl|rfl|rfl
    · exact hn (.inl rfl)
    · exact hm (.inl rfl)
    · exact hn (.inr (.inl rfl))
    · exact hm (.inr (.inl rfl))
  exact G.hollow (near_middle he h hk h₂ h₃ (haq.trans hh) (hbq.trans hh) h₁)
    hza ha' hzb (G.unused_le hz (active_sub S.right)) (G.unused_le hz (active_sub S.left))
    ((dist_comm _ _).trans_le hap) ((dist_comm _ _).trans_le hbp) hD
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real

section
lemma BlueContact.inherit_t (F : BlueContact X D s t l x w p)
    (hj : 3 ≤ components X D) (hq : q ∈ X) (hxq : dist x q = t) : dist w q = s := by
  apply F.next F.wx hq (F.rest_limit (rim_sub F.hw) hq)
  by_contra! hwq
  have hp := F.near_support hj F.hx F.hp hq F.lower (F.lower.trans (F.upper.trans_eq hxq.symm))
  have ha := along_eq x w p
  have hb := along_eq x w q
  have hc := along_eq x p q
  have hd := coord_dot x w p q
  have he := coords x w p
  rw [F.xw,F.wp] at ha
  rw [F.xw,hxq] at hb
  rw [hxq] at hc
  rw [F.xw] at hd he
  have hl := F.M.pos
  have ht := F.tpos
  have h₁ : √3*t*l < -(2*along x w p) := by linarith only [F.margin,sq_cap F.upper,ha]
  have h₂ : l^2 ≤ 2*along x w q := by linarith only [hb,sq_cap hwq]
  have h₃ := (sq_lt_sq₀ (by positivity) ((by positivity : 0 ≤ √3*t*l).trans h₁.le)).mpr h₁
  rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),neg_sq] at h₃
  have h₄ : 2*|turn x w p| ≤ l*t := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,sq_abs,mul_pow]
    linarith only [h₃,he,mul_le_mul_of_nonneg_left (sq_cap F.upper) (sq_nonneg l)]
  have h₅ := mul_le_mul h₄ (turn_bound F.xw hxq) (abs_nonneg _) (mul_pos hl ht).le
  rw [mul_assoc,← abs_mul,← sq] at h₅
  have h₆ : 1 < √3 := by nlinarith only [sqrt_nonneg 3,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have h₇ : t*l < -(2*along x w p) := by
    linarith only [h₁,mul_lt_mul_of_pos_right h₆ (mul_pos ht hl)]
  have hh : dist x p^2 < t^2-0.5*t*l := by
    apply lt_of_mul_lt_mul_left _ (sq_nonneg l)
    linarith only [hd,h₅,le_abs_self (turn x w p*turn x w q),
      mul_le_mul_of_nonneg_left (show dist x p^2 ≤ 2*along x p q by
        linarith only [hc,sq_cap hp]) (sq_nonneg l),
      mul_lt_mul_of_pos_right h₇ (sq_pos_of_pos hl),
      mul_le_mul_of_nonneg_left h₂ (le_trans (mul_pos ht hl).le h₇.le)]
  have h₈ : t-0.134*l ≤ dist x p := by linarith only [F.lower,F.separation]
  have h₉ : 0 ≤ t-0.134*l := by linarith only [F.lengths,ht]
  linarith only [hh,(sq_le_sq₀ h₉ dist_nonneg).mpr h₈,sq_nonneg l,mul_pos ht hl]

lemma StrongField.red_single (G : StrongField X D s t l) (hj : 3 ≤ components X D)
    (hx : x ∈ unused X D s) (he : x ∈ active X t) : (shell (rim X D s) x l).card ≤ 1 := by
  obtain ⟨_,q,hq,hxq⟩ := mem_active.mp he
  apply card_le_one.mpr
  intro y hy z hz
  obtain ⟨_,F⟩ := G.blue hx hy
  obtain ⟨_,K⟩ := G.blue hx hz
  exact G.distinct hx F.wx K.wx hq F.xw K.xw (F.inherit_t hj hq hxq) (K.inherit_t hj hq hxq)
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}

section
def nearCorners (X : Finset Pt) (D s l : ℝ) :=
  (rim X D s).filter fun z => ∃ a b c, FixedCorner X D s a b c z ∧ dist a z = l

lemma FixedCorner.support_size (F : FixedCorner X D s a b c z) :
    (shell X z s).card = 2 := by
  have hs : shell X z s ⊆ shell (active X D) z s := by
    intro p hp
    obtain ⟨hp,hzp⟩ := mem_shell.mp hp
    exact mem_shell.mpr ⟨last_pin (single_last F.yz) hp hzp,hzp⟩
  exact le_antisymm ((card_le_card hs).trans (F.rest_two F.hz))
    (one_lt_card.mpr ⟨b,mem_shell.mpr ⟨F.xb,F.zb⟩,c,mem_shell.mpr ⟨F.xc,F.zc⟩,F.ne⟩)

lemma FixedCorner.same_hub (F : FixedCorner X D s a b c z)
    (K : FixedCorner X D s u v w z) : a = u := by
  have hs : ({v,w} : Finset Pt) = shell X z s := by
    apply eq_of_subset_of_card_le (insert_subset (mem_shell.mpr ⟨K.xb,K.zb⟩)
      (singleton_subset_iff.mpr (mem_shell.mpr ⟨K.xc,K.zc⟩)))
    simp [F.support_size,K.ne]
  have he (p : Pt) (hp : p ∈ X) (hzp : dist z p = s) : dist u p = D := by
    have h : p ∈ ({v,w} : Finset Pt) := hs.symm ▸ mem_shell.mpr ⟨hp,hzp⟩
    simp only [mem_insert,mem_singleton] at h
    exact h.elim (fun h => h.symm ▸ K.ab) (fun h => h.symm ▸ K.ac)
  exact Classical.byContradiction fun hn => F.no_four F.xa K.xa F.xb F.xc hn F.ne F.ab F.ac
    (he b F.xb F.zb) (he c F.xc F.zc)

lemma near_multi : nearCorners X D s l ⊆ rim X D s \ simpleRim X D s := by
  intro z hz
  obtain ⟨hz,_,_,_,F,_⟩ := mem_filter.mp hz
  refine mem_sdiff.mpr ⟨hz,fun he => ?_⟩
  have := (mem_filter.mp he).2
  have := F.support_size
  omega

lemma HighSmall.near_marks (G : HighSmall X D s t l) :
    (nearHubs X D l).card ≤ (nearCorners X D s l).card := by
  apply relation_bound fun a z => ∃ b c, FixedCorner X D s a b c z
  · intro a ha
    obtain ⟨ha,z,hz,haz⟩ := mem_linked.mp ha
    obtain ⟨b,c,_,_,L⟩ := G.fan_ends ha (show (1:ℝ)^2=1 by norm_num)
    have F := G.shortest_corner L hz haz
    exact ⟨z,mem_filter.mpr ⟨F.wz,a,b,c,F,haz⟩,b,c,F⟩
  rintro _ _ _ _ _ _ ⟨_,_,F⟩ ⟨_,_,K⟩
  exact F.same_hub K

lemma FixedCorner.no_twin (F : FixedCorner X D s a b c z)
    (haz : dist a z = l) (G : StrongField X D s t l) (hj : 3 ≤ components X D)
    (hxz : dist x z = l) (hxb : dist x b = t) (hxc : dist x c = t) : False := by
  have h₁ := corner_sq F.ne F.az F.ab F.ac F.zb F.zc
  have hzx := (dist_comm _ _).trans hxz
  have h₂ := corner_sq F.ne (ne_of_length hzx G.M.pos) F.zb F.zc hxb hxc
  rw [haz] at h₁
  rw [hzx] at h₂
  have hp : 0 < s^2-t^2+l^2 := by
    linarith only [(sq_lt_sq₀ G.tpos.le G.positive.le).mpr G.lt,sq_nonneg l]
  have hh : s^2-t^2+l^2 < D^2-s^2-l^2 := by linarith only [G.leg_gap hj]
  linarith only [h₁,h₂,(sq_lt_sq₀ hp.le (hp.trans hh).le).mpr hh]

lemma StrongField.rich_link (G : StrongField X D s t l) (hj : 3 ≤ components X D)
    (hx : x ∈ unused X D s) (hh : 2 ≤ (shell X x t).card) (hz : z ∈ shell (rim X D s) x l) :
    z ∈ (rim X D s \ simpleRim X D s) \ nearCorners X D s l := by
  obtain ⟨p,H⟩ := G.blue hx hz
  have h : shell X x t ⊆ shell X z s := by
    intro q hq
    obtain ⟨hq,hxq⟩ := mem_shell.mp hq
    exact mem_shell.mpr ⟨hq,H.inherit_t hj hq hxq⟩
  refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨H.hw,fun he => ?_⟩,fun he => ?_⟩
  · have := (hh.trans (card_le_card h)).trans (mem_filter.mp he).2
    omega
  obtain ⟨_,a,b,c,F,haz⟩ := mem_filter.mp he
  have eq := eq_of_subset_of_card_le h (F.support_size.le.trans hh)
  have aux (q : Pt) (hq : q ∈ X) (hzq : dist z q = s) : dist x q = t :=
    (mem_shell.mp (show q ∈ shell X x t from eq.symm ▸ mem_shell.mpr ⟨hq,hzq⟩)).2
  exact F.no_twin haz G hj H.xw (aux b F.xb F.zb) (aux c F.xc F.zc)
end

section
lemma StrongField.count_rich (G : StrongField X D s t l) (hj : 3 ≤ components X D) (hs : A ⊆ unused X D s)
    (h : ∀ x ∈ A, 2 ≤ (shell X x t).card) :
    betweenCount A (rim X D s) l + (nearHubs X D l).card + (simpleRim X D s).card ≤
      (rim X D s).card := by
  let E := (rim X D s \ simpleRim X D s) \ nearCorners X D s l
  have he : E ⊆ rim X D s := sdiff_subset.trans sdiff_subset
  have hk : betweenCount A (rim X D s) l ≤ betweenCount A E l := by
    apply sum_le_sum
    intro x hx
    apply card_le_card
    exact fun _ hz => mem_shell.mpr ⟨G.rich_link hj (hs hx) (h x hx) hz,(mem_shell.mp hz).2⟩
  rw [between_comm A E] at hk
  have hh : betweenCount E A l ≤ E.card * 1 :=
    bound_between fun _ hz => (card_le_card (shell_mono hs)).trans (G.rimGap.rim_one (he hz))
  have hi : E.card + (nearCorners X D s l).card = (rim X D s \ simpleRim X D s).card :=
    card_sdiff_add_card_eq_card near_multi
  have := card_sdiff_add_card_eq_card (simple_sub (X:=X) (D:=D) (s:=s))
  have := G.near_marks
  omega

lemma StrongField.end_case (G : StrongField X D s t l) (hj : 3 ≤ components X D) : False := by
  let U := unused X D s
  let W := rim X D s
  let Z := zeroT X X D s t
  let P := oneT X X D s t
  let A := (U \ Z) \ P
  have hz : Z ⊆ U := filter_subset _ _
  have hp : P ⊆ U \ Z := by
    intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    exact mem_sdiff.mpr ⟨hx,fun h => Nat.one_ne_zero (he.symm.trans (mem_filter.mp h).2)⟩
  have h₀ : ∀ x ∈ U \ Z, 1 ≤ (shell X x t).card := by
    intro x hx
    obtain ⟨hx,hz⟩ := mem_sdiff.mp hx
    exact Nat.pos_of_ne_zero (fun he => hz (mem_filter.mpr ⟨hx,he⟩))
  have h₁ : betweenCount P W l ≤ P.card * 1 := by
    apply bound_between
    intro x hx
    obtain ⟨hx,hz⟩ := mem_sdiff.mp (hp hx)
    exact G.red_single hj hx (Classical.byContradiction fun h => hz ((zero_iff hx).mpr h))
  have h₂ : ∀ x ∈ A, 2 ≤ (shell X x t).card := by
    intro x hx
    obtain ⟨hx,hp⟩ := mem_sdiff.mp hx
    have hn : (shell X x t).card ≠ 1 := fun he =>
      hp (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,he⟩)
    have := h₀ x hx
    omega
  have he := G.count_rich hj (sdiff_subset.trans sdiff_subset) h₂
  have hh := G.rest_need hj
  rw [split_rest X D s G.M.pos,between_sum _ _ _ _ hz,between_sum _ _ _ _ hp] at hh
  have hi : U.card + W.card = (rest X D).card := card_sdiff_add_card_eq_card rim_sub
  have := G.red_unused hj
  have := G.simple_bound hj
  unfold A P U Z W at *
  omega

theorem HighSmall.no_strong (G : HighSmall X D s t l) (hj : 3 ≤ components X D) :
    s^2-t^2 ≤ Real.sqrt 3*t*l+l^2 := by
  by_contra! h
  exact StrongField.end_case ⟨G,h⟩ hj
end

section
lemma held_sides (hs : 0 < s) (hpq : s < dist p q)
    (hpx : dist p x ≤ s) (hqx : dist q x ≤ s) (hpy : dist p y ≤ s) (hqy : dist q y ≤ s)
    (hxu : dist x u = s) (hpu : dist p u ≤ s) (hqu : dist q u ≤ s) (hyu : dist y u ≤ s)
    (hyv : dist y v = s) (hpv : dist p v ≤ s) (hqv : dist q v ≤ s) (hxv : dist x v ≤ s) :
    Held {p,q,x,y} := by
  have hh := hs.trans hpq
  intro a ha
  simp only [mem_insert,mem_singleton] at ha
  rcases ha with h|h|h|h <;> subst a
  · use q
    simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
    exact ⟨le_rfl,by rw [dist_self];exact hh.le,
      (dist_comm _ _).trans_le (hqx.trans hpq.le),(dist_comm _ _).trans_le (hqy.trans hpq.le)⟩
  · use p
    rw [dist_comm q p]
    simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
    exact ⟨by rw [dist_self];exact hh.le,(dist_comm _ _).le,
      (dist_comm _ _).trans_le (hpx.trans hpq.le),(dist_comm _ _).trans_le (hpy.trans hpq.le)⟩
  · use u
    simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq,hxu]
    exact ⟨hpu,hqu,le_rfl,hyu⟩
  use v
  simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq,hyv]
  exact ⟨hpv,hqv,hxv,le_rfl⟩

lemma pin_sides (hs : 0 < s) (hpq : s < dist p q)
    (hpx : dist p x ≤ s) (hqx : dist q x ≤ s) (hpy : dist p y ≤ s) (hqy : dist q y ≤ s)
    (hxy : dist x y = s) : Held {p,q,x,y} :=
  held_sides hs hpq hpx hqx hpy hqy hxy hpy hqy (by rw [dist_self];exact hs.le)
    ((dist_comm _ _).trans hxy) hpx hqx (by rw [dist_self];exact hs.le)

lemma pin_opposes (hs : 0 < s) (hpq : s < dist p q)
    (hpx : dist p x ≤ s) (hqx : dist q x ≤ s) (hpy : dist p y ≤ s) (hqy : dist q y ≤ s)
    (hxy : dist x y = s) (he : e^2=1) (h : Spin e p q x) : Spin (-e) p q y := by
  have H := pin_sides hs hpq hpx hqx hpy hqy hxy
  have hp : p ≠ y := by rintro rfl;rw [dist_comm] at hqy;exact hpq.not_ge hqy
  have hq : q ≠ y := by rintro rfl;exact hpq.not_ge hpy
  rw [spin_neg]
  apply (H.spin_or he (by simp : p ∈ _) (by simp : q ∈ _) (by simp : y ∈ _) h.ab hp hq).resolve_left
  intro hh
  linarith only [H.same_side (by simp : p ∈ _) (by simp : q ∈ _) (by simp : x ∈ _)
    (by simp : y ∈ _) he h hh (ne_of_length hxy hs) hpx hpy hqx hqy,hxy,hpq]

lemma three_disks (hs : 0 < s) (hpq : s < dist p q) (hax : dist a x = s) (hay : dist a y = s)
    (hpa : dist p a ≤ s) (hqa : dist q a ≤ s)
    (hpx : dist p x ≤ s) (hqx : dist q x ≤ s) (hpy : dist p y ≤ s) (hqy : dist q y ≤ s)
    (hn : x ≠ y) : dist p q + dist x y < 2*s := by
  have H := pin_sides hs hpq hpa hqa hpx hqx hax
  have hp : p ≠ a := by rintro rfl;rw [dist_comm] at hqa;exact hpq.not_ge hqa
  have hq : q ≠ a := by rintro rfl;exact hpq.not_ge hpa
  obtain ⟨e,he,h⟩ := dir_of_ne (H.general (by simp : p ∈ _) (by simp : q ∈ _) (by simp : a ∈ _)
    (dist_pos.mp (hs.trans hpq)) hp hq)
  have hx := pin_opposes hs hpq hpa hqa hpx hqx hax he h
  have hy := pin_opposes hs hpq hpa hqa hpy hqy hay he h
  have K := held_sides hs hpq hpx hqx hpy hqy ((dist_comm _ _).trans hax) hpa hqa
    ((dist_comm _ _).trans_le hay.le) ((dist_comm _ _).trans hay) hpa hqa ((dist_comm _ _).trans_le hax.le)
  exact K.same_side (by simp : p ∈ _) (by simp : q ∈ _) (by simp : x ∈ _) (by simp : y ∈ _)
    (sign_neg he) hx hy hn hpx hpy hqx hqy
end

section
lemma HighThird.cover (G : HighThird X D s t)
    (ha : a ∈ X) (hx : x ∈ X) (hy : y ∈ X) (hax : dist a x = s) (hay : dist a y = s)
    (hxy : t ≤ dist x y) (hp : p ∈ X) (hq : q ∈ X) (hpq : dist p q = D) :
    dist a p = D ∨ dist a q = D ∨ dist x p = D ∨ dist x q = D ∨ dist y p = D ∨ dist y q = D := by
  by_contra! h
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  have k := three_disks G.positive (G.gap.trans_eq hpq.symm) hax hay
    ((dist_comm p a).trans_le (G.cap _ ha _ hp h₁))
    ((dist_comm q a).trans_le (G.cap _ ha _ hq h₂))
    ((dist_comm p x).trans_le (G.cap _ hx _ hp h₃))
    ((dist_comm q x).trans_le (G.cap _ hx _ hq h₄))
    ((dist_comm p y).trans_le (G.cap _ hy _ hp h₅))
    ((dist_comm q y).trans_le (G.cap _ hy _ hq h₆)) (dist_pos.mp (G.tpos.trans_le hxy))
  linarith only [k,hpq,G.height,hxy]

def SparseSupport (X : Finset Pt) (D s t : ℝ) : Prop :=
  ∀ ⦃z p q⦄, z ∈ rest X D → p ∈ X → q ∈ X → dist z p = s → dist z q = s → dist p q < t

lemma HighThird.sparse (G : HighThird X D s t) (hj : 3 ≤ components X D) : SparseSupport X D s t := by
  intro z p q hz hp hq hzp hzq
  by_contra! h
  obtain ⟨a,b,S,ha,hb⟩ := G.untouched hj p q (show (1:ℝ)^2=1 by norm_num)
  have h₁ := active_sub S.left
  have h₂ := active_sub S.right
  obtain ⟨h₃,h₄⟩ := G.not_hit S hp ha
  obtain ⟨h₅,h₆⟩ := G.not_hit S hq hb
  have k := G.cover (rest_sub hz) hp hq hzp hzq h h₁ h₂ (G.base_pin S.toBase)
  rcases k with k|k|k|k|k|k <;> linarith only [k,G.rest_limit hz h₁,G.rest_limit hz h₂,h₃,h₄,h₅,h₆,G.gap]

structure WeakField (X : Finset Pt) (D s t l : ℝ) : Prop extends HighSmall X D s t l where
  weak : s^2-t^2 ≤ Real.sqrt 3*t*l+l^2
  sparse : SparseSupport X D s t

lemma HighSmall.weakField (G : HighSmall X D s t l) (hj : 3 ≤ components X D) :
    WeakField X D s t l := ⟨G,G.no_strong hj,G.sparse hj⟩

lemma weak_chord (ht : 0 < t) (hl : 0 < l) (hs : t < s) (htl : l < t)
    (h : s^2-t^2 ≤ Real.sqrt 3*t*l+l^2) :
    (s^2-t^2+l^2)^2 ≤ (4*s^2-t^2)*l^2 := by
  have hu : |s^2-t^2-l^2| ≤ Real.sqrt 3*t*l := by
    rw [abs_le]
    refine ⟨?_,by linarith only [h]⟩
    have hk : 1 < Real.sqrt 3 := by
      nlinarith only [Real.sqrt_nonneg 3,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    linarith only [mul_lt_mul_of_pos_right hk (mul_pos ht hl),
      (sq_lt_sq₀ ht.le (ht.trans hs).le).mpr hs,mul_lt_mul_of_pos_right htl hl]
  have he := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hu
  rw [sq_abs,mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)] at he
  linarith only [he]

lemma WeakField.no_shared (G : WeakField X D s t l) (hx : x ∈ rest X D) (hy : y ∈ rest X D)
    (hp : p ∈ X) (hq : q ∈ X) (hn : p ≠ q) (hyp : dist y p = t) (hyq : dist y q = t)
    (hxp : dist x p = s) (hxq : dist x q = s) : False := by
  have he : x ≠ y := by rintro rfl;exact G.lt.ne (hyp.symm.trans hxp)
  have hd := G.sparse hx hp hq hxp hxq
  have hm := G.M.le (rest_sub hx) (rest_sub hy) he
  have hw := G.rest_limit hx (rest_sub hy)
  have h := corner_sq hn he hxp hxq hyp hyq
  have h₀ := G.M.pos
  have h₁ := G.positive
  have h₂ := G.tpos
  have hr : 0 ≤ 4*s^2-t^2 := by linarith only [(sq_lt_sq₀ h₂.le h₁.le).mpr G.lt,sq_nonneg s]
  have hs : 1.5*s ≤ Real.sqrt (4*s^2-t^2) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [Real.sq_sqrt hr]
    linarith only [(sq_lt_sq₀ h₂.le h₁.le).mpr G.lt,sq_nonneg s]
  have hu : s^2-t^2+l^2 ≤ Real.sqrt (4*s^2-t^2)*l := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hr]
    exact weak_chord h₂ h₀ G.lt G.lengths G.weak
  have hk : s^2-t^2+dist x y^2 ≤ Real.sqrt (4*s^2-t^2)*dist x y := by
    linarith only [hu,mul_nonneg (sub_nonneg.mpr hm)
      (show 0 ≤ Real.sqrt (4*s^2-t^2)-(dist x y+l) by linarith only [hs,hw,G.short])]
  have hp' : 0 ≤ s^2-t^2+dist x y^2 := by
    linarith only [(sq_lt_sq₀ h₂.le h₁.le).mpr G.lt,sq_nonneg (dist x y)]
  have hh := (sq_le_sq₀ hp' (by positivity)).mpr hk
  rw [mul_pow,Real.sq_sqrt hr] at hh
  linarith only [h,hh,mul_lt_mul_of_pos_right ((sq_lt_sq₀ dist_nonneg h₂.le).mpr hd)
    (sq_pos_of_pos (dist_pos.mpr he))]
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real

section
namespace Jump
variable (J : Jump C 1 a p b q)
include J

lemma gap_floor (_hr : 0 ≤ r) (hr' : r ≤ π) (hs : 0 < D) (hh : s < D*cos r) (hab : dist a b = D) (hpq : dist p q = D)
    (haq : dist a q ≤ s) (hpb : dist p b ≤ s) :
    2*r ≤ separationAngle C a := by
  have h₁ := along_eq a b q
  have h₂ := along_eq a p b
  rw [hab] at h₁ h₂
  have h := four_le a b p q
  rw [hab,hpq,dist_comm b p] at h
  have h₅ : (cos (separationAngle C a)+1)*D^2 ≤ 2*s^2 := by
    linarith only [J.gap_cos hab hpq,h₁,h₂,sq_cap haq,sq_cap hpb,h]
  by_contra! k
  have h₆ := cos_le_cos_of_nonneg_of_le_pi (by linarith only [J.gap_positive] :
    0 ≤ separationAngle C a/2) hr' (by linarith only [k])
  have h₇ := hh.trans_le (mul_le_mul_of_nonneg_left h₆ hs.le)
  have h₈ := (sq_lt_sq₀ (dist_nonneg.trans haq) ((dist_nonneg.trans haq).trans h₇.le)).mpr h₇
  have h₉ := cos_two_mul (separationAngle C a/2)
  rw [show 2*(separationAngle C a/2) = separationAngle C a by ring] at h₉
  linarith only [h₅,h₈,congrArg (fun u => D^2*u) h₉]

end Jump

namespace Top
variable (T : Top X D s)
include T

lemma seam_floor (hr : 0 ≤ r) (hr' : r ≤ π) (hh : s < D*cos r) (S : Seam (active X D) 1 a b) :
    2*r*D ≤ D * separationAngle (active X D) a := by
  obtain ⟨p,L⟩ := T.pins_paired.advance S.sign S.left
  obtain ⟨q,J⟩ := S.next_jump T.pins_paired L
  rw [mul_comm (2*r)]
  refine mul_le_mul_of_nonneg_left (J.gap_floor hr hr' T.pos hh (T.base_pin S.toBase) (T.base_pin J.finish.toBase) ?_ ?_) T.pos.le
  · exact T.cap _ (active_sub S.left) _ (active_sub J.finish.right)
      (fun h => J.swap.not_bp (T.pin_base (active_sub S.left) (active_sub J.finish.right) h))
  exact T.cap _ (active_sub J.finish.left) _ (active_sub S.right)
      (fun h => J.not_bp (T.pin_base (active_sub J.finish.left) (active_sub S.right) h).flip)

lemma span_floor (hr : 0 ≤ r) (hr' : r ≤ π) (hh : s < D*cos r) :
    (∑ a ∈ hubs X D, widthD X D a) + 2*components X D * (r*D) ≤ π*D := by
  have h := sum_le_sum (s:=seams (active X D) 1) (fun _ ho => T.seam_floor hr hr' hh (mem_seams.mp ho))
  rw [sum_const,nsmul_eq_mul,T.component_count (by norm_num : (1:ℝ)^2=1),← mul_sum] at h
  push_cast at h
  have k := sum_le_sum_of_subset_of_nonneg (show hubs X D ⊆ active X D from hubs_pin)
    (f:=widthD X D) (fun a _ _ => widthD_nonneg a T.pos)
  unfold widthD at *
  rw [← mul_sum,← mul_sum] at k
  rw [← mul_sum]
  linarith only [h,k,congrArg (fun r => D*r) T.pins_paired.full_turn]

end Top

lemma HighSmall.min_angle (G : HighSmall X D s t l) :
    l ≤ ∑ a ∈ hubs X D, widthD X D a := by
  obtain ⟨a,ha⟩ := G.not_matching
  obtain ⟨b,c,_,_,L⟩ := G.fan_ends ha (show (1:ℝ)^2=1 by norm_num)
  exact ((G.M.le L.xa L.xc L.ne).trans L.chord).trans
    (single_le_sum (f:=widthD X D) (fun x _ => widthD_nonneg x G.pos) ha)

lemma WeakField.wide_t (G : WeakField X D s t l) (hj : 3 ≤ components X D) :
    0.75*D < t := by
  by_contra! ht
  have hd := G.pos
  have hs : s < D*cos 0.504 := by
    have hc : 0.875 < cos 0.504 := by
      linarith only [cos_lower (by norm_num : (0:ℝ) ≤ 0.504) le_rfl (by norm_num)]
    linarith only [mul_lt_mul_of_pos_left hc hd,G.height,ht]
  have h := G.span_floor (by norm_num : (0:ℝ) ≤ 0.504) (by linarith only [pi_gt_three]) hs
  have hj' : (3:ℝ) ≤ components X D := by exact_mod_cast hj
  have hl : l ≤ 0.119*D := by
    linarith only [h,hd,G.min_angle,mul_le_mul_of_nonneg_right hj' hd.le,mul_lt_mul_of_pos_right
      pi_lt_d20 hd]
  have hp : √3 < 1.733 := by nlinarith only [sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  linarith only [G.major,G.weak,(sq_le_sq₀ G.tpos.le (by positivity)).mpr ht,
    (sq_le_sq₀ G.M.pos.le (by positivity)).mpr hl,
    mul_le_mul_of_nonneg_right hp.le (mul_pos G.tpos G.M.pos).le,
    mul_le_mul ht hl G.M.pos.le (by positivity),sq_pos_of_pos hd]

lemma HighSmall.scale_above (G : HighSmall X D s t l) (ht : 0.75*D < t) :
    D^2 < 2*t^2-t*l := by
  have hd := G.pos
  linarith only [mul_lt_mul_of_pos_left G.width G.tpos,
    mul_pos (sub_pos.mpr ht) (show 0 < 2*(t+0.75*D)-0.157*D by linarith only [ht,hd]),sq_pos_of_pos hd]
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}

section
structure WeakWide (X : Finset Pt) (D s t l : ℝ) : Prop extends WeakField X D s t l where
  wide_t : 0.75*D < t

lemma HighSmall.weakWide (G : HighSmall X D s t l) (hj : 3 ≤ components X D) :
    WeakWide X D s t l := ⟨G.weakField hj,(G.weakField hj).wide_t hj⟩

namespace WeakWide
variable (L : WeakWide X D s t l)
include L

lemma scale : D^2 < 2*t^2-t*l := L.scale_above L.wide_t

lemma scale_at {w : ℝ} (hr : t ≤ r) (hw : t ≤ w) : D^2 < r^2+w^2-r*l := by
  have h₁ := (sq_le_sq₀ L.tpos.le (L.tpos.le.trans hw)).mpr hw
  linarith only [L.scale,h₁,mul_nonneg (sub_nonneg.mpr hr)
    (show 0 ≤ r+t-l by linarith only [L.lengths,L.tpos,hr])]

lemma dot {w : ℝ} (hr : t ≤ r) (hw : t ≤ w)
    (hp : p ∈ X) (ha : a ∈ X) (hxy : dist x y = l) (hxp : dist x p = r)
    (hyp : dist y p ≤ r) (hxa : dist x a ≤ w) (hya : dist y a = w) :
    0 < turn x y p * turn x y a :=
  contact_dot L.M.pos (L.lengths.trans_le hr) (L.lengths.le.trans hw)
    (L.scale_at hr hw) (by linarith only [L.scale_at hw hr]) hxy hxp hyp hxa hya
    (L.bound _ hp _ ha)

lemma available (hx : x ∈ rest X D) (hy : y ∈ rest X D) (ha : a ∈ X) (hb : b ∈ X)
    (hn : a ≠ b) (hya : dist y a = t) (hyb : dist y b = t) :
    dist x a ≤ t ∨ dist x b ≤ t := by
  by_contra! hh
  exact L.no_shared hx hy ha hb hn hya hyb
    (L.next (rest_sub hx) ha (L.rest_limit hx ha) hh.1)
    (L.next (rest_sub hx) hb (L.rest_limit hx hb) hh.2)

lemma dot_both (hx : x ∈ rest X D) (hy : y ∈ rest X D) (hp : p ∈ X)
    (ha : a ∈ X) (hb : b ∈ X) (hn : a ≠ b)
    (hxp : t ≤ dist x p) (_hx' : InDisks X (dist x p) x)
    (hyp : dist y p ≤ dist x p) (hya : dist y a = t) (hyb : dist y b = t)
    (hxy : dist x y = l) :
    0 < turn x y p * turn x y a := by
  by_cases h : dist x a ≤ t
  · exact L.dot hxp le_rfl hp ha hxy rfl hyp h hya
  have hxa := L.next (rest_sub hx) ha (L.rest_limit hx ha) (lt_of_not_ge h)
  have hxb := (L.available hx hy ha hb hn hya hyb).resolve_left h
  have hyx := (dist_comm _ _).trans hxy
  have h₁ := L.dot le_rfl hxp hb hp hyx hyb hxb hyp rfl
  have h₂ := L.dot le_rfl L.lt.le hb ha hyx hyb hxb (hya.trans_le L.lt.le) hxa
  rw [turn_rev y x b,turn_rev y x p,neg_mul_neg] at h₁
  rw [turn_rev y x b,turn_rev y x a,neg_mul_neg] at h₂
  obtain ⟨e,he,hb'⟩ := dir_of_ne (left_ne_zero_of_mul h₁.ne')
  exact signed_product he (transfer_sign he hb' h₁) (transfer_sign he hb' h₂)

omit L in
lemma point_contact (hy : y ∈ boundaryPts X X D s t) :
    (∃ a ∈ X, dist y a = s) ∨
    ∃ a ∈ X, ∃ b ∈ X, a ≠ b ∧ dist y a = t ∧ dist y b = t := by
  rcases mem_union.mp hy with h|h
  · exact Or.inl (mem_active.mp (mem_rim.mp h).2).2
  obtain ⟨a,ha,b,hb,hne⟩ := one_lt_card.mp (mem_heavy.mp h).2
  exact Or.inr ⟨a,shell_sub ha,b,shell_sub hb,hne,(mem_shell.mp ha).2,(mem_shell.mp hb).2⟩

lemma support_side (hx : x ∈ rest X D) (hy : y ∈ boundaryPts X X D s t) (hp : p ∈ X)
    (hxp : t ≤ dist x p) (hx' : InDisks X (dist x p) x)
    (hyp : dist y p ≤ dist x p) (hxy : dist x y = l) : turn x y p ≠ 0 := by
  rcases point_contact hy with ⟨a,ha,e⟩|⟨a,ha,b,hb,hn,hya,hyb⟩
  · exact left_ne_zero_of_mul
      (L.dot hxp L.lt.le hp ha hxy rfl hyp (L.rest_limit hx ha) e).ne'
  exact left_ne_zero_of_mul
    (L.dot_both hx (boundary_sub hy) hp ha hb hn hxp hx' hyp hya hyb hxy).ne'

lemma far_contact {w : ℝ} (he : e^2 = 1) (hp : p ∈ X) (ha : a ∈ X)
    (hr : t ≤ dist x p) (hw : t ≤ w) (hya : dist y a = w)
    (hxy : dist x y = l) (hxz : dist x z = l)
    (hyp : dist y p ≤ dist x p) (hzp : dist z p ≤ dist x p)
    (h : 0 < turn x y p*turn x y a) (h₁ : 0 < e*turn x y p)
    (h₂ : 0 < e*turn x z y) : w < dist z a := by
  have hh := ray_weight_pos L.M.pos (L.lengths.trans_le hw) rfl (L.bound _ hp _ ha)
    (show w-l ≤ dist x a by linarith only [hya,dist_triangle y x a,hxy,dist_comm y x])
    (by linarith only [L.scale_at hw hr])
  exact hya.symm.trans_lt (ray_farther L.M.pos he hxy hxz hyp hzp hh h₂ (transfer_sign he h₁ h))

lemma extreme (he : e^2 = 1) (hx : x ∈ rest X D) (hy : y ∈ boundaryPts X X D s t)
    (hz : z ∈ rest X D) (hp : p ∈ X)
    (hxp : t ≤ dist x p) (hx' : InDisks X (dist x p) x)
    (hxy : dist x y = l) (hxz : dist x z = l)
    (hyp : dist y p ≤ dist x p) (hzp : dist z p ≤ dist x p)
    (h₁ : 0 < e*turn x y p) (h₂ : 0 < e*turn x z y) : False := by
  rcases point_contact hy with ⟨a,ha,e⟩|⟨a,ha,b,hb,hn,hya,hyb⟩
  · exact (L.rest_limit hz ha).not_gt
      (L.far_contact he hp ha hxp L.lt.le e hxy hxz hyp hzp
        (L.dot hxp L.lt.le hp ha hxy rfl hyp (L.rest_limit hx ha) e) h₁ h₂)
  have hu := boundary_sub hy
  have h₃ := L.far_contact he hp ha hxp le_rfl hya hxy hxz hyp hzp
    (L.dot_both hx hu hp ha hb hn hxp hx' hyp hya hyb hxy) h₁ h₂
  have h₄ := L.far_contact he hp hb hxp le_rfl hyb hxy hxz hyp hzp
    (L.dot_both hx hu hp hb ha hn.symm hxp hx' hyp hyb hya hxy) h₁ h₂
  exact (L.available hz hu ha hb hn hya hyb).elim h₃.not_ge h₄.not_ge

lemma single_side (he : e^2 = 1) (hx : x ∈ rest X D) (hp : p ∈ X)
    (hxp : t ≤ dist x p) (hx' : InDisks X (dist x p) x)
    (hy : y ∈ shell (boundaryPts X X D s t) x l)
    (hz : z ∈ shell (boundaryPts X X D s t) x l)
    (hyp : dist y p ≤ dist x p) (hzp : dist z p ≤ dist x p)
    (h : 0 < e*turn x y p) (k : 0 < e*turn x z p) : y = z := by
  by_contra hn
  obtain ⟨hy,hxy⟩ := mem_shell.mp hy
  obtain ⟨hz,hxz⟩ := mem_shell.mp hz
  have hh := same_side_ne L.M.pos hxy hxz (signed_product he h k) hn
  rcases (mul_ne_zero (show e ≠ 0 by rintro rfl;norm_num at he) hh).lt_or_gt with hu|hu
  · exact L.extreme he hx hy (boundary_sub hz) hp hxp hx' hxy hxz hyp hzp h
      (by rwa [turn_swap,mul_neg,neg_pos])
  exact L.extreme he hx hz (boundary_sub hy) hp hxp hx' hxz hxy hzp hyp k hu

lemma first_two {W : Finset Pt} (hx : x ∈ rest X D) (hp : p ∈ X)
    (hxp : t ≤ dist x p) (hx' : InDisks X (dist x p) x)
    (hs : W ⊆ shell (boundaryPts X X D s t) x l)
    (hd : ∀ y ∈ W, dist y p ≤ dist x p) : W.card ≤ 2 := by
  apply two_signed (fun y e => 0 < e*turn x y p)
  · intro y hy
    obtain ⟨hy',hxy⟩ := mem_shell.mp (hs hy)
    exact dir_of_ne (L.support_side hx hy' hp hxp hx' (hd _ hy) hxy)
  intro y hy z hz e he h k
  exact L.single_side he hx hp hxp hx' (hs hy) (hs hz) (hd _ hy) (hd _ hz) h k

lemma rim_two (hx : x ∈ rim X D s) :
    (shell (boundaryPts X X D s t) x l).card ≤ 2 := by
  obtain ⟨p,hp,hxp⟩ := (mem_active.mp (mem_rim.mp hx).2).2
  exact L.first_two (rim_sub hx) hp (L.lt.le.trans_eq hxp.symm)
    (by rw [hxp];exact fun _ ha => L.rest_limit (rim_sub hx) ha) (Subset.refl _)
    (fun _ hy => (L.rest_limit (boundary_sub (shell_sub hy))
      hp).trans_eq hxp.symm)

lemma side_contacts (hx : x ∈ unused X D s) (hy : y ∈ boundaryPts X X D s t)
    (hp : p ∈ X) (hq : q ∈ X) (hxp : dist x p = t) (hxq : dist x q = t)
    (hyp : dist y p ≤ t) (hxy : dist x y = l) : 0 < turn x y p * turn x y q := by
  have hq' := L.unused_le hx hq
  by_cases h : dist y q ≤ t
  · obtain ⟨a,ha,hya⟩ : ∃ a ∈ X, t ≤ dist y a := by
      rcases point_contact hy with ⟨a,ha,e⟩|⟨a,ha,b,_,_,e,_⟩
      · exact ⟨a,ha,L.lt.le.trans_eq e.symm⟩
      exact ⟨a,ha,e.ge⟩
    have hh := (L.unused_le hx ha).trans hya
    have h₁ := L.dot le_rfl hya hp ha hxy hxp hyp hh rfl
    have h₂ := L.dot le_rfl hya hq ha hxy hxq h hh rfl
    obtain ⟨e,he,h'⟩ := dir_of_ne (left_ne_zero_of_mul h₁.ne')
    exact signed_product he h' (transfer_sign he (transfer_sign he h' h₁) (by rw [mul_comm]; exact h₂))
  have he := L.next (rest_sub (boundary_sub hy)) hq
    (L.rest_limit (boundary_sub hy) hq) (lt_of_not_ge h)
  exact L.dot le_rfl L.lt.le hp hq hxy hxp hyp (hq'.trans L.lt.le) he

lemma nearest_one (hx : x ∈ unused X D s) (hp : p ∈ X) (hq : q ∈ X)
    (hn : p ≠ q) (hxp : dist x p = t) (hxq : dist x q = t) :
    ((shell (boundaryPts X X D s t) x l).filter (fun y => dist y p ≤ dist y q)).card ≤ 1 := by
  have ht : turn x p q ≠ 0 := by
    intro h
    have hh := coords x p q
    have he := along_eq x p q
    rw [hxp,hxq,h] at hh
    rw [hxp,hxq] at he
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show along x p q^2 = (t^2)^2 by
      linarith only [hh]) with h|h
    · linarith only [he,h,sq_pos_of_pos (dist_pos.mpr hn)]
    linarith only [he,h,L.scale,sq_cap (L.bound _ hp _ hq),
      mul_pos L.tpos L.M.pos,sq_nonneg t]
  obtain ⟨e,he,ht⟩ := dir_of_ne ht
  have get {y : Pt} (hy : y ∈ shell (boundaryPts X X D s t) x l) (h : dist y p ≤ dist y q) :
      dist y p ≤ dist x p ∧ 0 < e*turn x y p := by
    obtain ⟨hy,hxy⟩ := mem_shell.mp hy
    have hh := L.available (boundary_sub hy) (unused_sub hx) hp hq hn hxp hxq
    have h' : dist y p ≤ t := hh.elim id (fun h' => h.trans h')
    exact ⟨h'.trans_eq hxp.symm,closer_signed L.tpos hxp hxq hn he ht
      (L.side_contacts hx hy hp hq hxp hxq h' hxy) h⟩
  apply card_le_one.mpr
  intro y hy z hz
  obtain ⟨hy,hy'⟩ := mem_filter.mp hy
  obtain ⟨hz,hz'⟩ := mem_filter.mp hz
  exact L.single_side he (unused_sub hx) hp hxp.ge (by rw [hxp];exact fun _ ha => L.unused_le hx ha)
    hy hz (get hy hy').1 (get hz hz').1 (get hy hy').2 (get hz hz').2

lemma boundary_two (hx : x ∈ boundaryPts X X D s t) :
    (shell (boundaryPts X X D s t) x l).card ≤ 2 := by
  rcases mem_union.mp hx with hx|hx
  · exact L.rim_two hx
  obtain ⟨hu,h⟩ := mem_heavy.mp hx
  obtain ⟨p,hp,q,hq,hn⟩ := one_lt_card.mp h
  obtain ⟨hp,hxp⟩ := mem_shell.mp hp
  obtain ⟨hq,hxq⟩ := mem_shell.mp hq
  let W := shell (boundaryPts X X D s t) x l
  have hh : W ⊆ (W.filter fun y => dist y p ≤ dist y q) ∪ (W.filter fun y => dist y q ≤ dist y p) :=
    fun y hy => mem_union.mpr ((le_total (dist y p) (dist y q)).imp
      (fun h => mem_filter.mpr ⟨hy,h⟩) (fun h => mem_filter.mpr ⟨hy,h⟩))
  exact (card_le_card hh).trans ((card_union_le _ _).trans (Nat.add_le_add
    (L.nearest_one hu hp hq hn hxp hxq) (L.nearest_one hu hq hp hn.symm hxq hxp)))

lemma boundary_edges : distMult (boundaryPts X X D s t) l ≤ (boundaryPts X X D s t).card := by
  have := cap_mult L.M.pos (fun _ hx => L.boundary_two hx)
  omega

lemma single_four (hx : x ∈ oneT X X D s t) : (shell (boundaryPts X X D s t) x l).card ≤ 4 := by
  obtain ⟨hx,he⟩ := mem_filter.mp hx
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (shell X x t).card by omega)
  obtain ⟨hp,hxp⟩ := mem_shell.mp hp
  let W := shell (boundaryPts X X D s t) x l
  have h₁ : (W.filter (fun y => dist y p ≤ t)).card ≤ 2 :=
    L.first_two (unused_sub hx) hp hxp.ge (by rw [hxp];exact fun _ ha => L.unused_le hx ha)
      (filter_subset _ _) (fun _ hy => (mem_filter.mp hy).2.trans_eq hxp.symm)
  have h₂ : (W.filter (fun y => ¬ dist y p ≤ t)).card ≤ 2 := by
    apply circles_bound (ne_of_length hxp L.tpos) (r:=l) (s:=s)
    · exact fun _ hy => (mem_shell.mp (mem_filter.mp hy).1).2
    intro y hy
    obtain ⟨hy,hh⟩ := mem_filter.mp hy
    have hr := boundary_sub (shell_sub hy)
    exact (dist_comm _ _).trans (L.next (rest_sub hr) hp
      (L.rest_limit hr hp) (lt_of_not_ge hh))
  have := card_filter_add_card_filter_not (s:=W) (fun y => dist y p ≤ t)
  change W.card ≤ 4
  omega

lemma short_with_loss :
    distMult (rest X D) l + (boundaryPts X X D s t).card ≤ distMult (boundaryPts X X D s t) l +
      (rest X D).card + 3*(oneT X X D s t).card +
      (oneT X X D s t).card.choose 2 + 5*(zeroT X X D s t).card := by
  have h := erase_short L.M
    (zero_sub.trans unused_sub : zeroT X X D s t ⊆ rest X D) rest_sub
  have hh := split_mult (first_sub (X:=X) (C:=X) (D:=D) (s:=s) (t:=t)) L.M.pos
  rw [remainder_eq] at hh
  have := bound_between (fun _ hx => L.single_four hx)
  have := mult_all (W:=oneT X X D s t) l
  have := boundary_size (X:=X) (C:=X) (D:=D) (s:=s) (t:=t)
  omega

end WeakWide
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real

section
lemma way_roof {p Z u v : ℝ} (hD : 0 < D) (hs : 0 < s) (hg : s < D)
    (hp : D*(D-s) < p) (hp' : p < D^2) (hu : 0 < u) (huv : u^2+v^2 = D^2*s^2)
    (h₁ : p*(D^2-u)-Z*v ≥ D^2*(D-s)^2)
    (h₂ : p*(Z*v) ≤ Z^2*u) (h₃ : Z^2 = (p-D*(D-s))*(2*D^2-p-D*(D-s))) :
    (D^2-p)*(Z*v) < Z^2*(D^2-u) := by
  have hx : u ≤ D*s := (sq_le_sq₀ hu.le (mul_pos hD hs).le).mp
    (by linarith only [huv,sq_nonneg v])
  have hl : D*(D-s) ≤ D^2-u := by linarith only [hx]
  have hm := mul_pos hD (sub_pos.mpr hg)
  have h₅ : Z*v ≤ 2*D*(D-s)*(p-D*(D-s)) := by
    by_cases h : 0 < Z*v
    · have h₆ : p*v^2 ≤ Z*v*u := by
        apply le_of_mul_le_mul_left _ (sq_pos_of_ne_zero (left_ne_zero_of_mul h.ne'))
        linarith only [mul_le_mul_of_nonneg_right h₂ h.le]
      have h₇ : 2*p*(D*s-u) ≤ Z*v := by
        apply le_of_mul_le_mul_right _ (show 0 < D*s+u by positivity)
        linarith only [h₆,mul_le_mul_of_nonneg_left hx h.le,congrArg (fun r => p*r) huv]
      linarith only [h₁,h₇]
    exact (le_of_not_gt h).trans (mul_nonneg (by linarith only [hm]) (sub_nonneg.mpr hp.le))
  linarith only [mul_le_mul_of_nonneg_left h₅ (sub_nonneg.mpr hp'.le),
    mul_le_mul_of_nonneg_left hl (sq_nonneg Z),congrArg (fun w => D*(D-s)*w) h₃,
    mul_pos hm (sq_pos_of_pos (sub_pos.mpr hp))]

namespace Way
variable (F : Way X D s t a b c z y)
include F

lemma across (G : HighRay X D s t) : 0 < turn b z a * turn b z y := by
  have hy := along_eq a b y
  have hu₂ := coords a b y
  have hz := coords a b z
  rw [F.ab,F.ay] at hy hu₂
  rw [F.ab] at hz
  have hu : 0 < along a b y := by
    linarith only [hy,sq_cap ((G.mixed F.xa F.xb F.hy F.ab F.ay).trans G.lt.le),
      sq_pos_of_pos F.pos]
  have hp : D*(D-s) < along a b z := by
    linarith only [F.proj_b,(sq_lt_sq₀ (sub_pos.mpr F.gap).le dist_nonneg).mpr F.radial]
  have hp' : along a b z < D^2 := by
    linarith only [F.proj_b,F.gap_sq,sq_pos_of_pos F.positive]
  have hh := along_eq a z y
  have hd := coord_dot a b z y
  rw [F.ay,F.zy] at hh
  rw [F.ab] at hd
  have hj : 0 < 2*s-D := by linarith only [F.high,F.pos]
  have hl : (D-s)^2 ≤ along a b z-along a z y := by
    linarith only [F.proj_b,hh,(sq_le_sq₀ hj.le G.tpos.le).mpr G.height]
  have h₁ : along a b z*(D^2-along a b y)-turn a b z*turn a b y ≥ D^2*(D-s)^2 := by
    linarith only [hd,mul_le_mul_of_nonneg_left hl (sq_nonneg D)]
  have h₃ : turn a b z^2 = (along a b z-D*(D-s))*(2*D^2-along a b z-D*(D-s)) := by
    linarith only [hz,congrArg (fun w => D^2*w) F.proj_b]
  have k := way_roof F.pos F.positive F.gap hp hp' hu hu₂ h₁ (F.corner_near_side F.ay F.near) h₃
  have hc := coord_cross b a z y
  rw [turn_rev b a z,turn_rev b a y,dist_comm b a,F.ab] at hc
  have h₄ := backward_coords a b z
  have h₅ := backward_coords a b y
  rw [F.ab] at h₄ h₅
  rw [← turn_cycle a b z]
  apply pos_of_mul_pos_right _ (sq_nonneg D)
  linarith only [k,congrArg (fun w => turn a b z*w) hc,
    congrArg (fun w => turn a b z*turn a b y*w) h₄,congrArg (fun w => turn a b z^2*w) h₅]

lemma opposite (G : HighRay X D s t) (W : FanSeat X D s t a b w) :
    turn b z w * turn b z y < 0 := by
  have M := F.contact F.hub F.ends.U F.hz F.zb
  have h₀ := (W.other F.xc F.ac F.ne).trans_lt G.lt
  have h : bend b a z < bend b a w :=
    lt_of_le_of_ne (M.closer W.toFanContact F.xc F.ac F.ne (h₀.le.trans_eq F.zc.symm))
      (fun e => h₀.ne (by rw [← M.same W.toFanContact e,F.zc]))
  obtain ⟨e,he,ht⟩ := dir_of_ne (right_ne_zero_of_mul (W.linked_turn F.xc F.ac F.ne).ne')
  have ht' : Spin e b a c := ht
  have hz := Spin.transport ht' he (M.linked_turn F.xc F.ac F.ne)
  have hw := Spin.transport ht' he (W.linked_turn F.xc F.ac F.ne)
  have hu := cos_lt_cos_of_nonneg_of_le_pi (bend_pos0 _ _ _) (bend_pi _ _ _) h
  have h₁ := bend_cos b a z
  have h₂ := bend_cos b a w
  have h₃ := along_eq b a w
  rw [M.au,M.az] at h₁
  rw [W.au,W.az] at h₂ h₃
  have hj : 0 ≤ along b a w := by
    linarith only [h₃,sq_cap ((dist_comm _ _).trans_le W.zu),sq_nonneg D]
  have hh : along b a w < along b a z :=
    by linarith only [h₁,h₂,mul_lt_mul_of_pos_right hu (mul_pos F.pos F.positive)]
  have hk := spin_closer hz hw hj (by rw [M.az,W.az];exact mul_lt_mul_of_pos_left hh F.positive)
  have hx : Spin e b y z := spin_neg.mp (Spin.transport hz.rev (sign_neg he) (by rw [mul_comm];exact F.across G))
  have hneg := signed_product he hk hx
  rwa [turn_swap b y z,mul_neg,neg_pos] at hneg

lemma apart (G : HighRay X D s t) (W : FanSeat X D s t a b w) : t < dist w y := by
  have h₁ := along_eq b z y
  have h₂ := along_eq b w y
  have h₃ := (dist_comm _ _).trans F.zb
  rw [h₃,F.zy] at h₁
  rw [W.az] at h₂
  have hp : 0 < along b z y :=
    by linarith only [h₁,(sq_lt_sq₀ G.tpos.le F.positive.le).mpr G.lt,sq_nonneg (dist b y)]
  have h₄ := along_upper b z w
  rw [h₃,W.az] at h₄
  have hh := coord_dot b z w y
  rw [h₃] at hh
  have hl : along b w y < along b z y := by
    apply lt_of_mul_lt_mul_left _ (sq_nonneg s)
    linarith only [hh,F.opposite G W,mul_le_mul_of_nonneg_right h₄ hp.le]
  exact (sq_lt_sq₀ G.tpos.le dist_nonneg).mp (by linarith only [h₁,h₂,hl])

end Way
end
end

end
end Erdos132.First
