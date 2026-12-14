import Conjectures.Goldbach.BwSphereMeanSquare.Coeff

namespace Sphere
open Finset Real MeasureTheory
noncomputable section

def pts (a b : ℝ) := Icc ⌈a⌉₊ ⌊b⌋₊
lemma mem_pts {p : ℕ} {a b : ℝ} (hb : 0 ≤ b) :
    p ∈ pts a b ↔ a ≤ p ∧ (p:ℝ) ≤ b := by
  rw [pts,mem_Icc,Nat.ceil_le,Nat.le_floor_iff hb]
lemma pts_lo {a b : ℝ} (ha : 0 ≤ a) : b-a-1 ≤ ((pts a b).card:ℝ) := by
  rw [pts,Nat.card_Icc]
  have h : (⌊b⌋₊:ℝ)+1 ≤ ((⌊b⌋₊+1-⌈a⌉₊:ℕ):ℝ) + ⌈a⌉₊ := by
    exact_mod_cast (show ⌊b⌋₊+1 ≤ ⌊b⌋₊+1-⌈a⌉₊+⌈a⌉₊ by omega)
  linarith [Nat.ceil_lt_add_one ha,Nat.lt_floor_add_one b]
lemma pts_hi {a b : ℝ} (hab : a ≤ b) (hb : 0 ≤ b) :
    ((pts a b).card:ℝ) ≤ b-a+1 := by
  rw [pts,Nat.card_Icc]
  by_cases he : ⌈a⌉₊ ≤ ⌊b⌋₊+1
  · rw [Nat.cast_sub he,Nat.cast_add,Nat.cast_one]
    linarith [Nat.le_ceil a,Nat.floor_le hb]
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge he),Nat.cast_zero]; linarith

def left (m : ℕ) (H : ℝ) := max 2 (((m:ℝ)-H)/2)
def right (m : ℕ) (H : ℝ) := min ((m:ℝ)-2) (((m:ℝ)+H)/2)
def domain (m : ℕ) (H : ℝ) := Set.Icc (left m H) (right m H)
lemma mem_domain {m : ℕ} {H t : ℝ} :
    t ∈ domain m H ↔ 2 ≤ t ∧ t ≤ (m:ℝ)-2 ∧ |2*t-(m:ℝ)| ≤ H := by
  simp only [domain,left,right,Set.mem_Icc,max_le_iff,le_min_iff,abs_le]
  constructor
  · rintro ⟨⟨h1,h2⟩,h3,h4⟩; exact ⟨h1,h3,by linarith,by linarith⟩
  · rintro ⟨h1,h2,h3,h4⟩; exact ⟨⟨h1,by linarith⟩,h2,by linarith⟩
lemma mem_reflect {m : ℕ} {H t : ℝ} (h : t ∈ domain m H) : (m:ℝ)-t ∈ domain m H := by
  rw [mem_domain] at *
  obtain ⟨h1,h2,h3⟩ := h
  rw [show 2*((m:ℝ)-t)-m = -(2*t-m) by ring,abs_neg]
  exact ⟨by linarith,by linarith,h3⟩
lemma left2 (m : ℕ) (H : ℝ) : 2 ≤ left m H := le_max_left ..
lemma width_le (m : ℕ) (H : ℝ) : right m H - left m H ≤ H := by
  unfold left right
  linarith [min_le_right ((m:ℝ)-2) ((m+H)/2),le_max_right (2:ℝ) (((m:ℝ)-H)/2)]

variable {b m : ℕ} {C X H : ℝ}
structure Good (C X : ℝ) (m : ℕ) : Prop where
  lo : X ≤ (m:ℝ)
  hi : (m:ℝ) ≤ C*X
  ev : Even m
lemma Valid.good {z : ℤ} (hz : Valid C X z) (hx : 0 < X) : Good C X z.natAbs :=
  ⟨(hz.nat hx).1,(hz.nat hx).2.1,(hz.nat hx).2.2⟩
lemma width_ge (v : Scale b C X H) (g : Good C X m) :
    H/(2*C) ≤ right m H - left m H := by
  have h1 : H/(2*C) ≤ X/2 := (div_le_iff₀ (by linarith [v.cp])).mpr (by linarith [v.hHX])
  have h2 : H/(2*C) ≤ H := (div_le_iff₀ (by linarith [v.cp])).mpr (by nlinarith [v.c4,v.hp])
  unfold left right
  rcases min_choice ((m:ℝ)-2) ((m+H)/2) with h|h <;> rw [h] <;>
    rcases max_choice (2:ℝ) (((m:ℝ)-H)/2) with j|j <;> rw [j] <;> linarith [v.hx,g.lo,v.h16]
lemma ordered (v : Scale b C X H) (g : Good C X m) : left m H ≤ right m H :=
  sub_nonneg.mp ((div_nonneg v.hp.le (by linarith [v.cp])).trans (width_ge v g))
lemma right0 (v : Scale b C X H) (g : Good C X m) : 0 ≤ right m H :=
  le_trans (by norm_num) ((left2 ..).trans (ordered v g))

def window (m : ℕ) (H : ℝ) := pts (left m H) (right m H)
def primePts (m : ℕ) (T : F) := T.filter fun p => p.Prime ∧ (m-p).Prime
def count (m : ℕ) (H : ℝ) := ((primePts m (window m H)).card:ℝ)
def density (m : ℕ) (t : ℝ) := 1 / (log t * log ((m:ℝ)-t))
def J (m : ℕ) (H : ℝ) := ∫ t in domain m H, density m t
def G (m : ℕ) (H : ℝ) := count m H / J m H
def loss (H : ℝ) (z : ℤ) := ((G z.natAbs H - S z.natAbs) / D z.natAbs)^2

lemma mem_win (v : Scale b C X H) (g : Good C X m) (p : ℕ) :
    p ∈ window m H ↔ (p:ℝ) ∈ domain m H := mem_pts (right0 v g)

theorem count_eq (v : Scale b C X H) (g : Good C X m) :
    (((Icc 2 m ×ˢ Icc 2 m).filter
      (fun pq => Nat.Prime pq.1 ∧ Nat.Prime pq.2 ∧ pq.1 + pq.2 = m ∧
        |(pq.1 : ℝ) - (pq.2 : ℝ)| ≤ H)).card:ℝ) = count m H := by
  unfold count
  congr 1
  refine card_bij' (fun x _ => x.1) (fun p _ => (p,m-p)) ?_ ?_ ?_ ?_
  · rintro ⟨p,q⟩ h
    simp only [mem_filter,mem_product,mem_Icc] at h
    obtain ⟨⟨⟨hp,_⟩,hq,_⟩,hp',hq',he,hd⟩ := h
    have he' : (p:ℝ)+q = m := by exact_mod_cast he
    rw [primePts,mem_filter,mem_win v g,mem_domain,show m-p=q by omega,
      show 2*(p:ℝ)-m=p-q by linarith]
    exact ⟨⟨by exact_mod_cast hp,by linarith [show (2:ℝ) ≤ q by exact_mod_cast hq],hd⟩,hp',hq'⟩
  · intro p h
    rw [primePts,mem_filter,mem_win v g,mem_domain] at h
    obtain ⟨⟨hp,hq,hd⟩,hp',hq'⟩ := h
    have hpm : p ≤ m := by exact_mod_cast (show (p:ℝ) ≤ m by linarith)
    have hq2 := hq'.two_le
    have hp2 := hp'.two_le
    simp only [mem_filter,mem_product,mem_Icc]
    refine ⟨⟨⟨hp2,hpm⟩,hq2,by omega⟩,hp',hq',by omega,?_⟩
    rw [Nat.cast_sub hpm,show (p:ℝ)-(m-p)=2*p-m by ring]
    exact hd
  · rintro ⟨p,q⟩ h
    simp only [mem_filter] at h
    exact Prod.ext rfl (show m-p = q by omega)
  · exact fun _ _ => rfl

def clip (C X a d : ℝ) := pts (max 2 a) (min (C*X) d)
lemma mem_clip {p : ℕ} {a d : ℝ} :
    p ∈ clip C X a d ↔ 2 ≤ (p:ℝ) ∧ (p:ℝ) ≤ C*X ∧ a ≤ p ∧ (p:ℝ) ≤ d := by
  rw [clip,pts,mem_Icc,Nat.ceil_le,max_le_iff]
  by_cases hp : p = 0
  · simp [hp]
  rw [Nat.le_floor_iff' hp,le_min_iff]
  tauto
lemma clip_sub {a d : ℝ} (hd : 0 ≤ d) : clip C X a d ⊆ pts a d :=
  fun p hp => (mem_pts hd).mpr (mem_clip.mp hp).2.2
lemma clip_size {a d W : ℝ} (hw : 0 ≤ W) (ha : d-a+1 ≤ W) :
    ((clip C X a d).card:ℝ) ≤ W := by
  rcases (clip C X a d).eq_empty_or_nonempty with h|⟨p,h⟩
  · simpa [h]
  have hh := (mem_clip.mp h).2.2
  have hd := (Nat.cast_nonneg p).trans hh.2
  exact (Nat.cast_le.mpr (card_le_card (clip_sub hd))).trans
    ((pts_hi (hh.1.trans hh.2) hd).trans ha)
end
end Sphere
