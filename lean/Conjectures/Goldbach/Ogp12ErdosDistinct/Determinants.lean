import Conjectures.Goldbach.Ogp12ErdosDistinct.Spacing
import Conjectures.Goldbach.Ogp12ErdosDistinct.Incidence

namespace Conjectures.Goldbach.Ogp12ErdosDistinct_fi

open Finset
noncomputable section

def wedge (x y : ℤ × ℤ) := x.1 * y.2 - x.2 * y.1

def coordinate (x y : ℤ × ℤ) := x.1.gcdA x.2 * y.1 + x.1.gcdB x.2 * y.2

def PrimitiveSet (S : Finset (ℤ × ℤ)) : Prop := ∀ z ∈ S, z.1.gcd z.2 = 1

lemma bezout_one {x : ℤ × ℤ} (hx : x.1.gcd x.2 = 1) : coordinate x x = 1 := by
  have h := Int.gcd_eq_gcd_ab x.1 x.2
  rw [hx, Nat.cast_one] at h; unfold coordinate; linarith

lemma coordinate_identity {x : ℤ × ℤ} (hx : x.1.gcd x.2 = 1) (y : ℤ × ℤ) :
    y.1 = coordinate x y * x.1 - wedge x y * x.1.gcdB x.2 ∧
    y.2 = coordinate x y * x.2 + wedge x y * x.1.gcdA x.2 := by
  have h := bezout_one hx
  unfold coordinate at *; unfold wedge
  constructor <;> nlinarith only [congrArg (fun t => t * y.1) h, congrArg (fun t => t * y.2) h]

lemma coordinate_inj {x : ℤ × ℤ} (hx : x.1.gcd x.2 = 1) {y z : ℤ × ℤ}
    (hc : coordinate x y = coordinate x z) (hd : wedge x y = wedge x z) : y = z := by
  have h := coordinate_identity hx y
  rw [hc, hd] at h
  have h' := coordinate_identity hx z
  exact Prod.ext (h.1.trans h'.1.symm) (h.2.trans h'.2.symm)

lemma wedge_reverse (y z : ℤ × ℤ) : wedge y z = -wedge z y := by unfold wedge; ring

lemma wedge_coordinates {x : ℤ × ℤ} (hx : x.1.gcd x.2 = 1) (y z : ℤ × ℤ) :
    wedge y z = coordinate x y * wedge x z - coordinate x z * wedge x y := by
  have h := congrArg (fun t => t * wedge y z) (bezout_one hx)
  unfold coordinate wedge at *; linarith only [h]

lemma parallel_sign {x y : ℤ × ℤ} (hx : x.1.gcd x.2 = 1) (hy : y.1.gcd y.2 = 1)
    (hp : wedge x y = 0) : y = x ∨ y = -x := by
  obtain ⟨h₁, h₂⟩ := coordinate_identity hx y
  rw [hp, zero_mul, sub_zero] at h₁
  rw [hp, zero_mul, add_zero] at h₂
  have hd : coordinate x y ∣ (1 : ℤ) := by
    rw [← bezout_one hy]
    unfold coordinate
    exact dvd_add (dvd_mul_of_dvd_right ⟨_, h₁⟩ _) (dvd_mul_of_dvd_right ⟨_, h₂⟩ _)
  have he : (coordinate x y).natAbs = 1 := Nat.eq_one_of_dvd_one (Int.natAbs_dvd_natAbs.mpr hd)
  rcases Int.natAbs_eq_iff.mp he with h | h
  · left; exact Prod.ext (by simpa [h] using h₁) (by simpa [h] using h₂)
  · right; exact Prod.ext (by simpa [h] using h₁) (by simpa [h] using h₂)

structure Frame (S : Finset (ℤ × ℤ)) (x y : ℤ × ℤ) : Prop where
  left : x ∈ S
  right : y ∈ S
  prim : x.1.gcd x.2 = 1
  pos : 0 < wedge x y
  top : ∀ v ∈ S, ∀ w ∈ S, |wedge v w| ≤ wedge x y

theorem frame_exists {S : Finset (ℤ × ℤ)} (hp : PrimitiveSet S) (hc : 2 < S.card) :
    ∃ x y : ℤ × ℤ, Frame S x y := by
  have hs := card_pos.mp (by omega : 0 < S.card)
  obtain ⟨⟨x, y⟩, hxy, hmax⟩ := exists_max_image (S ×ˢ S) (fun z => wedge z.1 z.2) (hs.product hs)
  obtain ⟨hx, hy⟩ := mem_product.mp hxy
  have htop (v : ℤ × ℤ) (hv : v ∈ S) (w : ℤ × ℤ) (hw : w ∈ S) : |wedge v w| ≤ wedge x y := by
    rw [abs_le]
    have h : wedge w v ≤ wedge x y := hmax (w,v) (mem_product.mpr ⟨hw, hv⟩)
    rw [wedge_reverse] at h
    exact ⟨by omega, hmax (v,w) (mem_product.mpr ⟨hv, hw⟩)⟩
  refine ⟨x, y, hx, hy, hp x hx, ?_, htop⟩
  by_contra! h
  have hsub : S ⊆ {x, -x} := by
    intro z hz
    have he := abs_nonpos_iff.mp ((htop x hx z hz).trans h)
    simpa using parallel_sign (hp x hx) (hp z hz) he
  exact hc.not_ge ((card_le_card hsub).trans ((card_insert_le _ _).trans (by simp)))

lemma card_mod_spacing {ι : Type*} (S : Finset ι) (x : ι → ℤ) {d : ℤ} {A : ℝ}
    (hd : 0 < d) (ha : 0 ≤ A) (hx : ∀ i ∈ S, |(x i : ℝ)| ≤ A)
    (he : ∀ i ∈ S, ∀ j ∈ S, Int.ModEq d (x i) (x j)) :
    ((S.image x).card : ℝ) * d ≤ 2 * A + d := by
  let T := S.image x
  let f (k : ℤ) := k / d
  have hmod (u : ℤ) (hu : u ∈ T) (v : ℤ) (hv : v ∈ T) :
      (u : ℝ) - v = ((f u : ℝ) - f v) * d ∧ |(u : ℝ) - v| ≤ 2 * A := by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hv
    refine ⟨?_, (abs_sub _ _).trans ((add_le_add (hx i hi) (hx j hj)).trans_eq (two_mul _).symm)⟩
    have h := Int.emod_add_ediv_mul (x i) d
    rw [show x i % d = x j % d from he i hi j hj] at h
    have h' := Int.emod_add_ediv_mul (x j) d
    have hh : x i - x j = (x i / d - x j / d) * d := by rw [sub_mul]; omega
    exact_mod_cast hh
  have hi : Set.InjOn f T := by
    intro u hu v hv h
    have hh := (hmod u hu v hv).1
    rw [h, sub_self, zero_mul] at hh; exact_mod_cast sub_eq_zero.mp hh
  rw [← card_image_of_injOn hi]
  apply scaled_count _ (by positivity) (by positivity)
  intro u hu v hv
  obtain ⟨a, ha', rfl⟩ := mem_image.mp hu
  obtain ⟨b, hb', rfl⟩ := mem_image.mp hv
  obtain ⟨h, h'⟩ := hmod a ha' b hb'
  rw [h, abs_mul, abs_of_pos (by positivity : 0 < (d : ℝ))] at h'; exact h'

lemma Frame.fiber {S : Finset (ℤ × ℤ)} {x y : ℤ × ℤ} (h : Frame S x y) (k : ℤ) :
    (S.filter fun z => wedge x z = k).card ≤ 3 := by
  let F := S.filter fun z => wedge x z = k
  have hh (z : ℤ × ℤ) (hz : z ∈ F) : wedge x z = k := (mem_filter.mp hz).2
  have hi : Set.InjOn (coordinate x) F := fun z hz u hu he =>
    coordinate_inj h.prim he ((hh z hz).trans (hh u hu).symm)
  have hd := h.pos
  have hb : ((F.image (coordinate x)).card : ℝ) * (wedge x y : ℝ) ≤ 2 * wedge x y + (wedge x y : ℝ) := by
    apply scaled_count _ (by positivity) (by positivity)
    intro a ha b hb
    obtain ⟨z, hz, rfl⟩ := mem_image.mp ha
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hb
    have he : (coordinate x z - coordinate x v) * wedge x y = wedge z y - wedge v y := by
      rw [wedge_coordinates h.prim z y, wedge_coordinates h.prim v y, hh z hz, hh v hv]; ring
    have hle := (abs_sub _ _).trans (add_le_add (h.top z (mem_filter.mp hz).1 y h.right)
      (h.top v (mem_filter.mp hv).1 y h.right))
    rw [← he, abs_mul, abs_of_pos hd, ← two_mul] at hle
    exact_mod_cast hle
  rw [card_image_of_injOn hi] at hb
  have h' := (mul_le_mul_iff_left₀ (by positivity : 0 < (wedge x y : ℝ))).mp
    (by linarith : (F.card : ℝ) * wedge x y ≤ 3 * (wedge x y : ℝ))
  exact_mod_cast h'

theorem Frame.divided {S : Finset (ℤ × ℤ)} {x y : ℤ × ℤ} (h : Frame S x y)
    {F : Finset (ℤ × ℤ)} (hf : F ⊆ S) {d : ℤ} (hd : 0 < d) (hd' : d ≤ wedge x y)
    (he : ∀ z ∈ F, ∀ v ∈ F, Int.ModEq d (wedge x z) (wedge x v)) :
    (F.card : ℝ) * d ≤ 9 * wedge x y := by
  have hp := h.pos
  have hcount := card_mod_spacing F (wedge x) hd (by positivity : 0 ≤ (wedge x y : ℝ))
    (fun z hz => by exact_mod_cast h.top x h.left z (hf hz)) he
  have hc := card_le_mul_card_image (f := wedge x) F 3 (fun k _ =>
    (card_le_card (filter_subset_filter _ hf)).trans (h.fiber k))
  have hc' : (F.card : ℝ) ≤ 3 * (F.image (wedge x)).card := by exact_mod_cast hc
  have hle : (d : ℝ) ≤ wedge x y := by exact_mod_cast hd'
  linarith only [mul_le_mul_of_nonneg_right hc' (by positivity : 0 ≤ (d : ℝ)), hle, hcount]

end
end Conjectures.Goldbach.Ogp12ErdosDistinct_fi
