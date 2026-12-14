import Conjectures.Goldbach.Ogp12DiagonalWeighted.TypeIILongCover
import Conjectures.Goldbach.Ogp12DiagonalWeighted.TypeIIGrid

namespace Conjectures.Goldbach.Ogp12DiagonalWeighted_aux

open Finset
noncomputable section

-- Section 1: Determinants and Frames (ported from Ogp12FiWeighted/Determinants.lean)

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
    have h : wedge w v ≤ wedge x y := hmax (w, v) (mem_product.mpr ⟨hw, hv⟩)
    rw [wedge_reverse] at h
    exact ⟨by omega, hmax (v, w) (mem_product.mpr ⟨hv, hw⟩)⟩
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

-- Section 2: Rank-three / rank-two dichotomy (ported from Ogp12FiWeighted/RankThree.lean)

def residualHeight (x : ℤ × ℤ) (n : ℤ × ℤ → ℤ) (z : ℤ × ℤ) := n z - coordinate x z * n x

def volumeForm (x y : ℤ × ℤ) (n : ℤ × ℤ → ℤ) (z : ℤ × ℤ) :=
  wedge x y * residualHeight x n z - wedge x z * residualHeight x n y

def content (x y : ℤ × ℤ) (n : ℤ × ℤ → ℤ) : ℤ := (wedge x y).gcd (residualHeight x n y)

section RankThree

variable {S : Finset (ℤ × ℤ)} {x y : ℤ × ℤ} {t : ℝ × ℝ} {D : ℝ}

lemma Frame.content_pos (h : Frame S x y) (n : ℤ × ℤ → ℤ) : 0 < content x y n :=
  Int.natCast_pos.mpr (Int.gcd_pos_of_ne_zero_left _ h.pos.ne')

lemma content_left (x y : ℤ × ℤ) (n : ℤ × ℤ → ℤ) : content x y n ∣ wedge x y := Int.gcd_dvd_left _ _

lemma content_right (x y : ℤ × ℤ) (n : ℤ × ℤ → ℤ) : content x y n ∣ residualHeight x n y :=
  Int.gcd_dvd_right _ _

lemma volume_dvd (x y : ℤ × ℤ) (n : ℤ × ℤ → ℤ) (z : ℤ × ℤ) : content x y n ∣ volumeForm x y n z :=
  dvd_sub (dvd_mul_of_dvd_left (content_left x y n) _) (dvd_mul_of_dvd_right (content_right x y n) _)

lemma volume_expansion (h : Frame S x y) (n : ℤ × ℤ → ℤ) (z : ℤ × ℤ) :
    volumeForm x y n z = wedge x y * n z - wedge x z * n y + wedge y z * n x := by
  rw [wedge_coordinates h.prim y z]; unfold volumeForm residualHeight; ring

lemma volume_error (h : Frame S x y) (n : ℤ × ℤ → ℤ) (t : ℝ × ℝ) (z : ℤ × ℤ) :
    (volumeForm x y n z : ℝ) = wedge x y * ((n z : ℝ) - phaseDot z t) -
      wedge x z * ((n y : ℝ) - phaseDot y t) + wedge y z * ((n x : ℝ) - phaseDot x t) := by
  rw [volume_expansion h]; unfold phaseDot wedge; push_cast; ring

lemma volume_bound (h : Frame S x y) {n : ℤ × ℤ → ℤ}
    (he : ∀ z ∈ S, |phaseDot z t - n z| ≤ D) {z : ℤ × ℤ} (hz : z ∈ S) :
    |(volumeForm x y n z : ℝ)| ≤ 3 * wedge x y * D := by
  have hp : (0 : ℝ) < wedge x y := by exact_mod_cast h.pos
  have hterm (a : ℤ × ℤ) (ha : a ∈ S) (b : ℤ × ℤ) (hb : b ∈ S) (v : ℤ × ℤ) (hv : v ∈ S) :
      |wedge a b * ((n v : ℝ) - phaseDot v t)| ≤ wedge x y * D := by
    rw [abs_mul, abs_sub_comm]
    exact mul_le_mul (by exact_mod_cast h.top a ha b hb) (he v hv) (abs_nonneg _) hp.le
  rw [volume_error h n t]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_sub _ _).trans
    (add_le_add (hterm x h.left y h.right z hz) (hterm x h.left z hz y h.right)))
    (hterm y h.right z hz x h.left)).trans_eq (by ring))

lemma Frame.quotient (h : Frame S x y) (n : ℤ × ℤ → ℤ) :
    0 < wedge x y / content x y n ∧ wedge x y / content x y n ≤ wedge x y := by
  have hp := h.content_pos n
  have he := Int.ediv_mul_cancel (content_left x y n)
  have hd := h.pos
  have ht : 0 < wedge x y / content x y n := pos_of_mul_pos_left (he.symm ▸ hd) hp.le
  exact ⟨ht, by nlinarith⟩

lemma Frame.slice (h : Frame S x y) (n : ℤ × ℤ → ℤ) {F : Finset (ℤ × ℤ)} (hf : F ⊆ S)
    (he : ∀ z ∈ F, ∀ v ∈ F, volumeForm x y n z = volumeForm x y n v) :
    (F.card : ℝ) * (↑(wedge x y / content x y n) : ℝ) ≤ 9 * wedge x y := by
  obtain ⟨hd, hd'⟩ := h.quotient n
  apply h.divided hf hd hd'
  intro z hz v hv
  apply Int.ModEq.cancel_left_div_gcd (c := residualHeight x n y) h.pos
  rw [Int.modEq_iff_dvd]
  have heq := he z hz v hv
  unfold volumeForm at heq
  exact ⟨residualHeight x n v - residualHeight x n z, by linarith⟩

lemma Frame.slice_card (h : Frame S x y) (n : ℤ × ℤ → ℤ) (k : ℤ) :
    (S.filter fun z => volumeForm x y n z = k).card ≤ 9 * (content x y n).toNat := by
  have hc := h.slice n (filter_subset (fun z => volumeForm x y n z = k) S)
    (fun _ hz _ hv => (mem_filter.mp hz).2.trans (mem_filter.mp hv).2.symm)
  have hd := (h.quotient n).1
  have hg := h.content_pos n
  have he : (↑(wedge x y / content x y n) : ℝ) * (content x y n).toNat = wedge x y := by
    exact_mod_cast (show wedge x y / content x y n * ↑(content x y n).toNat = wedge x y by
      rw [Int.toNat_of_nonneg hg.le, Int.ediv_mul_cancel (content_left _ _ _)])
  rw [← he] at hc
  have hp : (0 : ℝ) < (↑(wedge x y / content x y n) : ℝ) := by positivity
  have h' := (mul_le_mul_iff_left₀ hp).mp (hc.trans_eq (mul_left_comm _ _ _ |>.trans (mul_comm _ _)))
  exact_mod_cast h'

theorem rank_three (h : Frame S x y) {n : ℤ × ℤ → ℤ} (he : ∀ z ∈ S, |phaseDot z t - n z| ≤ D)
    {z : ℤ × ℤ} (hz : z ∈ S) (hn : volumeForm x y n z ≠ 0) :
    (S.card : ℝ) ≤ 81 * wedge x y * D := by
  have hd := h.pos
  have hD := (abs_nonneg _).trans (he z hz)
  have hg := h.content_pos n
  have hg' : (0 : ℝ) < content x y n := by positivity
  have hsmall : (content x y n : ℝ) ≤ 3 * wedge x y * D := by
    refine le_trans ?_ (volume_bound h he hz)
    exact_mod_cast Int.le_of_dvd (abs_pos.mpr hn) ((dvd_abs _ _).mpr (volume_dvd x y n z))
  have hcount := card_mod_spacing S (volumeForm x y n) hg (by positivity : 0 ≤ 3 * (wedge x y : ℝ) * D)
    (fun _ hu => volume_bound h he hu) (fun a _ b _ => Int.modEq_iff_dvd.mpr
      (dvd_sub (volume_dvd x y n b) (volume_dvd x y n a)))
  have hcard := card_le_mul_card_image S _ (fun k _ => h.slice_card n k)
  have hcard' : (S.card : ℝ) ≤ 9 * (content x y n : ℝ) * (S.image (volumeForm x y n)).card := by
    have he' : (↑(content x y n).toNat : ℝ) = content x y n := by exact_mod_cast Int.toNat_of_nonneg hg.le
    rw [← he']; exact_mod_cast hcard
  linarith only [hcard', hcount, hsmall]

theorem rank_two (h : Frame S x y) {n : ℤ × ℤ → ℤ} (he : ∀ z ∈ S, |phaseDot z t - n z| ≤ D)
    (hbig : 81 * (wedge x y : ℝ) * D < S.card) :
    (∀ z ∈ S, volumeForm x y n z = 0) ∧
    (S.card : ℝ) * (↑(wedge x y / content x y n) : ℝ) ≤ 9 * wedge x y := by
  have hm (z : ℤ × ℤ) (hz : z ∈ S) : volumeForm x y n z = 0 :=
    not_ne_iff.mp fun hn => hbig.not_ge (rank_three h he hz hn)
  exact ⟨hm, h.slice n (Subset.refl _) (fun u hu v hv => (hm u hu).trans (hm v hv).symm)⟩

end RankThree

-- Section 3: Medium covering (ported from Ogp12FiWeighted/MediumCover.lean)

def Enclosed (S : Finset (ℤ × ℤ)) (B : ℝ) : Prop :=
  ∀ w ∈ S, |(w.1 : ℝ)| ≤ B ∧ |(w.2 : ℝ)| ≤ B

def RationalPoint (d : ℕ) (t : ℝ × ℝ) := whole (d * t.1) ∧ whole (d * t.2)

def displacement (t s : ℝ × ℝ) := max |t.1 - s.1| |t.2 - s.2|

def cramer (x y : ℤ × ℤ) (n : ℤ × ℤ → ℤ) : ℝ × ℝ :=
  (((n x : ℝ) * y.2 - n y * (x.2 : ℝ)) / wedge x y, ((x.1 : ℝ) * n y - y.1 * (n x : ℝ)) / wedge x y)

section MediumCover

variable {S : Finset (ℤ × ℤ)} {x y : ℤ × ℤ} {B D : ℝ} {t : ℝ × ℝ}

lemma wedge_upper (h : Frame S x y) (hb : Enclosed S B) : (wedge x y : ℝ) ≤ 2 * B ^ 2 := by
  have hx := hb x h.left
  have hy := hb y h.right
  have hB := (abs_nonneg _).trans hx.1
  unfold wedge; push_cast
  refine (le_abs_self _).trans ((abs_sub _ _).trans ?_)
  rw [abs_mul, abs_mul, two_mul, sq]
  exact add_le_add (mul_le_mul hx.1 hy.2 (abs_nonneg _) hB) (mul_le_mul hx.2 hy.1 (abs_nonneg _) hB)

lemma cramer_eq (h : Frame S x y) (n : ℤ × ℤ → ℤ) (z : ℤ × ℤ) :
    (wedge x y : ℝ) * ((n z : ℝ) - phaseDot z (cramer x y n)) = volumeForm x y n z := by
  have hp : (wedge x y : ℝ) ≠ 0 := Int.cast_ne_zero.mpr h.pos.ne'
  rw [volume_expansion h]; unfold phaseDot cramer; dsimp
  field_simp; unfold wedge; push_cast; ring

lemma cramer_whole (h : Frame S x y) (n : ℤ × ℤ → ℤ) (z : ℤ × ℤ) :
    whole ((↑(wedge x y / content x y n) : ℝ) * phaseDot z (cramer x y n)) := by
  obtain ⟨m, hm⟩ := volume_dvd x y n z
  let d := wedge x y / content x y n
  refine ⟨d * n z - m, ?_⟩
  have he : (d : ℝ) * content x y n = wedge x y := by exact_mod_cast Int.ediv_mul_cancel (content_left x y n)
  have hv := cramer_eq h n z
  rw [hm, Int.cast_mul, ← he] at hv
  have hpos : (content x y n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (h.content_pos n).ne'
  push_cast; apply mul_left_cancel₀ hpos
  change (content x y n : ℝ) * ((d : ℝ) * _) = _
  linarith only [hv]

lemma cramer_rational (h : Frame S x y) (n : ℤ × ℤ → ℤ) :
    RationalPoint (wedge x y / content x y n).toNat (cramer x y n) := by
  have hd := (h.quotient n).1
  have he : (↑(wedge x y / content x y n).toNat : ℝ) = (↑(wedge x y / content x y n) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hd.le
  unfold RationalPoint; rw [he]
  constructor
  · simpa [phaseDot] using cramer_whole h n (1, 0)
  · simpa [phaseDot] using cramer_whole h n (0, 1)

lemma Frame.invert (h : Frame S x y) (hb : Enclosed S B) {s : ℝ × ℝ}
    (hx : |phaseDot x t - phaseDot x s| ≤ D) (hy : |phaseDot y t - phaseDot y s| ≤ D) :
    displacement t s * wedge x y ≤ 2 * B * D := by
  let a := phaseDot x t - phaseDot x s
  let b := phaseDot y t - phaseDot y s
  have hB := (abs_nonneg _).trans (hb x h.left).1
  have hp : (0 : ℝ) < wedge x y := by exact_mod_cast h.pos
  have h₁ : (t.1 - s.1) * wedge x y = y.2 * a - x.2 * b := by
    unfold a b phaseDot wedge; push_cast; ring
  have h₂ : (t.2 - s.2) * wedge x y = x.1 * b - y.1 * a := by
    unfold a b phaseDot wedge; push_cast; ring
  have hterm {u v r l : ℝ} (hu : |u| ≤ B) (hv : |v| ≤ B) (hr : |r| ≤ D) (hl : |l| ≤ D) :
      |u * r - v * l| ≤ 2 * B * D := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, two_mul, add_mul]
    exact add_le_add (mul_le_mul hu hr (abs_nonneg _) hB) (mul_le_mul hv hl (abs_nonneg _) hB)
  rw [displacement, max_mul_of_nonneg _ _ hp.le, max_le_iff]
  constructor
  · rw [← abs_of_pos hp, ← abs_mul, h₁]; exact hterm (hb y h.right).2 (hb x h.left).2 hx hy
  · rw [← abs_of_pos hp, ← abs_mul, h₂]; exact hterm (hb x h.left).1 (hb y h.right).1 hy hx

theorem medium_covering (hp : PrimitiveSet S) (hb : Enclosed S B) (hc : 2 < S.card)
    (hbig : 162 * B ^ 2 * D < S.card) (he : ∀ w ∈ S, NearInteger D (phaseDot w t)) :
    ∃ d : ℕ, 1 ≤ d ∧ ∃ s : ℝ × ℝ, RationalPoint d s ∧
      (S.card : ℝ) * d ≤ 18 * B ^ 2 ∧ (S.card : ℝ) * d * displacement t s ≤ 18 * B * D ∧
      ∀ w ∈ S, whole (phaseDot w s) := by
  choose! n hn using he
  obtain ⟨x, y, h⟩ := frame_exists hp hc
  have hd := (abs_nonneg _).trans (hn x h.left)
  have hxy := wedge_upper h hb
  have hsmall : 81 * (wedge x y : ℝ) * D < S.card := by
    linarith only [hbig, mul_le_mul_of_nonneg_right hxy hd]
  obtain ⟨hvol, hcount⟩ := rank_two h hn hsmall
  have hdp := (h.quotient n).1
  have hcast : (↑(wedge x y / content x y n).toNat : ℝ) = (↑(wedge x y / content x y n) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hdp.le
  have ht (w : ℤ × ℤ) (hw : w ∈ S) : phaseDot w (cramer x y n) = n w := by
    have heq := cramer_eq h n w
    rw [hvol w hw, Int.cast_zero] at heq
    exact (sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left (Int.cast_ne_zero.mpr h.pos.ne'))).symm
  have hdiff (w : ℤ × ℤ) (hw : w ∈ S) : |phaseDot w t - phaseDot w (cramer x y n)| ≤ D := by
    rw [ht w hw]; exact hn w hw
  have hu := h.invert hb (hdiff x h.left) (hdiff y h.right)
  refine ⟨_, by omega, _, cramer_rational h n,
    ?_, ?_, fun w hw => ⟨n w, ht w hw⟩⟩
  · rw [hcast]; linarith only [hcount, hxy]
  · rw [hcast]
    have hpos : 0 ≤ displacement t (cramer x y n) := le_max_of_le_left (abs_nonneg _)
    linarith only [mul_le_mul_of_nonneg_right hcount hpos, hu]

end MediumCover

end
end Conjectures.Goldbach.Ogp12DiagonalWeighted_aux
