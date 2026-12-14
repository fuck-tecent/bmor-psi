import Conjectures.Goldbach.Ogp12ErdosDistinct.Determinants
import Conjectures.Goldbach.Ogp12ErdosDistinct.GridParseval

namespace Conjectures.Goldbach.Ogp12ErdosDistinct_fi

open Finset
noncomputable section

def residualHeight (x : ℤ × ℤ) (n : ℤ × ℤ → ℤ) (z : ℤ × ℤ) := n z - coordinate x z * n x

def volumeForm (x y : ℤ × ℤ) (n : ℤ × ℤ → ℤ) (z : ℤ × ℤ) :=
  wedge x y * residualHeight x n z - wedge x z * residualHeight x n y

def content (x y : ℤ × ℤ) (n : ℤ × ℤ → ℤ) : ℤ := (wedge x y).gcd (residualHeight x n y)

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

end
end Conjectures.Goldbach.Ogp12ErdosDistinct_fi
