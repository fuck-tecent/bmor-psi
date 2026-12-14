import Conjectures.Goldbach.Ogp12FactorWeighted.FwSBand
import Conjectures.Goldbach.Ogp12FactorWeighted.FwAFrozen
import Conjectures.Goldbach.Ogp12FiWeighted.Discard

/- Frozen Möbius bands and dropped pairs, adapting Transfer from
   Conjectures.Goldbach.Ogp12FiWeighted and the argument in
   OurGoldbachProofs/fouvry-iwaniec-bv-and-artin, Apache-2.0. -/
namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux

open Conjectures.Goldbach.Ogp12FiWeighted_aux
open Finset
open scoped Classical
noncomputable section

variable {X G A B α β : ℝ} {I Q : Finset ℕ} {W : Finset (ℤ × ℤ)}
  {c q t r : ℕ} {η : ℕ → ℂ} {d : ℕ → ℕ} {w z : ℤ × ℤ}

lemma fw_amp_mask_le (hw : 0 < rad w) (q c : ℕ) (z : ℤ × ℤ) :
    ‖mask q c w (fwAmplitude X α w) z‖ ≤ 1 := by
  have he : fwAmplitude X α w = mobiusBand true (fwLargeCut X α) (⌊X⌋₊ / rad w) := by
    funext x
    simp [fwAmplitude, mobiusBand, Nat.le_div_iff_mul_le hw, mul_comm (rad x)]
  rw [he]
  unfold mask
  split
  · exact band_bound _ _ _ _
  · simp

lemma fw_freeze_eq (hs : A^2*B^2=X) (hw : (rad w:ℝ) ≤ B^2) (hz : rad z ≤ ⌊A^2⌋₊) :
    fwAmplitude X α w z = fwBand X α A z := by
  have hn : rad w * rad z ≤ ⌊X⌋₊ := Nat.le_floor (by
    rw [Nat.cast_mul,mul_comm]
    exact (mul_le_mul ((Nat.cast_le.mpr hz).trans (Nat.floor_le (sq_nonneg A))) hw
      (by positivity) (sq_nonneg _)).trans_eq hs)
  simp [fwAmplitude,fwBand,mobiusBand,hz,hn]

def fwDelta (X α A : ℝ) (c : ℕ) (η : ℕ → ℂ) (w z : ℤ × ℤ) (q : ℕ) :=
  η q * (mask q c w (fwAmplitude X α w) z - mask q c w (fwBand X α A) z)

lemma fw_delta_ne (hs : A^2*B^2=X) (hw : (rad w:ℝ) ≤ B^2)
    (h : fwDelta X α A c η w z q ≠ 0) :
    ¬rad z ≤ ⌊A^2⌋₊ ∧ mask q c w (fwAmplitude X α w) z ≠ 0 := by
  have hz : ¬rad z ≤ ⌊A^2⌋₊ := by
    intro hz
    apply h
    simp only [fwDelta, mask, fw_freeze_eq hs hw hz, sub_self, mul_zero]
  exact ⟨hz,fun he => h (by simp [fwDelta,he,show mask q c w (fwBand X α A) z = 0 by
    simp [mask,fwBand,mobiusBand,hz]])⟩

lemma fw_delta_le (hw : 0 < rad w) (hs : A^2*B^2=X) (hu : (rad w:ℝ) ≤ B^2)
    (hη : ‖η q‖ ≤ 1) (c : ℕ) (z : ℤ × ℤ) : ‖fwDelta X α A c η w z q‖ ≤ 1 := by
  by_cases he : fwDelta X α A c η w z q = 0
  · simp [he]
  have hz := (fw_delta_ne hs hu he).1
  have hb : mask q c w (fwBand X α A) z = 0 := by simp [mask,fwBand,mobiusBand,hz]
  rw [fwDelta,hb,sub_zero,norm_mul]
  exact (mul_le_mul hη (fw_amp_mask_le hw q c z) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

lemma fw_delta_drop (hs : A^2*B^2=X) (hw : 0 < rad w) (hu : (rad w:ℝ) ≤ B^2)
    (hl : B^2-B^2/(G^24)^8 ≤ rad w)
    (hq : fwDelta X α A c η w z q ≠ 0) (ht : fwDelta X α A c η w z t ≠ 0) :
    z ∈ dropped X (G^24) (q.lcm t) c w := by
  obtain ⟨hz,hm⟩ := fw_delta_ne hs hu hq
  obtain ⟨he,ha⟩ := mask_ne hm
  have hf := (mask_ne (fw_delta_ne hs hu ht).2).1
  obtain ⟨_,hp,hu',_⟩ := fwAmplitude_bound ha
  refine mem_filter.mpr ⟨mem_window.mpr ⟨Nat.mul_pos hw ((Nat.zero_le _).trans_lt hp),hu',
    Nat.mod_lcm he hf⟩,Or.inr (Or.inr ?_)⟩
  have hlt := lt_of_not_ge (mt Nat.le_floor hz)
  rw [Nat.cast_mul,← hs]
  calc
    _ = (B^2-B^2/(G^24)^8)*A^2 := by ring
    _ ≤ rad w * A^2 := mul_le_mul_of_nonneg_right hl (sq_nonneg _)
    _ < _ := mul_lt_mul_of_pos_left hlt (by positivity)

lemma fw_delta_eq (X α A : ℝ) (Q : Finset ℕ) (c : ℕ) (η : ℕ → ℂ) (d : ℕ → ℕ)
    (r : ℕ) (w z : ℤ × ℤ) :
    (fwGrouped X α Q c η (fun _ => d) r w - fwFrozen Q c η d r w (fwBand X α A)) z =
      ∑ q ∈ Q with d q = r, fwDelta X α A c η w z q := by
  simp only [Pi.sub_apply,fwGrouped,fwFrozen,fwDelta,mul_sub,sum_sub_distrib]

lemma fw_delta_support (hs : A^2*B^2=X) (hw : 0 < rad w) (hu : (rad w:ℝ) ≤ B^2) :
    Function.support (fwGrouped X α Q c η (fun _ => d) r w -
      fwFrozen Q c η d r w (fwBand X α A)) ⊆ (disc X : Set (ℤ × ℤ)) := by
  intro z hz
  rw [Function.mem_support, fw_delta_eq] at hz
  obtain ⟨q,_,hq⟩ := exists_ne_zero_of_sum_ne_zero hz
  exact fwAmplitude_support hw (mask_ne (fw_delta_ne hs hu hq).2).2

/- Sum each fibre before squaring. Each q contributes to at most one r. -/
lemma fw_squares_group (I Q : Finset ℕ) (d : ℕ → ℕ) (v : ℕ → ℂ) :
    ∑ r ∈ I, ‖∑ q ∈ Q with d q = r, v q‖^2 ≤ ∑ q ∈ Q, ∑ t ∈ Q, ‖v q‖*‖v t‖ := by
  let S := fun r => Q.filter (fun q => d q = r)
  let P := fun q => ∑ t ∈ Q, ‖v q‖*‖v t‖
  have hp (q) : 0 ≤ P q := sum_nonneg fun _ _ => by positivity
  calc
    _ ≤ ∑ r ∈ I, ∑ q ∈ S r, P q := by
      refine sum_le_sum fun r _ => ?_
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
      rw [sq, sum_mul]
      refine sum_le_sum fun q _ => ?_
      rw [mul_sum]
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ = ∑ q ∈ Q, ∑ r ∈ I, if d q = r then P q else 0 := by
      simp only [S,sum_filter]
      rw [sum_comm]
    _ ≤ _ := by
      refine sum_le_sum fun q _ => ?_
      rw [sum_ite_eq]
      split
      · exact le_rfl
      · exact hp q

lemma fw_pairs_one (I Q : Finset ℕ) (d : ℕ → ℕ) (c : ℕ)
    (hs : A^2*B^2=X) (hw : 0 < rad w) (hu : (rad w:ℝ) ≤ B^2)
    (hl : B^2-B^2/(G^24)^8 ≤ rad w) (hη : ∀ q ∈ Q, ‖η q‖ ≤ 1) (z : ℤ × ℤ) :
    ∑ r ∈ I, ‖(fwGrouped X α Q c η (fun _ => d) r w -
      fwFrozen Q c η d r w (fwBand X α A)) z‖^2 ≤
    ∑ q ∈ Q, ∑ t ∈ Q, if z ∈ dropped X (G^24) (q.lcm t) c w then (1:ℝ) else 0 := by
  simp only [fw_delta_eq]
  refine (fw_squares_group I Q d _).trans (sum_le_sum fun q hq => sum_le_sum fun t ht => ?_)
  split
  · exact (mul_le_mul (fw_delta_le hw hs hu (hη q hq) c z)
      (fw_delta_le hw hs hu (hη t ht) c z) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  next hn =>
    by_cases h0 : fwDelta X α A c η w z q = 0
    · simp [h0]
    · have h1 : fwDelta X α A c η w z t = 0 := by
        by_contra ht'
        exact hn (fw_delta_drop hs hw hu hl h0 ht')
      simp [h1]

end
end Conjectures.Goldbach.Ogp12FactorWeighted_aux
