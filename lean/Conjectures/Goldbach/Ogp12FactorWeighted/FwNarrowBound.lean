import Conjectures.Goldbach.Ogp12FactorWeighted.FwChoice
import Conjectures.Goldbach.Ogp12FactorWeighted.FwFrozen
import Conjectures.Goldbach.Ogp12FactorWeighted.FwABin
import Conjectures.Goldbach.Ogp12FactorWeighted.FwSTransfer

namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux

open Conjectures.Goldbach.Ogp12FiWeighted_aux
open Finset Filter
noncomputable section

open scoped Classical

variable {X θ σ α β δ G F L : ℝ} {c : ℕ} {V : Finset (ℤ × ℤ)} {d : ℕ → ℕ}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma fw_narrow (e : FwEnv X α δ G F L) (s : FwSlack θ σ α β δ)
    (b : FwChoice X θ σ α β G F L c V d) (η : ℕ → ℂ) (hη : ∀ q, ‖η q‖ ≤ 1) :
    FwNarrow X α G L (fwGoodQ X θ σ G c) V c η d := by
  have hx := e.size
  have hg := e.fine
  have hl : 0 < L := by linarith [e.large]
  apply fwNarrow_of_nonempty hx hl
  intro Q hQ W hW hn hn' hc hd
  have hI : Q.image d ⊆ fwGoodQ X θ σ G c := by
    intro r hr
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hr
    exact fw_good_divisor hx (hQ hq) (b.dvd _ (hQ hq))
  obtain ⟨r, hr, hmax⟩ := exists_max_image (Q.image d) id (hn.image d)
  obtain ⟨v, hv, hvmax⟩ := exists_max_image W rad hn'
  have hq (q : ℕ) (h : q ∈ Q.image d) := fw_good_bounds hx (hI h)
  have hw : W ⊆ fwDirections X α β := hW.trans (b.dirs.trans (filter_subset _ _))
  have hp (w : ℤ × ℤ) (h : w ∈ W) := (fwDirection_size (hw h)).1
  let R := (r : ℝ)
  let B := Real.sqrt (rad v)
  let A := Real.sqrt X / B
  have hr' : 1 ≤ R := Nat.one_le_cast.mpr (hq r hr).1
  have hv' := hp v hv
  have hB : 0 < B := by unfold B; positivity
  have hA : 0 < A := by unfold A; positivity
  have hR : R ≤ X ^ θ := (hq r hr).2
  have hRX := fw_good_le hx s.reg (hI hr)
  have hB₂ : B ^ 2 = rad v := Real.sq_sqrt (by positivity)
  have hs : A ^ 2 * B ^ 2 = X := by
    unfold A; rw [div_pow, div_mul_cancel₀ _ (by positivity), Real.sq_sqrt (by positivity)]
  obtain ⟨_, _, hlo, hhi⟩ := (mem_filter.mp (hw hv)).2
  have hlo' : X ^ β ≤ B ^ 2 := by
    rw [hB₂]; exact ((Nat.floor_lt (by positivity : 0 ≤ X ^ β)).mp hlo).le
  have hhi' : B ^ 2 ≤ X ^ (1 - α) := by rw [hB₂]; exact hhi.le
  have hm : F ^ 100 * R * B ^ 2 ≤ X ^ (1/2:ℝ) := by
    rw [hB₂]
    obtain ⟨q,hq,he⟩ := mem_image.mp hr
    unfold R
    rw [← he]
    exact b.width q (hQ hq) v (hW hv)
  obtain ⟨sc, ha⟩ := e.scales s hr' hR hA hB hs hlo' hhi' hm
  have hq' (q : ℕ) (h : q ∈ Q.image d) : R / 2 ≤ (q : ℝ) ∧ (q : ℝ) ≤ R := by
    refine ⟨?_, Nat.cast_le.mpr (hmax q h)⟩
    refine le_trans ?_ (bin_lower (by positivity) (hq q h).1 (hq r hr).1 (hc q h r hr))
    have h₂ : 2 ≤ G ^ 8 := hg.trans (le_self_pow₀ (by linarith : 1 ≤ G) (by decide))
    change R / 2 ≤ R - R / G ^ 8
    linarith only [div_le_div_of_nonneg_left (by positivity : 0 ≤ R) (by norm_num) h₂]
  have hb (w : ℤ × ℤ) (h : w ∈ W) : (rad w : ℝ) ≤ B ^ 2 := by rw [hB₂]; exact Nat.cast_le.mpr (hvmax w h)
  have hlow (w : ℤ × ℤ) (h : w ∈ W) : B ^ 2 - B ^ 2 / (G^24) ^ 8 ≤ rad w := by
    rw [hB₂]; exact bin_lower (by positivity) (hp w h) hv' (hd w h v hv)
  have p := fw_assemble_block e s.reg.right sc hI (hW.trans b.dirs) hq' hRX hb
  have he := fw_block_energy e sc (fun _ h => fw_good_core e (hI h)) ha p hn hn'
    (b.factors Q hQ v (hW hv)) η hη
  refine ⟨_, fun q h w h' => (p.normal q h w h').1, ?_⟩
  refine (fw_freeze_transfer d hs hw (fun w h => ⟨hlow w h,hb w h⟩) (fun _ _ => hη _)
    (fun q h => p.pos q h) p.normal).trans (add_le_add_left ?_ _)
  exact (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)


end
end Conjectures.Goldbach.Ogp12FactorWeighted_aux
