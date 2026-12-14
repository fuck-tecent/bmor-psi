import Conjectures.Goldbach.Ogp12FactorWeighted.FwANarrow
import Conjectures.Goldbach.Ogp12FactorWeighted.FwABoxes
import Conjectures.Goldbach.Ogp12FactorWeighted.FwEndpoint

namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux

open Conjectures.Goldbach.Ogp12FiWeighted_aux
open Finset
noncomputable section

lemma fwBin_empty {X α : ℝ} {Q : Finset ℕ} {c : ℕ} {η : ℕ → ℂ} {r : ℕ}
    {d : ℕ → ℕ} (hr : r ∉ Q.image d) (w : ℤ × ℤ) (p : ℤ → ℂ) :
    fwEnergy r w p (fwGrouped X α Q c η (fun _ => d) r w) = 0 := by
  have he : fwGrouped X α Q c η (fun _ => d) r w = fun _ => 0 := by
    funext z
    refine sum_eq_zero fun q hq => ?_
    exact (hr (mem_image.mpr ⟨q, mem_filter.mp hq⟩)).elim
  simp [he, fwEnergy, fwAverage]

lemma fwBin_filter (X α G : ℝ) (Q : Finset ℕ) (c : ℕ) (η : ℕ → ℂ) (d : ℕ → ℕ)
    (r : ℕ) (w : ℤ × ℤ) :
    fwGrouped X α Q c η (fun _ => d) r w =
      fwGrouped X α (Q.filter (fun q => bin G (d q) = bin G r)) c η (fun _ => d) r w := by
  funext z
  unfold fwGrouped
  refine sum_congr ?_ fun _ _ => rfl
  ext q
  simp only [mem_filter]
  exact ⟨fun h => ⟨⟨h.1,congrArg (bin G) h.2⟩, h.2⟩, fun h => ⟨h.1.1,h.2⟩⟩

lemma fwBin_local {X θ α β : ℝ} {Q : Finset ℕ} {W : Finset (ℤ × ℤ)} {c : ℕ}
    (η : ℕ → ℂ) {d : ℕ → ℕ} (hq : Q.image d ⊆ unitModuli X θ (fun _ => c))
    (hw : W ⊆ fwDirections X α β) (p : ℕ → ℤ × ℤ → ℤ → ℂ) :
    (∑ r ∈ unitModuli X θ (fun _ => c), ∑ w ∈ fwDirections X α β,
      fwEnergy r w (p r w) (fwGrouped X α (if w ∈ W then Q else ∅) c η (fun _ => d) r w)) =
    ∑ r ∈ Q.image d, ∑ w ∈ W, fwEnergy r w (p r w) (fwGrouped X α Q c η (fun _ => d) r w) := by
  rw [← sum_subset hq (fun r _ hr => ?_)]
  · refine sum_congr rfl fun r _ => ?_
    rw [← sum_subset hw (fun w _ hn => ?_)]
    · exact sum_congr rfl fun w h => by rw [ite_eq_left h]
    rw [ite_eq_right hn]
    exact fwBin_empty (by simp) w _
  refine sum_eq_zero fun w _ => fwBin_empty ?_ w _
  split
  · exact hr
  · simp

lemma fwBin_unit {X θ σ : ℝ} (hx : 1 ≤ X) {c : ℕ} {Q : Finset ℕ} {d : ℕ → ℕ}
    (hq : Q ⊆ fwUnits X θ σ c) (hd : ∀ q ∈ Q, d q ∣ q) :
    Q.image d ⊆ unitModuli X θ (fun _ => c) := by
  intro r hr
  obtain ⟨q,h,rfl⟩ := mem_image.mp hr
  obtain ⟨hm,hu⟩ := mem_filter.mp (hq h)
  obtain ⟨hp,hb⟩ := mem_Icc.mp (fw_all hx hm)
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos (hd q h) hp,
    (Nat.le_of_dvd hp (hd q h)).trans hb⟩, hu.of_dvd_right (hd q h)⟩

theorem fwBins {X θ σ α β G L : ℝ} (hx : 1 ≤ X) (hθ : Region θ σ)
    (hG : 2 ≤ G) (hg : Real.log X ≤ G) (hl : 0 < L)
    {Q : Finset ℕ} {W : Finset (ℤ × ℤ)} {c : ℕ} {η : ℕ → ℂ} {d : ℕ → ℕ}
    (hq : Q ⊆ fwUnits X θ σ c) (hw : W ⊆ fwDirections X α β)
    (hd : ∀ q ∈ Q, d q ∣ q) (hn : FwNarrow X α G L Q W c η d) :
    ∃ p : ℕ → ℤ × ℤ → ℤ → ℂ,
      (∀ r ∈ unitModuli X θ (fun _ => c), ∀ w ∈ fwDirections X α β, Kernel X r w (p r w)) ∧
      (∑ r ∈ unitModuli X θ (fun _ => c), ∑ w ∈ fwDirections X α β,
        fwEnergy r w (p r w) (fwGrouped X α (if w ∈ W then Q else ∅) c η (fun _ => d) r w)) ≤
      G^300 * (X/L) + 2*(∑ q ∈ Q, ∑ t ∈ Q, ∑ w ∈ W,
        ((dropped X (G^24) (q.lcm t) c w).card:ℝ)) := by
  let f := bin G
  let g := fun w => bin (G^24) (rad w)
  let Qi := fun i => Q.filter (fun q => f (d q) = i)
  let Wj := fun j => W.filter (fun w => g w = j)
  let D := Q.image d
  have hm := fwBin_unit hx hq hd
  have hD : ∀ r ∈ D, f r ∈ bins X G := by
    intro r h
    obtain ⟨hr,hr'⟩ := (mem_moduli hx).mp (mem_filter.mp (hm h)).1
    refine bin_mem hr (hr'.trans ?_)
    exact (Real.rpow_le_rpow_of_exponent_le hx (show θ ≤ 1 by linarith [hθ.right])).trans_eq
      (Real.rpow_one X)
  have hQ : ∀ q ∈ Q, f (d q) ∈ bins X G := fun _ h => hD _ (mem_image_of_mem _ h)
  have hW : ∀ w ∈ W, g w ∈ bins X (G^24) := by
    intro w h
    obtain ⟨h₁,h₂⟩ := fwDirection_size (hw h)
    exact bin_mem h₁ ((Nat.cast_le.mpr h₂).trans (Nat.floor_le (by linarith)))
  have hi (i : ℕ) (r : ℕ) (h : r ∈ (Qi i).image d) : bin G r = i := by
    obtain ⟨q,hq,rfl⟩ := mem_image.mp h
    exact (mem_filter.mp hq).2
  have hj (j : ℕ) (w) (h : w ∈ Wj j) : bin (G^24) (rad w) = j := (mem_filter.mp h).2
  have hs (i j : ℕ) := hn (Qi i) (filter_subset _ _) (Wj j) (filter_subset _ _)
    (fun r hr t ht => (hi i r hr).trans (hi i t ht).symm)
    (fun w hw v hv => (hj j w hw).trans (hj j v hv).symm)
  choose k hk he using hs
  let p := fun (r : ℕ) (w : ℤ × ℤ) =>
    if r ∈ D ∧ w ∈ W then k (f r) (g w) else idle
  refine ⟨p, ?_, ?_⟩
  · intro r _ w _
    unfold p
    split
    next h =>
      refine hk (f r) (g w) r ?_ w (mem_filter.mpr ⟨h.2, rfl⟩)
      unfold Qi
      rw [fwBoxes_image]
      exact mem_filter.mpr ⟨h.1,rfl⟩
    next => exact (idle_kernel (by linarith : 0 ≤ X) r w).1
  rw [fwBin_local η hm hw p, fwBoxes_sum hD hW]
  have hb (i j : ℕ) :
      (∑ r ∈ D with f r = i, ∑ w ∈ Wj j, fwEnergy r w (p r w)
        (fwGrouped X α Q c η (fun _ => d) r w)) ≤
      8*G^2*(X/L) + 2*(∑ q ∈ Qi i, ∑ t ∈ Qi i, ∑ w ∈ Wj j,
        ((dropped X (G^24) (q.lcm t) c w).card:ℝ)) := by
    refine le_trans (le_of_eq ?_) (he i j)
    refine sum_congr (fwBoxes_image Q d f i).symm fun r hr => sum_congr rfl fun w hw' => ?_
    unfold Qi at hr
    rw [fwBoxes_image] at hr
    obtain ⟨hr₁,hr₂⟩ := mem_filter.mp hr
    obtain ⟨hw₁,hw₂⟩ := mem_filter.mp hw'
    rw [fwBin_filter X α G Q c η d r w]
    change bin G r = i at hr₂
    unfold p f
    rw [ite_eq_left (show r ∈ D ∧ w ∈ W from ⟨hr₁,hw₁⟩),hr₂,hw₂]
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => hb i j).trans ?_
  simp only [sum_add_distrib]
  have hG₀ : 1 ≤ G := by linarith
  have hlog := Real.log_nonneg hx
  have hI := bins_size hG₀ hlog hg
  have hJ := bins_size (one_le_pow₀ hG₀ (n := 24)) hlog
    (hg.trans (le_self_pow₀ hG₀ (by decide)))
  refine add_le_add (fwBoxes_count hx hl hG hI hJ) ?_
  simp only [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
  exact fwBoxes_drop (f := fun q => f (d q)) hQ hW
    (fun q t w => ((dropped X (G^24) (q.lcm t) c w).card:ℝ)) (fun _ _ _ => Nat.cast_nonneg _)

lemma fwNarrow_of_nonempty {X α G L : ℝ} {Q : Finset ℕ} {W : Finset (ℤ × ℤ)}
    {c : ℕ} {η : ℕ → ℂ} {d : ℕ → ℕ} (hx : 1 ≤ X) (hl : 0 < L)
    (h : ∀ Q' ⊆ Q, ∀ W' ⊆ W, Q'.Nonempty → W'.Nonempty →
      (∀ r ∈ Q'.image d, ∀ t ∈ Q'.image d, bin G r = bin G t) →
      (∀ w ∈ W', ∀ v ∈ W', bin (G^24) (rad w) = bin (G^24) (rad v)) →
      ∃ p : ℤ → ℂ,
        (∀ r ∈ Q'.image d, ∀ w ∈ W', Kernel X r w p) ∧
        (∑ r ∈ Q'.image d, ∑ w ∈ W',
          fwEnergy r w p (fwGrouped X α Q' c η (fun _ => d) r w)) ≤
          8*G^2*(X/L) + 2*(∑ q ∈ Q', ∑ t ∈ Q', ∑ w ∈ W',
            ((dropped X (G^24) (q.lcm t) c w).card:ℝ))) :
    FwNarrow X α G L Q W c η d := by
  intro Q' hq W' hw hi hj
  have hn : 0 ≤ 8*G^2*(X/L) := by positivity
  rcases Q'.eq_empty_or_nonempty with he|hne
  · subst Q'
    exact ⟨idle, fun r _ w _ => (idle_kernel (by linarith : 0 ≤ X) r w).1, by simpa using hn⟩
  rcases W'.eq_empty_or_nonempty with he|hne'
  · subst W'
    exact ⟨idle, fun r _ w _ => (idle_kernel (by linarith : 0 ≤ X) r w).1, by simpa using hn⟩
  exact h Q' hq W' hw hne hne' hi hj

end
end Conjectures.Goldbach.Ogp12FactorWeighted_aux
