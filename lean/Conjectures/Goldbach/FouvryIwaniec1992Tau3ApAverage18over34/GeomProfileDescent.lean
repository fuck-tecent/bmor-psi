import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomProfileHeight

/-! Descent below the line t = 2r. The margin 2δW between the low region
and that line forces the level to decrease by at least δW at every use
of the exchange. This pays for the interpolation error in the next step. -/

namespace Dwork.Tau.Mean.Geom.Profile

variable {F : ℝ → ℝ → ℝ} {m r t δ W A : ℝ}

structure Region (F : ℝ → ℝ → ℝ) (m W A : ℝ) : Prop where
  laws : ∀ r, 0 ≤ r → r ≤ W → ∀ t, 0 ≤ t → t ≤ W → Laws F m r t A
  interp : ∀ r, m ≤ r → r ≤ W → ∀ t₀ t, 0 ≤ t₀ → t₀ ≤ t → t ≤ W →
    F r t ≤ max r (F r t₀) + (t-t₀)/2 + A

private lemma extend {s y : ℝ} (h : Region F m W A) (hm : 0 ≤ m)
    (hw : 0 < W) (hd : 0 < δ) (ha : 0 ≤ A)
    (hs : m ≤ s) (hsw : s ≤ W) (hy : 0 ≤ y) (hyw : y ≤ W)
    (hi : ∀ u, 0 ≤ u → u ≤ W → u ≤ 2*s-2*δ*W → F s u ≤ s+δ*s+2*A) :
    F s y ≤ s+δ*s+2*A + max 0 (y-2*s+2*δ*W)/2 + A := by
  have hs₀ := hm.trans hs
  have hp : 0 ≤ δ*s := mul_nonneg hd.le hs₀
  by_cases he : y ≤ 2*s-2*δ*W
  · linarith only [hi y hy hyw he, le_max_left (0:ℝ) (y-2*s+2*δ*W), ha]
  let u := max 0 (2*s-2*δ*W)
  have hu : 0 ≤ u := le_max_left _ _
  have huy : u ≤ y := max_le hy (le_of_not_ge he)
  have hub : F s u ≤ s+δ*s+2*A := by
    rcases max_choice 0 (2*s-2*δ*W) with h₁ | h₁
    · have h₀ := (h.laws s hs₀ hsw 0 le_rfl hw.le).weil
      rw [zero_div, add_zero, max_eq_left hs] at h₀
      rw [show u = 0 from h₁]
      linarith only [h₀, hp, ha]
    · exact hi u hu (huy.trans hyw) h₁.le
  have hb : max s (F s u) ≤ s+δ*s+2*A := max_le (by linarith) hub
  have hu' : 2*s-2*δ*W ≤ u := le_max_right _ _
  linarith only [h.interp s hs hsw u y hu huy hyw, hb, hu', le_max_right (0:ℝ) (y-2*s+2*δ*W)]

private lemma low_nat (h : Region F m W A) (hm : 0 ≤ m)
    (hw : 0 < W) (hd : 0 < δ) (ha : 0 ≤ A)
    (hA : 4*A ≤ δ*(δ*W)) (hD : A ≤ δ*W)
    (k : ℕ) (hr : m ≤ r) (hrw : r ≤ W) (hrk : r ≤ k*(δ*W))
    (ht : 0 ≤ t) (htw : t ≤ W) (hlt : t ≤ 2*r-2*δ*W) :
    F r t ≤ r+δ*r+2*A := by
  have hp : 0 < δ*W := mul_pos hd hw
  induction k generalizing r t with
  | zero =>
    rw [Nat.cast_zero, zero_mul] at hrk
    linarith only [hrk, ht, hlt, hp]
  | succ k ih =>
    have hr₀ := hm.trans hr
    have hpr := mul_nonneg hd.le hr₀
    rcases (h.laws r hr₀ hrw t ht htw).level with h₁ | ⟨s, hs, hs', hb⟩
    · rw [max_eq_left hr] at h₁
      linarith only [h₁, ha, hpr]
    have hdif : δ*W ≤ r-s := by linarith only [hs', hlt, hD]
    have hsr : s ≤ r := by linarith only [hdif, hp]
    have hsw := hsr.trans hrw
    rw [Nat.cast_add, Nat.cast_one] at hrk
    have hsk : s ≤ k*(δ*W) := by linarith only [hdif, hrk]
    have hy : 0 ≤ min t (r+s) := le_min ht (add_nonneg hr₀ hs)
    have hyw := (min_le_left t (r+s)).trans htw
    have hyr := min_le_right t (r+s)
    rcases le_total s m with hsm | hms
    · have hi := (h.laws s hs hsw _ hy hyw).thin
      have hm' : max (max s m) (min t (r+s)-m) ≤ r :=
        max_le (max_le hsr hr) (by linarith only [hsm, hyr])
      linarith only [hb, hpr, hi, hm']
    · have hest := extend h hm hw hd ha hms hsw hy hyw
        (fun u hu huw hul => ih hms hsw hsk hu huw hul)
      have hmax : max 0 (min t (r+s)-2*s+2*δ*W) ≤ r-s+2*δ*W :=
        max_le (by linarith only [hsr, hp]) (by linarith only [hyr])
      linarith only [hb, hest, hmax, ha, hlt, hs', hA, mul_le_mul_of_nonneg_left hdif hd.le]

lemma region_bound (h : Region F m W A) (hm : 0 ≤ m)
    (hw : 0 < W) (hd : 0 < δ) (ha : 0 ≤ A)
    (hA : 4*A ≤ δ*(δ*W)) (hD : A ≤ δ*W)
    (hr : m ≤ r) (hrw : r ≤ W) (ht : 0 ≤ t) (htw : t ≤ W) :
    F r t ≤ max r (t/2) + 5*(δ*W) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (r/(δ*W))
  have hrk := ((div_lt_iff₀ (mul_pos hd hw)).mp hk).le
  have hest := extend h hm hw hd ha hr hrw ht htw
    (fun _ hu huw hul => low_nat h hm hw hd ha hA hD k hr hrw hrk hu huw hul)
  have h₁ := le_max_left r (t/2)
  have h₂ := le_max_right r (t/2)
  have h₃ := mul_le_mul_of_nonneg_left hrw hd.le
  rcases max_choice 0 (t-2*r+2*δ*W) with hi | hi <;>
    rw [hi] at hest <;> linarith only [hest, h₁, h₂, h₃, hD, ha]

end Dwork.Tau.Mean.Geom.Profile
