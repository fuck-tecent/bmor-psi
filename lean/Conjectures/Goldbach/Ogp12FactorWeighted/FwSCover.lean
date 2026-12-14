import Conjectures.Goldbach.Ogp12FactorWeighted.FwSPlane
import Conjectures.Goldbach.Ogp12FiWeighted.CaptureGeometry

namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux

open Finset Conjectures.Goldbach.Ogp12FiWeighted_aux
noncomputable section

variable {B R Δ F Z : ℝ} {H : ℕ} {s t : ℝ × ℝ}
  {S : Finset (ℤ × ℤ)} {r : ℤ × ℤ → ℚ}

lemma five_dense (h : FiveRange B R Δ F Z H)
    (hc : B^2/Z < S.card) {n : ℕ} (hn : (S.card:ℝ) ≤ F*n) : 2 < n := by
  have hf := h.ones.1
  have hz := h.saving
  have hb : 2*F ≤ B := by
    calc
      _ ≤ F*F := by gcongr; linarith only [h.base]
      _ = F^2 := by ring
      _ ≤ F^5 := pow_le_pow_right₀ hf (by decide)
      _ ≤ B := h.length.trans h.side
  by_contra! hm
  have hl : B^2 < F*2*F := by
    have hl' := (div_lt_iff₀ (show 0 < Z by positivity)).mp (hc.trans_le hn)
    have hm' : (n:ℝ) ≤ 2 := by exact_mod_cast hm
    have hs := h.small
    exact hl'.trans_le (by gcongr)
  have hh : (2*F)^2 ≤ B^2 := by gcongr
  nlinarith only [hl,hh,sq_nonneg F]

lemma five_frame_error (h : FiveRange B R Δ F Z H) (hp : PrimitiveSet S)
    (hb : Enclosed S B) (hc : B^2/Z < S.card) (hc' : 2 < S.card)
    (he : ∀ w ∈ S, |phaseDot w t-phaseDot w s| ≤ Δ) :
    displacement t s * B ≤ 40*Z*Δ := by
  obtain ⟨x,y,hxy⟩ := frame_exists hp hc'
  have hs : (S.card:ℝ) ≤ 9*wedge x y := by
    have hh := hxy.divided (F:=S) (Subset.refl S) (d:=1) (by decide)
      (by have := hxy.pos; omega) (by intros; simp [Int.ModEq])
    simpa using hh
  have hh := hxy.invert hb (he x hxy.left) (he y hxy.right)
  have hd := displacement_pos t s
  have hz := h.saving
  have hδ := h.width
  have hB := h.ones.2.2.2.2.2
  have hl := (div_lt_iff₀ (show 0 < Z by positivity)).mp (hc.trans_le hs)
  apply (mul_le_mul_iff_left₀ (show 0 < B by positivity)).mp
  calc
    _ = displacement t s * B^2 := by ring
    _ ≤ displacement t s * (9*wedge x y*Z) := mul_le_mul_of_nonneg_left hl.le hd
    _ = displacement t s * wedge x y * (9*Z) := by ring
    _ ≤ 2*B*Δ*(9*Z) := by gcongr
    _ = 18*Z*Δ*B := by ring
    _ ≤ _ := by gcongr; norm_num

/- A dense fibre of the label denominator map gives a smaller order by
   applying the medium covering theorem at error zero to the scaled point. -/
lemma five_recover (h : FiveRange B R Δ F Z H) (hp : PrimitiveSet S)
    (hb : Enclosed S B) (hc : B^2/Z < S.card)
    (hr : ∀ w ∈ S, ((r w).den:ℝ) ≤ R) (hs : ∀ w ∈ S, phaseDot w s = r w)
    {u : ℕ} (hu : 0 < u) (hu' : (u:ℝ) ≤ R^1000) (hd : ∀ w ∈ S, (r w).den ∣ u) :
    ∃ d : ℕ, 0 < d ∧ (d:ℝ) ≤ R*F^4 ∧ RationalPoint d s := by
  have hf := h.ones.1
  have hz := h.saving
  have hB := h.ones.2.2.2.2.2
  have hR := h.ones.2.2.2.2.1
  let f := fun w => (r w).den
  have hf' : S.image f ⊆ u.divisors := by
    intro d hd'
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hd'
    exact Nat.mem_divisors.mpr ⟨hd w hw,hu.ne'⟩
  have hsize := (Nat.cast_le.mpr (card_le_card hf')).trans (h.divisor u hu hu')
  obtain ⟨d,hd'⟩ := dense_fiber f (N:=(S.card:ℝ)) (P:=F)
    (lt_trans (by positivity) hc) (by positivity) (by positivity) hsize le_rfl
  let T := S.filter fun w => f w = d
  have ht : T ⊆ S := filter_subset _ _
  have hc' : 2 < T.card := five_dense h hc hd'
  obtain ⟨z,hz'⟩ := card_pos.mp (show 0 < T.card by omega)
  have hd0 : 0 < d := (mem_filter.mp hz').2 ▸ (r z).den_pos
  have hdr : (d:ℝ) ≤ R := by
    rw [← (mem_filter.mp hz').2]
    exact hr z (ht hz')
  have he (w) (hw : w ∈ T) : NearInteger 0 (phaseDot w (d • s)) := by
    have hf0 : (r w).den = d := (mem_filter.mp hw).2
    refine ⟨(r w).num, ?_⟩
    rw [← rat_numerator,hf0,← hs w (ht hw)]
    have hs0 : phaseDot w (d • s) = (d:ℝ) * phaseDot w s := by
      simp only [phaseDot,Prod.smul_fst,Prod.smul_snd]
      simp only [nsmul_eq_mul]
      ring
    rw [hs0,sub_self,abs_zero]
  have hT : 0 < (T.card:ℝ) := by exact_mod_cast (show 0 < T.card by omega)
  obtain ⟨l,hl,a,ha,hbound,hdist,_⟩ := medium_covering (S:=T) (B:=B)
    (fun w hw => hp w (ht hw)) (fun w hw => hb w (ht hw)) hc' (by simp [hT]) he
  have hsa : d • s = a := displacement_zero ((mul_le_mul_iff_right₀
      (show (0:ℝ)<(T.card:ℝ)*l by positivity)).mp (by simpa using hdist))
  have hl' : (l:ℝ) ≤ 18*F*Z := by
    have hh : B^2 < F*(T.card:ℝ)*Z :=
      (div_lt_iff₀ (show 0 < Z by positivity)).mp (hc.trans_le hd')
    apply (mul_le_mul_iff_right₀ hT).mp
    linarith only [hbound,hh]
  refine ⟨l*d,Nat.mul_pos hl hd0,?_,rational_scale.mp (hsa.symm ▸ ha)⟩
  rw [Nat.cast_mul,mul_comm]
  refine mul_le_mul hdr (hl'.trans ?_) (by positivity) (by positivity)
  calc
    _ ≤ F*F*F := by have := h.small; gcongr; linarith only [h.base]
    _ = F^3 := by ring
    _ ≤ F^4 := pow_le_pow_right₀ hf (by decide)

theorem five_direction_covering (S : Finset (ℤ × ℤ)) (r : ℤ × ℤ → ℚ)
    (hp : PrimitiveSet S) (hb : Enclosed S B) (ht : t ∈ boxUnit)
    (hr : ∀ w ∈ S, ((r w).den : ℝ) ≤ R) (he : ∀ w ∈ S, |phaseDot w t - r w| ≤ Δ)
    (hc : B^2/Z < S.card) (h : FiveRange B R Δ F Z H) :
    ∃ u : ℕ, 0 < u ∧ (u:ℝ) ≤ R*F^4 ∧ ∃ s, RationalPoint u s ∧
      displacement t s * B ≤ 40*Z*Δ ∧ ∀ w ∈ S, phaseDot w s = r w := by
  have ht' : |t.1| ≤ 1 ∧ |t.2| ≤ 1 := by
    obtain ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩ := ht
    exact ⟨(abs_of_nonneg h1).le.trans h2,(abs_of_nonneg h3).le.trans h4⟩
  have he' (w) (hw : w ∈ S) : |(r w:ℝ) - fiveDot w t| ≤ Δ := by
    rw [abs_sub_comm]; exact he w hw
  obtain ⟨w,hw,hw'⟩ := five_meet h hb
    (fun z hz => five_label_bound h ht' (hb z hz) (he' z hz)) hr he' hc
  obtain ⟨u,s,hu,hu',hs,hx,hy⟩ := five_plane h (hr w hw) hw'
  have hlock (z) (hz : z ∈ S) := five_lock_one h hu hu' hs hx hy (hb z hz) (hr z hz) (he' z hz)
  have hs' (z) (hz : z ∈ S) : phaseDot z s = r z := (hlock z hz).1
  obtain ⟨d,hd,hd',hsd⟩ := five_recover h hp hb hc hr hs' hu (five_dilation h hu')
    (fun z hz => (hlock z hz).2)
  have hc' : 2 < S.card := five_dense h hc (le_mul_of_one_le_left (Nat.cast_nonneg _) h.ones.1)
  exact ⟨d,hd,hd',s,hsd,five_frame_error h hp hb hc hc'
    (fun z hz => by rw [hs' z hz]; exact he z hz),hs'⟩

end
end Conjectures.Goldbach.Ogp12FactorWeighted_aux
