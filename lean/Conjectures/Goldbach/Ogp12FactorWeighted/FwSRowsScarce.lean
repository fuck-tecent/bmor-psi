import Conjectures.Goldbach.Ogp12FactorWeighted.FwSExtRange
import Conjectures.Goldbach.Ogp12FactorWeighted.FwSCover
import Conjectures.Goldbach.Ogp12FiWeighted.Scales

namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux

open Finset Conjectures.Goldbach.Ogp12FiWeighted_aux
open scoped Classical
noncomputable section

variable {X R A B F L : ℝ} {Q : Finset ℕ} {c : ℕ → ℕ} {W : Finset (ℤ × ℤ)}
  {f : ℤ × ℤ → ℂ}

lemma five_scale_error (s : ExtScale X R A B F L) :
    80*L^20*packetWidth R A B L ≤ L^24/A*B*R := by
  obtain ⟨hl,_,hb,hr,ha,_⟩ := s.ones
  rw [packetWidth,← mul_div_assoc,div_mul_eq_mul_div,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ = 80*L^21*B*R := by ring
    _ ≤ L^3*L^21*B*R := by
      have hx : 80 ≤ L^3 := (show 80 ≤ L by linarith only [s.log]).trans
        (le_self_pow₀ hl (by decide))
      gcongr
    _ = _ := by ring

lemma five_rows_old (s : ExtScale X R A B F L)
    (hn : 6*F^2*(L*R*B/A)*R^2 < 1) (hc : 10*(L*R*B/A)*B*R*F^4 < 1) :
    RowsRange R (B^2) (packetWidth R A B L) F (L^20) (R*F^4) (L^24/A) := by
  obtain ⟨hl,hf,hb,hr,ha,_⟩ := s.ones
  refine ⟨one_le_pow₀ hl,five_log_saving s,?_,hn,?_,le_rfl,?_,?_⟩
  · rw [Real.sqrt_sq (by positivity)]
    exact (pow_le_pow_right₀ hf (by decide : 2 ≤ 5)).trans s.side
  · rw [Real.sqrt_sq (by positivity)]
    exact hc
  · rw [Real.sqrt_sq (by positivity)]
    have ht : 0 ≤ packetWidth R A B L := by unfold packetWidth; positivity
    linarith only [five_scale_error s,mul_nonneg (pow_nonneg (by positivity : 0 ≤ L) 20) ht]
  · intro n hn hn'
    refine s.divisor n hn (hn'.trans (le_trans ?_ s.small))
    rw [mul_assoc,sq R]
    gcongr;norm_num

lemma five_rows_new (s : ExtScale X R A B F L)
    (p : Packet X R (B^2) L (packetWidth R A B L) Q c W f) (hp : PrimitiveSet W)
    {H : ℕ} (h : FiveRange B R (2 * packetWidth R A B L/R) F (L^20) H) :
    scarce (B^2 / L^20) (packetWidth R A B L) Q W (covered (R * F^4) (L^24 / A)) := by
  obtain ⟨hl,hf,hb,hr,ha,_⟩ := s.ones
  intro t ht hn
  let D := packetWidth R A B L
  let S := W.filter fun w => incident Q D w t
  let T := S.image turn
  change (S.card:ℝ) ≤ _
  by_contra! hc
  apply hn
  have hprim : PrimitiveSet T := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    simpa [turn,Int.gcd_comm w.2] using hp w (mem_filter.mp hw).1
  have hen : Enclosed T B := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    simpa only [Real.sqrt_sq (by positivity : 0 ≤ B)] using
      turn_coords (p.norms w (mem_filter.mp hw).1).2.1
  have hr' (z) (hz : z ∈ T) : ∃ r : ℚ, (r.den:ℝ) ≤ R ∧ |phaseDot z t - r| ≤ 2*D/R := by
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    obtain ⟨r,hr0,he⟩ := incident_approx p (show incident Q D w t from (mem_filter.mp hw).2)
    refine ⟨r,(Nat.cast_le.mpr hr0).trans (Nat.floor_le (by positivity)),?_⟩
    rw [phaseDot,mul_comm _ t.1,mul_comm _ t.2]
    exact he
  choose! r hden he using hr'
  have hcard : T.card = S.card := card_image_of_injective S turn_injective
  obtain ⟨u,hu,hu',a,hua,hd,_⟩ := five_direction_covering T r hprim hen ht hden he
    (by rwa [hcard]) h
  refine ⟨ht,u,hu,hu',a,hua,?_⟩
  apply (mul_le_mul_iff_left₀ (show 0 < B by positivity)).mp
  refine hd.trans ?_
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  exact (by ring : 40 * L^20 * (2*D) = 80*L^20*D).le.trans (five_scale_error s)

/- Short-direction estimate at the enlarged modulus range. Primitivity of W
   is sufficient here, with no restriction on the exponent in a Block. -/
set_option maxRecDepth 4096 in
theorem fw_rows_scarce (s : ExtScale X R A B F L)
    (p : Packet X R (B^2) L (packetWidth R A B L) Q c W f) (hp : PrimitiveSet W) (hw : B^2 ≤ 2*R*L^20) :
    scarce (B^2 / L^20) (packetWidth R A B L) Q W (covered (R * F^4) (L^24 / A)) := by
  obtain ⟨J,hj,he,ht⟩ := s.range
  rcases le_or_gt (B^2) (F^62*J^2) with hb | hb
  · obtain ⟨hn,hc⟩ := five_old_width s hj he ht hw hb
    exact rows_scarce p (five_rows_old s hn hc)
  · obtain ⟨H,hh,hh'⟩ := five_root hj
    exact five_rows_new s p hp (five_new_width s hj he ht hw hh hh' hb)

end
end Conjectures.Goldbach.Ogp12FactorWeighted_aux
