import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxStarTriGeom
import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxStarTriCharge
import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxStarTriTop
import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxStarTriPick
import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxStarTriLive

/- BrickAuxStarTriSafe -/
section

/-! A path reaching the last required frequency covers every smaller target
from its starting point. A single accepted step supplies the partition. -/
namespace EXBrick.Star.Tri

private theorem reach_covers {lo : ℕ → ℕ} {i j y n code s : ℕ} {ν : ℝ}
    (hr : reach lo i j y n code s = true) (hν : ν ≤ 0.39802)
    (hs : (s:ℝ)/10^6 ≤ ν-0.00002) (hstart : s < 398000) :
    ∃ m r : ℕ, (r:ℝ)/10^6 ≤ ν-0.00002 ∧ ν-0.00002 ≤ (move lo i j y m r:ℝ)/10^6 := by
  induction n generalizing code s with
  | zero =>
    rw [reach, decide_eq_true_eq] at hr
    exact (not_le.mpr hstart hr).elim
  | succ n ih =>
    rw [reach, Bool.or_eq_true, decide_eq_true_eq] at hr
    have hr' := hr.resolve_left (not_le.mpr hstart)
    let z := move lo i j y (code % 128) s
    rcases le_or_gt (ν-0.00002) ((z:ℝ)/10^6) with h | h
    · exact ⟨code % 128, s, hs, h⟩
    · have hz : (z:ℝ) < 398000 := by linarith only [hν,h]
      exact ih hr' h.le (by exact_mod_cast hz)

theorem valid_sound {lo : ℕ → ℕ} {i j m : ℕ} {a b t : ℝ}
    (hv : valid lo i j m = true)
    (ha : mem lo i a) (hb : mem lo j b) (hf : fail a b t) :
    0.5949-a-b-3*t ≤ ((m % 2048:ℕ):ℝ)/800*t := by
  by_contra! hgt
  obtain ⟨hlt, ht⟩ := live ha hb hf hgt
  simp only [valid, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hv
  rcases hv.2 with (h | hc) | hr
  · exact not_le.mpr hlt h
  · exact not_le.mpr hgt (cap_sound hc ha hb hf)
  apply hf.2.2.2.2.2.2
  intro ν hν hν' z hz hzt
  obtain ⟨m',r,hs,he⟩ := reach_covers hr hν' (by push_cast; linarith only [hν]) (by decide)
  obtain ⟨q,w,d,hp,hq,hw,hd,hq₀,hw₀⟩ := pick_bounds m' ha hb ht ⟨hz,hzt⟩
  unfold move at he
  exact ⟨q,w,d,hp,top_sound hν hs he hq hw hd hq₀ hw₀⟩

end EXBrick.Star.Tri

end
