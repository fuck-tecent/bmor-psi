import Conjectures.Tfc.Tf074.Capture
import Conjectures.Tfc.Tf074.Secant

/- Normalize a pair by its potential difference. The scale is shared by
the two densities and need not stay away from zero along the sequence. -/
open TF075Prior TF075Prior.TfcTf000 TF075Prior.Scout072 MeasureTheory Filter Set Near75
open scoped Topology ENNReal
noncomputable section
namespace Pair74

variable {a p q d : ℕ → ℝ} {v w : ℕ → X → ℝ} {m k' : X → ℝ}

def exponent (p : ℝ) := p/(2-p)
def root (p x : ℝ) := x ^ (2-p)

lemma exp_bounds (hp : Window a p q) (n : ℕ) :
    1 ≤ exponent (p n) ∧ exponent (p n) ≤ 4 := by
  obtain ⟨h₁,h₂⟩ := hp.pb n
  have hh : 0 < 2-p n := by linarith
  unfold exponent
  rw [le_div_iff₀ hh,div_le_iff₀ hh]
  constructor <;> linarith

lemma exp_lim (hp : Window a p q) :
    Tendsto (fun n => exponent (p n)) atTop (𝓝 3) := by
  unfold exponent
  convert hp.pl.div ((tendsto_const_nhds (x := (2:ℝ))).sub hp.pl) (by norm_num) using 2
  norm_num

lemma root_pos {p x : ℝ} (hx : 0 < x) : 0 < root p x := Real.rpow_pos_of_pos hx _

lemma root_pow {p x : ℝ} (hp : p ≤ 1.51) (hx : 0 < x) :
    root p x ^ exponent p = |x|^p := by
  rw [root,exponent,← Real.rpow_mul hx.le,mul_div_cancel₀ _ (show 2-p ≠ 0 by linarith),
    abs_of_pos hx]

lemma root_deriv {p x : ℝ} (hp : p ≤ 1.51) (hx : 0 < x) :
    root p x ^ (exponent p - 1) = |x|^(2*p-2) := by
  rw [root,exponent,← Real.rpow_mul hx.le,mul_sub,mul_one,
    mul_div_cancel₀ _ (show 2-p ≠ 0 by linarith),abs_of_pos hx,show p-(2-p)=2*p-2 by ring]

lemma peak_bound (h : Profiles a p q v) (n : ℕ) (x : X) :
    |potential (a n) (p n) (v n) x| ≤ potential (a n) (p n) (v n) 0 := by
  have eq : (fun y => min (v n y) (v n 0)) = v n :=
    (Continuous.ae_eq_iff_eq volume ((h.cont n).min continuous_const) (h.cont n)).mp
      ((h.peak n).mono fun _ hy => min_eq_left hy)
  have hle : v n x ≤ v n 0 := min_eq_left_iff.mp (congrFun eq x)
  have hpow := Real.rpow_le_rpow (h.pos n x).le hle
    (show 0 ≤ 2-p n by linarith [(h.pb n).2])
  have ht := zero_le_one.trans (times_large h.toWindow n)
  have hx := Real.rpow_pos_of_pos (h.pos n x) (2-p n)
  unfold potential
  rw [h.law n x,h.law n 0,res,res,
    abs_of_nonneg (add_nonneg hx.le (Real.rpow_nonneg hx.le _))]
  exact add_le_add hpow (Real.rpow_le_rpow hx.le hpow ht)

def density (p : ℝ) (v w : X → ℝ) (d : ℝ) (y : X) :=
  (absPow p v y - absPow p w y)/d

def fieldDiff (a p : ℝ) (v w : X → ℝ) (d : ℝ) :=
  conv a (density p v w d)

lemma diff_eq (hv : Profiles a p q v) (hw : Profiles a p q w) (n : ℕ) (D : ℝ) (x : X) :
    fieldDiff (a n) (p n) (v n) (w n) D x =
      (potential (a n) (p n) (v n) x - potential (a n) (p n) (w n) x)/D := by
  have hi (r : ℕ → X → ℝ) (h : Profiles a p q r) :
      Integrable (fun y => rieszKernel 3 (a n) (x-y) * absPow (p n) (r n) y) volume :=
    (h.gr n).isSolution.potential_row_integrable (h.gr n).isAdmissible x
  unfold fieldDiff potential conv density
  rw [← integral_sub (hi v hv) (hi w hw),← integral_div]
  exact integral_congr_ae (ae_of_all _ fun y => by dsimp only; rw [← mul_div_assoc,mul_sub])

lemma diff_law (hv : Profiles a p q v) (hw : Profiles a p q w) (n : ℕ) (D : ℝ) (x : X) :
    fieldDiff (a n) (p n) (v n) (w n) D x =
      (res (times (p n) (q n)) (root (p n) (v n x)) -
       res (times (p n) (q n)) (root (p n) (w n x)))/D := by
  rw [diff_eq hv hw,potential,potential,hv.law n x,hw.law n x]
  rfl

lemma radial (hv : Profiles a p q v) (hw : Profiles a p q w) (n : ℕ) (D : ℝ)
    (x y : X) (he : ‖x‖ = ‖y‖) :
    fieldDiff (a n) (p n) (v n) (w n) D x = fieldDiff (a n) (p n) (v n) (w n) D y := by
  rw [diff_law hv hw,diff_law hv hw,centered_radial (hv.cen n) (hv.cont n) x y he,
      centered_radial (hw.cen n) (hw.cont n) x y he]

structure NormedPair (a p : ℝ) (v w : X → ℝ) (d : ℝ) : Prop where
  pos : 0 < d
  bound : ∀ x, |fieldDiff a p v w d x| ≤ 1
  peak : ∃ x, 3/4 < |fieldDiff a p v w d x|

lemma normalize (hv : Profiles a p q v) (hw : Profiles a p q w) (n : ℕ) (hne : v n ≠ w n) :
    ∃ D, NormedPair (a n) (p n) (v n) (w n) D := by
  let f := fun x => |potential (a n) (p n) (v n) x - potential (a n) (p n) (w n) x|
  let D := sSup (range f)
  have hb : BddAbove (range f) := by
    refine ⟨potential (a n) (p n) (v n) 0 + potential (a n) (p n) (w n) 0,?_⟩
    rintro _ ⟨x,rfl⟩
    exact (abs_sub _ _).trans (add_le_add (peak_bound hv n x) (peak_bound hw n x))
  have hle (x : X) : f x ≤ D := le_csSup hb (mem_range_self x)
  have hd : 0 < D := by
    by_contra! h
    apply hne
    funext x
    have he := sub_eq_zero.mp (abs_nonpos_iff.mp ((hle x).trans h))
    unfold potential at he
    rw [hv.law n x,hw.law n x] at he
    have hx := response_injective (times_large hv.toWindow n)
      (Real.rpow_pos_of_pos (hv.pos n x) _) (Real.rpow_pos_of_pos (hw.pos n x) _) he
    have hp : 0 < 2-p n := by linarith [(hv.pb n).2]
    exact (Real.rpow_left_inj (hv.pos n x).le (hw.pos n x).le hp.ne').mp hx
  refine ⟨D,hd,?_,?_⟩
  · intro x
    rw [diff_eq hv hw,abs_div,abs_of_pos hd,div_le_iff₀ hd,one_mul]
    exact hle x
  · have hl : 3/4*D < sSup (range f) := show 3/4*D < D by linarith
    obtain ⟨_,⟨x,rfl⟩,hx⟩ := exists_lt_of_lt_csSup (range_nonempty f) hl
    exact ⟨x,by rw [diff_eq hv hw,abs_div,abs_of_pos hd,lt_div_iff₀ hd]; exact hx⟩

lemma dominate (hv : Profiles a p q v) (hw : Profiles a p q w)
    (hm : Envelope p q v m) (hk : Envelope p q w k')
    (hn : ∀ n, NormedPair (a n) (p n) (v n) (w n) (d n)) (n : ℕ) :
    under (fun y => 2*(m y+k' y)) (density (p n) (v n) (w n) (d n)) := by
  have hd : Measurable (density (p n) (v n) (w n) (d n)) :=
    (((hv.cont n).measurable.abs.pow_const (p n)).sub
      ((hw.cont n).measurable.abs.pow_const (p n))).div_const _
  refine ⟨hd.aestronglyMeasurable,?_⟩
  filter_upwards [hm.major n,hk.major n] with y hy hz
  have hb := (hn n).bound y
  rw [diff_law hv hw] at hb
  have he := exp_bounds hv.toWindow n
  have hs := secantBound (times_large hv.toWindow n) he.1 he.2
    (root_pos (hv.pos n y)) (root_pos (hw.pos n y)) hb
  rw [root_pow (hv.pb n).2 (hv.pos n y),root_pow (hv.pb n).2 (hw.pos n y),
      root_deriv (hv.pb n).2 (hv.pos n y),root_deriv (hv.pb n).2 (hw.pos n y)] at hs
  exact (hs.trans (add_le_add hy hz)).trans (le_mul_of_one_le_left
    (add_nonneg (hm.guard.nn y) (hk.guard.nn y)) one_le_two)

end Pair74
