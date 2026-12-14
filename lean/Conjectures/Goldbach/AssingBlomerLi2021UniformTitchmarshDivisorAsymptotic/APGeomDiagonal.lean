import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APGeomGroup
import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APGeomCosets
import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomSeedL2

/-! A narrow vertical window at the second cusp removes the off-diagonal.
Uses the matrix chart and seed bound of Goldbach-Proofs contributors,
#2711, GeomChart, GeomSelfSplit, GeomSeedL2 (Apache-2.0). -/

noncomputable section
namespace TDAP.Geo
open Dwork.Tau.Mean.Geom MeasureTheory
open scoped ComplexConjugate Classical

variable {Y κ : ℝ} {β : Beta} {φ : ℝ → ℂ}

private theorem narrow_y (hn : ∀ t, β t ≠ 0 → |t.2| ≤ κ)
    {w : Point} (hw : seed Y φ β w ≠ 0) : |w.2.1| ≤ κ := by
  unfold seed at hw
  split at hw
  · exact hn _ (right_ne_zero_of_mul hw)
  · contradiction

private theorem narrow_overlap {P : ℕ} (hY : 0 < Y) (hsmall : 128*Y*κ < (P:ℝ))
    (hb : GoodBeta β) (hn : ∀ t, β t ≠ 0 → |t.2| ≤ κ)
    (g : Γ P) (w : Point) (hw : seed Y φ β w ≠ 0)
    (hv : seed Y φ β (act (realSL g.val) w) ≠ 0) : g.val = 1 := by
  let v := act (realSL g.val) w
  obtain ⟨hu,hu',_⟩ := seed_support hY hb hw
  obtain ⟨hv₁,hv₂,_⟩ := seed_support hY hb hv
  have hwu : 0 < w.1 := lt_of_lt_of_le (by positivity) hu
  have hwu' : 0 < v.1 := lt_of_lt_of_le (by positivity) hv₁
  have hmul : w.1 * v.1 ≤ 64*Y := by
    refine (mul_le_mul hu' hv₂ hwu'.le (by positivity)).trans_eq ?_
    nlinarith [Real.sq_sqrt hY.le]
  have hκ : 0 ≤ κ := (abs_nonneg _).trans (narrow_y hn hw)
  have hdelta : |(g.val 1 0:ℝ) / (w.1 * v.1)| ≤ 2*κ := by
    have he : (g.val 1 0:ℝ) / (w.1 * v.1) = w.2.1 - v.2.1 :=
      (sub_sub_cancel w.2.1 _).symm
    rw [he, two_mul]
    exact (abs_sub _ _).trans (add_le_add (narrow_y hn hw) (narrow_y hn hv))
  rw [abs_div, abs_of_pos (mul_pos hwu hwu'), div_le_iff₀ (mul_pos hwu hwu')] at hdelta
  have hc : |(g.val 1 0:ℝ)| < (P:ℝ) := by
    refine lt_of_le_of_lt (hdelta.trans ?_) hsmall
    exact (mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ 2*κ)).trans_eq (by ring)
  have hc' : g.val 1 0 = 0 := by
    by_contra he
    have ha := Int.natAbs_pos.mpr he
    have hd : P ∣ (g.val 1 0).natAbs := by
      simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr (mem_Γ.mp g.property)
    have hx : (P:ℤ) ≤ |g.val 1 0| := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast Nat.le_of_dvd ha hd
    exact hc.not_ge (by exact_mod_cast hx)
  exact plain_overlap hY hY hb hb hc' hw hv

theorem corr_translate (F G : Point → ℂ) (b g : SL) :
    corr F (G ∘ act b) g = corr F G (b*g) := by
  apply integral_congr_ae
  filter_upwards [act_mul_ae b g] with w hw
  simp only [Function.comp_apply,hw]

private theorem corr_conj {G : Point → ℂ} (hG : MatTest G) {b g h : SL}
    (he : b * g = h * b) : corr (G ∘ act b) (G ∘ act b) g = corr G G h := by
  rw [corr_translate, he]
  unfold corr
  rw [← integral_act (hG.integrable_orbital hG h) b]
  apply integral_congr_ae
  filter_upwards [act_mul_ae h b] with w hw
  simp only [Function.comp_apply,hw]

private theorem conj_eq_one {g : SLZ} {b : SL} (he : b * realSL g = realSL 1 * b) :
    g = 1 := by
  rw [map_one,one_mul] at he
  have hm : realSL g = realSL 1 := (mul_left_cancel (he.trans (mul_one b).symm)).trans
    (map_one realSL).symm
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  have h : (g i j:ℝ) = ((1:SLZ) i j:ℝ) := congrArg (fun q : SL => q i j) hm
  exact_mod_cast h

private theorem narrow_corr {P : ℕ} (hY : 0 < Y) (hsmall : 128*Y*κ < (P:ℝ))
    (hb : GoodBeta β) (hn : ∀ t, β t ≠ 0 → |t.2| ≤ κ)
    (g : Γ P) (hg : g.val ≠ 1) : corr (seed Y φ β) (seed Y φ β) (realSL g.val) = 0 := by
  have hz (w : Point) : seed Y φ β w * conj (seed Y φ β (act (realSL g.val) w)) = 0 := by
    by_cases hw : seed Y φ β w = 0
    · exact mul_eq_zero_of_left hw _
    have hv : seed Y φ β (act (realSL g.val) w) = 0 :=
      by_contra fun hv => hg (narrow_overlap hY hsmall hb hn g w hw hv)
    rw [hv,map_zero,mul_zero]
  simp only [corr,hz,integral_zero]

theorem right_diagonal {R s H : ℕ} {A : ZMod H → Prop} {z : ZMod H × ZMod H}
    (hR : 0 < R) (hs : 0 < s) {g : Γ R} (hg : g ∈ cluster s H A z)
    (hY : 0 < Y) (hsmall : 128*Y*κ < ((R*s:ℕ):ℝ)) (hb : GoodBeta β)
    (hn : ∀ t, β t ≠ 0 → |t.2| ≤ κ)
    (hG : MatTest (seed Y φ β)) :
    let G := seed Y φ β ∘ act (τ R * realSL g.val)
    (∑' δ : level (R*s) H, corr G G (realSL δ.val)).re =
      ∫ w, ‖seed Y φ β w‖ ^ 2 ∂μ := by
  dsimp only
  rw [tsum_eq_single (1 : level (R*s) H)]
  · have he : (τ R * realSL g.val) * realSL (1 : level (R*s) H).val =
        1 * (τ R * realSL g.val) := by
      change _ * realSL 1 = _
      rw [map_one,mul_one,one_mul]
    rw [corr_conj hG he]
    simp only [corr,act_one,Complex.mul_conj,Complex.normSq_eq_norm_sq,
      integral_complex_ofReal,Complex.ofReal_re]
  · intro δ hδ
    obtain ⟨h,he⟩ := cluster_conj hR hs hg δ
    rw [corr_conj hG he]
    exact narrow_corr hY hsmall hb hn h (by
      intro hh
      rw [hh] at he
      exact hδ (Subtype.ext (conj_eq_one he)))

end TDAP.Geo
