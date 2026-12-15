import Conjectures.Erdos.P1045.Defs
import Conjectures.Erdos.P1045.Geometry

noncomputable section
open Real Finset
namespace Conjectures.Erdos.P1045.Transfer
open Conjectures.Erdos.P1045.Geometry

def Good (c : ℝ) : Prop := 0 < c ∧ c < π / 2

theorem Good.spos {c : ℝ} (hc : Good c) : 0 < sin c :=
  sin_pos_of_pos_of_lt_pi hc.1 (by linarith [hc.2, pi_pos])

theorem Good.cpos {c : ℝ} (hc : Good c) : 0 < cos c :=
  cos_pos_of_mem_Ioo ⟨by linarith [hc.1, pi_pos], hc.2⟩

theorem Good.mpos {c : ℝ} (hc : Good c) : 0 < M_c c := by
  unfold M_c
  have := hc.cpos
  have := hc.spos
  positivity

def denom (c v : ℝ) : ℝ := 1 - (cos v - cos c) / M_c c

theorem denom_pos {c : ℝ} (hc : Good c) (v : ℝ) : 0 < denom c v := by
  apply sub_pos.mpr
  rw [div_lt_iff₀ hc.mpos, one_mul, M_c, lt_div_iff₀ (by linarith [hc.cpos] : 0 < 9 * cos c)]
  nlinarith [mul_le_mul_of_nonneg_right (cos_le_one v) hc.cpos.le,
    sin_sq_add_cos_sq c, sq_pos_of_pos hc.spos, sq_nonneg (1 - cos c)]

def rawQ (c v : ℝ) : ℝ := M_c c * log (denom c v) - sin c * (v - c)

theorem rawQ_deriv {c : ℝ} (hc : Good c) (v : ℝ) :
    HasDerivAt (rawQ c) (sin v / denom c v - sin c) v := by
  have hd : HasDerivAt (denom c) (sin v / M_c c) v := by
    simpa only [neg_div, neg_neg] using! (((Real.hasDerivAt_cos v).sub_const (cos c)).div_const (M_c c)).const_sub 1
  have he := ((hd.log (denom_pos hc v).ne').const_mul (M_c c)).sub
    (((hasDerivAt_id' v).sub_const c).const_mul (sin c))
  convert he using 1
  · rfl
  have hm := hc.mpos
  have hb := denom_pos hc v
  field_simp

theorem Q_left {c v : ℝ} (hv : v ≤ c) : Q_c c v = rawQ c v := by
  rcases hv.eq_or_lt with he | hl
  · subst v
    simp [Q_c, rawQ, denom]
  · exact ite_eq_left hl

theorem Q_right {c v : ℝ} (hv : c ≤ v) : Q_c c v = 0 := ite_eq_right hv.not_gt

theorem Q_antitone {c : ℝ} (hc : Good c) : AntitoneOn (Q_c c) (Set.Ici 0) := by
  have hraw : AntitoneOn (rawQ c) (Set.Icc 0 c) := by
    have hd : Differentiable ℝ (rawQ c) := fun v => (rawQ_deriv hc v).differentiableAt
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hd.continuous.continuousOn hd.differentiableOn
    intro v hv
    have hv' : v ∈ Set.Icc 0 c := interior_subset hv
    have hcos := cos_le_cos_of_nonneg_of_le_pi hv'.1 (by linarith [hc.2, pi_pos]) hv'.2
    have hdot := cos_le_one (c - v)
    rw [cos_sub] at hdot
    rw [(rawQ_deriv hc v).deriv, sub_nonpos, div_le_iff₀ (denom_pos hc v), denom, M_c]
    have hs := hc.spos
    have hcp := hc.cpos
    field_simp
    nlinarith [sin_sq_add_cos_sq c, mul_le_mul_of_nonneg_left hcos hcp.le]
  intro v hv w hw hvw
  change 0 ≤ v at hv
  change 0 ≤ w at hw
  by_cases hv' : c ≤ v
  · rw [Q_right hv', Q_right (hv'.trans hvw)]
  have hl := le_of_not_ge hv'
  rw [Q_left hl]
  rcases le_total w c with he | he
  · rw [Q_left he]
    exact hraw ⟨hv, hl⟩ ⟨hw, he⟩ hvw
  · rw [Q_right he, ← Q_right (le_refl c), Q_left le_rfl]
    exact hraw ⟨hv, hl⟩ ⟨hc.1.le, le_rfl⟩ hl

theorem Q_nonneg {c v : ℝ} (hc : Good c) (hv : 0 ≤ v) : 0 ≤ Q_c c v := by
  rcases le_total v c with he | he
  · simpa [Q_c] using Q_antitone hc (show v ∈ Set.Ici 0 from hv) (show c ∈ Set.Ici 0 from hc.1.le) he
  · exact (Q_right he).ge

theorem below_minimum {c v x : ℝ} (hc : Good c) (hv : v ≤ c) (hx : 0 < x) :
    D_c c x v + Q_c c v ≤ M_c c * Phi x := by
  have hb := denom_pos hc v
  have hm := hc.mpos
  have hlog := Real.log_le_sub_one_of_pos (mul_pos hx hb)
  rw [Real.log_mul hx.ne' hb.ne'] at hlog
  have hprod : M_c c * (x * denom c v) = M_c c * x - x * (cos v - cos c) := by
    unfold denom
    field_simp
  rw [Q_left hv, rawQ, D_c, Phi]
  linarith [mul_le_mul_of_nonneg_left hlog hm.le]

theorem cos_tangent {c v : ℝ} (hc : Good c) (hv : v ∈ Set.Icc c (π / 2)) :
    D_c c 1 v ≤ 0 := by
  have hd : ∀ t, HasDerivAt (D_c c 1) (-sin t + sin c) t := by
    intro t
    change HasDerivAt (fun u => 1 * (cos u - cos c) + sin c * (u - c)) _ t
    simpa only [one_mul, mul_one] using! ((Real.hasDerivAt_cos t).sub_const (cos c)).add
      (((hasDerivAt_id' t).sub_const c).const_mul (sin c))
  have hf : Differentiable ℝ (D_c c 1) := fun t => (hd t).differentiableAt
  have ha : AntitoneOn (D_c c 1) (Set.Icc c (π / 2)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hf.continuous.continuousOn hf.differentiableOn
    intro t ht
    have hm : t ∈ Set.Icc c (π / 2) := interior_subset ht
    rw [(hd t).deriv]
    linarith [sin_le_sin_of_le_of_le_pi_div_two (by linarith [hc.1, pi_pos]) hm.2 hm.1]
  exact (ha ⟨le_rfl, hc.2.le⟩ hv hv.1).trans_eq (by simp [D_c])

theorem large_price {c v x : ℝ} (hc : Good c) (hv : v ∈ Set.Icc 0 (π / 2)) (hx : 1 ≤ x) :
    D_c c x v + Q_c c v ≤ M_c c * Phi x := by
  rcases le_total v c with he | he
  · exact below_minimum hc he (by linarith)
  rw [Q_right he, add_zero]
  refine le_trans ?_ (mul_nonneg hc.mpos.le (Phi_nonneg (by linarith : 0 < x)))
  have hcos := cos_le_cos_of_nonneg_of_le_pi hc.1.le (by linarith [hv.2, pi_pos]) he
  have ht := cos_tangent hc ⟨he, hv.2⟩
  unfold D_c at *
  nlinarith

theorem penalty_nonneg {c d v : ℝ} (hc : Good c) (hd : d = 0 ∨ Good d) (hv : v ≤ π / 2) :
    0 ≤ sin c / sin d * Q_c d (π / 2 - v) := by
  rcases hd with rfl | hd
  · simp
  exact mul_nonneg (div_nonneg hc.spos.le hd.spos.le) (Q_nonneg hd (sub_nonneg.mpr hv))

theorem corrected_le {c d x v : ℝ} (hc : Good c) (hd : d = 0 ∨ Good d)
    (hx : 0 ≤ x) (hv : v ∈ Set.Icc c (π / 2)) : corrected c d x v ≤ sin c * (π / 2 - c) := by
  have hcos := cos_le_cos_of_nonneg_of_le_pi hc.1.le (by linarith [hv.2, pi_pos]) hv.1
  rw [corrected, D_c]
  linarith [penalty_nonneg hc hd hv.2, mul_nonpos_of_nonneg_of_nonpos hx (sub_nonpos.mpr hcos),
    mul_le_mul_of_nonneg_left hv.2 hc.spos.le]

theorem corrected_le_F {c d x v : ℝ} (hc : Good c) (hd : d = 0 ∨ Good d)
    (hx : 0 ≤ x) (hv : v ∈ Set.Icc c (π / 2)) : corrected c d x v ≤ F_cd c d x := by
  apply le_csSup _ (Set.mem_image_of_mem _ hv)
  exact ⟨_, Set.forall_mem_image.mpr fun _ hw => corrected_le hc hd hx hw⟩

theorem F_le {c d x M : ℝ} (hc : Good c)
    (h : ∀ v ∈ Set.Icc c (π / 2), corrected c d x v ≤ M) : F_cd c d x ≤ M :=
  csSup_le ((Set.nonempty_Icc.mpr hc.2.le).image _) (Set.forall_mem_image.mpr h)

theorem F_nonneg {c d x : ℝ} (hc : Good c) (hd : d = 0 ∨ Good d) (hcd : c + d ≤ π / 2)
    (hx : 0 ≤ x) : 0 ≤ F_cd c d x := by
  have h := corrected_le_F hc hd hx (show c ∈ Set.Icc c (π / 2) from ⟨le_rfl, hc.2.le⟩)
  simpa [corrected, D_c, Q_right (by linarith : d ≤ π / 2 - c)] using h

theorem price_bounds {c d x : ℝ} (hc : Good c) (hd : d = 0 ∨ Good d) (hcd : c + d ≤ π / 2)
    (hx : 0 ≤ x) : 0 ≤ F_cd c d x ∧ F_cd c d x ≤ F_cd c 0 x ∧
      F_cd c 0 x ≤ sin c * (π / 2 - c) := by
  refine ⟨F_nonneg hc hd hcd hx, F_le hc ?_, F_le hc fun _ hv => corrected_le hc (.inl rfl) hx hv⟩
  intro v hv
  have h := corrected_le_F hc (Or.inl rfl) hx hv
  rw [corrected_free] at h
  exact (sub_le_self _ (penalty_nonneg hc hd hv.2)).trans h

theorem F_one {c d : ℝ} (hc : Good c) (hd : d = 0 ∨ Good d) (hcd : c + d ≤ π / 2) :
    F_cd c d 1 = 0 := by
  refine le_antisymm (F_le hc ?_) (F_nonneg hc hd hcd zero_le_one)
  intro v hv
  exact (sub_le_self _ (penalty_nonneg hc hd hv.2)).trans (cos_tangent hc hv)

theorem F_antitone {c d : ℝ} (hc : Good c) (hd : d = 0 ∨ Good d) :
    AntitoneOn (F_cd c d) (Set.Ici 0) := by
  intro x hx y _ hxy
  refine F_le hc fun v hv => le_trans ?_ (corrected_le_F hc hd hx hv)
  have hcos := cos_le_cos_of_nonneg_of_le_pi hc.1.le (by linarith [hv.2, pi_pos]) hv.1
  unfold corrected D_c
  nlinarith

theorem F_convex {c d : ℝ} (hc : Good c) (hd : d = 0 ∨ Good d) :
    ConvexOn ℝ (Set.Ici 0) (F_cd c d) := by
  refine ⟨convex_Ici _, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  refine F_le hc fun v hv => ?_
  calc
    _ = a * corrected c d x v + b * corrected c d y v := by
      unfold corrected D_c
      linear_combination -(sin c * (v - c) - sin c / sin d * Q_c d (π / 2 - v)) * hab
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (corrected_le_F hc hd hx hv) ha)
      (mul_le_mul_of_nonneg_left (corrected_le_F hc hd hy hv) hb)

theorem small_price {c d v x : ℝ} (hc : Good c) (hd : d = 0 ∨ Good d) (hcd : c + d ≤ π / 2)
    (hv : v ∈ Set.Icc 0 (π / 2)) (hx : x ∈ Set.Ioo 0 1) :
    D_c c x v + Q_c c v - sin c / sin d * Q_c d (π / 2 - v) ≤ F_cd c d x := by
  rcases le_total c v with he | he
  · rw [Q_right he, add_zero]
    exact corrected_le_F hc hd hx.1.le ⟨he, hv.2⟩
  have hm := below_minimum hc he zero_lt_one
  rw [show Phi 1 = 0 by simp [Phi], mul_zero] at hm
  have hcos := cos_le_cos_of_nonneg_of_le_pi hv.1 (by linarith [hc.2, pi_pos]) he
  refine le_trans ?_ (F_nonneg hc hd hcd hx.1.le)
  unfold D_c at *
  linarith [mul_le_mul_of_nonneg_right hx.2.le (sub_nonneg.mpr hcos), penalty_nonneg hc hd hv.2]

theorem paired_compensation {c d v w : ℝ} (hc : Good c) (hd : Good d) (hv : 0 ≤ v)
    (hw : 0 ≤ w) (hvw : v + w ≤ π / 2) (x y : ℝ) :
    sin d * D_c c x v + sin c * D_c d y w ≤
      sin d * (corrected c d x v + Q_c c v) + sin c * (corrected d c y w + Q_c d w) := by
  have hv' : v ≤ π / 2 - w := by linarith
  have hw' : w ≤ π / 2 - v := by linarith
  have hleft := Q_antitone hc (show v ∈ Set.Ici 0 from hv) (hv.trans hv') hv'
  have hright := Q_antitone hd (show w ∈ Set.Ici 0 from hw) (hw.trans hw') hw'
  have hs := hc.spos
  have ht := hd.spos
  unfold corrected
  rw [mul_add, mul_add (sin c), mul_sub, mul_sub (sin c), ← mul_assoc (sin d) (_ / _),
    ← mul_assoc (sin c) (_ / _), mul_div_cancel₀ _ ht.ne', mul_div_cancel₀ _ hs.ne']
  linarith [mul_le_mul_of_nonneg_left hleft ht.le, mul_le_mul_of_nonneg_left hright hs.le]

theorem good_angle {n m k : ℕ} (hn : n = 2 * m + 1) (hk : k ∈ Icc 1 m) : Good (angle n k) := by
  obtain ⟨hk1, hkm⟩ := mem_Icc.mp hk
  have hp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlt : 2 * (k : ℝ) < n := by exact_mod_cast (show 2 * k < n by omega)
  constructor
  · unfold angle
    positivity
  rw [angle, div_lt_iff₀ hp]
  linarith [mul_lt_mul_of_pos_right hlt pi_pos]

def price (c d x : ℝ) : ℝ := if x < 1 then F_cd c d x else M_c c * Phi x

theorem price_majorant {c d x v : ℝ} (hc : Good c) (hd : Good d) (hcd : c + d ≤ π / 2)
    (hx : 0 < x) (hv : v ∈ Set.Icc 0 (π / 2)) : corrected c d x v + Q_c c v ≤ price c d x := by
  unfold price corrected
  split
  next h => linarith [small_price hc (Or.inr hd) hcd hv (show x ∈ Set.Ioo 0 1 from ⟨hx, h⟩)]
  next h => linarith [large_price hc hv (le_of_not_gt h), penalty_nonneg hc (Or.inr hd) hv.2]

theorem row_price {n m : ℕ} {H : ℕ → ℕ → ℝ} {lam : ℝ} (hn : n = 2 * m + 1)
    (hcrit : RowCriterion n H lam) {b : ℕ} (hb : b ∈ Ico 1 m) {x : ℝ} (hx : 0 < x) :
    (∑ l ∈ Icc 1 m, H b l * price (angle n l) (angle n b) x) ≤ Phi x := by
  have hh := hcrit.2.2
  rw [show (n - 1) / 2 = m by omega] at hh
  obtain ⟨hM, hF⟩ := hh b hb
  have hle := mul_le_mul_of_nonneg_right hcrit.2.1 (Phi_nonneg hx)
  rw [one_mul] at hle
  by_cases h : x < 1
  · simpa only [price, ite_eq_left h] using (hF x ⟨hx,h⟩).trans hle
  · simpa only [price, ite_eq_right h, ← mul_assoc, ← sum_mul] using
      (mul_le_mul_of_nonneg_right hM (Phi_nonneg hx)).trans hle

theorem sum_cuts {n m : ℕ} {p : ℕ → ℕ → ℝ} (hp : SymmetricSplittingLaw n m p) (f : ℕ → ℝ) :
    (∑ b ∈ Icc 1 m, ∑ l ∈ Icc 1 m, f (b + l) * p b l) = ∑ k ∈ Icc 2 m, f k := by
  let pairs := (Icc 1 m) ×ˢ (Icc 1 m)
  calc
    _ = ∑ bl ∈ pairs, f (bl.1 + bl.2) * p bl.1 bl.2 := by
      unfold pairs
      rw [sum_product]
    _ = ∑ bl ∈ pairs, ∑ k ∈ Icc 2 m, if bl.1 + bl.2 = k then f k * p bl.1 bl.2 else 0 := by
      refine sum_congr rfl fun bl hbl => ?_
      by_cases h : p bl.1 bl.2 = 0
      · simp [h]
      obtain ⟨hb, hl, hk⟩ := hp.2.2.2.1 _ _ h
      simp [show 2 ≤ bl.1 + bl.2 by omega, hk]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun k hk => ?_
      rw [← sum_filter]
      calc
        _ = ∑ b ∈ Ico 1 k, f k * p b (k - b) := by
          refine sum_bij (fun bl _ => bl.1) ?_ ?_ ?_ ?_
          · intro bl hbl
            simp only [pairs, mem_filter, mem_product, mem_Icc, mem_Ico] at *
            omega
          · intro bl hbl cl hcl he
            simp only [mem_filter] at hbl hcl
            exact Prod.ext he (by omega)
          · intro b hb
            refine ⟨(b, k - b), ?_, rfl⟩
            simp only [pairs, mem_filter, mem_product, mem_Icc, mem_Ico] at *
            omega
          · intro bl hbl
            have he := (mem_filter.mp hbl).2
            rw [show k - bl.1 = bl.2 by omega]
        _ = f k := by rw [← mul_sum, hp.2.2.2.2 k hk, mul_one]

theorem dual_sum {n m : ℕ} {p H : ℕ → ℕ → ℝ} (hm : 1 ≤ m)
    (hp : SymmetricSplittingLaw n m p) (hH : RowMasses n m p H)
    (Y : ℕ → ℝ) (E : ℕ → ℕ → ℝ) (hy : Y 1 = 0)
    (hpair : ∀ b l, 1 ≤ b → 1 ≤ l → b + l ≤ m →
      sin (angle n (b + l)) * Y (b + l) ≤
        sin (angle n b) * (cos (angle n l) * Y b + E b l) +
        sin (angle n l) * (cos (angle n b) * Y l + E l b)) :
    ∑ b ∈ Icc 1 m, Y b ≤ ∑ b ∈ Icc 1 m, ∑ l ∈ Icc 1 m, H b l * E b l := by
  obtain ⟨r, hr, heq, hmass⟩ := hH
  let T := fun b l => H b l * (cos (angle n l) * Y b + E b l)
  have hpw : ∀ b l, 2 * (r (b+l) * Y (b+l) * p b l) ≤ T b l + T l b := by
    intro b l
    dsimp only [T]
    rw [hmass, hmass, add_comm l b, hp.2.2.1 l b]
    by_cases hz : p b l = 0
    · simp [hz]
    obtain ⟨hb, hl, hk⟩ := hp.2.2.2.1 b l hz
    have hmem : b + l ∈ Icc 1 m := mem_Icc.mpr ⟨by omega,hk⟩
    have hs := (good_angle hp.1 hmem).spos
    have hm' := mul_le_mul_of_nonneg_left (hpair b l hb hl hk)
      (show 0 ≤ 2 * (r (b+l) / sin (angle n (b+l))) * p b l from
        mul_nonneg (mul_nonneg (by norm_num) (div_nonneg (hr _ hmem).le hs.le)) (hp.2.1 _ _))
    field_simp at hm' ⊢
    linarith
  have hs := sum_le_sum (s := Icc 1 m) fun b _ => sum_le_sum (s := Icc 1 m) fun l _ => hpw b l
  simp only [← mul_sum, sum_add_distrib] at hs
  rw [sum_cuts hp (fun k => r k * Y k), sum_comm (f := fun b l => T l b)] at hs
  have he : (∑ b ∈ Icc 1 m, ∑ l ∈ Icc 1 m, T b l) =
      (∑ b ∈ Icc 1 m, r b * Y b) - (∑ b ∈ Icc 1 m, Y b) +
      ∑ b ∈ Icc 1 m, ∑ l ∈ Icc 1 m, H b l * E b l := by
    rw [← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun b hb => ?_
    rw [heq _ hb, add_mul, one_mul, add_sub_cancel_left, sum_mul, ← sum_add_distrib]
    exact sum_congr rfl fun l _ => by dsimp [T]; ring
  have he' : (∑ b ∈ Icc 1 m, r b * Y b) = ∑ k ∈ Icc 2 m, r k * Y k := by
    rw [show Icc 1 m = insert 1 (Icc 2 m) by ext k; simp only [mem_insert, mem_Icc]; omega,
        sum_insert (by simp), hy, mul_zero, zero_add]
  linarith

def excess {n : ℕ} (X : ℕ → Fin n → ℝ) (b : ℕ) : ℝ := ∑ ii, (X b ii - 1)

def expense {n : ℕ} (X : ℕ → Fin n → ℝ) (b l : ℕ) : ℝ :=
  ∑ ii, price (angle n l) (angle n b) (X b ii)

theorem dual_logs {n m : ℕ} {p H : ℕ → ℕ → ℝ} {lam : ℝ} (hm : 1 ≤ m)
    (hp : SymmetricSplittingLaw n m p) (hH : RowMasses n m p H)
    (hcrit : RowCriterion n H lam) (X : ℕ → Fin n → ℝ)
    (hx : ∀ b ∈ Icc 1 m, ∀ ii, 0 < X b ii) (hside : excess X 1 = 0)
    (hpair : ∀ b l, 1 ≤ b → 1 ≤ l → b + l ≤ m →
      sin (angle n (b + l)) * excess X (b + l) ≤
        sin (angle n b) * (cos (angle n l) * excess X b + expense X b l) +
        sin (angle n l) * (cos (angle n b) * excess X l + expense X l b)) :
    (∑ b ∈ Icc 1 m, ∑ ii, log (X b ii)) ≤ 0 := by
  have hrow : ∀ b ∈ Icc 1 m, (∑ l ∈ Icc 1 m, H b l * expense X b l) ≤ ∑ ii, Phi (X b ii) := by
    intro b hb
    simp only [expense, mul_sum]
    rw [sum_comm]
    apply sum_le_sum
    intro ii _
    by_cases hbm : b < m
    · exact row_price hp.1 hcrit (mem_Ico.mpr ⟨(mem_Icc.mp hb).1,hbm⟩) (hx _ hb ii)
    · have hz : ∀ l, H b l = 0 := by
        intro l
        by_contra he
        obtain ⟨_,hl,hbl⟩ := row_support hp hH he
        omega
      simpa [hz] using Phi_nonneg (hx _ hb ii)
  have ht := (dual_sum hm hp hH _ _ hside hpair).trans (sum_le_sum hrow)
  simp only [Phi, sum_sub_distrib, excess] at ht
  linarith

theorem split_transfer {n : ℕ} (X : ℕ → Fin n → ℝ) (b l : ℕ)
    (hc : Good (angle n l)) (hd : Good (angle n b)) (hcd : angle n l + angle n b ≤ π / 2)
    (hx : ∀ ii, 0 < X b ii) (hy : ∀ ii, 0 < X l ii) (perm : Equiv.Perm (Fin n))
    (v w : Fin n → ℝ) (hv : ∀ ii, 0 ≤ v ii) (hw : ∀ ii, 0 ≤ w ii)
    (hvw : ∀ ii, v ii + w ii ≤ π / 2) (hvs : ∑ ii, (v ii - angle n l) = 0)
    (hws : ∑ ii, (w ii - angle n b) = 0)
    (hproj : sin (angle n (b+l)) * (∑ ii, X (b+l) ii) ≤
      ∑ ii, (sin (angle n b) * (X b ii * cos (v ii)) +
        sin (angle n l) * (X l (perm ii) * cos (w ii)))) :
    sin (angle n (b+l)) * excess X (b+l) ≤
      sin (angle n b) * (cos (angle n l) * excess X b + expense X b l) +
      sin (angle n l) * (cos (angle n b) * excess X l + expense X l b) := by
  let c := angle n l
  let d := angle n b
  have point : ∀ ii, sin d * D_c c (X b ii) (v ii) + sin c * D_c d (X l (perm ii)) (w ii) ≤
      sin d * price c d (X b ii) + sin c * price d c (X l (perm ii)) := by
    intro ii
    refine (paired_compensation hc hd (hv ii) (hw ii) (hvw ii) _ _).trans ?_
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left (price_majorant hc hd hcd (hx ii)
        ⟨hv ii, by linarith [hw ii, hvw ii]⟩) hd.spos.le
    · exact mul_le_mul_of_nonneg_left (price_majorant hd hc (by linarith) (hy _)
        ⟨hw ii, by linarith [hv ii, hvw ii]⟩) hc.spos.le
  have hsum := sum_le_sum (s := univ) (fun ii _ => point ii)
  have hsin : sin (angle n (b+l)) = sin d * cos c + sin c * cos d := by
    rw [show angle n (b+l) = d + c by dsimp [c,d,angle]; push_cast; ring, sin_add]
    ring
  have hperm : ∑ ii, X l (perm ii) = ∑ ii, X l ii := Equiv.sum_comp perm (X l)
  have hprice : ∑ ii, price d c (X l (perm ii)) = ∑ ii, price d c (X l ii) :=
    Equiv.sum_comp perm (fun ii => price d c (X l ii))
  simp only [D_c, mul_sub, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul] at hsum
  simp only [sum_add_distrib, ← mul_sum, hsin] at hproj
  rw [hsin]
  simp only [excess, expense, sum_sub_distrib] at *
  dsimp only [c,d] at *
  rw [hperm, hprice, sub_eq_zero.mp hvs, sub_eq_zero.mp hws] at hsum
  linarith

theorem sine_denom {d : ℝ} (hd : Good d) (t : ℝ) :
    sin d * denom d t = sin d / 10 + 9 / 10 * ((1 - cos d * cos t) / sin d) := by
  have hs := hd.spos
  have hc := hd.cpos
  unfold denom M_c
  field_simp
  nlinarith [sin_sq_add_cos_sq d]

theorem sine_denom_mono {d e t : ℝ} (hd : Good d) (he : Good e) (hde : d ≤ e)
    (ht : t ∈ Set.Icc 0 d) : sin d * denom d t ≤ sin e * denom e t := by
  have hs := sin_le_sin_of_le_of_le_pi_div_two (by linarith [hd.1, pi_pos]) he.2.le hde
  rw [sine_denom hd, sine_denom he]
  have hcos := cos_le_cos_of_nonneg_of_le_pi ht.1 (by linarith [hd.2,pi_pos]) ht.2
  have hdelta := sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hde)
    (by linarith [he.2,hd.1,pi_pos])
  have hkey : sin e - sin d ≤ cos t * sin (e-d) := by
    have heq := sin_add d (e-d)
    rw [add_sub_cancel] at heq
    linarith [mul_le_mul_of_nonneg_left (cos_le_one (e-d)) hd.spos.le,
      mul_le_mul_of_nonneg_right hcos hdelta]
  have hb : (1 - cos d * cos t) / sin d ≤ (1 - cos e * cos t) / sin e := by
    rw [div_le_div_iff₀ hd.spos he.spos]
    rw [sin_sub] at hkey
    linarith
  linarith

theorem Q_ratio {d e w : ℝ} (hd : Good d) (he : Good e) (hde : d ≤ e) (hw : 0 ≤ w) :
    Q_c d w / sin d ≤ Q_c e w / sin e := by
  rcases le_total d w with hl | hl
  · rw [Q_right hl, zero_div]
    exact div_nonneg (Q_nonneg he hw) he.spos.le
  let f := fun t => rawQ d t / sin d - rawQ e t / sin e
  have hdiff : ∀ t, HasDerivAt f ((sin t / denom d t - sin d) / sin d -
      (sin t / denom e t - sin e) / sin e) t := by
    intro t
    exact ((rawQ_deriv hd t).div_const (sin d)).sub ((rawQ_deriv he t).div_const (sin e))
  have hdf : Differentiable ℝ f := fun t => (hdiff t).differentiableAt
  have hmon : MonotoneOn f (Set.Icc 0 d) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hdf.continuous.continuousOn hdf.differentiableOn
    intro t ht
    have ht' : t ∈ Set.Icc 0 d := interior_subset ht
    have htpos := sin_nonneg_of_nonneg_of_le_pi ht'.1 (by linarith [ht'.2,hd.2,pi_pos])
    rw [(hdiff t).deriv, sub_nonneg, sub_div, sub_div, div_self he.spos.ne', div_self hd.spos.ne',
      div_div, div_div, mul_comm (denom e t), mul_comm (denom d t)]
    exact sub_le_sub (div_le_div_of_nonneg_left htpos
      (mul_pos hd.spos (denom_pos hd t)) (sine_denom_mono hd he hde ht')) le_rfl
  have hbound := hmon ⟨hw,hl⟩ ⟨hd.1.le,le_rfl⟩ hl
  dsimp only [f] at hbound
  rw [← Q_left hl, ← Q_left (hl.trans hde), ← Q_left (le_refl d), ← Q_left hde,
    Q_right (le_refl d), zero_div] at hbound
  linarith [div_nonneg (Q_nonneg he hd.1.le) he.spos.le]

theorem F_parameter {c d e x : ℝ} (hc : Good c) (he : Good e) (hd : d = 0 ∨ Good d)
    (hde : d ≤ e) (hx : 0 ≤ x) : F_cd c e x ≤ F_cd c d x := by
  refine F_le hc fun v hv => le_trans ?_ (corrected_le_F hc hd hx hv)
  unfold corrected
  apply sub_le_sub_left
  rcases hd with rfl | hd
  · simpa using penalty_nonneg hc (.inr he) hv.2
  · have hr := Q_ratio hd he hde (sub_nonneg.mpr hv.2)
    simpa only [div_mul_eq_mul_div, mul_div_assoc] using mul_le_mul_of_nonneg_left hr hc.spos.le

def projection (t : ℝ) (z : ℂ) : ℝ := cos t * z.re + sin t * z.im

theorem projection_le (t : ℝ) (z : ℂ) : projection t z ≤ ‖z‖ := by
  have he : projection t z ^ 2 + (sin t * z.re - cos t * z.im) ^ 2 = ‖z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    unfold projection
    linear_combination (z.re^2 + z.im^2) * sin_sq_add_cos_sq t
  nlinarith [norm_nonneg z, sq_nonneg (sin t * z.re - cos t * z.im)]

theorem projection_pair (t a : ℝ) (z : ℂ) (ha : 0 ≤ cos a) :
    projection t z + projection (t + 2*a) z ≤ 2 * (‖z‖ * cos a) := by
  have he : projection t z + projection (t+2*a) z = 2 * (projection (t+a) z * cos a) := by
    conv_lhs => lhs; rw [show t = (t+a)-a by ring]
    rw [show t+2*a = (t+a)+a by ring]
    unfold projection
    rw [cos_sub, cos_add (t+a), sin_sub, sin_add (t+a)]
    ring
  rw [he]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (projection_le _ _) ha) (by norm_num)

set_option maxHeartbeats 650000 in
theorem paired_projection {n : ℕ} (A B parent : Fin n → ℂ) (t v w : Fin n → ℝ)
    (left right : Equiv.Perm (Fin n))
    (h1 : ∀ i, parent i = A i + B i)
    (h2 : ∀ i, parent i = A (left.symm i) + B (right.symm i))
    (ht : ∀ i, projection (t i) (parent i) = ‖parent i‖)
    (hl : ∀ i, projection (t (left i)) (A i) = projection (t i - 2*v i) (A i))
    (hr : ∀ i, projection (t (right i)) (B i) = projection (t i + 2*w i) (B i))
    (hv : ∀ i, 0 ≤ cos (v i)) (hw : ∀ i, 0 ≤ cos (w i)) :
    ∑ i, ‖parent i‖ ≤ ∑ i, ‖A i‖ * cos (v i) + ∑ i, ‖B i‖ * cos (w i) := by
  have hlin : ∀ t x y, projection t (x+y) = projection t x + projection t y := by
    intros
    simp only [projection, Complex.add_re, Complex.add_im]
    ring
  have hone : (∑ i, ‖parent i‖) = ∑ i, projection (t i) (A i) + ∑ i, projection (t i) (B i) := by
    simp only [← ht]
    simp only [h1,hlin,sum_add_distrib]
  have htwo : (∑ i, ‖parent i‖) = ∑ i, projection (t (left i)) (A i) +
      ∑ i, projection (t (right i)) (B i) := by
    simp only [← ht]
    simp only [h2,hlin,sum_add_distrib]
    apply congrArg₂ (fun a b : ℝ => a + b)
    · simpa using (Equiv.sum_comp left (fun i => projection (t i) (A (left.symm i)))).symm
    · simpa using (Equiv.sum_comp right (fun i => projection (t i) (B (right.symm i)))).symm
  have hla := sum_le_sum (s := univ) fun i _ => projection_pair (t i) (-v i) (A i)
    (by rw [cos_neg]; exact hv i)
  have hra := sum_le_sum (s := univ) fun i _ => projection_pair (t i) (w i) (B i) (hw i)
  simp only [mul_neg, ← sub_eq_add_neg, cos_neg, sum_add_distrib, ← mul_sum] at hla hra
  simp only [hl,hr] at htwo
  linarith

theorem lift_sum {n : ℕ} (B : ℕ → ℝ) (ht : ∀ i, B (i+n) = B i + 2*π) (r : ℕ) :
    ∑ i ∈ range n, (B (i+r) - B i) / 2 = r * π := by
  have hh := sum_range_add B n r
  have hj := sum_range_add B r n
  rw [add_comm r n] at hj
  have he : ∑ i ∈ range r, B (n+i) = (∑ i ∈ range r, B i) + r * (2*π) := by
    simp only [add_comm n, ht, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  rw [← sum_div, sum_sub_distrib]
  simp only [add_comm _ r]
  linarith

theorem lift_angles {n b l : ℕ} (B : ℕ → ℝ) (ht : ∀ i, B (i+n) = B i + 2*π)
    (hb : 0 < b) (hl : 0 < l) (hshort : ∀ i r, 0 < r → r ≤ b+l →
      0 < B (i+r) - B i ∧ B (i+r) - B i < π) :
    let v := fun i => (B (i+l) - B i) / 2
    let w := fun i => (B (i+l+b) - B (i+l)) / 2
    (∀ i, 0 < v i ∧ 0 < w i ∧ v i + w i < π / 2) ∧
    (∑ i ∈ range n, v i) = l * π ∧ (∑ i ∈ range n, w i) = b * π := by
  intro v w
  refine ⟨?_, lift_sum B ht l, ?_⟩
  · intro i
    have hs := hshort i (l+b) (by omega) (by omega)
    rw [← add_assoc] at hs
    dsimp [v,w]
    exact ⟨half_pos (hshort i l hl (by omega)).1, half_pos (hshort (i+l) b hb (by omega)).1,
      by linarith [hs.2]⟩
  · have he := lift_sum (n := n) (fun i => B (i+l)) (fun i => by rw [add_right_comm,ht]) b
    exact (sum_congr rfl fun i _ => by dsimp [w]; rw [add_right_comm i l b]).trans he

def Direction (u : ℂ) (t : ℝ) : Prop := ‖u‖ * cos t = u.re ∧ ‖u‖ * sin t = u.im

theorem direction_arg (u : ℂ) : Direction u u.arg :=
  ⟨Complex.norm_mul_cos_arg u, Complex.norm_mul_sin_arg u⟩

theorem Direction.full {u : ℂ} {t : ℝ} (h : Direction u t) (m : ℕ) :
    Direction u (t + m * (2*π)) := by
  unfold Direction
  rw [sin_add_nat_mul_two_pi,cos_add_nat_mul_two_pi]
  exact h

theorem Direction.opposite {u : ℂ} {t : ℝ} (h : Direction u t) : Direction (-u) (t+π) := by
  simp only [Direction,norm_neg,cos_add_pi,sin_add_pi,Complex.neg_re,Complex.neg_im,mul_neg,h.1,h.2]
  exact ⟨trivial,trivial⟩

theorem Direction.project {u : ℂ} {t : ℝ} (h : Direction u t) : projection t u = ‖u‖ := by
  unfold projection
  rw [← h.1,← h.2]
  linear_combination ‖u‖ * sin_sq_add_cos_sq t

theorem Direction.same {u : ℂ} {t s : ℝ} (h : Direction u t) (g : Direction u s)
    (hu : u ≠ 0) (z : ℂ) : projection t z = projection s z := by
  have hc := mul_left_cancel₀ (norm_ne_zero_iff.mpr hu) (h.1.trans g.1.symm)
  have hs := mul_left_cancel₀ (norm_ne_zero_iff.mpr hu) (h.2.trans g.2.symm)
  rw [projection,projection,hc,hs]

theorem sine_window {x : ℝ} (hs : 0 < sin x) (hl : -π ≤ x) (hr : x ≤ 2*π) :
    0 < x ∧ x < π := by
  constructor
  · exact lt_of_not_ge fun he => hs.not_ge (sin_nonpos_of_nonpos_of_neg_pi_le he hl)
  · by_contra! he
    have h := sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr he) (by linarith : x-π ≤ π)
    rw [sin_sub_pi] at h
    linarith

theorem angle_window {u v : ℂ} {t s : ℝ} (hu : Direction u t) (hv : Direction v s)
    (hcross : 0 < (star u * v).im) (hl : -π ≤ s-t) (hr : s-t ≤ 2*π) :
    0 < s-t ∧ s-t < π := by
  apply sine_window _ hl hr
  have he : (star u * v).im = (‖u‖*‖v‖)*sin (s-t) := by
    simp only [sin_sub, Complex.mul_im, Complex.star_def, Complex.conj_re,Complex.conj_im]
    rw [← hu.1,← hu.2,← hv.1,← hv.2]
    ring
  rw [he] at hcross
  exact pos_of_mul_pos_right hcross (by positivity)

theorem angle_above {u v : ℂ} {t : ℝ} (hu : Direction u t) (hcross : 0 < (star u * v).im) :
    ∃ s, Direction v s ∧ t < s ∧ s < t+π := by
  have hne : u ≠ 0 := by intro he; simp [he] at hcross
  let δ := (star u * v).arg
  have hd : Direction (star u * v) δ := direction_arg _
  have hs : 0 < sin δ := pos_of_mul_pos_right (hd.2.trans_gt hcross) (norm_nonneg _)
  have hw := sine_window hs (Complex.neg_pi_lt_arg _).le
    ((Complex.arg_le_pi _).trans (by linarith [pi_pos]))
  refine ⟨t+δ,?_,by linarith,by linarith⟩
  obtain ⟨hcos,hsin⟩ := hd
  rw [norm_mul,norm_star] at hcos hsin
  simp only [Complex.mul_re,Complex.mul_im,Complex.star_def,Complex.conj_im,Complex.conj_re] at hcos hsin
  rw [← hu.1,← hu.2] at hcos hsin
  have hnr := norm_ne_zero_iff.mpr hne
  have he : ‖v‖*cos δ = cos t*v.re + sin t*v.im := by
    apply mul_left_cancel₀ hnr
    linarith
  have hf : ‖v‖*sin δ = cos t*v.im - sin t*v.re := by
    apply mul_left_cancel₀ hnr
    linarith
  unfold Direction
  rw [cos_add,sin_add]
  constructor
  · linear_combination cos t * he - sin t * hf + v.re * sin_sq_add_cos_sq t
  · linear_combination sin t * he + cos t * hf + v.im * sin_sq_add_cos_sq t

def chord {n : ℕ} [NeZero n] (z : Fin n → ℂ) (k i : ℕ) : ℂ := z (slot n (i+k)) - z (slot n i)

theorem chord_period {n : ℕ} [NeZero n] (z : Fin n → ℂ) (k i : ℕ) :
    chord z k (i+n) = chord z k i := by
  simp only [chord,slot_add,slot_self,add_zero]

theorem turn_at {n : ℕ} [NeZero n] {z : Fin n → ℂ} (h : StrictlyConvexPosPolygon n z)
    (i : ℕ) {a b : ℕ} (ha : 0 < a) (hab : a < b) (hb : b < n) :
    0 < orient (z (slot n i)) (z (slot n (i+a))) (z (slot n (i+b))) := by
  have h1 : (0 : Fin n) < slot n a := by rw [Fin.lt_def,Fin.val_zero,slot_val (by omega)]; exact ha
  have h2 : slot n a < slot n b := by rw [Fin.lt_def,slot_val (by omega),slot_val hb]; exact hab
  simpa only [zero_add,slot_add,add_comm (slot n i)] using orient_add h (slot n i) h1 h2

theorem chord_cross {n : ℕ} [NeZero n] {z : Fin n → ℂ} (h : StrictlyConvexPosPolygon n z)
    {k r : ℕ} (hk : 2*k < n) (hr : 0 < r) (hrk : r ≤ k) (i : ℕ) :
    0 < (star (chord z k i) * chord z k (i+r)).im := by
  have h1 := turn_at h i (show 0 < k by omega) (show k < r+k by omega) (by omega)
  have h2 : 0 ≤ orient (z (slot n i)) (z (slot n (i+r))) (z (slot n (i+k))) := by
    rcases hrk.eq_or_lt with he|he
    · rw [he,orient_eq]; exact le_of_eq (by ring)
    · exact (turn_at h i hr he (by omega)).le
  unfold chord
  rw [add_assoc]
  convert add_pos_of_pos_of_nonneg h1 h2 using 1
  simp [orient]
  ring

theorem chord_ne {n : ℕ} [NeZero n] {z : Fin n → ℂ} (h : StrictlyConvexPosPolygon n z)
    {k : ℕ} (hk : 2*k < n) (hp : 0 < k) (i : ℕ) : chord z k i ≠ 0 := by
  intro he
  have hh := chord_cross h hk hp le_rfl i
  simp [he] at hh

def extendTurn (n : ℕ) (s : ℕ → ℝ) (i : ℕ) : ℝ :=
  s (Nat.mod i n) + (↑(i/n) : ℝ) * (2*π)

theorem extend_period {n : ℕ} [NeZero n] (s : ℕ → ℝ) (i : ℕ) :
    extendTurn n s (i+n) = extendTurn n s i + 2*π := by
  simp only [extendTurn, show Nat.mod (i+n) n = Nat.mod i n from Nat.add_mod_right _ _,
    Nat.add_div_right _ (NeZero.pos n)]
  push_cast
  ring

theorem extend_small {n : ℕ} (s : ℕ → ℝ) {i : ℕ} (hi : i < n) : extendTurn n s i = s i := by
  simp [extendTurn,Nat.div_eq_of_lt hi,show Nat.mod i n = i from Nat.mod_eq_of_lt hi]

theorem chord_mod {n : ℕ} [NeZero n] (z : Fin n → ℂ) (k i : ℕ) :
    chord z k (Nat.mod i n) = chord z k i := by
  have hs : slot n (Nat.mod i n) = slot n i := Fin.ext (Nat.mod_mod _ _)
  simp only [chord,slot_add,hs]

theorem extend_direction {n : ℕ} [NeZero n] (z : Fin n → ℂ) (k : ℕ) (s : ℕ → ℝ)
    (h : ∀ i < n, Direction (chord z k i) (s i)) (i : ℕ) :
    Direction (chord z k i) (extendTurn n s i) := by
  have hh := (h (Nat.mod i n) (Nat.mod_lt _ (NeZero.pos n))).full (i/n)
  rw [chord_mod] at hh
  exact hh

theorem side_lift {n : ℕ} [NeZero n] {z : Fin n → ℂ} (hz : StrictlyConvexPosPolygon n z) :
    ∃ S : ℕ → ℝ, (∀ i, S (i+n) = S i + 2*π) ∧ (∀ i, Direction (chord z 1 i) (S i)) ∧
      ∀ i, 0 < S (i+1) - S i ∧ S (i+1) - S i < π := by
  have hn := hz.1
  let base := (chord z 1 0).arg
  have ray : ∀ i : ℕ, ∃ t, base ≤ t ∧ t < base + π ∧
      (0 < i → i < n → Direction (chord z i 0) t) := by
    intro i
    by_cases hi : 1 < i ∧ i < n
    · have hc := turn_at hz 0 (show 0 < 1 by decide) hi.1 hi.2
      obtain ⟨t,hd,hl,hu⟩ := angle_above (direction_arg (chord z 1 0)) (v := chord z i 0) hc
      exact ⟨t,hl.le,hu,fun _ _ => hd⟩
    · refine ⟨base,le_rfl,by linarith [pi_pos],fun hp ht => ?_⟩
      rw [show i = 1 by omega]
      exact direction_arg _
  choose R hR using ray
  have sm : ∀ i : ℕ, ∃ t, (i=0 → t = base) ∧ (i<n → Direction (chord z 1 i) t) ∧
      (0 < i → i<n → R i ≤ t ∧ t ≤ R i + π) := by
    intro i
    by_cases hi : 0 < i ∧ i < n
    · have hdir := (hR i).2.2 hi.1 hi.2
      rcases (show i+1 ≤ n from hi.2).eq_or_lt with he|he
      · refine ⟨R i + π,fun h => by omega,fun _ => ?_,fun _ _ => ⟨by linarith [pi_pos],le_rfl⟩⟩
        have heq : chord z 1 i = -chord z i 0 := by simp [chord,he,slot_self,slot_zero]
        rw [heq]
        exact hdir.opposite
      · have hcross : 0 < (star (chord z i 0)*chord z 1 i).im := by
          have ht := turn_at hz 0 hi.1 (Nat.lt_succ_self i) he
          simp [chord,orient] at ht ⊢
          linarith
        obtain ⟨t,hd,hl,hu⟩ := angle_above hdir hcross
        exact ⟨t,fun h => by omega,fun _ => hd,fun _ _ => ⟨hl.le,hu.le⟩⟩
    · refine ⟨base,fun _ => rfl,fun ht => ?_,fun _ _ => by omega⟩
      rw [show i = 0 by omega]
      exact direction_arg _
  choose s hs using sm
  let S := extendTurn n s
  have ht : ∀ i, S (i+n) = S i + 2*π := extend_period s
  have hd : ∀ i, Direction (chord z 1 i) (S i) := extend_direction z 1 s fun i => (hs i).2.1
  have hbase : ∀ i < n, base ≤ s i ∧ s i < base + 2*π := by
    intro i hi
    by_cases he : i=0
    · rw [(hs i).1 he]; exact ⟨le_rfl,by linarith [pi_pos]⟩
    have hh := (hs i).2.2 (by omega) hi
    exact ⟨(hR i).1.trans hh.1,by linarith [hh.2,(hR i).2.1]⟩
  have step : ∀ i < n, 0 < S (i+1)-S i ∧ S (i+1)-S i < π := by
    intro i hi
    apply angle_window (hd i) (hd (i+1)) (chord_cross hz (by omega) (by decide) le_rfl i)
    all_goals
      have ha : S i = s i := extend_small s hi
      have hb : base ≤ S (i+1) ∧ S (i+1) ≤ base+2*π := by
        rcases (show i+1 ≤ n from hi).eq_or_lt with he|he
        · have hz0 : S 0 = s 0 := extend_small s (by omega)
          rw [he,show S n = S 0 + 2*π by simpa using ht 0,hz0,(hs 0).1 rfl]
          exact ⟨by linarith [pi_pos],le_rfl⟩
        · rw [show S (i+1) = s (i+1) from extend_small s he]
          exact ⟨(hbase _ he).1,(hbase _ he).2.le⟩
    · rcases (show i+1 ≤ n from hi).eq_or_lt with he|he
      · have htop : S n = base+2*π := by
          have hz0 : S 0 = base := (extend_small s (by omega : 0 < n)).trans ((hs 0).1 rfl)
          simpa [hz0] using ht 0
        rw [he,htop,ha]
        linarith [(hbase i hi).2, pi_pos]
      by_cases hi0 : i = 0
      · linarith [(hs i).1 hi0,hb.1,pi_pos]
      have hp : 0 < i := by omega
      have hcr : 0 < (star (chord z i 0) * chord z (i+1) 0).im :=
        turn_at hz 0 hp (Nat.lt_succ_self i) he
      have hmono := angle_window ((hR i).2.2 hp hi) ((hR (i+1)).2.2 (by omega) he) hcr
        (by linarith [(hR i).2.1,(hR (i+1)).1])
        (by linarith [(hR i).1,(hR (i+1)).2.1,pi_pos])
      rw [ha,show S (i+1) = s (i+1) from extend_small s he]
      linarith [((hs i).2.2 hp hi).2,((hs (i+1)).2.2 (by omega) he).1,hmono.1]
    · linarith [hb.2,(hbase i hi).1]
  refine ⟨S,ht,hd,?_⟩
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases hi : i < n
    · exact step i hi
    have hprev := ih (i-n) (by omega)
    have he : S (i+1)-S i = S (i-n+1)-S (i-n) := by
      rw [show S (i+1) = S (i-n+1)+2*π by rw [← ht]; congr 1; omega,
          show S i = S (i-n)+2*π by rw [← ht]; congr 1; omega]
      ring
    rwa [he]

theorem angular_lift {n : ℕ} [NeZero n] {z : Fin n → ℂ} (hz : StrictlyConvexPosPolygon n z)
    {k : ℕ} (hk : 2 ≤ k) (htop : 2*k < n) :
    ∃ B : ℕ → ℝ, (∀ i, B (i+n) = B i + 2*π) ∧ (∀ i, Direction (chord z k i) (B i)) ∧
      ∀ i r, 0 < r → r ≤ k → 0 < B (i+r) - B i ∧ B (i+r) - B i < π := by
  obtain ⟨S,ht,hd,hs⟩ := side_lift hz
  have above : ∀ i, ∃ t, Direction (chord z k i) t ∧ S i < t ∧ t < S i + π := by
    intro i
    exact angle_above (hd i) (turn_at hz i (show 0 < 1 by decide) (show 1 < k by omega) (by omega))
  choose s h using above
  let B := extendTurn n s
  have hb : ∀ i, Direction (chord z k i) (B i) := extend_direction z k s fun i _ => (h i).1
  have hu : ∀ i, S i < B i ∧ B i < S i + π := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      by_cases hi : i < n
      · rw [show B i = s i from extend_small s hi]; exact (h i).2
      have hp := ih (i-n) (by omega)
      have ht' := ht (i-n)
      have hh := extend_period (n := n) s (i-n)
      rw [Nat.sub_add_cancel (by omega)] at ht' hh
      change B i = B (i-n) + 2*π at hh
      constructor <;> linarith [hp.1,hp.2]
  have hmono : StrictMono B := by
    apply strictMono_nat_of_lt_succ
    intro i
    have ha := hu i
    have hc := hu (i+1)
    have hstep := hs i
    exact sub_pos.mp (angle_window (hb i) (hb (i+1)) (chord_cross hz htop (by decide) (by omega) i)
      (by linarith [ha.2,hc.1,hstep.1]) (by linarith [ha.1,hc.2,hstep.2])).1
  refine ⟨B,extend_period s,hb,fun i r hr hrk => ?_⟩
  have h1 := hmono (show i < i+r by omega)
  have h2 := hmono (show i+r < i+n by omega)
  have h3 : B (i+n) = B i + 2*π := extend_period s i
  exact angle_window (hb i) (hb (i+r)) (chord_cross hz htop hr hrk i)
    (by linarith [pi_pos]) (by linarith)

def edge {n : ℕ} [NeZero n] (z : Fin n → ℂ) (k : ℕ) (i : Fin n) := z (i+slot n k) - z i

theorem edge_slot {n : ℕ} [NeZero n] (z : Fin n → ℂ) (k i : ℕ) :
    chord z k i = edge z k (slot n i) := by rw [chord,slot_add,edge]

theorem edge_ne {n : ℕ} [NeZero n] {z : Fin n → ℂ} (hz : StrictlyConvexPosPolygon n z)
    {k : ℕ} (hk : 2*k < n) (hp : 0 < k) (i : Fin n) : edge z k i ≠ 0 := by
  have h := chord_ne hz hk hp i.val
  rwa [edge_slot,slot_fin] at h

theorem mean_shift {n : ℕ} [NeZero n] (r : ℕ) (f : ℕ → ℝ) (e : Equiv.Perm (Fin n))
    (h : ∑ i ∈ range n, f i = r * π) : (∑ i, (f (e i).val - angle n r)) = 0 := by
  have hp : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  rw [sum_sub_distrib,Equiv.sum_comp e (fun i => f i.val),Fin.sum_univ_eq_sum_range,h,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,angle,mul_div_cancel₀ _ hp.ne',sub_self]

set_option maxHeartbeats 650000 in
theorem polygon_projection {n : ℕ} [NeZero n] {z : Fin n → ℂ} (hz : StrictlyConvexPosPolygon n z)
    {b l : ℕ} (hb : 0 < b) (hl : 0 < l) (hk : 2*(b+l) < n) :
    ∃ v w : Fin n → ℝ, (∀ i, 0 ≤ v i) ∧ (∀ i, 0 ≤ w i) ∧ (∀ i, v i+w i ≤ π/2) ∧
      (∑ i, (v i-angle n l)) = 0 ∧ (∑ i, (w i-angle n b)) = 0 ∧
      (∑ i, ‖edge z (b+l) i‖) ≤ ∑ i, (‖edge z b i‖ * cos (v i) + ‖edge z l (i+slot n b)‖ * cos (w i)) := by
  obtain ⟨B,ht,hd,hs⟩ := angular_lift hz (by omega) hk
  obtain ⟨hvw,hv,hw⟩ := lift_angles B ht hb hl hs
  let left := (Equiv.addRight (slot n l)).symm
  let right := Equiv.addRight (slot n b)
  let q := fun i => (left i).val
  let v := fun i => (B (q i + l) - B (q i)) / 2
  let w := fun i => (B (q i + l + b) - B (q i + l)) / 2
  have hvw' : ∀ i, 0 < v i ∧ 0 < w i ∧ v i + w i < π/2 := fun i => hvw (q i)
  refine ⟨v,w,fun i => (hvw' i).1.le,fun i => (hvw' i).2.1.le,fun i => (hvw' i).2.2.le,
    mean_shift l _ left hv,mean_shift b _ left hw,?_⟩
  let t := fun i => B (q i+l)
  have hq : ∀ i, slot n (q i+l) = i := by
    intro i
    rw [slot_add,show slot n (q i) = left i from slot_fin (left i)]
    exact (Equiv.addRight (slot n l)).apply_symm_apply i
  have hd' : ∀ i, Direction (edge z (b+l) i) (t i) := by
    intro i
    have h := hd (q i+l)
    rw [edge_slot,hq] at h
    exact h
  rw [sum_add_distrib]
  refine paired_projection (edge z b) (fun i => edge z l (i+slot n b)) (edge z (b+l)) t v w left right
    ?_ ?_ (fun i => (hd' i).project) ?_ ?_ ?_ ?_
  · intro i
    simp only [edge,slot_add,add_assoc]
    ring
  · intro i
    rw [show left.symm i = i+slot n l from rfl,
      show right.symm i + slot n b = i from right.apply_symm_apply i]
    simp only [edge,slot_add,add_assoc,add_comm (slot n l) (slot n b)]
    ring
  · intro i
    have hh := hd (q i)
    rw [edge_slot,show slot n (q i) = left i from slot_fin (left i)] at hh
    rw [show t i - 2*v i = B (q i) by dsimp [t,v]; ring]
    exact (hd' _).same hh (edge_ne hz hk (by omega) _) _
  · intro i
    have hh := hd (q i+l+b)
    rw [edge_slot,slot_add,hq] at hh
    rw [show t i + 2*w i = B (q i+l+b) by dsimp [t,w]; ring]
    exact (hd' _).same hh (edge_ne hz hk (by omega) _) _
  · intro i
    obtain ⟨hv',hw',h⟩ := hvw' i
    exact (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],by linarith⟩).le
  · intro i
    obtain ⟨hv',hw',h⟩ := hvw' i
    exact (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],by linarith⟩).le

def normalized {n : ℕ} [NeZero n] (z : Fin n → ℂ) (R : ℝ) (k : ℕ) (i : Fin n) :=
  ‖edge z k i‖ / (2*R*sin (angle n k))

theorem normal_cancel {n : ℕ} [NeZero n] (z : Fin n → ℂ) {R : ℝ} (hr : 0 < R)
    {k : ℕ} (hk : Good (angle n k)) (i : Fin n) :
    sin (angle n k) * normalized z R k i = ‖edge z k i‖ / (2*R) := by
  have hs := hk.spos
  unfold normalized
  field_simp

set_option maxHeartbeats 550000 in
theorem polygon_logs {n m : ℕ} [NeZero n] {p H : ℕ → ℕ → ℝ}
    (hp : SymmetricSplittingLaw n m p) (hH : RowMasses n m p H) (hcrit : RowCriterion n H 1)
    {z : Fin n → ℂ} (hz : StrictlyConvexPosPolygon n z)
    {R : ℝ} (hr : 0 < R) (hR : R = perimeter n z / (2*n*sin (π/n))) :
    (∑ k ∈ Icc 1 m, ∑ i, log (normalized z R k i)) ≤ 0 := by
  have hn := hp.1
  have hm : 1 ≤ m := by have := hz.1; omega
  have hpos : ∀ k ∈ Icc 1 m, ∀ i, 0 < normalized z R k i := by
    intro k hk i
    obtain ⟨ha,hb⟩ := mem_Icc.mp hk
    exact div_pos (norm_pos_iff.mpr (edge_ne hz (by omega) ha i))
      (mul_pos (by positivity) (good_angle hn hk).spos)
  apply dual_logs hm hp hH hcrit _ hpos
  · have hs := (good_angle hn (show 1 ∈ Icc 1 m from mem_Icc.mpr ⟨le_rfl,hm⟩)).spos
    have hpn := hz.2.1
    have hpn' := NeZero.pos n
    rw [excess,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    simp only [normalized,← sum_div,edge,← perimeter_edges,angle,Nat.cast_one,one_mul] at hs ⊢
    rw [hR]
    field_simp
    ring
  intro b l hb hl hbl
  have hc := good_angle hn (mem_Icc.mpr (show 1 ≤ l ∧ l ≤ m by omega))
  have hd := good_angle hn (mem_Icc.mpr (show 1 ≤ b ∧ b ≤ m by omega))
  have hk := good_angle hn (mem_Icc.mpr (show 1 ≤ b+l ∧ b+l ≤ m by omega))
  have hcd : angle n l + angle n b ≤ π/2 := by
    rw [show angle n l + angle n b = angle n (b+l) by unfold angle; push_cast; ring]
    exact hk.2.le
  obtain ⟨v,w,hv,hw,hvw,hvs,hws,hproj⟩ := polygon_projection hz hb hl (by omega)
  refine split_transfer _ _ _ hc hd hcd (hpos b (mem_Icc.mpr ⟨hb,by omega⟩))
    (hpos l (mem_Icc.mpr ⟨hl,by omega⟩)) (Equiv.addRight (slot n b)) v w hv hw hvw hvs hws ?_
  simp only [mul_sum,← mul_assoc,normal_cancel z hr hc,normal_cancel z hr hd,normal_cancel z hr hk,
    Equiv.coe_addRight,div_mul_eq_mul_div,← add_div,← sum_div]
  exact div_le_div_of_nonneg_right hproj (by positivity)

theorem product_slots {n : ℕ} [NeZero n] (f : Fin n → ℝ) :
    (∏ k ∈ range n, f (slot n k)) = ∏ i, f i := by
  rw [← Fin.prod_univ_eq_prod_range]
  simp only [slot_fin]

theorem disc_layers {n : ℕ} [NeZero n] (z : Fin n → ℂ) :
    discProd n z = ∏ k ∈ Ico 1 n, ∏ i, ‖edge z k i‖ := by
  rw [discProd,prod_comm (s := Ico 1 n)]
  refine prod_congr rfl fun i _ => ?_
  let f : Fin n → ℝ := fun j => if i = j then 1 else ‖z i - z j‖
  change (∏ j, f j) = _
  rw [← Equiv.prod_comp (Equiv.addLeft i) f,← product_slots (fun j => f (Equiv.addLeft i j)),
      ← prod_range_mul_prod_Ico _ (show 1 ≤ n from NeZero.pos n)]
  simp only [Equiv.coe_addLeft,prod_range_one,slot_zero,add_zero,show f i = 1 by simp [f],one_mul]
  refine prod_congr rfl fun k hk => ?_
  obtain ⟨h1,h2⟩ := mem_Ico.mp hk
  have hne : i ≠ i + slot n k := by
    intro he
    have hz : slot n k = 0 := add_left_cancel (he.symm.trans (add_zero i).symm)
    have hh := congrArg Fin.val hz
    rw [slot_val h2,Fin.val_zero] at hh
    omega
  exact (ite_eq_right hne).trans (norm_sub_rev _ _)

theorem pair_count {n m : ℕ} [NeZero n] (hn : n = 2*m+1) (z : Fin n → ℂ) :
    discProd n z = (∏ b ∈ Icc 1 m, ∏ i, ‖edge z b i‖)^2 := by
  rw [disc_layers,← prod_Ico_consecutive _ (show 1 ≤ m+1 by omega) (show m+1 ≤ n by omega),sq]
  have he : Ico 1 (m+1) = Icc 1 m := by ext i; simp
  rw [he]
  congr 1
  refine prod_bij (fun k _ => n-k) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [mem_Ico,mem_Icc] at *
    omega
  · intro k hk l hl hkl
    simp only [mem_Ico] at *
    omega
  · intro k hk
    refine ⟨n-k,?_,?_⟩ <;> simp only [mem_Icc,mem_Ico] at * <;> omega
  intro k hk
  have hkn := (mem_Ico.mp hk).2.le
  have hs : slot n k + slot n (n-k) = 0 := by rw [← slot_add,Nat.add_sub_of_le hkn,slot_self]
  rw [← Equiv.prod_comp (Equiv.addRight (slot n k)) (fun i => ‖edge z (n-k) i‖)]
  exact prod_congr rfl fun i _ => by simp only [edge, Equiv.coe_addRight,add_assoc,hs,add_zero]; exact norm_sub_rev _ _

theorem root_layer {n : ℕ} [NeZero n] {k : ℕ} (hk : k < n) (i : Fin n) :
    ‖edge (unitRoot n) k i‖ = 2*sin (angle n k) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have he : (i+slot n k).val = Nat.mod (i.val+k) n := by rw [Fin.val_add,slot_val hk]; rfl
  unfold edge angle
  by_cases hs : i.val+k < n
  · have hh : (i+slot n k).val = i.val+k := he.trans (Nat.mod_eq_of_lt hs)
    rw [root_chord _ _ (by rw [Fin.le_def,hh]; omega),hh,Nat.cast_add,add_sub_cancel_left]
  · have hh : (i+slot n k).val = i.val+k-n := he.trans
      ((Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt (by omega)))
    rw [norm_sub_rev,root_chord _ _ (by rw [Fin.le_def,hh]; omega),hh,Nat.cast_sub (by omega),Nat.cast_add]
    rw [show ((i.val : ℝ) - (i.val+k-n))*π/n = π - k*π/n by field_simp; ring,sin_pi_sub]

theorem root_pair_count {n m : ℕ} [NeZero n] (hn : n = 2*m+1) (R : ℝ) (hp : 0 < R) :
    (∏ k ∈ Icc 1 m, ∏ _i : Fin n, (2*R*sin (angle n k)))^2 =
      (n : ℝ)^n * R^(n*(n-1)) := by
  let z := fun i => (R : ℂ) * unitRoot n i
  have he : discProd n z = (n : ℝ)^n * R^(n*(n-1)) := by
    dsimp only [z]
    rw [discProd_scale _ R hp.le,unit_roots_product (NeZero.pos n),mul_comm]
  rw [← he,pair_count hn]
  congr 1
  refine prod_congr rfl fun k hk => prod_congr rfl fun i _ => ?_
  have hkn : k < n := by have := (mem_Icc.mp hk).2; omega
  change _ = ‖(R : ℂ) * unitRoot n (i+slot n k) - (R : ℂ) * unitRoot n i‖
  rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg hp.le]
  change _ = R * ‖edge (unitRoot n) k i‖
  rw [root_layer hkn]
  ring

theorem polygon_perimeter_bound {n m : ℕ} {p H : ℕ → ℕ → ℝ}
    (hp : SymmetricSplittingLaw n m p) (hH : RowMasses n m p H)
    (hcrit : RowCriterion n H 1)
    {z : Fin n → ℂ} (hpoly : StrictlyConvexPosPolygon n z) :
    discProd n z ≤ (n : ℝ)^n * (perimeter n z / (2*n*Real.sin (Real.pi/n)))^(n*(n-1)) := by
  have hn := hp.1
  have h3 := hpoly.1
  let : NeZero n := ⟨by omega⟩
  let R := perimeter n z / (2*n*sin (π/n))
  have hpn : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hs := sin_pos_of_pos_of_lt_pi (by positivity : 0 < π/n) (div_lt_self pi_pos hpn)
  have hR : 0 < R := div_pos hpoly.2.1 (by positivity)
  have hpos : ∀ k ∈ Icc 1 m, ∀ i, 0 < normalized z R k i := by
    intro k hk i
    obtain ⟨ha,hb⟩ := mem_Icc.mp hk
    exact div_pos (norm_pos_iff.mpr (edge_ne hpoly (by omega) ha i))
      (mul_pos (by positivity) (good_angle hn hk).spos)
  have hle : (∏ k ∈ Icc 1 m, ∏ i, normalized z R k i) ≤ 1 := by
    have hlog := polygon_logs hp hH hcrit hpoly hR rfl
    rw [← Real.exp_zero]
    refine le_trans (le_of_eq ?_) (Real.exp_le_exp.mpr hlog)
    rw [Real.exp_sum]
    refine prod_congr rfl fun k hk => ?_
    rw [Real.exp_sum]
    exact prod_congr rfl fun i _ => (Real.exp_log (hpos k hk i)).symm
  have hden : 0 < ∏ k ∈ Icc 1 m, ∏ _i : Fin n, 2*R*sin (angle n k) :=
    prod_pos fun k hk => prod_pos fun _ _ => mul_pos (by positivity) (good_angle hn hk).spos
  simp only [normalized,prod_div_distrib] at hle
  rw [div_le_one hden] at hle
  rw [pair_count hn,← root_pair_count hn R hR]
  exact pow_le_pow_left₀ (prod_nonneg fun _ _ => prod_nonneg fun _ _ => norm_nonneg _) hle 2

theorem increasing_of_derivative {a b : ℝ} {f g : ℝ → ℝ}
    (hd : ∀ t ∈ Set.Icc a b, HasDerivAt f (g t) t) (hg : ∀ t ∈ Set.Icc a b, 0 ≤ g t) :
    MonotoneOn f (Set.Icc a b) := by
  have hf : DifferentiableOn ℝ f (Set.Icc a b) :=
    fun t ht => (hd t ht).differentiableAt.differentiableWithinAt
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hf.continuousOn (hf.mono interior_subset)
  intro t ht
  rw [(hd t (interior_subset ht)).deriv]
  exact hg t (interior_subset ht)

theorem concave_tangent {a b v w : ℝ} {f g : ℝ → ℝ}
    (hd : ∀ t ∈ Set.Icc a b, HasDerivAt f (g t) t) (hg : AntitoneOn g (Set.Icc a b))
    (hv : v ∈ Set.Icc a b) (hw : w ∈ Set.Icc a b) : f w ≤ f v + g v * (w-v) := by
  have hh : ∀ t ∈ Set.Icc a b, HasDerivAt (fun x => f x - g v * x) (g t - g v) t := by
    intro t ht
    simpa using! (hd t ht).sub ((hasDerivAt_id' t).const_mul (g v))
  rcases le_total w v with he|he
  · have hsub : Set.Icc a v ⊆ Set.Icc a b := Set.Icc_subset_Icc le_rfl hv.2
    have hm := increasing_of_derivative (a := a) (b := v) (g := fun t => g t - g v)
      (fun t ht => hh t (hsub ht)) (fun t ht => sub_nonneg.mpr (hg (hsub ht) hv ht.2))
    have := hm ⟨hw.1,he⟩ ⟨hv.1,le_rfl⟩ he
    linarith
  · have hsub : Set.Icc v b ⊆ Set.Icc a b := Set.Icc_subset_Icc hv.1 le_rfl
    have hm := increasing_of_derivative (a := v) (b := b) (g := fun t => -(g t - g v))
      (fun t ht => (hh t (hsub ht)).neg)
      (fun t ht => neg_nonneg.mpr (sub_nonpos.mpr (hg hv (hsub ht) ht.1)))
    have := hm ⟨le_rfl,hv.2⟩ ⟨he,hw.2⟩ he
    change -(f v - g v * v) ≤ -(f w - g v * w) at this
    linarith

def rawSlope (d t : ℝ) : ℝ := sin t / denom d t - sin d

def Qslope (d t : ℝ) : ℝ := rawSlope d (min t d)

theorem rawSlope_end (d : ℝ) : rawSlope d d = 0 := by simp [rawSlope,denom]

theorem rawSlope_mono {d : ℝ} (hd : Good d) : MonotoneOn (rawSlope d) (Set.Icc 0 d) := by
  let g := fun t => (cos t * denom d t - sin t * (sin t / M_c d)) / denom d t ^ 2
  apply increasing_of_derivative (g := g)
  · intro t _
    have hh : HasDerivAt (denom d) (sin t / M_c d) t := by
      simpa only [neg_div,neg_neg] using!
        (((Real.hasDerivAt_cos t).sub_const (cos d)).div_const (M_c d)).const_sub 1
    exact ((Real.hasDerivAt_sin t).div hh (denom_pos hd t).ne').sub_const (sin d)
  intro t ht
  have hm := hd.mpos
  have hc := hd.cpos
  have hcos := cos_le_cos_of_nonneg_of_le_pi ht.1 (by linarith [hd.2,pi_pos]) ht.2
  have he : 0 ≤ (M_c d + cos d)*cos d - 1 := by
    rw [M_c]
    field_simp
    nlinarith [sin_sq_add_cos_sq d]
  apply div_nonneg _ (sq_nonneg _)
  unfold denom
  field_simp
  nlinarith [sin_sq_add_cos_sq t,mul_le_mul_of_nonneg_left hcos (add_pos hm hc).le]

theorem Qslope_mono {d : ℝ} (hd : Good d) : MonotoneOn (Qslope d) (Set.Ici 0) := by
  intro t ht v hv htv
  exact rawSlope_mono hd ⟨le_min ht hd.1.le,min_le_right _ _⟩
    ⟨le_min hv hd.1.le,min_le_right _ _⟩ (min_le_min_right _ htv)

theorem Q_deriv {d : ℝ} (hd : Good d) (t : ℝ) : HasDerivAt (Q_c d) (Qslope d t) t := by
  rcases lt_trichotomy t d with h|h|h
  · rw [Qslope,min_eq_left h.le]
    exact (rawQ_deriv hd t).congr_of_eventuallyEq
      ((gt_mem_nhds h).mono fun v hv => Q_left (le_of_lt hv))
  · subst t
    rw [Qslope,min_self,rawSlope_end]
    have h1 : HasDerivWithinAt (Q_c d) 0 (Set.Iic d) d := by
      rw [← rawSlope_end d]
      exact (rawQ_deriv hd d).hasDerivWithinAt.congr (fun _ hv => Q_left hv) (Q_left le_rfl)
    have h2 : HasDerivWithinAt (Q_c d) 0 (Set.Ici d) d :=
      (hasDerivAt_const d (0 : ℝ)).hasDerivWithinAt.congr (fun _ hv => Q_right hv) (Q_right le_rfl)
    simpa only [Set.Iic_union_Ici, hasDerivWithinAt_univ] using h1.union h2
  · rw [Qslope,min_eq_right h.le,rawSlope_end]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      ((lt_mem_nhds h).mono fun v hv => Q_right (le_of_lt hv))

theorem Q_convex {d : ℝ} (hd : Good d) : ConvexOn ℝ (Set.Ici 0) (Q_c d) := by
  have hf : Differentiable ℝ (Q_c d) := fun t => (Q_deriv hd t).differentiableAt
  apply MonotoneOn.convexOn_of_deriv (convex_Ici _) hf.continuous.continuousOn hf.differentiableOn
  intro a ha b hb hab
  rw [(Q_deriv hd a).deriv,(Q_deriv hd b).deriv]
  exact Qslope_mono hd (interior_subset ha) (interior_subset hb) hab

def slopePrice (c d x v : ℝ) : ℝ := sin c - x*sin v + sin c / sin d * Qslope d (π/2-v)

theorem corrected_deriv {d : ℝ} (hd : d = 0 ∨ Good d) (c x v : ℝ) :
    HasDerivAt (corrected c d x) (slopePrice c d x v) v := by
  have hbase : HasDerivAt (D_c c x) (sin c - x*sin v) v := by
    have h := (((Real.hasDerivAt_cos v).sub_const (cos c)).const_mul x).add
      (((hasDerivAt_id' v).sub_const c).const_mul (sin c))
    convert h using 1
    · rfl
    · ring
  rcases hd with rfl|hd
  · simpa only [show corrected c 0 x = D_c c x from funext (corrected_free c x),slopePrice,
      sin_zero,div_zero,zero_mul,add_zero] using hbase
  have h := hbase.sub (((Q_deriv hd (π/2-v)).comp v ((hasDerivAt_id' v).const_sub (π/2))).const_mul
    (sin c/sin d))
  convert h using 1
  · rfl
  · unfold slopePrice
    ring

theorem slopePrice_anti {c d x : ℝ} (hc : 0 ≤ sin c) (hd : d = 0 ∨ Good d) (hx : 0 ≤ x) :
    AntitoneOn (slopePrice c d x) (Set.Icc 0 (π/2)) := by
  intro a ha b hb hab
  have hs := sin_le_sin_of_le_of_le_pi_div_two (by linarith [ha.1,pi_pos]) hb.2 hab
  apply add_le_add (sub_le_sub_left (mul_le_mul_of_nonneg_left hs hx) _)
  rcases hd with rfl|hd
  · simp
  · exact mul_le_mul_of_nonneg_left (Qslope_mono hd (sub_nonneg.mpr hb.2) (sub_nonneg.mpr ha.2)
      (sub_le_sub_left hab _)) (div_nonneg hc hd.spos.le)

theorem F_cd_tangent {c d x v : ℝ} (hc : Good c) (hd : d = 0 ∨ Good d) (hx : 0 ≤ x)
    (hv : v ∈ Set.Icc 0 (π/2)) : F_cd c d x ≤ corrected c d x v +
      max (-(slopePrice c d x v)*v) (slopePrice c d x v * (π/2-v)) := by
  refine F_le hc fun w hw => ?_
  have hw' : w ∈ Set.Icc 0 (π/2) := ⟨hc.1.le.trans hw.1,hw.2⟩
  refine (concave_tangent (fun t _ => corrected_deriv hd c x t)
    (slopePrice_anti hc.spos.le hd hx) hv hw').trans ?_
  rcases le_total (slopePrice c d x v) 0 with hp|hp
  · apply add_le_add_right
    exact le_max_of_le_left (by linarith [mul_nonpos_of_nonpos_of_nonneg hp hw'.1])
  · exact add_le_add_right (le_max_of_le_right (mul_le_mul_of_nonneg_left
      (sub_le_sub hw.2 le_rfl) hp)) _

def freeArg (c x : ℝ) := arcsin (sin c / x)

def freeVal (c x : ℝ) := D_c c x (freeArg c x)

theorem free_max {c x : ℝ} (hc : Good c) (hx : sin c ≤ x) (hu : x ≤ 1) :
    F_cd c 0 x = freeVal c x := by
  have hp := hc.spos.trans_le hx
  have hm : freeArg c x ∈ Set.Icc c (π/2) := by
    refine ⟨?_,arcsin_le_pi_div_two _⟩
    have hle : sin c ≤ sin c / x := (le_div_iff₀ hp).mpr (mul_le_of_le_one_right hc.spos.le hu)
    simpa only [Real.arcsin_sin (by linarith [hc.1,pi_pos] : -(π/2) ≤ c) hc.2.le] using! arcsin_le_arcsin hle
  have hzero : slopePrice c 0 x (freeArg c x) = 0 := by
    have hs := div_pos hc.spos hp
    simp only [slopePrice,freeArg,sin_zero,div_zero,zero_mul,add_zero,
      sin_arcsin (by linarith : -1 ≤ sin c/x) ((div_le_one hp).mpr hx),mul_div_cancel₀ _ hp.ne',sub_self]
  refine le_antisymm ?_ ?_
  · have hu' := F_cd_tangent hc (.inl rfl) hp.le
      (show freeArg c x ∈ Set.Icc 0 (π/2) from ⟨hc.1.le.trans hm.1,hm.2⟩)
    simpa [hzero,corrected_free,freeVal] using hu'
  · simpa only [freeVal,corrected_free] using corrected_le_F hc (.inl rfl) hp.le hm

theorem free_arg_deriv {c x : ℝ} (hc : Good c) (hx : sin c < x) :
    HasDerivAt (freeArg c) (-(sin c)/(x*√(x^2-sin c^2))) x := by
  have hp := hc.spos.trans hx
  have hlo := div_pos hc.spos hp
  have hhi := (div_lt_one hp).mpr hx
  have hsq : 0 < x^2-sin c^2 := by nlinarith [hc.spos]
  have hs := Real.sqrt_pos.mpr hsq
  have hh := (hasDerivAt_arcsin (by linarith : sin c/x ≠ -1) hhi.ne).comp x
    ((hasDerivAt_const x (sin c)).div (hasDerivAt_id' x) hp.ne')
  convert hh using 1
  · rfl
  · rw [show 1-(sin c/x)^2 = (x^2-sin c^2)/x^2 by field_simp,
      Real.sqrt_div hsq.le, Real.sqrt_sq hp.le]
    field_simp
    ring

theorem free_val_deriv {c x : ℝ} (hc : Good c) (hx : sin c < x) :
    HasDerivAt (freeVal c) (cos (freeArg c x)-cos c) x := by
  have hp := hc.spos.trans hx
  have hθ := free_arg_deriv hc hx
  have hh := ((hasDerivAt_id' x).mul (hθ.cos.sub_const (cos c))).add
    ((hθ.sub_const c).const_mul (sin c))
  convert hh using 1
  · rfl
  · have hsi : x*sin (freeArg c x) = sin c := by
      rw [freeArg,sin_arcsin (by linarith [div_pos hc.spos hp]) ((div_le_one hp).mpr hx.le),
        mul_div_cancel₀ _ hp.ne']
    linear_combination (-(sin c)/(x*√(x^2-sin c^2))) * hsi

theorem free_second {c x : ℝ} (hc : Good c) (hx : sin c < x) :
    HasDerivAt (fun t => cos (freeArg c t)-cos c) (sin c^2/(x^2*√(x^2-sin c^2))) x := by
  have hp := hc.spos.trans hx
  have hh := (free_arg_deriv hc hx).cos.sub_const (cos c)
  convert hh using 1
  rw [freeArg,sin_arcsin (by linarith [div_pos hc.spos hp]) ((div_le_one hp).mpr hx.le)]
  ring

open Filter Topology in
theorem F_cd_free_second {c x : ℝ} (hc : Good c) (hx : sin c < x) (hu : x < 1) :
    deriv (deriv (F_cd c 0)) x = sin c^2/(x^2*√(x^2-sin c^2)) := by
  have he : deriv (F_cd c 0) =ᶠ[𝓝 x] fun t => cos (freeArg c t)-cos c := by
    filter_upwards [Ioo_mem_nhds hx hu] with t ht
    have heq : F_cd c 0 =ᶠ[𝓝 t] freeVal c := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
      exact free_max hc hy.1.le hy.2.le
    exact (heq.deriv_eq).trans (free_val_deriv hc ht.1).deriv
  exact he.deriv_eq.trans (free_second hc hx).deriv

theorem near_one {c d x : ℝ} (hc : Good c) (hd : d = 0 ∨ Good d) (hcd : c+d ≤ π/2)
    (hp : 0 < x) (hu : x ≤ 1) (hx : 1 - (19/100)*cos c^2 ≤ x^2) :
    F_cd c d x ≤ M_c c * Phi x := by
  have hs : sin c < x := by
    nlinarith [sin_sq_add_cos_sq c, sq_pos_of_pos hc.cpos,hc.spos]
  have hθ : freeArg c 1 = c := by
    rw [freeArg,div_one,arcsin_sin (by linarith [hc.1,pi_pos]) hc.2.le]
  let g := fun t : ℝ => M_c c * (1-t⁻¹) - (cos (freeArg c t) - cos c)
  have hg : MonotoneOn g (Set.Icc x 1) := by
    apply increasing_of_derivative (g := fun t => M_c c*(1/t^2)-sin c^2/(t^2*√(t^2-sin c^2)))
    · intro t ht
      have ht' := hp.trans_le ht.1
      have hh := ((((hasDerivAt_id' t).inv ht'.ne').const_sub 1).const_mul (M_c c)).sub
        (free_second hc (hs.trans_le ht.1))
      simpa only [neg_div,neg_neg,one_div] using! hh
    intro t ht
    have ht' := hp.trans_le ht.1
    have ht2 : x^2 ≤ t^2 := pow_le_pow_left₀ hp.le ht.1 2
    have hroot : 9*cos c/10 ≤ √(t^2-sin c^2) := by
      apply Real.le_sqrt_of_sq_le
      linarith [sin_sq_add_cos_sq c]
    have hcp := hc.cpos
    have hrt : 0 < √(t^2-sin c^2) := lt_of_lt_of_le (by positivity) hroot
    rw [sub_nonneg,M_c]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hroot (sq_nonneg (sin c))]
  have he : g 1 = 0 := by simp [g,hθ]
  let f := fun t => freeVal c t - M_c c * Phi t
  have hf : MonotoneOn f (Set.Icc x 1) := by
    apply increasing_of_derivative (g := fun t => -(g t))
    · intro t ht
      have ht' := hp.trans_le ht.1
      have hh := (free_val_deriv hc (hs.trans_le ht.1)).sub
        ((((hasDerivAt_id' t).sub_const 1).sub (Real.hasDerivAt_log ht'.ne')).const_mul (M_c c))
      convert hh using 1
      · rfl
      · dsimp [g]; ring
    intro t ht
    exact neg_nonneg.mpr ((hg ht ⟨hu,le_rfl⟩ ht.2).trans_eq he)
  have hval := hf ⟨le_rfl,hu⟩ ⟨hu,le_rfl⟩ hu
  have hf1 : f 1 = 0 := by simp [f,freeVal,hθ,D_c,Phi]
  refine (price_bounds hc hd hcd hp.le).2.1.trans ?_
  rw [free_max hc hs.le hu]
  exact sub_nonpos.mp (hval.trans_eq hf1)

theorem F_zero {x : ℝ} (hx : 0 ≤ x) (d : ℝ) : F_cd 0 d x = 0 := by
  have hub : ∀ t ∈ Set.Icc (0 : ℝ) (π/2), corrected 0 d x t ≤ 0 := by
    intro t _
    simpa [corrected,D_c] using mul_nonpos_of_nonneg_of_nonpos hx (sub_nonpos.mpr (cos_le_one t))
  have hmem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (π/2) := ⟨le_rfl,by positivity⟩
  have hb : BddAbove (corrected 0 d x '' Set.Icc 0 (π/2)) := ⟨0,Set.forall_mem_image.mpr hub⟩
  apply le_antisymm (csSup_le ⟨_,Set.mem_image_of_mem _ hmem⟩ (Set.forall_mem_image.mpr hub))
  simpa [corrected,D_c,F_cd] using le_csSup hb (Set.mem_image_of_mem _ hmem)

theorem corrected_full_interval {c d x v : ℝ} (hc : c ∈ Set.Ico 0 (π/2))
    (hd : d = 0 ∨ Good d) (hcd : c+d ≤ π/2) (hx : x ∈ Set.Icc 0 1) (hv : v ∈ Set.Icc 0 (π/2)) :
    corrected c d x v ≤ F_cd c d x := by
  rcases hc.1.eq_or_lt with he|he
  · subst c
    rw [F_zero hx.1]
    simpa [corrected,D_c] using mul_nonpos_of_nonneg_of_nonpos hx.1 (sub_nonpos.mpr (cos_le_one v))
  have hg : Good c := ⟨he,hc.2⟩
  rcases le_total c v with h|h
  · exact corrected_le_F hg hd hx.1 ⟨h,hv.2⟩
  have hcos := cos_le_cos_of_nonneg_of_le_pi hv.1 (by linarith [hc.2,pi_pos]) h
  have hm := below_minimum hg h zero_lt_one
  rw [show Phi 1 = 0 by simp [Phi],mul_zero] at hm
  refine le_trans ?_ (F_nonneg hg hd hcd hx.1)
  unfold corrected D_c at *
  linarith [mul_le_mul_of_nonneg_right hx.2 (sub_nonneg.mpr hcos),Q_nonneg hg hv.1,
    penalty_nonneg hg hd hv.2]

def lagObjective (x v q c : ℝ) :=
  x*(cos v-cos c)+sin c*(v-c-q)+(2+π/2)*c^2/2

theorem lag_convex {x v q : ℝ} (hx : 0 ≤ x) (hv : v ≤ π/2) (hq : 0 ≤ q) :
    ConvexOn ℝ (Set.Icc 0 (π/2)) (lagObjective x v q) := by
  let g := fun c => (x-1)*sin c + cos c*(v-c-q) + (2+π/2)*c
  have h1 : ∀ c, HasDerivAt (lagObjective x v q) (g c) c := by
    intro c
    have hh := ((((Real.hasDerivAt_cos c).const_sub (cos v)).const_mul x).add
      ((Real.hasDerivAt_sin c).mul (((hasDerivAt_id' c).const_sub v).sub_const q))).add
      ((((hasDerivAt_id' c).pow 2).const_mul (2+π/2)).div_const 2)
    convert hh using 1
    · rfl
    · dsimp [g];ring
  have h2 : MonotoneOn g (Set.Icc 0 (π/2)) := by
    apply increasing_of_derivative (g := fun c => (x-2)*cos c - sin c*(v-c-q)+ (2+π/2))
    · intro c _
      have hh := (((Real.hasDerivAt_sin c).const_mul (x-1)).add
        ((Real.hasDerivAt_cos c).mul (((hasDerivAt_id' c).const_sub v).sub_const q))).add
        ((hasDerivAt_id' c).const_mul (2+π/2))
      convert hh using 1
      ring
    intro c hc
    have hs := sin_nonneg_of_nonneg_of_le_pi hc.1 (by linarith [hc.2,pi_pos])
    have ht := cos_nonneg_of_mem_Icc (show c ∈ Set.Icc (-(π/2)) (π/2) from
      ⟨by linarith [hc.1,pi_pos],hc.2⟩)
    linarith [mul_nonneg hx ht,cos_le_one c,mul_le_mul_of_nonneg_left
      (show v-c-q ≤ π/2 by linarith [hc.1]) hs,
      mul_le_mul_of_nonneg_right (sin_le_one c) (by positivity : 0 ≤ π/2)]
  have hf : Differentiable ℝ (lagObjective x v q) := fun c => (h1 c).differentiableAt
  apply MonotoneOn.convexOn_of_deriv (convex_Icc _ _) hf.continuous.continuousOn hf.differentiableOn
  intro a ha b hb hab
  rw [(h1 a).deriv,(h1 b).deriv]
  exact h2 (interior_subset ha) (interior_subset hb) hab

theorem F_cd_affine_shift {A B d x r : ℝ} (ha : 0 ≤ A) (hab : A ≤ B) (hb : B < π/2)
    (hd : d = 0 ∨ Good d) (hbd : B+d ≤ π/2) (hx : x ∈ Set.Icc 0 1) (hr : r ∈ Set.Icc 0 1) :
    F_cd ((1-r)*A+r*B) d x ≤ (1-r)*F_cd A d x+r*F_cd B d x+0.45*(B-A)^2 := by
  let c := (1-r)*A+r*B
  have hca : A ≤ c := by dsimp [c]; nlinarith [hr.1]
  have hcb : c ≤ B := by dsimp [c]; nlinarith [hr.2]
  have h0 := ha.trans hca
  have ht := hcb.trans hb.le
  refine csSup_le ((Set.nonempty_Icc.mpr ht).image _) (Set.forall_mem_image.mpr ?_)
  intro v hv
  have hv' : v ∈ Set.Icc 0 (π/2) := ⟨h0.trans hv.1,hv.2⟩
  let q := Q_c d (π/2-v) / sin d
  have hq : 0 ≤ q := by
    rcases hd with rfl|hd
    · simp [q]
    · exact div_nonneg (Q_nonneg hd (sub_nonneg.mpr hv'.2)) hd.spos.le
  have hlag := (lag_convex hx.1 hv'.2 hq).2 ⟨ha,hab.trans hb.le⟩ ⟨ha.trans hab,hb.le⟩
    (sub_nonneg.mpr hr.2) hr.1 (sub_add_cancel 1 r)
  have he : ∀ t, lagObjective x v q t = corrected t d x v + (2+π/2)*t^2/2 := by
    intro t
    unfold lagObjective corrected D_c q
    ring
  simp only [smul_eq_mul,he] at hlag
  have hlo := corrected_full_interval (show A ∈ Set.Ico 0 (π/2) from ⟨ha,hab.trans_lt hb⟩)
    hd (by linarith) hx hv'
  have hhi := corrected_full_interval (show B ∈ Set.Ico 0 (π/2) from ⟨ha.trans hab,hb⟩) hd hbd hx hv'
  have hsq := mul_nonneg (by positivity : 0 ≤ 2+π/2) (sq_nonneg ((1-2*r)*(B-A)))
  have hpi := mul_nonneg (show 0 ≤ 3.2 - π by linarith [Real.pi_lt_d2]) (sq_nonneg (B-A))
  linarith [mul_le_mul_of_nonneg_left hlo (sub_nonneg.mpr hr.2),mul_le_mul_of_nonneg_left hhi hr.1]

theorem F_cd_continuous {c d : ℝ} (hc : Good c) (hd : d = 0 ∨ Good d) :
    ContinuousOn (F_cd c d) (Set.Ioi 0) := by
  simpa using (F_convex hc hd).continuousOn_interior

theorem Q_continuous_derivative {d : ℝ} (hd : Good d) : Continuous (deriv (Q_c d)) := by
  rw [show deriv (Q_c d) = Qslope d from funext fun t => (Q_deriv hd t).deriv]
  have hb : Continuous (denom d) := by unfold denom; fun_prop
  exact ((continuous_sin.div hb (fun t => (denom_pos hd t).ne')).sub continuous_const).comp
    (continuous_id.min continuous_const)

end Conjectures.Erdos.P1045.Transfer
