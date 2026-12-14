import Conjectures.TwinPrimes.RefinedChenCount1715218.BasePack001
import Conjectures.TwinPrimes.RefinedChenCount1715218.SwitchMoments
import Conjectures.Goldbach.WeakChen17693SmallFactorTail.BjsBridge
import Conjectures.Goldbach.WeakChen17693SmallFactorTail.Mertens
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.SieveMainCost

section PartProfileCore

noncomputable section
namespace Chen1715.Profile

open Chen1715.Base ChenTriangle BuchstabSwitching MeasureTheory

theorem lower :
    5.34480 ≤ buchstabf cBuchstab (dLower / z) *
      Real.exp (-Real.eulerMascheroniConstant) / z := by
  let q : ℚ := 57695 / 10500
  have h₁ : 1 ≤ q := by norm_num [q]
  have h₂ : taylorIndex q < 56 := by decide +kernel
  have hc := (taylorPoint_lower h₁ h₂).1
  have hr : (534480/100000 : ℚ) * (57695/100000) ≤ (taylorPoint false q).1 := by
    decide +kernel
  have he : (q : ℝ) = dLower / z := by norm_num [q,dLower,z]
  have hh : (5.34480 : ℝ) * dLower ≤ (↑(taylorPoint false q).1 : ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).mpr hr
    push_cast at h
    norm_num [dLower] at h ⊢
    exact h
  have h := hh.trans hc
  rw [he, scaledf] at h
  rw [BjsBridge.buchstabf_cBuchstab_eq, mul_comm _ (buchstabf _ _), mul_assoc,
    ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hd : 0 < dLower := by norm_num [dLower]
  have hz : 0 < z := by norm_num [z]
  apply (mul_le_mul_iff_left₀ hd).mp
  convert h using 1
  ring

def ratio : ℚ := 58118 / 10500

def kernel (s : ℝ) : ℝ :=
  scaledF s / s - scaledF s / (s - (ratio : ℝ))

theorem ratio_eq : (ratio : ℝ) = dMark / z := by norm_num [ratio,dMark,z]

theorem transform :
    (∫ μ in z..b, buchstabF cBuchstab ((dMark - μ) / z) *
      Real.exp (-Real.eulerMascheroniConstant) / (2*z*μ)) =
    (1 / (2*dMark)) * ∫ s in ((dMark-b)/z)..((dMark-z)/z), kernel s := by
  have hz : 0 < z := by norm_num [z]
  have hd : 0 < dMark := by norm_num [dMark]
  have hb : z ≤ b := by norm_num [z,b]
  have hbd : b < dMark := by norm_num [b,dMark]
  calc
    _ = ∫ μ in z..b, 1 / (2*dMark*z) * kernel ((dMark-μ)/z) := by
      refine intervalIntegral.integral_congr fun μ hμ => ?_
      rw [Set.uIcc_of_le hb] at hμ
      have hμ₀ : 0 < μ := hz.trans_le hμ.1
      have hdiff : 0 < dMark - μ := sub_pos.mpr (hμ.2.trans_lt hbd)
      rw [BjsBridge.buchstabF_cBuchstab_eq, mul_comm _ (buchstabF _ _), mul_assoc,
        ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      unfold kernel scaledF
      rw [ratio_eq, show (dMark-μ)/z-dMark/z= -μ/z by ring]
      field_simp
      ring
    _ = _ := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_left (fun x => kernel (x/z)) dMark,
        intervalIntegral.integral_comp_div kernel hz.ne', smul_eq_mul]
      field_simp

theorem poly_cast (L : List ℚ) (x : ℚ) :
    polyValue (ratTranslate L) (x:ℝ) = ((polyValue L x:ℚ):ℝ) := by
  induction L with
  | nil => simp [ratTranslate,polyValue]
  | cons h t ih =>
    rw [rpoly_cons,polyValue_cons,ih]
    push_cast
    rfl

theorem poly_continuous (L : List ℝ) : Continuous (fun t => polyValue L t) := by
  induction L with
  | nil => exact continuous_const
  | cons d ds ih =>
    simp only [polyValue_cons]
    exact continuous_const.add (continuous_id.mul ih)

def primitive (L : List ℚ) (x : ℚ) : ℚ := x * polyValue (ratAntideriv 1 L) x

theorem poly_segment (L : List ℚ) (x y : ℚ) :
    (∫ t in (x:ℝ)..(y:ℝ), polyValue (ratTranslate L) t) =
    (↑(primitive L y - primitive L x) : ℝ) := by
  have hc := poly_continuous (ratTranslate L)
  have H := intervalIntegral.integral_add_adjacent_intervals
    (μ := volume) (hc.intervalIntegrable (0:ℝ) (x:ℝ)) (hc.intervalIntegrable (x:ℝ) (y:ℝ))
  rw [polyIntegral, polyIntegral] at H
  unfold primitive
  rw [Rat.cast_sub, Rat.cast_mul, Rat.cast_mul, ← poly_cast, ← poly_cast, ratAntideriv_eq]
  linarith only [H]

def quot (p : TaylorPanel) (c : ℚ) : List ℚ := ratQuotient c p.coeff 0

def cost (p : TaylorPanel) (c : ℚ) : ℚ :=
  p.err + (1/4 : ℚ) ^ p.coeff.length * |ratQuotientLast c p.coeff 0|

theorem quotient_bound {p : TaylorPanel} {i : ℕ}
    (hp : p.covers scaledF i) (c : ℚ) (hc : c ≠ 0) {x : ℝ}
    (hx : x ∈ Set.Icc (0:ℝ) (1/4)) (he : 1 ≤ |(c:ℝ) + x|) :
    |scaledF ((panelPoint i:ℝ)+x) / ((c:ℝ)+x) -
       polyValue (ratTranslate (quot p c)) x| ≤ (cost p c:ℝ) := by
  have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc
  have hn : (c : ℝ) + x ≠ 0 := abs_pos.mp (zero_lt_one.trans_le he)
  have H := quotient_error (c:ℝ) x (ratTranslate p.coeff) 0 hc'
  have hh := hp x hx
  rw [← ratTranslate_map] at hh
  unfold quot cost
  rw [ratQuotient_eq, Rat.cast_add, Rat.cast_mul, Rat.cast_pow, Rat.cast_abs,
    ratQuotientLast_eq, Rat.cast_zero, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  rw [div_sub' hn, abs_div]
  refine (div_le_self (abs_nonneg _) he).trans ?_
  rw [H, sub_zero, ←sub_sub]
  refine (abs_sub _ _).trans (add_le_add hh ?_)
  rw [abs_mul, abs_pow, abs_of_nonneg hx.1]
  have hlen : (ratTranslate p.coeff).length = p.coeff.length := by simp [ratTranslate]
  rw [hlen]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx.1 hx.2 _) (abs_nonneg _)

end Chen1715.Profile
end

end PartProfileCore

section PartProfilePanel

noncomputable section
namespace Chen1715.Profile

open ChenTriangle MeasureTheory

def segment (p : TaylorPanel) (a x y : ℚ) : ℚ :=
  primitive (quot p a) y - primitive (quot p a) x -
    (primitive (quot p (a-ratio)) y - primitive (quot p (a-ratio)) x) +
    (y-x) * (cost p a + cost p (a-ratio))

def piece (i : ℕ) (l r : ℚ) : ℚ :=
  segment (certifiedTaylor.upper i) (panelPoint i) (l-panelPoint i) (r-panelPoint i)

def Upper (l r w : ℚ) : Prop :=
  IntervalIntegrable kernel volume (l:ℝ) (r:ℝ) ∧
    (∫ s in (l:ℝ)..(r:ℝ), kernel s) ≤ (w:ℝ)

theorem Upper.add {a b c w v : ℚ} (h : Upper a b w) (g : Upper b c v) :
    Upper a c (w + v) := by
  refine ⟨h.1.trans g.1,?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals h.1 g.1, Rat.cast_add]
  exact add_le_add h.2 g.2

theorem kernel_int {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hb : b ≤ (ratio:ℝ) - 1) : IntervalIntegrable kernel volume a b := by
  have hs : ContinuousOn scaledF (Set.Icc a b) :=
    scaledF_cont.mono fun x hx => Set.mem_Ioi.mpr (by linarith [hx.1])
  have h : ContinuousOn kernel (Set.Icc a b) :=
    (hs.div continuousOn_id (fun x hx => by
      change x ≠ 0
      linarith [hx.1])).sub
    (hs.div (continuousOn_id.sub continuousOn_const) (fun x hx => by
      change x - (ratio:ℝ) ≠ 0
      linarith [hx.2]))
  exact h.intervalIntegrable_of_Icc hab

theorem pointwise {p : TaylorPanel} {i : ℕ} (hp : p.covers scaledF i)
    (a : ℚ) (ha : a = panelPoint i) (ha₀ : 1 ≤ a)
    {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) (1/4))
    (hb : (a:ℝ)+x ≤ (ratio:ℝ) - 1) :
    kernel ((a:ℝ)+x) ≤ polyValue (ratTranslate (quot p a)) x -
      polyValue (ratTranslate (quot p (a-ratio))) x +
        (↑(cost p a + cost p (a-ratio)) : ℝ) := by
  have ha' : 1 ≤ (a:ℝ) := by exact_mod_cast ha₀
  have hpos : 0 < a := zero_lt_one.trans_le ha₀
  have hneg : a - ratio ≠ 0 := by
    have : (a:ℝ) - (ratio:ℝ) ≠ 0 := by linarith [hx.1]
    exact_mod_cast this
  have HL := (abs_le.mp (quotient_bound hp a hpos.ne' hx
    (by rw [abs_of_nonneg (by linarith [hx.1] : 0 ≤ (a:ℝ)+x)]
        linarith [hx.1]))).2
  have HR := (abs_le.mp (quotient_bound hp (a-ratio) hneg hx
    (by rw [Rat.cast_sub, abs_of_neg (by linarith : (a:ℝ)-(ratio:ℝ)+x < 0)]
        linarith))).1
  rw [Rat.cast_sub, sub_add_eq_add_sub] at HR
  rw [← ha] at HL HR
  rw [Rat.cast_add]
  unfold kernel
  linarith only [HL,HR]

theorem segment_upper {p : TaylorPanel} {i : ℕ}
    (hp : p.covers scaledF i) (a : ℚ) (ha : a = panelPoint i)
    {x y : ℚ} (ha₀ : 1 ≤ a) (hx : 0 ≤ x) (hxy : x ≤ y)
    (hy : y ≤ 1/4) (hb : a+y ≤ ratio-1) :
    Upper (a+x) (a+y) (segment p a x y) := by
  have ha' : 1 ≤ (a:ℝ) := by exact_mod_cast ha₀
  have hx' : 0 ≤ (x:ℝ) := by exact_mod_cast hx
  have hxy' : (x:ℝ) ≤ (y:ℝ) := by exact_mod_cast hxy
  have hy' : (y:ℝ) ≤ 1/4 := by simpa using (Rat.cast_le (K := ℝ)).mpr hy
  have hb' : (a:ℝ)+(y:ℝ) ≤ (ratio:ℝ)-1 := by exact_mod_cast hb
  have HI := kernel_int (show 1 ≤ (a:ℝ)+(x:ℝ) by linarith)
    (add_le_add_right hxy' (a:ℝ)) hb'
  have HF : IntervalIntegrable (fun t : ℝ => kernel ((a:ℝ)+t)) volume (x:ℝ) (y:ℝ) :=
    by simpa using HI.comp_add_left (a:ℝ)
  have H₁ := (poly_continuous (ratTranslate (quot p a))).intervalIntegrable (μ := volume)
    (x:ℝ) (y:ℝ)
  have H₂ := (poly_continuous (ratTranslate (quot p (a-ratio)))).intervalIntegrable
    (μ := volume) (x:ℝ) (y:ℝ)
  have HC : IntervalIntegrable (fun _ : ℝ => (↑(cost p a + cost p (a-ratio)) : ℝ))
      volume (x:ℝ) (y:ℝ) := intervalIntegrable_const
  unfold Upper
  rw [Rat.cast_add, Rat.cast_add]
  refine ⟨HI, ?_⟩
  rw [← intervalIntegral.integral_comp_add_left kernel (a:ℝ)]
  refine (intervalIntegral.integral_mono_on hxy' HF ((H₁.sub H₂).add HC) ?_).trans ?_
  · intro t ht
    exact pointwise hp a ha ha₀ ⟨hx'.trans ht.1,ht.2.trans hy'⟩ (by linarith [ht.2])
  · rw [intervalIntegral.integral_add (H₁.sub H₂) HC, intervalIntegral.integral_sub H₁ H₂,
      poly_segment, poly_segment, intervalIntegral.integral_const, smul_eq_mul]
    unfold segment
    push_cast
    exact le_rfl

theorem piece_upper {i : ℕ} {l r w : ℚ}
    (h : i < 56 ∧ 1 ≤ panelPoint i ∧ panelPoint i ≤ l ∧ l ≤ r ∧
      r ≤ panelPoint i + 1/4 ∧ r ≤ ratio-1 ∧ piece i l r ≤ w) :
    Upper l r w := by
  obtain ⟨hi,ha,hl,hord,hr,hb,hw⟩ := h
  have H := segment_upper (TaylorTable.checked certifiedTaylor_ok hi).1 (panelPoint i) rfl
    (x := l - panelPoint i) (y := r - panelPoint i)
    ha (sub_nonneg.mpr hl) (sub_le_sub_right hord (panelPoint i))
    (by linarith) (by linarith)
  simp only [add_sub_cancel] at H
  exact ⟨H.1,H.2.trans (Rat.cast_le.mpr hw)⟩

end Chen1715.Profile
end

end PartProfilePanel

section PartProfileMark

noncomputable section
namespace Chen1715.Profile

open ChenTriangle Chen1715.Base BuchstabSwitching

 

set_option maxHeartbeats 1000000 in
private theorem panel5 : Upper (12419/5250) (5/2) (1972909899/10000000000) :=
  piece_upper (i := 5) (by decide +kernel)

set_option maxHeartbeats 1000000 in
private theorem panel6 : Upper (5/2) (11/4) (7250892901/20000000000) :=
  piece_upper (i := 6) (by decide +kernel)

set_option maxHeartbeats 1000000 in
private theorem panel7 : Upper (11/4) 3 (1448511417/4000000000) :=
  piece_upper (i := 7) (by decide +kernel)

set_option maxHeartbeats 1000000 in
private theorem panel8 : Upper 3 (13/4) (36944895219/100000000000) :=
  piece_upper (i := 8) (by decide +kernel)

set_option maxHeartbeats 1000000 in
private theorem panel9 : Upper (13/4) (7/2) (39089367731/100000000000) :=
  piece_upper (i := 9) (by decide +kernel)

set_option maxHeartbeats 1000000 in
private theorem panel10 : Upper (7/2) (15/4) (42775235379/100000000000) :=
  piece_upper (i := 10) (by decide +kernel)

set_option maxHeartbeats 1000000 in
private theorem panel11 : Upper (15/4) 4 (9648911941/20000000000) :=
  piece_upper (i := 11) (by decide +kernel)

set_option maxHeartbeats 1000000 in
private theorem panel12 : Upper 4 (17/4) (2807134593/5000000000) :=
  piece_upper (i := 12) (by decide +kernel)

set_option maxHeartbeats 1000000 in
private theorem panel13 : Upper (17/4) (9/2) (67832404107/100000000000) :=
  piece_upper (i := 13) (by decide +kernel)

set_option maxHeartbeats 1000000 in
private theorem panel14 : Upper (9/2) (23809/5250) (2692892533/25000000000) :=
  piece_upper (i := 14) (by decide +kernel)

theorem mark :
    (∫ μ in z..b, buchstabF cBuchstab ((dMark - μ) / z) *
      Real.exp (-Real.eulerMascheroniConstant) / (2*z*μ)) ≤ 3.38975 := by
  have H := ((((((((panel5.add panel6).add panel7).add panel8).add panel9).add panel10).add
    panel11).add panel12).add panel13).add panel14
  have Hl : (dMark-b)/z = (↑((12419/5250):ℚ):ℝ) := by norm_num [dMark,b,z]
  have Hr : (dMark-z)/z = (↑((23809/5250):ℚ):ℝ) := by norm_num [dMark,z]
  rw [transform,Hl,Hr]
  have hd : 0 < dMark := by norm_num [dMark]
  refine (mul_le_mul_of_nonneg_left H.2 (by positivity : 0 ≤ 1/(2*dMark))).trans ?_
  norm_num [dMark]

end Chen1715.Profile
end

end PartProfileMark

section PartProfileLimit

noncomputable section
namespace Chen1715.Profile

open Chen1715.Base ChenCore BuchstabSwitching Filter Finset Real
open scoped Topology

theorem z_pos : 0 < z := by norm_num [z]
theorem z_lt_b : z < b := by norm_num [z,b]
theorem b_lt_dMark : b < dMark := by norm_num [b,dMark]

theorem marks_eq {X : ℕ} (h : 2 < (X:ℝ)^z) :
    marks X = ChenMertens.primeBin X z b := by
  ext r
  rw [ChenMertens.mem_primeBin_iff]
  simp only [marks,TwinSwitch.Sieve.largePrimes,siftPrimes,mem_filter,mem_range,Nat.lt_ceil,
    mul_one]
  constructor
  · rintro ⟨⟨hb,hp,_,_⟩,hz⟩
    exact ⟨hp,hz,hb⟩
  · rintro ⟨hp,hz,hb⟩
    have hr : 2 < r := by exact_mod_cast h.trans_le hz
    exact ⟨⟨hb,hp,hr,fun hd => hr.not_ge (Nat.le_of_dvd (by decide) hd)⟩,hz⟩

theorem marks_large {X r : ℕ} (hr : r ∈ marks X) : 2 < r :=
  (mem_filter.mp (mem_filter.mp hr).1).2.2.1

theorem marks_size {X r : ℕ} (hX : 2 ≤ X) (hr : r ∈ marks X) :
    Base.size X r ∈ Set.Icc z b := by
  have hp : r ∈ ChenMertens.primeBin X z b := by
    have h := mem_filter.mp (mem_filter.mp hr).1
    exact ChenMertens.mem_primeBin_iff.mpr ⟨h.2.1,(mem_filter.mp hr).2,
      Nat.lt_ceil.mp (mem_range.mp h.1)⟩
  have h := ChenMertens.log_div_log_mem_Ico_of_mem_primeBin hX hp
  exact ⟨h.1,h.2.le⟩

theorem weighted_sum {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc z b)) :
    Tendsto (fun X : ℕ => ∑ r ∈ marks X, chenG r * f (Base.size X r))
      atTop (𝓝 (∫ t in z..b, 1/t * f t)) := by
  have hG : ContinuousOn (fun p : ℝ × ℝ => f p.2) ({0} ×ˢ Set.Icc z b) :=
    hf.comp continuous_snd.continuousOn (fun _ hp => hp.2)
  have hlim := (tendsto_rpow_atTop z_pos).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N₀,hN⟩ := ChenMertens.primeBin_weighted_sum_uniform z_pos z_lt_b
    (G := fun _ t => f t) isCompact_singleton hG 0 (ε/2) (half_pos hε)
  filter_upwards [eventually_ge_atTop N₀, eventually_ge_atTop (1:ℕ),
    hlim.eventually (eventually_gt_atTop 2)] with X hX hX₁ hh
  have h := (hN X 1 ∅ 0 (Set.mem_singleton 0) hX le_rfl (by simpa using hX₁)
    (by simp)).1
  rw [Real.dist_eq]
  rw [← marks_eq hh] at h
  refine lt_of_le_of_lt (le_trans ?_ h) (half_lt_self hε)
  have he : (∑ r ∈ marks X, chenG r * f (Base.size X r)) =
      ∑ r ∈ marks X, 1/((r:ℝ)-1) * f (log r / log X) := by
    apply sum_congr rfl
    intro r hr
    rw [chenG,ite_eq_left (marks_large hr),Base.size]
  exact le_of_eq (congrArg (fun s : ℝ => |s - (∫ t in z..b, 1/t * f t)|) he)

theorem total_weight :
    Tendsto (fun X : ℕ => ∑ r ∈ marks X, chenG r)
      atTop (𝓝 (∫ t in z..b, (1:ℝ)/t)) := by
  simpa using weighted_sum (f := fun _ => 1) continuousOn_const

def price (t : ℝ) : ℝ :=
  buchstabF cBuchstab ((dMark - t) / z) * exp (-eulerMascheroniConstant) / (2*z)

def priceIntegral : ℝ := ∫ t in z..b, 1/t * price t

theorem price_continuous : ContinuousOn price (Set.Icc z b) := by
  have hg : ContinuousOn (fun t => (dMark-t)/z) (Set.Icc z b) :=
    (continuous_const.sub continuous_id).continuousOn.div_const z
  exact ((buchstabF_continuousOn cBuchstab).comp hg (fun t ht =>
      Set.mem_Ioi.mpr (div_pos (sub_pos.mpr (ht.2.trans_lt b_lt_dMark)) z_pos))).mul
    continuousOn_const |>.div_const _

theorem price_limit :
    Tendsto (fun X : ℕ => ∑ r ∈ marks X, chenG r * price (Base.size X r))
      atTop (𝓝 priceIntegral) :=
  weighted_sum price_continuous

theorem price_le : priceIntegral ≤ 3.38975 := by
  refine le_trans (le_of_eq ?_) mark
  unfold priceIntegral
  apply intervalIntegral.integral_congr
  intro t _
  unfold price
  ring

end Chen1715.Profile
end

end PartProfileLimit

section PartProfileLevel

noncomputable section
namespace Chen1715.Profile

open Chen1715.Base ChenCore BuchstabSwitching Filter Finset Real
open scoped Topology

def rounding (X : ℕ) : ℝ := log 2 / log X

theorem rounding_limit : Tendsto rounding atTop (𝓝 0) :=
  (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_div_atTop _

theorem dyad_size {X r : ℕ} (hX : 1 < (X:ℝ)) (hr : 0 < r) :
    Base.size X r ≤ dyad X r ∧ dyad X r ≤ Base.size X r + rounding X := by
  have h₁ : (2:ℝ) ^ (Nat.log 2 r) ≤ (r:ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 hr.ne'
  have h₂ : (r:ℝ) < (2:ℝ) ^ (Nat.log 2 r + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (b := 2) (by decide) r
  have h₃ := log_le_log (by positivity) h₁
  have h₄ := log_le_log (Nat.cast_pos.mpr hr) h₂.le
  rw [log_pow] at h₃
  rw [log_pow, Nat.cast_add, Nat.cast_one] at h₄
  unfold Base.size dyad tag rounding
  rw [← add_div]
  exact ⟨div_le_div_of_nonneg_right h₄ (log_pos hX).le,
    div_le_div_of_nonneg_right (by linarith only [h₃]) (log_pos hX).le⟩

theorem floor_guard {X : ℕ} (hX : 1 < (X:ℝ)) {d : ℝ} (hd : 0 < d) :
    let D := (⌊(X:ℝ)^d⌋₊ : ℝ)
    0 < D ∧ d - rounding X ≤ log D / log X ∧ log D / log X ≤ d := by
  intro D
  have hL := log_pos hX
  have hn := zero_lt_one.trans hX
  have hy := one_lt_rpow hX hd
  have hD : 1 ≤ D := by
    unfold D
    exact_mod_cast (show 1 ≤ ⌊(X:ℝ)^d⌋₊ from Nat.floor_pos.mpr hy.le)
  have hDp := zero_lt_one.trans_le hD
  have hu := log_le_log hDp (Nat.floor_le (zero_le_one.trans hy.le))
  have hv : (X:ℝ)^d < D+1 := Nat.lt_floor_add_one _
  have hl := log_le_log (zero_lt_one.trans hy)
    (show (X:ℝ)^d ≤ 2*D by linarith only [hv,hD])
  rw [log_rpow hn] at hu
  rw [log_rpow hn,log_mul (by norm_num : (2:ℝ) ≠ 0) hDp.ne'] at hl
  refine ⟨hDp,?_,(div_le_iff₀ hL).mpr hu⟩
  rw [rounding,sub_le_iff_le_add,← add_div,le_div_iff₀ hL]
  linarith only [hl]

def markRatio (X r : ℕ) : ℝ :=
  log (markLevel X (Nat.log 2 r)) / log ((X:ℝ)^z)

def lowerRatio (X : ℕ) : ℝ := log (lowerLevel X) / log ((X:ℝ)^z)

theorem lowerRatio_limit : Tendsto lowerRatio atTop (𝓝 (dLower / z)) := by
  have hl := ((rounding_limit.const_sub dLower).div_const z)
  rw [sub_zero] at hl
  have h : ∀ᶠ X : ℕ in atTop, (dLower-rounding X)/z ≤ lowerRatio X ∧
      lowerRatio X ≤ dLower/z := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1:ℝ))]
      with X hX
    change 1 < (X:ℝ) at hX
    have hf := (floor_guard hX (d := dLower) (by norm_num [dLower])).2
    unfold lowerRatio lowerLevel
    rw [log_rpow (zero_lt_one.trans hX), mul_comm z, ← div_div]
    exact ⟨div_le_div_of_nonneg_right hf.1 z_pos.le,
      div_le_div_of_nonneg_right hf.2 z_pos.le⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds (h.mono fun _ H => H.1) (h.mono fun _ H => H.2)

theorem mark_window :
    ∀ᶠ X : ℕ in atTop, ∀ r ∈ marks X,
      (X:ℝ)^z ≤ (markLevel X (Nat.log 2 r):ℝ) ∧
      markRatio X r ∈ Set.Icc 2 6 ∧
      (dMark-Base.size X r)/z ∈ Set.Icc 2 6 ∧
      |markRatio X r - (dMark-Base.size X r)/z| ≤ 2 * rounding X / z := by
  filter_upwards [eventually_ge_atTop (2:ℕ),
    rounding_limit.eventually (eventually_lt_nhds (show (0:ℝ)<1/100 by norm_num))]
    with X hX hrnd
  intro r hr
  have hx : 1 < (X:ℝ) := by exact_mod_cast (show 1 < X by omega)
  have hs := marks_size hX hr
  have hD := dyad_size hx (show 0 < r by have := marks_large hr; omega)
  have hm : 0 < dMark - dyad X r := by
    have hb := hs.2
    norm_num [b,dMark] at hb ⊢
    linarith only [hrnd,hb,hD.2]
  have hf := floor_guard hx hm
  change 0 < (markLevel X (Nat.log 2 r):ℝ) ∧
    dMark-dyad X r-rounding X ≤ log (markLevel X (Nat.log 2 r)) / log X ∧
    log (markLevel X (Nat.log 2 r)) / log X ≤ dMark-dyad X r at hf
  have h₁ : 2*z ≤ log (markLevel X (Nat.log 2 r)) / log X := by
    have hb := hs.2
    have h := hf.2.1
    norm_num [z,b,dMark] at hb h ⊢
    linarith only [h,hb,hD.2,hrnd]
  have h₂ : dMark-Base.size X r ≤ 6*z := by
    have hh := hs.1
    norm_num [z,dMark] at hh ⊢
    linarith only [hh]
  have h₃ : log (markLevel X (Nat.log 2 r)) / log X ≤ dMark-Base.size X r :=
    hf.2.2.trans (sub_le_sub_left hD.1 _)
  have h₄ : 0 ≤ rounding X := div_nonneg (log_pos (by norm_num : (1:ℝ)<2)).le (log_pos hx).le
  refine ⟨?_,?_⟩
  · apply (log_le_log_iff (rpow_pos_of_pos (zero_lt_one.trans hx) z) hf.1).mp
    rw [log_rpow (zero_lt_one.trans hx)]
    exact (le_div_iff₀ (log_pos hx)).mp (le_trans (by linarith only [z_pos]) h₁)
  unfold markRatio
  rw [log_rpow (zero_lt_one.trans hx), mul_comm z, ← div_div]
  refine ⟨⟨(le_div_iff₀ z_pos).mpr h₁,(div_le_iff₀ z_pos).mpr (h₃.trans h₂)⟩,
    ⟨(le_div_iff₀ z_pos).mpr (h₁.trans h₃),(div_le_iff₀ z_pos).mpr h₂⟩,?_⟩
  rw [← sub_div,abs_div,abs_of_pos z_pos]
  apply div_le_div_of_nonneg_right _ z_pos.le
  exact abs_le.mpr ⟨by linarith only [hf.2.1,hD.2],by linarith only [h₃,h₄]⟩

end Chen1715.Profile
end

end PartProfileLevel
