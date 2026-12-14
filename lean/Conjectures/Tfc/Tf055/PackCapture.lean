import Conjectures.Tfc.Tf055.PackNullPeak
import Conjectures.Tfc.Tf055.PackBarrierEnd
import Conjectures.Tfc.Tf055.PackWeakBound
import Mathlib
import Conjectures.Tfc.Tf055.PackTwoSided

-- Conjectures.Tfc.Tf055.SubHigh
section UnitConjecturesTfcTf055SubHigh
noncomputable section
open MeasureTheory Metric Set Filter Topology TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
namespace TF55
variable {N : ℕ} {m δ : ℝ}

theorem subHigh {q a b : ℝ} {h : ℕ → Profile N}
    (hn : 2 ≤ N) (hq : (N:ℝ)<q) (ha : 0<a) (hb : 0<b)
    (hh : ∀ i, Dot042.Domain m (h i))
    (hu : ∀ i, ∀ᵐ x ∂volume, |h i x| ≤ wt q x)
    (ht : Tendsto (fun i=>massL2 (h i)) atTop (𝓝 0))
    (he : ∀ᶠ i in atTop, SubEq m q a b 1 (h i)) {δ : ℝ} (hd : 0<δ) :
    ∀ᶠ i in atTop, ∀ᵐ x ∂volume, h i x ≤ δ := by
  let g := fun i x=>max 0 (h i x-δ)
  have hg (i) : Dot042.Domain m (g i) := truncDomain (hh i) hd.le
  have hq0 : 0 ≤ q := (Nat.cast_nonneg _).trans hq.le
  filter_upwards [he,high hn hd hh hg (fun _ _=>rfl) ht (b+2)] with i hi hs
  have gn (x : Space N) : 0 ≤ g i x := le_max_left _ _
  have ht' : ∀ᵐ x ∂volume, 0 ≤ g i x ∧ g i x ≤ wt q x ∧ (0 < g i x → 0 ≤ h i x) := by
    filter_upwards [hu i] with x hx
    refine ⟨gn x,max_le (wt_pos q x).le
      ((sub_le_self _ hd.le).trans ((le_abs_self _).trans hx)),?_⟩
    intro hpos
    have hgt := (lt_max_iff.mp hpos).resolve_left (lt_irrefl _)
    exact hd.le.trans (sub_pos.mp hgt).le
  obtain ⟨ig,iw,_,_⟩ := testInt hq (hh i).l2 (hg i).l2 (hu i)
    (ht'.mono fun _ h=>⟨h.1,h.2.1⟩)
  have hw : (∫ x, wt N x*g i x) ≤ ∫ x,g i x := by
    apply integral_mono iw ig
    intro x
    exact mul_le_of_le_one_left (gn x) (wt_le (Nat.cast_nonneg _) x)
  have hu' : Dot042.dot (h i) (g i) ≤ ∫ x,g i x := by
    apply integral_mono_ae (f:=fun x=>h i x*g i x) ((hh i).l2.integrable_mul (hg i).l2) ig
    filter_upwards [hu i] with x hx
    exact mul_le_of_le_one_left (gn x) ((le_abs_self _).trans (hx.trans (wt_le hq0 x)))
  have hp : 0 ≤ ∫ x, wt N x / wt q x * h i x * g i x := by
    apply integral_nonneg_of_ae
    filter_upwards [ht'] with x hx
    rcases hx.1.eq_or_lt with hz|hz
    · rw [←hz,mul_zero]; exact le_rfl
    exact mul_nonneg (mul_nonneg (div_nonneg (wt_pos _ _).le (wt_pos _ _).le)
      (hx.2.2 hz)) hx.1
  have hz : (∫ x,g i x) = 0 := by
    apply le_antisymm _ (integral_nonneg gn)
    linarith only [mul_nonneg ha.le hp,mul_le_mul_of_nonneg_left hu' hb.le,hw,hs,hi _ (hg i) ht']
  filter_upwards [(integral_eq_zero_iff_of_nonneg gn ig).mp hz] with x hx
  exact sub_nonpos.mp ((le_max_right 0 (h i x-δ)).trans_eq hx)
end TF55
end
end UnitConjecturesTfcTf055SubHigh

-- Conjectures.Tfc.Tf055.Relative
section UnitConjecturesTfcTf055Relative
noncomputable section
open MeasureTheory TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Filter Set Topology
open scoped ENNReal
open Dot042 (Domain dot)
namespace TF55
variable {N : ℕ} {m q a b C δ : ℝ} {f g h R : Profile N}

theorem relative (hn : 2 ≤ N) (hm : 1 < m) (hu : m < 2) (hq : (N:ℝ) < q)
    (ha : 0<a) (hb : 0<b) {h : ℕ → Profile N} (hh : ∀ i, Domain m (h i))
    (hd : ∀ i, ∀ᵐ x ∂volume, |h i x| ≤ wt q x)
    (ht : Tendsto (fun i=>massL2 (h i)) atTop (𝓝 0))
    (hw : ∀ ε:ℝ, 0<ε → ∀ᶠ i in atTop, WeakBound m q a b ε (h i))
    {δ : ℝ} (hd' : 0<δ) : ∀ᶠ i in atTop, ∀ᵐ x ∂volume, h i x ≤ δ*wt q x := by
  obtain ⟨A,B,hA,hB,he⟩ := toSub hn hm hu hq ha hb hh hd ht hw
  obtain ⟨η,hη,hbound⟩ := barrierEnd hn hm hq hA hB hd'
  filter_upwards [subHigh hn hq hA hB hh hd ht (he _ one_pos) hη,he (A*δ/2) (by positivity)]
    with i hi hi'
  exact hbound _ (hh i) (hd i) hi' hi

end TF55
end
end UnitConjecturesTfcTf055Relative

-- Conjectures.Tfc.Tf055.Secant
section UnitConjecturesTfcTf055Secant
open Real
noncomputable section
namespace TF55

def response (m t J L x : ℝ) := (J-L)*x+L*x^(m-1)+t*(x*Real.log x)

private theorem powerSlope {s B w x y : ℝ} (hs : 0 < s) (hu : s < 1)
    (hB : 0 < B) (hw : 0 < w) (hy : 0 < y) (hx : x ≤ B*w) (h : y ≤ x) :
    s*B^(s-1)*(w^s/w)*(x-y) ≤ x^s-y^s := by
  rcases h.eq_or_lt with e|e
  · simp [e]
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope (fun u : ℝ => u^s)
    (fun u => s*u^(s-1)) e (Real.continuous_rpow_const hs.le).continuousOn
    (fun _ hu => Real.hasDerivAt_rpow_const (Or.inl (hy.trans hu.1).ne'))
  have hh := Real.rpow_le_rpow_of_nonpos (hy.trans hz.1) (hz.2.le.trans hx) (sub_nonpos.mpr hu.le)
  rw [Real.mul_rpow hB.le hw.le, Real.rpow_sub_one hw.ne'] at hh
  rw [← (eq_div_iff (sub_pos.mpr e).ne').mp he, mul_assoc s]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hs.le) (sub_nonneg.mpr h)

private theorem logFloor {s b t a : ℝ} (hu : s < 1)
    (hb : 0 < b) (ht : 0 < t) (ha : 0 < a) :
    ∃ C : ℝ, ∀ w y : ℝ, 0 < w → b*w ≤ y → -a*(w^s/w)-C ≤ t*log y := by
  let d := a*(1-s)/t
  have hp := sub_pos.mpr hu
  have hd : 0 < d := by unfold d; positivity
  refine ⟨-(t*log b + t*(1+log d)/(1-s)),?_⟩
  intro w y hw hy
  have h := Real.log_le_sub_one_of_pos (mul_pos hd (Real.rpow_pos_of_pos hw (s-1)))
  rw [Real.log_mul hd.ne' (Real.rpow_pos_of_pos hw _).ne', Real.log_rpow hw,
    Real.rpow_sub_one hw.ne'] at h
  have h1 := mul_le_mul_of_nonneg_left h ht.le
  have h2 := mul_le_mul_of_nonneg_left (Real.log_le_log (mul_pos hb hw) hy) ht.le
  rw [Real.log_mul hb.ne' hw.ne'] at h2
  have E : t * d = a*(1-s) := by unfold d; field_simp
  rw [mul_sub t _ 1,←mul_assoc t d,E] at h1
  apply le_trans _ h2
  rw [sub_neg_eq_add,←add_assoc]
  have h3 : t*(1+log d)/(1-s) ≤ t*log w + a*(w^s/w) :=
    (div_le_iff₀ hp).mpr (by linarith only [h1])
  linarith only [h3]

private theorem fixedSlope {m t J L b B : ℝ} (hm : 1 < m) (hu : m < 2)
    (ht : 0 < t) (hL : 0 < L) (hb : 0 < b) (hB : 0 < B) :
    ∃ a c : ℝ, 0 < a ∧ 0 < c ∧ ∀ w x y : ℝ, 0 < w → x≤B*w → b*w≤y → y≤x →
      a*(w^(m-1)/w)*(x-y) ≤ response m t J L x - response m t J L y + c*(x-y) := by
  let s := m-1
  have hs : 0 < s := sub_pos.mpr hm
  have hs' : s < 1 := by unfold s; linarith
  let a := L*s*B^(s-1)/2
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨C,hC⟩ := logFloor hs' hb ht ha
  refine ⟨a,|C-J+L|+1,ha,by positivity,?_⟩
  intro w x y hw hx hy h
  have py := (mul_pos hb hw).trans_le hy
  have he := mul_le_mul_of_nonneg_left (powerSlope hs hs' hB hw py hx h) hL.le
  have h1 := mul_le_mul_of_nonneg_right (hC w y hw hy) (sub_nonneg.mpr h)
  have h2 := mul_le_mul_of_nonneg_left (Real.log_le_log py h) (mul_pos ht (py.trans_le h)).le
  have h3 := mul_le_mul_of_nonneg_right ((le_abs_self (C-J+L)).trans (lt_add_one _).le)
    (sub_nonneg.mpr h)
  unfold response
  unfold a at *
  unfold s at *
  linarith only [he,h1,h2,h3]

private theorem parameterCost {s B : ℝ} (hs : 0 < s) (hu : s < 1) (hB : 0 < B) :
    ∃ K : ℝ, 0 < K ∧ ∀ w x : ℝ, 0 < w → w ≤ 1 → 0 < x → x ≤ B*w →
      x + x + x^s + |x*log x| ≤ K*w^s := by
  have hd := sub_pos.mpr hu
  refine ⟨B+B+B^s+(B*B+B^s/(1-s)),by positivity,?_⟩
  intro w x hw hw' hx hx'
  have ux := hx'.trans (mul_le_of_le_one_right hB.le hw')
  have h1 : x ≤ B*w^s := hx'.trans (mul_le_mul_of_nonneg_left
    (by simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge hw hw' hu.le) hB.le)
  have h2 := Real.rpow_le_rpow hx.le hx' hs.le
  rw [Real.mul_rpow hB.le hw.le] at h2
  have h3 : |x*log x| ≤ (B*B+B^s/(1-s))*w^s := by
    have hlo := Real.log_le_rpow_div (inv_nonneg.mpr hx.le) hd
    rw [Real.log_inv, Real.inv_rpow hx.le, ← Real.rpow_neg hx.le,
      show -(1-s)=s-1 by ring, Real.rpow_sub_one hx.ne'] at hlo
    have hhi := (Real.log_le_sub_one_of_pos hx).trans (by linarith : x-1 ≤ B)
    rw [abs_le, add_mul, div_mul_eq_mul_div]
    have hp := div_nonneg (mul_nonneg (Real.rpow_nonneg hB.le s)
      (Real.rpow_nonneg hw.le s)) hd.le
    constructor
    · have hl : -(x*log x) ≤ x^s/(1-s) := by
        apply (le_div_iff₀ hd).mpr
        have he := (le_div_iff₀ hx).mp ((le_div_iff₀ hd).mp hlo)
        linarith only [he]
      linarith only [hl,div_le_div_of_nonneg_right h2 hd.le,
        mul_nonneg (mul_self_nonneg B) (Real.rpow_nonneg hw.le s)]
    · linarith only [mul_le_mul_of_nonneg_left hhi hx.le,
        mul_le_mul_of_nonneg_right h1 hB.le,hp]
  linarith only [h1,h2,h3]

private theorem paramDiff {m t J L t' J' L' x δ : ℝ}
    (hx : 0 < x) (ht : |t'-t| < δ) (hj : |J'-J| < δ) (hl : |L'-L| < δ) :
    |response m t' J' L' x - response m t J L x| ≤
      δ*(x+x+x^(m-1)+|x*log x|) := by
  rw [show response m t' J' L' x - response m t J L x =
    ((J'-J)*x-(L'-L)*x)+(L'-L)*x^(m-1)+(t'-t)*(x*log x) by unfold response; ring,
    mul_add δ, mul_add δ, mul_add δ]
  apply (abs_add_le _ _).trans
  apply add_le_add
  · apply (abs_add_le _ _).trans
    apply add_le_add
    · apply (abs_sub _ _).trans
      rw [abs_mul,abs_mul,abs_of_pos hx]
      exact add_le_add (mul_le_mul_of_nonneg_right hj.le hx.le)
        (mul_le_mul_of_nonneg_right hl.le hx.le)
    rw [abs_mul,abs_of_pos (Real.rpow_pos_of_pos hx _)]
    exact mul_le_mul_of_nonneg_right hl.le (by positivity)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right ht.le (abs_nonneg _)

theorem secant {m t J L b B : ℝ} (hm : 1 < m) (hu : m < 2)
    (ht : 0 < t) (hL : 0 < L) (hb : 0 < b) (hB : 0 < B) :
    ∃ a c : ℝ, 0 < a ∧ 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ t₁ J₁ L₁ t₂ J₂ L₂ : ℝ, |t₁-t| < δ → |J₁-J| < δ → |L₁-L| < δ →
        |t₂-t| < δ → |J₂-J| < δ → |L₂-L| < δ →
      ∀ w x y : ℝ, 0 < w → w ≤ 1 → b*w ≤ x → x ≤ B*w → b*w ≤ y → y ≤ B*w → y ≤ x →
        a*(w^(m-1)/w)*(x-y) ≤ response m t₁ J₁ L₁ x - response m t₂ J₂ L₂ y +
          c*(x-y) + ε*w^(m-1) := by
  obtain ⟨a,c,ha,hc,h⟩ := fixedSlope (J:=J) hm hu ht hL hb hB
  obtain ⟨K,hK,hk⟩ := parameterCost (sub_pos.mpr hm) (by linarith : m-1 < 1) hB
  refine ⟨a,c,ha,hc,?_⟩
  intro ε hε
  let δ := ε/(2*K)
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hd,?_⟩
  intro t₁ J₁ L₁ t₂ J₂ L₂ ht₁ hj₁ hl₁ ht₂ hj₂ hl₂ w x y hw hw' hx hx' hy hy' hxy
  have px := (mul_pos hb hw).trans_le hx
  have py := (mul_pos hb hw).trans_le hy
  have h1 := (paramDiff (m:=m) px ht₁ hj₁ hl₁).trans
    (mul_le_mul_of_nonneg_left (hk w x hw hw' px hx') hd.le)
  have h2 := (paramDiff (m:=m) py ht₂ hj₂ hl₂).trans
    (mul_le_mul_of_nonneg_left (hk w y hw hw' py hy') hd.le)
  have eq : 2*(δ*(K*w^(m-1))) = ε*w^(m-1) := by unfold δ; field_simp
  linarith only [h w x y hw hx' hy hxy,(abs_le.mp h1).1,(abs_le.mp h2).2,eq]

end TF55
end
end UnitConjecturesTfcTf055Secant

-- Conjectures.Tfc.Tf055.CaptureSeq
section UnitConjecturesTfcTf055CaptureSeq
noncomputable section
open MeasureTheory Filter Topology TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Tf051Proof
open Dot042 (Domain mixed dot testPair)
namespace TF55

theorem capSide {N : ℕ} {p t₀ E b B : ℝ} {t r : ℕ → ℝ} {u v : ℕ → Profile N}
    (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0<t₀) (hb : 0<b) (hB : 0<B)
    (tp : ∀ i, 0<t i) (rp : ∀ i, 0<r i)
    (tt : Tendsto t atTop (𝓝 t₀)) (tr : Tendsto r atTop (𝓝 t₀))
    (tu : Tendsto (fun i=>J (t i) (u i)) atTop (𝓝 E))
    (tv : Tendsto (fun i=>J (r i) (v i)) atTop (𝓝 E))
    (hu' : ∀ i, Champion p (t i) (u i)) (hv' : ∀ i, Champion p (r i) (v i))
    (ub : ∀ i, ∀ᵐ x ∂volume, b*wt ((N:ℝ)/(2/p-1)) x ≤ u i x ∧ u i x ≤ B*wt ((N:ℝ)/(2/p-1)) x)
    (vb : ∀ i, ∀ᵐ x ∂volume, b*wt ((N:ℝ)/(2/p-1)) x ≤ v i x ∧ v i x ≤ B*wt ((N:ℝ)/(2/p-1)) x)
    (ts : Tendsto (fun i=>massL2 (u i-v i)) atTop (𝓝 0)) (ε : ℝ) (hep : 0<ε) :
    ∀ᶠ i in atTop, ∀ᵐ x ∂volume, u i x-v i x ≤ ε*wt ((N:ℝ)/(2/p-1)) x := by
  obtain ⟨hm,hm'⟩ := indices hp hu
  let q := (N:ℝ)/(2/p-1)
  have hN : (0:ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hq : (N:ℝ)<q := by
    apply (lt_div_iff₀ (sub_pos.mpr hm)).mpr
    nlinarith
  have ewt (x : Space N) : (wt q x)^(2/p-1)=wt N x := by
    unfold wt q
    rw [←Real.rpow_mul (by positivity : 0 ≤ 1+‖x‖),neg_mul,div_mul_cancel₀ _ (sub_pos.mpr hm).ne']
  let D := 2*B
  have hD : 0<D := by unfold D; positivity
  let d (i : ℕ) (x : Space N) := D⁻¹*(u i x-v i x)
  have hd (i : ℕ) : Domain (2/p) (d i) :=
    ((capDomain (hu' i)).sub (capDomain (hv' i))).scale D⁻¹
  have he (i : ℕ) (x : Space N) : D*d i x = u i x-v i x := mul_inv_cancel_left₀ hD.ne' _
  have bd (i : ℕ) : ∀ᵐ x ∂volume, |d i x| ≤ wt q x := by
    filter_upwards [ub i,vb i] with x hx hy
    apply (mul_le_mul_iff_right₀ hD).mp
    rw [←abs_of_pos hD,←abs_mul,he,abs_of_pos hD]
    have hx' : 0 ≤ u i x := (mul_pos hb (wt_pos q x)).le.trans hx.1
    have hy' : 0 ≤ v i x := (mul_pos hb (wt_pos q x)).le.trans hy.1
    have ux : u i x ≤ B*wt q x := hx.2
    have vx : v i x ≤ B*wt q x := hy.2
    unfold D
    exact abs_le.mpr ⟨by linarith only [ux,vx,hx',hy'],by linarith only [ux,vx,hx',hy']⟩
  have td : Tendsto (fun i=>massL2 (d i)) atTop (𝓝 0) := by
    have tdm := ts.const_mul (D⁻¹ ^ 2)
    rw [mul_zero] at tdm
    exact tdm.congr (fun i=>(P2Mass.massL2_amplitude D⁻¹ (u i-v i)).symm)
  have hL : 0<capL N p t₀ := by
    unfold capL liftA
    have hden := sub_pos.mpr hm'
    have mp := zero_lt_one.trans hm
    positivity
  obtain ⟨a,c,ha,hc,hsec⟩ := secant (J:=E) hm hm' ht hL hb hB
  have tl {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 t₀)) :
      Tendsto (fun i=>capL N p (s i)) atTop (𝓝 (capL N p t₀)) :=
    (((hs.add_const (2/(N:ℝ))).div_const (2-2/p)).const_mul (2/p)).div_const 2
  have hw (η : ℝ) (hη : 0<η) : ∀ᶠ i in atTop, WeakBound (2/p) q a c η (d i) := by
    obtain ⟨δ,hδ,hs⟩ := hsec (D*η) (mul_pos hD hη)
    have close {s : ℕ → ℝ} {z : ℝ} (hz : Tendsto s atTop (𝓝 z)) :
        ∀ᶠ i in atTop, |s i-z| < δ := by
      simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp hz δ hδ)
    filter_upwards [close tt,close tu,close (tl tt),close tr,close tv,close (tl tr)]
      with i i1 i2 i3 i4 i5 i6
    refine capWeak hn hp hu hq (tp i) (rp i) hD (hu' i) (hv' i) (hd i) (he i) (bd i) ?_
    filter_upwards [ub i,vb i] with x hx hy
    intro yx
    have step := hs _ _ _ _ _ _ i1 i2 i3 i4 i5 i6 (wt q x) (u i x) (v i x)
      (wt_pos q x) (wt_le (hN.trans hq).le x) hx.1 hx.2 hy.1 hy.2 yx
    rw [ewt] at step
    exact step
  filter_upwards [relative hn hm hm' hq ha hc hd bd td hw (div_pos hep hD)] with i hi
  filter_upwards [hi] with x hx
  have h := mul_le_mul_of_nonneg_left hx hD.le
  rw [he,←mul_assoc,mul_div_cancel₀ _ hD.ne'] at h
  exact h

end TF55
end
end UnitConjecturesTfcTf055CaptureSeq

-- Conjectures.Tfc.Tf055.CostLimit
section UnitConjecturesTfcTf055CostLimit
open MeasureTheory TfcTf000 AlphaZero CriticalProfile Tf051Proof Filter Topology Set Real
open scoped ENNReal
namespace TF55

-- Adapted from Tf045.Collision.extractPoint.
private theorem aePoint {N : ℕ} {f : Profile N} {u : ℕ → Profile N} (hf : MemLp f 2 volume)
    (hu : ∀ i, MemLp (u i) 2 volume) (ht : Tendsto (fun i => massL2 (u i-f)) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ x ∂volume, Tendsto (fun i => u (φ i) x) atTop (𝓝 (f x)) := by
  have he := ENNReal.tendsto_ofReal ht.sqrt
  rw [sqrt_zero,ENNReal.ofReal_zero] at he
  have h : Tendsto (fun i => eLpNorm (u i-f) 2 volume) atTop (𝓝 0) := by
    apply he.congr'
    refine Eventually.of_forall fun i => ?_
    have hd := (hu i).sub hf
    have hm : massL2 (u i-f) = ‖hd.toLp _‖^2 := by
      rw [Dot042.l2sq]
      simp only [massL2,lebesgue,sq_abs]
    change ENNReal.ofReal √(massL2 (u i-f)) = eLpNorm (u i-f) 2 volume
    rw [hm,sqrt_sq (norm_nonneg _),← Lp.eNorm_toLp hd]
    exact ofReal_norm _
  have hμ : TendstoInMeasure volume u atTop f :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2:ℝ≥0∞) ≠ 0) h
  exact hμ.exists_seq_tendsto_ae

theorem costLimit {N : ℕ} {p t₀ : ℝ} {t : ℕ → ℝ} {h : ℕ → Profile N} {f : Profile N}
    (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t₀)
    (hf : Champion p t₀ f) (tp : ∀ i, 0 < t i) (tt : Tendsto t atTop (𝓝 t₀))
    (hh : ∀ i, Champion p (t i) (h i)) (th : Tendsto (fun i=>massL2 (h i-f)) atTop (𝓝 0)) :
    Tendsto (fun i=>J (t i) (h i)) atTop (𝓝 (J t₀ f)) ∧
    Tendsto (fun i=>entropy (h i)) atTop (𝓝 (entropy f)) := by
  obtain ⟨M,_,hm⟩ := uniformCost hn hp hu ht hf
  obtain ⟨b,B,hb,hB,w⟩ := twoSided hn hp hu ht M
  let q := (N:ℝ)/(2/p-1)
  have hq : (N:ℝ)<q := (lt_div_iff₀ (sub_pos.mpr (indices hp hu).1)).mpr
    (mul_lt_of_lt_one_right (Nat.cast_pos.mpr (by omega : 0<N)) (by linarith [(indices hp hu).2]))
  obtain ⟨A,hA⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=B)).exists_bound_of_continuousOn
    Real.continuous_mul_log.continuousOn
  have hbnd : ∀ᶠ i in atTop, ∀ᵐ x ∂volume, ‖ent (h i x)‖ ≤ |A| * (B*wt q x) := by
    filter_upwards [tt.eventually (Icc_mem_nhds (half_lt_self ht) (by linarith : t₀ < 2*t₀))]
      with i hi
    filter_upwards [w (t i) (h i) ⟨hi.1,hi.2,hh i,hm _ hi.1 hi.2 _ (hh i)⟩] with x hx
    have hz : 0 ≤ h i x := (mul_pos hb (wt_pos q x)).le.trans hx.1
    have hk : h i x ≤ B := hx.2.trans (mul_le_of_le_one_right hB.le
      (wt_le ((Nat.cast_nonneg N).trans hq.le) x))
    rw [show ent (h i x) = h i x * (h i x * Real.log (h i x)) by unfold ent; ring,
      norm_mul,Real.norm_of_nonneg hz,mul_comm |A|]
    exact mul_le_mul hx.2 ((hA _ ⟨hz,hk⟩).trans (le_abs_self A)) (norm_nonneg _)
      (hz.trans hx.2)
  have he : Tendsto (fun i=>entropy (h i)) atTop (𝓝 (entropy f)) := by
    apply tendsto_of_subseq_tendsto
    intro j hj
    obtain ⟨φ,hφ,hpt⟩ := aePoint (u:=h ∘ j) hf.l2 (fun i => (hh (j i)).l2) (th.comp hj)
    refine ⟨φ,?_⟩
    apply tendsto_integral_filter_of_dominated_convergence
      (F:=fun i x => ent (h (j (φ i)) x)) (f:=fun x => ent (f x)) (fun x => |A| * (B*wt q x))
    · exact Eventually.of_forall fun i =>
        ent_cont.comp_aestronglyMeasurable (hh _).l2.aestronglyMeasurable
    · exact (hj.comp hφ.tendsto_atTop).eventually hbnd
    · exact ((wtInt hq).const_mul B).const_mul |A|
    · filter_upwards [hpt] with x hx
      exact (ent_cont.tendsto _).comp hx
  refine ⟨?_, he⟩
  have low (i) : J t₀ f+(t₀-t i)*entropy f ≤ J (t i) (h i) := by
    have hle := (hh i).win f (hf.toBase.raw hp) (fun _ => hf.proper ht.ne')
    rw [hf.toBase.objective_unit hf.mass] at hle
    unfold J at *
    linarith only [hle]
  have high (i) : J (t i) (h i) ≤ J t₀ f + (t₀-t i)*entropy (h i) := by
    have hle := hf.win (h i) ((hh i).toBase.raw hp) (fun _ => (hh i).proper (tp i).ne')
    rw [(hh i).toBase.objective_unit (hh i).mass] at hle
    unfold J at *
    linarith only [hle]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ ?_ low high
  · simpa using (((tt.const_sub t₀).mul_const (entropy f)).const_add (J t₀ f))
  · simpa using (((tt.const_sub t₀).mul he).const_add (J t₀ f))
end TF55
end UnitConjecturesTfcTf055CostLimit

-- Conjectures.Tfc.Tf055.Capture
section UnitConjecturesTfcTf055Capture
noncomputable section
open MeasureTheory Filter Topology TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Tf051Proof
open Dot042 (Domain mixed dot testPair)
namespace TF55

theorem capture {N : ℕ} {p t₀ : ℝ} {t : ℕ → ℝ} {h : ℕ → Profile N} {f : Profile N}
    (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t₀) (hf : Champion p t₀ f)
    (tp : ∀ i, 0 < t i) (tt : Tendsto t atTop (𝓝 t₀)) (hh : ∀ i, Champion p (t i) (h i))
    (th : Tendsto (fun i=>massL2 (h i-f)) atTop (𝓝 0)) (ε : ℝ) (he : 0<ε) :
    ∀ᶠ i in atTop, ∀ᵐ x ∂volume, |h i x - f x| ≤ ε * wt ((N:ℝ)/(2/p-1)) x := by
  obtain ⟨M,_,hm⟩ := uniformCost hn hp hu ht hf
  obtain ⟨b,B,hb,hB,hw⟩ := twoSided hn hp hu ht M
  have low : t₀/2 ≤ t₀ := by linarith
  have high : t₀ ≤ 2*t₀ := by linarith
  have fw := hw t₀ f ⟨low,high,hf,hm t₀ low high f hf⟩
  have tc := (costLimit hn hp hu ht hf tp tt hh th).1
  have hfam : ∀ᶠ i in atTop, Family p t₀ M (t i) (h i) := by
    filter_upwards [tt.eventually (lt_mem_nhds (half_lt_self ht)),
      tt.eventually (gt_mem_nhds (show t₀ < 2*t₀ by linarith))] with i hl hu'
    exact ⟨hl.le,hu'.le,hh i,hm _ hl.le hu'.le _ (hh i)⟩
  obtain ⟨k,hk⟩ := eventually_atTop.1 hfam
  let φ := fun i : ℕ => i+k
  have tφ : Tendsto φ atTop atTop := tendsto_add_atTop_nat k
  have hw' (i : ℕ) := hw _ _ (hk (φ i) (Nat.le_add_left k i))
  have tr : Tendsto (fun i => massL2 (f-h i)) atTop (𝓝 0) := by
    apply th.congr
    intro i
    simp only [massL2,Pi.sub_apply,abs_sub_comm (h i _) (f _)]
  have hfw := capSide (u:=h ∘ φ) (v:=fun _=>f) (t:=t ∘ φ) (r:=fun _=>t₀)
    hn hp hu ht hb hB (fun i=>tp (φ i)) (fun _=>ht) (tt.comp tφ) tendsto_const_nhds
    (tc.comp tφ) tendsto_const_nhds (fun i=>hh (φ i)) (fun _=>hf) hw' (fun _=>fw)
    (th.comp tφ) ε he
  have hrw := capSide (u:=fun _=>f) (v:=h ∘ φ) (t:=fun _=>t₀) (r:=t ∘ φ)
    hn hp hu ht hb hB (fun _=>ht) (fun i=>tp (φ i)) tendsto_const_nhds (tt.comp tφ)
    tendsto_const_nhds (tc.comp tφ) (fun _=>hf) (fun i=>hh (φ i)) (fun _=>fw) hw'
    (tr.comp tφ) ε he
  obtain ⟨j,hj⟩ := eventually_atTop.1 (hfw.and hrw)
  filter_upwards [eventually_ge_atTop (j+k)] with i hi
  obtain ⟨a,c⟩ := hj (i-k) (by omega)
  simp only [φ,Function.comp_apply,Nat.sub_add_cancel (by omega : k ≤ i)] at a c
  filter_upwards [a,c] with x hx hy using abs_sub_le_iff.mpr ⟨hx,hy⟩

end TF55
end
end UnitConjecturesTfcTf055Capture
