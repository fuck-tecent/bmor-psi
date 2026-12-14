import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.AxisMoments
import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.SieveProfile
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

section PartSieveUArithmetic

open Real Finset

namespace Tri

abbrev RationalBounds := ℚ × ℚ

def rBoundsAdd (x y : RationalBounds) : RationalBounds := (x.1+y.1,x.2+y.2)
def rBoundsSub (x y : RationalBounds) : RationalBounds := (x.1-y.2,x.2-y.1)
def rBoundsMul (a : ℚ) (x : RationalBounds) : RationalBounds :=
  if 0≤a then (a*x.1,a*x.2) else (a*x.2,a*x.1)

def RationalBounds.Covers (p : RationalBounds) (x : ℝ) : Prop :=
  (p.1:ℝ)≤x ∧ x≤(p.2:ℝ)

theorem rBounds_add {a b : RationalBounds} {x y : ℝ} (ha : a.Covers x) (hb : b.Covers y) :
    (rBoundsAdd a b).Covers (x+y) := by
  unfold RationalBounds.Covers rBoundsAdd
  push_cast
  exact ⟨add_le_add ha.1 hb.1,add_le_add ha.2 hb.2⟩

theorem rBounds_sub {a b : RationalBounds} {x y : ℝ} (ha : a.Covers x) (hb : b.Covers y) :
    (rBoundsSub a b).Covers (x-y) := by
  unfold RationalBounds.Covers rBoundsSub
  push_cast
  exact ⟨sub_le_sub ha.1 hb.2,sub_le_sub ha.2 hb.1⟩

theorem rBounds_mul (c : ℚ) {a : RationalBounds} {x : ℝ} (h : a.Covers x) :
    (rBoundsMul c a).Covers ((c:ℝ)*x) := by
  unfold rBoundsMul RationalBounds.Covers
  split
  · rename_i hc
    have hc' : 0≤(c:ℝ) := by exact_mod_cast hc
    push_cast
    exact ⟨mul_le_mul_of_nonneg_left h.1 hc',mul_le_mul_of_nonneg_left h.2 hc'⟩
  · rename_i hc
    have hc' : (c:ℝ)≤0 := by exact_mod_cast le_of_not_ge hc
    push_cast
    exact ⟨mul_le_mul_of_nonpos_left h.2 hc',mul_le_mul_of_nonpos_left h.1 hc'⟩

def rationalLogSeries (x : ℚ) : ℚ :=
  2*∑ i ∈ range 12, x^(2*i+1)/((2*i+1:ℕ):ℚ)

def rationalLog (q : ℚ) : RationalBounds :=
  let x := (q-1)/(q+1)
  let v := rationalLogSeries x
  (v,v+2*x^25/(1-x*x))

theorem rationalLog_covers {q : ℚ} (hq : 1≤q) :
    (rationalLog q).Covers (Real.log (q:ℝ)) := by
  let x := ((q:ℝ)-1)/((q:ℝ)+1)
  have hq' : (1:ℝ)≤q := by exact_mod_cast hq
  have hpos : 0<(q:ℝ)+1 := by linarith
  have hx : 0≤x := div_nonneg (by linarith) hpos.le
  have hx' : x<1 := (div_lt_one hpos).mpr (by linarith)
  have hrat : (1+x)/(1-x)=(q:ℝ) := by
    have h0 : 1-x≠0 := by linarith
    dsimp [x] at h0 ⊢
    field_simp
    <;> ring
  have h₁ := Real.sum_range_le_log_div hx hx' 12
  have h₂ := Real.log_div_le_sum_range_add hx hx' 12
  rw [hrat] at h₁ h₂
  unfold RationalBounds.Covers rationalLog rationalLogSeries
  push_cast
  push_cast at h₁ h₂
  change (2*(∑ i ∈ range 12, x^(2*i+1)/(2*(i:ℝ)+1))) ≤ Real.log (q:ℝ) ∧
    Real.log (q:ℝ) ≤ 2*(∑ i ∈ range 12, x^(2*i+1)/(2*(i:ℝ)+1))+
      2*x^25/(1-x*x)
  constructor
  · linarith
  · have h₃ : Real.log (q:ℝ) ≤ 2*(∑ i ∈ range 12,
        x^(2*i+1)/(2*(i:ℝ)+1))+2*(x^25/(1-x^2)) := by linarith
    simpa [pow_two,mul_div_assoc] using h₃

end Tri

end PartSieveUArithmetic

section PartSieveUFourth

open Set Real MeasureTheory intervalIntegral

namespace Tri

def liftUV (u : ℚ) : ℚ := u/(1-u)

def fourthCoeffs (stage : ℕ) (a : ℚ) : ℚ × ℚ × ℚ :=
  if 1/5 ≤ a then
    if stage=1 then (0,27/2,-27/8)
    else if stage=2 then (0,0,27/80) else (0,27/2,-243/80)
  else (135,-54,27/5)

def fourthMomentPoly (A B C a b : ℚ) :
    RationalBounds × RationalBounds × RationalBounds :=
  let y := liftUV a
  let z := liftUV b
  let d₁ := z-y
  let d₂ := (z^2-y^2)/2
  let d₃ := (z^3-y^3)/3
  let p₀ := (B+C)*d₁+(A+B)*d₂+A*d₃
  let p₁ := C*d₁+B*d₂+A*d₃
  let p₂ := A*d₃+(B-A)*d₂+(C-B+A)*d₁
  (rBoundsAdd (p₀,p₀) (rBoundsMul C (rationalLog (z/y))),
    (p₁,p₁),
    rBoundsAdd (p₂,p₂) (rBoundsMul (-(C-B+A)) (rationalLog ((1+z)/(1+y)))))

def fourthMomentBounds (stage : ℕ) (a b : ℚ) : RationalBounds × RationalBounds × RationalBounds :=
  if b≤1/6 ∨ (stage=1 ∧ b≤1/5) then ((0,0),(0,0),(0,0)) else
  let (A,B,C) := fourthCoeffs stage a
  fourthMomentPoly A B C a b

set_option maxHeartbeats 1000000 in
theorem fourth_weight_continuous {a b : ℝ} (ha : 0 < a) (hb : b≤1/3) :
    ContinuousOn fourthJHigh (Icc a b) ∧ ContinuousOn fourthJLow (Icc a b) := by
  have hc : ContinuousOn (fun u : ℝ => u/(1-u)) (Icc a b) :=
    continuousOn_id.div (continuousOn_const.sub continuousOn_id) (fun x hx => by
      have h := hx.2.trans hb
      exact (show 0 < 1-x by linarith).ne')
  have hr : ContinuousOn (fun u : ℝ => u*(1-u)^2) (Icc a b) :=
    by fun_prop
  have hn (x : ℝ) (hx : x∈Icc a b) : x*(1-x)^2 ≠ 0 := by
    have h := hx.2.trans hb
    have h' := ha.trans_le hx.1
    exact mul_ne_zero h'.ne' (pow_ne_zero _ (show 0 < 1-x by linarith).ne')
  unfold fourthJHigh fourthJLow
  constructor
  · have hmax : ContinuousOn (fun u : ℝ => max 0 (u/(1-u)-1/4)) (Icc a b) :=
      continuous_max.comp_continuousOn (continuousOn_const.prodMk (hc.sub continuousOn_const))
    exact (continuousOn_const.mul hmax).div hr hn
  · have hmin : ContinuousOn (fun u : ℝ => min (1/4) (u/(1-u))) (Icc a b) :=
      continuous_min.comp_continuousOn (continuousOn_const.prodMk hc)
    have hmax : ContinuousOn (fun u : ℝ => max 0 (min (1/4) (u/(1-u))-1/5)) (Icc a b) :=
      continuous_max.comp_continuousOn (continuousOn_const.prodMk (hmin.sub continuousOn_const))
    exact (continuousOn_const.mul (hmax.pow 2)).div hr hn

theorem uWeight_continuous (stage : ℕ) {a b : ℝ} (ha : 0 < a) (hb : b≤1/3) :
    ContinuousOn (uWeight stage) (Icc a b) := by
  obtain ⟨hh,hl⟩ := fourth_weight_continuous ha hb
  have hM : ContinuousOn marginalU (Icc a b) := by
    unfold marginalU
    exact marginalZ_continuousOn.mono fun t ht => ⟨ha.trans_le ht.1,ht.2.trans hb⟩
  rcases stage with _|_|_|_|n
  · exact hh.add hl
  · exact hh
  · exact hl
  · exact (hM.sub hh).sub hl
  · exact continuousOn_const

def FourthRegion (a b : ℚ) : Prop :=
  b≤1/6 ∨ (1/6≤a ∧ b≤1/5) ∨ 1/5≤a

theorem liftUV_mono {a b : ℚ} (hab : a ≤ b) (hb : b < 1) :
    liftUV a ≤ liftUV b := by
  unfold liftUV
  apply (div_le_div_iff₀ (sub_pos.mpr (hab.trans_lt hb)) (sub_pos.mpr hb)).2
  linarith

set_option maxHeartbeats 1000000 in
theorem fourthMomentPoly_sound (A B C a b : ℚ) (ha : 0<a) (hab : a≤b) (hb : b<1) :
    let q := fourthMomentPoly A B C a b
    let f := fun u : ℝ => ((A:ℝ)*(u/(1-u))^2+(B:ℝ)*(u/(1-u))+(C:ℝ))/(u*(1-u)^2)
    q.1.Covers (∫ u in (a:ℝ)..(b:ℝ), f u) ∧
      q.2.1.Covers (∫ u in (a:ℝ)..(b:ℝ), u*f u) ∧
      q.2.2.Covers (∫ u in (a:ℝ)..(b:ℝ), u^2*f u) := by
  let y := liftUV a
  let z := liftUV b
  have hy : 0<y := div_pos ha (sub_pos.mpr (hab.trans_lt hb))
  have hyz : y≤z := liftUV_mono hab hb
  have hY : 0<(y:ℝ) := by exact_mod_cast hy
  have hZ : 0<(z:ℝ) := by exact_mod_cast hy.trans_le hyz
  have hy₁ : 1≤z/y := (le_div_iff₀ hy).2 (by simpa using hyz)
  have hy₂ : 1≤(1+z)/(1+y) :=
    (le_div_iff₀ (show 0<1+y by linarith)).2 (by linarith)
  have hlog₀ := rationalLog_covers hy₁
  have hlog₂ := rationalLog_covers hy₂
  rw [Rat.cast_div,Real.log_div hZ.ne' hY.ne'] at hlog₀
  push_cast at hlog₂
  rw [Real.log_div (by linarith : 1+(z:ℝ)≠0) (by linarith : 1+(y:ℝ)≠0)] at hlog₂
  have hA : 0<(a:ℝ) := by exact_mod_cast ha
  have hB : (a:ℝ)≤b := by exact_mod_cast hab
  have hC : (b:ℝ)<1 := by exact_mod_cast hb
  have hI (i : Fin 3) :
      (∫ u in (a:ℝ)..(b:ℝ),
        u^i.val*(((A:ℝ)*(u/(1-u))^2+(B:ℝ)*(u/(1-u))+(C:ℝ))/(u*(1-u)^2))) =
      fourthMomentPrimitive (A:ℝ) (B:ℝ) (C:ℝ) i (z:ℝ) -
        fourthMomentPrimitive (A:ℝ) (B:ℝ) (C:ℝ) i (y:ℝ) := by
    have h := fourthMoment_integral (A:ℝ) (B:ℝ) (C:ℝ) i hA hB hC
    rw [show (z:ℝ)=(b:ℝ)/(1-b) by push_cast [z,liftUV]; rfl,
      show (y:ℝ)=(a:ℝ)/(1-a) by push_cast [y,liftUV]; rfl, ← h]
    apply intervalIntegral.integral_congr
    intro u _
    dsimp
    ring
  have hcast₀ {x : ℚ} : RationalBounds.Covers (x,x) (x:ℝ) := ⟨le_rfl,le_rfl⟩
  dsimp only [fourthMomentPoly]
  let d₁ := z-y
  let d₂ := (z^2-y^2)/2
  let d₃ := (z^3-y^3)/3
  refine ⟨?_,?_,?_⟩
  · have h := rBounds_add (hcast₀ (x:=(B+C)*d₁+(A+B)*d₂+A*d₃)) (rBounds_mul C hlog₀)
    have hi := hI 0
    norm_num [fourthMomentPrimitive] at hi
    rw [hi]
    convert h using 1
    push_cast [d₁,d₂,d₃]
    ring
  · have hi := hI 1
    norm_num [fourthMomentPrimitive] at hi
    rw [hi]
    apply And.intro <;> push_cast <;> dsimp [y,z] <;> ring_nf <;> rfl
  · have h := rBounds_add (hcast₀ (x:=A*d₃+(B-A)*d₂+(C-B+A)*d₁)) (rBounds_mul (-(C-B+A)) hlog₂)
    have hi := hI 2
    norm_num [fourthMomentPrimitive] at hi
    rw [hi]
    convert h using 1
    push_cast [d₁,d₂,d₃]
    ring

theorem fourth_zero {stage : ℕ} (hs : stage≤2) {a b : ℚ}
    (hz : b≤1/6 ∨ (stage=1 ∧ b≤1/5))
    {u : ℝ} (hu : u ∈ Icc (a:ℝ) (b:ℝ)) : uWeight stage u=0 := by
  have h₁ : 0<1-u := by
    rcases hz with h|⟨_,h⟩
    · have h : (b:ℝ)≤1/6 := by simpa using (Rat.cast_le (K:=ℝ)).2 h
      linarith [hu.2]
    · have h : (b:ℝ)≤1/5 := by simpa using (Rat.cast_le (K:=ℝ)).2 h
      linarith [hu.2]
  rcases hz with hb|⟨hs',hb⟩
  · have hb' : (b:ℝ)≤1/6 := by simpa using (Rat.cast_le (K:=ℝ)).2 hb
    have hy : u/(1-u)≤1/5 := (div_le_iff₀ h₁).2 (by linarith [hu.2])
    have hy' : u/(1-u)≤1/4 := by linarith
    have hh : fourthJHigh u=0 := by
      rw [fourthJHigh,max_eq_left (sub_nonpos.mpr hy'),mul_zero,zero_div]
    have hl : fourthJLow u=0 := by
      rw [fourthJLow,min_eq_right hy',max_eq_left (sub_nonpos.mpr hy),zero_pow (by decide),mul_zero,zero_div]
    interval_cases stage <;> simp [uWeight,hh,hl]
  · have hb' : (b:ℝ)≤1/5 := by simpa using (Rat.cast_le (K:=ℝ)).2 hb
    have hy : u/(1-u)≤1/4 := (div_le_iff₀ h₁).2 (by linarith [hu.2])
    rw [hs']; change fourthJHigh u=0
    rw [fourthJHigh,max_eq_left (sub_nonpos.mpr hy),mul_zero,zero_div]

set_option maxHeartbeats 1000000 in
theorem fourth_piece {stage : ℕ} (hs : stage≤2) {a b : ℚ} (hb : b<1)
    (hreg : FourthRegion a b) (hz : ¬(b≤1/6 ∨ (stage=1 ∧ b≤1/5)))
    {u : ℝ} (hu : u ∈ Icc (a:ℝ) (b:ℝ)) :
    let (A,B,C) := fourthCoeffs stage a
    let y := u/(1-u)
    uWeight stage u = ((A:ℝ)*y^2+(B:ℝ)*y+(C:ℝ))/(u*(1-u)^2) := by
  have hb' : (b:ℝ)<1 := by exact_mod_cast hb
  have hu₁ : 0<1-u := by linarith [hu.2]
  let y := u/(1-u)
  by_cases h : 1/5≤a
  · have ha' : (1/5:ℝ)≤a := by simpa using (Rat.cast_le (K:=ℝ)).2 h
    have hY : 1/4≤y := (le_div_iff₀ hu₁).2 (by linarith [hu.1])
    have hY' : 0≤y-1/4 := sub_nonneg.mpr hY
    have hh : fourthJHigh u=(27/2)*(y-1/4)/(u*(1-u)^2) := by
      unfold fourthJHigh
      rw [show u/(1-u)=y from rfl,max_eq_right hY']
    have hl : fourthJLow u=(27/80)/(u*(1-u)^2) := by
      unfold fourthJLow
      rw [show u/(1-u)=y from rfl,min_eq_left hY]
      norm_num
    interval_cases stage <;> simp only [fourthCoeffs,if_pos h,uWeight,hh,hl]
      <;> norm_num <;> try rw [← add_div]
    all_goals ring
  · rcases hreg with hz'|⟨ha,hb₂⟩|ha
    · exact (hz (Or.inl hz')).elim
    · have hstage : stage≠1 := fun h => hz (Or.inr ⟨h,hb₂⟩)
      have ha' : (1/6:ℝ)≤a := by simpa using (Rat.cast_le (K:=ℝ)).2 ha
      have hb₂' : (b:ℝ)≤1/5 := by simpa using (Rat.cast_le (K:=ℝ)).2 hb₂
      have hY : 1/5≤y := (le_div_iff₀ hu₁).2 (by linarith [hu.1])
      have hY' : y≤1/4 := (div_le_iff₀ hu₁).2 (by linarith [hu.2])
      have hh : fourthJHigh u=0 := by
        rw [fourthJHigh,max_eq_left (show u/(1-u)-1/4≤0 from sub_nonpos.mpr hY'),mul_zero,zero_div]
      have hl : fourthJLow u=135*(y-1/5)^2/(u*(1-u)^2) := by
        unfold fourthJLow
        rw [show u/(1-u)=y from rfl,min_eq_right hY',max_eq_right (sub_nonneg.mpr hY)]
      have hf : ¬ (1/5:ℚ)≤a := h
      interval_cases stage
      · simp only [fourthCoeffs,if_neg hf,uWeight,hh,hl,zero_add]
        norm_num
        ring
      · exact (hstage rfl).elim
      · simp only [fourthCoeffs,if_neg hf,uWeight,hl]
        norm_num
        ring
    · exact (h ha).elim

theorem fourthMomentBounds_sound {stage : ℕ} (hs : stage≤2)
    {a b : ℚ} (ha : 0<a) (hab : a≤b) (hb : b<1) (hreg : FourthRegion a b) :
    let q := fourthMomentBounds stage a b
    q.1.Covers (∫ u in (a:ℝ)..(b:ℝ), uWeight stage u) ∧
      q.2.1.Covers (∫ u in (a:ℝ)..(b:ℝ), u*uWeight stage u) ∧
      q.2.2.Covers (∫ u in (a:ℝ)..(b:ℝ), u^2*uWeight stage u) := by
  have hAB : (a:ℝ)≤b := by exact_mod_cast hab
  by_cases hz : b≤1/6 ∨ (stage=1 ∧ b≤1/5)
  · have h (f : ℝ → ℝ) : (∫ u in (a:ℝ)..(b:ℝ), f u*uWeight stage u) = 0 := by
      calc
        _ = ∫ u in (a:ℝ)..(b:ℝ), (0:ℝ) := by
          apply intervalIntegral.integral_congr
          intro u hu
          rw [uIcc_of_le hAB] at hu
          simp only [fourth_zero hs hz hu,mul_zero]
        _ = 0 := by simp
    have h₀ : (∫ u in (a:ℝ)..(b:ℝ), uWeight stage u)=0 := by
      simpa only [one_mul] using h (fun _ => 1)
    dsimp only
    rw [fourthMomentBounds,if_pos hz,h₀,h (fun u => u),h (fun u => u^2)]
    norm_num [RationalBounds.Covers]
  · rcases hh : fourthCoeffs stage a with ⟨A,B,C⟩
    have h (f : ℝ → ℝ) :
        (∫ u in (a:ℝ)..(b:ℝ), f u*uWeight stage u) =
          ∫ u in (a:ℝ)..(b:ℝ),
            f u*(((A:ℝ)*(u/(1-u))^2+(B:ℝ)*(u/(1-u))+(C:ℝ))/(u*(1-u)^2)) := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le hAB] at hu
      have h := fourth_piece hs hb hreg hz hu
      rw [hh] at h
      exact congrArg (f u * ·) h
    have h₀ := h (fun _ => 1)
    simp only [one_mul] at h₀
    simpa only [fourthMomentBounds,if_neg hz,hh,← h₀,
      ← h (fun u => u),← h (fun u => u^2)] using fourthMomentPoly_sound A B C a b ha hab hb

end Tri

end PartSieveUFourth

section PartSieveTaylorPoly

open Set MeasureTheory intervalIntegral BuchstabSwitching

namespace Tri

def polyValue {R : Type*} [Semiring R] (a : List R) (x : R) : R :=
  a.foldr (fun c t => c+x*t) 0

def polyShift {R : Type*} [Semiring R] (a : List R) (x : R) : R :=
  x*polyValue a x

theorem polyValue_nil {R : Type*} [Semiring R] (x : R) : polyValue [] x = 0 := rfl

theorem polyValue_cons {R : Type*} [Semiring R] (a : R) (as : List R) (x : R) :
    polyValue (a::as) x = a+x*polyValue as x := rfl

noncomputable def antiderivCoeffs (n : ℕ) (a : List ℝ) : List ℝ :=
  (a.zipIdx n).map (fun a => a.1/(a.2:ℝ))

private theorem antideriv_cons (n : ℕ) (x : ℝ) (xs : List ℝ) :
    antiderivCoeffs n (x::xs) = (x/n)::antiderivCoeffs (n+1) xs := by
  simp [antiderivCoeffs,List.zipIdx_cons]

theorem antideriv_hasDerivAt (a : List ℝ) (n : ℕ) (hn : 0 < n) (x : ℝ) :
    HasDerivAt (fun t => t^n*polyValue (antiderivCoeffs n a) t)
      (x^(n-1)*polyValue a x) x := by
  induction a generalizing n with
  | nil =>
    simp only [antiderivCoeffs,List.zipIdx_nil,List.map_nil,polyValue_nil,mul_zero]
    exact hasDerivAt_const _ _
  | cons c cs ih =>
    have h₁ := (hasDerivAt_id x).pow n
    have h₂ := h₁.mul_const (c/(n:ℝ))
    have h₃ := ih (n+1) (by omega)
    have hₙ : n ≠ 0 := by omega
    have hₙ' : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hₙ
    convert h₂.add h₃ using 1
    · funext t
      simp only [antideriv_cons,polyValue_cons,Pi.add_apply,Pi.pow_apply,id_eq,pow_succ]
      ring
    · simp only [id_eq,Nat.add_sub_cancel,polyValue_cons]
      field_simp
      have he : x^n = x^(n-1)*x := by
        nth_rw 1 [show n=(n-1)+1 by omega]
        rw [pow_succ]
      rw [he]
      ring

theorem polyIntegral (a : List ℝ) (x : ℝ) :
    (∫ t in 0..x, polyValue a t) = x*polyValue (antiderivCoeffs 1 a) x := by
  have hc {a : List ℝ} : Continuous (fun t => polyValue a t) := by
    induction a with
    | nil => exact continuous_const
    | cons d ds ih =>
      simp only [polyValue_cons]
      exact continuous_const.add (continuous_id.mul ih)
  have h (t : ℝ) : HasDerivAt
      (fun t => t*polyValue (antiderivCoeffs 1 a) t) (polyValue a t) t := by
    have hh := antideriv_hasDerivAt a 1 (by decide) t
    simpa only [pow_one,Nat.sub_self,pow_zero,one_mul] using hh
  convert integral_eq_sub_of_hasDerivAt (fun t _ => h t) (hc.intervalIntegrable 0 x) using 1
  ring

noncomputable def quotientCoeffs (base : ℝ) : List ℝ → ℝ → List ℝ
  | [], _ => []
  | q::qs, d =>
      let z := (q-d)/base
      z::quotientCoeffs base qs z

noncomputable def quotientLast (base : ℝ) : List ℝ → ℝ → ℝ
  | [], d => d
  | q::qs,d => quotientLast base qs ((q-d)/base)

theorem quotient_error (base x : ℝ) (qs : List ℝ) (d : ℝ) (h : base ≠ 0) :
    (base+x)*polyValue (quotientCoeffs base qs d) x =
      polyValue qs x-d + x^qs.length * (quotientLast base qs d) := by
  induction qs generalizing d with
  | nil => simp [quotientCoeffs,quotientLast,polyValue]
  | cons q qs ih =>
    let z := (q-d)/base
    have hz : base*z=q-d := by dsimp [z]; field_simp
    have hh := ih z
    change (base+x)*(z+x*polyValue (quotientCoeffs base qs z) x) =
      q+x*polyValue qs x-d+x^(qs.length+1)*quotientLast base qs z
    rw [pow_succ]
    linear_combination x*hh+hz

end Tri

end PartSieveTaylorPoly

section PartSieveTaylorPanel

open Set MeasureTheory intervalIntegral BuchstabSwitching

namespace Tri

def taylorWidth : ℚ := 1/4

structure TaylorPanel where
  coeff : List ℚ
  err : ℚ
deriving Inhabited

def panelPoint (i : ℕ) : ℚ := 1 + (i:ℚ)/4

def TaylorPanel.covers (p : TaylorPanel) (f : ℝ → ℝ) (i : ℕ) : Prop :=
  ∀ x ∈ Icc (0:ℝ) (1/4), |f ((panelPoint i:ℝ)+x) -
    polyValue (p.coeff.map (fun t : ℚ => (t:ℝ))) x| ≤ (p.err:ℝ)

noncomputable def scaledF (s : ℝ) := s*buchstabF 2 s
noncomputable def scaledf (s : ℝ) := s*buchstabf 2 s

theorem scaled_delay {a b : ℝ} (ha : 2≤a) (hab : a≤b) :
    scaledF b-scaledF a = ∫ t in (a-1)..(b-1), scaledf t/t ∧
    scaledf b-scaledf a = ∫ t in (a-1)..(b-1), scaledF t/t := by
  have hF := buchstabF_integral_eq 2 ha hab
  have hf := buchstabf_integral_eq 2 ha hab
  rw [intervalIntegral.integral_comp_sub_right] at hF hf
  have hq {f : ℝ → ℝ} :
      (∫ t in (a-1)..(b-1), t*f t/t) = ∫ t in (a-1)..(b-1), f t := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (sub_le_sub_right hab 1)] at hx
    have hx0 : x ≠ 0 := by linarith [hx.1]
    field_simp
  exact ⟨by simpa [scaledF,scaledf,hq] using hF,by simpa [scaledF,scaledf,hq] using hf⟩

private theorem polyValue_map_rat (L : List ℚ) (x : ℚ) :
    polyValue (L.map (fun t : ℚ => (t:ℝ))) (x:ℝ) =
      ((polyValue L x:ℚ):ℝ) := by
  induction L with
  | nil => simp [polyValue]
  | cons h t ih => simp only [List.map_cons,polyValue_cons,Rat.cast_add,Rat.cast_mul,ih]

theorem TaylorPanel.at_rat {p : TaylorPanel} {f : ℝ → ℝ} {i : ℕ}
    (h : p.covers f i) {x : ℚ} (hx : 0≤x) (hx' : x≤1/4) :
    |f (((panelPoint i+x:ℚ):ℝ)) - ((polyValue p.coeff x:ℚ):ℝ)| ≤ (p.err:ℝ) := by
  rw [Rat.cast_add,← polyValue_map_rat]
  have hx'' : (x:ℝ) ≤ (((1/4:ℚ):ℝ)) := by exact_mod_cast hx'
  exact h (x:ℝ) ⟨by exact_mod_cast hx,by simpa using hx''⟩

end Tri

end PartSieveTaylorPanel

section PartSieveTaylorStep

open Set MeasureTheory intervalIntegral BuchstabSwitching

namespace Tri

/-- An exact quotient polynomial and a bounded signed remainder give a
whole continued delay panel using only arithmetic enclosure constants. -/
theorem taylor_step {a A eStart ePrev r : ℝ}
    {prev : ℝ → ℝ} {value : ℝ → ℝ}
    (coeff divs : List ℝ) (ha : 0<a)
    (heStart : |value 0-A|≤eStart)
    (hePrev : ∀ x∈Icc (0:ℝ) (1/4), |prev (a+x)-polyValue coeff x|≤ePrev)
    (hq : ∀ x, polyValue coeff x = (a+x)*polyValue divs x+r*x^divs.length)
    (hi : ∀ x∈Icc (0:ℝ) (1/4), IntervalIntegrable (fun t => prev (a+t)/(a+t)) volume 0 x)
    (hv : ∀ x∈Icc (0:ℝ) (1/4), value x-value 0 =
      ∫ t in (0:ℝ)..x, prev (a+t)/(a+t))
    {x : ℝ} (hx : x∈Icc (0:ℝ) (1/4)) :
    |value x-(A+x*polyValue (antiderivCoeffs 1 divs) x)| ≤
      eStart+ePrev*x/a+|r| *x^(divs.length+1)/((divs.length+1:ℕ)*a) := by
  have hpa : IntervalIntegrable (fun t => polyValue divs t) volume 0 x := by
    have hc {a : List ℝ} : Continuous (fun t => polyValue a t) := by
      induction a with
      | nil => exact continuous_const
      | cons d ds ih =>
        simp only [polyValue_cons]
        exact continuous_const.add (continuous_id.mul ih)
    exact hc.intervalIntegrable _ _
  have hdiff := (hi x hx).sub hpa
  have hq' (t : ℝ) (ht : t∈Icc (0:ℝ) x) :
      |prev (a+t)/(a+t)-polyValue divs t| ≤ ePrev/a + |r| *t^divs.length/a := by
    have ht' : t∈Icc (0:ℝ) (1/4) := ⟨ht.1,ht.2.trans hx.2⟩
    have hpos : 0<a+t := add_pos_of_pos_of_nonneg ha ht.1
    have hdiv : prev (a+t)/(a+t)-polyValue divs t =
      (prev (a+t)-polyValue coeff t+r*t^divs.length)/(a+t) := by
      rw [hq t]
      field_simp
      ring
    have he : 0≤ePrev := (abs_nonneg _).trans (hePrev t ht')
    rw [hdiv,abs_div,abs_of_pos hpos]
    have hs := (abs_add_le (prev (a+t)-polyValue coeff t) (r*t^divs.length)).trans
      (add_le_add (hePrev t ht') (by rw [abs_mul,abs_of_nonneg (pow_nonneg ht.1 _)]))
    calc
      _ ≤ (ePrev+|r| *t^divs.length)/(a+t) := div_le_div_of_nonneg_right hs hpos.le
      _ ≤ (ePrev+|r| *t^divs.length)/a :=
        div_le_div_of_nonneg_left (add_nonneg he (mul_nonneg (abs_nonneg _)
          (pow_nonneg ht.1 _))) ha (by linarith [ht.1])
      _ = _ := add_div _ _ _
  have hmono : (∫ t in (0:ℝ)..x, |prev (a+t)/(a+t)-polyValue divs t|) ≤
      ∫ t in (0:ℝ)..x, ePrev/a+|r| *t^divs.length/a := by
    apply intervalIntegral.integral_mono_on hx.1 hdiff.abs _ hq'
    apply Continuous.intervalIntegrable
    fun_prop
  have hpow : (∫ t in (0:ℝ)..x, ePrev/a+|r| *t^divs.length/a) =
      ePrev*x/a+|r| *x^(divs.length+1)/((divs.length+1:ℕ)*a) := by
    have hi' : IntervalIntegrable (fun t => |r| *t^divs.length/a) volume 0 x := by
      apply Continuous.intervalIntegrable
      fun_prop
    rw [intervalIntegral.integral_add intervalIntegrable_const hi',
      intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_div,
      intervalIntegral.integral_const_mul,integral_pow]
    push_cast
    simp only [sub_zero]
    have hn : ((divs.length:ℝ)+1) ≠ 0 := by positivity
    field_simp
    ring
  have hh : |∫ t in (0:ℝ)..x, prev (a+t)/(a+t)-polyValue divs t| ≤
      ePrev*x/a+|r| *x^(divs.length+1)/((divs.length+1:ℕ)*a) := by
    have hh' := intervalIntegral.abs_integral_le_integral_abs (μ := volume) (f := fun t =>
      prev (a+t)/(a+t)-polyValue divs t) hx.1
    exact hh'.trans (hpow ▸ hmono)
  rw [intervalIntegral.integral_sub (hi x hx) hpa, ← hv x hx, polyIntegral] at hh
  have h := (abs_add_le (value 0-A)
    (value x-value 0-x*polyValue (antiderivCoeffs 1 divs) x)).trans (add_le_add heStart hh)
  convert h using 1
  · congr 1
    ring
  · ring

end Tri

end PartSieveTaylorStep

section PartSieveTaylorRounded

open MeasureTheory intervalIntegral Set

namespace Tri

def ratTranslate (L : List ℚ) : List ℝ := L.map (fun t => (t:ℝ))

def hornerError (L M : List ℚ) (x : ℚ) : ℚ :=
  polyValue ((L.zip M).map (fun p => |p.1-p.2|)) x

theorem hornerError_bound (L M : List ℚ) (h : L.length=M.length) {x b : ℝ}
    {r : ℚ} (hx : 0≤x) (hxb : x≤b) (hb : b=(r:ℝ)) :
    |polyValue (ratTranslate L) x-polyValue (ratTranslate M) x| ≤
      (hornerError L M r:ℝ) := by
  subst b
  induction L generalizing M with
  | nil =>
    have hm : M=[] := List.length_eq_zero_iff.mp (by simpa using h.symm)
    simp [hm,ratTranslate,polyValue,hornerError]
  | cons a as ih =>
    cases M with
    | nil => simp at h
    | cons c cs =>
      have hl : as.length=cs.length := by simpa using h
      have hi := ih cs hl
      unfold hornerError at hi ⊢
      simp only [List.zip_cons_cons,List.map_cons,polyValue_cons,
        Rat.cast_add,Rat.cast_abs,Rat.cast_sub,Rat.cast_mul]
      change |((a:ℝ)+x*polyValue (ratTranslate as) x)-
        ((c:ℝ)+x*polyValue (ratTranslate cs) x)| ≤
          |(a:ℝ)-c|+(r:ℝ)*(hornerError as cs r:ℝ)
      have hh : (((a:ℝ)+x*polyValue (ratTranslate as) x)-
        ((c:ℝ)+x*polyValue (ratTranslate cs) x)) =
          ((a:ℝ)-c) + x*(polyValue (ratTranslate as) x-polyValue (ratTranslate cs) x) := by ring
      rw [hh]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_of_nonneg hx]
      exact add_le_add_right ((mul_le_mul_of_nonneg_left hi hx).trans
        (mul_le_mul_of_nonneg_right hxb ((abs_nonneg _).trans hi))) _

def ratQuotient (base : ℚ) : List ℚ → ℚ → List ℚ
  | [], _ => []
  | q::qs,d => let z := (q-d)/base; z::ratQuotient base qs z

def ratQuotientLast (base : ℚ) : List ℚ → ℚ → ℚ
  | [], d => d
  | q::qs,d => ratQuotientLast base qs ((q-d)/base)

theorem ratQuotient_eq (base : ℚ) (q : List ℚ) (d : ℚ) :
    ratTranslate (ratQuotient base q d) = quotientCoeffs (base:ℝ) (ratTranslate q) (d:ℝ) := by
  induction q generalizing d with
  | nil => rfl
  | cons q qs ih =>
    let z := (q-d)/base
    change (z:ℝ)::ratTranslate (ratQuotient base qs z) =
      ((q:ℝ)-(d:ℝ))/(base:ℝ)::quotientCoeffs (base:ℝ) (ratTranslate qs)
        (((q:ℝ)-(d:ℝ))/(base:ℝ))
    have hz : (z:ℝ)=((q:ℝ)-(d:ℝ))/(base:ℝ) := by simp [z]
    rw [ih z,hz]

theorem ratQuotientLast_eq (base : ℚ) (q : List ℚ) (d : ℚ) :
    (ratQuotientLast base q d:ℝ) = quotientLast (base:ℝ) (ratTranslate q) (d:ℝ) := by
  induction q generalizing d with
  | nil => rfl
  | cons q qs ih =>
    let z := (q-d)/base
    change (ratQuotientLast base qs z:ℝ) =
      quotientLast (base:ℝ) (ratTranslate qs) (((q:ℝ)-(d:ℝ))/(base:ℝ))
    have hz : (z:ℝ)=((q:ℝ)-(d:ℝ))/(base:ℝ) := by simp [z]
    rw [ih z,hz]

def ratAntideriv (n : ℕ) (a : List ℚ) : List ℚ :=
  (a.zipIdx n).map (fun a => a.1/(a.2:ℚ))

theorem ratAntideriv_eq (n : ℕ) (a : List ℚ) :
    ratTranslate (ratAntideriv n a) = antiderivCoeffs n (ratTranslate a) := by
  induction a generalizing n with
  | nil => rfl
  | cons a tail ih =>
    change ((a/(n:ℚ):ℚ):ℝ)::ratTranslate (ratAntideriv (n+1) tail) =
      ((a:ℝ)/(n:ℝ))::antiderivCoeffs (n+1) (ratTranslate tail)
    rw [Rat.cast_div,Rat.cast_natCast,ih]

theorem rpoly_cons (P : List ℚ) (c : ℚ) (x : ℝ) :
    polyValue (ratTranslate (c::P)) x=(c:ℝ)+x*polyValue (ratTranslate P) x := rfl

end Tri

end PartSieveTaylorRounded

section PartSieveTaylorCompare

open Set MeasureTheory intervalIntegral BuchstabSwitching

namespace Tri

theorem scaledF_cont :
    ContinuousOn scaledF (Ioi 0) :=
  continuousOn_id.mul (buchstabF_continuousOn 2)

theorem scaledf_cont :
    ContinuousOn scaledf (Ioi 0) :=
  continuousOn_id.mul (buchstabf_continuousOn 2)

theorem scaled_delay_shift (i : ℕ) (hi : 4 ≤ i) {x : ℝ} (hx : 0 ≤ x) :
    scaledF ((panelPoint i:ℝ)+x)-scaledF (panelPoint i:ℝ) =
      (∫ t in (0:ℝ)..x, scaledf ((panelPoint (i-4):ℝ)+t)/((panelPoint (i-4):ℝ)+t)) ∧
    scaledf ((panelPoint i:ℝ)+x)-scaledf (panelPoint i:ℝ) =
      (∫ t in (0:ℝ)..x, scaledF ((panelPoint (i-4):ℝ)+t)/((panelPoint (i-4):ℝ)+t)) := by
  have hp : (panelPoint (i-4):ℝ)=(panelPoint i:ℝ)-1 := by
    unfold panelPoint
    push_cast [Nat.cast_sub hi]
    ring
  have h₂ : 2 ≤ (panelPoint i:ℝ) := by
    unfold panelPoint
    push_cast
    have hcast : (4:ℝ) ≤ i := by exact_mod_cast hi
    linarith
  have h := scaled_delay h₂ (show (panelPoint i:ℝ) ≤ (panelPoint i:ℝ)+x by linarith)
  have hshift (J : ℝ → ℝ) :
      (∫ t in (0:ℝ)..x, J ((panelPoint (i-4):ℝ)+t)/((panelPoint (i-4):ℝ)+t)) =
      ∫ t in ((panelPoint i:ℝ)-1)..((panelPoint i:ℝ)+x-1), J t/t := by
    let b := (panelPoint (i-4):ℝ)
    let K (x : ℝ) := J x/x
    change (∫ t in (0:ℝ)..x, K (b+t)) = _
    have ht : b=(panelPoint i:ℝ)-1 := hp
    rw [intervalIntegral.integral_comp_add_left]
    rw [ht]
    simp only [add_zero]
    congr 1
    ring
  exact ⟨h.1.trans (hshift scaledf).symm,h.2.trans (hshift scaledF).symm⟩

theorem panel_pos (i : ℕ) : 0<(panelPoint i:ℝ) := by
  unfold panelPoint
  push_cast
  positivity

theorem panel_div_integrable {f : ℝ → ℝ} (hf : ContinuousOn f (Ioi 0))
    (i : ℕ) {x : ℝ} (hx : 0≤x) :
    IntervalIntegrable (fun t => f ((panelPoint i:ℝ)+t)/((panelPoint i:ℝ)+t)) volume 0 x := by
  have hp (t : ℝ) (ht : t∈Icc 0 x) : 0<(panelPoint i:ℝ)+t := by
    exact add_pos_of_pos_of_nonneg (panel_pos _) ht.1
  have hc : ContinuousOn (fun t : ℝ => (panelPoint i:ℝ)+t) (Icc 0 x) :=
    continuousOn_const.add continuousOn_id
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hx]
  exact (hf.comp hc (fun t ht => hp t ht)).div hc (fun t ht => (hp t ht).ne')

theorem panel_succ (i : ℕ) : (panelPoint (i+1):ℝ)=(panelPoint i:ℝ)+(1:ℝ)/4 := by
  unfold panelPoint
  push_cast
  ring

end Tri

end PartSieveTaylorCompare

section PartSieveTaylorCertificate

open Set MeasureTheory intervalIntegral BuchstabSwitching

namespace Tri

def quarter : ℚ := 1/4

def polyIncrement (T P : TaylorPanel) (a : ℚ) : List ℚ × ℚ :=
  let d := ratQuotient a P.coeff.dropLast 0
  ((polyValue T.coeff quarter)::ratAntideriv 1 d,
    P.coeff.getLastD 0-ratQuotientLast a P.coeff.dropLast 0)

def TaylorStepCheck (T P N : TaylorPanel) (a : ℚ) : Prop :=
  let (poly,r) := polyIncrement T P a
  N.coeff.length=poly.length ∧
  T.err+P.err*quarter/a+|r| *quarter^(poly.length)/((poly.length:ℚ)*a) +
    hornerError N.coeff poly quarter ≤ N.err

theorem polyValue_dropLast (p : List ℝ) (x : ℝ) :
    polyValue p x = polyValue p.dropLast x+x^(p.dropLast.length)*p.getLastD 0 := by
  induction p with
  | nil => simp [polyValue]
  | cons a t ih =>
    cases t with
    | nil => simp [polyValue]
    | cons b bs =>
      rw [List.dropLast_cons_cons]
      change a+x*polyValue (b::bs) x =
        a+x*polyValue (b::bs).dropLast x +
          x^((b::bs).dropLast.length+1)*(a::b::bs).getLastD 0
      rw [ih,pow_succ]
      simp only [List.getLastD,List.getLast_cons_cons]
      ring

theorem rat_quotient_length (a d : ℚ) (L : List ℚ) :
    (ratQuotient a L d).length=L.length := by
  induction L generalizing d with
  | nil => rfl
  | cons c tail ih => simp [ratQuotient,ih]

theorem translate_dropLast (L : List ℚ) :
    (ratTranslate L).dropLast=ratTranslate L.dropLast := by
  induction L with
  | nil => rfl
  | cons c tail ih =>
    cases tail with
    | nil => rfl
    | cons b bs =>
      change ((c:ℝ)::(b:ℝ)::ratTranslate bs).dropLast =
        ratTranslate ((c::b::bs).dropLast)
      rw [List.dropLast_cons_cons,List.dropLast_cons_cons]
      change (c:ℝ)::(ratTranslate (b::bs)).dropLast =
        (c:ℝ)::ratTranslate (b::bs).dropLast
      rw [ih]

theorem translate_last (L : List ℚ) :
    (ratTranslate L).getLastD 0 = (L.getLastD 0:ℝ) := by
  induction L with
  | nil => simp [ratTranslate]
  | cons c tail ih =>
    cases tail with
    | nil => simp [ratTranslate]
    | cons b bs => simpa [ratTranslate,List.getLastD] using ih

theorem ratTranslate_map (L : List ℚ) : ratTranslate L = L.map (fun t : ℚ => (t:ℝ)) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    change (a:ℝ)::ratTranslate L = (a:ℝ)::L.map (fun t : ℚ => (t:ℝ))
    rw [ih]

set_option maxHeartbeats 2000000 in
theorem TaylorPanel.step {T P N : TaylorPanel} {i : ℕ} (hi : 4 ≤ i)
    {f g : ℝ → ℝ} (hg : ContinuousOn g (Ioi 0))
    (ht : T.covers f (i-1)) (hp : P.covers g (i-4))
    (he : ∀ x : ℝ, 0 ≤ x → f ((panelPoint i:ℝ)+x)-f (panelPoint i:ℝ) =
      ∫ t in (0:ℝ)..x, g ((panelPoint (i-4):ℝ)+t)/((panelPoint (i-4):ℝ)+t))
    (hc : TaylorStepCheck T P N (panelPoint (i-4))) :
    N.covers f i := by
  intro x hx
  let a := panelPoint (i-4)
  let d := ratQuotient a P.coeff.dropLast 0
  let r := P.coeff.getLastD 0-ratQuotientLast a P.coeff.dropLast 0
  let A := polyValue T.coeff quarter
  have hstart : |f (panelPoint i:ℝ)-(A:ℝ)|≤(T.err:ℝ) := by
    have hh := TaylorPanel.at_rat ht (x:=quarter) (by norm_num [quarter]) le_rfl
    have hi' : i-1+1=i := by omega
    have hp := panel_succ (i-1)
    rw [hi'] at hp
    rw [Rat.cast_add] at hh
    change |f ((panelPoint (i-1):ℝ)+(quarter:ℝ))-(A:ℝ)|≤_ at hh
    have hq : (quarter:ℝ)=1/4 := by norm_num [quarter]
    rwa [hq,← hp] at hh
  have hcₐ : 0<(a:ℝ) := panel_pos _
  have hq (x : ℝ) : polyValue (ratTranslate P.coeff) x =
      ((a:ℝ)+x)*polyValue (ratTranslate d) x+(r:ℝ)*x^(ratTranslate d).length := by
    have hh := quotient_error (a:ℝ) x (ratTranslate P.coeff.dropLast) 0 hcₐ.ne'
    have hc := ratQuotient_eq a P.coeff.dropLast 0
    simp only [Rat.cast_zero] at hc
    rw [← hc] at hh
    have hh' := polyValue_dropLast (ratTranslate P.coeff) x
    rw [translate_dropLast,translate_last] at hh'
    have hl : (ratTranslate d).length = (ratTranslate P.coeff.dropLast).length := by
      simp [ratTranslate,d,rat_quotient_length]
    unfold r
    rw [Rat.cast_sub,ratQuotientLast_eq,Rat.cast_zero,hl]
    change ((a:ℝ)+x)*polyValue (ratTranslate d) x = _ at hh
    linear_combination hh' - hh
  have ht0 := taylor_step (A:=(A:ℝ)) (eStart:=(T.err:ℝ)) (ePrev:=(P.err:ℝ))
    (r:=(r:ℝ)) (prev:=g) (value:=fun y => f ((panelPoint i:ℝ)+y))
    (ratTranslate P.coeff) (ratTranslate d) hcₐ
    (by simpa only [add_zero] using hstart) (fun y hy => by
      simpa only [ratTranslate_map] using hp y hy) hq
    (fun y hy => panel_div_integrable hg _ hy.1) (fun y hy => by
      simpa only [add_zero] using he y hy.1) hx
  let c := (A::ratAntideriv 1 d)
  have hc' : N.coeff.length=c.length := hc.1
  have hn : c.length=(ratTranslate d).length+1 := by
    simp [c,ratAntideriv,ratTranslate,add_comm]
  have hb : ((quarter:ℚ):ℝ)=1/4 := by norm_num [quarter]
  have hx' : x≤(quarter:ℝ) := hb.symm ▸ hx.2
  have hcErr := hornerError_bound N.coeff c hc' hx.1 hx' rfl
  have ePrev : 0≤(P.err:ℝ) :=
    (abs_nonneg _).trans (hp 0 (by norm_num))
  have hlinear : (P.err:ℝ)*x/(a:ℝ) ≤ (P.err:ℝ)*(quarter:ℝ)/(a:ℝ) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx' ePrev) hcₐ.le
  have hpw := pow_le_pow_left₀ hx.1 hx' c.length
  have htail : |(r:ℝ)| *x^c.length/((c.length:ℝ)*(a:ℝ)) ≤
      |(r:ℝ)| *(quarter:ℝ)^c.length/((c.length:ℝ)*(a:ℝ)) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpw (abs_nonneg _))
      (mul_nonneg (Nat.cast_nonneg _) hcₐ.le)
  have htranslate : polyValue (ratTranslate c) x =
      (A:ℝ)+x*polyValue (antiderivCoeffs 1 (ratTranslate d)) x := by
    change (A:ℝ)+x*polyValue (ratTranslate (ratAntideriv 1 d)) x = _
    rw [ratAntideriv_eq]
  have hid : |f ((panelPoint i:ℝ)+x)-polyValue (ratTranslate c) x| ≤
      (T.err:ℝ)+(P.err:ℝ)*x/(a:ℝ) +
      |(r:ℝ)| *x^c.length/((c.length:ℝ)*(a:ℝ)) := by
    rw [htranslate,hn]
    exact ht0
  have hsigned : |polyValue (ratTranslate c) x-polyValue (ratTranslate N.coeff) x| ≤
      (hornerError N.coeff c quarter:ℝ) := by
    rwa [abs_sub_comm]
  have ht := (abs_sub_le (f ((panelPoint i:ℝ)+x)) (polyValue (ratTranslate c) x)
    (polyValue (ratTranslate N.coeff) x)).trans (add_le_add hid hsigned)
  have hc0 : (T.err:ℝ)+(P.err:ℝ)*(quarter:ℝ)/(a:ℝ) +
      |(r:ℝ)| *(quarter:ℝ)^c.length/((c.length:ℝ)*(a:ℝ)) +
      (hornerError N.coeff c quarter:ℝ) ≤ (N.err:ℝ) := by
    have he := hc.2
    change T.err+P.err*quarter/a+|r| *quarter^c.length/((c.length:ℚ)*a) +
      hornerError N.coeff c quarter ≤ N.err at he
    exact_mod_cast he
  simpa only [ratTranslate_map] using ht.trans
    ((add_le_add (add_le_add (add_le_add_right hlinear _) htail) le_rfl).trans hc0)

end Tri

end PartSieveTaylorCertificate

section PartSieveTaylorTable

open Set BuchstabSwitching

namespace Tri

def defaultUpPanel (k : ℕ) : TaylorPanel := ⟨2::List.replicate k 0,0⟩
def defaultLowPanel (k : ℕ) : TaylorPanel := ⟨List.replicate (k+1) 0,0⟩

structure TaylorTable where
  degree : ℕ
  up : Array TaylorPanel
  low : Array TaylorPanel

def TaylorTable.upper (T : TaylorTable) (i : ℕ) : TaylorPanel :=
  if i < 4 then defaultUpPanel T.degree else T.up[i-4]?.getD (defaultUpPanel T.degree)

def TaylorTable.lower (T : TaylorTable) (i : ℕ) : TaylorPanel :=
  if i<4 then defaultLowPanel T.degree else T.low[i-4]?.getD (defaultLowPanel T.degree)

def TaylorTable.Check (T : TaylorTable) (i : ℕ) : Prop :=
  TaylorStepCheck (T.upper (i-1)) (T.lower (i-4)) (T.upper i) (panelPoint (i-4)) ∧
  TaylorStepCheck (T.lower (i-1)) (T.upper (i-4)) (T.lower i) (panelPoint (i-4))

instance (T : TaylorTable) (i : ℕ) : Decidable (T.Check i) := by
  unfold TaylorTable.Check TaylorStepCheck
  infer_instance

def TaylorTable.check (T : TaylorTable) (n : ℕ) : Bool :=
  (List.range n).all fun i => if 4 ≤ i then decide (T.Check i) else true

theorem scaledF_seed {i : ℕ} (hi : i<4) (d : ℕ) :
    (defaultUpPanel d).covers scaledF i := by
  intro x hx
  have hi' : (i:ℝ)≤3 := by exact_mod_cast (show i≤3 by omega)
  have hpos : 0<(panelPoint i:ℝ)+x := add_pos_of_pos_of_nonneg (panel_pos _) hx.1
  have hle : (panelPoint i:ℝ)+x≤2 := by
    unfold panelPoint
    push_cast
    linarith [hx.2]
  unfold defaultUpPanel scaledF
  rw [buchstabF_on_zero_three 2 hpos (by linarith)]
  have hz (n : ℕ) : polyValue (List.replicate n (0:ℝ)) x=0 := by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ,polyValue_cons,ih]
  simp only [List.map_cons,List.map_replicate,Rat.cast_ofNat,Rat.cast_zero,polyValue_cons,hz,
    mul_zero,add_zero]
  rw [mul_div_cancel₀ _ hpos.ne',sub_self,abs_zero]

theorem scaledf_seed {i : ℕ} (hi : i<4) (d : ℕ) :
    (defaultLowPanel d).covers scaledf i := by
  intro x hx
  have hi' : (i:ℝ)≤3 := by exact_mod_cast (show i≤3 by omega)
  have hle : (panelPoint i:ℝ)+x≤2 := by
    unfold panelPoint
    push_cast
    linarith [hx.2]
  unfold defaultLowPanel scaledf
  rw [buchstabf_le_two 2 hle]
  have hz (n : ℕ) : polyValue (List.replicate n (0:ℝ)) x=0 := by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ,polyValue_cons,ih]
  simp [hz]

theorem TaylorTable.checked {T : TaylorTable} {n : ℕ} (h : T.check n=true)
    {i : ℕ} (hi : i < n) : (T.upper i).covers scaledF i ∧ (T.lower i).covers scaledf i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases hi₀ : i<4
    · simp only [TaylorTable.upper,TaylorTable.lower,hi₀,ite_true]
      exact ⟨scaledF_seed hi₀ _,scaledf_seed hi₀ _⟩
    · have hi₄ : 4 ≤ i := by omega
      have he := List.all_eq_true.mp h i (List.mem_range.mpr hi)
      simp only [hi₄,ite_true,decide_eq_true_eq] at he
      have h₁ := ih (i-1) (by omega) (by omega)
      have h₄ := ih (i-4) (by omega) (by omega)
      exact ⟨TaylorPanel.step hi₄ scaledf_cont h₁.1 h₄.2
        (fun x hx => (scaled_delay_shift i hi₄ hx).1) he.1,
        TaylorPanel.step hi₄ scaledF_cont h₁.2 h₄.1
        (fun x hx => (scaled_delay_shift i hi₄ hx).2) he.2⟩

end Tri

end PartSieveTaylorTable
