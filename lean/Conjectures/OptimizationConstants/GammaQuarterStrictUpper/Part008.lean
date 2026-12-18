import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Data.Int.Basic
import Mathlib.Data.List.Range
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic
import Conjectures.OptimizationConstants.GammaQuarterStrictUpper.Part006
import Conjectures.OptimizationConstants.GammaQuarterStrictUpper.Part007

-- 来源单元：GammaUniformBudget
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
noncomputable section
namespace GammaMeasure.UniformLaw
open Real Finset Scalar

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rangeValue (v : ℝ) (l u : ℚ) : Value :=
  ⟨max l (min u v),l,u,decide (l ≤ u),by
    intro h
    exact ⟨le_max_left ..,max_le (by exact_mod_cast of_decide_eq_true h) (min_le_left ..)⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rangeValue_val {v : ℝ} {l u : ℚ} (h : (l : ℝ) ≤ v ∧ v ≤ u) :
    (rangeValue v l u).val = v := by
  change max _ (min _ _) = _
  rw [min_eq_right h.2,max_eq_right h.1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
structure NormalizedInput where
  scale : ℝ
  dimension : ℝ
  count : ℝ
  centroid : ℝ
  moment : ℝ
  period : ℝ
  deriving Inhabited

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countLo (hex : Bool) : ℚ := if hex then 1276.40 else 1209.26
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def countHi (hex : Bool) : ℚ := if hex then 1279.58 else 1212.30
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rmsHi (hex : Bool) : ℚ := if hex then 13.505 else 13.941
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def centroidHi (hex : Bool) : ℚ := if hex then 0.01203 else 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maxScale (hex : Bool) : ℚ := if hex then 212133 else 264576

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
structure NormalizedInput.Valid (hex : Bool) (i : NormalizedInput) : Prop where
  t : 48 ≤ i.scale ∧ i.scale ≤ maxScale hex
  d : 0 ≤ i.dimension ∧ i.dimension ≤ 1
  n : (countLo hex:ℝ) ≤ i.count ∧ i.count ≤ countHi hex
  m₁ : 0 ≤ i.centroid ∧ i.centroid ≤ centroidHi hex
  m₂ : 0 ≤ i.moment ∧ i.moment ≤ ((rmsHi hex)^2:ℚ)
  ω : 2 ≤ i.period ∧ i.period ≤ 6


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem geometry_ranges (hex : Bool) :
    (countLo hex:ℝ) ≤ (geometry hex).1.val ∧
    (geometry hex).2.1.val ≤ countHi hex ∧ (geometry hex).2.2.val ≤ rmsHi hex := by
  have check : (geometry hex).1.ok && (geometry hex).2.1.ok && (geometry hex).2.2.ok &&
      decide (countLo hex ≤ (geometry hex).1.lo ∧ (geometry hex).2.1.hi ≤ countHi hex ∧
        (geometry hex).2.2.hi ≤ rmsHi hex) := by
    cases hex <;> decide +kernel
  simp only [Bool.and_eq_true_iff,decide_eq_true_eq] at check
  obtain ⟨⟨⟨v,w⟩,z⟩,lo,hi,rms⟩ := check
  exact ⟨(by exact_mod_cast lo : (countLo hex:ℝ) ≤ (geometry hex).1.lo).trans
      (((geometry hex).1.sound v).1),
    (((geometry hex).2.1.sound w).2).trans (by exact_mod_cast hi),
    (((geometry hex).2.2.sound z).2).trans (by exact_mod_cast rms)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def physicalInput (hex : Bool) (d : ℕ) : NormalizedInput :=
  let t : ℝ := scale d
  let I := (cell hex d).I hex
  let ω := chartOmega hex
  ⟨t,d/t^2,I.card/t^2, diskMu1 I (DiskCell.node hex)/(ω*t),
    diskMu2 I (DiskCell.node hex)/(ω*t)^2,ω⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem physical_valid {hex : Bool} {d : ℕ} (hd : 1 ≤ d) (cap : d ≤ degreeCap hex) :
    (physicalInput hex d).Valid hex := by
  let t := scale d
  let I := (cell hex d).I hex
  let ω := chartOmega hex
  obtain ⟨floor,upper,dim,_⟩ := scale_bounds d (degreeCap hex) hd cap
  have floor' : (48:ℝ) ≤ t := by exact_mod_cast floor
  have tp : 0 < (t:ℝ) := by linarith
  have tp2 := sq_pos_of_pos tp
  have tmax : (scale (degreeCap hex):ℝ) ≤ maxScale hex := by
    have hs : scale (degreeCap hex) ≤ (if hex then 212133 else 264576) := by
      cases hex <;> decide +kernel
    cases hex <;> norm_num [maxScale] at hs ⊢ <;> exact_mod_cast hs
  have vp := spacing_pos hex
  have ⟨op,ou⟩ := chart_period_bounds hex
  have op' : 0 < ω := by dsimp [ω]; linarith
  have top : ω ≤ 6 := by
    have := (div_lt_iff₀ pi_pos).mp ou
    dsimp [ω]
    linarith [pi_lt_four]
  have ⟨nl,nu,_⟩ := scaled_geometry hex t floor
  have ⟨ml,mu⟩ := physical_moments hex t floor op'.le
  have ⟨gl,gu,gr⟩ := geometry_ranges hex
  obtain ⟨cl,cu,cr⟩ := geometry_spec hex
  rw [cl] at gl
  rw [cu] at gu
  rw [cr] at gr
  have countL := (le_div_iff₀ vp).mp gl
  have countU := (div_le_iff₀ vp).mp gu
  have lb := mul_le_mul_of_nonneg_left countL tp2.le
  have ub := mul_le_mul_of_nonneg_left countU tp2.le
  change (t:ℝ)^2*_ ≤ (I.card:ℝ)*_ at nl
  change (I.card:ℝ)*_ ≤ (t:ℝ)^2*_ at nu
  have den := mul_pos op' tp
  have rmsB := (sqrt_le_iff).mp gr
  constructor
  · exact ⟨floor',(by exact_mod_cast upper : (t:ℝ) ≤ scale (degreeCap hex)).trans tmax⟩
  · exact ⟨div_nonneg (Nat.cast_nonneg _) tp2.le,(div_le_one tp2).mpr (by exact_mod_cast dim)⟩
  · change (countLo hex:ℝ) ≤ (I.card:ℝ)/(t:ℝ)^2 ∧ (I.card:ℝ)/(t:ℝ)^2 ≤ (countHi hex:ℝ)
    rw [le_div_iff₀ tp2,div_le_iff₀ tp2]
    constructor
    · apply le_of_mul_le_mul_right (a := latticeSpacing hex) _ vp
      nlinarith only [lb,nl]
    · apply le_of_mul_le_mul_right (a := latticeSpacing hex) _ vp
      nlinarith only [ub,nu]
  · change 0 ≤ diskMu1 I _ / _ ∧ _ ≤ _
    constructor
    · exact div_nonneg (div_nonneg (norm_nonneg _) (Nat.cast_nonneg _)) den.le
    · apply (div_le_iff₀ den).mpr
      apply ml.trans
      cases hex
      · norm_num [centroidHi]
      · have sq := sq_sqrt (by positivity : 0 ≤ (3:ℝ))
        have lim : sqrt 3 ≤ 1.7321 := by nlinarith [sqrt_nonneg 3]
        norm_num [centroidHi]
        nlinarith only [op',mul_le_mul_of_nonneg_left lim op'.le,
          mul_le_mul_of_nonneg_left floor' op'.le]
  · constructor
    · exact div_nonneg (div_nonneg (sum_nonneg (fun _ _ => sq_nonneg _)) (Nat.cast_nonneg _))
        (sq_nonneg _)
    · change diskMu2 I _ / (ω*(t:ℝ))^2 ≤ _
      push_cast
      change diskMu2 I (DiskCell.node hex) ≤ (ω*(t:ℝ))^2 * _ at mu
      rw [mul_comm ((ω*(t:ℝ))^2)] at mu
      exact ((div_le_iff₀ (sq_pos_of_pos den)).mpr mu).trans rmsB.2
  · exact ⟨op,top⟩


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def SameBox (a b : Value) : Prop := a.lo=b.lo ∧ a.hi=b.hi ∧ a.ok=b.ok

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
structure BoxFamily where
  atInput : NormalizedInput → Value
  independent : ∀ i j, SameBox (atInput i) (atInput j)

namespace BoxFamily
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def constant (v : Value) : BoxFamily := ⟨fun _ => v, fun _ _ => ⟨rfl,rfl,rfl⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def coord (f : NormalizedInput → ℝ) (l u : ℚ) : BoxFamily :=
  ⟨fun i => rangeValue (f i) l u,fun _ _ => ⟨rfl,rfl,rfl⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def unary (f : Value → Value)
    (hf : ∀ a b, SameBox a b → SameBox (f a) (f b)) (a : BoxFamily) : BoxFamily :=
  ⟨fun i => f (a.atInput i), fun i j => hf _ _ (a.independent i j)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def binary (f : Value → Value → Value)
    (hf : ∀ a b c d, SameBox a c → SameBox b d → SameBox (f a b) (f c d))
    (a b : BoxFamily) : BoxFamily :=
  ⟨fun i => f (a.atInput i) (b.atInput i),
    fun i j => hf _ _ _ _ (a.independent i j) (b.independent i j)⟩





set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def add := binary plus (by (intro a b c d ha hb;    cases a with | mk av al au ak asound =>     cases b with | mk bv bl bu bk bsound =>      cases c with | mk cv cl cu ck csound =>       cases d with | mk dv dl du dk dsound =>        change al=cl ∧ au=cu ∧ ak=ck at ha;        change bl=dl ∧ bu=du ∧ bk=dk at hb;        obtain ⟨h₁,h₂,h₃⟩ := ha;        obtain ⟨h₄,h₅,h₆⟩ := hb;        subst cl; subst cu; subst ck; subst dl; subst du; subst dk;        exact ⟨rfl,rfl,rfl⟩))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sub := binary minus (by (intro a b c d ha hb;    cases a with | mk av al au ak asound =>     cases b with | mk bv bl bu bk bsound =>      cases c with | mk cv cl cu ck csound =>       cases d with | mk dv dl du dk dsound =>        change al=cl ∧ au=cu ∧ ak=ck at ha;        change bl=dl ∧ bu=du ∧ bk=dk at hb;        obtain ⟨h₁,h₂,h₃⟩ := ha;        obtain ⟨h₄,h₅,h₆⟩ := hb;        subst cl; subst cu; subst ck; subst dl; subst du; subst dk;        exact ⟨rfl,rfl,rfl⟩))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def mul := binary times (by (intro a b c d ha hb;    cases a with | mk av al au ak asound =>     cases b with | mk bv bl bu bk bsound =>      cases c with | mk cv cl cu ck csound =>       cases d with | mk dv dl du dk dsound =>        change al=cl ∧ au=cu ∧ ak=ck at ha;        change bl=dl ∧ bu=du ∧ bk=dk at hb;        obtain ⟨h₁,h₂,h₃⟩ := ha;        obtain ⟨h₄,h₅,h₆⟩ := hb;        subst cl; subst cu; subst ck; subst dl; subst du; subst dk;        exact ⟨rfl,rfl,rfl⟩))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def div := binary divide (by (intro a b c d ha hb;    cases a with | mk av al au ak asound =>     cases b with | mk bv bl bu bk bsound =>      cases c with | mk cv cl cu ck csound =>       cases d with | mk dv dl du dk dsound =>        change al=cl ∧ au=cu ∧ ak=ck at ha;        change bl=dl ∧ bu=du ∧ bk=dk at hb;        obtain ⟨h₁,h₂,h₃⟩ := ha;        obtain ⟨h₄,h₅,h₆⟩ := hb;        subst cl; subst cu; subst ck; subst dl; subst du; subst dk;        exact ⟨rfl,rfl,rfl⟩))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def max := binary maximum (by (intro a b c d ha hb;    cases a with | mk av al au ak asound =>     cases b with | mk bv bl bu bk bsound =>      cases c with | mk cv cl cu ck csound =>       cases d with | mk dv dl du dk dsound =>        change al=cl ∧ au=cu ∧ ak=ck at ha;        change bl=dl ∧ bu=du ∧ bk=dk at hb;        obtain ⟨h₁,h₂,h₃⟩ := ha;        obtain ⟨h₄,h₅,h₆⟩ := hb;        subst cl; subst cu; subst ck; subst dl; subst du; subst dk;        exact ⟨rfl,rfl,rfl⟩))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqrt := unary root (by (intro a b h;    cases a with | mk av al au ak asound =>     cases b with | mk bv bl bu bk bsound =>      change al=bl ∧ au=bu ∧ ak=bk at h;      obtain ⟨h₁,h₂,h₃⟩ := h;      subst bl; subst bu; subst bk;      exact ⟨rfl,rfl,rfl⟩))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def log := unary logarithm (by (intro a b h;    cases a with | mk av al au ak asound =>     cases b with | mk bv bl bu bk bsound =>      change al=bl ∧ au=bu ∧ ak=bk at h;      obtain ⟨h₁,h₂,h₃⟩ := h;      subst bl; subst bu; subst bk;      exact ⟨rfl,rfl,rfl⟩))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
instance : Add BoxFamily := ⟨add⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
instance : Sub BoxFamily := ⟨sub⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
instance : Mul BoxFamily := ⟨mul⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
instance : Div BoxFamily := ⟨div⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
instance (n : ℕ) : OfNat BoxFamily n := ⟨constant (rat n)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pow (a : BoxFamily) (n : ℕ) : BoxFamily := unary (fun v => v^n) (by
  intro u v h
  induction n with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    have f : ∀ a b c d, SameBox a c → SameBox b d → SameBox (times a b) (times c d) := by
      (intro a b c d ha hb;    cases a with | mk av al au ak asound =>     cases b with | mk bv bl bu bk bsound =>      cases c with | mk cv cl cu ck csound =>       cases d with | mk dv dl du dk dsound =>        change al=cl ∧ au=cu ∧ ak=ck at ha;        change bl=dl ∧ bu=du ∧ bk=dk at hb;        obtain ⟨h₁,h₂,h₃⟩ := ha;        obtain ⟨h₄,h₅,h₆⟩ := hb;        subst cl; subst cu; subst ck; subst dl; subst du; subst dk;        exact ⟨rfl,rfl,rfl⟩)
    exact f _ _ _ _ ih h) a
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
instance : HPow BoxFamily ℕ BoxFamily := ⟨pow⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
@[simp] theorem at_plus (a b : BoxFamily) (i) : (a+b).atInput i = a.atInput i + b.atInput i := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
@[simp] theorem at_minus (a b : BoxFamily) (i) : (a-b).atInput i = a.atInput i - b.atInput i := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
@[simp] theorem at_times (a b : BoxFamily) (i) : (a*b).atInput i = a.atInput i * b.atInput i := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
@[simp] theorem at_divide (a b : BoxFamily) (i) : (a/b).atInput i = a.atInput i / b.atInput i := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
@[simp] theorem at_num (n : ℕ) (i) : (ofNat(n) : BoxFamily).atInput i = ofNat(n) := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
@[simp] theorem at_pow (a : BoxFamily) (n : ℕ) (i) :
    (a^n).atInput i = (a.atInput i)^n := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
@[simp] theorem at_sqrt (a : BoxFamily) (i) : a.sqrt.atInput i = root (a.atInput i) := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
@[simp] theorem at_log (a : BoxFamily) (i) : a.log.atInput i = logarithm (a.atInput i) := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
@[simp] theorem at_max (a b : BoxFamily) (i) :
    (max a b).atInput i = maximum (a.atInput i) (b.atInput i) := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
@[simp] theorem at_constant (a : Value) (i) : (constant a).atInput i = a := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
@[simp] theorem at_coord (f : NormalizedInput → ℝ) (l u : ℚ) (i) :
    (coord f l u).atInput i = rangeValue (f i) l u := rfl
end BoxFamily



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def budgetProgram (hex : Bool) : BoxFamily × BoxFamily :=
  let t := BoxFamily.coord NormalizedInput.scale 48 (maxScale hex)
  let d := BoxFamily.coord NormalizedInput.dimension 0 1
  let N := BoxFamily.coord NormalizedInput.count (countLo hex) (countHi hex)
  let m₁ := BoxFamily.coord NormalizedInput.centroid 0 (centroidHi hex)
  let m₂ := BoxFamily.coord NormalizedInput.moment 0 ((rmsHi hex)^2)
  let ω := BoxFamily.coord NormalizedInput.period 2 6
  let e := 1/t
  let e2 := e^(2:ℕ)
  let x := 8000000*t
  let bs := 54*(36+e)
  let b := bs*t
  let K := (36+e)*t+4
  let A := (9/5)/(54+1/((36+e)*t))+1/x
  let Z := 4*A*54+3*54/x+1/x
  let lx := if hex then 0 else BoxFamily.log (5/4)
  let ρ := BoxFamily.log 4+A*lx+bs*BoxFamily.log (4*K)/8000000
  let col := A*lx+bs/8+bs*BoxFamily.log (3*K)/8000000
  let ell := BoxFamily.log 4+BoxFamily.constant (rat (103883/100000))*(1+BoxFamily.log b)
  let q : BoxFamily := 5/4
  let cost := d*((1+q)*col+(Z+q)*ell)+q*ρ*e2+
    (1+q)*(d+e2)*BoxFamily.log ((A*x+1)*(b+1))/(2*x) + BoxFamily.log 3*e2/x
  let rad := 20+e/2
  let r := 20+3*e/2
  let out := 4*r
  let v := BoxFamily.constant (spacing hex)
  let σ (w : BoxFamily) := BoxFamily.log 8*e2+(BoxFamily.constant piBox)*(w+e/ω)^(2:ℕ)/(2*v)
  let cf := 2*A+bs/8000000
  let growth := cf*σ out+A*BoxFamily.log 3*e2+bs/8000000*BoxFamily.log (1+2*ω*t*out)*e2
  let common := cf*σ r+A*lx*e2+(BoxFamily.log (8/7)+BoxFamily.log b)*e2/x+
    bs*BoxFamily.log (4*K)/8000000*e2
  let V (w : BoxFamily) := w^(2:ℕ)+m₂+2*w*m₁
  let vs := 1/(16*r)
  let gain := N*(BoxFamily.log (out/BoxFamily.sqrt (V r))-vs*m₁-vs^(2:ℕ)*m₂/(2*(1-vs*rad)))
  let n := N-e2
  let c := (BoxFamily.constant piBox)/v
  let X (w : BoxFamily) := n*(BoxFamily.log ((1+e2/n)*c*V w/n)/2+1/2-BoxFamily.log (9/10))+
    e2*(900+BoxFamily.log (ω*(w+rad)*t))
  let hermite := BoxFamily.max (X r) (X out-gain)+(n/8+400*e2)/2+(n/64+400*e2)/4+
    BoxFamily.log (2*N*t^(2:ℕ)*x*x)*e2/x
  let err := BoxFamily.max (hermite+BoxFamily.log 64*e2) (Z*BoxFamily.log 64*e2)+common
  (gain-cost-growth, (if hex then 16100 else 15200)-(8+e/1000000)*(cost+err))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def normalizedMargins (hex : Bool) (i : NormalizedInput) : Value × Value :=
  ((budgetProgram hex).1.atInput i,(budgetProgram hex).2.atInput i)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem normalized_positive (hex : Bool) (i : NormalizedInput) :
    0 < (normalizedMargins hex i).1.val ∧ 0 < (normalizedMargins hex i).2.val := by
  have lower (a : BoxFamily) (h : (a.atInput default).ok && decide (0 < (a.atInput default).lo)) :
      0 < (a.atInput i).val := by
    apply lt_of_le_of_lt (by norm_num : (0:ℝ) ≤ ((0:ℚ):ℝ))
    apply lower_of_check
    obtain ⟨l,_,k⟩ := a.independent i default
    rwa [l,k]
  have check (h : Bool) : 0 < ((budgetProgram h).1.atInput i).val ∧
      0 < ((budgetProgram h).2.atInput i).val := by
    cases h
    · exact ⟨lower (budgetProgram false).1 (by decide +kernel),
        lower (budgetProgram false).2 (by decide +kernel)⟩
    · exact ⟨lower (budgetProgram true).1 (by decide +kernel),
        lower (budgetProgram true).2 (by decide +kernel)⟩
  exact check hex

end GammaMeasure.UniformLaw

end
end

-- 来源单元：GammaUniformTransport
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
noncomputable section
namespace GammaMeasure.UniformLaw
open Real Finset




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cardinal_scale {n t ω V R c L : ℝ} (hn : 0 < n) (ht : 0 < t) (ho : 0 < ω)
    (hv : 0 < V) (hc : 0 < c)
    (low : n / 2 * log (n / c) + n * (log (9 / 10) - 1 / 2) - 900 ≤ L) :
    n/2*log ((n+1)*(ω*t)^2*V/n)+log (ω*t*R)-(n*log ω+L) ≤
      t^2*((n/t^2)*(log ((1+(1/t)^2/(n/t^2))*c*V/(n/t^2))/2+
        1/2-log (9/10))+(1/t)^2*(900+log (ω*R*t))) := by
  have h1 : 1+(1/t)^2/(n/t^2) = (n+1)/n := by field_simp
  have h2 : (n+1)*(ω*t)^2*V/n = ω^2*((n+1)/n*c*V/(n/t^2))*(n/c) := by
    field_simp
  have pos : 0 < (n+1)/n*c*V/(n/t^2) := by positivity
  rw [h1,h2,log_mul (by positivity) (by positivity), log_mul (by positivity) pos.ne',
    log_pow, show ω*t*R=ω*R*t by ring]
  have ident (a b : ℝ) : t^2*(n/t^2*a+(1/t)^2*b)=n*a+b := by field_simp
  rw [ident]
  linarith

namespace NormalizedInput

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def e (i : NormalizedInput) := 1/i.scale
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def x (i : NormalizedInput) := 8000000*i.scale
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bs (i : NormalizedInput) := 54*(36+i.e)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b (i : NormalizedInput) := i.bs*i.scale
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def K (i : NormalizedInput) := (36+i.e)*i.scale+4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def A (i : NormalizedInput) := (9/5)/(54+1/((36+i.e)*i.scale))+1/i.x
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Z (i : NormalizedInput) := 4*i.A*54+3*54/i.x+1/i.x

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def lx (hex : Bool) : ℝ := if hex then 0 else log (5/4)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def ρ (i : NormalizedInput) (hex : Bool) :=
  log 4+i.A*lx hex+i.bs*log (4*i.K)/8000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def col (i : NormalizedInput) (hex : Bool) :=
  i.A*lx hex+i.bs/8+i.bs*log (3*i.K)/8000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def ell (i : NormalizedInput) := log 4+(103883/100000)*(1+log i.b)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cost (i : NormalizedInput) (hex : Bool) :=
  let q : ℝ := 5/4
  i.dimension*((1+q)*i.col hex+(i.Z+q)*i.ell)+q*i.ρ hex*i.e^2+
    (1+q)*(i.dimension+i.e^2)*log ((i.A*i.x+1)*(i.b+1))/(2*i.x) + log 3*i.e^2/i.x

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rad (i : NormalizedInput) := 20+i.e/2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def r (i : NormalizedInput) := 20+3*i.e/2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def σ (i : NormalizedInput) (hex : Bool) (w : ℝ) :=
  log 8*i.e^2+π*(w+i.e/i.period)^2/(2*latticeSpacing hex)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cf (i : NormalizedInput) := 2*i.A+i.bs/8000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def growth (i : NormalizedInput) (hex : Bool) :=
  let w := 4*i.r
  i.cf*i.σ hex w+i.A*log 3*i.e^2+i.bs/8000000*log (1+2*i.period*i.scale*w)*i.e^2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def common (i : NormalizedInput) (hex : Bool) :=
  i.cf*i.σ hex i.r+i.A*lx hex*i.e^2+(log (8/7)+log i.b)*i.e^2/i.x+
    i.bs*log (4*i.K)/8000000*i.e^2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def V (i : NormalizedInput) (w : ℝ) := w^2+i.moment+2*w*i.centroid
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def vs (i : NormalizedInput) := 1/(16*i.r)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def gain (i : NormalizedInput) :=
  i.count*(log (4*i.r/sqrt (i.V i.r))-i.vs*i.centroid-i.vs^2*i.moment/(2*(1-i.vs*i.rad)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n (i : NormalizedInput) := i.count-i.e^2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def X (i : NormalizedInput) (hex : Bool) (w : ℝ) :=
  let c := π/latticeSpacing hex
  i.n*(log ((1+i.e^2/i.n)*c*i.V w/i.n)/2+1/2-log (9/10))+
    i.e^2*(900+log (i.period*(w+i.rad)*i.scale))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hermite (i : NormalizedInput) (hex : Bool) :=
  max (i.X hex i.r) (i.X hex (4*i.r)-i.gain)+(i.n/8+400*i.e^2)/2+
    (i.n/64+400*i.e^2)/4+log (2*i.count*i.scale^2*i.x*i.x)*i.e^2/i.x
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def error (i : NormalizedInput) (hex : Bool) :=
  max (i.hermite hex+log 64*i.e^2) (i.Z*log 64*i.e^2)+i.common hex

end NormalizedInput
open Scalar
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem normalized_slacks {hex : Bool} {i : NormalizedInput} (v : i.Valid hex) :
    0 < i.gain-i.cost hex-i.growth hex ∧
    0 < (slopeFactor hex:ℝ)-(8+i.e/1000000)*(i.cost hex+i.error hex) := by
  have h := normalized_positive hex i
  have rt (x : Value) : (root x).val = sqrt x.val := rfl
  have lg (x : Value) : (logarithm x).val = log x.val := rfl
  have mx (x y : Value) : (maximum x y).val = max x.val y.val := rfl
  have u : (rangeValue i.scale 48 (maxScale hex)).val = i.scale :=
    rangeValue_val (by simpa using v.t)
  have d : (rangeValue i.dimension 0 1).val = i.dimension :=
    rangeValue_val (by simpa using v.d)
  have m₁ := rangeValue_val (v := i.centroid) (l := 0) (u := centroidHi hex) (by simpa using v.m₁)
  have m₂ := rangeValue_val (v := i.moment) (l := 0) (u := (rmsHi hex)^2) (by simpa using v.m₂)
  have ω := rangeValue_val (v := i.period) (l := 2) (u := 6) (by simpa using v.ω)
  have cnt := rangeValue_val v.n
  cases hex <;>
    simpa only [normalizedMargins, budgetProgram, BoxFamily.at_plus, BoxFamily.at_minus,
      BoxFamily.at_times, BoxFamily.at_divide, BoxFamily.at_sqrt, BoxFamily.at_pow,
      BoxFamily.at_log, BoxFamily.at_max, BoxFamily.at_coord, BoxFamily.at_num,
      BoxFamily.at_constant, slopeFactor, NormalizedInput.e, NormalizedInput.x,
      NormalizedInput.bs, NormalizedInput.b, NormalizedInput.K, NormalizedInput.A,
      NormalizedInput.Z, NormalizedInput.lx, NormalizedInput.ρ, NormalizedInput.col,
      NormalizedInput.ell, NormalizedInput.cost, NormalizedInput.rad, NormalizedInput.r,
      NormalizedInput.σ, NormalizedInput.cf, NormalizedInput.growth, NormalizedInput.common,
      NormalizedInput.V, NormalizedInput.vs, NormalizedInput.gain, NormalizedInput.n,
      NormalizedInput.X, NormalizedInput.hermite, NormalizedInput.error, spacing, latticeSpacing,
      ↓reduceIte, Bool.false_eq_true, val_add, val_mul, val_sub, val_div, val_pow, val_num,
      rat_val, rt, lg, mx, u,d,m₁,m₂,ω,cnt, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero,
      Rat.cast_div, Rat.cast_ofNat,
      show piBox.val = π from rfl] using h



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
structure Realization (hex : Bool) (c : DiskCell) (i : NormalizedInput) : Prop where
  tp : 0 < i.scale
  wp : 0 < i.period
  period : chartOmega hex = i.period
  dim : (c.upperDegree:ℝ) = i.dimension*i.scale^2
  card : ((c.I hex).card:ℝ) = i.count*i.scale^2
  count : 2 ≤ (c.I hex).card
  m₁ : diskMu1 (c.I hex) (DiskCell.node hex) = (i.period*i.scale)*i.centroid
  m₂ : diskMu2 (c.I hex) (DiskCell.node hex) = (i.period*i.scale)^2*i.moment
  x : c.x = i.x
  A : c.A = i.A
  Z : c.V = i.Z
  Q : c.Q = 5/4
  rows : (c.rows:ℝ)+4 = i.K
  b : (c.verticalDegree:ℝ) = i.b
  jet : (c.jetScale:ℝ) = 8*i.scale
  rad : c.radius hex = i.period*i.scale*i.rad
  inner : c.inner hex = i.period*i.scale*i.r
  outer : c.outer hex = i.period*i.scale*(4*i.r)
  slope : (c.slope:ℝ) = (slopeFactor hex:ℝ)*i.scale^3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem realize {hex : Bool} {d : ℕ} (hd : 1 ≤ d) (cap : d ≤ degreeCap hex) :
    Realization hex (cell hex d) (physicalInput hex d) := by
  let t : ℝ := scale d
  let ω := chartOmega hex
  let c := cell hex d
  have h : 0 < t := by
    have h : (48:ℝ) ≤ t := by dsimp [t]; exact_mod_cast (scale_bounds d _ hd cap).1
    linarith
  have o : 0 < ω := by
    have := (chart_period_bounds hex).1
    dsimp [ω]; linarith
  have hrow : 0 < (36*t+1) := by positivity
  have eqb : (36+1/t)*t=36*t+1 := by field_simp
  have eqA : (9/5:ℝ)*(36*t+1)/(54*(36*t+1)+1) =
      (9/5)/(54+1/((36+1/t)*t)) := by
    rw [eqb]
    have den : 54+1/(36*t+1) ≠ 0 := by positivity
    have den' : 54*(36*t+1)+1 ≠ 0 := by positivity
    field_simp
  have card : 2 ≤ (c.I hex).card := by
    let v := physical_valid hd cap
    have hn := v.n.1
    have l : (2:ℝ) ≤ countLo hex := by cases hex <;> norm_num [countLo]
    change (countLo hex:ℝ) ≤ ((c.I hex).card:ℝ)/t^2 at hn
    have b := (le_div_iff₀ (sq_pos_of_pos h)).mp (l.trans hn)
    have ht : (48:ℝ) ≤ t := by dsimp [t]; exact_mod_cast (scale_bounds d _ hd cap).1
    exact_mod_cast (by nlinarith [sq_nonneg (t-1)] : (2:ℝ) ≤ (c.I hex).card)
  have hx : (cell hex d).x = (physicalInput hex d).x := by
    change (((8*scale d:ℕ):ℝ)*1000000) = 8000000*t
    push_cast; dsimp [t]; ring
  have ha : (cell hex d).A = (physicalInput hex d).A := by
    unfold DiskCell.A NormalizedInput.A
    rw [hx]
    congr 1
    change (18:ℝ)/10*((36*scale d+1:ℕ):ℝ)/(((54*(36*scale d+1):ℕ):ℝ)+1) = _
    push_cast
    rw [show (18:ℝ)/10 = 9/5 by norm_num]
    exact eqA
  constructor
  · exact h
  · exact o
  · rfl
  · change (d:ℝ) = d/t^2*t^2; field_simp
  · change ((c.I hex).card:ℝ) = ((c.I hex).card:ℝ)/t^2*t^2; field_simp
  · exact card
  · change _ = (ω*t)*(_/(ω*t)); field_simp
  · change _ = (ω*t)^2*(_/(ω*t)^2); field_simp
  · exact hx
  · exact ha
  · unfold DiskCell.V NormalizedInput.Z
    rw [hx,ha]
    change (4*_ * ((54*(36*scale d+1):ℕ):ℝ) +
      3*((54*(36*scale d+1):ℕ):ℝ)/(8000000*t)) /
        ((36*scale d+1:ℕ):ℝ) + 1/(8000000*t) = _
    push_cast
    change (4*_ * (54*(36*t+1))+3*(54*(36*t+1))/(8000000*t))/(36*t+1)+1/(8000000*t) =
      4*(physicalInput hex d).A*54+3*54/(8000000*t)+1/(8000000*t)
    field_simp
  · norm_num [DiskCell.Q,DiskCell.rankRatio,cell]
  · change ((36*scale d+1:ℕ):ℝ)+4=((36+1/t)*t)+4
    rw [eqb]; push_cast; rfl
  · change ((54*(36*scale d+1):ℕ):ℝ)=54*(36+1/t)*t
    rw [mul_assoc,eqb]; push_cast; rfl
  · change ((8*scale d:ℕ):ℝ)=8*t
    push_cast; rfl
  · change ω*((40*scale d+1:ℕ):ℝ)/2=ω*t*(20+(1/t)/2)
    push_cast; simp only [show ((scale d:ℕ):ℝ) = t from rfl]; field_simp; ring
  · change ω*((40*scale d+1:ℕ):ℝ)/2+ω=ω*t*(20+3*(1/t)/2)
    push_cast; simp only [show ((scale d:ℕ):ℝ) = t from rfl]; field_simp; ring
  · change (ω*((40*scale d+1:ℕ):ℝ)/2+ω)*40/10=ω*t*(4*(20+3*(1/t)/2))
    push_cast; simp only [show ((scale d:ℕ):ℝ) = t from rfl]; field_simp; ring
  · change ((slopeFactor hex*(scale d)^3:ℕ):ℝ) = _*t^3
    push_cast; rfl

end GammaMeasure.UniformLaw

end
end

-- 来源单元：GammaUniformDeduction
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
noncomputable section
namespace GammaMeasure.UniformLaw
open Real Finset
namespace Realization
variable {hex : Bool} {c : DiskCell} {i : NormalizedInput}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem arithmetic (h : Realization hex c i) :
    c.cost hex+log 3/c.x = i.scale^2*i.cost hex ∧
    c.growth hex = i.scale^2*i.growth hex ∧ c.common hex = i.scale^2*i.common hex := by
  have tp := h.tp
  have wp := h.wp
  have xp : 0 < i.x := by unfold NormalizedInput.x; positivity
  have v := spacing_pos hex
  have lx : log (xFactor hex) = NormalizedInput.lx hex := by
    cases hex <;> simp [xFactor,NormalizedInput.lx]
  have ba : i.b/i.x = i.bs/8000000 := by
    unfold NormalizedInput.b NormalizedInput.x
    field_simp
  have bj : i.b/(8*i.scale)=i.bs/8 := by unfold NormalizedInput.b; field_simp
  have hat (z : ℝ) : c.height hex z = z*i.ell+i.col hex := by
    unfold DiskCell.height heightRate NormalizedInput.col NormalizedInput.ell
    rw [h.A,h.b,h.jet,h.x,h.rows,lx,bj]
    rw [show i.b*log (3*i.K)/i.x=(i.b/i.x)*log (3*i.K) by ring,ba]
    ring
  have ini : c.initial hex = i.ρ hex := by
    unfold DiskCell.initial initialRate NormalizedInput.ρ
    rw [h.A,h.b,h.x,h.rows,lx,show i.b*log (4*i.K)/i.x=(i.b/i.x)*log (4*i.K) by ring,ba]
    ring
  have sig (w : ℝ) : DiskCell.logSigma hex (i.period*i.scale*w) = i.scale^2*i.σ hex w := by
    unfold DiskCell.logSigma NormalizedInput.σ NormalizedInput.e
    rw [h.period]
    field_simp
  have coeff : 2*c.A+(c.verticalDegree:ℝ)/c.x = i.cf := by
    rw [h.A,h.b,h.x,ba]; rfl
  constructor
  · unfold DiskCell.cost DiskCell.dimRate
    rw [hat,hat,ini,h.dim,h.Q,h.A,h.Z,h.b,h.x]
    unfold NormalizedInput.cost NormalizedInput.e
    field_simp
    ring
  constructor
  · unfold DiskCell.growth outerRate sigmaRate
    rw [coeff,h.outer,sig,h.A,h.b,h.x]
    unfold NormalizedInput.growth NormalizedInput.e
    have bt : i.b=i.bs*i.scale := rfl
    rw [bt]
    unfold NormalizedInput.x
    ring_nf
    field_simp
    ring
  · unfold DiskCell.common commonErrorRate sigmaRate
    rw [coeff,h.inner,sig,h.A,h.b,h.rows,h.x,lx]
    unfold NormalizedInput.common NormalizedInput.e
    have term : i.b*log (4*i.K)/i.x=i.bs*log (4*i.K)/8000000 := by
      rw [show i.b*_/i.x=i.b/i.x*log (4*i.K) by ring,ba]
      ring
    rw [add_div,term]
    field_simp
    ring




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem diskV_eq (h : Realization hex c i) (w : ℝ) :
    diskV (c.I hex) (DiskCell.node hex) (i.period*i.scale*w) =
      (i.period*i.scale)^2*i.V w := by
  unfold diskV NormalizedInput.V
  rw [h.m₁,h.m₂]
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem gain_eq (h : Realization hex c i) :
    c.gain hex = i.scale^2*i.gain := by
  have ht := h.tp
  have hp := h.wp
  have hr : 0 < i.r := by unfold NormalizedInput.r NormalizedInput.e; positivity
  let w := i.period*i.scale
  have wp : 0 < w := mul_pos hp ht
  have lhs : (w*i.r)/(w*(4*i.r))^2 = i.vs/w := by
    unfold NormalizedInput.vs
    field_simp
    norm_num
  have lratio : w*(4*i.r)/sqrt (w^2*i.V i.r) = 4*i.r/sqrt (i.V i.r) := by
    rw [sqrt_mul (sq_nonneg w),sqrt_sq wp.le,mul_div_mul_left _ _ wp.ne']
  unfold DiskCell.gain diskGain NormalizedInput.gain
  rw [h.inner,h.outer,h.rad,h.m₁,h.m₂,h.card,h.diskV_eq]
  simp only [show i.period*i.scale=w from rfl]
  rw [lhs,lratio]
  rw [show i.vs/w*(w*i.rad)=i.vs*i.rad by field_simp]
  rw [show i.vs/w*(w*i.centroid)=i.vs*i.centroid by field_simp]
  rw [show (i.vs/w)^2*(w^2*i.moment)=i.vs^2*i.moment by field_simp]
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hermite_le (h : Realization hex c i) (bound : i.Valid hex)
    (neighbours :
      let n := (c.I hex).card - 1
      (n : ℝ) / 2 * log (n / (π / latticeSpacing hex)) + n * (log (9 / 10) - 1 / 2) - 900 ≤
          certificateNeighborSum .logarithm hex n ∧
      certificateNeighborSum .reciprocal hex n ≤ n / 8 + 400 ∧
      certificateNeighborSum .reciprocalSquare hex n ≤ n / 64 + 400) :
    c.hermite hex ≤ i.scale^2*i.hermite hex := by
  let n := (c.I hex).card-1
  let w := i.period*i.scale
  have ht := h.tp
  have ho := h.wp
  have npos : 0 < (n:ℝ) := by
    have := h.count
    exact_mod_cast (by dsimp [n]; omega : 0 < n)
  have nc : ((c.I hex).card:ℝ)=(n:ℝ)+1 := by
    have := h.count
    exact_mod_cast (by dsimp [n]; omega : (c.I hex).card=n+1)
  have sn : (n:ℝ)/i.scale^2=i.n := by
    have cn : ((c.I hex).card:ℝ)/i.scale^2=i.count :=
      (div_eq_iff (pow_ne_zero 2 ht.ne')).mpr h.card
    rw [NormalizedInput.n,NormalizedInput.e,← cn]
    field_simp
    linarith only [nc]
  have n_id : (n:ℝ) = i.n*i.scale^2 := (div_eq_iff (pow_ne_zero 2 ht.ne')).mp sn
  obtain ⟨low,s1,s2⟩ := neighbours
  let X := diskCardX (c.I hex) (DiskCell.node hex) (c.radius hex) (c.logPrefix hex)
  have xb (a : ℝ) (ap : 0 < a) : X (w*a) ≤ i.scale^2*i.X hex a := by
    have vp : 0 < i.V a := by
      unfold NormalizedInput.V
      nlinarith only [sq_pos_of_pos ap,bound.m₂.1,mul_nonneg ap.le bound.m₁.1]
    have C := cardinal_scale (t:=i.scale) (ω:=i.period) (R:=a+i.rad) npos ht ho vp
      (div_pos pi_pos (spacing_pos hex)) low
    unfold X diskCardX DiskCell.logPrefix
    change _ ≤ _
    rw [h.rad,h.diskV_eq,nc,h.period]
    rw [show (n:ℝ)+1-1=n by ring,show w*a+i.period*i.scale*i.rad=w*(a+i.rad) by dsimp [w]; ring]
    unfold NormalizedInput.X NormalizedInput.e
    rw [← sn]
    simpa only [w,mul_assoc] using C
  have rp : 0 < i.r := by unfold NormalizedInput.r NormalizedInput.e; positivity
  have hi := xb _ rp
  have ou := xb _ (mul_pos (by norm_num : (0:ℝ)<4) rp)
  have mx := max_le_max hi (sub_le_sub_right ou (i.scale^2*i.gain))
  rw [show i.scale^2*i.X hex (4*i.r)-i.scale^2*i.gain =
        i.scale^2*(i.X hex (4*i.r)-i.gain) by ring,
      ← mul_max_of_nonneg _ _ (sq_nonneg i.scale)] at mx
  have tail : 2*((c.I hex).card:ℝ)*c.x^2 = 2*i.count*i.scale^2*i.x*i.x := by
    rw [h.card,h.x]; ring
  unfold DiskCell.hermite
  dsimp only
  rw [h.inner,h.outer,h.gain_eq,tail,h.x]
  change max (X (w*i.r)) (X (w*(4*i.r))-_)+_+_+_ ≤ _
  unfold NormalizedInput.hermite NormalizedInput.e
  have e : i.scale^2*(1/i.scale)^2=1 := by field_simp
  have hs1 : certificateNeighborSum .reciprocal hex n ≤ i.n*i.scale^2/8+400 := by
    simpa only [← n_id] using s1
  have hs2 : certificateNeighborSum .reciprocalSquare hex n ≤ i.n*i.scale^2/64+400 := by
    simpa only [← n_id] using s2
  have cancel (a : ℝ) : i.scale^2*((1/i.scale)^2*a)=a := by rw [← mul_assoc,e,one_mul]
  rw [show log (2*i.count*i.scale^2*i.x*i.x)*(1/i.scale)^2/i.x =
    (1/i.scale)^2*(log (2*i.count*i.scale^2*i.x*i.x)/i.x) by ring]
  simp only [mul_add,cancel,mul_div_assoc']
  nlinarith only [mx,hs1,hs2,e]

end Realization


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem uniform_budgets (hex : Bool) : Budgets hex := by
  suffices both : ∀ d, 1 ≤ d → d ≤ degreeCap hex →
      let c := cell hex d
      c.cost hex+c.growth hex+log 3/c.x < c.gain hex ∧
      c.cost hex+(max (c.hermite hex+log 64) (c.V*log 64)+c.common hex)+log 3/c.x <
        c.slope/(c.jetScale+1/1000000:ℝ) from
    ⟨fun d lo hi => (both d lo hi).1,fun d lo hi => (both d lo hi).2⟩
  intro d hd cap
  let c := cell hex d
  let i := physicalInput hex d
  have v : i.Valid hex := physical_valid hd cap
  have h : Realization hex c i := realize hd cap
  have pos := normalized_slacks v
  have tp := h.tp
  have ts := sq_pos_of_pos tp
  have ⟨co,gr,cm⟩ := h.arithmetic
  have he := h.hermite_le v (physical_neighbours hex _ (scale_bounds d _ hd cap).1)
  have e : i.scale^2*i.e^2 = 1 := by unfold NormalizedInput.e; field_simp
  have z {a : ℝ} : i.scale^2*(a*i.e^2)=a := by
    calc
      _ = a*(i.scale^2*i.e^2) := by ring
      _ = a := by rw [e,mul_one]
  have hh : c.hermite hex + log 64 ≤ i.scale^2*(i.hermite hex+log 64*i.e^2) := by
    rw [mul_add,z]; linarith only [he]
  have hz : c.V*log 64=i.scale^2*(i.Z*log 64*i.e^2) := by rw [z,h.Z]
  have hm := max_le_max hh hz.le
  rw [← mul_max_of_nonneg _ _ ts.le] at hm
  change c.cost hex+_+_ < _ ∧ c.cost hex+_+_ < _
  constructor
  · have p := mul_pos ts pos.1
    rw [h.gain_eq,gr]
    linarith only [p,co]
  · have den : 0 < 8+i.e/1000000 := by unfold NormalizedInput.e; positivity
    have p := (lt_div_iff₀ den).mpr (by linarith only [pos.2] :
      (i.cost hex+i.error hex)*(8+i.e/1000000) < (slopeFactor hex:ℝ))
    have p' := mul_lt_mul_of_pos_left p ts
    have eqn : (c.slope:ℝ)/(c.jetScale+1/1000000:ℝ) =
        i.scale^2*((slopeFactor hex:ℝ)/(8+i.e/1000000)) := by
      rw [h.slope,h.jet]
      unfold NormalizedInput.e
      have u : 0 < 8*i.scale+1/1000000 := by positivity
      have w : 0 < 8+(1/i.scale)/1000000 := by positivity
      field_simp
    rw [eqn,cm]
    unfold NormalizedInput.error at p'
    linarith only [co,hm,p']

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem quarter_effective_analytic (primes : PrimeEstimate)
    (diaz : DiazAt quarterXi)
    (p : ℤ) (q : ℕ) (_red : p.natAbs.Coprime q) (pos : 0 < q)
    (high : 1000000 ≤ rationalLogHeight p q) :
    exp (-(909688988913294915201 : ℝ) * rationalLogHeight p q) <
      |(p:ℝ)/q - Real.Gamma (1/4)| :=
  quarter_effective primes diaz (uniform_budgets false) p q pos high

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem third_effective_analytic (primes : PrimeEstimate)
    (diaz : DiazAt thirdXi)
    (p : ℤ) (q : ℕ) (_red : p.natAbs.Coprime q) (pos : 0 < q)
    (high : 1000000 ≤ rationalLogHeight p q) :
    exp (-(486668488680482058001 : ℝ) * rationalLogHeight p q) <
      |(p:ℝ)/q - Real.Gamma (1/3)| :=
  third_effective primes diaz (uniform_budgets true) p q pos high

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem quarter_exponent_analytic (primes : PrimeEstimate)
    (diaz : DiazAt quarterXi) (ε : ℝ) (he : 0 < ε) :
    ∃ Q : ℕ, ∀ q ≥ Q, ∀ a : ℤ, a.natAbs.Coprime q →
      (q:ℝ)^(-((909688988913294915201 : ℝ)+ε)) < |Real.Gamma (1/4)-(a:ℝ)/q| :=
  quarter_exponent primes diaz (uniform_budgets false) ε he

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem third_exponent_analytic (primes : PrimeEstimate)
    (diaz : DiazAt thirdXi) (ε : ℝ) (he : 0 < ε) :
    ∃ Q : ℕ, ∀ q ≥ Q, ∀ a : ℤ, a.natAbs.Coprime q →
      (q:ℝ)^(-((486668488680482058001 : ℝ)+ε)) < |Real.Gamma (1/3)-(a:ℝ)/q| :=
  third_exponent primes diaz (uniform_budgets true) ε he

end GammaMeasure.UniformLaw

end
end

