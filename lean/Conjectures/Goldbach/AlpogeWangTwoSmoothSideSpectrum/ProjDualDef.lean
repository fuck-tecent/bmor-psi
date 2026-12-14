import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.ProjRays
import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.ProjPoissonBasic
import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.ProjDelta

/- ProjDualDef -/
section SourceProjDualDef

namespace WangSieve

open Finset RPoint
open scoped Classical ArithmeticFunction.Moebius ComplexConjugate

noncomputable section

def rayRem (K : ℕ) (c y : ℝ) : ℝ :=
  2 * (∑ m ∈ Icc 1 K, Line.profile c ((m:ℝ)/y)) - y * rayIntegral c

def dualResidual {q : ℕ} [NeZero q] (K M L : ℕ) (F : RPoint q → ℂ) (u : ZPoint) : ℂ :=
  ∑ d ∈ q.divisors, ∑ b ∈ (q/d).divisors,
    ((ramCoef q d b * ∑ e ∈ d.divisors, (μ e:ℝ) *
      rayRem K (rayRatio M L u) ((q:ℝ) / ((b:ℝ)*e*rayLength M L u)):ℝ):ℂ) * meanArc F u d

def DualLineIdentity : Prop :=
  ∀ (q : ℕ) [NeZero q] (K M L : ℕ), q ≤ K → 0 < M → 0 < L →
    ∀ F : RPoint q → ℂ, Layer F → ∀ u : ZPoint, prim u →
      2 * (∑ m ∈ Icc 1 q, (dualWeight q M L (timesZ m u):ℂ) *
        fft F (scaleP (m:ZMod q) (red q u))) =
      (((q:ℝ) * q.totient / rayLength M L u * rayIntegral (rayRatio M L u):ℝ):ℂ) *
        F (red q u) + dualResidual K M L F u

end

end WangSieve

end SourceProjDualDef

/- ProjCombineDef -/
section SourceProjCombineDef

namespace WangSieve

open Finset RPoint
open scoped Classical

noncomputable section

def levelPair (F : Family) (t s : ℕ) : RPoint (Nat.lcm t s) → ℂ :=
  pairProd (Nat.dvd_lcm_left t s) (Nat.dvd_lcm_right t s) (F t) (F s)

def dualCost (K M L : ℕ) (F : Family) (t s : ℕ) (u : ZPoint) : ℝ :=
  if h : Nat.lcm t s = 0 then 0 else
    letI : NeZero (Nat.lcm t s) := ⟨h⟩
    ((M:ℝ)*L) / ((Nat.lcm t s:ℝ)^2) * (dualResidual K M L (levelPair F t s) u).re

def dualError (T : ℝ) (M L : ℕ) (I : Finset ℕ) (F : Family) : ℝ :=
  ∑ t ∈ I, ∑ s ∈ I, ∑ u ∈ rays (4*T^2) M L, dualCost ⌈64*T^2⌉₊ M L F t s u

def DualSideEstimate (β : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 1 ≤ C ∧
    ∀ (T : ℝ) (M L : ℕ), 1 ≤ T → 2 ≤ M → 2 ≤ L → 4*T^2 ≤ (M:ℝ)*L →
    ∀ I : Finset ℕ, (∀ t ∈ I, T ≤ (t:ℝ) ∧ (t:ℝ) ≤ 2*T) →
    ∀ F : Family, NewOn I F →
    |dualError T M L I F| ≤
      C * (T*(M:ℝ)*L)^ε * ampSize β T ((M:ℝ)*L) * ∑ t ∈ I, rowEnergy t (F t)

def PoissonComparison : Prop :=
  ∀ (T : ℝ) (M L : ℕ), 1 ≤ T → 2 ≤ M → 2 ≤ L → 4*T^2 ≤ (M:ℝ)*L →
    ∀ I : Finset ℕ, (∀ t ∈ I, T ≤ (t:ℝ) ∧ (t:ℝ) ≤ 2*T) →
    ∀ F : Family, NewOn I F → ∀ A : Finset ZPoint,
    (∀ v ∈ A, prim v ∧ oriented v ∧ 8*v.1.natAbs ≤ M ∧ 8*v.2.natAbs ≤ L) →
    ∃ R : ℕ → ZPoint → ℝ,
    (∀ e : ℕ, 1 ≤ e → ∀ u ∈ rays (4*T^2) M L,
      |R e u| ≤ 100000 * min 1 ((M:ℝ)*L / ((e:ℝ)*rayLength M L u))) ∧
    (∑ v ∈ A \ rays (4*T^2) M L, ‖acts I F v‖^2) ≤
      10000 * (((M:ℝ)*L) * (∑ t ∈ I, rowEnergy t (F t)) +
        dualError T M L I F - origError T M L I F R)

end

end WangSieve

end SourceProjCombineDef

/- ProjWideBox -/
section SourceProjWideBox

namespace WangSieve.Wide

open Finset RPoint
open scoped Classical
noncomputable section

variable {N B : ℝ} {M L : ℕ} {A : Finset ZPoint} {I : Finset ℕ}

def select (v : ZPoint) : ZPoint := if oriented v then v else -v

lemma select_facts {v : ZPoint} (hv : prim v) :
    prim (select v) ∧ oriented (select v) ∧
    (select v).1.natAbs = v.1.natAbs ∧ (select v).2.natAbs = v.2.natAbs := by
  unfold select
  split
  · rename_i h
    exact ⟨hv,h,rfl,rfl⟩
  rename_i h
  have h₀ : v ≠ 0 := by
    rintro rfl
    obtain ⟨a,b,he⟩ := hv
    simp at he
  have he : prim (-v) := by
    obtain ⟨r,s,ha⟩ := hv
    exact ⟨-r,-s,by simpa using ha⟩
  exact ⟨he,(oriented.or_neg h₀).resolve_left h,by simp,by simp⟩

lemma select_det (v w : ZPoint) (h : select v = select w) : det v w = 0 := by
  have hd : det (select v) (select w) = 0 := by rw [h]; unfold det; ring
  unfold select at hd
  split_ifs at hd <;> simp only [det,Prod.fst_neg,Prod.snd_neg,neg_mul,mul_neg,neg_neg] at hd <;>
    unfold det <;> linarith only [hd]

lemma acts_select (hi : ∀ q ∈ I, 0 < q) {F : Family} (hf : NewOn I F) (v : ZPoint) :
    acts I F (select v) = acts I F v := by
  unfold select
  split
  · rfl
  refine sum_congr rfl fun q hq => ?_
  have : NeZero q := ⟨(hi q hq).ne'⟩
  have he : red q (-v) = scaleP (↑(-1:(ZMod q)ˣ)) (red q v) := by
    apply Prod.ext <;> simp [scaleP,red]
  rw [he,(hf q hq).invariant]

lemma direct_pull (ha : Shape N A) {f : ZPoint → ZPoint} (hc : Compression A 1 f)
    (hi : ∀ q ∈ I, 0 < q) (hb : 0 ≤ B)
    (h : DualBound I ((A.image f).image select) B) : DirectBound I A B := by
  have he : Set.InjOn select (A.image f) :=
    fun v hv w hw hvw => (hc.shape ha one_pos).separate _ hv _ hw (select_det v w hvw)
  have hd : DualBound I (A.image f) B := by
    intro F hF
    have hh := h F hF
    rw [sum_image he] at hh
    simpa only [acts_select hi hF] using hh
  have ht := hd.direct hb hi (hc.shape ha one_pos).primitive
  intro b
  obtain ⟨c,hc'⟩ := hc.pull b
  have hh := ht c
  rw [hc.weights hc'] at hh
  apply le_trans _ hh
  exact le_of_eq (sum_congr rfl fun q _ =>
    hc.quad hc' (kernel q) (kernel q) (by simp))

lemma padded {m l : ℕ} (hm : 1 ≤ m) (hl : 1 ≤ l) (hn : 1 ≤ N)
    (ha : (m:ℝ)*l ≤ 8*N) :
    ∃ M L : ℕ, 8*m ≤ M ∧ 8*l ≤ L ∧ 16*N ≤ (M:ℝ)*L ∧ (M:ℝ)*L ≤ 600*N := by
  let M := 8*m
  let d := ⌈16*N/(M:ℝ)⌉₊
  have hm0 : 0 < M := Nat.mul_pos (by decide) hm
  have hn0 := zero_lt_one.trans_le hn
  have h₁ : 16*N ≤ (d:ℝ)*M :=
    (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)
  have h₂ : (d:ℝ) < 16*N/(M:ℝ)+1 := Nat.ceil_lt_add_one (by positivity)
  have h₃ := mul_lt_mul_of_pos_right h₂ (by positivity : (0:ℝ)<M)
  rw [add_mul,div_mul_cancel₀ _ (by positivity),one_mul] at h₃
  have h₄ : (m:ℝ) ≤ 8*N := (le_mul_of_one_le_right (Nat.cast_nonneg m)
    (Nat.one_le_cast.mpr hl)).trans ha
  refine ⟨M,8*l+d,le_rfl,Nat.le_add_right _ _,?_,?_⟩
  · rw [Nat.cast_add,mul_add]
    exact (h₁.trans (mul_comm _ _).le).trans (le_add_of_nonneg_left (by positivity))
  · unfold M at *
    push_cast at *
    linarith only [h₃,h₄,ha,hn]

lemma box_reduction (ha : Shape N A) (hn : 1 ≤ N) (hi : ∀ q ∈ I, 0 < q) (hb : 0 ≤ B)
    (hh : ∀ M L : ℕ, 2 ≤ M → 2 ≤ L → 16*N ≤ (M:ℝ)*L → (M:ℝ)*L ≤ 600*N →
      ∀ C : Finset ZPoint,
        (∀ v ∈ C, prim v ∧ oriented v ∧ 8*v.1.natAbs ≤ M ∧ 8*v.2.natAbs ≤ L) →
        DualBound I C B) : DirectBound I A B := by
  obtain ⟨m,l,f,hm,hl,hml,hc,hr⟩ := ha.box_eight hn
  obtain ⟨M,L,hM,hL,h₁,h₂⟩ := padded hm hl hn hml
  apply direct_pull ha hc hi hb
  apply hh M L (by omega) (by omega) h₁ h₂
  intro v hv
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
  obtain ⟨hp,ho,ha',hb'⟩ := select_facts (hc.primitive x hx)
  obtain ⟨h₃,h₄⟩ := hr x hx
  exact ⟨hp,ho,by omega,by omega⟩

end
end WangSieve.Wide

end SourceProjWideBox

/- ProjWideSize -/
section SourceProjWideSize

namespace WangSieve.Wide
noncomputable section

variable {β δ Q N T A : ℝ}

def lim (Q N : ℝ) := max 1 (Q^4/N)
def height (T A : ℝ) := max 1 (32*T^4/A)
def unitCost (β δ Q N : ℝ) := (600*(Q*N))^δ * ampSize β Q N

structure Range (β δ Q N T A : ℝ) : Prop where
  low : 1 ≤ β
  high : β ≤ 2
  loss : 0 < δ
  one : 1 ≤ T
  upper : T ≤ Q
  area : Q^2 ≤ N
  min : 16*N ≤ A
  max : A ≤ 600*N

lemma unitCost_nonneg (hq : 1 ≤ Q) (hn : 1 ≤ N) (β δ : ℝ) : 0 ≤ unitCost β δ Q N := by
  have h₁ := zero_lt_one.trans_le hq
  have h₂ := zero_lt_one.trans_le hn
  unfold unitCost ampSize
  positivity

lemma Range.oneQ (h : Range β δ Q N T A) : 1 ≤ Q := h.one.trans h.upper
lemma Range.oneN (h : Range β δ Q N T A) : 1 ≤ N := (one_le_pow₀ h.oneQ).trans h.area
lemma Range.posT (h : Range β δ Q N T A) : 0 < T := zero_lt_one.trans_le h.one
lemma Range.posQ (h : Range β δ Q N T A) : 0 < Q := zero_lt_one.trans_le h.oneQ
lemma Range.posN (h : Range β δ Q N T A) : 0 < N := zero_lt_one.trans_le h.oneN
lemma Range.posA (h : Range β δ Q N T A) : 0 < A :=
  (mul_pos (by norm_num) h.posN).trans_le h.min
lemma Range.sq (h : Range β δ Q N T A) : T^2 ≤ Q^2 :=
  pow_le_pow_left₀ h.posT.le h.upper 2
lemma Range.sqN (h : Range β δ Q N T A) : T^2 ≤ N := h.sq.trans h.area
lemma Range.amp (h : Range β δ Q N T A) : 0 ≤ ampSize β Q N := by
  have := h.posN
  unfold ampSize
  positivity

lemma Range.room (h : Range β δ Q N T A) : 4*T^2 ≤ A := by
  linarith only [h.min,h.sqN,h.posN]

lemma Range.lim_le (h : Range β δ Q N T A) : lim T A ≤ lim Q N := by
  apply max_le_max le_rfl
  exact div_le_div₀ (by positivity) (pow_le_pow_left₀ h.posT.le h.upper _) h.posN
    (by linarith only [h.min,h.posN])

lemma Range.amp_le (h : Range β δ Q N T A) : ampSize β T A ≤ 600 * ampSize β Q N := by
  have hp : 0 ≤ lim T A := zero_le_one.trans (le_max_left _ _)
  have hq : 0 ≤ lim Q N := zero_le_one.trans (le_max_left _ _)
  have he := mul_le_mul h.sq
    (Real.rpow_le_rpow hp h.lim_le (sub_nonneg.mpr h.low))
    (Real.rpow_nonneg hp _) (sq_nonneg _)
  have hn : 0 ≤ Q^2 * lim Q N ^ (β-1) := by positivity
  change A + T^2 * lim T A ^ (β-1) ≤ 600 * (N + Q^2 * lim Q N ^ (β-1))
  linarith only [h.max,he,hn]

lemma Range.area_le (h : Range β δ Q N T A) : A ≤ 600 * unitCost β δ Q N := by
  have h₀ := one_le_mul_of_one_le_of_one_le h.oneQ h.oneN
  have h₁ := Real.one_le_rpow (show 1 ≤ 600*(Q*N) by linarith only [h₀]) h.loss.le
  have h₂ : N ≤ ampSize β Q N := le_add_of_nonneg_right (by positivity)
  exact h.max.trans (mul_le_mul_of_nonneg_left
    (h₂.trans (le_mul_of_one_le_left h.amp h₁)) (by norm_num))

lemma Range.cost (h : Range β δ Q N T A) :
    (T*A)^δ * ampSize β T A ≤ 600 * unitCost β δ Q N := by
  have h₁ : T*A ≤ 600*(Q*N) :=
    (mul_le_mul h.upper h.max h.posA.le h.posQ.le).trans (le_of_eq (by ring))
  have h₂ : 0 ≤ ampSize β T A := by
    have := h.posA
    unfold ampSize
    positivity
  have h₃ := Real.rpow_le_rpow (mul_nonneg h.posT.le h.posA.le) h₁ h.loss.le
  exact (mul_le_mul h₃ h.amp_le h₂ ((Real.rpow_nonneg (mul_nonneg h.posT.le h.posA.le) _).trans
    h₃)).trans (le_of_eq (by unfold unitCost; ring))

lemma height_one (T A : ℝ) : 1 ≤ height T A := le_max_left _ _

lemma Range.height_sq (h : Range β δ Q N T A) : height T A ≤ 2*T^2 := by
  refine max_le (by linarith only [one_le_pow₀ h.one (n:=2)]) ((div_le_iff₀ h.posA).mpr ?_)
  have ha : 16*T^2 ≤ A := (mul_le_mul_of_nonneg_left h.sqN (by norm_num)).trans h.min
  exact le_trans (le_of_eq (by ring : 32*T^4 = 2*T^2*(16*T^2)))
    (mul_le_mul_of_nonneg_left ha (by positivity))

lemma Range.height_le (h : Range β δ Q N T A) : height T A ≤ 2*lim Q N := by
  have hu : 1 ≤ lim Q N := le_max_left _ _
  refine max_le (by linarith only [hu]) ?_
  have he := div_le_div₀ (by positivity : 0 ≤ Q^4) (pow_le_pow_left₀ h.posT.le h.upper 4)
    (mul_pos (by norm_num : (0:ℝ)<16) h.posN) h.min
  calc
    32*T^4/A = 32*(T^4/A) := by ring
    _ ≤ 32*(Q^4/(16*N)) := mul_le_mul_of_nonneg_left he (by norm_num)
    _ = 2*(Q^4/N) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)

lemma Range.height_pow (h : Range β δ Q N T A) :
    height T A ^ β ≤ 4 * (Q^2 * lim Q N ^ (β-1)) := by
  have hu : 1 ≤ lim Q N := le_max_left _ _
  have hu0 := zero_lt_one.trans_le hu
  have hr := zero_lt_one.trans_le (height_one T A)
  have he := Real.rpow_le_rpow hr.le h.height_le (sub_nonneg.mpr h.low)
  rw [Real.mul_rpow (by norm_num) hu0.le] at he
  have hk : (2:ℝ)^(β-1) ≤ 2 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
      (show β-1 ≤ 1 by linarith only [h.high])).trans (Real.rpow_one _).le
  have h₁ := he.trans (mul_le_mul_of_nonneg_right hk (Real.rpow_nonneg hu0.le _))
  have h₂ := h.height_sq.trans (mul_le_mul_of_nonneg_left h.sq (by norm_num))
  calc
    _ = height T A * height T A ^ (β-1) := by
      have heq := Real.rpow_add hr 1 (β-1)
      rwa [Real.rpow_one,show 1 + (β-1) = β by ring] at heq
    _ ≤ (2*Q^2) * (2*lim Q N ^ (β-1)) :=
      mul_le_mul h₂ h₁ (Real.rpow_nonneg hr.le _) (by positivity)
    _ = _ := by ring

lemma Range.near (h : Range β δ Q N T A) :
    (2*T*height T A)^δ * ((2*T)^2 + height T A ^ β) ≤ 8 * unitCost β δ Q N := by
  have h₁ : 2*T*height T A ≤ 600*(Q*N) := by
    have he := mul_le_mul (mul_le_mul_of_nonneg_left h.upper (by norm_num : (0:ℝ) ≤ 2))
      (h.height_sq.trans (mul_le_mul_of_nonneg_left h.sqN (by norm_num)))
      (zero_le_one.trans (height_one T A)) (mul_nonneg (by norm_num) h.posQ.le)
    linarith only [he,mul_pos h.posQ h.posN]
  have hp := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) h.posT.le)
    (zero_le_one.trans (height_one T A))
  have h₂ := Real.rpow_le_rpow hp h₁ h.loss.le
  have h₃ : (2*T)^2 + height T A ^ β ≤ 8 * ampSize β Q N := by
    have hz := Real.one_le_rpow (show 1 ≤ lim Q N from le_max_left _ _) (sub_nonneg.mpr h.low)
    have hq := le_mul_of_one_le_right (sq_nonneg Q) hz
    change _ ≤ 8*(N + Q^2 * lim Q N ^ (β-1))
    linarith only [h.height_pow,h.sq,hq,h.posN]
  exact (mul_le_mul h₂ h₃ (add_nonneg (sq_nonneg _)
    (Real.rpow_nonneg (zero_le_one.trans (height_one T A)) _))
    ((Real.rpow_nonneg hp _).trans h₂)).trans (le_of_eq (by unfold unitCost; ring))

end
end WangSieve.Wide

end SourceProjWideSize

/- ProjWideWindow -/
section SourceProjWideWindow

namespace WangSieve.Wide
open Finset RPoint
open scoped Classical
noncomputable section

def WindowEstimate (β : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧
    ∀ Q N : ℝ, 1 ≤ Q → 1 ≤ N → Q^2 ≤ N →
    ∀ A : Finset ZPoint, Shape N A →
    ∀ T : ℝ, 1 ≤ T → T ≤ Q →
    ∀ I : Finset ℕ, (∀ t ∈ I, T ≤ (t:ℝ) ∧ (t:ℝ) ≤ 2*T) →
      DirectBound I A (C * unitCost β δ Q N)

variable {β δ Q N T C : ℝ} {A : Finset ZPoint} {I : Finset ℕ}

lemma dyad_estimate {B : ℝ} {k : ℕ} (hk : (2:ℝ)^k ≤ Q) (hk' : Q < 2^(k+1))
    (hi : ∀ t ∈ I, 0 < t ∧ (t:ℝ) ≤ Q)
    (hh : ∀ T : ℝ, 1 ≤ T → T ≤ Q →
      ∀ J : Finset ℕ, (∀ t ∈ J, T ≤ (t:ℝ) ∧ (t:ℝ) ≤ 2*T) → DirectBound J A B) :
    DirectBound I A (((k:ℝ)+1) * B) := by
  have h (t) (ht : t ∈ I) : Nat.log 2 t ∈ range (k+1) := by
    rw [mem_range]
    exact Nat.log_lt_of_lt_pow (hi t ht).1.ne'
      (by exact_mod_cast (hi t ht).2.trans_lt hk')
  intro b
  rw [← sum_fiberwise_of_maps_to h]
  calc
    _ ≤ ∑ _j ∈ range (k+1), B * ∑ v ∈ A, ‖b v‖^2 := by
      refine sum_le_sum fun j hj => ?_
      have hjk : j ≤ k := Nat.le_of_lt_succ (mem_range.mp hj)
      have hq : (2:ℝ)^j ≤ Q := (pow_le_pow_right₀ (by norm_num) hjk).trans hk
      apply hh _ (one_le_pow₀ (by norm_num)) hq _ _ b
      intro t ht
      obtain ⟨ht,hj⟩ := mem_filter.mp ht
      have ht0 := (hi t ht).1.ne'
      rw [← hj]
      constructor
      · exact_mod_cast Nat.pow_log_le_self 2 ht0
      · rw [← pow_succ']
        exact_mod_cast ((Nat.log_lt_iff_lt_pow (by norm_num : 1 < (2:ℕ)) ht0).mp
          (Nat.lt_succ_self (Nat.log 2 t))).le
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,mul_assoc]

lemma wide_of_window (hw : WindowEstimate β) : WideN β := by
  intro ε hε
  have hd : 0 < ε/2 := by positivity
  obtain ⟨C,hC,hh⟩ := hw (ε/2) hd
  have hc := geomCost_pos hd
  refine ⟨geomCost (ε/2)*C*(600:ℝ)^(ε/2),by positivity,?_⟩
  intro Q N hq hn ha A hA I hi b
  obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near hq (by norm_num : (1:ℝ)<2)
  have h := dyad_estimate hk hk' (I:=I)
    (fun t ht => ⟨(hi t ht).1,(hi t ht).2.1⟩) (hh Q N hq hn ha A hA) b
  have hq0 := zero_lt_one.trans_le hq
  have hn0 := zero_lt_one.trans_le hn
  have h₁ := dyad_cost hd (hk.trans (le_mul_of_one_le_right hq0.le hn))
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have h₂ := unitCost_nonneg hq hn β (ε/2)
  apply (mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ C * unitCost β (ε/2) Q N)).trans
  apply le_of_eq
  rw [unitCost,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 600) (by positivity),
      show (Q*N)^ε = (Q*N)^(ε/2) * (Q*N)^(ε/2) by
        rw [← Real.rpow_add (by positivity),add_halves]]
  unfold ampSize
  ring

end
end WangSieve.Wide

end SourceProjWideWindow

/- ProjWideBlock -/
section SourceProjWideBlock

namespace WangSieve.Wide
open Finset RPoint
open scoped Classical
noncomputable section

variable {β δ Q N T A C D E : ℝ} {M L : ℕ} {I : Finset ℕ} {F : Family}
  {S : Finset ZPoint}

lemma shape_near (T : ℝ) (hm : 0 < M) (hl : 0 < L) :
    Shape (height T ((M:ℝ)*L)) (S ∩ rays (4*T^2) M L) := by
  apply ((shape_rays (by positivity : (0:ℝ) ≤ 4*T^2) hm hl).subset
    (inter_subset_right (s₁:=S))).mono
  rw [show 2*(4*T^2)^2 = 32*T^4 by ring]
  exact le_max_right _ _

lemma levels_pos (ht : 1 ≤ T) (hi : ∀ t ∈ I, T ≤ (t:ℝ) ∧ (t:ℝ) ≤ 2*T) :
    ∀ t ∈ I, 0 < t :=
  fun t h => Nat.cast_pos.mp ((zero_lt_one.trans_le ht).trans_le (hi t h).1)

lemma near_estimate (h : Range β δ Q N T ((M:ℝ)*L)) (hm : 0 < M) (hl : 0 < L)
    (hi : ∀ t ∈ I, T ≤ (t:ℝ) ∧ (t:ℝ) ≤ 2*T)
    (hc : 0 < C)
    (hd : ∀ Q N : ℝ, 1 ≤ Q → 1 ≤ N → Delta Q N (C * (Q*N)^δ * (Q^2 + N^β)))
    (hf : NewOn I F) :
    (∑ v ∈ S ∩ rays (4*T^2) M L, ‖acts I F v‖^2) ≤
      8*C*unitCost β δ Q N * ∑ t ∈ I, rowEnergy t (F t) := by
  have hq : 1 ≤ 2*T := by linarith only [h.one]
  have hq0 := zero_lt_one.trans_le hq
  have hv := height_one T ((M:ℝ)*L)
  have hv0 := zero_lt_one.trans_le hv
  have hs := shape_near (S:=S) T hm hl
  have hp := levels_pos h.one hi
  have ht := hd (2*T) _ hq hv _ hs I (fun t ht => ⟨hp t ht,(hi t ht).2,one_dvd _⟩)
  refine (ht.dual (by positivity) hp hs.primitive F hf).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun t _ => rowEnergy_nonneg _ _)
  rw [mul_assoc C]
  exact (mul_le_mul_of_nonneg_left h.near hc.le).trans (le_of_eq (by ring))

lemma scale_term (h : Range β δ Q N T ((M:ℝ)*L)) (hc : 0 ≤ C) (he : 0 ≤ E)
    {z : ℝ} (hz : |z| ≤ C * (T*(M:ℝ)*L)^δ * ampSize β T ((M:ℝ)*L) * E) :
    |z| ≤ 600*C*unitCost β δ Q N*E := by
  apply hz.trans
  refine mul_le_mul_of_nonneg_right ?_ he
  rw [mul_assoc T,mul_assoc C]
  exact (mul_le_mul_of_nonneg_left h.cost hc).trans (le_of_eq (by ring))

lemma block_estimate (hp : PoissonComparison)
    (h : Range β δ Q N T ((M:ℝ)*L)) (hm : 2 ≤ M) (hl : 2 ≤ L)
    (hi : ∀ t ∈ I, T ≤ (t:ℝ) ∧ (t:ℝ) ≤ 2*T)
    (ha : ∀ v ∈ S, prim v ∧ oriented v ∧ 8*v.1.natAbs ≤ M ∧ 8*v.2.natAbs ≤ L)
    (hc : 0 < C) (hd : 1 ≤ D) (he : 1 ≤ E)
    (hC : ∀ Q N : ℝ, 1 ≤ Q → 1 ≤ N → Delta Q N (C * (Q*N)^δ * (Q^2 + N^β)))
    (hD : ∀ F : Family, NewOn I F → ∀ R : ℕ → ZPoint → ℝ,
      (∀ e : ℕ, 1 ≤ e → ∀ u ∈ rays (4*T^2) M L,
        |R e u| ≤ 100000 * min 1 ((M:ℝ)*L / ((e:ℝ)*rayLength M L u))) →
      |origError T M L I F R| ≤
        D * (T*(M:ℝ)*L)^δ * ampSize β T ((M:ℝ)*L) * ∑ t ∈ I, rowEnergy t (F t))
    (hE : ∀ F : Family, NewOn I F →
      |dualError T M L I F| ≤
        E * (T*(M:ℝ)*L)^δ * ampSize β T ((M:ℝ)*L) * ∑ t ∈ I, rowEnergy t (F t)) :
    DualBound I S ((6000000*(1+D+E)+8*C) * unitCost β δ Q N) := by
  intro F hf
  obtain ⟨R,hr,hp'⟩ := hp T M L h.one hm hl h.room I hi F hf S ha
  have h₀ : 0 ≤ ∑ t ∈ I, rowEnergy t (F t) := sum_nonneg fun _ _ => rowEnergy_nonneg _ _
  have h₁ := (abs_le.mp (scale_term h (zero_le_one.trans hd) h₀ (hD F hf R hr))).1
  have h₂ := (abs_le.mp (scale_term h (zero_le_one.trans he) h₀ (hE F hf))).2
  have h₃ := mul_le_mul_of_nonneg_right h.area_le h₀
  have h₄ := near_estimate (S:=S) h (by omega) (by omega) hi hc hC hf
  have heq : (∑ v ∈ S \ rays (4*T^2) M L, ‖acts I F v‖^2) +
      (∑ v ∈ S ∩ rays (4*T^2) M L, ‖acts I F v‖^2) = ∑ v ∈ S, ‖acts I F v‖^2 := by
    rw [← sum_union (disjoint_sdiff_inter _ _),sdiff_union_inter]
  linarith only [hp',h₁,h₂,h₃,h₄,heq]

end
end WangSieve.Wide

end SourceProjWideBlock

/- ProjWideN -/
section SourceProjWideN

namespace WangSieve

open Wide

/-- The dual recurrence follows from the two shell bounds and comparison.
Rectangular reduction and orientation preserve the direct kernel. -/
theorem wideN_of_estimates (hp : PoissonComparison) {β : ℝ} (hβ : 1 ≤ β) (hβ' : β ≤ 2)
    (hd : FirstExp β) (ho : OriginEstimate β) (he : DualSideEstimate β) : WideN β := by
  apply wide_of_window
  intro δ hδ
  obtain ⟨C,hc,hC⟩ := hd δ hδ
  obtain ⟨D,hD',hD⟩ := ho δ hδ
  obtain ⟨E,hE',hE⟩ := he δ hδ
  have hD0 := zero_lt_one.trans_le hD'
  have hE0 := zero_lt_one.trans_le hE'
  have hs : 0 < 6000000*(1+D+E)+8*C := by positivity
  refine ⟨6000000*(1+D+E)+8*C,hs,?_⟩
  intro Q N hq hn hqn A ha T hT hT' I hi
  apply box_reduction ha hn (levels_pos hT hi) (mul_nonneg hs.le (unitCost_nonneg hq hn β δ))
  intro M L hm hl hmin hmax S hS
  have h : Wide.Range β δ Q N T ((M:ℝ)*L) :=
    ⟨hβ,hβ',hδ,hT,hT',hqn,hmin,hmax⟩
  exact block_estimate hp h hm hl hi hS hc hD' hE' hC
    (hD T M L hT hm hl h.room I hi) (hE T M L hT hm hl h.room I hi)

end WangSieve

end SourceProjWideN
