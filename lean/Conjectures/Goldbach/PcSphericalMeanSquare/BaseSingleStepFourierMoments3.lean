import Conjectures.Goldbach.PcSphericalMeanSquare.BaseSingleStepFourierMoments2
import Conjectures.Goldbach.PcSphericalMeanSquare.BaseSingleStepFourierMoments1

namespace SphMS
noncomputable section
namespace PCMom
open Finset Real
open scoped ComplexConjugate InnerProductSpace

theorem e_ne {x : ℝ} (hx : 0 < |x|) (hx' : |x| < 1) : e x ≠ 1 := by
  intro h
  have he := eh x
  rw [h,sub_self,norm_zero] at he
  have hs : S x = S |x| := by
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h,sneg]
  rw [hs,S,abs_of_pos (sin_pos_of_pos_of_lt_pi (by positivity)
    (mul_lt_of_lt_one_right pi_pos hx'))] at he
  linarith [sin_pos_of_pos_of_lt_pi (by positivity : 0 < π*|x|)
    (mul_lt_of_lt_one_right pi_pos hx')]

theorem ortho {j k b : ℕ} (hj : j < b) (hk : k < b) (v : ℝ) :
    (∑ a ∈ range b, conj (e (j*((a+v)/b))) * e (k*((a+v)/b))) =
      if j = k then (b:ℂ) else 0 := by
  have hbp : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  let x := ((k:ℝ)-j)/b
  have hc : ∀ a : ℕ, conj (e (j*((a+v)/b))) * e (k*((a+v)/b)) = e (x*v) * e x ^ a := by
    intro a
    rw [econj,← eadd,← epow,← eadd]
    congr 1
    dsimp [x]
    ring
  simp only [hc,← mul_sum]
  by_cases h : j = k
  · subst j
    simp [x,ez]
  rw [ite_eq_right h]
  have hne : (k:ℝ) ≠ j := by exact_mod_cast (Ne.symm h)
  have ht : |x| < 1 := by
    unfold x
    rw [abs_div,abs_of_pos hbp,div_lt_one hbp,abs_lt]
    have h1 : (j:ℝ) < b := by exact_mod_cast hj
    have h2 : (k:ℝ) < b := by exact_mod_cast hk
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) j,Nat.cast_nonneg (α := ℝ) k]
  have hx : 0 < |x| := abs_pos.mpr (div_ne_zero (sub_ne_zero.mpr hne) hbp.ne')
  rw [geom_sum_eq (e_ne hx ht),← epow,
    show (b:ℝ)*x = ((↑k-↑j:ℤ):ℝ) by
      unfold x
      push_cast
      rw [mul_div_cancel₀ _ hbp.ne'],eint,sub_self,zero_div,mul_zero]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def transform (m : ℕ) (F : ℕ → H) (x : ℝ) := ∑ j ∈ range m, e (j*x) • F j
def T (m : ℕ) (F : ℕ → H) (x : ℝ) := (m:ℂ)⁻¹ • transform m F x
def energy (m : ℕ) (F : ℕ → H) := (m:ℝ)⁻¹ * ∑ j ∈ range m, ‖F j‖^2

theorem gram {b m : ℕ} (hm : m ≤ b) (F : ℕ → H) (v : ℝ) :
    (∑ a ∈ range b, ⟪transform m F ((a+v)/b), transform m F ((a+v)/b)⟫_ℂ) =
    (b:ℂ) * ∑ j ∈ range m, ⟪F j, F j⟫_ℂ := by
  simp only [transform,sum_inner]
  simp only [inner_sum,inner_smul_left]
  simp only [inner_smul_right,← mul_assoc]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [sum_comm,sum_eq_single j]
  · rw [← sum_mul,ortho ((mem_range.mp hj).trans_le hm) ((mem_range.mp hj).trans_le hm),ite_eq_left rfl]
  · intro k hk hne
    rw [← sum_mul,ortho ((mem_range.mp hj).trans_le hm) ((mem_range.mp hk).trans_le hm),
      ite_eq_right hne.symm,zero_mul]
  · exact fun h => (h hj).elim

theorem parseval {b m : ℕ} (hm : m ≤ b) (F : ℕ → H) (v : ℝ) :
    samples b v (fun x => ‖T m F x‖^2) = ((b:ℝ)/m) * energy m F := by
  have h := gram hm F v
  simp only [inner_self_eq_norm_sq_to_K] at h
  have hr : (∑ a ∈ range b, ‖transform m F ((a+v)/b)‖^2) =
      (b:ℝ) * ∑ j ∈ range m, ‖F j‖^2 := by
    apply Complex.ofReal_injective
    push_cast
    exact h
  simp only [samples,T,norm_smul,norm_inv,Complex.norm_natCast,mul_pow,← mul_sum,hr,energy]
  ring

theorem gsumSq {b m : ℕ} (hm : m ≤ b) (hp : 0 < m) (v : ℝ) :
    samples b v (fun x => G m x ^ 2) = (b:ℝ)/m := by
  have h := parseval hm (fun _ => (1:ℂ)) v
  have h0 : (m:ℝ) ≠ 0 := by positivity
  simpa [G,K,T,transform,energy,smul_eq_mul,h0] using h

def pair (u v : H) (j : ℕ) := if Even j then u else v

omit [InnerProductSpace ℂ H] in
theorem pair_sum (u v : H) (n : ℕ) :
    ∑ j ∈ range (2*n+1), ‖pair u v j‖^2 =
      (n:ℝ) * (‖u‖^2 + ‖v‖^2) + ‖u‖^2 := by
  induction n with
  | zero => simp [pair]
  | succ n ih =>
    rw [show 2*(n+1)+1 = 2*n+1+1+1 by omega,sum_range_succ,sum_range_succ,ih]
    have h1 : ¬ Even (2*n+1) := by simp
    have h2 : Even (2*n+1+1) := ⟨n+1,by omega⟩
    rw [pair,pair,ite_eq_left h2,ite_eq_right h1]
    push_cast
    ring

def U (u v : H) := (2:ℂ)⁻¹ • (u+v)
def V (u v : H) := (2:ℂ)⁻¹ • (u-v)

theorem uvBound {m : ℕ} (hm : Odd m) (u v : H) :
    (m-1:ℝ)*(‖U u v‖^2+‖V u v‖^2) ≤ (m:ℝ)*energy m (pair u v) ∧
    (m:ℝ)*energy m (pair u v) ≤ (m+1:ℝ)*(‖U u v‖^2+‖V u v‖^2) := by
  obtain ⟨n,rfl⟩ := hm
  rw [energy,mul_inv_cancel_left₀ (by positivity : (↑(2*n+1:ℕ):ℝ) ≠ 0),pair_sum]
  simp only [U,V,norm_smul,norm_inv,Complex.norm_ofNat,mul_pow]
  push_cast
  have h := parallelogram_law_with_norm ℂ u v
  constructor <;> nlinarith only [h,congrArg (fun z : ℝ => (n:ℝ)*z) h,sq_nonneg ‖u‖,sq_nonneg ‖v‖]

theorem pair_eq (u v : H) (j : ℕ) : pair u v j = U u v + e (j*(1/2:ℝ)) • V u v := by
  have he : e (1/2) = -1 := by
    rw [e,show 2*π*(1/2) = π by ring,Complex.exp_pi_mul_I]
  rw [epow,he,pair,U,V]
  rcases Nat.even_or_odd j with h|h
  · rw [ite_eq_left h,h.neg_one_pow,one_smul,← smul_add]
    rw [add_add_sub_cancel,← two_smul ℂ,inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]
  · rw [ite_eq_right (Nat.not_even_iff_odd.mpr h),h.neg_one_pow,neg_one_smul,← sub_eq_add_neg,← smul_sub]
    rw [show u+v-(u-v)=v+v by abel,← two_smul ℂ,inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]

theorem twoK (m : ℕ) (u v : H) (x : ℝ) :
    T m (pair u v) x = K m x • U u v + K m (x+1/2) • V u v := by
  simp only [T,transform,pair_eq,smul_add,sum_add_distrib,K,
    mul_smul,sum_smul,mul_add,eadd]

end PCMom
end
end SphMS

namespace SphMS
noncomputable section
open Real Finset
namespace PCMom
variable {b m q : ℕ}

theorem fall (hb : 0 < b) (hm : 24*b ≤ 25*m) {x y : ℝ}
    (hy : |y| ≤ b/2) (hx : S (y/b) ≤ S x) :
    G m x * |y| ≤ 521/1000 := by
  have hb' : (0:ℝ) < b := by positivity
  have hmp : 0 < m := by omega
  have hmb : 24*(b:ℝ) ≤ 25*m := by exact_mod_cast hm
  have hz : |π*(y/b)| = π*(|y|/b) := by
    rw [abs_mul,abs_of_pos pi_pos,abs_div,show |(b:ℝ)| = b from abs_of_pos hb']
  have hs : 2*(|y|/b) ≤ S x := by
    apply le_trans _ hx
    have hh : |y|/b ≤ 1/2 := (div_le_iff₀ hb').mpr (by linarith)
    have ht := mul_abs_le_abs_sin (show |π*(y/b)| ≤ π/2 by rw [hz]; nlinarith [pi_pos])
    rw [hz,← mul_assoc,div_mul_cancel₀ _ pi_pos.ne'] at ht
    exact ht
  have hn := mul_le_mul_of_nonneg_left hs (gn m x)
  rw [sineK] at hn
  have h1 := hn.trans (mul_le_of_le_one_right (by positivity) (su _))
  have hm' : (0:ℝ) < m := by positivity
  field_simp at h1
  apply le_of_mul_le_mul_right _ hm'
  linarith only [h1,hmb,hm']

theorem scalarPeak (m : ℕ) (hq : 0 < q) :
    Peak m 0 q 431 1 0 (fun x => loss (val q) (G m x)) := by
  refine ⟨hq,Or.inl rfl,by norm_num,le_rfl,by norm_num,fun _ => rfl,?_,
    fun x => loss_cap (vp hq) (gn m x),?_,?_⟩
  · intro x k
    rw [G,Kper,G]
  · intro _ b hb hm y hy hz
    exact loss_fade (vp hq) (gn _ _) hy (fall hb hm hz le_rfl) (by norm_num)
  · intro x r F Z _ hr hn hf _ _
    have h := young (gn m x) ((vp hq).trans_le hr)
    have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn hf 2)
      (sub_nonneg.mpr (Cmono (vp hq) hr))
    unfold loss cap
    unfold C at *
    linarith only [h,hh]

theorem scalarEnergy (hm : m ≤ b) (hp : 0 < m) (q : ℕ) (t : ℝ) :
    samples b t (W m) ≤ samples b t (fun x => loss (val q) (G m x)) +
      (C (val q)*((b:ℝ)/m) + (b:ℝ)*P ((m:ℝ)⁻¹)/5) := by
  have he := gsumSq hm hp t
  unfold samples at *
  simp only [loss,sum_sub_distrib,← mul_sum,he,Wsplit,sum_add_distrib]
  have hs : (∑ i ∈ range b, P ((m:ℝ)⁻¹*S (m*((i+t)/b)))/5) ≤
      (b:ℝ)*P ((m:ℝ)⁻¹)/5 := by
    refine le_trans (b := ∑ _i ∈ range b, P ((m:ℝ)⁻¹)/5) (sum_le_sum ?_) ?_
    · intro i _
      exact div_le_div_of_nonneg_right
        (pm (mul_nonneg (by positivity) (sn _)) (mul_le_of_le_one_right (by positivity) (su _)))
        (by norm_num)
    · rw [sum_const,card_range,nsmul_eq_mul,mul_div_assoc]
  linarith only [hs]

def Scalar (b m : ℕ) := ∀ t : ℝ, 0 ≤ t → t ≤ 1/2 →
  samples b t (W m) ≤ (b:ℝ)^(8/625:ℝ) * w t

theorem viaDirect {R : ℕ} (hb : 0 < b) (hp : 0 < m) (hm : m ≤ b)
    (hr : R^625 ≤ b^8*D^625)
    (hc : Covers (fun i j => directOK b m R i j = true) 0 5000000000) :
    Scalar b m := by
  intro t ht ht'
  obtain ⟨l,u,h,hl,hu⟩ := covered hc ht ht'
  exact directSound hb hp hm (rateS hr) h t hl hu ht'

theorem viaScalar {a A J b₀ B r R Z : ℕ} (h : Radix b m 0 a A J) (ha : 0 < a)
    (hq : 0 < q) (hb : 0 < b₀) (hb' : b₀ ≤ b) (hB : r = 0 → b ≤ B)
    (hr : r = 0 ∨ J ≤ r^2+1)
    (hz : sCost b₀ B a q J r = Z) (hR : R^625 ≤ b₀^8*D^625)
    (hc : Covers (fun l u => scalarTest a A q J R Z l u = true) 0 5000000000) :
    Scalar b m := by
  intro t ht ht'
  obtain ⟨l,u,hc',hl,hu⟩ := covered hc ht ht'
  rw [scalarTest,decide_eq_true_eq] at hc'
  have hR' := rateS (R := R) (b := b) (hR.trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hb' 8)))
  have h1 := vle hc'
  rw [va,va] at h1
  have h2 := scalarCost h ha hq hb hb' hB
  rw [hz] at h2
  have h3 := (scalarPeak m hq).bound h D (r := r) (t := t)
    (hr.imp_right fun h => ⟨h,by decide⟩) (by rwa [abs_of_nonneg ht] : val l ≤ |t|)
    (by rwa [abs_of_nonneg ht] : |t| ≤ val u) (by rwa [abs_of_nonneg ht])
  rw [sbill,mul_one] at h3
  linarith only [scalarEnergy h.mb h.mp q t,h1,h2,h3,target_le hR' hl ht']

theorem scalarAll (hb : 0 < b) (h : Scalar b m) (v : ℝ) :
    samples b v (W m) ≤ (b:ℝ)^(8/625:ℝ) * w v := by
  let t := v - round v
  have ht : |t| ≤ 1/2 := abs_sub_round _
  have he : v = t + round v := by unfold t; ring
  conv => lhs; rw [he,sample_shift hb (Wper m)]
  conv => rhs; rw [he,wper]
  have hh := h |t| (abs_nonneg t) ht
  rcases le_total 0 t with h0|h0
  · rwa [abs_of_nonneg h0] at hh
  · rw [abs_of_nonpos h0,w,sneg] at hh
    rw [← flipSum hb (Wper m),w]
    simpa only [Wneg] using hh

end PCMom
end
end SphMS

namespace SphMS
noncomputable section
namespace PCMom
open Finset Real

structure Two (m : ℕ) (u v : ℝ) (X : ℝ → ℝ) : Prop where
  un : 0 ≤ u
  vn : 0 ≤ v
  low : (m:ℝ) ≤ (m+1:ℝ)*(u^2+v^2)
  high : (m-1:ℝ)*(u^2+v^2) ≤ m
  xn : ∀ x, 0 ≤ X x
  per : ∀ x : ℝ, ∀ k : ℤ, X (x+k) = X x
  upper : ∀ x, X x ≤ G m x*u + G m (x+1/2)*v
  left : ∀ x, G m x*u ≤ X x + G m (x+1/2)*v
  right : ∀ x, G m (x+1/2)*v ≤ X x + G m x*u

variable {b m q r M : ℕ} {u v : ℝ} {X : ℝ → ℝ}
def shiftH (X : ℝ → ℝ) (x : ℝ) : ℝ := X (x+1/2)
theorem gperiod (m : ℕ) (x : ℝ) (k : ℤ) : G m (x+k) = G m x :=
  congrArg norm (Kper _ _ _)
theorem gtwice (m : ℕ) (x : ℝ) : G m (x+1/2+1/2) = G m x := by
  rw [show x+1/2+1/2=x+↑(1:ℤ) by push_cast; ring,gperiod]

theorem Two.swap (h : Two m u v X) : Two m v u (shiftH X) := by
  refine ⟨h.vn,h.un,?_,?_,fun x => h.xn _,?_,?_,?_,?_⟩
  · rw [add_comm (v^2)]
    exact h.low
  · rw [add_comm (v^2)]
    exact h.high
  · intro x k
    rw [shiftH,shiftH,add_right_comm x (k:ℝ),h.per]
  · intro x
    simpa only [shiftH,gtwice,add_comm (G m x*v)] using h.upper (x+1/2)
  · intro x
    simpa only [shiftH,gtwice] using h.right (x+1/2)
  · intro x
    simpa only [shiftH,gtwice] using h.left (x+1/2)

theorem Two.sq (h : Two m u v X) (hm : 99 ≤ m) : u^2+v^2 ≤ 1011/1000 := by
  have hp : (99:ℝ) ≤ m := by exact_mod_cast hm
  apply le_of_mul_le_mul_left _ (by linarith : 0 < (m:ℝ)-1)
  exact h.high.trans (by linarith)

theorem Two.near_sq (h : Two m u v X) {x F Z : ℝ}
    (hn : 0 ≤ F) (hf : F ≤ G m x) (hz : 0 ≤ Z) (hg : G m (x+1/2) ≤ Z) :
    F^2*u^2 - F*Z*(u^2+v^2) ≤ X x ^2 := by
  have hu := h.un
  have hv := h.vn
  have hi := (mul_le_mul_of_nonneg_right hf hu).trans ((h.left x).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right hg hv)))
  have ha := mul_le_mul_of_nonneg_left hi (show 0 ≤ F*u by positivity)
  have hb := sq_nonneg (F*u-X x)
  have hc := mul_nonneg (mul_nonneg hn hz) (sq_nonneg (u-v))
  linarith only [ha,hb,hc]

theorem Two.fall (h : Two m u v X) (hm : 99 ≤ m)
    (hb : 0 < b) (hmb : 24*b ≤ 25*m) (y : ℝ) (hy : |y| ≤ b/2)
    (hx : S (y/b) ≤ S (y/b+1/2)) : X (y/b)*|y| ≤ 11/10 := by
  have h1 := mul_le_mul_of_nonneg_right (PCMom.fall hb hmb hy le_rfl) h.un
  have h2 := mul_le_mul_of_nonneg_right (PCMom.fall hb hmb hy hx) h.vn
  have h3 := mul_le_mul_of_nonneg_right (h.upper (y/b)) (abs_nonneg y)
  have h4 : u+v ≤ 2 := by nlinarith only [h.sq hm,sq_nonneg (u-v)]
  linarith only [h1,h2,h3,h4]

def base (q r : ℕ) : ℝ := if r = 0 then cap (val q) else 0
def decay (r : ℕ) := if r = 0 then 0 else 1320
def side (p : Bool) (q r : ℕ) (X : ℝ → ℝ) (x : ℝ) :=
  if S x < S (x+1/2) ∨ (p = true ∧ S x = S (x+1/2)) then loss (val q) (X x) else base q r

theorem sidePeak (p : Bool) (h : Two m u v X) (hm : Odd m) (hm' : 99 ≤ m)
    (hM : 0 < M) (hM' : M ≤ m) (hq : 0 < q) (r : ℕ) :
    Peak m M q (decay r) (u^2) (u^2+v^2) (side p q r X) := by
  refine ⟨hq,Or.inr ⟨hm,hM'⟩,sq_nonneg _,by positivity,h.sq hm',
    fun he => (hM.ne' he).elim,?_,?_,?_,?_⟩
  · intro x k
    rw [side,side,speriod,add_right_comm x (k:ℝ),speriod,h.per]
  · intro x
    unfold side
    split
    · exact loss_cap (vp hq) (h.xn x)
    unfold base
    split
    · exact le_rfl
    · exact capNN (nn _)
  · intro hd b hb hmb y hy hz
    have hr : r ≠ 0 := fun he => hd (by simp [decay,he])
    rw [decay,ite_eq_right hr,side]
    split
    · rename_i hc
      exact loss_fade (vp hq) (h.xn _) hy
        (h.fall hm' hb hmb y hz (hc.elim (fun hh => hh.le) (fun hh => hh.2.le))) (by norm_num)
    · rw [base,ite_eq_right hr,fade]
      have := nn q
      positivity
  · intro x t F Z hx ht hn hf hz hg
    have hs := (farCos (hx.resolve_left hM.ne')).1
    rw [side,ite_eq_left (Or.inl hs)]
    have hh := mul_le_mul_of_nonneg_left (h.near_sq hn hf hz (hg.resolve_left hM.ne'))
      (sub_nonneg.mpr (Cmono (vp hq) ht))
    have hh' : P (X x) ≤ cap t + C t * X x ^ 2 :=
      young (h.xn x) ((vp hq).trans_le ht)
    unfold loss
    linarith only [hh,hh']

theorem two_sides (h : Two m u v X) (q r : ℕ) (x : ℝ) :
    side true q r X x + side false q r (shiftH X) (x+1/2) =
    loss (val q) (X x) + base q r := by
  have he : x+1/2+1/2 = x+↑(1:ℤ) := by push_cast; ring
  simp only [side,shiftH,he,speriod,h.per,Bool.false_eq_true,false_and,or_false,true_and]
  rcases lt_trichotomy (S x) (S (x+1/2)) with ha|ha|ha
  · rw [ite_eq_left (Or.inl ha),ite_eq_right ha.not_gt]
  · rw [ite_eq_left (Or.inr ha),ite_eq_right (not_lt.mpr ha.le)]
  · rw [ite_eq_left ha,ite_eq_right (not_or.mpr ⟨ha.not_gt,ha.ne'⟩),add_comm]

theorem vector_energy (h : Two m u v X) (hb : 0 < b)
    (t : ℝ) (hE : samples b t (fun x => (X x)^2) = (b:ℝ)/m)
    (q r : ℕ) :
    samples b t (fun x => P (X x)) =
    samples b t (side true q r X) + samples b (t+(b:ℝ)/2) (side false q r (shiftH X)) +
      C (val q)*((b:ℝ)/m) - b*base q r := by
  have he : ∀ j : ℕ, ((j:ℝ)+(t+(b:ℝ)/2))/b = ((j:ℝ)+t)/b+1/2 := by
    intro j
    field_simp
    ring
  unfold samples at *
  simp only [he]
  rw [← sum_add_distrib]
  simp only [two_sides h,loss,sum_add_distrib,sum_sub_distrib,
    ← mul_sum,hE,sum_const,card_range,nsmul_eq_mul]
  ring

end PCMom
end
end SphMS

namespace SphMS
noncomputable section
open Real Finset
namespace PCMom

variable {b m q M J a A B Y Z r : ℕ}

theorem rateV {b R : ℕ} (hc : R^50 ≤ b^3 * D^50) : val R ≤ (b:ℝ)^(3/50:ℝ) := by
  apply le_of_pow_le_pow_left₀ (by decide : (50:ℕ) ≠ 0) (by positivity)
  rw [← Real.rpow_mul_natCast (by positivity),show (3/50:ℝ)*↑(50:ℕ) = ↑(3:ℕ) by norm_num,
    Real.rpow_natCast,val,div_pow,div_le_iff₀ (pow_pos dpos _)]
  exact_mod_cast hc

theorem pair_pay {U V : ℝ} (hu : 0 ≤ U) (hv : 0 ≤ V)
    (h : (M:ℝ) ≤ (M+1:ℝ)*(U+V)) (x y : ℕ) :
    val (M * min x y / (M+1)) ≤ val x*U + val y*V := by
  have hm : (0:ℝ) < M+1 := by positivity
  refine (fl _ (Nat.succ_pos M)).trans ?_
  rw [vm,Nat.cast_succ]
  refine le_trans (b := val (min x y)*(U+V)) ?_ ?_
  · rw [div_le_iff₀ hm]
    linarith only [mul_le_mul_of_nonneg_right h (nn (min x y))]
  · rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (vle (min_le_left _ _)) hu)
      (mul_le_mul_of_nonneg_right (vle (min_le_right _ _)) hv)

theorem phase_complement {s t : ℝ} {l u : ℕ} (h : |s|+|t| = 1/2)
    (hl : val l ≤ |s|) (hu : |s| ≤ val u) :
    val (5000000000-u) ≤ |t| ∧ |t| ≤ val (5000000000-l) := by
  constructor
  · exact subLo (abs_nonneg _) (by rw [half]; linarith)
  · exact le_trans (by rw [half]; linarith) (subHi _ _)

theorem rd (q J b r : ℕ) :
    remainderN b q J r (decay r) = remainderN b q J r 1320 := by
  by_cases h : r = 0
  · simp [remainderN,h]
  · rw [decay,ite_eq_right h]

def VCover (a A M q J Y Z : ℕ) :=
  Covers (fun i j => ∃ k k', vecTest a A M q J Y Z i j k k' = true) 0 2500000000

theorem pair_peak {U V H : ℝ} {f g : ℝ → ℝ}
    (h : Radix b m M a A J) (hp : 0 < M)
    (hr : r = 0 ∨ J ≤ r^2+1)
    (hf : Peak m M q (decay r) U H f) (hg : Peak m M q (decay r) V H g)
    (hlow : (M:ℝ) ≤ (M+1:ℝ)*(U+V)) (hc : VCover a A M q J Y Z)
    {s t : ℝ} (hs : |s| ≤ 1/4) (hst : |s|+|t| = 1/2) :
    val Z + samples b s f + samples b t g ≤ val Y + 2*remainderN b q J r 1320 := by
  obtain ⟨i,j,⟨k,k',hk⟩,hi,hj⟩ := vcovered hc (abs_nonneg _) hs
  obtain ⟨hi',hj'⟩ := phase_complement hst hi hj
  have hr' : r = 0 ∨ J ≤ r^2+1 ∧ decay r ≠ 0 := by
    by_cases he : r = 0
    · exact Or.inl he
    · exact Or.inr ⟨hr.resolve_left he,by simp [decay,he]⟩
  have h1 := hf.bound h k hr' hi hj (by linarith)
  have h2 := hg.bound h k' hr' hi' hj' (by linarith [abs_nonneg s])
  rw [vbill _ _ _ _ _ _ _ _ hp,rd] at h1 h2
  unfold vecTest at hk
  dsimp only at hk
  rw [decide_eq_true_eq] at hk
  have hh := vle hk
  rw [va,va,va] at hh
  have ht := hh.trans (add_le_add le_rfl (pair_pay hf.un hg.un hlow _ _))
  linarith only [ht,h1,h2]

theorem pair_both {U V H : ℝ} {f g : ℝ → ℝ}
    (h : Radix b m M a A J) (hp : 0 < M) (hr : r = 0 ∨ J ≤ r^2+1)
    (hf : Peak m M q (decay r) U H f) (hg : Peak m M q (decay r) V H g)
    (hlow : (M:ℝ) ≤ (M+1:ℝ)*(U+V)) (hc : VCover a A M q J Y Z)
    {s t : ℝ} (hst : |s|+|t| = 1/2) :
    val Z + samples b s f + samples b t g ≤ val Y + 2*remainderN b q J r 1320 := by
  by_cases hs : |s| ≤ 1/4
  · exact pair_peak h hp hr hf hg hlow hc hs hst
  rw [add_right_comm]
  exact pair_peak h hp hr hg hf (by rwa [add_comm V U]) hc (by linarith) (by linarith)

theorem phase_pair (hb : Odd b) (v : ℝ) :
    ∃ s t : ℝ, ∃ i j : ℤ, v = s+i ∧ v+(b:ℝ)/2 = t+j ∧ |s|+|t|=1/2 := by
  obtain ⟨k,rfl⟩ := hb
  let s := v - round v
  have hs : |s| ≤ 1/2 := abs_sub_round v
  have he : v = s+round v := by unfold s; ring
  by_cases h : 0 ≤ s
  · rw [abs_of_nonneg h] at hs
    refine ⟨s,s-1/2,round v,round v+k+1,he,?_,?_⟩
    · push_cast
      linarith
    · rw [abs_of_nonneg h,abs_of_nonpos (by linarith : s-1/2 ≤ 0)]
      ring
  · rw [abs_of_neg (lt_of_not_ge h)] at hs
    refine ⟨s,s+1/2,round v,round v+k,he,?_,?_⟩
    · push_cast
      linarith
    · rw [abs_of_neg (lt_of_not_ge h),abs_of_nonneg (by linarith : 0 ≤ s+1/2)]
      ring

theorem Two.lowM {u v : ℝ} {X : ℝ → ℝ} (h : Two m u v X) (hm : M ≤ m) :
    (M:ℝ) ≤ (M+1:ℝ)*(u^2+v^2) := by
  have he : (M:ℝ) ≤ m := by exact_mod_cast hm
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < m+1 by positivity)
  linarith only [he,mul_le_mul_of_nonneg_left h.low (show (0:ℝ) ≤ M+1 by positivity)]

def Vector (b m : ℕ) := ∀ (u v : ℝ) (X : ℝ → ℝ), Two m u v X →
  ∀ t : ℝ, samples b t (fun x => X x ^ 2) = (b:ℝ)/m →
    samples b t (fun x => P (X x)) ≤ (b:ℝ)^(3/50:ℝ)

theorem viaVector {b₀ : ℕ} (h : Radix b m M a A J) (ha : 0 < a)
    (hq : 0 < q) (hp : 0 < M) (hb' : b₀ ≤ b) (hB : r = 0 → b ≤ B)
    (hr : r = 0 ∨ J ≤ r^2+1)
    (hz : vCost B a q J r = Z) (hY : Y^50 ≤ b₀^3*D^50)
    (hc : VCover a A M q J Y Z)
    (ho : Odd b) (hm : Odd m) (hM : M ≤ m) (hm' : 99 ≤ m) (hj : 2*(2*J+1) ≤ b) :
    Vector b m := by
  intro u v X hX w hw
  have hY' := rateV (R := Y) (b := b) (hY.trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hb' 3)))
  have h1 := sidePeak true hX hm hm' hp hM hq r
  have h2 := sidePeak false hX.swap hm hm' hp hM hq r
  rw [add_comm (v^2) (u^2)] at h2
  have he := vector_energy hX h.bp w hw q r
  obtain ⟨s,t,i,j,h0,h3,h4⟩ := phase_pair ho w
  have hs : samples b w (side true q r X) = samples b s (side true q r X) := by
    rw [h0,sample_shift h.bp h1.per]
  rw [hs,h3,sample_shift h.bp h2.per] at he
  have hh := pair_both h hp hr h1 h2 (hX.lowM hM) hc h4
  have hu := vectorCost h ha hq hj hB
  rw [hz,show (if r = 0 then (b:ℝ)*cap (val q) else 0) = (b:ℝ)*base q r by
    unfold base
    split <;> simp] at hu
  linarith only [he,hu,hh,hY']

end PCMom
end
end SphMS

namespace SphMS
namespace PCMom

theorem cert_ve101 {b m : ℕ} (hb : 101 ≤ b) (hu : b ≤ 141)
    (hm : m = b) (ho : Odd b) (ho' : Odd m) : Vector b m := by
  refine viaVector (b₀ := 101) (B := 141) (r := 0) (a := 10000000000) (A := 10000000000)
    (q := 3645833333) (J := 6) (Z := 24123079559) (Y := 13190439989) (M := 101)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_ve101 ho ho' (by omega) (by omega) (by omega)
  constructor <;> norm_num only [D] <;> omega

theorem cert_ve142 {b m : ℕ} (hb : 142 ≤ b) (hu : b ≤ 239)
    (hm : m = b) (ho : Odd b) (ho' : Odd m) : Vector b m := by
  refine viaVector (b₀ := 142) (B := 239) (r := 0) (a := 10000000000) (A := 10000000000)
    (q := 3645833333) (J := 6) (Z := 24227964745) (Y := 13462859103) (M := 142)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_ve142 ho ho' (by omega) (by omega) (by omega)
  constructor <;> norm_num only [D] <;> omega

theorem cert_ve240 {b m : ℕ} (hb : 240 ≤ b) (hu : b ≤ 434)
    (hm : m = b) (ho : Odd b) (ho' : Odd m) : Vector b m := by
  refine viaVector (b₀ := 240) (B := 434) (r := 0) (a := 10000000000) (A := 10000000000)
    (q := 3125000000) (J := 6) (Z := 28148429586) (Y := 13893532281) (M := 240)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_ve240 ho ho' (by omega) (by omega) (by omega)
  constructor <;> norm_num only [D] <;> omega

theorem cert_ve435 {b m : ℕ} (hb : 435 ≤ b)
    (hm : m = b) (ho : Odd b) (ho' : Odd m) : Vector b m := by
  refine viaVector (b₀ := 435) (B := 0) (r := 14) (a := 10000000000) (A := 10000000000)
    (q := 3125000000) (J := 6) (Z := 28867227390) (Y := 14398238242) (M := 435)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_ve435 ho ho' (by omega) (by omega) (by omega)
  constructor <;> norm_num only [D] <;> omega

set_option maxHeartbeats 900000 in
theorem range_ve {b m : ℕ} (hb : 101 ≤ b) (hm : m = b) (ho : Odd b) (ho' : Odd m) :
    Vector b m := by
  by_cases h0 : b ≤ 141
  · exact cert_ve101 (by omega) h0 hm ho ho'
  by_cases h1 : b ≤ 239
  · exact cert_ve142 (by omega) h1 hm ho ho'
  by_cases h2 : b ≤ 434
  · exact cert_ve240 (by omega) h2 hm ho ho'
  exact cert_ve435 (by omega) hm ho ho'

theorem cert_vo101 {b m : ℕ} (hb : 101 ≤ b) (hu : b ≤ 104)
    (hm : m = b-2) (ho : Odd b) (ho' : Odd m) : Vector b m := by
  refine viaVector (b₀ := 101) (B := 104) (r := 0) (a := 9801980198) (A := 9807692308)
    (q := 3854625551) (J := 6) (Z := 23281862284) (Y := 13190439989) (M := 99)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_vo101 ho ho' (by omega) (by omega) (by omega)
  constructor <;> norm_num only [D] <;> omega

theorem cert_vo105 {b m : ℕ} (hb : 105 ≤ b) (hu : b ≤ 110)
    (hm : m = b-2) (ho : Odd b) (ho' : Odd m) : Vector b m := by
  refine viaVector (b₀ := 105) (B := 110) (r := 0) (a := 9809523809) (A := 9818181819)
    (q := 3854625551) (J := 6) (Z := 23273535928) (Y := 13221214703) (M := 103)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_vo105 ho ho' (by omega) (by omega) (by omega)
  constructor <;> norm_num only [D] <;> omega

theorem cert_vo111 {b m : ℕ} (hb : 111 ≤ b) (hu : b ≤ 121)
    (hm : m = b-2) (ho : Odd b) (ho' : Odd m) : Vector b m := by
  refine viaVector (b₀ := 111) (B := 121) (r := 0) (a := 9819819819) (A := 9834710744)
    (q := 3854625551) (J := 6) (Z := 23266658128) (Y := 13265370330) (M := 109)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_vo111 ho ho' (by omega) (by omega) (by omega)
  constructor <;> norm_num only [D] <;> omega

theorem cert_vo122 {b m : ℕ} (hb : 122 ≤ b) (hu : b ≤ 142)
    (hm : m = b-2) (ho : Odd b) (ho' : Odd m) : Vector b m := by
  refine viaVector (b₀ := 122) (B := 142) (r := 0) (a := 9836065573) (A := 9859154930)
    (q := 3854625551) (J := 6) (Z := 23261667507) (Y := 13340791288) (M := 120)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_vo122 ho ho' (by omega) (by omega) (by omega)
  constructor <;> norm_num only [D] <;> omega

theorem cert_vo143 {b m : ℕ} (hb : 143 ≤ b) (hu : b ≤ 181)
    (hm : m = b-2) (ho : Odd b) (ho' : Odd m) : Vector b m := by
  refine viaVector (b₀ := 143) (B := 181) (r := 0) (a := 9860139860) (A := 9889502763)
    (q := 3854625551) (J := 6) (Z := 23266958200) (Y := 13468528892) (M := 141)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_vo143 ho ho' (by omega) (by omega) (by omega)
  constructor <;> norm_num only [D] <;> omega

theorem cert_vo182 {b m : ℕ} (hb : 182 ≤ b) (hu : b ≤ 259)
    (hm : m = b-2) (ho : Odd b) (ho' : Odd m) : Vector b m := by
  refine viaVector (b₀ := 182) (B := 259) (r := 0) (a := 9890109890) (A := 9922779923)
    (q := 3854625551) (J := 6) (Z := 23320471033) (Y := 13664831577) (M := 180)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_vo182 ho ho' (by omega) (by omega) (by omega)
  constructor <;> norm_num only [D] <;> omega

theorem cert_vo260 {b m : ℕ} (hb : 260 ≤ b) (hu : b ≤ 434)
    (hm : m = b-2) (ho : Odd b) (ho' : Odd m) : Vector b m := by
  refine viaVector (b₀ := 260) (B := 434) (r := 0) (a := 9923076923) (A := 9953917051)
    (q := 3854625551) (J := 6) (Z := 23520799528) (Y := 13960417319) (M := 258)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_vo260 ho ho' (by omega) (by omega) (by omega)
  constructor <;> norm_num only [D] <;> omega

theorem cert_vo435 {b m : ℕ} (hb : 435 ≤ b)
    (hm : m = b-2) (ho : Odd b) (ho' : Odd m) : Vector b m := by
  refine viaVector (b₀ := 435) (B := 0) (r := 14) (a := 9954022988) (A := 10000000000)
    (q := 3125000000) (J := 6) (Z := 28996557645) (Y := 14398238242) (M := 433)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_vo435 ho ho' (by omega) (by omega) (by omega)
  constructor <;> norm_num only [D] <;> omega

set_option maxHeartbeats 900000 in
theorem range_vo {b m : ℕ} (hb : 101 ≤ b) (hm : m = b-2) (ho : Odd b) (ho' : Odd m) :
    Vector b m := by
  by_cases h0 : b ≤ 104
  · exact cert_vo101 (by omega) h0 hm ho ho'
  by_cases h1 : b ≤ 110
  · exact cert_vo105 (by omega) h1 hm ho ho'
  by_cases h2 : b ≤ 121
  · exact cert_vo111 (by omega) h2 hm ho ho'
  by_cases h3 : b ≤ 142
  · exact cert_vo122 (by omega) h3 hm ho ho'
  by_cases h4 : b ≤ 181
  · exact cert_vo143 (by omega) h4 hm ho ho'
  by_cases h5 : b ≤ 259
  · exact cert_vo182 (by omega) h5 hm ho ho'
  by_cases h6 : b ≤ 434
  · exact cert_vo260 (by omega) h6 hm ho ho'
  exact cert_vo435 (by omega) hm ho ho'

theorem cert_vm0 {b m : ℕ} (hb : 4000 ≤ b)
    (hm : 9800000000*b ≤ m*10000000000 ∧ m*10000000000 ≤ 10000000000*b) (ho : Odd b) (ho' : Odd m) : Vector b m := by
  refine viaVector (b₀ := 4000) (B := 0) (r := 12) (a := 9800000000) (A := 10000000000)
    (q := 3365384615) (J := 6) (Z := 27610800712) (Y := 16448397752) (M := 3920)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_vm0 ho ho' (by omega) (by omega) (by omega)
  constructor <;> norm_num only [D] <;> omega

theorem cert_vm1 {b m : ℕ} (hb : 4000 ≤ b)
    (hm : 9600000000*b ≤ m*10000000000 ∧ m*10000000000 ≤ 9800000000*b) (ho : Odd b) (ho' : Odd m) : Vector b m := by
  refine viaVector (b₀ := 4000) (B := 0) (r := 12) (a := 9600000000) (A := 9800000000)
    (q := 3365384615) (J := 6) (Z := 28163521801) (Y := 16448397752) (M := 3840)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_vm1 ho ho' (by omega) (by omega) (by omega)
  constructor <;> norm_num only [D] <;> omega

set_option maxHeartbeats 900000 in
theorem range_vm {b m : ℕ} (hb : 4000 ≤ b) (hm : 24*b ≤ 25*m ∧ m ≤ b) (ho : Odd b) (ho' : Odd m) :
    Vector b m := by
  by_cases h0 : 9800000000*b ≤ m*10000000000
  · exact cert_vm0 (by omega) (by omega) ho ho'
  exact cert_vm1 (by omega) (by omega) ho ho'


end PCMom
end SphMS

namespace SphMS
namespace PCMom

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem sm100_0 : mesh (directOK 100 98 10607181496) 133946929 0 [3384990, 6769980, 10154970, 13539960, 16924950, 20309940, 23694930, 27079920, 30464910, 34248618, 38032326, 41816034, 45599742, 49383450, 53167158, 56950866, 61197240, 65443614, 69689988, 73936362, 78182736, 82888151, 87593566, 92298981, 97004396, 101709811, 106973535, 112237259, 117500983, 122764707, 128028431] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem sm100_133946929 : mesh (directOK 100 98 10607181496) 361467603 133946929 [139865427, 145783925, 151702423, 157620921, 164274362, 170927803, 177581244, 184234685, 190888126, 198304625, 205721124, 213137623, 220554122, 227970621, 235387120, 242803619, 250220118, 257636617, 265053116, 272469615, 279886114, 287302613, 294719112, 302135611, 309552110, 316968609, 324385108, 331801607, 339218106, 346634605, 354051104] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem sm100_361467603 : mesh (directOK 100 98 10607181496) 583035007 361467603 [368884102, 376300601, 383717100, 391133599, 398550098, 405966597, 413383096, 420799595, 428216094, 435632593, 443049092, 450465591, 457882090, 464794993, 471707896, 478620799, 485533702, 492446605, 499359508, 506272411, 513185314, 519641251, 526097188, 532553125, 539009062, 545464999, 551920936, 558376873, 564832810, 570900209, 576967608] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem sm100_583035007 : mesh (directOK 100 98 10607181496) 759327439 583035007 [589102406, 595169805, 601237204, 607304603, 613372002, 619439401, 625130746, 630822091, 636513436, 642204781, 647896126, 653587471, 659278816, 664970161, 670661506, 675995941, 681330376, 686664811, 691999246, 697333681, 702668116, 708002551, 713336986, 718671421, 724005856, 729340291, 734338149, 739336007, 744333865, 749331723, 754329581] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem sm100_759327439 : mesh (directOK 100 98 10607181496) 912353421 759327439 [764325297, 769323155, 774321013, 779318871, 784316729, 789314587, 794312445, 799310303, 804308161, 809005781, 813703401, 818401021, 823098641, 827796261, 832493881, 837191501, 841889121, 846586741, 851284361, 855981981, 860679601, 865377221, 870074841, 874772461, 879470081, 884167701, 888865321, 893562941, 898260561, 902958181, 907655801] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem sm100_912353421 : mesh (directOK 100 98 10607181496) 1062677261 912353421 [917051041, 921748661, 926446281, 931143901, 935841521, 940539141, 945236761, 949934381, 954632001, 959329621, 964027241, 968724861, 973422481, 978120101, 982817721, 987515341, 992212961, 996910581, 1001608201, 1006305821, 1011003441, 1015701061, 1020398681, 1025096301, 1029793921, 1034491541, 1039189161, 1043886781, 1048584401, 1053282021, 1057979641] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem sm100_1062677261 : mesh (directOK 100 98 10607181496) 1214990749 1062677261 [1067374881, 1072072501, 1076770121, 1081467741, 1086165361, 1090862981, 1095560601, 1100258221, 1104955841, 1109653461, 1114351081, 1119048701, 1123746321, 1128443941, 1133141561, 1137839181, 1142536801, 1147234421, 1151932041, 1156629661, 1161327281, 1166024901, 1170722521, 1175420141, 1180117761, 1184815381, 1189513001, 1194210621, 1199405653, 1204600685, 1209795717] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem sm100_1214990749 : mesh (directOK 100 98 10607181496) 1396697797 1214990749 [1220185781, 1225380813, 1230575845, 1235770877, 1240965909, 1246160941, 1251355973, 1256551005, 1261746037, 1266941069, 1272136101, 1277331133, 1283083260, 1288835387, 1294587514, 1300339641, 1306091768, 1311843895, 1317596022, 1323348149, 1329100276, 1334852403, 1340604530, 1346356657, 1352108784, 1358478643, 1364848502, 1371218361, 1377588220, 1383958079, 1390327938] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem sm100_1396697797 : mesh (directOK 100 98 10607181496) 1640556808 1396697797 [1403067656, 1409437515, 1415807374, 1422177233, 1428547092, 1435654848, 1442762604, 1449870360, 1456978116, 1464085872, 1471193628, 1478301384, 1485409140, 1492516896, 1499624652, 1507512928, 1515401204, 1523289480, 1531177756, 1539066032, 1546954308, 1554842584, 1562730860, 1570619136, 1579361345, 1588103554, 1596845763, 1605587972, 1614330181, 1623072390, 1631814599] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem sm100_1640556808 : mesh (directOK 100 98 10607181496) 2009765510 1640556808 [1649299017, 1659075659, 1668852301, 1678628943, 1688405585, 1698182227, 1707958869, 1717735511, 1727512153, 1738390205, 1749268257, 1760146309, 1771024361, 1781902413, 1792780465, 1803658517, 1814536569, 1826729392, 1838922215, 1851115038, 1863307861, 1875500684, 1887693507, 1899886330, 1913423914, 1926961498, 1940499082, 1954036666, 1967574250, 1981111834, 1994649418] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem sm100_2009765510 : mesh (directOK 100 98 10607181496) 2628001018 2009765510 [2024881602, 2039997694, 2055113786, 2070229878, 2085345970, 2100462062, 2117391585, 2134321108, 2151250631, 2168180154, 2185109677, 2202039200, 2220771644, 2239504088, 2258236532, 2276968976, 2295701420, 2314433864, 2335183294, 2355932724, 2376682154, 2397431584, 2418181014, 2438930444, 2461939929, 2484949414, 2507958899, 2530968384, 2553977869, 2576987354, 2602494186] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem sm100_2628001018 : mesh (directOK 100 98 10607181496) 3664041620 2628001018 [2653507850, 2679014682, 2704521514, 2730028346, 2758258836, 2786489326, 2814719816, 2842950306, 2871180796, 2899411286, 2927641776, 2959245444, 2990849112, 3022452780, 3054056448, 3085660116, 3117263784, 3148867452, 3183972799, 3219078146, 3254183493, 3289288840, 3324394187, 3359499534, 3394604881, 3429710228, 3468765460, 3507820692, 3546875924, 3585931156, 3624986388] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem sm100_3664041620 : mesh (directOK 100 98 10607181496) 5000000000 3664041620 [3703096852, 3742152084, 3781207316, 3820262548, 3863732876, 3907203204, 3950673532, 3994143860, 4037614188, 4081084516, 4124554844, 4168025172, 4211495500, 4254965828, 4303105613, 4351245398, 4404746395, 4464980801, 4532359488, 4599738175, 4677545931, 4755353687, 4842509195, 4929664703] = true := by decide +kernel


end PCMom
end SphMS

namespace SphMS
namespace PCMom

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem sm101_0 : mesh (directOK 101 99 10608532557) 327915444 0 [8309192, 16618384, 24927576, 33236768, 41545960, 49855152, 58164344, 67404691, 76645038, 85885385, 95125732, 104366079, 113606426, 124006326, 134406226, 144806126, 155206026, 165605926, 177199463, 188793000, 200386537, 211980074, 223573611, 235167148, 246760685, 258354222, 269947759, 281541296, 293134833, 304728370, 316321907] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem sm101_327915444 : mesh (directOK 101 99 10608532557) 657641847 327915444 [339508981, 351102518, 362696055, 374289592, 385883129, 397476666, 409070203, 420663740, 432257277, 443052168, 453847059, 464641950, 475436841, 486231732, 496375747, 506519762, 516663777, 526807792, 536951807, 547095822, 556577292, 566058762, 575540232, 585021702, 594503172, 603984642, 613466112, 622301259, 631136406, 639971553, 648806700] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem sm101_657641847 : mesh (directOK 101 99 10608532557) 905294400 657641847 [666476994, 675312141, 683541292, 691770443, 699999594, 708228745, 716457896, 724687047, 732916198, 741145349, 748854326, 756563303, 764272280, 771981257, 779690234, 787399211, 795108188, 802817165, 810526142, 818235119, 825944096, 833157760, 840371424, 847585088, 854798752, 862012416, 869226080, 876439744, 883653408, 890867072, 898080736] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem sm101_905294400 : mesh (directOK 101 99 10608532557) 1125597088 905294400 [912508064, 919721728, 926935392, 934149056, 941362720, 948576384, 955790048, 963003712, 969778436, 976553160, 983327884, 990102608, 996877332, 1003652056, 1010426780, 1017201504, 1023976228, 1030750952, 1037525676, 1044300400, 1051075124, 1057849848, 1064624572, 1071399296, 1078174020, 1084948744, 1091723468, 1098498192, 1105272916, 1112047640, 1118822364] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem sm101_1125597088 : mesh (directOK 101 99 10608532557) 1351019352 1125597088 [1132371812, 1139146536, 1145921260, 1152695984, 1159470708, 1166245432, 1173020156, 1179794880, 1186569604, 1193344328, 1200119052, 1206893776, 1213668500, 1220443224, 1227217948, 1233992672, 1240767396, 1247542120, 1254316844, 1261091568, 1268585550, 1276079532, 1283573514, 1291067496, 1298561478, 1306055460, 1313549442, 1321043424, 1328537406, 1336031388, 1343525370] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem sm101_1351019352 : mesh (directOK 101 99 10608532557) 1636391791 1351019352 [1358513334, 1366007316, 1373501298, 1381794616, 1390087934, 1398381252, 1406674570, 1414967888, 1423261206, 1431554524, 1439847842, 1448141160, 1456434478, 1464727796, 1473021114, 1482222066, 1491423018, 1500623970, 1509824922, 1519025874, 1528226826, 1537427778, 1546628730, 1555829682, 1565030634, 1575225085, 1585419536, 1595613987, 1605808438, 1616002889, 1626197340] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem sm101_1636391791 : mesh (directOK 101 99 10608532557) 2053694474 1636391791 [1646586242, 1656780693, 1668094860, 1679409027, 1690723194, 1702037361, 1713351528, 1724665695, 1735979862, 1747294029, 1759816463, 1772338897, 1784861331, 1797383765, 1809906199, 1822428633, 1834951067, 1847473501, 1861452975, 1875432449, 1889411923, 1903391397, 1917370871, 1931350345, 1945329819, 1960810484, 1976291149, 1991771814, 2007252479, 2022733144, 2038213809] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem sm101_2053694474 : mesh (directOK 101 99 10608532557) 2739879590 2053694474 [2070942332, 2088190190, 2105438048, 2122685906, 2139933764, 2157181622, 2174429480, 2193711978, 2212994476, 2232276974, 2251559472, 2270841970, 2290124468, 2309406966, 2331030361, 2352653756, 2374277151, 2395900546, 2417523941, 2439147336, 2460770731, 2485060192, 2509349653, 2533639114, 2557928575, 2582218036, 2606507497, 2630796958, 2658067616, 2685338274, 2712608932] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem sm101_2739879590 : mesh (directOK 101 99 10608532557) 3859797368 2739879590 [2767150248, 2794420906, 2821691564, 2852221759, 2882751954, 2913282149, 2943812344, 2974342539, 3004872734, 3035402929, 3069393149, 3103383369, 3137373589, 3171363809, 3205354029, 3239344249, 3273334469, 3307324689, 3345289310, 3383253931, 3421218552, 3459183173, 3497147794, 3535112415, 3573077036, 3611041657, 3649006278, 3691164496, 3733322714, 3775480932, 3817639150] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem sm101_3859797368 : mesh (directOK 101 99 10608532557) 5000000000 3859797368 [3901955586, 3944113804, 3986272022, 4028430240, 4070588458, 4112746676, 4154904894, 4201936916, 4248968938, 4296000960, 4343032982, 4395651643, 4455169155, 4521996698, 4588824241, 4666510379, 4744196517, 4831713797, 4919231077] = true := by decide +kernel


end PCMom
end SphMS

namespace SphMS
namespace PCMom

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem sm102_0 : mesh (directOK 102 100 10609870477) 482085286 0 [13202995, 26405990, 39608985, 52811980, 66014975, 79217970, 92420965, 107181151, 121941337, 136701523, 151461709, 166221895, 180982081, 197551091, 214120101, 230689111, 247258121, 263827131, 280396141, 296965151, 313534161, 330103171, 346672181, 362138450, 377604719, 393070988, 408537257, 424003526, 438523966, 453044406, 467564846] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem sm102_482085286 : mesh (directOK 102 100 10609870477) 852595290 482085286 [495709724, 509334162, 522958600, 536583038, 550207476, 562878392, 575549308, 588220224, 600891140, 613562056, 625431403, 637300750, 649170097, 661039444, 672908791, 684045877, 695182963, 706320049, 717457135, 728594221, 739731307, 750176135, 760620963, 771065791, 781510619, 791955447, 802400275, 812845103, 823289931, 833058384, 842826837] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem sm102_852595290 : mesh (directOK 102 100 10609870477) 1150617354 852595290 [862363743, 872132196, 881900649, 891669102, 901437555, 911206008, 920974461, 930742914, 939904349, 949065784, 958227219, 967388654, 976550089, 985711524, 994872959, 1004034394, 1013195829, 1022357264, 1031518699, 1040680134, 1049841569, 1059003004, 1068164439, 1077325874, 1086487309, 1095648744, 1104810179, 1113971614, 1123133049, 1132294484, 1141455919] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem sm102_1150617354 : mesh (directOK 102 100 10609870477) 1448845584 1150617354 [1159778789, 1168940224, 1178101659, 1187263094, 1196424529, 1205585964, 1214747399, 1223908834, 1233070269, 1242231704, 1251393139, 1260554574, 1269716009, 1278877444, 1288038879, 1297200314, 1306361749, 1315523184, 1324684619, 1333846054, 1343007489, 1352168924, 1361330359, 1370491794, 1379653229, 1388814664, 1397976099, 1408149996, 1418323893, 1428497790, 1438671687] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem sm102_1448845584 : mesh (directOK 102 100 10609870477) 1826461597 1448845584 [1459019481, 1469193378, 1479367275, 1489541172, 1499715069, 1509888966, 1520062863, 1530236760, 1541565821, 1552894882, 1564223943, 1575553004, 1586882065, 1598211126, 1609540187, 1620869248, 1632198309, 1643527370, 1656090088, 1668652806, 1681215524, 1693778242, 1706340960, 1718903678, 1731466396, 1744029114, 1756591832, 1770565785, 1784539738, 1798513691, 1812487644] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem sm102_1826461597 : mesh (directOK 102 100 10609870477) 2400399765 1826461597 [1840435550, 1854409503, 1868383456, 1883909854, 1899436252, 1914962650, 1930489048, 1946015446, 1961541844, 1977068242, 1992594640, 2009977448, 2027360256, 2044743064, 2062125872, 2079508680, 2096891488, 2114274296, 2133592304, 2152910312, 2172228320, 2191546328, 2210864336, 2230182344, 2249500352, 2271057411, 2292614470, 2314171529, 2335728588, 2357285647, 2378842706] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem sm102_2400399765 : mesh (directOK 102 100 10609870477) 3351509229 2400399765 [2424529751, 2448659737, 2472789723, 2496919709, 2521049695, 2545179681, 2569309667, 2596329748, 2623349829, 2650369910, 2677389991, 2704410072, 2731430153, 2758450234, 2788655392, 2818860550, 2849065708, 2879270866, 2909476024, 2939681182, 2969886340, 3003496994, 3037107648, 3070718302, 3104328956, 3137939610, 3171550264, 3205160918, 3238771572, 3276350791, 3313930010] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem sm102_3351509229 : mesh (directOK 102 100 10609870477) 4955353473 3351509229 [3389088448, 3426667667, 3464246886, 3501826105, 3539405324, 3576984543, 3618770002, 3660555461, 3702340920, 3744126379, 3785911838, 3827697297, 3869482756, 3911268215, 3953053674, 3994839133, 4036624592, 4082963011, 4129301430, 4175639849, 4221978268, 4268316687, 4314655106, 4360993525, 4415055308, 4477132119, 4546840921, 4616549723, 4696616210, 4776682697, 4866018085] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem sm102_4955353473 : mesh (directOK 102 100 10609870477) 5000000000 4955353473 [] = true := by decide +kernel


end PCMom
end SphMS

namespace SphMS
namespace PCMom

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem sm103_0 : mesh (directOK 103 101 10611195511) 597159858 0 [18063247, 36126494, 54189741, 72252988, 90316235, 108379482, 126442729, 146584018, 166725307, 186866596, 207007885, 227149174, 247290463, 267431752, 287573041, 307714330, 327855619, 347996908, 368138197, 388279486, 407035880, 425792274, 444548668, 463305062, 480640699, 497976336, 515311973, 532647610, 548775672, 564903734, 581031796] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem sm103_597159858 : mesh (directOK 103 101 10611195511) 1012012402 597159858 [612293887, 627427916, 642561945, 657695974, 671886574, 686077174, 700267774, 714458374, 728648974, 741908582, 755168190, 768427798, 781687406, 794947014, 808206622, 820626958, 833047294, 845467630, 857887966, 870308302, 882728638, 895148974, 907569310, 919174098, 930778886, 942383674, 953988462, 965593250, 977198038, 988802826, 1000407614] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem sm103_1012012402 : mesh (directOK 103 101 10611195511) 1367267320 1012012402 [1023617190, 1035221978, 1046826766, 1058431554, 1070036342, 1081641130, 1093245918, 1104850706, 1116455494, 1127360356, 1138265218, 1149170080, 1160074942, 1170979804, 1181884666, 1192789528, 1203694390, 1214599252, 1225504114, 1236408976, 1247313838, 1258218700, 1269123562, 1280028424, 1290933286, 1301838148, 1312743010, 1323647872, 1334552734, 1345457596, 1356362458] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem sm103_1367267320 : mesh (directOK 103 101 10611195511) 1766493501 1367267320 [1378172182, 1389077044, 1399981906, 1410886768, 1421791630, 1432696492, 1443601354, 1455727303, 1467853252, 1479979201, 1492105150, 1504231099, 1516357048, 1528482997, 1540608946, 1552734895, 1564860844, 1576986793, 1589112742, 1601238691, 1614757659, 1628276627, 1641795595, 1655314563, 1668833531, 1682352499, 1695871467, 1709390435, 1722909403, 1736428371, 1751460936] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem sm103_1766493501 : mesh (directOK 103 101 10611195511) 2351229560 1766493501 [1781526066, 1796558631, 1811591196, 1826623761, 1841656326, 1856688891, 1871721456, 1888508521, 1905295586, 1922082651, 1938869716, 1955656781, 1972443846, 1989230911, 2006017976, 2024730795, 2043443614, 2062156433, 2080869252, 2099582071, 2118294890, 2137007709, 2157730706, 2178453703, 2199176700, 2219899697, 2240622694, 2261345691, 2282068688, 2305122312, 2328175936] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem sm103_2351229560 : mesh (directOK 103 101 10611195511) 3296438590 2351229560 [2374283184, 2397336808, 2420390432, 2443444056, 2469168914, 2494893772, 2520618630, 2546343488, 2572068346, 2597793204, 2623518062, 2652235325, 2680952588, 2709669851, 2738387114, 2767104377, 2795821640, 2824538903, 2856522194, 2888505485, 2920488776, 2952472067, 2984455358, 3016438649, 3048421940, 3083852890, 3119283840, 3154714790, 3190145740, 3225576690, 3261007640] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem sm103_3296438590 : mesh (directOK 103 101 10611195511) 4860631555 3296438590 [3331869540, 3371236464, 3410603388, 3449970312, 3489337236, 3528704160, 3568071084, 3607438008, 3646804932, 3686171856, 3725538780, 3769356636, 3813174492, 3856992348, 3900810204, 3944628060, 3988445916, 4032263772, 4076081628, 4119899484, 4163717340, 4207535196, 4256178983, 4304822770, 4353466557, 4408391429, 4470654470, 4540378449, 4610102428, 4690400006, 4770697584] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem sm103_4860631555 : mesh (directOK 103 101 10611195511) 5000000000 4860631555 [4950565526] = true := by decide +kernel


end PCMom
end SphMS

namespace SphMS
namespace PCMom

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem sm104_0 : mesh (directOK 104 102 10612507904) 699488749 0 [22882403, 45764806, 68647209, 91529612, 114412015, 137294418, 160176821, 185507908, 210838995, 236170082, 261501169, 286832256, 312163343, 335878755, 359594167, 383309579, 407024991, 429008806, 450992621, 472976436, 493482191, 513987946, 534493701, 553753045, 573012389, 592271733, 611531077, 629369643, 647208209, 665046775, 682885341] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem sm104_699488749 : mesh (directOK 104 102 10612507904) 1162767827 699488749 [716092157, 732695565, 749298973, 765902381, 781339458, 796776535, 812213612, 827650689, 843087766, 857597425, 872107084, 886616743, 901126402, 915636061, 930145720, 944655379, 958287407, 971919435, 985551463, 999183491, 1012815519, 1026447547, 1040079575, 1053711603, 1067343631, 1080975659, 1094607687, 1108239715, 1121871743, 1135503771, 1149135799] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem sm104_1162767827 : mesh (directOK 104 102 10612507904) 1598992723 1162767827 [1176399855, 1190031883, 1203663911, 1217295939, 1230927967, 1244559995, 1258192023, 1271824051, 1285456079, 1299088107, 1312720135, 1326352163, 1339984191, 1353616219, 1367248247, 1380880275, 1394512303, 1408144331, 1421776359, 1435408387, 1449040415, 1462672443, 1476304471, 1489936499, 1503568527, 1517200555, 1530832583, 1544464611, 1558096639, 1571728667, 1585360695] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem sm104_1598992723 : mesh (directOK 104 102 10612507904) 2141758176 1598992723 [1612624751, 1626256779, 1641420815, 1656584851, 1671748887, 1686912923, 1702076959, 1717240995, 1732405031, 1747569067, 1762733103, 1777897139, 1794710562, 1811523985, 1828337408, 1845150831, 1861964254, 1878777677, 1895591100, 1912404523, 1929217946, 1947959629, 1966701312, 1985442995, 2004184678, 2022926361, 2041668044, 2060409727, 2079151410, 2100020332, 2120889254] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem sm104_2141758176 : mesh (directOK 104 102 10612507904) 2988702794 2141758176 [2162627098, 2183496020, 2204364942, 2225233864, 2248329611, 2271425358, 2294521105, 2317616852, 2340712599, 2363808346, 2386904093, 2412563488, 2438222883, 2463882278, 2489541673, 2515201068, 2540860463, 2566519858, 2595077296, 2623634734, 2652192172, 2680749610, 2709307048, 2737864486, 2766421924, 2798176334, 2829930744, 2861685154, 2893439564, 2925193974, 2956948384] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem sm104_2988702794 : mesh (directOK 104 102 10612507904) 4281868326 2988702794 [3023858715, 3059014636, 3094170557, 3129326478, 3164482399, 3199638320, 3234794241, 3269950162, 3309046856, 3348143550, 3387240244, 3426336938, 3465433632, 3504530326, 3543627020, 3582723714, 3621820408, 3660917102, 3704553055, 3748189008, 3791824961, 3835460914, 3879096867, 3922732820, 3966368773, 4010004726, 4053640679, 4097276632, 4140912585, 4184548538, 4233208432] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem sm104_4281868326 : mesh (directOK 104 102 10612507904) 5000000000 4281868326 [4330528220, 4379188114, 4436588010, 4502469937, 4575946086, 4649422235, 4733700965, 4817979695, 4902258425, 4986537155] = true := by decide +kernel


end PCMom
end SphMS

namespace SphMS
namespace PCMom

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem sm105_0 : mesh (directOK 105 103 10613807899) 783760646 0 [27677982, 55355964, 83033946, 110711928, 138389910, 166067892, 193745874, 221423856, 249101838, 276779820, 304457802, 332135784, 359813766, 387491748, 415169730, 440438512, 465707294, 490976076, 514337465, 537698854, 561060243, 582876932, 604693621, 626510310, 646936311, 667362312, 687788313, 708214314, 727100897, 745987480, 764874063] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem sm105_783760646 : mesh (directOK 105 103 10613807899) 1298031869 783760646 [801483572, 819206498, 836929424, 854652350, 872375276, 888923275, 905471274, 922019273, 938567272, 955115271, 971663270, 988211269, 1003702299, 1019193329, 1034684359, 1050175389, 1065666419, 1081157449, 1096648479, 1112139509, 1127630539, 1143121569, 1158612599, 1174103629, 1189594659, 1205085689, 1220576719, 1236067749, 1251558779, 1267049809, 1282540839] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem sm105_1298031869 : mesh (directOK 105 103 10613807899) 1804235661 1298031869 [1313522899, 1329013929, 1344504959, 1359995989, 1375487019, 1390978049, 1406469079, 1421960109, 1437451139, 1452942169, 1468433199, 1483924229, 1499415259, 1514906289, 1530397319, 1545888349, 1561379379, 1576870409, 1592361439, 1607852469, 1623343499, 1638834529, 1654325559, 1669816589, 1685307619, 1700798649, 1718038151, 1735277653, 1752517155, 1769756657, 1786996159] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem sm105_1804235661 : mesh (directOK 105 103 10613807899) 2490631844 1804235661 [1821475163, 1838714665, 1855954167, 1873193669, 1892362573, 1911531477, 1930700381, 1949869285, 1969038189, 1988207093, 2007375997, 2026544901, 2045713805, 2067150828, 2088587851, 2110024874, 2131461897, 2152898920, 2174335943, 2195772966, 2217209989, 2241134910, 2265059831, 2288984752, 2312909673, 2336834594, 2360759515, 2384684436, 2411171288, 2437658140, 2464144992] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem sm105_2490631844 : mesh (directOK 105 103 10613807899) 3570448966 2490631844 [2517118696, 2543605548, 2570092400, 2599484366, 2628876332, 2658268298, 2687660264, 2717052230, 2746444196, 2775836162, 2808432591, 2841029020, 2873625449, 2906221878, 2938818307, 2971414736, 3004011165, 3036607594, 3073063798, 3109520002, 3145976206, 3182432410, 3218888614, 3255344818, 3291801022, 3328257226, 3368622516, 3408987806, 3449353096, 3489718386, 3530083676] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem sm105_3570448966 : mesh (directOK 105 103 10613807899) 5000000000 3570448966 [3610814256, 3651179546, 3691544836, 3731910126, 3776650899, 3821391672, 3866132445, 3910873218, 3955613991, 4000354764, 4045095537, 4089836310, 4134577083, 4179317856, 4224058629, 4273668267, 4323277905, 4372887543, 4430542352, 4496419018, 4569922426, 4643425834, 4727939634, 4812453434, 4896967234, 4981481034] = true := by decide +kernel


end PCMom
end SphMS

namespace SphMS
namespace PCMom

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem sm106_0 : mesh (directOK 106 104 10615095729) 867981668 0 [32452533, 64905066, 97357599, 129810132, 162262665, 194715198, 227167731, 259620264, 292072797, 324525330, 356977863, 387238240, 417498617, 447758994, 475482165, 503205336, 530928507, 556450166, 581971825, 607493484, 631179051, 654864618, 678550185, 700641221, 722732257, 744823293, 766914329, 787392443, 807870557, 828348671, 848826785] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem sm106_867981668 : mesh (directOK 106 104 10615095729) 1424481221 867981668 [887136551, 906291434, 925446317, 944601200, 963756083, 981578209, 999400335, 1017222461, 1035044587, 1052866713, 1070688839, 1088510965, 1106333091, 1124155217, 1140839995, 1157524773, 1174209551, 1190894329, 1207579107, 1224263885, 1240948663, 1257633441, 1274318219, 1291002997, 1307687775, 1324372553, 1341057331, 1357742109, 1374426887, 1391111665, 1407796443] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem sm106_1424481221 : mesh (directOK 106 104 10615095729) 1996888737 1424481221 [1441165999, 1457850777, 1474535555, 1491220333, 1507905111, 1524589889, 1541274667, 1557959445, 1574644223, 1591329001, 1608013779, 1624698557, 1641383335, 1658068113, 1674752891, 1691437669, 1708122447, 1726715601, 1745308755, 1763901909, 1782495063, 1801088217, 1819681371, 1838274525, 1856867679, 1875460833, 1894053987, 1914620937, 1935187887, 1955754837, 1976321787] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem sm106_1996888737 : mesh (directOK 106 104 10615095729) 2824935548 1996888737 [2017455687, 2038022637, 2058589587, 2079156537, 2102081782, 2125007027, 2147932272, 2170857517, 2193782762, 2216708007, 2239633252, 2262558497, 2288079085, 2313599673, 2339120261, 2364640849, 2390161437, 2415682025, 2441202613, 2466723201, 2495305322, 2523887443, 2552469564, 2581051685, 2609633806, 2638215927, 2666798048, 2698425548, 2730053048, 2761680548, 2793308048] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem sm106_2824935548 : mesh (directOK 106 104 10615095729) 4077754059 2824935548 [2856563048, 2888190548, 2919818048, 2955212407, 2990606766, 3026001125, 3061395484, 3096789843, 3132184202, 3167578561, 3202972920, 3242254315, 3281535710, 3320817105, 3360098500, 3399379895, 3438661290, 3477942685, 3517224080, 3556505475, 3595786870, 3639602069, 3683417268, 3727232467, 3771047666, 3814862865, 3858678064, 3902493263, 3946308462, 3990123661, 4033938860] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem sm106_4077754059 : mesh (directOK 106 104 10615095729) 5000000000 4077754059 [4121569258, 4170047173, 4218525088, 4267003003, 4315480918, 4363958833, 4420610479, 4485668453, 4558616242, 4631564031, 4715727386, 4799890741, 4893409865, 4986928989] = true := by decide +kernel


end PCMom
end SphMS

namespace SphMS
namespace PCMom

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem sm107_0 : mesh (directOK 107 105 10616371620) 946312203 0 [37191246, 74382492, 111573738, 148764984, 185956230, 223147476, 260338722, 297529968, 334721214, 369151445, 403581676, 438011907, 469301656, 500591405, 529995306, 559399207, 588803108, 615810579, 642818050, 669825521, 694772033, 719718545, 744665057, 768032441, 791399825, 814767209, 838134593, 859770115, 881405637, 903041159, 924676681] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem sm107_946312203 : mesh (directOK 107 105 10616371620) 1556666997 946312203 [966443045, 986573887, 1006704729, 1026835571, 1046966413, 1067097255, 1087228097, 1106005653, 1124783209, 1143560765, 1162338321, 1181115877, 1199893433, 1218670989, 1237448545, 1256226101, 1275003657, 1293781213, 1312558769, 1331336325, 1350113881, 1368891437, 1387668993, 1406446549, 1425224105, 1444001661, 1462779217, 1481556773, 1500334329, 1519111885, 1537889441] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem sm107_1556666997 : mesh (directOK 107 105 10616371620) 2214667623 1556666997 [1575444553, 1594222109, 1612999665, 1631777221, 1650554777, 1669332333, 1688109889, 1706887445, 1725665001, 1744442557, 1763220113, 1781997669, 1800775225, 1819552781, 1840444942, 1861337103, 1882229264, 1903121425, 1924013586, 1944905747, 1965797908, 1986690069, 2007582230, 2028474391, 2051748545, 2075022699, 2098296853, 2121571007, 2144845161, 2168119315, 2191393469] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem sm107_2214667623 : mesh (directOK 107 105 10616371620) 3193533871 2214667623 [2240406819, 2266146015, 2291885211, 2317624407, 2343363603, 2369102799, 2394841995, 2420581191, 2449277390, 2477973589, 2506669788, 2535365987, 2564062186, 2592758385, 2621454584, 2650150783, 2682246523, 2714342263, 2746438003, 2778533743, 2810629483, 2842725223, 2874820963, 2906916703, 2942743849, 2978570995, 3014398141, 3050225287, 3086052433, 3121879579, 3157706725] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem sm107_3193533871 : mesh (directOK 107 105 10616371620) 4717946034 3193533871 [3233235184, 3272936497, 3312637810, 3352339123, 3392040436, 3431741749, 3471443062, 3511144375, 3550845688, 3590547001, 3634749550, 3678952099, 3723154648, 3767357197, 3811559746, 3855762295, 3899964844, 3944167393, 3988369942, 4032572491, 4076775040, 4120977589, 4165180138, 4214601839, 4264023540, 4313445241, 4362866942, 4420202261, 4485854170, 4559401641, 4632949112] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem sm107_4717946034 : mesh (directOK 107 105 10616371620) 5000000000 4717946034 [4802942956, 4897349443, 4991755930] = true := by decide +kernel


end PCMom
end SphMS

namespace SphMS
namespace PCMom

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem sm108_0 : mesh (directOK 108 106 10617635793) 1016501360 0 [41876737, 83753474, 125630211, 167506948, 209383685, 251260422, 293137159, 332453282, 371769405, 408719109, 445668813, 479917675, 514166537, 546206578, 578246619, 610286660, 639458689, 668630718, 697802747, 724684784, 751566821, 778448858, 803547195, 828645532, 853743869, 878842206, 902055424, 925268642, 948481860, 971695078, 994908296] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem sm108_1016501360 : mesh (directOK 108 106 10617635793) 1672336846 1016501360 [1038094424, 1059687488, 1081280552, 1102873616, 1124466680, 1146059744, 1166301171, 1186542598, 1206784025, 1227025452, 1247266879, 1267508306, 1287749733, 1307991160, 1328232587, 1348474014, 1368715441, 1388956868, 1409198295, 1429439722, 1449681149, 1469922576, 1490164003, 1510405430, 1530646857, 1550888284, 1571129711, 1591371138, 1611612565, 1631853992, 1652095419] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem sm108_1672336846 : mesh (directOK 108 106 10617635793) 2411763372 1672336846 [1692578273, 1712819700, 1733061127, 1753302554, 1773543981, 1793785408, 1814026835, 1834268262, 1854509689, 1874751116, 1897336713, 1919922310, 1942507907, 1965093504, 1987679101, 2010264698, 2032850295, 2055435892, 2078021489, 2100607086, 2125783412, 2150959738, 2176136064, 2201312390, 2226488716, 2251665042, 2276841368, 2302017694, 2327194020, 2355383804, 2383573588] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem sm108_2411763372 : mesh (directOK 108 106 10617635793) 3519109836 2411763372 [2439953156, 2468142940, 2496332724, 2524522508, 2552712292, 2584099743, 2615487194, 2646874645, 2678262096, 2709649547, 2741036998, 2772424449, 2803811900, 2838814297, 2873816694, 2908819091, 2943821488, 2978823885, 3013826282, 3048828679, 3083831076, 3122637226, 3161443376, 3200249526, 3239055676, 3277861826, 3316667976, 3355474126, 3394280276, 3433086426, 3476098131] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem sm108_3519109836 : mesh (directOK 108 106 10617635793) 5000000000 3519109836 [3562121541, 3605133246, 3648144951, 3691156656, 3734168361, 3777180066, 3820191771, 3863203476, 3906215181, 3949226886, 3996970248, 4044713610, 4092456972, 4140200334, 4187943696, 4235687058, 4283430420, 4331173782, 4385254297, 4446971896, 4516741183, 4593941937, 4671142691, 4760009760, 4848876829, 4937743898] = true := by decide +kernel


end PCMom
end SphMS

namespace SphMS
namespace PCMom

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem sm109_0 : mesh (directOK 109 107 10618888463) 1082775675 0 [46556375, 93112750, 139669125, 186225500, 232781875, 279338250, 322809321, 366280392, 406816788, 447353184, 484702980, 522052776, 556807898, 591563020, 624073703, 656584386, 687116595, 717648804, 748181013, 776370392, 804559771, 832749150, 859024894, 885300638, 911576382, 937852126, 962276236, 986700346, 1011124456, 1035548566, 1059972676] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem sm109_1082775675 : mesh (directOK 109 107 10618888463) 1777705363 1082775675 [1105578674, 1128381673, 1151184672, 1173987671, 1196790670, 1219593669, 1242396668, 1265199667, 1286554071, 1307908475, 1329262879, 1350617283, 1371971687, 1393326091, 1414680495, 1436034899, 1457389303, 1478743707, 1500098111, 1521452515, 1542806919, 1564161323, 1585515727, 1606870131, 1628224535, 1649578939, 1670933343, 1692287747, 1713642151, 1734996555, 1756350959] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem sm109_1777705363 : mesh (directOK 109 107 10618888463) 2595658412 1777705363 [1799059767, 1820414171, 1841768575, 1863122979, 1884477383, 1908260836, 1932044289, 1955827742, 1979611195, 2003394648, 2027178101, 2050961554, 2074745007, 2098528460, 2122311913, 2148711012, 2175110111, 2201509210, 2227908309, 2254307408, 2280706507, 2307105606, 2333504705, 2359903804, 2389373130, 2418842456, 2448311782, 2477781108, 2507250434, 2536719760, 2566189086] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem sm109_2595658412 : mesh (directOK 109 107 10618888463) 3816721021 2595658412 [2628391902, 2661125392, 2693858882, 2726592372, 2759325862, 2792059352, 2824792842, 2857526332, 2893900823, 2930275314, 2966649805, 3003024296, 3039398787, 3075773278, 3112147769, 3148522260, 3184896751, 3225542769, 3266188787, 3306834805, 3347480823, 3388126841, 3428772859, 3469418877, 3510064895, 3550710913, 3591356931, 3636429749, 3681502567, 3726575385, 3771648203] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem sm109_3816721021 : mesh (directOK 109 107 10618888463) 5000000000 3816721021 [3861793839, 3906866657, 3951939475, 3997012293, 4042085111, 4087157929, 4132230747, 4177303565, 4227617847, 4277932129, 4328246411, 4378560693, 4438276395, 4507017592, 4583739584, 4660461576, 4749187854, 4837914132, 4926640410] = true := by decide +kernel


end PCMom
end SphMS

namespace SphMS
namespace PCMom

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem sm110_0 : mesh (directOK 110 108 10620129839) 1143357538 0 [50000000, 100000000, 150000000, 200000000, 250000000, 300000000, 346291208, 392582416, 435342924, 478103432, 517342801, 556582170, 593062046, 629541922, 663493255, 697444588, 729357328, 761270068, 793182808, 822593106, 852003404, 881413702, 908903107, 936392512, 963881917, 991371322, 1016962546, 1042553770, 1068144994, 1093736218, 1119327442] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem sm110_1143357538 : mesh (directOK 110 108 10620129839) 1881964564 1143357538 [1167387634, 1191417730, 1215447826, 1239477922, 1263508018, 1287538114, 1311568210, 1335598306, 1359628402, 1383658498, 1407688594, 1430273164, 1452857734, 1475442304, 1498026874, 1520611444, 1543196014, 1565780584, 1588365154, 1610949724, 1633534294, 1656118864, 1678703434, 1701288004, 1723872574, 1746457144, 1769041714, 1791626284, 1814210854, 1836795424, 1859379994] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem sm110_1881964564 : mesh (directOK 110 108 10620129839) 2787892355 1881964564 [1904549134, 1929584889, 1954620644, 1979656399, 2004692154, 2029727909, 2054763664, 2079799419, 2104835174, 2129870929, 2154906684, 2182612751, 2210318818, 2238024885, 2265730952, 2293437019, 2321143086, 2348849153, 2376555220, 2404261287, 2435117986, 2465974685, 2496831384, 2527688083, 2558544782, 2589401481, 2620258180, 2651114879, 2685309248, 2719503617, 2753697986] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem sm110_2787892355 : mesh (directOK 110 108 10620129839) 4102030492 2787892355 [2822086724, 2856281093, 2890475462, 2924669831, 2962524902, 3000379973, 3038235044, 3076090115, 3113945186, 3151800257, 3189655328, 3227510399, 3265365470, 3307441032, 3349516594, 3391592156, 3433667718, 3475743280, 3517818842, 3559894404, 3601969966, 3644045528, 3686121090, 3728196652, 3774925882, 3821655112, 3868384342, 3915113572, 3961842802, 4008572032, 4055301262] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem sm110_4102030492 : mesh (directOK 110 108 10620129839) 5000000000 4102030492 [4148759722, 4195488952, 4242218182, 4288947412, 4341020426, 4398664982, 4463661700, 4536548634, 4609435568, 4694174267, 4778912966, 4874935425, 4970957884] = true := by decide +kernel


end PCMom
end SphMS

namespace SphMS
namespace PCMom

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem sm111_0 : mesh (directOK 111 109 10621360124) 1207532031 0 [55842185, 111684370, 167526555, 223368740, 279210925, 329840628, 380470331, 427019713, 473569095, 515956159, 558343223, 597515916, 636688609, 672986227, 709283845, 743305813, 777327781, 811349749, 842557312, 873764875, 904972438, 934097455, 963222472, 992347489, 1021472506, 1048527499, 1075582492, 1102637485, 1129692478, 1156747471, 1182139751] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem sm111_1207532031 : mesh (directOK 111 109 10621360124) 2020084991 1207532031 [1232924311, 1258316591, 1283708871, 1309101151, 1334493431, 1359885711, 1385277991, 1410670271, 1436062551, 1461454831, 1486847111, 1512239391, 1537631671, 1563023951, 1588416231, 1613808511, 1639200791, 1664593071, 1689985351, 1715377631, 1740769911, 1766162191, 1791554471, 1816946751, 1842339031, 1867731311, 1893123591, 1918515871, 1943908151, 1969300431, 1994692711] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem sm111_2020084991 : mesh (directOK 111 109 10621360124) 3010904601 2020084991 [2045477271, 2070869551, 2096261831, 2121654111, 2149892587, 2178131063, 2206369539, 2234608015, 2262846491, 2291084967, 2319323443, 2347561919, 2375800395, 2407074437, 2438348479, 2469622521, 2500896563, 2532170605, 2563444647, 2594718689, 2625992731, 2657266773, 2692221027, 2727175281, 2762129535, 2797083789, 2832038043, 2866992297, 2901946551, 2936900805, 2971855059] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem sm111_3010904601 : mesh (directOK 111 109 10621360124) 4438959782 3010904601 [3049954143, 3089003685, 3128053227, 3167102769, 3206152311, 3245201853, 3284251395, 3323300937, 3366522383, 3409743829, 3452965275, 3496186721, 3539408167, 3582629613, 3625851059, 3669072505, 3712293951, 3755515397, 3798736843, 3841958289, 3890022458, 3938086627, 3986150796, 4034214965, 4082279134, 4130343303, 4178407472, 4226471641, 4274535810, 4322599979, 4376918376] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem sm111_4438959782 : mesh (directOK 111 109 10621360124) 5000000000 4438959782 [4509289648, 4587388601, 4665487554, 4755955871, 4846424188, 4936892505] = true := by decide +kernel


end PCMom
end SphMS

namespace SphMS
namespace PCMom

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem sm112_0 : mesh (directOK 112 110 10622579515) 1265615547 0 [60419135, 120838270, 181257405, 241676540, 297622037, 353567534, 404561403, 455555272, 501653430, 547751588, 590061246, 632370904, 671353802, 710336700, 746715825, 783094950, 817272953, 851450956, 885628959, 917215545, 948802131, 980388717, 1010011776, 1039634835, 1069257894, 1098880953, 1126670052, 1154459151, 1182248250, 1210037349, 1237826448] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem sm112_1265615547 : mesh (directOK 112 110 10622579515) 2101469883 1265615547 [1291735995, 1317856443, 1343976891, 1370097339, 1396217787, 1422338235, 1448458683, 1474579131, 1500699579, 1526820027, 1552940475, 1579060923, 1605181371, 1631301819, 1657422267, 1683542715, 1709663163, 1735783611, 1761904059, 1788024507, 1814144955, 1840265403, 1866385851, 1892506299, 1918626747, 1944747195, 1970867643, 1996988091, 2023108539, 2049228987, 2075349435] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem sm112_2101469883 : mesh (directOK 112 110 10622579515) 3164048531 2101469883 [2130395647, 2159321411, 2188247175, 2217172939, 2246098703, 2275024467, 2303950231, 2332875995, 2361801759, 2390727523, 2422960230, 2455192937, 2487425644, 2519658351, 2551891058, 2584123765, 2616356472, 2648589179, 2680821886, 2716737107, 2752652328, 2788567549, 2824482770, 2860397991, 2896313212, 2932228433, 2968143654, 3004058875, 3044056289, 3084053703, 3124051117] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem sm112_3164048531 : mesh (directOK 112 110 10622579515) 4771896231 3164048531 [3204045945, 3244043359, 3284040773, 3324038187, 3364035601, 3404033015, 3448547744, 3493062473, 3537577202, 3582091931, 3626606660, 3671121389, 3715636118, 3760150847, 3804665576, 3849180305, 3893695034, 3938209763, 3982724492, 4032176029, 4081627566, 4131079103, 4180530640, 4229982177, 4279433714, 4328885251, 4384727756, 4448408506, 4520405799, 4600064170, 4679722541] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem sm112_4771896231 : mesh (directOK 112 110 10622579515) 5000000000 4771896231 [4864069921, 4956243611] = true := by decide +kernel


end PCMom
end SphMS

namespace SphMS
namespace PCMom

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem sm113_0 : mesh (directOK 113 111 10623788205) 1321147937 0 [64987097, 129974194, 194961291, 259948388, 318468545, 376988702, 430023544, 483058386, 530819891, 578581396, 622241917, 665902438, 706150529, 746398620, 783940991, 821483362, 856768458, 892053554, 927338650, 959990513, 992642376, 1025294239, 1055985053, 1086675867, 1117366681, 1148057495, 1176905902, 1205754309, 1234602716, 1263451123, 1292299530] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem sm113_1321147937 : mesh (directOK 113 111 10623788205) 2195917833 1321147937 [1349996344, 1377085053, 1404173762, 1431262471, 1458351180, 1485439889, 1512528598, 1539617307, 1566706016, 1593794725, 1620883434, 1647972143, 1675060852, 1702149561, 1729238270, 1756326979, 1783415688, 1810504397, 1837593106, 1864681815, 1891770524, 1918859233, 1945947942, 1973036651, 2000125360, 2027214069, 2054302778, 2081391487, 2108480196, 2135568905, 2165743369] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem sm113_2195917833 : mesh (directOK 113 111 10623788205) 3323061640 2195917833 [2226092297, 2256266761, 2286441225, 2316615689, 2346790153, 2376964617, 2407139081, 2437313545, 2470857933, 2504402321, 2537946709, 2571491097, 2605035485, 2638579873, 2672124261, 2705668649, 2739213037, 2776501142, 2813789247, 2851077352, 2888365457, 2925653562, 2962941667, 3000229772, 3037517877, 3074805982, 3116181925, 3157557868, 3198933811, 3240309754, 3281685697] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem sm113_3323061640 : mesh (directOK 113 111 10623788205) 5000000000 3323061640 [3364437583, 3405813526, 3447189469, 3488565412, 3534347649, 3580129886, 3625912123, 3671694360, 3717476597, 3763258834, 3809041071, 3854823308, 3900605545, 3946387782, 3992170019, 4037952256, 4083734493, 4134378158, 4185021823, 4235665488, 4286309153, 4336952818, 4394365813, 4459842357, 4533681475, 4607520593, 4693973395, 4780426197, 4878806726, 4977187255] = true := by decide +kernel


end PCMom
end SphMS

namespace SphMS
namespace PCMom

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem sm114_0 : mesh (directOK 114 112 10624986382) 1376147135 0 [69524933, 139049866, 208574799, 273533078, 338491357, 396579208, 454667059, 506605100, 558543141, 605676123, 652809105, 695950646, 739092187, 779116497, 819140807, 856597769, 894054731, 931511693, 965991653, 1000471613, 1034951573, 1067262490, 1099573407, 1131884324, 1164195241, 1194474083, 1224752925, 1255031767, 1285310609, 1315589451, 1345868293] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem sm114_1376147135 : mesh (directOK 114 112 10624986382) 2295937923 1376147135 [1404513923, 1432880711, 1461247499, 1489614287, 1517981075, 1546347863, 1574714651, 1603081439, 1631448227, 1659815015, 1688181803, 1716548591, 1744915379, 1773282167, 1801648955, 1830015743, 1858382531, 1886749319, 1915116107, 1943482895, 1971849683, 2000216471, 2028583259, 2056950047, 2085316835, 2113683623, 2142050411, 2170417199, 2201797380, 2233177561, 2264557742] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem sm114_2295937923 : mesh (directOK 114 112 10624986382) 3485278040 2295937923 [2327318104, 2358698285, 2390078466, 2421458647, 2452838828, 2484219009, 2519038771, 2553858533, 2588678295, 2623498057, 2658317819, 2693137581, 2727957343, 2762777105, 2797596867, 2836193109, 2874789351, 2913385593, 2951981835, 2990578077, 3029174319, 3067770561, 3106366803, 3144963045, 3183559287, 3226661966, 3269764645, 3312867324, 3355970003, 3399072682, 3442175361] = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem sm114_3485278040 : mesh (directOK 114 112 10624986382) 5000000000 3485278040 [3528380719, 3571483398, 3614586077, 3657688756, 3700791435, 3748827348, 3796863261, 3844899174, 3892935087, 3940971000, 3989006913, 4037042826, 4085078739, 4133114652, 4181150565, 4229186478, 4277222391, 4330494103, 4383765815, 4446784428, 4519120993, 4599576672, 4680032351, 4773489083, 4866945815, 4960402547] = true := by decide +kernel


end PCMom
end SphMS

namespace SphMS
namespace PCMom

theorem cov_sm100 : Covers (fun i j => directOK 100 98 10607181496 i j = true) 0 5000000000 :=
  (connect (connect (connect (connect (connect (connect (connect (connect (connect (connect (connect (connect (patch sm100_0)
    (patch sm100_133946929))
    (patch sm100_361467603))
    (patch sm100_583035007))
    (patch sm100_759327439))
    (patch sm100_912353421))
    (patch sm100_1062677261))
    (patch sm100_1214990749))
    (patch sm100_1396697797))
    (patch sm100_1640556808))
    (patch sm100_2009765510))
    (patch sm100_2628001018))
    (patch sm100_3664041620))

theorem cov_sm101 : Covers (fun i j => directOK 101 99 10608532557 i j = true) 0 5000000000 :=
  (connect (connect (connect (connect (connect (connect (connect (connect (connect (patch sm101_0)
    (patch sm101_327915444))
    (patch sm101_657641847))
    (patch sm101_905294400))
    (patch sm101_1125597088))
    (patch sm101_1351019352))
    (patch sm101_1636391791))
    (patch sm101_2053694474))
    (patch sm101_2739879590))
    (patch sm101_3859797368))

theorem cov_sm102 : Covers (fun i j => directOK 102 100 10609870477 i j = true) 0 5000000000 :=
  (connect (connect (connect (connect (connect (connect (connect (connect (patch sm102_0)
    (patch sm102_482085286))
    (patch sm102_852595290))
    (patch sm102_1150617354))
    (patch sm102_1448845584))
    (patch sm102_1826461597))
    (patch sm102_2400399765))
    (patch sm102_3351509229))
    (patch sm102_4955353473))

theorem cov_sm103 : Covers (fun i j => directOK 103 101 10611195511 i j = true) 0 5000000000 :=
  (connect (connect (connect (connect (connect (connect (connect (patch sm103_0)
    (patch sm103_597159858))
    (patch sm103_1012012402))
    (patch sm103_1367267320))
    (patch sm103_1766493501))
    (patch sm103_2351229560))
    (patch sm103_3296438590))
    (patch sm103_4860631555))

theorem cov_sm104 : Covers (fun i j => directOK 104 102 10612507904 i j = true) 0 5000000000 :=
  (connect (connect (connect (connect (connect (connect (patch sm104_0)
    (patch sm104_699488749))
    (patch sm104_1162767827))
    (patch sm104_1598992723))
    (patch sm104_2141758176))
    (patch sm104_2988702794))
    (patch sm104_4281868326))

theorem cov_sm105 : Covers (fun i j => directOK 105 103 10613807899 i j = true) 0 5000000000 :=
  (connect (connect (connect (connect (connect (patch sm105_0)
    (patch sm105_783760646))
    (patch sm105_1298031869))
    (patch sm105_1804235661))
    (patch sm105_2490631844))
    (patch sm105_3570448966))

theorem cov_sm106 : Covers (fun i j => directOK 106 104 10615095729 i j = true) 0 5000000000 :=
  (connect (connect (connect (connect (connect (patch sm106_0)
    (patch sm106_867981668))
    (patch sm106_1424481221))
    (patch sm106_1996888737))
    (patch sm106_2824935548))
    (patch sm106_4077754059))

theorem cov_sm107 : Covers (fun i j => directOK 107 105 10616371620 i j = true) 0 5000000000 :=
  (connect (connect (connect (connect (connect (patch sm107_0)
    (patch sm107_946312203))
    (patch sm107_1556666997))
    (patch sm107_2214667623))
    (patch sm107_3193533871))
    (patch sm107_4717946034))

theorem cov_sm108 : Covers (fun i j => directOK 108 106 10617635793 i j = true) 0 5000000000 :=
  (connect (connect (connect (connect (patch sm108_0)
    (patch sm108_1016501360))
    (patch sm108_1672336846))
    (patch sm108_2411763372))
    (patch sm108_3519109836))

theorem cov_sm109 : Covers (fun i j => directOK 109 107 10618888463 i j = true) 0 5000000000 :=
  (connect (connect (connect (connect (patch sm109_0)
    (patch sm109_1082775675))
    (patch sm109_1777705363))
    (patch sm109_2595658412))
    (patch sm109_3816721021))

theorem cov_sm110 : Covers (fun i j => directOK 110 108 10620129839 i j = true) 0 5000000000 :=
  (connect (connect (connect (connect (patch sm110_0)
    (patch sm110_1143357538))
    (patch sm110_1881964564))
    (patch sm110_2787892355))
    (patch sm110_4102030492))

theorem cov_sm111 : Covers (fun i j => directOK 111 109 10621360124 i j = true) 0 5000000000 :=
  (connect (connect (connect (connect (patch sm111_0)
    (patch sm111_1207532031))
    (patch sm111_2020084991))
    (patch sm111_3010904601))
    (patch sm111_4438959782))

theorem cov_sm112 : Covers (fun i j => directOK 112 110 10622579515 i j = true) 0 5000000000 :=
  (connect (connect (connect (connect (patch sm112_0)
    (patch sm112_1265615547))
    (patch sm112_2101469883))
    (patch sm112_3164048531))
    (patch sm112_4771896231))

theorem cov_sm113 : Covers (fun i j => directOK 113 111 10623788205 i j = true) 0 5000000000 :=
  (connect (connect (connect (patch sm113_0)
    (patch sm113_1321147937))
    (patch sm113_2195917833))
    (patch sm113_3323061640))

theorem cov_sm114 : Covers (fun i j => directOK 114 112 10624986382 i j = true) 0 5000000000 :=
  (connect (connect (connect (patch sm114_0)
    (patch sm114_1376147135))
    (patch sm114_2295937923))
    (patch sm114_3485278040))


end PCMom
end SphMS

namespace SphMS
namespace PCMom

theorem adj100 : Scalar 100 98 :=
  viaDirect (R := 10607181496) (by decide) (by decide) (by decide)
    (by decide +kernel) cov_sm100

theorem adj101 : Scalar 101 99 :=
  viaDirect (R := 10608532557) (by decide) (by decide) (by decide)
    (by decide +kernel) cov_sm101

theorem adj102 : Scalar 102 100 :=
  viaDirect (R := 10609870477) (by decide) (by decide) (by decide)
    (by decide +kernel) cov_sm102

theorem adj103 : Scalar 103 101 :=
  viaDirect (R := 10611195511) (by decide) (by decide) (by decide)
    (by decide +kernel) cov_sm103

theorem adj104 : Scalar 104 102 :=
  viaDirect (R := 10612507904) (by decide) (by decide) (by decide)
    (by decide +kernel) cov_sm104

theorem adj105 : Scalar 105 103 :=
  viaDirect (R := 10613807899) (by decide) (by decide) (by decide)
    (by decide +kernel) cov_sm105

theorem adj106 : Scalar 106 104 :=
  viaDirect (R := 10615095729) (by decide) (by decide) (by decide)
    (by decide +kernel) cov_sm106

theorem adj107 : Scalar 107 105 :=
  viaDirect (R := 10616371620) (by decide) (by decide) (by decide)
    (by decide +kernel) cov_sm107

theorem adj108 : Scalar 108 106 :=
  viaDirect (R := 10617635793) (by decide) (by decide) (by decide)
    (by decide +kernel) cov_sm108

theorem adj109 : Scalar 109 107 :=
  viaDirect (R := 10618888463) (by decide) (by decide) (by decide)
    (by decide +kernel) cov_sm109

theorem adj110 : Scalar 110 108 :=
  viaDirect (R := 10620129839) (by decide) (by decide) (by decide)
    (by decide +kernel) cov_sm110

theorem adj111 : Scalar 111 109 :=
  viaDirect (R := 10621360124) (by decide) (by decide) (by decide)
    (by decide +kernel) cov_sm111

theorem adj112 : Scalar 112 110 :=
  viaDirect (R := 10622579515) (by decide) (by decide) (by decide)
    (by decide +kernel) cov_sm112

theorem adj113 : Scalar 113 111 :=
  viaDirect (R := 10623788205) (by decide) (by decide) (by decide)
    (by decide +kernel) cov_sm113

theorem adj114 : Scalar 114 112 :=
  viaDirect (R := 10624986382) (by decide) (by decide) (by decide)
    (by decide +kernel) cov_sm114

theorem short {b m : ℕ} (hb : 100 ≤ b) (ht : b < 115) (hm : m = b-2) :
    Scalar b m := by
  subst m
  have h : b ≤ 114 := by omega
  interval_cases b
  · exact adj100
  · exact adj101
  · exact adj102
  · exact adj103
  · exact adj104
  · exact adj105
  · exact adj106
  · exact adj107
  · exact adj108
  · exact adj109
  · exact adj110
  · exact adj111
  · exact adj112
  · exact adj113
  · exact adj114

end PCMom
end SphMS

namespace SphMS
namespace PCMom

theorem cert_eq100 {b m : ℕ} (hb : 100 ≤ b) (hu : b ≤ 204)
    (hm : m = b) : Scalar b m := by
  refine viaScalar (b₀ := 100) (B := 204) (r := 0) (a := 10000000000) (A := 10000000000)
    (q := 3431372549) (J := 6) (Z := 25696972494) (R := 10607181496)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_eq100
  constructor <;> norm_num only [D] <;> omega

theorem cert_eq205 {b m : ℕ} (hb : 205 ≤ b)
    (hm : m = b) : Scalar b m := by
  refine viaScalar (b₀ := 205) (B := 0) (r := 8) (a := 10000000000) (A := 10000000000)
    (q := 3431372549) (J := 6) (Z := 25804397869) (R := 10705093119)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_eq205
  constructor <;> norm_num only [D] <;> omega

set_option maxHeartbeats 900000 in
theorem range_eq {b m : ℕ} (hb : 100 ≤ b) (hm : m = b) :
    Scalar b m := by
  by_cases h0 : b ≤ 204
  · exact cert_eq100 (by omega) h0 hm
  exact cert_eq205 (by omega) hm

theorem cert_one100 {b m : ℕ} (hb : 100 ≤ b) (hu : b ≤ 117)
    (hm : m = b-1) : Scalar b m := by
  refine viaScalar (b₀ := 100) (B := 117) (r := 0) (a := 9900000000) (A := 9914529915)
    (q := 3431372549) (J := 6) (Z := 25894758204) (R := 10607181496)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_one100
  constructor <;> norm_num only [D] <;> omega

theorem cert_one118 {b m : ℕ} (hb : 118 ≤ b) (hu : b ≤ 140)
    (hm : m = b-1) : Scalar b m := by
  refine viaScalar (b₀ := 118) (B := 140) (r := 0) (a := 9915254237) (A := 9928571429)
    (q := 3431372549) (J := 6) (Z := 25863567114) (R := 10629677531)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_one118
  constructor <;> norm_num only [D] <;> omega

theorem cert_one141 {b m : ℕ} (hb : 141 ≤ b) (hu : b ≤ 172)
    (hm : m = b-1) : Scalar b m := by
  refine viaScalar (b₀ := 141) (B := 172) (r := 0) (a := 9929078014) (A := 9941860466)
    (q := 3431372549) (J := 6) (Z := 25842956166) (R := 10653934063)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_one141
  constructor <;> norm_num only [D] <;> omega

theorem cert_one173 {b m : ℕ} (hb : 173 ≤ b) (hu : b ≤ 223)
    (hm : m = b-1) : Scalar b m := by
  refine viaScalar (b₀ := 173) (B := 223) (r := 0) (a := 9942196531) (A := 9955156951)
    (q := 3431372549) (J := 6) (Z := 25837640119) (R := 10681862667)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_one173
  constructor <;> norm_num only [D] <;> omega

theorem cert_one224 {b m : ℕ} (hb : 224 ≤ b) (hu : b ≤ 309)
    (hm : m = b-1) : Scalar b m := by
  refine viaScalar (b₀ := 224) (B := 309) (r := 0) (a := 9955357142) (A := 9967637541)
    (q := 3431372549) (J := 6) (Z := 25856404789) (R := 10717245387)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_one224
  constructor <;> norm_num only [D] <;> omega

theorem cert_one310 {b m : ℕ} (hb : 310 ≤ b) (hu : b ≤ 439)
    (hm : m = b-1) : Scalar b m := by
  refine viaScalar (b₀ := 310) (B := 439) (r := 0) (a := 9967741935) (A := 9977220957)
    (q := 3431372549) (J := 6) (Z := 25908009162) (R := 10761911830)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_one310
  constructor <;> norm_num only [D] <;> omega

theorem cert_one440 {b m : ℕ} (hb : 440 ≤ b) (hu : b ≤ 654)
    (hm : m = b-1) : Scalar b m := by
  refine viaScalar (b₀ := 440) (B := 654) (r := 0) (a := 9977272727) (A := 9984709481)
    (q := 3070175439) (J := 6) (Z := 28791842022) (R := 10810261365)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_one440
  constructor <;> norm_num only [D] <;> omega

theorem cert_one655 {b m : ℕ} (hb : 655 ≤ b)
    (hm : m = b-1) : Scalar b m := by
  refine viaScalar (b₀ := 655) (B := 0) (r := 8) (a := 9984732824) (A := 10000000000)
    (q := 3431372549) (J := 6) (Z := 25821961318) (R := 10865454278)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_one655
  constructor <;> norm_num only [D] <;> omega

set_option maxHeartbeats 900000 in
theorem range_one {b m : ℕ} (hb : 100 ≤ b) (hm : m = b-1) :
    Scalar b m := by
  by_cases h0 : b ≤ 117
  · exact cert_one100 (by omega) h0 hm
  by_cases h1 : b ≤ 140
  · exact cert_one118 (by omega) h1 hm
  by_cases h2 : b ≤ 172
  · exact cert_one141 (by omega) h2 hm
  by_cases h3 : b ≤ 223
  · exact cert_one173 (by omega) h3 hm
  by_cases h4 : b ≤ 309
  · exact cert_one224 (by omega) h4 hm
  by_cases h5 : b ≤ 439
  · exact cert_one310 (by omega) h5 hm
  by_cases h6 : b ≤ 654
  · exact cert_one440 (by omega) h6 hm
  exact cert_one655 (by omega) hm

theorem cert_two115 {b m : ℕ} (hb : 115 ≤ b) (hu : b ≤ 118)
    (hm : m = b-2) : Scalar b m := by
  refine viaScalar (b₀ := 115) (B := 118) (r := 0) (a := 9826086956) (A := 9830508475)
    (q := 3301886792) (J := 7) (Z := 27082845229) (R := 10626174227)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_two115
  constructor <;> norm_num only [D] <;> omega

theorem cert_two119 {b m : ℕ} (hb : 119 ≤ b) (hu : b ≤ 124)
    (hm : m = b-2) : Scalar b m := by
  refine viaScalar (b₀ := 119) (B := 124) (r := 0) (a := 9831932773) (A := 9838709678)
    (q := 3301886792) (J := 7) (Z := 27068472961) (R := 10630825784)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_two119
  constructor <;> norm_num only [D] <;> omega

theorem cert_two125 {b m : ℕ} (hb : 125 ≤ b) (hu : b ≤ 133)
    (hm : m = b-2) : Scalar b m := by
  refine viaScalar (b₀ := 125) (B := 133) (r := 0) (a := 9840000000) (A := 9849624061)
    (q := 3301886792) (J := 7) (Z := 27049039471) (R := 10637521433)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_two125
  constructor <;> norm_num only [D] <;> omega

theorem cert_two134 {b m : ℕ} (hb : 134 ≤ b) (hu : b ≤ 148)
    (hm : m = b-2) : Scalar b m := by
  refine viaScalar (b₀ := 134) (B := 148) (r := 0) (a := 9850746268) (A := 9864864865)
    (q := 3301886792) (J := 7) (Z := 27024787608) (R := 10646992335)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_two134
  constructor <;> norm_num only [D] <;> omega

theorem cert_two149 {b m : ℕ} (hb : 149 ≤ b) (hu : b ≤ 173)
    (hm : m = b-2) : Scalar b m := by
  refine viaScalar (b₀ := 149) (B := 173) (r := 0) (a := 9865771812) (A := 9884393064)
    (q := 3301886792) (J := 7) (Z := 26993071975) (R := 10661462513)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_two149
  constructor <;> norm_num only [D] <;> omega

theorem cert_two174 {b m : ℕ} (hb : 174 ≤ b) (hu : b ≤ 213)
    (hm : m = b-2) : Scalar b m := by
  refine viaScalar (b₀ := 174) (B := 213) (r := 0) (a := 9885057471) (A := 9906103287)
    (q := 3301886792) (J := 7) (Z := 26956642722) (R := 10682650755)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_two174
  constructor <;> norm_num only [D] <;> omega

theorem cert_two214 {b m : ℕ} (hb : 214 ≤ b) (hu : b ≤ 269)
    (hm : m = b-2) : Scalar b m := by
  refine viaScalar (b₀ := 214) (B := 269) (r := 0) (a := 9906542056) (A := 9925650558)
    (q := 3301886792) (J := 7) (Z := 26922193809) (R := 10710982168)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_two214
  constructor <;> norm_num only [D] <;> omega

theorem cert_two270 {b m : ℕ} (hb : 270 ≤ b) (hu : b ≤ 344)
    (hm : m = b-2) : Scalar b m := by
  refine viaScalar (b₀ := 270) (B := 344) (r := 0) (a := 9925925925) (A := 9941860466)
    (q := 3301886792) (J := 7) (Z := 26904152373) (R := 10742898096)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_two270
  constructor <;> norm_num only [D] <;> omega

theorem cert_two345 {b m : ℕ} (hb : 345 ≤ b) (hu : b ≤ 449)
    (hm : m = b-2) : Scalar b m := by
  refine viaScalar (b₀ := 345) (B := 449) (r := 0) (a := 9942028985) (A := 9955456571)
    (q := 3301886792) (J := 7) (Z := 26911890952) (R := 10776657597)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_two345
  constructor <;> norm_num only [D] <;> omega

theorem cert_two450 {b m : ℕ} (hb : 450 ≤ b) (hu : b ≤ 579)
    (hm : m = b-2) : Scalar b m := by
  refine viaScalar (b₀ := 450) (B := 579) (r := 0) (a := 9955555555) (A := 9965457686)
    (q := 3301886792) (J := 7) (Z := 26940598906) (R := 10813371412)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_two450
  constructor <;> norm_num only [D] <;> omega

theorem cert_two580 {b m : ℕ} (hb : 580 ≤ b) (hu : b ≤ 749)
    (hm : m = b-2) : Scalar b m := by
  refine viaScalar (b₀ := 580) (B := 749) (r := 0) (a := 9965517241) (A := 9973297731)
    (q := 3301886792) (J := 7) (Z := 27001312858) (R := 10848554580)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_two580
  constructor <;> norm_num only [D] <;> omega

theorem cert_two750 {b m : ℕ} (hb : 750 ≤ b)
    (hm : m = b-2) : Scalar b m := by
  refine viaScalar (b₀ := 750) (B := 0) (r := 9) (a := 9973333333) (A := 10000000000)
    (q := 3301886792) (J := 7) (Z := 26823229861) (R := 10884307032)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_two750
  constructor <;> norm_num only [D] <;> omega

set_option maxHeartbeats 900000 in
theorem range_two {b m : ℕ} (hb : 115 ≤ b) (hm : m = b-2) :
    Scalar b m := by
  by_cases h0 : b ≤ 118
  · exact cert_two115 (by omega) h0 hm
  by_cases h1 : b ≤ 124
  · exact cert_two119 (by omega) h1 hm
  by_cases h2 : b ≤ 133
  · exact cert_two125 (by omega) h2 hm
  by_cases h3 : b ≤ 148
  · exact cert_two134 (by omega) h3 hm
  by_cases h4 : b ≤ 173
  · exact cert_two149 (by omega) h4 hm
  by_cases h5 : b ≤ 213
  · exact cert_two174 (by omega) h5 hm
  by_cases h6 : b ≤ 269
  · exact cert_two214 (by omega) h6 hm
  by_cases h7 : b ≤ 344
  · exact cert_two270 (by omega) h7 hm
  by_cases h8 : b ≤ 449
  · exact cert_two345 (by omega) h8 hm
  by_cases h9 : b ≤ 579
  · exact cert_two450 (by omega) h9 hm
  by_cases h10 : b ≤ 749
  · exact cert_two580 (by omega) h10 hm
  exact cert_two750 (by omega) hm

theorem cert_multiA00 {b m : ℕ} (hb : 4000 ≤ b)
    (hm : 9950000000*b ≤ m*10000000000 ∧ m*10000000000 ≤ 10000000000*b) : Scalar b m := by
  refine viaScalar (b₀ := 4000) (B := 0) (r := 9) (a := 9950000000) (A := 10000000000)
    (q := 3301886792) (J := 6) (Z := 26876601309) (R := 11120040472)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_multiA00
  constructor <;> norm_num only [D] <;> omega

theorem cert_multiA01 {b m : ℕ} (hb : 4000 ≤ b)
    (hm : 9910000000*b ≤ m*10000000000 ∧ m*10000000000 ≤ 9950000000*b) : Scalar b m := by
  refine viaScalar (b₀ := 4000) (B := 0) (r := 9) (a := 9910000000) (A := 9950000000)
    (q := 3301886792) (J := 6) (Z := 26984129473) (R := 11120040472)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_multiA01
  constructor <;> norm_num only [D] <;> omega

theorem cert_multiA1 {b m : ℕ} (hb : 4000 ≤ b)
    (hm : 9840000000*b ≤ m*10000000000 ∧ m*10000000000 ≤ 9910000000*b) : Scalar b m := by
  refine viaScalar (b₀ := 4000) (B := 0) (r := 10) (a := 9840000000) (A := 9910000000)
    (q := 3070175439) (J := 6) (Z := 29160896545) (R := 11120040472)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_multiA1
  constructor <;> norm_num only [D] <;> omega

theorem cert_multiA2 {b m : ℕ} (hb : 4000 ≤ b)
    (hm : 9790000000*b ≤ m*10000000000 ∧ m*10000000000 ≤ 9840000000*b) : Scalar b m := by
  refine viaScalar (b₀ := 4000) (B := 0) (r := 10) (a := 9790000000) (A := 9840000000)
    (q := 3070175439) (J := 6) (Z := 29308856811) (R := 11120040472)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_multiA2
  constructor <;> norm_num only [D] <;> omega

theorem cert_multiA3 {b m : ℕ} (hb : 4000 ≤ b)
    (hm : 9750000000*b ≤ m*10000000000 ∧ m*10000000000 ≤ 9790000000*b) : Scalar b m := by
  refine viaScalar (b₀ := 4000) (B := 0) (r := 10) (a := 9750000000) (A := 9790000000)
    (q := 3070175439) (J := 6) (Z := 29428317541) (R := 11120040472)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_multiA3
  constructor <;> norm_num only [D] <;> omega

theorem cert_multiA4 {b m : ℕ} (hb : 4000 ≤ b)
    (hm : 9715000000*b ≤ m*10000000000 ∧ m*10000000000 ≤ 9750000000*b) : Scalar b m := by
  refine viaScalar (b₀ := 4000) (B := 0) (r := 10) (a := 9715000000) (A := 9750000000)
    (q := 3070175439) (J := 6) (Z := 29533652940) (R := 11120040472)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_multiA4
  constructor <;> norm_num only [D] <;> omega

theorem cert_multiB0 {b m : ℕ} (hb : 4000 ≤ b)
    (hm : 9690000000*b ≤ m*10000000000 ∧ m*10000000000 ≤ 9715000000*b) : Scalar b m := by
  refine viaScalar (b₀ := 4000) (B := 0) (r := 14) (a := 9690000000) (A := 9715000000)
    (q := 2651515152) (J := 12) (Z := 34184174597) (R := 11120040472)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_multiB0
  constructor <;> norm_num only [D] <;> omega

theorem cert_multiB1 {b m : ℕ} (hb : 4000 ≤ b)
    (hm : 9670000000*b ≤ m*10000000000 ∧ m*10000000000 ≤ 9690000000*b) : Scalar b m := by
  refine viaScalar (b₀ := 4000) (B := 0) (r := 14) (a := 9670000000) (A := 9690000000)
    (q := 2651515152) (J := 12) (Z := 34254625635) (R := 11120040472)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_multiB1
  constructor <;> norm_num only [D] <;> omega

theorem cert_multiB2 {b m : ℕ} (hb : 4000 ≤ b)
    (hm : 9655000000*b ≤ m*10000000000 ∧ m*10000000000 ≤ 9670000000*b) : Scalar b m := by
  refine viaScalar (b₀ := 4000) (B := 0) (r := 14) (a := 9655000000) (A := 9670000000)
    (q := 2651515152) (J := 12) (Z := 34307655214) (R := 11120040472)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_multiB2
  constructor <;> norm_num only [D] <;> omega

theorem cert_multiB30 {b m : ℕ} (hb : 4000 ≤ b)
    (hm : 9648000000*b ≤ m*10000000000 ∧ m*10000000000 ≤ 9655000000*b) : Scalar b m := by
  refine viaScalar (b₀ := 4000) (B := 0) (r := 17) (a := 9648000000) (A := 9655000000)
    (q := 2364864865) (J := 16) (Z := 38442443745) (R := 11120040472)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_multiB30
  constructor <;> norm_num only [D] <;> omega

theorem cert_multiB31 {b m : ℕ} (hb : 4000 ≤ b)
    (hm : 9642000000*b ≤ m*10000000000 ∧ m*10000000000 ≤ 9648000000*b) : Scalar b m := by
  refine viaScalar (b₀ := 4000) (B := 0) (r := 17) (a := 9642000000) (A := 9648000000)
    (q := 2364864865) (J := 16) (Z := 38466312037) (R := 11120040472)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_multiB31
  constructor <;> norm_num only [D] <;> omega

theorem cert_multiC0 {b m : ℕ} (hb : 4000 ≤ b)
    (hm : 9632000000*b ≤ m*10000000000 ∧ m*10000000000 ≤ 9642000000*b) : Scalar b m := by
  refine viaScalar (b₀ := 4000) (B := 0) (r := 19) (a := 9632000000) (A := 9642000000)
    (q := 2215189873) (J := 20) (Z := 41086011568) (R := 11120040472)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_multiC0
  constructor <;> norm_num only [D] <;> omega

theorem cert_multiC1 {b m : ℕ} (hb : 4000 ≤ b)
    (hm : 9624000000*b ≤ m*10000000000 ∧ m*10000000000 ≤ 9632000000*b) : Scalar b m := by
  refine viaScalar (b₀ := 4000) (B := 0) (r := 19) (a := 9624000000) (A := 9632000000)
    (q := 2215189873) (J := 20) (Z := 41120107026) (R := 11120040472)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_multiC1
  constructor <;> norm_num only [D] <;> omega

theorem cert_multiC2 {b m : ℕ} (hb : 4000 ≤ b)
    (hm : 9618000000*b ≤ m*10000000000 ∧ m*10000000000 ≤ 9624000000*b) : Scalar b m := by
  refine viaScalar (b₀ := 4000) (B := 0) (r := 19) (a := 9618000000) (A := 9624000000)
    (q := 2215189873) (J := 20) (Z := 41145715834) (R := 11120040472)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_multiC2
  constructor <;> norm_num only [D] <;> omega

theorem cert_multiC3 {b m : ℕ} (hb : 4000 ≤ b)
    (hm : 9613000000*b ≤ m*10000000000 ∧ m*10000000000 ≤ 9618000000*b) : Scalar b m := by
  refine viaScalar (b₀ := 4000) (B := 0) (r := 19) (a := 9613000000) (A := 9618000000)
    (q := 2215189873) (J := 20) (Z := 41167080123) (R := 11120040472)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_multiC3
  constructor <;> norm_num only [D] <;> omega

theorem cert_multiC40 {b m : ℕ} (hb : 4000 ≤ b)
    (hm : 9611000000*b ≤ m*10000000000 ∧ m*10000000000 ≤ 9613000000*b) : Scalar b m := by
  refine viaScalar (b₀ := 4000) (B := 0) (r := 20) (a := 9611000000) (A := 9613000000)
    (q := 2187500000) (J := 20) (Z := 41693211565) (R := 11120040472)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_multiC40
  constructor <;> norm_num only [D] <;> omega

theorem cert_multiC41 {b m : ℕ} (hb : 4000 ≤ b)
    (hm : 9609000000*b ≤ m*10000000000 ∧ m*10000000000 ≤ 9611000000*b) : Scalar b m := by
  refine viaScalar (b₀ := 4000) (B := 0) (r := 20) (a := 9609000000) (A := 9611000000)
    (q := 2187500000) (J := 20) (Z := 41701875664) (R := 11120040472)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_multiC41
  constructor <;> norm_num only [D] <;> omega

theorem cert_multiD0 {b m : ℕ} (hb : 4000 ≤ b)
    (hm : 9606000000*b ≤ m*10000000000 ∧ m*10000000000 ≤ 9609000000*b) : Scalar b m := by
  refine viaScalar (b₀ := 4000) (B := 0) (r := 29) (a := 9606000000) (A := 9609000000)
    (q := 1804123711) (J := 43) (Z := 50532784605) (R := 11120040472)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_multiD0
  constructor <;> norm_num only [D] <;> omega

theorem cert_multiD1 {b m : ℕ} (hb : 4000 ≤ b)
    (hm : 9604000000*b ≤ m*10000000000 ∧ m*10000000000 ≤ 9606000000*b) : Scalar b m := by
  refine viaScalar (b₀ := 4000) (B := 0) (r := 29) (a := 9604000000) (A := 9606000000)
    (q := 1804123711) (J := 43) (Z := 50543300423) (R := 11120040472)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_multiD1
  constructor <;> norm_num only [D] <;> omega

theorem cert_multiD2 {b m : ℕ} (hb : 4000 ≤ b)
    (hm : 9602000000*b ≤ m*10000000000 ∧ m*10000000000 ≤ 9604000000*b) : Scalar b m := by
  refine viaScalar (b₀ := 4000) (B := 0) (r := 29) (a := 9602000000) (A := 9604000000)
    (q := 1804123711) (J := 43) (Z := 50553820622) (R := 11120040472)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_multiD2
  constructor <;> norm_num only [D] <;> omega

theorem cert_multiD3 {b m : ℕ} (hb : 4000 ≤ b)
    (hm : 9601000000*b ≤ m*10000000000 ∧ m*10000000000 ≤ 9602000000*b) : Scalar b m := by
  refine viaScalar (b₀ := 4000) (B := 0) (r := 29) (a := 9601000000) (A := 9602000000)
    (q := 1804123711) (J := 43) (Z := 50559082365) (R := 11120040472)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_multiD3
  constructor <;> norm_num only [D] <;> omega

theorem cert_multiD4 {b m : ℕ} (hb : 4000 ≤ b)
    (hm : 9600000000*b ≤ m*10000000000 ∧ m*10000000000 ≤ 9601000000*b) : Scalar b m := by
  refine viaScalar (b₀ := 4000) (B := 0) (r := 29) (a := 9600000000) (A := 9601000000)
    (q := 1804123711) (J := 43) (Z := 50564345203) (R := 11120040472)
    ?_ (by decide) (by decide) (by decide) hb (by omega) (by decide)
    (by decide +kernel) (by decide +kernel) cov_test_multiD4
  constructor <;> norm_num only [D] <;> omega

set_option maxHeartbeats 900000 in
theorem range_multi {b m : ℕ} (hb : 4000 ≤ b) (hm : 24*b ≤ 25*m ∧ m ≤ b) :
    Scalar b m := by
  by_cases h0 : 9950000000*b ≤ m*10000000000
  · exact cert_multiA00 (by omega) (by omega)
  by_cases h1 : 9910000000*b ≤ m*10000000000
  · exact cert_multiA01 (by omega) (by omega)
  by_cases h2 : 9840000000*b ≤ m*10000000000
  · exact cert_multiA1 (by omega) (by omega)
  by_cases h3 : 9790000000*b ≤ m*10000000000
  · exact cert_multiA2 (by omega) (by omega)
  by_cases h4 : 9750000000*b ≤ m*10000000000
  · exact cert_multiA3 (by omega) (by omega)
  by_cases h5 : 9715000000*b ≤ m*10000000000
  · exact cert_multiA4 (by omega) (by omega)
  by_cases h6 : 9690000000*b ≤ m*10000000000
  · exact cert_multiB0 (by omega) (by omega)
  by_cases h7 : 9670000000*b ≤ m*10000000000
  · exact cert_multiB1 (by omega) (by omega)
  by_cases h8 : 9655000000*b ≤ m*10000000000
  · exact cert_multiB2 (by omega) (by omega)
  by_cases h9 : 9648000000*b ≤ m*10000000000
  · exact cert_multiB30 (by omega) (by omega)
  by_cases h10 : 9642000000*b ≤ m*10000000000
  · exact cert_multiB31 (by omega) (by omega)
  by_cases h11 : 9632000000*b ≤ m*10000000000
  · exact cert_multiC0 (by omega) (by omega)
  by_cases h12 : 9624000000*b ≤ m*10000000000
  · exact cert_multiC1 (by omega) (by omega)
  by_cases h13 : 9618000000*b ≤ m*10000000000
  · exact cert_multiC2 (by omega) (by omega)
  by_cases h14 : 9613000000*b ≤ m*10000000000
  · exact cert_multiC3 (by omega) (by omega)
  by_cases h15 : 9611000000*b ≤ m*10000000000
  · exact cert_multiC40 (by omega) (by omega)
  by_cases h16 : 9609000000*b ≤ m*10000000000
  · exact cert_multiC41 (by omega) (by omega)
  by_cases h17 : 9606000000*b ≤ m*10000000000
  · exact cert_multiD0 (by omega) (by omega)
  by_cases h18 : 9604000000*b ≤ m*10000000000
  · exact cert_multiD1 (by omega) (by omega)
  by_cases h19 : 9602000000*b ≤ m*10000000000
  · exact cert_multiD2 (by omega) (by omega)
  by_cases h20 : 9601000000*b ≤ m*10000000000
  · exact cert_multiD3 (by omega) (by omega)
  exact cert_multiD4 (by omega) (by omega)


end PCMom
end SphMS

namespace SphMS
noncomputable section
open Real Finset
namespace PCMom

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {b m : ℕ}

theorem norm_bounds (m : ℕ) (u v : H) (x : ℝ) :
    ‖T m (pair u v) x‖ ≤ G m x*‖U u v‖ + G m (x+1/2)*‖V u v‖ ∧
    G m x*‖U u v‖ ≤ ‖T m (pair u v) x‖ + G m (x+1/2)*‖V u v‖ ∧
    G m (x+1/2)*‖V u v‖ ≤ ‖T m (pair u v) x‖ + G m x*‖U u v‖ := by
  rw [twoK,G,G,← norm_smul,← norm_smul]
  generalize K m x • U u v = A
  generalize K m (x+1/2) • V u v = B
  refine ⟨norm_add_le _ _,?_,?_⟩
  · simpa only [add_sub_cancel_right] using norm_sub_le (A+B) B
  · simpa only [add_sub_cancel_left] using norm_sub_le (A+B) A

theorem normalized {s : ℝ} (hs : 0 < s) (hm : Odd m) (u v : H)
    (he : s^2 = energy m (pair u v)) :
    Two m (‖U u v‖/s) (‖V u v‖/s) (fun x => ‖T m (pair u v) x‖/s) := by
  obtain ⟨h1,h2⟩ := uvBound hm u v
  rw [← he] at h1 h2
  refine ⟨by positivity,by positivity,?_,?_,fun _ => by positivity,?_,?_,?_,?_⟩
  · rw [div_pow,div_pow,← add_div,← mul_div_assoc,le_div_iff₀ (by positivity)]
    exact h2
  · rw [div_pow,div_pow,← add_div,← mul_div_assoc,div_le_iff₀ (by positivity)]
    exact h1
  · intro x k
    rw [twoK,twoK,Kper,add_right_comm x (k:ℝ),Kper]
  · intro x
    rw [← mul_div_assoc,← mul_div_assoc,← add_div]
    exact div_le_div_of_nonneg_right (norm_bounds m u v x).1 hs.le
  · intro x
    rw [← mul_div_assoc,← mul_div_assoc,← add_div]
    exact div_le_div_of_nonneg_right (norm_bounds m u v x).2.1 hs.le
  · intro x
    rw [← mul_div_assoc,← mul_div_assoc,← add_div]
    exact div_le_div_of_nonneg_right (norm_bounds m u v x).2.2 hs.le

theorem normal_sum {F : ℕ → H} {s : ℝ} (hs : 0 < s) (hmb : m ≤ b)
    (he : s^2 = energy m F) (t : ℝ) :
    samples b t (fun x => (‖T m F x‖/s)^2) = (b:ℝ)/m := by
  have h := parseval hmb F t
  unfold samples at *
  simp only [div_pow,← sum_div,h,← he,mul_div_cancel_right₀ _ (by positivity : s^2 ≠ 0)]

theorem normal_restore {F : ℕ → H} {s : ℝ} (hs : 0 < s)
    (he : s^2 = energy m F) (t : ℝ) :
    samples b t (fun x => P (‖T m F x‖/s)) * energy m F ^ (7/8:ℝ) =
      samples b t (fun x => P ‖T m F x‖) := by
  have h : energy m F ^ (7/8:ℝ) = P s := by
    rw [← he,← rpow_natCast_mul hs.le]
    norm_num [P]
  rw [h,samples,samples,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [← pmul (by positivity) hs.le,div_mul_cancel₀ _ hs.ne']

theorem vectorAll (hm : Odd m) (hmb : m ≤ b) (h : Vector b m) (t : ℝ) (u v : H) :
    samples b t (fun x => P ‖T m (pair u v) x‖) ≤
      (b:ℝ)^(3/50:ℝ) * energy m (pair u v) ^ (7/8:ℝ) := by
  have hn : 0 ≤ energy m (pair u v) := by unfold energy; positivity
  rcases hn.eq_or_lt with he|he
  · have h0 := parseval hmb (pair u v) t
    rw [← he,mul_zero,samples] at h0
    have hx := (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h0
    rw [samples,sum_eq_zero]
    · positivity
    intro i hi
    have hz := sq_eq_zero_iff.mp (hx i hi)
    rw [hz,P,zero_rpow (by norm_num : (7/4:ℝ) ≠ 0)]
  · have hs := sqrt_pos.mpr he
    have hh := sq_sqrt hn
    have hc := h _ _ _ (normalized hs hm u v hh) t (normal_sum hs hmb hh t)
    rw [← normal_restore hs hh]
    exact mul_le_mul_of_nonneg_right hc (by positivity)

theorem scalarCases
    (h : (100 ≤ b ∧ (m = b-2 ∨ m = b-1 ∨ m = b)) ∨
      (4001 ≤ b ∧ Odd b ∧ Odd m ∧ b - 2*(b/50) ≤ m ∧ m ≤ b)) :
    0 < b ∧ Scalar b m := by
  rcases h with ⟨hb,hm⟩|⟨hb,_,_,hm,ht⟩
  · refine ⟨by omega,?_⟩
    rcases hm with hm|hm|hm
    · by_cases hh : b < 115
      · exact short hb hh hm
      · exact range_two (by omega) hm
    · exact range_one hb hm
    · exact range_eq hb hm
  · exact ⟨by omega,range_multi (by omega) (by omega)⟩

theorem vectorCases
    (h : (101 ≤ b ∧ Odd b ∧ (m = b-2 ∨ m = b)) ∨
      (4001 ≤ b ∧ Odd b ∧ Odd m ∧ b - 2*(b/50) ≤ m ∧ m ≤ b)) :
    Odd m ∧ m ≤ b ∧ Vector b m := by
  rcases h with ⟨hb,ho,hm⟩|⟨hb,ho,hm,hl,hu⟩
  · rcases hm with hm|hm
    · have hm' : Odd m := by
        obtain ⟨k,hk⟩ := ho
        exact ⟨k-1,by omega⟩
      exact ⟨hm',by omega,range_vo hb hm ho hm'⟩
    · subst m
      exact ⟨ho,le_rfl,range_ve hb rfl ho ho⟩
  · exact ⟨hm,hu,range_vm (by omega) (by omega) ho hm⟩

end PCMom
end
end SphMS
