import Conjectures.Goldbach.AgocHighdegZzetaFifteenAllspaceUniversalConjecture.RealTable
import Conjectures.Goldbach.AgocHighdegZzetaFifteenAllspaceUniversalConjecture.High

/- Adapted from @zhengjieji, Seven, 19 (108bb05fa).
   Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
   Modified for conductor 15, degree eight and five positions. -/
open Seven

-- MidLoss
section
open Finset Filter
open scoped Classical BigOperators
namespace Fifteen
noncomputable section

variable {Γ R : Type*} [AddCommGroup Γ] [Fintype Γ] [CommRing R]
    (π : R →+ Γ) (z : R) (a : Fin 5 → R) (U : Finset R) (F : Fin 5 → Γ → ℝ)

def midEntry (M : SixArray) (d : ℝ) (i j : Fin 5) :=
  if i ≠ j ∧ d/5 ≤ ‖M i j‖ then 2*d else 0

lemma midEntry_pos (M : SixArray) {d : ℝ} (hd : 0 ≤ d) (i j : Fin 5) :
    0 ≤ midEntry M d i j := by unfold midEntry; split <;> positivity

lemma midEntry_large (M : SixArray) {d : ℝ} (hd : 0 ≤ d) (h : d < cost6 M) :
    2*d ≤ ∑ i, ∑ j, midEntry M d i j := by
  obtain ⟨i,j,hij,he⟩ : ∃ i j, i ≠ j ∧ d/5 ≤ ‖M i j‖ := by
    by_contra! hh
    exact h.not_ge ((cost6_le_five M (by positivity : 0 ≤ d/5)
      (fun i j hij => (hh i j hij).le)).trans_eq (by ring))
  have h₁ := single_le_sum (f:=midEntry M d i) (fun j _ => midEntry_pos M hd i j) (mem_univ j)
  rw [midEntry,ite_eq_left ⟨hij,he⟩] at h₁
  exact h₁.trans (single_le_sum (f:=fun i => ∑ j, midEntry M d i j)
    (fun i _ => sum_nonneg fun j _ => midEntry_pos M hd i j) (mem_univ i))

lemma highLoss_cut {d D : ℝ} (hd : 0 ≤ d) (hD : D ≤ 2*d) (ξ : AddChar Γ ℂ) :
    highLoss π z a U F d ξ ≤ highLoss π z a U F D ξ +
      (∑ i, ∑ j, midEntry (edgeSymbol π z a U ξ) d i j) * spectralPower F ξ := by
  let M := edgeSymbol π z a U ξ
  have h₀ : 0 ≤ (∑ i, ∑ j, midEntry M d i j) * spectralPower F ξ :=
    mul_nonneg (sum_nonneg fun i _ => sum_nonneg fun j _ => midEntry_pos M hd i j)
      (spectralPower_nonneg _ _)
  have h₁ : 0 ≤ loss π z a U F ξ :=
    mul_nonneg (cost6_nonneg _) (spectralPower_nonneg _ _)
  unfold highLoss
  split
  · rename_i he
    split
    · exact le_add_of_nonneg_right h₀
    · rename_i h'
      rw [zero_add]
      exact mul_le_mul_of_nonneg_right (((le_of_not_gt h').trans hD).trans (midEntry_large M hd he))
        (spectralPower_nonneg _ _)
  · exact add_nonneg (by split <;> first | exact h₁ | exact le_rfl) h₀

theorem highLoss_step {d D B : ℝ} (hd : 0 ≤ d) (hD : D ≤ 2*d) (hB : 0 ≤ B)
    (hm : ∀ i j, i ≠ j → ∀ k,
      d * upperMass (fun ξ => ‖realTransform (F k) ξ‖^2)
        (fun ξ => ‖edgeSymbol π z a U ξ i j‖) (d/5) ≤ B) :
    (𝔼 ξ, highLoss π z a U F d ξ) ≤ (𝔼 ξ, highLoss π z a U F D ξ) + 432 * B := by
  have he (i j k) :
      (𝔼 ξ, midEntry (edgeSymbol π z a U ξ) d i j * ‖realTransform (F k) ξ‖^2) ≤ 2*B := by
    by_cases hij : i = j
    · simp [midEntry,hij,hB]
    have hu := mul_le_mul_of_nonneg_left (hm i j hij k) (by norm_num : (0:ℝ) ≤ 2)
    unfold upperMass at hu
    rw [← mul_assoc,mul_expect] at hu
    refine le_trans (le_of_eq ?_) hu
    exact expect_congr rfl fun ξ _ => by simp [midEntry,hij,ite_mul,mul_ite]
  refine (expect_le_expect (s:=univ) fun ξ _ => highLoss_cut π z a U F hd hD ξ).trans ?_
  rw [expect_add_distrib]
  refine add_le_add le_rfl ?_
  simp only [spectralPower,power6,sum_mul,mul_sum,expect_sum_comm]
  refine le_trans (sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun k _ => he j k i) ?_
  simp
  linarith

theorem highLoss_interval {d D B : ℝ} (hd : 0 ≤ d) (hB : 0 ≤ B)
    (hm : ∀ x, d ≤ x → x < D → ∀ i j, i ≠ j → ∀ k,
      x * upperMass (fun ξ => ‖realTransform (F k) ξ‖^2)
        (fun ξ => ‖edgeSymbol π z a U ξ i j‖) (x/5) ≤ B)
    (n : ℕ) (hn : D ≤ d * 2^n) :
    (𝔼 ξ, highLoss π z a U F d ξ) ≤ (𝔼 ξ, highLoss π z a U F D ξ) + 432 * n * B := by
  induction n generalizing d with
  | zero =>
    simp only [pow_zero,mul_one] at hn
    rw [Nat.cast_zero,mul_zero,zero_mul,add_zero]
    refine expect_le_expect fun ξ _ => ?_
    have h₀ : 0 ≤ loss π z a U F ξ :=
      mul_nonneg (cost6_nonneg _) (spectralPower_nonneg _ _)
    unfold highLoss
    split
    · rename_i h'
      rw [ite_eq_left (hn.trans_lt h')]
    · split <;> first | exact h₀ | exact le_rfl
  | succ n ih =>
    by_cases h : d < D
    · have h₁ := highLoss_step π z a U F hd le_rfl hB (hm d le_rfl h)
      have h₂ := ih (d:=2*d) (by positivity) (fun x hx => hm x (by linarith))
        (hn.trans_eq (by rw [pow_succ];ring))
      push_cast
      linarith only [h₁,h₂]
    · have h₀ : D ≤ d * 2^n := (le_of_not_gt h).trans
        (le_mul_of_one_le_right hd (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)))
      apply le_trans (ih hd hm h₀)
      push_cast
      linarith only [hB]

end
end Fifteen
end

-- MidRate
section
open Filter Real Finset
open scoped Classical BigOperators
namespace Fifteen
noncomputable section
namespace ConeSelection

def midCut (t : ℝ) := (highWidth t ^ 40)⁻¹
def midHeight (t : ℝ) := ⌈200 * log t⌉₊
def midGain (t c₀ c₁ v : ℝ) :=
  if v ≤ t^5 then c₀ else c₁*(log t)^3/sqrt v

def MidSupply (n : ℕ) (c t c₀ c₁ K₀ : ℝ) (m : ℕ) (z : O) : Prop :=
  ∀ v, K₀ ≤ v → v * highWidth t ^ 40 ≤ t^100 → ∀ i j : Fin 5, i ≠ j →
    SlideInput n c t (midGain t c₀ c₁ v) v m (z * direction i j) ({()} : Finset Unit) (fun _ _ => 1)

structure MidRates (t c₀ c₁ K₀ M : ℝ) : Prop where
  large : 1 < t
  size : 1 ≤ log t
  base : 20 * K₀ ≤ (log t)^2
  first : 20 * (M/c₀)^2 ≤ sqrt (log t)
  second : M/c₁ ≤ log t

lemma midRates_top (c₀ c₁ K₀ M : ℝ) : ∀ᶠ t : ℝ in atTop, MidRates t c₀ c₁ K₀ M := by
  filter_upwards [eventually_gt_atTop 1,tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    tendsto_log_atTop.eventually (eventually_ge_atTop (20*K₀)),
    (tendsto_sqrt_atTop.comp tendsto_log_atTop).eventually (eventually_ge_atTop (20*(M/c₀)^2)),
    tendsto_log_atTop.eventually (eventually_ge_atTop (M/c₁))] with t ht h hK h₁ h₂
  exact ⟨ht,h,hK.trans (le_self_pow₀ h (by decide)),h₁,h₂⟩

namespace MidRates
variable {t c₀ c₁ K₀ M : ℝ} (h : MidRates t c₀ c₁ K₀ M)
include h

lemma pos : 0 < t := zero_lt_one.trans h.large

lemma cover : midCut t ≤ lowCut t * 2^midHeight t := by
  have ht := h.pos
  have hE : exp (1/2) ≤ 2 := by
    have he : exp (1/2)^2 ≤ 4 := by
      rw [sq,← exp_add,show (1:ℝ)/2 + 1/2 = 1 by norm_num]
      linarith [exp_one_lt_three]
    nlinarith
  have hf : 200*log t ≤ (midHeight t:ℝ) := Nat.le_ceil _
  have he : t^100 ≤ (2:ℝ)^midHeight t := by
    refine le_trans ?_ (pow_le_pow_left₀ (exp_pos _).le hE (midHeight t))
    rw [← exp_nat_mul,← log_le_iff_le_exp (by positivity),log_pow,Nat.cast_ofNat]
    linarith
  have hw := one_le_pow₀ (one_le_pow₀ h.size (n:=10)) (n:=40)
  have hc : midCut t ≤ 1 := inv_le_one_of_one_le₀ hw
  refine hc.trans ?_
  rw [lowCut,div_mul_eq_mul_div,one_le_div (by positivity)]
  exact he.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ h.size))

lemma height : (midHeight t:ℝ) ≤ 201*log t := by
  have hl := h.size
  refine (Nat.ceil_lt_add_one (by linarith : 0 ≤ 200 * log t)).le.trans ?_
  linarith

set_option maxRecDepth 4096 in
lemma range {v : ℝ} (hv : lowCut t ≤ 20*v*lowBase t)
    (hv' : 20*v*lowBase t < midCut t) :
    K₀ ≤ v ∧ v * highWidth t ^ 40 ≤ t^100 ∧ (log t)^2 * sqrt (log t) ≤ 20*v := by
  have ht := h.pos
  have hs : 1 ≤ sqrt (log t) := one_le_sqrt.mpr h.size
  have h₁ := one_le_pow₀ h.size (n:=2)
  rw [lowCut_eq h.large] at hv
  have h₂ : (log t)^2 * sqrt (log t) ≤ 20*v := le_of_mul_le_mul_right hv (lowBase_pos h.large)
  have h₃ := h.base.trans ((le_mul_of_one_le_right (by positivity) hs).trans h₂)
  have h₄ : 1 ≤ highWidth t ^ 40 := one_le_pow₀ (one_le_pow₀ h.size)
  refine ⟨by linarith,?_,h₂⟩
  rw [lowBase, ← mul_div_assoc,midCut,inv_eq_one_div,div_lt_div_iff₀ (by positivity)
    (zero_lt_one.trans_le h₄),one_mul] at hv'
  have h₅ : 1 ≤ 20*v := (one_le_mul_of_one_le_of_one_le h₁ hs).trans h₂
  exact (mul_le_mul_of_nonneg_right (show v ≤ 20*v*sqrt (log t) by
    nlinarith only [h₅,hs]) (zero_le_one.trans h₄)).trans hv'.le

lemma gain {v : ℝ} (hv : 1 ≤ v) (h₀ : 0 < c₀) (h₁ : 0 < c₁)
    (hv' : (log t)^2 * sqrt (log t) ≤ 20*v) :
    M * log t * v ≤ midGain t c₀ c₁ v * v * sqrt v := by
  have ht := h.size
  have hv₀ := zero_lt_one.trans_le hv
  have hr := sqrt_pos.mpr hv₀
  unfold midGain
  split
  · have hs : M * log t / c₀ ≤ sqrt v := by
      apply le_of_sq_le_sq _ hr.le
      rw [sq_sqrt hv₀.le,mul_div_right_comm,mul_pow]
      have ha := mul_le_mul_of_nonneg_right h.first (sq_nonneg (log t))
      nlinarith only [ha,hv']
    have hc := (div_le_iff₀' h₀).mp hs
    exact (mul_le_mul_of_nonneg_right hc hv₀.le).trans_eq (by ring)
  · rw [mul_right_comm (c₁*(log t)^3/sqrt v),div_mul_cancel₀ _ hr.ne']
    have hh : M ≤ (log t)^2*c₁ := (div_le_iff₀ h₁).mp
      (h.second.trans (le_self_pow₀ ht (by decide)))
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh
      (zero_le_one.trans ht)) hv₀.le).trans_eq (by ring)

end MidRates
end ConeSelection
end
end Fifteen
end

-- MidEndpoint
section
open Filter Real Finset
open scoped Classical BigOperators
namespace Fifteen
noncomputable section
namespace ConeSelection

lemma mid_point_size {D v M X Y ℓ r : ℝ} (hM : 0 < M) (hl : 0 < ℓ)
    (hD : 0 < D) (hX : 0 ≤ X) (h : M*ℓ*v ≤ r) (hx : r*X ≤ 4*Y) :
    (20*v*D)*X ≤ 80*D*Y/(M*ℓ) := by
  rw [le_div_iff₀ (by positivity)]
  calc
    _ = 20*D*(M*ℓ*v*X) := by ring
    _ ≤ 20*D*(4*Y) := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right h hX).trans hx) (by positivity)
    _ = _ := by ring

lemma mid_sum_size {D M a Y ℓ r ρ : ℝ} (hM : 0 < M) (hl : 0 < ℓ)
    (hD : 0 < D) (ha : 0 < a) (hY : 0 ≤ Y) (h : a*D ≤ ρ)
    (hn : r ≤ 201*ℓ) :
    432 * r * (80*D*Y/(M*ℓ)) ≤ 7000000/(M*a) * ρ * Y := by
  calc
    _ ≤ 432 * (201*ℓ) * (80*D*Y/(M*ℓ)) := by gcongr
    _ = 6946560/(M*a) * (a*D) * Y := by field_simp; ring
    _ ≤ _ := by gcongr; norm_num

variable {m : ℕ} {z : O} {ε δ c C t c₀ c₁ K₀ M : ℝ}
    (q : FiberShell m z ε δ c C t) (g : UnitGridChoice q) [Fintype (Γ g.n)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem mid_point (hm : 0 < m) (ht : SlideReady m z δ t) (he : 0 < ε) (he' : ε ≤ 1/1000)
    (hc : 0 ≤ c) (h₀ : 0 < c₀) (h₁ : 0 < c₁) (hK : 1 ≤ K₀)
    (h : MidSupply g.n c t c₀ c₁ K₀ m z) (hM : 0 < M) (hr : MidRates t c₀ c₁ K₀ M)
    (x : ℝ) (hx : lowCut t ≤ x) (hx' : x < midCut t) (i j : Fin 5) (hij : i ≠ j) (j₀ : Fin 5) :
    x * upperMass (fun ξ => ‖realTransform (q.F g.n j₀) ξ‖^2)
      (fun ξ => ‖edgeSymbol (gridMap g.n) z (positions realPeriod) (unitPool m (scaleT t)) ξ i j‖)
        (x/5) ≤ 80 * lowBase t * totalMass (q.F g.n) / (M*log t) := by
  let v := x / (20 * lowBase t)
  have hb := lowBase_pos hr.large
  have heq : x = 20*v*lowBase t := by unfold v; field_simp
  obtain ⟨hv,hv',h₂⟩ := hr.range (hx.trans_eq heq) (heq.symm.trans_lt hx')
  obtain ⟨N,_,P,_,J,_,_,hj,R₁,f,k,hl,hN,hJ,hcop,hR,hb',hb₀,hr',hg,hf,hcert⟩ :=
    h v hv hv' i j hij
  have hu : ∀ _r ∈ ({()} : Finset Unit),
      ∑ _w ∈ unitSquare m (scaleT t), ‖(1:ℂ)‖^2 ≤ 3*(unitSquare m (scaleT t)).card/2 := by
    intro _ _
    simp only [norm_one,one_pow,sum_const,nsmul_eq_mul,mul_one]
    linarith only [Nat.cast_nonneg (α:=ℝ) (unitSquare m (scaleT t)).card]
  have hv₀ := hK.trans hv
  have h₃ := q.slide_grid g J hj ht he he' hc hl hN hJ hcop hR hb' hb₀ hr' hv₀
    i j j₀ {()} (fun _ _ => 1) hu f hf k hcert
  rw [edge_upper_mass _ _ _ (unitPoolEquiv hm (scaleT t)),← table_singleton hm,
    heq,show 20*v*lowBase t/5 = 4*v*lowBase t by ring]
  exact mid_point_size hM (zero_lt_one.trans_le hr.size) hb (fiber_weight_nonneg _ _)
    ((hr.gain hv₀ h₀ h₁ h₂).trans hg) h₃

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
theorem mid_loss_eventually (hm : 0 < m) (hz : z ≠ 0) (he : 0 < ε) (he' : ε ≤ 1/1000)
    (hd : 0 < δ) (hc : 0 ≤ c) (h₀ : 0 < c₀) (h₁ : 0 < c₁) (hK : 1 ≤ K₀)
    {e : ℝ} (he₀ : 0 < e) :
    ∀ᶠ t : ℝ in atTop,
      ∀ (q : FiberShell m z ε δ c C t) (g : UnitGridChoice q) [Fintype (Γ g.n)],
      MidSupply g.n c t c₀ c₁ K₀ m z →
      (𝔼 ξ, highLoss (gridMap g.n) z (positions realPeriod) (unitPool m (scaleT t))
        (q.F g.n) (lowCut t) ξ) ≤
      (𝔼 ξ, highLoss (gridMap g.n) z (positions realPeriod) (unitPool m (scaleT t))
        (q.F g.n) (midCut t) ξ) + e*q.density*totalMass (q.F g.n) := by
  obtain ⟨a,b,ha,_,hp⟩ := scaleT_density m hz
  let M := 7000000 / (e*a)
  have hM : 0 < M := by unfold M; positivity
  filter_upwards [slideReady_eventually hm z hd,midRates_top c₀ c₁ K₀ M,hp]
    with t ht hr hu
  intro q g _ h
  have hs : 0 ≤ totalMass (q.F g.n) := le_trans (sum_nonneg fun _ _ => sq_nonneg _)
    (binary_mass _ (q.F_indicator (q.cell_injective g.inj)) 0)
  have hb := lowBase_pos hr.large
  have hl := zero_lt_one.trans_le hr.size
  have hD : 0 ≤ lowCut t := by unfold lowCut; positivity
  have hP : a*lowBase t ≤ q.density := by
    rw [lowBase,← mul_div_assoc,div_le_iff₀ (pow_pos ht.pos 100)]
    exact (hu q).1
  have hB : 0 ≤ 80*lowBase t*totalMass (q.F g.n)/(M*log t) := by positivity
  refine (highLoss_interval (gridMap g.n) z (positions realPeriod) _ _ hD hB
    (q.mid_point g hm ht he he' hc h₀ h₁ hK h hM hr) _ hr.cover).trans ?_
  refine add_le_add le_rfl ((mid_sum_size hM hl hb ha hs hP hr.height).trans_eq ?_)
  rw [show 7000000/(M*a) = e by unfold M; field_simp]

end ConeSelection
end
end Fifteen
end

-- GateBin
section
open scoped Classical
open Finset Real Filter
namespace Fifteen
noncomputable section
namespace Aux

namespace Gate

def term (n i : ℕ) (x : ℝ) := x^i * (1-x)^(n-i) * (n.choose i:ℝ)
def area (n : ℕ) (b x : ℝ) :=
  ∑ i ∈ range (n+1), if b*n ≤ i then term n i x else 0

variable {n : ℕ} {b x d : ℝ}

lemma term_nonneg (hx : x ∈ Set.Icc (0:ℝ) 1) (i : ℕ) : 0 ≤ term n i x := by
  have h := hx.1
  have hh := sub_nonneg.mpr hx.2
  unfold term
  positivity

lemma terms (n : ℕ) (x : ℝ) : (∑ i ∈ range (n+1), term n i x) = 1 := by
  unfold term
  rw [← add_pow,add_sub_cancel,one_pow]

lemma area_bounds (hx : x ∈ Set.Icc (0:ℝ) 1) (n : ℕ) (b : ℝ) :
    area n b x ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨sum_nonneg fun i _ => ?_,le_trans ?_ (terms n x).le⟩
  · split
    · exact term_nonneg hx i
    exact le_rfl
  unfold area
  apply sum_le_sum
  intro i _
  split
  · exact le_rfl
  exact term_nonneg hx i

lemma moment_left (n : ℕ) (x d : ℝ) :
    (∑ i ∈ range (n+1), term n i x * (1+d)^i) = (1+x*d)^n := by
  rw [show 1+x*d = x*(1+d)+(1-x) by ring,add_pow]
  apply sum_congr rfl
  intro i _
  rw [term,mul_pow]
  ring

lemma moment_right (n : ℕ) (x d : ℝ) :
    (∑ i ∈ range (n+1), term n i x * (1+d)^(n-i)) = (1+(1-x)*d)^n := by
  rw [show 1+(1-x)*d = x+(1-x)*(1+d) by ring,add_pow]
  apply sum_congr rfl
  intro i _
  rw [term,mul_pow]
  ring

lemma log_lower (hd : 0 ≤ d) : d - d^2 ≤ log (1+d) := by
  have hp : 0 < 1+d := by linarith
  apply le_trans _ (one_sub_inv_le_log_of_pos hp)
  field_simp
  linarith only [pow_nonneg hd 3]

lemma markov_lemma (hd : 0 ≤ d) (hb : b ∈ Set.Icc (0:ℝ) 1)
    (hx : 0 ≤ x) (hs : x+2*d ≤ b)
    {w : ℝ} (hw : w * exp (b*n*log (1+d)) ≤ (1+x*d)^n) :
    w ≤ exp (-(d^2)*n) := by
  have hp := (mul_nonneg hx hd)
  have h : 1+x*d ≤ exp (x*d) := by linarith only [add_one_le_exp (x*d)]
  have hl : x*d ≤ -d^2+b*log (1+d) := by
    linarith only [mul_le_mul_of_nonneg_left (log_lower hd) hb.1,
      mul_le_mul_of_nonneg_right hs hd,mul_le_mul_of_nonneg_right hb.2 (sq_nonneg d)]
  apply le_of_mul_le_mul_right _ (exp_pos (b*n*log (1+d)))
  apply (hw.trans (pow_le_pow_left₀ (by positivity) h n)).trans
  rw [← exp_nat_mul,← exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) n)]

theorem area_low (hx : x ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1)
    (hd : 0 ≤ d) (hs : x + 2*d ≤ b) : area n b x ≤ exp (-(d^2)*n) := by
  apply markov_lemma hd hb hx.1 hs
  rw [area,sum_mul,← moment_left]
  apply sum_le_sum
  intro i _
  have ht : 0 ≤ term n i x := term_nonneg hx i
  split
  · rename_i h
    apply mul_le_mul_of_nonneg_left _ ht
    rw [← exp_log (by positivity : 0 < 1+d)] 
    rw [log_exp,← exp_nat_mul,exp_le_exp]
    exact mul_le_mul_of_nonneg_right h (log_nonneg (by linarith))
  rw [zero_mul]
  positivity

theorem area_high (hx : x ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1)
    (hd : 0 ≤ d) (hs : b + 2*d ≤ x) : 1 - area n b x ≤ exp (-(d^2)*n) := by
  apply markov_lemma hd (b:=1-b) ⟨sub_nonneg.mpr hb.2,sub_le_self _ hb.1⟩
    (sub_nonneg.mpr hx.2) (by linarith only [hs])
  conv_lhs => lhs; lhs; rw [← terms n x]
  rw [area,← sum_sub_distrib,sum_mul,← moment_right]
  apply sum_le_sum
  intro i hi
  have ht : 0 ≤ term n i x := term_nonneg hx i
  split
  · rw [sub_self,zero_mul]
    positivity
  rename_i h
  rw [sub_zero]
  apply mul_le_mul_of_nonneg_left _ ht
  rw [← exp_log (by positivity : 0 < 1+d),log_exp,← exp_nat_mul,exp_le_exp,
    Nat.cast_sub (Nat.le_of_lt_succ (mem_range.mp hi))]
  exact mul_le_mul_of_nonneg_right (by linarith only [h]) (log_nonneg (by linarith))

end Gate

end Aux
end
end Fifteen
end

-- GateSeq
section
open scoped Classical
open Finset Real Filter
namespace Fifteen
noncomputable section
namespace Aux

namespace Gate

def cut (b : ℝ) (j : ℕ) := b + b/((j:ℝ)+1)
def pad (b : ℝ) (j : ℕ) := b/(8*((j:ℝ)+2)^2)
def rounds (b : ℝ) (j : ℕ) := ⌈16*((j:ℝ)+2)/pad b j^2⌉₊
def piece (b x : ℝ) (j : ℕ) := area (rounds b j) (cut b j) x
def approx (b x : ℝ) (j : ℕ) := ∏ i ∈ range (j+1), piece b x i
def gate (b x : ℝ) := ⨅ j, approx b x j

variable {b x : ℝ} {j : ℕ}

lemma cut_pos (hb : 0 < b) (j : ℕ) : 0 < cut b j := by unfold cut; positivity
lemma pad_pos (hb : 0 < b) (j : ℕ) : 0 < pad b j := by unfold pad; positivity

lemma cut_le (hb : 0 < b) (j : ℕ) : cut b j ≤ 2*b := by
  have he := div_le_self hb.le (by simp : (1:ℝ) ≤ (j:ℝ)+1)
  unfold cut
  linarith

lemma pad_le (hb : 0 < b) (j : ℕ) : 2*pad b j ≤ b := by
  unfold pad
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  have h : 1 ≤ ((j:ℝ)+2)^2 := one_le_pow₀ (by linarith only [Nat.cast_nonneg (α:=ℝ) j])
  linarith only [hb,mul_le_mul_of_nonneg_left h hb.le]

lemma cut_gap (hb : 0 < b) (j : ℕ) : cut b (j+1) + 4*pad b j ≤ cut b j := by
  unfold cut pad
  rw [Nat.cast_succ,show (j:ℝ)+1+1 = (j:ℝ)+2 by ring]
  field_simp
  linarith only [Nat.cast_nonneg (α:=ℝ) j,hb,mul_pos hb (show 0 < (j:ℝ)+1 by positivity)]

lemma pad_down (hb : 0 < b) (j : ℕ) : pad b (j+1) ≤ pad b j := by
  unfold pad
  gcongr
  omega

lemma cut_floor (hb : 0 < b) (j : ℕ) : b+2*pad b j ≤ cut b j := by
  apply le_trans _ (cut_gap hb j)
  have hp := pad_pos hb j
  unfold cut
  linarith only [hp,show 0 ≤ b / (↑(j+1:ℕ)+1:ℝ) by positivity]

def toll (j : ℕ) := exp (-16*((j:ℝ)+2))

lemma rounds_bound (hb : 0 < b) (j : ℕ) :
    exp (-(pad b j ^ 2)*(rounds b j:ℝ)) ≤ toll j := by
  have hp := pad_pos hb j
  have hh : 16*((j:ℝ)+2)/pad b j^2 ≤ (rounds b j:ℝ) := Nat.le_ceil _
  rw [toll,exp_le_exp]
  linarith only [(div_le_iff₀ (by positivity)).mp hh]

structure Parameters (b x : ℝ) : Prop where
  pos : 0 < b
  size : 4*b ≤ 1
  unit : x ∈ Set.Icc (0:ℝ) 1

variable (p : Parameters b x)
include p

lemma Parameters.center (j : ℕ) : cut b j ∈ Set.Icc (0:ℝ) 1 :=
  ⟨(cut_pos p.pos j).le,(cut_le p.pos j).trans (by linarith only [p.pos,p.size])⟩

lemma Parameters.low (hx : x+2*pad b j ≤ cut b j) : piece b x j ≤ toll j :=
  (area_low p.unit (p.center j) (pad_pos p.pos j).le hx).trans (rounds_bound p.pos j)

lemma Parameters.high (hx : cut b j+2*pad b j ≤ x) : 1-piece b x j ≤ toll j :=
  (area_high p.unit (p.center j) (pad_pos p.pos j).le hx).trans (rounds_bound p.pos j)

lemma Parameters.piece (j : ℕ) : Gate.piece b x j ∈ Set.Icc (0:ℝ) 1 :=
  area_bounds p.unit _ _

lemma Parameters.range (j : ℕ) : approx b x j ∈ Set.Icc (0:ℝ) 1 :=
  ⟨prod_nonneg fun i _ => (p.piece i).1,prod_le_one₀ (fun i _ => (p.piece i).1)
    fun i _ => (p.piece i).2⟩

omit p in
lemma approx_step (b x : ℝ) (j : ℕ) :
    approx b x (j+1) = approx b x j * piece b x (j+1) :=
  prod_range_succ _ _

lemma Parameters.antitone : Antitone (approx b x) := by
  apply antitone_nat_of_succ_le
  intro j
  rw [approx_step]
  exact mul_le_of_le_one_right (p.range j).1 (p.piece _).2

lemma Parameters.zero_piece : approx b x 0 = Gate.piece b x 0 := by simp [approx]

lemma Parameters.gate_le (j : ℕ) : gate b x ≤ approx b x j := by
  have h : BddBelow (Set.range (approx b x)) :=
    ⟨0, by rintro _ ⟨i,rfl⟩; exact (p.range i).1⟩
  exact ciInf_le h j

lemma Parameters.bounds : gate b x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_ciInf (fun i => (p.range i).1),(p.gate_le 0).trans (p.range 0).2⟩

omit p in
lemma toll_half (j : ℕ) : 2*toll (j+1) ≤ toll j := by
  have he : 2 ≤ exp 16 := by linarith only [add_one_le_exp 16]
  apply (mul_le_mul_of_nonneg_right he (exp_pos (-16*((↑(j+1:ℕ):ℝ)+2))).le).trans
  rw [toll,← exp_add,exp_le_exp,Nat.cast_succ]
  linarith

omit p in
lemma toll_le (j : ℕ) : toll j ≤ 1/(j+16:ℝ) := by
  rw [toll,neg_mul,exp_neg,inv_eq_one_div]
  exact one_div_le_one_div_of_le (by positivity)
    (by linarith only [add_one_le_exp (16*((j:ℝ)+2)),Nat.cast_nonneg (α := ℝ) j])

lemma Parameters.below (hx : x ≤ b) : gate b x = 0 := by
  refine le_antisymm ?_ p.bounds.1
  by_contra! he
  obtain ⟨n,hn⟩ := exists_nat_gt (1/(gate b x))
  have h : gate b x ≤ 1/(n+16:ℝ) := by
    refine (p.gate_le n).trans (le_trans ?_ ((p.low
      ((add_le_add hx le_rfl).trans (cut_floor p.pos n))).trans (toll_le n)))
    apply le_trans _ (le_of_eq (prod_singleton (f:=Gate.piece b x) n))
    exact prod_le_prod_of_subset_of_le_one₀ (singleton_subset_iff.mpr (mem_range.mpr (by omega)))
      (fun i _ => (p.piece i).1) (fun i _ _ => (p.piece i).2)
  linarith only [(div_lt_iff₀ he).mp hn,(le_div_iff₀ (by positivity)).mp h,he]

lemma Parameters.above (hx : 4*b ≤ x) : 1/2 ≤ gate b x := by
  have he (i : ℕ) : 1 - Gate.piece b x i ≤ toll i :=
    p.high (by linarith only [hx,cut_le p.pos i,pad_le p.pos i,p.pos])
  apply le_ciInf
  intro j
  have hh : 1 - approx b x j + 2*toll (j+1) ≤ 2*toll 0 := by
    induction j with
    | zero =>
      rw [p.zero_piece]
      linarith only [he 0,toll_half 0]
    | succ j ih =>
      rw [approx_step]
      have h := mul_le_of_le_one_left (sub_nonneg.mpr (p.piece (j+1)).2) (p.range j).2
      linarith only [he (j+1),h,ih,toll_half (j+1)]
  have hu := toll_le 0
  norm_num at hu
  linarith only [hu,hh,show 0 < toll (j+1) from exp_pos _]

lemma Parameters.decay (j : ℕ) :
    approx b x (j+1) - approx b x (j+1+1) ≤ approx b x 0 * toll (j+1) := by
  rw [approx_step b x (j+1),← mul_one_sub]
  by_cases hx : x + 2*pad b (j+1) ≤ cut b (j+1)
  · apply (mul_le_of_le_one_right (p.range _).1 (sub_le_self _ (p.piece _).1)).trans
    rw [approx_step]
    exact mul_le_mul (p.antitone (Nat.zero_le _)) (p.low hx) (p.piece _).1 (p.range _).1
  have hg : cut b (j+1+1) + 2*pad b (j+1+1) ≤ x := by
    linarith only [hx,cut_gap p.pos (j+1),pad_down p.pos (j+1)]
  have h₁ : toll (j+1+1) ≤ toll (j+1) := by
    linarith only [toll_half (j+1),show 0 < toll (j+1+1) from exp_pos _]
  exact mul_le_mul (p.antitone (Nat.zero_le _)) ((p.high hg).trans h₁)
    (sub_nonneg.mpr (p.piece _).2) (p.range _).1

lemma Parameters.close (j : ℕ) :
    approx b x (j+1) - gate b x ≤ approx b x 0 * (2*toll (j+1)) := by
  rw [sub_le_comm]
  apply le_ciInf
  intro i
  by_cases hi : i ≤ j+1
  · exact (sub_le_self _ (mul_nonneg (p.range 0).1 (mul_nonneg (by norm_num)
      (exp_pos _).le))).trans (p.antitone hi)
  have he : j+1 ≤ i := by omega
  have hh : approx b x (j+1) - approx b x 0 * (2*toll (j+1)) ≤
      approx b x i - approx b x 0 * (2*toll i) := by
    clear hi
    induction i,he using Nat.le_induction with
    | base => exact le_rfl
    | succ i hi ih =>
      obtain ⟨w,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
      linarith only [ih,p.decay w,mul_le_mul_of_nonneg_left (toll_half (w+1)) (p.range 0).1]
  exact hh.trans (sub_le_self _ (mul_nonneg (p.range 0).1 (mul_nonneg (by norm_num)
    (exp_pos _).le)))

omit p in
lemma area_zero (n : ℕ) (x : ℝ) : area n 0 x = 1 := by
  simp only [area,zero_mul,Nat.cast_nonneg,ite_true]
  exact terms n x

omit p in
lemma area_linear {n : ℕ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hb : 0 < b) (hn : 0 < n) :
    area n b x ≤ n*x := by
  have h₀ : 0 ∈ range (n+1) := by simp
  have hh : area n b x + (1-x)^n ≤ 1 := by
    have he : area n b x = ∑ i ∈ (range (n+1)).erase 0,
        if b*n ≤ i then term n i x else 0 := by
      rw [area,← sum_erase_add _ _ h₀,ite_eq_right (not_le.mpr (by
        rw [Nat.cast_zero]; positivity : (↑(0:ℕ):ℝ) < b*n)),add_zero]
    rw [he]
    apply le_trans _ (terms n x).le
    rw [← sum_erase_add _ _ h₀]
    apply add_le_add
    · exact sum_le_sum fun i _ => by split; exact le_rfl; exact term_nonneg hx i
    simp [term]
  have he := one_add_mul_le_pow (show (-2:ℝ) ≤ -x by linarith only [hx.2]) n
  rw [← sub_eq_add_neg] at he
  linarith only [he,hh]

omit p in
lemma rounds_pos (hb : 0 < b) (j : ℕ) : 0 < rounds b j := by
  have hp := pad_pos hb j
  exact Nat.ceil_pos.mpr (by positivity)

lemma Parameters.first : approx b x 0 ≤ rounds b 0 * x := by
  rw [p.zero_piece]
  exact area_linear p.unit (cut_pos p.pos 0) (rounds_pos p.pos 0)

lemma Parameters.err (j : ℕ) :
    |approx b x (j+1) - gate b x| ≤ (rounds b 0 * exp (-(j:ℝ)))*x := by
  rw [abs_of_nonneg (sub_nonneg.mpr (p.gate_le _)),mul_right_comm _ (exp _)]
  apply (p.close j).trans
  apply mul_le_mul p.first _ (mul_nonneg (by norm_num) (exp_pos _).le)
    (mul_nonneg (Nat.cast_nonneg _) p.unit.1)
  exact (toll_half j).trans (exp_le_exp.mpr
    (by linarith only [Nat.cast_nonneg (α:=ℝ) j]))

end Gate

end Aux
end
end Fifteen
end
