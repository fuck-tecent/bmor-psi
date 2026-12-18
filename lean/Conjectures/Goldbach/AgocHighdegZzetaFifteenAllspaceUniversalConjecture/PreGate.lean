import Conjectures.Goldbach.AgocHighdegZzetaFifteenAllspaceUniversalConjecture.PreScreen
import Conjectures.Goldbach.AgocHighdegZzetaFifteenAllspaceUniversalConjecture.Supply
import Conjectures.Goldbach.AgocHighdegZzetaFifteenAllspaceUniversalConjecture.Selberg

/- Adapted from @zhengjieji, Seven, Part 025 (108bb05fa).
   Goldbach community proofs, Apache License 2.0.
   https://www.apache.org/licenses/LICENSE-2.0
   Modified for conductor 15, degree eight and five positions. -/

open Seven
-- PreGate
section
open Finset Filter Real
open scoped Classical ComplexConjugate BigOperators
namespace Fifteen
noncomputable section
namespace Aux
open Fifteen.ConeSelection

section
variable {G : Type*} [AddCommGroup G] [Fintype G]

lemma product_transform (J f : G → ℂ) (ξ : AddChar G ℂ) :
    fiberFourier (fun x => J x * f x) ξ =
      𝔼 χ, fiberFourier J χ * fiberFourier f (ξ-χ) := by
  have he (x) : J x = 𝔼 χ, fiberFourier J χ * χ (-x) :=
    (wedge_inv_fourier J x).symm
  calc
    _ = ∑ x, (𝔼 χ, fiberFourier J χ * χ (-x)) * f x * ξ x :=
      sum_congr rfl fun x _ => by rw [← he]
    _ = _ := by
      simp only [expect_mul]
      rw [← expect_sum_comm]
      refine expect_congr rfl fun χ _ => ?_
      change _ = fiberFourier J χ * (∑ x, f x * (ξ - χ) x)
      rw [mul_sum]
      exact sum_congr rfl fun x _ => by rw [AddChar.sub_apply]; ring

lemma product_energy (P f : G → ℂ) (E : Finset (AddChar G ℂ))
    (hs : ∀ ξ ∉ E, fiberFourier f ξ = 0) :
    ‖∑ x, star (P x) * f x‖^2 ≤ fiberWeight P E * ∑ x, ‖f x‖^2 := by
  have he : ‖∑ x, star (P x) * f x‖ ≤
      𝔼 ξ, (if ξ ∈ E then ‖fiberFourier P ξ‖ else 0) * ‖fiberFourier f ξ‖ := by
    rw [WedgeGrid.paired_parseval]
    refine (RCLike.norm_expect_le (K := ℂ)).trans (expect_le_expect fun ξ _ => ?_)
    by_cases h : ξ ∈ E
    · simp only [ite_eq_left h, norm_mul,norm_star, le_refl]
    simp [hs ξ h]
  have hc := Finset.expect_mul_sq_le_sq_mul_sq univ
    (fun ξ => if ξ ∈ E then ‖fiberFourier P ξ‖ else 0) (fun ξ => ‖fiberFourier f ξ‖)
  simp only [ite_pow,zero_pow (by decide : 2 ≠ 0),fiber_fourier_parseval] at hc
  exact (pow_le_pow_left₀ (norm_nonneg _) he 2).trans hc

def gateMass (P : G → ℂ) (H : AddChar G ℂ → ℝ) (a : ℝ) :=
  𝔼 ξ, Gate.gate (a^2/4) ((H ξ)^2) * ‖fiberFourier P ξ‖^2

def gateSource (P : G → ℂ) (H : AddChar G ℂ → ℝ) (a : ℝ) :=
  wedgeInv fun ξ => (Gate.gate (a^2/4) ((H ξ)^2) : ℂ) * fiberFourier P ξ

lemma gateSource_fourier (P : G → ℂ) (H : AddChar G ℂ → ℝ) (a : ℝ) (ξ) :
    fiberFourier (gateSource P H a) ξ =
      (Gate.gate (a^2/4) ((H ξ)^2) : ℂ) * fiberFourier P ξ := wedge_fourier_inv _ _

lemma gateSource_inner (P : G → ℂ) (H : AddChar G ℂ → ℝ) (a : ℝ) :
    ∑ x, star (P x) * gateSource P H a x = (gateMass P H a : ℂ) := by
  rw [WedgeGrid.paired_parseval,gateMass,Complex.ofReal_expect]
  refine expect_congr rfl fun ξ _ => ?_
  rw [gateSource_fourier,Complex.ofReal_mul,Complex.star_def,← Complex.normSq_eq_norm_sq,
    ← Complex.mul_conj]
  ring

variable (P : G → ℂ) {H : AddChar G ℂ → ℝ} {a : ℝ}
    (hH : ∀ ξ, H ξ ∈ Set.Icc (0:ℝ) 1) (ha : 0 < a) (ha' : a ≤ 1)
include hH ha ha'

omit [Fintype G] in
lemma gate_parameters (ξ) : Gate.Parameters (a^2/4) ((H ξ)^2) := by
  refine ⟨by positivity,?_,sq_nonneg _,pow_le_one₀ (hH ξ).1 (hH ξ).2⟩
  linarith only [pow_le_one₀ ha.le ha' (n:=2)]

lemma gateSource_energy :
    ∑ x, ‖gateSource P H a x‖^2 ≤ gateMass P H a := by
  rw [← fiber_fourier_parseval]
  refine expect_le_expect fun ξ _ => ?_
  obtain ⟨h₀,h₁⟩ := (gate_parameters hH ha ha' ξ).bounds
  rw [gateSource_fourier,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  exact mul_le_mul_of_nonneg_right (by rw [sq]; exact mul_le_of_le_one_right h₀ h₁) (sq_nonneg _)

lemma gateMass_cauchy (W : Finset (AddChar G ℂ)) (J : G → ℂ)
    (hp : ∀ x, J x * P x = P x) (hj : ∀ ξ ∉ W, fiberFourier J ξ = 0) :
    gateMass P H a ^ 2 ≤
      fiberWeight P (univ.filter fun ξ => ∃ χ ∈ W, a/2 ≤ H (ξ-χ)) *
        ∑ x, ‖J x * gateSource P H a x‖^2 := by
  have he : gateMass P H a ^ 2 = ‖∑ x, star (P x) * (J x * gateSource P H a x)‖^2 := by
    have hh (x) : star (P x) * (J x * gateSource P H a x) = star (P x) * gateSource P H a x := by
      by_cases hz : P x = 0
      · simp [hz]
      have hm : J x = 1 := mul_right_cancel₀ hz (by simpa only [one_mul] using hp x)
      rw [hm,one_mul]
    simp_rw [hh]
    rw [gateSource_inner,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rw [he]
  refine product_energy P _ _ ?_
  intro ξ hξ
  rw [product_transform]
  apply expect_eq_zero
  intro χ _
  by_cases hm : χ ∈ W
  · have hu : H (ξ-χ) < a/2 := lt_of_not_ge fun h =>
      hξ (mem_filter.mpr ⟨mem_univ _,χ,hm,h⟩)
    have hh := pow_le_pow_left₀ (hH (ξ-χ)).1 hu.le 2
    rw [gateSource_fourier,(gate_parameters hH ha ha' (ξ-χ)).below
      (by linarith only [hh]),Complex.ofReal_zero,zero_mul,mul_zero]
  rw [hj χ hm,zero_mul]

end

end Aux
end
end Fifteen
end

-- PreMoment
section
open Finset Filter CMGold
open scoped Classical ComplexConjugate BigOperators
namespace Fifteen
noncomputable section
namespace Aux
open Fifteen.ConeSelection

section
variable {G I : Type*} [AddCommGroup G] [Fintype G] [Fintype I]

lemma pre_average_sq (π : O →+ G) (v : I → O) (ξ : AddChar G ℂ) (d : O) :
    ‖fiberMultiplier (π ∘ v) ξ‖^2 * (ξ (π d)).re =
      𝔼 i, 𝔼 j, (ξ (π (d + (v i - v j)))).re := by
  have hc (x : ℂ) : (‖x‖^2:ℝ) * (ξ (π d)).re =
      (x * conj x * ξ (π d)).re := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero]
  rw [hc, fiberMultiplier, map_expect, Finset.expect_mul,Finset.expect_mul,Complex.re_expect]
  refine expect_congr rfl fun i _ => ?_
  rw [mul_expect,expect_mul,Complex.re_expect]
  refine expect_congr rfl fun j _ => ?_
  rw [map_add,map_sub,AddChar.map_add_eq_mul,AddChar.map_sub_eq_div]
  simp only [Function.comp_apply]
  rw [div_eq_mul_inv, AddChar.inv_apply_eq_conj]
  congr 1
  ring

def preMoment (π : O →+ G) (v : I → O) (f : G → ℝ) (k : ℕ) (d : O) :=
  𝔼 ξ, ‖realTransform f ξ‖^2 *
    ((‖fiberMultiplier (π ∘ v) ξ‖^2)^k * (ξ (π d)).re)

lemma preMoment_zero (π : O →+ G) (v : I → O) (f : G → ℝ) (d : O) :
    preMoment π v f 0 d = ∑ y, f y * f (y + π d) := by
  refine Eq.trans ?_ (edge_orthogonality f f (π d))
  unfold preMoment
  refine expect_congr rfl fun ξ _ => ?_
  rw [pow_zero,one_mul,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

lemma preMoment_next (π : O →+ G) (v : I → O) (f : G → ℝ) (k : ℕ) (d : O) :
    preMoment π v f (k+1) d =
      𝔼 i, 𝔼 j, preMoment π v f k (d + (v i - v j)) := by
  have he (ξ : AddChar G ℂ) :
      (‖fiberMultiplier (π ∘ v) ξ‖^2)^(k+1) * (ξ (π d)).re =
      (‖fiberMultiplier (π ∘ v) ξ‖^2)^k *
        (𝔼 i, 𝔼 j, (ξ (π (d + (v i - v j)))).re) := by
    rw [pow_succ, mul_assoc, pre_average_sq]
  unfold preMoment
  simp_rw [he, Finset.mul_expect]
  rw [Finset.expect_comm]
  exact expect_congr rfl fun _ _ => Finset.expect_comm _ _ _

end

variable {m : ℕ} {z : O} {ε δ c C t : ℝ}
    (q : FiberShell m z ε δ c C t) (g : UnitGridChoice q)
    {I : Type*} [Fintype I] (v : I → O)
    {N : ℕ} [Fintype (Γ N)]

lemma preMoment_base (hn : g.n ≤ N) (k : Fin 5)
    (d : O) (hd : ht d ≤ 2*unitRoom (scaleT t)^2) :
    preMoment (gridMap N) v (q.F N k) 0 d =
      ∑ x ∈ q.cell, q.P k x * q.P k (x+d) := by
  rw [preMoment_zero]
  refine lift_product (gridMap N) q.cell (q.P k) (q.P k) (q.P_support k) d ?_
  intro x hx y hy he
  apply gridMap_eq_of_ht _ he
  rw [show y - (x+d) = (y-x)-d by ring]
  exact (ht_sub_le _ _).trans_lt ((add_le_add (coneCell_ht hy hx) hd).trans_lt
    (g.lo.trans_le (Nat.cast_le.mpr hn)))

lemma preMoment_equal [Fintype (Γ g.n)] (hn : g.n ≤ N) (k : Fin 5)
    {B : ℝ} (hv : ∀ i, ht (v i) ≤ B)
    (r : ℕ) (d : O) (hd : ht d + 2*r*B ≤ 2*unitRoom (scaleT t)^2) :
    preMoment (gridMap g.n) v (q.F g.n k) r d =
      preMoment (gridMap N) v (q.F N k) r d := by
  induction r generalizing d with
  | zero =>
    simp only [Nat.cast_zero,mul_zero,zero_mul,add_zero] at hd
    rw [preMoment_base q g v le_rfl k d hd, preMoment_base q g v hn k d hd]
  | succ r ih =>
    rw [preMoment_next,preMoment_next]
    refine expect_congr rfl fun i _ => expect_congr rfl fun j _ => ih _ ?_
    rw [Nat.cast_succ] at hd
    linarith only [hd,hv i,hv j,ht_add_le d (v i - v j),ht_sub_le (v i) (v j)]


section
variable {X Y : Type*} [Fintype X] [Fintype Y]
    {r : ℕ} {P H : X → ℝ} {Q B : Y → ℝ}
    (h : ∀ i ≤ r, (𝔼 x, P x * H x ^ i) = 𝔼 y, Q y * B y ^ i)
include h

lemma preMixed (i j : ℕ) (hij : i+j ≤ r) :
    (𝔼 x, P x * (H x ^ i * (1-H x)^j)) =
    𝔼 y, Q y * (B y ^ i * (1-B y)^j) := by
  induction j generalizing i with
  | zero => simpa using h i (by omega)
  | succ j ih =>
    have hh (x : ℝ) : x^i * (1-x)^(j+1) = x^i * (1-x)^j - x^(i+1) * (1-x)^j := by ring
    simp_rw [hh,mul_sub,expect_sub_distrib, ih i (by omega), ih (i+1) (by omega)]

lemma preArea (b : ℝ) :
    (𝔼 x, P x * Gate.area r b (H x)) =
    𝔼 y, Q y * Gate.area r b (B y) := by
  simp only [Gate.area,mul_sum,expect_sum_comm]
  refine sum_congr rfl fun i hi => ?_
  by_cases he : b*r ≤ i
  · simp only [ite_eq_left he,Gate.term,← mul_assoc _ _ (↑(r.choose i):ℝ),
      ← expect_mul]
    rw [preMixed h i (r-i) (Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi)) |>.le)]
  simp [he]

end


open Real

def bridgeOrder (t : ℝ) := ⌊t^100⌋₊

lemma bridgeOrder_bound (h : SlideReady m z δ t) :
    (bridgeOrder t:ℝ) * exp (0.0003 * slideBudget t) ≤ unitRoom (scaleT t)^2 := by
  refine le_trans ?_ (((slide_control_floor h.budget).2.2.1).trans h.room)
  have h₁ : (bridgeOrder t:ℝ) ≤ exp (slideBudget t / 10000) :=
    (Nat.floor_le (pow_nonneg h.pos.le 100)).trans h.large
  refine (mul_le_mul_of_nonneg_right h₁ (exp_pos _).le).trans ?_
  rw [← exp_add, exp_le_exp]
  linarith only [h.budget]

def preHeight (m : ℕ) (z : O) (t : ℝ) (n : ℕ) (i j : Fin 5) (ξ : AddChar (Γ n) ℂ) : ℝ :=
  ‖edgeSymbol (gridMap n) z (positions realPeriod) (unitPool m (scaleT t)) ξ i j‖

set_option maxRecDepth 4096 in
lemma preHeight_range (hm : 0 < m) (z : O) (t : ℝ) (n : ℕ) [Fintype (Γ n)]
    (i j : Fin 5) (ξ : AddChar (Γ n) ℂ) :
    preHeight m z t n i j ξ ∈ Set.Icc (0:ℝ) 1 := by
  rw [preHeight,edge_label_norm _ _ _ (unitPoolEquiv hm (scaleT t))]
  refine ⟨norm_nonneg _, (RCLike.norm_expect_le (K:=ℂ)).trans ?_⟩
  exact expect_le univ_nonempty fun _ _ => (AddChar.norm_apply _ _).le

set_option maxRecDepth 4096 in
set_option maxHeartbeats 700000 in
lemma pre_power [Fintype (Γ g.n)] (hm : 0 < m) (h : SlideReady m z δ t)
    (hn : g.n ≤ N) (i j k : Fin 5) (r : ℕ) (hr : r ≤ bridgeOrder t) :
    (𝔼 ξ, ‖realTransform (q.F g.n k) ξ‖^2 * ((preHeight m z t g.n i j ξ)^2)^r) =
    𝔼 ξ, ‖realTransform (q.F N k) ξ‖^2 * ((preHeight m z t N i j ξ)^2)^r := by
  let e := unitIndicesEquiv (unitRadius m (scaleT t))
  let u := fun w => unitFrequency m (z * direction i j) (e w)
  have hu : ∀ l, ht (u l) ≤ exp (0.0003 * slideBudget t) := fun l =>
    (h.labels i j _ (e l).property).trans (Nat.floor_le (exp_pos _).le)
  have hx : ht (0:O) + 2 * r * exp (0.0003 * slideBudget t) ≤ 2 * unitRoom (scaleT t)^2 := by
    rw [ht_zero,zero_add,mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hr) (exp_pos _).le).trans
        (bridgeOrder_bound h)) (by norm_num)
  have he := preMoment_equal q g u hn k hu r 0 hx
  simp only [preMoment,map_zero,AddChar.map_zero_eq_one,Complex.one_re,mul_one] at he
  simp only [preHeight,edge_label_norm _ _ _ (unitPoolEquiv hm (scaleT t))]
  exact he

end Aux
end
end Fifteen
end

-- PreTransfer
section
open Finset Filter Real
open scoped Classical ComplexConjugate BigOperators
namespace Fifteen
noncomputable section
namespace Aux
open Fifteen.ConeSelection

variable {a t : ℝ}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 700000 in
lemma bridge_decay (ht : 1000 ≤ t) (ha : 1/t ≤ a) :
    exp (-((a^2/2)^2)*(bridgeOrder t:ℝ)) ≤ (t^200)⁻¹ := by
  have ht' : 0 < t := by linarith
  have h₁ : 1 ≤ t := by linarith
  have ha' := (one_div_pos.mpr ht').trans_le ha
  have hb : 1 ≤ a^4*t^4 := by
    rw [← mul_pow]
    exact one_le_pow₀ ((div_le_iff₀ ht').mp ha)
  have hd : t^100 ≤ 2*(bridgeOrder t:ℝ) := by
    have he : t^100 < (bridgeOrder t:ℝ)+1 := Nat.lt_floor_add_one _
    have hf := le_self_pow₀ h₁ (by decide : 100 ≠ 0)
    linarith
  have h₂ : 2000*t ≤ a^4*t^100 := by
    calc
      _ ≤ t^2*t := mul_le_mul_of_nonneg_right (by nlinarith only [ht]) ht'.le
      _ = t^3 := by ring
      _ ≤ t^96 := pow_le_pow_right₀ h₁ (by decide)
      _ ≤ a^4*t^4*t^96 := le_mul_of_one_le_left (by positivity) hb
      _ = a^4*t^100 := by ring
  rw [neg_mul,exp_neg]
  rw [← one_div,← one_div]
  apply one_div_le_one_div_of_le (pow_pos ht' 200)
  rw [← log_le_log_iff (pow_pos ht' _) (exp_pos _),log_pow,log_exp,Nat.cast_ofNat]
  linarith only [ht,log_le_sub_one_of_pos ht',h₂,
    mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ a^4)]

lemma pre_gate_above (ht : 1000 ≤ t) (ha : 1/t ≤ a) (ha' : a ≤ 1/10)
    {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hs : 2*a ≤ x) :
    1/2 ≤ Gate.area (bridgeOrder t) (2*a^2) (x^2) := by
  have hp : 0 < a := (one_div_pos.mpr (by linarith : 0 < t)).trans_le ha
  have he : 2*a^2 ∈ Set.Icc (0:ℝ) 1 := ⟨by positivity, by nlinarith⟩
  have he' : x^2 ∈ Set.Icc (0:ℝ) 1 := ⟨by positivity,pow_le_one₀ hx.1 hx.2⟩
  have hl := (Gate.area_high he' he (by positivity : 0 ≤ a^2/2)
    (by nlinarith only [pow_le_pow_left₀ (by positivity) hs 2])).trans (bridge_decay ht ha)
  have hh : (t^200)⁻¹ ≤ 1/2 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num)
      ((by linarith : 2 ≤ t).trans (le_self_pow₀ (by linarith) (by decide)))
  linarith

lemma pre_gate_below (ht : 1000 ≤ t) (ha : 1/t ≤ a) (ha' : a ≤ 1/10)
    {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    Gate.area (bridgeOrder t) (2*a^2) (x^2) ≤ 2*Gate.gate (a^2/4) (x^2) + (t^200)⁻¹ := by
  have ht' : 0 < t := by linarith
  have hp : 0 < a := (one_div_pos.mpr ht').trans_le ha
  have he : 2*a^2 ∈ Set.Icc (0:ℝ) 1 := ⟨by positivity, by nlinarith⟩
  have he' : x^2 ∈ Set.Icc (0:ℝ) 1 := ⟨by positivity,pow_le_one₀ hx.1 hx.2⟩
  have h : Gate.Parameters (a^2/4) (x^2) := ⟨by positivity, by nlinarith, he'⟩
  by_cases h₀ : x ≤ a
  · apply le_trans _ (le_add_of_nonneg_left (mul_nonneg (by norm_num) h.bounds.1))
    exact (Gate.area_low he' he (by positivity : 0 ≤ a^2/2)
      (by nlinarith only [pow_le_pow_left₀ hx.1 h₀ 2])).trans (bridge_decay ht ha)
  apply le_trans (Gate.area_bounds he' _ _).2
  have hhigh := h.above (by nlinarith only [pow_le_pow_left₀ hp.le (le_of_not_ge h₀) 2])
  exact le_add_of_le_of_nonneg (by linarith) (by positivity)


variable {m N : ℕ} {z : O} {ε δ c C : ℝ}
    (q : FiberShell m z ε δ c C t) (g : UnitGridChoice q) [Fintype (Γ g.n)] [Fintype (Γ N)]

lemma pre_mass (hN : g.n ≤ N) (k : Fin 5) :
    (𝔼 ξ, ‖realTransform (q.F N k) ξ‖^2) ≤ totalMass (q.F g.n) := by
  have hq : Set.InjOn (gridMap N) (↑q.cell : Set O) := by
    intro x hx y hy he
    exact gridMap_eq_of_ht ((coneCell_ht hx hy).trans_lt
      ((lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) g.lo).trans_le
        (Nat.cast_le.mpr hN))) he
  rw [q.F_mass,← q.F_mass N,realTransform,fiber_fourier_parseval]
  simp only [Complex.norm_real, Real.norm_eq_abs,sq_abs]
  exact binary_mass _ (q.F_indicator hq) _

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma pre_transfer (hm : 0 < m) (h : SlideReady m z δ t) (hN : g.n ≤ N)
    (ht : 1000 ≤ t) (ha : 1/t ≤ a) (ha' : a ≤ 1/10) (i j k : Fin 5) :
    upperMass (fun ξ => ‖realTransform (q.F g.n k) ξ‖^2) (preHeight m z t g.n i j) (2*a) ≤
      4 * gateMass (q.slideSource N k) (preHeight m z t N i j) a +
        2 * (t^200)⁻¹ * totalMass (q.F g.n) := by
  let B := fun x => Gate.area (bridgeOrder t) (2*a^2) (x^2)
  have he : (𝔼 ξ, ‖realTransform (q.F g.n k) ξ‖^2 * B (preHeight m z t g.n i j ξ)) =
      𝔼 ξ, ‖realTransform (q.F N k) ξ‖^2 * B (preHeight m z t N i j ξ) :=
    preArea (P := fun ξ => ‖realTransform (q.F g.n k) ξ‖^2)
      (H := fun ξ => (preHeight m z t g.n i j ξ)^2)
      (Q := fun ξ => ‖realTransform (q.F N k) ξ‖^2)
      (B := fun ξ => (preHeight m z t N i j ξ)^2)
      (pre_power q g hm h hN i j k) _
  apply le_trans (b := 2 * (𝔼 ξ, ‖realTransform (q.F g.n k) ξ‖^2 *
      B (preHeight m z t g.n i j ξ)))
  · rw [upperMass,mul_expect]
    refine expect_le_expect fun ξ _ => ?_
    have hx := preHeight_range hm z t g.n i j ξ
    unfold B
    split
    · next hξ =>
      nlinarith only [mul_le_mul_of_nonneg_left (pre_gate_above ht ha ha' hx hξ)
        (sq_nonneg (‖realTransform (q.F g.n k) ξ‖))]
    exact mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _)
      (Gate.area_bounds ⟨sq_nonneg _,pow_le_one₀ hx.1 hx.2⟩ _ _).1)
  rw [he]
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left (pre_mass q g hN k)
    (by have hp := h.pos; positivity)))
  rw [gateMass, mul_expect,mul_expect,mul_expect,← expect_add_distrib]
  refine expect_le_expect fun ξ _ => ?_
  change 2 * (‖realTransform (q.F N k) ξ‖^2 * Gate.area _ _ _) ≤
    4 * (Gate.gate _ _ * ‖realTransform (q.F N k) ξ‖^2) +
      2 * (t^200)⁻¹ * ‖realTransform (q.F N k) ξ‖^2
  linarith only [mul_le_mul_of_nonneg_left
    (pre_gate_below ht ha ha' (preHeight_range hm z t N i j ξ))
    (sq_nonneg (‖realTransform (q.F N k) ξ‖))]

end Aux
end
end Fifteen
end

-- PreScalar
section
open Finset Filter Real
open scoped Classical BigOperators
namespace Fifteen
noncomputable section
namespace Aux

def fourthRoot (x : ℝ) := sqrt (sqrt x)

lemma fourthRoot_mono : Monotone fourthRoot := fun _ _ h =>
  sqrt_le_sqrt (sqrt_le_sqrt h)

lemma fourthRoot_pos {x : ℝ} (hx : 0 < x) : 0 < fourthRoot x :=
  sqrt_pos.mpr (sqrt_pos.mpr hx)

lemma fourthRoot_pow {x : ℝ} (hx : 0 ≤ x) : fourthRoot x ^ 4 = x := by
  rw [fourthRoot, show 4=2*2 by rfl,pow_mul,sq_sqrt (sqrt_nonneg _),sq_sqrt hx]

lemma fourthRoot_double {x : ℝ} (hx : 0 ≤ x) :
    1.1 * fourthRoot x ≤ fourthRoot (2*x) := by
  apply le_of_sq_le_sq _ (sqrt_nonneg _)
  rw [mul_pow,fourthRoot,sq_sqrt (sqrt_nonneg _),sq_sqrt (sqrt_nonneg _)]
  apply le_of_sq_le_sq _ (sqrt_nonneg _)
  rw [mul_pow,sq_sqrt hx,sq_sqrt (by positivity)]
  linarith

def preCost (D E : ℝ) := 60 + 160*D*E

variable {a X V M L R P D E Y : ℝ}

set_option maxHeartbeats 500000 in
lemma pre_scalar (hD : 0 < D) (hE : 0 < E) (hR : 0 < R) (hL : 0 < L)
    (hP : 0 ≤ P) (hM : 0 ≤ M) (ha : 0 < a) (hu : a ≤ 1) (hX : 0 ≤ X)
    (h₁ : X^2 ≤ D * (R / (sqrt (a/2) * L)) * M * V)
    (h₂ : R * V ≤ E / sqrt (sqrt a) * P * L * (X + P*M))
    (hY : Y ≤ 4*X + 2*P*M) :
    10*a * Y ≤ preCost D E * (P*M) * fourthRoot (10*a) := by
  have hF := fourthRoot_pos ha
  have h₀ : fourthRoot a ≤ 1 := sqrt_le_one.mpr (sqrt_le_one.mpr hu)
  have hx : fourthRoot a ^ 3 * X ≤ (1+4*D*E) * (P*M) := by
    rcases le_or_gt X (P*M) with h|h
    · exact (mul_le_of_le_one_left hX (pow_le_one₀ hF.le h₀)).trans
        (h.trans (le_mul_of_one_le_left (by positivity) (by exact le_add_of_nonneg_right (by positivity))))
    have h₃ := (mul_le_mul_of_nonneg_left h₁ hR.le).trans
      ((le_of_eq (show R*(D * (R / (sqrt (a/2) * L)) * M * V) =
        D * (R / (sqrt (a/2) * L)) * M * (R*V) by ring)).trans
        (mul_le_mul_of_nonneg_left h₂ (by positivity)))
    have hs : fourthRoot a ^ 2 ≤ 2 * sqrt (a/2) := by
      rw [fourthRoot,sq_sqrt (sqrt_nonneg _)]
      apply le_of_sq_le_sq _ (by positivity)
      rw [sq_sqrt ha.le,mul_pow,sq_sqrt (by positivity)]
      linarith
    have h₄ : fourthRoot a * sqrt (a/2) * X^2 ≤ D * E * (P*M) * (X+P*M) := by
      unfold fourthRoot
      field_simp at h₃
      linarith only [h₃]
    have hx : 0 < X := (mul_nonneg hP hM).trans_lt h
    apply le_of_mul_le_mul_right _ hx
    linarith only [mul_le_mul_of_nonneg_right hs (mul_nonneg hF.le (sq_nonneg X)),h₄,
      mul_le_mul_of_nonneg_left h.le (by positivity : 0 ≤ D*E*(P*M)),
      mul_nonneg (mul_nonneg hP hM) hx.le]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (fourthRoot_mono
    (by linarith : a ≤ 10*a)) (by unfold preCost; positivity))
  have h₄ : a ≤ fourthRoot a := (fourthRoot_pow ha.le).symm.trans_le
    (pow_le_of_le_one hF.le h₀ (by decide))
  have h₅ := mul_le_mul_of_nonneg_left hx hF.le
  rw [← mul_assoc,← pow_succ',fourthRoot_pow ha.le] at h₅
  unfold preCost
  linarith only [mul_le_mul_of_nonneg_left hY ha.le,h₅,
    mul_le_mul_of_nonneg_right h₄ (mul_nonneg hP hM)]


open Fifteen.ConeSelection
variable {m : ℕ} {z : O} {ε δ c C t : ℝ} (q : FiberShell m z ε δ c C t)
    (g : UnitGridChoice q) [Fintype (Γ g.n)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
lemma pre_point (hm : 0 < m) (ht : 1000 ≤ t) (hs : SlideReady m z δ t)
    (h₀ : 1/t ≤ midCut t / 10) (h₁ : (t^200)⁻¹ ≤ q.density)
    (hD : 0 < D) (hE : 0 < E) (hw : WideBound q D) (hp : PreScreen q g E)
    (x : ℝ) (hx : midCut t ≤ x) (hu : x ≤ 1) (i j : Fin 5) (hij : i ≠ j) (k : Fin 5) :
    x * upperMass (fun ξ => ‖realTransform (q.F g.n k) ξ‖^2)
      (fun ξ => ‖edgeSymbol (gridMap g.n) z (positions realPeriod)
        (unitPool m (scaleT t)) ξ i j‖) (x/5) ≤
      preCost D E * (q.density * totalMass (q.F g.n)) * fourthRoot x := by
  let a := x/10
  have ha : midCut t/10 ≤ a := by unfold a; linarith
  have ht' := hs.pos
  have ha₀ : 0 < a := (one_div_pos.mpr ht').trans_le (h₀.trans ha)
  have ha₁ : a ≤ 1/10 := by unfold a; linarith
  have ha₂ : a ≤ 1 := by linarith
  obtain ⟨N,hN,hn,_,W,hW,J,hJ,hj,hcost⟩ := hp a ha ha₂ i j hij k
  let f := q.slideSource N k
  let H := preHeight m z t N i j
  let V := ∑ y, ‖J y * auxGate q N i j k a y‖^2
  have hh : ∀ ξ, H ξ ∈ Set.Icc (0:ℝ) 1 := preHeight_range hm _ _ _ _ _
  have hw' := hw g N hn W hW (a/2) (by linarith) (by linarith) i j hij k
  rw [q.F_mass, ← q.F_mass g.n] at hw' hcost
  have hb := gateSource_energy f hh ha₀ ha₂
  have hX := (sum_nonneg fun _ _ => sq_nonneg _).trans hb
  have hP := (q.density_pos hs.scale).le
  have hM : 0 ≤ totalMass (q.F g.n) := le_trans (sum_nonneg fun _ _ => sq_nonneg _)
    (binary_mass _ (q.F_indicator (q.cell_injective g.inj)) 0)
  have hL : 0 < t^100 := pow_pos ht' _
  have hR : 0 < highStart t :=
    (mul_pos (by norm_num : (0:ℝ) < 1000000) (log_pos (one_lt_pow₀ (by linarith) (by decide))))
      |>.trans_le (highStart_bounds hs.loglarge).1
  have heq : x = 10*a := by unfold a; ring
  rw [heq,show 10*a/5 = 2*a by ring]
  refine pre_scalar (X:=gateMass f H a) (V:=V) hD hE hR hL hP hM ha₀ ha₂ hX ?_ ?_ ?_
  · exact (gateMass_cauchy f hh ha₀ ha₂ W J hJ hj).trans
      (mul_le_mul_of_nonneg_right hw' (sum_nonneg fun _ _ => sq_nonneg _))
  · exact hcost.trans (mul_le_mul_of_nonneg_left (add_le_add hb le_rfl) (by positivity))
  exact (pre_transfer q g hm hs hn ht (h₀.trans ha) ha₁ i j k).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 2)) hM))

end Aux
end
end Fifteen
end

-- PreBridge
section
open Finset Filter Real
open scoped Classical BigOperators
namespace Fifteen
noncomputable section
namespace Aux
open Fifteen.ConeSelection

lemma bridge_sequence (f : ℝ → ℝ) {d θ B : ℝ} (hd : 0 ≤ d) (hB : 0 ≤ B)
    (hm : ∀ u v, d ≤ u → u ≤ v → v ≤ θ → v ≤ 2*u →
      f u ≤ f v + 432 * (B * fourthRoot u))
    (he : d ≤ θ) (n : ℕ) (hn : θ ≤ d * 2^n) :
    f d ≤ f θ + 4320 * B * (2*fourthRoot θ - fourthRoot d) := by
  induction n generalizing d with
  | zero =>
    rw [pow_zero,mul_one] at hn
    rw [he.antisymm hn,show 2*fourthRoot θ - fourthRoot θ = fourthRoot θ by ring]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) (sqrt_nonneg _))
  | succ n ih =>
    rcases le_or_gt θ (2*d) with h|h
    · have hx := hm d θ le_rfl he le_rfl h
      have h₀ := mul_le_mul_of_nonneg_left (fourthRoot_mono he) hB
      have h₁ := mul_nonneg hB (show 0 ≤ fourthRoot d from sqrt_nonneg _)
      linarith only [hx,h₀,h₁]
    have hx := hm d (2*d) le_rfl (by linarith) h.le le_rfl
    have hi := ih (d:=2*d) (by positivity) (fun u v hu => hm u v (by linarith)) h.le
      (hn.trans_eq (by rw [pow_succ]; ring))
    have hf := mul_le_mul_of_nonneg_left (fourthRoot_double hd) hB
    linarith only [hx,hi,hf]

lemma bridge_cut {D E : ℝ} (hD : 0 < D) (hE : 0 < E) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ 8640 * preCost D E * fourthRoot θ ≤ 0.01 := by
  let A := 8640 * preCost D E
  have hp : 0 < A := by unfold A preCost; positivity
  let u := min 1 (0.01/A)
  have hu : 0 < u := by unfold u; positivity
  refine ⟨u^4,by positivity,pow_le_one₀ hu.le (min_le_left _ _),?_⟩
  have he : fourthRoot (u^4) = u := by
    rw [fourthRoot,show 4=2*2 by rfl,pow_mul,sqrt_sq (by positivity),sqrt_sq hu.le]
  rw [he,mul_comm]
  exact (le_div_iff₀ hp).mp (min_le_right _ _)

variable {m : ℕ} {z : O} {ε δ c C t D E θ : ℝ}

lemma bridge_scales (m : ℕ) (hz : z ≠ 0) (hθ : 0 < θ) :
    ∀ᶠ t : ℝ in atTop, 1000 ≤ t ∧ 0 < midCut t ∧ midCut t ≤ θ ∧
      1/t ≤ midCut t/10 ∧ ∀ q : FiberShell m z ε δ c C t, (t^200)⁻¹ ≤ q.density := by
  obtain ⟨r,_,hr,_,hs⟩ := scaleT_density m hz
  have he : Tendsto (fun t => highWidth t ^ 40) atTop atTop :=
    (tendsto_pow_atTop (by decide : 40 ≠ 0)).comp
      ((tendsto_pow_atTop (by decide : 10 ≠ 0)).comp tendsto_log_atTop)
  filter_upwards [eventually_ge_atTop (1000:ℝ),band_cheap, hs,
    tendsto_log_atTop.eventually (eventually_ge_atTop 1), he.eventually (eventually_ge_atTop (1/θ)),
    eventually_ge_atTop (1/r)] with t ht hh hp hl hx hr'
  have ht' : 0 < t := by linarith
  have hw : 0 < highWidth t ^ 40 := by unfold highWidth; positivity
  have hc : midCut t ≤ θ := by
    rw [midCut, ← one_div, div_le_iff₀ hw,mul_comm]
    exact (div_le_iff₀ hθ).mp hx
  refine ⟨ht,inv_pos.mpr hw,hc,?_,?_⟩
  · rw [midCut,← one_div,div_div]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  intro q
  have hq := (hp q).1
  have h₀ : 1 ≤ r*t^100 := by
    rw [mul_comm]
    exact (div_le_iff₀ hr).mp (hr'.trans (le_self_pow₀ (by linarith) (by decide)))
  have h₁ := le_mul_of_one_le_right hr.le (one_le_sqrt.mpr hl)
  rw [← one_div,div_le_iff₀ (by positivity),show 200=100+100 by rfl,pow_add,← mul_assoc]
  exact h₀.trans (mul_le_mul_of_nonneg_right (h₁.trans hq) (by positivity))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
lemma make_bridge (hm : 0 < m) (ht : 1000 ≤ t) (hs : SlideReady m z δ t)
    (hd : 0 < midCut t) (hd' : midCut t ≤ θ) (hθ : θ ≤ 1)
    (h₀ : 1/t ≤ midCut t / 10) (hD : 0 < D) (hE : 0 < E)
    (hcost : 8640 * preCost D E * fourthRoot θ ≤ 0.01)
    (q : FiberShell m z ε δ c C t) (g : UnitGridChoice q) [Fintype (Γ g.n)]
    (h₁ : (t^200)⁻¹ ≤ q.density) (hw : WideBound q D) (hp : PreScreen q g E) :
    Bridge q g θ := by
  let M := q.density * totalMass (q.F g.n)
  have hM : 0 ≤ M := mul_nonneg (q.density_pos hs.scale).le
    (le_trans (sum_nonneg fun _ _ => sq_nonneg _)
      (binary_mass _ (q.F_indicator (q.cell_injective g.inj)) 0))
  have hb : 0 ≤ preCost D E * M := by unfold preCost; positivity
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (θ/midCut t) (by norm_num : (1:ℝ)<2)
  have hc : θ ≤ midCut t * 2^n := by rw [mul_comm]; exact ((div_lt_iff₀ hd).mp hn).le
  refine le_trans (bridge_sequence (tail q g) hd.le hb ?_ hd' n hc) ?_
  · intro u v hu huv hv hv'
    exact highLoss_step _ _ _ _ _ (hd.le.trans hu) hv'
      (mul_nonneg hb (sqrt_nonneg _)) (pre_point q g hm ht hs h₀ h₁ hD hE hw hp
        u hu ((by linarith : u ≤ θ).trans hθ))
  refine add_le_add le_rfl ?_
  have hP := mul_le_mul_of_nonneg_right hcost hM
  have hF := mul_nonneg hb (show 0 ≤ fourthRoot (midCut t) from sqrt_nonneg _)
  unfold M at *
  linarith only [hP,hF]

set_option maxRecDepth 4096 in
theorem bridge_eventually (E : ℝ) (hE : 0 < E) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ ∀ {m : ℕ} {z : O} {ε δ c C : ℝ}, 0 < m → z ≠ 0 →
      0 < ε → ε ≤ 1/1000 → 0 < δ → 0 < c →
      ∀ᶠ t in atTop, Good t → ∀ (q : FiberShell m z ε δ c C t)
        (g : UnitGridChoice q) [Fintype (Γ g.n)], PreScreen q g E → Bridge q g θ := by
  obtain ⟨D,hD,hw⟩ := wide_bound_eventually
  obtain ⟨θ,hθ,hθ',hh⟩ := bridge_cut hD hE
  refine ⟨θ,hθ,hθ',?_⟩
  intro m z ε δ c C hm hz he he' hδ hc
  filter_upwards [hw (C:=C) hm hz he he' hδ hc,slideReady_eventually hm z hδ,
    bridge_scales (ε:=ε) (δ:=δ) (c:=c) (C:=C) m hz hθ] with t ha hs hb hg q g _ hp
  obtain ⟨ht,hd,hd',h₀,h₁⟩ := hb
  exact make_bridge hm ht hs hd hd' hθ' h₀ hD hE hh q g (h₁ q) (ha hg q) hp

end Aux
end
end Fifteen
end
