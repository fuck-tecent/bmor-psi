import Conjectures.Goldbach.AgocHighdegZzetaSevenAllspaceUniversalConjecture.Part024
import Conjectures.Goldbach.AgocHighdegZzetaSevenAllspaceUniversalConjecture.Part001
import Conjectures.Goldbach.AgocHighdegZzetaSevenAllspaceUniversalConjecture.Part016
import Conjectures.Goldbach.AgocHighdegZzetaSevenAllspaceUniversalConjecture.Part020
import Conjectures.Goldbach.AgocHighdegZzetaSevenAllspaceUniversalConjecture.Part015

-- PreGate
section
open Finset Filter Real
open scoped Classical ComplexConjugate BigOperators
namespace Seven
noncomputable section
namespace Aux
open ConeSelection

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
end Seven
end

-- PreMoment
section
open Finset Filter CMGold
open scoped Classical ComplexConjugate BigOperators
namespace Seven
noncomputable section
namespace Aux
open ConeSelection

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

lemma preMoment_base (hn : g.n ≤ N) (k : Fin 6)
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

lemma preMoment_equal [Fintype (Γ g.n)] (hn : g.n ≤ N) (k : Fin 6)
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

def preHeight (m : ℕ) (z : O) (t : ℝ) (n : ℕ) (i j : Fin 6) (ξ : AddChar (Γ n) ℂ) : ℝ :=
  ‖edgeSymbol (gridMap n) z (positions realPeriod) (unitPool m (scaleT t)) ξ i j‖

set_option maxRecDepth 4096 in
lemma preHeight_range (hm : 0 < m) (z : O) (t : ℝ) (n : ℕ) [Fintype (Γ n)]
    (i j : Fin 6) (ξ : AddChar (Γ n) ℂ) :
    preHeight m z t n i j ξ ∈ Set.Icc (0:ℝ) 1 := by
  rw [preHeight,edge_label_norm _ _ _ (unitPoolEquiv hm (scaleT t))]
  refine ⟨norm_nonneg _, (RCLike.norm_expect_le (K:=ℂ)).trans ?_⟩
  exact expect_le univ_nonempty fun _ _ => (AddChar.norm_apply _ _).le

set_option maxRecDepth 4096 in
set_option maxHeartbeats 700000 in
lemma pre_power [Fintype (Γ g.n)] (hm : 0 < m) (h : SlideReady m z δ t)
    (hn : g.n ≤ N) (i j k : Fin 6) (r : ℕ) (hr : r ≤ bridgeOrder t) :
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
end Seven
end

-- PreTransfer
section
open Finset Filter Real
open scoped Classical ComplexConjugate BigOperators
namespace Seven
noncomputable section
namespace Aux
open ConeSelection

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

lemma pre_mass (hN : g.n ≤ N) (k : Fin 6) :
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
    (ht : 1000 ≤ t) (ha : 1/t ≤ a) (ha' : a ≤ 1/10) (i j k : Fin 6) :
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
end Seven
end

-- PreScalar
section
open Finset Filter Real
open scoped Classical BigOperators
namespace Seven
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


open ConeSelection
variable {m : ℕ} {z : O} {ε δ c C t : ℝ} (q : FiberShell m z ε δ c C t)
    (g : UnitGridChoice q) [Fintype (Γ g.n)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
lemma pre_point (hm : 0 < m) (ht : 1000 ≤ t) (hs : SlideReady m z δ t)
    (h₀ : 1/t ≤ midCut t / 10) (h₁ : (t^200)⁻¹ ≤ q.density)
    (hD : 0 < D) (hE : 0 < E) (hw : WideBound q D) (hp : PreScreen q g E)
    (x : ℝ) (hx : midCut t ≤ x) (hu : x ≤ 1) (i j : Fin 6) (hij : i ≠ j) (k : Fin 6) :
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
end Seven
end

-- PreBridge
section
open Finset Filter Real
open scoped Classical BigOperators
namespace Seven
noncomputable section
namespace Aux
open ConeSelection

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
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ 8640 * preCost D E * fourthRoot θ ≤ 0.05 := by
  let A := 8640 * preCost D E
  have hp : 0 < A := by unfold A preCost; positivity
  let u := min 1 (0.05/A)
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
    (hcost : 8640 * preCost D E * fourthRoot θ ≤ 0.05)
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
end Seven
end

-- WindowSample
section
open Filter Finset NumberField CMGold
open scoped Classical BigOperators
namespace Seven
noncomputable section
namespace Window

variable {I J Ω G : Type*} [Fintype I] [Fintype J] [Fintype Ω] [Nonempty Ω]

def prob {α : Type*} [Fintype α] (p : α → Prop) : ℝ :=
  𝔼 x, if p x then (1:ℝ) else 0

omit [Nonempty Ω] in
lemma prob_mono {p q : Ω → Prop} (h : ∀ x, p x → q x) :
    prob p ≤ prob q := by
  refine expect_le_expect fun x _ => ?_
  by_cases hp : p x
  · simp [hp,h x hp]
  simp [hp]
  split <;> norm_num

omit [Nonempty Ω] in
lemma prob_union {ι : Type*} (s : Finset ι) (p : ι → Ω → Prop)
    {q : Ω → Prop} (h : ∀ x, q x → ∃ i ∈ s, p i x)
    {r : ℝ} (hr : ∀ i ∈ s, prob (p i) ≤ r) : prob q ≤ s.card * r := by
  have h₁ : prob q ≤ ∑ i ∈ s, prob (p i) := by
    rw [prob]
    simp only [prob,← expect_sum_comm]
    refine expect_le_expect fun x _ => ?_
    have hn (i : ι) : 0 ≤ if p i x then (1:ℝ) else 0 := by split <;> norm_num
    split
    · rename_i hx
      obtain ⟨i,hi,hp⟩ := h x hx
      simpa only [ite_eq_left hp] using (single_le_sum (f := fun i =>
        if p i x then (1:ℝ) else 0) (fun i _ => hn i) hi)
    · exact sum_nonneg fun i _ => hn i
  exact h₁.trans ((sum_le_sum hr).trans_eq (by rw [sum_const,nsmul_eq_mul]))

lemma expect_prod {A B : Type*} [Fintype A] [Fintype B] (f : A × B → ℝ) :
    (𝔼 p, f p) = 𝔼 a, 𝔼 b, f (a,b) := by
  simp only [Fintype.expect_eq_sum_div_card,Fintype.sum_prod_type,Fintype.card_prod,
    Nat.cast_mul,← sum_div]
  rw [div_div,mul_comm]

lemma resample [DecidableEq I] (i : I) (f : (I → Ω) → ℝ) :
    (𝔼 x, f x) = 𝔼 x, 𝔼 y, f (Function.update x i y) := by
  let τ : ((I → Ω) × Ω) → ((I → Ω) × Ω) :=
    fun p => (Function.update p.1 i p.2, p.1 i)
  have he : Function.Involutive τ := by
    rintro ⟨x,y⟩
    simp [τ,Function.update_idem]
  let e : ((I → Ω) × Ω) ≃ ((I → Ω) × Ω) := ⟨τ,τ,he,he⟩
  have h := e.sum_comp (fun p => f p.1)
  have h' : (𝔼 p : (I → Ω) × Ω, f (e p).1) = 𝔼 p : (I → Ω) × Ω, f p.1 := by
    rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,h]
  rw [expect_prod,expect_prod] at h'
  simp only [Fintype.expect_const] at h'
  exact h'.symm

omit [Nonempty Ω] in
lemma expect_indep [DecidableEq I] (f : I → Ω → ℝ) :
    (𝔼 x : I → Ω, ∏ i, f i (x i)) = ∏ i, 𝔼 y, f i y := by
  simp only [Fintype.expect_eq_sum_div_card,prod_div_distrib,Fintype.prod_sum,
    Fintype.card_fun,Nat.cast_pow,prod_const,card_univ]

variable [DecidableEq I] [AddCommGroup G]

lemma signed_prob (g : Ω → G) {r : ℝ}
    (h : ∀ b, prob (fun x => g x = b) ≤ r)
    (p q : Finset I) (hp : p.Nonempty) (hd : Disjoint p q) :
    prob (fun x : I → Ω => ∑ i ∈ p, g (x i) = ∑ i ∈ q, g (x i)) ≤ r := by
  obtain ⟨i,hi⟩ := hp
  have hq := disjoint_left.mp hd hi
  rw [prob,resample i]
  refine expect_le univ_nonempty fun x _ => ?_
  let b := (∑ j ∈ q, g (x j)) - ∑ j ∈ p.erase i, g (x j)
  refine le_trans ?_ (h b)
  unfold prob
  refine expect_le_expect fun y _ => ?_
  have he (u : Finset I) (hu : i ∉ u) :
      ∑ j ∈ u, g (Function.update x i y j) = ∑ j ∈ u, g (x j) :=
    sum_congr rfl fun j hj => by
      rw [Function.update_of_ne (by rintro rfl; exact hu hj)]
  have hh : (∑ j ∈ p, g (Function.update x i y j)) =
      g y + ∑ j ∈ p.erase i, g (x j) := by
    rw [← add_sum_erase p (fun j => g (Function.update x i y j)) hi,
      Function.update_self,he _ (notMem_erase _ _)]
  simp only [hh,he q hq,← eq_sub_iff_add_eq,b,le_refl]

lemma free_prob (g : Ω → G) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ b, prob (fun x => g x = b) ≤ r) :
    prob (fun x : I → Ω => ¬sparseFree univ (g ∘ x)) ≤
      4 ^ Fintype.card I * r := by
  let f (p : Finset I × Finset I) (x : I → Ω) :=
    p.1.Nonempty ∧ Disjoint p.1 p.2 ∧ (∑ i ∈ p.1, g (x i)) = ∑ i ∈ p.2, g (x i)
  have hh (x : I → Ω) (hx : ¬sparseFree univ (g ∘ x)) : ∃ i ∈ univ, f i x := by
    unfold sparseFree at hx
    push Not at hx
    obtain ⟨t,_,ht,p,hp,he⟩ := hx
    by_cases hn : p.Nonempty
    · exact ⟨(p,t\p),mem_univ _,hn,disjoint_left.mpr (fun i hi hj => (mem_sdiff.mp hj).2 hi),he⟩
    rw [not_nonempty_iff_eq_empty.mp hn,sdiff_empty] at he
    exact ⟨(t,∅),mem_univ _,ht,disjoint_empty_right _,he.symm⟩
  refine (prob_union univ f hh (r := r) ?_).trans_eq ?_
  · rintro ⟨p,q⟩ _
    by_cases hp : p.Nonempty ∧ Disjoint p q
    · exact (prob_mono (fun _ h => h.2.2)).trans (signed_prob g h p q hp.1 hp.2)
    have hz (x : I → Ω) : ¬ f (p,q) x := fun hf => hp ⟨hf.1,hf.2.1⟩
    simpa only [prob,hz,ite_false,Fintype.expect_const] using hr
  simp only [card_univ,Fintype.card_prod,Fintype.card_finset,Nat.cast_mul,Nat.cast_pow,
    Nat.cast_ofNat,← mul_pow]
  norm_num

lemma prob_indep [DecidableEq J] (p : Ω → Prop) (s : Finset J) :
    prob (fun x : J → Ω => ∀ i ∈ s, p (x i)) = prob p ^ s.card := by
  let f (i : J) (y : Ω) : ℝ := if i ∈ s then (if p y then 1 else 0) else 1
  have hm (x : J → Ω) :
      (if ∀ i ∈ s, p (x i) then (1:ℝ) else 0) = ∏ i, f i (x i) := by
    split
    · rename_i h
      exact (prod_eq_one fun i _ => by unfold f; split <;> simp_all).symm
    · rename_i h
      push Not at h
      obtain ⟨i,hi,hp⟩ := h
      exact (prod_eq_zero (mem_univ i) (by simp [f,hi,hp])).symm
  have he (i : J) : (𝔼 y, f i y) = if i ∈ s then prob p else 1 := by
    by_cases h : i ∈ s <;> simp [f,h,prob]
  refine Eq.trans (b := (𝔼 x : J → Ω, ∏ i, f i (x i)))
    (expect_congr rfl (fun x _ => by rw [← hm]; split <;> simp_all)) ?_
  rw [expect_indep]
  simp_rw [he]
  rw [← prod_filter,filter_mem_eq_inter,univ_inter,prod_const]

lemma prob_many [DecidableEq J] (p : Ω → Prop) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hp : prob p ≤ r) (n : ℕ) :
    prob (fun x : J → Ω => n ≤ #{j | p (x j)}) ≤ 2^Fintype.card J * r^n := by
  let f (s : Finset J) (x : J → Ω) := n ≤ s.card ∧ ∀ j ∈ s, p (x j)
  refine (prob_union univ f (fun x hx => ⟨_,mem_univ _,hx,fun j hj => (mem_filter.mp hj).2⟩)
    (r := r^n) ?_).trans_eq ?_
  · intro s _
    by_cases h : n ≤ s.card
    · refine (prob_mono (q := fun x : J → Ω => ∀ j ∈ s, p (x j)) (fun _ h => h.2)).trans ?_
      rw [prob_indep]
      refine (pow_le_pow_left₀ ?_ hp _).trans (pow_le_pow_of_le_one hr hr' h)
      exact expect_nonneg fun x _ => by split <;> norm_num
    simp [f,h,prob]
    positivity
  rw [card_univ,Fintype.card_finset,Nat.cast_pow,Nat.cast_ofNat]

def sparseBlock (g : Ω → G) (x : I → Ω) : Prop := sparseFree univ (g ∘ x)

abbrev Batch (r : ℕ) (Ω : Type*) := Fin (r^24) → Fin r → Ω

def blockBad (g : Ω → G) (x : I → Ω) : Prop := ¬sparseBlock g x

def fails (r : ℕ) (g : Ω → G) (x : Batch r Ω) : Prop :=
  r^23 ≤ #{j | blockBad g (x j)}

open Real

theorem fails_bound {r : ℕ} (hr : 100 ≤ (r:ℝ)) (g : Ω → G)
    (h : ∀ b, prob (fun x => g x = b) ≤ 2 * exp (-(r:ℝ)^2)) :
    prob (fails r g) ≤ exp (-((r:ℝ)^25 / 4)) := by
  have h₁ : prob (fun x : Fin r → Ω => blockBad g x) ≤ exp (-((r:ℝ)^2/2)) := by
    refine (free_prob g (by positivity) h).trans ?_
    rw [Fintype.card_fin]
    have h₂ : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
    have h₄ : (4:ℝ) ≤ exp 2 := by
      rw [show (2:ℝ) = 1+1 by norm_num,exp_add]
      nlinarith
    refine (mul_le_mul (pow_le_pow_left₀ (by positivity) h₄ r)
      (mul_le_mul_of_nonneg_right h₂ (exp_pos _).le) (by positivity) (by positivity)).trans ?_
    rw [← exp_nat_mul,← exp_add,← exp_add,exp_le_exp]
    nlinarith
  have h₂ : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
  have hmany := prob_many (J := Fin (r^24)) _ (exp_pos _).le
    (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))) h₁ (r^23)
  refine hmany.trans ?_
  rw [Fintype.card_fin]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h₂ (r^24))
    (by positivity)).trans ?_
  rw [← exp_nat_mul,← exp_nat_mul,← exp_add,exp_le_exp]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left hr (show 0 ≤ (r:ℝ)^24 by positivity),
    show 0 ≤ (r:ℝ)^24 by positivity]

theorem failures_union {r : ℕ} (hr : 100 ≤ (r:ℝ)) {α : Type*}
    (s : Finset α) (G : α → Type*) [∀ i, AddCommGroup (G i)] (g : ∀ i, Ω → G i)
    (hc : (s.card:ℝ) ≤ exp (20*(r:ℝ)^4))
    (h : ∀ i ∈ s, ∀ b, prob (fun x => g i x = b) ≤ 2 * exp (-(r:ℝ)^2)) :
    prob (fun x : Batch r Ω => ∃ i ∈ s, fails r (g i) x) ≤ exp (-(r:ℝ)^4) := by
  refine (prob_union s (fun i => fails r (g i)) (fun _ h => h)
    (fun i hi => fails_bound hr _ (h i hi))).trans ?_
  refine (mul_le_mul_of_nonneg_right hc (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  have h₁ : (r:ℝ)^5 ≤ (r:ℝ)^25 :=
    pow_le_pow_right₀ (by linarith : 1 ≤ (r:ℝ)) (by decide)
  linarith [mul_le_mul_of_nonneg_right hr (show 0 ≤ (r:ℝ)^4 by positivity),
    show 0 ≤ (r:ℝ)^4 by positivity]

end Window
end
end Seven
end

-- WindowMoment
section
open Filter Finset NumberField CMGold
open scoped Classical BigOperators
namespace Seven
noncomputable section
namespace Window

variable {I G : Type*} [Fintype I] [Fintype G] [AddCommGroup G]

lemma norm_pow_expect [Nonempty I] (z : I → ℂ) (k : ℕ) :
    ‖𝔼 i, z i‖^k ≤ 𝔼 i, ‖z i‖^k := by
  refine (pow_le_pow_left₀ (by positivity) (RCLike.norm_expect_le (K := ℂ)) _).trans ?_
  have hi : (Fintype.card I:ℝ) ≠ 0 := by positivity
  have h := Real.pow_arith_mean_le_arith_mean_pow univ
    (fun _ : I => (Fintype.card I:ℝ)⁻¹) (fun i => ‖z i‖) (fun _ _ => by positivity)
    (by rw [sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀ hi]) (fun _ _ => norm_nonneg _) k
  simpa only [inv_mul_eq_div,← sum_div,Fintype.expect_eq_sum_div_card] using h

lemma two_pow_sum {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : x ≤ y+z) (k : ℕ) : x^(2*k) ≤ 4^k * (y^(2*k)+z^(2*k)) := by
  rw [show (4:ℝ)^k = 2^(2*k) by rw [pow_mul]; norm_num,mul_add,← mul_pow,← mul_pow]
  rcases le_total y z with h₁|h₁
  · exact (pow_le_pow_left₀ hx (by linarith : x ≤ 2*z) _).trans (le_add_of_nonneg_left (by positivity))
  exact (pow_le_pow_left₀ hx (by linarith : x ≤ 2*y) _).trans (le_add_of_nonneg_right (by positivity))

def blockValue (x : I → G) (a : I → ℂ) (χ : AddChar G ℂ) :=
  𝔼 i, a i * χ (x i)

def blockCost (k : ℕ) : ℝ := 4^k * (2*(48*(k:ℝ))^k)

lemma block_bound [DecidableEq I] [Nonempty I] (x : I → G) (a : I → ℂ)
    (hx : sparseFree univ x) (ha : ∀ i, ‖a i‖ = 1) (k : ℕ) :
    (𝔼 χ, ‖blockValue x a χ‖^(2*k)) ≤ blockCost k / (Fintype.card I:ℝ)^k := by
  let b (i : I) := -Complex.I * a i
  have hb (i) : ‖b i‖ = 1 := by simp [b,ha]
  have hu (χ : AddChar G ℂ) :
      ‖∑ i, a i * χ (x i)‖^(2*k) ≤
        4^k * (sparseRe univ x a χ^(2*k) + sparseRe univ x b χ^(2*k)) := by
    let w := ∑ i, a i * χ (x i)
    have h₁ : w.re = sparseRe univ x a χ := by rw [sparseRe,← Complex.re_sum]
    have h₂ : w.im = sparseRe univ x b χ := by
      rw [sparseRe]
      simp only [b,mul_assoc,Complex.neg_re,Complex.I_re,Complex.I_im,
        Complex.mul_re,zero_mul,neg_mul,one_mul]
      simp [w, Complex.im_sum,Complex.mul_im]
    have ht := two_pow_sum (norm_nonneg _) (abs_nonneg _) (abs_nonneg _)
      (Complex.norm_le_abs_re_add_abs_im w) k
    rwa [(even_two_mul k).pow_abs,(even_two_mul k).pow_abs,h₁,h₂] at ht
  have h₁ := sparse_moment univ x a hx k
  have h₂ := sparse_moment univ x b hx k
  simp only [ha,hb,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] at h₁ h₂
  have h₃ := expect_le_expect (s := univ) fun χ _ => hu χ
  rw [← mul_expect,expect_add_distrib] at h₃
  have h₄ := h₃.trans (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂)
    (show 0 ≤ (4:ℝ)^k by positivity))
  have he (χ : AddChar G ℂ) : ‖blockValue x a χ‖^(2*k) =
      ‖∑ i, a i*χ (x i)‖^(2*k) / (Fintype.card I:ℝ)^(2*k) := by
    simp only [blockValue,Fintype.expect_eq_sum_div_card,norm_div,Complex.norm_natCast,div_pow]
  simp_rw [he]
  rw [← expect_div]
  refine (div_le_div_of_nonneg_right h₄ (by positivity)).trans_eq ?_
  rw [show (Fintype.card I:ℝ)^(2*k) = (Fintype.card I:ℝ)^k * (Fintype.card I:ℝ)^k by
    rw [two_mul,pow_add],mul_pow,blockCost]
  have hi : (Fintype.card I:ℝ) ≠ 0 := by positivity
  field_simp
  ring

variable {Ω : Type*} {r : ℕ} [NeZero r]

def batchValue (g : Ω → G) (x : Batch r Ω) (a : Batch r ℂ) (χ : AddChar G ℂ) :=
  𝔼 j, blockValue (g ∘ x j) (a j) χ

def batchCost (k : ℕ) : ℝ := 4^k * (blockCost k + 1)

lemma block_le_one (x : Fin r → G) (a : Fin r → ℂ)
    (ha : ∀ i, ‖a i‖ = 1) (χ : AddChar G ℂ) : ‖blockValue x a χ‖ ≤ 1 := by
  refine (RCLike.norm_expect_le (K := ℂ)).trans ?_
  refine expect_le univ_nonempty fun i _ => ?_
  simp [ha,AddChar.norm_apply]

lemma batch_bound (g : Ω → G) (x : Batch r Ω) (a : Batch r ℂ)
    (hx : ¬fails r g x) (ha : ∀ j i, ‖a j i‖ = 1) (k : ℕ) :
    (𝔼 χ, ‖batchValue g x a χ‖^(2*k)) ≤ batchCost k / (r:ℝ)^k := by
  let U (j : Fin (r^24)) (χ : AddChar G ℂ) :=
    if blockBad g (x j) then (0:ℂ) else blockValue (g ∘ x j) (a j) χ
  let W (j : Fin (r^24)) (χ : AddChar G ℂ) :=
    if blockBad g (x j) then blockValue (g ∘ x j) (a j) χ else 0
  have hr : 0 < (r:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
  have hU : (𝔼 χ, ‖𝔼 j, U j χ‖^(2*k)) ≤ blockCost k / (r:ℝ)^k := by
    refine (expect_le_expect (s := univ) fun χ _ => norm_pow_expect (fun j => U j χ) (2*k)).trans ?_
    rw [expect_comm]
    refine expect_le univ_nonempty fun j _ => ?_
    by_cases hb : blockBad g (x j)
    · by_cases hk : k = 0
      · subst k
        norm_num [blockCost]
      simp [U,hb,hk,blockCost]
      positivity
    simp only [U,ite_eq_right hb]
    have hh : sparseFree univ (g ∘ x j) := by_contra hb
    simpa using block_bound _ _ hh (ha j) k
  have hW (χ : AddChar G ℂ) : ‖𝔼 j, W j χ‖ ≤ 1/(r:ℝ) := by
    refine (RCLike.norm_expect_le (K := ℂ)).trans ?_
    have h (j : Fin (r^24)) : ‖W j χ‖ ≤ if blockBad g (x j) then (1:ℝ) else 0 := by
      unfold W
      split
      · exact block_le_one _ _ (ha j) _
      simp
    refine (expect_le_expect (s := univ) fun j _ => h j).trans ?_
    rw [Fintype.expect_eq_sum_div_card,← sum_filter,sum_const,Fintype.card_fin,
      nsmul_eq_mul,mul_one,Nat.cast_pow,div_le_div_iff₀ (by positivity) hr]
    unfold fails at hx
    have h' := (Nat.cast_le (α := ℝ)).mpr (lt_of_not_ge hx).le
    rw [Nat.cast_pow] at h'
    refine (mul_le_mul_of_nonneg_right h' hr.le).trans_eq ?_
    ring
  have hh (χ : AddChar G ℂ) :
      ‖batchValue g x a χ‖^(2*k) ≤ 4^k*(‖𝔼 j, U j χ‖^(2*k) + (1/(r:ℝ))^(2*k)) := by
    have he : batchValue g x a χ = (𝔼 j, U j χ)+(𝔼 j, W j χ) := by
      rw [← expect_add_distrib]
      exact expect_congr rfl fun j _ => by simp only [U,W]; split <;> simp
    rw [he]
    exact two_pow_sum (norm_nonneg _) (norm_nonneg _) (by positivity)
      ((norm_add_le _ _).trans (add_le_add le_rfl (hW χ))) k
  refine (expect_le_expect (s := univ) fun χ _ => hh χ).trans ?_
  rw [← mul_expect,expect_add_distrib,Fintype.expect_const,batchCost,mul_div_assoc,add_div]
  refine mul_le_mul_of_nonneg_left (add_le_add hU ?_) (by positivity)
  rw [div_pow,one_pow]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀
    (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne r))) (by omega))

lemma batch_decay (m : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    ∀ᶠ r : ℕ in atTop, batchCost (m+1) / (r:ℝ)^(m+1) ≤
      θ^(2*(m+1)) * (1 / (r:ℝ)^m) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (batchCost (m+1)/θ^(2*(m+1)))),eventually_gt_atTop 0] with r hr hr'
  rw [pow_succ]
  have ht := (div_le_iff₀' (by positivity : 0 < θ^(2*(m+1)))).mp hr
  rw [mul_one_div]
  have hr₀ : 0 < (r:ℝ) := Nat.cast_pos.mpr hr'
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ (r:ℝ)^m)).trans_eq (by ring)

abbrev SampleIndex (r : ℕ) := Fin (r^24) × Fin r

def batchAt (x : Batch r Ω) (i : SampleIndex r) := x i.1 i.2

lemma sampled_moment (g : Ω → G) (x : Batch r Ω) (a : SampleIndex r → ℂ)
    (hx : ¬fails r g x) (ha : ∀ i, ‖a i‖ = 1) (k : ℕ) :
    (𝔼 χ : AddChar G ℂ, ‖𝔼 i, a i * χ (g (batchAt x i))‖^(2*k)) ≤
      batchCost k / (r:ℝ)^k := by
  have he (χ : AddChar G ℂ) :
      (𝔼 i, a i * χ (g (batchAt x i))) =
      batchValue g x (fun j i => a (j,i)) χ := by
    simp only [batchValue,blockValue,batchAt,Function.comp_apply,Fintype.expect_eq_sum_div_card,
      Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,← sum_div]
    rw [div_div,mul_comm]
  simp_rw [he]
  exact batch_bound g x _ hx (fun _ _ => ha _) _

end Window
end
end Seven
end

-- WindowCap
section
open Filter Finset
open scoped Classical BigOperators
namespace Seven
noncomputable section
namespace Window

variable {I G V : Type*} [Fintype I] [Fintype G] [Fintype V] [AddCommGroup G]
    [AddCommGroup V] {k : ℕ}

lemma path_product (z : I → ℂ) (k : ℕ) :
    (𝔼 i, z i)^k = 𝔼 p : Fin k → I, ∏ j, z (p j) := by
  have h := Fintype.prod_sum (fun (_ : Fin k) (i : I) => z i)
  rw [prod_const,card_univ,Fintype.card_fin] at h
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,
    div_pow,h,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]

def path (u : I → V) (p : Fin k → I) := ∑ i, u (p i)

def phaseWalk (k : ℕ) (u : I → V) (h : I → G)
    (ψ : AddChar G ℂ) (f : V → ℂ) (x : V) : ℂ :=
  𝔼 p : Fin k → I, ψ (path h p) * f (x - path u p)

omit [Fintype G] in
lemma phase_fourier (k : ℕ) (u : I → V) (h : I → G)
    (ψ : AddChar G ℂ) (f : V → ℂ) (χ : AddChar V ℂ) :
    fiberFourier (phaseWalk k u h ψ f) χ =
      (𝔼 i, χ (u i) * ψ (h i))^k * fiberFourier f χ := by
  rw [path_product]
  unfold fiberFourier phaseWalk
  simp_rw [expect_mul]
  rw [← expect_sum_comm]
  refine expect_congr rfl fun p _ => ?_
  rw [mul_sum,prod_mul_distrib,sparse_char_sum,sparse_char_sum]
  symm
  refine Fintype.sum_equiv (Equiv.addRight (path u p)) _ _ fun y => ?_
  rw [Equiv.coe_addRight,add_sub_cancel_right,AddChar.map_add_eq_mul]
  unfold path
  ring

/-- Only paths starting in the interior of the box are required to avoid wrapping. -/
def Travels (k : ℕ) (u : I → V) (h : I → G) (q : V → G) (s : Finset V) : Prop :=
  ∀ y ∈ s, ∀ p : Fin k → I, q (y + path u p) = q y + path h p

variable {u : I → V} {h : I → G} {q : V → G} {s : Finset V}

omit [Fintype G] [Fintype V] in
lemma Travels.phase (ht : Travels k u h q s) (ψ : AddChar G ℂ)
    (f : V → ℂ) (c : G) (hf : ∀ x, f x ≠ 0 → x ∈ s ∧ q x = c) (x : V) :
    phaseWalk k u h ψ f x = ψ (q x - c) * phaseWalk k u h 0 f x := by
  unfold phaseWalk
  rw [mul_expect]
  refine expect_congr rfl fun p _ => ?_
  by_cases hy : f (x - path u p) = 0
  · simp [hy]
  obtain ⟨hx,hc⟩ := hf _ hy
  have he := ht _ hx p
  rw [sub_add_cancel,hc] at he
  rw [he,add_sub_cancel_left]
  simp

lemma Travels.identity (ht : Travels k u h q s) (ψ : AddChar G ℂ)
    (f : V → ℂ) (c : G) (hf : ∀ x, f x ≠ 0 → x ∈ s ∧ q x = c) :
    (𝔼 χ, ‖fiberMultiplier u χ‖^(2*k) * ‖fiberFourier f χ‖^2) =
      𝔼 χ : AddChar V ℂ, ‖𝔼 i, χ (u i) * ψ (h i)‖^(2*k) * ‖fiberFourier f χ‖^2 := by
  have he : (𝔼 χ, ‖fiberFourier (phaseWalk k u h 0 f) χ‖^2) =
      𝔼 χ, ‖fiberFourier (phaseWalk k u h ψ f) χ‖^2 := by
    rw [fiber_fourier_parseval,fiber_fourier_parseval]
    refine sum_congr rfl fun x _ => ?_
    rw [ht.phase ψ f c hf,norm_mul,AddChar.norm_apply,one_mul]
  simp only [phase_fourier,AddChar.zero_apply,mul_one,norm_mul,norm_pow,mul_pow,
    ← pow_mul,mul_comm k 2] at he
  exact he

theorem Travels.cap (ht : Travels k u h q s)
    (f : V → ℂ) (c : G) (hf : ∀ x, f x ≠ 0 → x ∈ s ∧ q x = c)
    {τ θ : ℝ} (hθ : 0 < θ)
    (hb : ∀ χ : AddChar V ℂ, (𝔼 ψ : AddChar G ℂ, ‖𝔼 i, χ (u i) * ψ (h i)‖^(2*k)) ≤
      θ^(2*k)*τ) :
    (𝔼 χ, if θ ≤ ‖fiberMultiplier u χ‖ then ‖fiberFourier f χ‖^2 else 0) ≤
      τ * ∑ x, ‖f x‖^2 := by
  apply le_of_mul_le_mul_left _ (pow_pos hθ (2*k))
  rw [mul_expect]
  have h₁ : (𝔼 χ, ‖fiberMultiplier u χ‖^(2*k) * ‖fiberFourier f χ‖^2) ≤
      θ^(2*k)*τ * ∑ x, ‖f x‖^2 := by
    have he := expect_congr (s := univ) (t := univ) rfl
      (fun ψ _ => ht.identity ψ f c hf)
    rw [Fintype.expect_const,expect_comm] at he
    rw [he,← fiber_fourier_parseval,mul_expect]
    refine expect_le_expect fun χ _ => ?_
    rw [← expect_mul]
    exact mul_le_mul_of_nonneg_right (hb χ) (sq_nonneg _)
  rw [← mul_assoc]
  refine le_trans ?_ h₁
  refine expect_le_expect fun χ _ => ?_
  split
  · rename_i hχ
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hθ.le hχ _) (sq_nonneg _)
  rw [mul_zero]
  positivity

variable {E Ω : Type*} [Fintype E]

def large (u : E → I → V) (θ : ℝ) : Finset (AddChar V ℂ) :=
  univ.filter (fun χ => ∃ e, θ ≤ ‖fiberMultiplier (u e) χ‖)

theorem general_cap {θ τ : ℝ}
    (hθ : 0 < θ) (u : E → I → V) (g : E → I → G)
    (hsmall : ∀ e, ∀ a : I → ℂ, (∀ i, ‖a i‖ = 1) →
      (𝔼 ψ : AddChar G ℂ, ‖𝔼 i, a i * ψ (g e i)‖^(2*k)) ≤ θ^(2*k)*τ)
    (ht : ∀ e, Travels k (u e) (g e) q s)
    (f : V → ℂ) (c : G) (hf : ∀ y, f y ≠ 0 → y ∈ s ∧ q y = c) :
    (𝔼 χ, if χ ∈ large u θ then ‖fiberFourier f χ‖^2 else 0) ≤
      Fintype.card E * τ * ∑ y, ‖f y‖^2 := by
  let b (e : E) (χ : AddChar V ℂ) :=
    if θ ≤ ‖fiberMultiplier (u e) χ‖ then ‖fiberFourier f χ‖^2 else (0:ℝ)
  have hp (χ : AddChar V ℂ) :
      (if χ ∈ large u θ then ‖fiberFourier f χ‖^2 else 0) ≤ ∑ e, b e χ := by
    have hn (e) (_ : e ∈ univ) : 0 ≤ b e χ := by unfold b; split <;> positivity
    split
    · rename_i h
      obtain ⟨e,he⟩ := (mem_filter.mp h).2
      simpa only [b,ite_eq_left he] using single_le_sum hn (mem_univ e)
    exact sum_nonneg hn
  refine (expect_le_expect (s := univ) fun χ _ => hp χ).trans ?_
  rw [expect_sum_comm,mul_assoc]
  have hb (e : E) (_ : e ∈ univ) : (𝔼 χ, b e χ) ≤ τ * ∑ y, ‖f y‖^2 := by
    exact (ht e).cap f c hf hθ (fun χ => hsmall e
      (fun i => χ (u e i)) (fun _ => AddChar.norm_apply _ _))
  exact (sum_le_sum hb).trans_eq (by rw [sum_const,nsmul_eq_mul,card_univ])

theorem uniform_cap {r : ℕ} [NeZero r] {θ τ : ℝ}
    (hθ : 0 < θ) (u : E → SampleIndex r → V) (g : E → Ω → G) (x : Batch r Ω)
    (hgood : ∀ e, ¬fails r (g e) x)
    (hsize : batchCost k/(r:ℝ)^k ≤ θ^(2*k)*τ)
    (ht : ∀ e, Travels k (u e) (g e ∘ batchAt x) q s)
    (f : V → ℂ) (c : G) (hf : ∀ y, f y ≠ 0 → y ∈ s ∧ q y = c) :
    (𝔼 χ, if χ ∈ large u θ then ‖fiberFourier f χ‖^2 else 0) ≤
      Fintype.card E * τ * ∑ y, ‖f y‖^2 := by
  let b (e : E) (χ : AddChar V ℂ) :=
    if θ ≤ ‖fiberMultiplier (u e) χ‖ then ‖fiberFourier f χ‖^2 else (0:ℝ)
  have hp (χ : AddChar V ℂ) :
      (if χ ∈ large u θ then ‖fiberFourier f χ‖^2 else 0) ≤ ∑ e, b e χ := by
    have hn (e) (_ : e ∈ univ) : 0 ≤ b e χ := by unfold b; split <;> positivity
    split
    · rename_i h
      obtain ⟨e,he⟩ := (mem_filter.mp h).2
      simpa only [b,ite_eq_left he] using single_le_sum hn (mem_univ e)
    exact sum_nonneg hn
  refine (expect_le_expect (s := univ) fun χ _ => hp χ).trans ?_
  rw [expect_sum_comm,mul_assoc]
  have hb (e : E) (_ : e ∈ univ) : (𝔼 χ, b e χ) ≤ τ * ∑ y, ‖f y‖^2 := by
    exact (ht e).cap f c hf hθ (fun χ => (sampled_moment (g e) x
      (fun i => χ (u e i)) (hgood e) (fun _ => AddChar.norm_apply _ _) k).trans hsize)
  exact (sum_le_sum hb).trans_eq (by rw [sum_const,nsmul_eq_mul,card_univ])

abbrev Box (E I : Type*) (B : ℕ) := E × I → ZMod B

variable {B : ℕ} [NeZero B] [DecidableEq E] [DecidableEq I]

def step (B : ℕ) (e : E) (i : I) : Box E I B :=
  fun j => if j = (e,i) then 1 else 0

def locate (h : E → I → G) (x : Box E I B) :=
  ∑ j : E × I, (x j).val • h j.1 j.2

def core (k : ℕ) : Finset (Box E I B) :=
  univ.filter fun x => ∀ j, (x j).val+k < B

omit [Fintype G] in
theorem locate_add (h : E → I → G) (y : Box E I B)
    (e : E) (p : Fin k → I) (hy : y ∈ core k) :
    locate h (y + path (step B e) p) = locate h y + path (h e) p := by
  let cnt (j : E × I) := ∑ i, if j = (e,p i) then (1:ℕ) else 0
  have hc (j) : cnt j ≤ k := by
    unfold cnt
    simpa using sum_le_sum (s := univ) (fun i _ =>
      (by split <;> omega : (if j = (e,p i) then (1:ℕ) else 0) ≤ 1))
  have hv (j) : ((y + path (step B e) p) j).val = (y j).val + cnt j := by
    have h₀ : (y + path (step B e) p) j = (((y j).val+cnt j:ℕ):ZMod B) := by
      simp [path,step,cnt,Finset.sum_apply]
    rw [h₀,ZMod.val_natCast_of_lt]
    exact lt_of_le_of_lt (Nat.add_le_add_left (hc j) _) ((mem_filter.mp hy).2 j)
  rw [locate,locate]
  simp_rw [hv,add_smul]
  rw [sum_add_distrib]
  congr 1
  simp only [cnt,sum_smul,ite_smul,zero_smul,one_smul]
  rw [sum_comm]
  simp [path]

omit [Fintype G] in
theorem locate_travels (k : ℕ) (h : E → I → G) (e : E) :
    Travels k (step B e) (h e) (locate h) (core k) :=
  fun y hy p => locate_add h y e p hy

def beyond (k : ℕ) (x : ZMod B) : Prop := ¬x.val+k < B

lemma zmod_tail (B : ℕ) [NeZero B] (k : ℕ) :
    prob (beyond (B := B) k) ≤ k/(B:ℝ) := by
  let S := univ.filter (beyond (B := B) k)
  have hs : S.card ≤ k := by
    have ht : S.image ZMod.val ⊆ Ico (B-k) B := by
      intro a ha
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
      have h : ¬x.val+k < B := (mem_filter.mp hx).2
      exact mem_Ico.mpr ⟨by omega,ZMod.val_lt x⟩
    have hh := card_le_card ht
    rw [card_image_of_injective _ (ZMod.val_injective _),Nat.card_Ico] at hh
    omega
  rw [prob,Fintype.expect_eq_sum_div_card,← sum_filter,sum_const,nsmul_eq_mul,mul_one,
    ZMod.card]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hs) (by positivity)

theorem core_compl (k : ℕ) :
    prob (fun x : Box E I B => x ∉ core k) ≤
      (Fintype.card (E × I):ℝ)*(k/(B:ℝ)) := by
  let f (j : E × I) (x : Box E I B) := beyond k (x j)
  rw [← card_univ]
  refine prob_union univ f ?_ ?_
  · intro x hx
    have hh : ¬∀ j, (x j).val + k < B := fun h => hx (mem_filter.mpr ⟨mem_univ _,h⟩)
    obtain ⟨j,hj⟩ := not_forall.mp hh
    exact ⟨j,mem_univ _,hj⟩
  intro j _
  rw [prob,resample j]
  refine expect_le univ_nonempty fun x _ => ?_
  simpa only [f,Function.update_self,prob] using (zmod_tail B k)

end Window
end
end Seven
end

-- WindowTrace
section
open Matrix Finset
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace Seven
noncomputable section
namespace Window

variable {V Ω X : Type*} [Fintype V] [DecidableEq V] [Fintype X]

lemma matrix_point (A : Matrix V V ℂ) (i j : V) : ‖A i j‖ ≤ ‖A‖ := by
  let x : EuclideanSpace ℂ V := PiLp.single 2 j 1
  have h := (PiLp.norm_apply_le _ i).trans (A.l2_opNorm_mulVec x)
  have he : (x : V → ℂ) = Pi.single j 1 := by
    ext a
    simp [x,PiLp.single_apply,Pi.single_apply]
  rw [he,Matrix.mulVec_single_one] at h
  have hx : ‖x‖ = 1 := by simp [x]
  rw [hx,mul_one] at h
  exact h

def walkTerm {n : ℕ} (C : Matrix V V ℂ) (f : Fin n → V) : ℝ :=
  (∏ i, (C*Cᴴ) (f i) (f (finRotate n i))).re

lemma walkTerm_le {n : ℕ} (C : Matrix V V ℂ) (hC : ‖C‖ ≤ 1) (f : Fin n → V) :
    |walkTerm C f| ≤ 1 := by
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_prod]
  refine prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
  refine (matrix_point _ _ _).trans ((Matrix.l2_opNorm_mul _ _).trans ?_)
  rw [Matrix.l2_opNorm_conjTranspose]
  exact mul_le_one₀ hC (norm_nonneg _) hC

lemma walk_trace (n : ℕ) (hn : 0 < n) (C : Matrix V V ℂ) (d : V → ℝ) :
    (trace ((Cᴴ * diagonal (fun v => (d v:ℂ)) * C)^n)).re =
      ∑ f : Fin n → V, walkTerm C f * ∏ i, d (f i) := by
  let : NeZero n := ⟨hn.ne'⟩
  rw [Matrix.mul_assoc, Matrix.trace_mul_pow_comm_of_ne_zero _ _ hn.ne',
    Matrix.mul_assoc, WedgeWalk.trace_cycle,Complex.re_sum]
  refine sum_congr rfl fun f _ => ?_
  simp only [Matrix.diagonal_mul,prod_mul_distrib,← Complex.ofReal_prod,Complex.re_ofReal_mul,
    walkTerm]
  ring

theorem trace_compare (n : ℕ) (hn : 0 < n) (C : Matrix V V ℂ) (hC : ‖C‖ ≤ 1)
    (S : Finset Ω) (w : Ω → ℝ) (d : Ω → V → ℝ) (d' : X → V → ℝ)
    {η : ℝ} (hη : 0 ≤ η)
    (hmodels : ∀ f : Fin n → V, |(∑ x ∈ S, w x * ∏ i, d x (f i)) -
      (𝔼 x, ∏ i, d' x (f i))| ≤ η) :
    (∑ x ∈ S, w x * (trace ((Cᴴ * diagonal (fun v => (d x v:ℂ)) * C)^n)).re) ≤
      (𝔼 x, (trace ((Cᴴ * diagonal (fun v => (d' x v:ℂ)) * C)^n)).re) +
      (Fintype.card V:ℝ)^n * η := by
  simp only [walk_trace n hn,mul_sum]
  rw [sum_comm,expect_sum_comm,← sub_le_iff_le_add',← sum_sub_distrib]
  have hc : ∑ _f : Fin n → V, η = (Fintype.card V:ℝ)^n * η := by
    rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  rw [← hc]
  refine sum_le_sum fun f _ => ?_
  simp only [mul_left_comm (w _) (walkTerm C f),← mul_sum,← mul_expect,← mul_sub]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact (mul_le_mul (walkTerm_le C hC f) (hmodels f) (abs_nonneg _) zero_le_one).trans_eq
    (one_mul _)

end Window
end
end Seven
end

-- WindowProject
section
open Matrix Finset
open scoped Classical BigOperators Matrix.Norms.L2Operator InnerProductSpace ComplexConjugate
namespace Seven
noncomputable section
namespace Window

variable {V : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V]

def dualIndex (V : Type*) [AddCommGroup V] [Fintype V] : V ≃ AddChar V ℂ :=
  Fintype.equivOfCardEq (by simp)

def analyse (f : V → ℂ) : V → ℂ := fun i => fourierVector f (dualIndex V i)

def synth (s : Finset V) (W : Finset (AddChar V ℂ)) : Matrix V V ℂ :=
  Matrix.of fun x i => if x ∈ s ∧ dualIndex V i ∈ W then
    conj (fourierPoint x (dualIndex V i)) else 0

omit [DecidableEq V] in
lemma analyse_sum (f : V → ℂ) : ∑ i, ‖analyse f i‖^2 = ∑ i, ‖f i‖^2 := by
  rw [← fourierVector_norm f, EuclideanSpace.norm_sq_eq]
  exact Equiv.sum_comp (dualIndex V) (fun χ => ‖fourierVector f χ‖^2)

omit [DecidableEq V] in
lemma mask_energy (W : Finset (AddChar V ℂ)) (f : V → ℂ) :
    ∑ χ, (if χ ∈ W then ‖fourierVector f χ‖^2 else 0) =
      𝔼 χ, if χ ∈ W then ‖fiberFourier f χ‖^2 else 0 := by
  rw [Fintype.expect_eq_sum_div_card, sum_div]
  refine sum_congr rfl fun χ _ => ?_
  simp only [fourierVector_apply,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),div_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  split <;> simp

lemma synth_adj (s : Finset V) (W : Finset (AddChar V ℂ)) (f : V → ℂ) (i : V) :
    ((synth s W)ᴴ *ᵥ f) i =
      if dualIndex V i ∈ W then fourierVector (fun x => if x ∈ s then f x else 0)
        (dualIndex V i) else 0 := by
  rw [Matrix.mulVec,dotProduct,fourierVector,fourierSum_apply]
  by_cases hi : dualIndex V i ∈ W
  · rw [ite_eq_left hi]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ s <;>
      simp [synth,hi,hx,PiLp.smul_apply,mul_comm]
  simp [synth,hi]

lemma synth_energy (s : Finset V) (W : Finset (AddChar V ℂ)) (f : V → ℂ) :
    ∑ i, ‖((synth s W)ᴴ *ᵥ f) i‖^2 =
      𝔼 χ, if χ ∈ W then ‖fiberFourier (fun x => if x ∈ s then f x else 0) χ‖^2 else 0 := by
  rw [← mask_energy]
  refine Fintype.sum_equiv (dualIndex V) _ _ fun i => ?_
  rw [synth_adj]
  split <;> simp

omit [AddCommGroup V] in
lemma matrix_norm_sq {C : Matrix V V ℂ} {τ : ℝ} (hτ : 0 ≤ τ)
    (h : ∀ f : V → ℂ, (∑ i, ‖(Cᴴ *ᵥ f) i‖^2) ≤ τ * ∑ i, ‖f i‖^2) :
    ‖C‖^2 ≤ τ := by
  rw [← Matrix.l2_opNorm_conjTranspose]
  apply Real.le_sqrt (norm_nonneg _) hτ |>.mp
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro x
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt hτ, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  exact h (fun i => x i)

lemma synth_contract (s : Finset V) (W : Finset (AddChar V ℂ)) :
    ‖synth s W‖ ≤ 1 := by
  apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [one_pow]
  apply matrix_norm_sq zero_le_one
  intro f
  rw [synth_energy,one_mul]
  refine (expect_le_expect (f := _) (g := fun χ =>
    ‖fiberFourier (fun x => if x ∈ s then f x else 0) χ‖^2)
    (fun _ _ => by split <;> [exact le_rfl; positivity])).trans ?_
  rw [fiber_fourier_parseval]
  refine sum_le_sum fun x _ => ?_
  split <;> simp

theorem synth_class {E G I : Type*} [Fintype I] [Fintype E] [Fintype G] [AddCommGroup G]
    {s : Finset V} {q : V → G} {k : ℕ}
    {θ τ : ℝ} (hθ : 0 < θ) (hτ : 0 ≤ τ)
    (u : E → I → V) (g : E → I → G)
    (hsmall : ∀ e, ∀ a : I → ℂ, (∀ i, ‖a i‖ = 1) →
      (𝔼 ψ : AddChar G ℂ, ‖𝔼 i, a i * ψ (g e i)‖^(2*k)) ≤ θ^(2*k)*τ)
    (ht : ∀ e, Travels k (u e) (g e) q s) (c : G) :
    ‖diagonal (fun v => ((if c = q v then (1:ℝ) else 0):ℂ)) *
      synth s (large u θ)‖^2 ≤ Fintype.card E * τ := by
  let t := s.filter fun v => c = q v
  have eq : diagonal (fun v => ((if c = q v then (1:ℝ) else 0):ℂ)) *
      synth s (large u θ) = synth t (large u θ) := by
    ext v i : 1
    by_cases hv : c = q v
    · simp [synth,t,hv]
    simp [synth,t,hv]
  rw [eq]
  apply matrix_norm_sq (by positivity)
  intro f
  rw [synth_energy]
  refine (general_cap hθ u g hsmall ht _ c ?_).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  · intro v hv
    by_cases h : v ∈ t
    · exact ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.symm⟩
    simp [h] at hv
  refine sum_le_sum fun v _ => ?_
  split <;> simp

def clip (W : Finset (AddChar V ℂ)) (f : V → ℂ) : FourierSpace V :=
  WithLp.toLp 2 fun χ => if χ ∈ W then fourierVector f χ else 0

lemma synth_apply (s : Finset V) (W : Finset (AddChar V ℂ)) (f : V → ℂ) (x : V) :
    (synth s W *ᵥ analyse f) x = if x ∈ s then ⟪fourierPoint x,clip W f⟫_ℂ else 0 := by
  by_cases hx : x ∈ s
  · rw [ite_eq_left hx, Matrix.mulVec,dotProduct,PiLp.inner_apply]
    refine Fintype.sum_equiv (dualIndex V) _ _ fun i => ?_
    by_cases hi : dualIndex V i ∈ W <;>
      simp [synth,analyse,clip,RCLike.inner_apply,hx,hi,mul_comm]
  simp [Matrix.mulVec,dotProduct,synth,hx]

omit [DecidableEq V] in
lemma clip_cost (W : Finset (AddChar V ℂ)) (f : V → ℂ) :
    (∑ x, ‖f x - ⟪fourierPoint x,clip W f⟫_ℂ‖^2) =
      𝔼 χ, if χ ∉ W then ‖fiberFourier f χ‖^2 else 0 := by
  have eq : fourierVector (fun x => f x - ⟪fourierPoint x,clip W f⟫_ℂ) =
      fourierVector f - clip W f := by
    rw [← fourierVector_repr (clip W f)]
    simp only [fourierVector_inner]
    unfold fourierVector
    simp only [sub_smul,sum_sub_distrib]
  rw [← fourierVector_norm (fun x => f x - ⟪fourierPoint x,clip W f⟫_ℂ),eq,
    EuclideanSpace.norm_sq_eq]
  have e := mask_energy Wᶜ f
  rw [show (𝔼 χ, if χ ∉ W then ‖fiberFourier f χ‖^2 else 0) =
      ∑ χ, (if χ ∈ Wᶜ then ‖fourierVector f χ‖^2 else 0) by simpa using e.symm]
  refine sum_congr rfl fun χ _ => ?_
  by_cases h : χ ∈ W <;> simp [clip,h]

theorem synth_loss (s : Finset V) (W : Finset (AddChar V ℂ)) (f : V → ℂ) :
    (∑ x, ‖f x - (synth s W *ᵥ analyse f) x‖^2) ≤
      (∑ x, if x ∉ s then ‖f x‖^2 else 0) +
      𝔼 χ, if χ ∉ W then ‖fiberFourier f χ‖^2 else 0 := by
  rw [← clip_cost,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [synth_apply]
  by_cases h : x ∈ s <;> simp [h]

end Window
end
end Seven
end

-- WindowLeak
section
open Matrix Finset
open scoped Classical BigOperators Matrix.Norms.L2Operator InnerProductSpace ComplexConjugate
namespace Seven
noncomputable section
namespace Window

variable {V E I Ω : Type*} [Fintype Ω] [Nonempty Ω] [Fintype I] [Nonempty I]

set_option maxHeartbeats 800000 in
lemma empirical [DecidableEq I] (z : Ω → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1) :
    (𝔼 x : I → Ω, ‖(𝔼 i, z (x i)) - 𝔼 t, z t‖^2) ≤ 4 / (Fintype.card I:ℝ) := by
  let m := 𝔼 t, z t
  let f (t : Ω) := z t - m
  have hm : ‖m‖ ≤ 1 :=
    (RCLike.norm_expect_le (K := ℂ)).trans (expect_le univ_nonempty fun t _ => hz t)
  have hf (t) : ‖f t‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [hz t])
  have hsum : ∑ t, f t = 0 := by
    have hc : (Fintype.card Ω:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [f,m,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,
      Fintype.expect_eq_sum_div_card,mul_div_cancel₀ _ hc,sub_self]
  have hpair (i j : I) :
      (𝔼 x : I → Ω, ⟪f (x i),f (x j)⟫_ℝ) ≤ if i = j then 4 else 0 := by
    by_cases h : i = j
    · subst j
      simp only [ite_true,real_inner_self_eq_norm_sq]
      exact expect_le univ_nonempty fun x _ => by nlinarith [hf (x i),norm_nonneg (f (x i))]
    rw [ite_eq_right h,resample i]
    refine expect_le univ_nonempty fun x _ => ?_
    simp only [Function.update_self,Function.update_of_ne (Ne.symm h),
      Fintype.expect_eq_sum_div_card,← sum_inner,hsum,inner_zero_left,zero_div,le_rfl]
  have hsq : (𝔼 x : I → Ω, ‖∑ i, f (x i)‖^2) ≤ (Fintype.card I:ℝ)*4 := by
    simp only [← real_inner_self_eq_norm_sq,sum_inner,inner_sum,expect_sum_comm]
    have h := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => hpair j i
    refine h.trans_eq ?_
    simp
  have he (x : I → Ω) : (𝔼 i, z (x i)) - 𝔼 t, z t =
      (∑ i, f (x i)) / (Fintype.card I:ℂ) := by
    rw [← Fintype.expect_eq_sum_div_card]
    simp only [f,m,expect_sub_distrib,Fintype.expect_const]
  simp_rw [he,norm_div,Complex.norm_natCast,div_pow]
  rw [← expect_div]
  refine (div_le_div_of_nonneg_right hsq (by positivity)).trans_eq ?_
  have hc : (Fintype.card I:ℝ) ≠ 0 := by positivity
  field_simp

lemma expect_equiv {A B : Type*} [Fintype A] [Fintype B] (e : A ≃ B) (f : B → ℝ) :
    (𝔼 x, f (e x)) = 𝔼 x, f x := by
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,Fintype.card_congr e,
    e.sum_comp]

lemma empirical_batch {r : ℕ} [NeZero r] (z : Ω → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1) :
    (𝔼 x : Batch r Ω, ‖(𝔼 i, z (batchAt x i)) - 𝔼 t, z t‖^2) ≤ 4 / (r:ℝ)^25 := by
  let e : Batch r Ω ≃ (SampleIndex r → Ω) := (Equiv.curry _ _ _).symm
  have hc : (Fintype.card (SampleIndex r):ℝ) = (r:ℝ)^25 := by
    simp only [SampleIndex,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow]
    exact (pow_succ (r:ℝ) 24).symm
  rw [← hc]
  refine le_trans (le_of_eq ?_) (empirical (I := SampleIndex r) z hz)
  exact expect_equiv e (fun x => ‖(𝔼 i, z (x i)) - 𝔼 t, z t‖^2)

variable [AddCommGroup V] [Fintype V] [Fintype E]

omit [Nonempty I] in
lemma plus_multiplier (u : I → V) (χ : AddChar V ℂ) :
    fiberMultiplier (fun i => -u i) χ = conj (fiberMultiplier u χ) := by
  simp [fiberMultiplier,Fintype.expect_eq_sum_div_card,map_sum,map_div₀,
    AddChar.map_neg_eq_inv,AddChar.inv_apply_eq_conj]

def offset (u : I → V) (f : V → ℂ) (c : ℂ) (x : V) := (𝔼 i, f (x+u i)) - c * f x

omit [Nonempty I] in
lemma offset_fourier (u : I → V) (f : V → ℂ) (c : ℂ) (χ : AddChar V ℂ) :
    fiberFourier (offset u f c) χ = (conj (fiberMultiplier u χ) - c) * fiberFourier f χ := by
  have h := fiber_fourier_twist (fun i => -u i) 0 f χ
  simp only [sub_zero,plus_multiplier] at h
  rw [sub_mul,← h]
  simp only [offset,fiberFourier,fiberTwist,AddChar.zero_apply,one_mul,sub_neg_eq_add,sub_mul,sum_sub_distrib,mul_assoc,mul_sum]

omit [Nonempty I] in
lemma offset_cost {θ : ℝ} (hθ : 0 < θ) (u : E → I → V) (e : E)
    (f : V → ℂ) {c : ℂ} (hc : 2*θ ≤ ‖c‖) :
    θ^2 * (𝔼 χ, if χ ∉ large u θ then ‖fiberFourier f χ‖^2 else 0) ≤
      ∑ x, ‖offset (u e) f c x‖^2 := by
  rw [← fiber_fourier_parseval, mul_expect]
  refine expect_le_expect fun χ _ => ?_
  rw [offset_fourier,norm_mul,mul_pow]
  split
  · rename_i h
    have hh : ‖fiberMultiplier (u e) χ‖ < θ :=
      lt_of_not_ge fun h' => h (mem_filter.mpr ⟨mem_univ _,e,h'⟩)
    have hn := norm_sub_norm_le c (conj (fiberMultiplier (u e) χ))
    rw [norm_sub_rev, RCLike.norm_conj] at hn
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hθ.le (by linarith) 2) (sq_nonneg _)
  rw [mul_zero]
  positivity

variable {Γ : Type*} [Fintype Γ] [AddCommGroup Γ] {r B : ℕ} [NeZero B] [NeZero r]

def sample (U : E → Ω → Γ) (x : Batch r Ω) (e : E) (i : SampleIndex r) :=
  U e (batchAt x i)

def plane (a : V → Γ) (χ : AddChar Γ ℂ) (v : V) := χ (-a v)

omit [Fintype V] [AddCommGroup V] in
lemma plane_abs (a : V → Γ) (χ : AddChar Γ ℂ) (v : V) : ‖plane a χ v‖ = 1 :=
  AddChar.norm_apply _ _

variable [DecidableEq E]

lemma empirical_offset (U : E → Ω → Γ) (χ : AddChar Γ ℂ) (e : E)
    (v : Box E (SampleIndex r) B) :
    (𝔼 x : Batch r Ω, ‖offset (step B e) (plane (locate (sample U x)) χ)
      (conj (fiberMultiplier (U e) χ)) v‖^2) ≤
      4 / (r:ℝ)^25 + 4 * (if v ∉ core 1 then 1 else 0) := by
  by_cases hv : v ∈ core 1
  · have he (x : Batch r Ω) (i : SampleIndex r) :
        plane (locate (sample U x)) χ (v + step B e i) =
          χ (-U e (batchAt x i)) * plane (locate (sample U x)) χ v := by
      have h : locate (sample U x) (v + step B e i) =
          locate (sample U x) v + U e (batchAt x i) := by
        simpa [path,sample] using locate_add (sample U x) v e (fun _ : Fin 1 => i) hv
      rw [plane,h,neg_add_rev,AddChar.map_add_eq_mul,plane]
    simp only [not_not.mpr hv,ite_false,mul_zero,add_zero,offset,he,← expect_mul,
      ← sub_mul,norm_mul,plane_abs,mul_one,← plus_multiplier]
    exact empirical_batch (fun i => χ (-U e i)) (fun _ => le_of_eq (AddChar.norm_apply _ _))
  rw [ite_eq_left hv,mul_one]
  refine (expect_le univ_nonempty ?_).trans (le_add_of_nonneg_left (by positivity))
  intro x _
  have hn : ‖𝔼 i, plane (locate (sample U x)) χ (v + step B e i)‖ ≤ 1 :=
    (RCLike.norm_expect_le (K := ℂ)).trans (expect_le univ_nonempty fun _ _ => (plane_abs ..).le)
  have hm : ‖fiberMultiplier (U e) χ‖ ≤ 1 :=
    (RCLike.norm_expect_le (K := ℂ)).trans (expect_le univ_nonempty fun _ _ =>
      (AddChar.norm_apply ..).le)
  unfold offset
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
  rw [norm_mul,plane_abs,mul_one,RCLike.norm_conj]
  nlinarith [norm_nonneg (fiberMultiplier (U e) χ),
    norm_nonneg (𝔼 i, plane (locate (sample U x)) χ (v + step B e i))]

omit [AddCommGroup V] in
lemma plane_spectrum (a : V → Γ) (f : Γ → ℂ) (ω : V → ℂ) (χ : AddChar Γ ℂ)
    :
    fiberFourier (fun x => ∑ v, f (x + a v) * ω v) χ =
      fiberFourier f χ * ∑ v, plane a χ v * ω v := by
  unfold fiberFourier
  rw [mul_sum]
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  symm
  refine Fintype.sum_equiv (Equiv.addRight (-a v)) _ _ fun x => ?_
  simp only [Equiv.coe_addRight,← sub_eq_add_neg,sub_add_cancel,AddChar.map_sub_eq_div,
    plane,AddChar.map_neg_eq_inv,div_eq_mul_inv]
  ring

lemma plane_energy (a : V → Γ) (f : Γ → ℂ) (W : Finset (AddChar V ℂ)) :
    (∑ x, 𝔼 ω, if ω ∉ W then ‖fiberFourier (fun v => f (x+a v)) ω‖^2 else 0) =
      𝔼 χ, ‖fiberFourier f χ‖^2 *
        𝔼 ω, if ω ∉ W then ‖fiberFourier (plane a χ) ω‖^2 else 0 := by
  simp_rw [mul_expect]
  rw [← expect_sum_comm,expect_comm (s := (univ : Finset (AddChar Γ ℂ)))]
  refine expect_congr rfl fun ω _ => ?_
  by_cases h : ω ∈ W
  · simp [h]
  simp only [h,not_false_eq_true,ite_true]
  rw [← fiber_fourier_parseval (fun x => fiberFourier (fun v => f (x+a v)) ω)]
  refine expect_congr rfl fun χ _ => ?_
  simp only [fiberFourier] at *
  have hh := plane_spectrum a f ω χ
  unfold fiberFourier at hh
  rw [hh,norm_mul,mul_pow]

lemma plane_cost (U : E → Ω → Γ) (χ : AddChar Γ ℂ) (e : E)
    {θ : ℝ} (hθ : 0 < θ) (he : 2*θ ≤ ‖fiberMultiplier (U e) χ‖) :
    θ^2 * (𝔼 x : Batch r Ω, 𝔼 ω, if ω ∉ large (step (I:=SampleIndex r) (E:=E) B) θ
      then ‖fiberFourier (plane (locate (sample U x)) χ) ω‖^2 else 0) ≤
        (Fintype.card (Box E (SampleIndex r) B):ℝ) *
          (4/(r:ℝ)^25 + 4*((Fintype.card (E × SampleIndex r):ℝ)*(1/(B:ℝ)))) := by
  rw [mul_expect]
  refine (expect_le_expect (s := univ) (fun x _ => offset_cost hθ _ e
    (plane (locate (sample U x)) χ) (c := conj (fiberMultiplier (U e) χ))
      (by rwa [RCLike.norm_conj]))).trans ?_
  rw [expect_sum_comm]
  refine (sum_le_sum (fun v _ => empirical_offset U χ e v)).trans ?_
  have hq := core_compl (B:=B) (E:=E) (I:=SampleIndex r) 1
  rw [prob,Fintype.expect_eq_sum_div_card,Nat.cast_one] at hq
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum,mul_add]
  refine add_le_add le_rfl ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  convert ((div_le_iff₀ (by positivity)).mp hq |>.trans_eq (mul_comm _ _)) using 5

variable [DecidableEq V]

def leakage (f : Γ → ℂ) (C : Matrix V V ℂ) (a : V → Γ) : ℝ :=
  ∑ x, 𝔼 v, ‖f (x+a v) - (C *ᵥ analyse (fun w => f (x+a w))) v‖^2

lemma boundary_cost (f : Γ → ℂ) (s : Finset V) (a : V → Γ) :
    (∑ x, ∑ v, if v ∉ s then ‖f (x+a v)‖^2 else 0) =
      (Fintype.card V:ℝ) * prob (fun v => v ∉ s) * ∑ x, ‖f x‖^2 := by
  rw [sum_comm,prob,Fintype.expect_eq_sum_div_card,mul_div_cancel₀ _ (by positivity),sum_mul]
  refine sum_congr rfl fun v _ => ?_
  by_cases h : v ∈ s
  · simp [h]
  simp only [h,not_false_eq_true,ite_true,one_mul]
  exact Equiv.sum_comp (Equiv.addRight (a v)) (fun x => ‖f x‖^2)

lemma leakage_cost (f : Γ → ℂ) (s : Finset V) (W : Finset (AddChar V ℂ)) (a : V → Γ) :
    (Fintype.card V:ℝ) * leakage f (synth s W) a ≤
      (Fintype.card V:ℝ) * prob (fun v => v ∉ s) * (∑ x, ‖f x‖^2) +
      𝔼 χ, ‖fiberFourier f χ‖^2 *
        𝔼 ω, if ω ∉ W then ‖fiberFourier (plane a χ) ω‖^2 else 0 := by
  rw [← boundary_cost f s a,← plane_energy,← sum_add_distrib,leakage,mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [Fintype.expect_eq_sum_div_card,mul_div_cancel₀ _ (by positivity)]
  exact synth_loss s W (fun v => f (x+a v))

lemma leakage_mean (f : Γ → ℂ) (s : Finset V) (W : Finset (AddChar V ℂ)) (a : Ω → V → Γ)
    (σ : ℝ) (h : ∀ χ, fiberFourier f χ ≠ 0 →
      (𝔼 t, 𝔼 ω, if ω ∉ W then ‖fiberFourier (plane (a t) χ) ω‖^2 else 0) ≤
        (Fintype.card V:ℝ) * σ) :
    (𝔼 t, leakage f (synth s W) (a t)) ≤
      (prob (fun v => v ∉ s) + σ) * ∑ x, ‖f x‖^2 := by
  apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card V:ℝ) by positivity)
  rw [mul_expect]
  refine (expect_le_expect (s := univ) fun t _ => leakage_cost f s W (a t)).trans ?_
  rw [expect_add_distrib,Fintype.expect_const,expect_comm,add_mul,mul_add,
    ← mul_assoc,← mul_assoc]
  refine add_le_add le_rfl ?_
  rw [← fiber_fourier_parseval,mul_expect]
  refine expect_le_expect fun χ _ => ?_
  rw [← mul_expect,mul_comm ((Fintype.card V:ℝ)*σ)]
  by_cases hh : fiberFourier f χ = 0
  · simp [hh]
  exact mul_le_mul_of_nonneg_left (h _ hh) (sq_nonneg _)

abbrev Stage (E : Type*) (r : ℕ) := Box E (SampleIndex r) (r^100)

def project (E : Type*) [Fintype E] [DecidableEq E] (r : ℕ) [NeZero r] (k : ℕ) (θ : ℝ) :
    Matrix (Stage E r) (Stage E r) ℂ := synth (core k) (large (step (r^100)) θ)

def move (U : E → Ω → Γ) (x : Batch r Ω) : Stage E r → Γ := locate (sample U x)

theorem leakage_sample (U : E → Ω → Γ) (f : Γ → ℂ) {θ : ℝ} {k : ℕ}
    (hr : 100 ≤ (r:ℝ)) (hk : (k:ℝ) ≤ (r:ℝ)) (hE : (Fintype.card E:ℝ) ≤ 36)
    (hθ : 1 / (r:ℝ) ≤ θ) (hf : ∀ χ, fiberFourier f χ ≠ 0 →
      ∃ e, 2*θ ≤ ‖fiberMultiplier (U e) χ‖) :
    (𝔼 x, leakage f (project E r k θ) (move U x)) ≤
      (1 / (r:ℝ)^20) * ∑ t, ‖f t‖^2 := by
  have h₁ : (1:ℝ) ≤ r := by linarith
  have hθ' : 0 < θ := lt_of_lt_of_le (by positivity) hθ
  have hcard : (Fintype.card (E × SampleIndex r):ℝ) ≤ (r:ℝ)^26 := by
    simp only [SampleIndex,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow]
    exact (mul_le_mul_of_nonneg_right (by linarith :
      (Fintype.card E:ℝ) ≤ (r:ℝ)) (by positivity)).trans_eq (by ring)
  have htail : (Fintype.card (E × SampleIndex r):ℝ)*(1/((r^100:ℕ):ℝ)) ≤ 1/(r:ℝ)^25 := by
    rw [Nat.cast_pow,← mul_div_assoc,mul_one]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    rw [one_mul]
    refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ h₁ (by decide)
  have hh : 4/(r:ℝ)^25+4*((Fintype.card (E × SampleIndex r):ℝ)*(1/((r^100:ℕ):ℝ))) ≤
      θ^2 * (8/(r:ℝ)^23) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hθ 2) (by positivity))
    have he : 4/(r:ℝ)^25+4*(1/(r:ℝ)^25) = (1/(r:ℝ))^2*(8/(r:ℝ)^23) := by
      field_simp
      ring
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left htail (by norm_num))).trans_eq he
  unfold project
  refine (leakage_mean f _ _ (move U) (8/(r:ℝ)^23) ?_).trans
    (mul_le_mul_of_nonneg_right ?_ (by positivity))
  · intro χ hχ
    obtain ⟨e,he⟩ := hf χ hχ
    apply le_of_mul_le_mul_left _ (show 0 < θ^2 by positivity)
    rw [mul_left_comm (θ^2) (Fintype.card (Stage E r):ℝ)]
    exact (plane_cost (r:=r) (B:=r^100) U χ e hθ' he).trans
      (mul_le_mul_of_nonneg_left hh (by positivity))
  have hb := core_compl (B:=r^100) (E:=E) (I:=SampleIndex r) k
  have hu : (Fintype.card (E × SampleIndex r):ℝ)*(k/((r^100:ℕ):ℝ)) ≤ 1/(r:ℝ)^23 := by
    rw [← mul_div_assoc,Nat.cast_pow]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    rw [one_mul]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul hcard hk (by positivity) (by positivity))
      (by positivity)).trans ?_
    rw [← pow_succ,← pow_add]
    exact pow_le_pow_right₀ h₁ (by decide)
  refine (add_le_add (hb.trans hu) le_rfl).trans ?_
  rw [← add_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [one_mul,show (r:ℝ)^23 = (r:ℝ)^3*(r:ℝ)^20 by ring]
  exact mul_le_mul_of_nonneg_right ((by norm_num : (1:ℝ)+8 ≤ 100).trans
    (hr.trans (le_self_pow₀ h₁ (by decide)))) (by positivity)

end Window
end
end Seven
end

