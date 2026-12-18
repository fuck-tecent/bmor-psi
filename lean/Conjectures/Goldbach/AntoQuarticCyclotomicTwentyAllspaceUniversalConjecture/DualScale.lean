import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.DualTransfer
import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.ExactConductor
import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.Tighten

/-!
Bounds for the dual test in conductor twenty.
Based on the Selberg envelope of @zhengjieji, Seven (108bb05fa).
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
-/

open Filter Finset CMGold NumberField Real
open scoped Classical BigOperators Topology

namespace Twenty
noncomputable section
open WedgeGrid ConeSelection

lemma selPiece_abs_envelope8 {A : Finset (Ideal O)} {S : Finset (Finset (Ideal O))}
    {b : Finset (Ideal O) → ℝ} {C : ℝ}
    (hS : S ⊆ A.powerset) (hb : ∀ d ∈ S, |b d| ≤ C*8^d.card) (hC : 0 ≤ C)
    (B : Finset (Ideal O)) :
    |selPiece S b B| ≤ C * selEnvelope A B ^ 8 := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hsum : (∑ d ∈ S, |b d * selBasis d B|) ≤
      C * ∑ d ∈ A.powerset, ∏ P ∈ d, 8*|selAtom P B| := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hS
      (f:=fun d => ∏ P ∈ d, 8*|selAtom P B|)
      (fun _ _ _ => prod_nonneg fun _ _ => by positivity)) hC)
    rw [mul_sum]
    refine sum_le_sum fun d hd => ?_
    rw [abs_mul,selBasis,abs_prod,prod_mul_distrib,prod_const,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hb d hd) (prod_nonneg fun _ _ => abs_nonneg _)
  refine hsum.trans (mul_le_mul_of_nonneg_left ?_ hC)
  rw [← prod_add_one,selEnvelope,← prod_pow]
  refine prod_le_prod₀ (fun _ _ => by positivity) fun P _ => ?_
  simpa only [Nat.cast_ofNat,add_comm] using
    (one_add_mul_le_pow (show (-2:ℝ) ≤ |selAtom P B| by
      linarith [abs_nonneg (selAtom P B)]) (8:ℕ))

lemma dual_polylog {ε : ℝ} (hε : 0 < ε) (A : ℕ) (C : ℝ) :
    ∀ᶠ X : ℝ in atTop, C*(10*log X)^A ≤ X^ε := by
  have ht := tendsto_log_atTop.atTop_mul_const hε
  filter_upwards [eventually_gt_atTop (1:ℝ),((tendsto_exp_div_pow_atTop A).comp ht).eventually
    (eventually_ge_atTop (C*(10/ε)^A))] with X hX h
  change C*(10/ε)^A ≤ exp (log X*ε) / (log X*ε)^A at h
  have hl := log_pos hX
  rw [rpow_def_of_pos (zero_lt_one.trans hX)]
  rw [le_div_iff₀ (by positivity),mul_assoc,← mul_pow,
    show (10/ε)*(log X*ε) = 10*log X by field_simp] at h
  exact h

lemma dual_divisor_bound {A : Finset (Ideal O)} {y : O}
    (hp : ∀ P ∈ A, Prime P) (hy : y ≠ 0) :
    (∏ P ∈ A.filter (fun P => y ∈ P), (P.absNorm:ℝ)) ≤ nrm y := by
  let s := A.filter (fun P => y ∈ P)
  have hs (P : Ideal O) (h : P ∈ s) : Prime P := hp P (mem_filter.mp h).1
  have hc : (s : Set (Ideal O)).Pairwise IsCoprime := by
    intro P hP Q hQ h
    let _ := (Ideal.isPrime_of_prime (hs P hP)).isMaximal (hs P hP).ne_zero
    let _ := (Ideal.isPrime_of_prime (hs Q hQ)).isMaximal (hs Q hQ).ne_zero
    exact Ideal.isCoprime_of_isMaximal h
  have hd : (∏ P ∈ s, P) ∣ spanI y := by
    rw [Ideal.dvd_iff_le,Ideal.prod_eq_iInf_of_pairwise_isCoprime hc]
    exact le_iInf fun P => le_iInf fun hP =>
      (Ideal.span_singleton_le_iff_mem _).mpr (mem_filter.mp hP).2
  have hh := absNorm_le_of_dvd (spanI_eq_zero.not.mpr hy) hd
  rw [absNorm_spanI,map_prod] at hh
  exact_mod_cast hh

lemma dual_envelope {L : ℝ} (hL : 0 < L) {A : Finset (Ideal O)}
    (hp : ∀ P ∈ A, Prime P) (hr : (∑ P ∈ A, 1/(P.absNorm:ℝ)) ≤ 2*log L)
    (y : O) :
    selEnvelope A (A.filter (fun P => y ∈ P)) ≤
      2^(A.filter (fun P => y ∈ P)).card * L^4 := by
  let B := A.filter (fun P => y ∈ P)
  have hb : (∏ P ∈ A, if y ∈ P then (2:ℝ) else 1) = 2^B.card := by
    rw [prod_ite,prod_const_one,mul_one,prod_const]
  have he : (∏ P ∈ A, exp (2*(1/(P.absNorm:ℝ)))) ≤ L^4 := by
    rw [← Real.exp_sum,← mul_sum,← le_log_iff_exp_le (by positivity),log_pow]
    push_cast
    linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ 2^B.card))
  rw [← hb,← prod_mul_distrib,selEnvelope]
  refine prod_le_prod₀ (fun _ _ => by positivity) fun P hP => ?_
  have hn : (2:ℝ) ≤ P.absNorm := by exact_mod_cast two_le_absNorm_of_prime (hp P hP)
  by_cases hy : y ∈ P
  · rw [selAtom,ite_eq_left (mem_filter.mpr ⟨hP,hy⟩),abs_neg,abs_one,ite_eq_left hy]
    rw [show (1:ℝ)+1=2 by norm_num]
    exact le_mul_of_one_le_right (by norm_num) (Real.one_le_exp (by positivity))
  rw [selAtom,ite_eq_right (by simp [hy]),abs_of_pos (selCost_pos (hp P hP)),
    ite_eq_right hy,one_mul]
  refine le_trans ?_ (add_one_le_exp _)
  rw [add_comm,add_le_add_iff_right,selCost,← mul_div_assoc]
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  linarith

theorem dual_amplitude :
    ∀ᶠ T : ℝ in atTop, ∀ {A : Finset (Ideal O)} {S : Finset (Finset (Ideal O))}
      {b : Finset (Ideal O) → ℝ} {y : O},
      (∀ P ∈ A, Prime P) → (∀ P ∈ A, (P.absNorm:ℝ) ≤ T^10) →
      S ⊆ A.powerset → (∀ d ∈ S, |b d| ≤ (10*log T)^16*8^d.card) →
      y ≠ 0 → (nrm y:ℝ) ≤ T^10 →
      |selPiece S b (A.filter fun P => y ∈ P)| ≤ T^(0.1:ℝ) := by
  obtain ⟨C,hC,h₂⟩ := support_two_power (show (0:ℝ)<0.001 by norm_num)
  filter_upwards [eventually_gt_atTop (1:ℝ),dual_polylog (by norm_num : (0:ℝ)<0.02) 48 (C^8),
    (tendsto_log_atTop.const_mul_atTop (by norm_num : (0:ℝ)<10)).eventually prime_reciprocal_le]
    with T hT hpoly hr A S b y hp hA hS hb hy hN
  have h₀ := zero_lt_one.trans hT
  let L := 10*log T
  have hL : 0 < L := mul_pos (by norm_num) (log_pos hT)
  have hr' : (∑ P ∈ A, 1/(P.absNorm:ℝ)) ≤ 2*log L := by
    apply hr A hp
    intro P hP
    have he : exp (10*log T) = T^10 := by
      simpa using Real.exp_nat_mul (log T) 10 |>.trans (by rw [exp_log h₀])
    exact (hA P hP).trans_eq he.symm
  let B := A.filter (fun P => y ∈ P)
  have h₃ : (2:ℝ)^B.card ≤ C * (T^10)^(0.001:ℝ) := by
    refine (h₂ B (fun P hP => hp P (mem_filter.mp hP).1)).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
      ((dual_divisor_bound hp hy).trans hN) (by norm_num)) hC.le
  refine (selPiece_abs_envelope8 hS hb (by positivity) B).trans ?_
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (zero_le_one.trans (selEnvelope_ge_one A B)) ((dual_envelope hL hp hr' y).trans
      (mul_le_mul_of_nonneg_right h₃ (by positivity))) 8) (by positivity : 0 ≤ L^16)).trans ?_
  change L^16 * (C * (T^10)^(0.001:ℝ) * L^4)^8 ≤ _
  rw [mul_pow _ _ 8,mul_pow _ _ 8,← Real.rpow_natCast_mul h₀.le,← Real.rpow_mul_natCast h₀.le]
  push_cast
  refine le_trans (b:=C^8 * L^48 * T^(10*(0.001:ℝ)*8)) (le_of_eq (by ring)) ?_
  refine (mul_le_mul_of_nonneg_right hpoly (by positivity)).trans_eq ?_
  rw [← Real.rpow_add h₀]
  norm_num

namespace ConeSelection

variable {m : ℕ} {z : O} {ε δ c C t : ℝ}

def dualPiece (A : Finset (Ideal O)) (S : Finset (Finset (Ideal O)))
    (b : Finset (Ideal O) → ℝ) (y x : O) :=
  selPiece S b (A.filter fun P => x + y ∈ P)

def dualMasked (J A : Finset (Ideal O)) (S : Finset (Finset (Ideal O)))
    (b : Finset (Ideal O) → ℝ) (y x : O) :=
  (if ∀ P ∈ J, x + y ∉ P then 1 else 0) * dualPiece A S b y x

theorem dual_cell_amplitude (hc : 0 < c) (hC : 0 < C) :
    ∀ᶠ t : ℝ in atTop, ∀ {m z ε δ} (q : FiberShell m z ε δ c C t) (j : Fin 4)
      {A : Finset (Ideal O)} {S : Finset (Finset (Ideal O))} {b : Finset (Ideal O) → ℝ},
      (∀ P ∈ A, Prime P) → (∀ P ∈ A, (P.absNorm:ℝ) ≤ (scaleT t:ℝ)^10) →
      S ⊆ A.powerset → (∀ d ∈ S, |b d| ≤ (10*log (scaleT t:ℝ))^16*8^d.card) →
      ∀ x ∈ q.cell, x ∈ q.lattice →
      |dualPiece A S b (shiftedPosition z q.b₀ j) x| ≤ (scaleT t:ℝ)^(0.1:ℝ) := by
  have ht := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp scaleT_atTop
  filter_upwards [ht.eventually dual_amplitude,scaleT_log,
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp ht).eventually
      (eventually_ge_atTop ((C*8)^8))]
    with t hh hT hR m z ε δ q j A S b hp hA hS hb x hx _
  let y := x + shiftedPosition z q.b₀ j
  have hy : ConeBalanced c C (8*(scaleT t:ℝ)) y :=
    q.hbal x hx y (by simpa only [y,add_sub_cancel_left] using q.hpositions j)
  have h₀ : 0 < (scaleT t:ℝ) := Nat.cast_pos.mpr hT.1
  have hl := nrm_lower_of_le_emb (by positivity : 0 ≤ c * (8 * (scaleT t:ℝ)))
    (fun w => (hy.2 w).1)
  have hu := nrm_upper_of_emb_le (by positivity : 0 ≤ C * (8 * (scaleT t:ℝ)))
    (fun w => (hy.2 w).2)
  rw [deg_eq,cone_degree] at hl hu
  refine hh hp hA hS hb ?_ (hu.trans ?_)
  · intro he
    rw [nrm_eq_zero.mpr he,Nat.cast_zero] at hl
    exact (by positivity : 0 < (c*(8*(scaleT t:ℝ)))^8).not_ge hl
  rw [← mul_assoc,mul_pow]
  exact (mul_le_mul_of_nonneg_right hR (by positivity : 0 ≤ (scaleT t:ℝ)^8)).trans_eq
    (pow_add _ 2 8).symm

lemma dual_scale_growth {u : ℝ} (hu : 0 < u) (A : ℕ) (K : ℝ) (hK : 0 < K) :
    ∀ᶠ t : ℝ in atTop, t^A ≤ K*(scaleT t:ℝ)^u := by
  have ht := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp scaleT_atTop
  filter_upwards [ht.eventually (dual_polylog hu A (1/K)),scaleT_log,
    eventually_ge_atTop (1:ℝ)] with t hpoly hT h
  have hh : t ≤ 10 * log (scaleT t:ℝ) := by
    linarith only [le_self_pow₀ (n:=100) h (by decide),hT.2.1,h]
  refine (pow_le_pow_left₀ (zero_le_one.trans h) hh A).trans ?_
  rw [← div_le_iff₀' hK,div_eq_inv_mul]
  rw [one_div] at hpoly
  exact hpoly

set_option maxHeartbeats 600000 in
theorem dual_mass_lower (m : ℕ) (hz : z ≠ 0) (hd : 0 < δ) (he : 0 < ε) (he' : ε ≤ 1/1000)
    {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1/1000) (A : ℕ) :
    ∀ᶠ t : ℝ in atTop, ∀ {c C} (q : FiberShell m z ε δ c C t)
      (g : UnitGridChoice q) [Fintype (Γ g.n)],
      (scaleT t:ℝ)^(8-u)*t^A ≤ q.density * totalMass (q.F g.n) := by
  let w : Margin := ⟨u/4,by positivity,by linarith⟩
  filter_upwards [w.shell_bound,scaleT_log,scaleT_atTop.eventually (gridSide_bounds hd),
    dual_scale_growth (half_pos hu) (A+202) ((4*δ)^8) (by positivity),
    density_floor m hz,eventually_gt_atTop (0:ℝ)]
    with t hs ht hδ hp hr hpos c C q g inst
  let X : ℝ := scaleT t
  have hX : 0 < X := Nat.cast_pos.mpr ht.1
  have hi : (q.lattice.index:ℝ) ≤ X^(u/2) := by
    have h₁ : 1 ≤ (splitB q.D:ℝ) := Nat.one_le_cast.mpr (splitB_pos q.D_prime)
    refine (le_mul_of_one_le_left (Nat.cast_nonneg _) h₁).trans
      ((fixed_level q).trans (hs.trans ?_))
    rw [rpow_def_of_pos hX,exp_le_exp]
    change u/4*t^100 ≤ log (scaleT t:ℝ)*(u/2)
    linarith only [mul_le_mul_of_nonneg_right ht.2.1 hu.le]
  have hcard : (Fintype.card (q.Δ g.n):ℝ) * (q.lattice.index:ℝ) = (g.n:ℝ)^8 := by
    rw [← Nat.card_eq_fintype_card,q.lattice_index]
    exact_mod_cast q.Δ_card g.level
  have h₁ : X^(8-u) * t^(A+202) ≤ (Fintype.card (q.Δ g.n):ℝ) := by
    apply le_of_mul_le_mul_right _ (Nat.cast_pos (α:=ℝ) |>.mpr q.selIndex_pos)
    rw [hcard]
    have hbound : 4*δ*X ≤ (g.n:ℝ) :=
      hδ.2.1.trans ((le_add_of_nonneg_right (by positivity)).trans g.lo.le)
    refine (mul_le_mul_of_nonneg_left hi (by positivity)).trans ?_
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp
      (by positivity : 0 ≤ X^(8-u))) (by positivity)).trans ?_
    refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (by positivity) hbound 8)
    change X^(8-u) * ((4*δ)^8 * X^(u/2)) * X^(u/2) = _
    rw [mul_pow (4*δ),← Real.rpow_natCast X 8]
    calc
      _ = (4*δ)^8 * (X^(8-u) * X^(u/2) * X^(u/2)) := by ring
      _ = _ := by rw [← Real.rpow_add hX,← Real.rpow_add hX,
        show 8-u+u/2+u/2 = ((8:ℕ):ℝ) by push_cast; ring]
  have h₂ := q.F_mass_lower ht.1 he he' g.level g.size
  have h₃ := q.density_pos ht.1
  have h₄ : 1 ≤ (q.density*t^101)^2 := one_le_pow₀ (hr q)
  calc
    _ ≤ (X^(8-u) * t^A) * (q.density*t^101)^2 :=
      le_mul_of_one_le_right (by positivity) h₄
    _ = q.density * (q.density * (X^(8-u) * t^(A+202))) := by rw [pow_add]; ring
    _ ≤ q.density * (q.density * (Fintype.card (q.Δ g.n):ℝ)) := by gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_left (by
      linarith only [h₂,mul_nonneg h₃.le (Nat.cast_nonneg (α:=ℝ) (Fintype.card (q.Δ g.n)))]) h₃.le

end ConeSelection

/-- The lower bound on exact conductor size is a power r. The extra width
in the CRT bound is a power u. Both are independent of the frozen level. -/
structure DualBudget (θ r κ u : ℝ) : Prop where
  pos : 0 < θ
  le_one : θ ≤ 1
  depth : 0 < κ
  depth_le : κ ≤ 1/4000
  lower : 40*κ ≤ r
  shift : shiftConstant*κ ≤ θ/4
  width : 0 < u
  upper : 100*u ≤ κ*θ

namespace DualBudget
variable {θ r κ u : ℝ}

theorem exists_of_pos (hθ : 0 < θ) (hθ' : θ ≤ 1) (hr : 0 < r) :
    ∃ κ u : ℝ, DualBudget θ r κ u := by
  have hc := shiftConstant_pos
  let κ := min (min (1/4000) (r/40)) (θ/4/shiftConstant)
  have hk : 0 < κ := by unfold κ; positivity
  have hk' : κ ≤ 1/4000 := (min_le_left _ _).trans (min_le_left _ _)
  have hr' : κ ≤ r/40 := (min_le_left _ _).trans (min_le_right _ _)
  have hs : κ ≤ θ/4/shiftConstant := min_le_right _ _
  refine ⟨κ,κ*θ/100,hθ,hθ',hk,hk',by linarith,?_,by positivity,by linarith⟩
  rw [mul_comm]
  exact (le_div_iff₀ hc).mp hs

lemma width_le (h : DualBudget θ r κ u) : u ≤ 1/1000 := by
  linarith only [h.depth_le,h.upper,mul_le_mul_of_nonneg_left h.le_one h.depth.le]

lemma lower_pos (h : DualBudget θ r κ u) : 0 < r := by
  linarith only [h.depth,h.lower]

lemma shrink (h : DualBudget θ r κ u) {u' : ℝ} (h₁ : 0 < u') (h₂ : u' ≤ u) :
    DualBudget θ r κ u' :=
  { h with width := h₁,upper := by linarith only [h.upper,h₂] }

def diag (X : ℝ) := (10 * log X)^1024

def cross (r κ X : ℝ) := X^(-99:ℝ) + X^(17*κ-r+κ) * diag X

lemma diag_nonneg (X : ℝ) : 0 ≤ diag X := by unfold diag; positivity

lemma cross_nonneg {X : ℝ} (hX : 0 < X) (r κ : ℝ) : 0 ≤ cross r κ X := by
  have := diag_nonneg X
  unfold cross
  positivity

set_option maxHeartbeats 700000 in
lemma numeric (h : DualBudget θ r κ u) :
    ∀ᶠ X : ℝ in atTop, ∀ P B : ℝ, 0 ≤ P → P ≤ X^(8+20*u) → B ≤ X^(7.5:ℝ) →
      (4/θ) * (X^(-(κ*θ/2)) * (P * (diag X + X^(4*κ) * cross r κ X) +
        X^(4*κ) * (B * (X^(0.1:ℝ))^2))) ≤ X^(8-u) := by
  filter_upwards [eventually_gt_atTop (1:ℝ),dual_polylog h.width 1024 1,
    (tendsto_rpow_atTop h.width).eventually (eventually_ge_atTop (16/θ))]
    with X hX hD hK P B hp hp' hb
  have hx := zero_lt_one.trans hX
  have hθ := h.pos
  have hd : diag X ≤ X^u := by simpa only [diag,one_mul] using hD
  have h₁ : X^(4*κ) * X^(-99:ℝ) ≤ X^u := by
    rw [← rpow_add hx]
    exact rpow_le_rpow_of_exponent_le hX.le (by linarith only [h.depth_le,h.width])
  have h₂ : X^(4*κ) * (X^(17*κ-r+κ) * diag X) ≤ X^u := by
    rw [← mul_assoc,← rpow_add hx]
    have he : 4*κ+(17*κ-r+κ) ≤ 0 := by linarith only [h.depth,h.lower]
    exact (mul_le_of_le_one_left (diag_nonneg _)
      (rpow_le_one_of_one_le_of_nonpos hX.le he)).trans hd
  have h₃ : diag X + X^(4*κ) * cross r κ X ≤ 3*X^u := by
    rw [cross,mul_add]
    linarith only [hd,h₁,h₂]
  have h₄ : P * (diag X + X^(4*κ) * cross r κ X) ≤ 3*X^(8+21*u) := by
    refine (mul_le_mul_of_nonneg_left h₃ hp).trans
      ((mul_le_mul_of_nonneg_right hp' (by positivity)).trans_eq ?_)
    rw [mul_left_comm,← rpow_add hx,show 8+20*u+u=8+21*u by ring]
  have h₅ : X^(4*κ)*(B*(X^(0.1:ℝ))^2) ≤ X^(8+21*u) := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb (sq_nonneg _))
      (by positivity : 0 ≤ X^(4*κ))).trans ?_
    rw [← rpow_mul_natCast hx.le,← rpow_add hx,← rpow_add hx]
    apply rpow_le_rpow_of_exponent_le hX.le
    push_cast
    linarith only [h.depth_le,h.width]
  have h₆ : P * (diag X + X^(4*κ) * cross r κ X) +
      X^(4*κ) * (B * (X^(0.1:ℝ))^2) ≤ 4*X^(8+21*u) := by linarith only [h₄,h₅]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₆ (by positivity))
    (by positivity : 0 ≤ 4/θ)).trans ?_
  rw [show 4/θ * (X^(-(κ*θ/2)) * (4*X^(8+21*u))) =
    16/θ * (X^(-(κ*θ/2))*X^(8+21*u)) by ring]
  refine (mul_le_mul_of_nonneg_right hK (by positivity)).trans ?_
  rw [← rpow_add hx,← rpow_add hx]
  exact rpow_le_rpow_of_exponent_le hX.le (by linarith only [h.upper,h.width])

end DualBudget
end
end Twenty
