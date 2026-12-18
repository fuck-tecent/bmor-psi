import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.WedgeSchedule

/-!
Dual estimates for the conductor-twenty wedge.

This file uses the wedge basis and unit displacement construction adapted
from @zhengjieji's Seven (commit 108bb05fa).
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
-/

open Seven Filter Finset
open scoped Classical BigOperators Topology ComplexConjugate

namespace Twenty
noncomputable section

namespace WedgeGrid

/-- Uniform inversion constant for the logarithmic embedding of the two units. -/
def inverseHeight : ℝ := 2 * (|logAlpha| + |logBeta|) / logDet

lemma inverseHeight_pos : 0 < inverseHeight := by
  have h := abs_pos.mpr logAlpha_ne_zero
  have h' : 0 < logDet := log_det_pos
  unfold inverseHeight
  positivity

lemma height_coordinates {m : ℕ} (hm : 0 < m) {H : ℝ} {u : ℤ × ℤ}
    (hu : cubicHeight (unitScale m u) ≤ Real.exp H) :
    |(u.1:ℝ)| ≤ inverseHeight * H / m ∧ |(u.2:ℝ)| ≤ inverseHeight * H / m := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := cubicHeight_le.mp hu
  rw [uLog₃_eq] at h₃
  rw [uLog₄_eq] at h₄
  have ha : |uLog₁ m u| ≤ H := abs_le.mpr ⟨neg_le.mp h₃,h₁⟩
  have hb : |uLog₂ m u| ≤ H := abs_le.mpr ⟨neg_le.mp h₄,h₂⟩
  have hH := (abs_nonneg _).trans ha
  have hd : 0 < logDet := log_det_pos
  have h (x : ℤ) (hx : |(m : ℝ) * x * logDet| ≤ (|logAlpha|+|logBeta|)*H) :
      |(x:ℝ)| ≤ inverseHeight * H / m := by
    rw [abs_mul,abs_mul,abs_of_pos hd,abs_of_pos (by positivity : 0 < (m:ℝ))] at hx
    rw [inverseHeight,div_mul_eq_mul_div,div_div,le_div_iff₀ (by positivity)]
    have hp : 0 ≤ (|logAlpha|+|logBeta|)*H := by positivity
    linarith only [hx,hp]
  constructor
  · refine h _ ?_
    rw [show (m:ℝ) * u.1 * logDet = logAlpha * uLog₁ m u + logBeta * uLog₂ m u by
      rw [uLog₁_eq,uLog₂_eq,logDet]; ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left ha (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hb (abs_nonneg _))
  · refine h _ ?_
    rw [unit_second_coord]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul,add_mul,add_comm]
    exact add_le_add (mul_le_mul_of_nonneg_left hb (abs_nonneg _))
      (mul_le_mul_of_nonneg_left ha (abs_nonneg _))

variable {m k N : ℕ} [NeZero k] {η C : ℝ} (G : WedgeGrid m k N η C)

/-- The coordinate constant can be chosen uniformly after rescaling by log k / m. -/
def coordScale (m k : ℕ) := inverseHeight * (2 * Real.log k) / m

theorem coord_uniform (hm : 0 < m) (hη : η ≤ 1) :
    ∀ l x, |((G.h l x).1:ℝ)| ≤ coordScale m k*N ∧
      |((G.h l x).2:ℝ)| ≤ coordScale m k*N := by
  intro l x
  have h := G.height l x
  have hk : 0 < (k:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne k))
  rw [Real.rpow_def_of_pos hk] at h
  have hc : inverseHeight * (Real.log k * ((1+η/2)*N)) / m ≤ coordScale m k * N := by
    rw [coordScale,div_mul_eq_mul_div,mul_assoc,mul_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ inverseHeight_pos.le
    have hlog := Real.log_natCast_nonneg k
    linarith only [mul_nonneg hlog (Nat.cast_nonneg N),mul_le_mul_of_nonneg_right hη (mul_nonneg hlog (Nat.cast_nonneg N))]
  exact And.imp (fun h => h.trans hc) (fun h => h.trans hc) (height_coordinates hm h)

/-- The same grid with its sharper coordinate bound. -/
def normalized (hm : 0 < m) (hη : η ≤ 1) : WedgeGrid m k N η (coordScale m k) :=
  { G with coord := G.coord_uniform hm hη }

def shiftConstant : ℝ := 8000000000 * inverseHeight * unitGridConst

lemma shiftConstant_pos : 0 < shiftConstant := by
  unfold shiftConstant
  exact mul_pos (mul_pos (by norm_num) inverseHeight_pos) unitGridConst_pos

variable [NeZero N] {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]

theorem uniform_shift (hm : 0 < m) (hη : η ≤ 1) (hk : 1 ≤ coordScale m k)
    (T : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (h : shiftConstant * (N * Real.log k) ≤ ρ * Real.log T)
    (π : O →+ Γ) (z : O) (ξ : AddChar Γ ℂ) :
    cost6 (edgeSymbol π z (positions realPeriod) (unitPool m T) ξ) ≤
      (𝔼 g ∈ unitSquare m T, G.localCost π z g ξ) + ρ := by
  apply ((G.normalized hm hη).shift hm hk T π z ξ).trans
  apply add_le_add le_rfl
  rw [div_le_iff₀ (by positivity)]
  have ht : Real.log T ≤ (unitRadius m T + (1:ℝ))*unitIndexCost m :=
    (div_le_iff₀ (unitIndexCost_pos hm)).mp (Nat.lt_floor_add_one _).le
  apply le_of_mul_le_mul_right _ (unitIndexCost_pos hm)
  rw [mul_assoc ρ]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht hρ)
  refine le_trans (le_of_eq ?_) h
  unfold shiftConstant coordScale unitIndexCost
  have hm' : 0 < (m:ℝ) := by positivity
  field_simp
  ring

variable {γ a B e : ℝ}

/-- Directional energy after applying the transpose of the wedge basis. -/
def dualEnergy {Ω : Type*} (S : Finset Ω) (β : Ω → ℝ)
    (X : Ω → G.V → ℝ) (a : ℝ) : ℝ :=
  ∑ x ∈ S, β x * ∑ p, (∑ v, G.E a v p * X x v)^2

omit [NeZero N] in
lemma dualEnergy_eq {Ω : Type*} (S : Finset Ω) (β : Ω → ℝ)
    (X : Ω → G.V → ℝ) (a : ℝ) :
    G.dualEnergy S β X a =
      ∑ v, ∑ w, (∑ p, G.E a v p * G.E a w p) * ∑ x ∈ S, β x * (X x v * X x w) := by
  unfold dualEnergy
  have he (x : Ω) (p : G.Column) :
      β x * (∑ v, G.E a v p * X x v)^2 =
        ∑ v, ∑ w, G.E a v p * G.E a w p * (β x * (X x v * X x w)) := by
    rw [sq]
    simp only [sum_mul,mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  simp only [mul_sum,he]
  rw [sum_comm]
  simp_rw [sum_comm (s := S),← mul_sum]
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm]

omit [NeZero N] in
lemma dualEnergy_le {Ω : Type*} (S : Finset Ω) (β : Ω → ℝ)
    (X : Ω → G.V → ℝ) (ha : 0 ≤ a) (hB : 0 ≤ B) (he : 0 ≤ e)
    (h : ∀ v w, (∑ x ∈ S, β x * (X x v * X x w)) ≤ (if v = w then B else 0) + e) :
    G.dualEnergy S β X a ≤ (G.V.card:ℝ) * ((G.V.card:ℝ)^(-a) * (B + G.V.card * e)) := by
  rw [G.dualEnergy_eq]
  let R := (G.V.card:ℝ)^(-a)
  have hrow (v w : G.V) :
      (∑ p, G.E a v p * G.E a w p) * (∑ x ∈ S, β x * (X x v * X x w)) ≤
        R * ((if v = w then B else 0) + e) := by
    exact (mul_le_mul_of_nonneg_left (h v w) ((G.kernel a ha).nn v w)).trans
      (mul_le_mul_of_nonneg_right ((G.kernel a ha).cap v w)
        (add_nonneg (by split <;> first | exact hB | exact le_rfl) he))
  refine (sum_le_sum (s:=univ) fun v _ => sum_le_sum (s:=univ) fun w _ => hrow v w).trans ?_
  simp [← mul_sum,sum_add_distrib,R]

def axisEnergy (π : O →+ Γ) (z : O) (g : ℤ × ℤ) (U : Γ → ℝ) (a : ℝ) : ℝ :=
  G.dualEnergy univ (fun _ => 1) (fun x v => U (x + G.axis π z g v)) a

omit [NeZero N] in
/-- Spatial extension can be used before the covariance bound. -/
lemma axisEnergy_extend {Ω : Type*} (π : O →+ Γ) (z : O) (g : ℤ × ℤ) (U : Γ → ℝ)
    (a : ℝ) (S : Finset Ω) (β : Ω → ℝ) (X : Ω → G.V → ℝ)
    (h : ∀ f : (G.V → ℝ) → ℝ, (∀ v, 0 ≤ f v) → f 0 = 0 →
      (∑ x, f (fun v => U (x + G.axis π z g v))) ≤ ∑ x ∈ S, β x * f (X x)) :
    G.axisEnergy π z g U a ≤ G.dualEnergy S β X a := by
  unfold axisEnergy dualEnergy
  simp only [one_mul]
  exact h (fun y => ∑ p, (∑ v, G.E a v p * y v)^2)
    (fun _ => sum_nonneg fun _ _ => sq_nonneg _) (by simp)

theorem direction_inner (π : O →+ Γ) (z : O) (g : ℤ × ℤ)
    (hγ : 0 < γ) (hγ' : γ ≤ 1) (hk : 36 / γ^2 ≤ (k:ℝ)^η)
    (P : Γ → ℂ) (hP : ∀ ξ, fiberFourier P ξ ≠ 0 → a ≤ G.localCost π z g ξ)
    (U : Γ → ℝ) :
    ((G.V.card:ℝ) * (∑ x, U x * (P x).re))^2 ≤
      G.axisEnergy π z g U (a-5*γ) * ((G.V.card:ℝ)^(1+2*η) * (∑ x, ‖P x‖^2)) := by
  obtain ⟨H,hH,heH⟩ := G.factor π z g hγ hγ' P hP
  let A : Γ × G.Column → ℝ :=
    fun xp => ∑ v, G.E (a-5*γ) v xp.2 * U (xp.1 + G.axis π z g v)
  let F : Γ × G.Column → ℝ := fun xp => (H xp.1 xp.2).re
  have h₁ : (∑ xp, A xp * F xp) = (G.V.card:ℝ) * ∑ x, U x * (P x).re := by
    have hx := scan G.V (G.axis π z g) (fun x => U x * (P x).re)
    rw [Fintype.card_coe] at hx
    rw [← hx,Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    simp only [A,F,sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun v _ => ?_
    rw [show P (x + G.axis π z g v) =
      ∑ p, (G.E (a-5*γ) v p : ℂ) * H x p from hH x v,Complex.re_sum,mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
    ring
  have h₂ : (∑ xp, A xp ^ 2) = G.axisEnergy π z g U (a-5*γ) := by
    rw [Fintype.sum_prod_type]
    simp only [axisEnergy,dualEnergy,A,one_mul]
  have h₃ : (∑ xp, F xp ^ 2) ≤ (G.V.card:ℝ)^(1+2*η) * (∑ x, ‖P x‖^2) := by
    rw [Fintype.sum_prod_type]
    apply le_trans _ (heH.trans (mul_le_mul_of_nonneg_right (G.scale_energy hk)
      (sum_nonneg fun _ _ => sq_nonneg _)))
    refine sum_le_sum fun x _ => sum_le_sum fun p _ => ?_
    exact sq_le_sq.mpr ((Complex.abs_re_le_norm (H x p)).trans (le_abs_self _))
  rw [← h₁,← h₂]
  exact (sum_mul_sq_le_sq_mul_sq univ A F).trans
    (mul_le_mul_of_nonneg_left h₃ (sum_nonneg fun _ _ => sq_nonneg _))

def localProjection (π : O →+ Γ) (z : O) (g : ℤ × ℤ) (U : Γ → ℝ) (a : ℝ) (ξ : AddChar Γ ℂ) : ℝ :=
  if a ≤ G.localCost π z g ξ then ‖realTransform U ξ‖^2 else 0

omit [NeZero N] in
lemma localProjection_nonneg (π : O →+ Γ) (z : O) (g : ℤ × ℤ) (U : Γ → ℝ)
    (a : ℝ) (ξ : AddChar Γ ℂ) : 0 ≤ G.localProjection π z g U a ξ := by
  unfold localProjection
  split <;> positivity

set_option maxHeartbeats 600000 in
theorem local_energy (π : O →+ Γ) (z : O) (g : ℤ × ℤ)
    (hγ : 0 < γ) (hγ' : γ ≤ 1) (hk : 36 / γ^2 ≤ (k:ℝ)^η)
    (U : Γ → ℝ) (a : ℝ) :
    (G.V.card:ℝ)^2 * (𝔼 ξ, G.localProjection π z g U a ξ) ≤
      G.axisEnergy π z g U (a-5*γ) * (G.V.card:ℝ)^(1+2*η) := by
  let P := wedgeInv (fun ξ => if a ≤ G.localCost π z g ξ then realTransform U ξ else 0)
  have hP (ξ : AddChar Γ ℂ) : fiberFourier P ξ ≠ 0 → a ≤ G.localCost π z g ξ := by
    intro h
    by_contra ha
    exact h (by simp [P,wedge_fourier_inv,ha])
  let Q := 𝔼 ξ, G.localProjection π z g U a ξ
  have hsq : (∑ x, ‖P x‖^2) = Q := by
    rw [← fiber_fourier_parseval]
    refine expect_congr rfl fun ξ _ => ?_
    simp only [P,wedge_fourier_inv,localProjection]
    split <;> simp
  have hip : (∑ x, U x * (P x).re) = Q := by
    have hr := congrArg Complex.re (paired_parseval (fun x => (U x:ℂ)) P)
    rw [Complex.re_sum,Complex.re_expect] at hr
    simp only [Complex.star_def,Complex.conj_ofReal] at hr
    refine (Eq.trans ?_ hr).trans ?_
    · refine sum_congr rfl fun x _ => ?_
      rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    refine expect_congr rfl fun ξ _ => ?_
    change (conj (realTransform U ξ) * fiberFourier P ξ).re = _
    simp only [P,wedge_fourier_inv,localProjection]
    split
    · rw [mul_comm,norm_sq_real]
    · simp
  have hp := G.direction_inner π z g hγ hγ' hk P hP U
  rw [hip,hsq,mul_pow,sq Q,← mul_assoc,← mul_assoc] at hp
  rcases (show 0 ≤ Q from expect_nonneg fun ξ _ => G.localProjection_nonneg _ _ _ _ _ _).eq_or_lt with h|h
  · change _ * Q ≤ _
    rw [← h,mul_zero]
    apply mul_nonneg _ (by positivity)
    unfold axisEnergy dualEnergy
    exact sum_nonneg fun _ _ => mul_nonneg zero_le_one (sum_nonneg fun _ _ => sq_nonneg _)
  exact le_of_mul_le_mul_right hp h

variable {θ : ℝ} {T : ℕ}

def globalProjection (π : O →+ Γ) (z : O) (m T : ℕ) (U : Γ → ℝ)
    (θ : ℝ) (ξ : AddChar Γ ℂ) : ℝ :=
  if θ < cost6 (edgeSymbol π z (positions realPeriod) (unitPool m T) ξ)
    then ‖realTransform U ξ‖^2 else 0

theorem local_to_global (hm : 0 < m) (hη : η ≤ 1) (hk : 1 ≤ coordScale m k)
    (hθ : 0 < θ) (h : shiftConstant * (N * Real.log k) ≤ θ/4 * Real.log T)
    (π : O →+ Γ) (z : O) (U : Γ → ℝ) (ξ : AddChar Γ ℂ) :
    θ/4 * globalProjection π z m T U θ ξ ≤
      𝔼 g ∈ unitSquare m T, G.localProjection π z g U (θ/2) ξ := by
  unfold globalProjection
  split
  · rename_i hh
    have hu : (unitSquare m T).Nonempty := card_pos.mp (by rw [unitSquare_card]; positivity)
    have hb (g : ℤ × ℤ) (_hg : g ∈ unitSquare m T) :
        G.localCost π z g ξ * ‖realTransform U ξ‖^2 ≤
          θ/2 * ‖realTransform U ξ‖^2 + G.localProjection π z g U (θ/2) ξ := by
      unfold localProjection
      split
      · exact le_add_of_nonneg_of_le (by positivity)
          (mul_le_of_le_one_left (sq_nonneg _) (G.localCost_bounds π z g ξ).2)
      · rename_i hn
        rw [add_zero]
        exact mul_le_mul_of_nonneg_right (not_le.mp hn).le (sq_nonneg _)
    have hl := expect_le_expect hb
    rw [expect_add_distrib,expect_const hu,← expect_mul] at hl
    have ht := G.uniform_shift hm hη hk T (by positivity) h π z ξ
    have hh' : θ*3/4 ≤ 𝔼 g ∈ unitSquare m T, G.localCost π z g ξ := by
      linarith only [ht,hh]
    linarith only [hl,mul_le_mul_of_nonneg_right hh' (sq_nonneg ‖realTransform U ξ‖)]
  rw [mul_zero]
  exact expect_nonneg fun _ _ => G.localProjection_nonneg _ _ _ _ _ _

lemma local_energy_normalized (π : O →+ Γ) (z : O) (g : ℤ × ℤ)
    (hγ : 0 < γ) (hγ' : γ ≤ 1) (hk : 36 / γ^2 ≤ (k:ℝ)^η)
    (U : Γ → ℝ) (a : ℝ) {L : ℝ}
    (hc : G.axisEnergy π z g U (a-5*γ) ≤
      (G.V.card:ℝ) * ((G.V.card:ℝ)^(-(a-5*γ)) * L)) :
    (𝔼 ξ, G.localProjection π z g U a ξ) ≤ (G.V.card:ℝ)^(2*η-a+5*γ)*L := by
  have hv : 0 < (G.V.card:ℝ) := Nat.cast_pos.mpr G.rows_pos
  apply le_of_mul_le_mul_left _ (show 0 < (G.V.card:ℝ)^2 by positivity)
  refine (G.local_energy π z g hγ hγ' hk U a).trans
    ((mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq ?_)
  have he : (G.V.card:ℝ)^(-(a-5*γ)) * (G.V.card:ℝ)^(1+2*η) =
      (G.V.card:ℝ)*(G.V.card:ℝ)^(2*η-a+5*γ) := by
    rw [← Real.rpow_add hv,show -(a-5*γ)+(1+2*η) = 2*η-a+5*γ+1 by ring,
      Real.rpow_add_one hv.ne',mul_comm]
  linear_combination G.V.card*L*he

/-- A global Fourier estimate using any shift-wise spatial energy majorant.
The exponent saving is independent of the frozen modulus. -/
theorem projected_energy (hm : 0 < m) (hη : η ≤ 1) (hk : 1 ≤ coordScale m k)
    (hθ : 0 < θ) (h : shiftConstant * (N * Real.log k) ≤ θ/4 * Real.log T)
    (hγ : 0 < γ) (hγ' : γ ≤ 1) (hγk : 36 / γ^2 ≤ (k:ℝ)^η)
    (π : O →+ Γ) (z : O) (U : Γ → ℝ) {L : ℝ}
    (hc : ∀ g ∈ unitSquare m T, G.axisEnergy π z g U (θ/2-5*γ) ≤
      (G.V.card:ℝ) * ((G.V.card:ℝ)^(-(θ/2-5*γ)) * L)) :
    (𝔼 ξ, globalProjection π z m T U θ ξ) ≤ (4/θ)*((G.V.card:ℝ)^(2*η-θ/2+5*γ)*L) := by
  have hu : (unitSquare m T).Nonempty := card_pos.mp (by rw [unitSquare_card]; positivity)
  rw [div_mul_eq_mul_div,le_div_iff₀ hθ]
  have hp := expect_le_expect (s:=univ)
    (fun ξ _ => G.local_to_global hm hη hk hθ h π z U ξ)
  rw [← mul_expect,expect_comm] at hp
  have hb := expect_le hu fun g hg =>
    G.local_energy_normalized π z g hγ hγ' hγk U (θ/2) (hc g hg)
  linarith only [hp,hb]

theorem projected_energy_cov (hm : 0 < m) (hη : η ≤ 1) (hk : 1 ≤ coordScale m k)
    (hθ : 0 < θ) (h : shiftConstant * (N * Real.log k) ≤ θ/4 * Real.log T)
    (hγ : 0 < γ) (hγ' : γ ≤ 1) (hγk : 36 / γ^2 ≤ (k:ℝ)^η)
    (hcut : 5*γ ≤ θ/2)
    (π : O →+ Γ) (z : O) (U : Γ → ℝ) (hB : 0 ≤ B) (he : 0 ≤ e)
    (hc : ∀ g ∈ unitSquare m T, ∀ v w, (∑ x, U (x + G.axis π z g v) *
      U (x + G.axis π z g w)) ≤ (if v = w then B else 0) + e) :
    (𝔼 ξ, globalProjection π z m T U θ ξ) ≤
      (4/θ)*((G.V.card:ℝ)^(2*η-θ/2+5*γ)*(B + G.V.card*e)) := by
  apply G.projected_energy hm hη hk hθ h hγ hγ' hγk π z U
  intro g hg
  refine G.dualEnergy_le _ _ _ (sub_nonneg.mpr hcut) hB he ?_
  simpa only [one_mul] using hc g hg

section Schedule

open Real CMGold

variable {κ : ℝ}

/-- Parameters for the auxiliary wedge at a fixed positive power of the physical scale. -/
structure DualReady (W : WedgeGrid m k N (θ/40) C) (T : ℕ) (κ : ℝ) : Prop where
  frozen : 0 < m
  cutoff : 0 < θ
  cutoff_le : θ ≤ 1
  large : 36/(θ/40)^2 ≤ (k:ℝ)^(θ/40)
  coord : 1 ≤ coordScale m k
  shift : shiftConstant * (N * log k) ≤ θ/4 * log T
  lower : (T:ℝ)^(2*κ) ≤ W.V.card
  upper : (W.V.card:ℝ) ≤ (T:ℝ)^(4*κ)
  volume : (k:ℝ)^(8*(1+θ/40)*N:ℝ) ≤ (T:ℝ)^(16*κ)
  positive : 0 < T

omit [NeZero k] [NeZero N] in
lemma coordScale_top (hm : 0 < m) : Tendsto (coordScale m) atTop atTop := by
  unfold coordScale
  exact ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
    (by norm_num : (0:ℝ) < 2) |>.const_mul_atTop inverseHeight_pos).atTop_div_const (by positivity)

omit [NeZero N] in
lemma dual_parameters (hm : 0 < m) (hθ : 0 < θ) (hθ' : θ ≤ 1) (hκ : 0 < κ)
    (hκ' : shiftConstant*κ ≤ θ/4) (hk : 1 < k)
    (hl : 36/(θ/40)^2 ≤ (k:ℝ)^(θ/40)) (hc : 1 ≤ coordScale m k)
    (hN : ∀ᶠ n : ℕ in atTop, Nonempty (WedgeGrid m k n (θ/40) C)) :
    ∀ᶠ T : ℕ in atTop, ∃ n : ℕ, ∃ _hn : NeZero n, ∃ W : WedgeGrid m k n (θ/40) C,
      DualReady W T κ := by
  have hk₁ : 1 < (k:ℝ) := Nat.one_lt_cast.mpr hk
  have hk₀ : 0 < (k:ℝ) := zero_lt_one.trans hk₁
  have hlog := log_pos hk₁
  have hT : Tendsto (fun T : ℕ => κ*log T / log k) atTop atTop :=
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
      hκ).atTop_div_const hlog
  have hf := tendsto_nat_floor_atTop.comp hT
  filter_upwards [hf.eventually hN,hf.eventually (eventually_gt_atTop 0),
    eventually_gt_atTop 0] with T hW hn ht
  let n := ⌊κ*log T / log k⌋₊
  change 0 < n at hn
  obtain ⟨W⟩ := hW
  change WedgeGrid m k n (θ/40) C at W
  have h₁ : (n:ℝ)*log k ≤ κ*log T := (le_div_iff₀ hlog).mp
    (Nat.floor_le (div_nonneg (mul_nonneg hκ.le (log_natCast_nonneg _)) hlog.le))
  have h₂ : κ*log T < ((n:ℝ)+1)*log k := (div_lt_iff₀ hlog).mp (Nat.lt_floor_add_one _)
  have h₃ := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ n from Nat.one_le_cast.mpr hn) hlog.le
  have ht₀ : 0 < (T:ℝ) := by positivity
  have hh : (W.V.card:ℝ) = exp (log k * (4*n)) := by
    rw [W.rows,Nat.cast_pow,← Real.rpow_natCast,Real.rpow_def_of_pos hk₀]
    norm_num
  refine ⟨n,⟨hn.ne'⟩,W,hm,hθ,hθ',hl,hc,?_,?_,?_,?_,ht⟩
  · refine (mul_le_mul_of_nonneg_left h₁ shiftConstant_pos.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hκ' (log_natCast_nonneg _)
  · rw [rpow_def_of_pos ht₀,hh,exp_le_exp]
    linarith only [h₂,h₃]
  · rw [hh,rpow_def_of_pos ht₀,exp_le_exp]
    linarith only [h₁]
  · rw [rpow_def_of_pos hk₀,rpow_def_of_pos ht₀,exp_le_exp]
    have h₄ : 1+θ/40 ≤ 2 := by linarith
    linarith only [h₁,mul_le_mul_of_nonneg_right h₄ (mul_nonneg
      (Nat.cast_nonneg n) hlog.le)]

omit [NeZero k] [NeZero N] in
theorem dual_schedule (hm : 0 < m) (hθ : 0 < θ) (hθ' : θ ≤ 1) (hκ : 0 < κ)
    (hκ' : shiftConstant*κ ≤ θ/4) :
    ∃ k : ℕ, ∃ _hk : NeZero k, ∃ C : ℝ, 1 ≤ C ∧
      ∀ᶠ T : ℕ in atTop, ∃ N : ℕ, ∃ _hn : NeZero N, ∃ W : WedgeGrid m k N (θ/40) C,
        DualReady W T κ := by
  have h : Tendsto (fun k : ℕ => (k:ℝ)^(θ/40)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < θ/40)).comp tendsto_natCast_atTop_atTop
  obtain ⟨k,hk,hl,hc,hg⟩ := ((eventually_gt_atTop 1).and
    ((h.eventually (eventually_ge_atTop (36/(θ/40)^2))).and (((coordScale_top hm).eventually
      (eventually_ge_atTop 1)).and (wedge_grid hm (by positivity : 0 < θ/40))))).exists
  let _ : NeZero k := ⟨(zero_lt_one.trans hk).ne'⟩
  obtain ⟨C,hC,hN⟩ := hg
  exact ⟨k,inferInstance,C,hC,dual_parameters hm hθ hθ' hκ hκ' hk hl hc hN⟩

variable {W : WedgeGrid m k N (θ/40) C}

omit [NeZero N] in
lemma DualReady.pair_norm (hw : DualReady W T κ) (v w : W.V) :
    (nrm (v.val - w.val):ℝ) ≤ (T:ℝ)^(16*κ) :=
  (W.pair_radius v.val v.property w.val w.property).2.le.trans hw.volume

theorem DualReady.projected (hw : DualReady W T κ)
    (φ : O →+ Γ) (z : O) (U : Γ → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hc : ∀ g ∈ unitSquare m T, W.axisEnergy φ z g U (θ/2-5*(θ/40)) ≤
      (W.V.card:ℝ) * ((W.V.card:ℝ)^(-(θ/2-5*(θ/40))) * L)) :
    (𝔼 ξ, globalProjection φ z m T U θ ξ) ≤ (4/θ)*((T:ℝ)^(-(κ*θ/2))*L) := by
  have hθ := hw.cutoff
  have h₁ : θ/40 ≤ 1 := by linarith [hw.cutoff_le]
  refine (W.projected_energy hw.frozen h₁ hw.coord hθ hw.shift (by positivity) h₁
    hw.large φ z U hc).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ hL
  have hn : 0 < (T:ℝ) := Nat.cast_pos.mpr hw.positive
  have hv : 1 ≤ (W.V.card:ℝ) := Nat.one_le_cast.mpr W.rows_pos
  refine (Real.rpow_le_rpow_of_exponent_le hv (show 2*(θ/40)-θ/2+5*(θ/40) ≤ -θ/4
    by linarith)).trans ?_
  rw [show -(κ*θ/2)=2*κ*(-θ/4) by ring, Real.rpow_mul hn.le]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) hw.lower (by linarith)

end Schedule
end WedgeGrid
end
end Twenty
