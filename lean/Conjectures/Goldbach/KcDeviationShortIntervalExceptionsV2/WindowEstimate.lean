import Mathlib
import Conjectures.Goldbach.KcDeviationShortIntervalExceptionsV2.FinalScales
import Conjectures.Goldbach.KcDeviationShortIntervalExceptionsV2.HeavySubset
import Conjectures.Goldbach.KcDeviationShortIntervalExceptionsV2.RankPacking
import Conjectures.Goldbach.KcDeviationShortIntervalExceptionsV2.ProgressionLine
import Conjectures.Goldbach.KcDeviationShortIntervalExceptionsV2.BohrModel

open Finset
open scoped BigOperators Classical

namespace ShortIntervalExceptions

/-- Two independent ordered j-tuples from B have the same sum with this probability. -/
noncomputable def collision (B : Finset ℤ) (j : ℕ) : ℝ :=
  (∑ f ∈ Fintype.piFinset (fun _ : Fin j => B),
    ∑ g ∈ Fintype.piFinset (fun _ : Fin j => B),
      if (∑ i, f i) = (∑ i, g i) then (1 : ℝ) else 0) / (B.card : ℝ) ^ (2 * j)

lemma collision_one (B : Finset ℤ) (hB : B.Nonempty) :
    collision B 1 = 1 / (B.card : ℝ) := by
  classical
  have hc : (0 : ℝ) < B.card := by exact_mod_cast hB.card_pos
  have equiv (f g : Fin 1 → ℤ) : (∑ i, f i) = (∑ i, g i) ↔ g = f := by
    simp only [Fin.sum_univ_one]
    constructor
    · intro h
      funext i
      simpa only [Subsingleton.elim i 0] using h.symm
    · rintro rfl
      rfl
  simp only [collision, equiv, two_mul, Nat.reduceAdd]
  simp [pow_two, field]
  have hf : ∀ f ∈ Fintype.piFinset (fun _ : Fin 1 => B), f 0 ∈ B := fun f hf => Fintype.mem_piFinset.mp hf 0
  rw [Finset.filter_true_of_mem hf]
  simp

/-- Fixing all but the first coordinate determines the remaining summand. -/
lemma fiber_bound {B : Finset ℤ} (j : ℕ) (s : ℤ) :
    ((Fintype.piFinset (fun _ : Fin (j+1) => B)).filter
      (fun g => (∑ i, g i) = s)).card ≤ B.card ^ j := by
  classical
  let T := Fintype.piFinset (fun _ : Fin j => B)
  have h := Finset.card_le_card_of_injOn
    (t := T) (s := (Fintype.piFinset (fun _ : Fin (j+1) => B)).filter (fun g => (∑ i, g i) = s))
    (fun g (i : Fin j) => g i.succ)
    (by intro g hg; exact Fintype.mem_piFinset.mpr (fun i => Fintype.mem_piFinset.mp (Finset.mem_filter.mp hg).1 i.succ))
    (by
      intro g hg f hf he
      have hsum := (Finset.mem_filter.mp hg).2.trans (Finset.mem_filter.mp hf).2.symm
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hsum
      have htail : (∑ i : Fin j, g i.succ) = ∑ i : Fin j, f i.succ :=
        Finset.sum_congr rfl fun i _ => congrFun he i
      rw [htail] at hsum
      funext i
      exact Fin.cases (add_right_cancel hsum) (fun t => congrFun he t) i)
  simpa [T] using h

/-- Conditioning the sum of j+1 elements on its last j entries.
After division by |B|^(j+1), this is the translation-overlap estimate (43). -/
theorem translation_overlap (B W : Finset ℤ) (j K : ℕ)
    (hK : ∀ y : ℤ, (B.filter (fun x => x+y ∈ W)).card ≤ K) :
    ((Fintype.piFinset (fun _ : Fin (j+1) => B)).filter
      (fun g => (∑ i, g i) ∈ W)).card ≤ B.card^j * K := by
  classical
  let U := (Fintype.piFinset (fun _ : Fin (j+1) => B)).filter (fun g => (∑ i, g i) ∈ W)
  let T := Fintype.piFinset (fun _ : Fin j => B)
  let tail := fun (g : Fin (j+1) → ℤ) (i : Fin j) => g i.succ
  have hmap : (U : Set _).MapsTo tail T := by
    intro g hg
    exact Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mp (Finset.mem_filter.mp hg).1 i.succ
  have hf (v : Fin j → ℤ) : (U.filter (fun g => tail g = v)).card ≤ K := by
    apply le_trans _ (hK (∑ i, v i))
    apply Finset.card_le_card_of_injOn (fun g => g 0)
    · intro g hg
      obtain ⟨hu,hv⟩ := Finset.mem_filter.mp hg
      obtain ⟨hgb,hgw⟩ := Finset.mem_filter.mp hu
      apply Finset.mem_filter.mpr
      refine ⟨Fintype.mem_piFinset.mp hgb 0, ?_⟩
      rw [Fin.sum_univ_succ] at hgw
      change g 0 + ∑ i, tail g i ∈ W at hgw
      rwa [hv] at hgw
    · intro f hf g hg hfg
      have he := (Finset.mem_filter.mp hf).2.trans (Finset.mem_filter.mp hg).2.symm
      funext i
      exact Fin.cases hfg (fun k => congrFun he k) i
  change U.card ≤ _
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  calc
    _ ≤ ∑ _v ∈ T, K := Finset.sum_le_sum (fun v _ => hf v)
    _ = _ := by simp [T]

lemma mass_upper {B : Finset ℤ} (hB : B.Nonempty) {j : ℕ} (hj : 0 < j) :
    (B.card : ℝ) * collision B j ≤ 1 := by
  classical
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  have hb : (0:ℝ) < B.card := by exact_mod_cast hB.card_pos
  let T := Fintype.piFinset (fun _ : Fin (j+1) => B)
  have hf (f : Fin (j+1) → ℤ) :
      (∑ g ∈ T, if (∑ i, f i) = (∑ i, g i) then (1:ℝ) else 0) ≤ (B.card:ℝ)^j := by
    rw [Finset.sum_boole]
    dsimp [T]
    exact_mod_cast (by simpa [eq_comm] using fiber_bound (B := B) j (∑ i, f i))
  have hsum := Finset.sum_le_sum (s := T) (fun f _ => hf f)
  simp only [sum_const, nsmul_eq_mul] at hsum
  have cardT : T.card = B.card^(j+1) := by simp [T]
  rw [cardT, Nat.cast_pow] at hsum
  rw [collision, ← mul_div_assoc, div_le_iff₀ (pow_pos hb _), one_mul]
  calc
    _ ≤ (B.card : ℝ)*((B.card:ℝ)^(j+1)*(B.card:ℝ)^j) := mul_le_mul_of_nonneg_left hsum hb.le
    _ = _ := by
      rw [show 2 * (j+1) = (j+1)+j+1 by omega, pow_succ, pow_add]
      ring

lemma mass_lower {b D m A P : ℝ} (hb : 0 ≤ b) (hD : 0 < D)
    (hlarge : Real.sqrt m * Real.exp (-A) ≤ b)
    (hcost : D ≤ Real.sqrt m * Real.exp A) (hP : 1/D ≤ P) :
    Real.exp (-2*A) ≤ b*P := by
  have h1 := mul_le_mul_of_nonneg_left hcost (Real.exp_pos (-2*A)).le
  have h2 : Real.exp (-2*A) * (Real.sqrt m * Real.exp A) =
      Real.sqrt m * Real.exp (-A) := by
    rw [mul_left_comm, ← Real.exp_add]
    congr 2
    ring
  rw [h2] at h1
  calc
    _ ≤ b / D := (le_div_iff₀ hD).mpr (h1.trans hlarge)
    _ ≤ _ := by simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hP hb

private lemma telescope {v : ℕ → ℝ} {K : ℝ} (hK : 0 < K) (J : ℕ) (hJ : 0 < J)
    (h : ∀ i < J, K * v (i+1) < v i) : K ^ J * v J < v 0 := by
  induction J with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simpa using h 0 (by decide)
    | succ n =>
      calc
        K ^ (n+1+1) * v (n+1+1) = K ^ (n+1) * (K * v (n+1+1)) := by rw [pow_succ K (n+1)]; ring
        _ < K ^ (n+1) * v (n+1) := mul_lt_mul_of_pos_left (h (n+1) (by omega)) (pow_pos hK _)
        _ < v 0 := ih (by omega) (fun i hi => h i (by omega))

/-- The input moment bound is exactly the conclusion of KcDeviationMomentInequality
at the single order 2^J, before normalization. Only L = log(3X) carries the location. -/
theorem slow_collision_scale {B : Finset ℤ} (hB : B.Nonempty) {J : ℕ} (hJ : 0 < J)
    {m L C K : ℝ} (hm : 0 < m) (hL : 0 < L) (hC : 0 < C) (hK : 0 < K)
    (hMoment :
      (B.card : ℝ) ^ (2 * (2 ^ J)) / (Real.sqrt m * L * (C * L ^ 2) ^ (2 ^ J)) ≤
        ∑ f ∈ Fintype.piFinset (fun _ : Fin (2 ^ J) => B),
          ∑ g ∈ Fintype.piFinset (fun _ : Fin (2 ^ J) => B),
            if (∑ i, f i) = (∑ i, g i) then (1 : ℝ) else 0)
    (hBudget : Real.sqrt m * L * (C * L ^ 2) ^ (2 ^ J) ≤ (B.card : ℝ) * K ^ J) :
    ∃ i < J, collision B (2^i) ≤ K * collision B (2^(i+1)) := by
  have hb : (0 : ℝ) < B.card := by exact_mod_cast hB.card_pos
  let D := Real.sqrt m * L * (C * L ^ 2) ^ (2 ^ J)
  have hD : 0 < D := by dsimp [D]; positivity
  have hp : 0 < (B.card : ℝ) ^ (2 * (2 ^ J : ℕ)) := pow_pos hb _
  have hend : 1 / D ≤ collision B (2 ^ J) := by
    rw [collision, le_div_iff₀ hp]
    simpa [div_eq_mul_inv, mul_comm, D] using hMoment
  by_contra! h
  have ht := telescope (v := fun i => collision B (2^i)) hK J hJ h
  simp only [pow_zero, collision_one B hB] at ht
  have hu := (mul_le_mul_of_nonneg_left hend (pow_pos hK J).le).trans_lt ht
  have hv : K ^ J / D < 1 / (B.card : ℝ) := by simpa [div_eq_mul_inv] using hu
  have := (div_lt_div_iff₀ hD hb).mp hv
  change D ≤ _ at hBudget
  nlinarith

/-- The last step of the incidence argument excludes a putative large exceptional set
when one has the linear rank bound. The parameters S and T represent
sqrt(λ/log λ) and log λ, so S²T = λ. -/
theorem excludes_large_set {lam S T eta z U A y c₆ c₇ c₁₀ b : ℝ}
    (hlam : 0 < lam) (hS : 0 ≤ S) (hT : 1 ≤ T) (hscale : S^2*T = lam)
    (he : 0 ≤ eta) (hz : z ≤ 3*eta*S) (hz0 : 0 ≤ z)
    (hU : U ≤ eta*S) (hA : A ≤ eta*S*T) (hy : y ≤ 3*eta*S*T)
    (h₆ : 0 ≤ c₆) (h₇ : 0 ≤ c₇) (h₁₀ : 0 ≤ c₁₀)
    (hlinear : 3*c₇*eta*S*T ≤ lam/12)
    (hquad : 15*c₆*c₁₀*eta^2 ≤ 1/12)
    (hlarge : lam/3 ≤ b)
    (hinc : b ≤ c₇*y + c₆*c₁₀*z*(U+A+y)) : False := by
  have hT' : 0 ≤ eta*S*(T-1) := by positivity
  have hsum : U + A + y ≤ 5*eta*S*T := by linarith
  have hprod : z*(U+A+y) ≤ 15*eta^2*lam := calc
    z*(U+A+y) ≤ z*(5*eta*S*T) := mul_le_mul_of_nonneg_left hsum hz0
    _ ≤ (3*eta*S)*(5*eta*S*T) := mul_le_mul_of_nonneg_right hz (by positivity)
    _ = 15*eta^2*lam := by rw [← hscale]; ring
  have h1 := mul_le_mul_of_nonneg_left hy h₇
  have h2 := mul_le_mul_of_nonneg_left hprod (mul_nonneg h₆ h₁₀)
  have h3 := mul_le_mul_of_nonneg_right hquad hlam.le
  nlinarith

/-- A hypothesized large exceptional set supplies the endpoint budget needed
for slow_collision_scale. Here A is the proposed saving in the exponent. -/
theorem endpoint_budget {m L C b A : ℝ} {J : ℕ} (hm : 0 < m) (hL : 0 < L)
    (hC : 0 < C) (hlarge : Real.sqrt m * Real.exp (-A) ≤ b)
    (hcost : Real.log L + ((2^J : ℕ) : ℝ) * (Real.log C + 2 * Real.log L) ≤ A)
    {v : ℝ} (hspan : 2*A ≤ (J : ℝ)*v) :
    Real.sqrt m * L * (C * L^2)^(2^J : ℕ) ≤ b * Real.exp v ^ J := by
  have hpos : 0 < L * (C * L^2)^(2^J : ℕ) := by positivity
  have hlog : Real.log (L * (C * L^2)^(2^J : ℕ)) ≤ A := by
    rw [Real.log_mul hL.ne' (by positivity), Real.log_pow,
      Real.log_mul hC.ne' (by positivity), Real.log_pow]
    exact hcost
  have he := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log hpos] at he
  have he' : Real.exp A ≤ Real.exp (-A) * Real.exp v ^ J := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
    linarith
  calc
    _ ≤ Real.sqrt m * Real.exp A := by rw [mul_assoc]; gcongr
    _ ≤ Real.sqrt m * (Real.exp (-A) * Real.exp v ^ J) := by gcongr
    _ ≤ _ := by rw [← mul_assoc]; gcongr

/-- Counting points on a structurally extracted progression of length t. -/
theorem progression_length {t b L C D : ℝ} (ht : 0 < t) (hC : 0 < C) (hL : 0 < L)
    (hdense : t * Real.exp (-D) ≤ b) (hcount : b ≤ C * Real.sqrt t * L^3) :
    Real.log t ≤ 2*Real.log C + 6*Real.log L + 2*D := by
  have h := Real.log_le_log (mul_pos ht (Real.exp_pos _)) (hdense.trans hcount)
  rw [Real.log_mul ht.ne' (Real.exp_pos _).ne', Real.log_exp,
    Real.log_mul (by positivity) (by positivity), Real.log_mul hC.ne' (by positivity),
    Real.log_sqrt ht.le, Real.log_pow] at h
  linarith

/-- A fixed power gap always absorbs the stretched exponential in the frozen goal. -/
theorem absorb_fixed_power {α C : ℝ} (hα : α < 1/2) (hC : 0 < C) :
    ∀ᶠ l : ℝ in Filter.atTop,
      C * Real.exp (α*l) < Real.exp (l/2) * Real.exp (-Real.sqrt (l * Real.log l)) := by
  let g : ℝ := (1/2-α)/2
  have hg : 0 < g := by dsimp [g]; linarith
  have hsmall := Real.isLittleO_log_id_atTop.bound (sq_pos_of_pos hg)
  filter_upwards [hsmall, Filter.eventually_gt_atTop (max 1 (Real.log C / g))] with l h hl
  have hl1 : 1 < l := (le_max_left _ _).trans_lt hl
  have hl0 : 0 < l := by linarith
  have hconst := (div_lt_iff₀ hg).mp ((le_max_right _ _).trans_lt hl)
  change ‖Real.log l‖ ≤ g^2 * ‖l‖ at h
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hl1.le),
    abs_of_pos hl0] at h
  have hs : Real.sqrt (l * Real.log l) ≤ g*l := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    nlinarith [mul_le_mul_of_nonneg_left h hl0.le]
  rw [← Real.exp_log hC, ← Real.exp_add, ← Real.exp_add, Real.exp_lt_exp]
  dsimp [g] at hs hconst
  nlinarith

/-- With T = log(log m), choose the convolution depth by flooring κT.
The ambient scale occurs only through log L ≤ exp(ωT). -/
theorem choose_depth_fixed {C η ω : ℝ} (hC : 1 ≤ C) (hη : 0 < η) (hω : 0 ≤ ω) (hw : ω < 1/2) :
    ∃ κ : ℝ, 0 < κ ∧ κ = (1/2-ω)/2 ∧ ∀ᶠ T : ℝ in Filter.atTop, ∀ L : ℝ, 1 ≤ L →
      Real.log L ≤ Real.exp (ω*T) →
      let J := ⌊κ*T⌋₊
      let A := η * Real.exp (T/2) * Real.sqrt T
      let v := (4*η/κ) * Real.exp (T/2) / Real.sqrt T
      0 < J ∧ Real.log L + ((2^J : ℕ) : ℝ) * (Real.log C + 2 * Real.log L) ≤ A ∧
        2*A ≤ (J : ℝ)*v := by
  let κ : ℝ := (1/2-ω)/2
  have hk : 0 < κ := by dsimp [κ]; linarith
  have heq : κ+ω+κ = 1/2 := by dsimp [κ]; ring
  refine ⟨κ,hk,rfl,?_⟩
  let M := Real.log C + 3
  have hlogC := Real.log_nonneg hC
  have hM : 0 < M := by dsimp [M]; linarith
  filter_upwards [Filter.eventually_ge_atTop (max 1 (max (2/κ) (Real.log (M/η)/κ)))]
    with T hT L hL hlog
  dsimp only
  have hT1 := (le_max_left _ _).trans hT
  have hT2 := (le_max_left _ _).trans ((le_max_right _ _).trans hT)
  have hT3 := (le_max_right _ _).trans ((le_max_right _ _).trans hT)
  have hTk : 2 ≤ κ*T := by simpa [mul_comm] using (div_le_iff₀ hk).mp hT2
  have hfloor := Nat.lt_floor_add_one (κ*T)
  let J := ⌊κ*T⌋₊
  have hlo : κ*T/2 ≤ (J:ℝ) := by dsimp [J]; linarith
  have hhi : (J:ℝ) ≤ κ*T := Nat.floor_le (by linarith)
  have hJ : 0 < J := by exact_mod_cast (show (0:ℝ) < J by linarith)
  have h2 : ((2^J : ℕ):ℝ) ≤ Real.exp (κ*T) := by
    push_cast
    rw [← Real.exp_log (by norm_num : (0:ℝ)<2), ← Real.exp_nat_mul, Real.exp_le_exp]
    exact (mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])).trans hhi
  have hTpos : 0 ≤ T := by linarith
  have hu : 1 ≤ Real.exp (ω*T) := Real.one_le_exp (mul_nonneg hω hTpos)
  have hv : 1 ≤ Real.exp (κ*T) := Real.one_le_exp (by linarith)
  have hlog0 : 0 ≤ Real.log L := Real.log_nonneg hL
  have hcoeff : Real.log C + 2*Real.log L ≤ (Real.log C+2)*Real.exp (ω*T) := by
    nlinarith [mul_nonneg hlogC (sub_nonneg.mpr hu)]
  have hmajor : Real.log L + ((2^J : ℕ):ℝ) * (Real.log C + 2*Real.log L) ≤
      M * Real.exp ((κ+ω)*T) := by
    have hmul := mul_le_mul h2 hcoeff (by positivity) (Real.exp_pos _).le
    have hab := mul_le_mul_of_nonneg_right hv (Real.exp_pos (ω*T)).le
    rw [add_mul κ ω, Real.exp_add]
    dsimp [M]
    nlinarith
  have hfactor : M ≤ η * Real.exp (κ*T) := by
    have hkT := (div_le_iff₀ hk).mp hT3
    rw [mul_comm T κ] at hkT
    have := Real.exp_le_exp.mpr hkT
    rw [Real.exp_log (div_pos hM hη)] at this
    simpa [mul_comm] using (div_le_iff₀ hη).mp this
  have hhalf : Real.exp (κ*T)*Real.exp ((κ+ω)*T) = Real.exp (T/2) := by
    rw [← Real.exp_add]
    congr 1
    nlinarith [congrArg (fun x : ℝ => x*T) heq]
  have hs := Real.one_le_sqrt.mpr hT1
  have hspos : 0 < Real.sqrt T := by linarith
  refine ⟨hJ, hmajor.trans ?_, ?_⟩
  · calc
      M * Real.exp ((κ+ω)*T) ≤ (η * Real.exp (κ*T))*Real.exp ((κ+ω)*T) := by gcongr
      _ = η * Real.exp (T/2) := by rw [mul_assoc,hhalf]
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hs
  · rw [← mul_div_assoc, le_div_iff₀ hspos]
    have hsquare := Real.mul_self_sqrt hTpos
    calc
      2*(η*Real.exp (T/2)*Real.sqrt T)*Real.sqrt T = 2*η*Real.exp (T/2)*T := by
        linear_combination (2*η*Real.exp (T/2))*hsquare
      _ = (κ*T/2)*(4*η/κ*Real.exp (T/2)) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hlo (by positivity)

theorem choose_depth {C η ω : ℝ} (hC : 1 ≤ C) (hη : 0 < η) (hω : 0 ≤ ω) (hw : ω < 1/2) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ T : ℝ in Filter.atTop, ∀ L : ℝ, 1 ≤ L →
      Real.log L ≤ Real.exp (ω*T) →
      let J := ⌊κ*T⌋₊
      let A := η * Real.exp (T/2) * Real.sqrt T
      let v := (4*η/κ) * Real.exp (T/2) / Real.sqrt T
      0 < J ∧ Real.log L + ((2^J : ℕ) : ℝ) * (Real.log C + 2 * Real.log L) ≤ A ∧
        2*A ≤ (J : ℝ)*v := by
  obtain ⟨κ,hκ,_,h⟩ := choose_depth_fixed hC hη hω hw
  exact ⟨κ,hκ,h⟩

/-- The scale restriction in the frozen statement implies the log budget
used in choose_depth, with ω = 1/(2+δ). -/
lemma location_budget {L lam δ : ℝ} (hL : 1 ≤ L) (hδ : 0 < δ)
    (hsize : (1+Real.log L)^(2+δ) ≤ lam) :
    Real.log L ≤ Real.exp (1/(2+δ)*Real.log lam) := by
  have hH : 0 < 1+Real.log L := by linarith [Real.log_nonneg hL]
  have h := Real.log_le_log (Real.rpow_pos_of_pos hH _) hsize
  rw [Real.log_rpow hH] at h
  have hd : 0 < 2 + δ := by linarith
  have hb : Real.log (1+Real.log L) ≤ Real.log lam / (2+δ) := by
    apply (le_div_iff₀ hd).mpr
    linarith
  have hx := Real.exp_le_exp.mpr hb
  rw [Real.exp_log hH] at hx
  rw [one_div, ← div_eq_inv_mul]
  linarith

/-- The exact type of the published input KcDeviationMomentInequality. -/
def DeskMoments : Prop := by
  classical
  exact
    ∃ C : ℝ, 1 ≤ C ∧ ∀ N : ℝ, 3 ≤ N → ∀ (a d : ℤ) (m : ℕ), d ≠ 0 → 2 ≤ m → (∀ k : ℕ, k ∈ Finset.range m → N ≤ ((a + d * (k : ℤ) : ℤ) : ℝ) ∧ ((a + d * (k : ℤ) : ℤ) : ℝ) ≤ 2 * N) → ∀ B : Finset ℤ, B.Nonempty → (∀ n ∈ B, ∃ k : ℕ, k ∈ Finset.range m ∧ n = a + d * (k : ℤ) ∧ Even n ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ (p : ℤ) + (q : ℤ) = n) → ∀ j : ℕ, 1 ≤ j → (∑ f ∈ Fintype.piFinset (fun _ : Fin j => B), ∑ g ∈ Fintype.piFinset (fun _ : Fin j => B), if (∑ i : Fin j, f i) = (∑ i : Fin j, g i) then (1 : ℝ) else 0) ≥ (B.card : ℝ) ^ (2 * j) / (Real.sqrt (m : ℝ) * Real.log (3 * N) * (C * (Real.log (3 * N)) ^ 2) ^ j)

/-- Specialization to all genuine Goldbach exceptions in any interval, including
the short intervals of the frozen statement. This is the analytic endpoint of the
argument, before converting slow collision growth into a dense subprogression. -/
theorem local_collision_obstruction_fixed (desk : DeskMoments) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∃ κ : ℝ, 0 < κ ∧ κ = (1/2-1/(2+δ))/2 ∧ ∀ᶠ T : ℝ in Filter.atTop, ∀ (X : ℝ) (a : ℤ) (m : ℕ) (B : Finset ℤ),
      3 ≤ X → 2 ≤ m →
      T = Real.log (Real.log m) →
      (1 + Real.log (Real.log (3*X))) ^ (2+δ) ≤ Real.log m →
      (∀ k ∈ range m, X ≤ ((a+(k:ℤ):ℤ):ℝ) ∧ ((a+(k:ℤ):ℤ):ℝ) ≤ 2*X) →
      B.Nonempty →
      (∀ n ∈ B, ∃ k ∈ range m, n = a+(k:ℤ) ∧ Even n ∧
        ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p:ℤ)+(q:ℤ)=n) →
      Real.sqrt m * Real.exp (-(η * Real.exp (T/2) * Real.sqrt T)) ≤ B.card →
      ∃ i < ⌊κ*T⌋₊, collision B (2^i) ≤
        Real.exp ((4*η/κ)*Real.exp (T/2)/Real.sqrt T) * collision B (2^(i+1)) ∧
        Real.exp (-2*(η*Real.exp (T/2)*Real.sqrt T)) ≤ (B.card:ℝ)*collision B (2^i) ∧
        (B.card:ℝ)*collision B (2^i) ≤ 1 := by
  obtain ⟨C,hC,hmom⟩ := desk
  have hw : 1 / (2+δ) < (1/2:ℝ) := by
    apply (div_lt_iff₀ (by linarith)).mpr
    linarith
  obtain ⟨κ,hκ,heq,hdep⟩ := choose_depth_fixed hC hη (by positivity : 0 ≤ 1/(2+δ)) hw
  refine ⟨κ,hκ,heq,?_⟩
  filter_upwards [hdep] with T hdep X a m B hX hm hT hsize hI hB hbad hlarge
  let L := Real.log (3*X)
  have hL : 1 ≤ L := by
    change 1 ≤ Real.log (3*X)
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hloc := location_budget hL hδ hsize
  rw [← hT] at hloc
  obtain ⟨hJ,hcost,hspan⟩ := hdep L hL hloc
  have hmoment := hmom X hX a 1 m (by decide) hm (by simpa using hI) B hB
    (by simpa using hbad) (2^⌊κ*T⌋₊) (Nat.one_le_pow _ _ (by decide))
  have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hL' : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hC' : 0 < C := lt_of_lt_of_le zero_lt_one hC
  obtain ⟨i,hi,hslow⟩ := slow_collision_scale hB hJ hm' hL' hC' (Real.exp_pos _) hmoment
    (endpoint_budget hm' hL' hC' hlarge hcost hspan)
  have hj : 1 ≤ 2^i := Nat.one_le_pow _ _ (by decide)
  refine ⟨i,hi,hslow,?_,mass_upper hB hj⟩
  let j : ℕ := 2^i
  have hmoment' := hmom X hX a 1 m (by decide) hm (by simpa using hI) B hB
    (by simpa using hbad) j hj
  let D := Real.sqrt m * L * (C * L^2)^j
  have hD : 0 < D := by dsimp [D]; positivity
  have hb : (0:ℝ) < B.card := by exact_mod_cast hB.card_pos
  have hp : 1/D ≤ collision B j := by
    rw [collision, le_div_iff₀ (pow_pos hb _)]
    simpa [D,L,div_eq_mul_inv,mul_comm] using hmoment'
  refine mass_lower hb.le hD hlarge ?_ hp
  have hjmax : (j:ℝ) ≤ ((2^⌊κ*T⌋₊ : ℕ):ℝ) := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) hi.le
  have hcl : 0 ≤ Real.log C + 2*Real.log L := by
    linarith [Real.log_nonneg hC, Real.log_nonneg hL]
  have hlog : Real.log (L*(C*L^2)^j) ≤ η*Real.exp (T/2)*Real.sqrt T := by
    rw [Real.log_mul hL'.ne' (by positivity), Real.log_pow, Real.log_mul hC'.ne' (by positivity), Real.log_pow]
    push_cast
    linarith [mul_le_mul_of_nonneg_right hjmax hcl]
  have hh := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log (by positivity)] at hh
  change Real.sqrt m * L * (C * L ^ 2)^j ≤ _
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg _)

theorem local_collision_obstruction (desk : DeskMoments) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ T : ℝ in Filter.atTop, ∀ (X : ℝ) (a : ℤ) (m : ℕ) (B : Finset ℤ),
      3 ≤ X → 2 ≤ m →
      T = Real.log (Real.log m) →
      (1 + Real.log (Real.log (3*X))) ^ (2+δ) ≤ Real.log m →
      (∀ k ∈ range m, X ≤ ((a+(k:ℤ):ℤ):ℝ) ∧ ((a+(k:ℤ):ℤ):ℝ) ≤ 2*X) →
      B.Nonempty →
      (∀ n ∈ B, ∃ k ∈ range m, n = a+(k:ℤ) ∧ Even n ∧
        ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p:ℤ)+(q:ℤ)=n) →
      Real.sqrt m * Real.exp (-(η * Real.exp (T/2) * Real.sqrt T)) ≤ B.card →
      ∃ i < ⌊κ*T⌋₊, collision B (2^i) ≤
        Real.exp ((4*η/κ)*Real.exp (T/2)/Real.sqrt T) * collision B (2^(i+1)) ∧
        Real.exp (-2*(η*Real.exp (T/2)*Real.sqrt T)) ≤ (B.card:ℝ)*collision B (2^i) ∧
        (B.card:ℝ)*collision B (2^i) ≤ 1 := by
  obtain ⟨κ,hκ,_,h⟩ := local_collision_obstruction_fixed desk hδ hη
  exact ⟨κ,hκ,h⟩

/-- Direct coverage from the global 0.49 dyadic estimate for any interval
of length at least X^ρ with ρ > 0.98. The input b can be any smaller count. -/
theorem long_window {C ρ : ℝ} (hC : 0 < C) (hρ : 98/100 < ρ) :
    ∀ᶠ lam : ℝ in Filter.atTop, ∀ X m b : ℝ,
      0 < X → 0 < m → lam = Real.log m → X^ρ ≤ m →
      b ≤ C*X^(49/100:ℝ) →
      b < Real.sqrt m * Real.exp (-Real.sqrt (lam * Real.log lam)) := by
  have hp : 0 < ρ := by linarith
  let α : ℝ := (49/100)/ρ
  have ha : α < 1/2 := by
    dsimp [α]
    apply (div_lt_iff₀ hp).mpr
    linarith
  have hα : 0 ≤ α := by dsimp [α]; positivity
  filter_upwards [absorb_fixed_power ha hC] with lam h X m b hX hm hlam hlen hb
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos hX _) hlen
  rw [Real.log_rpow hX, ← hlam] at hlog
  have hαeq : α*ρ = 49/100 := by dsimp [α]; field_simp
  have hpow : X^(49/100:ℝ) ≤ Real.exp (α*lam) := by
    rw [Real.rpow_def_of_pos hX, Real.exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_left hlog hα, congrArg (fun t : ℝ => t*Real.log X) hαeq]
  have hs : Real.exp (lam/2) = Real.sqrt m := by
    rw [hlam, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hm]
    congr 1
    ring
  rw [hs] at h
  exact (hb.trans (mul_le_mul_of_nonneg_left hpow hC.le)).trans_lt h

open scoped Pointwise

/-- From a covered set of tuple sums to one ordinary progression with many
points of the original set B. All factors are explicit, including the loss for
projecting a non-proper convex progression. -/
theorem covered_sums_give_line {r} (C : ProgressionLine.Body r)
    (φ : ProgressionLine.Lat r →+ ℤ) (B S centers : Finset ℤ) (hB : B.Nonempty) (j : ℕ)
    (hQ : 2 ≤ (ProgressionLine.image C φ).card)
    (hcov : ∀ s ∈ S, ∃ c ∈ centers, s-c ∈ ProgressionLine.image C φ) :
    ∃ x h : ℤ, ∃ t : ℕ, h ≠ 0 ∧ 2 ≤ t ∧ (ProgressionLine.image C φ).card ≤ t^r ∧
      t * ((Fintype.piFinset (fun _ : Fin (j+1) => B)).filter
        (fun f => (∑ i, f i) ∈ S)).card ≤
        centers.card * B.card^j * (4^r * (ProgressionLine.image C φ).card) *
          (B ∩ ProgressionLine.line x h t).card := by
  classical
  let Q := ProgressionLine.image C φ
  let D := B-Q
  let hits (z : ℤ) := B.filter (fun b => b-z ∈ Q)
  have hQn : Q.Nonempty := card_pos.mp (by change 2 ≤ Q.card at hQ; omega)
  obtain ⟨b,hb⟩ := hB
  obtain ⟨q,hq⟩ := hQn
  obtain ⟨z,_,hz⟩ := exists_max_image D (fun z => (hits z).card) ⟨b-q,sub_mem_sub hb hq⟩
  have hmaximum (u : ℤ) : (hits u).card ≤ (hits z).card := by
    by_cases hn : (hits u).Nonempty
    · obtain ⟨a,ha⟩ := hn
      obtain ⟨ha,ha'⟩ := mem_filter.mp ha
      apply hz
      have hh := sub_mem_sub ha ha'
      simpa using hh
    · simp [Finset.not_nonempty_iff_eq_empty.mp hn]
  let tuples := Fintype.piFinset (fun _ : Fin (j+1) => B)
  let part (c : ℤ) := tuples.filter (fun f => (∑ i, f i)-c ∈ Q)
  have hone (c : ℤ) : (part c).card ≤ B.card^j*(hits z).card := by
    let W := Q.image (fun q => q+c)
    have hw (k : ℤ) : k ∈ W ↔ k-c ∈ Q := by
      constructor
      · rintro hk; obtain ⟨q,hq,rfl⟩ := mem_image.mp hk; simpa using hq
      · intro hk; exact mem_image.mpr ⟨k-c,hk,sub_add_cancel _ _⟩
    have hh := translation_overlap B W j (hits z).card (fun y => by
      have h := hmaximum (c-y)
      simpa only [hw,hits,sub_sub_eq_add_sub,add_comm y] using h)
    simpa only [part,tuples,hw] using hh
  have hn : (tuples.filter (fun f => (∑ i, f i) ∈ S)).card ≤ centers.card*B.card^j*(hits z).card := by
    have hsub : tuples.filter (fun f => (∑ i, f i) ∈ S) ⊆ centers.biUnion part := by
      intro f hf
      obtain ⟨ht,hf⟩ := mem_filter.mp hf
      obtain ⟨c,hc,hs⟩ := hcov _ hf
      exact mem_biUnion.mpr ⟨c,hc,mem_filter.mpr ⟨ht,hs⟩⟩
    calc
      _ ≤ _ := (card_le_card hsub).trans card_biUnion_le
      _ ≤ _ := sum_le_sum (fun c _ => hone c)
      _ = _ := by simp [mul_assoc]
  obtain ⟨x,h,t,hh,ht,hpow,hm⟩ := ProgressionLine.dense_line C φ B z hQ
  refine ⟨x,h,t,hh,ht,hpow,?_⟩
  have hh := Nat.mul_le_mul_left t hn
  have hh' := Nat.mul_le_mul_left (centers.card*B.card^j) hm
  dsimp [tuples,hits,Q] at hh
  nlinarith only [hh,hh']

/-- Frequency and sumset data suffice for a leg of the collision argument:
extract an ordinary progression and count its intersection with the original
set. No convex progression or cover is supplied as a hypothesis. -/
theorem bohr_sums_give_line {Γ : Type*} (θ : Γ → ℝ) (thin wide B S U : Finset ℤ)
    {ε d K D : ℝ} {n H : ℕ} (j : ℕ)
    (hε : 0 ≤ ε) (hthin : ∀ x, x ∈ thin ↔ BohrModel.Near θ ε x)
    (hwide : ∀ x, BohrModel.Near θ (1/8) x → x ∈ wide)
    (hd : 2 ≤ d) (hD : d ≤ D*Real.log (2*K)) (hg : d^(1/4:ℝ) ≤ (2:ℝ)^n)
    (hwidth : ((2:ℝ)^n + (⌈400*d⌉₊:ℝ)*(2:ℝ)^n)*ε ≤ 1/8)
    (hvol : (wide.card:ℝ) ≤ thin.card*(16*Real.exp (81*d*Real.log d)))
    (hQ : 2 ≤ thin.card) (hB : B.Nonempty) (hU : U.Nonempty)
    (hdiff : U-U ⊆ thin) (hcount : (S+U).card ≤ H*U.card) :
    ∃ (r : ℕ) (x h : ℤ) (t : ℕ), (r:ℝ) ≤ (400*D)*Real.log (2*K) ∧
      h ≠ 0 ∧ 2 ≤ t ∧ thin.card ≤ t^r ∧
      t * ((Fintype.piFinset (fun _ : Fin (j+1) => B)).filter
        (fun f => (∑ i, f i) ∈ S)).card ≤
        H * B.card^j * (4^r * thin.card) * (B ∩ ProgressionLine.line x h t).card := by
  classical
  obtain ⟨r,C,φ,hr,himage⟩ := BohrModel.build θ thin wide hε hthin hwide hd hD hg hwidth hvol
  have hcount' : ((S+U).card:ℝ) ≤ (H:ℝ)*U.card := by exact_mod_cast hcount
  obtain ⟨centers,_,hsize,hcover⟩ := Finset.ruzsa_covering_add hU hcount'
  have hsize' : centers.card ≤ H := by exact_mod_cast hsize
  have cover (y : ℤ) (hy : y ∈ S) : ∃ c ∈ centers, y-c ∈ ProgressionLine.image C φ := by
    obtain ⟨c,hc,q,hq,he⟩ := Finset.mem_add.mp (hcover hy)
    refine ⟨c,hc,?_⟩
    rw [himage,← he,add_sub_cancel_left]
    exact hdiff hq
  obtain ⟨x,h,t,hh,ht,hlen,hhit⟩ := covered_sums_give_line C φ B S centers hB j
    (by rwa [himage]) cover
  rw [himage] at hlen hhit
  exact ⟨r,x,h,t,hr,hh,ht,hlen,hhit.trans (by gcongr)⟩

/-- Convert the extraction inequality, after normalizing by the number of
tuples, to the density and volume bounds used in the short-interval argument.
Here p is the captured probability and L is the covering loss including 4^r. -/
theorem line_density_and_volume {b p t hits L q π A u v w : ℝ}
    (hb : 0 ≤ b) (ht : 0 < t) (hh : 0 ≤ hits) (hq : 0 ≤ q) (hπ : 0 < π)
    (hline : t*(b*p) ≤ L*q*hits) (hcard : hits ≤ t)
    (hmass : Real.exp (-u) ≤ p) (hcollision : Real.exp (-2*A) ≤ b*π)
    (hloss : L ≤ Real.exp v) (hvolume : q*π ≤ Real.exp w) :
    t*Real.exp (-2*A-u-v-w) ≤ hits ∧ b ≤ Real.exp (u+v)*q := by
  have hbase : t*(b*Real.exp (-u)) ≤ Real.exp v*q*hits :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmass hb) ht.le).trans
      (hline.trans (by gcongr))
  constructor
  · have hdens : t*Real.exp (-u)*Real.exp (-2*A) ≤ Real.exp v*hits*Real.exp w := calc
      _ ≤ t*Real.exp (-u)*(b*π) := by gcongr
      _ = (t*(b*Real.exp (-u)))*π := by ring
      _ ≤ (Real.exp v*q*hits)*π := by gcongr
      _ = Real.exp v*hits*(q*π) := by ring
      _ ≤ _ := by gcongr
    have he := mul_le_mul_of_nonneg_right hdens (Real.exp_pos (-v-w)).le
    calc
      _ = t*Real.exp (-u)*Real.exp (-2*A)*Real.exp (-v-w) := by
        rw [show -2*A-u-v-w = -u + (-2*A) + (-v-w) by ring, Real.exp_add, Real.exp_add]; ring
      _ ≤ _ := he
      _ = hits := by
        rw [show Real.exp v*hits*Real.exp w*Real.exp (-v-w) =
          hits*(Real.exp v*Real.exp w*Real.exp (-v-w)) by ring,← Real.exp_add,← Real.exp_add]
        ring_nf
        simp
  · have hx : t*(b*Real.exp (-u)) ≤ t*(Real.exp v*q) :=
      hbase.trans (by rw [mul_comm t]; gcongr)
    have he := mul_le_mul_of_nonneg_right ((mul_le_mul_iff_right₀ ht).mp hx) (Real.exp_pos u).le
    calc
      _ = b*Real.exp (-u)*Real.exp u := by rw [mul_assoc,← Real.exp_add]; simp
      _ ≤ _ := he
      _ = Real.exp (u+v)*q := by rw [Real.exp_add]; ring

namespace TupleLaw

abbrev tuples (B : Finset ℤ) (j : ℕ) := Fintype.piFinset (fun _ : Fin j => B)
def value {j : ℕ} (x : Fin j → ℤ) := ∑ i, x i
def sums (B : Finset ℤ) (j : ℕ) := (tuples B j).image value
noncomputable def count (B : Finset ℤ) (j : ℕ) (a : ℤ) : ℝ :=
  ((tuples B j).filter (fun x => value x = a)).card
noncomputable def mass (B : Finset ℤ) (j : ℕ) (a : ℤ) := count B j a / (B.card : ℝ)^j

private lemma group_sum (B : Finset ℤ) (j : ℕ) (F : Finset ℤ)
    (hF : ∀ x ∈ tuples B j, value x ∈ F) (w : ℤ → ℝ) :
    ∑ x ∈ tuples B j, w (value x) = ∑ a ∈ F, count B j a*w a := by
  rw [← sum_fiberwise_of_maps_to hF]
  apply sum_congr rfl
  intro a _
  calc
    _ = ∑ _x ∈ (tuples B j).filter (fun x => value x = a), w a :=
      sum_congr rfl fun x hx => congrArg w (mem_filter.mp hx).2
    _ = _ := by simp [count]

private lemma append_mem (B : Finset ℤ) {j : ℕ} (p : (Fin j → ℤ) × (Fin j → ℤ)) :
    p ∈ (tuples B j) ×ˢ (tuples B j) ↔ Fin.append p.1 p.2 ∈ tuples B (j+j) := by
  simp only [tuples,mem_product,Fintype.mem_piFinset]
  constructor
  · rintro ⟨ha,hb⟩ i
    exact Fin.addCases (fun k => by simpa only [Fin.append_left] using ha k) (fun k => by simpa only [Fin.append_right] using hb k) i
  · intro h
    exact ⟨fun i => by simpa only [Fin.append_left] using h (i.castAdd j), fun i => by simpa only [Fin.append_right] using h (Fin.natAdd j i)⟩

private lemma append_value {j : ℕ} (a b : Fin j → ℤ) :
    value (Fin.append a b) = value a+value b := by
  unfold value
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]

private lemma sumset_maps (B : Finset ℤ) (j : ℕ) (x : Fin (j+j) → ℤ)
    (hx : x ∈ tuples B (j+j)) : value x ∈ sums B j + sums B j := by
  obtain ⟨p,rfl⟩ := (Fin.appendEquiv (α := ℤ) j j).surjective x
  obtain ⟨ha,hb⟩ := mem_product.mp ((append_mem B p).mpr hx)
  exact append_value p.1 p.2 ▸ add_mem_add (mem_image_of_mem _ ha) (mem_image_of_mem _ hb)

set_option maxHeartbeats 650000 in
private lemma count_double (B : Finset ℤ) (j : ℕ) (s : ℤ) :
    TrimEnergy.pairs (sums B j) (count B j) (count B j) s = count B (j+j) s := by
  let T := tuples B j
  let F := sums B j
  have hF (x) (hx : x ∈ T) : value x ∈ F := mem_image_of_mem _ hx
  have hgroup (a : ℤ) :
      ∑ y ∈ T, (if a+value y=s then (1:ℝ) else 0) =
        ∑ b ∈ F, (if a+b=s then count B j b else 0) := by
    simpa [mul_ite] using group_sum B j F hF (fun b => if a+b=s then 1 else 0)
  calc
    _ = ∑ a ∈ F, count B j a*(∑ y ∈ T, if a+value y=s then (1:ℝ) else 0) := by
      unfold TrimEnergy.pairs
      simp_rw [hgroup,mul_sum,mul_ite,mul_zero]
      rfl
    _ = ∑ x ∈ T, ∑ y ∈ T, if value x+value y=s then (1:ℝ) else 0 :=
      (group_sum B j F hF (fun a => ∑ y ∈ T, if a+value y=s then 1 else 0)).symm
    _ = ∑ p ∈ T ×ˢ T, if value p.1+value p.2=s then (1:ℝ) else 0 :=
      (Finset.sum_product T T (fun p => if value p.1+value p.2=s then (1:ℝ) else 0)).symm
    _ = ∑ x ∈ tuples B (j+j), if value x=s then (1:ℝ) else 0 := by
      apply sum_equiv (Fin.appendEquiv j j) (append_mem B)
      intro p _
      change (if value p.1+value p.2=s then (1:ℝ) else 0) =
        (if value (Fin.append p.1 p.2)=s then 1 else 0)
      rw [append_value]
    _ = _ := sum_boole _ _

lemma mass_total (B : Finset ℤ) (hB : B.Nonempty) (j : ℕ) :
    ∑ a ∈ sums B j, mass B j a = 1 := by
  have hg := group_sum B j (sums B j) (fun x hx => mem_image_of_mem _ hx) (fun _ => 1)
  simp [tuples] at hg
  simp only [mass,← sum_div,← hg]
  have hb : (B.card:ℝ) ≠ 0 := by exact_mod_cast hB.card_pos.ne'
  simp [hb]

lemma mass_sq (B : Finset ℤ) (j : ℕ) (F : Finset ℤ)
    (hF : ∀ x ∈ tuples B j, value x ∈ F) :
    ∑ a ∈ F, (mass B j a)^2 = collision B j := by
  have hg := group_sum B j F hF (count B j)
  have hh (x : Fin j → ℤ) : (∑ y ∈ tuples B j, if value x=value y then (1:ℝ) else 0)
      = count B j (value x) := by rw [sum_boole]; unfold count; congr 2; ext y; simp [eq_comm]
  unfold collision
  change _ = (∑ x ∈ tuples B j, ∑ y ∈ tuples B j, if value x=value y then (1:ℝ) else 0) / _
  simp_rw [hh]
  rw [hg]
  simp only [mass,div_pow,← sum_div,← pow_mul]
  rw [Nat.mul_comm j 2]
  simp only [sq]

lemma pair_mass (B : Finset ℤ) (j : ℕ) (s : ℤ) :
    TrimEnergy.pairs (sums B j) (mass B j) (mass B j) s = mass B (j+j) s := by
  rw [mass,← count_double,pow_add]
  unfold TrimEnergy.pairs
  simp only [mass,div_mul_div_comm, Finset.sum_div]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by split_ifs <;> simp

lemma pairs_sq (B : Finset ℤ) (j : ℕ) :
    ∑ s ∈ sums B j+sums B j, (TrimEnergy.pairs (sums B j) (mass B j) (mass B j) s)^2 =
      collision B (j+j) := by
  simp_rw [pair_mass]
  exact mass_sq B _ _ (sumset_maps B j)

lemma collision_pos (B : Finset ℤ) (hB : B.Nonempty) (j : ℕ) : 0 < collision B j := by
  let F := sums B j
  have hnorm := mass_sq B j F (fun x hx => mem_image_of_mem _ hx)
  have hm := mass_total B hB j
  have hn a (_ : a ∈ F) : 0 ≤ mass B j a := by unfold mass count; positivity
  rw [← hnorm]
  apply Finset.sum_pos'
  · exact fun a _ => sq_nonneg _
  · by_contra! hz
    have he : ∑ a ∈ F, mass B j a = 0 := sum_eq_zero (fun a ha => by
      have h := hz a ha; nlinarith [hn a ha, sq_nonneg (mass B j a)])
    change ∑ a ∈ F, mass B j a = 1 at hm
    linarith

/-- The input collision probabilities use the original ordered tuples from B;
the output energy is Mathlib's count of additive quadruples in a middle layer. -/
theorem slow_collision_gives_energy (B : Finset ℤ) (hB : B.Nonempty) (j : ℕ)
    {K : ℝ} (hK : 1 ≤ K) (hslow : collision B j ≤ K * collision B (j+j)) :
    let π := collision B j
    let U := (sums B j).filter (fun a => π/(64*K) ≤ mass B j a ∧ mass B j a ≤ 64*K*π)
    U.Nonempty ∧ U.card*(π/(64*K)) ≤ 1 ∧
      (7/8:ℝ)*(π/K) ≤ (64*K*π)^4*(U.addEnergy U : ℝ) ∧
      (U.card:ℝ)^3 ≤ (2:ℝ)^43*K^8*(U.addEnergy U : ℝ) := by
  let F := sums B j
  have hnorm := mass_sq B j F (fun x hx => mem_image_of_mem _ hx)
  have hm := mass_total B hB j
  have hn a (_ : a ∈ F) : 0 ≤ mass B j a := by unfold mass count; positivity
  have hp := collision_pos B hB j
  apply TrimEnergy.middle_energy F _ hn hm hp hK hnorm
  rw [pairs_sq]
  exact (div_le_iff₀ (by linarith : 0 < K)).mpr (by linarith)
/-- The small-doubling set has substantial mass for the actual convolution
law of the j-term sums of B. The same S satisfies all five inequalities. -/
def Heavy (B : Finset ℤ) (j : ℕ) (K : ℝ) : Prop :=
  ∃ S ⊆ sums B j, S.Nonempty ∧
    (∀ a ∈ S, collision B j/(64*K) ≤ mass B j a) ∧
    1 ≤ (2:ℝ)^120*K^15*(collision B j*S.card) ∧ collision B j*S.card ≤ 64*K ∧
    1 ≤ (2:ℝ)^126*K^16*(∑ a ∈ S, mass B j a) ∧
    ((S+S).card:ℝ) ≤ (2:ℝ)^1030*K^160*S.card

theorem heavy_of_slow (B : Finset ℤ) (hB : B.Nonempty) (j : ℕ) {K : ℝ} (hK : 1 ≤ K)
    (hslow : collision B j ≤ K * collision B (j+j)) : Heavy B j K :=
  TrimEnergy.heavy_subset _ _ (collision_pos B hB j) hK
    (slow_collision_gives_energy B hB j hK hslow)

end TupleLaw

/-- At the scale supplied by the local moment bound, the convolution of the
actual exceptional integers charges a set with polynomial doubling. -/
theorem local_heavy_subset_fixed (desk : DeskMoments) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∃ κ : ℝ, 0 < κ ∧ κ = (1/2-1/(2+δ))/2 ∧ ∀ᶠ T : ℝ in Filter.atTop, ∀ (X : ℝ) (a : ℤ) (m : ℕ) (B : Finset ℤ),
      3 ≤ X → 2 ≤ m →
      T = Real.log (Real.log m) →
      (1 + Real.log (Real.log (3*X))) ^ (2+δ) ≤ Real.log m →
      (∀ k ∈ range m, X ≤ ((a+(k:ℤ):ℤ):ℝ) ∧ ((a+(k:ℤ):ℤ):ℝ) ≤ 2*X) →
      B.Nonempty →
      (∀ n ∈ B, ∃ k ∈ range m, n = a+(k:ℤ) ∧ Even n ∧
        ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p:ℤ)+(q:ℤ)=n) →
      Real.sqrt m * Real.exp (-(η * Real.exp (T/2) * Real.sqrt T)) ≤ B.card →
      ∃ i < ⌊κ*T⌋₊, collision B (2^i) ≤
        Real.exp ((4*η/κ)*Real.exp (T/2)/Real.sqrt T) * collision B (2^(i+1)) ∧
        Real.exp (-2*(η*Real.exp (T/2)*Real.sqrt T)) ≤ (B.card:ℝ)*collision B (2^i) ∧
        (B.card:ℝ)*collision B (2^i) ≤ 1 ∧
        TupleLaw.Heavy B (2^i) (Real.exp ((4*η/κ)*Real.exp (T/2)/Real.sqrt T)) := by
  obtain ⟨κ,hκ,heq,hscale⟩ := local_collision_obstruction_fixed desk hδ hη
  refine ⟨κ,hκ,heq,?_⟩
  filter_upwards [hscale] with T hT
  intro X a m B hX hm hlog hlen hwin hB hexc hmany
  obtain ⟨i,hi,hslow,hl,hu⟩ := hT X a m B hX hm hlog hlen hwin hB hexc hmany
  refine ⟨i,hi,hslow,hl,hu,TupleLaw.heavy_of_slow B hB _ ?_ ?_⟩
  · apply Real.one_le_exp
    positivity
  · simpa only [pow_succ, Nat.mul_two] using hslow

theorem local_heavy_subset (desk : DeskMoments) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ T : ℝ in Filter.atTop, ∀ (X : ℝ) (a : ℤ) (m : ℕ) (B : Finset ℤ),
      3 ≤ X → 2 ≤ m →
      T = Real.log (Real.log m) →
      (1 + Real.log (Real.log (3*X))) ^ (2+δ) ≤ Real.log m →
      (∀ k ∈ range m, X ≤ ((a+(k:ℤ):ℤ):ℝ) ∧ ((a+(k:ℤ):ℤ):ℝ) ≤ 2*X) →
      B.Nonempty →
      (∀ n ∈ B, ∃ k ∈ range m, n = a+(k:ℤ) ∧ Even n ∧
        ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p:ℤ)+(q:ℤ)=n) →
      Real.sqrt m * Real.exp (-(η * Real.exp (T/2) * Real.sqrt T)) ≤ B.card →
      ∃ i < ⌊κ*T⌋₊, collision B (2^i) ≤
        Real.exp ((4*η/κ)*Real.exp (T/2)/Real.sqrt T) * collision B (2^(i+1)) ∧
        Real.exp (-2*(η*Real.exp (T/2)*Real.sqrt T)) ≤ (B.card:ℝ)*collision B (2^i) ∧
        (B.card:ℝ)*collision B (2^i) ≤ 1 ∧
        TupleLaw.Heavy B (2^i) (Real.exp ((4*η/κ)*Real.exp (T/2)/Real.sqrt T)) := by
  obtain ⟨κ,hκ,_,h⟩ := local_heavy_subset_fixed desk hδ hη
  exact ⟨κ,hκ,h⟩

private theorem lattice_cover_gives_line (A B : Finset ℤ) (hB : B.Nonempty) (j : ℕ)
    {r : ℕ} (C : ProgressionLine.Body r) (φ : RankPacking.Lattice r →+ ℤ)
    (T : Finset ℤ) {F V : ℝ} (hT : (T.card:ℝ) ≤ F)
    (hQ : ((ProgressionLine.image C φ).card:ℝ) ≤ V) (hcov : A ⊆ T+ProgressionLine.image C φ) :
    (A.card:ℝ) ≤ F ∨ ∃ (x h : ℤ) (t : ℕ), h ≠ 0 ∧ 2 ≤ t ∧ (A.card:ℝ) ≤ F*(t:ℝ)^r ∧
      (t:ℝ)*B.card*(∑ a ∈ A, TupleLaw.mass B (j+1) a) ≤
        (F*(4^r*V))*(B ∩ ProgressionLine.line x h t).card := by
  classical
  let Q := ProgressionLine.image C φ
  have hcnt : A.card ≤ T.card*Q.card := (card_le_card hcov).trans card_add_le
  have hT' : 0 ≤ F := (Nat.cast_nonneg _).trans hT
  by_cases htwo : 2 ≤ Q.card
  · right
    have cov (a) (ha : a ∈ A) : ∃ c ∈ T, a-c ∈ Q := by
      obtain ⟨c,hc,q,hq,rfl⟩ := mem_add.mp (hcov ha)
      exact ⟨c,hc,by simpa using hq⟩
    obtain ⟨x,h,t,hh,ht,hpow,hnum⟩ := covered_sums_give_line C φ B A T hB j htwo cov
    have hsize : (A.card:ℝ) ≤ T.card*(t:ℝ)^r := by exact_mod_cast hcnt.trans (Nat.mul_le_mul_left T.card hpow)
    refine ⟨x,h,t,hh,ht,hsize.trans (by gcongr),?_⟩
    let N := ((TupleLaw.tuples B (j+1)).filter (fun f => TupleLaw.value f ∈ A)).card
    have hweight : (∑ a ∈ A, TupleLaw.mass B (j+1) a) = N/(B.card:ℝ)^(j+1) := by
      simp only [TupleLaw.mass,← sum_div]
      congr 1
      unfold TupleLaw.count
      dsimp only [N]
      exact_mod_cast sum_card_fiberwise_eq_card_filter (TupleLaw.tuples B (j+1)) A TupleLaw.value
    have hb : (0:ℝ) < B.card := by exact_mod_cast hB.card_pos
    have hreal : (t:ℝ)*N ≤ T.card*(B.card:ℝ)^j*(4^r*Q.card)*(B ∩ ProgressionLine.line x h t).card := by
      exact_mod_cast hnum
    calc
      _ = (t*N)/(B.card:ℝ)^j := by rw [hweight,pow_succ]; field_simp
      _ ≤ T.card*(4^r*Q.card)*(B ∩ ProgressionLine.line x h t).card := by
        apply (div_le_iff₀ (pow_pos hb j)).mpr
        linarith only [hreal]
      _ ≤ _ := by gcongr
  · left
    have hone : Q.card ≤ 1 := by omega
    exact (show (A.card:ℝ) ≤ T.card by exact_mod_cast hcnt.trans ((Nat.mul_le_mul_left _ hone).trans_eq (Nat.mul_one _))).trans hT

/-- From entropy growth on a set of sums to either a small set of sums or an
ordinary progression with a quantitative density of the original B. -/
theorem entropy_gives_line (A B : Finset ℤ) (hA : A.Nonempty) (hB : B.Nonempty)
    (X : Spectrum.Law) (hX : Spectrum.total X = 1) (hs : Spectrum.atoms X ⊆ A) (j : ℕ)
    {ε τ L d K D : ℝ} {l m n : ℕ} (hl : 0 < l)
    (hdouble : ((A+A).card:ℝ) ≤ K*A.card)
    (hlow : Real.log A.card-L ≤ Spectrum.entropy X)
    (hshort : Spectrum.entropy (X^(l+1))-Spectrum.entropy X ≤ l/32)
    (hlong : Spectrum.entropy (X^(l*m)*Spectrum.uniform (-A)) ≤ Real.log A.card+τ)
    (hε : 0 ≤ ε) (hcut : τ+Real.log 2 ≤ 2*m*ε^2)
    (hd : 2 ≤ d) (hD : d ≤ D*Real.log (2*K)) (hg : d^(1/4:ℝ) ≤ (2:ℝ)^n)
    (hwidth : ((2:ℝ)^n + (⌈400*d⌉₊:ℝ)*(2:ℝ)^n)*ε ≤ 1/8)
    (hbudget : τ+2*L ≤ 81*d*Real.log d) :
    (A.card:ℝ) ≤ 4*K*Real.exp (2*L) ∨
    ∃ (r : ℕ) (x h : ℤ) (t : ℕ), (r:ℝ) ≤ 400*D*Real.log (2*K) ∧
      h ≠ 0 ∧ 2 ≤ t ∧ (A.card:ℝ) ≤ 4*K*Real.exp (2*L)*(t:ℝ)^r ∧
      (t:ℝ)*B.card*(∑ a ∈ A, TupleLaw.mass B (j+1) a) ≤
        (4*K*Real.exp (2*L))*(4^r*(4*A.card*Real.exp τ))*(B ∩ ProgressionLine.line x h t).card := by
  classical
  obtain ⟨r,C,φ,T,hr,_,hT,hQ,hcov⟩ := Spectrum.cover_from_growth A hA X hX hs hl hdouble hlow
    hshort hlong hε hcut hd hD hg hwidth hbudget
  rcases lattice_cover_gives_line A B hB j C φ T hT hQ hcov with h | ⟨x,h,t,hh,ht,hsize,hcount⟩
  · exact Or.inl h
  · exact Or.inr ⟨r,x,h,t,hr,hh,ht,hsize,hcount⟩

/-- Effective cases from a collision plateau. The first bounds the
original set; the second gives both length and density on the same line. -/
theorem collision_plateau_line (B : Finset ℤ) (hB : B.Nonempty) (j : ℕ)
    {K β : ℝ} (hK : 1 ≤ K) (hβ : β ≤ (B.card:ℝ)*collision B (j+1))
    (hupper : (B.card:ℝ)*collision B (j+1) ≤ 1)
    (hheavy : TupleLaw.Heavy B (j+1) K) :
    let k := (2:ℝ)^1030*K^160
    ∃ d : ℝ, 1 ≤ d ∧ d ≤ 10^44*Real.log (2*k) ∧
    let F := 4*k*Real.exp (60*d*Real.log d)
    let C := (2:ℝ)^120*K^15*F
    (B.card:ℝ) ≤ C ∨ ∃ (r : ℕ) (x h : ℤ) (t : ℕ),
      (r:ℝ) ≤ 400*10^44*Real.log (2*k) ∧ h ≠ 0 ∧ 2 ≤ t ∧
      (B.card:ℝ) ≤ C*(t:ℝ)^r ∧
      (t:ℝ)*β ≤ ((2:ℝ)^126*K^16*F*4^r*(256*K*Real.exp (21*d*Real.log d)))*
        (B ∩ ProgressionLine.line x h t).card := by
  classical
  let k := (2:ℝ)^1030*K^160
  have hk : 1 ≤ k := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) (one_le_pow₀ hK)
  obtain ⟨S,_,hS,_,hvol,hcap,hmass,hdbl⟩ := hheavy
  obtain ⟨d,hd,hdk,r,body,φ,T,hr,_,hT,hQ,hcov⟩ := Spectrum.concrete_cover S hS hk hdbl
  refine ⟨d,hd,hdk,?_⟩
  let F := 4*k*Real.exp (60*d*Real.log d)
  let c := (2:ℝ)^120*K^15
  let v := (2:ℝ)^126*K^16
  let π := collision B (j+1)
  have hp : 0 ≤ π := (TupleLaw.collision_pos B hB _).le
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hF : 0 ≤ F := (Nat.cast_nonneg _).trans hT
  have hb : (B.card:ℝ) ≤ c*S.card := calc
    _ ≤ B.card*(c*(π*S.card)) := by
      simpa using mul_le_mul_of_nonneg_left hvol (Nat.cast_nonneg B.card : (0:ℝ) ≤ B.card)
    _ = (c*S.card)*(B.card*π) := by ring
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left hupper (mul_nonneg hc (Nat.cast_nonneg _))
  rcases lattice_cover_gives_line S B hB j body φ T hT hQ hcov with hsmall | ⟨x,h,t,hh,ht,hs,hhits⟩
  · exact Or.inl (hb.trans (mul_le_mul_of_nonneg_left hsmall hc))
  refine Or.inr ⟨r,x,h,t,hr,hh,ht,?_,?_⟩
  · exact hb.trans ((mul_le_mul_of_nonneg_left hs hc).trans_eq (mul_assoc _ _ _).symm)
  let M := ∑ a ∈ S, TupleLaw.mass B (j+1) a
  let hits : ℝ := (B ∩ ProgressionLine.line x h t).card
  let E := Real.exp (21*d*Real.log d)
  change (t:ℝ)*B.card*M ≤ F*(4^r*(4*S.card*E))*hits at hhits
  change (t:ℝ)*β ≤ v*F*4^r*(256*K*E)*hits
  calc
    _ ≤ (t:ℝ)*(B.card*π) := mul_le_mul_of_nonneg_left hβ (Nat.cast_nonneg _)
    _ ≤ ((t:ℝ)*(B.card*π))*(v*M) := by
      simpa using mul_le_mul_of_nonneg_left hmass (mul_nonneg (Nat.cast_nonneg t) (mul_nonneg (Nat.cast_nonneg _) hp))
    _ = ((t:ℝ)*B.card*M)*(v*π) := by ring
    _ ≤ (F*(4^r*(4*S.card*E))*hits)*(v*π) := mul_le_mul_of_nonneg_right hhits (mul_nonneg hv hp)
    _ = (v*F*4^r*4*E*hits)*(π*S.card) := by ring
    _ ≤ (v*F*4^r*4*E*hits)*(64*K) := by
      apply mul_le_mul_of_nonneg_left hcap
      dsimp [hits,E]; positivity
    _ = _ := by ring

/-- Intersect a progression with the ambient interval by retaining the indices
between the first and last hit. Both signs of its step are allowed. -/
private theorem clip_hits (B : Finset ℤ) {X : ℝ} (x h : ℤ) (t : ℕ)
    (hB : ∀ z ∈ B, X ≤ (z:ℝ) ∧ (z:ℝ) ≤ 2*X)
    (hn : (B ∩ ProgressionLine.line x h t).Nonempty) :
    ∃ (y : ℤ) (q : ℕ), q ≤ t ∧
      B ∩ ProgressionLine.line x h t ⊆ ProgressionLine.line y h q ∧
      ∀ i ∈ range q, X ≤ ((y+h*(i:ℤ):ℤ):ℝ) ∧ ((y+h*(i:ℤ):ℤ):ℝ) ≤ 2*X := by
  classical
  let I : Finset ℕ := (range t).filter fun i : ℕ => x+(i:ℤ)*h ∈ B
  obtain ⟨z,hz⟩ := hn
  obtain ⟨hzB,hzL⟩ := mem_inter.mp hz
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hzL
  have hI : I.Nonempty := ⟨i,mem_filter.mpr ⟨hi,hzB⟩⟩
  let lo := I.min' hI
  let hi := I.max' hI
  have hlo : lo ∈ I := min'_mem ..
  have hhi : hi ∈ I := max'_mem ..
  have horder : lo ≤ hi := min'_le _ _ hhi
  have ht : hi < t := mem_range.mp (mem_filter.mp hhi).1
  refine ⟨x+(lo:ℤ)*h,hi-lo+1,by omega,?_,?_⟩
  · intro z hz
    obtain ⟨hb,hm⟩ := mem_inter.mp hz
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hm
    have hKI : k ∈ I := mem_filter.mpr ⟨hk,hb⟩
    have hlk : lo ≤ k := min'_le _ _ hKI
    have hkh : k ≤ hi := le_max' _ _ hKI
    refine mem_image.mpr ⟨k-lo,mem_range.mpr (by omega),?_⟩
    rw [Nat.cast_sub hlk]
    ring
  · intro j hj
    have hj' := mem_range.mp hj
    have hb0 := hB _ (mem_filter.mp hlo).2
    have hb1 := hB _ (mem_filter.mp hhi).2
    push_cast at hb0 hb1 ⊢
    have hjlo : (lo:ℝ) ≤ lo+j := le_add_of_nonneg_right (Nat.cast_nonneg _)
    have hjhi : (lo:ℝ)+j ≤ hi := by exact_mod_cast (show lo+j ≤ hi by omega)
    rcases le_total 0 (h:ℝ) with hp|hp
    · constructor <;> nlinarith only [hb0.1,hb1.2,mul_le_mul_of_nonneg_right hjlo hp,
        mul_le_mul_of_nonneg_right hjhi hp]
    · constructor <;> nlinarith only [hb1.1,hb0.2,mul_le_mul_of_nonpos_right hjlo hp,
        mul_le_mul_of_nonpos_right hjhi hp]

/-- The verified desk moment at j=1 controls every extracted line, including
lines whose endpoints lie outside the original dyadic interval. -/
theorem line_count_of_moments (desk : DeskMoments) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (X : ℝ), 3 ≤ X → ∀ (B : Finset ℤ),
      (∀ z ∈ B, X ≤ (z:ℝ) ∧ (z:ℝ) ≤ 2*X ∧ Even z ∧
        ¬∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p:ℤ)+(q:ℤ)=z) →
      ∀ (x h : ℤ) (t : ℕ), h ≠ 0 → 2 ≤ t →
        ((B ∩ ProgressionLine.line x h t).card:ℝ) ≤ C*Real.sqrt t*(Real.log (3*X))^3 := by
  classical
  obtain ⟨C,hC,hmom⟩ := desk
  refine ⟨C,hC,?_⟩
  intro X hX B hb x h t hh ht
  let L := Real.log (3*X)
  have hl : 1 ≤ L := by
    apply (Real.le_log_iff_exp_le (by linarith)).mpr
    linarith [Real.exp_one_lt_d9]
  have hs : 1 ≤ Real.sqrt t := Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ t by omega))
  let H := B ∩ ProgressionLine.line x h t
  by_cases hmany : 2 ≤ H.card
  · have hn : H.Nonempty := card_pos.mp (by omega)
    obtain ⟨y,q,hqt,hsub,hwin⟩ := clip_hits B x h t (fun z hz => ⟨(hb z hz).1,(hb z hz).2.1⟩) hn
    have hq : 2 ≤ q := by
      have hc := card_le_card hsub
      rw [ProgressionLine.card_line _ hh] at hc
      exact hmany.trans hc
    have hexc (z) (hz : z ∈ H) : ∃ k ∈ range q, z=y+h*(k:ℤ) ∧ Even z ∧
        ¬∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p:ℤ)+(q:ℤ)=z := by
      obtain ⟨k,hk,he⟩ := mem_image.mp (hsub hz)
      exact ⟨k,hk,by simpa only [mul_comm h _] using he.symm,(hb z (mem_inter.mp hz).1).2.2⟩
    have hmoment := hmom X hX y h q hh hq hwin H hn hexc 1 (by decide)
    let den := Real.sqrt q * L * (C * L^2)
    have hd : 0 < den := by dsimp only [den]; positivity
    have hp : 0 < (H.card:ℝ) := by exact_mod_cast hn.card_pos
    have hnum := (div_le_iff₀ hd).mp (show (H.card:ℝ)^(2*1)/den ≤ _ by
      simpa only [den,L,pow_one] using hmoment)
    have he := collision_one H hn
    unfold collision at he
    rw [div_eq_div_iff (by positivity) hp.ne'] at he
    simp only [Nat.mul_one,pow_two,one_mul] at he hnum
    have heq := mul_right_cancel₀ hp.ne' he
    have hbnd : (H.card:ℝ) ≤ den := by
      apply le_of_mul_le_mul_right _ hp
      simpa only [heq,mul_comm den _] using hnum
    have hsq := Real.sqrt_le_sqrt (show (q:ℝ) ≤ t by exact_mod_cast hqt)
    change _ ≤ C*Real.sqrt t*L^3
    calc
      _ ≤ den := hbnd
      _ = C*Real.sqrt q*L^3 := by dsimp [den]; ring
      _ ≤ _ := by gcongr
  · have h1 : (H.card:ℝ) ≤ 1 := by exact_mod_cast (show H.card ≤ 1 by omega)
    exact h1.trans (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC hs) (one_le_pow₀ hl))

private lemma remove_density_factor {D A t b : ℝ} (hD : 0<D)
    (h : t*Real.exp (-2*A) ≤ D*b) : t*Real.exp (-(2*A+Real.log D)) ≤ b := by
  rw [show -(2*A+Real.log D) = -2*A-Real.log D by ring,Real.exp_sub,Real.exp_log hD,
    ← mul_div_assoc,div_le_iff₀ hD,mul_comm b D]
  exact h

set_option maxRecDepth 16384 in
/-- Convert the two cases for a collision plateau into one scalar
obstruction using the independent count on its line. -/
theorem plateau_log_bound (B : Finset ℤ) (hB : B.Nonempty) (j : ℕ)
    {K A C L : ℝ} (hK : 1 ≤ K) (hA : 0 ≤ A) (hC : 1 ≤ C) (hL : 1 ≤ L)
    (hβ : Real.exp (-2*A) ≤ (B.card:ℝ)*collision B (j+1))
    (hupper : (B.card:ℝ)*collision B (j+1) ≤ 1)
    (hheavy : TupleLaw.Heavy B (j+1) K)
    (hcount : ∀ x h t, h ≠ 0 → 2 ≤ t → ((B ∩ ProgressionLine.line x h t).card:ℝ) ≤ C*Real.sqrt t*L^3) :
    let v := Real.log K
    Real.log B.card ≤ logCost v + rankCost v*(2*Real.log C+6*Real.log L+4*A+2*logCost v) := by
  let k := (2:ℝ)^1030*K^160
  obtain ⟨d,hd,hdk,halt⟩ := collision_plateau_line B hB j hK hβ hupper hheavy
  let F := 4*k*Real.exp (60*d*Real.log d)
  let c := (2:ℝ)^120*K^15*F
  let v := Real.log K
  let W := logCost v
  let R := rankCost v
  have hk0 : 0<k := by dsimp [k]; positivity
  have hF : 0<F := by dsimp [F]; positivity
  have hc : 0<c := by dsimp [c]; positivity
  have hb0 : 0 < (B.card:ℝ) := by exact_mod_cast hB.card_pos
  have hR : 0 ≤ R := by dsimp [R,rankCost,v]; have hv := Real.log_nonneg hK; positivity
  have hW : 0 ≤ W := by
    have hpos := Real.log_nonneg (show 1 ≤ 1+v by dsimp [v]; linarith [Real.log_nonneg hK])
    exact mul_nonneg hR (by linarith)
  have hfac : 0 ≤ 2*Real.log C+6*Real.log L+4*A+2*W := by
    linarith [Real.log_nonneg hC,Real.log_nonneg hL]
  change Real.log B.card ≤ W+R*_
  rcases halt with hsmall | ⟨r,x,h,t,hr,hh,ht,hs,hdens⟩
  · have h0 : (0:ℝ) ≤ 400*10^44*Real.log (2*k) := by
      have hk1 : 1 ≤ k := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num : (1:ℝ)≤2)) (one_le_pow₀ hK)
      have hh := Real.log_nonneg (show 1 ≤ 2*k by linarith)
      positivity
    have h := plateau_costs hK hd 0 ⟨hdk,by simpa only [Nat.cast_zero] using h0⟩
    exact ((Real.log_le_log hb0 hsmall).trans h.2.1).trans (le_add_of_nonneg_right (mul_nonneg hR hfac))
  · let D := (2:ℝ)^126*K^16*F*4^r*(256*K*Real.exp (21*d*Real.log d))
    have hD : 0 < D := by dsimp [D]; positivity
    have hcost := plateau_costs hK hd r ⟨hdk,hr⟩
    have htpos : 0 < (t:ℝ) := by exact_mod_cast (show 0<t by omega)
    change (t:ℝ)*Real.exp (-2*A) ≤ D*((B ∩ ProgressionLine.line x h t).card:ℝ) at hdens
    change (r:ℝ) ≤ R ∧ Real.log c ≤ W ∧ Real.log D ≤ W at hcost
    change Real.log B.card ≤ W+R*(2*Real.log C+6*Real.log L+4*A+2*W)
    change (B.card:ℝ) ≤ c*(t:ℝ)^r at hs
    clear_value D c W R
    have hden : (t:ℝ)*Real.exp (-(2*A+Real.log D)) ≤ ((B ∩ ProgressionLine.line x h t).card:ℝ) := remove_density_factor (D := D) (A := A) (t := (t:ℝ)) (b := ((B ∩ ProgressionLine.line x h t).card:ℝ)) hD hdens
    have hlen := progression_length (D := 2*A+Real.log D) htpos (zero_lt_one.trans_le hC) (zero_lt_one.trans_le hL) hden (hcount x h t hh ht)
    have hl : Real.log t ≤ 2*Real.log C+6*Real.log L+4*A+2*W := by linarith only [hlen,hcost.2.2]
    have hsize := Real.log_le_log hb0 hs
    change Real.log B.card ≤ Real.log (c*(t:ℝ)^r) at hsize
    rw [Real.log_mul hc.ne' (pow_ne_zero r htpos.ne'),Real.log_pow] at hsize
    exact hsize.trans (add_le_add hcost.2.1 (mul_le_mul hcost.1 hl
      (Real.log_nonneg (by exact_mod_cast (show 1 ≤ t by omega))) hR))

/-- Window estimate using the published local moment inequality. -/
theorem short_interval_of_moments (desk : DeskMoments) (δ : ℝ) (hδ : 0<δ) :
    ∃ c lam0 : ℝ, 0 < c ∧ 2^10 ≤ lam0 ∧ ∀ (X : ℝ) (a : ℤ) (m : ℕ), 3 ≤ X →
      (∀ k ∈ Finset.range m, X ≤ ((a+(k:ℤ):ℤ):ℝ) ∧ ((a+(k:ℤ):ℤ):ℝ) ≤ 2*X) →
      max lam0 ((1+Real.log (Real.log (3*X)))^(2+δ)) ≤ Real.log m →
      (((range m).filter (fun k : ℕ => let z := a+(k:ℤ); Even z ∧
        ¬∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p:ℤ)+(q:ℤ)=z)).card:ℝ) <
        Real.sqrt m * Real.exp (-c*Real.sqrt (Real.log m*Real.log (Real.log m))) := by
  classical
  let ω := 1/(2+δ)
  let κ := (1/2-ω)/2
  have hw : ω < 1/2 := by dsimp [ω]; apply (div_lt_iff₀ (by linarith)).mpr; linarith
  have hk : 0<κ := by dsimp [κ]; linarith
  obtain ⟨C,hC,hlines⟩ := line_count_of_moments desk
  obtain ⟨η,hη,hsave⟩ := choose_saving hk hw hC
  obtain ⟨κ',_,hfix,hheavy⟩ := local_heavy_subset_fixed desk hδ hη
  have heκ : κ'=κ := hfix
  subst κ'
  obtain ⟨T₀,hT₀⟩ := Filter.eventually_atTop.mp (hsave.and hheavy)
  refine ⟨η,max (2^10) (Real.exp (max 1 T₀)),hη,le_max_left ..,?_⟩
  intro X a m hX hwin hfloor
  let lam := Real.log (m:ℝ)
  let T := Real.log lam
  let L := Real.log (3*X)
  let A := η*Real.exp (T/2)*Real.sqrt T
  let v := (4*η/κ)*(Real.exp (T/2)/Real.sqrt T)
  have hlam : (2:ℝ)^10 ≤ lam := (le_max_left _ _).trans ((le_max_left _ _).trans hfloor)
  have hlp : 0<lam := by linarith
  have hTmax : max 1 T₀ ≤ T := (Real.le_log_iff_exp_le hlp).mpr
    ((le_max_right _ _).trans ((le_max_left _ _).trans hfloor))
  have hT : 1 ≤ T := (le_max_left _ _).trans hTmax
  obtain ⟨hsaveT,hheavyT⟩ := hT₀ T ((le_max_right _ _).trans hTmax)
  have hL : 1 ≤ L := by
    apply (Real.le_log_iff_exp_le (by linarith)).mpr
    linarith [Real.exp_one_lt_d9]
  have hsize : (1+Real.log L)^(2+δ) ≤ lam := (le_max_right _ _).trans hfloor
  have hloc := location_budget hL hδ hsize
  have hnum := hsaveT L hL hloc
  have hm : 2 ≤ m := by
    change (2:ℝ)^10 ≤ Real.log (m:ℝ) at hlam
    by_contra! hm
    have h : m=0 ∨ m=1 := by omega
    rcases h with h|h <;> rw [h] at hlam <;> norm_num at hlam
  have hmpos : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hroot : Real.sqrt (lam*T) = Real.exp (T/2)*Real.sqrt T := by
    rw [Real.sqrt_mul hlp.le,Real.sqrt_eq_rpow,Real.rpow_def_of_pos hlp]
    congr 2
    dsimp [T]; ring
  let E := (range m).filter fun k : ℕ => let z := a+(k:ℤ); Even z ∧
    ¬∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p:ℤ)+(q:ℤ)=z
  let B := E.image (fun k : ℕ => a+(k:ℤ))
  have hcard : B.card = E.card := card_image_of_injective _ (fun i j he => by exact_mod_cast add_left_cancel he)
  change (E.card:ℝ) < Real.sqrt m *Real.exp (-η*Real.sqrt (lam*T))
  rw [← hcard,hroot,show -η*(Real.exp (T/2)*Real.sqrt T) = -A by dsimp [A]; ring]
  by_contra! hlarge
  have hbpos := (mul_pos (Real.sqrt_pos.mpr hmpos) (Real.exp_pos _)).trans_le hlarge
  have hB : B.Nonempty := card_pos.mp (by exact_mod_cast hbpos)
  have hbad (z) (hz : z ∈ B) : ∃ k ∈ range m, z=a+(k:ℤ) ∧ Even z ∧
      ¬∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p:ℤ)+(q:ℤ)=z := by
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hz
    exact ⟨k,(mem_filter.mp hk).1,rfl,(mem_filter.mp hk).2⟩
  have hBwindow (z) (hz : z ∈ B) : X ≤ (z:ℝ) ∧ (z:ℝ) ≤ 2*X ∧ Even z ∧
      ¬∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p:ℤ)+(q:ℤ)=z := by
    obtain ⟨k,hk,rfl,hbad⟩ := hbad z hz
    exact ⟨(hwin k hk).1,(hwin k hk).2,hbad⟩
  obtain ⟨i,_,_,hβ,hu,hs⟩ := hheavyT X a m B hX hm rfl hsize hwin hB hbad hlarge
  have hidx : 2^i=2^i-1+1 := by have := Nat.one_le_pow i 2 (by decide); omega
  conv at hβ => rhs; rhs; arg 2; rw [hidx]
  conv at hu => lhs; rhs; arg 2; rw [hidx]
  conv at hs => arg 2; rw [hidx]
  have he : (4*η/κ)*Real.exp (T/2)/Real.sqrt T = v := by dsimp [v]; ring
  rw [he] at hs
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hres := plateau_log_bound B hB (2^i-1) (Real.one_le_exp hv) (show 0 ≤ A by dsimp [A]; positivity)
    hC hL hβ hu hs (hlines X hX B hBwindow)
  simp only [Real.log_exp] at hres
  have hlow := Real.log_le_log (mul_pos (Real.sqrt_pos.mpr hmpos) (Real.exp_pos _)) hlarge
  rw [Real.log_mul (Real.sqrt_pos.mpr hmpos).ne' (Real.exp_pos _).ne',Real.log_sqrt hmpos.le,Real.log_exp] at hlow
  have heT : Real.exp T=lam := Real.exp_log hlp
  change logCost v+rankCost v*(2*Real.log C+6*Real.log L+4*A+2*logCost v) < Real.exp T/2-A at hnum
  rw [heT] at hnum
  exact (not_lt_of_ge hlow) (hres.trans_lt hnum)

end ShortIntervalExceptions
